import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2695898 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1245208) (lf 57349) (lf 57349)) (lf 30239724199943) (lf 7315497029) (lf 139104127590605)) (node (node (lf 92919001391241) (lf 138552693194836) (lf 92919001391241) (lf 92919001391241)) (lf 3288719399) (lf 14698569875) (lf 2039929)) (node (lf 46730922074117) (lf 837769598330101906) (lf 68725987057755) (lf 3293449)) (node (lf 155035032051730) (lf 4228309039) (lf 59380406698020) (lf 3342661))) (node (node (node (lf 4630814725) (lf 125355600674856) (lf 4630814725) (lf 4630814725)) (lf 127005875298439) (lf 7449747535) (lf 132507192058063)) (node (node (lf 1216014783430647814) (lf 131956831289446) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 8781505959783715618958) (lf 990909030104334484) (lf 2072701)) (node (lf 117108257235077) (lf 34638307680279) (lf 16980353243) (lf 3162395)) (node (lf 10403111055) (lf 35738289143840) (lf 60480052543558) (lf 3342673))) (node (node (node (lf 4764803079) (lf 1490998) (lf 4764803079) (lf 4764803079)) (lf 128104984289445) (lf 1712209) (lf 141303419363505)) (node (lf 2951623176328392572936) (lf 91882494649641645491191848) (lf 9076798002144061571222) (lf 140754468831452)) (node (lf 10256777044238822162438) (lf 1531963) (lf 15101321423) (lf 3260711)) (node (lf 1297089473536073752) (lf 117111747289221) (lf 128108608659625) (lf 3195245))) (node (node (node (lf 1122313) (lf 136352327729216) (lf 1122313) (lf 1122313)) (lf 3288703013) (lf 132505178579089) (lf 2023651)) (node (lf 5570224147) (lf 132503030800529) (lf 1117012018962530456) (lf 1157563659344281824)) (node (lf 118209782145159) (lf 68723570860085) (lf 1013431976714764496) (lf 3244349)) (node (lf 99517145063557) (lf 127008023044231) (lf 62129722662957) (lf 98965710602256)))) (node (node (node (node (lf 1106053) (lf 125354526933016) (lf 1106053) (lf 1106053)) (lf 10847144912193109426215) (lf 14027432133) (lf 1080994217999302828)) (node (node (lf 756688309946753156) (lf 131955757547606) (lf 756688309946753156) (lf 756688309946753156)) (lf 7449468967) (lf 51132995510293) (lf 140754200477912)) (node (lf 10182981044251920580612) (lf 33538661720085) (lf 68725987057741) (lf 3162383)) (node (lf 1794203) (lf 106115691372719) (lf 130307766132901) (lf 3293511))) (node (node (node (lf 11074084997) (lf 100067638165556) (lf 11074084997) (lf 11074084997)) (lf 1384489) (lf 495439944778039310) (lf 131957436039342)) (node (node (lf 11745239183) (lf 138554572243056) (lf 11745239183) (lf 11745239183)) (lf 35737416622097) (lf 5839142982) (lf 68727664902236)) (node (lf 14295670933) (lf 34088551858198) (lf 139103322218701) (lf 3293467)) (node (lf 14966841487) (lf 12953567408) (lf 131407277777063) (lf 3178845))) (node (node (node (lf 4764917767) (lf 125356540198966) (lf 4764917767) (lf 4764917767)) (lf 1044928033423917192) (lf 62128917192781) (lf 9445818464107210014928)) (node (lf 114910844559503) (lf 132503030849705) (lf 123709622509781) (lf 999486)) (node (lf 10268893319) (lf 4228341811) (lf 1843297) (lf 3195179)) (node (lf 55528357437477) (lf 116561924366468) (lf 136905372803301) (lf 3342701))) (node (node (node (lf 13745036271621) (lf 1835104) (lf 13745036271621) (lf 13745036271621)) (lf 3020201997) (lf 1728595) (lf 2056403)) (node (lf 12013707411) (lf 3691421747) (lf 8255152219) (lf 3162371)) (node (lf 18143619768329) (lf 68723570810925) (lf 1153045214430691536) (lf 3162431)) (node (lf 125906229502117) (lf 745549) (lf 68726792429645) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 138548666662936) (lf 1089541) (lf 1089541)) (lf 96218610196615) (lf 14832738501) (lf 7584211047)) (node (node (lf 9731940485) (lf 126458870415456) (lf 9731940485) (lf 9731940485)) (lf 12819243183) (lf 50583239688212) (lf 1024123)) (node (lf 117108257235091) (lf 32988905898004) (lf 12839492374438441861196) (lf 3227925)) (node (lf 10403094669) (lf 12819292335) (lf 1062977070778040484) (lf 3244363))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 26940786647049) (lf 14027448463) (lf 62129856946225)) (node (lf 13892706439) (lf 62125695672361) (lf 119311441748167) (lf 68726725247036)) (node (lf 47830433718291) (lf 100617327796375) (lf 14832804045) (lf 3326241)) (node (lf 122058542629006) (lf 140750441922736) (lf 9076870068535266394310) (lf 3293533))) (node (node (node (lf 11208302727) (lf 138550679928886) (lf 11208302727) (lf 11208302727)) (lf 483373) (lf 12396644407632502292496) (lf 1007715)) (node (lf 936845489248256136) (lf 106114751766697) (lf 123709622509721) (lf 141304224751809)) (node (lf 118207768879239) (lf 12819325107) (lf 6510313504) (lf 3326251)) (node (lf 29140078338053) (lf 56630687948871) (lf 1117024664621465828) (lf 3285391))) (node (node (node (lf 9740061023700435124228) (lf 2031736) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 3984766962290204639244) (lf 6107619411) (lf 1728691)) (node (lf 12013756563) (lf 3691405331) (lf 16846135515) (lf 3252619)) (node (lf 17593863946248) (lf 11658900734477227950124) (lf 15504023779) (lf 3309887)) (node (lf 1026915284316102788) (lf 1794253) (lf 13429734148748914294828) (lf 126453501706256)))) (node (node (node (node (lf 2483134469) (lf 1376296) (lf 2483134469) (lf 2483134469)) (lf 127004935774343) (lf 15906480269) (lf 7584210991)) (node (node (lf 13758472325) (lf 126459138850916) (lf 13758472325) (lf 13758472325)) (lf 16040452263) (lf 119311307415701) (lf 1007675)) (node (lf 10268876933) (lf 99517749035156) (lf 139103322218715) (lf 3227927)) (node (lf 120956615032972) (lf 35738356260897) (lf 1892455) (lf 3178833))) (node (node (node (lf 7231862348606289805445) (lf 131953475846196) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26391030841352) (lf 16040845519) (lf 508967238280806448)) (node (lf 26940249612301) (lf 62126769446953) (lf 135804250415255) (lf 1153060609606910172)) (node (lf 47832446984211) (lf 1107989974220161174) (lf 123710025195735) (lf 3326245)) (node (lf 53328528744465) (lf 55531042021381) (lf 9076870068535266164902) (lf 3228003))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 123709085573265) (lf 811059)) (node (lf 1812111379) (lf 132504104607917) (lf 136903762026649) (lf 141303956250849)) (node (lf 118209782145171) (lf 16845856923) (lf 141302345490649) (lf 3162419)) (node (lf 10773348927599370608644) (lf 1468229558850871302) (lf 1117024664621449384) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 125358553464916) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 14698586323) (lf 16712130743)) (node (lf 29138736029715) (lf 12148170899) (lf 16846119067) (lf 3326211)) (node (lf 118757524684948) (lf 35738356211759) (lf 59930162520101) (lf 3195205)) (node (lf 56628003282983) (lf 5436448837) (lf 132507057823949) (lf 92369177608216))))) (node (node (node (node (node (lf 155653) (lf 116558433779736) (lf 155653) (lf 155653)) (lf 56628540203047) (lf 7315628109) (lf 139104127590573)) (node (node (lf 756683911430455428) (lf 123159664394326) (lf 756683911430455428) (lf 756683911430455428)) (lf 4228259887) (lf 981902380739747986) (lf 141303956185305)) (node (lf 46732801155093) (lf 1482805) (lf 68725718605909) (lf 3326217)) (node (lf 155037179789339) (lf 11732417495893935570990) (lf 55531914428452) (lf 3162439))) (node (node (node (lf 2508919334607006007301) (lf 126455112319016) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 819750800968704134) (lf 7449731143) (lf 132507192058031)) (node (node (lf 9731956871) (lf 136354877866086) (lf 9731956871) (lf 9731956871)) (lf 1450033) (lf 990910679573102740) (lf 68727732019293)) (node (lf 117110136316053) (lf 30239992635415) (lf 123709890928845) (lf 3195163)) (node (lf 12819062935) (lf 35738289045536) (lf 60480052543526) (lf 3162451))) (node (node (node (lf 1543626759) (lf 116560447045686) (lf 1543626759) (lf 1543626759)) (lf 792726454291169416) (lf 62128917192783) (lf 141303419347121)) (node (lf 2951695233922430500872) (lf 91882494649641645491191824) (lf 9076770979996205891734) (lf 8255299647)) (node (lf 10268893331) (lf 4228358203) (lf 14967070935) (lf 3309863)) (node (lf 1297089473536073744) (lf 125907840311429) (lf 136905372803303) (lf 3244397))) (node (node (node (lf 13745036271623) (lf 138551351017536) (lf 13745036271623) (lf 13745036271623)) (lf 4094042157) (lf 132506252353681) (lf 2023635)) (node (lf 3025491222364862709779) (lf 132504104607889) (lf 1117015867454570648) (lf 1157563659344281792)) (node (lf 1253401) (lf 35738221977645) (lf 1153045214564942040) (lf 3277117)) (node (lf 125906229469349) (lf 117661570228358) (lf 68727060930637) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 126454038577176) (lf 1204357) (lf 1204357)) (lf 10847144907794660253702) (lf 14832771277) (lf 1135039063399170220)) (node (node (lf 1155085) (lf 136353804124246) (lf 1155085) (lf 1155085)) (lf 4228243471) (lf 50583239802948) (lf 136905708339416)) (node (lf 10182981059645083369476) (lf 32988906012708) (lf 68725718556749) (lf 3211535)) (node (lf 12550627475) (lf 12953575607) (lf 128108474179749) (lf 3342663))) (node (node (node (lf 13221568645) (lf 105565196386356) (lf 13221568645) (lf 13221568645)) (lf 26940786663461) (lf 14027448519) (lf 131407076245678)) (node (node (lf 13892722831) (lf 138555109113976) (lf 13892722831) (lf 13892722831)) (lf 62126769446959) (lf 5839142934) (lf 68727664902204)) (node (lf 117110136283269) (lf 30239925518358) (lf 15101305037) (lf 3211553)) (node (lf 104463940632718) (lf 140750441922736) (lf 128108608413863) (lf 3195229))) (node (node (node (lf 4765048839) (lf 126456051843126) (lf 4765048839) (lf 4765048839)) (lf 1044931881915957384) (lf 53331750395921) (lf 9445818464107210014896)) (node (lf 792713258540826760) (lf 106114751783057) (lf 136903762043093) (lf 901182)) (node (lf 12282175639) (lf 4228341787) (lf 53332555735073) (lf 3244331)) (node (lf 29139809902597) (lf 125358017388676) (lf 132506789388457) (lf 3162479))) (node (node (node (lf 22541666164741) (lf 1867876) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 5839167571) (lf 2056371)) (node (lf 14161191059) (lf 3959857203) (lf 6241869851) (lf 3187075)) (node (lf 18143619751945) (lf 11658630518499585720364) (lf 1859683) (lf 3211583)) (node (lf 125905692565637) (lf 745551) (lf 68726792429613) (lf 117657408552976)))) (node (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 127005338443943) (lf 15906480325) (lf 62129856897103)) (node (node (lf 11611021453) (lf 131956428636256) (lf 11611021453) (lf 11611021453)) (lf 16040468655) (lf 119311307530437) (lf 8389615707)) (node (lf 12147925139) (lf 12148162724) (lf 12839492372788973043788) (lf 3277077)) (node (lf 14832328853) (lf 864796144299327662) (lf 1044961022799544484) (lf 3260747))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 216195324652584968) (lf 14966972615) (lf 62129856716849)) (node (lf 13892968591) (lf 35737416605713) (lf 119311441748119) (lf 141304224768237)) (node (lf 30238247673863) (lf 135802505322663) (lf 16980353237) (lf 3178789)) (node (lf 122058542596238) (lf 17181450416) (lf 9076870068535266394278) (lf 3342685))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (lf 483375) (lf 12396716465226540220432) (lf 1007699)) (node (lf 936845489248239752) (lf 97318390276241) (lf 136903762043033) (lf 141304224686305)) (node (lf 118209782161559) (lf 12819325083) (lf 6510215200) (lf 3178801)) (node (lf 55528894341157) (lf 56630687883271) (lf 1080992019110461608) (lf 3309935))) (node (node (node (lf 9740061028098481635332) (lf 2064508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 11879686309) (lf 5839151123) (lf 1126035161941164210)) (node (lf 14161240211) (lf 11289668611578937106450) (lf 16846151899) (lf 3260675)) (node (lf 17593863929864) (lf 1564735) (lf 15436906723) (lf 3326271)) (node (lf 1026919682631049348) (lf 1794255) (lf 13429788193594314162220) (lf 131951059927056)))) (node (node (node (node (lf 4630618117) (lf 116559507521576) (lf 4630618117) (lf 4630618117)) (lf 100617059360903) (lf 8707854109071898083468) (lf 7449927759)) (node (node (lf 13758734477) (lf 131956697071716) (lf 13758734477) (lf 13758734477)) (lf 12819226767) (lf 990910679573217476) (lf 16980599003)) (node (lf 12147957909) (lf 12148048020) (lf 15101305051) (lf 3277079)) (node (lf 14765211796) (lf 35738356162593) (lf 61029808365639) (lf 3211601))) (node (node (node (lf 1105927) (lf 136351522422836) (lf 1105927) (lf 1105927)) (lf 26391030824968) (lf 14966972559) (lf 62129789599792)) (node (lf 26940249612297) (lf 62125695639569) (lf 122609976533143) (lf 140754468946156)) (node (lf 47832446984199) (lf 1107986125593821334) (lf 15101321435) (lf 3162407)) (node (lf 53330676293657) (lf 1459212463857246212) (lf 9076870067985174806694) (lf 3309923))) (node (node (node (lf 13355901063) (lf 125357211287616) (lf 13355901063) (lf 13355901063)) (lf 1532079) (lf 132505178595473) (lf 679987)) (node (lf 5570207763) (lf 132503030833297) (lf 136904298930329) (lf 141303956250817)) (node (lf 12282159239) (lf 1126004372998078618) (lf 141302345474265) (lf 3227955)) (node (lf 99517413531813) (lf 127008023109831) (lf 1941613) (lf 3219847))) (node (node (node (lf 84122371432581) (lf 126458065109076) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 14295916691) (lf 16577781975)) (node (lf 46730922074131) (lf 12550856883) (lf 9224371956933029675162) (lf 3350935)) (node (lf 972861642219094152) (lf 4362592311) (lf 55531981545509) (lf 3227973)) (node (lf 30239321546759) (lf 6241787981) (lf 132507057823917) (lf 98966247473176))))) (node (node (node (node (node (lf 155655) (lf 117657945423896) (lf 155655) (lf 155655)) (lf 56628540137479) (lf 6241755149) (lf 130307497500845)) (node (node (lf 756688309476966532) (lf 125358687682646) (lf 756688309476966532) (lf 756688309476966532)) (lf 7449485359) (lf 1744981) (lf 1153058410315186392)) (node (lf 46732801122309) (lf 33538661834789) (lf 53332555767885) (lf 3293453)) (node (lf 1269907) (lf 106115691405495) (lf 59380406452260) (lf 3211591))) (node (node (node (lf 9463472261) (lf 131952670539816) (lf 9463472261) (lf 9463472261)) (lf 1035923583082487942) (lf 5302181903) (lf 132507191861423)) (node (node (lf 96216999387271) (lf 138553901154406) (lf 96216999387271) (lf 96216999387271)) (lf 35737416622121) (lf 1761367) (lf 68727731888189)) (node (lf 12147925125) (lf 34638307581975) (lf 139103322218709) (lf 3244315)) (node (lf 12819062927) (lf 35738154827808) (lf 56631426072614) (lf 3227987))) (node (node (node (lf 2617368583) (lf 117659958689846) (lf 2617368583) (lf 2617368583)) (lf 1044931881915957412) (lf 53331750412305) (lf 141303419314385)) (node (lf 2951695242168969052172) (lf 106114751783081) (lf 9076798002144061472918) (lf 999534)) (node (lf 100615582834835) (lf 4094124083) (lf 14967038159) (lf 3326247)) (node (lf 1351717) (lf 125908377182341) (lf 132506789404841) (lf 3260781))) (node (node (node (lf 22541129293831) (lf 1736788) (lf 22541129293831) (lf 22541129293831)) (lf 7315267629) (lf 1080987069898670284) (lf 2023603)) (node (lf 10134659219) (lf 8855234388183685070992) (lf 1117015867454554264) (lf 1157563658807279808)) (node (lf 18143619768341) (lf 68723839311925) (lf 1153045214564942032) (lf 3309885)) (node (lf 125905424130181) (lf 126457663250566) (lf 68727060930605) (lf 105562780467216)))) (node (node (node (node (lf 1204359) (lf 131951596797976) (lf 1204359) (lf 1204359)) (lf 10847144912193109417990) (lf 15906513101) (lf 1135037413527748780)) (node (node (lf 1207006482650996740) (lf 138552827412566) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 7449600047) (lf 50583239802900) (lf 140754200363224)) (node (lf 10268876947) (lf 32988906012692) (lf 12839366271999406669900) (lf 3293455)) (node (lf 14698111123) (lf 12953575599) (lf 130307497435301) (lf 3162443))) (node (node (node (lf 10000375941) (lf 1474612) (lf 10000375941) (lf 10000375941)) (lf 22542605918217) (lf 14966989007) (lf 1974385)) (node (lf 113811198713999) (lf 35737416605737) (lf 47834259308566) (lf 68727664771132)) (node (lf 1237015) (lf 34088551759894) (lf 16980386013) (lf 3244321)) (node (lf 122056126677134) (lf 17181450430) (lf 127008828350631) (lf 3244381))) (node (node (node (lf 2582715319200744800263) (lf 131953610063926) (lf 2582715319200744800263) (lf 2582715319200744800263)) (lf 1044931881915941000) (lf 62127843418129) (lf 8892402629997261095088)) (node (lf 936828446616682632) (lf 132504104607919) (lf 119311441764505) (lf 141304224751857)) (node (lf 14429659287) (lf 8254906427) (lf 6510313552) (lf 3260715)) (node (lf 55528894308389) (lf 125358554259588) (lf 136904835899561) (lf 3211631))) (node (node (node (lf 22541666230281) (lf 1884262) (lf 22541666230281) (lf 22541666230281)) (lf 4094009357) (lf 6107603027) (lf 1859795)) (node (lf 10403111059) (lf 3557187603) (lf 549489738181656602) (lf 3195139)) (node (lf 17593863946260) (lf 11658900736126696767540) (lf 6913040483) (lf 3244351)) (node (lf 125906229436549) (lf 181425459019852) (lf 13429788193594314358860) (lf 123154966773776)))) (node (node (node (node (lf 2483101701) (lf 100066832859176) (lf 2483101701) (lf 2483101701)) (lf 100616656707719) (lf 13758931085) (lf 62129856897071)) (node (node (lf 13758505101) (lf 136354475212896) (lf 13758505101) (lf 13758505101)) (lf 12819226791) (lf 121510599237829) (lf 8389615675)) (node (lf 14295408787) (lf 12148162708) (lf 12839492374438441812044) (lf 3162391)) (node (lf 14832328845) (lf 1581121) (lf 1062975421309026468) (lf 3293515))) (node (node (node (lf 13221666949) (lf 125356405981236) (lf 13221666949) (lf 13221666949)) (lf 26391030841380) (lf 16040714439) (lf 62129789829200)) (node (lf 927837190414786694) (lf 62126769446957) (lf 122610110881991) (lf 141304224768221)) (node (lf 47830433718279) (lf 855784546461073558) (lf 16980353229) (lf 3227941)) (node (lf 999903581216882830) (lf 1613893) (lf 8781695141208057757862) (lf 3318163))) (node (node (node (lf 11208351879) (lf 116561118134336) (lf 11208351879) (lf 11208351879)) (lf 163831125229612) (lf 12396716473473078771728) (lf 1007667)) (node (lf 1204243) (lf 132503030833321) (lf 136904298930389) (lf 141304224686273)) (node (lf 12282159251) (lf 16845889723) (lf 53332488618016) (lf 3211569)) (node (lf 55528894275589) (lf 1468229559387799623) (lf 1117020816129425576) (lf 3342703))) (node (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 12470404365078758055954) (lf 16712130791)) (node (lf 7748434236364146507923) (lf 12282405043) (lf 14967070875) (lf 3293443)) (node (lf 84122707067016) (lf 35738356244535) (lf 1876069) (lf 3350935)) (node (lf 1368103) (lf 14631420108) (lf 13429788191944442740780) (lf 136349106503696)))) (node (node (node (node (lf 2483200005) (lf 117659019165736) (lf 2483200005) (lf 2483200005)) (lf 127005875364007) (lf 1695823) (lf 7449927727)) (node (node (lf 918828891648401540) (lf 136354743648356) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 990910679573217428) (lf 16980598971)) (node (lf 14295441557) (lf 1499191) (lf 139103053766869) (lf 3293463)) (node (lf 14765211788) (lf 35738221944865) (lf 56631493189671) (lf 3260753))) (node (node (node (lf 1543577607) (lf 138550545711156) (lf 1543577607) (lf 1543577607)) (lf 97318121824421) (lf 16040714383) (lf 62129655382064)) (node (lf 44532435656713) (lf 62126769446929) (lf 9076798002144061571270) (lf 140754468946140)) (node (lf 10256632912558071889926) (lf 1107989974220062870) (lf 123710025162959) (lf 3211559)) (node (lf 53330676293649) (lf 1459221259950268420) (lf 132506789404901) (lf 3342691))) (node (node (node (lf 13356032135) (lf 126456722931776) (lf 13356032135) (lf 13356032135)) (lf 12483674284) (lf 132506252353741) (lf 67076786634802)) (node (lf 1812127763) (lf 106114751733905) (lf 1117015867454570708) (lf 141303956119745)) (node (lf 14429642887) (lf 35738222026805) (lf 141302345441489) (lf 3309875)) (node (lf 95119098552453) (lf 118211393151111) (lf 68727060930661) (lf 83572547584016))) (node (node (node (lf 92918464454789) (lf 131955623329876) (lf 92918464454789) (lf 92918464454789)) (lf 1062946280693858444) (lf 14698602707) (lf 16577781943)) (node (lf 46732801122323) (lf 12282388627) (lf 1810525) (lf 3178761)) (node (lf 118757524684936) (lf 4362592303) (lf 59930162274341) (lf 3260741)) (node (lf 56628540153895) (lf 7315529805) (lf 139104396091597) (lf 100065759117336))))) (node (node (node (node (node (lf 141838207991812) (lf 123155503644696) (lf 141838207991812) (lf 141838207991812)) (lf 10846928735012546469894) (lf 3984911095072614285324) (lf 139104127393965)) (node (node (lf 756688309946753158) (lf 126458199326806) (lf 756688309946753158) (lf 756688309946753158)) (lf 4228243495) (lf 51132995624981) (lf 140754200477928)) (node (lf 10182836929063844724740) (lf 29140480991253) (lf 68725987057749) (lf 3326221)) (node (lf 1532059) (lf 12953575611) (lf 130307766132933) (lf 3227975))) (node (node (node (lf 10000343173) (lf 138549740404776) (lf 10000343173) (lf 10000343173)) (lf 1035927981531652230) (lf 7449731087) (lf 131407143362735)) (node (node (lf 113809185431687) (lf 136355548954736) (lf 113809185431687) (lf 113809185431687)) (lf 62125695688745) (lf 47834326425623) (lf 68726792364093)) (node (lf 14295408773) (lf 34088551858214) (lf 15101305045) (lf 3277083)) (node (lf 14966546575) (lf 141300197744817) (lf 60480052314150) (lf 3293523))) (node (node (node (lf 2617434119) (lf 123157516910646) (lf 2617434119) (lf 2617434119)) (lf 8560081976655523119240) (lf 62127843434513) (lf 141303419314353)) (node (lf 97316511015053) (lf 97318524493969) (lf 9076798001593970114710) (lf 8188182590)) (node (lf 118207768879251) (lf 8254890043) (lf 1008928926708973774) (lf 3162411)) (node (lf 29140078370853) (lf 125358554316997) (lf 136904835915945) (lf 3309933))) (node (node (node (lf 22541666164743) (lf 1753174) (lf 22541666164743) (lf 22541666164743)) (lf 4094009381) (lf 1080978823360118928) (lf 2056419)) (node (lf 10403094675) (lf 1466419) (lf 6241869907) (lf 1157561459784024256)) (node (lf 13745439023113) (lf 68723839311917) (lf 1153045214564909264) (lf 3326269)) (node (lf 99517413499013) (lf 647245) (lf 62129722466349) (lf 1179664)))) (node (node (node (node (lf 9798992004) (lf 136349643374616) (lf 9798992004) (lf 9798992004)) (lf 100617059377319) (lf 14027432077) (lf 1957999)) (node (node (lf 1207006484530044932) (lf 125359358771296) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 11879702695) (lf 46734747664404) (lf 2056315)) (node (lf 99516071190675) (lf 29140413874196) (lf 12839492374438441861204) (lf 3178773)) (node (lf 12550627475) (lf 12819325111) (lf 1062977070778040516) (lf 3195211))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 26940786663433) (lf 16040730831) (lf 62129856946257)) (node (lf 11745222791) (lf 26941055115281) (lf 5839044630) (lf 563017030879117372)) (node (lf 30238247673875) (lf 105015642841255) (lf 139103053717709) (lf 3293473)) (node (lf 122058542629014) (lf 140750441922736) (lf 131407143297191) (lf 3277149))) (node (node (node (lf 10134560903) (lf 136351656640566) (lf 10134560903) (lf 10134560903)) (lf 385069) (lf 62128917192721) (lf 9445818463007429755056)) (node (lf 936845489248256140) (lf 132503030849681) (lf 136904298930391) (lf 141304224751841)) (node (lf 100615582834823) (lf 3959840795) (lf 53332488618016) (lf 3309867)) (node (lf 55528088969221) (lf 1630279) (lf 136905372803241) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 1966192) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 7315365933) (lf 5704933395) (lf 1859763)) (node (lf 12013723795) (lf 3959873587) (lf 14967087323) (lf 3227907)) (node (lf 13745371906056) (lf 11658900736126696767532) (lf 194620404039779) (lf 3277119)) (node (lf 810742502202318980) (lf 1695949) (lf 13429788193594314358828) (lf 125353990062096)))) (node (node (node (node (lf 4630585349) (lf 105564391079976) (lf 4630585349) (lf 4630585349)) (lf 127005875314855) (lf 15906611405) (lf 7584211023)) (node (node (lf 11610988677) (lf 138553498501216) (lf 11610988677) (lf 11610988677)) (lf 11745419407) (lf 121510599237781) (lf 1007707)) (node (lf 117110136283283) (lf 99517749035156) (lf 123709890978005) (lf 3211543)) (node (lf 10335977612) (lf 35738356260913) (lf 1062977070777794724) (lf 3342667))) (node (node (node (lf 13221798021) (lf 126455917625396) (lf 13221798021) (lf 13221798021)) (lf 22542538801160) (lf 13893165199) (lf 62129789829168)) (node (lf 1187857) (lf 35737416572945) (lf 119311441649815) (lf 141304224653533)) (node (lf 47832447000599) (lf 1107989974220161190) (lf 9298167940976811344076) (lf 3309861)) (node (lf 35736342700049) (lf 55531042086981) (lf 9076843046387410583718) (lf 3162467))) (node (node (node (lf 13355835527) (lf 117660629778496) (lf 13355835527) (lf 13355835527)) (lf 1433773) (lf 132506252353743) (lf 811091)) (node (lf 1543675923) (lf 106114751766673) (lf 123709622493337) (lf 141304224555201)) (node (lf 14429642899) (lf 12550824091) (lf 123710025212121) (lf 3244337)) (node (lf 10773348923201055662084) (lf 1468220762757849094) (lf 1117024664621465768) (lf 3252619))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 11611185293) (lf 14430150867) (lf 16712130775)) (node (lf 1220629) (lf 12550840499) (lf 14698569883) (lf 3318163)) (node (lf 972861642219094152) (lf 4362592315) (lf 59930162520133) (lf 3178821)) (node (lf 30239724216359) (lf 1679437) (lf 139104396091621) (lf 138548129792016)))) (node (node (node (node (lf 4630683653) (lf 123156577386536) (lf 4630683653) (lf 4630683653)) (lf 127005338427527) (lf 5436465223) (lf 13503521126143398363182)) (node (node (lf 1216014783430656015) (lf 138553766936676) (lf 1216014783430656015) (lf 1216014783430656015)) (lf 16040452239) (lf 972894631594852500) (lf 138555311210682)) (node (lf 99516071190661) (lf 34638307680295) (lf 14832853205) (lf 3326231)) (node (lf 14765162636) (lf 35738289143856) (lf 61029808136231) (lf 3293521))) (node (node (node (lf 2617319431) (lf 105565330604086) (lf 2617319431) (lf 2617319431)) (lf 97318121808009) (lf 8781650092566125265038) (lf 141303419363565)) (node (lf 1771031555610981269512) (lf 91880723694654925561987088) (lf 8191327264458147414166) (lf 139105000063196)) (node (lf 10256777027746147745798) (lf 9076653868811560468630) (lf 15101321431) (lf 3227943)) (node (lf 1297071879269580816) (lf 125908377247941) (lf 136904835916005) (lf 3178861))) (node (node (node (lf 7305658333200028598407) (lf 131954281152576) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1417261) (lf 123709085556881) (lf 2056439)) (node (lf 3422740499) (lf 132504104607913) (lf 1008925627905638552) (lf 141303419248833)) (node (lf 14429905047) (lf 68723839311931) (lf 9445746397716005191888) (lf 3178813)) (node (lf 125905692598437) (lf 127007486173319) (lf 62129722662989) (lf 92368640737296))) (node (node (node (lf 92919001325701) (lf 136353669906516) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 14430134419) (lf 16577650871)) (node (lf 29138736029701) (lf 12550824083) (lf 53332555817045) (lf 3211529)) (node (lf 118757524668552) (lf 4228341815) (lf 59380406698052) (lf 3293509)) (node (lf 56627600613383) (lf 6241755205) (lf 139104396091565) (lf 105563317338136))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1afa456c3d10951 0x1ec00748af8a66 0xcf2459c0751163 0x5b219ac3350cca) (w 0x79c18d433d8206 0xbd419c48b5824a 0x4940f0831a916f 0x22ee34886c89173)) (q (w 0x65a45ec46b0955 0x194c24548bf84ee 0x194c36448c18d52 0x231620a809c9187) (w 0xba4463c1030619 0x232e28485509193 0x2336033806b000d 0x9541c081f7064d))) (q (q (w 0x1bc4399874b03ae 0x1c37486ef0dd6 0x199433785b2919f 0x234e09b816c91a3) (w 0xf2a46ac6110d8d 0x126c24e85f7006a 0x235e23c869b0d72 0x1b2446cc6550651)) (q (w 0x150429d83f491b7 0x237e32d84aa91bb 0xd4470c115001d 0xca2471c49b093a) (w 0x11ac24648e585d2 0x43c08f800e91cf 0x50c0a4800e91d3 0x12fc33184c491d7)))) (q (q (q (w 0x13163e88740897f 0x20e441e85f71069 0x22042fb88788e83 0x1b3c42c48ed90fa) (w 0x1b7443148ef8da2 0x972477c8ef112e 0x1682478c387071a 0x136443248f38ada)) (q (w 0x23de400887111eb 0x23e643884db10d1 0x1f6c3c748fb9002 0x1f163e887c491fb) (w 0x23fe43484d710c9 0x240643484d110cd 0x1b12481c67f0671 0x241e21389058d22))) (q (q (w 0x1302484c013061d 0x194c362490b8a7e 0x1b1a487c4a9121b 0x76c12e49118d22) (w 0x24561bd86c89227 0x86402f49178d22 0x1c8e3ed87229233 0x4fa48dc6650629)) (q (w 0xb4412e491d8e2e 0x2486174830e923f 0x1afa491c37b0745 0x48c41649258832) (w 0x48c43f492790ca 0x17dc36049299076 0x1bde37b871c9257 0xfb43a787b50f29))))) (q (q (q (q (w 0x19e4344471d84aa 0x24be17c8314925b 0x243a498c117001d 0x1d42499c425084e) (w 0x12723a8c2550df6 0x85419a493588ee 0xce249cc38b126f 0x85402f493b85fa)) (q (w 0x24fe32c8582927b 0x1c624a0c69d04b9 0x184436547198fae 0x2516299849c9287) (w 0x147c4a3c53107e9 0x252e17a83149293 0x4f438fc6fb0e3d 0x253e139825c929b))) (q (q (w 0x254629a85fd0d81 0x21c44a9c4d310cd 0x85c33e85b892ab 0x2566107833492af) (w 0x20424adc1291295 0x19c4261495d8a0e 0x25862ed86c092bf 0x258e16f86d50765)) (q (w 0x1b224b2c53f097d 0x19c419d49678d2e 0x195436449698cc6 0x25b6086800e92d7) (w 0xcea4b7c5290abd 0x14841fa497185ce 0x25d632d848e92e7 0x1af23a7c74f04a9)))) (q (q (q (w 0x63427d49778a5a 0x76c126418d8902 0x230c255448185a2 0x25ee33f833a92f3) (w 0x5160a78145001d 0x238a4bec3db10cd 0x4ac498497f9292 0x26060e683109263)) (q (w 0xc324c1c37b0741 0x444007498585d2 0x25b24c4c121130f 0x1a44356498b8232) (w 0x263e34886aa931b 0x25fa306c60d0c99 0xdec193499188ee 0xa5414783a89327))) (q (q (w 0x265e08c817e932b 0x10cc2a3c4f50a8d 0xc324ccc1b30356 0x394007499b8cb6) (w 0xfb447e87cc933b 0x195448a48fd8c3e 0x1bba4d0c993133f 0x9e430549a38fae)) (q (w 0x9324d2c58f0b26 0x269e305827504f2 0x1e424d4c69f0ce5 0x268e1f680071346) (w 0x1b144d5c37d0c3d 0x8da4d6c6911176 0xd5434f49af8042 0x26c617e86730672)))))) (q (q (q (q (q (w 0xc2a4d9c3c51349 0x1f5c3c849b585d2 0x26e617a8316936f 0x26ee0c4852109f5) (w 0x19ca4dec6010b21 0xba419349bf8d3a 0x25ce29a89729383 0x3c30380350835)) (q (w 0x61c07383f504ba 0x25cc0cf819d0312 0x3c34d818c9387 0x270c04a809107ea) (w 0xcc13e418d92e6 0x1a74073825d001e 0x32435f819f033a 0x634232840d081e))) (q (q (w 0x3264b98297016a 0xe4a073c1cd0b05 0x6360d981ad06a6 0x3d21c9c6fb0df1) (w 0x195c2bf46f985f2 0x44c00746fb8916 0xbd418a89c3824a 0x271e30f86c6938b)) (q (w 0x27262a483950dc9 0x13e633984f90d3d 0x1b22497c113125d 0x27361b989cb8d1e) (w 0x9724e7c1cd0469 0x4944a549d185f6 0x275623584a893a7 0x275e24680d90301)))) (q (q (q (w 0x27024ecc6910d51 0x195c24749db86f6 0x277e34d867293bb 0x1a741fa860704b9) (w 0x25cc36086bd0d36 0x278e0e6858493c3 0x21324f2c3850759 0x1a124f3c8490bba)) (q (w 0xae41d149e98996 0x27b609b84ae93d7 0x214c4f7c9a11081 0x1aaa4f9c1f513e3) (w 0x27b441f49f58bca 0x113c2a949f793de 0x27ee33a868693f3 0x176c35449fd8b56))) (q (q (w 0x952500c59113ff 0x1bbc3788a038e96 0x1bbc0034a05800e 0xa3c1d54a078de2) (w 0x196c2464a09852a 0x96434f4a0b861e 0x283e0c381ae941b 0x284643585dd10dd)) (q (w 0x6ec4f5c37b13d5 0x214c420886f1427 0x5c250bc819142b 0x10241e44a1980da) (w 0x287601b81ee9437 0x1f5250fc3650d59 0x176c3264a218ea2 0x289620086a89447))))) (q (q (q (q (w 0x2102513c2171031 0x287c48b882d138a 0xce2514c6910a0e 0x28b610e8a2b93a2) (w 0x2102514c05d1451 0xfc44d84a2f944e 0x164401b800f0792 0x3dc24849b18b1e)) (q (w 0x28ce17a83129463 0x20b251ac5070921 0x19ca51aca350206 0x28b417d8a3786aa) (w 0x3a51cc21d04ba 0xc5445c8a3b85f2 0x28fe109825c947b 0x1a2c25b84b11361))) (q (q (w 0x290650886a89363 0x141c34888530db6 0x29160c3819c9487 0x972523c1031241) (w 0x27fc2c74a49830e 0x28d2525c5070d22 0x1aa251aca4b076a 0x1a445204a4b8bba)) (q (w 0x16ac51a8a429483 0x1b6c4294a358b5a 0x27f451a8800949b 0x7a45194a359452) (w 0x294620983c8949f 0x1a7c12d89b10445 0x11fc17c83f10ce6 0x164401b800f0792)))) (q (q (q (w 0x27fa4d8c05d0b1e 0x26c24ffc6910a0e 0x28d44ff859103c6 0x12142d685ab0cea) (w 0x195418649b18d42 0x287c1b2810313ff 0x123432986a8943f 0x294e328857e946b)) (q (w 0x29023c8c79107d9 0x28a45214a418a0e 0x1ab24d8c9b113fa 0xc62514c48b0ca6) (w 0xf22521c6bd0cd6 0xae44e74a55806e 0x21bc416886b14af 0x25d41874a599032))) (q (q (w 0x21bc4f5884094b7 0x40c1874a5d9032 0x285c17a882d14bf 0xe8a530c1c505ce) (w 0x19d419c8a6386e6 0x285c42988190572 0x1b4442981bb14c2 0x19d434584b70d9a)) (q (w 0x21bc2d5880113fa 0x972530c9fd0d9a 0x26fe0ed82f9137e 0x29964208a471059) (w 0x17433a800f137e 0x84c10b81c50b5a 0x26fc0f08a64937f 0x1a2c2588a61042e))))))) (q (q (q (q (q (q (w 0x20042d58675038a 0x2986366886e937f 0x27861ed821313c2 0x632532c6d10d0d) (w 0x17431685490192 0xd5c1a881b494cf 0xc020dac69d0ce6 0x24c13e40f181e2)) (q (w 0x85c1098a6694d3 0xf6c34584b5096e 0x299e33a85ab14ca 0x1ba437586fd00e1) (w 0x113c3f34a6b800e 0x278653389e094db 0xc62533c091033d 0x18b450b4a6f85ce))) (q (q (w 0x29c63018590942f 0x87412e88b714b2 0x7d433a81b5142e 0x1a2a0dac8530c5a) (w 0x26fc2d681b50962 0x16ac40089e114ca 0x1742a480c90cea 0x2972064c62d07b6)) (q (w 0x12d434541b582be 0x18b40da8a630192 0x299442982b90376 0x206433a85ab1002) (w 0x1b3434340c993c2 0x16ac33a886f036b 0x1ba400340c98192 0xe2c1d444b58dd6)))) (q (q (q (w 0x26c406488728dd3 0x1bae26f868a8193 0x1baa4d8c12d095d 0x12142d585490cea) (w 0x28f411140c98192 0x26fe09981708dd7 0x1f6c4f0c76b0705 0xfd250bc3ed0f1e)) (q (w 0xddc5104a598312 0x1b14364828d0c3e 0x299607f817294bb 0x1bc43778007119a) (w 0x6ec41682550e96 0x1bc629986c08ddf 0x21943a5c4cb10cd 0x29ce174832a919b))) (q (q (w 0xfd2064c0c910c9 0x1bba53ac52f0a3a 0x12a4461837706fa 0x28e2377c1350262) (w 0x12bc23486ef04be 0x20642d683cf0952 0x1bbe1e789b1042e 0x1bbc53bc6d110a5)) (q (w 0x32433a84cb10ce 0x19d4345880113fa 0x18cc2a946ef8b56 0x238c23b886694f3) (w 0xf3c4fb805d0a66 0x1b4437780c903ea 0x215a471c80113fa 0x132c4f7883f13da))))) (q (q (q (q (w 0x7d41e786ef11c6 0x3244fe86d11002 0x238e4a582228ddf 0x7d4471821d13e1) (w 0x1bbc02e89310da2 0x238e11489fd0192 0x24c44718a3d1031 0x1bbe02e80c90dde)) (q (w 0x238e02e89311479 0x164a498c9c50445 0x196c25649f1878a 0xf6c265899093ef) (w 0xdc007499180ba 0x27ce10e89f294f7 0x3c37281ed0c19 0x1a1c18a831b05f2))) (q (q (w 0xa3c1d489f28c1b 0x1744718931052a 0x3dc18a48e38192 0x27ce0e682369263) (w 0x11dc265805d12fd 0x26464c880c892ff 0x66a53ec05d07c5 0x25f453e4a7f830a)) (q (w 0xf3c400899113da 0x24c06749919082 0x2a0e32a86ac9503 0x1f643904a85861a) (w 0x25fe4bf8a7c8e43 0x25f253ec38b1331 0x29f409683cf095e 0x152402e83e3086e)))) (q (q (q (w 0x16ac33a868b0996 0x33a4c8c9910192 0x26444294a7d85b6 0x2a1e1e284a29323) (w 0x28e2544c6ef10e5 0x3a506c669141a 0xd944c64a8b81ea 0x19ca547ca89151b)) (q (w 0x26b2548c47b05fa 0xfb43c787db0f9a 0x2724316841d0b32 0x2a2454785090a02) (w 0x61407a46ef8dde 0xbf44e4c115135b 0x1bbc4164a8988f6 0x25fc4fe899111c6))) (q (q (w 0x1a4435740c98192 0x34404a84648d5f 0x3cc24146ef8196 0xd6429b819a91c7) (w 0x1a2a29bc5490d3a 0x16ac33a897f89a6 0x1ec06649918192 0x2a3e241867293fb)) (q (w 0x19cc29b809704b9 0x9401681750662 0xcbc19889988a6f 0x262c0cf86b50ce6) (w 0x2c241853700ba 0x21cc1f784370a92 0x264402e83e307e6 0x19d42d6821d0192)))))) (q (q (q (q (q (w 0x3c0c281ac8a6f 0x10dc2198537028a 0x3244c8805d07c6 0x1ad609681748a6f) (w 0x16ac33a85370d0d 0x2a4e26c868a8a6f 0x3242d586750a6e 0x287650e858e8a6f)) (q (w 0x164a54ac601137a 0xc0400581ef0792 0x2a541fa869b0ce6 0x2a5c23e83f4952f) (w 0x7d44f74a95952a 0x29dc34345378a6e 0x16ac33a853713df 0x2a5e0c4819a8a6f))) (q (q (w 0x2a3a29bc53710e5 0x6b44cc8185065e 0x19ca506c437141a 0xd4c078869f11c6) (w 0xf8a1a9c999035a 0x288430f48e38866 0xfcc2198a0c951f 0x2a4c34584d307c6)) (q (w 0x16b42d5805d0cea 0x14dc35080c90a92 0xfcc21b8352941b 0x2a4c34584d307c6) (w 0xd4e181854900ba 0x10cc02e897f07c5 0x16ac33a8a0d06a6 0x14dc35080c90b5a)))) (q (q (q (w 0x283623b84c086a7 0x3242d586751525 0xc0618089a89533 0xd661ac83570ce5) (w 0xd640d88351146d 0x52c0a184830602 0x134c1f183f3086e 0x17433a8a990d16)) (q (w 0x1a8406485ad0b56 0xc061a983030a6e 0xc0402e84bb11c5 0xda4355430186a6) (w 0x2444fe43518bca 0x2d614b80b486a7 0x275225dc2b70749 0x2a4c41785ad879e))) (q (q (w 0x20c433a85ab0192 0x1baa180c3011322 0x252c02e88e9132a 0xc0447485ad10ae) (w 0x16b602e89910192 0xc5417a89950445 0x215402e88e9147a 0x16ac1808a930b5a)) (q (w 0x18322d6c0c90cea 0x3c11181e7051e 0xc6c18a82f905ea 0x10ac2d68395147a) (w 0xc0447483e307de 0x16ac02e86751322 0x1a8406485490b5e 0x186436240c98a6e))))) (q (q (q (q (w 0x14de0a583388603 0x128a2d6c653091d 0x10ac2b0460d876a 0x238e2ed86368dd7) (w 0x23a618786590b01 0x137a4c8c4cb0d15 0x195c2d049a987b6 0xc4a51bc4ad13fb)) (q (w 0x199451ec6bb0b12 0x2a6634686890cbe 0x1aec33582730625 0x7a44784a9b84ea) (w 0x2a7e05480d0953b 0x1a22550c6110d89 0x1b643434aa389aa 0x16da552c6750b86))) (q (q (w 0x2a9e33a85bf0ae2 0x2aa61c2838904b9 0x12f2555c53d0979 0x130a556c47d0a72) (w 0x19fc0ac8aaf88fe 0x2ace0ac800e9563 0x1f9a55ac6510d51 0x15b42d14ab780da)) (q (w 0x1de63ed87789573 0x96417b81f10625 0x16c02e833a9577 0x2afe21a8628957b) (w 0x2b0630d861d0e39 0xc5a561c5710b65 0x2b1608f817f0052 0x972563c6110b41)))) (q (q (q (w 0xecc16c82cd13ca 0x2b26308863693cb 0x23c2565c5db0d75 0x2b361d683b305b2) (w 0x159a567c53f0acd 0x15a2568c4570a7a 0x146c2b14ad38a56 0x53c1124ad58a72)) (q (w 0x2b5e19b8339051e 0x16ea56cc5dd0d55 0x2b763078adb879e 0x2b7e26185ab0675) (w 0x2b860fa812d0675 0x2b8e0be802702f1 0x2b9633a85bf0d15 0x1b64573c5c30d19))) (q (q (w 0x2bae08d831a95d3 0xeb41d982d711e1 0x2bbe05482a095db 0x1af4578c66b0629) (w 0x122c24784fd01ee 0x19ac565858495e7 0x2bd618d8315038a 0x25da57bc21d066d)) (q (w 0xe1412e4af98dae 0x2bf60c3835a95f7 0xc6a506c4c91419 0x66a57fc0270052) (w 0x17dc35d4b01830e 0x21f4308887a9607 0x253e148894e960b 0x253a583c0530b6d)))))))) (q (q (q (q (q (q (q (w 0xecc18a831b05ee 0x2c2e091849e9613 0x15a2586c66f0625 0xe4c0034b0f881a) (w 0x16f433d85b68727 0x88419d4b118ae2 0x2c5605481b29627 0xcea58bc1ed062d)) (q (w 0x2c6617a88b7052a 0x2c6e32f869d04ba 0xcd258ec67d116d 0x1b2c58fc1f506e6) (w 0xae415b87f29643 0xcd414b81b29647 0xa3c19a4b258722 0x2ca6017819e964f))) (q (q (w 0x1afa595c56d0b49 0x32a596c5db0d1e 0x1f9a597c05100aa 0x1272598c86f0576) (w 0x15c42d84b338a4a 0xe2459383b0966b 0x2cde30785ba964f 0xcd259cc02b093d)) (q (w 0x52c0bc4b3b8716 0xfb44db877a967b 0x199c2ca49b7877a 0x2c2658483ac967f) (w 0x2d06017827703e1 0x2d2462c0311189 0x19e445b40b580aa 0x27a633b89e89687)))) (q (q (q (w 0x1a1a078c35701e1 0x19dc4c843578cf2 0x2d1608d83149323 0x14da49cc15b1271) (w 0x19f451645378cf2 0x28e633e8a38945b 0x1a37ac6f5000d 0x1bcc00346ed8dda)) (q (w 0x1bce3a38254800f 0x9523a3c74904a9 0x1d6c17942558e9a 0x1d363ae82f28e93) (w 0xfb2179c75905e5 0x1e3c1f647598f1a 0x1d763c983ec8eb7 0xfb23c6c79507d9))) (q (q (w 0x1e9c23a43ed8f2e 0x1e4e3d284748f1f 0x15ba23ac7a308e9 0x1ef42b747958f72) (w 0x1e8e3dd856e8f2f 0x1da22b7c7b70add 0x1f6438447698fb2 0x1c563ec87148e13)) (q (w 0x1e0a39dc7d90e75 0x1f643e547838fb2 0x1bce3ec86f28f4b 0x1d62179c7d905e5) (w 0x1f6423a47598fb2 0x15be3ec856e88eb 0x1f023d3c7db0f55 0x1f6c37647ab8fb6))))) (q (q (q (q (w 0x1d1e3ed87468ddb 0x1c423adc7db0eb5 0x1f5c39a47118fae 0x1cfe3eb873e8e6b) (w 0x1e1a3bdc7d70ef5 0x1f5c3a447878fae 0x1e4e3eb87928e93 0x1df23cac7d70f29)) (q (w 0x1f443ce477d8fa2 0x1e3e880068f3b 0x1d7212ac7d104a9 0x1ed4380475d8fa2) (w 0x1c163da87048e03 0x1ca2386c7b50e19 0x1ed439747298f6a 0x1dfe3da877e8e5f))) (q (q (w 0x1e7a3c4c7b50f11 0x1ed43d8479f8f6a 0x1bd63da86f48f63 0x1e3a3c6c7b50f19) (w 0x1dd43b9478f8f6a 0x1ce63ba87388ee7 0x1c0a3a2c7750e89 0x1dd43b347038eea)) (q (w 0x1c1e3ba87068ecf 0xcd2398c7750e61 0xfc446b4775945a 0x1ede0e688e88f6b) (w 0x1ee60e6893f0615 0x1eee17682eb1409 0x1ef6188830d0396 0x85c3e0c67d0b6d)))) (q (q (q (w 0x18445908ab88f97 0x1f5e33486bc8fa3 0x1f6e29287d9893a 0x160c13284010e39) (w 0x184441b48d78b02 0xaf41d148e99072 0x28b60f08316927f 0x2c864b48215001d)) (q (w 0x3a5a3c4570abd 0x1b411d4b4988f6 0x7341854b4b8576 0xb2c16b8afa969b) (w 0x128257dc3b3075a 0x19545a64b4f876a 0x2cbc19d4b5195b2 0xca25a9c67f02c2))) (q (q (w 0xa6c0654b5585ce 0xcc189429b8522 0x2aee55d82f716af 0xeb454d829104ba) (w 0xeea5accb090766 0x15fc3ac81cf0eee 0xae41d24b5b8b02 0x2d7e5a0819e96bb)) (q (w 0x2d8e0948b618636 0x268a55acab50b01 0x15525b2c46f08da 0x9e43044b678892) (w 0x1aec35e8313082e 0xc325b4c65f0cca 0x9d44a04b6b92ea 0x1a224a0c6c10d7a)))))) (q (q (q (q (q (w 0x28125b6c6770996 0x7c25b7c1f903fe 0xc4c18a803304f2 0x2dc636086bd0cd6) (w 0xcdc0e281f50469 0xc525b9c2f51466 0x97255dc2f71576 0x281a5bac2d70596)) (q (w 0xdcc1d44b77825e 0x2dee049825c96f3 0x15b430881fd0b45 0x2dfe31485ba96fb) (w 0xdfc11a81c90e9d 0xfb25c0c381064a 0x154c5c1c4430892 0x1bd45c08967170b))) (q (q (w 0x1ac033812f0726 0x13b25c3c17302da 0x152c5c18b898d2e 0x15e4361865c9717) (w 0x36c5c5863d0c76 0x1d443a786f501b2 0xc64173832906fe 0x7240e781fb03ee)) (q (w 0x59411d8239038a 0x5ba06cc0f702d6 0x38a5c5c239064a 0x1bd427384eb05e2) (w 0x19c0b4854d07da 0x2e2c3a8874f00d6 0x1a5c36244eb86fe 0x18cc5c7cb83171b)))) (q (q (q (w 0x2e4e33586be9723 0x24c04a83190c12 0x18d25cac19f1682 0x2e442a64b978bbe) (w 0x130a5c8c37f0ea2 0x18cc3654b998cd2 0x5bc117832c9737 0x2e7e05583f4973b)) (q (w 0x2bf25d0c1fd1571 0x2dd434e8ba385ee 0xc9411c4ba5875e 0x4bc4d14ba782e2) (w 0x2eae34786bc9753 0x2eb62a686c909fa 0xdc25d7c2ef1409 0x12325d8c6f30ebe))) (q (q (w 0x152c221844916ca 0x177c30b84ea9767 0x2ecc31e863b0bc2 0x3645c5806b00ce) (w 0x275c27640d98702 0x1c9c5c1846d0d2e 0x2eca275c2550ea2 0x275e035806702d6)) (q (w 0x1bd436187a30cb9 0xc7c07d863716ca 0x7413581fd03f6 0x275c11d82391716) (w 0x152c221844909d6 0x17a18fc37f0702 0x5741f0825d043e 0x3c12f80610146))))) (q (q (q (q (w 0x49408987511716 0x2e541f6869d01ee 0x13f428284ff0d7e 0x184430b88990a9a) (w 0xc7c31e863b0bb6 0x18b411480d90fde 0x2ece1bf83810372 0x73c0fd80fb1409)) (q (w 0x8ec11c8b8b0392 0x150c23e89ba9717 0x55c07a49bb8d36 0x44c0c282f908fe) (w 0x2ede0c88b2e976b 0x2dca5dccb750fc5 0x2ee65dc8b738cfe 0x6e455d83a91766))) (q (q (w 0x2e225ddc3730452 0x1c943c8818109fe 0x3ec0338b65140e 0xe045c38b8b0202) (w 0x154c224844306fe 0x2e1e5da800e8e4b 0x34c06880a30122 0x113c22087250fde)) (q (w 0x2e265d380610aa6 0x2e243f78abb16e9 0x154c22782290e4a 0x4bc37a8b809713) (w 0x2e9c0b6806b00ce 0x2e265dd8b889703 0x5045d3c0070e35 0x40407d8047177b)))) (q (q (q (w 0x2efe0b981710472 0x2de41148abb1771 0x2e241b98553089e 0xca25c4c8651776) (w 0x230c32a848d02ca 0xc625dcc54b0d92 0x2eee07b816516aa 0x2f060e785df1345)) (q (w 0x2f0e3c687c70be9 0x14145e2c4010921 0x5bc0978bc11786 0x71413581fb1776) (w 0x2eee350823b0472 0x185c5dd816911b5 0x259c5dc863d0c76 0x3ec09983929777))) (q (q (w 0x2f060b981710202 0x2f1e09780fb02d9 0x2f0403580670725 0x2f265c28bc1978e) (w 0xbc41944bcb92ce 0x2eec5e54bcd825e 0x4040e483bc9777 0x122c30c877b09d6)) (q (w 0x1e4411d8699091a 0x275c36488c30d96 0x259c2a584430892 0x21241c58b7289d7) (w 0x2f2e34c86c896e7 0x177c2f083ed0ea2 0x18ec30b861916e6 0x2dce4b384eb0c7a))))))) (q (q (q (q (q (q (w 0x2f3e0af838b0671 0x9c25e8c67f05ea 0x18bc3a8836d0392 0x1b2436586990c32) (w 0x2345b2848f077a 0x110c22487910ef6 0x1c1c3b38967089e 0x1972046c39301f6)) (q (w 0x2342a9436d8aee 0x2e145df806b00ce 0xe54350830312ce 0x21945c48bbb16e6) (w 0x36606c8724811b 0xcc0f882730751 0x211417a8a33062a 0x2214114837301b2))) (q (q (w 0x7c413986e881b3 0xbd451983150066 0x23406c8bbb108a 0x122a046c8650452) (w 0x13fc2a840d989fe 0x1c1e10682348aef 0x197430887258af6 0x176c34786370602)) (q (w 0x13f41de86c10d7a 0x5b4246848f01be 0x19c5b28a0701f6 0x1d145df877b00d6) (w 0x11242218b850f22 0x2b840b64b738aee 0x13f44b04ae1846a 0x2f4e2aa863d1713)))) (q (q (q (w 0x18225eac57b0cb9 0x196c1944bd7882e 0x2ece5d98bba97b3 0x15f430b8b65091d) (w 0x275c31e863b0bbe 0x8e400a806702d6 0x13ac5d649d7846a 0x275c0fa833f06e6)) (q (w 0x20fc33f82f502be 0x6ec42b885b1766 0x2f042bb8b8289d7 0x275c5b98bd293af) (w 0x152437384eb17a6 0x23604688650c5a 0x2d9a275c0a30365 0x9ec46249d78a0a))) (q (q (w 0x1afc0cf84a1172a 0x2d9633585330252 0x2d9e23b862d0452 0x4a40cf8b410631) (w 0x8a45b38b738a66 0x14cc0948b9496cf 0x2ece5b387eb172b 0x1c4a5b2cb6516e5)) (q (w 0x9cc0f84713800e 0x16040e783ba96e7 0x11dc5b24bbb8afe 0x2365b3808c96cb) (w 0xc540e280f715c1 0x1ea42894ae19466 0xbd45704b678eb2 0xdc1e54ae18cfe))))) (q (q (q (q (w 0x128433584130632 0x14cc09486bd0d82 0x7f42d24bd388ee 0x236046886697b7) (w 0x236e261812d11b5 0x14cc5eec1290939 0x15142a183f497bf 0x2f8e0e4858097c3)) (q (w 0x18f2563c56d158d 0x2e445cd4be58afa 0x2cb43624b9b8a96 0x185c5f3c635165b) (w 0x13f428284ff07da 0x2e6c1bf8b910ea2 0x2fa632a83269723 0x185c34c85050e39))) (q (q (w 0x259c36586c90a9a 0xac41538b9b1722 0x2e6e0fd832a9723 0xca408081fb175d) (w 0x2e765e68b9d065a 0x1dcc5d7c6990705 0x13ae0ae84ea97d7 0x28c5f6c0930195)) (q (w 0x2fc65e8884097df 0x2f444244bf390a6 0xae45f94bf590b6 0x2e444224bf39722) (w 0xa8c5f988570dd2 0x2e46432808d0572 0x214c15186e91081 0x15dc5e44bf38572)))) (q (q (q (w 0x21940468bf31793 0x4cc5bb4b919722 0x5ba5f9c32b16ef 0x2fcc19082f10216) (w 0xc863888237039e 0x2eca388c6110c69 0x23415d862d0452 0x141c4ec408d9722)) (q (w 0x2ece15183b29723 0x2fde2a4862d0dc2 0x21e45fcc69115b1 0x17745c84bfb9102) (w 0x218c42d885517fb 0xdaa5fbc2b917ee 0x30063798bff8ebe 0x1d445c14c03868e))) (q (q (w 0x1aa42aa8693068e 0x141c55a4c058d62 0x2345fb4c078bba 0xd1c3ac8bfe97ef) (w 0x1aa422184490d26 0x17740e4863d0d62 0x2ee21a3c507180e 0x2fd4283854d063e)) (q (w 0x21cc1ca8303068e 0x2f245e88850863f 0x122c08083bc9793 0x1e045c2846d091a) (w 0x11241a38bf51782 0xc7c5e485070aaa 0xe545fb808d0606 0x19443498b5a863f)))))) (q (q (q (q (q (w 0x2f261a188ba96b7 0x83218fc31f10c9 0x72411a85810ada 0xdc4033824f0bc2) (w 0x2e143a28767177e 0xdec181855109fe 0x6ec1d283a30686 0x216a5dfc89f10c6)) (q (w 0x30125fac1bb068e 0x72431b83a3051a 0x141c60385dd068e 0x141c5fa855097ff) (w 0x2e125dfc303177e 0xa343a88c050a02 0xe8c31b835f06ce 0x21542ee81bb074a))) (q (q (w 0xc7c5df888110f2 0x1aa218fc08d17ee 0xf2a5dfc6b11806 0x2fd625084150062) (w 0x2d8a5fbc129033e 0x8a41818bbf09fa 0x177415882a70572 0x11dc5fb4c0390e6)) (q (w 0x234601886a980b 0x1ac1dd4c03863e 0x1d42604c23b0b0a 0xe8c1b54bc99792) (w 0x7245e48253051a 0x1d643b387771812 0x1aa4280854b170a 0x110c2248b5b15b2)))) (q (q (q (w 0x2d6e2ee863d0c6e 0x1ab25e4c545097d 0x2d6c4354c0b8d2a 0xc7c2428c0310e6) (w 0x2fda18fc08d0606 0x67c5a083190ce2 0x141c5b188749683 0xa9c1588bbf09fa)) (q (w 0x177411483030572 0x6ec1a34bbf910a 0x22345df8b5b17fe 0x234181831f110a) (w 0xc7e2ee89d8811b 0x55e0ab815d001d 0x1d1a1a3c1611565 0xb0c5ce875506fe))) (q (q (w 0xa143634ab384ca 0xa143654b5b8506 0x2f041f64b9d8506 0x2f063ad879a977f) (w 0x19c0b88047046d 0x17cc3d5875497ff 0x9941fe8c038586 0x21041b98bb8981b)) (q (w 0x1f9c36a8bd1174a 0x214c2a681b910de 0x17ca5d2c8730376 0x15425dcc7590f7e) (w 0x8da5d2c08d174a 0x23c41d74c0f80d6 0x2d9443e4c118bfe 0x3c1ee83f496cb))))) (q (q (q (q (w 0x19a429a81e711b6 0x1aec360827d0cbe 0xdcc47885ff0126 0xebc3f4884309ca) (w 0x2f444dd86d517a6 0x15240b18b65176a 0x236e0dc82a30452 0x215423b853317ed)) (q (w 0x2ee246dc1bb11b6 0x2fa45ad4b6584ca 0x1b125e9c2830502 0x2fa6328856d0c3e) (w 0xb0c128826111ae 0x304e3ad87550f9a 0xb0c60ac6f30ea5 0x306600f8584982f))) (q (q (w 0x2e9404688db10e5 0x2e965e0845291b7 0x1e025e0c2650be5 0x306e00f83bb0726) (w 0xcaa577c39115dd 0x5ca60ec171045e 0x7145374c1f803e 0xd243a48a0294df)) (q (w 0x236e46d85509843 0xcb2611c6590b49 0x1972612c2830502 0x30a630f8c278ada) (w 0x30ae2f582630d61 0x1bee2f483b70df5 0x42a616c35f1815 0xd0c60b47138e26)))) (q (q (q (w 0x6e44c688bb173a 0x236c61585510376 0x1242d248db811a 0xa141408ab89857) (w 0x1ac0808172985f 0x30ce2b685809863 0xe4a60fc06b183d 0x73c0b9817101ae)) (q (w 0xcc0f84c358462 0x30ae0238c2a986f 0x8c432c8c0d0b01 0x30e60b88c1d184a) (w 0x2f0261dc3f90775 0x30ec2c28c3d87fa 0x281c1c987c30f02 0x30fe2b6857e8f87))) (q (q (w 0x303a60cc1cf1831 0x1efc3e484b5186a 0x5cc07b89b8981f 0xfac1f484529883) (w 0x20fc36a884c9887 0x100c5dc4c4590a2 0x2ee646b858104a2 0x311e1ff84030b09)) (q (w 0x281c3d780fb0a25 0x11d2624c7910eba 0x36e24384e701b6 0x144c02680fb0969) (w 0xf9c1f584270846 0x36c32e856d0c3e 0x22da213c7a502de 0xdcc1a48427025a))))))))) (q (q (q (q (q (q (q (q (w 0x1a643d386c90d8a 0xb0c60b87550ea6 0x984118822b039e 0x300a213cb9d0cfe) (w 0x57c19f4c0384ca 0x313617a8c4b8cfe 0x1d541a580e30dd9 0x60a627c2c3182e)) (q (w 0x1bb41dd80e309fe 0xe0c3b587230ef2 0x5ac0b48c4f04a2 0x7d411b806b00ce) (w 0x195c3648373189a 0x16042c286590ca2 0x6e42138c471806 0x30a2213cb9d011a))) (q (q (w 0x1b243628c210842 0x1a6406b87a501b6 0x305c0b881730ea6 0xc0c13082310586) (w 0x1de461d40db973a 0x187c60987cd09fe 0x194460f86c50842 0x36c61985810b0a)) (q (w 0x154c1fd8b9d181a 0x1c8e0368c4081b7 0x259c36486511771 0x8dc0fa833f06e6) (w 0x5c40968723038a 0x154c06d806d088a 0x19fc17a8b9d084e 0x1e9604688db188a)))) (q (q (q (w 0x2ee6099812f0dd9 0x73c16181710eaa 0x3072609c2610462 0x161432c8c1f1752) (w 0x2ffc6238b650b02 0x1224559857e9753 0xcb419583210cb2 0x1d5c115823102de)) (q (w 0x1d545dc82610586 0xb0e13081cf0586 0x187c3e687790775 0x1ebc3be83ba8643) (w 0x122419083eb0a26 0xcac117816f1832 0x5a41928236845f 0x194436486c5045e))) (q (q (w 0x30cc2c085850cb2 0x6e41618c471806 0x108430f422f97a6 0x307c50386c50f9e) (w 0x16145ff812f0ca2 0x304c61c8c330b02 0x15fa161cbd3181a 0x2fa4190cbbb0912)) (q (w 0x303c3c087d5187a 0x1d5e1fd822b186a 0x8dc5d4832512cd 0x4cc09787578eae) (w 0x1b4222817102e6 0x2f4c11785530586 0x236c04683030f4a 0x2eb41b983ac8f4b))))) (q (q (q (q (w 0x8bc2138851107e 0x152c3d2808d0606 0x3044360422f91b6 0x154c16180da884f) (w 0xb0e33586bc81b7 0x3dc3918a4310a1 0x1f0a391c06d02e6 0x1f0e60c85850912)) (q (w 0x30f43df87150281 0x1c8c0e28bff0f86 0x5c40b980d709fa 0x4cc3ab471580da) (w 0x5c40b980d70e2a 0x154c06d806d088a 0x1e9446d808d173a 0x100c5b240db845e))) (q (q (w 0xddc3e689c6845f 0x30cc328871d0eb6 0x1f2238acc470b02 0xc6a391cbc10ea2) (w 0x8c40b9875781ee 0x259a3d2c1bb038a 0x8be391822f06ee 0x1604619865114b9)) (q (w 0x1c8c2c0422f845e 0x1b2c36283770ca2 0x1e941fd822f0842 0x6ec46d808d0aa6) (w 0x36e06d82ad054a 0x15fa117c3771795 0x15b461547a58806 0x1f3623b84a08f87)))) (q (q (q (w 0x214a4e3c5db0d71 0xa8c45d83730752 0x154c21086c49567 0x17ac13186aa96cb) (w 0x42c3ac870e9753 0x73c0b8817301ae 0xddc1d0410b8462 0x1c5438e86a7175b)) (q (w 0x2acc0dd8b650216 0x140428485070606 0x42e3488ba916b6 0x1aaa2bcc5790cb9) (w 0x42c06d471594a6 0x36e435808d11b6 0x26fa085c5ff03e1 0x7411b48db80ce))) (q (q (w 0x3ec070848c937f 0x2ace5b2871c94a7 0xdf41d283a30686 0x1a941d283670746) (w 0x1a961d285090a02 0xe8c1d283431761 0x8343a287809753 0x311c5ff8c331812)) (q (w 0x2ea40e4826f046a 0x1ac11d4ba9874a 0xdf41d14bb9839e 0xc0c3528ba91777) (w 0x2ea6116832a8d4b 0x1a961d1837b0d49 0x83439e8b650eb5 0x30cc2c0865117fe)))))) (q (q (q (q (q (w 0x2ec40e4826f046a 0x13fc28285070686 0xe941d1837d0606 0x5b25e0c0db0d4a) (w 0x8d42c283250912 0x1d8c1b881c904de 0x2f045e388db000e 0xd0c5dc86a50a0e)) (q (w 0x36c18183a50746 0x2f0660288648d4b 0x1b543c88bab16c9 0x2f025d5c87310de) (w 0x2b844204be989fa 0xc845c04ae181b6 0x1afc21085db0d96 0x2d9434786510aa6))) (q (q (w 0x281c25a87910eee 0xc8646d84fd10c6 0x2f1c46d8a071755 0x30c45e383211862) (w 0x141c28284ff15c2 0x36c04686a517d2 0x6ec429432189fa 0x11dc09484a08d4b)) (q (w 0x1b54171842695c3 0x109e439886f0fce 0x109a5c0c3730d91 0x2fa428386a50372) (w 0xc8604684fd0642 0x28405f4bab8aa2 0x2f1e1a186c8817f 0x281c137876106d6)))) (q (q (q (w 0x194c23786a90d5a 0xc0c033816b091a 0x2e2a5f4cbb90376 0x263434886c90686) (w 0x2fa411c8bf103ee 0x1a940dc84271717 0x36c0468bab1782 0x1a6436344278642)) (q (w 0x2fa6167825c9783 0x33a5f8c6a51755 0x151422d81ad032a 0x2ffe0ae80a307ea) (w 0x300e055845b019d 0x2ffc007809107ea 0x14c428f82e317ff 0x6e43f3886f176a))) (q (q (w 0x2e2e5c58864980b 0x14d42908bb517fd 0x21bc3f3887305c6 0x2e2e0dc8c051716) (w 0x116c31083db087d 0x2fc25ffc5450156 0xc842138bab1716 0x17c2046c0db011a)) (q (w 0x9f206dc78d0f8e 0x21aa190c0930bfe 0xd9c502408d811a 0x2e2e34e8afc884f) (w 0x2eb2046c08d10cd 0xab43a74bab86be 0x8742d94bad854a 0xe2c1d54bf18c46))))) (q (q (q (q (w 0x301454d8c36980b 0x3002604c94b1466 0x1302606c37f0702 0x1c72607c67f068e) (w 0xe3c12e4c11845e 0x306634e86be9827 0x187a4cfc99f0651 0xb8c1d74c1d8fa6)) (q (w 0x30a630786c4983f 0x3a61ac091019d 0x884263847f024a 0x57c4a5833b0192) (w 0x2d4a61bc2f50cee 0x89412e82db0126 0x2d0c58c833b071e 0x19dc1148c3702be))) (q (q (w 0x2fb261bc2f5156e 0xe3c0d4825d05b6 0x30dc0af8b431632 0x6a655b80610cee) (w 0x127424f84110795 0x30e60058117186f 0xfd261ec69d0d75 0x1b042fe8c419376)) (q (w 0x13f42828bbf083a 0x2f7a5dfc9670aa2 0x245c43984770996 0x31145df8864988b) (w 0xdec48b88730d9a 0x214c04681a91082 0x252c07b81728353 0x274c0f84bbf9082)))) (q (q (q (w 0x6a45df4c459466 0x2efe32a89928353 0x3136310897d0b71 0x310636689511881) (w 0x3104627c91710e5 0x7f443685c3189a 0x310633b89a103ea 0x131a06cc46d01b1)) (q (w 0x31040464c4d8cda 0x12720d4c1a910a6 0x1542620c4770996 0x15141fa4c518a0e) (w 0x31562b68bda98a7 0xae40af8a631685 0x6a4429886f1082 0xc7450a4a63811a))) (q (q (w 0x15520d4c1a914c6 0x2d64439444b8896 0x8a443285510a0e 0x2340d486db16da) (w 0xb64166825c942b 0x315e27e89d894c7 0x3c508812b1882 0x11dc61c86d110e6)) (q (w 0x29044394c398996 0x19b42db4a4190ca 0x113c2aa4c59898e 0x8a45ac8a408aab) (w 0xf842614c5b96da 0x11dc33b8c3902ba 0x8a44c885d30996 0x285462d86d11482))))))) (q (q (q (q (q (q (w 0xc6a0d4c08d0352 0x310420883cb006e 0x11dc2658129093e 0x1a9436d86d11482) (w 0x1f9a046c1a9011a 0x2343528a1595da 0x33a046c1a90372 0x1d9c5c141a9859e)) (q (w 0x30e634986a89483 0x267a62dc3670749 0xa64111499f86f6 0xc5262ec5b70b62) (w 0x8ac31b4b5796ae 0x3a62fc5811572 0x2540cf4c6188fe 0xb3c05480ce98c7))) (q (q (w 0x2bde1c88af698cb 0x219a633c1290629 0x28c065408d811a 0x31ae20e83f498d3) (w 0x1aec5ab810b0625 0x317a085c65f0cca 0x302262fc56d0c22 0x10bc3144c098da2)) (q (w 0x31be048800e98db 0xf2a638c1290631 0x12c1eb4c738826 0xef43bf87c698eb) (w 0xc9a63cc5f118ef 0x31f61bc8c7b8406 0x1bd45bb82050655 0x168263fc74f1406)))) (q (q (q (w 0x154c640c421083e 0x1dc03e800e9907 0x321e15983a4990b 0xfd2644c3650d55) (w 0x32362918c8b8a2e 0x323e33b84d30d11 0x324637987bf0be1 0x324e003871b0279)) (q (w 0x1a2264ac6111209 0x177431b4c978d9e 0x326e36b8b089933 0x325a64ec051001d) (w 0x128a64fc4db0cf2 0x17dc35c4ca18a4a 0x329613a82e49947 0x1b02653c38b0759))) (q (q (w 0x3a652c3b3194a 0x1441124ca9830a 0x2c4e33e8b129957 0x242a656c05307c9) (w 0x2c1a485c4d1029a 0x17e42cb4b0780a2 0x32c610d8334995f 0x17414c85af0449)) (q (w 0x32d636a89e49967 0x1a2265bc07b02fd 0x1d40074cb98da2 0x32f636686889977) (w 0x32fe0a989690985 0x32765718c9d02f9 0xf92660c44f0c79 0x130c661c4c10866))))) (q (q (q (q (w 0x5f2662c67708fe 0x332603a8cc78292 0x1542085c10b16d1 0x13c0bf4ccb89fa) (w 0x5340bc4ccd82f2 0x12d43bb83bc999f 0x334e21183d899a3 0x1c7266ac6030d7d)) (q (w 0x1b2421186190d32 0xea266bc4a90d96 0x7a42c842d785ae 0x170c3434cd98bf6) (w 0x3242d94cdb8cea 0x15c42c84cdd8b62 0x33862e4868699bf 0x1ee08c807b02e9))) (q (q (w 0x338e2df85710b1d 0x56c0074ce58bb6 0x130a674c15519cf 0x8845534ceb88ee) (w 0x33863668ce099db 0x19d42df857119b9 0x19d42df868699df 0x33ce30b86c499e3)) (q (w 0x126a67ac9330851 0x2dd41d44cf788ee 0x33ee0e28ab499f3 0x89249ac4c91269) (w 0x14943604cfd851e 0x34060928b1699ff 0x12b2681c16119d5 0xdcc4884d05826e)))) (q (q (q (w 0x15c43394d078c1e 0x342e1bd83289a13 0x1272686c36516a1 0x265a687c49b006a) (w 0xbe453d4d1180fe 0x5b2689c31b062a 0x344c2504d158376 0x346614f81b29a2f)) (q (w 0x6ca375c53d0dd5 0x19ec2614d1b8862 0x347e13c81ee9a3b 0x75a690c58d0941) (w 0x940bb4d238e6a 0x25da692c119033e 0x10cc2614d278d9e 0x132c2604d298982))) (q (q (w 0x2040ba4d2b8cee 0x34be33a86849a5b 0x34c624e8411093d 0xec2699c2b70745) (w 0x34ba1d8c2a306e6 0x16c2604d2f8b7e 0x14ac2b14d35897a 0x34e61ee84be9a6f)) (q (w 0x132c69a4d3b82ba 0x18a269ec67708ee 0x16dc2d8821f0872 0x35060ae84c69a7f) (w 0x19dc26786d90d09 0x35162fb85909a87 0x351e2fb85fd0795 0x27e24d0c1fd1341)))))) (q (q (q (q (q (w 0xf742634d498372 0x352e08e894487bb 0xea26a6c477099a 0x11042a64d4f91e2) (w 0x354e05881b29aa3 0x355632f86691a69 0x1272587cb0f0d81 0x11742b04d578a4e)) (q (w 0x356e30889109ab3 0x12726aec2df0c9d 0x17dc61e4d5f88f6 0x14f40a88d38987b) (w 0x358613d860a9a73 0x1af26b1c5710b25 0xdec1cf4d658dae 0x126c33486b89acf))) (q (q (w 0x27d26b4c409081a 0xba468549f586ce 0x13ea6b6c1371ad7 0x171c34544fb8a36) (w 0x35c615c863a9adf 0x34a6b9c11b02f1 0x192a6bac461012a 0x192a6bbc64f085e)) (q (w 0x7d411c464b8c4a 0x35ee23e84c09af3 0x18f26bec2170491 0x6f41d24d7f8bb6) (w 0x360e369892a9b03 0xf926c2c67f067d 0x149424d4d8780ba 0x362e10b833a9b13)))) (q (q (q (w 0x19fc0288053197d 0x363633c8a92997f 0x1afa6c7c5c30369 0x1cfc1064d9189fa) (w 0x365613b81ee9b27 0x26e20c7c18f06b5 0xbd4498435b83c6 0x365e1b283a09373)) (q (w 0x31826ccc8df0655 0x19ec25f84c107c2 0xf84051891898c3 0x366e14986289233) (w 0x36760f182f70625 0xcda48fc2c5123d 0xe0438e4d9f8cfa 0x13543424da186fe))) (q (q (w 0x3696366892a9b47 0x16842d28289040d 0x36a62b887ca9b4f 0x1b026d5c1690aa5) (w 0x306412e4dad8daa 0x3f408283929833 0x11ec08b86f89b5f 0x4dc46f83288df3)) (q (w 0xcc01382429b63 0x1eee3dd830c9b67 0x2c226dac14902ed 0xda43564db78da2) (w 0x36ee26e81789b73 0xba417680211925 0x36f6244830d0622 0x36a2302c6050b29))))) (q (q (q (q (w 0x2e6c0eb4da98b82 0x280c37a87350276 0x9ac3584dbf8e9e 0x12b2358c3690616) (w 0x370609d832b0096 0x25e26e1c41f07b1 0xdcc29b4dc586f6 0x372626c8b0a9b8f)) (q (w 0x1602561c21d1585 0x1e1c3e74dcb8bb6 0x243648684aa9b9b 0x187c229879f0fa5) (w 0x15441fd86c516ca 0x5ca6e7c1bb0aa6 0x19c418b4dd180da 0x3756381806e9ba7))) (q (q (w 0x1b9a48cc0771231 0x141c4734dd78d02 0x16cc21a83e29bb3 0x53c03c81749bb7) (w 0x377e0b284ae9bbb 0x378633a85c31525 0xcda6f1c77307d9 0x19e43454de585f6)) (q (w 0x106413d86089bcf 0x37ae26e81769bd3 0xdbc1de877d0ec5 0x1c43818b828efb) (w 0x37be26f8de69bdb 0x338a6f8c5330d79 0x19a42504df3892a 0x183607b860c9beb)))) (q (q (q (w 0x2a7e04082c7153d 0x19726fbc42d0ad1 0xfec2894df98d2e 0x37f60dd85509bf7) (w 0x2d9420f86530951 0x2b0e33e8ac29bff 0x2432700c2fb15f9 0x4b433784af15ba)) (q (w 0x2b7633e8335066e 0x163c701c53514a9 0x2c0c33386c10b22 0x2c3e2948b0e9c0b) (w 0x381e23b84c91665 0x3582704c4150795 0x11dc6954d618832 0x382e36a89509a57))) (q (q (w 0x2bda66ec67519b9 0x102c6b44af78cfa 0x342633a8d089ad3 0x2462681c67f1a05) (w 0x14743da491982ba 0x1bee28586fa8a3b 0x2bea3dac00d1989 0x19f456f4cc58dae)) (q (w 0x21c004808895bf 0x16d433085b8810f 0x16d60728aae8113 0xfb22dcc1cd1241) (w 0x39a557c4ff0a0a 0x14b449540e78ada 0x290c3348d209c1b 0x4a429986bd0d82)))))))) (q (q (q (q (q (q (q (w 0x128401b8c729a43 0x1af452186c10cd2 0x2002707c5330252 0x37a40cf4e11956e) (w 0x2812709c6c11bd3 0xa0c1a180d71856 0xcac11a830f0616 0x38560fe82e91382)) (q (w 0x385411a82630615 0xba448481fd05d2 0x15b40fe8909846e 0x385e0ea830e9c2b) (w 0x38660ff8067046d 0x1af270dc1371179 0x6d270ec69b0a42 0x17dc7024e1f8b9e))) (q (q (w 0x15cc3394e058d9a 0x388e20986c09c43 0xd5a52ac41114a9 0x13842b14e258b9e) (w 0x1bd430c874e9c4f 0x195417682eb0d8a 0x38a62f0857d061e 0x38ae1a18345064d)) (q (w 0x162e01b858b0795 0x211c4488ba1103d 0x38b609b816e9743 0x922717c1310955) (w 0x268a718c079042a 0x12a409889a387a2 0x177c2bf4e33917a 0xfb4281848a9c6b)))) (q (q (q (w 0x122a71bc39319a2 0x109a71cc50b144a 0x123424586ad003e 0x12d43878106884f) (w 0x38ee13081d8820f 0x366265bc11f196d 0x48c18a4e3d826e 0x390626b817e9c7f)) (q (w 0xc6c0ed82c51a9d 0xc5417b825d0246 0x390e091831b03b6 0x30da722c143001d) (w 0x113c4374e478ce2 0x37de6fb85629c93 0x1592725c52d0d7d 0x1532726c45d0a56))) (q (q (w 0xa2431d4e4f89ce 0x194c6794e518502 0x39562648d889ca7 0x2f0a72bc1030f6d) (w 0x396631a863b04ca 0x4fa72dc1b7190d 0x39761948327008e 0x397e0278053097d)) (q (w 0x160420085e10e39 0x23643634e618b06 0x398e3c583d891b3 0xfd2732c2eb118d) (w 0x1542733c45f08b2 0x1a12734c55307f6 0x379a735c6770d9a 0x19dc65e4e6d8b9a))))) (q (q (q (q (w 0x1e410a824a9cdf 0x185c30d88a09ce3 0x39d63668e249ce7 0x39de37a87430415) (w 0x37ee6fd875d0f5d 0xace5d282b30e39 0x16ca73cc8d10675 0x39ee2b882170b82)) (q (w 0x1bf273ec5f70dcd 0x1bd439b4e7f896a 0x2040be4e8183ae 0x280c39f82069d07) (w 0x3a1e2678c969d0b 0xe841d283751759 0xcac32c85a29d13 0x3a361c089c09d17))) (q (q (w 0x10447114e8f8406 0x3a460e6830e9c47 0x3a4e12580290489 0x67a74ac4d10ad1) (w 0x397c0bb4e9784f6 0x54c19c4e5f82a2 0x143274cc6710cc6 0x3a0274dc7590f52)) (q (w 0x3a06185830d003a 0x1c7448882891381 0xd8428585031b42 0xf842db4e9d86d2) (w 0x41a74fc67b0432 0xa1430f410781ae 0xce410789d09d43 0x2c5a4e8c679066a)))) (q (q (q (w 0x10342b04ea3823e 0x19f46c54ea5882e 0xba409b83289b17 0x3aa602983e29d4f) (w 0xc5468986711615 0x16c2585c123199a 0xf62689c5b300ba 0x3502755c7910f0e)) (q (w 0xf8c2dd4d4187c2 0x3abe0fe89c09d5b 0x5ba758c6111931 0x179438e4eb38206) (w 0x39060908e409d6b 0x398a75bc06d0471 0xf3c4d84e638726 0x19f42dd89b1867e))) (q (q (w 0x3aee01a83c89d73 0x3af6195865b1a09 0x197250eca1d0b21 0x1e5432e4ebf88e6) (w 0x3b0e08c81749d83 0x248a762c1390955 0x25ac1934ec78376 0x4dc5ec8d049d93)) (q (w 0x3b2e26783e297b3 0x343a72ac4771ca9 0x1302766c52508ee 0x9bc2c04ecf92d2) (w 0x5340ba4ed184ce 0x3b56146871c9da7 0x3b5e1ae83630ea1 0xb60ce802d0335)))))) (q (q (q (q (q (w 0x2dba76cc3651acd 0x287a76dc2eb05da 0x308c4c94edd8a0e 0x1bb448e4c2383fa) (w 0x39fe73f806e923b 0x280a76fc1bb0745 0x140c3544ee18e6a 0x25a42634ee38d26)) (q (w 0x19941894ee582be 0x3ba607e8c929dcf 0xe92775c5071519 0x7346194eed8612) (w 0x352e3318d4a9ddf 0x276a778c37b0d95 0xdec6ad4ef383fa 0x3bde37a87429deb))) (q (q (w 0x5e277cc5011581 0x177c38e4efb823a 0x2b8c6304efd8bc2 0x15c1f24eff829a) (w 0x3c0e25f81b31e03 0x385a782cb771405 0xbac1854f0781fe 0x3c2e30d86c49e13)) (q (w 0x8ea786c59f046d 0x2722787c1c9055a 0x272623d82fd02aa 0x4c4788c0fb02dd) (w 0x73c1dc85829e27 0x7fc1e98b2a9e2b 0x3c5e5bb816c83ff 0x2f0278cc10316d5)))) (q (q (q (w 0x394c2544f1b86ee 0x142c3544f1d883e 0x3c8630b863a9e3f 0x281a791c2870471) (w 0xe7a792ca0303f6 0x4d41c94f278572 0xd843554f298262 0xff42fa4f2b8d2a)) (q (w 0x365e0dd8d969e5b 0x1d763ae87af0a21 0xfc75e4f2f87fe 0x1cf275ec1370082) (w 0x1d3a798c20b0e8e 0x38e2799c37d06ee 0xac2514e3988d6 0x3cde21183ec9e6b))) (q (q (w 0x3ce636b852d0d81 0x67a543c127150d 0x19442d14f3b8062 0x3cfe3088aa11e7b) (w 0x3d06379875f06dd 0x112a761c07f1d85 0x8ac185444b8a12 0x39727a1c39f1382)) (q (w 0x15b44844ba7974e 0xbf44d64909839a 0x34ce0de8d329e8b 0x26327a3c053098d) (w 0x4145034f498a0e 0x3d36211863a9e97 0x1bb43c28dc307b2 0x22f42548131026a))))) (q (q (q (q (w 0x4d40b74f4f88d6 0x12c11c4f5180ce 0x12b47a9c3d90082 0x1d6c1f687851e52) (w 0x3d5e0db893e9eab 0x12a47acc049020d 0x1c927adc46b117a 0x1a5c5c6865d0c32)) (q (w 0x1bb43ad874501be 0x1247a987850f16 0x1c9478e8f4c8e4b 0x8411d47258952) (w 0x3d4c6e18f4c9ebb 0x12a402483930f16 0x14427a6c46b117a 0x3cca7a9c423120a))) (q (q (w 0x4e47a64f5f8dea 0x99c3a74f4d917a 0x8ec37a82870686 0x4d41d183a50472) (w 0x12b27b0c16502ce 0x3d8e794839307a6 0xef43bf8f330d95 0xd241a2839e9ecb)) (q (w 0x1b4c4bb4f678e9a 0xd3e1a784ec92ef 0x1e961db87a50915 0xab437a822f0e9d) (w 0x290a7b4c1ff054a 0x19727b5c6d30a5a 0x3d9c2888f6d89d2 0x3d9e7b186f50f66)))) (q (q (q (w 0x2b027b7c46b1c65 0x3dc655c82350392 0x3dba7b9c1311179 0x24127bac1ff0a06) (w 0x3de62548f778846 0x3da27bdc54107e9 0x11ac24783b91ee6 0x3d9e2358f669ed3)) (q (w 0x1ecc2884f739ee6 0x3dfe1f585109efb 0x3e0628883eb07b1 0x1a5411b857d0d55) (w 0x1bd439e874f041a 0x5cc09a839d0dda 0xab41dc8f1302de 0x3e044ea4f83854a))) (q (q (w 0x4d4794878b0f66 0x123424783ff02de 0x3c4c7b34f8188d6 0x123424783ff0606) (w 0x118c2b44f1388d6 0x1b4c7898f67956e 0x13f47b48f7510e6 0x13841dc848d07fe)) (q (w 0x12140b18681094a 0x15b4235848f10d2 0x3dd47b94f1383fe 0x7fc789886f0572) (w 0x12341ff83030ada 0x3c4e235848f0772 0x21cc7c086d31ecd 0x21a4235848d09fa))))))) (q (q (q (q (q (q (w 0x11ac7bc8f549ecf 0x3d5628183b907fe 0x14ec2a0809507e9 0x184231856101a6) (w 0xa8c15b8f830fce 0x123427e8f671eaa 0x1a0425284e10772 0x123c434848502c6)) (q (w 0xae47a74f5588d6 0xee47898f5510de 0x373a789c46b091e 0x93c76886510ada) (w 0x3b7c1d2834306e2 0x370c25443718376 0xdc47b485531b9f 0x5cc036848d0a0e))) (q (q (w 0x1bd43b28f290f16 0x6ec0b681350262 0xdc6235848f0772 0xae47a788ad155d) (w 0x6ec0b68f2906e2 0x11ac24783b9091a 0x20641818f1306e3 0x3d841178bac9e27)) (q (w 0x22f47a7c1350dea 0x3c4e78980fb0202 0x154420f84ff0f21 0x11ac2a984a91cd2) (w 0x6ec09a8a071eab 0x3d9e2f586aa9ec3 0x3c4e70d8f131031 0xe2c19a82a31af1)))) (q (q (q (w 0x35e642888630dd2 0x19743a6834912d5 0x4c4181848d09d2 0x3da6235856d117a) (w 0x13a42c18a6f0cb9 0x1d32537c0f70912 0x29bc6fc8655069e 0x3dbc7b4846b0606)) (q (w 0x15b478a87a50dea 0x22f409a813108d6 0x5a45ce8f22869f 0x1b2c2a986990706) (w 0x1a842888a6f8d8a 0x3dce1a4874c9ed3 0x3dd633e838b116d 0x12341ff8f131ed1))) (q (q (w 0x1bb43b58f290f66 0x398c211841f07d6 0x4c409a848f0772 0x11ac254834f117a) (w 0x21447ba88629f03 0x3e044828f75914a 0x123c1dc8e630846 0x4b423584a91e26)) (q (w 0xd3c45e81350262 0x8ec140820c9f03 0x108c7b44f83846e 0x3e0c0e287569ed3) (w 0x4c408086ed0e7a 0x4d41a78f8102ce 0x14ac1fa434f917a 0x3ca455747578a36))))) (q (q (q (q (w 0xe4c033816e9f03 0x12c11b4f859e52 0xd3e70d834e9f0f 0x140c40f8d65104d) (w 0xee47948f6f155e 0x11ac246848f09fa 0x19f4411865f026a 0x2054096838b116e)) (q (w 0x15b41e887a51372 0xe2c45b867d1046 0x11ac45e84a9025a 0xd3c40a8f13102e) (w 0x3c4e36b8b70869f 0x1b5c7b7c52d1c4d 0xd3e70d834e9f13 0x2abc3628beb0d95))) (q (q (w 0x4d40988cd09f17 0x1b127c7c3ff1f1b 0x3e4e35f8f918d1e 0x1b2a706c6d31c19) (w 0x8ec2cf8f958736 0x5c0108c31046e 0xab45014f9799a2 0x3e0c11d82810e7e)) (q (w 0x3e3c00b8021046e 0x3e6609a8137045e 0x1aaa7cbc3ff1f2d 0xfac2888f9b8d2a) (w 0x1e242f883d90e8e 0xae415687a70f56 0xe74140873d0e86 0x8dc7c1823b0376)))) (q (q (q (w 0x3e3c00b80211862 0x123c1ff88531f2e 0x4dc23584a9091a 0x3e5e45e81350262) (w 0x142c245840113b1 0x93c1064e379c6e 0x3e0c71d81d90472 0x3d3e0988f4e9f3b)) (q (w 0xd3c7cb810110a6 0x1a3c5504f97917a 0x211c2fb8af9109a 0x3e2c7cfc6e91092) (w 0x3e2e27e83951f26 0x8ec0fc859f0546 0x334400b8021046e 0x4d4098813707a2))) (q (q (w 0x123c1ff84a9117a 0x3da27d0c46b091a 0x1db41ec8dc307d6 0x1d0c39f87a70f12) (w 0x5c0108f830e7a 0x4d409b8fa11f1e 0xffc1ca84a9117a 0x1db6235848d091e)) (q (w 0x1e9e1ca89051af1 0x3e0a7b4cb3b10a1 0x108c7d0c3ed0e8a 0x3da428187a70b3e) (w 0x5c010823703ea 0x123c1ff876d1f1e 0x4d409b812d091a 0x1db623584a9117a)))))) (q (q (q (q (q (w 0x2be44238aaf0aa1 0x252c0e283190cd6 0x3e7c79c88468f4f 0x122c66883f90a9e) (w 0xa042cf82a31f16 0x252c3d382370476 0x1bd439b8f9d07a2 0x12a418186ed0e7a)) (q (w 0x38dc6bc454f88d6 0x1cdc7ce83d10a9e 0x3ca437686f50e7a 0x3dc080816502ce) (w 0x4d47cb83950eda 0x12a409681370262 0xd3c181846b117a 0x153e0f6800e869f))) (q (q (w 0x1b1a3b6c1fb1cc5 0x38ec11c47a786f6 0xffc6684d79846e 0xd3e1a788189c6f) (w 0x5ca71dc01719a1 0x61c0d54f69802e 0x23642cf832c9f17 0xbac768836e91b3)) (q (w 0x3e5e41581cd0622 0x2e347cfc59f139d 0x3e5c1178bad0e9a 0x13a4731856d0cba) (w 0x1bd43b2851107d6 0x3e8e7bb83ec9f2f 0x4dc7cb8fa58a06 0x123424783ff026a)))) (q (q (q (w 0x11ac2548f850f66 0x22f47c788bd0262 0x3e16235848d091e 0xbac7cbc2631e81) (w 0x20ac7d3ca5f0622 0x3e642cf86ca9f53 0x22f47d484a90736 0xa04235848f091a)) (q (w 0xcd432a8b809f33 0x3ea6415883f14be 0x3e647d4839b1175 0x30c411b823b03ea) (w 0x3e141dc80170042 0x4dc096846b091e 0x3d3c4154f85917a 0x22f47c281030202))) (q (q (w 0xd045314f4f869e 0x1974564874d1072 0xebc2ed856d0546 0xfac2748f391cc6) (w 0xe2c37a846b0a22 0x20cc41e86d71052 0x4d479487b3026e 0xffc25488bd0262)) (q (w 0x3e16235848f091a 0xc4413782eb06dd 0x3e1472b81cd14be 0x4c437a8765072a) (w 0x22f47c788bd026a 0x3e16235848d091e 0x3e1428183ff1f45 0x22f4794848d091e))))) (q (q (q (q (w 0x1d027c2c46b0952 0x1d062ed8f9d1592 0x1d042ba8a631c25 0xebc0cd82a3030e) (w 0x20f436b852d1e72 0x1d06414838b1066 0xd0c7ccc28d0705 0x3e944c689051176)) (q (w 0x24127d1c3950df6 0x3e8c6bc8f9d0b3e 0x3dc08181670e82 0x1cf43b587371f0a) (w 0x4dc79486ed0dea 0x12a445e81350262 0x1b5c1d7473788d6 0x20a4419883d0716))) (q (q (w 0x1d0615183951f4e 0x24147c2c59f1f05 0x11ac2548fa50e8a 0x108c38e4fa3846e) (w 0xf4438e4fa5920a 0xa047d187409f4f 0xffc01082370476 0x404035848d091e)) (q (w 0x4dc09a8f4f0e6e 0x1cde1a7846b117a 0x29ba3a0c6f50e99 0xdc46e18423026e) (w 0x38cc3c58aaf0ed6 0x4c479486ed1f1e 0x123c45e84a9026a 0x11ac246850509fe)))) (q (q (q (w 0x39643a28f8486e3 0x2f9a3a6c23707da 0x1b5441c874d0846 0x20ac151838b075e) (w 0x840dd854b0476 0xdc40358c310772 0x13fc2828507107a 0x12a4246848f09fa)) (q (w 0x4dc414813508d6 0x5947aa4371917a 0x4d41b88101140e 0x3e0a1b8c8bd0262) (w 0x1cf4719841f1b56 0x73479486ed155e 0x4d409881370772 0x13fc24784a9117a))) (q (q (w 0x11ac081848d0a0a 0x98c1408f4094df 0xc4411b823b05d6 0x6ec7c6802114be) (w 0x141c5378e3b02e6 0x40c246848f0a0a 0x22f4098813506e2 0xdc61a7873708d6)) (q (w 0x1cde1b181d30621 0x1b2436584e91e6d 0x36ae37a8a6f9e66 0x40c1dc87371e52) (w 0x38ce09a813107fe 0x297c188839912d5 0x38ec0b98f8f0042 0x123c1ff88171c66)))))))))) (q (q (q (q (w 0x12a44098103091a 0x22f409a813108d6 0x298a72cc371069e 0xa8c56488251716) (w 0x19741d785db05ce 0x209c2b686d71e72 0xfac27485031cc6 0x4d409884a9091a)) (q (w 0x4dc40a8e590716 0x40c24783b9117a 0xd3c23583711026 0x2e2c7a983ec9717) (w 0x207c254848d07fe 0x123c1dc8f290f66 0x22f423588130206 0xcfa5c5c371069e))) (q (q (w 0xebc32f89411412 0x3e9279bc6d70d7a 0x3d3e48288bb051a 0x209c7a9c50306d2) (w 0xc4417382eb1e6e 0x2e2c7c7802114be 0x4dc40a8e590716 0x13f445e84a9025a)) (q (w 0x40c246848f07fe 0x207c1a7846b1026 0x6ec7aa4b8b86e2 0xc34127836e9cb3) (w 0x1b2c32a86990706 0x1d942118e590d8a 0x1bd45038aaf0ed6 0x123c1dc8f290dda)))) (q (q (q (w 0x11ac24685070952 0x22f409b81350262 0xd3c40981031716 0xa3450b4e5986e2) (w 0xbac362896b0846 0x840dd8a5f0caa 0x396471d8f8d02e6 0x12a409b8131026a)) (q (w 0xffc5c584ff117a 0x204c081848d091e 0xd3e235834f06e2 0x1f4c5d687250c3d) (w 0x19742b683d90f12 0x24541be8c9301be 0x12411786c9171a 0x13a442983eb0952))) (w 0xffc45e834f08d6 0x3718772 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(22,14765211781),(61,84122707042437),(67,92369178460297),(68,1071984270166769830),(70,8412530502476195242009),(90,113260906021007),(95,5476443726140886613743508215889926),(100,1121523314164293729),(108,53332421550148),(109,33853944789827131569438764),(115,463926291520200745),(120,100067639189659),(131,1918569482702643314692),(133,9445872512250003497128),(162,100615582834820),(171,14429642884),(198,8191219159922732351630),(199,1126004372998078611),(212,8892267488467496321164),(218,1139547611433148648),(255,463926292795170823),(279,532539),(298,220455974060076),(333,860283745827127432),(345,2271852729299684337512623165022254),(353,140754468700339),(363,106115624181905),(377,14351828127814722674706),(384,8188207151),(399,68727060865116),(400,9335137965575863828625),(410,104465886920854),(414,382835107532316694),(419,118209782145156),(423,756671263690891289),(424,563017031214342189),(425,936832844864536709),(427,140754200363191),(428,1108009767241474203),(429,1031424932129874068),(438,4501496501875354673202),(440,31904879643263412745834161607721656361),(457,224851335888900),(472,140750440882225),(494,74357129229057803783684231),(502,224306412503116),(531,20771662115917615945649282286008549382),(549,563003284902903825),(570,14351972260597132320786),(576,8560158544446727987336),(602,213856219611140),(605,292766963879641105),(607,999917878962077846),(610,3285287),(629,999917327528108167),(636,76171403451734880096239771),(637,9224385468831423414426),(654,9445872508950864920789),(667,1121500773102272665),(675,1008928926440472731),(679,1031423831544316038),(682,508960090381090833),(695,213861857525859),(699,53332421550112),(700,4501496501875354517541),(709,128106796458149),(726,67625669918740),(730,9076770979995400183955),(732,454893802491289620),(770,8449626711987856973988),(774,990910679572062229),(805,77380144848956864486310063),(850,105559626096665),(855,68726725247036),(856,563000534513369133),(858,84122572750871),(884,12953510064),(885,8302025743849005637831),(886,216055242866692),(887,72543814246061062355009672),(888,140754468831445),(889,213858904293420),(890,222652312633348),(891,3318039),(892,959366236768223379),(893,68726255427661),(896,3318025),(897,3350793),(898,3318029),(899,727939572700668332718904606726),(900,3186959),(902,3318031),(904,62129655570512),(905,3099287203109908037636),(906,563009333827764284),(908,3252503),(910,3320765255823988736044),(911,3350807),(912,3186971),(913,307042983687456031321362907180),(916,3318043),(919,3318049),(920,3350817),(922,3252517),(923,454899300049461268),(924,3350821),(925,3186983),(927,3252519),(928,17531416866987303042596868),(930,3350823),(931,216057927548972),(932,14646976032994075500562),(933,136903762026582),(934,11327897817546116802399929821026015628901727928326),(935,222105241501740),(936,224854020571180),(939,15101305038),(940,213861052039244),(941,216060075294796),(942,4575224926977527496780),(947,3350845),(948,3187007),(950,252563344687385440337195581444),(953,3350847),(954,1040435979809554582),(956,3219781),(957,3252549),(958,2515266401832800720248480370884612),(959,3318085),(961,3187015),(963,3252551),(964,3318087),(966,222657145061452),(967,14942268070955837972498),(968,217709342736460),(969,14647120165776485146642),(970,218259904036963),(971,224307217989731),(974,3285329),(975,3318097),(977,222108194734179),(978,454917444139106381),(979,67077591801911),(981,3219821),(984,3318109),(986,9187514495383337353363),(987,486444288650321940),(988,454900949786730537),(989,18135842856281024290144260),(990,18135842856281025699545094),(992,8560329705973257527462),(993,56631627014151),(994,3285357),(997,8560329705973257527465),(998,990910129817288852),(1000,824241202765029477),(1003,140754468700371),(1004,9445872497405791477908),(1005,9445872500154570547348),(1110,56630687973455),(1111,139105000063189),(1112,689131017068421254),(1113,84122438606985),(1114,12148121733),(1115,1107989974220185750),(1116,12148088965),(1117,1024062),(1118,5839167510),(1119,95118830026900),(1120,563009333223923780),(1121,679998),(1122,108313439240333),(1123,382838957232504857),(1124,382838957366747161),(1125,68725986926624),(1126,136903760986196),(1127,2028384578034299038793861311807492),(1128,1071984270166614182),(1129,391843406298685460),(1130,67077793439806),(1131,250093509938992619872183500836),(1132,463909798443147286),(1133,247720521641435143),(1134,15101321420),(1135,5838888982),(1136,117107988676740),(1137,130299712094256),(1138,34088551882774),(1139,50583374045204),(1140,1080990366486618164),(1141,10268893316),(1142,8744711522236567945300),(1143,1157562001754161216),(1144,12953575596),(1145,60480052568134),(1146,136903761535060),(1147,119305065365528),(1148,119307280253024),(1149,119305065463832),(1150,33854018585810625662386222),(1151,119307280056404),(1152,119307280056406),(1153,968378385771675798),(1154,1024110),(1155,8389255183),(1156,3800484172986658922534),(1157,1108009217821393049),(1158,7382687766),(1159,7382687814),(1160,8389509182),(1161,837769048171552933),(1162,8187813943),(1163,8389140535),(1164,1040449722765156487),(1165,16577372308),(1166,3172948079714691497988),(1167,106115355779241),(1168,30240126828564),(1169,35737819283488),(1170,1139548159443837069),(1171,84122639433780),(1172,9150274193224595308596),(1173,1153060609002873052),(1174,140754200232119),(1175,1482899),(1176,12148162581),(1177,5839118351),(1178,1013430876867567764),(1179,855784545856962695),(1180,106115154387079),(1181,1107989974219931795),(1182,59848580340445931772117127),(1183,508942496181780497),(1184,1153060607593160878),(1185,7584145470),(1186,1139529467276443796),(1187,121510666346702),(1188,14832804046),(1189,12282405012),(1190,15089679859869974413318),(1191,105015844151461),(1192,140754468872397),(1193,136903761535062),(1194,119307280253014),(1195,8781695141206178586793),(1196,855784546259771542),(1197,14295687349),(1198,9297843613625530097688),(1199,9076770979995400429718),(1200,140754468700269),(1201,139104395731113),(1202,1013428677844189334),(1203,745534),(1204,116010759012502),(1205,507955),(1206,84122639843460),(1207,77380587521269540660576461),(1208,1107986124788383795),(1209,16980353230),(1210,46733808001044),(1211,139105000104161),(1212,5838979094),(1213,968374537145335958),(1214,127007486173270),(1215,1121531562716487833),(1216,454896551270359060),(1217,35738154885152),(1218,32989040254996),(1219,959350843269759108),(1220,117108257235078),(1221,10268876934),(1222,8389361724),(1223,8389492796),(1224,136904768676053),(1225,35737819299878),(1226,12953444519),(1227,118757524570245),(1228,8265105224756295286926),(1229,45633759518740),(1230,83023128215684),(1231,4362526742),(1232,56629211357225),(1233,255042852133805447216663412740),(1234,76171182117838041390874820),(1235,76171182140357687318487176),(1236,69823731201487537983512728),(1237,110620845065366719391342655),(1238,945853788350218387),(1239,310770916827136005),(1240,74356280566225577107046487),(1241,623994323909329235074650570885),(1242,32989040255012),(1243,3689754181594427990020),(1244,12282404885),(1245,16980336855),(1246,9335097462319832735908),(1247,184668476852469765),(1248,34088551882790),(1249,12147925126),(1250,12282404998),(1251,1153060609606778989),(1252,14295687315),(1253,2056254),(1254,2056383),(1255,454892702644117542),(1256,9187334333253415149718),(1257,12282404997),(1258,5839167558),(1259,508960089911697440),(1260,8389492828),(1261,35737819324454),(1262,54431530385428),(1263,9335160511064878760114),(1264,14462535618802949210158),(1265,486444289657053225),(1266,140753663172791),(1267,8855464076159572877366),(1268,1153058409375523029),(1269,508942495712092192),(1270,47833453879321),(1271,1139547611433074752),(1272,8560320698775009263749),(1273,454892702174330888),(1274,563017031214440493),(1275,47833453846550),(1276,62128916791313),(1277,140754200363239),(1278,60480052420678),(1279,67623992074260),(1280,70126147164337935236415580),(1281,217707194990636),(1282,2140029502323630850052),(1283,218254266122244),(1284,140750441799847),(1285,414377898519330836),(1286,9076811516241478590614),(1287,122058542899350),(1288,131956697178221),(1289,4169401045560032829465),(1290,17181450256),(1292,184665178586136593),(1293,116562259910788),(1294,71335183677961894102401192),(1295,4612100396326712680473),(1296,201764276387884),(1297,8892402627796626964589),(1298,563017029805252677),(1299,127005875298344),(1300,563000536661000252),(1301,9076653868811292082326),(1302,815249400431542405),(1303,127004800630824),(1304,81919790981188),(1305,12282405028),(1306,563009333223923732),(1307,495452589698629654),(1308,69823804956922690162450582),(1309,99517815898244),(1310,77380587633865579530985650),(1311,1040433780048076967),(1312,1427703210793713745),(1313,9445872497403442266260),(1314,14765482124),(1315,382836208453320729),(1316,11678351515),(1317,563017031214735452),(1318,141303956250688),(1319,125906363785389),(1320,130306356584580),(1321,414377896640176147),(1322,121510263562405),(1323,4169419059958408093734),(1324,13826097307),(1325,382843355278901268),(1326,4501510013223724130348),(1327,382835108740366361),(1328,141304224751728),(1329,132504104681649),(1330,238708374114467845),(1331,120956212355205),(1332,1062946280693858449),(1333,1475820599486753849348),(1334,79172421296209),(1335,123325338988780284690309164),(1336,9335097462319832473764),(1337,30240126844950),(1338,139103053717710),(1339,141304224751680),(1340,508967787298168864),(1341,108312969494662),(1342,8892267487367984693388),(1343,14765162643),(1344,936845491127328910),(1345,68725651243059),(1346,563000534983155732),(1347,1031445275444158597),(1348,117110270509203),(1349,63475173264295088192798852),(1350,68725651284021),(1351,33854018585804027250196524),(1352,9224480046622218576019),(1353,1121531562716471449),(1354,23112737947774411899109361344386833404154432815272),(1355,14765744276),(1356,9445872513349582520501),(1357,1153060604975915181),(1358,1031430430359199909),(1359,936844941103145105),(1360,8188207207),(1361,1153058410315129045),(1362,136905372786913),(1363,1121523316177813670),(1364,106115691372716),(1365,74357239914028594649227462),(1366,9076811514592278274246),(1367,1837521980522930254),(1368,972895730301067411),(1369,302086689357514680561196957728),(1370,563009333827960868),(1371,79167588868105),(1372,60480052568102),(1373,125356876406952),(1374,1107994922022486151),(1375,131957435981998),(1376,4095641104608263618604),(1377,8781695141208258961583),(1378,972877037260972165),(1379,62129320009798),(1380,62129655570480),(1381,140754468946029),(1382,17181843649),(1383,1153045214162247888),(1384,9445818456959042117839),(1385,1153045214162190541),(1386,1153045214363582679),(1387,609136019573621941037767655577),(1388,563017031214735420),(1389,9076870067985174544455),(1390,1040435979809505367),(1391,576949881743031782161245421718),(1392,990910129817288885),(1393,118757524684933),(1394,136904701681880),(1395,1153058409979633880),(1396,1121528813870391512),(1397,12148048025),(1398,17181450385),(1399,8781474434586324025489),(1400,16845807764),(1401,9445872475956522401860),(1402,9445872475960750415940),(1403,127005875388591),(1404,139104999973057),(1405,140750441865361),(1406,137451705688242),(1407,12147826821),(1408,14765482132),(1409,1153060609606951141),(1410,1080990368634101844),(1411,9076843046387410083975),(1412,140750441848980),(1413,118761551470745),(1414,15235195044),(1415,1153060607929024717),(1416,8892371100950437871782),(1417,1040432131183132807),(1418,999903582626168977),(1419,1031423832416747653),(1420,1107986125795221654),(1421,9335183005420965167254),(1422,1040435979809628310),(1423,100615380787239),(1424,7785350250756039655556),(1425,1080943079768596521),(1426,122058073038998),(1427,1153027619761283222),(1428,120957353230469),(1429,56631627399206),(1430,139102985764973),(1431,792725353370058887),(1432,131951059410985),(1433,9335065929974743187604),(1434,9076870068535266418886),(1435,9076838540037124833391),(1436,7969952822021810364549),(1437,106115154362518),(1438,118759537975444),(1439,1130533264211607716),(1440,8412706206639713484948),(1441,1121500773102297238),(1442,12148162713),(1443,77380144799411771899838671),(1444,117112149426308),(1445,508929300297359377),(1446,454896551270432809),(1447,990909030103941189),(1448,4612194980714644938793),(1449,64986515114354796263473287),(1450,98410451886102),(1451,12148162693),(1452,9445872501802294223016),(1453,8187682863),(1454,508942496047636512),(1455,1026941672595169428),(1456,1026941673467609236),(1457,1026941675615199400),(1458,67076719501344),(1459,4575211414528975290444),(1460,9445872512250809188533),(1461,382843355748802580),(1462,140754200223957),(1463,31131979875570177766735876),(1464,9445872501804106162344),(1465,1026918033095172228),(1466,106115355779217),(1467,1787959290313760772),(1468,12953452607),(1469,102266259513485),(1470,508963389520142377),(1471,609139043400997661833436709030),(1472,1564794),(1473,1837530776884428881),(1474,1837530776884428832),(1475,118209647788164),(1476,140754467790941),(1478,901211),(1479,1837530777756901457),(1480,68726725288021),(1481,139104060407987),(1482,76473413554718501061853329),(1483,508967237811044429),(1484,9261373529272213880982),(1485,247725470047715335),(1486,401455),(1487,119860458823823),(1488,69521499588933697965695072),(1489,137451705688245),(1490,4132476041012858945552),(1491,212944427136656475319624056836),(1492,2029367050631890780169),(1493,68723839295520),(1494,1819489987478298665),(1495,11732683208822041788462),(1496,4575067281746565644332),(1497,17181450289),(1498,14429888659),(1499,6494006100305684603015),(1500,454889953395154949),(1501,35737349513248),(1502,3173083187703512612868),(1503,67624327634982),(1504,7382483003),(1505,37480722248671019093557292),(1506,490942942623146004),(1507,8187781179),(1508,972895730905170070),(1509,507963),(1510,34088551653395),(1511,1108003718786638002),(1512,118210453495989),(1513,3691388975),(1514,4501460462632102674469),(1515,1080994217999442092),(1516,391851654649405465),(1517,463924642386993193),(1518,990910679573217461),(1519,1139529467276443829),(1520,14967038156),(1521,486444291670253609),(1522,4169419068205819101221),(1523,1139531659587993680),(1524,1085469776657350801),(1525,15089990630237180182574),(1526,792728651904958600),(1527,792728651904909447),(1528,74357830281905344559374511),(1529,14646962519995230396420),(1530,8412706206641659478157),(1531,1026941675615436981),(1532,68727060865084),(1533,9298185950420471021628),(1534,563012082607071317),(1535,1085494518219399313),(1536,2361457992901419450412),(1537,1085481321462112396),(1538,140750441865392),(1539,4612194980717128228900),(1540,76473745596100832851828904),(1541,68725651243067),(1542,2361467001750143008812),(1543,8191327264458147291268),(1544,3320765255824458498092),(1545,105015642800300),(1546,167679415926828),(1547,33852284393686771224117264),(1548,1139540462862188716),(1549,3099395315889445421062),(1550,14905473675745324285998),(1551,1153054008711561361),(1552,19042574141505591390339090),(1553,463909248888660009),(1554,30239858483222),(1555,549495786166698034),(1556,1958010),(1557,56631425687559),(1558,68725651284027),(1559,56631627227183),(1560,382828510462550021),(1561,59380540940324),(1562,936845489248256133),(1563,8412688192243149996164),(1564,68726725247067),(1565,1459212464192790532),(1566,1153060609002873019),(1567,59380540940356),(1568,1121517267924459668),(1569,1513271053555212304),(1570,1026921332502528168),(1571,55531578957860),(1572,2515249074903823188992562502352900),(1573,968378385771675814),(1574,9076820523440733208726),(1575,16911966263),(1576,68725986992160),(1577,122610177990860),(1578,463926291654434857),(1579,14832083052),(1580,609136625549340423124380074134),(1581,562985690770808864),(1582,609136625549358428175966994566),(1583,508966138433806377),(1584,8523395679932774531204),(1585,120960037585041),(1586,1085481871150817420),(1587,14295670962),(1588,792713258406576263),(1589,14631403599),(1590,131957436063918),(1591,80274080768134),(1592,117110136520868),(1593,130307430326404),(1594,1468220762757849127),(1595,1643868844672458756),(1596,33853944789819434383802372),(1597,463904850171019311),(1598,463906499438460975),(1599,2089231806845254059076751080964100),(1600,56631426162767),(1601,463924644199129120),(1602,92918531629193),(1603,292766964148076561),(1604,563017030878896181),(1605,1013431426489106636),(1606,123709890928846),(1607,140754200223897),(1608,33853944789819433645621292),(1609,1992356458997280194564),(1610,8389533799),(1611,1139547611433017560),(1612,563012083211083824),(1613,1139534413736353940),(1614,972869339001831570),(1615,1139547610023387289),(1616,9335065929974743072916),(1617,9445872513900143747292),(1618,633901773527633379456808452240),(1619,17181450423),(1620,10402971780),(1621,1035923583082487945),(1622,126457663250569),(1623,8892375604549394137252),(1624,855784546259615879),(1625,131404995559591),(1626,139104395731127),(1627,972877035583185029),(1628,1139547611432943809),(1629,689131017068421252),(1630,1139547611433148632),(1631,7969961814377993674887),(1632,508966138030718993),(1633,609136020532996765652402487430),(1634,1139534413736370321),(1635,118757524570247),(1636,118757524643975),(1637,14831853600),(1638,118757524668551),(1639,118761685459092),(1640,3689691126247949647876),(1641,1468234508263809030),(1642,1139548160047939757),(1643,34155475209904794563493932),(1644,8892375604550803300525),(1645,140754200436967),(1646,9187550532977523703905),(1647,1062977070912282788),(1648,1139547611433148645),(1649,1121526065091354820),(1650,1121523316177797229),(1651,100615448576132),(1652,12282159236),(1653,9076770979996407218326),(1654,9187519006128649724039),(1655,1121527164602982497),(1656,140754200355045),(1657,8188207183),(1658,495443793135919174),(1659,990910679707459780),(1660,106115624288401),(1661,743162665241452636),(1662,1035925232349929606),(1663,1153060608667295957),(1664,125906229543045),(1665,7969961830873688367239),(1666,391858252256043033),(1667,16040583293),(1668,9224493560170953719986),(1669,35737819299862),(1670,4612194980714980483113),(1671,990910679573217413),(1672,118758598451333),(1673,9076870068535266394247),(1674,436884899660742676),(1675,8117526774613701460102),(1676,1076482369484349590),(1677,999914030134444182),(1678,8523368657784919343254),(1679,1067452079008948356),(1680,1153060608197435573),(1681,14647165178680061501444),(1682,990910675546194053),(1683,139105000169697),(1684,9076770979996205965462),(1685,1121518367436087446),(1686,761192459732680849),(1687,1153058409308528856),(1688,972894631594926228),(1689,436884902143926289),(1690,9076798002144061571207),(1691,1153045214564909261),(1692,8302007728900203028615),(1693,999917878962151559),(1694,1121518367436087431),(1695,609139043437913678975786860679),(1696,9076838537839242788999),(1697,1121528813937500375),(1698,9335137996365948010660),(1699,1139543212782297220),(1700,62128916733969),(1701,1139546509908025497),(1702,139102651064473),(1703,12953452716),(1704,14026547292),(1705,999912929481638023),(1706,1130525566757953671),(1707,1013428677710069908),(1708,8892344075504718643405),(1709,68727060881470),(1710,77380144848956864553558185),(1711,990910679572709523),(1712,138554573168781),(1713,1044962122512498852),(1714,1139548159779504321),(1715,35738154885168),(1716,9445872495206566863053),(1717,35737819324438),(1718,391848905400557593),(1719,1121531562649387177),(1720,508967236401635369),(1721,118759403757718),(1722,1085480221950484616),(1723,9445818463007429746864),(1724,88255274414892394825711620),(1725,9076798003793396162710),(1726,8560329682331811217544),(1727,130299711848496),(1728,436884902009765905),(1729,1139543212245655772),(1730,7932955736241568268438),(1731,126457663250599),(1732,9335065929974743187652),(1733,1040432131183288470),(1734,1121523864859762841),(1735,1139547611433148647),(1736,139105000063069),(1737,14647174191377277050886),(1738,810740302977540228),(1739,4612122903329531928601),(1740,47832447107094),(1741,131957436039345),(1742,125906632220841),(1743,1040435979809603750),(1744,3320765255824324354092),(1745,9445854497302006997205),(1746,1139547611097506012),(1747,88859848212345678522023942),(1748,1040457421293019305),(1749,8275453398109398916796197080449028),(1750,1139543212715376833),(1751,1842018980395655174),(1752,47832917008409),(1753,792726454291046533),(1754,972861642084778119),(1755,1139547607875887252),(1756,563017029805056045),(1757,74961665921338909469622420),(1758,230282539526668469289428901894),(1759,16617114660564635238629881849370001412),(1760,391858251249369095),(1761,1468229559052197894),(1762,47833118334998),(1763,1121496924475826239),(1764,9187437930889862357145),(1765,130298906689572),(1766,3006791),(1767,12027736551054878842886),(1768,184665178586120209),(1769,116010624778388),(1770,15089544747482167164932),(1771,1157557060663509113),(1772,563003285574426644),(1773,609136625549358436973200851078),(1774,824251650810216583),(1775,391851652703002645),(1776,1121528813870293145),(1777,175378145067084),(1778,1107989974488637606),(1779,136904768684215),(1780,1080994217999433876),(1781,614085967227608346375146864776),(1782,2292152472784079615701248995540996),(1783,75264192569184845861150872),(1784,140754468946133),(1785,75264340174670879870623957),(1786,1130524467044843668),(1787,1153045214430691535),(1788,53882177339442),(1789,37480131907821365780660300),(1790,53332488495129),(1791,436896998047211552),(1792,137451705688247),(1793,1139532215988297893),(1794,9335174030110970650836),(1795,1139534415213011092),(1796,125357547167876),(1797,139104395829441),(1798,139104396026081),(1799,1153060608130326709),(1800,83572547723273),(1801,9445872508401713119380),(1802,3800484172986658922532),(1803,454892702778163205),(1804,463893304023654407),(1805,47834460512281),(1806,17181941979),(1807,1139547611433148585),(1808,9224480048822248685746),(1809,140754468577477),(1810,1153058409979240617),(1811,633900261816965561004399952024),(1812,279807395833633521174231171076),(1813,33539064520742),(1814,391843405828882440),(1815,47834258939923),(1816,8560113501852780404871),(1817,16783389926304961629831412511548842007),(1818,508962289807368260),(1819,3689767687441614946308),(1820,563017029469773901),(1821,3689691126247949672454),(1822,47832447107097),(1823,117110136520857),(1824,1013427024415490181),(1825,959372835650085017),(1826,84122774061188),(1827,8412688192241069621380),(1828,131947905556497),(1829,139105000063201),(1830,1153054010859307213),(1831,53332421533776),(1832,62127776063527),(1833,7583981647),(1834,1139534415213011140),(1835,3984951630216428855321),(1837,292766964148019217),(1838,84023517582450822507331602),(1839,8191327264454321799303),(1840,279804977871408416812245041188),(1841,3763487110841554223108),(1842,382838957635182617),(1843,123709689569425),(1844,6510190624),(1845,9335174030110970544343),(1846,1121522215793647785),(1847,1139547611097399511),(1848,8560113505701406646407),(1849,131956831281231),(1850,1139547611097129129),(1851,30829305680793252013326340),(1852,74357719601440899416244374),(1853,9076870067985376010409),(1854,77682819079764236593529024),(1855,885524789128048197636),(1856,247606143699950350403966746630),(1857,972870438513459345),(1858,17531416839961858464342022),(1859,1139547611433017559),(1860,14905261978522136944672),(1861,495452587550883862),(1862,30240126918694),(1863,56628540252207),(1864,454892702778335252),(1865,1044931881915957381),(1866,9445746396616157954201),(1867,130306893258900),(1868,968389931113570457),(1869,3542193746401240399948),(1870,37782363340203725060235317),(1871,8560329705974398263431),(1872,13503521126143398363185),(1873,1031423832416788613),(1874,1067476821644869837),(1875,391847256133115929),(1876,117661570228361),(1877,3763541157889266212870),(1878,609138438938087858917432672390),(1879,463904850171043881),(1880,563012082741321776),(1881,382835107062530056),(1882,309519165997544756920166334510),(1883,216195324652494865),(1884,589329282504707861550000816215),(1885,116561924366485),(1886,391843405828792327),(1887,549493036447842323),(1888,14647264289761727758386),(1889,92919001432197),(1890,47834259185683),(1891,436884901674221593),(1892,4161200166),(1893,9187491977934352736390),(1894,9335065929974877429893),(1895,74357129233564150579642518),(1896,55531914371117),(1897,118207768854664),(1898,33551012259561783922475052),(1899,1842007985816510510),(1900,562985691240636464),(1901,31131795439656287464644612),(1902,4612122914324849532953),(1903,436884902143983641),(1904,161082346160172),(1905,68726725238869),(1906,9076798001593164685478),(1907,16577372324),(1908,210466129132542415076772069380),(1909,563003285440045109),(1910,2398315446753254703125),(1911,486445391383273513),(1912,7382507575),(1913,463906499438485545),(1914,563012082741026871),(1915,162179173105668),(1916,309518561313305554164793163820),(1917,118761551241366),(1918,34156176249234388490338350),(1919,1040453574210543769),(1920,126457663250575),(1921,69521425955105635424518294),(1922,17531453733450004876681220),(1923,454892702778204165),(1924,32989308690468),(1925,8188125263),(1926,4095641094160554164232),(1927,454899299512557576),(1928,382819713698390024),(1929,76472970819353782246613160),(1930,454917444138770437),(1931,14646962510098753290244),(1932,382843355748802585),(1933,7382507579),(1934,62128246104143),(1935,563017030879060045),(1936,62127776325680),(1937,283753167957860360),(1938,143617668984422448746939432964),(1939,508942496182009897),(1940,1842020078028251140),(1941,68726724976693),(1942,13429788191944442781740),(1943,4575224926977527496773),(1944,30829748429675369062522886),(1945,222105711403052),(1946,8117540287059636330629),(1947,626465670073192433616206315670),(1948,139104060448961),(1949,120959500714117),(1950,67627347927078),(1951,7584145446),(1952,4575080794195117850668),(1953,19647332235249081842548777),(1954,945856537129287827),(1955,74357129229057799958372487),(1956,68725986992188),(1957,14647097629632178044934),(1958,279805279697012420204736880644),(1959,4612091384180058308652),(1960,391835709247488007),(1961,309513120482939913992153808949),(1963,508942496181723153),(1964,2619671858843062804484),(1965,3210116303382701580292),(1966,310774765319159813),(1967,2398360480549229871108),(1968,240186664894179631766821814276),(1969,123616465476733266517180420),(1970,33249149730528553408495620),(1971,563017030409093165),(1972,310765968152494085),(1973,9335137992514435580052),(1974,441403896880578610),(1975,633901773822803818579901448344),(1976,255046176790489844744339136550),(1977,14905252968024146075666),(1978,76169005032684441536299062),(1979,8389255239),(1980,68725315878991),(1981,123710025187532),(1982,15053101663283588055116),(1983,12839492374438441771084),(1984,240188478356786131135161884676),(1985,88859811120683203371794438),(1987,319778115947659271),(1988,626472621581253276056335949976),(1989,104466155225230),(1992,2056302),(1993,139104060407918),(1994,60477502005281),(1995,4575080794195117875246),(1996,11732629165626513375286),(1997,68726724984891),(1998,48855051561269917769169213553247305732),(1999,33551491978487742350098473),(2000,2069028632356399382493496514510854),(2003,255042852133805447219348095020)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2695898,get4 s2695898 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2695898 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21b2392c3671ecd 0x285e17a83390cfa 0x8345c5c1c90469 0x8bc3a18a6f175a) (w 0xdec50b884094df 0x108c1e886cb06e6 0xffc09688530eba 0x285e45e846b0952)) (q (w 0x1e1c06f8c2707b1 0x108c1f687910726 0x309e02489050d22 0xdc46138a171059) (w 0x22f4254848d07fe 0xdc6235848f0772 0x285e110810f001d 0x1fec4038f131021))) (q (q (w 0x3c4c4394e598aea 0x1f443088ba09eab 0x2d5c50b4ba18b32 0xbd44a5867d0676) (w 0xfac1bf8cd6942f 0x398c5ce82b10e9e 0x211c09c8f4d0dea 0x224c5d08891142e)) (q (w 0x3d5444b8b710daa 0x11ac2548049025a 0x20b41dc8575117a 0x2d825d0c34f1cb2) (w 0x140c6134e598236 0x12a445e83711742 0xee424683ff09fa 0x19721b8c46b091e)))) (q (q (q (w 0x13a45c683d90b36 0x309e2888ba187d6 0x1ddc3bd87830f5a 0xffc66883bd01be) (w 0x22f423584a90092 0x847868eaa8f5b 0x241421189b7002e 0x46c4a54f4d8a06)) (q (w 0x8345d08fa69eab 0x1d1c39e8a030e92 0x268466986ca9ecf 0x2eb43c48f6706f6) (w 0xa04429822f055a 0x5c010823b046e 0x1241ff87ad0006 0x3d3445e846b0952))) (q (q (w 0x11ac254804907fe 0x1e243d147ad917a 0xfac27483d90cba 0x3d361af8f9a99a7) (w 0x38ec0fe89af19a1 0x12343d6848e935f 0x35e23d6c37108d6 0x1e0432e87390b3a)) (q (w 0x26dc1de80df09d2 0x3d9e02483ff19a2 0xecc36b86df1151 0x224c36a892a9f0b) (w 0x3e167c2888f112e 0x8ec3a682bb08a1 0x2e343ac87991f0a 0x8ec11b82a30b3e))))) (q (q (q (q (w 0xffc27e8f670042 0x12a41e888bd0092 0x166c5c6474d88d6 0x26dc06f84e90cba) (w 0xf443a680171c76 0x11ac254804907fe 0x1ce47ce474d917a 0xef43bb87810e76)) (q (w 0xac42fa86348f33 0xf646e184231f0a 0x1cf43a187ab0f12 0x8411d8f830546) (w 0x1241ff84fd0f32 0x211c50b88908f57 0x20b41ca8f751aca 0x1ddc2b7865d0d1e))) (q (q (w 0x5c71d83bd01be 0x13f4096874d0f56 0x11ac254804907fe 0x108c365474d917a) (w 0xc941918cd31d56 0x38ec6688021046e 0xffc0248139135e 0x1eae1588cd68647)) (q (w 0x11ac25483230e99 0x1b5c1d94323917a 0x8478683d88e9b 0x108c3c889b70f0e) (w 0x11ac2548049120a 0xc8c28183ff117a 0x5c7bb89b6942f 0x1eb41918503142e)))) (q (q (q (w 0x123c1ff834f1002 0xdc423584a9091a 0xdc61c98daa8647 0x20fa3d6c34f1001) (w 0x3e542a94a179eaa 0xa9438e841f0846 0x7e438e4cd3845e 0x364c5014cd787a2)) (q (w 0x108c365837d1acb 0x334c11c8cd71d56 0x364e50b822f1e1e 0xc943a781c9046d) (w 0x108c365838106fe 0x4e41c986f5155e 0x11ac25480491b26 0x334a6c9c4ff117a))) (q (q (w 0x36040374cd3855a 0x2abc66b87031da2 0x13fc2b683d11ee2 0x1c0c3808a6e9b03) (w 0x1b2c0de837d00de 0x3aac20f84230aa6 0x285c1178cd31b02 0x22f423584a90092)) (q (w 0x280a381cd9309fe 0xe041bf83251716 0x108c2a986cb0176 0xe4c5038aaf083e) (w 0x364c38181391cfe 0x22f423584a90092 0x1eb41dc83ff105a 0xc09e40bb869e)))))) (q (q (q (q (q (w 0x1c0e55789b70e3e 0x108c11b83250d95 0x38ec6688eab0042 0x1eb60248139135e) (w 0x1c0e27f83ff0e05 0xef43cc8dd50f01 0x26be00b8f5c8f33 0x107c2a981bd0f32)) (q (w 0x1246698703115a 0x12a41ff84ff0f5a 0x20aa381c8bd08d6 0xffc3d68703142e) (w 0x22f423584a909fe 0x2ee1a780bb1002 0x3e4c3e884231d55 0x7c436a8279101a))) (q (q (w 0x15d451989d316e2 0x176c5f1874e8e07 0x3e4c1bf83810ca2 0x2abc21186cb0d8a) (w 0x1ff409c83930dea 0x4b43fd88110e06 0x141c27f804909fa 0x3dc40e488d68e07)) (q (w 0x15b42cf861d1582 0x1b2c0fc83828fa3 0x197434c87d11572 0x1dcc1c9856d01be) (w 0x1242358aaf1d56 0x13f472c47d189fe 0x9d47c94a178aea 0x1b2c1b983a90eea)))) (q (q (q (w 0x1f444568423106e 0x11ac254812d1052 0x141c41e839509fa 0x72415782348fa3) (w 0xdfc1c083251406 0x108c2a986cb037e 0x281c557872d083e 0x285c3e881390726)) (q (w 0x12a4024834f0e06 0xee41ca88bd08d6 0x1dd2157c0bb07fe 0x9fc17247038716) (w 0xea41c186d504ea 0xdcc1a68f93075a 0x3dd436586c5016e 0x22b421187690f32))) (q (q (w 0x4b41de89b70eee 0x12a43d683950092 0x108c2cf8eaa8ed3 0xa8c1d483730d96) (w 0x5c010823b046e 0x1da625480490ed2 0x3e4c1c586030ee9 0x26dc4568423106e)) (q (w 0x1e6641a84a9025a 0x1b541b987ab1071 0x8ec15183b30752 0x20a43cc80170042) (w 0x12a43d68769107a 0x22f41a780bb055e 0x13fc1ff84fd08d6 0x123424783230a0e))))) (q (q (q (q (w 0x2c7c4a140bb88d6 0x8842db42af9e7e 0x1af44e683ac8647 0x1a3c5c083388ed3) (w 0x2aa419c47998cbe 0x1eb600989be8f57 0x1f46009801d0475 0xae41568a211d41)) (q (w 0x108c1448f5b0fa2 0x26841bd86cb1d92 0x20f6117846b0952 0x1f445d686f70279) (w 0x26fe083804901ae 0xd3c429822f107a 0x11ac25480490176 0x1d402f49cd917a))) (q (q (w 0x1d344234a178146 0x1b2c59b88909443 0xc5436b86650cde 0x288419281fd15e6) (w 0x11ac25483cf1296 0xc947d04a2183ea 0x241445d84230b3e 0x124408850b0a06)) (q (w 0x2a741d44a6f846e 0x2884537831b1cb2 0x743e882370546 0x3dc1a78f5b0026) (w 0x22f405d848909fa 0x11ac2548303139a 0x107c2118634939b 0x12a400f8f589443)))) (q (q (q (w 0xd3c23588bd0916 0x27364e683030176 0x29be0e383630621 0xc4411d839712d5) (w 0x2a7600b8021061e 0x3ba2579c097001d 0x2a741b84b37820a 0xdc62478a6f07fe)) (q (w 0x280c5d683631acd 0x26fa54eca070dea 0x20ac41e822f0092 0x12a44e6834f0176) (w 0xc4241ec8bd08d6 0xfb24dfc1c704c6 0x1b242118b8b8d2e 0x99411d4be38d96))) (q (q (w 0x12a40248c9299a7 0x26da6c0c8bd08d6 0x364e1e88611171a 0x1dd4609c3911825) (w 0x1a5c211875c9b57 0xef26eac6c90d96 0x37547998f0d8efe 0x7340e388531eb3)) (q (w 0x12a46c082ed061e 0x123424783ff0d42 0x7346684f5d88d6 0x12a402481391242) (w 0x123424783ff117a 0x3d767ae8cd188d6 0x217c39f8aa11f05 0x98c1408d831406))))))) (q (q (q (q (q (q (w 0x216442d865505d6 0xc3c188823b046e 0xee400b83711242 0x13f47ae80030396) (w 0x12a4024848d091e 0x3ba27aec8bd08d6 0x22f423584a90092 0x7dc54e4ee9820a)) (q (w 0x124429822f13b6 0x41445e846b0952 0x2cdc54ec83d01fa 0x1241a7883d1eba) (w 0x20f645e846b0952 0x17ca4e6c9cd1059 0x7343db831104de 0x3cde1618f368be7))) (q (q (w 0x334649081cb19a1 0x226a7aec8f10759 0x1eaa7b3c84913ca 0x1af4426865f0cd6) (w 0x1b047b38d830c06 0xd0c5014f678dae 0x197418086c90f2a 0x3d9c6c986bd0d1e)) (q (w 0xc3c18681cd038e 0x22f40968d8105da 0xffc27e86d70952 0x1e56235848d091e) (w 0x3d9c39e8aa10419 0xbac13182810e8e 0xc4411d82370caa 0x72c1dc8017061e)))) (q (q (q (w 0x12a4024812d0f2a 0x123427e848f117a 0x1b2a3caccd108d6 0x3ba43ca4f678c32) (w 0x8ec0628e7e9ee3 0x2f02062c26304da 0x3141b78f7586fe 0x370c7318423084a)) (q (w 0xc2c062ca070ec2 0xba435081cd1c2a 0x38561bf8bca884b 0x233e17481c7119d) (w 0x98c11a81fd0189 0x233c18580c586de 0xba40e084251c2a 0x1e2c39687611ee2))) (q (q (w 0x41407e8daf140e 0x12a4024834f0f2a 0xe5435088bd08d6 0x3602212c9cd107a) (w 0x7341dc830f05da 0x16523cac46b091e 0x15c43ba8f718c06 0x32d44498d931122)) (q (w 0x4b40e281cb0716 0xffc1da84a9117a 0x211c235848d091e 0x25aa6c9c795111e) (w 0xbb471d8237163e 0x211c3ca8d93061e 0x22f42548049025a 0x11ac246848f07fe))))) (q (q (q (q (w 0x364e7748b1f99a2 0x37aa467c1cd119d 0xdbc131823b00c2 0xba470a88cf0616) (w 0x3f450387611b26 0x201c58f80f7020a 0x20f41ca89cd084a 0x129424286810d42)) (q (w 0x12a4024812d069e 0x218a212c8bd08d6 0x123c1ff84a91eb2 0x3d3a41ec46b091a) (w 0x20f458fc50306c2 0x71c6c082ed061a 0xffc25481cb039a 0x20f6235848d091e))) (q (q (w 0xbac1b88f5310c5 0x20f4187831105da 0xffc45e84a90092 0x20f6235848d091e) (w 0xbb41868b1f10e5 0x123424783ff0952 0x24141b74b1f88d6 0x1cfc3af8f830b3e)) (q (w 0xa044df8a030de6 0xc4411b823b05d6 0x1240e58017061e 0x11ac24788bd0952) (w 0xc3c0e38b1e937f 0xe544df8d8105da 0x12a40248b37107a 0x334241ec8bd08d6)))) (q (q (q (w 0x2734212883d153a 0xe045014a9d869e 0x17a58fc8bb06d2 0x7040624d938146) (w 0xc2c58f8a9d072a 0x1cb43b08e15119e 0x4146d78a070f16 0x20f4174813919a2)) (q (w 0x12a40248425139a 0x3161a7846b117a 0x1b147b984230f19 0x3e0a0e0c65512d6) (w 0x1c6c3ad84c5115a 0x364282813d0e2e 0x4c00f801d0916 0x11ac25480491eb6))) (q (q (w 0x3a82212c8bd01ae 0x1d443c682b10fa6 0x1b245f184230d32 0xc940fe85050d96) (w 0x8dc24580d9173a 0x4c00f801d0fa2 0xd3c05d84251eb6 0x31423584a9117a)) (q (w 0x109645689b68177 0x3aaa41ec699178d 0x1df24dbc50509fe 0x20f44db84231eca) (w 0x3604176830d084a 0x12a402481cb038e 0x141427f848f117a 0x11ac24685070f2a)))))) (q (q (q (q (q (w 0xdc44df8d80884b 0x1234212830f05da 0x22f423584a90092 0x11ac2548049166e) (w 0x98c11a4371917a 0x10961bd832506de 0x1b2c3bec4231cc5 0xc2c58f84251d5e)) (q (w 0x281c3b08e15119e 0xba409c8cd1020a 0x1241a780bb06e2 0x31445e846b0952) (w 0x31620f85528177 0xa9c11c82890c71 0xdc63c687a2869f 0x109615882a71405))) (q (q (w 0x1e4231cc4030be9 0x21a23b0c50b0a06 0xd8478447958a5a 0x26fe1f38f7e936f) (w 0x27362468e37091d 0x2a7608281cb1241 0x3e1a050c28b0141 0xf411b4bc78082)) (q (w 0x2f1e5e384ad008e 0x33462468f2f091d 0x21626c0c69b07e9 0x27926f5c6d30daa) (w 0x100431e4e378dbe 0x36560178d949d43 0x3a865c18ea107d9 0x7d4774c0610471)))) (q (q (q (w 0x3d3e71388069e13 0x20027a9c6670b1d 0x1b4c4264f599eaa 0x16f42c74f5b908e) (w 0x3dce30181ee9ecb 0x3d927bfc1fb0725 0x1e241ec4f658ae2 0x1c1e13387069f0b)) (q (w 0x2b327c3c0d71925 0x56c19a4f8d8dbe 0x3e561bc874e9f1f 0x244205dc2290175) (w 0xdb27cec289050e 0x3d54420436d8d46 0x3e862ff86e68d47 0x12327b5cf6b1099))) (q (q (w 0xba46e04fa38206 0x16427d2cdaf1b83 0x3e9e2e581df0bf6 0x247a7d4c91f0751) (w 0x3eae1d983ad070a 0x20a47d6c1030ff9 0x3e962358fa49f5f 0x75a01cc0910071)) (q (w 0x1042564fb18afa 0x3ec79481710726 0xc2a256c46b0376 0x17046b14fb38caa) (w 0x3a04130839e9ac7 0xd8c3a74fb58616 0x5540074fb786ba 0x201c08188329f73))))) (q (q (q (q (w 0x3ef62b685829f77 0x18227dfc6030d75 0x67c35f8093012a 0x12b608084ac9f83) (w 0x16127e1c35f0741 0x78c6b14fc58bba 0x3f1e05480ca9ac7 0x24da7e4c06302e1)) (q (w 0xb5412e4937829e 0x24c52442c98592 0x3a524c19f0336 0x9840614fcb9272) (w 0x78c519426984d2 0x3ea60c38fa89f9b 0xc6c33581e31f81 0x3da42474fcf862a))) (q (q (w 0x12b623584ad1e52 0x12a47e8c049166d 0x1a4e34984ec9fa7 0xc2a7eac98b1b75) (w 0x2aba7ebc36303a6 0x12b60dd8551095a 0x9727ecc2f51b15 0x2ec40c4fdb9602)) (q (w 0x3ca420f83ec9fbb 0x4042a985771cd2 0x247c6a74fdf82ca 0xc5418d82f703b6) (w 0x3f8e4a588409fc3 0x21044e981131f95 0x20b47ee8fe310a6 0x27433589249f97)))) (q (q (q (w 0x67c18a8fcf03b6 0x2002492c8b90636 0x3f2e7e58fcf9c36 0x3ea27f1c8b9001d) (w 0x76c7734fa991e2 0xcd41c8838f04ba 0x3c10a815b0676 0x24927f2c113024a)) (q (w 0x249618a866b12ee 0x1e8a4bbc2151f1d 0xd241b6865d0b36 0x1a44362883d1f36) (w 0xdb636b8faa8693 0x353c11f88eb02e9 0x46c18d81e103b6 0x3e6e7e58fdd047f))) (q (q (w 0x3f2e03c814902e9 0x3e6e4168f9b10a5 0xeb41d982d111e1 0x82a7f4c6d71fcf) (w 0x3e143a14feb8512 0x167c1448f858416 0xdec3658ec90846 0x11ac25480490176)) (q (w 0xbd45164fed917a 0x3ec0808392945b 0x3fc630c86c69fdf 0x25627f9cfcd1131) (w 0x1d8421349598722 0x22ec09e837d0e32 0x12a4024822f0d22 0x21027fac8bd08d6)))))))) (q (q (q (q (q (q (q (w 0x404794435b86b6 0x38e47fa850307da 0x123c06b848b0d22 0x241421188bd08d6) (w 0x123a7fac46b0952 0x1e924dcc46b1372 0x1c447b547a58ada 0xfec3d2884903c6)) (q (w 0x26fc2888e630806 0x1d043c587b31742 0x211c42881011fde 0x26e407b846b0ffa) (w 0x12a4024822f1fba 0x123c06b848b0d46 0x3e6c7fa88bd08d6 0x3f7c4a587fc87f7))) (q (q (w 0x22f424780f707f6 0xfee351846b0952 0x109e06b8489084d 0x166c32e80df0381) (w 0x109c47385031d56 0x241471c837d0846 0x12411786911176 0x3e6c45e846b0952)) (q (w 0x214429689248383 0x37f407b894b108e 0x3f7400f84891f0e 0x22f423584a90092) (w 0x109e1fd81c11f36 0x2022288cfd91fe5 0x9c23d2c3b91f9a 0xbcc61087bf0bda)))) (q (q (q (w 0x2e34550859b0cba 0xdf41cc839b0d2e 0x1e940b98dd50eba 0x8400d851107a2) (w 0x8bc23580170772 0x1ecc613427187fe 0x8bc1c987410f16 0xbce23584a90092)) (q (w 0x12a47ee82711081 0xbcc351812d08d6 0x70421388e707fe 0x7061fd8f9b117a) (w 0xf4455086970eb9 0x704098880084e3 0x324a0e0c6a3117a 0x6ec0b942f39ec2))) (q (q (w 0xbcc00b88010a23 0x109c0e088010262 0x12a402486a307f6 0x3fb47cd88bd08d6) (w 0x39ea0e0c82d1f36 0xbce33e8da9157e 0x12a425681bb0189 0x3dc0ba40c588d6)) (q (w 0x109e135830a87f7 0x3ccc3638631073d 0x1a441b286ab06a2 0x17b60818800895b) (w 0x1a8e36984570ac9 0x1e966098a0f04b9 0x249636f86d310c5 0x3ec24dccb5b073d))))) (q (q (q (q (w 0x1aac188826b0042 0x186431b4a0f86ca 0x4145038760984f 0x39ee247848b01fa) (w 0x1dac1a48a0f0705 0x1d843ad878d0e6a 0x1a4471c84890a06 0x24142118e7b051a)) (q (w 0xd2623584a90092 0x20f407e81051409 0xd244c6848d1b72 0x12a44828049051a) (w 0x11ac34888bb117a 0x22921a4c1c10176 0x1d8610b885d06da 0x3f42507cfab10a5))) (q (q (w 0x22f424784a90206 0x2e826dcc1c108d6 0x1e243c6813d05da 0x21b479983d10dee) (w 0xcd46de821706c6 0x15241ff8dd506e6 0x12a4024812d02c6 0x1b5c4294e3988d6)) (q (w 0x38e44398a0f1ec3 0x36e41a481c1117a 0x172c2fb8f52941f 0xe641884e399946) (w 0x38ec4e681730042 0x12242358e330262 0x2372719c04907fe 0x1b4c7a78e3b92a2)))) (q (q (q (w 0x37547198811101a 0x13f434084a5090a 0xf627a7c54907fe 0x1e243d88f3f137e) (w 0x36f41b18f331d0a 0x37547a7837d1c66 0xffc0e080bb045e 0x11ac25480490a92)) (q (w 0x24944f24f4f917a 0x2496429836d1152 0xee47148a211cc5 0x4c442e8da910b6) (w 0x1241e781c10ffe 0x288645e846b0952 0x186434c825f0ea1 0x1b2c3648be304ba))) (q (q (w 0xcd41b983850712 0x249413887611442 0x4b42a483ff0912 0x9c623584a9117a) (w 0x2a841f6828717d5 0x28844a183d11e7e 0x12a46dc83ff0912 0x3d3c138438588d6)) (q (w 0x9c65078db90692 0x1d8674981f30489 0x1b2a492c5531121 0x36f2507cf331582) (w 0xffc3c68a0f06c6 0xdcc49b8fd4941f 0x129424284ff1baa 0xf445074a218d02)))))) (q (q (q (q (q (w 0x85c4924a0f8092 0xdcc18683350732 0x108c36286cb0caa 0x28845078eab083e) (w 0x58c1ff8489045e 0x21ba492c049025a 0x2886429887312c6 0xbf45f5c079001d)) (q (w 0x21b46c58d2502fa 0xabc27e848509ba 0x4b425489251442 0x1a0423584a5117a) (w 0x9c46dc83490382 0x201c7198dd4924b 0xe646de4dd587fe 0x107c21185530d96))) (q (q (w 0x13fc0628a0f1d56 0x1241ff822f1baa 0x31645e846b0952 0x24940e08db91442) (w 0xea2507c34904e2 0x1b2c31d83730546 0xabc755841f0846 0x21a427f8a0f070a)) (q (w 0x4b41ff8349018a 0x22f423584a90092 0x36e413889250382 0x3f4c45e40c59082) (w 0x314235848d1f46 0x31605d88190382 0x9c64e08feb0d95 0x3f2c03f8a7f001d)))) (q (q (q (w 0xd2624780f707f6 0x281c501838117c5 0x20f401082670726 0xffc6de830f070b) (w 0x4e41a489258912 0x58c4ea88bd025a 0x7042358dc105d2 0x3e221a4c4fd018a)) (q (w 0x108c73d4a0f890a 0xfdc46e4a21920a 0x26fc408875d141e 0x1e2c3d98ba11442) (w 0x1a04252848f1f4a 0x15242358dc105d2 0x1ffc09c892513aa 0x386c4ea8fed117a))) (q (q (w 0x11ac6e082e90692 0xe121a4c0c50382 0x123c187830d07fe 0x98c061438585d2) (w 0x9a4185426d84da 0x154c50181bf04da 0x107c499838106fe 0xba42828aaf17c6)) (q (w 0x3eea134c72d13aa 0x1bf403982691b76 0x4147d28a07096a 0x4b409c838501ee) (w 0x386c4ea8fed117a 0x1a0425284850692 0x11ac6e083030176 0x2c7a039c0c50382))))) (q (q (q (q (w 0x2ee45d898d06fe 0x36ec4298fe910e5 0x67c20c83f484d3 0x14b479c85410a76) (w 0x201c3ff8811141e 0x9a607b848504d2 0xef41f6856d1bf1 0x153420f83f91b86)) (q (w 0x22f409680bb04d2 0x1e043c589d51fda 0x3f40828fa5140e 0x1cc7d1848b091a) (w 0x37041748681094a 0x3f7406281c108d6 0x2ee53183ae80e7 0x76c48d8c13116d))) (q (q (w 0x3165168ce90636 0x7062e38ddb0b6d 0x5e2134cabf0b65 0x3f7c254426d89b6) (w 0x22f21a4c46b117a 0x9bc6004385825a 0x312396c28d0dfb 0x31641682f51fca)) (q (w 0x97416a8ea90495 0x1f2c14e8abf086a 0x19bc19a85c711a2 0xb5633c833b05f6) (w 0x29c246ec5c713f5 0x1cc438492583be 0x283e31185b29267 0x1a8a3aec3b70eb9)))) (q (q (q (w 0x1dc5f74a218a82 0x2c7e3698ca2945b 0x6ca5d0c60304b9 0x29c412e4be38522) (w 0x9341478d9d161a 0x3f2c7224bef8492 0x344408d826d1b3b 0x1b643464db989b6)) (q (w 0x39126e0c5cf1b7b 0x36e44994dd5999a 0x376e28386ac9b73 0x37e63f381bd0aa1) (w 0x8fc09688531a5a 0x36e44348507117a 0xbdc5a2423f8236 0x8fc4394db984ba))) (q (q (w 0x38a65288590847f 0x38ce7e58e4502f1 0x92a722c4db192d 0x16cc0e0829300f2) (w 0x36e45a282130cde 0x36e63088ef0968b 0x21bc4208e7b90a6 0x8fc6db886d1c3e)) (q (w 0x2d1211fc0c51266 0x129411f85c703b6 0xe4a11fc93315d6 0x246c11f4b4587a6) (w 0x46c48d423f8236 0x2fbe0f18bee9d53 0x9123d3c6110f4d 0x1f9a7a7c213058e))))))) (q (q (q (q (q (q (w 0x3f3c4204f53836e 0x309a062c23f018a 0x245c429423f96b6 0x173c366868c9ed7) (w 0x35be33a8d6e9f37 0x164c2c8803514a1 0xc6c17b891294a3 0xb4c5164913862a)) (q (w 0x185410185a2945b 0x3ad62f18eb48c2b 0x1b1a062c0c51059 0x116404e4fa58512) (w 0x3eee1e489a49f63 0x1a227e7c52d0ac5 0x136c6e04fd189b6 0x2bd608d8af49b83))) (q (q (w 0x14a628c852907e9 0x1aec1d6860311e1 0x26e61be89b89fa7 0x9b626d8dd504d9) (w 0x4340078079198d 0x9b626d8d1104da 0x21ba613c2ab184d 0xd9456c4cc78db2)) (q (w 0x331c6eac691018a 0x3f56464884c998f 0xd945fc4fd9901a 0x24cc66388729fbb) (w 0x3f7e3078088998f 0x12ba16ac21705a9 0x2fac0be4fe587a2 0x3444719814b021a)))) (q (q (q (w 0xdcc6ad4d1189b6 0x331e663886a9c67 0x15c40e0c2170381 0x23ec6f34feb8cf2) (w 0x2d142d34fed8b9a 0xcdc7f281f507da 0x38cc18682e705da 0x3fac008886d0c22)) (q (w 0x21bc0aa815b001e 0x19e40968365094a 0x287c281850b0206 0x15240398fed018a) (w 0x169c6b588408b4f 0x123a2d3c12d018a 0x2daa5a2c593076a 0xfb47b18feb8042))) (q (q (w 0x2d142b8884b1fca 0xc3418882ed038a 0x3ebc50f850b0a06 0x304c4e84f638ffa) (w 0xce43378b4493a3 0x11ac3d28e3303be 0x21b459280c50206 0x21bc47d8b2505e6)) (q (w 0x17346f3867900e6 0x1b642a48de70ab2 0x3bd443642f38b9a 0x136c572884110de) (w 0x11ac6b58f62968b 0x3ed27b1c3650606 0x3ebc174837b0276 0x3ebe1b2830301fa))))) (q (q (q (q (w 0x21047dac3651309 0x8a45a28f631f5e 0x2d1606285cd0aea 0x1b6466385a705e6) (w 0x114a179c8731266 0x3d2443445a7837a 0xbcc663c0c506ca 0x3d2669687e685e7)) (q (w 0x21ca7b1cabd001d 0xb441d442f385e6 0x185c38e4fe593a2 0x142c281871c9fdb) (w 0x24cc36e88529fe7 0x17343454ff585e6 0x3fd67fa88689fef 0x291c7fcc57b091d))) (q (q (w 0xba4081846b0cba 0x842474ffb8d22 0x1bcc39981d71ffb 0xbcc4294fff8702) (w 0x3f961c58fe4a003 0x12146dd80f70919 0x141c2a4846b094a 0x1cc7fa880f1156)) (q (w 0x141c7d15003870a 0x314801846b1156 0x2002801cff500e6 0x3f9480050058296) (w 0x15327f2d0052006 0x3dc7a490059c92 0x3392803cdd90a0e 0x1b6c8034ce5876a)))) (q (q (q (w 0x401e7fa90032002 0x141c22781bf0aa1 0x4ec376872b0a9a 0x376407e8105117a) (w 0x21bc1c290070ffa 0xbcc06285071fca 0x400c80086db1fea 0x6e42aa41bf90e6)) (q (w 0x21cc0818dd885e7 0x6fe7fa80c5037e 0x155648f83a71bc9 0x1532395c45d0791) (w 0xe4419f4dcf9b9e 0x3f9622e85689bcb 0xda45238fff0651 0x19e40e04ff586c2))) (q (q (w 0x24cc0df8e248383 0x214c6b688409c4b 0x24cc6e080c51002 0x17341ab4dc19c4a) (w 0x9b46ea880c9c4b 0x3ffc68888089fff 0x3ffc68887fe9fff 0x3ffe2e3868c9a23)) (q (w 0x24cc7128dc11a21 0x9b44994d11837e 0x35ac6ea8faea003 0x314114880d0ffa) (w 0x31480087fd1f6a 0x34466e08d1110a6 0x24cc688826d1021 0x21bc7ee886a84db)))))) (q (q (q (q (q (w 0x6fc4998e251b82 0x3f52688c853018a 0x375606283651baa 0x21227d7c1890331) (w 0x24cc6ea88c9168a 0x20fa5a2c0c506ca 0x37041368b451ff6 0x23226eac0c51a22)) (q (w 0xba409b8dd51fea 0x11ac6888b45107e 0x9b40818dc10452 0x214a136c873018a) (w 0x211a136c26d198e 0x9b44394b459ada 0x331e33c8fd084db 0x6fe13681bf1fcd))) (q (q (w 0x1232136c8dd10d9 0xf4c4d14d118a0e 0x37061e78fde9347 0x37561878ffd1399) (w 0xfd249fc1bd127d 0x1cca7e8c6bf0c02 0x75c27f81830e42 0x4e4071836306ba)) (q (w 0xc34187848d0006 0x38e23582e91baa 0xc34187836303ad 0x123c3ae848c8307) (w 0x1d761dc848e8e43 0x9c2245c46b0915 0x122c5578271915a 0x36bc1bd822908d6)))) (q (q (q (w 0x22f409d86ed0e7a 0x122e06280fd020a 0x8a4235827107d9 0x18b43734271818a) (w 0x1d442bb8b849fab 0x75a7efc3630732 0xee47c04ee19dc2 0x3e06235848f091a)) (q (w 0x12341dc8f291ef9 0xf9c081846b091e 0x1a8408188bd0e42 0x1c8623580c5037e) (w 0x1bd439b8f330d91 0x40c235848f0772 0x3df634b81350262 0x3fd63a78f331ecd))) (q (q (w 0x31445e8f7d0e41 0x3df60818f808e43 0x3df47c0c4430aa5 0xb743744f7d8376) (w 0xedc4b382709ff7 0x1d0c6d7837b0916 0x31407e81050dea 0x122e1ba8f9484e3)) (q (w 0x328c7cac68f1229 0x30f41648d769ffb 0x29926bbc5cb0bee 0x3df40b6500180d2) (w 0x9727bec1030376 0xcfc33782fb141e 0x3d02801c67d1826 0x40261a1900784ce))))) (q (q (q (q (w 0x24cc805c6cf10d1 0x6f44fc500d837e 0x6fc5308932a01f 0x404616a886c94c3) (w 0x1a0c73882731c61 0x4042718c07902fa 0x1b2a738c933094a 0x377400782fd1b8e)) (q (w 0x38c40074dc79d86 0x27447618dc7021a 0x20044998e710c22 0x24cc366886f1082) (w 0x274645e812d037e 0xb1c0f98abf19dd 0x92c124805f05a6 0x3c43680a30432))) (q (q (w 0x3a0c3418db91d86 0x3d243f3810d0102 0x1b341818a61127e 0x22f409681bf1266) (w 0x27441bd80c5201a 0x6fc36888531002 0x3da44e642499266 0x29842358f7d091e)) (q (w 0x6ec0b68131026a 0x31480682490206 0x92453b81be8493 0x3e6c43742499266) (w 0x1e5432f86bc939b 0x24cc03988fb0d12 0x3140818249037e 0x34b45578df893a3)))) (q (q (q (w 0x22b4096813b1b5e 0x21b473a8841117a 0x24cc23588dd10de 0x31407b8249037e) (w 0x25cc7fe4a6193a2 0x4ec138886b1aee 0x203473a87fd117a 0x92449981bf14c2)) (q (w 0x9c64e880c50206 0x3dc80783851e91 0x40c400827113a2 0x23ec4e64271818a) (w 0x6fc499807302c6 0x39d443749cd9002 0x27346b689d19082 0x27360df8933018a))) (q (q (w 0x6fe0df89d11265 0x1d741c98aaf0919 0x22f409c813b08d6 0x8a423588ad01c6) (w 0x273445e813b04e2 0x24cc13681bf018a 0x24b442040c58492 0x3a120dfc8fb01c7)) (q (w 0x1c844354271856a 0x210412489331c4a 0x9244998073037e 0x3c051893c837f) (w 0xf3c7a48ec3021a 0x403c3f389d50102 0x1a2426f88bd025a 0x129424288410cf2))))))))) (q (q (q (q (q (q (q (q (w 0x152406282491266 0x36e413641bf837e 0x92449980c5037e 0x214c1248fe6818b) (w 0x9b60e588ce837f 0x4e609c813b1ba9 0x1c862dc82e908d6 0xecc0ba82a31dd1)) (q (w 0x4b439080f71002 0x11ac40c81fd0956 0x197c6934721837e 0x33c4447475d9c8a) (w 0x1d7444848cf9122 0x23ec34486751016 0x40143f3475d8d02 0x2b3457684fd127b))) (q (q (w 0xecc1d682911282 0x632148c7210eba 0x1c863138439087a 0xa7414f8999154d) (w 0x214a3aec6290532 0x4b415742918522 0x195455049cd8956 0xeb41c5884093a3)) (q (w 0x2132148c29113ab 0x197c33c88491606 0xa46148885294c3 0x20b2557cb091059) (w 0x2a6c4784b09862a 0xa4441683ad0766 0x1a7417b8a3c8523 0x214a51eca9b04ba)))) (q (q (q (w 0x1c843ae42918522 0x29c453d858e8ebb 0x6b43d281850c06 0x16fc313843d0872) (w 0x2a9a6bbc14b0ae2 0x35dc31483e30532 0xcd41c88abe9aef 0x52c6bb822119da)) (q (w 0xa4653b829099db 0x1af250cc1b91431 0x3e8c27e8d779f22 0x137c65c4daf88d6) (w 0x58c25284851b8f 0x37426eac5490522 0x18446d74ddd8372 0x8ec39f84249b5f))) (q (q (w 0x8b40b74e259f06 0x4dc174832b148e 0x38c640c88410206 0x38c2738c5b91081) (w 0x20b2718c6d1194e 0x28f26dbc0f71b6e 0x210273ac74d0596 0x3a0e0b18e111c5a)) (q (w 0x1d341d6838d1479 0x2d6473a8e828e9b 0x371c6db882d0d0e 0x1b440b184a5090a) (w 0x1d345ac4a3d9c62 0x28f4409881f0d0e 0x3ce23a6ce310da2 0x20b45198c090b12))))) (q (q (q (q (w 0x1d346e386d10d0e 0x12942428dd51c62 0x16261488163037e 0x29823a6cdaf1099) (w 0x20543a6862d1ce2 0x6fc0818e1b1096 0x19e433a86d10522 0x2bb43f1474d8b12)) (q (w 0x386c4268d49147b 0x1b44416810b1606 0xa440df86790cbe 0x42a148c74d0b12) (w 0x349c419410b8da2 0x3f4a085c65f0216 0x6fc32f810b0da2 0x214c3a682910b12))) (q (q (w 0x6fe550885c8217 0x385a148c9610f6d 0x42c4994589820a 0x1d3609d84aa8217) (w 0x25862c78f730b25 0x2c9a02cc0590b6d 0x2e243db4a618296 0x9a42db4b27891a)) (q (w 0x2e2605580cc84d3 0x2e8a604c6090d7d 0x19445504ba3870e 0x36de47880ba9b5f) (w 0x9726eacc3d14c5 0x2fc43608e318bfe 0x39c635e86670d3a 0x21c273ac5c310e1)))) (q (q (q (w 0x39e2741ce7513f6 0x1b344384e798cfa 0x972741ce831d87 0x11ac5934e019c02) (w 0x5d41c88caa9dd3 0x3dc0a585370676 0x176c35d866b1dd2 0x19e46fe85811002)) (q (w 0x42c436856d039a 0x13f46e586c09957 0x21b42b681cd1956 0x20040818b269957) (w 0x21ac6558869193e 0x2c9e3668e8308d6 0x21b4655cef31081 0x20b4741810b164e))) (q (q (w 0x324e5e38c92964f 0x21c26e5cc2b1f0d 0x9cc3274b27964e 0x1b3432f8b029d07) (w 0x1642593cb2719c2 0x1642741ca1d1d06 0x1afa7b4ca1d04e6 0x3702290c69b0a42)) (q (w 0x2c9c4384dc183ea 0xddc5604b279032 0x38127b9c6c90d8a 0x304c0d94e058b92) (w 0x3e6e0a581769f23 0x273a66fc5bd19bd 0xae42548e630096 0x3bcc6e588bc9f47)))))) (q (q (q (q (q (w 0x40c082886d0ada 0x9ec0cb4dcb8216 0x372e6e5886a9fa7 0x3c82774cee910d5) (w 0x3c8615c8fa30886 0x1664435886f10d2 0x3f4082810b08d6 0x3ff63088d769f47)) (q (w 0x2c9c7748fa31b95 0x1af47ca88409b97 0x14b40818801193e 0x20646e58ee90216) (w 0x18a40498b889b97 0x154a5c4cc6d04ba 0x3df44354ee9888a 0x23427bec10b10de))) (q (q (w 0x332419d8b890d06 0x434007822100ea 0x964049819f0232 0x1f9c0a58dab04ae) (w 0x19d480788011082 0x21bc47385b909fa 0xc3a473c10b1efa 0x239c43681cd13a2)) (q (w 0x3eda473c86b10de 0x239c4344b898dea 0x239e6e58b270d9e 0xc2a7bec1f714ad) (w 0x11ac3a686f51f6e 0x3e8e7be82e9039a 0x2cde2358b370955 0x18647f650058206)))) (q (q (q (w 0x12a41e98b369fdb 0x4142358fa31e42 0x21bc805810301fa 0x2c9c473886b0216) (w 0x2e82473c8191b96 0x304c7004b378d3a 0x1ae25d0c6bf0c06 0x28726e5c6010a6a)) (q (w 0x22f2700c6b90cce 0x4e623582e90272 0xd5c2df89cd10d9 0x11ac43781391082) (w 0x30c47af41398aea 0x22f2790c2b90746 0xf4c2544fa3826a 0x2c9c09c88e6a017))) (q (q (w 0x403602484a88273 0x16fc436900b2009 0x402e235831d06ae 0x1d3437a8f671f6d) (w 0x11ac805884106f6 0x21023a6c0fd020a 0xae43a6900b1ace 0x1d3640c810b10de)) (q (w 0x4e2805c26d0615 0x4e64738b270e9a 0xe9409883631e41 0xae40dd8fa302da) (w 0xd741be8fde8e9b 0x1d746774f218216 0x21b46768cee8ebb 0x33b643784a51286))))) (q (q (q (q (w 0x14dc1738f210619 0x1d344008ced06e6 0x21b229bc10b10de 0x22f4757812d0eba) (w 0x14dc3a6c84106f6 0x42c1ca84a51032 0xff45e145378d9e 0x1b3c29b88688ebb)) (q (w 0x401480684aa8a6f 0x12943a6831d08d6 0x2064367810b072a 0x4e436788690a6e) (w 0x5c209ccb2711ce 0x4c437a446b80ce 0x4e609c882c8a6f 0x1d3635e8b370d81))) (q (q (w 0x974473c6070d81 0x2cde10e8de4964f 0x24676c3c912c1 0x3c8630186c09bcb) (w 0x1d327d1c2ab1f6d 0x71c1854fdf8a5a 0x404608c8a66a00b 0x120a59bc67d166d)) (q (w 0x2cda27bc0f309ee 0xa7c75650138cd6 0x3a1a14fc0b3015e 0xbd47514e878cee) (w 0x3ab62648ecc9d47 0x1c8a5f8c67d17e1 0x19ec62c472384ca 0x3b3633f8ee498b3)))) (q (q (q (w 0x3bfa767c67f1d9d 0xa5c14f4ee58a7e 0x1e663358798853f 0x163468b800918e5) (w 0x19ac35f86710942 0x4a418d8533062a 0x161c68783ca8b1b 0x198c24d84130d1a)) (q (w 0x197c29286b909aa 0x383a68bc6cf1546 0x13447724d219a42 0x3b960868a7e9c1f) (w 0xcea6c7c6751b1d 0x252c4e1822102b6 0x3bfe09c82f50cf2 0x148424187990ce5))) (q (q (w 0x12942b98c4504f2 0x894242800d1466 0x19e458c82f50676 0x14840f48c128a43) (w 0x5b40968b431466 0x14867ac810b0376 0x1b3c2b9c52d16e1 0x2d0a290c52110d2)) (q (w 0x274c5278ce91826 0x148609c8eff0a42 0x2102622c29304b9 0x26840854eff9c36) (w 0x14844208d8f10da 0x405645981749eb3 0x4b408d892f0fce 0x391443488bd127e))))))) (q (q (q (q (q (q (w 0x3916085837b0cea 0x391480bc94310d9 0x21bc77f880106f6 0x1484420810b1eb2) (w 0x16c2290c8190272 0x1d7431d4e458856 0x1b0434e8e308ebb 0x3140854e318d7a)) (q (w 0x1a74492825c9dff 0x14827accba10cce 0x146435e45219dfe 0x19ac19f4eff8d36) (w 0x184473150198cbe 0x9bc31b501b8c2e 0x304c58a87a4a03b 0x2c566e6861e8f4b))) (q (q (w 0x21c26e6c1fb1d55 0x72c18745218a42 0x21a41a488009d57 0x3d5409c501f8a42) (w 0xee457a5021a03e 0xc0c0b1810710d6 0x4ec2428e050d9a 0x32ea57ac8bd1082)) (q (w 0x41c0ba8011125e 0x3dc437893f0fce 0x4ec096830302c6 0x2104085837b117a) (w 0x4e4810886915ea 0x41e4388521203e 0x1b3c2968b5f1485 0x4e4083852101ee)))) (q (q (q (w 0x2bd622c8564917b 0x15040cf8fb10ac9 0x7a40f6860107ea 0x14b470e8a430d82) (w 0x41c29080f70d9e 0x632083c8bd0272 0x41c438413997c6 0x148679e88d4820f)) (q (w 0x41a45ec6cd15cd 0xf8a062c10b018a 0xe644ff41078c4e 0x3b246e086ca8217) (w 0x1cc06249ff8952 0x2d7e1bd89fe818b 0x2f8e330866f0671 0xcfc65dc3730d95))) (q (q (w 0x16dc044866f0c1e 0x12a425583cf025a 0x199c35e4e1d8cfa 0x9441ae8e809f63) (w 0x19f42998e70a03f 0x39c676180c510ca 0x21c44328da310d1 0x408617587229d87)) (q (w 0x213a738ce751ce1 0xc3a738ce711b1e 0x3ccc76f4e7585da 0xc441ae8363175a) (w 0x5cc7a8806b0dea 0x408e0dd81cd1cea 0x3b7c37a8a6f1e65 0x409603580671cea))))) (q (q (q (q (w 0xe7a813c13102d9 0x1bd47998ff506ba 0x19c0359025038e 0x40960dd90270572) (w 0x3fd61ae83631fe9 0x1cdc18881d50f75 0x370c27384a8a053 0x12aa6e1c7890f1a)) (q (w 0x370c273902b826a 0x40be221902d8f1a 0xe82818d02310d5 0x40c440c50339e66) (w 0x11cc80d5031905a 0x1b3c6d15035921a 0x21a43678ec2a06f 0x19f443880c51d87))) (q (q (w 0x360435e5039a062 0x14942b48df71ad2 0x219468b8868a077 0xfd281fc0c5207b) (w 0x40fc2ec4b0f961e 0x39c673890392062 0x2002106c03f0419 0x408c4234e719ce2)) (q (w 0x20a43fe88431a2e 0x39c442788151092 0x1a6c35c4829818a 0x39c681281728d73) (w 0x17dc6d28df309bd 0x6ec7384df3917a 0x15246f9886f2047 0x19d40628ec3094a)))) (q (q (q (w 0x20a643888290b7e 0x20626f9c52f07e9 0x20a6400882d1052 0x25124fdc6d113f5) (w 0xa42812c11508f6 0x1b4443590318a66 0x152425288531b8e 0x371e33a8829105a)) (q (w 0x21dc81cc52d0521 0x14cc3b4503f90f2 0x23bc429903f2083 0x20ca477c0c50d42) (w 0x23bc81fc82f1a2e 0x23be41480c51b8e 0x206447785bf13dd 0x20a643886751052))) (q (q (w 0xf144f880330945 0xebc165894091df 0x2eb479983a293df 0xc426e3c6f5045e) (w 0x371a118c3a50462 0x5b4537806b0262 0x410e4168f5102e6 0xd745d68bbb1f6d)) (q (w 0x411e3cc86bca08b 0x5b40968dfd09fa 0x27ba821d043102a 0x41266ee87e70716) (w 0x12a423883931705 0x412e2a984431cc6 0x154427e904910a5 0x28f2824c8192086)))))) (q (q (q (q (q (w 0x412441f88151bba 0xe4456e5043a086 0x216c824c74d043a 0x215441585330522) (w 0x1fa2826c1bb018a 0x314299904f95f6 0x38c416683aea0a3 0x8743358eb8859b)) (q (w 0xebc4a086bd0526 0x4134828838b1f62 0x14cc4f742938372 0x206c40b87df0716) (w 0x6e40dd80c50526 0xa4c51e883e8527 0xa4e82181bb0372 0xce43358fa1115d))) (q (q (w 0x28f6340867d0eea 0x410e6d585ff0d7d 0x226a826c7990dce 0x4132828c8390f6e) (w 0x4b414985491996 0x4136414868102da 0x414e2cc904b10dd 0x414a82acdff0aa5)) (q (w 0x5cc0b6806b0262 0x1b12829c6d51ea2 0x20f432a896b1f32 0x543b88311061e) (w 0xf4221904b1b86 0x5b42a88e690aa6 0x204c412902702e6 0x41341ca86d520a6)))) (q (q (q (w 0x204e42082930b32 0x3896188883d1c49 0x2e0a7ccc0c510c9 0x373e2a68dcf08e2) (w 0xd3c212883d0f79 0x373c2a586390c7a 0xe4c50387850f7e 0x72c0e686ed096a)) (q (w 0x16643508e25038e 0x4c40b4886f105a 0x204c3528f510daa 0x40d425742938526) (w 0x1df21a7c87d0956 0x12ac257890d08e6 0xa4c0b7806b0b32 0x3b52149c8191ea2))) (q (q (w 0x243423888c30846 0x8bc73484ab095e 0x18e610e825c884b 0x1a962ed862f1f25) (w 0x3e4c3af828d0de5 0x178441e836f12d6 0x1edc188830f0bb6 0x2002409c6a1039a)) (q (w 0x411411842938526 0x373e42a82318dea 0x17fc30182b920a1 0xcec1b98a390746) (w 0x19a433585db0672 0x19f47d886bd0d82 0x1ac6e7853310a6 0x4d4098812d018a))))) (q (q (q (q (w 0x14948234a3982e6 0x28e440d881f1b9f 0x37aa51cc12d018a 0x3d7c1d142318462) (w 0x214c537886f0572 0x4d4098806b0462 0xe8a118ca3902e6 0x28e679983a11f46)) (q (w 0x20b414982311031 0x1eda118c16d1082 0x1d3436088790bb6 0x21dc6d582570a5a) (w 0xa443a6888e9c4b 0x373c6d5853304ae 0x19ac5d04e259c4a 0x7340fa88790676))) (q (q (w 0xae4296823b0472 0x1b4c6d5887d04ae 0x3b5633e887710aa 0x33c3338645160d) (w 0x410c16d800f0196 0x6743738127034a 0x28f45448093033e 0x1a043f68dab0a66)) (q (w 0x73444d46458cfa 0xb9c335830f1742 0x49c00782210676 0x95c3f98093033e) (w 0x28f6544867d1b56 0x1afc2ed8c271711 0xcec1b9866b073e 0x8e40e581f5066a)))) (q (q (q (w 0x19f451e82b90476 0x6dc32285250da6 0x3e0e0e58f829f47 0x389476a8fa310a5) (w 0x4c40628f510526 0x20a4096823102d2 0x176458380ca82d3 0x19bc35f8ba104ea)) (q (w 0x884051833b0cd6 0x67c3698127001e 0x95c54480931b9e 0x14946d587e11b9f) (w 0x20bc4158833036e 0x314149812d02d2 0x19f411888290d02 0x3c0938e9682d3))) (q (q (w 0x19ac34e8af704ba 0x5542928cff0d7a 0x3e64712886902b6 0x25c23f0c0c50526) (w 0x73452b830f03ea 0xcec110800e92e3 0x2e840cf866b024e 0x25c455b886b0126)) (q (w 0x19f40368a89147a 0x1b4c6d582570a4a 0x67a322c06d0c8a 0x3c4b8c091024e) (w 0x56c0aa8525156e 0x3e64429864510d2 0x5a40b782930fc2 0x36aa0b4c82d1052)))))))) (q (q (q (q (q (q (w 0x149433e86811b9e 0x68473380cc8c8b 0x1840cc81a18312 0x33a40b78091024e) (w 0x14943ef8645025a 0x206c40b881f036e 0x20a4062829302d2 0x6ca0b4c8410462)) (q (w 0x19162a082318156 0x2ac0d9842d01a1 0x250410e9018885b 0x21a23efc3af0d7a) (w 0xe2c3ef47e18526 0x1f7e36b8525025a 0x20a636b852513dd 0x20a443586031551))) (q (q (w 0xc3c0e68cff1c22 0x1b5c3ef816f11be 0x3e643f08819105a 0x1b5c3b447df82d2) (w 0x211c414c5250fc3 0x3140b487df1086 0x37ba0b4c8010526 0x314252887f0b8e)) (q (w 0x19ac0968d8a8527 0x237468a88608fbf 0x1f2a3efc6bd0fbe 0x7062e381c100b6) (w 0x914749827903e5 0x7cc13a8c1283e7 0x19bc2b886bf066e 0x171c16a81c10cce)))) (q (q (q (w 0x28f610b867d094a 0x1bd40ea8e7d1139 0x3e8412e827f1f6e 0xbec35f830f061a) (w 0x19f419f901905ce 0x272c35f4dcf90c2 0xdcc60986e70bfe 0x4b409881351b9e)) (q (w 0x6ec0b687df042e 0xa4c2998a3d10c2 0x171c761429382d2 0x19f40628293112a) (w 0x40a2149c82d02d2 0xa4c42047df8556 0x28f636788dc8527 0x373e1e081270941))) (q (q (w 0x37d251eca3d10e1 0x37a40cf86bf0062 0xa4a712c525024e 0x2372149c169147a) (w 0x29ec1214a3d8da2 0x36cc271849f0056 0x33a433882fb123e 0xe2c59d833702aa)) (q (w 0x129410b867d1272 0xdb40628a3d10fe 0x24e451e884e9273 0x3cca149c1690526) (w 0x23444d84939856a 0x1b141b9860f0112 0x19f470e86531186 0x36ce0b489b1842e))))) (q (q (q (q (w 0x360635e8a211b01 0x389a70ec52d12a2 0x280a713c3f50a76 0x25ac70b8a071ece) (w 0x4d4098873706ba 0x39f43ef839e9cfb 0x1f7e3f787f3026a 0x3c60981dd1af9)) (q (w 0x398a3f7c15b02aa 0x17f47134d7d8082 0x14a43698e278d82 0x343c59383ca9cc7) (w 0xe3c35e86690936 0xb0c33e833f166e 0xb0e34085330dce 0x3c3f6853312e1))) (q (q (w 0x5540b681bb036e 0x85c161812d02b6 0x31425284e310ca 0x2440d042c38d02) (w 0x2c9e7db90288343 0x5bc2ae80cf0fbd 0x6740308d89034a 0x181c13d82430796)) (q (w 0x19c41b98c1304ea 0x15c14f8b7e834b 0x6940d9800f0162 0x171410b867d094a) (w 0x36242ac82fd0cde 0x15e33885c118e6 0x28e401d8e170a6d 0x3c437886b02da)))) (q (q (q (w 0x1af47128057036e 0xc3c1b181c50d7e 0xb9c33582fd061a 0x14b42e085c51b16) (w 0xdf41cc902880af 0x49c53387e6834b 0x6dc0aa815b001e 0x219402b812d02da)) (q (w 0x15e06281690a5a 0x9ee1d089390749 0x171416180571059 0xa4c6d981690b82) (w 0xa4e20483ca80af 0x2b7202bc05710a5 0x15c161c2170716 0x5c2c1405782d2))) (q (q (w 0x9ec1278fb682d3 0x157637a85379472 0x1f7e29b84431b85 0x15e40080571081) (w 0xc3249cc0771b25 0x19bc6cf4a3985d6 0xf3c30783730b76 0x12ac257890d1186)) (q (w 0x2b6c2544add8cfa 0x2b6e36588c30c1e 0x3cc259bc4731ced 0xa1c75e82670686) (w 0x3a9c1958e2d130a 0x2dfe09b82e91242 0x27b46cc8dc11219 0x24845d48b7e9b67)))))) (q (q (q (q (q (w 0x38b4416813705d2 0x29fa02bc0570b32 0xe0459b4a7f822a 0x4dc6d88d990956) (w 0xc4413083a4966f 0x4dc6d94ba986c6 0x37066b483f49b67 0x1b9c46185c516bd)) (q (w 0x15c4004b5f86f6 0x27fe46189fe80af 0xcac73ec04b095d 0x14947094e978276) (w 0x3b0e21583f49d7b 0x129427185330fb1 0x1a3c6148eb88fb3 0x1a3c5c086670cd6))) (q (q (w 0x3af607b8ebc9853 0x19ac4208af71fbd 0x14947268d809dab 0x149476a86bc9b03) (w 0x3e861df83f49dab 0x3e8e3348dcb07e9 0x360275eced51d79 0x8747184d819c76)) (q (w 0x15c6c08ebc9c77 0x5ac033855c9b03 0x21a275ec0f901fe 0x372c7094d819b02) (w 0x150429d8c2907ea 0x3b5610b84a51ede 0x129476a8a211cc5 0xe940b28adc9cc7)))) (q (q (q (w 0x8ec11c830903ea 0x389a75ec2b91d7a 0x206c75e887d1442 0x21dc42a852d1cc6) (w 0x3142528d811086 0x14da510c05701ee 0x37f42a98e69205e 0x1f662a487d89b03)) (q (w 0x1f626c0c1bb1b01 0x1f66510805701ee 0x13f471d8c290d79 0x6ec6c0887d0aa2) (w 0x28843ec884310aa 0x15723ecc599018a 0x3e407f813502ca 0x28861e58df48abb))) (q (q (w 0x37a40cf809b1c96 0x3a712cfdb1c4a 0x1e940ad815514ce 0x15643f38e2504ae) (w 0x11a41e78b331b52 0x5940db84ab095e 0x12ba533c0f70a5a 0x157437a81710082)) (q (w 0x21bc29b80f901fe 0x1b9c420885314ce 0x16da533c0570fb2 0x19bc468815b020e) (w 0x19f410e8af7164a 0x8840ad805e820f 0x3c04383df0162 0x128404b80931f42))))) (q (q (q (q (w 0x19a434d819f14fe 0x3a058cba11fb6 0xbf40ad84a1078a 0x2c457b8b250ce2) (w 0x17640838e248163 0x2bdc71240b18162 0x251425186711f42 0x2c42ac85410a76)) (q (w 0x1b9c29680f7094a 0x299c3ec884100ae 0x1b4c43440b19f32 0x1afa058c7d90162) (w 0x19a433685b30c7e 0x41c2718944820f 0x129433e82170a66 0x35f2083c5c50a92))) (q (q (w 0x59c257890d0846 0x210231fc0f901fe 0x152437380f7020e 0x41c4d88842820f) (w 0x152437380c50b8a 0x410c09684aa820f 0x138c24e866908d2 0x3dc2998549094a)) (q (w 0x26c642085490dce 0x4d46d5825f1b8d 0x6ec31f8171025a 0x26c442188551036) (w 0x3143ec80b1020e 0x15c07c80ff0b32 0x412a083d0410163 0x3e407f813502ca)))) (q (q (q (w 0xfd42708df68fb3 0x66c0cf84f50832 0x13d62968f391f12 0x3143ec8a19209d) (w 0x12a45e3877c9363 0x160432886570d8a 0x1a842ed88ed039a 0x6e48274581818a)) (q (w 0x16046d684fd0aa2 0x3f9c40d89b110fa 0x41c42184f510ee 0x3dc2cc80c5094a) (w 0x2c402b80f901fe 0x41c36b8868820f 0x1f6425544f58162 0x1294271894508d2))) (q (q (w 0x1b5c437859901ee 0x24465445818daa 0x153427e819b033e 0x12c3f482390c66) (w 0x2864257890d0076 0x206c3ec863f069e 0x1604421887d0586 0x3dc2cc80c509ea)) (w 0x41c36a805701fe 0xb18162 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(22,14765211781),(28,7231862348606625349765),(43,9335092931777203462164),(44,74357498236005667501695111),(57,8120885333),(61,84122707042437),(67,92369178460297),(68,1071984270166769830),(70,8412530502476195242009),(80,1216014784571498502),(88,5132063717805465761081350559277081),(90,113260906021007),(93,1153054008711561402),(95,5476443726140886613743508215889926),(98,16979255381),(100,1121523314164293729),(108,53332421550148),(109,33853944789827131569438764),(113,140754200231990),(115,463926291520200745),(120,100067639189659),(133,4538191810746502094868),(156,8191219159922933678222),(162,100615582834820),(171,14429642884),(180,454917440850173957),(193,722987208486467894123423760388),(198,8191219159922732351630),(199,1126004372998078611),(208,8301732974134400450693),(210,30527775305754884700274694),(212,8892267488467496321164),(218,1139547611433148648),(223,1035933475599687744),(224,75264155684703895750516887),(249,71637415128336662732808358),(255,463926292795170823),(262,10847144912193109417993),(279,532539),(280,999912929481638033),(287,67077793480751),(292,141298586280021),(298,220455974060076),(308,74357793388417197140197542),(310,17531453764973553806098438),(312,2292073234949162710815533139550214),(317,1819516376227217440),(328,77380587498685011130130452),(329,125358352932996),(333,860283745827127432),(335,9076838540038198648975),(343,100615381196903),(345,2271852729299684337512623165022254),(356,132503634845865),(358,9445872508950931841214),(362,9187518997881305768086),(363,106115624181905),(377,508960090381033489),(384,8188207151),(399,68727060865116),(400,9335137965575863828625),(401,74357498236005667501957255),(410,104465886920854),(414,382835107532316694),(419,118209782145156),(420,436896998315204629),(424,563017031214342189),(425,936832844864536709),(427,140754200363191),(428,1108009767241474203),(429,1031423831812767798),(438,1139534413736370345),(440,3763586205431351590988),(450,10134151253),(457,224851335888900),(472,140750440882225),(494,74357129229057803783684231),(502,224306412503116),(509,84122706968597),(530,3579060199204315201558),(531,490925348289396781),(534,7637807827212045525128),(549,563003284902903825),(565,184665178586136583),(570,14351972260597132320786),(576,8560158544446727987336),(581,1819489987813892140),(598,1819522976518250549),(602,213856219611140),(605,292766963879641105),(607,999917878962077846),(610,3285287),(629,999917327528108167),(635,117661972979867),(636,76171403451734880096239771),(637,9224385468831423414426),(648,436884899660726280),(654,9445872508950864920789),(656,508967237945114662),(660,139103322218702),(667,1819516376227160096),(675,1008928926440472731),(679,1031423831544316038),(682,77682560577619534850367654),(686,34155364430345214162558997),(695,213861857525859),(697,9445872501804441706664),(699,53332421550112),(700,4501496501875354517541),(708,454910295165779973),(709,128106796458149),(710,16980287669),(723,831929559901757939104627564577),(726,67625669918740),(730,9076770979995400183955),(732,454893802491289620),(758,83568588398613),(761,901257829432690471489281269780),(770,8449626711987856973988),(774,990910679572062229),(778,508963389318815791),(796,1040433780786299047),(802,1013423728363749521),(805,77380144848956864486310063),(841,563000537063768090),(849,9335137992517187502287),(850,1139531659587985489),(855,68726725247036),(856,563000534513369133),(858,84122572750871),(860,1153060608667255003),(884,12953510064),(885,8302025743849005637831),(886,216055242866692),(887,72543814246061062355009672),(888,140754468831445),(889,213858904293420),(890,222652312633348),(891,3318039),(892,959366236768223379),(893,68726255427661),(894,4021678471983831351342),(896,3318025),(897,1040437629076996246),(898,3318029),(899,5963280981679716535897700746731526),(900,3186959),(902,3318031),(904,62129655570512),(905,3099287203109908037636),(906,563009333827764284),(908,3252503),(910,3320765255823988736044),(911,3350807),(912,8818584112559428124822),(913,37480832969660160073408558),(914,563017030409134125),(916,3318043),(917,8892344070006422151300),(918,33551713172779043142451252),(919,3318049),(920,3350817),(922,3252517),(923,454899300049461268),(924,3350821),(925,3186983),(927,3252519),(928,17531416866987303042596868),(930,3350823),(931,216057927548972),(932,14646976032994075500562),(933,136903762026582),(934,1153060608197492910),(935,222105241501740),(936,224854020571180),(939,15101305038),(940,213861052039244),(941,216060075294796),(942,2515298598551167508531403343396908),(944,70126110063690805182537894),(947,3350845),(948,140754468700353),(950,252563344687385440337195581444),(953,3350847),(954,1040435979809554582),(956,3219781),(957,3252549),(958,4095636590559383044100),(959,3318085),(961,3187015),(963,3252551),(964,3318087),(966,222657145061452),(967,14942268070955837972498),(968,217709342736460),(969,14647120165776485146642),(970,16980353120),(971,224307217989731),(972,16845824150),(974,3285329),(975,3318097),(977,222108194734179),(978,999899734134145169),(979,549501283858915383),(981,9076667379610442629270),(982,22542538678277),(984,3318109),(986,9187514495383337353363),(987,486444288650321940),(988,454900949786730537),(989,18135842856281024290144260),(990,18135842856281025699545094),(992,8560329705973257527462),(993,56631627014151),(994,3285357),(997,8560329705973257527465),(998,990910129817288852),(1000,26391030702085),(1003,140754468700371),(1004,279805280065956307777127374869),(1005,9445872500154570547348),(1007,153824579472834457861469249420627280134150),(1008,139103322210497),(1015,70126220793698691430146184),(1033,626464154967900283112217976852),(1044,139103322153153),(1054,499771),(1110,56630687973455),(1111,139105000063189),(1112,689131017068421254),(1113,84122438606985),(1114,12148121733),(1115,1107989974220185750),(1116,12148088965),(1117,1024062),(1118,1139547611097522392),(1119,95118830026900),(1120,563009333223923780),(1121,679998),(1122,108313439240333),(1123,382838957232504857),(1124,382838957366747161),(1125,68725986926624),(1126,136903760986196),(1127,9445854485198653915232),(1128,1071984270166614182),(1129,391843406298685460),(1130,67077793439806),(1131,250093509938992619872183500836),(1132,463909798443147286),(1133,247720521641435143),(1134,140754200354985),(1135,5838888982),(1136,117107988676740),(1137,130299712094256),(1138,34088551882774),(1139,1153060607593390253),(1140,1080990366486618164),(1141,10268893316),(1143,70126147164368727669645445),(1144,12953575596),(1145,60480052568134),(1146,136903761535060),(1147,119305065365528),(1148,119307280253024),(1149,119305065463832),(1150,33854018585810625662386222),(1151,119307280056404),(1152,119307280056406),(1153,968378385771675798),(1154,1024110),(1155,8389255183),(1156,3800484172986658922534),(1157,1108009217821393049),(1158,7382687766),(1159,7382687814),(1160,8389509182),(1161,99517480640660),(1162,8187813943),(1163,8389140535),(1164,1040449722765156487),(1165,16577372308),(1166,3172948079714691497988),(1167,106115355779241),(1168,30240126828564),(1169,35737819283488),(1170,9335097462319832473769),(1171,84122639433780),(1172,9150274193224595308596),(1173,1153060609002873052),(1174,140754200232119),(1175,1482899),(1176,12148162581),(1177,16643711061),(1178,1013430876867567764),(1179,855784545856987271),(1180,7305671852795540676743),(1181,1107989974219931795),(1182,131951059804252),(1183,508960088569397265),(1184,1153060607593160878),(1185,7584145470),(1187,121510666346702),(1188,14832804046),(1189,12282405012),(1190,15089679859869974413318),(1191,105015844151461),(1192,140754468872397),(1193,136903761535062),(1194,119307280253014),(1195,8781695141206178586793),(1196,100617059377302),(1197,14295687349),(1198,9297843613625530097688),(1199,9076770979995400429718),(1200,626467786025566774630070681732),(1201,139104395731113),(1202,1013428677844189334),(1203,745534),(1204,116010759012502),(1205,507955),(1206,84122639843460),(1207,77380587521269540660576461),(1208,120960574431365),(1209,16980353230),(1210,46733808001044),(1211,104465886945415),(1212,5838979094),(1213,968374537145335958),(1214,127007486173270),(1215,1121531562716487833),(1216,454896551270359060),(1217,35738154885152),(1218,32989040254996),(1219,959350843269759108),(1220,117108257235078),(1221,10268876934),(1222,8389361724),(1223,8389492796),(1224,136904768676053),(1225,35737819299878),(1226,12953444519),(1227,118757524570245),(1228,8265105224756295286926),(1229,45633759518740),(1230,83023128215684),(1231,4362526742),(1232,56629211357225),(1233,31133160660864922755940356),(1234,76171182117838041390874820),(1235,76171182140357687318487176),(1236,69823731201487537983512728),(1237,110620845065366719391342655),(1238,945853788350218387),(1239,37936372719621),(1241,623994323909329235074650570885),(1242,32989040255012),(1243,68723436593188),(1244,67074571862063),(1245,16980336855),(1246,9335097462319832735908),(1247,1567320846489067599),(1248,34088551882790),(1249,12147925126),(1250,12282404998),(1251,1153060609606778989),(1252,14295687315),(1253,2056254),(1254,824220861128695890),(1255,454892702644117542),(1256,7584145459),(1257,12282404997),(1258,17181450294),(1259,508960089911697440),(1260,8389492828),(1261,35737819324454),(1262,54431530385428),(1263,9335160511064878760114),(1264,14462535618802949210158),(1265,486444289657053225),(1266,140753663172791),(1267,8855464076159572877366),(1268,1153058409375523029),(1269,508942495712092192),(1270,47833453879321),(1271,9445872497404247785617),(1272,8560320698775009263749),(1273,454892702174330888),(1274,563017031214440493),(1275,47833453846550),(1276,62128916791313),(1277,1139547610493542593),(1278,60480052420678),(1279,1044962112981942327),(1280,70126147164337935236415580),(1281,217707194990636),(1282,2140029502323630850052),(1283,218254266122244),(1284,140750441799847),(1285,414377898519330836),(1286,9076811516241478590614),(1287,74357830281905344559308966),(1288,131956697178221),(1289,4169401045560032829465),(1290,17181450256),(1291,7305658334849832984711),(1292,436871705521209361),(1293,116562259910788),(1294,71335183677961894102401192),(1295,4612100396326712680473),(1296,75868507887024621969637508),(1297,8892402627796626964589),(1298,563017029805252677),(1299,127005875298344),(1300,563000536661000252),(1301,9076653868811292082326),(1302,95119098388615),(1303,127004800630824),(1304,81919790981188),(1305,12282405028),(1306,563009333223923732),(1307,495452589698629654),(1308,32989308690452),(1309,99517815898244),(1310,1139547610426122409),(1311,1040433780048076967),(1312,1427703210793713745),(1313,9445872497403442266260),(1314,14765482124),(1315,382836208453320729),(1316,120957957210257),(1317,563017031214735452),(1318,141303956250688),(1319,125906363785389),(1320,8560320698774942154901),(1321,414377896640176147),(1322,121510263562405),(1323,4169419059958408093734),(1324,13826097307),(1325,382843355278901268),(1326,4501510013223724130348),(1327,382835108740366361),(1328,1153027619761283225),(1329,132504104681649),(1330,238708374114467845),(1332,1062946280693858449),(1333,1475820599486753849348),(1334,79172421296209),(1335,292763115857453076),(1336,9335097462319832473764),(1337,30240126844950),(1338,139103053717710),(1339,141304224751680),(1340,508967787298168864),(1341,108312969494662),(1342,8892267487367984693388),(1343,14765695123),(1344,936845491127328910),(1345,68725651243059),(1346,563000534983155732),(1347,1031445275444158597),(1348,117110270509203),(1349,63475173264295088192798852),(1350,68725651284021),(1351,33854018585804027250196524),(1352,9224480046622218576019),(1353,1121531562716471449),(1354,23112737947774411899109361344386833404154432815272),(1355,14765744276),(1356,9445872513349582520501),(1357,1153060604975915181),(1358,382836208453361669),(1359,936844941103145105),(1360,8188207207),(1361,1153058410315129045),(1362,136905372786913),(1363,1121523316177813670),(1364,106115691372716),(1365,74357239914028594649227462),(1366,9076811514592278274246),(1367,140750441578548),(1368,972895730301067411),(1369,302086689357514680561196957728),(1370,563009333827960868),(1371,79167588868105),(1372,60480052568102),(1373,125356876406952),(1374,1107994922022486151),(1375,131957435981998),(1376,4095641104608263618604),(1377,8781695141208258961583),(1378,972877037260972165),(1379,62129320009798),(1380,62129655570480),(1381,140754468946029),(1382,17181843649),(1383,1153045214162247888),(1384,9445818456959042117839),(1385,1153045214162190541),(1386,1153045214363582679),(1387,609136019573621941037767655577),(1388,563017031214735420),(1389,9076838540034976702526),(1390,1040432130377310230),(1391,576949881743031782161245421718),(1392,990910129817288885),(1393,118757524684933),(1394,136904701681880),(1395,1153058409979633880),(1396,1121528813870391512),(1397,12148048025),(1398,17181450385),(1399,8781474434586324025489),(1400,16845807764),(1401,95117554851974),(1402,9445746397716005118097),(1404,139104999973057),(1405,140750441865361),(1406,137451705688242),(1407,12147826821),(1408,14765482132),(1409,1153060609606951141),(1410,1080990368634101844),(1411,9076843046387410083975),(1412,11946590260),(1413,118761551470745),(1414,15235195044),(1415,9445872500154704789710),(1416,8892371100950437871782),(1417,1040432131183132807),(1418,12064675088394053337134),(1419,1031423832416747653),(1420,1107986125795221654),(1421,9335183005420965167254),(1422,1040435979809628310),(1423,9335178533710396661980),(1424,7785350250756039655556),(1425,1080943079768596521),(1427,122105234316143551899140102),(1428,120957353230469),(1429,56631627399206),(1430,139102985764973),(1431,792725353370058887),(1432,131951059410985),(1433,9335065929974743187604),(1434,9076870068535266418886),(1435,30830818381361840832692228),(1436,7969952822021810364549),(1437,106115154362518),(1438,118759537975444),(1439,1130533264211607716),(1440,8412706206639713484948),(1441,1121500773102297238),(1442,67706560945655461406220313),(1443,77380144799411771899838671),(1444,117112149426308),(1445,508929300297359377),(1446,454896551270432809),(1447,990909030103941189),(1448,4612194980714644938793),(1449,64986515114354796263473287),(1450,98410451886102),(1451,12148162693),(1452,9445872501802294223016),(1453,8187682863),(1454,508942496047636512),(1455,5213193356221695936444693291212855),(1456,1026941673467609236),(1457,1026941675615199400),(1458,67076719501344),(1459,4575211414528975290444),(1460,9445872512250809188533),(1461,382843355748802580),(1462,140754200223957),(1463,31131979875570177766735876),(1464,9445872501804106162344),(1465,1026918033095172228),(1466,106115355779217),(1467,1787959290313760772),(1468,12953452607),(1469,102266259513485),(1470,508963389520142377),(1471,30830818381368988665061396),(1472,1564794),(1473,1837530776884428881),(1474,1837530776884428832),(1475,118209647788164),(1476,19647295310230786880356356),(1477,224308627095628),(1478,901211),(1479,1837530777756901457),(1480,68726725288021),(1481,139104060407987),(1482,76473413554718501061853329),(1483,508967237811044429),(1484,9261373529272213880982),(1485,247725470047715335),(1486,401455),(1487,119860458823823),(1488,9335178527112722571438),(1489,137451907014837),(1490,4132476041012858945552),(1491,212944427136656475319624056836),(1492,292763115857379348),(1493,68723839295520),(1494,1819489987478298665),(1495,11732683208822041788462),(1496,4575067281746565644332),(1497,17181450289),(1498,14429888659),(1499,6494006100305684603015),(1500,454889953395154949),(1501,35737349513248),(1502,3173083187703512612868),(1503,67624327634982),(1504,7382483003),(1505,37480722248671019093557292),(1506,490942942623146004),(1507,391858250309730311),(1508,972895730905170070),(1509,507963),(1510,34088551653395),(1511,1108003718786638002),(1512,118210453495989),(1513,3691388975),(1514,4501460462632102674469),(1515,1080994217999442092),(1516,391851654649405465),(1517,463924642386993193),(1518,990910679573217461),(1519,1139529467276443829),(1520,14967038156),(1521,124807321936022),(1522,4169419068205819101221),(1523,1139531659587993680),(1524,1085469776657350801),(1525,761192459464155268),(1526,792728651904958600),(1527,9335097462316812542088),(1528,8892375605650314944687),(1529,14646962519995230396420),(1530,8412706206641659478157),(1531,1026941675615436981),(1532,68727060865084),(1533,9298185950420471021628),(1534,563012082607071317),(1535,1085494518219399313),(1536,2361457992901419450412),(1537,1085481321462112396),(1538,140750441865392),(1539,4612194980717128228900),(1540,76473782543651419736080556),(1541,68725651243067),(1542,2361467001750143008812),(1543,8191327264458147291268),(1544,3320765255824458498092),(1545,12819292332),(1546,167679415926828),(1547,33852284393686771224117264),(1548,1139540462862188716),(1549,3099395315889445421062),(1550,14905473675745324285998),(1551,1153054008711561361),(1552,19042574141505591390339090),(1553,463909248888660009),(1554,30239858483222),(1555,62129655259183),(1556,1130530512345284695),(1557,56631425687559),(1558,68725651284027),(1559,56631627227183),(1560,382828510462550021),(1561,59380540940324),(1562,936845489248256133),(1563,8412688192243149996164),(1564,68726725247067),(1565,1459212464192790532),(1566,1153060609002873019),(1567,59380540940356),(1568,1121517267924459668),(1569,1513271053555212304),(1570,131404123218092),(1571,55531578957860),(1572,2515249074903823188992562502352900),(1573,968378385771675814),(1574,9076820523440733208726),(1575,16911966263),(1576,68725986992160),(1577,122610177990860),(1578,463926291654434857),(1579,14832083052),(1580,70126220933327874010955926),(1581,562985690770808864),(1582,609136625549358428175966994566),(1583,508966138433806377),(1584,8523395679932774531204),(1585,120960037585041),(1586,1085481871150817420),(1587,14295670962),(1588,792713258406576263),(1589,14631403599),(1590,131957436063918),(1591,80274080768134),(1592,117110136520868),(1593,130307430326404),(1594,1468220762757849127),(1595,1643868844672458756),(1596,33853944789819434383802372),(1597,463904850171019311),(1598,463906499438460975),(1599,2089231806845254059076751080964100),(1600,56631426162767),(1601,463924644199129120),(1602,92918531629193),(1603,292766964148076561),(1604,563017030878896181),(1605,1013431426489106636),(1606,123709890928846),(1607,140754200223897),(1608,33853944789819433645621292),(1609,1764772674006149489202814628544516),(1610,8389533799),(1611,1139547611433017560),(1612,563012083211083824),(1613,1139534413736353940),(1614,972869339001831570),(1615,1139547610023387289),(1616,9335065929974743072916),(1617,9445872513900143747292),(1618,633901773527633379456808452240),(1619,17181450423),(1620,10402971780),(1621,819711761392771113),(1622,126457663250569),(1623,8892375604549394137252),(1624,855784546259615879),(1625,131404995559591),(1626,139104395731127),(1627,972877035583185029),(1628,1139547611432943809),(1629,1564782),(1630,1139547611433148632),(1631,7969961814377993674887),(1632,508966138030718993),(1633,609136020532996765652402487430),(1634,1139534413736370321),(1635,1153058408905498777),(1636,118757524643975),(1637,14831853600),(1638,118757524668551),(1639,118761685459092),(1640,37480242588286357860892692),(1641,490917101146767368),(1642,1139548160047939757),(1643,2089311044680134223620899460161575),(1644,8892375604550803300525),(1645,140754200436967),(1646,9187550532977523703905),(1647,1085497268072390820),(1648,1139547611433148645),(1649,1121526065091354820),(1650,1121523316177084485),(1651,100615448576132),(1652,12282159236),(1653,9076770979996407218326),(1654,5132024103121443089840328007811204),(1655,1121527164602982497),(1656,140754200355045),(1657,8188207183),(1658,495443793135919174),(1659,990910679707459780),(1660,106115624288401),(1661,743162665241452636),(1662,1035925232349929606),(1663,1153060608667295957),(1664,125906229543045),(1665,7969961830873688367239),(1666,391858252256043033),(1667,16040583293),(1668,9224493560170953719986),(1669,35737819299862),(1670,4612194980714980483113),(1671,990910679573217413),(1672,563003285440184340),(1673,9076870068535266394247),(1674,436884899660742676),(1675,139104932864213),(1676,1076482369484349590),(1677,999914030134444182),(1678,8523368657784919343254),(1679,1067452079008948356),(1680,140754468642997),(1681,14647165178680061501444),(1682,990910675546194053),(1683,139105000169697),(1684,9076770979996205965462),(1685,1121518367436087446),(1686,761192459732680849),(1687,1153058409308528856),(1688,972894631594926228),(1689,436884902143926289),(1690,9076798002144061571207),(1691,1153045214564909261),(1692,8302007728900203028615),(1693,999917878962151559),(1694,1121518367436087431),(1695,609139043437913678975786860679),(1696,9076838537839242788999),(1697,1121528813937500375),(1698,9335137996365948010660),(1699,1139543212782297220),(1700,62128916733969),(1701,1139546509908025497),(1702,139102651064473),(1703,12953452716),(1704,14026547292),(1705,999912929481638023),(1706,1130525566757953671),(1707,1013428677710069908),(1708,8892344075504718643405),(1709,68727060881470),(1710,77380144848956864553558185),(1711,990910679572709523),(1712,138554573168781),(1713,1040457421158785193),(1714,30829748465705265861550086),(1715,35738154885168),(1716,9445872495206566863053),(1717,35737819324438),(1718,391848905400557593),(1719,136904701575337),(1720,508967236401635369),(1721,118759403757718),(1722,1085480221950484616),(1723,140754468700270),(1724,88255274414892394825711620),(1725,9076798003793396162710),(1727,130299711848496),(1728,34155917976801307907235865),(1729,1139543212245655772),(1730,7932955736241568268438),(1731,126457663250599),(1732,9335065929974743187652),(1733,1040432131183288470),(1734,1121523864859762841),(1735,139104932995303),(1736,139105000063069),(1737,7305658333200229924999),(1738,98967322140813),(1739,4612122903329531928601),(1740,47832447107094),(1741,131957436039345),(1742,761192459799789700),(1743,1040435979809603750),(1744,3320765255824324354092),(1745,9445854497302006997205),(1746,1139547611097506012),(1747,88859848212345678522023942),(1748,1040457421293019305),(1749,127005875339414),(1750,1139543212715376833),(1751,7584145507),(1752,47832917008409),(1753,1044962112981884953),(1754,972861642084778119),(1755,1153054008711528620),(1756,62129319714871),(1757,74961665921338909469622420),(1758,1121528813937500376),(1759,16617114660564635238629881849370001412),(1760,77380587489741044532781262),(1761,1002762262861044451125259501574),(1762,47833118334998),(1764,9187437930889862357145),(1765,1153060609606852813),(1766,252566971723193293342576549927),(1767,990909030104408197),(1768,184665178586120209),(1769,116010624778388),(1770,9445872508951535820977),(1771,1157557060663509113),(1772,563003285574426644),(1773,563017030140862524),(1774,436871705521192977),(1775,391851652703002645),(1776,1121528813870293145),(1777,175378145067084),(1778,5132024103121443089840328007811207),(1779,136904768684215),(1780,1080994217999433876),(1781,1157564208629153856),(1782,2292152472784079615701248995540996),(1783,75264192569184845861150872),(1784,140754468946133),(1785,1139532216391082190),(1786,1130524467044843668),(1787,1153045214430691535),(1788,79171347513409),(1789,37480131907821365780660300),(1790,53332488495129),(1791,436896998047211552),(1792,5192923327529889708908190853595304),(1793,1139532215988297893),(1794,1139547611097506004),(1795,1139534415213011092),(1796,125357547167876),(1797,139104395829441),(1798,139104396026081),(1799,127008694263961),(1800,83572547723273),(1801,9445872508401713119380),(1802,483383),(1803,454892702778163205),(1804,463893304023654407),(1805,47834460512281),(1806,140754468872417),(1807,1139547611433148585),(1808,9224480048822248685746),(1809,140754468577477),(1812,70126147164364328347664516),(1813,33539064520742),(1814,391843405828882440),(1815,47834258939923),(1816,1153060609002799278),(1817,105011749986407),(1818,508962289807368260),(1819,132506252222647),(1820,77380587593330983257538729),(1822,47832447107097),(1823,117110136520857),(1824,1013427024415490181),(1825,959372835650085017),(1826,74357719601440902302277839),(1827,8412688192241069621380),(1828,131947905556497),(1829,139105000063201),(1830,1153054010859307213),(1831,53332421533776),(1832,62127776063527),(1833,7583981647),(1834,1139534415213011140),(1835,3984951630216428855321),(1836,1026941673467609241),(1837,292766964148019217),(1838,84023517582450822507331602),(1839,8191327264454321799303),(1840,279804977871408416812245041188),(1842,382838957635182617),(1843,123709689569425),(1844,6510190624),(1845,9335174030110970544343),(1846,1121522215793647785),(1847,1139547611097399511),(1848,2292152471876795013740459003682836),(1849,131956831281231),(1850,29139474219027),(1851,30829305680793252013326340),(1852,8781695141205171814550),(1853,105560700411959),(1854,47831373234183),(1855,885524789128048197636),(1856,247606143699950350403966746630),(1857,5192893616968946859784893688610984),(1858,17531416839961858464342022),(1859,139104932864215),(1860,14905261978522136944672),(1861,495452587550883862),(1862,30240126918694),(1863,56628540252207),(1864,454892702778335252),(1865,1044931881915957381),(1866,9445746396616157954201),(1867,47832447205383),(1868,968389931113570457),(1869,3542193746401240399948),(1870,37782363340203725060235317),(1871,8560329705974398263431),(1872,123314603001751481291939888),(1873,1031424932129742981),(1874,1067476821644869837),(1875,391847256133115929),(1876,16577372313),(1877,238718270792957957),(1878,1139534415213011077),(1879,463904850171043881),(1880,563012082741321776),(1881,382835107062530056),(1882,37783101318059662709833774),(1883,216195324652494865),(1884,589329282504707861550000816215),(1885,116561924366485),(1887,549493036447842323),(1888,14647264289761727758386),(1889,119860794851527),(1890,47834259185683),(1891,436884901674221593),(1892,4161200166),(1893,9187491977934352736390),(1894,999917328065290406),(1895,8191327264456335212694),(1896,55531914371117),(1897,118207768854664),(1899,1842007985816510510),(1900,562985691240636464),(1901,31131795439656287464644612),(1902,4612122914324849532953),(1903,436884902143983641),(1904,30225285519868054475153412),(1905,68726725238869),(1906,14765203603),(1907,16577372324),(1908,53331615809553),(1909,563003285440045109),(1910,2398315446753254703125),(1911,486445391383273513),(1912,7382507575),(1913,463906499438485545),(1914,563012082741026871),(1915,162179173105668),(1916,309518561313305554164793163820),(1917,118761551241366),(1918,34156176249234388490338350),(1919,140754468741339),(1920,126457663250575),(1921,69521425955105635424518294),(1922,17531453733450004876681220),(1923,454892702778204165),(1924,91818415226921),(1925,8188125263),(1926,1824012829767278596),(1927,454899299512557576),(1928,382819713698390024),(1929,76472970819353782246613160),(1930,454917444138770437),(1931,14646962510098753290244),(1932,382843355748802585),(1933,7382507579),(1934,62128246104143),(1935,563017030879060045),(1936,1153060608197492909),(1937,283753167957860360),(1938,143617668984422448746939432964),(1939,508942496182009897),(1940,1842020078028251140),(1941,68726724976693),(1942,13429788191944442781740),(1943,4575224926977527496773),(1944,30829748429675369062522886),(1945,222105711403052),(1946,8117540287059636330629),(1947,633901772974231057246595768470),(1948,139104060448961),(1949,120959500714117),(1950,67627347927078),(1951,7584145446),(1952,4575080794195117850668),(1953,19647332235249081842548777),(1954,945856537129287827),(1955,74357129229057799958372487),(1956,761192459732680720),(1957,14647097629632178044934),(1958,68726725025851),(1959,8560329677933764706449),(1960,391835709247488007),(1961,79169199546393),(1962,12282405017),(1963,508942496181723153),(1964,76473118411320769761362089),(1965,9482765964655509372982),(1966,17181450412),(1967,2398360480549229871108),(1968,141304224555072),(1969,9076694401208206639236),(1970,1085497268072390852),(1971,7583809583),(1972,71335183677961894102442152),(1973,12885925943),(1974,441403896880578610),(1976,9335083949869669654692),(1977,4501469474229873811500),(1978,7382458423),(1979,8389255239),(1980,68725315878991),(1981,123710025187532),(1982,34155880939180379420876841),(1983,15089684372816524361732),(1984,62128917176352),(1985,727939572700690847966047551493),(1986,30830486412029407640477702),(1987,1992356458997481521156),(1989,104466155225230),(1990,16175079617),(1991,104465886920839),(1992,999899734134145166),(1993,139104060407918),(1994,16844857399),(1995,4575080794195117875246),(1996,16980279383),(1997,972878135094837384),(1998,8388993063),(1999,33551491978487742350098473),(2000,1031444175731146949),(2001,9445872502353728004302),(2002,67074370428967),(2003,1085493419445690537),(2004,106114416189595),(2005,140750441865385),(2006,6715299436706505596949),(2007,120960977109132),(2008,140754468757724),(2009,67623992074276),(2010,562985691240636436),(2011,1819489987679658030),(2012,100615448477828),(2013,623994323909329235074583462020),(2014,56631627382820),(2015,1153060609606852781),(2016,76473782543651419735621777),(2017,562985691710447648),(2018,563012082606833700),(2019,792729751416569992),(2020,144128933447737351),(2021,92919001415815),(2022,125906363785385),(2023,1153060607929073880),(2024,9335178527112722858190),(2025,130303738986644),(2026,1157561458710020209),(2027,454899300049502253),(2028,72542264476329302475374645),(2029,120957957406868),(2030,563012082606809141),(2032,106115020169364),(2033,99517144907910),(2034,9445818456959310561485),(2036,139103321989289),(2037,3136216737647807332357),(2038,4169464109700120789036),(2039,1842018978516606982),(2040,67077793103919),(2041,37782363340203724858834988),(2042,1819516376227225653),(2043,1121531562515169449),(2044,3726688205987186515988),(2045,106115154387089),(2046,1153060607592636519),(2047,1153058409308422313),(2048,238708374114541573),(2049,72846340961463739788607638),(2050,270245118056177705),(2051,4575080794195117850661),(2052,4575080795294830805029),(2053,148570336168010611489771765766),(2054,47834258923527),(2055,62128917061649),(2056,120956547899525),(2057,1130530512345358486),(2058,689133216293077137),(2059,15435964478),(2060,1130507972356915350),(2061,4169464099250867585028),(2062,508967235126427693),(2063,247607655078599311672366743558),(2064,307042983687456028572718080046),(2065,279803768539647828825739567124),(2066,139102718173331),(2068,30527775292244086690578438),(2069,47834258939911),(2070,1002762262861044451125259501593),(2072,77380587467159813738536980),(2073,1819489987612475424),(2075,9335174032859749687509),(2076,77380587521203009266982932),(2077,1153060607929024725),(2078,139104931807316),(2079,9335173996566738010164),(2080,140754468643009),(2083,1153060607593210006),(2084,77380587548294986983727191),(2090,53332153065504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2695898 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12bc48680670ef9 0x2c4416410782e2 0xb0e09a846a8163 0x37121a7c21d1851) (w 0x71c6df446b826e 0x3a5c3be44f5839a 0xba409b89ed121a 0x2c42cc80f901fe)) (q (w 0x39f459b40b180ae 0x20b22c0c1371b32 0x28bc04440b18162 0x12bc48683cf0c1e) (w 0x210231fc5c70452 0x129431f812d05aa 0x1f6a3bec0b10c7f 0x8ea3edc6cf09aa))) (q (q (w 0x1f6c43448ed9dda 0x1f6e058805701ee 0x41a4a2c4d510d1 0x214c07c80ff0376) (w 0x21ba083c5991032 0x15c08388530aba 0x2c46c787db0efa 0x15763689040820f)) (q (w 0x1f82083c0b1020e 0x41c7cc477d8a5a 0x35ac51e8852820f 0x1db44f647db826e) (w 0xfd420e81371b32 0x19a434d84a11c46 0x1b4440c85330d7a 0x16646b587db10a6)))) (q (q (q (w 0x3e407f80b101ee 0x3e64083813700ae 0xddc5d64057905a 0x2882058c3a50742) (w 0x67c4b88fc1012a 0xba427a41078a66 0x1db623884aa89eb 0x4223edc0571001)) (q (w 0x3b12084c4b50e1e 0x11cc255470f88e6 0x4223f0c1091f0e 0x7dc4e049b181ae) (w 0x4743ed4a218702 0x2bde21c856094cf 0x17a592c02b1f35 0x2cde1ef85bb087a))) (q (q (w 0x3a066c0a30199 0x135c0bc4c298056 0x5fa533c7db14ce 0x11ec650800f0056) (w 0x1f6c26b811d1666 0x299e53387db0292 0x2cce490870f04d9 0x2ccc5cdc13b1735)) (q (w 0x21a2599c83d05d2 0x11741fa4a6794ce 0x15a46fb851d1943 0x147636984d70a4a) (w 0x35f635e90131c61 0xc425a7c0f7169d 0x36da306c7b90c1a 0x1af4360869d0bfe))))) (q (q (q (q (w 0x36fe2fb8cde9b6f 0x3e626e3c5590365 0x14cc7094e2594ce 0x14cc8244e27823a) (w 0xba40fe832a9c77 0x189631282a09cc7 0x398a73ec5331b6d 0x2d3c4f14e97826e)) (q (w 0x6ac2a381b2969f 0xc4a216c0a9085a 0x136465c454783b6 0x352e26c8d4b1d7b) (w 0x1af2565cacb1ddd 0x12542c74ec5a032 0x38e434d8fa09dab 0x1a6c6514e399946))) (q (q (w 0x338c31084951f42 0x1a6e45e85f719de 0x1284776c3b513c5 0x33fc35e86690bb6) (w 0x3dbe292829101ee 0x2494164864b04b9 0x172c2fb86670d3a 0x192e2928db68593)) (q (w 0x38e2492c73f0f9d 0x3bfc6e042c98592 0x36de29284d70ad2 0x37da6e0cd211071) (w 0xf7c2dd4e3989ae 0x36da10fc627043e 0x24b26dbc5251c72 0x13643464f8789b2)))) (q (q (q (w 0x3e6e3348d889f13 0x3bbe40c8eef1059 0x3e6a7e0c65f206d 0x149467f86bd0b0e) (w 0x3e847d18d888b0f 0x1af42c38fc09b13 0xf222c3c4d50a4a 0x24224b0c96107de)) (q (w 0x2f1c37a490983fa 0xbac176801f175a 0x2d343dc83110cb6 0x242440c4bc7839a) (w 0x3e8e73e885c9f37 0x1f427e0ce7d102d 0x1c3c084c1091f2e 0xba45cd8a21107a))) (q (q (w 0x3f042dc8b4d1f2f 0x1a847d187db02c6 0x3e6c1748303018a 0x210465a88529f47) (w 0x39f442d4fa39f46 0xa245474fa39f46 0x230c36584a90846 0x3f5c1bd89db045e)) (q (w 0x3a127cdc2e91f36 0x1f0c32d8fc19fae 0x7c07c87e09fbf 0x100429982911836) (w 0x73407381ff1866 0x35f20ffc0c51032 0x21043ed814b0a66 0x18b47cd81ff10da)))))) (q (q (q (q (q (w 0x7fe4358fa30606 0xe8a6becd211059 0x7fc6be4f9b854a 0x20ae690882a83ff) (w 0xa242118b1507b1 0x25ac19384a90b3e 0xdec09d88c30d96 0xc1c619413b9b8a)) (q (w 0xc1e1d290290e46 0x3c3a3f0c7d10fc1 0x30843a08b1580d6 0x3e6e1be8f9a9b8b) (w 0x2e6c387837f2015 0x17dc3784fa385d2 0x2e6c5e5826c9fcf 0xba43878fa30616))) (q (q (w 0x7fe7f381fe9797 0x324a7d1c20d0469 0xbb446f8165003e 0x7345a683110cb6) (w 0x1f6a3dccbcb0f72 0x2a844118e271a42 0x14cc41286bd0d1e 0x2d3e5a782909927)) (q (w 0x1af42ed86691056 0x4104299885b0d82 0x20e2649c1ff1926 0x2f1e15c889b178e) (w 0x9ec3198b8d0f19 0x34845e3427b874a 0x39a46ff827b104a 0x21aa13dc3a50aa6)))) (q (q (q (w 0x4032319c82d0f72 0x3ccc38e8dc308e2 0x87412e825f084a 0x183c41188151d72) (w 0x1b14550891506e6 0x19ac347869d0d92 0x37fc35e8fb1184e 0x154c73484fd0d4a)) (q (w 0x1fe2212c22f0aa2 0x209421281bb1c4e 0x226c5a78dc0884b 0x2ec43a187068ff3) (w 0x12ac02487df1b86 0x2a846fd84710952 0x1b2448a83970ff2 0x1af42ed86690d1e))) (q (q (w 0x39a427e8dff0d82 0x9ec7cd85510aa6 0x8bc21280c50d42 0xe64690863284f7) (w 0x14cc35e868f0d92 0x7fc649842504f6 0x250c5d78aa084f7 0x18ce0a58b3a884b)) (q (w 0x2732383c68f138d 0x1f7e55087438ca6 0x21ba3fcce490fe5 0x3e5c599481583fe) (w 0x8846cf48239796 0x2e0c3b98424938f 0x2cce0fe8f3e939b 0xd3c41f88231055))))) (q (q (q (q (w 0x1a74550825d10ba 0x1b0435e86030d1e 0x14cc0b180c50d42 0x1f6c34781be869f) (w 0xd3c2998d210d7a 0x7fc820881710be 0x7f474541bf84f6 0x37fc3cf8452869f)) (q (w 0xe842a98e691e66 0x114e1d282ad056e 0x18445648f2d0c75 0x20ae12a876e902f) (w 0x24544208e3b10d9 0x1af46bb868f0c22 0x9ec0df88150a66 0x2a843838ac8837f))) (q (q (w 0x176c2eb8e0084f7 0x1c1e34085991592 0x1b1a40aca671121 0x224430887070762) (w 0x1af4301868f14ce 0x7fc0df88930d82 0xd3e308834e8763 0x19a45a783b1111d)) (q (w 0x34846f885db1066 0x207c42c85330de2 0x2b2440a43b1837e 0x224c1d882b90bb6) (w 0x7fc0df8303103e 0x14cc69086c11066 0x19a45fa41bf837e 0x4746f4819f115e)))) (q (q (q (w 0x13143b741ff8a66 0xa1c09b8425040e 0x2ae44a1890d07a6 0x10b21d8c611158e) (w 0x400462144c59166 0x3edc3cf86f50e0f 0x4c44b3837d0376 0x214a40ac4710956)) (q (w 0x207e2a481bf0daa 0x22ba419cc4716cd 0x1d40ba4a678f32 0x2d3e6f488ae9677) (w 0x2d3a5d7c81f03fd 0x1ac5324b4f8a66 0x2f2e1e888f2978f 0x6e45d24bf58c26))) (q (q (w 0x324e5b385510a9a 0x1f6c4508e731795 0x41540dc87f3172a 0x10046194d77901a) (w 0x20e445081cd01ce 0x6e43f98b950fb6 0x2ebc40688191cd2 0x40844e74b95903e)) (q (w 0x15b4619859f0cba 0x1f6c41c88a1039a 0xa3409b884d12b6 0x259c5c684a90956) (w 0x2e5464984710d2e 0x314350880d1aee 0x2e5640f8819175e 0x202c3088b2d18bd))))))) (q (q (q (q (q (q (w 0x2cb6299858d0fb6 0x204c4f180ff1875 0x14cc3528c5f106e 0x1ddc2c680c50fb6) (w 0x1a845b387590a9a 0x2ebc5ca8b2d018a 0x1bcc3d446a59032 0x144c15382b10d32)) (q (w 0x185c2a6863b0d8a 0x31435086a50886 0x204a352cb951032 0x1f6c47485330fb2) (w 0x2a8423884ab171a 0x2e54596858d0d2e 0x1f6640c881f175e 0x12ac02481312035))) (q (q (w 0x73c2bf86570952 0x153431a883307fe 0x1a941f384490bbe 0x1a845ca8b2d0fb2) (w 0x1a9640c8baf018a 0x2e345f381f91399 0x22643088e971e7e 0x14cc2c687db106a)) (q (w 0x2ebc352889b1012 0x1f82352c819103e 0x17cc4e7823b007e 0x6f45d245f3839a) (w 0x1a845b385510a9a 0x1f6631686a5018a 0x1f5411a87450419 0x297430f81c91e1e)))) (q (q (q (w 0x73c3a0420d922a 0x167c32e823501be 0xe643dc820d0ada 0x12ac25480490736) (w 0x370a106c37d122a 0x114c7db83971f3e 0x1d062a9855106fa 0x1d164938b411059)) (q (w 0x8342a884fd0e82 0x8bc34b8967171a 0x11c425484ab0092 0x206435280c50fb2) (w 0x15b452e47b98c5a 0x15fc3f0c1c90ca2 0x204e2018c4707fe 0xfe42bf87e10b09))) (q (q (w 0x1ee4409854d07fa 0x1ee631688190d4a 0x2eb409d85f30e89 0x144c3d787b10f8a) (w 0x314350854d09fa 0xf9c31681631032 0x1a943dc822f07d6 0x107c210890e8a27)) (q (w 0x1a0437387b90a26 0x1a941ca8549037e 0x15442d3854c883f 0x1b24117820c8a27) (w 0x154c2a684e90d8a 0x107c40045a788e2 0x15b48168c1c8be7 0x3e6c3a08dc50cba))))) (q (q (q (q (w 0x4c41178967171a 0x154427485f3026e 0x11c425484ab0092 0x1a9431687d90b4e) (w 0x8345c645a79032 0x169c117869712ce 0x206435287d908e2 0x169e82a820d8c5a)) (q (w 0x2f2a2f9c53316c5 0x17cc3ed880b0c36 0x1a9410685a70376 0xfe44f1420d883e) (w 0x17cc2a687fb07fa 0xf9c73481bb1026 0x107c40c86a5041a 0x1a941ca86e70c5a))) (q (q (w 0x21ac2a481bf0d02 0x6ec40a8452841b 0xf9e23884ab026a 0x3cfc4a182870849) (w 0x3e4c307864c87f3 0x17dc2de85711ed2 0x1096192890c883f 0x169e362828d0c3d)) (q (w 0x21022f9c6531186 0x20043ed813712b6 0xb5c3ba461f90da 0x1b5443742d78716) (w 0x1a962a481bf10a6 0x1d0655087431081 0x378c1fc47439666 0x184459988ad171a)))) (q (q (q (w 0x24c0a287028e8b 0x1ebe08e819f12e2 0x18f40a585db14cd 0x1ebc59887e7089e) (w 0x21b441688231082 0x1a843a185330b1a 0x1a943168163018a 0x375c0df47439032)) (q (w 0x1a9431687430a92 0x2a8432987448d4b 0x1d0c2248be68e87 0x11a45ef47438c22) (w 0x187c43684ab0fb6 0x21bc27185330e86 0x1b5434084a51032 0x214c3528549037e))) (q (q (w 0x8d4182865c8c3f 0x21b41cb859f0b36 0x12a4416841f08a6 0x13a44b38b8d1eaa) (w 0x4ec6fd884108e2 0x13f4220881920aa 0x1a842a885531cd2 0xe54373820d018a)) (q (w 0x15240df86810c3e 0x15240df86811faa 0x2d9a182c61f072a 0x39a406286a120aa) (w 0x2f7c33488ae883f 0x20041f38453905a 0x152434084a509c6 0x154420f85f70aa6)))))) (q (q (q (q (q (w 0x6fc34088190dce 0xc141ca820d0a92 0x6fc3408fd50c3e 0x83630f83950a92) (w 0x1312182c2cf0859 0xb3c0a58a891826 0x474524884104ae 0x12943f3813b0a66)) (q (w 0x152430f820d037a 0x15240df86810dce 0x1a047ea861f072a 0x187c1ca8549037e) (w 0x6fc0dd8800837f 0x258c0dfc61f041a 0xf9e3088b8c841b 0x29220ffc20d03fd))) (q (q (w 0x214a20fc11d153e 0x18b40ff84c58276 0x3edc6438c428c3f 0x1c6c37b87470f3a) (w 0x166c52e46a58e2e 0x35c06f8ba90cba 0xdf402486a5027a 0x259c5c684ab0952)) (q (w 0x8bc5b384710d2e 0x4154316816310a6 0x35e73485510aa6 0x35c09ec58d1059) (w 0x187c0ff80c50d42 0x1f9c08e8d2c81af 0x1a960de88410296 0x6fc30f80d710a6)))) (q (q (q (w 0x107c3f340d783fe 0x187e437844f083f 0x154c22080d7037e 0x3d2238dc55109fa) (w 0x2d9c23884ab025a 0x21bc221844f023a 0x47408387e68e87 0x35c0ff8853037a)) (q (w 0x1b546ae40d78e36 0x41e2e585f710a6 0x6fc083862d0275 0x154422084fd0c3e) (w 0x1312083c1bf0aa6 0x3ea209dc62d041a 0x67c0cd8a7f15e6 0x24e20ffc11d1f96))) (q (q (w 0x3b9400781490422 0x1bbc065842b0122 0x20452480a9058e 0x6f408e841f0fce) (w 0x4ec29981ff10a6 0x35c0df8549020e 0x52c4ac8f58820f 0x13f442087430b96)) (q (w 0x1a842a985511cd2 0x41c06b81bf018a 0x214c29981fe81af 0x6fc08380d70d4a) (w 0x3fc07c839281af 0x4ee2c687fa820f 0x250a0ffc6d51cf9 0x203479f8611084a))))) (q (q (q (q (w 0xc0c3ed880b03fe 0x35c3ff813b01ae 0x17cc492820a8277 0x8a448684230b3e) (w 0x12bc02584ab037e 0x2a847c2420d826e 0x12c329820d1ca6 0x366425784ab050e)) (q (w 0x4dc0df82291b62 0x2d7c690413b8276 0x12a42cf880b0fb6 0xdec76488c30d96) (w 0xe540df85490d02 0x4ec23580d70276 0x83606b88008277 0x5c423980ff14d5))) (q (q (w 0x12bc1e984ab02da 0x11c407f8c48883f 0x39a42a884ab02da 0x1bb43ce8706884b) (w 0xbac1c1876b0ede 0x166c09a81310cba 0x2e3425584a9051a 0x37ec23884e912ce)) (q (w 0x154c2a88e6920aa 0x4ec10686a1018a 0x1dac5c6875a8857 0x10ac22183f90c22) (w 0x20b409d85531cd2 0x35c3ed886c8857 0x104212442b8856 0x107c0b884af088a)))) (q (q (q (w 0x320c6fd441f8aa6 0x1932212c65708e2 0xc1c43585cb0bee 0x166c1d2865d0546) (w 0x2e3440a837d0c1e 0x4d4220822f12ce 0x107c6fd84e9094e 0xf442a98e690452)) (q (w 0x107e2a886a1018a 0x5a653281d502d1 0x21bc106841f037d 0x37ec2748aa0883f) (w 0x109445684a9083e 0x154c73480c50d42 0x107e215882d0aa2 0x37ec4b389ab1719))) (q (q (w 0x41546c0902d0fa6 0x1544734841f106e 0x314350842b0aa6 0x107e06b87db041a) (w 0x256c09dc13b1081 0x3fec3f9441f883e 0x6ec0df885312c6 0x4ec106841f0372)) (q (w 0x1fc2212c13b0fbe 0x1f6c212885d1ff6 0x6e40dd80d7037e 0x256c09d820d083e) (w 0x10242c740d78276 0x1bc209dc465081a 0x21aa0dfc8530daa 0x83636988191ede)))))))) (q (q (q (q (q (q (q (w 0x147420fc0d710d1 0xddc5b744259002 0x107c106882c8857 0x131615b87e6841b) (w 0x107c2928d830419 0x83620f86d31a42 0x18d41fa85db0d71 0x135c2b484411ad2)) (q (w 0x21bc40086111c72 0xac441544e98a4a 0x9ec1fc81f90d32 0x20b474b8f3f1542) (w 0x21b429284e910de 0x3d8440c841f041a 0x107c7b08d21083e 0x2e3478d8cd684f7))) (q (q (w 0x17842ef8ac70b46 0x21ac2b6861118be 0x9ec106881910de 0xe9405e823a87f3) (w 0x1e6c137826b08a2 0xff478e875b1786 0xae45c68ac91ae2 0x15d440c886f0c22)) (q (w 0x83406b86a107f2 0x114205ec86d04f6 0x1d6c799879b1eae 0x18ec2f085df0f1a) (w 0x1b5c6db420d8c6e 0x21646f58e7c84f7 0x9ec42943f981ae 0x113431a427b883e)))) (q (q (q (w 0x9ee13d880089d3 0x35c6f5864b07f1 0xec443743f990a6 0xdb442043b18452) (w 0x2f41d8886a8c3f 0x21ba13dc3f904f6 0x14741d8c37b1286 0xfe6400841f04f6)) (q (w 0x1476571898702f1 0x135c420814b126e 0x1a961308ac88c97 0x2132325c3730c95) (w 0x4445f546b99286 0x52c59e8ae302fa 0x192c35c84d70223 0x3bf415a8ac88c97))) (q (q (w 0x2ae45c683d31d0a 0xddc3088ac717ea 0x192c40046b986fa 0x107c05e83f9084a) (w 0xdec46c8bd887f3 0x19547e04425826e 0x2ae447986c507a6 0x12a2325c37d06ee)) (q (w 0x1c1e2cf84af1fbe 0x3f5c3e181311409 0x8bc4b589790c3a 0x1c6e4b58f070d96) (w 0x237c2398fd71ebd 0x100418347438956 0x74c0b285831866 0x19747998fb7164e))))) (q (q (q (q (w 0x1d0c09884a70dea 0x1b0c38385a507a6 0xddc2b684250c96 0x3fc0d2430786fa) (w 0x15b4183800102d2 0x1a8438d862d02d3 0x6943698d7c834b 0xfe413d841f0452)) (q (w 0x12ba0d2c86b017a 0x38ba183c13507a6 0x1ae40b4447388e6 0x8a4350871b084a) (w 0x8a435c886e82d3 0x256c41c44a7884a 0x30bc1384583909a 0x2ae45e083d3041a))) (q (q (w 0x18445fa8ac7171a 0x35c0b484a70b06 0x69443584250452 0x5a605e827b07f2) (w 0x69609a83d3146d 0x83629282c9163d 0x107c05e8fe910a5 0x836369820c84e3)) (q (w 0x135c1d881111081 0x5a420f820d04e2 0x179c5644111817a 0x3a1439e82b50eb6) (w 0x4444004207840e 0x9c6106886e8223 0x9c413dc6111219 0x214a138c41f026e)))) (q (q (q (w 0x44420f82710c3e 0x407a138c0bd02d2 0xe5c40b42c985d6 0xb243798e810f7e) (w 0xd8c2138ac88763 0x194446a83b1056a 0xb2410385a30cb2 0x1d7461342078c22)) (q (w 0xf44103824f0556 0x1682103c611171a 0x9ec09882071b5e 0x35b44378611034a) (w 0x8342ba82290d42 0x9c405e8169083e 0xd6c41641a58222 0x836094882c840f))) (q (q (w 0x5a40d28425040e 0x21b40888271017a 0x2f62c680d71c4a 0x218206bcf8910e1) (w 0x21c2088c6cd0daa 0x2f406b816994ee 0x21b4777886a81af 0x81e05e8870834b)) (q (w 0x21ac40c8acb1059 0x3bcc416427190da 0x35c15ac86d1032 0x81c6c6884081af) (w 0x176c0df40d781ae 0x6fe06b85d3034a 0x174c3668f9504e1 0x21040df80d70baa)))))) (q (q (q (q (q (w 0x174c36684d9125a 0x1bc206bc0d70baa 0x2f40b481a50bb6 0x8da0d2c2b502d3) (w 0x5c40968ec503ea 0x14cc0dd81cd0722 0x31ba0dfc5331c62 0x10b4065815502b6)) (q (w 0x38c416783910152 0x6fc0308e110a66 0x6fe4348801094a 0x3e407f85e10855) (w 0x408c61986cb139e 0x9c643782b90c22 0x7340d28841037e 0x2004435881910da))) (q (q (w 0x6960b4886901ae 0x7340d286cd04e1 0x21a443588191002 0x5a405e887110da) (w 0x21c206bc82d01ae 0x163406b80bd1a2e 0x35c2c687da81af 0x5fc6668c2882d3)) (q (w 0x14cc08e90250946 0x5a6103816909b2 0x12320d2c6211669 0x1b3434d41bf9336) (w 0x7de0fb8f24840f 0x9c62a08d1b0ac1 0x188425b8abd07c5 0xad62d985b70676)))) (q (q (q (w 0x3e407f81f717e5 0x80c55c42c985d2 0x16c402e8222859f 0x199457e405d8b66) (w 0x14642b1435b8cbe 0xf4e06288668763 0xfe642a80bd10ad 0x3bfa20fc5ff0d81)) (q (w 0x176c79c44258dae 0x2d62213c1cd1866 0x2f441d442b9f56 0x21c2216c82f207e) (w 0x3e6436b80bd0b0e 0x21e4213887a894f 0x10b43ed8fab1036 0x152436b84a70856))) (q (q (w 0x129c21587db01ae 0x2be206bc6d71f56 0xb9450483370cbe 0x7a455483ab1baa) (w 0x331451982f50dae 0x21f21d5c6d70ae6 0x33143f48b4b1c6e 0x206c43c882f039a)) (q (w 0x109e41483ab1006 0x10641fa853d0d45 0x303c29e8d888833 0x219c23b84c91d5a) (w 0x109c43286d7084a 0x1b1a06bc36d01ae 0x252c41844279e7a 0x10ae06280f70206))))) (q (q (q (q (w 0x5ba1d5c36d0755 0x3cdc3f5812d00da 0x180c554852d13de 0x20c440e87b7110a) (w 0x10ac1d58f390bb6 0x35c1b680c5100a 0xa4441640d78dae 0x3c4c36b881910d6)) (q (w 0x384a1b6c36d0a5a 0xdb407b819f0832 0x109436b852d1e72 0x57c79b436d81ae) (w 0x3ce430180d71552 0x18e42dd40d78dae 0x35c1b643ab8ae2 0x298465240d78a5a))) (q (q (w 0x1b5c65a8fab198a 0x16ea06bc52d01ae 0x37dc587436d8cda 0x1b5c26885630a72) (w 0x14e41d844198a5a 0x109629f8fce8763 0x1b2a215c65f1731 0x4c0b6442d8c2e)) (q (w 0x1b9c360401382e2 0x1f9c0a188b0894f 0x14660bf8179199a 0x4012292c38b1205) (w 0x14041f6458386d2 0xfc02085a48b0f 0x2e922c6c7c302e2 0x24d2154c2a90556)))) (q (q (q (w 0x56407a42ab8252 0xe8a2eac47f05fa 0xfc50245e7984a 0xcb4009817105de) (w 0x4e5e685e70652 0x179e33286710979 0x187e42280c51085 0x2e5a31cc07310ad)) (q (w 0x52c58e464b8892 0x1ae62df85928d37 0x8743ba829d1cf1 0x1a0447b46d784ae) (w 0x1c6e17d8a628e0f 0x269a3a1c365073d 0x23440e47458056 0x164c68f858e8ebb))) (q (q (w 0x99411a476f8b92 0x126a3cdc1c91866 0x100c74d479d8a4e 0x1ee669883ca8f5f) (w 0x2e9a3e2c6010b29 0x1f4e17480fd020a 0x12323ecc0fd1e95 0x1fce07e87e188de)) (q (w 0xafa3fdc76706dd 0x31d42d04813982a 0x140461c48158b46 0x207e2838a34902f) (w 0x158a411c5270945 0x145c2b1440b8816 0x20ae0db8dd09053 0x40aa155c5270555))))))) (q (q (q (q (q (q (w 0x3e428686f508e2 0x20be3d880ff0206 0x5ba418ccf31d39 0x132481d4833807e) (w 0x20de6b0819e906b 0x19fc0af838b067d 0x20ee0af87a49073 0x22b6268814d12c9)) (q (w 0x1bd2245c3670915 0x18a207dc0fb0202 0x22c62db85b10532 0x1e4446ac7871029) (w 0xeb44a783b291b3 0x23ce2ee87b691d3 0x208a3cec4d50f39 0x14e469a482389ae))) (q (q (w 0x243e17a8b169207 0x1be637c847b06b1 0x1bb2492c6171209 0x162c24f493581f2) (w 0x2d322c5c31b1a62 0x6f425d49379506 0x3e40e68e748977 0x13643dc8dc89273)) (q (w 0x25661ed81a48f73 0x32e06984310195 0x1724218c5f90b1d 0x25962a18d7a92c7) (w 0x2b623a1c2b90e85 0x148c761496b8caa 0x145e2b185670a2e 0x130c27784331f41)))) (q (q (q (w 0x13be33d847718c2 0x19ec2d884390979 0x10d421c84be8acf 0x16602c8c5c92f3) (w 0x266e33d83db1555 0xe924d3c5231fc9 0x1f024d5c26f04ca 0xd840fb49cd8ae2)) (q (w 0x297653186e0946f 0x1a3636c85c90d19 0x157a530c5391af5 0x1ae22afc4570db2) (w 0x47441146b98ae2 0x299e26c81789047 0x29de13182610621 0x5fc24e802b1691))) (q (q (w 0x2a0e2938823199a 0x130a544c2a51dbd 0x2ecc7584a9f828e 0xd7c1b38ff29557) (w 0xae464c8bf90c2e 0x5440a3800e9597 0x1e141f3875a95b3 0xf3c4af833e95e7)) (q (w 0x257e2d185a103ea 0x23664eb8c8311b1 0x366246ac8d51405 0x134c6b74af983fa) (w 0x1b5c55f8e78963f 0x55c6304b2d896e 0x14a47f283f4966b 0x3282294c3b115a2))))) (q (q (q (q (w 0x1b3c41a445788ae 0x15a429c8456906b 0x143435444578ac6 0x57c5064b419d6a) (w 0x10dc7804a0d8cfe 0x2b444d38c8a9693 0x1b7c22bc4c908ae 0x2b241308c3296b3)) (q (w 0x104c3a24b5f8bc2 0x1d160f285910b26 0x15925b1c3e11a05 0xd625cac52b0812) (w 0xaec75b44f789ee 0x2b9e36d8ae6972f 0x1d825ccc679179d 0x2bcc40a476184ae))) (q (q (w 0x13e61ac84f895e7 0x3d25d3c187032d 0x13cc33942ff85fe 0x3a607280e90982) (w 0x13c427780ef0ce5 0x11dc074849d093e 0x2562074c5710cf6 0x19fc26340ef8cf6)) (q (w 0x5346bd449f82be 0x13be1bd8c0c8983 0x130633b84d30981 0x19dc26584770979) (w 0x13c636a8dd4897b 0x13ce3388331098d 0x3ba46cc57711b1 0x169c36440ef8b7a)))) (q (q (q (w 0x256603a80cc8b4f 0xd0c354872d1209 0x1cb634888bb131a 0x34725d7c3731175) (w 0x6ec4c14bb387c2 0x1cb60dd872c9797 0x19fc17e81590675 0x2ce60908b38979f)) (q (w 0x5da090c1211e69 0x49c4704bd9823a 0x34f44ce8d2a97cf 0x2fae1df8be0933b) (w 0xfd25f9c15d1765 0x99c2c245238a46 0x1cb639685508b0b 0x20f438e83670705))) (q (q (w 0x1a443648905051a 0x3eba3b8c78d0ee2 0x98c1d14bf58a3e 0x6ec1bd80131796) (w 0x303605180ce8027 0x1f32522ca4516e9 0x26746204c0f878a 0x267623b84cb1a1e)) (q (w 0x18a260ac37b1a65 0x10541e44c1d853a 0x46c4004c258062 0x3fc49a4c27905a) (w 0x30a63358336926b 0x130a617c14d02f9 0x160a61ccd29195a 0x24824fac9f50caa)))))) (q (q (q (q (q (w 0x299653280ff002a 0xe1e5ba83871f15 0xeea61dc15f1b15 0x1efc2f74c43802e) (w 0xfa428745ef8de6 0xa7419f450f8a2a 0x19f410e8ac30a2b 0x3ae075894a8f7f)) (q (w 0x2c72561c15907c5 0x19cc1aa894b01ca 0xbd42b8867d01d6 0x7a4089831881d7) (w 0x3ac17a821d04ba 0xbd4072833a98bf 0xc62637c67d18be 0x2b0c3df4c7583d2))) (q (q (w 0x10d46378c7504ba 0x3ac62f87c10b66 0xbd42b8867d001a 0x7b45288b16801b) (w 0x2b0e039887681d7 0x19f41108abd0f81 0x3400782f50ae2 0x3ae17a857101d6)) (q (w 0x11e47d0843107e9 0x16c19f83550ce6 0x97417a85af07c6 0x3ac2b88bf119b2) (w 0x153a1aac6210cfa 0x27c400744318442 0x10c6110843108f3 0x15c400683550b6e)))) (q (q (q (w 0x11e21aac67d01d6 0x16ca23cc00f03da 0x3ac00685710862 0x1efc55f44318cfa) (w 0x11e411087c100b6 0x3ac00682f50ae2 0x3ae21883550862 0xc8e33e83e10645)) (q (w 0x3c01a8a7b0631 0xd542a7859286ab 0x3ac191800d05ea 0x16f4437400d8ae2) (w 0x11f44ef40eb801a 0xfd41e187c486ab 0x2f3c007443183da 0x153e680800e88f3))) (q (q (w 0x16560f683c30b29 0x19f45e78b571ec5 0x1efe00685ab05ea 0x1f0600685bf10e1) (w 0x1f160c4853b0359 0x1f044efc07310cd 0x3ee23dfc7bf10ca 0x7a4609833f00b6)) (q (w 0xbd463882f503da 0x1efc33e800d0b56 0xeac10e85148f7f 0x1efc17a867d04ba) (w 0xbd437c8c750757 0x5542b8867d022e 0x1a7c1f986288a2b 0x18160f486048df3))))) (q (q (q (q (w 0x219a3e0ca4f1551 0x183c65d4abd817a 0x15c433e82210b76 0x2c5e17a89c70f7e) (w 0x243a0a7c14f1625 0x145458b800f0256 0xbd43e089c68a2b 0x2c5e3e08b1c921f)) (q (w 0x2c5c0728b57001d 0x39617a894b121e 0x1752487c1611625 0x3a2eac47f09f2) (w 0x53e17a8ea3029e 0x2c5e2dd8c1d067d 0x3c03081f5166e 0x7140f6823b046a))) (q (q (w 0x16f417a85710cfa 0xbd418c87bf001a 0x1cc43382b902be 0x15c433e88670baa) (w 0x3ae03980eb05ea 0xbd42b8867d0ba9 0x16ec683833e8bab 0x7b459bc00f0442)) (q (w 0xbd42b8867d0632 0x20742ea88270f7e 0x57c00680730b82 0x170403980eb103a) (w 0x3ae28a8865001a 0x21cc0898125166d 0x53a18cc2f50cfa 0x15c418c414f821e)))) (q (q (q (w 0x219a075c0eb0f7e 0x2194039831982be 0x214a075c51501d6 0x252a072c0eb01ca) (w 0x39443840eb829e 0xc62072c00d0b7e 0xf4c432414f9f32 0x39428a814e8633)) (q (w 0xfd47118604829f 0x1a742ac853d0756 0x2ac433984c709ca 0x3ac18c835508fe) (w 0x16fc3df8515029e 0x15c417a80e5001a 0x88458b43ab8cfa 0xc641aa8431001e))) (q (q (w 0x16f43df8515029e 0x15c417a80e5001a 0x3dc21aac3ab0cfa 0x156c35f455983d2) (w 0x180c60945d58d76 0xbd42d4833f0baa 0x12fc33e84c70cd2 0x53c18c83550a7a)) (q (w 0x343df851501ca 0x16ec110854e8b53 0xbd43df85a90a9f 0x16a61d5867d0ae2) (w 0x16a427289790a9d 0x53c075831906aa 0x342df87bf0a2a 0x19f42b882f501ca))))))))) (q (q (q (q (q (q (q (q (w 0x314445400d8756 0x96c34f40e590fe 0x140c34940eb957e 0xbec4a7414f88da) (w 0xd561a186fc8633 0x17dc7b28a551b7d 0x14560a48b3a8757 0xc6c0f68a3b0629)) (q (w 0x16a60b283a08a9f 0xd9c1cf82650d55 0x22ec14689048bab 0x6c60c381b08c0b) (w 0x25fa349c6d1191d 0x14fc50646fd8cee 0x13062a184c08f7f 0x692292c15f0a49))) (q (q (w 0x11f448141a58b7a 0x209e23f8a9e903b 0x159a445c4d717b1 0x52c16b456787b6) (w 0x1ee609187b89207 0xb324bfc0f91ce9 0xd459242cd8daa 0xad633e82b4806b)) (q (w 0x257a154c2a90565 0x36540cf42b38cfe 0x16cc147805c92bf 0x14ec2b2428f8c9a) (w 0xd9c72d45658a36 0xdc61b8865c8c9b 0x15c46b181e31c51 0x28ee006882c941b)))) (q (q (q (w 0x29565c587d50b4d 0xda44c7826b1369 0x1ea43488b40953f 0x1b6c34347598eb2) (w 0x2ac6296819e8f53 0x218431cc63910a9 0x2c960a8800e962f 0xd161a283430651)) (q (w 0x2c0a59bc11f0635 0x2cee36a85f7167e 0x33340bf8029001d 0x24bc613831b167f) (w 0x2d0641684db02c6 0x357a5c5c6d319fd 0x286c1474bd9822a 0x15c433d81ed03c6))) (q (q (w 0xa3e2de8f6519be 0x214a50dc5c91a85 0x122c1d14c5f86f6 0x234c07d8bad1d12) (w 0x102c567448b8586 0x2b2c18f440b8a7e 0x6a623181a891a7 0x2b2e06280bd10f5)) (q (w 0x972210c4211209 0x5846c24c6f9f4e 0x19bc17d8c6e98e3 0x231416583a898df) (w 0x1d9e3b383ec8597 0x248a414c53b1051 0x2b3a462c1b7057a 0x22c2205c40b1d86))))) (q (q (q (q (w 0x62427d4acf87c6 0x31d62cf890c89f7 0x12061258481147d 0x266215ac2170569) (w 0xa7c14e83e300b6 0x3eea14fcabf086a 0x22c462e83ef0012 0x15c414f84358ae2)) (q (w 0x3eda14fc5bf19de 0x1b6c56649999efa 0x2be609b8af8947f 0x38fa643c1cb0725) (w 0x1ee657287b90ce2 0x48c59c80291ba5 0x25ee17a897a8247 0x2e2259cc6e5191d))) (q (q (w 0x38545d84c8b94ca 0x4cc6458263191f 0xdec5e68bcb0026 0x22ec0dd892317a6) (w 0x1c7c72e401386f6 0x11b423783ed1b42 0xab462d446d8cb6 0x17ac768898e9797)) (q (w 0x27de4fb832898b7 0x2fa2645c3c10945 0x22cc0bb4be985b6 0xfb42f88ee282ef) (w 0x26ac4c747c98f92 0x27641aa86ac9927 0x24c53e43558d22 0x32864e3800e94fb)))) (q (q (q (w 0x14242a683fd0d51 0x2ee36a80ba87fb 0x368447e81fd0f35 0x18ec1328812994b) (w 0x1b441d646358c6a 0x32b66fa8df09027 0x1b1a512c3ff1449 0x2efe1bd81fd177e)) (q (w 0xc6a65dc0bd10e5 0x31fa662c8f103d2 0x1eb43894cd7825e 0x15c42de8cd899bf) (w 0x340e039887899ff 0x1b4c4b74d07817a 0x341c48b889e92df 0x2a5e28f8a969a0f))) (q (q (w 0x106a68dcd51019d 0x3a20dc4610bfa 0x5445d945fd9766 0x347e51f886e9a3b) (w 0x32e43688a9916d1 0x2da604688189533 0x39a690c59f13d9 0xc241194d2b876a)) (q (w 0x89e14a82268467 0x9b44908167046d 0x398c1bf812f0266 0x13ea696c1fd1382) (w 0xff46d044fb8a76 0x14ee3488a9f1176 0x2dda63dc38118f5 0x31443e4d3394ca)))))) (q (q (q (q (q (w 0xd846054d3d817a 0xd1414390069817 0x31e26a8c32b0652 0x3bb42514d5d8802) (w 0x31e2353c4fd0d4e 0x28d424880210afa 0x8047464d5f9242 0x7846ce8dba8403)) (q (w 0x34f44544d618636 0x72c5128c789ad3 0x1aa450584911d22 0x141c32d86530d62) (w 0x10ec0d54c799a22 0x6e42a841af835e 0x35de1768ebe8877 0x21ea505c1031415))) (q (q (w 0x21ba6bdc88700e6 0x1c6c1d44d819c6e 0x277c38dc38b0a4a 0x36ac16c83a89b07) (w 0x21ba6c4c38b0296 0x36244374d839b06 0x36764ad882c9b13 0x73406d4d9f90ca)) (q (w 0x7d411c823704c2 0x52c0ba833500c2 0x20644c685090a02 0x367c3488f0b131e) (w 0x362465a887310da 0x3604434886f1b06 0x35dc4d78b6e9b5f 0x21ac2b680e7139e)))) (q (q (q (w 0x198433f8a1d10ce 0xb6456b86470c86 0xea41b083690546 0x1a4440c83031b5e) (w 0x21b46cf89e5023a 0x21bc6c48cb510e6 0x190e1c58d8310ca 0x190c17d8a630dd1)) (q (w 0xb7c1d4464390de 0x190c330c38b0c8f 0x307c3f3464390de 0xe2c2a886d50372) (w 0xb324d7c8691002 0x26be1c589af09fa 0x189610d80a70c49 0x29610d80a50541))) (q (q (w 0xda44c7826b0621 0x1f9c6ee881893cb 0x1ba456bc2e305be 0x360443486431002) (w 0x19844374cb590de 0x303c4f9886a8cc3 0x219c02389c9001e 0xec03382c302e2)) (q (w 0x20645b283ed0726 0x61c5bd819e93e7 0x56c05180a50356 0xb8c3078971001e) (w 0x6e43f389051392 0x3fc07c866113e6 0x21943488cb501ee 0x13f428485070a02))))) (q (q (q (q (w 0x21bc4d788730716 0x190c4008d8110d2 0xda4302874e814b 0x1bd434886ad06c2) (w 0x2c0453146618076 0x2cc0af81b293e7 0x128c1fa84e30a8a 0xc404c818704ba)) (q (w 0x67c0cd8a97012e 0x2724330800f012f 0xe2c08180f910ca 0x2664d788731002) (w 0x25412e862507e9 0x25c3f3800f0126 0x61463c88651bba 0x67c0cd81870312))) (q (q (w 0x21cc1c589f30132 0x21a468f886f135e 0x29432188011b02 0x314c27140979032) (w 0x128c04980950f4a 0x21946ee83b50fce 0x3c0ad8c790046 0x66c0458189030a)) (q (w 0x3fc03581cb033e 0x26bc43980970022 0x36044348d1f10de 0x8e40c86431002) (w 0x56c0d581911a35 0x49c3f3800f0146 0x219456b8ddd1392 0x21cc1c580f718f2)))) (q (q (q (w 0x3604434886f135e 0x206405286431002 0x2140ad81ae8117 0x300c0688c35032a) (w 0xfd4042c45b0156 0x21943f38a970a62 0x21bc63c8ad71bba 0x1f9a04bc8191002)) (q (w 0x21204cc8010876 0x14c41fa809905c6 0x25c0818865152e 0x21bc4d788730716) (w 0x190c4008d8110d2 0x191c0458023014a 0x3762011c86f0716 0x2f4443380858692))) (q (q (w 0x20b4434895b10ca 0x20044d788730046 0x8e6c0886f0c86 0x22ea045c1e7166d) (w 0x176c4ec409796f2 0x2967348b668133 0x3be2059cacb110d 0x1d1c4f041898a12)) (q (w 0xd2636d8628832b 0x1ae42c883bf0c15 0x10ee0f785bf0ae2 0x189645f8fd30b21) (w 0x190e1f080591765 0x1caa1d5c3ab1b49 0x16c0d94647806e 0xd2432786288cc3))))))) (q (q (q (q (q (q (w 0x95c1e483ef0812 0x163c7b48a1d006e 0xeae10383aa8813 0x2c2327c35d1cc9) (w 0xad2058cf9b1f6e 0x15c42df8bf118de 0x1b6e3078904856b 0x21cc2b885bf19ba)) (q (w 0xf1420b8ce28e57 0x16fc2b888ef1366 0xc3407c8e80882f 0x7060e082d48f4b) (w 0x702305c60b1439 0x85c7368da9165a 0x2cb245fc5bf0ae2 0x12cc6d549af9966))) (q (q (w 0x29c4259c6b31a12 0xc8c6788a7b0b22 0x2c2a48ae509be 0x1cac45f800d19da) (w 0x12ca4d9c5710b7e 0x13cc4d98ce30c06 0x16dc45883ef0872 0x2b9467884df135e)) (q (w 0x15c466e85490cea 0x210445f872b0b7e 0x18a40f589608967 0x52c6d586d714e2) (w 0x337400684b3117e 0x210439585bf0ae2 0x2a44477800e83d7 0x95c50e86b30d6e)))) (q (q (q (w 0xc8c23b85670c52 0x3445f84cb13d2 0x12ce33a85710b7e 0x1cac359c7db10cd) (w 0x7ac6c684b3001a 0x1cac2df857119ba 0x7ae39583ab1082 0x379a15ac2b51cd9)) (q (w 0x2456743ab89a6 0x269413c81ef07de 0x15c433a8ce30d72 0xcbc0d944b38b7e) (w 0x1b74434432f8662 0x133c434433199e2 0x1b3c26783b08d6f 0xf0e1e183f48daf))) (q (q (w 0x7ac395c6b715c9 0x258632a8c8891df 0x120c34f832f0ce5 0xf24305800b04b2) (w 0xfbc1f984370866 0x3426a8ecb0966 0x16fc2d982210b62 0x233a219c5710cea)) (q (w 0x166421986738dca 0x10ce1988ae50aea 0x1be4241832f1a11 0x182c7dd82590016) (w 0xfbc1f98439087a 0x19d42db88b1043a 0x135400685bf0ae2 0x2874209860a8017))))) (q (q (q (q (w 0x12cc0058abf04ae 0x19cc00685bf0ae2 0x2b942ba85990866 0x21040f588ef0662) (w 0x219406288828017 0x2c35984db1b1a 0x342df88ef15ca 0x3812005c84103d6)) (q (w 0x17dc45e8da51daa 0x2a2a10ec5bf0ae2 0x400c17d83590442 0x164212ccbf104ba) (w 0x33a412c85fb12be 0x126424a8493078a 0x342df85710cea 0x338c2ed8c8884b3))) (q (q (w 0x135442c869104b2 0x21cc198800d105a 0x1a446444259843a 0x692197c82d10b2) (w 0x146c0d883f5086e 0xcbc609819f0aae 0x17ec6ca803304ba 0x1ae43b789630bb6)) (q (w 0xcc4006867519c6 0x21cc2b885bf17e2 0x191c74141a5843a 0x13dc0cb41b18b22) (w 0x17ec2fc825d1d76 0x133c36c8c250362 0x16fc5f8800d0cea 0x9640d288690ae2)))) (q (q (q (w 0x7ac420800b15ca 0x2c15a88be8017 0x12dc0e0400b9082 0xcdc19a866f0f96) (w 0x171c6f382170cea 0x10e410b8ecc801b 0x3414e8abf183a 0x6c635986e4834b)) (q (w 0xc4c24b82731811 0x137c37281b11226 0x3c013819a8363 0x56c0aa81a30fde) (w 0x156c006866f1b16 0x6c42e383571bce 0xd5c10b86750aaa 0x199c60e83ef1bce))) (q (q (w 0xa7455f87cb0cde 0x6942e3800b001a 0x92c0278fb8834b 0x362c10b81a51d26) (w 0xa7455f87cb0cde 0x362c0a585c7001a 0xa7455f87cb0cde 0x65a0d2c00d0b8e)) (q (w 0x1fbc7b18027004a 0x171c00681550346 0x255c73c88d10cea 0x362e38217034a) (w 0x25c40d1ca7f001d 0x360068840834b 0x1a9a0d8c92f1fc5 0x73455a87b701ee)))))) (q (q (q (q (q (w 0x7ae22f85688383 0x206210ecd0d1031 0xa766868259801a 0x1d4215acb411001) (w 0xa7415a432f86ce 0x214c36e8cc6853b 0xcc607b8b3c856b 0x2004420829d0569)) (q (w 0xc3214ec00b10d6 0x87443542b592c2 0x177472b8818843b 0xa74005800d10d6) (w 0x3410e8852853b 0x2a8c432421d8016 0xa7433a821d0dba 0x270c0ad8b12843b))) (q (q (w 0xa7641682f51296 0x40e210ec841043a 0x40c43243598d9e 0xd6641683590827) (w 0xd6444284cf0849 0x206464f87db0d9e 0x327c006800b1002 0x15cc10e88731082)) (q (w 0x21cc367800d0016 0x20d44334359843a 0x874439835902d2 0x183210ec00d0016) (w 0x13f449b4359839a 0x874437435986b2 0x10ce1a385fc843b 0xd1c21982fd15bd)))) (q (q (q (w 0x21cc686886a886f 0x10f641686b30873 0x3fd2241c5331881 0x30c428880670dea) (w 0xbb40dd898110ca 0x125621c88528927 0xcd433880c90985 0x209c0648bce892f)) (q (w 0x8844b444998cea 0x20b2219c433001e 0x2b8c21944b3938a 0x210426981530932) (w 0x2e641c584968933 0x10da24bc15f0cea 0x2002219c43308fe 0x352450a44378932))) (q (q (w 0x13cc2a288b10d06 0xe2c33783350192 0x10dc43786751732 0x125e42084971082) (w 0x11dc6878d291be5 0x19d4345843310ca 0x1266046882c8867 0x259421984a5092a)) (q (w 0x124c52f44338cea 0x23441681cd0206 0x1214435808d90a6 0x129443788410866) (w 0x125c12c800b086e 0x1294046886e8867 0x125c12c800b086e 0x2c43584330996))))) (q (q (q (q (w 0x57c21984cb10ca 0x2c435408d9082 0x3c076870284b3 0x67c0cd89710126) (w 0x3b427e8a4a81db 0x3fc07c8a070076 0x23cc081886501ee 0x1f9c34883011406)) (q (w 0x2d445a5836906c2 0x214c433805710e6 0x58c21e8259039a 0xc0c046886f1082) (w 0x315c09040ed8016 0x177477d814502fe 0x47433a8ebd10e6 0x486400886511ea))) (q (q (w 0x4840628c0710e5 0x2192090c1cd10ce 0x214c21c80c502d2 0x48643588670242) (w 0x48212cc38b1f1d 0x2104006800b01da 0x3440c808d10de 0x21a2006c841053a)) (q (w 0x21a2006c00d043a 0x215a046c00d154a 0x3b676e81031bb2 0x21ca090c53507e9) (w 0x2d94547421d8d66 0x7344828725136e 0x20b434881bb1f36 0xc0666d800c853b)))) (q (q (q (w 0x222219c9491a1d 0x3a21bc62107b6 0x337419186411d26 0xc04046800d0b86) (w 0xc0221cc841179e 0xeaa21ec00d149a 0x219c420800d0b86 0x124e76e84988757)) (q (w 0x85c61d866f0871 0x124c40c42179082 0xeac43382171002 0x85e21e808d0016) (w 0x170c433899110c9 0x21ca10bc217001a 0x3418083ab8d9a 0x18fc10bc2170603))) (q (q (w 0x141c49b88188873 0x37840a5886505aa 0x85c25288411002 0x2c4358365001a) (w 0xb560468301087a 0xb5421c829d1031 0x2c2cc830310d6 0x10f4006808d0c5a)) (q (w 0x256c26f400b8602 0x2104345808d0a92 0x3d5400685c30cea 0x20b44208217094a) (w 0x1b747ff400b8016 0x2361b288c8801b 0x85e33a85c30f51 0x18a462e83ef1bc9)))))))) (q (q (q (q (q (q (q (w 0x91214ec571157e 0x126a16ac213058a 0xc6a180c4770996 0x10f641684398252) (w 0x124e1fa89491915 0x26e298809b033d 0x2f6224ac3751f85 0x49c0074497928e)) (q (w 0x2002241c483204a 0x21942e386751526 0x12dc12488dc896f 0x11c3e9424990ce) (w 0x13ce1b18fec896f 0xba419484b7064d 0x4b40fa8c58896f 0x1d8227bcd6b13b6))) (q (q (w 0x144655f8d9b0b5e 0x9261248b1f1001 0x21a436e86750d11 0x1aba28dc68111f6) (w 0x234a2aaca2919ca 0x155e15c8c990c32 0x156e28d8c5f0015 0x325a2b9c2e91e85)) (q (w 0x15ca2d7c4db0cea 0x21cc00585fb86ca 0x20042ad88690b5e 0x17f457488248bfb) (w 0x924400886909b6 0x182e5928c608bfb 0x5240078b551589 0x20b46b9812d0286)))) (q (q (q (w 0x21a426d800b0bfa 0x2d022fec8010ab6 0x183640088690606 0x20b47ee87431041) (w 0x17f426d8ae50c1a 0x156c43485af10e6 0x146c42982491002 0x156e1b48a368a37)) (q (w 0x51c63045af8616 0x177431e45fd8c16 0x219466489868c17 0x17745c8860b14da) (w 0x347c0bc8ae30546 0x134c5d783a9029a 0x5345e4460b8a36 0x182c435460d87b6))) (q (q (w 0x21ca305c4d315ca 0x182c43946298d26 0x32e4439460b8d26 0x18fe42986750e0e) (w 0x21cc65c80c512a9 0x214c33a86810c7e 0xc7433a829e8c7f 0x182c2a482490016)) (q (w 0x146c68f862d0d42 0xa7c5fe886a853f 0x146c26c88f51a3e 0x146a14fc63f10a6) (w 0x2b944358d1f17fa 0x20640e08b508c17 0x1ee4091817e8c83 0x347c320882d124e))))) (q (q (q (q (w 0x2b9c1248a1110d6 0xa7c305886515ca 0x162a091c8530c7e 0xa7e09483150ce2) (w 0x162e1ed85450979 0xa72305c6d116e1 0x2c18e86750c4e 0x95c21d463f8b7e)) (q (w 0x3f4082855a8877 0x48e09188008c83 0x2a323c37b0bf5 0x20b2339c123122e) (w 0x141c43246938236 0x1ace2a48b388d4f 0x48a35ccc150fd1 0x146c677860f1de2))) (q (q (w 0x1a2a091c86b0016 0xf4c439451b8cea 0x1c1e33988728df3 0x2c08d85b91059) (w 0x20640918ccf01ee 0x3e64383411b8492 0x219a3a1c11b10ce 0x1c1c08d874302d2)) (q (w 0x46e09185750492 0x13644398f9912a6 0x46e40086730236 0x222091cc4f10a5) (w 0x1d74441408987c2 0x19d414f868a8493 0x19ce2e1868a853f 0x2da214fc29f1059)))) (q (q (q (w 0x35bc08d8869094a 0x20b45b488688d17 0x46c6b785bf094a 0x21cc24a848a8e0f) (w 0x214c43281bb018a 0x1c1c124881910d2 0x20b46b7811b0016 0x313a245c5bf053e)) (q (w 0x214c4328495818a 0x21aa383c00b053e 0x155e43788650aae 0x349c334899b161d) (w 0x155c43986d70d9e 0x1c1c42985bf10ce 0x35bc40c848b053e 0x1a7c12d805c853f))) (q (q (w 0xbe41f88d0901d6 0x10d42b8800f1f76 0x3ae33a800b063a 0x29640cc809108cd) (w 0xa7e14f851a87e3 0x20644378a1310d1 0x122e005811b10a6 0x1661ed805912f1)) (q (w 0x1a2436e8ae50d15 0x33e43f3451b8cea 0x22ec55d83731432 0x92409b881910d2) (w 0x1a2436e851b10e6 0x19d414f8a9915ca 0x20b46b7811b0016 0x215a124c6750ce6)))))) (q (q (q (q (q (w 0x281214fc855018a 0x3e6c5e688db1862 0x3d3a28dc37b1756 0x270c007891303c2) (w 0x9222abcbb51232 0x58c26f46738d6e 0x2c70d811a8d17 0x2514432867310ce)) (q (w 0x265402e46738492 0x864007405d8b66 0x244c134812b022e 0xc6a08bc2d5161a) (w 0xf8407581ed14a2 0x19d426f84350962 0x46c0b1800b063a 0x85c33985490492))) (q (q (w 0x33c436885bf0ae2 0x2bf448f40eb905a 0x1202095c8f10752 0x96c162866f160e) (w 0x24bc4898315001e 0x171c08b81e10252 0x17208bc675042e 0x9cc33782f7188a)) (q (w 0x19d421c83a9062a 0x22202ec00b063a 0x2262e3800f0432 0x864125806102e5) (w 0x387c627800a842f 0x81c0b442d58cea 0x219426588670246 0x21bc16a86730016)))) (q (q (q (w 0x48e1248d1f10a6 0x19cc4168b690235 0x81e6c7886e82d3 0x21cc2838dfd0235) (w 0x214c3398123040e 0x286450a41239a3e 0x924341881910a6 0x172103c11b0ce6)) (q (w 0x58c26f88530252 0x1524124882d0236 0x22ec1b982070ce6 0x46c09b84a5122e) (w 0x45c26f405d8016 0x1524124811b02c6 0x3ad208bc82d0ce6 0x45c37241298c2e))) (q (q (w 0x129402e85c70d0e 0x1a8431685490cea 0x4aa02ec6730246 0x3a7c333866f0a8e) (w 0x24bc08b88b9001e 0x1a1c33985490dca 0x1a842e38675105a 0x3c5a08bc1230c5a)) (q (w 0x4ae46d8c311fde 0xb5626f83e1170d 0x1d3c1b583791511 0xb5462e43158eca) (w 0x15240b1831d0076 0xa6416a8aa686d7 0x3ec18a834104ba 0xdc0f4849106d6))))) (q (q (q (q (w 0x17946718591076a 0x20b40b186750bb6 0x2c08d874b0a92 0x206467785bf0ae2) (w 0x17408b81690aaa 0x276412486730246 0x92402e88cd0a0e 0x16fc0b4405d8ce6)) (q (w 0x3ac24541178b8e 0x18b4339854902d2 0x121443980c50246 0x155c3f340eb80ba) (w 0x28f4429837b127e 0x19cc416800b01d6 0x21cc06281170246 0x17437c411780ba))) (q (q (w 0x81c4fd4117822e 0x21cc6fe8853147a 0x2c08b88cd026e 0x17433982490236) (w 0x1b44678860a822f 0x45c27e882d147a 0x4dc4cf885282d3 0x81c07588cc840f)) (q (w 0x5a4124811b0016 0x358c0158a0c81d7 0xfbc6cd429997de 0x76c10b860905ab) (w 0x19bc58686bf1262 0x22e474f80890cce 0x214c0dd892f0362 0x152408d816309be)))) (q (q (q (w 0x5a409184fd0c5a 0x1d2c14c81170ce6 0x20b412480eb0b8e 0x46c0058169040e) (w 0x337202ec05d10e6 0x26a43108545189a 0x4b44dd895107ea 0x1b3442981bb067a)) (q (w 0x19d431685c31a3e 0xc0c02b88cd0e96 0x21a402e811b02c6 0x30c437a4089899e) (w 0x2064435899901d7 0x2c02e85c70b7e 0x248a08bc8cd0236 0x199c35f81f30546))) (q (q (w 0x6ec181851119ba 0x32408d800b00ba 0x9a460e8d188247 0x122c091857119de) (w 0x3244d483f50a6a 0x4cc4dd811709ee 0x231c19e812d025e 0xba433a88530376)) (q (w 0xc0c02b88cd0e96 0x2c08d816300ba 0x133c434808910de 0x95c12d8a948193) (w 0x16fc677829d0c7e 0x2c18e86750ae2 0x27ba08bc05d0606 0xfd429a88e711e2))))))) (q (q (q (q (w 0x3a4443541239376 0x32451e8819022e 0x2334081874b05d2 0x46c0b1830300ae) (w 0x21a4044800b00ba 0x151409140c9899e 0x224267848b0da2 0x1e347fa40c98192)) (q (w 0x275c2a9830d0886 0x28f442981bb0aee 0xba46a487e70192 0x15c46681030016) (w 0x17408d81630606 0x133c434808910de 0x17418186a1043a 0x3a044c11b02c6))) (q (q (w 0x11dc68780c997e6 0xc0c02b88670112 0x409408d816300ba 0x15e43285330112) (w 0x206208bc08915c9 0xba44358d6f1d22 0x15c08b81030112 0x15e005811b00ba)) (q (w 0xcaa044c0ff1d21 0x214a08bc2e90b5e 0x32344ce41239a3e 0x10ca0b4c4771336) (w 0x6c623b84cb0b16 0x214a0f9c05710e5 0x7cc02e811b1dba 0x30dc08a80c8840f)))) (q (q (w 0x45626581b108ee 0x3a600780e9092d 0x21542658ae50229 0x159c0744207840e) (w 0x85e1b2898281d3 0x46c00582070376 0xd22103c05d03e6 0x34bc20b80590876)) (w 0x19d42b885bf19de 0x174181800b063a 0x132c6b78ae700ae 0xb3))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,220453289377796),(5,16711999542),(6,9187519003930834509993),(9,53330676473881),(17,106115153993840),(22,14765211781),(26,972885833689538693),(28,7231862348606625349765),(43,16980582631),(44,75264155698215246401904737),(46,16711999540),(57,8120885333),(61,84122707042437),(66,563003285574426649),(67,92369178460297),(68,3726481021160122425349),(69,99517413400709),(70,4612068860133533720601),(75,12953452669),(76,15905824860),(77,117111747092628),(80,1216014784571498502),(82,37480279495288053075394592),(88,1819489987142688800),(89,1139537163924217958),(90,113260906021007),(93,1139543209829449914),(94,139102516093015),(95,5476443726140886613743508215889926),(98,16979255381),(100,8523368657784918917252),(101,932341889620869256),(102,936828446482432135),(107,139103321989303),(108,53332421550148),(109,33853944789827131569438764),(113,140754200231990),(114,1139547059529613432),(115,463926291520200745),(116,38552297681425854121552559889840128132),(117,122406875367138913148878854),(118,64684615462110250754547737),(119,1085494519158989007),(120,100067639189659),(125,1824004580007124998),(131,1842001386330562566),(132,168794012184966480344120688314136335106054),(133,4538191810746502094868),(136,1157564208629350464),(138,1121523316110844117),(139,309501634506904309066553769988),(141,16711999512),(144,139103053758670),(145,16711024704),(148,37783101327077308130345006),(149,123627312153226566145671193),(156,8191219159922933678222),(157,72544109497576526230200526),(158,16980287540),(162,100615582834820),(167,68725584338970),(171,14429642884),(180,75264155680204696384626901),(187,7969682573058819375249),(193,722987208486467894123423760388),(196,37783027504065619404734508),(198,8191219159922732351630),(199,1126004372998078611),(202,2361467000100808409132),(208,8301732974134400450693),(209,120960574341252),(210,120960574431366),(212,8892344049661161619596),(215,113812205420694),(216,1121523315238412421),(218,1139547611433148648),(223,414377898989232148),(224,534854476883351220476549963817),(245,9445746396616225038481),(249,16711999612),(251,17531453724441157293981700),(255,139104395894977),(256,30240126918663),(259,1121523315238240353),(262,14295408692),(267,562985691240636448),(270,1040449173747597436),(271,9076838540037728886919),(275,1035932929870848134),(279,532539),(280,999912929481638033),(281,18438074320190232779202568),(287,67077793480751),(298,220455974060076),(300,106115154362503),(308,74357793388417197140197542),(310,17531453764973553806098438),(312,8302025743848468627606),(317,62129319895062),(327,4888650045273899197649841059971253),(328,77380587498685011130130452),(329,125358352932996),(333,860283745827127432),(335,1139528367697559616),(340,277325772619590373231521382449),(341,123709488275637),(343,100615381196903),(345,534855083744675554286755438690),(346,4612172442925298786324),(353,391835709717291015),(356,982941922646356913473246666773),(357,7268886464234995941517),(358,1139543211641413822),(359,495452590638030895),(362,131957436031153),(363,1040437629076816017),(377,508960090381033489),(383,7748474768760792842387),(384,1121517267924459716),(386,596754806677513955429384855688),(387,56630687506439),(396,860288146155643045),(399,68727060865116),(400,9335137965575863828625),(401,8560329705974398378119),(407,15089999637986056552494),(408,118759537975317),(410,104465886920854),(414,382835107532316694),(418,33539064520726),(419,118209782145156),(423,508963386433019926),(424,563017031214342189),(425,936832844864536709),(426,4612100384781706362926),(427,140754200363191),(428,65289853135170858488602665),(429,16577446075),(438,9076870067984168173734),(440,302088200883787143912926838834),(450,10134151253),(451,869292044929081486),(457,224851335888900),(469,141303956250748),(472,9445872500154771898583),(481,1031444175261311109),(489,16980295765),(494,74357129229057803783684231),(499,7584145499),(502,224306412503116),(504,72543666685635768194596997),(508,9335016377178527531072),(509,84122706968597),(510,68727664812109),(516,338960952926851923830588802865144435900581),(517,9445746395516713492679),(521,116551789518869),(524,1139534415212847257),(525,76473450412173454421926028),(527,1153060609002799277),(528,8389271631),(530,1153060607929024727),(531,60480052248614),(533,1130522268155822230),(534,7583948862),(536,76473007717344430653874309),(539,8892375605649576943782),(542,14295531572),(549,563003284902903825),(553,1139540462594072628),(555,1153054010859249877),(565,47833118335001),(566,212951379493263056944465543192),(569,5838675987),(570,14351972260597132320786),(572,968374536339767428),(577,9335174016365934321798),(585,8043753310768690528389),(586,47834460594231),(588,8412152194057900466201),(591,999917328870719671),(595,76473708756679523212951744),(598,1819522976518250549),(601,12282019892),(602,213856219611140),(603,25995041347460474903658517),(605,436884902009708561),(606,1121518367436087494),(607,999917878962077846),(608,136903896260761),(610,79169199677481),(628,508967238280781841),(629,999917327528108167),(631,283760315320401964),(632,1139543212245393585),(633,279807999890746490664421638197),(634,1764713253186938012756388855562244),(636,9298267022916855414939),(637,137454054760658),(647,1567320846489067604),(649,101553901355201108239810625),(650,84122572824711),(651,9445746397715736731847),(652,118757524668432),(653,309510701893336331348498186265),(654,972894627769270406),(656,508967237945114662),(657,1013431426824708302),(658,118210453495986),(660,9445872508951267573975),(667,1819516376227160096),(669,4612122917074501034037),(679,125906229297286),(684,9335083949869669720237),(685,309503447969474753250602401796),(686,139104932765889),(687,75264524615086170844102863),(690,140752589643984),(695,213861857525859),(697,2398355985748178935849),(699,53332421550112),(700,4501496501875354517541),(704,3763527634443584086020),(705,562979093835259945),(706,486444289657118765),(707,15053106167432971141196),(708,454910295165779973),(710,3800484196624749502471),(714,8707894651364148945029),(723,1648384541343924302),(724,2398355985746165424149),(726,67625669918740),(730,9076770979995400183955),(732,454893802491289620),(746,563017027993190445),(755,999917878962077875),(758,83568588398613),(759,37480832969673354212917292),(761,1648379043114541134),(765,4611978786491718869033),(766,8523395679932774555780),(770,1024047),(774,1040450275608486041),(778,508963389318815791),(783,1139528367697477686),(786,8560320698772324827284),(788,1121514517668503676),(793,106115154362521),(794,279807697290302658488111005712),(796,963886881375723584),(800,309510701745762383706624155669),(801,40878466961410820707946165641032302727),(802,1013423728363749521),(803,562985691240636457),(805,508967237811183693),(806,562985690569318417),(807,382841706414252057),(816,999908531435061383),(837,1008925627905638425),(838,1121528813736173784),(841,10268876852),(845,1040435979809628313),(849,9335137992517187502287),(850,508966138433347621),(851,116556621946973),(855,68726725247036),(856,563000534513369133),(857,76171514195252466318254177),(858,84122572750871),(859,136903762042976),(860,64078381538763922316124201),(877,1958013),(884,12953510064),(885,8302025743849005637831),(886,216055242866692),(887,72543814246061062355009672),(888,140754468831445),(889,213858904293420),(890,222652312633348),(891,3318039),(892,14362312789),(893,68726255427661),(894,136904768675993),(896,3318025),(897,1040437629076996246),(898,3318029),(900,3186959),(902,3318031),(903,5838921747),(904,62129655570512),(905,3099287203109908037636),(906,563009333827764284),(908,3252503),(909,132505581134007),(910,3320765255823988736044),(911,3350807),(912,8818584112559428124822),(913,37480832969660160073408558),(914,563017030409134125),(916,3318043),(917,1121523316177952864),(918,563003285909700633),(919,3318049),(920,3350817),(922,3252517),(923,454899300049461268),(924,3350821),(925,3186983),(927,3252519),(928,62129319895094),(930,76171182117838041390588037),(931,216057927548972),(932,14646976032994075500562),(934,1153060608197492910),(935,222105241501740),(936,224854020571180),(939,15101305038),(940,2535581003922877761965156278419502),(941,216060075294796),(947,174278633439308),(948,140754468700353),(950,6107619350),(952,4612091385279905505334),(953,3350847),(954,1040435979809554582),(956,3219781),(957,3252549),(958,16980385985),(959,3318085),(961,3187015),(963,3252551),(964,3318087),(966,222657145061452),(967,14942268070955837972498),(968,217709342736460),(969,14647120165776485146642),(970,16980353120),(971,224307217989731),(972,16845824150),(973,463926289976598566),(974,1121520016569286852),(975,3318097),(977,222108194734179),(978,247606143699950350403966803974),(979,549501283858915383),(981,9076667379610442629270),(982,22542538678277),(983,4021822604766240997454),(984,3318109),(986,9187514495383337353363),(987,486444288650321940),(989,18135842856281024290144260),(990,18135842856281025699545094),(991,123709488275639),(992,1031430430359216309),(993,56631627014151),(994,123709756194958),(996,1010196855121254340687550840876),(998,990910129817288852),(1000,26391030702085),(1003,140754468700371),(1004,1787975784867209222),(1007,100612898086999),(1008,50583239294995),(1017,50583239565331),(1020,1080943082923106385),(1021,15089995133836673368108),(1033,139104932602046),(1034,12027772588649064611918),(1035,68726725288027),(1038,9076811514592278274183),(1039,563009333559468052),(1041,123709353918617),(1044,1153045214363582677),(1045,292756517445337105),(1047,1002760449472315026431040233493),(1048,309521886228226357071651987509),(1049,175654130839355399),(1050,1139547610023649493),(1051,1135039063399301268),(1052,968380035039117478),(1053,999917327058567313),(1054,499771),(1093,1013427024415604872),(1110,123709488152729),(1111,139105000063189),(1113,84122438606985),(1114,12148121733),(1115,1107989974220185750),(1117,1024062),(1120,563009333223923780),(1121,679998),(1122,508942495711961105),(1124,382838957366747161),(1125,68725986926624),(1126,136903760986196),(1130,272377942098587928078928166956),(1131,250093509938992619872183500836),(1132,279807698139006029709242441760),(1133,247720521641435143),(1135,5838888982),(1136,117107988676740),(1137,130299712094256),(1138,34088551882774),(1140,140750441889957),(1141,10268893316),(1142,19647000139804861551255560),(1144,12953575596),(1145,4612194980714175078420),(1146,136903761535060),(1147,119305065365528),(1148,119307280253024),(1149,119305065463832),(1150,33854018585810625662386222),(1151,119307280056404),(1152,119307280056406),(1153,1040437629076840593),(1154,1024110),(1155,8389255183),(1156,463926290647785513),(1157,1108009217821393049),(1158,7382687766),(1159,1040449723704950919),(1160,8389509182),(1162,8187813943),(1163,8389140535),(1165,16577372308),(1166,3172948079714691497988),(1167,106115355779241),(1168,30240126828564),(1169,35737819283488),(1170,8389533775),(1172,9150274193224595308596),(1173,1153060609002873052),(1174,140754200232119),(1175,1482899),(1177,16643711061),(1178,1769943792292634630),(1180,454892702174224403),(1181,1107989974219931795),(1182,131951059804252),(1183,508960088569397265),(1184,1153060607593160878),(1185,7584145470),(1188,14832804046),(1189,12282405012),(1190,15089679859869974413318),(1191,105015844151461),(1196,936832844864520327),(1198,9297843613625530097688),(1202,1108005919353659542),(1203,745534),(1205,563012082606768179),(1206,84122639843460),(1207,76473450434700799750308045),(1208,120960574431365),(1209,16980353230),(1210,46733808001044),(1211,104465886945415),(1213,968374537346662550),(1214,127007486173270),(1215,29139474259987),(1216,454896551270359060),(1217,35738154885152),(1218,32989040254996),(1220,117108257235078),(1221,10268876934),(1222,8389361724),(1223,8389492796),(1224,136904768676053),(1225,35737819299878),(1227,118757524570245),(1230,1121518367771648213),(1232,56629211357225),(1233,31133160660864922755940356),(1235,9445818456959042101453),(1237,59927746158624),(1238,945853788350218387),(1240,3099161103420054618116),(1242,32989040255012),(1243,68723436593188),(1244,67074571862063),(1245,16980336855),(1246,9335097462319832735908),(1247,1567320846489067599),(1248,34088551882790),(1249,12147925126),(1251,1040435979809603719),(1252,14295687315),(1253,2056254),(1254,8560329707622524969126),(1255,454892702644117542),(1256,7584145459),(1257,12282404997),(1258,17181450294),(1259,508960089911697440),(1260,8389492828),(1261,35737819324454),(1262,54431530385428),(1263,14362288213),(1265,486444289657053225),(1266,68723033874452),(1267,8855464076159572877366),(1268,1153058409375523029),(1269,508942495712092192),(1270,47833453879321),(1272,8560320698775009263749),(1273,1085488469428805780),(1274,4612194960922965811241),(1275,391851654649405462),(1276,62128916791313),(1278,60480052420678),(1279,1044962112981942327),(1280,70126147164337935236415580),(1281,217707194990636),(1283,218254266122244),(1284,140750441799847),(1285,414377898519330841),(1287,74357830281905344559308966),(1288,131956697178221),(1291,7305658334849832984711),(1292,436871705521209361),(1293,1121528813736173783),(1295,4612100396326712680473),(1296,30240126918697),(1297,8892402627796626964589),(1298,68727664648261),(1299,127005875298344),(1301,9076653868811292082326),(1302,95119098388615),(1303,127004800630824),(1304,81919790981188),(1305,12282405028),(1306,563009333223923732),(1308,32989308690452),(1309,127008962437172),(1311,16712081601),(1312,1427703210793713745),(1313,9445872497403442266260),(1314,990898032773046412),(1315,382836208453320729),(1316,120957957210257),(1317,563017031214735452),(1319,125906363785389),(1320,8560320698774942154901),(1321,414377896640176147),(1322,1837530227464061004),(1323,4169419059958408093734),(1324,13826097307),(1325,382843355278901268),(1326,77682782186268939932614833),(1327,382835108740366361),(1328,9076811514592278274198),(1329,132504104681649),(1330,247727118711201797),(1331,1121513415472496788),(1332,1062946280693858449),(1333,1475820599486753849348),(1334,79172421296209),(1335,292763115857453076),(1337,30240126844950),(1338,139103053717710),(1339,29140346839060),(1340,508967787298168864),(1342,1085481871016599694),(1343,14765695123),(1344,936845491127328910),(1345,1013428677709602964),(1346,563000534983155732),(1347,1031445275444158597),(1350,68725651284021),(1351,33854018585804027250196524),(1352,9224480046622218576019),(1355,14698586260),(1357,1153060604975915181),(1358,382836208453361669),(1359,68723168157741),(1360,8188207207),(1361,1153058410315129045),(1364,106115691372716),(1365,9445602229194433814629),(1366,9076811514592278274246),(1367,140750441578548),(1368,139103321620620),(1369,302086689357514680561196957728),(1371,79167588868105),(1372,60480052568102),(1373,125356876406952),(1374,139102583955577),(1375,131957435981998),(1376,4095641104608263618604),(1377,1008922872884494423),(1379,62129320009798),(1380,62129655570480),(1382,17181843649),(1384,9445818456959042117839),(1385,1153045214162190541),(1386,1153045214363582679),(1388,118207768879236),(1389,9076838540034976702526),(1390,1040432130377310230),(1392,990910129817288885),(1393,118757524684933),(1396,1121528813870391512),(1397,12148048025),(1398,17181450385),(1399,8781474434586324025489),(1400,16845807764),(1401,34156213151734133747728460),(1402,9445746397716005118097),(1403,8818557098110100308175),(1404,463918594066292761),(1405,140750441865361),(1407,12147826821),(1409,1153060609606951141),(1410,1080990368634101844),(1412,11946590260),(1413,118761551470745),(1414,15235195044),(1416,8892371100950437871782),(1418,3726535061606871801861),(1419,1117010369560707136),(1420,1107986125795221654),(1421,9335183005420965167254),(1422,1040435979809628310),(1424,7785350250756039655556),(1425,1080943079768596521),(1427,122105234316143551899140102),(1428,120957353230469),(1429,56631627399206),(1431,792725353370058887),(1432,131951059410985),(1433,62129319632937),(1434,1040453574210543748),(1435,99516809420933),(1437,9335137994714465706148),(1438,118759537975444),(1439,972868239490187410),(1440,136904298405940),(1441,1121500773102297238),(1442,67706560945655461406220313),(1443,77380144799411771899838671),(1444,15436669071),(1445,508929300297359377),(1446,454896551270432809),(1447,9335178533160573640852),(1448,4612194980714644938793),(1449,64986515114354796263473287),(1451,12148162693),(1452,1085491219684565185),(1453,8187682863),(1454,508942496047636512),(1455,62129320009773),(1456,1026941673467609236),(1457,8523368657785120546951),(1458,67076719501344),(1461,382843355748802580),(1462,140754200223957),(1463,31131979875570177766735876),(1465,1026918033095172228),(1466,106115355779217),(1467,1787959290313760772),(1468,12953452607),(1470,508963389520142377),(1471,30830818381368988665061396),(1472,1564794),(1473,1837530776884428881),(1474,1837530776884428832),(1476,19647295310230786880356356),(1477,1139543212715417813),(1478,901211),(1479,1837530777756901457),(1481,139104060407987),(1482,1153045214564819141),(1483,508929300431577105),(1485,391843407506776071),(1486,401455),(1487,119860458823823),(1488,9335178527112722571438),(1489,137451907014837),(1490,4132476041012858945552),(1491,12550570124),(1492,292763115857379348),(1493,68723839295520),(1494,1819489987478298665),(1495,1564797),(1496,4575067281746565644332),(1498,14429888659),(1499,6494006100305684603015),(1500,454889953395154949),(1501,35737349513248),(1502,3173083187703512612868),(1503,495452588222111785),(1504,7382483003),(1505,37480722248671019093557292),(1506,490942942623146004),(1507,238713322386694149),(1509,562985690569449504),(1510,34088551653395),(1511,118209782268051),(1512,118210453495989),(1513,3691388975),(1514,4501460462632102674469),(1515,1080994217999442092),(1516,120960776315027),(1517,463924642386993193),(1518,990910679573217461),(1519,1139529467276443829),(1520,14967038156),(1521,124807321936022),(1522,4169419068205819101221),(1523,14295408774),(1524,132503634845841),(1525,1031446924644491461),(1526,792728651904958600),(1529,1040450275608510599),(1530,120410818642060),(1531,1026941675615436981),(1532,68727060865084),(1533,9298185950420471021628),(1534,563012082607071317),(1535,1085494518219399313),(1536,2361457992901419450412),(1538,140750441865392),(1539,4612194980717128228900),(1541,68725651234869),(1542,936845489248239751),(1543,8449599695888791535749),(1544,3320765255824458498092),(1545,12819292332),(1546,436884901674164241),(1547,33852284393686771224117264),(1548,1139540462862188716),(1549,3099395315889445421062),(1550,131957436039359),(1551,1153054008711561361),(1552,19042574141505591390339090),(1553,463909248888660009),(1555,9999646744),(1556,1130538759152394406),(1557,56631425687559),(1558,68725651284027),(1559,118761685459080),(1560,382828510462550021),(1561,59380540940324),(1562,936845489248256133),(1563,8412688192243149996164),(1564,74357424381469331744276617),(1566,1153060609002873019),(1567,59380540940356),(1568,1121517267924459668),(1569,1459212463857246217),(1571,55531578957860),(1572,2515249074903823188992562502352900),(1573,968378385771675814),(1575,16911966263),(1576,68725986992160),(1578,463926291654434857),(1579,14832083052),(1580,70126220933327874010955926),(1581,68726255534125),(1585,120960037585041),(1586,1085481871150817420),(1587,14295670962),(1588,792713258406576263),(1589,14631403599),(1590,131957436063918),(1592,7932955736241568268423),(1593,130307430326404),(1594,463918595140018198),(1595,1643868844672458756),(1597,56628540227631),(1598,463906499438460975),(1599,2089231806845254059076751080964100),(1600,56631426162767),(1601,463924644199129120),(1602,92918531629193),(1603,15089675365617135403014),(1604,563017030878896181),(1607,4575067280097298202668),(1608,33853944789819433645621292),(1609,562985691576115232),(1610,8389533799),(1611,1139547611433017560),(1612,563012083211083824),(1613,1139534413736353940),(1614,972869339001831570),(1616,8523251546600273756292),(1617,9445872513900143747292),(1618,18611443538545919200692885383549403177),(1619,17181450423),(1620,10402971780),(1621,819711761392771113),(1622,9445872497405590012052),(1623,8892375604549394137252),(1624,855784546259615879),(1627,972877035583185029),(1628,1139547611432943809),(1629,117106310848599),(1630,1139547611433148632),(1631,7969961814377993674887),(1632,508966138030718993),(1633,609136020532996765652402487430),(1634,1031430430359199892),(1636,118757524643975),(1637,14831853600),(1638,118757524668551),(1639,118761685459092),(1640,37480242588286357860892692),(1641,490917101146767368),(1642,1139548160047939757),(1643,2089231806845254059076751081005060),(1644,8892375604550803300525),(1647,25389360857959355314749446),(1648,1139547611433148645),(1651,100615448576132),(1652,12282159236),(1653,9076770979996407218326),(1655,1121527164602982497),(1657,8188207183),(1658,495443793135919174),(1659,990910679707459780),(1660,106115624288401),(1661,743162665241452636),(1662,1035925232349929606),(1663,1085494519158710445),(1664,125906229543045),(1665,1026937271394009175),(1666,391858252256043033),(1667,8412260288147887759415),(1669,35737819299862),(1670,4612194980714980483113),(1671,990910679573217413),(1672,563003285440184340),(1673,9076870068535266394247),(1674,436884899660742676),(1675,139104932864213),(1678,8523368657784918974599),(1679,16711688304),(1680,4095641102957586735129),(1681,14647165178680061501444),(1682,990910675546194053),(1684,9076770979996205965462),(1685,887265758219247657),(1686,463901001746030617),(1687,1153058409308528856),(1688,972894631594926228),(1689,14646962521644095184919),(1690,9076798002144061571207),(1691,1153045214564909261),(1692,8302007728900203028615),(1693,999917878962151559),(1694,1139542655241158743),(1695,609139043437913678975786860679),(1696,9076838537839242788999),(1697,1121528813937500375),(1698,9335137996365948010660),(1699,1139543212782297220),(1700,62128916733969),(1701,1139547609218162841),(1702,139102651064473),(1703,12953452716),(1704,37479061866044756433608726),(1705,999912929481638023),(1706,1130525566757953671),(1707,1013428677710069908),(1708,8892344075504718643405),(1709,68727060881470),(1710,4132561619850535206916),(1711,2535578526833688868107797263646740),(1712,614085967227608361769584763028),(1714,30829748465705265861550086),(1715,35738154885168),(1716,1080932088410931287),(1717,35737819324438),(1718,391848905400557593),(1719,136904701575337),(1720,508967236401635369),(1722,1085480221950484616),(1723,549493036447866899),(1724,88255274414892394825711620),(1725,1035945576267456614),(1726,140754468642868),(1727,130299711848496),(1728,123708011634800),(1730,7932955736241568268438),(1731,126457663250599),(1734,1121523864859762841),(1736,139105000063069),(1737,7305658333200229924999),(1739,4612122903329531928601),(1740,47832447107094),(1741,131957436039345),(1742,14295687220),(1744,3320765255824324354092),(1745,9445854497302006997205),(1747,88859848212345678522023942),(1749,127005875339414),(1750,1139543212715376833),(1753,1044962112981884953),(1754,972861642084778119),(1756,62129319714871),(1757,74961665921338909469622420),(1758,1121528813937500376),(1759,1139543212379906212),(1763,9482639883112631419022),(1765,1153060609606852813),(1766,252566971723193293342576549927),(1767,990909030104408197),(1769,116010624778388),(1773,563017030140862524),(1774,436871705521192977),(1775,391851652703002645),(1779,136904768684215),(1782,2292152472784079615701248995540996),(1783,75264192569184845861150872),(1784,140754468946133),(1786,1130524467044843668),(1787,1153045214430691535),(1788,79171347513409),(1790,53332488495129),(1793,1139532215988297893),(1794,1139547611097506004),(1795,1139534415213011092),(1796,125357547167876),(1797,139104395829441),(1798,139104396026081),(1799,127008694263961),(1800,83572547723273),(1801,9445872508401713119380),(1802,483383),(1803,454892702778163205),(1804,463893304023654407),(1805,47834460512281),(1806,140754468872417),(1808,9224480048822248685746),(1813,33539064520742),(1814,391843405828882440),(1816,1153060609002799278),(1817,105011749986407),(1818,508962289807368260),(1822,47832447107097),(1823,117110136520857),(1824,1013427024415490181),(1825,959372835650085017),(1826,74357719601440902302277839),(1827,8412688192241069621380),(1829,139105000063201),(1830,1153054010859307213),(1831,53332421533776),(1832,62127776063527),(1833,7583981647),(1834,1139534415213011140),(1836,1026941673467609241),(1837,292766964148019217),(1838,84023517582450822507331602),(1839,8191327264454321799303),(1840,279804977871408416812245041188),(1842,382838957635182617),(1843,123709689569425),(1844,6510190624),(1845,9335174030110970544343),(1847,1139547611097399511),(1848,2292152471876795013740459003682836),(1851,30829305680793252013326340),(1852,8781695141205171814550),(1853,105560700411959),(1855,885524789128048197636),(1858,17531416839961858464342022),(1859,139104932864215),(1863,56628540252207),(1864,454892702778335252),(1866,9445746396616157954201),(1868,968389931113570457),(1870,37782363340203725060235317),(1872,123314603001751481291939888),(1874,1067476821644869837),(1875,391847256133115929),(1876,16577372313),(1877,238718270792957957),(1878,1139534415213011077),(1879,463904850171043881),(1881,382835107062530056),(1882,37783101318059662709833774),(1885,116561924366485),(1888,14647264289761727758386),(1891,436884901674221593),(1892,4161200166),(1895,8191327264456335212694),(1897,118207768854664),(1899,1842007985816510510),(1900,562985691240636464),(1901,31131795439656287464644612),(1902,4612122914324849532953),(1903,436884902143983641),(1904,30225285519868054475153412),(1905,68726725238869),(1907,16577372324),(1908,53331615809553),(1909,563003285440045109),(1912,7382507575),(1913,463906499438485545),(1914,563012082741026871),(1915,162179173105668),(1917,118761551241366),(1918,34156176249234388490338350),(1921,69521425955105635424518294),(1922,17531453733450004876681220),(1924,91818415226921),(1925,8188125263),(1926,1824012829767278596),(1928,382819713698390024),(1930,454917444138770437),(1932,382843355748802585),(1933,7382507579),(1935,563017030879060045),(1936,1153060608197492909),(1937,283753167957860360),(1939,508942496182009897),(1940,1842020078028251140),(1941,68726724976693),(1943,4575224926977527496773),(1944,30829748429675369062522886),(1945,222105711403052),(1949,120959500714117),(1950,67627347927078),(1951,7584145446),(1952,4575080794195117850668),(1954,945856537129287827),(1955,74357129229057799958372487),(1958,68726725025851),(1960,391835709247488007),(1961,79169199546393),(1962,12282405017),(1963,508942496181723153),(1965,9482765964655509372982),(1966,17181450412),(1969,9076694401208206639236),(1971,7583809583),(1973,12885925943),(1974,441403896880578610),(1977,4501469474229873811500),(1978,7382458423),(1979,8389255239),(1980,68725315878991),(1981,123710025187532),(1983,15089684372816524361732),(1984,62128917176352),(1985,727939572700690847966047551493),(1987,1153058408100192409),(1990,16175079617),(1992,999899734134145166),(1993,139104060407918),(1997,35737282355232),(1998,8388993063),(2000,1031444175731146949),(2001,727939572700668332718904606729),(2002,67074370428967),(2006,6715299436706505596949),(2009,67623992074276),(2010,562985691240636436),(2011,1819489987679658030),(2013,623994323909329235074583462020),(2014,56631627382820),(2015,1153060609606852781),(2018,563012082606833700),(2019,792729751416569992),(2020,144128933447737351),(2021,92919001415815),(2022,125906363785385),(2024,9335178527112722858190),(2028,72542264476329302475374645),(2029,120957957406868),(2032,106115020169364),(2037,3136216737647807332357),(2040,67077793103919),(2041,37782363340203724858834988),(2042,1819516376227225653),(2043,1121531562515169449),(2044,3726688205987186515988),(2046,1153060607592636519),(2049,72846340961463739788607638),(2051,4575080794195117850661),(2052,4575080795294830805029),(2055,62128917061649),(2056,120956547899525),(2058,689133216293077137),(2059,15435964478),(2062,508967235126427693),(2066,139102718173331),(2072,77380587467159813738536980),(2073,1819489987612475424),(2078,139104931807316),(2083,1153060607593210006),(2090,53332153065504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2695898 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32623b85b50191 0x30dc06483e111c1 0x16426584770cea 0x40c40f40598362) (w 0x7cc02e85dd10ca 0x21ac68f811b00b2 0x9261b48a028193 0x17418184090b21)) (q (w 0x33bc04c85bf0ae2 0xb541d440998a0e 0x1d140ef8fbb11e2 0x15c04c86911402) (w 0x18b467785bf0ae2 0x32443285071a3e 0x1660f9820700b2 0x206450887b710d5))) (q (q (w 0x1b74006862d1a5e 0x1744348d1f099e 0x174081805710e6 0x1b7469740998236) (w 0x190c07440c9899e 0x132c23b81b11ade 0x15c42df80c910ee 0x264005831d0cea)) (q (w 0x26408a88768193 0xa4c2b440e98192 0x11dc293879d0362 0x2d2c3f44115899e) (w 0x46c1fa875703d6 0x3440d86dd15aa 0x37da0d8c87d099e 0x21f42ee81b118ae)))) (q (q (q (w 0x206c0e686dd15d2 0x21e402e84cf001a 0x32407486dd022a 0x3602b88730132) (w 0x21f204cc4cf15d1 0x214c1b2808d17f6 0x21cc08d800b0132 0x36006805d00ae)) (q (w 0x133c006853f02d1 0x219c02c872b10d2 0x171c0058db3001b 0x24e408b40598236) (w 0x73409b82e90112 0x2c02e80591032 0x36ca02cc00d0236 0x46c006886b0b7e))) (q (q (w 0x15c43980590016 0x26141648a028017 0x2212006c2e90b06 0x325443640578a7e) (w 0x21cc02ec00b00b3 0x1224357408990de 0x210204cc715061a 0x149c5ec40c98f7e)) (q (w 0x17744b5809881d3 0x4567f9831e8133 0x3c2c18f850915e5 0x46e30886910ada) (w 0x5a62f081d31865 0x126a0d8c6771559 0x145c25e41d39f42 0x7a418941eb899e))))) (q (q (q (q (w 0x81e5ab882c83e7 0x1dc212dc4e31a61 0x1532149c8bb1b42 0x3fe452f42998842) (w 0xa7608186590cae 0xfd216acc931e65 0x2443e683c117ea 0xaac41643159292)) (q (w 0xd2629e855e8557 0x2a121b5c45d12dd 0x2d0c41643c186ca 0x1026051813887df) (w 0x17a17cc2f91059 0x14042a8405f834e 0x105e64e8334834f 0x18ea219c9d31059))) (q (q (w 0x1e9221ac61916b6 0xd441b082eb17f2 0x1b5420f44398d22 0x230c2cf84a8883f) (w 0x9ac564443b8d96 0x32241308fb28903 0x122e1b189ab074a 0x125e4e180a31501)) (q (w 0x20b2258cb0b1059 0x76c41641e783ce 0xc4e189882c83b7 0x20b218bc3171059) (w 0x22dc41644bd916a 0xc6e18d882c89bf 0x20b2092c1251059 0x43c41641138226)))) (q (q (q (w 0x47e08f882c821f 0x20b20f0c1e11059 0xbdc41642f585ea 0x78e0f1882c85ef) (w 0x20b20f4c1e91059 0xc0c0f741ed83da 0x13de4a5882c83df 0x3c2288ca331059)) (q (w 0x2bfc41640f18606 0x151e54d882c8a2f 0x20b22aacb191059 0x2f7c4164557961a) (w 0x159e5da882c8abf 0x20b22b4cabb1059 0x2fdc416458b95c2 0x16d65e8882c8b5f))) (q (q (w 0x20b22dfca431059 0x2d8441645c398ce 0x1796527882c8b8f 0x20b2304cd011059) (w 0x32dc416460b9c86 0x190e773882c8c7f 0x20b2339cb1b1059 0x396441646759eaa)) (q (w 0x1a7e58e882c8d07 0x20b2357c9c31059 0x3f3441646cf925e 0x1c1e64d882c8daf) (w 0x20b238ac91b1059 0x2bac416472b9fc2 0x1d16754882c8e87 0x20b23a5ce3f1059)))))) (q (q (q (q (q (w 0x2bc4416469b8d36 0x1d863e0882c8ebb 0x20b22cac5951059 0x336441644318862) (w 0x153e2a7882c8edf 0x20b22acc5591059 0x25ec416428f851e 0x1ea66e9882c8f3b)) (q (w 0x20b23dccb371059 0x331441647c19ac2 0x22e045882c8f97 0x20b210ec3030439) (w 0x2f74416430399fe 0x7ce0f9882c8fa7 0x20b23edcba31059 0x25d470b4497892e))) (q (q (w 0x196c52f47ef8772 0x5c00a881b891e 0x21fc005887a802f 0x15b430888149043) (w 0x20964188490902b 0xc42413cb7702dd 0x3c12416c1051fd6 0xcae174832b1442)) (q (w 0x3aaa136c37f04d9 0xdfc195483181fe 0xcae0e581c71382 0x22c641080c5110d) (w 0x171c18d84fd19f5 0xbdc18b45c78bba 0x132423b81d2916b 0x22e626b8a82916f)))) (q (q (q (w 0x2f6a197c35f065d 0xc5a45ec3270cb2 0x2cec208866b1d76 0x104636a892b1606) (w 0x2e2c7568d471ca9 0x281c7348790917f 0x2142463c0ff02ca 0x220444b888d0f7e)) (q (w 0x23460628872919f 0x21cc43480d71081 0xdf41c0885311a7 0x34a45308fa091bb) (w 0x238623b84c91caa 0x141c2488a251abd 0x2f146af48e78d22 0x7f445e48ef946a))) (q (q (w 0x5f408688b2917b 0x71c669491382f2 0x17c620185f09233 0x2b3248dc0670475) (w 0x1a4c58449278daa 0xa2414689c0925f 0x24de17c8b089263 0x3c49cc4dd1999)) (q (w 0x124178813e928b 0x7f445e8993065a 0xdec5018a8f0e32 0x3cac0e685f08e33) (w 0x1faa128c251136e 0x31d42c045f18372 0x3fc09b8e3d13da 0x1dc61fe8770928f))))) (q (q (q (q (w 0x184c1e889fd0951 0x8b476d830e8c27 0xb5616a83a09297 0x1dcc25581370705) (w 0x12ae47e8a5508e2 0x14041328bab1565 0x6ec4dc83a50a12 0x1a441b2898d1912)) (q (w 0x1dce2988c6284cb 0x3a12388c5db0e21 0xd7451c49518096 0x25561be8f6692a7) (w 0x255e0488125033d 0x129a130c2611369 0x71440d495b8016 0x40c2c78591076a))) (q (q (w 0x1d40a881749037 0x12de08184b680eb 0x133c0d8881d07c9 0x394479e41b18cee) (w 0x3cf240ec611086a 0x6c2140cb5b0502 0x23920d8c00b07e6 0xc5a4afc9c1008e)) (q (w 0x184446c49619462 0x258e34e87da91b3 0x1612082c1050fdd 0x150457a458584de) (w 0x25a61958a468fdf 0x21c44b5c00b10d9 0x10be2178e4492df 0x39da4bac1e10635)))) (q (q (q (w 0x2f5c35e497992be 0x3e944e0497b8d76 0x1bd405849878702 0x25dc2594995978e) (w 0x2666642881892ef 0x33d218ac1270629 0x200a4cdc4210c36 0x1844290499f80e6)) (q (w 0x1b5e36b88188a43 0x12d609781330969 0x269642180731089 0xf0e1fa83c3195d) (w 0x2d60d780b50355 0x35f24d4ce191329 0x71c18849ab8d9a 0x1e343658f331fea))) (q (q (w 0x141427f8d710886 0x1c24d7c1030c22 0x2eea038c1410006 0xfb416a832f16b6) (w 0x6f422581a70f1a 0x93440c42d58d22 0x145c08f817e849b 0x1b54557444b9202)) (q (w 0x112c2b3800e9367 0x78c40c444b90ce 0x13443498ccc83c7 0x112e433844b10d2) (w 0x25a4e1c6711611 0x7143a149c58546 0x206403089c50476 0xa6614c846c938b))))))) (q (q (q (q (q (q (w 0x3b4a236ca6d0ff1 0x1fe643389c50d26 0x151428b8f470105 0x19c44b9814d1da6) (w 0x1a4c49787450d06 0x20e3fc887310ce 0x1afc0cf86010139 0x7a4236854d09fa)) (q (w 0x1d0c4d9875d03da 0x21cc22580830d26 0x43c49b40838ff2 0x112e0f687b8821f) (w 0xbc1d4829b04b9 0x3c5ba85170116 0x24bc3a1807505ee 0x43c43380830d26))) (q (q (w 0xbc349872a805f 0x1d608d886c805f 0x5ec02989c30985 0x4f4072408382a2) (w 0xea214dc02f094a 0x23a43708a631702 0x152418d874b05ee 0x36ec14d88ab0d22)) (q (w 0xbc252889511d6 0x1a0e25289448987 0x2f404bc09710e5 0xc6c0178b730d06) (w 0x129430587c08d07 0x2f449c460b805e 0xbdc53186e1001e 0x1f2c5848d4f075a)))) (q (q (q (w 0xbc252868303d2 0x43e087860b0636 0x2f42b4c56914b9 0x353c0bf83ad09ba) (w 0x22c225851711e2 0x182c01784a5021e 0x353c2b483ac821f 0x182c045844b11e2)) (q (w 0x43c261810f0536 0x43e7fb88188117 0x3c48f82f9031d 0x25d47e588f11a9e) (w 0x63e18d875d03b6 0x1cc43e85c710f1 0xbc383887310e2 0xbdc47486dd031e))) (q (q (w 0x12c20c7c31b1612 0x371c666429b89ae 0x3c12e8149015e 0xbe422581e90f96) (w 0xc6c58482f711d2 0x5d20a4c29b031e 0x2cfc47a8517070a 0x5240458b0905f2)) (q (w 0x1532017c02f0636 0x1454434846d0a0e 0x2cfc47a802f001e 0x52404586d110e6) (w 0x2c2417b82f911d2 0x28fc045402f8636 0x1a4c0178f8d005e 0x1e603c8818805f))))) (q (q (q (q (w 0x22e00580591a3d 0x526295845d1d29 0x134c00581470f69 0x23443148866831f) (w 0x352c439408b8116 0x21b464a808b10ca 0x22e2045cd1f0016 0xd0c5e0429b823a)) (q (w 0x4bc0998a6a8687 0x1d421c2c16d02e6 0xe841d28377055a 0x8ea225cf9b1dae) (w 0x744d844b19f46 0x1fa228ac95f0987 0x15a63f587f500e6 0xfd40c8845f0199))) (q (q (w 0xccc02886450356 0x28c331865f09f6 0x253c73384968667 0xcd4609838f0c86) (w 0x20040db85690666 0x1c540928ce90d5e 0x198c33f84fb1b3a 0x125e34086750cbe)) (q (w 0x24428b81a1032d 0x12f460984df0343 0x1440664517824a 0x304c04986cf001e) (w 0x145c67484df0676 0x28c3e240cd85ea 0x1b3c219800f19d2 0x33422c845f07ea)))) (q (q (q (w 0x6dc24b86810ad2 0xbd42e186751002 0x2d4c7088236819b 0x20640e2894f04ee) (w 0x127c590800f0a22 0x304c1c784bd1ec6 0x159c3ce84df03ea 0x125c066815f0a7e)) (q (w 0x1fb2066c67505ea 0x201a24bc7dd0376 0x224a28bc1b7037a 0x2d4c44882db0a42) (w 0x20040dd800f121e 0xdcc60984bd0126 0x159c3ce84df03ea 0x125c17a867f02be))) (q (q (w 0xb6e33a80cd0a2e 0x148617a85c31585 0x220a2b4c43319d1 0xb6c40081bb0a42) (w 0x2cba066c0cd0cea 0x24c0078511129e 0x304c1c781250226 0x19e41f784f70676)) (q (w 0xe3e17a889505b7 0xe3c0dd82db101d 0x145c24b80cd05ea 0xfc2066c5690cea) (w 0x6a422c845f0eae 0x2a40928091186a 0x4940d041a9801e 0x20020d0c0cd19d2)))))) (q (q (q (q (q (w 0x68416dcf530cea 0x12f4367800e8343 0x3d140d4438f9826 0x25dc331822519fa) (w 0xe3c26f869f066a 0xccc38a41a98d5e 0xc4a199c4df066a 0x17945168a8116e6)) (q (w 0x1f1473383331826 0xb6c0d480090146 0x33617a80cd0342 0x66a0d0c9df10c9) (w 0x21ba089c1850226 0xf3420d41a9863e 0x211405e861e85b7 0xe3e1e788bc8667))) (q (q (w 0x30421e6c62b0c91 0x32b21f8cb65034e 0x151469d445f8a66 0x15a605988b08a43) (w 0x3d1224bc517092d 0x3144468451782aa 0x124e09384928b8f 0xb3a305cbfd11a1)) (q (w 0xa1414042cf8c3a 0x4a630c81288503 0x26e2142c3650569 0xf444cd42b58d22) (w 0x13d60e584f487a3 0x5a042c08511a1 0x15b42c640178202 0x18a635088368b1b)))) (q (q (q (w 0x20620e0c1c106b1 0xb4440c45cf8b9e 0xb4e169881885a3 0x20620eec1dd1031) (w 0xb1440c41db83b6 0xb7616e8818858b 0x206216fc2df1031 0x172c40c45cd8b9a)) (q (w 0x17062e088188b97 0x20622e2c5c51031 0x8f440c42e185c2 0xb1e1638818847b) (w 0x2062120c2411031 0x1fc40c40818102 0x1f603e881880ff 0x206203bc0771031))) (q (q (w 0x83c40c41e183c2 0x8461088818841f 0x2062109c2131031 0x77c40c42198432) (w 0x7960f2881883bf 0x206210ac2151031 0x90c40c4245848a 0x92e12588188487)) (q (w 0x88a123c2471031 0x8a411242238452 0x7c611481f0844b 0x21a0f7c22903dd) (w 0x8a417240878452 0x176611485d885cb 0x174a2ebc2290bad 0xbbc38c42298452))))) (q (q (q (q (w 0xda448c898e85df 0x163c13c81ee8ba7 0xb7c125462b8b26 0x19f451385b68c8b) (w 0x173c26d8dbc8b6f 0x1a0e51383348c93 0x19360db864d2065 0x265234fc9e50329)) (q (w 0x1b6455147078586 0x385421184aa8e2b 0x181448289ed07fa 0x108e34889171176) (w 0x3fc0b78015061d 0x289c2e282468e33 0xa423c424785c2 0x11e603f84788053))) (q (q (w 0x1cae3e1803f1d65 0x2a443a2c215001d 0x1d2e33c8be3066a 0x1ed607d87e10de9) (w 0x1ee6246865b1d21 0x2c405808b10b9 0x1ccc00181d68f83 0xd8c37b86f3027e)) (q (w 0xc341878fb706ba 0xc9c25b8329040a 0x11dc6e7432785d2 0x1f2e2e78d428f8b) (w 0x34dc56881b107e9 0xd223f4c4cf0db2 0x14fc43a4349899e 0xf8c02d87748fdb)))) (q (q (q (w 0x30323fcc5b71552 0x33a419a4819948a 0x16745394837842a 0x167632b81371a0a) (w 0x3902458c07310c9 0x2f440148b980fe 0x19bc56d48bd9022 0x4b419a833b06e6)) (q (w 0x23a633e8a2715ba 0x219247ac079001d 0x740eb4919817a 0x24de0f28244923f) (w 0xcd20e0c5dd0381 0x25b249cc21502c2 0x54c0be8179197e 0x1240b7494595c6))) (q (q (w 0xd941ac40418082 0x62e0c582fe929f 0x33aa17fc5cd0df9 0x7944f849759986) (w 0x8c24bbc5c10ae2 0x2d240d942318a8a 0xf3c563499b897e 0x25d24d8c67719d6)) (q (w 0x3bc4423497588ee 0x13c0298cea9367 0x11e651384789373 0x5e40be80791311) (w 0x5f403c898a9387 0xc6412549c582f2 0x97218cc3350676 0x171412549d3841e)))))))) (q (q (q (q (q (q (q (w 0xa244e749e1944e 0x24824f7c2a71932 0x13d200fc021003e 0x27c6490898506c2) (w 0xfb24fdc3611471 0x3ad42f189b7190e 0x289c2e089cc93fb 0x6d62e781b4939b)) (q (w 0x24c502c07718d1 0xdf430e8910941b 0x285656089049427 0x305a50ec2df0765) (w 0x932032c23700ca 0x844028825d03b6 0x28a679d8c72846f 0x283a2d8c3db0b61))) (q (q (w 0x2d1a516c5c50426 0x1df442a4a318a7a 0x28d601b81ee9467 0xa3e2fb8a3b051d) (w 0x91251bc2d104b9 0x20a47bd4237846e 0x2b540a483f49053 0x269c414414995a2)) (q (w 0x180c0ef85909053 0x1e403f800e83bf 0x9d413c824c80f3 0xc640ee874484eb) (w 0xc660ed851084f3 0x58610a81610f39 0x3c17381e1062d 0x4b40ae83290d5e)))) (q (q (q (w 0x139c7b642158ace 0x1d160f1874285cf 0x34404a80a707e9 0x1abc18d40a7981a) (w 0xba435888ee8f3b 0x23be699816c8d63 0x269e4fd8c910509 0x15b42c683d71b4d)) (q (w 0xede1db8e349473 0x16441da866f12c1 0x25862ed85978b2e 0x207a2f3c5e7062d) (w 0xea251ecc070612 0xda47704a3f85ba 0x290e4c2892113f6 0x32c13e840d08c9))) (q (q (w 0x262065c09301a6 0x21bc4358a11147a 0x5fc0a180788133 0x176c1da88c08287) (w 0x15c40f185910b26 0x294445a825c84fb 0x15c418181e3145a 0xbdc18944658b8a)) (q (w 0x9f62e0827c8b27 0x86403b815d1b25 0x262c35a48b587c2 0x1ad60fa821914e6) (w 0x248214bc2970449 0x1a546ed48c1845a 0x302c501469586c2 0x362508c7f3140e))))) (q (q (q (q (w 0x9bc5e185f518ee 0x36631d86370886 0x17d60928b29062d 0x28b600784e51a69) (w 0x153a51ec55714a1 0x9cc540454f8d5e 0x7a43018a68949b 0xbc4237865c949f)) (q (w 0xa5e02a829694a3 0x1f4603587d11c59 0x27d41b380cd16b9 0x3a4428283bc93eb) (w 0x11bc3f982ed091e 0x123a52ac00301fa 0xbc3fe43bd877a 0x54c26f4a5d907e))) (q (q (w 0x247408186b089bf 0x8e43f98a9d007a 0x1fcc2c181f714e6 0x141c54e82e90d2a) (w 0x207c6ae849083ef 0x142c64846958a0e 0x160a48ec6ad0d56 0x9bc3544a6d85d2)) (q (w 0xbc404426f8d5a 0x209c50146ad90b6 0xdd41b2800c9013 0x5741ee437586f2) (w 0xf761698bec86f3 0x1dc03e8ca90331 0xb846ba8531012a 0x3c04a8a048333)))) (q (q (q (w 0xf9218ac31507ea 0x29ca330cb490cc2 0x49c607482796ee 0xdd61ba85fa94e3) (w 0x3a2fdcfa10f99 0x225a49dc3471276 0x62a53dc3651a9a 0x97423f8147021a)) (q (w 0x40440568093001e 0xb7405380d101a6 0x141c4dd8872815b 0x214a0c5c3f50aa2) (w 0x154427e8537015a 0x154c220846d0102 0x62c1f9841d0f1a 0x20042bb886f13ae))) (q (q (w 0x37b42a940ad90ca 0x5cc00b803d13f2 0x21bc081833d0aee 0x2b6056818b90ca) (w 0x214a1f9c38b1271 0x1e3406982dd0a6e 0x11b42218081012a 0x20042bb85530882)) (q (w 0xfdc432886f0316 0x1b5450e40ad815a 0x62e0a9817481a7 0x30447998b9d0745) (w 0x401c4c249d78f1a 0x2e7c0684a1d9242 0x1b5460f4a819aea 0x2a261708a809507)))))) (q (q (q (q (q (w 0x275c15483630749 0xaa611785531cd2 0x1f9c04082e11ae9 0xaa420e844507ea) (w 0x21cc06988531376 0x20042a985510a0e 0x1f9a4ebc5770c5a 0xaa422289bb1512)) (q (w 0x2a262a984410c5a 0x23bc1c284450f21 0x2a2442980231082 0x3144734855310e6) (w 0x40c0b98061002e 0x18b4432857713ae 0x116c1fa4017815a 0x2b61708d751502))) (q (q (w 0xe161ce8d7f0d81 0x20403d896d0315 0x3c08c818a8d83 0x24e419c82fd00f2) (w 0x61403c418b8cfe 0x1b2a49cced30336 0x2874498c3811262 0x275e0a6904692db)) (q (w 0x21041bd84b71309 0x13f42a5838513ae 0x2b4373886f094a 0x20477588731376) (w 0x1a041ca81bd0fce 0x28c1ee43858a92 0x5340c586c11826 0xe7475043dd8102)))) (q (q (q (w 0x397424881bf0e3e 0xdec4b384b7085a 0x1fcc1ee884105d2 0x26ec056886f070a) (w 0x3bac3f388730102 0x6fe40084a5037a 0x20040a9838b0315 0x62e00b81bf10a6)) (q (w 0x24c450e80f71271 0xe1627e85071c2a 0x1c5c248801f0dd9 0xba44af8e5d096e) (w 0x262c769439d8fe6 0x20416e80d10146 0x346220885308da 0x34416f80d3012d))) (q (q (w 0x62c42083850a9a 0x5c40081bf10a6 0x141c70a896c812f 0x3dd43088e7681a3) (w 0x354450e81331c56 0x23c4541418b85d2 0x21bc47388730642 0x62c5258a42837f)) (q (w 0x194c00f8987037e 0x3443f9848d0922 0x23245238267038a 0x1f9c16e86e91082) (w 0x6ec0dc810310a6 0x5e4328017012e 0x25e362810b0d95 0x20ea085c1870169))))) (q (q (q (q (w 0x2cbc112418b8a8a 0xcec1c483a70126 0x6fe3378be30f56 0x2a42a2813b06a5) (w 0x3c843a6883b03de 0x11b42c8858f1c06 0x18445648d710bb6 0x2104437886d0572)) (q (w 0x1b9c00b85d71002 0x4ee2a48681072a 0x2d240d98fbf1825 0x26ec1fa8545093e) (w 0x19b4406884d02a6 0x127a0f7c6671b96 0xfd42d08545079e 0x210443689bb0c22))) (q (q (w 0x19b42b58dcb03de 0xe54373813b0cce 0x21ba09dc5490d02 0x6ec2bb844b170a) (w 0x296a09dc0170276 0x26f463181c501ee 0x18ac1da83c90a6a 0x54c57d807b037e)) (q (w 0x62c1fa41bf8cfe 0x62e30086031376 0x21bc598846d0c75 0x62c2b5881a83df) (w 0x13940af838b0566 0x18440f781bf1002 0x214c420886f10da 0x5c2eb85490276)))) (q (q (q (w 0x214a09dc8730d02 0x1a8477586e113aa 0x4ee2a486810276 0x2dba0dfc3431e81) (w 0x3a4418580fd0686 0x2d7c0828ab91db6 0x21b44358611039a 0x3f600b813b10de)) (q (w 0x1aea09dc2950319 0x15141ed84c70cd2 0x1f9c0c5895b12e6 0x1a0442986e7201e) (w 0x636437867b0a92 0x8e40c980611da5 0x19ac0fa80b51742 0x149419a8b3104ae))) (q (q (w 0x6341c589030e06 0xb5c0c640b582a6 0x40c6ee87e702be 0x2d600b80b51002) (w 0x21cc7758ca710a5 0x1a0442080b50dc2 0x295205ac0fd0a92 0x1bc73f86ff0ef2)) (q (w 0x25fc0dd899480df 0x403c11d803f00de 0x4140e682b914ae 0x183c0fa8e7880df) (w 0x2dc15d81ef139e 0x240c3f340b790de 0x10d205bc153016e 0xbac7a0836f1482))))))) (q (q (q (q (q (q (w 0xc4427f85e10caa 0x40c50587b714be 0x1bc42980b71002 0x21bc4358099039a) (w 0x1a0405a85d91082 0x3e42037c0fd002e 0x116c0558a7d0a8a 0x25644c5409982be)) (q (w 0xfd404a846118c6 0xaa205ac9bb0132 0x2de0de8553088a 0xaa45b283b50b59) (w 0x25408181bb0836 0x26405a83f51002 0x214c4dd80b70fce 0x141c27f88730046))) (q (q (w 0x2d205bc62d09fa 0x37e44dd80990242 0x2d605b8eeb10e6 0x210405a871b10a5) (w 0x25420d40b580de 0x26443983f50a6a 0xed40af89650d2a 0x71c0e681cb0fce)) (q (w 0x40c5058ddd0922 0x2dc05a880109ca 0x152434088410cfe 0x1be037862d002e) (w 0x318c1fa85450365 0x26ec52480a9029a 0x2a411889728153 0x3c3424740a9829a)))) (q (q (q (w 0x12dc4618fb70b72 0x288454e837b0ae6 0x3bf41b840b58a0a 0x330436186110c2e) (w 0x2a459887e703de 0x3dc08184871002 0xba41b9837f143a 0x21bc283887309fe)) (q (w 0x288428284a5016a 0x129405a80d1096e 0x17dc4f1886a816f 0x122405b8dad0bb6) (w 0x21cc05a885301a2 0x2d625284fd0a0e 0xdec2b9895f1711 0xcac14c40b79442))) (q (q (w 0x279440f855b0802 0x2484248848d143a 0x1fcc05b8a21130a 0x3cfc76040d1953a) (w 0x178c3488a4b0532 0x2a7c4ec86411406 0x24f40548873131a 0x34407b81031002)) (q (w 0xba4252837306fe 0x2a651080b510de 0x2484248822b1d41 0x12dc4b3842d0726) (w 0x21bc054895f1382 0x2a7405a87f3094a 0xfd40c381ae8153 0x2ee4dd8e0b0176))))) (q (q (q (q (w 0x190418480651421 0x21cc4c68a9f03ee 0x40c400814d0176 0x12941b9837f01a2) (w 0x18b405b88531442 0x2a7405a87f30152 0x21cc6df886a80cb 0x248435885b9038a)) (q (w 0x19475784b710da 0x129405a80a90c5a 0x3242032c01700de 0xc3a037c583169a) (w 0x2192054c30d2012 0xbec4e940b580ca 0x34619c833504be 0x1afc38e860718d5))) (q (q (w 0xbec107825d04be 0xdf419c83350cd6 0x405a07ec37306ee 0x1b2a090c8710016) (w 0x6364a983a109e6 0x19fc0af89bb01f9 0x141427f84fd0242 0x134c61740fd90de)) (q (w 0x1e461740818102 0x13fc0c64121831e 0x1e3429b418d8a0a 0x6ec28284ff1f02) (w 0x5a47ba8a028327 0x8140c6886b0fb2 0x276c30882ff0406 0xdec005886d1002)))) (q (q (q (w 0x200404087e682d3 0x21c44208169037a 0x20643780fd0326 0x20443886770369) (w 0xb8404c83148103 0x233434240999392 0x20425286cd0b9e 0x219207ec8710cee)) (q (w 0x26c443540818102 0x2c1df815d10da 0x17344c841698996 0x120c43781690796) (w 0x11dc18084cb1a1e 0x13f443880fd0102 0x3f62e78e6a8103 0xe542a486e516d9))) (q (q (w 0x21cc04088710d4e 0x173c4c841698102 0xdcc0688f32831b 0x21c40c6886481a3) (w 0x28aa0b4c50702d2 0x5a443941939826 0xd6443540818102 0x132c2a285431f42)) (q (w 0x21941b2899d0602 0x13f4040850710e2 0x6be08e880a82d3 0x15c42de85f71035) (w 0x80e269894483ef 0x13f407b8c4110c9 0x2c1148990840b 0x13f44ce830117d6)))))) (q (q (q (q (q (w 0x896438808110ca 0x2104101c1530405 0x8ac4d788008457 0x252c4e742959de6) (w 0x1eda14ccc3102e6 0xd7414c82a50e46 0x7340dd831106c6 0x89414a886e8533)) (q (w 0x8964b788710102 0x199c6a28a350b1d 0x34ac18042959946 0xa42154c881054b) (w 0x89410282a90d9a 0x2040b4887112de 0x2fac180420589fa 0x13f4440889f133a))) (q (q (w 0x132c70288788523 0x21c411282911cde 0xa52102c20502d2 0xa4636685c90bee) (w 0x1b34718825710d6 0x200214ac87309fa 0x18b428285ed0532 0x24b46554295852a)) (q (w 0xa6614a84d30d9a 0xa64779820310a1 0x25bc1128205052a 0x206040816910e2) (w 0x5a6447845710f1 0xd241fa87ed06d5 0xa9443b81b1099e 0x95c1488169094a)))) (q (q (q (w 0x21da0b4c6cd1c62 0x5a42e789e91a86 0x5a6005886d0d9a 0x223a102cbeb111d) (w 0xd1c4d94225906a 0x89444986111362 0x132c6878beb106a 0x21b423b899d0602)) (q (w 0x13f40b488650016 0x286c02b41698102 0x21b202bc4a5040a 0xc041da805701ce) (w 0x2b4a02bc00b133a 0x1b640d883f508ba 0x81626780e78692 0x15e02b822590ee))) (q (q (w 0x15e02b818d0449 0x2c4488c951125 0x8964ce853f10e6 0xdcc0af82711e05) (w 0x3bd46ad88430fda 0x21f4267800b094a 0x15c112882110ee 0x20427e816910e6)) (q (w 0x3c01980ca80af 0x67450281851332 0x24c16982571492 0x20604088688067) (w 0x31941e641699d0e 0x67623080950bf2 0x39a112c4d30241 0x3b3a073c4cf09fa))))) (q (q (q (q (w 0x57c25f86eb1b0e 0x9c629f84cf0016 0x1ff47d6882b0fc5 0x6c47338b231db2) (w 0x14fc267856104e2 0x5a443984fd01ce 0x2102073c08100ae 0x397c07b8291930a)) (q (w 0x14fc45686eb07ca 0x80c26783650016 0x5a443980e709fa 0xd947ec40e78102) (w 0x80c77a88408407 0x212a101c271040a 0x9c4101880b011a 0x133c07381210016))) (q (q (w 0x15c0b488730102 0x1a8c1fa405789fa 0x206369853f1c9a 0x13ea02bc05710e1) (w 0x23623e8a610cbe 0xdac1d88a3107e9 0x15c09140e78da6 0x18b409141218c5a)) (q (w 0x107c47882cc82d3 0x8161638fc68407 0xe2435e8a091851 0x8a434342718e9a) (w 0x1b4433b800b052b 0x1b4427e87688533 0x15e02b8853054b 0x222138c6d104e1)))) (q (q (q (w 0x200a02bc12100ae 0x1294466412192ba 0x93403b82268553 0x291c0e28a3f048a) (w 0x15c438407785ba 0x89e1c683ae80af 0xace5f38c0f001d 0x2f9c0078f3b0f99)) (q (w 0x83c66a825c8577 0x149419a866b05f6 0x1f32166c38b02be 0x2e4c13a80270056) (w 0x289c10785d10326 0x14941f983351276 0x9e33f838b02be 0x3502015c0a3070d))) (q (q (w 0x14f445b420f8cf6 0xb443ba42758a72 0xb5e374838b02be 0xf6c0078d9b126d) (w 0x16dc1918bcf0b66 0x170433f8571144e 0x134436f814885ff 0x89611288708293)) (q (w 0x1982180c08b10a5 0xdcc29f88ad0dd6 0x9e16680268643 0x64a166c61511a9) (w 0x1ba40af82d1058a 0x147c0d243498cfe 0xd84124435387ea 0xb1e16389408493))))))))) (q (q (q (q (q (q (q (q (w 0xcc41d8545062a 0x502019c5331376 0x14dc01e86f714a6 0x40c0dd8173067a) (w 0x2664dd8098862b 0x291219ec40d1725 0xe1c06380ab1292 0x19c414b8d84818f)) (q (w 0x20ea14bcb49093e 0x29d40e9436b8a7e 0x74e23b8d2912ca 0x6b20d9c2970365) (w 0x11fc0c284c71692 0x26b403c4297829a 0x1994331814d1da6 0x2b6403c899686e3))) (q (q (w 0x34e20a3c9c5028e 0x2e9c12e438589a2 0x7740654205840a 0x32e048820505a6) (w 0x7761d982d11eb9 0xb4e42982058da2 0xc52154c2a910e1 0x200443683159b72)) (q (w 0xaa4437800b094a 0x31fa154c87100ae 0xe261748bcd0c9e 0x21c426782a910d1) (w 0x212a154c87105a6 0x1dc3f342d38692 0xd2442085510372 0x21cc08d886b0b9a)))) (q (q (q (w 0x1294400886d10a6 0x21bc00584cb10ca 0x21ca03bc87100ae 0x1dc4328801143e) (w 0xaa443884cb00ae 0x1de43884cf10d2 0xaa63f386d115d9 0x37f442981031bba)) (q (w 0xe3626588651002 0x21ca1c9c15f0365 0x2c436838d192a 0x7f44b4438d90de) (w 0x133c1c688688793 0x1de438805700ee 0x19dc241815d03a5 0x5744d841d390e2))) (q (q (w 0x21b40e9848310d6 0x74e438886f0016 0x219465c831510a5 0x19dc02b84a503a6) (w 0x2c436880100ee 0x21aa0e9c86f10e2 0xf24420410f821e 0x21c40e98088862b)) (q (w 0x21cc18f810e8113 0x21a44378677192e 0x22403b887100ae 0x14f42918274821f) (w 0x14fc1b9899a83a7 0x8a40e981ea871b 0x19dc00586dd1b46 0x3bcc06441b18362))))) (q (q (q (q (w 0x21b443481b110a6 0x24b418a41b18016 0x2c43688010dba 0x224743886883a7) (w 0xf0443941eb90e2 0x40c0e9885303d6 0x200443481b110ca 0x43c044807700ae)) (q (w 0x226112807790e2 0x3a087c40b1159 0x8aa0d8ccc915c6 0x214c005886d1de6) (w 0x21c403b80890116 0x226438816900ef 0x26420e9cd1f10e1 0x6d443941eb8b92))) (q (q (w 0x89633b88651dba 0x219476e8ce110e5 0x21a20f5c1eb0cee 0x7ae40081eb1436) (w 0x8ae4328edd10e5 0x3f2112c18d0449 0x21da07ec2250d6e 0x3f44398a1f0f96)) (q (w 0x3f64008225031a 0x21c42658e6f00ed 0x8965468872831b 0x6360448057031a) (w 0x21ac43281030f71 0x21c403b80fd03d6 0x2004044818d00ae 0x3f632388a48113)))) (q (q (q (w 0x134c33b8cbd0449 0x1b64087418d8602 0x2220f5c4c109a6 0x15c4388077031a) (w 0x1de07884f880af 0x16cc12b86270ff1 0x170433e8a2704d2 0x20bc3d140898ae2)) (q (w 0x22ec302819481e3 0x289c2e085b2831b 0x35dc63f42258ae2 0xf260dc8fc8862b) (w 0x1aaa1e6c2e30751 0xf76348898d0f5e 0x3cca1f9ca272005 0x26a2200c3a11cb6))) (q (q (w 0x102e0dd80f9039a 0x1a84206c6e103b9 0x107e03c81748837 0x25dc0188df5169d) (w 0x42c5314435833e 0x52c19a83a905c6 0x272420f410b8716 0x364a171c11d0296)) (q (w 0xe4418244458442 0x112e2998a48860b 0xd40a280e902ed 0xd608e882309ae) (w 0x21520bbcf8710c9 0x217222bc8030116 0x116e00588a5040a 0x21cc29986d11ff9)))))) (q (q (q (q (q (w 0x116e438885308b6 0x116c440820510a9 0x15c438886711a2 0x2c2ae88a4840b) (w 0x2be4420445b90e2 0x1184138829488c3 0x14cc3688df10cbe 0x15c43388730016)) (q (w 0x200422d8871040a 0x22e42988710116 0x15a457c87df0c3d 0x22c44084570016) (w 0x21c443388d1040a 0x5fa045c86f00ae 0x11ac3a0417f80f2 0x21c4433808b12d6))) (q (q (w 0x1a5c3c6420580ae 0x409408e817e84e3 0x219c46888f71002 0x27120bfc057040a) (w 0x47426c81438286 0x21c4102817f1022 0x81613d896a82ff 0x6ec738816711d9)) (q (w 0x15c43382050572 0x21a4045817f10e2 0x35ac59e884a82cf 0x4b453342058016) (w 0x202c0d784d9040a 0x2cf20d7c8710016 0x3bcc4008841023a 0x23dc045817f035e)))) (q (q (q (w 0x59c02b886711a2 0x29605285508117 0x219c468808b10c9 0x2344432408b80ae) (w 0x21ba0bfc86702cf 0x4740a1408b8116 0x22c68b8872835f 0x219c468886510e2)) (q (w 0x15c433408b80ae 0xa562808c0a840b 0x27b438c876d1345 0x115e23982e9026e) (w 0x21bc0458c9512dd 0xc0618088008117 0x200222dc6dd03b9 0x8ac43444618536))) (q (q (w 0x2445fa80ac8457 0x34846cc407d80fa 0x5a40454091921a 0x9e40c940ad90e2) (w 0x2664170824d060a 0x149c414856282d3 0x8146b680ac84f3 0x22c2e783571082)) (q (w 0x85c42042e190e2 0x22c17086cd10e6 0x2d1210bc0ad10e2 0x1b6405682170376) (w 0x21c4102808b05c2 0x22c1d582e0842f 0x443a5430590e2 0x34419c86f50cd6))))) (q (q (q (q (w 0x3e44d184ae8023 0x14240d38d1501fe 0x4d400840d18aa2 0x19e4068812d0262) (w 0xdcc438821712d6 0x81405683051b2e 0x2b41828edd10ca 0x21c417086d910d2)) (q (w 0x49c03e40118116 0x8ac4e4816919d2 0x58c02b8011092e 0x1b6436680ad0b9e) (w 0x85c33c808b05c2 0x135413c401190e2 0x21cc68b884280fb 0x21ca0b4c84711a2))) (q (q (w 0x1bc210bc8d1207a 0x22c2fb88710d9a 0x9e615a87bc8457 0x2412115c22b10d5) (w 0x142479483ed0c36 0x3442a881a7178e 0x40c2068c1bb10e6 0x22c366822b0816)) (q (w 0x44056896f10e2 0x8144b7801101a2 0x25fc4d440d1815a 0x21a436c807c834f) (w 0x1f643880d10116 0x15c42a80ed11a1 0x18b468f820500fa 0x2192068c8710116)))) (q (q (q (w 0x81406881bb0b8e 0x15941fa40d180fa 0x1f443240ed833a 0x118c2e480ec80fb) (w 0x1f9c43586d90fde 0x21c44c0800b10d2 0x13f441580d10116 0x440818365150a)) (q (w 0x81403e88d1015a 0x23dc0d788008023 0x200203ec8650022 0x268403e40d18022) (w 0x2102076c0ad12de 0x3b406886cd02ee 0x3b643988710116 0x3bcc438800b01f9))) (q (q (w 0x21aa07ec6a1015a 0xd644208d8d0b92 0x3f4180836501a2 0x23dc045887101da) (w 0x46432807d0022 0x15c4338eeb11a1 0x1f643480ad0022 0x21c406886470c91)) (q (w 0x2344056807d0116 0x3b602b88670022 0x1a3443583311301 0x192426d80ed1082) (w 0x1f4045887101a2 0x4446880ad06ca 0x2dfa008c05710ce 0x87c1594057928e))))))) (q (q (q (q (q (q (w 0x14cc7ed8a7f0bf6 0x2a5c2b885c103be 0xb741d7407d8cf6 0x65c4788531013a) (w 0x1b8403b86250336 0x1a0423b867b00fa 0x15c44bb85c10022 0x94c1058e2a80ef)) (q (w 0x1d7c376836f0e7a 0x99c6a884b5025e 0x280c79888268117 0x2b621a8e08813b) (w 0x14242808cf30f19 0x1a441b0831f0e9e 0x3b64af8f3081a3 0x1a9207ec5a90619))) (q (q (w 0x7407c8c7f04d6 0x5de17489b5061a 0x11d20cbc2632039 0x1ccc2b7865d1c9e) (w 0x19f4112419d83ae 0x22617f8088835f 0xaba019c9c90065 0x385400641df82be)) (q (w 0x44032887c801b 0x206419e8838840b 0xfd4377809500a2 0x6cc15d85450146) (w 0x26ec299838b018e 0x271a0d9c9c902be 0x6940c5838b1726 0x3c8c7f8421f8a66)))) (q (q (q (w 0x2cc452422b854e 0x9ae5b18be68167 0x3c6424783991185 0x9ac70342af8206) (w 0xb863be885684d7 0xbfe6b5812f016d 0x36ac19d866b19a9 0x27ec40443058cfa)) (q (w 0x29dc24083108663 0xd665198880867b 0xeae7328ee10621 0x102e2d089510b45) (w 0xcf2170c2e11119 0xd6219ec611032e 0x281a231c2e11c0e 0x28da236c73f1f06))) (q (q (w 0xea417d8475858a 0x10e217dc38b066e 0xd443b6818d026a 0x132413544398d22) (w 0x11f60ca88ba84d7 0x206c33485ab098d 0x14b40c58cd5060a 0xdac2b8853f0cf6)) (q (w 0x100c41787c6860b 0x20ba128cf2b04a2 0x174c4c78f330806 0x12061b288bb131a) (w 0x19fc756834711c1 0x120e5ba87dc868f 0x117a243c0731179 0x1b5429986f11452))))) (q (q (q (q (w 0x26ec040445f9b7e 0x243a244c52d0103 0x91401483230cde 0x289c2e282df0c8a) (w 0x26ec04d83f48053 0x44032887a8137 0x440328880891b 0x1e4c1f585f2892f)) (q (w 0xda42f5898e893f 0x12d63e785a686d3 0xb4e44382d310b9 0x18ac5f5820f0345) (w 0x15c42de894914e2 0x214a25fc47701de 0x1ebc60544c196b2 0x266412344c79e56))) (q (q (w 0xa041be8ede848f 0x257c5c480fc8503 0xba463d837b1a16 0x335a07ec0f901fe) (w 0x2142265c2e918fa 0xfe443143338666 0x2614133892087f3 0x199c191800e89b3)) (q (w 0x272404d88af024e 0x12da04dc3f30bfe 0x9846b3412786f6 0x1454194426186c6) (w 0xca6174837f136e 0x130a279c61b0f91 0x3ed44da895f024e 0x49e1b2837b1ad6)))) (q (q (q (w 0x1a445ad8f9d139d 0x3c1c88cb089f7 0x27242998a711742 0x26d448f89848723) (w 0x221228fcf410a2b 0x19f4112852385ae 0x14c630782259082 0x14540ca82d30d96)) (q (w 0x145650187351e82 0x14e60b581650099 0x8241ea82e70aa2 0x1e0c2b78b83013e) (w 0x1ce422787090e76 0x3e40eb819d0e66 0xc2c18687a5003a 0x1a6467982eb1cca))) (q (q (w 0x6fc29882d2803b 0x7628a8e15003a 0x67650187350a3d 0x75e44780d7113d) (w 0x21040eb81af10d9 0x75c044886c889f 0x740ce862d1082 0x3dc23188688113)) (q (w 0xd0c732830d119e 0xbac70a844f0c1e 0x148a00ec01d0112 0x89455f8841139a) (w 0x9fc316893105a6 0x2374365401d803a 0x2a44af808a8113 0xba449089851c2e)))))) (q (q (q (q (q (w 0x75e4bc89c0833b 0x89677e8b830c79 0x9fe72785790c79 0x152c2bf865709d9) (w 0xfa41dd827f0c5e 0x1b0c6a482bf044a 0x1d543a887810c2e 0x2e3c31a427f8e8e)) (q (w 0xfc0b8827f0792 0x2ddc4da818114e6 0x280c04e8f410e52 0x75c1bf87510e9e) (w 0x67408180ff01f2 0xffc179427f85d2 0x3bf4112857f057e 0x1d1c3aa87510e3a))) (q (q (w 0xe0e1c189668687 0x1dac18686590686 0xc321a1c7471e82 0x9fc1a182eb107a) (w 0x302227c617003a 0x18c1e484050086 0x89415f81b905e6 0x1d543a8871d1706)) (q (w 0x1bd43b583830e8e 0x2192021c74f0e8e 0x132013c873004e 0x13610483d5013e) (w 0x1cfc3c38a070e16 0x132031c7910eb6 0x136384873b0f06 0xafc3aa8753126a)))) (q (q (q (w 0x18c22485df0c7a 0x3524052816b02ca 0x113c07f80f90206 0x18e00e827f0c2e) (w 0x16c4be802707c5 0x289c33e86830b76 0x13f4173856b1082 0x1dda013c0110d02)) (q (w 0x15fc1dd8c1b009a 0x5ac0b2862f0cae 0x9c2a8854d09da 0x259c6a483730696) (w 0x1a64169806307d2 0x3fc07c804305d6 0x183c30b844f0206 0x9e00e827f0c5a))) (q (q (w 0x19541758cf30685 0x1a64362404d861a 0x13407c80ff0086 0xd3431a4043837e) (w 0x110c2168cf31a92 0x7413f80270086 0x2e42bd8406804f 0x1e3c226863d0cba)) (q (w 0x10e3a7871d1dfa 0x13631786310185 0x23c1dd86570afe 0x1b0c02183e909da) (w 0x1c143a887810c2e 0x3bf427440438e9e 0x10a202dcb8d0e3a 0x10c025805b088e))))) (q (q (q (q (w 0x11401f81710386 0x26d4287818114e6 0x1ecc394872f16ee 0x1d3c501809d1e82) (w 0x3e40eb837f0ea2 0xba40ce810301fe 0xf601e81728087 0x5b2022c579061d)) (q (w 0xb84441403d807a 0x7402188d28097 0xd6443b4027804e 0x1d941b7830c8087) (w 0x3fc44b3878d0caa 0x2e0a02dc253085a 0x195434b830d0ff6 0x16c141863b0d8a))) (q (q (w 0x16e30c864b04a6 0x1e1c1ea85390149 0x40c1f68791020e 0xa0c31d8443171a) (w 0x16c7b382870516 0x186404486190c96 0x76429801d004e 0x5b40b9803d00e1)) (q (w 0x16e0d7886a804f 0x219442080330fcd 0x1a5c5c1403390e6 0x1f8c225884280c7) (w 0x1c6513821310a2 0x14cc22582c715dd 0x21d4422888d0fd6 0x183c43680710066)))) (q (q (q (w 0x1b14031855280e3 0x40c0388f1b0ea2 0x1bdc4fc802701ee 0x4c37385370e02) (w 0x18b434085490376 0x276a031c011072a 0x2102038c37b01da 0x13b43c6405b80b6)) (q (w 0xa7431e850f089a 0x374361865d008a 0xaf47ab82ed01c2 0x1bdc38080270282) (w 0x16c01e816d0c2e 0x21a2044c60f10da 0x2194047c84104d6 0xc4204fc8cf10ce))) (q (q (w 0x1b241cc839b17ca 0xedc3c684510d2e 0x16c04f82af053a 0x183c30b8089036e) (w 0x111c138405b90da 0x18ec0c185df008a 0x1a417680e10c6e 0x1c040138141057a)) (q (w 0xf40b9816d0dee 0x1c402d80970e6a 0x1d3c50187a10f66 0x11603189530ea2) (w 0x21b202dc37b03ad 0x16c0818063013e 0x11602280ff01f2 0x1b2c1cb88e31f25)))))))) (q (q (q (q (q (q (q (w 0x744aa804480b7 0x11670a8a1c803b 0x22c0ea892710b5 0x7146df80450402) (w 0x1161748921130a 0x26d40e2845f10a5 0x75c1bf8f4100c7 0x11407c80ff01ee)) (q (w 0x22600e886f10da 0x1c3b1836f00c5 0x3e404482530402 0x21bc02280f701fe) (w 0x2102003c01d10da 0x2112014c8530052 0xa4031c8570046 0x21b4008886f000e))) (q (q (w 0x1e4398865003a 0x116081804510e5 0x114242806500c5 0x21b4003801110de) (w 0x22fc4344007803a 0x216c3be888e808b 0x3544099808b020a 0x10c4648a4703ee)) (q (w 0x21cc43682e9008a 0x2174011884a8087 0x1c02580430052 0x1e00e886f0022) (w 0x28bc21b815f0135 0x4443980171082 0x21bc43688670b8a 0x1e5404040438026)))) (q (q (q (w 0x219c437887310d2 0x1e003801d0086 0x2ca00ec6550151 0x1c2528043843a) (w 0x1f405640078022 0x214c2508203033e 0x219413084770a66 0x11626c80f70206)) (q (w 0x12e42082d710a5 0x5c29787c5001d 0x361443483f505fa 0x304c1b589bb0a8a) (w 0x1f9c45a883b02be 0x97c02583631cb6 0x11451788410022 0x10c439800710da))) (q (q (w 0x38547a040078022 0x1161748a21061a 0xaec1e58beb041d 0x1f3453f8031082a) (w 0x11407b8533033e 0x1df443480b508ee 0x44003886d10a6 0xba441882fe8063)) (q (w 0xc60038031008b 0x1f340cf82cb1fb5 0x2194429853311e2 0x136407b8103008a) (w 0xc6018800704be 0x884638866f0645 0xe2c10f81a50bb2 0x1f9c022c5330c5a))))) (q (q (q (q (w 0x4401186811bba 0x12e42080d710d2 0xf84110805f041d 0x11415d819b010e) (w 0x14cc23b815f1392 0x1c340804b01ee 0xc4420802310da 0x35c43480b50022)) (q (w 0x11601888410022 0x25c400783e10889 0x5cc09680611392 0x1f9c29981bb02da) (w 0x11c119404b9056 0x1f9c0b884bb056e 0x3e42258995156e 0x36ac12b804b01ee))) (q (q (w 0x210404781bb02be 0x295c48d8d64808f 0x21ac15c8955039a 0x57c040830510de) (w 0x20ac3f3864f1082 0x19443487950206 0x114429804710ca 0x21b40088031000e)) (q (w 0xdbc6798766808b 0x1ac77b404b89fe 0xac411d84b11236 0x104a02fc1c7049e) (w 0x8c4298a6f008e 0x444bf884100be 0xc4003886d038e 0x12a003c873008a)))) (q (q (q (w 0xc4432a82eb07fe 0x40c1878a0b14b6 0x4400380428063 0x29cc4608e2c800f) (w 0x11cc3834043826e 0x65c0df40458376 0x31ec3088f7502ee 0x7fc437404785d2)) (q (w 0x8a023c853008e 0x5c023884103be 0x1c008886710a6 0x12e4688918808f) (w 0x6ca023c011008e 0x7bc31685490b32 0x184431688531082 0x17e00380471a5a))) (q (q (w 0x17c42980231081 0x4400380471a5a 0x17e00880bd10ce 0x362031c0b50021) (w 0x6fc153881d0892 0x2744186407d8c22 0xc40e681cb00fa 0x18a018c103067a)) (q (w 0xc443a407d80be 0x2a840fc801c8063 0xf9c3658473118e 0xc1c79f827b0c26) (w 0xccc01186110062 0x17c696807d0c72 0x760038011008e 0x9841d0835d0995)))))) (q (q (q (q (q (w 0x6ec532837b1ad6 0x1b9c4fc80328063 0xe542a486810c5a 0x1c00e80310376) (w 0x28e2019c4850022 0xbb40c1856d1906 0x1cfc013814100d2 0x1c0437b87890e6a)) (q (w 0x5cc01e874f1406 0x6ec4a98ba902da 0x2fac1bc800e804f 0xf623b8fa1181e) (w 0x3ef437a83090801 0xed401e886b0b1a 0x2644dd87cd0fce 0x21bc33f85330a2e))) (q (q (w 0x3fc07b84771082 0x6ec140802701f2 0x740198031094a 0x9e0088017000e) (w 0x9c0bf8abd0021 0x57c3cc8390804f 0x734031884110d6 0x1c77981bb034e)) (q (w 0x219a018c027003a 0x9c00e8031008a 0x214c3be8868803b 0x1043958b2a804f) (w 0x237421340318206 0x2452019c61d03f2 0x115420383ed0d2e 0x6dc53240478c36)))) (q (q (q (w 0x3bc430885ef008e 0x7c70b80190a1e 0x3b5c37a879f0f62 0x2f344af89531f6e) (w 0x3f4490898518f6 0x9c174837b04c2 0x369c30d83d6808f 0x1c6432c805f8816)) (q (w 0x1bdc00180010282 0x1d1c39e874f0f12 0x20cc2d2406992a6 0x1bd403ec0411856) (w 0x1a40c1865905da 0x254c3a786f30e66 0x2ef4535816e80d3 0x196417681d100fa))) (q (q (w 0xd8c0db830d0622 0x17a034c0691752 0x1d1c39e874f0f12 0x1294023806880bf) (w 0x381c432407d804e 0x1f4040c0f710d2 0x5bc01f8b2a80fb 0x1cdc02f87c30082)) (q (w 0x15b401384a512a6 0x74023807d0102 0xdf43654041800e 0x230c24740478c3a) (w 0x98452383890042 0x86081804706f6 0xc402fc73700bd 0x193c01080690ada))))) (q (q (q (q (w 0x129402380410206 0x106003801d004e 0x17e2b6895300bd 0x4403ec91910cd) (w 0x1a4018805e8103 0x1cc0818021008e 0x9c00880410102 0x21aa010c007003a)) (q (w 0x1064328841068e 0x21940208d2b1ca9 0x1060138ef310d2 0x57c0c587990d7d) (w 0x21043ca87e710d6 0x3bcc02081031056 0x25fc37a4047804e 0x7342b68f150062))) (q (q (w 0x193c537874f008e 0x9c01980410206 0x277c008807d0063 0x1c00e80210062) (w 0x3cf436240078022 0x21ca00ec61d03f2 0x1dc4354007800e 0x152431680d117ce)) (q (w 0x8616b8011002e 0x21bc5ff89490349 0x6e43f388b50042 0x92400b89e511de) (w 0xb5c4208987130a 0x21b4008869110a6 0xfc539402190ce 0x27ec04e833116ee)))) (q (q (q (w 0x1a018c9850492 0x1b841d740218042 0x152435086810c5a 0x2ffc1a940338022) (w 0xb74019886f0332 0x4cc1e483730fce 0x5c04e803b12be 0x2a7c433886d10a6)) (q (w 0x4434889871c2a 0x8407f80f7000e 0x214c1a488408043 0x86010803390ce) (w 0x26da01fc9fb0d3d 0x6543c88bf91a46 0xd4467984390526 0xfc07f869107fa))) (q (q (w 0x4152020c6051176 0x12aa023cf771bbe 0x10402388fd052a 0x241445d83fd007e) (w 0x1a4401080570c0a 0x860038265000e 0x1065d782df0751 0x844298c9510de)) (q (w 0x860038265000e 0xfb412485011319 0xfc07f8107140e 0x11cc45d83fd08ae) (w 0xc1c785860504ca 0x14242c340578d22 0x1a444c3803080bf 0x1a6019803193ca))))))) (q (q (q (q (w 0x1c0348a650065 0x28402689d880d3 0x1e4c1f584e7120a 0x82c32e81c31382) (w 0x1e5c386872f0e7e 0xc00080150032 0x385c3a8874f1406 0xba449089870062)) (q (w 0x20944fd89e50d22 0x1a444c28031003e 0x1a401080070066 0x219c014886c803f) (w 0x108448380c28053 0xb0424f86b11d3a 0x1cbc3a9865d0386 0x5400c87d50f2e))) (q (q (w 0x1d3c50186f30006 0x261c0188e170ea2 0x1a4417489851242 0x21bc01489fb13ca) (w 0x840038069003e 0x219c26088648007 0x11dc2648d56802b 0x219c43288690033)) (q (w 0xc07b81030042 0xb7c36f83ae8007 0x22ec1b9886910a6 0x1c0108c9510de) (w 0x19f417d40038006 0x214c5178841003f 0x289c00f402990da 0xc65bf8028803f)))) (q (q (q (w 0xce4298d811081 0xc407f85810051 0x3e3442940298006 0x13601988688063) (w 0x2a7c1bf87190629 0x3a9c09b859d1d1e 0x30fa034c69105d2 0x13203bca250bd2)) (q (w 0xc0148c9500d2 0xf62001c021000e 0x11c43b684a9026a 0x20b41d5402987d6) (w 0x1ec4014850d0206 0x12b41a885e30f12 0xad44c68bf9131e 0x1a664a83650d22))) (q (w 0xfcc43581e519cd 0x1f9c12f8369048e 0x20bc4e4864d1e66 0x210443285c51176) (w 0x35b4034886d10de 0xd944c6898f0806 0x3ec01100e6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,684582331289501721),(3,83571205644313),(5,2040039),(6,37781145719973126506618905),(8,983093),(9,53330676473881),(10,1085491211026464832),(11,7933054781343073214504),(12,123709488275604),(14,6912598057),(15,127006546518056),(16,684600473231360025),(17,106115153993840),(19,16979329088),(20,1468229559723417625),(21,869292044929081479),(22,14765211781),(23,12953264180),(24,16175079488),(25,123702574841910),(26,1013427026428895377),(28,7231862348606625349765),(30,4990039805535267456068700683272338),(31,37781293329955063427612692),(32,132504104181800),(33,3209981195944777162772),(34,3579060199204919255065),(35,4612122915425300455445),(37,139096543404119),(38,61579094130742),(43,4612149942521159917593),(44,15436062833),(45,9335043355344844103741),(46,16711131249),(47,1837537373954220110),(49,118211727859765),(50,7933054781343073476661),(52,309519165517915893056466649113),(55,20771459333908819869865572055300554793),(56,252559415198856353473469186088),(57,8120885333),(58,8486065285989000814678),(59,563017030543646797),(60,84122438541352),(61,84122707042437),(62,2535553769241902717552527008800789),(63,84121834528808),(65,74356907868097579228127284),(66,53332153114649),(70,1013430327178879126),(72,463918594066161686),(82,4575229428927484772384),(83,8043717261626612711559),(88,1819489987142688800),(89,1035945570361876582),(91,2398324456701556834308),(93,9335137987017682960534),(94,139102516093015),(95,5476443726140886613743508215889926),(98,16979255381),(99,959372835381493905),(100,123709488275510),(101,72543813984835240933236776),(102,100609676443681),(104,309519165702428367590812663852),(105,139104395730984),(109,33853944789827131569438764),(113,140754200231990),(114,1139547059529613432),(115,76473450434700800018809047),(116,123709555384467),(117,122406875367138913148878854),(119,1085494519158989007),(120,16949685432359187976228232936479203349),(125,1824004580007124998),(132,168794012184966480344120688314136335106054),(133,132504104657049),(135,9445746395516713492633),(136,1157564208629350464),(137,14765154356),(138,309519165702374333741468598316),(139,309501634506904309066553769988),(141,4612194981816908390486),(143,84122639835188),(144,9298113859840010592280),(145,16711024704),(146,10000310324),(147,4612073363733161091096),(148,4612194986215491715130),(149,123627312153226566145671193),(156,8191219159922933678222),(157,67102467398623819258314894),(158,16980287540),(161,118757524668456),(162,100615582834820),(163,118761685458984),(164,1085491219684401305),(167,68725584338970),(171,14429642884),(176,968374534258720808),(179,14228095063),(180,9187298272015702220854),(191,14363033724),(196,37783027504065619404734508),(198,562985141686157356),(199,136903627317395),(201,1107986125325435030),(208,14363033721),(209,120960574341252),(210,120960574431366),(212,131949784768604),(216,972861642219077777),(218,1139547611433148456),(224,65289853135177458309832745),(233,12952993904),(237,95118829191208),(238,17181450280),(240,90718635196456),(241,125905154768936),(243,95118829854772),(244,125905692565556),(245,1121528813467656345),(246,125905155432500),(248,1026915284114505769),(249,125906028175412),(255,139104395894977),(258,8855405545856218964021),(259,11946467380),(262,14295408692),(263,1040453574143393927),(264,96218475716648),(266,7932780029327392014376),(267,136897519943767),(268,127004801294376),(273,819750800901324841),(275,140750441808047),(276,1080992019110461481),(277,549501280100622344),(279,532539),(280,968387732090044561),(283,70124560519167615516966952),(286,97317987590184),(287,67077793480751),(288,128104984256552),(289,792724804889280552),(290,1044931881714614312),(292,1783494176009527342),(293,1044931881714384936),(294,1044931881580167208),(296,20771459301727517779307730661254832149),(298,220455974060076),(300,106115154362503),(301,614085967227612881314546647188),(304,35737819324461),(306,563003284097769497),(308,74357793388417197140197542),(310,19042611039491840274481158),(311,68727664771117),(314,8449622218285445210325),(316,309504657079761810266274299910),(318,69823915254531130474790952),(322,563009331411722260),(327,626470506440724837014913581108),(328,100059585093652),(331,9076834034239614951571),(332,76473745650163271981342761),(333,15101239449),(335,1139528367697559616),(338,139104932601949),(340,139104932601872),(341,123709488275508),(345,8449599695888791519366),(346,68723839303727),(353,391835709717291015),(354,106114751782952),(356,982941922646356913473246666773),(358,2292184663154737345834118323560492),(359,56631627276335),(360,106114751766568),(362,563003284970283025),(365,5132046385739697410853281790525572),(367,132504104607784),(369,117110270533672),(370,8855234388183684874281),(371,53882311630898),(375,152464945163502311546574480529446278602776),(377,508960090381033489),(378,12282388532),(379,12550823988),(380,12013690932),(384,16710631448),(385,1085494519158644788),(387,56630687506439),(393,11946721332),(395,97867541938228),(396,100616924201000),(397,11007066164),(399,68727060865116),(400,69521536653585026550800447),(403,140212952265871653763376019686322193367064),(404,37782031181704163055829013),(405,2029380561430840123417),(407,1842040971433844782),(408,2535437389880744603344391999913988),(409,963870384137904182),(410,104465886920854),(418,33539064520726),(423,508963386433019926),(424,563017031214342189),(426,4612100384781706362926),(427,140754200363191),(429,16577446075),(436,68726255165485),(437,1013428125940678801),(438,9076870067984168173734),(440,1112507315729367080),(442,4611978782643293855769),(450,1013428127551135879),(451,869292044929081486),(454,8486515702584237539391),(455,896272954856759337),(457,8486502191233922162729),(462,27808467073957205939494936),(469,16617074100696583481937785751116873732),(472,9445872500154771898583),(478,97926681120450758465191940),(480,563000535318700052),(481,72846340952475784269037701),(486,132504104714385),(488,68726389661775),(489,16980295765),(494,4612118413475276505148),(499,7584145499),(502,224306412503116),(503,1121500773102043188),(504,309521885637853974523158036512),(508,7896071222853985009728),(509,84122706968597),(510,68727664812109),(516,67102467358088672692019335),(518,9298276037813631197224),(520,76473450452709699157786676),(523,7969849224387309518994),(524,1139534415212847257),(525,9150666047628761866280),(527,689133216293077032),(529,37783064393050166793789465),(530,1153060607929024727),(533,1130522268155822230),(534,7583948862),(535,9076843046387410673871),(536,76473007717344430653481012),(537,12282011700),(538,626470203950965967929195143208),(541,56630687809575),(542,14295531572),(553,1139540462594072628),(557,136904298733608),(560,15101239320),(562,74357830277400644479778856),(565,47833118335001),(566,982955220793479184595938246662),(569,5838675987),(570,106115355779112),(572,69823399006939383589814312),(574,4611974280693001076780),(576,2535538911240536488067275751071752),(577,7121280979299557638160),(579,684615321202122776),(580,139104395993303),(581,562985691106353184),(582,8486470664381356843061),(585,981903480318443653),(586,47834460594231),(587,9298127403626053509173),(588,8412152194057900466201),(595,76473708756679523212951744),(601,12282019892),(602,1783492530165039182),(603,3173222820734921252885),(606,11610923060),(607,72846304058985988051345449),(609,3099219650765100589062),(610,79169199677481),(611,37782474043189465130164277),(623,9076766462650870865972),(629,999917327528108167),(631,283760315320401964),(632,1139543212245393585),(633,8275532637153721468358926623408172),(634,215419098289421144135301373970),(635,12282134580),(636,9298267022916855414939),(637,563005482315669545),(648,12282265652),(649,101553901355201108239810625),(652,118757524668432),(653,309510701893336331348498186265),(654,972894627769270406),(656,118761685901447),(658,118210453495986),(660,9445872508951267573975),(669,4612122917074501034037),(675,1153060604707446836),(679,15369027636),(682,1107986125392363572),(683,15235055668),(684,9335083949869669654580),(687,1139529467276443700),(691,14429610036),(697,2398355985748178935849),(706,55529901105197),(708,454910295165779973),(709,990910129817288756),(710,463926289104052231),(713,12550701108),(714,8707894651364148551732),(715,71335183677927803335647284),(727,1026941675615436852),(728,74357719601440902302326991),(730,118210453495860),(732,454893802491289620),(735,9445872497402301284404),(736,128108608659496),(737,14295646260),(738,132506789404712),(739,53332153114656),(741,132506789388328),(742,136904835899432),(743,136905372803112),(746,563017027993190445),(748,1117024664621449257),(754,125906363719732),(755,67103352950434544265363508),(760,7895855035226115022873),(762,120958225522740),(765,69219120722232883017269396),(766,8523395679932774555780),(770,1024047),(772,125906027847732),(773,508962289740341333),(774,1040450275608486041),(778,508963389318815791),(788,1080994217461973117),(793,106115154362521),(794,279807697290302658488111005712),(796,963886881375723584),(799,972861641883426868),(801,16577232948),(825,9335183005420361007156),(826,12282175540),(837,1008925627905638425),(838,1121528813736173784),(841,10268876852),(845,1040435979809398836),(854,1026875694917255192),(855,10000318516),(857,76171514195252466318254177),(858,69821627984390967299317800),(860,64078381538763922316124201),(871,1204276),(875,125906362728488),(877,1958013),(884,12953510064),(885,8302025743849005637831),(890,222652312633348),(891,3318039),(892,14362312789),(893,68726255427661),(894,136904768675993),(902,3318031),(903,5838921747),(904,130299712036944),(905,3099287203109908037636),(906,1121531563320549589),(911,3350807),(912,8818584112559428124822),(914,563017030409134125),(918,563003285909700633),(920,3350817),(922,3252517),(929,11007107124),(930,125904349462568),(932,14646976032994075500562),(935,222105241501740),(936,224854020571180),(939,15101305038),(940,2535581003922877761965156278419502),(941,216060075294796),(942,16845537332),(944,1031430430359216180),(950,6107619350),(951,8892375604550803234868),(952,37783433305409793953341494),(953,117111746887825),(957,3252549),(958,16980385985),(959,3318085),(963,3252551),(968,217709342736460),(970,16980353120),(971,224307217989731),(973,463926289976598566),(974,11006951476),(975,3318097),(979,549501283858915383),(980,116009483796532),(982,22542538678277),(984,3318109),(986,14942277077601376845828),(989,18135842856281024290144260),(991,123709488275639),(992,136896043286552),(1000,3209981193195998093317),(1001,990910679573217332),(1003,140754468700371),(1004,1787975784867209222),(1005,137451907014708),(1007,100612898086999),(1008,50583239294995),(1012,1121528813467713751),(1033,139104932602046),(1034,12027786099448148049998),(1035,68726725288027),(1040,116556286443604),(1041,123709353918617),(1046,46733271146501),(1047,1002760449472315026431040233493),(1048,238718270792998917),(1051,855784543575113768),(1093,1013427024415604872),(1110,123709488152729),(1111,139105000063189),(1112,14228070487),(1113,84122438606985),(1114,1040449721154461736),(1116,1013427024415465512),(1117,1024062),(1121,679998),(1122,508942495711961105),(1125,68725986926624),(1126,136903760986196),(1128,8322211925),(1131,250093509938992619872183500836),(1132,34155954874798553921396768),(1133,247720521641435143),(1135,5838888982),(1138,34088551882774),(1140,127005874642984),(1141,10268893316),(1144,12953575596),(1145,4612194980714175078420),(1146,689131016531509288),(1148,119307280253024),(1149,119305065463832),(1150,33854018585810625662386222),(1151,119307280056404),(1152,119307280056406),(1154,1024110),(1156,463926290647785513),(1157,1108009217821393049),(1160,8389509182),(1161,118757524684945),(1162,8187813943),(1163,8389140535),(1165,216195324518277127),(1166,2535603291679657116643798167175212),(1168,30240126828564),(1169,35737819283488),(1170,8389533775),(1171,16980517057),(1172,9150274193224595308596),(1173,1153060609002873052),(1174,140754200232119),(1175,11946631220),(1177,16643711061),(1180,990910125790363688),(1183,508960088569397265),(1185,7584145470),(1188,14832804046),(1190,15089679859869974413318),(1191,65289853135170858824146985),(1193,35738087759892),(1194,7583834159),(1195,120956010930228),(1199,34088551882759),(1200,70126146885084519554785332),(1201,139101174456372),(1202,1108005919353659542),(1203,745534),(1209,16980353230),(1210,74357424381469331945603206),(1213,9445872513900076630188),(1217,35738154885152),(1220,117108257235078),(1222,8389361724),(1223,8389492796),(1225,35737819299878),(1227,118757524570245),(1228,80274080735272),(1229,8486502191785355755670),(1231,954846692007141400),(1232,56629211357225),(1234,963886880704634934),(1235,2535578529251208416403032958664724),(1237,1139547611097374772),(1242,32989040255012),(1243,68723436593188),(1244,9076770979996406718599),(1245,16980336855),(1247,1567320846489067599),(1249,972894627769270312),(1250,118757524684840),(1251,1040435979809603719),(1252,14295687315),(1253,2056254),(1260,8389492828),(1261,35737819324454),(1262,54431530385428),(1264,8892371075659052679208),(1266,68723033874452),(1267,8855464076159572877366),(1269,508942495712092192),(1270,47833453879321),(1271,4612194980714175127593),(1272,309511305987302251089151295506),(1273,1085488469428805780),(1274,6752071343057886617641),(1275,391851654649405462),(1277,68723436593172),(1278,20771479616322655425964912011175411718),(1279,1044962112981942327),(1280,70126147164337935236415580),(1281,217707194990636),(1283,218254266122244),(1284,140750441799847),(1286,792728651904901160),(1287,74357830281905344559308966),(1289,68726389481519),(1290,4612149938672131063852),(1291,7305658334849832984711),(1292,436871705521209361),(1294,37479061852533957752897556),(1296,30240126918697),(1297,8892402627796626964589),(1298,68727664648261),(1299,127005875298344),(1302,41211057896759131286836115241543286916),(1309,127008962437172),(1310,8560320691075139412020),(1315,382836208453320729),(1318,936843841323016334),(1319,9335083922380335226932),(1320,549493036313665555),(1324,13826097307),(1326,819690320177823768),(1329,132504104681649),(1332,1062946280693858449),(1334,562980193548214313),(1336,1031445275377049733),(1340,508967787298168864),(1341,554662125221656728397125492789),(1343,14765695123),(1347,1031445275444158597),(1351,33854018585804027250196524),(1355,14698586260),(1358,382836208453361669),(1359,68723168157741),(1365,9445602229194433814629),(1368,139103321620620),(1371,79167588868105),(1372,60480052568102),(1376,4095641104608263618604),(1403,8818557098110100308175),(1404,463918594066292761),(1405,140750441865361),(1410,1080990368634101844),(1412,11946590260),(1416,8892371100950437871782),(1418,3726535061606871801861),(1419,1117010369560707136),(1427,122105234316143551899140102),(1429,56631627399206),(1432,131951059410985),(1433,62129319632937),(1434,1040453574210543748),(1439,972868239490187410),(1440,136904298405940),(1448,4612194980714644938793),(1452,1085491219684565185),(1454,508942496047636512),(1455,62129320009773),(1457,8523368657785120546951),(1458,67076719501344),(1461,382843355748802580),(1466,106115355779217),(1468,12953452607),(1470,508963389520142377),(1478,901211),(1481,139104060407987),(1482,1153045214564819141),(1483,508929300431577105),(1485,391843407506776071),(1486,401455),(1490,4132476041012858945552),(1493,68723839295520),(1494,1819489987478298665),(1495,1564797),(1496,4575067281746565644332),(1499,6494006100305684603015),(1500,454889953395154949),(1503,495452588222111785),(1509,562985690569449504),(1511,118209782268051),(1513,3691388975),(1514,4501460462632102674469),(1520,14967038156),(1524,132503634845841),(1525,1031446924644491461),(1529,1040450275608510599),(1532,68727060865084),(1535,1085494518219399313),(1536,2361457992901419450412),(1538,140750441865392),(1541,68725651234869),(1545,12819292332),(1546,436884901674164241),(1548,1139540462862188716),(1550,131957436039359),(1551,1153054008711561361),(1552,19042574141505591390339090),(1553,463909248888660009),(1555,9999646744),(1557,56631425687559),(1558,68725651284027),(1560,382828510462550021),(1561,59380540940324),(1564,74357424381469331744276617),(1566,1153060609002873019),(1569,1459212463857246217),(1571,55531578957860),(1572,2515249074903823188992562502352900),(1573,968378385771675814),(1575,16911966263),(1578,463926291654434857),(1579,14832083052),(1580,70126220933327874010955926),(1581,68726255534125),(1590,131957436063918),(1597,56628540227631),(1600,56631426162767),(1604,563017030878896181),(1607,4575067280097298202668),(1608,33853944789819433645621292),(1610,8389533799),(1616,8523251546600273756292),(1618,18611443538545919200692885383549403177),(1629,117106310848599),(1632,508966138030718993),(1637,14831853600),(1638,118757524668551),(1639,118761685459092),(1640,37480242588286357860892692),(1642,1139548160047939757),(1647,25389360857959355314749446),(1657,8188207183),(1659,990910679707459780),(1660,106115624288401),(1665,1026937271394009175),(1667,8412260288147887759415),(1670,4612194980714980483113),(1672,563003285440184340),(1673,9076870068535266394247),(1678,8523368657784918974599),(1679,16711688304),(1682,990910675546194053),(1684,9076770979996205965462),(1690,9076798002144061571207),(1694,1139542655241158743),(1695,609139043437913678975786860679),(1698,9335137996365948010660),(1700,62128916733969),(1702,139102651064473),(1703,12953452716),(1705,999912929481638023),(1706,1130525566757953671),(1708,8892344075504718643405),(1709,68727060881470),(1714,30829748465705265861550086),(1716,1080932088410931287),(1717,35737819324438),(1723,549493036447866899),(1724,88255274414892394825711620),(1725,1035945576267456614),(1726,140754468642868),(1736,139105000063069),(1742,14295687220),(1754,972861642084778119),(1756,62129319714871),(1766,252566971723193293342576549927),(1773,563017030140862524),(1774,436871705521192977),(1779,136904768684215),(1783,75264192569184845861150872),(1790,53332488495129),(1794,1139547611097506004),(1798,139104396026081),(1799,127008694263961),(1800,83572547723273),(1801,9445872508401713119380),(1802,483383),(1805,47834460512281),(1806,140754468872417),(1808,9224480048822248685746),(1814,391843405828882440),(1817,105011749986407),(1822,47832447107097),(1827,8412688192241069621380),(1829,139105000063201),(1833,7583981647),(1838,84023517582450822507331602),(1840,279804977871408416812245041188),(1843,123709689569425),(1853,105560700411959),(1859,139104932864215),(1868,968389931113570457),(1874,1067476821644869837),(1875,391847256133115929),(1879,463904850171043881),(1882,37783101318059662709833774),(1891,436884901674221593),(1892,4161200166),(1899,1842007985816510510),(1905,68726725238869),(1908,53331615809553),(1912,7382507575),(1913,463906499438485545),(1917,118761551241366),(1924,91818415226921),(1925,8188125263),(1928,382819713698390024),(1930,454917444138770437),(1935,563017030879060045),(1939,508942496182009897),(1941,68726724976693),(1943,4575224926977527496773),(1945,222105711403052),(1950,67627347927078),(1958,68726725025851),(1960,391835709247488007),(1963,508942496181723153),(1965,9482765964655509372982),(1973,12885925943),(1977,4501469474229873811500),(1978,7382458423),(1979,8389255239),(1980,68725315878991),(1983,15089684372816524361732),(1984,62128917176352),(1990,16175079617),(1993,139104060407918),(1997,35737282355232),(2000,1031444175731146949),(2011,1819489987679658030),(2018,563012082606833700),(2024,9335178527112722858190),(2041,37782363340203724858834988),(2058,689133216293077137),(2090,53332153065504)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2695898 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2c3d980290a19 0x1f44a989e50ea2 0x263c20182b500e6 0xc0088365131a) (w 0x3cca03ec0070042 0x1db445d81650916 0x100c1e883dd105e 0x1cc1b2898d131e)) (q (w 0xc1c3dd40818022 0x27941888c9103aa 0x263c2018a1312a6 0x1a40408365131a) (w 0x1c001802100fa 0x219c00c886480d3 0x21a4034810301ee 0xad41d540198042))) (q (q (w 0xa145b583110afa 0x1f61b2882d13ca 0x219c43287bf0521 0x64034807d06ca) (w 0x8443480070006 0x219c1ba80c88007 0x34d433d80588033 0x2a1c13a80e9001e)) (q (w 0x149c43781c110d6 0x132423b8019002a 0x1c001848510ce 0x269c4928ff2802b) (w 0x254c18882b5039a 0x40c1e0850b13ca 0xb24124401986ca 0xcc4116832a8043)))) (q (q (q (w 0x11f430c890480b3 0x27ec4f2804d00d3 0x288402c8a46809b 0x13408189e5153a) (w 0x5443281030032 0x5600380030a92 0x664fd89e500d1 0xd445a889ef01a1)) (q (w 0x3854010404d8d22 0x164490400d801a 0xba44188a9f1442 0xda44db847c8043) (w 0xfa02cc1cd09f6 0x744a485fb01ee 0xe4c2a285431176 0x16443584bf10da))) (q (q (w 0x214c420838b10de 0x27f401d82b2803b 0x302c79584fd0a02 0x1a44679835108fa) (w 0x2adc06383ae8077 0x21ac07c803b0456 0x18b402680190dc2 0x57c1c589c9003a)) (q (w 0x1a4435086811082 0x21a4132885310ce 0x3401040198022 0x18a006ca21153e) (w 0x219c434800d0032 0x560018007002a 0x11b200cc36504f1 0x1e5c6bb86f500d6))))) (q (q (q (q (w 0x1d3c3a88a031ab6 0x3d4400c89fb007e 0x76302869106a2 0x667a889e50031) (w 0x196c3b68f7907b9 0x86058806f02ca 0x63200ec8f30039 0xd446868b5106c2)) (q (w 0x5ac240403b8d22 0x3de2026c36516ba 0x3c417340599ca6 0x3cac26385e307ce) (w 0x1cc2a482eb1816 0xca034c01100b2 0x8200cc0430032 0xad41288403105e))) (q (q (w 0x1a441b2898d1912 0x152443780190062 0xc00a801100e6 0x10c00e4019800e) (w 0xec034818c803b 0x1524026869106a2 0x4dc13681168043 0x841748ea71736)) (q (w 0x6400e80ff01f2 0x660038003002a 0x12d447e87870051 0x241402b804707fa) (w 0x301200ec6910c0a 0x1b841a087e716ea 0x18b41a8847d1a92 0x214c420803f003a)))) (q (q (q (w 0x1814022800d1176 0x1a4400a801910d2 0x1c35080110d02 0xa6c001c8010006) (w 0x219c7078002800f 0x265a006c86910da 0xc4e2814500fe 0x660a68002802b)) (q (w 0x106a00ec1470005 0x8631680110d02 0x21a2014ca270c65 0x270c0014033800e) (w 0x1cc01988648077 0xea01fc011001a 0x211201dc8b911d6 0x5ea021c00305c6))) (q (q (w 0x2104022c15308f2 0x133423b8d1d1312 0x112021c0030086 0x1162668b631312) (w 0x10e02188e91081 0x58c18584c30619 0xa2436540478006 0x257c023835d00e2)) (q (w 0x166447282611326 0x10c1bd82e9090a 0x76266801c8087 0xea41d682df0dc1) (w 0x152434088bb06e6 0x2de44ff40478022 0x77437085c505be 0x2f401f85490d02)))))) (q (q (q (q (q (w 0x166402188530022 0x134474883e809b 0x103402080578086 0x4405e85490d02) (w 0x15e02b8599007e 0x13402b88e910a1 0x214a026c011017a 0x10bc51140578086)) (q (w 0x13f44a489d90c42 0x3d4332866f14fe 0x1e4475847b030a 0x47416f85c500fe) (w 0x1ad412540698006 0xb7c2e2800300d2 0x44340840d00ae 0x1a842cc803f0a92))) (q (q (w 0x74446406980ae 0x1a4026800301a6 0x61420f405780ae 0x10d40cd800311d6) (w 0x1a4026888d0a66 0xc00e8003023a 0x11441f405780ae 0xa4422404590ae)) (q (w 0x10c0268057008a 0x76001801d0006 0x27140a1811911d5 0x1a0426e80298006) (w 0x166401f85490022 0x166401f8017003a 0xa00ec011003a 0x245c420403f85c6)))) (q (q (q (w 0x2f443988530087 0x135c01d40458022 0x4405e804710d2 0x2f44398003008a) (w 0x22c4433803f0022 0x10ec764403b8022 0xee01d8866807f 0x116266814d1df5)) (q (w 0x13601d80478006 0x13400880170075 0x21f43698424802f 0xc43b84d11b72) (w 0xe744df8cd080af 0x1ec42378a510d2e 0x15b42c48b270dea 0x21cc02b84b7064e))) (q (q (w 0xba41bd8c7b12be 0x34026800302c6 0x15e01d84a5002e 0x250c7ad83b1021d) (w 0x53429f899b06e6 0x15c428884709a2 0x5c006801d0006 0x1afa02bc03b094a)) (q (w 0x110442f8d550e22 0x1bac2b080e707ca 0x266c1b9839d09fa 0x1344456814d0a7e) (w 0x215441f885910c6 0x74001816300ae 0x129400b800d009a 0xc8445d404d8076))))) (q (q (q (q (w 0x211c4c684d109fa 0xc0b1812706ca 0x214c01d84a5003a 0xa5a026c04d002e) (w 0xdc403c853517c2 0x287407b83fb1272 0x225c1ca803b003a 0x224c3088f750006)) (q (w 0x134444b801901a6 0xba463d80030052 0x3601d84a5001a 0x134401080411125) (w 0xec001800d0052 0xa2006c04d002e 0x3400b884709a2 0x52006c03b0006))) (q (q (w 0x5c001800d1202 0x2152006c03b094a 0x215200ac8430d72 0x123403288431de6) (w 0x11c00bc011001a 0x11dc68e851c8033 0x64001814d0006 0x540a689128033)) (q (w 0x34001801900ca 0xb9c79740198022 0x1f843cb848f137e 0x1f6405b85b908de) (w 0x280c43b87b3153a 0x15cc1ae8a7b1dae 0x3bcc1bd812703f6 0xba413089db1442)))) (q (q (q (w 0xc0b1884710b2 0x285a00ec00d094a 0x397406a800f07c2 0x7d42b98fb70dee) (w 0x28841bd814d00f6 0x215400a82e913b6 0x133403280171086 0xc0b1801d0032)) (q (w 0x5600884a5001a 0x25d44dc811d1b69 0x5e001867f02a6 0x25944e48493001d) (w 0x11dc694801716c6 0x5433f800302a6 0x18a00ac86900c6 0x540018017899a))) (q (q (w 0x129400180151202 0x542688cce802b 0x117437140198006 0x1bac2b1856107ea) (w 0x22b426880110d02 0x3a94725853f0006 0x2346aa83f50a56 0x3c1c281510a7e)) (q (w 0x134400c810d0232 0x3200ac003002a 0x7fc43940199666 0xe34757401d802a) (w 0x3424b88a5112e 0x2ea010c003029a 0x534014ceaf06e6 0x3400e80210006))))))) (q (q (q (q (q (q (w 0x1234448403b802a 0x7401084190076 0x225a00ec0150006 0xc26684d1092e) (w 0x34014848c8043 0xee00a8003029a 0x8401d80291121 0x53400e84d1099a)) (q (w 0x7600680150006 0xfd44ec83f71921 0x1d442a2854300be 0x3c2c1b9837f1336) (w 0x28845368eaf1212 0xc0a68691001a 0x315a014c86d0043 0x3e841fb849b1922))) (q (q (w 0x15142a18be1111e 0xdcc1bf899b0a7e 0x28845368eaf1212 0x11dc001814d001a) (w 0x2d64448403b8052 0x18b400a80290076 0x106010848c8053 0x241443b83f709e5)) (q (w 0x266c3a8853f17c2 0x3abc484837306fe 0x5340068a2114da 0x52444840478006) (w 0xc0148041008e 0x2402014c62d002a 0xa4266804180c6 0x7600e84a50006)))) (q (q (q (w 0x81429783bf19ed 0x15142a1889307ea 0x226c454899b0832 0x3abc484801906e6) (w 0x54001814d001a 0x22446a6848c8053 0xc01488a50832 0x11a00ec01d002a)) (q (w 0x21b400c80210076 0x12940204019803a 0x210400c8003099a 0x124c4a481a28033) (w 0x34740a689651a52 0x19ec00184cd08ee 0x383c43480630032 0x105a00cc0030032))) (q (q (w 0x54c29282fd002e 0x6400a838b0006 0xe2c74c890b10d2 0xc00c867f002a) (w 0x541fc8010802b 0x1fac53f88b2802f 0xc00880bd0a66 0x4740ba8873002a)) (q (w 0xc6b58c15025a 0xccc2428017001a 0x3bea00cc011002a 0x135c0018d6b025a) (w 0xc00b801910d2 0x4400a8333090a 0x26d40848920802f 0x2e6c70a870f09ea))))) (q (q (q (q (w 0x2884174800302c6 0x12141ca8867001a 0x4400a8333002a 0x253402f4017802e) (w 0x237c2548f790092 0x4a4037865b05da 0x263c1fe83770a02 0x1a4445d8905131a)) (q (w 0x3400181630c0a 0xca44fd401986ca 0x219a00ec00302c6 0x3ddc29d4015802a) (w 0x1eb4192876d095e 0x1c3c50189f1140e 0x29b451088bb003a 0x5400682e91736))) (q (q (w 0x210400b8033090a 0x764588014802f 0x2bea00bc011002e 0x1dcc1fa40218dc2) (w 0x32ec00a4029952e 0x6443440338022 0xcc00a8017063a 0xdcc262839e8033)) (q (w 0x19c44458051067e 0x51400780350cc6 0x149c07483c5093a 0x3400b811d1046) (w 0x6426b803306ca 0x135c4a7886b0006 0x64019800d0006 0x214c085886e8033)))) (q (q (q (w 0xce00c8003002e 0x52c3198f0902e9 0x3400b88531662 0x643168003023a) (w 0x1a0401088528007 0x4400a80bd002e 0x6401980030c5a 0x740084003800e)) (q (w 0x27cc1d740038006 0x4f443940078a4e 0x1ea42af400d8006 0x4f2008c003041a) (w 0xc6be40158006 0xe540888d7c802f 0xc22940198006 0x8600189aa803b))) (q (q (w 0xdec019c8bb0019 0xee0018744806b 0x10f2020cf6b0019 0xe3a023c00303c6) (w 0x354a024c99b06e6 0x17ec5f5800f0972 0x162c538803d093a 0xdcc1c0835509fa)) (q (w 0x2a5c2b38477001a 0x200201ec003041a 0x15e001804d805e 0xc36f820d000d) (w 0x61c6608482800f 0xebc0cd8eb50546 0xd5410684fd0a02 0x33cc3708e1506e6)))))) (q (q (q (q (q (w 0x1a842a488bb0c0a 0xbc40683950d22 0x15c020405f8006 0x18e001843c8083) (w 0x19609b80910845 0xc43482ab10cd 0x219c01e803280d3 0x189c12e4033806a)) (q (w 0x61c1ef8093087e 0x67c2a084590156 0x149c014819b034a 0x1a014c003041a) (w 0x108c181886911e2 0x34437885310da 0x373201ec00315f2 0x1a444f68e3d07fa))) (q (q (w 0x38b4239871280df 0x2cc455b81fb0fa2 0x21b443480291c7a 0x164037862d090a) (w 0x2be409b876d007a 0xd40238003001a 0x337a014c0410066 0xc6ce40338006)) (q (w 0xa60148840806b 0xf600182ab1089 0x1f4a014c0350051 0xcb2020c0030a4e) (w 0x165a023c13703fa 0x351433380031b22 0x25844ec40598bee 0x78c2ab8d4480e3)))) (q (q (q (w 0x1c203cc0030b96 0xa401d88030242 0x1e443985cb03c6 0x1c842d8407b8006) (w 0x25cc2b885c10cf6 0x272c6dc86bd1016 0xe54373880d042a 0x1f600187fd06f6)) (q (w 0x48413e8d5b1015 0x20341bd807d10e6 0x1c203ec7fd1006 0xc3a140718006) (w 0x1ec01d807c80ff 0xc2a4802910ce 0x1f6014886480f7 0xf5c09f871f0f15))) (q (q (w 0x186c2cd82f11856 0x2efc6118993065a 0x4052040c37b03fa 0x21e00186930d9e) (w 0x27644888c2d0251 0x21c3f340898a0e 0x1ec043cc15029a 0x313c350817f1002)) (q (w 0x3cf203dc8410052 0x22e30887a703fa 0x136001804d10a5 0x215a047c02f10a5) (w 0x2460018805005e 0x1ec047c003011d 0xbc430407b9002 0x245c0bf4093901e))))) (q (q (q (q (w 0xa44d284a50052 0x210a04bc07b094a 0x1254427409980e6 0x1ec014809710fe) (w 0x12940178638812f 0xa44cf80030052 0x25c049809700f6 0x78c02c407b8006)) (q (w 0x28b202cc0030b96 0x180409283f50a8a 0x129c3eb85bf0cbe 0xa42b389bb0d7a) (w 0x141c64740938006 0x2f4c2a8800304c6 0x6ec1bd89230742 0x1ec420807d012f))) (q (q (w 0x144001879c8137 0x172c16f8245049a 0x23c2028c00303c6 0xb7c1d485570ede) (w 0xc2e581e310c6 0x1f4283805980b2 0x1c402c409d8136 0x1f40f185cb013a)) (q (w 0x312202cc0030136 0x27646d8ddd1dd2 0x6aa04fc50710e5 0x183c1b982a1176e) (w 0x1f945f48f930d92 0x3c60c8ddd015e 0x159c0f480f702ae 0x215c1898b09040e)))) (q (q (q (w 0x24ac347869d0daa 0x27c2fb86bf1726 0x26c03e808509fa 0x166001805900f6) (w 0x21613784ef0d91 0x1f443986911bb6 0x214a02cc00300b2 0x1b5411340a18136)) (q (w 0x1b540f48c3d04ba 0x164050841109e2 0x16642080030052 0x1394118842b1fa1) (w 0xf841c38a4f11e2 0x28c01489bb02ba 0xc0898957001e 0x2a600189628143))) (q (q (w 0x263204ecc310139 0x27c4398691010a 0x24a042c00300fa 0x24e014829f0dce) (w 0x13c61c85f102e5 0x90c27280611332 0x152411b82110b82 0xc0f1802902c6)) (q (w 0x13e12e82c50d5e 0x19c417c82f719aa 0xc4c32180f70cd6 0x152427e80930636) (w 0xc0f180c502c6 0x1abc065800e813f 0x159c4cc84e50a42 0xbcc04987e512e6)))))))) (q (q (q (q (q (q (q (w 0x58c2a4829f10be 0x2b600181e30052 0x12441da8559009d 0x3dc33882f905ee) (w 0xc6c18986430aae 0x78c062809f015a 0x2f84516404f8006 0x18040f685670cbe)) (q (w 0x129c04986bd0fae 0xc014829f0dce 0x13fc0dc809c8127 0x2843f3409d8a0a) (w 0x274433809f90da 0x2ccc06281630a92 0x24c43784fd0d42 0x24e2a4816309fa))) (q (q (w 0xf6c0f681250bcd 0x1514272886d166a 0x2ccc429809f12e6 0x21bc17981630a92) (w 0x26c02c804f0126 0x21403d802900fa 0x1f404283d30006 0x155c500404f9082)) (q (w 0x260c1b3851a80b3 0xc02c407b8376 0x21624a830080b3 0x172437e886700fa) (w 0x24e4008841009e 0x1a4c666863f001d 0x24c437409b8006 0x27600185928127)))) (q (q (q (w 0x21ca04fca3d0635 0x28602780291c0a 0x162056c1bb0b8d 0x141c2e481e30d22) (w 0x1f403d800300fa 0x13c04980a10246 0x57401540599082 0x7b4478800f0752)) (q (w 0xae00186cf03d2 0x27a02cc05910dd 0x2cfa03dc0030052 0x63c00187430d26) (w 0x1ea049c04f09a6 0x27e00181e30b9a 0x234443380931001 0x18b4359409380fa))) (q (q (w 0x21443340a1872a 0x1a8402c804f0142 0x24e400807d0126 0x21040498301009d) (w 0x27e04f804e8127 0x24c02c81bb13d6 0xa9443940a19082 0xbcc1548872815f)) (q (w 0x33e2057c853015e 0x219c3f3802b013a 0xbcc363837310a6 0x184405785070d22) (w 0x23c2015c07d15f2 0x1b4440983b30a8e 0xac43640af8006 0x164027809f0016))))) (q (q (q (q (w 0xae42080a10126 0xbc42a8e0d189d 0x21dc00180291006 0x1a32027c0290056) (w 0xa3c0bf405989b6 0x1b4c61e825d0c46 0xc181802910e6 0x27e48b88548127)) (q (w 0x13e014804f10f9 0xc4a050c00303cd 0xc18b40b18006 0x2de00184bc816b) (w 0xc6a05cc0031611 0xc10640bb8006 0x30e001811e8183 0xbda062c00305e9))) (q (q (w 0xc0ec40c78006 0x32e00181ec8193 0x1442068c0031251 0xc1f740d38006) (w 0x35e00184f681ab 0x155206cc0030865 0xc2ab40dd8006 0x39e001856681c3)) (q (w 0x16ba074c0030e91 0xc61040ed8006 0x3d60018bb081e3 0x170a07cc0030931) (w 0xc10340fd8006 0x40e00185e481ff 0x190a082c0030c11 0xc33941078006)))) (q (q (q (w 0x42e00186748213 0x1aba086c0031af1 0xc600410f8006 0x45e00186ce8223) (w 0xaaa08cc0030965 0xc34d411d8006 0x49e00184ee823f 0x309a094c0030ec1)) (q (w 0xc2ca41338006 0x4fe0018430827b 0x28ea0a0c0030e59 0xc5a041438006) (w 0x5260018354828b 0xc0a0a8c0030f51 0xc0f941578006 0x5ae00187da82cb))) (q (q (w 0x1a4a0b7c0030b69 0xc09241778006 0x5ee0018956824b 0x78a0bfc003125d) (w 0xc01741838006 0x616001875c805f 0x782041c0030105 0xc08941878006)) (q (w 0x33600180cc8227 0x1b5a0c5c00303b5 0xc18c418d8006 0x5860018160832b) (w 0x153a0cbc0030d59 0xc52e41998006 0x68e0018464833b 0x137a0d2c0030be9)))))) (q (q (q (q (q (w 0x1fc40640038006 0x1e6439818300f2 0x201c01789a110b1 0x1e4439802b1c1a) (w 0x1df44d0885e834f 0xac03c81a71126 0x36c7a6407990e6 0x1c428585031fe6)) (q (w 0x244430e861b0baa 0x60c1bd86910aea 0x1c602780790b96 0xec03880510ffd) (w 0x1c601588688077 0x22b40a6853f0091 0xbba024c4d10b32 0x187430d89930baa))) (q (q (w 0x2c5c348837b177e 0x36e0fe868100e6 0xac47c868d10e1 0x124014802f01b6) (w 0x13c03c803b00e2 0x384415182388077 0x12636f8c1f075e 0xec400407986e6)) (q (w 0x24c436403b90de 0x2cd406583c28127 0x13440a6853f12ca 0x32e33d80ef0b7a) (w 0xec03889170125 0x36c065885c81b7 0x219c038802f0076 0x13e2065c04f00e6)))) (q (q (q (w 0x6940cd800f01e6 0x283c1f0825d018e 0x16f40ab85711622 0x16443840db8cf6) (w 0x68a02cc0cb00e2 0x282411140cb8052 0x19ec36d85b31a26 0x245c3ff80cb0dbe)) (q (w 0x203c03988050cf6 0x202c00585710b7a 0xec027809300b2 0x170403d405980e2) (w 0x34942fe407b8306 0x14b4268814d0a7e 0x1c403988890127 0x2c453804f101a))) (q (q (w 0x313c02c803b1142 0x164406802f10be 0x13e70688728077 0x3a02cc91700e2) (w 0x2c4406d83e1024a 0x36e01481a08197 0x214a077c0670219 0x218a028c05900a2)) (q (w 0x1df443940f39c1a 0x3ce02c807101e6 0x7f442980791175 0x1440b1805900e2) (w 0x32a03cc0f30076 0x39c02484fd03ea 0x55c47886a10292 0x214c43688bb0702))))) (q (q (q (q (w 0x1440b180f300f2 0xee01d807100b2 0x74c0148123162d 0xee02c803b01b6) (w 0x12642e800b162d 0x83a01dc03b10dd 0x2ec058810f0ce2 0xee01d884080a3)) (q (w 0x21cc038877d1cf5 0x1e643680598076 0xea013c02710e5 0x1664368059192a) (w 0x514438407b80f6 0x259409f40cb9002 0x53429f860d166a 0x2004480867b0ae2))) (q (q (w 0x3ce03884a50056 0x4e406781910171 0x28c0ae8671035a 0x26ec0cc8e67041e) (w 0x3cc03c40cf8a7e 0x33c3f340f390e6 0xec03888c510e6 0x1e61ca807901e6)) (q (w 0x9a067c12f1e21 0x245c015c02b00f2 0x18a409e8a5880f3 0x1d5c087800f005a) (w 0x39c2b883e107b6 0x3ce45d802a805b 0x4360fa86db0b75 0x1f9c0bd84eb001d)))) (q (q (q (w 0x39c016810d172e 0x19ec2b8814909fa 0xac01788010a7e 0x1c402c885300f6) (w 0xdcc03c803b0c5a 0x36c015c0f30702 0x4dc1a7886c805b 0x219c43880cb0016)) (q (w 0x1c401d807b005a 0x13440a3402b8056 0xae0158840805b 0x3c0ae8409014d) (w 0x26ec2968e6702f6 0xee29f80e71332 0xaa02cc18d0055 0xef2038c8010216))) (q (q (w 0x1ed437a850508de 0x3ba03cc77f01f6 0x2eb450180790e6a 0x1f402c8575055a) (w 0x99c03c8f3280f7 0xe9411c823500ce 0xddc62581f500f6 0x3e6c062857506e6)) (q (w 0xac066807d1862 0x332c35f407980b2 0x17dc01580cd1396 0x21cc038886f00f2) (w 0xddc07a407190d2 0x1c4027886e80f3 0x8d41338078809f 0xe8c1b98c4b03ea))))))) (q (q (q (q (q (q (w 0x3141d28f9b00e3 0x16415c802b019a 0x142c1de404f809e 0x3ec37a87b508de) (w 0x19fc5d7800280f3 0x1ee400802b0007 0x22ea03cc57500f1 0x1d3c03c891b072e)) (q (w 0x280c39a80c90ef6 0x1a442ba891d1862 0x1ec7cd8bab1796 0x16401580cd00fa) (w 0xae448d8078814f 0x1cd43bd80c9014e 0x3e6c6188a030e9e 0x15d403d8bcb1756))) (q (q (w 0x164015807d019a 0x40c609404f809e 0x219a03cc0d50056 0x1e4015404f809e) (w 0x1ee039880e80f3 0x13e03e8933009d 0x56c0aa8105001d 0x13c03cc0c500f2)) (q (w 0xbc401404f8056 0x13c014807d90aa 0x1ec0178b16814f 0x29c0278029094a) (w 0x374081819280f7 0x29e433867f02be 0xaa03dc02b00f6 0xa458b40a7814e)))) (q (q (q (w 0x13e05384a5009e 0x21ec3ef802b0046 0x29c014802b0286 0x1fd2064c0a700e6) (w 0x22542e381b9079a 0x4a4053807b1f1a 0x32443f802b009e 0xe1c17240298052)) (q (w 0x9640ad821b00aa 0x4a402c81990752 0xac01480c502ca 0xa60158079009e) (w 0x5d2015c0451001 0x39c0bb818711ea 0x2192022c14d00fe 0x21aa015c8670056))) (q (q (w 0x4c420404f8052 0x14cc07640138056 0x4e00988528057 0x21a2015c0290055) (w 0x3fc0f840138026 0x4c01a886480ab 0x5e00b88728027 0xb6a02cc0451001)) (q (w 0xfd44b9809502f6 0x1f7440589bb17fe 0x245c4398087101a 0x4c2428c150102) (w 0x21a4420802900b2 0x8c409d8c5880f3 0x25cc2a283db0156 0x21b43f381331c26))))) (q (q (q (q (w 0x21cc0a685d90052 0x1b9c022808b0112 0x259c03c893f0c5a 0x2004014801306f6) (w 0x210203cc8691082 0x15404e407b812e 0x21a202ac029018e 0x4e009807900f6)) (q (w 0x25ea03cc26301e9 0x5dc03f81850316 0x4c429407b8052 0x22ec5ce80788027) (w 0xdcc1d183a1045e 0x19fc062815f0672 0x2dc6094079819a 0x57c0738339001e))) (q (q (w 0x1fe0b0867f018a 0x123a009c0790025 0x5b423780df17aa 0x8d403380fb140e) (w 0x4c42940798472 0x304c41b401390ce 0x2060ca80d90232 0x31c12e82c51a9d)) (q (w 0x304031818b0172 0xb440c58242810f 0x3c0c380ba8113 0x1b8416f8d4e8117) (w 0x25603181dd0316 0x29e0098097802a 0x2192045c10f0115 0xdc0f840a7814e)))) (q (q (q (w 0x2ae07c8056806f 0x21a405380290026 0xb346408634814f 0x15e02b8012816f) (w 0x376c13781271175 0x2da05cc6910a0e 0x18545af8f750372 0x2de2b6861111b2)) (q (w 0x3dc4618d1110e5 0xea40c583730176 0x77437082df1a9e 0x21bc05b886c8193) (w 0x2de4938395009e 0x34fc30382411a9d 0x19c433686bf0162 0xf8459a8bf30856))) (q (q (w 0x25cc1fa80b70cf6 0x22c004815d0a42 0x32407389bb124e 0x1214017805709ca) (w 0x2102004c013014e 0x21a4009800902de 0x21a401480aa8013 0x2e5c0678f7e80af)) (q (w 0x1cc409581c300da 0x3c52036c3ed0f22 0x4a053c3b913ba 0x252004c00900ae) (w 0x24048888301f2 0x540148013072a 0x352450687ea80af 0x222404584751a9e)))))) (q (q (q (q (q (w 0x21cc36a81170152 0x15c43a80b903ba 0x24048888301f2 0x15e0148013072a) (w 0x3e402b80811089 0xe5400480911106 0x48a004c0290026 0x2104004862d189e)) (q (w 0x6a2009c86700fe 0x21cc02788cd0a0e 0x1b9443386770d12 0x4e43480090026) (w 0x5dc0414057802a 0x2052041c67709a6 0x14147c0875b0f0a 0x15441bd81bb12ce))) (q (q (w 0x200443781bb10ca 0x13c08b808b0106 0x219c33b81b500ae 0x1fc42080090026) (w 0x24005886d10ce 0x21ca009c86910a6 0xa4005886b00ea 0x21a400480131a3e)) (q (w 0x4e0098009015e 0x6f449180d71081 0x5dc04d87e7056e 0x3e440084d3031e) (w 0xa4004801310a6 0x1d613981f080af 0x21a40048d1f00ad 0x24611486fc8107)))) (q (q (q (w 0x2560cb8b7d0f81 0x26e014839501f2 0x15c04d816f1091 0xa404180090026) (w 0x2ae01482988153 0x2a40b7811b10a1 0x18b402b80ab0136 0x2a600480130106)) (q (w 0x26c054816f1095 0x4c004800b00ae 0x2c04840098106 0x219c00488688027) (w 0x2274683885a8013 0xdec01f40578052 0x5400484a5053e 0x6240a4403f90e6))) (q (q (w 0x2414167837f18b6 0xfc48b856d1176 0x27fa01fc00900ae 0xa7c43d837b0b8a) (w 0xfc00a8009094a 0xfe00488d110e6 0x21cc01f8d3d114d 0xfe201fcf6b0012)) (q (w 0x20e46884a508d6 0x121c252810b0665 0x203c085884e8137 0x26e01f80090136) (w 0x3ccc0c4879f0a25 0xddc30d8c5b07fa 0x1a442b688bb120a 0xd442040a9809e))))) (q (q (q (q (w 0x23a42e3887a8157 0x2a40558099019a 0x171c43f409990a6 0x218442780cd006a) (w 0xfc004809b0132 0x129404083328133 0x129400a80e48103 0xfc04088ab0012)) (q (w 0x14045d2403f8012 0x2d946fe855305aa 0x214c34881bb07fa 0x200a01fc03f0132) (w 0x6d4235866502fe 0x34439885510fa 0x24252803f0df2 0x210c33c81b48103))) (q (q (w 0x204006887310fa 0xfc00484a50df2 0x2ac04ccf6b0103 0x210406685508137) (w 0x2be43280a98a0e 0x2b443c40b78602 0x37bc41f40ad8052 0x173c05b8163015e)) (q (w 0x26c4378009094a 0xfe01f80810132 0xda040c5ff03e1 0x7400884a30bfe) (w 0x202008c0290a66 0x19c445780b5034a 0xa4299802b0cd2 0x2f446880d1114e)))) (q (q (q (w 0x21cc05e880f0012 0x22aa00ec009007e 0x3c2015c083002a 0xb9c254859f0f36) (w 0x15b42388967171a 0x6ec46880a4806f 0x2a3c58a8a068103 0x1a5c5c68037096a)) (q (w 0x8bc82a8dfd0102 0x227c7cd82c308e6 0x4201bc0290376 0x129401b80c109c6) (w 0x218a008c00902c6 0x229a040c861017a 0x20401b8011017a 0xfc004801d0056))) (q (q (w 0xfc2008c00902ce 0x1a441fe86051796 0x740668840803b 0x4401f8853122e) (w 0x21cc010886e8023 0xd4021401d8022 0x3dca00ec853003a 0x171c41085510a02)) (q (w 0x6ec05688cb0e4a 0x8634886810012 0x8443280850151 0x74008800902ce) (w 0x62008c0110246 0xccc4274019817a 0x6600c8872803b 0x4400c8d69114d))))))))) (q (q (q (q (q (q (q (w 0x61c72340198012 0xa403180c101fa 0x4401784a509c6 0x9dc05a40218012) (w 0xde1468ca48057 0x3de41fa846904b5 0x2a5c2808037083a 0xa34060814907fa)) (q (w 0x12940cb88bb120a 0x24008802f072a 0xa401080190d22 0x2ac00c800900ca) (w 0x860b380088033 0x62c05d40378032 0x203a01fc10f1a9e 0x2692031c02f133e))) (q (q (w 0x152011c4a50046 0x1ba416f8a6305b2 0x19401188a7109e 0x2400c803700c6) (w 0xd442440198022 0x347c00c40238052 0x29e477840118022 0x6600881bb1d8e)) (q (w 0x4431686e7002d 0x72407a8f26802f 0x259c3288e6100f6 0x2554216822f122a) (w 0x21e41bd8019090e 0x5c42a887f10e6 0x2344008862d0dce 0x2ca00cc0290012)))) (q (q (q (w 0xde25287df11d2 0x2c1408981a51941 0x2d741d1805b06e6 0x154427e80370572) (w 0x215443f8873019a 0x6400e80c5002e 0x18b400484a511a2 0x667b580178022)) (q (w 0x33cc5fc88170ee1 0x8c00ec5dd0d22 0x5c0088019006f 0x27c30580568033) (w 0xa4681889c80ab 0x6402a801d803a 0x5e0088009002e 0x4400b805d0019))) (q (q (w 0x3dac02ac0210033 0x38c34580b680af 0x5c00484a500ae 0x15435086e50032) (w 0x25c00bc0110c5a 0xd402f819c8033 0x1ba02ac3950c5a 0x50448285010c2e)) (q (w 0x3402a801915f2 0xdc0048011002e 0x33e200cc00d0022 0xdcc3f880fd018e) (w 0x21c57c88bb1432 0xbc400800b026e 0x2400680190156 0x66010800d802e))))) (q (q (q (q (w 0xe540cb8121063d 0x8601486a1005e 0xde0148e1b10f1 0x7401b860b10c9) (w 0x5c00680190042 0x226200bc0090022 0x21ea00ec029192a 0x2c00e860b192a)) (q (w 0x440068019002e 0x235a004c8690012 0x73c5dc865d08e2 0x2012006c6f501d2) (w 0x46004811d0536 0x5e36984d10a51 0x268400b80931141 0x122440640198012))) (q (q (w 0x21cc02c8019003b 0x2200cc00910ce 0x42c4264017802e 0x219c00c801d002e) (w 0x219a00bc00910e6 0x245c00b4019808a 0x740018840803b 0x5dc28c4003802e)) (q (w 0x15241d182b71202 0x140c040218012 0x2b0459583d7029e 0x221c0fa8ab90c36) (w 0x841b9811f066a 0x1e1c393814b0df6 0x3e6c5d58a0304aa 0x21d400e89a5019a)))) (q (q (q (w 0x13c00c87250006 0x200400b86910022 0x1d5c6ac83f48007 0x23462a88a30c1a) (w 0x53429f81eb09a2 0x13c00488ad079e 0x4c4534005808a 0x160148045000a)) (q (w 0x54c008c17702f1 0x4e00484d1109e 0x4c00581eb0121 0xa40048045000a) (w 0x203c29f87e8800b 0xc4338005101a 0xe400808f0012 0x16004848910e5))) (q (q (w 0x289c7104013922e 0x11fc0ac8bcf0212 0x5840ca80ff001e 0x5e01480c50cfe) (w 0x210a00cc07f10a1 0x210200ec009023a 0x1ed2010c01300fe 0x1bec2c68a150a06)) (q (w 0x743df8864806f 0x284534401d8012 0x39c4e3836b001e 0x263c2ed886d0fce) (w 0x1e415182b7072e 0x22ec1b98c4b03ea 0x30c43a78a03006e 0x3140668bab1f36)))))) (q (q (q (q (q (w 0x1c94010801d1082 0x4c02780030012 0x9a001c0050d22 0x22002c0090a92) (w 0x219c00180138062 0x23c4338802a8007 0x304003819f01da 0x2782003c0290a4e)) (q (w 0x5c41d180610546 0xdcc19d812d019a 0x31433e8a27066e 0xe001886e803b) (w 0x2192010c5e91e3d 0xc00480730536 0x32c004402b9002 0x11ac001402b8056))) (q (q (w 0x387201bc8410063 0x11600488730da6 0x11c423980e90cb9 0xd401b40559406) (w 0x284c02a8a14806f 0x2eac6bd856d00ee 0xdc4d280cd003a 0x11434880310e4a)) (q (w 0x4c0278003094a 0x2442009c8710056 0x4dc4fb832d0b3e 0x21ca00ec00306f6) (w 0xde001802b8096 0x42022c4610011 0x24039854911fe 0x245c4d2814b0006)))) (q (q (q (w 0x1cc25280451006 0x32008c003006e 0x13c2b683d108e6 0x1d3c50180030d22) (w 0x1ac0198172801b 0x280c6b28473140e 0x2eac00680730586 0x1c9406682c31f36)) (q (w 0xc4001804f0d22 0xce33880ec801b 0x44018800d1081 0x214a006c013006e) (w 0x9dc0f84007800e 0x22008c1a5016a 0x440cf4007800e 0x2192008c0290182))) (q (q (w 0xc039800d000e 0x22ec468400790e2 0x4d409880ea801b 0x5b403380fa8027) (w 0x1c94799801302e2 0x13c00188d10d22 0x2434080ca8027 0x152410b4031800e)) (q (w 0x210400e886c806f 0x1b642e783570016 0xc00380370062 0x7600381230012) (w 0x1c005804710d9 0xc41bd8003003a 0x48c00340319082 0x152447d40318062))))) (q (q (q (q (w 0x32022c6810012 0x11400e80cd0026 0x1c5443286d9125a 0xc400386790012) (w 0xe00381230006 0x1e430802f101d 0xa4293803301f9 0xe001886e801b)) (q (w 0x30c0be80251561 0x5344d0886d166a 0x2429f84d1005a 0x4e43988671002) (w 0x1bac558840f08cd 0x5dc07385610362 0x13440a688ad0a5a 0x4c42287fd0a7e))) (q (q (w 0x21cc001862d0012 0xd9c7f988428027 0xf430c861706be 0x279c4ec8905131e) (w 0x4c001862d0012 0x42c00989170052 0x2e541e340139002 0x43c00781870072)) (q (w 0x39c4528999116a 0x1fdc08e89430a7e 0xe5431680090dc6 0x4c00188c506f6) (w 0xec3f3401d8052 0xc46283950012 0x764208013003a 0x399c0f880a31499)))) (q (q (q (w 0x5ec4dd8051001e 0x1f9c3ca853f0226 0x21b401480090a92 0xdec4d088731eae) (w 0x2104009801d0006 0x210a009c917001f 0xd7c1b3811d022a 0x24144c78cf30c32)) (q (w 0x18b4004884913ce 0x4c01486910006 0x5c00c400f801e 0x1c45ae4013863a) (w 0xc00982b91f36 0x4e00780cd018a 0x219200bc07f001d 0x13c08a801980d2))) (q (q (w 0xe944fa835f1f36 0x152400b82b9124a 0x3c06680030012 0x3a1c439400f8026) (w 0x356c00140138012 0x4c005886d06f6 0x1fa009c841001e 0x133c0098de70452)) (q (w 0x18b4004800f0016 0x3e43380290006 0x4e0048549004e 0x5e0098c950005) (w 0xdb200ec0e70115 0x74107821907c2 0x183c33d80090a7e 0x4c00b886d120a))))))) (q (q (q (q (q (w 0x76007804c802f 0x3b8c0368101014d 0x3c00485490042 0x4c34885dd19e6) (w 0x242a480190006 0x210400b804f003a 0x5e5be80028027 0x4c007816f10a5)) (q (w 0x4e015800f90ce 0x66420837b1176 0x3c039802310f1 0x760148019063a) (w 0x310c000801b017d 0xe5c31e84510776 0x1e043d0870d1176 0x3f14623832f0e9e))) (q (q (w 0xd7c00480730a92 0x1774348823f06ce 0x6001800f0026 0x33cc00081c501a5) (w 0x742ee89d9131e 0x33400986910006 0x3443c40018032 0xa4007800900e6)) (q (w 0x1cc006807c8033 0x161200dc00f0012 0x15243ac8111144a 0x8fc679800900e6) (w 0x3c00985dd0d22 0x4dc3b683450006 0xc2ee898f0002 0x269200ec00f0026)))) (q (q (q (w 0x6400d801d001a 0x400784a50012 0x2c5c00f8d7a801b 0xc4828611006a) (w 0x4c0078681094a 0x1ba200dc00d0002 0x31407f80b100ea 0x314008401d8052)) (q (w 0x4400e8b168023 0x340008681094a 0x6c00c831f09fa 0x60018013001e) (w 0x7147e2400d90e2 0x1042518151076a 0x135400185270182 0x54439800d0012))) (q (q (w 0x59c0074011809e 0x2182009c0110086 0x560098001010e 0x660018e330751) (w 0x11d461981c50139 0x1400185dd0032 0x30746368af68033 0x1aa427085bb09fa)) (q (w 0x384083808900a6 0xea412b818b0432 0x12943168d4f007e 0xc44e85dd0d22) (w 0xa4004800f0002 0x90411e82688037 0x5ac1ad809d0cce 0x6c1628475074e))))) (q (q (q (q (w 0x540ee80191146 0x1c430889d02c6 0x4c00280010c5a 0xa003c0290006) (w 0x99c619401597f2 0x18441678f750222 0x216c02485dd002a 0xa4001800f094a)) (q (w 0x56002800908b6 0x212442586dd1555 0x2c0088015107e 0xc0048005000e) (w 0x12003c0290026 0x4c04a40058026 0xa40068003000e 0x216c00b885c8023))) (q (q (w 0x3400580070026 0xd3c44c40158052 0xa400781370006 0x5c555886c802f) (w 0x2c00880150dba 0x1c0018005001a 0x2aac0b440058012 0x212400586dd1096)) (q (w 0x4c002884f107e 0x3c00180090a92 0x22000c0290002 0x16006800f006e) (w 0x2ae40fa8e33066d 0x3433c80c50c22 0x21ac00280030002 0x34005886d0052)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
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
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h14 h15 h28 h36 h44 h47 h52 h58 h59 h63 h64 h78 h80 h92 h94 h100 h122 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u79 := (R (R (R Z3969 u15 15) u36 36) u100 100)
  have u17 := (R (R Z3993 u36 36) u100 100)
  have u81 := (R (R Z3994 u36 36) u100 100)
  have u33 := (R (R Z4079 u36 36) u100 100)
  have u97 := (R (R Z4080 u36 36) u100 100)
  have u53 := (R (R Z4108 u36 36) u100 100)
  have u117 := (R (R Z4109 u36 36) u100 100)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u131 := (R Z3340 u205 205)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2695898 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3928 u36 36) u100 100),(R u1 Z3 1),(R u1 Z3 1)⟩,Z953,(R u37 Z1911 37),Z2796⟩,⟨⟨Z184,Z4122,Z184,Z184⟩,(R u21 Z1130 21),(R u121 Z2109 121),Z3052⟩,⟨Z474,(R Z1282 u81 81),Z2332,Z3357⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u63 Z1571 63),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3641⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R u1 Z45 1),(R u1 Z45 1)⟩,Z982,(R u37 Z1961 37),Z2838⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4150,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,Z1180,(R Z2168 u122 122),Z3158⟩,⟨Z500,Z1353,(R u78 Z2365 78),Z3441⟩,⟨(R u79 Z761 79),(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3696⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4053 u36 36) u100 100),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1028,Z2011,Z2894⟩,⟨(R Z375 u136 136),Z1204,Z2219,(R (R Z3210 u94 94) u122 122)⟩,⟨(R Z538 u15 15),Z1447,(R u79 Z2417 79),Z3503⟩,⟨(R (R Z800 u14 14) u15 15),Z1756,Z2677,Z3811⟩⟩,⟨⟨⟨Z141,Z4076,Z141,Z141⟩,(R u21 Z1077 21),Z2053,(R u121 Z2936 121)⟩,⟨(R u1 Z421 1),Z1227,(R Z2273 u100 100),(R Z3311 u127 127)⟩,⟨Z558,Z1507,(R Z2483 u80 80),Z3601⟩,⟨Z923,Z1811,Z2766,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3932,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z958 u17 17),(R u101 Z1932 101),(R Z2802 u117 117)⟩,⟨⟨(R Z193 u100 100),Z4129,(R Z193 u100 100),(R Z193 u100 100)⟩,(R u21 Z1142 21),Z2135,(R (R Z3101 u92 92) u122 122)⟩,⟨(R Z481 u14 14),Z1305,Z2343,Z3382⟩,⟨(R u79 (R u78 Z648 78) 79),Z1584,Z2580,Z3649⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4034,(R u65 Z64 65),(R u65 Z64 65)⟩,Z989,(R (R Z1983 u47 47) u167 167),(R (R Z2856 u117 117) u127 127)⟩,⟨⟨(R u79 Z334 79),Z4163,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1190,(R (R (R (R Z2191 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z504 78),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2369,Z3447⟩,⟨(R u79 Z770 79),(R (R (R Z1653 u80 80) u92 92) u94 94),Z2627,Z3742⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4057,(R u1 Z103 1),(R u1 Z103 1)⟩,(R Z1039 u92 92),Z2025,Z2906⟩,⟨Z389,Z1215,Z2250,(R (R (R u63 (R (R Z3234 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),Z2435,Z3519⟩,⟨Z896,(R (R Z1760 u97 97) u100 100),Z2684,Z3817⟩⟩,⟨⟨⟨Z152,(R (R Z4105 u36 36) u100 100),Z152,Z152⟩,(R u21 Z1082 21),Z2064,(R u121 Z2940 121)⟩,⟨(R u65 Z440 65),(R u57 Z1239 57),(R u37 Z2284 37),Z3317⟩,⟨Z570,Z1518,(R Z2487 u80 80),Z3606⟩,⟨Z927,(R u37 Z1875 37),Z2770,Z3907⟩⟩⟩,⟨⟨⟨⟨Z35,Z3938,Z35,Z35⟩,Z968,(R u101 Z1936 101),(R u63 Z2811 63)⟩,⟨⟨(R u78 Z284 78),Z4134,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1157 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u63 (R u57 Z3106 57) 63)⟩,⟨Z489,(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2353 u14 14),Z3415⟩,⟨(R u78 Z702 78),(R u79 Z1596 79),(R Z2589 u122 122),Z3665⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1001,(R u101 Z1988 101),Z2863⟩,⟨(R u79 Z344 79),Z1195,Z2198,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z516,Z1381,(R u78 Z2373 78),Z3475⟩,⟨(R (R u79 Z774 79) u80 80),(R (R Z1657 u80 80) u92 92),Z2641,Z3747⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4063,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1046 21),(R Z2033 u36 36),(R u57 Z2923 57)⟩,⟨(R Z404 u80 80),Z1219,Z2256,Z3303⟩,⟨Z547,(R u85 Z1484 85),(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z3525⟩,⟨Z900,Z1782,(R Z2694 u100 100),Z3823⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4111 u36 36) u100 100),(R Z164 u36 36),(R Z164 u36 36)⟩,(R Z1102 u150 150),(R u57 Z2076 57),(R u121 Z2944 121)⟩,⟨(R u65 Z449 65),(R u57 Z1251 57),(R u101 Z2310 101),Z3322⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1525 u14 14),(R u121 Z2516 121),Z3611⟩,⟨(R Z932 u81 81),(R u101 Z1891 101),(R Z2776 u53 53),Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z4022 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,Z972,(R u101 Z1941 101),(R u63 Z2815 63)⟩,⟨⟨(R u78 Z291 78),Z4141,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1168 85),Z2158,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u78 Z496 78),(R (R Z1339 u94 94) u122 122),Z2358,Z3425⟩,⟨(R (R u78 Z719 78) u80 80),Z1609,Z2594,Z3689⟩⟩,⟨⟨⟨Z87,Z4046,Z87,Z87⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z367,Z1200,Z2206,(R Z3205 u122 122)⟩,⟨Z528,(R Z1390 u92 92),Z2409,Z3496⟩,⟨Z795,Z1732,Z2645,Z3769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4070,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),Z2046,(R u57 Z2927 57)⟩,⟨(R u1 Z411 1),Z1223,Z2265,Z3307⟩,⟨Z554,(R u85 Z1493 85),Z2467,Z3553⟩,⟨(R Z908 u17 17),(R (R Z1788 u33 33) u36 36),(R Z2699 u100 100),Z3866⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u85 Z1109 85),(R u121 Z2096 121),(R u121 Z3029 121)⟩,⟨Z462,(R u121 Z1271 121),(R u101 Z2322 101),Z3327⟩,⟨(R (R Z614 u80 80) u92 92),Z1558,Z2548,Z3633⟩,⟨Z943,(R u37 Z1906 37),Z2791,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3929,(R u1 Z5 1),(R u1 Z5 1)⟩,Z954,(R u37 Z1913 37),Z2797⟩,⟨⟨(R Z190 u100 100),Z4124,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u21 Z1131 21),(R Z2112 u97 97),Z3095⟩,⟨Z475,Z1288,Z2335,Z3359⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1574 u15 15),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3642⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4027,(R Z61 u130 130),(R Z61 u130 130)⟩,(R Z983 u81 81),(R u37 Z1970 37),Z2839⟩,⟨⟨(R u79 Z331 79),Z4151,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1182,(R Z2169 u122 122),Z3166⟩,⟨Z501,Z1355,Z2366,Z3443⟩,⟨(R u79 Z762 79),(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3697⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4054,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1036 u92 92),Z2019,Z2900⟩,⟨(R Z376 u136 136),Z1206,Z2220,(R u63 Z3226 63)⟩,⟨(R u79 Z539 79),(R u21 Z1449 21),(R u79 Z2421 79),Z3505⟩,⟨(R (R Z801 u14 14) u15 15),Z1757,Z2678,Z3813⟩⟩,⟨⟨⟨Z146,Z4077,Z146,Z146⟩,(R u21 Z1078 21),Z2057,(R u121 Z2937 121)⟩,⟨(R Z429 u137 137),Z1228,(R Z2274 u100 100),(R Z3312 u127 127)⟩,⟨Z565,Z1511,(R Z2484 u80 80),Z3602⟩,⟨Z924,(R (R Z1813 u97 97) u100 100),Z2767,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3933,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z959 u17 17),(R u101 Z1933 101),(R Z2803 u117 117)⟩,⟨⟨Z247,Z4130,Z247,Z247⟩,(R u21 Z1143 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z484 u14 14),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2346,Z3384⟩,⟨(R u78 Z650 78),(R u79 Z1585 79),Z2583,Z3651⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4035,(R u65 Z65 65),(R u65 Z65 65)⟩,Z990,(R u101 Z1985 101),(R (R Z2858 u117 117) u127 127)⟩,⟨⟨(R u79 Z335 79),Z4165,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1191,(R (R (R (R Z2193 u44 44) u47 47) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z505,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u78 Z2370 78),Z3470⟩,⟨(R (R u79 Z771 79) u80 80),(R (R Z1654 u92 92) u94 94),Z2630,Z3743⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4058,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1040 u92 92),Z2026,Z2907⟩,⟨(R Z400 u80 80),Z1216,Z2252,(R (R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨(R u79 Z544 79),(R u21 Z1461 21),Z2450,Z3521⟩,⟨Z897,(R (R Z1761 u97 97) u100 100),Z2686,Z3818⟩⟩,⟨⟨⟨Z155,(R (R Z4106 u36 36) u100 100),Z155,Z155⟩,(R u21 Z1083 21),(R u57 Z2067 57),(R u121 Z2941 121)⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R u37 Z2285 37),Z3318⟩,⟨Z576,(R Z1521 u14 14),Z2488,Z3608⟩,⟨Z928,(R u37 Z1879 37),Z2771,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,Z969,(R u101 Z1937 101),Z2812⟩,⟨⟨(R u78 Z287 78),Z4137,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1159 85),Z2145,(R u57 Z3111 57)⟩,⟨(R u78 Z491 78),(R (R (R Z1336 u92 92) u94 94) u122 122),(R Z2354 u14 14),Z3417⟩,⟨(R u78 Z704 78),(R Z1601 u127 127),(R Z2591 u122 122),Z3666⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1010 u28 28) u148 148),(R u101 Z1995 101),Z2869⟩,⟨(R u79 Z346 79),Z1196,Z2200,Z3186⟩,⟨Z520,Z1385,(R u78 Z2374 78),Z3488⟩,⟨(R (R u79 Z775 79) u80 80),(R (R (R Z1658 u80 80) u92 92) u94 94),Z2642,Z3749⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4067 u36 36) u100 100),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1050 21),(R Z2034 u36 36),(R u57 Z2924 57)⟩,⟨(R Z405 u80 80),Z1220,Z2259,Z3304⟩,⟨Z548,(R u85 Z1487 85),(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z3545⟩,⟨Z901,Z1785,(R Z2696 u100 100),Z3824⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4112 u36 36) u100 100),(R Z165 u36 36),(R Z165 u36 36)⟩,(R u85 Z1103 85),(R u57 Z2080 57),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u65 Z450 65),(R Z1256 u17 17),(R u101 Z2316 101),Z3323⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1553,(R (R (R Z2537 u81 81) u97 97) u117 117),Z3612⟩,⟨(R Z934 u81 81),(R u101 Z1895 101),(R Z2777 u53 53),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4023,(R u1 Z42 1),(R u1 Z42 1)⟩,Z979,Z1957,(R u63 Z2823 63)⟩,⟨⟨(R u78 Z293 78),Z4144,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1169 85),(R Z2164 u122 122),(R u121 Z3137 121)⟩,⟨(R u78 Z497 78),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u78 Z2359 78),Z3427⟩,⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z1614,Z2606,Z3690⟩⟩,⟨⟨⟨Z88,Z4047,Z88,Z88⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1999 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z370,Z1201,Z2214,(R (R Z3206 u94 94) u122 122)⟩,⟨Z532,(R Z1391 u92 92),(R u79 Z2412 79),Z3498⟩,⟨Z796,(R (R Z1734 u33 33) u36 36),Z2646,Z3773⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4071,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1066 85),Z2047,(R u57 Z2928 57)⟩,⟨(R u1 Z415 1),Z1224,Z2268,Z3308⟩,⟨(R u79 Z555 79),(R Z1496 u94 94),Z2473,Z3557⟩,⟨Z920,Z1808,Z2753,Z3868⟩⟩,⟨⟨⟨Z178,Z4117,Z178,Z178⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u121 Z3039 121)⟩,⟨Z463,(R u121 Z1274 121),Z2325,Z3328⟩,⟨(R Z615 u92 92),(R u63 Z1560 63),Z2551,Z3635⟩,⟨Z944,(R u37 Z1907 37),Z2792,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3930,(R u1 Z9 1),(R u1 Z9 1)⟩,Z956,(R u37 Z1914 37),Z2798⟩,⟨⟨(R Z191 u100 100),Z4125,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u21 Z1133 21),Z2117,(R Z3099 u122 122)⟩,⟨Z479,Z1293,Z2340,Z3378⟩,⟨(R u79 (R u78 Z645 78) 79),Z1580,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3644⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4030,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z985 u81 81),(R u37 Z1971 37),Z2842⟩,⟨⟨Z332,Z4152,Z332,Z332⟩,Z1187,Z2170,Z3168⟩,⟨(R u78 Z502 78),Z1358,Z2367,Z3445⟩,⟨(R u79 Z764 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3701⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4055,(R u1 Z100 1),(R u1 Z100 1)⟩,(R Z1037 u92 92),Z2020,Z2902⟩,⟨(R Z377 u136 136),Z1213,Z2221,(R (R (R u63 (R (R Z3232 u47 47) u59 59) 63) u64 64) u191 191)⟩,⟨Z541,(R u21 Z1452 21),(R u79 Z2426 79),Z3506⟩,⟨Z883,Z1758,Z2680,Z3814⟩⟩,⟨⟨⟨Z147,(R (R Z4103 u36 36) u100 100),Z147,Z147⟩,(R u21 Z1080 21),(R Z2058 u100 100),(R u121 Z2938 121)⟩,⟨(R u65 Z434 65),Z1231,(R Z2275 u100 100),(R Z3314 u127 127)⟩,⟨Z566,Z1513,(R Z2485 u80 80),Z3603⟩,⟨Z925,(R (R Z1814 u97 97) u100 100),Z2768,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3936,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z962 u17 17),(R u101 Z1934 101),(R Z2804 u117 117)⟩,⟨⟨(R (R Z269 u5 5) u14 14),Z4131,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z3104 u92 92) u122 122)⟩,⟨(R u78 Z486 78),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2351 u14 14),Z3388⟩,⟨(R u78 Z651 78),(R u79 Z1587 79),Z2586,Z3661⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4038 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,Z992,(R u101 Z1986 101),Z2859⟩,⟨Z336,Z1193,(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z512,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u78 Z2371 78),Z3471⟩,⟨(R (R u79 Z772 79) u80 80),(R (R (R Z1655 u80 80) u92 92) u94 94),Z2636,Z3745⟩⟩,⟨⟨⟨(R Z113 u131 131),Z4061,(R Z113 u131 131),(R Z113 u131 131)⟩,(R Z1041 u92 92),Z2027,Z2908⟩,⟨(R Z401 u80 80),Z1217,Z2253,Z3301⟩,⟨(R u79 Z545 79),(R u21 Z1462 21),(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z3522⟩,⟨Z898,(R (R Z1762 u97 97) u100 100),Z2688,Z3820⟩⟩,⟨⟨⟨Z158,(R (R Z4107 u36 36) u100 100),Z158,Z158⟩,(R u21 Z1084 21),(R u57 Z2070 57),(R u121 Z2942 121)⟩,⟨(R u65 Z443 65),(R u57 Z1245 57),(R (R Z2299 u47 47) u173 173),Z3319⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R Z1523 u14 14),(R u57 Z2490 57),Z3609⟩,⟨Z929,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R Z2774 u53 53),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4018,(R u1 Z38 1),(R u1 Z38 1)⟩,Z970,(R u101 Z1938 101),Z2813⟩,⟨⟨(R u78 Z288 78),Z4138,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1166 85),Z2154,(R u57 Z3112 57)⟩,⟨(R u78 Z492 78),(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z2355 u14 14),Z3422⟩,⟨(R u78 Z706 78),Z1606,(R Z2592 u122 122),Z3668⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨(R Z349 u69 69),Z1197,Z2201,Z3187⟩,⟨Z521,(R Z1388 u92 92),(R u78 Z2375 78),Z3491⟩,⟨(R u79 Z776 79),Z1712,Z2643,Z3756⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4068,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2036 u36 36),(R u57 Z2925 57)⟩,⟨Z406,Z1221,Z2261,Z3305⟩,⟨(R u79 Z550 79),(R u85 Z1488 85),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3546⟩,⟨Z903,(R (R Z1786 u33 33) u36 36),(R Z2697 u100 100),Z3825⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u85 Z1106 85),(R Z2086 u33 33),(R u121 Z3027 121)⟩,⟨Z455,(R u121 Z1265 121),(R u101 Z2317 101),Z3325⟩,⟨(R (R Z612 u80 80) u92 92),Z1554,Z2541,Z3613⟩,⟨Z936,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R Z2778 u53 53),Z3915⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4024,(R u1 Z43 1),(R u1 Z43 1)⟩,Z980,Z1958,(R u63 Z2824 63)⟩,⟨⟨(R Z296 u69 69),Z4145,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R Z2166 u122 122),(R u121 Z3138 121)⟩,⟨(R u78 Z498 78),Z1341,Z2361,Z3428⟩,⟨(R (R (R u78 Z721 78) u80 80) u94 94),Z1620,Z2610,Z3692⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4048,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1016,(R u101 Z2000 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨Z371,Z1202,Z2217,(R (R Z3207 u94 94) u122 122)⟩,⟨(R Z533 u15 15),(R Z1392 u92 92),Z2413,Z3500⟩,⟨Z797,(R (R Z1735 u33 33) u36 36),Z2674,Z3774⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4072,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u1 Z417 1),Z1225,(R Z2270 u100 100),Z3309⟩,⟨(R u79 Z556 79),Z1501,Z2478,Z3560⟩,⟨Z921,Z1809,Z2764,Z3895⟩⟩,⟨⟨⟨Z179,Z4120,Z179,Z179⟩,(R Z1128 u94 94),(R u121 Z2102 121),(R u121 Z3040 121)⟩,⟨Z469,(R u121 Z1277 121),Z2329,Z3351⟩,⟨(R (R Z616 u80 80) u92 92),(R u63 Z1562 63),Z2560,Z3637⟩,⟨Z945,(R u37 Z1908 37),Z2793,Z3924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3931,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,(R Z957 u17 17),(R Z1931 u166 166),Z2799⟩,⟨⟨(R Z192 u100 100),Z4126,(R Z192 u100 100),(R Z192 u100 100)⟩,(R u21 Z1140 21),Z2124,(R (R Z3100 u92 92) u122 122)⟩,⟨(R Z480 u14 14),Z1296,Z2341,Z3380⟩,⟨(R u79 (R u78 Z647 78) 79),(R u79 Z1582 79),Z2579,Z3645⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4032,(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z988 u81 81),(R u37 Z1974 37),Z2851⟩,⟨⟨Z333,Z4162,Z333,Z333⟩,Z1189,Z2185,Z3178⟩,⟨(R u78 Z503 78),(R (R (R Z1363 u28 28) u59 59) u155 155),(R u78 Z2368 78),Z3446⟩,⟨(R u79 Z765 79),Z1641,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3704⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4056,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,Z2021,Z2903⟩,⟨Z382,Z1214,Z2222,(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z542,(R u21 Z1456 21),(R Z2429 u127 127),Z3517⟩,⟨Z894,(R (R Z1759 u97 97) u100 100),Z2682,Z3816⟩⟩,⟨⟨⟨Z149,(R (R Z4104 u36 36) u100 100),Z149,Z149⟩,(R u21 Z1081 21),(R Z2060 u100 100),(R u121 Z2939 121)⟩,⟨(R u65 Z437 65),Z1235,(R u37 Z2281 37),(R Z3315 u127 127)⟩,⟨Z567,Z1515,(R Z2486 u80 80),Z3604⟩,⟨Z926,(R u37 Z1873 37),Z2769,(R (R Z3906 u36 36) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3937,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z967,(R u101 Z1935 101),Z2806⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4133,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3105⟩,⟨Z488,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2352 u14 14),Z3412⟩,⟨(R u79 Z656 79),(R u79 Z1591 79),(R Z2588 u122 122),Z3663⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,Z995,(R u101 Z1987 101),Z2862⟩,⟨(R u79 Z343 79),Z1194,(R (R (R (R Z2195 u44 44) u47 47) u59 59) u171 171),(R (R Z3182 u64 64) u190 190)⟩,⟨Z515,Z1378,Z2372,Z3473⟩,⟨(R (R u79 Z773 79) u80 80),(R (R Z1656 u80 80) u94 94),Z2639,Z3746⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1044 21),Z2031,Z2911⟩,⟨(R Z403 u80 80),Z1218,Z2255,Z3302⟩,⟨Z546,(R u21 Z1464 21),(R (R (R Z2457 u44 44) u47 47) u176 176),Z3524⟩,⟨Z899,Z1765,Z2691,Z3821⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4110 u36 36) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1085 21),(R u57 Z2074 57),(R u121 Z2943 121)⟩,⟨(R u65 Z446 65),(R u57 Z1248 57),(R u101 Z2304 101),Z3321⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R Z1524 u14 14),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3610⟩,⟨(R Z930 u81 81),(R u101 Z1889 101),(R Z2775 u53 53),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4019,(R u1 Z39 1),(R u1 Z39 1)⟩,Z971,(R u101 Z1939 101),(R u63 Z2814 63)⟩,⟨⟨(R u78 Z290 78),Z4139,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1167 85),Z2156,(R u63 (R u57 Z3117 57) 63)⟩,⟨Z495,(R (R Z1338 u92 92) u122 122),Z2356,Z3424⟩,⟨(R (R (R u78 Z718 78) u80 80) u94 94),Z1608,(R Z2593 u122 122),Z3670⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z353,Z1199,Z2205,Z3198⟩,⟨Z522,(R Z1389 u92 92),Z2376,Z3495⟩,⟨Z794,Z1729,Z2644,Z3765⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4069,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1060 85),Z2045,(R u57 Z2926 57)⟩,⟨(R u1 Z408 1),Z1222,Z2262,Z3306⟩,⟨(R u79 Z551 79),(R u85 Z1490 85),Z2462,Z3547⟩,⟨(R Z906 u17 17),(R (R Z1787 u33 33) u36 36),(R Z2698 u100 100),Z3854⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,(R u85 Z1108 85),(R u121 Z2093 121),(R u121 Z3028 121)⟩,⟨Z459,(R u121 Z1268 121),(R u101 Z2320 101),Z3326⟩,⟨(R Z613 u80 80),(R u63 Z1557 63),Z2547,Z3632⟩,⟨Z941,Z1905,Z2790,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4025,(R u1 Z44 1),(R u1 Z44 1)⟩,Z981,(R u37 Z1959 37),(R Z2829 u53 53)⟩,⟨⟨(R (R Z324 u5 5) u15 15),Z4146,(R (R Z324 u5 5) u15 15),(R (R Z324 u5 5) u15 15)⟩,(R u85 Z1171 85),(R Z2167 u122 122),(R (R Z3155 u117 117) u127 127)⟩,⟨Z499,Z1352,(R u78 Z2362 78),Z3430⟩,⟨(R (R (R u78 Z723 78) u80 80) u94 94),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2613,Z3694⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4050,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1027,Z2009,Z2887⟩,⟨(R Z374 u136 136),Z1203,Z2218,(R (R Z3209 u94 94) u122 122)⟩,⟨(R Z534 u15 15),Z1393,(R u79 Z2415 79),Z3501⟩,⟨(R (R Z798 u14 14) u15 15),Z1755,Z2675,Z3810⟩⟩,⟨⟨⟨Z139,Z4075,Z139,Z139⟩,Z1076,Z2052,(R u121 Z2935 121)⟩,⟨(R u1 Z420 1),Z1226,(R Z2271 u100 100),Z3310⟩,⟨(R u79 Z557 79),Z1504,Z2482,Z3598⟩,⟨Z922,Z1810,Z2765,Z3900⟩⟩,⟨⟨⟨Z181,Z4121,Z181,Z181⟩,Z1129,(R u121 Z2106 121),(R u121 Z3041 121)⟩,⟨Z473,(R u121 Z1280 121),Z2330,Z3352⟩,⟨(R (R Z617 u80 80) u92 92),(R u63 Z1566 63),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3639⟩,⟨Z946,(R u37 Z1910 37),Z2794,Z3925⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
