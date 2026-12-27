import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s2691346 : Store4 := (node (node (node (node (node (lf 548871) (lf 12819341499) (lf 62129856897071) (lf 14227767363)) (node (lf 10403094675) (lf 7822338331541218279556) (lf 1157563658807279808) (lf 2064632)) (node (lf 55528357437477) (lf 123709085556937) (lf 3375445) (lf 55528357437477)) (node (lf 7449600047) (lf 15504023779) (lf 15435874334) (lf 7449600047))) (node (node (lf 2483200005) (lf 139101174472885) (lf 132507057856721) (lf 116561655005256)) (node (lf 14295670933) (lf 40136939708425) (lf 3522835) (lf 14295670933)) (node (lf 56628540153895) (lf 14430134419) (lf 3539301) (lf 56628540153895)) (node (lf 35737416572945) (lf 1612345298024710182) (lf 15033720928) (lf 35737416572945))) (node (node (lf 13355786375) (lf 106115691372719) (lf 1859763) (lf 16644735060)) (node (lf 10738647188) (lf 1695939) (lf 3309867) (lf 10738647188)) (node (lf 1333088032240467976) (lf 1007707) (lf 3539313) (lf 1333088032240467976)) (node (lf 3691421747) (lf 128108608430249) (lf 16644374568) (lf 3691421747))) (node (node (lf 13490004101) (lf 680003) (lf 141304224522429) (lf 126459138850916)) (node (lf 53330676293663) (lf 7449731143) (lf 3473729) (lf 53330676293663)) (node (lf 1053944579064430754) (lf 6510272543) (lf 117657408552976) (lf 1053944579064430754)) (node (lf 103366241173652) (lf 1958123) (lf 131953610063926) (lf 103366241173652)))) (node (node (node (lf 1335429) (lf 1548349) (lf 132507192058031) (lf 15033172035)) (node (lf 7748434236364146507923) (lf 56630687899719) (lf 3227907) (lf 7748434236364146507923)) (node (lf 55528894275589) (lf 132506252353737) (lf 3211615) (lf 55528894275589)) (node (lf 12819226791) (lf 1603340847750594596) (lf 2031646) (lf 12819226791))) (node (node (lf 13221568645) (lf 1564735) (lf 9445818464107209818288) (lf 126457259802696)) (node (lf 30238650327047) (lf 1477224663142137864) (lf 3490077) (lf 30238650327047)) (node (lf 88859811084653856798556166) (lf 1531270608053633044) (lf 3457383) (lf 88859811084653856798556166)) (node (lf 106114751783081) (lf 1071984270166999238) (lf 2031651) (lf 106114751783081))) (node (node (lf 13356032135) (lf 1441187619047702576) (lf 17181909224) (lf 14362173526)) (node (lf 2080595987) (lf 1679437) (lf 3473717) (lf 2080595987)) (node (lf 128104447402121) (lf 6241869909) (lf 3187075) (lf 128104447402121)) (node (lf 3691405331) (lf 136904835899593) (lf 116560312827956) (lf 3691405331))) (node (node (lf 3020038157) (lf 1728707) (lf 1153060609606779068) (lf 16913301604)) (node (lf 12953329809) (lf 13893165199) (lf 3178821) (lf 12953329809)) (node (lf 7315365933) (lf 712735) (lf 1335326) (lf 7315365933)) (node (lf 1499191) (lf 62129722466349) (lf 13087801408) (lf 1499191)))) (node (node (node (lf 1597575) (lf 35738221977645) (lf 1974385) (lf 15435874371)) (node (lf 5704425477) (lf 127008023060679) (lf 3326211) (lf 5704425477)) (node (lf 125906229469349) (lf 1728595) (lf 3440993) (lf 125906229469349)) (node (lf 16040583343) (lf 128108474179749) (lf 12215148598) (lf 16040583343))) (node (node (lf 13221798021) (lf 35738356211743) (lf 811091) (lf 16913072200)) (node (lf 12282159239) (lf 1044949476249747652) (lf 3309863) (lf 12282159239)) (node (lf 127005875314855) (lf 117112082825364) (lf 3309933) (lf 127005875314855)) (node (lf 106114751766697) (lf 132506789404901) (lf 11274838056) (lf 106114751766697))) (node (node (lf 40134926016521) (lf 141300197744801) (lf 2056315) (lf 16913186902)) (node (lf 12483518610) (lf 14832738501) (lf 3408183) (lf 12483518610)) (node (lf 1044931881915957384) (lf 139103322218715) (lf 3383707) (lf 1044931881915957384)) (node (lf 12282388627) (lf 136905372803241) (lf 105565330604086) (lf 12282388627))) (node (node (lf 1187857) (lf 46734143692805) (lf 141304224751857) (lf 16913317990)) (node (lf 303139) (lf 53331750395977) (lf 3424585) (lf 303139)) (node (lf 15906218149) (lf 1585320401323032608) (lf 12885426206) (lf 15906218149)) (node (lf 1396149973036613654) (lf 132507057823917) (lf 125357211287616) (lf 1396149973036613654)))) (node (node (node (lf 1089541) (lf 106115557187765) (lf 1657386792662171696) (lf 2031683)) (node (lf 14295408787) (lf 118211393151111) (lf 3547567) (lf 14295408787)) (node (lf 8412526040113556504708) (lf 6107586579) (lf 3539297) (lf 8412526040113556504708)) (node (lf 62126769446959) (lf 1062975421309026468) (lf 13423108168) (lf 62126769446959))) (node (node (lf 4764917767) (lf 4228341815) (lf 2056419) (lf 126458065109076)) (node (lf 118209782145159) (lf 12175328519692063703106) (lf 3457321) (lf 118209782145159)) (node (lf 8486285992611741450374) (lf 14430126230) (lf 3441009) (lf 8486285992611741450374)) (node (lf 132504104607913) (lf 136905372803303) (lf 117659019165736) (lf 132504104607913))) (node (node (lf 11342520455) (lf 1153027620096835744) (lf 16980599003) (lf 15772418144)) (node (lf 2214846481) (lf 5436465223) (lf 3350935) (lf 2214846481)) (node (lf 1532077) (lf 139103322218701) (lf 3539327) (lf 1532077)) (node (lf 1387137825643986964) (lf 893035) (lf 116560447045686) (lf 1387137825643986964))) (node (node (lf 1543675923) (lf 117111478853765) (lf 141304224555201) (lf 2064491)) (node (lf 1466531) (lf 123709085573321) (lf 3195211) (lf 1466531)) (node (lf 3288719399) (lf 140752589652128) (lf 14227767326) (lf 3288719399)) (node (lf 100617260679318) (lf 8855504637150434525356) (lf 16644571200) (lf 100617260679318))))) (node (node (node (node (lf 9518817198302440767492) (lf 12685107355) (lf 7584211023) (lf 14228676692)) (node (lf 12013707411) (lf 8412634141899923931268) (lf 3162371) (lf 12013707411)) (node (lf 55528894308389) (lf 132505178579145) (lf 3391829) (lf 55528894308389)) (node (lf 11879702695) (lf 1876069) (lf 876574) (lf 11879702695))) (node (node (lf 4630683653) (lf 139101174472877) (lf 9445818464107210014928) (lf 117661166649416)) (node (lf 954862087049461892) (lf 1477224663142154308) (lf 3211543) (lf 954862087049461892)) (node (lf 56628540203047) (lf 1744981) (lf 3359079) (lf 56628540203047)) (node (lf 62126769446953) (lf 1612349146650951718) (lf 15302156388) (lf 62126769446953))) (node (node (lf 13355835527) (lf 105565935583406) (lf 1728691) (lf 16913170516)) (node (lf 10067542152) (lf 1794255) (lf 3326251) (lf 10067542152)) (node (lf 1333091880732508168) (lf 745499) (lf 3539315) (lf 1333091880732508168)) (node (lf 3959857203) (lf 136905372803301) (lf 16912810024) (lf 3959857203))) (node (node (lf 11342585993) (lf 811075) (lf 139104127525053) (lf 15301697636)) (node (lf 4362346513) (lf 909391) (lf 3506497) (lf 4362346513)) (node (lf 4094042157) (lf 794703) (lf 16644177936) (lf 4094042157)) (node (lf 99517749035156) (lf 1941613) (lf 16644489270) (lf 99517749035156)))) (node (node (node (lf 1597573) (lf 35738222026805) (lf 132507191861423) (lf 15033983072)) (node (lf 1220629) (lf 56629748359175) (lf 3252619) (lf 1220629)) (node (lf 88253503491431971867082756) (lf 123709085524113) (lf 3318163) (lf 88253503491431971867082756)) (node (lf 11745419407) (lf 1603336999258325028) (lf 2064414) (lf 11745419407))) (node (node (lf 10000375941) (lf 35738356244535) (lf 9445818463007429755056) (lf 13422649416)) (node (lf 10256777031044682629126) (lf 114912455614661) (lf 3522845) (lf 10256777031044682629126)) (node (lf 96218610196615) (lf 1531274456545656852) (lf 3506535) (lf 96218610196615)) (node (lf 132503030849705) (lf 1071984270166999206) (lf 2031779) (lf 132503030849705))) (node (node (lf 1122313) (lf 1441187619047702560) (lf 2097401) (lf 15772336214)) (node (lf 3959676955) (lf 7315497029) (lf 3506485) (lf 3959676955)) (node (lf 792726454291169416) (lf 6510321749) (lf 3219847) (lf 792726454291169416)) (node (lf 12282405043) (lf 136904835899561) (lf 123157382692916) (lf 12282405043))) (node (node (lf 5167521805) (lf 1613893) (lf 1139548160517701820) (lf 15435915366)) (node (lf 15100813457) (lf 1071971074416623758) (lf 3227975) (lf 15100813457)) (node (lf 11879686309) (lf 647199) (lf 11274616862) (lf 11879686309)) (node (lf 1396149973036711974) (lf 13429734148749316948012) (lf 116561118134336) (lf 1396149973036711974)))) (node (node (node (lf 1335443) (lf 4362575925) (lf 62129856946257) (lf 15436636262)) (node (lf 5704687637) (lf 118210990497927) (lf 3350935) (lf 5704687637)) (node (lf 125906229502117) (lf 5839167571) (lf 3473761) (lf 125906229502117)) (node (lf 1450033) (lf 1062977070778040516) (lf 12886237248) (lf 1450033))) (node (node (lf 1105927) (lf 4362592311) (lf 811059) (lf 117661971955796)) (node (lf 14429642887) (lf 936859236700815496) (lf 3375401) (lf 14429642887)) (node (lf 127005875364007) (lf 120960574849172) (lf 3342701) (lf 127005875364007)) (node (lf 106114751766673) (lf 136904835916005) (lf 13087604776) (lf 106114751766673))) (node (node (lf 9740061023700435124228) (lf 141300197728417) (lf 1007707) (lf 125359358771296)) (node (lf 10478164998020239933460) (lf 15906480325) (lf 3473719) (lf 10478164998020239933460)) (node (lf 1044931881915941000) (lf 139103053766869) (lf 3408255) (lf 1044931881915941000)) (node (lf 1482805) (lf 136904835670185) (lf 12214362166) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 55530236715013) (lf 141304224751841) (lf 16107044971)) (node (lf 319523) (lf 62127843418185) (lf 3490121) (lf 319523)) (node (lf 12684992653) (lf 141302345474209) (lf 548894) (lf 12684992653)) (node (lf 11437260579116744491030) (lf 139104396091597) (lf 126456722931776) (lf 11437260579116744491030)))) (node (node (node (lf 1409359877) (lf 139101174472891) (lf 13577312605488510795824) (lf 2031811)) (node (lf 117110136283283) (lf 127008023044231) (lf 3383707) (lf 117110136283283)) (node (lf 1368103) (lf 14430150867) (lf 3375461) (lf 1368103)) (node (lf 35737416605737) (lf 1892455) (lf 14228414548) (lf 35737416605737))) (node (node (lf 4765048839) (lf 4228341791) (lf 2056403) (lf 14227955796)) (node (lf 10805764245) (lf 1695949) (lf 3522857) (lf 10805764245)) (node (lf 8486322024707295297670) (lf 118211594469526) (lf 3457393) (lf 8486322024707295297670)) (node (lf 8855234388183685070992) (lf 132506789404841) (lf 123156577386536) (lf 8855234388183685070992))) (node (node (lf 13490004103) (lf 1597507) (lf 16980598971) (lf 131956428636256)) (node (lf 4362346527) (lf 663631) (lf 3375425) (lf 4362346527)) (node (lf 1433763) (lf 139103053717709) (lf 10939924496) (lf 1433763)) (node (lf 1387141674136010772) (lf 909419) (lf 123157516910646) (lf 1387141674136010772))) (node (node (lf 1812127763) (lf 125907571875973) (lf 141303956250849) (lf 2064619)) (node (lf 1859747) (lf 132505178595529) (lf 3244363) (lf 1859747)) (node (lf 4228259887) (lf 140752589553824) (lf 14362001438) (lf 4228259887)) (node (lf 104465886920854) (lf 1957999) (lf 16913006656) (lf 104465886920854))))) (node (node (node (node (lf 1106053) (lf 12819325083) (lf 7584210991) (lf 14362001475)) (node (lf 10403111059) (lf 1630279) (lf 3187075) (lf 10403111059)) (node (lf 55528088969221) (lf 132506252353741) (lf 3473749) (lf 55528088969221)) (node (lf 12819243183) (lf 59930162520133) (lf 1925150) (lf 12819243183))) (node (node (lf 10000343173) (lf 139100905971885) (lf 9445818464107210014896) (lf 123158724870216)) (node (lf 1237015) (lf 12101424440460528091144) (lf 3293463) (lf 1237015)) (node (lf 56628540137479) (lf 1531274456545771588) (lf 3408231) (lf 56628540137479)) (node (lf 62125695639569) (lf 13208364209366475784230) (lf 15436374118) (lf 62125695639569))) (node (node (lf 11208417415) (lf 1581121) (lf 137454121795762) (lf 123159664394326)) (node (lf 10738647176) (lf 1794243) (lf 3375413) (lf 10738647176)) (node (lf 1333091880732491784) (lf 1126020867820241050) (lf 3252619) (lf 1333091880732491784)) (node (lf 3557187603) (lf 132506789388489) (lf 12080144436) (lf 3557187603))) (node (node (lf 13490266249) (lf 1614019) (lf 1153060609606910172) (lf 131956697071716)) (node (lf 6510092321) (lf 14027448519) (lf 3522881) (lf 6510092321)) (node (lf 7315267629) (lf 794655) (lf 16912613392) (lf 7315267629)) (node (lf 846776247694688404) (lf 62129722662989) (lf 16912924726) (lf 846776247694688404)))) (node (node (node (lf 1204359) (lf 4362575931) (lf 1080995317913796814) (lf 15301640259)) (node (lf 3556941843) (lf 98531217821735768159698950) (lf 3293443) (lf 3556941843)) (node (lf 99517413531813) (lf 132506252353681) (lf 3375457) (lf 99517413531813)) (node (lf 16040452263) (lf 1603340847750348836) (lf 11275624488) (lf 16040452263))) (node (node (lf 11074183301) (lf 4362592315) (lf 1007715) (lf 131954818023496)) (node (lf 12282159251) (lf 114912455614601) (lf 3309861) (lf 12282159251)) (node (lf 127005338443943) (lf 120960574963908) (lf 3539303) (lf 127005338443943)) (node (lf 106114751783057) (lf 1044962122311188646) (lf 2064419) (lf 106114751783057))) (node (node (lf 40134925950983) (lf 1441187619047604256) (lf 2040040) (lf 131955757547606)) (node (lf 6107160603) (lf 14027432133) (lf 3522869) (lf 6107160603)) (node (lf 1044931881915957412) (lf 6241820749) (lf 3416479) (lf 1044931881915957412)) (node (lf 12550840499) (lf 128108474212521) (lf 16644472884) (lf 12550840499))) (node (node (lf 112161729912964) (lf 46734412161093) (lf 1153060608667254972) (lf 131956831289446)) (node (lf 15101075617) (lf 1712209) (lf 3375433) (lf 15101075617)) (node (lf 15906250925) (lf 12913153246644708950046) (lf 12080021534) (lf 15906250925)) (node (lf 1396149973036711958) (lf 13429720636300764741676) (lf 117660629778496) (lf 1396149973036711958)))) (node (node (node (lf 1597587) (lf 4362575917) (lf 62129856946225) (lf 876611)) (node (lf 46732801122309) (lf 127007083520135) (lf 3416479) (lf 46732801122309)) (node (lf 125906229436549) (lf 6107603027) (lf 3490145) (lf 125906229436549)) (node (lf 35737416622121) (lf 1062977070778040484) (lf 548899) (lf 35737416622121))) (node (node (lf 4764803079) (lf 4362592303) (lf 679987) (lf 123159530176596)) (node (lf 14429905047) (lf 1044949476249747592) (lf 3408169) (lf 14429905047)) (node (lf 127005875298439) (lf 1761367) (lf 3375473) (lf 127005875298439)) (node (lf 132504104607917) (lf 128108608659657) (lf 109962437656616) (lf 132504104607917))) (node (node (lf 9740205138888510980100) (lf 1153027620231151776) (lf 1007675) (lf 126458870415456)) (node (lf 10478164998020239884300) (lf 15906480269) (lf 3522871) (lf 10478164998020239884300)) (node (lf 10994736881380318609442) (lf 123709890928845) (lf 3441023) (lf 10994736881380318609442)) (node (lf 1387141674136125476) (lf 8855486620552901755048) (lf 13087719478) (lf 1387141674136125476))) (node (node (lf 7674638256168252850312) (lf 55531042021381) (lf 141304224751809) (lf 2031723)) (node (lf 1351843) (lf 62128917192777) (lf 3539273) (lf 1351843)) (node (lf 15906218125) (lf 140752589652176) (lf 1597470) (lf 15906218125)) (node (lf 104465887019174) (lf 139104127590605) (lf 12885778496) (lf 104465887019174)))) (node (node (node (lf 2483101701) (lf 139100906021045) (lf 1657386792661942320) (lf 2064451)) (node (lf 12147925125) (lf 8486430125394151096454) (lf 3293449) (lf 12147925125)) (node (lf 30239724216359) (lf 14295916691) (lf 3391845) (lf 30239724216359)) (node (lf 62125695672361) (lf 1612349146651181126) (lf 14362632278) (lf 62125695672361))) (node (node (lf 10134560903) (lf 4228309023) (lf 2056371) (lf 15772319828)) (node (lf 10134659209) (lf 1679555) (lf 3162411) (lf 10134659209)) (node (lf 1384489) (lf 14430027926) (lf 3482023) (lf 1384489)) (node (lf 8855301943827497320592) (lf 136904835915977) (lf 11275165736) (lf 8855301943827497320592))) (node (node (lf 9731907717) (lf 565315) (lf 141304224768189) (lf 16644833376)) (node (lf 6509830175) (lf 7449747535) (lf 3408193) (lf 6509830175)) (node (lf 1532079) (lf 794715) (lf 13087408144) (lf 1532079)) (node (lf 103915996881045) (lf 1007723) (lf 126456051843126) (lf 103915996881045))) (node (node (lf 82814444134824463330082835) (lf 125907840311429) (lf 141303956250817) (lf 16644964464)) (node (lf 1351717) (lf 132506252353743) (lf 3293515) (lf 1351717)) (node (lf 7449485359) (lf 1153045214430625952) (lf 15033171998) (lf 7449485359)) (node (lf 4228358203) (lf 7584211047) (lf 13422362691) (lf 4228358203))))) (node (node (node (node (lf 1204357) (lf 16845889723) (lf 132507192058063) (lf 14362894422)) (node (lf 12013723795) (lf 56630151028807) (lf 3195139) (lf 12013723795)) (node (lf 55528894341157) (lf 123709085556881) (lf 3490133) (lf 55528894341157)) (node (lf 16040468655) (lf 1603340847750594628) (lf 16107044894) (lf 16040468655))) (node (node (lf 11074084997) (lf 864795044787683500) (lf 8892402629997261095088) (lf 125357748158536)) (node (lf 30238650327059) (lf 1477224663142154248) (lf 3326231) (lf 30238650327059)) (node (lf 88858040197222780681601030) (lf 1531274456545771540) (lf 3424615) (lf 88858040197222780681601030)) (node (lf 62126769446929) (lf 128108608413863) (lf 16107462768) (lf 62126769446929))) (node (node (lf 13355901063) (lf 11806208975238779502624) (lf 17181909224) (lf 126458199326806)) (node (lf 10738630792) (lf 1053962173398220994) (lf 3391797) (lf 10738630792)) (node (lf 128104447402149) (lf 1810525) (lf 3449251) (lf 128104447402149)) (node (lf 3959873587) (lf 132506789388457) (lf 13087703092) (lf 3959873587))) (node (node (lf 7379454313395251101828) (lf 1630403) (lf 1153060609606910140) (lf 16644866148)) (node (lf 53330676293649) (lf 16040730831) (lf 3547567) (lf 53330676293649)) (node (lf 7315234853) (lf 745503) (lf 286750) (lf 7315234853)) (node (lf 103366241058964) (lf 62129722662957) (lf 12885450816) (lf 103366241058964)))) (node (node (node (lf 1335431) (lf 4094124085) (lf 1080995317913600174) (lf 15302418532)) (node (lf 46732801122323) (lf 118211393167559) (lf 3318163) (lf 46732801122323)) (node (lf 99517145063557) (lf 8855378520966094717072) (lf 3408225) (lf 99517145063557)) (node (lf 12819226767) (lf 130307766132933) (lf 12080930868) (lf 12819226767))) (node (node (lf 13221666949) (lf 35738356211759) (lf 1007667) (lf 16644636744)) (node (lf 14429642899) (lf 128106595131529) (lf 3227943) (lf 14429642899)) (node (lf 100616656707719) (lf 120960574963860) (lf 3178861) (lf 100616656707719)) (node (lf 132504104607919) (lf 1071983720075411622) (lf 2064547) (lf 132504104607919))) (node (node (lf 40134925950981) (lf 1441187618913386528) (lf 17181909224) (lf 16644751446)) (node (lf 3959644179) (lf 15906513101) (lf 3359031) (lf 3959644179)) (node (lf 1044928033423917192) (lf 123709890978005) (lf 3359103) (lf 1044928033423917192)) (node (lf 12148170899) (lf 136905372803273) (lf 16912908340) (lf 12148170899))) (node (node (lf 95667176464518) (lf 55531042054213) (lf 210014909087806) (lf 16644882534)) (node (lf 123708011454609) (lf 62127843434569) (lf 3408201) (lf 123708011454609)) (node (lf 12684992677) (lf 1843297) (lf 12214255646) (lf 12684992677)) (node (lf 1396146124410372118) (lf 139104396091621) (lf 123158187999296) (lf 1396146124410372118)))) (node (node (node (lf 873787397950718084) (lf 4094074925) (lf 1657386792662171728) (lf 16107044931)) (node (lf 12147925139) (lf 127008023109831) (lf 3514795) (lf 12147925139)) (node (lf 8412490009117514285188) (lf 5704933395) (lf 3514795) (lf 8412490009117514285188)) (node (lf 62125695688745) (lf 1044961022799544484) (lf 1335363) (lf 62125695688745))) (node (node (lf 2617434119) (lf 4362592287) (lf 1666398938913718322) (lf 125358553464916)) (node (lf 118209782145171) (lf 1044949476249731208) (lf 3424553) (lf 118209782145171)) (node (lf 6715398561535624495238) (lf 14430126278) (lf 3408241) (lf 6715398561535624495238)) (node (lf 106114751733905) (lf 128108608659625) (lf 116559507521576) (lf 106114751733905))) (node (node (lf 9731907719) (lf 1153027620231053472) (lf 8255135803) (lf 15033262176)) (node (lf 1318945) (lf 1695823) (lf 3391803) (lf 1318945)) (node (lf 1433773) (lf 139103322218709) (lf 3473791) (lf 1433773)) (node (lf 1387141674136125460) (lf 9150666052579047833768) (lf 109963377180726) (lf 1387141674136125460))) (node (node (lf 7674638256168252833928) (lf 97926090784102505085681668) (lf 141304224686305) (lf 2031851)) (node (lf 1368227) (lf 62127843385361) (lf 3162443) (lf 1368227)) (node (lf 1433647) (lf 123709823778976) (lf 13422362654) (lf 1433647)) (node (lf 104465887019158) (lf 139104127590573) (lf 131954281152576) (lf 104465887019158)))) (node (node (node (lf 4630585349) (lf 106115557138605) (lf 1657386792527724592) (lf 2064579)) (node (lf 14295408773) (lf 1646665) (lf 3326217) (lf 14295408773)) (node (lf 30239321546759) (lf 14698602707) (lf 3457381) (lf 30239321546759)) (node (lf 62126769446957) (lf 1612349146651181094) (lf 15033172003) (lf 62126769446957))) (node (node (lf 11208302727) (lf 106115691405495) (lf 1859795) (lf 131955623329876)) (node (lf 10805764233) (lf 1794253) (lf 3244331) (lf 10805764233)) (node (lf 1333091880732508196) (lf 745555) (lf 3506545) (lf 1333091880732508196)) (node (lf 1466419) (lf 136904835915945) (lf 131952670539816) (lf 1466419))) (node (node (lf 11342520453) (lf 581699) (lf 141304224653501) (lf 16913268832)) (node (lf 35736342749201) (lf 647239) (lf 3440961) (lf 35736342749201)) (node (lf 1532067) (lf 794711) (lf 116557896908816) (lf 1532067)) (node (lf 103366241173668) (lf 1941739) (lf 12214689846) (lf 103366241173668))) (node (node (lf 10134659219) (lf 125908377182341) (lf 141303956119745) (lf 16913399920)) (node (lf 29140078370853) (lf 123709085573265) (lf 3342667) (lf 29140078370853)) (node (lf 4228243495) (lf 6913040483) (lf 15301640222) (lf 4228243495)) (node (lf 94905178124558541550665754) (lf 62129856897103) (lf 13423370312) (lf 94905178124558541550665754))))))
set_option maxRecDepth 65536 in
private def p2691346 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a0e06d82310495 0x1472342c1cb03ed 0x1a1e29b851d8a9a 0x11ba344c551099d) (w 0x204068468b87fa 0x1a3621781ec8103 0x1a3e232843b065d 0xcf2348c5510a9d)) (q (w 0x11cc2f74693851e 0x11fc2fd469588ea 0x137234ac6950cbe 0x152c27c46978a9a) (w 0x1a6e218838a8d33 0x145234ec54d0a05 0x1a5c26345158a2e 0x1a7e148833a8d2f))) (q (q (w 0x762350c01b03b1 0x141e28384970996 0x140c24a850f06e1 0x1a9626e824e8d47) (w 0x932353c2930679 0x11bc2a7849b09b6 0x1aae34484da8d53 0x2aa356c3cf089d)) (q (w 0x6c40b046af8946 0x6e60dc82588363 0x14d2358c4cf03d5 0xf4c22646b38aa2) (w 0x123e24784a48d6b 0x173a24bc4970951 0x13f2252c6430142 0x55415c84c10a16)))) (q (q (q (w 0x55424984c28953 0x1ade18d832e8987 0x58235cc4330715 0x124c25346bb88b6) (w 0x1af60b58160894f 0x5a35fc54d098d 0x11b230dc5ab0c36 0x141c19443f387e6)) (q (w 0x147c29e85048a0f 0x93a282c38b0652 0x1a8c19546c18d2e 0x191407685ec8d87) (w 0x1b1e2a885228d8b 0xfbc21146c98a36 0x1b2e22181f88847 0xd12364c6c90741))) (q (q (w 0xd641ba434588b2 0x1b3e21a83288d9b 0x153a260c4c102a9 0x148c1ce454f8d66) (w 0x1ace1bf83fd0936 0x2bc2b48575002d 0x16422b4c57b0166 0x15d607b80f903f2)) (q (w 0x76a355c6ab0495 0x1b4608181a30d82 0x1374369c2330495 0x7040eb84c7092a) (w 0x1b5611981ea898f 0x1aae11986ab03d5 0x1b5e052808b0185 0x1b6625b854709bd))))) (q (q (q (q (w 0x93236dc3a70899 0x13c2070c0e1046e 0x1b7e28886dd8a8e 0x12fc370c5450911) (w 0x8940b046e38006 0x12de2a384b68dcb 0x13ea372c21d0dc9 0x1b8615c80030dc2)) (q (w 0x1ac2373c1cb03c5 0xd2c1b8449b8936 0x1ba621981ea8d63 0x932375c1c103d5) (w 0x40c1c546ed81ca 0x124624984908ddf 0x1baa249c103027d 0x10c419446f18466))) (q (q (w 0xd2c04983268de7 0x1bde34b824a8deb 0x145c27946f983ae 0x145e137832489e7) (w 0x122624584890005 0xd7c245c3650af5 0x1bee045832a8af7 0x12ea37ec1cb03bd)) (q (w 0x126426a44bb8932 0x1bfe096816089ab 0x552266c4990999 0x1b7c1b846e38dc6) (w 0x1c0e17a82a28e03 0xae225fc4bf02a9 0x8640b044fb89f6 0x14ee29e853a8e0b)))) (q (q (q (w 0x1b7c15147078a26 0x1b7e17a826f06e2 0x13ba384c34b0d85 0x68c249470b8a3a) (w 0x1c3e28e84b48e1b 0x139420f84990a81 0x1c4601681e08933 0x1ac20b7c16f03c1)) (q (w 0x140c19546b185ea 0xe5224ac26b092a 0x120c001450387ee 0x14f425c4483890a) (w 0x12e62a884b2890b 0xd942c544cf899e 0x1bde37b81d48aa3 0x1422389c31b0671))) (q (q (w 0x31a284c2b90d32 0x87c382469980ca 0x1c1618d8330843f 0x1c560ec84330711) (w 0x119c21e816b03bd 0x334254416b82da 0x151c2aa40cd8196 0x55c0ac82428e2f)) (q (w 0xecc1c083ac8e33 0x72c38886fc8e37 0x1c7618f83368e23 0xca6137869b0651) (w 0x87e110867b043d 0x5640e6811703bd 0x11c02481f882b3 0x1c7e1de844c8d37)))))) (q (q (q (q (q (w 0x4e229cc5470a71 0x1b2c0fb87218312 0x1a6c39047238886 0x2d419d81f903ee) (w 0x31c01381e28e43 0x1a1c20c4725813a 0x1ca61fe839c8e4f 0xe72395c3fd0831)) (q (w 0xc041be472d885a 0x1c5c293472f86b2 0x7760ee83988e2f 0x15d2294c53d0a51) (w 0x1c863908575816a 0x148a398c2fd06f5 0xda42c544b98972 0x7e2399c6510a47))) (q (q (w 0x147a39ac33b074e 0x94060451f8a7a 0xecc226453d818a 0x13c629c84f08e6f) (w 0x7d229cc18304ad 0x8fc0b041338266 0x9401381e683eb 0x1cee1f784668e73)) (q (w 0xeb235ec1850d79 0x73435e473d8082 0x1cfe12c81e103ce 0x77a3a0c0a10661) (w 0xc6c3a044418882 0xb3e167837c8e87 0xa16ac2d500d9 0x1a406644918922)))) (q (q (q (w 0x1a606c80d301aa 0x90a066c13503f1 0x4540f140d38402 0x1a140c481f88487) (w 0x13c415347458396 0xa9e17b83fd083a 0x34a278c37f073d 0xad2069c6850e8a)) (q (w 0x5bc0f14295852a 0x1d1e1b980c682df 0x7ea272c4e709c9 0x34c0f047498306) (w 0x69431f474b8396 0x151c29341a58abe 0x151e0f485748a4f 0x5822afc357065d))) (q (q (w 0x95a31fc2230436 0x119a3a4c2410e92 0x78439f843d07be 0x19a239fc22104aa) (w 0x10323a6c63104de 0x99c14e440d87c2 0xa061328280853b 0x4da141c2650505)) (q (w 0x3dc09d413781ee 0x4e607b81388277 0xfe21f0c3e1081d 0x3d408b43df87be) (w 0x46607a8118822f 0xfb21fcc0f50d79 0xf641f543ed87b2 0x49e079812687d7))))) (q (q (q (q (w 0xa32079c0f30251 0x3c4085412984be 0x42e12e827681e3 0x5620b5c22502d5) (w 0x7a4390415982be 0x9de246800282bf 0x1f2001c4870005 0x12f40aa407d8942)) (q (w 0x7fe26b81fe82ab 0xae2146c4f70571 0x13f415c440f89f2 0xae627f82b8890f) (w 0x7fa21bc543086d 0x139c25541ff8a9a 0x1f6273807c891b 0xa320aac54902a9))) (q (q (w 0x152c001428d8a92 0x103e2a5840e8007 0x13aa250c545095d 0x142c24e44ab8a8a) (w 0x9de2858276893b 0x127a243c50b090d 0xb0400b449f89b2 0x9a613480168583)) (q (w 0x5a132c265002d 0x99c00b425b84b6 0xaf615e801684cf 0x5a162c2c5002d) (w 0x183c00b44af8b66 0x135e2ff8016897b 0x5a26cc603002d 0x187c00b44e78bd2)))) (q (q (q (w 0x13de303801689d7 0x5a27cc5d5002d 0x182c00b44fd8c26 0x142e2e3801689ff) (w 0xb1a00bc55d002d 0x2c1634015802a 0x4600882c68017 0x12ba12dc59704b5)) (q (w 0x168c25e42c78b1a 0x12f62cc84d6895f 0x139a26bc59b09b1 0x16bc27544d98b26) (w 0x13ae2ce84f689cf 0x13f227bc59109f1 0x168427f44f98b4a 0x13fe2c7850a89fb))) (q (q (w 0x1c5200bc55b002d 0x1ae40ea450b8206 0x9c08b45438206 0x150a2a2c1e302de) (w 0x186a2a1c6bf0a3a 0x19dc0058011002a 0xc2413d82b68a93 0x2b413242b7878a)) (q (w 0x6140de454b8162 0x153608781e2837b 0x7522adc2fd06e9 0x6cc0fa455d8d82) (w 0x6ce12c8255035a 0x6b40fac24104ad 0x1ca0d6c1b30c7e 0x77a0d9c185031e))))))) (q (q (q (q (q (q (w 0x5640e6858d805a 0x9540b5818502c2 0x42a0acc73f04b2 0xc54370410b89d2) (w 0x1c0415444e9862e 0x79c07e838a8b23 0xcac192808b0862 0x75a2c9c69d0a3a)) (q (w 0x166635f869d0d9e 0x11b4234816d0d75 0x56611081588b37 0x13c22d9c43b0675) (w 0x68c12745c78242 0xf641ed84188bab 0x4141f286e08bd3 0x121c29883ec8bff))) (q (q (w 0x180e09083a08a63 0x7aa303c37f0e51 0x974192460b885e 0x14bc1f5432584c2) (w 0xfaa146c3d9051a 0xe41d043eb82ca 0x5f40bc84f08073 0xe601b803882f3)) (q (w 0x1bf20bec37f070d 0xa441d4460f8442 0x3d401882648c27 0x1ae6142833c8c3f) (w 0x99a35dc45508dd 0x66c26046bd802a 0x44275419b832a 0x192e32580150016)))) (q (q (q (w 0x934360c6d90285 0x1b8625c81428d9f 0x4841c5870f0281 0xb841d0470186fe) (w 0xb86090837f0b8e 0xa0a387c2910569 0x1c56197833105a2 0x119a003c0070136)) (q (w 0x1c4408b409b88b6 0x1a1406987190dfa 0x1bf6005828281a7 0x1c861b1835d090d) (w 0x91a24dc49b0965 0x1b841d046d98db2 0x1b3a370c37f0242 0x6bc0b047298236))) (q (q (w 0x3d40ef41af836a 0xa4c35e41b581f2 0x1a240f646bd851e 0xa4419e473f89b6) (w 0xad401482b08e9f 0xad62c681e08563 0xa4e14980b90679 0xa8a2c6c32104d1)) (q (w 0xc9430042df85be 0x12fc25080f2864b 0x8bc09181ea8ea3 0xb7416c839c8ea7) (w 0x97415185fc85b3 0x59c07842dd84be 0x59e17c837a81e3 0x31a3aac4730895))))) (q (q (q (q (w 0xcca3abc061013a 0x34033475986ae 0x14f406080c50146 0xa2614482a68eb7) (w 0xce2153c03f0e79 0x174063473d816a 0x1d7623a844a80bb 0xcea3afc4710895)) (q (w 0x11323b0c0b50d96 0xc8419c47638792 0xffc143839c8ecb 0x1074383837087ff) (w 0xc41c881168e0f 0x30401e80c68ecf 0x78c0b781168ed3 0xfc40898394822f))) (q (q (w 0xea436d83aa87e3 0x1db61c083948ed7 0xcea3b7c3c30891 0x4d438d47718636) (w 0x1dce238876e8e37 0x1dae1d983810ed5 0xcb22a7c54f082d 0x1c5c23747758636)) (q (w 0x3be07781ac8eef 0xe220d6c0b90ee1 0x7040eb477986fe 0x1df611981ec8ef7) (w 0x1dfe196802f065d 0x187a3c0c7550c39 0x187e0f381e1039e 0x1c0a12dc09d04b5)))) (q (q (q (w 0xc92381c25d04be 0x1b4a192c69d0696 0x24c0eb46d381ca 0x98c12e86ee8f07) (w 0x1e1e17f837a8f0b 0x1ada3c4c4cd0a41 0xef4223435b86b6 0xcbc16883308f17)) (q (w 0x1e3639f824a85a3 0xe723c7c1a10499 0x97c1fe868b0e2e 0x11c19c471784c6) (w 0x1acc28d4047866e 0xa6614c833c8d67 0x1872023c31b008d 0xfbc1ca479188e2))) (q (q (w 0xe1c34384168f27 0x1c0c38586ee8d0f 0xecc30b85b10c1a 0x98c12e83b9077e) (w 0x34610180d08ddf 0x1a3c3ac838f088d 0x14b426a86d4871f 0x1c5c1d2842f088f)) (q (w 0x484131825f07fa 0x11e41bc43a58466 0xb3c236468f81da 0x73c1908088859f) (w 0x26a044c0af012e 0x2cc14c409b87de 0xade03082b68533 0xe5a236c0b30d4d)))))) (q (q (q (q (q (w 0x36c12646a78702 0x18415942318462 0x1c2e10986f880c3 0x16540cf81a30ea1) (w 0x1df2000c0010c2a 0xbdc20e45958382 0x1e0430c4615834e 0x1d461df844c8e2f)) (q (w 0xe7429584f305b9 0x1d661e8844e8a57 0x1a7a3cac1a30839 0x1ad42d8469f8642) (w 0x179c38f8611074a 0x174c30e844b08ea 0x97c1fe852a874b 0x436a452b84c6))) (q (q (w 0x1aec20e842f0332 0x62e9823308de 0x98c12e8415070d 0x139411986ec84c7) (w 0xfec3b5860d04c6 0x1a44279853f0002 0x147427a84d509da 0x14ac30882dd09de)) (q (w 0x1c5c30485fd05ea 0x11d42f385d3074a 0x1ab2000c44b0c3a 0x1e44225426388e2) (w 0x1864000861705bb 0xe96059833c8003 0x1ada23ac029018d 0xc7c19c44f38142)))) (q (q (q (w 0x14fe0e581f889eb 0x15ce30483610ae5 0x18622e9c05b0189 0x1d542b945e7889a) (w 0x1cf400045738c3a 0x110c34d833c8d5b 0x181405a86ad0e46 0x165c1e587370ae6)) (q (w 0x15ce30c85e70002 0x1c4a224c4710891 0x18140008597816a 0xc9430045e786be) (w 0x7dc2218338864b 0x1bb600086ad816a 0xef435a82930271 0xf5238bc44d0312))) (q (q (w 0xb762fe86ef05ba 0xbd406b808b0e11 0x52430b80c50186 0x1c5c2fe82dd07a2) (w 0x405a825d089a 0x18142b986190dda 0x96c373414986be 0x2d409781470eca)) (q (w 0x11f406941478002 0x13ba069c0b507aa 0xee430b8703064a 0x17f42e2814701a6) (w 0x112c22687170292 0x186430086ed0002 0x34e1af86050ae6 0x184430b82f50a55))))) (q (q (q (q (w 0x17f416e86ef07a2 0x185c3598784828f 0x1ad41e786110b62 0x11342e28147077a) (w 0x97c06981f90396 0x15cc3068001016a 0x179c1af86050c32 0x34c3c0860881a7)) (q (w 0x2840f140d38c32 0xa401780c2828f 0xfc02087608293 0x97e1dc844884b7) (w 0xb76088809703c5 0x135a192c0650189 0x18f4008800b002a 0x25c04e84d688fb))) (q (q (w 0xce414d858c8a57 0x7340ef4573867a 0x6a40d8458d8222 0xd4418f83448363) (w 0x10ec0ee846a863f 0x940a541dd887e 0x2d419e4025805a 0x167e1b2859e868b)) (q (w 0x167a2d8c09d0485 0x159e2d685670eaa 0xe2a2cfc0b50675 0x36c12545ad84de) (w 0x159e2b385a88b8b 0x119a2d4c44303c5 0x184a2f3c35907be 0xb4c14045fd8702)))) (q (q (q (w 0x86610c858c85a7 0xf7a1dcc3b90899 0x84c0ed416d82da 0x163602f80c687bf) (w 0xb3a300c0af0d3d 0xc341bd42cf86b2 0xc6c2af460d81d6 0x14ae050852a8c23)) (q (w 0x3ba298c3d90a61 0x73c16e40ef88f2 0x1e18e800685bb 0x7f403c80390dc5) (w 0x4fc0ec81d502f6 0x12ec26686eb03de 0x159c09081c109aa 0x4fc0b181d482f7))) (q (q (w 0x70425d84cd02f6 0x126c09f41638242 0x171c09081790302 0xe403c827682f3) (w 0x7641c581ef0046 0x12cc35f851d0d12 0x7a400081c1096a 0x159c090810306fe)) (q (w 0x133435081628047 0xe60f480010382 0xe24165841507d5 0x4fc01c85210716) (w 0x55429780230282 0x5e41bf81210982 0x171c1ed81030382 0xc6421b40238ace)))))))) (q (q (q (q (q (q (q (w 0xb2c146415588ae 0x120c18a810a82c7 0x58c22b8155086e 0xb2c20a81650046) (w 0x14841c583890542 0xb840f480010072 0xd409f85c707b6 0xdfc09083a10282)) (q (w 0x1e241c540398ace 0x1ba41cf410b83b2 0xc41c882828283 0x3400280a282ab) (w 0x17604e805c800b 0x58e05780970181 0x142a003c2dd000d 0x59429841798a3a))) (q (q (w 0x9220b2c417083a 0x5ee11981c10e7e 0x2aa0c0c4810895 0xde0f681eb006e) (w 0x2ae02280490679 0x7f601e80410679 0x1a2146c2910e39 0x159c2ff40698ace)) (q (w 0xe2b380028543 0x1242165c56709d1 0x159c24442dd8ace 0x9de2b3827685c3) (w 0x130a18cc5670981 0x159c25f43918ace 0xfae2b384a88743 0x17f20cdc5670335)))) (q (q (q (w 0x9dc18c4415876a 0x1206031814a88af 0x49e1d084a1024d 0xae2241c2f50839) (w 0x8ac0cd42dd85ba 0xe7a0cdc24b049e 0x40c0ec422b8866 0x544013814c8913)) (q (w 0x126e076837c8923 0x1e0a250c0f70dfd 0x9b416e44a98426 0xa401780c685bb) (w 0x27c19940298502 0x1fc063427984f2 0x48437544bb818a 0xe8e35c83a2897f))) (q (q (w 0x8a260c2850c0d 0x12fc0ea823902d2 0x1b1c34486bf0382 0x12d428e83890966) (w 0x4fc011c37f0206 0x11602281368713 0x92225ac0b50189 0xc6c3bf44c38426)) (q (w 0x1b2c19c44e986ae 0x148634b82488a17 0xe2609081030711 0x13c2001c0030d5d) (w 0x78225cc4930972 0xd942c2452f8142 0x19ec22584730cb2 0x40c109855c8acf))))) (q (q (q (q (w 0xf9c1f283ea8abb 0x17f629e85728b0b 0x7522ffc2090491 0x10c14e41d58206) (w 0x184e07e83988087 0x3c61c580f1070d 0xe1e08282750715 0x107230bc22d0d75)) (q (w 0xdda31ec2db0806 0x47c17046598616 0x92234bc3a10cf7 0x10141d0469f8346) (w 0xb6e16d82de8d43 0xb7e11a822d0631 0x19da357c72d0d15 0x10b41cf45678ace))) (q (q (w 0x1ace08f82768cef 0x1a7425484350de9 0x105c33944cd899a 0x1b9e119846e8dc7) (w 0xf7a374c1a7083d 0xf1421543df8206 0x11e412c442b87de 0x3dc0b046ed8442)) (q (w 0x7dc0fc823f0482 0x840a246ef8ace 0x3b437646f58036 0x6740cb83a08dff) (w 0x3fc10b81da832f 0x1c0e16f8248833b 0xe4e1c083b10725 0xfe20b0c56702c1)))) (q (q (q (w 0x159c31f43f98ace 0x1b962b386e48c7f 0x562005c5670015 0x159c2cd41598ace) (w 0x462b380108b37 0x1bf200ac5670029 0x159c0d746fd8ace 0x1af62b386bc835f)) (q (w 0x6c2077c56701dd 0x159c25041b18ace 0x159e0d1841e8943 0x56611081b502b1) (w 0x1f238bc01509cd 0x116c2f3407d8192 0x5ac0d8859b0432 0x88437681b90352))) (q (q (w 0x95411f81b08193 0x6c40fa41b984b2 0x6e60dc821b0c7e 0x1c5a0fac3b70d4d) (w 0xc6210cc00b0022 0x31a10dc20b0422 0x71403e445b80c6 0x71611f816080fb)) (q (w 0x322079c17f01e5 0xda42be40c988f2 0x71612081c482ff 0x462064c1b50191) (w 0x5460a58151078e 0x11ba138c27105b9 0x25422b42dd880a 0x1d542e7408f811e)))))) (q (q (q (q (q (w 0x16243aa858a88af 0x179e1af83690afa 0x2c4056875509cd 0x5bc377874a8d4f) (w 0x11ec3ac46ed8396 0xbfc18385488ddf 0x102e20584288e2f 0x10a628b82f50d45)) (q (w 0x139a351c3690b11 0x113238ec05f00b2 0x39421447238796 0x13942a044298696) (w 0x1cfe1f3838c8e5b 0xe5c1ca802f05a5 0x1004091839e805f 0xe56396824c85a7))) (q (q (w 0x7b426886bf0951 0x99a1cfc1c10466 0x60c09d44018d36 0xe7e1cf85e28277) (w 0x152234dc4990491 0x1952396c35106b2 0x1b1c01c47598eaa 0x76408584c504ea)) (q (w 0x704081837f0046 0xe60c2859a8047 0x14122cdc53b0905 0x97413847818866) (w 0x354035806884bb 0x1ae184842a80d3 0x15206ac09b035d 0xec43b6405581ce)))) (q (q (q (w 0x6be393877881cf 0x1baa138c0db0af9 0x8bc08e870d099e 0xff43b585dc8857) (w 0xd942b643fb87f6 0x8061008226899f 0x1d54113c35f02fd 0x12a60e084a88adb)) (q (w 0x75a2b6c56d0d45 0x75e0e082330a42 0x19622d8c1cb0b61 0x11dc03545dd81d6) (w 0x98613082ca80d7 0x161203ec08d00f9 0xf6415042cb87b2 0x32611080c88543))) (q (q (w 0x5fa2c2c4730f15 0x11cc22746598eaa 0x119c0b682588dd7 0x9ec2a580c482db) (w 0x10e42818399055e 0x7141fc83f708ce 0x8fe12c8255047e 0x86a13dc45307d5)) (q (w 0xe66215870d0d66 0x5621fbc5450185 0x14ec26943f981da 0x140e33b868a8873) (w 0x152e0cf81990721 0xa0615582cd0501 0x5e2155c0a50b29 0xb419941798d7e))))) (q (q (q (q (w 0xd441ac847c859b 0x95401c825888fb 0x12440b881188073 0x85418c4119829a) (w 0x85c18c414d841a 0xfa43504171841e 0x65c179841f083a 0x1c640de419789f6)) (q (w 0x11dc1ab8378837b 0x85632c86a2841f 0x84c10bc52103a9 0x7560e081d487d3) (w 0x95c12c81890c7d 0x10941f78118883f 0x83a08cc3bb0942 0x9cc1c5420f81da))) (q (q (w 0xd5c1c74105820a 0x5360a6819a84e7 0x53411781950499 0x37606e8570829b) (w 0x9320cac1b50b1d 0x63c31f419b84e2 0x3a403a825904ae 0x372074c1b700c6)) (q (w 0x120400b40dd81ca 0x2400780f501ee 0xf6c37140178026 0x7c1c640f787b2) (w 0x3ac1bb401f803a 0x6d610985c4831f 0x8be17d83030015 0x9c610980e50ded)))) (q (q (q (w 0x19ba17dc7550bf1 0x3942ae43038eaa 0xe3602781448717 0xe3e10985430d49) (w 0x15da1ddc3650b0d 0xdbc10a442586ca 0x19cc17a80f6842b 0x42c21a850481ef)) (q (w 0xcda240c10304de 0xf4c2de44918636 0x17a407b81a30c56 0xe9c19e40f78ce6) (w 0x12861ee868b0cd6 0x142c25082370b05 0x19cc07b85350d22 0x1d7c32b844d0bea))) (q (q (w 0x19e405a87550eba 0x3de32485df0cea 0x1a5a0b2c53b02c9 0x11ec33f44a1823a) (w 0x68c1c545058cbe 0xea402481368717 0x62429c41378756 0x11a404280d08a43)) (q (w 0x80c04080c2810b 0x21419e82ad08d2 0xd441ba8459063e 0xf8c24c824e8103) (w 0x69c23484650412 0x35c22c80810c9a 0xc242b682ed06f2 0x1b12068c35106ea))))))) (q (q (q (q (q (q (w 0xd441bc836f0102 0x1582068c56d01a2 0xdd418580d10102 0x113a040c56d06a2) (w 0x34632784650842 0x34418f808509e9 0x15b40758081061e 0xde422c82bf0586)) (q (w 0x1112040c35106ea 0x202042c0f901f6 0x15b42ce40d188f2 0x44c0e2825481f7) (w 0xcda0e2c60f0442 0x14740be4203851e 0x5f6137817c855b 0x193a15fc5470b39))) (q (q (w 0x8fc31f8749016a 0x15b4076875508f2 0x28a11fc56d057e 0x30429e82bf802a) (w 0xc2e07680b502ce 0x1d5418fc56d0c9d 0x344397830b06eb 0x11e411f815906ae)) (q (w 0x2405140d181da 0x1a640dc80c90976 0x11e41ab80d100ca 0x3b423c837901da) (w 0x5662b6864a81a3 0xfe207dc54701f5 0x11e407d81b9038a 0x2d43ad41c581da)))) (q (q (q (w 0x6e407781c506ea 0x344347835701f6 0x31a068c47901da 0x112033c0a300ce) (w 0x10fc1d740458a42 0x8c33340a3866e 0x17042e6866f0bc6 0xf5c19b843f072e)) (q (w 0xe5c21f83368047 0x18e41c485d881df 0x18dc2db81a50b92 0xb4077802301f7) (w 0x17320d2c3d70116 0x3bc07d80230126 0xf5c0d280c7004e 0xb9417380450146))) (q (q (w 0x19c005873106f6 0xa43ad80b3015e 0x3b406884790eaa 0x1a3c011c35106b2) (w 0x19e17f872c808b 0x3be23c80ed06f5 0x11e422580670045 0x8e077868f0646)) (q (w 0xd5c23e87870089 0xde401180ed08f2 0x1cb2011c0ed08f2 0xe40c281bb0f0e) (w 0x6540b580d504aa 0x74c37f83f90442 0x11e422580ed0046 0xc1c012806c8047))))) (q (q (q (q (w 0x18fc074841f0366 0x95c00b80c70446 0x1c40db806304b2 0xcf201cc0ed08f2) (w 0x46400280bd053a 0x55c064820f02a2 0x95c0c8852102ba 0x3b401184790352)) (q (w 0xd5c1a882be800b 0x324002830f0936 0x11e4011803901da 0x141ac8378800b) (w 0x1dea002c0ed08f2 0x135c26880930d7e 0x13fc2af81c103da 0x29405784f704d2))) (q (q (w 0x34400280c10ed2 0x964104815b0192 0x11e40d482570452 0x1632002c0ed0046) (w 0x6a42908005004a 0x1601180ed08f2 0x112c16785ab0c7d 0x142a480ed08f2)) (q (w 0x1623c80810896 0x5c413b831700f9 0x106c2a0848d00d2 0x48c092846707c6) (w 0x46c051866f07fa 0x19f433a833d014a 0xff420d402581b2 0x7d4233866f07c6)))) (q (q (q (w 0x11421c81f2808b 0x162433e81c1004a 0x432085e30ac6 0x1734114833d014a) (w 0xe4064844b01a2 0xd5c014834705ae 0x95417382ed06f2 0x8c0b682590326)) (q (w 0xdec17287310576 0x81c23c800501da 0x163401681b10116 0xb0412c82550032) (w 0x2bc05980230c7e 0x11e41bd82e5067a 0x52a012c00501da 0x163401681a90a42))) (q (q (w 0x16ac160802500be 0xb9419e80b3015e 0x3b4011800506f6 0x1522002c4790896) (w 0x140b380810e5e 0x1623c844b01da 0xcda011c443066d 0xfb2012c26704d2)) (q (w 0x112a014c3910a66 0x1d54321403988f6 0x17ac3ae8642808b 0xd94022863480cf) (w 0x14436c8144808b 0x1142bc40718342 0x1f630981da808b 0x98c2d383fd09f1)))))) (q (q (q (q (q (w 0x3c00480130e3e 0x17fc0ca40bd8b5e 0x68c29684b909ca 0x169c11985c70242) (w 0x98c27b84af09f2 0xb1c2a387630e3e 0x4c26c85af0d6a 0x2f605e800f0012)) (q (w 0x5e0c981a7002d 0x24009857509ed 0x12540ee40c9801e 0x10a41b885a30a1e) (w 0xd2c07282f50622 0x14ac2d085a7010a 0x117422f84610116 0x77c0f187550ebe))) (q (q (w 0x3d400780f90896 0xff42cd84d2810b 0xb1c27c84bf0346 0x2400983cb0e6e) (w 0x1302068c233001e 0x15a429a833d0d8e 0xf5400b83650906 0x12f419a839b07fa)) (q (w 0x2400984af0b4e 0xe2c1634017801e 0x12bc00b85a5077e 0x11342d085a701a2) (w 0x13fc0e087550ebe 0x2400784bd010a 0x2f42d780c90026 0x3c004801309b2)))) (q (q (q (w 0x1d541af85a0802f 0x16ac2d780170b3a 0x2161f780e6802f 0xa8a05ec50906d9) (w 0x16ba064c2d9050e 0x2430d80170eba 0x120a004c00f0026 0x24012400f872a)) (q (w 0x4c0ac84e68027 0x2416282bd0582 0x2b405884ea804b 0xb440aa833081a3) (w 0xb32074c1e701ab 0x68c00740ef8062 0x9c3a380ee81f3 0x11ec3b74027813e))) (q (q (w 0x1464266850e81df 0xb4041826681f7 0xcc41b98474805b 0x12fc33840838efe) (w 0x136c33486890e6e 0x48e34a844a8233 0x36c2c5415186de 0x22c11981c10df2)) (q (w 0xc8c25281510426 0x141422541518eaa 0x9220aac75506de 0x7040d182170232) (w 0x55e3aa85228233 0xb4404186b50505 0x1944225831b0e0a 0x5443aa872302ae))))) (q (q (q (q (w 0x170c109811882a3 0x1d54119815102aa 0x5461b486508233 0x162c1b485970ca1) (w 0x4663aa81190bca 0xdcc2c586b702a1 0x1ad4003871d018e 0x46425285cf0896)) (q (w 0x51a003c3230eaa 0x994157808701aa 0xdcc0608769018e 0xcca043c32f0e82) (w 0x51c3b4876706e6 0x110c18e826902de 0x16a40414087810e 0x112c2268087004e))) (q (q (w 0x4642e784a5000e 0x48c3aa85af0646 0x37c3c7400786de 0x20e057833a804f) (w 0x21e35e828f0015 0xff4090822b0da9 0x4663bb85c681ab 0x462015c02b00ed)) (q (w 0x14b426a81210c16 0x115c2e540778b8e 0x149c0a04119899e 0xa6c0d6412389aa) (w 0x51e0e384a08283 0x11bc2ac81230aa9 0x1b1c34886ae8247 0x21c19e415587fa)))) (q (q (q (w 0xcdc142839c82af 0xeb20acc3110862 0xa441c083b5031a 0xaca0adc40d07c2) (w 0x1a34373405b80b6 0x1b60b9806c82bb 0x7e20b3c29b0675 0x14da0b6c1d1016e)) (q (w 0x1fc133416f855a 0x1adc24880470e26 0x106203fc31b0efe 0x7620b7c3fd02de) (w 0x13242ca803700f2 0x5c611981c109a6 0x44e089822503c9 0x16e20b9c0b10199))) (q (q (w 0x3cc0f741858ada 0x2d406840f383da 0xb607a802c81a3 0x20a07ac47304e5) (w 0xf6401440838642 0x1a606c80688053 0x4da06cc2dd0631 0x4de21383ab0306)) (q (w 0x920c1c2fd05d5 0x167c27b418d8016 0x13f20c8c26704d2 0x4da0cac0af0166) (w 0xea408a81110502 0xec41c980e70702 0x17ec049870a81cf 0x3b60e080d701da))))))))) (q (q (q (q (q (q (q (q (w 0x57208ac0070c85 0x14b429484d50aae 0x55426d41378466 0x6961a082ca82bb) (w 0x4c011854d0231 0x30c06380b301da 0x1c32180830e3a 0x112c34a82330b86)) (q (w 0x116a041c73306de 0x20c2f241a981d6 0x181c08d82850ec2 0x185429a86c709e2) (w 0x112c34a81a90aca 0x19a435a863106de 0x19c41fe844d0796 0x1ccc377867f0ea2))) (q (q (w 0x69437340838b86 0xa143b085e505a6 0x181c1ff86170236 0x5bc363869109e2) (w 0x187430a81a70a6a 0x1be20d2c37f07fa 0x173c10980db0382 0x4c2c5823300ba)) (q (w 0x12ec05a80b30bca 0x15940758063018a 0x1d34041808b034a 0x19c433480070c86) (w 0x19fc34a86310796 0x112c35a844d0ea2 0x170c1b787330dde 0x1794109817a800f)))) (q (q (q (w 0x20e05987328027 0x1ce406f82090f19 0x17406381bf0aca 0x139c2c5809d0e4a) (w 0x1a54291865102c6 0x20c052844b06de 0x1a9c0e587248107 0x8cc04140df8232)) (q (w 0xdbc34a80df0bca 0x18c2041c1190896 0x1c7c10480fd00e2 0x6fc33881e103c6) (w 0x1a2428281ed01aa 0x8dc01384db0d8e 0x1c1b7844b0d2a 0x1c605a8732804f))) (q (q (w 0x162c2b280270bca 0x20c06b80eb0176 0x4a013c0a50232 0x68c052802700e2) (w 0xdbc22586950a0a 0x1d942734013800e 0x3b40fe853d0026 0xdbc22586950466)) (q (w 0x4c06240278026 0x112c34a823301da 0x9e399802706de 0x7e411481bf07d1) (w 0x1a5428281a303f6 0x19a4003836f0896 0x68c26140718ec6 0x46c386848509c2))))) (q (q (q (q (w 0x1d8c334800700e2 0xdbc22585050d2a 0x20e11b858a80e3 0x112c1b7869500e2) (w 0x1d34081850680e3 0xa24338871b0cd2 0x7e432881bf0626 0xfc020825b0aca)) (q (w 0x314025863100ae 0x92202bc0c10116 0x7e4109811b0d82 0x12c02b84e703a2) (w 0x12e0d180c50a7a 0x159428580510e51 0x12c06b80eb0e66 0x179403886310106))) (q (q (w 0x1a5428281a3004e 0x4c003836f0896 0x162c0558150804f 0x7e404b809d09ce) (w 0x112c23f81cb0e96 0x12e01381190026 0x1d3402882f70549 0xef439b82850c62)) (q (w 0x1944338844d067a 0x1b1c1b486dd01aa 0x159426d84df0d12 0x35c075824d0b16) (w 0x4c00385050346 0x1a5402585e50466 0x1942003c44b06de 0x25c273852303fa)))) (q (q (q (w 0x1c06280c10a7a 0x45400980270232 0x4e1fe8076800f 0x9e34e851d0651) (w 0x1a02025c7810a0d 0x100202bc65f000e 0x1c60e5809d012e 0x1a0400385510cbd)) (q (w 0xc5418b825c80ef 0x174a041c32b064e 0x4042d640ab8166 0x139413b814c81ab) (w 0xdc42c88519009a 0x3b61dc818081bf 0xb5208ac2970689 0x4642e6414d82ea))) (q (q (w 0x10e17480428233 0x108a0a8c75d00ed 0xd64325417588ee 0x15ec322417b86a2) (w 0x1bd403c8398834b 0x1a240bc84b703da 0x68c26d84dd09be 0x15203cc1c10466)) (q (w 0x159c08f801f05ea 0x147c29d813f028a 0x9340708171090a 0x1274081860500f2) (w 0x70410b821b091e 0x10ac32482330346 0x7c1f28720803f 0x70421582170436)))))) (q (q (q (q (q (w 0x8cc0d186050c92 0x15610681fe803f 0x11541b2803700f6 0x1b540f6811d0596) (w 0x103c251868909ba 0xd8c324860506ba 0x8cc0d1824d09b6 0x71c06c407987ca)) (q (w 0xd8c2438079085e 0xf94302864906ba 0x93426d869107ce 0x1b3a03cc2330346) (w 0x4142508277009a 0x193c18c85850c46 0x10cc0e481c705ba 0x191c3028649085e))) (q (q (w 0x1a4432883e70026 0x93426e851d09b6 0xa8a026c2330346 0x4a419f8437070a) (w 0x11bc171841307d6 0x1a4427283e50c0a 0x12ac26f86dd09b6 0x1ee1f386490742)) (q (w 0x119416582d702f5 0x181403d845108a6 0x1614311847307c6 0x1ee32886470c9e) (w 0x29c150838d05c1 0x181432484fb017a 0xd0c02a40bd87ca 0x115430b8403017a)))) (q (q (q (w 0x4742c2862300f6 0x13436a81ed023e 0x1944009864706de 0x136c348868909ba) (w 0x93426f864f096e 0x1912026c2330346 0x1914072804d00f2 0xe041d883f0809b)) (q (w 0x71c11c81fe80ab 0x11dc366407988aa 0x2f60b3802480f7 0x157c27480990049) (w 0x2cc0b340d98636 0x4160e4814681c3 0x1a12094c75d0cfd 0x94412981e10176))) (q (q (w 0x9209fc44b0396 0x9208bc117012e 0x16e300829100b6 0x1d5c0b180ab0049) (w 0x51e30f8704828b 0x744300832102bd 0x2ac192853d004a 0x2dc01240ab816a)) (q (w 0xf40fd415f8172 0x9f4005403d807e 0xfe003865e8017 0x15ba0b1c7550bc9) (w 0x58c2ed817186ca 0x1c5404c819082f3 0x27c382417b8636 0x1cdc0b3817b0292))))) (q (q (q (q (w 0x920a4c31b0e3e 0x27404b80d1019a 0x1d5400340cd8396 0x3b409f80c6800f) (w 0x2d432685450ada 0x5cc08b809d0dda 0x90409940c78396 0x4ce2b6867e81a3)) (q (w 0x52205ec15f0179 0x8a4138413f816a 0xe9c0fc81fb037e 0x40c05a844d068a) (w 0x5e4004813e8293 0x19940a485f6827f 0x31c08c85bf0cb6 0x1cdc3a88179000e))) (q (q (w 0x1cd2063c1330c9a 0x4ce0af80bd03a2 0x1b2a063c129018d 0x2f605e8025026a) (w 0x5e428586db0679 0x4ca094c179016a 0x87a05ec0bd0642 0x3460e5871101a2)) (q (w 0x4a4076856d0915 0x10c402540ed800e 0x1d74328404b8902 0x15b42c583610267) (w 0x3b609480ed0266 0x45e0e58173022d 0x1d2a094c17f0c89 0x45c06880b5019a)))) (q (q (q (w 0x3360048129066a 0x68c29e80d7071d 0x2d422685ef017a 0x1c7c312826f0eba) (w 0x194c32f856d0c8a 0x2f606681190b76 0x4fc322856d007d 0x5e406380bd0c6a)) (q (w 0x3b400387370ea2 0x9bc081804a817b 0x2f61dc80bc8097 0x37a063c0a501e5) (w 0x10a42c88317009e 0x7a400080e50696 0x7041c5404f85ea 0x840468002819b))) (q (q (w 0xdc2001c2710df2 0x92010c0e501f6 0x1d7401f408d8166 0x7b408281f081a3) (w 0x15c206fc1e90002 0x34405e8233047a 0x1a2426d819a81db 0x16ec12f865b0346)) (q (w 0x6fc15a40f38bde 0x6542ca81ed0232 0x47c04740fb814a 0x844249842b0912) (w 0x7a400081c10416 0xad408c408f8346 0x137c35f84b7011e 0x110c31a824d09ba))))))) (q (q (q (q (q (q (w 0x15cc19c871301ae 0x68c05e86570bfa 0x3ec1d986530412 0x3cc22680bd0412) (w 0x97c32d856d0c8a 0x3a2047c5bb0bde 0x13cc18d80a108c2 0x2741fb40f38896)) (q (w 0x35408240fb8ae6 0x7c40f680190866 0x7a400080a5032a 0x110c07d40d58cae) (w 0x3cc31a80d50672 0x1894226856d0c8a 0x194c0ea81190e3e 0x1a2435f851d0e6e))) (q (q (w 0x23c12484db09ba 0x97c32d81a3017a 0x1d4401f85bb0bde 0x23e07680d1002e) (w 0xfa046c08d0ae5 0x23e04780d58eaa 0x1dfc04c80e104c9 0x3b618d86b70eea)) (q (w 0x23c079c3650ae1 0x40e0a3811881f7 0x41618d8297066d 0x23604680af0ae5) (w 0x3ec047875d0aa1 0x45e153829481f7 0x1cdc04783650afd 0x16d413785b6823f)))) (q (q (q (w 0x97c1dd808e8267 0x160c027413580ee 0xda09fc36504de 0x1e425380cb019e) (w 0xb2c15c81c7041a 0x14ec1ae856707ca 0x136c26e84e10d12 0x3e412684050806)) (q (w 0x8cc09f863b01ca 0xcd405e81e90002 0x68c08f808f05ea 0x31a01bc13501f6) (w 0x9dc19d84d50962 0xa1401a80910a32 0xdc421a8311062e 0x10a436f86c30b22))) (q (q (w 0x16dc09980e50696 0x41cd82f5006e 0x47c05e875103d2 0x109407d808f026a) (w 0x41437e4035811e 0x1c14076835b06a6 0x3ec1228017006a 0x5e03b811f0706)) (q (w 0xde17a80e50e11 0x27c04c80e10049 0x5e00b80350636 0x16e432680cd0231) (w 0x13a01ac56d0142 0x188c324863304de 0x5c0c280bd06be 0x23c03b811f0ea2))))) (q (q (q (q (w 0x3ec01a804f81f6 0x1d4400b80bd011e 0xd603b825f023e 0x97c01a856d0c99) (w 0x193201ac01700ee 0x1dc12f85e7009e 0x110c297404f802e 0x464104844d01d2)) (q (w 0x8cc00f804d0d36 0x188c32682f50346 0xd4027856d0b72 0xdbc03b825f002e) (w 0x2f43a880fb011e 0x63200bc71f023e 0x1be2008c0150022 0xc0400840158416))) (q (q (w 0xf9c08381ae803f 0xc6c1014035833e 0x9d4084810a809b 0x1ee182807a809f) (w 0x462047c1cf0231 0x77c08c409f821a 0x31e0f18118817b 0x462066c1e10231)) (q (w 0x79c08c40a18142 0x25e04b8118819f 0x46204ec09d0231 0x72c08c40e9821e) (w 0x3ee0e6811881db 0x462082c21d0231 0x1d0c08c41078222 0x42e0b581188213)))) (q (q (q (w 0x462086c6e50231 0x1d1408c410f8e96 0x47e12181188223 0x462099c4410231) (w 0x22408c41358b26 0x4fe27981188113 0x46202ec05d0231 0x1bb408c41478b62)) (q (w 0x59e0e982008293 0x462089c1130231 0x14fc08c40e781ce 0x1c6038811882d7) (w 0x4620a2c1450231 0x5c31c405580aa 0xbe400f41198c82 0xa44030805a803f))) (q (q (w 0xcb4236826480b7 0xc6c13c80990012 0x862030c31b065e 0xd5c1a78355009a) (w 0xd64043404d80c2 0x8c063406186a2 0x176075805c810f 0x266398872d06f9)) (q (w 0x1aac3c681250005 0x4e11980128007 0x5ce32787550ca1 0x1a4434586bb04f5) (w 0x6640cf82ef05e6 0x5f40b786870a36 0x5be1fe837f04de 0x5e621784470ced)))))) (q (q (q (q (q (w 0x19da0bdc2330246 0xff426981230a52 0x48a0bfc2330de2 0x692091c1210466) (w 0x23c066417382e6 0x6361b28588830b 0x1d542e141918cba 0xee01d81268337)) (q (w 0x67c20c81690491 0x9b417882a2824f 0xd9c1b582b882d3 0x6a61b285ba834b) (w 0x1baa0acc3fd02b1 0x66c0d441ad8792 0xc1c0c7419b8ad6 0x66e0cd85c0831f))) (q (q (w 0xdd20d4c35907e5 0x56419341af800a 0x53422c846a82b3 0x1cc183871700da) (w 0x1a44281406d80ea 0x1762039c3fd0d8e 0x153c23740758696 0x6c617b86e8829b)) (q (w 0x2cc06180410ee1 0x8bc15941b38142 0x54e0a9819a836f 0x19720dcc00500ed) (w 0x3ec05e41bb81a2 0x41e083819a81f7 0x6e60b981b90375 0x31a0ddc4430199)))) (q (q (q (w 0x40a0dfc097011e 0x1d740c641038366 0x6120d9c1b900ee 0x2d40884185812e) (w 0x2bc059861a8223 0x1040dd833a8373 0x332020c0b30186 0x1c8c0cd40cd887a)) (q (w 0x6cc0a886a28377 0x16602c819a82a3 0x66a057c0af0ec9 0xf140ba414f829e) (w 0x11dc0d441758612 0x6ce00b87588353 0x13a046c0090119 0xf440cd404f812a))) (q (q (w 0x27e04f819a812b 0x66a0e2c3d30335 0xedc0cd41c7878e 0x7361e6819a8397) (w 0x66a0e7c3c10335 0x18c0cd41ab8356 0x196032819a80c7 0x66a02fc05f0335)) (q (w 0x4ac0cd40e981d2 0x4b6096819a8257 0x66a098c1310335 0x52c0cd412f825e) (w 0x4e609e81388297 0x17ca09ec13d07a9 0x18ba0cdc01702a2 0xb0c15d85ab02ae))))) (q (q (q (q (w 0x314058802482af 0xf401241d38976 0x18c062403d83a6 0x45c1588024818b) (w 0xed41c0815b05ce 0x4e208bc291082a 0x714226415b8526 0x142c08d83a283a7)) (q (w 0x5520eac3fd0d8e 0x180408b41d98d72 0x42613f8108822f 0x1df20eec09d023d) (w 0x25422741df814a 0x3a406741e188e2 0x62409c40e9813a 0x74405b816d03ee))) (q (q (w 0x54c09d814e816f 0x2c405680248273 0x2c61798530815b 0x4209dc12102fd) (w 0x1ba0c4c35906a2 0x183414c80a30316 0x92037c2970306 0x42051c2b708da)) (q (w 0x17c01241838e62 0x2e40b5418b80b2 0x152c15c40b9825e 0x7460d58152825f) (w 0x1260a780490271 0xba0f1c0b50a15 0x14f401e402f8266 0x7960a885d0807b)))) (q (q (q (w 0x4fc05084610205 0x4fe1b285788207 0x11aa00ac1c30029 0xd2c09f41c3887a) (w 0x79e004834700fe 0x5c0f4c3650b01 0x1a2415581d883db 0x3405b41ef8466)) (q (w 0x1fc31a400d802e 0x194a05bc0d50012 0x112431283c30096 0x8d4014404b84c6) (w 0x6741ef872b045a 0x136c26285350d3e 0x4ec2ed80b503aa 0x24c025865b0346))) (q (q (w 0x5c32a803f0426 0x121c09787028097 0x14942a980c90c2e 0xff42cc84dd09de) (w 0xff4312803504de 0x194c32d81c506fe 0x12c0dd81e1089a 0xd241a68213007e)) (q (w 0x5c32b86550126 0xd1c05b80d501a6 0x1c640b3403583ce 0x2042ad80108097) (w 0xe7a05bc47700f6 0x31206ac0a5016a 0x184432040c581d6 0x158a097c08b0126)))))))) (q (q (q (q (q (q (q (w 0x185406b819300da 0x136c29a824b0492 0x8cc0f7804307fa 0x3842f1833d0cde) (w 0x13a431780b303fa 0xc6c02680d90b2e 0x2dc33e82130c82 0x3fc09881e28087)) (q (w 0x1a2c0ed83190cde 0x1a4435f848705ba 0x136c26e842f06d6 0x8dc0da86f9002a) (w 0x178c30c86750b12 0x5633e8213098e 0xddc2b184f50e2d 0x35400a80d701c6))) (q (q (w 0x4bc0218349069a 0xd432e8347016e 0xd601a868103ce 0x17e2036c3fd0299) (w 0x4be01a80ff82a2 0x1a020a6c1b90671 0x1fc2f54005800a 0x5442f783470696)) (q (w 0x3ca01ac009006a 0x59e2f7807f82a2 0xd609780070069 0x42097c1af0d01) (w 0x5820cec69309ea 0x2408641618012 0x6d60048400821b 0x182038c00900e1)))) (q (q (q (w 0x75429a40098012 0x7bc26d86d280c3 0x142fc41c58426 0x10e1ab804283b7) (w 0x1a0426284a90c82 0x76c0c8867d03de 0x10720f3c66f0322 0x69c33783fd00c2)) (q (w 0x3142b182f703b6 0x178c33e862f016a 0x1a02030c19103ce 0xc6c07081e781b2) (w 0x1c5c015808c81c3 0x64c2b180630182 0x75c27a80d701c6 0x190404980d5098e))) (q (q (w 0x76c2f1821301c2 0x30c016814a8057 0x1d840c581bd0536 0x3140b681fb03f2) (w 0x18401580b50262 0xae0c881db048a 0x1904016c04701b1 0x137435f84a90d02)) (q (w 0x84c2f185890d06 0x93a023c19103b6 0x162406d823702ba 0x19bc0d18345050a) (w 0x6440ed802b0426 0x79a030c0470cfa 0x2c03e40638282 0x137433386bf07ea))))) (q (q (q (q (w 0x158c071824f0da2 0x1cf4046818f087e 0x19f40d182130e5a 0x2d427a81150022) (w 0x1a0403186410126 0x76c015804700c2 0x17742b1400b8322 0x1a0434980e30e5a)) (q (w 0x190404980d5098e 0x2c0ed8213009a 0xd9c2c4402b8322 0x1cb41bb80d7002a) (w 0x190404986810592 0xc0434981db009a 0xac2f180b5033a 0xa005c1910016))) (q (q (w 0x186419a83650466 0x3fc07281c10426 0x5619180428007 0x1a42c4402b8d02) (w 0x1cb416b860d0ac6 0x19d401a8477016e 0x1a04109800b0c32 0x132c34484970ea6)) (q (w 0x190404984a9098a 0x197407f81c10056 0x5f2001c66f0006 0x199c1f1837f0d92) (w 0x7dc025873b08ce 0x10ec22182850236 0x190419c834503c6 0x18bc0058477002a)))) (q (q (q (w 0x2d433780ff048a 0xe00185e30322 0x1a0200ac72d016d 0x101c03740038006) (w 0x11dc05b872d0057 0x1a0400181910016 0x1600281908007 0x35434980150015)) (q (w 0xc0c8804d0c82 0xe00285f90d02 0x1605480a705c1 0x144c1b1835d02c9) (w 0xdc4361826f04da 0x8cc036400b85ea 0xf641ee80f70bea 0xee30b803a802b))) (q (q (w 0xa1405281370c0d 0xff418d83370e26 0xd940e2856e8087 0x1c4c05a807f008f) (w 0x1be436b878c8097 0x70411980e50426 0x165c02585e10bee 0x544057818b03da)) (q (w 0x24c01b404b8006 0x66c31c866104de 0x3ca01bc1bb002e 0xde0a88037008e) (w 0x1a7436381590cc1 0x1b0c287850d04de 0x30c06b808b06e2 0xdc05a8045096a)))))) (q (q (q (q (q (w 0x2bc0c581bb002e 0xeec001803505ea 0x10c2ed40378096 0x196c00b86550b2e) (w 0x5442f781bb0ca6 0x145c16d82608087 0x13b4280812507ca 0x7bc0bf804f02de)) (q (w 0x9bc1bf81c10466 0x30c28086fa808f 0x11c2ed80b503aa 0x194c021863504de) (w 0x195c32a865b0bde 0x54400b8035006e 0x2bc0c581bb01a6 0xde00180070006))) (q (q (w 0x18c43aa84250c49 0xde00180370087 0x5c2023c13b03d9 0x11e03f80470b2e) (w 0x1fc02380210089 0x8a401e402185ea 0x136c2ea869f01ae 0x176c10980b503aa)) (q (w 0x8432a85ef0276 0x8600b80af02a2 0x8201ec0070005 0xd40018037000e) (w 0xf41dd865a8043 0x8600180430042 0x17ec0a8875502cd 0x7a40d9403582a2)))) (q (q (q (w 0x136a01bc0170ce2 0x84c0d1824f03aa 0xf605a80ab01ae 0x74c01b813b02e2) (w 0x1c2ed4043806a 0x74c01a80370276 0xf400180210086 0x8401b803503a6)) (q (w 0x1c32d40218006 0x8600180210776 0x154201ac0950899 0x1d7c01f40378ebe) (w 0xc0108037806e 0xc18f86808007 0xf609785f88043 0xe001822702e5))) (q (q (w 0xe00180070041 0x17d2010c0330049 0x3dc33c86e7035e 0x1c3a019c3dd07b6) (w 0x72c3b6403f803e 0xce01986568087 0xa3403281cf007d 0xc081844a807f)) (q (w 0xc6c084814d008f 0x1a8a025c00300ee 0x2842bd812901ea 0x1dc025800302e6) (w 0x8cc1fe80f88097 0xc082809a809f 0x18e1fe812280c3 0x1a6012805f0271))))) (q (q (q (q (w 0x19403480490749 0x3ec0b04049839a 0x53c085812b021a 0x196001805902a6) (w 0x3a40a7812d0219 0x194012806900be 0x5e202fc003037e 0x1961fe80630242)) (q (w 0x1b633e81170cde 0x27404b80210105 0x432010c0030116 0x1a4099805903a2) (w 0x6fc0e380850f26 0x5ca02cc003020e 0x1dcc1dd40698bce 0x33a037c18d00ee))) (q (q (w 0x13c0dd402f805e 0x1d8c310804b0232 0x12c03380e50096 0xba027c18d00de) (w 0x1ca017c0030096 0x18a2033c2330242 0x138c28a80670d62 0x6ec0d1824d09b6)) (q (w 0x1bc00b82330ec6 0x13e072818d009e 0x1fa03ec24501b9 0x1d8c0c6404f809e) (w 0xfec03a870680ff 0x1fc2eb82f50096 0x1bc0c681bb0346 0x794072804f03ca)))) (q (q (q (w 0xc05e404f809e 0x1d600180c680df 0x25a03fc003019d 0xc04740838006) (w 0x23e00180ec810b 0x47a049c0030219 0xc09a40958006 0x2260018088812f)) (q (w 0x52204dc003028d 0xc087409d8006 0x29e00180f08143 0x39a054c0030225) (w 0xc0b540ab8006 0x1c60018070817b 0x152060c0030289 0xc02e40558006))) (q (q (w 0x21e001808680bb 0x612061c003020d 0xc06640c78006 0x1060018040819b) (w 0x44204fc003013d 0xc0df40cf8006 0x35e00180e881ab 0x77205cc0030171)) (q (w 0x35402440038006 0x16433e40498186 0x58202cc0770376 0x61c04280830152) (w 0x1ac0ba80a300c2 0x1ae3af865d08ee 0x1d7c075830d0131 0xa142d9408588ee))))))) (q (q (q (q (q (q (w 0x10cc10486030e76 0x7c40f58247014a 0x121434486c709c2 0x68402881430966) (w 0x162406d80850ac6 0x1ac32e84770c5e 0x5cc3af81210466 0x16403b804f0bce)) (q (w 0x1dc0a8875f0bf2 0x196c3aa867c80b3 0x16603b804f00b2 0x1972035c7630cb9) (w 0x13c051c655002e 0x10240b040a580b2 0x19bc02580550156 0xfbc23b806101de))) (q (q (w 0x12e052805900ee 0x72c02f845f005d 0x37a017c0c30086 0x5c33e4043800a) (w 0x12e02580590cda 0x176c2f080ef0bc5 0x1972025c04f0096 0x189202ac04f0376)) (q (w 0x2c202cc04f00d6 0x106422981270c7a 0x18c26d85350f2a 0x68c119806707fa) (w 0x15402c80a300bf 0x17bc02580010706 0xba02ac04f02a2 0xc012402f822e)))) (q (q (q (w 0xa1419e80230166 0xff4237842d073a 0x312001c6c70d22 0x1662b1805d0372) (w 0x18bc00185350c2a 0xff406181bb01aa 0x1d54024866f0096 0x1d542fc8233005e)) (q (w 0x12c2088077035e 0x77c0ec400380aa 0x1b2017c2330d12 0x1c3174049835a) (w 0xe0c02f804900bb 0x15402584110002 0xc0c17d80770006 0x12602a8077035e))) (q (q (w 0x19ea02fc0cb00f1 0x143be81f10392 0xd9c04681970032 0x138429d84db0d12) (w 0x68c11980db049a 0xbbc2018794800b 0xb7421786d48033 0x1a443448233023a)) (q (w 0x18e106805e80c3 0x138429d8019000a 0x162406d824d09ba 0x5c00086750c5e) (w 0x8cc2088049022e 0x6001804b0346 0x402b81af0bf1 0x1540278049002e))))) (q (q (q (q (w 0x58c2f1400180d2 0x402785db0007 0x55401d80728003 0x9201dc69107fa) (w 0x4061809b01aa 0x12603480010172 0x23c04a815f0141 0x6d41a2404b8002)) (q (w 0x13e000808f0136 0x2b402ac0710679 0x914000804b0136 0x36006804e8097) (w 0x3fc025c04b00d1 0x19e11d86ba809f 0x124027800d0bd9 0x5442f380010096))) (q (q (w 0x3614c80248003 0x1fc102809f02c1 0x35c01280830112 0x1d3c0ad80bc8093) (w 0x154050404b819e 0x1bcc1c3404f816a 0xd40c8405584ea 0x5ca01ac1910302)) (q (w 0x1a60c88035008e 0xa2c00dc01b00a5 0x5a424e82a90656 0x105c014831904da) (w 0x1a4436e853b0c2e 0x143428885130d3a 0x69c0cc819f0a1e 0x3941a5870706e2)))) (q (q (q (w 0x199431383fd05ea 0x198c2f886370cc2 0x40f081d3002e 0x3f401385528053) (w 0x334037868b0116 0x9e23581c308a2 0x14e0c881d30849 0x2c14581a70035)) (q (w 0xd2c36f87070b22 0xd8c1ae82b9093e 0x4fc137816f07ca 0xbd41fe80d30466) (w 0x16b400e80a68017 0xec276851b0552 0x12b416f800f0332 0x1a1c1f283e70e42))) (q (q (w 0x1f4005804504de 0xbd41fe837f01a6 0xbd400a81e10776 0xa40f083bb00a6) (w 0x7a40c8803500d2 0x2e0798191002e 0xe4402f855300cd 0x24c0bb83fd034a)) (q (w 0xd1c013800f8412 0x5bc1f383e507c6 0x140401040158466 0x149402081d90192) (w 0x25c012819509de 0x9bc1bf865701ae 0x5400780010ca6 0x5bc1f283e70afa)))))) (q (q (q (q (q (w 0x195c30486530466 0x24c024400f8002 0x176c05c86ad019e 0x11c0578635001e) (w 0x5c32a81d30c4a 0x2c2f781e10cb6 0x5440c8803502e6 0x11341e783ba8017)) (q (w 0x2d404e400f8322 0x18b43af8630802b 0x1da007c191001e 0x1134225813d08e2) (w 0x3c000829f002e 0x196a007c1910016 0x3e0078191006e 0xff4079812102f5))) (q (q (w 0x12a00dc01703d2 0x4f40b8801d816a 0x6c2088017089a 0x40c8800b001e) (w 0x7409e401b82a2 0x42088017089a 0x3c00580130bb6 0x5c00d86550ca6)) (q (w 0x17ba005c0010322 0x64400d800b01a2 0x4333400b82e6 0x2e2f3800a801f) (w 0x2c33280390ccd 0x1c41a240138002 0x340084015802a 0x2040d480d7018e)))) (q (q (q (w 0x2040c1400d88ee 0xbf4205401188ee 0x24c23b818908c6 0x3404981ab016e) (w 0x1d2006c7550cfa 0x2ec05f81b70062 0x240ab80230372 0xa7c04080b70312)) (q (w 0x11dc01c83090132 0x21c05d833c8013 0x1c0437080fd050a 0x624008802b0cde) (w 0xe423b80b700f6 0x24317826f00a2 0x21432085630342 0x178c005802d0072))) (q (q (w 0x343aa867d002a 0x5cc009800b00ee 0x17dc01c85f88013 0x179c005800902a2) (w 0x2c02681728013 0xe001800a801b 0x1cfa008c0650011 0x24402a40138202)) (q (w 0x83400ac3a10086 0x17c00a401781a6 0x4e1358013002e 0x1aa426d842f005d) (w 0x3ac2b181a70462 0x8dc00581730182 0x5600483fd01b6 0x5cc005803f0cdd))))) (q (q (q (w 0x5c00a85e2802f 0x7c009805a802b 0x5cc08c866f051a 0x1a7428e80330cce) (w 0x1374344869100c2 0xc118801109b6 0xdbc00680150346 0x8dc06980090016)) (q (w 0x139411840018002 0xe30a81a70a82 0x14ec0d880630595 0x100c26e84e106ce) (w 0x69c0018231080a 0x34c02e80590012 0x178c0058375001e 0x17400c80048007))) (q (q (w 0x14ec069800b0cde 0x1374031801109c2 0x2411b81a3049a 0x178c005837501b6) (w 0x93426d86910066 0x406d80030346 0x24005836f046e 0x5ca000c58900ee)) (q (w 0x1c0008245009e 0x1d5401e40018016 0x2c000836f00ae 0xdbc02b800b042a) (w 0x16 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2691346 : (runProg 5 (evenMask 217) (s2691346,get4 s2691346 0) p2691346).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h12 h14 h28 h44 h47 h52 h58 h59 h62 h63 h64 h76 h79 h92 h108 h122 h123 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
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
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2691346 := ⟨⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1475 85),Z2813,Z4081⟩,⟨(R u65 Z437 65),Z1760,(R Z3314 u127 127),(R (R Z4165 u60 60) u62 62)⟩,⟨Z896,Z2048,Z3707,Z896⟩,⟨(R u21 Z1144 21),(R u121 Z2516 121),(R Z3974 u79 79),(R u21 Z1144 21)⟩⟩,⟨⟨(R u1 Z43 1),Z1539,Z2897,Z4103⟩,⟨(R u76 Z501 76),Z1822,Z3410,(R u76 Z501 76)⟩,⟨Z945,(R u121 Z2106 121),Z3783,Z945⟩,⟨Z1199,(R (R Z2618 u52 52) u59 59),Z4000,Z1199⟩⟩,⟨⟨(R u65 Z118 65),Z1584,(R u121 Z2943 121),(R Z4121 u60 60)⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),(R u101 Z1894 101),Z3524,(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨(R (R Z1013 u28 28) u52 52),(R u47 (R u37 Z2290 37) 47),Z3832,(R (R Z1013 u28 28) u52 52)⟩,⟨(R u57 Z1239 57),Z2683,(R Z4031 u60 60),(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z182 76),(R u37 (R u1 Z1677 1) 37),Z3200,Z4141⟩,⟨Z787,(R u37 Z1970 37),Z3617,Z787⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u47 Z2389 47),Z3908,(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R Z1337 u92 92) u122 122),(R u101 (R u85 Z2742 85) 101),Z4061,(R (R Z1337 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1500,Z2839,Z4085⟩,⟨Z455,Z1773,Z3321,Z455⟩,⟨Z903,Z2054,Z3752,Z903⟩,⟨(R u85 Z1166 85),(R (R Z2563 u52 52) u58 58),(R (R Z3978 u60 60) u79 79),(R u85 Z1166 85)⟩⟩,⟨⟨(R u65 Z65 65),Z1553,Z2909,Z4107⟩,⟨Z529,(R (R Z1844 u44 44) u52 52),Z3456,Z529⟩,⟨Z959,(R (R Z2141 u44 44) u58 58),Z3789,Z959⟩,⟨Z1213,(R Z2641 u123 123),(R Z4011 u60 60),Z1213⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1628 u28 28) u64 64),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4127⟩,⟨(R u14 Z619 14),Z1905,Z3568,(R u14 Z619 14)⟩,⟨Z1025,(R u14 Z2336 14),Z3866,Z1025⟩,⟨(R u57 Z1251 57),Z2687,Z4039,(R u57 Z1251 57)⟩⟩,⟨⟨(R u14 Z261 14),(R u101 (R u65 Z1703 65) 101),(R Z3207 u122 122),(R Z4146 u62 62)⟩,⟨(R u76 Z820 76),(R u101 Z1997 101),Z3632,(R u76 Z820 76)⟩,⟨(R u21 Z1085 21),(R u63 (R u47 Z2401 47) 63),(R Z3962 u79 79),(R u21 Z1085 21)⟩,⟨Z1341,Z2769,Z4066,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1511,Z2859,Z4089⟩,⟨(R u14 Z477 14),Z1799,Z3327,(R u14 Z477 14)⟩,⟨Z924,Z2064,Z3760,Z924⟩,⟨(R u85 Z1170 85),Z2583,Z3986,(R u85 Z1170 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1559,(R u57 Z2926 57),(R Z4112 u62 62)⟩,⟨(R u76 Z546 76),(R Z1865 u108 108),Z3505,(R u76 Z546 76)⟩,⟨Z971,(R (R Z2167 u108 108) u122 122),Z3816,Z971⟩,⟨Z1219,Z2674,Z4020,Z1219⟩⟩,⟨⟨Z160,Z1642,Z3105,(R Z4131 u62 62)⟩,⟨(R (R (R Z665 u69 69) u78 78) u79 79),(R u101 Z1936 101),Z3574,(R (R (R Z665 u69 69) u78 78) u79 79)⟩,⟨(R Z1040 u92 92),Z2358,Z3881,(R Z1040 u92 92)⟩,⟨(R u121 Z1277 121),Z2691,Z4050,(R u121 Z1277 121)⟩⟩,⟨⟨Z353,Z1727,Z3301,(R Z4152 u62 62)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2022,Z3654,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u85 Z1109 85),(R (R Z2461 u44 44) u64 64),(R Z3966 u79 79),(R u85 Z1109 85)⟩,⟨(R (R Z1366 u28 28) u59 59),Z2792,Z4071,(R (R Z1366 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨Z35,Z1527,(R (R Z2881 u52 52) u64 64),(R Z4097 u60 60)⟩,⟨(R u76 Z489 76),Z1809,Z3339,(R u76 Z489 76)⟩,⟨Z934,(R u57 Z2083 57),Z3764,Z934⟩,⟨Z1191,(R Z2592 u122 122),Z3994,Z1191⟩⟩,⟨⟨(R u1 Z103 1),(R u63 Z1566 63),(R u121 Z2939 121),Z4117⟩,⟨Z558,(R u37 (R Z1888 u5 5) 37),Z3512,Z558⟩,⟨Z985,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3828,Z985⟩,⟨Z1226,Z2678,Z4024,Z1226⟩⟩,⟨⟨(R u76 Z175 76),(R Z1658 u92 92),(R u121 Z3137 121),Z4136⟩,⟨(R u14 Z779 14),(R u37 Z1959 37),Z3613,(R u14 Z779 14)⟩,⟨(R u85 Z1062 85),Z2369,Z3886,(R u85 Z1062 85)⟩,⟨(R (R Z1312 u28 28) u58 58),(R u37 (R u21 Z2710 21) 37),Z4054,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z408 1),Z1753,Z3306,(R Z4158 u62 62)⟩,⟨(R u85 (R u65 Z873 65) 85),Z2042,Z3663,(R u85 (R u65 Z873 65) 85)⟩,⟨(R u21 Z1130 21),(R (R Z2484 u108 108) u111 111),(R Z3970 u79 79),(R u21 Z1130 21)⟩,⟨(R (R Z1391 u92 92) u123 123),Z2802,(R Z4076 u60 60),(R (R Z1391 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1481 85),(R u63 Z2814 63),Z4082⟩,⟨(R u65 Z440 65),Z1761,Z3317,(R u65 Z440 65)⟩,⟨Z898,Z2049,Z3708,Z898⟩,⟨(R u85 Z1156 85),Z2541,(R Z3975 u79 79),(R u85 Z1156 85)⟩⟩,⟨⟨(R u1 Z44 1),Z1541,Z2906,Z4104⟩,⟨(R Z510 u78 78),(R (R Z1839 u44 44) u52 52),Z3424,(R Z510 u78 78)⟩,⟨Z954,Z2117,Z3784,Z954⟩,⟨Z1200,(R (R Z2619 u52 52) u59 59),Z4002,Z1200⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1603 u79 79) u127 127),(R u121 Z2944 121),(R Z4122 u62 62)⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),(R u101 Z1895 101),Z3525,(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨(R (R Z1014 u28 28) u52 52),(R u47 (R u37 Z2291 37) 47),Z3841,(R (R Z1014 u28 28) u52 52)⟩,⟨(R u57 Z1242 57),Z2684,(R Z4032 u62 62),(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z184 76),(R u37 (R u1 Z1678 1) 37),Z3204,Z4142⟩,⟨(R u14 Z791 14),(R u47 (R u37 Z1972 37) 47),Z3618,(R u14 Z791 14)⟩,⟨(R u21 Z1078 21),(R u63 (R u47 Z2390 47) 63),(R Z3915 u60 60),(R u21 Z1078 21)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2753,(R Z4062 u60 60),(R (R Z1338 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1501,Z2842,Z4086⟩,⟨Z459,Z1775,Z3322,Z459⟩,⟨Z904,Z2055,Z3756,Z904⟩,⟨(R u85 Z1167 85),(R (R Z2565 u52 52) u58 58),(R (R Z3979 u62 62) u79 79),(R u85 Z1167 85)⟩⟩,⟨⟨(R u65 Z66 65),Z1554,Z2911,Z4108⟩,⟨(R Z534 u12 12),Z1845,Z3458,(R Z534 u12 12)⟩,⟨Z968,(R (R Z2143 u44 44) u58 58),Z3791,Z968⟩,⟨Z1215,(R Z2642 u123 123),(R Z4012 u60 60),Z1215⟩⟩,⟨⟨Z141,(R (R Z1629 u28 28) u64 64),(R (R (R (R Z3101 u92 92) u108 108) u122 122) u123 123),Z4128⟩,⟨(R u14 Z621 14),(R u37 Z1911 37),Z3569,(R u14 Z621 14)⟩,⟨(R Z1036 u92 92),(R u14 Z2342 14),Z3868,(R Z1036 u92 92)⟩,⟨(R u121 Z1265 121),Z2688,Z4041,(R u121 Z1265 121)⟩⟩,⟨⟨(R u14 Z262 14),Z1712,(R Z3209 u122 122),Z4148⟩,⟨(R u76 Z821 76),(R Z2009 u111 111),Z3645,(R u76 Z821 76)⟩,⟨(R u85 Z1103 85),(R u63 (R u47 Z2402 47) 63),(R Z3963 u79 79),(R u85 Z1103 85)⟩,⟨(R (R Z1363 u28 28) u59 59),(R Z2777 u62 62),Z4068,(R (R Z1363 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u14 Z1512 14),Z2862,Z4090⟩,⟨(R u14 Z478 14),Z1800,Z3328,(R u14 Z478 14)⟩,⟨Z927,(R u57 Z2067 57),Z3761,Z927⟩,⟨Z1182,(R Z2588 u122 122),Z3988,Z1182⟩⟩,⟨⟨Z88,(R u63 Z1560 63),(R u57 Z2927 57),Z4114⟩,⟨(R u76 Z547 76),(R Z1866 u108 108),Z3508,(R u76 Z547 76)⟩,⟨Z980,(R (R Z2169 u108 108) u122 122),Z3817,Z980⟩,⟨Z1222,Z2675,Z4021,Z1222⟩⟩,⟨⟨(R Z162 u12 12),Z1648,(R u63 (R u57 Z3117 57) 63),Z4133⟩,⟨(R u14 Z694 14),(R u101 Z1937 101),Z3577,(R u14 Z694 14)⟩,⟨(R Z1041 u92 92),Z2361,Z3882,(R Z1041 u92 92)⟩,⟨Z1288,Z2693,Z4051,Z1288⟩⟩,⟨⟨Z400,Z1728,Z3302,Z4154⟩,⟨(R u21 (R u1 Z842 1) 21),Z2023,Z3658,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u85 Z1110 85),Z2477,(R Z3967 u79 79),(R u85 Z1110 85)⟩,⟨(R Z1367 u59 59),Z2793,Z4072,(R Z1367 u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1530,(R Z2882 u52 52),(R Z4098 u60 60)⟩,⟨Z495,Z1811,Z3341,Z495⟩,⟨Z936,(R u121 Z2093 121),Z3775,Z936⟩,⟨Z1193,Z2594,Z3996,Z1193⟩⟩,⟨⟨(R u1 Z104 1),(R u63 Z1569 63),(R u121 Z2940 121),Z4118⟩,⟨(R u76 Z592 76),(R u101 Z1889 101),Z3515,(R u76 Z592 76)⟩,⟨Z988,(R (R Z2220 u108 108) u123 123),Z3829,Z988⟩,⟨Z1231,Z2680,Z4025,Z1231⟩⟩,⟨⟨(R u76 Z176 76),Z1659,(R u121 Z3138 121),Z4137⟩,⟨(R u14 Z780 14),(R u47 (R u37 Z1960 37) 47),Z3614,(R u14 Z780 14)⟩,⟨(R u85 Z1065 85),Z2372,Z3899,(R u85 Z1065 85)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u37 (R u21 Z2716 21) 37),Z4056,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z417 1),Z1754,Z3307,(R Z4159 u62 62)⟩,⟨(R u85 (R u65 Z875 65) 85),Z2043,Z3665,(R u85 (R u65 Z875 65) 85)⟩,⟨(R u21 Z1131 21),(R (R Z2486 u108 108) u111 111),(R Z3971 u79 79),(R u21 Z1131 21)⟩,⟨(R (R Z1392 u92 92) u123 123),Z2806,(R Z4077 u62 62),(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1487 85),(R u63 Z2815 63),Z4083⟩,⟨(R u65 Z443 65),Z1765,Z3318,(R u65 Z443 65)⟩,⟨Z899,Z2051,Z3712,Z899⟩,⟨(R u85 Z1157 85),Z2547,(R Z3976 u79 79),(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z63 65),Z1544,Z2907,Z4105⟩,⟨Z512,(R Z1841 u52 52),Z3428,Z512⟩,⟨Z956,(R (R Z2138 u44 44) u58 58),Z3786,Z956⟩,⟨Z1201,(R Z2620 u59 59),Z4004,Z1201⟩⟩,⟨⟨(R u65 Z128 65),Z1606,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4124⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),(R u101 Z1898 101),Z3563,(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨(R (R Z1015 u28 28) u52 52),(R Z2325 u111 111),Z3854,(R (R Z1015 u28 28) u52 52)⟩,⟨(R u57 Z1245 57),Z2685,Z4036,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z187 76),(R u101 (R u65 Z1692 65) 101),(R Z3205 u122 122),Z4144⟩,⟨(R u14 Z793 14),(R u101 Z1985 101),Z3619,(R u14 Z793 14)⟩,⟨(R u21 Z1080 21),(R u63 (R u47 Z2392 47) 63),(R Z3916 u62 62),(R u21 Z1080 21)⟩,⟨(R Z1339 u122 122),Z2765,(R Z4063 u62 62),(R Z1339 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u14 Z1503 14),(R Z2853 u127 127),Z4087⟩,⟨(R u14 Z465 14),Z1791,Z3325,(R u14 Z465 14)⟩,⟨Z920,Z2057,Z3758,Z920⟩,⟨(R u85 Z1168 85),(R (R Z2567 u52 52) u58 58),Z3982,(R u85 Z1168 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u63 Z1557 63),(R u57 Z2923 57),Z4110⟩,⟨(R u76 Z541 76),Z1851,Z3495,(R u76 Z541 76)⟩,⟨Z969,(R (R Z2164 u108 108) u122 122),Z3792,Z969⟩,⟨Z1216,(R Z2644 u123 123),(R Z4013 u62 62),Z1216⟩⟩,⟨⟨Z151,(R (R Z1631 u28 28) u64 64),(R (R (R (R Z3102 u92 92) u108 108) u122 122) u123 123),Z4129⟩,⟨(R u14 Z622 14),(R u101 Z1932 101),Z3570,(R u14 Z622 14)⟩,⟨(R Z1037 u92 92),(R u14 Z2347 14),Z3875,(R Z1037 u92 92)⟩,⟨(R u121 Z1268 121),Z2689,(R Z4047 u60 60),(R u121 Z1268 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z1723,(R Z3210 u122 122),Z4150⟩,⟨(R u76 Z822 76),Z2011,Z3652,(R u76 Z822 76)⟩,⟨(R u85 Z1106 85),(R u47 Z2404 47),(R Z3964 u79 79),(R u85 Z1106 85)⟩,⟨(R (R Z1364 u28 28) u59 59),(R Z2778 u62 62),Z4069,(R (R Z1364 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u14 Z1514 14),Z2863,Z4091⟩,⟨Z479,Z1801,Z3331,Z479⟩,⟨Z929,(R u57 Z2070 57),Z3762,Z929⟩,⟨Z1187,(R Z2589 u122 122),Z3989,Z1187⟩⟩,⟨⟨(R u1 Z92 1),(R u63 Z1562 63),(R u57 Z2928 57),Z4115⟩,⟨(R u76 Z548 76),(R Z1869 u108 108),Z3509,(R u76 Z548 76)⟩,⟨Z982,Z2170,Z3826,Z982⟩,⟨Z1223,Z2676,Z4022,Z1223⟩⟩,⟨⟨(R Z163 u12 12),(R Z1655 u92 92),(R u63 (R u57 Z3118 57) 63),Z4134⟩,⟨(R u14 Z697 14),(R u101 Z1941 101),Z3579,(R u14 Z697 14)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2366,Z3883,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2696,Z4052,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨Z404,Z1732,Z3303,(R Z4156 u60 60)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2028,Z3660,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1112 85),(R (R Z2482 u108 108) u111 111),(R Z3968 u79 79),(R u85 Z1112 85)⟩,⟨(R (R Z1389 u92 92) u123 123),Z2796,Z4073,(R (R Z1389 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1533,(R (R Z2884 u52 52) u64 64),(R Z4099 u62 62)⟩,⟨(R u76 Z499 76),Z1814,Z3357,(R u76 Z499 76)⟩,⟨Z941,(R u121 Z2100 121),Z3776,Z941⟩,⟨Z1195,(R (R Z2615 u52 52) u59 59),Z3998,Z1195⟩⟩,⟨⟨(R u65 Z116 65),(R u63 Z1572 63),(R u121 Z2941 121),Z4119⟩,⟨(R u76 Z593 76),(R u101 Z1890 101),Z3517,(R u76 Z593 76)⟩,⟨Z989,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3830,Z989⟩,⟨Z1232,Z2681,Z4028,Z1232⟩⟩,⟨⟨(R u76 Z178 76),(R u37 (R u1 Z1666 1) 37),Z3188,(R Z4138 u60 60)⟩,⟨(R u14 Z781 14),(R u37 Z1961 37),Z3615,(R u14 Z781 14)⟩,⟨(R u85 Z1066 85),(R u63 (R u47 Z2385 47) 63),Z3905,(R u85 Z1066 85)⟩,⟨Z1331,(R u37 (R u21 Z2720 21) 37),Z4058,Z1331⟩⟩,⟨⟨Z429,Z1757,Z3308,(R Z4162 u60 60)⟩,⟨Z883,Z2045,Z3668,Z883⟩,⟨(R u21 Z1133 21),(R Z2487 u108 108),(R Z3972 u79 79),(R u21 Z1133 21)⟩,⟨(R u21 Z1449 21),(R u63 Z2811 63),Z4079,(R u21 Z1449 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1488 85),Z2838,Z4084⟩,⟨(R u65 Z446 65),Z1771,Z3319,(R u65 Z446 65)⟩,⟨Z901,Z2052,Z3713,Z901⟩,⟨(R u85 Z1159 85),(R (R Z2562 u52 52) u58 58),(R Z3977 u79 79),(R u85 Z1159 85)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1547 u78 78),Z2908,Z4106⟩,⟨Z524,(R (R Z1843 u44 44) u52 52),Z3430,Z524⟩,⟨Z957,(R (R Z2140 u44 44) u58 58),Z3787,Z957⟩,⟨Z1202,Z2630,Z4010,Z1202⟩⟩,⟨⟨(R u65 Z129 65),(R Z1627 u28 28),(R (R (R Z3099 u108 108) u122 122) u123 123),Z4126⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R u101 (R Z1904 u69 69) 101),Z3564,(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z1019,Z2329,Z3861,Z1019⟩,⟨(R u57 Z1248 57),Z2686,Z4037,(R u57 Z1248 57)⟩⟩,⟨⟨Z190,(R u101 (R u65 Z1698 65) 101),(R Z3206 u122 122),(R Z4145 u60 60)⟩,⟨Z797,(R u101 Z1987 101),Z3620,Z797⟩,⟨(R u21 Z1083 21),(R u63 (R u47 Z2398 47) 63),(R Z3961 u79 79),(R u21 Z1083 21)⟩,⟨(R (R Z1340 u92 92) u122 122),Z2766,Z4065,(R (R Z1340 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u14 Z1506 14),(R Z2856 u127 127),Z4088⟩,⟨Z469,Z1796,Z3326,Z469⟩,⟨Z923,Z2060,Z3759,Z923⟩,⟨(R u85 Z1169 85),Z2579,Z3984,(R u85 Z1169 85)⟩⟩,⟨⟨(R u65 Z70 65),Z1558,(R u57 Z2925 57),(R Z4111 u60 60)⟩,⟨(R u76 Z542 76),Z1860,Z3501,(R u76 Z542 76)⟩,⟨Z970,(R (R Z2166 u108 108) u122 122),Z3810,Z970⟩,⟨Z1217,(R Z2646 u123 123),(R Z4014 u62 62),Z1217⟩⟩,⟨⟨Z157,(R (R Z1632 u28 28) u64 64),(R (R (R Z3104 u92 92) u108 108) u122 122),(R Z4130 u60 60)⟩,⟨(R u14 Z624 14),(R u101 Z1934 101),Z3572,(R u14 Z624 14)⟩,⟨(R Z1039 u92 92),Z2356,Z3880,(R Z1039 u92 92)⟩,⟨(R u121 Z1271 121),Z2690,(R Z4048 u62 62),(R u121 Z1271 121)⟩⟩,⟨⟨(R (R Z347 u69 69) u79 79),Z1726,(R (R u63 (R Z3233 u59 59) 63) u64 64),(R Z4151 u60 60)⟩,⟨Z823,Z2017,Z3653,Z823⟩,⟨(R u85 Z1107 85),Z2435,(R Z3965 u79 79),(R u85 Z1107 85)⟩,⟨(R (R Z1365 u28 28) u59 59),Z2790,Z4070,(R (R Z1365 u28 28) u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u14 Z1517 14),(R (R Z2880 u52 52) u64 64),Z4095⟩,⟨(R u76 Z488 76),Z1808,Z3337,(R u76 Z488 76)⟩,⟨Z932,(R u57 Z2074 57),Z3763,Z932⟩,⟨Z1189,(R Z2591 u122 122),Z3991,Z1189⟩⟩,⟨⟨(R u1 Z102 1),(R u63 Z1563 63),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4116⟩,⟨Z554,(R Z1870 u108 108),Z3510,Z554⟩,⟨Z983,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3827,Z983⟩,⟨Z1225,Z2677,Z4023,Z1225⟩⟩,⟨⟨(R u76 Z172 76),(R Z1657 u92 92),(R u57 Z3124 57),Z4135⟩,⟨Z777,Z1958,Z3591,Z777⟩,⟨(R u85 Z1060 85),Z2367,Z3884,(R u85 Z1060 85)⟩,⟨(R (R Z1311 u28 28) u58 58),Z2698,Z4053,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨Z405,Z1734,Z3304,(R Z4157 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2030,Z3661,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1129,(R (R Z2483 u108 108) u111 111),(R Z3969 u79 79),Z1129⟩,⟨(R (R Z1390 u92 92) u123 123),Z2797,Z4075,(R (R Z1390 u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1537,(R (R Z2885 u52 52) u64 64),(R Z4100 u62 62)⟩,⟨(R u76 Z500 76),Z1818,Z3359,(R u76 Z500 76)⟩,⟨Z944,(R u121 Z2102 121),Z3780,Z944⟩,⟨Z1197,(R (R Z2616 u52 52) u59 59),Z3999,Z1197⟩⟩,⟨⟨(R u65 Z117 65),Z1580,(R u121 Z2942 121),Z4120⟩,⟨(R u76 Z596 76),(R u101 Z1891 101),Z3521,(R u76 Z596 76)⟩,⟨(R (R Z1011 u28 28) u52 52),(R u47 (R u37 Z2287 37) 47),Z3831,(R (R Z1011 u28 28) u52 52)⟩,⟨Z1235,Z2682,Z4030,Z1235⟩⟩,⟨⟨(R u76 Z181 76),(R u37 (R u1 Z1672 1) 37),Z3199,(R Z4139 u62 62)⟩,⟨Z785,(R u47 (R u37 Z1969 37) 47),Z3616,Z785⟩,⟨(R u85 Z1069 85),(R u63 (R u47 Z2388 47) 63),Z3907,(R u85 Z1069 85)⟩,⟨(R (R Z1336 u92 92) u122 122),(R u101 (R u85 Z2736 85) 101),Z4059,(R (R Z1336 u92 92) u122 122)⟩⟩,⟨⟨(R u65 Z434 65),Z1758,Z3309,(R Z4163 u62 62)⟩,⟨Z894,Z2046,Z3670,Z894⟩,⟨(R u21 Z1140 21),(R u57 Z2490 57),(R Z3973 u79 79),(R u21 Z1140 21)⟩,⟨Z1470,Z2812,Z4080,Z1470⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2691346 ok2691346)
