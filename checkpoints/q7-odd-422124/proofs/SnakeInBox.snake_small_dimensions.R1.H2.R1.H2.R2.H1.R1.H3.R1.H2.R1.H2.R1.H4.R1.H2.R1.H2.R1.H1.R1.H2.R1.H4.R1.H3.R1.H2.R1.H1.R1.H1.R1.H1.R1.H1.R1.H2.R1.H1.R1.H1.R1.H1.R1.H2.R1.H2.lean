import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2566788 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1597526) (lf 548869) (lf 548869)) (lf 3691307015) (lf 8707854109071898083468) (lf 3416479)) (node (lf 918828892453707908) (lf 62126769446959) (lf 9224371956933029675162) (lf 3522881)) (node (lf 100615582834823) (lf 9076653868811560468630) (lf 129757540286628) (lf 3383707)) (node (lf 18144022437905) (lf 96718788228421268288241712) (lf 1007715) (lf 12080021539))) (node (node (node (lf 2483101701) (lf 2064470) (lf 2483101701) (lf 2483101701)) (lf 89464347826477860678582308) (lf 7583965263) (lf 3473689)) (node (lf 10403094675) (lf 106114751766673) (lf 1826911) (lf 3391829)) (node (lf 119307817394327) (lf 12550824091) (lf 1974505) (lf 131951059927056)) (node (lf 87046201075363972919820304) (lf 1613893) (lf 17114783927) (lf 16107462768))) (node (node (lf 1543626759) (lf 1053944579064430754) (lf 119860928987282) (lf 3408169)) (node (lf 1946329093) (lf 12282388627) (lf 123710025097375) (lf 3408225)) (node (lf 102814874558611) (lf 69823350956079) (lf 139104396091565) (lf 15771828248)) (node (lf 123708011454621) (lf 7047094341) (lf 16980590828) (lf 139649252048936))) (node (node (lf 1677860873) (lf 3154436111) (lf 729175) (lf 3522869)) (node (lf 47830836387863) (lf 1499191) (lf 123710025179345) (lf 3408241)) (node (lf 990879889489035404) (lf 140200686117023) (lf 111225898279995991999184976) (lf 16912711708)) (node (lf 29139809902597) (lf 1925339) (lf 1148555359906676926) (lf 123157516910646)))) (node (node (node (node (lf 548883) (lf 1925187) (lf 548883) (lf 548883)) (lf 100616656707719) (lf 7449747535) (lf 3547567)) (node (lf 96217938927759) (lf 35737416572945) (lf 6510321741) (lf 3424585)) (node (lf 819742003734659206) (lf 35737953558569) (lf 7047012391) (lf 3506559)) (node (lf 53328528793617) (lf 96718788228420168508112928) (lf 2056439) (lf 12885426211))) (node (node (node (lf 11074084997) (lf 131956428636256) (lf 11074084997) (lf 11074084997)) (lf 89464347826477860678565896) (lf 5436448785) (lf 3277083)) (node (lf 14161240211) (lf 132503030800529) (lf 53332690001999) (lf 3359063)) (node (lf 720660063086346376) (lf 35738222026781) (lf 893035) (lf 86871619387416)) (node (lf 123705863954589) (lf 112163408068740) (lf 2015448) (lf 17046986878))) (node (node (lf 10134560903) (lf 3288702989) (lf 1531287651155116052) (lf 3522857)) (node (lf 86321931657363) (lf 33538661720085) (lf 1008928926708908190) (lf 3514795)) (node (lf 981886983818403986) (lf 69823216672815) (lf 8523751535) (lf 86871887822876)) (node (lf 123708011454609) (lf 12101532535098593296452) (lf 2089087) (lf 13087703092))) (node (node (lf 92918464454791) (lf 91277957943850287122137102) (lf 5973401625) (lf 3506487)) (node (lf 30238650327059) (lf 34638307581975) (lf 1013431976714764496) (lf 3506545)) (node (lf 88521357615255) (lf 105015642808479) (lf 111225898279995991730552880) (lf 98966650126366)) (node (lf 99517145063557) (lf 7315529805) (lf 70927023743041) (lf 16912924726)))) (node (node (node (node (lf 1335429) (lf 2064451) (lf 1335429) (lf 1335429)) (lf 783718705347707014) (lf 7449862223) (lf 3522835)) (node (lf 82209907429036952849055752) (lf 106114751783081) (lf 139103322218715) (lf 3162443)) (node (lf 18143619768329) (lf 35737953542169) (lf 1612345847780524070) (lf 9663963152)) (node (lf 53328528777241) (lf 106115624206496) (lf 2056419) (lf 1335363))) (node (node (node (lf 13221601413) (lf 16108052592) (lf 13221601413) (lf 13221601413)) (lf 1044928033423917192) (lf 7583965201) (lf 3359007)) (node (lf 29139004465171) (lf 3691421747) (lf 69825498701855) (lf 3490135)) (node (lf 972865490711134344) (lf 33538661785629) (lf 1941739) (lf 98966247473176)) (node (lf 106113677910161) (lf 5839052807) (lf 8523833435) (lf 11274838056))) (node (node (lf 7305658333200028598407) (lf 11879686309) (lf 52232641372183) (lf 3309867)) (node (lf 99516071190661) (lf 93091568007182266614972436) (lf 70925010313249) (lf 3424615)) (node (lf 33537319477269) (lf 106115691405495) (lf 69826572574767) (lf 98966515908636)) (node (lf 417827) (lf 12101532535098593280008) (lf 14093889002893577404510) (lf 15772057652))) (node (node (lf 92919001391241) (lf 12819226791) (lf 6510288921) (lf 3277119)) (node (lf 47832446984199) (lf 11437260579666835849238) (lf 1013430876934635680) (lf 3539315)) (node (lf 8191210140627843104918) (lf 9371810785588751483038) (lf 132507057856689) (lf 10603905054)) (node (lf 12148056197) (lf 100344827939109294114897932) (lf 3187075) (lf 12885606464)))) (node (node (node (node (lf 1597575) (lf 15033172054) (lf 1597575) (lf 1597575)) (lf 31339370061863) (lf 16040845519) (lf 3326231)) (node (lf 7674638256168252850312) (lf 132504104607919) (lf 123709890863261) (lf 3342667)) (node (lf 84628054252196339615170568) (lf 4228358203) (lf 925801) (lf 105562780467216)) (node (lf 35736342700049) (lf 581699) (lf 1126035161941164210) (lf 15033720928))) (node (node (node (lf 7231862348606289805445) (lf 17047576702) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 10994736881380318609442) (lf 132506252353741) (lf 3227941)) (node (lf 29138736029701) (lf 12282405043) (lf 52232641437727) (lf 3277149)) (node (lf 10404369013426366930962) (lf 69823350956091) (lf 1941613) (lf 13087473688)) (node (lf 106113677893785) (lf 5436399685) (lf 16980599003) (lf 11275165736))) (node (node (lf 22541666164741) (lf 1433647) (lf 1540279456911376406) (lf 3391797)) (node (lf 1237015) (lf 12148162708) (lf 106390194929471084095471648) (lf 3309933)) (node (lf 121506572230805) (lf 106115691372703) (lf 140203773255855) (lf 10469687324)) (node (lf 1466531) (lf 1794253) (lf 14093884496544365527102) (lf 105565330604086))) (node (node (lf 112710479126669) (lf 16040452239) (lf 6376104027) (lf 3408193)) (node (lf 87421443301523) (lf 1107989974220161190) (lf 15906709669) (lf 3219847)) (node (lf 1318945) (lf 35738356260897) (lf 1085497268139327664) (lf 16912728094)) (node (lf 30239321546759) (lf 14832738501) (lf 3260675) (lf 131954281152576))))) (node (node (node (node (node (lf 286727) (lf 15033172035) (lf 286727) (lf 286727)) (lf 88858040197222780681601030) (lf 1695823) (lf 3449251)) (node (lf 1171471) (lf 35737416605737) (lf 1810525) (lf 3547567)) (node (lf 100615985488019) (lf 35737953558581) (lf 129757942939812) (lf 3408255)) (node (lf 35736342749209) (lf 96718788228421268288241696) (lf 1007667) (lf 12080930868))) (node (node (node (lf 2483200005) (lf 17046683734) (lf 2483200005) (lf 2483200005)) (lf 89464347790445215167578120) (lf 62128917192783) (lf 3490073)) (node (lf 10403111059) (lf 132504104607917) (lf 53332690034775) (lf 3473749)) (node (lf 119307280507017) (lf 16845856923) (lf 16175145129) (lf 16912613392)) (node (lf 88521357631641) (lf 630853) (lf 16577798361) (lf 2064419))) (node (node (lf 2617434119) (lf 1417261) (lf 6241689621) (lf 3424553)) (node (lf 3557007381) (lf 6863008549520194945170) (lf 140202833862815) (lf 3440993)) (node (lf 102815008776339) (lf 69823350956063) (lf 16980484301) (lf 131951596797976)) (node (lf 106113677861009) (lf 5436383241) (lf 16980590812) (lf 100067638165556))) (node (node (lf 2751602697) (lf 7449468967) (lf 5973401625) (lf 3359031)) (node (lf 30238247673863) (lf 34638441930803) (lf 123710025179297) (lf 3441009)) (node (lf 86441664369572614550798358) (lf 105015911309471) (lf 111225898279995991999184944) (lf 139648446742556)) (node (lf 10773096719422698307588) (lf 1053962173398220994) (lf 1148553160883421374) (lf 12214689846)))) (node (node (node (node (lf 9518817198302440767492) (lf 1925315) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 100617059360903) (lf 5436465167) (lf 3383707)) (node (lf 113810124972175) (lf 62126769446953) (lf 6510321693) (lf 3457353)) (node (lf 1253401) (lf 35737953558553) (lf 7449894951) (lf 3539327)) (node (lf 53330676293663) (lf 12953567408) (lf 2023651) (lf 12886237248))) (node (node (node (lf 13221568645) (lf 16913268832) (lf 13221568645) (lf 13221568645)) (lf 97318121824393) (lf 62128917192781) (lf 3293467)) (node (lf 7748434236364146507923) (lf 132504104607889) (lf 69825498701911) (lf 3408215)) (node (lf 7969714099905612644488) (lf 35738221977645) (lf 909419) (lf 10200834072)) (node (lf 88521357598865) (lf 1630279) (lf 16510681304) (lf 98967321215016))) (node (node (lf 11208302727) (lf 7315267629) (lf 1531287650886516756) (lf 3195179)) (node (lf 99516071190675) (lf 93089501971846011145191444) (lf 1144036915530023070) (lf 3539297)) (node (lf 981886983952621714) (lf 69823216672799) (lf 7584211023) (lf 10469269532)) (node (lf 1335331) (lf 12101460473105837752328) (lf 70927023726655) (lf 12080300084))) (node (node (lf 92919001325703) (lf 11879702695) (lf 794713) (lf 3522871)) (node (lf 47832446984211) (lf 11437260579666835947558) (lf 1013431976714764448) (lf 3539313)) (node (lf 122606352326811) (lf 140200551833775) (lf 111225898279994892218925104) (lf 100066161770526)) (node (lf 12148088997) (lf 6241755205) (lf 70927023611969) (lf 139650191573046)))) (node (node (node (node (lf 1597573) (lf 2064579) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 100949364644900102929432590) (lf 3178773)) (node (lf 6493974569610265067656) (lf 97318524493969) (lf 123709890977949) (lf 3244363)) (node (lf 31337759285257) (lf 31339638497305) (lf 1612349146718060582) (lf 92368640737296)) (node (lf 35736342732817) (lf 12953452704) (lf 2056371) (lf 704547))) (node (node (node (lf 11074183301) (lf 2064491) (lf 11074183301) (lf 11074183301)) (lf 1044931881915957384) (lf 62128917192721) (lf 3522847)) (node (lf 3556941843) (lf 3959857203) (lf 69825364451415) (lf 3539287)) (node (lf 972865490711117960) (lf 11658630518499585654812) (lf 1958123) (lf 100065759117336)) (node (lf 123705863954577) (lf 581639) (lf 8523833403) (lf 13087604776))) (node (node (lf 1122313) (lf 11879686285) (lf 1540282755513507910) (lf 3326251)) (node (lf 99516339626117) (lf 93091568025196665124454420) (lf 106390194929471084095537232) (lf 3457383)) (node (lf 51131384602653) (lf 106115691405471) (lf 8523735119) (lf 100066027552796)) (node (lf 811043) (lf 12175328519692063703106) (lf 14093889002893577404478) (lf 131953475846196))) (node (node (lf 756683911430455428) (lf 11745419407) (lf 15101272217) (lf 3326271)) (node (lf 84022336846697872777953286) (lf 11437260579116744491030) (lf 1859683) (lf 3252619)) (node (lf 8191210140627843104910) (lf 9371806279240076607646) (lf 1085498367919587536) (lf 123155906297886)) (node (lf 1368103) (lf 14027432133) (lf 3195139) (lf 123158187999296)))) (node (node (node (node (lf 1335443) (lf 876630) (lf 1335443) (lf 1335443)) (lf 31338833174537) (lf 16040714383) (lf 3375385)) (node (lf 1543675923) (lf 106114751766697) (lf 139103322218653) (lf 3391821)) (node (lf 84628054252200188107210760) (lf 12819325107) (lf 7584161833) (lf 9664225296)) (node (lf 53328528744465) (lf 811075) (lf 958517) (lf 1925155))) (node (node (node (lf 1543577607) (lf 16913399920) (lf 1543577607) (lf 1543577607)) (lf 1433773) (lf 123709085556881) (lf 3309861)) (node (lf 1677893637) (lf 12550840499) (lf 69825364418591) (lf 3342685)) (node (lf 87421711769747) (lf 35738356211759) (lf 62129722466349) (lf 10201251864)) (node (lf 123705863938201) (lf 7047012421) (lf 16980598971) (lf 15771959336))) (node (node (lf 1677795333) (lf 3288719399) (lf 1540282755446259734) (lf 3424565)) (node (lf 30238247673875) (lf 99517749035156) (lf 106390194929471083827036192) (lf 3342701)) (node (lf 121506572181645) (lf 140200686117047) (lf 1080995317913600174) (lf 123155772080156)) (node (lf 1859747) (lf 1695939) (lf 1148555360443678942) (lf 12214362166))) (node (node (lf 95118293049477) (lf 1450033) (lf 14967087323) (lf 3440961)) (node (lf 100615582834835) (lf 1107989974220161174) (lf 129757943185604) (lf 3342715)) (node (lf 18144022470681) (lf 70922862583865) (lf 1007733) (lf 139648580960286)) (node (lf 3691323431) (lf 15906480325) (lf 3293443) (lf 16913006656))))) (node (node (node (node (node (lf 548871) (lf 15033983072) (lf 548871) (lf 548871)) (lf 100617059377319) (lf 5436465223) (lf 3482023)) (node (lf 87420906365063) (lf 62125695672361) (lf 6510321755) (lf 3375433)) (node (lf 100615985488007) (lf 31339772813353) (lf 7047241767) (lf 3441023)) (node (lf 53328528793625) (lf 96718788228421268288176160) (lf 811059) (lf 12214255651))) (node (node (node (lf 4630814725) (lf 15033262176) (lf 4630814725) (lf 4630814725)) (lf 89464347826474012186542088) (lf 6510223437) (lf 3522841)) (node (lf 14161207443) (lf 106114751733905) (lf 69825498701915) (lf 3490133)) (node (lf 119307817394325) (lf 1126004372998078618) (lf 1908905) (lf 139647641436176)) (node (lf 88521357631633) (lf 5167947781) (lf 16510681304) (lf 2064547))) (node (node (lf 79187223900077411688054791) (lf 3288703013) (lf 1531287651155116100) (lf 3457321)) (node (lf 3556941829) (lf 1482805) (lf 140202699612319) (lf 3473761)) (node (lf 981871590655615122) (lf 69823216705591) (lf 16980484269) (lf 16912678936)) (node (lf 123705863905425) (lf 7046995977) (lf 139105000063196) (lf 105565196386356))) (node (node (lf 2751668233) (lf 4228243471) (lf 6510288983) (lf 3408183)) (node (lf 47830433718279) (lf 34638441930791) (lf 123709890961617) (lf 3457393)) (node (lf 86441664369572614550798350) (lf 140200551866551) (lf 111225344864161882050265136) (lf 10603487262)) (node (lf 10773132750418740527108) (lf 1679437) (lf 9408965512754617893054) (lf 15772074038)))) (node (node (node (node (lf 1106053) (lf 16107044931) (lf 1106053) (lf 1106053)) (lf 6715398561535624495238) (lf 6375989319) (lf 3457287)) (node (lf 113810124955783) (lf 62125695639569) (lf 53332555702301) (lf 3490121)) (node (lf 18143619768341) (lf 31339772715033) (lf 1612349146718289990) (lf 83572547584016)) (node (lf 18143888220177) (lf 12953567392) (lf 2023635) (lf 548899))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (lf 128104447402121) (lf 7584096337) (lf 3326235)) (node (lf 1220629) (lf 8855234388183685070992) (lf 53332690001951) (lf 3424599)) (node (lf 972865490711134356) (lf 35738221977629) (lf 876643) (lf 10939990040)) (node (lf 106113677910169) (lf 5839118407) (lf 1900760) (lf 100066832859176))) (node (node (lf 11208351879) (lf 4094009381) (lf 1531287651154952212) (lf 3244331)) (node (lf 86321931657349) (lf 93091568025198314593337380) (lf 1843297) (lf 3359079)) (node (lf 1286173) (lf 96111964126363120197550110) (lf 7584210991) (lf 10940022812)) (node (lf 303139) (lf 12101532535097922191368) (lf 69827243532351) (lf 123157382692916))) (node (node (lf 84122371432581) (lf 12819243183) (lf 6510288921) (lf 3211577)) (node (lf 47830836371463) (lf 11437260579666835947542) (lf 1013431976714698912) (lf 3359091)) (node (lf 122606352326807) (lf 140200551833759) (lf 132507192107241) (lf 105563719991326)) (node (lf 11342749829) (lf 7315628109) (lf 70926084087873) (lf 12885450816)))) (node (node (node (node (lf 1204359) (lf 17046683715) (lf 1204359) (lf 1204359)) (lf 31338833174565) (lf 14966989007) (lf 3211543)) (node (lf 7674566190327676371080) (lf 132503030849705) (lf 139103053766813) (lf 3260747)) (node (lf 84628054144109948558278664) (lf 35737953443865) (lf 1612349146315407398) (lf 98965710602256)) (node (lf 53328528777233) (lf 1597507) (lf 1859763) (lf 1335382))) (node (node (node (lf 13221666949) (lf 2064619) (lf 13221666949) (lf 13221666949)) (lf 1044931881915941000) (lf 132506252353743) (lf 3244321)) (node (lf 29139004497941) (lf 3557187603) (lf 52232909938719) (lf 3178845)) (node (lf 1269787) (lf 1564735) (lf 1925347) (lf 105563317338136)) (node (lf 123708011454623) (lf 5839118407) (lf 13946306040904549089338) (lf 11274993704))) (node (node (lf 22541666164743) (lf 15906250925) (lf 12617996333166656798742) (lf 3457327)) (node (lf 702645114753925252) (lf 93091568025198314593222676) (lf 106389051217826615441096736) (lf 3506535)) (node (lf 85837127663781805736280084) (lf 140200686117051) (lf 8523735087) (lf 105563585773596)) (node (lf 1351843) (lf 1695949) (lf 14093889002893577273406) (lf 16912908340))) (node (node (lf 756688309476966532) (lf 16040452263) (lf 15034163352) (lf 3350935)) (node (lf 84023517438318590189256710) (lf 105015642742935) (lf 15906709731) (lf 3449251)) (node (lf 8191210140627843072142) (lf 1581121) (lf 1085498367919587504) (lf 10604077086)) (node (lf 30239724216359) (lf 14832771277) (lf 3227907) (lf 12885778496)))) (node (node (node (node (lf 1597587) (lf 1925206) (lf 1597587) (lf 1597587)) (lf 31338833158153) (lf 1712209) (lf 3408153)) (node (lf 10109040946669330530323) (lf 97318390276241) (lf 139103053652125) (lf 3359055)) (node (lf 84628054252200188107194376) (lf 12819325083) (lf 860201) (lf 9664380944)) (node (lf 53330676293657) (lf 1614019) (lf 2089207) (lf 1335403))) (node (node (node (lf 2617319431) (lf 139654083887216) (lf 2617319431) (lf 2617319431)) (lf 1532077) (lf 132506252353681) (lf 3309863)) (node (lf 3556974613) (lf 12148170899) (lf 140202833862875) (lf 3318163)) (node (lf 102815008792731) (lf 35738356211743) (lf 1639370194860736556) (lf 123155503644696)) (node (lf 106113677893777) (lf 4765294601) (lf 17114816699) (lf 131952670539816))) (node (node (lf 2751537157) (lf 4228259887) (lf 1777753) (lf 3473717)) (node (lf 47830433718291) (lf 99517749035156) (lf 106390194929469984315408416) (lf 3285391)) (node (lf 990879889489084564) (lf 106115691307167) (lf 1974385) (lf 10469859356)) (node (lf 1351717) (lf 1794255) (lf 1148555360443678910) (lf 13087719478))) (node (node (lf 918828891648401540) (lf 35737416622121) (lf 14832853147) (lf 3473729)) (node (lf 87421443301511) (lf 1107986125593821334) (lf 129757943185572) (lf 3416479)) (node (lf 35736342749213) (lf 35738221944865) (lf 958563) (lf 11274616867)) (node (lf 2751782919) (lf 15906611405) (lf 3326211) (lf 139650862661696))))) (node (node (node (node (node (lf 286739) (lf 876611) (lf 286739) (lf 286739)) (lf 96218610196615) (lf 6376005711) (lf 3514795)) (node (lf 113809185431687) (lf 62126769446957) (lf 6241869853) (lf 3408201)) (node (lf 711652314142883974) (lf 31339772813337) (lf 7449944103) (lf 3473791)) (node (lf 35736342749201) (lf 96718788228421268019740704) (lf 1666398940121808946) (lf 12215148598))) (node (node (node (lf 10000343173) (lf 15772418144) (lf 10000343173) (lf 10000343173)) (lf 89464347826477860678582280) (lf 7583965261) (lf 3244315)) (node (lf 12013756563) (lf 132504104607913) (lf 53332690034719) (lf 3539285)) (node (lf 119307817394313) (lf 35738222026805) (lf 16175145129) (lf 85772107743256)) (node (lf 106113677910173) (lf 565253) (lf 2015464) (lf 17046683683))) (node (node (lf 9597689991) (lf 4094042157) (lf 1531274456746983444) (lf 3506473)) (node (lf 83417800140907063963435012) (lf 31339638464533) (lf 140202699514015) (lf 3490145)) (node (lf 981886983952629915) (lf 69823216705567) (lf 1957999) (lf 139648178307096)) (node (lf 123708011454617) (lf 7047094281) (lf 16980476124) (lf 12080144436))) (node (node (lf 84122371432583) (lf 7449468943) (lf 53332287348761) (lf 3473719)) (node (lf 47832447000599) (lf 31339772698647) (lf 123709890961569) (lf 3482023)) (node (lf 86441664369572614550765582) (lf 140200551866527) (lf 111225898279995991998988336) (lf 92369580261406)) (node (lf 11611218085) (lf 6241787981) (lf 70927023743073) (lf 131953610063926)))) (node (node (node (node (lf 1204357) (lf 16107724912) (lf 1204357) (lf 1204357)) (lf 819750800968704162) (lf 5302181903) (lf 3490065)) (node (lf 82209907429036952849072136) (lf 62126769446929) (lf 12839366271999406604316) (lf 3539273)) (node (lf 13745439023113) (lf 35737953542185) (lf 1612349146718289958) (lf 86871082516496)) (node (lf 35736342732825) (lf 106115624206496) (lf 2023603) (lf 1597475))) (node (node (node (lf 11074117765) (lf 16107044971) (lf 11074117765) (lf 11074117765)) (lf 792726454291169416) (lf 6510223377) (lf 3440925)) (node (lf 1677893651) (lf 1466419) (lf 69825498701903) (lf 3473751)) (node (lf 972861642219094152) (lf 35738221912093) (lf 1007723) (lf 92369177608216)) (node (lf 123705863954585) (lf 712775) (lf 2056315) (lf 105564391079976))) (node (node (lf 11208417415) (lf 7315234853) (lf 12544308438262711091220) (lf 3260715)) (node (lf 99516339658901) (lf 93091568025198314593337364) (lf 53332690051105) (lf 3408231)) (node (lf 51129237069845) (lf 96114251527134608856825886) (lf 69826572574799) (lf 92369446043676)) (node (lf 319523) (lf 12101532535098593296392) (lf 69826438225983) (lf 12080472116))) (node (node (lf 92919001325701) (lf 16040468655) (lf 729113) (lf 3178813)) (node (lf 47832447049751) (lf 11437233557518980268054) (lf 1013431976446263456) (lf 3391859)) (node (lf 8191075032088930599054) (lf 140200551768223) (lf 132507192107185) (lf 10603749406)) (node (lf 12148121765) (lf 7315496973) (lf 3162371) (lf 13087801408)))) (node (node (node (node (lf 1335431) (lf 17047249022) (lf 1335431) (lf 1335431)) (lf 22542605918217) (lf 16040730831) (lf 3277079)) (node (lf 7674638256168252850316) (lf 106114751783057) (lf 139103322218701) (lf 3293515)) (node (lf 84628054252200188107210772) (lf 11511056563710617518104) (lf 1908841) (lf 100065222246416)) (node (lf 53330676293661) (lf 565315) (lf 1728691) (lf 15033172003))) (node (node (node (lf 13221798021) (lf 17046683755) (lf 13221798021) (lf 13221798021)) (lf 483363) (lf 123709085573265) (lf 3178789)) (node (lf 1946361877) (lf 3691405331) (lf 69825364418639) (lf 3244381)) (node (lf 17044376608787) (lf 35738356244535) (lf 2056427) (lf 10201096216)) (node (lf 88521223381137) (lf 5839052807) (lf 17114833147) (lf 123156577386536))) (node (node (lf 2751537159) (lf 15906218149) (lf 1540282755513507862) (lf 3375413)) (node (lf 810733704834072708) (lf 12148162724) (lf 106390194929471084095537184) (lf 3539303)) (node (lf 121506840682651) (lf 106115691372719) (lf 140203907735727) (lf 10469531676)) (node (lf 1368227) (lf 1679555) (lf 14093889002892771967038) (lf 139650057355316))) (node (node (lf 86321394720901) (lf 16040583343) (lf 1794139) (lf 3375425)) (node (lf 84023517546404981246148614) (lf 855784546461073558) (lf 15638225061) (lf 3187075)) (node (lf 8191210140077751713934) (lf 35738356260913) (lf 1085498367650955440) (lf 131951999451166)) (node (lf 3154452519) (lf 15906513101) (lf 3252619) (lf 15772155968)))) (node (node (node (node (lf 873787397950718084) (lf 16107044950) (lf 873787397950718084) (lf 873787397950718084)) (lf 57728186064937) (lf 6510223439) (lf 3424537)) (node (lf 10134659219) (lf 132503030833321) (lf 1008927827197264028) (lf 3375445)) (node (lf 119307280507029) (lf 16845889723) (lf 7584161833) (lf 123154966773776)) (node (lf 53330676293649) (lf 1728707) (lf 2023607) (lf 16107044899))) (node (node (node (lf 4764803079) (lf 17047715966) (lf 4764803079) (lf 4764803079)) (lf 1532079) (lf 1080978823360118928) (lf 3375401)) (node (lf 29139004465157) (lf 12550856883) (lf 123710025195679) (lf 3375457)) (node (lf 120407194837147) (lf 69823350956087) (lf 16980517101) (lf 10201423896)) (node (lf 123705863938193) (lf 7047094343) (lf 139105000063196) (lf 16912810024))) (node (node (lf 22541666230281) (lf 7449485359) (lf 6510288983) (lf 3506485)) (node (lf 30238650343447) (lf 12148048020) (lf 123710025212121) (lf 3375473)) (node (lf 990878240020267148) (lf 140200686117039) (lf 62129856716849) (lf 131951865233436)) (node (lf 29140078370853) (lf 1794243) (lf 1148555360443547838) (lf 12214517814))) (node (node (lf 918828892453732493) (lf 62125695688745) (lf 16846119067) (lf 3506497)) (node (lf 100615985504407) (lf 1107989974220062870) (lf 127558517031076) (lf 3359103)) (node (lf 53328528793629) (lf 96716463925156082222497824) (lf 958515) (lf 11275624488)) (node (lf 3691372583) (lf 14832738445) (lf 3350935) (lf 704579))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x114a2dac52f0b69 0x114a420c3af08ca 0x7a421c3b50952 0xbfa422c06700da) (w 0x1b0a17bc2f70b1e 0xbea17fc61f0dea 0x7a416f48478572 0xd7c120484981a6)) (q (w 0x2f4167435f86aa 0x2136158859b1097 0x1a14427c7010d51 0x14741e6845510a3) (w 0x16141774853875e 0x181c36986690a22 0x115435786b10c0a 0x18161d7851d03f6))) (q (q (w 0x186c42ac7010cc5 0xac408b82ed10af 0x7d41754859817a 0x19340f182390692) (w 0x17d42f885f70c6e 0x45a31bc00b0bde 0x174a42dc0e708c6 0x186a42ec5e90a92)) (q (w 0x218622b885f909e 0x1754431c58305d9 0x180c30387050cd2 0xf8a301c6ad0d62) (w 0xbb2432c4c1097e 0x16fa433c0ef0562 0x118422448698b6e 0x32c068801e90d7)))) (q (q (q (w 0x21be38086fe90db 0x21c607c80fd003d 0x1184439c0ef08b1 0x21de301845690eb) (w 0x118443cc0ef0976 0x1f5443487d690f7 0x1f4c29f87d490d3 0x16a42c485be90fb)) (q (w 0x1fec0da877890ff 0x6bc09848819056 0xd4c1ae82409107 0x221e2db85c2910b) (w 0x222635487010d3d 0x18be32d86f50c5d 0x1dca32dc6fd0cf1 0x1afa445c1c7035a))) (q (q (w 0x223e37f888d8e02 0x2224225489189b6 0x182c37685869127 0x22561b782408ddb) (w 0x225e36986e70d5d 0xbda44cc8550cad 0xdb417d489b86da 0x1bf4350489d8b42)) (q (w 0x1eba450c6c1113f 0x14fc27d48a38a4a 0x223644686a8914b 0x223422948a789aa) (w 0x1b1e36486c69153 0xe1426d88ab8cfe 0x22be32d8658915b 0x22c63fe889d0fb1))))) (q (q (q (q (w 0x1752459c5b70b81 0x1c0433b48b5867e 0x22e630a80f2916f 0xb6245dc8550ced) (w 0xa6c12048bd8b1e 0x23062ce85a6917f 0x986132826105d5 0x5ba461c2a70725)) (q (w 0x198c17548c58346 0xb542bf82ca918f 0xb562ce88228597 0x1b34464c7010dbd) (w 0x23362cf85aa9197 0x1702467c53f0b8d 0x22ec1c348d18b26 0x23560f582d691a7))) (q (q (w 0xf4c32886bd0d2d 0x82417e48d78472 0x236e2cf85a891b3 0xe42207c40f08a5) (w 0x170a46ec1ad06c2 0x17fc32948df8906 0x16ec12046538472 0x3cc2ff861891c3)) (q (w 0x1866128824081e7 0x197a471c6fd0cb1 0xb44472c6a50d92 0xc0c474c44b11cf) (w 0x1372475c59b0562 0xd9412048ed9142 0x22de45b86fe91df 0x1a92227c8ed089d)))) (q (q (q (w 0x166c47446a58d92 0x1f340e387c491e3 0x20640e387f091e7 0x6ec0dc87f291eb) (w 0x6ec0d1877291ef 0x23ee29c85c691f3 0xd4c47ec2550481 0x1c0436648ff86ba)) (q (w 0x240e2d885d49203 0xbf2482c53f0ae5 0xbf2483c58d0b2e 0x194411c49098b42) (w 0x242e2ce85a88ca3 0x24360d784c309dd 0x170a464c8c90dfd 0x16242e1490f8936))) (q (q (w 0x200443887709223 0xae416c49138f2a 0x40407d801e922b 0xe4a48bc8170fd6) (w 0x1dc04949198372 0x246e19f82ea8127 0x247632186f50cf5 0x181e30386b108a5)) (q (w 0xcfc25582eb0cd2 0x248637a86ac923f 0x249622989238e0a 0x12ac48f8583116a) (w 0x62c1a18386916b 0x1b0c37a8688923f 0x16dc2ed46c3879e 0x24a6031870c924f)))))) (q (q (q (q (q (w 0x2c32686f30be9 0x190e37a86429257 0xb6a496c2b10599 0x12ac229492f8572) (w 0x1a8437e86869263 0x24d62a184fc9267 0xc0c49bc2b105d5 0x24ee44785d49273)) (q (w 0x134a2fec5ff0bf9 0x1ac22ffc7090d8e 0x24fe334893d8d92 0x24524a0c2bf0481) (w 0xcfc49c494381a6 0x1ccc4238730928b 0x122c0618448928f 0x17ac45a49498b36))) (q (q (w 0x252e1a8838c916b 0x135a454c8a909ad 0x26438c48a19142 0x253e4578382929b) (w 0x10b426e4951859e 0x255644684d692a7 0xbba2dec5bd0481 0x1b243464957927e)) (q (w 0x89c1e7864712b3 0x256e145851f085a 0xe4a312c6090c49 0x10cc26d495d834e) (w 0x258605b875092bf 0x17d62fb85f50015 0x24c22fbc60b118d 0x231e224860b9112)))) (q (q (q (w 0x258e138826b0715 0xe3a4b2c6a10891 0x4f40b8496784d6 0x25ae15c82d692d3) (w 0x89c324c6090c91 0x19ae304866a92db 0xc2c48d496f85d6 0x10b428f83ce92e3)) (q (w 0xb424bac06512e7 0x25de05e83070562 0x8e2304c6090cc1 0x7bc4b546619256) (w 0x7741d084fe9257 0x25ee21683c892f3 0xbaa326c64d0471 0x1941e6497d8b0a))) (q (q (w 0x1a4e34983d292ff 0x1b144c0c6e70dc9 0x261626e856b1307 0x196632c86fd0c39) (w 0x1d24c3c03305b1 0x2f416849898052 0xd2c42c498b8b36 0x234c4b8498d81be)) (q (w 0x1b9c34548d3867e 0x25824b8c6210d17 0x29c1614961817a 0x25c64b8811c8587) (w 0xe1a4c7c9330895 0x25c44b949918cf6 0x151427e499380ca 0x265e06f82f0932b))))) (q (q (q (q (w 0x26660ce81910ea9 0x18724cdc5830ba9 0x1224222499d913e 0x17c42f7800a933f) (w 0x17c630089648bdf 0x18063b0848b0891 0x18844b2c6e70c89 0x216c42f84589343)) (q (w 0x255c22c49a381ce 0x269e07382b1134b 0x45a2dec5370b79 0x262a4d4c449133a) (w 0x1eb24d5c1cd03a2 0x1eba4d6c7d9062a 0x26b64d6830b061a 0x24c230fc6f50c3d))) (q (q (w 0x17724aac4ab12aa 0x196c35049af8b6e 0x26c6070876a8cb7 0x1f024d9c0650239) (w 0x2aa4dac7b50956 0x22ac26e49b78276 0x166c24588c69157 0x26ee24587609373)) (q (w 0x26e24dec4410b31 0x5041b849b98186 0x1c0431f43718276 0x262331c663137f) (w 0xd2c43d49c180e2 0x23b6476894890f7 0xcf449c49c38916 0x253e4a782cc938b)))) (q (q (q (w 0x134a4e3c0d91349 0x14c09449c9911a 0x273614483889397 0x273e179893f08b1) (w 0x27024e8c1ab0131 0x29422049c18552 0x274e44c82ce814b 0x27561c388bb05e1)) (q (w 0x275e25d83430ba9 0x273a4ecc0ff05f5 0x4724edc34b01de 0x19428f82271342) (w 0x268e23189a293bb 0x147c4efc065044d 0xbdc1ac876893c3 0x17624f1c0d901c2))) (q (q (w 0x15244f2c50d0b02 0x1f5c4f4c4bb13cf 0xcd41ac835b0ed2 0x10c438a81c9071a) (w 0x1a1438286d5079e 0x1ac438086f50d92 0x278c22c86a90d5a 0x1f2c1d785210fa6)) (q (w 0x1942d485a708ba 0x167c18987c50a3a 0x27ae495824093c7 0x14d440580a50b31) (w 0x41a052c53707c2 0x27ac00bc01b002e 0xd641a88357014a 0x1db2052c2b90b3e))))))) (q (q (q (q (q (q (w 0xd8c29ac7fd13d2 0x14d21b2c33506ca 0xd944f5836b06d2 0x1c1436a85210ff2) (w 0x1ab435886f50d92 0x11743f883af08b2 0x3642cf85a70b52 0xd963fb878b066a)) (q (w 0x11a41d784bb08a9 0x29428e83648a6b 0x278c15c82fd05f2 0x1d4a405c10b0b3e) (w 0x70408a89e3816e 0x13e416b49e982f2 0x163c4f7c5c113db 0x27c62d685a90b12))) (q (q (w 0x1daa4f9c09f01a9 0xa842ec88850976 0x10c428687170b02 0x15141af49f58a92) (w 0x16dc2e0838d13ef 0xe4c150835e93f3 0x26c44f449fb871a 0x27d43f549e9836a)) (q (w 0xcd429089f90fce 0x27a41e7838d0726 0x186c34287050daa 0x1ac438086f50d92) (w 0x1f943c386a90d5a 0x27a63ef83af08d2 0x17042c9825105ad 0xe4c44289f584aa)))) (q (q (q (w 0x1dac0da89fd871a 0x1fa44f4845901c2 0x11a43f287870b4e 0x4524f4c7df075e) (w 0x3840bd853510be 0x139c1c688850ed6 0x2b412b875313e2 0x170c16c82d70936)) (q (w 0x11a43f287870b82 0x22124ffc7eb0fbe 0x280616b838d03de 0x16744ffc9ff0fd1) (w 0x1944f485890b1e 0x202c3e189ad0a3a 0x202e18683130426 0x17424f4c0890131))) (q (q (w 0x23242b44a038a92 0x281637a87049193 0x281e22b89230bb1 0x26b2504c0a505f1) (w 0xf42505c7c5125e 0x282417e49339266 0x27c16c4a098572 0xe32506c10b020e)) (q (w 0xbd45068a0f836a 0x2082506c2b9009e 0x9441c984e70b8e 0xd44120896b04ae) (w 0x2074506884704e2 0x28362cf81d70b52 0x261e15c898712d5 0xc4c3e58a0d0fe1))))) (q (q (q (q (w 0x94416f4a0d9016 0x26fc3544a118726 0x115c44484489427 0x258c1098210942b) (w 0xf844de4a1783ae 0x7bc27b82410a6e 0x167c2d382b912d6 0x13c105884706a2)) (q (w 0x75c50b80150032 0x1b2436a420b8b3e 0x13de358851307c3 0x1f5c07085350a92) (w 0xebc1ac835b0ed2 0x12ec2ef87d68a6b 0x130c2ef49bd8942 0x28661d08500942f))) (q (q (w 0x1174128825510a6 0x16a412080e100be 0xafc3b48715137a 0x6d40e485930b2a) (w 0x167c1c5838d05f6 0x14843e945958fa2 0x169c28b853510a7 0x13c2ca859f0626)) (q (w 0x75c0f982130422 0x82e10589630626 0x152429ac8b10ed9 0x116428980d901c2) (w 0x1b3429087f9075e 0x18fc37387010d5e 0x117403282230c8a 0x167c2d385a90a2e)))) (q (q (q (w 0xc3415c896b03ba 0x283410587c503e6 0x1162105c3131016 0x1a322cac513112e) (w 0x14842d343e187c2 0x14d2346c59f0c8b 0x83a29ac0d901c2 0x82c4d681d712c6)) (q (w 0x2822105c2131016 0x1944ff420f8b3e 0x1b3a405c5890b1e 0x155446b48b18dfa) (w 0x21441e649bd8aa6 0x1b8e37a86e293ff 0x241c17d82710421 0x1b7c2b445978b2e))) (q (q (w 0x282623e8148920f 0x1184435888908b1 0x11cc2d44889875e 0x286e1058735141b) (w 0xb6a50ec0cf05b1 0x287e06881330052 0x116a438c1af10e2 0x160c1794a218d5e)) (q (w 0x1b9c38286670bb2 0x288e36886d30dea 0x152451183af0a25 0x288e25d85210ff2) (w 0x364438876d0696 0x145c239878b0fde 0xd2c0778a2290e3 0x14843fc4a238a2e)))))) (q (q (q (q (q (w 0x1a141e78431144b 0xc745044a278a2e 0x1284275817502de 0x289c38086a908a6) (w 0x11c38c8461075e 0x14c43680cb00ce 0x1db40d78883025a 0x1f1450e88711446)) (q (w 0x1fc43ec81fb060a 0x163c2ce859f0ffa 0x11cc3c587ef1436 0x11cc2d6820b0e6a) (w 0x2802023c20b0e6a 0x2826394886d836a 0x161436486d50a21 0x21d44ed8a1b8d62))) (q (q (w 0xc14398886d0e52 0x167c3a3873303f6 0x1cb422e858f0b3a 0x1cec1d7851d0e82) (w 0x288e2d685a708e6 0xa8c14c894b0481 0x13dc229494b8726 0x1ca43a384bb0a92)) (q (w 0x13b227bc35906b6 0x120c250870d0392 0x1124229841d0862 0x1a1434f86af079e) (w 0x1b3436987010dce 0x15244d78746944f 0x13dc51385130a8e 0x25ac39882c70e8a)))) (q (q (q (w 0x11740ee8215043a 0x8562d4873b075e 0x1d1c2f184e30719 0x90210ec5470a92) (w 0x7241c8826b0542 0xafc11180630e1a 0x1c0417d82f70c7e 0x144c2ca86cd01b2)) (q (w 0x1d0439684f7043a 0xe3227bc3af08ba 0xf3c218870d0392 0x116435487010d0a) (w 0x1432354c2f701b2 0x1b544f34a278b02 0x1ac437a86c90e0a 0x1d1c25d84530d5a))) (q (q (w 0xcd41ac835b0e52 0x7cc10d86a88d63 0x3642cd89468d53 0x1aa427b8595042a) (w 0x14843a186b1043a 0x1174511851705c2 0x8562d4873b075e 0x16540778a0f0e51)) (q (w 0x1d1c4d78744843b 0x151c29087430a92 0xebc22e8517043a 0x286c4e7421d83f6) (w 0x17043a244f788b2 0x28041c9859304aa 0x3bc39481b5110a 0x1cc410e833509ee))))) (q (q (q (q (w 0x85439981fb060a 0x16a422e873b075e 0x1d043968a230a2e 0x15242908742842b) (w 0x288210ec5170a26 0x2824354c0ef0976 0x1cb410e86d30dce 0x1ccc0fd87470e82)) (q (w 0x1ccc1828731075e 0x163c2ce859f0e76 0x208210aca23042a 0x11cc1d787cb13e2) (w 0x8761058215060a 0x167c10e83af0fbd 0x1ac650286d0843b 0x114c20e84a109dd))) (q (q (w 0x14c34386ab079e 0x36435081310dfa 0x166c061888910d6 0x27c43e1494788c2) (w 0x11cc24d8753128e 0x145c3f48483038e 0x114a4a3c59f0fbe 0x1b9437384610d5e)) (q (w 0x1fa443f85390aca 0x13ac27884a1083a 0x14843f38549128e 0x288c28b87eb0fbe) (w 0x82c10a81c708e6 0x11c10e859f0b3a 0x1aa443687788dcb 0x20843ea87a5106a)))) (q (q (q (w 0x1b9c2c785890b82 0x10742b285390da6 0x144c36687010dbe 0x1da2436c5170a92) (w 0x27c43e487d110ca 0x1b4c37384730d52 0x1f4628b85490a26 0x125c3e889f10f95)) (q (w 0x28043bc47d188e6 0x1f543d288350d52 0x13bc27887d11042 0x144c36986e710da) (w 0x71c23985170a92 0x27c441f47d18b1e 0xa8c44248658fae 0x214a436c38d0726))) (q (q (w 0x1b9c369485393e2 0x214c290883a8da7 0x167423988650fa2 0x1a8645886a08fa3) (w 0x1b940fd83050fa1 0x82c10a8a23043a 0x26fc366421d808e 0x1fac18287d68d9b)) (q (w 0x11cc10e85a88dcb 0x11e023820b042a 0x115c0f980d905f9 0x1bd431f86ad0446) (w 0x85637f87050e02 0x87609880270259 0x2112111c0cf05bd 0x714098812d0196)))))))) (q (q (q (q (q (q (q (w 0x1a2637186888d5b 0xe341c982a11109 0x1bfe0e489fa8dc7 0x170c3e8c59305b1) (w 0x170c24d80d4908b 0x902429c00d002a 0x4f4192486586a2 0x16841ad82f8864b)) (q (w 0xbd4027820c90ff 0x14fc2e0420d84e2 0x14c42e0883485eb 0x20d612085378a6e) (w 0x22c64b5839304a2 0xaec30cc26d0c31 0x251e1c982d905be 0x2a4dfc3f709e1))) (q (q (w 0xcd41c645fd8bfa 0xd5c4b382f893cf 0x28061ba804692cf 0x1c92502c47311b5) (w 0x13da504c83d051a 0x208c2308a1b875e 0x3bc3bb4a218fd6 0x71c1c94a238fce)) (q (w 0x28065008a2984f6 0x23ba515c08902e9 0x7c416d48ef86d6 0x28be13a82f8945b) (w 0x16842db836b0bba 0x211c13882fc9463 0x22dc2eb4a338572 0x17a42a48385146b)))) (q (q (q (w 0x16ec5198240946f 0x1a241e74a398b12 0x28ee21885490ad2 0x1ff43ec821910e1) (w 0x422438c0470fe2 0x1fa2084c00f001a 0x21c41848a3d93e2 0x16742c785ad1402)) (q (w 0x2892438c5a90b3e 0x11c3568719051a 0x21c42d68a010fde 0x1c664c783cc8d5b) (w 0xc242d4859f1479 0xcd417b46ad8d5a 0x15242b1487183e6 0xa2c14487209403))) (q (q (w 0x1a063418680947b 0xda417b827302e9 0x29064778846947f 0x2902017c02f02c1) (w 0x11cc3564a418b42 0x1c3414687428d5b 0xd6c2d088469487 0xd961b282f8948b)) (q (w 0x291e2a483af0b29 0x1384271828d1299 0x9cc34685e30ff2 0x9ec109821104ea) (w 0x282c4c482738b3e 0x1cd402382c50426 0x9c13944e18d5a 0x834270809f003e))))) (q (q (q (q (w 0x1fbc0238213009e 0x11c10f836511b6 0x1fe2106c59f0572 0x8343fe868d148e) (w 0x87c46d845d0fe2 0x83606c80470432 0x9ce391828d1075 0x11c13d80a50715)) (q (w 0x291a052c20d0d5a 0x902106c76d01c2 0x8341b2c36303de 0x11743f8868d0ff2) (w 0x86410f82d711b6 0x1fdc3568735008e 0x167c51982b9108e 0x7bc16b420d814a))) (q (q (w 0x1fdc10687fd1482 0x842106c0a50572 0xe4c0e080d5002a 0x167c519898705b2) (w 0xae4052820d041e 0x1ab4023827b0426 0x8364d68734814b 0x14842d6845d1435)) (q (w 0x7243948a4301de 0xe2c1c98335036a 0x83e13d873b0e66 0xa34270c5210fcd) (w 0x169c1c981c90e2e 0x1674405494d84f6 0x834107830d129a 0x11c10f8219014a)))) (q (q (q (w 0x1d0a052c6ad0426 0x1ccc2cf828b0c8a 0x29418a86ad0612 0x83e02782f8841b) (w 0x1ac42eb4107820e 0xebc2a485130433 0x145c1a184bb0bd2 0x87e394859f0b4e)) (q (w 0x1d1c358c4f91165 0x1d0c2cf85a7043e 0x27c083421f92d6 0x41e15c8a4111de) (w 0x170a10fc21f0e89 0x275c24d880b8b5e 0x12ec2f482150e8a 0x22cc3a242158572))) (q (q (w 0x8543a3810704ae 0x86c17e809f01aa 0x1d04394821f03e6 0x14843a18517041a) (w 0x167c2d385a908ba 0xb644b581dd130e 0xc5418487330572 0x7a083c6ad014a)) (q (w 0x211a106c103020a 0x41c1068a3306ca 0x1d0439c898712d6 0x1ab418487330b3e) (w 0x115a083c0a5062a 0x1bd4368420d88c2 0x86e218870c842b 0x29418a81070e75)))))) (q (q (q (q (q (w 0x76416b40a58d5a 0x296052810783aa 0x114a10fc4a109d5 0x1a0c3194365875e) (w 0x1ab613d83928c67 0x11c26688f30f8a 0x29450287c30612 0x11c51487d88da3)) (q (w 0x1b441828a05061e 0xa3432287d28da3 0x1f1410581c90e2a 0xc343e1859f062a) (w 0x1ab410546f5814a 0x1b4439883150f8a 0x1b4439886f5014a 0x1a3439940a5814a))) (q (q (w 0x1b440528313060a 0x1cd402381c91486 0x1b440528313061e 0x1cd4023827b0726) (w 0x2943688313061e 0x177c2ab85bc808f 0x3fc44e40a58bc6 0x29644a80a48417)) (q (w 0x155e3bc80ef0fd1 0x16f412083670bbd 0x164c29885c08da3 0x14c61c682d9128e) (w 0x17862f085890bc5 0x178e4fa88e10b85 0x1102299c5330ab5 0xe741d4439f873e)))) (q (q (q (w 0x8460eb8210873b 0xb0a1d4c59f108d 0x167c2d342c38642 0x156e0ea86188883) (w 0x80a29ec5290a79 0x7340f14203839e 0x7960e681e483c7 0x245a30cc3071099)) (q (w 0x166c4bb46f58f52 0x213622f89308e1b 0x25d244ac59f13b1 0x117c463491788e2) (w 0x251e183898c918f 0x14d24a6c307134d 0x117c4e1453581ce 0x1b8e0d886e292eb))) (q (q (w 0x21622cbc58d0b2d 0x12dc2074859860e 0x234e18588d2881f 0x26f24bbc519148d) (w 0x146451d49898a56 0x18de0e68636931b 0x2a2fdc5fb0015 0x17e400545f38be6)) (q (w 0x11630680448017 0x8e204ec6110139 0x193c11c45f98c96 0x9a632a82688473) (w 0xf4a306c69107a5 0x1a5c1e946118d2a 0xf4e34c83d28c97 0x104a1f8c69b07e1))))) (q (q (q (q (w 0x1bbc2c344138d3a 0x161e37885868c9f 0x18c22dac6fb0b69 0x1c0420946318e02) (w 0xfc637e83f08827 0x112327c6fd0c9d 0x1b9c13440458dce 0x183e364860e84d3)) (q (w 0x272311c6c90c45 0x1bdc306409d8d06 0x17ce37c85f28c1b 0x18e22fcc6f90bf1) (w 0x1b7400546398de6 0x8e636e82388017 0x18aa308c6dd0c21 0x1af42fd462b8d7a))) (q (q (w 0x192e35e864a8bf7 0x18b232ac6750ce5 0xf6c00f462d8cea 0x19ce3c7801e87b7) (w 0x7a1cac395003d 0xf7c00f43d787ae 0x19d63d9801e87bf 0x7a341c7ef003d)) (q (w 0x205c00f46919026 0x1a5e407801e8d2b 0x7a34cc801003d 0x1ce400f469b8fba) (w 0x1af6402801e8d3b 0xf8a00fc7c9003d 0x4c1f1401d803a 0x6600c83e28027)))) (q (q (q (w 0x19ca161c1d90585 0x1e441ca43e38396 0x19ce3bf8674872b 0x1a4233ac78b0d05) (w 0x1ea434a46838f4a 0x1a563d086968d23 0x1a6a34bc7950d31 0x1cb434e46998f0e)) (q (w 0x1a763cc86bc8d37 0x26e200fc783003d 0x22ec1bf46bd88be 0x1982364c33d10ce) (w 0x78436ec2b50566 0xbb2373c2cb059e 0xbb2377c33d01de 0xaf416d46f18cd6))) (q (q (w 0x15243e946f383d6 0xd0c19e87ea8def 0xae40f482da8df3 0xcb418186c883d3) (w 0xac44e988668d93 0x219237dc33d0606 0xe4c1c682970542 0x1c0624184d88dfb)) (q (w 0x67439cc47112a5 0xcc16b478f8bda 0x1f2621683d08f67 0x4743eec99d088d) (w 0x200644f844a8fdf 0x171c2e1825511c1 0x7dc0fe8660900b 0x203e2db85de8cc3))))))) (q (q (q (q (q (q (w 0xa8615082970481 0x240a409c0db0be9 0x10ac1e94817894a 0x129c26b48658846) (w 0x46c1748226894f 0x151c25085da90cf 0x15a42e784da9177 0x240e145838891c3)) (q (w 0x254e294852b0ac5 0x269e0e781cd0441 0xa824dcc48507a5 0x1f9638b87e50f0e) (w 0x219e324862510cd 0x238636586eb11c1 0x1b6632586d90a79 0x135a4dec4cf0891))) (q (q (w 0x12142528817111e 0x274e15b82ec9387 0x129426b49d781b6 0x120c47d49d9890a) (w 0x282e29c88b291f7 0x28a63f583610ed5 0x28a41ac835b0ef5 0x129e24284a69453)) (q (w 0x135c2f8c5f10d81 0x291e0fd85109477 0x29261a584b10bad 0x19d2525c3fd0b85) (w 0x19d60098019003a 0xbba526c58305d5 0x643484a4f83f2 0x1122348c8390026)))) (q (q (q (w 0x15242864a518906 0x295621584dc94a7 0x204a1a3c3470ba9 0x18cc0b140e381c6) (w 0xd3c11c86709027 0x97c2e9434f8632 0xe5c222467184ba 0x96c526867094af)) (q (w 0xdb4407425b84ba 0x29362c285108ce3 0x17d252cc0650449 0x170a52dc693015e) (w 0x297e16e8a5d8b26 0x2986297852b0ba1 0xf3a531c5390b7d 0x1fdc33a4a6580ca))) (q (q (w 0x1fde2d985d28ceb 0x22ca533c0df05dd 0xa0c3284a698a82 0x6434b427d84fa) (w 0x207640e801d0026 0x24761c3891d044d 0x1752361c6c309b9 0x235c19c8a6b8b66)) (q (w 0x29be43785d694db 0x89a51aca35070d 0x1a2c1e84a718d9a 0x7ec11243d18c42) (w 0x29d62dd85c094e7 0xbc253bc9a10449 0x18fa42bc11b10ae 0x7434845f78bee))))) (q (q (q (q (w 0x29bc35f46919072 0x29be38585d69073 0xe1a53cc0ad1229 0x136c365868110ce) (w 0xbf2433c5ed0516 0xa641204a7b8422 0x29a41af42998546 0x29a606a82da8547)) (q (w 0x29f608e82ff09b5 0xe4a53fc6c109a9 0x6434a4a818556 0x2642541c831003a) (w 0x1ecc16c461f8c3e 0x1fec2f6883a8f67 0x2a1613b85329323 0x1742525ca4b1165))) (q (q (w 0x11d2447c4d7111e 0x11d42d44a87899a 0x28d2545c59f1513 0x1dc251ac4b10686) (w 0x7fc1754a8d81be 0x8041774a8f8676 0x194432685fb01c6 0xe641cb83c89523)) (q (w 0x2a5625687b49527 0x27c254bc5210f79 0x56c0404a9988e6 0x264129802d07fe) (w 0xc7c2e0402d812a 0x27d415682410a7e 0x1dfc3dd839304da 0xffe508835e82b7)))) (q (q (q (w 0x1662508c5a1135d 0x14fc2df439f873e 0x35c00a80729537 0x2a7e1ad838c953b) (w 0x19c04384370059 0xe34339815b0032 0x1eec29880cb01a2 0xb624b84910efe)) (q (w 0x24042898549152d 0xebc444869f05ce 0x1f0428b87b510d6 0x30c239890b0b5a) (w 0x1d3c01687ab0b36 0x28143d684830936 0x11cc48885a8805b 0x175a016c02d010f))) (q (q (w 0x2a643d542e78e12 0xb4550c7af0606 0x2a82016ca050f5a 0x28143d6802d038e) (w 0x26361d7898c805b 0x1efa550c4731215 0x223422b402d805a 0x22a2552c4d71547)) (q (w 0x15bc45948a9875e 0x4ca2b7c9af0716 0x213c4204aa780da 0xe3447f85c09553) (w 0xebc35e48ff92ba 0x16a42c488ff0e9e 0x6b448587c10f7e 0xc0c3d7877f0f76)))))) (q (q (q (q (q (w 0x1eb43da802d0f6e 0x179c5004aab91b6 0x9ec29c85710f7a 0x16242e087c10a2e) (w 0x16a448585ad1232 0x26044a4874f0f7e 0x115c35586af113e 0x2aac3b380ef095a)) (q (w 0xb43db87b508be 0x236c3d683030f5e 0xa3c21989848ae3 0x6ac07e81309557) (w 0x15242eb4aad80ce 0x2ac61a184b1155f 0x2ace2b4898309b9 0x2a9255ac5490f81))) (q (q (w 0x1efa55bc7b5136a 0x15c43d58ab993e2 0x4b402481328ae3 0x210445d850c9577) (w 0x20141c948bb875e 0x1dfc3dd8357157b 0x2afe0dc838d0372 0x17e2560c1b90719)) (q (w 0x154418b866d14d6 0x134c35f886f0bae 0x1f0425882430bce 0xd441ad87670482) (w 0x2b0419a835906ae 0x1df43dd8abf0906 0x1174085877f0f72 0x10b417083750ae2)))) (q (q (q (w 0x22c2121c02d0f6e 0x25243d58915024a 0x227c3bf835706a2 0x10b40bf84db0d82) (w 0xd643b384b108ba 0xc5e1ad87c10bce 0x144a2a8c57b0ba9 0x2a7c3e045f99196)) (q (w 0x134c26a85e702f2 0x245408f88468cdb 0x128440789b494d7 0x252444f86c10cda) (w 0x122c2cf8a6b0f56 0x1174121874f062e 0xb43db842d0ae2 0x1a343de42438f7e))) (q (q (w 0xd841c642438486 0x1d9c336c1ad062f 0xb43db87b5095a 0x29ae01687b7136a) (w 0x2afe24580c31429 0x1edc3da80ef0b36 0x1eb42b8845d005a 0x6e43a78a6b0486)) (q (w 0xb7a560c1ad0ece 0x17044fc84f9024a 0x16742d38ac38b6e 0x15c43bf87bb0f7e) (w 0x1ef40e18a80958b 0x2a06217842d0e26 0x1d3c2f3817f156d 0xaac06780ef0f7a))))) (q (q (q (q (w 0x1b8c1c985310ece 0x1f043bf87bb0386 0x56c1c64ab78f6a 0x2b1e427820c82b7) (w 0x13543b386bf01de 0x2adc0ad8179035a 0x29ac22e87b50f7e 0x2b142b882430f5a)) (q (w 0x2ade01687b71502 0x164c2458a1d0e9d 0x2adc3df84830b86 0x175255bc02d0f6e) (w 0x1f042d785e70bfe 0x9543de88b30b82 0x201424182410532 0x1ef22ffc7bb0efe))) (q (q (w 0x134c2f38ac58a7e 0x3bc22b884f0d7e 0xd543b385c10f82 0x120c2ff8353063e) (w 0xe4c19a826d100a 0x1ed43df8a81071a 0x29ac55b87ab1582 0x1dfc3dd82430f5a)) (q (w 0x15c422e802d0f6e 0x1c1449088408487 0x16dc3e085eb0baa 0x2aa435f43538b5e) (w 0x134c2168ac486ab 0x117401687b70bff 0x17b456249218ae2 0x170c24183551242)))) (q (q (q (w 0x1edc3da83530b82 0xcd412187af005a 0x17742b685a69243 0xd4c3de859d1166) (w 0x17ac1bd85ed0f82 0x90c3d7802d0f6e 0x17fa1bdc7b51242 0x17042e1848306aa)) (q (w 0x1d9c44a87ac8bff 0xd4c3e08343067e 0xdec2ff85930b6e 0x117401687b70f6a) (w 0x248412187af0ae2 0xdbc2a282408487 0x22cc2ef876706ce 0x26d425685b70b3a))) (q (q (w 0x12843bf87bb0f6a 0xb601687b70486 0xb9a121c19712e9 0xb9e4208549127a) (w 0xd4e0c584ad09b5 0xd9e066806d0251 0x28ba016c02d0f7d 0x115c3da437b84ee)) (q (w 0xdd448a89ac8ae3 0xb439783110f56 0xdd44c389ac8bff 0xb439783110f56) (w 0x27c5198a7a9243 0x167c2ff89210ce6 0x1eac1ba89ad0572 0x2486016872f0622))))))))) (q (q (q (q (q (q (q (q (w 0xcd43e085511475 0x1dfc3dd83a91482 0x154626b86bf10de 0x7bc2a880d90ae1) (w 0x67426b86bf109e 0x26b44b580ad08da 0x1cbc18887ab06ea 0x83c1d44551805a)) (q (w 0x136a107c2b90b3e 0x2ac438486c7085a 0x17143b3853f0f7a 0x28cc120831f06c6) (w 0x1dfc0f788ef0f82 0x148448245718f76 0x175c20e87bd0a8e 0x1afc38484db1562))) (q (q (w 0x1d9c22b884f127a 0x15c406c81050f6a 0x120c0f788ef0f82 0x6743bf87bb0aa2) (w 0x11b410783350b3e 0x26b418887ab12d6 0xb439787bf06ea 0x136a2a8c5ff1242)) (q (w 0x2a5c2d345719546 0x26b42cf85510bda 0x1546016872f06ea 0x203c51884190a65) (w 0x16841ad89af0ade 0x132423d88868bff 0x9d4299416d82da 0x15bc0b682f71243)))) (q (q (q (w 0x26bc54f880f0832 0x13341ad85a10f7e 0xab20b6c5510f5e 0xe2c13782550542) (w 0x27dc3bf87bb135e 0x27b43bf87bb0576 0x16742d387bf1166 0x1efc151856e92eb)) (q (w 0xc1c3d5859d12ea 0x1dfc3dd816d0f5a 0x15443d7802d0e5e 0xa8e027821082db) (w 0x11b6016846d0e5d 0xbe404f804f0ce5 0x24ec26b497585f6 0x19142c485c09277))) (q (q (w 0x39c22b49ed8a7e 0x213c42087b4945f 0x104a520c4d70d7e 0x213c2a783ad081e) (w 0x104e23a85ac881f 0x136a535c8970a19 0x1ef4216835586aa 0x120c3da87bf119e)) (q (w 0xa841c94a419482 0x225c28841bd837a 0x1334016847494f7 0x162417a4a818b52) (w 0x1efc3de8a81152f 0x5b43e08a410bce 0x66c371871282db 0x11b40b681850ece))))) (q (q (q (q (w 0x1eec3bf802d0e5e 0x2a540b6c5510f5e 0x15462ce880e88db 0x17842ef837b0b79) (w 0x84417c437b91de 0x11b43b3836d041e 0x1dfc3dd837b0476 0x1eac15c816d0942)) (q (w 0x26b43d7859f0622 0x5b44da802d0e5e 0x11b64da816c86f7 0x1d9c1b0880f0f7d) (w 0x5b425087b5095a 0x5b6236859d06f6 0x24521bdc8870f7d 0x11b615c87b312ea))) (q (q (w 0x11622dec0611319 0x2b1c30d45e1909e 0x2b40708181022a 0x130c1c683ff0ece) (w 0x18423184a109c6 0x1bfc389802d0e5e 0x5b43db877f0f76 0x203c4fb85c087ff)) (q (w 0x1eec1ff87bf0b6e 0x1ed4485859d0efe 0xdcc0da839287ff 0xdce11d823d13ea) (w 0x1d3c03080b70229 0x5e40e481c10e26 0x5b43db802d0e5e 0x5ec0418166822b)))) (q (q (q (w 0x2043a78075012a 0x139424d88530f66 0x178c18f831b092e 0xe4c0ad826d0542) (w 0x189431981150a62 0x1d9c25d820d0d66 0x1eec19a8373110a 0xffc3e0845d0efe)) (q (w 0x1edc3da80e705c2 0x206016872f02da 0x1d9c30d84bb158d 0x5b43db81b5022a) (w 0xe3404087be822b 0xb439780e7022a 0xffc3e087b508ba 0x38408a83928103))) (q (q (w 0xd641a887670ab6 0x1eb42cf896b08da 0x1cbc3dd87b50102 0x11741ff87c1005a) (w 0x1a141e740819572 0x4542418abc82b7 0x1eec3da80e1142a 0xd5c05e859b0efe)) (q (w 0xd643b3835b0f82 0x2043d583070f5a 0x16a422e802d0e5e 0xc1c3d6859f0f7e) (w 0xb439780810f56 0x45425d87b4822b 0xd643b3835b0f82 0x2043d583070f5a)))))) (q (q (q (q (q (w 0x1eb208ac02d0e5e 0x2043d583070d1a 0x2ad218dc02d0e5e 0x7cc2c985130bbe) (w 0x36425082f705f6 0x213c480845908a6 0xffe0e486fc86e7 0x10c41d7837302b5)) (q (w 0x145c1ff871300c2 0xc6c2d387b50f7a 0x167c08a85a908ba 0x2043d583070f5a) (w 0xb4397877f0f76 0x249a040c16d0f6e 0x15243e0888709be 0x15f428687bf0a8e))) (q (q (w 0x16a429087bd075e 0x5b43db87b50b3e 0x2044d684410a2e 0xb6208ac02d0e5e) (w 0x120c444816d815a 0x1b4c08a837b0572 0xebc22e84590d5e 0x1ed44d6859f0b52)) (q (w 0x2043d783110f56 0x217208ac02d0e5e 0x7cc2c082f9066a 0x1f042a489770a1a) (w 0x24f43698709022a 0xebc15c84590d5e 0x16a422e85210f7a 0x110428b87b50b3e)))) (q (q (q (w 0x1ebc18887ab135a 0x456016872f0102 0x28cc3b3836313d5 0x45406c80e10752) (w 0x167c3da877f0f76 0x1ebc18887ab135a 0xb6016872f0102 0x1122040c28f0ad1)) (q (w 0x744175411588f2 0x39c22c431b839e 0xdee030871a86e7 0xe6420e843d0796) (w 0xdec08d446d872e 0x156a1bdc179037e 0x13961c9838d063a 0x45a2f1c7dd022d))) (q (q (w 0x169a37fc30b033a 0x170c40847bb8a2e 0x112a23fc47d08fe 0x116a3eec0bd0b36) (w 0x1ec2429c4bb0c06 0x10b44068527148e 0xe5c1cc85170792 0x26d6369868b0736)) (q (w 0x6bc27549eb8b4e 0xe64231837293ef 0x2a0623989f69483 0x17ac245819709ad) (w 0xb3a54ac45f0956 0x37c3b74aa391ca 0x21ce1cc8872956b 0x512409c8130d65))))) (q (q (q (q (w 0x214a55bc1bb035e 0x116a429c0ef0732 0xe52409c3991026 0x10d455cc01d0026) (w 0x2b0640483f5157b 0x2462563c0c3059d 0x4ec3ab4ac9854e 0xe6c1cc8a469597)) (q (w 0x2af621c8abc948f 0xe52272c4e505bd 0xb7c16c81f1057a 0x2b362a288b2857b) (w 0x1aca567c5b7121d 0x2b2c3b746f18de2 0x292c26380129597 0x51411e823f0da2))) (q (q (w 0x167440487910292 0x12b44094ad18b6e 0x5a40994ad381de 0x113432d838282d3) (w 0xc0c061832d0b36 0x1ecc3e3444d872e 0x17ac226c44d0cb7 0x122c0cb8815067e)) (q (w 0x2b563f6875715a2 0x1c343f7821703c5 0x185c31c80f5017a 0x96c25882390c9a) (w 0xbb42d984d70656 0x1b041c183871272 0x19ac304886f0dda 0x1a9c34f889f0d02)))) (q (q (q (w 0x1e341cc8955088a 0x240028001100e 0xac419f839b072e 0x1ffa000c59b0606) (w 0x2132000c00108be 0x11143ff869f109e 0x161cb839908ba 0x1b400281690255)) (q (w 0x1dbc39b871b019a 0x5e40c5819d033e 0x1ecc3e3859b0002 0x2032000cad50fda) (w 0x1a2c2908a93085a 0x166c1cb84450d46 0x27ac35140098a2e 0x166c2d4845d088a))) (q (q (w 0x5a632d859d072e 0x205210bc9a30ffd 0x6000816982d2 0x1fb400085eb02d1) (w 0xe6c2d786ec8003 0x112c34f85c302d3 0x1aac42687fe84b7 0x16bc2db88150c9e)) (q (w 0xac41cd83990b86 0x1ecc3e387db0b36 0x11fc1ca80010906 0xfdc00940018fb6) (w 0x2a041fbc4f10982 0xfdc275465b88e6 0x2b401782dc87ef 0x15fc158844b0f8e))))))) (q (q (q (q (q (q (w 0x1aac335889f05da 0x1ffc0738a410d66 0x1cdc18583f708ba 0xcfc0a581a90cb6) (w 0x171c2e188150b76 0xe5c404849b110e 0x63c05b85e2805f 0x1ffc39b80e70616)) (q (w 0xb761cb845d08e6 0x1c6c2f481930899 0x13bc5608437101a 0x120c16e84c1067e) (w 0xc2c05b821687ef 0xfdc0bc81af0e6e 0x20542e184970026 0x5240a28ad10646))) (q (q (w 0x4401802f0eae 0x11fc3ed88090732 0xaf2000c7ed072a 0xb0c190814901a6) (w 0x61ca847f0002 0x170c069815709c9 0x22017c5930586 0x16242d485a708ba)) (q (w 0xe3418e814b11fe 0x120c24d81571006 0x2012004c8090f22 0x69c4ae838d04da) (w 0x242e185bb0296 0x112a004c8090f22 0x166c05e81690d3e 0x1f1a069c2b1072e)))) (q (q (q (w 0x202401787b30012 0x26000839508fe 0x127a017c43709dd 0x170c2e083fd141e) (w 0x5240a28323063a 0x623f80010012 0x1f1a004c399042d 0x24183814b85b2)) (q (w 0xe32004c0b702f6 0x127c0048737038e 0x50c0a0876f0eae 0xff405380a1063a) (w 0x11cc0e3812c8013 0xe4c13688fc8283 0x50e4048791071a 0x55c0a381b5093d))) (q (q (w 0x11620a1c3fd0286 0x240a141478732 0x1702004c5c30b82 0x52a0a1c5c307fa) (w 0x131c2ef41578606 0xcf440a876f0b3a 0x20320b4c335067e 0x85e2f685c10a7e)) (q (w 0x22cc2cc84f50b49 0xe644aa88150b3a 0x62c0cb8aca857b 0x117c10b82bd0587) (w 0x2a624180a70152 0x1dbc38d84c1005d 0xbe0bc817d0326 0x5520c9c0b71345))))) (q (q (q (q (w 0x166c06182cf0c5e 0xb643e382b1065a 0x200c24d8757005e 0x55c09a84830152) (w 0xbe2e180a1014e 0x4ec054c49f0b85 0x200c1618ad30ede 0x50c00e8169026a)) (q (w 0xb743ab41559012 0x5542e184830936 0x1ffc0a1801d005e 0x2640480090fda) (w 0x30c3768657059d 0xe6c158832d0b36 0x13c2017c1570296 0x1c6c39b843d08e6))) (q (q (w 0x5e40c38183101a 0x12ec42988130bd2 0x4ec24d876f01de 0x55c09a802f0eae) (w 0x1ffc19f80a1014e 0x1dbc42987fe826b 0xbc3ab4143902a 0x200c2f581430276)) (q (w 0x2840ab833f026a 0x1f1a017c815014e 0x4d61cc82d90d7a 0x50439b846301a5) (w 0x16dc40a81351006 0x1d5c3ff82d90f8e 0x16dc01787ed0146 0xbe05080a70b5e)))) (q (q (q (w 0xac406f830705d9 0x1aac2cd864e8147 0x1ffc07784bb08b6 0xac4017813b0ede) (w 0x16dc40a82d90f8e 0xe6c1cc80090b5e 0x4a2004c0a70142 0x2017c1ab00e2)) (q (w 0x623f87db0012 0x292004c51d148d 0xe1a050c8090f22 0x191440640a58512) (w 0x1674069c519014f 0x4d64048abc81bf 0x50e191831d0bbd 0x27da0a5c4730b59))) (q (q (w 0x25fc3d841558906 0x1524535814682af 0xe643ff80e708d2 0x39c22d41478736) (w 0xd2c05141698732 0x600088108147 0xe5c1cc846b12f5 0x85e2cd87c6830f)) (q (w 0x13aa15ec53f09f9 0xe5c3ee42c38376 0x163c4878a6885bb 0x14940f585a70b12) (w 0x243e387b11022 0x1abc44f86d305ba 0x11cc39b8a410d56 0x200c006801508ba)))))) (q (q (q (q (q (w 0xc8e29085ac8643 0x96a1cac32113e1 0x166c1588397015a 0x2a043b7425b8f8e) (w 0x290443a84a10e6e 0xfde230839908a6 0x1d5c03581bb0265 0x2439b80c30f62)) (q (w 0x227c36982dd0896 0x96c1fb86ab0d5e 0x11844018321072e 0x96e1ca87c70b36) (w 0x36439b8ab702e9 0x130442788891482 0x1a7c046831d0186 0x5140a487570032))) (q (q (w 0x11f424d849714ae 0x11842cd825b0906 0x5440483950f8e 0x5163ff88111006) (w 0x16742ed8a850bbd 0xc86335891a84b7 0x51400043958dae 0x119c1b941458fb6)) (q (w 0x94c05043f78732 0x6ac04a80990286 0x1c6c406859d010a 0x12843b78737102a) (w 0x1074217842d00a6 0x210443983f71262 0x256449e83c9079a 0xe6428e80090daa)))) (q (q (q (w 0x274204cc465072e 0x1c6c40682a9010a 0x1ac20e842f085a 0x22ec2db88108143) (w 0xf2434281439202 0x20542ce80a10f76 0xfdc498876f0e6e 0xe6c1cb839910e6)) (q (w 0xaa42bb40a188ca 0x10b42a3871b101a 0xf24286841d085e 0x94e1cd83970732) (w 0x151c28a81f30465 0x1c6c15480690aee 0xe6c1cc841d085e 0x26d41298519101a))) (q (q (w 0x284357868b0da6 0x17ac26d43f788ca 0x67c06f88150956 0xaa4153871b0fda) (w 0x113628c880d08ca 0xc744a2838b0fd9 0x7ac0f382410f8e 0x8d440a81f3040e)) (q (w 0x20243c880df0466 0xfdc1e58053089a 0x1b4c4da86bf04a6 0x1abc427866b0d16) (w 0x2643d880a10d66 0x41cb839908ca 0x60a287db0ffe 0x193a04cc9bf0b8d))))) (q (q (q (q (w 0x2ad41bd40a18562 0x60c1c140df8352 0x4d600c8134828b 0x21cc39b81af0edd) (w 0x2ae2103c39906e6 0x14fc53a42538032 0x10d4404813486f7 0x116a1e5c3f5026b)) (q (w 0x13043ff876f01de 0x94a1fbc4a10732 0xfdc27742539012 0x112a1e5c3cb04a6) (w 0x125c40843f79546 0x132a233c4e9089b 0xf641ea84f1035e 0x11f622684671216))) (q (q (w 0x11fe0b480e70de1 0x132a272c90b1029 0x1ffa265c1b51216 0x13a6250833f08fe) (w 0x1ffc3b7833d08fd 0x1fb427488150986 0x13c223fc4a10996 0xf641ea847f089a)) (q (w 0x295a226c47d0e6e 0x1d5a23fc48308c6 0xe64231819301be 0x227c23f84f102f2) (w 0x5a435986ab0c4a 0x15fc3ff847d0e6e 0x203206fc4a1089a 0x145c40a8527028e)))) (q (q (q (w 0xc342d6890b0f62 0x119c23e873701be 0x294c40a40df8fb6 0xe6428b85a90b3a) (w 0xbb20b4c9010736 0x5a42d64193867e 0x10c42f4856882d3 0x71c38d87ed051e)) (q (w 0x13043b7444d838a 0x11ec22d825301de 0x113427784f10942 0x24f43ff81470e6e) (w 0x13942a4850d0daa 0x37c3ed839b0732 0x16b428b81690dbe 0x6bc2348736828f))) (q (q (w 0x12fc1e54169840e 0x1dbc0b484ef09e2 0x242c3ff88150d52 0x2436a86d3127a) (w 0x20342d685270f62 0x37c3ed8399028e 0x24465856481bf 0x1c6c28f828d0a92)) (q (w 0x94c09a8437101a 0x1f6c2df84810a72 0x29c2000c41d0002 0x147c146800900c6) (w 0x4d421b880d0e36 0x7ec000849104a6 0x16242c6859d102a 0x37c3ed88110b52)))))))) (q (q (q (q (q (q (q (w 0x7ec1784001808e 0xd2c22d86b30cd6 0x12fc40a876f01de 0x10543ff8253097a) (w 0xe6402380010942 0x2a4a000c0df0fb6 0x143436a895908c2 0x1ffc1cd83990a32)) (q (w 0x4d62ce88150a92 0x16a42d68527101a 0x37c20e80010f62 0x107409a85a88003) (w 0x37c0008439101a 0x164412889948003 0x9bc1bd85c10482 0x14fc29085730af2))) (q (q (w 0x37e404879108da 0x167440a851914a5 0x55a09ac39b0732 0x4d42d385170a4a) (w 0x1b4c40880df101a 0x1cdc1b986af0d16 0x422e84730ffe 0x63ed83970732)) (q (w 0x145c00081871005 0x16740a140df8d16 0x24c454988150d0a 0x1abc21687ff08ca) (w 0xe6c1cc851701be 0x169a06fc0011006 0x37e06f8901026a 0x37c34285191525)))) (q (q (q (w 0x4401842d08ca 0x4d6145856881bf 0x2a4a06fc0df0ffd 0x1194420851910a2) (w 0x24042884143885a 0x55e3358a6e828f 0xbd20b4c8910bad 0x17ac30142078b6e)) (q (w 0x2102128c4ab067e 0x1ffc40a82538956 0x2436a893d1216 0x1f6c2d685270f62) (w 0x37c40680011006 0x29e06f80a68797 0x85a226c5270b4d 0x120c27e800503d6))) (q (q (w 0x20443d888cf0a7e 0x24c435786d30012 0x162c2ce85a3102a 0xf2c22e87ff014e) (w 0x440187db0732 0x15d2000c0df101a 0x89a002c579082e 0x236c000400983e6)) (q (w 0x19140a1880c814f 0x167c2398803095a 0x3fc3b787ff014e 0x167c06940df8002) (w 0x1a3400040d38002 0x226c0f98510842f 0x1a1440a876f1202 0x50c0c384ab095a))))) (q (q (q (q (w 0x1ffc0698217101a 0x29c06f84731006 0x29e000839b0732 0x294a069c48314c5) (w 0x208206fc39b0732 0x2f442d414388c2 0x85e14888be830f 0xf2e1f6847907a5)) (q (w 0x22f222dc5e712bd 0x179c39c4467815a 0x1444131820288db 0x15fc17642038a1a) (w 0x2cc06285fc84c7 0x6400e869a88fb 0x52223fc7410026 0x23bc508431d863a))) (q (q (w 0x12f64278a2e8903 0x132e41880131505 0x13960198027045d 0x5ba274c6dd059d) (w 0x16442e0416f863a 0x3c452781e2863b 0x194432685fb0c72 0x9e420d85328a2b)) (q (w 0xbbc073879284f3 0x269a2b9c63f10aa 0xebc14585110d9a 0x73c28b85210f3e) (w 0xebc45a457583a6 0x16660e7859d0f4e 0x1e4c2cc85750b4d 0x168e22e84730f2e)))) (q (q (q (w 0x19a4395893d06e5 0x1e5c48d83af08e6 0x73c2ce85990f4e 0x8322f1c45d03a2) (w 0xe32106c669127a 0x128442046038346 0x16644a287a70bbe 0x2f439586030f12)) (q (w 0x73c22f80c30e96 0x16662d7831b066a 0x7a2301ca790239 0x149411941e989ca) (w 0x11742d444e58092 0xf8c04f86f28c5f 0x18ba0f4c1e909ca 0x34451644e58b3e))) (q (q (w 0x40407d83e30c73 0x146c4d3465b8572 0xc541c3867b0c86 0x196c39581830d37) (w 0x19143cf85e90516 0x1e9c0f4877d0b3e 0x9b41b587890eca 0xd5c519836904e2)) (q (w 0x28d20f4c3350b3e 0x1e5c18a81830a92 0xb64067890f0e56 0x17a41b18765063e) (w 0x1e2414588ef0f4e 0x1df40f7824106a2 0x1e6c0f482d703d6 0x19143cf82b90396)))))) (q (q (q (q (q (w 0x1a6c39542718b3e 0x21bc558431f8516 0x122c23584d70d7e 0xc7c50287970962) (w 0x17a4138874b02fa 0xd443d387650f12 0x904477877d06c6 0x19140f781eb0f3e)) (q (w 0x72c19a81e905ae 0x7a62cf82b90f36 0x83c04f898707c5 0xae416c81e90752) (w 0x73c1d7851083d3 0x7a43d1420f83a6 0x9c62a4850e83d3 0x1caa18fc28d134d))) (q (q (w 0x1e7c02f894b038e 0x7340e7831f044a 0x1e6c0e583ff0e22 0x17c08e431f808e) (w 0xf8e28b820e86d7 0xe3419a83af139d 0x1e4c22e84e701ce 0x169c2c485ad0b86)) (q (w 0x7a43c281d1039e 0x1e4a32dca990e56 0xc2c2d685a70bc6 0x145c32dc65b0f12) (w 0x2a6439581e90f0a 0x7a432d87848d37 0xbba32dca990e56 0x15cc11246a981ce)))) (q (q (q (w 0x7440e7830d00ca 0x1cac0f48785039a 0x1df22b9c69b1532 0x196c2b9869b8a4a) (w 0x196e29284128ae7 0x14640f582bd0f3d 0x114c35786d3041e 0x11743d384ab075e)) (q (w 0x169c2d6858b0b3a 0x15cc3cb87930a4a 0x1b5449e884c857b 0x1b7628e83af041e) (w 0x1e4a376c95708ad 0x169c2ce87a70dba 0xaf43be85730f2e 0x199c4b28a588dbb))) (q (q (w 0x73c18680e705de 0xaf43be81cd03a2 0x7a43c286dd0a2e 0x199c369820e8de7) (w 0x16a2388c6dd0a2e 0x246c3d3859d0b46 0xe322d1c1d1039e 0x168c3c4871b835a)) (q (w 0xc6c07783350eca 0x7440e7871105de 0x7a43c282bd0efa 0x27f22d1c6f30e56) (w 0x1c463cd81cb035a 0xd2c3d38ac31215 0x1d9436e879b0396 0x168c18487890e22))))) (q (q (q (q (w 0xaf43be81e90f0a 0xbca36ec6f30e56 0x3bc25686dd041a 0xc243c487110eca) (w 0x73c379872b0b46 0x1e5c0f4878503a2 0x1e4c15e877d0ae6 0x83610c850e83d3)) (q (w 0x9c210cc3fb0739 0x472138c1d3039e 0x7a43d142bd831a 0x7340e78a5883d3) (w 0x73c18386a885e7 0x22640f4878103a2 0x7a43c081cd0e1a 0x128c07985b487f7))) (q (q (w 0x1c00184ab095a 0x122452a4003846e 0x1e04189869a800f 0x28a41c640f383d2) (w 0x137425584ad02f2 0x28143cb842d09a6 0x170c24180f30e56 0x169c290879f05c2)) (q (w 0x1b3c13840f38b3e 0x16bc2db864f0f4e 0x1e042cd81d303a2 0x83a11bc51703d2) (w 0x74c0e8864f0d9e 0x145c0f487810b36 0x114c001879684e3 0x24f418f82f308b2)))) (q (q (q (w 0x83c36b86d50c92 0xb84292877d075e 0x83a001c2710a2e 0xc07986bf1202) (w 0x145c290879f046e 0xe3d1859f0b4e 0x1d9416885990f2d 0x1824327893d08e6)) (q (w 0x1b5439580ef0cd6 0x25344d286d70d9e 0x1df41d7820f060a 0x7340e881cf0a4a) (w 0x7a43c0859b03a6 0x173422940f38a2e 0x19ac327893d0636 0x1e9c36b86cf0daa))) (q (q (w 0x242c1d7820f060a 0x74429280f30efa 0x1e042cd851703a6 0x6b447f40f383d2) (w 0x276c35e87650e96 0x1e9c2398797075e 0x169c2d685890b3a 0x72c0e881cf01e6)) (q (w 0x1e8c0f487810f36 0x1e14079c3fb0e56 0xddc16640038006 0x1924304831b134e) (w 0x147410786d70cd6 0x1e0418181cd03a2 0x166c001878903d2 0x16b20e6c1e90f02))))))) (q (q (q (q (q (w 0x1df429285a70bc6 0x7a43c08303039a 0x169a0e6c0030f12 0x7462cf81cf8a4a) (w 0x15d40e684410f09 0x1e140e8877d061e 0x1e040018789039a 0x17a43cf400383d2)) (q (w 0x242c3c485210f4e 0xc23980f30b5a 0x7361fd872b08c2 0x1e7c0e9c59d0c89) (w 0x1e242f585ed0f4e 0x1e5c230800301e6 0x6f415640f3839a 0x11ec24f825504de))) (q (q (w 0x26bc1c58551057e 0x17fc2e185c11496 0x8dc3c487a706b6 0x14843cf85ed0bce) (w 0x1e6c0e584cd0b4e 0x3cc3c281d10b3e 0xe3d184610006 0x195c48083e30b4d)) (q (w 0x2814023872b1356 0x7443be80030f2e 0x1e0407987850b3e 0x1b1c36a400383d2) (w 0x6f614989e881e7 0x193a0e5c41509e1 0xafc19241cd8b62 0x83e029822483d3)))) (q (q (q (w 0x246201bc0370739 0x125c04c423784f6 0x71421e84ee8133 0xe001879284df) (w 0xb74053c0a70e6d 0xb7629483ca84e3 0x2ac20bec17d0d91 0x16dc52542f38bd2)) (q (w 0x61e18381868637 0x1b6218fc59b1001 0x62c51a43258a52 0xf2e230897686ef) (w 0x103a173c5e705cd 0x179c47043e3896e 0x103e255857087f7 0xdda20ac30b10cd))) (q (q (w 0x12ac17343778bd6 0xf8e21083e285cf 0x1052207c5eb081d 0x26e42224415833a) (w 0x109420f805708fa 0x10f600183c9079a 0x15c6242848907a5 0x24a22b9c49b119d)) (q (w 0x17dc110457580ca 0x168e49984448b33 0x169a2dac1fb05dd 0x1d522e6c5c30b12) (w 0x12542e145e38936 0x217c1b945f78b72 0x39c03283af0232 0x13f41fc80368bff))))) (q (q (q (q (w 0xde29f88cf09f6 0x19c234dc5270881 0x218408b46718b42 0x1b2607388888d53) (w 0x97436cc97d0a1d 0xebc286425d84be 0x1bce07381188dbb 0x35e00a800d01ad)) (q (w 0x522388c3af08b1 0x5260ba81770346 0x5de07582b705dd 0xc2f78613018d) (w 0xade0688aa6818f 0x184e25884ad1045 0x184c3b884ab0ef5 0x72e0e584ea8c27))) (q (q (w 0xc92395c361142d 0x1cde2b085690496 0xbb4175804301e9 0x1ce646485d681eb) (w 0x1d2e2d884b30ba1 0x4a3abc2b31095 0x46a3b2c43b086e 0x135a3b7c0e10306)) (q (w 0x26223bec4db07ce 0xc37347818006 0x198600186608dcf 0x2a2f7c0030bdd) (w 0xc2f9400b8006 0x17f600185fc8be7 0x17ea2fac0030be9 0xc32845fb8006)))) (q (q (w 0x194e00186528ca3 0x8e2326c0030c99 0xc53642398006 0x1e2600188d68f0b) (w 0x296a13ec00304f9 0xc1a7478d8006 0x38e00180e2869f 0x13a23c8c0031521)) (w 0xc23e44e98006 0xe001851488fb 0xa2c3430289 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1491011),(1,28317776281210997159193128788924002141522142314500),(2,1085497268139319472),(3,106390195001530327132381216),(4,89466672332408328712167432),(5,1805979735667294212),(9,1053962173398220933),(11,89620802109591),(12,1053962173398220935),(14,1053962173398220947),(15,810728206269186100),(22,11274756136),(23,6235715653377287422097),(27,139104396050658),(34,128450951049373550557331463),(35,15099961385),(64,911162558709727164256689332241),(67,139103322210457),(73,53198639728292136364343429),(76,1139534415280054432),(78,15975105562108967944211),(80,15385134060406556778549),(81,11437553313092724842521),(82,792320313167227027617246085137),(83,548888),(84,9335178524363809456284),(99,163423802254450952530827460612),(105,139104999022685),(107,98966516703367),(111,1612358493171155011),(113,14647012062339038109700),(121,2941281),(122,51513223559479732412972876681357492242),(131,1482915),(132,100066162565253),(138,12544308439912180023316),(154,911162558709727164256689332265),(160,1013416029299327124),(161,2064473),(162,792320315454636805756142477337),(163,1860043827285901350),(164,4503234731298638596562915014361230),(165,15571099801),(170,8302034751044501839965),(171,11474451344426015637566),(173,15200585539481797967880),(180,2596462899286431431994423353262112),(182,12148162581),(183,4503234731599910820776388678795406),(187,11437373169657520111635),(190,26296534901074886576562205),(195,10330568524685056933913),(201,93696436785893249061896214),(222,62870599741582824055120008),(229,1013430876934627488),(230,15385156578404693925938),(231,2015401),(232,1499305),(233,2089201),(241,1315075283132653572),(242,1315079681447600132),(244,9224227823600595624093),(257,886453928013438110653714071558),(259,17114833137),(261,1148518522240098457),(262,316951037510582239310199111718),(263,89465565527763905669283876),(264,95668787273862),(266,3449191),(267,8633945523490613698722),(268,15906414724),(269,684626315781480472),(270,972865490711134341),(271,1013430876934242399),(273,99516809453721),(283,106113409425457),(284,1806001728584532012),(289,38689205287875585652465693),(296,849265253923603832262216835094),(297,188025011970135),(301,1148555360040894670),(302,886458763716527409739390640166),(304,11437233557518980341775),(305,11437508280944943357974),(308,128452426897000134244352014),(311,8892344075504449691793),(312,186922882850869),(313,1135039057156775977),(316,16108085391),(318,14905446628855839596585),(332,8892384591956164354210),(336,8633945523490613641361),(337,95668787273879),(347,7969808679346279424133),(350,693273020434010430175254290440),(353,8302034753247350333593),(357,11363464596172608667668),(362,16576921686),(366,15053034108739421585474),(371,572019281593294910),(377,14093884491595690549279),(378,16980590833),(379,104465886920854),(383,2892057),(395,140200685863071),(397,17114833101),(398,16980476131),(399,1878049427688955924),(400,130870905739043096184111142),(401,1974488),(402,4021795574921199894572),(419,115457138711704185023717407),(423,311992928795602618697247981598),(425,871548476862200096563560718367),(426,38689205319405182567186464),(431,9408893426020367302818),(434,188022797303895),(435,5903665252851260727429),(437,693273020434064477219409002513),(440,76773873955536453938405523),(441,12617969311017995788313),(443,38387453493345594139607071),(445,16980517051),(458,108505778076172456452046886),(462,13691822212),(463,9224480046622554079378),(468,104465887043734),(485,572019280921804822),(488,10367538592169895428104),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,986377388634980484),(496,2941257),(497,15237582624165078949967),(504,126034501605920164077404172),(507,287228687991267186410464362516),(509,71780887918211005427820056093351346208),(511,8634089642527382847633),(519,314466089676631058707153944598),(521,15571091608),(522,153824911779835880272710558003357758464008),(542,31060567273402878665893897481685491627932558630933),(544,1900727),(550,16510754985),(551,2596435660676373745414097042931732),(557,871548175221081539510446325777),(563,16577372181),(566,106390158108042179981344793),(574,1842008535035191302),(575,981897982155882520),(576,77078356124919273377595554),(595,106390194929469434559201311),(606,15237433991633413005337),(613,1080983771162443888),(624,128105319366710),(626,1499225),(628,3434472669205577010997255577311419462680887300),(635,257518127749439373908791050262),(664,9334921795541790883988),(665,131957436039342),(666,58035006949893827085934615),(667,235),(670,200118431744044),(680,140204712902846),(683,1135007172259405847),(685,1053947328648847525),(695,9408979023553701093566),(696,15053020599040051101762),(697,139104395993245),(698,83572547723273),(707,1945622117018779698),(714,33249297358534234553499670),(715,7785350250207089180806),(716,2109524120271635952903890521079844),(721,35062686105971127252189192),(730,11437233557518980292630),(734,316951037621190640108017229841),(742,16980443356),(752,1860035030454681622),(753,9335065932722111774748),(759,1751936540138848260),(760,1589834446310932500),(761,1769950938648330244),(762,1787965337157812228),(763,16980336797),(764,1661888742619136038),(765,1823994134176776196),(766,1842008532686258180),(767,26599578017222485759696916),(768,102767992528881949518528532),(769,693301737034178025466791927816),(770,28413003779744716084813846),(771,1932095923094741062),(772,3547445),(773,12581251468754810495046),(774,14352044320389790793794),(775,3514641),(776,14794766178158820032578),(777,139648580722783),(780,1387141674270367769),(783,84931761487178633566355488),(785,3514649),(786,3547417),(789,3318043),(790,3350811),(791,2015321),(792,3383583),(793,3547423),(795,28318010464897041616727438137182326103083518574596),(796,99517748945029),(801,3449129),(802,2015473),(804,3547433),(805,14942340130748496445506),(806,1783483730447679532),(807,1878068122608222258),(808,1819512527466643500),(809,1842030525603495980),(810,3350847),(812,2531609),(813,15033770136),(816,262463237744544753136515039236),(817,2548009),(821,3547447),(822,140200685854873),(824,1148557008100057247),(825,756685010740740136),(826,981897982156210240),(832,3547457),(833,138548264091780),(836,3023177),(837,3481929),(838,1974455),(840,1144034165945630846),(841,14610298737421724516418),(842,1080944183911415920),(843,80273342496854),(844,819735405523927094),(845,16174735529),(846,1008886589873487968),(848,2941269),(850,3514709),(852,232759326963668701521337565204),(854,12953321521),(856,140204712992933),(862,4685909891719534911517),(865,2596405950115430896287499598168072),(867,3514721),(868,4280059004098781061140),(870,2941225),(872,631423777607526361175199858847),(873,3481959),(876,886458763938104515254779568166),(878,1612349146718290007),(881,1053948426549715089),(882,9371765743541136334889),(883,3434472669205577010997255577311419464090288134),(886,232759326963668714167399137302),(887,93694961046367352297766943),(888,12654745688531666354198),(889,693273021577830176428195479560),(890,9371635123209427206198),(891,1080962875139153972),(892,1144014365272825887),(893,287228385649131817761157406740),(894,8633945521840339550353),(895,693275741697858329887904022548),(896,106393626163482031922216992),(902,1387138925356941337),(904,188022394642454),(908,35062686087946832332357640),(909,106115624067225),(917,9408965512753745240223),(923,61147084234343095743252869734317260866),(924,2596462900193605457090606491222064),(933,14093889002892771942487),(939,93091568025199964062130201),(946,8634089656273022886021),(951,693273021577870709375000322056),(958,106390194929471083827011616),(960,38387490355314592152240172),(962,4259616578594857141790073091914923799635935276),(964,262470492037476332793191841836),(966,2150158270771006118223683948429316),(967,12987016787981905698841),(968,3456759796463128548495021526298933375638061060),(989,2015337),(996,99136086640987944151187464),(1000,16845807764),(1010,7121280982050014674960),(1019,14093889002892771704891),(1026,9335106464567996563618),(1029,16980344955),(1031,1148557009710989502),(1035,14093889002891899527230),(1038,119860593524822),(1050,102266259734690),(1052,13023977846617617973310),(1056,188022998679639),(1057,1540284404780949583),(1058,139102986346644),(1059,1107989974220185750),(1060,99517144998021),(1062,1540300898059345990),(1063,3383639),(1064,2810185),(1066,3383607),(1067,1785005566613209172068741805162504),(1068,26598655675514100539138070),(1069,84628017358724685541613588),(1070,14093884496544566616126),(1071,2810137),(1073,11437535302542707580950),(1074,123314603042287727034376258),(1076,1062970470419120180),(1077,1531287651155107860),(1078,8892384591954553602207),(1079,3383679),(1080,100615380787239),(1082,1540278906014588959),(1083,2596462894450396080603087229083670),(1084,316951036698848919079554048031),(1085,4722938487854835621919),(1086,130304208404532),(1087,1148524020133937318),(1088,1134995623226376222),(1089,8302007698110253547656),(1090,8633945526239057166495),(1091,17114833116),(1092,522468140148506644),(1093,869283249036984350),(1094,2892119),(1095,2596462902913688519698325548236832),(1097,1544798449768628244),(1098,855784546461016217),(1099,2941271),(1101,1148518521434792086),(1102,1148518522240098454),(1103,3416405),(1104,103065648925530853865095200),(1105,128105990062120),(1106,1139543212446990532),(1107,103668968123693699798007840),(1108,38689205319407381657608224),(1109,97021019827456608211435552),(1110,21269615559049534883946869228933873696),(1111,2629941),(1112,58337533809459526922158240),(1113,17114833132),(1114,2576106206630961587893010451324966),(1115,3137857),(1116,118476722705714804257079302),(1118,16577372308),(1120,2089192),(1121,132504104542368),(1122,67101249760377172994998414),(1123,38387674854289324141756436),(1125,3023207),(1126,15571026103),(1127,16980517084),(1128,16980476083),(1129,2596462885684466236647276879806489),(1130,12148162729),(1132,9076622340864785694855),(1133,1769655),(1134,1148524019664019609),(1135,16980590685),(1137,3416373),(1138,2793781),(1139,103065206019002957306298388),(1140,287228687991249170362485997588),(1141,26598877081480082248466452),(1142,316941969902780275445450670109),(1143,9408893424920318804130),(1144,26598877040946585889177620),(1145,6641553030194527731764),(1146,725163659089330240),(1147,725165861937872960),(1148,725165861937872926),(1149,16979435613),(1152,3383655),(1153,792320314938127971692275114016),(1154,1139543212849692880),(1155,124524082295756912652320816),(1156,1148518522240155798),(1157,2089176),(1158,9408852906269245431961),(1159,139104999973021),(1160,16980566236),(1161,689133764974657566),(1162,12282405012),(1163,12101573072442370629657),(1164,106114684526745),(1165,93696436785893249061896230),(1166,21269757464108379263739997547835686920),(1167,792320315454780923692997541919),(1168,131957436039335),(1169,3137879),(1170,1724930340235698246),(1171,1148557009711120606),(1173,12282405037),(1174,93091568025198314727579684),(1175,100617461989524),(1176,12618144956902229598278),(1178,1139538264241840292),(1179,11437260579666835972134),(1180,11437274093764252966950),(1181,2596462902913208890840510437507104),(1182,3514711),(1183,2810167),(1184,8633900483645847994530),(1185,100617461932165),(1186,11437553318590417379366),(1187,38386641647448567889256473),(1188,1531277205525930013),(1189,8892384591955962904736),(1191,21270000853023623231395072899421601824),(1192,21270000853023623231395072899421569044),(1193,13577380161132121882672),(1196,3514697),(1197,2292152472179210990136295862616072),(1198,106114684543133),(1200,98966515687445),(1201,12953444519),(1202,3481897),(1203,9076667379610442653856),(1204,67102393593621030745907350),(1205,12282405028),(1206,130870057148278909912268808),(1207,15975159621799385645094),(1208,99437395542479395497345032),(1209,99136086609457797749088264),(1210,609123930057148854216512536616),(1211,4685981949864469381142),(1212,127558515990565),(1215,99135754527522178591957017),(1216,3481969),(1217,3023201),(1218,21269940112270350741253668589885849632),(1219,12282404997),(1221,11363446580124630417433),(1222,316951037621190640108017164296),(1223,1481748054985441300),(1224,1135039060378656865),(1225,2292152472179210949595652274987028),(1226,1139538264241578148),(1227,93694038668630719277031449),(1228,864776896871931929),(1229,14093889002891697963059),(1230,2793753),(1231,12544308441011490234436),(1232,2433305),(1233,26296719373020321737285652),(1234,217903743633599948705191215126),(1236,287229897654938536393492840468),(1238,864791195288018969),(1239,1148557009711120574),(1240,6715326459403781218327),(1241,84628054252205136379322388),(1243,63475173286816934754680979),(1245,138548934877277),(1246,102762974748769977029107732),(1248,72845455238512379174199438),(1249,38690312137562053356797984),(1250,11437274089915827929119),(1251,373884491442265116450773942310),(1252,103670111835338168452448336),(1253,720660063086346249),(1254,792320313167218020417991344145),(1257,11437260579666835718163),(1258,2596309380212937400788363063328790),(1259,11437260579666835742739),(1260,106390195064580722116984864),(1261,314463369556566862705524523039),(1262,2292130179586285531538783794831380),(1263,89464347826477860678582297),(1264,89464679867871187450511385),(1265,819740897712480277),(1266,945894393560854487196217425982),(1267,12953321535),(1270,2072817),(1271,1139548160316055730),(1272,16980312245),(1273,702645114888167556),(1274,139100369068205),(1275,8302034753247350349977),(1276,9408979016953409847456),(1277,9408893426018421047441),(1279,12654934857309208739848),(1280,111225898343048036049813552),(1281,14093889002893577429086),(1282,15100993689),(1283,314473646274691918979630874646),(1284,9372026932528314458153),(1285,17114833005),(1286,16510623897),(1287,123708011692191),(1289,2810153),(1290,35062317171089653530542100),(1291,9408965512753745215647),(1292,129757540024389),(1293,31435318328784587556438038),(1294,99517748977817),(1295,7969808689242353901701),(1296,76773504727882514685018134),(1297,8855256897381701705751),(1298,128105990455360),(1299,1612356293946572870),(1300,869299739899117598),(1301,67102393539577835217404049),(1302,99517748904069),(1304,1148557005482770607),(1305,1107986125795221654),(1307,314470925601171357020625174560),(1308,626473528607483721824894992534),(1309,316947712484917913868308840468),(1310,1080943079768596521),(1311,8191178623676855869590),(1313,8855121781692070961176),(1314,1148524020133961878),(1316,115457138711697588155244575),(1318,1612345845901320230),(1320,1531345377126187028),(1326,16980345011),(1327,1139531664151838868),(1328,1720445434923409502),(1330,99135754527527676284313625),(1331,93693817303195486355972121),(1333,1544795152307732550),(1336,108504929485408270180204552),(1337,89464347826481708969263112),(1339,84930876002919152781393928),(1341,1544791853369966630),(1342,21269615559049534883906320337264082952),(1343,125731864331660682236395552),(1347,14563868769),(1348,16510615704),(1349,15033884824),(1350,711616023815725079),(1351,11437274090465718059055),(1354,12987079838376353341469),(1355,16980566257),(1356,139103321890969),(1357,139105000104156),(1358,54407860691310544421986436),(1359,140200686051488),(1360,17114603673),(1362,316941969976585270539126571030),(1364,227055661465687),(1365,21269940112270350741253668588879085585),(1366,972864940955279495),(1367,14093889002892973293630),(1369,21269940117222110898395189689482346528),(1373,972865490711117959),(1375,287231409033718128991000567830),(1378,1139541009127833640),(1379,93091568025198314593337373),(1380,1085473624411054233),(1382,17114833069),(1383,140204712927389)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2566788,get4 s2566788 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2566788 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15da28ac5251199 0x210440f85778a4e 0x151c26d841d0abe 0x15c426c479384f6) (w 0xa1c2af854f0ca6 0x136612f852b0bd6 0x157e03582090465 0x19e41c2846b0f25)) (q (w 0x197c471884f0d8e 0x12c42eb818b0cae 0x28ea3c9c3430bd6 0x15ec0c585530ae2) (w 0x97c3298311014e 0x17542d985d70a56 0x11ac1a185eb0962 0xb43c982d3048a))) (q (q (w 0x266c0c58951061e 0x17ac25885d50af6 0xee442642d38686 0x117422588210773) (w 0x233c1dc881e8f27 0x135c22584830f26 0x19dc427845d115a 0x19fc3638679113e)) (q (w 0x15ec2d685eb070a 0x149451b85eb0baa 0x2544187802d05a6 0x17542bd899b0316) (w 0xb4e1a185eb0962 0xc440a288af0599 0x59402085fc828b 0x2fc0a780b102c6)))) (q (q (q (w 0x58c02081648163 0x11f405fc1390083 0x18b405880b3029f 0x136c3be840907a6) (w 0x19dc318852b09ae 0xb2058c67f0d8e 0x18b40a743b9861e 0x3dc0b1414f87a6)) (q (w 0x17cc31386150272 0x144207bc0a70bea 0x10240a741638766 0x18cc35f84db0efa) (w 0x30c29586b3109e 0x210440f414f8166 0x136c20485708767 0x3dc31886bf09ae))) (q (q (w 0x30c053852b08fa 0x1b0207bc0c50166 0x1df421283a307e2 0x18442b8824b0492) (w 0x8e6314862d0472 0x1afc26d841d0aed 0x8e409c80410c62 0x151c42080f70aa6)) (q (w 0x30c12f827b0a56 0x175c053814f0166 0x110439940418962 0x53c02083b281ef) (w 0x205c2ea85b3014e 0x17ac258818b0bae 0x2fc2fd40418686 0x1b2c32886330c56))))) (q (q (q (q (w 0x31402084d9050e 0x14ac0c580c30166 0x29c2ea85b3102e 0x12c41a185d704be) (w 0xee405883850bd6 0x5144a780a70606 0x205c2eb899b0316 0x12c42ea85b30af6)) (q (w 0x11ac16983430bd6 0x2c444f82708083 0x10416383830cf2 0x17542d982d308d6) (w 0xd0c2eb818b102e 0x1cca020c5eb0962 0x17343f440b1817a 0x120c21687e70a4e))) (q (q (w 0x2fe25884d709b6 0x1b1c05f845f0fbd 0xe0c1dc83030e12 0xd0c020870b0d02) (w 0xee205fc5eb0316 0x1c2c34083830a4a 0x17ac0c583430082 0x1c8a020c0bf0882)) (q (w 0x11f41e940bf885e 0x17ec31d41458896 0x1a6c41d414f83c6 0x169c2ce87ea8473) (w 0x10b439c42498882 0x97e21685688497 0x20f2163c0e70d51 0x20a2169c82d0bda)))) (q (q (q (w 0xb4e16985e90bd6 0x7400980190d39 0x17f41e94385904e 0x107c1d683c88767) (w 0x11ec20c847e87e3 0x221c1fe89af101e 0xd7a204c59d1166 0x1d043968409159a)) (q (w 0x57c0b581608813 0x5ae2c985be82bf 0x251a10dc21b0e85 0x118c22b442582f6) (w 0xb3c011814e89b3 0x17cc45c4023859a 0x60c07086a88aef 0x31e04d80c68b9b))) (q (q (w 0x17ce25484a30d25 0xbdc17d82051281 0xcb456346158b3e 0xe8c1d946278b36) (w 0xc1c07382ec8c57 0x3bc27b462d8562 0x4c404f81328e83 0x1e5e33182268f27)) (q (w 0x265a3cdc1fb126d 0x7ec42b479f83f6 0x1e9e05e81188f47 0x1b723d9c6250231) (w 0xa8c17d47db8b0a 0x225c42042a385f2 0x1fbe1d783c88fbb 0x4b2400c0cd0251)))))) (q (q (q (q (q (w 0x522403c0cb01f2 0x13600a804f009a 0x1152027c0470059 0xbda0a4c4ab04a2) (w 0xae417c445581fe 0x204e2a4825e9013 0x209e193832b0ca5 0x2472418c8af0701)) (q (w 0x1162425c19d00ca 0xba429c3b701e2 0x285a42bc0c901f2 0xbaa430c5a106da) (w 0x19ac4808867949a 0x7ec18488b490e7 0x225e2c782d69123 0x8ae025822b0421))) (q (q (w 0x277a44cc2c90711 0x240436e48ad862a 0x9461288456915f 0x94245ac84f0e21) (w 0x39c1e542518956 0x12ac26948b983f6 0x1b7245dc42d08ca 0x2aa436f48bf9196)) (q (w 0x235e4928a029193 0x235a470c68914c9 0x22dc1c048fd875e 0x38e071864c916f) (w 0x46247fc6610a21 0x1a4a494c0dd015e 0x1a4e2fa84b3096e 0x17f23abc3190ead)))) (q (q (q (w 0x15aa2fec0dd01ca 0xce4328493387ce 0x152428943418682 0x251e513885c9283) (w 0x143a4a6c49b0b8d 0x1524501894f8b02 0x2006037880092ab 0x185a4abc0f10be9)) (q (w 0x134a07ac0f50016 0x185e21e84430786 0x2924afc2c1136d 0x120c26e40a5833e) (w 0x1044203856892f7 0x25f626186708823 0x123a0a8c1510701 0x1ff2308c6110d72))) (q (q (w 0x1fcc3ec876d12fa 0x26262d785d08d73 0x265e0d381c10ee5 0x4624cdc28b044d) (w 0xef62258459077a 0x1f543e6897d0fad 0xd324d3c7c30ed2 0x33c48a434d8caa)) (q (w 0xe9c1d683b28cab 0x1d8c32a87ea8767 0x1d1420487469357 0x25544388aae8813) (w 0x26d629b8a3890e3 0xd441ab81d70481 0x90629b82fb05fa 0x1c3e0d781c50e1d))))) (q (q (q (q (w 0xb2a4dbc1070a61 0xd1a4dcc1df0656 0xd641c643478b66 0xac40ef8636937f) (w 0x1460428050939f 0xba419982470441 0xeb43064085867e 0x91e1f5848f0d6a)) (q (w 0x14dc1ad878b11dd 0xa1413f864c8667 0x178e2f187f284ff 0x1d72306c2f50fcd) (w 0xeca326c8250936 0x17921d9c3a30762 0x1d2220dc1750836 0xfb449946b5835e))) (q (q (w 0x104620884790c22 0x1d762d0835b101d 0x24ce3ec86710ed9 0xb2a4e8c053044d) (w 0x144a198c1df0662 0x173e0fd879b0b9e 0xf324efc479091d 0x144a4f4c3b100ae)) (q (w 0x164427d49eb83f6 0x274e07589d293fb 0x22121afc53706bd 0x14dc4fc48858a6e) (w 0x21b629b886c93f3 0x23ba2adc5370ab5 0x14dc37148ef8a6e 0x1b4629b86d08dc7)))) (q (q (q (w 0x1bf2009c5370025 0x14dc4fd46fd8a6e 0x201629b880493f7 0x62150c5370541) (w 0x14dc00e40198a6e 0xa6629b8298803b 0xffa4a5c5371295 0x14dc24043ff8a6e)) (q (w 0x85e29b82168903 0x18523b2c5370ec9 0x3fc09445378a6e 0x18563a387eb0c26) (w 0x15da0f2c24f03c9 0x1a0a127c0a70136 0x6d4394457781f2 0x1d6a445c88b0e7a))) (q (q (w 0x1c42508c1b9038e 0x4c00f4a1781b2 0x289e145856a803f 0xe42517c33b0ca1) (w 0x7434c4a3584f6 0x743414a378026 0x27609b809c9473 0x265c3ad81b50e91)) (q (w 0x7400c801e826f 0x23cc0618a10803f 0x22742c985de91e7 0x265e2d080ff06da) (w 0x29063bd8a29141d 0x19ce009801d0ce5 0x3f4046816f02e9 0x2c605887c282df))))))) (q (q (q (q (q (q (w 0x291e39480bd0ed1 0x1162525c0770071 0x6451c403f807e 0x9141c04a398026) (w 0x1942011c2cd0046 0x1f32122c3270656 0x140a526c73d017a 0x1f4a281c5230a7e)) (q (w 0x1cc2527c743017a 0x294e4b087270186 0x295600d80110d31 0x4ec41a807b0d31) (w 0x29540b0815d027a 0x23e435a875a80f7 0x75c00b82fc827b 0x1ad603b8160802f))) (q (q (w 0xa7e14a829f1069 0x1efc3d6897d0ecd 0xda41b1883491f3 0x2956204873486c7) (w 0x93a29aca450a69 0x10642644a57818a 0x19d2264c80f135e 0x131c33a4a59892a)) (q (w 0x278c3994a5b898a 0x36415c853493c7 0x269e07089a68a6b 0x1e1a531c13b02b9) (w 0x75e0ec81d71212 0x20204ec2b50139 0x151403f40818862 0x19ca01cc0390a86)))) (q (q (q (w 0x6451b407f8032 0x94195814e8ce7 0x53e1a88834804b 0x1df42fe840507a5) (w 0x43405d84db13b2 0x25aa086c3990956 0x3f4094440583aa 0xa6c442490980d6)) (q (w 0x1c6e38d83930537 0x18aa0a7c357029d 0x41434e462b874e 0xd8c22a4a378206) (w 0x12fc260801e88ab 0x144c0218a5694d3 0x30c09e812894db 0x10d42764a6f815a))) (q (q (w 0xd8c4b4883494eb 0x75428187a492d3 0xebc4ff84528a07 0x148c29f89fc94f3) (w 0x140c3d049fd9536 0x1d144fe87428a07 0x252e0dc894a93fb 0x2a063ec8ac90fcd)) (q (w 0x1e0a541c1af0259 0x2302497c1d5125e 0x260c2b44a858a4a 0x2a462198ab29307) (w 0x2a4e3b180b70e8d 0x1b1c22b810d08a5 0x11d4485410d927a 0x122c0cb88a89547))))) (q (q (q (q (w 0x1d2405b87289153 0x2ac61f58610954f 0x17c654a848b0be1 0x35254ac62b0895) (w 0x2ad604f800d0202 0x1f5a54ac89f1529 0x1b4c36e4ab7950a 0x79c4ca4ab98d5e)) (q (w 0x112c4ce885a932b 0x29ee53d8372933b 0x2af6256818b1549 0xef253ac4c114e9) (w 0x19a444f8623127a 0xeb40ad4ac18cca 0x148c27e415b87c6 0x151441a4ac38a7e))) (q (q (w 0xfe61fc839c958f 0x1a62565c0eb0c55 0x149c3f340f981f2 0x2b4629385ac8d33) (w 0x20fa569c5250295 0x17d42f94ad59182 0xf242518aca95af 0xebc42088430e22)) (q (w 0x1a04375484390a6 0x22ec446893095b3 0x22ee49a839c911b 0x217249ac3af06e5) (w 0x1aca491c7111246 0x1f4448747b38f66 0x13f401a82188fa3 0x162c2c782db09fe)))) (q (q (q (w 0x14940f585a70433 0xedc10084f695b7 0x2a960c28aa495bb 0x27fe1d789ff0e21) (w 0x7624984990039 0x2a9256ccad9070d 0x2b6c3ea4aa5895a 0x2b8629285ac95bf)) (q (w 0x1da42a18a6909d9 0x1c5443d85bf037e 0x44c2418a53083a 0x111422583c900c2) (w 0x1aac44f80e713fe 0x1cc41b986af0d16 0xb944944113875e 0xf0c21085d30c56))) (q (q (w 0x1b742b0874b0b02 0x21f41e585490402 0x39c1d084fb0a72 0x151c48286f6837f) (w 0x44c20e857d0dba 0x16242c581bf0792 0x149454285a70fae 0x1a2c36989810e12)) (q (w 0x1acc357893d0c4a 0xebc569873106e6 0x2b7c0e887c30002 0x1a141f8411395b6) (w 0x7b41fc41bf87c6 0x19142c58ac309f6 0x14943e9887d119e 0x94e12987d685cb)))))) (q (q (q (q (q (w 0x16041e1c6f70db9 0x24f436987091406 0x1f5c25582530d5e 0x149446082e50aba) (w 0x2b6c08987cd15be 0x10dc03e411388c2 0xa3c30f811a80fb 0xa041c3425380c2)) (q (w 0xf461e8811a87f3 0x13f41f981ed0739 0x14942df859109f6 0x1a7c4278934873b) (w 0x94e0cc825287e7 0x24f4369870913c9 0x12dc2a984530d5e 0x283441443b5876a))) (q (q (w 0x2b4227dc69b0b3e 0x1faa27ec7e708e6 0x17a41698553940a 0x744399461f8aba) (w 0x17ac34c8248920b 0x167441f42498bda 0x24d62928ad48d33 0x11324ffcaa31059)) (q (w 0x1a642d44ad58b3a 0x2b8e23a8ad08d33 0x19ac36987db05d9 0x1f6e38886b30d5e) (w 0x2b6c56f855d05c9 0x2ade2f48ab695cb 0x17041c685451109 0x2792574c1b515cf)))) (q (q (q (w 0x2ba43b484bb0696 0x1abc49e86d30e12 0x52c1d7873106e6 0x117437b85e70f9a) (w 0x169c2d687d70b12 0x1f0c55b87c51182 0x2b943e985250882 0x44c56d878315be)) (q (w 0x15de07e85768227 0x17922fec5fd07a5 0x18aa0bac17504f2 0x18240114279896e) (w 0x1a941de40238d02 0x195c32f884f0c46 0x14da2f2c619077b 0x1604491453786c6))) (q (q (w 0x1b4c17b86dd066a 0x1c441e586af03e6 0x162c27f46a58a92 0x3e607e80f8956f) (w 0x2aaa361c0530d85 0x30c2f84adf833e 0x214422b4ae58b36 0x17d42b885f307e2)) (q (w 0x122405980c508fa 0x2524472862687e3 0x210a472c2b10606 0x1a8c421c84f0d16) (w 0x21441e44aeb8d3e 0x20060d1880095db 0x10bc0cf86c30251 0x1b0e3af87210346))))) (q (q (q (q (w 0x2bbe31585710889 0xc9c54788170ca6 0x19ac44f87090656 0x1acc355893d0046) (w 0x21341da80eb01e2 0x166c109833f0292 0xebc08982b10606 0x195c421865c8293)) (q (w 0x14c31583cc902f 0x10b44e488409087 0x16062c08a6a9393 0x12ac47e83af1082) (w 0x6444504a6b8a92 0xfda450c9490916 0x1b3c36e43f78b36 0x2f42cd85e495e3))) (q (q (w 0x60c08b45e581ce 0x21d449f86ee95e7 0x2bde569874495eb 0xb1c35d83eb13bd) (w 0xde432989a9133a 0xc9c560862d0676 0x39c2f2832d0656 0x1fec18881d10fd2)) (q (w 0x166c2668af7017a 0x17ac0a443eb8226 0x169c2ce883f0293 0x20ac0e887e90a4a) (w 0xfae3fd881107d6 0xe3235dc4ad0b99 0x5e41c64137826e 0x24f438849df866a)))) (q (q (q (w 0x2be62f38a6a95ef 0xebc35e89190ec1 0x20ac57c883b054e 0xfac089874515a6) (w 0x18b44ef818695f7 0x19ac31281d10fd2 0xef44c549df8d4e 0xac4073830703ba)) (q (w 0x7442d387e9156e 0x277c22583a10a4a 0x2bec05e83eb0b36 0x96a1f5c9350226) (w 0x50c1f549df882e 0x79c14e822e87d7 0xf3222ac07108aa 0x19ac34586370042))) (q (q (w 0x1a9c351832b064e 0x166c475844b07ee 0x23f2010c3030562 0x8431584b30b62) (w 0xed43ed80f101d6 0xcfc18183af0a92 0xf601e83ce87ef 0x175c20582670f09)) (q (w 0x24f4319870902ce 0x2af422b83e70d66 0x62c4e184ab081e 0x24fc22b41678686) (w 0xe1a205c4ad0dde 0x102a207c19f051e 0x109c1e9440b81de 0x1a242b0463388fa)))))))) (q (q (q (q (q (q (q (w 0x11141f683e70792 0x3c423e862b07a6 0x2cc1d785490fb6 0x12dc19f81130b36) (w 0x11221f6c89f0966 0xfb4344c44b1562 0x12dc089859b113e 0x18cc01043ed8966)) (q (w 0x214c228862b0792 0x1a1c35582ed13a6 0x12dc25983ed0cca 0xfb619f81130562) (w 0x18ce1d78925155d 0x166c31583f10889 0xfc605984a30952 0x1abc4d2868b0079))) (q (q (w 0xfc201ec8530762 0x10b4158803d15d6 0xcac0f1403d8226 0x11620f1c2cf05a2) (w 0x189c2258449048e 0x19a4471889f127a 0xac42cd82ed0cca 0xa741498834848f)) (q (w 0xa7637884568527 0x1874355803f0231 0x944c5403f81ca 0xc4405e859b059e) (w 0x109c02d85fc804b 0x1a8c34583c9079a 0xfc606e862b0896 0x8041dbc3b71349)))) (q (q (q (w 0xac418181928bfb 0x10419581668327 0x1bbe2f68aaa82cf 0x4e433b863102c9) (w 0x59619b8a2e8273 0x91a318c1ad0e35 0x91e18184b3067e 0xa4648c82911009)) (q (w 0x151424a88ef0991 0x12264c8b30b86 0x148c29f837b053e 0xa7e25d85cc800b) (w 0x18621bdc40d1561 0xa741bc86b30c12 0xc4405e82c709b2 0x61a206c0e70562))) (q (q (w 0xc440c786270cb2 0xcac30c41878562 0xcdc19d88e30ca6 0x21644d4861d0ae2) (w 0x13660ce86ff0952 0x44c18180c307d9 0x148e24185a287db 0x18aa2d1c0e7048d)) (q (w 0x10bc1e746598b62 0x4a43908053075e 0x1ddc07f81a3005e 0x1bc63a187e70ebe) (w 0x279237fc19f08b5 0xd1c3be832b0f02 0x62c0208343094e 0xa3c4c186fe868f))))) (q (q (q (q (w 0x13f439944a78866 0x13ec3a144fd8fc2 0x2bdc33444fb8d36 0x2f427d84fd0326) (w 0x10a42918a628dff 0x1a7438f875b0ee6 0x1bc035807108e6 0x4f4537812d00a6)) (q (w 0x10a606180ad0b36 0x29d423f85b90b85 0x1c9c394849b0352 0xf942148a4d0e86) (w 0x364078847d07a6 0x29c06182c50dfe 0x13f425984b70976 0x2f425583eb09f6))) (q (q (w 0x19ac0c943e58226 0x18ac42980f10d66 0x12dc05380b307ca 0x12ac27d84fd0966) (w 0x18421f2c113017a 0x1a141e48445084e 0x11cc27744278d3e 0x1f8422a871e8853)) (q (w 0x107421487990ee6 0x20421383a30e6e 0xf2c2f081f30dbe 0x128405e80a70b36) (w 0x4f42f484b3096e 0x152408980c30976 0x20625583af07ca 0x1c438f828f1319)))) (q (q (q (w 0x4b4537803b08e6 0x4f404080d9049e 0x31406180bd015a 0x17a425d84ab0226) (w 0x744058403b87ca 0xfb408982c50076 0x12ac08980bd014e 0x2aa01dc3e50bd2)) (q (w 0x4ec226858d0b1e 0x1a74414875b0ee6 0x4b4037806b08e6 0x30c056813d14de) (w 0x142c0e686108103 0x11141e489e507ce 0x1a2c3698709128a 0x1abc49e866b113e))) (q (q (w 0xed422986b30d56 0xcfc053859b075e 0x13ec27e82b10076 0x2ae08980bd0186) (w 0x126c05583a113f9 0x20452680c30e4e 0xcfc14e80d901de 0x13f418182b10076)) (q (w 0xb141f580bd09f6 0x160422940818226 0x2ae2a483af11ae 0x204058c5e90076) (w 0x1ec0de87168103 0x14c241841d085e 0xebc53c84450792 0x1abc34586ab113e)))))) (q (q (q (q (q (w 0xe84452407b9082 0x162c0d1890900f6 0x1a6c22687530ed6 0x1abc34586f10a4e) (w 0x1afc38483471082 0x1abc427893d0da6 0x29c2cd83af1082 0x2b41f581490bd6)) (q (w 0x44c05e80a70186 0x1d0a01dc0810076 0x44c05e803b15c6 0xee0588081099a) (w 0x86053862b0041 0x91c07880eb08a2 0xec08984b70966 0x142c4a2407b814e))) (q (q (w 0x19ac384864f0bb2 0x1acc355893d0b62 0xebc1da84530042 0x8614e80f101d6) (w 0x20627d807b09f9 0x1124058c483119d 0x2ac209dc59b113e 0x45c138844b031e)) (q (w 0x1acc3558625113e 0xc442cd87111112 0x80c2c281e2822f 0x16c2fd863b0c7a) (w 0x1824480868b079a 0x112c353869f0d46 0x4f6188859b0c56 0x6f6000869b1019)))) (q (q (q (w 0x45c06e80e50279 0xec0898213075e 0x20425984b7037a 0xec08980810b46) (w 0xcfc0104081837a 0x13ec27e82b10606 0x20401d81130b36 0x74409d87e68043)) (q (w 0x10341d784530d56 0xfac08980810042 0x168c20640218076 0x231c2418a9a8103) (w 0x149c2d38589075e 0x166c0e6c1d10fce 0x841f5803b0226 0x8601081bd0292))) (q (q (w 0x24140e88ad30fc1 0x9c435080de8293 0x45c06e80e5027a 0x12dc2598149075e) (w 0x8401d81130426 0x29ac01085e90156 0x2aa06fc0210bd2 0x37c01085e900f6)) (q (w 0x401d81130102 0x17a453580df05c2 0x12e408b40218042 0xee05e80e1096a) (w 0x1732040c0e115e5 0x1faa06fc311017a 0x8409ec1d1150a 0x78e5678a52837b))))) (q (q (q (q (w 0x2a144168ad30e8d 0x1c9406c802e8407 0xb4c4e48adf007a 0xbd42418539107a) (w 0xb8400085c30b82 0x2b40e78589099a 0xc0c101840b0ef6 0xfac0de87470562)) (q (w 0x1a4201ec0210226 0x2a6c0028495093a 0x25e4168424f8f52 0x10b457588170896) (w 0xf4292824f107a 0x1d8c0e785890b16 0x418182b10b36 0x8410188e505c2))) (q (q (w 0x2a1408981bd07d6 0x13fc1d0899c807b 0x170c0ee83790b22 0x2b04292870d0c5a) (w 0x166c24d85e5077a 0x61c3b180bd0606 0x166c26c431181ce 0x2f417080010606)) (q (w 0x20b21a3c0e7081a 0xdca188c3470622 0x112c224811506f6 0x1994334889f127a) (w 0x167440783350c5a 0x61c25083470622 0x401e80bd081a 0x166c01081bd05c2)))) (q (q (q (w 0x1cca010c3eb0226 0x2be4540403d9516 0xebc35e81d10ea6 0x524266803d027a) (w 0x1964222403d8226 0x11f428585710c9e 0xd2c10089e5076a 0x12ac158859b13b6)) (q (w 0x1abc36986ab113e 0xebc498893d0e12 0xbd43bb41498166 0xc4624e8a58837b) (w 0x18c43fc88cf000a 0x75456187a0800b 0x233c14887f8868f 0x3bc0a48a150906))) (q (q (w 0x29c2cd8005037a 0x2be41a385890956 0xf408981cf0b16 0x1417a875e800b) (w 0x1af40e7858915f2 0x1352002c3af0226 0x120c21687250312 0x2464148883d054a)) (q (w 0x1afc4a48763049e 0x21d4355884f113e 0x1ea4318877b0c26 0x73c2c4859d0ffa) (w 0xf408983af000a 0x1d1c57c8742800b 0x1423a890b15a2 0x22141c64005899a))))))) (q (q (q (q (q (q (w 0x121c04e8a948293 0x2b741da86b30d56 0x3bc1a588751112 0x16245748729013b) (w 0xb143938a53039e 0x1cb405381130b36 0x16ec10b41bd875e 0x93e0e0890f0726)) (q (w 0x93c0de8a850e8d 0x1439687350e7a 0x2743b941bd807a 0x1e643ad86310186) (w 0x44c2cd85250296 0x16b204ec3af014e 0x2743f984731146 0xf400281bd0426))) (q (q (w 0x14e44c08564813b 0x10c42a485c10d5e 0x1c7c41485bb10ea 0x18c412782170ee6) (w 0xa9c152827b075e 0x162448742179232 0x85e10b8799141a 0x85c3f985e3010d)) (q (w 0xf4002809d029a 0x160028203037a 0x14c0ee85250461 0xbbc08c870d03e6) (w 0x1acc33586250c12 0x39c15880bd08ae 0xa6c1c6403d860e 0x2760d3895d010f)))) (q (q (q (w 0xebc36484cf1345 0x2f42cd8307007a 0x166c57c81cc807b 0x1faa0dec03d017a) (w 0x6f423a890b11b6 0xf6266810b007a 0x9342e187811311 0x182438486190e1a)) (q (w 0x121424486b3127a 0x115c26883450906 0x12ac163829d142a 0x6f615880bd0b36) (w 0x2f42cd88df1429 0x6d40438392839b 0x120c48881ce810f 0x2f42cd86c90407))) (q (q (w 0x1f8210bc113000a 0x7443b542319516 0xa6e0e88786849f 0x1aac44f82030891) (w 0xebc05e859b08a6 0x93c14d80868407 0x85c11882030976 0x140858113007a)) (q (w 0x1f644518440800b 0x4f410b8213000a 0x7844e74005842e 0x89c331879a807b) (w 0x3c42fe413d866a 0x259435682268407 0x27b43de42178cce 0xb4430b82248463))))) (q (q (q (q (w 0x80c2e58345007a 0xc144f5879b02ee 0x1b4c35f823103f6 0x1924304889f0d16) (w 0x1aac357884f0cd6 0x12ac57c89310d66 0x93e1d782b10b36 0x3bc14dcae70ecd)) (q (w 0x28342c481c70efe 0x279c3ed42a78f6e 0x14843de8549054e 0x1cbc3db81c70296) (w 0x173c22942a7805a 0xc1442a884f1202 0x1e64239872c86e7 0x9b42c488050b52))) (q (q (w 0x120c1c9838d0b86 0x89a1bcc59b0892 0x504029875b046e 0x8de06180ad14de) (w 0xdee1c6826d1009 0x1ca4393849b12ba 0x30c11b872d149a 0xdcc31f869f06f2)) (q (w 0x26944ed80d91116 0x93c15381fb060a 0xb140538005075e 0x239c22442378562) (w 0x7e60fc83b6849f 0xd1401e80850599 0x19ac32486090f36 0x1acc420403d8562)))) (q (q (q (w 0x166c25586ed007a 0x17bc33780c303f6 0xc1410180a7018a 0x21605982b10f5e) (w 0x1bb401e86b306c9 0x23dc23984eb0942 0x19bc04287f30bc6 0x31405987550bde)) (q (w 0xc14101859b0186 0x29c39a81fb0562 0xf600282370f5e 0x2be446380b10ff1) (w 0x19d2042c59b075e 0x26427581cb097e 0x1db422481af0906 0xebc1b989db0d3e))) (q (q (w 0xf404287f308e6 0x8dc39a87af03f6 0xf62cd80050562 0x70424d837b0725) (w 0x294c5438a4d010b 0x167c2d4872d058a 0x2a1c2d440998e66 0xc920e5c59f0163)) (q (w 0x77c1d184b70966 0x8a422584530aca 0x192444f884f0dd2 0x1a3c343868512b2) (w 0x290c10d8549079e 0xebc2ba86450e86 0x72c39e804707fe 0x1cbc399859f0132)))))) (q (q (q (q (q (w 0x2662cd80a70e5a 0x72e2c4859f0c19 0x156c2a2831d0a01 0x6e41c68351029e) (w 0x14843af87a11232 0xe840e585a709c2 0x1abc44f868b087a 0x2be442082310d56)) (q (w 0x166c05384ab075e 0x30c002803d0132 0x1f8448787528437 0x29e211bc5890b3e) (w 0x18c25d831d1432 0x1c7c2ad87730a8a 0x1bf41a88359029e 0xa9e3ad8919071a))) (q (q (w 0x28343cc87e10f6e 0x30c10d88f3046e 0x1401e8099058a 0x20141ab838c8437) (w 0x1d7c3d089190372 0x120c2d3852109c2 0x2be435e88c70396 0xf404c859b075e)) (q (w 0xde2166c21b000a 0x1ca18ec6ab113e 0x4c43b580d70dc6 0x36425d8141043a) (w 0x53418e871108a6 0x71c2398a0d046e 0xebc16287e10f0e 0x1e6450882a686f3)))) (q (q (q (w 0xa8427c8038854f 0xafc0b5869d0722 0x40407d8121023e 0xcd417b82f90246) (w 0x279424183a103e6 0x1c24224844b0a26 0x1abc49e889f0da6 0xe63cc84530d56)) (q (w 0x12ec3b9888b137d 0x1524153814d0072 0x16a42d385211052 0xde4502859f0f6e) (w 0x26410d82cd075e 0xe601e859b000a 0x1fcc2d38af91449 0x1cd43ec8a050b3e))) (q (q (w 0xd7a01cc03d0072 0x243c551403d959a 0x2662db82c514a6 0x114a091c483110d) (w 0x203c25084e3063a 0x13341d78acd06be 0x167404c890b08ea 0x26601c872d0e8e)) (q (w 0x19a41d185f30c0d 0x80c49b84450bea 0xac40fd830515d6 0x25ca10dc3af0b36) (w 0x1c9435780630d16 0x1fac25686fd08a6 0x20f4216821b1452 0x201424183af0c8a))))) (q (q (q (q (w 0x6e41c6833504da 0x1ea43b1882d1232 0x30c05980c50f82 0x7641cf42a7941a) (w 0x12541c6835f0036 0x6e44385b70372 0x127c1af847b101d 0x2b3427a801b0e9a)) (q (w 0x169c459831b110e 0x18c4b9401b941a 0x30c00d82a6859b 0x3bc3bd42a7800a) (w 0x9541c689a5110a 0x6e415881fb0b82 0x1fac37283af1232 0x167c3e087a90ec6))) (q (q (w 0x30c15385890b3a 0x96a153c2c5000a 0xf7423d85db0ada 0x22cc18d8887093e) (w 0x12b4420431d8b6e 0x1a7c575884f1452 0x9b440284830892 0xde648c81b9071a)) (q (w 0xb3430986e30e49 0x1a8c427868b1082 0xde43b189490d3e 0x10b41d787a90b36) (w 0x1f044168645107a 0x53400d4379941a 0x6e50685a7063a 0xa9e00282a706f2)))) (q (q (q (w 0x3bc3bd81ad15cd 0xebc15881fb134a 0x1f043d487eb0dca 0xa9c2c4859d0b3e) (w 0xb1405380050132 0x106440740998072 0x1f62153c5b70bba 0xa9c19a88ef0436)) (q (w 0x19142a287f9085a 0x170c24185e30622 0x16742db878b1166 0x31405980c30eaa) (w 0x1f6210dc0050f5e 0x177c2a388ef13d6 0x240422984a10bb6 0x120c224869f109e))) (q (q (w 0x1e2c45985c30a8a 0x167410d83af0b6e 0xe404c87af0ffa 0xe605380050b36) (w 0x22f42d484e708e9 0x1cb43988531108a 0xb6427c88d08133 0x2be43e9421b85be)) (q (w 0x86c1bcc7cd063b 0xdee50685a70c8a 0x169c1bd821b0fad 0x1f3406c814086f7) (w 0x7ec43e8af912ee 0x17043d587d70f86 0xdec2cf8589117a 0x27d444240998132))))))))) (q (q (q (q (q (q (q (q (w 0x222c1bdc393071a 0xe46266872d0e52 0x7cc39983351011 0x1c2428989eb13ca) (w 0x114c357893d0da6 0x15241d783910976 0x16a423a86450e86 0x3bc1c8439f8e5e)) (q (w 0x7ec3a1847512ee 0x167c39982f513e2 0x1cbc398839f0b12 0xaec4f743918812) (w 0x41c4fa88350b76 0xe7c1bc87d6873f 0xe341c9826d0c8a 0x16a450681250b4e))) (q (q (w 0x2b9c0778768876f 0xde40fd81c712ee 0x1f5c3c187c310fa 0xde617a85c10f56) (w 0x1f9c51181fb09ed 0x3bc4bb43cb8f7a 0x1f843db877303f6 0xf2e1d783cb15f2)) (q (w 0x7ec1f2c0ef1441 0xf2c3e087eb0ef6 0x494573838d066a 0xde408389f108e6) (w 0xedc2cf858905ea 0x1404c8391024b 0x167400d40998072 0x2642e48a550037)))) (q (q (q (w 0x27b457c87f88133 0xe4650687f306f3 0x127c1ee847b04b5 0xc6c2e1821b019e) (w 0x1f744f543b78b6e 0x177440785470942 0x1ff21e5c3af0b6e 0x169c5068391076e)) (q (w 0x12cc421439193da 0x1db42298883096e 0x3c40758959127a 0x11cc36a80d901de) (w 0x7ec3f989eb0b2a 0x1f641d78af90a92 0xe442ce859f0ffa 0x1ebc3e289ed0ff2))) (q (q (w 0x1401c80990e6a 0xd2c43c4039814e 0xb1c2688a148133 0x2f42cd84ab01ce) (w 0x3840c286a88723 0x1f9c1c887d2830b 0xa841c743918bce 0xc1c00081bc8543)) (q (w 0xdaa0dec2e101ce 0x116c17f836b8336 0xd34432419b8336 0x1d2c26981f70b66) (w 0x1b044aa8a03155e 0x1a7c44f890110de 0xbfe2a484ab0892 0x15143f28885071d))))) (q (q (q (q (w 0x120c2e185c70b76 0x42cd819b05fe 0x22843a981a70f0e 0x2f418981850ed6) (w 0xc4c016434d8956 0xe40858a88871f 0x39c30243e7899a 0xfb63d9845687d7)) (q (w 0x39c1588ac10b69 0xfc2204c0bd0b36 0xacc13f440b88a2 0x192430482291316) (w 0x1b7427984fe84ff 0x1f9c13f854903ba 0x37409d86d30bea 0x1abc1d083a701ca))) (q (q (w 0x29e41f686b30d56 0xebc00080bd08a6 0x1ecc388413b80ca 0x27943ab86608833) (w 0x1c242a481df0a26 0x1384304827f0da6 0x4ec35986af127a 0x1c641d385f508a6)) (q (w 0x374072859b075e 0x420480650832 0x12cc315413b817a 0x37438c813b096e) (w 0xebc032841901ca 0xe3c09dc0bd0b36 0xcd415044558002 0x5e431687130b76)))) (q (q (q (w 0x268c56080610b86 0x1b241d784190906 0x11543bf87ad01ce 0xa861c780bd0b36) (w 0x115607084bb07d9 0x1dda22dc359141d 0xcd41ac89e50a92 0x1c2408e8179071a)) (q (w 0x1abc49e86250da6 0x11541d784530d66 0x12d60328418893f 0xe5c31544b9817a) (w 0x374228871909a3 0x12dc25984b901ca 0x166c0328645093e 0x127e150838f017a))) (q (q (w 0x18422a845b0ecd 0x1dfc3db83ff0e26 0x2f41c782a1093e 0x22e443e894c8543) (w 0x16a224fc7c312c2 0x41c298884509ce 0x1f0a269c0ad093e 0xa5c1cf44d98bfe)) (q (w 0xe7a14bc1c90726 0x6d41c9838d06ba 0xe7e45c877686bb 0x15d422a835d0ed6) (w 0x13642d38645052e 0xa840858a8909a6 0x15241a587da852f 0x19141ae87bd0ece)))))) (q (q (q (q (q (w 0x1edc3d685a701ce 0xa5e15082970f56 0xd76027830d0fc1 0x201214bc297005a) (w 0x7041c9859312ce 0x24bc3a8890f0936 0x70605680b7122a 0x27ca269c45b0ed1)) (q (w 0x7bc27c8241129a 0xae448a896b130e 0x42c032845509a6 0x53a0e0c1c10b4e) (w 0x25ac4c3897503de 0x1eac3bf82b9122a 0x90402781c08483 0xf9c15082971512))) (q (q (w 0x70601c810b000a 0xb143f383910699 0x9042ae81ca8483 0x141c781bd0f5a) (w 0x6f60e0859f0072 0x72e25583eb0f85 0x7ec50a857f0dd9 0x1b8c38b424181ce)) (q (w 0x9043f3876b0336 0x120c05682f5030a 0x72c08385c305b2 0x12ac2cf858f0b12) (w 0x15ec0bc888e8337 0x43b582ff15ce 0x15242f387870956 0x2a920e5c2f50fce)))) (q (q (q (w 0x1f9c2f381cb01c2 0x119c2e1848305ea 0xe40cd830d0f86 0x6f40e0859f0b12) (w 0x6140bc829a8337 0xb6407380ad0d52 0x1eac016877f0f5a 0x1425581bd0336)) (q (w 0x167c2c785890072 0xe3c204419b8382 0x12ec0bd86a8837b 0x409d41cb81c2) (w 0xe41c781c10b3e 0x2ba43b3413b800a 0x1eb407381cd0976 0x1409d877f0f6e))) (q (q (w 0x7042cf85890072 0x29dc42d413b8336 0x2b9c38f817900be 0x90425d87730dc6) (w 0xb5c24180ad03ba 0x1f340fd85c305b2 0xd2c14e405f8f32 0x127c26c41cd8976)) (q (w 0x2b9c25d839e852f 0x120c27380ad0482 0x170c16c89f105ea 0x162402f8297020e) (w 0x1daa02fc59f0b1e 0x72c4f884e715ce 0x1f843c385c3016e 0xe402f87c3046e))))) (q (q (q (q (w 0x66c0e0859f0b12 0xe4002835d0276 0x17e0cd81c10b3e 0x2b457381cb0ecd) (w 0xb644f884e70e9e 0x1dfc3db85c3121e 0x4ec02f87ab005a 0x7042c4858f0336)) (q (w 0xa8a02fc039000a 0x612083c2f912c6 0x77c1a7413b895a 0xbb42f2870d03ea) (w 0x4ec56083bd05de 0x2f42cd80e70562 0x66e19886e6830b 0x164c2db82d90fad))) (q (q (w 0x1254153801e8383 0x1f5c3c1896106be 0x169c27c82de803f 0x17041fe8545003e) (w 0x7e05681c10b86 0x8820c2c30d0309 0x1c94504836b1342 0x2b409d877b0dc6)) (q (w 0x225c16c82f503ba 0x7ec18681850fae 0x167c3e087a90fd6 0xf9c2c4858f0b3a) (w 0x61602f8039000a 0x6f600281bd0071 0x19420c80e11481 0xa9c33941c1905a)))) (q (q (q (w 0x1e1c3f0835f0922 0xa9c26f83848397 0x1d741ad85a908f6 0x72e18d88870396) (w 0x1dac03280e10831 0x1d742718a9e846f 0x16a44ff872b046e 0xe3c0de81c10b6e)) (q (w 0xe40858005017a 0x12d20dec18500be 0x17c01c80e7003e 0x2b340e54237837a) (w 0xe411b801f0382 0x7e0de818500be 0x7c0dec04f1511 0x7e01c810b000a))) (q (q (w 0x1d8c0e0c0b70969 0x1fac027890f01ce 0x16242ce859f105a 0x17c01c8005003e) (w 0x139c4fc401f830a 0x1edc2ce88870b52 0x61400f87c10efe 0x1eba00fc00500be)) (q (w 0xe41c7801f0812 0xebc463405f800a 0x61605e859b0906 0x233c3fc85e711f9) (w 0x61625585af030a 0x120c3fc85e705fd 0x1ebc0c285c305ea 0x4ec02f859b0fda))))))) (q (q (q (q (q (q (w 0xe405e8005071e 0x150c2df4185803e 0x1db4499848314b6 0x72e2db813b142a) (w 0x4ec0e584a11265 0x24cc18d8a5a8397 0x1ff40e580e10eda 0x166c00f805f030a)) (q (w 0x1401c838f017a 0x616427836480bf 0x120c22481cb8d3e 0x198418c82ce846f) (w 0x143428989e50b0a 0x9fc369870903be 0x1acc357893d0c12 0x17d42a483af08a6))) (q (q (w 0x1fe40e5844b074e 0x1fb42cd8237119e 0x19425c80dd01ca 0x2f4002838f0f5e) (w 0x1c620e5c01f0072 0x12dc25984510c56 0x12e407280dd0396 0x166c3f687af00ca)) (q (w 0x1401c838f017a 0x12d43d741cb803e 0x1401c838f017a 0x38435c4237803e) (w 0x17c0e5823701ce 0xde202fc01f0072 0x1f443f941cb803e 0xe405b8755015a)))) (q (q (q (w 0x72c00f805f0f8a 0x143d78039096a 0x24ac1b141cb803e 0x1f643b683a9046f) (w 0x72c06c80e701c2 0x17c3e2878b0072 0x7ec50d41cb803e 0x1ebc2a283330fb2)) (q (w 0xa9c19a88b3000a 0x170c05b87550622 0x72c3fe80390b6e 0x131c188427f803e) (w 0x1aa412089991266 0x906241813b0eda 0xdbc14bcacd0da1 0x9042e1429b901e))) (q (q (w 0x4ec3b6829b0942 0x143d7803904fe 0x72c3fe85b70f16 0x7043aa4241803e) (w 0xe412087f3121e 0x1ff42db80050f5e 0x1f620e0c01f0396 0x1ff40e080e70a6a)) (q (w 0x17c3e280390396 0xe408581bd003e 0x108c3c6405f800a 0x136c00389d900aa) (w 0x1acc31280bb0236 0x12ac22b884f0d7e 0x27b445c87f8800f 0x16742cf87fd0fb2))))) (q (q (q (q (w 0xe400f87af00be 0x2ae422b4005800a 0x7e296852b0956 0x22cc1c6825506bd) (w 0x20da01cc1b91232 0x143fa801f0036 0x2be4417401f8162 0x248202fc0050c8a)) (q (w 0x226c2ee82a70ade 0x3843f187751452 0x20dc2db80d901ce 0x2c400d873e8163) (w 0x1fd400f805f106e 0x12d43dc401b800a 0x1cfc05e81cf003f 0x116c3ba405f941a))) (q (q (w 0x1cfc07380e10fc6 0x193442240b1941a 0x7a0dec0ad016e 0x283439f81bd15b6) (w 0x1f3a00fc8250162 0x2094058801f00be 0x7e00287f50036 0x6c41281cf009d)) (q (w 0x176200dc005003e 0x1c0c22b850f05d2 0x28200fc6ab0d9e 0x7ac092405f8b36) (w 0x16742c782d9112e 0x167c3f1805f0f9e 0x522050c52f0a5a 0x4ec163877502f2)))) (q (q (q (w 0x7ac3dc40b18f3a 0x2b412b80b1061a 0x28445e88970e7e 0x7c02f87cf0b82) (w 0x14b4295852f0956 0x1f8c2ce88370b12 0x17c578401f8b3e 0x286296852b0a5e)) (q (w 0x281a058c1b50291 0x2c43ba84bb0696 0x95c54c873f01ce 0x2843e788970b82) (w 0x20dc3f1801f104a 0x6c2c4859d0b3e 0x1e74297852b0fea 0x6e3dd8005800a))) (q (q (w 0x145c28c80370f79 0x28654385ac803f 0x100c02f80b30cb1 0x80428288c7088a) (w 0x12544ed84830996 0x1ddc44f8291093a 0x1af431886ab0ebe 0x1f9c498859b0562)) (q (w 0xebc1728347107a 0x28456d80370a32 0x1428b851d003e 0x167c000859d0b16) (w 0x11cc414401f8036 0x16b428c80370e86 0x162c0028517003e 0x5e44d1401f8036)))))) (q (q (q (q (q (w 0xbbc19a8509071a 0xac41838ac10c5a 0x28605e859b01ce 0xdc058c5190fcd) (w 0x145c2cf858b0142 0x7e002801b003e 0x162417a85190f79 0x49628c87d28143)) (q (w 0x145c050803711aa 0x7c2c7858b000a 0x7e00d80050a3a 0x145c01b85190ff1) (w 0x6c00f858b000a 0x146401b882e8037 0x6c28b85a70b16 0x3bc0e64005800a))) (q (q (w 0x7e0d689be8037 0x29fa00dc2b10035 0xde256889f0866 0x7540ed88bb0a05) (w 0x99c09c40118022 0x19443148377123e 0x3b42fd800b04fa 0x59c19583271386)) (q (w 0xc3c1a180410316 0x2cc0628ae50956 0x1060f488348017 0x2864b2820f0251) (w 0xa076c56d0901 0x1e6c5478177066e 0x1a9c0ef81e10cd6 0xc3c2cd8449049e)))) (q (q (q (w 0x1712001c1fb0562 0x3b209cc5b9092a 0xacc47f40ed8a82 0x22ca09dc585056a) (w 0xce43c040ed81da 0x22420a4c5d50ba2 0x1a4c2294167875e 0x1894427803f1252)) (q (w 0x5de353869f113e 0x116422980e504f1 0x213c16782b50766 0x47430e861b11c6) (w 0x6f62cd818f090e 0x26ba0e0c9b90dcd 0x17ec12241cb8a66 0x76e2dd8ac6839b))) (q (q (w 0x226c2638921135d 0x167407f867106da 0x15141b1804083d3 0x16dc26440418b8a) (w 0x12742df41e983d2 0x16bc0a4420f8a86 0x182c13841498b86 0x1541f642418732)) (q (w 0xfa4192405581ca 0x95609a8563049f 0x8a212bc19d058d 0x17ec1a0824d0a36) (w 0x39408783870712 0x2ec003867f0c8e 0xa2c0ce810d015e 0x1e25580050bd2))))) (q (q (q (q (w 0x2be08e8aa90c35 0x1aac44f88df10d5 0x20f42db88410177 0x19453e410d8b36) (w 0x18244dc410f833a 0x122424286b3064a 0x29c4e488410a96 0x1421685ed021e)) (q (w 0xa2c464856b0ad2 0x43428f842d0bda 0x1e6a086c0050772 0x93628e83cb066a) (w 0x19ac12681e90fcd 0x1d7c2ce88410d66 0x13343d0883d149e 0x110c576424d8186))) (q (q (w 0x10b44e483af1082 0x434126851f0bda 0xa6a086c0050772 0x1e8441e87770b3a) (w 0x21aa126c4ad0942 0x1a0444f8387099e 0xcd409a86eb0dc2 0x99e49385510a8e)) (q (w 0x1e743ba85450da1 0x22cc11480570c56 0xe0426782c9088a 0x1a04324889f070e) (w 0x9c609a86eb0dc2 0x231213cc19d1325 0x12c046861502b2 0x127417e86910422)))) (q (q (q (w 0x17042e381390b26 0x3fc51f89690a8a 0x1ea425082e10b3e 0x12e30987470346) (w 0x80c4d28acb0895 0x166c15881fb15d6 0x12c3f5408d875e 0xebc13c808d0097)) (q (w 0x12a440a88370ec6 0x10b4121851f0946 0x23600283b90bda 0x166c046859d04cd) (w 0x10b428f84a10772 0x236002828b0bda 0x2bac101847d15dd 0x29c059859b0562))) (q (q (w 0x20dc3b1804b017a 0x128c25480050772 0x9dc138404b817a 0x249c2a88547066a) (w 0x2cc053804b0b3a 0xa2c121808d017a 0x93428f842d0bda 0x128425484a3095a)) (q (w 0x141dc859b021a 0x16dc46f89c88097 0xa5a046c0050bda 0x249c2a8876704ee) (w 0x23425084ad021b 0x1dfc3de87c10b3a 0x76c2e3404b8096 0xc9c330408d8b86)))))))) (q (q (q (q (q (q (w 0x1544f089290dce 0x1924312828b00ca 0xe9c35986091372 0x114c355889f0896) (w 0x73202ac59b075e 0x181407882cf01d6 0x1d1c50287eb0562 0x227c22583a700aa)) (q (w 0x114c35986ab0c12 0x20dc40a859b000a 0x6a451f4055875e 0x10643f5877b01b2) (w 0x20dc03284090076 0x23412c80550942 0x12c41687a90936 0x4e600283b9107a))) (q (q (w 0x4e43a384730585 0x23412c80550942 0x12c41687a90936 0x4e600283b9107a) (w 0x15340fb86d30a25 0x147c22980550d5e 0x238c0cd4055875e 0x47407281f70c3a)) (q (w 0x1940c7841913ba 0x1dea0acc32d0516 0x20540be800302aa 0x1d1c2398553106e) (w 0x1d8c02a84a102b2 0x20dc40a859b0272 0x20f4025882d0516 0x274202ac0050772)))) (q (q (q (w 0x364359812b0c92 0x7ec25086ed08a6 0x126c3f584eb0562 0x1d8c2398a050376) (w 0x2b405e80c30e8e 0x147c14583af00aa 0x141dc883d105a 0x166c05d40558096)) (q (w 0x151447787e08177 0x170c24188b30006 0x2ec22984a10aa2 0x200c3cc8825075e) (w 0x114a09cc5b7000a 0x4e205dc3af0176 0xe9c09d4139959e 0xc7c36989b90c4e))) (q (q (w 0x1acc35586af0c12 0xf541ee80a88277 0x4ec22984a104b6 0x20943ad851f075e) (w 0x16dc00288291006 0x1ddc04087428153 0x1a9c4be8a050c4a 0x120c001886b0fce)) (q (w 0x14417880d0b86 0x72a001c5b70b36 0x16dc05d4081854e 0x78406e86608177) (w 0xb3c1688727064e 0x1614296839b0c4e 0x24044dc86dd0a26 0x2224353869f0c12))))) (q (q (q (q (w 0x5561d7859b10d6 0x5e43a9832d06fd 0x55450284290f36 0x21ac35386810cd6) (w 0xcd420b88870906 0x249c2a8825b0a8e 0x147c14580bb0942 0x166c09c80a90006)) (q (w 0x16742db80050772 0x1e6c0f487e08007 0x2a63cc859d066a 0x108405dc62b084d) (w 0x16fc0fe85390aca 0x151c23b84950a26 0x2a415389af070a 0x19ac3698981041e))) (q (q (w 0x166c35986af109e 0x147c412859d0b6e 0xebc00288290516 0x1dcc07787e08153) (w 0x22cc2a286d111de 0x249c2a8825b0ab2 0x2a41b287110942 0x16742db8a4d0f32)) (q (w 0x2f405380b30186 0xc00283b9159e 0x24344ef89268153 0x2bd43a481398986) (w 0x28141d787530562 0x2a4529875b08e6 0x16dc2ce80030186 0x12c00283b900aa)))) (q (q (q (w 0xee01d80de8007 0x23e202acacf0f6d 0x1ee400281870076 0x4e43b3403b8f6e) (w 0x11cc50287ad0df6 0x1d3c196803b0e5e 0x1edc2cd800500aa 0x1f042ce85b70096)) (q (w 0x243c3a7403b8006 0x16dc01d80c300ab 0x12c00187c10f6e 0xee216810e8007) (w 0x29aa025c539144d 0x26e40a440a98a3e 0x122424286090e12 0x231c359893d0906))) (q (q (w 0x12ac2cd83af1082 0x1416980050482 0x26e412a40df8b92 0x1a9c35186091302) (w 0x22dc42e410f8516 0x164c2d78895066a 0xcb40ac873d0b86 0x43c43586890906)) (q (w 0x12dc25987e10ee6 0x152405583f70976 0x200c412851f0516 0x166c16980df1052) (w 0x141dc80030b92 0xc7c0de886a81bf 0x63c08e861d113e 0x1d7c3a1832d00ca)))))) (q (q (q (q (w 0x4e62cd882f101a 0x12dc259810f0d11 0x195c25981848293 0x1adc43581c1091e) (w 0x17ec2fa8177048a 0x39406e83a3074e 0x19412c84190e32 0x1d0c046851d075e)) (q (w 0x143d0882f101a 0xfc20acc14d0b36 0x22fc4a9417781ca 0x2aa0bec52b0a5a) (w 0x140c2c5e90a3e 0xfc2058118830f 0x1a24353889f0c4a 0xe641cb8718807f))) (q (q (w 0x61c25b84b3007e 0x534266859b00ca 0x1414585e902fa 0x524055403f8a3e) (w 0x5f401f80a70a92 0x56428f828b0bd2 0x53424d859b000a 0xc84359403f899a)) (q (w 0x1f9c1b282b103f6 0x13ac25081850293 0xfc2398a050376 0x134201fc0050936) (w 0x45c38c80e501ba 0xebc2cd800500ca 0x158c0f985f882b3 0x171c2c985390602)))) (q (w 0x36404683690b86 0x4ec39987110b3e 0x1cb4393872907ee 0x12cc2418159014e) (w 0x2ac0aa84bb096e 0x17a40be83af0a92 0x1409c851f0516 0x273))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1491011),(1,626470202069163837397414895669),(2,139094127206464),(3,2821217149834015280210598737047838566073442325),(4,89466672332408328712167432),(5,1427420573762594273583158377823164318768947221),(8,1139538260416290928),(9,119860593524869),(11,9076622340864383107224),(12,119860593524871),(13,38386641791565406776238111),(14,1013431426018943123),(15,106115154305177),(16,6235476935654840655937),(17,39553315465862251884559098612494665955785461350406),(18,51176677487409645257874831978396794886),(22,11274756136),(23,6235715653377287422097),(27,6916581478613943833437058046877713),(28,9408978994411341062297),(29,21269940085032647230263257857653940244),(30,1148557006153965730),(31,344405636727794184881725463292614346612756),(32,626473225859519980254772060317),(34,128450951049373550557331463),(35,15099961385),(37,911195502491727495911868735529),(38,549711270910478348705445650567),(39,15100870713),(40,59847953106111429574983815),(42,9335178524910208483356),(47,1878068121399910453),(61,230051983683180425373696955086250250264600),(62,68009789024702986265403524),(63,981897982156013608),(64,9408979023553633960110),(66,1139534413736198301),(67,1013416030373167263),(70,139102986289314),(73,53198639728292136364343429),(76,38690312097027455539666975),(78,869287647687991453),(80,70618482840465232215549145319133724708),(81,11437553313092724842521),(82,792320314347832162433081090065),(83,548888),(84,38690312209622945929814057),(85,38690312209626794623172695),(87,1967626490881175699824404712292360),(88,131953610006582),(93,308305598532137034946181034854480577105902836488749062),(95,138548129570897),(99,163423802254450953630540414980),(105,139104999022685),(107,98966516703367),(111,42041703699654386341720040455274831892),(113,2150098843603716468584700197396484),(118,9408979020804385071266),(121,2941281),(122,3456732573873856003056359062939966033562222596),(123,127553549811736),(124,6715330999293802741814),(131,9076667383459068919976),(132,100066162565253),(134,631425893670432541246077861918),(135,31149681047133483246896770925266819265551736840212),(137,761166618121920564),(138,12544308439912180023316),(139,144295676136062095571524805776225702428692),(145,17114832989),(146,131953475788852),(154,911162558709727164256689332265),(155,869299188129841180),(156,2821370964609397086860595221817971740567216148),(158,3874197742752631265241191791509512),(160,1013416029299327124),(161,2064473),(162,462803294968573465383741070605769349963782),(163,1860043827285901350),(164,326701314757148378406514033517661132333097),(165,15571099801),(167,869299743725289634),(168,6490688005465923810244328287346709),(171,11474451344426015637566),(173,314470925970209835031483506696),(175,8228238736214193242252),(177,1612345847780261895),(178,14905446628856175190060),(179,38386973837479376276873257),(180,2596462899286431431994423353262112),(181,139104060407987),(182,12148162581),(183,4503234736435614099234905578946695),(186,5172633493308611991602655088861334),(187,10597147007049768501242092292673188633361544044564),(190,4722875448458390200368),(201,11437553318590417379350),(223,314470925970250367978355417156),(231,2015401),(232,1499305),(233,2089201),(235,140198672515126),(241,9408979012004735025173),(242,1315111018065862660),(252,217903743117086608292313219079),(257,3247018800930479292423),(259,17114833137),(261,1148518522240098457),(262,316951037510582239310199111718),(264,95668787273862),(266,3449191),(267,770057041009729445582315241480),(268,135805256769700),(269,139103858761876),(270,972865490711134341),(271,1013430876934242399),(273,99516809453721),(277,97318457368713),(280,139099496120360),(283,860288146289737887),(284,138550747406448),(290,14905446628856040955950),(291,1416241615782932043631107450749210249950052372),(292,6715376022092312485942),(293,2596462900193605457092256698187824),(295,4021795576570601553964),(296,314466089676631050460212944918),(297,2596428230315058697712764352380945),(299,1967626490881175740369997511467028),(302,886458763716527409739390640166),(303,111225898279995991730692144),(304,11437233557518980341775),(305,11437508280944943357974),(308,128452426897000134244352014),(311,8892344075504449691793),(313,1135039057156775977),(316,2292152472179210990136295862509588),(329,837766848812695697),(332,1085473625552068770),(333,9408979023552425771167),(335,314463369556544345255868309524),(337,9076653868811560534184),(339,1148557009710866622),(347,7969808679346279424133),(350,693273020434010430175254290440),(353,8302034753247350333593),(357,11363464596172608667668),(358,99136086609457797749088273),(361,1144046261780881473),(362,16576921686),(366,15053034108739421585474),(370,1139509673113550900),(371,572019281593294910),(377,14093884491595690549279),(379,104465886920854),(395,140200685863071),(397,17114833101),(398,594265625204806612680134287412),(401,1974488),(402,4021795574921199894572),(425,871548476862200096563560718367),(426,38689205319405182567186464),(433,860288145685758111),(434,188022797303895),(435,5903665252851260727429),(440,76773873955536453938405523),(441,8376949634513436700469024761749545),(445,9334921795541790883999),(455,92362802372633),(458,108505778076172456452046886),(462,1139540462862475433),(468,104465887043734),(474,4685941417467823382590),(475,77078356133925925628059801),(476,92363339276341),(481,886437610318909035447551975476),(485,5172640920947002498001045308235817),(488,2109588500407713352724677369446408),(489,15053020595190753755202),(491,923326993851793540),(493,932334193106534532),(495,986377388634980484),(496,2941257),(497,15237582624165078949967),(498,5152182687586824798578071830839327),(504,86811828281751703562175220061578761284497768813068294),(505,1535775857283883033),(507,1427420574925851351195776895002644769279483924),(508,792320314938127972791786790944),(509,71780887918211005427820056093351346208),(511,1013416031312691345),(514,12282405027),(518,28413003779749663887237145),(519,792320314938272089629532815377),(520,500916914047728736808634654312452399169564),(521,15571091608),(522,153824911779835880272710558003357758464008),(524,26599578017205991810170888),(525,5172633493307947841262007134445718),(530,38386641647448567822131225),(532,1013431975908999321),(542,31060567273402878665893897481685491627932558630933),(544,1900727),(550,16510754985),(551,2596435660676373745414097042931732),(566,106390158108042179981344793),(574,1842008535035191302),(575,981897982155882520),(576,9408979019151762096290),(595,21270224078386015904499766873299623953),(606,15237433991633413005337),(616,3911115110478472429574),(620,3691844232878324771278199911030804),(624,128105319366710),(626,1499225),(628,3434472669205577010997255577311419462680887300),(635,257518127749439373908791050262),(650,14497013929),(667,6752283043033209102486),(670,200118431744044),(680,140204712902846),(683,1135007172259405847),(687,8560113505701406646407),(697,139104395993245),(699,1134994527540666500),(707,1945622117018779698),(715,7785350250207089180806),(716,2109524120271635952903890521079844),(734,316951037621190640108017229841),(752,1860035030454681622),(760,314471832406320128970423771156),(761,119687567288493311217205314),(762,1787965337157812228),(763,16980336797),(765,1823994134176776196),(768,102767992528881949518528532),(769,693301737034178025466791927816),(770,28413003779744716084813846),(772,3547445),(775,3514641),(777,139648580722783),(783,9371635111113523732534),(785,3514649),(786,3547417),(787,11363487114170745634845),(789,32039854985039649364393990),(790,11437373172956055117849),(791,2015321),(792,869287647687991449),(793,38690312209621296662372414),(795,28318010464897041616727438137182326103083518574596),(796,99517748945029),(801,3449129),(802,2015473),(804,3547433),(805,14942340130748496445506),(808,1819512527466643500),(809,1842030525603495980),(810,100617461932185),(813,15033770136),(816,262463237744544753136515039236),(817,2548009),(821,3547447),(822,140200685854873),(825,981897982156128310),(832,3547457),(833,138548264091780),(837,3481929),(838,1974455),(842,1080944183911415920),(843,80273342496854),(844,16913203326),(845,16174735529),(850,3712052377867605507012696975351830),(854,12953321521),(856,140204712992933),(858,8117288054694178070661),(861,240186967199421528761920856084),(865,1471314711133827302506517141242968103056126993750039207964),(867,3514721),(870,2941225),(873,3481959),(876,886458763938104515254779568166),(881,106113745019025),(887,2292179711696774792755624393572369),(889,693273021577830176428195479560),(890,9371635123209427206198),(891,1080962875139153972),(892,1144014365272825887),(896,106393626163482031922216992),(902,1387138925356941337),(903,1013398437112299536),(904,188022394642454),(924,2596462900193605457090606491222064),(928,257518127749439373908791050271),(933,14093889002892771942487),(946,1013429776952729733),(951,693273021577870709375000322056),(964,262470492037476332793191841836),(967,12987016787981905698841),(968,3456759796463128548495021526298933375638061060),(969,972865490711109768),(971,93997819650032720083730440),(973,11437260579666835972137),(975,93694038668630719478358041),(977,1785005566613209185579540687273992),(979,84628054252211732979302408),(996,99136086640987944151187464),(1000,1139534412930850964),(1005,272378243961112445065431015446),(1015,12101532535099063140420),(1019,14093889002892771704891),(1024,6235715655576512020613),(1026,1139531663883485346),(1027,7969808679346682142867),(1029,16980344955),(1033,111225898343048035781320752),(1038,119860593524822),(1043,15089914069593136472110),(1048,93394242224481038057799728),(1050,102266259734690),(1052,13023977846617617973310),(1056,188022998679639),(1059,1107989974220185750),(1060,99517144998021),(1061,21269757543337448693766007643286323225),(1062,1540300898059345990),(1063,3383639),(1064,2810185),(1066,3383607),(1067,6235715655576511996049),(1070,14093884496544566616126),(1071,2810137),(1072,1148555359033942175),(1073,11437535302542707580950),(1075,886458763716590463982934351910),(1076,1062970470419120180),(1077,1531287651155107860),(1078,1085473623941316767),(1079,3383679),(1080,7748766888976957281346654248435806),(1081,1072180899449252581919051669542),(1083,2596462894450396080603087229083670),(1085,4722938487854835621919),(1086,130304208404532),(1087,1148524020133937318),(1088,1134995623226376222),(1089,8302007698110253547656),(1091,17114833116),(1094,316951037621231175256127496262),(1095,2596462902913688519698325548236832),(1096,314466089676631053209595994153),(1097,1544798449768628244),(1098,855784546461016217),(1100,6490688005465702435804645159075861),(1101,1148518521434792086),(1102,1148518522240098454),(1103,3416405),(1107,103668968123693699798007840),(1108,38689205319405182567063581),(1109,97021019827456608211435552),(1110,89464347867010257324916761),(1111,1860047126223667287),(1112,58337533809459526922158240),(1113,17114833132),(1114,227055057428502),(1116,4685981949312566108185),(1118,16577372308),(1120,2089192),(1121,132504104542368),(1123,38387674854289324141756436),(1125,3023207),(1126,15571026103),(1129,2596462885684466236647276879806489),(1132,9076622340864785694855),(1133,1769655),(1134,1148524019664019609),(1136,111527244178577625325051929),(1137,3416373),(1140,287228687991249170362485997588),(1142,316941969902780275445450670109),(1143,1148522920622260386),(1144,26598877040946585889177620),(1146,725163659089330240),(1149,16979435613),(1152,3383655),(1153,792320314938127971692275114016),(1155,124524082295756912652320816),(1157,2089176),(1159,139104999973021),(1161,689133764974657566),(1162,12282405012),(1163,12101573072442370629657),(1164,106114684526745),(1165,93696436785893249061896230),(1166,21269757464108379263739997547835686920),(1169,314473646385345361272891752470),(1171,1148557009711120606),(1173,12282405037),(1174,93091568025198314727579684),(1175,100616253898804),(1176,12618144956902229598278),(1178,16912818302),(1179,11437260579666835972134),(1180,11437274093764252966950),(1181,2596462902913208890840510437507104),(1182,3514711),(1184,13208440776058101874726),(1185,100617461932165),(1186,11437553318590417379366),(1187,7748766872050630666602950733340734),(1188,1531277205525930013),(1189,8892199938872273248409),(1190,139104060448925),(1191,1612356293946572838),(1192,21270000853023623231395072899421569044),(1193,13577380161132121882672),(1195,119989097627488584571437060),(1197,2292152472179210990136295862616072),(1198,106114684543133),(1199,63475357754257671850197139),(1201,12953444519),(1202,3481897),(1203,9076667379610442653856),(1204,4503148070659668846165739286274198),(1205,12282405028),(1206,130870057148278909912268808),(1207,15975159621799385645094),(1208,99437395542479395497345032),(1209,99136086609457797749088264),(1211,4685981949864469381142),(1213,106393626163482031519563808),(1215,99135754527522178591957017),(1216,3481969),(1217,106692426456441132325404720),(1218,21269940112270350741253668589885849632),(1219,12282404997),(1222,316951037621190640108017164296),(1223,1481748054985441300),(1224,1135039060378656865),(1226,1139538264241578153),(1227,1148539963052384409),(1229,732894659248564768110910160904),(1231,12544308441011490234436),(1233,26296719373020321737285652),(1234,217903743633599948705191215126),(1235,445696498848221464792806924311),(1237,9371761225098101964828),(1238,864791195288018969),(1239,1148557009711120574),(1240,6715326459403781218327),(1241,84628054252205136379322388),(1242,76473819180408546650243222),(1243,1139516820744831124),(1244,93089686439286747905204244),(1245,138548934877277),(1246,102762974748769977029107732),(1248,72845455238512379174199438),(1249,38690312137562053356797984),(1250,11437274089915827929119),(1251,373884491442265116450773942310),(1252,38689795628729639025442903),(1253,720660063086346249),(1254,792320313167218020417991344145),(1258,2596309380212937400788363063328790),(1259,11437260579666835742739),(1261,314463369556566862705524523039),(1262,2292130179586285531538783794831380),(1264,89464679867871187450511385),(1265,819740904289386517),(1267,12953321535),(1268,99135754527531524440793095),(1269,13208364209914352427049),(1270,2072817),(1272,16980312245),(1274,139100369068205),(1275,8302034753247350349977),(1276,1148557006153728160),(1277,1148524018724503697),(1280,111225898343048036049813552),(1282,15100993689),(1285,17114833005),(1286,16510623897),(1289,2810153),(1290,35062317171089653530542100),(1291,188026622509143),(1293,31435318328784587556438038),(1294,99517748977817),(1295,7969808689242353901701),(1297,8855256897381701705751),(1299,911162558709718157057434591273),(1301,67102393539577835217404049),(1302,99517748904069),(1304,1148557005482770607),(1305,1107986125795221654),(1306,106115624075313),(1307,8264965591174996852832),(1308,138553096519884),(1309,316947712484917913868308840468),(1310,1080943079768596521),(1314,1148524020133961878),(1315,810734804546076693),(1316,115457138711697588155244575),(1317,59243416400319521383055493),(1318,1008905282778824725),(1319,1080962876816883733),(1320,1531345377126187028),(1321,98966516727829),(1323,16322454054790491575328774),(1326,16980345011),(1327,1139531664151838868),(1328,1720445434923409502),(1330,99135754527527676284313625),(1331,93693817303195486355972121),(1332,8302039248048468779060),(1333,38690312209626794824499287),(1334,59485184133944073361881420569929506837),(1335,46246947236024008235532309),(1336,108504929485408270180204552),(1337,89464347826481708969263112),(1341,257521150100958464220858728473),(1345,8302007698110253547668),(1346,2089129),(1349,15033884824),(1350,711616023815725079),(1351,11437274090465718059055),(1352,21269940117222110898395189687334731793),(1353,1144000077460652053),(1355,16980566257),(1356,139103321890969),(1358,54407860691310544421986436),(1359,140200686051488),(1360,17114603673),(1361,17114595480),(1363,711654513232298005),(1364,227055661465687),(1366,972864940955279495),(1367,14093889002892973293630),(1369,21269940117222110898395189689482346528),(1370,824244503850426503),(1371,135805256892580),(1373,972865490711117959),(1375,287231409033718128991000567830),(1378,1139541009127833640),(1380,1085473624411054233),(1382,17114833069),(1383,140204712927389),(1384,16175005865),(1385,15100879001),(1386,17114734761),(1387,2150175607069896720337864199553028),(1388,111528129518700475409891360),(1389,1482921),(1390,31435318328784587556306951),(1392,1769641),(1395,9335178507317620768927),(1397,6916564149569198489879550831902775),(1404,4685981958661233901655)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2566788 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xac41b986570c4d 0x1d7c3f3851d075e 0x55615886268277 0xf8c2a4874b021d) (w 0x42c053869f10de 0x43e00285e90a3e 0x128425d89f70ed5 0x21ac24180ab07ee)) (q (w 0xa2c2f4817d021e 0x2814053813b0a3e 0xfc09c810b08e6 0xee42cd80df099a) (w 0x223201fc003000a 0x214449840df875e 0xf4c23e83b113d2 0x110c2448485037e))) (q (q (w 0x2a452640df81be 0x165c4af40a9949e 0x1b0c03680670d2a 0x1a2c094843d0886) (w 0x1abc07f81a3113e 0x21040a487770d56 0x12ac005851d075e 0x1e8441788290ebe)) (q (w 0x30c05683b90b36 0x172416980bd014e 0x2f405380de8017 0x147c002828b02fa) (w 0x14c538851281bf 0x1a945378a570086 0x147c05e82e101fe 0x43e2a483af0516)))) (q (q (q (w 0xdcc05dc2030175 0x1dcc08787e10562 0x2ac25d84b70966 0xa2c0be80df075e) (w 0xb4c054800b0a3e 0x172400283b90b36 0x29c05980c30006 0x1782005c03f017a)) (q (w 0x1b7c480837314da 0x6a4276841d026a 0x2ac25084bb148e 0x17a424d83af0a92) (w 0x145278a530a3e 0x6ec10f40a9817a 0x37e3af81490936 0x6ec27584a10155))) (q (q (w 0x142f484730936 0x12cc05d410f8a3e 0x2ac1588373096e 0x5f40878753075e) (w 0x37c28f828b0bd2 0x13340548473140a 0x30c05980a70016 0xee42cd803f017a)) (q (w 0x45a005c003000a 0x1eb4502872f02ee 0x1edc25b84b307ee 0xebc28c8a6b0156) (w 0x17a43d887b90b36 0x14001800b0f7a 0x11cc24d82c2807f 0x29ac05587b70942))))) (q (q (q (q (w 0x30c397874f0a32 0x1ef42f4803f017a 0xe00280030016 0xc92005c3af04f1) (w 0x26041e4856b0746 0xafc44a403f8d16 0x241a054c363106a 0x2ee21083e30a9e)) (q (w 0x120c4c0804b10d1 0x147c22989c90d5e 0x12e1d785ed085a 0x1f0c36f890113d5) (w 0x1da42a3836d026a 0x128425689270aa2 0x167428f83af0096 0x142f6842d0fae))) (q (q (w 0x106417089a68097 0x1cc206fc06509b2 0x1f343eb80df1542 0x1f4c02587cd009e) (w 0x37e4f680030f56 0x78a025c04b0fa5 0x37c02587cd1542 0x27b400187ab0fae)) (q (w 0x1f4c28f831c8097 0x23624d808c81bf 0x13c4214849714d1 0xf0a087c1af08e6) (w 0x18ac2be83cd07c2 0x106407280dd07e2 0x147c3e387cf00ca 0x4d208bc3af0fa6)))) (q (q (q (w 0x1f0c20e89eb1196 0x4d2087ca05021e 0x126c276841d11c2 0x45c38a8a530366) (w 0x1da408787310b7a 0x2ac25084bb0966 0x1f3402786f7075e 0x12c2f480bb01be)) (q (w 0x1f4c3d5851f0516 0xe4f680050006 0xac419f8831059d 0x37e07881f88097) (w 0x18e2087c26b0455 0x3fc07c41178572 0x4e618789b881f3 0x31a09dc30d0f3d))) (q (q (w 0x76400b40c7814e 0x5262f6840e802f 0x5ba0acc45f0be1 0x67c3774015802a) (w 0x5de0788adc82df 0x9720c2c4051161 0x179c125418783fe 0x6ee22f82508337)) (q (w 0x2aa0dec4651391 0x11a420c40ab8a32 0x7062f584a6837f 0x12a0adc42102b5) (w 0xc54425404b8606 0x7364a984108397 0x520edc3050f35 0x119457c401587ba)))))) (q (q (q (q (q (w 0x7a60d286b483c7 0xbea0fcc0650de5 0x7bc06a8363013e 0x167c4b5898705b2) (w 0x47c00b41fd8572 0x5e170892f03ae 0xdb400b8acd11dd 0xb144858a310546)) (q (w 0x7f200bc2b90b3e 0x384519877b011a 0x19441681bf01b2 0x1ea43a383150016) (w 0x2e2cf8645107a 0x184c4b581ef0151 0x1bd42458a33037a 0x45c4d5861f105a))) (q (q (w 0x191441e800b140a 0x167c00b87a90f82 0x2e001800505c2 0x6fa054c0cf1179) (w 0x271a0ebc06501ce 0x6dc16c8129055e 0x51c35f420f819e 0x122c43584dd0afa)) (q (w 0x1c941078763032e 0x256c575805300c6 0x20dc41682d3085a 0x20f428e83af03f6) (w 0xc240eb874713da 0x1be41f24147800a 0x2a640a3420f8fd6 0x1fac18481d70e8e)))) (q (q (q (w 0x51e00080050f82 0x131c262831b08fd 0x1aec250810c843f 0x1dfc016800504ae) (w 0x8ae0e983b6821b 0x11d43f385210b49 0x42c1d784cd04f2 0xa6a120c005062a)) (q (w 0x9043f082438986 0x1940df80e10ed6 0x1e1c2ce8005062a 0x8ae11588c08483) (w 0x904399824b9542 0x90418481d68483 0x87c14d424d800a 0x8ac2ce872d0e52))) (q (q (w 0xf2c19a84f701de 0x14741d7859d099a 0xcf43a0421f83f6 0x1cf412187288457) (w 0x87c115824b0e5a 0x9340fd83af0a3a 0x51c2ce80050482 0x1edc0c78054843f)) (q (w 0x1674002810d1346 0x1cba02ac02d0b6e 0x1eb41d780550496 0xc0058147043e) (w 0x28dc1b183a88017 0x7f43cc89431256 0x15608587990ee6 0x126c4b584f90b8d))))) (q (q (q (q (w 0x25ba0a3c1fd021b 0x2abc106870b0b0a 0x674057420d8a92 0x12ac01d40af8956) (w 0xb4c18a87e10fce 0x2bc02a403b8b92 0xc5414f80650076 0x7f43bb403b800a)) (q (w 0x22b202ac10b0f42 0xf340f9868f0c92 0x37407284d105fa 0x2ac0df84b301b2) (w 0x17a40ad817d075e 0x145c08680550516 0x1942cf82b90882 0xec0028315053e))) (q (q (w 0x22bc342403b93da 0x13441f883cd0afa 0x152425980dd01ca 0x56c1d780ab037e) (w 0x1f8c3f3851f0bd2 0x1944f6803b0002 0xc540eb8005062a 0x14740f1403b800a)) (q (w 0x22a202ac73d0e86 0xb4c414875f0956 0x56e0f180af8b92 0x1dcc0ebc2371129) (w 0x56c3cc80ab0976 0x15432a80af0a3e 0xec4f682d30572 0x2aa0adc0050b92)))) (q (q (q (w 0xb4c3f387e10956 0x56c0f1c0050b92 0x7f4394415b93da 0x17a408680ab0976) (w 0x110439689ed0e86 0x56c01d8005140a 0x32c00a83da821b 0x124424b812d0ce6)) (q (w 0x6bc50f84eb01f2 0x2ac25084bb0ed6 0x2a44f687e70bd2 0x1ccc50684730b1e) (w 0x140ad810d0f0e 0x93c2b440158076 0x111c35189810ac6 0xe041c3832f02a6))) (q (q (w 0x174c2bd844a8153 0x19dc33c886f113e 0x59c41440a98152 0x54e0b38004821b) (w 0x1b7c05481cd088d 0x1b3c48084d1113e 0x25dc28984b301d6 0xebc0bb86330a92)) (q (w 0x5f40a980a983f6 0x434145851f0176 0x29c2e489ed05a6 0x1400a833f0076) (w 0x17a405d80a8821b 0x1cfc3a1851f0516 0x27b454c833f014e 0x1400a810d099a))))))) (q (q (q (q (q (q (w 0x195405740158076 0x75a054c0050fce 0x1f843cc87730572 0x2a405584ab0976) (w 0x13c4f682d300aa 0x1401d80150612 0x2ac11840158b92 0xee00284ab0bd6)) (q (w 0x1cbc14f81470ecd 0xec3db8a050b4e 0xb400287ad0b3e 0x1fa02ac0150efe) (w 0x171c2768543086e 0xea03fc49b0bee 0x248c562403b802a 0x243c24d85af0b8e))) (q (q (w 0x39c4d1818f0e9e 0x1402a833f005a 0x5401d87b7075e 0x15454c872e80ab) (w 0x2c00a803b0f6e 0x265441a400b8006 0x5602085910b76 0x19ac297852d0b0d)) (q (w 0x166c206862d048e 0xb84000833f0562 0xee18580e70376 0x1064f685191079) (w 0x2c00280211182 0x154460883680ab 0x15e202ac00b0a4a 0x2c2054c39d052a)))) (q (q (q (w 0x1f9a057c8cd15a2 0x110428c80bb93da 0x1f8a086c0050042 0x112a086c10d0882) (w 0x1acc1e2866b04c6 0xfcc0738711037e 0xec19f87cf0226 0x14292810d0616)) (q (w 0x14dc11d80148077 0xf041a9877701fe 0x120c44f86bf0896 0xd9446386ab109e) (w 0x12ac0ac875f075e 0xb9400888290b36 0x17244f682d30a4a 0x2bc23a8519000a))) (q (q (w 0x464f680b10a4a 0x2bc008847301ed 0x2092008c03b0a4a 0x1a6c502882f15f2) (w 0x44010873f0fc6 0x175a008c03b000a 0x19ac38489450a0e 0x12ac42686b3127a)) (q (w 0x27b416987d31052 0x4419f85c9075e 0x2c02a8519000a 0x17ac3818a60802b) (w 0x1f3c412805f0956 0x54010852f0a5a 0x2c02a8011000a 0x14644f687428023))))) (q (q (q (q (w 0x440a5873f0042 0x2c29280550076 0x11840058adb000a 0x46181801a8017) (w 0x561b18a2b12d1 0x6e35388730d3d 0xd5201dc51b0441 0x112a02ac42d0bda)) (q (w 0x4fc0b8405f89a2 0x1eb400387e6815f 0x26b400087eb0fc6 0x2692000c00506ea) (w 0x1e0738a7b0b0a 0x2c617786630441 0x3de231845f0e79 0x189422186cb0f1d))) (q (q (w 0x194216811b07a2 0x6ec3e0883d0a3e 0x6744f6800101ce 0x60028375135a) (w 0x1cbc3a381670e65 0x236c07b80050002 0x22e4414400188ea 0x1edc41687e113da)) (q (w 0x11d446d80010e7a 0xabc05840018016 0x2c611182d903ba 0x2c05689150005) (w 0xebc0fd895a81ef 0x42c0a680c700ba 0x1fac0788309058a 0x1b1429d803e818f)))) (q (q (q (w 0x17cc25484a308a2 0x17d402a84dd130a 0x1d8c06081970916 0x29c04d80f1018e) (w 0x10b43f588370216 0x143e0828b0a3e 0xc240fd80b0807f 0x1afa02ac7eb000a)) (q (w 0x65c24584dd116a 0xa2c01f80550ec6 0xb4c41e842d0a3e 0x1405687c113da) (w 0x11840f1403f88c2 0x1ef202ac46102a6 0x17ac4f680550156 0x1184002803f0956))) (q (q (w 0x1560a88386807f 0x77415781fb0b31 0xc2419f822305b2 0x14414828b0a3e) (w 0xebc0fd89408137 0x15602a86771202 0x147c145809b0eb6 0xc244f6882905a6)) (q (w 0x1edc41687e1067e 0x1400180f7007e 0x2c056800108c2 0x1cb405b874c8003) (w 0x10cc4558148807f 0x15f4288409b833e 0xc10d85a68163 0x42ce800b015a)))))) (q (q (q (q (q (w 0x6000859d0c5e 0x30639780b70e9d 0x2b43e8891513c5 0x7ec1d78006818f) (w 0x13b207bc51d000f 0x13c07b410d886e 0x58403e84ec81ef 0x21ec39481a90982)) (q (w 0x1d1c3a1847f0bd2 0x12840d9807e80fb 0x21ec43b87130ece 0x1ef419f85e904a6) (w 0x1f407380f70f82 0x171c0f781f10a86 0x126c2b985f714be 0x286a03ec005009e))) (q (q (w 0x39c03fc1fb0a3a 0x15207bc005067e 0x1d0c2f4828b0a3e 0xcfc07b872713da) (w 0x31c03e8a930182 0x4027800b015a 0x4b202ac003000a 0x12ec3b581af01f2)) (q (w 0x1fac270861f0156 0x1f623985ad140a 0x6bc4278a170259 0x83c110877b0c7e) (w 0x1f0441e81fb0516 0x31e28b8473009e 0x288c51e85e91319 0x14c0d781c50e1e)))) (q (q (q (w 0x364077812f025a 0x3de19f80ad00fe 0x1f6c3b380d91505 0x1ef42f4854910f6) (w 0x1f4063833f01ee 0x145c51682db03ba 0x16a42d689ed0b1e 0x2b402a8473140a)) (q (w 0x14000804f0016 0x19fc1bf40558006 0xcf4077807e80fb 0x3044f18243154e) (w 0x16dc4878005007e 0x15400b8aa10b3a 0x1184000800b0006 0x19ac36988668003))) (q (q (w 0x2a3a001c6b30d5e 0x5e19f855502ae 0xa4a011c2450045 0x196c000403f857e) (w 0x293c43e80a880ab 0x294c3c1808d0936 0x1f3c08985170a32 0x2c02a8001017a)) (q (w 0x2a629f80a88183 0x2340548519149d 0x1cb439f80210a2e 0x1402a849b0182) (w 0x11840058a530002 0x20dc020802080ab 0x1060008a85000a 0x12ac12480ab0175))))) (q (q (q (q (w 0x149400284410fc2 0x8c35940a98002 0x20a42558931002e 0xac4101833f105e) (w 0x5e2e482d30606 0x18cc28c882500f5 0x27b4169801705ce 0x84c1d782030bf6)) (q (w 0x2cc08580a70002 0x17242cd800b018a 0x2a4181833f0562 0x160208055000a) (w 0x1f3c08989ed0249 0x1545698001000a 0x456d84610002 0x164c184da8003))) (q (q (w 0x2e194832f0ca1 0x12a00bc06900a1 0x4da011c32b050e 0x22641144041899a) (w 0x188c4b2867f00a3 0x147c145811b0c42 0xb24114405580ca 0x1ee07389b080d3)) (q (w 0x146340864900a1 0x1b2c48b845109b5 0xa2c02a80510d1e 0x147c032842d033a) (w 0xc4015809480a3 0xd240fa89368057 0x15607f889a8063 0x1dba054c3050059)))) (q (q (q (w 0x1a05dc4bd0c36 0xaa4119400788d2 0x1e28e80068183 0x592063c48d09b9) (w 0x3be1c48383050e 0x4a2063c42b018d 0xa0c1c440f780ce 0xcec1fc40f9865e)) (q (w 0x2e32580ef0016 0x2a077c0eb12ad 0xebc4bf400b818e 0x11940288278818f) (w 0x1104358896a80a3 0x4de28f825e824b 0x51e0f083a711d1 0x27720a6c0010f95))) (q (q (w 0x139c52e4151851a 0xd5c4b1838d05f2 0xe34273880482a7 0x171a0abc1530716) (w 0x166c3e541598a8a 0x5642738a51030a 0x54c08e861d113e 0x1940ab814f06a2)) (q (w 0x13c39d87b508de 0x1e542cf88db03a2 0x24543e541538002 0x54c00080ad017a) (w 0x1020a9c0010e76 0x6040c6877106b2 0x1cec0a983ff0e3a 0x10650280010f2a)))))))) (q (q (q (q (q (q (q (w 0x175a0a9c0011039 0x55e25785e70a9e 0xab20acc5190fdd 0x14f20adc23d047e) (w 0x2aa0b3c6530db6 0x5c623284ab0bce 0x5de3ca80010f49 0x3d20bec59d0101)) (q (w 0x2ce15880b3018a 0x3d62f68ad904bd 0x1e9a0c0c3450fed 0x4341418580ca) (w 0xf7c1eb83db103a 0xc4c0c2417782ee 0x32c0688696830b 0x3ec08086968197))) (q (q (w 0x1b4033869681f7 0x1ac037869680cf 0x4e009817680d7 0xea036c19f1399) (w 0x147c07a403b8516 0xebc4d2418d8516 0x19453941a983f6 0x6ee31189b28367)) (q (w 0x2d44a840b7816e 0x6fe1588303031e 0x73611386cd13d5 0x1f52063c469018d) (w 0x7ec106414d829a 0x75e28d8309067e 0x15ec3c483a30889 0x227c437885d0fee)))) (q (q (q (w 0xa1c14086c10d7e 0x270c28c8ab309ba 0x17ac2a48169095e 0x10b409a41e3885a) (w 0x19ac10a86d883eb 0x7f62e9870b0e0a 0x174a09fc13f02e5 0x21bc4a34173867e)) (q (w 0x5ca106c5491202 0xe8c4cf417390c6 0xcfc1858386841f 0x1cec05a8758842b) (w 0x30603880c08437 0x87e3da899b103d 0x1cea0a7c92b029d 0x7d4415422b8002))) (q (q (w 0xdea0fac83b0f7e 0x2d415e41b5836a 0x3de07e80f6816b 0x302003c30d000d) (w 0xc1401840c18a4e 0x59e29481668063 0x75a118c1d50dc5 0x147406341d78bd2)) (q (w 0x6162378184818f 0x52107c46b041d 0x17b404d4015834a 0x7e618681f88137) (w 0x6ca011c5e90045 0xc5402841b38a3a 0x51e062814680a3 0x2ca012c3970049))))) (q (q (q (q (w 0x65c00540a7814e 0x1d1405e87d48017 0x8ce4cb883e8167 0xbb2057c1a3015d) (w 0x20ea11ec2b113ce 0x1c4211fc32303ae 0x11043f442419126 0x20840a5874501ce)) (q (w 0x1efa122c7bf0a4a 0x774386424795a6 0x7440e78ab70fd2 0x2f422583a10a4a) (w 0x44c304889f0b36 0x1c4428c86b30d56 0x91c3a287bf1066 0x462124c821048a))) (q (q (w 0x166c1838241078a 0x1d1456d87d50166 0x2ce38886b30c4a 0xc1c05188810479) (w 0x2cc01081130ff6 0x20fc38886b30cd6 0x20ec34d8ad50fd2 0x20cc12387450492)) (q (w 0x91441087bf099a 0x19ac38381728167 0x44e19f86d70da6 0x2ea059c1430165) (w 0x1d1205dc06508d2 0x130c3bc80bb141a 0x128405980470b3a 0x8f6230807e82e7)))) (q (q (q (w 0x20fc250823f0165 0xd920b9c47302e6 0x7ec28e83af0006 0x12640af400388c2) (w 0x28e4391876100f2 0x13040568199031e 0x1de40fc811b097e 0x11a425e80bb0c36)) (q (w 0x5cc3a280e700ca 0x2ee05980470942 0x1de4556880702ed 0x18c4c640998132) (w 0xc8c41d415f8512 0x11cc059815f02e7 0x17a40b9415f8286 0x20ea0afc47302be))) (q (q (w 0xadc04c85e904de 0x50c0af8723038a 0x11c239890b107e 0x2ca04cc0bb0166) (w 0x13441e640bb800e 0xed433384b30d16 0x14741d781db0006 0x20cc056812b00a6)) (q (w 0x11843ea82b101be 0x17a095c0eb01b2 0xc1da801b0966 0x11840fd851d075e) (w 0x166c41980eb0256 0x11843ea82b101be 0x8f40d780b3008e 0x443bc833f0166)))))) (q (q (q (q (q (w 0x2ec3a280990faa 0x1c3a2401188c2 0x46059801108e6 0x4044b3821110fd) (w 0x1fa400887fa80bf 0xd9450982268133 0x28143f480bb83f6 0x13ac28f80630942)) (q (w 0xfd441d82730e46 0x2cc02384390876 0x20840a181af08e6 0x15241d781cc81bf) (w 0x18c50287e903f6 0x10dc41d82730e46 0x37c28b8a39086a 0x11cc05980470b5a))) (q (q (w 0x37e4108aa1107e 0x1fec3718323087d 0x2a8441f87a50022 0x37c1ec83dd1042) (w 0x236c3f440df88e6 0x37e23980df0203 0x4b4441821d1539 0x30c0a18a1501b2)) (q (w 0x2cc10987d50b36 0x1d8424184a11042 0x12fc2608a390932 0x6bc06f84f10852) (w 0x21b4139412b88e6 0x50c00880bb0ff6 0x2cc02387a500a6 0x10a42508aa1107e)))) (q (q (q (w 0x16b428b882101be 0x11cc0d78a050fd2 0x220c07e86828023 0x163c50f80110f26) (w 0x6bc239812b0b52 0x236c37180988023 0x2a8441f84730f4a 0x8f2008c0111042)) (q (w 0x1de43f485570696 0x20fc0598821140a 0xbc2008c0111542 0x208204cc9e10cc6) (w 0x2cc0088745000e 0x211c11b87788177 0x1d143d280d901c2 0x186c0b6811881bf))) (q (q (w 0xae406f8711109e 0x1fa42cf8047029a 0x1d1405980650176 0x37e410845d0022) (w 0x3f6388885f0309 0x299408a840709a1 0x213c345844b06ca 0x187430d8621113e)) (q (w 0x227208ac3af0a3a 0x31a08cc8610b26 0x12dc26840c7931e 0x213c435836508f2) (w 0x4ae3438685113e 0x21aa0a1c6451075 0x17a444f81a1090e 0x12cc22980ab0d56))))) (q (q (q (q (w 0x50c210843109a2 0x46441f812b14ca 0x2ec3f4859f099a 0x4743bc83af0a3a) (w 0x11c0328833022a 0x31c1d385f50c6a 0x204405980110e8a 0x36406e80e501c2)) (q (w 0x208422e80b301fa 0x166c0088745017a 0x2ec080401181be 0x146c50040118022) (w 0x2ae1608894808f 0x1d144ad81a31395 0xc240fd8007075e 0x20fc10587788167))) (q (q (w 0x10b4232817106a6 0x1de205dc0111056 0x14743df40c7913a 0x37e0d1812881bb) (w 0x2aa4070c20f0be5 0x396320863f113e 0x9ec14588dd0ff5 0x17d4072822101fb)) (q (w 0x1d1441f80eb0aae 0x1c0b881a9028e 0xb8406e88111066 0x80c3df81fb0b36) (w 0x117c3ea82b10152 0x20fa080c0111056 0x6ac18b40fd81fa 0x6c0708002822b)))) (q (q (q (w 0x1c8c08a87fb02ca 0x39407e822700c6 0x3ac2ab80ef0bf6 0x6a41d78745107e) (w 0x2044419800702e2 0x7ec2cd82e101ba 0xac405482030f7e 0x77c008882b08be)) (q (w 0x1f5408087bf03c2 0x20ac22f81a88007 0xd1431b401b8022 0x20cc0ed81d3107e) (w 0x20440f081df0562 0x83c2f9884081c3 0x1994334889f127a 0x6c07580ef01c2))) (q (q (w 0x80c2cd88111066 0x44415845f0562 0x1efc001883b03c2 0x155a070c7d50152) (w 0x14c00d80d901be 0x8943a280ad0ec2 0x259438682d11292 0x199433388e3113e)) (q (w 0x7ec2cd82e101ba 0x1f5415880a90f7e 0x384008882b08be 0x1fec19581648037) (w 0x37e3d2883310da 0x37c49680a10cb9 0x3143b085fb0346 0x166c40880ad0186))))))) (q (q (q (q (q (q (w 0xe8c56b8aa88143 0x23c41688657074e 0x39c2ab87450142 0x6c0ed82ef01b2) (w 0xb8406e88111066 0x7ec001883b0b36 0xac405482030f7e 0x44415845f0faa)) (q (w 0x3ac0d4400381c2 0x44415845f0006 0x1f5415880a90f7e 0x1e00387be8007) (w 0x6e05680cf0c01 0x264405989bb0379 0x224441f81d31076 0x44415845f06ea))) (q (q (w 0x1b8c05f40a1875e 0x6b40948053079e 0x6c05087fb0167 0x1abc36985110afa) (w 0x2aa442086850d3e 0x1e9406c8557075e 0x374008882b08be 0x1d143df81fb05c2)) (q (w 0x2ca050c003000e 0x70c09440b38f4a 0x25cc16680530e46 0xd2c41f81d31076) (w 0xe32059c0b30ef2 0x1fec41f890b0242 0x15dc0f882188187 0x20ec3bc85210c8a)))) (q (q (q (w 0x2cc061817113b6 0xebc03f833505c6 0x1efc0fd80dd0c0a 0x1a2c00180070e8a) (w 0x117c05084570d5e 0x1fe3fd80111056 0x1fc1d780b10035 0x1d143df81fb01ba)) (q (w 0x1aac44f8003000e 0x28422b86af0da6 0x1fe008882b08be 0x28403f83090c09) (w 0x1efc008882b08be 0x1a04360800a80ff 0x6c3b086a7113e 0x2e4088833019e))) (q (q (w 0x15dc0d482af1459 0x137200dc0d9023e 0x122c0cb851101e6 0x33c00587610afa) (w 0x1c8c0d5801b0252 0x17b44ad805300c6 0x128c25480dd085a 0x1de418483af0d32)) (q (w 0x1d1403f84ab095a 0x1efc00181fb000e 0xe008882b08be 0x20fc00181d31075) (w 0x44415807f0956 0xc33687fa8007 0x12b42558779107e 0x20ac003874500fe))))) (q (q (q (q (w 0x48402f40038022 0x167c46d82b9148a 0x122c01b8948800f 0x70c3b087790e46) (w 0x117c0bc81b9035a 0x1f5454f80111056 0xc3f4883b000e 0x1e3fd80111546)) (q (w 0x20fc00881711055 0x167c32280071076 0x1fa2003c0030fd2 0x1de2005c0030d1a) (w 0x20ac25084ad0466 0x6e00187e90022 0x110c2a581390649 0x26040ac81f5144e))) (q (q (w 0x121424486090d16 0x21040de86b30d5e 0x10b402887450036 0x1efc22f8811075e) (w 0x2c4c8883b01ba 0x44415800706ea 0x245c05d87448037 0x1abc427868b0d7e)) (q (w 0x20ec00187e90f7e 0x1c1ba800b1322 0x1e1d780111056 0x210406c84ad018d) (w 0x20ac22f80070e22 0x20fc00187e90022 0x1fa400d814d0572 0x5c441d40038006)))) (q (q (q (w 0x4400580031056 0xc0b889348007 0xd52003c0111056 0x2e255845f085e) (w 0x1fea00dc2390005 0x20cc01080379186 0x44415800308be 0x21341df84d480a3)) (q (w 0x1a7c44f884f0d82 0x213202fc4ab08be 0x11141dd83c1114e 0x17e255845f00be) (w 0x1afc26d85eb006d 0x3c40224037909e 0x304041847d03e6 0x2fc4e083d30896))) (q (q (w 0x107420f83c70782 0x117c4088833006e 0x14402f8489090a 0xc255801b0fd2) (w 0x166c3a280071076 0x227c35780111056 0xeec0a240378d56 0x227c01b83b1075a)) (q (w 0x117c40888330d56 0x14402f8489090a 0x20ac2cd80071076 0x20ac25588410022) (w 0x74c41f40378022 0x1c41d8037008b 0x20ec56a8002806f 0x155c55f4051800e)))))) (q (q (q (q (q (w 0x6c0dc81ad0ec2 0x117c41980210ff6 0x1c00187450b36 0x14441f84ab006e) (w 0x2a00dc0111056 0x6dc3fd87230bd6 0x17c24587610372 0x6c2cd80111056)) (q (w 0x1d1401b8051107e 0x6e29280028017 0xa9400d82310469 0x1fec3bc872300e2) (w 0x2c0cb817f032a 0x4441580030e8a 0xc1528918806f 0xc3d2863080a3))) (q (q (w 0x624028872280bf 0x44415805f0ef2 0x1fec28c802080a3 0x117c419883b00a2) (w 0x4441580030e8a 0x14dc4a287e88043 0x7b40f3866b0aee 0x1e9425588410d66)) (q (w 0x62c3bc80030e8a 0x7cc008882b0016 0x3041548235008a 0x1d140cf872300e2) (w 0x84008882b0006 0x11600580370ec2 0x840228ac90ff5 0x1d8400580030e8a)))) (q (q (q (w 0x1c41d400b806e 0x1e001800b0a4e 0x6c08580110825 0x2b6c0a64007800e) (w 0xe00180070017 0x2082003c9150299 0x7dc28740118006 0x1e54371401b8a9a)) (q (w 0x24ec2bd8a3a8043 0x208c309881f0bce 0x2b41c989fb0556 0x122c3ca81c3066a) (w 0x2064010877102fe 0x206423580cf0eb2 0x8454c80108043 0x211a008c1c3071a))) (q (q (w 0x1dc2010c11701f6 0xde19a83610276 0x11624884971039 0x146266810b1545) (w 0x9a2001c0010005 0x9842aa81ff030e 0x25ec2e1405f8692 0x1fe2b386e90d8e)) (q (w 0x1efa041c0010eb1 0x2062050c7b50002 0x29a058c73b0296 0x7a448940438086) (w 0xbaa053c0710252 0x10e15882ed0086 0xb2059c2d90299 0x54c51c40bb8612))))) (q (q (q (q (w 0x3060738a8c817f 0x7424980190025 0xc3401640138932 0x128419a85508033) (w 0xb641c84d6803b 0xc6c2e1847b017d 0xcb40df40c38b6e 0x125424e80be818b)) (q (w 0x1c2c33580a2818f 0xee0fd803a81bb 0x37e0d280ff06cd 0xac045801302c1) (w 0x4e03b81a5006a 0x106a015c0dd1491 0x33c0a64077898e 0x3764c3814c819f))) (q (q (w 0x532070ca1d0299 0x211c0a640e585b6 0x3ae424814c81cf 0x532068c0d10299) (w 0xaec0a640ef8572 0x3ce0f5814c81e3 0x53207ec1ef0299 0x27d40a6410192d6)) (q (w 0x45e4db814c822b 0x53206bc2c501ad 0x19540a64119936a 0x486111814c823f) (w 0x532095ca990299 0x180c0a6413b93e2 0x496092814c8287 0x5320a2c14f0299)))) (q (q (q (w 0x840a64147836a 0x32e065814c8043 0x4a2008c0110299 0x35c55d414b81f6) (w 0x414081869681af 0x18603080b48207 0x38a05ac9710f91 0xc615882ef0062)) (q (w 0xf415380c30bbd 0x1e5441182d50b6e 0x259435689e081c7 0xcd40ed81058cce) (w 0x5360fd8307071a 0x206414681c90e39 0x2594363846d13c2 0x170c33386690906))) (q (q (w 0x7ec183833503b6 0xd14018414f82f2 0x7840ef8307126e 0xe2c13d89e08063) (w 0x199c4b2814d029e 0x162416a88210062 0x7ec18387ff1036 0x3044ae821a829b)) (q (w 0x278408d811d04f6 0x199c33489650c46 0x46e03283070216 0x6c410d81510e39) (w 0x46c5338771034e 0xac408585a908ba 0x46e0bc81fb060e 0x1ffc40d81050061))))))))) (q (q (q (q (q (q (q (q (w 0x53408d81fb060e 0x208c4fc8820820b 0x1e540a6811b020a 0x53654b8820820b) (w 0x4140a7c81f0c8a 0x10943b841058e1a 0x2b8423a8151810e 0xb54085879508de)) (q (w 0x259401881b282a7 0x41432b865d10aa 0xc1c3ff881b03f6 0x1e54043865a82b3) (w 0xb540ac87b50216 0x195c42a80a30ee2 0x53440f408785aa 0x5363ca809c8147))) (q (q (w 0x2140a9c1530eb1 0x21c082415f8f2a 0x21e410815f0f6a 0x36c14280590f21) (w 0xbbc0c08221044a 0x21bc4b2805f0062 0x195c32e88551202 0x206c0fd81050a36)) (q (w 0x152418382b10ffe 0x54a018c2d50146 0x1dc401887b5029a 0x28c2a485e70056) (w 0x21c40c403185aa 0x5443da40318062 0x1e54042875902b2 0x221c153804480b3)))) (q (q (q (w 0x117402c8823007a 0x28d201ec7950b52 0x259401b89e10236 0x195c32e882310aa) (w 0xc1c0fd810502b2 0xde0188645103e 0x1660ff828111a5 0x227c4eb80250895)) (q (w 0x7ec100866b0c12 0x21740fe870b0e06 0x3143ac849b1016 0xac42cd80bd08de) (w 0xcfc18385490a32 0x9640c87f11042 0x2e402d83a50169 0x275c0c087910f12))) (q (q (w 0xac428c885510de 0x10b40b484a5095e 0xb7202dc54908e2 0x1e3c2b0805f904e) (w 0x19dc35f86df0706 0x5a414384af00b6 0x674238805901ea 0x10b419f85490a32)) (q (w 0x137202cc3030562 0x16e0b4838300be 0x17e056859b059d 0x31c489808b0125) (w 0x1dc402f80a7005e 0x65c0c5837d0eb2 0xbe038827b02f2 0xbc0b484af00b5))))) (q (q (q (q (w 0x158438e82810f6a 0x1b7c0a4825f026a 0x206c33b86570d7e 0x2082017c42d0ffe) (w 0x1dc202dc8190082 0x1e5c177405f8002 0xcb419a80e68117 0x24e1458903070e)) (q (w 0x19a051c58f01c9 0x29e09681310192 0x208a051c0a30b51 0x5544a28759159e) (w 0x18fc47188550146 0x1f7c0fd82270c82 0xa244108473140a 0x2d602787b500a6))) (q (q (w 0x207c158828d0115 0xc8c05180d903f6 0x1fc402d81410fbe 0x13c38e851d016a) (w 0xa403780670f6a 0x20642398053004e 0x2b9c410400f801e 0x11cc3ca85a90b12)) (q (w 0x23d402d821d0212 0x9e23984cd0fe2 0x16aa014ca050fbd 0xcc01a8525156e) (w 0x2814084403388e6 0xd6099812f035e 0xd2019c4730066 0x2534410403588e6)))) (q (q (q (w 0xa2037c32d0eb2 0x208c14585e90096 0x11cc1918aa1103e 0x1d64056859b065a) (w 0x1ed401a80cd0196 0x3c00680270066 0x85c0ed400d899a 0x1cc37187710696)) (q (w 0x35c34b879300a6 0x7ec410812b010a 0x242c3ef85171046 0x1e5402d81c70162) (w 0x3423984cd0216 0x253a006c04f0f6a 0xcfc0fe8583072a 0x147441185490bd2))) (q (q (w 0x11cc1918aa1103e 0x3e50287df03f6 0x199c0fe86d3129d 0x25142a485e9004f) (w 0x3c3da4029867e 0x7f2007c7f1009e 0x3a019c1fb067e 0x362398ae1001a)) (q (w 0x208a007c33f03c5 0x65c0078035950a 0x482025c7ff1036 0x12c029c75901e6) (w 0x20644f6881f08ba 0x244c096405b801a 0x5e40c580cf01d6 0x11ac025800f0eb2)))))) (q (q (q (q (q (w 0x3440c87ff1036 0x242c41189ed103e 0x122c029405b80b6 0x14e006881900b6) (w 0x1fdc02180230f11 0x215443782f302ae 0x1524014802f03fe 0x42c3ff881b067e)) (q (w 0x166c15883030bda 0x206423584850912 0x208a011c519001a 0x207c0118043910e) (w 0x8e241805313da 0x36400b88010d2d 0x1dc442b81930756 0x7cc38e8855041a))) (q (q (w 0xa404d802f0316 0x206c19f8549001e 0xac418185ed0ffe 0x11ac02587590a32) (w 0x27b440f802300a6 0x1fc401a800d1032 0x67c07a40179042 0x14543ef4023851e)) (q (w 0x10b4476402f802e 0x12e0cb848b0bda 0x12e025844d103d 0x14e00b869b0fbd) (w 0x82417e803f045d 0x3ec0a580c90d2e 0xfe0db80710f2a 0xe843b8818b089d)))) (q (q (q (w 0xfc0668a4b01be 0x14942af403f80e2 0x82417e82bf0526 0x3ec0a580c90d2e) (w 0x166c3ca803f03da 0x1c40258759036e 0x1f7c2cf802f08ba 0x10b43f885ed002e)) (q (w 0x14c40f800d1032 0x21bc1798034807f 0x1dc40c584dd0d7e 0xfc056814b01be) (w 0x1c40258759036e 0x1f7c2cf802f08ba 0x10b43f885ed002e 0x14c40f800d1032))) (q (q (w 0x6dc06686b4806b 0x82452e82fc807f 0x16e064869700a7 0x120c01f80fb0296) (w 0x1d640db8821006a 0x3440c80710096 0x5c3ef859f0fe2 0x16a01ac02f08ba)) (q (w 0x14a01fc0fb0b3e 0x15240b440538b3e 0xcd444388230c26 0x14c34b82c105f6) (w 0x11742cf814b0346 0x3ec38e842f033e 0x1fc434d881f0bda 0x3440c8821007e))))) (q (q (q (q (w 0x1f7c01780350906 0xdc40ae4053802e 0xbec102822d1182 0x1ac09382c105fa) (w 0x120c410803f00a6 0x1f7c07d802f0b3e 0x22cc411403f802e 0x5bc55985390a92)) (q (w 0x17b428c828f00a7 0xbc22e869b103e 0x1c7421787f1033e 0x1f7c0068819006a) (w 0xfe410803f002e 0xa3c2f6819f00a5 0x184c07f880080a7 0x221c41185490382))) (q (q (w 0x207c28c80530906 0x1f7c01f88210d36 0x1fc4017845d002e 0x206401a871d085e) (w 0x12c3ac4035801a 0x2064017845d006a 0x1f7c2cf87f1001a 0x3ec46c402f802e)) (q (w 0x1c07780d10196 0x5c3ef859f005e 0x5fc38085be800f 0x24642b087590a72) (w 0x1c2413d89810d8e 0x10b455787390e0e 0x162428c85490bce 0x3440c859d0c26)))) (q (q (q (w 0x1c31887710696 0xb542cf87df0f2a 0x27b440f4007839e 0x1e4108007002f) (w 0x179c219828d0e71 0x206400b851b0a92 0xbe00387b5001a 0x70c3f881d7002d)) (q (w 0x1ed41a5802f0e3a 0x3440c84b1000e 0xbc34687de805f 0xd0c145819a806b) (w 0x1ed428d84b10fe2 0x3440c8549000e 0x10bc1468004807f 0x70c46d871d08ba))) (q (q (w 0x146c2a485e7007e 0xbc3ef8035103e 0x1ed400688190962 0x289a002c179000e) (w 0x18ec0ed803b03ca 0x17ec42a86431302 0x3a433b867b0cfa 0x27541c3805d00ae)) (q (w 0x7ec19e80bb123a 0x10b414585ed0a36 0xd65668480805f 0x151c55980d300fd) (w 0x1f7c46d845d006a 0x1ffc3ca842d005e 0x17b428d88230b6e 0x1fc4145800d1032))))))) (q (q (q (q (q (q (w 0xbe40f80070f6a 0x2084002817901c6 0x1912002c82113da 0x17b42f5881f05aa) (w 0x1fc400688190097 0x14e0028771035a 0x15243ef80551045 0x87c09a81f303f6)) (q (w 0x19ec33e86431302 0x1fc41dc832d00da 0x14c0d18759035a 0x1c3da80630a3a) (w 0x1dc40d5871d085e 0x207c0068819000a 0x208a02ac82113da 0x7ec2a487df024a))) (q (q (w 0x190c4c0821f026a 0x207c3da867b0cfa 0x7ec08087de80af 0x1ed4114821f03ba) (w 0xfbc132816680b7 0x1bac048808f0ad6 0x16c32386490c1e 0x2941c480f90632)) (q (w 0x20843da828900ae 0x11ac0f14057903e 0x208c02dc3350916 0x1f7c2cf81250042) (w 0x207c02a80570176 0x1474031842f13da 0x3440c87ff1036 0x1fc40bc80070f6a)))) (q (q (q (w 0x1c740d18759035a 0x208400287710356 0x2417b400580a6 0x3fc37583350c92) (w 0x15243b881350046 0x1ed40318375007e 0x3440c842f000e 0x86322881e8013)) (q (w 0x167c00383b90012 0x2bc02686968013 0x1d642508129019a 0x24c43882bf00ce) (w 0x21bc17d80ab05ee 0x1b7c19a86811202 0x4d407a80ff0dd6 0xfc21685490ee2))) (q (q (w 0x2438e868d103e 0x143da800d1032 0x167c00383b906ea 0x2414580208013) (w 0x262cf80070f6a 0x3dc2cb895f0d2d 0x3fc00280070f2a 0x26f4438402181be)) (q (w 0x1b7c44f890110de 0x10b42a481350dc2 0x8405689ed103e 0x3fc053845d0b36) (w 0x62c3ac871d0ee2 0x20640048197033e 0x1c00287b5001a 0x23043ca80ec8013))))) (q (q (q (q (w 0x8e3ca80348043 0xdb444d827502f9 0x62c017404d81fe 0x84011804d0ee2) (w 0x3440c80091046 0x1dc061400986ea 0xcd43b880d902ea 0x19ac49c89c505de)) (q (w 0x3440c81370dd6 0xac40fd83b9000a 0x16dc16a80090fbe 0x1ed440f828b1046) (w 0x282c2b54021800e 0x76c3338981085a 0x842a389af066a 0x3440c881f0516))) (q (q (w 0x243ef80070f6a 0x208c103882305aa 0x8401480168043 0x1ed400487df03f6) (w 0x206402580070772 0x1ed428e8821001a 0x16c44a4009800e 0x1d640cb803f0ee2)) (q (w 0x49408f80ef1046 0x3440c87ff1036 0x20840a7800906ea 0x865058822802f) (w 0x1ffc40d800f130a 0x1ed414585ed0a36 0x20840a7842d000e 0x206423580170fbe)))) (q (q (q (w 0x20640cb848b001a 0x84513400f801a 0x192442a86eb1236 0x774157803b0c7e) (w 0x146c004812101c2 0x20640a7842d0bda 0x1ed40fd8821001a 0x1c00b87df0176)) (q (w 0x2400787588013 0x9b40ad88348013 0x27b40088393022a 0x1c3ca8117071a) (w 0x208400487f1000a 0x7ec01381da801f 0x1fc4002838c8023 0x179c40940178012))) (q (q (w 0xe4c410827b01c6 0xcd40ed86671302 0x140068819002e 0x146c00780090fe2) (w 0xb2010c0070f6a 0x5fc2f3854909ca 0xd6c3b886131046 0x1f7c00b833506b2)) (q (w 0x243f8848b0042 0x5e0a7800d1032 0x38407882990725 0x18c09e838c8043) (w 0x147413d82ab0e3a 0x84054891903f6 0x1e5440f894b0fbe 0x1fc400280070f6a)))))) (q (q (q (q (q (w 0x8600b87590012 0x1d6400489190fe1 0x18c4b64023802e 0x1b8c12f871d0dd6) (w 0x1524008834b0ee2 0x3440c87950bce 0x8428d80090fe2 0x1c05487b503f6)) (q (w 0x2082008c02304f6 0x1e5400888230072 0x5c3ac80090fe2 0x184c19a819a8023) (w 0x246400f838d04f6 0x206454f88230a92 0x243f88005001a 0x8428d80170eb2))) (q (q (w 0x3a002c0070f6a 0x1600287df0022 0x7842c2801b09d1 0x1e16582cf03be) (w 0x2603d80c10fbd 0x32007c0490601 0x46115800d8002 0x4400080870079)) (q (w 0x5e260810c8023 0x3540ec81d501c9 0x1943d1401b87b6 0x38c050804f0696) (w 0xb84004846f0016 0x8ac042808302f6 0x440a3805f001a 0x202000c0010f2a)))) (q (q (q (w 0x12042d088ef0ab2 0x21bc4a7885c801b 0x58a008c5491202 0xad40f080070cc2) (w 0xb3c16585850566 0x51408340078a3a 0x6a00fc0ef0b3e 0x126c022809f156a)) (q (w 0x11d42e085c70232 0x1e5422088db09f2 0x3f407780b301ba 0x444089401b8202) (w 0x18fc4a78215043e 0x17a400880330cee 0x207c28d828b0a92 0xcfc002873b0616))) (q (q (w 0xdc3ef40118426 0x1cec23a88db0276 0x1e5404280a1000a 0x10cc2458ab28043) (w 0x15240c8851b051a 0x223a011c45d0bce 0x1c7437186130916 0x179c2d4845d0046)) (q (w 0x208c2c485af0a92 0x207c3ca88870b86 0x1439d819113da 0x843ac80a11032) (w 0x402087de8047 0x197c22e81ba8003 0x86c01881050b52 0xb2013c0050e76))))) (q (q (q (q (w 0x17243b886130696 0x1c741468a908053 0x15242f380290dc6 0x9c09d845d01c6) (w 0x28428d87950032 0x20640c889ed103e 0x1439d80210eb2 0x6600080230906)) (q (w 0x208c31286cb08d9 0xe3c0328051023a 0x207c3ca801f0436 0x20640c880a113da) (w 0x1439d80210eb2 0x117400080230906 0x6600c87df11b6 0x10b42a381231565))) (q (q (w 0x1e54485845d006a 0x17b4050828b0a36 0x1cec0ce89ed103e 0x7e00c87f1000a) (w 0x240c08e80690285 0xfec34086250c92 0x11c42168065031a 0x6742f683150516)) (q (w 0x146c00f88230a92 0x1cec4f6881f0142 0x7e00c87f1000a 0x22cc02285450019) (w 0x20644f68795110e 0x18944d9400d803e 0x1439d80470dd6 0x238c09c80068043)))) (q (q (q (w 0x240c33b86791202 0x166c18a87ff1036 0x1e002873b017a 0x1bc29c846f0041) (w 0x2f40068823000e 0xc544f6881f0516 0x1439d80190fe2 0x1e00f88190142)) (q (w 0x1f2006c0050035 0x11bc19680b7066a 0x126c0228759054e 0x1c2f48823110e) (w 0xc544f6881f0516 0x1439d80190fe2 0x7c40c859f0142 0x1d940814007801a))) (q (q (w 0x1e542768015027e 0x361b480890476 0x4c087800f00e9 0x5ac2008095012e) (w 0x2fc2a180790876 0x2241b4800d097e 0x5c2cf8795011a 0x1dc40c787590936)) (q (w 0x1cec0cc871d0306 0x5e400c87f1000a 0x1e00f8819000e 0x27b40fd80110085) (w 0x1f7c00c87f10142 0x2404c400d800e 0xa9c19a881f0516 0x7ec008882305aa)))))))) (q (q (q (q (w 0x1f7c006804513da 0x643f88315000e 0x90c05080050e76 0x4441182d50f2a) (w 0x1fc405089ed03f6 0x2600387df0032 0x1940e5801d0829 0x1439d846b085a)) (q (w 0x44411828b0a36 0x1c3ef80a103f6 0x207c00488190bda 0x1e00c87f113da) (w 0x1a004c0051515 0x2c003400d950a 0x1fc400088188017 0x27b440f85e90bce))) (q (q (w 0x11b2007c00d1046 0x2604365856111f6 0x4621686210c4a 0x182004c0010011) (w 0x1d6438e81910022 0xac3b8809d0dc6 0x11c400487df060e 0x1439d87950a32)) (q (w 0x344118549000e 0x3c00589ed103e 0x1452000c0011032 0x1643ef84cd08ea) (w 0x206c3ff80050e76 0x207c0068823000e 0x43f8800f13da 0x7443ef40098016)))) (q (w 0x3c0008009004a 0x1c00688230016 0x1439d89ed103e 0x31042) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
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
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h41 h42 h51 h59 h62 h92 h94 h100 h107 h114 h122 h124 h128
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u106 := (R u42 Z2117 42)
  have u50 := (R u114 Z2541 114)
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2566788 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4084 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u51 Z956 51),Z1957,Z3331⟩,⟨(R Z298 u69 69),Z1191,Z2325,Z3619⟩,⟨Z546,Z1393,(R (R u114 Z2592 114) u122 122),Z3881⟩,⟨Z782,Z1628,(R u57 Z2923 57),Z3983⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4131 u62 62) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1011,(R u36 Z2017 36),Z3436⟩,⟨(R u65 Z437 65),Z1222,Z2382,Z3708⟩,⟨Z598,(R u85 Z1490 85),(R u124 (R u114 Z2684 114) 124),Z3914⟩,⟨Z801,Z1712,(R u121 Z3038 121),Z4010⟩⟩,⟨⟨(R u1 Z99 1),(R u85 (R Z1075 u69 69) 85),(R (R Z2112 u106 106) u107 107),Z3509⟩,⟨(R u42 Z477 42),(R u121 Z1277 121),Z2417,Z3759⟩,⟨Z650,Z1562,Z2794,Z3935⟩,⟨Z819,(R u36 Z1830 36),(R (R (R Z3206 u94 94) u122 122) u128 128),Z4033⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1141 21),(R u42 (R u36 Z2225 36) 42),Z3570⟩,⟨Z519,Z1341,Z2466,Z3827⟩,⟨(R Z723 u94 94),Z1589,Z2880,(R Z3959 u62 62)⟩,⟨Z897,(R u101 Z1901 101),(R Z3261 u128 128),Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4092,(R u1 Z16 1),(R u1 Z16 1)⟩,Z970,(R u37 Z1961 37),Z3339⟩,⟨Z334,Z1199,(R u42 Z2340 42),Z3654⟩,⟨(R Z564 u107 107),Z1399,(R u51 Z2604 51),Z3885⟩,⟨Z786,Z1632,(R u121 Z2935 121),Z3987⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4137,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1015,(R u36 Z2024 36),Z3446⟩,⟨(R u65 Z450 65),Z1227,Z2387,Z3716⟩,⟨(R Z612 u92 92),Z1503,(R u37 (R u21 Z2710 21) 37),Z3919⟩,⟨Z807,(R (R Z1760 u100 100) u106 106),(R (R u124 (R (R Z3101 u92 92) u122 122) 124) u128 128),Z4016⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1079 21),(R u42 (R Z2140 u41 41) 42),Z3515⟩,⟨Z486,Z1305,(R Z2430 u107 107),Z3763⟩,⟨(R Z669 u69 69),Z1571,(R u51 Z2811 51),Z3940⟩,⟨Z823,(R u36 Z1839 36),Z3211,Z4037⟩⟩,⟨⟨Z173,Z1154,(R u36 Z2232 36),Z3578⟩,⟨Z524,Z1358,(R Z2482 u128 128),Z3831⟩,⟨Z751,Z1596,Z2884,Z3964⟩,⟨Z923,(R u37 Z1908 37),Z3273,(R Z4063 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4099 u62 62),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z985 u115 115),(R u37 Z1972 37),Z3410⟩,⟨Z379,Z1213,Z2358,Z3661⟩,⟨Z570,Z1406,(R (R u51 Z2618 51) u59 59),Z3898⟩,⟨Z790,(R (R Z1657 u92 92) u128 128),(R u121 Z2939 121),Z3991⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4155,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1039 u92 92),(R u36 Z2030 36),Z3460⟩,⟨Z465,(R u57 Z1239 57),Z2392,Z3722⟩,⟨(R Z616 u92 92),Z1517,(R u101 (R u85 Z2736 85) 101),Z3923⟩,⟨Z811,(R u36 Z1774 36),(R u57 Z3117 57),Z4020⟩⟩,⟨⟨Z139,(R u85 Z1103 85),Z2188,Z3524⟩,⟨Z499,Z1312,Z2451,Z3787⟩,⟨Z683,Z1580,Z2815,Z3944⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1844 36),(R Z3232 u59 59),Z4045⟩⟩,⟨⟨Z184,(R u85 Z1166 85),(R u36 Z2241 36),Z3610⟩,⟨Z532,(R Z1366 u59 59),(R Z2487 u128 128),Z3841⟩,⟨Z773,Z1603,Z2898,(R Z3971 u107 107)⟩,⟨(R u114 Z929 114),Z1931,Z3318,(R Z4069 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4124 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,Z994,(R u101 Z1998 101),Z3430⟩,⟨Z404,Z1217,Z2370,Z3670⟩,⟨Z589,(R u21 Z1449 21),(R u51 (R u36 Z2653 36) 51),Z3903⟩,⟨Z794,(R u37 (R u1 Z1672 1) 37),(R (R u121 Z2945 121) u122 122),Z4000⟩⟩,⟨⟨⟨Z87,Z4161,Z87,Z87⟩,(R u21 (R Z1059 u5 5) 21),Z2051,Z3491⟩,⟨Z473,(R u121 Z1265 121),Z2400,Z3746⟩,⟨(R Z643 u5 5),Z1557,Z2753,Z3927⟩,⟨Z815,(R u36 Z1819 36),(R u121 Z3137 121),Z4028⟩⟩,⟨⟨Z155,Z1129,(R (R Z2194 u41 41) u59 59),Z3564⟩,⟨Z512,(R (R (R Z1337 u92 92) u94 94) u122 122),Z2459,Z3816⟩,⟨Z704,Z1585,Z2852,(R Z3951 u107 107)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1891 101),(R Z3237 u59 59),Z4050⟩⟩,⟨⟨Z288,(R u85 Z1171 85),(R u37 Z2278 37),Z3615⟩,⟨Z539,(R Z1389 u92 92),(R u114 Z2580 114),Z3868⟩,⟨Z777,Z1609,(R Z2911 u128 128),(R Z3979 u62 62)⟩,⟨Z944,(R u101 Z1936 101),Z3323,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4085,(R u1 Z10 1),(R u1 Z10 1)⟩,Z957,Z1958,Z3333⟩,⟨Z300,Z1193,Z2329,Z3620⟩,⟨Z550,Z1395,(R (R u114 Z2593 114) u122 122),Z3882⟩,⟨Z783,Z1629,(R u57 Z2925 57),Z3984⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4132 u107 107),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1012,Z2019,Z3437⟩,⟨(R u65 Z443 65),Z1223,Z2383,Z3712⟩,⟨Z600,(R u85 Z1493 85),(R u114 Z2686 114),(R Z3916 u62 62)⟩,⟨Z804,(R u42 (R u36 Z1723 36) 42),(R u124 Z3086 124),(R Z4013 u62 62)⟩⟩,⟨⟨(R u1 Z102 1),Z1076,(R u42 Z2135 42),Z3510⟩,⟨(R u42 Z478 42),Z1282,Z2418,Z3760⟩,⟨Z656,Z1563,(R u114 Z2796 114),Z3936⟩,⟨Z820,(R u36 Z1831 36),(R (R (R Z3207 u94 94) u122 122) u128 128),Z4034⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1142 21),(R u42 Z2227 42),Z3572⟩,⟨Z520,Z1342,Z2468,Z3828⟩,⟨Z747,Z1591,Z2881,Z3960⟩,⟨(R Z906 u50 50),(R u101 (R Z1904 u69 69) 101),(R Z3262 u128 128),Z4059⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4094,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z979,(R u37 Z1962 37),Z3341⟩,⟨Z335,Z1200,(R u42 Z2342 42),Z3656⟩,⟨Z565,Z1400,(R u51 Z2607 51),Z3886⟩,⟨Z787,(R (R (R Z1654 u92 92) u94 94) u128 128),(R u121 Z2936 121),Z3988⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4139 u62 62),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1021,Z2025,Z3447⟩,⟨Z455,Z1228,Z2388,Z3718⟩,⟨Z613,Z1511,(R u37 (R u21 Z2716 21) 37),Z3920⟩,⟨Z808,Z1765,(R u124 (R (R Z3102 u92 92) u122 122) 124),Z4017⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1080 21),(R u42 (R Z2141 u41 41) 42),Z3519⟩,⟨Z488,Z1309,(R Z2434 u107 107),Z3764⟩,⟨(R Z670 u69 69),Z1572,(R u51 Z2812 51),Z3941⟩,⟨Z830,(R u36 Z1840 36),Z3220,(R Z4040 u107 107)⟩⟩,⟨⟨Z175,(R u85 Z1156 85),(R u42 (R u36 Z2234 36) 42),Z3579⟩,⟨Z528,(R Z1363 u59 59),(R Z2484 u128 128),Z3832⟩,⟨Z754,Z1597,Z2885,Z3965⟩,⟨(R u114 Z924 114),(R u37 Z1910 37),Z3274,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4100 u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,Z989,Z1983,Z3412⟩,⟨Z400,Z1214,Z2359,Z3665⟩,⟨Z579,Z1408,(R (R u51 Z2619 51) u59 59),Z3900⟩,⟨Z791,(R (R (R Z1658 u92 92) u94 94) u128 128),(R u121 Z2941 121),(R Z3997 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4158 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1040 u92 92),Z2031,Z3467⟩,⟨(R u42 Z469 42),(R u57 Z1242 57),Z2394,Z3724⟩,⟨(R Z617 u92 92),(R Z1524 u62 62),(R u101 (R u85 Z2742 85) 101),Z3924⟩,⟨Z812,(R u51 (R u36 Z1775 36) 51),(R u57 Z3118 57),Z4021⟩⟩,⟨⟨Z141,(R u85 Z1105 85),(R (R Z2191 u41 41) u59 59),Z3525⟩,⟨Z502,Z1313,Z2456,Z3789⟩,⟨Z687,Z1582,(R u51 Z2823 51),Z3945⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R Z1888 u5 5) 37),(R Z3233 u59 59),Z4046⟩⟩,⟨⟨(R Z190 u100 100),(R u85 Z1167 85),(R u124 Z2268 124),Z3612⟩,⟨Z533,(R Z1367 u59 59),Z2488,Z3854⟩,⟨Z774,Z1605,(R Z2906 u128 128),Z3972⟩,⟨Z936,(R u101 Z1932 101),Z3319,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4127 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,Z997,(R u101 Z2000 101),Z3432⟩,⟨(R u1 Z408 1),Z1219,Z2371,Z3672⟩,⟨Z590,(R u85 Z1484 85),(R u51 Z2654 51),Z3904⟩,⟨Z795,(R u37 (R u1 Z1678 1) 37),(R u57 (R u42 Z2956 42) 57),Z4006⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4163 u62 62),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1060 85),Z2052,Z3495⟩,⟨(R u42 Z474 42),(R u121 Z1268 121),Z2401,Z3749⟩,⟨Z645,Z1558,Z2769,(R Z3930 u107 107)⟩,⟨Z816,(R u36 Z1821 36),(R u121 Z3138 121),Z4029⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1130 21),(R (R Z2196 u41 41) u59 59),Z3566⟩,⟨Z515,(R (R Z1338 u92 92) u122 122),Z2460,Z3817⟩,⟨Z715,Z1586,(R Z2855 u115 115),Z3952⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1894 101),(R Z3258 u128 128),Z4051⟩⟩,⟨⟨Z290,Z1182,(R u101 Z2304 101),Z3616⟩,⟨Z541,(R Z1390 u92 92),(R (R u114 Z2588 114) u122 122),Z3872⟩,⟨Z778,Z1613,(R u57 Z2915 57),Z3980⟩,⟨(R u51 Z945 51),(R u101 Z1937 101),Z3325,(R Z4077 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4086,(R u1 Z11 1),(R u1 Z11 1)⟩,Z967,(R u37 Z1959 37),Z3335⟩,⟨Z331,Z1195,(R u42 Z2330 42),Z3652⟩,⟨Z555,Z1396,(R u51 Z2598 51),Z3883⟩,⟨Z784,Z1630,(R u57 Z2927 57),Z3985⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4135,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1013,(R u36 Z2022 36),Z3439⟩,⟨(R u65 Z447 65),Z1225,Z2385,Z3713⟩,⟨Z604,(R Z1496 u94 94),(R u124 (R u114 Z2688 114) 124),Z3917⟩,⟨Z805,(R u36 Z1725 36),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R Z4014 u62 62)⟩⟩,⟨⟨Z113,(R u21 Z1077 21),(R u42 (R Z2138 u41 41) 42),Z3512⟩,⟨(R u42 Z479 42),Z1288,Z2424,Z3761⟩,⟨(R Z666 u69 69),Z1566,(R u114 Z2797 114),(R Z3938 u62 62)⟩,⟨Z821,(R u36 Z1834 36),(R (R Z3209 u94 94) u122 122),Z4035⟩⟩,⟨⟨(R u36 Z161 36),(R u21 Z1143 21),(R u36 Z2228 36),Z3574⟩,⟨Z521,Z1346,Z2472,Z3829⟩,⟨Z748,Z1592,Z2882,Z3961⟩,⟨(R Z908 u50 50),Z1905,Z3263,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4095,(R u65 Z19 65),(R u65 Z19 65)⟩,Z983,(R u37 Z1969 37),Z3345⟩,⟨Z344,Z1201,Z2344,Z3658⟩,⟨Z566,Z1402,(R (R u51 Z2615 51) u59 59),Z3895⟩,⟨Z788,(R (R (R Z1655 u92 92) u94 94) u128 128),(R u121 Z2937 121),Z3989⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1025,(R u36 Z2028 36),Z3449⟩,⟨Z459,Z1231,Z2389,Z3719⟩,⟨(R Z614 u92 92),Z1512,(R u37 (R u21 Z2719 21) 37),Z3921⟩,⟨Z809,(R u36 Z1770 36),(R (R u124 (R (R Z3104 u92 92) u122 122) 124) u128 128),Z4018⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1081 21),(R u42 (R Z2142 u41 41) 42),Z3521⟩,⟨Z496,Z1310,Z2435,Z3784⟩,⟨Z671,Z1574,(R u51 Z2813 51),Z3942⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1842 36),Z3227,Z4041⟩⟩,⟨⟨Z178,(R u85 Z1157 85),(R u42 Z2236 42),Z3582⟩,⟨Z530,(R Z1364 u59 59),(R Z2485 u128 128),Z3833⟩,⟨Z757,Z1598,Z2886,Z3966⟩,⟨(R u114 Z925 114),(R u37 Z1913 37),Z3284,Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4101,(R u65 Z25 65),(R u65 Z25 65)⟩,Z991,(R u101 Z1986 101),Z3424⟩,⟨Z401,Z1215,Z2365,Z3666⟩,⟨Z587,Z1411,(R (R u51 Z2620 51) u59 59),Z3901⟩,⟨Z792,Z1659,(R u121 Z2943 121),(R Z3998 u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4159 u62 62),(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1041 u92 92),Z2045,Z3471⟩,⟨Z471,(R u57 Z1245 57),Z2395,Z3742⟩,⟨Z618,Z1553,(R u101 (R u85 Z2745 85) 101),Z3925⟩,⟨Z813,(R u51 Z1782 51),(R Z3129 u62 62),(R Z4024 u107 107)⟩⟩,⟨⟨Z149,(R u85 Z1106 85),(R Z2192 u41 41),Z3540⟩,⟨(R Z507 u106 106),Z1314,Z2457,Z3791⟩,⟨Z694,Z1583,(R u51 Z2824 51),Z3946⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1889 101),(R Z3234 u59 59),(R Z4048 u62 62)⟩⟩,⟨⟨(R Z191 u100 100),(R u85 Z1168 85),(R (R (R Z2271 u100 100) u106 106) u107 107),Z3613⟩,⟨Z534,Z1384,(R u114 Z2568 114),Z3861⟩,⟨Z775,Z1606,(R Z2907 u128 128),Z3975⟩,⟨Z941,(R u101 Z1933 101),Z3321,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4128 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1003,Z2011,Z3433⟩,⟨(R Z429 u41 41),Z1220,Z2375,Z3680⟩,⟨Z591,(R u85 Z1487 85),(R u51 (R u36 Z2657 36) 51),(R Z3908 u107 107)⟩,⟨Z796,(R u101 (R u65 Z1692 65) 101),(R u124 (R u121 Z3026 121) 124),Z4007⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4164,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1062 85),Z2057,Z3505⟩,⟨(R u42 Z475 42),(R u121 Z1271 121),Z2411,Z3756⟩,⟨Z647,Z1559,(R (R Z2778 u50 50) u62 62),Z3931⟩,⟨Z817,(R u36 Z1822 36),(R u121 Z3144 121),Z4030⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1131 21),Z2223,Z3568⟩,⟨Z516,(R (R Z1339 u94 94) u122 122),Z2461,Z3823⟩,⟨(R Z720 u94 94),Z1587,Z2859,Z3955⟩,⟨Z883,(R u101 Z1895 101),(R Z3259 u128 128),Z4052⟩⟩,⟨⟨(R Z296 u69 69),Z1187,(R u101 Z2311 101),Z3617⟩,⟨Z543,(R Z1391 u92 92),(R (R u114 Z2589 114) u122 122),Z3875⟩,⟨Z780,Z1620,(R u57 Z2916 57),Z3981⟩,⟨(R u51 Z946 51),(R u101 Z1939 101),Z3327,Z4078⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4091,(R u1 Z15 1),(R u1 Z15 1)⟩,Z968,(R u37 Z1960 37),Z3337⟩,⟨Z333,Z1197,(R u42 Z2336 42),Z3653⟩,⟨(R Z560 u107 107),Z1397,(R u51 Z2601 51),Z3884⟩,⟨Z785,Z1631,(R (R u57 (R Z2929 u41 41) 57) u59 59),Z3986⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4136,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1014,(R u36 Z2023 36),Z3445⟩,⟨(R u65 Z449 65),Z1226,Z2386,Z3715⟩,⟨Z609,Z1501,(R u124 Z2691 124),Z3918⟩,⟨Z806,(R u42 (R u36 Z1727 36) 42),(R (R u124 (R (R Z3100 u92 92) u122 122) 124) u128 128),Z4015⟩⟩,⟨⟨(R u65 Z115 65),(R u21 Z1078 21),(R u42 (R Z2139 u41 41) 42),Z3514⟩,⟨Z480,Z1302,Z2428,Z3762⟩,⟨(R Z668 u69 69),Z1569,Z2806,Z3939⟩,⟨Z822,(R u36 Z1837 36),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4036⟩⟩,⟨⟨Z172,(R u21 Z1145 21),Z2230,Z3577⟩,⟨Z522,Z1349,Z2474,Z3830⟩,⟨Z749,Z1595,Z2883,Z3963⟩,⟨(R u114 Z922 114),(R u37 Z1907 37),Z3272,Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4096,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z984 u115 115),(R u37 Z1971 37),Z3397⟩,⟨Z378,Z1202,(R Z2353 u62 62),Z3660⟩,⟨Z567,Z1405,(R (R u51 Z2616 51) u59 59),Z3897⟩,⟨Z789,(R (R Z1656 u94 94) u128 128),(R u121 Z2938 121),Z3990⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4154,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1036 u92 92),(R u36 Z2029 36),Z3454⟩,⟨(R u42 Z463 42),Z1235,Z2390,Z3721⟩,⟨(R Z615 u92 92),Z1514,(R u37 (R u21 Z2720 21) 37),Z3922⟩,⟨Z810,(R u51 (R u36 Z1773 36) 51),Z3105,Z4019⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1083 21),(R u42 Z2143 42),Z3522⟩,⟨Z497,Z1311,Z2439,Z3786⟩,⟨Z678,Z1577,Z2814,Z3943⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1843 36),Z3231,Z4044⟩⟩,⟨⟨Z181,(R u85 Z1159 85),(R u42 (R u36 Z2238 36) 42),Z3598⟩,⟨Z531,(R Z1365 u59 59),(R Z2486 u128 128),Z3835⟩,⟨Z772,Z1599,Z2889,Z3967⟩,⟨(R u114 Z927 114),(R u37 Z1915 37),Z3317,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4102,(R u65 Z26 65),(R u65 Z26 65)⟩,Z992,(R u101 Z1987 101),Z3427⟩,⟨Z403,Z1216,Z2369,Z3668⟩,⟨Z588,(R Z1419 u60 60),Z2647,Z3902⟩,⟨Z793,(R u37 (R u1 Z1666 1) 37),(R u121 Z2944 121),Z3999⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4160,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1053 21),Z2046,Z3488⟩,⟨(R u42 Z472 42),(R u57 Z1251 57),Z2399,Z3745⟩,⟨Z619,Z1554,(R u101 (R u85 Z2746 85) 101),Z3926⟩,⟨Z814,(R u51 Z1785 51),(R u121 Z3132 121),Z4025⟩⟩,⟨⟨(R u36 Z151 36),(R u85 Z1109 85),(R (R Z2193 u41 41) u59 59),Z3563⟩,⟨(R Z510 u106 106),(R (R (R Z1336 u92 92) u94 94) u122 122),Z2458,Z3792⟩,⟨Z701,Z1584,Z2841,Z3947⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1890 101),(R Z3236 u59 59),Z4049⟩⟩,⟨⟨Z284,(R u85 Z1170 85),Z2276,Z3614⟩,⟨Z536,(R Z1388 u92 92),(R u114 Z2571 114),Z3866⟩,⟨Z776,Z1608,(R Z2910 u128 128),Z3977⟩,⟨(R u51 Z943 51),(R u101 Z1934 101),Z3322,Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4129 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1007,(R u36 Z2016 36),Z3434⟩,⟨(R u65 Z434 65),Z1221,(R Z2377 u106 106),Z3707⟩,⟨Z595,(R u85 Z1488 85),(R u36 Z2666 36),Z3909⟩,⟨Z797,(R u101 (R u65 Z1703 65) 101),(R u124 (R u121 Z3029 121) 124),Z4009⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4167 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1066 85),(R Z2060 u100 100),Z3508⟩,⟨Z476,(R u121 Z1274 121),Z2412,Z3758⟩,⟨Z648,Z1560,(R u114 Z2790 114),Z3934⟩,⟨Z818,(R u36 Z1824 36),(R (R Z3205 u122 122) u128 128),(R Z4032 u62 62)⟩⟩,⟨⟨Z158,(R u21 Z1133 21),(R u42 Z2224 42),Z3569⟩,⟨Z518,(R (R (R Z1340 u92 92) u94 94) u122 122),Z2462,Z3826⟩,⟨(R Z722 u94 94),Z1588,Z2869,Z3957⟩,⟨Z894,(R u101 Z1898 101),(R Z3260 u128 128),(R Z4055 u107 107)⟩⟩,⟨⟨(R Z297 u69 69),Z1189,(R u101 Z2322 101),Z3618⟩,⟨Z544,(R Z1392 u92 92),(R (R u114 Z2591 114) u122 122),Z3880⟩,⟨Z781,Z1627,(R u57 Z2918 57),Z3982⟩,⟨(R u51 Z954 51),(R u101 Z1940 101),Z3328,(R Z4083 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
