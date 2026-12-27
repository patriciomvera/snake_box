import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2610358 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 103366442524850) (lf 69825498701915) (lf 3547567)) (node (lf 112161729912964) (lf 14295834821) (lf 876643) (lf 3375485)) (node (lf 101165808427158) (lf 14027432133) (lf 2056419) (lf 1925283)) (node (lf 483373) (lf 14698586323) (lf 141304224751841) (lf 126458199326806))) (node (node (lf 4630814725) (lf 12416524441) (lf 17114587355) (lf 3244363)) (node (lf 188435) (lf 98531217785703672605851654) (lf 139104396091565) (lf 131951059927056)) (node (lf 15100813465) (lf 7449731087) (lf 8523833403) (lf 139649252048936)) (node (lf 12684992677) (lf 1540282755446358086) (lf 3326211) (lf 16644882534))) (node (node (lf 13355835527) (lf 139100905971885) (lf 1013431976714698912) (lf 3539287)) (node (lf 5704458245) (lf 44535120453701) (lf 132507192058063) (lf 15771828248)) (node (lf 11611218085) (lf 53331750395977) (lf 139105067180221) (lf 14227767363)) (node (lf 16040452263) (lf 14967070931) (lf 3408153) (lf 16040452263))) (node (node (lf 92919001325703) (lf 21475344432) (lf 13208364209916567371814) (lf 3178861)) (node (lf 14429659287) (lf 745551) (lf 141303419363565) (lf 876572)) (node (lf 15503581351) (lf 114912724066449) (lf 141304358985951) (lf 126457259802696)) (node (lf 132503030833321) (lf 68725987057693) (lf 3244331) (lf 132503030833321)))) (node (node (node (lf 1597573) (lf 12416606375) (lf 69825364451415) (lf 3342661)) (node (lf 11745222791) (lf 117111747289221) (lf 1925347) (lf 3506557)) (node (lf 1269787) (lf 15906480325) (lf 1859763) (lf 16912769148)) (node (lf 1417379) (lf 14698569875) (lf 1157564759124410592) (lf 16644751446))) (node (node (lf 13221601413) (lf 136901614280857) (lf 17114587343) (lf 3359055)) (node (lf 14161240211) (lf 127008023060679) (lf 15906480301) (lf 10200834072)) (node (lf 303139) (lf 16040730831) (lf 17114816731) (lf 116560312827956)) (node (lf 15906218125) (lf 122609976631495) (lf 3482023) (lf 2031851))) (node (node (lf 7305658333200028598407) (lf 8523341871) (lf 1859683) (lf 3318163)) (node (lf 5704687645) (lf 12101532526851584983048) (lf 132507191861423) (lf 139648178307096)) (node (lf 11611185285) (lf 62127843385361) (lf 1153060609606910172) (lf 15033172035)) (node (lf 3288719401) (lf 16846119067) (lf 3522841) (lf 3288719401))) (node (node (lf 110510650499205) (lf 581699) (lf 131407143297191) (lf 3285391)) (node (lf 1237139) (lf 1794253) (lf 141303419347121) (lf 17046683676)) (node (lf 10920688686960707141640) (lf 132506252353737) (lf 140204578824383) (lf 138551887888456)) (node (lf 3959857203) (lf 105181121517887267174711324) (lf 3375413) (lf 3959857203)))) (node (node (node (lf 1335443) (lf 104465954128038) (lf 15101321435) (lf 3375433)) (node (lf 10035389090457605750792) (lf 1630279) (lf 68727060930605) (lf 3408255)) (node (lf 6241361933) (lf 1695823) (lf 17181909176) (lf 13087604776)) (node (lf 1532079) (lf 1531274456545771588) (lf 3162371) (lf 15033262176))) (node (node (lf 2617319431) (lf 12819341499) (lf 1585320401457348688) (lf 3424597)) (node (lf 5704458259) (lf 118211393151111) (lf 62129856897103) (lf 10201096216)) (node (lf 1466531) (lf 13893165199) (lf 2072701) (lf 12080472116)) (node (lf 4228243495) (lf 118211594469526) (lf 3457297) (lf 138554572243056))) (node (node (lf 40134925950983) (lf 17114325179) (lf 15839543460) (lf 3473761)) (node (lf 47830433718291) (lf 110514274869385) (lf 8855513644349823500462) (lf 12080021532)) (node (lf 56628003282983) (lf 123709085573321) (lf 1153060608667254972) (lf 16107724912)) (node (lf 3288702993) (lf 68725987057755) (lf 3309863) (lf 3288702993))) (node (node (lf 110511187435657) (lf 1630403) (lf 130857387475110) (lf 3441009)) (node (lf 14429642887) (lf 1053962173398220994) (lf 9445818464107209818288) (lf 1335363)) (node (lf 10920940892388331913224) (lf 8855446076609906966728) (lf 1153061708313116862) (lf 126458065109076)) (node (lf 1532083) (lf 123709890928845) (lf 3522875) (lf 1532083)))) (node (node (node (lf 73733) (lf 104465551376534) (lf 15101321423) (lf 3490121)) (node (lf 7674638256168252850316) (lf 56629748359175) (lf 16980517101) (lf 83572547584016)) (node (lf 999903581619568790) (lf 6375989319) (lf 8523849851) (lf 123156577386536)) (node (lf 7315267629) (lf 120960574963908) (lf 3252619) (lf 138553498501216))) (node (node (lf 10134560903) (lf 12550824091) (lf 193520556818512) (lf 3408215)) (node (lf 1946361861) (lf 8486430125394151096454) (lf 69826438291535) (lf 117657945423896)) (node (lf 24741763391493) (lf 1712209) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 11879702695) (lf 14967087323) (lf 3227927) (lf 139654889193596))) (node (node (lf 40134926016521) (lf 17114325167) (lf 1892455) (lf 3359079)) (node (lf 10268893331) (lf 936859236700815496) (lf 13577312605488510992432) (lf 14227767324)) (node (lf 11745435815) (lf 123709085573265) (lf 1720444884832075838) (lf 17046683715)) (node (lf 62125695639569) (lf 68725987057749) (lf 3457321) (lf 62125695639569))) (node (node (lf 7379454317793297612932) (lf 11953832472922519257092) (lf 57731273269289) (lf 3252619)) (node (lf 1677910025) (lf 7315529805) (lf 1007667) (lf 14362632278)) (node (lf 828755251310133384) (lf 5839167571) (lf 141304358969585) (lf 16644735060)) (node (lf 101716973740197) (lf 1135030266232520908) (lf 3440961) (lf 101716973740197))))) (node (node (node (node (lf 1106053) (lf 101167217918116) (lf 53332690001999) (lf 3178821)) (node (lf 9731956871) (lf 117111478853765) (lf 1007723) (lf 3391869)) (node (lf 101165338640520) (lf 14832771277) (lf 2056403) (lf 16107462768)) (node (lf 876591) (lf 14295916691) (lf 141304224686305) (lf 14362173526))) (node (node (lf 9463472261) (lf 16711622825) (lf 140202699579599) (lf 3260747)) (node (lf 417811) (lf 118211393167559) (lf 132507057627309) (lf 16644177936)) (node (lf 15100813457) (lf 100949364644900102929432590) (lf 17114833147) (lf 12080144436)) (node (lf 15906218149) (lf 1540282755446358038) (lf 3350935) (lf 138553901154406))) (node (node (lf 11208417415) (lf 138551150198956) (lf 1153045214564941984) (lf 3178845)) (node (lf 5704687641) (lf 57729796874309) (lf 132507192058031) (lf 131951596797976)) (node (lf 12148088997) (lf 62128917192781) (lf 141304224653533) (lf 14228676692)) (node (lf 16040583343) (lf 16846151899) (lf 3424537) (lf 16040583343))) (node (node (lf 110511187370119) (lf 2621488) (lf 13208337187768711561254) (lf 3342701)) (node (lf 10268893319) (lf 12175328519692063703106) (lf 132507192107217) (lf 16107044892)) (node (lf 15503515783) (lf 132506252353741) (lf 141304358985919) (lf 13422649416)) (node (lf 132503030833297) (lf 68725718556701) (lf 3260715) (lf 132503030833297)))) (node (node (node (lf 1204359) (lf 12416606359) (lf 69825364418639) (lf 3211591)) (node (lf 13892706439) (lf 13758931077) (lf 2056427) (lf 3539325)) (node (lf 14698111123) (lf 13758931085) (lf 1728691) (lf 17046986878)) (node (lf 1532077) (lf 8043744303020015894674) (lf 1157564759124345056) (lf 138552827412566))) (node (node (lf 13221798021) (lf 136901614182553) (lf 9371954918371161194702) (lf 3178833)) (node (lf 945853788618670227) (lf 118210990497927) (lf 9298240007368015970476) (lf 10939990040)) (node (lf 319523) (lf 14027448463) (lf 17114816699) (lf 117659824472116)) (node (lf 3288719399) (lf 118211661586583) (lf 3514795) (lf 16912449643))) (node (node (lf 1122313) (lf 1432213954964701230) (lf 1892579) (lf 3375457)) (node (lf 5704687621) (lf 12101532530700077023240) (lf 140203773452495) (lf 286748)) (node (lf 12148056197) (lf 62128917192721) (lf 1153060609606910140) (lf 15033983072)) (node (lf 3288719377) (lf 9224371956933029675162) (lf 3178789) (lf 3288719377))) (node (node (lf 92919001325701) (lf 680003) (lf 130857387704518) (lf 3342703)) (node (lf 14429642899) (lf 1695939) (lf 1153054011731837136) (lf 11275624488)) (node (lf 10920940892388331929636) (lf 123709085524113) (lf 1153061709118554334) (lf 139651399532616)) (node (lf 1482931) (lf 123709890978005) (lf 3391797) (lf 1482931)))) (node (node (node (lf 1597587) (lf 104465954128022) (lf 140202833862871) (lf 3408201)) (node (lf 10035389090457605734408) (lf 47834058006599) (lf 68726792233005) (lf 3441023)) (node (lf 10805797015) (lf 5436465223) (lf 17181909176) (lf 109962437656616)) (node (lf 1532067) (lf 120960574963908) (lf 3187075) (lf 15772418144))) (node (node (lf 2617434119) (lf 16845873339) (lf 1585320401457348688) (lf 3490133)) (node (lf 3557007379) (lf 127007486173319) (lf 62129856897071) (lf 13087473688)) (node (lf 1859747) (lf 16040845519) (lf 1711436586065690716) (lf 15772057652)) (node (lf 7449468967) (lf 122060220711062) (lf 3522833) (lf 139654083887216))) (node (node (lf 22541666164741) (lf 1564847) (lf 15168209060) (lf 3490145)) (node (lf 47830433718279) (lf 114912455614601) (lf 9372026984762365821102) (lf 548892)) (node (lf 56627600613383) (lf 132505178595529) (lf 2089087) (lf 2031683)) (node (lf 7583703085) (lf 53332555816989) (lf 3375401) (lf 7583703085))) (node (node (lf 110512261177481) (lf 1728707) (lf 1071983720075411622) (lf 3457393)) (node (lf 1761431) (lf 1679437) (lf 1153054011731607728) (lf 1597603)) (node (lf 101716168335525) (lf 8265082710607389065360) (lf 1148555359906676926) (lf 14227955796)) (node (lf 1466515) (lf 139103322218709) (lf 3277119) (lf 1466515)))) (node (node (node (lf 4630585349) (lf 12416622761) (lf 17114603743) (lf 3539273)) (node (lf 7674638256168252850312) (lf 56630687948871) (lf 16175177933) (lf 10939924496)) (node (lf 999903581619536014) (lf 7449731143) (lf 8389615707) (lf 131952670539816)) (node (lf 7315234853) (lf 14765695172) (lf 3260675) (lf 139653010145376))) (node (node (lf 11208302727) (lf 16845856923) (lf 193520556802128) (lf 3424599)) (node (lf 3557007385) (lf 8486466154191170060422) (lf 69826438291503) (lf 123155503644696)) (node (lf 29139809902597) (lf 53331750412361) (lf 208915598770268) (lf 139650057355316)) (node (lf 12819243183) (lf 14832853203) (lf 3277079) (lf 12819243183))) (node (node (lf 40134926082057) (lf 21475344432) (lf 61029808365607) (lf 3424615)) (node (lf 118207768879251) (lf 110514207752328) (lf 13577312605488510795824) (lf 14362001436)) (node (lf 127005338443943) (lf 132505178595473) (lf 1720444884831944766) (lf 116561655005256)) (node (lf 7583703057) (lf 53332555767837) (lf 3506473) (lf 7583703057))) (node (node (lf 95117487743109) (lf 11953868503918561476612) (lf 62129453998121) (lf 3449251)) (node (lf 153933305790472) (lf 6241755205) (lf 811091) (lf 15033720928)) (node (lf 828759099802173576) (lf 6107619411) (lf 141304358969569) (lf 138552693194836)) (node (lf 103915996995749) (lf 1135030266232471756) (lf 3473729) (lf 103915996995749))))) (node (node (node (node (lf 1204357) (lf 103366241173668) (lf 69825498701911) (lf 3227973)) (node (lf 11745239183) (lf 13490495621) (lf 1941739) (lf 3416479)) (node (lf 828750302635278472) (lf 15906513101) (lf 2056371) (lf 2031651)) (node (lf 10994736881380318609442) (lf 14698602707) (lf 141303956250849) (lf 15772336214))) (node (node (lf 11074084997) (lf 16711622809) (lf 14967038159) (lf 3293515)) (node (lf 12013723795) (lf 127007486189767) (lf 16980484301) (lf 139647641436176)) (node (lf 123705863905425) (lf 14027448519) (lf 16980599003) (lf 13087703092)) (node (lf 12684992653) (lf 1540278906820018198) (lf 3416479) (lf 139653412798566))) (node (node (lf 13355901063) (lf 1564735) (lf 1153045214564843680) (lf 3277149)) (node (lf 3557007365) (lf 12101532530700077023300) (lf 140203907735759) (lf 16644243480)) (node (lf 11342749829) (lf 62128917192777) (lf 141304224522429) (lf 14362001475)) (node (lf 16040452239) (lf 14967070875) (lf 3473689) (lf 16040452239))) (node (node (lf 110512261111943) (lf 1597507) (lf 13208364209916567142438) (lf 3211631)) (node (lf 118207768879239) (lf 1695949) (lf 141303419363537) (lf 2031644)) (node (lf 8486285992611741450374) (lf 123709085556881) (lf 141304358887647) (lf 131954818023496)) (node (lf 1080961229026328720) (lf 68725718491165) (lf 3309867) (lf 1080961229026328720)))) (node (node (node (lf 1335431) (lf 12819308711) (lf 123710025195735) (lf 3227975)) (node (lf 13892968591) (lf 14295801989) (lf 1941613) (lf 3359103)) (node (lf 14698373275) (lf 15906611405) (lf 137454121795762) (lf 98967321215016)) (node (lf 1925293) (lf 1744981) (lf 1157564758855909600) (lf 139652339056726))) (node (node (lf 882795696314450053) (lf 1116994424494424216) (lf 1843297) (lf 3375445)) (node (lf 1946361875) (lf 127007083520135) (lf 1957999) (lf 92369177608216)) (node (lf 1351843) (lf 14966972615) (lf 16846119099) (lf 123157382692916)) (node (lf 4228259887) (lf 122060220809414) (lf 3547567) (lf 17047576702))) (node (node (lf 22541666164743) (lf 1564859) (lf 15906660517) (lf 3408225)) (node (lf 10182981059645553131524) (lf 12101532530700077006856) (lf 140203773452463) (lf 1335324)) (node (lf 6641602578041397330052) (lf 101553901283135817486237712) (lf 1153060609606779068) (lf 15436636262)) (node (lf 7583703087) (lf 1810525) (lf 3309861) (lf 7583703087))) (node (node (lf 110511187370117) (lf 811075) (lf 130857387704486) (lf 3375473)) (node (lf 14429642899) (lf 1794255) (lf 1153054011731837104) (lf 12080021539)) (node (lf 10920940888539839889416) (lf 132505178546321) (lf 1153061709118554302) (lf 117661971955796)) (node (lf 12550840499) (lf 139103322218715) (lf 3424565) (lf 12550840499)))) (node (node (node (lf 873787397950718084) (lf 101167016493206) (lf 15101321431) (lf 3424585)) (node (lf 114909770817679) (lf 56630687899719) (lf 13429734148749316948012) (lf 3506559)) (node (lf 855771900466610318) (lf 6376005711) (lf 2039992) (lf 116559507521576)) (node (lf 1053944579064430754) (lf 14765695186) (lf 3195139) (lf 131956428636256))) (node (node (lf 4764917767) (lf 12819325083) (lf 193520556818524) (lf 3539285)) (node (lf 5704491027) (lf 127008023044231) (lf 69826572574799) (lf 109961363914776)) (node (lf 1351717) (lf 16040714383) (lf 208915598884972) (lf 131953475846196)) (node (lf 7449600047) (lf 999917328870719638) (lf 3277077) (lf 16913465468))) (node (node (lf 40134925950981) (lf 17114325167) (lf 129757540286628) (lf 3514795)) (node (lf 1252013892092182534) (lf 114362699792580) (lf 9372022478413690945710) (lf 1597468)) (node (lf 10846892702916925472774) (lf 114912858284177) (lf 69826438225983) (lf 2031811)) (node (lf 3288670225) (lf 68725718605853) (lf 3408169) (lf 3288670225))) (node (node (lf 110512261243017) (lf 1859779) (lf 62129454243913) (lf 3482023)) (node (lf 14429642887) (lf 5436448837) (lf 1007715) (lf 13423108168)) (node (lf 828759099802173604) (lf 8855378520966094717072) (lf 141304359002361) (lf 15772319828)) (node (lf 1482805) (lf 139103053717709) (lf 3375425) (lf 1482805)))) (node (node (node (lf 303109) (lf 12416622745) (lf 140202699612375) (lf 3162443)) (node (lf 7674638256168252833928) (lf 56630687883271) (lf 16175177901) (lf 98965710602256)) (node (lf 999903581216882830) (lf 5302181903) (lf 8389615675) (lf 16644374568)) (node (lf 11879686309) (lf 1761367) (lf 3293443) (lf 15435915366))) (node (node (lf 13355786375) (lf 9224227824150620029082) (lf 141302345474257) (lf 3473751)) (node (lf 5704491033) (lf 8486466157489704943750) (lf 110620845065368920025317422) (lf 126454038577176)) (node (lf 10773132750418740527108) (lf 62127843434569) (lf 141304224768237) (lf 13422362691)) (node (lf 12819226791) (lf 16846135515) (lf 3293463) (lf 12819226791))) (node (node (lf 84122371432583) (lf 2621502) (lf 61029808136231) (lf 3457383)) (node (lf 10268893319) (lf 114362699792520) (lf 13577312605488242360368) (lf 15033171996)) (node (lf 11342766215) (lf 123709085556937) (lf 1720444884026638398) (lf 117661166649416)) (node (lf 132503030849705) (lf 68725987057741) (lf 3522857) (lf 132503030849705))) (node (node (lf 112709673787525) (lf 117111747322053) (lf 893035) (lf 3187075)) (node (lf 828750302635278472) (lf 7315497029) (lf 811059) (lf 15436374118)) (node (lf 828759099802157192) (lf 5839151123) (lf 141304358904033) (lf 139652204838996)) (node (lf 103916265447589) (lf 1826911) (lf 3506497) (lf 103916265447589))))) (node (node (node (node (lf 1335429) (lf 103366442524836) (lf 69825498701903) (lf 3293509)) (node (lf 13892722831) (lf 14295867589) (lf 1958123) (lf 3441021)) (node (lf 101165808427144) (lf 14832738501) (lf 1859795) (lf 2031779)) (node (lf 1433773) (lf 14430134419) (lf 1157564759124410608) (lf 131955757547606))) (node (node (lf 13221568645) (lf 101716973658265) (lf 17114587351) (lf 3342667)) (node (lf 14161207443) (lf 113812943986823) (lf 16980484269) (lf 10200776728)) (node (lf 123156108083344) (lf 14966989007) (lf 16980598971) (lf 109963242962996)) (node (lf 15906349229) (lf 1540282755446259734) (lf 3449251) (lf 2031723))) (node (node (lf 13356032135) (lf 8523341883) (lf 1153045214430625952) (lf 3342685)) (node (lf 5704491013) (lf 99135754491495030974873608) (lf 140203907735727) (lf 138548666662936)) (node (lf 12148121765) (lf 53331750363153) (lf 139104127525053) (lf 14362894422)) (node (lf 1450033) (lf 14698569883) (lf 3490073) (lf 1450033))) (node (node (lf 84122371432581) (lf 565315) (lf 127008828350631) (lf 3244399)) (node (lf 14429659287) (lf 1679555) (lf 141303419363505) (lf 16912449564)) (node (lf 1384489) (lf 132505178579089) (lf 141304358887615) (lf 16644636744)) (node (lf 1466419) (lf 105180088500219139439820828) (lf 3326251) (lf 1466419)))) (node (node (node (lf 1597575) (lf 12416508055) (lf 140202833862875) (lf 3342663)) (node (lf 927837190414786694) (lf 7822338331541218279556) (lf 68727060930637) (lf 3383707)) (node (lf 119859250946194) (lf 15906480269) (lf 2097401) (lf 11274838056)) (node (lf 1433763) (lf 6241820741) (lf 1157563659344281824) (lf 126458870415456))) (node (node (lf 1105927) (lf 11585104751532957909018) (lf 53332690051153) (lf 3391829)) (node (lf 3556974611) (lf 127008023109831) (lf 69826572574823) (lf 98966247473176)) (node (lf 1368227) (lf 16040714439) (lf 9372081034554964132026) (lf 126455917625396)) (node (lf 7449485359) (lf 122060220809366) (lf 3383707) (lf 16644964464))) (node (node (lf 40133852209159) (lf 17114325179) (lf 15839543492) (lf 3440993)) (node (lf 1237015) (lf 114912455614661) (lf 131407143362735) (lf 11274616860)) (node (lf 1368103) (lf 101553901350691461298487312) (lf 1139548160517701820) (lf 1597547)) (node (lf 3288703017) (lf 53332555817045) (lf 3227943) (lf 3288703017))) (node (node (lf 92919001391241) (lf 1614019) (lf 127008761233574) (lf 3408241)) (node (lf 1237127) (lf 1794243) (lf 1085498367919390896) (lf 12080930868)) (node (lf 10920940892388331929608) (lf 132506252353681) (lf 1153061709118423230) (lf 123159530176596)) (node (lf 12148170899) (lf 139103053766869) (lf 3522869) (lf 12148170899)))) (node (node (node (lf 1089541) (lf 104465954029718) (lf 140202833862863) (lf 3457353)) (node (lf 7674638247921714299016) (lf 47833655336967) (lf 13429788191944845393964) (lf 3539327)) (node (lf 999887088542466190) (lf 7449747535) (lf 2056315) (lf 117659019165736)) (node (lf 1417261) (lf 14295908548) (lf 3227907) (lf 16644833376))) (node (node (lf 4765048839) (lf 16845889723) (lf 1585320401457348688) (lf 3359063)) (node (lf 5704687635) (lf 7896134315035445444742) (lf 69826572574767) (lf 116558433779736)) (node (lf 29140078370853) (lf 8781650092566125265038) (lf 208915598884956) (lf 16644472884)) (node (lf 7449468943) (lf 6376104027) (lf 3211543) (lf 17047683198))) (node (node (lf 22541666230281) (lf 2089151) (lf 15839297700) (lf 3539297)) (node (lf 1252047976952643590) (lf 936859236700815496) (lf 1974385) (lf 13422362652)) (node (lf 10847144907794593103878) (lf 132506252353743) (lf 1720444884832075870) (lf 16913031292)) (node (lf 7583703081) (lf 53332555767885) (lf 3424553) (lf 7583703081))) (node (node (lf 7379454313395251101828) (lf 1613893) (lf 62129454243881) (lf 3539313)) (node (lf 1253401) (lf 6241787981) (lf 1007699) (lf 14228414548)) (node (lf 792726454291169416) (lf 1728595) (lf 141304359002353) (lf 131955623329876)) (node (lf 169328347856932) (lf 1135030266232520916) (lf 3408193) (lf 169328347856932)))) (node (node (node (lf 565253) (lf 16711622837) (lf 14967070935) (lf 3195211)) (node (lf 1204243) (lf 98530627489893313900199942) (lf 139104396091597) (lf 13087408144)) (node (lf 10805780625) (lf 7449862223) (lf 8523833435) (lf 138549740404776)) (node (lf 15906250925) (lf 52232641372183) (lf 3318163) (lf 131956831289446))) (node (node (lf 11208351879) (lf 139100906021045) (lf 1153045214564942032) (lf 3490135)) (node (lf 3556974597) (lf 1646665) (lf 140203907735783) (lf 10201423896)) (node (lf 95119098552453) (lf 62128917192783) (lf 141304224768221) (lf 13423370312)) (node (lf 11745419407) (lf 14832853147) (lf 3375385) (lf 11745419407))) (node (node (lf 110510650499207) (lf 21475344432) (lf 13208364209916567371846) (lf 3539303)) (node (lf 1253527) (lf 114362699776136) (lf 13577312604388730732592) (lf 15435874332)) (node (lf 15503532199) (lf 132505178579145) (lf 141304358985967) (lf 123158724870216)) (node (lf 132503030849681) (lf 53332555702301) (lf 3162411) (lf 132503030849681))) (node (node (lf 112711552835717) (lf 13758963909) (lf 909419) (lf 3219847)) (node (lf 87971199107208) (lf 7315628109) (lf 679987) (lf 1335403)) (node (lf 385069) (lf 14430150867) (lf 141304224751857) (lf 123159664394326)) (node (lf 846777897163571364) (lf 53332690034775) (lf 3522881) (lf 846777897163571364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x193a3ddc2950741 0x1efe2e187bd8cf6 0x156a3e0c1eb0425 0xde41d147c38a32) (w 0x1f1e27b855a8f8b 0x16fc2d78637074d 0x108c1d647c981f6 0x1f3634786368f97)) (q (w 0xb241d387cf8c22 0x1a0a3e8c29508f2 0x1f5632687d38d0a 0x15623ebc50908d9) (w 0x140c2b547d9895e 0x1f7624c85488fb7 0x148c2a447df8a4a 0x1f8e07083ae8fc3))) (q (q (w 0xe5a3f2c68f0d19 0x7c408747e78506 0x15d43f047e983e6 0x1cdc39c873b0fd7) (w 0x1fbe34285f68fdb 0x1a343f8c68f0c95 0x1c723fac4390fe7 0x143a113c2270452)) (q (w 0x19ec2f647f78aea 0x197433a863c8bdb 0x1fee12b82168ff3 0x18ba3fec2570425) (w 0x200632687ff8d0a 0x18da401c499089d 0x10ce21987f18fe2 0x17f4402c6550ca5)))) (q (q (q (w 0x17aa404c439100f 0xaa41d8480b8fde 0x203e20a83ae901b 0xe84408c4f70aad) (w 0x205613e83929027 0x89c386822b0e6d 0x205e291854a844f 0x35240cc68f0be9)) (q (w 0x1a3c336481b8b6e 0x16f240fc659103b 0x192c21c459f8b3e 0x179432486248b7b) (w 0x204a410c18505c6 0x179a18ec31d0642 0xe52190c1850b46 0x1f1c1d045e786fe))) (q (q (w 0x208e21387e29027 0x6522dcc6790b71 0x1a142f54825833a 0x1c1c3aa8014904f) (w 0x2006400843a8eab 0x1a32127c24f0329 0x202c13148199032 0x18ce32a86329053)) (q (w 0x5e2415c5750a21 0x1962416c12d025e 0x147c2ad46598d1e 0x20c624c84ea905f) (w 0xf2a419c50b0429 0x17940c243cb8a4a 0x48420d84448bcb 0x1a3640e868c906b))))) (q (q (q (q (w 0x20761dc830705e1 0xe8a41bc8190fb1 0x4c410a48398f8e 0xa943ae483b825e) (w 0xa3400a483d855e 0x14dc2f68686907f 0x21061f085368bdb 0xe6c1c0830d05e1)) (q (w 0x1e14140844f072e 0x211614083969087 0x4d4423c48d08a1 0x212e14683969093) (w 0x20761cb881d0729 0x1aba426c305089d 0x13ba427c225043e 0x10dc0e383390936))) (q (q (w 0x16942fb864d04c6 0x14dc2c582f10d06 0xff42b083c30a2e 0x1a9c1d7850d07c2) (w 0x1b04363820f0412 0x1586216837f044a 0x5ae0b5884909bd 0xbc4424c2870725)) (q (w 0x17d412e48518a7e 0x1fbe3f7868290a7 0x1a142ea485584ba 0x19ec2fc45d58bd6) (w 0x215e13185eb8bae 0x10aa414c82903ed 0x46c08a832d078a 0x143429f8394878b)))) (q (q (q (w 0x216614084528857 0xe6a42dc38105e1 0x217e13e885d87ea 0xe6a430c52d0a19) (w 0x218e13e82df0606 0x21622f6c5ed03ed 0x218e4318865804a 0xe5a433c21f0a29)) (q (w 0x218c00a88698706 0x11c097827104fa 0x21ae1de839490c7 0x824286486d8702) (w 0xbc41c0886d10df 0x9c4152851510c6 0x1b1a431c6c108ce 0x75c1f086c30afe))) (q (q (w 0x17d43258263086a 0x10141d086370b5e 0x83435685730d92 0xa4443783770446) (w 0x143a436c50f0a2a 0x21c628285030856 0x140c43883f90729 0xadc176832d10da)) (q (w 0x11c2168271073a 0x21ae1bf886a90db 0xabc1bf82f110de 0x11a4138886d0d72) (w 0x145443186c108ce 0x15841fa884890db 0xdfc172850f0a2a 0x9c443682e5056e)))))) (q (q (q (q (q (w 0x218c2338469008e 0x75c23d816a8ac3 0x15843534863868a 0x175c33988628ac3) (w 0x18ea431c5a70b52 0xe84349886d8cf6 0x175c339816a90e3 0x17e42fd85a70b52)) (q (w 0x21ce33d861482d7 0x21de16588758c9e 0x5ac13148798872 0x15aa0b5c1d708f6) (w 0x19e42cb487b8a46 0x113a43ec0010bc2 0x12aa43fc48d04ee 0x220622784530346))) (q (q (w 0x12ac0cf81a302f9 0x22161f086a69107 0x175a443c2410329 0x222e33888898cf6) (w 0x15ca443c23f110d 0x1a0c29b488d8a0a 0x1f5429b488f8b4a 0x472449c43b1123)) (q (w 0xa344404895821e 0x226633c8620912f 0xe8244dc1eb0405 0x1234227489d880a) (w 0xe4443f8532913f 0x18dc2d7862d0d02 0xde420285190742 0x20041c848a187b2)))) (q (q (q (w 0xf64360888104ee 0x1b0c1a286b70d8e 0x1b1c45086c90af2 0x200614886b706f2) (w 0xd14111816b0d59 0x1454400857f0d86 0x9c41ce82b705ca 0x15842338047029e)) (q (w 0xf6c353416b857e 0xb1443f84de9003 0x57c356847b03ae 0x169c2d486150ce6) (w 0x119c148864f0ca2 0x10ec36183450b53 0x1a9c361834507b6 0x18562bf85610d6e))) (q (q (w 0x2aa2d0c5a30b41 0x6840ca45a383de 0x1f041018201049a 0x3cc1d7487f83d6) (w 0x22861ec839106ee 0x14b4451c1f10a19 0x12741788195070a 0x1b0413b844f0936)) (q (w 0x169c31888a0914b 0x1b2428c85370d0e 0x9c445283d90af2 0x1ae41578467025e) (w 0x1b1c0b585610d6e 0x19420b5c1610c2a 0xd1421d864f10c6 0xf64233814f0d86))))) (q (q (q (q (w 0x5ac2b086b70d8e 0x5ae30a815f0d5a 0x18fa30ac7cd0d01 0x227c29d463f8caa) (w 0x18b4340839104ee 0xe82316c3d906f2 0xde431685af0c6e 0x180c13c462d8522)) (q (w 0x218e171861d0b26 0x15cc29482f105e6 0x1ac435f86c104ae 0x169c3188391003e) (w 0xa9423482710d0e 0x1adc36383d906f2 0x1ae41ff84030ac2 0x21ba179c6b50552))) (q (q (w 0x5417883890a52 0x227c015827f0a2a 0x18b4179853b108e 0x9c4363858b07b2) (w 0x119c023812f085a 0xaa435c82a50d82 0x158435b816b0d6a 0x1b24202843485e7)) (q (w 0x7c40ca45a78d72 0x192c40085a68c5b 0x10141d086370b5e 0xde417985750d92) (w 0x5ac35a82a90d72 0xbce14885610d6e 0x18dc2d7864b0869 0xf64318c3a10b4f)))) (q (q (q (w 0x15fc36486c7080a 0x1ae41bc82f30af2 0xa440b586b50552 0x10d20b5c5610d6e) (w 0xff444882f387b2 0x1b2436383d90a32 0x158435b85790afe 0x16a4218484782d6)) (q (w 0xff442386c3068a 0xff431845a982d6 0xaa435c837902d6 0x158435b85a90d6a) (w 0x4d4229416b8522 0x20040b545a983ee 0x14320b5c5610d6e 0x5ac28745618a4a))) (q (q (w 0x200628c853682d7 0x972423c7d50875 0x228621a886f900e 0x10ea405c80b04b9) (w 0x224421a48a5868a 0x1a0c44f85349123 0x65244fc5f70b4a 0x1fbc29a48a78a56)) (q (w 0x215c0b748a984c6 0x176c32a861890af 0xd140b782cb0c33 0x1ba2455c1d708f6) (w 0x16b42e448ad8176 0x22be05e86d08b93 0x165e2cc85970001 0x1666246813508ad))))))) (q (q (q (q (q (q (w 0x2182458c30d089d 0xbf42994861870a 0x164c33084949167 0x7fa45ac2e30c3a) (w 0x1ef42eb48b783d6 0x17762d685dc8baf 0xb2a0adc15b0329 0x16c3dec34508f6)) (q (w 0x16b62d685ee9173 0x226a2f7c87d0309 0x21d421d487d843e 0x16c45587349177) (w 0x22be06188ae917b 0x61245fc16b10ce 0x16c16445e18bc2 0x188631082e29183))) (q (q (w 0x14da461c7ef0a75 0x18bc341839109ee 0x16c38d462f8b4a 0x19d433948c5868a) (w 0x137c463c6510ce7 0xff42b948c98876 0xd1445d87bc9197 0x15d42bc87b08f7b)) (q (w 0x1ee42bf87b2919b 0x16c45548cd919a 0x6860d08200919f 0x171430bc6750c2d) (w 0x22de10f88b691a3 0x143a469c4a708a1 0x164400048d58afe 0x30c39c45918b26)))) (q (q (q (w 0x171433a85d88b27 0x235e06783a68bb3 0x232a453c48b114d 0x194c29b84350a2e) (w 0x17f42d285ab0d06 0x1ba22d2c2630bee 0x10842b945ab817a 0x75c13148cb8a52)) (q (w 0x236e2ba86e891b3 0x17e42e1c67b0b85 0x10142d3889c91bb 0x237e291856c8b4f) (w 0x1c4a470c0bb0dc5 0x1b62471c2a511b2 0x22fc39488e58176 0x22fe28a821f02d6))) (q (q (w 0x233c41e88430eb9 0xa4413887870e2e 0xeba41ec467029e 0x83c41e884386fe) (w 0x1d7241ec15f0a2a 0x239e3c38717119e 0x238a474c0bb0d9d 0x238439a48e38bea)) (q (w 0x22741bb842a91d7 0x233c47185af0c6e 0x23a4386442b8522 0x9c41ce82b70856) (w 0x1494428442b91d6 0xcb41d4850d0916 0x9c4215883d11ce 0x119c023814f0522))))) (q (q (q (q (w 0x5ac28788bf0afe 0xea628a820902be 0x149429f881505e1 0x113a215c85b0a1a) (w 0xa0442e842b090a 0x145410483a9054a 0x143c45f846704e2 0x82442f842a8753)) (q (w 0x233c3b582a50a2a 0x23343d6815f0e42 0x53c14882710752 0x15d4298816b08ce) (w 0xea643388bf0a1e 0x15ca215c28d08a5 0x1fc421c453f84ae 0x234407d45af874e))) (q (q (w 0x214604b8126907b 0xe6a42dc28d0731 0xa0416f485d851a 0x233605d86e690bf) (w 0x2122467c3a902d6 0x21ac1788891079a 0x14341fe848b0a2e 0x14541078209075e)) (q (w 0x119c13882af06fe 0xe5a424c8cf117e 0xe4a435c50304fa 0xbc41de88d18502) (w 0x11c13882b710d6 0xfe2435c5030916 0xb942818395085a 0x22fc424886b05da)))) (q (q (q (w 0x83428a486b8752 0x238e216858b0ae6 0x123429a84f90b51 0x1a0413181c709de) (w 0xe622d4c5e90bea 0x227421a8377079a 0x1a0c342864d080a 0x1a1605d86da8d07)) (q (w 0x14d4341816b055e 0x98c0e384ef091a 0x14642d4868f0c6e 0x10b41d4858b115a) (w 0x11a40b588bf064a 0x227c467829108ce 0x5ac23388ad0a32 0x21ac47145a9919e))) (q (q (w 0xea423485a90af2 0x7cc28645a9865a 0x21ac41f86378706 0x11c138812f0b52) (w 0x22422d4c8bf08ce 0x1b42341c4050a32 0x1cec341883f87c2 0x1c9c38688bd0af2)) (q (w 0x53c2d4872b0e72 0x219c1d4816b0522 0x143c0af82a5055e 0x83c40e83ae8b53) (w 0x11c13882b706fe 0xadc28a88490e66 0x22fc2d4886704e2 0x22c41c9481d808e)))))) (q (q (q (q (q (w 0x140c29482f104fa 0xff4202873b0ae6 0x146429c47338e66 0x15e4277873b091a) (w 0x75c34e873506da 0x1a2413181c703aa 0x10d432986550bfa 0x1c3436883e10e66)) (q (w 0x11a423382710e56 0xaa42d4850f10ce 0x207428a820d0446 0x2ec0b54539917e) (w 0x75c371416b8a72 0x169c37485790b4a 0x16941e6839a8b4b 0x143400a83770506))) (q (q (w 0x21ac36786db0c6e 0x9c4148812f02d6 0x88c154846908ce 0x11c287820d0412) (w 0x14e445f881d0a2a 0x5ac467873882d7 0x14520b5c3a910ce 0x10ea1d4c0f7109e)) (q (w 0x89428a4539900e 0x14520b5c16b0b4b 0x202c0fb45a98456 0x202e1f088908e67) (w 0x8e611d82390a19 0x195411dc5fd04c5 0x98a329c43b0ca6 0x8a428a481d83aa)))) (q (q (q (w 0x213e0a582029093 0x21ae0c381910485 0x1a362ab868d09b1 0x144244fc2250a21) (w 0x11ec42b48b1843e 0x1c840eb876b00b6 0x532390c14f0f66 0x113c22980250952)) (q (w 0x1ece1ae827f05be 0x220414080c30ef9 0x119c09787210f66 0x16040fa85850f5a) (w 0x57c287816b0f36 0x114c184845088cf 0x1eb62d286c88e43 0x219c39d446788ce))) (q (q (w 0x1b72233c4670f67 0x1aec0b588578176 0x143c233857b0b4a 0x219c39648bd82d6) (w 0x143c233857b117a 0xdfc1cb446782d6 0x89406f8212917b 0x233e02d816e917f)) (q (w 0x13ec22f48e388f6 0x23a6042809a91cf 0x11ba475c4af0aad 0xe1c1d848ed8896) (w 0x1a4c3e148ef81da 0x15ba31dc63b0cf6 0x11c10a48f18836 0xcbc26948f3808a))))) (q (q (q (q (w 0x12e425d882091eb 0x23e627d846291ef 0x23ee26c881f08bd 0x137247ec44b08d9) (w 0x13d422f48ff8cda 0x197633a865c9203 0x1152481c29108e5 0x12bc3b84905891a)) (q (w 0x6ec41249078eee 0x209601e846e8377 0xb32484c50903fd 0xc3c040490b8692) (w 0x16862d08000921b 0x852127c255049d 0x243e0f587c1037a 0x97e12f88190ab9))) (q (q (w 0x6841014911895e 0x53c12282168343 0x75c0ea86a09227 0x2456119850c8d43) (w 0x1f022ffc6010bfd 0x243c43f4917849e 0x196e33d865a90ff 0x113a33dc3f30729)) (q (w 0x11aa48cc49b04fe 0x9c1cb491b8896 0x247e28c8558923b 0x15c42b784c7114d) (w 0xb8c44c86049243 0x22662ff82608c0b 0x15ba491c50108a9 0x2496453819504a2)))) (q (q (q (w 0x1352245c48b0a5d 0x9c415e44d5890e 0x134624384d0857b 0xada15cc2710571) (w 0x9cc1c542b784e2 0xa3e137828e8717 0xaea0b2c12f02c9 0x121c26942bb84e2)) (q (w 0x12ae24284aa89a7 0x6ea0a6c12d0299 0x121c47a41bb825a 0x125e23e8496890f) (w 0x55224ac47d0929 0x4ac0ab41558256 0x55e133827a8257 0xa7a13cc26704f1))) (q (q (w 0x9a4150427b84d2 0xa8623f84bc853f 0x1452094c1290279 0x1214441413d8446) (w 0xc76205831c897b 0x2297c47f11ed 0x1654000459d8b3a 0x62cd80008b2b)) (q (w 0x6122cdc5df0309 0x17c411741858bc6 0x177e30e82e2845f 0xb8a2f1c61f05c5) (w 0x189417145f18c46 0xb8e31382e28c3b 0xc8e34786290645 0x171a2d8c6750b61)))))))) (q (q (q (q (q (q (q (w 0x18042d945c78caa 0x8be300822e8b67 0x177a2cdc67d0b35 0x19fc2ca45df8cfa) (w 0x178e33f85e28b2b 0x18322e7c6790b9d 0x19a400046018cf2 0x61633481848003)) (q (w 0x181a2f8c6690be1 0x19242ce46078c92 0x1836324861c8b3b 0x52175c2eb0029) (w 0x9bc00a427384e6 0x18763a7801484df 0x52132c2650029 0x9d400a427184e2))) (q (q (w 0xb9e173801484eb 0x52177c2ef0029 0x1cfc00a461f8e22 0x18963a180148c47) (w 0x52313c7570029 0x1d1c00a46298ea2 0x19563a680148c93 0x52334c6b30029)) (q (w 0x1c9400a46758e96 0x19f634f80148cf3 0xbc200ac6d50029 0x1bcc17840138026) (w 0x2600482f08cff 0x19fa007c00f05e1 0x1bfc30e42f18e02 0x99637882648c3b)))) (q (q (q (w 0x187a13ac13304e9 0x1bd4311461f8dd6 0x189637b86248c47 0x18a2313c7090c4d) (w 0x1be432446298e06 0x195637e86548c93 0x19d2334c6ab0cd1 0x1bbc33c46758df6)) (q (w 0x19f634d867c8cf3 0x14ea00ac6cd0029 0xe5c1e68507120a 0xa0c139467f8736) (w 0xfcc1ca839b0706 0x1a6e1b4885e8d1f 0x2400780130ea9 0x3643aa469f8f52))) (q (q (w 0x57c23746b381c6 0x1bce12782128dab 0x1bde39382950e5d 0xe9c1be82970b2d) (w 0x12bc39747018746 0xe0c13747118e6a 0x11b2392c39b072a 0x222c26f473f82be)) (q (w 0x15c1a581710e87 0x33c1d8474783b2 0x1d361a282cc8e97 0x17ba3a7c8bb0599) (w 0x15ba2f7c15102a6 0x100441747518a46 0xcfc1a182e28eaf 0x220e28183b0905f))))) (q (q (q (q (w 0x155626e85550871 0x222e23e847f09b1 0x155632b86770aa9 0x35e06b80010b75) (w 0xf3c2ddc4010869 0x22ee293854c879f 0x16ea000c0010b69 0xc2c04045b587a6)) (q (w 0x23d615382d68b77 0x1a7a40ac3f51029 0x167247bc425083e 0xd0c21d4905815a) (w 0x24a602d80fa924f 0x1eaa495c3d90875 0x1eae23e84830a6a 0xeca496c4830a65))) (q (q (w 0x147429b492f884a 0x3ac07887549263 0x6b40d785589267 0x18ae2ef862a835f) (w 0x95c3a8434d869a 0x24b623e892c926b 0x117a000c0010199 0x1882066c319063e)) (q (w 0x2b41f443198676 0x17c42cb86450162 0x11fc2ab43e98c42 0x14842ad44838906) (w 0xaa423545f1848e 0x24de1bf83988c8b 0x101c21c83170aad 0x24ee123825c9273)))) (q (q (q (w 0x14ea49ec02b04dd 0xdfc406493f8332 0x250e27a89389283 0x86249ec12d1279) (w 0x199c150494581e6 0x251e29085588ccf 0x9c240bc4a1102d 0x19ac15049498026)) (q (w 0x252e30086208cd7 0x17924a6c7bf01f5 0x11b24a7c1c9039e 0x19224a8c4c302c2) (w 0x1e140098009001e 0x10e443a82cc8f0b 0x92e2f9824a90eb 0x10ea2f9c37f0769))) (q (q (w 0x53c0b6487790ee 0x20824a9c5dd0432 0x1f942ad45f18be2 0x255e14883b292ab) (w 0x1a7a4acc2a905b9 0xfe24adc35306be 0x2154400495d85da 0x257e13b82c890ab)) (q (w 0x12fc2b5850108d9 0x140423549618af2 0x258425f816b0ad6 0x96449049618af2) (w 0x101c200860c9243 0x101c200862092c7 0x1d2e148874a92cb 0x10d24b3c5790a1d)))))) (q (q (q (q (q (w 0x176407d4969900e 0x25ae1f084348bb3 0x25b6098812d03fd 0x25223dfc7bf0871) (w 0x98a155c2a30556 0xb52461c4911186 0x13424a4c2dd004e 0x1d4443d896f8386)) (q (w 0x146441b82608ea3 0x25c61c38272906f 0x1fce21a87f30aad 0x1f824b9c5190aad) (w 0x10e224fc49f07ea 0xdc13d40cd819a 0xc5c189845e8fc3 0xc0434f40cd819a))) (q (q (w 0x11ac233846c862f 0x8dc24549758aa6 0xba41fb45638ac6 0xd1c21c43f787f6) (w 0x26c011808087f7 0x146434640238132 0x15ec289468d895e 0x23be15488ee8a27)) (q (w 0x203a4bbc3f30735 0xec412480f81c2 0x25e63ea8436904b 0x1fc621a87f10745) (w 0x1f0c28c888f0d21 0x18c139497b87c2 0x25fe257855c92fb 0x260626e88c70875)))) (q (q (q (w 0x260e0808039020d 0x1eea423c8470a75 0x51c22848f991f2 0x5ac2364985893a) (w 0x112c228416b88d6 0x13d41618462930f 0x197432585370862 0x18f43e687d30c5e)) (q (w 0xf641bc87bb0c72 0x112c22742c3852a 0x19761bf83b08c7b 0x23b24c4c2810735) (w 0xa541d3498b82c6 0x263e0a78216931b 0xc8a4c8c44b02d5 0x1f3425a8293063a))) (q (q (w 0x1fe422f431d8fca 0x118a4c9c3a70647 0x3d432e47f98ff2 0x22943ea853a932b) (w 0x98a3eac3dd091e 0x112c286493f927e 0x26661428452932f 0x81c10081ef1279)) (q (w 0x267625689909337 0x1102263c4c70ae1 0xf8c42a499f8246 0x2686152846a90ab) (w 0x15c24d1c37f1045 0x20d220bc4c5082e 0xcac08d48358afa 0x5324d2c4450657))))) (q (q (q (q (w 0xaa416d49a78346 0x131421485709353 0x26b62ff82629357 0x26be1d7832d0761) (w 0x26c61ca8307072d 0x143a4d9c57b0a1d 0xfc41cd49b58b0a 0x11160918444936f)) (q (w 0x26e61d68045075d 0x126422849bb86fe 0x26fe1478452937b 0x14424e0c0430761) (w 0x25bc2b742298452 0xdfc40a456b8ad6 0xac615883b4902b 0x25be1e383bf0729))) (q (q (w 0x12aa4dcc5031371 0xe0c42249c38352 0x271e2258452938b 0xb521e5c40d0795) (w 0x106c22249c98502 0x272e0d384aa888b 0x143a21ec43d0a1d 0x75c26e49cd8b02)) (q (w 0x27461c3880c939f 0xeba4e9c281126d 0xeba4eac385083e 0x141c22749d7870a) (w 0x114c4d3844e93b3 0x8943a949db8a0e 0x277428a875293bb 0x277e0eb89ac93bb)))) (q (q (q (w 0x15224f0c2570431 0x278e29184990aee 0x279625685230a7d 0x8524f3c3f30725) (w 0x48408049e982be 0x2266122889893d7 0x27b610d81431135 0x53c256888d13c1)) (q (w 0x1892446c46308be 0x1dd400780090026 0xebc15a89708eeb 0x7b40ff49718766) (w 0xac0a641ed8286 0x27be22586d483ff 0x1fce1ec85190fe5 0x19a24f8c3d90c5d))) (q (q (w 0x1b04004800f0026 0xfb41c283ca8cd3 0x1b0611a810e8797 0x27ce1a8835d001d) (w 0x15240d382310329 0x1b0408b49f58a9a 0x210628c88408d83 0x27de0e2833509a1)) (q (w 0x21da4fcc1db04c5 0x219c38249fb868a 0x23f60b088fc93fb 0xed2418c5831061) (w 0x49404d49ff81e6 0x20441d14a0186de 0x280e24c89869023 0x2112502c14711a5))))))) (q (q (q (q (q (q (w 0x10144754a0786fe 0x10142ab4a098a32 0xd1c21d4a0b8a32 0x11b419782b6941b) (w 0x1b2e05d86ca941f 0x1f72508c4bf12e9 0xf5c4934a138b06 0x249e111851087af)) (q (w 0x1bb2354c5a50d51 0x111a365c9fd0d96 0x13dc44e46ed864e 0x1aa249cc9390626) (w 0x36c4e846a98d96 0x27461bf867a8d97 0x1ac2354c6a90e09 0xc3c4e146b193ba))) (q (q (w 0x1c161f787de861f 0x230a3efc2e512b9 0x102c18e48c383a6 0x2e4482431d867a) (w 0x1340b649058d52 0x3441d2495d82a6 0x15ba4e1c29506fa 0xa5422f49dd84ae)) (q (w 0x2856291850c93fb 0x128625082410aa1 0xe8a018c03102a9 0x157c286415581a2) (w 0x285e26685728aa3 0x21ea376c6ed0885 0x6cc26e4a198aea 0x1fd447541ab8356)))) (q (q (q (w 0x147c20485568367 0xa7e307829e8feb 0x1aa4204840b1041 0x152625385488c1f) (w 0x10d250dc5070731 0x14ba17bc43905ee 0x1aa42f7452f8d52 0x164635485908bdf)) (q (w 0x16822cac6a90b29 0x1aa42cb45a18d52 0x1676354859c8b2f 0xc822f2c6a90bc9) (w 0x1aa42f043218d52 0x166e354859a8bc3 0x1c020c2c6a90309 0x1aa406b47018d52))) (q (q (w 0x17c635485f081af 0x253a410c6a91041 0x1aa41f4494f8d52 0x6354800087d3) (w 0x2082354c33b1041 0x1cfa0e8c34d03a2 0x674277473f8896 0xd1426e4a1d8346)) (q (w 0x2886202855c943f 0x4c004800f0ce9 0x168417147938f26 0xe1c07683ae9447) (w 0x289e06188e4944b 0x243a0adc12f02b5 0xf1c087490f843a 0x39c4214a298152))))) (q (q (q (q (w 0x177c32183e69457 0x190e2ca881a8bbf 0x18820c2c1850495 0x18b2125c40307fe) (w 0x88c10b821302b2 0x206e10e884e8c5b 0x852516c24f0ae5 0x255c2324a2f81ce)) (q (w 0x28c6248882092af 0x7da519c2950589 0x168414f45d58baa 0x86414888d6853f) (w 0x11440ff844e91af 0x1224242818d03ff 0x12161bf880e831b 0x204a244c833075d))) (q (q (w 0x1eea407c7cd0fca 0x204e3e687e50f8e 0x23c247cc29511f1 0x16c0b848f184ae) (w 0x270602389c0946b 0x23e63e6865911f1 0x63251bc4b31041 0x19644fe418d8446)) (q (w 0x10e40d9864b09ea 0x1014257834508ea 0x145410f818c8367 0x1eec27d89fc831b) (w 0x1a4c436865b1473 0x27f251dc4051416 0x25a4131481f903e 0x21c643888ea92d3)))) (q (q (q (w 0x13ec32dc65b13f9 0x12bc47588710d26 0x17ac0b844fb852a 0x17fc2aa4a3d84c6) (w 0x28fe1a28263106e 0x210a520c0410571 0x7a40fb4a4381e6 0x101c25c8556948b)) (q (w 0x166e2cd8660948f 0x10ea1a7c62b069d 0x18ae1a082cd05f6 0xb32330c247128d) (w 0xdf42cb494780b6 0x10e41e8882e9493 0x34c2d04a4b886a 0x147429a4a4d81a2))) (q (q (w 0x2946122825c949f 0x294e12482470bc9 0x119252ac9010fb1 0x13d42304465829e) (w 0x296625788eb14af 0x1ea252dc2f90a75 0xa741d2418d831a 0x5c21d2ca4d0b42)) (q (w 0x5fc09547a980ae 0x133412c88de82ff 0x2964489897e94bb 0x25fe0b1846e9227) (w 0x296600c801d02e1 0x190a0ccc19902e1 0xd601a86438d62 0x157252fc0c90d4d)))))) (q (q (q (q (q (w 0x20c0244a61896e 0x299625f891a94c7 0x15ca050c0a10c85 0x842533c11b066a) (w 0x11b2534c131025e 0x532535c44b097e 0x6340ca4a6d894e 0x225e0c68896832b)) (q (w 0x220243fc18d10fd 0x6340dd4881831a 0x93e0c6824e8377 0x2492443c18d110d) (w 0x63448b4925831a 0x1bce0c686f2922f 0x3a004c18d0011 0x634009400f831a))) (q (q (w 0xaae0c682aa8027 0x27ca4fac18d13e9 0x63431649f3831a 0x28b60c68a2c8c5b) (w 0x5b20adc18d02b5 0x2433c416d931e 0x1aec05e86dc831b 0x22bc52f86ae8dbb)) (q (w 0x4c007818c931f 0x131e12c84c6831b 0x37404586c10235 0x37627c81f68117) (w 0x1b0635d80c30e59 0x80a06ec0dd0a6d 0x1cd2537c131025a 0x285a538c6c30186)))) (q (q (q (w 0xbb444a425984b2 0x65244ac9f709a2 0x52126c253049a 0x560048013001e) (w 0x1b5250bc0c314bd 0x65236ac9e90a12 0x3042d04a5f847a 0x99c4314a738162)) (q (w 0x12de25b855890c7 0x29d64fe84f50fb1 0x29de4f784870e7d 0x27aa0d7c1af04b5) (w 0x37c43f49eb81be 0x3bc074875494f3 0x283e507846e94f7 0x29f637280bd0d89))) (q (q (w 0x121a463c8c709b9 0x27a43eb82170386 0x263a36ac15f0daa 0x16a64f687370b52) (w 0x1cda48bc6b3122d 0x11b210dc2230436 0xd9434f44c38986 0x106434f49e986b2)) (q (w 0x2a06210869e94ff 0x1b92541c4af1201 0x234c0ca4a8587b6 0xc1e183828e91a7) (w 0x221c0f6890911a5 0x7b60bc817d0372 0x19da469c5970495 0x20b40f649098bfe))))) (q (q (q (q (w 0x9243e141ed8286 0x28c62478a30905b 0x982543c64b0875 0xa3c4404a899212) (w 0x2a364e687389517 0x115a490c9211249 0x2a02547c49b04fe 0x9240d74a818852)) (q (w 0xb7c19282bc835f 0x3243724a9185b6 0x15ca2d4c5a91527 0x1a4a4fbc11b13ee) (w 0x4f42d4465b8cb6 0x2a5647982708b53 0x2a5e07480ef0c4d 0x1eea2cdc59b0929))) (q (q (w 0xc8a219c3450866 0x13ec14a87bb09ea 0x2a661a5843a8647 0x13c254dc3570d3d) (w 0x94c10c4a9d893a 0x2a7e1b1844684a7 0x5d245fc257117d 0x288a550c12d025e)) (q (w 0x11ca551c29d0536 0x148c2a44aa5856e 0xc8e25783228a93 0x242a553c041056d) (w 0x70410b490b80b2 0x13419f83e89553 0x1fc421c83d7079e 0x1724060837901f6)))) (q (q (q (w 0x1f143e6864b0c82 0x29b422943cf880a 0x52c22947c5889e 0x13342364a6d850a) (w 0xa140a289c69557 0x269620c89a4828b 0x2aaa556c4750f41 0x6520adc19502b6)) (q (w 0x77c474425184a2 0x268626089a091d3 0x1142555ca811269 0x1cda0cec1ff033a) (w 0x91c2974aaf9526 0x652297c55b0aae 0x149e280852712a2 0x1af22adc8db0a1d))) (q (q (w 0x236e25684af1322 0x3ea558c5a5131d 0x5841294ab3809a 0x1f1614787c484a7) (w 0x1204445881f0f39 0x12d447f479d88fe 0x7fa18ec33d063a 0x18643a6433d832e)) (q (w 0x1cb200cc01914b2 0x133447e474d939a 0x222e2588a36903f 0x23fe12b80df13ed) (w 0x7da4fbc80904c5 0xf1c1c54a37826e 0x228c11e80a98152 0x2ac4557423d83e2))))))))) (q (q (q (q (q (q (q (q (w 0x2240e28aa4878f 0xa42dd4089811a 0x2360f5881a8053 0x242a0e2c269053d) (w 0x29bc43f429f88f6 0x22e005808a8b77 0x2a8a40dc47d1461 0x11fc445487f84d2)) (q (w 0x2260df80889117 0xc8a27dc47509f5 0xbb4045432388ea 0x242e23a8a3e8117) (w 0x1e7a518c8671561 0x8623cfc47b08f2 0x104453f4a3f8a0a 0x12d425781c494b3))) (q (q (w 0x8ee2e3823a838b 0x8744f54a6f83ae 0x1b841e786ce94ff 0x16ac05e86e30da6) (w 0xf6c3f843cf8a62 0xf3c36486a7080a 0x16ec06786dd06f2 0x2ac4458821f0afe)) (q (w 0xf3c4248ab0879f 0x53c4a78168879f 0x3e406982190b3a 0xd43f845ab819e) (w 0x31c05a83db0b4e 0x3dc20283790dca 0xf3c3cb87b714fa 0x29f405ac7f7006b)))) (q (q (q (w 0x2340d08916818f 0xf3e383821d03d6 0xd41e380b5018e 0x112c2658974806b) (w 0x31e5188a7c816b 0x31c1e38a7f0069 0x31e14e8642806b 0x84a01ac5a90069)) (q (w 0x9142ae43c78a12 0x11c428484ad0432 0xe8c14880cf08de 0x10143e687e5113a) (w 0x221c45d81948b53 0x4c00482748dbb 0x70c53b47f1801e 0x17d40e2880e9093))) (q (q (w 0x716202826104be 0x2622407c9cd0edd 0xa04287844f0a86 0x245e148895e9177) (w 0x18da463c8c70871 0x1684417495f8a4a 0x24e649c84389463 0x29de134826b1139)) (q (w 0x106453fc0870235 0x4563f481149547 0x21c08d83270135 0xfbc1fa869e8137) (w 0xfbc1fa8014954b 0x2ac60e98a52802b 0x12b423887d711ad 0x13dc3e38557048a))))) (q (q (q (q (w 0x1f943e684050b52 0x16a6424873e88e3 0x212612e8ab104c5 0x7c410c48d78b3a) (w 0x14241084ab1849e 0xa44256824508e6 0xe8c1d388110f8e 0xe8255ac7cd0fca)) (q (w 0x15743e384ad1206 0x2ade3fb877c9207 0x9ba55cc1d502e1 0xa1c178800f0026) (w 0x13446b4abb851a 0x11c255ec0af017e 0x34c46b4abf82be 0xe8246bc0af017e))) (q (q (w 0x199a135c26904d6 0xe9c40887010636 0x199e05d86e48637 0x1c0602782970f91) (w 0x1c02559c0d31565 0x6d43e3470181a6 0xc6e18d88110746 0x4f4560c6670e6d)) (q (w 0x8ee11d80fa9587 0x2b1656089cd10ad 0x204211dc1d70475 0x1f943e68405133a) (w 0x235c1a288089023 0x1014387871b0e26 0x195c2ff88d68e1f 0xd1443a843904ce)))) (q (q (q (w 0x1b5c23d80f9080a 0x10143f284830176 0x120c38780bb0dc6 0x3e640884050fca) (w 0x294c44481370b55 0x235c0e285f9048e 0x34c05f859d03ae 0x1b3c53b88e1015e)) (q (w 0x14542388209041a 0x120c40880f9057e 0x101405d87cd0fca 0x1d8c39e8abc81f3) (w 0xbc413841c58e26 0xa0c13e83830702 0xb7c1ca82a5055a 0x7143b242dd85ba))) (q (q (w 0x23141e6833905ba 0x3ec21a84390096 0x101432585bf0bea 0x1cf446b41c581f2) (w 0x4bc13944718ec6 0x141c1c1846f104a 0xe541cd802705a2 0xd14238402785ba)) (q (w 0xf3419c80270dc6 0x192c0e284350872 0x101405d80f90bea 0x23545628ac31582) (w 0x2ec01a86d91582 0x1f343f2831a81f3 0xb4623d8946838b 0x204406989051091)))))) (q (q (q (q (q (w 0x10e432b864b0bfe 0x10143918731068a 0xb764e6872d0da2 0xe0c167897f04e5) (w 0xe5401382830a0e 0xf344b440278736 0x4f438681d7004e 0x101437782dd0e4e)) (q (w 0xd439489cd0e5a 0x974123894e8507 0x235439a42cf84c6 0x3e4560828305bb) (w 0xa0e1c08aba81f3 0xc6e05d80f90dd1 0x10e211dc05b0475 0x186c32b88b9073e))) (q (q (w 0xd140eb823b135a 0xe7e3df80fa8477 0x132c238c4291431 0x199c3fb831a8997) (w 0x16ae1fa818c8637 0x249421084a50319 0x1bbc29887ed0a92 0xfbc2d545498e76)) (q (w 0x132c52e85490b57 0x1ca4560873b0aea 0x3e601a80f90636 0x10e42da833f0c19) (w 0xc6e353884905ee 0xbdc21c85b50631 0x132e07c86c48633 0x2afc2fa864b0635)))) (q (q (q (w 0x1aec20286bf0d62 0xcc455431b939a 0x152614b8051074e 0x6623d801f0031) (w 0x28441c89ad0aa9 0x10143e687e50a92 0x75c00c834508f6 0x19b446d89ce8a93)) (q (w 0x1b0c23d83450a92 0x273435d831b0d5a 0x3e426586c90d86 0x1ab40eb89688637) (w 0x1aac013813d079a 0xc6c35a89cd0d76 0x273435d84050d86 0x1b2401a86b70996))) (q (q (w 0x9e26588d501f2 0x3e61a281d713ed 0x9e26587f7004d 0x110218dc22113d5) (w 0x11cc19c8abb0666 0x3fc025803d059a 0xe6c13b80e302c6 0xb3409286a2859b)) (q (w 0x96c2fc8873053e 0x1d540b18219048a 0x11ec1cd82770d66 0xa343d7871d03ae) (w 0x141c1c183810636 0xfcc1ca839b0a16 0x12212dc0270f2e 0x58c239800f066a))))) (q (q (q (q (w 0xab413e806301c6 0xe0438387670d1e 0x96c33d89770a0e 0x279a024c797004e) (w 0x4c178827304de 0x1c141b1800f0012 0x160c1f984470dda 0x9c024812104b7)) (q (w 0x9f6190866a8093 0x9c2d280490f2d 0x273401a87790093 0x12601a80490ede) (w 0x126414089d91089 0xb361c08392853f 0x227218dc4c508e1 0x20f4165436389fe))) (q (q (w 0x11ce19984f088e3 0x9ca262c429098d 0x11dc3b042f185e2 0x1b72263c79f0eca) (w 0x131412844a18942 0x77c01142519356 0xf7c21d44c5830e 0x9822a4c3410997)) (q (w 0x16455c41c98392 0x72612481c88aab 0x8e04c81a50045 0xc8a04cc1df0329) (w 0x1bba191c4fb09ee 0x87453c44fb92da 0x132e1a184ca8cd7 0x1a3e3f287cd1271)))) (q (q (q (w 0x98a262c0850989 0x6d415046dd839e 0x6d627b87c70aae 0x11522abc5910c05) (w 0xddc42d44558a0e 0x1c3e10e85ba8c07 0x20ba1f4c3df07d1 0xf4e21c843507a6)) (q (w 0x55a389c4af0fe9 0x6e16582c50036 0x1c6e05f80af0b41 0x21623cfc00904e5) (w 0x23023dfc12d0266 0xf416a47c7852a 0x3bc10c47ed85be 0x34c14e83a68feb))) (q (q (w 0x5561be81549013 0x12bc32c87e514e9 0x1ea60ec87a89023 0x1f223fac1630fe9) (w 0x2096069804d053a 0x1cca41cc2471041 0x73c4a78a5303d2 0x19ae383866a8e67)) (q (w 0x704234832f09a1 0x15c42818a3f076a 0x159c28844d18ade 0x212a2b8c7d7042e) (w 0xdfc1d647d786fe 0x9141fe855c907b 0x246a244c2170912 0x1f4c29a484b8982))))))) (q (q (q (q (q (q (w 0xec243ac4d90cde 0x135450e48b981e6 0x23060c382e506be 0x1e663cc85850f61) (w 0x231620883eb0881 0xcae20c832b0881 0x65246bc47b143d 0x45c500823503c6)) (q (w 0xd5c4748aa3010e 0x109415c4235824a 0x1c141ba48db8762 0xfb446882e905da) (w 0xf2c08989d68e0b 0x1c12089c3ed0886 0x1e221e5c7790702 0x10fc1e580350226))) (q (q (w 0x44e1f684430246 0x44a1e5c90909b5 0x4cc28641138a1e 0x11c10c43ed8262) (w 0x1ca401a872a8e0b 0x13c619784f091c3 0x1dd2474c94904e5 0x1e223bac785006a)) (q (w 0x3c15c4785806a 0x10340894909864a 0x246e02d894c8227 0x12d620384b50ab9) (w 0x9ba2aec4751465 0x28f207ac0f501da 0x11c5354925839e 0x142c4d8493994ca)))) (q (q (q (w 0x72c0e6834c929b 0x9c413983ac8397 0xc843318496839b 0x125e4aa85f4869b) (w 0x24c429b851b1035 0x75c41b495587c2 0x27662bd88b092db 0x1eea4f3c3fd12e5)) (q (w 0x11ba4fbc37b0812 0xaa4500c12f0266 0x169438346f98df2 0x28760eb861e9433) (w 0xfb2355ca190d55 0x3450743ed86fe 0x177a507c133025e 0x148c1f645df85fe))) (q (q (w 0x4cc096845087db 0x39c46d8a2a9433 0xc9415c48db86fe 0x4cc09687209467) (w 0x287e5448a1e8e43 0x28f622887210955 0x3400880070ea9 0x88c50e8a1e94bb)) (q (w 0x4423a80f31076 0x24d241dc00d000e 0xff4202870b0aea 0x4cc0968452926b) (w 0xfb43a882e5051e 0xafc26b870b0aea 0x1c1c49a864907fa 0xfb600680070022))))) (q (q (q (q (w 0x19541f684af1075 0x1c38389350c92 0x11b21f6c00d0022 0x121a3a8c133025e) (w 0xfb43a88a010fee 0xfb6383818f09ae 0xd141f6886f0871 0x22941f086cc87db)) (q (w 0xfb61f6870910de 0x91409781311289 0x90e12184fa8ea3 0x64c0c486ef043e) (w 0x1bac1118a6889f7 0x297412286ab0476 0x1d44324483b87da 0x3400880071076))) (q (q (w 0x62451e43ed87da 0x135c099c133025a 0x1bc44a5827a8ea3 0x1f8422f427b8dfe) (w 0x1cc0f246f188c2 0x29720f2c1791542 0x6240f246ff90ce 0x63e0c7812f025a)) (q (w 0x19f20f2c0270df1 0x71c0ed817700e6 0x4b400680070022 0x1bd40eb86eb025e) (w 0x1bfc0f2407387da 0x5de07b83ed0dea 0x9ea0edc7f714b9 0x117c2308343006e)))) (q (q (q (w 0x12bc27a8a2109ba 0x1c2c3ab84b50fb2 0x5dc32a83ed03b6 0x17d43f286590ea2) (w 0x1cc13085fb0ce6 0xde00680070022 0x87c33c80bb0d99 0x4401b824514d2)) (q (w 0x1aac52e800d000e 0x2974111818e806f 0x1ce26b83ed0dea 0x11dc37e81770265) (w 0x1c00880730c3e 0xdc26b86ab001a 0x11b44d98486806f 0x624121407391da))) (q (q (w 0x14a42b541338326 0x1bec4e6875082ef 0xfac2214037806e 0x1c01b87548313) (w 0x278201bc00d0022 0x9c445c418f81e6 0x16720c9c03704e6 0x134a0edc0b10182)) (q (w 0x796237846b0382 0x9bc13a84d71101 0x9cc13783968487 0x1dd4121427b806e) (w 0xb9c177819304f6 0x22a121c03705d6 0x2202045c4190242 0x4a213dc2d5109a)))))) (q (q (q (q (q (w 0x16742e585d102fe 0xcc00e80d10b22 0x16c467817101f6 0x19220bfc1d708f6) (w 0x1652071c0d901c6 0x1fbc46c43ed815e 0x1f4c06e44b58a76 0x17640b840dd904e)) (q (w 0x16561ee843a8b23 0x212a1cfc05b073d 0x1ecc3db45cb855e 0x187e45686c88bb3) (w 0x113a33ec28113b5 0x19f442246cd8936 0xd1c29c881c8cfb 0x1edc2d2861e8a73))) (q (q (w 0x100c19d85ae8c3f 0xdfc01583968dd7 0x176630f85d88deb 0xec41dc832d1575) (w 0xeb230fc37f12e2 0xeca37cc46b0666 0x2a7a37dc32f0666 0xbd40ab46fd87e2)) (q (w 0x103620689d68dff 0x114a3a8c41f1575 0x1d5e14088450a0e 0x223bac13d0e19) (w 0x23a2155c2ab0546 0x1be41948043014e 0x112c47681e50df6 0x1bbc021c2a91322)))) (q (q (q (w 0x1dd23d9c73709ae 0x1cb43d9872f08ee 0x1cdc28787f70b02 0xc0c0c647b391c2) (w 0x26da193c3b9064e 0xbb40bb47e1850e 0x39406d867882ef 0x1d3e02c874e8cf3)) (q (w 0x26023f7c7f70e71 0xa44480483b83ae 0x19643f283b30fb2 0x98412f85f507fa) (w 0x259428f88ea84bf 0x180630586010bc6 0x1bc4224833d0699 0xd0c19f848d0c02))) (q (q (w 0x1f9433989cf09b2 0x1c8c2fa85fb0cb2 0x59c3d980350e62 0xe3446a873503ae) (w 0x1fbc39d87390e4e 0x97c123824904c6 0x1ecc39d872f0e22 0x1fbc079873503ae)) (q (w 0xe34470872711aa 0x1fbc37780430e72 0x1c9c1c688e111aa 0x1ce43a687750e72) (w 0x107c15583b08087 0x97e1bf88151086 0x22ec155c5071089 0x10c39487270e72))))) (q (q (q (q (w 0x97e079825e8087 0x1fbc39d81b305b9 0x9a16ec0430e72 0x1ce416e872f044a) (w 0x3ac0e642dd8a2a 0x11c20e6c97101e2 0x210c1d680cf0522 0x1d2c43c433d86fe)) (q (w 0xd1419e83fd073e 0x10c02d873508f6 0x1cac09e870d06fe 0x22bc39488d505ba) (w 0x1f5c33c433d8e72 0xb74395833d0d5e 0x16ac3a88392867b 0xdfc19e8843135e))) (q (q (w 0xb7616e872b0e72 0x20ea19ec8d50e71 0xcf439a8711068a 0x4f4386872f08f2) (w 0xf6c02187ef0e76 0xcf636882dd0e52 0xd140eb899d1301 0xcf446a873508f6)) (q (w 0x1b4416e872907b6 0x4f438680430e72 0x10c546872c8087 0xb7621287508087) (w 0xef430f80a50a19 0x112c1bf8395072e 0x2aec24d863c867b 0xcf6002833c869b)))) (q (q (q (w 0xe7e5328939056d 0x1f2a1b8c7df06e1 0x10f439645ab8fb6 0xc942d5443d8e6e) (w 0x26cc39d43298652 0xf34437843a8b57 0xef42b782450672 0x275a1dec327087a)) (q (w 0x2002300c32701e6 0x10dc32687d3079a 0xce4300872b080a 0xef439d843d079a) (w 0xc0c1fc87370086 0x10c21e842d0a62 0x207434e43bd8e6e 0x10ec32b85ff06da))) (q (q (w 0xdb621e8339079a 0x1c341b688d90e69 0x10ec32b85ff027a 0x1cdc21e8339079a) (w 0xdc6181837086db 0xefc08e80950231 0x9143ef818d06e6 0x15e439d84050f86)) (q (w 0xc9c49480cf06e2 0xef421685310606 0x192c3f286570b92 0x10f419c83cd0876) (w 0x1dd439387370086 0x1aba04ac73706da 0x1cdc04a836d8b4a 0xdc62838880812b)))))))) (q (q (q (q (q (q (q (w 0xfda1b9c8450502 0x14c421e842d1486 0x1cac39b83270086 0x1f9452a4095812a) (w 0x1532193c4af0cb2 0x6321dec54f09c2 0x1cda1dfc41f084a 0x218a1fbc5310086)) (q (w 0x25f200fc391003e 0x74094441f80da 0x4a615a83b0803b 0x10f60f980ed0429) (w 0x7e1bc83ff003d 0x12e43dd8a490c41 0x162c287454d880a 0x210c07582708c03))) (q (q (w 0xefc377883d1376 0xdfc4d88397051a 0xb2c37f82c881d7 0xb2e2bb849e8593) (w 0x15bc4fa81c310f5 0xac21dfc5770a46 0x146440540f181e2 0x70e0e184d28563)) (q (w 0x1a3a1f6c0bf07d9 0x1a1435c449f880a 0xa4423289448c17 0x3cc1d783b30a16) (w 0x187e156897e88cb 0x83412781c308d9 0x70e0f5823d0402 0x7ac100820f0b45)))) (q (q (q (w 0xadc48c81c28b47 0x86419782310026 0x2c0f5844b08de 0xe0c281818b0022) (w 0x70e1c480a7070e 0x7ac118820d0401 0x12ac4d080128463 0x114c2288309051e)) (q (w 0x8f43e0823f03fa 0x140c0c580050896 0xe2405383870706 0x8c40e1846c847b) (w 0xada0e1c44b047a 0x121c07680131232 0x11bc2368219065e 0x229c11b852d0016))) (q (q (w 0x112c0f581c30a1a 0x168c0c581910022 0x70c28682390466 0x8120e1c1eb0896) (w 0x69e0a38451034e 0x69c0ca80e904a5 0x7ac22580110386 0x6541c589148387)) (q (w 0xadc24e82ed040a 0xc0a58a6d08a2 0xef4183844e8463 0x134c44384990a4e) (w 0x11b402282b304a6 0x7ac30f816308de 0x192211cc44b140a 0x70c11c8625006a))))) (q (q (q (q (w 0xdc50187028473 0x10143f9423d825a 0x1edc3c487790f2e 0x8f611e87088567) (w 0x23f426782b708dd 0x29b4102888702c2 0x112c11c80030296 0x8f43da823983d6)) (q (w 0x8fc0ca423d8566 0xa2c0d382050956 0x52c118845308a2 0x23f4097816304e2) (w 0x7ac225846d08d6 0x221c52f42318386 0x148c266824f0152 0x112c5028239142a))) (q (q (w 0xa3a11cc23103d6 0x11440a5893d0c3e 0xe2c17484ab1102 0x7ac22588a70a1a) (w 0x8c425f82390386 0x7ac22581a68567 0x1384271843e860f 0xeec174828f089e)) (q (w 0x8dc286838b0782 0x121c10f8219047a 0x58c23788f3008a 0x70c0f5844b0c3e) (w 0x1d521dec231095a 0x113c25fc4e11162 0xbac13781e5099b 0x70c22583bd04e2)))) (q (q (q (w 0xc1c15981950462 0xf041dd843e877b 0x1384271850d0012 0x8f425582330982) (w 0x114410f828b040a 0xef40a5884f08a6 0x7ac22581950566 0xc1c11c8231095a)) (q (w 0x9c453682b68473 0x133c129846f008a 0x7ac225823902c2 0x1c1a11cc2310386) (w 0x114411ec4e11162 0x8e409680370e06 0x283a118c44b0462 0x1b3400742398f7e))) (q (q (w 0x8dc28683811576 0x11a415b80450432 0x25444c2819503d6 0x130411882390896) (w 0x58c0a58754846f 0x114c215826e8567 0x138445882b28777 0x8dc23781630776)) (q (w 0x8c411c844b0386 0x58c1dd893d089e 0x70c225823708de 0xeea11bc2310472) (w 0x11ac0b182710296 0x8e40e1844b08da 0x90c31442b38462 0xf061dd814b077b)))))) (q (q (q (q (q (w 0x86424381a7049d 0x58c237804504a6 0x70c0f5844b0782 0x69e15982310472) (w 0x187c53682810999 0x8c415981a7046e 0x11aa0d3c1c30896 0x24f4138844f097e)) (q (w 0x70c1dd83c10296 0x8f423642318896 0x4bc01b87031432 0x25fa118c44b0462) (w 0x13042554237856a 0x8142288009047e 0x112c137893d0516 0x64c25f86288473))) (q (q (w 0x8e4229844f0296 0x584183819510c2 0x7ac237846b1402 0x112c0d382370386) (w 0x130c2a084aa8327 0xe140ca850d02c2 0xa2c102800910c2 0x9c40a5845308a2)) (q (w 0x8dc0e181eb060e 0x69c0c982af0896 0x4b439089be82c3 0x64c1548161000e) (w 0x112c0d382370462 0xde01b870282c3 0x28d20c9c3850ac1 0x90410241a78bd6)))) (q (q (q (w 0xbb426941c3828e 0xd435c42318916 0xd438b42398d6e 0x15a410c423d8e2a) (w 0x2aec227423f8a1a 0x94e55881948483 0xace4e3881f0282 0xc1e4e389a70c79)) (q (w 0x58c112857111e5 0x2abc3bc4385808a 0x112c1208161070a 0x94c1de800f0952) (w 0x1140b18037103e 0x1e143bc4253877a 0xc1e0b08306870b 0x1adc3b7823b0eed))) (q (q (w 0x1d3a1ddc7150eb6 0x1a7423d83d9068a 0x1cd4393870d0e5a 0xf6429c442b8e72) (w 0x1ab435a86c70d32 0xeec21580c30d82 0x1cac06186b88777 0x67404b83bb0eda)) (q (w 0x8b428789b30aea 0xc0413b81610896 0xc1c3fd830b0612 0xab415a800f02c6) (w 0xef40208045007a 0x12a431e419d84a6 0x2aec4a68219049e 0x3c0b18037033a))))) (q (q (q (q (w 0xaca0cec3bd008a 0x5040ad422d9576 0x8fc18481f108a2 0xe2c39f844b0566) (w 0xad4022819d045a 0xef40078163006e 0x6761c0839682b7 0xb7a0ddc1f10375)) (q (w 0xbe4410422d86be 0x98c12e853b035a 0x165a11fc93f1262 0x1aa2129c0b91566) (w 0xbdc21a843907a2 0xfac1f8869e855b 0x38e07380e28567 0x2a8a15ac4151485))) (q (q (w 0x15dc40b43018246 0xc2e2118328860f 0x1f1a194c2af0df1 0x11fc13e43bb88f2) (w 0x108e23a881084fb 0x1baa039c44b00e5 0x106411a442b8526 0x7440c181ca846b)) (q (w 0x72e496823e8307 0x8420e8c5930d8d 0x16a430f8271014a 0x112c4f786d502be) (w 0x166406e40a5806e 0x1f4c13b838f0a76 0xe3e00483bc847f 0xede28d83b70a6d)))) (q (q (q (w 0x26e41d6835d0571 0x11a628182e5087e 0x62225fc91b1149 0x4f438f41898822) (w 0x1306186863c8823 0x238a261c7990a1d 0x9140a784230ba6 0x1e2c54b87c1042a)) (q (w 0x1ee442787a3056a 0x276410f81eb02c2 0x75c3b485a50d8e 0x233439c44118822) (w 0x169436384110847 0x13362ab82c88823 0x10443bd80bd0dcd 0x16ea208c5a50d8e))) (q (q (w 0x792267c1d1043e 0x104426144e3856e 0xba41c54411885a 0x141c4ed8881000a) (w 0x149e43380428987 0x169436388670845 0xe041f588d08a5b 0x172432b849e87d7)) (q (w 0x213c54b45418b7e 0x74410f81eb099e 0x1ed20e8c7b50b4a 0x169436344cf8a2a) (w 0x14a4210856e8aaf 0x168412583d28843 0x133a000c0010b2e 0x145c4ee424b843a))))))) (q (q (q (q (q (q (w 0x1cdc39d85330af2 0xff420282f90e6a 0x1a24179892b07ae 0xf4e3ff86330c9a) (w 0xe4417e82f5108d 0x23840e8837907a6 0x5a21e9c7290e56 0x6c413c805b003a)) (q (w 0x17342f2894f04c2 0x2acc53981db0c12 0x17fc2e485dd127e 0xe441e987230e62) (w 0x74449883790182 0x7639588e10e52 0x258439a84bf003d 0xb8c1d28a4d0e5e))) (q (q (w 0x100c1ff87370e76 0x195c17983fd080a 0x1c8c398801d0c82 0x74406080b107a6) (w 0x1ca4395837911c2 0x2acc46982f2803b 0x1a2c34485c9100a 0x1cc405880c1003a)) (q (w 0x1cac47081d10e46 0xb8a00ec3d30e52 0xbcc20183ff14e6 0x1ffc2e4864d1566) (w 0x7441e9801d0c6a 0x1c8c398872911c2 0x20bc2ca401d8e56 0x292c20183ff05c6)))) (q (q (q (w 0x2c61b48834803f 0xdca060c4051059 0x143c2c2898907e2 0x720d8c73707ee) (w 0x118200ec38d07b2 0x1c9a0a8c4b302a2 0x22242e1817f0362 0x75c13088370bf2)) (q (w 0x10c391813d0e1a 0x245c4e342618b56 0x28d40a7813511da 0x16c439888902de) (w 0x9e64c7872882df 0x9861d486af04c2 0xe460b785f904c5 0xe96204881b10e9))) (q (q (w 0xc8c204881b1151 0x11dc0eb8723063a 0x10c28c813d0e1a 0xf4e13082470492) (w 0xe9628c840b0749 0x124414e81db14a5 0xde41d2868d10e2 0xf4c39381b10e52)) (q (w 0x146412482470e22 0xea435787230e62 0x75c130804309ae 0x4f4386872f08ee) (w 0x11ec1c841db8b56 0x75c1d486af04c3 0x6c413c429d8e1a 0x76c1d4829d0e4e))))) (q (q (q (q (w 0x26d439a41b1827a 0x78c04c41b18362 0x1cac07582788133 0x9ea0d8c3a90362) (w 0x1ea20edc3ad0a0e 0x22bc39442798bae 0x1cd2075c36d01d6 0x169c39d89670f7a)) (q (w 0x6c439680eb0e56 0xddc1cb429d80b6 0x3ac00e8729053a 0xa760d8872d0086) (w 0x18f40bf84e10e69 0x195c2e485dd1322 0x1bdc14a82c10876 0x9dc391850f053a))) (q (q (w 0x6c439680eb0e56 0x1cb4021883f057e 0xb340c6417f8362 0x1a7404a832506c2) (w 0x12c02b82df05b6 0x10c075801d0e52 0x276a0c6c1b10e5a 0xb7c1cb850710ca)) (q (w 0x1ca40b38989012a 0x1cb402180eb003a 0x5fc393829d8362 0x186a0bfc77504ee) (w 0x75c23d8947135a 0xd140bf813d0e1a 0x5fe39a81b10e5a 0x7414e82810e51)))) (q (q (q (w 0x3ac0d8872d0086 0x5fe3ba817f0e4e 0x3060e488190181 0x17d42fe8805093d) (w 0x153409c8924853b 0x11e443c83411042 0x22741bd84051012 0x4e442287268273)) (q (w 0x1c8c398889d06ee 0x1f0c12387cd0182 0x12b44c8872f148e 0x1464395840512e6) (w 0x5fc4b3873b0fca 0x4f4386801d0e52 0x6c4396804301d6 0x272404a89888183))) (q (q (w 0x264406082910dee 0x10143f28973095a 0x1ca40bf89670e76 0x10c09e870d003a) (w 0x3ac39581b10e5a 0x192c4b586d0812b 0x259c39d8405012a 0x6c4396804302fe)) (q (w 0x63204ac0eb0e56 0x25402d87270502 0x4f4386801d0e52 0x3ac0d8872d0086) (w 0x277c32b401d86da 0x194a04ac43b0087 0x13dc44740c187c2 0x5bc33840eb8c9a)))))) (q (q (q (q (q (w 0xd144c884ad139e 0x21e209cc47b03ae 0x18c20bfc33b0526 0x228a0c6c3ff06f6) (w 0x13420d8c195114e 0xcec21c429381e6 0x10c417c8532857f 0xf742f142c187ba)) (q (w 0x6a60d4890c859b 0x290200ec01d0e6d 0xbec45942f98662 0xd8625788c68677) (w 0xc7c41084b71169 0x721b6c7c30ab2 0x2a0c475437782c2 0x4a6072812886f7))) (q (q (w 0x275a1c8c1d10ef5 0xa9c16a43a5883a 0xf4e4cd88bc8753 0x1b6a1ebc42513fd) (w 0xe410b43f78192 0xf2c131441d8076 0x21b41b181f68797 0x282c34b86930b5a)) (q (w 0x1b1c0b0842286c7 0x169435b44238b4a 0x1ae44f381cc884b 0x221406e86911416) (w 0x4b40b0801d0d92 0x112c228802b026a 0x10e418988b4839b 0x1f4c40287ab0a6a)))) (q (q (q (w 0x1a5413483d107ba 0x10141b186830d22 0x122a134c5191416 0xe1c4cb83af0786) (w 0x8dc07a893d03e6 0x7342ec82690d0a 0x4d4015818b032e 0x113c22881ff025a)) (q (w 0x4f42d2850f09c2 0x7426b8a110846 0x112c0b584ad02c2 0x289431b876c81eb) (w 0x73609c8716825b 0x187c11b875d0f0e 0xa3426042698896 0xc4e225885d112e))) (q (q (w 0x1d6c154828503b5 0x23642fd867311ae 0x1c543bb876d03ae 0x4b413483bd0626) (w 0x157c2b2813d095a 0x143c2c5844b02d6 0x74061842d01ea 0x68c0d8412d82c2)) (q (w 0xa144cc84c30c7a 0x1c543bb81390eb6 0x4f401b844b0626 0x3d4287858b103e) (w 0x58400e80c3085a 0x16820edc12d073a 0x7c1de809f017e 0x170c402861f1566))))) (q (q (q (q (w 0x4e42fc85fd0eb6 0x1dcc38a877711b2 0x74061844b0e82 0x25bc08e43af82c2) (w 0x262c020804502b6 0x76c1d78637077a 0x159c2b2813d025a 0x2d4225816b0abe)) (q (w 0x10b407a850f0b16 0x9a411d8768825b 0x3d43d8844b0c3e 0xc4c1de41db8e3e) (w 0x9ea134c44b0c6e 0xe4213dc2a9050a 0x4f409681db04d2 0x162c225816b0abe))) (q (q (w 0x4b621680f50a1e 0x18ba0edc44b04f5 0x1ad446b866f047e 0x8fe35b83d903ae) (w 0x76c26181490361 0x58422582851332 0x52640f813d006e 0xe24261827f0cd1)) (q (w 0xef40f98a250aa2 0x12b4134823f0292 0x157c2b28161003a 0x162c05a844b02d6) (w 0x3d4361842d0a1e 0x169409686ad0d8e 0x21cc1624149827a 0x235c0ce867104ee)))) (q (q (q (w 0xa440ad834508f6 0x187c4c586b5047e 0x75c0a4800b0006 0x4b436186c70d5a) (w 0x1694287858b016a 0x10b40b0801d027a 0x3d4225816b095a 0x14a41c4899681eb)) (q (w 0x534053862c825b 0x271c254824f0362 0x4b4009827f0c7a 0x58422580b5103e) (w 0x12ac0ff40a783e6 0x4b640f81b0816b 0x12b416f83390795 0x18f4246844b02d6))) (q (q (w 0x944d4823d03ae 0x112c07a82851332 0x8e4061876c8293 0x23bc0b0801d004e) (w 0x187c07a8149077a 0x20ac05241498896 0x3d40a48223028a 0x51610786fa814b)) (q (w 0x14540b5846f03ca 0x82c4ea41498896 0x12943e280090326 0xabc243818703fe) (w 0x3d4225816b0292 0x52628a8161027a 0x8f411c81390eb9 0x4e43fb81488273)))))))))) (q (q (q (q (w 0x3d401380a5027a 0x58445740a582c2 0x169405286c30eee 0x4f40e6875c814b) (w 0x18dc42e83bc8273 0x61c0ff853d0a86 0x8dc1bf832909a6 0x112c0b0813d0a1e)) (q (w 0x1ae409c87868293 0x4e60b080f5004e 0x22ec09c87f70291 0x112c0b580a50b4a) (w 0x29607a88d501ea 0x24f40f98387132d 0x162a07ac44b046e 0x187c28782690abe))) (q (q (w 0xc27141398896 0x22040d1814d05ca 0x526225863d138e 0x14d423d816f0d0d) (w 0x13e42ea415b83ae 0x11ec0eb815b146a 0x29c43bb415b803a 0x56c061875a82d7)) (q (w 0x22a20adc01d0822 0x1b240eb816f8a32 0x26a4208816b02b6 0x68c0a686f5004a) (w 0x18f424689c7026a 0x1c520adc1610b4a 0x162c0ad86ad0186 0x1bd400e85a50a1e)))) (w 0x58431e81a3029a 0x15b938e 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,3925084980185476490404418471385677629258514436),(4,119860593524869),(7,119860593524871),(9,119860593524883),(10,1139532216055480348),(12,4169401049957609578501),(13,812186592599899358982828531782),(14,1474612),(15,1010265462141191375150966825026),(17,62871669742819887916654734),(19,1139537711398584407),(20,13221855373),(24,1324083581899038729),(26,16979255381),(27,1966243),(33,23690354729),(36,1139537711398125655),(57,9187559539626619551910),(68,8523413693230765957263),(69,123708950913159),(70,12147957893),(74,508960090381484073),(76,1085469776657268881),(77,62568921720526574835605640),(80,13195683086340),(82,16711999585),(83,77078208519423342958239876),(84,117661972979867),(88,1148550411231764633),(90,76171182090802696644034728),(96,563003285104361501),(99,31133049908314295937155076),(102,108211847831768195333365839),(107,3173137230899041058820),(110,1878069770264682532),(113,84122774044758),(117,194072191664211),(120,999917328870793351),(122,1126026914865651877),(124,508960090515644457),(137,1153060607929049303),(138,8043636198483594231950),(148,1040449725516685447),(149,1324114368627269638),(150,9408879933364702118050),(153,138550814466100),(156,623997044287616311915437531337),(158,2039977),(162,1076478522334584999),(164,5152356033651396655861239855349928),(166,810742502202318980),(168,108203030288100962167283753),(170,1540282755445891091),(171,1459212463857246212),(173,628949711471168440912710238376),(176,1892533),(178,1035923583082487942),(182,732917934022454233872657055752),(183,69827377856560),(187,9445881515601102094555),(191,31435650401716857226207240),(193,18611342099260499994968271632409772081),(194,4649056922773817245740),(196,1153045214363558048),(198,436899747497435206),(199,140202162405542),(201,1139534965237276850),(202,102266259734690),(204,89464532510089730620424200),(206,14698586308),(208,101167217918125),(211,97020134275630486685777945),(212,15905955972),(213,13577312602188096593959),(215,1720550988039798831),(216,9408857406568056324258),(217,4685981958111478079561),(218,945896811412502722554310058062),(221,105015374389413),(225,139100369076397),(226,68623971425745345577507974570825662468),(228,175930383654953),(229,940931148534558578333876600898),(232,16912449621),(242,9372026980363782439110),(246,1139511872942579848),(255,1062973768954380456),(269,12416524340),(275,101715093651496),(276,140754199945369),(278,1085480223628624008),(279,15975429841075831193626),(280,76776087835077566113726638),(282,596755108650588329170550530184),(283,127008761372807),(285,4169401057655868694553),(288,1062973771504853198),(289,80273342496881),(293,138550613057660),(294,12819202210),(295,140200551743650),(296,9445881516149313994914),(297,983009019209995691254937231378),(300,1148555359436914863),(301,1139543211977121952),(303,1139528917520556194),(304,8522904708947101687833),(306,80273342496835),(308,9298285045013355864198),(309,188022797295683),(311,887298196832829572),(312,896305396087570564),(313,950348591616016516),(314,124804368744580),(316,106691873013548586677510161),(318,33854018585804027250196524),(321,117112150016197),(327,954875284611965060),(329,9445881515600565166270),(334,1445725305884565583),(335,139104395894985),(336,13503521126143398363182),(341,15235457225),(342,58488567378209363114513462012817031212),(344,572025878663118877),(345,1117016417478811854),(346,15101255893),(347,963883583378350214),(348,1035941177416278150),(349,1035945575462789254),(350,1035945575865442438),(351,1585320401457242185),(352,114860939934234693262360653),(353,309516143240291881925116239910),(356,812186592599899355134134648836),(357,1148557009375371469),(358,973058653721318497156032217154),(359,1819630179841818665),(360,99136086532888357612363801),(366,122609976647877),(369,15053020595190753755202),(371,923326993851793540),(373,932334193106534532),(375,986377388634980484),(376,65894242622850078675615876),(377,1585335794821480533),(379,193520556818509),(380,126457260597391),(384,1013423728363749521),(387,1148557009375166637),(389,1153061706769506511),(391,138554573168781),(393,1135039062996590725),(395,1117012568382750917),(396,8032705751221024315005589015511069),(397,1148557009912471759),(398,38387564205347329960124464),(400,1842030525603495980),(401,4685981958111276752969),(403,124826276857169123924820030),(405,8302025738899525206166),(413,1711436586065436741),(414,8523382168584002486419),(422,8892371094902989766861),(423,2271892347914856037619194541916176),(432,314470925970277394524391735344),(433,314474552969070140199497277476),(438,4259615217133407014786686021479049996014141484),(440,1135039061654339780),(441,1135039061788557513),(443,1892404),(445,945894393560867997995703713862),(450,139104865665236),(453,981902380739747986),(455,8855419053362740609158),(463,9408924972110023606472),(466,140202431144086),(468,936862535437025415),(475,208915598663771),(477,99135717629532080812924953),(478,131951194325124),(479,9408979020803647176866),(480,72543888064565304504762502),(482,628941247698974383220416757902),(483,124807321944214),(485,508967238280806448),(487,140204377022617),(489,7933059321782179635334),(491,118211594543302),(500,168797668231353643618377823241895483064324),(501,123709756711113),(502,1769950940997296134),(507,117653516230709),(509,1585320401457192977),(518,123709756727446),(523,9445881516150522241214),(526,104465953792135),(527,7785431311701242953865),(528,140754602909886),(530,136903425425432),(533,436896997912944662),(537,279805582297442758076450619465),(542,118209849376915),(546,1153061707440586897),(554,129756533653668),(562,108207052178256419049242727),(563,1121523314164293758),(564,633901168695811224612172914893),(568,31435023117833409453539336),(569,77380144848951916751347888),(577,210015244607582),(578,123709488275609),(579,1144046262788087982),(580,115460348701902382260281454),(581,1144052860663316666),(586,1639371844329504812),(587,1445725307562344510),(592,77380587593326032837787810),(597,1135039063399170220),(602,563012083076792361),(606,76171182140342292813521032),(610,8892267504412428337297),(611,1080990367828746281),(613,1585329197751574557),(614,54500457405776322641773450942004379652),(617,1144046262788145326),(618,1144045712428351662),(632,77380144848943670346965168),(637,138555176542260),(649,140204444491960),(659,16711122996),(662,16913473660),(663,7748194942240954539450896461873196),(668,436899746289098769),(671,140204511707358),(672,1265581320789745743),(676,1585320400316342301),(682,10920940906132227260433),(683,138555176222744),(685,139104932053020),(686,99136086636478846428848196),(689,1157563659545428159),(693,77380661420845722727334094),(712,31433842382078812268707848),(715,1787965337157812228),(717,33853944816841031409844268),(718,1823994134176776196),(719,3318039),(722,2039961),(727,3579091736498750930966),(728,3481873),(729,3547409),(730,1585336894333083677),(732,3252503),(733,12349513878),(734,226505905651792),(737,3449113),(739,3514649),(740,3547417),(741,132506655056079),(743,3252519),(748,2080894),(750,3547433),(751,2211045119104011747347490360803356),(752,1783483730447679532),(753,14499618272979467206722),(754,1819512527466643500),(755,14765711573),(758,4612235508163019161636),(759,2150190453584585897409895756611588),(760,63473212927221098099327446318045315116),(761,999917329072046230),(767,3547457),(768,1144052860529279200),(769,120960574333011),(770,11990861078954968186946),(771,3318085),(773,117657945423925),(774,14942340130748496445506),(775,2576128491667288936085707345477676),(778,3121495),(779,3481929),(780,2695465),(782,80273342496875),(784,14610298737421724516418),(785,900800198816596040),(786,954843394345042004),(787,1134987379439861884),(789,106397573658627413568462856),(792,3579091739247999860806),(797,1544804499565822014),(798,15839584452),(799,3514711),(801,108099036648620036),(802,1071983720075550921),(804,963850593599782998),(810,1035908187637710950),(812,3383655),(813,115758705980227952252215369),(814,118211795796118),(816,210015244632123),(819,16643432473),(821,16644481177),(825,3481969),(826,1008886589873487968),(829,139103322153170),(830,959377233629479044),(831,1711484969543827581),(833,572025878663102551),(845,1085491219550249096),(847,136354073264332),(848,131951059410985),(853,1335320),(856,548888),(857,136349710737540),(869,1040449724912705683),(870,132506319429828),(878,21475205161),(886,1153045214430617760),(889,9408668237791386419350),(890,118211795525765),(893,131406069620886),(894,9445818456958840709280),(896,423386198627786759),(898,896320791397974151),(903,12147957910),(905,14093884491596093415511),(909,1842008535035224070),(914,990909026882601092),(921,122106193731482969719513124),(929,10957874945921974403120),(931,279807093712985176152765308945),(938,136349240836228),(939,14295834788),(969,1008926177124515936),(974,69517404073944176476626992),(975,65894242622850079749456006),(980,89464680084040120937947153),(981,25503432811),(982,139654687866904),(989,12618036868861838114889),(991,14295834787),(992,104465954152598),(993,1720444885033271358),(996,3468379737509561810952),(998,3383639),(999,2810185),(1000,255044061059611549399232200712),(1001,3416445),(1002,563012082338472009),(1003,14430150789),(1006,1153060609606951132),(1007,138553499295951),(1008,15101239501),(1009,122060220809369),(1010,3383679),(1011,117112082866309),(1012,14631198875),(1013,1148557009912430812),(1014,114362699776135),(1016,124809201172684),(1018,127006345150599),(1019,17114833145),(1020,12654934865557425012774),(1021,140200081932438),(1022,140200082030742),(1024,208915733127260),(1025,139104396001476),(1026,3514721),(1027,2892097),(1029,563017030140936221),(1030,1040449725517078678),(1031,1139547609150259284),(1033,124826276812127629019258942),(1036,3137857),(1037,309519165997544756919495245870),(1038,21475172369),(1039,17114652847),(1040,262470492037476332793191841836),(1041,140202162667673),(1042,3800452665380647936007),(1043,3416373),(1044,29140413972516),(1045,140204713124024),(1048,1139543212849635536),(1049,116010826121366),(1050,1148550411231821977),(1051,4686036006804967112752),(1052,2576128490155799620174094440710188),(1056,1711437685778554909),(1057,122060220833942),(1058,14295908553),(1059,563009333559525456),(1060,1819630179841876074),(1061,132506654990534),(1063,101167217918085),(1064,554660008236449400930075508872),(1065,3375166),(1066,572025877857550365),(1067,123151745196057),(1068,124259109773476),(1069,120960574963845),(1070,14765695109),(1071,117111948648584),(1075,2039989),(1076,14295793811),(1077,16912982191),(1078,3449175),(1081,3449161),(1083,31435650392705809278091272),(1084,31435650401713008532832264),(1086,16711590052),(1087,262474421489161483201370275844),(1088,1135039062660972740),(1089,138003139313814),(1091,1139514621721690274),(1092,3449129),(1093,279808000370424893023302664236),(1094,7261734054629726982670368962789446),(1096,563017030140936284),(1097,563017030140919888),(1098,4868370109736605151514842136494226),(1100,29059702832),(1101,12349513892),(1102,12618144956902162448454),(1103,17181909145),(1104,53332622934078),(1107,1148555905367113890),(1108,68727664902192),(1109,34155733401264832295256072),(1110,139646432878617),(1112,17181909173),(1114,277331515939624790701357154348),(1115,136901815607460),(1119,140204444106905),(1120,76775681912113108325081253),(1121,68727060791341),(1122,1013430326977495200),(1123,34156213156237184156172336),(1124,34156139369260889183748144),(1125,140203706245310),(1127,89464347903039054343880729),(1128,120960574963913),(1130,16980582641),(1131,111225344864155832655675433),(1132,21475762217),(1133,8486470664937689784454),(1134,2629913),(1135,1153061709319880894),(1138,116553870123033),(1139,13208364209916567248966),(1141,14093884496544566927454),(1142,15503769766),(1144,140754603163873),(1146,7674777890300112208007),(1147,136354408882380),(1148,124825428261900238379884582),(1149,279807698323500495343442247728),(1151,77078245453459833968918681),(1153,7748727289405614060789395989651518),(1154,1823994134915129350),(1155,8855473099851636269140),(1156,8486484173537817460935),(1157,38388006967746292936679472),(1159,99517547618454),(1160,4685981958111276548144),(1161,7748766889279188731739014729359454),(1164,132506319429833),(1166,117112082342021),(1167,1720444885033402430),(1168,9445881516150320627874),(1169,138004548583588),(1171,17181909161),(1172,1261048030589820950),(1175,118211393142934),(1176,208915598639163),(1177,136353871487108),(1179,120960709206212),(1181,21475876923),(1182,108312969494662),(1183,1711543788650594349),(1184,1040449725718405270),(1185,14094897809208564785231),(1186,118210252128422),(1188,114362699792517),(1191,1819512527466668073),(1193,1072113504565287500310502473736),(1194,7707625168553632337382072375427101),(1195,886432171444096440866301599782),(1196,1040449725382860936),(1197,1117025213370474697),(1198,89464348038143194538647559),(1199,1139534965237260435),(1201,122408425186410819356295234),(1203,17114800369),(1204,53332622934064),(1205,1585335794821480477),(1206,4686036006804967112745),(1207,14698586267),(1208,8523395679379461947524),(1209,1720444885033402462),(1210,1148554810150936802),(1211,139103322153156),(1212,1715924790651093072),(1213,4686035998008270110749),(1216,34156213156237184021954608),(1217,101165808427143),(1219,15839584420),(1220,14765695177),(1221,15503769735),(1222,12618036868861838041110),(1225,272378244514564324466885181462),(1226,118211795796103),(1227,137454457340082),(1231,1013431976714698897),(1233,140202162692249),(1234,9445746389467654258838),(1237,1153061708514320574),(1239,118211594543254),(1241,17114800353),(1242,16712081633),(1246,139104396001444),(1248,118211594215559),(1249,12618036865012607426579),(1250,14295834771),(1251,15503753380),(1253,1135039063399170237),(1254,16980582625),(1255,13577312605488242360361),(1256,139103322169557),(1257,120960709206217),(1258,14698602646),(1264,140199679279254),(1265,140204713058524),(1266,140204712902767),(1268,1117016417277452433),(1269,15101001881),(1270,1482921),(1272,1878069770600489028),(1273,1013429776953188487),(1275,12618144960200965808201),(1276,21475762193),(1277,34155991763780352061521928),(1278,108202919607636519910301769),(1279,122060220809414),(1281,139104396042404),(1283,14430150857),(1284,115457101809203891151839319),(1286,1585320401322975249),(1289,1139548160853287132),(1291,10201243701),(1293,124809335447748),(1297,262470492037476332790507159556),(1299,14227513369),(1300,14161494171),(1301,122060220833945),(1302,9408965508355497230498),(1303,968375086901149849),(1304,2292174757820739162940198124306436),(1305,1035942826683719814),(1307,1387137825644060713),(1308,886468435344661454830715985993),(1309,314474552969101674194794111049),(1311,138001461330070),(1314,169328750534692),(1315,14093884496543895789647),(1318,15089828501747556081668),(1319,208915598770235),(1320,2621631),(1321,1819524075560099884),(1323,13208422760010325221414),(1324,136354543165644),(1325,1711436584052203597),(1328,14093884491595489198127),(1329,7305658333200229924999),(1331,77078245372382394145046678),(1334,124258304303237),(1335,18858516521),(1339,1540300898059345987),(1341,16644235396),(1342,16644243541),(1343,8191286718314249896081),(1344,140204377366732),(1346,136345952165973),(1347,226505905635408),(1349,76171182090807096301387908),(1351,132504910110884),(1352,8486466154740724072582),(1353,16643694645),(1354,7342632901535245418628),(1356,1585329197751697425),(1357,9150670551779823460556),(1358,9445818464105330507949),(1362,1139547059999383758),(1363,963883583378350223),(1364,1076464776895651990),(1365,1153061709319962828),(1366,1117019159009239113),(1369,1261055727171215367),(1370,1022608294704956338390071697430),(1371,1139547609150505044),(1373,119861063303365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610358,get4 s2610358 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610358 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dba089c5810225 0x44c0b5c6bb0186 0x742d284a50012 0x18f40d1814d0dea) (w 0x44e15789c702c2 0x119c28583ab0431 0x154c40f81b1049e 0xdc225811302b6)) (q (w 0x44e31e89c70346 0x14542b2820f0765 0x112c235846f0a1e 0x7940a2851482b7) (w 0x44c237846b02b6 0x61c05a41138896 0x64c206858a828b 0x64e145800882b7))) (q (q (w 0x62c245858102d5 0xe1c184850d03fe 0x2aec0c983bd051e 0x143c28a820902b6) (w 0x58400e85a5046e 0x11b432280f30226 0x112c23582af12ea 0x220c2af848682b7)) (q (w 0x11440ff80f5030e 0x3d628781610896 0x121a0b5c9d50f25 0x26cc05a81e5030e) (w 0x3d4184816b0b02 0x3cc0ad850f0df6 0x2940b0844b0226 0x1434054811c81eb)))) (q (q (q (w 0x834199833504d2 0x134c118898b0412 0x61c0c5848700e6 0x112c2c080b500e7) (w 0x2a628781610a2a 0x44e3bf80270b15 0x7fa054c3090151 0x44c2c080a900e6)) (q (w 0x169428a850f0896 0x9843af407382c2 0x75c061876f0272 0x15ec38c87950d76) (w 0x742d280730fee 0x512039c50f02c2 0x29c08984870b02 0xadc13f828504e2))) (q (q (w 0x83c476832f008a 0xdc0b0844b00e6 0x1ce28a850f0b4a 0xe2c16f812d0291) (w 0x220418982e9060a 0x9400280370896 0x58431e81a3029a 0x16043bf40a7938e)) (q (w 0xf240554027804e 0x9c40098389132e 0xdc13f8285054a 0xe2c0028a8a8153) (w 0x62c245850d04d2 0xadc17282ed016a 0x58c10782090152 0x1cc236846b12ea))))) (q (q (q (q (w 0x143c28a8027014e 0x3d40b0844b0b4a 0x215c35d4027814a 0x26d40b0801d0b4a) (w 0x9e09e80a5004e 0x1ea2039c9631091 0x94a052c1d90e86 0x19c12140a782aa)) (q (w 0x404083898301b2 0xab431589628153 0x97440c87c2816b 0x3d64da879a81b3) (w 0x24fa080c1ef0409 0x17042e387d30bfa 0x44e07283bc820f 0x25c208ec2290039))) (q (q (w 0xf4c00e41138226 0x44c06d8970825b 0x4e6070892e8227 0x153a0a2c4e70139) (w 0xfbc1c0899703f6 0x27cc3cf41498a4a 0xbc20aac35d06a2 0x3c1c7415b8012)) (q (w 0x3c0ad41618026 0x5ae2ff8a5082b7 0x5520c9c35d02c1 0xfac46882df0706) (w 0x8cc24541558502 0x9c20781768363 0x6e247801a82ef 0x29fa0e6c42914cd)))) (q (q (q (w 0xa8c09c41db8852 0x72e1db81ca8273 0x79624c8abb0c79 0x6320f7c8670039) (w 0x100c15f41fb87a2 0x146c1e8889083ff 0x82e40988528413 0x1082106c5791355)) (q (w 0x80c00e422984ae 0x8c63e0801c8407 0x72100c2010039 0x81400e421f843e) (w 0x81e103801c840b 0x7210ec21d0039 0x7e400e41eb83d6 0x50e0a1801c83f3))) (q (q (w 0x720a3c1470039 0x7d40a6414b8296 0x7f60fe801c829b 0x72119c8b70039) (w 0x21f400e42398b76 0x8fe458801c847b 0x720d0c1a10039 0x213c00e4261910e)) (q (w 0x9ee4f6801c84d3 0x72145c89b0039 0x23400e428f921e 0x7b60f6801c811b) (w 0x72151c3cf0039 0x7d402442a994da 0xab6250801c8093 0x72157c66b0039)))))) (q (q (q (q (q (w 0x70c00e42b78782 0x92e125801c8387 0x7215fc70f0039 0x7d433e41018202) (w 0x760a4801c83eb 0x5263bc80270ee1 0x3a607780e90c91 0x2112039c5ff00e5)) (q (w 0xd440c940ef86e2 0xf415582b68327 0xaae43482d505be 0xb41cb830f08a9) (w 0xb1643487550296 0xbc61dc83030d3d 0xc261f089791081 0x29a118c21d0461))) (q (q (w 0x17d42fc87cd0b86 0x16d417b85f0814f 0x17242a087e50cae 0xc3e0e486dd0b7e) (w 0x1e82189c9e30f5d 0x2364189432986ee 0x25ac3da8435079a 0x172418786570f6e)) (q (w 0x1d4c3d380a704a6 0x13dc40540a7815a 0xf741e888b4861f 0x146429b8535148e) (w 0x165c17b86208627 0xd40e842f7817e 0xafe07382be83a3 0x2a420ccc1370331)))) (q (q (q (w 0x7d43ab8003004a 0xcce3b68281004e 0xb2219ac13d0e2d 0x167414c895d0c32) (w 0xd4602d84790c0e 0xd441678733034d 0x69e23c80bf015e 0x17dc3f287d30625)) (q (w 0xbfc24a43138bea 0x2d217fc5370a6a 0x1a1c3448873100a 0x24ec190866305fe) (w 0x4dc18981c9059e 0x11e428c805b034e 0x69e199875c816b 0x19fa17fc14308ad))) (q (q (w 0x222c52b4313826a 0x273a1a8c5ef0a36 0x95c46f4371895e 0x259c3c643878aea) (w 0xe2e2d287888713 0x9740e486dd1071 0x1efc20f885e871f 0xc940ad4391938a)) (q (w 0xa0422782db060a 0x1efc20f83810a0e 0x582182c391138a 0xfac1f889f311ea) (w 0xef403188d10502 0x18e18287e7138a 0x9020b0c3051089 0x9061fc87f10932))))) (q (q (q (q (w 0x904182c3811089 0xb54181836906a6 0x199c36243038502 0x58405d86c48723) (w 0x13aa1d7c6e50757 0x26d43ef84990afe 0x2a4415e82d3065e 0xc0c50383af004e)) (q (w 0x1a6c1fc42d38502 0x7d428380651232 0xc0ce8845053e 0xa041cd828105a6) (w 0x3c1a983a88007 0xe4c1b4824080cb 0xb9c175827305aa 0xa0443487bf04e2))) (q (q (w 0x1941af87ec833b 0xaa428387e680cb 0xa04032819c83eb 0xe182800303ea) (w 0x1961c1838102b5 0xb6401d80390431 0xee02287048073 0x9ec38e40398072)) (q (w 0x24c0888a9882b7 0x17ec2fe85b1100a 0x24e4fc834b03ae 0x2014088c4cb0001) (w 0x164405c85db01a6 0xddc3d0847702e2 0x1d4c1c68101026a 0x27c0eb86c50f4e)))) (q (q (q (w 0x2e455981108203 0x17e42fe85c3100a 0x17c3aa809f11b2 0x56c04986a300d2) (w 0x12c3d38753071a 0x1ebc0b086c50dca 0x1eda02fc3af0006 0x281c3c440699412)) (q (w 0x3ba02fc05f0127 0xc14087e112ee 0x202fc05f0f2e 0xa9c1624001815a) (w 0x64c16b83f30566 0x17c140800307d6 0xfac0c982aa81df 0x44600182810f7e))) (q (q (w 0x11402388330725 0xe0c15b40458502 0x1efc02283951436 0xa0416d80030502) (w 0x29ec3fe404580be 0x9a44b484050f6e 0x75c02283cd03d6 0x4443cb80030f5e)) (q (w 0xc3425e40478126 0x11c38e82ff03da 0x17c0018281008a 0xc344e58204808b) (w 0x24e2a38204808f 0xbfc42c8509008e 0x11e00182810286 0x1ebc04984b50f69))))))) (q (q (q (q (q (q (w 0x11c38e83cd0006 0x17440954093891a 0x24140b484db036e 0x16cc339809108ee) (w 0x15c0ec80a50bba 0x10ec35186570ca2 0xa9c16c833906aa 0x402048c753005e)) (q (w 0x1c741aa86a300ae 0x1e5c0b086c5008e 0x15e00187af01de 0x232402680531461) (w 0x1a8c04b81c70202 0x6343d084770e8e 0xb6414882a50662 0x24415b809f00ae))) (q (q (w 0x2a943c486e50352 0x7f422684ab140e 0x24c09a814b028e 0xc3d782810f7e) (w 0x1e9c0b086c50ea6 0x1e5c1e6804500be 0x1234023871d01de 0x7e442c404d861a)) (q (w 0x28b42c640538a12 0x1a8a02bc32d065e 0xce41aa843b04f2 0x2a942a5805705b2) (w 0x1ebc3cb8477079a 0x163c2b5806880af 0x1ea4351835505e2 0x195c32585dd0fca)))) (q (q (q (w 0x11dc1e683390876 0x1ed43d787970f42 0x17d419387b680d3 0xe41318245049e) (w 0xa443d087af057a 0x1a416c81d70fbe 0x281c23b878900ae 0x4d40a381fd0f42)) (q (w 0x113c22b85010896 0xa043df8053009a 0x58436280030f5e 0x1c74077804500be) (w 0x2b41294039808e 0x11e53787ae808b 0x2e455984cb0001 0xc02187ae8003))) (q (q (w 0x10c02380008087 0x5843628753071a 0xe44e987890f4e 0x1b9438e80030f5e) (w 0x40a188588003 0x601c82811436 0xe400081550f2d 0xeac000c05f0f7e)) (q (w 0x2acc38d40398dca 0x239c1d0401f803e 0x12c414d87cd0cb2 0x15f420b40438806) (w 0x1b3c05d81ee808f 0x1c72026c6ad0e3a 0x1362026c04d0b4a 0x14e0e981f70336))))) (q (q (q (q (w 0x242202bc24914c1 0x140c1d6843f08d2 0x166c18f866080bf 0x24f42284069916a) (w 0x24e18a81ca8123 0x27e3b3898d0f11 0x289c052ca170d6d 0x2fc2ce82ce81df)) (q (w 0xbb417483748203 0x1a6034852e8223 0x1b0a095c1e9045d 0xc8c3d041558366) (w 0x1320b4c7890f6e 0x1cc33b41438286 0x1ce0eb89cf118e 0xd143ae80c30665))) (q (q (w 0x1340eb84771302 0x1e1c257838b0d72 0x636013878111aa 0x11dc4638345034d) (w 0x13406184af03ae 0x9c3c0838b0d72 0x21cc16881a68337 0x273c039867105f6)) (q (w 0x634061819b085e 0x13423b87450f06 0x1e1c257838b0d72 0x1ce013878111aa) (w 0x260424683cd0fd5 0xd141c384ad0796 0x9c3c08477034e 0x23543c3804d03ae)))) (q (q (q (w 0x145410f80730f1a 0x1ae428a821f0186 0x27343bf40738716 0x29fa039c13d00e6) (w 0x5f4026413d823e 0x636285820082fb 0x1d520cdc0e7051d 0xec206dc0db01ca)) (q (w 0x394081803d031a 0x39601c8778807b 0x132081c4250ef1 0xf8429d406180c2) (w 0x5e60bc804c831b 0x6761fa83ef001d 0x98c12381cf0641 0x224a0d3c1c904ba))) (q (q (w 0x237449441a987c2 0x9340b641b784c6 0x7ac14581a1026a 0x1264048880282db) (w 0x1c1a048c275077a 0x72e13783bd136a 0x5d20e9c57d0a1d 0x5d6493822309d2)) (q (w 0x1aac061821f0405 0x24f4312826f0262 0x9bc09781748263 0x24f413a83bd08a2) (w 0x2d44b3870a825f 0x19d4132861d0486 0x9c32a86ab0396 0x9d41de89bd0c4e)))))) (q (q (q (q (q (w 0x1efc311838d127a 0x13ec097804d04de 0x9bc13a893d137a 0x4be3aa8131077a) (w 0x5da098c3690325 0x3cc07441758af6 0x5de172834c81d3 0x7420c9c0270ad5)) (q (w 0xc1b941cb85e6 0x54623b815083b3 0x166a01bc0370225 0x9c157411388fa) (w 0x7b623e88b483d3 0x7420bfc40302fd 0x14640d741f58586 0x7de115804c835f))) (q (q (w 0x1320f0c1e10099 0x88c026413f827e 0x7760ee804c83f3 0x132037c06f0099) (w 0x1ac026407580ea 0x7f6110804c80d7 0x132101c21b0099 0x57c026415982b2)) (q (w 0x5060a0804c82bf 0x1320b9c1730099 0x5ec026415d82ba 0x5960b38164809b) (w 0x1da0a6c1670299 0x59c03c407782ce 0x59e23e836c80f3 0x17ca048c0910c4d)))) (q (q (q (w 0x68c0a6417b884e 0x145210dc44f08a6 0x5cc28a41f783ee 0x7e428a41738eaa) (w 0x9d4097821b0443 0x7e4288412f8eaa 0x8ae097823e8447 0x644119816502e5)) (q (w 0x158c24581b10422 0x4cc13982ef0a1a 0x7ac10f822b0af2 0x2442988275077a) (w 0x2460978755004e 0x4ce0fe806b087a 0x2420b9c1fd145d 0x7740ca415d82ba))) (q (q (w 0xf6429d419183c2 0x77620a876c8363 0x84624d828708ad 0x1332115c08302c9) (w 0x233c0b881530042 0xa5443688891386 0x8643983bb00b6 0x85412285091205)) (q (w 0x57c55a80cf042e 0x4120b8c7e50f9a 0x141c48c406f80de 0x116c22e888c820b) (w 0x155413b8312845f 0x1644398889058e 0xff40a789568467 0x19643f289130912))))) (q (q (q (q (w 0x4f403b423f895e 0x23040a64077923a 0x1340f881908483 0x8b20b9c1fd02e6) (w 0x2654048419184fe 0x1bd411e422d952a 0x90e283821a847b 0x592099c15f0265)) (q (w 0x3b421e8213037a 0x6ec02640ed83e6 0x652026c217042a 0x93c0f8821702b2) (w 0x7840be41bb8de6 0x1fec0f9815c837b 0x50c145415d8ffa 0x9962d2879684a7))) (q (q (w 0x247a026c04d02f1 0x13c20bcc2490976 0x11cc1da426f864a 0x9ce001876a84e3) (w 0x242138c26f04e1 0x26004800f0026 0x8aa007c02b0299 0x5042284013810a)) (q (w 0x1ac097402b894e 0x68c0be406180c2 0x7cc030412f833e 0x109c12b829280c3) (w 0x11c210800882fb 0x3404840478afa 0x22003c011000e 0x3609c80e1074a)))) (q (q (q (w 0x132008c2650d75 0x57c07381fd0266 0x28b2099c44b046e 0x67e0c382551552) (w 0x15cc10c81c102c9 0x6fc0b241a38076 0x8ae28581a2837f 0xeca11bc6a104c5)) (q (w 0x8ae07387e30456 0x28fc01fc03f037d 0x6fe06f811b11fe 0x3600681051045) (w 0x44a082c0e70461 0x6c44f8893105fa 0x4b20d8c7d307b2 0xf62f38545007a))) (q (q (w 0x293a096c3ef0011 0xda0c0c18103da 0xc35a40378fae 0x9561a283708463) (w 0x33213aca370225 0x195c32f86971286 0x9e60bb869e819b 0x9340ca81f10425)) (q (w 0x172c13c427b800e 0xa3e2ff810084f3 0x11e40eb834506c1 0xdfc16e87e28527) (w 0xf343bc837f0726 0xa7e54286670d8a 0x14044de800f089d 0x40a007c4990fba)))))))) (q (q (q (q (q (q (q (w 0xf342f382a5944e 0xaa62d286a6854f 0xa7c15383db0186 0x3e2bf800e853f) (w 0x4c4185805f0325 0x15ec0ba8413087e 0x9c00580ec80bf 0x3b624b825c8017)) (q (w 0x4c61ac83650011 0x203a02fc02700bd 0x11920c9c52d0bce 0x241c122865903ba) (w 0x23643be88370bea 0x1ddc02f847703ae 0x884013839d136a 0x179c0c981490ede))) (q (q (w 0xac0ac827a80bf 0x14b2015c3c7042e 0x285c02f4149939a 0x17e2d2829f079a) (w 0x1e5c1f182b50ef1 0x27443bc4193853e 0x17c3cb86e50192 0x64c3da41dd853e)) (q (w 0x17e02f86e503ba 0x114c246844911f5 0xb7c148802508ae 0x26ba012c2851292) (w 0x24c21d40db81b6 0x1f4c2fe8657086a 0x24e2e085c70b92 0x27fc285803f0431)))) (q (q (q (w 0x1c0ca403f85f2 0x65600388a68327 0x9820eec007049d 0x1c126424f800e) (w 0x98600382ac849b 0xcf211ac0070469 0x1c20f4285800e 0xa7e00383be8523)) (q (w 0x262153c0071241 0x1c12f4099800e 0xaae003872484bf 0x5b2128c00704a1) (w 0x1c116416d800e 0x5ce0038172845b 0x67a0ddc0070375 0x3243bc4007800e))) (q (q (w 0xab616e8392833f 0x46a142c2850121 0x7f41c842af807e 0xadc11f8a86856f) (w 0xd141c8805f01c2 0x1de211fcaad0f42 0x1edc06483911346 0x1ebc3cb8767047e)) (q (w 0xd1402f80950dca 0x2563cb87af0ece 0x4ce04a81330721 0x201421b83fd006d) (w 0x98c06485fd0ef2 0xd1404a813303ae 0x1ebc1c8805f0ece 0x115a01bc7970dca))))) (q (q (q (q (w 0x9fc13d812f0282 0x275434f804d02b2 0x7f403a80e70272 0x67a02fc0370722) (w 0x25642087b504be 0x95c41185030455 0x1f4c04a87b7084e 0x17c0eb82630bee)) (q (w 0xdc3cb86e50f5e 0x25040cf405f8722 0xe4401b805f01ce 0x12141c840378dca) (w 0xde01b86e5033e 0x4a413c87d70509 0x268c3db405f86fe 0xdfc0ce82ac812b))) (q (q (w 0x251408f81148253 0xd1c4ea82450d46 0x1b943b3830912f6 0xff432e80411382) (w 0xdfc4d781290f6a 0xe4446d8a2b01ce 0x67c3cb8391012a 0x17c3bc40418dca)) (q (w 0x10437280370192 0x1b940cf82b50722 0x128c0f084ee8083 0x5cc0ac827b09aa) (w 0x4e4070807503fa 0x2a3c036824080bf 0x256c34f805f0322 0xdc070813913aa)))) (q (q (q (w 0xda02fc3910082 0x17c1c88041001a 0x256c1488958801b 0x1b2c07089d5101a) (w 0xe4401b8041001a 0xde07982ae801b 0xe5a020c0c30ee1 0xdfc079884305ba)) (q (w 0x17c0528a2700bf 0x1dba006c00d0b4a 0x4c08d405f936a 0x29644cf4013841e) (w 0x1d638d82e280db 0x11c4171804f0e35 0x13e14a81fb0856 0xa540fd840300e9))) (q (q (w 0x10c19f85bc812b 0x29600187788087 0x1edc2bb82cb1555 0x1d61a0807481c3) (w 0x1d44fb828f0c81 0x1c043e4887901a2 0x11e40bf8295080a 0x10bc049407580b6)) (q (w 0x24e02d892908e2 0x146440085df0a69 0xeec17082a081cf 0x55c06e83e712e6) (w 0x4dc24987e510e6 0x5bc2fa85f70bf2 0x191c4a782cf14a6 0x1c6c2ce86650c12)))))) (q (q (q (q (q (w 0x30c05f80af07da 0x1c040768249048e 0x32405240dd8a32 0xf141988aa6814b) (w 0x9642808088822b 0x6c25886048113 0x9d200dc4df09ba 0x17a432585350582)) (q (w 0x3ac21941298d02 0x2aea075c3450862 0x11e443c410b8216 0x11e447c412f852a) (w 0x3e40fe81708267 0xd1420284390c96 0xe443d781b30f42 0x343c487670f6e))) (q (q (w 0x506202820a8273 0x57c10a80610099 0x47c037404d83fa 0x204c32583fb0d46) (w 0x1863b387b7080a 0x91406f81fd0055 0x37c02687a100c2 0x1edc20282b10f6a)) (q (w 0xe440fe800d0f12 0xd1c097402b8dca 0x253c414404d80b2 0x354321859f0276) (w 0x1eec0a984ff06fa 0x1e9c3e688f9013e 0x11e4202839101ee 0x1d9c0158141048e)))) (q (q (q (w 0x1863db800d0f12 0x15242da81ff05c5 0x1be2fa864b034e 0x27e1fd88071039) (w 0xe8c14b80b301a9 0x16e433281b5113a 0xc642da81ff0bc6 0x1f943e684050a92)) (q (w 0x180c1d0415780de 0x5c0e280a1052e 0x91404d8aa50f9a 0x98c0e380df04ba) (w 0x1840ab86570bfe 0x3dc09c84d700de 0x1a8c08f87530f4e 0xe443b3802b013e))) (q (q (w 0xac43da80c90ef2 0x343c487b7080a 0x58e0b18a628143 0x7cc055810b0731) (w 0x2840b180910706 0x1ed43bc809b154a 0x71c3d080c90562 0x974122811504c6)) (q (w 0x1840ab86570bfe 0x3dc09c84d700de 0x47c06f87530f4e 0x1d9c015809f0d46) (w 0xe443db8789080a 0x24204dc00d085a 0x112c4258abb12be 0x19c02e84990c7a))))) (q (q (q (q (w 0x97412281150136 0x47c0ab86570bfe 0x1843d0809f0d46 0x1de43da80df00de) (w 0x1e9c3a980c90562 0x1edc202839101ee 0x10b400687890ece 0x1b94015813909ae)) (q (w 0xac06480e48057 0x5ac32b402b8dca 0xf345528a0d1356 0xc1a02ec577053e) (w 0x4340c940618046 0x46c08c869f010a 0x26aa04dc11f027a 0xf3455288a1048a))) (q (q (w 0x15dc1658a81053e 0x21c0f18060813f 0x2a9408f825106b6 0xb2c02e829f0d46) (w 0x225202ec7790aee 0x14140dd853f037a 0x95c10981f303e2 0x7f43fd815902be)) (q (w 0xa24016406181be 0x2a040fa807f0ef2 0x4fc3d0806107fa 0x6ec0a7815f00d6) (w 0x37c0fe87fb02ba 0x1ed44f288d6805b 0x75c2fd80c10ce6 0x14fa030c34511b2)))) (q (q (q (w 0x65403e8367028a 0x46c04282a70136 0x19c12b80df023e 0x8a427288ca80d7) (w 0x78c03d810f013a 0x14033806b0316 0x95c06f811f0232 0x27841cf8012800b)) (q (w 0x1404881f30ffa 0x47c0ed811b0106 0x1ed41f085390d46 0x95c03087af00ba) (w 0xac01680c901be 0x343c487670722 0x6b40e78184800b 0x202c45089690a3a))) (q (q (w 0x1ebc04f87b507c2 0x1de400283fd01f2 0xe443d3802d0192 0x1e243b3802b0aa6) (w 0xc3c3184005801a 0x73c0d8401387c2 0x22844b4864d035a 0xae0e883d90396)) (q (w 0x1601c80050dc9 0x160028a930ef1 0x62422386ed062d 0x1bf40c48a9a805b) (w 0xe6090857d106a 0x143cb81fd13d5 0x1dc34f405d8722 0x3fc08c896f1452))))))) (q (q (q (q (q (q (w 0x1e5c090839080c3 0x9dc10d4067800a 0x27f42ae885d0892 0x19b4338865910e6) (w 0xff42208339139e 0x1243d08169095e 0x1e5c02e847b0f12 0x1edc0068067000a)) (q (w 0x1ae3b387af0ef2 0x1ac2c3802d0735 0x1de403380050f2e 0x269444c868a805b) (w 0xfcc3da85871002 0x1e5c01683cd0566 0x19c02e81d7000a 0x37c3d787790f6e))) (q (q (w 0x4443f4402d8722 0x27a2035c0830fea 0xcac035808f12de 0x48408c811b0882) (w 0x14ac030406b81be 0xacc1f8808b039a 0x6fc08d808900d6 0x48406f841b04ae)) (q (w 0xe44016805d001a 0x2a4c3bc80050f2e 0xf541f28068805b 0x22240bc88010332) (w 0x17dc2fc87e50fa6 0x75440e816f0bea 0x1de412d87b50a32 0x1e5c3d387530192)))) (q (q (q (w 0x11e401684d7000a 0x1b943db87a100ce 0x1a8c3b3805d00b2 0xdbc3f0806c80b3) (w 0x143cb802d00b2 0xcdc256891e80c3 0x1a0415d82450fca 0x22c20c8301010e)) (q (w 0x1841e682b31002 0x1de412d87b501be 0x1edc033800d0192 0xb402c836f0dca) (w 0x1661c880050f2e 0x65c089824902cd 0x261c09a814d148a 0xf341ea83e510ba))) (q (q (w 0x1f9441387d31002 0x17d42fb848d0ef2 0x75440e816f0192 0x135c02e87530d46) (w 0x1243da8519005a 0x1edc0068789000a 0x23140bb806c80c3 0xb4064877906de)) (q (w 0x1b9402c8061024a 0x19e1c880050f2e 0x4240d7812b04f9 0x17fc3f2891f032e) (w 0x1a04122824d022e 0x106418080870d16 0xf3415988010622 0x3243bc80df00ce))))) (q (q (q (q (w 0x1ed428c8061024a 0x1edc02c84590092 0x1e5c1c8800d0f12 0x1b9401684d7000a) (w 0x1661f983848093 0x12401680390721 0x1b940cf80050f2e 0x161c0318384805b)) (q (w 0x3409084430073 0x143cb8391005a 0xd7401c84468093 0xb4006812114b2) (w 0x12400287970722 0x1a2c2ff881c8073 0x1643da85190a6e 0x1740068039079a))) (q (q (w 0x1a8c3db80050f2e 0xe4052802c8073 0x18c0cf40398dca 0xe4400287970dca) (w 0xacc0cf4049805a 0x1b9402480df046a 0x1e5c01c802d00e2 0x1b202cc391000a)) (q (w 0x1c41b580590322 0x1e5c01c8049005a 0x12201cc391000a 0x1e5c1c8802d0162) (w 0x1b5a002c039000a 0x1b8c36f86e90366 0x2ec0aa86bc805b 0x2ec35a4039804e)))) (q (q (q (w 0x1b2201cc0390093 0x9c01680390176 0xb6002800d00e6 0xb401cc8570021) (w 0xb43008004805b 0x1662d28004805b 0x1fdc002402d805a 0xe2c305405d805a)) (q (w 0x2ec35e4061801a 0x6ac2304063804e 0x206c44586590ce6 0x123c32586510806) (w 0x3ac27a851d0922 0x6a40fd88470876 0x2ec35886c707c2 0xd14031829508ea))) (q (q (w 0x18c05d86c280c7 0x16402e8061000a 0x15cc003889480b3 0x37c28281f103e6) (w 0x1e1fe88bf04ae 0x25400b80431445 0x33c06880d302ba 0x8ec3ea81f9009e)) (q (w 0xd1437086d303f6 0x9c36f8475052a 0x1b8c002800d0db6 0x9c00340178dce) (w 0x75c0184007844a 0x188400d81ab0b9e 0x194447c88730ce6 0x21e421c864b0c9e)))))) (q (q (q (q (q (w 0xa541a281fb0086 0x3ac1ee83d908ea 0x1b8400b86a7000e 0x1b8c36f86e70da6) (w 0x9c00680590db6 0x5e02e802d000a 0x6344aa815103ed 0x13d414d87d30cb2)) (q (w 0x2244009864d0c96 0x9c3b0873d086a 0x1d941f0800d0eba 0x1b5c0248007000a) (w 0xb400280170ed2 0x1b1a003c03900ba 0x884002401782c2 0xb60b086bc8037))) (q (q (w 0xa6c1a180531041 0xdec26e824709f2 0x2444257871311d6 0x120c02b802d08ee) (w 0x209c33987ad080a 0x17dc2fd86590fca 0x9c0eb88d90bea 0xc621282210d62)) (q (w 0x109401881610d85 0xc600281d10176 0x2ec21287f7002d 0x1c0e880050062) (w 0x24c41a8401780c2 0x11dc32c87d30a6e 0x123c01685f50bee 0x230c05980c508fa)))) (q (q (q (w 0x109411084b511b2 0x1ac41f080270192 0xb42d286c2805b 0x5c00380050176) (w 0x21140128242802f 0x12bc46383390502 0x88423b81d7080a 0x9c36f81d10db2)) (q (w 0x9637186e70ab6 0x17f42e18805003d 0x9411088d90bf2 0xaa437086d30dc6) (w 0x3436d8007000a 0x1112003c039002e 0x15ec0ba80178262 0x961c586b8803f))) (q (q (w 0xdea016c1490009 0x123c32c87e50c1e 0x236445485f50922 0x924123851903ae) (w 0xd24119403192da 0x20742fb87d30bf2 0x10e11289ea8073 0xc2024c0270d7a)) (q (w 0x5c34c404f852a 0x1b242bd81750072 0x9c3ce804f052a 0x3401281d7000a) (w 0x49405440178d62 0x89428980390d4a 0xa543ce804f002e 0x1ac406484250092))))) (q (q (q (q (w 0x9c263800d004a 0xb400d81d7000a 0x5c02186b4802f 0x5e05d8007000a) (w 0x2ec00b80430d85 0x1a00bc007000a 0xfc40ec402d805a 0x5c29880399312)) (q (w 0x109200bc02d000e 0x1400b80bb0192 0xc7438980e6802f 0x10c00f86e88087) (w 0x17e43438693046e 0x1b84369842d0042 0x1b7c371847703ae 0x1ba200fc38d004e))) (q (q (w 0x1a9c11285130062 0x1b843698295003e 0x9c36f86e308ee 0x7c01c86d6803f) (w 0x1c298800d0db6 0x1400b801b005a 0x1c2d280ee800f 0x1cc3c54007800a)) (q (w 0xf741a08876802f 0xb63e980e6803f 0xe82018c0210bf1 0x1201cc3a3018e) (w 0x1dfa021c00d066a 0xc3ae4049936a 0x1d1400384d7016a 0x1db401387810f06)))) (q (q (q (w 0x3400280170086 0x3400280070712 0x3400380050092 0x5c00683f6802f) (w 0x10e55b877a802f 0x1a541318a470305 0xe9c320863f0bfe 0x2fc057887f0b5e)) (q (w 0x1a0c1ee82090a32 0x12620280d9048e 0x1b32027c73d0ec6 0x1b7a029c0091576) (w 0x15e00280270176 0xb8c2ce829d059d 0x22740a787f880b3 0x79c27e84ff0432))) (q (q (w 0x29dc3e783ba80bb 0x196c241406184ce 0x18403a847f0902 0x1832030c479080a) (w 0x17f41dd82cf05ea 0x3ec2e285c70c2e 0xa5423c805b08e2 0x12031c40b0812)) (q (w 0x17da033c00711aa 0x34c08080bb005a 0x1024205806301a2 0x2ec06e402d80c2) (w 0x44a016c061005a 0x6bc3e18199048e 0x1f4c34a85350676 0x18e431f85ff0bba))))))))) (q (q (q (q (q (q (q (w 0x11e43e883a70c82 0x14b2031c519052a 0x135c0028067005a 0x6c02b838d000e) (w 0x26d43a4402d802e 0x1e42034c005000e 0x184034802d136a 0x5c002801b000e)) (q (w 0x12e41b1402d80ae 0x179443f82e3026e 0x91c1ee8a4d0b3a 0x2fc06880d30492) (w 0x13c06c86830412 0x162027c4050ed2 0x34406983dd149a 0x1243418209017e))) (q (q (w 0xc0274049880a 0x6c00384d700ce 0x13e00b802d00ae 0x1eaa02cc0030e79) (w 0x120c46a86910fa6 0x5c2028059009e 0x13e0028007005a 0x13c00189b50ebd)) (q (w 0xe0028007005a 0x1401380610081 0xb6001801b002e 0x65c4b483cd001d) (w 0x1243bd8a53129e 0x1dc401687730e82 0xac0018005004e 0x6c202800709ae)))) (q (q (q (w 0xbda007c247002e 0xa7407688050a3e 0x1674167800f0bfa 0x2bc3a08773017e) (w 0x135c0158771104a 0xc0028027000e 0x3e00b801b080a 0xc002805f000d)) (q (w 0x1f22001c0c3001e 0x22b2007c05b0126 0xc6c00a402b8006 0x1400386e713c6) (w 0x1f4c3d582e2802b 0x18241648613003e 0x3c05f817f149a 0x3e02d853103f6))) (q (q (w 0xa5400780bb0029 0x5c00d805708f2 0x1400780430056 0xa5400d84790006) (w 0x8ba007c01700ae 0x117c23180cf07fa 0x1f3432c892904d6 0x95c30d86110b92)) (q (w 0x99c13687590776 0x15c23c8295001e 0x3e001801b002e 0x9c3d281d30f1d) (w 0x3c0018005000e 0x33c4a9865e802b 0xff4256899308be 0x8442b7856d026a))))) (q (q (q (q (w 0x2428085090892 0x95c114820d00a6 0xc07a84790af2 0x6c02d8015052a) (w 0x140078007002e 0x1df2004c0c311ca 0x1c001800904e6 0x30c003800512ce)) (q (w 0x9c2d286bc8007 0x12004c0050006 0xc2ab400f8446 0x5600380050afe) (w 0x1b2420280130d4d 0x1400780150b4a 0xc0128009052a 0x7c404c400f801a))) (q (q (w 0x33c256821909da 0x4cc1d38a39029e 0x1bc12287cd0cb2 0x1ac424c86a70282) (w 0x1a6414a84790d7e 0x9c35e8405009a 0x15fc001800d004a 0x4a2009c007000a)) (q (w 0x18840c085970146 0x192c29b82c107a2 0x15431c87cd0fa6 0x135c03183a700a2) (w 0x146420286b1000e 0xa5451d84b90976 0x11e40068003004a 0x16dc16685ec802b)))) (q (q (q (w 0x1ac432180d50276 0x4a41608180802f 0x54c09986810c96 0x27dc44e837d002e) (w 0x1014358800709ae 0x28ec25c84bb0a32 0x340018025052a 0x1f0a00bc01508f2)) (q (w 0x18fc0948695048e 0x1c26b80170f9a 0x28ec25d8519080a 0x11e40068003004a) (w 0x2274122863a802f 0x33c00b84ff00ba 0xa5400986c7002a 0x9c35e86bf08f2))) (q (q (w 0x94202800f000a 0x142d2800d0006 0x259c00180050f5a 0x8c2007c005000e) (w 0x142d280070006 0x1a007c2a5001e 0x3c0088005136a 0x4e50b800f8006)) (q (w 0x101440086150071 0x2dc1bc80050f5a 0x940e883d90196 0x24007800d0006) (w 0x1c132800512ce 0x161444f40038026 0x1400980070006 0x162e581e48007)))))) (q (q (q (q (q (w 0x4b2003c26f07ad 0x9344a2400987ea 0x25dc141867a801b 0x474112803c801f) (w 0x1f5c00480db0006 0xc125837f0bce 0xaac045800e8027 0x89c145400f90ba)) (q (w 0x47200ac0030286 0xc3b380178afe 0x5e00180168037 0x3f42e9804b02d9) (w 0x85c0a7811f11f2 0x1acc10e8141048a 0x1343518479011a 0xc20283770f42))) (q (q (w 0x58400d8017004b 0x7a43d04015802a 0x5843b387af0366 0x562d28003002a) (w 0xc00a82a30f6d 0x20ac2ec40178716 0xe2c00a8017044a 0x9941f9800e802b)) (q (w 0xc1258013002a 0xc1018252801f 0x1400e8a028027 0x2142002c0030932) (w 0x1e40b281b90052 0xdc01f803b1466 0xdfc14682dd13fe 0x7ac006824d01e6)))) (q (q (q (w 0x2c11640158006 0x2e0f5821f047a 0x5e00187b50442 0x7ba00dc9d10f2d) (w 0x3c362801d8006 0x49c0ef8096804f 0xfc519807902ca 0x2041eb80f1006e)) (q (w 0xe641fa800911ee 0x24cc00a800d049a 0x3c10281c30296 0x10b4000801306fe) (w 0xc0f58017000a 0x16d42a4838e8053 0x17242fe8657019a 0x1a015c4790b8e))) (q (q (w 0xe640dc80090a8a 0xa41278015001a 0x126400281eb0386 0x4c00b837f001e) (w 0x160018001085a 0x19dc1ef85ff071d 0x95420384011302 0x11ec0eb8293095e)) (q (w 0x1e9c3728329068a 0x43b387af0ea6 0x68c1da40078006 0x3e40db83fd019e) (w 0xdfc0f581c303ba 0x148c0eb80010ece 0x1c3db83770006 0x4c00b80050f5e))))) (q (q (q (q (w 0x5c00d8003004e 0x1600180130016 0x1784529852101d9 0x17fc36e81c9120a) (w 0x1c0405383190cae 0x3843a987a7080a 0xc00087670dca 0x2e401983e8800f)) (q (w 0x22ac4fd847107fe 0x5fc1a28295025e 0x1b94194805b08f6 0x1d4c3d380070f5e) (w 0x3c36280010ece 0x4c3da80050f12 0x132441840078006 0x14941cc8abb06ae))) (q (q (w 0x160c50982610a06 0x1ed4003879707e6 0x17e446c40078006 0xddc3d080098042) (w 0xc23d81d70ea6 0x1d9c0028789071a 0x1ebc00786c50002 0x149c0018013000e)) (q (w 0xc15f40058006 0x40128766800f 0x1e243db821d04a6 0x1e00182a3000e) (w 0x87400389eb0021 0x56a003c0030d8a 0x9c426a400b8006 0x3424e81e3153a)))) (q (q (q (w 0xc0f5837702ca 0x340e084f2801f 0xce4007818703be 0x33c017829910ee) (w 0x24a435180ad01ae 0xf8401585390172 0x14c42a985890dca 0x16c0f587530f4e)) (q (w 0x1e843b3800b08f2 0x4003837f06ee 0x143c482b50f2e 0x5449b400d8006) (w 0xae40b287df030e 0x95c0c7817b0076 0x4002853101e6 0x1c07b81eb06ee))) (q (q (w 0x343db8003056a 0x363c4800b0f5e 0x163c485817d0f6d 0x14c400684d703ae) (w 0x1e843b3800b000a 0x1e2415a879706ee 0x14ea006c0030002 0x170408387d303da)) (q (w 0x135c37283e1008a 0xa5400f81fb0c42 0x140bf87a70ea6 0x16c1bb87a108f2) (w 0x1d9c00680070016 0x11c2007c0030002 0x75c1a28019149a 0x7c171800f0f5e))))))) (q (q (q (q (q (w 0x1e9c00281fb02fe 0x2c23c805b0ea6 0x1d9c0068295000e 0xc1bb87a10002) (w 0x46086869e801f 0x11e40ea80311039 0x4641808010802b 0x296a008ca590246)) (q (w 0x10241a787d307ca 0x1f2423885c10816 0x440c9401781f6 0x216c03c4011849a) (w 0x21c04e82b300ca 0x81401181a50106 0x1314008814703c6 0x3dc0f580010fc2))) (q (q (w 0xc091836f000e 0x543518017019e 0x1e9c002838d0dca 0x2c23c805b0ea6) (w 0x1d9c0068295000e 0x1e5c1bb87a10002 0x1600184d7001e 0x95c4918287008d)) (q (w 0xa9c0a3849d11e2 0x143db841b0afa 0x16001800f0f2e 0x143d781d70011) (w 0x2c23c8753071a 0x341bb87a10ece 0x7bc00180070002 0xc10040018006)))) (q (q (q (w 0x1e00181ea800b 0x81a004c003028d 0xc11c400b8006 0x3e00181a0801b) (w 0x9a2008c003049d 0xc04640158006 0x6600182a2802f 0x87200dc00306ed)) (q (w 0xc10f401f8006 0x8e001819a8043 0x1de2001c0030209 0x2413d40258002) (w 0x38c01180110016 0x261ce8017003e 0x29f2005c01d0049 0x2600587b50012))) (q (q (w 0xc12288550dc9 0x2c53e80090016 0x2600c87b68007 0x2f437240038006) (w 0x2c0018a7c8023 0x84079800c8007 0x32001c7890006 0x54074400b8042)) (q (w 0x1c00180210016 0x600081028007 0x146420283d91121 0x21ac0b2400b83a2) (w 0x3f4126841d042e 0x1acc0908005001e 0x6c003800b04ca 0x7c00b80350026))))) (w 0xc00086c50012 0xe80250022 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h15 h16 h27 h28 h30 h32 h44 h58 h59 h64 h78 h79 h91 h108 h114 h116 h122 h123 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2610358 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1337 u74 74) u122 122),Z2385,Z3620⟩,⟨(R (R Z298 u69 69) u78 78),(R u114 Z1752 114),(R u37 (R u21 Z2719 21) 37),Z3873⟩,⟨(R (R Z614 u74 74) u108 108),(R u101 Z1932 101),(R u121 Z2939 121),Z4008⟩,⟨(R u21 Z1046 21),(R u121 Z2096 121),Z3302,Z4126⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1428 91),(R u79 Z2424 79),Z3665⟩,⟨(R u10 (R u1 Z408 1) 10),Z1788,Z2794,Z3914⟩,⟨(R u79 Z810 79),(R u37 Z1974 37),(R u57 Z3118 57),Z4033⟩,⟨(R u85 Z1107 85),(R (R Z2191 u44 44) u59 59),Z3327,(R Z4151 u60 60)⟩⟩,⟨⟨(R u65 Z127 65),Z1544,(R Z2483 u108 108),Z3724⟩,⟨(R u10 Z474 10),Z1819,Z2838,Z3935⟩,⟨(R u114 Z922 114),Z2022,Z3193,Z4081⟩,⟨(R u85 Z1168 85),(R u101 Z2313 101),Z3433,(R u85 Z1168 85)⟩⟩,⟨⟨Z175,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2616 u59 59),Z3810⟩,⟨(R u79 Z545 79),(R u37 Z1879 37),Z2887,(R Z3955 u78 78)⟩,⟨(R u91 Z980 91),Z2050,Z3240,Z4107⟩,⟨Z1221,Z2345,Z3521,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 Z1369 91),Z2394,Z3641⟩,⟨(R u79 Z343 79),Z1756,(R u101 (R u85 Z2745 85) 101),Z3878⟩,⟨Z618,(R u101 Z1937 101),(R u121 Z2943 121),Z4014⟩,⟨(R u85 Z1061 85),(R u121 Z2109 121),(R Z3313 u96 96),(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z68 65),Z1436,(R u79 Z2428 79),Z3680⟩,⟨(R u65 Z450 65),Z1799,(R u114 Z2798 114),Z3920⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1987 101),(R u121 Z3143 121),Z4039⟩,⟨(R u85 Z1112 85),Z2207,Z3335,(R Z4157 u60 60)⟩⟩,⟨⟨Z139,(R u32 Z1562 32),Z2488,Z3756⟩,⟨(R u10 Z478 10),(R Z1842 u44 44),Z2842,Z3939⟩,⟨(R u114 Z928 114),Z2030,(R Z3205 u122 122),Z4085⟩,⟨(R u32 Z1187 32),(R u101 Z2322 101),Z3439,(R u32 Z1187 32)⟩⟩,⟨⟨Z180,(R u37 (R u1 Z1672 1) 37),Z2639,Z3823⟩,⟨(R u91 (R u79 Z550 79) 91),(R u101 Z1891 101),Z2900,(R Z3960 u78 78)⟩,⟨(R Z1010 u28 28),Z2054,Z3252,Z4112⟩,⟨(R u57 Z1242 57),Z2354,Z3563,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R u91 Z1389 91) u123 123),(R u79 Z2412 79),Z3652⟩,⟨(R Z378 u16 16),Z1765,Z2768,Z3882⟩,⟨(R u10 Z689 10),Z1958,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4021⟩,⟨(R u85 Z1066 85),(R (R Z2138 u44 44) u58 58),Z3317,Z4135⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1475 85),(R (R Z2456 u44 44) u64 64),Z3710⟩,⟨(R u10 Z463 10),Z1809,Z2812,Z3926⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1997 101),Z3158,Z4044⟩,⟨(R u21 Z1140 21),(R (R Z2220 u108 108) u123 123),Z3395,Z4163⟩⟩,⟨⟨Z151,(R u79 Z1595 79),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3761⟩,⟨Z516,Z1848,Z2855,(R Z3944 u78 78)⟩,⟨Z943,Z2042,(R Z3210 u122 122),Z4096⟩,⟨(R u32 Z1196 32),Z2332,Z3505,(R u32 Z1196 32)⟩⟩,⟨⟨Z185,(R u101 (R u65 Z1698 65) 101),(R (R Z2645 u116 116) u123 123),Z3828⟩,⟨(R u79 Z556 79),(R u101 (R Z1904 u69 69) 101),Z2909,Z3991⟩,⟨(R Z1015 u28 28),Z2058,(R Z3262 u123 123),Z4117⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2366,Z3596,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R u91 Z1393 91) u123 123),(R u79 Z2417 79),Z3658⟩,⟨Z403,Z1775,(R u114 Z2790 114),Z3895⟩,⟨(R u79 Z773 79),(R u37 Z1969 37),(R u57 Z3106 57),Z4025⟩,⟨(R u21 Z1080 21),(R (R Z2168 u74 74) u122 122),Z3322,Z4139⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1490 85),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3718⟩,⟨(R u10 Z470 10),Z1814,Z2823,Z3930⟩,⟨Z895,Z2011,(R (R Z3182 u30 30) u64 64),Z4048⟩,⟨(R u85 Z1156 85),(R u101 Z2304 101),Z3425,Z4167⟩⟩,⟨⟨Z160,(R u79 Z1599 79),Z2594,Z3784⟩,⟨(R u91 Z541 91),(R Z1867 u116 116),(R Z2881 u64 64),(R Z3950 u78 78)⟩,⟨(R u91 Z967 91),Z2046,(R (R Z3233 u59 59) u64 64),Z4101⟩,⟨Z1201,Z2341,Z3512,Z1201⟩⟩,⟨⟨Z191,(R Z1735 u50 50),Z2657,Z3854⟩,⟨(R u10 Z567 10),(R u37 Z1908 37),(R u57 Z2925 57),Z3998⟩,⟨(R Z1039 u116 116),(R u57 Z2067 57),Z3295,(R Z4121 u60 60)⟩,⟨Z1316,(R Z2379 u78 78),Z3616,Z1316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1338 u74 74) u122 122),Z2387,Z3632⟩,⟨(R u79 Z331 79),Z1753,(R u37 (R u21 Z2720 21) 37),Z3874⟩,⟨(R (R Z615 u74 74) u108 108),(R u101 Z1933 101),(R u121 Z2940 121),Z4010⟩,⟨(R u21 Z1052 21),(R u121 Z2100 121),Z3304,Z4127⟩⟩,⟨⟨(R u65 Z62 65),(R u91 Z1429 91),Z2425,Z3666⟩,⟨(R u10 (R u1 Z414 1) 10),Z1796,Z2795,(R Z3915 u60 60)⟩,⟨(R u79 Z812 79),Z1983,(R u121 Z3132 121),Z4036⟩,⟨(R u85 Z1109 85),(R (R Z2193 u44 44) u59 59),Z3328,Z4152⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1550 u78 78) u96 96),(R Z2484 u108 108),Z3742⟩,⟨(R u10 Z475 10),Z1830,Z2839,Z3936⟩,⟨(R u114 Z924 114),Z2025,Z3198,Z4082⟩,⟨(R u85 Z1170 85),(R u101 Z2316 101),Z3434,(R u85 Z1170 85)⟩⟩,⟨⟨Z176,(R (R u32 (R (R (R Z1632 u16 16) u28 28) u30 30) 32) u64 64),(R Z2618 u59 59),Z3817⟩,⟨(R u91 Z546 91),(R u37 (R Z1888 u5 5) 37),Z2888,(R Z3957 u78 78)⟩,⟨(R u91 Z982 91),Z2051,Z3241,Z4108⟩,⟨Z1224,Z2348,Z3522,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u91 Z1370 91),Z2399,Z3644⟩,⟨(R u79 Z344 79),(R u114 Z1757 114),(R u101 (R u85 Z2746 85) 101),Z3879⟩,⟨(R u79 Z657 79),(R u101 Z1938 101),(R u121 Z2944 121),Z4016⟩,⟨(R u85 Z1062 85),Z2112,(R Z3314 u96 96),Z4131⟩⟩,⟨⟨(R u65 Z71 65),Z1440,Z2429,Z3689⟩,⟨(R Z455 u74 74),Z1800,Z2803,Z3921⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1988 101),(R u121 Z3144 121),Z4040⟩,⟨(R u21 Z1130 21),Z2211,Z3337,Z4158⟩⟩,⟨⟨Z141,(R (R Z1579 u15 15) u27 27),(R u121 (R u114 Z2516 114) 121),Z3758⟩,⟨(R u10 Z479 10),(R Z1843 u44 44),Z2849,(R Z3941 u78 78)⟩,⟨(R u114 Z929 114),Z2031,(R Z3206 u122 122),Z4086⟩,⟨(R u32 Z1190 32),Z2325,Z3488,(R u32 Z1190 32)⟩⟩,⟨⟨Z181,(R u37 (R u1 Z1677 1) 37),(R (R Z2641 u116 116) u123 123),Z3825⟩,⟨(R u79 Z551 79),(R u101 Z1894 101),(R Z2906 u116 116),Z3982⟩,⟨(R Z1011 u28 28),Z2055,(R Z3258 u123 123),Z4113⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2356,Z3564,(R u121 (R u91 Z1265 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R u91 Z1390 91) u123 123),Z2414,Z3653⟩,⟨(R Z379 u16 16),Z1770,Z2773,Z3883⟩,⟨(R u79 Z751 79),(R u37 Z1959 37),(R (R (R Z3101 u108 108) u122 122) u123 123),Z4022⟩,⟨(R u85 Z1069 85),(R (R Z2164 u108 108) u122 122),Z3318,Z4136⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1482 85),(R (R Z2457 u16 16) u44 44),Z3713⟩,⟨(R u10 Z465 10),Z1810,Z2813,Z3927⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1998 101),(R (R Z3179 u58 58) u64 64),Z4045⟩,⟨(R u21 Z1142 21),(R (R Z2221 u108 108) u123 123),Z3399,Z4164⟩⟩,⟨⟨Z155,(R u91 (R u79 Z1596 79) 91),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3762⟩,⟨Z521,Z1851,Z2856,(R Z3947 u78 78)⟩,⟨Z946,Z2043,Z3211,(R Z4097 u60 60)⟩,⟨(R u32 Z1197 32),Z2333,Z3508,(R u32 Z1197 32)⟩⟩,⟨⟨Z186,(R u101 (R u65 Z1703 65) 101),(R Z2646 u123 123),Z3829⟩,⟨(R u91 (R u79 Z557 79) 91),Z1905,(R Z2910 u116 116),Z3992⟩,⟨Z1017,Z2059,(R Z3263 u123 123),Z4118⟩,⟨(R u121 (R u91 Z1277 91) 121),Z2367,Z3610,(R u121 (R u91 Z1277 91) 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u91 Z1422 91),(R u79 Z2418 79),Z3660⟩,⟨Z404,Z1782,(R u114 Z2791 114),Z3899⟩,⟨(R u79 Z775 79),(R u37 Z1970 37),(R u57 Z3111 57),Z4030⟩,⟨(R u21 Z1083 21),(R (R (R Z2169 u74 74) u108 108) u122 122),Z3323,Z4140⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1493 85),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3719⟩,⟨(R u10 Z471 10),Z1815,Z2824,Z3931⟩,⟨Z897,Z2016,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4049⟩,⟨(R u85 Z1157 85),(R u101 Z2307 101),Z3427,(R u85 Z1157 85)⟩⟩,⟨⟨Z161,(R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64),Z2607,Z3787⟩,⟨Z542,(R (R Z1868 u108 108) u116 116),(R Z2883 u64 64),(R Z3951 u78 78)⟩,⟨Z969,Z2047,(R (R Z3234 u59 59) u64 64),Z4103⟩,⟨(R u32 Z1202 32),Z2342,Z3514,(R u32 Z1202 32)⟩⟩,⟨⟨Z285,(R Z1737 u50 50),Z2666,Z3861⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u37 Z1910 37),(R u57 Z2926 57),Z4000⟩,⟨(R Z1040 u116 116),(R u57 Z2076 57),Z3296,Z4122⟩,⟨Z1319,(R Z2381 u78 78),Z3617,Z1319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1339 u74 74) u122 122),Z2388,Z3635⟩,⟨(R u79 Z334 79),(R u114 Z1754 114),(R u101 (R u85 Z2736 85) 101),Z3875⟩,⟨(R Z616 u108 108),(R u101 Z1934 101),(R u121 Z2941 121),(R Z4011 u60 60)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u121 Z2102 121),Z3307,Z4128⟩⟩,⟨⟨(R u65 Z64 65),(R u91 Z1430 91),(R u79 Z2426 79),Z3668⟩,⟨(R u65 Z446 65),Z1797,(R u114 Z2796 114),Z3917⟩,⟨Z821,(R u101 Z1985 101),(R u121 Z3137 121),Z4037⟩,⟨(R u85 Z1110 85),(R (R Z2194 u44 44) u59 59),Z3331,Z4153⟩⟩,⟨⟨(R u65 Z129 65),Z1553,(R Z2486 u108 108),Z3746⟩,⟨(R u10 Z476 10),(R Z1839 u44 44),Z2840,(R Z3937 u60 60)⟩,⟨(R u114 Z925 114),Z2028,Z3200,Z4083⟩,⟨(R u85 Z1171 85),(R u101 Z2317 101),Z3436,(R u85 Z1171 85)⟩⟩,⟨⟨Z177,Z1659,(R Z2619 u59 59),Z3820⟩,⟨Z547,(R u101 Z1889 101),Z2893,(R (R Z3958 u60 60) u78 78)⟩,⟨Z985,Z2052,Z3245,Z4110⟩,⟨(R Z1232 u96 96),Z2349,Z3524,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u91 Z1372 91),Z2409,Z3645⟩,⟨(R u79 Z346 79),(R u114 Z1758 114),Z2753,Z3880⟩,⟨(R u79 Z660 79),(R u101 Z1939 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4017⟩,⟨(R u85 Z1064 85),Z2117,(R Z3315 u96 96),Z4132⟩⟩,⟨⟨(R Z87 u74 74),(R Z1446 u96 96),Z2435,Z3707⟩,⟨(R u10 Z460 10),Z1801,Z2806,Z3922⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1995 101),(R u121 Z3150 121),Z4041⟩,⟨(R u21 Z1131 21),(R (R Z2217 u108 108) u123 123),Z3339,Z4161⟩⟩,⟨⟨Z149,(R u91 (R u79 Z1591 79) 91),(R u114 Z2574 114),Z3759⟩,⟨(R u10 Z484 10),(R Z1844 u44 44),Z2850,(R Z3942 u78 78)⟩,⟨Z930,Z2034,(R Z3207 u122 122),Z4090⟩,⟨(R u32 Z1191 32),Z2329,Z3495,(R u32 Z1191 32)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1678 1) 37),(R (R Z2642 u116 116) u123 123),Z3826⟩,⟨(R u91 Z554 91),(R u101 Z1895 101),(R Z2907 u116 116),Z3983⟩,⟨(R Z1013 u28 28),Z2056,(R Z3259 u123 123),Z4114⟩,⟨(R u121 Z1268 121),Z2358,Z3566,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u91 Z1391 91) u123 123),(R u79 Z2415 79),Z3654⟩,⟨Z388,Z1773,(R Z2776 u50 50),Z3885⟩,⟨(R u79 Z771 79),(R u37 Z1960 37),(R (R (R (R Z3102 u108 108) u116 116) u122 122) u123 123),Z4023⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R Z2166 u74 74) u108 108) u122 122),Z3319,Z4137⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1487 85),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3715⟩,⟨(R u10 Z466 10),Z1811,Z2814,Z3928⟩,⟨Z883,(R u101 Z2000 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4046⟩,⟨(R u21 Z1144 21),(R Z2222 u123 123),Z3417,(R Z4165 u60 60)⟩⟩,⟨⟨Z157,(R u91 Z1597 91),(R (R u114 Z2592 114) u122 122),Z3763⟩,⟨(R (R Z533 u15 15) u27 27),(R (R Z1865 u108 108) u116 116),Z2858,(R Z3948 u78 78)⟩,⟨(R Z957 u27 27),Z2044,Z3231,(R Z4098 u60 60)⟩,⟨(R u32 Z1199 32),Z2339,Z3509,(R u32 Z1199 32)⟩⟩,⟨⟨Z187,(R u101 (R u65 Z1704 65) 101),Z2653,Z3830⟩,⟨(R u91 Z558 91),(R u37 Z1906 37),(R u57 Z2923 57),Z3994⟩,⟨(R Z1037 u116 116),Z2060,Z3291,Z4119⟩,⟨Z1288,Z2372,Z3614,Z1288⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u91 Z1423 91),Z2420,Z3661⟩,⟨Z405,Z1785,(R u114 Z2792 114),Z3901⟩,⟨(R u79 Z776 79),(R u37 Z1971 37),(R u57 Z3112 57),(R Z4031 u60 60)⟩,⟨(R u85 Z1103 85),Z2170,Z3325,Z4148⟩⟩,⟨⟨(R u65 Z118 65),Z1496,Z2475,Z3721⟩,⟨(R u10 Z472 10),Z1817,Z2829,Z3933⟩,⟨(R Z908 u50 50),Z2017,Z3186,Z4079⟩,⟨(R u85 Z1166 85),(R u101 Z2310 101),Z3428,(R u85 Z1166 85)⟩⟩,⟨⟨Z172,(R (R u32 (R (R (R Z1629 u16 16) u28 28) u30 30) 32) u64 64),Z2613,Z3789⟩,⟨(R u79 Z543 79),(R (R Z1869 u108 108) u116 116),(R Z2884 u64 64),(R Z3952 u78 78)⟩,⟨(R u91 Z970 91),Z2048,(R (R Z3236 u59 59) u64 64),Z4104⟩,⟨Z1215,Z2343,Z3515,Z1215⟩⟩,⟨⟨Z286,Z1749,(R u37 (R u21 Z2710 21) 37),Z3866⟩,⟨(R Z612 u74 74),(R u37 Z1911 37),(R u57 Z2927 57),Z4004⟩,⟨(R Z1041 u116 116),(R u57 Z2080 57),Z3298,Z4123⟩,⟨Z1325,Z2382,Z3618,Z1325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1340 u74 74) u122 122),Z2390,Z3639⟩,⟨(R u79 Z335 79),(R u114 Z1755 114),(R u101 (R u85 Z2742 85) 101),Z3876⟩,⟨(R (R Z617 u74 74) u108 108),(R u101 Z1936 101),(R u121 Z2942 121),(R Z4012 u60 60)⟩,⟨(R u85 Z1060 85),(R u121 Z2106 121),(R Z3312 u96 96),Z4129⟩⟩,⟨⟨(R u65 Z65 65),Z1434,(R u79 Z2427 79),Z3670⟩,⟨(R u65 Z447 65),Z1798,(R u114 Z2797 114),(R Z3918 u78 78)⟩,⟨(R (R Z829 u78 78) u96 96),(R u101 Z1986 101),(R u121 Z3138 121),Z4038⟩,⟨(R u85 Z1111 85),(R (R Z2195 u44 44) u59 59),Z3333,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1557 32),(R Z2487 u108 108),Z3749⟩,⟨(R u10 Z477 10),Z1841,Z2841,Z3938⟩,⟨(R u114 Z927 114),Z2029,Z3204,Z4084⟩,⟨Z1182,(R u101 Z2320 101),Z3437,Z1182⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1666 1) 37),Z2636,Z3821⟩,⟨(R u91 Z548 91),(R u101 Z1890 101),Z2894,(R Z3959 u78 78)⟩,⟨Z989,Z2053,Z3246,(R Z4111 u60 60)⟩,⟨Z1235,Z2351,Z3525,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u91 Z1375 91),Z2411,Z3651⟩,⟨(R Z349 u69 69),Z1760,Z2767,Z3881⟩,⟨(R (R Z669 u69 69) u78 78),(R u101 Z1941 101),(R (R (R (R Z3099 u108 108) u116 116) u122 122) u123 123),Z4020⟩,⟨(R u85 Z1065 85),(R u10 Z2135 10),(R Z3316 u96 96),Z4134⟩⟩,⟨⟨Z88,(R Z1470 u30 30),Z2437,Z3708⟩,⟨(R u10 Z462 10),Z1808,Z2811,Z3923⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1996 101),Z3155,Z4043⟩,⟨(R u21 Z1133 21),(R (R Z2219 u108 108) u123 123),Z3341,(R Z4162 u60 60)⟩⟩,⟨⟨Z150,(R u91 Z1592 91),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3760⟩,⟨Z512,Z1845,Z2851,(R Z3943 u78 78)⟩,⟨Z936,Z2035,(R Z3209 u122 122),Z4093⟩,⟨(R u32 Z1193 32),Z2330,Z3501,(R u32 Z1193 32)⟩⟩,⟨⟨Z184,(R u101 (R u65 Z1692 65) 101),(R (R Z2644 u116 116) u123 123),Z3827⟩,⟨(R u91 (R u79 Z555 79) 91),(R u101 Z1898 101),(R Z2908 u116 116),Z3984⟩,⟨(R Z1014 u28 28),Z2057,(R Z3260 u123 123),Z4115⟩,⟨(R u121 Z1271 121),Z2361,Z3570,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨Z35,(R (R u91 Z1392 91) u123 123),Z2416,Z3656⟩,⟨Z402,Z1774,(R Z2778 u50 50),Z3886⟩,⟨(R u79 Z772 79),(R u37 Z1961 37),Z3105,Z4024⟩,⟨Z1076,(R (R (R Z2167 u74 74) u108 108) u122 122),Z3321,(R Z4138 u60 60)⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1488 85),(R (R Z2459 u16 16) u64 64),Z3716⟩,⟨(R u10 Z469 10),Z1813,Z2815,Z3929⟩,⟨Z894,Z2009,(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4047 u60 60)⟩,⟨(R u21 Z1145 21),(R u37 Z2278 37),Z3424,(R Z4166 u60 60)⟩⟩,⟨⟨Z158,(R u91 (R u79 Z1598 79) 91),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3764⟩,⟨(R (R Z538 u15 15) u27 27),(R Z1866 u108 108),Z2859,(R Z3949 u78 78)⟩,⟨(R Z962 u27 27),Z2045,(R (R Z3232 u59 59) u64 64),Z4100⟩,⟨(R u32 Z1200 32),Z2340,Z3510,(R u32 Z1200 32)⟩⟩,⟨⟨Z190,Z1712,Z2654,Z3832⟩,⟨Z565,(R u37 Z1907 37),(R u57 Z2924 57),Z3996⟩,⟨(R Z1038 u116 116),Z2064,Z3292,Z4120⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z2378 u78 78),Z3615,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R u91 Z1424 91),(R u79 Z2421 79),Z3663⟩,⟨Z406,Z1787,Z2793,Z3905⟩,⟨(R u79 Z808 79),(R u37 Z1972 37),(R u57 Z3117 57),Z4032⟩,⟨(R u85 Z1106 85),Z2188,Z3326,Z4150⟩⟩,⟨⟨(R u65 Z126 65),Z1533,(R Z2482 u108 108),Z3722⟩,⟨(R u10 Z473 10),Z1818,Z2837,Z3934⟩,⟨Z921,Z2019,Z3187,Z4080⟩,⟨(R u85 Z1167 85),(R u101 Z2311 101),Z3432,(R u85 Z1167 85)⟩⟩,⟨⟨Z174,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z2615 u59 59),Z3792⟩,⟨(R u91 (R u79 Z544 79) 91),(R (R Z1870 u108 108) u116 116),(R Z2885 u64 64),(R Z3954 u78 78)⟩,⟨(R u91 Z971 91),Z2049,Z3239,Z4105⟩,⟨Z1218,Z2344,Z3517,Z1218⟩⟩,⟨⟨Z292,(R u114 Z1750 114),(R u37 (R u21 Z2716 21) 37),Z3868⟩,⟨(R (R Z613 u74 74) u108 108),(R u37 Z1913 37),(R u57 Z2928 57),Z4007⟩,⟨(R u21 Z1044 21),(R u121 Z2093 121),Z3301,Z4124⟩,⟨(R Z1336 u122 122),Z2383,Z3619,(R Z1336 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
