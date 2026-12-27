import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2610983 : Store4 := (node (node (node (node (node (lf 57349) (lf 6863008549520194945170) (lf 14967070935) (lf 3473761)) (node (lf 7674566190327676371080) (lf 4094124061) (lf 16980484269) (lf 1245212)) (node (lf 15100813465) (lf 1646665) (lf 208915598884972) (lf 131952670539816)) (node (lf 10994736881380318609442) (lf 62128917192721) (lf 3457321) (lf 131955757547606))) (node (node (lf 4630683653) (lf 828761849185206420) (lf 17248821409) (lf 3342701)) (node (lf 46731190509573) (lf 138551150198956) (lf 1080995317913600174) (lf 2031768)) (node (lf 99517413531813) (lf 13490495625) (lf 1720444884832075838) (lf 109963377180726)) (node (lf 12684992677) (lf 1531270608053633044) (lf 3408183) (lf 15436071014))) (node (node (lf 4765048839) (lf 105015642841255) (lf 13208364209916567142438) (lf 3252619)) (node (lf 118207768879251) (lf 21475328048) (lf 1153054011731837104) (lf 11274616867)) (node (lf 56628540203047) (lf 7315496973) (lf 3260675) (lf 15033172035)) (node (lf 11745419407) (lf 16711868617) (lf 3424585) (lf 11745419407))) (node (node (lf 110512261111943) (lf 136901614280857) (lf 1941739) (lf 3539327)) (node (lf 12416458905) (lf 918844288368394372) (lf 1728691) (lf 1925155)) (node (lf 26940786663461) (lf 16040730831) (lf 3178773) (lf 16644636744)) (node (lf 132503030833321) (lf 14698569883) (lf 3490133) (lf 132503030833321)))) (node (node (node (lf 1335429) (lf 1387141674136125460) (lf 193520556818512) (lf 3195235)) (node (lf 1204243) (lf 4094074925) (lf 62129856897103) (lf 12080840756)) (node (lf 319523) (lf 44535120453641) (lf 208915598770236) (lf 100067638165556)) (node (lf 1053944579064430754) (lf 123709085556881) (lf 3195179) (lf 126458870415456))) (node (node (lf 13221568645) (lf 34638307680279) (lf 1892579) (lf 3342703)) (node (lf 10182981046450943836164) (lf 8523341883) (lf 62129856946225) (lf 11274616860)) (node (lf 12148088997) (lf 1679555) (lf 141304224751857) (lf 126456051843126)) (node (lf 15906349229) (lf 1761367) (lf 3522871) (lf 16912449643))) (node (node (lf 11208351879) (lf 855785096552530070) (lf 130857387704486) (lf 3375485)) (node (lf 118207768879239) (lf 811075) (lf 1007715) (lf 12215148598)) (node (lf 96218610196615) (lf 14832738501) (lf 3350935) (lf 16107724912)) (node (lf 1450033) (lf 15101141145) (lf 3195211) (lf 1450033))) (node (node (lf 110512261177481) (lf 4228358203) (lf 1941613) (lf 92368640737296)) (node (lf 1270064576834265106) (lf 56630687899719) (lf 2056315) (lf 2031779)) (node (lf 10920940892388331929636) (lf 16040845519) (lf 3277083) (lf 15033172052)) (node (lf 1080961229026328720) (lf 138553297944780) (lf 3424599) (lf 1080961229026328720)))) (node (node (node (lf 1597575) (lf 103916265447603) (lf 15101321437) (lf 3408231)) (node (lf 10403094675) (lf 8389107757) (lf 69826438291503) (lf 13423018056)) (node (lf 1368227) (lf 12101424440460528091144) (lf 141304224653501) (lf 123157382692916)) (node (lf 7315267629) (lf 6107603027) (lf 3326251) (lf 16644833376))) (node (node (lf 11074183301) (lf 1396149973036711958) (lf 129757540286628) (lf 3457393)) (node (lf 98966046916740) (lf 69823216672815) (lf 13577312605488242360368) (lf 688156)) (node (lf 12148056197) (lf 1794255) (lf 141304157634784) (lf 138550679928886)) (node (lf 7449485359) (lf 1540278906820018198) (lf 3440961) (lf 138554572243056))) (node (node (lf 13356032135) (lf 101717107974313) (lf 62129454243913) (lf 3506557)) (node (lf 12282159239) (lf 1859779) (lf 811059) (lf 688163)) (node (lf 127004935774343) (lf 1695823) (lf 3514795) (lf 1032259)) (node (lf 7583703085) (lf 136353804779672) (lf 3342667) (lf 7583703085))) (node (node (lf 112161729912964) (lf 16845873339) (lf 13429788193594314407980) (lf 109960827043856)) (node (lf 1279055281468424212) (lf 56630687883271) (lf 8523833435) (lf 1335422)) (node (lf 97318121824421) (lf 62127843434569) (lf 3195173) (lf 16107044948)) (node (lf 3557187603) (lf 53332690001999) (lf 3391835) (lf 3557187603)))) (node (node (node (lf 1409359877) (lf 101716973625493) (lf 17248821469) (lf 3539303)) (node (lf 7748434236364146507923) (lf 139100906021045) (lf 132507192058063) (lf 15436284006)) (node (lf 29140078370853) (lf 114912455614661) (lf 1139548160517701820) (lf 16644472884)) (node (lf 7315234829) (lf 14430134419) (lf 3473717) (lf 15772467302))) (node (node (lf 1543577607) (lf 101717107957927) (lf 61029808136231) (lf 3359091)) (node (lf 1252030384766599174) (lf 175926021685296) (lf 141303419363505) (lf 16107044892)) (node (lf 56628003282983) (lf 1679437) (lf 3195139) (lf 688195)) (node (lf 11879702695) (lf 14430036119) (lf 3547567) (lf 16912466044))) (node (node (lf 40134925950981) (lf 136901614297257) (lf 893035) (lf 3408255)) (node (lf 10268893321) (lf 11953868503918561476612) (lf 2056403) (lf 15033172003)) (node (lf 6715398561535624495238) (lf 7449862223) (lf 3211529) (lf 123158724870216)) (node (lf 7583703057) (lf 12765696389844703002650) (lf 3375445) (lf 7583703057))) (node (node (lf 13892968591) (lf 16845856923) (lf 16175177933) (lf 126453501706256)) (node (lf 999903581619568790) (lf 127008023109831) (lf 16846119099) (lf 11274977320)) (node (lf 828759099802173604) (lf 62128917192781) (lf 3309863) (lf 123159664394326)) (node (lf 12550840499) (lf 69825364418639) (lf 3318163) (lf 12550840499))))) (node (node (node (node (lf 9518817198302440767492) (lf 1482805) (lf 1008928926708973774) (lf 3490145)) (node (lf 7674638247921714299016) (lf 8389107771) (lf 9298240007368015970476) (lf 1245219)) (node (lf 15100813457) (lf 57729259987013) (lf 1711436586065690684) (lf 16644374568)) (node (lf 1433773) (lf 101553901350691461298487312) (lf 3506473) (lf 16644751446))) (node (node (lf 9463472261) (lf 846776247694688404) (lf 9445746397716005126304) (lf 3211631)) (node (lf 46732801187861) (lf 138551150149804) (lf 1076488969238724782) (lf 16912679036)) (node (lf 95119098552453) (lf 936859236700815496) (lf 1720444884831944766) (lf 12214501430)) (node (lf 11611185293) (lf 186922681647124) (lf 3424567) (lf 16107044971))) (node (node (lf 10134560903) (lf 100617327796375) (lf 127008828350631) (lf 3449251)) (node (lf 10268893319) (lf 565315) (lf 1085498367919390896) (lf 12080021539)) (node (lf 56628540137479) (lf 12249124497688531337228) (lf 3293443) (lf 15033983072)) (node (lf 16040452263) (lf 14430052505) (lf 3457353) (lf 16040452263))) (node (node (lf 92919001325701) (lf 136901614182553) (lf 1958123) (lf 10201726992)) (node (lf 12416393353) (lf 1630279) (lf 137454121795762) (lf 16107044899)) (node (lf 22542605918217) (lf 14966972615) (lf 3227925) (lf 138551887888456)) (node (lf 132503030800529) (lf 139103322218715) (lf 3539285) (lf 132503030800529)))) (node (node (node (lf 1597573) (lf 1387137825643986964) (lf 23623114846) (lf 3228003)) (node (lf 1543675923) (lf 4094074909) (lf 62129856897071) (lf 12215058486)) (node (lf 417827) (lf 57729796874309) (lf 141304224768237) (lf 109963242962996)) (node (lf 1417261) (lf 132506252353737) (lf 3244331) (lf 15033262176))) (node (node (lf 10000375941) (lf 30239992635415) (lf 15839543492) (lf 3375473)) (node (lf 99516071190675) (lf 4228309039) (lf 13577312605488510992464) (lf 12080021532)) (node (lf 11342749829) (lf 1794253) (lf 141304224751841) (lf 12214689846)) (node (lf 1433647) (lf 52232641372183) (lf 3350935) (lf 1032299))) (node (node (lf 13355835527) (lf 828762948696850582) (lf 127008761233574) (lf 3391869)) (node (lf 118209782161559) (lf 1614019) (lf 1007699) (lf 1597475)) (node (lf 127005338443943) (lf 15906480325) (lf 3416479) (lf 2031683)) (node (lf 3288719401) (lf 16711950489) (lf 3244363) (lf 3288719401))) (node (node (lf 110512261243017) (lf 8254873627) (lf 68727060930637) (lf 98965710602256)) (node (lf 119859250946194) (lf 47833655336967) (lf 8523849851) (lf 16912449571)) (node (lf 10920940888539839889416) (lf 16040714383) (lf 3293467) (lf 15435874388)) (node (lf 1466419) (lf 1826911) (lf 3473751) (lf 1466419)))) (node (node (node (lf 1335443) (lf 101716973740197) (lf 17248821471) (lf 3424615)) (node (lf 14161191059) (lf 8389107741) (lf 110620845065368920025317422) (lf 1245268)) (node (lf 1466531) (lf 12101532526851584983048) (lf 1153060609606910172) (lf 126455917625396)) (node (lf 3020201997) (lf 5704933395) (lf 3375413) (lf 138553498501216))) (node (node (lf 13221666949) (lf 1396146124410372118) (lf 15839297700) (lf 3482023)) (node (lf 1237015) (lf 12819325111) (lf 13577312604388730732592) (lf 14362001436)) (node (lf 6641602578041397330052) (lf 1925327) (lf 141304157569248) (lf 12214845494)) (node (lf 7449468967) (lf 14430134471) (lf 3473729) (lf 16107159664))) (node (node (lf 7305658333200028598407) (lf 101717107974297) (lf 62129454243881) (lf 3539325)) (node (lf 14429905047) (lf 1613893) (lf 679987) (lf 1335380)) (node (lf 127005875364007) (lf 6376005711) (lf 3547567) (lf 1597566)) (node (lf 3288670225) (lf 8255168603) (lf 3391821) (lf 3288670225))) (node (node (lf 11745239183) (lf 12819325083) (lf 13429734148749316948012) (lf 9664364560)) (node (lf 1279055281468375052) (lf 127007486189767) (lf 8523833403) (lf 98967321215016)) (node (lf 92919941079177) (lf 62128917192783) (lf 3227941) (lf 2031700)) (node (lf 3959873587) (lf 69825498701911) (lf 3440987) (lf 3959873587)))) (node (node (node (lf 2483101701) (lf 103915996881045) (lf 15101304993) (lf 3178861)) (node (lf 1220629) (lf 139100905971885) (lf 132507192058031) (lf 1245291)) (node (lf 29139809902597) (lf 13490512069) (lf 1153060608667254972) (lf 138550545711156)) (node (lf 11879686309) (lf 14698569875) (lf 3506485) (lf 131956831289446))) (node (node (lf 4764803079) (lf 101717107957911) (lf 13208364209916567371846) (lf 3391859)) (node (lf 1252047976952643590) (lf 21475344444) (lf 141303419347121) (lf 2031644)) (node (lf 30239321546759) (lf 5436448837) (lf 3219847) (lf 1597524)) (node (lf 12819243183) (lf 999917328870719638) (lf 3342661) (lf 12819243183))) (node (node (lf 40134926016521) (lf 136901614297241) (lf 909419) (lf 3441023)) (node (lf 12416393367) (lf 13758963909) (lf 2056371) (lf 15033720928)) (node (lf 8486285992611741450374) (lf 7449731087) (lf 3178765) (lf 126457259802696)) (node (lf 97318524493969) (lf 14832853203) (lf 3391829) (lf 97318524493969))) (node (node (lf 10035389090457605750792) (lf 9224227824150620029082) (lf 16175177901) (lf 131951059927056)) (node (lf 999903581619536014) (lf 127008023044231) (lf 1135045110511911098) (lf 117659019165736)) (node (lf 828755251310133384) (lf 62128917192777) (lf 3375401) (lf 126458199326806)) (node (lf 12148170899) (lf 12913288357932669026382) (lf 3375457) (lf 12148170899))))) (node (node (node (node (lf 1106053) (lf 33538661834773) (lf 1843297) (lf 3514795)) (node (lf 7674638256168252850312) (lf 68723570860085) (lf 1957999) (lf 1335448)) (node (lf 1335331) (lf 40136939708425) (lf 208915598884924) (lf 138549740404776)) (node (lf 1532077) (lf 132506252353743) (lf 3522857) (lf 138552827412566))) (node (node (lf 10000343173) (lf 846777897163456660) (lf 1859683) (lf 3244399)) (node (lf 46732801122309) (lf 1564735) (lf 1974385) (lf 1245310)) (node (lf 11611218085) (lf 12175328519692063703106) (lf 1720444884026638398) (lf 117659958689846)) (node (lf 15906218149) (lf 1531270608053633044) (lf 3473719) (lf 2031723))) (node (node (lf 11208302727) (lf 105015642742935) (lf 131407143297191) (lf 3187075)) (node (lf 12282175639) (lf 581699) (lf 1153054011731607728) (lf 12080930868)) (node (lf 88859811084653856798556166) (lf 14027432133) (lf 3318163) (lf 15435874371)) (node (lf 16040583343) (lf 16711868569) (lf 3490121) (lf 16040583343))) (node (node (lf 110512261111941) (lf 833265998702641304) (lf 1925347) (lf 9663905808)) (node (lf 6789122479188201341064) (lf 47834058006599) (lf 17249018041) (lf 16107462768)) (node (lf 26940786647049) (lf 16040714439) (lf 3211543) (lf 13422805064)) (node (lf 797232803100295312) (lf 139103322218701) (lf 3359063) (lf 797232803100295312)))) (node (node (node (lf 1204359) (lf 11363464594523139899412) (lf 193520556818512) (lf 3342691)) (node (lf 1812111379) (lf 8389107765) (lf 69826572574799) (lf 1245251)) (node (lf 811043) (lf 44535120437257) (lf 139105067180221) (lf 12080283700)) (node (lf 3288703013) (lf 8855446076609906966728) (lf 3260715) (lf 15772418144))) (node (node (lf 11074117765) (lf 34638307581975) (lf 15839543460) (lf 3408241)) (node (lf 99516071190661) (lf 8523341879) (lf 13577312605488510992432) (lf 12214255644)) (node (lf 12148121765) (lf 1925325) (lf 141304224686305) (lf 131953610063926)) (node (lf 3288719399) (lf 1540282755446358086) (lf 3375425) (lf 1925246))) (node (node (lf 11208417415) (lf 855785096552431766) (lf 130857387475110) (lf 3416479)) (node (lf 12282159251) (lf 1630403) (lf 1007667) (lf 13422362659)) (node (lf 100616656707719) (lf 13758931085) (lf 3449251) (lf 2031811)) (node (lf 7583703087) (lf 16711753881) (lf 3260747) (lf 7583703087))) (node (node (lf 1155085) (lf 12819341499) (lf 68727060930605) (lf 100065222246416)) (node (lf 33537051025429) (lf 56629748359175) (lf 8389615707) (lf 16912769148)) (node (lf 10920940892388331929608) (lf 1712209) (lf 3522845) (lf 876628)) (node (lf 3691421747) (lf 53332690034775) (lf 3490135) (lf 3691421747)))) (node (node (node (lf 1597587) (lf 103915996995749) (lf 15101321377) (lf 3457383)) (node (lf 14161207443) (lf 68723570810925) (lf 110621361578709332567638062) (lf 14362542166)) (node (lf 1859747) (lf 12101532530700077023240) (lf 1153060609606910140) (lf 12080472116)) (node (lf 7315234853) (lf 6107619411) (lf 3391797) (lf 15033417824))) (node (node (lf 13221798021) (lf 1396149973036613654) (lf 1892455) (lf 3506545)) (node (lf 47832446984211) (lf 12819292335) (lf 141303419363565) (lf 15033171996)) (node (lf 1368103) (lf 1794243) (lf 3162371) (lf 13422362691)) (node (lf 4228243471) (lf 14430134423) (lf 3506497) (lf 16913465468))) (node (node (lf 1122313) (lf 136901614297269) (lf 57731273269289) (lf 3359103)) (node (lf 118209782145159) (lf 46734412161093) (lf 1666398938913718322) (lf 14362001443)) (node (lf 127005338427527) (lf 7449747535) (lf 3383707) (lf 13422461000)) (node (lf 7583703081) (lf 6107586587) (lf 3359055) (lf 7583703081))) (node (node (lf 11745222791) (lf 16845889723) (lf 13429788191944845393964) (lf 117657408552976)) (node (lf 855771900466610318) (lf 127008023060679) (lf 16980599003) (lf 100066832859176)) (node (lf 101716705222823) (lf 53331750395977) (lf 3309861) (lf 16912449620)) (node (lf 3691405331) (lf 69825498701903) (lf 3490139) (lf 3691405331)))) (node (node (node (lf 2483134469) (lf 846777897163571364) (lf 17248821457) (lf 3244397)) (node (lf 46731190509587) (lf 103916332548268) (lf 132507191861423) (lf 1925272)) (node (lf 10773096719422698307588) (lf 13490512009) (lf 69826438225983) (lf 12080627764)) (node (lf 12685025453) (lf 981902380672499858) (lf 3522869) (lf 16644882534))) (node (node (lf 2617434119) (lf 105015777091751) (lf 13208364209916567371814) (lf 3424627)) (node (lf 10268893331) (lf 175926021685296) (lf 141303419117745) (lf 16912449564)) (node (lf 56628540153895) (lf 7315529805) (lf 3227907) (lf 14362001475)) (node (lf 16040468655) (lf 16711950551) (lf 3375433) (lf 16040468655))) (node (node (lf 9740061023700435124228) (lf 101716973658265) (lf 876643) (lf 3473791)) (node (lf 10805780629) (lf 13490495621) (lf 1859795) (lf 15435874339)) (node (lf 8486322024707295297670) (lf 100949364644900102929432590) (lf 3326221) (lf 15772221512)) (node (lf 132503030849705) (lf 14832853147) (lf 3424597) (lf 132503030849705))) (node (node (lf 10035389090457605734408) (lf 1548349) (lf 139104396091565) (lf 16644177936)) (node (lf 999903581216882830) (lf 8486466157489772093634) (lf 2072701) (lf 123156577386536)) (node (lf 828759099802173576) (lf 53331750363153) (lf 3408169) (lf 14362173526)) (node (lf 12550856883) (lf 15101321435) (lf 3408225) (lf 12550856883))))) (node (node (node (node (lf 1204357) (lf 1387141674136125476) (lf 193520556818512) (lf 3539297)) (node (lf 7674638256168252833928) (lf 68723570860061) (lf 69826572574823) (lf 11275534376)) (node (lf 303139) (lf 57729796874311) (lf 1711436586065690684) (lf 11275321384)) (node (lf 1532079) (lf 132506252353741) (lf 3162411) (lf 14362329174))) (node (node (lf 11074084997) (lf 1499191) (lf 13060772241828601151522) (lf 3285391)) (node (lf 10182836931262867980292) (lf 4228341815) (lf 62129856946257) (lf 286748)) (node (lf 99517145063557) (lf 1695949) (lf 14093884496544365527102) (lf 123157516910646)) (node (lf 12684992653) (lf 186922681532436) (lf 3506487) (lf 2031851))) (node (node (lf 13355786375) (lf 855785096552530086) (lf 130857387704518) (lf 3219847)) (node (lf 100615582834823) (lf 680003) (lf 1153054011597390000) (lf 12214255651)) (node (lf 100617059377319) (lf 15906513101) (lf 3326211) (lf 15436636262)) (node (lf 16040452239) (lf 16711950537) (lf 3162443) (lf 16040452239))) (node (node (lf 92919001391241) (lf 1116994424494424216) (lf 2056427) (lf 10939924496)) (node (lf 1270046982634954770) (lf 56630151028807) (lf 17181909176) (lf 2031651)) (node (lf 57727112224777) (lf 13893165199) (lf 3277079) (lf 14362001492)) (node (lf 1080961229026328744) (lf 123160135155916) (lf 3408215) (lf 1080961229026328744)))) (node (node (node (lf 1335431) (lf 1387141674136010772) (lf 23623114832) (lf 3359079)) (node (lf 10134659219) (lf 4094009373) (lf 69826438291535) (lf 1597592)) (node (lf 1351843) (lf 12101532530700077023300) (lf 139105067049149) (lf 117659824472116)) (node (lf 4094042157) (lf 5839167571) (lf 3309867) (lf 131956428636256))) (node (node (lf 13221601413) (lf 1396149973036711974) (lf 15168209060) (lf 3441009)) (node (lf 83572884127876) (lf 8523341871) (lf 13577312605488510795824) (lf 13422362652)) (node (lf 11611185285) (lf 1695939) (lf 141303956250849) (lf 16644489270)) (node (lf 4228259887) (lf 1540282755446358038) (lf 3408193) (lf 16644964464))) (node (node (lf 13355901063) (lf 855784546461073558) (lf 1071983720075411622) (lf 3441021)) (node (lf 118209782145171) (lf 1728707) (lf 811091) (lf 13423108168)) (node (lf 127005875314855) (lf 15906480269) (lf 3482023) (lf 16913031292)) (node (lf 3288703017) (lf 123159665246360) (lf 3293515) (lf 3288703017))) (node (node (lf 9887797121270329483268) (lf 12685107355) (lf 62129722466349) (lf 13087408144)) (node (lf 33537050976269) (lf 56630687948871) (lf 8389615675) (lf 1032227)) (node (lf 10920940892388331913224) (lf 53331750412361) (lf 3178789) (lf 1925204)) (node (lf 3959857203) (lf 69825498701915) (lf 3539287) (lf 3959857203)))) (node (node (node (lf 873787397950718084) (lf 103916265447589) (lf 15101305041) (lf 3506535)) (node (lf 14161240211) (lf 68723570810909) (lf 110621361574202983892762670) (lf 15033630816)) (node (lf 1351717) (lf 12101532530700077006856) (lf 1153060609606779068) (lf 131953475846196)) (node (lf 7315365933) (lf 14698602707) (lf 3424565) (lf 15435915366))) (node (node (lf 1105927) (lf 11437260579116744491030) (lf 61029808365607) (lf 3539313)) (node (lf 47832446984199) (lf 105015844192430) (lf 132507192107217) (lf 15435874332)) (node (lf 30239724216359) (lf 1053962173398220994) (lf 3187075) (lf 13423370312)) (node (lf 7449600047) (lf 14967038151) (lf 3522881) (lf 2031742))) (node (node (lf 40134925950983) (lf 101717107875993) (lf 62129453998121) (lf 3383707)) (node (lf 10268893333) (lf 46734143692805) (lf 2056419) (lf 14362632278)) (node (lf 127005875298439) (lf 5302181903) (lf 3178761) (lf 117661166649416)) (node (lf 62125695639569) (lf 8255135771) (lf 3178833) (lf 62125695639569))) (node (node (lf 13892706439) (lf 12550824091) (lf 16980517101) (lf 123154966773776)) (node (lf 999887088542466190) (lf 127007083520135) (lf 16980598971) (lf 109962437656616)) (node (lf 6789194545579406164104) (lf 62127843418185) (lf 3211559) (lf 1032276)) (node (lf 12282405043) (lf 69825364451415) (lf 3211615) (lf 12282405043)))) (node (node (node (lf 2483200005) (lf 846777897163571348) (lf 15101206689) (lf 3309933)) (node (lf 46732801122323) (lf 138551150198964) (lf 131407143362735) (lf 16107372656)) (node (lf 10773132750418740527108) (lf 14027399365) (lf 1720444884832075870) (lf 13087719478)) (node (lf 15906250925) (lf 186922681647172) (lf 3359031) (lf 138553901154406))) (node (node (lf 4764917767) (lf 101717107859607) (lf 13208337187768711561254) (lf 3506547)) (node (lf 100615582834835) (lf 21475344432) (lf 1153054011731837136) (lf 1032220)) (node (lf 56627600613383) (lf 7315497029) (lf 3252619) (lf 14362894422)) (node (lf 12819226791) (lf 15101255833) (lf 3408201) (lf 12819226791))) (node (node (lf 92919001325703) (lf 136901614280873) (lf 1007723) (lf 3506559)) (node (lf 10268876937) (lf 13758931077) (lf 1859763) (lf 15436374118)) (node (lf 1384489) (lf 14027448519) (lf 3490065) (lf 131954818023496)) (node (lf 97318390276241) (lf 14967070875) (lf 3473749) (lf 97318390276241))) (node (node (lf 6493974569610265067656) (lf 4094124085) (lf 16980484301) (lf 9664708624)) (node (lf 10805780625) (lf 7896134315035445444742) (lf 68727732019261) (lf 126455112319016)) (node (lf 828759099802157192) (lf 62127843385361) (lf 3424553) (lf 15772336214)) (node (lf 12282388627) (lf 15101321423) (lf 3440993) (lf 12282388627))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xeb23ddc2e90759 0x1aea3dec2ef07e2 0x190c2ff47bf8516 0x1f0e0fb82488f83) (w 0xeba3e2c4eb0a45 0x132c1cf47c7871e 0x132c29147c98a02 0x1f3632b85e48f97)) (q (w 0x195c2cf47cf8b7a 0x1f4e326864a8fa3 0x4dc11747d58bfa 0x162c08e81810562) (w 0x14f429b853f0ade 0x11223ebc0030a6a 0x121c29047d989be 0x1f7623b85128fb7))) (q (q (w 0x169c29184cd0461 0x17b42a685510cb6 0xe3c1d147df8bd2 0x2ac05680168fc3) (w 0x1f9632b86548fc7 0x1f4c31647e78c92 0x1d523f4c4ab0a02 0x1fae3498773079a)) (q (w 0x1fb61e683cb0eb1 0x1e443f7c3c90ec1 0xf1c34b47ed8fda 0x1fc63f686a10d22) (w 0x1fce2f286570bb1 0xe861c783ad0742 0x17223fac64d0b5d 0x195c2fd47f78c8e)))) (q (q (q (w 0x10343fdc6550ff3 0x155431c84d48ffb 0x97413087028c73 0x200632185968fff) (w 0x200e30a86330bd5 0xc942b486270b99 0x201632685da8b9b 0x1fe42f248078bfa)) (q (w 0x180a404c4090ff3 0x20362da880b8c0a 0x1fd42ca480f881a 0xf5c13580e89023) (w 0x9ae32185dc81d3 0xf5e1d684cb0a3d 0x1c62409c129085d 0x20563ff86f304c6))) (q (q (w 0x16b240bc2ad0a45 0x159405c48198cae 0x206e3e885ac8173 0x1c6240ec2bf045e) (w 0x2086385881f879a 0x18aa411c59f045d 0x209e30788258cae 0x173a414c4770a35)) (q (w 0x604192858f0bf2 0x20b60a6824a9057 0xd5e1ab835b07ad 0xd6e0c085490b21) (w 0x9321ebc7cb0759 0x203415f4591829a 0x20c63268594905f 0x1d36374874d002d))))) (q (q (q (q (w 0x20ce12b82630e5d 0x20d62f086050b35 0x20e61d288378416 0xf343c1483b83da) (w 0xf143ab483d8786 0x103a41fc83d0ec2 0x51c1264841900e 0x206640c86549087)) (q (w 0x1782422c841074d 0x20d41d248478c0a 0x212e12f84e69093 0x2136087811102f5) (w 0x148a427c6570c1d 0x134c1d2485189e2 0x21562c7818090a7 0x5f2412c8250ca9))) (q (q (w 0x784263485782a2 0x20643ed447d88fa 0x216e3e583ae90b3 0x1ccc06380bf002d) (w 0xbcc3ab485d8ea6 0x206c15d485f85f2 0x218e400864e90c3 0x75440e48658a0a)) (q (w 0x14a43c38781055a 0x219e234842c903b 0x1f443244869822e 0x13ac1568505045e) (w 0xd141a3842a90d7 0x984386486d871a 0x954345486f8d26 0x98438448718d12)))) (q (q (q (w 0x12ca438c87104b6 0x8ba439c16910d2 0x21841174875855a 0x1fd43254861855a) (w 0x21aa43cc2bb10ef 0xd2c241487b851a 0xd8c1ef840290fb 0x1a021efc0fb01ea)) (q (w 0x13e4271487f8516 0x220e14588609103 0x3f2442c4d30411 0x115c4394887847a) (w 0x188a444c37b03aa 0x1fde24983250fee 0x154432d85ed07ad 0x8bc2d185a70a9a))) (q (q (w 0x22221ebc2ad07e6 0x15342a7857f0c62 0x22362d885b31117 0xb02447c1170859) (w 0x190c2f448918526 0xeb444ac65b1127 0x13342698817112f 0xb021ebc3f307ae)) (q (w 0x18c443948998516 0x16cc2a6854f0afe 0x190c2e048738b62 0x196c32185a29137) (w 0x227e291822f113b 0x14f2450c05b0cc5 0x228e001858b0c82 0x229623482d30855)))))) (q (q (q (q (q (w 0x10ac21781a50905 0x67c0d2817e914f 0xa6c0c448a98906 0x22b6321857e9157) (w 0x45c25981690c5e 0x22be215842f08d2 0x87c455c2991155 0x22ce23485029163)) (q (w 0x141245ac0710105 0x141245bc54b0c96 0x22ee20788b98faa 0x81a45ec0eb01f9) (w 0x7dc11048bf83da 0x230e1f983ac9183 0x16fa462c5fd081d 0xf3a463c5db0c9a))) (q (q (w 0xc0420288c98752 0x208e2aa88229197 0x23360a788750d15 0x12ca467c1eb026a) (w 0x115c0ea830f114a 0x18c44678687114b 0x15342a7859f0b82 0x17ec2ff86010aaa)) (q (w 0x1a7c1bd844305c6 0xb4c23f842a919f 0x234e23f842c91a3 0x138a46ac1ed045d) (w 0x110c1cb84f5119e 0xcdc468839e919f 0x17f42a585db119e 0x1a7422182cd081e)))) (q (q (q (w 0x1a4c34f837b05f2 0x1a9429488cb0d2a 0x3dc13982b6919f 0x236605988d781f6) (w 0x2622a3c5490a8d 0xb4c409409983f6 0x229446686868a93 0x153c2cf85c10c62)) (q (w 0x17fc30085550a9a 0x233c269840f0bf6 0x14a4352869f06f6 0x153e221813505c6) (w 0x10bc0cf84bb10f9 0x97c094842d02fe 0x7b443d86a49027 0x204c452c68910fb))) (q (q (w 0x1a2c351869d026a 0x132c4338500919b 0x152c2ed864b073e 0x1540b983110b7e) (w 0x1a4c35182e3119a 0x5cc2a488a482e7 0x5ce34586a3026a 0x6c405382930579)) (q (w 0x188c05d84930002 0x14dc29d85610aca 0xc9411b85c70b92 0xe9c1f784d30726) (w 0x17743e28521073e 0x15342cf86550b5e 0x192c32785550a96 0x152423485010c92))))) (q (q (q (q (w 0x1a2426182ad09d6 0x198c43e81e30d4a 0xdbc1bd837d0d3e 0x1a2c0b9836d06ea) (w 0x111409a8435029e 0x1a8c346869b0886 0x6840c440018d26 0x1f0c110821f0566)) (q (w 0x73c0c0417383ee 0xaec16082a9055e 0x13940b98689051a 0x173c2a2858f01a6) (w 0xe9c1c8809b064a 0x1a6c341869d073e 0x15162d786a50d1a 0x138a2a4c2930d01))) (q (q (w 0xe5c27c856583fa 0x11e423d83370312 0x163e34e82d30856 0x152c1ba836f0a89) (w 0x193c2a685dd0c96 0x1a9427585490a0a 0x21c406981728a8b 0xc3c0b382070d12)) (q (w 0x134c04d85450622 0x17742c7839f074e 0x152c2a685bf0b2e 0x1524282864b0c9e) (w 0xb8c1668159044e 0x1a7422180510222 0x1a1c349869505f2 0x1a9427588cb0002)))) (q (q (q (w 0x14820b3c54f0d46 0x168c2a6865b0926 0x151644f822f07ea 0xe7c1d182d7014d) (w 0x188c2a284d303ea 0x162429b853b0ac2 0xa0c14981810b0e 0x192c2808505032e)) (q (w 0x162615684eb0bb6 0xdd41b783ef0fed 0x196446287c50a42 0x21f415685890a96) (w 0x59c0d581530d16 0x10d425286a509d6 0x1a3434d8683026a 0x59e2a786930d46))) (q (q (w 0x18022c4c5490571 0xdec20785ff1116 0x59c22181350d3e 0x232c2a780010d0e) (w 0x59e3e686488003 0x169c2a7c6050bd9 0x168e1f9840a8b1f 0x6223fbc6950d4a)) (q (w 0x17ec3fb486783fa 0xfcc1d685e50aaa 0xbd434a838f0d4a 0xb8c34980010d22) (w 0x1fde2fd840a8003 0x21f61d685e50aaa 0xe3c43e488b87e6 0x232e15688d4914b))))))) (q (q (q (q (q (q (w 0xe8a466c4f509c5 0x176434088cf8146 0xfcc1d685e50aaa 0x236e349838f05c6) (w 0x236c27383d710e1 0x236e000813505c6 0x1a7c0ea888d0b11 0x162634884690982)) (q (w 0x22241b684c50d3d 0x152c2be862d118a 0x13ac2c485010c96 0x3f22c4c2ad0d22) (w 0x138c108851707ba 0x7542a2421189ea 0x172429d82bf0c46 0xfd42aa83250b5a))) (q (q (w 0x8bc44f859f07de 0x1516156868d0d36 0xafc31181d50925 0xfd419285c90a76) (w 0x16bc291852107de 0x176c2aa854b0caa 0x1514269839f0bb2 0x84419b833911a2)) (q (w 0xab4346869b0d3a 0xe7c169842e8423 0x167c10985550bb2 0x1334274822f09c6) (w 0xb3415682110996 0x6fc0dc85890d46 0x1a1c0ac81ab0382 0x1a24438825504be)))) (q (q (q (w 0x14409a8111086a 0xbe43498443088a 0xedc1dc83b305ea 0x427388db0d2a) (w 0x4d443f88608357 0x13ac282421183da 0x14ee1bd840c8427 0x84635282110355)) (q (w 0xdec22b88730581 0x1f54207454583aa 0x13d435185010aab 0xdb41a38469066e) (w 0x13a434e84c50982 0x62427b86a2868f 0x12fc234819f0a06 0x192c301840f06da))) (q (q (w 0x16bc2da854b0aa2 0x1a7c1a381c90582 0x1a7422281350a8a 0x53c34382f50d22) (w 0xbe40d5815310fe 0x138c27482cd0222 0x41d984e70472 0x1a2c22188db0d2a)) (q (w 0x1412000c6a50422 0xaea0d5c28d0c92 0xe7a108c40b101a 0x201c205434789a6) (w 0x13061c783ac8767 0xaea2a2c8790a09 0x167e10485899022 0x102a32ac37b081d))))) (q (q (q (q (w 0x75415f48119172 0x6e40ba815890e7 0x21e643b850282eb 0x8ca43dc1ed10f5) (w 0xf5c39648898b1e 0xb8c1eb8722911b 0x11b4281489f826a 0x231630285c49173)) (q (w 0x23460b683150b06 0x236e0ea845706f6 0x81a254c4a90a05 0xe0420648dd911e) (w 0x17f41b6840e91bf 0x238e135864e91c3 0x11a41698501074e 0xe8a472c42d085e))) (q (q (w 0x1784473c5050996 0x166c2a685510c9e 0x14f400145518b2e 0x17741d1453d8a7e) (w 0x193c269853f8a9a 0x15362a885050412 0x165e23481170865 0xe3c1d187f31185)) (q (w 0x25404b80fc91d3 0x2202475c4fb09c6 0xd6c3144881872e 0xdb423484c291db) (w 0x5c60b8843291df 0x171c29b861b08e5 0x219c12448f1864a 0xe9a479c11102a6)))) (q (q (q (w 0x7dc10e48f58136 0x15fe3e0857e91ef 0x16a22c2c5530b09 0x1f0611785a98aa6) (w 0xc5247cc1fb002d 0x167247dc37b08ae 0x228c0c045538aa6 0x87c09888f88b3b)) (q (w 0x4b447b48a3844a 0xa41a582e091fb 0x4a4409842d085e 0x240612a88c091ff) (w 0x1334481c5510411 0x162e2c58180920b 0xc92483c4d1045d 0x49c47c45cb8b96))) (q (q (w 0x142247cc225043e 0x132c282490990ee 0x152c2ed864b073e 0x18c631986309217) (w 0x103c259890d8c02 0x1ee429487b2921f 0x244e14586ae9223 0x87a48ac031043d)) (q (w 0x18cc2e149178342 0x246646383a48b87 0x246e1bd83810ce1 0x24762a585db074d) (w 0x1f0a48fc25511ed 0x1204216492184aa 0x249616983a49247 0x13342914927885e)))))) (q (q (q (q (q (w 0x24ae47f81589253 0x14d629b85350005 0x14de2a585db0745 0xec22c0c6330b01) (w 0xfcc45248899112 0x24b614586b2914b 0x1afa497c2d3073d 0x229438e49318516)) (q (w 0x1ab41eb86be9267 0x24de29b85ae926b 0x230a0bac11102e9 0x1fd42ed4939871e) (w 0x1fd614588cf0582 0x23b249dc1a90539 0x148c0db84930552 0x24b4430493d8a3e))) (q (q (w 0x1592496c72503da 0x1e0249fc1890a16 0x22ac47c494186f6 0x23e6088814b04be) (w 0x4440ac81f71161 0x250e09880169163 0x15124a2c3f30eed 0xf7a4a3c4eb055a)) (q (w 0x8cc15289498166 0x1334282494b845e 0x1654325894d8412 0x16bc15d454b8a96) (w 0xbe44a0885e8b2b 0x217e3fc88c28c97 0x250637d83f30e0d 0x1814148865f1279)))) (q (q (q (w 0x13ac20586031022 0x166c4a6494f87e6 0x2034207494d8ca2 0x1c2c1bd82bf101b) (w 0xf5c156870f05ea 0x14a438b871d03aa 0x21c413088150e36 0x254600082e3026a)) (q (w 0x115c18782d3115d 0x53c2de86f303aa 0xf5c2f287090cae 0x1c5c38e88c306f6) (w 0x1c6c3878529071e 0xb8c09a88210e1a 0x254e00083c50886 0x1cb449c837b1011))) (q (q (w 0xf5c1f987230e42 0x255e07f808492ab 0x236c02a805b0cfe 0x24443b2870712b3) (w 0x7ac110495b92aa 0x20c038802d103a 0x236c02a805b0cea 0x20fc37d87810e4a)) (q (w 0x14a41e683c512b6 0x22c40c181b902a6 0xccc171813511f2 0xbfc1b3835f064e) (w 0x4443f183cd078a 0x2076166800100a2 0x60c0c382a11145 0x23fc08887e302b2))))) (q (q (q (q (w 0x42218051059a 0x138c05f839c91f3 0x62413682710f86 0x54c480821f0342) (w 0x1f8c40e88f903ee 0xbfc199833112a6 0x4444a883c5079a 0x42218051059a)) (q (w 0x1c3c1eb871c903b 0x139c1e2887104c2 0x41718135103a 0x1af405188e8903b) (w 0x13dc3ba87850f72 0x23fe1e2800091f3 0xc3c49c837b1221 0xe7a4a8c5bf0bce))) (q (q (w 0x25442edc64d0bb6 0xfcc4044951871e 0x254422b89111272 0xe7447c84e292a3) (w 0x62409981fd000e 0x229c215842f08f6 0xb8c088895105a6 0x20741018443059a)) (q (w 0x53c382878502a6 0x176446786bc91f3 0x244449c85e50cae 0x1d8c1c788f906f6) (w 0xbfc19883270f0a 0xb8c47f8051059a 0xe7449f48f9903a 0xd4003842d1246)))) (q (q (q (w 0xe74271493f85c2 0x62409981fd000e 0x10ac217850b0902 0x254e02d88da92a3) (w 0x1bec41f87810cea 0x24fe49f895092b7 0x54c101811111f2 0xb3417f8331064e)) (q (w 0x53c22188ff00a2 0x24fc3ba48f9903a 0xbfc193833111f2 0x144166811111fe) (w 0x20740a781530406 0x412d84e70886 0x24fe1e6800091f3 0x23e419983c505fd))) (q (q (w 0x402882cd127e 0x24fe32b857a91f3 0x254637a83d70df5 0x2552446c88d0f01) (w 0x4d449682e3026a 0x413184e70a52 0x24b647f88f9103a 0x15402d89570cd9)) (q (w 0x25561eb872111b6 0x20c457802f05c1 0x115c02a805b0cea 0x25543ab864b11b6) (w 0xb34171888d03aa 0x192e1b3835f064e 0x192c446c5290989 0x24b40ac89510372)))))))) (q (q (q (q (q (q (q (w 0x110c1718111026a 0xd7c47c8001088a 0x14416688ff05fe 0x22be0f6894a8c97) (w 0x18142f688d90761 0x1ccc17188af0b4e 0x24d2457c787071e 0x23661c785e1119e)) (q (w 0x19fc49a81d91131 0x236430285b501fe 0x4d40a58777115e 0x2074000840505c6) (w 0x256244cc78711f2 0x22640ac87070372 0x44409a89110eca 0xd8c47c800105c6))) (q (q (w 0xb3417f836706be 0x254c33f489980a2 0x1c1c44680850f66 0x5d43b280e101c6) (w 0x192c44c84e704c6 0x23fc17f835f06ce 0x14416682e3026a 0xf3447c8001088a)) (q (w 0x7b4441464b8002 0x19fe39881350d7a 0x21061c78841119d 0x1af43b1837b0eea) (w 0x19fc48883cd0f0a 0x440e88f90c96 0x3ea325c001078a 0x7040df867f86c6)))) (q (q (q (w 0x38406d815905fe 0x139c13183c5079a 0x14416681110c96 0x240a325c8f90002) (w 0x81a40ec2970146 0x28c2a645898b12 0x41e286b3052e 0x13ac1f988838c96)) (q (w 0x434476488d8c96 0xd540db84d50926 0x65c2538285040a 0x101c28f87c508b2) (w 0x196c31f85010a0a 0x190c30286490bf6 0x17942f485ed0cae 0x13ac1c7893911d2))) (q (q (w 0xb8c21a888d1106 0x2042142c64b09d6 0x192c3588355852e 0x129e142864b09d6) (w 0xfcc2f2c3c50ecd 0xa160008285094e 0x9de13c827709c5 0x7b43bb881d0d7d)) (q (w 0x18144a642798e66 0x129e46780a30bc2 0x17861c786bf052e 0xa141e287770f0e) (w 0x129a142c64b0002 0xb02253c28d071e 0x103c30186050b6a 0x180e0e982c08bd3))))) (q (q (q (q (w 0x8de11b858f0761 0x1c3c38682e31265 0xa82142c28511fe 0x4c4110458f8342) (w 0x60c0c382a09107 0x10142528532911b 0x1dda44cc64b09fa 0x192c21a8899129e)) (q (w 0x14416682ff06a2 0x1b443b688ff0ece 0x228a3b6c001079a 0x21ac39248998222) (w 0x17741cf838f0f0e 0x10bc32782d30c86 0x14cc26184690a12 0x9f427e81eb042a))) (q (q (w 0x1f8c4a18220842b 0x6fc0a9821511d6 0x110c09a81870372 0x22643b683670662) (w 0xbfc199836306be 0x4443f188ff079a 0x13f427282850002 0xb340288445080a)) (q (w 0x2541ce42158c96 0x9c413684e311e6 0x7dc48081a10312 0x24ac22182cd0222) (w 0xccc1988899042a 0xa143f183cd05fe 0xb3408888ff09ca 0x13f4000844300a2)))) (q (q (q (w 0x61415142158c96 0x98c2734285853e 0x1440888159053f 0x139a151c2150002) (w 0x854000844384b6 0x1ddc44f85e48bbb 0x214452895a8edb 0x139c1e280e101c6)) (q (w 0xf3417f835f098a 0x4d416682e3078a 0x52c028876d0382 0x8542ee82a30372) (w 0x1c72071c4450002 0x38c273826104f2 0x432582150bba 0x38e1e587948003))) (q (q (w 0x1a9210ac25509cd 0x9e600080e381c6 0x10bc151c34b0859 0x177623484ac898b) (w 0x922325c8e3073d 0x14123b6c25b018a 0x28c3f087e391c6 0x13242934899852e)) (q (w 0x133c21d489f8876 0x66c10e48a38762 0x22be0cf851509b6 0x147a3f1c7e30745) (w 0x209425848d9890e 0x23a6321865a91b7 0x112a475c52f09cd 0x245448f48ed8852)))))) (q (q (q (q (q (w 0x33c3a648f983ee 0x240e3f983a291ff 0x181430b49158f8e 0x110440183b09257) (w 0x171649585c4925b 0x144125492b887e 0xd942504933809e 0x123c248882a926b)) (q (w 0x252e267843e9287 0x11223e7c7cf0625 0x190c317494d8852 0x254630984ad129f) (w 0x10f24a9c62b0961 0x1fcc1d8495192a2 0x1fce1c782e90fc2 0x13443028617087d))) (q (q (w 0x8de1d882370bda 0x184a2f6c8e30a0d 0x18cc30a48e391d2 0x183e49f860e8c2b) (w 0x88410f826d0b1d 0x17064a785c08b1f 0x18ce01280270449 0xe8a474c4770a29)) (q (w 0x11c225493f8136 0x25561f580fa929f 0x10b44abc4df0439 0x256e26f822092b3) (w 0x8da2a3c5470005 0x70c123495d85d2 0x1f0c0df824a92bf 0x2064292496183ee)))) (q (q (q (w 0x13dc4b0818892c7 0x245e48b822092cb 0x9324b3c9190625 0x19ea4b4c135054a) (w 0x138a4b5c1d503a6 0x2b4441496d84e2 0x16de2dc85b692df 0x70407d4971857a)) (q (w 0x14624b9c2b5049a 0x66c0f3497589d2 0x5ce4b0817292ef 0x75e33181d70d3d) (w 0x25e624382e91259 0x25ee0068005015d 0x184a4bec8e30a49 0xdfc33146138c86))) (q (q (w 0x11e416d842a92ff 0x260e21484469303 0x148248ac38f1229 0xa4c357498589d6) (w 0x16dc15f49878ec6 0x80608982009313 0x128a233c46709f5 0xb3417e44a388c6)) (q (w 0xbfe16682fe85fb 0xb821cec2cf0739 0x4440ac42e18596 0x576088815c82b3) (w 0x12820adc11102b5 0x118424144a188c6 0x4ce08781328907 0x11d227dc4631269))))) (q (q (q (q (w 0x1164239447588b2 0x11c622c847088e7 0xb620a2c1090289 0x116c24a42d98586) (w 0x125e22d8496892b 0x109a249c45b0925 0x41c08e442788ba 0x47e083811e823b)) (q (w 0x217242bc06110ad 0x95447c485d8de2 0x22be14d88ae91f3 0xd5a454c4611151) (w 0x11444bc435787f2 0x250e22d8942926b 0xa3ebc1070fad 0x14e400145438a86))) (q (q (w 0xe2a080028a73 0x6022a0c5870301 0x171c19241818b1a 0x16362e483248b0f) (w 0xc922e3c5cf0649 0x174c1a143258ba2 0xd762ea835c8687 0xf622e4c5f107b1)) (q (w 0x17cc1ec45cf8bea 0x1746305842687b3 0x109a2e9c60d084d 0x18ec26a44278c12) (w 0x17c631e84d48bab 0xd7226ac63f09a9 0x19341a1435d8cae 0x172632685c88687)))) (q (q (q (w 0x17c22eac64d0ba9 0x18142af45f18c86 0x173e30285ce8abf 0x15022b6c5b90ad9) (w 0x19142c345418c8a 0x15c632385708b0f 0x163229cc6470a71 0x191c213458d8c8e)) (q (w 0x158e3208562884f 0x17422b9c6410ae5 0x189c00145b98c82 0x60631381808007) (w 0x150a2b5c5f90ad5 0x17e42e345438bf2 0x15762d5855c8b8f 0x5a197c32f002d))) (q (q (w 0xb2c00b42cf859e 0x16ae36580168597 0x5a166c2cd002d 0xca400b42d185a2) (w 0xcd619a80168653 0x5a2e8c737002d 0x1d3c00b45f38e76 0x17e63a980168beb)) (q (w 0x5a302c749002d 0x1c7c00b46098e7e 0x18363a380168c17 0x5a313c68f002d) (w 0x19bc00b463b8e86 0x5600a8336802f 0xcda005c00b066d 0x4142d540118022))))))) (q (q (q (q (q (q (w 0xb4608a82d0866f 0x109a2d5c10d0ba5 0x4342dc4427821a 0x174636785d08b73) (w 0x17d22e9c6d30be5 0x1bc42fc45f38dda 0x17e637286048beb 0x182a302c6d70c11)) (q (w 0x1b7c30646098d92 0x183634286268c17 0x5a313c6db0c75 0x23cc12640178cce) (w 0x7c40f7859c8c77 0x18f610782090236 0x2c00880150e99 0x2fc3a6463f8f4e))) (q (q (w 0x53c2254641818e 0x19162d482308c87 0x10b40fc847b0541 0x4a44ad82250442) (w 0x4a40fd82208c8f 0x1c2c17487128c9b 0x199e09382208caf 0x1f7c3e3466f83ee)) (q (w 0x1b260a784488d1f 0xc5a365c0310439 0x214c104431786f6 0x1532372c831100a) (w 0x4fc2ce454d920a 0x4d40b441398272 0x1c7e1f788508b3b 0x1cde1b983790649)))) (q (q (q (w 0x12b239dc1d50581 0x5a239fc45908b6 0x11d23a1c109020e 0x102a3a3c5c70c3e) (w 0x1c7e1f7871f0ff6 0xe8a3a4c1f50461 0x17ec40287e50f96 0x25da3a7c40b0bfa)) (q (w 0xd340384753837a 0x214e09e843e90a3 0x17d2479c13b0465 0x24163d6800b0022) (w 0x14124bcc45f0a01 0xa1e143898b89de 0xe7a47fc0d511fd 0x175a4c6c2c70586))) (q (q (w 0x70c45545d78b0e 0x10fa4c7c11108c6 0x11644bc499189a2 0x424083816a92f3) (w 0x63e0c785089327 0x10ea141c2831315 0x136c28b498b86b2 0x116c28f49958446)) (q (w 0xd4165499788be 0x266e00f816a9333 0x63a4cec4730a01 0xa94291418f8322) (w 0x26660878998933f 0x124a279c4f30a41 0x73c42a49a18c52 0x54c22449a38396))))) (q (q (q (q (w 0x4430249a58936 0x269e3bf80150016 0xe7a4d4c5b70575 0xacc0c449ab8722) (w 0x258e4b182be935b 0x5b24d7c4f70a31 0x13d431f460f8c1e 0x26ce15888549363)) (q (w 0x14524dac611087d 0x13ac40849b789ee 0x26ee00889989373 0x15124dec5a90c31) (w 0x21e415d45458526 0xfd41f785c690f3 0xfd41f785ca937f 0x270e40283a49383))) (q (q (w 0x24163d680151209 0xb024e2c4850a49 0x2426148846d1212 0x112c22381c302b1) (w 0x27262d682be938f 0xe8a2bfc57f02d9 0x273620589cb900e 0xafa365c6cb043d)) (q (w 0x147a42cc4eb10b2 0x262a3fdc40b0ff6 0x263439c498b85ce 0xaac0a0822e8e73) (w 0xb0c1878734931b 0x9e422449cf858a 0xa342814279888e 0x121c27587e893a3)))) (q (q (q (w 0x274e2ea86588fd3 0x253a4eac65f0a49 0x1fe41d7494f808a 0xba443e47f98816) (w 0x13ac45b865893af 0x70c222815a93b3 0x1574037444580a2 0x7641c0890e8abb)) (q (w 0x1224173843a93b7 0x2776243852485cf 0x12c44efc90d081d 0x204426587f893c3) (w 0x27964ad842e93c7 0x233a2aac5550a11 0x252c3dd49e7900a 0x11ec096842c9297))) (q (q (w 0x111c000844893d3 0x121c2a789d48003 0xad43b649d58f76 0x27b6214842c93d7) (w 0x101c264830b087d 0x242c30a85fb0a0a 0x179c2f587cd0fa6 0x27be174838f0f76)) (q (w 0x11a44f8c4290855 0x1f4c485850905a6 0x257e0e2895e93e7 0x139a4fac15711d9) (w 0x1340ad49f78a52 0x27ee214800093f3 0x1234172835706b9 0x10ea1abc7e50f9a)))))) (q (q (q (q (q (w 0x2094255435d9006 0x1f3442788a293fb 0x27fe2de83149147 0x2806126804901f5) (w 0x1fe2501c38f1269 0x1422502c3ed072a 0x281e23586550faa 0x63e148818f0581)) (q (w 0x2826084810b045d 0x251a505c42909c5 0xab43ef4a0d8526 0x12a429047df87e6) (w 0x16bc32c86490572 0x7b414685d50c72 0xab427582c9058e 0x283e24289fa8953))) (q (q (w 0x192c1094a118a4a 0x20d4104464b8526 0x1be2ad806e9427 0x892179c2f3088d) (w 0x8222adc25d0252 0x6940994a158146 0x191632285ee942f 0x87a50cc5b70581)) (q (w 0x164c1044a1b84c2 0x19c0724a1d8c72 0x74c15f4a1f81fe 0x288e27588169443) (w 0x10b2512c1ed0ba9 0xb842174a2788ee 0x2842515c8d31453 0xab41184a11855a)))) (q (q (q (w 0x9842734a2d83da 0x28c610b842c945f 0x28ce30c85a910e9 0x288a1ebc13d07ad) (w 0x30c0724a3587e6 0x26de23b89b6946f 0xe9251cc429085d 0xa2c2cf4a139426)) (q (w 0x22e614888b89477 0x28f60ec837f0961 0x273a51fc1a90905 0x114421d8617118a) (w 0x1d2c1e5868c8c2f 0x273e0ea84b0918b 0xb2416284870c2d 0xcc11246178e6a))) (q (q (w 0x10b446982e10a22 0x1cd612f8129085e 0x1d42520c7fd0a49 0xb1c16287cd1186) (w 0x23143a083c50e7a 0xb142ec8738858b 0x5b2162c74b0d1a 0x285c21542c7826a)) (q (w 0x1ce626e868d885e 0x28623a8c14f02f5 0x53c12548c583aa 0x26261528988942f) (w 0x286609480ab0441 0x2302521c1a30265 0x174a522c2510252 0x1dbc008800b002a))))) (q (q (q (q (w 0x2ac05685d2948f 0x292e0de84a09493 0x293609481f90439 0x684527c0350265) (w 0x135c2168a518856 0x14a423b88290a26 0x294e21486429053 0xb9a3fdc4eb0ff5)) (q (w 0x2942a342e788a2 0x543064a55813e 0x295e34e800b0022 0x932139c27301d5) (w 0x8c0bb4a59818a 0x940bb4023805a 0x9cc07b40318062 0x13ac14b850484e7))) (q (q (w 0x2976056891694b7 0x15cc05b88f30239 0x15ce42a858b0a86 0xa5410381950a11) (w 0x284214ac7d31062 0x1eec36e85a90cc2 0x169c2a7838f07e6 0x153c3e348f38dde)) (q (w 0x42c1c783f309aa 0x18e43fb4a11821a 0x1b5436883f3071e 0x43408584eb078a) (w 0x294c4c986c094bf 0xb8c1cf83050606 0x24e43dd86c70dba 0x161440287cd10ea)))) (q (q (q (w 0x181c2fe85fb0b52 0xe3c1f9810b0212 0x1b441bd83f3081a 0xf341e286cd0daa) (w 0x297c37585290dc6 0x27263e889c89327 0x1b624c9c9930ddd 0x1b424c9c9930796)) (q (w 0x23ce1e686cd11e6 0xcda52fc2931021 0x7dc06380bf12de 0x87409689ac866f) (w 0x1b8408282b51156 0x1a0a4b7c25503ee 0x9544b78921066e 0xc60ce8030866f))) (q (q (w 0x25be40287d311cd 0x10fa4d6c02502fd 0xf2c3414a6185d2 0x176404d87e094c7) (w 0xe3c059863902e6 0xf1436886d51422 0x43437081050216 0x1bbc275868304aa)) (q (w 0x298c36c83370dd6 0x2b433741058dce 0x940bd433784a2 0x54c4a6466f824e) (w 0x1d0e0ea87428dc3 0x1b9a4a6c47713d9 0x1b52508c6830796 0x4b44914a658782))))))))) (q (q (q (q (q (q (q (q (w 0x139c130868294cf 0x4a44ac4a698dce 0x1b9c29486e292b3 0x169430a843d090e) (w 0x434085810910ea 0xf0432a86cc94d7 0x198429283f30daa 0x21d42d385a91016)) (q (w 0x284436c810b0212 0x29a415685290dc6 0x1b6450781050d8e 0x29ac36e86e71422) (w 0x29a408286c70dde 0xafc40d8a0894d7 0x14941f98a649413 0x1b6422884870d9a))) (q (q (w 0x29a429486e31422 0xf04214873494cb 0x23cc3414a6d94d2 0x284436c8a6d0daa) (w 0x16a43308a650dba 0xab4084810b10ea 0x1b7653581050d8e 0x1b7436081d51411)) (q (w 0x29a437385290dc6 0x1bbc08286c7055a 0x23ce4be843c8dbb 0x21d4156889d0a41) (w 0x1b1c085810909d6 0x25f636e86eb020a 0xa4508c34b05c1 0x72447786e294cb)))) (q (q (q (w 0x282432a840f0a02 0xab427583c10d9a 0x1b74375897d090a 0x169c40585a10fa6) (w 0x41436386ef10ea 0x1b622d3c1090216 0x17522d3c5a7077a 0x23be086810b071e)) (q (w 0x25f627583f30a3d 0x205a366c3cd0d99 0x13ac1f988ef0cb2 0x1b5408286c70dde) (w 0x1bac53186d90b4e 0x41637386d10dba 0xbfa2d3c37d081d 0x1b7622486d986ca))) (q (q (w 0x48e031812302fd 0x1b0c085881d0d4d 0x1f72353c6d1020a 0x232c37748ef8a5a) (w 0x282608286c30212 0x23a437184570e85 0x20c42c0820704fa 0x42c50485a10b4a)) (q (w 0x41e08286c3020e 0x175437785a11195 0x434085810909d2 0xe3c08381050d86) (w 0x1b9c36686a70dd6 0x1b9c13186c10d06 0x41637384e70d06 0xe8a083c25909cd))))) (q (q (q (q (w 0x1a0a084c59b108e 0x41436384e704b6 0x264c34141058dce 0x41636886e7020a) (w 0x1752085c5530c31 0xf14341410d89e2 0x5aa082c1050daa 0xd4170461980aa)) (q (w 0x41608286e68d07 0x16aa2dcc2c90b71 0xb2421345ab8592 0x109e12e8a188593) (w 0x2422353c4590e8d 0xfe41ab46c183a2 0x109e0fd842686af 0x19f21abc37106ad))) (q (q (w 0x26ea361c70300d2 0x228434846c7802a 0x162c4a185b88d9b 0x147c0cb81b704d2) (w 0x197c4bc85010f8a 0x153c3e985d50b92 0x2d404687c70bce 0x4141c782c503ea)) (q (w 0x6dc134858a811b 0x14043e2851f032e 0x153c3e9865f12f2 0xbac05b83b10bce) (w 0xb142b085630a6a 0x9a44d94563820a 0x25e428087c5032e 0x179c2a787d30cbe)))) (q (q (q (w 0x65c2c545b9820a 0x196432489970a02 0x9a415885d50c72 0x173a2e4c1050452) (w 0x81419280a701da 0x197c3e985d512f2 0x16ac2e485230cb2 0x16e41d682e505d2)) (q (w 0x2dc29e85430a8e 0x8160828563058a 0x171c1ec80ed01cd 0x150430d8473091a) (w 0x147c0cb82690562 0x15ac4bc85010f8a 0x224c2dc87d30cbe 0x8143e385e70a9e))) (q (q (w 0xb5c1c782c5011a 0x18e2046c10505aa 0x2d411485470b56 0xebc3e282eb05d2) (w 0xb143e687e5075a 0x2341d140e7820a 0x39c32485d90a0a 0x16aa046c38f05ae)) (q (w 0xac40cb84d506b6 0x1414174822904d2 0xebc3e289970a02 0x1f343f28651075a) (w 0x2341cf85d9108e 0x83a046c105071e 0x145413e83a3106a 0x3b61a5851a81cf)))))) (q (q (q (q (q (w 0x10b4102c3490d05 0x133426987e28453 0xf66483843c8563 0xfea26ac2e90875) (w 0xec21fdc58d0bee 0x7d4119450185d2 0x15840534563816a 0x47a053c1050a6a)) (q (w 0x15bc08f456b831a 0x30c05e86268b73 0x2d405b80a68b93 0x6b40d984b08b9f) (w 0x12c40c886a6835b 0x1ff446c44ab8956 0x1b4614885048bef 0x8c4117803d0175))) (q (q (w 0x1b5646d85248177 0x1b8e27883f70a3d 0x18f2373c1051279 0x41409c463d820a) (w 0x14d608285348273 0x14e2001c1050005 0x4142a34539820a 0x14f6082853c8a8f)) (q (w 0x21522a1c1050a85 0x4141ad46eb820a 0x162e082858a86b7 0x6022a0c1050a81) (w 0x4144154181820a 0x1d0e08289a28ddf 0x15ca3a3c10514a9 0x5340be4105820a)))) (q (q (q (w 0x19c33c457380be 0xf14349482b8d32 0x14a43b848558ece 0x14a408348a18eea) (w 0x150c2bc814491b7 0x24263ec824a920f 0x1a6449ec3cd0eb5 0x1b2621486c89287)) (q (w 0x1982251c4a30985 0x51c0c449939352 0x268e26d84f70496 0x26a608e85430ae9) (w 0x1b524d9c1070e61 0xdec25849bb86f6 0x1d3e1f9874e9413 0x189a4e6c3ed1399))) (q (q (w 0x1e3400a800b0022 0x28662a383248023 0xaec16082a70e85 0x18cc0fd860c94ab) (w 0x11dc2634633843a 0x3b61a480ec94c7 0x145428d84f507cd 0x5f4032860c8a37)) (q (w 0x9c0bc406590ae 0x25fc348485782fa 0x94c4b0497f8d3e 0x82400f89a894d3) (w 0x4bc21949a9840e 0xbac3a385aa94d7 0x14e405c4a6d85d2 0x60c0c3829c8173))))) (q (q (q (q (w 0x29c612888f694df 0x172a053c08b014d 0x219a2e5c3f107da 0x9641268249028e) (w 0x2b4129888290cf 0x28561458a1494e7 0x10b253ac2d51431 0x1184196842b0d06)) (q (w 0x11c17f432d88ca 0x11240288446808f 0x92a230c46508c6 0xfcc0464a778196) (w 0x4f446a4a7989d6 0x29f627587da94f7 0x92253fc46d0ddd 0xc3a4fcc24713f2))) (q (q (w 0xcc1704a8185d2 0x10b4527842a9507 0x13c02588bc949f 0x842e7404f801a) (w 0x43d345cf873e 0x22f623284630f1a 0x2a161de83c705fd 0x118c3d38461088e)) (q (w 0xcce45e84650666 0xc8a230c25714b1 0xf1c1964323897a 0xba4452432d8f4e) (w 0xf343bf875d08c7 0x1e341998799078a 0x9fc144835a8667 0x12f6152846088cb)))) (q (q (q (w 0x1e9c3b783330d39 0x1eea196c32d0f5a 0xcce3e687e50f96 0x8ba34ec2e91295) (w 0x16a4427875d9322 0x1dfe04f80b88edf 0x1a763e6884f0d39 0x1bba3c6c35b0c51)) (q (w 0x213c26a47998916 0x10342fb85fb0992 0xfcc243837b08a2 0x8c404589a88bef) (w 0x50c0f68a7b0412 0x13ac14688cb1172 0x1f4c33085530b52 0x1e9e1568a7d0cb2))) (q (q (w 0x101a3d6c1351195 0x13523e5c37b07e6 0x225c46c4827904e 0x133c30984d49173) (w 0x121c46c88b90cb6 0x243450448b985d2 0x29f440c82b8917b 0x252e0f9822e921b)) (q (w 0xe0a4c8c139087d 0xdd420743838bae 0x296609a82468baf 0x162e2c5813b0a79) (w 0x2362543c1d50571 0x26c5224a8989d6 0xabc15486ea9517 0x2a3e2438440951b))))))) (q (q (q (q (q (q (w 0x10f2530c13514c1 0x121c46c8a918992 0x23540b082069527 0x16dc2d485530572) (w 0x2ec001856682c3 0x2ee01482e08007 0x233a2b3c2d7074d 0x201454aca1509a6)) (q (w 0x29429e4a978aa6 0xd641a984b09533 0x106020816a86a7 0x5b254dc4870955) (w 0xab42904a9d83aa 0x5ac2b5816c953f 0x116422f89d08ad7 0x2a8e21c85249543))) (q (q (w 0x2a960ab80ab0c4d 0x2a9e16b82e51431 0x2aa6549896913b9 0x112a4b2c32d12c9) (w 0x267c1244aab82ae 0x644cd499f89d2 0x6400f816e9337 0x2ab616a83248033)) (q (w 0x2abe08c8289041d 0x1dfe16280a50efd 0xfc558c2c50171 0x29b427886389567) (w 0x27c1c782d5154e 0x2a9e051868094db 0x16aa55ac0a30d69 0x22c5584ab78a8e)))) (q (q (q (w 0x2ab6556839e9573 0x5aa020c03b0081 0x1041d8803d0072 0xb60168a428073) (w 0x4f453d851d0881 0xbac02b83128083 0x2aee09e84409487 0x15aa3a4c0b50e91)) (q (w 0x2dc09d83b10076 0x4ca01dc5710a72 0x754259456b8902 0x62619681888ae3) (w 0x5ca31dc32d0c75 0xcb44094173865a 0x229e19688a69027 0x22aa458c32d1161))) (q (q (w 0xcb400548ab865a 0x5619680148017 0x219a363c32d0d8d 0xcb44d14867865a) (w 0x18e60f98638865b 0x125426881b7045d 0x6de09e8abb087e 0x18e208fc195023d)) (q (w 0xaac375419589de 0x268e55386888c73 0x2af6092847b0859 0x10ca55fc0a30d71) (w 0x1afa560c12508f6 0x2b1638e8ac38146 0x13241e9898b07f5 0xfee092817e87a7))))) (q (q (q (q (w 0x3ea4c5c12b02f5 0x1de061807704e6 0x2792139c28d0a11 0x133410349e58252) (w 0x2b260338670958f 0x81c4d4818d0571 0x9fc14486ea831b 0x2b2e14986a89353)) (q (w 0xec2563cac70a09 0x43c1104acd85d6 0x28c3564acf8226 0x2dc5664ad18e12) (w 0x2b4e08086b4959b 0x29c2332c0ff0cc9 0x4a451c4ad58252 0xb8c529865695af))) (q (q (w 0x1646063859095b3 0x2b6e0ee81e10311 0xace15a82b30311 0x14e0a4807500a5) (w 0x19c0318427002d 0x7dc50b401780be 0x285c26f864295bb 0x10b413e88b295bf)) (q (w 0x2b8613d81889167 0xa6c45582b31085 0x2b9656d817c95c7 0x28da556c5471559) (w 0x2745564a3780be 0x6cc0a24aad8142 0x6ce16b8a74828b 0x22ce112895b1165)))) (q (q (q (w 0x2b52230c2b308c1 0x13243ed4a759156 0x6ec0bb4ae789aa 0x5440bd4ae99156) (w 0x4362d5810c82a3 0x2bae52984fb0d91 0x26c0518ad301c9 0xc740fe8ae495db)) (q (w 0x2b960a78adf142e 0x2bbe29683850845 0x1b7a3e7c7cf0759 0x1f3a36fc113142e) (w 0x17c2e847cf85d2 0x23540a2852495e3 0x6cc2a3810c828b 0xa5c2f6410d85ae))) (q (q (w 0x291438c45ed919e 0x240437448d58796 0x1d32362c10f0d8a 0x112a579c0d1019a) (w 0x14ac08346dd8dba 0x200c2804af58e36 0x2bde545871c9007 0x1f6412681c509f5)) (q (w 0x2be60a78adf142e 0x235257dc80b0b45 0x2b6246ac9a30136 0x2354388888b079a) (w 0xe3c54587191346 0x272c2d148d595ee 0x2ba2545c38f1397 0x20b43a64ad98436)))))) (q (q (q (q (q (w 0x7dc06280ad0156 0x13ac14987e295d3 0x22ac0a3866e8fc7 0x1ba40fb8af30d96) (w 0x19be1c787e30f6a 0xacc4b2884315c1 0x29c405781210122 0x7dc3378ae30d96)) (q (w 0x1f8c3da8ae90dd2 0x2354522838f0d76 0xc4159466f8f6e 0x121c4a84031848a) (w 0x72425d84250d72 0x8540bf842f08d2 0xe3c3f186b70866 0x1ec429789b28977))) (q (q (w 0x1e4c1e387631406 0x22ac25d879f1516 0x91c09a8147029e 0x49c01280330062) (w 0x23c06b80af11f2 0x7dc46a8227148a 0x2ba25dc0b30cde 0x4c0048acf018a)) (q (w 0xf2c00844bb8976 0xcd4194832f1516 0x41a008c0ad0156 0x238c22048438a5e) (w 0x1ae4471c48714fa 0xf1c35782e91086 0x1f8c35b874f0d6a 0x4453a86a3071e)))) (q (q (q (w 0x4d4088814d02e6 0x24844b0824b054a 0x7dc46a84bb15ba 0x2b42fa40118cde) (w 0xc405744bb811e 0x17d2018c08f0976 0x7dc123803111f2 0x1fcc2e84031811e)) (q (w 0x12ee057860b079a 0x5fc29982e30645 0x1f341e383b109ce 0xe8c3f985d90eca) (w 0x94019838f0f42 0x2cc10d88ab0976 0xc40a78147011e 0x19bc00888d5148a))) (q (q (w 0xc8c47c84ba8647 0x23c0598031029e 0x23543378011148a 0x1406380ae8063) (w 0x35c0574323811e 0x23c19180310012 0x22ac2c74031948a 0x6c40c040af843e)) (q (w 0x3a42648569087a 0xaf407885050506 0x16dc2b6884f0ca2 0xe8c2f185d9108e) (w 0xe3c35f87b90f42 0x226044818b054a 0x44416882cb0861 0x2244d6824b029a))))) (q (q (q (q (w 0x22ac0c4819d0352 0x2b7413e821b04da 0x92c08880af026a 0x2b540fb892112c2) (w 0x235433780110062 0xc6023817c8023 0xd940c481e115ca 0x1f6432181c509f6)) (q (w 0x92c0fe84df049a 0x132421288e48113 0x1c420c0c43f015f 0xe3c54587e315ea) (w 0x1c6446a86ab0e3a 0x283c38940118022 0x248a10dc8d90a3e 0x94438c4323824a))) (q (q (w 0x4600884bb84b2 0x2f605e80c30e99 0x1c22b4c49b0891 0x21403f80230712) (w 0xa6c03981db0296 0xffc31f40239156 0x2161ff8aee80e7 0x2ac05680770e99)) (q (w 0xfcc3ef87c680ef 0x5c0ed81768537 0x1f8200bc1290cfa 0xfdc55641db900a) (w 0x18c0ce817e8713 0x28dc0fc874d0542 0xffe21381290442 0x1d343ce805f02a1)))) (q (q (q (w 0xffc04d80ad0fe6 0x109c09481010fde 0xa840d4842c87ff 0x19be110895b03f2) (w 0xffa355c4fd0252 0x11a44ac43ff89fa 0x211c14986510a12 0xffc2ad893f0d76)) (q (w 0xffe3c886a1071e 0x28dc07280630e99 0x6cc19e830e8e9f 0x13b426a835907a6) (w 0xba428285090992 0x1e7417483ad0526 0x213c2e1865102a2 0x211c3f1805f0f9a))) (q (q (w 0x1aec3a685d90bbe 0x1d3c04d80ad127e 0x1a8408087ef084e 0xffc05980b5016e) (w 0x1cbc162838f0f22 0x1aac11243598252 0x72415e43d38252 0x664377817f0556)) (q (w 0x3cc14385090682 0x17c2db856d0ca2 0x24fc3a685e3108e 0xfc41e9809b015a) (w 0x1aec1498a050ff2 0x1a841c78129084e 0x17f4169890a8333 0xe040d4840f0862)))))))) (q (q (q (q (q (q (q (w 0x1ebc0fc867d0542 0x894110895b143e 0xa1e27e81290c8e 0xd0407483f10b99) (w 0x3c420585050a12 0x15b42fe865101e6 0x27342f18805108e 0xa4c143809b127e)) (q (w 0x2cc05a86a10d76 0xb141c783590332 0x27fa074c0110e5e 0x1e720ccc35705ca) (w 0x5c01181351406 0x40437488ab0cfa 0xe241d140178fde 0xd5c40287c7159a))) (q (q (w 0xaf42d685af0f9a 0x2f4031801703b2 0xe3c08087ef0e9e 0x9f415684270d76) (w 0x256c51387af044a 0x14043ce40178252 0x17c3e681510fde 0x2b41d1874d0bb2)) (q (w 0x4a41c780170136 0xb143db84270f6a 0x10b200bc6a10e5e 0xfcc3db40238a22) (w 0x5c3c8838f0ff2 0x2b6433f82fc802f 0x22ac0a4807500a6 0x2f60dd80fa80a7)))) (q (q (q (w 0x6240a4807502ee 0x146428b84810826 0x104403b863e850f 0x136c14383e307ca) (w 0x5440298a4d043a 0x1d3c056874d00be 0x109c37483c90202 0x201449740538252)) (q (w 0x103c23485fd0862 0x19f43d7838113b6 0x4a44ad8a1f144e 0xa1e491818880ef) (w 0x10fc4558425149a 0xeac0bd81350292 0x17f40a8840b0f3a 0x1764402805f109e))) (q (q (w 0x26c05683a30e9a 0x109c374838f00ee 0xea405980530f22 0x1ed400b86a10252) (w 0xa1a00bc01101d2 0x6e44558a4d12ae 0x1ac029c17b02fe 0x2d40d940778252)) (q (w 0x18c02f85f281d3 0x4a4337855a850f 0x4d41748180857b 0x213c0a8817b0e52) (w 0xe8c30485d900be 0x109c15e809b015a 0x6061c787210252 0x1ad217eca110859))))) (q (q (q (q (w 0x1f8c35743598fc6 0xd661c7835914f2 0x5440bd8a610f41 0x2bc3b285f500be) (w 0xd641d185d9109e 0x26c05580ad0796 0x5c0c0838f057a 0x204a057c1290022)) (q (w 0x213c273843f084a 0x1e7c17483a30bb2 0x26c05685f302a2 0xa1c0bd8135057a) (w 0x2bc3b18129084e 0x5c1e68017071e 0xc3c1f680e8815f 0xba43dd87bd0a02))) (q (q (w 0x18da074c38f159a 0x201c3e541518b6e 0x1e243e5879a8303 0x217c3e542878f42) (w 0x8944ad8022857b 0x4a442680528047 0x17c1688a2a80a7 0x4a4213805300c6)) (q (w 0x1ac0294359815e 0x2bc2057c0af06b2 0x22543ed435980c6 0x299421643d38a02) (w 0x10a456b84e71026 0x23ac24143ff8252 0x10bc21681a90696 0x10c6094895b044a)))) (q (q (q (w 0x10bc21680331421 0x185432e8a7c8a33 0x1a7c24384d5055a 0x1a2c35186a50d32) (w 0x146421288eb0d22 0x14ac1ff81290862 0x441d4884b079e 0x8da1ffc0af002e)) (q (w 0x192218c2f10286 0x26c4594065837a 0x196440287d30746 0xab427583f30f8a) (w 0xc84409455b871e 0x122c0a0843c8b9b 0x10f62358a7e8283 0x1a8c34b855b0d49))) (q (q (w 0x441e381290d16 0x156e00b83ff015e 0xab434b83f30421 0x1a2c352863304fa) (w 0x1841e385f38252 0x441ff855b00a6 0x1c7200bc0af002e 0x1a241e5871114f2)) (q (w 0x1c2c38d80110e12 0x207a057c0170e32 0xafa057c0af002e 0x2bc344415182a2) (w 0x14ac27340af802e 0x5c38c80af07ff 0x18264fb87168ab7 0x1c2c3e685fb0f95)))))) (q (q (q (q (q (w 0x3fc0ec866a8c67 0xdac15688d71376 0x52c24284a106d2 0x195c05988ed13f6) (w 0x1c2449c87c705c6 0x1c6430484a50e16 0x1c74319871d07e6 0x1a241e687190c12)) (q (w 0x1c4405780110e32 0x1a82008c0170ab6 0x57c008881504be 0x2be17088a6802f) (w 0x57c00888150d11 0x197c44f4011802e 0xeb42f5854f0c2a 0x5e17783f9091e))) (q (q (w 0x289c031805f05a1 0x974094842700a6 0x15cc42b874c8ab7 0x118450b81e103fe) (w 0x15ce0a786e9018a 0xc22edc5db0b41 0x7f43ec836515b6 0xc60a78a1715be)) (q (w 0xb9451188950981 0x53c044460987f2 0x13ac44c86ba8c67 0x19be3f186ba8cd7) (w 0x1edc3da866b0021 0x16dc2a9818c8cd7 0x19fe3298212831b 0x1f82317c8010c5d)))) (q (q (q (w 0x1b722cdc59b108e 0x1d3e21486ab829e 0x4427588990d01 0x1fbe15988668fb3) (w 0x441e587d90bc1 0x13241e945e18cd6 0x185412684d5054a 0x140450185eb026a)) (q (w 0x1a8a1e9c487071e 0x19ac2f087d98796 0x200605186ba8bc3 0x1f1a298c5e10a61) (w 0x59e1f9821302ce 0xfc327877f0a7d 0xa341c788a50426 0x2a2a29fc28d02ce))) (q (q (w 0x20d450a48078146 0x20d60f6881f919e 0x1e5427588990d69 0x215e2f080111087) (w 0x2cc0b380c50d49 0x4d44da4167851a 0x10b40bc890b084a 0x2b0423d812505a6)) (q (w 0x1e8417487ef03c2 0x14cc37887650062 0xa341e682590752 0x14fc2f0853102ce) (w 0x1a940088857044e 0x4442b82270a7e 0x59e2cd82088063 0x5ec42fc1b902b9))))) (q (q (q (q (w 0x14fc399489582fe 0xf40c686608a7f 0x21ec14d82ad146a 0xa342a6809f03da) (w 0xe3c29f88350d7e 0x63600882c502be 0x215a29fc8350d01 0xc6018818d831a)) (q (w 0xb4c0bf80550f9d 0x1fbc0f08ac1024a 0x1e4c29987b907e6 0xf343b182590dda) (w 0x1f3c319879e8f9f 0x17841c783a9018a 0x14c412c80310dda 0x3a2298c0310d46))) (q (q (w 0x17642ef87cd0b86 0x1cc441a86bc81d3 0xc41c780110a62 0x14c6529879c8063) (w 0x17861bd88090f75 0x1bb607283cd1591 0xba43dd84c906b9 0x121c1f9835d9172)) (q (w 0x215e1c0840e8f9f 0x153c30a865f1551 0xe1c170489f8bd6 0x22e641a86ba9167) (w 0x1f9c51a48d58e5e 0xad412747e78426 0x1aae06886aa91b3 0x239601881070cd5)))) (q (q (q (w 0x174247cc5370b41 0x1a5a497c0bf018e 0xf34352493f853e 0x256614f83ce92a3) (w 0x1a8a0c6c8e50319 0x6343358031053e 0x43c08881788063 0x190c18e817c831b)) (q (w 0x201c35d431d829e 0x179c4f386ba8c87 0xc5e48c83168cd7 0x132409a84bd0fb5) (w 0x213c3f284d50882 0x5da25ec48705d2 0x19c230812503be 0x12040d3897488c3))) (q (q (w 0x3e415282b30a42 0xae01580b10122 0x21c0e485dd02e1 0x110430a865d0056) (w 0x19c50f8461026a 0xe9451e82d30cfa 0x121c25e85d90c56 0x25cc575879d05d2)) (q (w 0xe3c20e84190826 0x14b43d787b70dd2 0x80c4008101018a 0xba444f83ac8057) (w 0x24457c879c8123 0x1e42058c7af0f6e 0x1a8401581718c86 0xc4a015c7b70ec2))))))) (q (q (q (q (q (q (w 0x16a42e187d70036 0x178c2ef828904fe 0x7b441d83a51426 0x1f942bb8144834f) (w 0xb5c2c985390fa2 0xab40f6883b0416 0xe3c01588d48827 0x5c2015c0310022)) (q (w 0xafa0b8c0110792 0x5c43db441983b2 0x6b2015c6a10056 0x514483865d0c62) (w 0x14e42bb82ad1196 0x10760848a1482e3 0xe3c230c81f0d75 0xac419857783da))) (q (q (w 0x472015c0110d42 0x476104820b0512 0x7b41c788f90461 0x1efe3df8a128bbb) (w 0x1f1a2edc38f0bb5 0x203c20c46458c8a 0x10e40a244198702 0x1f343f289390a4a)) (q (w 0x181c2fd85a91196 0x14041718530828b 0x14dc32c44398762 0x50c17888888a63) (w 0x113e17f844e8287 0x4231cc2a70c71 0xab42ee48e59002 0x107620e86ba8bbb)))) (q (q (q (w 0x1d841c789030871 0x10e6350872f0792 0x239421c81ed0839 0x10763c88011071e) (w 0x21447783871361 0xc3c16a84aa810b 0x12f424385bd0c56 0x10e4575879c8873)) (q (w 0x108c1b680850f5e 0x2163db874b09fa 0x12fc159836b01f5 0xe1623b838508fa) (w 0x1ebc57584bd0f39 0xe8c31f85d9070a 0x25cc04283e307ca 0xe3c3db83f907ee))) (q (q (w 0xf243b083eb0dd2 0x1cbc41988010202 0x472042c3ab0166 0xb5c2a185750212) (w 0x2d447287bf0fe2 0x107404281ed016e 0x1d2c008815f071e 0x1e4401886a10056)) (q (w 0x21640089148057 0x1e74174866b0759 0xf243b080b10ae6 0x20cc04280b3071e) (w 0x22e43c886a10e5e 0xae008838f0056 0xae01586430021 0x1eda042c4df144d))))) (q (q (q (q (w 0x24dc160402b8056 0x19c0ef83fa8163 0x121c3158a3d0cee 0x1fbc3ac8789097a) (w 0xea406283cd0c66 0x42612c87950db6 0x1a5a1fdc301079d 0x14ac294878f0212)) (q (w 0x42084c0310056 0xac018852b156a 0x107451d86b4883b 0x1c9c156801103da) (w 0xc429587950212 0x31c3a741098056 0xdec42086be883b 0x1a941e687650873))) (q (q (w 0xfcc27e847d9222 0x44018802b0212 0x15ce41a86be897b 0x287c36f86330cf1) (w 0x17ac30a80c51552 0x1922dec54f0cbe 0x53c3648aeb019a 0x1832032c6850c66)) (q (w 0x34406681351316 0x19434c889f1526 0x16f433183cf00d2 0xac294852b0752) (w 0x17ac30a809b0062 0x12f43e3854f0cbe 0x34629486b880cb 0x4405180310056)))) (q (q (q (w 0x17ec46f80648cd7 0x12f43e3866b0f9a 0x1ab401582630212 0x19233cc0110146) (w 0x237c33c868b04b2 0x17ec084802b0cd6 0x19625e87c70f9a 0x1f342de85fb11bd)) (q (w 0xea43bf803f075a 0x16f6131809b071e 0x98c2de8a1f0cd9 0x17ec46f80b30136) (w 0x1dfc01f83ad0f9a 0x96431945bd871e 0x1a64342868b0c67 0x185432f8a930b7a))) (q (q (w 0xf41d685eb0a9e 0xea435c877f007e 0xc40158529071e 0x4405184bd0212) (w 0x1ada01fc0650166 0x2452032c6df0c66 0x1ae201fc03f097a 0xea403245bd900e)) (q (w 0x1aba032c02b04b2 0x12f41c780650122 0x9640088109100e 0x201c340802b079a) (w 0x16f435680110212 0xac2948011100e 0xfc05981090062 0xc427e801108fa)))))) (q (q (q (q (q (w 0x28b201fc1090056 0x12f43e385ef0b52 0xc2032c011007e 0x44084880701a2) (w 0x4342ed40918056 0x1f3c0cc81710b42 0x1740f6838f06f6 0xb1405a85350aae)) (q (w 0x12f420c8065016e 0x57c01f82ad0212 0x26c3768011014a 0x199401582630166) (w 0xab425e80910832 0x1940088109100e 0x16a43eb40d1807e 0x178c144827f0036))) (q (q (w 0x7b41d28a13062e 0x24408487cf0826 0x2dc06884bd016a 0x44162803f00ca) (w 0x5c200dc38f02be 0x1f3c00d82d711f2 0x4240af838f06f6 0x2d405b82c5097a)) (q (w 0x244008803f00ca 0x14c44ee401b81a2 0x1aba032c2ad071e 0x201c01583cd0036) (w 0x1a0200dc0110212 0x440848091900e 0x1eb40bd401b8036 0x20ec2f181170b52)))) (q (q (q (w 0x19644e240d1874a 0x15ca084c53713f6 0x441c7803f0036 0xfe1e5868a8037) (w 0xa7c34041718e4e 0x4400d80a30333 0xf2c3c4427f8056 0xc5e2ec839e8513)) (q (w 0x1ab21aec48706b9 0xa7c015447d91b6 0xea41fd44bd8036 0xb140d981a68a63) (w 0x2dc05a83ab0a6f 0xe3c1fc83f70bba 0x232a2abc27f0022 0x197c2ea8527086e))) (q (q (w 0x179c2a784f10b52 0x5c26085370bde 0x155c0b8443785d2 0x149e00d802b020e) (w 0x7b40d9887f1425 0x287416b8ab68a6f 0x155e278887f1426 0x14dc17289030981)) (q (w 0x2dc13f838f0aae 0xab40f68645016a 0x2dc05a84370022 0x5c40f682ad0c8a) (w 0x6c008838f020e 0x12f401582c504fe 0x256221bc7f10a4e 0x1014015801b0752))))) (w 0x11f225ec301086e 0x10dc018802b100e 0x41c39640318022 0xc600d802b0062))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121527164602957921),(1,6287759922768338584462920419164164),(5,119860593524869),(8,6235476935654773530676),(10,119860593524883),(11,38387232159450403762200638),(12,10920940892388331790341),(13,9482387620504831451221),(17,9482765965759652069524),(21,9150346227178059522133),(22,98967322140813),(24,418462120805779408644085555254),(28,846840451219166216171825692679),(29,4382561986972760721196805858379533469094133764),(31,136904298643510),(32,59489240672820323180530519413730222121),(35,963883583378350217),(39,8191336262859966857351),(41,1139511872942579848),(50,314470925933343368482163974164),(55,14315015698960621871108),(57,1117016417613070540),(59,76471974510504775121125529),(66,139104395616420),(68,571992982470421140441039913110),(70,314474553411778487170651201591),(72,5608382208892532858933),(76,7748447747163028619411),(83,19949194611138482535448580),(87,9298240001318688718980),(88,382851052330156052),(92,2435213424755130548228),(93,112163609419913),(94,8191151602079091572878),(104,30575671967034159425801233807928893460),(113,16711139424),(115,5192923331761277002917761473871892),(116,464162762860729858046886694381160548024375),(118,1153060606586691772),(130,3456759799952514301659015063176339587286056964),(131,140754199961769),(132,5050891957994389645749744635985940),(133,2941237),(134,38091802664553436955885051710210602767118512570374),(142,93098061247583763556368388),(143,1315111018065862660),(145,6789194547778630656133),(153,810742502202318980),(156,2150190453584585897409895756611588),(160,108203030288100962167349295),(161,31133049957870936080433159),(162,3936481720707616067690205556493691343780249606),(168,24763678768),(172,819750800968704134),(173,1035923583082487942),(174,1035927981531652230),(176,130868507639794965915516969),(179,3210116307782694486036),(184,136901412257846),(185,6789226077373598974100),(186,833265998501306502),(192,12581251477551507497033),(196,102266259734690),(198,101166882300067),(199,208928685137965),(202,15237573608719084118071),(204,140754199846940),(211,95042366073906408539522770440609173298956724361904134),(213,226507784929333),(214,13577312602188096593959),(217,2150158272886700121074969509773318),(219,498232874412924257371370953789574434185257),(235,1080947483116707881),(237,229254013558804),(256,837769598330101906),(258,121509458256037),(264,53332622688316),(265,208915733127228),(266,140754199961781),(269,7748497017140850126479068299509812),(276,1062973771706073285),(283,2109625640725028670359478737354774),(309,3449173),(313,208915598770229),(315,124258908332187),(316,1121527164602957950),(319,6235476935654773530645),(321,25502392379),(322,16912982196),(323,106394327599193814402261065),(324,1121522761320939616),(330,1878069767647412269),(333,4685909891720541560854),(335,140754199847065),(337,124258572869796),(344,562996686692442132),(345,105015642783906),(350,38387564173822132769857606),(354,67),(355,10921224649951651635208),(356,26374619235),(357,887298196832829572),(358,896305396087570564),(359,950348591616016516),(360,124804368744580),(364,1459212463857246212),(368,112163609419908),(371,13208377720165357969481),(377,1071983720075485385),(382,1017923480170299524),(383,963883583378350214),(395,226505100247108),(398,69823804916390844010201257),(401,139103388934313),(402,15053020595190753755202),(404,923326993851793540),(406,626473526762809309505936179350),(407,932334193106534532),(409,124826276812127629019258942),(410,986377388634980484),(411,824258248953766021),(417,15385070990219155111948),(419,186922681532467),(425,13577312602189103489072),(426,4612235510914549719069),(427,15237582624165011775561),(428,7379458821943284801608),(429,1842030525603495980),(430,314470925970277392874654548041),(449,2271892347914856037619194541916176),(450,348491185451025539151727939113490545115286),(452,31058326034897303628105754708024058103153859665926),(462,119861130453138),(464,3468379745758919294996),(473,22884917342),(489,250478231186890200533357226637399238975510),(491,38387195238940657773371433),(492,886458763938104537795170590758),(495,67707742001203571661652110),(509,123159664853065),(511,139104932864184),(521,95042000586993349821140093904272599985261002130341894),(524,508960090515554321),(526,69823362190028924658065559),(531,99517144965267),(536,257522661221316971963724513287),(539,51081801829151546406527061),(540,38085332718918475677507637),(542,2535581007852476998544656895000622),(545,140754199961753),(546,131404995559591),(551,589329282504815960586917822598),(560,1116939442335424562),(561,4685936918815998386249),(562,1842030525804879918),(563,138555311210682),(568,1639378441600868396),(569,1639371844329504812),(570,1639378441399271468),(577,1135039063399170220),(585,13503521126143398363182),(586,13503584177088541343790),(587,13503584176538181550126),(592,131957436039342),(593,72846488530926476014780590),(595,562997787881807901),(596,4686036006802551136309),(597,61147003104704681136571173945312116802),(605,101717107875892),(606,51081801829151545802530889),(608,1540282755446382662),(610,15168282788),(618,108202919607636519910301769),(633,1720444884026376251),(637,131957435981998),(640,12618036865013211799574),(652,124258237055125),(653,9445872506202421297340),(664,123155503571017),(666,1751936540138848260),(668,1769950938648330244),(669,1585329197751713865),(670,1787965337157812228),(671,684593878107873333),(672,1751958533056086060),(673,1823994134176776196),(674,68727664525341),(675,1842008532686258180),(676,10201571389),(677,1878069768117198868),(678,562996686692458516),(679,3514711),(680,1391681010038964244),(681,3547445),(682,563009333559427132),(685,1139543209023971481),(686,15089778950056423038980),(687,3514641),(689,1396163716931960851),(690,1126024165750956215),(691,1531270607449260037),(692,1085494518957334694),(693,9335119953376042066052),(694,3547421),(696,13577312604388730732585),(697,567500287796240437),(699,1116940542048395317),(703,13023869716791220813832),(704,3481897),(706,3547433),(707,14352044320389790793794),(708,279256165802983460),(709,17613609726801645310645872814238875652),(710,14499618272979467206722),(711,9298019301845659697300),(712,7010591510957722378375),(714,27917795388),(715,13154230309),(717,169880385658900),(718,10921224649951651635236),(719,279256165802983444),(721,193522570109015),(723,193520556646417),(724,3547447),(725,27381252195),(731,3547457),(732,1747425245675167748),(734,72540235154328963127091253),(736,3023177),(737,3481929),(738,2941257),(739,14942340130748496445506),(740,1008890439305035872),(741,119687567288493311217205314),(742,636377351706817655673439297705),(743,56493954600969034386773374402056871957),(744,900800198816596040),(745,80273342496852),(747,193520556679241),(752,34155954870293305093668937),(754,136899466018900),(756,53331683147824),(758,37783433354946641343717405),(760,1896082519909613618),(761,4543715368165234469917566576934999),(762,80273342496894),(763,4685981958111478079561),(764,1080944183911415920),(769,175925887311889),(770,963850593599782998),(772,38388006850642805812437047),(773,1035908187637710950),(774,83572682702980),(775,13245230645675735433224),(777,3449191),(778,3481959),(779,7379269648765816537155),(780,10921089541962360733732),(787,1008886589873487968),(791,3023157),(792,3481969),(793,75264155630643656852258966),(796,1819512527802261548),(797,8523251547150365327510),(798,51177427936563469212387987541813526534),(799,136354073264332),(800,1116993323170717828),(801,9150157071044766769205),(802,28412966877252667945926678),(803,9298244481827028148372),(805,4686035991410395086877),(806,828761848581095571),(810,193521630584905),(811,8486403092793753395252),(818,88520953921552),(819,6789217068525546537093),(823,9150157086437795315732),(831,237503035449404),(833,112163609419941),(838,1017921280006226052),(839,38386863152510234679238678),(846,124825428261900238379884582),(851,37480722203628425615786028),(853,69823804974946435258982551),(864,8389533741),(865,1117003217700716560),(866,100616253898804),(867,981897982156251301),(868,130857387352233),(869,846777897163571333),(870,900803498021822473),(872,208915598884909),(874,314470926191642825358326612016),(876,1076477972109123718),(878,8523413693230765883526),(879,6789226070776596316262),(880,130857387352239),(881,1720444884026613847),(882,15384967400829514850324),(883,7748194942241286634894017040072748),(885,1819512527466643500),(887,262470492037476332793191841836),(911,69825498669118),(922,77682819084261786960437417),(923,123314603042287727034376258),(924,950367285595668612),(925,175929444237353),(927,1657386792460812336),(929,1819512527466668073),(931,15089819494550180372486),(932,1396163717401862163),(934,136349240836228),(935,8523359642337515217030),(936,8523224525001905701000),(937,1080995314088083621),(942,886458763716739087169086742566),(950,1121500773102272665),(951,1072180899449401205105204060198),(959,3136189716049103593478),(966,1652879341253935148),(972,18777597050402363529304283675741339692),(979,38388006967746290856157237),(989,12618036868861838114889),(990,12618036870511105556559),(992,1950092727203282982),(993,855785096552554646),(994,1720444885033271358),(995,1540282755446382614),(996,14021056788619290386500),(997,12987079847173117632585),(998,3383639),(999,314470925970277394523921989705),(1000,3383607),(1001,3416445),(1002,3121505),(1004,138555177050236),(1005,14093884496544566927422),(1006,1153060609606951132),(1007,12655038445049581330454),(1008,186922815889428),(1009,4686035991410394767380),(1010,3383679),(1011,4686035998007800332343),(1012,38388006967749042185756752),(1013,688200),(1014,10268442696),(1015,9187302802008508219542),(1016,786504),(1017,3800421139085892173844),(1018,382851051860394013),(1019,27649646686),(1020,436900846740586518),(1021,572025879535558750),(1022,210562987049040),(1023,101716973527080),(1024,136345146531861),(1025,13245226163519336554518),(1026,3416405),(1027,4685909891720541544477),(1028,188572754493520),(1029,3514721),(1030,21542740048),(1031,176478126587984),(1032,563017030140936252),(1033,77682782190773638266167432),(1034,101715093651496),(1035,1720444884831944759),(1036,3137857),(1037,2629943),(1038,562996686222671901),(1039,382851051860410397),(1040,98966314745908),(1041,1860020734655873062),(1042,3137905),(1043,111527465611576750140743753),(1044,9335174030110164943016),(1045,1035920832222511120),(1046,6789226075724801294471),(1047,23689936944),(1048,3416373),(1050,382851051994652701),(1051,1535756613347213332),(1052,25692699239112873404039188),(1053,25692699239113973116993556),(1054,13490135126),(1055,10268360776),(1056,3579060210201847570461),(1057,8264704347757697736757),(1058,436895898468384788),(1059,3514709),(1060,1391659019605147668),(1061,140754199945385),(1062,101166412488840),(1063,3383655),(1064,108313439215748),(1065,108202698242201285109932073),(1066,16710811732),(1067,193521630584849),(1068,4686036006804967112752),(1069,115465033918152339079282710),(1070,689133764974985270),(1071,1035927981732978822),(1072,571990141716283430),(1073,3121461),(1074,169882936098876),(1075,75262642858011976906588310),(1076,15167496229),(1077,4686035977664687652902),(1078,8855455092055700259016),(1079,136901613486132),(1080,136901613240372),(1081,175929444253737),(1082,1396185707164614694),(1083,3121473),(1084,563017030878871612),(1085,572025875844210726),(1086,436900846740586566),(1088,1017933926738911410),(1089,828761849185075333),(1090,1387154318989631508),(1091,67102209108169743096004750),(1092,26297162157928486757777430),(1093,572010484829143110),(1094,16912982191),(1095,15839543333),(1096,175930249445405),(1097,3449175),(1098,69520023849408354581545094),(1099,1724930340168548422),(1100,4612235505416387600413),(1101,3449161),(1102,3137847),(1104,1157562001754292308),(1105,124825649627337670324174870),(1106,572010484829167686),(1107,1135039062660972740),(1108,76171182140342292813521032),(1109,1139514621721690274),(1110,3449129),(1111,9445872477612233072813),(1112,626453277144609765429198618758),(1113,8892344068356550729860),(1114,515044718053547153251739172996),(1115,229256563998780),(1117,563017030140821564),(1118,106691873040604823152042032),(1119,1387141674270367780),(1120,828762948898160788),(1121,12618144956902162448454),(1122,238051851206697),(1123,2793801),(1124,123158725328983),(1125,1396185707164639270),(1126,1139534965237235890),(1127,1531270608053510173),(1128,257515709381291302889053274120),(1129,139103389196452),(1130,1116992768850935861),(1131,8191174119527472611470),(1132,824256600089084054),(1133,1139547611097129129),(1134,11364257323165984137266),(1135,1585329197751713809),(1136,27918999649),(1137,314474553079782138635239276582),(1139,14021056788617746677780),(1140,1153060609606951100),(1141,136905372737720),(1142,15503769766),(1143,1139548160853287132),(1144,277331515939624790701357154348),(1145,314470019275912684102266372134),(1146,186926976639044),(1147,846777897297813668),(1149,99136086609449551411879944),(1150,846777897297813677),(1151,1117010917370028164),(1152,1121496924677243028),(1154,119860593524862),(1156,8781690611767021191318),(1157,1878069769795043388),(1158,38388006967746290587762736),(1159,4169450606599229538352),(1160,1157562001888608368),(1161,109955995115573),(1163,828761849185280148),(1165,900799097895395409),(1166,229253879201812),(1167,1121499673590669476),(1168,1121500773102297238),(1169,139103388934308),(1170,1531332180906229780),(1171,12544803873803939233812),(1172,1720444882952634419),(1173,12138426031493557567526),(1174,272378244514514778272773226518),(1175,7379521872338403491912),(1176,8456216629),(1177,896317493198864519),(1178,314470925933311840535187865622),(1180,12618144956902162473030),(1181,130304812990644),(1182,1121522761320939592),(1183,1153058408838275168),(1184,963862685744357416),(1185,136904633532488),(1186,53332690002004),(1187,69827377463351),(1188,67707742001203571661586455),(1189,1396149973305188390),(1190,139104396042404),(1191,127008760733831),(1192,16711753854),(1193,15200626083974682902576),(1194,855771900198109279),(1195,1022420481855627428),(1197,1022418282630906004),(1198,2109625640725028683870277619466262),(1199,1076461478293684399),(1200,828762948898250902),(1201,572017632124321840),(1202,626473526762809314453939830934),(1203,257517220870620737397615394824),(1204,828762946816958503),(1205,131951059410985),(1206,1017928977191755954),(1207,1878069769794977812),(1208,238048428654640),(1209,8191183131675536392342),(1211,1080961229026295973),(1212,25502392427),(1213,10201768071),(1214,14093884498193632993367),(1215,1080973871933423697),(1216,132506319429833),(1217,15973802182),(1218,1720444885033402430),(1219,138551887462461),(1220,29059702832),(1222,1396172513025081391),(1223,1139542110049312935),(1224,3991977687542609296293890848450006720660520964),(1225,25703202876),(1226,77380587498732848476881044),(1227,210015244607582),(1228,108312969494662),(1229,10920940888539839766533),(1230,114861382656092463298084908),(1231,945862056898437423727169757278),(1232,15053047628335000698926),(1233,98966247743509),(1234,1085494518957400239),(1235,981902380337037398),(1236,1819512527668027438),(1237,186923084324932),(1239,1139540462862303419),(1243,1153060609002537147),(1244,572025878663118908),(1245,2576145827361938038853907807453232),(1246,2941239),(1247,122408425186410819356295234),(1248,119688342092277903713206338),(1249,1878047779361161236),(1251,8523413684433464918150),(1252,20871364656),(1253,4685909891720541782036),(1254,3579078225700204462100),(1255,13577312605488242360361),(1256,1711436586065690677),(1257,1724945734069534770),(1258,314470925933343368481962795070),(1259,3800466180030908219465),(1260,210565000568892),(1262,14093884491596093440062),(1263,24763965520),(1264,4169459613798484279344),(1265,4612122919274128310294),(1266,882806694182461588),(1268,132506319233197),(1269,1121496924476006553),(1270,15839584420),(1271,2535556245424471096730552237522982),(1272,15839584452),(1273,1878128046595809340),(1274,127006882062471),(1275,139104932995256),(1276,69520245219352135872135336),(1277,136905171460193),(1278,14130714927699797540944),(1280,67102393580122876314566791),(1283,4612194978516762697788),(1284,111225344864159682557190192),(1285,137454457340082),(1286,69827377422365),(1287,136904700715105),(1290,1387155418031472669),(1292,262470492037476332790507159556),(1293,9187325324955051303060),(1295,6789163011584847675537),(1296,175926021529617),(1298,15385134050509878386741),(1299,139104396001444),(1300,1017925679394881668),(1302,1396185707164639254),(1303,140754199945369),(1304,1062973769558466741),(1305,1616862088905768998),(1306,14093884498192760496183),(1308,15503753380),(1309,279252317310787604),(1311,1135039063399170237),(1312,4685968444013859700798),(1313,99135754523020228232028167),(1315,119860593524820),(1316,815235655193903188),(1317,131957436039345),(1319,1062973768954380456),(1320,8707881120222623891621),(1321,127006882062505),(1322,14906410421716219519017),(1323,119860593524888),(1324,855785096552529959),(1325,1711437685778194461),(1326,6789217068525815013509),(1327,563017030140936221),(1329,1153060609002700976),(1331,139103388999853),(1332,824258249356419222),(1333,129755526832261),(1334,37726427255218218923819748748294928732881879736326),(1335,12685050031),(1337,824258249557745797),(1339,7932928714643804045465),(1340,38388006895679902000422967),(1341,11437445230550093045801),(1342,14093884498193834369086),(1344,99135754595085519656919108),(1345,112163609419925),(1346,1121520016099434630),(1347,1441214007326769193),(1348,14093884498193834369118),(1349,572010484829167636),(1350,1819524075560099884),(1351,108203546837467972772610086),(1352,13208422760010325221414),(1354,1531393203801333789),(1355,1950287892530503709),(1356,119989023840511190087385094),(1357,500916748117353100495127143215725992837186),(1358,10920981455571303841800),(1359,1720444884832075831),(1360,208915598762037),(1361,115457101710114251841454119),(1362,4685791270896170439204197865914464),(1363,83568588398613),(1365,1040455772025577607),(1366,462801633109047799366691617327194348625926),(1367,1387137825308483604),(1368,243207025469734916),(1369,319785261900906500),(1370,1008859098793811989),(1372,243207025671061508),(1373,108202919607636518030991401),(1374,132506319167657),(1375,1080925488924762133),(1377,69274937237525),(1378,98964502913045),(1379,14020912673427993042980),(1381,92367365840936),(1382,12617964804669790674951),(1383,101167217795220),(1384,819754093932625941),(1385,88520954478620),(1386,103366375415977),(1387,127006747828393),(1389,1085469776657326242),(1395,63477898215838766420811390550945636414),(1397,1080990916444274857),(1398,455608181404255965173260918805),(1405,235853767778391)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2610983,get4 s2610983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2610983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe3c084c1091285 0x130223ec2ad07e6 0x179c32c88cb1546 0xfcc13f81db0b42) (w 0xc40088437055a 0x10dc25e803108fa 0x1a2a018c27f0056 0xf2c39341db820e)) (q (w 0xac00d81db020e 0x11f613f838f1396 0x10dc1f980650211 0xc423e82ad097a) (w 0xc6015838f04fe 0x6c01881070e65 0x20d40cc40318056 0xc400d802b071e))) (q (q (w 0x45c493401b8022 0x1b7400282e080cb 0x45c09a8a3911a6 0x50e05b81428213) (w 0x66634383cb0df9 0x1f3442780410759 0x20dc1d140418fa2 0x4ec175888884ff)) (q (w 0x4d41718888886f 0x295a23ec449088e 0x108a25ec189093e 0x235a1afc36306be) (w 0x149e24f836906d6 0x7140e383df11d9 0xe8a29bc4a10386 0x23ea0c0c38f0302)))) (q (q (q (w 0x1f3c38b455780b6 0x14da2eac7130e22 0x1b644e345378a4e 0x177609a88ec8bb7) (w 0x16041d6816b05c6 0x5ae2c985990f9a 0x23f22ccc2c30365 0x1d32335c2b31156)) (q (w 0x15ac217466d82ae 0x4c4217456b8856 0x134225467985ba 0x1b3c035884c809b) (w 0xb740958a388db3 0x1eb61c58a628ddb 0xcb23dfc4510f39 0x2412196c4d70646))) (q (q (w 0x126417947d78932 0x1d941e3879485e7 0x127624e84be9067 0x24a230cc61901c9) (w 0xab443082bb1032 0x20de0cd84c69033 0xc7e527842d063e 0x27c4114842913e2)) (q (w 0x96c35242298852 0x27dc12d809113ee 0xc7e18f842a909b 0x412426c84d0fe1) (w 0x29ec4c68563054e 0x178c08c811b0b52 0x7b41c783a304fe 0x20d43574105827a))))) (q (q (q (q (w 0x9941e6827f8e42 0x158e4fb838f109a 0x158c410c8210d11 0x293c41b842c8ac7) (w 0x190e32187b6906f 0x66c216484d8e32 0x1fb4133419b949e 0x67414e826d13f2)) (q (w 0x135c26f842911d2 0xe2c25f81bd0336 0x1d8423b87910f5a 0xe3c46a8563109a) (w 0x1e420cdc5630e32 0x66c29681bd8c86 0xf3a0cdc5630e32 0x2642133c4e704b6))) (q (q (w 0xe2e26881f103de 0x11322b1c2e907ad 0xb8c43a8485026a 0x1f9446189290a4a) (w 0x178c2ec85a90f9a 0x1a62226c2ad07e6 0x6fc1ef42898512 0x10b40768682837f)) (q (w 0x14a447484d70856 0x20d435b43df88ee 0x2e2321c38f0e52 0xb4c0f881ed1486) (w 0x154c2e184330412 0x178c2ef81170236 0xe3c1d180e70fe6 0x42c10340b988aa)))) (q (q (q (w 0x10cc2128117087e 0x1ef40db410b8856 0x17642d487cd109e 0x42c169839f0bc6) (w 0x4f40a187470c52 0x12941c786ad03da 0x28c162827d08ee 0x42c2b186ac8217)) (q (w 0x115417480b90146 0x101413382c50c86 0x9f429484770752 0x2e618083df0a1e) (w 0xa4005836b0101 0x45c21982e1005e 0x131c073819d03ca 0x106c4d18a6f097e))) (q (q (w 0x96c1f283e3082e 0x11dc1c783a904ce 0xf7c287852909ce 0x2ad4082410b9052) (w 0xf2c3c587890e4e 0x2e408582c504ca 0x139c23b88290452 0x21c205cc3010a52)) (q (w 0x6de2738105844e 0x158c38e41e58a52 0x1c2413283cb0e22 0x8a405c871303ca) (w 0x66c23b882909ce 0x20d435440b98a52 0x2e4379810b0dea 0x2e60cd8301071e)))))) (q (q (q (q (q (w 0x2e4085c1bd0e31 0x154c447820e837b 0x28c14583a30bc6 0xe3c47484d70d76) (w 0x18f20f2c52d08ee 0xba44c844c7955e 0x213c4f6879d08aa 0x176408b81190236)) (q (w 0x13440f881ef01ce 0xe3c230850f0746 0x14b423b874b0f4a 0x68421640e783ca) (w 0x1f7426b84f7053a 0x794296847701ce 0x6f438c86bb0146 0x2e60cd80b90e06))) (q (q (w 0x18ea073c3cd0d3d 0x99c13f419b8566 0xe3c1d4840512a2 0xe3c05841a19066) (w 0x24440ea89310163 0x268a0d0c1a109fa 0x254435741bd879a 0x68638381a10146)) (q (w 0x121424389fb0d31 0x2461e6809083cb 0x1ad213fc3c70f1d 0xf1c058829d8516) (w 0x9fe545827f03aa 0x1d7c0ea89130161 0x2c605c81a104fe 0x2c437b83c70df9)))) (q (q (q (w 0x1aba058c1a11516 0x2c605881bd0146 0x258a0d0c53713f5 0x1a9a0dec1d5090e) (w 0x9fe4e784ad067a 0x121424389fb0e51 0x10a417189c688c3 0x2dc09d87891112)) (q (w 0x1c9c37e80370286 0x6f615681bc8a1f 0x1c2c314c3cd0d11 0x3fc0d040b18162) (w 0x38c21c87b28c7b 0x134450a86808c87 0x17642a9884f09aa 0xc5a26ac7e10bc6))) (q (q (w 0xf2c34341b38366 0x36c07081a0862f 0xea4341c4e704ce 0xfee1d483fb0602) (w 0x1adc356c4570f9d 0xe3c40383fb0d72 0x16841a8810c87f7 0x2d446582ff034e)) (q (w 0x11f409a82e300a2 0x143c29b8449088e 0x36c070872703da 0x10a427383cf04ce) (w 0xc041c783a9086a 0x9fa0d3c78b0e82 0x177c2a98631155e 0x1f8413fc1d50bc6))))) (q (q (q (q (w 0x121c1ae83f907ee 0x115c0d383518f12 0x13f41fd878f0e82 0x23620d3c38f0c86) (w 0xb842b543fb82a6 0x10bc1698a4288fb 0x83c1578117098e 0xb14340828b0572)) (q (w 0x154c2e186310e7e 0x1f842f185df0b6e 0x1a7c0ea84570852 0x131e0d386430796) (w 0x9fc2db851d0571 0x1e5a287c1d50bc6 0x116c22e873f104e 0x1a6424384d48a3b))) (q (q (w 0x131c1e5869f08ae 0x1dfa0d3c643034e 0xe7c3e38a6d03da 0x17ec17588050f9a) (w 0xe3c3e582bd0bfa 0x6fa15ec3f3058a 0x14417f815906ce 0x38429b8449088e)) (q (w 0x10a4273826701b6 0x36e29883010752 0x1a7c34b86ad0d31 0x1ada133c38f037f) (w 0x115c051838f0f9e 0x1543078440898f 0xf4c576877f007a 0x115c113825b018a)))) (q (q (q (w 0x15624382e903aa 0x7b402081430365 0xfe41fb80550e4e 0x131c3c482e906ba) (w 0x2afc22b81d50a3a 0x190c1c780db04ce 0x1060d382c5013e 0x1041e589a3034d)) (q (w 0x1bf202ac6870083 0xf2c18083a90d06 0x66202ac04100aa 0x15437f84510f9e) (w 0x190c0208701071e 0x12cc16a86a68083 0x1562e18631061e 0x1e5206dc05711f5))) (q (q (w 0x14ac27e89110872 0x14ac2de878e834f 0x1bba0d9c041034e 0xd5c55782d50dc6) (w 0xabc2a986e50fca 0x18dc316862b0552 0x75422b84b10daa 0x45c0b5820e84cf)) (q (w 0x10a4169830d085e 0x9fc32c86e282d7 0xdc40b583a50dca 0xe3c22b84fd04ce) (w 0x12b4317820e82d7 0x27c42178469022e 0xfdc13f83a505a6 0x1ad4145816b07f2))))))) (q (q (q (q (q (q (w 0x1d040ea845709fa 0xe3c0c084290f16 0x2014032816882d7 0x1962f785e70b0a) (w 0x1ad4145850f0fc1 0x4d403283ad07ee 0x1234223844905c6 0x13f4214816b090a)) (q (w 0x6043a081d508ae 0x1961c7852b034e 0xacc0c481fd0ed9 0x1d04032835082d7) (w 0x14ac27e838f0302 0x1cfa032c457034e 0xfcc15e8997104a 0x254a0c0c1d508ae))) (q (q (w 0x99e1b88357091a 0xb8c18482c711d9 0x224c31883ad139e 0x198432d865d0b0a) (w 0x9fe0ea84570dc6 0x1ad215ec377061d 0x6cc03280a30302 0x196020852b034e)) (q (w 0x14ac37e88070d51 0x10603280410e0e 0x19605c80b10e3a 0x6065048afb0c69) (w 0x17540ea89fb090a 0xe3c38b8457080a 0x6ce1e58688834f 0x1bcc03281a70e22)))) (q (q (q (w 0x10605c80b10082 0x1ebc0ea87f50d75 0xe3c38c87030172 0x12243cc40658082) (w 0xb1e40782c0834f 0xc2604b83e10739 0xd460fe856504f6 0x10da1b8c05702d9)) (q (w 0x71c22743d3816e 0x214203ac07900ea 0x7dc5394079805e 0x10de12b859087c3) (w 0x1da053c2c5014d 0x2b3c0b9407784ba 0x10f622c843c8873 0x69a218c0b70861))) (q (q (w 0x70403a41a788b6 0x236275808c80eb 0x267a0e0c3951399 0x11441ae444f89b6) (w 0x12264cb86e686bb 0x103a086c2c30219 0x27ec1bd8485117a 0x1d92161c45703aa)) (q (w 0xb0c3d9448d92a2 0x9841e589f70f2a 0x104383848d0d4a 0x23dc096816a8587) (w 0xf8442e89611156 0x89c12a86f10d4a 0x3a43f044b18082 0x11543d5879506f6))))) (q (q (q (q (w 0x1a9413089f70f66 0x1ccc35283cb091a 0x12c416287a10e0e 0x23a2074c0410586) (w 0x1b1a161c4771462 0x27c44f684f505b6 0x27dc23b82c305e6 0x1fc216dc4290a52)) (q (w 0x1f02258c0e91516 0x2774479866109a2 0x9844fb44c7890e 0xf7c10b89ec89ab) (w 0x143e18089f708ee 0x2a9229bc52b0429 0x66c21c824b14ba 0x159636d81f7018a))) (q (q (w 0x16461c789cb0f1d 0xa9445880d70491 0x13ec4dd89f50896 0xfcc4fd848512be) (w 0x7542b2842903ee 0xea41e7859108ae 0xfcc4eb45658602 0x16f61c7878f0f36)) (q (w 0xa1c3b689890c0d 0x17562de838f0f9e 0x1b6c3b689eb0cd5 0x16f422b81d50baa) (w 0xe3c0fb8565037e 0x6fe101887113ee 0xe3c0df89cb0e4d 0x6fc01f8537037f)))) (q (q (q (w 0x14c626a8530837f 0x14de1bb80591431 0x15961f98a0f1375 0x198422485850b39) (w 0x9fc08b8817090a 0xb4c2cc842f09e2 0x115c1338429071e 0x1a3c05a80b703aa)) (q (w 0xb8c1d0427f855a 0x9fc4b18485088e 0x9fe0ea8429055a 0x1f343a480390b31) (w 0x18dc31585a90b0a 0x2b342cc4039871e 0x15ec3e887cd0e92 0xe42b8830d02de))) (q (q (w 0x10ac2178469022e 0x75422b838f05a6 0xafc4e185ae8073 0xe61fb8039061b) (w 0x99c2b2878b04fe 0x10a42c8845703aa 0x6fc29882ad071e 0x1e3c2b1879a8743)) (q (w 0x158c41782868acb 0xa1e2b281d5055a 0x2d42bdc5990619 0x10c44ea893507ee) (w 0xa1c3c4859d827a 0x75422b82670a3a 0xe3c29883a10aca 0x18421d0c1bf055a)))))) (q (q (q (q (q (w 0x1094169843f123a 0x10cc09e82e908aa 0x98410b8699085a 0x143c4fb847707be) (w 0x9fa287c1bf0602 0x99c01c83cb0d36 0x1a6c34f845703aa 0xab41c784290796)) (q (w 0xe628783a1037e 0x115c0ea82670b39 0xe3c34d869f0d32 0x143c01c83cb055a) (w 0x1e6a01cc1bf0742 0x1bf20dfc45708aa 0x9541ff838f1396 0x1c0213fc0390dea))) (q (q (w 0xe3c1f9835d13ee 0x106431e86688743 0x9844fb870107ff 0xfcc14d80b30d0e) (w 0x89c01c83a90dfa 0xe418b827f055a 0xe84130868684ff 0x66401c827f0dfe)) (q (w 0x10407484b10072 0x3a629f86888073 0x1aba13fc5730e39 0x1fc441088070122) (w 0xc842194091891a 0x2b5402981290a22 0xc5e12f868b020e 0x97c18b86d900ed)))) (q (q (q (w 0x5cc06f8052862f 0x1c843488337125e 0x24412f83170d9e 0x1842f943178072) (w 0x101412f805300d6 0x14c213835880d7 0x1fc412f806b0d22 0xe40488317044e)) (q (w 0x98c12c868a80d7 0xc5e20e86328123 0x1a9400d84510f42 0x1bc43d587330f66) (w 0x2444fb83010752 0xcdc1c7827e866f 0xf3a13fc03900d6 0x27dc39643378a56))) (q (q (w 0xe864fb859086b3 0xc5e3a7800f062d 0xc0418b88070d6d 0x1c4c14484510752) (w 0xf3c1d08451062e 0xa2618080910752 0x237c05986650341 0x20143e685fd0f8e)) (q (w 0x1c9c1f983a90bb2 0x202449c441d8e5a 0x10741d28303091b 0x11441f9837b0e52) (w 0x1c243968727100e 0xea41e789f70512 0x2460488301071e 0x24429583cb03b5))))) (q (q (q (q (w 0xc5c3e787968123 0x236c1e587a30f16 0x24400d869b0e56 0x246180838f0752) (w 0x2441c7826301d1 0x3a601c806b04fe 0xe3c22689251471 0x14d42b7811c83b7)) (q (w 0x20ac2cd80d105ae 0x2d4209811703b6 0x7b43228419016e 0xab4162815f071e) (w 0x2bec32f411d87e6 0x76e4fd84850a4a 0xfcc08e82898e26 0xa4068411d855a))) (q (q (w 0x28e446982d305c2 0xfdc2cc40d18852 0xd5c3a48acd0982 0xc0c2c987d10f9a) (w 0x34408b883b0416 0x1e2c388878903da 0x3a41d08451023a 0x2441568301071e)) (q (w 0x34601c806b04fe 0x28941f98659132d 0x117c22e87150f16 0x2441c780d10036) (w 0x34601c806b04fe 0x154c46581090415 0x10a43f085e30b52 0xa7c344869903da)))) (q (q (q (w 0x59a074c52b0752 0x1a7c0f683df04fa 0x3a422883010d12 0x3441e5869b0036) (w 0x1ac180827f0122 0x37c19b40918072 0x14c094884b0046 0xc0404880d184be)) (q (w 0xe61d4803900d6 0x1ca035c4db049d 0xe4085407387fa 0x3a601c86a08123) (w 0x42621483230335 0xf9403983850c7d 0x1ebc477852d07c6 0xcb4084879d08a2))) (q (q (w 0x24408083c90ec2 0x3a43748257018a 0xe43d280650056 0x1cbc2bb871880e7) (w 0x1eda039c03900e6 0xe43c880391516 0x1b2c055866c8123 0x29a445584390496)) (q (w 0xebc3dd80b30f3a 0x42612981f70dd2 0x23a410e812d12c9 0x29a4455410b83ee) (w 0x94c1f086410216 0x1cc374852d01d2 0x42e04880390e5e 0x47607483c90121)))))))) (q (q (q (q (q (q (q (w 0x138c0558157059d 0x190422784390496 0x1e7432f83e10852 0xe3c084835d0a9e) (w 0x42c3d781f70dd2 0x1cbc07482530f6e 0xe408e876100e6 0x4b41598a008213)) (q (w 0x87c36580ab0e9a 0x4044b988ab043a 0x94c08483eb018a 0x1cbc0fb809101d2) (w 0x42601c80730dd2 0x2b5c02988d30175 0x22aa085c4290252 0xe1c07684bf0936))) (q (q (w 0x27b4215813105c2 0x59e23b852d0852 0x9fe2f1876f0bb1 0xba422a813d0746) (w 0x156c0b387030f3a 0xab403986e9071e 0x4743b087b70212 0xe43d780e90122)) (q (w 0x3a64de843e8123 0x8ac260830502d9 0x196c2c2810d1126 0x13c440b86610cb2) (w 0x2dc05a838f0b32 0xe3c18682ad0d1e 0x75413382ad0f4a 0x474048876108ae)))) (q (q (q (w 0x43601c87b70212 0x151c2e182bd0649 0x259c1d280590bbe 0x2d405b83ab0b32) (w 0x15ea02cc457071e 0x27243a482350276 0xe3c08683f700b2 0x424156874b0f4a)) (q (w 0x24422b81d504ce 0xe43db811d0ec2 0xfdc02c8236821b 0x434174835d027a) (w 0xab43a587a5071e 0x115c0ea82670212 0x1edc08e87610122 0x14dc18940598072))) (q (q (w 0x1a82084c457061e 0xa4029810d8ffe 0x10a456b88d305c2 0xac09484510f3a) (w 0x1e9404880590e06 0xe408e876100e6 0x16622981688073 0xaac172878d092d)) (q (w 0x28242b88197054e 0xb0415f87bb0982 0x18042db87cd0c62 0xe3c20686070bf6) (w 0x1ce1bd81d508ae 0xc04228810b0f39 0x1a941f987f88123 0x5cc0598697071e))))) (q (q (q (q (w 0xe404d86c504aa 0x42e18080b10406 0x9f419283390a35 0x206417785470e3e) (w 0x1a0409e83d70142 0x2dc16d84770d32 0xfcc14d82ad0116 0x1a6c43886870d4a)) (q (w 0x1a5c29482c50406 0x7944b1411d93ee 0xab41f9869f03aa 0x474343868b0d4a) (w 0xe4058810b0d2e 0xf34058c8c90602 0x47606284388217 0xe4020825b0136))) (q (q (w 0x11bc02a413b8162 0xfc41f683ab0c02 0x1cc207890f0b96 0x2dc35f80a10a7a) (w 0x1eac16284fd0116 0x75422b837b0e66 0x188c24b40558e0e 0x140401d8a090556)) (q (w 0x16143e68631057e 0x181c2fd86010b6e 0x274039840f07e2 0x75402a86bf0142) (w 0x13543d9837b08ae 0x1c1c3b287ab0e66 0xee10182c5071e 0x118422b81d50301)))) (q (q (q (w 0x131a02ac7210e5a 0x6843ad813d08a6 0x1d7c20c867101fe 0x76c1434073855a) (w 0xab434780b300e6 0x1561f983a900aa 0xab405983ff0dfd 0x1c0437a829b06ba)) (q (w 0xfcc26a80550dee 0xee1c783a90076 0x71407f89490761 0x19dc17184fb038e) (w 0x4d402d88ed0892 0x8c08b816902de 0x9841d4842909ce 0x2a3a011c78f08ae))) (q (q (w 0x1e2402ac2e9027a 0x1f3442788ad0046 0x75415f85ad0b62 0xab426a878f08ae) (w 0x1d6437e87950e4e 0x42c020813b0076 0xe404d838f0162 0x222c55987f88047)) (q (w 0x89c35d80a1013a 0xee1f98039071e 0x16dc1408743057d 0x168c2a186070422) (w 0x2dc35d83f30142 0x1cbc156868f0116 0x1e443db83f30076 0x8c3d2874b0e06)))))) (q (q (q (q (q (w 0x166408440238072 0x14ac10a868a8077 0x4f422a895c80e7 0x2c61e386908117) (w 0xf9420b849d14ad 0x10b426b87dd07c6 0xf7c4fb88ab042e 0x3da084c52b08ee)) (q (w 0x106c0c480eb00ea 0x7e40fd83e30822 0x3ae2958223132a 0x7140e389550981) (w 0x112408182e309f6 0x5bc09a86cd11da 0x20a07bc42902d2 0xa403a844902ea))) (q (q (w 0x12141b6897f000a 0x15c403c82e11156 0x10bc46980eb095a 0xea407b8117023e) (w 0x1a7c0ea82270406 0x139c2148a670212 0xe2434740758a56 0x1a62075c2c5071e)) (q (w 0x3ac059807500aa 0x18c456685430aea 0x1f344278805115a 0x16b42d785b10b66) (w 0x75422b82bf04ce 0x2c418081090d3e 0x1a6c34080a1013a 0x1a143528687055a)))) (q (q (q (w 0x26c1c78073058a 0xf2c02080230072 0x28c38540418046 0x28c35b40558d5e) (w 0x2f446b40738e26 0x28602086a080eb 0x22ac477841112e5 0x190448b821f12ca)) (q (w 0x1ba412981f707c2 0x18543ae40b18202 0x2f62f785eb0b52 0x9fc05e83890f75) (w 0xab409e80170862 0xba43db80b10e5e 0x59c3ce86bb08aa 0xe404d838f0172))) (q (q (w 0x1c0c374874b0f4a 0x8c20287f10602 0xd7200bc0a10082 0x22ac3ce897307d6) (w 0x31448b821f0336 0x2c6374825303ee 0xea05cc4f11559 0x2e429183f70756)) (q (w 0x201444d8acd01d6 0x16bc2d887cd0fca 0x1cbc15682bf0b5a 0x99c35d809d0162) (w 0x75422b80650f6e 0x4043f880170f5e 0x101401c809b071e 0x1c0c3a587a50046))))) (q (q (q (q (w 0x1c6200bc0a10082 0x1f6a011c0391002 0xbc4558403b9522 0x1964d180388083) (w 0x2b1401c409d879a 0x19414f80168143 0xe404e80548163 0xea418b8ad08173)) (q (w 0xe404e801700ca 0x1ae2039c03900e6 0xe4051807308a2 0x1ce05c80b10a52) (w 0xfcc1bd89fd132d 0x116422d878b0f46 0x5c05c80730062 0xc605885290142))) (q (q (w 0x15e41be81450819 0x2dc50f85430cf6 0x1e3c1f9829b0166 0x1ce15682c502be) (w 0x199407281a11055 0xfcc14d84190166 0xab411382630752 0x1cc05184510d6a)) (q (w 0x98c04f80a50a52 0x1ce01c809b002e 0x116c22e89d30a41 0x1cc00d40b988be) (w 0x7b415680550172 0xe3c05080b10062 0x27403280170072 0x114418b87128063)))) (q (q (q (w 0x15638588db0e2e 0x27dc38b84510511 0xfcc02a8709055a 0x1c54008870b0e3a) (w 0xea404e80310e22 0xf2c00b806504c6 0x184165401180ca 0x2794326805305ba)) (q (w 0x26c12f8acf0063 0x1a4400b80110072 0x15418080d080ab 0x15600b80110752) (w 0x34412f8acf00ed 0xe404d80170752 0x8c008c0550022 0x5c0af810c8047))) (q (q (w 0x1a8202ac0230022 0x15401840618022 0x5c37480390136 0xc601180110ec2) (w 0xe600888010071 0x1c6400b855b00c1 0x24201cc0110072 0xe43d78023021a)) (q (w 0x5c015815f0062 0xb82008c0110f4a 0x92200bc319068a 0x29444f6402389be) (w 0x714575402b8852 0x14a423b831e8063 0x8a441440398852 0x444125405588ee))))))) (q (q (q (q (q (q (w 0x222030c19b0226 0x53c21a82590dbe 0x1ce0dd818880cb 0x1b2203bc0110e45) (w 0xa3c37540318062 0x443b440898502 0x276008870c8123 0x28b43ef889d10b5)) (q (w 0x2a2050c3f3055a 0x2a616285350ac2 0x2c61bd81d5058d 0x2e60ea81d90cd1) (w 0x145c28981fd1275 0x2682035c06b049e 0x11dc01540d186b6 0x8cc26780e88057))) (q (q (w 0x114c3ad40e99112 0xb82075c1bf0ebe 0x163207bc56b064e 0x22452a410386ea) (w 0x4260e582be8113 0x422044c0890556 0x9bc07a4109855e 0xa3c0e782c081eb)) (q (w 0x7e00f80a88217 0x213c451822d0881 0x213c3f28ae68153 0xbac558410d890e) (w 0x47e24c89828227 0xa9409dc0d30491 0x59e44283a2828b 0x28220b9c1370b15)))) (q (q (q (w 0xcfc239417588ae 0x66e0fb824a8303 0xfcc31983330ed5 0x1b4c42a83c50fd6) (w 0x24cc17f41a18ee6 0x112c12584990772 0x1440ac41bb8892 0x141a0acc449088e)) (q (w 0xa5c051820910c6 0x46c16b8838837f 0x7960e282b683b3 0x8464d38011148d) (w 0x1c92114c4511501 0x188423a407780ee 0x27dc3ba422b86b6 0xa9419987f6845b))) (q (q (w 0x1fac0fb876b0eda 0xf2c3b4877707e6 0x55c52442338bca 0x7dc062824b0872) (w 0x155a119c25b0466 0x71448442359136 0x8de0c181530c76 0x8cc386828b0161)) (q (w 0x1be41e687550d62 0x1b4c1d483f30c66 0x2c62f280c50eee 0x2c605883cb0ed1) (w 0x92415285450d61 0x1dc44fb877509d6 0x99e12d87770162 0x25f4330855311b9))))) (q (q (q (q (w 0x137c0008485096a 0xa34273826703d6 0x1c344fb87750eee 0x21541e587690466) (w 0x31412d80b10ee2 0x99e12d822c8163 0xcca0d5c4eb0355 0x1ddc0d5869d12d2)) (q (w 0x314119870d04b6 0x2c43b5845504ce 0x48c2e941ab928a 0x92443381ff03c2) (w 0x31412d86d3086e 0x17ec0d087768247 0x48c15280c5081a 0x68c07f80868247))) (q (q (w 0xdf4339806702fe 0x2514091408786da 0x96c0d586f9010e 0x48e36987ee810f) (w 0x31409181e1010d 0x1da43f581ab0df2 0x10f2043c8550796 0x822091c4ef09da)) (q (w 0x17dc3bb41a1851a 0x1dc4058876b10aa 0xf2c3b487eb010e 0xe541fb87ba810f) (w 0x6ae12c87508163 0x128a119c0291151 0x112a133c327068a 0xb82137c111022a)))) (q (q (q (w 0x10b41a58009079a 0x1ba408a810f085e 0x3c36e42878d0a 0xa007c1150222) (w 0xe0f6809f014a 0x1d32144c09f1531 0x43c262428f878a 0x5445044115822a)) (q (w 0xa7e1af82fe82a3 0xcbc194828f14ad 0x1282147c287066a 0x70e22584470386) (w 0xb2c16884a5114d 0xca419a828f0422 0x8a2157c287065e 0xade1c7839f118e))) (q (q (w 0xaf605580ad0c09 0xb1e05f80c70c09 0xb3e02f80630c09 0xa4c28488770e75) (w 0x1544158820c85a3 0x20c43e98ac6841b 0xb6e1c7881e85af 0x27c216ec2930a09)) (q (w 0xbe408f42f1896a 0x1660ea8058860b 0x542186c28d0b11 0x3a20a8c1d508ae) (w 0x1282074c13d05d2 0x1344e3430f8306 0xb6619d82d8809b 0xc5e26684d30bd9)))))) (q (q (q (q (q (w 0xc663038a970bf9 0x10ca13cc42904f1 0x1c60388079069e 0x243203cc3f31371) (w 0x27438d431f855a 0x1bbc16a839e813b 0x1f943ed84f30996 0x7342fe85fb100a)) (q (w 0x11444f0840f03a2 0x121c52083f50e3e 0x13ec484432386f6 0x1a22194c3b9046e) (w 0x27604e870f078a 0xcb62d4861307b1 0x10b4217834b0465 0x1f9410d42338256))) (q (q (w 0x27427584070bf6 0x1714220421b86f6 0xc261848276866b 0x1484330832d0cb5) (w 0x1124028829e865b 0x1461e384291306 0xeea19bc47913e1 0x101a19fc4e10486)) (q (w 0xe7a1a2c3f506de 0x33c12543578b32 0xb64189435d83fe 0x13ac1aa42d9862a) (w 0x28c44288ce86ab 0x17f440286070aa6 0x7160e284a086bf 0x1ca1c2c4eb10c9)))) (q (q (q (w 0x11c2039c26d033a 0x2aaa1c3c5410c36 0x247c3da42f785ee 0x10a4096842d0352) (w 0x8f40e284488713 0xe860fb8351043e 0x7dc10f823f0131 0xbfc4c083a08133)) (q (w 0x93c1b2826d002a 0x340fb84290896 0x254049839909b2 0x8f410f43a18736) (w 0x521d2c1f704da 0xb84179c48305e6 0x85c217842d0696 0x10a41a887c30532))) (q (q (w 0xe6426c8185000e 0x11221cdc39b012a 0x24c1cd83a50742 0x260417f40938852) (w 0xd9427d80cf002a 0x342258449049e 0x24c271827509f2 0x560c3842903ee)) (q (w 0x10bc216834b05e5 0x23c3e182190a32 0x13e413a80150132 0x138c13b84f704e2) (w 0x7dc21481850126 0x1c0c16887ae802b 0x11ec48f83890d76 0x299c21684690352))))) (q (q (q (q (w 0x53c0a98189025a 0x24e00a80130852 0x864216847b0389 0xfec127824b0312) (w 0x5400981f7011e 0x24c224844b06ca 0x6a4111408f8852 0xfea049c12d085a)) (q (w 0x23c0498189019a 0x7dc2148013002a 0x19e428c88828027 0xe744b640158262) (w 0x11ec19882230312 0x19e421682ff0a32 0x1fea047c0050262 0xa640c4409987e6))) (q (q (w 0xb7c04982230906 0x23c217842d0a32 0x55c16681310cf2 0x112422386e10222) (w 0x23e00981f70852 0xcc28c82f70595 0x10a40968093085e 0xf42049c01303ee)) (q (w 0x112c499825504a6 0x7dc21482f702ae 0x12d410a874c819b 0xcbc16581c30856) (w 0x4c21480cd059a 0x9541e8408f811e 0x23c1f08679002a 0x5614381f70852)))) (q (q (q (w 0x2aaa047c2af0bf1 0x126424140cd85f6 0x88c216800b0532 0xb2c019899905be) (w 0x4c414741118852 0x6244408111085e 0x111c13781530126 0x33400981f70896)) (q (w 0x120a088c429002a 0x138c0a985690a1a 0x2c44083970312 0x10b428c82df0446) (w 0x24c1668131085e 0x10a4066801303ee 0x5408882f905ea 0x43c08a8a288027))) (q (q (w 0x44417a80130012 0x2332004c429002a 0xcc42504013872e 0x2a743c0401588ce) (w 0x4434a40938df6 0x4437d41118d26 0x28c15841158df2 0x207435941a9903a)) (q (w 0x8663b3870f0f0a 0x93e1a7834d13e1 0x75c47d85c102e9 0x75e348869f0d9a) (w 0x1a1c0eb87530105 0x61c23341d7890a 0xcf4377426f89f6 0xb0415d8509035e))))))))) (q (q (q (q (q (q (q (q (w 0x100a0c7c18f0506 0x25320d7c3270656 0x81623b89f1040a 0x10a409485190c8d) (w 0x644281425d84ba 0x84a13bc2910572 0xab414982b910ee 0xa4606582c6851f)) (q (w 0x8aa157c4a90f4d 0x11641c3422b88b2 0x6a614b81a88563 0x432068c45b01a1) (w 0xd2c133410d88a2 0x3a622a80e884cf 0xa0ecc0a503b1 0x25e40c74003858a))) (q (q (w 0x9cc2cb82d6831f 0xb1e14687d305a6 0xb2e0ff86ed011d 0x130c22481b902b1) (w 0x2b5c09482fc859b 0xb6c35f42d18852 0x13ac13b899c85b7 0x19643e986610b6e)) (q (w 0x4a400b82cc84ef 0x27b421484470262 0x2af40c4401793e2 0x2a7a166c4df03fa) (w 0x70a179c449090a 0xcac1ce42f585fe 0x137439c88a7000e 0x7dc128866685f7)))) (q (q (q (w 0xbf60ff876c84a3 0x6ee0a7831d0375 0x1a8a18ec7d90f69 0xfcc0ed432f879a) (w 0x1ed418e8793055a 0xcf619787b483b7 0x1ee21a6c2ff138d 0x2a2a0edc79f03b6)) (q (w 0xd3e18e87930136 0xc743c983d70f71 0x76c19e876305d2 0x85404e41db8e0a) (w 0x8563da81db0e62 0xea41e7834f0239 0x76c398809d04aa 0x1ed425282151222))) (q (q (w 0x4763da832f063a 0xc743c988070d79 0x1d8a08ec7b9023a 0x1a8a10ac79f0bee) (w 0x1cc43da85330886 0x47608e831d03b6 0x17f449c83070811 0xfcc2ec88050f9a)) (q (w 0xc0c185848c83b7 0xfcc1c781db073e 0x4743d4801a83b7 0x1e4c0ed87628037) (w 0x1ee400d83cd063a 0x166200dc6a30f6a 0xe9c1d183910726 0x1e141e287b4823b))))) (q (q (q (q (w 0x17a20edc7750036 0x200c42942558526 0xc0e07484d109a6 0x11e023894f138d) (w 0x22da183c38f073d 0xaea185c5fd0996 0x20141ab431d855a 0xebc01080a6865f)) (q (w 0x201444987e1073e 0x62c24486590cb6 0x195c17480c500c2 0x1c2443882eb05ca) (w 0x29e44528a5f0436 0x27438584eb07e6 0x1c341c781b30e22 0x8638e83c50e1e))) (q (q (w 0x9dc3e986d11519 0x27630f84eb0cb2 0x29e1f6839510f9 0x1a220c5c48b13c1) (w 0x103a010c6290042 0x15020c7c293031e 0xa0c37741b38556 0x8601087188437)) (q (w 0x9de1f082910f85 0x23c2172c42913d1 0x91a0e6c6ef039a 0x82018c14f0062) (w 0x132c45d42eb8012 0x17f44028297119e 0x6c3ba433d881e 0x33c047434f8f0a)))) (q (q (q (w 0x6a435940cf81aa 0x114021824c870f 0xe260ed86a28087 0xe564e88863041d) (w 0x1dc1cbc3c50d15 0xd601a88b280ef 0xb842168131149d 0xbfc19388a70906)) (q (w 0x1124223818302aa 0xb420aac42902b2 0x5662148ad70b9a 0x1dc39880990e65) (w 0x10a40b88001090a 0xd3a03bc3970e4a 0xb340dd4099878a 0x6ee04c86a282e3))) (q (q (w 0x41c25c818d02e1 0x5c621489a504b2 0x1afa0c6c0870d25 0xb4c485865912fa) (w 0x96c27384b50856 0x6a42148001090a 0xb360048021051a 0xb3435289d912f9)) (q (w 0xa342148001090a 0x1a02166c0090042 0xe5e01082ff8352 0xe6e0dd8009031a) (w 0xb341cd83c50d65 0x840dd818d0352 0xb1c48542cd8012 0x1a440ba862d058f)))))) (q (q (q (q (q (w 0xe6e34981d5051a 0x96c1d0c53309cd 0xe961668405079e 0x293a032c6ab00c9) (w 0xdac44343a78906 0xc6c250844b06d2 0x25404b82fb07f6 0x139c0ff84290002)) (q (w 0x10141668533020e 0xc9c1d340958012 0x119c13781850386 0x4004809509c6) (w 0x14cc08381ff0852 0x229a04ac405059a 0xcc419581c30636 0xe9417b808f012a))) (q (q (w 0x128204ac2cd0852 0x7fc1fd80af064e 0xf0406680cf011e 0xb342148001012a) (w 0x71c17181d6811f 0x41e284a10386 0x1014193886d049e 0x4ac01382cd0852)) (q (w 0x25604782df1472 0x25e002832705e9 0x23c04a82cd0852 0x41b584a0812b) (w 0xd841c640cf8852 0x41c0678082820f 0x33e20284290002 0x1a7c0dd839b0d0d)))) (q (q (q (w 0xa40d58001090a 0x10a404a88a71332 0x23c0028007059a 0x5d20ddc0090042) (w 0x1e0437d87570172 0x193c135839f071e 0xa3448582730c5a 0x6ec1e28099010e)) (q (w 0x120c0c1819f019e 0xbc21681ab08d2 0x229c16989990052 0x12140048021012a) (w 0x1c16684290002 0x1a4a047c08f000a 0xf341e0834f072e 0x442047c009011e))) (q (q (w 0x26604780958782 0x53c529832900c9 0xca2032c42904b2 0xed40304175888a) (w 0x248c0d5c50b1416 0x3342738999085a 0x11f40038405079e 0x10a404780650012)) (q (w 0x27c424081aa8377 0xc9c1b4833f0376 0xf3c0ba844b0386 0x10a4000840509ce) (w 0x12ba0bac065011e 0x33c05c891b13be 0xb40138977019f 0x12144f88a3908d2))))) (q (q (q (q (w 0x194004847d0002 0x33a013c429011e 0x10b4491846903ce 0x9c4cc8029005e) (w 0xda41dd847d0732 0x70c0a9823f064e 0x23c00084850896 0x3340ba800900ca)) (q (w 0xf7403540278852 0x8ec27283b701fa 0x11fc23e800b0026 0x7140c181c7149e) (w 0x9c17c844509f6 0x19404784290002 0x26408881750012 0x4e03b869f011e))) (q (q (w 0x248c250812f01ed 0x1940628061046e 0x24009825b079a 0x1dc04784290002) (w 0x14a446d80548003 0x1dc004808f0002 0x236c01583de8003 0x25c09940138012)) (q (w 0x27c451c88a7034a 0x6a435a40278852 0xef434b402b8ed2 0xbe2758394805b) (w 0x2a016c3c50059 0x4016405585be 0x139c21080fa805b 0x18611c82430482)))) (q (q (q (w 0x6141ce846709c6 0xd8c17083a7000e 0x9c193833106ce 0x111c00483c7150a) (w 0xac214844902ae 0x1e4a035c0090042 0x184505408f8fb2 0x6140038015073a)) (q (w 0xda41b583a7015e 0x70c0a983270662 0xf1c00484290896 0x293c1a583a6802b) (w 0x9c00a84fb0306 0x1a5c0048429078e 0x4016808f00d6 0x210c3bc401580ee))) (q (q (w 0x23c00a83cb010e 0x401680090042 0x443bc401580ee 0x4441e58087004f) (w 0x1dc000802d002a 0x2401c8012802b 0xb60b586968027 0xba01cc4f906a1)) (q (w 0x8414686bf1346 0xbc18b81be805f 0xd4427486930042 0xf2c1de82b3050a) (w 0x43c08b8189005a 0x27c451c846908f6 0x23c21489a50012 0xd441b402d8026))))))) (q (q (q (q (q (q (w 0x12dc028402f885a 0x14bc1de8417083e 0x2c11e8038806b 0xa7c14283690896) (w 0x24214842300a2 0x8fc07e400b800a 0x47c24c83670892 0xc2427c827500aa)) (q (w 0x2a1447640398852 0x9ec1ce823d0662 0x105414280391416 0x7f447580130016) (w 0x11e41708005000e 0x11ec0c48309006a 0x2694004852f005e 0x10a41de83c7001e))) (q (q (w 0x13e41ed8a0a800f 0x6240fe800707d2 0x3c017847b08f2 0x241e383bd0a5e) (w 0xac0098429134a 0x23c0048021005a 0x403b80150026 0xc417b82ca8003)) (q (w 0x964364817100ca 0x621480770002 0x1e35880110d65 0x2620585d7137d) (w 0xb4c19b87d704f1 0x441c7839f0742 0xfb452f86be8017 0x4400d879509da)))) (q (q (q (w 0xf2c1d98794801f 0x63c35f40138d4a 0x17f4328801307e2 0x178c40288470b6e) (w 0x4400d8795058a 0x1e1c35283cb001e 0x10ac25a88a6801f 0xcac214827909ce)) (q (w 0x3c1cf800b05a6 0xe3c35283cb04c2 0x682005c7870022 0xb6c3c3400f83da) (w 0x4005802103da 0x4e170868c8017 0x2a00ac3c50d49 0xa4409400b878a))) (q (q (w 0x212c1688ad70e6a 0x2c35240298852 0x8cc0ac400b8eee 0x11ac2aa402b8852) (w 0xab42a28680805b 0x1f94179402f89d6 0x84c4358649026a 0x98c349403189d6)) (q (w 0x1da44c98a34806b 0xe6156828d0a5e 0x215401c83cb0a65 0x139c34984fd0002) (w 0xaa01cc00b006a 0x13f401a869304ba 0x843f583011096 0x283c52040398072))))) (q (q (q (q (w 0xfcc00082ad06f6 0x1dc4005876910aa 0xf344fb83cb0eaa 0xd401c86930eea) (w 0xf2c475869e806b 0x10a4018403984be 0x7b4146800b00a3 0xe600080390042)) (q (w 0x40f6828d00a1 0xf3412e40518016 0x1a5c3c780510042 0x24fa01cc4fd0072) (w 0xe425284fd0a66 0x1561e5868080a3 0x401081ed103a 0x212a028c051006a))) (q (q (w 0x13f4028825f0056 0x1de201cc039094a 0x23c00881110796 0xb1a01cc0350072) (w 0x1f9c0054051851a 0x19601c800100c3 0xd40008a790015 0x13f41e68065130e)) (q (w 0x7b410c40658072 0x1ae27e80010042 0x212c27e82630055 0x13f4032806b04ba) (w 0x109c167402b879a 0x28ea029c01100a6 0xf400140658146 0x7b403280068007)))) (q (q (q (w 0x2c15680530042 0xac1a782630002 0x173c3f04007806a 0x196414688050536) (w 0xe3c1628a350fce 0x1a0414980608057 0x1c08886950d46 0xa2003c0010072)) (q (w 0x28b2014c0070782 0x84c32985a90006 0xe614682ad10f6 0x7b41188003045d) (w 0x1a044d18a3a8007 0x8401a81ed055a 0xf1400580010052 0x9c3b44007800e))) (q (q (w 0xa64f985ae804f 0x2c00082ad0576 0x1a8c01ac6930a92 0xf41de8110807b) (w 0xab4005403d8d2e 0x28bc01040538002 0x19641a86b480c3 0x182035c2930d69)) (q (w 0x1294299803d051a 0x12140aa406189fa 0x1f941e683c50a42 0x12940308a870b5a) (w 0x1bf4029803d044e 0x13ac27e8001000e 0x34429040618016 0x2340f9865907f2)))))) (q (q (q (q (q (w 0x73c0e5803113e6 0x10d421480290572 0x13ac00386fd00a6 0x400587f100c2) (w 0xf43b483c50ef2 0xc60f681608053 0x1de2014c06b0051 0xa40478091078a)) (q (w 0xc433f4029807a 0xf2c0144031851a 0x61c0274029807a 0x13e1e685da807b) (w 0x4a030c2e11471 0x4e2148007025a 0x139c17082f1015d 0x184009813304c2))) (q (q (w 0x27ec21484fd000e 0x37450d40138052 0x282c13a827101f2 0x126c0c481f90612) (w 0x139c1ce8533035e 0x1014003813304c2 0xa44fd8429050e 0x119c50540618656)) (q (w 0x6140968201073a 0x34000822700c2 0x28e2030c32b0186 0x176c00980610546) (w 0x13f40038001044e 0xa44fd8429006a 0x13a009c035079a 0x10a44fd8013000a)))) (q (q (q (w 0xa40038001044e 0xd61e08013806a 0x2312027c3c50025 0x273c34086370526) (w 0xa41bd89fb090a 0x1a7c01a869108ae 0xd6003804f0d0e 0x2741a289ab0b8d)) (q (w 0xce419b82d30d26 0x197c52b88051016 0x14840fc88810cb2 0x121424d86910312) (w 0xc141e0802113d2 0x1a1c018842913f6 0xb14275804f0d36 0xa40008007050e))) (q (q (w 0xd402984a50026 0xf6c1f340138016 0xf741dc80fc8063 0x295c0e181110802) (w 0x7940c4849f038e 0x10140188a0b03f2 0x10a41618a67050e 0x1a8c273822704ca)) (q (w 0x27ec00080070026 0xc6c34840318052 0x263c51c88ed02a2 0x1a7c0188517042e) (w 0x1a1c00582ad0586 0x121421480130d46 0x139c132802913f6 0xc60038001044e))))) (q (q (q (q (w 0xc427a84f70979 0x299c01489fb050e 0x411384e704ca 0x10a400986a3000e) (w 0x27c410b80ec8063 0x994018847f11a6 0x1c000822709ce 0xc621480130d46)) (q (w 0xab40a880950d21 0x1a8c01885290d3e 0x1c00586870026 0xa44fd84850002) (w 0x13342ee822e8063 0x18ac2d487e50a42 0xab422b8a090c6e 0x2c01481d506ca))) (q (q (w 0x20fa01ac4850002 0x75401a896307e6 0xa40058001055a 0x250201ac4850062) (w 0x3fc05c8963078a 0xa400582ad0a4e 0x10a402684850062 0x1c1b28001044e)) (q (w 0x68c4914035806a 0x7244b58083116a 0xfcc1e28780809b 0x114002804d12c6) (w 0x1c0421488ed138e 0xd941b080350f62 0x89c242849906d6 0x41568013000e)))) (q (q (q (w 0xc9c01880290016 0xc201ac02913f6 0x20a4187404f878a 0xf40e14053949e) (w 0x9844fb84a1038a 0x11fc4f8834900a6 0x100c1a6834f0422 0x4c0038405044e)) (q (w 0x10a401a80310002 0xf34027802913f6 0xf3401840358062 0x1e0411a8674807b) (w 0xafc1f985b10eae 0x12c45a804d12c6 0x70c525810705c6 0x11f44f88a6708ee))) (q (q (w 0x141a7811505c2 0x89c01e834d008e 0xab40098007080a 0xcac19880010016) (w 0x27ec2428429006a 0x601883c50052 0x1c12003c3cd0129 0xa4c359400b9596)) (q (w 0xa6402811c8027 0xa3443c88690619 0xd612f80208063 0xf60f682ad0b3d) (w 0x6ca023c13d00b1 0x67c535404b854e 0x13e3fe8a88809b 0x82029c28d0a99)))))))) (q (q (q (q (q (q (w 0xf1434340599242 0xb61bc802c80c3 0x2042035c1fb0041 0x1e4383407789da) (w 0x1c14030800b0df6 0x178c32988e68017 0x1e42b680f280f3 0x23609080208107)) (q (w 0x82047c2030401 0x874010409184c2 0x25e1108020812b 0x8204cc7c30041) (w 0x88c010409d843e 0x33611280208173 0x82055c0ab0041 0x49c01040ad815a))) (q (q (w 0x3b61298020819f 0x8207bc1f70041 0xa6401040f983f2 0x3f6094802081f7) (w 0x82083c12d0041 0x85c010410f8262 0x47e4258020823b 0x82090c8f70041)) (q (w 0x10e40104127923e 0x4b640980208253 0x82097c9010041 0x245c0104131915e) (w 0x54e2c780208267 0x820aac8ab0041 0x255c010415792c2 0x5864ad802082b3)))) (q (q (q (w 0x820b8c98f0041 0x230401041759492 0x63e2138020830f 0x820d0ca690041) (w 0x2b5401041a387c2 0x5e00b80208357 0x820cdc19b0041 0x9dc01041af84a2)) (q (w 0x6ee15e80208367 0x1daa010c2e50041 0x70e3b981bf8002 0x7160e180110ef5) (w 0x150a0e3c161085d 0x2620b9c17306e2 0xa2c152809981da 0x75e0ea873b057e))) (q (q (w 0x297a0f2c29313c5 0x134442941e78996 0x6a0f9c84f045e 0x20140b3401b8022) (w 0x1f4c10941679062 0x1e0c1c3885483ef 0x13345198a9083f3 0x185454841fb865a)) (q (w 0x232c24385a5065a 0xab419641ff855a 0xb3c0964201827a 0xf2c3c1412d831e) (w 0xab40f680308407 0x13f43c1812d09d6 0x35c02480f48063 0x5ec0398adb01ba))))) (q (q (q (q (w 0x5fc04b8095112a 0x1b5c0c780fd059e 0xe601c805281af 0xc426f885501ae) (w 0x1e0c11382630002 0xc627e82030a66 0xc408f80390ecd 0x27da018c7870f06)) (q (w 0xc8a01cc78304c6 0x1cf43be8787055a 0x1d5a06bc0010ef6 0x35c07ac783079a) (w 0x80c3bc80390f02 0x215401887850f06 0x2a6c3c340318f06 0x233c1ea84cf05ce))) (q (q (w 0x2014427863101e2 0x17ec30082d50ada 0xcf442286070bfa 0x1cf41bd8451081e) (w 0x28c14580010ef6 0x5fc08b820c8073 0x1e044fb81e30f0a 0x1acc14580a30072)) (q (w 0x1de4131885500ce 0x19e3c180f50406 0x1e044fb833d0f09 0x19d41be86b30072) (w 0x80c3bc885500ce 0xe607a878304c6 0x2b40dd82911059 0xa44094406781ee)))) (q (q (q (w 0x1c9401c8067035e 0xc63c182630062 0x1d5a01cc25b13ed 0x202c3c183cd0b4e) (w 0x74c35988910b6a 0xc437d80ff0cea 0x1e1a033c2030ef2 0x16cc31889cf090e)) (q (w 0x1acc145860301e3 0x1bec000877b08aa 0x3fc33a837d0062 0x27dc3c082030ef2) (w 0x1e0c033878501c2 0x4078877a823f 0x1c92078c7810df6 0x24c08b813d0242))) (q (q (w 0x8aa049c6fb02de 0x1ec2598341036a 0x16142af863700fa 0x9a413e80930b06) (w 0x3c451082c10216 0x1bec0e980010ef6 0xa94191407b8f02 0x47c03d407d8ece)) (q (w 0x115402d837d13ee 0x1de43c180010ef6 0x1acc01886fb0406 0x19c3c280ff0cea) (w 0x1e0a033c83f01c2 0x75c35940398072 0x273c06286370b6e 0xe43c0837b090e)))))) (q (q (q (q (q (w 0x1de4000877b01ea 0x1e0c01886fb0406 0x2a5435940398f0e 0x1684418880510aa) (w 0x1c9409e87871196 0x1e0c000877b0072 0x1e1201cc0310df6 0x20fa01cc03903f2)) (q (w 0x43bd803908aa 0xe601886fb0f06 0xe404889f70f09 0x1e1a03dc7810f06) (w 0x3dc392813d10c2 0xc437d803903d6 0x4c3c180010ef6 0x1fc33a409380f6))) (q (q (w 0x1b44b881c903a6 0x215403c80830092 0x92c04d80df0376 0x6cc14882a502a6) (w 0x19c01886fb0346 0xe427e87830122 0x24c359807b0026 0xc44a387248063)) (q (w 0x4e03d80130f0e 0x3dc3c3807d0ed9 0x43bd873d0efa 0x1e0c01c82030ef2) (w 0x1e0a018c83f0026 0xc4392801301ae 0x215441f82030ef2 0xacc12640138f06)))) (q (q (q (w 0x11ec08384328063 0x12b40cb82b88073 0x184381406783a2 0x1b60d68a9080c3) (w 0x454381800b0331 0x129c00d400b80c2 0x1e6145803c80c3 0x2e2015c02b0035)) (q (w 0x2a9c349407b91ea 0xb140b986ea80fb 0x6a03fc2ab054e 0x1f9401d409394f2) (w 0x2a01dc487109e 0x443c340d78356 0x1f4c3e440e18eee 0xa340fb40f1900a))) (q (q (w 0x145207ac28d0b2a 0x11dc294842d09ae 0xf7c08e89f6822b 0x3f607e800a823f) (w 0x2a096c0130d29 0x1ac04b415382fe 0x32c0d0416f8156 0x304064874c82e7)) (q (w 0x3260c687728183 0x234202fc05f0015 0x5ec005417f827a 0xaa40e7835a82f7) (w 0x42423282bb0582 0x65e23587e8831f 0x76c0ccc38f0fc5 0x6863b480270ef2))))) (w 0xd5c8990035 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2040039),(1,93694924242954495960981525),(3,16980582601),(4,122416726315824528765820994),(5,1376296),(7,1387177408398270484),(8,16979255381),(9,14362550358),(10,16711868542),(11,8892402629997193773108),(12,10920940892388331790341),(13,8322211925),(15,3099219652963989602310),(16,132506654711860),(17,1022421581367271574),(19,139103255052384),(20,126034427787417572067147782),(21,4685909891720541560860),(22,563012082338471996),(23,83571407560759),(24,6789226072426065182870),(26,136901614182452),(28,132504305901620),(29,124826276857169123924754470),(30,571990141716307988),(31,136904298643510),(32,31133049908330788611571716),(33,855785096552194183),(35,10920981455022487576612),(37,1751958533391704108),(38,107764019208325),(39,38388006967746292936851536),(40,229256563695669),(41,68725181423636),(42,16711950364),(44,1121500773102043188),(47,84121834545192),(48,47834460495901),(50,8264573737320854249525),(51,111232981829720296198225965),(53,12013690932),(54,7464813136390581461053062255345711),(55,14315015698960621871108),(56,94569006997636),(57,105016045478050),(58,8191174121176740053134),(59,563003286044237884),(60,571987392802824212),(61,102765631444746093971669044),(62,10200981525),(63,402911936814886647944071917228903356317700),(65,4612068857383009550348),(66,139104395616420),(67,136901479833684),(68,14906410421715883859997),(69,255041945254959779763485745174),(70,95119098552372),(71,837769598262722613),(72,136901614051380),(73,4685909891720541708343),(74,846777896962129972),(75,828760198978109492),(76,855784544783220788),(78,846777896961998900),(80,4685909891718528278550),(83,53332421566534),(84,1022571721747150195295640870967),(85,84122639949876),(86,84122639835188),(87,9298240001318688718980),(88,12618144960200965808201),(92,846774597487591476),(93,112163609419913),(94,103669226418631032005124134),(96,1117010915356762244),(100,1499220),(102,846777896022474804),(103,92919806599220),(104,33854018585804027250196524),(107,103366374359080),(109,99136086609449551411879943),(112,16980295806),(113,16711139424),(115,136905305432176),(116,31133049917338539434254358),(117,1080990367828746281),(118,101717107744820),(120,1878069771338686532),(122,69827377479733),(123,12282388532),(124,12550823988),(125,139100906020916),(126,11073388584),(129,973052910991602402545413726274),(130,136901614297140),(131,11611185204),(132,175930383654953),(133,175924880678941),(134,124826276857168573095288894),(135,11074052148),(136,16980295832),(137,26296830121038208045301764),(138,1139547611097170084),(142,103916265316404),(143,9335174030108822642740),(144,846777897297674292),(145,37783470270965980770877486),(147,1121499673590530100),(148,828762946817654836),(150,1753174),(151,1121496923536261172),(152,9445872477611964604468),(153,828760199582089268),(156,2150190453584585897409895756611588),(157,968378385838825650),(160,108203030288100962167349295),(161,3800421137435417001991),(162,968375087236792383),(168,4169459609948582821929),(169,828759099466383400),(170,1139514621251829812),(171,828762948495392820),(172,1022420481855488052),(173,1035923583082487942),(174,1035927981531652230),(176,1022418281489924148),(179,1878047777884643348),(181,9187302803108221173913),(183,828752501658509364),(184,1139542110049198132),(185,968374536943902772),(186,689132665597231156),(189,828753601908244520),(191,2109625638609076444636702149255176),(192,1639371844329447468),(195,828762947757178932),(196,102266259734690),(197,34155991790804699074396207),(198,16711606356),(199,15090877874001274118185),(202,15237573608719084118071),(203,38388006967746843095203917),(204,4686035992510107721748),(205,828762947891413044),(208,67707741794003349890375700),(209,100615582687284),(211,279808000370424893023302664236),(212,68725181423645),(213,549486988999696413),(219,140754199961652),(222,4685981958111276490793),(223,16710942804),(224,436899197473169428),(225,835668),(226,139103657705574),(227,882806693041438772),(230,2211045117290069552543043582042156),(236,25692699261630871540932613),(242,4612122919274128056342),(243,563003286044172317),(249,8377402720568368475406257415856166),(253,38387453524891682654838822),(255,38387564205356124442370086),(256,38387896273771601955577897),(258,1139543212379840712),(262,4612068857384620294164),(265,208915733127228),(266,623991300413729154540505931863),(269,7707625166437311091212177925062700),(276,99136086636478846428848196),(278,1121528810715447380),(298,563003285104361501),(307,8892366584155462828206),(319,103064763508823717417771046),(321,25502392379),(323,163),(324,14647097636781151133702),(327,572025875844169757),(328,824242854582845526),(330,1878069767647412269),(334,123151745261621),(343,4686036006804967055413),(344,4575296993365510701100),(345,105015642783906),(347,34155954825252360547803204),(354,67),(356,26374619235),(363,1878069768117198884),(364,812186592599899355134134648836),(366,208915598884893),(368,112163609419908),(371,13208377720165357969481),(373,15503646772),(382,1121500773102067859),(383,83571273015349),(385,257522661221276443965124845590),(387,186922815889476),(389,194072191590460),(396,194069506990109),(398,175930383761463),(399,38388006967746290453504048),(402,15053020595190753755202),(407,8458027275215042324564024752226310),(409,124826276812127629019258942),(410,12138453053641413148710),(414,4612122914325856165917),(417,15385070990219155111948),(418,1585336894332985417),(419,186922681532467),(423,16913186940),(425,13577312602189103489072),(426,4686035998008270037021),(427,6896281735733863701920086403203078),(428,9335173998771532857398),(429,1842030525603495980),(430,968375087236694163),(431,1589817401732931613),(449,2271892347914856037619194541916176),(450,169883070341180),(452,2064508),(453,487301963811353665401371977905545115148292),(464,1135044011402985656),(489,26297162171439285639913479),(495,1139547611097268412),(536,31435871731117794429165575),(542,309519165997544756919495245870),(561,4685936918815998386249),(585,13503521126143398363182),(586,13503584177088541343790),(597,61147003104704681136571173945312116802),(605,101717107875892),(652,124258237055125),(668,1769950938648330244),(669,1585329197751713865),(671,684593878107873333),(673,1823994134176776196),(674,68727664525341),(675,1842008532686258180),(677,1878069768117198868),(678,562996686692458516),(681,3547445),(682,563009333559427132),(686,15089778950056423038980),(689,38387195238940657974698025),(691,1531270607449260037),(692,1085494518957334694),(694,3547421),(703,13023869716791220813832),(704,3481897),(706,3547433),(707,14352044320389790793794),(716,262470492295739760873408970758),(723,193520556646417),(725,27381252195),(731,3547457),(732,1747425245675167748),(737,3481929),(739,14942340130748496445506),(740,1008890439305035872),(741,119687567288493311217205314),(744,900800198816596040),(745,80273342496852),(752,34155954870293305093668937),(754,136899466018900),(760,1896082519909613618),(762,80273342496894),(763,4685981958111478079561),(770,963850593599782998),(772,38388006850642805812437047),(773,1035908187637710950),(774,83572682702980),(778,3481959),(779,7379269648765816537155),(780,49185168203596018723410627093334376484),(787,1008886589873487968),(792,3481969),(796,1819512527802261548),(800,1116993323170717828),(805,4686035991410395086877),(810,193521630584905),(823,9150157086437795315732),(851,37480722203628425615786028),(864,8389533741),(865,1117003217700716560),(887,262470492037476332793191841836),(911,69825498669118),(923,123314603042287727034376258),(925,175929444237353),(929,1819512527466668073),(931,15089819494550180372486),(934,136349240836228),(950,1121500773102272665),(989,12618036868861838114889),(990,12618036870511105556559),(991,1117019159009239113),(994,1720444885033271358),(995,1540282755446382614),(1000,3383607),(1001,3416445),(1002,3121505),(1008,186922815889428),(1009,4686035991410394767380),(1010,3383679),(1011,4686035998007800332343),(1013,688200),(1014,10268442696),(1016,786504),(1026,3416405),(1029,3514721),(1030,21542740048),(1032,563017030140936252),(1034,101715093651496),(1037,2629943),(1041,1860020734655873062),(1048,3416373),(1054,13490135126),(1056,3579060210201847570461),(1058,436895898468384788),(1059,3514709),(1060,1391659019605147668),(1063,3383655),(1065,108202698242201285109932073),(1067,193521630584849),(1068,4686036006804967112752),(1071,1035927981732978822),(1072,571990141716283430),(1079,136901613486132),(1080,136901613240372),(1081,175929444253737),(1086,436900846740586566),(1094,16912982191),(1099,1724930340168548422),(1104,1157562001754292308),(1106,572010484829167686),(1110,3449129),(1117,563017030140821564),(1119,1387141674270367780),(1125,1396185707164639270),(1136,27918999649),(1137,314474553079782138635239276582),(1151,1117010917370028164),(1157,1878069769795043388),(1159,4169450606599229538352),(1166,229253879201812),(1173,12138426031493557567526),(1174,272378244514514778272773226518),(1182,1121522761320939592),(1189,1396149973305188390),(1190,139104396042404),(1192,16711753854),(1207,1878069769794977812),(1213,10201768071),(1218,1720444885033402430),(1222,1396172513025081391),(1229,10920940888539839766533),(1236,1819512527668027438),(1239,1139540462862303419),(1243,1153060609002537147),(1248,119688342092277903713206338),(1255,13577312605488242360361),(1264,4169459613798484279344),(1269,1121496924476006553),(1270,15839584420),(1271,2535556245424471096730552237522982),(1275,139104932995256),(1283,4612194978516762697788),(1286,69827377422365),(1299,139104396001444),(1311,1135039063399170237),(1312,4685968444013859700798),(1313,99135754523020228232028167),(1322,14906410421716219519017),(1324,855785096552529959),(1325,1711437685778194461),(1339,7932928714643804045465),(1342,14093884498193834369086),(1345,112163609419925),(1349,572010484829167636),(1360,208915598762037),(1363,83568588398613),(1367,1387137825308483604),(1372,243207025671061508),(1373,108202919607636518030991401),(1377,69274937237525),(1385,88520954478620),(1398,455608181404255965173260918805)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2610983 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x6a0d6c6090035 0x6440e641af93de 0x6ce131800a8323 0x2a0dac1df0015) (w 0x23400541bb83c2 0x73612c800a811b 0x2a0e8c1e30015 0x1a400541d783ba)) (q (w 0x18e031800a80d3 0x2a067c0cf0015 0x12ec00541db84ae 0x51e0a3800a83bb) (w 0x2a0a4c1490015 0x53c005414b8296 0x496092800a829f 0x2a095c12b0015))) (q (q (w 0xd4005414d829a 0x5e60bc800a806b 0x2a0bbc1770015 0x57c0ad400b82fa) (w 0x57e07e842e82b7 0x17d20bec11b0715 0x18142e882e9114a 0x189c2e983c5079a)) (q (w 0x1d34000860b0796 0xac14987e683bf 0x78e0e684e683c3 0x29da0efc1df0c19) (w 0x75c0c441f783b6 0x2c0fe81f98376 0x332005c1db03ee 0x1ad2067c0ad019e)))) (q (q (q (w 0x5ea0d0c09b0342 0x4ac0fbc15310be 0x36406280c30b92 0x54a06cc1b30002) (w 0xd2c05742038376 0x137c047842d02be 0x17c101800d030a 0x2124007400d8366)) (q (w 0x2542198aed05a6 0x6cc0a9819d033e 0x40ae805f001a 0xe3c00d83a9004e) (w 0x1c9c0c180d90ed2 0x23e0dd8178801b 0x43432482dd0d69 0x34156808f0f1e))) (q (q (w 0x6cc00087890e4e 0x6c3ca84eb0eb2 0x23c1d0400d8ed2 0x2be22888e2811f) (w 0x37c09781ab0d69 0xa94057878f0406 0x4d40a6862705fa 0x1e54275800d011e)) (q (w 0x1e243ac82e90366 0x6c1d480270002 0x5240ef400d8ed2 0x25c07c806b0312) (w 0x1ae0d986db0342 0x5aa047c0f50035 0xab404740af828e 0x1c9c3b483a900d6))))) (q (q (q (q (w 0x1ae36d800d015e 0x1e52032c38f00c9 0x17c0bd406b80d6 0x1ac0d9816f03be) (w 0x37c032876881bf 0x37c018872681bf 0x6cc36d800d00d6 0x494159400d81b2)) (q (w 0xc636d8727049a 0x343b4806501f9 0xc409280ae80cb 0x1b6c00680650e4e) (w 0x4ac006c0d90366 0x109449582288063 0x19dc21682d306fe 0x4d40da819f009a))) (q (q (w 0x1144174817b02a6 0x43c482030f1e 0x134057817a809b 0x18c3ac81b30db6) (w 0xc40fb8031001a 0x4006800500c6 0x77a006c3cd0366 0x4a2018c0c7017e)) (q (w 0x1e541d481a1018a 0x2d41ab404d8122 0xe3c0d6808b0862 0xab405e80b104fe) (w 0x1da409e845505d2 0x343c5804d0e4e 0x43c483cd0eb2 0x45c08a404d8f2a)))) (q (q (q (w 0x824105879304fa 0xb62007c1ed001e 0x16ec15f88bf02ca 0x266c2a185471352) (w 0x16b455d8491001e 0x20c42c085c30c2a 0x16943e880b7016a 0x23c3c780e90b42)) (q (w 0xab40ff81ed1196 0x11543c58741027a 0x3e000878905d2 0x84c013c0270f25) (w 0x1f4c3ca80658752 0x1da404f859880d7 0x4fc0b1848f0626 0x11543c5843f0876))) (q (q (w 0x1e54000878905d2 0x13400683cd0eb2 0x74c19d8382811f 0x11040b68315090e) (w 0x2ae409f80571486 0x133c1d887bb07f2 0x179c30880b1011e 0x46c035857d0b7e)) (q (w 0x11543c58741040e 0x3c000878905d2 0xf343ac8795009a 0x1ae026829d001a) (w 0x394125804502b5 0x28c56980c513d6 0x7ac12d80010ed2 0x1e5400787270136)))))) (q (q (q (q (q (w 0x341e6804d0eb2 0x23e0c78324801f 0x1ac2a9865300c9 0x1e54026829d001e) (w 0x10fc2a58610801f 0x7c40f7811b0272 0x2abc104820f09a2 0xba422a878b0e82)) (q (w 0xf343ac80010f12 0x134146800f001a 0x1e54026828d070a 0x3e1bb86a6801b) (w 0x361d4800d004d 0x1e42026c0fd030d 0x18e44a5400d801a 0x5e2032c1cf0e86))) (q (q (w 0x54a035c24700e6 0x5240228189011a 0x2360a58568808b 0x2be23b82eb002d) (w 0x5e205fc0fd0865 0x4942164045808a 0x18c0ef40c58902 0x6940a940c780be)) (q (w 0x3540cd40d9833e 0x1de206ac1dd029a 0xb9c21e40df801a 0x3d609a817881d3) (w 0x10b416984df00f5 0x5da03dc4690866 0x1a5a086c24500e6 0x1444066411581be)))) (q (q (q (w 0xd2c51f80cc8237 0x3f4216842f0a32 0x3e404b412b8852 0x3f404685190312) (w 0x23614384290042 0x3c204ac0f90129 0x36a078c46905a6 0x56428c40db85da)) (q (w 0x6600c8566825f 0x32c04c407f80fe 0x12e02585b88133 0x1f4c48581810a11) (w 0x4e632a87b2826b 0x53c005835d018d 0xfbc1ba808e8017 0x31e30b8744811f))) (q (q (w 0xab415d881b0005 0x2e143800a8007 0xfd41b7848f1481 0xe001803c829f) (w 0x1a4201ec1b101a1 0x130a068c69908a2 0x7f4124415d88ee 0x58e14382b30312)) (q (w 0x8c12680c5028e 0x58c0a3824c8047 0x69c03686ee818b 0x11b4427863105ce) (w 0x180426484ed09de 0x281c45d85550bf6 0x1e943b0837b0caa 0x1bc079406d8e96))))) (q (q (q (q (w 0x15b41ba837d0b0e 0x194c45d83ef07ea 0xa5c52d84eb06aa 0x3ce0d486ba80df) (w 0x5520b2c2870311 0xa1c1594155850e 0x1ce143807282d7 0x7e2086c2870219)) (q (w 0xa1c022416d850e 0x1ae143806a808b 0xa2c207835f0ee5 0xd7c207417786f6) (w 0x1ebc0bb87908303 0x1a820bbc6bb0ec2 0x1a841df81770786 0x6161df86a082ef))) (q (q (w 0x59c2d7831d0f6d 0x1aec3b980a30516 0x6261df8790830f 0x10cc031826705c1) (w 0x5ac0dd812502a6 0x11dc0ed8023056a 0xd142d7808e8047 0xd7c0b381810816)) (q (w 0x1ba047c0a30516 0x20c1068193003a 0x1edc04780230f6a 0x28c145874b0f4a) (w 0x1cbc06587610ee6 0x1e443508177030e 0xc3b940238d76 0x1aec14583a90f6e)))) (q (q (q (w 0x1cbc0ed800a8007 0x8c0bb86a10006 0x1edc04787728007 0x1aec3b087a50e96) (w 0xf0c0c280030f22 0x46409a40038d42 0xb9c255400b85ae 0xe4434c80d1090e)) (q (w 0x213c31883a3099e 0x17f42fd8601100a 0x31c422840f05aa 0x1a4c348869f06f6) (w 0x4e2011c69700fa 0x1d943bb86bf0632 0x427e80230f2a 0x1a2a037c003077a))) (q (q (w 0x1a8c15780cb83c6 0x1a7c29980010d32 0x4660378003077a 0x1ee41bd833d0d7d) (w 0x1e543d987650eee 0xc1de806f0232 0x427e802280df 0x4fc19a4023877a)) (q (w 0x14c14482ed01b6 0x1a8c02781971382 0x1a6c34c84870046 0x4075837b018e) (w 0x1a5c34f86910d26 0xc03786a5077a 0x13e04387228047 0x8e01183c50005))))))) (q (q (q (q (q (q (w 0x1be03e80790d01 0x8e00183c10045 0x54c21982670175 0x60c0dd847b024a) (w 0x5ac06980c480f3 0x1bc34581cd00f2 0x1a02037c0010d4a 0x1a9434b8693011e)) (q (w 0x1bc162869b0d22 0xf040118003077a 0x2b0c2a640238006 0xf14011406f851a) (w 0x114403640038006 0x1f5429d40238ec2 0xc2c2f0406d94b6 0x147a03ec37b080e))) (q (q (w 0x79c43e4087912e 0x18e42778544811f 0x6a05dc5c70dde 0xc3c1877301e6) (w 0x31e174817e818b 0x2f41cf80b10b31 0x2c6174838f04fe 0x22ea05ec455018d)) (q (w 0x17dc35740c7852e 0x36e35c86b70d7e 0x1e1c359806d0ead 0x1f43b2406d8f02) (w 0xa5c1aa87a10f66 0x4001806d01b6 0xdec063406d818a 0x13ac3c086b30eae)))) (q (q (q (w 0x3ce00183ce80fb 0x1f63c3807d0f09 0xfcc03682150f61 0xc03e80c50002) (w 0x11ac0c8818a80fb 0x15541f884ef0246 0xa2c03680a7018e 0x1ee4174837b08a2)) (q (w 0x1e843d587b30eca 0x31400080db00fa 0x42fb81c480db 0x1dc40018013018a) (w 0x38400180130022 0x4c00887550006 0x34162806d0006 0x1b600180f30026))) (q (q (w 0x1faa03ec0030259 0x1b400d80c78602 0x64c2ae40db80fa 0xe041bc8737003a) (w 0x21040e08083041a 0x1a2a00ec2970146 0x1b41e686a5141a 0x2a82041c0c501b6)) (q (w 0x1f8400e88470ca2 0x39c162818d0146 0x36c03e806d018a 0xf34340401d8106) (w 0x7600e806d018a 0x1da2013c003004d 0x7435a80270352 0x9e1e58692803b))))) (q (q (q (q (w 0x4b400e80c500c2 0xf2c34f40618006 0x7402a80c480db 0x1041d6401d80c2) (w 0xdd41884041875e 0xfb42e5859900ba 0x17f43dd87bd0b4e 0x15641c785bf0bce)) (q (w 0xa5409a40558a72 0x1d1c144862100aa 0xa341c781ed0286 0x1a4a02ac0a5013e) (w 0xbbc043405d809e 0x312030c3f9091e 0xfb403b407d837e 0x82400f88be80ef))) (q (q (w 0x2d405b859303da 0xa3415680a10666 0x4b417483f3011e 0x1740d9822d0006) (w 0x7403e87770d26 0x158c02e401f818a 0x7c06280010ed6 0x1fac3bb8003025a)) (q (w 0x45401380c4803f 0x14a00fc003003e 0x1e843d582e900aa 0x7425280c50002) (w 0x4b4049801b058a 0x295202ac01f0006 0x74252800b0b5e 0x76404f8543051a)))) (q (q (q (w 0x6c02982890c3a 0x7b402a83d3058a 0xc096801f071e 0x17606280010f2e) (w 0x26343de84951575 0x179c30882e908aa 0x1894005805d0b42 0xa3402982890c3a)) (q (w 0x7b4049805507a6 0xe3c162801d094a 0x7c001812d0036 0x229408987c68017) (w 0x1443d085e707e6 0x27c00580c50002 0x4b400d8053014a 0x1ba005c01f0006))) (q (q (w 0x6c00582e9114a 0x2e001812d003e 0x4541e5838f0a7d 0x4b400f80c50016) (w 0xf2c29780cb0006 0x314001800b022a 0xbfc00d401d803a 0x15600f8003025a)) (q (w 0x8241078aaf02f9 0x59c2f186110aa6 0x6c14682c50fc2 0x4b4174869b003e) (w 0x434c84550006 0x7c553801d018a 0x2c08a80c50796 0x449e400b8006)))))) (q (q (q (q (q (w 0x7602a800b018a 0xac1f985e70081 0x2c1c7876500a2 0x29404f81a9003a) (w 0xc096801b00a6 0x15406283cd003e 0xc0968055001a 0xe06280550796)) (q (w 0x2e156848702a1 0x3600180fb136d 0x76001803509cd 0x80200fc1590859) (w 0x1f440f9402b890e 0x10609e82bb0b5a 0x132431181031175 0x213c0548853092a))) (q (q (w 0xba40538455058a 0x14e2a286ba80a3 0x10a02ac4eb055a 0x7740bc817b00e6) (w 0xc0a02ec003029a 0x2054350406f85d2 0xdb4422407d8006 0x5c4055815d0d26)) (q (w 0x75c022817903be 0x55407d809b0066 0x2fc0ac816105a6 0xc07e8477144e) (w 0x77c03181f68067 0x17f404d896e808b 0x19f407c85a7012e 0x17c0a981d102da)))) (q (q (q (w 0xa4c3b0808d008a 0x1a840b786bb0786 0x1f401983890ee6 0xce001812d01fa) (w 0x5240aa809502c9 0x17c0a9817b0262 0x52c0aa40838006 0x11403180cf02f6)) (q (w 0xc0b7808303be 0x213c0a080e880c7 0x17ec26484ed09de 0xa4c2aa840f1176) (w 0x4ac3ce87bf0d76 0x1d843d7837b0712 0x55403d40838006 0x5ec0e48149121e))) (q (q (w 0x5bc022805f02a6 0x103c2fe880501fa 0xdec3b987bf0006 0x146408d806280f7) (w 0x20c03d842913da 0xf0c39787af0ec2 0xcc03e80fd058a 0xce3508003025a)) (q (w 0xe2439780550f6d 0x1ee004808880c7 0x47403ec9af02c9 0x2bc4a680210936) (w 0x20e0018477040a 0x171c2fe82d51239 0xab438f808900f6 0x21c01485ae810f))))) (q (q (q (q (w 0x2b405581df006e 0x2e2014c0030136 0xcba01bc003010a 0x16bc26981f505da) (w 0x9f418e88610082 0x1c7c0a78029006e 0x1dcc15687a50d76 0xde3b08455027a)) (q (w 0x3bc16a83750685 0xa042e382b10bfa 0x42c03d8109010e 0xab438f831d0112) (w 0x5a400480648083 0x16d43e888ad1016 0x53c02085ad0b62 0x115401b81170d76))) (q (q (w 0x20c3b0879d027a 0x1cbc3db82ad0786 0x18c27e87730f4a 0x262528033058a) (w 0x16c0e9857f0b4d 0x16b4266882280b7 0x19614985450576 0x1ee24d815500f9)) (q (w 0x1862029c4eb00a5 0x3042d880ff115a 0x43c02080290cfa 0xdc0a7805b022e) (w 0x1e94252813d08aa 0x1edc15684fd0ec2 0xa600186bb0ee6 0x814057802100f5)))) (q (q (q (w 0x18c23b80290f3a 0xb14004872f0786 0x1a843c180030066 0xa6229802a8013) (w 0x1eba015c83d0d41 0x203439782ad10e6 0x1d843db87af06f6 0x2601980090056)) (q (w 0xc1a015c1e10035 0xfc42cc80510bb2 0x1bc0d780b7016a 0x1eda019c01b00ee) (w 0x243b9872f0056 0xaac1b980ba8013 0xde03282550d82 0x54c0ce80d9003d))) (q (q (w 0x2ea00fc00301fa 0x1dc1b98037026e 0xa4c12a86c1005a 0x2d42cc402d83aa) (w 0xadc1f883ed00ae 0xe3c2f080bd00de 0x10b201bc37b08ae 0x4a020c42f01e2)) (q (w 0x1a7c3b883c50036 0xc1c4803513ee 0x1e003838880a3 0xe243b8886f13ed) (w 0x20141a340578006 0xb4c09e85af10c2 0x10cc34c86a5063a 0x11dc1e2811f04fa)))))))) (q (q (q (q (q (q (q (w 0x16e001800107be 0xe2402d83c50d3d 0x6c096800700a2 0xd62003c00900ae) (w 0x241c4800710e2 0xac34540078006 0xf0409683cd0d4a 0x1ac2028c0c70012)) (q (w 0x1ddc17483f3011e 0xf1400981c30eaa 0x1d406e809680af 0x5ec0b6804901f2) (w 0x17c06183eb02a6 0x5bc35f8045011e 0x4c3b282e901fa 0x404887a1078a))) (q (q (w 0xca02dc0030012 0x1afc14980650556 0x1d9402d813d08aa 0x15c01587ab0f42) (w 0x4c00380510002 0x1cca019c009078a 0xcc394872108c6 0x41e2801300ae)) (q (w 0x4e0048051000e 0x1c009802f0d15 0xe82009c0130d4a 0x24400384fd080a) (w 0xc00980090d3e 0x4e09780cc800f 0x1ddc0e185f70bc9 0x1c34983cd0eaa)))) (q (q (q (w 0xc009402f8012 0xb4c04d88448027 0x1444216843302c2 0x74348837b0026) (w 0xe2407e8035078a 0xce001801b025a 0x2e34c800b0d21 0xee156813d0075)) (q (w 0x202c01d86550eb5 0x75415f85ad0b6a 0xab41e0803301d6 0x4b400384a50002) (w 0x54004802f0036 0xbc004801b025a 0xf04015812c802b 0xf14005801c8067))) (q (q (w 0x14cc019802b025a 0x2e2528001080a 0x10b419080d90541 0x3340b081c701f2) (w 0xae00180fd012e 0x17f403488570cc5 0x26c4bd896f03ee 0xf3434082930056)) (q (w 0x1c00080fd006a 0xae001800909fa 0xf3434d802d0d01 0xb141e0812d0056) (w 0x24003802f002a 0x25bc47080808057 0x3e404b809b01ba 0x1240b281e900e2))))) (q (q (q (q (w 0x54c00f817b0372 0x5bc022800500be 0x3f400384a50002 0x160018009006a) (w 0x1044b7809b02c1 0x1a441bd840f0bfa 0xd4009827d000a 0xc003800901fa)) (q (w 0x1e8401b8764800b 0x2c1e2812d0f56 0x2e0ea800109fa 0xe4c02385ab0be1) (w 0x1fc025835b03ea 0x6414184ff0556 0x20143e9873b057e 0x17fc22c85b70b0a))) (q (q (w 0x103c48786070bfa 0xc36081d506f6 0x6400586908033 0x54015800501d6) (w 0x1c25280090002 0xd4009400b805e 0x22009c00301fa 0x56005868b078a)) (q (w 0x1f4c245846d0435 0x7542fe89e1121e 0x1cac1628005081e 0x17841f683f108a2) (w 0x1ca415b82d5071e 0x54096801b0002 0x1c8c003837b0012 0x1600580510e42)))) (q (q (q (w 0x1dca003c01b0259 0x260028769004e 0x272005c003012d 0xc07b40158006) (w 0x7e00180f88033 0x482013c003020d 0xc093402b8006 0xbe0018058805b)) (q (w 0x6da019c0030251 0xc09940378006 0x11e00181548083 0x68a024c00302ad) (w 0xc175404b8006 0x5e001801680a3 0x8202bc0030335 0xc0ba40218006))) (q (q (w 0x16e00180ec80b3 0xe2031c0030209 0xc0af40398006 0xd6001803480cb) (w 0x2052034c00301f9 0xc0ee40718006 0x1de001817280eb 0x35a03dc00302dd)) (q (w 0xc026407d8006 0x1fe00180d4809b 0x622001c0030131 0x2400d812d078a) (w 0xef43504081800a 0x20434b81110107 0x1e42040c389000a 0x21e08a8085878a)))))) (q (q (q (q (q (w 0x4b435d81990f6d 0x26c04383cb077e 0x54c0b6801f0016 0x1c403d804500be) (w 0x2e0348435000a 0x1a8400fc52f0039 0x24002800b0d2e 0x14043400b8102)) (q (w 0x2dc05a80b0808b 0x18404587a508aa 0xe3c09e83cb0fda 0x17e09682ad09d6) (w 0x1402f83cb0f6d 0x2040058045077e 0x20c34b40458012 0x2c202fc005008a))) (q (q (w 0x4f42758061055a 0x1bc05a80b7071e 0x1a543f886a508aa 0x2c022869b00be) (w 0x2e0408009000a 0x143c783cb0f5d 0x1e42005c00b0d3e 0x2c00287890002)) (q (w 0x5c24d8164808b 0x341de879d0042 0x6c23b852d025a 0xb4c325400d8712) (w 0x10a41c780650d76 0x65200bc3cb0f6e 0x124c01e86230592 0x1f943e2898507f2)))) (q (q (q (w 0x84c0e581cf0c92 0x5c35d8293051e 0xefc096838f055a 0x1e743db8009001a) (w 0x2602283cb0016 0x2434c80010d41 0x43d740098016 0x2600580090f36)) (q (w 0x2e393803f0e5d 0x212004c0050012 0xd4c007400d800a 0x273c25684f100ce) (w 0x6f401485ad0c56 0x754156803b090e 0x3434b400f88ae 0x360028115000a))) (q (q (w 0x5e00683bd0309 0x8634883cb0ec1 0x1fc201dc28f0d6d 0x154003403d800a) (w 0x1160e480f4807f 0xfe00b803f0ee5 0xc7c156804503f5 0xd3c0688699090e)) (q (w 0x9f400e83cb0a56 0xfc00080350026 0x5c006800900d2 0x712006c03d0602) (w 0x4162834f001e 0x5c01e800d007e 0xa401d400f8012 0xfc275800103aa))))) (q (q (q (q (w 0x60078009001a 0x1407140098f6e 0x1400580010012 0x1a4c02e80588003) (w 0x1d4026807d00d2 0x51c03540058002 0x643ba8009808e 0x403e807500d2)) (q (w 0x6400487b48017 0x403e807500d2 0x9b4069802e8013 0x1ec4006c07902ca) (w 0xf040358147008e 0x1a402880190012 0x1c000807d00ea 0x1ec0ef40098016))) (q (q (w 0x403a80690096 0x403f86a10017 0x3c1e0800c801f 0x1fc005869f111a) (w 0x403a807d00a2 0x2a006c00909fa 0x1f403486a100ba 0x25441e7400f8002)) (q (w 0x1a7c340801f0fc6 0xe3c007805d0016 0x1a4002800d025a 0x1d4026809b00fa) (w 0x14ca004c0090002 0xdc0358147008e 0x1a400c8773001b 0x24252807500fa)))) (q (q (q (w 0x94086400f8002 0x51c024824711fe 0x1a400c87b5008e 0x403a804d00fa) (w 0x54c039813a8027 0x8c2fe88570d86 0x4c3ce879112de 0x9f403480510032)) (q (w 0x1d4026809b00fa 0x3e00780010012 0x1f4c1d184cb05b9 0x340074017900a) (w 0x1d403e80690032 0x360008009094a 0x19243f2814514f9 0x1e743db80190426))) (q (q (w 0x14400683bd0026 0x2403a807d04fa 0x1400380098002 0x1a040cc86a4800f) (w 0x24026809b025a 0x1740058007000a 0x403a806900fa 0xac0138162800b)) (q (w 0x16c1488077008e 0x1e00083a90096 0x1a82004c0c90001 0x14a003c7b5000e) (w 0x40038003054a 0x25ea001c7b70d42 0x15c024815b078a 0x1402880d30066))))))) (q (q (q (q (w 0xe000800300c6 0x1e024897b02b5 0x2e04d827d0029 0x6412580070065) (w 0x4031800500a2 0x36001812c800f 0xfcc545800b1021 0x6c27580010032)) (q (w 0x3e04d866e8017 0x10c126888d02b5 0x5402080e502d6 0x37c3208101001e) (w 0x1402880190016 0xe3c008801b0006 0x1edc000805b0096 0x3e00680090d42))) (q (q (w 0x1da41f981e50d61 0x1c450852f0166 0x1dc4027877709ce 0x3c031800d044e) (w 0x2c08a40118002 0x18c00184e70a5e 0x340088001001e 0x2c036878e8027)) (q (w 0x400780630026 0x99a008c00d0022 0xe40168a8300e6 0x27ac0b58033004e) (w 0x2544025876d0062 0x18c02880190d4a 0x1ecc008800f0002 0x296449640118022)))) (q (q (w 0x216417480b3054a 0xf2c34c8007090e 0x4541e380eb0042 0x129400180510032) (w 0x2c1c7800503aa 0x2400d800f00c6 0x16000800d0022 0x103c35f80170bf9)) (q (w 0x1d94019837b0136 0x18c02583cd0062 0x140088001001e 0x600680090036) (w 0x37a002c0050d49 0xc00283cb0002 0x1e 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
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
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h16 h28 h32 h44 h46 h58 h59 h64 h78 h79 h106 h108 h114 h116 h122 h123 h127 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s2610983 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1282,(R u79 Z2421 79),Z3761⟩,⟨Z401,(R u32 Z1503 32),(R u114 Z2797 114),(R (R Z3918 u12 12) u78 78)⟩,⟨(R u79 Z810 79),Z1818,(R (R (R Z3179 u46 46) u58 58) u64 64),Z4030⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2031,Z3512,Z4129⟩⟩,⟨⟨(R u1 Z44 1),(R Z1338 u122 122),(R u108 Z2480 108),Z3817⟩,⟨Z477,(R (R Z1550 u78 78) u96 96),(R Z2856 u127 127),(R (R Z3937 u12 12) u60 60)⟩,⟨Z920,(R u108 Z1859 108),(R (R Z3233 u59 59) u64 64),Z4053⟩,⟨(R u85 Z1107 85),(R (R Z2139 u44 44) u46 46),Z3574,(R Z4153 u127 127)⟩⟩,⟨⟨(R u1 Z104 1),Z1378,(R Z2619 u59 59),Z3854⟩,⟨Z542,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),(R Z2907 u116 116),Z3981⟩,⟨Z954,(R u37 Z1915 37),Z3323,Z4085⟩,⟨(R u85 Z1167 85),(R u108 Z2257 108),Z3654,(R u85 Z1167 85)⟩⟩,⟨⟨Z177,Z1436,(R u101 (R u85 Z2736 85) 101),Z3886⟩,⟨(R u108 Z610 108),(R Z1760 u106 106),(R u121 Z2944 121),Z4006⟩,⟨Z990,(R u101 Z1987 101),Z3412,(R Z4111 u60 60)⟩,⟨Z1221,(R u101 Z2320 101),Z3713,Z1221⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z1311 u28 28) u58 58),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3767⟩,⟨Z406,(R u32 Z1511 32),Z2812,(R Z3923 u12 12)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1825,(R (R (R Z3184 u46 46) u58 58) u64 64),Z4034⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2052,Z3519,Z4134⟩⟩,⟨⟨(R u65 Z65 65),Z1353,(R u121 (R u114 Z2516 114) 121),Z3825⟩,⟨(R Z481 u12 12),(R u32 Z1557 32),Z2863,(R Z3943 u78 78)⟩,⟨(R u114 Z924 114),(R u101 Z1890 101),Z3301,Z4058⟩,⟨(R u85 Z1111 85),Z2170,Z3579,Z4158⟩⟩,⟨⟨(R u65 Z126 65),(R Z1390 u123 123),(R (R Z2642 u116 116) u123 123),Z3873⟩,⟨Z547,(R u37 (R u1 Z1678 1) 37),(R u57 Z2923 57),Z3986⟩,⟨Z968,(R u101 Z1936 101),Z3328,Z4096⟩,⟨Z1182,(R u108 Z2267 108),Z3663,Z1182⟩⟩,⟨⟨Z186,(R u21 Z1449 21),Z2753,Z3900⟩,⟨(R (R Z644 u5 5) u15 15),Z1773,Z3105,(R Z4012 u60 60)⟩,⟨(R Z1011 u28 28),(R u101 Z1998 101),Z3446,(R Z4115 u106 106)⟩,⟨(R Z1232 u96 96),(R (R Z2380 u78 78) u106 106),Z3719,(R Z1232 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1315,(R u108 Z2462 108),Z3786⟩,⟨(R u65 Z437 65),(R u32 Z1515 32),Z2824,(R Z3928 u12 12)⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1840 u44 44),Z3199,Z4041⟩,⟨(R u21 Z1080 21),(R u57 Z2070 57),Z3525,(R Z4138 u60 60)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1364 u28 28) u59 59),(R (R u114 Z2592 114) u122 122),Z3829⟩,⟨(R (R Z510 u78 78) u106 106),Z1571,(R Z2884 u64 64),(R (R Z3950 u78 78) u106 106)⟩,⟨(R u114 Z929 114),(R u101 Z1895 101),(R (R Z3313 u96 96) u127 127),Z4063⟩,⟨(R u21 Z1133 21),(R (R Z2194 u44 44) u59 59),Z3616,Z4163⟩⟩,⟨⟨(R u65 Z130 65),Z1422,Z2653,Z3878⟩,⟨(R u79 Z555 79),(R u101 (R u65 Z1704 65) 101),(R u57 Z2927 57),(R Z3995 u106 106)⟩,⟨Z972,Z1958,Z3337,(R Z4101 u127 127)⟩,⟨(R u32 Z1197 32),(R u108 (R Z2273 u106 106) 108),Z3670,(R u32 Z1197 32)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1482 85),(R Z2775 u50 50),Z3906⟩,⟨(R (R Z694 u16 16) u46 46),Z1785,(R u57 Z3117 57),(R Z4016 u127 127)⟩,⟨Z1016,Z2017,Z3489,(R Z4120 u106 106)⟩,⟨(R u57 Z1245 57),Z2387,Z3735,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1328,(R u108 Z2473 108),Z3792⟩,⟨Z455,Z1533,Z2838,(R Z3933 u12 12)⟩,⟨Z894,Z1845,(R Z3209 u122 122),(R Z4047 u60 60)⟩,⟨(R u21 Z1086 21),(R u121 Z2106 121),Z3568,Z4149⟩⟩,⟨⟨(R u1 Z90 1),Z1369,Z2613,Z3833⟩,⟨(R (R Z533 u12 12) u15 15),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2894,(R Z3957 u78 78)⟩,⟨Z943,Z1905,Z3319,(R Z4081 u106 106)⟩,⟨(R u85 Z1156 85),(R u108 Z2205 108),Z3620,(R Z4167 u127 127)⟩⟩,⟨⟨Z157,Z1429,(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨(R u108 Z600 108),(R Z1737 u50 50),(R u121 Z2940 121),Z3999⟩,⟨Z983,(R u37 Z1972 37),Z3352,Z4105⟩,⟨(R u32 Z1202 32),(R Z2299 u46 46),Z3707,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u85 Z1493 85),(R u114 Z2791 114),Z3911⟩,⟨(R u79 Z773 79),Z1808,(R u121 Z3150 121),(R Z4023 u106 106)⟩,⟨(R Z1037 u116 116),Z2025,Z3505,Z4124⟩,⟨(R u121 Z1268 121),Z2399,Z3756,(R u121 Z1268 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1288,(R Z2429 u127 127),Z3762⟩,⟨Z402,(R u32 Z1504 32),Z2803,(R Z3920 u12 12)⟩,⟨(R u79 Z812 79),Z1821,(R (R Z3180 u58 58) u64 64),(R Z4031 u60 60)⟩,⟨(R u85 Z1060 85),Z2035,Z3514,(R Z4130 u60 60)⟩⟩,⟨⟨(R u65 Z62 65),(R Z1339 u122 122),Z2485,Z3820⟩,⟨Z478,(R (R Z1552 u78 78) u96 96),(R Z2858 u127 127),(R Z3938 u12 12)⟩,⟨Z921,(R Z1867 u116 116),(R (R Z3234 u59 59) u64 64),(R Z4054 u106 106)⟩,⟨(R u85 Z1108 85),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3575,Z4154⟩⟩,⟨⟨(R u65 Z116 65),Z1381,Z2636,Z3861⟩,⟨(R u79 Z543 79),(R u37 (R u1 Z1666 1) 37),(R Z2908 u116 116),Z3983⟩,⟨Z956,(R Z1931 u46 46),Z3325,Z4086⟩,⟨(R u85 Z1168 85),(R u108 Z2258 108),Z3656,(R u85 Z1168 85)⟩⟩,⟨⟨Z181,Z1440,(R u101 (R u85 Z2742 85) 101),(R Z3895 u12 12)⟩,⟨(R u108 Z611 108),Z1765,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4009⟩,⟨Z992,(R u101 Z1995 101),Z3415,Z4112⟩,⟨Z1227,Z2358,Z3715,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1312 u28 28) u58 58),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3769⟩,⟨(R u1 Z408 1),(R u32 Z1512 32),Z2813,(R Z3924 u12 12)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1830,Z3186,Z4038⟩,⟨Z1076,Z2054,Z3521,Z4135⟩⟩,⟨⟨(R u65 Z66 65),Z1355,(R (R (R u114 Z2588 114) u116 116) u122 122),Z3826⟩,⟨Z488,(R u32 Z1558 32),(R Z2880 u64 64),(R Z3944 u78 78)⟩,⟨(R u114 Z925 114),(R u101 Z1891 101),Z3302,Z4059⟩,⟨Z1129,Z2188,Z3613,(R Z4160 u127 127)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1391 u123 123),(R (R Z2644 u116 116) u123 123),Z3874⟩,⟨Z548,(R u101 (R u65 Z1692 65) 101),(R u57 Z2924 57),Z3990⟩,⟨Z969,(R u101 Z1937 101),Z3331,(R Z4097 u60 60)⟩,⟨(R u32 Z1187 32),(R u108 Z2268 108),Z3665,(R u32 Z1187 32)⟩⟩,⟨⟨Z187,(R u21 Z1467 21),Z2767,Z3901⟩,⟨(R (R Z669 u69 69) u78 78),Z1774,(R u57 Z3106 57),Z4013⟩,⟨(R Z1013 u28 28),(R u101 Z2000 101),Z3447,(R Z4117 u106 106)⟩,⟨Z1235,Z2382,Z3721,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1316,(R u108 Z2467 108),Z3787⟩,⟨(R u65 Z441 65),(R u32 Z1516 32),Z2829,(R (R Z3929 u12 12) u106 106)⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1842 u44 44),(R Z3205 u122 122),Z4043⟩,⟨(R u21 Z1082 21),(R u57 Z2074 57),Z3563,Z4139⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1365 u28 28) u59 59),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3830⟩,⟨Z512,(R u79 Z1591 79),(R Z2885 u64 64),(R Z3951 u78 78)⟩,⟨Z930,(R u101 Z1896 101),(R (R Z3314 u96 96) u127 127),(R Z4064 u127 127)⟩,⟨(R u21 Z1142 21),(R u108 Z2198 108),Z3617,(R Z4164 u127 127)⟩⟩,⟨⟨Z139,Z1423,Z2654,Z3879⟩,⟨(R u79 Z557 79),Z1712,(R u57 Z2928 57),(R Z3996 u106 106)⟩,⟨Z980,(R u37 Z1960 37),Z3339,(R Z4102 u127 127)⟩,⟨(R u32 Z1199 32),(R u37 Z2290 37),Z3672,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1487 85),(R Z2776 u50 50),(R Z3907 u106 106)⟩,⟨(R (R Z697 u16 16) u46 46),Z1797,(R u57 Z3118 57),Z4017⟩,⟨Z1018,Z2019,Z3491,(R (R Z4121 u60 60) u106 106)⟩,⟨(R u57 Z1248 57),Z2388,Z3737,(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1331,(R u108 Z2474 108),Z3810⟩,⟨Z459,Z1544,Z2839,(R Z3934 u12 12)⟩,⟨Z897,(R u108 Z1846 108),(R Z3210 u122 122),Z4048⟩,⟨(R u85 Z1103 85),(R u121 Z2109 121),Z3569,Z4150⟩⟩,⟨⟨(R u1 Z92 1),Z1370,(R Z2615 u59 59),Z3835⟩,⟨(R (R Z534 u12 12) u15 15),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),Z2900,(R (R Z3958 u60 60) u78 78)⟩,⟨Z944,(R u37 Z1906 37),Z3320,(R Z4082 u106 106)⟩,⟨(R u85 Z1157 85),(R Z2222 u123 123),Z3641,(R u85 Z1157 85)⟩⟩,⟨⟨Z160,Z1430,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨(R u108 Z601 108),(R u114 Z1750 114),(R u121 Z2941 121),Z4000⟩,⟨Z985,(R u37 Z1974 37),Z3372,Z4107⟩,⟨Z1214,(R u101 Z2307 101),Z3708,Z1214⟩⟩,⟨⟨(R Z378 u16 16),Z1496,(R u114 Z2792 114),Z3914⟩,⟨(R u79 Z775 79),Z1811,(R Z3155 u127 127),Z4024⟩,⟨(R Z1039 u116 116),Z2028,Z3508,Z4126⟩,⟨(R u121 Z1271 121),(R Z2406 u15 15),Z3758,(R u121 Z1271 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1294,Z2435,Z3763⟩,⟨Z404,Z1507,Z2806,(R Z3921 u12 12)⟩,⟨Z830,Z1822,(R (R (R Z3181 u46 46) u58 58) u64 64),Z4032⟩,⟨(R u85 Z1062 85),Z2045,Z3515,Z4131⟩⟩,⟨⟨(R u65 Z63 65),(R Z1340 u122 122),Z2488,Z3821⟩,⟨Z479,Z1553,Z2859,(R (R Z3939 u12 12) u127 127)⟩,⟨(R u114 Z922 114),(R u37 (R Z1888 u5 5) 37),(R (R Z3236 u59 59) u64 64),Z4055⟩,⟨(R u85 Z1109 85),(R (R Z2141 u44 44) u58 58),Z3577,(R Z4156 u60 60)⟩⟩,⟨⟨(R u65 Z117 65),Z1384,Z2639,Z3866⟩,⟨(R u79 Z544 79),(R u37 (R u1 Z1672 1) 37),(R Z2910 u116 116),Z3984⟩,⟨Z959,(R u101 Z1932 101),Z3326,Z4089⟩,⟨(R u85 Z1170 85),(R u108 Z2259 108),Z3658,(R u85 Z1170 85)⟩⟩,⟨⟨Z183,(R Z1441 u96 96),(R u101 (R u85 Z2745 85) 101),(R Z3896 u78 78)⟩,⟨Z612,Z1770,(R u108 Z3097 108),Z4010⟩,⟨Z1001,(R u101 Z1996 101),Z3424,(R Z4113 u127 127)⟩,⟨(R Z1229 u96 96),Z2369,Z3716,(R Z1229 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1313 u58 58),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3774⟩,⟨(R u1 Z411 1),(R u32 Z1513 32),Z2814,(R Z3926 u12 12)⟩,⟨(R u21 (R u1 Z849 1) 21),Z1831,Z3193,(R Z4039 u106 106)⟩,⟨(R u21 Z1077 21),Z2058,Z3522,Z4136⟩⟩,⟨⟨(R u65 Z67 65),Z1358,(R (R (R u114 Z2589 114) u116 116) u122 122),Z3827⟩,⟨Z499,(R u32 Z1560 32),(R Z2881 u64 64),(R Z3945 u78 78)⟩,⟨(R u114 Z927 114),(R u101 Z1892 101),Z3304,Z4061⟩,⟨(R u21 Z1130 21),(R (R Z2191 u44 44) u59 59),Z3614,(R Z4161 u127 127)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1392 u123 123),(R (R Z2645 u116 116) u123 123),Z3875⟩,⟨(R u79 Z550 79),(R u101 (R u65 Z1698 65) 101),(R u57 Z2925 57),Z3993⟩,⟨Z970,(R u101 Z1938 101),Z3333,(R Z4098 u60 60)⟩,⟨(R u32 Z1191 32),(R u108 Z2269 108),Z3666,(R u32 Z1191 32)⟩⟩,⟨⟨Z247,(R u85 Z1475 85),Z2768,Z3902⟩,⟨Z677,Z1775,(R u57 Z3111 57),Z4014⟩,⟨(R Z1014 u28 28),Z2011,Z3458,(R Z4118 u106 106)⟩,⟨(R u57 Z1239 57),Z2383,Z3722,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1319,(R u108 Z2468 108),Z3789⟩,⟨(R u65 Z447 65),Z1518,Z2830,(R Z3930 u12 12)⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1843 u44 44),(R Z3206 u122 122),Z4044⟩,⟨(R u21 Z1083 21),(R u57 Z2076 57),Z3564,(R Z4140 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1366 u28 28) u59 59),Z2594,Z3831⟩,⟨Z528,(R u79 Z1596 79),Z2887,(R Z3952 u78 78)⟩,⟨Z936,(R u101 Z1898 101),Z3317,Z4079⟩,⟨(R u21 Z1143 21),(R u108 Z2200 108),Z3618,(R Z4165 u60 60)⟩⟩,⟨⟨Z141,Z1424,Z2657,Z3880⟩,⟨Z558,Z1723,(R (R (R u57 Z2929 57) u58 58) u59 59),Z3997⟩,⟨Z981,(R u37 Z1961 37),Z3341,(R Z4103 u106 106)⟩,⟨(R u32 Z1200 32),(R u37 Z2294 37),Z3680,(R u32 Z1200 32)⟩⟩,⟨⟨(R u79 Z343 79),(R u85 Z1488 85),(R Z2778 u50 50),Z3908⟩,⟨(R u79 Z771 79),Z1799,(R u121 Z3137 121),Z4018⟩,⟨Z1020,Z2022,Z3495,(R Z4122 u106 106)⟩,⟨(R u57 Z1251 57),Z2390,Z3739,(R u57 Z1251 57)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1336 u122 122),(R u108 Z2478 108),Z3813⟩,⟨Z466,(R (R Z1547 u78 78) u96 96),Z2842,(R Z3935 u12 12)⟩,⟨(R Z906 u50 50),(R u108 Z1853 108),Z3231,(R Z4049 u127 127)⟩,⟨(R u85 Z1104 85),(R Z2112 u106 106),Z3570,(R Z4151 u60 60)⟩⟩,⟨⟨(R u1 Z102 1),Z1372,(R Z2616 u59 59),Z3837⟩,⟨(R u79 Z539 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),Z2905,(R Z3959 u78 78)⟩,⟨Z945,(R u37 Z1908 37),Z3321,Z4083⟩,⟨(R u85 Z1159 85),(R u108 Z2255 108),Z3652,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z162 u12 12),Z1434,(R u37 (R u21 Z2719 21) 37),Z3884⟩,⟨(R u108 Z604 108),(R u114 Z1754 114),(R u121 Z2942 121),Z4003⟩,⟨Z988,Z1983,Z3380,Z4109⟩,⟨Z1215,(R u101 Z2311 101),Z3710,Z1215⟩⟩,⟨⟨(R Z379 u16 16),Z1500,Z2794,(R Z3915 u60 60)⟩,⟨(R u79 Z776 79),Z1812,Z3158,Z4025⟩,⟨(R Z1040 u116 116),Z2029,Z3509,Z4127⟩,⟨(R u121 Z1274 121),(R u79 Z2412 79),Z3759,(R u121 Z1274 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1310 u28 28) u58 58),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3764⟩,⟨Z405,Z1510,Z2811,(R Z3922 u12 12)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1824,(R (R Z3183 u46 46) u58 58),(R Z4033 u127 127)⟩,⟨(R u85 Z1066 85),Z2051,Z3517,(R Z4132 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),Z1341,(R Z2511 u50 50),Z3823⟩,⟨(R Z480 u12 12),(R u32 Z1554 32),Z2862,(R Z3941 u78 78)⟩,⟨Z923,(R u101 Z1889 101),(R Z3237 u59 59),Z4056⟩,⟨(R u85 Z1110 85),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3578,(R Z4157 u60 60)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1389 u123 123),(R (R Z2641 u116 116) u123 123),Z3868⟩,⟨Z546,(R u37 (R u1 Z1677 1) 37),(R Z2911 u116 116),Z3985⟩,⟨Z967,(R u101 Z1934 101),Z3327,Z4090⟩,⟨(R u85 Z1171 85),(R u108 Z2266 108),Z3661,(R u85 Z1171 85)⟩⟩,⟨⟨Z184,(R Z1446 u96 96),(R u101 (R u85 Z2746 85) 101),Z3899⟩,⟨(R (R Z639 u5 5) u15 15),Z1771,(R (R (R Z3100 u116 116) u122 122) u123 123),(R Z4011 u60 60)⟩,⟨Z1005,(R u101 Z1997 101),Z3427,(R Z4114 u106 106)⟩,⟨(R Z1230 u96 96),(R (R Z2377 u78 78) u106 106),Z3718,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z1314 u28 28) u58 58),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3784⟩,⟨(R u65 Z434 65),(R u32 Z1514 32),Z2823,(R Z3927 u12 12)⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1839 u44 44),Z3194,Z4040⟩,⟨(R u21 Z1078 21),(R u57 Z2067 57),Z3524,Z4137⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1363 u28 28) u59 59),(R (R (R u114 Z2591 114) u116 116) u122 122),Z3828⟩,⟨(R (R Z507 u78 78) u106 106),(R u32 Z1562 32),(R Z2883 u64 64),(R Z3949 u78 78)⟩,⟨(R u114 Z928 114),(R u101 Z1894 101),Z3307,(R Z4062 u60 60)⟩,⟨(R u21 Z1131 21),(R (R Z2193 u44 44) u59 59),Z3615,(R Z4162 u60 60)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1393 u123 123),(R Z2646 u123 123),Z3876⟩,⟨Z554,(R u101 (R u65 Z1703 65) 101),(R u57 Z2926 57),Z3994⟩,⟨Z971,(R u101 Z1941 101),Z3335,Z4100⟩,⟨(R u32 Z1193 32),(R u108 (R Z2271 u106 106) 108),Z3668,(R u32 Z1193 32)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1481 85),Z2769,Z3905⟩,⟨Z688,Z1782,(R u57 Z3112 57),(R Z4015 u127 127)⟩,⟨(R Z1015 u28 28),Z2016,Z3488,(R Z4119 u106 106)⟩,⟨(R u57 Z1242 57),Z2385,Z3724,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1325,(R u108 Z2472 108),Z3791⟩,⟨(R u65 Z450 65),Z1519,Z2832,(R Z3931 u12 12)⟩,⟨Z883,(R Z1844 u44 44),(R Z3207 u122 122),Z4046⟩,⟨(R u21 Z1085 21),(R u121 Z2102 121),Z3566,Z4148⟩⟩,⟨⟨Z88,(R Z1367 u59 59),Z2607,Z3832⟩,⟨Z532,(R (R Z1601 u96 96) u127 127),Z2888,(R Z3954 u78 78)⟩,⟨Z941,(R u101 (R Z1904 u69 69) 101),Z3318,Z4080⟩,⟨(R u21 Z1144 21),(R u108 Z2201 108),Z3619,(R (R Z4166 u60 60) u127 127)⟩⟩,⟨⟨Z151,Z1428,Z2666,Z3881⟩,⟨(R u108 Z595 108),Z1727,(R u121 Z2939 121),Z3998⟩,⟨Z982,(R u37 Z1971 37),Z3351,Z4104⟩,⟨Z1201,(R u37 Z2296 37),Z3689,Z1201⟩⟩,⟨⟨(R u79 Z344 79),(R u85 Z1490 85),(R u114 Z2790 114),Z3909⟩,⟨(R u79 Z772 79),Z1801,(R u121 Z3138 121),Z4022⟩,⟨Z1036,Z2023,Z3500,(R (R Z4123 u106 106) u127 127)⟩,⟨(R u121 Z1265 121),Z2394,Z3752,(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1337 u122 122),(R u108 Z2479 108),Z3816⟩,⟨Z469,(R (R Z1549 u78 78) u96 96),Z2851,(R Z3936 u12 12)⟩,⟨(R Z908 u50 50),(R u108 Z1855 108),(R (R Z3232 u59 59) u64 64),Z4052⟩,⟨(R u85 Z1106 85),(R (R (R Z2138 u44 44) u46 46) u58 58),Z3572,Z4152⟩⟩,⟨⟨(R u1 Z103 1),Z1375,(R Z2618 u59 59),Z3840⟩,⟨Z541,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),(R Z2906 u116 116),(R (R Z3960 u78 78) u127 127)⟩,⟨Z946,(R u37 Z1911 37),Z3322,Z4084⟩,⟨(R u85 Z1166 85),(R u108 Z2256 108),Z3653,(R u85 Z1166 85)⟩⟩,⟨⟨Z175,Z1435,(R u37 (R u21 Z2720 21) 37),Z3885⟩,⟨(R u108 Z606 108),(R u114 Z1757 114),(R u121 Z2943 121),Z4004⟩,⟨Z989,(R u101 Z1985 101),Z3397,Z4110⟩,⟨Z1220,(R u101 Z2317 101),Z3712,Z1220⟩⟩,⟨⟨Z400,(R u32 Z1501 32),(R u114 Z2796 114),(R Z3917 u127 127)⟩,⟨(R u79 Z808 79),Z1813,Z3167,Z4027⟩,⟨(R Z1041 u116 116),Z2030,Z3510,Z4128⟩,⟨(R u121 Z1277 121),(R u79 Z2417 79),Z3760,(R u121 Z1277 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
