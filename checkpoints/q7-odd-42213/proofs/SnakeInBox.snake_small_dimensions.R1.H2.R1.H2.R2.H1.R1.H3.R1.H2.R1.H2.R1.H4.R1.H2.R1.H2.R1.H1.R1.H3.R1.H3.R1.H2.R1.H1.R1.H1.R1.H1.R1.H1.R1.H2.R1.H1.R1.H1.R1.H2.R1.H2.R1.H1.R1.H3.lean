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
private def s2611072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 131951596797976) (lf 57349) (lf 57349)) (lf 101716705222823) (lf 1925325) (lf 1859795)) (node (node (lf 84122371432583) (lf 12080283700) (lf 84122371432583) (lf 84122371432583)) (lf 7583703081) (lf 5704933395) (lf 3318163)) (node (node (lf 83418980840616371454885892) (lf 15033262176) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 136901614297269) (lf 15101321435) (lf 3408183)) (node (lf 10805780625) (lf 175926021685296) (lf 2056427) (lf 3457383))) (node (node (node (lf 1409359877) (lf 2031644) (lf 1409359877) (lf 1409359877)) (lf 1925295) (lf 14027432077) (lf 2072701)) (node (node (lf 9731956871) (lf 12214689846) (lf 9731956871) (lf 9731956871)) (lf 3959857203) (lf 1540282755446358038) (lf 3522833)) (node (node (lf 118207768879251) (lf 16644964464) (lf 118207768879251) (lf 118207768879251)) (lf 4228341787) (lf 193520556818512) (lf 3293509)) (node (lf 29139809902597) (lf 13758963909) (lf 1957999) (lf 3482023))) (node (node (node (lf 1105927) (lf 14362632278) (lf 1105927) (lf 1105927)) (lf 15906250925) (lf 16040714439) (lf 1139548160517701820)) (node (node (lf 7674638256168252850312) (lf 1597547) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 1387137825643986964) (lf 16711950537) (lf 3293467)) (node (lf 1261021641035644936) (lf 68723570860085) (lf 15168209060) (lf 3342667)) (node (lf 30239321546759) (lf 118210990497927) (lf 62129856946257) (lf 3506557))) (node (node (node (lf 7305658333200028598407) (lf 11274838056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 12819243183) (lf 101553901283135817486237712) (lf 17249050849)) (node (node (lf 29138736029715) (lf 14362001492) (lf 29138736029715) (lf 29138736029715)) (lf 1396149973036711974) (lf 14967070931) (lf 3506473)) (node (lf 1270064576834273307) (lf 138551150198956) (lf 130857387704518) (lf 3162463)) (node (lf 6715398561535624495238) (lf 12101532526851584983048) (lf 1153054011731837136) (lf 138548129792016)))) (node (node (node (node (lf 1106053) (lf 1335324) (lf 1106053) (lf 1106053)) (lf 828755251310133384) (lf 1794243) (lf 17249018041)) (node (node (lf 92918464454789) (lf 12080472116) (lf 92918464454789) (lf 92918464454789)) (lf 97318524493969) (lf 14430134419) (lf 3449251)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 1843423) (lf 3522871)) (node (lf 123156108083344) (lf 565315) (lf 13429734148749316948012) (lf 3244397))) (node (node (node (lf 2483200005) (lf 12080021539) (lf 2483200005) (lf 2483200005)) (lf 1417261) (lf 15906611405) (lf 208915598884924)) (node (node (lf 11745222791) (lf 138550679928886) (lf 11745222791) (lf 11745222791)) (lf 12282405043) (lf 14430134471) (lf 3277077)) (node (lf 100615582834823) (lf 12685107355) (lf 15101321425) (lf 3342663)) (node (lf 95119098552453) (lf 1630279) (lf 13503516619794991923246) (lf 3391859))) (node (node (node (lf 2617434119) (lf 15436374118) (lf 2617434119) (lf 2617434119)) (lf 12684992653) (lf 1712209) (lf 17248936159)) (node (node (lf 5570207763) (lf 2031811) (lf 5570207763) (lf 5570207763)) (lf 99517816152213) (lf 136354475983048) (lf 3522845)) (node (lf 153933305774088) (lf 8389107765) (lf 57731273482279) (lf 3375445)) (node (lf 56628540203047) (lf 8486466157489772093634) (lf 62129722695729) (lf 9663905808))) (node (node (node (lf 40133852209159) (lf 117659019165736) (lf 40133852209159) (lf 40133852209159)) (lf 16040452263) (lf 132505178579145) (lf 141304224751857)) (node (node (lf 15944596496389) (lf 1925204) (lf 15944596496389) (lf 15944596496389)) (lf 11437260579116744491030) (lf 139103322218715) (lf 3244331)) (node (lf 14698373275) (lf 4228309039) (lf 1071983720075411622) (lf 3342687)) (node (lf 1384489) (lf 13490512069) (lf 1153054011731607728) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 548892) (lf 1204359) (lf 1204359)) (lf 876591) (lf 7315529805) (lf 8389615675)) (node (node (lf 110512261177481) (lf 138550545711156) (lf 110512261177481) (lf 110512261177481)) (lf 132503030833321) (lf 1531270608053633044) (lf 3358983)) (node (node (lf 47830433718279) (lf 16644882534) (lf 47830433718279) (lf 47830433718279)) (lf 833265998702641304) (lf 14967038159) (lf 3375425)) (node (lf 417827) (lf 1614019) (lf 16175177901) (lf 3244399))) (node (node (node (lf 10000343173) (lf 1597475) (lf 10000343173) (lf 10000343173)) (lf 7315267629) (lf 5436465223) (lf 139105067180253)) (node (node (lf 1187857) (lf 1597524) (lf 1187857) (lf 1187857)) (lf 12282388627) (lf 14430036119) (lf 3326231)) (node (lf 14429642899) (lf 16845889723) (lf 15101304993) (lf 3457353)) (node (lf 11342749829) (lf 47833655336967) (lf 16175194319) (lf 3449251))) (node (node (node (lf 10134560903) (lf 16107044899) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 62127843418185) (lf 16040845503)) (node (node (lf 10134659219) (lf 117661166649416) (lf 10134659219) (lf 10134659219)) (lf 846777897163571364) (lf 136354475868312) (lf 3326245)) (node (lf 12416393367) (lf 33538661785629) (lf 61029808136231) (lf 3490133)) (node (lf 96218610196615) (lf 1646665) (lf 13577312605488510992432) (lf 9664225296))) (node (node (node (lf 40134925950981) (lf 15771959336) (lf 40134925950981) (lf 40134925950981)) (lf 3288719401) (lf 132505178579089) (lf 1157563659344281824)) (node (node (lf 46730922074117) (lf 123159664394326) (lf 46730922074117) (lf 46730922074117)) (lf 105015642742935) (lf 138553297944780) (lf 3211569)) (node (lf 10805764239) (lf 1564859) (lf 62129453998121) (lf 3473761)) (node (lf 57727112224777) (lf 14027399365) (lf 1007667) (lf 13087473688)))) (node (node (node (node (lf 1597587) (lf 15033171996) (lf 1597587) (lf 1597587)) (lf 1532077) (lf 7315496973) (lf 16980598971)) (node (node (lf 9887797121270329483268) (lf 12214501430) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1080961229026328744) (lf 186922681532436) (lf 3211529)) (node (node (lf 10256632912558071889926) (lf 2031723) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 1531963) (lf 1843297) (lf 3506497)) (node (lf 1466531) (lf 1613893) (lf 16980484301) (lf 3375473))) (node (node (node (lf 11074183301) (lf 13423108168) (lf 11074183301) (lf 11074183301)) (lf 7315234829) (lf 14027448519) (lf 139104127525053)) (node (node (lf 6493974569610265067656) (lf 15033983072) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 33538661720085) (lf 15101255833) (lf 3473689)) (node (lf 14429905047) (lf 1548349) (lf 13060772241828601151522) (lf 3195211)) (node (lf 6641602578041397330052) (lf 98531217785703672605851654) (lf 16040911023) (lf 3375485))) (node (node (node (lf 13355835527) (lf 16912449571) (lf 13355835527) (lf 13355835527)) (lf 7449468967) (lf 53331750363153) (lf 140753462083774)) (node (node (lf 12013756563) (lf 15772221512) (lf 12013756563) (lf 12013756563)) (lf 846777897163456660) (lf 6376087579) (lf 3375401)) (node (lf 12416458905) (lf 139100906021045) (lf 13208364209916567142438) (lf 3424599)) (node (lf 127004935774343) (lf 44535120437257) (lf 13577312604388730732592) (lf 123154966773776))) (node (node (node (lf 40134926082057) (lf 100067638165556) (lf 40134926082057) (lf 40134926082057)) (lf 3288703017) (lf 8855446076609906966728) (lf 3227907)) (node (node (lf 46732801187861) (lf 131955757547606) (lf 46732801187861) (lf 46732801187861)) (lf 855785096552431766) (lf 53332690001999) (lf 3473717)) (node (lf 999903581619568790) (lf 1564847) (lf 1007723) (lf 3228003)) (node (lf 10920940892388331929608) (lf 12175328519692063703106) (lf 1666398938913718322) (lf 123155503644696))))) (node (node (node (node (node (lf 155653) (lf 16644243480) (lf 155653) (lf 155653)) (lf 6789194545579406164104) (lf 1695939) (lf 1859763)) (node (node (lf 92919001325703) (lf 117659824472116) (lf 92919001325703) (lf 92919001325703)) (lf 62125695639569) (lf 6107619411) (lf 3326211)) (node (node (lf 99516071190675) (lf 15772418144) (lf 99516071190675) (lf 99516071190675)) (lf 101717107875993) (lf 15101321431) (lf 3424567)) (node (lf 15100813465) (lf 21475344432) (lf 1941613) (lf 3506535))) (node (node (node (lf 2483101701) (lf 16912449564) (lf 2483101701) (lf 2483101701)) (lf 1532067) (lf 14832738501) (lf 68727732019261)) (node (node (lf 113809185431687) (lf 15772074038) (lf 113809185431687) (lf 113809185431687)) (lf 3557187603) (lf 1540278906820018198) (lf 3358995)) (node (node (lf 10268893319) (lf 138554572243056) (lf 10268893319) (lf 10268893319)) (lf 8254906427) (lf 193520556818512) (lf 3342661)) (node (lf 10773096719422698307588) (lf 13490495621) (lf 62129856897103) (lf 3506545))) (node (node (node (lf 1543577607) (lf 15033172003) (lf 1543577607) (lf 1543577607)) (lf 12684992677) (lf 13893165199) (lf 1153060608667254972)) (node (node (lf 7674638256168252833928) (lf 16107044931) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11363464594523139899412) (lf 15101141145) (lf 3391773)) (node (lf 153933305790484) (lf 68723570860061) (lf 129757540286628) (lf 3178833)) (node (lf 56628540153895) (lf 127007083520135) (lf 62129856946225) (lf 3539325))) (node (node (node (lf 1122313) (lf 13087604776) (lf 1122313) (lf 1122313)) (lf 16040468655) (lf 132506252353743) (lf 17249018097)) (node (node (lf 46730922074131) (lf 15033172052) (lf 46730922074131) (lf 46730922074131)) (lf 1396149973036711958) (lf 16846151899) (lf 3522857)) (node (lf 1270064576834265106) (lf 138551150149804) (lf 130857387704486) (lf 3211615)) (node (lf 8486322024707362447522) (lf 12101532530700077023240) (lf 1153054011731837104) (lf 10200776728)))) (node (node (node (node (lf 1204357) (lf 11274616860) (lf 1204357) (lf 1204357)) (lf 828759099802173576) (lf 1053962173398220994) (lf 17181909176)) (node (node (lf 92919001325701) (lf 15772057652) (lf 92919001325701) (lf 92919001325701)) (lf 132503030849705) (lf 14698569875) (lf 3482023)) (node (node (lf 30238247673875) (lf 15435915366) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280873) (lf 14967070935) (lf 3277119)) (node (lf 1335331) (lf 581699) (lf 13429788191944845393964) (lf 3309933))) (node (node (node (lf 4630683653) (lf 12080930868) (lf 4630683653) (lf 4630683653)) (lf 3288703013) (lf 14832738445) (lf 1711436586065690684)) (node (node (lf 13892706439) (lf 13422362691) (lf 13892706439) (lf 13892706439)) (lf 12550840499) (lf 14430134423) (lf 3326229)) (node (lf 118207768879239) (lf 16845873339) (lf 17248821471) (lf 3375433)) (node (lf 11611218085) (lf 47834058006599) (lf 16175194343) (lf 3424627))) (node (node (node (lf 4764917767) (lf 1925155) (lf 4764917767) (lf 4764917767)) (lf 15906349229) (lf 53331750412361) (lf 17248936127)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 103916265447589) (lf 123159665246360) (lf 3178789)) (node (lf 84122774184073) (lf 4094009373) (lf 61029942616135) (lf 3391829)) (node (lf 56628540137479) (lf 7896134315035445444742) (lf 62129722499121) (lf 92368640737296))) (node (node (node (lf 40134925950983) (lf 123156577386536) (lf 40134925950983) (lf 40134925950983)) (lf 16040583343) (lf 114912724066449) (lf 141304224751841)) (node (node (lf 29139004497941) (lf 16107044948) (lf 29139004497941) (lf 29139004497941)) (lf 105015777091763) (lf 139103322218701) (lf 3260715)) (node (lf 119859250946194) (lf 1432179320012849198) (lf 62129454243913) (lf 3375457)) (node (lf 22542605918217) (lf 110514274869385) (lf 1153054011597390000) (lf 98966247473176)))) (node (node (node (node (lf 1335431) (lf 13422362652) (lf 1335431) (lf 1335431)) (lf 10994736881380318609442) (lf 5436448781) (lf 13946297033705294348346)) (node (node (lf 110512261243017) (lf 12214362166) (lf 110512261243017) (lf 110512261243017)) (lf 132503030833297) (lf 186922681647124) (lf 3383707)) (node (node (lf 47832447000599) (lf 138553901154406) (lf 47832447000599) (lf 47832447000599)) (lf 1116994424628740248) (lf 14967038159) (lf 3408193)) (node (lf 811043) (lf 1630403) (lf 139104396091597) (lf 3285391))) (node (node (node (lf 11074084997) (lf 1335363) (lf 11074084997) (lf 11074084997)) (lf 3020201997) (lf 6376005711) (lf 139105067180221)) (node (node (lf 44533509398537) (lf 14362001475) (lf 44533509398537) (lf 44533509398537)) (lf 12550824083) (lf 999917328870719638) (lf 3375385)) (node (lf 118209782145171) (lf 12550824091) (lf 17248821409) (lf 3490121)) (node (lf 12148121765) (lf 56629748359175) (lf 16175194287) (lf 3187075))) (node (node (node (lf 11208302727) (lf 16107462768) (lf 11208302727) (lf 11208302727)) (lf 3288719399) (lf 62128917192781) (lf 140754267521246)) (node (node (lf 10403094675) (lf 123158724870216) (lf 10403094675) (lf 10403094675)) (lf 846777897163571348) (lf 1794139) (lf 3211559)) (node (lf 10805780629) (lf 68723570810925) (lf 13208364209916567371846) (lf 3539285)) (node (lf 127005338443943) (lf 44535120453701) (lf 111225344864161882050265136) (lf 109960827043856))) (node (node (node (lf 22541666230281) (lf 131952670539816) (lf 22541666230281) (lf 22541666230281)) (lf 62125695688745) (lf 132506252353737) (lf 3162371)) (node (node (lf 46732801155093) (lf 126458199326806) (lf 46732801155093) (lf 46732801155093)) (lf 855785096552530086) (lf 138553499295948) (lf 3375413)) (node (lf 10403111055) (lf 12819292335) (lf 893035) (lf 3490145)) (node (lf 10920688686960707141640) (lf 13490495625) (lf 811091) (lf 109961363914776)))) (node (node (node (node (lf 873787397950718084) (lf 15435874332) (lf 873787397950718084) (lf 873787397950718084)) (lf 1925293) (lf 14027432133) (lf 2056411)) (node (node (lf 95117487743109) (lf 117659958689846) (lf 95117487743109) (lf 95117487743109)) (lf 1080961229026328720) (lf 1761367) (lf 3293453)) (node (node (lf 10256777027746147745798) (lf 2031851) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 4228358203) (lf 193520556818512) (lf 3522881)) (node (lf 1859747) (lf 46734412161093) (lf 16980484269) (lf 3408241))) (node (node (node (lf 13221666949) (lf 688163) (lf 13221666949) (lf 13221666949)) (lf 11879686309) (lf 14966989007) (lf 1153060609606910172)) (node (node (lf 7674566190327676371080) (lf 15435874371) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11363464594523139899412) (lf 16711868617) (lf 3490073)) (node (lf 118209782145159) (lf 4094124085) (lf 1892579) (lf 3244363)) (node (lf 1368103) (lf 118211393167559) (lf 131407143362735) (lf 3391869))) (node (node (node (lf 11208417415) (lf 16912769148) (lf 11208417415) (lf 11208417415)) (lf 4228243471) (lf 62127843385361) (lf 137454927200446)) (node (node (lf 14161240211) (lf 131954818023496) (lf 14161240211) (lf 14161240211)) (lf 1499191) (lf 8255135771) (lf 3408169)) (node (lf 12416393353) (lf 139100905971885) (lf 13208364209366475784230) (lf 3473751)) (node (lf 127005875364007) (lf 57729259970569) (lf 141303419363565) (lf 126453501706256))) (node (node (node (lf 79790579942186610048679940) (lf 12080144436) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 62125695672361) (lf 1728595) (lf 3252619)) (node (node (lf 46732801122309) (lf 16644751446) (lf 46732801122309) (lf 46732801122309)) (lf 855784546461073558) (lf 1576312652513886286) (lf 3506485)) (node (lf 999903581619568782) (lf 4228358193) (lf 1941739) (lf 3342691)) (node (lf 10920940892388331913224) (lf 1695949) (lf 2056419) (lf 126454038577176))))) (node (node (node (node (node (lf 155655) (lf 138548666662936) (lf 155655) (lf 155655)) (lf 828759099802173604) (lf 1794255) (lf 1728691)) (node (node (lf 110512261111943) (lf 123157382692916) (lf 110512261111943) (lf 110512261111943)) (lf 7583703057) (lf 5839151123) (lf 3350935)) (node (node (lf 99516071190661) (lf 131956428636256) (lf 99516071190661) (lf 99516071190661)) (lf 136901614297257) (lf 15101321423) (lf 3473719)) (node (lf 15100813457) (lf 21475328048) (lf 68727060930637) (lf 3539303))) (node (node (node (lf 4630585349) (lf 11274616867) (lf 4630585349) (lf 4630585349)) (lf 1925307) (lf 15906480325) (lf 208915598884972)) (node (node (lf 11745239183) (lf 131953610063926) (lf 11745239183) (lf 11745239183)) (lf 3959873587) (lf 1540282755446259734) (lf 3178773)) (node (node (lf 12282175639) (lf 16913465468) (lf 12282175639) (lf 12282175639)) (lf 8254873627) (lf 23623114832) (lf 3227975)) (node (lf 10773132750418740527108) (lf 13758931077) (lf 62129856897071) (lf 3539313))) (node (node (node (lf 2617319431) (lf 15033720928) (lf 2617319431) (lf 2617319431)) (lf 11611185293) (lf 16040845519) (lf 17249034479)) (node (node (lf 1204243) (lf 16107724912) (lf 1204243) (lf 1204243)) (lf 1387141674136010772) (lf 16711950489) (lf 3440925)) (node (lf 1261021641035644936) (lf 4094074925) (lf 15839297700) (lf 3211601)) (node (lf 56627600613383) (lf 127008023109831) (lf 62129856716849) (lf 3383707))) (node (node (node (lf 13745036271623) (lf 109962437656616) (lf 13745036271623) (lf 13745036271623)) (lf 12819226791) (lf 123709085573265) (lf 17249018081)) (node (node (lf 46731190509587) (lf 15435874388) (lf 46731190509587) (lf 46731190509587)) (lf 1396146124410372118) (lf 14698569883) (lf 3162411)) (node (lf 12550627475) (lf 1564735) (lf 127008761233574) (lf 3293535)) (node (lf 8486285992611741450374) (lf 12101532530700077006856) (lf 1085498367919390896) (lf 10200834072)))) (node (node (node (node (lf 1335429) (lf 12080021532) (lf 1335429) (lf 1335429)) (lf 828759099802157192) (lf 1679437) (lf 2056315)) (node (node (lf 110512261111941) (lf 131953475846196) (lf 110512261111941) (lf 110512261111941)) (lf 132503030849681) (lf 981902380672499858) (lf 3514795)) (node (node (lf 47830433718291) (lf 15772467302) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280857) (lf 14967070935) (lf 3326271)) (node (lf 303139) (lf 680003) (lf 16980517101) (lf 3342701))) (node (node (node (lf 4630814725) (lf 12214255651) (lf 4630814725) (lf 4630814725)) (lf 4094042157) (lf 15906480269) (lf 208915598770236)) (node (node (lf 13892968591) (lf 13423370312) (lf 13892968591) (lf 13892968591)) (lf 12148170899) (lf 14967038151) (lf 3211543)) (node (lf 118209782161559) (lf 12819325107) (lf 15101305041) (lf 3408201)) (node (lf 99517145063557) (lf 56630151028807) (lf 132507192058063) (lf 3506547))) (node (node (node (lf 4765048839) (lf 1335403) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 62128917192783) (lf 16846282975)) (node (node (lf 5570224147) (lf 16913031292) (lf 5570224147) (lf 5570224147)) (lf 101716973625493) (lf 136354475983000) (lf 3227941)) (node (lf 10268893333) (lf 8389107757) (lf 57731273252903) (lf 3424597)) (node (lf 88859811084653856798556166) (lf 8486430125394151096454) (lf 62129454063665) (lf 98965710602256))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 16040452239) (lf 132506252353741) (lf 141304224686305)) (node (node (lf 46731190542357) (lf 2031700) (lf 46731190542357) (lf 46731190542357)) (lf 105015777091751) (lf 123160135155916) (lf 3309867)) (node (lf 1279055281468424212) (lf 12819325111) (lf 62129454243881) (lf 3408225)) (node (lf 26940786663433) (lf 14027399367) (lf 1007715) (lf 100065759117336)))) (node (node (node (node (lf 1597575) (lf 688156) (lf 1597575) (lf 1597575)) (lf 1433773) (lf 7315497029) (lf 2072827)) (node (node (lf 7379382255801213173892) (lf 13087719478) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 132503030800529) (lf 1531270608053633044) (lf 3408135)) (node (node (lf 47832446984211) (lf 16107044971) (lf 47832446984211) (lf 47832446984211)) (lf 1116994424628641944) (lf 1827031) (lf 3440961)) (node (lf 1351843) (lf 1728707) (lf 139104396091565) (lf 3309935))) (node (node (node (lf 13221568645) (lf 1597603) (lf 13221568645) (lf 13221568645)) (lf 7315234853) (lf 6375989319) (lf 139105067049149)) (node (node (lf 10035389090457605750792) (lf 14362894422) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 6863008549520194945170) (lf 15101255881) (lf 3408153)) (node (lf 12282159239) (lf 16845856923) (lf 9445746397716005126304) (lf 3539273)) (node (lf 11611185285) (lf 56630687948871) (lf 132507191861423) (lf 3219847))) (node (node (node (lf 13355786375) (lf 2031651) (lf 13355786375) (lf 13355786375)) (lf 4228259887) (lf 53331750395921) (lf 140754267521214)) (node (node (lf 14161191059) (lf 126457259802696) (lf 14161191059) (lf 14161191059)) (lf 828761849185206420) (lf 6376087635) (lf 3227943)) (node (lf 10268876937) (lf 68723570810909) (lf 13208364209916567371814) (lf 3359063)) (node (lf 100616656707719) (lf 44535120453641) (lf 13577312605488510795824) (lf 9664364560))) (node (node (node (lf 40133852274697) (lf 16644374568) (lf 40133852274697) (lf 40133852274697)) (lf 3288719377) (lf 132505178546321) (lf 3187075)) (node (node (lf 29139004465157) (lf 14362173526) (lf 29139004465157) (lf 29139004465157)) (lf 855785096552530070) (lf 1826911) (lf 3391797)) (node (lf 855771900466610318) (lf 12819292335) (lf 909419) (lf 3514795)) (node (lf 10920940892388331929636) (lf 936859236700815496) (lf 811059) (lf 10201235480)))) (node (node (node (node (lf 1089541) (lf 876572) (lf 1089541) (lf 1089541)) (lf 1433763) (lf 14832771277) (lf 2056379)) (node (node (lf 112161729912964) (lf 123157516910646) (lf 112161729912964) (lf 112161729912964)) (lf 1466419) (lf 52232641372183) (lf 3326221)) (node (node (lf 10268893331) (lf 16912449643) (lf 10268893331) (lf 10268893331)) (lf 4094124083) (lf 193520556818512) (lf 3547567)) (node (lf 1351717) (lf 46734143692805) (lf 15906480301) (lf 3441009))) (node (node (node (lf 13221798021) (lf 1335380) (lf 13221798021) (lf 13221798021)) (lf 12685025453) (lf 16040730831) (lf 1153060609606910140)) (node (node (lf 7674638247921714299016) (lf 15436636262) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 1387141674136125476) (lf 14430052505) (lf 3522841)) (node (lf 1253401) (lf 4094124061) (lf 15839543492) (lf 3260747)) (node (lf 30239724216359) (lf 127007486189767) (lf 8855513644349823500462) (lf 3416479))) (node (node (node (lf 13355901063) (lf 98967321215016) (lf 13355901063) (lf 13355901063)) (lf 7449600047) (lf 62128917192721) (lf 17249050873)) (node (node (lf 1220629) (lf 16644636744) (lf 1220629) (lf 1220629)) (lf 34638307680295) (lf 14967087323) (lf 3424553)) (node (lf 6789122479188201341064) (lf 103916332548268) (lf 127008828350631) (lf 3490135)) (node (lf 127005338427527) (lf 12101532530700077023300) (lf 141303419363505) (lf 131951059927056))) (node (node (node (lf 79791760533807327459983364) (lf 13087703092) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7583703085) (lf 5839167571) (lf 3260675)) (node (node (lf 83417800140907063963435012) (lf 138552827412566) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 101717107974313) (lf 1576312102422495310) (lf 3522869)) (node (lf 999903581619536014) (lf 175926021685296) (lf 1958123) (lf 3359079)) (node (lf 101716168335525) (lf 1679555) (lf 2056403) (lf 10201423896))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 286748) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 1925327) (lf 137454121795762)) (node (node (lf 84122371432581) (lf 126455917625396) (lf 84122371432581) (lf 84122371432581)) (lf 91882494582086001678942224) (lf 14698602707) (lf 3416479)) (node (node (lf 83572884127876) (lf 16644833376) (lf 83572884127876) (lf 83572884127876)) (lf 136901614297241) (lf 15101321423) (lf 3506487)) (node (lf 123705863905425) (lf 1597507) (lf 68727060930605) (lf 3178861))) (node (node (node (lf 2483134469) (lf 11275624488) (lf 2483134469) (lf 2483134469)) (lf 1053944579064430754) (lf 13758931085) (lf 1711436586065690684)) (node (node (lf 13892722831) (lf 16644489270) (lf 13892722831) (lf 13892722831)) (lf 3691405331) (lf 14967038163) (lf 3227925)) (node (lf 14429659287) (lf 12819341499) (lf 15101321437) (lf 3293511)) (node (lf 99517413531813) (lf 918844288368394372) (lf 13503521126143666798638) (lf 3359091))) (node (node (node (lf 4764803079) (lf 15435874339) (lf 4764803079) (lf 4764803079)) (lf 15906218149) (lf 16040714383) (lf 17249034431)) (node (node (lf 1543675923) (lf 2031683) (lf 1543675923) (lf 1543675923)) (lf 101716973740197) (lf 16711753881) (lf 3490077)) (node (lf 153933305790472) (lf 4094074909) (lf 1892455) (lf 3244369)) (node (lf 30239724199943) (lf 127008023044231) (lf 62129722695761) (lf 83572547584016))) (node (node (node (lf 22541666164743) (lf 11274977320) (lf 22541666164743) (lf 22541666164743)) (lf 11745419407) (lf 132505178595473) (lf 17248952545)) (node (node (lf 46732801122323) (lf 876628) (lf 46732801122323) (lf 46732801122323)) (lf 1396149973036613654) (lf 9224371956933029675162) (lf 3195179)) (node (lf 14698111123) (lf 4228341815) (lf 130857387475110) (lf 3318163)) (node (lf 8486322024707295297670) (lf 114912455614661) (lf 9445818464107209818288) (lf 10939990040)))) (node (node (node (node (lf 1597573) (lf 12214255644) (lf 1597573) (lf 1597573)) (lf 385069) (lf 5436448837) (lf 8389615707)) (node (node (lf 92919001391241) (lf 16644472884) (lf 92919001391241) (lf 92919001391241)) (lf 97318390276241) (lf 186922681647172) (lf 3547567)) (node (node (lf 30238247673863) (lf 131956831289446) (lf 30238247673863) (lf 30238247673863)) (lf 136901614182553) (lf 1827035) (lf 3350935)) (node (lf 319523) (lf 811075) (lf 16175177933) (lf 3211631))) (node (node (node (lf 9463472261) (lf 12215148598) (lf 9463472261) (lf 9463472261)) (lf 3288702989) (lf 1695823) (lf 141304224768237)) (node (node (lf 927837190414786694) (lf 688195) (lf 927837190414786694) (lf 927837190414786694)) (lf 12550856883) (lf 14967038103) (lf 3277079)) (node (lf 12282159251) (lf 12819325083) (lf 17248821469) (lf 3424585)) (node (lf 12148088997) (lf 56630687899719) (lf 132507192058031) (lf 3252619))) (node (node (node (lf 79187223900077411688054791) (lf 1925283) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 8707709976289488437388) (lf 53331750395977) (lf 16846282943)) (node (node (lf 82814444134824463330082835) (lf 13422461000) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 103915996881045) (lf 136353804779672) (lf 3309861)) (node (lf 10268893321) (lf 8389107741) (lf 56631493189671) (lf 3473749)) (node (lf 100617059377319) (lf 8486466157489704943750) (lf 13577312605488510992464) (lf 100065222246416))) (node (node (node (lf 40133852209157) (lf 11275165736) (lf 40133852209157) (lf 40133852209157)) (lf 1450033) (lf 123709085556881) (lf 141303956250849)) (node (node (lf 29138736029701) (lf 16912449620) (lf 29138736029701) (lf 29138736029701)) (lf 100617327796375) (lf 138553499295962) (lf 3326251)) (node (lf 1279055281468375052) (lf 12819325111) (lf 57731273269289) (lf 3440993)) (node (lf 57727112241161) (lf 13490512009) (lf 1007699) (lf 10201096216)))) (node (node (node (node (lf 1335443) (lf 14362001436) (lf 1335443) (lf 1335443)) (lf 1417379) (lf 5167947789) (lf 16980599003)) (node (node (lf 7379454317793297612932) (lf 109963377180726) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 797232803100295312) (lf 1531270608053633044) (lf 3178761)) (node (node (lf 47832446984199) (lf 16108052592) (lf 47832446984199) (lf 47832446984199)) (lf 1116994424494424216) (lf 1827023) (lf 3473729)) (node (lf 1368227) (lf 1859779) (lf 132507057627309) (lf 3342703))) (node (node (node (lf 13221601413) (lf 13422362659) (lf 13221601413) (lf 13221601413)) (lf 7315365933) (lf 7449862223) (lf 141304224653501)) (node (node (lf 10035389090457605734408) (lf 15033172035) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1482805) (lf 16711950551) (lf 3424537)) (node (lf 14429642887) (lf 9224227824150620029082) (lf 1859683) (lf 3162443)) (node (lf 12148056197) (lf 56630687883271) (lf 16040911055) (lf 3244411))) (node (node (node (lf 11208351879) (lf 2031779) (lf 11208351879) (lf 11208351879)) (lf 4228243495) (lf 62128917192777) (lf 140754267390142)) (node (node (lf 14161207443) (lf 13422649416) (lf 14161207443) (lf 14161207443)) (lf 846776247694688404) (lf 8255168603) (lf 3309863)) (node (lf 12416393365) (lf 68723570745373) (lf 13208337187768711561254) (lf 3408215)) (node (lf 127005875314855) (lf 57729796874309) (lf 13577312605488242360368) (lf 117657408552976))) (node (node (node (lf 40134926016521) (lf 138549740404776) (lf 40134926016521) (lf 40134926016521)) (lf 7583703087) (lf 132506252353681) (lf 3195139)) (node (node (lf 46731190509573) (lf 15772336214) (lf 46731190509573) (lf 46731190509573)) (lf 828762948696850582) (lf 53332690034775) (lf 3424565)) (node (lf 999887088542466190) (lf 1564855) (lf 876643) (lf 3539297)) (node (lf 10920940888539839889416) (lf 745549) (lf 679987) (lf 117657945423896)))) (node (node (node (node (lf 872488965) (lf 16107044892) (lf 872488965) (lf 872488965)) (lf 1532079) (lf 15906513101) (lf 16846119099)) (node (node (lf 1171471) (lf 126456051843126) (lf 1171471) (lf 1171471)) (lf 3691421747) (lf 1540282755446358086) (lf 3490065)) (node (node (lf 100615582834835) (lf 16913358972) (lf 100615582834835) (lf 100615582834835)) (lf 8254890043) (lf 23623114846) (lf 3178821)) (node (lf 29140078370853) (lf 11953832472922519257092) (lf 9298240007368015970476) (lf 3457393))) (node (node (node (lf 7231862348606289805445) (lf 14362001443) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686285) (lf 14966972615) (lf 1153060609606779068)) (node (node (lf 7674638256168252850316) (lf 1925187) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1387141674136125460) (lf 16711868569) (lf 3277083)) (node (lf 13745439023113) (lf 8389107771) (lf 15839543460) (lf 3293515)) (node (lf 56628003282983) (lf 127008023060679) (lf 1974385) (lf 3441021))) (node (node (node (lf 13356032135) (lf 100066832859176) (lf 13356032135) (lf 13356032135)) (lf 11879702695) (lf 101553310987325458780586000) (lf 17249050865)) (node (node (lf 15944596496403) (lf 138551887888456) (lf 15944596496403) (lf 15944596496403)) (lf 34638307581975) (lf 14832853203) (lf 3457321)) (node (lf 1269787) (lf 138551150198964) (lf 131407143297191) (lf 3539287)) (node (lf 127005875298439) (lf 12101424440460528091144) (lf 141303419347121) (lf 16644177936))) (node (node (node (lf 79791760605864921497911300) (lf 109963242962996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3288670225) (lf 6107603027) (lf 3293443)) (node (node (lf 83418980732527781374738436) (lf 126458870415456) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 101717107974297) (lf 15101321435) (lf 3359031)) (node (lf 999903581216882830) (lf 21475344444) (lf 1925347) (lf 3408231)) (node (lf 92919941079177) (lf 1794253) (lf 2056371) (lf 15771828248))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x127a309c5790c25 0x13e424f4927875e 0x45c0034929876a 0x13dc1fc492b822a) (w 0x24b6292851f08a6 0x1dba497c3471041 0x24ce35b89318f62 0xaa417a49358a3e)) (q (w 0x24e623e84a0926f 0x24ee31285ef091d 0x1acc34987550949 0xafa49fc147127b) (w 0x1d524a0c29f01e6 0x251639589438f8a 0x1acc4a3c7c50dfd 0xa7c0a182e31293))) (q (q (w 0x25363de87ba9297 0x1b4003494f8eda 0x9b4057495180ce 0x2556301856292a7) (w 0x2f24abc1130285 0x28e205809d0146 0x1aca4acc58d0c75 0x17dc250495b9286)) (q (w 0x257e30a863a92bb 0x6a4b0c47d0925 0x6a4b1c103020a 0x1e6a4b2c11d0246) (w 0x259e2e78625129a 0xd1c4b4c0eb057d 0xbb40f3496b8bee 0x19744af496d84ca)))) (q (q (q (w 0x25be447889112bf 0x25c6475858d11dd 0x25ce47684c7119d 0x131446949758fea) (w 0x130c46e4977898e 0x25de4bb890712f3 0x1fcc4bdc4c10ff1 0x1b0a4bec9771006)) (q (w 0x25fe3b686c38f7a 0x26063aa87c50e91 0x11f424f89838922 0x1bdc3d886c4930b) (w 0x1c4a15dc2bb02de 0x1ed439c49878f7a 0x262e30a863e9313 0x17e24c6c7c50ed5))) (q (q (w 0x21d23d3c6930f4e 0x89a4c7c309061a 0x1ec437b499186f2 0x1e043d0875a9327) (w 0x1afc3c9873c932b 0x251c379473d87f2 0x26661bb82f8932f 0x1d2a4cdc37705e9)) (q (w 0x267e3b6899d8f7a 0x268623e851d0922 0x1d524d1c58d0a79 0x147628e898d931a) (w 0x1dca4d2c3bf0ac9 0x26a638c89a78eea 0x261c37a49ab8a46 0x14864d38520935b))))) (q (q (q (q (w 0xc9626d832502c5 0x1d3226dc99b0fd9 0x125c36289af8f62 0x1f04314449782de) (w 0x26c63de876c8d8b 0x263c42e830f111d 0x124623e84909367 0x262a4dac6150c79)) (q (w 0x1ab408c498b8cc2 0x1ab64a387108233 0x21fc4dbc4c7111d 0x26ee37f82e09373) (w 0x1e624dec29f0581 0x190a4dfc77d0f8a 0x1a3436349c18b1a 0x270e0d7820c8d8f))) (q (q (w 0x1cfa4e2c76b0a45 0x84c1fc86ed0ece 0x15f42d98226938f 0x272e0ea82f69393) (w 0x1bba4e6c3c10035 0xe0a377c2130d0a 0xaa416949cf86ca 0x148c4d4838293a3)) (q (w 0x1ac634286b093a7 0x6a4eac7bd0de9 0x229a464c8571192 0x1bea4ebc303061e) (w 0x276e3a889d98eea 0x277e24a89dd8582 0x278625e84c711f5 0x278446e84bf11a1)))) (q (q (q (w 0x27963d0874e93c7 0xbe24f3c99f0a49 0xdbc11349e9839e 0x27b64f3849893d7) (w 0x12524f7c7750ea1 0x197430549f193b6 0x27d6185860a93e7 0x8224e6c3931399)) (q (w 0x1df24fbc195032e 0x17dc24a49f98f8a 0x27f6376821293f7 0x1df6349877d0aa5) (w 0x16544ffc2910bd5 0x22c441e89649403 0x66417b882e92cb 0x1ab41bf4a03832e))) (q (q (w 0xec01c8540940b 0x264e4c987be940f 0x3ac1aa8629057e 0x282e4c986289413) (w 0x108c29e4a0d858a 0x28464d682be941f 0x674509c5830a7d 0x106c20f853c942b)) (q (w 0xc344404a1788f2 0xc043f64a198fea 0xc3443c4a1b8fd6 0x176250dca1b060e) (w 0x1eea50ec1f5142a 0x28861bf8a1f930e 0x288e36e87b10e29 0x167a512c7130709)))))) (q (q (q (q (q (w 0x187c3034a27884a 0x28ae34787c29453 0x2872516c5f7057d 0x1e7c22b82810ae2) (w 0x1a2e344868b0dba 0xe1250ec19d0a7d 0x1ec43ac4a2f869e 0x28c63d8872e8eb3)) (q (w 0x28d61f18a338ede 0x28ac3134a378a46 0x18543294a2b8e12 0x1c0e3d887029473) (w 0x1ba451dc7af0cf1 0xe6429e4a3d800e 0x167a520c583147f 0x290e29e8541048e))) (q (q (w 0x167c12082470419 0x291e1ad8226948b 0x1e74524c7b10db9 0x291e1ac8a469497) (w 0xfe40038a3b0e75 0x1a4c3dc86249477 0x293e2ff865a949b 0x181c323c64705e9)) (q (w 0x1eec3144a518562 0x253c3144a538d0e 0x5fa52bc52514ab 0x1bfc1724a5982d6) (w 0xa7c15e4a5b8d26 0x297e15482d494bb 0x1892530c5830a79 0x1492531c48f1482)))) (q (q (q (w 0x1ef43964a658eda 0x126c2654a678e96 0xf44535c51914d3 0x29be120853e94db) (w 0x14f24ddc6931375 0x166429f4a718b32 0xacc30c860694e7 0x29de14f82e094eb)) (q (w 0x1a0a53cc1af0a7d 0x177c51346838d0a 0x14fc10685410482 0x181a342c30b035e) (w 0x86415a8a278c36 0x121c1d3800b0b3e 0x29ee342840b1486 0xacc53ec61d0c0d))) (q (q (w 0x2a0600d84a914ff 0x109411385410362 0x65c1c98a7b0b3a 0x2a041134a8380be) (w 0x14fc540c1ab0362 0x65c1c986631506 0x2a0e1e887ff00be 0x17bc542ca130c49)) (q (w 0x1a1c3a587bb091e 0x18c0ff83df0e5a 0x1fd440283a91506 0xe64540854083ff) (w 0x17c0cb839303fe 0x198c40041ff8ffe 0x75c0e981ff08ae 0x7fe3fb83c50aba))))) (q (q (q (q (w 0xb4c1b68243044d 0xdb6154893705aa 0x181a540c34f0fc5 0x1a2c3b84a83855e) (w 0x200422b85250ede 0x1fa4331855d0376 0x7fe536865d03fe 0x17bc2c18a3f091d)) (q (w 0x1d2c3dd86290c5a 0x28fe3b6851e8d17 0x1c1c543c7750eb9 0x2a2e540862c9513) (w 0x1ee4247839914c2 0x127a546c47d0e92 0x2a34547c6930eaa 0xe7a546c3a908fa))) (q (q (w 0x1cdc548c6750e3e 0x102c2068a9387f2 0x1ffc1bb865b0c36 0x290a54ac7ef0ffa) (w 0x19ec39d83f9081a 0x1fb4251892b0cf2 0x124c1cc802b152a 0x1a243aa874d091e)) (q (w 0xe4c3dc87bf0d26 0x1ffc2ae855f0752 0xef43f787fd0fca 0x13dc27c87f508fa) (w 0x24ae3f983bf0fee 0x24ac54583e914c1 0x1fdc2ae8805151a 0x1fd40ff87f3077e)))) (q (q (q (w 0x2a2e15782269257 0x147a495c65d1255 0x1d543498a8d8ed6 0x24aa54bc49f152b) (w 0x11f454b492b8cc6 0x24ac27a8a969533 0x1fcc1df87f708fa 0x7fe1d487f503fe)) (q (w 0x181a495c19d0a81 0x3e42494a9b8c2e 0x2a7e5308624953b 0x123c550c3990a81) (w 0x14944d886f49547 0x2a964a785249363 0x1a4c1a487b90c51 0xb8418586ff0fd6))) (q (q (w 0x99417687ed03c2 0x182c256865906ca 0x17bc2fb847d0fee 0x2a9e02f81bb032e) (w 0x1efc344874d1545 0x12b4329860d0c52 0x132c1f485409547 0x1fac1a48aa31553)) (q (w 0x157428c830b03fa 0x182c2af87f5154e 0x2a3c3dc4aa383fe 0x12b430687f70c52) (w 0xbb432c865509ea 0xadc1d483490622 0x1d545308a4c951f 0xf2c3fb83e9093e))))))) (q (q (q (q (q (q (w 0x13d421f84ad0c1a 0x78413286590caa 0x17c0cb83a90726 0xb6c5478a1a949b) (w 0x2a9c2ae8aa3149a 0x7fc305855f0fea 0x1a343838a76949b 0x2a3e1b2849f0eba)) (q (w 0x2a8e28f89a906fd 0x11f4547830b0fd5 0x9943fb87ed03c2 0x195425682ed09ea) (w 0xea430a860b0ca6 0x2a3e02f81bb032e 0x7fc5478a4d1009 0x220a0ffc55f0fea))) (q (q (w 0x182c256830b1532 0x9940f084f50752 0x147a526c05f032e 0xd244a04a8f933e) (w 0xb8437f86930de6 0x124c2fb847d1136 0x3cc1b284f5151e 0x29360dd8a4d095a)) (q (w 0x1d3434487bf0c49 0x11f424f4aa78926 0x1a1c3dd8a9e9557 0x132c1f4851f0eda) (w 0x1954556c60d095a 0x157c28c84f5149a 0x18a2526c1ff0aba 0x2abe1a48a219442)))) (q (q (q (w 0x26b41bf4ab1911a 0x29da559c2bf135b 0x2ad63dc86930dfe 0x21fc55bc4570a49) (w 0x1db455a8883077e 0x2a1654287bb0d0e 0x2a165428aaf10f1 0x178c21c85970815)) (q (w 0x2aa2557c3930bd2 0x2abc5588a850936 0x89c18581fd0402 0xd94132860b03c2) (w 0x1604306861b0c3a 0x146452686530cb2 0x157c02f81bb032e 0x295428f4a4d8aba))) (q (q (w 0x195427a8aac94ab 0x2a1628c82ed0cb2 0x2aa62f482410bc1 0x157c5268a850c15) (w 0x12b43294a4d8aba 0x2ab62568658950b 0x1eec509ca130c4d 0x194c343860d1563)) (q (w 0xd241bf85150e26 0x78418581fd1102 0x2ab41b2826505da 0x2ad602f81970c16) (w 0xdfc38986871561 0x2ad44704ab18692 0x2ae61a7880c956b 0x1bfc349871106fe))))) (q (q (q (q (w 0x2ac443c811305ce 0x78418581fd1577 0x18341b2826505da 0xf2c21f86530cb2) (w 0x17c0dd81970726 0x2af63058ab50936 0xc2c0fe8ab11101 0x13d432c826503c2)) (q (w 0x1d7425184a50bde 0x65c17387070d1a 0x2afe089860b0376 0x196427a8a950949) (w 0x22640898abf06ca 0x1eec5308626952b 0xd241c287130d0e 0x1954440860d0502))) (q (q (w 0x75c176830110ce 0x182c55e83e9152a 0x157455a805f0752 0x2ac44464a958abe) (w 0xc2c0fe8201155e 0x183430d82270c16 0x17c0cb81e10b02 0xfb42f488ea9563)) (q (w 0x2af65578226956b 0xf2c55a82010c15 0xdc45588653087e 0xe4c1b2826503c2) (w 0x2ac624d805f032e 0x2afe12f820103c1 0x10fc1e5860b156a 0x65c1c98ab10cb2)))) (q (q (q (w 0x23aa558c49b00be 0x2ad412083ed0bc2 0x160430e83cb044e 0xe4c32c8655087e) (w 0x2ad4176860a956b 0x65c24d8ab103b6 0x2a542ae855f00be 0x2af2558c1ff149a)) (q (w 0x78430d861d0402 0xbb447488eb0ca6 0x65c55684ad04ca 0x18741134ab580be) (w 0x182c55a88e0957b 0x157c5268a951562 0x287c3134a4d83fe 0x2ac61a48385152b))) (q (q (w 0x129455aca8905c9 0x189a560c113053e 0x1dd43994ac38b0e 0xf8c563c6e1158b) (w 0x15c422b8ac983f2 0x282440a4acb8502 0x1af634786bc959b 0x3b44064acf8292)) (q (w 0x1db4224852495a3 0x2b564d787be95a7 0x160c1cc86250932 0x124a56bc53f0a82) (w 0x2b6e3148ad98bde 0x1a2434687bf0ea2 0x1a37bc6f70df6 0x2b5a56ec67b0cf2)))))) (q (q (q (q (q (w 0xafc16285f1033a 0x124a56fc3490dee 0x1efc2fb86890e9a 0x2b8637b8629057e) (w 0x29063128a410931 0x1a1c571c6b50291 0x3cc2ae8ade95cb 0x6742a24adf83fe)) (q (w 0x2b82574c58315cf 0x17dc2494aeb8692 0x2bb637a874b0582 0x52249ac9350291) (w 0xe6449d4aef80f2 0x2bce039814695e3 0x2baa57ac4871451 0x10543124aeb81e6))) (q (q (w 0x19d43c3858895ef 0xbd257cc3f90e6e 0x2bee0cb81db1516 0x126257ec0ed101d) (w 0xaa41684aff81ba 0x1b7649886dc9603 0xcc430349318a4a 0x65c1138afb055e)) (q (w 0x1a3c371433183b6 0x1c2634787088dc7 0x2c0e2928a3307bd 0x89a582c2ad0035) (w 0x15c41f14b0783a6 0x2c2e03c8b0988ae 0x1bf24dec0f31379 0x28f410946fd8d1e)))) (q (q (q (w 0xb4c0db8b04947b 0x3b40a44b0585b2 0x2c3e2c18624961b 0x150401a8425074d) (w 0x2c460d786850a7e 0x1492589c30114bd 0x24c40f94a339466 0x1f7413f84591263)) (q (w 0x24c23eec0791596 0x1f4c140807308ba 0x2c0a3eec7dd11b6 0x21cc3e5845700ea) (w 0x97c05e87dd10ca 0x1874331822704ce 0x100420d84270c0e 0xe9c04b8489055a))) (q (q (w 0x6740d781b30036 0x14f429f8399007a 0x6ec0cb83a90726 0x115c439493180be) (w 0x2f43ee852510ca 0x10b420f826704be 0x198c30e859f044e 0x1db42bd81bb032e)) (q (w 0x183431287bb0d0e 0x25c24482ad0c0e 0x6740d981b70036 0x17c0cb83a90726) (w 0x167a3eec5830c42 0x2c4c0f082150cc6 0x150421283a70076 0x24c42bd8b110fba))))) (q (q (q (q (w 0x188402f81970726 0x24c60798aec8fbb 0x24c424c819d1541 0xafa498c0f30e96) (w 0x2c0e2f88aa18dee 0x2bae575834901e6 0x122453f4b1590ba 0x6c40d5801b044e)) (q (w 0x2c662f78a9e962f 0x1d2c4f684930732 0x14943b686870f76 0x198c446845715a2) (w 0x15743ee8aeb10fe 0x1f7652683bf03fe 0x84a58dc45707b9 0xd9432d4b1d8dd2))) (q (q (w 0x17c43068b1f85c2 0x1a2437f87bf0c4a 0x2c863a4874d0d26 0x1ee424985ef0c49) (w 0x17dc5534b238e92 0x1e41f04aa78be2 0x2c9e39d83f8964b 0x18a2594ca1f0c59)) (q (w 0x1d2c3dd848f0bde 0x1e843cf4b2b8d0e 0x1764596c7710f3f 0x13d432d4b2f8a4a) (w 0x248a599c3651663 0x2a1259ac65d0cc6 0xa3c1134a858c2a 0x2ce603c8aca966f)))) (q (q (q (w 0x89c59dc59d0a7d 0x186c30e81fd0816 0x994176865303c2 0xe4c3058aad095a) (w 0x29ea59ec05f032e 0x150421283a7006a 0x29fc1134a7b8a7e 0x29ec0d881ab0036)) (q (w 0x21dc0eb81d30952 0x2cf459a86631672 0xea41c988df123e 0x157c02f81bb032e) (w 0x29fe1e283bf0aba 0x1ef435a4b3f8cba 0x2d0e0a48b418dea 0x2a125a2c03d074d))) (q (q (w 0x29fe2af8a7f167e 0xf7259fc3471025 0x1a3c3d24b47958a 0xb4a347c71b0bb2) (w 0x1dac2924b498072 0x25e01980969697 0x1f760ff87dd14fd 0xcc253fc24305a5)) (q (w 0x3cc16043318366 0x2d3e076881e969b 0x1ae45a8c7a10e61 0x2b460798ad096a7) (w 0x52206cc0d90569 0x299c24a4b5596a6 0x2d661808b0096af 0x2c225adc7150705)))))))) (q (q (q (q (q (q (q (w 0x1492584c07916aa 0x24da5aac1491266 0x166c29f4b5d8602 0x24c63de893096bf) (w 0x2d862a083990929 0x2d8e1738949028d 0x7825b2c99d0d69 0x19cc0034b679622)) (q (w 0x3b441146758cea 0x1a1c3a5849296d3 0x1acc5b4814296d7 0x44c25187550d26) (w 0x2db623e83a91152 0x6c06a80d10661 0x15745ac82d30072 0x17c48f83010552))) (q (q (w 0x181a198c393032e 0xc9c1958b5d01ae 0x6dc0d9801b044e 0x132c1f483310a82) (w 0x14641c981db0552 0x1f742ae805f032e 0x23f40ff8b6d123e 0x250c37943318fba)) (q (w 0x2dbe3d086de96db 0x5240f98b718d72 0x1cec33d867912a2 0xef4205840d07f2) (w 0x2cd459c828111be 0x13dc32d86590c36 0x127c08684f509f2 0x6ec1d483930946)))) (q (q (q (w 0x216448f891d0abe 0x2a443394b739196 0x256c2514673800e 0x11f408989571523) (w 0x11f41bb8b7296eb 0x2dd445481d710ee 0x2bb25b9c3a901e6 0x24ac5b987570d0e)) (q (w 0x224407984cb07d2 0x7fc2ae85190662 0x128a198c7dd11fa 0x44c14f892b956a) (w 0x15cc11b89c695db 0xa941b486250c52 0x13dc20781910be2 0xb94173838909f2))) (q (q (w 0x1c1c247851f0a4a 0x1a343a4876b0f72 0x128c3aa875d0d26 0x14925b9c47d0226) (w 0x1db40fa8b778b8e 0x1d2c14086870db6 0x6740d7848f10be 0x160c29e853f0732)) (q (w 0x2bf42494b79914a 0x11f43df86890e9a 0x2df61a7880e96f7 0x21e45bc8b7b0c5a) (w 0x6ec5b9847d0aba 0x29425b9c6630752 0xe400d80d501a2 0xaa41808b5905a6))))) (q (q (q (q (w 0x4241b28b5c94a3 0x1ad4389814306fe 0x2de6249874b0d0e 0x2dee15483011335) (w 0x123255ec5811579 0x181c32d80d709c2 0x90c5bd82f1157a 0xce45bc80dd1626)) (q (w 0x13860cb82a914a2 0x18a428f860d1661 0x1a1c34687bb0ee6 0x2cc61c287130e32) (w 0x298e3a587bb14c5 0x13a54fc3a1153d 0x3c400389510222 0x1a243a6849301c6))) (q (q (w 0xe0c12d8a9f0f7e 0x298c34386950e26 0x1a0433c86ed0426 0xfe439d873f0cf6) (w 0x183430d840b081a 0x13d427c84f70cb6 0x2cc41a6833f1532 0xddc59c887f077a)) (q (w 0x222c446885d0502 0x138443d88891052 0x198c5b981d703b6 0x157c02f81bb0726) (w 0x13861d4847d0aba 0x1a562498b650285 0x2d94249473b8212 0x6340c88b4c953f)))) (q (q (q (w 0x186c287865a96e7 0x138657584e096f3 0x1a5a5bfc347102d 0x13f403f87610f66) (w 0x10cc22e847f004a 0x147c29284930932 0x1db43a6810f0292 0x1a1c34482e50d6a)) (q (w 0x1a4c3dd87bf0dfe 0x23e45308b230c4a 0x13d428f46898cc6 0x29843b68b210e9b) (w 0x17bc249874b0d0e 0x1a245308aa68ec3 0x132c1f483d10ec2 0x157c0dd851903d2))) (q (q (w 0xcc452684e10aba 0x2542344c1ff0fba 0x1d860a181490216 0x1a1c3a587bb1481) (w 0x19ec33c87610d6a 0xd3419f82130dd2 0x198c47c82811662 0x19e647a883f1166)) (q (w 0x196c34384f5147d 0x17bc30684930e96 0x21a412882650cf2 0x65c44d868903c2) (w 0x13842ae855f00be 0x7fc3ee8331149a 0xd941a7837e84a3 0x1c4c0a1810916ba)))))) (q (q (q (q (q (w 0x2c6424946798d6a 0x19e4343874b0f76 0x94440b84cb07d2 0x2b7c441855d0a32) (w 0x1f741988a4d09c2 0xe64247425183fe 0x19ee08781468cf3 0x138412880ed102d)) (q (w 0xcc452687dd03fe 0xcc63d886b684a3 0x1a260a184e18e2a 0x94235bc47d0945) (w 0x185432a46e98cba 0x7844a8c2650ec3 0x290602f819713ea 0x19544a083651359))) (q (q (w 0x220c40b8615068e 0x1ba42af81131482 0x29060ff87dd04a2 0x21e4530ca8f1539) (w 0x13d40f0830b101e 0x185432a865304ca 0x65c520889b08fa 0x1ba4305855f00be)) (q (w 0x2afa520c7dd04a2 0x261c3a54a8f832e 0xd1c54e8385130f 0x2afe1768760954f) (w 0x1ba4305855f1482 0x24c435a4a4184a2 0xc044418ad10286 0xd9417349318c16)))) (q (q (q (w 0x24c43b0889b15bf 0x1d5452086b70376 0x15742af83a90dfe 0x7fc3ee82510dd2) (w 0x157c3a68a388d6f 0x1a4c3b582510dd2 0x157c4a842518d6e 0x1ba65a082c08d6f)) (q (w 0x65c35b8abf03c1 0x1ade2af860b00be 0x226456084f51471 0x1adc0eb830b1102) (w 0x7fc2af81bb0752 0x238235bc60b04a2 0x2a1426547dd877e 0x1adc3ee855f0a32))) (q (q (w 0xa7c17246b784a2 0x1ade32e86b69263 0x2546113862f1505 0x290625185f705c9) (w 0x2902542c5f70945 0x51a37fc6ff0eaa 0xddc5984a4189c2 0x44c37f4abf869e)) (q (w 0x1a4c55f88991633 0x2afe1a783850e22 0xa04590c66311d5 0x2ce45904abf957e) (w 0x2afc47083bf119e 0x29342af81bb0752 0x1adc12888ef03fe 0x233c58c87dc957f))))) (q (q (q (q (w 0x1a343b9852508ae 0xea438887190d26 0x1a3612881ff0376 0x149428f84331259) (w 0x44c37f86930ed6 0x24b43ee8b10925b 0x84c37686810e7e 0xdfc13e827706ce)) (q (w 0x198c475868d070a 0x2afc43381d71132 0x6ec1d48393069e 0x239c457883b0aba) (w 0x9444778a4d11d2 0x94440a81ff0d6e 0x189c50a82bc8d03 0x1a4c1a486f30f72))) (q (q (w 0x2bb408985ef0dfe 0x122c513468d853e 0x233c1de83a10816 0x6ec1d483931672) (w 0x94447481ff0aba 0x14fc01e801b0562 0x65c1c985830a7a 0x22640eb886700be)) (q (w 0x23bc34088810d1a 0x6ec2ae81ff0d6e 0x2ac2376c2510752 0x22640eb88670502) (w 0x157435b88ef0d1a 0x1a0444083a90376 0x1bb637681ff04a2 0x13d43eec3770cb5)))) (q (q (q (w 0x1c443498755093e 0x18341a48281070a 0x219c2af86ed0bde 0x23bc346889903ae) (w 0xea40dd855d0d6e 0x7fc12886811102 0x1a4e07781488d1b 0x23bc526868d1641)) (q (w 0x2ce2346c6b704a2 0x6ec59088cf0752 0x1adc4778a4d03fe 0x94434688e1077e) (w 0x181c3068acc8ddb 0x6c11384a90566 0xe4c53d81b10356 0xa7c474805f032e))) (q (q (w 0x24b647788990cc6 0x24b250aca0514ed 0x1bb443381d703a6 0x1a3447083bf078a) (w 0x15744778881149a 0x1a0435b825103fe 0xafc2f8862883ff 0x1a1c37a87bb04a3)) (q (w 0x1a1e292876d0d03 0xafa346c3491429 0x208a35bc6bb13b2 0x147425246ed92d6) (w 0x1eee5a981468deb 0x191e30485ff0c8d 0x89c496c3710cb5 0x2b3c3bb49d9957a))))))) (q (q (q (q (q (q (w 0x1f0437d8250942b 0x289e4d4852484a3 0x19744484a4d8706 0x2afe0ff830d1563) (w 0x2c12566c1810181 0x78410a821f06c2 0xe4c588819712c6 0x2b3e0ff855d00be)) (q (w 0x24dc303811f0919 0x90c11383270656 0xaa40ed8b1305a6 0x2ac44b1865d159e) (w 0x131c1e58407080a 0xe4c0cb8abf097e 0x2ac60ff855d00be 0xf2c448843f1471))) (q (q (w 0x182c25f84c7061a 0x157c02f83931562 0x115c37a4ab183fe 0x2b3e25f81fe957f) (w 0x1cb41ee84571669 0x1ef43a5848e9643 0x2c8623e8b211647 0x2c8659085711669)) (q (w 0xabc005848d14f9 0x15042c882270372 0x2c841cc8a430a7a 0x15741c983a9032e) (w 0x23f40ed8ab1056e 0xfec46f81d710ee 0x17c1c983cb080a 0x12344a84a7d959e)))) (q (q (q (w 0xf4005853f16be 0x12343034951874e 0x89c0dc82af0016 0x14f42a0862f0b36) (w 0x2c8603b8aca8c5f 0x29f4317c9510c5d 0xfec0ed82b7032e 0x17c1c983cb080a)) (q (w 0x2ac40eb855d159e 0x254431788ee92a3 0x2b3c1e583fb080a 0xadc02f8393032e) (w 0x157455881d703b6 0x18be0ff83070c16 0xf2a4a8c4c703fd 0x25443178407097e))) (q (q (w 0x18be0ff805f0726 0x17a253ec7c50db1 0x197451c4b398cd2 0x2b3c1e5843f16a7) (w 0x131c2af805f0726 0x279c54e4b8183fe 0x115c47789e788fa 0x131c47e882311be)) (q (w 0x7fc5588b81166a 0x5f2558c1ff097e 0x99c1328b81887e 0x5640a881e10796) (w 0x182c18784bf098e 0x17c1c981971562 0x2a82317c62f03fe 0xaf2550c35501f2))))) (q (q (q (q (w 0x131c1e549ad935a 0x2e0e1aa8a549563 0xcd619a83330c0d 0x9425c2c43f1561) (w 0x2a7407c87510eea 0xfe44c48762970f 0x115c4f1498989fa 0x1a2c3de876d0a4a)) (q (w 0x196a345c8f90692 0x87c30e81e106de 0x2b2c4054b89832e 0x27625c5c063011e) (w 0x30405d825f047e 0x1874496423f9716 0x2be13380ae925b 0x27661a4847d170d))) (q (q (w 0x276440f823f1025 0x10fc21c84430302 0x6ec4a883cb080e 0x17c1c983a9032e) (w 0x7fc331868b0abe 0xe0211fc62f0aba 0x1c641c24951850a 0x2e1e29287730eea)) (q (w 0x207a5c5c27f0709 0x1ef43a58b8d953a 0x22925c7c47d0eda 0x196c1b2837714ee) (w 0x1c1c3e086290c1a 0x1d445c64b918692 0x147c27a8b910eea 0x2e3623e81bb171e)))) (q (q (q (w 0x2a74292845d0f91 0x1d4623e87510ee6 0xe0453b82850f9d 0x13d432d836506ee) (w 0x1f04314860d152e 0x1d443ba87190e0e 0x6ec1a4823f171a 0x1a2c23e855f0752)) (q (w 0x15740ff862f0cc6 0x1a2e54484a2847f 0x1d5455542e985d2 0x1d4628d876b0f8a) (w 0x17c1c984431561 0x1f541428b309513 0x4740b54b318302 0x2cc45c6c17d02f6))) (q (q (w 0xf2c202868d06ca 0xe4c0dd88eb098e 0x2a24496834900be 0x8fc33181ff0abe) (w 0x293c4cd4b318c5e 0x157c44c812506ee 0x8fc598860903fe 0x7fc02f8393170a)) (q (w 0x2b3211fc1ff097e 0x2c8456587cd00c6 0xea41e5887f0872 0x18345314acd8726) (w 0x1db427a87bd0cb6 0x11f422e85251532 0x21742638acc94c7 0x6ec12f826703a6)))))) (q (q (q (q (q (w 0x7fc331888d00be 0x2e32566c23f159e 0x101421f8443125a 0x60402f83931562) (w 0x2ac453187cc9563 0x298e44183a91102 0x1dd438c8ab90701 0xa1422e85250ee6)) (q (w 0x83412280b88ee7 0x1f340c0828f011e 0x89c0f08a890ee6 0x298c496836506ee) (w 0x22345668a9909ea 0x17c1d481970cc6 0x18bc445855f0aba 0x220c0ff86091102))) (q (q (w 0xd8211fc23f159e 0x29445c482458486 0xe4c0cb81d71626 0x1dce2af855d00be) (w 0xd82531c1b705a9 0x2d9a544c215043e 0x10fc4b1855d0ee6 0x101c31786211512)) (q (w 0x2b3c1c984c70796 0x7fc0cb823f00be 0x101c0cb8b04880f 0x8fc0ff819712c6) (w 0x8fe1c9805f0c12 0xd7e1af821906c5 0x7841b1c30f0c15 0x8fc0ff805f032e)))) (q (q (q (w 0x7fc183860a880f 0x2d1429f462f847e 0xf2c1fd859f1486 0x2ab45c286588ee7) (w 0x101c13289638726 0x17c0ff823f0c5e 0xc3c0f041ff8abe 0x258c132860b060e)) (q (w 0x1f6211fc05f032e 0x67405e81f300e6 0x101e29e8541085a 0x1bfc3e286d90502) (w 0x23c42f48113120a 0xfbc3fc886b113a 0xf2c26083ed07d2 0x196430d843f0816))) (q (q (w 0x99c1328aad0caa 0x65c0dd81e10442 0x17c54783930752 0x1f143dc8a128c5f) (w 0x221408983490dfe 0x1bfe3fc889d11e2 0x1fac1a48a2b14ed 0x1a3444149639576)) (q (w 0x2aec44d496392c6 0x14fc2c189630fda 0xf2c21f865906ca 0xe4c1d486ff0982) (w 0x2bb423e88ee8dff 0x201444888a911fa 0x6ec30686150dfe 0xb9a37fc05f0752))))) (q (q (q (q (w 0xf2a4b1c3830d5a 0x1bfc329843f0982 0x7fc31789f503fa 0x17c1c9855f0aba) (w 0x23c456088849457 0x13d451587f9113a 0xea40dd86ff0ca6 0x7fc31781fd13ea)) (q (w 0x2cf20fec55d0abe 0xf1428a86530b02 0x7f62af855d03fa 0xf2c1f4859d0a79) (w 0x186c55e843f0816 0x2ab432a86590b02 0x65c0fe81db05da 0x157c2ae805f0726))) (q (q (w 0x15c40fc41fd8c16 0xc04305462f8502 0x1d2e572874a8dff 0x1b7c3d086b90291) (w 0x28ae2b881f90dbf 0x7f62af823f03f9 0x150411fc4250a7d 0x7e456383e0951f)) (q (w 0x2ac60768b74955b 0x1dc2ec8a4b03f1 0x90405e87d908b6 0x89c01e853f0b06) (w 0x2e241d38035006e 0x10fc21c84431486 0x25dc1e5857107f6 0x6ec0ed84bf098e)))) (q (q (q (w 0x157402f8393032e 0x7a432e89030abe 0x7fc33189050502 0x1dca55dc1fd0cca) (w 0x17c1c984bf098e 0x2aec0f082151206 0x19742ae805f032e 0x19940ff866303d2)) (q (w 0x1574521477383fa 0xe641fd865d1206 0x1b843ba873307c2 0x15c4140807903f2) (w 0xef44698663120a 0x6ec1d487730ff2 0x2aee0fe866503fe 0x7f42af86470cb5))) (q (q (w 0x16743048afa8c8f 0x143c20583a10a7a 0x157402f83930796 0x19943238abb1206) (w 0x12b408481ff03fa 0x191e1bb81090c8e 0x2b360ff80eb1031 0x2b34344c6890709)) (q (w 0xa0432e89090692 0x1dcc3fc8663120a 0x191c0ff81fd0cca 0x1a2407688e2959b) (w 0x221452888190672 0x17c1c98197159a 0x198c48282810aba 0x7f433287730ff2))))))))) (q (q (q (q (q (q (q (q (w 0x2f2323c64703fe 0x14f43ec8097085a 0xe64224845b0a82 0x1dd439983e107c6) (w 0x186c0fc840b0dc2 0x234c32d80790ae2 0xe4c1d483bf095a 0x25e3fc81e91206)) (q (w 0x1f1436c84071485 0x2c641f783ed07d2 0xea404b88f10796 0x240c2af855d0726) (w 0x2aec3b987f90502 0x994133825f113a 0x241432e864703c2 0x65c0f481bb0cc6))) (q (q (w 0x7fc0fe866500be 0x238c5588818812f 0x21ac0eb889d0752 0x7f433281ff012e) (w 0xfb60ff83d112fa 0x101e14f8aa11031 0x238c2038b111109 0x197448489030aba)) (q (w 0x25c43581d7113a 0x7f433288f107da 0x29ea1f6c39303fe 0x19744818663162e) (w 0x17c1c981970cca 0x21ac0eb81d30aba 0xfb41df83c5012e 0x25e0ff81fd0cca)))) (q (q (q (w 0xbd20fec4bf0ff1 0x18a21f6c307024a 0x1e451544ad95aa 0xf141de84ca8abb) (w 0x15c403c81f88c8f 0x28ae2f985528ee7 0x3b44b04a518946 0x17fc11d82d094f7)) (q (w 0x124a55dc2410c7a 0x29406044ad895a 0x2b3e29d8564959b 0x2d6256aca6707c9) (w 0x1d52572c2a91692 0x2604249475594fa 0x1f4a576c93914fb 0x1e0a582c07900e6))) (q (q (w 0x142432b4b118eea 0x50654f8140962f 0x156458cc9950945 0x155c58887329643) (w 0x17402f82f68e67 0x2cc62f985569623 0x1e7259ec53b0ac5 0x26042514b458f62)) (q (w 0x2d2623e83af12c2 0x17d43ba87830aad 0xba625182e90eba 0x9123aec7a10f01) (w 0x91616a82d3064e 0x1592397cb450e5d 0x128a3c0c1bb0752 0x11cc2f447a19662))))) (q (q (q (q (w 0x2d9e2c18542968b 0x236a5c2c58d0c79 0x124a5c4c8f9075e 0x1542b24b8d81ba) (w 0x2e462fd8654971f 0x14fc5c9c60305a1 0x2e5e30182d4972b 0x123a341c683000d)) (q (w 0xf92398c73113ca 0xdd44f549e580ee 0x195413482f29733 0xbda5cdc61506ea) (w 0x2e76154893704ca 0x175a53fca7f05a9 0x261c1c0472f8e5e 0x2e7e1958606930f))) (q (q (w 0x1c6a5d0c10514c5 0x2e6449b471b8e3a 0xdb65ce836c9747 0x41a5d2c3af07c1) (w 0xbca5d3c0110012 0xe8429e4ba980b6 0x14ec2b04bab8b1e 0x2bb623e8aec975b)) (q (w 0x2af25becb7d1151 0x2ebe32c86570b66 0x2ec646f834f1025 0x183417183650cad) (w 0x16145494bb38be2 0xaa4092899a976b 0x24b44c88bae976f 0x17ec2a149918b56)))) (q (q (q (w 0x89c1b886569773 0x111c4a94bbb957a 0x2be02b80ae92a7 0xad20f1c19703c5) (w 0xe4c1e742b58332 0x16f62be85bc879f 0xf321e4c3930791 0xe4c1e543cd8726)) (q (w 0x12361ca848c8797 0x7821d3c391074d 0x65c0f341e1832e 0x7960cb81e483cf) (w 0x6e22cfc57b0b3d 0x65c4b641b9832a 0x36619980d892db 0x162a199c2ff176d))) (q (q (w 0x15cc2c4458b8ae6 0x7360c781cc8b13 0xee21cfc389073d 0x15d42d343b98716) (w 0x16a62ba85a88b4f 0x68a29cc5770a71 0x6340d241a3831a 0x2b961808ae4834b)) (q (w 0x2aba55dc35b1575 0x15ec5224aaf8436 0x2ed62b98bb4948b 0x1a051c0150145) (w 0x19dc003467f8cfe 0x1e33e80068cef 0x33a027c691009d 0x1b9410940cf8d46)))))) (q (q (q (q (q (w 0x1a4637382128cfb 0xfe2109c6eb0425 0x1ce41fc46a38e6e 0x1b9e39f83f88dcb) (w 0x14e21fcc74107f1 0x1dec29c46eb8ef2 0x1cde3d485f88a73 0x17e239cc7ab0bf1)) (q (w 0x1edc30945f98f5a 0x13e3e2804e8c27 0x1cda067c7c5019d 0x1ec439c47378f7a) (w 0x1a7e3ba869e8e73 0x1b2235dc7750d75 0x1c7435046c98e3a 0x19f63d9867c8d43))) (q (q (w 0x19da351c7b30d45 0x1ed434846778f6a 0x1b963da86e48d23 0x1b32353c7af0d4d) (w 0x1ebc36a46cd8f5e 0x1c763d787248dab 0x1a375c7af0dd5 0x1e4c10940078f26)) (q (w 0x1a6e3b3869a8427 0x1c82360c7670d81 0x1d9c39347218ece 0x1c9e3b387648e4b) (w 0x1b9a33fc7670cfd 0x1c3c38646e78ece 0x1b4638786d08e1b 0x1a72355c70f0d55)))) (q (q (q (w 0x100c00d469d8e1e 0xe561ca801a8807 0x6a1c8c3910035 0x230400d470f9062) (w 0xe1e1c3801a8e7f 0x6a1c9c3930035 0xff400d4397872e 0x1026204801a87fb)) (q (w 0x6a3a0c8630035 0x22c400d4765915a 0x1dd6466801a8ecf 0x6a3bcc8c50035) (w 0x225400d477b916a 0x1ea645e801a8f27 0x6a3d5c7f10035 0x21f400d47ad9172))) (q (q (w 0x6600c840a8037 0x102a3d7c8350815 0x54205400f801e 0x102e42787ae802b) (w 0x1c3a06cc19901b1 0x213439f470f8316 0xe1e41983868e7f 0x14e21cbc19b072d)) (q (w 0x64c37545398326 0x1d0641387408dd7 0x1d9a3b2c8390ec9 0x216c3ba4767907a) (w 0x1de642987788eeb 0x1e4a3bdc8410ef5 0x21243d44793905e 0x1eae3f387aa8f53))))) (q (q (q (q (w 0x6a3d6c8450f59 0x2bec17c401b9056 0x1ec61c48bb48f5f 0x28f2051c0090145) (w 0x6843d9c2a30542 0x23223dac2c5057e 0x246c00780150032 0x4a408f83908f6f)) (q (w 0x1f1634087128f7b 0x1fc6094811f1191 0xd82418c1d70ac9 0xb5429f82ab0b22) (w 0x20d60d78b9705b2 0x21362c7846d0bc1 0x213e27f85050029 0x187453f836105a5))) (q (q (w 0xab416a48638bfe 0x2e6417a487d835e 0x21fc1d78886912b 0x12141d88adc915b) (w 0xb52458c4a1094a 0xd2455c48b5835a 0x22f60eb85629173 0x7d2460c53b0b56)) (q (w 0xce41c248c59446 0x120423f8a3a919b 0x2ae622b83e49477 0x52457dcb650931) (w 0xf925dbc0ed176b 0x27ec15f4a339466 0x2b824fdc9d5133a 0x71451e4ae19606)))) (q (q (q (w 0x185432b4b03837e 0x160c2d085d0977b 0x2f060858adc977f 0x2f0e226845307f1) (w 0x7e25e2c0e90291 0x28f25e3c14705be 0xa041c24bc9854a 0x15cc2ba85d09797)) (q (w 0x63c0c681f4979b 0x1b8c35e8bc6979f 0x1b9c3c5858a978f 0x2f4e15382e297a3) (w 0x14545de4bd58216 0x2f6630c863e97af 0x1aa25edc0a102f9 0x109c04e4bdd800e))) (q (q (w 0x2f860e1855697bf 0x1eda214c4290c7d 0xb92286c5130a1a 0x160c2e745138382) (w 0x2f96229852497c7 0x51a5e0c10f1781 0x189c48e4be780f2 0x18925f4c5730af2)) (q (w 0x172c2924beb8af2 0x2fbe308862897db 0x4dc4644bf18686 0xe2424741318262) (w 0x1a8c3a14bf3871a 0x197c51c474388c2 0x2fde1bb8bbc97eb 0x291a5fcc65f1779))))))) (q (q (q (q (q (q (w 0x2fee0cb857d04d2 0xb9a5fec5f50aad 0x2faa5ffc25504a6 0x6340fb4beb8ae6) (w 0x8b43164c01831e 0x301619f8bee9807 0x155a5eecbdd0201 0x3c40a4404b8096)) (q (w 0x13c3594c0780da 0x302621b8552809f 0x195a025c0490095 0x302e30a83770a2a) (w 0x1582606c5ab0bd1 0xdfa607c5ab077e 0x1e41f14c118672 0x30560638bdc9827))) (q (q (w 0x19ea60bc03d0721 0xa40fb467b80ce 0x38c06684929833 0x300e1188c02819b) (w 0x195c32d85ab0ce1 0x5245b881fa9837 0x305e0ca8c16983b 0x26d260fc5b11471)) (q (w 0xe4a610c35b0b2a 0x104449d4c238032 0x24cc0a34c25881e 0x9c413c89fc984f) (w 0x16bc0ed85629853 0x30b632f8c209857 0x6400780150ef5 0x1c2c1b54c2f91ee)))) (q (q (q (w 0xe0c51181f88e17 0x30c62fd865a9447 0x1492619c71b06fd 0x11fc2474a35946a) (w 0xcc438a837e986b 0x30e62708148986f 0x51a61dc6bd180d 0x70c0fb4c3d8d7a)) (q (w 0x28e41358bba987f 0xe0a610cc21177a 0x165431e4c419872 0xf82621c227148e) (w 0x17ec2b14c458732 0x311e33185ab0ca6 0x7fc32985fb0ac1 0x311e3318c470b56))) (q (q (w 0x2eba624c7090f09 0xd3c5104c4b86f2 0x2a5654a837e9443 0x266a626c9a90a3d) (w 0x19744da4c4f8272 0x7e45b8814698a3 0x314e32e8bbc96e3 0x1ddc38d8bc70705)) (q (w 0x196a62ac2810a46 0x11542924c578882 0x6640ca82d098b3 0x31761d484b298b7) (w 0xf046114c5f8212 0x543bc4c238776 0xb8a630c9170032 0xe12631c711128e))))) (q (q (q (q (w 0xd34594c5871652 0x319e15582d698cb 0x15942b0826903c1 0x2d6e1988b5a98d3) (w 0x258a36ec6dd03f1 0x70c5114c6b8386 0x147c4cf849298db 0x31c613585bc98df)) (q (w 0x3142639cbbd1472 0xaa462744298852 0x89c1b8865498eb 0x31de149828d157a) (w 0x31e62d983790ca9 0x181a63bcc770bd1 0xeb46044c7b89be 0x31f65f988ae9813))) (q (q (w 0x16241cf87210f15 0x31fe4b682068e43 0x32061b481c905c1 0x2f04641c1cb05c9) (w 0x32164fe8b1d0cfe 0x22aa643c3d90291 0x32261c5838907ba 0x196c645c5a10aa9)) (q (w 0x3236314860d0bda 0x25e2b080970ac5 0x13ba647c3490c4d 0x272277c4f307fe) (w 0xbe05f80c1005e 0x5aa05fc5bd0ca9 0x14c5c744f38652 0x32462c785ea971f)))) (q (q (q (w 0x324e28f898d0941 0x295264ac59b0c79 0x2a741aa8c978bde 0x326628f876d133a) (w 0x17c134855f03c9 0x1a7634e80989937 0x3276142845d165d 0x327e2d183ad0aa5)) (q (w 0x175c650cb2d0a49 0x29542f78c929947 0x329e5cb8540994b 0x18b2654c44907e9) (w 0x267454e4aa5954a 0x32b64df85589957 0x14fa598cb31124d 0x158a657c5910366))) (q (q (w 0x14fa658c56103fe 0x198c3054cb38a76 0x17b41eb8556996b 0x1d743b586290a36) (w 0x1d6c4a1894d1656 0xebc23e89270eae 0x32de29d853c87af 0x32ee1cc8cb98b06)) (q (w 0x32f64a68b2b0c5a 0x2d7265fc1df159d 0x182a5d4c2a91752 0x16c0f24cc18cd2) (w 0x331629d8cb09987 0x13b2663c9950aad 0x57c0b64cc987f6 0x250c4fc8a509997)))))) (q (q (q (q (q (w 0x33364a184a294a3 0x333e27b84831925 0x161455b894f0c59 0x300e6018384929f) (w 0x7245e44cd1869a 0x2f2617382e317aa 0xb8226ac4d50925 0x128a669c18f0322)) (q (w 0x14ec3034cd58226 0x336614f82be99af 0x204266dc3a30a81 0x2bec0a14cdd976e) (w 0x337e4088afb81da 0x338655b899f17e5 0x1c42671c0eb0285 0x3b424c4ccd999a))) (q (q (w 0x339e4ed82be99cb 0x5f2674c5b30cb1 0x2042675c65904da 0x11dc29a4ced868e) (w 0xef61de856099df 0x6bc16c4cf18b6e 0x16ac3294cf38612 0x33de30a895899eb)) (q (w 0x16c467cc5050cb1 0x33f607c82be99f7 0x6e267fc4591465 0xe2c5f04d01848e) (w 0x142432c4d03871e 0x16c428b86589a0b 0x342636681a29a0f 0x31e2685c71b0709)))) (q (q (q (w 0xde458b4d0d8c2a 0x3392687c66b0c2a 0x23c0ae499f933e 0x15bc6814d118302) (w 0x318e631837e9a07 0x9fc1c14d138692 0x345e2468cd69a2b 0x1cda68cc32906c1)) (q (w 0xe2c58d4d1b853e 0x4dc2594b1b8712 0x347e2c6853e9a3b 0x29cc690c3a70a81) (w 0x26064c08bf29a47 0xf72692c30d0c15 0x115c2b882810e5e 0x33142d085ab1186))) (q (q (w 0x22dc305830f10c2 0xe2c26384c51156 0x17ec04b472f8712 0x34a6165853e9a4f) (w 0x31c63298c710cad 0x34ae1b2809f02f9 0x57266fccdf115d 0x9342cf4d2d8246)) (q (w 0x34c629d85409a5f 0x139a673cce70929 0x2b0a273c4ff0c36 0x185458b4ac3869a) (w 0xa1422d85d69a67 0x34de125859e9a6b 0x2fca69cc0590ac9 0x260466a4d3b933a))))) (q (q (q (q (w 0x12dc459838b071a 0x22bc26287ef1126 0xe2466f4d3d918e 0x224c26387ef0226) (w 0x1cbe39788ba99bf 0x322269fc2810bad 0x115c493856b128a 0x22aa4a2c38d1156)) (q (w 0x34f445b8cdf19c2 0x33844574c89915e 0x33864558d3d116e 0x338464484bb1165) (w 0x18dc01d82d89913 0x150429f8a73074e 0x22ca670c30b035e 0x1cba66fc4bb19be))) (q (q (w 0x337c45589f91a06 0x224c64488c30cc6 0x1cbc3a48c7c8e5f 0x1cbc1b188608e5f) (w 0x1cbe64488c30cc6 0x1e41c48cdd115d 0x337c455872f0fde 0x1af4079814898fb)) (q (w 0x1fbc4578bf30ea6 0x198c4fa4cdd8e5e 0x218466e887b1a07 0x337664488c318fa) (w 0xa54031830b1385 0x25023e8c0750fa2 0x33743e8887b19da 0x22bc5f987530dfa)))) (q (q (q (w 0x1cbc3f78c7d10c2 0x32244618cdf1156 0x197c686472f9126 0x224e32f8c208fa3) (w 0x178a4e1c5571175 0x1cbc46345b58b6a 0x1504680853c8e5f 0x231a610c60117e7)) (q (w 0x75c1044c7d860e 0x33761408d0a9913 0x1cba66fc37705f5 0x2e643d74ced824a) (w 0x1ebe39788bf1066 0x32dc3d782470a81 0x33b439788c7060e 0x197c31d47af8a76))) (q (q (w 0x14f2680c6150b1a 0x180c32b865b0bb6 0x13d41bb899b0bfe 0x1cbc1c6838b093e) (w 0x34f665a88c29a1b 0x26046864d418ad6 0x26640dd85569303 0x230c58d872b13f2)) (q (w 0x22ac4578d411302 0x12fc26388b71166 0x22ec4638307098a 0xe3c1c58ced0f5e) (w 0x75c17b47af8e5e 0x33b614e82be9303 0x230c58d8d3b0e59 0x2c6e45588af196a)))))))) (q (q (q (q (q (q (q (w 0x131c58d84c5116d 0x15c464488609637 0xf429f85db1186 0x343629d872f006a) (w 0xbe4157826b044d 0x20cc0eb81ab05ee 0x34f245fc72f117e 0x14fc45f88610ae2)) (q (w 0x34343de83a7084a 0x22ec662853b0c16 0x131c45b88ab1a82 0x1cbc4198b1b098a) (w 0x40c16a47af8f5e 0x1ebc46347bd835e 0x20ce2d087608f5f 0x1eba45fc505183d))) (q (q (w 0x297a3d7c72f18fa 0x82258dc2fd035e 0x14ec6074c1f811a 0x31f61a4837e981f) (w 0xb92686c0f312ad 0x643b34d3b92ba 0x34f64748015001e 0xb941b380c71479)) (q (w 0xb4251ec2e11902 0x159a6a0c1af0556 0xf40dc4d438b56 0x14fc29e82431a8b) (w 0x16344e0863b0bf6 0x14ec4184d478cd2 0x327e2b58c9e9a93 0x352e07380fb0d05)))) (q (q (q (w 0x3c00a80190f55 0xcbc0b54d4d8ffe 0x35465cc87609a9f 0x251c089895d05c5) (w 0xc9c113495d9286 0x354e31f863b0496 0x318648b800f18c1 0x80a6aac12505f1)) (q (w 0xafa01cc0390062 0x353c0bb47b38f66 0x45c28981a29a9f 0x27f458e867f0d9a) (w 0x356611a862c9aaf 0x356e13684470b79 0x27541a98d590579 0x10c41dc4d59929a))) (q (q (w 0x4f433284ca8863 0x3e44034d5d8936 0x22c43e870e9abf 0x13144214d618106) (w 0x35961428a2e9ac7 0x1c3a6b3c34f14a9 0x291c57282d301a2 0x2d745d482f3039e)) (q (w 0xc04154884b0316 0x47c5d0870e9ad3 0x27aa5d0c2a90252 0xdcc52382d10366) (w 0xc04154884b0316 0xce4140868893d7 0x374068870f15ca 0x35a441281091752))))) (q (q (q (q (w 0x2e843f28cc110a2 0x2e8618089eb16ba 0x2e84531812f0e1d 0x27ac5ae82a91752) (w 0x30dc0a1470f8602 0xe611e803893d7 0x2e864ce894d15b5 0x20ec1a781430d6a)) (q (w 0x1c3c42c80dd100e 0x2c642ab4c378212 0x35a633286fe9633 0x269c3168b77179d) (w 0x1c5438c894d1492 0x209414083850e26 0x1bfc33188511636 0xb4c19c8d691086))) (q (q (w 0x216418082a9186e 0xc4106470f8e1e 0x1c3c154899a96ef 0x9fc620470f8602) (w 0xebc2ab4c3780e6 0x1f92620c193031e 0x1c3e42a870f0666 0x8226b4c13b1395)) (q (w 0x2cf26b5c1ad0062 0x61c0604b3d83b6 0x1cc0a44d6d88ee 0x35c61408bce9adf) (w 0xb526b9c58d1965 0x131442a4d758c0a 0x35e633588549aef 0x14f427581b7074d)))) (q (q (q (w 0x14ec4e0858d0a7e 0x15bc2b8884710a2 0x182c1858825106e 0x215426088551af2) (w 0x35f626088549af7 0x15c44238d7310a1 0xb2c6be88370ade 0x182c18588251af6)) (q (w 0x20ea6bdc8551af2 0x1b8435d8807161a 0x35ec0c6818f03ee 0x1f94305830b104a) (w 0x2c3642a8d791aee 0x2c3403c84c1106d 0x1f94305830b104a 0x2c3642a8d791aee))) (q (q (w 0x12826bbc11305c9 0x3b44034ab5956a 0x1c1c35d81431076 0x63c6bcc11305ca) (w 0x182c18687e50322 0x20fa6bdc70f105a 0x20ca6bdcd7b0976 0x27e4669855506ca)) (q (w 0x1e40fb86d9128e 0x211c6bd88370ade 0x1f940c9818d031e 0x27d4412860b061a) (w 0x2d7a419c70f105a 0x16e45dd8d7b8366 0x20fc29d8cc50a2a 0x2c34421884b0316)))))) (q (q (q (q (q (w 0xc343f28d791066 0x20b40c8818f0c16 0x16ac3b0418b8e1e 0x62e0c588549067) (w 0x2152586c1af1729 0x2adc41b4b958cba 0xe0c3568cd29af3 0x35f626387e48d5b)) (q (w 0x175a0c5cb950315 0x115c1408bcf1496 0x13d432c4a4b8ae2 0x155428f83650b42) (w 0x251c4fc89a719a6 0x1e460086d90dc2 0x63c30484bb106e 0x2094387882d0326))) (q (q (w 0x1f9425b88430616 0x12ec41b4b95861a 0x20945ca856f1803 0x1e942eb4b958616) (w 0x115c2b886ad178e 0x1e42d588510502 0x331425d85a1106e 0x12dc4218b95108e)) (q (w 0xc2c18688250fca 0x3002356c70f105a 0x1b8c3d285d708ae 0x32d44288281179e) (w 0x160c6594b958d5a 0x1e7c2aa85cf108e 0x2adc3b5877113f2 0x6bc25d883708ae)))) (q (q (q (w 0x2142600c193031e 0x20946008d7f996a 0xe9a5cac6ad172a 0x150401a8c01884a) (w 0x6bc29d86850a7e 0x15c42b58825108e 0x198c25d8851106e 0x1ab40c5884b0c16)) (q (w 0x12ca5cacb951b03 0xea46c1c65b0bfa 0xd9408485570a2a 0x331466982e5108e) (w 0x1ddc3b5870913f2 0x63c25d8837156e 0x1c3c41681930322 0x35fc5ca85a11b02))) (q (q (w 0x1ab625b88430d5a 0x1f925cac6650c15 0x182c26084c51aba 0x1cda6aec6ad107e) (w 0x36060c9819108fa 0xa0442385ab10a1 0x18340f983af0ca6 0x360427a807919aa)) (q (w 0x20ec49c883708fa 0x20940c686650982 0x1c145b787010616 0x44c1728707150e) (w 0x1ab441f830d0fca 0x63c387882d1aba 0xe646534a878322 0x3576249848f01ba))))) (q (q (q (q (w 0x35de0c8818f1aed 0x35dc3f284c71af1 0x1d4c4ce87090eda 0x1c3c416847d1aba) (w 0x2a1c42186ad107e 0x1a126aec1af0616 0x374031860b172e 0x1c1c35d8143028e)) (q (w 0xc2c0c5884b1aee 0x1ab441f8113035e 0x20ea6c2c70f105a 0x131c41b4d5d9aba) (w 0x175c3f284571b0f 0x1b8c4a387a51aee 0x20b41408d710db2 0x210c6ae88250e1e))) (q (q (w 0x3626356883f150e 0x35dc6208d870fc9 0x35c436c894713f2 0x3574412870f105a) (w 0x211a6aec6ad107e 0x36242d08d5d198a 0x35f26aeca871086 0x20ec6c087011aee)) (q (w 0x1ab441f870f105a 0x1f940aa8d609b03 0x27d46c2853b0d0a 0x15ac41288470616) (w 0x35740c5884b0ae2 0xe640318ca88317 0xea424781470a4a 0x24ac4ce86bb134e)))) (q (q (q (w 0x44c6bb87010e0e 0x35f4425c191031e 0x20dc6c0883b0bde 0x20fc387882d0316) (w 0x62e54388430d5a 0x1f9441d847d1095 0x20fc387882d098e 0x212e54388430d5a)) (q (w 0x2a1e186818b1afd 0x51c03c8d031049 0x44c6bb87070d76 0x212c41b8a870fca) (w 0x1ab441f818b10a2 0x34420c5c70f105a 0x62c42a46ad8612 0x17f462e855a8317))) (q (q (w 0x63c32c86570b42 0x116429241938326 0x15042128a448e1f 0x11041e5484b8a7e) (w 0x173a62ec563150f 0x16ac04b4ca98b42 0x64455088069abb 0x201e41d818b1052)) (q (w 0x6340c88d5f0581 0x35da6afc18b1052 0x20a40c689bd132e 0x19b44ac49978316) (w 0x35de32f8b849ac3 0x334c5e7837b0579 0x1e1438486e30dfa 0x6340c8856f1882))))))) (q (q (q (q (q (q (w 0x292a5e7c18b1052 0x20cc32a88510b42 0x35c2525ccd306ca 0xce45c288510ae2) (w 0x1c144ea8b6f057a 0x6340c88a4b0e02 0x211c6b1818b1052 0x265c3f28855179e)) (q (w 0x361c40388590c2a 0x20944cb87e510aa 0x265c3f28855061e 0x182a0c6c8550c16) (w 0x27bc2494191860a 0x1f940798b730df6 0x20b423e860b060e 0x62c4148855031a))) (q (q (w 0x201c42c88550cba 0x1bf43c2418d9076 0x21661cc8cb6900f 0x211c53b83650325) (w 0x50c0848515188e 0x1bec4a389f90d76 0x3cc5b9882d0de6 0x12fc30587e5060a)) (q (w 0x63c25b88430cc6 0x63441f818b1052 0x20dc0798aee831f 0x20fc25f84bb0fca) (w 0x1aec0c58829031a 0x63e0c788250df6 0x63c5b984bf0fc9 0x62c414818d107e)))) (q (q (q (w 0x35e4421418b9076 0x63441f84b70976 0x1bec4d3818b10a2 0x62c6af883a8317) (w 0xf601e83a68317 0x6362c9846d0bd5 0x1fba0c5c18b10a9 0xe3c375418f8f5e)) (q (w 0x11b61c785388327 0x2ea229cc42d1a5d 0x197c41946eb8602 0x1ef618487bc8f5f) (w 0x10a23f2c61510c5 0x15cc5e844298c2a 0x209613e8c648fdf 0x10a23dec2ad0f79))) (q (q (w 0x21446444298cba 0x62c339482990ea 0x20b63308a388ce7 0x17aa419c66719dd) (w 0x20ee2ca88378526 0x124c41fc9db0589 0x1782421c63d0672 0x1094321484787e2)) (q (w 0x251c4a18d3a90a3 0x5144ad8cd490ab 0x218e0898079075e 0x14fc4cbc4230079) (w 0x2dce1bb86569497 0x2ea60a1895b1271 0x12b62f885f70959 0x824106825f166d))))) (q (q (q (q (w 0x154a59bc1af1a82 0x44c0a24553875e 0x2f4630a8606979f 0x822620c10d0941) (w 0x13ea632c08303aa 0x128a27dc6e50ec6 0x121c2594763875e 0x33be339848e99a7)) (q (w 0x34be08a82a705c9 0x25344ce8af7091d 0x34ee12c85a895ef 0x62c33a86a501f9) (w 0x357e11581a481fb 0x181a6b1c6cb0349 0x16e432d4d718c8a 0x48c08e87ac9af3))) (q (q (w 0x117422c88da9afb 0x146c4c689389aff 0x45408b80fc931b 0x9642eb4d818226) (w 0xd34314425384a6 0xb84024811a84b3 0x1ca41dc411b85c6 0x361e3308bf69b0b)) (q (w 0x2c0a3dac18b0f69 0x62c33a4b038316 0x1e0c580068ceb 0x28ea33bc18b0ced) (w 0x62c3414a3b8316 0x2b760c58adc8d07 0x27f233fc18b0cfd 0x62c37749fd8316)))) (q (q (q (w 0x2c760c58b1c8ddf 0x1a4233ec18b0cf9 0x62c10946918316 0x22c60c588b08427) (w 0x30a24e3c18b138d 0x62c5ee4c298316 0x30560c58c1497bb 0x32125e0c18b1781)) (q (w 0x62c5e44c858316 0x28f60c58a3c9793 0x352a3d9c18b0f65 0x62c6ab4d4b8316) (w 0x238425f87f48317 0x23bc33488ea9aaf 0x362e33481909b13 0x1b5e33f86d70399))) (q (q (w 0x155a6c6c67f13f9 0x3cc5594d8f8766 0x364e26388d49b23 0x1a5a45ec53b1179) (w 0x1b3a03fc07f0cea 0x22a26cac1a30cfe 0x115c2eb4d9796a6 0x366e27b8c6e9b33)) (q (w 0x3b46cec1131751 0x3c00a87ac9b3f 0x17826d0c9030032 0xfe26d1c59308d2) (w 0xd9c6144da58d06 0xf726d3c37f070a 0x15526d4c44b0756 0x1c244fc82e50bea)))))) (q (q (q (q (q (w 0x36b62c685ea9b57 0x13b2428c42310a1 0x36be31e86430c2e 0x36c610580330409) (w 0x20526d9c5ff0c75 0x36de0798db581d6 0x2e72583c197160d 0x13940b54db985fe)) (q (w 0xa46ca4dbb81b6 0x15126cac2bd057e 0x19dc08c4dbd836a 0x85410f835c8233) (w 0x1c2e109870a9b7f 0x15926e0c2fd1601 0x3f26e1c1d9078e 0x13dc59340c7818e))) (q (q (w 0x73c5454dc589f2 0xc14545c2f905ea 0x41417f8a629b8f 0x372e5cc865a9b93) (w 0x36926e6c34719f9 0x44c1714dcf8736 0x160431e4dd1853e 0xf429f4dd38af6)) (q (w 0x15fc2bd84010a7a 0x15602a83ca8803 0x15f42b1805f0ac1 0x1c741dc4dd58afe) (w 0x64c5934dd7964e 0x2c9e0e18a768327 0x7d26ecc3a70a89 0x376e2bf857b143a)))) (q (q (q (w 0x5126eec0f30289 0x161c4e34ddf8d7a 0x378e2fa85529bc3 0x330e1798cc305e9) (w 0xf726f2c995124d 0x44c42a4de7875e 0x36163418d8490ab 0x37a617285f719a9)) (q (w 0x351629f8d450a79 0x37ae2bf857b0436 0x29626f6c1150941 0x37be008805d00b2) (w 0x4402d805714b1 0x15fc2bd8a789be3 0x12dc26083ca94f3 0x35561818d549be7))) (q (q (w 0xd726faca791115 0x86c628865d13ea 0x1d32112c57b044a 0xd241be8719134e) (w 0x1954329888b06ca 0x9bc2be858113ea 0x37d26fbc225123e 0x2bac6fa4df98692)) (q (w 0x246c112891f11d2 0x115c26388d89beb 0x1c6c6fc838491b3 0x236413785250eee) (w 0x198c48b8df50ffe 0x246c112891f1bee 0x19942848652844b 0x15f42c082251206))))) (q (q (q (w 0x1e451142259236 0xd9408482fa91b3 0x11dc33385e09447 0x2cc223bc57b0afa) (w 0x45c3d04b31875e 0x11244e947a1876e 0x194c2f0836509ea 0x240c48d86630caa)) (q (w 0x89414b829908ee 0x8842be85810436 0x189210dc26f0af6 0xddc58b42258c1e) (w 0x274e5fe82e088ef 0x7ea5fec70913f2 0x27e45984df580f2 0x1bbc3cb4b319286))) (q (q (w 0x37e602f83cc9bef 0xe126fdc5a5138d 0xc146f542b98572 0x2a8c4814deb8dfe) (w 0x195427a852706ca 0x374c19c857d16a6 0x374e2c0857b0c76 0x37562b18dd503c1)) (w 0x6e9cdd3123d 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,1805979735667294212),(7,1053962173398220933),(10,1053962173398220935),(12,1053962173398220947),(13,810728206269186100),(23,62871669684270893737582734),(28,57128534157826009028796549),(30,112163609419941),(37,13208337187768711176199),(39,84929621543246900267909127),(42,963883583378350217),(63,178283314408939000453610389508),(75,136905171460322),(81,4746623651983288989274405549965447),(87,113260906021007),(95,77380476908363490189099182),(99,163423802254450953630540414980),(102,1531270604228059155),(103,124824616366432827151122451),(108,100067639189659),(126,163423802254450952530827460612),(140,19949268380100378662846468),(141,767606847874518221259964350482),(152,136353871487108),(160,3136315801445440061448),(197,3456759799952514301659015063176339587286056964),(198,9445872508951267483824),(199,548888),(200,140754199961769),(201,32040297801484556246286402),(209,1315075283132653572),(210,1315079681447600132),(220,810742502202318980),(230,10847144907794660253702),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981531652230),(254,1121519466946756632),(255,1121523314164293729),(265,1806001728584532012),(269,1925297),(274,208915598770267),(287,124258572869796),(290,9298019301845659697300),(296,1927609364018274324),(297,13577312602188096593959),(300,208915598884909),(346,837769598330101906),(348,1441181021038223381),(349,18135842874291025357209612),(372,2109625640725028670359478737354774),(402,155039394127890),(408,3449113),(409,12282405017),(410,124258908332187),(431,16912982196),(433,140754199847065),(438,70728949673533180319285396),(451,80273342496835),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,1459208065542299652),(467,112163609419908),(476,12027736546106405347334),(478,1071983720075485385),(484,1035945575865450695),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(491,2535556245424471096730552237522982),(502,1121500773102272665),(508,15053020595190753755202),(510,923326993851793540),(512,1925320),(513,932334193106534532),(515,8264704347757563273269),(516,986377388634980484),(517,119860593524899),(532,139104932700348),(536,12027736547755672788998),(566,27381252195),(571,140754267414711),(582,119861130453138),(584,1531271707766587412),(587,25692699239116720285319180),(598,562996686692442132),(618,1531276106215890964),(621,6789203543431737425944),(624,2629913),(627,1013430877135978650),(631,16913268957),(633,119859452272786),(637,32040076422541273222185026),(646,136354408882380),(649,11437229051169969717255),(654,188572754493520),(656,235851754487888),(668,138554573168781),(681,108202919607636519910301769),(686,34154847844943360432480276),(708,1639371844329504812),(709,1639378441399271468),(719,1135039063399170220),(723,1648379043718479918),(724,1648378493358686254),(730,9445818463005751771311),(734,1080995317645164718),(764,1927607717301207090),(777,1783493630414766138),(791,10920981438528873611272),(803,1040454673118060696),(825,22972247214609227875139588),(826,1751936540138848260),(827,1769950938648330244),(828,186930197864530),(829,1261038134985170951),(830,1751958533056086060),(831,1823994134176776196),(832,1878069768117198868),(833,1842008532686258180),(834,636377351706853698213279768712),(835,4612122911575734919188),(836,270242367599198228),(837,1400667318371532822),(838,562984041973194790),(839,11843318661460032880688),(840,1769972931565568044),(841,1261037034399662085),(842,382851049981132820),(845,3318029),(846,15089778950056423038980),(847,3514641),(848,3547409),(849,14352044320389790793794),(851,3252501),(853,3350805),(854,6678482547142590365841),(856,3350807),(859,1265544484197122068),(861,3514649),(862,3547417),(864,3318043),(865,3416349),(866,235303877951548),(867,3514653),(868,3547421),(870,3252517),(872,3350821),(874,3252519),(875,252559716987521837668862312452),(878,13023869716791220813832),(879,163279154610184),(881,3547433),(882,14499618272979467206722),(883,14942340130748496445506),(884,1265540635704983572),(885,1121500773102297223),(886,11364329324686472552473),(887,1842030525603495980),(890,3579091736498750930966),(891,1391681010038964244),(894,3547445),(895,140754199961781),(897,3449143),(900,3547447),(901,3910993502292410744876),(902,3350847),(903,193520556646417),(909,3547457),(910,3252551),(912,33853944681730844303654916),(914,3318087),(915,3318111),(919,1491011),(920,180875367694404),(921,12138426031493557567526),(923,1878068121400131634),(924,1896082519909613618),(925,680090278480257044),(926,10441334576763365851202),(927,80273342496875),(928,756685010740740136),(929,2271892346101135253292025345753104),(933,187468410421256),(934,23624147041),(936,3579091736499086557254),(938,2810153),(940,3449175),(942,3481959),(944,140754468847806),(945,12618036865013211799574),(946,900800198816596040),(947,80273342496852),(953,89464679944432381115809817),(954,1134987379439861884),(956,1080944183911415920),(957,963850593599782998),(958,15237506058024618049606),(960,127008760193063),(969,819735405523927094),(975,3481969),(976,886468435123296013547863326727),(979,1860053722890649650),(980,1035908187637710950),(981,684627416702812184),(982,1008886589873487968),(983,139104396042430),(984,309519165997544756919897989124),(985,51177427936563469212387987540404125700),(986,51177427936563469212387987541813526534),(987,136354073264332),(989,180871340670984),(990,99517144965267),(994,1445724203889631252),(1000,16980517039),(1006,137454927200439),(1010,138001058799764),(1015,37480722203628425615786028),(1016,1116993323170717828),(1027,2941237),(1042,8389533741),(1044,9150490364358582894632),(1046,139104194666718),(1048,1040455772025577641),(1049,8892344075504718184593),(1050,9298244481827028148372),(1051,9445818463005818855569),(1053,9445872508950126370961),(1055,1535760461839237140),(1057,5192923331761277002917761473871892),(1059,9445818464107209760965),(1061,76171182090791700789493896),(1062,1153054011731747021),(1063,1053966022829768839),(1064,1153060606586691772),(1066,15237433991081509568537),(1068,15839584325),(1073,255041945254959775914255392788),(1086,828761848581095571),(1097,9335137997464989507746),(1098,70728949673531531723030678),(1110,8486403092793753395252),(1112,983027757818548728225922727940),(1114,6789217068525546537093),(1116,12080619581),(1118,130857387352233),(1119,1153060609002840271),(1120,132506654793897),(1122,11843278096073809510436),(1124,136349240836228),(1126,21476384816),(1132,31434764813864688064708633),(1171,12618036868861838114889),(1172,12618036870511105556559),(1173,26297162157928486757777430),(1174,15973728443),(1175,16643498037),(1176,1396146124611698710),(1177,2892057),(1178,436900842579329032),(1179,855785096552554646),(1180,1540282755446382614),(1181,14021056788619290386500),(1182,1265563178176659478),(1183,3468379737509561810952),(1184,11363577188362450542617),(1185,3383639),(1186,60450460408816211336028227),(1187,3383607),(1188,2547993),(1189,2287643992258225815572),(1190,3416445),(1191,4612194978516762697788),(1192,1441214007326769169),(1193,131401304367238),(1194,130857387319462),(1195,1261055728110739476),(1196,1153060609606951132),(1197,2810137),(1198,15237433991081979469849),(1199,139104932954332),(1200,186922815889428),(1201,279253416688271382),(1202,84122774044756),(1203,37783433377478385121165392),(1204,11363464594523139842073),(1205,1387154318519672857),(1206,1035932930072174726),(1207,1062970470419103796),(1208,130300450308180),(1209,10268344392),(1210,5637734424),(1211,10268442696),(1212,136354542592072),(1213,1121506818335178776),(1214,6443040792),(1215,2892061),(1216,8523224525002509721750),(1217,1544781406935744532),(1218,3468379745758919294996),(1219,187470893776944),(1220,32040039506532928642973762),(1221,139103322210492),(1222,3579091736499086557206),(1223,101716973527080),(1224,77380144839949116482355362),(1225,3121461),(1226,2941271),(1227,121509458256037),(1228,101167352037526),(1229,101167352135830),(1230,3416405),(1231,1589817402269605913),(1232,29319919505400517077008404),(1233,139104396001476),(1234,1040455773166575782),(1235,3514721),(1236,2892097),(1237,176478126587984),(1238,279256165802983460),(1239,3449173),(1240,20737433680),(1241,101715093651496),(1242,140754468831420),(1243,110512999440436),(1244,98966314745908),(1245,1860020734655873062),(1246,11363577185613537116185),(1247,3023207),(1248,1153060609002799292),(1249,108207346826211459544408102),(1250,226505905651792),(1251,262470492037476332793191841836),(1252,1085498914319466658),(1253,6789226075724801294471),(1254,7933005284632488460420),(1255,21476401200),(1256,846777897297813652),(1257,886458763716739087169086742566),(1258,3416373),(1259,101716168220726),(1260,562997787881807901),(1261,2793781),(1262,1535756613347213332),(1263,25692699239112873404039188),(1264,13490135126),(1265,10268360776),(1266,99135754491495030840434705),(1267,3579060210201847570461),(1268,7010591510958125162646),(1269,279256163923705876),(1270,436895898468384788),(1271,3514709),(1272,1391659019605147668),(1273,16980582584),(1274,140754199945385),(1275,101166412488840),(1276,3383655),(1277,15384967400829514850324),(1278,1819512527466643500),(1279,9445818463005818855593),(1280,9445872508950126370985),(1281,101166009729078),(1282,20871364668),(1283,15167824005),(1284,4612235486722340921369),(1285,169882936098876),(1286,4612235490570833002516),(1287,129757540491469),(1288,1445688469291941908),(1289,14020543399703388045372),(1290,194065480187912),(1291,8855455092055700259016),(1292,1121498017678393368),(1293,1121498015665127448),(1294,15839543333),(1295,3121473),(1296,68727664525341),(1297,824256599484260375),(1298,27917778992),(1299,21542740048),(1300,1017933926403367090),(1301,13208364209916567248966),(1302,1387154318989631508),(1303,175930249445405),(1304,3449161),(1305,3837359660480806289416),(1306,3837359660480806305800),(1307,31435650401713008532832264),(1308,140754468847838),(1309,262468981064678267941168398340),(1310,421967749342159458715783104809592705564676),(1311,27918082142),(1312,176473294159880),(1313,9298240005718211657924),(1314,76171182140342292813521032),(1315,9335106447525834768546),(1316,3449129),(1317,1062973771706073285),(1318,53331683164208),(1319,130856783429811),(1320,124825649627337670324174870),(1321,229256563998780),(1322,563017030140936252),(1323,563017030140821564),(1324,67103426624814250410000526),(1325,1860016886029533206),(1326,1387141674270367780),(1327,828762948898160788),(1328,3579091735399373381661),(1329,828761849185075333),(1330,27918082128),(1331,2793801),(1332,123158725328983),(1333,109961364119639),(1334,83569393983561),(1335,124256693624996),(1336,139103389196484),(1337,139103389196452),(1338,1139534964633067667),(1339,1396149973036736550),(1340,15772065961),(1341,1531271707766267929),(1342,188571949088788),(1343,828761849185280148),(1344,83571272818712),(1345,1126024165750956215),(1346,1540278906014556182),(1347,1076477972109123718),(1348,16912982191),(1349,579413369151215735964855189654),(1350,27649646686),(1351,15168282788),(1352,1265559329550417942),(1353,262470492037476336092465086468),(1354,563017030878871612),(1355,436900846740586566),(1356,436900846740611142),(1357,1139534965237235890),(1358,1531270608053510173),(1359,154487088627732),(1360,562996686222671901),(1361,53332622688316),(1362,563009333559427132),(1363,382851051860394013),(1364,1153054011731607725),(1365,1540282755446382662),(1366,257513593650417505646485487624),(1367,77380144857956366622785709),(1368,3210116313280386670617),(1369,279256165802983444),(1370,28412966863738020437475350),(1371,193521630584905),(1372,99136086640987943144554504),(1373,9445872477612233072813),(1374,138000387637410),(1375,34155733495849772466618390),(1376,28412966809694825110355993),(1377,1711436586065731629),(1378,3514697),(1379,2695465),(1380,257515709381291302889053274120),(1381,34155733401264832295256072),(1382,7674638264415596716168),(1383,15503769766),(1384,98961750958101),(1385,27918999649),(1386,12581147876616525348872),(1387,8338666980383270805524),(1388,186925231808532),(1389,14021056788617746677780),(1390,1787965337157812228),(1391,1396220891536605206),(1392,562996686692458516),(1393,228700096462856),(1394,1121499673590669445),(1395,15839297573),(1396,13154230309),(1397,68725181423641),(1398,423386199433068564),(1399,1261048030589820948),(1400,14021056828202850025557),(1401,1261030437330010129),(1402,1017933926738911410),(1403,15385147574503101579341),(1404,277331515939624790701357154348),(1405,382843353668198422),(1406,819701865049694229),(1407,186926976639044),(1408,846777897297813668),(1409,2150190453584585897409895756611588),(1410,900799093062967305),(1411,8634116660276118233255),(1412,34155733401264832295149588),(1413,99136086609449551411879961),(1414,1062952878501961897),(1415,208923115102330),(1416,896317493198864519),(1417,1121496924677243028),(1418,6641584539998018142233),(1419,140754267414718),(1420,257522661627167870579594543126),(1421,100617462030484),(1422,1783483730447679532),(1423,93700975464149376611794982),(1424,272378244514514778272773226518),(1425,229253879316548),(1426,99135754459968184181399577),(1427,11437445230550093045801),(1428,563012079855206445),(1429,1878069769795043388),(1430,3023201),(1431,4169450606599229538352),(1432,124825428261900238379884582),(1433,137454926159935),(1434,141303955292272),(1435,579412764688296919801275752584),(1436,9335174030111373131952),(1437,124258572673188),(1438,130857387352239),(1439,109955995115573),(1440,2531609),(1441,169876224376840),(1442,9445818464106471563440),(1443,15827774833589406449732),(1444,3800421139085892173844),(1445,27649646672),(1446,11363577184513824161817),(1447,1080925488924532757),(1448,3481929),(1449,139104932970718),(1450,436893145997934600),(1451,1481731012152557588),(1452,1121499673590669476),(1453,18858098736),(1454,1121500773102297238),(1455,139103388934308),(1456,12544803873803939233812),(1457,2287643984011888607240),(1458,2793753),(1459,124257968619629),(1460,1134975281522745365),(1461,229253879316500),(1462,2810165),(1463,3481897),(1464,31433842382079911780335624),(1465,140754267390135),(1466,3210116313280386637844),(1467,6789194545579271823493),(1468,15973703870),(1469,136901480063126),(1470,138550679412790),(1471,117653516034101),(1472,7637848367305944383630),(1473,4612235510914549719069),(1474,1153060609606951100),(1475,53331683147824),(1476,8855401035659521876039),(1477,175925887311889),(1478,186926976639058),(1479,127008760733831),(1480,140753462124734),(1481,1022420481855627428),(1482,16711950520),(1483,1022418282630906004),(1484,1053947328447479970),(1485,9445872477612367298735),(1486,828762948898250902),(1487,1017928977191755954),(1488,1878069769794977812),(1489,70728949673533180990472342),(1490,99135754595085519187116040),(1491,10201768071),(1492,3468379745755899019284),(1493,132506319429833),(1494,15973802182),(1495,9445818455308029493410),(1496,138551887462461),(1497,11438134369258574372886),(1498,382843353399721992),(1499,382843353668198408),(1500,138004548583588),(1501,9445786930109564158114),(1502,140754468716734),(1503,13577880128860883583024),(1504,14647012062339038109700),(1505,123314603042287727034376258),(1506,1261023840260128773),(1507,1072087508416986776079123554312),(1508,421967749342159460831587756568784098344964),(1509,175929444237353),(1510,1657386792460812336),(1511,10330568524683177787400),(1512,139103389237426),(1513,1396149973036482579),(1514,1396149973036507155),(1515,140754468659390),(1516,1153060607593251003),(1517,8191210140627239051399),(1518,207993875794555023565875363844),(1519,108313439215748),(1520,108202698242201285109932073),(1521,13577871053491706593360),(1522,193521630584909),(1523,1261048030589820950),(1524,208924121587772),(1525,25502392427),(1526,1585329198557044785),(1527,208915598377019),(1528,208915598368797),(1529,1017921280006226052),(1530,139104396099806),(1531,140754468716727),(1532,139104395968702),(1533,1139542110049312935),(1534,1072180899449401205105204060198),(1535,1396146124343336982),(1536,130305551278212),(1537,1711543788650332205),(1538,25502392379),(1539,1261054627659587589),(1540,108202698242201286787850313),(1541,140754468659383),(1542,1153054011261845680),(1543,132506655056073),(1544,21476384830),(1545,99135754491495030974652441),(1546,207993875794555024665588318212),(1547,108312969494662),(1548,89464347758918367367462917),(1549,76171551124778208997392574),(1550,31433842382078812268691464),(1551,7416419872882549883013),(1552,950367285595668612),(1553,579421832775745762476176982148),(1554,14021056788617746849869),(1555,194065480204296),(1556,1819512527466668073),(1557,1085494518957400239),(1558,139104395632813),(1559,981902380337037398),(1560,130857119236286),(1561,29058646076),(1562,186923084324932),(1563,279245718563225617),(1564,176473294143496),(1565,1950105370647273477),(1566,238045945315336),(1567,89464348038150891455676424),(1568,12617996332616565071891),(1569,5192923331761462141452026243301538),(1570,12101951378659562012680),(1571,1121528813870366817),(1572,2941239),(1573,9445818455307022860450),(1574,21542740062),(1575,118209849516210),(1576,139104932954300),(1577,139104932839614),(1578,2292169806060729590862042806558728),(1579,1126021966526472382),(1580,193520556679185),(1581,103366442524835),(1582,69823804974946436332699782),(1583,999917328869679127),(1584,1080983771162443888),(1585,279256165937201174),(1586,6789226070776663449735),(1587,846779546430898324),(1588,8523413684433464918150),(1589,3800308532600855928854),(1590,31435871618512959398289416),(1591,436900846606368788),(1592,9445858997602965242062),(1593,9445872508401847353550),(1594,118209849516213),(1595,77380144857965163319672977),(1596,140754267545775),(1597,1126024166489415858),(1598,175930249560117),(1599,569510151105249558723380183174),(1600,1396172513025081391),(1601,11437445226701466550279),(1602,3456759802610970293228846808983953707041439748),(1603,10330541512983971045396),(1604,8523224525001905701000),(1605,13208945174268498165798),(1606,7708202081558156407743847026098214),(1607,1711436586065690677),(1608,1153054009718317232),(1609,436900846740586518),(1610,1153060609606516909),(1611,563003286044172348),(1612,4612122919273994035229),(1613,131404995559591),(1614,508966138500882449),(1615,13208377720165357969481),(1616,24763965520),(1617,4169459613798484279344),(1618,4612122919274128310294),(1619,882806694182420628),(1620,13577880060690827116624),(1621,1878047779361038365),(1622,13614192579538177277990),(1623,132506319233197),(1624,1121527164602957921),(1625,15839584420),(1626,16712081592),(1627,15839584452),(1628,15503753325),(1629,15503040581),(1630,1878128046595809340),(1631,127006882062471),(1632,139104932995256),(1633,69520245219352135872135336),(1634,136905171460193),(1635,12654934865557425012774),(1636,123160135155919),(1637,1279107510351142932),(1638,1445703314645237782),(1639,53332421566486),(1640,208928685137965),(1641,999919528229519510),(1642,12617964804669589348377),(1643,137454457340082),(1644,1387141674270367764),(1645,124258304163973),(1646,238051851206697),(1647,100617260679318),(1648,77682819084261786960437417),(1649,1261037034668236822),(1650,1531270607113789465),(1651,25692699239116721896177684),(1652,1153054010657718447),(1653,9445732869321916678294),(1654,1387207095547764756),(1655,6896229739834029990283358484086788),(1656,127008761307337),(1657,846776247090618516),(1658,1153058959735447774),(1659,140754468872412),(1660,1153052361591742654),(1661,1153054010859184318),(1662,11363577188362316300317),(1663,3837359656632179630088),(1664,16980517084),(1665,136905372377257),(1666,140753462108350),(1667,140753663287486),(1668,1787953244006555652),(1669,29058629680),(1670,10330568541177865740313),(1671,139104932864175),(1672,6789163011584847675537),(1673,4611965271844411818006),(1674,175926021529617),(1675,9224412488229828575378),(1676,138551150084251),(1677,15385134050509878386741),(1678,999917328870719623),(1679,139104396001444),(1680,1017925679394881668),(1681,1139534963961790596),(1682,140754199945369),(1683,138005421342951),(1684,1062973769558466741),(1685,999887088273317903),(1686,6789122479188067025031),(1687,1396163716931960851),(1688,15503753380),(1689,140754468741310),(1690,13577312605488242302993),(1691,1135039063399170237),(1692,1040455769877766279),(1693,1648378493358686247),(1694,119860593524820),(1695,13577312605488242360361),(1696,846779546632364201),(1697,132506654916774),(1698,1062973768954380456),(1699,9335174030110164943016),(1700,127006882062505),(1701,15089819494550180372486),(1702,981897982155882520),(1703,67103426629303556386209934),(1704,77380587579822930671272098),(1705,633901773896631326170330546338),(1706,855784545857093785),(1707,136894969708568),(1708,1878069767647412269),(1709,131957436235919),(1710,136905372786914),(1711,1315079681783144452),(1712,1139548160853287132),(1713,1747425245675167748),(1714,1441220607818833937),(1715,563017030140936221),(1716,7932928714643804070023),(1717,6789217063577542893701),(1718,72846082459332233862955144),(1719,1261030437329993745),(1720,1157556511042060466),(1721,139104396042404),(1722,950360688592978068),(1723,139105000104124),(1724,1126026915335356591),(1725,139103388999853),(1726,1008890439305035872),(1727,1080973868241920017),(1728,215421516141055859897210675204),(1729,8781650096413811916950),(1730,252563344724350999821138575364),(1731,139103322226871),(1732,1157562001754292308),(1733,1139547611097129129),(1734,262463237744553761983627837444),(1735,108202698242201285311119367),(1736,3136225748696426758169),(1737,1121522761320939592),(1738,6247145584145743035067464222392326),(1739,9187550527476676395062),(1740,111225344864159682557190192),(1741,3579078225700204462100),(1742,3468379745757912309780),(1743,3468379745757912342553),(1744,1008926177124515936),(1745,9445872508952139899081),(1746,262470492037476332790507159556),(1747,14906410421716219519017),(1748,99135754568063921825587268),(1749,1072180899670766655730818007062),(1750,1153060609002700976),(1751,9445872506202421297340),(1752,828759099802173573),(1753,1153060608667254963),(1754,46183045341205),(1755,3556974613),(1756,824258249356419222),(1757,14161494171),(1758,129755526832261),(1759,12685050031),(1760,846777347407683748),(1761,1040455773166313607),(1762,119687567288493311217205314),(1763,616564868735153834017265303702),(1764,824258249557745797),(1765,75566645430057780043415714),(1766,1387155418031472669),(1767,17614096571487847391846150224063021060),(1768,11437373172956055117849),(1769,140754200387708),(1770,71939757277240850336039080),(1771,2150187984958800258232302042628102),(1772,1062961675668586628),(1773,10921530894726312828966),(1774,10330559516384411435016),(1775,1950072384023330824),(1776,20771479616327491572077834781940203566),(1777,108202919607636519171989555),(1778,13245226167367962869833),(1779,99135754595085519656919108),(1780,846844681832268992830538719254),(1781,1153058409576603831),(1782,12617996332616565317651),(1783,8191336262859966857351),(1784,8191336257911895941255),(1785,1121520016099434630),(1786,89464347903039054343864345),(1787,1652879341253935148),(1788,1035941177416278183),(1789,18777597050402363529304283675741339692)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2611072,get4 s2611072 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2611072 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc110857d1ba9 0x28165028dd08443 0x15f42c083650ca9 0x37546c888e89bab) (w 0x228c14f830f0ffe 0x374c185888b0692 0x29246ed4dd39bd6 0x15b414083830e2a)) (q (w 0x21c4110890d0386 0x178c48b8dd51ba6 0x228c2bd857d0436 0x100210dc60b1bd6) (w 0x197410d4221898e 0xe0c599851e9147 0x1d4c4ce871b0eda 0x12ec47b847d091e))) (q (q (w 0xe6414088e90802 0x160453c853d10e2 0x245c2bf857d0af6 0x86c33289030cc6) (w 0x222c57588e88437 0x1ffc451891f0436 0x674162421b8442 0x249c2f985528443)) (q (w 0x15ee07989fa8803 0xe122bec9bf0aa5 0x2944359457f989a 0x1ffe61c83848b03) (w 0x3662438ca15156d 0x1641e6488b965a 0x23a619c82be9147 0xaf247bc10b0285)))) (q (q (q (w 0xa9417049038542 0x245e33e8786921b 0x149248fcb030aad 0x19dc37849bf889e) (w 0x2856143806f00d2 0x29e658e81c115b9 0x1a0a596c28106f9 0x162a599c10d0222)) (q (w 0x9f41be4c398822 0x9dc4fe4dd3869a 0x11c0228de89bab 0x37458d4ddb8226) (w 0x2f0c2c285ce9bd3 0x2bde23e8af69bd7 0x15126fec29d14c5 0xda40c543eb87d6))) (q (q (w 0x38062f685549bff 0xe0a701c1c31661 0x45c56e4e0586d2 0x34266848b1c9c0f) (w 0x15523d0c1cb0f41 0x1aba704c25704ba 0xe9a357c11b000e 0xe7424c4e0b806a)) (q (w 0x383e11b85d89c1b 0x38466e685f71539 0x2b72709c6fd133a 0x86c48d4e1581f6) (w 0x19c08881448437 0x11c02681f89237 0x10cc2eb43b98772 0x11c03f4e17886e))))) (q (q (q (q (w 0x361e2848d869c33 0x2ef270dc1170d05 0xedc2514e1d8cc2 0x28e270fcb330d06) (w 0x10c424f4e218b56 0x388e28488328863 0x7e2712c6110c4d 0x357c0fc4e278502)) (q (w 0xa142ec4d5f83ee 0x38ae076880a9c53 0x38b62b98579191d 0x38be4488d871109) (w 0x3c00a80190035 0x16e41bc87609c63 0x38d66c388969c67 0x33da71bc2ff05ed))) (q (q (w 0x2214448888d0cc2 0x389619f8e249c73 0x38ee1ce83ab1b49 0x159271ec60305f5) (w 0x8460c4e3f83be 0x8401481fa9833 0x38de1548e369c83 0x390e2bc85770f4d)) (q (w 0x39160cf83450589 0x2062723c0f90fc5 0x2840304e4981f2 0x39362d58bac9c97) (w 0x9ce13d82731639 0x240a13dc58d0a89 0xd0c31549038682 0x15442e743438c22)))) (q (q (q (w 0x394631c85429c9f 0x1e9a729c27303e9 0x1892191c2e10646 0xec471d4e558be2) (w 0x111c32d4e3b8736 0x3e44114e5782fa 0x396e5fb889c9cb3 0x2f0c1fc84150bb1)) (q (w 0x6640cb82f29cbb 0x67c1a882c49cbf 0x398608a84a286a3 0x14ec731c5ab0ac5) (w 0xec403583e09ccb 0x39a60e185589ccf 0x13a427588bf1c61 0x22143308e39111a))) (q (q (w 0x17ec29e4e318436 0x39ae2dc882c9c73 0x6e25e9c11517a5 0xa042ec4e6d8b36) (w 0x89e10d82269cdf 0xdb2051c21b0145 0x86c342436d8436 0x290e10d8a428d0b)) (q (w 0x2e624c8c21b1321 0x86c5234b998436 0x2eee10d8bba948f 0x22525d1c21b1745) (w 0x86c00748958436 0x5610d8014801f 0x213a00cc21b0031 0x86c449484f8436)))))) (q (q (q (q (q (w 0x310e10d8c429127 0x308a63bc21b18ed 0x86c6a94c238436 0x354610d8d509aa7) (w 0x371a59bc21b166d 0x86c6e54dc78436 0x2c1e10d8b069b97 0x1e9a10dc21b1515)) (q (w 0xa9419147a7854a 0x17d412e82e08647 0x70c73485570b4e 0x8d611a81a49517) (w 0x65c4298e651091 0x39ce11b85889ce3 0x1dd211ac23503e9 0x18443d34e75823a))) (q (q (w 0x39de007801a8f4f 0x13ea73cc13505f1 0x27f273dc4a3086a 0x643c94e7d86d2) (w 0x643ba4e7f801e 0x6400a87a89d03 0x3b440c4e83801e 0x16cc5a24e858ff2)) (q (w 0x2b4472387ea968b 0x6400a8e769d0f 0x6ac2c8853e9cef 0x3a2e6ac8d949d13) (w 0x3a360d585910a89 0x49410dc3770435 0x266c2ff86569d1f 0x13ea748c12506ee)))) (q (q (q (w 0x30262f684d71812 0x3a4e00780190e81 0x33a274acc791775 0x30b474a4ce986f2) (w 0x3a661bc82269d2f 0x48c0558d4f02f9 0x353e2cd89b48157 0x17fc15589c90cb5)) (q (w 0x3a6e1a4862c9393 0xaf2653c1af194d 0xd243144e9d8be2 0x3a8640287eb1d3f) (w 0x3a02751c6ef08d9 0x732740c00f002a 0xb8c17283690a9e 0xd144fe454f893a))) (q (q (w 0xd3c405433b8676 0x3a7674e86289d4b 0x16dc6a984eb1a99 0x1f9c4168bbd0b72) (w 0x128a753c6610c2a 0x65416a4ea98762 0xde45de4eab8332 0x3ab67558cf3148e)) (q (w 0x2232675c37919d5 0x35e2757c80101e6 0x3e44074d7986f2 0x3ace2d086589d63) (w 0x3aa275acceb1775 0x60c40c4ea9822e 0x37060d78dc09d6f 0x266a75cc1af1a61))))) (q (q (q (q (w 0x1940a34ebb8212 0xa2c14882269d7b 0x16f42028a589d7f 0x68a760cd5b14b3) (w 0x98c5234ec38d96 0x11a46d1863d0bd6 0x2a40304ec58b26 0x145c05f406183a2)) (q (w 0x266474885ff03ae 0x1fb205fc3771336 0x291c31f4afd95fa 0x3b2620f83f49d8f) (w 0x3b2e28785171b41 0x391a6d9c5991b65 0xac44c04e4781e6 0x34ec1b48a769d9b))) (q (q (w 0x547494d3b8b52 0x39fe00a8e7e9d27 0x732767c5a50bad 0x34bc5e981cd84ae) (w 0x39e60ea8e789da3 0x34b2769c337044d 0x18641134d2d8106 0x373e1ce8dce9dab)) (q (w 0x3b5e07180f10d05 0x80a76cc3891525 0x82276dca4704c2 0x3adc0ae4edd83b2) (w 0x215a76fc0dd01f2 0x2c4e0ca882b1626 0x3b8609a812f1191 0x1592771c4c110fd)))) (q (q (q (w 0x3b44014c5d98ba 0x19ac0c84ee59042 0x26564ca87629dcf 0x16f2774cb95111d) (w 0x181c32d848d080a 0x14e629c803e9dd7 0x1dac44388ad14a1 0x126c1e88ab718ba)) (q (w 0x98c11d82269ddb 0x21fc0468db10412 0x180c08482ef1dda 0x1684158801b055e) (w 0x80c11e8b9885df 0x254c52c4db185e6 0x75c2ff82b10cb6 0x27a410c8d110cc6))) (q (q (w 0x4947488d5505ea 0x3a1c1bb8e8f1cf2 0x2c4c27a8de9111e 0x1fc45d149e981ba) (w 0xf2c02a8edc94b3 0x33146a481ab0b6e 0x86c4a18927110e 0x131c092876b10fe)) (q (w 0x3a1c77488850a3e 0x126c4f48de9111e 0x27a606e8b1308fa 0x3232589c2cf1db5) (w 0x27bc27a89f90f82 0x24942498aed0e92 0x215c23e8339148e 0x73c0eb89111b82))))))) (q (q (q (q (q (q (w 0x4241bb82f30376 0xaa44f4899b0552 0xbc401c8b98991b 0xaa40a58db08073) (w 0xe4083414b859e 0x2e6201cc0d10296 0xbcc01c8b59034e 0x2d243b240398552)) (q (w 0x52e08387a9098e 0x36c624d8b950995 0x18b45e182390d39 0x1f040b78be50a4a) (w 0x26744f786c90eda 0x243c2498d9b0ea6 0x11f445d881b11fe 0x27e429b8c8a9177))) (q (q (w 0x13d43a48eeb125a 0x2bb26f4c493125b 0x2c445d8493125a 0x8f414d8227157a) (w 0x1304305820d0cc6 0xce423e849b1b62 0x89c55e8de88163 0x2424331823d1926)) (q (w 0x237c260860b041a 0xc405889131692 0x291c0a5801d020a 0x424154847d059e) (w 0x75c0e781bb01a2 0x27a458d803905e2 0x52a058c49b191a 0xe40eb80b115ca)))) (q (q (q (w 0x323458d80d10212 0x4a4083403993d2 0x41a058c0d10012 0x2c401c800d029a) (w 0x91201ccb1b01a2 0x132a058c2d3148e 0x2e542a2820d07e6 0x150a0a5c49b0206)) (q (w 0x7540cb83970722 0x92c0a58b7705ee 0xb3c1938227047a 0x2e7417b81970162) (w 0xe46e082a916ba 0x8a44e34039991a 0x17b429b8ad68163 0x1d244fc85570297))) (q (q (w 0x64432e88910926 0x223c23e88ad0356 0x86c4cc81bb110e 0x20ac43f8b490212) (w 0x38241c04245910e 0x8e44e385cb0bda 0x2f9460286290c5a 0x1f040b789290a4a)) (q (w 0x1b244a189f90eda 0x1d244ce89ef0e36 0x366c24988b90ea6 0x19743318891111a) (w 0x9142608191110a 0x203443d847d110e 0x9164f48039111e 0x33141798e7905dd))))) (q (q (q (q (w 0x223444283771332 0x91465a81d7172a 0xe601c888f1056 0x98441480d105f1) (w 0x7a46b582050412 0x9160e781af1636 0x291a167c3cf07e9 0x249446e8dc1048a)) (q (w 0x6ac5af424590ae 0xc1417e888e85df 0x232201cc0390b97 0x158a414c11d0246) (w 0x2d944ab48bb8b5e 0x27a66638cd4925b 0x200c496c92d0925 0x1eda58dc47d1dca))) (q (q (w 0x2ac4644b778a0e 0x1a52646c103020a 0x1eda663c8031dca 0x26744b04d6b8a1e) (w 0x832704c7011bd3 0x23241b0808b047a 0x6bc16a8d2d0556 0x20c76e4edb8f7a)) (q (w 0x4145a488c91222 0x60c4bc8edb01ba 0x14fa76dc7bd035e 0x2e5c15583610496) (w 0x18840d78eeb85aa 0x3b6e3108eda9ddb 0x1f0431685831619 0x2e3441089ef069e)))) (q (q (q (w 0x2c6c23e8edb19e6 0x232276dc907114e 0x3bbe696815d0116 0x30246e7841107b9) (w 0x17b43078553086e 0xd3c1d786290c5a 0x3b7448883af093e 0x250c4fc8b510f82)) (q (w 0x1d243a789ef0106 0x4145c688211192 0x60c4bc87bd1dde 0x44c08a81171006) (w 0x11f44838edb0212 0x25e60d788a70e5e 0x30260d78eed05b1 0x8341b4826f0701))) (q (q (w 0x18b420c8239138e 0x1b243e0816f17e2 0x1d4c4f780830e36 0x3740828b8d1192) (w 0x333c64984f91812 0x6bc3de8821069e 0x2caa604cb1b08fa 0x14942a1876d0732)) (q (w 0x1f7c1b0845d0496 0x2e5c68889210556 0x6bc41a82d905aa 0x13e439e4edb8c42) (w 0x18a43168419064a 0x1f040b7816d0a3e 0x26744f786c90eda 0x3745c68d9b0ea6)))))) (q (q (q (q (q (w 0x200c410834f1db6 0x30240848113022a 0x229c397847d12f2 0x13ac6d9473d8072) (w 0x3ab428284ff0f6e 0x25e633081af05aa 0x3b744888b4912ed 0x37408288c90106)) (q (w 0x146449281af12f2 0x11f466349798f7a 0x14fa4bcc9791813 0x2e5c7568db38c6e) (w 0x89a756c1af05b2 0x291c5868d410b36 0x250c25183a900c2 0x232441487490106))) (q (q (w 0x11f406e81050926 0x3ab2586c7bd10ae 0x11f45868c9309ea 0x24944bc89071812) (w 0x2c4c5c083c892f3 0x291c0e880a900c2 0x80c130817c80c3 0x14ac11381d10152)) (q (w 0x14ae320863f0b36 0x13ac2938c8d0f6d 0xb442ff852b09d2 0x20c76e80611a82) (w 0x60c77781051192 0x6bc3de88570986 0x150c4ce867880c3 0x327429285830eda)))) (q (q (q (w 0x347c3ef892108ba 0x14ae0d78b971a22 0x350433ccb5f044d 0x7442ab8a470a6e) (w 0x244424e82090376 0x27e43b68edd0a3e 0x23243a4899d0106 0x14ac06e81050926)) (q (w 0x241c3de885708fa 0x6bc24d810900c2 0x24944bc81131006 0x18601c88a70e7a) (w 0x291c6a08b930cf1 0x14ae104820d04be 0x373a33cc1af0126 0x4743c9473d822a))) (q (q (w 0x2c362dc809692f3 0x24a41fc87a10d05 0x22c04187749627 0x14fc212859e9703) (w 0x3bac6794c098a82 0x300429f4c8d835e 0x2f7c20d80ba993b 0xa6c2c18545074e)) (q (w 0x15c19c823d0c5a 0x8245c9839703a2 0x5540a98685041a 0x4140818cb50c16) (w 0x37424989ef0f82 0x6bc030847d191a 0x155c29b86849a83 0x124c3a489f90c16))))) (q (q (q (q (w 0x1dd476e8913075e 0x6ec64680dd020a 0x6bc3de8b810412 0x18423e8d4111be) (w 0x323656e8dc49703 0x2e0603084c71701 0x1d8c1ee84f70e79 0x3aa41d789271252)) (q (w 0x1c6c3d2473d88fa 0xb645cb8db29a83 0x6bc4fb852a9b67 0x20c1cb8d228a57) (w 0x6bc3de852b0116 0x24c2954d239702 0x1efa5c0cb811a46 0x1346c24d238e72))) (q (q (w 0x377e6ef875e9d5b 0x150429f803b1801 0x2e046d880609803 0xedc0e582e89b63) (w 0x3b7632e89f49db7 0x3bae4a189f91625 0x3b5c776cddb028d 0x2f0c38486bd1286)) (q (w 0x18b455287c30f72 0x1bd2777c113199e 0x3bc627c844d076a 0x3bce29f83a11a6d) (w 0x2e5c77ac3f30d09 0x3bde4fa81af194e 0x3be629d8ef51d71 0x3bee2d281c90aa9)))) (q (q (q (w 0x20126f0c5851bc1 0x183c6f04efd9502 0x3bf4494862d0c52 0x1f0477c87fb1df6) (w 0x27bc4a189f90f4e 0x3740a584930e92 0x32d44fa88011dee 0x11f43f688050ff2)) (q (w 0x1e9e26081af0e5e 0x37423e892d1139 0x18b42e085549dff 0x2cdc10483390376) (w 0x227c22e87cf0122 0x1db43e08ef90a4a 0x26744f788a513f2 0x52c2498cb50e92))) (q (q (w 0x11f441788a90c16 0x130477b8eff01ba 0x11f43d3892d035e 0x2e0401c8ef701ba) (w 0x18476e80611b62 0x52e08e801a80c3 0x36642e782771bc1 0x221c27b8cc50b42)) (q (w 0x36a439e851b180a 0x2d443cf876d0f82 0x1d3c4ce89ef1286 0x223c23e848f0e92) (w 0x250c5a547a788ae 0x1d4259bc47d0ec6 0x45408b8add1b8a 0x21fc44388ad166e)))))))) (q (q (q (q (q (q (q (w 0x253445c862c8ea3 0x16842c185cf0f36 0xe743a88cc5196e 0x115c3d383990736) (w 0x13144428cb5111a 0xe443c872f0fd6 0x184447887f1122 0x132c0308ee88ea3)) (q (w 0x1d4624d8751027a 0x1e9e3a88061136d 0x223a4dbcd410705 0x2cde03087510982) (w 0x2f946ed8b131bad 0x27e43b6814719aa 0x267438486bd1286 0x44c23e87530e92))) (q (q (w 0x221c76d8bc89697 0x1ddc29d837b0e12 0x2f947778a43165e 0x2a4c3d8840d081e) (w 0x20945a5848f0732 0x3c427c8cb5111a 0x1a546678c9301c6 0x1fac0898b37110a)) (q (w 0x22443a883d10f4e 0x21e4447872f08fa 0x2f8a3a8c03900c2 0x1e9e6628cb70b42) (w 0x1843a889f3111d 0x514012849480c3 0x2a4e5ad81468ea3 0x2cde1858b1b114d)))) (q (q (q (w 0x13325a5c2770705 0xe459b4b818a32 0x2cde0f480611366 0xf8a5e4c3a71485) (w 0x312c5dd4be396a2 0x11f474386949897 0x1844d987eb0226 0x2cdc01c887903d2)) (q (w 0x22c04183968073 0x6bc3de852b1a3e 0x163c1d0854480c3 0x2dde27f8b76966f) (w 0x35aa6d4c2ab044d 0xc240304d6b8a2e 0x36c626e84ec80c3 0x22ea6ebc53b1ab9))) (q (q (w 0x17ec30c8227160e 0x1d746f182e29db7 0x1d8c3af875b0e12 0x314c5a983650b42) (w 0x13a42758e769bc7 0x27bc3e08e9a9dd3 0x3bde03481449ddf 0xfe273ac1231ce9)) (q (w 0x177c2a24eff9666 0x2340d883a3041a 0x75c6ad8a4e8bbf 0x60c6aa817d05ea) (w 0x293e1bb8509024a 0x1d8c3ab894d1d3d 0x199c5274d5588fa 0x3a7e64f8dce949f))))) (q (q (q (q (w 0x3c060be8d5b0cb5 0x3c0e0d883a30a89 0x293c782caeb1005 0x81a527c039124a) (w 0x3c12783c1ab14de 0xe44928a4f0606 0x1d8c5918756949f 0x1d7474f4b2388fa)) (q (w 0x1d6c2f6860f0396 0x1d8c6aa8b231256 0x39c14f847d075e 0x35564ea8e8a9647) (w 0x30146ff4e9f8e02 0x25346ac82e3057a 0x1d7c3ab87090dfa 0x32a26ffc29f0692))) (q (q (w 0x114429d85610f36 0xfe44888b2b0b0a 0xea41d583af1c76 0x1bf47454ca9918e) (w 0x3c0a71dc75f0eae 0x14e60d883a30a72 0x1bec745c9ef12c1 0x2082784c9411e0b)) (q (w 0x229c14f8f0b9542 0xe44928a4f1e1b 0x3c3e0eb8c5c949f 0x3c466a4805d0a76) (w 0x3c22789caeb0fd9 0x19945274f0981e6 0x3c5607c8820949f 0x147a4bcc12312f1)))) (q (q (q (w 0x39c23e8b1309ee 0x10d47564b1381f6 0x11f4251893905ca 0x23740a885de9d5b) (w 0xea47268911075e 0x3ec4148dff0946 0x4944538ae101ce 0xd24463847d0212)) (q (w 0x23722efcaeb1006 0x18c049872d174a 0x6ac1cc820d1656 0x86c48882911d1a) (w 0x230642b83031182 0x103c2088eef091d 0x3bbe4608f0c974b 0x2bac1a488030bbe))) (q (q (w 0x293c01c89250ce2 0x3ab614f8eac8bbf 0x260417c864b12a9 0xa145c34f0d83ae) (w 0xe4a6bfcd7f1e2f 0x276c6e64f199622 0xa7c78dca9d13b7 0xfec20f82ce9e3b)) (q (w 0xe8c7818c89148a 0x4d43d581b1011a 0x32d409284cb025e 0xb3e57583050936) (w 0xe44212808b1489 0x180c15885410a7e 0x86c0d5899b18ca 0xc1465a8a03083f)))))) (q (q (q (q (q (w 0xb6c52785df059e 0xe8c3d54a038072 0x39e430182b10a82 0x86c0d583771336) (w 0x126c50184cb0fce 0x177c1678aeb060a 0xe2167c039149e 0xb3c527889d080e)) (q (w 0x280e12f81e6880f 0x2d2278fc20d0412 0x1de43b287a91646 0x47478f81b112f2) (w 0x42439780390246 0x305c1fe8a4292f3 0x212c0d88123023a 0x53c4fb89790a76))) (q (q (w 0x177c1878663098e 0x1614727484b859e 0x1e6c5e183f905ca 0xedc6aa8d4b0e02) (w 0xe4073829f03d2 0x2cac3d88e9a92f3 0x39c7568701129a 0x13e41a48ae101f6)) (q (w 0xb923d8c93909ee 0x1ec40dd8ea91d3e 0x13dc4bc87fb159e 0x128c49c83a909f2) (w 0x200407380fb1bfe 0x1fb414f866315c2 0x177c0f4847d1096 0x2bac167872f0692)))) (q (q (q (w 0x212e0848039080e 0x115c727c9e7101d 0x131c33188a5112e 0x115c78b4e9f8072) (w 0x1f6e48788d50fb6 0x355471d872d0e79 0x207c22b8b23022e 0x11f478e829f03d2)) (q (w 0xe41a48ae101ce 0x236c6bf87d28e7b 0x37468887db0e7a 0x1cf601c834915c2) (w 0x1f2422b8ca11a69 0xc3c688881f1026 0xb923e4ccc50b42 0x1f2439e47d38376))) (q (q (w 0x3a7c78e8ae101ba 0xd2423e8663098e 0x1cf6187872f0072 0x128c49c84f712f1) (w 0x3ec073847d1bfe 0x1f2601c834915c2 0x2f0c4f7860f0d89 0x1f2408b8d4b19de)) (q (w 0x39c23e8453089a 0xe41a48ae101f6 0x263427c87c88d8b 0x45c6aa8a648f93) (w 0x39c14f81e90f92 0x1f2601c834915c2 0x1b163e484570d89 0x1fb43e4cf1d0fc5))))) (q (q (q (q (w 0x2bac425873d0fb7 0xe423e82cf080e 0x198c20f42cf8bbe 0xb3c092830510b6) (w 0x4d43ba44078bbe 0x11f439d441f825e 0xe8c3ba473d81e6 0x39e430182b10a82)) (q (w 0x86c0d583771336 0x2014265873d10b6 0xe424d8305080e 0x101e52782cf0bbe) (w 0x101c4548f1d1045 0xb3e167847d0072 0x101e6e689931d35 0x249a2efc9170b11))) (q (q (w 0x149228ec4570a3a 0x1424748473d88ba 0x200c48382cf0606 0x245e78e88209097) (w 0x11f44258979914e 0x32a4490484b8072 0xea427b86831c9a 0x128c49c8ea91222)) (q (w 0x2b840738dff0ec6 0x49441488a7003a 0xd24463847d0212 0xd24777498d8072) (w 0x2fa4c6c98d0072 0x2fe181821b042a 0x248422b89e71041 0x200c01c898d149f)))) (q (q (q (w 0x26440a88f1e931b 0x6c449c859109ea 0x24c42b8dff1e06 0x231c414801d0246) (w 0x4944538ae101ce 0x14e401c83490212 0xb3c4148ae101ba 0x24c49280390692)) (q (w 0x2304492453991ba 0x80610085e89183 0xd2423e88c112f1 0x230629c89250072) (w 0x3ec0738dff0f61 0x146a3d8c34915c2 0x34ec6f544318862 0x10c427c84f71b8a))) (q (q (w 0x1db43cd87290f2e 0x35546a58add0e02 0x1b143d881171c76 0xa7c57080e701f6) (w 0x230449080bf114e 0x200c425898d0a72 0x231c16781e908fa 0xe4492834910ae)) (q (w 0xdce1b982fa8a73 0xe429c8aeb1249 0x1b1623485ea8a73 0x14e2425c1351e1d) (w 0x225a460c2cf0322 0x6443ed498d8982 0x14e4262847d0072 0x1dfc2a947db859e))))))) (q (q (q (q (q (q (w 0x26465b587008aa7 0xd2478489d9101d 0x29963ed88c10072 0x2c8e0c8892d1151) (w 0x11f43ed80f314ca 0x1f6e29c82cf0072 0x1fe2532c37707d9 0xd8c3f64ca986c6)) (q (w 0x14e416783629a23 0x3a826bfc49b0996 0x1c042a78bb31a46 0x13d433b8d550da6) (w 0x37fc2518939076e 0x39c14f82b708fa 0x153e1a48ae101f6 0x1dfc5898ba50a49))) (q (q (w 0x45c71d8d550eda 0x35fc26387fb0a9e 0x344414f8ae101ce 0xb3c0f4847d1952) (w 0xe41a4872f0a72 0xf441b184ca8a9f 0x2c4e16785390936 0x10c427b8deb1b89)) (q (w 0x3554394876d0f36 0x45c71d868315ba 0x35742d088010f62 0x2c4c1b18cc50a76) (w 0xa7c57080e701f6 0x153c2a38ca91a22 0x14e416781e908fa 0x2bac01c83490e5e)))) (q (q (q (w 0x10c646087db0072 0x14e416783631009 0x3cc591454f8862 0xe423e84310a9e) (w 0x3712167c539059e 0x65c10244318daa 0xfbc1054539832a 0x22722a7c1d71062)) (q (w 0xed46d24729931a 0x32ac41047b1876e 0x197c52747db8eae 0xe446e8661120e) (w 0x14ec78f48c1859e 0x48c1d181b10a82 0x20a604981251052 0x266a4c6c2850705))) (q (q (w 0x166c0d5853f0c06 0x25e442b821b1627 0x11f401c82cf1052 0x2082414c8031182) (w 0xa7c23e88c19e36 0x200c41489d71647 0xa2411348298072 0x4f46634289851e)) (q (w 0x19844834ba588fa 0x2f946464cab859e 0x126c5c08caa991b 0x3c12414c829027a) (w 0x29844104b8181e6 0x13a427587b69957 0x72c1db892a998f 0x35561e585689a47))))) (q (q (q (q (w 0x33d42d58da31ad5 0xd9c73e4d7f8c2a 0x37fe2fd8d1e9bd7 0x1f6e1d787db093d) (w 0x266c0d586031a3d 0x275c0928e8f017e 0x20a442b82cf114e 0xe423e89171006)) (q (w 0x245e68587a4817f 0x229c4838d87059d 0xe8471c863a93af 0x13d45fb4d0b8b32) (w 0x229c4eb8cab1c73 0xe441482cf08fa 0x275e0798d9c9053 0xa7c6e68b411a19))) (q (q (w 0x20a4686c8211957 0x132a05fc039017e 0x11f434a482987a2 0xb3c32e80be9c77) (w 0x3a7e0798e3a9cfb 0x31ba750c45d13cd 0x13143f64ead88fa 0x3c261b187e29ddf)) (q (w 0x227a787c4c51031 0x29f45554f178322 0x225c26387ec94fb 0x3c8e0c887ec9e43) (w 0x3c8c0c884c51139 0x2fc0c88f209e47 0x44c4be4f219cfa 0x64471088a49e4b)))) (q (q (q (w 0x13ac73f4e219e2e 0x39ac6a98f1789d2 0x227c30a8bbd0b6e 0x1884417889d1b2e) (w 0x3ca627a81911e4f 0xe6429b89fb0aa5 0x203c2a2853f068e 0x343c5dd859b0356)) (q (w 0x6444178d970b42 0x188427a8f291cb6 0x2fc73e8f2301e6 0x3c9a2a9c039059e) (w 0x343e0c8889d0a12 0x343c53ec3af14f9 0x11f479180f30aa6 0x39f416780bf0072))) (q (q (w 0x34460c88d108aa7 0x1464688813d0995 0x2fc24d83d10aa6 0x344679085539cfa) (w 0x39fa6cbc1910e51 0x368c790c50f0a2e 0x227c71088a50b56 0x13d46374da38322)) (q (w 0x16e4177882f1776 0x64444f8cc50a76 0x154c0798d9708fa 0xe416780bf1cfa) (w 0x12743be4e219a22 0x14dc24986950e92 0xde42d0822705de 0x13d45de8b5306e2)))))) (q (q (q (q (q (w 0x2984407477d88fa 0x38840c8882f0efa 0x154c68880f31b2e 0xb3c05f803908fa) (w 0x13a46a945539cfa 0x18545de8ea71cd6 0x1fe4284877d8fce 0x3c22688c3630ff6)) (q (w 0x39f405f847d1e3a 0x3a7a710c0390aa6 0x26446e84e6b8226 0x275c27a8bbd06ca) (w 0x11f42a98e2101e6 0xb3e73e82cf0072 0x154e0ca8d1f10a5 0xe9a4c8c191101d))) (q (q (w 0x29cc62e89d78012 0xb940ce81bb1a62 0x45c6914e21937a 0x27764ee84929a47) (w 0x39f60e083b11255 0xc8a753c4c7112d 0x11145de4323928e 0x39a2222c6150caa)) (q (w 0x2ef42d084f51bca 0x37961d786150caa 0x3662543ca8718d1 0x7ac0a24f098f3e) (w 0x2ad43af89bd0d7a 0x44c14f89391e0a 0x2b3a791c0f308fa 0x1d8a793c3a90376)))) (q (q (q (w 0x13a47494ddf9bbe 0x373e1c48dce9e53 0x221c43c886310fd 0x3cae13482f890c7) (w 0x39da1a8c3510f69 0x382417247b589ba 0x108c5734f2d853e 0x353c5dd4ae79086)) (q (w 0x3cbe5de8379148e 0x123a798c47d1925 0x3c14710485990b2 0x3cc29d849b1c12) (w 0x131c4324e21853e 0x90c0dc4f058fd2 0x3cd626e87b69e67 0x70608b81c11569))) (q (q (w 0x2ad629e8e6d0a81 0x39b61d181b70a81 0x34c279bc5b90ac5 0x17aa79cc3a30362) (w 0x16344e08daf083a 0x36b62398dac883b 0x6400780150ec9 0x3cee5a082c49b5f)) (q (w 0x3cda79ec56b1221 0x29c2583c227160e 0x149c4c54a718742 0x3cfe1b882269e6f) (w 0x178a7a0c28d1671 0x2b327a1c595047a 0x16b41de428d851a 0x9a412f85e8877b))))) (q (q (q (q (w 0x2b361138b9905f6 0x11f431c8e871085 0xc444f946398c76 0x16c479a86569e8b) (w 0x16542c98d511732 0x185442b89b50c7e 0x35ac5fb45958cbe 0xfc411d85ea9aa3)) (q (w 0x32dc79acd450a7e 0x2cdc2764f478a76 0x210c5fb819d09ba 0x163424d84cb0c2a) (w 0x11f4334860b060e 0x130471a4f499a8e 0x3d2616d8f491e97 0x3cc3fd8f470fe5))) (q (q (w 0x163430583071e92 0x3d1c5254f498cd2 0x3142525c53b196e 0x16842f04f478b1a) (w 0x17d42a2855507e2 0xafc0ce81eb03e2 0x3d1c19c86350c72 0x1bf435e858d0292)) (q (w 0x124c3a489f90ea6 0x14642658d4708fa 0x330418386690936 0x8f45cc8c529e8f) (w 0xfc427685eb09ba 0x210c0ce8545166e 0x3d1c3f38615136a 0x132c6a3858d08fa)))) (q (q (q (w 0xc1c334849b0a32 0x36c472d4f479982 0x6742a284231e96 0x19a42c686151086) (w 0x3cd429e4e5b85b6 0x11f47a38e5a9e6b 0xc1c7438f491a8e 0xd9c0c54e5b9982)) (q (w 0x1c245938c811a5e 0x27743a9819f0342 0x70c14f847d0926 0x225c78e88129e8f) (w 0x396c18884c71e93 0x6e272dccc108fa 0x337c12181e50012 0x2ea42768109166e))) (q (q (w 0x31e45fb84f509ba 0x180c5688c79970a 0x1fac2608f350bf6 0x396c4dc887f0622) (w 0x19a46a38a4b1982 0x104c3d84e5b8b1a 0x26144d084d30546 0xe642768ce7092e)) (q (w 0x6844888545166e 0xce46bf8821033a 0x185467b89b51086 0x231c48c858d08fa) (w 0x26164478e390a32 0x26866a2823b0a7d 0xc9c6618977062d 0x14ec5c2823d06ba))))))))) (q (q (q (q (q (q (q (q (w 0x98c4d085fb0c06 0x241c6d684730bc2 0x2612673c8dd0b1a 0x23744478ce71e2a) (w 0x223c23e89791cb6 0x31e24c2c65f1cb6 0x3cc18885fb0c06 0x330478284c71e6a)) (q (w 0x13042c68d471496 0x21d4432885d0cd2 0xc1c2654985930a 0xa8448f4c798c16) (w 0x33de2fa8ce78546 0xf26bfc3711d31 0x17ec29e853f10a2 0x21462c68669170a))) (q (q (w 0x11f444f8f1d1035 0xa7c73381189b5b 0x151415f83990546 0x6740d086fd16a2) (w 0x210c5a487530e9e 0x4662b7847d0926 0x6742ab88070579 0x1d3e29e85450a6e)) (q (w 0x250c4fc89291515 0x123c3a987490e12 0x352c3cb874f0732 0x203c14f81c31a46) (w 0xce42c685bf08fa 0xebc08c80f90e5e 0x1cbc09e8dad0ade 0x126c28c8c790996)))) (q (q (q (w 0x18d419c86690b1a 0x2ea08cc3d110a2 0xdc01a800f088e 0xa5c0ce8545074e) (w 0x17842f58843047a 0x14b42988e871b7e 0x31e418384eb09d2 0x182c2c6847d0936)) (q (w 0x351c42886350cd2 0x22747248f46852f 0xc44262890111fe 0x292c08c82970e5e) (w 0x19a4305858d1a8e 0x2e640be411987a2 0x377c223823d0212 0x1e474385e10bd6))) (q (q (w 0x3ba429685310a4e 0xb6c63c83071436 0x182c1e8847d0936 0x1e0a293c82b0cd2) (w 0x39a42248399168e 0x90c2d085eb0a8a 0xc9c1ae8f43047a 0x15bc29388791bca)) (q (w 0x214408c8887115a 0x11f42c68d471496 0x466334898507a2 0xa5c42f8f1d1015) (w 0xf4423e811910ba 0x90c20e4119930a 0x14ec6a2853f1342 0x38e43ed42978b1a))))) (q (q (q (q (w 0x223c14b891108fa 0x11f44bc89850232 0xa5e32f8119111e 0x1d4c37e8a1d0589) (w 0x208407c83470926 0x163423e8b850bf6 0xebc48f441d8cda 0x27e465989110ade)) (q (w 0x1d240ce819f0342 0x17d415182a11086 0x11f446086350926 0x19b42c688c71232) (w 0x90c29f4527883a 0x25642fd861906ba 0x1074336858d0a4e 0xa5c447882101f2))) (q (q (w 0x4664c2811910ea 0x1d8214bc4c71001 0x1664573441d8b7a 0x301c64645279a16) (w 0x44408686bd0eda 0x124c34a8753133a 0x2fdc7a2463588fa 0x3d223a7c4f5098e)) (q (w 0x1464756874f18f2 0x2fda3a7c47d0936 0xb6c7a247839d96 0x13043c14797827a) (w 0x27cc30a83110a4e 0x234a3c1c13d08fa 0x25f43cb87831c6a 0x9742ea474f8e9e)))) (q (q (q (w 0x1d3e32e874e84bb 0x225a3c1c4c71d0d 0x146424d878318f2 0x204c2638f448f07) (w 0x25f407c878305b6 0x1d3e32e874f01e6 0x111421487b50c7d 0xe141b2833918a6)) (q (w 0x31323c1c6150706 0x26e418887831c72 0x464446828113e6 0x2c5a3c1c74f10ba) (w 0x1304442479786ca 0x1d3e3a7887f0f06 0x1d3a3c1c067028d 0x3c7440f474f8cba))) (q (q (w 0x126c63c87b5914a 0x1f6e28c83d108fa 0x2ad4403c009150d 0x1e6c4ce84950732) (w 0x331463c85a11a7e 0xf4423e849b0a76 0x210e22b85710a32 0x230640d847d0a39)) (q (w 0x1f6c22b89e71086 0x34fc29087a29087 0x115c2b88cc50b42 0x210c07c87db1182) (w 0x11f471c87b48a43 0xd944db8d3e8f6b 0x13d45a98c530b42 0x1ed414084570ae2)))))) (q (q (q (q (q (w 0x279c40545218a42 0x1486290887308ae 0x1ed62628d870621 0x1f6e07c8f0f1d0d) (w 0x227414f89db12c1 0xf4424d881918f2 0x14843ed860b0f6a 0x1076222841c8a43)) (q (w 0xdca3dac32706b9 0xe9c55a437383b6 0x1ffe03c87fe8fb7 0x1e40a48de90d69) (w 0x2f342be890a9087 0x37322bbc5750aee 0x13640b0457d853e 0x89c15783ec82c3))) (q (q (w 0x197429043ed9732 0x13d44e78c5289b3 0x1e8c38d89a70a46 0x33142d08d3f0f4a) (w 0x147444345218502 0x1e644fc8e689183 0x16841bb8d3f10f2 0x230427a8b5318a6)) (q (w 0x15c41e88887115a 0x15c429048c188ae 0x11f4290c8c108ae 0xf4471788629183) (w 0x218c26287ea90c7 0xf2a431c8850c42 0x16646298acf109e 0x15744b78d530376)))) (q (q (q (w 0x1fac2db85b91dd2 0x218c29d84c5012e 0x11f424d88c1110a 0xa0441583d10c42) (w 0x197430a885d111a 0x213e08c874f09b2 0x148623e85211119 0x148444284c51d0d)) (q (w 0x46426c885d109e 0x2b1c55c44d98e9e 0x2cf2290c0211c82 0x2a9c410474f8b72) (w 0x21d408c89210502 0x46626c847d111e 0x229a427c5a31bf5 0x241c4be8d871a1a))) (q (q (w 0x23064d5838490c7 0x150a48fc19f0579 0x13942464979874e 0x2a0c19b80db81b6) (w 0x1ac0fc44e5855e 0x26ae0358aca930b 0x39f24dbc0811191 0x9b46aa49b9822e)) (q (w 0x2f7a056c0ad0152 0x142c669426d806e 0x28761548dc893b7 0x22fa545c30318c9) (w 0x19b40c648bf8cc2 0x2a9e0c28e22831b 0x28ea2a9c19b0aa5 0x14544494a3b871a))))) (q (q (q (q (w 0x3f60c780fc9127 0x31a339c3890ce5 0xe2c6c240c7831e 0x2b1e1818e8e9573) (w 0x19e2573c3051e19 0x3aac1b646798612 0x2d1e718889086db 0x912055c0110155)) (q (w 0x15cc6f0424585fa 0x1ec61c587b097bf 0x2b2427c575109d 0x120c6cd40ad84ce) (w 0x31960028ed084cf 0x33ba63cc3891cb9 0x6644e44c8d9476 0x2ae20280aa9393))) (q (q (w 0x31e23bec6610ef9 0x18d46374c79979a 0x334e18089f28c6b 0x1492677c0791839) (w 0x331422b85a11116 0x342e2b882811117 0x291a6aaccd309b1 0x44c4178d859c66)) (q (w 0x36126cdc3390d12 0x31826c2cd9b0fce 0x10a431f82ab18f6 0x151c7388a47044e) (w 0x31866ae865d0c2a 0x18fc1558c7b1cfd 0x20bc52382270852 0x89a63dc65d0c2a)))) (q (q (q (w 0x2ef466b8199065a 0x18fc27684dd09be 0x16e432e86150852 0x35ec6c2853b012e) (w 0x14ec4f9830d0cba 0x10a42748dae9b0b 0x130441c8a471316 0x16e463082811b0a)) (q (w 0x14ec6bd80970b6e 0x131c49687e89b0b 0x11f46c2886510be 0x2f3e03c8bce9b0b) (w 0x1dca6cdcca11a7d 0x250c5b78cd51e4e 0x36b65e786b30d72 0x1f9c3be8a471e6d))) (q (q (w 0x318463d82811b5a 0xc342db85b90996 0x14ec4f98d7b012e 0x36141e8847d0936) (w 0x262c2148f288efb 0x16dc2dc84cb148e 0x14ec4f98097061a 0x36141e8877d104e)) (q (w 0x1df626c849b1aaa 0x330a31ac47d0c69 0xc0432e8b9b06ee 0x262e3be84d90552) (w 0x24b25cdc4f51b39 0x8c7754c6188fa 0x34bc0fa81f917ca 0x267438486e30eda))))))) (q (q (q (q (q (q (w 0x124c13387530e92 0x31ee2b681c308fa 0x30b47628f211d29 0x3556417865d0c2a) (w 0x3c8462688cd0851 0x22941408f2f09ea 0x2336417865d1aaa 0x225c46684c11139)) (q (w 0x2ef44a38ade919b 0x36740a184f50d66 0x13d47974adf8226 0x23326aacd9d189b) (w 0x291c21448cd98c2 0x145c28783791a9a 0x361627a8eac98c3 0xe8421482cb0a89))) (q (q (w 0x143c6a64dad8b32 0x36147974dbf8a2e 0x1fcc4bd87e70cba 0x209c6aa48cd919a) (w 0x1974466885f0fd2 0x310a466c4d91316 0xc344f9497b86e2 0x233626c88cd1aab)) (q (w 0x3cba536c13d14d9 0x29b444e8d858a12 0x1472536c82f0cba 0x286c4f94dc9989a) (w 0x502536c2b714da 0x29b423e80790226 0x377e6aa87fa8283 0x19743f38c611e5d)))) (q (q (q (w 0x197423e8de51aaa 0x29b40a08ddf0ade 0x32d46e488728283 0x1fa418684c510d6) (w 0x217c41383af16ea 0x1974466814110da 0x136423e877d1316 0x16346948b848283)) (q (w 0x1e7c5df85628efb 0x67435c81bb0a7e 0x14ec67781490aba 0x2336140857100f2) (w 0x114622880711b49 0x262e2b8856f121d 0x197423e8a611321 0xe0c2e685249323))) (q (q (w 0x1d4c4ce871b0eda 0x13d45de83650926 0x19741678da31322 0x21e44508897113a) (w 0x27cc2a3847d060a 0x28042028c709323 0x166c2a283f109da 0xde46a98bbb0356)) (q (w 0x19742938f21177a 0x21e441788970c2a 0x27cc4c8847d060a 0x19ac28c8d968a4f) (w 0x2b7a293c1410a4e 0x14ec1d485650376 0x264632e852716ea 0x2644500c7c90fd5))))) (q (q (q (q (w 0x504187852708fa 0x2b7c2a680389323 0x2dd47358889110e 0x26445008a618cba) (w 0x149c0a0847d061e 0xfcc2a2452793e6 0x50476e85269323 0x22fc78b8d008a4f)) (q (w 0x22942b58d0e917f 0xb3c2658519117e 0xf4424d88a10cba 0x3b9c26548bf827a) (w 0x4f41e8849b117e 0x280609e8a6a917f 0x44c4428e2114c1 0x2d2440d4a619402))) (q (q (w 0x44c1e88cab1c42 0x354c5cd8c5294d7 0x25c58685b71dd2 0x2d1c2b588870a76) (w 0x18841678a6b1056 0x2804530866b0c2a 0x2072500c8bf07a2 0x22fc50088891956)) (q (w 0xc3c18287ec917f 0x3a5429689fe9403 0x2004680858d0a12 0x132c28c8d110ad6) (w 0xc3c3f386150cba 0xb3c4f983d10936 0x14b60a08527117e 0x1ff44ffc30f13e5)))) (q (q (q (w 0x50429388bf0a5a 0x22fe03a81488a5b 0x36cc0aa866b0995 0xc2c29581af13ea) (w 0x50429383d10a5a 0x108c31d41418936 0x149e24d84cc82ab 0xf44431452d8282)) (q (w 0x504447852d0a32 0x18ee2ff82fa8a5b 0x218e1bb87af149d 0x35440ce842304f5) (w 0x340432f85950c72 0x24442b589210b1a 0x2fc447861510c6 0x237408c89071232))) (q (q (w 0x14b66c381410a5a 0x229a2cac1411a19 0x223c40185950a5a 0x2c4c563452d8282) (w 0x464181814110ae 0x223a296c52d024a 0x50429688a71646 0x14ac5398e0a8a5b)) (q (w 0x165629d81af1d72 0x18e63a98bfd0e91 0xf82431cc490aad 0x11462b883dd08a2) (w 0x3b146168d6b1d29 0x248432f861510ae 0x293e0a088dd0a5a 0x1854719897b0f5d)))))) (q (q (q (q (q (w 0x29f4488497b8cbe 0x14b442b847d12f6 0x13d474b497b8282 0x185442b8a4f12f6) (w 0x50429689210cbe 0x231c48c863492f7 0x241c29683331006 0x25ec0a088a71b0e)) (q (w 0xcda31ac14110ea 0x293e1b882ab02d2 0x1edc6bc8a47044e 0x33c46bd8a711ad6) (w 0x215c2b689110a76 0x293c3db4a618c2a 0x35ec5388a47044e 0x215c29d8d7919e2))) (q (q (w 0x3ab47924a4f8c2a 0xa0463d4a6b8c6a 0x29b627a8a4f1222 0x246431a8f2514d6) (w 0x21d446e852d118e 0x1742535c97b0282 0xdac107858b14c2 0x1a8c2d0870d0f0e)) (q (w 0x13e427b87dd07f2 0x2f9418d851f09ea 0x1e7c38c87770706 0x1ae435d86bd0d12) (w 0x361c40189070286 0x231c48c86210666 0x25ec14086150a5a 0x21d446e8141114e)))) (q (q (q (w 0x7d2107ca6b0282 0x29b457646a38ada 0x237429688c71232 0x29ac4bd814110ea) (w 0x2e944be420f841e 0x5041078a6b14c3 0x9163108244841f 0x215c08986791005)) (q (w 0x14b412288a711ba 0x146429342458282 0x14b446e88570cf2 0x1aca293c141041e) (w 0x914530467994b6 0x83e0a08527041e 0xda41d58df70b51 0x3664737823706ce))) (q (q (w 0xe141c189271556 0x1dc438d89430f3e 0x11f429187770ed6 0x91622b82810ae2) (w 0xda437745279232 0x124463c823706ce 0x26743cf83850706 0x1ddc3b687710e36)) (q (w 0x13e427b8525165e 0x15c448c84570a4e 0x21d44bd8281041e 0x3612248c6350282) (w 0x241c293c66110ae 0x12460a0852d0922 0x3004583835918cd 0x24440d7853b16be))))) (q (q (q (q (w 0xf4424880bf0ad6 0x215c48c897b041e 0x24420a0c52d0282 0x83e1e8856b0b2a) (w 0x24aa248c05307e9 0x14b608989e90bea 0x1ddc59786e30469 0x44c79842358d9e)) (q (w 0x18d60398a928b2b 0x20224bdcee50281 0x211a404c7e701da 0x310c2a284cb0b66) (w 0x32d41ac82cb1012 0x197430a858d170a 0x27a657e8140908f 0x202452dc65d1899))) (q (q (w 0x3cbc6d68dbe94c3 0x200412287f313e6 0x202453085950ffa 0x126c4238cd313d2) (w 0x211e32e81190282 0x211a4f4c65d1e5d 0x211e32e81191a4a 0x504530ce2b0fd1)) (q (w 0x46432e8d25108e 0x2632535c97b108f 0xe0a4c6c45d144e 0xd2c38d8a6d9bd6) (w 0x371428f857f0eee 0x196253ecadd0cfe 0x178c276826109ba 0x16cc4ac858d1d8a)))) (q (q (q (w 0x197c30a8b85148e 0x2e143e88a469527 0x1f4642b86150cbe 0xaa450e8a7f14b1) (w 0x35aa52cc85705fe 0x293e29d8a4f14e2 0x168438d89cf0cb5 0x149465184f50eee)) (q (w 0x23742b88457048a 0xa0448c8615149e 0x2f942298234848b 0x3dc1408a7d0cfe) (w 0x17d458c423581ca 0x8d408b8d23076e 0x91448881c30ada 0x248452c88a71042))) (q (q (w 0x231c43a8a6b0fa2 0x46415b88471232 0x8d60a080dd08fa 0x91629d85b7012d) (w 0x50408c8d251d09 0x8d611a89070cba 0x131433588091b09 0x136611a814109b2)) (q (w 0x1d6c384875d13a5 0x149c11a47d18ebe 0x223a08cc11909b2 0x1c4211ac1411e2a) (w 0x3bb226cc38312ba 0x149e4a389430662 0xa22404c7110e2a 0x82e179820b055e)))))))) (q (q (q (q (q (q (q (w 0x4644ff8e870281 0xe8c04283908513 0x14ae653887d0a56 0xa2608c8edd0511) (w 0x263c7724235846a 0x4640f48141108f 0x25ea43ec2350512 0x21f4295497b8512)) (q (w 0x46442b814101ba 0x14ae11a828911ba 0x21f61448f150281 0x223c08c806112f5) (w 0x83a030c28910fa 0x1844908235108e 0x2fc0f481410a56 0x18614489190232))) (q (q (w 0x2fe1f3841b074d 0x11cc52385b30bc1 0x185432f8a93170a 0x180c17a41198b1a) (w 0x3afc5578b068283 0x291c5ec8226841f 0x65c0cd8e62846b 0x180c1578b068513)) (q (w 0xf9e0eb8b9905e6 0x20020a5c1230295 0x24f40a1452b969e 0x21f626088e2908f) (w 0x143c5fb493d91da 0x184122865d1a7a 0x18444c853b14e2 0x25ee24d85190996)))) (q (q (q (w 0x263e2c68a4b1a8d 0xea462249d38cd2 0x274c46688ea9497 0x1844bd893d119e) (w 0x24be4978384919b 0x219c466806111d9 0x233603087f500c2 0x17a249ec9330285)) (q (w 0x29c0be497b88ea 0x27ca527c50713a7 0x1844768a6b860a 0x986130822694fb) (w 0x2262466ca7d1199 0x23364668a7d80c2 0x1d422d8be30d71 0x288c1bf4a7f917e))) (q (q (w 0x288e1a38ced0286 0x20c61cb83931061 0x27f2549c1a91911 0x233219ec33d0696) (w 0x19ac6994aaf92ae 0x251c6e8836511da 0x18408981430d66 0xdec110820495bf)) (q (w 0xb6c189892f04de 0x1aec38c86b513aa 0x251c17281bb1ba2 0xa7c08989570d66) (w 0x23a42144221919a 0x314c222850f1b42 0x8ac1c243138cba 0x314a474c345058a))))) (q (q (q (q (w 0x2b7c11083130e9a 0x251c3bb8dd106ca 0x1ad435986bd13aa 0x2204466829f155e) (w 0xa04497422180c2 0x37441b287af1242 0x1acc35d89470e32 0xc4e08988750286)) (q (w 0xc4a3d7c06111c5 0x233416d831113e6 0x24cc55b42218442 0x233603088808627) (w 0x1b5463242218442 0x1fd236acb1d0cfe 0x886110892f80c2 0x127a557c0690cfd))) (q (q (w 0x2ae21c6c38b071a 0x4443c14adf808e 0x62e0cf818a8f07 0x7ea573cae70321) (w 0x2dbc38c82b98572 0xa040a386b90d76 0x2c8e0cf81f29627 0x88407580611029)) (q (w 0x62a466c8cd0443 0x62e16d872f053e 0x2c4e03c85711625 0x128425184f915bd) (w 0x1c6c37182b88943 0x2c2c24e85228573 0x2c4c15c87350eee 0x15c403c84570502)))) (q (q (q (w 0x2b7e28b8b528e6b 0x63c33a86a501fd 0x1a962428dec81ff 0x14862b8802b0a41) (w 0x230622b82811181 0x1f2a466c8cd125d 0x3b32497c281050a 0x2ea589c303023e)) (q (w 0x45c2894b478142 0x2d3e07a867e8a27 0x68a5cdc1251331 0x2d0466c4ba5804e) (w 0x1adc0a14bbd8286 0x44c5dfc0eb0d6f 0x1d446e4bd9853e 0x16c456f4be38fbe))) (q (q (w 0x2ff679d814895bf 0xf8a616c34701d6 0xd1c5df47bb8f76 0x17cc4314bbf853e) (w 0x1592431c92b05ca 0x357442447d38fa6 0x17dc431492b8336 0x42431d4c438a5a)) (q (w 0x313627f8cf4988b 0x89a630c51719d1 0x18641778ebf0b6a 0x36322dac58d0bf6) (w 0x44c6214c67854a 0x31ee0e183af1887 0x2f3a653c3651d65 0x17ec69446e98dd2)))))) (q (q (q (q (q (w 0x256466089c11a8e 0x15b446a4cab8b1a 0x21b24c5c98b11b6 0x262c43988650ad6) (w 0x31ee2b78c7a99db 0xd947348c49164d 0x16cc7a04cef8b42 0x341c6308f3e9a1b)) (q (w 0x343e22786e498c3 0x5d2017c0a7005d 0x316c41541758652 0xdfc13e8dea98b7) (w 0x2040ae4d11870a 0xe343528e1a9a53 0x2f160368bc49a8f 0xd2e1a582790709))) (q (q (w 0x17640fd839915d1 0xa0e141807713ca 0xfe24f2c2ff06d9 0xa407f4d51889e) (w 0x35561b48b4a81ff 0x1b9c19ecd11067a 0x363608a8e069af3 0x39826cbc04515b9)) (q (w 0x1ec34c8677090a 0xea424e87d29b47 0xf8c0128da28fa7 0x63c1d787a107ba) (w 0x1b9c19d8d108f43 0x36b65f28d789b47 0x1a0a671c11319c5 0x1fea6d9c0ef01c2)))) (q (q (q (w 0x3ac5114dbf919a 0x2c961d78b249447 0x320a6e4c3391369 0x37ac58e867f1b1a) (w 0x12146204ddf86ce 0x37863d88a509883 0x379608883b714a1 0x27e452882df0ab1)) (q (w 0x37a618183e694a3 0x16f239ac7351611 0x12cc134855f0882 0x195c32c85fd0c76) (w 0xbe4325860a9bdb 0x2bac473495592aa 0x259a6fbc9f3123a 0x247448a856b08ae))) (q (q (w 0x15e42b9865d0cc6 0x31d444449678aea 0x23d445089191bee 0x2674708881c9bef) (w 0x1e40a486b513aa 0x12ec46b4dfb81e6 0x22244738dfb1c0f 0x2464182830110de)) (q (w 0x1ff445088f51bee 0x37dc25f89189bef 0x16b45d64df791ea 0x37ee5168492975b) (w 0x29e2705c0f30285 0x386e1708a79837a 0x1c2437e818b0579 0x15c46cc4e21853e))))) (q (q (q (q (w 0x26620c80989c47 0x89a715c4150b11 0x5dc6b6832f0526 0x118c1468a4f014e) (w 0x2c441e54177830e 0x159417b85ad0962 0x2f0417241878ac6 0xa7c07080ef14f2)) (q (w 0x158402f81e0851b 0x264c315432f8ac6 0x18ae1aa80f9057e 0x277e0d0839d13bd) (w 0x181a527cd410ba9 0xbea0ccc1990336 0x1844414d4180be 0x3ac40b4d6d9102))) (q (q (w 0x30bc0308d3c9c5f 0x38d603088fa9c63 0x1262724c079184d 0x1af40788149004a) (w 0x396e3b6899d0eee 0x2f626f3c56b1bcd 0x840a14e5d86aa 0xedc6214e61828e)) (q (w 0x39843414e638396 0x1c544a3833117aa 0x2cc2914e678e22 0x2574359876b028e) (w 0x365c0a34e6f8226 0x1af45ea82e71cc2 0xfe462c87770e12 0x2c743778e6f09f2)))) (q (q (q (w 0xe0c1a6833f04ea 0x9d60898ccf06fe 0x51c62c80451b49 0x2f5417384f91cc2) (w 0x251c4ae8331134e 0x9d438887150e32 0x2c7213ac113199e 0x387262cccd1180a)) (q (w 0x17c7324d978a06 0xd4c48f4e1d9c9a 0x10c0128a3a923f 0x50c0a484990926) (w 0x29f653e889a9cdf 0x162a141c45b0505 0x29922c5c6ef0f1a 0x2a4c3b34e718552))) (q (q (w 0x2c4c6f48129029e 0x2a4e183883d15ce 0x33142d089171a7d 0x39c444083490502) (w 0x2a4c433857108ae 0x27cc477813d12ea 0x32d447584c511c6 0xc1c65a4917860e)) (q (w 0x18443078bde9527 0x39f61a4837c9bd3 0x32b62b68cad1c45 0x1bcc73fc349057d) (w 0x37432e8b3111de 0x196c0ae865509ea 0x1dc2d087d50302 0xa045658cad00c6))))))) (q (q (q (q (w 0x832598c56b075e 0x1d9c04581a914de 0x2cc44338ac703aa 0xa742ff86030562) (w 0x20f40dd8a6506ee 0x355c7388881060e 0x4f44ba891711ca 0x13144718a9311d6)) (q (w 0x245e09283071332 0x3222537c3af157d 0xd45224abf860a 0x2a2c0458830958f) (w 0x2c4c18181d70412 0x250c4b587629063 0x50c35a86b313aa 0x66c2b24a8b81d6))) (q (q (w 0x142c73b4b13832e 0x18846044b318a22 0x30260cd8195042e 0x109400684c7074d) (w 0x66c0ca85410a7e 0x197420e4e7190ae 0x1f9e73887e6883b 0x3172738c2810e81)) (q (w 0x3a3e0cd81970026 0x102e28585110815 0x150a6bbc6151aed 0x3a5e0cd81950b1a) (w 0xa7c07380fb0d5d 0x110c2238d828d5f 0x39c70a4d8382fa 0x3a6624084929c2b)))) (q (q (q (w 0x17f42d883cd0965 0xf32755c6570cb2 0xd2462d4eb38872 0x6545474ec58672) (w 0x14fc2cf8a8f8336 0x5c00688c89d97 0x15ac6f14ecd8026 0x11ec0898e8f0f52)) (q (w 0x19745fb81990f26 0x3400b849b0c2a 0x13d43f383d10026 0x3b460ca85409bc7) (w 0x31cc1fd83a70336 0x13d41e885bf0cba 0x662773c00d10ae 0x12a658986150952))) (q (q (w 0x5c6f1877b1dce 0x378e42b8013001a 0x12a61e884a91d1d 0x173c1fd858312f1) (w 0x6542df85a10b7a 0x15ac1e8821d0336 0x4c00680170f52 0x102c608842892f3)) (q (w 0x249c3bd897916a6 0x1ea430a819908f6 0x1c6c4a1879f0952 0x148c3bb876b0ee2) (w 0x4c00680171bc6 0xccc85708ae 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,810728206269186100),(23,62871780490838325389951121),(28,6235476935654773530676),(30,112163609419941),(37,13208337187768711176199),(39,84929621543246900267909127),(42,963883583378350217),(48,16979255381),(63,178283314408939000453610389508),(75,136905171460322),(76,9887945740058032709636),(81,539804728798110070748749037703),(85,999912927468396679),(86,8523413693230765957263),(87,113260906021007),(88,428359293447726618612752400430),(95,114912321380484),(99,15717068780757343856017412),(102,1531270604228059155),(103,124824616366432827151122451),(108,100067639189659),(109,14363025563),(126,15717068780756244143063044),(127,25388807397082652290990086),(140,1139543210366247074),(141,767606847874518221259964350482),(152,136353871487108),(160,1022421581367271574),(165,810732055700734004),(170,9445872513899808006341),(176,1270067325613342747),(186,7010614031154278482062),(187,4888617854600751663620689457455240),(195,596756922740465179745760723110),(197,421967749017621098016838501415330152333316),(198,1139543211977056432),(199,548888),(200,140754199961769),(201,32040297801484556246286402),(204,9334786650165211635774),(209,1315075283132653572),(210,1315079681447600132),(220,810742502202318980),(224,28412966863738020437499911),(230,10847144917140509089798),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981531652230),(254,1121519466946756632),(255,1121523314164293729),(256,77380144857950868125065383),(261,470472832268416307988763123848),(263,42540184515161070490327968352728064162),(265,1806001728584532012),(269,6789226072426266509462),(272,76473081297118850762317849),(274,208915598770267),(275,102266259734690),(282,77380587498728999716487330),(287,124258572869796),(290,16711999695),(296,1927609364018274324),(297,13577312602188096593959),(300,208915598884909),(302,111225344855139286881009711),(304,860289795288826018),(307,436899197473169428),(310,13221855373),(313,14610330271413866733609),(314,2535563673064448460006931931799569),(317,139104395755684),(321,911223011752229737491532685329),(324,16175128739),(326,540419908405385789073630399235132445892629),(331,1121528262100385816),(346,837769598330101906),(348,130870057134768111030018056),(349,18135842874291025357209612),(359,761166618121920597),(372,2109625640725028670359478737354774),(375,139103388934313),(393,154488967798857),(401,15237452002731508555814),(402,155039394127890),(407,8781690634856698331304),(408,3449113),(409,12282405017),(410,124258908332187),(413,1819512527668027438),(414,14906410425567597223965),(417,1711436585125765149),(421,175924880678941),(424,51177427936563469212387985891740778502),(431,16912982196),(433,140754199847065),(438,828762948898046100),(441,1040432131183337622),(451,80273342496835),(454,188022797295683),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,1459208065542299652),(467,112163609419908),(476,6612798422729536300421297610293289),(478,1085494518957596873),(484,1035945575865450695),(485,963883583378350214),(486,1035941177416278150),(487,1035945575865442438),(491,2535556245424471096730552237522982),(499,8523224525002107068578),(501,1062960026334036105),(502,9187302803108221173913),(508,15053020595190753755202),(510,923326993851793540),(512,886468435344661454830715985993),(513,932334193106534532),(515,4612172453919945277469),(516,986377388634980484),(526,9335174029561080299694),(527,1135007721545826428),(532,139104932700348),(536,89162190343223924555874370),(546,140754468593854),(552,3657476037802967013552518815928230494878187526),(566,27381252195),(571,140754267414711),(582,119861130453138),(584,7674750867053080797319),(587,25692699239116720285319180),(592,56826565865771390820551685318968942596),(598,562996686692442132),(618,1531276106215890964),(620,3468379733113528778777),(621,6789203543431737425944),(624,2629913),(626,75566202618110426616389815),(627,1013430877135978650),(631,16913268957),(633,119859452272786),(637,32040076422541273222185026),(646,136354408882380),(649,11437373169107428777991),(654,34155954870293305093668937),(656,34155733401252737667211269),(659,127254679916888010556358663),(661,1080947480969519125),(662,257522661221316976361771155481),(668,101166882300067),(679,69823804916390844010201257),(681,16979878000),(686,34154847844943360432480276),(699,69517404073944176476626992),(701,15384967400829514850329),(702,1387155418165714973),(703,53332622671920),(704,84931097580054907558871062),(708,1639371844329504812),(709,37480722275684918933962796),(714,3579091736499086352409),(719,1135039063399170220),(723,1648379043718479918),(724,1648378493358686254),(730,77380587638373575728373922),(734,1080995317645164718),(741,101717107875892),(751,33853944816841031409844268),(764,1927607717301207090),(777,1783493630414766138),(789,37783433354946639397535773),(791,10920981438528873611272),(794,2287612460463764455441),(796,103064763508823717417771046),(797,1130507972356915350),(803,1040454673118060696),(825,2804229396311381688324),(826,1751936540138848260),(827,1769950938648330244),(828,1265541735216627734),(829,1261038134985170951),(830,1751958533056086060),(831,1823994134176776196),(832,1878069768117198868),(833,1842008532686258180),(834,77682782190773638266167432),(835,4612122911575734919188),(836,270242367599198228),(837,1400667318371532822),(838,562984041973194790),(839,11843318661460032880688),(840,1769972931565568044),(841,1261037034399662085),(842,382851049981132820),(845,3318029),(846,15089778950056423038980),(847,3514641),(848,3547409),(849,89464680079540369936924708),(850,1540282755446136851),(851,3252501),(853,3350805),(854,6678482547142590365841),(855,51509329334361160360861263421866418182),(856,3350807),(859,2213848007114865426452),(861,3514649),(862,3547417),(864,3318043),(865,3416349),(866,9445818463005617758384),(867,3514653),(868,3547421),(870,3252517),(872,3350821),(874,36997716954740925359774937684648262051865944965124),(875,252559716987521837668862312452),(878,13023869716791220813832),(879,163279154610184),(881,3547433),(882,14499618272979467206722),(883,14942340130748496445506),(884,1764750391388116592179034271719444),(885,1121500773102297223),(886,11364329324686472552473),(887,1842030525603495980),(890,3579091736498750930966),(891,1391681010038964244),(894,3547445),(895,140754199961781),(897,3449143),(900,3547447),(901,3910993502292410744876),(902,3350847),(903,193520556646417),(909,3547457),(910,3252551),(912,33853944681730844303654916),(914,3318087),(915,3318111),(916,1121496369216421942),(919,1491011),(920,180875367694404),(921,12138426031493557567526),(922,279803768539683866969412804633),(923,1878068121400131634),(924,1896082519909613618),(925,680090278480257044),(926,193521630584849),(927,80273342496875),(928,756685010740740136),(929,2271892346101135253292025345753104),(933,187468410421256),(934,23624147041),(935,15503646895),(936,841883854657747412419073966085),(938,2810153),(940,3449175),(942,3481959),(944,140754468847806),(945,12618036865013211799574),(946,900800198816596040),(947,80273342496852),(953,89464679944432381115809817),(954,1134987379439861884),(956,1080944183911415920),(957,963850593599782998),(958,77380587633869977376202933),(960,127008760193063),(961,1261055727171215367),(969,819735405523927094),(971,140754267414591),(975,3481969),(976,3992298951315386838975187211220002973461708816),(979,911199133069589422702045438032),(980,1035908187637710950),(981,684627416702812184),(982,1008886589873487968),(983,139103254085719),(984,262474421489161483201370275844),(985,51177427936563469212387987540404125700),(986,105016045502636),(987,136354073264332),(989,31435023117833409453539336),(990,99517144965267),(994,1445724203889631252),(996,5608193049459698343960),(1000,103669226418631032005124134),(1001,767592648161374726387134816306),(1005,76472896937790899244826756),(1006,137454927200439),(1010,138001058799764),(1011,1335320),(1015,37480722203628425615786028),(1016,1116993323170717828),(1023,2693494877130267500564),(1027,591805162583386717836973244549),(1028,11843201538727361036295),(1042,8389533741),(1044,123159664853065),(1046,139104194666718),(1048,8523220013705361375385),(1049,8892344075504718184593),(1050,9298244481827028148372),(1051,9445818463005818855569),(1053,9445872508950126370961),(1055,1535760461839237140),(1057,3210116314928714555412),(1059,3468379737509561810964),(1061,69823804974946435258982551),(1062,1153054011731747021),(1063,279808000370424893023302664236),(1064,1139547611097268412),(1066,15237433991081509568537),(1068,1531353631180890194),(1073,257522661221262924919569956886),(1080,4169401049956065902600),(1086,136902687326292),(1093,75264155175736658945974320),(1097,1139543211305771170),(1098,6789226075725002719382),(1105,1035941177416278159),(1110,8486403092793753395252),(1112,983027757818548728225922727940),(1114,6789217068525546537093),(1116,12080619581),(1117,1085494518957334694),(1118,130857387352233),(1119,1261048029516038161),(1120,4169401061504159547433),(1122,11843278096073809510436),(1124,136349240836228),(1126,1139537711398584407),(1132,31434764813864688064708633),(1140,1441321209106374676),(1147,1261038133911388179),(1153,1387177408666705956),(1158,1396149973305188390),(1163,136901479833684),(1165,10330568516986596392967),(1167,11363757328498919055401),(1171,12618036868861838114889),(1172,12618036870511105556559),(1173,136905372229734),(1174,3210116319877456404500),(1175,92368641335345),(1176,1396146124611698710),(1177,2892057),(1178,436900842579329032),(1179,855785096552554646),(1180,1540282755446382614),(1181,14021056788619290386500),(1182,194065480204308),(1183,3468379737509561810952),(1184,11363577188362450542617),(1185,3383639),(1186,60450460408816211336028227),(1187,3383607),(1188,2547993),(1189,2287643992258225815572),(1190,3416445),(1191,4612194978516762697788),(1192,1441214007326769169),(1193,131401304367238),(1194,75264155495535668702265494),(1195,1261055728110739476),(1196,1153060609606951132),(1197,2810137),(1198,15237433991081979469849),(1199,139104932954332),(1200,186922815889428),(1201,279253416688271382),(1202,84122774044756),(1203,9482747909024709877833),(1204,11363464594523139842073),(1205,1387154318519672857),(1206,1035932930072174726),(1207,1062970470419103796),(1208,130300450308180),(1209,10268344392),(1210,5637734424),(1211,10268442696),(1213,9445818464104860745873),(1214,6443040792),(1215,2892061),(1216,8523224525002509721750),(1217,1544781406935744532),(1218,89464347903039054343880711),(1219,187470893776944),(1220,32040039506532928642973762),(1221,1080990367828746281),(1222,62128917037073),(1223,77380587629366378084335784),(1224,129755862302857),(1225,3121461),(1226,13245226163519336554518),(1227,121509458256037),(1228,101167352037526),(1229,101167352135830),(1230,3416405),(1231,1589817402269605913),(1232,1062973768954421416),(1233,139104396001476),(1234,1040455773166575782),(1235,3514721),(1236,2892097),(1237,34155733401264832295256071),(1238,279256165802983460),(1239,3449173),(1240,20737433680),(1241,101715093651496),(1242,140754468831420),(1243,9150274191577006022788),(1244,26297162171439285639913479),(1245,1860020734655873062),(1246,11363577185613537116185),(1247,193520556679241),(1248,1153060609002799292),(1249,108207346826211459544408102),(1250,226505905651792),(1251,262470492037476332793191841836),(1252,8892330547111032938668),(1253,6789226075724801294471),(1254,7933005284632488460420),(1255,21476401200),(1256,846777897297813652),(1257,8191286718314249896081),(1258,3416373),(1259,112163609419911),(1260,562997787881807901),(1261,120410953269398),(1262,3136315816840482029588),(1263,210474592351280099663320088581),(1264,13490135126),(1265,10268360776),(1266,824258247879999636),(1267,3579060210201847570461),(1268,1139547609822044322),(1269,279256163923705876),(1270,436895898468384788),(1271,3514709),(1272,1391659019605147668),(1273,16980582584),(1274,140754199945385),(1275,101166412488840),(1276,3383655),(1277,15384967400829514850324),(1278,1819512527466643500),(1279,139104932405401),(1280,1121498023382663192),(1281,1035927981732978822),(1282,3210012724991399206937),(1283,15167824005),(1284,4612235486722340921369),(1285,169882936098876),(1286,4612235490570833002516),(1287,129757540491469),(1288,1445688469291941908),(1289,14020543399703388045372),(1290,152458630924802334858062705820768063848457),(1291,8855455092055700259016),(1292,1121498017678393368),(1293,1121498015665127448),(1294,100617461899397),(1295,3121473),(1296,68727664525341),(1297,792374722761754633654071697433),(1298,27917778992),(1299,21542740048),(1300,1017933926403367090),(1301,13208364209916567248966),(1302,1387154318989631508),(1303,175930249445405),(1304,3449161),(1305,3837359660480806289416),(1306,3837359660480806305800),(1307,31435650401713008532832264),(1308,140754468847838),(1309,32039670540121858879045636),(1310,421967749342159458715783104809592705564676),(1311,27918082142),(1312,176473294159880),(1313,1135039062660972740),(1314,76171182140342292813521032),(1315,1139514621721690274),(1316,3449129),(1317,12101960436988187844616),(1318,53331683164208),(1319,11843318662559812943920),(1320,1022571721747150195295640870967),(1321,229256563998780),(1322,563017030140936252),(1323,563017030140821564),(1324,1116993325049782420),(1325,1139547607070425183),(1326,1387141674270367780),(1327,828762948898160788),(1328,756688305986535445),(1329,828761849185075333),(1330,136901480038553),(1331,2793801),(1332,123158725328983),(1333,139104932520105),(1334,14906410421715883917356),(1335,34155954870293305093595158),(1336,139103389196489),(1337,139103389196452),(1338,1139534964633067667),(1339,1396149973036736550),(1340,2150098843603716459575852614696964),(1341,1531271707766267929),(1342,139102583701558),(1343,34155991655681863155089425),(1344,83571272818712),(1345,1126024165750956215),(1346,1540278906014556182),(1347,591805162583386717836973244550),(1348,16912982191),(1349,31133049917337438513209366),(1350,27649646686),(1351,1679523),(1352,1265559329550417942),(1353,136905372393625),(1354,563017030878871612),(1355,436900846740586566),(1356,436900846740611142),(1357,1139534965237235890),(1358,1531270608053510173),(1359,154487088627732),(1360,562996686222671901),(1361,53332622688316),(1362,563009333559427132),(1363,132506252443793),(1364,1153054011731607725),(1365,1540282755446382662),(1366,257513593650417505646485487624),(1367,122406432757867286043369476),(1368,3210116313280386670617),(1369,279256165802983444),(1370,9335070422577039343748),(1371,193521630584905),(1372,30830486416546749686530052),(1373,9445872477612233072813),(1374,138000387637410),(1375,9187518980837935972488),(1376,28412966809694825110355993),(1377,1711436586065731629),(1378,3514697),(1379,623994324093684069876196778117),(1380,257515709381291302889053274120),(1381,34155733401264832295256072),(1382,5192893608504768814835734632743062),(1383,15503769766),(1384,98961750958101),(1385,27918999649),(1386,12581147876616525348872),(1387,8338666980383270805524),(1388,186925231808532),(1389,14021056788617746677780),(1390,1787965337157812228),(1391,139104932995279),(1392,562996686692458516),(1393,228700096462856),(1394,1121499673590669445),(1395,1121523313090568342),(1396,13154230309),(1397,68725181423641),(1398,423386199433068564),(1399,1261048030589820948),(1400,14021056828202850025557),(1401,1261030437330010129),(1402,1017933926738911410),(1403,15385147574503235821645),(1404,277331515939624790701357154348),(1405,382843353668198422),(1406,819738700769837077),(1407,186926976639044),(1408,846777897297813668),(1409,2150190453584585897409895756611588),(1410,900799093062967305),(1411,8523413677835724071074),(1412,34155733401264832295149588),(1413,99136086609449551411879961),(1414,136904701657263),(1415,208923115102330),(1416,896317493198864519),(1417,15503769763),(1418,6641584539998018142233),(1419,140754267414718),(1420,257522661627167870579594543126),(1421,1116976276310761527),(1422,1783483730447679532),(1423,93700975464149376611794982),(1424,272378244514514778272773226518),(1425,89462466222551896017911816),(1426,812120101642940573180854870041),(1427,11437445230550093045801),(1428,563012079855206445),(1429,1878069769795043388),(1430,1441214007326769193),(1431,4169450606599229538352),(1432,1004420928095289396),(1433,15089828501747556081668),(1434,141303955292272),(1435,132504910110884),(1436,9335174030111373131952),(1437,124258572673188),(1438,130857387352239),(1439,109955995115573),(1440,2531609),(1441,169876224376840),(1442,9445818456958035165359),(1443,7674566190327542120583),(1444,3800421139085892173844),(1445,175929444253743),(1446,11363577184513824161817),(1447,122406174444905658178486278),(1448,3481929),(1449,139104932970718),(1450,436893145997934600),(1451,1481731012152557588),(1452,1121499673590669476),(1453,18858098736),(1454,1121500773102297238),(1455,139103388934308),(1456,12544803873803939233812),(1457,2287643984011888607240),(1458,2793753),(1459,124257968619629),(1460,1134975281522745365),(1461,229253879316500),(1462,2810165),(1463,3481897),(1464,31433842382079911780335624),(1465,140754267390135),(1466,3210116313280386637844),(1467,136354543165644),(1468,15973703870),(1469,136901480063126),(1470,138550679412790),(1471,117653516034101),(1472,1391660119317979161),(1473,4612235510914549719069),(1474,1153060609606951100),(1475,53331683147824),(1476,8855401035659521876039),(1477,175925887311889),(1478,186926976639058),(1479,127008760733831),(1480,140753462124734),(1481,1022420481855627428),(1482,16711950520),(1483,1022418282630906004),(1484,105015642783906),(1485,101167352037529),(1486,828762948898250902),(1487,1017928977191755954),(1488,1878069769794977812),(1489,6789226077374270161046),(1490,1315075283132653581),(1491,10201768071),(1492,3468379745755899019284),(1493,132506319429833),(1494,132506654990534),(1495,9445818455308029493410),(1496,138551887462461),(1497,11438134369258574372886),(1498,382843353399721992),(1499,382843353668198408),(1500,138004548583588),(1501,1153043562075881634),(1502,2213857015963387609108),(1503,247727118509875222),(1504,14647012062339038109700),(1505,123314603042287727034376258),(1506,1261030437598470149),(1507,1072087508416986776079123554312),(1508,9298240001318688718980),(1509,175929444237353),(1510,1657386792460812336),(1511,84628017435285879810891796),(1512,139103389237426),(1513,1396163717401862163),(1514,1396149973036507155),(1515,140754468659390),(1516,3210003715043230982169),(1517,8191210140627239051399),(1518,207993875794555023565875363844),(1519,309519165997544756919495245870),(1520,108202698242201285109932073),(1521,1117002668414541833),(1522,193521630584909),(1523,1261048030589820950),(1524,208924121587772),(1525,25502392427),(1526,1585329198557044785),(1527,208915598377019),(1528,208915598368797),(1529,1017921280006226052),(1530,139104396099806),(1531,140754468716727),(1532,139104395968702),(1533,1139542110049312935),(1534,2213847999418284015624),(1535,1396146124343336982),(1536,124258237055125),(1537,1711543788650332205),(1538,25502392379),(1539,1261054627659587589),(1540,16107462781),(1541,140754468659383),(1542,1153054011261845680),(1543,132506655056073),(1544,21476384830),(1545,99135754491495030974652441),(1546,207993875794555024665588318212),(1547,108312969494662),(1548,10920940888539839766533),(1549,76171551124778208997392574),(1550,31433842382078812268691464),(1551,7416419872882549883013),(1552,950367285595668612),(1553,65894390187793823386845316),(1554,14021056788617746849869),(1555,194065480204296),(1556,1819512527466668073),(1557,1085494518957400239),(1558,238710573406298120),(1559,981902380337037398),(1560,130857119236286),(1561,29058646076),(1562,186923084324932),(1563,279245718563225617),(1564,1639378441399312428),(1565,1950105370647273477),(1566,238045945315336),(1567,89464348038150891455676424),(1568,1540282755445891091),(1569,31435871731111196889497625),(1570,1130507972356915223),(1571,1121528813870366817),(1572,2941239),(1573,1153054010657570978),(1574,9445858998152788189403),(1575,118209849516210),(1576,139104932954300),(1577,139104932839614),(1578,2292169806060729590862042806558728),(1579,1126021966526472382),(1580,14611532850166615588910),(1581,103366442377268),(1582,8523413693230765883526),(1583,999917328869679127),(1584,1153054009650938018),(1585,279256165937201174),(1586,93702598165064096694992915),(1587,2150098842696874529921138170052612),(1588,8523413684433464918150),(1589,3800308532600855928854),(1590,31435871618512959398289416),(1591,436900846606368788),(1592,9445858997602965242062),(1593,9445872508401847353550),(1594,118209849516213),(1595,9445818464105330393233),(1596,8276134276314787336632057165553712),(1597,3800421132487614603289),(1598,175930249560117),(1599,569510151105249558723380183174),(1600,1396172513025081391),(1601,11437445226701466550279),(1602,3456759802610970293228846808983953707041439748),(1603,10330541512983971045396),(1604,8523224525001905701000),(1605,13208945174268498165798),(1606,56494339966750295211703265134423097348),(1607,1711436586065690677),(1608,1153054009718317232),(1609,436900846740586518),(1610,1153060609606516909),(1611,563003286044172348),(1612,4612122919273994035229),(1613,131404995559591),(1614,1017923480170299524),(1615,13208377720165357969481),(1616,24763965520),(1617,4169459613798484279344),(1618,4612122919274128310294),(1619,140752387432511),(1620,9445854485203150176280),(1621,9445872513350387859624),(1622,2292184663154700393794777030926374),(1623,132506319233197),(1624,1121527164602957921),(1625,15839584420),(1626,16712081592),(1627,15839584452),(1628,15503753325),(1629,15503040581),(1630,1878128046595809340),(1631,127006882062471),(1632,139104932995256),(1633,69520245219352135872135336),(1634,136905171460193),(1635,1139547060267884750),(1636,123160135155919),(1637,1279107510351142932),(1638,1445703314645237782),(1639,53332421566486),(1640,208928685137965),(1641,139104932520117),(1642,12617964804669589348377),(1643,137454457340082),(1644,1387141674270367764),(1645,124258304163973),(1646,238051851206697),(1647,100617260679318),(1648,77682819084261786960437417),(1649,10330568524685056909337),(1650,1531270607113789465),(1651,3991977687542609296293890848427492571015880708),(1652,140753663410351),(1653,1153043562142892182),(1654,1080990367829262441),(1655,591793068823685046524677890089),(1656,127008761307337),(1657,846776247090618516),(1658,1153058959735447774),(1659,487301963811353665401371977905545115148292),(1660,1153052361591742654),(1661,1153054010859184318),(1662,11363577188362316300317),(1663,3837359656632179630088),(1664,16980517084),(1665,136905372377257),(1666,140753462108350),(1667,140753663287486),(1668,32038674249289998237212676),(1669,9187518942350196416553),(1670,9335174030109359595665),(1671,973052910991602402545413726274),(1672,14906410425567597264951),(1673,4611965271844411818006),(1674,175926021529617),(1675,9224412488229828575378),(1676,138551150084251),(1677,15385134050509878386741),(1678,999917328870719623),(1679,139104396001444),(1680,1017925679394881668),(1681,3800421137435417001991),(1682,140754199945369),(1683,138005421342951),(1684,55616491349509745386070151),(1685,999887088273317903),(1686,6789163015433339699335),(1687,1396163716931960851),(1688,15503753380),(1689,140754468741310),(1690,13577312605488242302993),(1691,1135039063399170237),(1692,1040455769877766279),(1693,110628149976019908373700661),(1694,119860593524820),(1695,13577312605488242360361),(1696,7342659925882862485639),(1697,132506654916774),(1698,1062973768954380456),(1699,123625283051928447866822660),(1700,127006882062505),(1701,15089819494550180372486),(1702,981897982155882520),(1703,140754468438189),(1704,1010191112170163810792387452994),(1705,77380587633858430155210914),(1706,175929444196399),(1707,136894969708568),(1708,1878069767647412269),(1709,131957436235919),(1710,136905372786914),(1711,732948758678933967724783665156),(1712,1139548160853287132),(1713,1747425245675167748),(1714,1441220607818833937),(1715,563017030140936221),(1716,7932928714643804070023),(1717,16644825292),(1718,139102583685172),(1719,1261030437329993745),(1720,1157556511042060466),(1721,139104396042404),(1722,950360688592978068),(1723,16980517052),(1724,6490650879657268016648745268994077),(1725,139103388999853),(1726,1008890439305035872),(1727,12819202210),(1728,215421516141055859897210675204),(1729,8191322756459131043990),(1730,1153060607928737954),(1731,16980385975),(1732,1157562001754292308),(1733,1139547611097129129),(1734,14647106643980540108804),(1735,108202698242201285311119367),(1736,3136225748696426758169),(1737,1121522761320939592),(1738,6247145584145743035067464222392326),(1739,139103322169534),(1740,111225344864159682557190192),(1741,4169459613798484279337),(1742,3468379745757912309780),(1743,3468379745757912342553),(1744,1008926177124515936),(1745,53171412006152339592386521243599675438),(1746,262470492037476332790507159556),(1747,14906410421716219519017),(1748,815249950523097250),(1749,1072180899670766655730818007062),(1750,58492522465415955934092620724577951773),(1751,981897982156275784),(1752,123160269398220),(1753,15089733919008555704326),(1754,46183045341205),(1755,3556974613),(1756,824258249356419222),(1757,14161494171),(1758,129755526832261),(1759,9334863232799689334808),(1760,103366375415977),(1761,1040455773166313607),(1762,119687567288493311217205314),(1763,75262642858011976906588310),(1764,140754468831293),(1765,9224444015624163000482),(1766,1387155418031472669),(1767,262470492295739760873408970758),(1768,11437373172956055117849),(1769,1441220607819104301),(1770,14905478176593219559468),(1771,16712081639),(1772,1062961675668586628),(1773,103374594950219900188172295),(1774,10330559516384411435016),(1775,3456759802611396243639982158753626492445540356),(1776,562164749188525324883156363724867061825540),(1778,124825649627337670323806215),(1779,99136086636478846428848196),(1780,37783470270965980770877486),(1781,1819512527802261548),(1782,77380107892408975294390422),(1783,8191336262859966857351),(1784,8191336257911895941255),(1785,1121520016099434630),(1786,89464347903039054343864345),(1787,7181353014),(1788,1035941177416278183),(1789,12545173125540996358164),(1790,828761847171686451),(1791,139105067212964),(1792,13208422760010325221414),(1793,1022569908321486752808014635049),(1794,175925551824943),(1795,136903626940488),(1796,170979897286676),(1797,1261054628464893974),(1798,1531270607449260037),(1799,111225344837124888237309997),(1800,1531393203801333789),(1801,1950287892530503709),(1802,14647097636781151133702),(1803,13577312602189103489072),(1804,178284826525543290864759021572),(1805,421967748591700400767235875257951832915972),(1806,16175128711),(1807,8296352310013454361379438493581316),(1808,589386673542727774707744133008072867201028),(1809,111225344864155832655675433),(1810,208915598770235),(1811,10920981455571303841800),(1812,13577312604388730732561),(1813,1639371844329447468),(1814,208915598762037),(1815,963817602814255125),(1816,1139530566855147724),(1817,140754468790447),(1818,139104865665109),(1819,824258248752439446),(1820,140754468397151),(1821,391859898503315476),(1822,1022421581300023446),(1823,1040455772025577607),(1824,10920940892388331790341),(1825,227056332455986),(1826,1387137825308483604),(1827,83568588398613),(1828,1589810803387867158),(1829,7305658333200229924999),(1830,16175128774),(1831,55009703852675829296709685),(1832,9335070436322008604836),(1833,8032567097705384015269002236706852),(1834,208915598770227),(1835,9224371949784257527958),(1836,1134975281522974741),(1837,194069506760709),(1838,4612077861835095908377),(1839,104465954168995),(1840,153933305790469),(1841,3837386685925652897799),(1842,16175128742),(1843,1012731970867714610003559235590),(1844,108202919607636518030991401),(1845,391859900516835353),(1846,124258304303237),(1847,841883855432524203454439301140),(1848,6198763607988143792177),(1849,1639371844329504829),(1850,1134991228871409788),(1851,981897982156111924),(1852,855785096552456327),(1853,56826646992936343495517341979530248214),(1854,1441220604396478512),(1855,1387177408264028180),(1856,1135026966690889852),(1857,1035947774888738918),(1858,1008889885857849365),(1859,98966247743509),(1860,132506319167657),(1861,235851083325460),(1862,132504305901737),(1863,127007955943587),(1864,1153043562747060377),(1865,981897982156013608),(1866,9445858998152183775394),(1867,139104395755683),(1868,186922681139219),(1869,208915598770229),(1870,14020912673427993042980),(1871,391859900382388246),(1872,34155733464323474220883985),(1873,3911169165218134999084),(1874,92367365840936),(1875,1121496373041627190),(1876,12617964804669790674951),(1877,5192893615155189132416786092966022),(1878,436900846740611092),(1879,8855247886883912065045),(1880,819701865049923605),(1881,1035942826683719814),(1882,9445732859425439613078),(1883,88520954478620),(1884,127006747828393),(1885,101167352135703),(1886,1261021641035620359),(1887,1085469776657326242),(1888,4868370109736605151514842136494226),(1889,1747420847360221188),(1890,101166009524285),(1891,77380587633858429484122274),(1892,8744680039376146169992),(1893,9298240001316540940451),(1894,2031779),(1895,111225344837137533896097839),(1896,15168209059),(1897,619027450555899340452879679642),(1898,1139548706112372898),(1899,15089819494548301324294),(1900,32039854985043498058162180),(1901,76473819441644812828483746),(1902,139104932503721),(1903,455608181404255965173260918805),(1904,136351724003460),(1905,1121520014353563700),(1906,136349643087893),(1910,846844688952788766475218501639),(1911,1121520014487633944),(1912,4169428084752130891798),(1913,76171182090801048517583012),(1914,636377351706817655673439297705),(1915,10330505457795518857223),(1916,77682782190776388387512489),(1917,108203030288100962167349295),(1918,138548666146840),(1919,2150158273491163044391430960373764),(1920,75566719199019676841803926),(1921,129755862343813),(1922,1121488671024152600),(1923,1017908634884292744),(1924,128452537793668148296753200),(1925,1116961432769306674),(1928,8523359642337515217047),(1929,6715299458698818535477),(1932,60150848751903525773131908),(1933,382851051860410397),(1934,382851051994652701),(1935,69520023849408354581545094),(1937,28412966877248819520938009),(1939,15502729255),(1941,8818399452329718177942),(1942,26297272770837834287464468),(1945,851279296895164548),(1946,77380144848953565548806312),(1948,127007083274373),(1950,1117019159009239113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2611072 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c1858e710705 0xdfa205c013001a 0x31f4415840b1d8a 0x216c42b87770e36) (w 0x3b2a0cccab70332 0x85c2df851518a6 0x3b341b2819b032a 0xf444248e8f0332)) (q (w 0x12a61b08c5a8817 0x1f9c424caeb0ecd 0x5c006841d10b6 0x6641b28ecd0026) (w 0x87420585470b7e 0x85c18584a892f3 0x16fc1b2841d0446 0x20ac10e840b0a8e))) (q (q (w 0x8760cc8ecd12f2 0xa045e387770a49 0x115c10e874100f2 0x34205856b0fce) (w 0x8760cc8013002e 0x8743c983011cbd 0xd9476689791056 0x4c00680170332)) (q (w 0x65410b8eca8333 0x24ea0cdc5bf0336 0x302210bc39b0b0a 0x12ec3bd421d8b7e) (w 0x3400b883d00c2 0x216c0cc88390026 0x30720ccc21d1d9a 0x2db466a421d8502)))) (q (q (q (w 0x102e30d8c708447 0x20f403084b70ef5 0x4c00680170336 0x344648199108a) (w 0x337a0ccc013002e 0xa141c2419b8272 0x20f602281448953 0x37aa4bcc5150965)) (q (w 0x30266888b6d869a 0x2f5a62dc4b71191 0x181c0c882b5065a 0x1d043db865d13ea) (w 0xe541cb83830502 0x66420483fd0806 0x2adc3b247418c2a 0x100c62d8da10976))) (q (q (w 0x269c0cc840907fa 0x1d0646487410e32 0x290a63ec29f1a25 0xe442df83fd072e) (w 0x1eaa3a0c7410332 0x2aba424c4bf1092 0x37ac0a1814701c6 0x396c3bb88250d7a)) (q (w 0x12ec3b28767156e 0x316c6d083870e7e 0x42420483fd0806 0x145425981270f56) (w 0x1d040cc83950726 0x314c4644aaf9192 0x14545578c5b8eea 0x313a557c74106ca))))) (q (q (q (q (w 0x1e4c15488c90602 0x21244644aaf955e 0xd9462d8aaf0036 0x319a3a0c5150e82) (w 0x39845ea82e300d2 0x1c0e1988703028e 0x212607180f10cfd 0xe441cb85bf1485)) (q (w 0x316e03c8ddc955f 0x10243a08e31155d 0xff60cc840307fa 0x4546e7873108a1) (w 0x1582201c47d022e 0x17ec30d861d041e 0x83e3338cf50b56 0x2482204c5ef0945))) (q (q (w 0x299c6f344518ae2 0xfd2398c47d091e 0x30a4536446b88d6 0x40c082877a955f) (w 0x47c094877a98cf 0x20c045877a9a27 0x378e07086769bbb 0x1cbc5e98dd117b9)) (q (w 0x88c4a04e5f85b6 0x287c5e5422388fa 0x39c61a78a1f8c5a 0x1bde37b84ad0585) (w 0x3a764ea894d1d39 0x3c6a762c5ed0c51 0x10c43524ecb88fa 0xd3c314443198ca)))) (q (q (q (w 0x3b362ed8cb698cb 0x24c25d6c3c51759 0xa7c37449318386 0x3b9e2c7853c8dd3) (w 0x26b2351c2810d45 0x289c5c549ad8692 0xebc4314ee988b2 0xa0473e48638386)) (q (w 0x13e422586f49dd7 0x72c33c81469e1b 0x1e461f4f0f80d2 0x1a40248146987f) (w 0x10de21b85a69e2b 0xd5e1ab85870c59 0x175c2c28dc508bd 0x1e543a385a90ba2))) (q (q (w 0x10d41dc87250e3a 0x95c25181c303da 0x397c62084851a5e 0x1b4033811317ba) (w 0x44475e828683db 0x27f4348867f0de2 0xa1e1c2837f04aa 0xe141bf82550e15)) (q (w 0x1ddc709876c8773 0x105e20b867288bf 0x1264066806700f2 0x50c5e2814902de) (w 0x3b435d86c713de 0x16a629d8096819b 0x15122ebc6671819 0x27604e826d085a)))))) (q (q (q (q (q (w 0x11f42478af70ce5 0x1034339426d933a 0x195c28785171cee 0xe0c1b2826d0c1a) (w 0x38c24787770e36 0x11f424988491852 0x3014444887b133a 0x30946e2426d929a)) (q (w 0x1e0c13685250a3e 0xc5c30484bb1106 0x4f40f4888910f6 0x25344ce8c0707a2) (w 0x38c339848e84db 0xc5e4ce847d0926 0x2c741c1825d1119 0xd3438d879f196a))) (q (q (w 0x149455287770ee2 0x9b418b8c25082a 0x21240718c2915ba 0x11f43c18493091e) (w 0x222443d8883099a 0x301c1e88519027a 0x9764a68c05133a 0x3a136c5970d89)) (q (w 0x129218bcc230776 0x44c4a188550f02 0x165e2d08d04899b 0x2202205c4050815) (w 0x19745eb46738072 0x1bc621185448d8b 0x1b1238ec079176d 0x1b166b6887906ee)))) (q (q (q (w 0x1c9630584bf0621 0x2463f474783d2 0x108c5db83a700c6 0x15143f5853b0732) (w 0x217425f860b05de 0x19743da823d0e8e 0x1b1416d84bb1102 0x22446b68c5112de)) (q (w 0x142c3788e768d8b 0x19743628c53088a 0x2034448896f1ada 0x2d4c1358bba8d8b) (w 0x16642cd8b3118a6 0x22446b6865d1056 0x1d1e13582268de3 0x14546298b53064e))) (q (q (w 0x1bc462886c50486 0x1b164488d6d1056 0x123a378c00903c9 0xf6c3d347818736) (w 0x115c69f47958732 0x17a412587468f4f 0x220a2f4c3270bd6 0x19ce44484b70ce6)) (q (w 0x14fc2a08425158d 0x36346e247478362 0x215609c88788f6b 0x1ee24b7cb911961) (w 0xcd2563c7c31b56 0xa9453c433581b6 0x29ec5b28bce95ef 0x2f162348c9096cb))))) (q (q (q (q (w 0x14925e7c58f196d 0x1a456e493d927a 0x38741e54c0d80de 0xeb46e74c239c9a) (w 0xddc43c4c418766 0x26a42544c7f8226 0x12c64144a98e7a 0x26a60158ed88097)) (q (w 0x552641c48f0926 0x14445fa4155884a 0xa424a4bf58b62 0x370a648c1a5073a) (w 0x28ec2474d058a76 0x373c2474dab81e2 0x11f427b8c829b87 0x354c1358a389907))) (q (q (w 0x2a72135c6150cae 0x1ddc37e80f9145a 0xbba516c76d133a 0x109c1d342ef8a76) (w 0xc3c4024d53806e 0x3bc6f14e1390ee 0xc402887669bc7 0x8f4130403181a2)) (q (w 0x38bc3fb4261864e 0xf2c21f8c569c5f 0x315e1e18e3e887f 0x14fc1258b591249) (w 0x28a272fc53b0366 0x2e642724a298916 0xaa429d82fb064e 0x12242fe8219002e)))) (q (q (q (w 0xbb41694ebd81ae 0x6278bc2a9064e 0x10941d3859f077a 0xd6416585410a7e) (w 0x2c29d84e5126e 0x35c24485fd0432 0x3c5c75e43bd8916 0x181a1dec0d5077a)) (q (w 0x14ec15483bd157a 0xef610c821f002e 0x248275ec34f1029 0x397c41088751ce2) (w 0x160c125859116b2 0x89c0d98d7b0a7e 0x5c29d81d703b6 0x193c3034b59877a))) (q (q (w 0x34406a8e5f85f6 0x14ec5ac85630552 0x14fc12582d681ab 0x4bc1b94b598366) (w 0xef406a8b59044e 0x356154853b002e 0xb5c113848d173d 0xf2c6008591080a)) (q (w 0x240db8e6d0a7e 0x6646b98852877b 0x39c642d8b9f832a 0xb5c2cf8359044d) (w 0x14fc60083a516b2 0x6dc73683bd0a82 0x2cf40cb81df0726 0xaa429d85630ac2))))))) (q (q (q (q (q (q (w 0x291c769419781aa 0x18542dc8b9901b6 0xaa429d8d7b17a2 0x315c1d343bd832e) (w 0x290c29f81b7182e 0x181c24683ff0b3e 0x354154853b157a 0xef60cb85ab077a)) (q (w 0xec6008c570721 0x14ec0d98b590a82 0x232259ec0d50552 0xef2769c5db0dfe) (w 0x39b41e543bd967a 0xdcc2b2805d0726 0x14ec1de81db0b76 0xdce0cb80d50552))) (q (q (w 0x14fc2ed86ff10ad 0xdcc0ca819910a6 0x1de20cbc53b032e 0xf1c71f437387fa) (w 0xd642d6859e877b 0xe9416b853f001e 0x14ec1c8803b182e 0x1d0476987789c7f)) (q (w 0x38fc2a0853d036e 0x76c59e822715ea 0xaa42b285611626 0x14ec0cb83bd01aa) (w 0x22ec319859e8ef3 0x121c113860703b6 0xe9416b800f15ea 0x6dc2a0853f1802)))) (q (q (q (w 0x3541548b3d0726 0xf141df853b077a 0x348206ac1970ef2 0x3540068195151e) (w 0x14ec0cb8779077e 0x6560cc885281ab 0x1ffa0cbc4871535 0x29045e543bf8502)) (q (w 0xb5a319c079078b 0x1c2a3bcc1b306b6 0x23e23ffc27704fa 0x1fda520c8691c4e) (w 0x21a254dc7f500c2 0x1902589c86700c2 0x3942320c63d0a5e 0x9ac31e84231e66))) (q (q (w 0x166430a86510c96 0x15a41e3848c8c7b 0xbec5cc82ef0c7a 0x77c06a853b17a2) (w 0x18f632084c88ad3 0x18f2320c5991965 0x2c1a31ec6150852 0x190431e8f330486)) (q (w 0x35429d83c70786 0x15a415785650b32 0x15a600a81df0a76 0x14ec2b4805d0ac9) (w 0x32fc1b9456983be 0x2a8407c84ac8c7b 0x237c3d389088c83 0x133a328c92310ee))))) (q (q (q (q (w 0x205a267c3c70786 0x238444188fd1542 0x207c76588f88f4f 0xbac58b4b3d91d6) (w 0x12343058e5f0bfe 0x14ec2678665012e 0x18f402e83c703be 0xf0c1e384cb06e6)) (q (w 0x2c42175c3730c7a 0x1740ef830712aa 0x21d422888dc899f 0x223c785892488a3) (w 0x35414e895591da 0x6542b481df19be 0x18f417584cf00ba 0x38d447641df86e6))) (q (q (w 0x15a629d8a0e85d7 0x109e2168427196d 0xf0c1d08ec9196d 0x271a216c53b171e) (w 0xdfc31682550822 0x18f66688c05070a 0x35ca507c0eb0291 0x265e2c68cb7132e)) (q (w 0x14ec0d78c011069 0x48c69448358612 0xb4c15683fc9623 0x214a5e8c2d9036e) (w 0x154a144c1990512 0x20f417341998332 0x1a9c5e08add0202 0xb8c0e682e48aa7)))) (q (q (q (w 0x1a9e330826a839b 0x3b3a41ecdab0931 0x189a429cc5904ee 0x337e1a6837d0462) (w 0xb9a41fc83f0929 0x1a2e23e81130d16 0x652495c92b0329 0x8e404c4d219d2e)) (q (w 0x344e0968d128133 0x360a0ccc1990b69 0x15cc2c545b58a2e 0x2c962b78b248b17) (w 0x19022f4c2610bd1 0x65475a464186aa 0x35ce1d58f0c9a53 0x22c261fc56f187d))) (q (q (w 0x27dc105438d871a 0x18d613f86348417 0x218a0bbc50702ed 0x3ec4ef45078ade) (w 0x22c60768e3a90c7 0x31624efc10f1e1d 0x63c35749f797d6 0x18f65f5863c8d5f)) (q (w 0x316640280f31121 0xe6474d8ae91d39 0xdca574c349129a 0x203a6c1c2b11e72) (w 0x2fac4d44dab8c82 0x2f3a4d4c48f0926 0x97c1974e278742 0x313271ac5e50ac6)))))) (q (q (q (q (q (w 0x2eba626c6670c36 0x26744d44e3b9732 0x97c2b149a9929a 0xdca71fc5fb157a) (w 0x64c39b4e51801e 0x6bc64e41939c86 0x18a264ec53b1d72 0x43c76b4e978c1e)) (q (w 0x3b260a481471d6b 0x1a43418ed711ed 0x324a767cec900de 0x37ac5514ed38226) (w 0x19fc1a4829f1ab2 0x2674247802b1b02 0x324c3b68117022a 0x2a8e23e851f18de))) (q (q (w 0x86410f85bd1b95 0x25a61aa89689e17 0xc7618e831b05c5 0x38d24d2c53b1349) (w 0x15840db81af017e 0x2fe65b8cb30a76 0x70c1d48acf11a9 0x250c1728cd50376)) (q (w 0x44c14f847d128e 0x38d43a484929c6b 0x1a5271ac47d01e6 0x2af41148deb1092) (w 0x199432c8b170b72 0x22ac46b88390a12 0x144c1b2811308fa 0xb940e188d505c6)))) (q (q (q (w 0x126c26588dd0226 0x4f45344513827a 0x15342b288d49073 0x21fc1a482230752) (w 0x199432b89f50bf6 0x237c46b82cf0a12 0x20e40dd836500c2 0xb94289886511ba)) (q (w 0x2e52289c11305c6 0xa7c46e887f0616 0x2db41c145138a26 0x255c4248c291b4e) (w 0x20e635e871b0f06 0x2db603680f10289 0x89a786cc0d1639 0x3a2630182af1d12))) (q (q (w 0x572724ce49156d 0x1dd44a98087140e 0x15c2ff82b10fba 0x5f40a089991336) (w 0x1f82503c12506ee 0x24240c088231d42 0xc1c3328b35140e 0xc1c4924a07924a)) (q (w 0x1d8a503ca071d22 0x5124c1c47d1306 0x27d462c898307b6 0x1d8c3af86bd100a) (w 0x260e46f88ef08fa 0xda42fc83451d45 0x37445d9894106ce 0x260c74587070df6))))) (q (q (q (q (w 0x316416785090982 0xa7c187891d08fa 0x384c089830b1122 0xc1445484b711fa) (w 0x23bc3328877172a 0x17e6284820e868b 0x15bc1d787d1124d 0x18ba3e8c47d0386)) (q (w 0x393456789230376 0x1e423e8cd50752 0x1acc4a18c7b1226 0x51c47786b916de) (w 0xd14402811300f2 0x16e455e462f898a 0x18bc25b88fc9307 0xdb2317c4c111be))) (q (q (w 0x2e7417b81e5174e 0x3a2e06a82a90212 0x250c3598b690289 0x3544898e8b0ec6) (w 0x22a40f486c50602 0xd1446f80790c5e 0x23f423e84c5100a 0x316a0a2c8ef096e)) (q (w 0x18be23e876312b6 0x304c26a84331b9d 0x250c5a88495124e 0x1ad435986b9133a) (w 0x256e1d7856f08fa 0x2c9623e8b571649 0x434088895b0291 0x1e448e89130c5e)))) (q (q (q (w 0x3cc25b88fd068a 0x18be47784c5100a 0x1ad40ce899d16c1 0x208a4adc149183a) (w 0xe64698819d185a 0x52435a899d092a 0xd1446f80790c5e 0x3cc25b88fd08fa)) (q (w 0x23bc0a284c5100a 0xd16180836c828b 0x512317c66508ed 0xffc24641458982) (w 0x18046108a430016 0xaa417e88b496af 0x75c2a7818685fb 0x153e27a8b72830f))) (q (q (w 0x249245ac3051969 0x103c76c4b61828a 0x3076263880496d3 0x3086492847d19aa) (w 0x1c6c3b58dad1045 0xea4610875f1286 0x14ec465891d18d2 0x16ac27b84f91246)) (q (w 0x2d844848925198a 0x2bec4114c219152 0x131c402811315f7 0x30842168a430732) (w 0x249466285ab0a76 0x10b64548b611212 0x2014610cd9f1045 0x10b44548925098e)))))))) (q (q (q (q (q (q (q (w 0x26743b68be4885b 0x301c599849307f2 0x3ab427c8a9f1c16 0x224462c880504ce) (w 0x247421680d5098e 0x248c43b847d1196 0x24244928cc50b56 0x2a7e46f842d96c2)) (q (w 0x33142d589230ae2 0x249443b8b611212 0x1f8423a8c7698b7 0x44c42d8b6300e6) (w 0x249437f88a90386 0x341c5d58e809b3f 0x196432a85fb09c6 0x131c4028d9f06ca))) (q (q (w 0x13d461044e3924a 0x195c2fd8cae9843 0x22a442d8c211776 0x249426388050dfe) (w 0xfc441b87e09b3f 0x6cc5b1854500e6 0x367c5dd83650b22 0x70c27185b31842)) (q (w 0x216c37f88a90226 0x138e49284c7100a 0x308608981c31e59 0x38ec2fd85911e69) (w 0x216c27a854f1b3f 0x367e6cf86568a9f 0x180c0dc86f105f5 0x3cd42f0823b04c6)))) (q (q (q (w 0x163c59b8469178a 0x341c6cf850f1d02 0x153c5d4810906ee 0x224462c8c211152) (w 0x237c263880509c6 0x15b42b78923166a 0x249442d8c5b1226 0x30ec3a9423b90ee)) (q (w 0x131c46f454f9666 0x2f160048bc88de3 0x2a7c00483d1074d 0xb6c55583a918d2) (w 0x2f0c2e74c3b8a76 0x26743cf84951a96 0x134c61d87570eb6 0xe642c184251d02))) (q (q (w 0x14ec698853f0b42 0x24740ce8245198a 0x70411d89251196 0x242443b829f08fa) (w 0x8dc2e945cf96c2 0x7d41cf8a7908ae 0x184c139848f07ee 0x331468d85a1063e)) (q (w 0x244c465891d08da 0x39c56e8723133a 0xaf41608d4b01f6 0x1d6c37186fd0f3e) (w 0x2494465875f0eae 0xa7c23e81c10476 0x173c5b0890910ee 0x2dbc72941c19226))))) (q (q (q (q (w 0x8de37986f90646 0x8dc139ce590581 0x218c6a38d8d08da 0xea45678a9f0376) (w 0x173c0e08aab1272 0x21dc23e88cb123a 0x706489829f0476 0x1f4c3c087b50945)) (q (w 0x1bec4a3894313de 0x31a211bc47d0de6 0xe9c004831f8796 0x34c429f84250647) (w 0x218c11b8273033a 0x91429d8a9f07a2 0x11f424d88cb123a 0x249414f82db10ee))) (q (q (w 0x244c0e08b611212 0xa7c4ee41c19122 0x8de4488e5908fa 0x18e43e887811b89) (w 0x4546c6867f1bd6 0x232c48e8507075e 0x348c43b81c30476 0x11f45b08909053e)) (q (w 0x24940d0819f0de2 0x3164610427390ee 0x70411b8273100a 0x1bc20e0c89110ee) (w 0x377a139c9250a0e 0x1c0459385cf9902 0x67c0d0847d16d6 0x30844028273022a)))) (q (q (q (w 0x9ce14f891d1196 0x67c48e8deb164d 0x174e46581a10cfe 0x14dc2ab83af0de1) (w 0x1d7424783990a82 0x174c3808705133a 0x6741398c5901ce 0x21dc0e1823b124a)) (q (w 0x11f4448829f1a46 0x13d46234273846e 0x24945b089090ba7 0x109426383228c27) (w 0x14ec6598d310b5a 0x201411b819d198a 0x9cc48986131e46 0x126c44881c11246))) (q (q (w 0x21dc4928b611212 0x2cd449241c185b6 0x375c48942378b7e 0x38c2504273924a) (w 0x2db40a1814717ce 0x21da191c11308fa 0x33142d0823b1b36 0x244c26388df08ae)) (q (w 0x248c5b08909124a 0x10b448944a184e6 0x194461e87a4885b 0x44c21688df00f2) (w 0x33142d084a1100a 0x2d84484891304e6 0x9ce11d8877124a 0x2d84484823b1b35)))))) (q (q (q (q (q (w 0xe84235442d90ee 0xfd41cc8afa88d7 0x290c2d08c308943 0x128422483f1085a) (w 0x18c03987e108d6 0x258c5b884f506ca 0x44c49182810b2a 0x242423e852d0752)) (q (w 0x237c11d81c316c2 0x10b6139887718f6 0x704216823709c5 0x9cc43b8c7b11be) (w 0xedc08b8b18846f 0x249411b8c1c885b 0x32d428e89228943 0x24945b0890908fa))) (q (q (w 0xc3413984a111be 0x7044928237100a 0x1c6c3b68dac89c7 0x2e344118753133a) (w 0x141a296c8cb123a 0x4240a68e751bfa 0x534296815c829b 0x18c03b87e10302)) (q (w 0x13e4186847d1596 0x128446f83af09ee 0x70c11b880509c6 0x249443b81c104e6) (w 0x248a0a6cb611212 0x2014186814d196a 0x5360e08925046e 0x53445486ff0d89)))) (q (q (q (w 0x7064928663124a 0x8de33185ab12dd 0x3a042348aa91599 0x195428785ff0c3a) (w 0xddc683885b0cb2 0x186c287865684e7 0x326c24881e48943 0xe8429e8e3d0923)) (q (w 0x128474084690b1e 0x341c11b82730b66 0x424139c66306ee 0x24244028c591752) (w 0xadc0a688a916c2 0x249426389250382 0x316439d827289c7 0x138c27a8a07100a))) (q (q (w 0x22a45b0890908fa 0x70415b8925029a 0x9ce0d086828383 0x24940a68a931151) (w 0x7045b0849b0996 0x22a427a8a068383 0x299440244e3829a 0x24943ad8b511616)) (q (w 0x248c0a688a910ee 0xebc5b089090382 0x14b475d87628a5b 0x14b60a688a908fa) (w 0x85410f836115c9 0xddc4cd8cc3083e 0x22a436282a90602 0x16b606a86c48b2b))))) (q (q (q (q (w 0x184e492814d1152 0x19461e88b6114d1 0x182c6628649140d 0x22a41838b611212) (w 0x1cee3288925029a 0xaa444884e30a39 0x704491847d0a5a 0x19441838b611212)) (q (w 0x138e492814d1152 0x16b4271873b1225 0x22a449284e31226 0x184c2ca44e3829a) (w 0x24920a6c925029a 0x14b627188df098e 0x12544948be51db1 0x1af44ce89430eee))) (q (q (w 0x5240d086b50d66 0x876133847d043a 0x382c4948be51dfd 0x267435e89430eda) (w 0x124c23e87530e92 0x3164133821d00da 0x2474489852d100a 0x242411d847d1196)) (q (w 0x138c0e0892316c2 0x53643b814d056e 0x5360a684e3153d 0x2d8448489e71045) (w 0x70422b86f08383 0x24944028b611212 0x7a47098cb48383 0x7044918925029a)))) (q (q (q (w 0x2dd43e98d9c8383 0x3a7c0e0421d9c12 0xac43a387748477 0x42417a84e38282) (w 0xc141bb8e790476 0x5344928e6b1152 0x39e4271423b8382 0x138e08483771336)) (q (w 0x249473588b51151 0x70611d81c1029a 0x244c29d87471939 0x8ee49188df0ad6) (w 0xc2c11d8ef90c15 0x704362891d0072 0x2912296c14d124a 0x13d47818f0b07f6))) (q (q (w 0x138c0a08c93083e 0x8f41b08ba703ce 0x2e5c5c984c704c2 0x11f442d86850bf6) (w 0x97c11d8b611212 0x6bc185820d0412 0xe449286c50a5a 0x107e48e814d0382)) (q (w 0x70449289f50d89 0xce425444e3829a 0xff43f082ad05a2 0x107c04680850122) (w 0x248c11d81af09c6 0x2d84484891d0072 0x5340e086c50616 0x1b141858cb5124a))))))) (q (q (q (q (q (q (w 0x53649281c1029a 0x147a0e0c71b1af1 0x242211dcadd1b8a 0x604588441f96c2) (w 0x11fc2408dce89c7 0x2492296c4990926 0x23bc0a688fd097e 0x16b603c89348b2b)) (q (w 0x2ccc033804f0f05 0x1a52027c0f11dae 0x96c02784930a9e 0x271c614838304ae) (w 0x13e423e83f90dce 0x18345b9404f89ee 0x189433188790a9f 0x1044446888f1072))) (q (q (w 0x14945f28c0509ea 0x27bc3b687c10a3e 0x21ec4448753133a 0x1db435e825c8c27) (w 0x103c43f85250eee 0x11f4309848f0f02 0x22044418d6d029a 0x1e464881f284bb)) (q (w 0x30a41c18257073e 0x212439186cf13fa 0x1b8c66887831dae 0x21ec444871b0d7a) (w 0x124c078848f04ba 0x22040a68c0508fa 0x320a0f9c8831ada 0x221c623888d1c92)))) (q (q (q (w 0x223c1fc8e1f1666 0x147c27a84f909ee 0x22240f9875f0eee 0x3c4071825d10f6) (w 0x2204441847d0926 0x269c3c1823a83e7 0x7cc3e187c10d7a 0x222424980e301e2)) (q (w 0x2204441847d10f6 0x3b5c0a141f384ba 0x13e427b849d07f2 0x1e0c28f8c05009e) (w 0x1af43b687c119a2 0x1d4c4ce89ef0e36 0x35b40a6825d03e6 0x220c43d88891102))) (q (q (w 0x13dc5e18524809f 0x2be431241f38a3e 0x26842f1425d929a 0x16940df85548c27) (w 0x13040278884837f 0x1bc643f84bb0ca3 0x168444284571945 0xa0430585a90cca)) (q (w 0x221c65a888d0ae2 0x7a4188887918f6 0x194443f473b827a 0x1a2a328c49b0e76) (w 0x1cee0898b631c32 0x1284148826d1ced 0x20ac3318d07175e 0x1af44a18eec8f07))))) (q (q (q (q (w 0x7cc3bb876b0e12 0x20946f586ef1092 0xd9c1b48783111a 0x1a54328885d06ca) (w 0x22c455184f508fa 0x222443c86c50226 0x11461347b590f6 0x2c743778add03e6)) (q (w 0xcfc1528c628fa3 0xe0c55c8ccc8fc3 0x1f4413b81c9038e 0x13e407180f10e76) (w 0x22c45518695104a 0x44c3f0827508fa 0x269c73381f28fa3 0x258c38c81c710b7))) (q (q (w 0x71e08982770706 0x216e089885b0e31 0x2f4c73087d10aa5 0x1dbc38486bd0e06) (w 0x1bbc1a781f30eee 0x19446e9837f163a 0x21e40e381130fc2 0x154e444887b0d8a)) (q (w 0x1c4438a852710b5 0x44c43d88890aa6 0x44c404452790f2 0x11c34581008aa7) (w 0x44c0a38143008a 0x2a123e8c001000a 0x250c17382e3009a 0x1aa43e886b3128e)))) (q (q (q (w 0xdfc13b834f0426 0x1f842a98dd30706 0x2a1417142138226 0x1b12354c9471286) (w 0x3a5c1fc47d19172 0x1aa44a68585086a 0x1c4c7338a9512ba 0x318c1bf85f10e22)) (q (w 0x21ec44482130fa2 0x84e43c81130d8a 0x6745678a4b1a61 0x29240fc8df50376) (w 0xdf23e8c0791462 0xa0436287151172 0x18bc1bb8c449013 0x7e444381bb0ec6))) (q (q (w 0x20243ac8a490fa2 0x84c43f857100f2 0x13143f5888108fa 0x3c423acc4c10502) (w 0x3b8a404cae70982 0xe440488870ad6 0x84c440875910ba 0x126c26287eb1112)) (q (w 0x19cc2b5887e8427 0x2cea339c8870982 0x2eec2508e770356 0x2c342848665048a) (w 0xd9441586730a76 0x3a1c4ad42138426 0x1bc403c85710502 0x84c42e84c50fd6)))))) (q (q (q (q (q (w 0x1942339c88108fa 0x217426287eb0c5e 0x84e33985fb0426 0x19461098dd71119) (w 0x27f456e88490ea1 0xa9416e8cdf163a 0x7242a48737054e 0x7264a6899d0396)) (q (w 0xd942fa85970ab5 0xb8a152c2e705ca 0x7242f8860d0f2e 0x1d743288887054a) (w 0x1d6c38d87090d7a 0x21ec66a875f0eae 0x84c446866f0d8a 0x2224440803908fa))) (q (q (w 0x21e426287eb0226 0x151c26088ac854b 0x350c294820085bb 0x221c1078cb50b56) (w 0x19bc41583a905ba 0x6441528213111a 0x806109888d0cde 0x2034743874b14f5)) (q (w 0x1fac03c88810fd6 0x3b8c100885d098a 0x80425b88828403 0x27dc6048b4a8403) (w 0x38c0348c0d0cfe 0x1af44a68143028e 0x2adc3bb876d0e36 0x100c1538506841f)))) (q (q (q (w 0x1cc427c84f71b9e 0x222444388ad0a3a 0x221422b847d10f6 0x1dda109c87f0402) (w 0xa961a7852519ba 0xd3c5c342dd901a 0x17dc4ca8be08807 0x31a2294c5070bea)) (q (w 0x123a02ac055171e 0x17bc529454988fa 0x70c4d5455b8eda 0x221444388ad0426) (w 0x12fc441887f0402 0x2ecc0c942139102 0x13d427c84f7054e 0x146c01580fd1b02))) (q (q (w 0x1e044b0848f1d52 0x1c244ce8943134e 0x1e943cd87990f46 0x151c66285a11c46) (w 0x115c14084030426 0x1b1409e887f10f6 0x220423e8201110a 0x308a0c9c4bf1106)) (q (w 0x17ec3094213848a 0x33ac5dd86530b22 0x4544ce8dc28c27 0x39a4590877f022e) (w 0x13e427b86130b42 0x15bc0e18a9909ea 0x22341098887115a 0x182c0ac81510326))))) (q (q (q (q (w 0x7a443f88891056 0x12fc441888108fa 0xb720c9c201110a 0x64c331888d08ae) (w 0x80444286c510fe 0x2214445888c8327 0x32b216ec87f0402 0x17fc0dd865b0b42)) (q (w 0x299409283771332 0x221c456851d09ea 0x2234140857105ba 0x64c43c8a1b196a) (w 0x804442813d10fe 0x12fc441888108fa 0xb764258ae68327 0x364303461390f2))) (q (q (w 0x2bc69c40d981b6 0x5e40bf818112a6 0x184c16d814b01b2 0x1d1c324864b0c8a) (w 0x221c122853b198a 0xe4331888d0ad6 0x64c42e89b30c16 0x222425f88831102)) (q (w 0x1b1410088850c42 0x1f443ce414b90fe 0x115c66285a11a7e 0x21740c9c5710502) (w 0x194610084ca8c27 0x2212339ccbb0c49 0x184e3f582010c26 0x1bc657384b11a91)))) (q (q (q (w 0x83c5e08d551639 0x1ddc38d88251cb6 0x2adc3b6894d180a 0x184c3788879041f) (w 0x19444408d5d111a 0x21fc362887b1112 0x184e10088850fd6 0xeae22583ab146d)) (q (w 0x184e0a5853b0c25 0x3b5c5da83d513d9 0x120c54b43d58766 0x52c534465189ee) (w 0xd7c12747378402 0x6ac74682911aa6 0x14546748bbb0b22 0x223433186211056))) (q (q (w 0x220c4408879041e 0x21fc0a587eb0e6e 0x21ec3628201110a 0x964381435f9112) (w 0x25341c18bff1766 0x1db43b7871b0e12 0x4cc3a047038eee 0x35a40d581b10436)) (q (w 0x290c52286030a8a 0x196a3a0c305196a 0x82c0e785bd157a 0x82e10d8b99095e) (w 0x82c0d5859d0a89 0xf741cc874107f6 0x18c03a8a310f9a 0x15ac55b8a350ede))))))))) (q (q (q (q (q (q (q (q (w 0xc1465a888d08ae 0x1b14310882b06be 0x22140a587eb10fe 0x220c30988870402) (w 0x164441b420b8e6e 0x198c6748bbb0437 0x22343e6882b0a2a 0x28d4224845708b2)) (q (w 0x82c42e80790ade 0x22140a587eb10fe 0x220c30988870402 0x33442c4420b8e6e) (w 0xfe438d87c1044a 0xf543a989ef0f1a 0xecc22783d3107a 0x1624112435f875a))) (q (q (w 0x12ca1eac78d07f2 0x17dc23d8c8110aa 0xf5420687811662 0x334476b884913fa) (w 0x26744a6852d180a 0x1ddc3b6871b0e12 0xecc1d4835f0a4a 0x8044428881075a)) (q (w 0xd7e444887b0d8a 0x214a257c5a51945 0x14b407880e315ba 0x1c6c4ce894d0f3e) (w 0x2adc3bb876d0ee2 0xeb41af84570ad6 0x220c440820b0766 0x1fac30988870e6e)))) (q (q (q (w 0x221443d88890296 0x52e43f86c50402 0x32d4105c7470035 0x266c73c81410562) (w 0x21e40848c7f060a 0x11f43108ed31926 0x131c3f5804f10ba 0x220410088850d8a)) (q (w 0xd7e0a584bb1106 0x124c2ea88491ba9 0x1dc41a6899d0f3e 0x16145f28aa50eda) (w 0x3b5c34a45d588a6 0x13dc23e85d507f2 0x114c4d78c828bab 0xcfc6028a570f7e))) (q (q (w 0x1cea2eac5d50c22 0x1a5413a80f101c6 0x1e0c1b2837710f2 0x13d424e85d5111a) (w 0xed42a6854b06be 0xe423e887b076e 0x1fac444804f10ba 0x220425d8883098e)) (q (w 0x804442814b07a2 0x2ecc0e4435f8d8a 0x1a2c38d87090d7a 0x128c43c875f0eae) (w 0x1e0c1b28c7f06ee 0x217401c887b0cc6 0x2a5c27a8889009e 0x131c3f5847d06be))))) (q (q (q (q (w 0x52c44084bb1106 0xe610088850d8a 0x26743b58be51905 0x72627c87571286) (w 0x50473c82b10415 0x42463f83051336 0x72466a84a310f2 0xd7c54b8039111a)) (q (w 0x13c42e847d0c42 0x221436284c70fd6 0x220c1e888810402 0xe6444814b0976) (w 0x80444287b50a4d 0x1fac25d88831102 0x307a0a0c14b098e 0x39e4097801b0352))) (q (q (w 0xddc0eb8ae707ce 0x13c42e882b060a 0x131c3f58039110e 0x804442814b0976) (w 0x3b4c2e9888c8037 0x11f400d88790282 0x1fac25d88831102 0x804442814b098e)) (q (w 0x20c200dc039110e 0xd46de40398356 0xa3c12083eb012a 0x6ac01c82051912) (w 0x75c6a4805d07ce 0x89c55e8a828073 0x25609c8dec809f 0x506259855f0cb5)))) (q (q (q (w 0x14920a5cd53049d 0xee20ebc34f0c7a 0x19f2100cc0519a2 0x30144e3420b86d2) (w 0x12143b18430849f 0x79a1afcd8d0d06 0x43c77b43b980a6 0x4fc18e8b1c87cf)) (q (w 0x223a18ecbd5181a 0x110c451401b8036 0x11e421d80aa87d7 0x20406080b90842) (w 0x9842f340818142 0x14142d884630cb2 0x2e1427484eb185e 0x18544208d610b1a))) (q (q (w 0x13a42758c2e8157 0x13fc2828c2e8173 0x10c629d8cae8843 0x2be221dc61b0cad) (w 0x2602221c9c704ee 0x35400d40398072 0x149e3f2801a893b 0x295a2a5c2a715ed)) (q (w 0x26741aa8a9d0bde 0x23ba2a6c5250eda 0x174e47e855f829a 0x2b822eac50b0815) (w 0x2d0450745e781e6 0x1054390461392d2 0x4ec0998372882b 0x6c5688db48277)))))) (q (q (q (q (q (w 0x1a2e32088168cb3 0x146029805105f1 0x20fa362c5951009 0x33438c472188fa) (w 0x203c39dcbcb0e6f 0x16144d4474196fa 0x287c38984f709f2 0x11f41408bcb0afe)) (q (w 0x1d460c9885e8e97 0x25623acc2b5032d 0x1e0e1778edb132e 0x229455b845f101d) (w 0x29f441787250f06 0x197444b88990036 0x33843a888a48e4b 0x12fc3f6853b0cd2))) (q (q (w 0x1d46392889714fa 0x32aa3cbc1931149 0x217c3cb8799932e 0x1fb4392875113ea) (w 0x1c9644b8a7d097e 0x29f23a8c4bb14f9 0x1d44392889d096e 0x1ca457e88428e4b)) (q (w 0x226425b889b10be 0x1e5e44e84c50fda 0xe9c29f81b71a89 0xf2c1fd8a430b3e) (w 0x158c2b0821503ba 0x5f20eec53b065e 0x36ac00d432f80ba 0x18243a38c9d0f6b)))) (q (q (q (w 0x130439288a90a76 0x1f363cb889d1132 0x1f343dac9f50f69 0x1e5c44c87251152) (w 0x1f3433787b48f9b 0x22a444e88990f2e 0x2bac00d47978e4a 0x22a430589f51402)) (q (w 0x393c00d47b58e4a 0x226c44b8c9d08ae 0x1d1c3cb84bf098e 0x14ec39287b50c12) (w 0x1f3644c8dd7114a 0x14ec75c8ef51939 0x22a43e68f128fd7 0x18243a387eb0036))) (q (q (w 0x22643da853b1bae 0x293c1c247b58e4a 0x202653384988f9b 0x217c26387410fd9) (w 0x1c946eb88a50f6a 0x115c2b88ca28e4b 0xa0444c8725112e 0x1ed442f8dd7114a)) (q (w 0x1e5c29d8cb10b42 0x237c25d85d28e4b 0x1e5e25f85d28e83 0x177429c8e89030d) (w 0x14ec61583050322 0x14e65148018830f 0x1f8a2eec9170fe9 0x30b440b47b58c82))))) (q (q (q (q (w 0x115c14087cc901b 0xe8c43388eb119e 0xafc0708d949057 0x20c65748b2a905f) (w 0xd243f98e230f36 0x132a41ec7f50502 0x133e28c8cbf099e 0x47c305864b05e9)) (q (w 0xac429d8cb1060e 0x146426783730996 0x1e5c40244cf9bae 0x143c304843a9087) (w 0x335a425c3771332 0x371a245c61b0916 0x2e6402781b901ae 0xe8465b8d310b3a))) (q (q (w 0x9143a7848b0032 0xdcc15880d50a76 0x14ec2678c5701af 0x12ca245cdd7032a) (w 0x181c72f864d03fe 0x4ec1b982b10912 0x14ec658848b077a 0x182432b41ff9bae)) (q (w 0x181425584a705ea 0x1d3c0278abd1732 0x2bac47543bd8a76 0x64c46f448b9246) (w 0x6541de44a790ee 0xe9465b859d1bae 0x123402744ab83fe 0x76c1d28cb70b3a)))) (q (q (q (w 0x241fd83cb0aca 0xffc6eb81950a76 0xf2e0ff800b0956 0x132c42584870281) (w 0x30c30d818102e2 0x285c00783770a1e 0x14ec6588519088e 0x5c621e84788283)) (q (w 0x32c40b881410179 0x20020a0c5190a76 0x20f43f441718916 0x2bac41544799086) (w 0x5c423c84a70692 0x14fc2c18cb10b42 0x290c60b8035157e 0x2c6eb853b0796))) (q (q (w 0x35400d81ff0012 0x23444978e2288f3 0x123c23e88f910d2 0x3a6c3cd87bf135e) (w 0x1e5c48b83491656 0x9040a08479097e 0x14fc55f85830b3e 0xe6460b8035006e)) (q (w 0x35400d83cb1486 0x375c29d8cb10b42 0xde0ff80090016 0x13a0a0caeb0f69) (w 0x336c5ab81b50e9e 0xdc79c84bb0746 0x14ec6eb819503fe 0x2dfc3e6403781aa))))))) (q (q (q (q (q (q (w 0x288c40b41ff8502 0xf2e38d86bd0dfa 0x28ec5a680671685 0xf2c3a984950bee) (w 0x7fc229844d1db2 0x191c64d800f09a6 0x3cc00e83d10a32 0x13920ffc5a111c2)) (q (w 0x1f3430c836f0672 0xfd40ed8449044e 0x2a6c14081ff0aca 0xcc2c184bb1626) (w 0x336c65b819d036a 0x2e7c65885a10746 0x14ec01b8a71119a 0x2e7c06b80d50036))) (q (q (w 0x29ac29d8c57006e 0x1bc416e4033806e 0x64c46840d78a76 0x31420c9cb131536) (w 0xef45af859b0486 0xcc06b819303b7 0xdc4668b9f0a76 0x14ec0ed403381aa)) (q (w 0x37dc01988f9173e 0x1c9401b80d5119a 0x64e18389f28067 0xce39280370066) (w 0xcc3348d8b131d 0xce39280d5006e 0xef201bc6411031 0x65465b8d31048e)))) (q (q (q (w 0x7fe1d2800e83b7 0x1572121c0f31011 0xf841d485650376 0x3cc03c85710486) (w 0x1fe447188d30502 0x12dc25d886b120a 0x12fc0ed83990a76 0x1c9401980d50036)) (q (w 0x160c2f88c8e83b7 0x1bf43e0853f057e 0x20fc3a989ef033a 0xd24079847d092a) (w 0x1c5451788188487 0x51448442dd8fa2 0xdbe2208df2828b 0x14ec1cc824311c5))) (q (q (w 0xef60a280d50036 0xffc027800b0919 0x34c452182470372 0x65406a853b196e) (w 0x13e3fc83bd0e9e 0x245e483ff03bd 0x25c122836f0022 0x10ea0efc4c10a76)) (q (w 0x3c5e4436f89fe 0x1aec32c8148877b 0x1e42b881f70dc2 0xf2c12188ce8797) (w 0xd2439043cb8036 0x10ee00d88eb1d5e 0x6c1e5824310cd 0xa044628bca8487))))) (q (q (q (q (w 0x25f43f48a810ae2 0xe640ce843b0486 0x2af42ce853d0a7e 0x199426081950cae) (w 0xbb41b783bd0a12 0x19940ef85650376 0x1d3c02784c1172a 0x5140ed853b048a)) (q (w 0x13e39280d50066 0x1cb45208f2707c1 0x15c403c857b0db6 0x18ba0efc8f910d2) (w 0x290c2ce874f157a 0x23440ef8399196e 0x23c41a484c111c2 0x6c29d804f0fee))) (q (q (w 0x1c940ed819501aa 0x2062027c033028a 0x131448b88f113b2 0x35400d8145009e) (w 0x13e392803303b6 0x245c121c06111e1 0x2dfc0ef42ed898a 0x77e46888e10732)) (q (w 0x77c698819d1019 0x23c426088d100f2 0xbb446688690fee 0x35400d81db009e) (w 0x335a019c7250066 0xca027c61f09be 0x315c6c140339bae 0x61c0ca80d70072)))) (q (q (q (w 0x1c940198305117a 0xd3437740338a76 0x205403088168073 0x35e2c18c5081ab) (w 0x2e420c3c4bb11a5 0x23420edcd5d0b56 0x5320efc8df119a 0x2ae2176c06115d6)) (q (w 0x335421a87d3054e 0x250c266891b16da 0x12543a987490d7a 0x44c23e85471c12) (w 0x6741cc8d3086df 0x10d63738aae8797 0xb6c39789bf19a2 0xa7c73f443b980a))) (q (q (w 0x11e61d38bf28883 0x1e62005c00b0eb1 0xd4342448b8cd2 0x27d464e8eb919c2) (w 0x3a5c0eb44958a76 0x12ae6f586a8894f 0x344419d8deb1695 0x176c29f433b8cfe)) (q (w 0x137e1a78632899f 0xa1a272cd270cb5 0xe1411586ef03e6 0x269c38882bd17d2) (w 0x251c4ea894d0d76 0x3bc07087010e0e 0x1024314422b8692 0x1ad4359894d1286)))))) (q (q (q (q (q (w 0x1b5c022804d028e 0xda41b3822b05ca 0xb6c3978349140a 0x3bc070829f0226) (w 0x16dc28b84e48457 0x7a41158822850f 0x88407585470066 0x3352115c13d056e)) (q (w 0x1b4c0e6804d0dda 0x7a42a3891d0d22 0x275409e82b70442 0xa7c17289430d6a) (w 0x251c6e8836706d2 0xcc08981430d66 0x275438c88e90882 0x8ac0a186b50d76))) (q (q (w 0x7ca026c0330226 0xd9c47588e70dde 0xb6c397837f06d2 0x1af43bb86bb0e32) (w 0x50c35a899d12c2 0x71a115c0330226 0x1cbc0f986ef06d2 0x207c40e81f385b6)) (q (w 0x32d4115834f067e 0x50c35e87770616 0x207a115c0330226 0x1a2413e822f02de) (w 0x1ad4361822b069a 0x32d401981130286 0x1c64601422b8616 0xd3435a86bb129a)))) (q (q (q (w 0x159629588ea89cb 0x15ee1858cb5027a 0x9f4594461f8036 0x7ca30fc34d0c3e) (w 0x154c42d89a706ce 0x154e16d872f0e32 0x1fa319c3670fc1 0x9d41bf8bd3063a)) (q (w 0x154c16d872f038e 0x1af40a38ddb1cc2 0x1dac4a187770e12 0x71e089863303e6) (w 0x71c1b486d51bd5 0x250c0a38e611bb6 0x1ddc3b587090d7a 0x18cc16d872f03e6))) (q (q (w 0x22c440e41c78226 0x71c019811311ce 0x151c01981e90c3e 0x174c00d822b0af6) (w 0x126c026801b1dba 0x353475f826c809b 0x143c28b83711afe 0x132c4008c47046e)) (q (w 0x126c28c85471256 0xa7c59e422b86c6 0x1faa18ec03304db 0x6c1b1c53b0e8e) (w 0x198c400830f063a 0x8ae310849b0456 0xc7608b83b10949 0x318c55980291b19))))) (q (q (q (q (w 0xa7c16d872f135a 0x100c3f143718692 0x154e2c28aa48763 0x182c2bdc30f0fe9) (w 0x5e40c080ae8c3f 0x19144b280d902fe 0x1d1c12286490c96 0xadc16d853b198a)) (q (w 0x238c3108cb5097e 0x1fd4019861f0cca 0x3640bf46478af6 0x192c322896500b2) (w 0x1d1c5678c5d0c92 0xcc16d853b198a 0x12fc33288e3196a 0x188415b8647098e))) (q (q (w 0x1662bd87f50c3e 0x15ec3fa883506c5 0x25d41e889f50c42 0x23ba02cc0590036) (w 0x16602c87f513fe 0x1f9c26285f91001 0x24141878cb48af7 0xff22bdc57b0ff2)) (q (w 0x3adc0bc8123023a 0x6c06c829f1542 0xd8c32586490c8a 0xb6c29d87470b52) (w 0x1fe418780590066 0x15ec2df86211952 0xff626287e281b3 0xcc00d829f1542)))) (q (q (q (w 0x27d206cc0d900b2 0x3642fcc30b06c6 0x3662bd85bf0c42 0x18454d84c511e1) (w 0x36602c80d9028a 0x2f7a2bdc3491061 0x39f428d836909f2 0x171c2bd87130eda)) (q (w 0x18b4167860f0b92 0x1cbc5f58629180a 0x123a167c34905b6 0x1bf44d782bd0796) (w 0x8ac16787c30f7e 0x11f4019829f0692 0x32d41b142cf80b2 0x6c4fa8621061e))) (q (q (w 0x1e9a167c0d9059e 0x1884019801b053e 0x188418783628797 0xb3c1e5883513ea) (w 0x1aba167c4c70c42 0x27fc2e940498092 0x17e400d42cf859e 0x8ac2df8f1d06c7)) (q (w 0x1fdc402847d0fc6 0xcc06c82cf1536 0x12ec24a40d980b2 0x12dc06c422b81b2) (w 0xb8c02482e0859f 0x1f0c024c709053e 0x8ac00d834915c2 0xcc02c80d90936)))))))) (q (q (q (q (q (q (w 0x1243a988588797 0x3a6c31485830bde 0x6c1a48ae10796 0x16406c849b0456) (w 0x17bc42c43cb8066 0x1f0c74d86290b06 0x34222bdc3490ea6 0x14fc212859f0452)) (q (w 0xaf40ce853b1a62 0xd9c11b857b0dfa 0x1fe41e5836506d2 0xd2457080fb059e) (w 0x16414f81e90c42 0x1ff4019822b0036 0x65c1968c5280b3 0x15a44af41978a16))) (q (q (w 0x65c6a6822b8b32 0x14ec06c8245160e 0xacc66b42cf85de 0x1f9c167432d8c32) (w 0x36425f8059100a 0x36612188e280b3 0xa043fa8cbd1449 0x3bf440280590fd2)) (q (w 0x14ec6ae88008487 0xb9a121c243059f 0xb6c39782e30a96 0x90c25b8a9a85c7) (w 0x16dc67c42438ff2 0x388407382be85cf 0x1f6469a87a50dfa 0x168450b8427168e)))) (q (q (q (w 0x9141de8055063e 0xd2475b853b03ba 0xb6c14f88631e3a 0x51423e80331202) (w 0x15c447888e300c2 0x6a02ac86b120a 0x25f40ed80551a4a 0xd9425084bf098e)) (q (w 0x1314019836706d2 0x2b3a02ac0590486 0xaac1decdef1be2 0x2f241ff848d1ae2) (w 0xc7c32480110012 0xcc16d853b03ba 0xa1e14386630cba 0x6c1e5cf1d1031))) (q (q (w 0x23c4471847d050e 0xcc1b284bf098e 0x16412184c500aa 0xc7c2128bc480ab) (w 0x84c1228d310a7e 0xb6c15e819d0a76 0xa7c47188f100c2 0x375c48242138066)) (q (w 0x84c4ea87131dd6 0x23c4030814510d6 0x192c143421391c6 0x6c186860b0b52) (w 0xd3c40c42138426 0x238c03081450426 0x90c25f84c711e2 0x90c262805900aa))))) (q (q (q (q (w 0x1fcc22b83b080ab 0x15402c87e90502 0x1f8c1a7874a8427 0x15410983d10fea) (w 0xb3c3fb80590fd2 0x90e2638a868427 0x11e2143c3a71a61 0xaf629d80590366)) (q (w 0x182c1d38ecd1791 0xa1c15e81b9061a 0x331429d862100b2 0x36a46b8428780aa) (w 0xc34305848d0b72 0x14ec3f380590372 0xaf61ff8055198a 0x335c327864d0779))) (q (q (w 0x8640d982b5091a 0x331401982db057a 0xaf61ff801100aa 0xaf411fc23f1a61) (w 0xcc16d8a87050e 0x331429d821300b2 0xa1e10984c700aa 0x331414380090485)) (q (w 0x16401982db0a76 0x25a109c21300aa 0x25e01982db150e 0x115c121c403102d) (w 0x84a143c8f90502 0x12fc10942bd8976 0x1e941a78cdc8427 0x33142d08d3f0fc6)))) (q (q (q (w 0x1fcc2b8805508ae 0x84c3f48801057a 0x2ad2109cdd700b2 0x27cc18687db02aa) (w 0x174c00486150cba 0x16429d84c7012e 0x353204bc4bf0426 0x89c21482ab009e)) (q (w 0xc446bd8a471d8e 0x185432e89f30b72 0x201429d8cc5048a 0x16401982db012e) (w 0x15610987e700aa 0x9aa02cc4bb1535 0x131c02c40978cba 0x2941bc817a80b3))) (q (q (w 0xd342c38a1e82ab 0x44c31981f30427 0x7b40f78d2e857b 0x1e7c517814317ba) (w 0x1c2435e86e31286 0x1ddc3b587710e36 0x1b40338073057a 0xa0408982db0e5e)) (q (w 0x7be3bb81f283db 0x51c1e286bd069a 0x20620f6c63303da 0x3a9443b41f39162) (w 0xb3e28b8652857b 0x21a443981c710ed 0x5472841c790de 0x7be41c81ee863f)))))) (q (w 0x2f2218fc019063d 0x77629d81dd100e 0xd361cc8bb71031 0x7ca1d8cda1179e) (w 0x1f38226 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,1805979735667294212),(5,626465972267852926118792691845),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,1474612),(23,62871780490838325389951121),(24,83023128240212),(25,16711999542),(27,1008875042450874421),(28,15089999660526044921902),(30,112163609419941),(36,1072082069062486778537545236501),(37,886458763716739102561779728391),(38,9187518973136522108953),(39,1040453024655827122),(40,855785096552194183),(42,16711999512),(44,139104932667416),(48,16979255381),(63,178283314408939000453610389508),(64,594278926082371302174800093319),(74,9445813951710079991991),(75,1139547609822363810),(76,1207024624592855044),(78,94569006997636),(81,539804728798110070748749037703),(85,9445872508951267557462),(86,8523413693230765957263),(87,113260906021007),(88,428359293447726618612752400430),(92,9335065932723589333078),(95,8892402629997193773237),(99,15717068780757343856017412),(102,15827689254199222312985),(103,124824616366432827151122451),(106,16980295708),(107,139104932561005),(108,139103255052384),(109,14363025563),(126,15717068780756244143063044),(127,25388807397082652290990086),(140,1139543210366247074),(141,767606847874518221259964350482),(152,136353871487108),(157,1080982120351064196),(160,83571273015349),(162,138555176222816),(165,71334002942205097625886884),(166,138546787311701),(170,999895335282360465),(176,1270067325613342747),(184,1135039057694162997),(186,7010614031154278482062),(187,596755108650588329170550530184),(195,1121519466946756680),(197,421967749017621098016838501415330152333316),(198,1139543211977056432),(199,548888),(200,140754199961769),(201,139104932520089),(202,1966243),(203,9335174021863760912571),(204,9445872514449899380905),(205,118209782366374),(209,1315075283132653572),(210,1315079681447600132),(220,810742502202318980),(223,108203030288100962167283753),(224,8782563164869906774554784664313885),(227,343044507037031152513113393245623702200341),(228,849261023015321626877906034760),(230,767611684168060962188527058950),(235,7708187255893969360900892949757981),(237,1153058409979633854),(238,623994323872368180837320409256),(239,69823362190027274249535560),(240,819750800968704134),(241,1035927981531660455),(242,1035923583082487942),(243,1035927981531652230),(246,1393950400152250763840114299816596414295908374),(247,1393950400152250763840416309924083635425976345),(249,8264573738420567203865),(254,1121519466946756632),(255,119860593467525),(256,14020966716626608554038),(261,14352044305545041469484),(263,2535581006945450569919611326095385),(265,68727060406313),(267,114860497212371975625351241),(269,1153054009718055057),(270,571996605668770218585480175636),(272,76473081297118850762317849),(273,26297272838395678129823769),(274,208915598770267),(275,102266259734690),(277,139104932913357),(282,77380587498728999716487330),(283,1121528813870104673),(285,7139670653093377691281150787502084),(287,127008761290916),(289,7895769466833195368496),(290,16711999695),(295,7707625166437311091212177925062700),(296,1927609364018274324),(297,13577312602188096593959),(300,208915598884909),(302,69288544883580419753611043594744381484),(304,105016045478050),(307,436899197473169428),(309,1153060607727730850),(310,1080981565829734453),(313,123615100264526885496700934),(314,2535563673064448460006931931799569),(317,139104395755684),(321,911223011752229737491532685329),(323,72543444946344583677681705),(324,1892515),(326,540419908405385789073630399235132445892629),(331,1121528262100385816),(338,4612194978516963762205),(346,837769598330101906),(348,130870057134768111030018056),(349,18135842874291025357209612),(350,138549739888680),(359,140754267521231),(366,4685791253363904936405162774568985),(369,767554863178799545422083964932),(371,1153048513301045438),(372,2109625640725028670359478737354774),(373,16980574422),(374,47834460495897),(375,139103724478633),(382,824258248953725061),(393,154488967798857),(395,8043748802220925706402),(398,12617996332615961337863),(399,131956026753228),(401,6937277361702058558327147574140953),(402,155039394127890),(406,1139537713412137107),(407,8191250689517230866567),(408,3449113),(409,12282405017),(410,124259176767643),(413,53171412006145085188815011189371224068),(414,14906410425567597223965),(417,1711436585125765149),(418,1121496924677128340),(421,175924880678941),(422,8265028606930733703176),(424,51177427936563469212387985891740778502),(427,1711436585461194781),(431,306086402193415388021812236582894224245934740002095108),(433,9298280541413728133172),(438,828762948898046100),(439,38386042418287130273573641274953768980),(440,14647277792311722303541),(441,131951194325124),(451,80273342496835),(454,119998505593084561550655492),(456,887298196832829572),(457,896305396087570564),(458,950348591616016516),(459,124804368744580),(463,1459208065542299652),(467,112163609419908),(469,31435650401716857226207240),(472,4888632710486092024487967604285448),(476,1035927981531652233),(479,4169292956419257212948),(484,1035945575865450695),(485,8264573737320854249525),(486,1035941177416278150),(487,1035945575865442438),(490,8276163990502802833033521063804972),(491,2535556245424471096730552237522982),(499,10330505474288394600455),(501,126457260597391),(502,9187302803108221173913),(508,15053020595190753755202),(510,136904297381912),(512,886468435344661454830715985993),(513,563003285104361501),(515,4612172453919945277469),(516,1540298698364862486),(517,1153053461439037659),(522,4132561604457372418052),(523,2656641904884941111300),(526,9335174029561080299694),(527,16912449632),(528,1013432526067826774),(532,139104932700348),(534,257522661627167870578587910151),(536,132506654777517),(538,53171269989667405922270524239386083369),(539,1648379043718619182),(541,517287690242321590981206345043610308108329),(543,9224335917139552092294),(544,1387177408398270484),(545,2211045117290069552543043582042156),(546,140754468593854),(552,1117024662406365289),(559,194069506990109),(565,923348437818286216),(566,27381252195),(571,140754267414711),(581,9335174030110903304360),(582,119861130453138),(584,591804859687790478531419766951),(586,1121523314231517353),(587,25692699239116720285319180),(590,15503646772),(592,17181663422),(595,7708187255893969360894295074635805),(596,62128917020689),(597,1022660577868606779893926428694),(598,562996686692442132),(599,34155991790804699074396207),(614,124830114288837714772418585),(615,1157557611426234532),(618,1531276106215890964),(620,3468379733113528778777),(621,6789203543431737425944),(623,37783101155903134801010710),(624,2629913),(625,828746454008995975),(626,18858614829),(627,1013430877135978650),(631,16913268957),(633,119859452272786),(637,32040076422541273222185026),(643,31133049917338539434254358),(646,136354408882380),(649,6288104110602222624635626726023193),(654,34155954870293305093668937),(656,34155733401252737667211269),(659,138001058529332),(660,257522661221276443965124845590),(661,1080947480969519125),(662,102762605759835960454053894),(668,8338856175002692501651),(676,186922815889476),(678,4612122914325856165917),(679,140752388022395),(681,4612194978516964057148),(685,194072191590460),(686,34154847844943360432480276),(687,16912449623),(690,131951596797973),(699,69517404073944176476626992),(702,1387155418165714973),(703,53332622671920),(704,84931097580054907558871062),(708,1639371844329504812),(709,4575283464424686731308),(714,16912687228),(715,140752589406319),(719,1135039063399170220),(723,1648379043718479918),(724,16712057063),(726,3579091728799551922196),(730,968387732090126486),(734,1080995317645164718),(741,101717107875892),(743,421967749342211455522458759613479662010372),(745,16913186940),(746,1153053461439013079),(747,1085494518890496176),(750,136901479268376),(751,33853944816841031409844268),(755,562996686692458521),(756,9445818447611515347106),(777,4611924736697375596552),(789,37783433354946639397535773),(791,137455665422519),(793,68723436609558),(794,279245718563242001),(796,103064763508823717417771046),(797,1130507972356915350),(798,940931148534549566186618110012),(800,68725181423645),(808,53332421566534),(825,1711494860383404101),(826,1751936540138848260),(827,1769950938648330244),(828,1265541735216627734),(829,1261038134985170951),(830,1751958533056086060),(831,1823994134176776196),(832,1878069768117198868),(833,1842008532686258180),(834,77682782190773638266167432),(835,4612122911575734919188),(836,270242367599198228),(837,963839045506080821),(838,562984041973194790),(839,11843318661460032880688),(840,1769972931565568044),(841,1261037034399662085),(842,382851049981132820),(845,3318029),(846,15089778950056423038980),(847,3514641),(848,3547409),(849,10920981455021548027940),(850,1540282755446136851),(851,1139534415682830498),(853,3350805),(854,6678482547142590365841),(856,3350807),(859,2213848007114865426452),(861,3514649),(862,3547417),(864,3318043),(865,3416349),(866,16912449560),(867,3514653),(868,3547421),(870,3252517),(872,3350821),(875,252559716987521837668862312452),(878,13023869716791220813832),(879,163279154610184),(881,3547433),(882,14499618272979467206722),(883,14942340130748496445506),(884,215423631761244696245591810068),(885,1121500773102297223),(887,1842030525603495980),(890,3579091736498750930966),(891,4612068857384620294164),(894,3547445),(895,140754199961781),(897,480521241891234676777937788398698934509590),(900,3547447),(901,3910993502292410744876),(902,3350847),(903,193520556646417),(909,3547457),(910,3136275292689568866329),(915,3318111),(916,1121496369216421942),(919,1491011),(920,34155954825252360547803204),(921,12138426031493557567526),(922,279803768539683866969412804633),(923,11843192534277959163929),(924,1896082519909613618),(925,4169346999614785691673),(926,193521630584849),(927,80273342496875),(928,138555176222792),(929,2271892346101135253292025345753104),(934,23624147041),(936,1139547608412766262),(938,2810153),(942,3481959),(944,140754468847806),(945,12618036865013211799574),(946,900800198816596040),(947,80273342496852),(953,89464679944432381115809817),(954,1134987379439861884),(956,1139510223473844372),(957,963850593599782998),(958,77380587633869977376202933),(960,1531270608053706825),(961,77380587593332081426768034),(969,819735405523927094),(970,7464543298103014319188130654625801),(972,77380587629366378084499624),(975,3481969),(976,3992298951315386838975187211220002973461708816),(979,1135024765921837106),(980,1035908187637710950),(981,684627416702812184),(982,1008886589873487968),(983,139103254085719),(984,262474421489161483201370275844),(985,51177427936563469212387987540404125700),(986,684615868541739032),(987,136354073264332),(989,31435023117833409453539336),(990,99517144965267),(994,1445724203889631252),(996,5608193049459698343960),(1000,127247965378616271093178393),(1001,767592648161374726387134816306),(1005,76472896937790899244826756),(1006,137454927200439),(1010,138001058799764),(1011,1335320),(1015,37480722203628425615786028),(1016,1116993323170717828),(1023,4169441576857368969265),(1042,8389533741),(1044,123159664853065),(1046,139104194666718),(1047,6247145584145743035067464222449670),(1049,8892344075504718184593),(1051,9445818463005818855569),(1052,71947000835528613681042549002807353369),(1053,9445872508950126370961),(1059,3468379737509561810964),(1060,14942245541958624911366),(1062,1153054011731747021),(1063,279808000370424893023302664236),(1064,1139547611097268412),(1073,25692699261630871540932613),(1080,4169401049956065902600),(1086,136902687326292),(1097,1139543211305771170),(1098,6789226075725002719382),(1112,391859898771775510),(1117,1085494518957334694),(1119,1261048029516038161),(1120,4169401061504159547433),(1124,136349240836228),(1132,31434764813864688064708633),(1140,1441321209106374676),(1147,1261038133911388179),(1153,1387177408666705956),(1158,1396149973305188390),(1163,136901479833684),(1165,10330568516986596392967),(1167,11363757328498919055401),(1171,12618036868861838114889),(1172,12618036870511105556559),(1174,3210116319877456404500),(1176,11437445226701668032534),(1177,2892057),(1179,855785096552554646),(1181,14021056788619290386500),(1182,436893145997950996),(1183,3468379737509561810952),(1184,11363577188362450542617),(1185,3383639),(1186,60450460408816211336028227),(1187,3383607),(1188,2547993),(1189,2287643992258225815572),(1190,3416445),(1191,4612194978516762697788),(1192,1441214007326769169),(1194,138555109572658),(1195,1261055728110739476),(1196,1153060609606951132),(1199,139104932954332),(1200,186922815889428),(1201,279253416688271382),(1202,84122774044756),(1203,9482747909024709877833),(1204,11363757328498918924313),(1205,1387154318519672857),(1206,1035932930072174726),(1208,130300450308180),(1209,10268344392),(1210,5637734424),(1211,10268442696),(1212,118211594469526),(1213,9445818464104860745873),(1214,6443040792),(1215,2892061),(1217,1130534913613070498),(1218,89464347903039054343880711),(1219,187470893776944),(1220,32040039506532928642973762),(1221,1080990367828746281),(1222,62128917037073),(1224,129755862302857),(1225,3121461),(1227,1139543212379840712),(1228,101167352037526),(1229,101167352135830),(1230,3416405),(1231,1589817402269605913),(1233,139104396001476),(1234,127008023060646),(1235,3514721),(1240,20737433680),(1241,101715093651496),(1242,140754468831420),(1243,9150274191577006022788),(1244,26297162171439285639913479),(1245,1860020734655873062),(1246,11363577185613537116185),(1247,193520556679241),(1248,1153060609002799292),(1249,108207346826211459544408102),(1250,226505905651792),(1251,262470492037476332793191841836),(1252,8892330547111032938668),(1253,6789226075724801294471),(1254,7933005284632488460420),(1255,21476401200),(1256,846777897297813652),(1257,8191286718314249896081),(1258,3416373),(1259,112163609419911),(1260,562997787881807901),(1261,120410953269398),(1263,3800358072196891090951),(1264,13490135126),(1265,10268360776),(1266,824258247879999636),(1267,3579060210201847570461),(1268,1139547609822044322),(1269,279256163923705876),(1270,436895898468384788),(1271,3514709),(1272,1391659019605147668),(1273,16980582584),(1274,140754199945385),(1275,1783634381123854382),(1276,3383655),(1277,15384967400829514850324),(1278,1819512527466643500),(1279,139104932405401),(1281,1035927981732978822),(1284,4612235486722340921369),(1285,169882936098876),(1286,4612235490570833002516),(1287,1261037034668236808),(1288,1445688469291941908),(1289,14020543399703388045372),(1290,152458630924802334858062705820768063848457),(1292,1121498017678393368),(1294,100617461899397),(1295,563012083076530217),(1296,68727664525341),(1299,21542740048),(1301,13208364209916567248966),(1302,1589817401732931613),(1303,175930249445405),(1304,3449161),(1305,3837359660480806289416),(1306,3837359660480806305800),(1307,31435650401713008532832264),(1308,140754468847838),(1309,32039670540121858879045636),(1310,421967749342159458715783104809592705564676),(1311,27918082142),(1312,732933046702085125956226564104),(1315,1139514621721690274),(1316,3449129),(1318,53331683164208),(1320,1022571721747150195295640870967),(1321,229256563998780),(1322,563017030140936252),(1323,563017030140821564),(1324,1116993325049782420),(1325,1139547607070425183),(1326,1387141674270367780),(1327,828762948898160788),(1328,756688305986535445),(1329,828761849185075333),(1330,136901480038553),(1334,14906410421715883917356),(1335,34155954870293305093595158),(1336,139103389196489),(1337,139103389196452),(1338,1139534964633067667),(1339,1396149973036736550),(1340,2150098843603716459575852614696964),(1341,1531271707766267929),(1342,139102583701558),(1343,34155991655681863155089425),(1347,591805162583386717836973244550),(1348,16912982191),(1349,31133049917337438513209366),(1350,27649646686),(1351,1679523),(1352,1265559329550417942),(1355,436900846740586566),(1357,139102583455768),(1358,1531270608053510173),(1362,563009333559427132),(1363,132506252443793),(1364,1153054011731607725),(1365,1540282755446382662),(1366,257513593650417505646485487624),(1367,122113314174698170788184105),(1368,3210116313280386670617),(1369,279256165802983444),(1371,193521630584905),(1373,9445872477612233072813),(1376,28412966809694825110355993),(1377,1711436586065731629),(1378,3514697),(1379,115154243070420634778779670),(1380,257515709381291302889053274120),(1385,27918999649),(1386,12581147876616525348872),(1387,8338666980383270805524),(1388,186925231808532),(1389,14021056788617746677780),(1390,1787965337157812228),(1391,139104932995279),(1392,562996686692458516),(1393,228700096462856),(1394,1121499673590669445),(1397,68725181423641),(1398,423386199433068564),(1399,1261048030589820948),(1400,14021056828202850025557),(1401,1261030437330010129),(1402,1017933926738911410),(1404,277331515939624790701357154348),(1406,819738700769837077),(1407,186926976639044),(1408,846777897297813668),(1409,2150190453584585897409895756611588),(1410,900799093062967305),(1411,8523413677835724071074),(1412,34155733401264832295149588),(1415,208923115102330),(1417,139102583586856),(1418,6641584539998018142233),(1419,140754267414718),(1421,1116976276310761527),(1422,1783483730447679532),(1423,93700975464149376611794982),(1425,89462466222551896017911816),(1426,255041945365640247503338283028),(1427,11437445230550093045801),(1429,1878069769795043388),(1430,1441214007326769193),(1431,4169450606599229538352),(1434,141303955292272),(1435,132504910110884),(1436,9335174030111373131952),(1438,1080981565829718066),(1439,109955995115573),(1442,9445818456958035165359),(1444,3800421139085892173844),(1446,11363577184513824161817),(1447,122406174444905658178486278),(1448,3481929),(1449,139104932970718),(1450,436893145997934600),(1452,1017913033534840980),(1453,18858098736),(1454,1121500773102297238),(1457,2287643984011888607240),(1458,215427259202795333985444765716),(1459,124257968619629),(1460,32039854998555396451901444),(1463,3481897),(1464,31433842382079911780335624),(1466,3210116313280386637844),(1467,136354543165644),(1468,15973703870),(1469,136901480063126),(1470,138550679412790),(1471,117653516034101),(1472,1391660119317979161),(1473,4612235510914549719069),(1474,1153060609606951100),(1476,8855401035659521876039),(1477,175925887311889),(1478,186926976639058),(1479,127008760733831),(1481,1022420481855627428),(1482,16711950520),(1483,1022418282630906004),(1484,105015642783906),(1485,101167352037529),(1486,828762948898250902),(1487,16980435107),(1488,1878069769794977812),(1489,6789226077374270161046),(1490,1315075283132653581),(1491,10201768071),(1493,132506319429833),(1494,132506655056079),(1495,9445818455308029493410),(1496,138551887462461),(1498,382843353399721992),(1499,382843353668198408),(1500,138004548583588),(1501,1153043562075881634),(1502,2213857015963387609108),(1503,247727118509875222),(1504,14647012062339038109700),(1505,123314603042287727034376258),(1507,1072087508416986776079123554312),(1508,9298240001318688718980),(1509,175929444237353),(1510,1657386792460812336),(1512,6936804533561963102321),(1513,1396163717401862163),(1515,140754468659390),(1516,3210003715043230982169),(1517,8191210140627239051399),(1519,309519165997544756919495245870),(1520,108202698242201285109932073),(1521,1117002668414541833),(1522,193521630584909),(1523,1261048030589820950),(1524,208924121587772),(1525,25502392427),(1526,1585329198557044785),(1527,208915598377019),(1528,208915598368797),(1530,139104395911375),(1531,140754468716727),(1532,139104395968702),(1533,1139542110049312935),(1534,2213847999418284015624),(1536,124258237055125),(1538,25502392379),(1539,1261054627659587589),(1541,140754468659383),(1542,14647043593583743614985),(1543,132506655056073),(1544,21476384830),(1545,99135754491495030974652441),(1546,207993875794555024665588318212),(1547,108312969494662),(1548,10920940888539839766533),(1549,76171551124778208997392574),(1553,1085494518152282312),(1554,14021056788617746849869),(1556,1819512527466668073),(1559,981902380337037398),(1560,130857119236286),(1561,29058646076),(1562,186923084324932),(1563,279245718563225617),(1564,1639378441399312428),(1567,89464311009554755215458329),(1568,262474421489152474352848510994),(1569,31435871731111196889497625),(1571,1121528813870366817),(1572,2941239),(1573,1153054010657570978),(1574,132506655138011),(1575,118209849516210),(1576,139104932954300),(1577,139104932839614),(1578,2292169806060729590862042806558728),(1582,8523413693230765883526),(1583,999917328869679127),(1584,1153054009650938018),(1586,208915598884893),(1587,7896021699202881994838),(1589,3800308532600855928854),(1590,31435871618512959398289416),(1591,436900846606368788),(1592,9445858997602965242062),(1593,9445872508401847353550),(1594,118209849516213),(1595,9445818464105330393233),(1596,8276134276314787336632057165553712),(1597,3800421132487614603289),(1598,562984041973194774),(1600,1396172513025081391),(1602,3456759802610970293228846808983953707041439748),(1603,10330541512983971045396),(1605,13208945174268498165798),(1606,56494339966750295211703265134423097348),(1608,841887481435206282696890613797),(1609,436900846740586518),(1610,1153060609606516909),(1611,563003286044172348),(1612,4612122919273994035229),(1615,13208377720165357969481),(1616,24763965520),(1617,4169459613798484279344),(1618,4612122919274128310294),(1619,140752387432511),(1622,2292184663154700393794777030926374),(1623,132506319233197),(1625,15839584420),(1626,16712081592),(1627,15839584452),(1628,15503753325),(1630,1878128046595809340),(1632,139104932995256),(1634,136905171460193),(1635,1139547060267884750),(1636,123160135155919),(1637,1279107510351142932),(1639,53332421566486),(1640,208928685137965),(1641,139104932520117),(1642,12617964804669589348377),(1643,137454457340082),(1644,1387141674270367764),(1645,124258304163973),(1649,10330568524685056909337),(1650,1531270607113789465),(1651,3991977687542609296293890848427492571015880708),(1652,140753663410351),(1654,1080990367829262441),(1655,591793068823685046524677890089),(1656,127008761307337),(1657,846776247090618516),(1658,1153058959735447774),(1659,487301963811353665401371977905545115148292),(1661,1153054010859184318),(1662,11363577188362316300317),(1663,3837359656632179630088),(1664,16980517084),(1665,136905372377257),(1666,127008022798471),(1667,140753663287486),(1669,9187518942350196416553),(1670,9335174030109359595665),(1671,973052910991602402545413726274),(1672,14906410425567597264951),(1673,824242854582845526),(1674,175926021529617),(1675,9224412488229828575378),(1676,138551150084251),(1678,999917328870719623),(1679,139104396001444),(1680,16980148387),(1681,3800421137435417001991),(1684,9445813951707194065046),(1685,999887088273317903),(1686,6789163015433339699335),(1687,1396163716931960851),(1688,15503753380),(1689,140754468741310),(1690,13577312605488242302993),(1691,1135039063399170237),(1693,110628149976019908373700661),(1694,119860593524820),(1695,13577312605488242360361),(1696,7342659925882862485639),(1698,1062973768954380456),(1703,140754468438189),(1704,1010191112170163810792387452994),(1707,136894969708568),(1708,1878069767647412269),(1709,131957436235919),(1711,732948758678933967724783665156),(1713,1747425245675167748),(1714,1441220607818833937),(1715,563017030140936221),(1717,16644825292),(1719,1261030437329993745),(1721,436896997912944662),(1722,950360688592978068),(1723,16980517052),(1724,6490650879657268016648745268994077),(1725,139103388999853),(1726,1008890439305035872),(1727,12819202210),(1730,1153060607928737954),(1731,16980385975),(1732,1157562001754292308),(1733,1139547611097129129),(1734,14647106643980540108804),(1735,108202698242201285311119367),(1736,3136225748696426758169),(1737,1121522761320939592),(1738,6247145584145743035067464222392326),(1739,139103322169534),(1740,111225344864159682557190192),(1745,53171412006152339592386521243599675438),(1746,262470492037476332790507159556),(1747,14906410421716219519017),(1751,981897982156275784),(1752,123160269398220),(1753,15089733919008555704326),(1755,3556974613),(1756,824258249356419222),(1757,14161494171),(1758,129755526832261),(1759,9334863232799689334808),(1760,103366375415977),(1762,119687567288493311217205314),(1764,140754468831293),(1765,9224444015624163000482),(1766,1387155418031472669),(1767,262470492295739760873408970758),(1768,11437373172956055117849),(1771,16712081639),(1772,1062961675668586628),(1774,7895967656007152246870),(1776,562164749188525324883156363724867061825540),(1777,14499438108649850052614),(1778,124825649627337670323806215),(1779,99136086636478846428848196),(1780,37783470270965980770877486),(1781,1819512527802261548),(1787,7181353014),(1788,1035941177416278183),(1789,12545173125540996358164),(1791,139105067212964),(1792,13208422760010325221414),(1793,1022569908321486752808014635049),(1794,175925551824943),(1795,136903626940488),(1797,1261054628464893974),(1798,1531270607449260037),(1799,111225344837124888237309997),(1800,1531393203801333789),(1802,14647097636781151133702),(1803,13577312602189103489072),(1805,421967748591700400767235875257951832915972),(1806,16175128711),(1807,8296352310013454361379438493581316),(1809,111225344864155832655675433),(1810,208915598770235),(1811,132506654974153),(1812,13577312604388730732561),(1813,1639371844329447468),(1814,208915598762037),(1815,963853888912793621),(1816,1139530566855147724),(1817,140754468790447),(1818,495202312986999510088120868889),(1819,824258248752439446),(1820,140754468397151),(1823,9261337508718981775522),(1824,10920940892388331790341),(1825,227056332455986),(1826,1387137825308483604),(1827,83568588398613),(1829,7305658333200229924999),(1830,16175128774),(1834,208915598770227),(1835,9224371949784257527958),(1837,194069506760709),(1838,4612077861835095908377),(1841,3837386685925652897799),(1842,16175128742),(1844,108202919607636518030991401),(1846,124258304303237),(1847,841883855432524203454439301140),(1848,15503483004),(1849,1639371844329504829),(1853,56826646992936343495517341979530248214),(1857,1035947774888738918),(1858,1008889885857849365),(1863,127007955943587),(1865,981897982156013608),(1866,9445858998152183775394),(1867,208915598630972),(1868,186922681139219),(1869,208915598770229),(1870,1878069768117198884),(1875,1121496373041627190),(1876,12617964804669790674951),(1877,5192893615155189132416786092966022),(1878,436900846740611092),(1880,819701865049923605),(1881,1035942826683719814),(1882,123615801299356177391607829),(1886,8389296189),(1888,4868370109736605151514842136494226),(1889,1747420847360221188),(1890,208915598696508),(1892,123622995615119366364012552),(1893,391859900382593053),(1895,123622995615123215393153049),(1896,15168209059),(1897,3579091736498885025817),(1898,1139548706112372898),(1902,139104932503721),(1903,455608181404255965173260918805),(1904,136351724003460),(1906,136349643087893),(1907,132506319429828),(1908,436889300056219665),(1911,1121520014487633944),(1912,4169428084752130891798),(1913,76171182090801048517583012),(1917,108203030288100962167349295),(1920,75566719199019676841803926),(1922,1121488671024152600),(1923,1017908634884292744),(1924,128452537793668148296753200),(1926,2150116177182228783602249391816713),(1929,6715299458698818535477),(1930,1261048030455603207),(1932,60150848751903525773131908),(1933,382851051860410397),(1934,382851051994652701),(1935,69520023849408354581545094),(1941,8818399452329718177942),(1950,1117019159009239113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2611072 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8fa1dec0ed16c9 0x260c66b423f8a76 0x123411f81b3058e 0x4474781dd07fe) (w 0xb6c29d830b150e 0xb2c32141dd8066 0xf16539859909d6 0x18fc2dd86171c61)) (q (w 0x18c468b43ff846a 0xb1c16583ff09d2 0xf141d38d31196e 0x4400481dd1af6) (w 0x14ec01982db150e 0x18242d4830b1d1e 0x6c02a813d0996 0x4f42658dd7172a))) (q (q (w 0x7cc01941dd80aa 0x130447184c100aa 0x7760ee84c111e2 0x24142b8828105b9) (w 0x51402a886b11a6 0xaac57a83b0858f 0x10c45d685af044e 0x211429d85a9058e)) (q (w 0x21ac469807911c6 0x12dc25d801b092a 0x108c4af42c780aa 0x32dc29f81b7074e) (w 0x16a216ec53b0036 0xb742c185d10b42 0x15c414087d10f3a 0x21ac163848b120a)))) (q (q (q (w 0x12dc25d849511a6 0x77600d805503ba 0x83a0edc36503b5 0x1ad2107c2db0e5e) (w 0x133c66242c7997a 0x27d40ee853b035e 0xb1c0a442dd8036 0x207c491852b069e)) (q (w 0x1e409e8dd711d6 0xb1e0ee8d0b00aa 0x23ac2958a5b0b59 0x4f4163848b173e) (w 0x6c02a8d0b07a2 0x1e5424c42c783ba 0x1af44ce879f0292 0x2adc3bb876d0ee2))) (q (q (w 0x7746eb887308ae 0x219c02a880b01da 0xb7616e82c7858e 0xb1c16e8edd06c5) (w 0x340c00d42c78036 0x1f54137897a85bb 0xd9427a827509b2 0x16ac11b8663188e)) (q (w 0xcc0ee82db0e5e 0x12ec47088e700aa 0x136211bc2c7119e 0x311c59c84f504de) (w 0x77402a80330b56 0x76c31a87d508ea 0x44c11b88ef1b12 0x219c46784bb11c2))))) (q (q (q (q (w 0x23ac16e80550066 0x12ec47c41db858e 0x3b5213ac8db046f 0x39c4218877d0b5e) (w 0x3304334853b198a 0x6c310806104ea 0xb760ed82c703ba 0xb8a13acdd704e9)) (q (w 0x139437389471bd6 0xc8c292840f0d66 0x1d4c3af8777091e 0x311c43989151072) (w 0x13407884f509f2 0x18cc66786951da6 0x1cbc2a3811308fa 0x1d0402a803305b6))) (q (q (w 0x77416381db05ba 0xc8a0edc2c704ea 0x1f0c3dc86bd1286 0x9d45f581ee84eb) (w 0x18cc34a8825038e 0xb6c397854708fa 0x7740ed86210b7e 0xcc02a81130936)) (q (w 0x219c47381ec838f 0x7740ed82c7038e 0xd8c01980550226 0x71e0ed86210b7e) (w 0x76c31085bf06c5 0x7be39b8a2e83db 0x204c46782811762 0x1540ed862110ca)))) (q (q (q (w 0x7ba13ac2c703da 0x21a414081ef869e 0x9d425d88e1102e 0x71c0f6805503b6) (w 0x7b670388f4838f 0x9d643284bb10d1 0xb7618c85b9044d 0x233c171c4bb11c1)) (q (w 0x13d41b28c528633 0x10a40cb8dae8647 0x9142dc8a47044e 0x6c29d8cc51af6) (w 0x76c2df819503ba 0x12ec16381c70e82 0x71c32e874086c7 0xaac02743b1858e))) (q (q (w 0x16e411a8227063e 0x33146bd8a71048a 0xd8c46883b10a76 0x77400d874100c2) (w 0x76c2df8195058e 0x143c5dd404f838e 0x38cc122859b1a7a 0x38cc523842918a2)) (q (w 0x76c2df81950036 0x13c477865d009e 0xd1c06a404f838e 0x15462983651b22) (w 0x71e019804f053e 0x10a431f84dd063d 0x147a0edc6150cba 0x71c27a80d508be)))))) (q (q (q (q (q (w 0x2cfc6c841c7809e 0x12ec28a8c5306ca 0xc64019829f038e 0x4f402782b70442) (w 0x130447841c780aa 0xadc110862103be 0x77602a813d009e 0x71c0ee84b7030d)) (q (w 0x2e00587da830f 0x257c13585990841 0xadc110866b1082 0x15409e84cb009e) (w 0x2e20e3c18707a2 0x88426581c7048a 0x15409e804f056e 0x14b205cc18707a2))) (q (q (w 0xbbc58341c7933a 0x1e620eecb9f0a76 0x61c1e886690f06 0x2c18f41df973e) (w 0xcc16d81dd0456 0x61c1e8804f056e 0x2e0ef853b0172 0x35142cc8197063d)) (q (w 0x86429d804f056e 0x2c29d8196830f 0x122419641978172 0x8fc65b81b10722) (w 0x34140cb831f0b32 0x2e7c05c800b030e 0x14e2005c24503be 0x1f4c26640b98566)))) (q (q (q (w 0x88c4a086f3128e 0x2e044de4187853e 0x238c0268866832f 0x61a0eec0550982) (w 0xcc0ee853b0692 0xf44005874100aa 0x61e25d8817009e 0x27bc3e186730931)) (q (w 0x67416086fb0dfa 0x3cc019829f15ae 0x13c02a88e10a76 0xf4400587410976) (w 0x77e25d881683bb 0x34c429d839906dd 0x13c0798197033a 0x61c1e880550066))) (q (q (w 0x338a0c3c81503be 0x61c4b486fb0d76 0xf440058741053e 0x65e02a8033009e) (w 0x65c4708ad903b9 0x3ac4b486fb13de 0xf4425d8741030e 0x154019804f053e)) (q (w 0xc9450441878016 0x43c00f80070d7e 0x50c0b7816d0216 0x1bec35d86c70292) (w 0xb6c397896906aa 0x13c0758033053e 0xf64292419780aa 0x27bc4d381490932))))) (q (q (q (q (w 0x61c46f80550d76 0x1bec6e641dd8016 0xa7c0cb88ef03ba 0x154075800b0066) (w 0x32e43154197809e 0x3c6c24c85ef0732 0x25a437d89ef01d6 0x154019804f053e)) (q (w 0x238c25b88e083bb 0x2c0cb814503ba 0x7760058822832f 0x7740278aeb00a9) (w 0x1cf20cbc197102a 0x33620eecd6f1266 0x13a0efc6271326 0x3c5436b42218692))) (q (q (w 0x38438486bd05ca 0x8845f481df0f86 0x1cbc2a385790422 0x44c005829f05b6) (w 0x1540cb804f0066 0x255c4a485128423 0xcc02788cf01e6 0x88e0cb818700aa)) (q (w 0x65c0278e35119d 0x8ae0c3803300aa 0x2194111804d11a5 0x1540cb81870456) (w 0x219c079821c809b 0x65c027829f0a76 0x1a4210ec03300aa 0x275466c82dd06a6)))) (q (q (q (w 0x1b4c6f181430d6a 0x1045c781cd1e0e 0x6ec12b8c5d0ac6 0x1cbc2a38dd105ca) (w 0x61c027829f05b6 0x1540cb81130936 0x14fa0c3c53b0066 0x8a40ce823f0b3e)) (q (w 0x3841108d9514ba 0x1aec0a3814300d2 0x61c380870713aa 0x2c14f82db0e5e) (w 0x16fc0ca80330226 0x87402a8197009a 0x77a0c3c53b009e 0x15e4108822101de))) (q (q (w 0x15402780330ae6 0x33a0c3c04d030e 0x62c1c6848502c2 0xa3436086e90342) (w 0xb6c3978b1d13fa 0x251c17281bd1286 0x239a0b0c29f0226 0x13c14f8e4308fa)) (q (w 0x2fba0cac033032e 0x247c0ca81610682 0x1acc4ea894d12d2 0x61c03c81470d6a) (w 0x65c089829f009a 0x136027803300aa 0x2c026855f032d 0xa7c6eb8b3c8017))))))) (q (q (q (q (q (q (w 0x2c01981970936 0xc2c00d400b809e 0x1360e186a28067 0x2c52027c3670415) (w 0x1fa443384cb18ea 0x5861208dbc80ab 0x61e00584ff0815 0x76a0cac6411015)) (q (w 0x3a4a0cbc2bf0672 0x395a0e6c50b0a22 0x145c4e941df8a2e 0x84675a83f88417) (w 0x149210ece970c79 0x4f45308ce5190e 0x379443642219016 0x189400585c70b82))) (q (q (w 0x25344a1840910ea 0x219a111c6b50d66 0x21bc5e18e1f08fa 0x38941b5422b90c2) (w 0x16942e285c10706 0x1c6c4a6875d0ab2 0x1c343af87570eb6 0x14731822b1786)) (q (w 0x21844378047008a 0x21b40058874808b 0x3b4a022c0450457 0x11f442f84a30392) (w 0xd3c5e881010602 0x14020886f0672 0x1600d80dd0222 0x250c4a684090c4d)))) (q (q (q (w 0x4061c287110e26 0x50c08083490009 0x2f0c35584570446 0x21bc4308111199e) (w 0x21cc2e385cd10ea 0x1140a34005808e 0x41db8ccf0446 0x8aa022c22b0222)) (q (w 0x140a38223076e 0x16fc0008111008a 0x1626088748003 0x1fa2022cc811639) (w 0x4064338aeb097e 0x13d467488371775 0x149428f87cb0892 0x726413876d0e1e))) (q (q (w 0x6cc2c48af10a89 0x145462542238452 0x3b3c3c682230457 0x26742df882710c2) (w 0x1bba111c1c9129a 0x17ac1ea826f1c0a 0x149428f84490866 0x1af427287190eee)) (q (w 0x253460282230d76 0x163c180885f0392 0x6c25f87e9196a 0x219c25d88650202) (w 0x16fc206886f10c2 0x152080c8770cc6 0x83c58a885f0602 0x12fc25d82750fd2))))) (q (q (q (q (w 0x21cc24d851910de 0x21dc080805590ce 0x217c0848b7a8203 0x44c1a2885e8393) (w 0x274442f42238212 0x21cc2de8d111512 0xd9432d86570cc6 0x21bc15e87e506fe)) (q (w 0x1a0435a42358016 0xe741af423f8692 0x251c4a18b2b1d52 0xfec11a87110e26) (w 0x194427c83f90dce 0x6c199885f1366 0x21bc4308dc5032a 0xebc54b840d09ea))) (q (q (w 0x2c436813d1e0a 0x21a4433847d10ee 0x11820cac2bd0202 0x149460680650002) (w 0x1d1435e876b028e 0x128c372875f1286 0x1ec427c8dc515ba 0x333c64980f101c6)) (q (w 0x1fa458a82230d2a 0x10344378861032a 0x21dc23e800b10da 0x196080886910ce) (w 0x2c540a189570391 0x21a44b087530d7a 0x99c0eb880a832b 0x1f043a9871b10c2)))) (q (q (q (w 0x1d244a1892913de 0x1db4005886d08fa 0x3744348961133a 0x8d61a48ae08393) (w 0x40443381c900c9 0xaf4253406590ee 0x1db43e089291016 0x26744f7871b1286)) (q (w 0x11f44b087530e92 0x2c436887710c2 0x21a2080c86701ba 0x6a080c101097e) (w 0x65443341c996ba 0x198c755419581ba 0xaf45d3837f06ca 0x65408484bb0016))) (q (q (w 0x91643b81010fd2 0x267419889a70441 0x91438987150e32 0x65424d827510ce) (w 0x145443b81010fd2 0x4043f4819500aa 0x139412e422190ee 0x17bc23f844b0d6a)) (q (w 0x88434a893d0286 0x21bc43080550b7e 0x219c24d827501ba 0x21dc08087e9032a) (w 0xe6c22789ec80ab 0x126c13a886700aa 0x37408087e9032a 0x1bfc42f405590ee)))))) (q (q (q (q (q (w 0x30344fb8c810cc6 0x2c54005886d10c2 0xea40e684b28203 0x4040a383df0212) (w 0x85c2fb847b10e6 0x253451880e30f02 0x1c6c38486bd133a 0x1ddc3b6876f13da)) (q (w 0x1fa41cd89bf089e 0x40624d84bf04ea 0x4020a3c4530aa5 0xd12080c87700ca) (w 0x38ac24741958272 0x27dc64085f71caa 0x396c10787031782 0x25344ce87090e36))) (q (q (w 0x1af4767878d0eda 0x128474941cd8eee 0x16c474942219a0e 0x26243e58c7709a6) (w 0x147c38784490896 0x8841b281cd0a4a 0x1454331822b0452 0x2c436882710c2)) (q (w 0x21bc10788730936 0x2c540ca885f10ce 0x21dc43284bf0fd2 0x219c03280550202) (w 0xab400d41018976 0x73664b8a96832b 0x2952122c23f0291 0x198c68342578c1e)))) (q (q (q (w 0x88c458886684bb 0x26cc65a428d90d2 0x21cc00d828d0fd2 0xdc44a38044851b) (w 0x8a438885f10c22 0x35fc1bf8a2110be 0x198c110836506ee 0x2c436882710de)) (q (w 0x202c4348873051a 0x202c3208866808b 0x12ac388422190ee 0x37146bc86e71b1a) (w 0xa3627b84f90f62 0xa3412b87b10399 0x51c41280f701ca 0x1d4c27c81c0839b))) (q (q (w 0x7342498c6f04ce 0x217c433847d028e 0x21b443788610666 0x70600d88690016) (w 0x25343bb8bed0c59 0x1a240a186b50d7a 0x2f94000823a839b 0x3a443788610a4a)) (q (w 0x170c6f0400181be 0xe1431685850b92 0x1db43b5871b129a 0x3a406f80010eee) (w 0x1fa41118ccf039a 0x114110801b0382 0x404434880b057a 0x21dc437806500aa))))) (q (q (q (q (w 0x6a000c00b10da 0x17c4559404595ca 0x128202ac3471442 0x3ac474406586ee) (w 0x42c00f867e81bf 0x50c0a4816f021e 0x1c6c35e86c91a22 0x1d4c3e18ada81d3)) (q (w 0x9dc190870a8203 0x20940748a2f06fe 0xd3c364816d0e36 0x404364816e81d3) (w 0x69e0d3801a8383 0x6a0e6c2b70569 0xb4400d4221861a 0xa3616a801a8447))) (q (q (w 0x6a156c9370035 0xc0400d42b385a6 0xb0616b801a856b 0x6a163c2d90035) (w 0x41400d41038206 0xb36166801a820b 0x6a168c3090035 0xbfc00d41ad835a)) (q (w 0xaa6154801a85a7 0x6a16ac2b706b9 0xaac00d42c98592 0xb5e1ac801a8557) (w 0x6a0d7c1af0035 0x6dc00d41b38366 0xb6615b8310836f 0x6a0dcc2b70371)))) (q (q (q (w 0xd6c00d42cb8596 0xbbe4fa801a85bb 0x6a17fcb010035 0x1a1400d430186da) (w 0xc2e37f801a8613 0x6a186c3330035 0x291c00d43119576 0xcce5d1801a865b)) (q (w 0x6a1a0cb9d0035 0x2e4c00d434594c6 0xd665cb801a86a7 0x6a1adc8930035) (w 0x1bac00d435d97f6 0xd8e679801a86bf 0x6a1b5ca5f0035 0x1ab400d436d8f7a))) (q (q (w 0xdc66dc801a86df 0x6a1c6ca1d0035 0x272400d43b19c6e 0xf566e0801a878b) (w 0x6a1eccedd0035 0x27a400d43df9b0a 0x102652c801a87ff 0x6a205ce6d0035)) (q (w 0xadc6df41198232 0x109e669801a8843 0x6a230c2b712a9 0x32bc00d447996b2) (w 0x12363bc801a8917 0x6a15bc2b70f4d 0x2fc00d449597a2 0x128e6ba801a817f)))))))) (q (q (q (q (q (q (q (w 0x6a17ec2fd0035 0x279400d44a798ce 0x6e218801a8957 0x23b4218c00b11c9) (w 0x133e14f8cfc899b 0x1dea26cc53b19b5 0x283a26ec135025e 0x106c2a244e580ea)) (q (w 0x19fa20dc58f0bd6 0x18447944ff8216 0x1f145e54513899a 0x14e61ac85408a2f) (w 0xe22a5caef11b9 0x34ac1c14039867e 0x261433f433f816a 0xb4c156455394f2))) (q (q (w 0x157e2f78d668ab3 0x101e2f8840711d9 0x27e417085f517c1 0x536030814c8ac7) (w 0x37ea2b4c9ef0931 0x23422bdc9d5133a 0x2c47d42e385c6 0xd9469945a991e6)) (q (w 0x37343798947164e 0x2c479866b053e 0x16be26288fa8b5b 0x9840a98175044d) (w 0xd4c1ac81d1047a 0x834104805b00ae 0x6bc6ee8f1f0612 0xb6c005884106da)))) (q (q (q (w 0x23ec187860b0c42 0xdb61a48aa48613 0x29742dbc04f1d85 0x12607d86fd0092) (w 0x3a5c2f68c9f1311 0x1e143e1851b0c52 0x16142c380490eee 0x234422b823506da)) (q (w 0x4f445988f5098e 0xd2400588f303d2 0x23c447d88e10612 0x32d447c40498b5e) (w 0x23ec18780490613 0x23ec26388d08093 0x23f44ff88fa86db 0x27cc47e40498092))) (q (q (w 0x1bda2ddc4570a9a 0xa5447e820d033a 0x3e42dd88f91982 0x355c0478817068e) (w 0x16bc478830f027a 0x23f22e0c8fb06da 0x16ec47c8cc10a9a 0x17043eb8459102e)) (q (w 0x16bc478813d1aae 0xdb61b688fb061e 0x4142538d131395 0x344c18044a78552) (w 0x226c1b684a705fa 0x12647d830f0092 0x32d217ec33918a1 0x1c3c468436d8442))))) (q (q (q (q (w 0x1c644d388fb098e 0x1f5c13f8817145e 0x23c402488690302 0x2e6c44d44a78b5e) (w 0x292452081bb0386 0x205c1a38b8b0e2a 0x1dc00588f30ade 0x6043eb804910d2)) (q (w 0x129c47e81591982 0x109c44d454d91f6 0x1c545248a410386 0x16ee434800b11e6) (w 0x6740e182ff1135 0x7ee43481fb1482 0x176420c825b0b15 0x1a7c3d280b7016a))) (q (q (w 0xce40fd86e10dc6 0x34541c2834b0636 0x9fc00588f30b76 0x153447c88fd10d2) (w 0x15bc03b84591982 0x23c447d800b11e6 0x205c02488690b5e 0x129c47e81810fae)) (q (w 0x1d8205bc9e302b2 0x23ea0fdc65d06ee 0x28f40cb41938326 0x67c0118f0103be) (w 0x7d452083650212 0x1b8c37e8a7705ca 0x388c1d987a50e12 0x22cc47a89e3195a)))) (q (q (q (w 0x70c05b85af11e2 0x226c14f800b11e6 0xa0447d86150326 0x2de024886911f2) (w 0x115c19c80d70bb1 0x1e7c38889e3165a 0xd945938705128e 0xa0405b85a10ec2)) (q (w 0x23c400588f311f2 0x226c02488690b5e 0x2de47d865d0326 0x35e3b082610bc5) (w 0x3e428f83231565 0xce46ab881708be 0x2dc32e8615170a 0x16bc47888fb027a))) (q (q (w 0x2de0c9889b053e 0xada0c9ce11102d 0x90a0cbc29f016e 0xa1c46841df8502) (w 0x226c18384c7196a 0x23ec05b88fd032e 0x12443485af11e2 0x2dc2b789e2816f)) (q (w 0x21a447d800b11e6 0xdb447d40b78092 0x21a20cbc0b711f2 0x278c22b804903be) (w 0x77e2d788f1032e 0x1d8462883790659 0x2cbc2d085830cba 0x15b405b88411946)))))) (q (q (q (q (q (w 0xa0447d800b11e6 0x65c22b804910d2 0x16bc47881df11fa 0x2e6417c404993c6) (w 0x150c126803e816f 0xd544544197836a 0x6fc3d941b5901e 0xafc0cf81a10bea)) (q (w 0xd5434041bf858a 0x90e0898bbc83bf 0x151202ec05d1a81 0x196a126c5910366) (w 0x2e6432a425b8bb6 0x70c7328910850f 0xd2428b42b78376 0x27e4515849e85cb))) (q (q (w 0x13e42d183b51286 0x147c4bf816c8637 0xed63338cfa8767 0x144428585991d25) (w 0x404b8b1312be 0x21d220cc82710ea 0x106620c886b096e 0x21d224fc0f3117d)) (q (w 0x305c29f44a7898a 0x9d613a88748a2f 0x2dd438d87c10401 0xaf453d810113de) (w 0x534437880b14c2 0xebc25387e910ce 0x21b443484c110ca 0x21d4000886b0016)))) (q (q (q (w 0x532000c4191626 0x3a4080420193b2 0x2c4c0a682bd0833 0x21bc43984b710d2) (w 0xaf6433880b10c2 0x2764558830b10bd 0x19bc434814d075e 0x1fa453082bd096e)) (q (w 0x202c4328867098a 0xaf643a800b10da 0x4ce24481330965 0xaf4000862109dd) (w 0xfec28a8c72894f 0x2c2df85d509da 0x16cc06b45438cba 0x21cc5c2858d065a))) (q (q (w 0x4413865d0a86 0x21a443b8615057a 0x21d443384a7029a 0x21cc1b28bf881af) (w 0x1c4c27a845706fe 0x117c2bd851f0a4a 0x202c43380f9068e 0x219415e886b01ae)) (q (w 0x9d206bc4a710ee 0x219c03080d707a2 0x628c800109de 0x9d624c840f1cdd) (w 0x87621983490439 0x35a15ecaff0581 0x6000886b000a 0xe12002c0dd0581))))) (q (q (q (q (w 0x3b449640b38166 0x332404b40d788fa 0x2c32e85d518e6 0x129e63d88ce88bf) (w 0x13be3db800b1d05 0x150e6db8e470fe9 0xb6c397855313f9 0x154e08988468a9b)) (q (w 0x162e1b483670a99 0x2f2a040c1810101 0x168e40088050692 0x363a1eac3d50001) (w 0xa8c0d081bf1606 0xafc16285f50542 0x11c07e41bf8ade 0x861f283dd0042))) (q (q (w 0x11e085810f0ce9 0xa8e4ce894d1275 0x1140d984dd1129 0xad442082a905fe) (w 0x3b4084868887bb 0xce419680d50682 0x330447c828107ba 0xf7642088e1056a)) (q (w 0x2aa1f2c5f70d29 0x15ec57140ab8cd2 0x16ce19c8d768b5f 0x1b6077806d17f9) (w 0x12422ddc0491c5d 0xabc67282fb0732 0x1d8416c8227102e 0x17a441d89f31a1a)))) (q (q (q (w 0xc640a184750212 0x1aec4f787d711a2 0x2ff437d807300f2 0x1fdc0058841058a) (w 0x16cc024866903d2 0x1782248c5bb1aee 0x1dfc0f881eb1916 0x132c2bd8bb507e2)) (q (w 0x14fc1cc853711c2 0x12440ce858d0a8a 0x2c47985b30b76 0x1243fb80ab0cd2) (w 0x210408c84ca8923 0x124624880ab0092 0x16ce03c86df187d 0x16ee42882cb1981))) (q (q (w 0x30ba0d7c1af0001 0x17ec30b81991756 0x19a419c8b8510a2 0x105a0ccc4910002) (w 0x5240b78ce5003e 0x42c1e886c713de 0x132c37d86b5021e 0xbbc4a0857b177e)) (q (w 0x238402487f701da 0x226c0558669102e 0x66424880011b16 0xfec20284ec8157) (w 0x7ec2d08ca28333 0x23cc2b682e308ae 0x23e400082810016 0x3c2435c41fb8156))))))) (q (q (q (q (q (q (w 0x2c242ae81490aa2 0xb8e140856d00f2 0x1e6c37e899d0325 0x15ec38941938f4a) (w 0x19744da83391796 0x16842cd828685df 0x64c17785830ba2 0x185432e81fb01e6)) (q (w 0x15b442089f3056a 0x23e4140800b11e6 0x402487f70156 0x39140df88d08327) (w 0x1c4c4fc89d50982 0x22cc47a8bcb0e22 0x1fdc079800b11e6 0x2ac47c8b7f0092))) (q (q (w 0x23840c988f10002 0x1241ee87f68327 0xf7a0c9c1930002 0x210447088170b5a) (w 0x64c44d80010cba 0x23641918c54837f 0x182a0fdc45700f2 0x64c32e804905b2)) (q (w 0x7ee14081fa850f 0x16641d082cb0a89 0x314c250831f03b6 0xbbe32e860b088a) (w 0xde46bf832d1a9d 0x7ec468865d05de 0x70c0df88f1050e 0x42b681931136)))) (q (q (q (w 0x1fdc00588f31082 0x64e05588f90092 0x85410f82d503b5 0x2c20e844518a6) (w 0x166c6e441bf8cba 0x6fc1b28d7f1b22 0x238444d829f0cba 0x1fdc42083d90322)) (q (w 0x19740c980ab0092 0xe642b486fa8157 0xdca0c8c5451282 0x64e1af81c9025e) (w 0x20a20e4c0f30d6d 0x116c71441db8a32 0xb5605588fa850f 0x2177c18113a5))) (q (q (w 0x654146420d841a 0x31245f043238206 0xdc6096837086f3 0x486090812b1191) (w 0x1f7c410834f1dd1 0x35dc2ca43d98302 0x101609584aa87bb 0x25344d387110875)) (q (w 0x105e3808707128e 0x20843bb834f1865 0x28406084490a4a 0x1076137827f0fbe) (w 0x10ee4df89890a3d 0x3243588deb0235 0x1e043b487270bee 0x46e0c7898909fa))))) (q (q (q (q (w 0x3874010856f1221 0x1e041cd80c90abe 0x10d44a6899d184a 0x33442968c050236) (w 0x1c6c4ce894d1462 0x10ec3bb876d0ede 0x10448c818f082e 0xda40de89628043)) (q (w 0x177c1a780c704e2 0x8946028259073a 0x25342968c351d2e 0x31e30783f7133a) (w 0x5f406082931afd 0x1c3c22487df0142 0x31c01040c98a4a 0x862df80411232))) (q (q (w 0x2d2063c41d0705 0x2843ef827f00ee 0x31c1b2817d013e 0x1c6c35080210896) (w 0x1f9c06487770eda 0x26cc024812b027a 0x241c4f1815902b6 0x101445388ed0972)) (q (w 0x1dc19f40218092 0xd8c00083d904fe 0x1c3c3bb871b0d42 0x8427187df08b2) (w 0x241c28a812b07ba 0x8602489e30972 0xa046cc8ca70705 0xd8c3cf800108a2)))) (q (q (q (w 0x14943bb87710e36 0x1884338892108ae 0x2932063c9070a2a 0x40be828106ca) (w 0x1e8a064c36f0142 0x168405a8d3f0d3e 0xd940be865b013e 0x42288077131a)) (q (w 0x34b204fc28508ae 0x3243ef809f05a2 0x185449084570256 0x145401080c70b2a) (w 0x12e448384bd13c6 0xa0c000409f8092 0xd8c518879f19da 0x1dbc3b883c70dc6))) (q (q (w 0x181429284b30eee 0x5640c082b30fbe 0x248422b812b013e 0x12f44f185150042) (w 0x8602484b9120e 0x2b22041c0830001 0x77c3b6409f8386 0x31e1048000816b)) (q (w 0x32609682d30665 0x46e2858511063d 0xdcc2c685171345 0x389441c412b872e) (w 0xcc3e087930002 0x2bac3a989ef056a 0xe9c25d877b0a92 0xe641c3873f0ece)))))) (q (q (q (q (q (w 0x2a3c3f38d1f0eea 0x14fc2c18373196a 0x305c1cb839110ae 0x126419c800482b3) (w 0x3482104c99d1656 0x25e2112c77502b2 0x5c1124259824e 0x61e3328186844b)) (q (w 0x31c2168c13909b9 0x2c60d431f8016 0xcfe33083de8667 0x10b21b1c56f1c05) (w 0x15cc57c436f8396 0xeae27c83aa8723 0x5321e3cb8d11d9 0x6840c543d787ae))) (q (q (w 0x8c611884428317 0x2187c30f0001 0xa44000428f851e 0x6a60d480008523) (w 0x20d3c1a70001 0xa540004305860a 0xa2e1458000852b 0x2047c08f0001)) (q (w 0x24c00040918122 0x22e04580008127 0x2044c0890001 0x6b40004085810a) (w 0xc0e1818000835b 0x21ecc5cb0001 0x74400041cf839e 0x74e0e9800083a3)))) (q (q (q (w 0x20ecc1d90001 0x6c400041ab8356 0x23604680008363 0x20eac1d50001) (w 0x81400040338066 0x80e1018000840b 0x78a000c2070001 0x7a40f041e383d2)) (q (w 0x7960f481e483c3 0xc520dcc1e90371 0x7a414c420783d2 0x7a60f482d88533) (w 0x1dd20fdc57103f5 0x6bc2a0412b8256 0x198c115837285b3 0x232429e8541048e))) (q (q (w 0xc561b98159072e 0x14f42a082470371 0xf760d08cf68373 0x32d2132c26503c1) (w 0x23241b983df861e 0x32d40dc822087ef 0x23241cb815906e6 0xe4c2b041b987ee)) (q (w 0xe5c1b985ab0512 0xe4e182860a8513 0x1eac3b38aeb0255 0xc2c3c943f78372) (w 0x6e43d583f718f6 0x13043b283730cde 0x56416c800b0f52 0x32d2202c3f7072e))))) (q (q (q (q (w 0x105e1b983f7056a 0x3354292840f0f61 0x1d4c3af87770a92 0x1a5441c80e301e2) (w 0x44c667847d0c66 0x1e4c65a8033081f 0xe1c20287ad082e 0x1eac1b9812b0e7e)) (q (w 0x2c3d483f70372 0xc52095c8c90ece 0x1dec1cb81591da2 0x6ac000412b8256) (w 0x14040bc41598522 0x754095416782ce 0xc561a784188373 0x200c48c88211dca))) (q (q (w 0x212474c867e870f 0xda45ad8ec8872f 0xfa61f484b287ef 0x4c42a283a10a1a) (w 0x125a202c5450746 0x9400f82bb0bee 0x2c48540238046 0xa2c11342bb9232)) (q (w 0x284468844178522 0xe1e4638386883b 0xbe2216c0a103c9 0x4aa21ac1d51dc2) (w 0x31b221dc123023a 0x110e2b580790502 0x320402683670315 0x251c5b782e11a5e)))) (q (q (q (w 0x70c14f86f30df2 0x2a240f282f28317 0x1f0c7628be088a3 0x124637986fd13f2) (w 0x2f842d085f5163d 0x70c4a389f91cd2 0xf0c0ec8566892f 0xde61bc8b268787)) (q (w 0xb1a255c1050689 0x31aa0d6c105035a 0x280c06344dd8502 0x35f40d884e3841a) (w 0x2c0a781250246 0x73c113414f861e 0x22545cc82af05f2 0x1406148820c89fb))) (q (q (w 0x266c4cc82b10371 0xb642128bc88373 0x86430181cd0a7e 0xc3c04185010022) (w 0xe644f88440839b 0x90411185451dbe 0x734187820d047a 0x36400581e70106)) (q (w 0x238c23e814d0936 0x73644e8215029e 0x3f210cc2910409 0x135463283490056) (w 0x16946f48e97186a 0x34d41438e1709f6 0x1e8c10b8aab1d52 0x2b144ce894d1286))))))))) (q (q (q (q (q (q (q (q (w 0x116c1f1872d0e56 0x1eb43ec80c5050a 0x22dc0318083011e 0x11f41d7813d1202) (w 0x2c47f88d30ad6 0x241406388e3029a 0x6e444e81cd0432 0xfb2062c14f061e)) (q (w 0x11f41e540fd839e 0x88c0a98174839b 0x15c11382ab051a 0xc8c3d6417583a2) (w 0x22746bf81cd02ea 0x238c187884501fa 0x31a0bac0c5029e 0xc3c191812b0106))) (q (q (w 0x734471421782ea 0x2dc44e4217842e 0x21140628175042e 0x2e6205bc14f061e) (w 0x211444e82f90356 0x238c0e681ae818b 0x6ac07e4175816e 0x2dc0ba889d018a)) (q (w 0x2de0a7830f108a 0x1ccc6f340c58362 0x14fc1cc845b0a6e 0xa3c12081610fb2) (w 0xebc063820d0376 0x23fc28089050ad6 0x3f4063414f8016 0x234c1878845029e)))) (q (q (q (w 0x138c06280b70116 0x2dc004808b018a 0x2de263830f0016 0x25342f685371425) (w 0x37ac0ce870106f2 0x110448f8a5d147a 0x5341a4829f0386 0x2aac21b8e68818b)) (q (w 0x251c4a189f91902 0x31414f86f30316 0x363408a87910cfe 0xa7c43185071372) (w 0xebc2b78901116e 0x31623e800b11fe 0x155c64885ed1585 0x25345b7875d009a))) (q (q (w 0x15bc3808705133a 0x84c2e740fd8386 0x19fc36780fd05c2 0x53423e81c3075e) (w 0x2ab207ec507022a 0x32420a7c39d00e2 0x26744a6804d1586 0x1e143bf86cf0dc6)) (q (w 0x17d41538be10cfe 0x53423e80fd0be2 0xebc0e18281029e 0x17d469140fd8ade) (w 0x32d448280fd06de 0x238c23e80c50442 0x234c2b78901116e 0x2c47f80b7098e))))) (q (q (q (q (w 0x4a408f812a818b 0x25841a7898681fb 0xc041b280dd1032 0xa041c680fd055a) (w 0x32d4482814d016e 0xdc062889d060e 0x242201bc8e3029a 0x6bc1b540b781b2)) (q (w 0xde01b8906818b 0x1614481827307f1 0x37ac48640d997be 0x81207ec2791852) (w 0x246a094c2f304c2 0x53e08883b71522 0x5d600680130449 0x8320e6c5ab0785))) (q (q (w 0x7440298227034e 0x85e0e988ba8427 0x3c00a80190255 0x5627584e9001f) (w 0x14f468f818d0079 0x256419585fb082e 0x163431081751382 0x5600a826a8033)) (q (w 0xf62c882910bd5 0x38fa0bac1af0a89 0x6362d585d71552 0x10b2109c2130409) (w 0x6ac29f4219814a 0x91c10642258b36 0x40c18042418482 0xddc780411f823e)))) (q (q (q (w 0xdc47842478a2a 0x14541bb8094806f 0x8b61168e0e812b 0x96a014c0290b6d) (w 0x9342fd822b1afe 0x96e28a82d902ea 0x327a135c6050581 0x327c5ef42738be6)) (q (w 0xab62c9800e850f 0xed416cc4a1001d 0x4c09542e18cce 0x2942006c017001a) (w 0x3762009c3650b2e 0x19c404a40178b22 0x69e0d3850085f3 0x14fc1cc86030579))) (q (q (w 0x12ca15ec5830a8a 0xf0409b8ba704d6 0xbc41308202826f 0x31c02f84e284d7) (w 0xbc6287800e80bf 0x136201bc0370ff1 0x29d4144830f8362 0x8940078227090e)) (q (w 0x74c0ec853b14e2 0x265c680436b934a 0xde631b82c686df 0xdae29d8cf106d5) (w 0x30042128d37058d 0x14ec0d7853f0a82 0x89c155828c876f 0x6c0d782171802)))))) (q (q (q (q (q (w 0x88a1e0c00d0a76 0xe6415143c38556 0x2e414442a38b06 0x136410b8cf1044e) (w 0x14ec00d81af1c4e 0x198400a40b9839a 0x3cac6e540158a06 0x2ba0e6c21506ea)) (q (w 0x16d40be863b0432 0x2be1bb8139048e 0x196c17d826903c9 0x30e42e8405d80ba) (w 0x196c2d087871a7e 0xe0c1a58365009e 0x273468e42158502 0x1844427421986e6))) (q (q (w 0x3410c84d0848f 0xbee1a98c008513 0xa221b9c2ab15e9 0x390470643cb8c0a) (w 0x357a1f6c58b07c7 0x3064023813f0d96 0x82c1788d28827f 0x109632f8c0a85e3)) (q (w 0x10b66ac84151d35 0x358a096c12d0ab1 0x38ac316404f809e 0x105221bc94d1656) (w 0x2e84595862d0056 0x112c0e3402b929a 0x399470e8264838f 0x105614f891e84cb)))) (q (q (q (w 0x1cbc33f884911ed 0x142c199448785b6 0x2fc2c7800f0c36 0x2fe2d58bad04ca) (w 0x3a199c0fd14d9 0x16ac3338c4d109a 0x1d603a8a1489a3 0x16e6fc805b0965)) (q (w 0xcbe1f5832f0799 0x6c604681b10419 0xfae4988c5f092d 0xc0e18283031005) (w 0x125e45384bb112d 0x136638d86fd11d1 0xb141cc819d04f5 0x9ee4ea80f313f6))) (q (q (w 0x13a63fd856b0fe5 0xab2275c58d0bc9 0x2fd44af80970a16 0x13fc20e42ad801a) (w 0x43c079829f0392 0x15120e4c29f0392 0xa442c881ab0296 0x17f402d863a8297)) (q (w 0x4e412e86571d56 0x1076331800b06ee 0x107215cc2b90eed 0x32d420ec1e90a2a) (w 0x2be28a80ae89f7 0x1196232846f001d 0x1a9a237c4b711c5 0x11fc62044ff801a))))) (q (q (q (q (w 0x1bc5db45018902 0x282c66c450b873a 0x1ad401186928a1f 0x3ac1a3857b0392) (w 0x42c037833a8393 0x24f426c814907ce 0x1ddc35e871b08ae 0x32c786406f956e)) (q (w 0x24f40a482550642 0xdfc06f816d070a 0x1492065c34701d6 0x1c643bb851f043a) (w 0x1ad435d86bd129a 0x1bf426c87b281bf 0x1d4c12a80430046 0xdfc1c28e0b0292))) (q (q (w 0x1c4c35a843304ea 0x28b42bd851f0a4a 0xd1c463891911da 0x241c401882101d6) (w 0x8761a3873a8047 0x167a13ac6411041 0x5860d8854502c2 0x2e620d8c00d044d)) (q (w 0x341964227801a 0xcee0068bba865b 0xe521f3c00d175d 0x3418b4395801a) (w 0x13660068e94862f 0xffa19fc00d067d 0x3408c43ff801a 0x5de00681768233)))) (q (q (q (w 0x35fa288c00d0bd1 0x341304517801a 0x14de0068f1884c3 0x8aa29ec00d1c7d) (w 0x3404b422b801a 0x117e006845e812f 0x3222a8c00d18c1 0x3413540c9801a)) (q (w 0x105e006841684d7 0x96a109c00d0425 0x340c6425b801a 0x4a60068128831b) (w 0xdaa27ec00d09f9 0x3405c436b801a 0x5600680148173 0x8620e6c00d0399))) (q (q (w 0x341ad4219801a 0xd6e32088ec801b 0x1bec08789ef0a59 0x23b4217857d0d6e) (w 0x8c48c829f002a 0x20841a3880301d6 0x14c414780c0885f 0x13fc2238227087a)) (q (w 0x140c4168d97002a 0x1ad40a4806317c6 0x10bc45388ed0af6 0x200c07588dd0046) (w 0xc9200ac821068e 0x283420380990006 0x1a6c36086cd174a 0x9dc19089fd163a))))))) (q (q (q (q (q (q (w 0x5bc6b28a2f06fe 0x2094363871302da 0x5449282510d02 0x200c07589211232) (w 0x23b2001c821068e 0xa543ef401595d6 0x1ad4231849f0bd6 0x23b400c827b198e)) (q (w 0x200c011866d0b1a 0x2492001c00311ba 0xd1c4018003002a 0x15ec35a40039042) (w 0x3ac1a388ed0a96 0x12d440180031042 0x2de40b540038046 0x149451688ec802b))) (q (q (w 0x24844838457068e 0xa00cc82111ba 0xc25c8019097a 0x155c1d68a3a8033) (w 0xe741cd85f30096 0x1bec4f78499153a 0x15ec26787010efe 0x8aa011c0f9053e)) (q (w 0x1634025c5450356 0x27bc24c83990cbe 0x23b407c857d0df6 0x118204cc0191042) (w 0x15bc01140c1853e 0x23b406080990386 0x20841a388dd1232 0x26625c89068047)))) (q (q (q (w 0x229a011c0231221 0x8e00c8023084a 0x23b401186411249 0xdbc00c40239042) (w 0xd6c49240198046 0xc25e88210032 0x3a740cf84368007 0x8e3cf82828033)) (q (w 0x30637e86c90195 0x1262065caeb11bd 0x28ac249427795aa 0x1ad4359899d13f2) (w 0x9ee5da814907a6 0x2d4424985011825 0x9dc35a86b9133a 0x2bac484427780f2))) (q (q (w 0xc1403788988507 0x23ac30588e7115e 0x77c40a406f8cba 0x1bc4778ab70eda) (w 0x68c5a6406f91d6 0xe5c11685f70d9e 0x26742bd879f0926 0x1dc403483db0dfa)) (q (w 0xe241ce87770eda 0x115c4f68ab716aa 0x8b628a845e8347 0xd6e0018325896e) (w 0x5c400181a300dd 0x368a037cdb706b6 0x11fc3f68c9f1902 0x124c18185f70be6))))) (q (q (q (q (w 0x1c244ce89f90c16 0x1ddc3b6876b0e36 0x19744f685250736 0x2c3fd87fd031e) (w 0x68e40084570006 0x14943b683491741 0x200422b81a3100a 0x126c0378d570a86)) (q (w 0x724409406f8006 0x68e46d88d71156 0x19740d18c0b092d 0x1bc3f98003119e) (w 0x1bc3f988cf0196 0x238c192828280df 0xc25b806f0ff2 0xb8c14082b880df))) (q (q (w 0x239447581a3956e 0x21c448741c980f2 0x37dc13d82768573 0x46c51c83eb0b42) (w 0x124c19c847b0852 0x1acc4ce857b128e 0x185424d81490d6a 0x46e07980790cba)) (q (w 0x1e40e480f30572 0x15ea0e4c00b1316 0x2cbc3b6858305fa 0x9ee14084570a4a) (w 0x168438d89cf0ec1 0xbf62928ca30eee 0x20046ab854304f5 0x2c4c5849b0392)))) (q (q (q (w 0x9dc1e98be08393 0x17cc1898915114a 0x1acc4ce89f90926 0x1e40a48bb50d6a) (w 0x1e40d188e484f7 0x3cc17182b88347 0x68e0b880790346 0x115c0d18a270b45)) (q (w 0x2c4c581c902e2 0x236c10e881282e3 0x5c60b887f3119e 0x238c47f811b0505) (w 0x262c0b887f911a6 0xc00584b700de 0x3a74014837e80df 0x1ddc3b6871b0d02))) (q (q (w 0xa61a488250a4a 0x3a6a06fc0df0291 0x1f0c6408c9f1bd2 0x1bf42f687010efe) (w 0xa7c220850f0d02 0xd1c2d7411b8692 0x245c44c417181e6 0x1bc25f80028347)) (q (w 0x726005881a80df 0x1be00184bb00dd 0x83210ec4890729 0x642141c2050772) (w 0x52c2c881ab0672 0x22a20c8c22b01e6 0x233a15cc8991e26 0x241e640cb8196)))))) (q (q (q (q (q (w 0x13b41d3810913b6 0xd9420d85451296 0x8ac5eb82910356 0xc0e44c858d17ea) (w 0x564300805b12d9 0x8ac28a8bd7044a 0x1ad40a4806317ea 0xce42a183030af6)) (q (w 0x198c00582ad10a2 0x16e65a83050a32 0x8964728aeb1225 0xce422489b1105d) (w 0xa7c114814b007a 0xa7c11289df0456 0x1cbc02d80cb0572 0x198c0058cb5060a))) (q (q (w 0x16e001806f09f6 0x198c18281911139 0x107425b88e3196a 0xc037805b196a) (w 0x12641cc804a80b7 0x150c15f86fb13de 0x198c428858d0672 0xc143f6829f0fea)) (q (w 0x504402404b996a 0x16c27d87f50096 0xc25d806f0006 0x50a001c003097e) (w 0x1a46d9804b847e 0x19446b987bb07f2 0x36cc122405b875e 0x13e46e283f9181a)))) (q (q (q (w 0x2712037c3af0ca2 0x1ffa065c31b089a 0x1adc4f586890542 0x52e34783848283) (w 0x6840cf89f919cd 0x184c5fe86b30bea 0x3ac2b7807909ca 0x3ac06f419186aa)) (q (w 0x2cc209874281bf 0x269c389816f0a4a 0x37c12886810d8e 0x3ac1a384f709f2) (w 0x2ce38d80b2844b 0x8fe5c584e115e5 0x115c28d855b0a39 0xa8604389b6848b))) (q (q (w 0x2040be828f0a2d 0xa2040c1810142 0x5a40d842ad88ae 0x5f40bc87b7014a) (w 0xba15cc18105de 0x2e940b7402f88ce 0x2c7407a86cd058a 0xda41b3827d0cfe)) (q (w 0xdfc1c286a5063a 0x1bf436489431a22 0x148c3bb876b0e36 0x34ea07ac34708ae) (w 0x1fbc3c7819f009a 0x269c71189bf0dca 0x52c4a38a490f3e 0x1c5438b87190806))))) (q (q (q (q (w 0x2f2c14085710e22 0x2a5a0cfc34708ae 0x2924011427d8abe 0x8e38a87171462) (w 0x271c6f586111441 0x10b459542ef8dce 0x8d407d8349129a 0x23b413a814c8607)) (q (w 0x151213ac00311f6 0x6ac2c881e713ae 0x106c00b415982b2 0x15bc1d7809e802f) (w 0x30e11e80c2813f 0x1414231818d19e9 0x6ae1aa8a56831b 0x3020f3c1131515))) (q (q (w 0x14943bb871b0d7a 0xc4e00184ca8183 0x37a42c28231095d 0x6ac55284f90c22) (w 0x338c08985808463 0x252c1b281be8637 0x6fe21080eb0226 0x250c4fc8a310f41)) (q (w 0x1dac3b78281050a 0x168418d85251946 0x15ac1d7845716a6 0x1ff41b180f4850b) (w 0x29bc29181130ed6 0x1cbc0df828509ea 0x3043f641bf88ae 0x1cbc22b81bf1142)))) (q (q (q (w 0xa160f388a4837f 0x2c0df890f1002 0x6fe00182750156 0x9d4001800b0a25) (w 0xc7632e8e388637 0x1a5c4a8828100f5 0x1a0c33a836518f2 0x25ac2d080250ec2)) (q (w 0x10046f38483090a 0x27e4518879f124e 0x10c38d86fd1286 0x1ddc3b5876f0ee2) (w 0x251453780cb146e 0x15ac1a3831d0a46 0x2ac22b831b075e 0x6fc00182750cba))) (q (q (w 0x9d4055806111d6 0xc06a40258006 0x2ac03088cf004a 0xc7a012c2750006) (w 0x185432e80970332 0x230447380f48087 0x1841a3804309ea 0x2ac012813d031e)) (q (w 0xc53e82750006 0xc055806111d6 0x9448b80d504ea 0x9d400180ab00c2) (w 0x2ac030802512e6 0x23fa012c2750006 0x1eba021c00b03ce 0x9d400180ab004a)))))))) (q (q (q (q (q (q (w 0x115c05a8524804b 0x12471788fd00f7 0xab204bc00311f2 0x2c4858913054a) (w 0x15e415640b588ae 0xc2e984570356 0x13dc27c819e81eb 0x3d414088c10aee)) (q (w 0x2c05a856b068e 0x9404b872f04ea 0x2d6001829f167a 0x15ac12284f70461) (w 0x227c45481b508ae 0x25c05a88a1114a 0x9413a800b0e5e 0x244c075807a816b))) (q (q (w 0x30203dc00b0ff6 0x1a1c22b88cb123a 0x30622b80eb068e 0x27e43cf82530aa9) (w 0x1dc427c8bdf109e 0x18442c385850ed6 0x2a9429282450bda 0x20141aa81ab0ca2)) (q (w 0xebc2b580c1031e 0x1ba03dc45700f6 0x434088876d137e 0x230c545827d03be) (w 0x243c0018b89122a 0x200407582750016 0x25c13a807b1246 0x279c0d1407b804a)))) (q (q (q (w 0x1ec012809708ae 0x30613a80b505b6 0xac432d81cd1d81 0xddc09285ff055e) (w 0x9f407ac4f514ca 0x30448789231712 0x2d404b807b060e 0x9413a800b0006)) (q (w 0x115c40e802880f7 0x2c40d8c7b0053 0x740658da4812f 0x43408881b900de) (w 0x253c182805b0212 0x204432883490e6a 0x15ac1d78457103a 0x25c407800b1036))) (q (q (w 0x207c13a8003102e 0xa4411405b9046 0x13e41b480d88053 0x52c3468115022e) (w 0x70c28388c10316 0x204432880290502 0x15ac1d78457103a 0x208c1a4800b1036)) (q (w 0x2c07a4029853e 0x203c122806f860e 0x16c3f183490052 0x205c40f881b1046) (w 0x9d4005800300f6 0x39743f94029804a 0x3b2c4b9405b91a2 0xc02d829f11a2))))) (q (q (q (q (w 0xa401288df1026 0x1db43e181d680b7 0x13e40ef80e90e26 0x236c46b88ab09ee) (w 0x9c003407b81d6 0x1b2435f82c302de 0x43408881630dfa 0xecc3bb85f10c22)) (q (w 0x147c12b8b83194a 0x22ac3f980eb00f6 0x1e1aa800311a2 0x1c0378c9912e5) (w 0x237c409805b112e 0x1e01282750052 0xa3c0d480890419 0xefc18284fd0372))) (q (q (w 0x2a2c53f81090fb2 0x23fc2b583af01d6 0x22741aa89050016 0x206401281450086) (w 0xc01b88d311e2 0xc62003c00704ea 0x1243fb83d10bce 0xc05588fd06aa)) (q (w 0x1b2012c00704ea 0x1d4445440298342 0x16e1e889748087 0x2f6444c406d829a) (w 0x1c036814d068e 0x43411d406d804a 0x23ba037cbe50222 0x270a03dc30513e6)))) (q (q (q (w 0x2f34037838b071e 0xb140a481eb03e2 0x2754198879f134e 0x1c5438b871913f2) (w 0x2f2c34487110e26 0xd1c01480eb0502 0xa40a688ea8053 0x9d40a6807b0016)) (q (w 0x1c036814d00b6 0x8cc34e4029804a 0x11742298bc3004e 0x279c13381c10dee) (w 0x1ba013c35501f2 0x22940a0816f003e 0x37c3b686c71142 0x3ac0ef82511cba))) (q (q (w 0x2282036c72f06aa 0x16c23e80271e3a 0x9b4452406f8e5e 0x1c036800300de) (w 0x1c2a036c0250052 0x954117832111ce 0x1b1c517816f02da 0x77c12880550e26)) (q (w 0xb6c1aa80eb15d6 0x27bc3e08e2c80ab 0x177407c8961004e 0x9d402a8297031e) (w 0x1b40148025000e 0x9e1768814804b 0x9d401384c70fc5 0x940018817000e)))))) (q (q (q (q (w 0x9600180b6800f 0x2064012864111c5 0x1243fb4007800e 0x226c08d8144804b) (w 0xc05588f311a2 0x3ac28c82750016 0x90c44c40278e5e 0x9c07583470402)) (q (w 0xa1446d4027800e 0xc013890f11f2 0x2382013c2750016 0xc05581450c82) (w 0xe4a014c2750a32 0xefc46740558cd6 0x14640a2814d00aa 0xa413a80eb068e))) (q (q (w 0x9d41828b948053 0xa6075802905ca 0xa447c820111d5 0x9e0038003004e) (w 0x804014c4c50fe9 0x9c012800704ea 0x130413a40278006 0x512013c027000e)) (q (w 0x9d4001851901aa 0x205202ac027000e 0x15413a83fd15d6 0x23f2003c027000e) (w 0x37434440278156 0x21409540558672 0x36cc6a8406d811a 0x154c4ef8d730dea)))) (q (q (q (w 0x28d2037c29f0226 0x7fc0cb407b889e 0x6e4097812a810b 0x2c8a044c1b9026a) (w 0x2e2c51e80fd00fa 0x1c4c38086db0d32 0x70c181867f0cee 0xd2423e829f1a46)) (q (w 0x1f607d80e715d6 0x238204bc1a30fe9 0x1a2c01340ab8006 0x2ae05582750006) (w 0x17ec27884231dcd 0x19bc23b8065154e 0x2de089894a816b 0x20a2060cdff12b1))) (q (q (w 0x2fe2065c13d0006 0x1af41b287770e9a 0x44c0038143016e 0x23bc4718db70156) (w 0x3560e48274816f 0x13d427c80b107cd 0x1d7c059807e8163 0x24fc03786f50396)) (q (w 0x1ec40588ac1094a 0x974250800f081a 0x3bc070836506d2 0x12c63e8633199e) (w 0xd2447288e711c6 0x44c3978007016e 0x226413a800b0156 0x97))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,792724804889280552),(1,1761333),(2,846774597486805013),(3,1966133),(5,2040039),(6,139104395911220),(7,14631420108),(9,8377269059614168739799780869791799),(10,1071961177402335378),(11,77380144686796489293594756),(12,1032552009625782548839692410921),(13,132506654711860),(16,74960337481010839531733044),(17,11843318659258928930833),(18,14362001432),(19,136903559970902),(20,136904297840664),(21,126035128885293411193028652),(23,72845418502659016081277073),(24,83023128240212),(25,136901613223976),(27,123159664394264),(28,1842040974185308206),(30,1153054009718054952),(33,1121506820348674102),(34,1121499673590276148),(35,14351864157159685283844),(36,14362550358),(37,77379517416382604287213593),(38,10920981455022487576612),(39,32038858757267530294009860),(40,855785096552194183),(42,851262246410723350),(44,139104932667416),(45,13489569816),(46,5071171920433714529451068477325353),(47,69520577260744911948415016),(48,16979255381),(50,17181663415),(54,110510717607976),(58,18610672720312785016853357644136726537),(61,3837359658831538864136),(62,1393949039022904774544184587845155273998409749),(64,4868332969116763127485114224795688),(65,84121834545192),(66,68312352516479326662754437),(68,101167351758888),(69,84121834528808),(70,110510113595432),(71,84122371432488),(72,110510650499112),(73,110511187370024),(74,140753596244151),(75,136894835245080),(76,136353871503456),(78,94569006997636),(79,255041945181172799619887079432),(81,539804728798110070748749037703),(85,704565),(86,8523413693230765957263),(87,8855473101504662208553),(90,9298280541963081408657),(92,1085494517278605352),(95,623994626103868126536992718889),(96,1153060609002799268),(97,62871116268431285492482184),(98,828762946682650664),(99,828753601908244520),(100,968374536742576180),(101,123150201692185),(102,15827689254199222312985),(103,124824616366432827151122451),(106,6845538332),(107,391859900516638745),(109,14363025563),(127,25388807397082652290990086),(128,1945623764205535252),(129,84122639949876),(130,84122639835188),(140,139104395796532),(143,828762947018973236),(144,1117010915356762244),(148,57128534202866953104949288),(149,9798992004),(150,968378385771470900),(152,136353871487108),(153,999917328065290387),(155,549710364621951012904692146228),(157,1080982120351064196),(159,49183545378065376905500901325257498645),(162,138555176222816),(163,563012082338471996),(166,8322211925),(167,31133049957863237821300743),(170,999895335282360465),(172,4888630228560720164824114191728680),(176,5111761493001711203637071094784040),(179,8302021225952035651731),(184,382835107330990088),(186,129755525840936),(187,72846082598943822647009416),(195,136905305628891),(198,1153054011261984975),(199,548888),(200,170158797820682331447498050533197378428945),(201,9187559517083812266036),(202,12013690932),(203,8338811121961370976389),(205,118209782366374),(209,136899466002486),(210,1315079681447600132),(211,8892159400976323084328),(214,6936804518167793008680),(215,11073388584),(216,12483674284),(217,11611185204),(219,11074052148),(224,4612068857383009550348),(227,1032474032877278137742098857990),(231,100617059360808),(232,96218475716648),(233,127005338427432),(234,100616522227752),(235,7708187255893969360900892949757981),(236,127004801294376),(237,117657945514057),(238,4169401032363879858193),(239,1878069767647240212),(240,819750800901324841),(241,1035927981531652137),(242,1035923583015108649),(244,833265996822650921),(246,136896379011144),(247,4612068850786745163801),(249,8264573738420567203865),(253,5132066158019170137892140297273369),(254,1121519466946756632),(257,6789194543930004275240),(258,828759099600830504),(259,1116994424628510761),(260,126037084474374396133802036),(261,932349587208978577),(262,828759099466383400),(263,309519165886895821523389964313),(264,17614096571487847502513097820594167829),(265,56221839806623085169639464),(266,500948818298604898624233738903743625502749),(267,1085494518957334568),(268,72543740499635859618939012),(269,1153054009718055057),(270,118211661054084),(272,136901614051380),(273,846777896962129972),(274,170159794802585827623804659338196069621785),(275,12819292332),(277,140753663353004),(278,1139547611030356183),(282,68725181423636),(283,1121528262100385878),(287,270238519308501009),(288,1067454278367510568),(291,2535605767862373051758914044444716),(294,132504305901620),(295,7707625166437311091212177925062700),(299,563003286044237884),(300,118211594469529),(301,1085485720850038824),(302,136905372590270),(304,12819341489),(306,1085494516608581673),(309,472950223541218124266982146088),(313,13208377720164351336521),(314,2031669),(315,46691283544885818260332155916989440020),(317,39880531529618002381396740491316502548),(318,4612122919274128392221),(321,69520023849412203543560232),(323,487305120910400206264725352912827751809070),(324,5030631860632508468848209530339460),(325,132503030849576),(326,828760198978109492),(328,132503030833192),(330,132503030603816),(331,1121528262100385816),(332,1080961229026328617),(336,1116976830026489993),(337,1878131349962858581),(340,12282388532),(341,12550823988),(345,846777896961998900),(346,136901614297140),(347,1117025202430353447),(348,614085362395664588840128135313),(349,876646),(350,12544632737019709792308),(352,846774597487591476),(355,846777896022474804),(356,98417364869172),(357,103916265316404),(358,101715899752500),(359,140754267521231),(360,100615448461398),(361,101717107744820),(362,16980295766),(363,139100906020916),(364,140751314452670),(366,139100905906228),(368,132506252312766),(369,34155954870281757134102548),(371,1153048513301045438),(372,2109625640725028670359478737354774),(373,16980574422),(374,47834460495897),(375,20771337592410081520240225495181262877),(376,633897843190418939070270062737),(380,9298276037813631377591),(381,7379544407379843129396),(382,77380587016801503222038576),(383,846777897297674292),(384,828762946817654836),(388,1121513967308374102),(389,140754199961652),(390,12282175540),(391,127007082979368),(392,9445872477611964604468),(393,123158725328949),(394,309519165886841767879548018708),(395,981902929958609095),(396,136894969708616),(399,9445859002551438655694),(401,828752501658509364),(406,139100905914420),(407,69521425910061392343842976),(409,1000352277245615169952415031334),(410,124259176767643),(413,140752387948716),(414,14906410425567597223965),(415,16980385844),(416,828762948495392820),(417,1711436585125765149),(418,828760197904244788),(421,175924880678941),(422,8265028606930733703176),(424,51177427936563469212387985891740778502),(425,1022420481855488052),(427,1711436585461194781),(428,1022418281489924148),(430,1139542110049198132),(431,1121500773101920308),(433,124825391327875845084078121),(437,1139537713747796008),(438,136905372147764),(440,968374536943902772),(441,1017933926738911284),(444,77682819030195499271618612),(451,1116976278861127765),(454,100615582687284),(456,33853944744784538091667500),(457,140754199961640),(463,1459208065542299652),(469,3837359664329499680776),(472,824250001542791220),(474,132506252337342),(475,76171182113318496025083944),(478,26297272851903727293145113),(479,4169292956419257212948),(480,8892371085005437698088),(481,846779546632224820),(482,8892330547110898663476),(483,186933620940882),(484,1035945575865450695),(485,5030631860632508468831167100108932),(487,1035945575865442438),(490,103366374359080),(491,255044968012293737145826770982),(492,101717106917416),(494,487301963811353665401371977905545115148325),(495,136905372147752),(497,841888691062015682925641932805),(498,382834007550902292),(500,8191322758109136986262),(502,3791529595687020850422599730845046105857925138),(507,1012660644244325817838045700104),(508,15053020595190753755202),(511,139104932839476),(513,563003285104361501),(514,9150648028283591532708),(516,1116993323170693172),(517,124258303909940),(519,20771337624602265345217226193586429977),(522,11363757329598632009769),(523,132503634845736),(524,2535581006945007762486300067962900),(525,1153054009516753060),(527,16912449632),(531,139104932519988),(536,16710942804),(538,74960411407617964272287784),(541,10268893316),(543,9224335917139552092294),(545,34155954762189319702913049),(546,140754468593854),(552,5111736729969242351478857626861609),(559,9335174029560677908695),(562,123709689569425),(565,923348437818286216),(566,27381252195),(567,136903626850388),(571,140754267414711),(572,1017911383931650100),(579,122414069795498687861932036),(581,132506319167540),(582,1139508573870653492),(584,765084727047614643629508190249),(586,6936804515419081547828),(590,15503646772),(592,17181663422),(593,950360687451996212),(595,60450091401869993663864857),(596,62128917020689),(597,828760198239789108),(598,562996686692442132),(614,835668),(616,132506655137998),(618,1531276106215890964),(620,1153058959735373996),(621,6789203543431737425944),(622,4169428065508529610774),(623,37783101155903134801010710),(625,69520023849405603923410984),(627,1013430877135978650),(628,8486403077402335715352),(629,1139543212849496240),(631,119860593524838),(633,119859452272786),(638,828762948294066216),(643,31133049917338539434254358),(645,382846102447267845),(646,136354408882380),(648,1153054009718202557),(651,1564844),(654,34155954870293305093668937),(656,34155733401252737667211269),(659,138001058529332),(660,257522661221276443965124845590),(661,1080947480969519125),(662,102762605759835960454053894),(667,7342632904285098229892),(668,882806693041438772),(670,1130534363857297580),(676,186922815889476),(677,10331293683938851233812),(678,3300654586387551407578436753094382396029157380),(679,140752388022395),(680,140753663287468),(687,563003286044172317),(689,8377402720568368475406257415856166),(690,131951596797973),(701,1878047777884643348),(703,53332622671920),(708,1639371844329504812),(719,1135039063399170220),(723,1648379043718479918),(724,14362132566),(729,31132533327431984753090580),(733,9335174030108822642740),(734,1080995317645164718),(743,421967749342211455522458759613479662010372),(745,16913186940),(750,136901479268376),(791,137455665422519),(794,279245718563242001),(796,103064763508823717417771046),(808,53332421566534),(828,1265541735216627734),(829,1261038134985170951),(830,1751958533056086060),(831,1823994134176776196),(833,1842008532686258180),(836,270242367599198228),(838,562984041973194790),(842,382851049981132820),(862,3547417),(865,3416349),(866,16912449560),(872,3350821),(878,13023869716791220813832),(881,3547433),(887,1842030525603495980),(894,3547445),(900,3547447),(901,3910993502292410744876),(903,193520556646417),(909,3547457),(910,3136275292689568866329),(916,1121496369216421942),(919,1491011),(920,34155954825252360547803204),(924,1896082519909613618),(926,193521630584849),(938,2810153),(945,12618036865013211799574),(953,89464679944432381115809817),(986,684615868541739032),(996,5608193049459698343960),(1006,137454927200439),(1016,1116993323170717828),(1042,8389533741),(1049,8892344075504718184593),(1063,279808000370424893023302664236),(1073,25692699261630871540932613),(1086,136902687326292),(1112,391859898771775510),(1132,31434764813864688064708633),(1172,12618036870511105556559),(1182,436893145997950996),(1187,3383607),(1190,3416445),(1200,186922815889428),(1202,84122774044756),(1203,9482747909024709877833),(1208,130300450308180),(1210,5637734424),(1211,10268442696),(1214,6443040792),(1220,32040039506532928642973762),(1221,1080990367828746281),(1224,129755862302857),(1228,101167352037526),(1229,101167352135830),(1230,3416405),(1231,1589817402269605913),(1235,3514721),(1241,101715093651496),(1244,26297162171439285639913479),(1245,1860020734655873062),(1247,193520556679241),(1261,120410953269398),(1264,13490135126),(1270,436895898468384788),(1271,3514709),(1273,16980582584),(1276,3383655),(1292,1121498017678393368),(1295,563012083076530217),(1296,68727664525341),(1299,21542740048),(1303,175930249445405),(1305,3837359660480806289416),(1311,27918082142),(1320,1022571721747150195295640870967),(1321,229256563998780),(1323,563017030140821564),(1326,1387141674270367780),(1341,1531271707766267929),(1342,139102583701558),(1348,16912982191),(1349,31133049917337438513209366),(1350,27649646686),(1357,139102583455768),(1362,563009333559427132),(1364,1153054011731607725),(1367,122113314174698170788184105),(1371,193521630584905),(1379,115154243070420634778779670),(1385,27918999649),(1391,139104932995279),(1398,423386199433068564),(1406,819738700769837077),(1410,900799093062967305),(1415,208923115102330),(1419,140754267414718),(1421,1116976276310761527),(1422,1783483730447679532),(1426,255041945365640247503338283028),(1429,1878069769795043388),(1430,1441214007326769193),(1431,4169450606599229538352),(1434,141303955292272),(1435,132504910110884),(1442,9445818456958035165359),(1444,3800421139085892173844),(1447,122406174444905658178486278),(1449,139104932970718),(1450,436893145997934600),(1457,2287643984011888607240),(1459,124257968619629),(1460,32039854998555396451901444),(1463,3481897),(1464,31433842382079911780335624),(1467,136354543165644),(1468,15973703870),(1470,138550679412790),(1476,8855401035659521876039),(1482,16711950520),(1488,1878069769794977812),(1491,10201768071),(1493,132506319429833),(1494,132506655056079),(1498,382843353399721992),(1499,382843353668198408),(1500,138004548583588),(1505,123314603042287727034376258),(1507,1072087508416986776079123554312),(1509,175929444237353),(1513,1396163717401862163),(1517,8191210140627239051399),(1519,309519165997544756919495245870),(1520,108202698242201285109932073),(1522,193521630584909),(1523,1261048030589820950),(1525,25502392427),(1528,208915598368797),(1531,140754468716727),(1532,139104395968702),(1536,124258237055125),(1538,25502392379),(1539,1261054627659587589),(1543,132506655056073),(1544,21476384830),(1546,207993875794555024665588318212),(1553,1085494518152282312),(1556,1819512527466668073),(1559,981902380337037398),(1560,130857119236286),(1562,186923084324932),(1563,279245718563225617),(1569,31435871731111196889497625),(1575,118209849516210),(1586,208915598884893),(1597,3800421132487614603289),(1600,1396172513025081391),(1602,3456759802610970293228846808983953707041439748),(1606,56494339966750295211703265134423097348),(1610,1153060609606516909),(1616,24763965520),(1617,4169459613798484279344),(1625,15839584420),(1626,16712081592),(1632,139104932995256),(1637,1279107510351142932),(1639,53332421566486),(1640,208928685137965),(1652,140753663410351),(1655,591793068823685046524677890089),(1663,3837359656632179630088),(1671,973052910991602402545413726274),(1676,138551150084251),(1679,139104396001444),(1684,9445813951707194065046),(1695,13577312605488242360361),(1709,131957436235919),(1711,732948758678933967724783665156),(1714,1441220607818833937),(1717,16644825292),(1731,16980385975),(1732,1157562001754292308),(1734,14647106643980540108804),(1737,1121522761320939592),(1739,139103322169534),(1747,14906410421716219519017),(1752,123160269398220),(1757,14161494171),(1767,262470492295739760873408970758),(1781,1819512527802261548),(1787,7181353014),(1792,13208422760010325221414),(1802,14647097636781151133702),(1805,421967748591700400767235875257951832915972),(1806,16175128711),(1807,8296352310013454361379438493581316),(1825,227056332455986),(1826,1387137825308483604),(1827,83568588398613),(1829,7305658333200229924999),(1830,16175128774),(1837,194069506760709),(1842,16175128742),(1844,108202919607636518030991401),(1849,1639371844329504829),(1853,56826646992936343495517341979530248214),(1858,1008889885857849365),(1867,208915598630972),(1875,1121496373041627190),(1878,436900846740611092),(1880,819701865049923605),(1881,1035942826683719814),(1886,8389296189),(1897,3579091736498885025817),(1906,136349643087893),(1907,132506319429828),(1911,1121520014487633944),(1912,4169428084752130891798),(1913,76171182090801048517583012),(1917,108203030288100962167349295),(1950,1117019159009239113)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2611072 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c4728a8b1029 0x1be055811304ea 0x12c13a84c1119d 0x9d41c9889900de) (w 0x1be17680aa8097 0x1c13a86630096 0x1c0f48cb48097 0x1fe09e804b04ea)) (q (w 0x3a020c0410255 0x21f446740b188e2 0x2de21882748167 0x1f52065c5190195) (w 0x2d42e988150322 0x2dc1d7804b1b0e 0xc47380070156 0x32c471827500fe))) (q (q (w 0x5c406a40b5915e 0x32e0258079016a 0x3b9c26585fb0c5d 0x1941bb825d001e) (w 0x1c13a80030cc6 0x3561e8807f027a 0xed42d88aa9044d 0x2c941cc80d481b3)) (q (w 0x2ac05a80f30196 0x77c51f404b8096 0x95a05ac0eb044a 0x9bc2bf40cb89ee) (w 0x11a42c983470bd6 0x2b7c00784f5102a 0x198c03f806517ee 0x9d402588cf000e)))) (q (q (q (w 0x174c05a881480cb 0x239c457800300ca 0x1c2df80ab0096 0x1bc02582750166) (w 0xafc07f8a5c8097 0x2d3c6f54065853e 0x12441b4841506a2 0x1be0e183490d1a)) (q (w 0x1c02583df0fe9 0x33bc5fc407f84ea 0x2ae13a800716a6 0xd24037849100c9) (w 0x63c27a80ab0ba6 0x45447383af0ade 0xa7c03f8507022e 0x9413a8097016e))) (q (q (w 0x2a32032c0030096 0x2dc04b806506c6 0x12c012827500fe 0x19602589750006) (w 0xdc13a804b0051 0x196001804b00ca 0x9d2037c00303b5 0x1bc03fc00707be)) (q (w 0x643898da680df 0x19fc1a480070b7e 0x38543c4886301ce 0x26e40c7814d046a) (w 0x19423e829f00de 0x242c001804b004a 0x39a204bc2750016 0x15bc64089290b4e))))) (q (q (q (q (w 0x1c043ab877f075e 0x1e243c88019012e 0x26e41a482351c2a 0x1c2df829f00de) (w 0x940a6847d031e 0x6603280030096 0x9d465a83071d61 0x8d41898019000e)) (q (w 0x940a683d10a32 0x6603280030096 0xdc262847d0f91 0x9403282750032) (w 0x1fb2037c0030096 0x1314337806f0726 0xc0258019006e 0x532037c00704ea))) (q (q (w 0xc02580250f6a 0x39141ee409780ca 0x1dfc37e82bf058a 0x63c4b0857b0ea6) (w 0x1ff4032814d0692 0x15bc0018025075e 0x12c13a800b0ff6 0x13140328e4700de)) (q (w 0x12c00c803704ea 0x2c6c940198006 0x1fe03f809680df 0x2ae65a83071d4d) (w 0x1f472187b917d5 0x8d403780ab053e 0x63c2df827500fe 0x25c003801908fa)))) (q (q (q (w 0xc0258025029a 0x2940d8400380ca 0x6616a88fc800f 0x118c17380d904c9) (w 0x4aa025c6671846 0x63426840658142 0xc1b9406f8cce 0xc019860a80fb)) (q (w 0x25e1a9853e80ff 0x183429e8b0f0bc9 0x9942d58439087e 0x6c6118e4d1c3a) (w 0x9fc04f40ab8006 0x158a059c45900ee 0x343c52b40b5928e 0x2f842d385ed0f1e))) (q (q (w 0xb6c39789f914a2 0x2de1d786510ade 0x28ba06ac4031041 0x98402840d98502) (w 0x7541ec8205018e 0x36440b40518006 0xa0a06fcb6f0e2e 0x386544840304de)) (q (w 0xe642f584491465 0xc2c8824d0526 0x3a626f881a81cf 0x3b4a075c3af0a51) (w 0xe45e140ef8abe 0xe65ef8a1f165e 0x1c40fb802d07c1 0x4aa016c72b0db2)))))) (q (q (q (q (q (w 0xddc4cd812f06be 0x3ce00182b50552 0x3d600189b31005 0x13ac3fa844913d9) (w 0x814095835d0206 0x37401d828b0426 0xd641cc832d05ae 0x163468f817506a6)) (q (w 0x138a07cc003035e 0x2e8207dc12b0116 0x1c3c146876d01ba 0xa5420b87df0556) (w 0xf0407d8083041a 0x208425e834f11ba 0x1b1447688030646 0x940d780f501f2))) (q (q (w 0xf0c0d840f98006 0x31c18881d1065a 0x3f60018083041a 0x6b406381d30659) (w 0x3f409580fb0116 0x91a045c0030646 0x295c65185870c1e 0x20841a78aa5028e)) (q (w 0x3ec041820d04de 0xa1a07ec9110e5e 0x183c30889f91df6 0x149452b876b0bda) (w 0x3cf4410834f154a 0x115c36283b71222 0x3fe00188dd1242 0x744597832d0579)))) (q (q (q (w 0x20c10680c704de 0x26740d7832301f6 0x3cf400185250eda 0x22a086c45711da) (w 0x14ec6598c0106f2 0x248446e80ff021a 0x6bc39784bd114e 0xc01280f901ea)) (q (w 0x1b74387408b9006 0x26ea07cc07704fe 0x28841bf87110be2 0xca416040ff869e) (w 0x9640ab86051b76 0xd941058179065e 0x1454093818101fe 0xcba086c0031042))) (q (q (w 0x14540c082590416 0x122441080ff06ca 0xb2c09080210256 0x1f7c08681b7059a) (w 0x12f446e856f01f2 0x1b1405f89110386 0x22c28c800d114e 0x12ac09540218006)) (q (w 0x96405086050912 0x604105832f02fa 0x3fc1b28515024e 0x15bc07c87df1042) (w 0x1b1405f89110386 0x229c25e88dd0a32 0x86001808b0042 0x8405fc0030019))))) (q (q (q (q (w 0x200a010c80311f6 0x35436240f993c2 0x35649088dd08ae 0x14544108ca10429) (w 0x115c2b888fb1232 0x289c30a862111ba 0x3e446e845701aa 0x8445389210502)) (q (w 0x10429640218116 0xc06e81050206 0x88c0b484f28083 0x105c02b83c502fe) (w 0x31c6b581230a2e 0x2cdc07d81a7041a 0x6bc19180b90126 0x146407a84c90006))) (q (q (w 0x22e010849b1006 0x15fc3b682790055 0x2da205cc34f0a3e 0x11f44b0848f01ee) (w 0x1c6c3e081d681ab 0x149406a875313de 0x3560a6834f0196 0x1db438d834b0055)) (q (w 0x2e427c80d50eee 0x2084015c14d069e 0x23b448c80b987a2 0x253405540d58b7e) (w 0x2cc38789110eda 0x126c47688a7029a 0x1d242a440ab91ba 0x45427c8dcf016e)))) (q (q (q (w 0x32c07583d7022e 0xfec01740b3829a 0x308c70e81e104be 0xbe001801b1cca) (w 0xbc488856f0165 0x20841a780ff06d2 0x237405587df0302 0x16fc04582b701aa)) (q (w 0x229c0a688030e5e 0x8424d88ed1232 0xda422682ee805f 0x22e07f8403104a) (w 0x2ae18781d90255 0x83411e8241012d 0xbc204bc003035e 0x145c14d818108d6))) (q (q (w 0x3ec02f8123012e 0x834063825f0156 0xc0d783230126 0x115c79e80fc8127) (w 0xc8c04988dd076e 0x23b40a681af1366 0x126c17586711242 0xbba049c0030a32)) (q (w 0x32c226808b037a 0xd3c2018825028e 0x4546e7408b8502 0x1cc427c84f700d6) (w 0x11f428e809f01d6 0x2082035c4570ae2 0xbc49080930116 0x24644538803029a))))))) (q (q (q (q (q (q (w 0x86010872f11da 0x121c6028cd1155d 0x1c6c35e894d0cf6 0xbe3bb876d1cb6) (w 0x115431a8211186d 0x189473986288127 0x180420240ab929a 0x42c00f8c84816f)) (q (w 0x24441b48367045e 0xdfc51781430292 0x1c4c38086b5181e 0x2e840e084ad11f6) (w 0x464492834f01ae 0x7e001891911da 0x534492800d11f5 0x1d206ac00311da))) (q (q (w 0xda4117810b0a96 0xdfc51781430292 0x2e840e087130d6a 0x7c46e80d5069e) (w 0x23b4772892111da 0x844538821027a 0xf9433c401f8e5e 0xfa42a040758286)) (q (w 0xc0d786030c0a 0x102c10e860681ab 0xfbc00040f58006 0x2de42de826904c6) (w 0x16641dd83170a2e 0x180420284b30b36 0x18540d780d501ea 0x23ec28a892506d6)))) (q (q (q (w 0x600188ed029a 0xe8c22484b107e9 0x424098893d011a 0x145c054817e811b) (w 0xb7419682d71b76 0x4400481370432 0x23ec28a808d0002 0x3b940d7814d124a)) (q (w 0xc5400188ed027a 0x4f439788211dca 0x16fc48c88ed0042 0x14341444001803e) (w 0xc2a0840b0742 0x1504151853e811b 0x18140ca808c8153 0x16fc28c83530446))) (q (q (w 0xc476814d11f6 0xacc00883ca811b 0x4600185bf092a 0x34c19b800702fd) (w 0x4c400882c9020e 0x2340d981b70a2e 0x145449286150a32 0xc476814d11f6)) (q (w 0x5fc3618cca800f 0x145c05287130212 0xb741968bcb0d12 0xa0428a80070672) (w 0x20840ee87df040e 0x7c000813d1dca 0x53447d89250042 0x246418a800311da))))) (q (q (q (q (w 0x23b44108ee50e5e 0x600f8021027a 0x1ddc33f871b0679 0x24f455b80690216) (w 0x2084772850b16aa 0x23b4010813d0e5e 0x237422b88a71232 0x3302000c01f0002)) (q (w 0xc36288eb1432 0x2fc25f8800800f 0x1c0a680250d8a 0xcc65a40078002) (w 0x7e00180010023 0xb62010c4c70001 0x2eac24585170aa2 0xac3f140698006))) (q (q (w 0x843fe84bb004a 0x16c1e8872f003e 0x16e00082970002 0xd3c07f83690165) (w 0xc1b68000811b 0x195c2fd848a8167 0x3fc1b285150456 0x132c01981c30fc6)) (q (w 0x1fb43fd8cb50cc6 0x400585190166 0x2ce001805b000e 0x20604084f504f9) (w 0x31c12f829b103e 0x20c21d820d012e 0x945c480fb0012 0x14640d784bf0646)))) (q (q (q (w 0x243c4008221000e 0x2cc02d80010016 0x23440f40d38006 0x2360e1856f122a) (w 0x34c04684bf0049 0x2294475890f11b6 0x1c02d80b31002 0x23ba003c0010016)) (q (w 0x9a02dc0030232 0x16c046c14d0976 0x36c41ff405b8002 0x16ec06085450846) (w 0x14644b88d8911de 0xbec16340b38006 0x34e59a807e8183 0x534013800d11bd))) (q (q (w 0x1c7441140d58006 0x34115824d0732 0x53401380d5166a 0x16c00180d30166) (w 0x42006c001000e 0x16c416740118006 0x136427a80ee80b7 0x1a423a85fb0436)) (q (w 0x205475e823f0faa 0x4433183190226 0x134c04940b387a2 0x2cdc3eb8c2f06ca) (w 0x6cc10d805b0cae 0x33a4034833b0bf6 0x147c224843309ea 0x2cc0f6802f0a4a)))))) (q (q (q (q (q (w 0x12ec331801107a2 0xfc4288405b8006 0x195c0d9824d0582 0x33a42fd86030676) (w 0x1a5427a80dd00d2 0x16c089847d1da6 0x16e00180b30cc6 0x203a049c4bb0001)) (q (w 0x7c049889b0056 0xf4402d88991142 0x3400080070e5e 0x12cc0048eb28057) (w 0x9bc08480170bd6 0x195c1b288d916c6 0x164424585fb0c02 0x1454331822b0366))) (q (q (w 0x15bc03c81c311c2 0x1334467801118f6 0x2ed202dc0030016 0x180c582823d000a) (w 0x122c10d85eb0732 0x8ac0d98591049a 0x198c29288d10892 0x235c46a802f081e)) (q (w 0xc02d80110016 0x1c4c60882c0800b 0x195c10480dd06ca 0xe642fd8603176a) (w 0x14540d9824d0916 0x1e433184cb0456 0x146402d8011000a 0x343978003027a)))) (q (q (q (w 0x1600080070056 0x39c1cc8cff0f9d 0x198c265822b049a 0x225c00f80790ade) (w 0x14640158005113e 0x1c09e80010016 0x23447540058006 0xd647798538801b)) (q (w 0x11f434a80dd058e 0xcc25d88f90226 0x7e00188eb035e 0x188400f840f046d) (w 0x2c4878915001a 0x14541ff400d91d6 0x23ac0a680271246 0x71c35a401f8006))) (q (q (w 0x14ac015c14916aa 0x6ec0e580c700c6 0xaa02dc915027a 0x128a046c075021e) (w 0x138c02f84b3174e 0x1d4046810900c6 0x132c28a805b0aca 0x4f428c81af0066)) (q (w 0x236c005890f122a 0x1445288eb001a 0xc3978001000e 0x1ad41bd8a5280b7) (w 0x1e45f38b6316e2 0x1b6c3c380aa80bf 0x135c02f813f008e 0x147c4df844b1312))))) (q (q (q (q (w 0x9ec01780f10a4a 0x16c4c581c318f6 0x236c005890f122a 0x1c452801f001a) (w 0x14475872f0002 0xa0417e40058006 0x15ac22b865d00fe 0x1b1426684c7119e)) (q (w 0x20440a40078fea 0x25c063825f0536 0x20c1d78965041a 0xc8c07d80250012) (w 0x2c28c81af097e 0x1400384cd0b7e 0x1fd450c84c7119e 0x2052006c0030002))) (q (q (w 0x115c00682810806 0x1c3fa84c7119e 0x302003c001000a 0x3744f6400d8006) (w 0x14fc2a283590732 0x1fcc22b800d0c6e 0x6bc01984bf00fe 0xc0a680250d8a)) (q (w 0x11e32e82fc803f 0x12fc02c87f308ae 0x16400f898b0502 0x2c362814d004a) (w 0x1400385bf0002 0xfcc1208360803f 0xd6429c82ab0a7e 0xc0d7828d058e)))) (q (q (q (w 0x24439e87c680b3 0x2e9c5d084e30eda 0x1f8c1a7805901ba 0x2c0d78033098e) (w 0xc0008621000a 0x1ff404587e280b7 0x12ec012805b098e 0x14003801f0e5e)) (q (w 0x2b4c05d405b8002 0xa3406e81531742 0x6c414d809d0556 0x25c063825f00ae) (w 0x3ec0048083041a 0x142df800b0646 0xc0008033035e 0x2e8406e835880bf))) (q (q (w 0x115c292876d0152 0xce402f87f300eb 0x40d78033001a 0x235a02fc003000a) (w 0x1ac409408192ce 0x88430580810116 0x206a035c0030502 0x9403582bb0116)) (q (w 0x1ce2035c00b097e 0xa9c240804d08da 0xda41f6804f0dde 0xe0c1f18c050c46) (w 0x1b8c4ce894d1796 0x1db43b785730e36 0x115c2928b2f0eee 0x13600188250502)))))))) (q (q (q (q (q (q (q (w 0x262c026806b0fe5 0x1cbc00f805b00be 0x142df80010016 0xcc0064007800e) (w 0x124a006c003035e 0x7e06e804104e6 0x8600380210fd9 0x1c3f684bf0001)) (q (w 0x16942c3824e8083 0x1db46518b2f129a 0x1cbc02f85250502 0x13dc27c856b1142) (w 0x1cc41cd847d0a3a 0x940a6800b113e 0x1422b80010082 0x1c01088971132))) (q (q (w 0x1f5404884e2800f 0x3af402c84a9174e 0x4f400589f311de 0xcc0d78005000e) (w 0x2e82010c0030002 0x65435a82230672 0x138c031806d0292 0x174c02c80dd174e)) (q (w 0x6bc019802113e6 0x1c25d813d0016 0x3a010c0030002 0x3e32e84a1088a) (w 0x3c4778ccf0071 0x18c03987d508d6 0xea41b2836906ce 0x3bc462184dd16e2)))) (q (q (q (w 0x12ec47388e10226 0x3e2b681c30502 0x2faa013c14d004d 0x44c2078575158e) (w 0x3b418a40398386 0x9c01c88f5102e 0x12ec010856d001e 0x1cbc0008005000e)) (q (w 0x44c458881a801f 0x12ec00788e511e6 0x3e00380010016 0x27cc47780e11029) (w 0x1400588cf08ae 0x3c0068033035e 0x237a010c0030002 0xa3455b80dd0202))) (q (q (w 0x1c6438d82ab134e 0x9bc11e838506c2 0x844f98a890506 0x6bc019800d0672) (w 0x3c00280010016 0x100c60a40218006 0x14845b888ef021e 0x115c171807903f6)) (q (w 0x16fc005898b119e 0xe600181c30502 0x1e45e38777156d 0x121a020c2810886) (w 0x1ad41998c070cf6 0x19f2026c7130e02 0x1c7c391806707ee 0x3c4071839f191a))))) (q (q (q (q (w 0x253426a8c35180a 0x11344c4804d133a 0xbc28f8be50a4a 0x70c140840f104a) (w 0x9c11688de805f 0xe402088d7005e 0x146439780211316 0x142df80010016)) (q (w 0x27ca010c007001e 0x235410789130066 0xc00588e50576 0x262c1408046805f) (w 0x115c1078913005e 0x8415d88e511aa 0x16fc000800b001e 0x10c007c005000e))) (q (q (w 0x301438540218002 0x169438d894d0706 0x149465187770eda 0xbe412856d0502) (w 0x203c57e8b7d0831 0x4f439780210c42 0x3c44c88a1000a 0xe644cf4021800e)) (q (w 0x18dc4078545156e 0x225c44c8007000a 0x6bc305800d001e 0xc00080330042) (w 0x1c03a88a8800f 0x6bc019800d0672 0x225c44c80050002 0x1e001800f0042)))) (q (q (q (w 0x15ac22b80471151 0x2c44f8021112e 0x1400382810002 0x115c003802f001e) (w 0x228444f8021112e 0x14000800b001e 0x238c01488ec8003 0xc11140058002)) (q (w 0x3e001828c800f 0x40a010c0030581 0xc08240298006 0xe60018194805f) (w 0xaaa020c0030551 0xc0d240438006 0x13600181b2808f 0xbfa02cc003036d))) (q (q (w 0xc180405b8006 0x116001804480bf 0xc32031c0030615 0xc19640678006) (w 0x1ce001834080d7 0xd6203ac0030689 0xc29340818006 0x236001838c8117)) (q (w 0xec2048c0031abd 0xc1e240938006 0x2a6001833e813b 0x109a055c0030811) (w 0xc23c40b38006 0x31e001848a8183 0x1272069c0030919 0xc25140d58006)))))) (q (q (q (q (q (w 0x6e001801a81c3 0xad2073c00305a5 0xc12640ed8006 0xce001803281df) (w 0x26ca07ac003035d 0xc0c940f98006 0x32600180c881fb 0xdc207fc00307b1)) (q (w 0xc19141038006 0x42e00183d4820b 0x47a062c0030189 0xc12d410d8006) (w 0x4460018174821f 0x13a08cc003076d 0xc096404f8006 0x6425f80988007))) (q (q (w 0x660008005029a 0x2a6c04cc4b71005 0x1b1400080190ff2 0x46e25f89068033) (w 0x199c58b411f806e 0x1c193832b023e 0x20c10684170086 0x407c810501f6)) (q (w 0x1fa003c0f50a8e 0x1fe4401807f8cde 0x47a003c001000e 0x145c15c40fb8002) (w 0x16401f842b0136 0x5dc1e48e4b0256 0x60c28488330542 0x2d60e180b4807f)))) (q (q (q (w 0x9e461485890685 0x145c0bc411f8f16 0x11c01082291a32 0xe408f81f5033a) (w 0x24403b87df007e 0x1b3c05a87b90db2 0x3dc1cc839b0cfe 0x18e44b0848f078e)) (q (w 0x11f40e186210a8e 0x45c08483af1232 0x3ac2848183022a 0xca4010403f8ade) (w 0x7d40d8809d033a 0x19fc6f58c290452 0x1b643a4802d078e 0xd941b3801302f2))) (q (q (w 0x142467481e3007e 0x42408b81150306 0x15bc1d7866701d6 0x13144bb89191042) (w 0x70c2a380010986 0x12e4397802508fa 0x1400c800701f6 0x4c04c87f88027)) (q (w 0x18e424740198002 0xe642fd865706ca 0x33a419d80ef018e 0x19bc23e81c30a12) (w 0x200c4be856f075e 0x4c3fc80190fee 0x160028001000e 0x448284c51241))))) (q (q (q (q (w 0x241a002c0051002 0x1400088ff0016 0x140378910800f 0x200a003c007098a) (w 0x1400387fb0016 0x4e07c8118800f 0x1c487800b1241 0xd340774005800a)) (q (w 0x12ec46980790456 0x238c00280110cc6 0x1e0008907120a 0x23c400081f311c5) (w 0x1e0028001000e 0x5c20d803502b1 0x8ac0878ce90522 0x199c28184b501ea))) (q (q (w 0x13ba008c0070a8e 0x32cc0d8858f00fa 0x14ec00d8bad042e 0x12dc00880f51222) (w 0x164405b4011800e 0x12dc1158069009a 0xf4c05a40178cce 0x15bc2d9804f04ee)) (q (w 0x244200cc6b3073a 0x2edc2a580190036 0x8ac11488211dca 0x199c00b88dd00f2) (w 0x12dc00888ed1232 0x460028007027a 0x206a00bc4a711c1 0x6626688d5077a)))) (q (q (q (w 0xf420b8b450361 0x208200dc4730cce 0x23b447d802d81ae 0xd201ec07f006b) (w 0x12c48840358982 0xfe47d88dd18f6 0x11e0778399176d 0x1424674833b102e)) (q (w 0x19bc468807911c2 0x13e06b88128097 0x12c00c801718f6 0xf401a803f0016) (w 0x4600380050022 0x4400384b71241 0x23ac06b881e800f 0x14008800711f2))) (q (q (w 0x1a0c0e28090800b 0x1e07880e30da2 0x4644e84b7114d 0x11f400387551c3d) (w 0x203a003c0e301e2 0x1424674833b008e 0x1fc3f6872900f2 0x227433388a7098a)) (q (w 0x40028899114a 0x66000811a800b 0x237201ac4b91005 0x200a01ec7f3098a) (w 0x44be403f8986 0x174c01382ea808f 0x241c25a88dc804f 0xfa025c8fb0002))))))) (q (q (q (q (q (q (w 0x12c48388dd005a 0x241a016c8ed0002 0xd647d8001006a 0x1cbc0548315083d) (w 0x208448c80050002 0xfe09e88ed1dca 0x12e0008907006a 0x18b41cc808116cd)) (q (w 0x26744a68b2b003e 0x7e388871313f2 0x18e408483c702b9 0x9bc10181bb05d2) (w 0x192034c0f906fa 0x1960ae817d005e 0x1c244a683570b9d 0x1d7c3ab80e5053a))) (q (q (w 0x2d2400e802f00ea 0x194084843b0ec6 0x1f7c047806906ca 0x14240c1801f1aca) (w 0x24441d78821069e 0x3e408280131e7a 0x3d400285bf0e5e 0x1840a6847d07a2)) (q (w 0x12c48c8907005a 0x23b458d800111da 0x12dc0fe40138096 0x7c5ca8036803f) (w 0x106200fc0330002 0x3419c88191d0a 0x240409e80050e5e 0xcc4f98909003e)))) (q (q (q (w 0x3600088e30026 0x12ec016c1f311e1 0x7c00088e3001a 0x4c0198b950026) (w 0x1dc22d809e801b 0x7e2b880228027 0xd5c1ce85f11c35 0x2cac5e98c6517e2)) (q (w 0x1c443898947129a 0x8e0a6834f165a 0xe40b280c10361 0xe94114859e8097) (w 0x36342a0853f163a 0x16fc397801d00b2 0xa40254065800a 0x29461880650256))) (q (q (w 0x5e40be8d5b0142 0x3ac00981090fbe 0x15c414080610a8e 0xda41b281830a12) (w 0x11c410802306ce 0x3447685bf1232 0x200c01a872f000a 0x3592025c001120e)) (q (w 0x1b8c080401f803e 0x19fc03880f703f2 0x2b40d882291bd6 0xb7c0bc817d066a) (w 0x126c0848117022a 0xd940a6834f07a2 0x92406140658a76 0x414010846502b6))))) (q (q (q (q (w 0x860c1803902ce 0x1d242a680e5019d 0x2cac247829d0db6 0x65c30d83990c0e) (w 0xa84095816b003a 0x6c4114804d0042 0x36c19a80ad0142 0x11f40bc817d02be)) (q (w 0xda41b2834f07a2 0x7c3ef853b06ce 0x12c4888065029a 0x208428481830046) (w 0x246414080470ae2 0xd440180050936 0x344768001120e 0x1e6c69f401d8e5e))) (q (q (w 0xe642d084491656 0x26c0cb8b790176 0x5ec19a81b102d6 0x16e400a81548043) (w 0x139c0424015843e 0x195c021852f0362 0x544045800f01c2 0x540108173014e)) (q (w 0x10ec08e8059010e 0x14ec1b2834f003a 0x24440a6801f0fbe 0x14240c180230096) (w 0x246402385711042 0xd440180050936 0x344768001120e 0x2f6c095400f8e5e)))) (q (q (q (w 0x3c01780290876 0x8c1b2801f0fbe 0x11c41085090306 0x200c01a814d1232) (w 0x14000872f120e 0x241c01f88ed001a 0x1c6c080400f8002 0x242406c834f002b)) (q (w 0x16fc40c8e8508be 0x1454471800f000a 0x12dc00680010032 0x2ee418f4019801e) (w 0x13c41fd859d0846 0x11946948535009a 0xa0400987c7030a 0x13a407581090a12))) (q (q (w 0x13043fd8a9b007a 0x943328187098a 0x142df8001006e 0x64007800b001a) (w 0x401688e28027 0x234200ec0130032 0x37c3b9401f809e 0x70c00b801f18f6)) (q (w 0x130405481450502 0x1400680190026 0x5e0078001003a 0x16a446a811301d1) (w 0x40548145002e 0x7426080130032 0x14007800b001a 0x3600080110017)))))) (q (q (q (q (q (w 0x3e57e8b7d077d 0x229c44e80331729 0x229a008c00b0002 0x4005889d1dde) (w 0x2c39488a68027 0x29f4002800f0002 0x34009813d0022 0x4a2000c00b1132)) (q (w 0x104492806b039e 0x408580ff01ea 0x1459a8062800b 0x41409540058002) (w 0x407f80f5011a 0x23ac65a88ec8017 0x313a006c00101fe 0x3e00080ff0082))) (q (q (w 0x18b401d85830221 0x25844f787c10112 0x374085833911f6 0x4600080ff018a) (w 0x42009c2390721 0x1400080ff196a 0x4a008c00d001e 0x207c31681c10822)) (q (w 0x27bc27c85250f82 0x25840658ead0eda 0x241446188f91742 0x37408583390022) (w 0x3400080ff018a 0x195a002c00f000a 0x6c2888b770c3a 0x42c07a8473166e)))) (q (q (q (w 0x11da006c6670002 0x199c0068c010bf6 0x3fc06280f51242 0x145ca80050002) (w 0x3192002c00101fe 0x26744a684930bde 0xbcc018826a801b 0x3d402081cf00e6)) (q (w 0x407f80c50216 0x4085806b0023 0x25c12589908027 0x408580ff01ea) (w 0xfec1e7846a802f 0x83401d829b02c2 0x89c01880fd0033 0x132c5d3801709fa))) (q (q (w 0xb6c00888ed0346 0x16fc07f80c501ea 0x406a800f000a 0x2e5447640118026) (w 0x4600080ff0022 0x4e008800f004d 0x13d43e0854f0c51 0x241c4b08ead13de)) (q (w 0x42c19c867111f6 0x16fc07f80c501ba 0x14310800f0002 0x80a00dc0110026) (w 0x20c0ea843504c2 0x3fc07a808d0016 0x2bb200ec0010216 0x11f406e81091cf6))))) (q (q (q (q (w 0xe042e48e00803f 0xbd417b83650376 0xd5c2c2884f003e 0x3a5c60286290c5a) (w 0x1c4c3ab877f0f82 0x208453d800d13de 0x23ec48c801d1006 0x6c28c88c71222)) (q (w 0x42c19c80d50082 0x407f80c501ba 0x440098005001e 0x3f40368018801b) (w 0x5c27e822701a2 0x16fc06280d50996 0x4c310800f000a 0x4a40e780510016))) (q (q (w 0x10408580ff01ea 0x345ca8001001a 0x32d2002c00101fe 0x2e00088ed01da) (w 0x10403a813b00bd 0xb8c237400d8002 0x2c475800d01ba 0x3b42ee84bb119e)) (q (w 0x1406a88e511da 0x13402d400b8002 0x2fc492400d80d6 0x34064400f9242) (w 0x3600080e70206 0x62406982990145 0x14c1fd843d020e 0x4cc0f285bd0012)))) (q (q (q (w 0x1f7402e826913b6 0xddc0cd8515015e 0x1406a80410272 0x185400785bf0002) (w 0x3252006c925001a 0x365c1ba822700d6 0x249430a800d0cc2 0x119c058400d8002)) (q (w 0x541c0400f817a 0x92400787df04fe 0x208402d834f04c2 0x1344ed805700a6) (w 0x14dc049812b01ba 0xc08680ab0192 0x10404680e70fe2 0x340058001000a))) (q (q (w 0x33438c837e801f 0x200c4108005069e 0x2c0068921001e 0x301406687c0801f) (w 0x9e41bd870b1042 0xb6c24d8df704e2 0xc4018005001a 0x2c000800f06ca)) (q (w 0x440f788208023 0x3c1b280031006 0x2c0068001000a 0x16fc31082f88007) (w 0x2e0008003001a 0x2c04a8533015d 0x1406a80030b7e 0x12fc5d340038002))))))))) (q (q (q (q (w 0x17c4cc807303ca 0x3b400280d50272 0x792001c0010006 0x23aa005c073174e) (w 0x3600080ed196a 0x3e00080ed0611 0x17a008c00311f5 0x35402082f70016)) (q (w 0x2e00080ed000a 0x3e001800f0021 0x4e00080671005 0x246446380b90009) (w 0x5600788ed120e 0xfe4003814f0055 0x15bc1d5865100f6 0x5446e8079075e))) (q (q (w 0x11f40098005120e 0x35448888c711da 0x1e00789190002 0x2eac3a986bd0a95) (w 0x3b9441085fb14f6 0x1c33382e108ee 0x4f4476892106ee 0x3c00080050026)) (q (w 0x112006c00d000f 0xddc004801388a2 0x3b4006806101e6 0x354020800f000e) (w 0xe1a003c0050002 0x44476814d00ce 0x1d2004c0070002 0xb44006c04500aa)))) (q (q (q (w 0x94024800b0212 0x1c14080030082 0x400480ed000a 0x2cc1bb84508007) (w 0x4d4097812b008a 0x10416d81a30016 0x24076800501aa 0x34095400f8002)) (q (w 0x2c0848135025e 0x19c000400b827a 0xddc09a8012801b 0x10416d84db01e6) (w 0x24076800501aa 0xc00780610002 0x24076800b001a 0x402080070502))) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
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
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h28 h32 h44 h46 h58 h59 h64 h78 h79 h106 h108 h114 h116 h122 h123 h127 h188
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
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u63 := (R u127 Z3211 127)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2611072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3936,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1020,(R u101 Z1892 101),(R u121 Z2942 121)⟩,⟨⟨Z172,(R Z4039 u106 106),Z172,Z172⟩,(R u32 Z1200 32),(R u57 Z2074 57),Z3326⟩,⟨⟨Z484,Z4135,Z484,Z484⟩,Z1424,(R u79 Z2412 79),Z3574⟩,⟨(R u79 Z808 79),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R u101 (R u85 Z2746 85) 101),Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3958 u60 60) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1068 85),(R u101 Z1935 101),Z3158⟩,⟨⟨(R u79 Z331 79),Z4059,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u57 Z1242 57),(R (R Z2193 u44 44) u59 59),Z3399⟩,⟨⟨Z542,(R Z4162 u60 60),Z542,Z542⟩,(R u21 Z1461 21),(R (R (R Z2459 u16 16) u46 46) u64 64),Z3639⟩,⟨Z897,(R u114 Z1750 114),Z2806,Z3830⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,(R u85 Z1106 85),(R u101 Z1996 101),(R Z3209 u122 122)⟩,⟨⟨Z404,Z4093,Z404,Z404⟩,(R (R Z1312 u28 28) u58 58),(R u108 Z2266 108),Z3447⟩,⟨(R (R Z587 u16 16) u44 44),Z1507,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3670⟩,⟨Z944,Z1800,Z2862,Z3878⟩⟩,⟨⟨⟨Z139,Z4020,Z139,Z139⟩,(R u85 Z1157 85),Z2034,(R u127 Z3293 127)⟩,⟨⟨Z462,(R Z4114 u106 106),Z462,Z462⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2313 101),Z3514⟩,⟨(R (R Z642 u5 5) u15 15),(R (R Z1550 u78 78) u96 96),(R (R Z2641 u116 116) u123 123),Z3750⟩,⟨Z983,(R Z1842 u44 44),(R Z2906 u116 116),Z3916⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3942 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1039 u116 116),(R u101 Z1898 101),(R u108 Z3097 108)⟩,⟨⟨Z179,Z4044,Z179,Z179⟩,Z1214,(R u121 Z2106 121),Z3333⟩,⟨⟨Z512,Z4139,Z512,Z512⟩,Z1434,(R u127 (R u79 Z2418 79) 127),Z3579⟩,⟨(R (R Z829 u78 78) u96 96),(R u37 (R u1 Z1666 1) 37),(R Z2776 u50 50),Z3813⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3983,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1076,(R u101 Z1939 101),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z343 79),Z4063,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u121 Z1265 121),(R u108 Z2198 108),Z3417⟩,⟨Z546,(R u85 Z1481 85),(R u108 Z2466 108),Z3651⟩,⟨Z921,Z1765,(R Z2832 u63 63),Z3835⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4004,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1110 85),Z2011,(R u127 Z3245 127)⟩,⟨⟨(R u1 Z415 1),(R Z4098 u60 60),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1322,(R u108 (R Z2270 u106 106) 108),Z3458⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u32 Z1513 32),Z2598,Z3707⟩,⟨Z954,Z1812,Z2872,(R Z3896 u78 78)⟩⟩,⟨⟨⟨Z150,Z4024,Z150,Z150⟩,(R u85 Z1168 85),Z2049,Z3301⟩,⟨⟨Z470,(R Z4119 u106 106),Z470,Z470⟩,(R Z1367 u59 59),Z2358,Z3521⟩,⟨(R u79 Z660 79),(R u32 Z1558 32),(R Z2646 u123 123),Z3757⟩,⟨Z989,(R u108 Z1846 108),(R Z2910 u116 116),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z3947 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1052 21),(R u37 Z1908 37),(R u57 Z3112 57)⟩,⟨⟨Z186,Z4048,Z186,Z186⟩,Z1221,(R (R Z2139 u44 44) u46 46),Z3340⟩,⟨⟨Z521,(R Z4151 u60 60),Z521,Z521⟩,(R Z1441 u96 96),(R u127 Z2425 127),Z3614⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1692 65) 101),(R u114 Z2792 114),Z3821⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3990,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1080 21),(R u37 Z1959 37),Z3192⟩,⟨⟨Z353,(R Z4082 u106 106),Z353,Z353⟩,(R u121 Z1277 121),(R u108 Z2205 108),Z3430⟩,⟨(R u79 Z551 79),(R u85 Z1488 85),(R u108 Z2474 108),Z3656⟩,⟨(R u114 Z925 114),Z1774,(R u127 Z2840 127),Z3861⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4009,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2023,(R u127 Z3257 127)⟩,⟨⟨(R u65 Z434 65),Z4104,(R u65 Z434 65),(R u65 Z434 65)⟩,(R Z1336 u122 122),(R u108 (R Z2275 u106 106) 108),Z3496⟩,⟨(R u108 Z601 108),Z1517,Z2613,Z3713⟩,⟨Z968,Z1818,(R Z2881 u64 64),Z3904⟩⟩,⟨⟨⟨Z157,Z4029,Z157,Z157⟩,(R u32 Z1187 32),Z2053,(R Z3316 u96 96)⟩,⟨⟨Z474,Z4124,Z474,Z474⟩,Z1384,(R (R Z2380 u78 78) u106 106),Z3546⟩,⟨(R u79 Z755 79),(R u127 (R u79 Z1595 79) 127),Z2666,Z3761⟩,⟨Z1005,(R u108 Z1855 108),(R u57 Z2925 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3952 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u85 Z1062 85),(R u37 Z1915 37),(R u121 Z3138 121)⟩,⟨⟨(R Z270 u5 5),(R Z4054 u106 106),(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1230 u96 96),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3352⟩,⟨⟨(R Z533 u15 15),(R Z4156 u60 60),(R Z533 u15 15),(R Z533 u15 15)⟩,Z1447,Z2435,Z3618⟩,⟨(R u85 (R u65 Z873 65) 85),Z1712,(R u114 Z2796 114),Z3826⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3994,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1086 21),(R u101 Z1985 101),Z3204⟩,⟨⟨Z400,Z4086,Z400,Z400⟩,Z1305,(R u108 Z2256 108),Z3436⟩,⟨(R u79 Z557 79),Z1500,(R Z2511 u50 50),Z3663⟩,⟨Z930,Z1788,(R u127 Z2850 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4013,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u21 Z1142 21),Z2029,(R u127 (R Z3262 u123 123) 127)⟩,⟨⟨(R u65 Z449 65),Z4109,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1340 u122 122),(R u37 Z2291 37),Z3508⟩,⟨(R u108 Z610 108),Z1533,(R Z2619 u59 59),Z3719⟩,⟨Z972,Z1831,(R Z2885 u64 64),Z3909⟩⟩,⟨⟨⟨Z161,Z4034,Z161,Z161⟩,(R u32 Z1193 32),Z2058,Z3321⟩,⟨⟨Z478,Z4129,Z478,Z478⟩,(R Z1392 u123 123),Z2387,Z3568⟩,⟨(R u79 Z773 79),(R u127 (R u79 Z1599 79) 127),(R u37 (R u21 Z2720 21) 37),Z3769⟩,⟨(R Z1014 u28 28),(R u37 (R Z1888 u5 5) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3931⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3937 u60 60),(R u1 Z5 1),(R u1 Z5 1)⟩,Z1036,(R u101 Z1894 101),(R u121 Z2943 121)⟩,⟨⟨Z175,Z4040,Z175,Z175⟩,Z1201,(R u57 Z2076 57),Z3327⟩,⟨⟨Z488,Z4136,Z488,Z488⟩,Z1428,(R u127 Z2414 127),Z3575⟩,⟨(R u79 Z810 79),(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2753,Z3791⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3959 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1069 85),(R u101 Z1936 101),Z3167⟩,⟨⟨Z333,Z4060,Z333,Z333⟩,(R u57 Z1245 57),(R (R Z2194 u44 44) u59 59),Z3401⟩,⟨⟨(R u79 Z543 79),Z4163,(R u79 Z543 79),(R u79 Z543 79)⟩,(R u21 Z1462 21),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3641⟩,⟨(R Z906 u50 50),(R u114 Z1754 114),Z2812,Z3831⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3999,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1107 85),(R u101 Z1997 101),(R Z3210 u122 122)⟩,⟨⟨Z405,Z4095,Z405,Z405⟩,(R Z1313 u58 58),(R u108 Z2267 108),Z3452⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),Z1510,(R (R u114 Z2592 114) u122 122),Z3689⟩,⟨Z945,Z1801,Z2863,Z3879⟩⟩,⟨⟨⟨Z141,Z4021,Z141,Z141⟩,(R u85 Z1159 85),Z2045,(R u127 Z3295 127)⟩,⟨⟨Z463,(R Z4115 u106 106),Z463,Z463⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2316 101),Z3515⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1552 u78 78) u96 96),(R (R Z2642 u116 116) u123 123),Z3752⟩,⟨Z984,(R Z1843 u44 44),(R Z2907 u116 116),(R Z3918 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3943 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1040 u116 116),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3100 u116 116) u122 122) u123 123)⟩,⟨⟨Z181,Z4045,Z181,Z181⟩,Z1215,(R u121 Z2109 121),Z3335⟩,⟨⟨Z515,Z4148,Z515,Z515⟩,Z1435,(R u127 Z2420 127),Z3610⟩,⟨Z830,(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50),Z3816⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3984,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1077 21),(R u101 Z1940 101),(R (R Z3183 u46 46) u58 58)⟩,⟨⟨(R u79 Z344 79),Z4079,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u121 Z1268 121),(R u108 Z2200 108),Z3420⟩,⟨Z547,(R u85 Z1482 85),(R u108 Z2467 108),Z3652⟩,⟨(R u114 Z922 114),Z1770,(R u127 Z2837 127),Z3837⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4006,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1111 85),Z2016,(R u127 Z3246 127)⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1325,(R u108 (R Z2271 u106 106) 108),Z3488⟩,⟨Z593,(R u32 Z1514 32),Z2600,Z3708⟩,⟨Z956,Z1813,Z2875,Z3900⟩⟩,⟨⟨⟨Z151,Z4025,Z151,Z151⟩,(R u85 Z1170 85),Z2050,Z3302⟩,⟨⟨Z471,(R Z4120 u106 106),Z471,Z471⟩,Z1368,Z2369,Z3522⟩,⟨(R (R Z669 u69 69) u78 78),(R (R Z1579 u15 15) u63 63),Z2653,Z3758⟩,⟨Z992,Z1848,(R Z2911 u116 116),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3949 u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1909 37),(R Z3129 u63 63)⟩,⟨⟨Z187,Z4051,Z187,Z187⟩,Z1224,(R (R (R Z2140 u44 44) u46 46) u58 58),Z3341⟩,⟨⟨Z522,Z4152,Z522,Z522⟩,(R Z1443 u96 96),(R u79 Z2426 79),Z3615⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1698 65) 101),Z2793,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3991,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1082 21),(R u37 Z1960 37),Z3193⟩,⟨⟨Z372,Z4083,Z372,Z372⟩,(R u121 Z1280 121),(R Z2222 u123 123),Z3432⟩,⟨Z554,(R u85 Z1490 85),(R u108 Z2480 108),Z3658⟩,⟨(R u114 Z927 114),Z1775,(R u127 Z2841 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4010,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1130 21),Z2025,(R u127 (R Z3258 u123 123) 127)⟩,⟨⟨(R u65 Z437 65),Z4105,(R u65 Z437 65),(R u65 Z437 65)⟩,(R Z1337 u122 122),Z2276,Z3500⟩,⟨(R u108 Z604 108),Z1518,(R Z2615 u59 59),Z3715⟩,⟨Z969,Z1819,Z2882,Z3906⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,Z1189,Z2054,Z3317⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,(R Z1389 u123 123),(R (R Z2381 u78 78) u106 106),Z3563⟩,⟨(R u79 Z761 79),(R u79 Z1596 79),(R u37 (R u21 Z2710 21) 37),Z3762⟩,⟨(R Z1010 u28 28),(R u108 Z1859 108),(R u57 Z2926 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3954 u78 78),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u85 Z1064 85),(R u101 Z1932 101),(R u127 (R u121 Z3143 121) 127)⟩,⟨⟨Z285,Z4055,Z285,Z285⟩,(R Z1232 u96 96),Z2170,Z3378⟩,⟨⟨(R Z534 u15 15),(R Z4157 u60 60),(R Z534 u15 15),(R Z534 u15 15)⟩,(R u21 Z1449 21),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3619⟩,⟨(R u85 (R u65 Z875 65) 85),Z1723,(R u114 Z2797 114),Z3827⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3995 u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R Z3205 u122 122)⟩,⟨⟨Z401,Z4089,Z401,Z401⟩,(R Z1309 u28 28),(R u108 Z2257 108),Z3437⟩,⟨Z558,(R u32 Z1501 32),(R u121 (R u114 Z2516 114) 121),Z3665⟩,⟨Z936,Z1796,Z2851,Z3874⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4014,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u21 Z1143 21),Z2030,(R u127 (R Z3263 u123 123) 127)⟩,⟨⟨(R u65 Z450 65),Z4110,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1341,(R u37 Z2296 37),Z3509⟩,⟨(R u108 Z611 108),Z1544,(R Z2620 u59 59),Z3721⟩,⟨Z980,Z1834,Z2887,Z3911⟩⟩,⟨⟨⟨Z162,Z4036,Z162,Z162⟩,Z1195,Z2064,Z3322⟩,⟨⟨Z479,(R Z4130 u60 60),Z479,Z479⟩,(R Z1393 u123 123),(R (R Z2406 u15 15) u63 63),Z3569⟩,⟨(R u79 Z774 79),(R u32 Z1608 32),(R u101 (R u85 Z2736 85) 101),Z3774⟩,⟨(R Z1015 u28 28),(R u101 Z1889 101),(R u121 Z2939 121),Z3933⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3938,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1037 u116 116),(R u101 Z1895 101),(R u121 Z2944 121)⟩,⟨⟨Z177,Z4041,Z177,Z177⟩,(R u32 Z1202 32),(R u57 Z2080 57),Z3328⟩,⟨⟨Z499,Z4137,Z499,Z499⟩,Z1429,(R u127 Z2416 127),Z3577⟩,⟨(R u79 Z812 79),(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2767,Z3792⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3981,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1073 85),(R u101 Z1937 101),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z334 79),Z4061,(R u79 Z334 79),(R u79 Z334 79)⟩,(R u57 Z1248 57),(R (R Z2195 u44 44) u59 59),Z3412⟩,⟨⟨(R u79 Z544 79),(R Z4165 u60 60),(R u79 Z544 79),(R u79 Z544 79)⟩,(R u21 Z1467 21),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z3645⟩,⟨(R Z908 u50 50),(R u114 Z1757 114),Z2813,Z3832⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4000,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1108 85),(R u101 Z1998 101),(R u127 Z3239 127)⟩,⟨⟨Z406,Z4096,Z406,Z406⟩,(R (R Z1314 u28 28) u58 58),(R u108 Z2268 108),Z3454⟩,⟨(R (R Z589 u28 28) u44 44),(R u32 Z1511 32),(R (R (R u114 Z2593 114) u116 116) u122 122),Z3690⟩,⟨Z946,Z1808,Z2869,Z3881⟩⟩,⟨⟨⟨Z146,Z4022,Z146,Z146⟩,(R u85 Z1166 85),Z2046,(R u127 Z3296 127)⟩,⟨⟨Z466,(R Z4117 u106 106),Z466,Z466⟩,(R (R Z1365 u28 28) u59 59),(R u101 Z2320 101),Z3517⟩,⟨(R u79 Z656 79),Z1553,(R (R Z2644 u116 116) u123 123),Z3755⟩,⟨Z985,(R Z1844 u44 44),(R Z2908 u116 116),Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3944 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1041 u116 116),Z1905,Z3105⟩,⟨⟨Z183,Z4046,Z183,Z183⟩,Z1218,(R Z2112 u106 106),Z3337⟩,⟨⟨Z516,Z4149,Z516,Z516⟩,Z1436,(R u79 Z2421 79),Z3612⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1677 1) 37),(R u114 Z2790 114),Z3817⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3985,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1078 21),(R u101 Z1941 101),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨⟨(R u79 Z346 79),Z4080,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u121 Z1271 121),(R u108 Z2201 108),Z3424⟩,⟨Z548,(R u85 Z1484 85),(R u108 Z2472 108),Z3653⟩,⟨Z923,Z1771,Z2838,Z3840⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4007,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1112 85),Z2019,(R u127 Z3251 127)⟩,⟨⟨(R u1 Z421 1),Z4100,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1328,(R u108 (R Z2272 u106 106) 108),Z3491⟩,⟨(R u108 Z595 108),(R u32 Z1515 32),Z2604,Z3710⟩,⟨Z959,Z1814,Z2878,Z3901⟩⟩,⟨⟨⟨Z155,Z4027,Z155,Z155⟩,(R u85 Z1171 85),Z2051,Z3304⟩,⟨⟨Z472,(R (R Z4121 u60 60) u106 106),Z472,Z472⟩,Z1372,(R (R Z2377 u78 78) u106 106),Z3524⟩,⟨(R (R Z694 u16 16) u46 46),(R u79 Z1591 79),Z2654,Z3759⟩,⟨Z995,(R u108 Z1849 108),(R u57 Z2923 57),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z3950 u78 78) u106 106),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u85 Z1060 85),(R u37 Z1911 37),(R u127 (R u121 Z3132 121) 127)⟩,⟨⟨Z189,Z4052,Z189,Z189⟩,Z1227,(R (R Z2141 u44 44) u58 58),Z3342⟩,⟨⟨Z528,Z4154,Z528,Z528⟩,(R Z1445 u96 96),(R u127 (R u79 Z2427 79) 127),Z3616⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1703 65) 101),Z2794,Z3824⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3992,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1083 21),(R u37 Z1969 37),Z3194⟩,⟨⟨(R Z378 u16 16),Z4084,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1282,(R u108 Z2254 108),Z3433⟩,⟨(R u79 Z555 79),(R u85 Z1493 85),Z2485,Z3660⟩,⟨(R u114 Z928 114),Z1782,Z2842,Z3868⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4011 u60 60),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 Z1131 21),Z2026,(R u127 (R Z3259 u123 123) 127)⟩,⟨⟨(R u65 Z441 65),Z4107,(R u65 Z441 65),(R u65 Z441 65)⟩,(R Z1338 u122 122),(R u37 Z2287 37),Z3501⟩,⟨(R u108 Z606 108),Z1519,(R Z2616 u59 59),Z3716⟩,⟨Z970,Z1825,(R Z2883 u64 64),(R Z3907 u106 106)⟩⟩,⟨⟨⟨Z159,(R Z4031 u60 60),Z159,Z159⟩,(R u32 Z1190 32),Z2056,Z3318⟩,⟨⟨Z476,Z4127,Z476,Z476⟩,(R Z1390 u123 123),Z2382,Z3564⟩,⟨(R u79 Z771 79),(R u127 Z1597 127),(R u37 (R u21 Z2716 21) 37),Z3763⟩,⟨(R Z1011 u28 28),(R Z1867 u116 116),(R u57 Z2927 57),(R Z3929 u106 106)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3955 u78 78),Z35,Z35⟩,(R u85 Z1065 85),(R u101 Z1933 101),(R u127 (R u121 Z3144 121) 127)⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4056,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1235,Z2188,Z3380⟩,⟨⟨(R u79 Z539 79),Z4158,(R u79 Z539 79),(R u79 Z539 79)⟩,(R u21 Z1452 21),(R (R (R Z2457 u16 16) u44 44) u46 46),Z3620⟩,⟨Z883,Z1727,(R u114 Z2798 114),Z3828⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3996 u106 106),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R Z3206 u122 122)⟩,⟨⟨Z402,Z4090,Z402,Z402⟩,(R (R Z1310 u28 28) u58 58),(R u108 Z2258 108),Z3439⟩,⟨Z565,(R u32 Z1503 32),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3666⟩,⟨Z941,Z1797,Z2855,Z3875⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4017,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u21 Z1144 21),Z2031,(R u127 Z3291 127)⟩,⟨⟨Z459,(R Z4111 u60 60),Z459,Z459⟩,Z1352,(R u101 Z2304 101),Z3510⟩,⟨Z612,(R (R Z1547 u78 78) u96 96),Z2636,Z3722⟩,⟨Z981,(R Z1839 u44 44),Z2894,Z3914⟩⟩,⟨⟨⟨Z163,Z4037,Z163,Z163⟩,(R u32 Z1197 32),(R u57 Z2067 57),Z3323⟩,⟨⟨Z480,Z4131,Z480,Z480⟩,Z1422,(R (R Z2408 u15 15) u63 63),Z3570⟩,⟨(R u79 Z775 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),(R u101 (R u85 Z2742 85) 101),Z3784⟩,⟨Z1017,(R u101 Z1890 101),(R u121 Z2940 121),Z3934⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3941 u78 78),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1038 u116 116),(R u101 Z1896 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z178,Z4043,Z178,Z178⟩,Z1205,(R u121 Z2102 121),Z3331⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4138 u60 60),(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,Z1430,(R u79 Z2417 79),Z3578⟩,⟨Z821,Z1659,Z2768,Z3810⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3982,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1938 101),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u79 Z335 79),(R Z4062 u60 60),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u57 Z1251 57),(R u108 Z2197 108),Z3415⟩,⟨(R u79 Z545 79),(R u85 Z1475 85),(R u108 Z2462 108),Z3649⟩,⟨Z920,(R Z1760 u106 106),(R Z2830 u63 63),Z3833⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4003,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1109 85),(R u101 Z2000 101),(R u127 Z3241 127)⟩,⟨⟨(R u1 Z408 1),(R Z4097 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1316,(R u108 Z2269 108),Z3456⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R u32 Z1512 32),Z2594,Z3691⟩,⟨Z953,Z1811,Z2871,Z3895⟩⟩,⟨⟨⟨Z149,(R Z4023 u106 106),Z149,Z149⟩,(R u85 Z1167 85),Z2047,(R u127 Z3298 127)⟩,⟨⟨Z469,(R Z4118 u106 106),Z469,Z469⟩,(R (R Z1366 u28 28) u59 59),Z2325,Z3519⟩,⟨(R u79 Z657 79),(R u32 Z1554 32),(R (R Z2645 u116 116) u123 123),Z3756⟩,⟨Z988,Z1845,Z2909,Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3945 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1044 21),(R u37 Z1906 37),(R u57 Z3111 57)⟩,⟨⟨Z184,(R Z4047 u60 60),Z184,Z184⟩,Z1220,(R (R (R Z2138 u44 44) u46 46) u58 58),Z3339⟩,⟨⟨Z520,Z4150,Z520,Z520⟩,Z1440,(R u127 (R u79 Z2424 79) 127),Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1678 1) 37),(R u114 Z2791 114),Z3820⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3986,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 Z1079 21),Z1958,Z3186⟩,⟨⟨(R Z349 u69 69),(R Z4081 u106 106),(R Z349 u69 69),(R Z349 u69 69)⟩,(R u121 Z1274 121),(R u108 Z2203 108),Z3427⟩,⟨(R u79 Z550 79),(R u85 Z1487 85),(R u108 Z2473 108),Z3654⟩,⟨(R u114 Z924 114),Z1773,Z2839,Z3854⟩⟩,⟨⟨⟨Z113,Z4008,Z113,Z113⟩,Z1128,Z2022,(R u127 Z3252 127)⟩,⟨⟨Z429,(R Z4103 u106 106),Z429,Z429⟩,Z1331,(R u108 (R Z2273 u106 106) 108),Z3495⟩,⟨(R u108 Z600 108),(R u32 Z1516 32),Z2610,Z3712⟩,⟨Z967,Z1817,(R Z2880 u64 64),Z3902⟩⟩,⟨⟨⟨Z156,Z4028,Z156,Z156⟩,Z1182,Z2052,Z3307⟩,⟨⟨Z473,(R Z4122 u106 106),Z473,Z473⟩,Z1381,(R (R Z2378 u78 78) u106 106),Z3525⟩,⟨(R (R Z697 u16 16) u46 46),(R u127 Z1592 127),Z2657,Z3760⟩,⟨Z999,(R u108 Z1853 108),(R u57 Z2924 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3951 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u85 Z1061 85),(R u37 Z1912 37),(R u121 Z3137 121)⟩,⟨⟨Z191,Z4053,Z191,Z191⟩,(R Z1229 u96 96),(R (R Z2142 u46 46) u58 58),Z3351⟩,⟨⟨Z532,Z4155,Z532,Z532⟩,(R Z1446 u96 96),(R u127 (R u79 Z2428 79) 127),Z3617⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1704 65) 101),Z2795,Z3825⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3993,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1085 21),(R u37 Z1972 37),Z3199⟩,⟨⟨(R Z379 u16 16),Z4085,(R Z379 u16 16),(R Z379 u16 16)⟩,Z1288,(R u108 Z2255 108),Z3434⟩,⟨(R u79 Z556 79),Z1496,Z2488,Z3661⟩,⟨(R u114 Z929 114),Z1785,(R u127 Z2849 127),Z3869⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4012 u60 60),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u21 Z1140 21),Z2028,(R u127 (R Z3260 u123 123) 127)⟩,⟨⟨(R u65 Z447 65),Z4108,(R u65 Z447 65),(R u65 Z447 65)⟩,(R Z1339 u122 122),(R u37 Z2290 37),Z3505⟩,⟨(R u108 Z607 108),Z1520,(R Z2618 u59 59),Z3718⟩,⟨Z971,Z1830,(R Z2884 u64 64),Z3908⟩⟩,⟨⟨⟨Z160,Z4032,Z160,Z160⟩,(R u32 Z1191 32),Z2057,Z3319⟩,⟨⟨Z477,Z4128,Z477,Z477⟩,(R Z1391 u123 123),Z2383,Z3566⟩,⟨(R u79 Z772 79),(R u127 (R u79 Z1598 79) 127),(R u37 (R u21 Z2719 21) 37),Z3764⟩,⟨(R Z1013 u28 28),(R u37 Z1875 37),(R u57 Z2928 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3957 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1066 85),(R u101 Z1934 101),(R u121 Z3150 121)⟩,⟨⟨Z300,Z4058,Z300,Z300⟩,(R u57 Z1239 57),(R (R Z2191 u44 44) u59 59),Z3397⟩,⟨⟨Z541,Z4159,Z541,Z541⟩,(R u21 Z1456 21),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z3632⟩,⟨Z894,(R Z1735 u50 50),Z2803,Z3829⟩⟩,⟨⟨⟨Z87,Z3997,Z87,Z87⟩,(R u85 Z1105 85),(R u101 Z1995 101),(R Z3207 u122 122)⟩,⟨⟨Z403,Z4092,Z403,Z403⟩,(R (R Z1311 u28 28) u58 58),(R u108 Z2259 108),Z3446⟩,⟨Z567,(R u32 Z1504 32),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3668⟩,⟨Z943,Z1799,Z2859,Z3876⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4018,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1156 85),Z2033,(R u127 Z3292 127)⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,Z1358,(R u101 Z2307 101),Z3512⟩,⟨Z618,(R (R Z1549 u78 78) u96 96),Z2639,Z3724⟩,⟨Z982,(R Z1840 u44 44),Z2900,(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z164,Z4038,Z164,Z164⟩,(R u32 Z1199 32),(R u57 Z2070 57),Z3325⟩,⟨⟨Z481,Z4134,Z481,Z481⟩,Z1423,(R u127 Z2411 127),Z3572⟩,⟨(R u79 Z776 79),(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R u101 (R u85 Z2745 85) 101),Z3786⟩,⟨Z1018,(R u101 Z1891 101),(R u121 Z2941 121),Z3935⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
