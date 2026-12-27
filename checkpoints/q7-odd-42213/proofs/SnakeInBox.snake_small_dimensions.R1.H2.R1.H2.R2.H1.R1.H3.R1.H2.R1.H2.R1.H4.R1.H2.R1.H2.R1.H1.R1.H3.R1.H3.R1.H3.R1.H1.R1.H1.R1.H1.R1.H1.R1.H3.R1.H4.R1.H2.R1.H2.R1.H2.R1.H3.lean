import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
private def s2720983 : Store4 := (node (node (node (node (node (lf 155655) (lf 1630279) (lf 13577312604388730732592) (lf 126456722931776)) (node (lf 696325) (lf 7583965263) (lf 3457297) (lf 696325)) (node (lf 876589) (lf 121510733455517) (lf 3391829) (lf 876589)) (node (lf 16644571316) (lf 13208364209916567142438) (lf 3473791) (lf 16644571316))) (node (node (lf 4764803079) (lf 7046995977) (lf 2039989) (lf 16913031292)) (node (lf 1270046982634954770) (lf 1080978823360118928) (lf 3227943) (lf 1270046982634954770)) (node (lf 4228259887) (lf 123710025195735) (lf 3293535) (lf 4228259887)) (node (lf 68723570810925) (lf 136904835916005) (lf 1376419) (lf 68723570810925))) (node (node (lf 9887652997286160605188) (lf 1053962173398220994) (lf 68726792364093) (lf 131955757547606)) (node (lf 10403111055) (lf 122060287959238) (lf 3408183) (lf 10403111055)) (node (lf 62126769446957) (lf 1843297) (lf 3424615) (lf 62126769446957)) (node (lf 8523341871) (lf 68727060930605) (lf 17046986878) (lf 8523341871))) (node (node (lf 7674566190327676371080) (lf 6375989319) (lf 3162371) (lf 138553901154406)) (node (lf 303139) (lf 122060556427418) (lf 3522881) (lf 303139)) (node (lf 483379) (lf 59930162274341) (lf 3391859) (lf 483379)) (node (lf 175926223011888) (lf 110621361578709332567638062) (lf 116560312827956) (lf 175926223011888)))) (node (node (node (lf 1597573) (lf 5839052807) (lf 1085498367650955440) (lf 16644571200)) (node (lf 188435) (lf 62128917192781) (lf 3424537) (lf 188435)) (node (lf 1433773) (lf 139103322218653) (lf 3539285) (lf 1433773)) (node (lf 12819325083) (lf 130857454854342) (lf 116557896908816) (lf 12819325083))) (node (node (lf 4765048839) (lf 1477237857751433224) (lf 1876181) (lf 125358553464916)) (node (lf 14698127515) (lf 5839151123) (lf 3244331) (lf 14698127515)) (node (lf 7449600047) (lf 140202833862871) (lf 3440993) (lf 7449600047)) (node (lf 106115557073053) (lf 132506789388457) (lf 1335363) (lf 106115557073053))) (node (node (lf 95118293049477) (lf 6241755205) (lf 14020088513050138345532) (lf 15033262176)) (node (lf 999903581619568790) (lf 136903762043093) (lf 3522871) (lf 999903581619568790)) (node (lf 106114751783081) (lf 193520556818512) (lf 3211631) (lf 106114751783081)) (node (lf 12953575599) (lf 110016824881924623630434348) (lf 14228455508) (lf 12953575599))) (node (node (lf 188435) (lf 7449731087) (lf 3252619) (lf 2031851)) (node (lf 55528894341157) (lf 68725718605909) (lf 3424585) (lf 55528894341157)) (node (lf 4094074917) (lf 13134568224772871192612) (lf 3219847) (lf 4094074917)) (node (lf 581699) (lf 132507192058031) (lf 126455917625396) (lf 581699)))) (node (node (node (lf 1597587) (lf 127008023109831) (lf 1007667) (lf 15033983072)) (node (lf 712727) (lf 62128917192721) (lf 3244315) (lf 712727)) (node (lf 3288703013) (lf 69825498701915) (lf 3473751) (lf 3288703013)) (node (lf 35738222026781) (lf 1071984270166769830) (lf 98966515908636) (lf 35738222026781))) (node (node (lf 1122313) (lf 12175328519692063703106) (lf 16712016089) (lf 131955623329876)) (node (lf 846764701413228684) (lf 120960776315076) (lf 3211569) (lf 846764701413228684)) (node (lf 12819226791) (lf 17114603743) (lf 3539297) (lf 12819226791)) (node (lf 9298010295745849426076) (lf 876643) (lf 15033720928) (lf 9298010295745849426076))) (node (node (lf 9731956871) (lf 14027432133) (lf 1720444884832075838) (lf 139653010145376)) (node (lf 12953329821) (lf 136354476007638) (lf 3309885) (lf 12953329821)) (node (lf 106114751766673) (lf 1013431976714764448) (lf 3342703) (lf 106114751766673)) (node (lf 17114325167) (lf 69826572574823) (lf 1925288) (lf 17114325167))) (node (node (lf 10335994003) (lf 16040730831) (lf 3350935) (lf 138554572243056)) (node (lf 3154436103) (lf 68725987057741) (lf 3244363) (lf 3154436103)) (node (lf 170428463464486) (lf 61029942616135) (lf 3441021) (lf 170428463464486)) (node (lf 1630403) (lf 140203773452463) (lf 16644472884) (lf 1630403)))) (node (node (node (lf 303109) (lf 5436399685) (lf 1666398938913718322) (lf 16107044931)) (node (lf 14429642887) (lf 132506252353741) (lf 3227941) (lf 14429642887)) (node (lf 7315234853) (lf 69825364451415) (lf 3178845) (lf 7315234853)) (node (lf 68723839311925) (lf 7047274597) (lf 126454307012636) (lf 68723839311925))) (node (node (lf 73733) (lf 1695939) (lf 8523833435) (lf 123159664394326)) (node (lf 990895282651873420) (lf 1540282755446358038) (lf 3391797) (lf 990895282651873420)) (node (lf 1450033) (lf 140202699579599) (lf 3424613) (lf 1450033)) (node (lf 4362592303) (lf 1941613) (lf 16107462768) (lf 4362592303))) (node (node (lf 11745222791) (lf 15906480269) (lf 17114710206) (lf 139653278580836)) (node (lf 15101075617) (lf 6241869907) (lf 3408193) (lf 15101075617)) (node (lf 132503030800529) (lf 6913040483) (lf 3457393) (lf 132503030800529)) (node (lf 1441187619047702576) (lf 69826572574767) (lf 17047027838) (lf 1441187619047702576))) (node (node (lf 237573) (lf 16040714383) (lf 3547567) (lf 237573)) (node (lf 127005338443943) (lf 68725718491165) (lf 3490125) (lf 127005338443943)) (node (lf 1396149972701069334) (lf 61029808136231) (lf 3359103) (lf 1396149972701069334)) (node (lf 6778560517) (lf 62129856716849) (lf 116561118134336) (lf 6778560517))))) (node (node (node (node (lf 9518817198302440767492) (lf 5839118407) (lf 1085498367919587536) (lf 12885778496)) (node (lf 696373) (lf 62128917192783) (lf 3277077) (lf 696373)) (node (lf 483375) (lf 139103053766813) (lf 3424597) (lf 483375)) (node (lf 4228358203) (lf 13208364209366475784230) (lf 3506559) (lf 4228358203))) (node (node (lf 1543626759) (lf 1477237857751449668) (lf 2072805) (lf 17047249022)) (node (lf 1270064574820999186) (lf 5839167571) (lf 3309863) (lf 1270064574820999186)) (node (lf 7449485359) (lf 140202833862875) (lf 3318163) (lf 7449485359)) (node (lf 95509714816837451367415836) (lf 136905372803303) (lf 12080021539) (lf 95509714816837451367415836))) (node (node (lf 86321394720901) (lf 1679437) (lf 1711436586065690716) (lf 16644751446)) (node (lf 12819062935) (lf 122060287959190) (lf 3424567) (lf 12819062935)) (node (lf 62126769446929) (lf 53332690051153) (lf 3457383) (lf 62126769446929)) (node (lf 11732696719620923932718) (lf 68726792429645) (lf 12080971828) (lf 11732696719620923932718))) (node (node (lf 7674638256168252850316) (lf 7449731143) (lf 3187075) (lf 139653412798566)) (node (lf 319523) (lf 1810525) (lf 3547567) (lf 319523)) (node (lf 417811) (lf 13134568226422340206660) (lf 3252619) (lf 417811)) (node (lf 12953559217) (lf 110621361574202983892762670) (lf 117659824472116) (lf 12953559217)))) (node (node (node (lf 1335431) (lf 6912794631) (lf 1085497268139327664) (lf 14227767363)) (node (lf 5838659603) (lf 7584096337) (lf 3473689) (lf 5838659603)) (node (lf 1532079) (lf 121510330736797) (lf 3359063) (lf 1532079)) (node (lf 104466222637210) (lf 130857454854310) (lf 123154966773776) (lf 104466222637210))) (node (node (lf 13355901063) (lf 647245) (lf 1876149) (lf 126458065109076)) (node (lf 120409073885339) (lf 1744981) (lf 3260715) (lf 120409073885339)) (node (lf 7449468943) (lf 15101321431) (lf 3473761) (lf 7449468943)) (node (lf 139101174472861) (lf 136905372803241) (lf 14227767331) (lf 139101174472861))) (node (node (lf 112711552966797) (lf 7315497029) (lf 1711436585126035516) (lf 15772418144)) (node (lf 999903581619568782) (lf 136904298930391) (lf 3359035) (lf 999903581619568782)) (node (lf 97318524493969) (lf 193520556802128) (lf 3244399) (lf 97318524493969)) (node (lf 140200686117039) (lf 132507057823949) (lf 15033761888) (lf 140200686117039))) (node (node (lf 221203) (lf 100949364644900102929432590) (lf 3260675) (lf 16912449643)) (node (lf 10773132750418740527108) (lf 68725718605853) (lf 3457353) (lf 10773132750418740527108)) (node (lf 1387141674136125476) (lf 13134568226422339960868) (lf 3375485) (lf 1387141674136125476)) (node (lf 680003) (lf 140203907735759) (lf 12080472116) (lf 680003)))) (node (node (node (lf 873787397950718084) (lf 127008023044231) (lf 811091) (lf 15302418532)) (node (lf 5838659603) (lf 132506252353743) (lf 3293467) (lf 5838659603)) (node (lf 4094042157) (lf 53332690001999) (lf 3490135) (lf 4094042157)) (node (lf 68723839311931) (lf 130857387475110) (lf 105563585773596) (lf 68723839311931))) (node (node (lf 1140924423) (lf 1695949) (lf 8523849851) (lf 16644735060)) (node (lf 990879889489084556) (lf 1761367) (lf 3309873) (lf 990879889489084556)) (node (lf 16040583343) (lf 140202699612375) (lf 3228003) (lf 16040583343)) (node (lf 1564735) (lf 1007723) (lf 15302156388) (lf 1564735))) (node (node (lf 113809185431687) (lf 14832771277) (lf 1720444884831944766) (lf 126459138850916)) (node (lf 15100813469) (lf 136354476007636) (lf 3277119) (lf 15100813469)) (node (lf 132504104607917) (lf 1013431976714698912) (lf 3375473) (lf 132504104607917)) (node (lf 1144019871287689390) (lf 62129856897103) (lf 16107503728) (lf 1144019871287689390))) (node (node (lf 237587) (lf 14027448463) (lf 3416479) (lf 16913465468)) (node (lf 6912598055) (lf 68725987057693) (lf 3293515) (lf 6912598055)) (node (lf 170428463464470) (lf 61029942616103) (lf 3473789) (lf 170428463464470)) (node (lf 1613893) (lf 8855513644349823500462) (lf 138550545711156) (lf 1613893)))) (node (node (node (lf 4630814725) (lf 4765294601) (lf 2072825) (lf 16107724912)) (node (lf 117657878806662) (lf 123709085556881) (lf 3309861) (lf 117657878806662)) (node (lf 15906250925) (lf 69825364418639) (lf 3277149) (lf 15906250925)) (node (lf 35738221912093) (lf 7584161895) (lf 16644276252) (lf 35738221912093))) (node (node (lf 139273) (lf 1794255) (lf 8523833403) (lf 125358687682646)) (node (lf 990895282853224588) (lf 1540278906820018198) (lf 3473717) (lf 990895282853224588)) (node (lf 35737416622097) (lf 14967038159) (lf 3457381) (lf 35737416622097)) (node (lf 8523358271) (lf 68727060930661) (lf 2031651) (lf 8523358271))) (node (node (lf 44533509398537) (lf 1695823) (lf 17114579134) (lf 15435915366)) (node (lf 106113677893777) (lf 8255152219) (lf 3440961) (lf 106113677893777)) (node (lf 132504104607889) (lf 106993846205060452603936802) (lf 3482023) (lf 132504104607889)) (node (lf 1441187619047702576) (lf 69826438291535) (lf 105565196386356) (lf 1441187619047702576))) (node (node (lf 434205) (lf 8781650092566125265038) (lf 3383707) (lf 434205)) (node (lf 127004935774343) (lf 105180088500219139439820828) (lf 3359055) (lf 127004935774343)) (node (lf 12953493673) (lf 13208364209916567371846) (lf 3383707) (lf 12953493673)) (node (lf 55531042086981) (lf 13577312605488510992464) (lf 117660629778496) (lf 55531042086981))))) (node (node (node (node (lf 1106053) (lf 6912860231) (lf 1085498367919587504) (lf 15772155968)) (node (lf 10182981059645553131524) (lf 6510223437) (lf 3375385) (lf 10182981059645553131524)) (node (lf 876591) (lf 123709890928797) (lf 3473749) (lf 876591)) (node (lf 4094124083) (lf 128108608413863) (lf 3539327) (lf 4094124083))) (node (node (lf 2617368583) (lf 1477237857080344584) (lf 2072789) (lf 117661971955796)) (node (lf 10537361555) (lf 6107603027) (lf 3162411) (lf 10537361555)) (node (lf 4228243495) (lf 15101321435) (lf 3375457) (lf 4228243495)) (node (lf 106115557187741) (lf 132506789404841) (lf 12080930868) (lf 106115557187741))) (node (node (lf 95118293082253) (lf 6241787981) (lf 1711436586065690684) (lf 138552827412566)) (node (lf 855771900466610318) (lf 118761685827734) (lf 3473719) (lf 855771900466610318)) (node (lf 11215908654132681342992) (lf 1585320401457348688) (lf 3539303) (lf 11215908654132681342992)) (node (lf 12953575611) (lf 68726792429613) (lf 1376323) (lf 12953575611))) (node (node (lf 7674638256168252850312) (lf 5302181903) (lf 3195139) (lf 16107044971)) (node (lf 811043) (lf 53332555817045) (lf 3375433) (lf 811043)) (node (lf 1482805) (lf 13134568226422340206628) (lf 3449251) (lf 1482805)) (node (lf 869299194305052832) (lf 140203907735783) (lf 123157382692916) (lf 869299194305052832)))) (node (node (node (lf 1597575) (lf 56630687948871) (lf 1007715) (lf 14228676692)) (node (lf 188423) (lf 6510223377) (lf 3490073) (lf 188423)) (node (lf 1053944579064430754) (lf 1826911) (lf 3408215) (lf 1053944579064430754)) (node (lf 1548349) (lf 1071984270166769830) (lf 16644177936) (lf 1548349))) (node (node (lf 13356032135) (lf 745549) (lf 1745077) (lf 14227955796)) (node (lf 1286173) (lf 6241820741) (lf 3309867) (lf 1286173)) (node (lf 11879702695) (lf 140202833862863) (lf 3490145) (lf 11879702695)) (node (lf 103915996946589) (lf 893035) (lf 14228414548) (lf 103915996946589))) (node (node (lf 918828891648401540) (lf 7315628109) (lf 2089087) (lf 131956428636256)) (node (lf 999903581619536014) (lf 123159866687700) (lf 3391803) (lf 999903581619536014)) (node (lf 106114751783057) (lf 1013431976714764496) (lf 3285391) (lf 106114751783057)) (node (lf 17114341567) (lf 9298226494919463764140) (lf 15302197348) (lf 17114341567))) (node (node (lf 1812127763) (lf 14027448519) (lf 3293443) (lf 17046683755)) (node (lf 10773348923200854310916) (lf 53332555767885) (lf 3162443) (lf 10773348923200854310916)) (node (lf 4228276263) (lf 1892455) (lf 3391869) (lf 4228276263)) (node (lf 811075) (lf 140203907735727) (lf 15772057652) (lf 811075)))) (node (node (node (lf 1089541) (lf 963883583311200390) (lf 811059) (lf 15436636262)) (node (lf 5838659591) (lf 123709085573265) (lf 3326235) (lf 5838659591)) (node (lf 3288702989) (lf 69825498701911) (lf 3539287) (lf 3288702989)) (node (lf 68723570860085) (lf 1908841) (lf 116558702215196) (lf 68723570860085))) (node (node (lf 1140924423) (lf 1679555) (lf 8389615707) (lf 138552693194836)) (node (lf 990895282853224602) (lf 52232641470535) (lf 3326257) (lf 990895282853224602)) (node (lf 16040452239) (lf 14967070935) (lf 3375461) (lf 16040452239)) (node (lf 4362592315) (lf 1941739) (lf 15436374118) (lf 4362592315))) (node (node (lf 11745239183) (lf 15906513101) (lf 1720444884026638398) (lf 15301697636)) (node (lf 12953329809) (lf 1794139) (lf 3350935) (lf 12953329809)) (node (lf 106114751733905) (lf 1013431976446263456) (lf 3408241) (lf 106114751733905)) (node (lf 1581121) (lf 62129856897071) (lf 2031784) (lf 1581121))) (node (node (lf 434195) (lf 14966972615) (lf 3449251) (lf 17047683198)) (node (lf 6912532487) (lf 68725718556749) (lf 3342667) (lf 6912532487)) (node (lf 170427658059798) (lf 57731273252903) (lf 3506557) (lf 170427658059798)) (node (lf 6778626117) (lf 1974385) (lf 139650057355316) (lf 6778626117)))) (node (node (node (lf 1105927) (lf 5436399625) (lf 2040037) (lf 2031683)) (node (lf 188425) (lf 132505178579089) (lf 3326245) (lf 188425)) (node (lf 15906218125) (lf 12913153249393756520526) (lf 3342685) (lf 15906218125)) (node (lf 68723839311917) (lf 7584161893) (lf 138548935098396) (lf 68723839311917))) (node (node (lf 92918464454791) (lf 1925327) (lf 2072701) (lf 126458199326806)) (node (lf 12819112091) (lf 1540282755446259734) (lf 3522869) (lf 12819112091)) (node (lf 62126769446959) (lf 17114587351) (lf 3359079) (lf 62126769446959)) (node (lf 69823350956079) (lf 62129722662989) (lf 2031779) (lf 69823350956079))) (node (node (lf 10035389090457605750792) (lf 6376005711) (lf 140203706269886) (lf 131956831289446)) (node (lf 123705863938193) (lf 6376087635) (lf 3473729) (lf 123705863938193)) (node (lf 434227) (lf 1876069) (lf 3539313) (lf 434227)) (node (lf 175926223028284) (lf 69826438291503) (lf 12080144436) (lf 175926223028284))) (node (node (lf 696349) (lf 1712209) (lf 3293453) (lf 696349)) (node (lf 783718705347707014) (lf 123709890978005) (lf 3457359) (lf 783718705347707014)) (node (lf 16711590057) (lf 13208364209916567371814) (lf 3408255) (lf 16711590057)) (node (lf 117111747289221) (lf 13577312605488510992432) (lf 123158187999296) (lf 117111747289221))))) (node (node (node (node (lf 1335429) (lf 6912925767) (lf 8892402629997261095088) (lf 131954281152576)) (node (lf 1237015) (lf 7583965261) (lf 3408153) (lf 1237015)) (node (lf 10994736881380318609442) (lf 123709890863261) (lf 3490133) (lf 10994736881380318609442)) (node (lf 94905178124558541550665754) (lf 131407143297191) (lf 98965710602256) (lf 94905178124558541550665754))) (node (node (lf 2617434119) (lf 1477237857751449608) (lf 2072757) (lf 123159530176596)) (node (lf 12550643867) (lf 6107619411) (lf 3195179) (lf 12550643867)) (node (lf 7449468967) (lf 123710025162959) (lf 3408225) (lf 7449468967)) (node (lf 103916399665309) (lf 136904835915945) (lf 12886237248) (lf 103916399665309))) (node (node (lf 112710479126669) (lf 7315529805) (lf 1711436586065559612) (lf 126458870415456)) (node (lf 999887088542466190) (lf 123709622509781) (lf 3506487) (lf 999887088542466190)) (node (lf 11216124826914795126800) (lf 193520556818524) (lf 3309933) (lf 11216124826914795126800)) (node (lf 140200686117051) (lf 68726792233005) (lf 1597608) (lf 140200686117051))) (node (node (lf 7674638256168252833928) (lf 7449862223) (lf 3227907) (lf 2031723)) (node (lf 1368227) (lf 68725987057755) (lf 3408201) (lf 1368227)) (node (lf 3557187621) (lf 13134550210374361710628) (lf 3187075) (lf 3557187621)) (node (lf 1597507) (lf 132507192058063) (lf 125356405981236) (lf 1597507)))) (node (node (node (lf 1335443) (lf 56630687883271) (lf 1007699) (lf 14362894422)) (node (lf 5838659591) (lf 7583965201) (lf 3522841) (lf 5838659591)) (node (lf 1417261) (lf 53332690034775) (lf 3424599) (lf 1417261)) (node (lf 35738222026805) (lf 127558852591782) (lf 138548129792016) (lf 35738222026805))) (node (node (lf 7305658333200028598407) (lf 745551) (lf 2040041) (lf 15772319828)) (node (lf 103914386186381) (lf 1531274456545771588) (lf 3326251) (lf 103914386186381)) (node (lf 12819243183) (lf 15101321423) (lf 3514795) (lf 12819243183)) (node (lf 139100905971869) (lf 909419) (lf 14362632278) (lf 139100905971869))) (node (node (lf 1216014783430647814) (lf 100344827939109294114897932) (lf 1720444884832075870) (lf 16644833376)) (node (lf 10805813393) (lf 136354006221012) (lf 3277117) (lf 10805813393)) (node (lf 97318390276241) (lf 8302034753247350751392) (lf 3309935) (lf 97318390276241)) (node (lf 17114325179) (lf 1957999) (lf 1376363) (lf 17114325179))) (node (node (lf 10403111059) (lf 14966989007) (lf 3326211) (lf 16644964464)) (node (lf 1368103) (lf 68725987057749) (lf 3195211) (lf 1368103)) (node (lf 4228177943) (lf 57731273482279) (lf 3416479) (lf 4228177943)) (node (lf 1614019) (lf 140203773452495) (lf 131953475846196) (lf 1614019)))) (node (node (node (lf 73733) (lf 1035941177349128326) (lf 679987) (lf 1597547)) (node (lf 14429642899) (lf 132505178595473) (lf 3178789) (lf 14429642899)) (node (lf 7315267629) (lf 69825498701903) (lf 3391835) (lf 7315267629)) (node (lf 35738221977645) (lf 62129454243941) (lf 123155772080156) (lf 35738221977645))) (node (node (lf 73735) (lf 1794253) (lf 8389615675) (lf 139652204838996)) (node (lf 8117414157133615939724) (lf 1540282755446358086) (lf 3375413) (lf 8117414157133615939724)) (node (lf 8781505959783715618958) (lf 17114587355) (lf 3391845) (lf 8781505959783715618958)) (node (lf 69823350956091) (lf 1958123) (lf 1335403) (lf 69823350956091))) (node (node (lf 13892722831) (lf 14027432077) (lf 17114710238) (lf 16644866148)) (node (lf 15100813457) (lf 6376104027) (lf 3375425) (lf 15100813457)) (node (lf 132504104607913) (lf 1013430876934635680) (lf 3441009) (lf 132504104607913)) (node (lf 35738356260913) (lf 69826572574799) (lf 16912810108) (lf 35738356260913))) (node (node (lf 696339) (lf 16040714439) (lf 3514795) (lf 139654889193596)) (node (lf 10847144907794593103878) (lf 68725718556701) (lf 3457357) (lf 10847144907794593103878)) (node (lf 170428463366166) (lf 61029808365607) (lf 3539325) (lf 170428463366166)) (node (lf 6778691653) (lf 62129856946225) (lf 13087801408) (lf 6778691653)))) (node (node (node (lf 2617319431) (lf 5436383241) (lf 2040021) (lf 2031811)) (node (lf 18790662152) (lf 132506252353681) (lf 3211559) (lf 18790662152)) (node (lf 3288719399) (lf 12913288357932669026382) (lf 3211615) (lf 3288719399)) (node (lf 68723839311901) (lf 132506789404901) (lf 1376291) (lf 68723839311901))) (node (node (lf 92918464454789) (lf 1794243) (lf 68727732019293) (lf 15772336214)) (node (lf 12819112087) (lf 12617996332616565440534) (lf 3359031) (lf 12819112087)) (node (lf 35737416605713) (lf 17114587343) (lf 3408231) (lf 35737416605713)) (node (lf 8523341883) (lf 68727060930637) (lf 16912769148) (lf 8523341883))) (node (node (lf 6493974569610265067656) (lf 7449747535) (lf 140203706269886) (lf 16644882534)) (node (lf 123708011454621) (lf 104576584825608357357961242) (lf 3506497) (lf 123708011454621)) (node (lf 3557187603) (lf 59930430971941) (lf 3359091) (lf 3557187603)) (node (lf 175926223028272) (lf 110620845065368920025317422) (lf 13087703092) (lf 175926223028272))) (node (node (lf 434181) (lf 6510223439) (lf 3244303) (lf 434181)) (node (lf 385069) (lf 123709890977949) (lf 3375445) (lf 385069)) (node (lf 16711688361) (lf 13208337187768711561254) (lf 3441023) (lf 16711688361)) (node (lf 1026932878448541828) (lf 13577312605488242360368) (lf 125357211287616) (lf 1026932878448541828))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x14a233cc207056d 0x114a33dc4890aca 0xa8c15c467d8866 0x110c20782ae8cff) (w 0x71c0e5810c8d03 0x72e2078452838f 0x1554341c56f0a6d 0x11ec28582bc8d0b)) (q (w 0xb02343c09f090a 0x15ec28546898672 0x12fa346c4e50d17 0x15bc2b6468f8af6) (w 0x3b2349c5270d23 0xc2308463092e 0x118e1e8845088c3 0x1a56229841102e5))) (q (q (w 0x11d423b857f098e 0xae223bc50f0a26 0x5740b94697882e 0x1a6e2bd85788d33) (w 0x110c34ec6910aa9 0x106c2f9469f87f6 0x19ca351c5f10d43 0x1a9e21086a5884e)) (q (w 0x7160e281c90219 0x1aa6285857b09fd 0x1aae32780d90c11 0x157e23d855f0831) (w 0x13ba356c56f09b1 0x15ec29246af8ad2 0xd24359c5790d63 0x36419883508d6b)))) (q (q (q (w 0x1ae60e6845a8d6f 0x1aee2a1855b0a21 0x142a35ec56f0a01 0x149c1a546b18d62) (w 0x14b6297852c8d7f 0x1ab425c46c189be 0x1b16219844e8d87 0x113a363c5650a05)) (q (w 0x1b2e15b86c9881e 0x114a366c43308a1 0x1b4621986cf8376 0x77a369c57b09ad) (w 0x15e423d86d589ae 0x1b6634784d68daf 0x1a8236dc57b0aa5 0x1b640ef46a18842))) (q (q (w 0x1b7e21286328dbb 0x55c20246e18836 0x12b429184f28dc7 0x1b2a372c1070462) (w 0x12ba132c26504d2 0x332134c10708e2 0xf4422a44af839a 0x1b9e2b784b88d97)) (q (w 0x187e2de861f0025 0x1ba629d855b0a09 0x1152369c6d30af1 0x14bc28346d78dae) (w 0x14f62bd853c8a0f 0x41a375c43908a5 0x1b6c2bc44ad895a 0x12ba376c4510db7))))) (q (q (q (q (w 0xae2257c0d90662 0x1b640ee46ef8396 0x11ec25f81748de3 0x1bd62b285708de7) (w 0x5c237bc68f0ad5 0x1bc40b846f98376 0x1ab42b646fb8376 0x152237ec1dd0d5b)) (q (w 0x1bfe1ef82310d5e 0x15fc287c5650a1d 0x13a2381c2b70e03 0x1c1e29487058aca) (w 0x15942614709844e 0x111a386c57f0e17 0x1c461a5870f8d26 0xd92389c15d02d5))) (q (q (w 0xc0c1704715881a 0x6ec0ef43038152 0x1c660ae81708e2f 0x74a38dc6b308a5) (w 0x62606680c70312 0xd8a0e9c47108dd 0x140429b82af0826 0x14bc289446f88e6)) (q (w 0xd1a289c4c708e3 0xadc285847b0a4a 0x1ae03580a08a17 0x111a050c1bb0e31) (w 0xa2c1a445378866 0x1c7e349834a8e3b 0x1b040ee47218886 0x7c410a46c1868e)))) (q (q (q (w 0xb419e8275042b 0x1c8e37e844684eb 0xd2a361c6c303b9 0x1c9e29387258516) (w 0x9d61c3827508ad 0x100a387c70f068d 0x115a08dc4090236 0x12fc38c4729867a)) (q (w 0x6640ee84d708f6 0x100c08d83cc8e57 0x100e35684448237 0x1bee0ae81990df5) (w 0xaf4396c51302e9 0x1112397c09102ba 0xfdc22247318782 0x178437d85f887ef))) (q (q (w 0x1bee077817d02fe 0x1722247c479091d 0x9d420f86370df6 0xa4614883488df7) (w 0xee41dd86e30bdd 0xeec20285ee8dc7 0x7dc15747338772 0x6ec0b884170e6b)) (q (w 0x3bc261817f0bb6 0x1c5a261c42105de 0x1b8c39985db0272 0x10cc26d85710886) (w 0x1cce03e85908dc7 0x1b8c23a85030985 0xe1c1c284210bea 0x10742f3447585de)))))) (q (q (q (q (q (w 0x15c223ac4750987 0x119c00145038d8e 0x20c23a446788d2 0x9541e6446982fa) (w 0x1c8212ac4050812 0x9542e9828b0776 0x10cc07e8109025a 0x10f407385d10bb2)) (q (w 0xb420e82ef0b9a 0x1bec2348387070a 0x7dc2f3412d84ea 0x92e125844284eb) (w 0x2da1c2c4790991 0x11e425e40b7814e 0x17fc0bf85cc880b 0x11d60bf85c288d3))) (q (q (w 0x88a25ec7070695 0x12a408344c98516 0x173620683628953 0x432278c4f10461) (w 0x112a0d3c1ad034e 0x103c22345ff8d5a 0x11cc280856d055e 0x14062ad855888e7)) (q (w 0x15661a584010a56 0x15b61a587070445 0x88a356c0830be5 0x1762363c1f7073a) (w 0xb822ecc5f502fa 0x1bee19b86e38152 0x17ce2f9817d0bad 0x12e625c856f090d)))) (q (q (q (w 0x1572390c68309cd 0x11e6270840108f2 0x122c275c55b09d5 0x1cce04187328e6f) (w 0x1be439cc4110d9d 0x11ee23d84bf0af2 0x77a25fc0430175 0x29c0c5457989b6)) (q (w 0x175c0be86ac8317 0x1ab6096841b0baf 0x122237cc72d0575 0x1cee26d84898aca) (w 0x5d21fcc3f90691 0x27a39ec2bb082e 0x1c8a39dc1e10e76 0x18d239fc4330376))) (q (q (w 0x4b620d86ad025a 0x2ea356c0a50169 0x1ac41a447418092 0x1cdc04f46b1857a) (w 0x1d0e0e7845e8e6f 0x1ac2096c41f0259 0x2a405a47458516 0x1b0e361816a8e8f)) (q (w 0x11123a4c3bb0885 0x147a3a5c3c10342 0xaea357c2310d5e 0x5e60bc85138a26) (w 0x39c07e813108b1 0x1b640bb40e7805a 0xcc422b40fd83be 0x1cbc2f24131870e))))) (q (q (q (q (w 0x115c18681310c72 0x39c0be820101de 0x189a073c387025a 0x1ca407341318106) (w 0x20c31b40e7870e 0x17662ec841f070f 0x9b41a740e781ce 0x1b6628182ae8c73)) (q (w 0x782394c1f70896 0x1bb41fe474d833e 0x1d3e16085e28ddb 0x1d4615d841306f5) (w 0x113a3a9c28f044d 0x15942bf475587a2 0xe3e1d0838e8eaf 0x14e23acc0450175))) (q (q (w 0x1d6e22286f58dea 0xb023aec3270581 0x6a4086475f8642 0xcc422d41a5834a) (w 0x1d8e39082248ec3 0x1d961ed83dd0dc9 0x155a3b3c68d0449 0x159429c45578aca)) (q (w 0x1ba637483628a73 0x150a3abc7570a81 0xcac1aa45438ab6 0xa4c19383548ed3) (w 0x1db618383568ed7 0xdaa3b7c3bb0889 0x156c29d4771843e 0x13a62ab84e88a77)))) (q (q (q (w 0x155e31582a30c79 0x10023b9c2070c81 0x8a234ec4430d3a 0x74c0014775851e) (w 0x1a76219869c83a7 0x13823bbc35906f9 0xa3c20044e189c6 0x1de614f806689c7)) (q (w 0x1dee103835906fd 0x6c22a0c5650a81 0x89a084c1090216 0x6cc22d410b8d1a) (w 0x159620881730363 0x1df608681cf08b5 0x85a1dbc3b707e5 0x7bc0ff421783e2))) (q (q (w 0x7fe1da83cc83df 0x3da1dac3ad0791 0x38407540e381c6 0x3de1d783e081d7) (w 0xf7a1e4c3af07c5 0xec41ad43cd875e 0x3b607080ec86b7 0x9921efc3990ef5)) (q (w 0xebc3b242658636 0x386070846087c3 0xa1f1c46d0005 0x11ac00143f388ca) (w 0x118625281068007 0x41a232c4a7020d 0x132c0c341078956 0x61e266818688d7))))))) (q (q (q (q (q (q (w 0x8c2236c4ed0461 0x13cc11844a589de 0x8c627a8230894f 0x93a255c4f9049d) (w 0x13ec135424f89ee 0x9ae27e826a8997 0xd6a16fc51705bd 0x158420c435b8a66)) (q (w 0x11ae2bd846a8833 0x61a265c57b0995 0x15bc16f41878ade 0x10662b7841885bf) (w 0x93a240c55b0901 0x156c135424f8ab6 0x1236297848c84d7 0x1182255c52f0955))) (q (q (w 0x159c23644618ace 0xfce2b483f288db 0x1292232c56908c9 0x158c24c44a58ad2) (w 0x12862b184a08933 0xa1adc56306b5 0x153408340038a9a 0x11f6291847c820f)) (q (w 0x1482249c5230925 0x148c1f144cd8a46 0x129e29184a687c7 0x125224ec4d50939) (w 0x135425a449589aa 0x8e611c8012896b 0x4a26ac6170025 0x7c400941e783ce)))) (q (q (q (w 0x8d611a801283e3 0x4a11fc23f0025 0x184c00944ed8b8e 0x13ce306801289df) (w 0x4a27ac5f70025 0x188c00944f78c42 0x13ee30d801289f3 0x4a27ec60f0025)) (q (w 0x184400945178c2a 0x4e2ef80128a43 0x902008c0110481 0x3412040098012) (w 0x9062db84d4801b 0xd6a0f3c5a903cd 0x168427640e581ca 0x13562d984ee86b7))) (q (q (w 0x13d2276c5ad09e5 0x16fc27b44ef8b4e 0x13d62e084f889e7 0x13f227bc5b909f5) (w 0x16d428b44f98b5e 0x13f62d8852089f7 0x187a009c5a50025 0x19a4004800d0022)) (q (w 0x14861c281728a2f 0xeec27145238b0a 0x81c2f444e38286 0xaa410484668a5f) (w 0x1642299c2b9057a 0xd322a6c199033e 0x11dc33f455b8526 0x12f625e82288ac3))))) (q (q (q (q (w 0x5460a8814d0219 0x1baa2b1c08908cd 0xa2411845678622 0x1b405142838506) (w 0xa2619a830280db 0x1c2181c48f0ab9 0xd1a038c0a5012e 0xb9418885670d66)) (q (w 0x159e0b18172866b 0xc441a345698112 0x105c0b9456f85ca 0x68c08384ce8af7) (w 0xe0018482899f 0x8a2241c33d0581 0x1cc1f144e989d2 0xd641e8837a80e7))) (q (q (w 0x3400884ee8b43 0x10c03344ef8012 0x16a620881708b4f 0x17a2d7c1cd03c9) (w 0x99c1fd45b1808a 0x158e04685628b67 0x1a522dac69b0909 0x14c429283850d36)) (q (w 0x16e6177834a8b6f 0xeb41d984450cd5 0x1706219876e8b7f 0x60c0e1810709a5) (w 0x134e1d984428387 0x187a2e3c437088d 0x11422efc0970132 0x16ba2fbc1210246)))) (q (q (q (w 0x16a42fb45af81a2 0xed22d4c121023e 0x12d411843b5822e 0x48408f8176896b) (w 0x134e1d684d28c1b 0x171a307c1130895 0xc04245c78326 0x2161ac83628007)) (q (w 0x1112308c24d06c5 0x772309c3c50226 0x17342224615836e 0x186e14682288c2f) (w 0x184e1e287150c25 0x13ba307c1170c1d 0x152c1e644ef8c0a 0xeb41d883628a97))) (q (q (w 0x181621d84508763 0xa5c1f3821104f5 0x185213dc33b00ae 0x3427c433b8326) (w 0x13e631f80110012 0x18561a487070451 0xaba310c7090695 0x1ce40b94623854a)) (q (w 0x8a231fc68f0d36 0x116233fc48b09d6 0x8920a9c153038e 0x1a6c22941c783f2) (w 0x1a5637a836288b3 0x115a375c6fd0a6d 0xe142a246f587ca 0x1bf60e8845a8a8b)))))) (q (q (q (q (q (w 0x1c1e179819f0e45 0x129a201c40303b9 0x13c2384c3170622 0x18da391c3170622) (w 0xbbc1a34739867a 0xbbc1dd846e8ecb 0x135c347817288df 0x1dfe21a84428ef7)) (q (w 0x6741e085ff03c1 0x18fe0dd863e8bff 0x1b522bcc4890af1 0x5da36ac1bb0c7e) (w 0x4cc1db47818d1e 0x113a099c45b08ae 0x46a359c3470d66 0x11c05d478387d6))) (q (q (w 0x1e1e028805e8f0b 0xd2230dc03b0c35 0x1e2613f822304c2 0x27a3c5c037013d) (w 0xf0c1b1421d843a 0x7ec340478d83ea 0x1a0634886bd0786 0x1e3e0dc80f302e1)) (q (w 0x158c3c8c0f502e9 0x1e4e25684a907c6 0x7822a4c54901ed 0xccc160413f827e) (w 0x1e5e08c80ea8f2b 0x11341c480e70715 0x1e660cc844481cf 0xd223cdc28b0689)))) (q (q (q (w 0x10cc34f479d851a 0x10642be469f87a2 0xeec21986ec8f3f 0xa3c27484e28ddb) (w 0x11c42c1845089d3 0x54e1f281528f43 0xae2224c3c30891 0xae23d1c5250d16)) (q (w 0x1e8c1a347a5881e 0x31602a80c48f47 0x1e9e1e9820506f5 0x1ea6387840f0f45) (w 0xe2a38fc71f0895 0xaf2096c389025a 0x1c6c1a347ab840e 0xe861d0812c8e37))) (q (q (w 0x14cc045808f03a5 0x132a3d6c4f10462 0x1a2c1eb820304ca 0x1aec1bd42658d36) (w 0x13c23d7c2bd0997 0xdfa3d8c0eb0932 0x1b6c1fd46bb8d76 0x1ece1e887550db7)) (q (w 0x1d423dac03b0ee9 0x89a3a8c68b0a7a 0x1d5c22847b789ca 0xc3c15387a28eaf) (w 0x1a4c22547b985ce 0x1a4e17883bf0e4a 0x183e0ce860f03c1 0x182a3ddc0910575))))) (q (q (q (q (w 0x5f42e247bd8106 0x1efe17b873e8b8b 0x1f0618a81bb08ed 0x15ac0ed83f708a1) (w 0x10642af84d90afa 0x7b40f5815d0332 0xe821fbc1bb0866 0xfb422e47c3879e)) (q (w 0x18e619386388f8b 0x11723e3c32d08b9 0xcfc22e47c98662 0x3b23e6c3eb0f97) (w 0xa541aa40ed8932 0x9de13b84568933 0x6643e7c77b03b9 0x9f4171834e8fa3))) (q (q (w 0x7a404882be8fa7 0x37c1a941eb83d6 0x187420f87bc857f 0x171630e85c50bba) (w 0xae160802b0585 0x1a161b1868507f5 0x27a3dec0d306a1 0x67c0ee47d58076)) (q (w 0x1f6619883528faf 0x9be137827108b9 0x5ca138c19d0e61 0x1cc60ae845d8376) (w 0xa3c1ff47db8122 0x11c03347dd8286 0x10623f0c29d0fbf 0x6640ee416782ce)))) (q (q (q (w 0x8cc14987828fc7 0x1f9634b81748f07 0x2ca0c5c1cf0315 0x8c23f3c307008e) (w 0xe423f4c24d05ae 0x704372439187ca 0x10cc35947eb837e 0xe6c3d346b385de)) (q (w 0x24434b81728f4f 0x12a23f6c68b0d1e 0x46422540ed81da 0x4d413c83b68fdf) (w 0x6843f7816a826b 0x1bba13cc6910dce 0x167a377c1bb062a 0x67c387459f82fa))) (q (q (w 0x1b2415c47ef85e6 0x1cb639682b88d93 0x6ec3f8c70d08a1 0x1fd618687548fe7) (w 0x1fde2198315089d 0xd2a2cfc59f0b75 0xf9407347f9851a 0x167c04185a281cf)) (q (w 0x39e1d180e68b3f 0x16ec20f859f0b55 0x3960f680e48b3f 0x1fa20f6c0dd0fcd) (w 0xe5c2d045a3875a 0x138e1ce84e28b43 0x1e0a2d5c2f50d01 0x444309423d847a)))))))) (q (q (q (q (q (q (q (w 0x17fe0a085fe8b77 0x992274c39d09d1 0x8c2132c2810636 0x1ca172c2e505da) (w 0x1f92039c59f00f2 0xaea03cc68f0d16 0x81c309c2a90116 0x1e0e16783508d03)) (q (w 0x5c60c1818502e1 0xd643f2c20706f5 0x1fa604582b88fcf 0x1fee252851f063d) (w 0x1eea3fec2070575 0xef41b147ff8d1a 0x5d2400c41303ea 0xaba0b1c09302c6))) (q (q (w 0x1a4435e82f50496 0x200e38a876e8497 0x201614c830706a5 0x47e08f812707fd) (w 0x1d521ffc1cd0ec1 0x67422346b58d6a 0x5743bd81da900f 0xc64227477b8376)) (q (w 0xc6c37248098872 0x76a405c59f0632 0x203e2bb880d89c2 0x204614d82950011) (w 0x204e1a48245068d 0xfca1f0c59f07c1 0x167c0e943f38b3e 0x119e2cf846683a7)))) (q (q (q (w 0x12b21f1c59f07c5 0x167c13444ad8b3e 0x12a62cf84a884d3 0x1192230c59f08c1) (w 0x167c08344658b3e 0x14ce2cf8532820f 0x133a372c59f0dc9 0x167c00144cf8b3e)) (q (w 0x70e2cf81c28007 0x1e4a2b1c59f0ac5 0x167c3d647938b3e 0x1fae2cf87ea8f5b) (w 0x38a076c59f01d9 0x12b22cfc3e30946 0x13840ee481587c6 0x3427e48178b0a))) (q (q (w 0x13f632580110012 0x1c62325c1d30461 0x3cc1ee81c10fe2 0x165603d85948fe3) (w 0xbea3b1c76306c5 0x382236c46d0a32 0x13c2070c16b0032 0x5ca28cc313061e)) (q (w 0xe2a40cc15d0122 0x1af439a481b873e 0x207e2198462903b 0x1f92410c3c10dc9) (w 0x81c1114823882a 0x209e04882bc904b 0x1062414c2a90831 0x24436a482b81ca))))) (q (q (q (q (w 0x15ec3dd46d5862a 0x20b60ce86e48af7 0x1b92417c2690aa1 0x1bc440c43d587aa) (w 0x20c20f862e8de3 0x17462e8817d0bda 0x1494206853d0fc9 0xa2c1cd83490d6a)) (q (w 0x11522f6c31507a2 0x6ec3e086970a46 0x382317c3150122 0x3d40ae817300d2) (w 0x66405082710ede 0x161420283850866 0x6ec40f857d0d22 0xff40eb846280d3))) (q (q (w 0x1a442a985810ede 0xeec29f853d0a86 0x88a050c43307a2 0x148a29fc3630e42) (w 0x1b44291c4770d2e 0x1cd22a9c1bb0122 0x1d5235ac4430a06 0x15043f247038e06)) (q (w 0x1d54381857f0826 0x1dba2a0c20707a2 0x1d43c94703901e 0x1f9618a88268e43) (w 0x1e5e1b3879706c5 0xd3a407c0750c95 0x1ec2413c32b058e 0xba431147b1878a)))) (q (q (q (w 0x9a2418c1f70c47 0xbd42214833824e 0x10d416b8442906b 0xd241738282906f) (w 0x23c0e94839868e 0x654222408b8116 0x5040ed483b886e 0xbb41a5483d833a)) (q (w 0x8400f873c907f 0x3ac1b540218122 0x2106232849e8e7b 0x210e12e82610445) (w 0x12b2420c84101c5 0x92a0dbc1bd036e 0x10341be41bd8546 0xdf604a84668497))) (q (q (w 0xaba2e8c5d10cd1 0x1112308c1fb0c22 0xc1c2774669878a 0x10dc222484585fe) (w 0x21260dd8450908f 0x212e118820903a5 0x211a334c19d0cd1 0x10e411848478326)) (q (w 0xbe028802e909b 0x213e1cf83e50711 0x206a3c1c0d30f05 0x24c2b3481b87ca) (w 0x4362e8810c8acf 0x9520e2c5d10389 0x17440d342558ba2 0x6962e881a4834f)))))) (q (q (q (q (q (w 0x1df208dc5d10235 0x1744004477d8ba2 0x5462e881508013 0x42006c5d10019) (w 0x17440a940118ba2 0x17462e8881082a7 0x12b2408c0090025 0x1fac3fd48518372)) (q (w 0x13ce00884f28ff7 0x1ff21c8c3a50721 0x3440848538d52 0x89a42ac0111023) (w 0x9e43724035806a 0x8ac116831e84f3 0x8b60e887c48457 0x5aa18fc1d10219))) (q (q (w 0x3427947c58822 0x65c25644f38012 0x82415d418f831e 0xd641b34857812a) (w 0xdae1dd836a90b3 0x27a42dc05500bd 0x10d416f40338066 0x65c074816a85bf)) (q (w 0x217e09280e290bb 0x74a0b1c1630ace 0x88a430c0770102 0xf642284245848a) (w 0x46608c816a90c7 0xff2432c29306a5 0x34c2c9486787b2 0x21a603e859a8b27)))) (q (q (q (w 0x13a60fb803b09d1 0x17a2024c0490161 0x2c63aa844f0f86 0xe2a3aac03b0b19) (w 0xbfc28b438b87d2 0xd541a888050526 0xa5414d85168f87 0x32c1a780a910d7)) (q (w 0x1ca40e8805505c6 0xeec2de818d034e 0x34c19887c30cde 0x62e0c5810c8b7b) (w 0x2443dd821d0695 0x1aee35d87ba843b 0x1cd2394c32f0a2d 0x1eda429c2a310a6))) (q (q (w 0x3323dbc2650406 0x17343a4412f825e 0x62e0d3818a8b9b 0x141c29d85750b99) (w 0x21b639a83bb0a0a 0x139434580910ff9 0x88e15182070446 0x21be3bb816d103d)) (q (w 0x1d82438c68b0f75 0x21d60b988738366 0x219a43bc2ef10a5 0x105429048678bee) (w 0x1e7c30245218a12 0x27a3cfc43b02c2 0xefc41040218042 0x21e61e2880a9043))))) (q (q (q (q (w 0x21ee17f83070021 0x88a374c6e9055d 0xb3c0fb88530fa6 0x88e04882b30556) (w 0x1f0a3e9c12708a1 0x1f42cd87c381a6 0xc3415982ab059e 0x21f604881bb0ac2)) (q (w 0x1cf60ce84410e79 0x202a3c0c0f10f01 0x171c40381270786 0x15d40bb84510886) (w 0x13fc28383850d36 0x201e21981bb0a12 0x5f40bd887d0c11 0xaac3c1886890fb))) (q (q (w 0x158418682e30566 0x5ec32786090376 0x1cd23c1c17d0122 0x6ec2b082a3100e) (w 0x47c2cf48078122 0x1a2c280817710ae 0x9f403b8081070a 0xd3c28484ff0a0a)) (q (w 0xaac16782230e6a 0x34c2b0830d0566 0x6ec151809110d2 0x21a440386730612) (w 0x171443e866f0f06 0x193c32b817b0c12 0xcc43e1422382fa 0x193c15982ab059e)))) (q (q (q (w 0x15860be88690cea 0x95c14a80a90a2d 0x16f41a780b50176 0x13a42c680dd0662) (w 0xa8c15982ab059e 0xb8c43486750c9e 0xa8c0fb886c84af 0x5f40bd860904ae)) (q (w 0x88c2b0866f0d4e 0x215a111c17d0cae 0x95e15187350d52 0x1486157852106cd) (w 0x1dc28c825708cd 0xa8c17787a30102 0x15d422145618122 0xabc3748507081a))) (q (q (w 0x1582283c3c303f6 0x88c17785070b8a 0x1a94151817d0cae 0x1ffc421422382fa) (w 0x15e404f45078406 0x8722b0c03b0286 0x1af4247868b0a4e 0x77a10ec50909fe)) (q (w 0x10ac1114579827a 0x215c10487668447 0x80c3b387ba8b7b 0xa8c2de88610462) (w 0x14d439e81dc8b7b 0x126c28387ed09ae 0xdc43083e30462 0xba417a82a30b7a))))))) (q (q (q (q (q (q (w 0x1714156808100ee 0x88c2f8817f0bb6 0x3aa156c2230bce 0x5dc29080e301fe) (w 0xe1429d849b0946 0x95c284850507c6 0xa8c0fb88530e6a 0x2442e280770102)) (q (w 0x38e11185e7055a 0x1a8a12bc67f013d 0x17d2071c22301c6 0x38c0d981bb0ec2) (w 0x17942f8817f0bb6 0x88c2f8841d0446 0x42e01b810a81c7 0x17c407182ef0d41))) (q (q (w 0x1cd426142ad8446 0x38c15682a3043a 0x1df2071c2230be2 0x7dc374421d8dfa) (w 0x6a41f682548447 0x21ec40842ad834a 0x208c0b943ed85fe 0x145428883850a86)) (q (w 0x5940c044c38ffa 0x38a283c1d50303 0xf3c1c645218106 0x19fe10385a08b7b) (w 0x1a8e18d820d0f5d 0x1a96066813508bd 0x1dda354c4e70d8d 0xba437246c78eae)))) (q (q (q (w 0x4940e146e985ea 0x132a0e1c81902ea 0x15041038679081a 0x19e619887bc8997) (w 0x146237ec0a90165 0x834325473d8942 0x8042de420d841e 0x11e623c81da8b7b)) (q (w 0x132a325c1b510a1 0xe6c30044cb87a2 0x16602c810c8eaf 0x1d8632b839d0cdd) (w 0x17c23b3c5270689 0x56420547778106 0x3bc2de478384fa 0x73e0e7831e8b7b))) (q (q (w 0x200218fc3d307a9 0xe5c05043d3873a 0xf561d688208143 0xc7a0f4c1e90419) (w 0xe6c2a0420d875e 0x58e0008162863f 0x1eda265c39b0995 0x6fc3cf45418502)) (q (w 0x1ebe1cc87e68f3f 0x1ca20d5c1ab0559 0x10412742ad864a 0x93e2a2837e8083) (w 0xf221bfc6f30909 0x10e437243c9905e 0x1aec20a86f88873 0xa541a946bb8122))))) (q (q (q (q (w 0x4be09781888e53 0x62606982ad06a5 0x1a3c34584890041 0x1ede26b84db0043) (w 0x1ef60a0813d04d1 0x109e213841b0eed 0xd3a3bbc1b703b9 0x174403047c3852a)) (q (w 0xe32030c0a90182 0x34c03040c1842a 0x66c25640618086 0xa1c25541918322) (w 0x13c20cdc3bd03ea 0xae429982a707a6 0x7be12881ee877b 0x1b22255c2a90b3d))) (q (q (w 0x17463f280790b7a 0x1e415c81c10955 0x2442e2868b0fda 0x1a2c34d85d08957) (w 0x114a2e8c3150122 0xaf23f2c3850b0a 0x7d442547e78052 0xf8a3ffc229044e)) (q (w 0x98c2a54801806e 0x98e15e86c90a66 0x23c01b82090d0d 0xae409481ca8a97) (w 0x1bba0e5c2630d92 0x109c37042638122 0x1e43f384aa8dc3 0x72a03cc68b0122)))) (q (q (q (w 0x17220e5c68b0d36 0x166a255c5f902fe 0x109c36f46ef80f6 0x115e19f84568dbf) (w 0xae201ac28f0069 0x1fa23f3c319054e 0xfac22b47e98552 0x89e39b822688af)) (q (w 0x1be40ba8413049d 0x1f32127c6bb082e 0x58440a46bb839a 0x93e048824e8df3) (w 0x181a39bc7eb02e5 0x103c26547578eae 0x504325431f863e 0xf32265c1e103ba))) (q (q (w 0x8c2227c44f0252 0x6e42bc4807850a 0xef610183bc9023 0x196a049c09306f9) (w 0x15221bec3af0f5e 0x1ebc1ef84a5024e 0x644265412786fa 0x1fc03a81d28323)) (q (w 0x104c15a837a86fb 0xf8c0498790856b 0x24e0da864b0952 0xaf20e3c039038d) (w 0x642252c08f041e 0x5bc1c0407380e6 0xaf20c8c53d0ea2 0x15140b94381877a)))))) (q (q (q (q (q (w 0x114a15ac417056a 0x11ba1dec43b037e 0xd4a237c39d03ee 0x1e64301454581ba) (w 0x7dc1d845498bd6 0x1e4619787c28763 0x1b1e0e080f30d8d 0x16223d7c02b042d)) (q (w 0x1a0c04245898076 0x20560fb80848f87 0x1bea24cc3270931 0xe6c41246fb8602) (w 0xf041dd80e09043 0x5e00b809e9047 0x83e07a820f049d 0x20960ce81931015))) (q (q (w 0x12242b4801703a5 0x20be26b84db0d1e 0x210e30785c70951 0xb6427802d1035) (w 0x1a4423985c71059 0x206e0f882c088e7 0x1c0a416c17f06b5 0x19fa381c1bb0866)) (q (w 0x116426b467f8142 0x1d16103874488b3 0x1e343fe82dd024d 0x974341868b0a7a) (w 0x27c1138487090a 0xe641ac836d0d0e 0xccc42a42dd840e 0x14841ad43398672)))) (q (q (q (w 0x91612482448a43 0xc72425c24d08d9 0x9b410b431d8d5e 0x3c003861e8d5f) (w 0x16cc37248518016 0x3c0be835a8b67 0x20c2d2800b000e 0x1e428841f0b5a)) (q (w 0xaf2005c41f09d9 0x11bc3b3400f8406 0x12c40a245a585de 0xa2c2d245ad88ca) (w 0x1d9e0df86048b4b 0x5ca3bfc2e70efd 0x94c1a848518dba 0xbf617e835084a7))) (q (q (w 0xdaa3ecc0d90fb1 0xe4c27d436b82d2 0x674325439381de 0x5743e8486d8996) (w 0x8e421085168fa3 0x21f60038235047e 0xb2443fc08309d9 0x1c0f884829103)) (q (w 0x120c440861e8907 0xe4a241c87d0026 0x1b5c23d86cb079e 0x135c34d800703e2) (w 0x1be21c9c1bb03be 0x5c2b48173006e 0x1b5e244870b013e 0x13b4041817d0025))))) (q (q (q (q (w 0x1c186881b0592 0xe9c1c444ed86b6 0x115436583cf09f6 0x1b5a1c4c00703e2) (w 0x1c7427e4455810e 0x14b422a82c50596 0x4f41c4857f0b06 0xd6c27683930282)) (q (w 0x8fc0f382410376 0x1c11a823903e2 0x79e30f848309ea 0x7c603b808107c5) (w 0x145c0f3882d09dd 0x1c11a823f0472 0x68407487c483cf 0x11bc35442c58e96))) (q (q (w 0x904290435b8516 0x8d411c81e709f2 0x13541ce8007047e 0x1d12005c00b083a) (w 0x20dc15b41e78122 0x2c30f4235854e 0x8e6190802a8017 0x1ca11fc40f0575)) (q (w 0x1034111424189c2 0x1d41f94223881e 0x159c40c80028713 0x1cf43f443938b8a) (w 0x21c429a416382c6 0xbc41a543f3840e 0x17a241c28508ab 0x27a02fc06704e6)))) (q (q (q (w 0x9ce04887130972 0x110a25cc1990d85 0x9fc35844d5847e 0xdfc04f44ed8626) (w 0xe0a1bfc03701ea 0x214420985430246 0x1e3c0dc8179098a 0x27a0bcc09101e6)) (q (w 0x22013c037004e 0x1d72277c30b0602 0xcc0a344f58422 0x11941f184b1011e) (w 0x7840ee8121095a 0xa6c14a88548067 0x11961e787c8811f 0x1f3a111c2230d69))) (q (q (w 0x1ba227cc4030822 0x8f410b44fb87ae 0x10bc16086f50056 0x28605085a0847b) (w 0xb0c04c80971035 0x2342cf8170885f 0xd5c190808e82e3 0xc1c42a408f86a2)) (q (w 0x37404782ff0932 0xc8620f85e0811f 0x13a42c3808f0e65 0x1a842f3841f0bc2) (w 0xd42047c41d0bb6 0x34c3b5880507da 0x107411e43578656 0x8f6350843d0652))))))))) (q (q (q (q (q (q (q (q (w 0xd5e04783570bdd 0x164435082f70641 0x17d41ab854d0e7e 0x176c04785ef047a) (w 0x2c2047c4750d42 0xd142f385250d36 0x1a8421982ef0b4a 0xe5c04240b18516)) (q (w 0x11d42f8423d8776 0xfb619e86b886af 0x1d3a237c46f0e4d 0x178223ac30d062a) (w 0xfa412a40b18162 0x19f212ac1a50352 0xc5404884998a46 0x1d24209869489fb))) (q (q (w 0x9d41dd839d0e6a 0xf3c36245218bce 0x15363d787948a47 0x159e01c803708cd) (w 0xb6427802d0429 0x154a10ac26d0d11 0x48c0ef45a1862a 0x21c0dd88490dae)) (q (w 0x14a421985eb0bba 0x149434d853109c2 0x4a2d2c6a10696 0x8041bd4013812e) (w 0x114a04bc4130582 0xfc2d3437b889e 0xae19c802a889f 0x1b3a19cc7c30aa9)))) (q (q (q (w 0x10cc1a385250d36 0x4e04c801288a7 0x17c22d3c3010dc5 0xc0437e4695883e) (w 0x18e02880628d53 0x5340a881a5016d 0x71c3c487b0816f 0x13ac298808506ce)) (q (w 0x121c245848f0d06 0x16ca042c3590732 0x33c227414d827a 0x1a4430b415182b2) (w 0xce41fe43678d06 0x129a19cc3d1072e 0x111c18d81b7049a 0x20243628451088a))) (q (q (w 0x12dc202869b0aee 0x1fc1c4444f8866 0x49e1b681268713 0x18ca27bc00b09ed) (w 0xba416f45b3884e 0x91c37242df854a 0x7840ee844b0242 0x1512090c60f0b8e)) (q (w 0x217c0ba42e9853e 0x45c222454582e6 0x1b1208bc19d03b6 0x5da094c67d0252) (w 0x144e15180910a26 0x1a8a034c3f700d1 0x80c27643db87b6 0x2de06d80b687ef))))) (q (q (q (q (w 0xdfa276c1eb0a65 0x134c421437f811a 0x7ae0f583808a67 0x1522090c4d30241) (w 0x67409f4381875a 0xeb619886f4827f 0x294269c00909ed 0xc641bd45498152)) (q (w 0x183e42685510462 0x185e21a82d7088d 0x1a8e04f808d10c1 0xc5c39182310ace) (w 0x1b2e142883e8d87 0x1a8e351803710c1 0x1d22367c0910f45 0x60c0b946e38866))) (q (q (w 0x205c4244183830a 0x9843fd41858376 0x1a2c3dd88190572 0x1eea130c0910d1e) (w 0xdd61ba83730f42 0x94e19582530ed1 0x18d217ec32505f9 0x1be620f86e98106)) (q (w 0x1ebc16045f38be6 0x6ec15a84c28dfb 0x130e0a18716856b 0xb8605482ff05c1) (w 0x4b2049c78f0125 0xcdc22d471d87ca 0x175e2eb8672866f 0x1384393c1b503b9)))) (q (q (q (w 0x176c0c985c70aee 0xa0c22a473d86ae 0x20e4189830f0462 0x47412c81fe8507) (w 0x4a618a8128823b 0xbbc0ffc6950bc1 0xf3c219884884b3 0x8041c8838d0bea)) (q (w 0x1a84286857d0576 0x203222ac3570bb6 0xaec1b485150882 0x151410180eb082a) (w 0x8c407f81b90c1a 0xbd42cf849b0946 0x1dc04081f110c2 0x17ac13a82af1062))) (q (q (w 0x2441ab85db0bba 0x3fe19086a10bce 0x9c28a838506da 0x1a0c35e8515091e) (w 0xabe04880ef08aa 0x21242c2838501fd 0xe342fa83cf0866 0xaec42b82010722)) (q (w 0xd5c2ed86a1055e 0x115434186bd06da 0x1f3a07fc09101de 0xa0a157c19302c2) (w 0x3c41b4c52d105e 0x4f40ef80fd09be 0xda426f438d8122 0x1b5c29443698122)))))) (q (q (q (q (q (w 0xabc41e82690506 0xd5c2ed838d0122 0xe362f585dd0d42 0x135c26d802106d1) (w 0x1a842ee85eb071a 0x2443db40218122 0xe361b6852e86d3 0xe46347868b0af5)) (q (w 0xc820fec1fd0561 0x10742f3839d01c6 0x2122190c5c30bd6 0x144c1c283710b0a) (w 0x244151837502ee 0x82443043758376 0xe140de85850c1e 0x3fa22ac4330982))) (q (q (w 0x11540bb80ef071e 0x17bc1d585dd0402 0xc6c0dd80910546 0x10cc1ba85e90aa6) (w 0x176c2f580e30d42 0x58441940ff86ae 0x45c0b9860f1092 0x15ac1c281bd0b06)) (q (w 0x1454286847109ae 0x3fc15d83910a26 0x154c0dd831b06ea 0x1a8419085dd0866) (w 0x107c2f080e30546 0x2441ab85db0bd6 0xc841d685ee81ff 0x12b20dec0ff0bea)))) (q (q (q (w 0x5b408b82bb83e2 0x3cc1b7841902c2 0xe0a08bc69101ea 0x5d40d9841508ca) (w 0x104443a436f82ee 0x6f42f4836f022e 0x144427083850a86 0x17743dd85150a1a)) (q (w 0x178407182a30d42 0xd5c2ed85eb083e 0x45e07f85f50122 0x17bc1c680e70bd1) (w 0x3fc2fa81170642 0x45e069876c81ff 0x23a07fc0ff0b85 0x23e07f85e30596))) (q (q (w 0x10cc29085030dc5 0x4c16140ff8bce 0xc86186871a837b 0x8ec07382170f29) (w 0xa340a8858686df 0x16440ce85a504fa 0xc3416187070dd6 0x6ec2f082ef0e36)) (q (w 0xdbc2fa84330d2a 0xd5c2ed86a1000a 0xc820a8c08f0bca 0x4c2f082c305de) (w 0x1a8421986950376 0x23c2f283570bb6 0x17d4015836e8027 0x4e11b81510026))))) (q (q (q (q (w 0x10742f3835b03fd 0x179435087950402 0x107407f402b811e 0x17d434a85e105de) (w 0x1a8400985ef0056 0x1b1a009c08f0bca 0xc5c0ce86e507c2 0xcd438d86eb0e7a)) (q (w 0x6ec21985dd0bd6 0x1a8417783570bb6 0x1a542f0808f0bca 0x16ac35f402b8732) (w 0x10742f3802b050a 0x1a542f082ef0bd2 0xae04785e50d42 0x23c2f2821108e9))) (q (q (w 0x142424786a281ff 0x21843c0847282a3 0x21c3518487090a 0xd5c2ed82750586) (w 0x23c2f286a105de 0x10742ee85eb0462 0xc5c07f80090486 0x4c19a871b061a)) (q (w 0x6ec34a85e105de 0x23c2f286a10866 0x4e01583570bb6 0xf8c299886d0af1) (w 0x27c03b80370ace 0x149c270848f0d22 0x46a015c7250a62 0x1abc20e823307d6)))) (q (q (q (w 0x1a8421e82c1042e 0x17bc1d580e7000a 0x178416180870056 0x17742f5833d0d2a) (w 0x17941ab85db0d42 0x4c2fa8015011e 0x179412c86a08027 0x6f40098015811e)) (q (w 0x17d207fc33d0027 0x176c35080ff08a6 0x23c2f2801506ae 0xb7a009c013061a) (w 0x6dc1f0849300d6 0x1acc2938193033a 0xd1c38787ef0e36 0x4c2e1406b8866))) (q (q (w 0x107413a85e08027 0x75c2ac40ff883e 0x1a4404f844b0442 0x1c942988527091e) (w 0x674020411b8516 0x21b4225847d094e 0x14ac27082410d22 0xa2c39285310a4e)) (q (w 0x1f540dc81b507aa 0x10604f8037002e 0xbcc17781630005 0x5c01b804105e2) (w 0x143c244870b013e 0x1ee41fb85dd0bd6 0x23c2f286a10122 0x129a020c3570bb6))))))) (q (q (q (q (q (q (w 0x14a4436872505e2 0x208402041b789b6 0xfdc3dc81b70e0a 0x17ac14580210122) (w 0xd5c2ed86a10bba 0x4c2f1808f0bca 0x17d207fc5ef01fe 0x21dc2f041bd8b42)) (q (w 0x17d4073841f0bd2 0xd5c2ed80910b42 0x4c2f1808f0bca 0x1a8420e85e701fe) (w 0xbcc30980028027 0x27c08d821b006e 0x143c2448041002e 0x6d40dc81b707aa))) (q (q (w 0x24401083f70f72 0x179435085dd0bd6 0x17bc1ab85db011e 0xaac2f1836d01ce) (w 0x6f4009808f059a 0x23c2f286a10bc6 0x4b2001c3570bb6 0x14941d1869b0a46)) (q (w 0x179405887650bde 0x5e35085e1011e 0x8c2010c5270d95 0x123c2d580418d46) (w 0x17ac42485850afa 0x10cc1ab85db0bba 0x4b41e780b18d42 0x178423785ef0746)))) (q (q (q (w 0x5c18883170d42 0x179400982c9002a 0x1b2c36140ff811e 0xe14247852d0ad2) (w 0x6ec42485850b06 0xd5c2ed85dd0bd6 0x179418886a10866 0x179c1d083cf011e)) (q (w 0x17942fa801701fe 0xc16485e1011e 0x204425440178026 0x17fc040802b0ac6) (w 0x1a442e3853109c2 0x17bc015c7250a4e 0x542f0801701ce 0x17742f580030592))) (q (q (w 0x23c2f280130d42 0x1782001c3570bb6 0x1a84164801508de 0x5e04785e50026) (w 0x48c24684df0e2d 0x176c2ee80b10d46 0x16ac01040b186ae 0x11cc24386a28043)) (q (w 0x168435040b18162 0x23c2f283570bb6 0xc44058823081ff 0x9d4010806b062e) (w 0x178c16480150bc2 0x1a842ee85eb01fe 0x176c04785e50026 0xc2f485e706ae))))) (q (q (q (q (w 0x16e43c1858680d7 0x13ac29383b90c36 0xa9428286bd0d6a 0x23c2f284351062) (w 0x2c600984310d42 0x3fe13f82050ad9 0x2c61cc80b10b85 0x1a8a08dc20b10c1)) (q (w 0x2c4118811b010a 0x17bc13a802101fe 0xb2400a80170bc2 0x179400985dd0bd6) (w 0x179c1cc86a1011e 0x49a00ac0030bd2 0x14f429580178e4a 0xfca042c4e509d6))) (q (q (w 0x71c2b387970552 0x17ac2788085044a 0xe6407f83590bba 0x14fa042c08f0bca) (w 0x142a058c2850786 0x21208dc30f054e 0x3fc0588231093a 0xe641ac85dd0bd6)) (q (w 0x23c2f286a10236 0x2c604883f6810b 0x1a2c2a18525002d 0xa2c16e40178a22) (w 0x5c34085670c42 0x2c411884f10116 0x46c04281f503f2 0x179435085dd0bd6)))) (q (q (q (w 0x89a00bc399011e 0x74c2b3854b0686 0x21b41c940858116 0x13841c28543024e) (w 0x434085150a22 0xe641ab85db010a 0x8c427884a705e6 0xb9c2ee85eb05e2)) (q (w 0x1a8404785e5002e 0xeec29e81268003 0x71c0fc876309ca 0xd642ee80010072) (w 0x5c17882e70732 0x2c404785e50d42 0x178c166852f0556 0x23c2f28013002a))) (q (q (w 0x1ac00185e90bce 0x91c2214001883a 0x17c2001c2f1068a 0xcb443240018002) (w 0x560bd80008027 0x10ec0b081bf030d 0x69405b885a802f 0xc5434b87ce8073)) (q (w 0xc043a3406b8f82 0x2bc06281a4810b 0x7240d2408b819e 0x2c62eb8634811f) (w 0x1c8a062c1e304a9 0x20c2e440ff8ac6 0x4b619282e0824f 0x16520afc15f1051)))))) (q (q (q (q (q (w 0x1b920bdc0010e66 0x20c31541879076 0x6f603f880e836f 0x18c20e3c07501c1) (w 0xc8c22d41c98106 0x12fc356800a83c7 0xeec1ce82228017 0x806108868883ff)) (q (w 0x13c2108c6db0fed 0x1d404e856707ee 0x86e0e98282813b 0x200a110c2ef08dd) (w 0x88e1dd86830d22 0x8963f186d30cf9 0x1732120c17d0001 0x91e1dd86830d22))) (q (q (w 0x1a2c27581630ffd 0x121424581f50d1e 0xfdc3dc809f04ae 0x1eb20b1c0910b8a) (w 0x171404e400f801e 0x95620f85f8813b 0x5f400082578106 0x2427781fc82fb)) (q (w 0x9a4141803283fb 0x5ac2df81e10222 0x1a44246852d09ae 0x1304263868f0dce) (w 0xce0cc807f00ea 0x9a43cc85a3088d 0x1a4434585bf047e 0x121c24281110626)))) (q (q (q (w 0x27c139873b0d0e 0x5d42cf801f0052 0x1bc40dc81b50066 0x57404885c50332) (w 0x1eea019c07f00ea 0x1a0c34580ed07a6 0x444189830f094e 0x1a1c2658487090a)) (q (w 0xda404f82730e76 0x17142cf801f0052 0x19ac03f80750122 0x1bc40da81b90066) (w 0x27c40084ca803f 0x131c347848d09ae 0x2442e2801f02ea 0x19ac03f807502ba))) (q (q (w 0x19c4370836d0066 0x5f401983a70e3a 0x7e370836d0bb2 0x12040ba802500b9) (w 0x121424583e30d1e 0xec2b087d50c96 0x2a012c28b0b8a 0x192c1f180cf003a)) (q (w 0x2062005c66b0b8a 0x942c740ed8dba 0x1f2a005c66b0016 0xc2c005402587de) (w 0x9438e84f30ce2 0x24407681b30df6 0x2e37080b102ba 0xc2c2c780cf0f09))))) (q (q (q (q (w 0x9433884f30286 0x2e2012c6fb0e3a 0xc2c02580bb017a 0x33c02b85b08097) (w 0x1bd433881430b1e 0x73c02584f3067e 0x4e400386fb004a 0x131c246809f0062)) (q (w 0x65c00581d71032 0x2441d3801f031a 0x1674058807f00ea 0xdb42ec817d0066) (w 0xaba005c6e100f6 0x2c120401f836a 0x82415e400b82fe 0x10dc2354025812a))) (q (q (w 0xcf421740338146 0x2563a581868097 0x7fa051c3ef0f8d 0x15c429c83630826) (w 0x2f638a87988173 0x32a076c5b707f1 0x134a0bec05503a2 0x21ec17f8187801a)) (q (w 0x440c34197860e 0xeec05c86e2830f 0xae177802a8173 0x152405980430541) (w 0x10840004005800a 0x7ec36c874883af 0xb2c2fd41fb85ea 0x1e2c03942418bfa)))) (q (q (q (w 0x1ce2e284d9090e 0x2e60fb839d0171 0x17dc38b425985de 0xae2e2802a84e7) (w 0x12a213ac08303ad 0x20c31242838276 0xa9603d81d68543 0xabe21987f30e61)) (q (w 0x1faa164c2f10891 0x106c2f942cd87ae 0x95613a825485bb 0x101429d85770179) (w 0x2f60cc816b0976 0x123c0b5c78b0a89 0xf3c1fd855d070a 0x12a4250856308be))) (q (q (w 0xe741dd80bd01d2 0x1ce438e86310516 0x6d40dd81b90bb2 0x1fc2e2836d0366) (w 0xb7e0eb862d02ba 0xd2441d877f0299 0xa2c1dd869308f2 0x140426c86910332)) (q (w 0x1f8c26f852d09ba 0x176439c86f4829b 0x9c0bb42e18866 0x8c427881d30ac6) (w 0x111c1b082e70f12 0x72417084030592 0x1fc31685c5029a 0x66403a84b901d2)))))))) (q (q (q (q (q (q (q (w 0x1a4426b868f02ba 0x136c244870509b2 0x75c3f184df0a5a 0x7241708402829b) (w 0x12e40a6839d06be 0x5360eb819902ba 0x17240a683a705bd 0x95420e841f0c52)) (q (w 0x75a0a6c2dd04ea 0x5fc093c41f024e 0x172a0a6c14d04ab 0x107c0bd427582fe) (w 0xb7e0eb82c982ca 0xd42170c1bb0fa1 0x21c17088450b26 0x75c19584f50586))) (q (q (w 0x106c2f982df0596 0x65c33c42f584aa 0xbd42ec820101ce 0x189a100c2df0596) (w 0x8040eb8083083e 0x75a0a6c2a5029a 0x53620f814d0542 0x7041ec86db10c5)) (q (w 0x121401486f28403 0x23401b809f044e 0x100409184ac8053 0x1404162883b07f6) (w 0x130426286e70d22 0x2740b142a58776 0x27604887b900fe 0xebc2e782110015)))) (q (q (q (w 0x91c293400b829a 0xe7417881f50e4a 0xdb4005809c82c7 0xe741dd814d03ae) (w 0x180a005c1630516 0x2760eb819902fe 0x123c0ba80270b3d 0x16fc2bb8075070a)) (q (w 0xdb408285cf013a 0x24420d815d0b8a 0xd9a013c14d03ae 0x151426082a5043e) (w 0xdc1c483e3093e 0xe741dd85c5013e 0x98204ec15d00fe 0x1dbc0fa840f086a))) (q (q (w 0x1b9c3488367058a 0xeec2e28487090a 0x1d404e4105873a 0x25204ec091020a) (w 0xa411f83d30502 0x20dc2cf820910ae 0x20640ba81eb024a 0x1a0c348868f0d16)) (q (w 0x2442e28487090a 0x57403f839d0776 0xa9434187708053 0xf8c24f85450982) (w 0x27c01b81690712 0x9c04e80750052 0xdb41ce807f0016 0x534048815d0b8a))))) (q (q (q (q (w 0x18a2005c3bb03ae 0x10740eb8083083e 0x2e20d85f30016 0x2c1d183a70ba5) (w 0x181c0bf85d2804f 0xf3c12d80c08053 0x1fdc30780ef012b 0x7410485830e5e)) (q (w 0x12a4276846708e2 0xacc2e2836d04d2 0x13f40e081bf0122 0xc54219856b0006) (w 0x1fc03a85d10a4a 0x68408c84448007 0x15ac25b8003013b 0xe0ae84330ba2))) (q (q (w 0xa060c5a10c06 0x9c060817f0b9e 0xb74005814d03ae 0x107c041862c8007) (w 0x107408e40c183ae 0x56414f840b00ce 0x107c20d85c90b12 0x5ec06980830062)) (q (w 0x27c20f81d702ca 0x12aa082c14d0122 0x1a3c3ed81198106 0x75c20f8105090a) (w 0x14da082c14d0bb2 0x1a4437f8799049a 0x130418c831b0246 0x1dec3ed8553055e)))) (q (q (q (w 0x2442e285fd0332 0xdb408282750866 0xc060800b03ae 0xe0a682dd0bb2) (w 0x174c0bf82e10c0d 0x2c04881d70006 0x9c0a685d905ba 0x107c0e4400381ce)) (q (w 0xe0eb800b0006 0xca416082770df9 0x1f7a005c0030596 0x2013c0db02b6) (w 0x3cc0bb40c1885a 0x3cc07a82ba81cf 0x1aa40d4804c81eb 0x13611b80d1010a))) (q (q (w 0x3d2042c6170241 0xc9c2ad40f584e2 0x48619e821c820b 0x153208dc2e70235) (w 0x1c3a0a6c23b0666 0x20adc43505ce 0x10ac0004163835a 0x5ee0d7800082d3)) (q (w 0x20d4c6a70001 0x59408441a7834e 0x60c580008213 0x18aa0b2c1650701) (w 0xc720c5c6330006 0x114433e81ad84ce 0x1d6400041af8866 0x34c4024211834e)))))) (q (q (q (q (q (w 0x87e21385d6843b 0x7743988183099d 0x60e0dd84e1070a 0x1a6c23186050871) (w 0x4f40a08281050e 0x205419c86850a6a 0xf441cc835903ee 0x1a2c34d86c8846f)) (q (w 0x49e09385d4847f 0x1d2a123c2850695 0x10cc202844f0aee 0x446088871284b7) (w 0xb2c3af8239042d 0x47e08f824a842f 0x85e001823b042d 0x21612e81990109))) (q (q (w 0xf4420787f5012d 0x5260a48126812f 0x190a11cc32f0e51 0x20c319423b8f56) (w 0x1b7a12ec4250497 0x19520bfc12702fe 0x5409342618762 0x5bc15487fc802b)) (q (w 0xc7a049c5c50126 0x5be04883d1056a 0x1a3c34d87d30e31 0xf430f42678382) (w 0x49a13ac127007e 0xca437a42778752 0xaa61cc8814854b 0xc33982ef0315)))) (q (q (q (w 0x1b6c22842af86da 0xaee1d28126856b 0x49a07dc0fb024d 0x9b420440f981f2) (w 0x213c1f2802d02a6 0x1f9434c402d873e 0xb7e1cd865e84db 0x75c43f841f0c3d)) (q (w 0x5961d9816485eb 0x9a17fc0d70f21 0x35c11c4027853a 0x4ce00181328473) (w 0x1b1a183c3af0791 0xebc37f431187ba 0x1ae0dd806a863b 0xe2045c08f0115))) (q (q (w 0x33c108403981aa 0xaa421f8166811f 0x49c071835910a6 0x1a0c42c835d04c2) (w 0xe6415187fd0a1a 0x49a06ac1f7043e 0x55409340e3829e 0x5560ab8126829f)) (q (w 0x49a0abc159024d 0xfc093414b8296 0xf601e8126807f 0x1dda093c2f50c3d) (w 0xf1c38f4159827e 0x192c0b3c28505e2 0xfdc0e983e30462 0x74e03f807506fe))))) (q (q (q (q (w 0x1de2108c3850ac9 0x10c130c15701ba 0x30c0b1804885eb 0x196a024c0bf039e) (w 0xb8205fc6670006 0x1b4418682c3010e 0x30e16581d705ba 0x102a082c2cb0209)) (q (w 0x1d4a0b1c15504ee 0x58a13bc58d0eaa 0x18a0b1c2990796 0x10a432b40b7816e) (w 0x157a191c5c10643 0x25e29e869b012e 0x49a192c19f0f7d 0x33405280a700b2))) (q (q (w 0x5b404940598192 0x29e01e87868127 0x1d6c1e280e906c9 0xe2a064c1a1078a) (w 0x49a066c2bb01f2 0x26004800d0022 0x3605181e3030d 0x22008c0df1009)) (q (w 0x28e12982fd0ed6 0x28a06cc2c701b2 0x1ef411840a3858e 0x11c029818682db) (w 0x61a029c06300ca 0x18e029829b052a 0x220c3c3290d49 0x11940c8405780ae)))) (q (q (q (w 0x38c03341e38366 0xba071c0cf008a 0x84c07d803d0132 0xd61048034805f) (w 0x74402a814b026d 0x13da07dc3f101f2 0x9e20e8c03d007e 0x15c032421388da)) (q (w 0x2202bc0cf0fc2 0x55c3f08057052e 0x1140e7805880af 0x15a02cc0070086) (w 0x106c2834057819e 0x89403f80fe80cb 0x1c8207fc1bb05c2 0x1c4c0da81410032))) (q (q (w 0x10143f181e10f1e 0x5740cc84e1070a 0x1e4c24880328283 0x64079868f0ac6) (w 0x12e439584d70112 0x6640ae87e30fa2 0x48408781b10033 0x182c31682e70e72)) (q (w 0xbbc179841f0c6e 0x141c20f818b000e 0xbc407f403385de 0x107c177860b0c5a) (w 0x141c37c85070066 0xa6408b403380ca 0xb2c08282170012 0x4ca032c41f0c4e))))))) (q (q (q (q (q (q (w 0x18dc194834d042a 0x18c431382cb00d2 0x17cc032841f0316 0xce01982e30836) (w 0x22032c45903b9 0xca044c2950536 0x49a019c2c90106 0x37402f80630086)) (q (w 0x11c004405f83a2 0x374435805f00ce 0x874004405f83a2 0x141a009c0d30026) (w 0x107c08c80338066 0x19e0a5885a80c7 0x97207fc3d10569 0xb3433e410580c6))) (q (q (w 0x1a4434d874b0d8a 0x45e21985270a4a 0x3140f287410389 0x1cda099c00701a2) (w 0x1b9c348868f013a 0x159c04f8487090a 0x10cc03f856300ea 0xc5c391814b82ba)) (q (w 0xb9c178861d0cce 0x52e0a584f08363 0x159c0dac563013d 0xef403a84a9038b) (w 0x1a4434d8267013a 0x149c292848f080a 0x52c13f83490a62 0x52e0ae843300fe)))) (q (q (q (w 0x12fc021803f0071 0x2ca01cc00701a2 0x34405286ad0116 0x199c0a54043800e) (w 0x6c4339864f0c3a 0x193c33982e705e2 0xa7402380b68117 0x22a023c00701a2)) (q (w 0x1d52045c063020a 0x19d2013c031004e 0x182404580b387da 0x41a045c0630066) (w 0x101434882c51076 0x146c1fd855d0aaa 0xeec23682fb07ae 0x13d40fe842e816f))) (q (q (w 0xb5416b87b30cbe 0xb02082c007058e 0xb1c1a780050c72 0x2dc121842f020f) (w 0x199c1a08201020a 0xaac05684330c3a 0xb8c163834f04fa 0x5fc33983bb01be)) (q (w 0x1c33780330c12 0xcac21486570ec2 0x22c37786750496 0x18cc16386b6816f) (w 0x19cc171859b05ee 0x22c019860902fe 0xd44163824a820b 0x2dc194810501be))))) (q (q (q (q (w 0x22c019860905c6 0x4161ec84fa816f 0x166c17b80d90c65 0x1824045817f0ce6) (w 0x92a06cc0b70066 0x364051c0df0146 0x2dc01986090116 0x47c372403380c6)) (q (w 0x14f428087a7041a 0x103421a84370782 0x1c4438f85250a56 0x199c14587250d26) (w 0x1fc0da40638c3a 0x99c03a84a90ace 0x14940ca81a1091e 0xa2c39287110a62))) (q (q (w 0x10c093408b8866 0x22a01cc0390bbe 0x19cc019861d0cce 0x2cc327866f04ba) (w 0xc2c02380388087 0x241808038808f 0x6842544039808e 0xa143914047832a)) (q (w 0x119c023870f0e22 0x10cc0ae87f106fe 0x1f542b180468117 0x14c4292848f04ce) (w 0x10cc14687110696 0x9ec01780388167 0x22c32f80b30b1a 0x19d430e86670066)))) (q (q (q (w 0x1fc03a863307da 0x19cc021864f0106 0xe60c086ef04ba 0x137c391852d048d) (w 0x1f3c0ee86c10ac6 0x2141a540438376 0x1a4426f8531068e 0x216243848d091e)) (q (w 0xac40f78251020d 0x37c214832b104e 0x1bbc01c8305058e 0x432045c6090496) (w 0x1c0d340b3800e 0x36600381a4816f 0x54a083c0070ef9 0x1c000410d800e))) (q (q (w 0x47e00381aa8003 0x12a0a5c007039d 0x1c062404b800e 0x4860038120818b) (w 0xb2047c007011d 0x1c024402d800e 0xe405186ee800f 0xe628386090116)) (q (w 0x95a024c069036d 0x18da034c03904aa 0x20c03f862d0086 0x1ba2021c5c502ba) (w 0x107c021841b0332 0x20c06186268087 0x66429b856b0d36 0x107c20d85f3070e)))))) (q (q (q (q (q (w 0x1a401c80330086 0x136434886168087 0x192c3f186c10032 0x66403d807507c6) (w 0xdfc316863500fe 0x43c090401982ba 0x6dc2e280830032 0x10c20f80030836)) (q (w 0x66019803900d2 0x6420f800b0261 0xc8a005c0390086 0x4dc1e7823f0ad6) (w 0x63406c80f900aa 0x3442c6814f03ca 0x126408b81b30522 0xc54333861d0122))) (q (q (w 0x17b432f80830c66 0x166c337800b0c86 0x19cc17382f105e6 0x11b200cc6750dc2) (w 0xc6c272807b048a 0x81c18f875105ae 0x187432f82df07a2 0x2c32180910cce)) (q (w 0xe609685168067 0x17042b5807f00f1 0x12640d981e5031a 0xdac1b340438122) (w 0x1d543ba84e70d06 0x210202ac3bb0b1a 0x12dc272809d006a 0x1e439681bf0ad6)))) (q (q (q (w 0x11b418c82d90932 0xa3c12481f90402 0x574219858d00aa 0x2c321807b0122) (w 0xcc1b6861d0cce 0x190c3aa85410776 0xa6c01c40358016 0x8e4021830d06a6)) (q (w 0x19bc0bf86730c86 0x1d8401a814f0016 0xcc1b684290cae 0x166c17182cf0556) (w 0x193c0bf867300f6 0x2c33786750032 0xe6214824a8067 0x17c28b80a503d9))) (q (q (w 0xd40a782ff025a 0x1ec2cd82e30556 0x19bc327817f0ce6 0xe412587610cae) (w 0x182400c86ab0066 0x1c3436640198cea 0x1b8433940339032 0xe603d846c806b)) (q (w 0x10e2bb83850fb5 0xc5401c824d0f32 0x10cc333861d05ae 0xe600586430cea) (w 0x190c01c85530ce9 0x20c00c80350016 0x8c20b81c68073 0xa0413582bd056e))))) (q (q (q (q (w 0x2c321861d0406 0x1a4428782710ede 0x1b142be857f0b02 0xe41eb831b04b6) (w 0x6401a81990866 0x19d433786670c3a 0x182200cc00b0c86 0x5aa011c67302fe)) (q (w 0x123c1c2815d0122 0x187427884a10aee 0x19d42b582650cce 0x111c00586430cde) (w 0x6433a80350866 0x5141c484b08073 0x1ed41148115006e 0x7d40cd88670d3a))) (q (q (w 0xefc1438321073a 0x15ac34d861d0072 0x15cc28085710e0a 0xd421984470aea) (w 0x92c33780190cea 0x1fac1ec8032806f 0x6840ca831b1016 0x13b438086c48067)) (q (w 0x70403f83d7008e 0x244019826d0fd6 0x19bc32186670c3a 0x68400586750866) (w 0x16b201cc037006a 0x7d434e88670f6a 0x140421486570ec2 0x15c42b9869b0e0a)))) (q (q (q (w 0xefc14384430ad6 0x19bc00c86670072 0x6840ca86750866 0xde1258035006e) (w 0x15ac34580910fcd 0x11a01cc00b0c86 0x1f9c0e0850d1056 0x10cc0ae809104da)) (q (w 0x1b8c22382a70632 0x19bc00c86670072 0xdc33a80350866 0x1d4201bc00b0c86) (w 0x10cc223856b0122 0x81c1b682df07a2 0x1a7a01cc00b0c86 0x1fc401983d5050e))) (q (q (w 0x65418d83190866 0x187418f82df0072 0xdb400586430cce 0x19d401a8019006e) (w 0x10c29b40338cde 0x19d401a81990032 0x6600586430066 0xdf42b38209044d)) (q (w 0xfdc28c823100ea 0x1ae2019c0910516 0x1a342644037861a 0x8c2012c209004a) (w 0x9401cc37d07ee 0x9604882b103e6 0x94021c4290ec1 0x199c30e834105a2)))))))))) (q (q (q (w 0x2c32182e30cde 0xaf4085837c804b 0xbec10182810a3a 0x199c30e807b08da) (w 0x15600586430122 0xaac33780250086 0x111423887a4804b 0x1fb440c856b098e)) (q (w 0xbc4327800d0366 0xdc0128243049a 0x197c01a86090032 0x9600586430122) (w 0x10e048815d0385 0xde00c80370c11 0x131c238807f001d 0x244178800f8086))) (q (w 0x24400740698342 0x90c0e6800c801f 0xdc034864f001e 0x199c30e80250342) (w 0x182400c844d0c86 0x3632f80350016 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1148513574035103796),(1,2040039),(2,594277717488728213050944102533),(3,9408699751442496397364),(4,14631420108),(5,1761333),(6,614090802893497887796039778357),(8,8892344075503711821981),(9,77077913344508114606178461),(10,1581108),(11,1878070867628875802),(12,139654621691957),(15,68723839295510),(16,563005485268770893),(17,16644014144),(19,9150670540783029035017),(20,136905304703040),(21,4612194983465907298369),(22,9408924972111030304961),(23,127008022601863),(25,18777495633400771909602710876735422517),(26,2031740),(27,1117024655359082549),(28,2150175605558739445819580080111622),(30,9731907719),(31,9731907717),(32,84628718488138369597014082),(33,767560909431355223238932602924),(35,14610384314609596538926),(36,69521056619354310132113461),(37,140202229817476),(38,8080633277118822875268),(41,4868318109604165922084120947654791),(42,41208360039138150558212543293698965557),(43,1085487367500996744),(44,77077212075463599038013581),(47,614090803336742208756073513105),(48,68007870329103000978653317),(49,614056042586844165162639523900),(50,4686022485558174400572),(51,788217905451991176),(53,4685909891719199424534),(54,1270064574820999191),(56,14429692051),(57,125732454681499390244528150),(66,84931650950845872730546229),(68,123709689569425),(71,9408830365177941729332),(73,56830784629256706962851107893556862980),(74,70126220897272134661693519),(75,68625776815223275488471412700712026162),(78,114859316620756203868667949),(80,38388006967746293205090369),(83,792721505079361671),(88,16913170556),(89,12483674284),(91,103915527053364),(92,4686036006804833140821),(94,309517654655852330344134361124),(95,876646),(96,1744948),(98,623994626140793147029368316061),(100,37783433336941040000999469),(102,16175128751),(106,463926292795531286),(108,106115557081245),(112,6247229765882061438279230744051718),(113,936843840786145416),(114,218259904036963),(115,1396172513494818838),(117,1315079681447600132),(118,314470926228504788307146055702),(122,517249969381994381909560444854410290872359),(123,13503584177088541343790),(125,140203236122769),(126,292768063861080086),(127,314473646385435442613838282814),(130,21104030014093996422269803700605632556),(131,140202632134828),(132,1135011021691519029),(134,1148550411634352305),(136,1387141674136117293),(140,136903425261621),(141,563003285842878534),(142,138554371768461),(143,631422266376491898638158921885),(147,9798992004),(148,14093884498192760496175),(150,15101288605),(151,76774980764686125607600270),(153,41875570502413332156247481718685278341),(154,131957436235919),(159,1441220604597739537),(160,1072093857122443874072489631797),(164,12953460911),(165,17114325164),(166,1148544363515281623),(167,12953460881),(168,224873012699202),(170,16174817457),(171,16174686353),(172,1000352270494192435406595129361),(173,563003286044237884),(175,15385134050510213914643),(177,1085493419378843841),(178,1711473419906539573),(179,563003284903133229),(180,1876020),(182,2292174755704676234238833057022001),(183,4685981958661636546625),(184,6287799536849558841155769593905156),(188,3800421130839018324015),(189,139100905775156),(190,9408839372927153684625),(193,8782597832631763190715382524772374),(194,572024230267854908),(195,631421964071236519981839810710),(196,9150598491436335333533),(197,14227914836),(199,14905446628856040955950),(200,124825649627337670324174911),(203,1080987620459790493),(212,1015860),(214,274854728797776962301364633666),(215,63473212974266446591045718230008610878),(219,126458065109045),(222,32039854985043497655377926),(226,1788082988123308036),(227,762601289780525077914945159174),(228,131955623329845),(229,8376949636931804880066890956980228),(232,131951194415241),(233,11419163621355655058000614045694086830530310324246),(235,2039860),(241,1022615549772227803837796761663),(243,508963389252026455),(244,262474421489161483201370275844),(245,7221384604042931439805398318759940),(248,222656809418758),(253,37783433377473435775156301),(255,4612194980716792684626),(263,57181517570055),(264,1950198841283141654),(265,312047864740308923233747527812004354896225726745657372),(269,58488567395543243858346433611403673604),(270,1085491220154261661),(271,1015893),(272,563012082607071317),(273,126035128889807458127020068),(275,468418346409443336),(277,1576329145255452749),(278,140203907596463),(280,15053020595190753755202),(282,114860570999345522087223366),(283,21103786612797840941451959652892287038),(284,123709823770769),(285,12618689956779578343446),(286,13134644792563942072388),(288,9187455935386055524416),(290,1477237858623922246),(293,16644735029),(295,468430991934406694),(298,2040001),(300,4686036006804833181781),(304,8892344039765556953224),(305,14094852773212156780609),(308,1842030525603495980),(310,4686022485557973000214),(311,140201759989950),(312,14020088513050473668653),(313,14094753694022032171055),(314,136349240926345),(315,12102181084233475096646),(321,119687567144357779625836561),(324,139102919516317),(336,117661971955765),(338,1148550411634614487),(340,1603340847884836949),(342,136354543165644),(343,1135034113918247005),(349,16175145191),(351,8302034753246813757597),(366,2039932),(367,136354877808745),(368,572025876515299350),(370,123314344747336099095494722),(372,8892344075504718160017),(378,8892344039765556920453),(385,3023129),(387,38085258954455229361668140),(392,4686022491058282995759),(398,277332120254960645426268094510),(400,16644743268),(402,572025877857574941),(410,572010485097603134),(411,17114554558),(413,1441221708136063035),(435,126035128867289459990233148),(436,21542658055),(445,945896811412547764048678862926),(446,224854557499398),(447,6912622599),(450,3547447),(452,216058464477190),(456,1860034479557951510),(470,140203907670241),(474,13429788193594314162225),(475,1080995317645164718),(478,210015244501051),(486,13503521126143398363182),(490,309519165997544756919495245870),(493,38387232159456451411697686),(495,1612345298226176038),(497,1823994134176776196),(507,53332153065494),(511,17114603713),(513,4612235516959917588540),(514,3547445),(524,1878068121400131634),(555,17114734799),(558,1396185707835703318),(560,1751958533056086060),(563,1787965337157812228),(564,136904499298368),(568,3514711),(571,1544804497485185046),(573,1860056471401144358),(576,3481873),(577,193522435891277),(580,3449113),(583,3547417),(586,3350811),(594,1540287703718486023),(595,14942340130748496445506),(596,1783483730447679532),(599,1148541612990840974),(602,11252991316006586122306),(606,3837359667078345818120),(607,8117414157133615865989),(609,1441221707330756625),(613,14906410425567597305916),(614,3318111),(615,307041168527758110209454997532),(618,940937797626638517488289628182),(624,3547457),(625,13577366650332836798481),(628,4612194980716322758673),(629,3481929),(630,14648255077280829849604),(632,14610298737421724516418),(636,4612172442925433061398),(638,572025878663061566),(640,3481969),(649,391859901523542054),(651,136354073264332),(662,3514721),(667,1711437685778513980),(668,3449189),(670,3383655),(673,3481959),(674,11438305440068817567750),(677,6308945927),(681,572025878461734977),(683,1035945576267300947),(688,508942496181698577),(689,218257487486980),(691,218257487446025),(692,20804255763),(695,1585336894333083733),(719,30830043577577798159613956),(720,572025878663061569),(723,122060489269405),(724,1720545490481061935),(725,1878069770868924493),(727,1148524020469465245),(729,16980574420),(730,3137817),(731,1589840493758890006),(733,114861087508177387602190381),(734,1044962114592628775),(736,14020097521898996146236),(738,67),(751,136353871487108),(761,16913473660),(763,1720444884831576111),(776,881516070503235683983752314957),(778,3837359668177857445896),(785,1531292598890307652),(791,572017632325853249),(799,1860056471401144342),(805,1819512527936544812),(820,14020088513049668362285),(829,2892057),(831,38388006967746293205229633),(833,3416421),(835,423386198426435592),(837,3383639),(839,3383607),(840,3416445),(841,563012082338471996),(845,3383679),(849,224868919058498),(853,136350247157824),(854,990895282853224595),(856,3579091736498750930966),(860,17114579137),(861,140203907473601),(862,3416405),(866,1720444885033402462),(869,193520556744781),(870,1720444885033402430),(871,436900847076171858),(874,572010484829003824),(880,253),(881,14020097521898996146268),(882,262470492037476332793191841836),(886,314474553079809160784839688240),(887,16644276277),(888,391848905870377013),(891,3121463),(893,140202431127709),(897,38388006967745191277461552),(898,3449161),(900,122408425186410819356295234),(904,4612235510914415722556),(907,175930383802416),(909,4686022487209388245054),(915,175926223011899),(918,3468379744108309430294),(919,423386198426689574),(922,1531279404817883218),(925,292766964349321224),(927,572025878327337020),(929,140203706269883),(933,14020088513050473570349),(934,1441220604597764125),(936,124825649627337670324174870),(938,16644177929),(939,1080990367291875392),(944,136355549839465),(947,210015244632123),(951,14020088513050473963580),(953,1080981565830127687),(966,13134644787616005505101),(969,51509735027119074660946957828498800644),(973,1585329197751713884),(974,193520556818449),(975,572017632392921147),(980,37782510954696409709248534),(986,1477242807164370961),(988,563003285842878486),(996,140203706294462),(998,140203907473598),(1000,562985691710398486),(1002,18790662161),(1003,1441220604597878813),(1004,1148541614803255489),(1005,1396185709312221237),(1006,13577312605488242237457),(1008,72845344589573134576918664),(1011,1540300897656692758),(1016,572024229797994543),(1020,193520556802065),(1027,123314344747334449559617602),(1029,2576128491667288936085707345477676),(1033,193520556818509),(1036,170430141284405),(1038,1878056576125411410),(1039,14093884498193834369086),(1041,51177813418727112107920468847133605894),(1042,21104029996757999467943174895263260718),(1048,1531292599561445461),(1050,14020088513050138288205),(1059,1711436585125814331),(1060,1720444884832075841),(1061,2211045119104011747347490360803356),(1070,11363649248705133297709),(1072,224855832674310),(1076,16644276309),(1079,63477898215842393308977721029321072691),(1081,17114603583),(1084,172884213794315999365151217887529065201710)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720983,get4 s2720983 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720983 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xff2007c76f0641 0xc1c0728139073a 0x654220804703ca 0x6cc092800f031a) (w 0x106428088190e96 0x143428883850d22 0x24439682b90a2a 0x2c321866702ba)) (q (w 0x166c06f844d0cde 0x10d416b82d90c9e 0x3411782e705d6 0x3600c80350c12) (w 0x3415783ff0c9d 0x197c01a843d0c12 0x14e40f5400d8032 0x112c2b585710d16))) (q (q (w 0x1fc21486570776 0x19bc33386b9061a 0x3401a86090032 0x92c00586430122) (w 0x14c41c28042801f 0xcc400c40258342 0x943cd864f0d72 0x11343378667006e)) (q (w 0x190c00686090032 0x3601a800f0016 0x3e18782f10065 0x1352012c39b00c5) (w 0x1304263869108e2 0x6540d0804307aa 0xc3c189800f004a 0x3cc04886670c3a)))) (q (q (q (w 0x2c3218207049e 0x2bc084400f8736 0x26c0f28277014e 0x32c0a484e500de) (w 0x4d41db8751095e 0x1f643e4826f079e 0xd421e86ab039a 0x19bc1cd820706da)) (q (w 0x2c321800d0122 0x9630480190c9e 0xc3401283050ddd 0xd4006800f0c9e) (w 0x3e3378019089a 0x111412282db00a9 0x63403a88230896 0x53c06d81e703ca))) (q (q (w 0x1ec13b81b30b36 0x101434884eb1032 0x14542868511070a 0x182430e800f0476) (w 0x2440ae8207006a 0xe6c0058643041e 0x92c155866f001a 0x13c42b3873a801b)) (q (w 0x24434983f702da 0x66400f87b900ea 0x199c30e86e10ce6 0x190c048800d0cde) (w 0x152c01c400f8016 0x46c18981bc804b 0x1a2c11a4033840e 0x121414086910426))))) (q (q (q (q (w 0x82404f8227090e 0x192c25483e30ace 0xc841dd80bd01d2 0x7c15586670c3a) (w 0x6e40ae807500fe 0x2c32180910fa2 0xe241b484ca806f 0xda01cc51f099a)) (q (w 0xe41158321073a 0x199c00586430332 0x1a3c2a240378c3a 0xf8c25184cb09ae) (w 0x1fc03a80370a96 0x2440ae86670c3a 0x19bc0cc800b0c86 0x1bbc33980ad089a))) (q (q (w 0x34370800f0032 0x145427084ca8073 0x1fc03a823b07c6 0x244333861d006e) (w 0x2c321820f0332 0x2b4337836d05be 0x1b8422686ef0ce6 0x3c00c800d0072)) (q (w 0x50c02f858c801b 0x92a007c66f0272 0x57c3c9400d801a 0xef404e807f06ee) (w 0x1a44219815d02ea 0x10142c181290d8a 0x14542868471070a 0x199c30e83150476)))) (q (q (q (w 0x190c32f84250ce6 0xa4c0c440198016 0x3243c940378466 0x6fc1ac8399070a) (w 0x8ec13686570a2a 0xafc0c4830d02c6 0x57400686670c3a 0x1fc00584330fe2)) (q (w 0x169c28b403980ea 0xdc01c8299055a 0x197c377800d060a 0x6432786750ce6) (w 0x6633a84250c12 0x9c116830d0d0d 0x1bec2d7851701b2 0x81c0aa807b0b36))) (q (q (w 0x3435d800b0c86 0x66304865f0032 0x9e3ea867b0f39 0x1b1407782bb0129) (w 0x8242c1872f06f6 0x119c2a88471003a 0x274254826909da 0x1d40e5856b096e)) (q (w 0x13f40e081bf00fe 0xdb41fa8433062a 0xaec08f401d82ba 0x19d4016810d0b5e) (w 0x187403d859b003a 0x1b84339800d0cce 0x182400c800b0c86 0x5542148132803b)))))) (q (q (q (q (q (w 0x13428b402d8576 0xc1401b801105d2 0x102c08e80ba8023 0xab42148299018a) (w 0x166c182802d0022 0xaec0aa86e100f6 0x7432786ab001a 0x24412586090032)) (q (w 0x1f42008c00b0c86 0x6640ae809103a6 0x2c32182070236 0x197c008861d0cce) (w 0xc402b87548033 0xb613a8056803b 0x6632780190069 0x190c37085a10ce5))) (q (q (w 0x21201bc0110016 0x192c04f84a705e2 0x199c30e80910fa2 0x43c008800b0c86) (w 0xc4c06687430166 0x1b84339830d061e 0x341f2800b0c86 0x1ea417880248073)) (q (w 0x190c333861d0122 0x2c008819902b6 0x19d437d801d0072 0x20c319800d006e) (w 0x1ec2cd86e10ce6 0x4a00cc64f0032 0x18cc33a83050df6 0x190c048808305c2)))) (q (q (q (w 0xd400c800b001a 0x1bbc186800d8022 0x14dc42584448027 0x4c2a940378866) (w 0x2c3218011006a 0x19d4198800c8023 0x3637780190022 0x462e086f708b9)) (q (w 0x32009c39b02dd 0x106c330401985ba 0x107c00640398006 0x11e20d86348087) (w 0x1fc03a84a50435 0x1360a085150a62 0xfdc358837d100d 0x1560ae809106fe))) (q (q (w 0x119c01981670951 0x5e400f807f00ea 0x6640ae809106fe 0x643b980290067) (w 0x34001865d0cca 0x15430c800b0c82 0x186400c87730236 0x34001865d0cca)) (q (w 0xa6326800b0c82 0xebc0b287510ad5 0x18e04882e080bf 0x1a602181190019) (w 0x182c31380330099 0x6dc10380830c5a 0x1a4150800d0006 0xa400580190086))))) (q (q (q (q (w 0x2c02182a08053 0x132c0f184d68017 0x1fc03a83e30de2 0x664024820f0c6e) (w 0x81c1cd860b0c5a 0x10c00680030c56 0x2c00c80690052 0x10c0e440198106)) (q (w 0x84429840198032 0xa14241830d0e22 0x1ee4118805505e2 0xa6048820707ee) (w 0x161413180430c4d 0x1f6c263838508e2 0x32024c00b00d2 0x64425b40398072))) (q (q (w 0x108c32c839910ba 0x63c07b86f10c96 0xfdc1be83e30aa2 0x19b4328817906fe) (w 0x57400c83f50cee 0x1a40058091040e 0x163a026c07500fe 0x1be018803b00ae)) (q (w 0x41c0ba810f0125 0x8b4347868b0722 0x1a1c04f830d090a 0x81c04886fb00de) (w 0x134212859d0cd6 0x5742e2801900fe 0x2c024803900f6 0xe6006804700d2)))) (q (q (q (w 0x81c01987b900a9 0x1714331866d0ca2 0xc3422d40338122 0x241218025008f) (w 0x196c2cc86fb0f9a 0x2c00680190006 0xe6420281c6804b 0x4040b2805f0aee)) (q (w 0x81c1bf837d0052 0x1ee43e881b3004a 0x2440ae85c503aa 0x1ec03481990016) (w 0xf7c0798146804b 0x150c0ec87d501c2 0x131426b8485096e 0x24432588190722))) (q (q (w 0xa60ae837f040e 0xc401d80570b15 0x52c22d830d0d0e 0x12c4014810f0df6) (w 0xfd41bf838907c6 0x1d403f809102ba 0x81c03d85970c92 0x6401980250c8e)) (q (w 0x34001800b0b8a 0x152012c0690332 0x2412181e9008e 0x1d40d987cd066e) (w 0x18dc3e887b900fe 0x94315862d0c4e 0x171403480190072 0xc00580490122))))))) (q (q (q (q (q (q (w 0x4440ec4025801a 0x21cc1c884d7096e 0xe241f184b10052 0xfd41bf807f00ea) (w 0x18b40cc809102ba 0x18ac0318637040e 0x6437085f30086 0x3400185c500d2)) (q (w 0x2e041800b004a 0xfec1fe828102d9 0x662d4859e801b 0x52012c00b02d1) (w 0x2c06040158016 0xc600581d68053 0x542fd40338ce6 0xee2b780408073))) (q (q (w 0x18ca021c0150c11 0x1b2c01d404790d2 0x136c26f84890a5a 0x12600581a28077) (w 0x5ea026c00b01d5 0x2c0d440558016 0x18e00580b680bf 0x2034c00b099d)) (q (w 0x2c04740018016 0x1e005800680df 0x166a005c0310c9d 0xc43374075864a) (w 0xfe01f82f480f3 0x117203dc051025d 0x64c00b849500da 0x5e372823102c2)))) (q (q (q (w 0x1b62fc82550c65 0x1fe30082550cbd 0xd442c68295032d 0x1584069830d06aa) (w 0xfd40dd80750aa6 0x16cc0588091059e 0x3d203ac6430c66 0x1a3c34881730822)) (q (w 0x77c07e84d709b2 0x2041c01f0286 0x22402c80e300ce 0x13a02cc0d303a2) (w 0x158c102812b08fe 0x20413b805d0fba 0x137438284810a02 0x163414781df09b6))) (q (q (w 0x21c04680590eaa 0x1c4096800f0652 0x1840be404f87ea 0x16407185df0002) (w 0x1c419481d10112 0x20a000c12d01a6 0x197c000858d009e 0x13e1fa866705be)) (q (w 0x67410581f10c95 0x61c043873b044e 0x1634147804f0366 0x4b400780010eaa) (w 0xb7c32f807101a6 0x14a007c66707ea 0x12fc093809900f6 0xa2402a83090112))))) (q (q (q (q (w 0x35c195807103a2 0x31c0548056809f 0x33c04c8051007a 0x1460148632807b) (w 0x1af441885ab035d 0x149c207881c80a7 0x27a02ac71b068e 0x12141a481df00b6)) (q (w 0x6ec31f85b709ae 0x11ec00c81de80af 0xe6427083850d36 0x14940408077011a) (w 0x1e7401386150a62 0x660fb81bb051a 0x64013c02d0b19 0x195c0388289003a))) (q (q (w 0xaa41e64019804a 0x1a0c34d81030ece 0x44c24384850092 0x77c0ee86a3076a) (w 0xb9426885470a9e 0x6418b87090076 0x199c17782ed0ce6 0x19bc05681bb0cae)) (q (w 0x16d42fb4019804a 0xcec11886e50d46 0x77c08984330042 0xb60dd803b03ba) (w 0xe641c281710305 0x4ec25e853100d2 0x9c089828d0ff2 0xa2400e808100ee)))) (q (q (q (w 0x77c0ee802d0ce6 0x15418b80710076 0x199c2e2866f0032 0x7dc05681bb066a) (w 0xd200cc0250cae 0x193c32b801904b2 0x18240288869004a 0x6601880150c86)) (q (w 0x204c3f3825f0969 0x16dc23b8349028e 0x1ac02b81130246 0x182436a862f0376) (w 0x2442e283150cce 0xb600a80310032 0x24436a80ed0c5d 0x6ec0168019062a))) (q (q (w 0x2c00a80310c12 0x6617c88788017 0xb601280310cad 0xd601f803d024d) (w 0x2d201dc0310c85 0x18c05980090156 0x11420383e907ce 0xaec13087e1023a)) (q (w 0x9406e8157053e 0x1c41958034807b 0xe142c28052806b 0x171400583410982) (w 0x4fc0e28282807f 0x1384247833b0e2e 0x1261e18834808b 0x15dc2c28623035e)))))) (q (q (q (q (q (w 0x15a404080450a12 0xd42c681bb007e 0x18cc00a860903ee 0x10cc00583410052) (w 0x1874333802d00be 0xbe417581ac806b 0x6ec39f818500ca 0x10cc0058341033e)) (q (w 0xfe2cd861d0cce 0x17c01a80150c12 0xd603c803b0062 0x1cfc201801900c9) (w 0xd42cd819f003e 0x10cc0dd861d0cce 0x1e344124019805a 0xe442b58535006e))) (q (q (w 0x154c1ed82070632 0xd641888019015a 0x1874333800b0682 0x10cc0dd80350122) (w 0xf200cc2ab005a 0x6342c686ad04ea 0x15ac24280370faa 0x19cc30e86670682)) (q (w 0xc1406980ad0556 0x16f436640378016 0x1a3c34d839102ee 0xdc3eb859a8077) (w 0xc6c18c803b09ae 0x197c15d80378aa6 0x19cc0dd80910032 0x5430480350dc2)))) (q (q (q (w 0x5dc1bc86cc8033 0xf6347869b0722 0x76c2598159028d 0x19a43088825094e) (w 0x135c2b584ff0a6a 0xb41ac8311007a 0xa8c21981bb0122 0xd42a983190636)) (q (w 0x1b34139831c808b 0x135c2a983190636 0xaec01d856b0092 0x199c30e80450cbe) (w 0x6431980910376 0x19cc21980150c12 0x14e01680350dc2 0x5dc00b80f110c1))) (q (q (w 0x14c2c2857d070a 0x15ac33480490462 0x11432f82bb0076 0x1f42a9831b0632) (w 0x187433380190c66 0xb421981bb0122 0x182401a86e10ce6 0xe640164017802a)) (q (w 0x6401b865e8033 0x1b8433981bb0122 0xe5400a8609006a 0xdc42894019802e) (w 0xe14073403786e6 0x21243cf85851016 0x15ac3348049006e 0x6ec0488359007a))))) (q (q (q (q (w 0x154c151802d0866 0x1240204037806a 0x197c01d856b090a 0x154c18d8319006e) (w 0x5c1ca80190c66 0x6ec37086730866 0xb400a86090122 0xc430e8667006a)) (q (w 0x8f200bc0310cde 0x3fc2be82190d06 0x11a00cc0a1103e 0x1634027802d8052) (w 0x7541fa844d0986 0xd60058033002e 0x1f42c6804f0b35 0xa431981f70f6a))) (q (q (w 0x113401a84db0e0a 0x195c00b81d507ea 0xe74012800b0066 0xce0128657002e) (w 0xd4c093829b0009 0xcac01780710472 0x8dc05c865f05c6 0xfd4261858d01ba)) (q (w 0x5c32b83bb0cce 0x2c01486330376 0x211c0824005804a 0x1a4436682710dc6) (w 0x10cc26b84d90d36 0x18cc00280170776 0x199c0dd803f0052 0x942e280330cae)))) (q (q (q (w 0x1b8432240058062 0x14321402f800a 0x18f41cb80188067 0x10cc1dd80330006) (w 0x1431d8017005e 0x132002c0250376 0x8a00cc461092e 0x195a011c031000a)) (q (w 0x25a017c02508d2 0x14d429e869b10de 0xd6420f806d0552 0x90403f875707a2) (w 0xfd41a086090006 0x1401783bb0866 0x8c00a80170016 0x540028038802b))) (q (q (w 0x5600d8018800b 0x66002867f002d 0x1415980750015 0x194a005c029002e) (w 0x1400180170026 0xe743764013804a 0x64c412816d07b2 0x6405f81bb002e)) (q (w 0x142a983190636 0x440b0816c8037 0xc6c18c801b0e06 0x18ac2ab855303f6) (w 0x2440098019017e 0xc00b80050566 0x2c16e85c50866 0xe01880430052)))))))) (q (q (q (q (w 0x1c9a002c0250cad 0xa34013400b8326 0x534038801d097a 0x18cc16981f705de) (w 0x19d41b6866f0052 0xd0400283990c86 0x142008c00300be 0x199c02f80110056)) (q (w 0x115c0044011805a 0x19bc194812d043a 0xdb4321805f001e 0x19d42e280290c66) (w 0x11c00180110c9e 0x35402840098052 0x160048091000a 0xd9a004c0fb00dd))) (q (q (w 0x16ec09e8223002a 0x1d3400583bb033e 0x22005c6910d06 0x1c161400f860a) (w 0xb4c19e804b08b6 0x1432f82a50052 0x21a400186750c86 0x1e00280290316)) (q (w 0x19bc32b822100bd 0x14014818b000e 0x42c64011804a 0x193c370867309d2) (w 0x195c014818b0022 0x19bc32180050cea 0x60018025000e 0x166c014807d0315)))) (q (q (q (w 0x8c2000c0050002 0xbbc010873502a2 0x1ee417786cf0626 0x62c10f82a30122) (w 0x199c32b80010052 0x1e01280050b8a 0x19d400283ad0cbd 0x4600180070c9e)) (q (w 0x4e27183030fa9 0x1432f800f0ce9 0x1b8433980130b1a 0x4433780070c9e) (w 0x9432b80010122 0xf3c006400f8006 0x7d4175850108be 0xd9c198844b09ba))) (q (q (w 0x6e403986910016 0x166c0cf84f90366 0x199c2e2801f001e 0xeec3b080910cea) (w 0x193c00086e10ce6 0x195c008866f000e 0x1632003c003004a 0x7fc27482e30012)) (q (w 0xa8c10f865f0cea 0x1c0c5807d0b36 0x19bc0008657000a 0xc400180250022) (w 0x310086 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h16 h20 h27 h28 h36 h44 h58 h59 h64 h79 h92 h100 h122 h128 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2720983 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1765,(R Z2885 u64 64),Z4072⟩,⟨(R u12 (R u10 Z474 10) 12),(R u36 Z2017 36),Z3395,(R u12 (R u10 Z474 10) 12)⟩,⟨(R u21 Z1048 21),Z2362,Z3708,(R u21 Z1048 21)⟩,⟨(R u92 (R (R Z1443 u76 76) u91 91) 92),(R Z2619 u59 59),Z3884,(R u92 (R (R Z1443 u76 76) u91 91) 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u36 Z1834 36),(R u122 (R u121 Z2976 121) 122),Z4100⟩,⟨(R (R Z639 u5 5) u15 15),(R Z2060 u100 100),Z3501,(R (R Z639 u5 5) u15 15)⟩,⟨(R u21 Z1131 21),Z2409,Z3755,(R u21 Z1131 21)⟩,⟨Z1518,Z2675,(R Z3982 u20 20),Z1518⟩⟩,⟨⟨(R Z268 u5 5),(R u101 (R Z1904 u69 69) 101),Z3178,Z4129⟩,⟨(R u79 Z761 79),(R (R Z2217 u105 105) u123 123),Z3574,(R u79 Z761 79)⟩,⟨Z1197,Z2435,Z3787,Z1197⟩,⟨(R u27 Z1571 27),Z2768,Z4016,(R u27 Z1571 27)⟩⟩,⟨⟨Z401,(R u37 Z1969 37),Z3317,Z4152⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z2325 u105 105) u125 125),Z3619,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2560,Z3835,(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),Z2830,Z4039,(R (R (R Z1632 u16 16) u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u36 Z1774 36),(R Z2910 u128 128),(R Z4076 u60 60)⟩,⟨(R u27 (R u12 Z515 12) 27),Z2025,Z3434,(R u27 (R u12 Z515 12) 27)⟩,⟨(R u85 Z1060 85),Z2371,Z3715,(R u85 Z1060 85)⟩,⟨(R u85 Z1487 85),(R (R Z2641 u113 113) u123 123),Z3907,(R u85 Z1487 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R u36 Z1844 36) u44 44),(R u122 (R u121 Z2980 121) 122),Z4116⟩,⟨(R u79 Z648 79),(R u57 Z2080 57),Z3521,(R u79 Z648 79)⟩,⟨(R u21 Z1144 21),Z2414,Z3760,(R u21 Z1144 21)⟩,⟨Z1540,Z2686,Z3991,Z1540⟩⟩,⟨⟨Z290,(R u37 Z1910 37),(R Z3183 u58 58),Z4135⟩,⟨(R u79 Z773 79),Z2252,Z3579,(R u79 Z773 79)⟩,⟨Z1213,(R (R (R Z2460 u16 16) u44 44) u64 64),Z3820,Z1213⟩,⟨(R u79 Z1587 79),Z2777,(R Z4023 u20 20),(R u79 Z1587 79)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R u37 Z1974 37),Z3322,(R Z4157 u60 60)⟩,⟨Z901,Z2335,Z3654,Z901⟩,⟨(R u10 Z1305 10),(R Z2566 u58 58),Z3868,(R u10 Z1305 10)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z2839,Z4043,(R u37 (R u1 Z1672 1) 37)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1808,(R u57 Z2925 57),Z4086⟩,⟨(R u27 (R u12 Z522 12) 27),Z2031,Z3445,(R u27 (R u12 Z522 12) 27)⟩,⟨(R u21 Z1077 21),Z2385,Z3721,(R u21 Z1077 21)⟩,⟨Z1503,(R Z2645 u123 123),Z3944,Z1503⟩⟩,⟨⟨Z141,(R u37 (R Z1888 u5 5) 37),(R u92 Z3098 92),Z4120⟩,⟨(R Z718 u74 74),(R (R Z2165 u74 74) u105 105),Z3546,(R Z718 u74 74)⟩,⟨(R u85 Z1166 85),(R u79 Z2418 79),Z3764,(R u85 Z1166 85)⟩,⟨Z1551,(R u37 (R u21 Z2719 21) 37),Z4000,Z1551⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1932 101),(R (R Z3233 u59 59) u64 64),Z4140⟩,⟨(R u79 Z806 79),(R (R Z2274 u76 76) u100 100),Z3603,(R u79 Z806 79)⟩,⟨Z1222,(R Z2484 u128 128),Z3825,Z1222⟩,⟨(R u79 Z1599 79),Z2811,(R Z4029 u20 20),(R u79 Z1599 79)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),(R u101 Z1987 101),Z3328,Z4163⟩,⟨(R u27 Z953 27),Z2343,Z3665,(R u27 Z953 27)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2600,Z3876,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z2850,(R Z4047 u60 60),(R u101 (R u65 Z1698 65) 101)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R u36 Z1819 36),(R (R (R u57 Z2929 57) u58 58) u59 59),Z4095⟩,⟨(R u79 Z556 79),Z2051,Z3491,(R u79 Z556 79)⟩,⟨(R u21 Z1083 21),Z2394,Z3742,(R u21 Z1083 21)⟩,⟨Z1513,(R u36 Z2650 36),Z3954,Z1513⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u101 Z1894 101),(R u57 Z3117 57),Z4124⟩,⟨(R Z722 u74 74),(R (R Z2193 u44 44) u59 59),Z3564,(R Z722 u74 74)⟩,⟨Z1182,Z2425,Z3778,Z1182⟩,⟨(R u27 Z1558 27),Z2753,Z4010,(R u27 Z1558 27)⟩⟩,⟨⟨(R u79 Z343 79),(R u101 Z1941 101),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4147⟩,⟨(R u79 Z813 79),(R u37 Z2281 37),Z3615,(R u79 Z813 79)⟩,⟨Z1227,(R u57 Z2490 57),Z3829,Z1227⟩,⟨(R (R Z1627 u16 16) u28 28),Z2815,(R Z4033 u20 20),(R (R Z1627 u16 16) u28 28)⟩⟩,⟨⟨(R u12 (R u10 Z470 10) 12),(R u101 Z2000 101),Z3339,(R u12 (R u10 Z470 10) 12)⟩,⟨Z969,Z2349,Z3677,Z969⟩,⟨(R (R u27 Z1367 27) u59 59),Z2613,Z3880,(R (R u27 Z1367 27) u59 59)⟩,⟨(R u36 Z1728 36),Z2869,Z4068,(R u36 Z1728 36)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u36 Z1770 36),(R Z2906 u128 128),Z4073⟩,⟨(R u12 (R u10 Z475 10) 12),Z2019,Z3417,(R u12 (R u10 Z475 10) 12)⟩,⟨(R u21 Z1050 21),Z2365,Z3710,(R u21 Z1050 21)⟩,⟨(R u21 Z1449 21),(R Z2620 u59 59),Z3885,(R u21 Z1449 21)⟩⟩,⟨⟨(R u1 Z99 1),(R (R u36 Z1839 36) u44 44),(R u122 (R u121 Z2977 121) 122),Z4102⟩,⟨(R (R Z640 u5 5) u15 15),(R u57 Z2067 57),Z3505,(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1133 21),Z2411,Z3756,(R u21 Z1133 21)⟩,⟨Z1525,Z2678,Z3983,Z1525⟩⟩,⟨⟨Z284,Z1905,(R (R Z3179 u58 58) u64 64),(R Z4130 u60 60)⟩,⟨(R u79 Z762 79),(R (R Z2219 u105 105) u123 123),Z3575,(R u79 Z762 79)⟩,⟨Z1202,Z2437,Z3789,Z1202⟩,⟨(R Z1577 u15 15),Z2770,(R Z4017 u20 20),(R Z1577 u15 15)⟩⟩,⟨⟨Z403,(R u37 Z1970 37),Z3318,Z4153⟩,⟨(R u21 (R u1 Z842 1) 21),Z2329,Z3620,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2562 u58 58),Z3854,(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u92 Z1643 92),Z2832,Z4040,(R u92 Z1643 92)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u36 Z1775 36),(R Z2911 u128 128),Z4081⟩,⟨(R u12 Z516 12),(R u36 Z2028 36),Z3436,(R u12 Z516 12)⟩,⟨(R u85 Z1066 85),Z2373,Z3716,(R u85 Z1066 85)⟩,⟨(R (R Z1496 u89 89) u125 125),(R (R Z2642 u113 113) u123 123),Z3909,(R (R Z1496 u89 89) u125 125)⟩⟩,⟨⟨(R u65 Z129 65),(R u37 Z1873 37),(R u122 (R u121 Z2981 121) 122),Z4117⟩,⟨Z654,Z2117,Z3522,Z654⟩,⟨(R u21 Z1145 21),(R u79 Z2415 79),Z3761,(R u21 Z1145 21)⟩,⟨Z1542,Z2691,Z3995,Z1542⟩⟩,⟨⟨Z293,(R u37 Z1911 37),(R (R Z3184 u58 58) u64 64),Z4136⟩,⟨(R u79 Z774 79),Z2255,Z3589,(R u79 Z774 79)⟩,⟨Z1214,(R (R (R Z2461 u16 16) u44 44) u64 64),Z3821,Z1214⟩,⟨Z1588,Z2791,(R Z4025 u20 20),Z1588⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z1983,Z3323,Z4158⟩,⟨(R Z904 u20 20),Z2339,Z3656,(R Z904 u20 20)⟩,⟨(R (R Z1310 u28 28) u58 58),(R Z2567 u58 58),Z3873,(R (R Z1310 u28 28) u58 58)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z2840,Z4044,(R u37 (R u1 Z1677 1) 37)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1811,(R u57 Z2926 57),Z4088⟩,⟨(R u27 Z528 27),Z2045,Z3447,(R u27 Z528 27)⟩,⟨(R u21 Z1078 21),Z2387,Z3722,(R u21 Z1078 21)⟩,⟨Z1504,(R (R Z2646 u113 113) u123 123),Z3946,Z1504⟩⟩,⟨⟨(R u12 Z146 12),(R u101 Z1889 101),(R u57 Z3106 57),(R Z4121 u60 60)⟩,⟨(R Z719 u74 74),Z2170,Z3550,(R Z719 u74 74)⟩,⟨(R u85 Z1170 85),Z2420,Z3769,(R u85 Z1170 85)⟩,⟨Z1553,(R u37 (R u21 Z2720 21) 37),Z4002,Z1553⟩⟩,⟨⟨Z333,(R u101 Z1933 101),(R (R Z3234 u59 59) u64 64),Z4141⟩,⟨(R u79 Z807 79),(R (R Z2275 u76 76) u100 100),Z3610,(R u79 Z807 79)⟩,⟨Z1223,(R Z2485 u128 128),Z3826,Z1223⟩,⟨(R Z1601 u91 91),Z2812,(R Z4030 u20 20),(R Z1601 u91 91)⟩⟩,⟨⟨(R u12 (R u10 Z460 10) 12),(R u101 Z1988 101),Z3331,(R Z4165 u60 60)⟩,⟨(R u27 Z954 27),Z2345,Z3668,(R u27 Z954 27)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),Z2601,Z3877,(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z1712,Z2855,Z4048,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u36 Z1822 36),(R u122 (R u121 Z2973 121) 122),Z4096⟩,⟨(R (R Z562 u76 76) u91 91),Z2052,Z3495,(R (R Z562 u76 76) u91 91)⟩,⟨(R u85 Z1106 85),Z2399,Z3746,(R u85 Z1106 85)⟩,⟨Z1514,(R u36 Z2653 36),(R Z3958 u60 60),Z1514⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R u101 Z1895 101),(R u57 Z3118 57),Z4125⟩,⟨(R Z723 u74 74),(R (R Z2194 u44 44) u59 59),Z3568,(R Z723 u74 74)⟩,⟨Z1190,(R u79 Z2426 79),Z3780,Z1190⟩,⟨(R u27 Z1560 27),Z2764,(R Z4011 u60 60),(R u27 Z1560 27)⟩⟩,⟨⟨Z372,Z1958,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4148⟩,⟨Z817,(R u37 Z2284 37),Z3616,Z817⟩,⟨Z1228,Z2511,Z3830,Z1228⟩,⟨(R (R Z1628 u28 28) u64 64),Z2823,Z4035,(R (R Z1628 u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u10 Z471 10) 12),Z2009,Z3341,(R u12 (R u10 Z471 10) 12)⟩,⟨Z972,Z2351,Z3680,Z972⟩,⟨(R u92 Z1431 92),(R Z2615 u59 59),Z3881,(R u92 Z1431 92)⟩,⟨Z1729,(R Z2880 u64 64),Z4069,Z1729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u36 Z1771 36),(R Z2907 u128 128),Z4074⟩,⟨(R u10 Z484 10),(R u36 Z2022 36),Z3432,(R u10 Z484 10)⟩,⟨(R u21 Z1052 21),Z2368,Z3712,(R u21 Z1052 21)⟩,⟨(R u21 Z1452 21),Z2630,Z3886,(R u21 Z1452 21)⟩⟩,⟨⟨(R u1 Z100 1),(R (R u36 Z1842 36) u44 44),(R u122 (R u121 Z2978 121) 122),Z4114⟩,⟨(R u79 Z645 79),(R u57 Z2070 57),Z3517,(R u79 Z645 79)⟩,⟨(R u21 Z1140 21),(R u79 Z2412 79),Z3758,(R u21 Z1140 21)⟩,⟨Z1529,Z2680,Z3984,Z1529⟩⟩,⟨⟨Z287,(R u37 Z1907 37),(R (R Z3180 u58 58) u64 64),Z4131⟩,⟨(R u79 Z771 79),(R (R Z2220 u105 105) u123 123),Z3577,(R u79 Z771 79)⟩,⟨(R Z1203 u20 20),(R (R Z2456 u44 44) u64 64),Z3792,(R Z1203 u20 20)⟩,⟨(R u79 Z1582 79),Z2771,(R Z4020 u20 20),(R u79 Z1582 79)⟩⟩,⟨⟨Z404,(R u37 Z1971 37),Z3319,Z4154⟩,⟨(R u21 (R u1 Z849 1) 21),Z2330,Z3652,(R u21 (R u1 Z849 1) 21)⟩,⟨Z1288,(R Z2563 u58 58),Z3861,Z1288⟩,⟨(R Z1656 u128 128),Z2837,Z4041,(R Z1656 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1782,(R u57 Z2923 57),Z4082⟩,⟨(R u27 (R u12 Z520 12) 27),(R u36 Z2029 36),Z3437,(R u27 (R u12 Z520 12) 27)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2382,Z3718,(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1500,(R Z2643 u113 113),(R Z3915 u60 60),Z1500⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1875 37),(R u122 (R u121 Z2982 121) 122),Z4118⟩,⟨Z671,(R u10 Z2135 10),Z3524,Z671⟩,⟨(R u85 Z1156 85),Z2416,Z3762,(R u85 Z1156 85)⟩,⟨Z1543,(R u37 (R u21 Z2710 21) 37),Z3996,Z1543⟩⟩,⟨⟨(R Z296 u69 69),(R u37 Z1913 37),Z3211,Z4137⟩,⟨(R u79 Z775 79),(R (R Z2271 u76 76) u100 100),Z3591,(R u79 Z775 79)⟩,⟨Z1216,(R Z2482 u128 128),Z3823,Z1216⟩,⟨(R u79 Z1589 79),Z2804,(R Z4026 u20 20),(R u79 Z1589 79)⟩⟩,⟨⟨(R u1 Z417 1),(R u101 Z1985 101),Z3325,Z4160⟩,⟨(R Z906 u20 20),Z2340,Z3661,(R Z906 u20 20)⟩,⟨(R u27 Z1352 27),Z2594,Z3874,(R u27 Z1352 27)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z2841,Z4045,(R u37 (R u1 Z1678 1) 37)⟩⟩⟩,⟨⟨⟨Z35,(R Z1813 u100 100),(R u57 Z2927 57),Z4090⟩,⟨(R u27 Z532 27),Z2046,Z3449,(R u27 Z532 27)⟩,⟨(R u21 Z1079 21),Z2388,Z3724,(R u21 Z1079 21)⟩,⟨Z1507,Z2647,Z3950,Z1507⟩⟩,⟨⟨(R u36 Z148 36),(R u101 Z1890 101),(R u57 Z3111 57),Z4122⟩,⟨(R Z720 u74 74),Z2181,Z3551,(R Z720 u74 74)⟩,⟨(R u85 Z1171 85),(R u79 Z2421 79),Z3775,(R u85 Z1171 85)⟩,⟨(R u27 Z1554 27),(R u101 (R u85 Z2736 85) 101),Z4004,(R u27 Z1554 27)⟩⟩,⟨⟨(R u79 Z334 79),(R u101 Z1934 101),(R (R Z3236 u59 59) u64 64),Z4142⟩,⟨(R u79 Z811 79),Z2276,Z3613,(R u79 Z811 79)⟩,⟨Z1225,(R Z2486 u128 128),Z3827,Z1225⟩,⟨Z1606,Z2813,(R (R Z4031 u20 20) u60 60),Z1606⟩⟩,⟨⟨(R u12 (R u10 Z462 10) 12),(R u101 Z1995 101),Z3333,(R Z4166 u60 60)⟩,⟨(R u27 Z956 27),Z2346,Z3670,(R u27 Z956 27)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z2604,Z3878,(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u36 Z1724 36),Z2859,Z4049,(R u36 Z1724 36)⟩⟩⟩,⟨⟨⟨Z88,(R u36 Z1825 36),(R u122 (R u121 Z2974 121) 122),(R Z4097 u60 60)⟩,⟨(R u12 (R u10 Z567 10) 12),Z2053,Z3496,(R u12 (R u10 Z567 10) 12)⟩,⟨(R u85 Z1112 85),(R Z2404 u15 15),Z3749,(R u85 Z1112 85)⟩,⟨Z1515,(R u36 Z2659 36),Z3959,Z1515⟩⟩,⟨⟨Z173,(R u101 Z1896 101),Z3158,Z4126⟩,⟨(R u79 Z753 79),(R (R Z2195 u44 44) u59 59),Z3570,(R u79 Z753 79)⟩,⟨Z1191,(R u79 Z2427 79),Z3784,Z1191⟩,⟨Z1562,Z2765,(R Z4012 u60 60),Z1562⟩⟩,⟨⟨(R Z378 u16 16),(R u37 Z1960 37),(R (R Z3261 u125 125) u128 128),Z4150⟩,⟨Z818,(R u37 Z2287 37),Z3617,Z818⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2541,Z3832,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),Z2824,Z4036,(R (R (R Z1629 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u10 Z472 10) 12),Z2011,Z3378,(R u12 (R u10 Z472 10) 12)⟩,⟨(R Z983 u91 91),Z2356,Z3684,(R Z983 u91 91)⟩,⟨(R u92 Z1435 92),(R Z2616 u59 59),Z3882,(R u92 Z1435 92)⟩,⟨Z1756,(R Z2881 u64 64),Z4070,Z1756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u36 Z1773 36),Z2908,Z4075⟩,⟨Z512,(R u36 Z2023 36),Z3433,Z512⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2370,Z3713,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1470,Z2639,Z3901,Z1470⟩⟩,⟨⟨(R u1 Z102 1),(R (R u36 Z1843 36) u44 44),(R u122 (R u121 Z2979 121) 122),Z4115⟩,⟨(R u79 Z647 79),(R u57 Z2076 57),Z3519,(R u79 Z647 79)⟩,⟨(R u21 Z1142 21),Z2413,Z3759,(R u21 Z1142 21)⟩,⟨Z1532,Z2682,Z3988,Z1532⟩⟩,⟨⟨Z288,(R u37 Z1908 37),(R (R Z3181 u58 58) u64 64),Z4134⟩,⟨(R u79 Z772 79),Z2250,Z3578,(R u79 Z772 79)⟩,⟨(R Z1205 u20 20),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3816,(R Z1205 u20 20)⟩,⟨Z1583,Z2773,(R Z4021 u20 20),Z1583⟩⟩,⟨⟨Z405,(R u37 Z1972 37),Z3321,(R Z4156 u60 60)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2332,Z3653,(R u85 (R u65 Z868 65) 85)⟩,⟨(R u10 Z1296 10),(R Z2565 u58 58),Z3866,(R u10 Z1296 10)⟩,⟨Z1659,Z2838,Z4042,Z1659⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1785,(R u57 Z2924 57),Z4084⟩,⟨(R u12 Z521 12),(R u36 Z2030 36),Z3439,(R u12 Z521 12)⟩,⟨Z1076,Z2383,Z3719,Z1076⟩,⟨Z1501,(R (R Z2644 u113 113) u123 123),Z3916,Z1501⟩⟩,⟨⟨Z139,(R u37 Z1879 37),(R u122 (R u92 Z3093 92) 122),Z4119⟩,⟨Z705,(R (R Z2138 u44 44) u58 58),Z3525,Z705⟩,⟨(R u85 Z1157 85),(R u79 Z2417 79),Z3763,(R u85 Z1157 85)⟩,⟨Z1545,(R u37 (R u21 Z2716 21) 37),Z3998,Z1545⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1931,(R (R Z3232 u59 59) u64 64),(R Z4138 u60 60)⟩,⟨(R u79 Z805 79),(R (R Z2273 u76 76) u100 100),Z3602,(R u79 Z805 79)⟩,⟨Z1220,Z2483,Z3824,Z1220⟩,⟨(R u79 Z1595 79),Z2806,(R Z4028 u20 20),(R u79 Z1595 79)⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1986 101),Z3327,(R Z4162 u60 60)⟩,⟨Z936,Z2341,Z3663,Z936⟩,⟨(R u27 Z1358 27),Z2598,Z3875,(R u27 Z1358 27)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z2849,Z4046,(R u101 (R u65 Z1692 65) 101)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R Z1814 u100 100),(R u57 Z2928 57),Z4093⟩,⟨(R u79 Z551 79),Z2047,Z3488,(R u79 Z551 79)⟩,⟨(R u21 Z1080 21),Z2390,Z3735,(R u21 Z1080 21)⟩,⟨Z1511,Z2648,Z3952,Z1511⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u101 Z1891 101),(R u57 Z3112 57),Z4123⟩,⟨Z721,(R (R Z2191 u44 44) u59 59),Z3563,Z721⟩,⟨Z1180,(R u79 Z2424 79),Z3776,Z1180⟩,⟨Z1557,(R u101 (R u85 Z2742 85) 101),Z4007,Z1557⟩⟩,⟨⟨(R u79 Z335 79),(R u101 Z1935 101),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z4145 u60 60)⟩,⟨(R u79 Z812 79),(R u37 Z2278 37),Z3614,(R u79 Z812 79)⟩,⟨Z1226,(R Z2487 u128 128),Z3828,Z1226⟩,⟨Z1608,Z2814,(R Z4032 u20 20),Z1608⟩⟩,⟨⟨(R u12 (R u10 Z463 10) 12),(R u101 Z1996 101),Z3337,Z4167⟩,⟨(R Z959 u20 20),Z2348,Z3675,(R Z959 u20 20)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),Z2607,Z3879,(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R u36 Z1726 36),Z2863,Z4066,(R u36 Z1726 36)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u36 Z1831 36),(R u122 (R u121 Z2975 121) 122),(R Z4098 u60 60)⟩,⟨(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44),Z2057,Z3500,(R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44)⟩,⟨(R u21 Z1130 21),(R Z2406 u15 15),Z3752,(R u21 Z1130 21)⟩,⟨Z1516,Z2674,(R Z3981 u20 20),Z1516⟩⟩,⟨⟨Z179,(R u101 Z1898 101),Z3166,Z4128⟩,⟨(R u79 Z756 79),(R Z2196 u59 59),Z3572,(R u79 Z756 79)⟩,⟨Z1196,(R u79 Z2428 79),Z3786,Z1196⟩,⟨(R u27 Z1566 27),Z2767,Z4014,(R u27 Z1566 27)⟩⟩,⟨⟨Z400,(R u37 Z1961 37),(R (R Z3263 u123 123) u125 125),(R Z4151 u60 60)⟩,⟨Z819,Z2299,Z3618,Z819⟩,⟨(R u57 Z1245 57),Z2554,Z3833,(R u57 Z1245 57)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z2829,Z4037,(R (R (R Z1631 u16 16) u28 28) u64 64)⟩⟩,⟨⟨(R u12 (R u10 Z473 10) 12),(R u36 Z2016 36),Z3385,(R u12 (R u10 Z473 10) 12)⟩,⟨(R u21 Z1044 21),Z2359,Z3707,(R u21 Z1044 21)⟩,⟨(R u92 Z1438 92),(R Z2618 u59 59),Z3883,(R u92 Z1438 92)⟩,⟨(R Z1761 u100 100),(R Z2884 u64 64),Z4071,(R Z1761 u100 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
