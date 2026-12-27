import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s2677677 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16107044931) (lf 57349) (lf 57349)) (lf 26391030841352) (lf 15906480325) (lf 8892402629997261095088)) (node (lf 84122371432581) (lf 11745419407) (lf 6376022039) (lf 141304224751841)) (node (lf 1220741) (lf 34088551759894) (lf 141302345490649) (lf 3178821)) (node (lf 303139) (lf 1597507) (lf 1007723) (lf 11275624488))) (node (node (node (lf 1409359877) (lf 131956697071716) (lf 1409359877) (lf 1409359877)) (lf 368675) (lf 14027448519) (lf 2056403)) (node (lf 1216014783430647814) (lf 16174686383) (lf 6376087579) (lf 3326211)) (node (lf 100615582834823) (lf 12819341499) (lf 59380406698052) (lf 3293533)) (node (lf 55528894275589) (lf 15369543813) (lf 110016824868412175078228012) (lf 1925283))) (node (node (node (lf 1105927) (lf 138555109113976) (lf 1105927) (lf 1105927)) (lf 1053944579064430754) (lf 5436448785) (lf 140754200363224)) (node (lf 936828446616682632) (lf 3557187603) (lf 1810651) (lf 3293473)) (node (lf 118757524684948) (lf 16980091067) (lf 61029808136231) (lf 3187075)) (node (lf 30239724216359) (lf 43985163288584) (lf 7584211023) (lf 136350717116456))) (node (node (lf 1122313) (lf 15906349229) (lf 1728595) (lf 68727664902204)) (node (lf 29138736029715) (lf 32988906012692) (lf 6510338127) (lf 3309867)) (node (lf 120956615032972) (lf 1564859) (lf 128108608659625) (lf 10200834072)) (node (lf 100617059360903) (lf 1925327) (lf 62129722499121) (lf 125356540198966)))) (node (node (node (node (lf 286739) (lf 16912449603) (lf 286739) (lf 286739)) (lf 97318121824393) (lf 15906480269) (lf 1007715)) (node (lf 756683911430455428) (lf 8781505959783715618958) (lf 6308904982) (lf 17249050849)) (node (lf 30238247673875) (lf 1107989974220161190) (lf 1153045214564942040) (lf 3342661)) (node (lf 1351843) (lf 811075) (lf 2056427) (lf 12215148598))) (node (node (node (lf 4630683653) (lf 15772467302) (lf 4630683653) (lf 4630683653)) (lf 483363) (lf 14966972615) (lf 1728691)) (node (lf 11745239183) (lf 132503030833321) (lf 9224371956933029675162) (lf 3227925)) (node (lf 1253401) (lf 12550824091) (lf 130307766132933) (lf 3228003)) (node (lf 125905692598437) (lf 6912860231) (lf 139104396091597) (lf 16912449571))) (node (node (lf 2617434119) (lf 7315267629) (lf 7583965201) (lf 8389615675)) (node (lf 1204243) (lf 12282405043) (lf 139103322218701) (lf 3227941)) (node (lf 155035032051730) (lf 1548461) (lf 60480052314150) (lf 92368640737296)) (node (lf 56628540153895) (lf 647245) (lf 110620845065368920025317422) (lf 13087703092))) (node (node (lf 2751537159) (lf 4228259887) (lf 1728659) (lf 1153060609606910140)) (node (lf 10268876947) (lf 103915996881045) (lf 15101321423) (lf 3227955)) (node (lf 12819062935) (lf 12819325111) (lf 136905372803301) (lf 100065759117336)) (node (lf 6715398561535624495238) (lf 1679437) (lf 62129789599792) (lf 131953610063926)))) (node (node (node (node (lf 1597573) (lf 15033262176) (lf 1597573) (lf 1597573)) (lf 128104984289417) (lf 6376005711) (lf 811059)) (node (lf 1155085) (lf 62125695672361) (lf 15101272217) (lf 17248952545)) (node (lf 3691192343) (lf 9076653868811560468630) (lf 1859683) (lf 3260747)) (node (lf 1351717) (lf 1859779) (lf 62129722662957) (lf 15033172003))) (node (node (node (lf 11074084997) (lf 16107044971) (lf 11074084997) (lf 11074084997)) (lf 1417379) (lf 14966972559) (lf 16577781943)) (node (lf 13892968591) (lf 11879653521) (lf 1567305453124927564) (lf 3326231)) (node (lf 18143619751945) (lf 68723570860085) (lf 1062977070778040516) (lf 3309933)) (node (lf 99517413499013) (lf 6912860231) (lf 130307497500845) (lf 11274838056))) (node (node (lf 11208302727) (lf 11879686309) (lf 123709085573265) (lf 16980598971)) (node (lf 3422740499) (lf 12282388627) (lf 1810637) (lf 3227943)) (node (lf 1532059) (lf 139100905971885) (lf 9076870068535266394310) (lf 123154966773776)) (node (lf 88858040197222780681601030) (lf 876635) (lf 131407143362735) (lf 12080472116))) (node (node (lf 2751537157) (lf 7449468967) (lf 14832836805) (lf 8255299679)) (node (lf 12147925139) (lf 846776247694688404) (lf 53332690051105) (lf 3277117)) (node (lf 122058542629014) (lf 17248542897) (lf 1080992019110461608) (lf 125354526933016)) (node (lf 26940786663461) (lf 6241755205) (lf 132507191877809) (lf 15033983072)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 1044928033423917192) (lf 5302181903) (lf 2023651)) (node (lf 11610988677) (lf 11879702697) (lf 1794139) (lf 3195139)) (node (lf 10268893331) (lf 4094124059) (lf 1876069) (lf 3178845)) (node (lf 55528894308389) (lf 6778560517) (lf 68726792429645) (lf 15435874339))) (node (node (node (lf 11074183301) (lf 16912449643) (lf 11074183301) (lf 11074183301)) (lf 1532079) (lf 7583965263) (lf 1153058410315186392)) (node (lf 2951695233922430500872) (lf 8855234388183685070992) (lf 15101305051) (lf 3326235)) (node (lf 17593863929864) (lf 12685107381) (lf 1062977070777794724) (lf 3285391)) (node (lf 6641602578041397330052) (lf 5436399685) (lf 1957999) (lf 126455112319016))) (node (node (lf 11208417415) (lf 12684992677) (lf 132505178579089) (lf 68727732019293)) (node (lf 10403111059) (lf 33538661834773) (lf 6510338139) (lf 3162411)) (node (lf 10403094669) (lf 4228341815) (lf 9076870068535266164902) (lf 15771762704)) (node (lf 127005338443943) (lf 1794253) (lf 1974385) (lf 138550545711156))) (node (node (lf 2751668233) (lf 11879702695) (lf 118761350267028) (lf 8188182590)) (node (lf 99516071190661) (lf 34638307581975) (lf 53332622934048) (lf 3277119)) (node (lf 53328528744465) (lf 17181425852) (lf 1925227) (lf 131951596797976)) (node (lf 216195324652584968) (lf 14832771277) (lf 141303419314353) (lf 15436636262))))) (node (node (node (node (node (lf 286725) (lf 16107724912) (lf 286725) (lf 286725)) (lf 26391030824968) (lf 13758931085) (lf 9445818464107209818288)) (node (lf 92918464454789) (lf 16040452263) (lf 5570617367) (lf 17249050873)) (node (lf 1482901) (lf 105015642742935) (lf 141302345441489) (lf 3195205)) (node (lf 319523) (lf 565315) (lf 1941739) (lf 12080021539))) (node (node (node (lf 2483101701) (lf 136354743648356) (lf 2483101701) (lf 2483101701)) (lf 483373) (lf 14966989007) (lf 2056371)) (node (lf 9731956871) (lf 132503030849681) (lf 4501428942933745877018) (lf 3350935)) (node (lf 12282159251) (lf 16845873339) (lf 59380406698020) (lf 3342685)) (node (lf 88255274378863047984037892) (lf 1026932878448541828) (lf 139104396091621) (lf 16107044899))) (node (node (lf 1543577607) (lf 1417261) (lf 62128917192781) (lf 2056315)) (node (lf 936845489248256140) (lf 3959873587) (lf 15101305037) (lf 3326241)) (node (lf 118757524684936) (lf 12685058221) (lf 60480052543558) (lf 3219847)) (node (lf 25841275035655) (lf 4698177544) (lf 7584210991) (lf 138549740404776))) (node (node (lf 1140924423) (lf 15906218125) (lf 745555) (lf 68727664771132)) (node (lf 29138736029701) (lf 29140413874196) (lf 778331) (lf 3326251)) (node (lf 120958896783508) (lf 12819292335) (lf 136905372803303) (lf 10939990040)) (node (lf 127005875364007) (lf 1794243) (lf 62129789829200) (lf 126456051843126)))) (node (node (node (node (lf 9518817198302440767492) (lf 16913031292) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128104984289447) (lf 8707854109071898083468) (lf 1007699)) (node (lf 756688309476966532) (lf 1450033) (lf 5503500310) (lf 141303956250849)) (node (lf 1677910035) (lf 1107989974220161174) (lf 1153045214564942032) (lf 3162443)) (node (lf 1368227) (lf 1614019) (lf 1941613) (lf 1597475))) (node (node (node (lf 4630814725) (lf 131956831289446) (lf 4630814725) (lf 4630814725)) (lf 876603) (lf 16040714439) (lf 1126035161941164210)) (node (lf 13892722831) (lf 11879686289) (lf 1810525) (lf 3277077)) (node (lf 18143619768341) (lf 16845856923) (lf 130307766132901) (lf 3309923)) (node (lf 99517145063557) (lf 843847) (lf 139104396091565) (lf 16912769148))) (node (node (lf 4764917767) (lf 4094009381) (lf 62128917192721) (lf 1007707)) (node (lf 1543675923) (lf 12550840499) (lf 15101305037) (lf 3309861)) (node (lf 155037179535378) (lf 16980091053) (lf 135805324288167) (lf 98965710602256)) (node (lf 56627600613383) (lf 745549) (lf 132507192058063) (lf 123157382692916))) (node (node (lf 1140924421) (lf 7449485359) (lf 14564352197) (lf 1153060609606779068)) (node (lf 10268876947) (lf 103366241173668) (lf 123160269373646) (lf 3309875)) (node (lf 14966546583) (lf 12819292335) (lf 132506789388457) (lf 10201096216)) (node (lf 8486285992611741450374) (lf 5436448837) (lf 62129655382064) (lf 136351656640566)))) (node (node (node (node (lf 1204359) (lf 15772418144) (lf 1204359) (lf 1204359)) (lf 792726454291169416) (lf 7449747535) (lf 679987)) (node (lf 9731940485) (lf 62125695672337) (lf 16711884953) (lf 1157563659344281824)) (node (lf 3691175955) (lf 1531963) (lf 6913040483) (lf 3293515)) (node (lf 29140078370853) (lf 1613893) (lf 68727060930637) (lf 15033720928))) (node (node (node (lf 13221568645) (lf 16108052592) (lf 13221568645) (lf 13221568645)) (lf 1532077) (lf 8781650092566125265038) (lf 2039929)) (node (lf 927837190414786694) (lf 16174686377) (lf 1567320846489067610) (lf 3195163)) (node (lf 17593863946260) (lf 68723570810925) (lf 1062977070778040484) (lf 3342701)) (node (lf 125906229502117) (lf 6912794631) (lf 8855504637150434525356) (lf 13087604776))) (node (node (lf 13355786375) (lf 12685025453) (lf 132505178595473) (lf 16846119099)) (node (lf 3025491222364862709779) (lf 12550824083) (lf 2072797) (lf 3260711)) (node (lf 1794203) (lf 16980091061) (lf 9076870068535266394278) (lf 125353990062096)) (node (lf 88859811084653856798556166) (lf 12175328519692063703106) (lf 1080995317913796814) (lf 15772057652))) (node (node (lf 22541666230281) (lf 4228243471) (lf 14564237461) (lf 8255168575)) (node (lf 10268876933) (lf 103366241058964) (lf 53332689952801) (lf 3309885)) (node (lf 122058542629006) (lf 17248526513) (lf 1117020816129425576) (lf 126454038577176)) (node (lf 22542605918217) (lf 7315497029) (lf 141303419347177) (lf 15301640259)))) (node (node (node (node (lf 1597587) (lf 126459138850916) (lf 1597587) (lf 1597587)) (lf 1044931881915957384) (lf 7449862223) (lf 2023635)) (node (lf 13758472325) (lf 97318524493969) (lf 6376104027) (lf 3227907)) (node (lf 100615582834835) (lf 8254890043) (lf 59930162520133) (lf 3195229)) (node (lf 55528088969221) (lf 11953940561512599404548) (lf 68726792429613) (lf 15436374118))) (node (node (node (lf 13221666949) (lf 16913358972) (lf 13221666949) (lf 13221666949)) (lf 1925295) (lf 62128917192783) (lf 140754200477928)) (node (lf 97316511015053) (lf 1466419) (lf 139103322218715) (lf 3178785)) (node (lf 119307280507017) (lf 1548475) (lf 1892455) (lf 3309935)) (node (lf 8412490009117514285188) (lf 5436399625) (lf 7584211047) (lf 11275165736))) (node (node (lf 13355901063) (lf 11611185293) (lf 132506252353681) (lf 68727731888189)) (node (lf 12013756563) (lf 29140480991253) (lf 6510338139) (lf 3195179)) (node (lf 12684845197) (lf 4228309039) (lf 9076870067985174806694) (lf 131951059927056)) (node (lf 100616656707719) (lf 1925325) (lf 62129856946257) (lf 12214362166))) (node (node (lf 84122371432583) (lf 12819243183) (lf 120960373522580) (lf 8188051518)) (node (lf 10268876933) (lf 34088551858214) (lf 53332622835744) (lf 3309887)) (node (lf 158331889188880) (lf 140750240579760) (lf 893035) (lf 136349643374616)) (node (lf 26391030841380) (lf 15906513101) (lf 132506789224625) (lf 1925187))))) (node (node (node (node (node (lf 155655) (lf 16643981379) (lf 155655) (lf 155655)) (lf 97318121824421) (lf 15906611405) (lf 9445818464106941382832)) (node (lf 92919001325701) (lf 16040583343) (lf 6375923735) (lf 141304224686305)) (node (lf 12147925125) (lf 135801968320663) (lf 9445746397716005191888) (lf 3227973)) (node (lf 417827) (lf 581699) (lf 1958123) (lf 12080930868))) (node (node (node (lf 4630585349) (lf 138553766936676) (lf 4630585349) (lf 4630585349)) (lf 385059) (lf 16040730831) (lf 1859795)) (node (lf 96216999387271) (lf 11879686313) (lf 14967087323) (lf 3211535)) (node (lf 12282159239) (lf 12819325083) (lf 55531914428452) (lf 3318163)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 132507057823949) (lf 16107462768))) (node (node (lf 2617319431) (lf 3288703013) (lf 7584096337) (lf 1024123)) (node (lf 936845489248256136) (lf 3691405331) (lf 16980386013) (lf 3178789)) (node (lf 118757524668552) (lf 1548469) (lf 60480052543526) (lf 83572547584016)) (node (lf 56628003282983) (lf 5369282568) (lf 7449927759) (lf 100067638165556))) (node (node (lf 22541666164743) (lf 1433647) (lf 679955) (lf 68726725247036)) (node (lf 1243006692703223812) (lf 32988905898004) (lf 778319) (lf 3178801)) (node (lf 120958896783500) (lf 1564855) (lf 132506789404841) (lf 92369177608216)) (node (lf 127005338427527) (lf 1925339) (lf 62129789829168) (lf 12214689846)))) (node (node (node (node (lf 1106053) (lf 125359358771296) (lf 1106053) (lf 1106053)) (lf 128104447402121) (lf 1695823) (lf 1007667)) (node (lf 756688309946753158) (lf 62125695688745) (lf 6308806678) (lf 17249018097)) (node (lf 30238247673863) (lf 1107986125593821334) (lf 1153045214564909264) (lf 3195211)) (node (lf 1466531) (lf 1630403) (lf 68727060930661) (lf 1335363))) (node (node (node (lf 9463472261) (lf 136354877866086) (lf 9463472261) (lf 9463472261)) (lf 10994736881380318609442) (lf 13893165199) (lf 16712130791)) (node (lf 11745222791) (lf 16174686381) (lf 68725987057755) (lf 3211543)) (node (lf 13745439023113) (lf 9224227824150620029082) (lf 128108474179749) (lf 3342691)) (node (lf 125906229469349) (lf 581639) (lf 139104127590605) (lf 98967321215016))) (node (node (lf 4765048839) (lf 7315234853) (lf 101553901350691461298487312) (lf 1007675)) (node (lf 3422724115) (lf 12148170899) (lf 16980386013) (lf 3162407)) (node (lf 155037179789339) (lf 2072765) (lf 128108608413863) (lf 100065222246416)) (node (lf 56628540203047) (lf 876621) (lf 132507192058031) (lf 125356405981236))) (node (node (lf 22541666164741) (lf 4228243495) (lf 14564352149) (lf 1139548160517701820)) (node (lf 12147925139) (lf 103366241173652) (lf 1843297) (lf 3178813)) (node (lf 12819062927) (lf 12819341489) (lf 136904835899561) (lf 13087473688)) (node (lf 8486322024707295297670) (lf 6241787981) (lf 132507192107217) (lf 138550679928886)))) (node (node (node (node (lf 1335431) (lf 131956428636256) (lf 1335431) (lf 1335431)) (lf 1044931881915957412) (lf 6375989319) (lf 67076786634802)) (node (lf 11611021453) (lf 62125695639569) (lf 136904298930329) (lf 3162371)) (node (lf 3691175943) (lf 4228358203) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 55528357437477) (lf 6778626117) (lf 68727060930605) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 16643981419) (lf 11074117765) (lf 11074117765)) (lf 1925293) (lf 1712209) (lf 141303956300009)) (node (lf 1187857) (lf 132503030800529) (lf 1567320846287716428) (lf 3244315)) (node (lf 13745371906056) (lf 1423171021246464044) (lf 1044961022799544484) (lf 3211631)) (node (lf 125905692565637) (lf 127007486173319) (lf 9298240007368015970476) (lf 123156577386536))) (node (node (lf 11208351879) (lf 11879686285) (lf 132506252353741) (lf 1135045110511911098)) (node (lf 10134659219) (lf 6863008549520194945170) (lf 16980353229) (lf 3309863)) (node (lf 12550627475) (lf 16980091053) (lf 8781695141208057757862) (lf 126453501706256)) (node (lf 88859811120685952352403462) (lf 1695949) (lf 1080995317913600174) (lf 131953475846196))) (node (node (lf 1677860873) (lf 7449600047) (lf 120960776290500) (lf 7449862207)) (node (lf 12147957909) (lf 1499191) (lf 53332555735073) (lf 3162431)) (node (lf 122058542596238) (lf 12752224432) (lf 1117024664621465768) (lf 10201423896)) (node (lf 26940786663433) (lf 7315628109) (lf 132507057856721) (lf 15302418532)))) (node (node (node (node (lf 873787397950718084) (lf 15301697636) (lf 873787397950718084) (lf 873787397950718084)) (lf 1044931881915941000) (lf 7449731087) (lf 2023603)) (node (lf 13758734477) (lf 132503030849705) (lf 6241869907) (lf 3252619)) (node (lf 10268893319) (lf 4228341811) (lf 59930162520101) (lf 3244381)) (node (lf 55528894341157) (lf 15369609413) (lf 110016382146554406048989228) (lf 1925155))) (node (node (node (lf 13221798021) (lf 136355548954736) (lf 13221798021) (lf 13221798021)) (lf 1532067) (lf 6510223437) (lf 140754200477912)) (node (lf 97316510998665) (lf 3691421747) (lf 15101305051) (lf 3211553)) (node (lf 84122707067016) (lf 16980091067) (lf 61029808365607) (lf 3342703)) (node (lf 8412526040113556504708) (lf 5436383241) (lf 62129856897103) (lf 15771959336))) (node (node (lf 13356032135) (lf 15906218149) (lf 1008921229322190992) (lf 68726792364093)) (node (lf 7748434236364146507923) (lf 33538661720085) (lf 6510338127) (lf 3244331)) (node (lf 12684796045) (lf 1432179320012849198) (lf 132506789404901) (lf 136349106503696)) (node (lf 127005875314855) (lf 1695939) (lf 62129856946225) (lf 13087719478))) (node (node (lf 92918464454791) (lf 16040468655) (lf 120960776175764) (lf 7382745150)) (node (lf 12147957909) (lf 34088551858198) (lf 53332488618016) (lf 3326271)) (node (lf 158336117121040) (lf 17181425840) (lf 909419) (lf 138548666662936)) (node (lf 216195324652584968) (lf 14027432077) (lf 9445818464107210014928) (lf 1597547))))) (node (node (node (node (node (lf 548871) (lf 16644595832) (lf 548871) (lf 548871)) (lf 92919941079177) (lf 14832738445) (lf 9445818463007429755056)) (node (lf 92919001391241) (lf 16040452239) (lf 6308905030) (lf 17249050865)) (node (lf 1237015) (lf 855784546461073558) (lf 1013431976714764496) (lf 3293509)) (node (lf 811043) (lf 680003) (lf 1925347) (lf 12214255651))) (node (node (node (lf 2483200005) (lf 15435915366) (lf 2483200005) (lf 2483200005)) (lf 876591) (lf 14027448463) (lf 1859763)) (node (lf 113809185431687) (lf 97318390276241) (lf 14967070875) (lf 3178773)) (node (lf 819738705199775878) (lf 16845889723) (lf 59380406452260) (lf 3195235)) (node (lf 99517413531813) (lf 647239) (lf 132507057823917) (lf 16644333688))) (node (node (lf 4764803079) (lf 4094042157) (lf 6510223377) (lf 8389615707)) (node (lf 936845489248239752) (lf 92484965266054652776169490) (lf 1843421) (lf 3195173)) (node (lf 1269787) (lf 16980091061) (lf 56631426072614) (lf 10939924496)) (node (lf 30239321546759) (lf 5369266184) (lf 7449927727) (lf 12080144436))) (node (node (lf 1677795335) (lf 3288719399) (lf 1794259) (lf 1153060609606910172)) (node (lf 1243022085866012676) (lf 103915996995749) (lf 15101321435) (lf 3211569)) (node (lf 120958896734348) (lf 1564847) (lf 136904835915945) (lf 98966247473176)) (node (lf 127005875298439) (lf 1053962173398220994) (lf 508967238280806448) (lf 15772074038)))) (node (node (node (node (lf 1335429) (lf 126458870415456) (lf 1335429) (lf 1335429)) (lf 128104984289445) (lf 5436465223) (lf 811091)) (node (lf 756688309946753156) (lf 26941055115281) (lf 16711950553) (lf 17249018081)) (node (lf 1677910023) (lf 1107989974220062870) (lf 1153045214430691536) (lf 3244363)) (node (lf 1859747) (lf 1728707) (lf 62129722662989) (lf 1597603))) (node (node (node (lf 10000343173) (lf 138553901154406) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 16040845519) (lf 16712130743)) (node (lf 13892706439) (lf 132503030833297) (lf 68725987057741) (lf 3277079)) (node (lf 18143619768329) (lf 1548349) (lf 130307497435301) (lf 3178861)) (node (lf 125905424130181) (lf 6912794631) (lf 139104127590573) (lf 100066832859176))) (node (node (lf 10134560903) (lf 7315365933) (lf 132506252353743) (lf 16980599003)) (node (lf 5570207763) (lf 12550856883) (lf 16980353229) (lf 3211559)) (node (lf 1269907) (lf 12685058221) (lf 127008828350631) (lf 13087408144)) (node (lf 56628540137479) (lf 745551) (lf 132507191861423) (lf 126455917625396))) (node (node (lf 1677795333) (lf 3154436111) (lf 14161584277) (lf 1153060608667254972)) (node (lf 1220755) (lf 99517749035156) (lf 53332690051153) (lf 3244349)) (node (lf 104463940632718) (lf 17248542909) (lf 136905372803241) (lf 123155503644696)) (node (lf 1384489) (lf 7315529805) (lf 141303419363561) (lf 15033172035)))) (node (node (node (node (lf 1597575) (lf 136354475212896) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 7449731143) (lf 2056439)) (node (lf 13758505101) (lf 11216124826914795126800) (lf 136354476007576) (lf 3187075)) (node (lf 10256632912558071889926) (lf 4094124083) (lf 15504023779) (lf 3178833)) (node (lf 29139809902597) (lf 5167947781) (lf 62129722466349) (lf 15302156388))) (node (node (node (lf 13221601413) (lf 16644923512) (lf 13221601413) (lf 13221601413)) (lf 1433763) (lf 6510223439) (lf 141303956185305)) (node (lf 26940249612297) (lf 16174686353) (lf 1567320846489067596) (lf 3293467)) (node (lf 17593863946248) (lf 1423205656064114732) (lf 1062975421309026468) (lf 3244399)) (node (lf 125906229436549) (lf 113263053914246) (lf 9298226494919463764140) (lf 125355600674856))) (node (node (lf 13355835527) (lf 15906250925) (lf 123709085556881) (lf 2072701)) (node (lf 10403094675) (lf 1482805) (lf 1826911) (lf 3326247)) (node (lf 14698373275) (lf 1564735) (lf 9076843046387410583718) (lf 9664552976)) (node (lf 100617059377319) (lf 1679555) (lf 1076488969238724782) (lf 136351522422836))) (node (node (lf 2751602697) (lf 4058562945784431820814) (lf 120960776290452) (lf 8188182622)) (node (lf 1253525) (lf 34638307680279) (lf 53332622934096) (lf 3211583)) (node (lf 999903581216882830) (lf 140750240579760) (lf 1117024664621449384) (lf 15771828248)) (node (lf 26940786647049) (lf 14027432133) (lf 132507057856689) (lf 15435874371)))) (node (node (node (node (lf 1089541) (lf 15772450916) (lf 1089541) (lf 1089541)) (lf 385069) (lf 4058707078566841466894) (lf 2056419)) (node (lf 918828891648401540) (lf 11879702673) (lf 8255152219) (lf 3293443)) (node (lf 12282175639) (lf 4501284810151336230938) (lf 59930162274341) (lf 3277149)) (node (lf 55528357404677) (lf 13758931077) (lf 110016824881924623630434348) (lf 1335403))) (node (node (node (lf 7231862348606289805445) (lf 138554572243056) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 1925307) (lf 7583965261) (lf 136905708339416)) (node (lf 792713258540826760) (lf 3959857203) (lf 16980353243) (lf 3244321)) (node (lf 972861642219094152) (lf 139100906021045) (lf 56631493189671) (lf 3252619)) (node (lf 1368103) (lf 5369282628) (lf 62129856897071) (lf 131952670539816))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 1080978823360118928) (lf 68727664902236)) (node (lf 1220629) (lf 32988906012708) (lf 794719) (lf 3260715)) (node (lf 103364428988556) (lf 12819325111) (lf 136904835916005) (lf 138548129792016)) (node (lf 127004935774343) (lf 1794255) (lf 62129856716849) (lf 123157516910646))) (node (node (lf 92919001325703) (lf 12819226791) (lf 6376022087) (lf 141304224751857)) (node (lf 12147925125) (lf 30239925518358) (lf 123710025179345) (lf 3350935)) (node (lf 1335331) (lf 17181409456) (lf 876643) (lf 11274616867)) (node (lf 22542538801160) (lf 14832738501) (lf 9445818464107210014896) (lf 1925315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x121a421c3ab090d 0x134c336484589ba 0xc1c30e830e908f 0xc3e164830a860f) (w 0x212607f81ab05e5 0x57a425c6450cf5 0x19ea426c25904b6 0x100c04f484f8c16)) (q (w 0x214e1a282ec90a3 0x123242ac3ab0785 0x70417d48578756 0x1b740d1822d06b6) (w 0x1a6c34b869d0d8a 0x154a362c00b0d2a 0x19e242cc61d0c4e 0xec1d1485b8b76))) (q (q (w 0x199c23a84770b46 0x4da42ec4670c9e 0x183417e485f80ea 0x13a427383e690c3) (w 0x2196309848890c7 0x199c433c62108ed 0x21ae15e82fc90d3 0x1f32369c7390da5)) (q (w 0x21b63ea87d90b46 0x21be341868f1031 0x902438c6170ccd 0x150a439c36106ce) (w 0x1d0c38648758a26 0x21e624887b490ef 0x121c43dc60b0ced 0x1ace3a186b290fb)))) (q (q (q (w 0xbb2356c6ad022d 0xa94120487f8c3a 0x9cc13782fa9103 0x9ce159837e84df) (w 0x19b2441c2bd05c5 0x168c33748858b16 0x1b843928712910f 0x18f2444c22d07a6)) (q (w 0xb34176488b8c5e 0x3c400e488d81e2 0x106420e887c911f 0x10760d382f28833) (w 0x1b8a448c3470cd5 0x4fa371c22d0d46 0x76c183489381ee 0xb44185489586ca))) (q (q (w 0x22663088524912f 0x11da44dc6510481 0x1a8c358489d89a6 0x227e12882408d63) (w 0x201e3d388070039 0x228626a85a90cdd 0x228e0ee86310ab1 0x40c452c35305d9)) (q (w 0x22a60eb8306914f 0x862452c2c91149 0x19ba455c1890316 0x1a1c1bf48ad8b16) (w 0x192c33d48af8566 0x22ce15d830c9163 0x19f2370c6e10459 0x77c10d48b58b76))))) (q (q (q (q (w 0x12941ff83e6916f 0x1296286850f0852 0xdfa45cc84f0911 0x41444748bb869a) (w 0x22fe15e82e0917b 0xdd2460c6450cc5 0xb7a461c27f04f2 0x129c27548c58332)) (q (w 0x231e0ba816f0852 0x121a464c60d0cc5 0x111427d48cb89be 0xf4c43b8734919b) (w 0x13da467c5c910ef 0xaf417d48d18956 0x235603b874491a7 0x2c36e873f0d35))) (q (q (w 0x41c1ab817491af 0x191426f848d0cf6 0x14d412e85b491b3 0x97410e48db8a62) (w 0x1df246ec5b504ae 0x10a431d868311b2 0x1741c683b7085a 0x23662a6862d074a)) (q (w 0x7ea46fc3510481 0xcfc46f48e18332 0x237e1d283be867f 0x1de2471c4af09ed) (w 0x6fc17f48e58d1a 0x23a61d088da91cf 0xb7a475c58d0bd5 0x182429148ed857a)))) (q (q (q (w 0x23c6197866091df 0x902479c2c905dd 0x14921a0c34106aa 0x1a8c35043558332) (w 0x1a8e16680dc8d43 0xbb41b482590481 0x23d6164830f05de 0x19ea06cc0d9024d)) (q (w 0x90247bc3570c86 0xd7c1bc48f9859e 0x23f622283c491f7 0x1e41e248ff80f2) (w 0x240e088848c9203 0x444482c2bd05fd 0x242626f8902920f 0x1654330490b8fd2))) (q (q (w 0xdf41a48872921b 0x41c09b490f86fe 0x244e22584fa9223 0x153448ac62d0c75) (w 0x1a7434d800a922f 0x9fc13c83768d37 0x18141fd85b68d3b 0x10d430245b78bfe)) (q (w 0x246e0a881709233 0xf0a48ec073026d 0xfcc32f491f80f2 0x78c47c830a9243) (w 0xb2417548f98316 0x249616487d29247 0xbb442482cd0039 0x24a60ec8240924f)))))) (q (q (q (q (q (w 0x592495c3570cf1 0xac41ba492d82a2 0x235e46b822c925f 0x14d2498c58b0cbd) (w 0x1b7411649338726 0x24d630882fa8dbb 0xf4a49bc6090a41 0xce4120470f8e1e)) (q (w 0x249e4938939869e 0x12a249dc62305e1 0xe4176493d82a6 0x250612c82ec927f) (w 0x59a06dc0db05a9 0x1d43a449438126 0x14ca4a3c079128b 0x183433d49498b5e))) (q (q (w 0x1a5c34a800a9297 0x1a5e1b283748d2b 0x248c1768039111d 0xdd2447c2c91272) (w 0x444245494d865e 0x2546083848c929f 0x223e0c581e3111d 0x249e0c5892703d1)) (q (w 0xcb24a9c10d026d 0x4443f44955859e 0x25661c683b692af 0x11da4adc0e30271) (w 0x44417f495d8956 0x2586341891692bf 0x7641db83e1124d 0x62c02e88bd03ba)))) (q (q (q (w 0x184c17f48bd871a 0x258e08889278916 0x122a4b2c3a10a69 0xd141ba49678c26) (w 0x25ae13f827912d3 0x223a4b6c079026d 0x25ac0f483b707c2 0x1740c5838d117a)) (q (w 0x22f60cc81fe911f 0x25624b5c9090fd9 0x41c463496f80ba 0x25c617d82ff06ae) (w 0x25c24b9c14f02c5 0x13b415e896f085a 0x36c3154971837e 0x10a40bb81510caa))) (q (q (w 0xd5c4b783df085a 0x12344258461020e 0x25c43f384df1196 0x62c31683a512d6) (w 0x223c4b088d90a9e 0x5de04a80c281b7 0xb822a7c8c905c1 0x41c17f48c98576)) (q (w 0x25ae26f84f692c3 0x231a4a8c3a512a1 0x10b426f895106ca 0x13b402e838d076e) (w 0xabc06143b781b6 0x25d622384fa92e3 0x4e24bbc3a108f9 0x37c23d497980f2))))) (q (q (q (q (w 0x25f603c88bc92f7 0x25fe23482d10c55 0x3724c0c4631195 0x26160778983829e) (w 0x1f524c3c46905a2 0xedc3d6868d11fe 0xede44788d9074a 0x3660b980d902e9)) (q (w 0x77406d89630f89 0x23641d281bf076e 0x18fa06dc917111e 0x153431683b78926) (w 0x41c09e40db81b6 0x2366234889c911f 0x245e03b82950401 0x58a4c4c4930c71))) (q (q (w 0x163432f498b82a6 0xcac194862a931b 0x165419986608653 0x2646030813c931f) (w 0xa040594993820e 0x265e2e18676932b 0x18e24ccc62d0c71 0x1e41004639891e)) (q (w 0x14d420085329337 0x267e1c9847c933b 0x148a4d0c11f0615 0x269617189a38c22) (w 0x150a4d3c48f0c79 0x24e24d4c48b0c1e 0x26ae1be8379053e 0xbaa4d6c48f0c81)))) (q (q (q (w 0x95c334862304a2 0x26c622483c4935f 0x269a4d9c5bb0ced 0x145c2ab49b58d1e) (w 0x248a4dbc62d0abe 0x24e249fc2c9127e 0x269a4dcc3471076 0xd2412049bb8c5e)) (q (w 0xe4c29b49bd8676 0x27062898544937f 0xbaa381c7430e05 0x270e11982cb0376) (w 0x17524e2c19105e5 0x171c44449c78856 0x183c2a349c98b8a 0x273628b85529397))) (q (q (w 0x16ec4e7c1c90a91 0x274e028814293a3 0xbba4eac5bb0a89 0x275e07c81450062) (w 0xdf41bf83631379 0x9044de88fa93b3 0x23ee4ec82ad0542 0xbba4edc6090a85)) (q (w 0x191433b49dd81fa 0x1f243e9886293bf 0xdfc156887290c7 0x12f428449e186f2) (w 0x9e409081ea93c7 0x2796184830b0316 0x156a4f3c58d0cc1 0x27ae2dc89e9874a))))))) (q (q (q (q (q (q (w 0x27b60a1802f0281 0x27be0a2803308f1 0x12ac23e49f181f6 0x27d6019847c93e7) (w 0x27de316855f0c7d 0xbb24fcc5630c81 0x11241e349fb81fa 0xdf24ffc07713fb)) (q (w 0x24e44398a0184f2 0xaac4394a038686 0xa22502c37906fe 0x21cc14f8a078152) (w 0x28141a189391406 0xd8c15682409407 0x28261bc837f06be 0x282e0df83a50aad))) (q (q (w 0x122a506c1e30611 0xd7c1204a0f9396 0x284e0a8832c9423 0x149250ac4c50cdd) (w 0xc41794a178726 0x5440b14a19805e 0x287624881409437 0x20ea50fc5a30cd1)) (q (w 0x9ec44f4a218cd2 0x288e0298556913f 0xbb417982cb113d 0x135c0ba4a2586fe) (w 0x28a607e8478944f 0xbaa515c5bb13bd 0xe4c1e34a2d8c4e 0x28c631382ee945f)))) (q (q (q (w 0x2a519c3fb0a1d 0x191432f46a18d42 0x28de12b8536946b 0x24e251cc077078d) (w 0x28041844a3b8542 0x79c1864a0186c6 0xdf41b18938947b 0xeac2a44a3f86fe)) (q (w 0x290e0db82ee9483 0xc32522c2830611 0x9fe164830f04fe 0x291e22485bb0bd1) (w 0xbba524c631061d 0x16ec2f249419282 0x271619789c49497 0xdac183828102e9))) (q (q (w 0x293e13c8306949b 0x59a528c4490bd5 0x144c2a34a53806a 0x19b252bc3ab14ab) (w 0x23d252cc58b0c86 0xa543bc427f84fe 0x2ac21948f58e8a 0x1d7c14a883e94b7)) (q (w 0x20ac14a875494bb 0x208414a875294bf 0x298e439837c94c3 0x29961d585bb0a91) (w 0x299e0c4818d13b9 0xdf2534c4c508ed 0x27c2527c363149e 0xd9418349f18c36))))) (q (q (q (q (w 0x29b608f814094d7 0x2822537c6450cf1 0xdfa51dca3f1476 0x19a251fc343055a) (w 0xbb451286230b06 0x6ea512c34706f2 0x2142538c03504b6 0x1544ca4851806e)) (q (w 0x29c60c48a70932b 0x195216ac18d05a9 0x16142eb46558b12 0x174e2c285d28baf) (w 0x7a21d1c38b0745 0x62c0f641e98316 0x7ae0c581ea83db 0x16ca2eac5850ba9))) (q (q (w 0x160c2da45b38b06 0x6ee0c481ba8b6b 0x6f20dcc1890371 0x18bc31d41bd8312) (w 0x227e0c4889e94e7 0x214a4e3c585138d 0x15ec2d0485381ea 0x167e2bd859e8b43)) (q (w 0x7422cec57b0b39 0x60c0ea41d18306 0x74e0c181d283ab 0xe6a163c185058d) (w 0x15f42e4439b8706 0x14562bf85148b93 0x6920d1c1810345 0x49444a41a58302)))) (q (q (q (w 0x268631789a0912b 0x12924d7c351135d 0x18c447c44a58716 0x23762c188dc91f3) (w 0x21724e1c23d1385 0x139420c485d87c6 0x27262be89c88833 0x1b1253ac7e710e5)) (q (w 0x1a7c00546c58302 0x2e34c800a8d3f 0x8b234cc6d90459 0x1b7c11646d98db6) (w 0x1b6e37482c6845b 0xf4a163c6eb058d 0x1c341e946df8e16 0x1bae38883d28dd3))) (q (q (w 0xf4a385c71307a5 0x1ca428a43d38e2a 0x1c4639685148e1b 0x1452389c7270a29) (w 0x1d0437a45158e56 0x1b363a086cc8deb 0x1b7a34cc7410d31 0x1d0c36346df8e82)) (q (w 0x1c563a1871a8d8f 0x1b62005c7430015 0x1d0c37446d98e86 0x1c4e3a187128dd3) (w 0x1b22354c73f0d51 0x1cfc36846c98e7e 0x1c1639f87048da3 0x1c3236dc73f0db5)))))) (q (q (q (q (q (w 0x1ce4116470d8e7e 0x1bae39c86ea845b 0x1b0235bc7250d6d 0x1c9438346c18e4a) (w 0x1c6e39287208e0f 0x1c2a34fc7250d3d 0x1bfc37e470b8e4a 0x1ae637f86b88dfb)) (q (w 0x1b0a36bc6ff0dad 0x1ffc00e46c38dfe 0xf761ee801c8dff 0x721c7c38f0039) (w 0x1e2c00e438b8716 0x1c963fe801c8e43 0x721c0c3810039 0xe4400e438d871a))) (q (q (w 0xf5e1eb801c8723 0x721f1c3e30039 0x1fd400e47278f66 0x1cae405801c8e53) (w 0x72396c8030039 0x1fe400e47398fba 0x1d063b6801c8e7f 0x723a1c7f10039)) (q (w 0x1d3c00e476d8f92 0x6e00d83e6803b 0xf9a3a7c78f07cd 0x5c1f340118022) (w 0xf9e3d0874e802f 0x1c8237fc7a10dfd 0x1e7c392472182fe 0xe063c683808e4b)))) (q (q (q (w 0x1c421c8c18f0721 0x61c28a4711830e 0x1c4e0c387128a2b 0x1c9a386c1870e19) (w 0x1e5c39447278f02 0x1cae3d5872a8e53 0x1ce2396c7a50e59 0x1e6c39f47398f12)) (q (w 0x1d063b187408e7f 0x1db23a1c7930e85 0x1d1c00e474f8f0a 0x1d1e47c8306803b) (w 0x29d23b6c3d910b9 0x6644d2478b8f12 0x1e862c585368f1f 0xb7a3d9c1990a4d))) (q (q (w 0x235a3e4c1991132 0x65c3eec2c1057e 0x201a3f8c2e505c2 0x20dc00880170036) (w 0x48408d838a8feb 0x48408d88068ff3 0x1ffe4d182de8ffb 0x774401c6310aad)) (q (w 0x16cc130866a9017 0x11f4200862110bb 0x21a6262886908ee 0x23e60d682cd05dd) (w 0x29424d2c39308f1 0xeac3e74a758b1a 0x11941d6869a94ef 0x1f3a53cc489091a))))) (q (q (q (q (w 0xbba53dc7d50b76 0x21743334a7d8356 0x29fe234838a90bb 0x154a540c3930a41) (w 0x1cc1014a8383ba 0xaac5084a85852a 0x28461bf8379053e 0x11ea543c36306f9)) (q (w 0x18344624a898726 0xaec17e4a8b93ce 0x2a3e01c82ea951b 0x9044e1c9c30596) (w 0xdfc1bc89af04f6 0x29c40b34a25944a 0x182432f4a9185e6 0x40c1794a938a46))) (q (q (w 0x2a5e22283c6952b 0xbac202825d0b65 0x185c30e86690cd6 0x19ac12b889a9533) (w 0x72c46b489b8cde 0xd1c5124a9b838a 0xb2c4e182ec944b 0xaac14f82409387)) (q (w 0x2a7e084869a953b 0x22c2550c35706e9 0x110c1e948b189b6 0x192c2514aa38876) (w 0x2a96311866c8947 0x25404b82f10b66 0x2702553c16714e2 0xb2c5094aa98392)))) (q (q (q (w 0xbe41004aab8ca2 0x6040fd4aad826e 0x2a743ae4aaf8306 0xbc2558c7a7106e) (w 0x2ace06f812b151a 0x168638587310b41 0xbf255ac5c107a5 0x2ae60848ab7858a)) (q (w 0x16ca55dc3650615 0xbf255ec669080a 0x2ac0614abf8c26 0x2b0e05181749583) (w 0x12d2562c2510375 0x151a563c6df0e32 0x1e41014ac98392 0x11da566c1911597))) (q (q (w 0x2b462698acf8206 0x2b4e28985bb0a85 0x178c52cca590ced 0x2b5e30682fa95ab) (w 0x178a56cc1c705fd 0x19341ae4adb8b16 0x28c04a80be95bb 0x15ec2be85e295bf)) (q (w 0x61c291879495c3 0x43454f4ae38302 0x2b960738134953f 0x1482573c5bb0bc5) (w 0x1fcc4048ae98b1a 0x20e2575c3830712 0x2bb62bd85810cc2 0xcd2577c64513cd)))))))) (q (q (q (q (q (q (q (w 0xc6c34c83358dda 0x2bc6349837e8637 0x199432f85810635 0x2bce1ab837a8637) (w 0x11ec20180370745 0x2bde081816715eb 0x185257cc5810cbd 0x19243314afb8586)) (q (w 0x2a461a28a9095fb 0x19e257fc4ab0206 0x180a580c26904d6 0x37c09c4b038b72) (w 0x1b7c397859e960b 0xe941e24b078af6 0x2c2e1248b069613 0x9a41338ad71601))) (q (q (w 0xa5c34c86e495af 0x2c3601485268dcb 0xbea587c6df0e2d 0x9242cf4b1186b2) (w 0x2c461618b108b3f 0x39a589c2c905d9 0x281a073c6950d4e 0xe0c48f4a0786d6)) (q (w 0x15fc2914b15870a 0x2c6613482fa962f 0x7fa57cc57b15f1 0x197a58dc1830302) (w 0x2c762cc83eb126e 0x151a28ec51d0c29 0x144c2914b1f8096 0x2c7e0248b1e9643)))) (q (q (q (w 0x2c32591c0290a49 0xd1c4914b0d8336 0x1fb434387e8964b 0xfc41fa8526964f) (w 0xbc4311866a9653 0x167c37187329657 0x15f433b459f8af6 0x193433d4b2d8b02)) (q (w 0x25a61ab8968965f 0x104c33b4b319096 0x2c5a599c4e109f6 0x91c3304b178af6) (w 0xd644254b358b36 0x147632c851c966f 0xf1232cc9370cc1 0x32c0734b39886e))) (q (q (w 0x2cf601e838a9677 0x2cd259fc447078d 0x7fa5a0c59b11de 0x5c3944b43804e) (w 0x197a5a2c0110036 0x1b41014b478b3a 0x7cc17f4b498336 0x2d36082872a9697)) (q (w 0x80a5a7c1bf0401 0x1eac4dc4b518322 0x135c42549b9868e 0x2d56081847a96a7) (w 0x2cf25abc3570cf5 0x1cdc2e44b3d8312 0x2d6e326867896b3 0xc42495c5b91255))))) (q (q (q (q (w 0x1cc42ce4b5d837e 0x1cf42e44b5f8e16 0x17340f1855296c3 0x2d960818b1296c7) (w 0xe4c5b3c079078d 0x2dae1cc83c296d3 0x2c0a5b2c34516c9 0xfbc32f4b038b16)) (q (w 0xc0433a8aa896db 0x2dc615b837a96df 0x270a5b9c5b90ced 0xe8a5bac6550646) (w 0x2dde23b847907fe 0x6ea5bcc6510cd1 0xe8a5bdc923127e 0x136c3854b7d8022))) (q (q (w 0x136c3874b7f89c2 0x10f41e34b8189c2 0x2e162dc867c9707 0x280c4d582851271) (w 0xa841204a03940a 0x6241754b87855a 0x12ac51a4b89831a 0x2e3617b86149717)) (q (w 0x2e225c7c34505e5 0x40c1784b91868a 0x2e56323865e9727 0x155c2a8828303d1) (w 0x2a3e54782ec972f 0x17925ccc1c903f5 0x2e6e29189c103e2 0x30a5cec09702cd)))) (q (q (q (w 0x2e861518b9f8152 0xbb2506c36b1419 0x2fa5d1c1031272 0x16ec5cd4ba58146) (w 0x10942ea4b9b8a26 0x2cfe03a8b3e974f 0x14825d4c067026d 0xe8a5d5c3950b32)) (q (w 0xe0c1df4bad8802 0x1c1c3984baf870a 0x2ece0e782fe9763 0x1b8436e869f153e) (w 0x104c2078542976b 0x2ee615d8614976f 0x2eee062802d0185 0x1672193c3270ca9))) (q (q (w 0x25d25dec6990e5e 0x14bc23d4bbf82f2 0x2f0e08383069783 0x5025e2c6810c79) (w 0x16342f24bc781d6 0x2f2e34286669793 0x2f1624a862f1789 0x199a5e6c4c508f9)) (q (w 0x2e1c5434bcf8b46 0x2826504833d0682 0x28a251ec6311479 0x275c0198bd18c52) (w 0x288e0288a2293af 0x28225e9c0330e4d 0x2a40b74a098d0e 0x2f5e341863c97ab)))))) (q (q (q (q (q (w 0x50a5ecc44b0bd5 0x2f7603d8bdb823a 0x16f62de83a90a85 0x2f7e01e852d0375) (w 0x2f860a0804f0289 0x6ea5f1c0330289 0x95c3364be59282 0x2fa6155837497cf)) (q (w 0x6fc5f5c9cb1085 0x215c1ab8107060e 0x2fbe1d5884b17db 0x27a5f8c58d1469) (w 0x158c31d4bf380f6 0x36c2a94bf58c5a 0x145c29940db8aa2 0x2fe62b4863a97ef))) (q (q (w 0x2fee07980810279 0x2ff62af85170a61 0x1c9a522c2851489 0x26da5ffc123024a) (w 0x19fc5fc4c0183ce 0x301602c81ea9807 0x301e19d8a9d121d 0x18b42af851701b5)) (q (w 0x302e08884889813 0x3036316855f0c75 0x1a82607c5c10ced 0xf4c53c810b021e) (w 0x106420f4c118e1e 0x107e2e083a70833 0x21c62d188711805 0x11d2609ca9d06fd)))) (q (q (q (w 0xeac1e24c158726 0x301e6038a04982f 0x27f260cca9d06e9 0x1540ba4c1b80ea) (w 0x1d44d84c1d860e 0x308607f8a42983f 0x13e20b5c16b02c1 0xbea611c4ad09b2)) (q (w 0x253a612c183030a 0x227a613c387070a 0xc961bf8379064a 0x11da614c68f0a11) (w 0x2cf2615c4750076 0x30b617982ed059a 0x124c31e4c2f88f6 0x30ce2dc8c089863))) (q (q (w 0x19aa61ac4951851 0x12442834c37869a 0x30ee22d850a9873 0x6b41794c3d8d0a) (w 0xe1c1c288ca987f 0xe1c1c2848a9883 0xe1403083c29887 0x8142a94c458706)) (q (w 0x14342138174988f 0xe0c1c283c29893 0x312e12e81b88707 0x4fa626c34d0cdd) (w 0x313e0798167005a 0x1fba628c0870279 0xffc23c4c539882 0x2a741bd4c5588ee))))) (q (q (q (q (w 0x3166263850898af 0x316e24a868f0c81 0x266262ec5630c71 0x130c23e49998abe) (w 0x18415a821698bf 0xe1c1c2848698c3 0x168c2d483a298c7 0x319e08882fc98cb)) (q (w 0x244a634c111026d 0x3dc44e491382f2 0x31b6439837498d7 0x1422637c1df0aa5) (w 0x41c6214c718d12 0x224e622889298e7 0x131c23b4c4598e6 0x309c622876a98eb))) (q (q (w 0x1f6c613876b0922 0x142a3edcc410fde 0xd140b14c41898e 0x31de0838170988b) (w 0x143a63cc2b30c0d 0x11a423b4c7b8d22 0x2de62d18b7898fb 0x16d263fc4e90a19)) (q (w 0x145c29a4c8184c6 0x11d431086669907 0x150a642c3f707f6 0x16d2643c389070a) (w 0x159c31f4c8984c2 0x321e2dd8c869917 0x17fa642c3f91909 0x1aa43774c8d884a)))) (q (q (q (w 0x323e049815e8ddf 0x15ca2e7c5cf0bfd 0x3d40b14c9183de 0x14d462585309927) (w 0x3dc0a04c4b8c4a 0x325e3428886992b 0xe1424888cb0fdd 0x19fc31d4387870e)) (q (w 0x326e26284749933 0x224a64ec1dd0619 0x23ca1c3cc73070e 0x2c543b54893835a) (w 0x41c53548f3870e 0x31ce2398534962b 0x58264fc86505fd 0x1752650c4cb012e))) (q (q (w 0xb2c1754ca384fa 0xa644404ca5835a 0x173414e85fe9103 0xc22653c66f0682) (w 0x25642aa4ca98c62 0xfd424d83d29957 0xd641ad8888995b 0x32c601e81b8995f)) (q (w 0x14cc659c53104b2 0x151c13881d0996b 0x145c4054cb78a86 0x197c1f883be9973) (w 0xcda65dc593087e 0x9d418a822d0de2 0xf1409784fa8de3 0x32fe08182ee997b))))))) (q (q (q (q (q (q (w 0x1a1c3374cc18592 0x6c3a04cc3869a 0x33163bb8011002e 0x1a8e23480f10d45) (w 0x444663c86505f9 0x9c3508cac9993 0xb7c33182e10cc2 0x332e08f8306995b)) (q (w 0xbc1094ccd932a 0x1f741704ccf8072 0x334608e813e8fbb 0xd6420986e316c1) (w 0x334e33d867706b6 0x32e266ac3330cc5 0x9345de4cb98ac2 0x198c33083f50a3a))) (q (q (w 0x45456c81a2977b 0x1b8436e869f0d92 0xb7c126866499af 0x1342454cd98666) (w 0x1c8266dc11505fe 0xeac2a34cdd859a 0x7e60fc877e99bf 0x1fc04288f90e41)) (q (w 0x3386092872091f3 0x24e2671c0791635 0x337a672c79d02fe 0x28a2673c1870306) (w 0x16345714a298926 0x33ae3d18ce98f2a 0x27563d189d50f31 0x11ec676c4ab1181)))) (q (q (q (w 0xbb42968cef865e 0x118416480fd13ba 0x6140c386450c2a 0x3f467782ec99e3) (w 0x1e54292839319df 0x61430a846119e2 0x191416481870302 0x15842b589d499e3)) (q (w 0x61c0c18ce30efe 0x29f60828a7c93ab 0x1594679cce70f31 0x2b8c2c6877f0f46) (w 0x1d844ea879519c6 0x338c3b049d599e2 0x229e16488a699e3 0x28324eac9d50f52))) (q (q (w 0xb244ee4a0d8c62 0x33de53e872099eb 0xb2418681db01e2 0x6ac017821899f3) (w 0x27541818cfb99c2 0x1634549430381aa 0xc2402c8cf699fb 0xb2467c80d50606)) (q (w 0x3541828cfa8607 0x13ea182c30313aa 0x33941754cf782f2 0x9ec10a4ce58592) (w 0x275467281d7060e 0xdac18349d5860a 0x35c3904ce583ae 0xda4183832d03b6))))) (q (q (q (q (w 0xba40d38ce50482 0x185c18289d50072 0xb243ce817f0606 0xc0e50b847a85d3) (w 0x230430a84ab08c2 0x61419f87a90c8a 0x61c0c0879d02fe 0x48c6704305865e)) (q (w 0xc140eb836b060e 0xb2417682ef0356 0xba617488930f2a 0x2732182c2c914f9) (w 0x162c291433f83c6 0x24c62558930939b 0x1844eac0fd0279 0x1dfc0c0818303fe))) (q (q (w 0x122250bc11f05d2 0x285c678487b90f6 0x4e2174c2e90efe 0x13143334a1780e6) (w 0x338631482ee94fb 0x33960c2818305fd 0x132626485b30cd1 0x4400b801b0e41)) (q (w 0x33e6249864099e3 0x33ee0c2818312bd 0x34061748cff8f0e 0xefa681c28b06f5) (w 0x23443364d0587e6 0xdd455588809a0f 0x2aae1a3879d02fe 0x2abc684c28b06e9)))) (q (q (q (w 0x30941ab8aab0efe 0x2aae1748787068e 0x2abe5558ce90f51 0x33a632284df1365) (w 0x19dc4d98c330f31 0x191426f86769867 0x21403f87209a17 0x264c58d4d0d827a)) (q (w 0x1e1c0c2818305fe 0x90258dc0fd05d2 0x8540ec8939194a 0x1e740bf82b30b4e) (w 0x158428b81ad0a66 0xbac50c8cdc9a1f 0x8740ef81d91272 0x28663ce817f042a))) (q (q (w 0x3434173846919dd 0xe4c1ba80fd1432 0x41c612852506ae 0x1e546808ce50ec2) (w 0x60415985651a1e 0x1ea41748787030e 0x2c6c3b042e79556 0xb9c3bf82e99a02)) (q (w 0x23e420088dc85cf 0x6b407e85330a6a 0x34043bf87610ac2 0x1e8c557851705d2) (w 0x32aa173caab05ce 0x3292174c5550842 0x337c3cc48dd8672 0xb9e0c3818305ce)))))) (q (q (q (q (q (w 0x23e62a9842b12b1 0x2866090807f0279 0xc3404282d10e41 0x18c40ee8a19027a) (w 0x124c4b081408e43 0x7e24b0c1850306 0xdd4349828b0566 0x184612835706f2)) (q (w 0x41c0a0813d0922 0x6040c1896119ca 0x7fc3bf41f98cae 0x60c09e872100c2) (w 0x339c3cc811f0302 0xb7c19781f90f0e 0xb9c3c1818101ee 0x30cc3ca4183830a))) (q (q (w 0x1e4429287a309be 0x18f426383930d1a 0x61c0c0847708f2 0x19746198ae283f3) (w 0x1e8c22284df09ee 0x1c823d1c68d0e43 0x1e8c3ce817f11f6 0x37c0fc848f0f22)) (q (w 0x11840c082e305be 0x61c17387830c2a 0x33c20fcc62f030a 0x1c863ce84d10982) (w 0x86c1928371060d 0x1840b1805b0432 0xe4c21583c312b2 0x32e423d8553074a)))) (q (q (q (w 0x202a192c1dd0a2e 0xc0c3ca47a391f2 0x61c0c0879d064a 0x15942b08cea8607) (w 0x1e544d28524864b 0x154a3cac1870302 0x1e5428b8cb90856 0xc0c2638721092e)) (q (w 0x1dfc3cc81dd064a 0x18542308ce319ce 0xb7c19780df030e 0x6040c281f905c6) (w 0xb9c3c181830ec2 0x7e43188cf283f3 0x19140c1876119fe 0x7e61fd85308307))) (q (q (w 0xc22181c111193d 0x18bc31f4325859e 0x1d8619788ac8e43 0x1dfe20482630b65) (w 0x1e0c0c0818505c5 0xeac481479585ce 0xeac47f479989be 0x2586310847a915b)) (q (w 0x3924d2c0df133d 0x2400183370dde 0xb8c0c182290442 0x1e0c0c0818505be) (w 0x108c287400385ce 0x118c32586148013 0x12d20c3c187030a 0x315c428442387da))))) (q (q (q (q (w 0x1884131836508f6 0x19ac33781510f0e 0xd340b3816319f6 0x1e740bf879501be) (w 0x1ea426286890006 0xd74427417f8306 0x4ac37684890dea 0x33ec16f84f9066e)) (q (w 0x5fc3c884df0f2a 0x8941108181030a 0xb9c3c181830452 0xd7445c46ef8006) (w 0x1c6c21184fb0256 0xcdc37686f30dea 0x60c11482250442 0x182c465418389be))) (q (q (w 0xb7a110cb33081e 0x1e540c38cfb0306 0xb9c3c18181030a 0xcfa001c6ef0006) (w 0x5fc3c841818c62 0xb3c50940038006 0x12344f5887a82ff 0xc1c18481070c4e)) (q (w 0x5120c1c4df0c62 0x11543034185810a 0xd3445041878b52 0x8a6197837e844b) (w 0x30aa173c4050b69 0xe1c3b5433f8956 0x10161c48514870f 0x1c4228ac3890e19)))) (q (q (q (w 0xe2438946ef8712 0x1c362048c808de7 0x892388cc27070d 0x18b406d42258d0e) (w 0x1c4e33f887081b7 0x1db23b5c3451925 0x15ec2d0476d897e 0xee01d8be28b43)) (q (w 0x107a3c1c2451681 0x1594653441f89ca 0x234006808e8f0f 0x155430c8558811b) (w 0x15561f68b1c811f 0x220a20fc439083d 0x69c59245598332 0x1e5628983548f23))) (q (q (w 0xc19883330dc9 0x2cac3108bc08f3b 0xd4c269866b0cde 0xf45d647a98206) (w 0x2cac337862108f6 0x134c08183531122 0x228603c88d490e3 0x19bc3bfc77f02cd)) (q (w 0x32c58f88d69173 0xb8c16f8269062a 0xaf446982ff03f6 0xb7a46ac0030392) (w 0xaf446a81fb048e 0x8417148d58392 0xbd43ed82bd11aa 0x66428981c903fe))))))))) (q (q (q (q (q (q (q (q (w 0x185246acaa90afa 0xbdc35088d78dde 0x212c1d683ab0226 0xbd43ed84870912) (w 0x68417149eb8006 0x2aa60e482fe9433 0x19ba555c56f1931 0x72452b4aaf8802)) (q (w 0x2c6e0e48c9e95c7 0x122a48cc5b91231 0xeac58ec4650216 0x19dc3508ab49657) (w 0xc305846308ca 0xc5418b82fa956b 0x9a449a85449683 0x14b41d1493584d6))) (q (q (w 0x150a5f1c03d0a5b 0x309e2898c258756 0x121c1df84611511 0x315e08881349867) (w 0x2d12640c27d174d 0x42c2444b45903e 0x32661d5848a9927 0x183c1ca858f0a41)) (q (w 0x44c16282fe8a43 0x69612281a4994b 0xa3e148828f0899 0x2f9607e8be513b9) (w 0x329e07e81ab171d 0x31b266ec4910289 0x69c5c4823b0532 0x337e07e834505e6)))) (q (q (q (w 0x338e03f811d0279 0x329c66f82410dfe 0xbb416582cd1712 0x3f41a282f3034e) (w 0x337e53a8832994f 0x137c672cb5706e9 0x23bc4f34ce78c8a 0x4643a148ef8b1a)) (q (w 0xb9c2984ceb823a 0xa41e342e788e2 0xe9c608806f026a 0x33c60018111091a) (w 0x5c008801b0039 0x242844cf38eb2 0x33ee266866c8013 0x33fe22a84cb0a15))) (q (q (w 0x340613382710bd1 0x2222607c60b181d 0x149429183f30b22 0x138c33b4d0d8006) (w 0x218433c4d0f8c96 0x138c27288889a23 0x11440084d138006 0x189423d4d1588ae)) (q (w 0x13ec1f684f89a2f 0x272600189c89a33 0x2a6a3f8c0030fe1 0xc34a4a9b8006) (w 0x2e001800a8d2b 0x1a6a350c0030d41 0xc34f469b8006 0x1b8600186e08d3f))))) (q (q (q (q (w 0x1b72371c0030dc5 0xc34c46dd8006 0x1b6600186d88d33 0x29e2116c0030459) (w 0xc18d4a798006 0x222600188888637 0x39a372c0030dc9 0xc59d40e78006)) (q (w 0x167e001859e9677 0x2ed254fc003153d 0xc6084bb58006 0x334e0018cd29823) (w 0x32ba378c0030de1 0xc3ee4caf8006 0x32b60018cac8fbb 0x335a5dec0031779))) (q (q (w 0x10dc44440038006 0x346e31687e299af 0x20aa68ec7210c7e 0x1de268fc5c10b8a) (w 0x3cc4034d218926 0x1b540e94d2381d2 0x1bac38f4d258d3e 0x1a7c37044238846)) (q (w 0x172434d87368e3f 0x210c4658417075a 0x349e42c830c8e6f 0x145c0ee85610aa5) (w 0x34ae04382129a53 0x68c696c69f0d95 0x1b7436881d09a5f 0x34ce22285e89a63)))) (q (q (q (w 0x1d0a69ac4df0cf9 0x204c00d8011002e 0x34e635083d29a6f 0x34ee21b83a7077d) (w 0x7360e6835b11a5 0xb8a557c3ff155d 0xc410a4d3d8332 0x9840b34d3f8436)) (q (w 0x62c4944d4184c6 0x1b7c38c84b09253 0xb840138d2e9a87 0x10442f14d2f85be) (w 0x121a6a2c5c10cee 0x1ab26a3c4e5074e 0x67416f46ad8016 0x352e13585c89a93))) (q (q (w 0x32726a6c0f91485 0x189c1964c9d8c62 0x191442d432d8c3e 0x35460df89e89a9f) (w 0x156a54ac36d1529 0x340f48d5392b2 0x8ec2c282350376 0x35561f0862d0b0e)) (q (w 0x30342b38b7b152a 0xdb41b882350c76 0xaf46334a958c5a 0x355e0cc820296f7) (w 0x159c3de8d5980f2 0x303448a8cc5168a 0xf841ed828b1862 0x1f4c316837107ca)))))) (q (q (q (q (q (w 0x7742ad4a95952a 0x160c2c486689ab7 0x357e3188d289abb 0xd5c6b0c4df1095) (w 0x1d6415b88329ac7 0x359e22384451acb 0x34da6b4c0ef0dfd 0x14c4ac4d6b9ac6)) (q (w 0x1ddc0838c949adb 0x1f9c15e8b7b05fa 0x237a6b7c35706ca 0x6fc298808f0726) (w 0x29442c6881f05f6 0x161c2c18585057a 0x18c454148df8892 0x161446f87e71507))) (q (q (w 0x29d45a248df8b0e 0xd5c14588df0ac2 0xf941f082b119e6 0x2884159883307b6) (w 0xdc41b685830b12 0xdb41b88d5c91bf 0xf6c2488d6a94eb 0x142a6b8c3e507c2)) (q (w 0x10d4222881316a6 0x14dc1c98471078e 0x80c0c88199103e 0xf6c6b88cc500f2) (w 0x161c2c183e507c2 0x15742a94b5386ae 0x6640df8631103e 0x2dec10182010fce)))) (q (q (q (w 0xf6c2c28491198a 0x35c62c383e507c2 0x17f42ae8d571689 0x33cc03b8d7108ba) (w 0x20ec5a98833056e 0x35bc46f87bd14ea 0xf841ed85850516 0xdc41ab858307ca)) (q (w 0xaec63387e691bf 0x1ef253ac2eb1246 0x4d40478079041e 0xbb44a780df074a) (w 0xc0415d8613037e 0x29d42c2811105fa 0x18c4236862a94eb 0x161c2c482c91626))) (q (q (w 0x124453a8cc488db 0x125c1f283e107b6 0x1f4c23687e706ae 0x29d654a836d11be) (w 0xaec101899305f9 0xbcc17687bd0322 0xa2c53a80fd194e 0x1f4c23687e706ae)) (q (w 0x2f42236c36d11be 0x3f45f082ed185a 0x16141078c4694eb 0x1742a84a958b0e) (w 0x2a545ef8b538aa6 0x18a41668479167a 0x8d417982ed0c3a 0x2d4a54ac5870b0a))))) (q (q (q (q (w 0x315a5a9c5870b0a 0x40c54a4bd180f2 0x237c3e9836d08da 0xacc66f8cf288db) (w 0xf841ed828b0562 0x187454748df87ca 0x2f7e0e482fa952b 0xaec3f38ca70f7a)) (q (w 0xd5c07e82ed1626 0x30b6236882906da 0x2d125efc2bd17bd 0xd943f34c478332) (w 0x20ea66fc35717be 0x21ac3f34d6f9aba 0x50c08381211ae3 0xd5c66f87bd00fe))) (q (q (w 0x30b43e9846d1052 0xbf40838bc699bf 0x46c5e34d73857a 0x1f4c1ab8d730fce) (w 0x337e66f86ff185a 0x35ce0a180d50289 0x35d608d81210dfd 0x27b408383651ae1)) (q (w 0x30b43e9835719be 0x337e299881e985b 0x35742488d6b1075 0xdc41f283e107b6) (w 0x3592616cc2d06da 0x8042dd8d6580e6 0xd943f381c914de 0x30b466283570516)))) (q (q (q (w 0x20a41ed83e107ca 0x20cc15987bd08da 0x11b441483571a9e 0xdc42c185891442) (w 0x16ec5e4436d86da 0x28860e4820088db 0xf1c4dfc191137d 0x30b62c385830406)) (q (w 0x6446b5c0770405 0x161c2c1828b0a6e 0xf941f082b719e6 0x1dc42a4d7187b6) (w 0x33cc3de8d710726 0xf6c1f283e1056e 0x14ec31985749ae3 0x35d416a862a9aef))) (q (q (w 0x50c07e80fb08de 0x18d43bb81451ae6 0x35dc41b899b0c6e 0x64403085330a6e) (w 0x8fc2c481fb0402 0x8fe3de85870b06 0x1ddc0a280fb1ae9 0x1ef42ba80790c6e)) (q (w 0x1e466242d580c2 0xb54299803d1aea 0x160c1f283e107b6 0x1f9c183853b0b0e) (w 0xb560df87bd0392 0x1ddc0a280391ae9 0x14dc2ba80790c6e 0x160c03082d50a62))))))) (q (q (q (q (q (q (w 0x1f9c183853b0b0e 0xb560df87bd0392 0x20ec31acce91a6d 0xf6c2ba86830d1e) (w 0x20cc29d83e507c2 0xb5410181910a66 0x161c2c1828b047e 0x1ef440f8d7106da)) (q (w 0x23041978378847f 0x160c2ba853285ab 0x2e643f348378b0e 0x35ce1a68d5c9733) (w 0x19dc2f484ef05a9 0xb9a16ac6450b76 0x10d4286850b0aea 0x8d433b85e909ae))) (q (q (w 0x20ec32288330b0e 0xb9c16a8d3685cf 0xa2c2dd8d731076 0xdb41f283e107b6) (w 0x207c6b888330a76 0x165444442d5847e 0x35de674883285cf 0x24126bcc81f1ae2)) (q (w 0x35f60888d7b8392 0xeac4e889bb0fcd 0x8fc3de8d791026 0x207c6b8883305aa) (w 0x16242c18a7c85ab 0xf6c6998d369af3 0x16ec6bc83e507c2 0x20cc14582d51076)))) (q (q (q (w 0x8fe40f823f1ae2 0xc2216ac1c90605 0x17aa6b8c12503d6 0x35fe2c68d79888a) (w 0x30161848c050615 0x8ec41d89b91ab9 0x2a5467789b89abb 0x186c67a81bb007a)) (q (w 0x2b8c3f382c913ca 0x14ec1b6823b046a 0x27963de823f0a32 0x2c84101858d1ac9) (w 0x33be3de823f0516 0xc3a65fc191197d 0x32fa67ac2c91ae2 0x2a540dd4cbf8592))) (q (q (w 0x33bc41d89b9164a 0x8ec11a8cf5197e 0x331428c853b06da 0xf6c1f083e513ca) (w 0x19d418049b9847e 0xb540888b6e952b 0x33144dc87e70392 0xf941f083db13ca)) (q (w 0x1ef216ac23f0f7a 0x47c3bb49b980f2 0x80c0df83071372 0x6641b6828b03f6) (w 0xb543e987bd047e 0x279607d8cdc9373 0x1a3434786351065 0x18d61f283e107b6))))) (q (q (q (q (w 0x2e625b7c9a71025 0xb543e981991372 0x8fe3de823f0516 0x204a16ac4490bd1) (w 0x3dc09e49b9898a 0x33cc14582d49733 0xf6c1f283e10562 0x8fc15988330b76)) (q (w 0x1a3c6bc8d36847f 0x2f5c41d858d0c7a 0x158c419862d0516 0xf6c1f2855f168a) (w 0xb5611f882907c2 0x6fc0cc89251951 0xde2492c2010406 0x80c0cc87d3068a))) (q (q (w 0x1ef403c82d50c6e 0xa2c2af8567168a 0x20a41f283e107b6 0x256216ac36d047e) (w 0x161416a855116a6 0x20a4316858707c2 0x2cc06c42d5847e 0xf8411d81e90562)) (q (w 0x1640ba40d986da 0x135c06c8b5380aa 0x32fe1d2808e81b3 0x23c0df84df0605) (w 0xac43ac4cef8b0a 0x24041e287bd00ea 0x35964cd87bc99eb 0x18c42a981bf03ba)))) (q (q (q (w 0x39a6b8c5870b0a 0x6644a78c5708ca 0xe4c29c8b451af3 0xf0c0e381910056) (w 0x1ef403c899b0406 0x20cc22487590562 0x1f9c67a84350bfa 0xf841ed828b1ae2)) (q (w 0x20a43fd858307ca 0x35c61d28585047e 0x1f9c08880d9193d 0x23c2a881bf0c62) (w 0x8fc41485871ae2 0xf94662858506da 0x2d4a06cc3db07c2 0x82c64f81e909ae))) (q (q (w 0x4441b6823b037e 0x18741774b538fce 0x3841ac80029ae3 0x2dec0cc81931b03) (w 0x9c6b887d3057a 0x80c62b819101be 0xac43de81c100f2 0x360e3fd85790516)) (q (w 0x11ec2208b6903a5 0x1a7c26383d30daa 0x384071835b0d42 0x37c3fd857916f6) (w 0x361403a8c569b0b 0x35c400f852c9b0b 0x131c3e980e708f6 0x1d462b80df1b0a)))))) (q (q (q (q (q (w 0x186c11f87fb07b6 0x11942318c9f009a 0x44424683a70912 0x10fc0138ab48a5b) (w 0x1e46168c570406 0xadc3de85771066 0x13429687590562 0xa2c64f848d0912)) (q (w 0x44416a87fb0af2 0x33146c187e68a5b 0x2ad61ed83e107ca 0x131c28585fb08bd) (w 0x35926b8c3db07c2 0x135c6b882b1156a 0xa2c5a9855b0a5a 0x8fc41487e70b0e))) (q (q (w 0xf9466280d90b0a 0x3592296c3db07c2 0xa2c55ac1bf0416 0xb54296849696a7) (w 0xf6c1f083e5198a 0x80c0e38d788a5b 0x2d1403a8b490402 0xacc2ae8cf30f7a)) (q (w 0xf841ed828b056e 0x8fc41487fb07ca 0x80c4df83c29acb 0x1ef44dfc57700f2) (w 0x20cc22487590562 0xe9467a8d651ae3 0x161c2c1828b0a5a 0x331416a80d90fce)))) (q (q (q (w 0x14b61ed83e107ca 0x161c2c1828b1ae1 0x331416a80d919ea 0x35961ed83e107ca) (w 0x12ac2628a351075 0x118426b84869ae3 0x147c6b884750a0a 0x1d448f82030726)) (q (w 0x157467987bd168a 0x10d46b282b70566 0x8fc414828b19ea 0xf841f28cc501b2) (w 0x2d82282c52d07b6 0x32bc6b2c6e30b26 0x20ec460887b049e 0x143c6b884c50956))) (q (q (w 0x12241ac835b08c6 0x1fec2bc84d71992 0x30b26b8c50d0222 0x1ef42bb8d7980f2) (w 0x10d42fd845f0562 0xf6c14583a71ae2 0x1f9c16a823f07c2 0xf9466280d90a0a)) (q (w 0x141629683db07c2 0x12ac25786671075 0x15e46b384f719e2 0x122423187fb0b06) (w 0x34dc2c484df0222 0xf9466287e70a0a 0x2bba282c3db07c2 0x2544188452d865e))))) (q (q (q (q (w 0x2546318855b0bf7 0xe942c1828b137d 0x18c42c38b530ab6 0xb542c2823f1052) (w 0x22844924d718f7a 0x35c415b855d168a 0x20a41b6828b0f7a 0xf841f28cc5047e)) (q (w 0x228628280d907b6 0x20cc492c44919e9 0x228415882b319e6 0x3645a9855b074a) (w 0xf6c1f083e5198a 0x141431885870b0a 0x33ca06cc23f1052 0xf841ed82b1124a))) (q (q (w 0x160c4df450587ca 0x1414450c7bd0b0e 0x1614145855b074a 0x3642fc88330b0e) (w 0xf841f28cc505aa 0x8fc414863107b6 0xf94662828b156a 0x3602282c3db07c2)) (q (w 0x315c15e8193032e 0x187417587d316f6 0x64445083a50ab6 0x14640df81c10406) (w 0x1ef42bb899b00f2 0x161c2bc85850516 0x20a42fc83730ff6 0x14143f380d9047e)))) (q (q (q (w 0xf841f28cc505aa 0x137c5df42d587b6 0x20ec3448d370a0b 0x15846798b4511be) (w 0x331406c82d50562 0x20a41ed83e107ca 0x241c3e942d5847e 0x81430e87e705d6)) (q (w 0x23c2a8880b037e 0x20cc2248cf5074a 0x161415882b319e6 0x36416a83730b0e) (w 0xf94662823f1052 0x1f4a2fcc3db07c2 0x21641758533188e 0x80410181bf0322))) (q (q (w 0xa2c2fc87bd00f2 0xdcc2c385830b0a 0xf841f28cc501b2 0xb5411f882907b6) (w 0x161c2c1853081b3 0x20ec6bf8d3685ab 0xf6c14586830d1e 0x18b461883e507c2)) (q (w 0x17e606c823f1052 0x15745a280771aad 0x237e1f283e107b6 0x241e0c8819919bd) (w 0xa2c03b89258406 0x1ef415b8cf30b06 0xf841f285870566 0x160c49249bf87b6)))))))) (q (q (q (q (q (q (q (w 0x32c429849258b0e 0x160c11a8ab58a66 0x241c0fd4b538b0e 0x8142994907837e) (w 0x11241df83a5011e 0x160c2c282d50726 0x33cc11f88290b0e 0xf6c1f283e10562)) (q (w 0x4f406f8a18840b 0x4541ac86e10d3e 0xbec3fd8579194a 0xb5615e82ff020e) (w 0x1f9c15e82fb04ea 0x20a40df81dd0412 0x16442f480d9047e 0xac467984490bd6))) (q (q (w 0x20cc1028b450516 0xf841ed83e5137e 0x340de8218988f 0x311c0478cab00a6) (w 0x161c1f08585046a 0xb5c102823f1052 0x241a102c9bf1066 0x8662c387bd0b06)) (q (w 0xf8409e805b1955 0x16142c3808f00c2 0x1f9c5a2855901be 0x8642a9863116a6) (w 0xa2c10287bd124a 0xf941f083db0b0a 0x36411f88290b0e 0x119430a420585ae)))) (q (q (q (w 0x1b84377869f0433 0xb7c19983310dc6 0x344a483c1f300e2 0x32c4f582fd06b2) (w 0x19143fd857908ca 0xc6568b36924b 0x230433083f5124a 0xaf43fd857905ba)) (q (w 0x237c67949258c8a 0xf841ed828b056e 0x237e11f882907ca 0x64c0cc841f1249) (w 0x24960e381c1032e 0x199c6168d671371 0xa2c0f989251076 0x237c41985830b12))) (q (q (w 0xb7c0cc881f117e 0x249610282bd065e 0x2494100899305fd 0xde419788bf01be) (w 0xaf406c836d0516 0xd6465286c4924b 0xbec0c981970086 0x7ec10088e105fe)) (q (w 0x264e15e87fb0af2 0x1a4c26f8d671a0d 0xf841ed85891a6e 0x26e61b9858307ca) (w 0x1a2441d8645120d 0x15e42bb85191372 0x70449282bd0ff6 0xa2c11f8993038e))))) (q (q (q (q (w 0x241e10287bd11be 0x36406f8cdd1371 0x26fe33986149373 0x1b7428a84650912) (w 0x15e408382fd06b2 0x135c0a38170966f 0x44c232848901a6 0x2cdc492836d1372)) (q (w 0x70410181990326 0xa2c10288df1326 0x18520a3c23f057a 0x193417e867b0902) (w 0x1a7c362840506b2 0x1ec04086fe924b 0x65c49280c9028e 0x241c10181990326))) (q (q (w 0x15e41458993038e 0xae415e823f0ff6 0x8d410287bd11be 0x2d120a3c0d90476) (w 0xf841ed855f0bf2 0x51c11f882907ca 0x1ef410288df1066 0x51c66587e6828f)) (q (w 0x4f20a3c0d906da 0x35d444b45f981e6 0xe8429b48978dfe 0x7ec0c88199103e) (w 0x6fc3de85870b06 0x152c0f388970516 0x81411f8829028e 0x2e622a5c36d01b2)))) (q (q (q (w 0x152c0f4805900a2 0x51e06c823b028e 0x4f408386f105f9 0xaf444182df01be) (w 0x1bc608984888a97 0x2c374846509c6 0xf1c03181d30d9e 0xb542a581a10a3e)) (q (w 0x1fec2bc85c30b82 0x16342c8858f0892 0x17a410881ef01b2 0xac467984490bd6) (w 0x2d1415988330516 0xf9410281470ac2 0x8fc41483e107b6 0x156c09089588423))) (q (q (w 0x8443f38631060e 0x161410281470416 0x20a41b6858707c2 0xc3a0a3c0d9047e) (w 0x20a41b68631023e 0x51c3e980d9047e 0x8461f08958840b 0x3640a389d50fa5)) (q (w 0x846108805b00a6 0x4f216ac62d1369 0x82c0f4805900a2 0x8ec2c2855b0aa2) (w 0x84411f88290b0e 0x51c3e980fd040a 0x1874429420581b2 0x3640a387d3040a)))))) (q (q (q (q (q (w 0x16602c89d281b3 0x161c2c484610c55 0x161c2c28a82828f 0x82e4a582fa840b) (w 0x8460888abf129d 0x161c2c286311ab5 0xdb62318486847f 0x152e125824f0a45)) (q (w 0x2a6a46fc84f1085 0x2faa483c2bf0582 0x45450749258756 0x72449249938766) (w 0x1b2636486dc9373 0x7aa4e9c3571785 0x1cf2104c0510412 0x18bc61849d58dc6))) (q (q (w 0x2a0e0cc8b20941f 0x26a254dc6450cc1 0xeac2dd8b378222 0x17fc41989151052) (w 0x1ddc2c1858501b2 0x29cc3f34b5399f2 0x32f42464b5396a6 0x20ea5e1c4450756)) (q (w 0x36c414868319d2 0x1a3441985870b0a 0x2d4e5a9868f1026 0x1b525f5c3ab1201) (w 0x311e65b8c2d8d3e 0x2b4a4aec95d1181 0x7245324cab8756 0x337e3418d729963)))) (q (q (q (w 0xd140818d5505e5 0x2d4c2b3851916ca 0x1f4c1148a8a99e7 0x159c3de80d919e6) (w 0x20ec5a985631066 0x18a423b422999be 0x2222679c10305da 0x1f4c1998331083e)) (q (w 0x12bc4f3832f19e6 0x265c27b84ab095a 0x11143fd857909be 0xe8c23a4cf38c8a) (w 0x8a431b8cf299eb 0x20ec5a985631066 0x10d4480422999be 0x180c1d587bd19e7))) (q (q (w 0x160c2c288330ade 0x137c4d98b5301b2 0x20ec61887770c8a 0x18d4114882919be) (w 0x337c41d82291052 0x18d606c837c8453 0x8a611489b51025 0x15bc1d58ac90f79)) (q (w 0x32ac2898b531066 0x18b431788290fce 0x33a441442298452 0x207c2b488330abe) (w 0x337c41d8b530452 0x35561a2837e9a0f 0x29025b7cd0716dd 0x32c43f34d078392))))) (q (q (q (q (w 0x15b43de8b6f0c5e 0x157c41485691066 0x2dbe5a98229103e 0x356e421860f1849) (w 0x1a3c40985691aed 0x207c2af882916de 0x2d4c66f883b0452 0x2d4e222896a8453)) (q (w 0x14925b7c0f708f9 0x1a6c292c19b0732 0x163c4444cdf8e1e 0x3646aa4d678b22) (w 0x13dc2568cf09ae3 0x1fec2bc8d5d09be 0x207c03c83c7072a 0xcbc3ce8d6e99e3))) (q (q (w 0x22f416f82030382 0x33c43e98199057a 0x1ef421a80790af2 0x204c2ae881f0aca) (w 0x180c1f0845d016a 0x161406c85ff07b6 0x1f4a678c8330b06 0x156c0df88bd1ae2)) (q (w 0x161c67887e70c62 0xe9403c855d103e 0x1ef430184351202 0x161406c85ff0aca) (w 0x2aca678c8330b06 0xdec0b3835714e2 0x2dea559c0df068a 0x1f4c31a8d6f86ae)))) (q (q (q (w 0x4d409b84c71566 0x1ef43bb80790222 0x23c44914ab381b2 0x147c3e98d5d0c8a) (w 0x6fc0ff88bd0322 0x2acc3f386310ab6 0x24041e383a519e2 0x159440f87bd00f2)) (q (w 0x17fc3bb85870aba 0x20cc2c28603086a 0x2a7a559c0d90b06 0x15045c083c500de) (w 0x234c537884f05fa 0x33c615e87fb0af2 0x352407180e11769 0xd641bd832f05c2))) (q (q (w 0x73430a8cf106ae 0x35cc41d86451756 0x144c6b887d3057a 0x1fec2bc856b103e) (w 0x17fc4148813086a 0x3642c185850c06 0xd6455c800a976b 0xa5c01586e50dce)) (q (w 0xf1c1d78245126a 0x1e4480820103fe 0x2d45da87bd0392 0x15e41f083db08ba) (w 0x20a430184350ff6 0x20cc2c1858501b2 0xa5e1b2837c816b 0x2d605a80d90fce))))))) (q (q (q (q (q (q (w 0x305a1edc0390371 0x2d422d875900ea 0x180c21a8ab31052 0x20cc06c85830b0a) (w 0xe9448440b58eee 0x12b427b445d99de 0x11743cc88288dcf 0x154403c8b0888bb)) (q (w 0x161410286310f7a 0x137c5f742058b0e 0x1f9c10288290eb3 0x1614300843508ba) (w 0x1a4440980d90b06 0x81641986871076 0x1e6441487590fcd 0x1a1c41d85651052))) (q (q (w 0x34e222ec6911026 0x1d6441d460181c2 0x20cc34888130d0e 0x43408486c49567) (w 0x7fc17f8193032e 0xaf45ef81c906b2 0x15cc28c8ab30fce 0x8a43fd85790a76)) (q (w 0x20cc22e87bd00f2 0xafc16f4ab38fa6 0x14143ce86e51573 0x6641018b010f06) (w 0x2acc414855d103e 0x20ec32285790fa6 0x1e434888130d0e 0x20cc102845d0f7a)))) (q (q (q (w 0x1e7616182fa8a0b 0xe4c59f8b110dc9 0x7fc0c882450a6e 0x1f9c0e48a21126a) (w 0x15e429d85730eb2 0x1e411485870b06 0x41c24446e58f7a 0xb24318830b028e)) (q (w 0x17245d58876828f 0x12241d3860f08c6 0x51c3f381111212 0x342c425835704ea) (w 0x20a42ae881f09be 0x15e422e85050dca 0x1a1c41d82050ff6 0x51e41986911026))) (q (q (w 0x81627085c50ced 0x2d63bb81470169 0x51e35087090735 0x34e222ec7830e3d) (w 0x138c243450589c6 0x21de1d586e588c6 0x113249acd431181 0x48c4c2444d961e)) (q (w 0x29524c2c46905a2 0x13f2510c1cb0766 0x13f621e83c707e2 0x160c2c4835319f5) (w 0x16243448a7c9567 0x2a844254a7d8b06 0x2c3e19780d91613 0x29f441d864513ce))))) (q (q (q (q (w 0x350a588c0b51026 0x15545888bb58936 0x35143fd85790bd6 0x20ec322858d0cbe) (w 0x2c4605a881314fa 0x1b845f7c6c102f9 0x15e4425831519df 0x29f441d864513ce)) (q (w 0xa4414682951026 0x33c605a87bd1622 0x33ee3fd85791a85 0x1f4c17d8b650fcd) (w 0x2ba43d981f10c22 0x19d467d83f11652 0x197c24d8d450bc6 0x29f441d86450b1a))) (q (q (w 0x29ba6a4c0b51026 0x15542ef8889062a 0xa44678849b1a92 0x1fec2bc8b11051a) (w 0x163432f8d4513ce 0x204c53e883b0c8a 0x1dda588c7bd016a 0x92c6774cf19af2)) (q (w 0xc5403c8a510406 0x170c67885db0cc2 0x19142bc884b0cee 0x2d44098a7d1076) (w 0x2c4440f87770f7a 0x1014162861499df 0x9c38583d30d42 0x1f9c62b84e308fe)))) (q (q (q (w 0xe94026855b0c62 0x80c0c885331142 0x266c03c843f037e 0x20a46778cf10822) (w 0x161c2c185790b0a 0x20ec32285d90ff6 0x2d4114881314fa 0x2c4440f87770f7a)) (q (w 0x14ec56688369143 0x2d411485d91142 0x2c4440f87770f7a 0x2b3620a89009143) (w 0x33be06f84c708f5 0x186c31887e718ae 0x6440ff81bf0ab6 0xf1c1d283930a6e))) (q (q (w 0x161441480791202 0x1ddc40985870b06 0x2ed44604587903e 0x7fa678c7fb0af2) (w 0x1bdc1ae81c900f2 0x15e467883150db2 0x20dc56687bd0322 0x26cc6a785e30b26)) (q (w 0x17642c3853b0b76 0x204c53e883b0c8a 0x2c4440f87770452 0x1ef44508291051a) (w 0xfb45da4587816a 0x19dc6a2865f106f 0x22842c385df0bc2 0x20ec32287fb0af2)))))) (q (q (q (q (q (w 0x161e05a881314fa 0x228620885c10bd1 0x16342ed8d79103d 0x2cea588c0b50eee) (w 0x80c024802705ba 0x266c03c81370272 0x1fec33b8b110cc2 0x1ef453e883b0c8a)) (q (w 0x15e45da4cf18eee 0x1e45564bb58ff6 0x15e436c86f706ba 0x2ab4136899a955b) (w 0x29bc5da88c1062a 0x20ec2ca85931622 0x161c67888a114fa 0x2d43de87771026))) (q (q (w 0x2ed61f68d42955b 0x2ab432f88370bd5 0x1fec2bc8cf11142 0x204c53e883b0c8a) (w 0x24022c3c587016a 0x2fac202861508fe 0x126c3858889063a 0xa343fd85791182)) (q (w 0x16342c985e10522 0x161c2ee867714de 0x204c53e883b0c8a 0x253405a87bd0eee) (w 0x1774537835701b2 0x204c53e883b0b0e 0x178433b8acd016a 0x29f441d86450bba)))) (q (q (q (w 0x161c3bb80b51026 0x2c3c33045878f7a 0x20de53e883b0c8a 0x25361f883ed16cd) (w 0x197c41b849b19f6 0x20ec32285871a8a 0x2d43bb87bd14fa 0x9b410045879026)) (q (w 0x1b740e3869a906f 0x2b361a68846955b 0x19b2587c5830b12 0x20ea5f5c4ab069a) (w 0x17745884b0f961e 0x137c32280b50cee 0x364579884a8bbb 0x176427686570d26))) (q (q (w 0x2d42ee8661065e 0x2c3c26f82290c8a 0x197a2c3c7bd0b0e 0x1a822eec6470936) (w 0x1982588c10b021e 0x2224678c6490662 0x20ec53e881299f7 0x35c62e186dc9a93)) (q (w 0x25626b9c2471111 0x77411f830700b6 0x28ac4144d7787c2 0x2d46a485871aee) (w 0x1ba4290881e9af3 0x74c04786cf0ac2 0x16144d98c0f1052 0x7bc05a87fb0af2))))) (q (q (q (q (w 0x118c30581bf0b0e 0x1224136804d074a 0x303e0888c9f091a 0x1ddc1ab8d790fce) (w 0x35e44258d489af3 0x12342228cbc9a93 0x1ddc2c3823f074a 0x29aa11fc0b51a92)) (q (w 0x15146bcc107037e 0x26cc2dd860910f6 0x17a412485e29aff 0x8fc5e188289b03) (w 0x8fe05a8d490eee 0x1f9c3bb8c0f1991 0xcbc486423f847e 0x303e1d6869a921b))) (q (q (w 0x23ba6a4c4971139 0xbbc197881f0322 0x161c1648b131126 0x1b3a449c0b5161e) (w 0x24341ba4d838db2 0x1fec2bc8357195e 0x2c3c32280b501b2 0x170c02681d2921b)) (q (w 0x8446a78a6f0602 0x15e41e986d7121a 0x2c3c2c381ef0ff6 0x138c2728777016a) (w 0xd5c5464587847e 0x224a486c37505da 0x138c11f48938206 0xcbc081890c951b)))) (q (q (q (w 0x19142c385930cc2 0x44405a8b0f01b2 0x1f4c44987e70eee 0x224e2c98d428b0f) (w 0xdd419788c10cc2 0x2a3432284e506ca 0x8fc06c87fb0af2 0x178a486c0b5161e)) (q (w 0x2a362c9865f07da 0x19d4546898f195d 0x15e432284e509c6 0x2d4587823f0ff6) (w 0x24343f3877716f6 0x360c0e940b58b0e 0x3643498d548b0f 0x2d426f823e8eef))) (q (w 0x8fe5328828816b 0x8fa486cab31075 0xc3c1838631037e 0x183c33a8486847f) (w 0x61f 0x0 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,144296340263207871467024384530026814652420),(4,1153045214430691535),(5,1769950938648330244),(8,1053962173398220933),(11,1053962173398220935),(13,1053962173398220947),(14,657604719426961424),(29,118760477499525),(44,118758464233607),(70,92369178460297),(71,1071984270166769830),(90,1925272),(108,1925297),(109,9187550532977523703905),(115,2435204416456364179460),(163,30225949706249592599789572),(181,1004423673317326988),(187,936845491127328910),(191,1126004373065261239),(192,8781695141208258961583),(193,1040435979809505377),(194,972870438513442949),(195,77380587593332632860598448),(209,10773348923201055662084),(210,10773348927599706152964),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(230,56628540252207),(232,10846928735012546469894),(233,10847144907794660253702),(234,10847144912193109417990),(244,819750800968704134),(245,1035923583082487942),(246,1035927981531652230),(252,8560320698774741164228),(258,67077122302031),(260,1035925232752582793),(261,51681207705638),(264,38487068172313),(268,67076786372627),(272,53331750412320),(274,16980517069),(276,2040043),(278,1806001728584532012),(287,8670825499190151528561),(311,30239925592079),(313,140753663131817),(319,74357571806784438798565524),(327,831924723608170158329017245737),(331,17181368496),(355,14905230450026009223186),(362,16711999713),(371,20771479616327491572077834781940203566),(372,71939646596776409890603142),(385,51680737804313),(386,100617462030469),(387,104465886920854),(391,61029539692607),(397,4612172457768168833068),(402,1107989974488637606),(403,138555311210687),(404,1108009767241474203),(406,1022421581635739802),(410,1747430194417139756),(415,118761349750877),(416,1139539361270186146),(426,454917442998018089),(438,6308978758),(448,80273342496835),(449,548872),(451,548888),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(461,1459221259950268420),(465,125358017388676),(475,136905708339353),(489,15053020595190753755202),(491,923326993851793540),(493,810742502202318997),(494,932334193106534532),(497,986377388634980484),(499,119860593524899),(514,222108194734179),(524,495447641426616390),(526,846776247359185044),(527,925775),(529,307041169708493862060008505410),(550,2271892347914856037619194541916176),(558,20771337619641134942900394858547036164),(566,563012082741321776),(593,423388948615282714),(594,77379886544991440625787077),(612,5192923331761425220963724221186220),(638,53331481591816),(642,262472003194750851076975542276),(650,218259904036963),(654,37782953708079925550268453),(656,62129185644621),(658,55531914207237),(662,103912238358629),(677,55531914371117),(679,563000534983155732),(682,68726255394893),(684,454893802491289620),(707,262474118076930293647676858374),(718,13429734148748914294828),(719,307042983687456031321362907180),(720,307042076661112988414421516332),(729,1080994217999302828),(730,1135039063399170220),(731,5192920853161189796119410466226348),(734,62129319985231),(740,13503521126143398363182),(743,77380144848956864486310063),(745,131957436235982),(746,131957436039342),(747,131407076245678),(750,68726725271643),(764,84122706968709),(765,74356280566225577107046494),(768,17614096554156082120614521895129235460),(794,17181794494),(796,1153058410315186401),(810,138555311210682),(812,563009333827764284),(842,1751936540138848260),(843,12617965744),(844,1751958533056086060),(845,1787965337157812228),(846,140750106255527),(847,1823994134176776196),(848,1842008532686258180),(849,99516138307731),(852,3252501),(854,19949268380100378662846468),(856,3350807),(857,3219739),(859,3318043),(860,3350811),(864,3318049),(865,3350817),(866,144296340263207871467024375518977994047492),(867,3219749),(868,1319612968828518444),(870,3186983),(872,3252519),(873,3285287),(875,3350823),(876,1769972931565568044),(877,14646976032994075500562),(878,1783483730447679532),(879,14352044320389790793794),(880,1819512527466643500),(881,1842030525603495980),(882,745542),(883,563003286044237904),(884,14499618272979467206722),(885,14794766178158820032578),(887,224307217989731),(888,51682549882899),(889,216060880781411),(890,3187007),(894,3350847),(895,129202415255684),(897,3219781),(898,3252549),(899,3318085),(901,14942340130748496445506),(902,138554573168781),(903,14610298737421724516418),(904,548919),(905,1139547611097506012),(906,3219805),(909,3318109),(911,262463237744553761983627837444),(912,136904768684215),(914,80273342496875),(915,756685010740740136),(916,1026900988382969956),(917,1134987379439861884),(918,1080944183911415920),(923,2271904727617627924775191047192580),(924,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(929,1008886589873487968),(931,8634116662475879710870),(935,810728206269186100),(940,100613703393377),(944,1153060607592603709),(949,120958427021465),(950,1153060609002791128),(955,9298276037814369648821),(959,8855504633851362640020),(961,68726255132717),(963,5192923329041194579903115133526178),(965,105015575674934),(967,486444288650321940),(968,1139511323186798761),(970,463926291520200745),(972,56631358840857),(974,34088820334630),(976,1031448572636463213),(977,609136625549358419928757354630),(980,140754468774069),(985,486444289657053225),(996,454900949786730537),(1005,1491011),(1006,2150098844208105591415719610859524),(1016,2150098844208105591415721020260358),(1018,1117012568181407864),(1020,7268841412844082880644),(1022,9150409303414520447096),(1023,486444289120182308),(1025,8560329705973257527462),(1027,1116972980930379896),(1029,8560329705973257527465),(1051,283753167957860360),(1057,6912983122),(1058,53331817521222),(1059,139105000063164),(1060,103366241099909),(1061,8389378110),(1062,95118830026900),(1063,6308913214),(1064,108313439240333),(1065,12148162713),(1066,6912770056),(1067,6912983062),(1068,1071984270166614182),(1069,67077793439806),(1070,77380587633869427754893516),(1071,17593863946257),(1072,67624126308374),(1073,1013432525396541492),(1074,6308651030),(1075,138003475005588),(1076,77380587588826834210062484),(1077,34088551882774),(1078,8744567407048492089396),(1079,141303955292256),(1080,140754468765877),(1081,128655679652002),(1082,60480052568134),(1083,843867),(1084,977373488384573480),(1085,7382745110),(1086,7382745158),(1087,135802303979668),(1088,1053944579265732770),(1089,30240126828564),(1090,1139548159443697773),(1091,9445872508951536042172),(1092,262470492037476332793191841836),(1093,140754200232119),(1094,12617949331),(1095,84122572750871),(1096,1153060609606779061),(1097,2535581007852477025574502607208514),(1098,12282306695),(1099,74357608731798882516779140),(1100,55529901023268),(1101,633901773306272447823716139170),(1102,139102718148756),(1103,1053947328648847525),(1104,62128782958640),(1105,8781695141206178586793),(1106,139100503318676),(1107,16980041909),(1108,855784546259771542),(1109,127554691555464),(1110,508963389251592217),(1111,139104395690153),(1112,6510305342),(1113,1107986124788383795),(1114,62129319952446),(1115,8560329678483520290951),(1116,77380587588826833874288788),(1117,17181941936),(1118,454892702174330888),(1119,32989040254996),(1120,8389361724),(1121,12617900199),(1122,454896551270432809),(1123,1008915730689867918),(1124,98410317651988),(1125,6510231622),(1126,62128917299232),(1127,2271904730338006202848682145497134),(1128,121502545199184),(1129,34088551882790),(1130,463926290647785513),(1131,15053092659383337893938),(1132,139102717640851),(1133,623994323983129723818510745796),(1134,125906632220841),(1135,6912983102),(1136,454892702644117542),(1137,563003286044147789),(1138,1157562003633340440),(1139,91812912316438),(1140,623994323983129723818510745733),(1141,563012082606932016),(1142,32989040255012),(1143,563012082606768164),(1144,103912238432364),(1145,548905),(1146,8855121781692070961176),(1147,16845889630),(1148,74357498236005667568926854),(1149,1153054011462967458),(1150,62128917102600),(1151,508960088904769561),(1152,43985163067417),(1153,51681744576537),(1154,30240126844950),(1155,2150190453584401461496005454520324),(1156,53331012018201),(1157,8855256872091927494681),(1158,129207717240956),(1159,140753193271458),(1160,83015275585544),(1161,508960090515251217),(1162,140754200363239),(1163,62125158744081),(1164,9445818460804647608401),(1165,122058542899350),(1166,184665178586136593),(1167,38487470710809),(1168,563017029805252677),(1169,103366375415972),(1170,6912983078),(1171,38486598270998),(1172,8634116660276118233255),(1173,16040583290),(1174,120958897053836),(1175,104466222489745),(1176,130306959974522),(1177,1044961022799282245),(1178,309517049897745085402662322236),(1179,67627213692996),(1180,1053946228801650850),(1181,1130506872711053460),(1182,1126021967399051474),(1183,103366375415941),(1184,99517749108884),(1185,990895282047819909),(1186,756683904920002569),(1187,92368640614409),(1188,9335097462319832473764),(1189,6308741171),(1190,51132458410009),(1191,45084674809881),(1192,589329282504707861550000816222),(1193,247715573369208839),(1194,9224227824150620070042),(1195,1080963973643444247),(1196,13826056326),(1197,238708374114467845),(1198,972892978166079548),(1199,30239925518361),(1200,138003474841748),(1201,38486598271001),(1202,1044961022799282309),(1203,4698038294),(1204,12148146239),(1205,6510313552),(1206,22542136057878),(1207,13826056359),(1208,8892267487367984693388),(1209,120958896734355),(1210,53332622442513),(1211,1031445275443626117),(1212,22542136057876),(1213,120960373522453),(1214,454892702174330905),(1215,1126035161940942995),(1216,6510305350),(1217,945853788350218387),(1218,1499283),(1219,12282151059),(1220,1153058410315186329),(1221,120960977436820),(1222,563017031214735452),(1223,563017031214342189),(1224,84122707066889),(1225,56628540129287),(1226,113260906021007),(1227,67077793366063),(1228,1153058409308528856),(1229,26391030841369),(1230,1044961022799618212),(1231,120960775782469),(1232,1121500773102272665),(1233,59380406312996),(1234,120960775135253),(1235,140754200477921),(1236,60480052314134),(1237,9445786912517847793809),(1238,140754200363233),(1239,1153060604975915181),(1240,62127104729096),(1241,67077793439838),(1242,16712122593),(1243,1121523316177813670),(1244,56631157514281),(1245,140754200305847),(1246,128655545450658),(1247,441404995788070962),(1248,60480052568102),(1249,1026924081684324520),(1250,99515734925349),(1251,131957435981998),(1252,33551491928950896100589612),(1253,56630419439654),(1254,130298906689572),(1255,495452588557656105),(1256,508963387439767593),(1257,100616454529047),(1258,1652879341253935148),(1259,972877035583119493),(1260,1153050159749660834),(1261,67627347927110),(1262,99517749035161),(1263,8389509214),(1264,1153054011463008418),(1265,1153045214564933848),(1266,123705326895237),(1267,563017031214735420),(1268,9076870067985174544455),(1269,37783433318922792127094788),(1270,118757524684933),(1271,972892978501812357),(1272,135804182798469),(1273,118760410349661),(1274,990910675210543237),(1275,136904701681880),(1276,1153058409979633880),(1277,103366241173657),(1278,62126970511368),(1279,62126970707985),(1280,1153056756819443887),(1281,1153050159615328401),(1282,1153050160085090449),(1283,8781474434586324025489),(1284,1139543212580855970),(1285,9076843046387409543207),(1286,127005875388591),(1287,140754199961753),(1288,9445786911418470383761),(1289,1126004373065261234),(1290,1153060608667295932),(1291,184665178586120209),(1292,454892702778163205),(1293,120958897053844),(1294,123705327009940),(1295,9445872513900143747260),(1296,56631627161607),(1297,9076843046387410083975),(1298,77380587561805233492656290),(1299,104463672131679),(1300,1121511769090990233),(1301,68727060881502),(1302,124807187701924),(1303,13221101576),(1304,124806717800596),(1305,9445800442560801079501),(1306,8389492828),(1307,8449626707038779580580),(1308,43985028849681),(1309,9445818461904629571746),(1310,1040432131183132807),(1311,140753663074477),(1312,7382818854),(1313,1031423832416747653),(1314,1108016912255041711),(1315,62129319575569),(1316,1040435979809628310),(1317,62129655570480),(1318,122058073038998),(1319,140749770711190),(1320,62129655119889),(1321,990895283188695173),(1322,56631627399206),(1323,6913040422),(1324,9335043396576530505822),(1325,8781650092566125265041),(1326,9298239956233342033961),(1327,8855473062466562695209),(1328,8855464055267173736489),(1329,1153050159279866018),(1330,7584145446),(1331,12148039833),(1332,1139534415280095380),(1333,12282282134),(1334,118759537975444),(1335,8389509182),(1336,125355601207437),(1337,140754200363191),(1338,118759873749145),(1339,126455917371444),(1340,1787980733541957636),(1341,1080990366486618164),(1342,16980467937),(1343,950367834143244420),(1344,108309143920738),(1345,486445391383273513),(1346,508929300297359377),(1347,140749770719407),(1348,120960373129285),(1349,4612194980714644938793),(1350,563017031214809165),(1351,103366241173637),(1352,1026941673467609236),(1353,563009333827960868),(1354,499951789131743254),(1355,62128917086216),(1356,77380587620358628872519861),(1357,8389492796),(1358,1053944579265675409),(1359,14647012062339038109700),(1360,12617908287),(1361,123314603042287727034376258),(1362,1139540462862303411),(1363,5132043909859618731993148339421329),(1364,463901001544704022),(1365,1139547611433148585),(1366,17613609726801645310645872814238875652),(1367,1153060606586691772),(1368,1116994974048518160),(1370,71335183677961894102401192),(1371,34088551628819),(1372,32989308690468),(1373,135252212596886),(1374,633901773896658352168154661036),(1375,45633893752854),(1376,936862533758886028),(1377,999903580948406407),(1378,1026918033095172228),(1379,37480611536681379444654146),(1380,463924642386993193),(1381,26391030824985),(1382,16980590828),(1383,120960776290485),(1384,139102718148789),(1385,62129320009798),(1386,76472675504756587238244432),(1387,3691388975),(1388,247725470047715335),(1389,130299712094288),(1390,1432212305697226798),(1391,792728651904909447),(1392,7584178256),(1393,56631627276329),(1394,83417800127395165368287236),(1395,62129655570512),(1396,563012082607079492),(1397,138553766846531),(1398,16912310332),(1399,68727060865084),(1400,9298276037813631156400),(1401,140750106263615),(1402,1026941675413602445),(1403,1026941675413930165),(1404,8389484636),(1405,549493036112371767),(1406,68725651243067),(1407,125356473647197),(1408,8187682863),(1409,9445818447610508075117),(1410,81915763957768),(1411,307042983687519092713074475052),(1412,103365905195102),(1413,307042983687519092713074475057),(1414,486444287844851717),(1416,1842008533156159492),(1417,103366375415956),(1418,12282282007),(1419,7181475876),(1420,247725470584791078),(1421,463922442356989974),(1422,4697825299),(1423,56631425687559),(1424,59380540940324),(1425,454917440850272261),(1426,139100503318692),(1427,1157525168114761782),(1428,55531578957860),(1429,6912417811),(1430,876638),(1431,6308741179),(1432,99517614497886),(1433,67076719501344),(1434,563017030409003053),(1435,495452588557656089),(1436,53331616120840),(1437,2435204417556077133828),(1438,108312969494662),(1439,53330877554705),(1440,33539064520742),(1441,184668476852469765),(1442,1026940575633997924),(1443,901258132033129809413424119852),(1444,454889953395154949),(1445,2029367050631890780169),(1446,9297974246605583335548),(1447,91812442480648),(1448,90712930852872),(1449,7584096348),(1450,120960373522613),(1451,12818792542),(1452,14610325770565971460142),(1453,7382483003),(1454,9076653868811560337447),(1455,2271899778577775274351287710793772),(1456,15053047628335000698926),(1457,74357830281905344559374511),(1458,1499317),(1459,43985028849689),(1460,108307264380953),(1461,55530034888709),(1462,563017029805285453),(1463,120960776175769),(1464,1153054008510218385),(1465,16040018014),(1466,9298289542015040790696),(1467,1026939476390346884),(1468,9445872508951535780027),(1469,34088551882777),(1470,8634103167071704154309),(1471,14942340134597927993410),(1472,14610298741271156064322),(1473,53331481886728),(1474,16039788606),(1475,1085496165540438178),(1476,12617949347),(1477,14832083052),(1478,4501446951832817950743),(1479,12148048020),(1480,1482915),(1481,103366241173668),(1482,68726725247067),(1483,609136625549358428175966994566),(1484,10268885128),(1485,508966138433806377),(1486,990904630581035153),(1487,936845491261546636),(1488,1085481871150817420),(1489,1053941830553813154),(1490,792713258406576263),(1491,131957436063918),(1492,17593863946247),(1493,68726255534157),(1494,130307430326404),(1495,655427),(1496,2990405),(1497,463901001544548359),(1498,32040076413534074168787010),(1499,56631426162767),(1500,98414478770258),(1501,936845489248256133),(1502,20771662165441564377594952087272538149),(1503,53332622385169),(1504,8744788136213368578196),(1505,508963389252026393),(1506,1139547610023387289),(1507,118757524684947),(1508,563012083211083824),(1509,9335178533710866424028),(1510,1139534415279980692),(1511,9445872513900143747292),(1512,30239321432084),(1513,7268773850052505419816),(1514,855780146803818641),(1515,139104933036248),(1516,508966138030718993),(1517,118757524570247),(1518,118757524643975),(1519,463904850171043881),(1520,118757524668551),(1521,128106796458149),(1522,8412530547011920011396),(1523,9335178522162772713645),(1524,104466222522513),(1525,139105000063069),(1526,824215362966437951),(1527,222657547345936),(1528,68727060865116),(1529,61661563169435711748235396),(1530,140754200436967),(1531,1062977070912282788),(1532,1153058410315260133),(1533,84122707042437),(1534,1121526065091354820),(1535,824251100920053800),(1536,9187519006128649724039),(1537,1139547611433148645),(1538,74357424264358147099312296),(1539,140753193156753),(1540,1121527164602982497),(1541,51682549882905),(1542,140754200355045),(1543,1787968089158205444),(1544,262471701406026817888745365508),(1545,9445786911418671710353),(1546,120960776290373),(1547,6912868360),(1548,8633932013791847137425),(1549,62126970576913),(1550,999903583163039879),(1551,62127104794641),(1552,125906229543045),(1553,68725987041312),(1554,7382818914),(1555,7382818917),(1556,1121520017173348568),(1557,120960776290437),(1558,1328598175166021636),(1559,8117513251720191443078),(1560,140754200477849),(1561,990873288190853190),(1562,1121520017173348505),(1563,140754468946140),(1564,1013431976714698905),(1565,9445818456959444811921),(1566,9335137992517187502225),(1567,1031427680908943508),(1568,140752589668560),(1569,548886),(1570,120958427021460),(1571,2089330846582459044890558647549956),(1572,77379554490087314904563862),(1573,70126147096801536703266948),(1574,140754468831452),(1575,8117540273316076634245),(1576,761192459732680849),(1577,1835075),(1578,118761350340756),(1579,30238247649288),(1580,140752589668568),(1581,136904768757913),(1582,9445854497302611026145),(1583,1013428677173084308),(1584,72846340682231216505757705),(1585,770115),(1586,1139543212782297220),(1587,34088551858201),(1588,30238717452296),(1589,139102718148761),(1590,1053945678710276258),(1591,74357719601440902301950087),(1592,1139534415682830552),(1593,8560320698775277699221),(1594,123709555359892),(1595,122058542628887),(1596,9445818463007429755049),(1597,1085491220020134096),(1598,120960775782547),(1599,1153045214162190543),(1600,131957436063921),(1601,1044962122512498852),(1602,1153060607324987597),(1603,7584145475),(1604,1135039063399170237),(1605,1121531562649387177),(1606,77380144848956864620781744),(1607,846761402274291845),(1608,1117020816129425449),(1609,51682549637139),(1610,14496768150),(1611,9335137994716412084412),(1612,6912884758),(1613,1139534415280095428),(1614,1040432131183288470),(1615,51680737804310),(1616,1013422626436186257),(1617,131957436039345),(1618,3691298835),(1619,12148088985),(1620,1040435979809603750),(1621,7584145509),(1622,170161456337575601869779096912309474443270),(1623,262470492037476332793527459884),(1624,62129319632937),(1625,584377824689863841435209760933),(1626,71335183677961894706446504),(1627,88859848212345678522023942),(1628,1040457421293019305),(1629,563017031214538822),(1630,3579091732649788776471),(1631,1071984270166507591),(1632,12282405028),(1633,139104396083420),(1634,981897982155882520),(1635,51681207705622),(1636,51681207705625),(1637,104465886920857),(1638,7600914342913118437519),(1639,792726454291046533),(1640,972861642084778119),(1641,302091223419751159163177590828),(1642,563017029805056045),(1643,2150175605558518084890695901233196),(1644,563000534513369133),(1645,45083668135943),(1646,123705326993544),(1647,17614319710183555543598510614759227398),(1648,116010624778388),(1649,92919001415815),(1650,103365905170526),(1651,103365905195105),(1652,68727060881505),(1653,1008890439305035872),(1654,14832083004),(1655,123709152591893),(1656,68726724976693),(1657,114903663058969),(1658,8412706208290927378564),(1659,436900846270357521),(1660,140754200363161),(1661,20771378196846996932004104412875571244),(1662,563012082607030308),(1663,1153054010859307213),(1664,62127776063527),(1665,140750240579633),(1666,59928753053766),(1667,60480052191273),(1668,12752224305),(1669,8389509217),(1670,18777495625973433720823837405930176548),(1671,901211),(1672,60477300727830),(1673,32040039443471537401085996),(1674,8634089656273022886021),(1675,124809335308436),(1676,53332622811168),(1677,1121532109115932726),(1678,1121523865060425782),(1679,131956831281231),(1680,1121528263174127640),(1681,1116976830227726456),(1682,252559716987521837668862312452),(1683,74357719601440899416244374),(1684,9076870067985376010409),(1685,6494015113553259995281),(1686,1319590975911280644),(1687,2028404386586195586886435954900998),(1688,262460819745340580137078677510),(1689,62129789739056),(1690,7382769726),(1691,1008926177124515936),(1692,262470492037476332790507159556),(1693,6510207044),(1694,454892702778335252),(1695,1044931881915957381),(1696,130306893258900),(1697,32040076413534073967444034),(1698,67077793480783),(1699,671823),(1700,9335169517164017418388),(1701,13503521126143398363185),(1702,1031423832416788613),(1703,68727060881470),(1704,9076870067985173766183),(1705,74357719596934552553308294),(1707,454892702644117512),(1708,454892702644117529),(1709,7382818910),(1710,140753260421244),(1711,1071983720276615337),(1712,8389402686),(1713,12818817121),(1714,20771439051508284711458845205685714988),(1715,2292182188181463838263381710028846),(1716,129202616582276),(1717,26391030824977),(1718,13826056329),(1719,105007051874329),(1720,14610330274165867102252),(1721,2150158270771006118243477641109550),(1722,1058446528014901380),(1723,1058472918777258153),(1724,12281241623),(1725,463901001746030614),(1726,463901001746030617),(1727,100612898087006),(1728,62129789599789)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2677677,get4 s2677677 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2677677 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x80408a80230d35 0x9c41808ca503f6 0x1ba439a85c91a96 0x2ace3fd85790e1e) (w 0xdf411f86911065 0x353440f423f81b2 0xcbc6ba883313ce 0xdf41ba823f0d22)) (q (w 0x2d432280d906ca 0x3644b4423f8592 0x2c3e07e80b492d3 0x352e5878a1d0169) (w 0x15e468689c513cd 0x166c44449c58ff6 0xdfc19786611756 0x207c4e288330d22))) (q (q (w 0x184416182711486 0xbf418086ff0576 0x352c0838119023a 0x19e420d84e3161e) (w 0x1fec2bc89691096 0x1f9c05a864501b2 0x2d211fc90d047e 0x1124680490d8922)) (q (w 0x1a242668c4c92d3 0x50402c8d68938b 0x2c3e05a830713da 0x35d44bbc10112ed) (w 0x12ac40f890d161e 0xcbc419866313ce 0xd9431a83750d22 0x29f441d864501b2)))) (q (q (q (w 0x2f7c28a4635816a 0x351c24d8caf0e1e 0x11dc230861513d6 0x19143fd85790332) (w 0x9c06f84ab057a 0x46404286fe93d7 0x1ef40a08be1028a 0x9341fa890d13d6)) (q (w 0x22fc33082df01be 0xaf432280b50cc6 0x8fc3e98a7d1076 0x334211fc6350fce) (w 0x214437f863580f6 0x58c0b3814f006e 0x8d426380f708fa 0x8fc197890d016a))) (q (q (w 0x6fc18042359026 0x1bfe263847c847f 0x8d427682290eed 0x204e2558b528eef) (w 0x17643bb83470cda 0x1dde11a85830b12 0x3572486c0d91661 0x20cc486883b0d0e)) (q (w 0x1dde11a84df0eee 0x26cc486c6090a89 0x249441449eb8b76 0x2d46658d77037e) (w 0x18c45fd889694fb 0xc1c666805503d6 0x8ec1b2811f02ea 0xcda02ac0b507c2))))) (q (q (q (q (w 0x211a11dc6990dda 0x1a4c19785830b12 0x13b406c832f06f6 0x17641ab8229046a) (w 0x1b740898a78912f 0x9c0cc81930006 0x1fec2bc88bf05be 0xd6415e823509be)) (q (w 0x1dc1e24b0f86b6 0x13ec1d3817b1663 0x4a42bc8cd30b92 0x26e411a84df016a) (w 0x1b8437186c10e7a 0x20ec3228d0b0666 0x225c1bd88330d0e 0xd641ad8b0f065e))) (q (q (w 0x137c06c857906ae 0x225e3bb87d3046a 0x160c2c48beb16a5 0x2ca427b4589846a) (w 0x157421e8197103e 0x16244198ab30e6e 0x44c1d28417011e 0x6fc0e088cb1052)) (q (w 0x22c45ef82fd1076 0x212c469884f0cfa 0x1543f382bd112e 0x13b427587fb0b0a) (w 0x8d426f83e507c2 0x1563de87770fa6 0x8d426f836514f9 0xdf42c4869287c3)))) (q (q (q (w 0x8a411a84ed01b2 0x162441d42298bb2 0x8a611a82291ac6 0x119436e86a901c9) (w 0x19143308bbd049a 0x22fc16f883b004e 0xdd41be832f0d0e 0x15e41ab835906b6)) (q (w 0xaf405a812901b2 0x15942ff40b59066 0x20ec42186871052 0x20cc05a884b109e) (w 0x16141f087e70452 0x8d426f80d90b06 0x15602a87770fa6 0x1a6a05ac0850bf1))) (q (q (w 0x1a9c07240d9822a 0x73c4c942298d2a 0x9b413a8544839f 0xf8615d8b5c846b) (w 0x4d21f2c44509ed 0x1b822a2c065021e 0xecc24545798496 0x18522c1cb110d42)) (q (w 0x105c4ef449f893e 0x162627284870b0b 0x752163c31d058d 0x17e60ff820304ce) (w 0x7fa353c35714dd 0x190c33b4737809a 0x192433047778cda 0x1f4e2f188308f7b)))))) (q (q (q (q (q (w 0x8023f3c2470bd5 0x5ba0d2c1ff034a 0x91c11d47fb82a2 0x2c441d383d2903f) (w 0xb0c3704829870a 0x20ee07a8a909067 0x225e1a3868906fd 0x23de33588f706f1)) (q (w 0x185c3218b570615 0x29f60108b429327 0x2a4601080270405 0x2ace051807b00bd) (w 0x16062c0857f0c29 0x178a587c6cf0bf1 0xf4a5a1c40f082e 0x19ec20b8b5d8c96))) (q (q (w 0x9241014bbd8cfa 0x33361b2837897d7 0x66415e81930d89 0x17e051805e8d8b) (w 0x33463b388a50ed1 0x334e32683150cf5 0xa3410082710bcd 0x115400b80b28bcf)) (q (w 0x142c0ba844f08b6 0x1c2c20240b380aa 0x352e1d383ab1a1b 0x1b726a6c4050c29) (w 0x2ae26aac291051a 0x1b5c0ea4ab98662 0x1b5e1d383ab07a6 0x1cda6aec34d06f5)))) (q (q (q (w 0x2740b34737808e 0x12402181fe9ac7 0xc2239bc7370916 0x1a826b4c18d0316) (w 0x44c0694d758582 0x2f7c33a85489aef 0x19cc46b4d838392 0x19ce17f82fd0392)) (q (w 0x235e1d680690785 0x20643ef8b250f95 0x19c42dd8d4c9b0b 0x353630f85308ce3) (w 0x2ada6c3c55d0a61 0x16bc0dc4ab78226 0x361e28b8d869b13 0x1f343e7886d0faa))) (q (q (w 0x90602a824090db 0x21ca252c0550949 0x154474487380aa 0x1d1e02a874691d3) (w 0x243a13fc05504fd 0x1542db490f80aa 0xd0602a83408b6f 0x236a49cc0551271)) (q (w 0x1544de48db80aa 0x276602a89d8937b 0x28ea4f0c05513c1 0x15444f4a3b80aa) (w 0x281602a8a04913f 0x26aa531c05514c5 0x15400849ab80aa 0x289602a8a248023))))) (q (q (q (q (w 0x226a508c0551421 0x15454e489b80aa 0x5e02a8016953b 0x2df200dc0550035) (w 0x1545d14b7d80aa 0x280e02a8a029747 0x28225c3c055170d 0x15447d4a0980aa)) (q (w 0x306602a8c1891f7 0x304a603c055180d 0x1544404c1380aa 0x1e1e02a87869103) (w 0x31b268ac0551a29 0x1544944c6d80aa 0xe1c06586ac80ab 0x24a608c872a8d5b))) (q (q (w 0x96c04f8a9d18d9 0x59c1798151006a 0x1dae1a28b910ed6 0x2c4a57dc64915f5) (w 0x28ea6c5c7df068a 0x443a74d8d8d22 0x364609283069b1f 0x364e138826d14dd)) (q (w 0x22e219ac6990669 0x35042d94d95869a 0x1ce22d9c66d0812 0x59a6cbc0110036) (w 0x5c39f45b38b66 0xa5a6ccc0110036 0xaf466d42978566 0x363e00b8d8e99b7)))) (q (q (q (w 0x18c1e24d9b8036 0x367602183c480c7 0x367e439888106e9 0x3686008801b0e4d) (w 0x226c46e86510991 0x9cc14c89af1102 0x2202139c347112e 0x13261bf837906be)) (q (w 0xcf41a08881150d 0x2c7c65b48978992 0x2a1e2b08c82935f 0xbba641c3ad0915) (w 0x1ce265bc18d0312 0x1ce26d1c019001e 0x5440a782410132 0x368e6d1816702c6))) (q (q (w 0x149a641c1151905 0x6b45434da58b1a 0x369e05480be950f 0x3a607480f30e85) (w 0x36a614e82a90481 0x368e3c483411b45 0x58c04a81510481 0x9026d5c34102ce)) (q (w 0x19b26d6c36b06d2 0x9643374daf9a82 0x368600b8da084b3 0x17a26cbc0171b2d) (w 0x286c12045bf8b7e 0x189c4054db18682 0x9b40e94db3993a 0x36de6528ab71b6b))))))) (q (q (q (q (q (q (w 0x367a6dcc1dd1951 0x189c1844d9f82a2 0x36f66cf81629b77 0x27a6dfc375054a) (w 0x57c1ba84070562 0x101e6cf88731b7a 0x2062139c68904e5 0x84a6cfc7df114a)) (q (w 0x1a2444b4dbd80c2 0x75c0ee82089b83 0x47c6658375027a 0xa944394ccb86ca) (w 0x298a6e1c37906fe 0x370c1a5833d1102 0x9ca6e2c6891b87 0x7c3504dc79712))) (q (q (w 0x48c09287429b93 0x37362e186789b97 0x34a26e7c3ed078d 0x34a63188cb9138e) (w 0x368e0ec81df1b45 0x142a6e8c24d05bd 0x23ea6e9c685089e 0x246c1204dd58d22)) (q (w 0x170c2f2491b9b5a 0x36b41a08dae9baf 0x187c313831106d6 0x37661a68ccc9b5f) (w 0x376e0c68c9d0f35 0x35326d9c5651b65 0x35365e7856b0b46 0x20fc14bc691052d)))) (q (q (q (w 0xfb61f683be9bbb 0x26f26efcb8706f5 0x132626489d90532 0x37860928123100d) (w 0x159c6f1c8f90aad 0x24ce49983c29bcb 0x21d26f3c9c70aa5 0xa454b4de994ee)) (q (w 0x93c19a4deb8042 0x86a6f7c2751bdb 0x9041548df19ada 0x202c14289c70856) (w 0x189c183856710b2 0xaa6317830d059e 0x25226f9c5671229 0x4744034df58352))) (q (q (w 0x10742034df78232 0x154a203c3451092 0x115c3fa441d8b9a 0x13a43fa484988a2) (w 0x37ee2748dd29bf3 0x2b7a6fec3ef077d 0x1a145e74adf80fa 0x168c2b585329bff)) (q (w 0x380e2d782409c03 0x2f6a702c1190e71 0x1a2c3204bdb80fe 0x24dc4c64e078ade) (w 0x382626b8842926f 0x16d2705c1190e51 0x199a706c5330802 0x852519c85d1466))))) (q (q (q (q (w 0x375a707c1d90536 0x170c6924e119602 0x1902709c67900de 0x322a70ac56f0cfe) (w 0xa9c56f4c8b8c5a 0xb9e2c982e6854f 0x6a56fc1190e9d 0x1fd270bc4bd0996)) (q (w 0x385c6c74e1982a6 0x36a46f84d8f897a 0x36cc16788590856 0x1cb26d9c1dd193a) (w 0x19c09a4df18232 0x24a608e89289c2f 0x34e270dc5b9011d 0x7746f24e1d875a))) (q (q (w 0x388630c85349c3f 0x58a702c11d1c09 0x26a20b4cdbf02d2 0x18fa6dfc5bb0756) (w 0xcbc5504e238ada 0x389e26f88429c4b 0xc9644083710649 0xc421b8c42b1ad9)) (q (w 0x11542874e2986d6 0x387e3178e1e9c57 0x582716c5670c81 0x15b431d4e2f82a6) (w 0x6240c582149c63 0x38d669f81bc9c67 0x19026f2c62d1bc9 0xe9470d4e378ada)))) (q (q (q (w 0x1b2636481a29c37 0x38e634484df102d 0x1a5a70cce1902e1 0x10943fa4e3b8562) (w 0x38fe19781669c7b 0x189c167841d0481 0x10763188dad0622 0xc5411dc24b0475)) (q (w 0x390e22383c49c83 0x1432722c9c71811 0xecc4d44e47892a 0x38043d24e49821e) (w 0x21cc1bc4e018312 0x39365b980da9c97 0x121a362c1970d89 0x9ec44d4d839b06))) (q (q (w 0x142a728c3791c9f 0x2562729c4290842 0x39444ec405780ae 0x245431787e29ca3) (w 0x111c51c4e558c76 0x396603b88fc9caf 0x226a48ec1791239 0xa7c1558651157a)) (q (w 0x285a55ec37b153a 0x21cc1bd4a1782f2 0x1e5c60387529cb7 0x80c3688d549cbb) (w 0xcf454e4e5f8bf2 0x39861b28a1106fa 0x1d8617287610f1d 0x21ca731c34b0379)))))) (q (q (q (q (q (w 0x2b41204e658b56 0x14c46c485349ccf 0x22ac440821a9b13 0x220402a82149157) (w 0x145c46e81ad1bea 0xa2c0df81fc9cd3 0x293a0fec375060e 0x379c2ab4e6b823e)) (q (w 0x1e446d68ca89bcf 0x36b2736c2c903ba 0x21cc6ef47918f22 0x39c66e0880c9cdf) (w 0x31226b4c3651ad1 0x2de45c34c4989d2 0x172c1f3824096f3 0x193c32880db0b9a))) (q (q (w 0x39ce2d485ab0c3e 0x349a73ac5ab0481 0x2743fa4d278c62 0x39de0b1816702a6) (w 0x287a0bfc17f0481 0x168c30b8619196a 0x14ca50fc5690cfe 0x386a65acab504a2)) (q (w 0x15745fb4e1b837e 0x57e131815e97ef 0x98e30f86431c99 0x50a726cdad0e8d) (w 0x19447014e79823e 0x16bc6d6817e9c07 0x1354333417f8cda 0x187c55a44d58b5a)))) (q (q (q (w 0x1b1416f4e7b8cce 0x39fe02586ac9cfb 0x752032c065026d 0xfec42e4c2d985a) (w 0x19ac701866e9d03 0x3a043334e038682 0x38a60f18e289d03 0x154c2a881e712b1)) (q (w 0x9644a44e838baa 0x34545dd42598b5e 0x345604b840a9293 0x250a742c19305bd) (w 0x474691494381e6 0x38a63188e289a47 0xa1c6a94e878c46 0x8226a9c0b1015a))) (q (q (w 0x47c702420984f2 0x61e342818684f3 0x2d8a700c18f1c01 0x9242cf4b638c62) (w 0x21b632b886c8b3f 0x39ca6bbc2c51aed 0x32dc13f4e058ac6 0x352e1c48d4a996f)) (q (w 0x359a173c57b05cd 0x15847344d678af6 0x39c63cb8e709cd3 0x264a140c2811aa5) (w 0x146db49938c46 0x354e2b28db2800b 0x2ef236bc3ad0dad 0x7746d14bbd870a))))) (q (q (q (q (w 0x36be30c8dae9b47 0x14bc617800d1759 0x188c336862908f6 0x40c17984d305da) (w 0x30ac1d14bad86a6 0x11d420086410a52 0x1314333848f0c36 0x100634089a70c2e)) (q (w 0x35da3d4c7a910e1 0xd1c6e3487188ca 0x352e2bf8d4a985f 0x2ef21c2c3850dad) (w 0xd040bf46d7965a 0x2ef60c78dae82ff 0x249207ac0f50ed5 0x10842a8476b837e))) (q (q (w 0x10fc0388d389aef 0x19bc3288e749b5f 0x28ca6d9c3410cd6 0xc426dbc64f0976) (w 0x37e26e3c6170c46 0x93c2f24df989ce 0x39d60f3838e9ce7 0x36be1df8daf0785)) (q (w 0x5c22bcc69f0af1 0x65c1714e8982a6 0x2a9e1a98aa69d17 0x142a746c081027d) (w 0x37e42854e8f88a2 0x3a4e05881e89d23 0x19f274ac67f13f1 0x137c465820b1c36)))) (q (q (q (w 0x12ec27385088417 0x1864313830a8977 0x145c6598bf69d2f 0xc441ab867c9967) (w 0x155c04786270b72 0x232c24483a5020e 0x1e1a74cc4df0c62 0x176470085a3099a)) (q (w 0x187c33544cd8d0a 0x34a61428d288f0f 0x1ed256fc11d15bd 0xafc2cf4e9b92f2) (w 0x1d860cc87608b3f 0xb041714e9d89a6 0x3bc23489829d3f 0x18c418881e70e4e))) (q (q (w 0x43c244498397fe 0x3a8e34086389d43 0x2464284bb1689 0x2172752c4c50a1e) (w 0x188460a485d8c9e 0x3aa622885069d4f 0x245246cc0ef11b1 0x1a0c31d4eab8d06)) (q (w 0x37663418dd89d5b 0x18444238ea706a9 0x1a0c74e8e5c86ab 0x1d2a72ec97902f2) (w 0x1e409c81791cc2 0x39743c287c50d06 0x195c43789149cbb 0x134c1a68e509d3b)))))))) (q (q (q (q (q (q (q (w 0x365a728c4010f26 0x143c0048c8510ba 0x39443ef848f098a 0x3a742b1865710de) (w 0x39843a4485d9cba 0x1e0409c80751ca3 0x39740bc8e509cbb 0x1ebc34184010f6a)) (q (w 0x32d45604e5d8f02 0x16bc04a8e83174e 0x3ab2560c517045e 0x18b472e885d0abe) (w 0x2e9e2698c4c90bb 0x217642e8dd90ed1 0x1f02626c5cd0c09 0x2ac265ac77b12f2))) (q (q (w 0xd34335837b0ca2 0x32d40bc836509a6 0x162c1aa4ab18ef6 0x66424b878f05c6) (w 0xd3426984ed1046 0x259401c847c86ab 0x2b042a94cb58742 0x3784403874703ce)) (q (w 0x145c2698631196a 0x14a423a4ac191b2 0xc443368629196b 0x378440381e71b8e) (w 0x125c46c8ac112ee 0xd94269834d06aa 0x38e441e89130eba 0x1f5c2768ab10d0e)))) (q (q (q (w 0x1fac31887c10ef6 0x1d84411435590ba 0xdec14f889a9563 0x1fd26ecc34d1583) (w 0x193c748855b0842 0x19ac2d681e304fa 0xd344e28e0306f6 0x131431887a706ca)) (q (w 0x2ac428b88170d12 0x205c34484c50fd6 0x21743eb87c106aa 0xeec4c08c1086ab) (w 0x13ec42ec06f086e 0x137c4c0c1391a32 0x2ac64bc87b10f76 0x39763a6834d1409))) (q (q (w 0xd346d982a106f5 0x188c26f89509cc3 0x226c335827d03c6 0x9f61a6878706f6) (w 0x41c741c0790269 0x9f40c6818b0622 0x9f6269863106ca 0x5e413e87811ca1)) (q (w 0x9f43c48e5c84fb 0xc3213ecab102f2 0x13ea558c18d0316 0x23343df42218442) (w 0x1a1c4bc8e5189be 0x334c72f4e5d84fa 0xfc41cd4ea785ca 0x3ac65a98a971d5f))))) (q (q (q (q (w 0x397e72f82bf05c5 0x18a43368cb50aad 0x28c1888dc7118e 0x145c4bb872d03ce) (w 0xc4265ac9870c62 0xf841714eb38576 0x32d44108199117a 0xf8631887d50eb6)) (q (w 0x18a4188818b1ce9 0xe4c23e84750202 0x261c24b83e1152e 0x13b4083812f09a6) (w 0x18cc343863102f2 0x9f472e834d06ca 0x3ac21f0ce8306aa 0x65c0cc8b110e12))) (q (q (w 0x3a0c26f812f1d4e 0x40431489829ceb 0xf1c1c9847d08ea 0x13b40978445092e) (w 0x18cc3df836509a6 0xc5401185789307 0xb8c17085c30af3 0x21ec0238465109e)) (q (w 0x4d4244848d10ca 0x137c34387bf1306 0xf843d887bb0f5a 0xf8672e827d06aa) (w 0x1f9459385451ce9 0xf843ed87af0f8a 0x14ec32b827d1cba 0x162c3c7877084fb)))) (q (q (q (w 0xf863b2866f110e 0xb846d681e31d65 0x18c4197834b0682 0x39760f182409307) (w 0xd5c3b883110b5e 0x19442c5867b0f1e 0x19ac33786230c86 0x39d631887630eca)) (q (w 0x39d21f0c4d307c1 0xf843bc84df1026 0x1a621f0c7631306 0x252c3bb86ed04ea) (w 0x162c2c88cd3066e 0x6643c782e505c6 0x16bc72645918cae 0x1d040f38dc7108e))) (q (q (w 0x25dc3b18365130e 0x13b42c88771092e 0x260c26f87750eca 0x134c3b38763020e) (w 0x41c1f086870ef2 0x1da41aa86330ece 0x29e436e435584fa 0x21ec4278cd304ea)) (q (w 0xb8c1708193032e 0x137c1aa848910ca 0xe1c3b387650eea 0x65c2fc427d84fa) (w 0x1aec00586cd06ab 0x2ac472643e18d7a 0x4040b346cd8c62 0x2ac0ba47778126)))))) (q (q (q (q (q (w 0xf840be494b89d2 0x1fbc3da853b07c3 0x78c6e34e758f96 0x226e1bd866b1136) (w 0x371c0ea826502fd 0x2c40681bf0d9e 0xa540cb81990402 0x226c34388151cbe)) (q (w 0x3a6c0978e7509a6 0x41c085898306ca 0x15143c987ef1022 0x9f43e5853b0f6a) (w 0x397e13e87b51d06 0x19ac44d818b1b8d 0x6340c583109137 0xd94318889b1306))) (q (q (w 0xd3444d4983820e 0x1a24262810706ca 0x2b044a2489b9d06 0xd343c08689098a) (w 0x1eb44c1813506ca 0x397c34484c51136 0xde4727837e9137 0x260e344834d128b)) (q (w 0x1e243ef8e4f898a 0x156a44dc27d1136 0x33140f185d11ca6 0x1dc42d785ad0482) (w 0x162c328864f0f1e 0x1d9c50a87870cd6 0x1d8c34486310eca 0x1da41a6876f098a)))) (q (q (q (w 0x29ca13ec27d1136 0x376c154489b8ace 0x202a154c1dd0a76 0x33162b38e1f00b6) (w 0x85469f825d0379 0x9ee13d82409bb7 0x19aa70fc5b910f5 0x18c43d14e059c0a)) (q (w 0x40445c47a383ba 0x10fc2f14e5f898a 0x3a6e01b89609ceb 0x84a44dc6831135) (w 0x125c23c8033167a 0x18a41678881199e 0x29ac18481231bc2 0x774318889506ca))) (q (q (w 0x1e9c6e2889b0f4e 0x1a0c6f948959136 0x9f444a87eb1137 0x371c4958552912b) (w 0x16ac336861f0c86 0x259220ec631083a 0x17ea495c517035e 0xd5c2dc808f10b2)) (q (w 0x3a64305884f0cee 0x32022fdc63109be 0x85c285808f0be2 0x122c03084d7074a) (w 0x17c6309813510ca 0x202a640ca230f45 0x357a667c391071a 0x118c2514d299a52))))) (q (q (q (q (w 0x163c73a44a389c6 0x22622c7cd0f07a6 0x22660d08a190732 0x1a843ee85c30b1d) (w 0xb8417282c1033a 0x118c290870e9ceb 0x148620f848914f2 0xfdc1d14e9989be)) (q (w 0xb9419786969d4f 0x225c19282130322 0x18c458a813500c2 0xd940c14eb183ba) (w 0x370475887cb1d67 0x9f43188d6903ba 0x3ad63c48dc49d63 0x3ade3f287db1d31))) (q (q (w 0x2a5c1ae83950dad 0x39d42e1812f19a6 0x107c2c788cd197a 0x1bdc588844509be) (w 0x43c44c810b0016 0x3ad43ef8eb70daf 0x15843f487e11132 0x3ad63f287db0aca)) (q (w 0x16e4637cc6f0e71 0x1dfc080867901de 0x19bc1ab86170c86 0xcbc55e87870cd6) (w 0x1f943ed87e11cea 0x1fa43c484c50d12 0x1540c885f0957b 0xcbc19e82e105ca)))) (q (q (q (w 0x145c6fa8e5b0d12 0x1bc3a682b1157a 0x3ad4033841f00ea 0x4d43c484c50d12) (w 0x387c302433d8fd2 0xacc61e845b09ae 0x4d403a833d0e9a 0xcf626286891d6a)) (q (w 0x16e430b80ef18dd 0x1e1c3358e5f1172 0x39d4588832f0b1e 0x1f943ed87e11132) (w 0x17c63f4810f098a 0xd34701829906f5 0x145c6fa88730f12 0x1a2475a841f0be2))) (q (q (w 0x1fa419e8789098a 0x365c3278c36867b 0xcf41598dfb030e 0xcf675a8689098a) (w 0xb8417182750af1 0x21ec232884f008e 0x137c244848d10ca 0x15e63f287db026a)) (q (w 0x77c02fca2300bd 0x11d439c85170c36 0xe4c46c83a50fc2 0x2a5c24b83c50dae) (w 0x1f943ed8633088a 0x134c08387df1d6a 0x1d341a684d30eee 0x1f7c2bc8179025e))))))) (q (q (q (q (q (q (w 0x39822bcc7e9067a 0x134c2f8cba71cca 0x15e455ec6870daf 0x1f7c26f89810f12) (w 0x1f6c3e287e5067a 0xcf613e88951d62 0x122425086b30299 0x15e615f82e08943)) (q (w 0xd5c2ad86271951 0x21ec42783a50b72 0x1ace3188489091a 0x1aca44ac7631b81) (w 0x77444a876f09be 0x16e44f48486912b 0x225233ec67d109e 0xcf43b481dd162a))) (q (q (w 0x384c62b427d84fa 0x8441d68301156e 0x44443082f50fb6 0x16e465f8210867b) (w 0x44411f81111a22 0xcf43ea8565047f 0x21c425086ce867b 0xc5469281d308ca)) (q (w 0x22fc136806700de 0xaf45bd82ff18ae 0x128608882f50fb6 0x218634487851bb1) (w 0x14ec0f784a10679 0x21862628860867b 0x1224438c4651a49 0x21843e584df193e)))) (q (q (q (w 0x1d2c19e835706b6 0x315c033806f00ea 0x128408882f50fb6 0xcf629d827d03de) (w 0x327c430ce1b10f5 0x2d2c25048959212 0x260608882bd1106 0x315c4c08bd10f59)) (q (w 0xcf613e853b067a 0x21c24b9c0ef12e5 0x332464f848906b6 0x21c608882f50fb6) (w 0x225626f81111129 0x1d8c45f832f1289 0x9f434484c50ece 0x12ac4a24981867a))) (q (q (w 0x28143a2844709ee 0x22fc197876309be 0xcf43b389810ede 0x340413b4a0584fa) (w 0xd6c1378ad70b86 0x111419b86ed0d32 0x82a137c4df19a6 0x1232105c4df109e)) (q (w 0x45417f8277809a 0x1a1c1378778866f 0x220c45f824b140a 0x1dd432b89810ede) (w 0x9f419e8767057a 0x96612c8e7a84fb 0x2df400a8da9030d 0x155c23d85cb12b2))))) (q (q (q (q (w 0x1884328864f0aa6 0x159426286170c3e 0x10ac00b8958830f 0x1541ce85570aa6) (w 0x1884328864f08f6 0x1562b085170c2e 0x188c3218b7312a1 0xcf63218b570c3e)) (q (w 0x357c1d285b910f9 0x131402a45cb9972 0x1bb621f85e880ab 0x27c2288b671b41) (w 0x16bc2858167086a 0x11ea43ec4c5142a 0x2546310864f16fa 0xe2a3ffc1990ffd))) (q (q (w 0xe741f380170036 0x78c6d949818742 0x2b5e0ee85fa940b 0x2b5a502c18b1409) (w 0xe5470e4ad78aca 0x333a58ac3c7078a 0x4b46214b4b8246 0x105c5ac43838706)) (q (w 0x2d66246887b14f2 0x225a5bec05b060d 0x15261ec6311ad2 0x271433588b90b5e) (w 0x1f7c1a684d300ab 0xa545284c3d987a 0x11ec21f8b6898df 0x29e423084630e1e)))) (q (q (q (w 0x10bc2a84cb98912 0xe84294887d0852 0x2abc24b88b91302 0x193c23d889d0726) (w 0x2e9c33587870c42 0x18c461e834d09a6 0xd3426989448853 0x10a443ec7890f0f)) (q (w 0x2c3a214c27d01be 0x374c24b4aaf8016 0x188419e889d09ae 0x894443866b12a2) (w 0x10a41a684d3140a 0x89643e827d01be 0x134c33586211a91 0x4ac2558cb88853))) (q (q (w 0x37c466841f16a6 0x10a243ec4df165a 0x89427680df069a 0x36b4560422584fa) (w 0xd340b38d4110a2 0x7740b48a6a8853 0x17a4a8c793110f 0x1d441d2852903ce)) (q (w 0xf0c1d1838f1b96 0x100c01b884713fe 0x11f431086250726 0x1e4c24b8079113a) (w 0x25cc0b384d30c62 0x1ed4269834d102a 0x1f7c1a684d312a2 0x1a1c344827d01be)))))) (q (q (q (q (q (w 0x35046d6405f844a 0xcf46b48183108e 0x134c1a684df03ba 0x4c41e349518c62) (w 0x11f446684450726 0x137c3df80df092e 0x318c43e4c3d89a6 0x32d243ec4df01c6)) (q (w 0x3504083877f1b5a 0x11843ad88470912 0x125c44e8bbf0c42 0x1e94269834d09be) (w 0x37c4a88c3d10fa 0x122243ec6870d12 0x233444e812b08c2 0x21f43f480df092e))) (q (q (w 0x21f626f86870d12 0xfc44a8c7010735 0x4ac5b386951d32 0x23342228b53075a) (w 0x2cb407080e311fe 0x21f402f4c3d89be 0x267a02fc22504fa 0x89603c8a97092e)) (q (w 0x19243ec6291c51 0x43c5d44065821e 0x1e1406f8886933f 0x2582443c4d3069a) (w 0x1a244e2866b0852 0x1f2a214c4d3069a 0x221c3d68429044a 0x9f406f87d509a6)))) (q (q (q (w 0x221e02f87c50f0a 0x21ec2448275109d 0x37c21449c596b2 0x281419e4b598f0a) (w 0x137c1a684d30cd6 0x221c3438b590f96 0x17e13e805f0f8a 0x10d423d83930781)) (q (w 0x352434484c50a16 0x134230848d09ae 0x7bc6928cdb008a 0x44417f82f50fb6) (w 0xcf65bd835b057a 0xe0cc81930005 0x1d42443c68906f1 0x80c0a880731832))) (q (q (w 0x1b14269828b02c6 0x20443c98375038e 0x221c17a87db0f6a 0x21c461e89c480e7) (w 0xd3403984df066e 0xbfc1ab8359067a 0x1f6c08880df16f6 0x38407182bd05ea)) (q (w 0xd34344805480e7 0x134484405589a6 0x137c0888c9f10e2 0xdd414f8daa910f) (w 0x17c29d8072940b 0x9dc4384b5984fa 0x15213bc111193e 0x37ac443405581be))))) (q (q (q (q (w 0x1543e581ef0a76 0x7640c340558faa 0xd346d984cd0cd6 0x22543e584c50d0e) (w 0x1e1406f80550aca 0x61e3c28e4e80ab 0xd5c1a684d31409 0x137c48e8cc90e96)) (q (w 0x13363c2811101be 0x1eb426681870f95 0x9f402f8b5900aa 0x123c4cc886880ab) (w 0xe4c4ff405f8d02 0x1a0c3c98786830f 0x134c47b44cd80be 0x133426f8683069a))) (q (q (w 0x381466144cd81be 0x3a743c3c34d09a6 0x15434184cd0ac6 0x19fc3c3405584fa) (w 0x123c74a805e899b 0x1f6c15e800280bf 0x2a143ae400385ea 0x18e22480628f0f)) (q (w 0x138c438c4630911 0x1dbc3b18e4e910f 0x39fc2434a0580aa 0xe1c2718463138a) (w 0x8a61c3822896b3 0x17ac2f485971ae1 0x165e3878d55087e 0x2ea6114802705bd)))) (q (q (q (w 0x2a5c06580210451 0xeb423083930912 0x12ac619847708fa 0x37c222849716a6) (w 0x1bc265ac4df09da 0x32d43bc46f188ca 0x32d602a827d140a 0x41c3a28e291b55)) (q (w 0x11841c984891cae 0x134c44e847d0c52 0x125c26f80df0ec6 0x9f456b876509da) (w 0x31944234ad780aa 0x11f431082df065e 0x134c44e801f004e 0x13b424b80df0452))) (q (q (w 0xaf426f83370de2 0x281465a8ad70ed2 0x281602a876704fa 0x8a435684650911) (w 0x3196065822895af 0x19ac45c855f04c5 0x137c34184d3069a 0x9f406f805f0ede)) (q (w 0x234a131ca0500aa 0x98a45cc35b0382 0x281402f876f099a 0x17e02a827d01be) (w 0xd0447b426381ee 0x1a2426b8a4f1562 0x1244262863118e2 0x2aea13ec05f023e))))))))) (q (q (q (q (q (q (q (q (w 0x1d42502c63105a2 0x1840408201052a 0x6fc5028743027a 0x79c07481dd0f6a) (w 0x165a502c81514d6 0x31c6244846314f2 0x17c13e811f1409 0x30605180c084fb)) (q (w 0x1a2443480091301 0x29a42338bcd098a 0x98e02f82630922 0x28161fb8425002d) (w 0x138c33a86ed195d 0x19cc13686e28ddb 0x44c6528ab70de2 0xaf42ac86c508ca))) (q (q (w 0x29a644188bf0496 0x29a456cc11515b1 0x11a423d4a69857a 0x11241e387430726) (w 0x4f43a88061010a 0x1a7c3384bcd98a2 0xbf455b81c70902 0xd645a08b5b19a6)) (q (w 0x220c2ac819714d2 0x289c3784b41857a 0x8a44398db10162 0x7c04d80991a6e) (w 0x25cc0b1874302a6 0xe1c1978b4102ce 0xaf456c87931022 0x19ec2408670944f)))) (q (q (q (w 0xd643268b5b05fa 0xaf456c86c50d3e 0x7c60f886ec8ce3 0x19c46528ab70de2) (w 0x22fc16f80270326 0x1ed45138cb5918a 0x20440948387179a 0x3dc269841f057a)) (q (w 0x19444428a50944f 0x1e4c15888810ea2 0x19d473948858516 0xeb469246ed8dda) (w 0x2f363788c71091a 0xd5c1978d090dd9 0x84c1b9888498e3 0x7c2442c7931b86))) (q (q (w 0x134c44241f18326 0xb7c0c881f110f2 0x6fc00f8bcd18e2 0xbfc3a1835b06b2) (w 0x41c08c813b05fa 0xe1c29d841f144e 0x4ee15e88110252 0x1bb20f8c815192a)) (q (w 0xe1c20f8bcd103e 0xd6c17f88110252 0x1bb615e82fd06b2 0x1bc243cc01f0cae) (w 0xc37184650ce6 0x6143da88c50326 0xd6400f887905be 0x46417e874306b6))))) (q (q (q (q (w 0x14ec09d81f1020e 0x205407b82bd1022 0x1bb408982288277 0x1d420f8c1290cae) (w 0x27f40df83a51566 0xa40108a7d0786 0x4a41c38b4103e2 0x32d408e80411022)) (q (w 0x20440948387083e 0x4ec67187b5057a 0x1f2c40a87df01ee 0x9f402f853b04c6) (w 0xe3c1c58c9a8277 0x5c008801b07ce 0x143c004876d08aa 0x7c63428491098a))) (q (q (w 0x36ca131c05f0276 0x90213ec66b1d0e 0xdc04c847b10fa 0x34dc201847a8ce7) (w 0x156c42383b50c42 0x10745de85f30bde 0x9f4339874303ce 0x59c0b1815102a6)) (q (w 0x1e4c19780f7130e 0x162c3ff427d8c62 0x10765e78667101a 0x1f242f7c0df1511) (w 0x79c45946678ec2 0x18c406f80e905c2 0x351c39b8d388ce7 0xb04014839516b2)))) (q (q (q (w 0x23143e482e50c26 0x59a376c3870332 0x157455a825b1966 0x203428b85a317ee) (w 0x14ec13e86730dda 0xbd440885d90252 0x1e4c08f8d530f6a 0x2d8213ec4d300be)) (q (w 0x2ea445f46738dc6 0x16ac73746ed857a 0x16ae335866f0ca2 0x21e619787ff89a6) (w 0x168c5fb487d8f26 0xb7c4628191101a 0x1a1c6e187b510fa 0x1e4c13e87df057a))) (q (q (w 0x17a13ec13b04c6 0x4ec13e87cb03e2 0x21f61d18c9a84fb 0x1cb2442c2bd1189) (w 0x6fc6ed48b381d6 0x186c3148308930f 0x2a263078486944f 0x1ffa2f7c5ef0f65)) (q (w 0x1d43ae47ff8f4e 0x2d062498bd69567 0x124c5a0861b18d5 0x2d860df8a5696b3) (w 0x2a0c3cd4ba98612 0x16ac2c587810f2e 0x134c266834d1986 0x16ae3178d1a899b)))))) (q (q (q (q (q (w 0x13362668a1f1805 0x85469f8e630cd1 0x134c61b46699bb6 0x1c4c2388530977b) (w 0x193c4c047138b46 0x155a5e6cbcf1a9a 0x2a0c4074c3791ce 0x2a0e3e587b5101a)) (q (w 0x1072635c5a3174d 0x1eca20ec6670c42 0x162c23d8c718726 0x19ac3378cb38c42) (w 0x1d8406f841d065e 0x36cc1b18e60883b 0x32e622a8da0996b 0x131428780090eda))) (q (q (w 0x18444e68bca997f 0x131433388c50c42 0x32cc33546678332 0x37c333832f142a) (w 0x32d2333c4c50ec2 0x32ce26286670f2e 0x29dc61389191201 0x1f343d685730f9e)) (q (w 0x14dc1ed847a9233 0x336e3c98dc287b7 0x34da684c7930dad 0x2f3425fc4bf099e) (w 0x36a42e78240899f 0x168c30f86511bea 0x309c3b945cf8ad6 0x17c626285f09a37)))) (q (q (q (w 0x35265bd83571ab9 0x35366b486171779 0x6240c6834705d5 0x1314615887c9abb) (w 0x173e2e78bcc90fb 0x258a5e6c1c912c5 0x11d2615c1c90756 0x32141f380170716)) (q (w 0x36dc31080fb01d6 0x124451988690a1e 0x37c6ca4869898a 0x2ef26afc8210ec2) (w 0x12440044d718c9e 0x16bc3d28e4a9b2f 0x1fa26d4c34d142a 0x188c1754db19b82))) (q (q (w 0x22461a38891035a 0x21a26dbc61b08f5 0x1fd2434c4c51b2e 0x365c2878c851ae2) (w 0x32d26b8c4c50922 0x188443e4cb58f26 0xd3450a866b0b52 0x321428745a9898a)) (q (w 0x16a4519862110fa 0x188464d45a9898a 0x123c3338cbe90fb 0x32fe2478ea49467) (w 0x2f3c6e9c6171d45 0x21f25e7c4c50ad2 0x131450a866b0a52 0x376e1f3838e90fb))))) (q (q (q (q (w 0x25dc31084d5002e 0x13144c08c9b11b2 0x19ac43e8dd289ab 0x2c1a43ec48f098a) (w 0x231459083950a96 0x236628981990f2a 0x19a2583c44f18fd 0x15bc1598aab0c2e)) (q (w 0xeac4e58d828cd3 0xd6437049cb8392 0x360e39b869e98ff 0x215c42182f9109d) (w 0x37d626f8dd3924a 0x2312702c8d50f6a 0xaf43dc879b10f2 0x384e3c086d690f3))) (q (q (w 0x207e114881f1521 0x137c45c8cd30de2 0x2c5c70ec2bd15b2 0x384c0cc8559118a) (w 0x195c43c805f0252 0x203a43cc2bd05ae 0xb5c702887904fa 0x118c2e288d890f3)) (q (w 0x38164218c270c26 0x384e3c08a090f5d 0x664590858b174d 0x3acc3cd4e139c26) (w 0x384c36b818b0f12 0xf4c6ba88d89c27 0x38141f9839909c6 0x203c54187951442)))) (q (q (q (w 0x107425f827d081a 0x384c3f788110f6a 0xb5c2ec865710f2 0x10743cb86d6883b) (w 0x5bc2538174883b 0x12fe3c286d6894f 0x1076635841d0f52 0x2b6437883591cf9)) (q (w 0x2cbc36246d7857a 0x1bc436b82df15b2 0x90236bcb2d057a 0x17bc3b042a38546) (w 0xd3426f88f68bdf 0x3dc23d487989a6 0x23de378822891b3 0x26ca517c445145d))) (q (q (w 0x60a541c8b515ba 0x47c535418383c6 0x26cc305884295bb 0x22944ab8136965f) (w 0x229603c897901be 0x32a24abc7a900bd 0x38745344c6b83ce 0x1b5e26f86d719a6)) (q (w 0x2a0a579c28b15e5 0x1e126bacaa30dfa 0x15d473d4b899712 0x18cc29d8a4b0b16) (w 0x2a5654a83029c0b 0x2bcc33c4e13837e 0x9f440785bb1c0a 0x19bc33585af0c86))))))) (q (q (q (q (q (q (w 0xd3420e8879102a 0x2bce06f8bd08c87 0x18842f786431019 0x1ea45de858b0f96) (w 0x21e43da84d3174e 0x3f408f827e8bdf 0x211c3108af484ff 0x134c07b877f02ce)) (q (w 0x1b4c37c4643869a 0x9b40888a8303a2 0x270445a887b0766 0x211a369c5bb15a6) (w 0x59c3bf8a711276 0x1ee402f877f8206 0xd3432187650da6 0x1a1c26f87bf09a6))) (q (q (w 0x1b4e3db84ed0bde 0x13b443cc6870bdd 0x1ee03d813c9277 0x27060388399152d) (w 0x16ca538c93b0c85 0x1b458845b389a6 0x1b6036895a9507 0x2a9a4adc3b110e9)) (q (w 0x2c2c2934aa78206 0x30441cc819b1692 0x134c553419b98c6 0x20ac68f895a954f) (w 0x5e43ad8aa700be 0x2c824adc7790442 0x20ac0cc879507e6 0x1d6c553805f0faa)))) (q (q (q (w 0x1de43698d1902f2 0x23823cac93b14e2 0x2c842a086150b3e 0x1f5441581990a26) (w 0x4443f48b6500be 0x343c465848904ea 0x66c231864b1162 0x195c3bc895b0f2a)) (q (w 0x24ec59686d314e2 0xd34269877e8337 0x16ec52c8b9a8b3f 0xd342cf805f0ee6) (w 0x2b1c5a9477f89a6 0x66c5968c630cae 0x193434c87188f2b 0x19dc25a828d0522))) (q (q (w 0x10ec2e084f70bd2 0x2cb436986570f2a 0x30f42c8443b8336 0x17c53d84d3069a) (w 0x167c6878b2d18c6 0x24ec538819b0efe 0xfc45b344b58da6 0x12d421d844309ee)) (q (w 0x1b4c538819b0efe 0x7146ba419b9276 0x35f44f58d0f15aa 0x17c3e6881b0b76) (w 0x1dc4269834d0b3e 0x318c0cd881d1042 0x137c369893b14e2 0x10ee07b8c328337))))) (q (q (q (q (w 0x1e3a221c6131189 0x233225ac58b01be 0x1a1c728459189be 0x21ea369c4ed0bde) (w 0x9d42e4477f85f2 0x3d43ea47958cee 0x2c9a07ac1290dae 0x25c04a80f50e8e)) (q (w 0x17a07ac0f702ce 0xd3407a8779114a 0x111c421875b1056 0x22c41ab84ab088a) (w 0x108c2318489020e 0x13ec27c8b2d0442 0x13b42f786d31276 0x3d626f865718c6))) (q (q (w 0x3d607a84df1a31 0x1c9c05481e50511 0x1e044a18dab153a 0x7961a6816302a2) (w 0x284149806b0171 0x101435286dd0d3e 0xd6430a86f30a2a 0x5fa050c6f1057a)) (q (w 0x2843d789930306 0x41c4b981e50e92 0x192c458848906ae 0x4a41c3851908c6) (w 0x111420f87bb0f02 0x24426f8b2f0f72 0x1efc5a984ab02ce 0x3dc27685ef0d0e)))) (q (q (q (w 0x2465d687ad069a 0x2861a68aa1109d 0x184050888f0911 0xfc42f58a970516) (w 0xeb40488ac707ea 0x2b5461985b90b86 0x1114255834d01ee 0x137c3df8b53083e)) (q (w 0x17bc32b87bb0d0e 0x4a41c3819b09da 0x4f405e875a8123 0xe843fc83751cae) (w 0x213c23d83570726 0x2fca050c7a508c2 0xb439685af0b5a 0x264c09e897f0cda))) (q (q (w 0x20ac08385170c62 0x2c9c05088430912 0x2eb40b387d50dae 0x195c269834d01ee) (w 0x2cb43438129070e 0x17e41488cae805b 0x1c454b802b0406 0x2cbc232884f0d42)) (q (w 0x28638586d507a6 0x1c434d86bf02f5 0xfc446b8a9713fe 0xe1c2318465158e) (w 0x1c414882008173 0x5ea05ec00b0db2 0xd6405e86bd122e 0x2f61c386f105f2)))))) (q (q (q (q (q (w 0x1bd41ae831d0c29 0x5ec35e86bb0de6 0x145c2ba417f8252 0x162c0c885370a72) (w 0x28e42f582030726 0x2e620c1c29500ee 0xfc454b81e580c2 0x12240838387158e)) (q (w 0x111427b841f0172 0x88632b8129165a 0x343c13a80bd02fd 0x60c110864b1162) (w 0x2e42438489075a 0x111427b841f165e 0x18cc32b8b2d005a 0x4a407a819b0a32))) (q (q (w 0x13b42f786870122 0x1aec0bd402d89be 0x1a5438040918dbe 0x118460a83c2817b) (w 0x302a0bfc8430756 0x2b443f4822188c2 0x5fc415805f16ca 0x1de426f807909a6)) (q (w 0x18cc01684970f7e 0x5fe27685ef0d0e 0x2d9456882210f5d 0x137c5e187b900be) (w 0x40c02f42218eca 0x2e45b484748527 0x2e6255844508c2 0x11f42a88529108d)))) (q (q (q (w 0x40c2dc861b0c42 0x145c02f8ad515a2 0x312a211c773069a 0xa4c2ba89770206) (w 0x2d9c112839308ea 0x2e424383a50846 0x13dc255841f165e 0x11143438657165a)) (q (w 0x18cc24b85ef0442 0x66c0bf84df09da 0x1232016c02d01ea 0x210c1d5860f135e) (w 0x3d60da85368173 0xdf20bfc79b1b85 0x5fc2b2820b06ae 0xb415986871ba6))) (q (q (w 0x66e21e83d282ff 0x88634382b31175 0x3ec4594225805a 0x108e11286428527) (w 0x118c36882050e1d 0x2cb442180b90c16 0x14e600f89c48a53 0x31e2352cdeb0451)) (q (w 0x2d439646bb8d0e 0xd340b48ce312e6 0x1b4e70084d301ee 0x22fc441824b04dd) (w 0x195c59686d30d4a 0x108c0bf86f10252 0x5fe15e8337005a 0x5a44b980b50e9d))))) (q (q (q (q (w 0x30fc5c48ce309a6 0x108c0bf80f7069a 0x10f461940b5805a 0x172c41583ab0a52) (w 0x7bc3f484d301ee 0x108c0948387005a 0x23a0b4c225016a 0x332c3f185611b46)) (q (w 0xeac1a68ad50b72 0x12ac07b8c33074a 0x108c0b4844509ee 0x7205ac02d016a) (w 0x540c4818b1a56 0x3620b4c019001e 0x15f43e940d98226 0x941cd417f8af6))) (q (q (w 0x2d2112c3c5077e 0x38435040b589be 0xa45c1426f81c6 0x1bc3678c570dd2) (w 0xeac1d38d2503a6 0x108e02682f50fb6 0x2af22e5cbad0ecd 0x1dfc45a46d38ec6)) (q (w 0x1b4c3bc89eb0b76 0x137c16b805f0ee6 0x172e05a85cb016a 0x108a203c103080d) (w 0x1234244826d08c6 0x33245968c9f0de2 0x172c088802d03de 0x35fc3bc442389be)))) (q (q (q (w 0xc1c08388568b97 0x3c43b9874103b6 0x33447368791060a 0xb426f87630ece) (w 0xc1605a84230ed2 0x17c3b98a090b95 0x1d8c26f830505ae 0xc1621180b50ed2)) (q (w 0x172e307847f0a85 0x108c01681ef0a51 0x2442294cd1918c6 0x36cc1b188a910ba) (w 0x1e6c3fb88270d0e 0x346421187e3005a 0xc1427c84ab09f6 0x1b4e29480b500be))) (q (q (w 0x14a436988cd1055 0x2eb426f80b500be 0x8c01285268a53 0x1ce41538c6c804b) (w 0x134c3bb89730562 0xb43c4834d0e9a 0xc1429481790846 0x22bc71d875a854f)) (q (w 0x14a40bc802d069a 0xa9c6bf82a7060a 0x1d541a68e3a8847 0xb402f84df0846) (w 0xc142948179016a 0xb615388a7054e 0xcf205ac05f0ee5 0xa9e06f80e301c2)))))))) (q (q (q (q (q (q (q (w 0xc161fd83f70a61 0xcf62ec8e011411 0x1d943b886670ecd 0x1072211c68703e2) (w 0x1f3220ec6870be2 0x1f143e7852995c6 0x1a143d446d38f5a 0x1e24571879a8daf)) (q (w 0x107620e87810f2e 0xd2c1ed8dfb1301 0x193c30f83db942a 0x13142d18bcb0c42) (w 0x1bce43c8685083a 0x193c30f868507b5 0xf6e2d18bcb0c42 0x1a1450a83470de5))) (q (q (w 0x107643c841d0b46 0x108a379c3ab123d 0x3752211c4c507b6 0x2e1c48c477f8f02) (w 0x19ac3288cb30f0a 0x1a142628633069a 0x107443c84230efe 0x107426283da883b)) (q (w 0xf6e43c86d710f2 0x152408381bf060d 0x1f7c20ec3651352 0xeac3da87cb1396) (w 0x1d0a211c02d0b76 0x4140788dcb183a 0x273c3ef8d9f06ca 0x2cbc2dd84d70846)))) (q (q (q (w 0xb41d587b50cae 0xf6c016880f102a 0x1efc65587b68847 0x1dfe26b8b2e8ca3) (w 0x2b6c12c47918a12 0x30942858511086a 0x96659785bb09ae 0x1ee43df86890ca2)) (q (w 0x131431983db0aea 0x32ac3b846518846 0x1f523e9c8690ef2 0x135c285485d9abe) (w 0x240421a885d165e 0x1f4e26283ab0fa6 0x37c03984290fc5 0x206c4348761016a))) (q (q (w 0x18cc3e9879b0f9e 0x194421184c507b6 0xe4c2308c9a8853 0x10d426b83bf1086) (w 0x1314248850f0a12 0x9643bc47618756 0x362212cc4c50ec2 0x14440e583d31b92)) (q (w 0x107c61285490afe 0x2cac480839307d6 0x343c47983ab0de6 0x72e12c8da90b76) (w 0x143c64284bb1b31 0x9662628d970922 0x2d4319807317a1 0x285412f8e7a80e7))))) (q (q (q (q (w 0x366427f85ad0816 0x13a427384d51302 0x37643aa425f898a 0x1e6c28584350306) (w 0x13141b2825f1056 0x1f3c12c80730fc6 0xf6c2ba84290396 0x1a2432884230c66)) (q (w 0x108c34487a90846 0x72e344886880e7 0x97e016868719b5 0xb440a8cab1019) (w 0x108e039825f07b7 0x7c434387630be1 0x108c0e581f18846 0x1de42dd8d1a8397))) (q (q (w 0x72e0f881cb0ee2 0x7c601686871a11 0x1e22211c2b31a91 0x108e21185f11a9a) (w 0x17c4214cd5d0f09 0x1f12211c0730846 0x108c0e544bb9b82 0x215a0f8c68703e2)) (q (w 0x4445bd8c270cea 0x370465587e88847 0x13fe65587a489ab 0x108e27f842309a9) (w 0x13fc1398cab0fa9 0x1f82139c3db0846 0x16ec1d58e71166e 0x1cc01682731042)))) (q (q (q (w 0x32620e5c1f10396 0x1bc5b541f1957e 0x43c1d9848c84e7 0xf6e2328c928767) (w 0x108e1d58b2b188d 0x37fa26acc871001 0x176470084c50b9e 0x173e1cd83c289ff)) (q (w 0x17c64d482f90a91 0x370c34388150b76 0x35e42a446518f26 0x20542dd841c8fa7) (w 0xcf601683ab067a 0x16ec33c86091849 0x19446e18687102a 0x1e4c1d5833d0fbe))) (q (q (w 0xcf60e58073005a 0x1d8227fc68709fd 0x1d8c6e246518d12 0xcf6039833d0ca2) (w 0x133a328c6891121 0x1a1c15986bb191a 0x26fa267c56b0b46 0x17c443d853f08fe)) (q (w 0x2dec15e82ff0b76 0x1f4c64c46bb8222 0x16ec6bf85cb0756 0x133c40a86bb0fbe) (w 0x6fc6de44cf805a 0x37c1d5896318ae 0xd1c6c28881187e 0x133c3e581ad11ba)))))) (q (q (q (q (q (w 0x133e01687930cae 0x1aee42b86751351 0x1d861d5811116f6 0xf123e9c7a51b61) (w 0x1ba4005843f00de 0x19e413681d10d9e 0x30942a486090afe 0x16ec20f8e491a1e)) (q (w 0x2cac26a87610fa6 0x133c27f81ef0756 0x135633a848c83a3 0x13fe08886bb0421) (w 0x13fc21486510975 0x74426784c50756 0x72e03981cb067a 0xb4407868904b1))) (q (q (w 0x12820e8c1cb0ee6 0x4a40f78633054e 0x9646e087e284b3 0x30bc3e742598f36) (w 0xb4407807304b2 0x2bda039c1d10396 0x1dba0e5c5b30c42 0x17bc343802d0c86)) (q (w 0xe4635874283a3 0x36146cf82c906ca 0x367c07882d70fbe 0x4a42cf805484b3) (w 0x1cc2f7868703a2 0xa9e1af895483a3 0x1dbc12f8ca70275 0x4ee0e8802d00e6)))) (q (q (q (w 0x4ec0948bad00a9 0x25bc2a9413b80e6 0xb413141d18aa2 0x1b5c12fc13b00e6) (w 0x9c40ea42638276 0xd4c26281ca83ab 0x40c131825f0276 0xb413e413b84be)) (q (w 0x2f0433641cb80e6 0x27ec17986230c52 0x14bc178425f868e 0x1884314866d04c7) (w 0x97c24b847708fa 0x4ec31984d3068e 0x2f4412c425f8396 0x97c06f80fd0ede))) (q (q (w 0x72c3da80730cae 0x39a413e4259805a 0xb43c9813b00e6 0x1ea40e5402d84b2) (w 0x1f02016c02d0d12 0x20b2039c02d16b2 0xb441187c115c6 0x38e4597413b99f2)) (q (w 0x1a0c343882d107a 0x4ee016813b0397 0x96601687a71411 0x137c12c8b2f1079) (w 0x33e440b882d0fd6 0x4ee01681cb0276 0x1ee426f8b2f0f7d 0x19fc26642598f6a))))) (q (q (q (q (w 0x97e09d85710ae6 0x97c4078ae31019 0x124c44586d300e6 0x4ec2b985710cfe) (w 0x1f7c26687c480e7 0x1cc33f84931116 0x1ce09d85730ae2 0x1ed43e084cd04b1)) (q (w 0x1de209dc02d0396 0x1dbc26f8b2f099a 0x9660168c2b0ef6 0x133406f84d31b29) (w 0x20b4407877317a2 0x1cc09d802d04b2 0x1eb209dc02d0396 0x4ec3e787671856))) (q (q (w 0xd343ff407380e6 0x137c597883d0277 0x137c5974259805a 0x29cc13ec7e904bf) (w 0x72c12c84cd0ae2 0x32d212cc073005a 0x18bc31d857109a6 0x72c12c88170fbe)) (q (w 0x395212cc073005a 0x20b440784cd0ae2 0x1cc01681cb04b2 0x18ec25f857084b3) (w 0x9643eb87c50c5e 0x1ce01681cb00e6 0x9664118cab1079 0xb43e08a330f6d)))) (q (q (q (w 0x199c411433d8d0a 0x32fa1a9c685005a 0xcf41a986850cce 0xb412c433d80e6) (w 0x966039833d0802 0xb412c84011059 0x123c2d4425980e6 0x9643eb833d8d02)) (q (w 0x72c3d4802d00e6 0xb409d4073805a 0x72e321805e8277 0x4ee039813b0f52) (w 0x72e039859f0395 0x255a09dc13b0d0e 0x18b433f85631312 0xd4e03c8c6884b3))) (q (q (w 0x5140a080811be1 0x2f4a149cbdd0526 0x72a1afc14517c2 0x4ee039813b04b2) (w 0x72e32683590cf5 0x2c5a12cc9bd06ed 0x5fa25dc81d0332 0x150a0bfc831088a)) (q (w 0x142a25fc57f0afa 0x70455644cd8d22 0x139c25c8506899f 0x15ce2748ea88a5f) (w 0x2a222bfc3f30b39 0xbfa2cfcbb70822 0x38407184cf153e 0x1740f445a9857a))))))) (q (q (q (q (q (w 0x284a02ec5530aa2 0x2e1a0f4c6170c3a 0x28fc4f08a630672 0xf141d38b148673) (w 0x18861458a468bdf 0x190e3448d710ef5 0xde2328c8971449 0x2c941a381b31b5a)) (q (w 0x19b63448bbc8ccf 0x188c30b8a010681 0x18843ae467f8d12 0x20f46d68ac106f6) (w 0x21f464b85af105a 0xb4262867f0cde 0x19b4344866700be 0x194402f80728ccf))) (q (q (w 0x1ce34488970cce 0x1cc01684010f4d 0x22f4133820280e7 0x3972328c19900f2) (w 0x199e28b855b0316 0x2f14094802d0c85 0x1634697407380e6 0x67c29146438b2a)) (q (w 0x26042618474833f 0x19be1998e848cdb 0x259233fc8f715ad 0x1222342c1b71462) (w 0x1b7424e8515171a 0x72c2e0827505ce 0x19144ef884b1366 0x120417e46898b2a)))) (q (q (q (w 0x145437082c315f6 0x1c3c3858dcd1a9e 0x1a24272849b195e 0x1a262ca83f50c8a) (w 0x60a369c4e51a85 0x157c29a46d78892 0x1f4e1678b868ec3 0x1ffe324864705cd)) (q (w 0x222a42ec9bd06f1 0x157c1d148698d1a 0x59c3a784031446 0x3dc627847d027e) (w 0x189430d832f098e 0xacc719487988d2 0x62c72289b690fb 0x546f1488f846e))) (q (q (w 0x11d2448c18f0316 0x126c2434897898e 0xfc41f648a588c6 0x229e4ee878487db) (w 0x22a623e84ab0cc9 0x22be0c781890a65 0x22a2459c2f910ad 0xe8a454c3930a3e)) (q (w 0x168c29b48b598aa 0x222246ec18f0312 0x18472148f7882a 0x64628813d003a) (w 0x2152488c015001e 0x4fc23e80610726 0x244209fc491098e 0x1c9a42ac7630756))))) (w 0x4fc3c988551396 0x54007801901ee 0x13f8ec6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150079035656319750811386629996548),(2,1324114369231257619),(4,1153045214430691535),(5,1769950938648330244),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,59380405968901),(22,2072697),(29,118760477499525),(42,1139537711398584345),(43,13826056335),(44,118758464233607),(46,609138438975003871658447847592),(47,139103724535960),(49,62127104729095),(50,22542136057863),(54,238713322386694149),(57,16980385975),(61,689133216293068935),(70,92369178460297),(71,1071984270166769830),(72,262470492037476332791513939984),(80,153825244086834827106252432785221378973702),(89,5192893613644031880426393366282390),(90,1139509671972618264),(92,1324114921604431912),(94,1463706163987136516),(96,936828446482432135),(108,1787965339640979460),(109,9187550532977523703905),(115,2435204416456364179460),(116,1008890439170834528),(122,8707894651363544899717),(157,16980410536),(159,6014314164601959653400),(163,30225949706249592599789572),(175,1067456477390913684),(180,792726454089752592),(181,1004423673317326988),(187,936845491127328910),(191,16107004001),(192,8781695141208258961583),(193,614090803484090946724596883473),(194,972870438513442949),(195,108309478973457),(205,123314344747334449559617602),(207,486444291670253573),(209,10773348923201055662084),(210,88255274414892394825711620),(220,810742502202318980),(221,1026915284316102788),(222,1026919682631049348),(229,6308716599),(230,56628540252207),(231,6912663559),(232,9076870068535266394318),(233,10847144907794660253702),(234,10847185470978571689990),(242,10268885001),(244,135802438254779),(245,1035923583082487942),(246,1035927981531652230),(248,56629010030614),(252,8560320698774741164228),(254,57430913231707798522593288),(258,67077122302031),(260,126455716831369),(261,1044962113653030967),(264,38487068172313),(268,67076786372627),(272,16980517033),(274,1459221260218761286),(276,108097937136992260),(278,1806001728584532012),(282,56631426015279),(285,4575269945379467411493),(287,1044962111304163353),(288,102266259734690),(300,1153025970024071330),(303,7584145505),(305,71637304308265030409142420),(311,15089733919008555704326),(313,55530035027973),(315,3763559159640975679492),(316,84122774044726),(317,860289795288826018),(318,1080963973040054326),(319,1107986125795115161),(320,1108012517094187151),(327,831924723608170158329017245737),(329,1080982668093562992),(331,132506252140713),(337,8892168410377017901201),(339,1126003273486491802),(340,1121523313090568342),(355,14905252968024146075666),(362,16711999713),(371,309519165997544756919495245870),(372,71939646596776409890603142),(385,51680737804313),(386,1044961022799651021),(387,104465886920854),(391,61029539692607),(397,4612172457768168833068),(402,77682560532580239504883874),(403,138555311210687),(404,1108009767241474203),(406,1022421581635739802),(410,3910984495093021786156),(411,51680737902599),(412,140753663074466),(414,139104932888801),(415,118761349750877),(416,139100905914530),(425,30239321489433),(426,727939572700690847966047551493),(431,65289263033043876968546344),(438,6308978758),(440,16040648841),(448,80273342496835),(449,4496498709),(450,32039854976033548816203815),(451,548888),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(461,1459221259950268420),(465,125358017388676),(473,56631157268487),(475,136905708339353),(489,15053020595190753755202),(491,923326993851793540),(493,6308438035),(494,932334193106534532),(496,138851157778465059468564646103657614475270),(497,986377388634980484),(498,62128917299292),(499,119860593524899),(502,6241755206),(512,16980582625),(514,222108194734179),(515,12148088994),(524,495447641426616390),(526,100612696760390),(527,925775),(529,255045269210582329145449037828),(532,16979877940),(541,990876036969922630),(545,454909196123938857),(550,2271892347914856037619194541916176),(558,20771337619641134942900394858547036164),(566,563012082741321776),(591,441403896880578610),(592,3763383518155996602388),(593,6174760986),(594,9445746394416664862917),(595,120409275154574),(602,1067435032081506345),(605,125351506649129),(607,7181492294),(612,140749770662050),(614,1085491220154384592),(615,2150098843603716459575852614696964),(618,61027593478166),(638,53331481591816),(639,56629546901529),(642,262472003194750851076975542276),(650,218259904036963),(654,37782953708079925550268453),(656,34156065568772144450682884),(658,55531914207237),(660,8412526002173022470185),(662,103912238358629),(663,123709756735696),(668,4907338382846408015894),(674,22541666254855),(677,55531914371117),(679,563000534983155732),(682,68726255394893),(684,454893802491289620),(697,1013430876934627473),(700,32989308690452),(703,13429734148748914237484),(704,7181320242),(705,123616465454206472287305732),(706,68725785616455),(707,262474118076930293647676858374),(708,8389279823),(711,123314603060307074084356162),(712,7584096288),(715,980482667179540401472563265577),(718,13429734148748914294828),(719,56630285295686),(720,307042076661112988414421516332),(724,65965089389670053909351535265074847765),(725,136905774383158),(729,9335178533160573436052),(730,1135039063399170220),(731,633901471333153050184327233708),(734,62129319985231),(735,508963388110798895),(740,13503521126143398363182),(741,60480052518995),(743,11953940561512666038276),(745,131957436235982),(746,131957436039342),(747,131407076245678),(750,68726725271643),(755,4169450593401734242312),(759,262473817026220145188276338692),(760,495452588557721655),(764,88859811120683203371794438),(765,1044962119425245281),(768,17614096554156082120614521895129235460),(784,97314363203601),(794,972861642084851847),(796,1153058410315186401),(801,20771479616315401206964439781539463174),(808,454892702577008665),(810,138555311210682),(812,563009333827764284),(819,609138438938101360918879723692),(820,633901773859769367617611309222),(822,69219305189674169667272909),(823,562979093835259945),(824,18777495623487880944311470927076540420),(825,277332120402588641210264829996),(830,9076838540034976759870),(831,423351560521695236),(834,1044961019779252357),(836,309519165997616826609973084215),(842,1751936540138848260),(843,12617965744),(844,1751958533056086060),(845,1787965337157812228),(846,140750106255527),(847,1823994134176776196),(848,1842008532686258180),(849,99516138307731),(850,4169401023017762570246),(851,12818817134),(852,3252501),(854,1992356458997481521156),(856,3350807),(857,1040432130377367574),(859,3318043),(860,3350811),(861,56629546967062),(864,3318049),(865,3350817),(866,2150098843603716500108249126813702),(867,3219749),(868,262473513614020486333089488900),(870,127005875339414),(872,3252519),(873,32040076422542923294933058),(875,74962256284679070644772881),(876,1769972931565568044),(877,14646976032994075500562),(878,1783483730447679532),(879,14352044320389790793794),(880,1819512527466643500),(881,1842030525603495980),(882,745542),(883,563003286044237904),(884,14499618272979467206722),(885,14794766178158820032578),(886,2213857015963320467462),(887,224307217989731),(888,6308683795),(889,56629412569113),(890,3187007),(894,3350847),(895,123709555245204),(897,3219781),(898,3252549),(899,3318085),(901,14942340130748496445506),(902,138554573168781),(903,14610298737421724516418),(904,548919),(905,76473745654669071571763417),(906,3219805),(909,3318109),(911,262463237744553761983627837444),(912,136904768684215),(914,80273342496875),(915,756685010740740136),(916,1026900988382969956),(917,1134987379439861884),(918,1080944183911415920),(923,45082728497159),(924,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(929,1008886589873487968),(931,1040435979809554582),(935,810728206269186100),(940,100613703393377),(944,9187519006130528878756),(949,11208024158),(950,1153060609002791128),(955,120958896709765),(959,14966202471),(961,68726255132717),(963,74958714018894317625835545),(965,105015575674934),(967,486444288650321940),(968,9445746396616224284775),(970,110621214004751794283593791),(972,56631358840857),(974,34088820334630),(976,1031448572636463213),(977,8560329705972250779782),(980,17181941941),(985,486444289657053225),(990,68726724984891),(996,454900949786730537),(1001,1085468127524167842),(1005,1491011),(1006,2150098844208105591415719610859524),(1011,508966136889974829),(1016,2150098844208105591415721020260358),(1018,1117012568181407864),(1020,7268841412844082880644),(1021,104466155225230),(1022,9150409303414520447096),(1023,37783470270965980770877486),(1025,8560329705973257527462),(1027,1116972980930379896),(1029,8560329705973257527465),(1033,14831984737),(1039,20605184021130399021559869065257959430),(1044,32039854976033546869858308),(1049,14905446623357811671084),(1051,283753167957860360),(1053,1026941673467609241),(1057,6912983122),(1058,53331817521222),(1059,139105000063164),(1060,9150598490336890331256),(1061,8389378110),(1062,95118830026900),(1063,6308913214),(1064,108313439240333),(1065,12148162713),(1067,6912983062),(1068,1071984270166614182),(1069,67077793439806),(1070,140750240465058),(1071,17593863946257),(1072,8560329633396966088726),(1073,1013432525396541492),(1074,6308651030),(1075,138003475005588),(1076,136905372663991),(1077,34088551882774),(1078,76471790025011701868167220),(1079,141303955292256),(1080,6308978710),(1081,12819202210),(1082,60480052568134),(1083,843867),(1084,41376907162562257538015971407376654388),(1085,7382745110),(1086,132506721788067),(1087,135802303979668),(1088,102266461036706),(1089,30240126828564),(1090,454896551404675113),(1091,745494),(1092,262470492037476332793191841836),(1093,140754200232119),(1094,12617949331),(1095,9187559539626887897185),(1096,135255501365411),(1097,2535581007852477025574502607208514),(1098,1044962113652973593),(1099,123709555359940),(1100,55528894136325),(1101,139104932913321),(1102,139102718148756),(1103,105015844151461),(1104,62128782958640),(1105,8781695141206178586793),(1106,6241869894),(1107,801730904565424180),(1108,65287455058441276850929701),(1109,1044937379474096264),(1110,508963389251592217),(1111,129757943210147),(1112,6510305342),(1113,463922442893975591),(1114,8412688190593010139268),(1115,8560329678483520290951),(1116,30240126918697),(1117,17181941936),(1118,454892702174330888),(1119,32989040254996),(1120,8389361724),(1121,12617900199),(1122,454896551270432809),(1123,1008915730689867918),(1124,98410317651988),(1125,6510231622),(1126,62128917299232),(1127,2271904730338006202848682145497134),(1128,121502545199184),(1129,34088551882790),(1130,463926290647785513),(1131,4563738631),(1132,120960373522585),(1133,76171182117838041390874820),(1134,1139543212245418147),(1135,6912983102),(1136,454892702644117542),(1137,563003286044147789),(1138,1157562003633340440),(1139,91812912316438),(1140,76171182117838041390874757),(1141,563012082606932016),(1142,32989040255012),(1143,563012082606768164),(1144,103912238432364),(1145,548905),(1146,8855121781692070961176),(1147,2150170653798176453410861072367660),(1148,74357498236005667568926854),(1149,140753663090850),(1150,62128917102600),(1151,508960088904769561),(1152,43985163067417),(1153,51681744576537),(1154,30240126844950),(1155,2150190453584401461496005454520324),(1156,53331012018201),(1157,8855256872091927494681),(1158,67627347927078),(1159,17181311138),(1161,508960090515251217),(1162,140754200363239),(1165,8191178623127905386646),(1166,436871705521209361),(1167,38487470710809),(1168,563017029805252677),(1169,103366375415972),(1170,6912983078),(1171,38486598270998),(1172,1134991228871409788),(1173,1044962122512277637),(1174,120958897053836),(1175,104466222489745),(1176,130306959974522),(1177,8560320698771720159240),(1178,309517049897745085402662322236),(1179,4612194984565687418948),(1180,103915996954786),(1182,1126021967399051474),(1183,103366375415941),(1184,99517749108884),(1185,990895282383364229),(1186,1153060607593250978),(1187,92368640614409),(1188,8302016714654820188293),(1189,1013423728363749521),(1190,51132458410009),(1191,45084674809881),(1192,1747451636101980164),(1193,247715573369208839),(1196,13826056326),(1198,972892978166079548),(1199,30239925518361),(1200,138003474841748),(1201,38486598271001),(1202,1044961022799282309),(1203,4698038294),(1204,62125561405457),(1205,6510313552),(1206,22542136057878),(1208,8892267487367984693388),(1209,14765490323),(1210,53332622442513),(1211,125908847100037),(1212,22542136057876),(1213,120960373522453),(1214,454892702174330905),(1215,1126035161940942995),(1216,125908712800453),(1217,139103322210466),(1218,1499283),(1219,71637415128336662732808231),(1221,120960977436820),(1222,563017031214735452),(1223,563017031214342189),(1224,84122707066889),(1225,138000991436894),(1226,113260906021007),(1227,67077793366063),(1228,1153058409308528856),(1229,26391030841369),(1230,1044961022799618212),(1231,2147688455),(1232,1121500773102272665),(1233,59380406312996),(1234,120960775135253),(1235,140754200477921),(1236,60480052314134),(1237,1153025970359517329),(1238,140754200363233),(1239,88859848212345678522023959),(1240,62127104729096),(1241,67077793439838),(1242,16712122593),(1243,1121523316177813670),(1244,56631157514281),(1245,140754200305847),(1246,12685000866),(1248,508962289739964421),(1249,1026924081684324520),(1250,4132530091354407223300),(1251,131957435981998),(1252,33551491928950896100589612),(1254,130298906689572),(1256,508963387439767593),(1257,100616454529047),(1258,1652879341253935148),(1259,972877035583119493),(1260,140749770719394),(1261,67627347927110),(1263,8389509214),(1264,140753663131810),(1265,1153045214564933848),(1266,123705326895237),(1267,563017031214735420),(1268,9076870067985174544455),(1270,118757524684933),(1271,972892978501812357),(1272,135804182798469),(1273,118760410349661),(1274,990910675210543237),(1275,136904701681880),(1276,1153058409979633880),(1277,103366241173657),(1278,62126970511368),(1279,62126970707985),(1281,140749636386961),(1282,1076480171736342663),(1283,8781474434586324025489),(1284,139104395649186),(1285,9076843046387409543207),(1286,127005875388591),(1287,140754199961753),(1288,1153024870982107281),(1289,1126004373065261234),(1291,436871705521192977),(1292,454892702778163205),(1293,120958897053844),(1294,123705327009940),(1295,76473745681695617137934504),(1296,56631627161607),(1299,116011228913830),(1300,1121511769090990233),(1301,68727060881502),(1302,124807187701924),(1303,108309479432200),(1304,124806717800596),(1306,8389492828),(1307,8449626707038779580580),(1309,1153054008040399010),(1310,1040432131183132807),(1312,7382818854),(1313,1031423832416747653),(1314,1108016912255041711),(1315,62129319575569),(1316,1040435979809628310),(1317,62129655570480),(1318,122058073038998),(1319,140749770711190),(1320,62129655119889),(1321,990895283188695173),(1322,56631627399206),(1323,6913040422),(1325,8781650092566125265041),(1326,9298239956233342033961),(1327,8855473062466562695209),(1328,8855464055267173736489),(1329,140749300924578),(1330,7584145446),(1331,12148039833),(1332,32038969451244421304885268),(1333,12282282134),(1334,118759537975444),(1335,8389509182),(1337,140754200363191),(1338,118759873749145),(1339,126455917371444),(1340,1787980733541957636),(1341,1080990366486618164),(1342,22542538678277),(1343,950367834143244420),(1344,108309143920738),(1345,15089733912411485954057),(1346,508929300297359377),(1347,1040457421158785193),(1349,4612194980714644938793),(1350,563017031214809165),(1351,103366241173637),(1352,26391030702085),(1353,563009333827960868),(1354,499929797758230550),(1355,62128917086216),(1356,77380587620358628872519861),(1357,8389492796),(1358,102266460979345),(1359,14647012062339038109700),(1360,12617908287),(1361,123314603042287727034376258),(1362,1139540462862303411),(1364,463901001544704022),(1365,1139547611433148585),(1367,2068969203979667413389927084244996),(1368,135252212474006),(1369,1116971880478351369),(1370,71335183677961894102401192),(1371,4161200147),(1372,68723436593188),(1373,135252212596886),(1374,16980517026),(1377,999903580948406407),(1378,1026918033095172228),(1379,37480611536681379444654146),(1380,463924642386993193),(1381,26391030824985),(1382,16980590828),(1383,120960776290485),(1388,30239925542919),(1390,12282282137),(1391,810732055700734004),(1392,7584178256),(1393,56631627276329),(1394,83417800127395165368287236),(1395,62129655570512),(1396,563012082607079492),(1397,138553766846531),(1398,16912310332),(1399,68727060865084),(1400,9298276037813631156400),(1401,81917307592729),(1403,1026941675413930165),(1404,8389484636),(1405,563003834994483255),(1406,68725651243067),(1407,125356473647197),(1408,8187682863),(1409,9445818447610508075117),(1410,81915763957768),(1411,1153054010859258063),(1412,103365905195102),(1414,486444287844851717),(1415,118478493701241618152095750),(1416,1842008533156159492),(1417,103366375415956),(1418,2150185509078795483451944245198852),(1419,7181475876),(1420,247725470584791078),(1421,463922442356989974),(1422,4697825299),(1423,56631425687559),(1425,454917440850272261),(1428,55531578957860),(1429,6912417811),(1430,876638),(1431,7584145502),(1432,43985163067409),(1433,67076719501344),(1434,563017030409003053),(1436,53331616120840),(1437,2435204417556077133828),(1438,108312969494662),(1439,53330877554705),(1440,139104933036185),(1441,62129655373895),(1442,1026940575633997924),(1443,901258132033129809413424119852),(1444,454889953395154949),(1445,574474000446768720773330813060),(1446,9297974246605583335548),(1447,91812442480648),(1448,90712930852872),(1449,7584096348),(1450,120960373522613),(1451,12818792542),(1452,16980582553),(1453,7382483003),(1454,15053097165180512075842),(1455,2271899778577775274351287710793772),(1456,11208024165),(1457,8892375605650314944687),(1458,1499317),(1459,43985028849689),(1462,563017029805285453),(1463,120960776175769),(1464,1153054008510218385),(1465,16040018014),(1466,9298289542015040790696),(1467,1026939476390346884),(1468,77380587593330981109899426),(1469,34088551882777),(1470,896320791733649543),(1471,14942340134597927993410),(1472,14610298741271156064322),(1474,16039788606),(1475,132503634845858),(1477,14832083052),(1479,12148048020),(1480,1482915),(1481,103366241173668),(1482,68726725247067),(1483,609136625549358428175966994566),(1485,508966138433806377),(1486,990904630581035153),(1487,936845491261546636),(1488,1085481871150817420),(1489,99517749117090),(1490,792713258406576263),(1491,17181941996),(1492,9076653868811559952485),(1493,68726255534157),(1494,2072757),(1495,655427),(1496,2990405),(1497,463901001544548359),(1498,32040076413534074168787010),(1499,56631426162767),(1500,98414478770258),(1501,936845489248256133),(1502,17181942010),(1503,53332622385169),(1507,118757524684947),(1508,563012083211083824),(1510,463909248217456665),(1511,9445872513350387933409),(1512,30239321432084),(1514,855780146803818641),(1515,139104933036248),(1516,508966138030718993),(1517,118758598451335),(1518,118757524643975),(1519,463904850171043881),(1520,118757524668551),(1521,128106796458149),(1522,8412530547011920011396),(1523,9335178522162772713645),(1524,104466222522513),(1525,490917101146767368),(1526,824215362966437951),(1527,222657547345936),(1528,68727060865116),(1530,140754200436967),(1531,1085497268072390820),(1532,1153058410315260133),(1533,84122707042437),(1534,1121526065091354820),(1535,824251100920053800),(1536,9187519006128649724039),(1537,1139547611433148645),(1538,74357424264358147099312296),(1539,17181196433),(1540,1121527164602982497),(1542,140754200355045),(1543,1787968089158205444),(1544,262471701406026817888745365508),(1545,1153024871183433873),(1547,6912868360),(1548,855787295776981137),(1549,62126970576913),(1551,62127104794641),(1552,125906229543045),(1553,68725987041312),(1554,7382818914),(1556,1121520017173348568),(1557,56628540153881),(1558,252559717282696764445979361284),(1560,140754200477849),(1561,990873288190853190),(1562,1121520017173348505),(1563,609136625549358428167443202070),(1564,1013431976714698905),(1565,9445818456959444811921),(1568,140752589668560),(1569,548886),(1570,120958427021460),(1572,9445746394416597680278),(1574,77380144830941916288123055),(1577,1835075),(1578,118761350340756),(1579,30238247649288),(1580,140752589668568),(1581,136904768757913),(1582,9445854497302611026145),(1583,1013428677173084308),(1584,72846340682231216505757705),(1585,770115),(1586,108099036849946628),(1587,34088551858201),(1588,30238717452296),(1589,1040435979809603719),(1590,103365905580194),(1591,62129655062545),(1592,887268506998317097),(1593,8560320698775277699221),(1594,123709555359892),(1595,122058542628887),(1597,1085491220020134096),(1598,120960775782547),(1599,14905446627756126617644),(1600,74357498236005666495209609),(1601,5503377415),(1602,1153060607324987597),(1604,1135039063399170237),(1605,136904701575337),(1607,846761402274291845),(1608,1117020816129425449),(1610,14496768150),(1612,6912884758),(1613,1139534415280095428),(1614,1040432131183288470),(1615,51680737804310),(1616,1013422626436186257),(1617,131957436039345),(1618,3691298835),(1619,12148088985),(1620,1040435979809603750),(1621,7584145509),(1622,170161456337575601869779096912309474443270),(1623,262470492037476332793527459884),(1624,62129319632937),(1627,1107986125795016852),(1628,72846082648514208631947304),(1629,563017031214538822),(1630,3579091732649788776471),(1632,12282405028),(1633,139104396083420),(1634,9187519004478375534743),(1635,51681207705622),(1638,17181409463),(1639,574474000446768720772995268740),(1641,6308732987),(1642,563017029805056045),(1643,2150175605558518084890695901233196),(1644,563000534513369133),(1646,123705326993544),(1647,17614319710183555543598510614759227398),(1648,116010624778388),(1649,92919001415815),(1650,103365905170526),(1651,103365905195105),(1652,68727060881505),(1653,1008890439305035872),(1654,14832083004),(1655,123709152591893),(1656,68726724976693),(1657,114903663058969),(1658,8412706208290927378564),(1659,436900846270357521),(1660,140754200363161),(1661,20771378196846996932004104412875571244),(1662,563012082607030308),(1663,1153054010859307213),(1664,62127776063527),(1665,140750240579633),(1666,59928753053766),(1667,60480052191273),(1669,8389509217),(1670,262474119626695511910847709250),(1671,901211),(1672,60477300727830),(1673,32040039443471537401085996),(1674,8707854109071898083473),(1675,124809335308436),(1676,53332622811168),(1678,1121523865060425782),(1679,131956831281231),(1680,1121528263174127640),(1681,1116976830362067064),(1682,252559716987521837668862312452),(1683,8781695141205171814550),(1684,8855477612801408032937),(1686,1319590975911280644),(1687,2028404386586195586886435954900998),(1688,262460819745340580137078677510),(1689,62129789739056),(1690,7382769726),(1691,1008926177124515936),(1692,262470492037476332790507159556),(1693,6510207044),(1694,454892702778335252),(1695,1044931881915957381),(1696,130306893258900),(1697,32040076413534073967444034),(1698,67077793480783),(1699,671823),(1701,450414394603044935),(1703,68727060881470),(1704,9076870067985173766183),(1705,8892371075658583130262),(1706,14610330271413866733609),(1707,454892702644117512),(1708,454892702644117529),(1709,7382818910),(1712,8389402686),(1713,990904630581239956),(1714,20771439051508284711458845205685714988),(1715,279807395833728110513388732462),(1716,16510279843),(1717,26391030824977),(1718,13826056329),(1719,105007051874329),(1721,2150158270771006118243477641109550),(1723,74357719601440902302277839),(1725,463901001746030614),(1726,463901001746030617),(1727,100612898087006),(1728,62129789599789),(1729,122406764799269410116354052),(1731,1085497268072390852),(1733,1008905832266203190),(1734,1085491217536819362),(1735,8302030241950336450612),(1736,104465886920839),(1737,8388993063),(1740,1035947774888738918),(1741,981897982156111924),(1742,43985162919943),(1744,981897982156013608),(1746,563012082606833700),(1747,792729751416569992),(1750,105015642783906),(1751,18777495598732707489532599266479063046),(1753,9445872508950931685538),(1754,10847144917140509089798),(1755,135804451586196),(1756,1040435979809603753),(1757,1108010315655078054),(1759,7584145430),(1763,1130507972356915350),(1765,1008906931979452512),(1766,67077793103919),(1767,51132458631176),(1768,490925348289396781),(1770,132506252140706),(1771,62129655119919),(1773,65894242622850078675615876),(1774,9298172423682428731504),(1775,9445818437715709345954),(1776,1116993323036344440),(1778,9187519004477435986054),(1779,74357793388417197140197542),(1780,8486312982319373000756),(1782,4021867623168180912174),(1783,33551713361930227492012084),(1785,140754200354985),(1786,6913007671),(1787,1116976830361927800),(1788,1117016417612955768),(1790,59928551669828),(1793,9445872502353861918882),(1795,1121528813467664553),(1796,14966120530),(1797,8412404431376664789092),(1798,623994323909329235073576566948),(1799,8560329677933764706449),(1800,67077793480751),(1801,752162164357406742),(1802,1139547611097399465),(1803,13745371906055),(1804,74961592098329422048968824),(1805,1044962114592628775),(1807,16039788566),(1808,1112516666678870180),(1809,1121531562515169449),(1810,11811676221),(1811,6913007698),(1813,9445818456959310561485),(1814,1153058409308422313),(1815,120960977109132),(1816,1153058410315161769),(1818,574473093641755076055350427813),(1819,1153058409174204585),(1822,9150661540731674001528),(1823,120956212314173),(1824,4575269946479180365861),(1827,9445854485756463677593),(1828,60480051945479),(1830,1040432130780577942),(1833,1153045214430617799),(1835,53330877685777),(1836,508960088904769553),(1843,837764099563708551),(1845,140749770711193),(1849,508967235126427693),(1851,74961518311344329976873080),(1852,118759537975432),(1856,77380587633869427754893521),(1857,22541666271252),(1860,122060489080982),(1861,238718270792957957),(1862,7969682573058819367045),(1863,9445746397716005118097),(1864,77380403053827703516528760),(1865,7637771794018120884358),(1867,124807321936022),(1869,1130524462682316933),(1871,29139474219027),(1872,51682549637127),(1875,125358352932996),(1877,139104932921575),(1878,139104933036264),(1879,1459221261091119108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2677677 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xaf417e83ab0d75 0x26a209fc13f020e 0x1aee2dd8d4f13a6 0x1ce41b28279060d) (w 0x540078019027e 0x1e1209fc7630316 0x4fc453485594ce 0x4fe3b18189031a)) (q (w 0x16d40c781891339 0x97c39f48a78a66 0x63400c8ca91223 0x245e0c58015001e) (w 0x245a48cc3a70919 0x3c00c873906ca 0x1e342904917802a 0x37943d3493b8f3e))) (q (q (w 0x62c00a802d0276 0x2ba43d54955831e 0xeac1cc879b12aa 0x1224246893b0c1e) (w 0x215c39f493b8a32 0x3c00c85d9111e 0x255649d8797002a 0x63c0c48231114d)) (q (w 0x15840508726831f 0xe9c1d684af031e 0x1e6c231848d09ee 0x176432b88570912) (w 0x3c222879f0f1a 0x24ec3cb80150032 0x28401687aa8143 0x3c00c8955100e)))) (q (q (q (w 0x223c09d40a1802a 0x63e01687a71136 0x1c9c41d85590e9d 0x5400780190e52) (w 0x2dc44c85ee8f2f 0x1e5c65381690e9e 0x1ca42c685eb0516 0x64007879f0f1a)) (q (w 0x196c30a40b7802a 0x120c6a588bf057a 0x14644298c330e9e 0x12b435280f7016e) (w 0x233427b84ab095e 0x4fc3cd818f0f56 0x44408a81130ec6 0x63400c85d90142))) (q (q (w 0x245c2228015001e 0x12b45ca40a189be 0x6844d18a18816f 0x32ac39f416981c6) (w 0x3c00c89a70c5a 0x1a3c0508793002a 0x6439480a10f26 0x1c7a0c7c015001e)) (q (w 0x71c19880e301c2 0x22f44768d3d0cde 0x6643cf878d0ca2 0x1c9a0e3c2bd00f2) (w 0x1ce409f8e371856 0x123c4cc888b0e7e 0x63c05087930d1e 0x63e00c8015001e))))) (q (q (q (q (w 0x3a821fcc3f90a11 0x12c434f846309c6 0x17be38d80e301c2 0xd940c5818d1951) (w 0x6400787390d4b 0xeac35d471f802a 0x1a2439c871f0e7e 0x62c4f386630cc2)) (q (w 0x1eac322879f0f1a 0x3c0c78807005a 0xf9a38fc0150032 0x11f420188510ae6) (w 0x58c3b181530922 0x1b7406f85a902ce 0x1e3411888b914d2 0x21423cbc4c70f3e))) (q (q (w 0x33740b3847d010e 0x131c11880f70922 0x344c33a8a8c8463 0x12841ad80e304ee) (w 0x1e04118874116f6 0x1e3435287390f2e 0xccc19786450f3e 0x2e443a7871f0662)) (q (w 0x63c403802d0f56 0x1e4c0078019002a 0x2902050c79b0142 0x28ac5468d1304da) (w 0x284118c5bb1a9e 0x191438f83330662 0x2e443a7879f0f1a 0x63c403802d0f56)))) (q (q (q (w 0x28600a8019001e 0xf9a0c7ce5312b1 0x31d21f3c4c30972 0x164c32f46a581be) (w 0x1e362b38cce8e3f 0x155c2a882830ba9 0xb2449c82ec8507 0x1e7e3d08b448f2f)) (q (w 0xdfa3d0c0a91379 0x27ca41dc379113e 0x16343c7488f81be 0x227e2558b549137) (w 0x18f2453c10308f1 0x159c14148bd8d1e 0xe341c885d90c5a 0x236a48bc0a107ba))) (q (q (w 0x36fc39f493b8ada 0x28a43a08111122e 0x2556050838b071e 0x25564aa8b650e71) (w 0xc9c32a82391809 0x1ce431782c90c56 0x1c9c1c8853b1856 0x27dc5ba862a864f)) (q (w 0x1ce24abc62d0592 0xc9c39f895717a2 0x123c64d847901be 0x1d044aa87270722) (w 0xf8c1c5838f1452 0x280c00e43278142 0x4444538637123a 0xe341c88739172e)))))) (q (q (q (q (q (w 0x28a43a089550e4e 0xc9c69b838b071e 0x2841f183d707ba 0x199c0dd48a78c5a) (w 0x2e8c4a08239148a 0xb2431681031982 0x2844aa838d114e 0x6ec60b873e8377)) (q (w 0x1e41938d37088a 0xe3c1c58a290e82 0x2841f183d707ba 0x14da0ddc9550e4e) (w 0x28da193c1b90b6a 0x257c3a0425184a2 0x245c39f48a7876e 0x195c49d87291956))) (q (q (w 0xf5c1c583910bb2 0x159c1db49178142 0x34da4aac62d00be 0x255439f84011c4e) (w 0xf8c1eb83dd0376 0x245e48b872b0142 0x255e69b848f1935 0x1ca24adc48f112d)) (q (w 0x17641c8893b1956 0x24ee05083d70716 0x159c39c81bf114d 0x1cfc316878d1bca) (w 0x184c05083911276 0x2554488478d922e 0x1e344ab81bb0f1a 0xf5c1ee838b07c6)))) (q (q (q (w 0x256a3c6c0a1071e 0x229e050838f0716 0x741978a110e71 0x1d045428a8b17a2) (w 0x11ec249863701be 0x1cac27b84ab08ea 0x157c394813b0332 0x137c39f862d0506)) (q (w 0xe2c1c885d904be 0x6ec3a7838f071a 0x34dc222878d0e4e 0xf8c1eb83dd114e) (w 0x204c23a41bb8142 0xe3c1c58d37092e 0x2841f183d707ba 0x6443cf478d8376))) (q (q (w 0x1e7e17289e70cc2 0xdd2453c5bb1849 0x156c19285d506c6 0x1ce426481dd0c62) (w 0xe442ec873f0942 0x2841ee8727071a 0x1e7c19783310462 0x11ec06f8645131e)) (q (w 0xe043928391098e 0xb4395838f0716 0x2841f183d707ba 0x1e343a081bb100e) (w 0xd5c18387388463 0x353c27f8107037e 0x26cc2e58c990a92 0x1cac32283ab0b76))))) (q (q (q (q (w 0x172e0dd8807005a 0x2a1c394889f1319 0xe2c32285cb0e7e 0x284016872b071e) (w 0x8c43a781bb100e 0x2f42118c7410e4e 0x140c06345cb99de 0x94400e837b012a)) (q (w 0xcbc1b283270dae 0x1d3c44d879f168a 0x11d423d80df0206 0xe2c1c885d9098e) (w 0xf74016872b071e 0x7bc05083e307ae 0x22c3c681bb100e 0x1cac322823103de))) (q (q (w 0x9460dd8807005a 0x8c412885cb0e71 0x2841c7838b0f1a 0x177424342318e82) (w 0x12445b7425188c6 0xc9e25584ad1a6e 0x13da2e5c491112d 0x1e7e222878d89b2)) (q (w 0xe2c19385cb1a6e 0xf74016872b071e 0x201c05083e307ae 0x7ea2e5c2310376) (w 0x1c9c173828d1a02 0x1cfc30a8561062e 0x8941d5847f1a96 0x236c29b87050322)))) (q (q (q (w 0x162c2c984dd1702 0x198c32f84f7168a 0x1c941c885d9131a 0xb4395838b0702) (w 0x2841f183d707ba 0x11142e581bb100e 0x172c25588d88b97 0x8c4050838f0716)) (q (w 0x34dc24884748b97 0xf74118838f0b96 0x2841c583e307ae 0xf742e58d37098e) (w 0x8c605083e307ae 0x8c22e5c4910dfd 0x201c016872b0c8a 0x182c24541bb8376))) (q (q (w 0x1bfe1648a428463 0xca635184690651 0x155a0fcc1f911b5 0x1a8e2ae85171c42) (w 0x11e2005c0e10015 0x225e1798c5517c6 0x226e07081991d3d 0x22d624988b51451)) (q (w 0x108e03780670845 0x1c2a45bc07d116d 0x18a444b48d9874e 0x245e34789ba9223) (w 0x2fe0638427017d 0x109e317868d17f1 0x51249dc29f1379 0x24ba4abc0fb0062))))))) (q (q (q (q (q (q (w 0xcbc476495b937a 0x19c024813692bf 0x130405f801092df 0x1304008498989a2) (w 0x130c715499d89a2 0x254e03389529347 0x36e24dfc5171005 0x22ae0ee88ab059e)) (q (w 0x38c4e5c331099d 0x220c476866f01c2 0x1a4a4e7c2bd05fe 0xde416589d3970e) (w 0x27761a2885306ea 0x19024f5c3eb0735 0x1d824f9c68b0ad2 0xacc10a47618a2e))) (q (q (w 0x172e07b85ca9403 0xb9250ac4930281 0x29fa122c247048a 0x2f840a284770066) (w 0x3dc511c4c70b96 0x289620087ab092a 0x255e4ab8ce113dd 0x4441818a0b0919)) (q (w 0x28a61ce8c5e9417 0x391c284844f1b1d 0xdfa519c9a310c6 0x1634236828b11e2) (w 0x1254519437f8c8a 0x26343e6446d8d16 0x27443d64a338c8a 0x1f3c519856d14ee)))) (q (q (q (w 0x222c512862d0f8a 0x1f5424a86411862 0x218c2844a3388da 0x125407b84c71452) (w 0x115c2288d9a946f 0x28de3478a369473 0x1d2a51fc46d0fa9 0x5142c6808118de)) (q (w 0x289451b87cd092a 0x32ac3e64a4381e6 0x316c2b387cf146e 0x290e51f8a430f5a) (w 0x366a522c4c310c5 0x18b43e74a598986 0x1f344da868f06fe 0x366a4daca3f146e))) (q (q (w 0x247408c850c9e 0x291451b84950a1e 0x11b44da87d90d02 0x14242558a3288db) (w 0x37a2236c49508da 0x1f3434587cf14f6 0x11da327c46d146e 0x2bbc32780f710f2)) (q (w 0x1f3434087d9092a 0x11b434587d5146e 0x11b65218adf098e 0x193e02f84931331) (w 0x18b402f855f076d 0x300c3ea825f0f9e 0x97c3e748798fb2 0x2d8433449b58faa))))) (q (q (q (q (w 0x15bc30c87130f9a 0x97c3ea8e151556 0x1f6434189550f9e 0x193c50f89b48c33) (w 0x1a0c30c813b10f2 0x11546cd46198fb2 0xcf43e5464f889e 0x19a628c87d90c32)) (q (w 0x13145e787910fa9 0x1f2c3ec8681091e 0x19a633487cd0c32 0x11b4334805f0f9d) (w 0x18663ec86190f96 0x1f12334c7cf1456 0x1a063d68c2b1376 0x11b43b3868f0ade))) (q (q (w 0x1d9c34786808e27 0x1f32236c7cf08da 0x1f54236856d06fe 0x1a3c30c87cf0e26) (w 0xdfc34789ac86ff 0x11b653987c486ff 0x2e6a340cb310e95 0x29dc34047138b1a)) (q (w 0xdea340c43508b6 0x33b4285479191e2 0x23c61d783c290f3 0x175e2fe82a10bad) (w 0x17f64de81e3140d 0xd741898a9d1832 0x1914685867b0b72 0x19143c2899706ca)))) (q (q (q (w 0x1a343ea825f0f9e 0x133a4aac7c50c32 0x191c60849ad8586 0x26ee34689f8936b) (w 0x18622ebc5d70c0d 0x14a250fc7d71a16 0x29ec34686410ad2 0x14a63eb853b143e)) (q (w 0x654657879d1111 0x1cec2e4858d0a46 0x2eac3e887c70e16 0x2fd22e4c7cd0c32) (w 0x17042e4479d8d1a 0x287e14885ea8b93 0xbec33a88e3195d 0x1f443e385c90c22))) (q (q (w 0x111450f85c30b82 0x172630c87cd0b1a 0x17243c6c4ad0f19 0x1e743ea84450c32) (w 0x1f5c29487cf13ee 0x11140fa83c48b93 0x27dc3e6858d0bd6 0x1f5422285c90c32)) (q (w 0x1f5c29487cf0f3a 0x2a0423a41f5874a 0x144426f84f70956 0x6fc0fa855b0c4a) (w 0x1f542c685c9088a 0x1f3431685b90f3a 0x186429487cf13ee 0x11142f141f58fae)))))) (q (q (q (q (q (w 0x18640fa8d0a8a53 0x137c33441f58fae 0x1d3c19f8b528b93 0x18a416885c903ce) (w 0x1f5c3178abb060e 0xcfe0fa87c506ca 0x1bec2e4c41f0e15 0x2d4c4aa84af095a)) (q (w 0x18bc3e887c70c7a 0x137c083891d0e96 0x47c3b387d70c32 0xcfe0fa87c5067e) (w 0x1f1419f88690fa9 0x14a20fac7d703ea 0x1f342c68c8b14f6 0x7d43d687d70c32))) (q (q (w 0x29ec685433f8bb2 0x18642ec833f13ee 0x15bc320433f8fae 0xcfc3ea85e38d1a) (w 0x7d63eb81f50f5a 0x124c1d589090ecd 0x7d4606846d0f9e 0xcfe3eb856f0d1a)) (q (w 0x16e44b189870bfd 0x1d9c3e78d0b0756 0x1864249891508da 0x15bc159868d03ea) (w 0x243a19fc33f0fae 0x1f345d487d30f0a 0x11b4317856906ca 0x2fd43e78c2b0f8a)))) (q (q (q (w 0xcfc3d6868d0f0a 0x1f5c0fa84930ece 0x11b60a98172867f 0x243c4f082a11379) (w 0x301c31b88948cd3 0x97c3e78bbf0e96 0x1e14249876709be 0xcfc3ea87d703ea)) (q (w 0x1c2c37d89548fa7 0x1d2c60387d3083e 0x1e142498767177e 0x1f1c25687d103ea) (w 0xcfc3ea8b53095e 0x7d63eb861909be 0xcfe4ec893b1421 0x2e2c28784350bd5))) (q (q (w 0x1f344fc87d50b1a 0x1a3c30c848f1332 0x7d43e587d706fe 0x1f4c14587908fa7) (w 0x1f542c6884b06ae 0x123c4cc89f90f9a 0xdfc34786190c8a 0x1e463eb81f50f96)) (q (w 0x30a43e684ab17e1 0x135c30c848f1332 0xdfc34787d50f22 0x31743eb81f50f96) (w 0x1f2c347837f0c5a 0x2de20fac7d703ea 0x3721bfc2a10682 0x16946c342d385a6))))) (q (q (q (q (w 0xe423d47919302 0x169c51a81b90956 0x361c29a87d90b16 0x145c29d851910da) (w 0x1a6a01cc55d0bb2 0x5ca3e9c06f00ce 0x36d2434c3750f42 0x21b617f82fd0d9e)) (q (w 0x10d44b584c70f95 0x1c1411249158956 0x255658f8bb29277 0x1b821bfc68706fd) (w 0x2fa43a349638b86 0x1e563ca867a930f 0x10dc33b8417077d 0x10dc27b499989c2))) (q (q (w 0x37bc4ef49f989c2 0x212c46083150cbe 0x3dc6714a118c8a 0x143448a85089467) (w 0x28fe3438db2946f 0x7d24fac0fb13e9 0x92c2934a438c66 0x299e15b80c6948b)) (q (w 0xd72538c2350cf1 0x19ec4ef827519a6 0x29fe38586fb0c8a 0x24f2540c6911345) (w 0x1304717493d8982 0x217e0bc885e950f 0x24b2544c0a30185 0xa7e14f8a9d137a)))) (q (q (q (w 0x1752496c4b914b1 0x38c0054a59850a 0x2a9e31183088017 0x9ea2cfc40f0b3d) (w 0x36ba129c32104a6 0x1fea13dc46308ca 0x15da190ca9d06c2 0x6fc047855b0a2e)) (q (w 0xf0c2ef83a50402 0xd8603c81ef16ce 0xc442efc99502dd 0x4d23fdc2cf02a2) (w 0x9446a14995928e 0x2ec44f54aab946a 0xac126851f0afe 0x334c13a89d48aff))) (q (q (w 0x138c687884b0f2a 0x183c4d749d58c8a 0x12ca4d7c48d090e 0x4da259c4b70796) (w 0x12de08583db09e2 0xc42404c02d1011 0x78c0c08aad850a 0x3c458941818c62)) (q (w 0x18c4234862b0646 0xbc2315c2c90a2e 0x6cc299826101e2 0xb2428b81e30482) (w 0x200a315c62b0032 0x18c4009862b11f2 0x25941c540138a2e 0xb245d1462b8a6a)))))))) (q (q (q (q (q (q (q (w 0x18c4448851716c6 0xe340db862a91f3 0x145c2a9855103ce 0x2afe31888910026) (w 0x6dc396c1bb0e59 0x6044e3462b8c56 0x18ac0f3880300b6 0x224400982c90a2e)) (q (w 0x4e47c8abf0c62 0xe32050c0a10f49 0xc4402d81818246 0xb240db81b31b5a) (w 0xb241b583088c57 0x24e4009854d0c62 0xdae009855d0142 0x1534164862b1725))) (q (q (w 0x18c4009855d0142 0xac2fc436b86d6 0x1b3c380839b0002 0x2ab22a6c6e90dbe) (w 0x18c4120866703c6 0x4c2ae80a10592 0xd3c17845f986d6 0xb2419485f90366)) (q (w 0x48c28b863101e2 0x19541ef85d48247 0x24e40d989228653 0x28414285f99b5a) (w 0x18c40f3855b0aba 0x31ac009836b0a2e 0x48451e436b8592 0x1cb408286fe8243)))) (q (q (q (w 0x48c009855d06d6 0x48e4c085308027 0xdae25c84c31b41 0x249a315c3151bd9) (w 0x1ea022c047008a 0x941e3407b823a 0x184c64140258732 0x13ec2568cd68dff)) (q (w 0xbfa3d2cd1909f2 0x37f2401c2fd1b6a 0xfb434f8a35072e 0xe5e2e389c90dc2) (w 0xb0c57d853d05f5 0x7c427183970902 0x1f6c2be884b156e 0x7c60e783ab05ea))) (q (q (w 0x1bc44218463072d 0x73c0f883590cea 0xbd43ed857d0756 0x16741cc83be83e3) (w 0x15f4385841f0826 0x14f41e48d648a7b 0x15f437187330dc2 0x104c01282248793)) (q (w 0xf2451a83ed0e16 0xd6c37087070d3e 0x45424083971096 0x119417a87db0afa) (w 0x28d41f78d04804b 0x367434d439787da 0x1194444853d0826 0x277c246848708c6))))) (q (q (q (q (w 0x1b8c36e8d130e66 0x9d44ef43c98dc2 0x28247cc84b0a7b 0x158449548dd91ba) (w 0x21f643e80a0924f 0x2aea082c1050d09 0x119c49e46858c5e 0x17e61b185f89257)) (q (w 0x199a49ec0731bb9 0x15ec31546678c62 0x19ce2be86728c57 0x22d219cc6910671) (w 0x318c53c48b581fa 0x2ab60708e9e94f3 0x1482211c0790845 0x2cb453f452198c6))) (q (q (w 0x1b5e0f786d694ff 0x194c4de8157054d 0xa9e008872c82af 0x18520a4c1490945) (w 0x1e522c0c5811a1a 0x2d7439e83d309c6 0x2a6c12688ec957f 0x12c451a4ac18666)) (q (w 0x2b4636f871905ce 0x18ea569cd431469 0x126c3314ad58d1a 0x36b41844ad78c8e) (w 0x2ba658c81fa95b7 0xc5e18b831505f9 0x59207cc0f905e5 0x21cc4de8af5812a)))) (q (q (q (w 0x3bc63e4afb86ce 0x161620a85849617 0x277a589c3f10e3d 0x14d2208c4130822) (w 0xd044234b199a2e 0x2c9601687c29643 0x152613682750a91 0x2c9e1e289eb0785)) (q (w 0x1c824f1c4e713c5 0x1df408887ed091e 0x32ac4124721944a 0x15b42b7882f107e) (w 0x1c863e187210ace 0x20fc6458dbf105d 0x1c843e1848f1c0e 0x1dc6ab88248e43))) (q (q (w 0x2894615877c9663 0x21bc31e47218e42 0x1c84417862d09da 0x21bc4454721891e) (w 0x13b439087ed091e 0x222e0928a3c8e43 0x1a12512c9590505 0x12f42544a3d820e)) (q (w 0x5e43af44a982a6 0x2cde2a0887a897b 0x2d1608884ff09be 0x26825aac8571389) (w 0x34a44554b5d85a2 0x256402d88c69157 0x271c2158281050a 0x2d864ac8b968857)))))) (q (q (q (q (q (w 0x2c6e08884df1635 0x1a824d0c3651341 0x275c4944b69832e 0x2dae0a0814513af) (w 0x2f92021c0430089 0x1164fb88b50c52 0x3f466e89d70281 0x2daa45ac8190922)) (q (w 0x27a441749d781fa 0x237c0df85b91196 0xd5c17d8d35109e 0xaec31389dd09be) (w 0x13b43d588530c3a 0x213e4eb8493116a 0x213c3f687ab04fd 0x137c5f688de93af))) (q (q (w 0x18c441789dd8756 0x22d442787ed13ae 0x4cc5418138909f 0x28dc5408862916b) (w 0x166c2a58a9a93af 0x137c2568a108a97 0x28de26f88f893d3 0x112c0bc84df09f5)) (q (w 0x34ca541c74b0897 0x2a443504b6b8516 0x13d45518065116a 0xb9c50883db0bd6) (w 0x170c2e089e909be 0x2a0c15887ad16d6 0x1f643e387d10626 0x1d9c14581f5005a)))) (q (q (q (w 0x42c54880e69507 0x1d2c48e8a17021e 0x2a0c4408a9d0f5a 0xa2c3e387850ece) (w 0x17ac22287d49507 0xbe408b4aa38faa 0x10f437586af11be 0x119458f843b0b3e)) (q (w 0x1234492860f08c6 0x4a43e387d11086 0x13d4508443b8756 0x1b4401489af12f2) (w 0x108c3878c110786 0x32f4088859f087a 0x210c246860f08c6 0x1d9c3e387d109be))) (q (q (w 0x1abe01687d90756 0x13fc2e28a7f1269 0x1f643e387d1072e 0xeac2a18463005a) (w 0xb43eb45438c1e 0x18663ec8619126b 0xe941dd8b4f011d 0x1f1c0328b3a963f)) (q (w 0x1e409b858d161a 0x2c5259dc61912f2 0x179c1d3831b096e 0x111447f89c1143e) (w 0x2dc3e387d100f2 0x263225bc6190b1a 0x1b540ea45e7936a 0x4bc088869f0402))))) (q (q (q (q (w 0x127412884890096 0x155420985e71a86 0x1f445a48bc90bd6 0xf6c25b858d0f8e) (w 0xcd2025cb3b0c32 0xa440eacaef19a6 0x18643e8804b051a 0x7dc1e3404b8ece)) (q (w 0x350c59485551626 0x1f443228a3509ca 0x18642c685dd0f8e 0x12c3b384b70827) (w 0x15dc58f8aaa8bcf 0x18cc2ec81ef0a32 0x17ac2aa8bc90b72 0x12c2f388a10b1a))) (q (q (w 0x1f1c3e88767096e 0x12e30c81f50f9e 0x1f2c2488b8b0a0d 0x12c2c684d7088a) (w 0x36920fac619086a 0xcd42e581950726 0x1f2c5778dd719a6 0x1f442f581f51546)) (q (w 0x12c30c858d0bb2 0x12de5f8861883eb 0x22240fb8b4311f9 0x1f4430486490a46) (w 0x7d4148828d0f8e 0x12dc257858d016e 0x137c66941f78c32 0x1f440fb89e7066a)))) (q (q (q (w 0x18640fa8291051a 0x7dc20981d483ef 0x1f440fa828d0522 0x75630c87130c32) (w 0x18e20fac2511a71 0x183c29241f78d16 0x12de5888ae48827 0x2afc1e585551629)) (q (w 0x15541e343cb8d42 0x146c51a4525872a 0x138c0668d430c2a 0x2c441ed8465026a) (w 0x2d9c1d683990796 0x149455f86451202 0xe9c59c43cb80f2 0x7de2b181f68a37))) (q (q (w 0x11f22aac96705f9 0xabc151439f873e 0xabe704850a8547 0x342a2f3c6111591) (w 0x1a82324c0db0b72 0x176c54d4713933e 0x19146858a7f0f2a 0x1cec25784ad09be)) (q (w 0x1f4427d8b330e16 0x191429d82f50f8e 0x1f6425784ad09be 0x137c27c812900be) (w 0x28d431586628bb7 0x4bc1e2462b8c8a 0x18ac27a8585091a 0x176c26f8a371096))))))) (q (q (q (q (q (q (w 0x4be094805f0fb2 0x2a0c34985fd06f5 0x13b452187850bb2 0x1f6468585b906ca) (w 0x4bc46745fd80be 0x18ac25684af0bfa 0x1d2c6858a371096 0x1f4426f85db02f2)) (q (w 0x17c3ec853b0f8e 0x24043d6412f8252 0x77442c83108bb7 0x123408385db0aca) (w 0x161420883570b72 0x1f64318884b13be 0x176e272812900be 0x193a2fec2970fa9))) (q (q (w 0xfd430188cf0932 0x1ef45c388c10b16 0x1bf41ae8313062a 0x23e44ef873d0b72) (w 0x1f1c3e887850f2a 0x22863ea86910c8a 0x119c3e683930071 0x10d432783cb16ce)) (q (w 0x1f5429d87c70fa2 0x4a402f87d90f96 0x228442540398f5a 0x1a4401c850b09ae) (w 0x1f643e587d50a76 0x25c201cc12900be 0x17f401c43cb812a 0xbd43e587d50bb6)))) (q (q (q (w 0x22aa01cc7cb098e 0x18c428b85611902 0x132419286968bb7 0x176c3e689e7065e) (w 0x176432286310f0a 0x17c3ec84c983ba 0x176e09780390252 0x4d418e80cd0db5)) (q (w 0x11fc242870f0b02 0x277c6878679151a 0x1f441d2855b0b72 0x1f64322853b0f8e) (w 0x1f3428b812900be 0xe5c372854c819b 0x6922fec079123e 0x16e41b0802b1a5a))) (q (q (w 0x17643e383db13be 0x1e40ff853b0096 0x290c094805f0fb2 0x6945f786ca86c3) (w 0x121409b813514fa 0xeb406681bf06c2 0x12c3e686d70bfa 0x107c2ed87ad00f2)) (q (w 0x14ec17a87c70fa2 0x4a402f87d90c62 0x4bc01c85d91486 0x3ac0f3874e8073) (w 0xd9453689ed060e 0xe43b38491023e 0x2d4c3ea404b8f96 0x11ec29b84ab0b4e))))) (q (q (q (q (w 0x1d3c07d83a1036a 0xc2c183862903ce 0x212c4c9835712fe 0x1f6402584df0c62) (w 0x1f5c01c8767005a 0x19ca066c5171486 0x4be4fc88c119a6 0x11ec46783931331)) (q (w 0x3ec09784ab095e 0x18a416881e70e9e 0xc2c1838d0b146e 0x7544f4884b06ae) (w 0x393412180cd0f9a 0x14ec3e387d10f0a 0x191402584df0c62 0x290c3eb802d0fb2))) (q (q (w 0x1d9c08f80390ece 0x13243ea404b8072 0x12c3d687851aa6 0x290c3eb802d0fb2) (w 0xe601c8767023e 0x45a025c0f31d19 0x210c358804908ca 0x10f427983d3124a)) (q (w 0x12bc5b684f6819b 0x1f3c255843a81e7 0x137c08bc6af0072 0x290c3eb80390f9e) (w 0x4bc26f84f8825f 0x33409486ae825f 0x210c42b859f08c6 0xbd43e387d109ee)))) (q (q (q (w 0x1f5c09780390f9e 0x45a066c4df1486 0x1f5c09780cd09e2 0x33601c87cf1486) (w 0x50c1be8209060d 0x45e1b28491023e 0x4be06682970f95 0xdec2bf828b1595)) (q (w 0x21e4255832f0cbe 0x210a0d2c6450a16 0x24040d284d70a86 0x1a042ec83ab0de6) (w 0x1f3c08b876706ca 0x4bc3d680730fb2 0xe406687cb0d22 0x1072066ca430fae))) (q (q (w 0x1f3c0668a7b14ee 0x165450f40398072 0x1c437880bc819b 0x146c26e82250086) (w 0x161446740bd874e 0x4be0668cae822f 0x2f20d2c4450b82 0x183c24680250a96)) (q (w 0x233c6a383a7086e 0x72c07981a51372 0x28dc68589e91096 0x1f1c3e8864509be) (w 0xe43d687cb0f8a 0x2f65218934804b 0x9605e80250fb1 0xe43e288950ecd)))))) (q (q (q (q (q (w 0x6965a28c9e817b 0xb9c65787e71535 0xd641ad841f01e6 0x1f54222884b13d2) (w 0x191426f87c70fa2 0x24920eac0390f8a 0x79428d42099166 0x943e78565017a)) (q (w 0x233c1d3848d020e 0x27a40ea85d90412 0xd6c685864501e6 0x1f143e887c71096) (w 0x137c01687d90072 0x9652187d70f96 0x146a05ec4830c29 0x1234083813d00c2))) (q (q (w 0x124401241d5874e 0x7b602881ec83cb 0x23e41f48463022d 0x122424689df10ae) (w 0x1f6428584d710c6 0x1f1c3e8802d0222 0x1f1401286910bb2 0x45e52187d70072)) (q (w 0xe4c233897b18ad 0x193c3a58075078e 0x9408b843508b6 0x385a08bc0390f8a) (w 0x16e43534243821a 0x94263811686c3 0x1a440f289d6822f 0x45e08b8767004a)))) (q (q (q (w 0x325220ec02d0fb1 0x4443b381e583ca 0x118c244843b820e 0x218c0e583e915a2) (w 0x13b43e387d109ae 0x1f1401285c10b86 0x186408b87d50072 0x1b5c5ee874a8993)) (q (w 0x1f545218a330f5a 0x2f1c3a744f3822e 0x1b5c3d6404b8096 0x2f1c3a780fb030a) (w 0x290c279804b0e96 0x156a025c1170faa 0x24b430d84331d26 0xe8423e8479122a))) (q (q (w 0x2b7c08e80fb030a 0xe426485b90096 0x2f42025c517004a 0x186c2b087ad0d4a) (w 0x942dc855b011e 0x384c01c87c50a2e 0x1f1402587670222 0x44454a404b8072)) (q (w 0x28e452d898088f3 0x1d2c263892b08f6 0x1eb45e886d701be 0x23c30b861b0ac2) (w 0x1d9c23c81bf0ab6 0x16e428b804b0922 0xe43e284c9004a 0x12e52181170faa))))) (q (q (q (q (w 0x17ac29383b9129d 0x152c3c1824b0c1e 0x1d9c0888317066a 0x163457780250922) (w 0x1f1408b87d50fa2 0x10ec18b424b8072 0x10d42f58b35066a 0x2634255824b0a0e)) (q (w 0x12c3e68aef0b1a 0xe43e287d10992 0x1f542e186190c8a 0x2b4a025c025022e) (w 0x344c68784e50b2a 0xd641ad89df0497 0x12c1dcca6f151a 0xe43e287c70fa2))) (q (q (w 0x45c3ea802509da 0x92a025c6190c8a 0x9427687c70fa2 0xd643228a8d0497) (w 0x1f544ef8a6f06b6 0xe43e2811714f6 0x792025c6190096 0x8442aa8767020e)) (q (w 0xe43e2804b074a 0xe5c1b68ad083cb 0x9427687c70fa2 0x17042e1804b074a) (w 0x19d41ac81170faa 0x9601c87c503ca 0x45c3ea824b13bd 0x29bc546835906b6)))) (q (q (q (w 0xe43e28645004a 0x1f5c20e81170faa 0x270c5c340259486 0xe6159834706fe) (w 0x92025c1c115d1 0x25845de41179272 0x92e1a3802483cb 0x101a1a3c3f11241)) (q (w 0x1fb21b6c02d0f56 0x3c45a6441d96ca 0x1eac4a088728877 0x6cc17944c98206) (w 0x13ce1b388731272 0xd5c4278c670ef9 0x107620e84c90576 0x1d7a264c69b0b2d))) (q (q (w 0x2e1c54e883f150a 0x213c3be87ab06ea 0xbb417982cb0322 0x1f0c20e83450206) (w 0x150e37f8ad8883b 0x15fe5168c7305e5 0x369a2edc3370cfd 0x262a2fec9bd053e)) (q (w 0x2f544de46198982 0xd9c4de464f82b6 0x1a06075872c86cf 0x1cb2162c2c51359) (w 0x3bc39646a58232 0x1a3447d46a78202 0x220c09681fe8d5f 0xd64084810d0d8a))))))))) (q (q (q (q (q (q (q (q (w 0x4260e488d31af6 0x32ba086c4e70951 0x1914560884b01e6 0x1ac61988afc8953) (w 0x11f236dc199139d 0x1b96255865d18e2 0x20fa37fca4f10b9 0x10c40b7474b805a)) (q (w 0xb0410c443182e2 0x1d3e51d80248433 0x1d9e028804f060d 0x23220f4c1e90ff5) (w 0x40450d4785865e 0x1b3415683748f5b 0x923e2c365023e 0x2d94012427f84fe))) (q (q (w 0x78405282888f8f 0x78637b835c814b 0xccc54d824d05c9 0x2e1c4de8a1a8f97) (w 0xdb420e42a18542 0x1076427877c86db 0x23020d8c1b101f1 0x7823e6c84b1c4a)) (q (w 0x1f3e42581e18db2 0x1d823e8c68d0ba9 0x6e42af85171c1a 0x14cc130815e8fab) (w 0x157c755415f909a 0x1f5e24787de84c3 0x27da3ecc05b02e9 0x38c30047d78fae)))) (q (q (q (w 0x157c28b86488c03 0x98468587ec8c93 0x145c3eb80db0b72 0x2df460042618abe) (w 0x38469747d783ce 0x331415447e785c2 0x18b4194897e8553 0x1f54119822f0a2e)) (q (w 0x16d455a43298026 0x1f5628b82a88b6b 0x3004474832907b9 0x145c3e889c707aa) (w 0x303434180a10abe 0x26dc3eb89588653 0xca40f185d1050a 0xf540068a248653))) (q (q (w 0x1d8446d825d0372 0x157c28b862d17fa 0x8cc32a897e8ec3 0x25642da872d07be) (w 0x15441ce83a103ce 0x18b419487610aa6 0x109c009855f0a2e 0x2062119cc0d0d06)) (q (w 0x8cc13043298e42 0xaa2119c2610faa 0x77431683090c4e 0x284316832484c3) (w 0xaa62b38a7303ba 0x34fc10d804f1695 0x32740ee80a10552 0xa144e3880b0c4e))))) (q (q (q (q (w 0x602130c56704c2 0x77405082a91a7e 0x228c693805b0ace 0x6062b381dd04c2) (w 0x9863bb89730375 0x26f40ec8e351c1d 0xac445b82610692 0x1c4a142c5670142)) (q (w 0x1d32154c0e301c2 0x12ac203828519ee 0x1da405084df09ee 0x8cc3168567076e) (w 0x6043ef87e9088a 0x14ec68e4181891e 0x1b920c0c1810ace 0x664549878f01be))) (q (q (w 0xc964cb8888850b 0x2dda142c2851515 0x2041c7455193de 0x27fc0a28be10e9a) (w 0x13dc255847d0726 0x11a4249844509be 0x28424980f70aa2 0x1f7c0c087af0466)) (q (w 0xe6460845b58fd2 0x13dc25684af16ce 0x4ec3f684df083e 0x11143f087e50fb6) (w 0x1f7c2da87690f5e 0xb5411981810fd2 0x1b962c682848b6b 0x1cb2389cb291a85)))) (q (q (q (w 0x24e449f888d1116 0x1d8616480a1141a 0x1cb40a88101191d 0xd944c28c6b1832) (w 0x2844de81790eb6 0x28f403c8137141a 0x1efc2da82d5102a 0x26843bc47d18302)) (q (w 0x22d23e8c5b50fa2 0x10dc1e982a98552 0x13e427d8d19095a 0x30645df875a8fab) (w 0x2841b282df065e 0x1f5e3df819909be 0x348431480f70aa1 0xaec41087d70ef2))) (q (q (w 0x9440a87d1059e 0x6042da82d50ec2 0x146c58a45518466 0x1f5e217808e8fa3) (w 0xb2449f8a0d1271 0x14ec256854c9017 0x107c22284af16ce 0x20743f9896b00f2)) (q (w 0xb5c0948055104a 0x15361198551088a 0x23fc1d6800b161d 0x2ebc09a80790332) (w 0x153403c84450a76 0xd240fe47f38aa2 0x1e40508e4d06ca 0x6642da87f3020e)))))) (q (q (q (q (q (w 0x2040dd41fd8a9a 0x28540a28be10236 0x1722040c0f70926 0x13dc37084af095a) (w 0x2cb42228645132e 0x2a2c199833109be 0x79c0dd411b870e 0x47c5ae89ed060e)) (q (w 0xd9408d877d0926 0xd946c8411b8276 0x59c12a82b88a9b 0x2844de83750eee) (w 0x7f408d42558202 0x154411981810b6a 0xde431b89ec8237 0x79c06d83490376))) (q (q (w 0x2d741838e971c9a 0x277c2dc8365023e 0x4ec41284df0ee2 0x28411981fd0236) (w 0x36e2a885b50302 0x3dc585835f08f9 0x124c26f84f70956 0x12ac12a411b888a)) (q (w 0x261c11c84f717fe 0x1d2426f83651832 0x16443b280a102f2 0x111408d8aef065e) (w 0x154409d87c30b6a 0x60411980db0f6e 0x46e0f3854c81b7 0x92078c0f10376)))) (q (q (q (w 0x36e2da80db0ec2 0x28343cb880b01e1 0x27d2078c0a10592 0x514044865f0956) (w 0x124c04080f717c2 0x4ec194858d0c8a 0x6042da8551101a 0x20606d82d50466)) (q (w 0xd9434282551b95 0xe4c23d8629141a 0x37c3da81991b4a 0x664549878f0956) (w 0x16d407880250f6a 0x20342a8858d0302 0x60616a823301b6 0x2040c0805f1031))) (q (q (w 0x36c2a885b501e2 0x5aa040c79d05aa 0x4467f84cb0136 0x18b456a40db821a) (w 0x5ae4b78aae81e3 0x920c0c68f1c59 0x136443841fd975a 0x76414c82148467)) (q (w 0xd7e2c6893684ab 0x94265c103171d 0x34c3e987d089b3 0x2e041e986b9029a) (w 0xe54305848909ba 0x2dc4c6866505ba 0x5a4549835f19e2 0xbd43ed84450b1a))))) (q (q (q (q (w 0xd7e04082bd0222 0x1376040862d1415 0x16340b489191821 0x444ce839e82d3) (w 0x15462688d62873f 0x12322dac6a50281 0x30222e4c115075a 0x19142c6877116e6)) (q (w 0x1a96322866109be 0x1f6c35cc41f195d 0x12bc425877505ea 0x137c04084f7095a) (w 0x1a963528333088a 0x1dba3b0c763080d 0x2394645848f0d4a 0x1d84012805f0efa))) (q (q (w 0x159c31683b71be6 0x1d864c78cfa8d4b 0x12bc68585c30b82 0x1f6c22284f7095a) (w 0x137c322808105ea 0x1a3c31c478f8b1a 0x18e41db876e8c73 0x205469088bc8f2f)) (q (w 0x163414287b48fa3 0x11407e8956850b 0x20342498285004a 0x157c3e882d50ede) (w 0x1a9431687970ac6 0x1e5c2af833c850b 0xa141948b410ede 0x40c01242858c5a)))) (q (q (q (w 0x12541fc8e4685ab 0x1f6c19989ca867b 0x125616f83f985ea 0x24a43cbc81313e9) (w 0x20fc64a80f7028a 0x18b42498bd71376 0x19143b047d1850a 0x342c2be85c10b86)) (q (w 0x11f23f9c2f50fb6 0x9407b80450076 0x12ac25684af0fe6 0x1a9404084df09ee) (w 0x124c2c68285088a 0x1e5c705403b8fa2 0x3dc0a28be10282 0xa1424989f70076))) (q (q (w 0x51429c80888077 0x325407b8107023a 0x26ec01d84df0526 0xbd43ed853b0926) (w 0xee14286a50102 0xd14081891105d9 0x1df43248284808b 0xa4e01d855f1d56)) (q (w 0x1dd43ce878f0ef1 0x9409d877d050a 0x1a9401d82930ee2 0x111457f896a8277) (w 0xa4c09d879d0ef2 0xee142803b0d4a 0x163432c88a911dd 0x3f607e80248277))))))) (q (q (q (q (q (q (w 0x328c2ea82870185 0xa4e0088dda850b 0x98e314846f04c5 0x18fa153c017054d) (w 0x116012862d008a 0x172153c01b054d 0x30da02ec5531186 0xbd4203805d0856)) (q (w 0x18b41a281110142 0xaec040803b0f3a 0x40c1a282ed0c4e 0x2a143a8405d804a) (w 0x159c31b87b51826 0x2054050803b00ba 0x132c0c880450f3a 0x40c1a282ed0596))) (q (q (w 0xe64293405d804a 0x155c2158552880f 0x114247805c8857 0xdd4509888080bb) (w 0x225402e446f90e6 0xbf202ec0810076 0xbb415d837906ae 0x17431b83450206)) (q (w 0x9401d80810222 0x5c1494045808a 0x15616b805480bb 0x40e01d8129008a) (w 0x145c006892716c1 0x132e0718d3c8527 0x125615e849505fd 0x95229cc68d0cd1)))) (q (q (q (w 0x8bc0ec82991c6a 0x18de005886c84ab 0x1f6c09b813300ce 0xd4c08882bd05ea) (w 0x114040803b0a76 0x60624781808267 0xaf4265889b0929 0x18e231fc1990222)) (q (w 0x19662af86498c5a 0xec04085671129 0x1e5e32c87b48d4b 0x2f420c0c1811019) (w 0xbd43ed86dd0b52 0xaf408882ff0382 0x196632c88108fa3 0x25423f9c35916f5))) (q (q (w 0x1fcc3e8480b8dbe 0x19623f9c2bd0cde 0x15ec2be881d0a52 0x11401d80810fe6) (w 0x2042af88948cb3 0xd5c49747f38076 0x159c12a8d61137a 0x5e43f987b70ea6)) (q (w 0x1764050804505ae 0x204e32c803b0266 0x204c32c81810f6d 0x1a3c473842a8303) (w 0x11415e862d1c62 0x145c040803b0222 0x204c0c087970abe 0x379a0c0c5d90cb2))))) (q (q (q (q (w 0xb5c316825511ce 0x2040888045057a 0x60428c803b0bb2 0x1374278835e84ab) (w 0x9543dd86490f6a 0x604099803b008a 0x5a625781688267 0x1eec0c0878f0089)) (q (w 0x95431c87b484ab 0x35bc1ba42558c5a 0x284197846f054a 0x1140408aef0bb2) (w 0x4cc313861f0076 0xa9a099c18104aa 0x143c004847d07ee 0x95606f84c713c6))) (q (q (w 0x2415384571329 0x44426389e30a1e 0x1a3c24782550bb2 0x159c01d85d90102) (w 0x5a427b42558266 0x1ed4222878d09be 0x4440c087bb04aa 0xbd43ed803b008a)) (q (w 0x4ce09985670102 0x133a0b4c4b115f1 0x34f419880e1162e 0x2a2c4be866f0996) (w 0x1f6c0c081330332 0x20401d82bd05ea 0x38424a4133808a 0x60669e84cb0332)))) (q (q (q (w 0x40c09987f30651 0x4cc352832884ab 0x8cc58a435f8206 0x146c22282f50fb6) (w 0x1e469e84cb01c2 0x954412835f0f86 0xaf409983291072 0xec0888103008a)) (q (w 0x1e7441f41338102 0x2712081c1330206 0x158c2af88210996 0xbd43ed853b112a) (w 0x137c0998111057a 0x956040803b008a 0x4cc2b185670f7d 0xccc6e8866086bf))) (q (q (w 0x9541af88948857 0x204212ac03b0102 0x4cc316883103ee 0xaf433787d083ef) (w 0x22fc2d486dc88df 0xaf417a87db0cde 0x3c43248814892b 0x2082078c2550266)) (q (w 0x158c2af835f0302 0x11415e81f701e2 0x4cc040803b0222 0x2c2a01dc2550206) (w 0x113c6d04045898e 0x3c61a280248103 0x14e2081c3230ca9 0x2c1c6d041338f02)))))) (q (q (q (q (q (w 0x11d20c0c9e31502 0x220fbc36b1302 0x1dfc62c4255898e 0x1efc01d87b9091e) (w 0xbaa191c68f0266 0x1ee21a1c1b30686 0x4cc3df803b04be 0x92099c3230f6a)) (q (w 0x3dc3b24323913e 0xd7e5478024868b 0x132e03780e30269 0x18645438349013d) (w 0x350c5f844cf87b2 0xee632283b889bb 0x13bc37487350f29 0x2c740fa44ef886e))) (q (q (w 0x7d603780670776 0x1ba446786cf0171 0xb3616680248173 0x1f4a27bc6130855) (w 0x26f40b3455f9656 0x5ba2b1c0970f02 0xa8c0a8816504a6 0x28c06080c3009e)) (q (w 0x158c08080ef0e4e 0x13e04b87811742 0x41c1b284e71d11 0x133467f80808183) (w 0x138c26e40818d22 0x2d520b2c41f0a42 0x1ec43df808109ae 0x5940a34253898e)))) (q (q (q (w 0x306c1e28b13075a 0x2c9a0a3c6450892 0xeb4271839709ba 0x1afc381800b14f2) (w 0x107c0a3817d0d7a 0x4d407180e104a6 0x51e27687bb0f62 0x279c2c7833112c5)) (q (w 0xf4a0b2c645131e 0x23e42e184e3151a 0x5940d18ab90dc2 0x42c588869f0d96) (w 0x596322898f021e 0x1ba422486bd02f9 0x2c042718a8d0bd2 0x191420f88f90b86))) (q (q (w 0x12141cb8d128547 0x8b437c835d1096 0x1ef415f86428ac7 0x4e415185630662) (w 0x107c4c7816500de 0x43c08581110c8a 0x6fc53287b88547 0xa8a2b1c3071492)) (q (w 0x158c012816501c6 0x41c08887af06ca 0x59620f87bb0f62 0xe5c2468b1d0a09) (w 0x170c58085e88547 0xafc57787e68a0b 0x159e322898f0662 0xb04070814d01a5))))) (q (q (q (q (w 0x1a6c35b84e308fe 0x159c36e86e114f2 0x263c15183bb0a0a 0x107c62180670c8a) (w 0x536016883881a7 0x292a27fc3ab09fd 0x5b457d424d849a 0x5b643982ab02ee)) (q (w 0x222456884450199 0xd1c21f83c682ef 0x1604068848a8557 0xef434d854904f6) (w 0x165c5468bc90776 0x170c5808dcd0a0a 0x1a420f8645044e 0x34603c838700e2))) (q (q (w 0x10d426b8c391021 0x1dd45708b2d02fe 0x862113c0790bb2 0xcd437187b30dde) (w 0x2a3421f85bb143e 0x165c0bb869b068e 0x2a6c51a84ab044e 0x107c32280d105ce)) (q (w 0x1e41c3807100d2 0x36437c835c81a3 0xeec06686dd045a 0x121c42588f90912) (w 0x3441e8846309c6 0x34603c838700e2 0x920bbca750049 0x69c0124219869e)))) (q (q (q (w 0x89e4298024834f 0x92116c2eb0049 0xbb4012427b85de 0xbb6178802485d7) (w 0x92177c2f30049 0x3b401240ff81fe 0x6ae0d5802481db 0x92164c2c90049)) (q (w 0x6b401242cb8596 0x6ce0d98024835b 0x6e20dbc1b70049 0xb5c0de41b985ae) (w 0xbc61a88024837b 0x92179c9230049 0x26ac012434f996e 0xeee518802486a3))) (q (q (w 0x921dec9c30049 0x2bdc01244879532 0x18b650180248b1f 0x9231ccc450049) (w 0x329c01246439842 0x19663d480248c93 0x92330c88d0049 0x362c01246a59b1a)) (q (w 0x1b2e43f80248d6f 0x2d237cc9fb0049 0x41401240b585ae 0xce619c8024820b) (w 0x9202fc2d700bd 0x4c01242d7912e 0x17e62fc80248027 0x92381c84f0049)))))))) (q (q (q (q (q (q (w 0x107401240f981f2 0xdb61b68024883b 0x92279c4f30049 0x6c4012457f8afe) (w 0x10ee21d80248363 0x9201cc0390049 0x2b3c012426384c6 0xd0e1a180248e4f)) (q (w 0xf12012c5630049 0x1b5a2b1c4110b0a 0xf1239ac5d90c66 0xb923c7c2011aa2) (w 0x134415347978326 0xd64362479d8982 0x1ea66aa899a8d8b 0x13723dec0e31d15))) (q (q (w 0x19142c68d450bba 0xc545808d728f87 0x2a6c6a285e50bba 0x191454689df14de) (w 0x1f461dd85348bcb 0x12323f3c4911445 0x19d43f9cc9f10c2 0xee2409c111047e)) (q (w 0x179c17d481d9a16 0x20e66578a6e8bcf 0xccc0fd82491535 0x346438741fb8326) (w 0x926071812b0d36 0x28740f380eb0e55 0x7ac3f68279060e 0x47c18389ed00b2)))) (q (q (q (w 0x20643f6877d0922 0x266c5924059805a 0x11244ad875e909b 0x162427c7ab0bd2) (w 0xb44278059909a 0x213449e8058909b 0x9d401687ed1032 0x9941ad826904da)) (q (w 0x33cc283405986ae 0x213630e827a84d3 0x2faa2f3c1c90bcd 0x162c5fb41938326) (w 0x214e1fa859c909f 0x234a430c2951ad5 0x17a413ac27104ea 0x6644294863851a))) (q (q (w 0x214e1118ab919e2 0x1df22dfc28d0b7d 0x119c02e44bd897a 0x1504467405d88d2) (w 0x2424596887b0b0a 0xd6c25784ad0606 0xbd43ed8d61146a 0x9da2a0c11109be)) (q (w 0x4441818909166e 0x21e6071886d89be 0x21ea43fc0f314fd 0x17e418348818b76) (w 0x223626f8d7e9117 0x220244bc4df10f5 0x943df488189be 0x17e4321833917fe))))) (q (q (q (q (w 0x32ba012c7810592 0x1fcc11f84e515ae 0x1a243dc87bf0aba 0x943d7811109fe) (w 0x2a6c322866307ea 0x1edc59287b10f76 0x1a440c043398f6a 0x17e626385728303)) (q (w 0xe4c4fe806119b9 0x4d2344c0f70b96 0x251c0b28c1b134a 0x1a443df86890eca) (w 0x1d2459284ed0012 0x11da004c4c70bf2 0x11f41fb85f980ba 0x19d455b8d248f73))) (q (q (w 0x1ebc1dc827708f2 0x11d41d58ea7004a 0x19c06982a301fe 0x1eec0b2813500de) (w 0x241b584ed0f62 0x6043df8505083e 0x37c21a8b250c8a 0x96004805d068a)) (q (w 0x1d240c086890f7d 0x2652151c02508ae 0x115c151876502ca 0x1efc27680df004a) (w 0xdac3dc8b250302 0x38fc09d40258012 0x1744c084030f6e 0xdac23e847708ce)))) (q (q (q (w 0x2c940c087bf0012 0x3dc0b2876480bb 0x13743e184630912 0x107c27687b10f76) (w 0x17459281810f7e 0x135c0b284888277 0x13b407b85070eca 0x4ec3db81f708c2)) (q (w 0x241b583e907b2 0x9459281810f7e 0x14bc153405d80ba 0x940c0800900ba) (w 0x10fc0fa81368013 0x1b0452885eb02fa 0x161c36a82470b2a 0xee42e1847903a6))) (q (q (w 0x44418b84ff083e 0x1efc34889e0804b 0x1ec43c087bb004a 0x1ebc592832f09da) (w 0x9600484910eca 0x1394657824f15a5 0x17241cb821109c6 0x1eec3d78025075a)) (q (w 0x12443b284ed0f62 0x4da012cb250012 0x1eec12980d3028e 0x5c202ecb250996) (w 0x18640a9810117fe 0x7a45c340d389ce 0x2045b8837b09d2 0x41c0b287bf0d22)))))) (q (q (q (q (q (w 0x131c3e380d300ba 0x1d9459284ed0f02 0x941b280090922 0x4441ae4025865e) (w 0x2afc23186fd0912 0x21c4568405d919e 0x2c944ef805d02ca 0xeac1d387bb0f62)) (q (w 0x34e56b8d428103 0x191433183f50102 0x12443b280251536 0x1eec3d884ed164a) (w 0x34a040c009074e 0xfd427687b10f76 0xb8209dc6450cc6 0x1a443a7873b0bde))) (q (q (w 0x1ec43c087bf0f2a 0x2bbc19c414789da 0x1ebc09d81470ace 0xfd41118359063a) (w 0x9454d86450cc6 0x13b459284910eca 0xeb41d583a70f62 0x34c47c413b8012)) (q (w 0xfd41d3813b0102 0x9454d86450cc6 0x1eec3d884ed164a 0x1ec43dd86d28103) (w 0x1bd438c40d389da 0x444258813b86ba 0xfd406988f9091a 0x13b424887651536)))) (q (q (q (w 0x943318081114a 0x2659280090c8a 0x1ec43dd841f1a85 0x229454d83f509da) (w 0x2c9432280250cc6 0x103465c8602828f 0x1ebc6a18b870182 0x72c24683130b72)) (q (w 0x1a44069800913be 0x20445281470f7e 0x198c1fa858b0f02 0x2c940128a9b0c8a) (w 0x263dd87b109da 0x244258ad701a5 0x9454d866307ea 0x1f1a004cb250c8a))) (q (q (w 0xac3d7835d1572 0x1bdc6da8a970606 0x1ba460886d10fa6 0x1eec5a984ad0e1e) (w 0x212c1ed8a370f62 0x1ed426f864501e6 0x198a012cb250012 0x12b402e862b0662)) (q (w 0xeac1d68025119e 0x28dc68587b10f76 0x137c32280f31096 0x243da8b250b0a) (w 0x29fc12482e0804b 0x20421b8cbc8103 0x184c231810f0f8e 0x2424465848d0f5e))))) (q (q (w 0x137c1ed80f3004a 0x2c943d887bb0c8a 0x1a82012c0090f6a 0x274c1ba4047808e) (w 0x89c07882cb06f2 0x1e0426f884b06ae 0x1ed40168b250c66 0x20601287650012)) (q (w 0x13e2688459009d 0x12a43d7811f0dfd 0x1eec2ec841f0d26 0x1d9431987b10f02) (w 0x1ed426f884b06ae 0xc1964a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2150079035656319750811386629996548),(2,1324114369231257619),(4,123706333405224),(5,14499438108649850052614),(8,119860593524869),(9,127008962437172),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(18,92367097233433),(22,2072697),(28,1139543208755478580),(29,2040039),(33,3691061255),(34,15101264019),(35,15089756444153048276996),(37,247725470450524196),(39,1085480221413613608),(42,1139537709518725145),(43,13826056335),(44,558512880690389039),(46,1248992834102967775289789991289042485475917849),(47,139103724306485),(49,62127104729095),(50,22542136057863),(54,238713322386694149),(57,16980385975),(61,84122572824711),(64,92367097331752),(70,92369178460297),(71,1071984270166769830),(72,262470492037476332791513939984),(80,1966243),(82,71938096854073946101915783),(89,5192893613644031880426393366282390),(90,1139494275453984792),(91,68726725288027),(92,152464945569190125257500056596997529255976),(94,549493035374100503),(95,932341889620869256),(96,5111721868037169842034364654092312),(102,563012081197359145),(104,563012079720931337),(108,1787965339640979460),(109,5192915901400552931151704545722501),(115,2435204416456364179460),(116,1008890439170834528),(118,10000425012),(120,1548340),(121,563017030140936269),(122,8707894651363544899717),(124,846766900167876660),(126,10268876852),(127,10000310324),(129,138555311210685),(130,127558717841460),(132,32040334546334672830668825),(134,137454054760658),(139,103915527094324),(141,15503646855),(144,1040432131183157383),(145,8707908163813708087502),(151,170159960956067965043934930056443020632105),(153,16711483432),(157,1571790908461334574),(159,10939588632),(164,1270065678560739346),(166,8322490475),(171,986391135013683362),(175,8560320698772324827284),(180,12839496884085584511052),(181,138846172930059760117774951260976761077764),(182,990906280049918097),(187,118759873519668),(191,16107004001),(193,614090803484090946724596883473),(194,972870438513442949),(195,108309478973457),(199,1153045214430552198),(201,490921499461754888),(205,123314344747334449559617602),(207,486444291670253573),(209,10773348923201055662084),(210,3800466180028760268822),(211,95119098552372),(213,92919806599220),(214,125905424130100),(216,846771847970201652),(217,125905692565556),(219,125905155432500),(220,774711505958502453),(221,80273342496881),(222,1026915284114505781),(227,49268339290208368748470297),(229,6308716599),(230,56628540252207),(231,6912663559),(232,9076870068535266394318),(234,689132113358471247),(240,3910993502292410744876),(242,1153060607593316500),(245,1035923583082487942),(246,1035927981531652233),(248,563010983229317164),(252,76171182117838041390915780),(253,562979093499682854),(254,2072628),(258,67077122302031),(260,56631157579831),(261,1044962113653030967),(268,12684992564),(272,16980517033),(274,1459221260218761286),(276,108097937136992260),(278,103366039732276),(280,8254963734),(281,6510305302),(282,56631426015279),(285,4575269945379467411493),(287,1044962111304163353),(288,102266259734690),(289,30238247649287),(290,29140346839060),(292,1182071540700742911100902374766373612128714758),(293,16980090932),(294,508963385963290661),(296,68726725238854),(298,140752589619407),(300,1153025970024071330),(303,7584145505),(304,990895281846403185),(305,8744788131264694026292),(308,68010268698602288093405209),(311,15089733919008555704326),(313,55530035027973),(314,61026586763311),(315,3763559159640975679492),(316,84122774044726),(317,97867541938228),(318,1080963973040054326),(319,1107986124519972916),(320,1108012517094187151),(321,74357793388417197140459718),(322,8855513630054561226892),(327,831924723608170158329017245737),(329,74357498236007317306261637),(331,132506252140713),(335,990889235673391244),(336,1085488468354941076),(339,131956026753228),(340,15089733919009629536281),(341,563017031214538760),(343,9445746396615687331922),(354,262463237633895815541051154436),(355,14905252968024146075666),(356,12282388532),(357,12550823988),(358,12013690932),(361,7748474768760792842387),(362,1220660),(363,8597155631329501675572),(371,309519165997544756919495245870),(372,71939646596776409890603142),(373,103366039601204),(374,846774597487591476),(375,103365100077108),(376,139100905906228),(377,103366375276596),(386,1044961022799651021),(387,104465886920854),(391,61029539692607),(395,33539064520726),(397,4612172457768168833068),(400,797226204553945230),(401,115461875015732),(402,20273019110476881106567781597416210476),(403,539804124335290324980006101083),(404,138555176222816),(406,1022421581635739802),(410,3910984495093021786156),(411,51680737902599),(414,9445854485756463653017),(415,140749770604689),(416,139100905914530),(417,125906028175412),(419,68727664648261),(423,1107986123714625588),(424,1153025969084309556),(425,30239321489433),(426,727939572700690847966047551493),(431,103366039478324),(432,16040583293),(435,12819341474),(438,138546787590196),(440,16040648841),(447,1139543212245262498),(448,80273342496835),(449,4496498709),(450,32039854976033548816203815),(451,548888),(453,887298196832829572),(454,896305396087570564),(455,950348591616016516),(456,124804368744580),(459,8389238854),(461,1459221259950268420),(463,981903479848206469),(465,125358017388676),(473,56631157268487),(475,136905708339353),(477,124805576818740),(478,1026924081684217908),(484,2535571103424361456068473093734444),(485,1085481871016599694),(489,15053020595190753755202),(491,923326993851793540),(493,6308438035),(494,932334193106534532),(496,138851157778465059468564646103657614475270),(497,986377388634980484),(498,62128917299292),(499,123709890871459),(502,6241755206),(508,2535563662182935433296210846433284),(512,16980582625),(514,222108194734179),(515,59380406190085),(520,8389271631),(521,55530907574277),(524,495447641426616390),(526,138546787024920),(527,925775),(529,3800470668235157741577),(531,136905372770487),(532,16979877940),(533,563017027187785773),(536,113812205420694),(541,1134989028707237940),(545,454909196123938857),(549,62128916733969),(550,2271892347914856037619194541916176),(558,20771337619641134942900394858547036164),(566,122060489080974),(567,37782842833939806648868889),(579,77380587620358628872519732),(586,2535563661880814667870792604524569),(591,441403896880578610),(592,3763383518155996602388),(593,6174760986),(594,9445746394416664862917),(595,120409275154574),(596,2535563673064706822519151753879605),(601,191323345518685),(602,1067435032081506345),(603,1012718370452198892935925792772),(605,125351506649129),(606,9297843639466133823521),(607,7181492294),(612,18777495598732707341913596935089995780),(613,29138736037893),(614,1085491220154384592),(615,120406456533124),(618,61027593478166),(620,1343540),(622,2535581006945598193421143557898306),(631,20272998828069695564858565632446791746),(633,1031429328901144628),(635,563017029201076269),(638,53331481591816),(639,6912663577),(642,67077793251375),(650,218259904036963),(653,6510206984),(654,37782953708079925550268453),(656,4169441597750505553924),(658,68726255362056),(660,62129789829217),(662,103912238358629),(663,123709756735696),(668,16712081570),(670,68725785485359),(672,4612190480965791309849),(673,3691323399),(674,22541666254855),(676,56629546967087),(677,68726255534125),(678,12282282119),(679,563000534983155732),(680,112712559730836),(682,38487068172310),(684,454893802491289620),(687,1787985681344307209),(689,8389255176),(691,309519164410985141246384873478),(697,1013430876934627473),(700,32989308690452),(703,8560320693825529217076),(704,2474706541639984282934696663859250),(705,123616465454206472287305732),(706,8389255239),(707,262474118076930293647676858374),(708,8389279823),(711,1026941675413930036),(712,7584096288),(715,980482667179540401472563265577),(718,13429734148748914294828),(719,6912876623),(720,307042076661112988414421516332),(724,65965089389670053909351535265074847765),(725,136905774383158),(729,9335178533160573436052),(730,8855410017022669537412),(731,633901471333153050184327233708),(734,62129319985231),(735,508963388110790697),(740,6308683783),(741,15101100185),(743,11953940561512666038276),(745,131957436235982),(746,131957436039342),(747,77380144848956866030076110),(749,3468235611326302560260),(750,68726725271643),(751,7600914334117092573328),(753,136905372663977),(754,4612194985665668923458),(755,463909248687333417),(759,1002760449472265481337581019157),(760,495452588557721655),(764,990910679103406228),(765,1044962119425245281),(766,8117418661831949516936),(768,2150158270771006118239077379776518),(780,14698381460),(784,97314363203601),(789,563000535184474158),(790,140748361179188),(794,972861642084851847),(795,16948995721480942823127809714049687558),(796,120956615032884),(799,37782843027594590625800217),(801,125906027847732),(804,11342651444),(807,7010614017409712005261),(808,454892702577008665),(810,138555311210682),(812,17181941812),(816,12617670708),(819,71939609694265668510605484),(820,17181843618),(822,69219305189674169667272909),(823,562979093835259945),(824,18777495623487880944311470927076540420),(825,33854018585804027250196524),(830,9076838540034976759870),(831,423351560521695236),(832,1080948033208762500),(834,136901480038550),(842,1751936540138848260),(843,12617965744),(844,1751958533056086060),(845,1787965337157812228),(846,140750106255527),(847,1823994134176776196),(848,1842008532686258180),(849,72846304058976641062584484),(850,1085491217536663604),(851,16107348102),(852,3252501),(854,1992356458997481521156),(855,136905372393634),(856,68725651234869),(857,1040432130377367574),(859,1008887686834339892),(860,279806488733471972927843262508),(861,6752255997242900275270),(864,3318049),(865,3350817),(866,2150098845114873774626535595196422),(867,3219749),(868,262473513614020486333089488900),(869,135802303709236),(870,127005875339414),(872,3252519),(875,9150666050372171538449),(876,1769972931565568044),(877,2535563674272599466825920662413334),(878,1783483730447679532),(879,14352044320389790793794),(880,1819512527466643500),(881,1842030525603495980),(882,7969556451925133008937),(883,563003286044237904),(884,14499618272979467206722),(885,14794766178158820032578),(886,2213857015963320467462),(887,224307217989731),(888,6308683795),(889,56629412569113),(892,103366039642164),(897,138548733771828),(898,3252549),(899,3318085),(901,14942340130748496445506),(902,138554573168781),(903,14610298737421724516418),(904,548919),(905,262473817247639634066113314852),(906,3219805),(909,3318109),(911,563017031214661709),(912,138555177050236),(914,80273342496875),(915,120960776290356),(916,1026900988382969956),(917,1134987379439861884),(918,131951194325124),(922,1031390842704961553),(923,45082728497159),(924,819735405523927094),(927,1035908187637710950),(928,684627416702812184),(929,1008886589873487968),(931,1040435979809554582),(933,131949717823600),(940,100613703393377),(944,170161456479584663999728471862468642512942),(947,104465886683271),(949,11208024158),(950,1153060609002791128),(955,120958896709765),(959,14966202471),(961,68726255132717),(962,103915861745684),(963,74958714018894317625835545),(965,105015575674934),(966,68725987041360),(967,609138438938087785239549386760),(968,8892371100950639263949),(970,13503566162689428013134),(971,270245117720600596),(972,56631358840857),(974,16107937998),(975,62128917282907),(976,103914721648783),(977,8560329705972250779782),(978,2535563673064706714421764238442528),(980,119687825583422395744829465),(982,120958897053829),(985,486444289657053225),(990,238718270792998917),(994,1085494516407263385),(995,1499188),(996,454900949786730537),(997,68723033874452),(998,96765412622428),(999,37782842996071042568798252),(1000,8560320682279046381620),(1001,1787965337627672585),(1002,2535563673064706714419015123730457),(1003,8560329704324594188454),(1004,999908531435061383),(1005,1491011),(1006,2150098844208105591415719610859524),(1011,123705931014292),(1016,2150098844208105591415721020260358),(1017,1044962113451646998),(1018,1117012568181407864),(1020,7268841412844082880644),(1021,74356538820644808399437968),(1022,9150409303414520447096),(1023,37783470270965980770877486),(1025,88859811125191751070040070),(1027,1116972980930379896),(1028,8322490435),(1029,262473514794756239832709087236),(1033,1044962114592497689),(1038,4612194985665534378039),(1039,20605184021130399021559869065257959430),(1044,32039854976033546869858308),(1049,14905446623357811671084),(1051,283753167957860360),(1052,2535573579304956571697381873475628),(1053,140750106345637),(1057,6912983122),(1058,53331817521222),(1059,139105000063164),(1060,9150598490336890331256),(1061,8389378110),(1062,135800693096500),(1063,1085494519158571117),(1064,108313439240333),(1065,110016861775403971802210345),(1066,10939998260),(1067,6912983062),(1068,1071984270166614182),(1069,67077793439806),(1070,140750240465058),(1071,53327991848977),(1072,62125158727697),(1073,4169324478868675223593),(1074,6308651030),(1075,138003475005588),(1076,8191210149424137453713),(1077,34088551882774),(1078,436879403109261316),(1079,141303955292256),(1081,12819202210),(1082,60480052568134),(1083,843867),(1084,3578916077418901086229),(1085,7382745110),(1086,15570641059),(1087,2535603287145963954687948525903926),(1088,62129319976982),(1089,30240126828564),(1090,454896551404675113),(1091,745494),(1092,262470492037476332793191841836),(1093,8449433035761121411124),(1094,100612898087009),(1095,118760409899029),(1096,135255501365411),(1097,2535581007852477025574502607208514),(1098,1044962113652973593),(1099,7382769686),(1100,55528894136325),(1102,139102718148756),(1107,7584145506),(1110,508963389251592217),(1111,129757943210147),(1112,6510305342),(1116,30240126918697),(1117,17181941936),(1119,32989040254996),(1120,8389361724),(1122,454896551270432809),(1123,1008915730689867918),(1125,6510231622),(1126,62128917299232),(1127,2271904730338006202848682145497134),(1128,121502545199184),(1129,34088551882790),(1130,463926290647785513),(1131,4563738631),(1132,14942340130748362186818),(1133,76171182117838041390874820),(1134,139103590449315),(1135,6912983102),(1136,454892702644117542),(1137,563003286044147789),(1141,563012082606932016),(1142,32989040255012),(1144,56629412298759),(1145,548905),(1146,8855121781692070961176),(1147,2150170653798176453410861072367660),(1148,8389378095),(1151,508960088904769561),(1152,43985163067417),(1153,51681744576537),(1154,30240126844950),(1155,2150190453584401461496005454520324),(1156,53331012018201),(1157,8855256872091927494681),(1158,67627347927078),(1159,17181311138),(1161,508960090515251217),(1163,16711950519),(1165,8191178623127905386646),(1166,436871705521209361),(1167,38487470710809),(1170,6912983078),(1172,1134991228871409788),(1173,16779034843),(1176,130306959974522),(1177,8560320698771720159240),(1181,1787984033016807494),(1185,990895282383364229),(1186,1153060607593250978),(1188,8302016714654820188293),(1189,1013423728363749521),(1190,51132458410009),(1191,45084674809881),(1193,30238717452295),(1194,463924641380319239),(1196,13826056326),(1198,972892978166079548),(1199,103907540246564),(1200,138003474841748),(1202,1044961022799282309),(1204,62125561405457),(1205,6510313552),(1206,22542136057878),(1207,21442624430087),(1209,14765490323),(1210,53332622442513),(1211,125908847100037),(1212,22542136057876),(1214,454892702174330905),(1215,1126035161940942995),(1216,125908712800453),(1217,139103322210466),(1218,1499283),(1220,8154253593838028390533),(1222,563017031214735452),(1223,563017031214342189),(1224,84122707066889),(1228,67076719501380),(1229,26391030841369),(1233,1153054010859258061),(1235,140754200477921),(1236,60480052314134),(1239,10847149437784580079656),(1240,62127104729096),(1241,67077793439838),(1246,12685000866),(1247,8560329707622524969126),(1250,4132530091354407223300),(1252,33551491928950896100589612),(1254,130298906689572),(1256,508963387439767593),(1257,77682782186268939462779042),(1258,309518863655463439163103617068),(1260,140749770719394),(1261,67627347927110),(1262,12281765985),(1263,8389509214),(1264,140753663131810),(1265,140752589643992),(1266,123705326895237),(1269,1459221260285812740),(1272,135804182798469),(1273,1121528813736173784),(1274,990910675546087557),(1276,6510313551),(1278,62126970511368),(1279,62126970707985),(1280,1085495064887869604),(1282,1076480171736342663),(1283,8781474434586324025489),(1284,139104395649186),(1286,127005875388591),(1287,140754199961753),(1288,563008233846571060),(1291,436871705521192977),(1292,454892702778163205),(1296,56631627161607),(1299,116011228913830),(1300,1031448024223162516),(1301,68727060881502),(1303,108309479432200),(1306,8389492828),(1307,8389402671),(1311,1139543211641258146),(1312,7382818854),(1314,486444289657118765),(1315,62129319575569),(1317,62129655570480),(1318,122058073038998),(1320,62129655119889),(1321,990895283188695173),(1322,56631627399206),(1323,6913040422),(1324,131957436039359),(1326,9298239956233342033961),(1327,8855473062466562695209),(1328,8855464055267173736489),(1329,140749300924578),(1331,1085481869137510536),(1332,32038969451244421304885268),(1333,12282282134),(1334,118759537975444),(1335,8389509182),(1336,549499634591744047),(1342,22542538678277),(1344,132506252411085),(1346,508929300297359377),(1347,14698053772),(1348,936845489248239751),(1349,4612194980714644938793),(1352,26391030702085),(1353,563009333827960868),(1355,62128917086216),(1357,8389492796),(1358,102266460979345),(1359,14647012062339038109700),(1360,12617908287),(1362,1139540462862303411),(1363,1130538759152394406),(1364,463901001544704022),(1366,29139474259987),(1367,2068969203979667413389927084244996),(1368,135252212474006),(1369,1116971880478351369),(1371,4161200147),(1372,68723436593188),(1373,135252212596886),(1374,16980517026),(1375,123314566148802327588995138),(1376,68723168157741),(1377,999903580948406407),(1378,1026918033095172228),(1379,37480611536681379444654146),(1381,26391030824985),(1382,16980590828),(1384,20771479608896829021816516559608692782),(1388,30239925542919),(1389,9076622340864987152546),(1390,12282282137),(1392,7584178256),(1393,56631627276329),(1395,62129655570512),(1397,138553766846531),(1398,16912310332),(1399,68727060865084),(1400,9298276037813631156400),(1401,81917307592729),(1402,990895283725615249),(1404,8389484636),(1408,8187682863),(1409,9445818447610508075117),(1410,81915763957768),(1412,103365905195102),(1414,486444287844851717),(1416,1842008533156159492),(1418,2150185509078795483451944245198852),(1420,8560320695475333529748),(1421,463924091624431641),(1424,1139548160517324962),(1425,454917440850272261),(1426,92367299223592),(1427,1459221259547115524),(1428,55531578957860),(1429,6912417811),(1431,7584145502),(1432,76170738909494743635664913),(1438,108312969494662),(1439,53330877554705),(1441,62129655373895),(1443,901258132033129809413424119852),(1448,90712930852872),(1449,7584096348),(1451,12818792542),(1452,16980582553),(1453,7382483003),(1455,2271899778577775274351287710793772),(1457,8892375605650314944687),(1459,43985028849689),(1460,123615100264526885496700934),(1464,1153054008510218385),(1467,1026939476390346884),(1469,34088551882777),(1471,14942340134597927993410),(1472,14610298741271156064322),(1474,16039788606),(1475,132503634845858),(1477,14832083052),(1486,990904630581035153),(1487,936845491261546636),(1490,792713258406576263),(1491,17181941996),(1492,9076653868811559952485),(1493,68726255534157),(1498,32040076413534074168787010),(1499,56631426162767),(1500,98414478770258),(1501,936845489248256133),(1502,17181942010),(1508,563012083211083824),(1510,463909248217456665),(1512,30239321432084),(1516,508966138030718993),(1517,118758598451335),(1519,463904850171043881),(1520,118757524668551),(1523,9335178522162772713645),(1527,222657547345936),(1528,68727060865116),(1531,1085497268072390820),(1533,84122707042437),(1539,17181196433),(1543,1787968089158205444),(1544,262471701406026817888745365508),(1548,855787295776981137),(1551,62127104794641),(1553,68725987041312),(1554,7382818914),(1556,1121520017173348568),(1557,56628540153881),(1558,252559717282696764445979361284),(1560,140754200477849),(1561,990873288190853190),(1562,1121520017173348505),(1565,9445818456959444811921),(1568,140752589668560),(1569,548886),(1572,9445746394416597680278),(1574,77380144830941916288123055),(1577,1835075),(1581,136904768757913),(1584,72846340682231216505757705),(1586,108099036849946628),(1588,30238717452296),(1589,1040435979809603719),(1590,103365905580194),(1591,62129655062545),(1595,122058542628887),(1597,1085491220020134096),(1599,14905446627756126617644),(1602,1153060607324987597),(1604,1135039063399170237),(1608,1117020816129425449),(1610,14496768150),(1612,6912884758),(1615,51680737804310),(1616,1013422626436186257),(1618,3691298835),(1620,1040435979809603750),(1621,7584145509),(1622,170161456337575601869779096912309474443270),(1623,262470492037476332793527459884),(1624,62129319632937),(1629,563017031214538822),(1633,139104396083420),(1635,51681207705622),(1638,17181409463),(1642,563017029805056045),(1644,563000534513369133),(1647,17614319710183555543598510614759227398),(1650,103365905170526),(1651,103365905195105),(1652,68727060881505),(1653,1008890439305035872),(1656,68726724976693),(1658,8412706208290927378564),(1660,140754200363161),(1662,563012082607030308),(1663,1153054010859307213),(1664,62127776063527),(1665,140750240579633),(1667,60480052191273),(1669,8389509217),(1671,901211),(1672,60477300727830),(1673,32040039443471537401085996),(1674,8707854109071898083473),(1675,124809335308436),(1679,131956831281231),(1680,1121528263174127640),(1681,1116976830362067064),(1682,252559716987521837668862312452),(1688,262460819745340580137078677510),(1689,62129789739056),(1693,6510207044),(1694,454892702778335252),(1696,130306893258900),(1697,32040076413534073967444034),(1698,67077793480783),(1699,671823),(1701,450414394603044935),(1703,68727060881470),(1706,14610330271413866733609),(1707,454892702644117512),(1708,454892702644117529),(1709,7382818910),(1712,8389402686),(1715,279807395833728110513388732462),(1716,16510279843),(1718,13826056329),(1723,74357719601440902302277839),(1726,463901001746030617),(1727,100612898087006),(1728,62129789599789),(1729,122406764799269410116354052),(1731,1085497268072390852),(1737,8388993063),(1740,1035947774888738918),(1744,981897982156013608),(1746,563012082606833700),(1750,105015642783906),(1751,18777495598732707489532599266479063046),(1755,135804451586196),(1757,1108010315655078054),(1759,7584145430),(1763,1130507972356915350),(1766,67077793103919),(1767,51132458631176),(1770,132506252140706),(1775,9445818437715709345954),(1776,1116993323036344440),(1779,74357793388417197140197542),(1786,6913007671),(1787,1116976830361927800),(1788,1117016417612955768),(1793,9445872502353861918882),(1800,67077793480751),(1804,74961592098329422048968824),(1805,1044962114592628775),(1807,16039788566),(1809,1121531562515169449),(1822,9150661540731674001528),(1824,4575269946479180365861),(1828,60480051945479),(1835,53330877685777),(1836,508960088904769553),(1843,837764099563708551),(1845,140749770711193),(1849,508967235126427693),(1851,74961518311344329976873080),(1852,118759537975432),(1857,22541666271252),(1863,9445746397716005118097),(1864,77380403053827703516528760),(1867,124807321936022),(1869,1130524462682316933),(1875,125358352932996),(1878,139104933036264),(1879,1459221261091119108)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2677677 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e646782090171 0x25ac25680c103aa 0xb43d887bb088e 0x943b280f70102) (w 0x3cc4258a371a16 0x243da84df0c8a 0x41c32740d3964a 0x36842468619150e)) (q (w 0x3dc3c0840d074e 0x19ca0a3c0250eca 0x210c66a86630632 0x2e423184ad0946) (w 0x1eec3df804f028e 0x28dc68580810f62 0x212c1ab864501e6 0x13e59280090f6a))) (q (q (w 0x13c5a984ad0181 0x204012802d164a 0x1d2400487b509be 0x14f4458400981a6) (w 0x1cc45af869916fe 0x19742ce89f90e5e 0x13e13a8678804b 0x1f02040c4d11739)) (q (w 0x1c9a004c0090266 0x99c48640b9898e 0x12443540c19602 0x93c52240d391a6) (w 0x51e2748e8e8267 0x5963fa803b1b31 0xb420087a71579 0x60405089828303)))) (q (q (q (w 0x36fc41640a1898a 0x74e2128d768303 0x117a027c35b009d 0x60a0eac3df07b2) (w 0x24ea0c1c1ef0c66 0x10620f4c70f089a 0x7d620885c509ca 0xf1c1df8021008d)) (q (w 0xd6c5608c7e808f 0x82621885de83ef 0xbaa108c21d0011 0x6b4004421d8c4e) (w 0x89e09f879a835b 0x6c2129c2cd04f5 0x6dc07c41b18432 0x1a4c5c38ce481f3))) (q (q (w 0x1e9c37c82cb1076 0x191426f84ed05de 0x6de40b81fd1082 0x6fc029855b101d) (w 0xbec09e8ae30b72 0x20343a1811d14de 0xaec1668d610fbe 0x6c434b821d0d96)) (q (w 0x241ba83570366 0xbbc0c48c6d034e 0x2b1437c802d0e06 0xb4349421985de) (w 0x31b41bc82cb170e 0x8640d984f305d6 0x6ce32482ef0312 0xde401683bd13a5))))) (q (q (q (q (w 0x6c407c887318da 0xbbc0c486490366 0x124c16b40f9836e 0x1be431486cb076e) (w 0x6ce71180088363 0x3e20bbc49102ed 0x3e607881770362 0x5de27284111865)) (q (w 0x1cd4528858d1019 0x1fc00441b1852a 0x3e607e80f880ff 0x3f615e8aa90011) (w 0x1a340dbc25f107d 0x866194803b105e 0x2094442832f13c1 0x20fc2f185690012))) (q (q (w 0x283c67c87ed04be 0x20bc19484930432 0x4a401d822701f2 0x72426f89248433) (w 0x8665ac8218843b 0x3ac07d8bdb0e59 0x2f842da40fb8926 0x3ec133c493030a)) (q (w 0x1d9c07440fb8bb2 0x124c3ef8a6d1cf2 0xa9c13c8c4884eb 0x30d419e89f10972) (w 0x135c13a868f134e 0x8646a78a2b06ae 0x2465885d90926 0x8642dd8d0b01f6)))) (q (q (q (w 0x137c46889f481f7 0x325422281190e7e 0x3ec07b8be1028a 0x1a0210cc4930076) (w 0x269c4f8826717b6 0x592133c4930d1e 0x99c2b882550cda 0x1a3c4d3861b13c6)) (q (w 0x3ec10c880f18b6 0x124c319803b0bb2 0x89c29c882a81f7 0x59607d81290076) (w 0x124c07b89f116ed 0x33e42b48c310c36 0x61407e42198d1a 0x46408e87e90e5a))) (q (q (w 0x325407b8107023e 0x59407d849301f2 0x3dc3f340fb8432 0x27ac2418dae81fb) (w 0x218c38089050872 0x664001869507f2 0x119415e8ad9032e 0xf0a08ec33108c6)) (q (w 0x1c401482ab11b2 0x220c02582290dc2 0x118c3768331023a 0x2b641c3860b08ca) (w 0x1c2a08ec2bd0cde 0xe9c21f86150c8e 0xf0c1e38da50dde 0x1c453e80290392)))))) (q (q (q (q (q (w 0x26342ee871282cb 0x191430a86ef0b1a 0x1bc42458c99082a 0x1b8c0b2869b01b2) (w 0x12c55c86dd0dc2 0xaf43378ad91106 0x1454322861482cb 0x6160cc82bd0dba)) (q (w 0x2a6c67882dd14d1 0xeac4078bf70b16 0x64440882f50fb6 0x234a10cc199101a) (w 0x1c0459381f30d8a 0x122c089869503e7 0x1f6c0cb81990432 0xaf456c881105ea))) (q (q (w 0x2aa453e80d884ab 0x99e17a87db0392 0xf2451a82510961 0x20443718723072e) (w 0x1bbc2cc87b284a3 0x2afc23f83470c2a 0x94432283a70f2a 0x1b8c36e873d04ce)) (q (w 0x1f6c441804b1572 0x19bc2ec881105ea 0x8640f9404b857a 0x66412a84650d2a) (w 0x1f6c56c804b032e 0x12e15e881105ea 0x19ca0f9c31516b5 0x1646e642198836)))) (q (q (q (w 0x9562c98ae684a3 0x34c133c02718c9 0x9e63fc85ca84eb 0x5da151c2d502cd) (w 0x343c5da4177874e 0x15742c58813146a 0x9ea16bc79b17ee 0x103c16b8729038e)) (q (w 0x2f445b383c301be 0x1c943968c2b00f2 0x2cf41c980090702 0x71e276838b031a) (w 0xd5c26b86910165 0x1e6c2b2823f0fe6 0x4a408884ff024e 0x2ce39c82370e5a))) (q (q (w 0x49e3b1849118f5 0x1ce409380b3038d 0x1cac1fb83ff07b2 0x2ce396838b0142) (w 0x62c0c68ca9044d 0x1bcc654879a824f 0x62c0c68365024e 0x22093c2970012)) (q (w 0x8de113873f0de6 0xe2c1c981270165 0xeac1e040b38e5a 0xba4113873f00ea) (w 0xe4c1c888af0bda 0xe8c21a838b0316 0x1cb422d801d0166 0x15ac2ae8236824f))))) (q (q (q (q (w 0x1cb41d18127046f 0x49e059838b0726 0xe2c1c982370e59 0xeac4df879a846f) (w 0x71c3c4891f074a 0xe2c0c583930012 0x2804050872b046e 0x1cb41c5818b167a)) (q (w 0x1f5c1f341c7846e 0x1244287850d094a 0x8dc0e38763044e 0x1cb4348838b0316) (w 0x2ce05983a3024e 0x247c0048c610785 0x155c59f83a5003a 0x2cf41c983910e5a))) (q (q (w 0x2cc3a1838b0316 0x89c2b2887c824f 0x395c040801c838f 0x1f2407b832f0746) (w 0x71c00480b30e86 0x21541c987290e5a 0x720e3c38b0ec6 0x22c2018b3f14ce)) (q (w 0x1cb40f783a31d4e 0x4a405987430726 0x225439c408b838e 0xeac3cd85650f46) (w 0xe4406380610786 0x22c00482b30716 0x742018ea70e5a 0x1d0c0e38393167e)))) (q (q (q (w 0x11a045c3a30166 0xb641e98581019e 0x2a6c25784ad09de 0x19144cc858b146a) (w 0x4fc113885517ee 0x1ce2023c5190ec6 0x49c2c586310a82 0x6ec396855d17ee)) (q (w 0x2cc3a1808b167a 0x1f4c47886a0824f 0x1c3c17680e101c6 0x12bc256832f07a6) (w 0x19141028a351536 0x49c39f858b01be 0x22c39681bb008e 0x2cf40c680b30e86))) (q (q (w 0xe2c39283810726 0x63459e827a827f 0x33545a3418d8716 0x1ccc1e984ad0c8e) (w 0x63407080e30d42 0x2d9c1d483af087a 0x22bc2b58009123e 0x11c093873f027e)) (q (w 0x1c940dd872d01be 0x1d0c59e83930702 0xe2c04585190166 0x15ac5b38008808f) (w 0x162c01288af07de 0x153c1998331146a 0xe0439281bb0e5a 0xe4c045838b0a32))))))) (q (q (q (q (q (q (w 0x25e2012c0b30e86 0xf1a093cb6709ea 0x85c030813909ea 0x49c004856b056a) (w 0x62c59e872d004a 0x22c1c58b3f003a 0x9605987430726 0x9601282d50319)) (q (w 0x12bc2568a371111 0x26642c58a3519e2 0x21545fb86450f96 0x11c0128763044e) (w 0xe4c1c087250e5a 0x1d0c045838b167a 0x134c66140258166 0x1cb401287ab0b46))) (q (q (w 0x1cb2012c08b0716 0x792023c72b0442 0x134c32c8ba7096a 0x1a1c01288dd0e52) (w 0x1cac02380090e5a 0x11e395872d157a 0x55a02ac12900a9 0x4041cf408b847a)) (q (w 0xe621480388167 0x2b6a093c3d50f21 0x15f446741398592 0x55e2bd8b5e827f) (w 0x193a0c6c0931311 0x9ac06041c786ce 0x79624c83268183 0x7d210bc3690ff5)))) (q (q (q (w 0x65c00141f58762 0x8861e789d48007 0x2211bc56f0011 0x69c004423d854a) (w 0x9ae14c8008834f 0x2214bc2b10011 0x15b400442998566 0xac62b58008854b)) (q (w 0x22159c5610011 0xad400442d78aca 0xa7614e8008856b 0x2214dc29b0011) (w 0x21c004420f841e 0x2160428008810f 0x22041c0830011 0x6ac004407d80fa))) (q (q (w 0x83610680088357 0x220ebc1d70011 0x77c00441d983b2 0x7760ee800883bf) (w 0x220d4c1a90011 0x81c00441af835e 0x76e0ed8008840f 0x2210ac2150011)) (q (w 0x86c00442138426 0x7ae0f781ea8013 0x2320dcc1ef0371 0x7bc15c408d83de) (w 0xae60f785768437 0x15c216cc1ef0ae9 0x7bc04442e983de 0x7be2ec86d68113))))) (q (q (q (q (w 0x2a6a0c1c5d90305 0x14d20c9c3330326 0x9740dc42ed835a 0x155a17dc5310a6a) (w 0x171c538430383ba 0xc7615885348633 0x62c11382d70429 0x2842113c1290312)) (q (w 0x1d0c191872509be 0x940238189071e 0xc9e1978c6c8647 0x99e4768267117d) (w 0x3262067c0cf0451 0x23b40d080cf04ce 0x144c15e8955117e 0x199402340cf8252))) (q (q (w 0x3dc23d84ab064e 0x6a42c5838f0532 0xac418e85310312 0x99e1c880250e5a) (w 0x11c14c84df0f99 0x12ac4b543278e5a 0xce61c7802508f6 0xcf600e844701ee)) (q (w 0xcc419381e51111 0xf5c01287250702 0x2eac18c854b07ba 0x11c32282050a26) (w 0x1ce20f2c2670e52 0x1cfc0f280cf0eb2 0x33e1338729008e 0x31c04a81bd0421)))) (q (q (q (w 0x21c07b8339086a 0x33c16b833d056a 0x89a067c2670e5a 0x172c3a141bd8532) (w 0x1cb40de80cf03cb 0x1cdc11440cf804a 0xb9430982c10052 0x4a40cc88c50f92)) (q (w 0x277410e8738837b 0x9417d855d0e7e 0x794067872d0722 0x942e541e5804a) (w 0x23544ee8738844f 0x89c3a181e50e52 0x27e409f4267819e 0x148a15aca930b32))) (q (q (w 0x19cc32e8d470c1e 0x28dc6858221056a 0x6f455c833304ce 0x1c941c082270e86) (w 0x1ca40cc80470376 0x33e07c80cf03ca 0xc0a0f2c2b105d9 0x12422e42278c62)) (q (w 0x25f43288d571572 0xc1a133c0790332 0x4ac36d42b583ba 0x13c44ef43038ab2) (w 0xa641be43198b72 0x1ce40cc8365064f 0xce639688bf05ca 0xd5c1b28b7b0e71)))))) (q (q (q (q (q (w 0xa6219ec0cf0e82 0xcbc1bd828b1ab2 0x33c3a0872d0672 0x17dc29b4339867a) (w 0xa6415682fb0372 0x14dc2c58a9a855b 0xdec19782e50322 0xcf419c8729055a)) (q (w 0x1a440238391004a 0x2c0c4ef43398e5a 0x2dc426b832f1536 0x11c22d82b71876) (w 0xa621a2c72d0d22 0xdf21b3c28b1aae 0x1d41b3872d0d22 0x1ca419e8345003a))) (q (q (w 0x7606787410e5a 0x1a8c2fa82af0e7d 0x6240c585350a6e 0x7423d8461071e) (w 0x943968691031e 0x131c19c80df0722 0xd742d48882803b 0x62e36e86d90dee)) (q (w 0x38c3098d830df5 0x2b043e5842b06ba 0x212c1ed8a370316 0x33c3a0864509be) (w 0x11c55c83810e4a 0x10aa0c5c01d0e86 0x2c36c810f10ca 0x38c436835d0dee)))) (q (q (q (w 0x137c4258a370c8a 0x220c3e581e08017 0x28dc55c818b0016 0x743a184df1096) (w 0x1c9402380cf0e82 0x43c432400b8702 0x11f20c5c2e10fba 0x12ac0c580df092e)) (q (w 0x6841ba832f1182 0xa6418e8729033a 0x18cc1c880250e5a 0x137c4258357146e) (w 0x1d0c02383810e4a 0x6440678741003a 0xab42f9837c8317 0x66439482fb0a6e))) (q (q (w 0xd5c00581910316 0x9439684df1096 0x743a180470722 0x18bc55886ae8017) (w 0x24242468739020e 0xeac06787410e5a 0x201c26f803b0e7e 0x2e00e87430016)) (q (w 0x17fc2db825d0429 0x7652b85b9037e 0x1ca414c868d1a16 0x94396823703ca) (w 0x2c02386570722 0x1d04615803b0e7e 0x62e01d873f019e 0x1a2c61582370c81))))) (q (q (q (q (w 0x1cb40c58743091e 0xec39f80cf0e82 0x63e00587c68317 0x62e403818b0e72) (w 0x18c411388910719 0x97639682d70722 0x1d0c156c691064d 0x1ce411f889506ae)) (q (w 0x1d0439682d704ba 0x13542aa423f819e 0x144c61283ab0222 0xf4c35584b684bb) (w 0xf145db88770dd6 0x2eac139825d0846 0x1c941c083ab1656 0x8fc39f85130016))) (q (q (w 0x8fe02380cf0e82 0x45c35283230459 0x1cb43188a0d1ad2 0x45e00587390592) (w 0x2cac0fa887719bd 0x45c39f85131442 0x1c941c080790a4a 0x8fc02380cf0e82)) (q (w 0x105c02e41178e52 0x342c48480f30396 0x191426f8d61146e 0x8b65d5813e80bb) (w 0x139427182710c22 0x331c688830105fa 0x44402381bb0702 0x33c3a0823f1856)))) (q (q (q (w 0x183c231822c84bb 0x19d42468489074e 0x44402381bb0702 0x6ee1ad80cf0e82) (w 0xd1c54d81330669 0x2b2a116c6450b32 0x8b46898783032a 0xd6c1ac81bb13be)) (q (w 0x8fc08b8c2b04ba 0x11c00587250702 0x45e39480cf0e82 0x6241c78b8b08f5) (w 0x361c2ae858b0a6a 0x30ac5e8873f01be 0x45c0f2818f0e72 0xe4406787410016))) (q (q (w 0x96023872d004a 0x1341d584cb1a49 0x33e0548172808f 0x45e01d80fb0ee5) (w 0x5ce03b82951aad 0x36b44ac805b0e8d 0xac4303405b844e 0x229a0c4c2990d22)) (q (w 0x2acc4d8418f8a22 0x63c09141958eba 0x20f441683d907aa 0x123c20483fd0312) (w 0x6240c7883c8377 0x796247840907fa 0x14dc10781a914c5 0xe7441687a703ca)))))))) (q (q (q (q (q (q (q (w 0x7960dd848f0812 0xdd40ad8c771b7d 0x14dc10781a910e6 0x20f428081bb0f4e) (w 0x20b420483fd0312 0x63c24781e5073a 0xff40c4883d105a 0x5c20c7c48f0812)) (q (w 0x3543d388730efe 0x11a423d80d581ae 0x16942d88025107a 0x31c205808300fa) (w 0x130c1ce829708ae 0x16940c440d7891e 0x63c20541bb88aa 0x6520c7c39d0986))) (q (q (w 0x1dec1ec818f1092 0x20f441683ab0922 0x6520c7c48f0376 0x1c3406b882d0756) (w 0x6ec41e818f0b5a 0x123c41684910ef6 0x222c05181ea81af 0x14046f08a4d02ea)) (q (w 0x1e9c16483510c86 0x12443bd8c2b0fd6 0x920c7c48f105a 0xa7c54440d581aa) (w 0xbec68b80d50377 0xbc58c40d58f4e 0xa2c525402f8062 0x63c06a802f018e)))) (q (q (q (w 0x30ac3f587a71b5a 0x123c41684910ef6 0x16c441e82d9032a 0x162c2d283fb0e1a) (w 0x30ac3f580730756 0x20b4248877b01ae 0xbe24784c3073a 0xc601a81b90f8d)) (q (w 0x5740ac832d1bbd 0x36b401885371a2e 0x1154205809d0d22 0xeac3d38195107a) (w 0x1dec06b8c2b0fd6 0x130c1ce882d0922 0x3452018c02f091e 0xe74017803108ae))) (q (q (w 0x1c24593402f8986 0x1c2421c82248063 0x19c3e986a10e1e 0xa6c5cf406f80de) (w 0x2766f0830680e7 0xbc0098c690fd5 0x123c248877b00f2 0x35e1a9877a81ab)) (q (w 0x6fc2808d031335 0x19541958dc702e2 0x1ea2081c3650206 0x3d20acc8350626) (w 0x1a6c0ac82410b62 0x79c0f18025003e 0x20143d3839d037e 0x25fc1ec8127107a))))) (q (q (q (q (w 0x11ea07ac5170c62 0x3d41888629160a 0x43c08583650206 0x1fac3188079020e) (w 0x1dec06a805501ae 0xbc261839d0922 0x1e409b848f07b2 0x35624784910ef6)) (q (w 0x220c06f895f02cd 0x16c40c8805b0fd6 0xbb429a85ad0e1a 0xf5406a82b30246) (w 0x123c261839d0f4e 0xbc28b83d9024e 0x1c241d285ce81ab 0x1040ef86a10aae))) (q (q (w 0x11ec30d8469071e 0x37c09880e301c2 0x20143d382bd05c6 0x35c02d87ea81af) (w 0x14d42d88191035e 0xf54159812305da 0x1e9c1ce851907d2 0x378206bc51707b2)) (q (w 0x6ec01240f58202 0x123c3d38103930a 0x48c637875c8247 0x49c41e840b0b16) (w 0x1dec06a80d707b2 0x123c261839d0922 0x96c0dc4123805e 0x145c09184090a6e)))) (q (q (q (w 0x1dec01780d501ae 0x130c1ce848f0922 0x102401a85368247 0x234080803e82b3) (w 0xcec1428666807f 0xf6409383d50eee 0x145c0ac840b0b62 0xa0a046c39d0986)) (q (w 0x102c046803f0a56 0x48c006895902b2 0xf64093851707aa 0x12443bd80d501ae) (w 0x18c424784c3073a 0xa545a8400d805e 0x21241fd875d0a6e 0x20f428b800d007f))) (q (q (w 0x35c03c83d9024e 0xe74248877b01aa 0x36247802f0986 0xfe03c83d9007d) (w 0x102c12d80350371 0xcbc54d40358a6e 0x1c342c5884102ce 0x1fac01f803515e6)) (q (w 0x20f428b8055001a 0x35406b83d9024e 0x1dec261839d005e 0x1dea006c48f0922) (w 0x3c40b3403595e6 0x49c2d6870d006a 0x1dec06a80d707b2 0x3400987eb0922)))))) (q (q (q (q (q (w 0x4e261848f005e 0x49c41e80970f0d 0x1dec06a80d707b2 0x14dc0c8848f0922) (w 0x4c205802f0a2e 0xa8a009c39d0986 0x3400983fd01e2 0x14fc482400d8986)) (q (w 0x4e3078111129e 0x9e2017c08513c9 0x3dc64a81450066 0x9201ac4910b96) (w 0x78c0f3824102aa 0x38c3f88566807f 0x1df202ac3310002 0x189c33e408d805a))) (q (q (w 0x41c183830d06ae 0x35631881dd0d66 0x2ae417080270345 0x1b1c36c8331057e) (w 0x241c0248aae81af 0x34f444c81350582 0x1264be80790332 0x2abc2f0804d1201)) (q (w 0x1e430889070a46 0x12407180e112fa 0x1260cc8acb0522 0x1d841ab85dd1095) (w 0x1634155837b1a8a 0xb440c86930c8a 0xa2c02488c5065e 0x1fbc03c86511596)))) (q (q (q (w 0x66440a86331022 0x48e19781628093 0x11f2093c15505a5 0x25920aac4d1073a) (w 0x5661598517035e 0x53c0a88e670315 0x9fa0aec17102ea 0x17c453741718f26)) (q (w 0x1f7c56083ab03e2 0x3ec40b802d1032 0x81c499417581f2 0x203409e8061041a) (w 0x6fc0ed8a5501d2 0xd9408f8e97060e 0x2c9a0bac1750756 0xc1c03081bf14aa))) (q (q (w 0x1c141b2811f027a 0xeac1cb88770e1e 0x205c016881903ea 0x18640887ef01f6) (w 0x80c0e2828f1111 0x1c455c81ff078a 0x204436f8717032e 0x3dc030418f8fde)) (q (w 0xeac43b8397031e 0x5d4016881903ea 0x18607c80fb102e 0x1b1434f807103fd) (w 0x73c5ef8ca503ee 0x5d403087df0392 0x206440887ef01f2 0x18607d8817005a))))) (q (q (q (q (w 0x203c0bac1dd15b9 0x18c40b8418f80c2 0x26420b8c061101e 0x6fc0f381ff01d2) (w 0x184407811f14d6 0x5c60c781710332 0xe8429b893108f5 0xb443a181b501d2)) (q (w 0xb440c86450c52 0x1b340b8880d0a2e 0x205c08f8a6b03ce 0x2aec030880f01f6) (w 0x1844078631023e 0xcc455b8cac81d3 0xaf432281cb06b2 0x1bbc08e861482e3))) (q (q (w 0x205420f81710dc6 0x20443f7804b0a86 0xaf456080610252 0x191407487df009e) (w 0x3ec40b802d1032 0x904140816e8097 0x3740af861d10e6 0x1d0c234814f024e)) (q (w 0x33ac07b813d00fe 0x1e4c02582b302b2 0x18440785170a32 0x684203404b81f2) (w 0x12c40680050d3e 0x1b4437080610fde 0x2044322804f0dba 0x206407487df1582)))) (q (q (q (w 0x49e07d8817005a 0x2c345948d130cfd 0x197c09385590332 0x2044322804f0252) (w 0x12c40687ef1582 0x3a43ef802d1032 0x1e52093c0fb102e 0x19142cc858d1a26)) (q (w 0x9020b8c6e30e7a 0x54404c837504d6 0x48c0b3874306ae 0x34c56c80f712e6) (w 0x12ac19781270082 0x1e4c0b8865f1536 0x2b04025880d1022 0x1fbc322804f057a))) (q (q (w 0x205c016881900c2 0x18607487df01f6 0x36450c81a11645 0x13942c2860f091a) (w 0x204436e80610b12 0xaf4560804b101a 0x1f7c3f78645009e 0x205c016881901d2)) (q (w 0x34c656404b81f6 0xd6419884e5156e 0x1fbc15e804b0396 0x3a43ef86451022) (w 0x3ec40b802d1032 0xb5c004404b81f2 0x9c4470406183ba 0x220a074c28d1792))))))) (q (q (q (q (q (q (w 0x592015c02b0052 0xcc40014123823a 0x15e2093c883117e 0x2da41e941658662) (w 0x5c617385931572 0x235c0c7c7050735 0x164c0b8870f0002 0x32ec65741718b1a)) (q (w 0x68e06c8520832b 0x23da0d7c07d1749 0x19e443a89df046a 0x6d632285131392) (w 0x6762cd819d0a45 0x22ea0dcc4df0765 0x30ac3f641cf8532 0x30ac3f441e5905e))) (q (q (w 0x81e68387728407 0x6c00b80110049 0x143200bc44f0023 0x54005401b8922) (w 0x42106c019001e 0x268c284844f0972 0x304200dc4910036 0x210c30984630f7a)) (q (w 0x278c2748010841f 0x124400d89a3045b 0xc4408080da8037 0x187c31386250016) (w 0xa2414080b1015a 0x261412c85cd03c6 0x2b61b28631041a 0x2a058c1a90a65)))) (q (q (q (w 0xbca005c07f010a 0x127a03fc2f1034e 0x29c1534085893a 0x29e54480c5012e) (w 0x29c22b8451054d 0x3160df8a40814f 0x220a035c06b13f9 0xac54b80230042)) (q (w 0x40614b837481b7 0x6a61be826b10b9 0x220c0b283330d91 0x12c3b7420d917e) (w 0x51408c800a846b 0xa740ec80088233 0xeb4031400985ae 0x1b44002869a847f))) (q (q (w 0x97654e894884b7 0x386a139c28b15e1 0x266c48085e90572 0x18cc14a84490e6a) (w 0x16345a1876084f3 0x1e341c2427f81d2 0x1602140c4451a02 0xb141f987ff08ca)) (q (w 0x2a44073851b0382 0x2d9c06688eb0bd6 0x2f4403c85431336 0x39e0888233088a) (w 0xa165a18d430cbd 0x19ba147c0f90ed1 0x93c32f4291857a 0x3e43b8424f8cc6))))) (q (q (q (q (w 0x1f4041872c8537 0x3c00a802480fb 0x2a7c482400f8032 0x88c0ab8cf0802b) (w 0x73e34381ce8033 0x82214ec00f1579 0x1b0c1e942a382a2 0xdd43118be6854f)) (q (w 0x17141d489da855f 0xa3469942c5840a 0x390417142d38b86 0xe6c4cc42d985c2) (w 0x1cc40cb81570e0e 0xcc44298ab9118a 0x191411182bf19e2 0x1d72111c4ad095e))) (q (q (w 0xacc29942e392ea 0x61e0c3875c85db 0xbc622884570021 0x2fc05380930315) (w 0x25c00840bf80fa 0x1f442480bf018e 0x19ac34e8aa6817f 0xd34063ce0306c6)) (q (w 0x31a0c5c00f0d06 0x1e5a063c00f0d06 0xebc30042f38666 0x5e4171430d8752) (w 0x244c603875c85c7 0x19a2188c00f0ef6 0x20c2fe4313801e 0x20e00787770126)))) (q (q (q (w 0x53c4b981c702c1 0x2bd2049c00f01de 0x25c0dd41c78692 0x1d7218ec00f08b2) (w 0x1e8406142e385c6 0x3c14f816d06ea 0xc8e0078dd48187 0x3c4ec823d1b59)) (q (w 0x134426080108657 0xcc419986dc865b 0x2ac3ce829e8673 0x2ee00783210176) (w 0x21ca120c00f0481 0x3c487429f801e 0xcf600783408643 0x298a1a0c00f1379))) (q (q (w 0x3c54e4345801e 0xd4e00783e286a3 0x28221aec00f170d 0x3c60c4363801e) (w 0xda60078c0686cf 0x246a1b5c00f1b59 0x3c51f437d801e 0xe2e00789448703)) (q (w 0x21a219fc00f067d 0x3c1bf438d801e 0x4e6007813886ff 0xa821c7c00f1641) (w 0x3c0b642a1801e 0xe46007853882db 0x3f21cdc00f0c59 0x3c0ae40fd801e)))))) (q (q (q (q (q (w 0x16e007805a82bb 0x6a201ac00f0069 0x3c12c41a9801e 0xfe007803e84b3) (w 0x6ea081c00f0205 0x3c12e41bb801e 0x3ae075800a801f 0xde212ec8851045)) (q (w 0x3ac0a0439f853e 0x2fec40340eb8286 0x16e43c7407b80f6 0x1f145b183408283) (w 0xe7a1d1c5170aba 0x8021cfc321047a 0x6a2060c1c50182 0x7b410841a98656))) (q (q (w 0x387c14441c5842a 0xdec1a081d90152 0xd5c489875d052e 0x20b426f81111096) (w 0x1faa0f6c83d04be 0x210434981ed01aa 0x97c26f882d00be 0x7b63bd883d09da)) (q (w 0x25620c0c1110301 0x29642ea82870fb2 0x7460e981d10506 0x764403834112e5) (w 0x1094210808f03be 0x26020e9c2b302b2 0x7440e98617021a 0x74e15985170a16)))) (q (q (q (w 0xa7c1a080cf10a1 0x57e0af816302c2 0x17441208d410161 0x1fd41da80af0866) (w 0x53c0a881530e5a 0x11ac0e9850302be 0x3446d8df908e6 0x28428b81590566)) (q (w 0xa7c0678240815f 0x4340a981c70ca6 0x37e474887f508be 0xd5c296837a8163) (w 0x2acc4fe40cf9096 0x138c13b415f8eba 0x57c1f883991a86 0x60429d8805106a))) (q (q (w 0x119c058415f883e 0x135c28582f108ae 0x2844208147019e 0x11b2058c297107a) (w 0x25cc13080bf0146 0x56c1c640cf907a 0x5b406780c3028f 0xa5c05885010a06)) (q (w 0x604057882302be 0x20f40f688170956 0x108404740af8ef6 0xc140ea845f140a) (w 0x1fca058c51703f2 0x444058850709ae 0x2c64bb80450e5a 0x119c086861703a1))))) (q (q (q (q (w 0xa5c05f84e70a5e 0xacc39681df0162 0x25dc0c080450a2e 0x20f440b80a10956) (w 0x3bc0a78ca0808b 0x33d2058c0bf0fea 0x15cc05883d908ce 0x12ac0af82970106)) (q (w 0x114411883d102e 0x1160f6877b015e 0xeac2dd80c50d75 0x272058c82d015f) (w 0xd94058815903ba 0x27640b80a11082 0x154c11785d100b5 0xacc31881dd1bce))) (q (q (w 0x7b404e405b8a2e 0xdcc109409d907a 0xf401b803302ce 0x37840d486a708f6) (w 0xd942a68a27060e 0x208c655882d03ba 0x20f402287eb013a 0x97c40b40338956)) (q (w 0xf602f80a1105a 0xfb441a88051a85 0x97c1d58b2f0936 0xc42022c41f105a) (w 0xf427684df0d26 0x221c6a1405f907a 0x107c088894d013b 0x9846f08ac28163)))) (q (q (q (w 0x2fe3bb83651bf2 0x277a061c3f11b9d 0x1e414a84490282 0xcec0078de0818b) (w 0x1fd405f80ab1296 0x6ec353400f86ca 0x3c0068155012e 0x12ac062875d1092)) (q (w 0x30c6a184e30932 0x205c28b87eb0c62 0x20f403c841f0162 0x11402f8805106a) (w 0xcc41e803d1082 0x12bc192400f8ef6 0x11632284df095a 0x1ddc05f80970205))) (q (q (w 0x2a143ae884900bf 0x205c0618d430932 0xcbc1988333008a 0x66431f8a8b0fd6) (w 0x210420f800f1046 0x20140198079007a 0x12ac41e877b106a 0x9043d68de0801f)) (q (w 0xd041ba823d06fa 0x13944ef403386ca 0x54412040978b82 0x2fe08888808163) (w 0xf641e803d1081 0x200a061c00f1182 0x1fac02082bd0222 0x20b40ac805b0e5a))))))))) (q (q (q (q (q (q (q (q (w 0xa340e0899a818b 0x17e02f875c819f 0x1fac2f484350892 0x25cc062828d019e) (w 0x205c2e186d1098e 0x139426f8d130e1e 0x208c41e8835100a 0x107c47c8888818b)) (q (w 0x20f441a8805018a 0x13946578b7a818b 0xcbc06240cf8666 0xf43bd83330662) (w 0x20f4007898d0186 0x3c38f803d0c8a 0x30e01e8645107a 0x782062c111110d))) (q (q (w 0x40e271884b11f2 0x20d43588cd5018a 0xf4322800f0ef6 0x10fc57340c38186) (w 0x138c0e680cf05ce 0x17a062c33109ca 0x16fc1468a47086a 0x2cbc26b82650066)) (q (w 0xce12f8817098e 0xcc32281e110b5 0xcc419980c50fd6 0x201459788c1065e) (w 0xf4061877b106a 0x2b2a007c83d001e 0xce03c813505ba 0x162c01ec51705d9)))) (q (q (q (w 0x30e14e800e80bf 0x201c21880a50161 0x2ac1e58bbb1bc2 0x137c42b40a588a6) (w 0x3a42062c82d0163 0x215a067c3d5089e 0x43600784cd09ae 0x133c5438e9b1255)) (q (w 0x43422a8df90fea 0x1dec559813501be 0x3c34884c7019e 0x50422d810c8283) (w 0x205c007882d098e 0xb5c3f940c5818a 0x2712086c4df17a2 0x137c086814181c6))) (q (q (w 0x20143f5853b0bb2 0x89a086c77b001e 0x18c40ee82d71b76 0x12341d28e8302ab) (w 0x50426f877b001e 0x3c2ec880509be 0x4341b2853b0ef6 0x1a4418940c5818a)) (q (w 0x85a0a0c00f021b 0xd7415080cf01ea 0x1a4405684c7056e 0x50440b40ad8c62) (w 0xd041ba40c5818a 0x1fd418e880681eb 0x902059c32d0166 0x71c0b780a90116))))) (q (q (q (q (w 0x29419680b302a6 0xb8c2dc82b7130a 0x30c42084df1a16 0x1fac1b28107001e) (w 0x125c3bd80c50222 0x33fc70c408b89da 0x27342eb40a58d22 0x208c64885130332)) (q (w 0x37e422a8a81001a 0x20b426380cf014a 0xc9c056800f0d22 0x3c04588170d22) (w 0x4443f58365020e 0x962006c77b018a 0x38f2007c691189a 0x1db42ff8607190a))) (q (q (w 0x2960ee85fa8117 0x97c41682b30fe5 0x34940cf8586815b 0x72c2e18d670c1e) (w 0x327c44384890de2 0xeb4056882310f6 0x137c41a8805074e 0x137c246883d04be)) (q (w 0x2b40ba87ea815b 0x20f412f882d001a 0x231c2168056815b 0x1bc436288ec80af) (w 0x137c15e83ad05fa 0x137c2468805106a 0x95c1c740ad815a 0xc2c1a5862306ea)))) (q (q (q (w 0x20b431886cd03c6 0x47c1b2830704be 0x210400680ad0fd6 0x348c0a240ad907a) (w 0x11c41c040b38286 0x15742ff808b0b9a 0x9741bf85a31b0e 0x1faa045c857105a)) (q (w 0x73c26f808b06c6 0x22e42080ad0d0e 0xc841cf826b0681 0x195c061c693015b) (w 0x8f412040c589da 0x506062808a819f 0x24108834114a5 0x12ac058882d05ae))) (q (q (w 0xa6407b813d1bee 0x2c63228663001a 0x11ec0b0834910a1 0x50e0a7846912e6) (w 0x21c3ae844711a2 0x137c07b80b10016 0x2c60458141001a 0x1b9c257898f0d71)) (q (w 0x137c322884b07ca 0x20143f58141888a 0x39ac1a04145906a 0x1a4c0a2814f999a) (w 0x20f42768657001a 0x19bc33941458116 0xd6444b848d082e 0x215c15e884b06b6)))))) (q (q (q (q (q (w 0x78c492882c82a7 0x5441ae80f502b7 0xc1c03d81bf0412 0x1fac08f8365130a) (w 0x176400680f702a6 0x22c058814509be 0x2c6005813c8117 0xd3426980f712e6)) (q (w 0x22c4208107001a 0x2c0438142828b 0x3425580f7027a 0x22c08381451182) (w 0x1c0475789fe8017 0x27a043c01f0d2a 0x258204fc5ad0b5e 0x21c04f8847145e))) (q (q (w 0x1d7403b81731046 0x2c08a8113100a 0x3404580f702ce 0x50e42084d3069a) (w 0xf142418d4b0c29 0x1dc4428645057a 0x51626f84470dce 0x19ec1ad813f1a15)) (q (w 0x137c2ec8805081a 0x36dc14941538c8a 0x28c253415f8742 0x57c17d80251302) (w 0x3407b810702a6 0x20b42ae85170fd6 0x1ea0a9c7eb04ba 0xd3407b814312e6)))) (q (q (q (w 0x340458841020e 0x20f426f83e50956 0xd94157830a8287 0x20b4366834b0c62) (w 0x134c083883d04be 0x22c42081430fd6 0x20d440281408287 0x53a0afc143107a)) (q (w 0x195c276800d0d26 0x50e0a1815f0fd6 0x5143ae809302a5 0x12bc256821d05ea) (w 0x41c14e88410956 0x210432284df16ae 0x21043228663053a 0xd8c4204093853a))) (q (q (w 0x3d40df815a828b 0x3dc1b282a1060e 0x24c3f584df0956 0x22c083800b0286) (w 0x5143228663001a 0x2c0a180930fd6 0x1145a9400b8116 0x250c043875c8117)) (q (w 0x1d72043c4ab100a 0x5cc3ae409390c2 0xcbc0068943010e 0x572043c4ab0016) (w 0x39dc3fa809b1bee 0xd5c657840d09d6 0x212c0b38835100a 0x137c25584ad095e))))) (q (q (q (q (w 0x3407b86190666 0x25aa04dc4ed065e 0x5ec27c4143888e 0xd6c37086c10286) (w 0x26c26f88351096 0x50e42083310666 0x56401b89610b65 0x37dc058414582ce)) (q (w 0x51400680f712e6 0xcbc00684ab01ee 0x20f412f882d0016 0x21020a2c83d16a6) (w 0x2c22062c145018a 0x137c005832f0532 0x31606281cf1082 0x37dc23d807b030d))) (q (q (w 0x1724244808708c2 0x25cc07b84df0de2 0xcbc25580c5001a 0x2e142ad41458016) (w 0x211c11d8617062a 0x208c28b809f0126 0x224029805102e6 0x1ec09e80870eba)) (q (w 0x5140838113022a 0x12ac07b897302ce 0x137c005832f106a 0x20b406288b9001a) (w 0x14e5a9884104be 0x20f4029809b16a5 0xa740a140538016 0x2c006812900a6)))) (q (q (q (w 0x224552812080a7 0x4f46a08099012a 0x86a03dc1670d9a 0x11ec1ba8629141a) (w 0x250c04c803706d6 0x3dc0b3807b0ffa 0x2c197800d0956 0x20b402987eb018a)) (q (w 0x2d4c420883d04be 0x1a4c6664037907a 0x2c19780370cae 0xde02987eb09da) (w 0xdd415b82a306b9 0x1ee1b2811f060e 0x3402987eb006e 0x2c2005c00b065e))) (q (q (w 0xde07b811f130a 0x205c00684911929 0x27d405940538016 0x205c0068491098e) (w 0x14c0068df70016 0x1d5412f87508017 0x17c46a7400d8eb6 0x3ec3bc40538b76)) (q (w 0x22634180ac810f 0xe2a049c03b105e 0xca4437834d09a6 0x24e005809304be) (w 0xd3426986830715 0x266005803b105e 0x26e615825f0fbd 0x31c04fc2e90c75))))))) (q (q (q (q (q (q (w 0x1a0c5de86170136 0x26e01d834d09a6 0x24c04d88ad0651 0x8d2049c0990016) (w 0x24e04c809304be 0x30ac3f4818b013d 0x1a0c5de86170112 0x20ac043883f09a6)) (q (w 0x226005803b0126 0x1c82049c11901d5 0x22600580890802 0x1094217814700e5) (w 0xbfc0df82890ba6 0xa5c08080f50152 0x358442f83570eaa 0x1532039c2bd0222))) (q (q (w 0x2664c2802503b6 0xa5c041807d0319 0x20c225800c8107 0x1cc3f189850132) (w 0x224005803b101e 0x26140418098801b 0x20e1d5805280e7 0x33a404180af0fbd)) (q (w 0x92006c089001a 0x7c04c4083824a 0x8141e9848d1622 0x308c48187e90c8a) (w 0x13e425788011062 0x26e26f803b1056 0x5e43ad80731215 0x20ac04483ab0136)))) (q (q (q (w 0x3440a800b0076 0x263c18687f0801b 0x11142df864509b6 0x5043f1409b875e) (w 0x27e01d88270fee 0x1a12058c26f0269 0x2c408384831772 0xeb403c83d31a96)) (q (w 0x2a2c373809f11fe 0x238c01d88270fee 0x22a04fc4450c8a 0x107c4c7809f0662) (w 0xec41387f70c8a 0x22e005808909be 0x2ec184812503d5 0xd9c1ba8239059e))) (q (q (w 0x27e01d862f06ca 0x340448ce90115 0xec057880e8117 0xec4078c2b0fbe) (w 0x3400580890116 0x308c154819a8117 0x1dac50340b189f6 0x27c19f834106e6)) (q (w 0x347c05881790eb6 0x20c44008d0b0b72 0x20ac5e687e909be 0x20ac04483ab0076) (w 0x22c40a800b0076 0x97c08b400d801a 0x3411a800b0117 0x3dc6908092813f))))) (q (q (q (q (w 0x3404f800b0ef2 0x87453687e88163 0x8d401d882b0162 0x27c690877901ee) (w 0x30a2006c00d0016 0x34263800b091e 0x2c634780ac813f 0x22fa059c00b001a)) (q (w 0x28a452f80df0066 0x27c273822d05e2 0x209c31f881b0222 0x1a3c28780b30112) (w 0x2c24784c70076 0xce0598d7d001a 0x22601d89170fc5 0x131c59784d704d1))) (q (q (w 0x3404483ab091e 0xce019800b0166 0x1da2044ccb1022d 0xcc04480fb122e) (w 0xce006800b0166 0x21c48b82030161 0x2c006803b1056 0x2e00583910066)) (q (w 0x24a006c4df0349 0x17c54d403381ee 0x206202fc7730ee2 0x21e42504089805a) (w 0x27e0268b268127 0x1f6c36e85870029 0x2a7c35a401585ea 0xc7c26d886b0296)))) (q (q (q (w 0x1f6c32681cb06b2 0x384476802705ea 0x2e02058c2bd05c2 0x39ca059ca9f09fa) (w 0x138433b40c5848e 0xb400540c78b82 0x2c31980c301f7 0x45607d88188203)) (q (w 0x23cc4b680b31199 0xda425e40b380f2 0x2cc31980fb0d26 0x2c080817f01b6) (w 0x2c605884948233 0xc0c058818f0671 0x2cc08c86450556 0x2a5c0bf88f301b6))) (q (q (w 0x2ce08082d300f2 0x1a4c1b482790e99 0x18cc05987e301f6 0xb62059c00b0202) (w 0x1a9c4588c6b0576 0xfc423e8ac701be 0x125c20f8b530956 0x18cc07d882f06ca)) (q (w 0x2a5c1c9817f11e6 0x2c08082d300f2 0x15440540db8166 0x12b40f0827f00ab) (w 0x2a5c47983e51096 0xaac22280cd05a6 0x23fc2c2864500f2 0x9fc02a88888233)))))) (q (q (q (q (q (w 0xaac2c2811909b6 0xbd406d8645019a 0x23fc0bf88f30166 0xb4c03c8a97088a) (w 0x1d2c00540558202 0x1d6c2d48a168167 0x2c41b483310672 0x2c63f488b91582)) (q (w 0x5fc47984df0fa9 0x78c18c828881b7 0xcbc1a088c10152 0x2712054c36506f6) (w 0x2b2c083819709be 0x1d6c054828b0176 0x1a4c05880db02f2 0x15441580b30cae))) (q (q (w 0x4040bf88f30c66 0x192c56340558016 0x23fc1d489b307ca 0x16ec29483f311e6) (w 0x2312054c079152e 0x22242d082bf03e6 0x36041f980a909b6 0x2a5c47985bb0a52)) (q (w 0xea403c84450b7e 0x26a054c17f11fe 0x28ac12a81e1062a 0x16fc47f81091a9e) (w 0x2a44798445019a 0x26e080805502fe 0xeac26f8397041d 0x26c16280fb107e)))) (q (q (q (w 0x404479817f00aa 0x1d4204dc11500ab 0x99c40681ef06d2 0x1b44bc813701c2) (w 0x204403c88f30c66 0x1cd43a840a98016 0x23cc1818369101a 0x2c6054800b1022)) (q (w 0x1af41a082650db1 0xd9405d817d06f6 0x2044322898f02ca 0x7fa059c751102a) (w 0xb74383869f013e 0x23cc35886630dc2 0xa3441b8dcc813f 0x4d408380b28177))) (q (q (w 0x27404f40b380f2 0x2cc07180e10256 0x1f7c02481b1083e 0x263c47980a90162) (w 0x191405d88110556 0x1a4c0058079102a 0x18cc02a809b0cae 0x1df2024c00b0202)) (q (w 0x1dc202ac049016a 0x23d43a288eb0306 0xda43bc84450016 0x18cc02a86570d26) (w 0x12400581010ede 0x1243bc876f04be 0x15603987548093 0x1ac204dc02d105d))))) (q (q (q (q (w 0x18da04ec165111e 0xaf4250811112a6 0xe9c21c89008153 0x118c4c781948163) (w 0x4c4a782310b7a 0x4e1d5811116f6 0x2baa059c4ad0f3d 0x1ac0be40db80b6)) (q (w 0x1b8400a86c10056 0x13c56081650486 0x18c5f740158c8a 0xbf469281f7009a) (w 0x38c070812b120a 0xaf4322804f002a 0x7fc16d8084802b 0x1c6c593804d0962))) (q (q (w 0x1b8438285150d36 0x38403c88f30dba 0x1e4155898f013e 0x934172404d81c2) (w 0x18e2dd80c5048a 0x1d419783670ebd 0xaec167813505c2 0xd9415a8ca9020e)) (q (w 0x26c25087ed03ba 0x1a6a035c00b005a 0xf82062c6d106aa 0x151409a810b04f2) (w 0x1ac03c897917a2 0x202402484ed0136 0x7cc0f0406b8016 0x182417082510cf2)))) (q (q (q (w 0x16ec45380630c22 0x13b40a6806b09fe 0x2a6a031c00b0092 0x1ae20f88c11126) (w 0x7c09a82ab1051 0x15404c8075183e 0x1f8c32287cb0206 0xa1200fc4a102ca)) (q (w 0x307c28282ab05ce 0x156322844900ea 0x254273878b08d9 0x1f405181af014e) (w 0x25cc3a6829704c2 0x9ac067407d898e 0xd941848375059e 0x1f431881dd0133))) (q (q (w 0x40c035832f00aa 0x594276841f0f96 0x2643c2830880ab 0x1ae31881dd06ca) (w 0x7c02a80db0fb5 0x26200fc4a10cae 0x2bb431881dd065e 0x195c00f88270fca)) (q (w 0x25a44cd401f8942 0x1afc36e8d5502fa 0xf341e8816880ab 0x31438e805500fb) (w 0x2f442a281350216 0x23cc03c897905e6 0x7e0b284ed003e 0x12fc0888c430025)))))))) (q (q (q (q (q (w 0x15240f040138756 0x12fc0b28d4f0f96 0x18c00f80130756 0xa9c0be40138092) (w 0x11c1e2823f087e 0x241402c81311a4a 0x4445bd80a9110e 0x20240a680e101c6)) (q (w 0x2c5200fc00b083e 0x354224807509c6 0x16c03988250ebe 0x384071801f0fda) (w 0x26c20f8809029a 0xd64264401f8016 0x4445bd8543110e 0x15620f80e101c6))) (q (q (w 0x122c593832f0885 0x10408783ad04c2 0x3840718705018a 0x5242cb405980f2) (w 0x1bbc05e40638d6a 0x2abc3848199164e 0xaa409b864d057e 0x5f4259806300ca)) (q (w 0x1d7c02c86bf0e3a 0x7c03c805504f2 0x20240a680e101c6 0x131c005809b083e) (w 0x12400984ed005a 0x4b4018401f8016 0x32ac72489a904de 0x202400f83ab0b76)))) (q (q (q (w 0x7e00980e30016 0xf0a00ac0150151 0xc6405870f181e 0x221c081810f0acd) (w 0xc202ac645131e 0x164c70840598556 0x1f4c2b3870f0dba 0x18e322898f00ce)) (q (w 0x18c15584dd00b1 0x107c322801500aa 0xafc2028084802b 0x27c02c804d0bde) (w 0x263c20f80e101c6 0x191403c82ab0176 0x14842ee8760809b 0xaac026858d04ce))) (q (q (w 0x38c00a80790176 0xe0c20f864501c2 0x9840208694802b 0x12ac19787190eae) (w 0x2be4576807d0892 0x384071801515c2 0x13b400f83830cae 0x16200ac0130092)) (q (w 0x32ac43b839700de 0xeac25f8645083e 0x38400f8383002a 0x2aba009c01301c6) (w 0x86453740159132 0x1fa200fc1e11096 0x10641584a100d6 0xd1c0be84410781))))) (q (q (q (q (w 0xd6468986c1009b 0x19c4b7842b03ee 0x11c692848d0462 0x4445bd890504da) (w 0x20c440084ed057a 0x38c005802d107e 0x350a020c04101c2 0xcbc03a88c10a4a)) (q (w 0x138c03980990eb6 0x16c06a882109ca 0x1043f4863103ba 0x20ac418880109da) (w 0x124005802d107e 0x1ccc42940418026 0x150c237826f0d62 0xe5c387405597a2))) (q (q (w 0x40c47c84e5090a 0x4d408580c50dba 0x1e42a2816505e6 0x2c016883f00aa) (w 0x32b202cc8011062 0x80416e82db0386 0x23e458084e51596 0x18e32280e100f2)) (q (w 0x214c1fa85ef0e61 0x1e404f801f19e2 0x191407080e300aa 0x344c4e2406580c6) (w 0x66413385251572 0x1e4031819300ca 0x164031c0e101c6 0x2c016883f09da)))) (q (q (q (w 0x12402088011062 0x152453740418026 0xe5c3e589c91112 0x5941d581f510ee) (w 0x1ac466c81b480b3 0x160c6a180310c26 0x1c3c1e980e30abe 0x7d443b839700b2)) (q (w 0x20fc018cb2b0756 0x200402484ed005a 0x2c02080131062 0x106050877c8027) (w 0x185440184830785 0x1454000802b0046 0x1b4444182bd041a 0xbf2000c8bf0672))) (q (q (w 0x226406c85210cea 0x22fc02783390002 0x8e32282bd103a 0x16c04c852d0ee1) (w 0x16e3b4863103ba 0x1dd43bc83870046 0x4c02480410ee6 0x23b40c8805e8047)) (w 0xbf 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,20771662150585075644411040065667792916),(1,262460819782265594581468094482),(2,1324114369231257619),(4,1085494515534463016),(5,983093),(6,463924091624300566),(7,72846340961486831948906672),(8,14631420108),(9,131951596314649),(10,138851988545962425040985224494968817647622),(11,1085491219885859020),(12,2535578529251724983796537707946037),(13,140753663434905),(14,42540407629094653199467593805587062824),(15,309518863655463421019551023148),(17,8855121758602595205140),(18,9798992004),(21,37936842579973),(22,2072697),(23,123705326870568),(24,37782843036624330741424153),(25,118757523890216),(26,15100993689),(27,100615582031912),(28,139104395599924),(29,2040039),(30,1062976521021718568),(31,8523220015354830086276),(32,123705259687960),(33,3691061255),(34,2535581006945450605951157124153388),(35,1440214505964418660810586618773522),(36,131956428963893),(37,15033639008),(38,713091246061679937388858843144),(39,67073900716079),(41,563012082741067831),(42,309518863655301289783631093785),(43,123158658531478),(44,4612163456617167626260),(45,594281039931438487273575088152),(46,309518863655463442460833144857),(47,3083235775596173268742710610952216),(48,8892371075659052679208),(49,20771459326489038980182387599043928085),(54,238713322386694149),(61,132503769112729),(62,191323412717664),(63,1139511322648936488),(64,112712559526033),(65,100615448576132),(67,136905304703000),(68,123153624801376),(69,136896781754392),(70,83571206201368),(71,1071984270166769830),(72,262470492037476332791513939984),(73,3763572670440730329113),(75,8389533775),(77,126452159684710),(78,972885280040640565),(80,2072801),(82,1044962119424679976),(86,2097192),(87,100613703475303),(88,62127708905497),(89,68727060832347),(90,1139494275453984792),(91,68726725288027),(92,123709555359796),(93,549501280100622344),(95,508963389251706905),(96,56628003282952),(97,1135043461647171624),(99,67077793390671),(102,563012081197359145),(104,563012079720931337),(105,34088551882759),(106,127005874700328),(107,973058653721331985961728704552),(115,170159960956097680742369696104155799953433),(116,4612194980714175127593),(117,972861642218315816),(118,10000425012),(120,1548340),(121,563017030140936269),(122,12752126126),(124,1253428),(126,1843353),(127,10000310324),(130,127558717841460),(134,1974497),(139,16710942744),(141,15503646855),(142,309519165886832754634590068760),(145,20771479608896828136269205584059072536),(147,309517048384945420577731149842),(151,170159960956067965043934930056443020632105),(153,55529901105197),(156,1107986125191168052),(157,1571790908461334574),(159,277332120254960645426268094510),(166,8322490475),(170,8892371083906329796648),(171,277331515718263861816842534956),(178,68723436593172),(180,12839496884085584511052),(181,138846172930059760117774951260976761077764),(184,170159961016954810958461577490510242979858),(187,120956212191311),(191,16107004001),(194,170158797800422201137370229743438962958373),(196,8892393618949245894696),(201,562979093499682824),(206,563005485335617581),(209,982958547258160710414355587076),(211,95118829191208),(213,90718635196456),(214,125905154768936),(217,1121531562515169320),(218,2535563674878353806357027938058284),(219,1135039055815041121),(220,56631358595079),(222,689106272351854633),(226,70126183859674299409661992),(229,6308716599),(231,16980516904),(235,100617059360808),(236,127005338427432),(237,100616522227752),(238,127005875298344),(242,9298194941127789191193),(244,18611342124023834695230299157373141008),(247,1117018609252900881),(248,563010983229317164),(250,8389451855),(251,14905532219789083598901),(253,562979093499682854),(254,2072628),(259,8486186881526584909848),(261,1044962113653030967),(263,2150190462047804648604181272535065),(264,1044931881580167208),(266,1044931881714614312),(270,56631358840873),(272,37783064411067314350825516),(273,309518863323381499694514872361),(274,1459221260218761286),(276,108097937136992260),(281,6510305302),(282,15033171992),(283,136905372803112),(288,12483674284),(292,1182071540700742911100902374766373612128714758),(293,16980090932),(295,68727664771117),(297,90169886793780),(301,119989651029810796998737924),(303,7584145505),(304,990895281846403185),(305,8744788131264694026292),(309,11879702568),(311,15089733919008555704326),(313,9298276037813631156273),(314,18740379584585983085174805),(317,97867541938228),(318,1080963973040054326),(319,170161456479579710728414046813134543822889),(320,309519165886895816575453413415),(327,100059182432280),(328,562980193548214313),(332,16174686248),(333,125351036878872),(334,2072817),(335,1564844),(336,132505916547220),(338,136904835899432),(341,563017031214538760),(342,132506252197928),(344,132506789388328),(348,1117024664621449257),(355,14905252968024146075666),(356,12282388532),(357,12550823988),(358,12013690932),(362,1220660),(363,132506789404712),(364,37480611401553047779131412),(371,309519165997544756919495245870),(372,1080992019110461481),(373,103366039601204),(375,103365100077108),(391,61029539692607),(393,2097393),(395,33539064520726),(397,4612172457768168833068),(401,16175079607),(404,138555176222816),(410,3910984495093021786156),(411,51680737902599),(412,14610384314609596538926),(414,16980091054),(415,17181368465),(416,1548462),(417,125906028175412),(418,17181311148),(419,68727664648261),(423,1107986123714625588),(424,12483698833),(425,120406322233476),(431,103366039478324),(432,16040583293),(433,16980517047),(435,104466222629009),(438,138546787590196),(440,16040648841),(449,4496498709),(450,32039854976033548816203815),(451,548888),(456,2040049),(459,8389238854),(461,17181057076),(465,1085494519158726809),(477,124805576818740),(493,6308438035),(521,55530907574277),(526,138546787024920),(527,925775),(531,136905372770487),(533,563017027187785773),(541,1134989028707237940),(579,77380587620358628872519732),(592,3763383518155996602388),(596,2535563673064706822519151753879605),(605,125351506649129),(607,7181492294),(613,29138736037893),(620,1343540),(635,563017029201076269),(639,6912663577),(650,218259904036963),(653,6510206984),(654,37782953708079925550268453),(658,68726255362056),(673,3691323399),(676,56629546967087),(677,68726255534125),(680,112712559730836),(689,8389255176),(697,1013430876934627473),(703,8560320693825529217076),(704,2474706541639984282934696663859250),(706,8389255239),(711,1026941675413930036),(712,7584096288),(719,6912876623),(725,136905774383158),(731,633901471333153050184327233708),(740,6308683783),(741,15101100185),(749,3468235611326302560260),(754,4612194985665668923458),(755,463909248687333417),(764,990910679103406228),(765,1044962119425245281),(780,14698381460),(784,97314363203601),(789,563000535184474158),(794,972861642084851847),(796,120956615032884),(801,125906027847732),(808,454892702577008665),(816,12617670708),(823,562979093835259945),(824,18777495623487880944311470927076540420),(825,33854018585804027250196524),(845,1787965337157812228),(847,1823994134176776196),(852,3252501),(854,1992356458997481521156),(856,68725651234869),(859,1008887686834339892),(864,3318049),(876,1769972931565568044),(878,1783483730447679532),(879,14352044320389790793794),(880,1819512527466643500),(882,7969556451925133008937),(884,14499618272979467206722),(886,2213857015963320467462),(888,6308683795),(889,56629412569113),(901,14942340130748496445506),(904,548919),(906,3219805),(915,120960776290356),(933,131949717823600),(972,56631358840857),(978,2535563673064706714421764238442528),(990,238718270792998917),(995,1499188),(997,68723033874452),(999,37782842996071042568798252),(1000,8560320682279046381620),(1005,1491011),(1028,8322490435),(1029,262473514794756239832709087236),(1038,4612194985665534378039),(1039,20605184021130399021559869065257959430),(1049,14905446623357811671084),(1052,2535573579304956571697381873475628),(1057,6912983122),(1058,53331817521222),(1061,8389378110),(1062,135800693096500),(1063,1085494519158571117),(1067,6912983062),(1068,1071984270166614182),(1071,53327991848977),(1075,138003475005588),(1083,843867),(1087,2535603287145963954687948525903926),(1089,30240126828564),(1090,454896551404675113),(1091,745494),(1092,262470492037476332793191841836),(1094,100612898087009),(1098,1044962113652973593),(1102,139102718148756),(1116,30240126918697),(1119,32989040254996),(1120,8389361724),(1125,6510231622),(1131,4563738631),(1135,6912983102),(1141,563012082606932016),(1142,32989040255012),(1145,548905),(1152,43985163067417),(1154,30240126844950),(1166,436871705521209361),(1170,6912983078),(1172,1134991228871409788),(1198,972892978166079548),(1202,1044961022799282309),(1207,21442624430087),(1214,454892702174330905),(1216,125908712800453),(1218,1499283),(1223,563017031214342189),(1236,60480052314134),(1239,10847149437784580079656),(1250,4132530091354407223300),(1256,508963387439767593),(1262,12281765985),(1263,8389509214),(1273,1121528813736173784),(1279,62126970707985),(1288,563008233846571060),(1299,116011228913830),(1301,68727060881502),(1306,8389492828),(1307,8389402671),(1326,9298239956233342033961),(1328,8855464055267173736489),(1335,8389509182),(1342,22542538678277),(1349,4612194980714644938793),(1355,62128917086216),(1357,8389492796),(1360,12617908287),(1366,29139474259987),(1372,68723436593188),(1376,68723168157741),(1382,16980590828),(1384,20771479608896829021816516559608692782),(1388,30239925542919),(1393,56631627276329),(1397,138553766846531),(1399,68727060865084),(1408,8187682863),(1421,463924091624431641),(1428,55531578957860),(1429,6912417811),(1432,76170738909494743635664913),(1459,43985028849689),(1467,1026939476390346884),(1469,34088551882777),(1492,9076653868811559952485),(1512,30239321432084),(1516,508966138030718993),(1528,68727060865116),(1531,1085497268072390820),(1554,7382818914),(1557,56628540153881),(1558,252559717282696764445979361284),(1568,140752589668560),(1577,1835075),(1604,1135039063399170237),(1620,1040435979809603750),(1623,262470492037476332793527459884),(1629,563017031214538822),(1642,563017029805056045),(1651,103365905195105),(1656,68726724976693),(1662,563012082607030308),(1669,8389509217),(1673,32040039443471537401085996),(1688,262460819745340580137078677510),(1693,6510207044),(1697,32040076413534073967444034),(1698,67077793480783),(1703,68727060881470),(1706,14610330271413866733609),(1709,7382818910),(1712,8389402686),(1718,13826056329),(1727,100612898087006),(1737,8388993063),(1746,563012082606833700),(1767,51132458631176),(1786,6913007671),(1800,67077793480751),(1836,508960088904769553),(1878,139104933036264)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2677677 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8423182ab15a1 0x1aa428a80e50c2a 0x1402f83310672 0xe1c27680d70d9e) (w 0x263c20f80230eea 0x191402782bd0ef2 0x1600980490082 0x2ca40158d130345)) (q (w 0xcc416e83390a4e 0x14577858d17e2 0x8c3ba8387009e 0x1240208645131e) (w 0x1de402d80130ef2 0x4c02480410ee6 0x4c0208048800b 0x14c05787688043))) (q (q (w 0x143bc808d0756 0x612002c00b0026 0xa444418165023a 0x221c2c040239172) (w 0x19c423281130083 0x2a6c4768593032e 0x48a029c645057a 0x14a02dc38705ba)) (q (w 0x107c011805b1516 0xd443a24023870e 0x13b4011876880a7 0x12400287750ef2) (w 0x8e00980b50efa 0xaac05d8d130f9d 0x126322898f01a2 0x8a435684650081)))) (q (q (q (w 0x145c29b839311ae 0x65c2c585930ee2 0x2ae46788a8b0322 0x12419882bf02ca) (w 0x1de41c3841f0c8a 0x1df43b980050eea 0x4c01182f5016a 0x152406581708047)) (q (w 0x16ec6a785e51352 0xeac20f887700b2 0x1dd400280230042 0x1600983870ef2) (w 0x26c04980a50fd9 0x1a4405640138016 0x26c16b80131032 0x2c002802d0016))) (q (q (w 0x23cc036816a8027 0x664556897d00f2 0x4443de89c48043 0x372011c8f3057a) (w 0x11a416880ef007e 0x271401285a7020e 0x6440cb896517ee 0x17ec0df81e703fe)) (q (w 0x23cc2ec85170aba 0x271201fc4df00f2 0x4ac00a40418996 0x6640108041021e) (w 0x8c3f6803f104a 0x23cc2ec84df07b6 0x56005809b00f2 0x5440c810d0009))))) (q (q (q (q (w 0x2c009802d000a 0xccc2cd8a9a8027 0x194455c801e802b 0x8603c81930332) (w 0x19145808d930401 0xfe11186b08047 0x8c0c988f3003e 0x644427405b80f2)) (q (w 0x7c4068ab919e2 0x1e401181930042 0x862ec805b101e 0x1a443028361001d) (w 0x1b04033804c801f 0x25bc02384e5195e 0x241402081f70d3e 0x204407180e1110e))) (q (q (w 0x2b040888b7b009e 0x11e32280930942 0x15c04781d901e9 0x1042dc8357020e) (w 0x137c68582991096 0x11c3f187df05ae 0x1f6c00980050bb2 0x1f2c0b2801e8083)) (q (w 0x140868040803f 0xcbc513895c8083 0xd9407a837503ae 0x99407a40478532) (w 0x342c408404d86ca 0x37c02340578afa 0xbd42ec804d003e 0x18cc24b80570532)))) (q (q (q (w 0x10400280130016 0x10600280410646 0x176402b80550041 0x1c8c03e402191e6) (w 0x150c02a8bd104de 0x18c00f404791e6 0x11c03c802311e6 0x1f409d8a6e803f)) (q (w 0x11c00f822b0afa 0x1e4011802109da 0x142ec80130082 0x7e19187ec8027) (w 0x237c309826d05b1 0x16426f88cb124a 0x7a010c3ab097e 0x8400fc089005a))) (q (q (w 0x13fc1d584bf00b2 0x171412440218016 0x137c0dc8d5b10ae 0x21dc1d584bf1656) (w 0xc400f800a8047 0xeac25f80210046 0xb43f6401f89fe 0x9c43e58d308043)) (q (w 0xe0c612854702ca 0x1c1c487111012 0x141d584bf003e 0x3102003c00b0026) (w 0x137c01880890d22 0xfac10784d7086a 0x24042cf88f30de6 0x1c00583ab097e)))))) (q (q (q (q (q (w 0x32ba003c0050026 0x1724069852509ca 0x1b74110825b0086 0x59445f80010342) (w 0x6322804f1106 0x19cc114802b1a75 0x342c37881cb066e 0x191402782bd09be)) (q (w 0x277c23f83be8027 0x16e421a851d0a3e 0xf42ff86070ee2 0x23b454d81910b16) (w 0x143b982d71182 0xaf400380b50efa 0x18642a88016803f 0xcbc1bd829f001e))) (q (q (w 0x4c3b78691003e 0xe1c2ec800101be 0x1df43b982d70eea 0x1c0028299016a) (w 0x5541b888588003 0x7741b280611952 0x3e14c82d70ed2 0x1400387730002)) (q (w 0x1dcc002800f1582 0x600380b50efa 0xd6455c827505f9 0x144c0ce400f857a) (w 0x7d40f888388027 0x5e43b83ab072e 0xd944ee82ad0edd 0xe1c00280170ed2)))) (q (q (q (w 0x2c000808d0eea 0x10d40c44017800e 0x1c044ee82250ede 0x1b7c3b487710b16) (w 0x541cb88771536 0xe1c00281f51582 0x5c19983ab0eea 0x2c0038001011a)) (q (w 0x191427b88ca8003 0x1af403b817a802b 0x1e9433986d90a36 0x28dc26f8d0b007e) (w 0xc4c0024017870e 0x23400b876f0d22 0x17643ba80010016 0x30b200fc007000a))) (q (q (w 0x7ec160806900e2 0x10ac10f81930522 0x2341c38645003e 0x7e003800b0002) (w 0x8e51b803f0dc1 0x6403b80c11111 0x6d200cc39703d2 0x8c00c81991572)) (q (w 0x21dc0fa83970e16 0x1dc0f440198756 0x640098193002a 0xeac43b81f5072e) (w 0x4046801f0027 0x176400383870eea 0x263a000c00b000a 0x2002c66f0c1a))))) (q (q (q (q (w 0x1a4400d400781fa 0x4003804a8033 0x6e2488032800f 0x200fc0eb0001) (w 0x4a42ed4023806e 0xb8416f80270002 0xa643494027857a 0xd5c197837506f2)) (q (w 0x13b4319884b004e 0x82a015c00b09be 0x1a4c16b82991542 0x18cc01380ad065e) (w 0xb400384df09da 0x339c00340278016 0xdbc30240318532 0x35b421684210512))) (q (q (w 0x242e681d9011e 0xa6416b80310682 0xb427686330186 0x1fb2004c0070016) (w 0x137c013800901aa 0x260058007005a 0x1ba200dc01b0095 0xe5c4d786cf10ee)) (q (w 0x1f944ef83ab0b8a 0xe1c26f802b0fc6 0x6c00480010252 0x6e000800b005a) (w 0x12440178929003d 0x26c0108df50096 0xb400480010036 0x220a004c0230016)))) (q (q (q (w 0x1bc400188ed103e 0x4a456c84df0396 0xaf4005814d0002 0x2c01080091172) (w 0xe841a989808007 0x221437688250192 0x18d42b98261065e 0x131c1c989ff0ebe)) (q (w 0x124409480f70b96 0x2415e8ad90002 0x40258019107e 0x84001800b005a) (w 0x6f400040038016 0x3c0b2401b8012 0x12a2007c0010252 0xbe4119848d0b0a))) (q (q (w 0x1b74093869b14fa 0x137c02b800f0de2 0x4a41c388b91ac2 0x2b6427682910002) (w 0xc0038009057a 0x33542568384800f 0x4c00b801503f6 0x240008129070e)) (q (w 0x137c0798a370c8a 0x1f94000804b001f 0x640018645000e 0x4e00387e90002) (w 0x31c07980910b21 0x4a41c3864509be 0x560f780b30002 0xc00486330fc2))))))) (q (q (q (q (q (q (w 0x2c02580130fca 0x222200bc001000e 0x196c13f860f108a 0x2ae405b8523072a) (w 0x16340748da519fa 0x12c00b81991516 0x1f940008129070e 0xc0098005000e)) (q (w 0x15cc2fc40058012 0x27406f84ab073a 0x424881650d62 0x1f840f7874d0092) (w 0x4c00284910dca 0xe1c00180070fca 0x2431980010252 0x1a4c19f40038016))) (q (q (w 0x20400840058c66 0xe8c04d40078c32 0xb4001883f13ba 0x3a008c0010016) (w 0x3e00182f50c8a 0x4025801100ae 0x18cc0f7875e8023 0x54005802d0012)) (q (w 0x242ec817f0c66 0x1400140138016 0x1764005802d000b 0x402580110026) (w 0x1ec197801a8023 0x2c016883f104a 0x12c00780030002 0x2400884bb0002)))) (q (q (q (w 0x2974598875e801f 0xa0410040138012 0x2f6472c80770b26 0xc17a875314c2) (w 0x5600485d90976 0x2a2c475832f04e5 0x243198013002a 0x12c22285d90016)) (q (w 0x1400540098002 0x4400785d90012 0xa002c00b005a 0x60008005006a) (w 0x94c012400381f2 0x85410880510876 0x6b41588299020a 0x6b426c40058002))) (q (q (w 0xa841bd40098002 0x2e00084c701e2 0x7f4007c00106d9 0x40fe40118002) (w 0x2b34131847c8027 0x134c16a824b113a 0x134c16a88670002 0x210405084970002)) (q (w 0x6da008c0110006 0xec4178329000a 0x109c0f240058022 0x20bc00281b70076) (w 0xec001877d0652 0x1600081fd0022 0x7242f3830f0a8d 0x463b982070756))))) (q (q (q (q (w 0x12ac2568177027d 0x342c079862b05aa 0x191426f8d61146e 0xb5400540158002) (w 0x1dba005c0010d22 0x4429d8015021a 0xbd43ed80050bb2 0x14a008c00101f2)) (q (w 0xb9c145815117b2 0x12ac256837b02c6 0xd5c31582d501e2 0x28dc06386930396) (w 0x195c27684df1ac2 0x1de432282f50fb6 0x207200ac00101f2 0x5e17a87db0b76))) (q (q (w 0x1e00080f1000d 0xb0c17e84810b01 0x191417a87db15a2 0xc5c068401989c6) (w 0x32ec1558a9b090a 0x191442580190b26 0x20742e1841f002e 0x355200cc2f50fb6)) (q (w 0xbdc10086150a2a 0x2b44231888705f2 0x641ac80d10556 0x5c20f881d0b86) (w 0x1dd40088779002a 0x1f6c28c800901f2 0x4002864505ea 0xbf40e088328023)))) (q (q (q (w 0x3b413d40178602 0x426c4019859a 0x1f6c006805c8037 0x6200fc11105ea) (w 0x174412040198002 0x5441da80950866 0x59c27484510156 0x131c003863904c2)) (q (w 0x1e00082d501e2 0x7e2768057003d 0x8e6a183471b9d 0xd1c5b340278c56) (w 0x28d4127815707de 0xd5c005402b8c8a 0x20c440886790017 0x7c01580230afa))) (q (q (w 0x1f6c28c80790ac6 0x444443864505ea 0x5fc097401f800a 0xbd43ed8d61088a) (w 0x5a4374402f8bb2 0xbc0be86bd0e2a 0x1e40f781370556 0x1914443801f012e)) (q (w 0x44400482f50fb6 0xc6a008c0050022 0xa3440584ab0b26 0x39c1c9802908fa) (w 0x5fc54b8497019a 0x1f6c2768233088a 0x1764088812905ea 0x37c0588c2b00f2)))))) (q (q (q (q (q (w 0xa3a00fc00117a2 0x1f1a014c0010022 0xa6014802f8002 0x118416388430b01) (w 0x12b416a84770e16 0x28441ed80f30956 0x146432284df1ac2 0x43f287db000a)) (q (w 0x4a424b80790a36 0x4401487df0012 0x41402880248063 0xaa019c211042a) (w 0xae32280790046 0xac271800b1095 0x1f943ed851902ee 0x131c16a800509da))) (q (q (w 0x353a005c0010bb2 0x43228877004e 0x9c00387e2804f 0x1f943ed86450176) (w 0x1d34058807909da 0x2400587e903de 0x4400280290062 0xca003c0010f8e)) (q (w 0x6b400c82b10532 0xb54426400b8002 0x400381ad0366 0xe7464485328023) (w 0x1432b87d10776 0x1a00cc2d50002 0x405c40278722 0x87400540298c36)))) (q (q (q (w 0x21a015c007022e 0x1c08b802b04be 0x217c1cd87548057 0xec0058c2b0d1a) (w 0x40158111000e 0x4400c857e8063 0xc400381ad054a 0x2c6c01540198002)) (q (w 0xb2c1b340318032 0x1d5416a80f105d6 0x4446b0891d06ae 0x6401880010076) (w 0x1600380050056 0x8d400cc48f13e5 0x64407402b800e 0xec005802b1856))) (q (q (w 0x2744008400b800e 0x8d404383ab091e 0x2e0058007022e 0x123c34780290c79) (w 0x24615800a8023 0x444074009800a 0x1c01d80050012 0x1f8c013827c800b)) (q (w 0x2600380050076 0xe6c1a286210e99 0x1fa431e861d0686 0x1f7c24789f30d1e) (w 0xec00287e30012 0xd3a002c001000e 0x190c16a89850106 0x14003862f0592))))) (q (q (q (q (w 0x417540058002 0x2600082ee800f 0x3fa005c00105a9 0x416440118002) (w 0x9e00082ca8033 0x121a014c0010495 0x42c7402b8002 0xce00080f08063)) (q (w 0x1ada01ac00106bd 0x419a40378002 0xfe0008660807b 0x18aa020c0010271) (w 0x420e40438002 0xe60008038808f 0x6aa024c0010e4d 0x40d3404b8002))) (q (q (w 0x13e000807e809b 0xa3a028c0010535 0xcc00340018002 0xfc01a802480a7) (w 0xcc14f8374806b 0x1c013824104d6 0x2c00d8033009a 0x260258008800f)) (q (w 0x22026c04d0389 0x14a004c0250022 0xfc00440118016 0x961748eac8013) (w 0x75c0ed833d0011 0xfe1ab88de8013 0x2102029c08d0ef5 0x30ac417400f801e)))) (q (q (q (w 0xb4006882c80ab 0xc029811100aa 0x8601087ea801b 0x3c01681cf1079) (w 0x122420989c480ab 0x1f6c08884df104a 0x14ec14e800505ea 0x360018053001a)) (q (w 0x3a02bc74b1079 0x15c006802106c6 0x18a45bb400d80aa 0x6c00580110096) (w 0x6e0018497000a 0x11840bb8843027d 0x12b424b800b0092 0x212c07980430956))) (q (q (w 0x137c6298d0b146e 0x3600686450006 0xa401c803f06ed 0xe6346811709be) (w 0x8dc2db822f0099 0x342c2dc8ae30532 0xec17a8039008e 0x143468051022e)) (q (w 0xfe1b28ba88073 0xe400080190c5e 0x1408b808700a2 0xe443cc882a8073) (w 0xe600680390076 0x10e002802f0fc1 0xe41c8802f0fd1 0x2dc43f400d801a)))))))) (q (q (q (q (w 0x137c5758d4515de 0x142c686450cae 0x11e009800e8073 0x20ba024c0bf0115) (w 0xec024804b8026 0x2402780408093 0x97c2d5882f0fc6 0x34023803b0092)) (q (w 0x20b415c88948013 0x176458d800f005a 0xc0298009001a 0x22344164003800a) (w 0xa401680350236 0xc0108019001e 0x2c6c0254003801a 0xc045803b0012))) (q (q (w 0x35fc3f6400f801a 0x8601d84df105e 0xa4341802b0049 0xc01d800f0042) (w 0x1400685d90012 0xbc00a80008007 0x152c02240018bb2 0x28d46a2857d0c1e)) (q (w 0x191426f89df0912 0x35841ac801f0b1a 0xbd408887db0036 0x600680030002) (w 0x3400080390085 0x28ac08b40018006 0x9c1b3400989be 0xd5c3aa80330022)))) (q (q (q (w 0x1c58d8d61123a 0x1e004803b0222 0x1c515802f0fc5 0x137c00180010076) (w 0x4c40c4001801a 0x32bc00b40038002 0x1494011870b049e 0x221c00d80790ac6)) (q (w 0x20443f782350222 0x440680030c8a 0xbc3ef4007800a 0x26a2003c001000e) (w 0x8dc00283ab003a 0x8d40888c2b0532 0x205434680030cae 0x4406803b101e))) (q (q (w 0x2032004c005000e 0x1400c8001007e 0x203c00487df0c5e 0x1e00080070076) (w 0x2b441a381330079 0x8d40888887062e 0x2bbc6a288110fde 0x2034003858d1c22)) (q (w 0x1400186450002 0x6000800b006e 0x131c00886290061 0x80050066) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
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
  intro h28 h36 h43 h44 h52 h58 h59 h63 h64 h78 h79 h92 h96 h100 h106 h107 h122 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2677677 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4095,(R u1 Z3 1),(R u1 Z3 1)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1937 101),Z2908⟩,⟨Z178,(R u85 Z1167 85),(R u43 Z2183 43),Z3302⟩,⟨(R u106 (R u78 Z503 78) 106),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2467,Z3632⟩,⟨(R u21 (R u1 Z836 1) 21),Z1659,(R u37 (R u21 Z2720 21) 37),Z3982⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4144,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1045 21),(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u96 Z1217 96),(R u37 Z2291 37),Z3327⟩,⟨Z546,(R u85 Z1475 85),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3747⟩,⟨Z903,(R u106 Z1758 106),Z2778,Z4008⟩⟩,⟨⟨⟨Z88,Z4165,Z88,Z88⟩,(R u85 (R Z1075 u69 69) 85),(R u36 Z2024 36),(R (R Z3104 u92 92) u122 122)⟩,⟨(R Z401 u80 80),(R u57 Z1245 57),(R u106 (R u78 Z2362 78) 106),Z3473⟩,⟨(R (R Z614 u80 80) u92 92),(R u78 Z1536 78),Z2613,Z3866⟩,⟨Z941,(R (R (R u36 Z1840 36) u44 44) u164 164),(R u63 Z2814 63),Z4031⟩⟩,⟨⟨Z141,(R u85 Z1111 85),Z2064,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z462,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u63 Z2390 63),Z3524⟩,⟨(R (R u78 Z719 78) u80 80),(R u96 (R u79 Z1582 79) 96),Z2677,Z3920⟩,⟨Z979,(R u101 Z1896 101),Z2875,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4099,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1021,(R u101 Z1941 101),(R u57 Z2923 57)⟩,⟨(R Z190 u100 100),Z1180,(R (R (R (R u43 Z2193 43) u44 44) u59 59) u171 171),(R u96 Z3306 96)⟩,⟨Z515,(R Z1389 u92 92),(R Z2484 u80 80),Z3641⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 (R u1 Z1678 1) 37),(R u101 (R u85 Z2746 85) 101),Z3986⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4149,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u21 Z1053 21),(R u101 Z1995 101),(R u121 Z2944 121)⟩,⟨(R u79 Z334 79),Z1221,Z2325,Z3415⟩,⟨Z565,(R u85 Z1490 85),Z2579,Z3769⟩,⟨Z922,(R u36 Z1771 36),Z2793,Z4013⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1080 21),(R u36 Z2030 36),(R u57 Z3112 57)⟩,⟨Z406,(R u121 Z1265 121),Z2369,Z3491⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u96 (R u78 Z1540 78) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3900⟩,⟨Z945,(R u37 Z1873 37),Z2829,Z4037⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),(R Z3206 u122 122)⟩,⟨(R u78 Z486 78),Z1331,(R u79 Z2417 79),Z3557⟩,⟨(R u79 Z762 79),(R u79 Z1591 79),Z2684,Z3924⟩,⟨Z983,Z1905,(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4135,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1034,(R u37 Z1960 37),(R u57 Z2927 57)⟩,⟨Z247,Z1195,(R u106 Z2262 106),(R u96 Z3310 96)⟩,⟨(R u43 Z522 43),Z1393,Z2488,Z3666⟩,⟨Z883,(R u101 (R u65 Z1704 65) 101),Z2766,Z3999⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4154,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1061 85),(R u101 Z1999 101),(R u121 Z3040 121)⟩,⟨(R u79 Z346 79),(R u96 Z1225 96),(R (R Z2351 u14 14) u42 42),Z3430⟩,⟨Z576,Z1507,(R Z2588 u122 122),Z3816⟩,⟨Z926,(R u43 Z1782 43),Z2798,Z4020⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1103 85),Z2046,(R u121 Z3138 121)⟩,⟨(R u1 Z420 1),(R u121 Z1277 121),(R u106 (R u78 Z2373 78) 106),Z3501⟩,⟨(R u79 (R u78 Z647 78) 79),Z1544,Z2641,Z3909⟩,⟨Z957,(R u37 Z1885 37),Z2851,Z4044⟩⟩,⟨⟨(R u36 Z157 36),(R u21 Z1142 21),(R u106 Z2154 106),(R u63 Z3225 63)⟩,⟨(R u106 Z495 106),(R Z1339 u122 122),Z2439,Z3602⟩,⟨(R (R u79 Z773 79) u80 80),(R u96 Z1641 96),(R Z2696 u100 100),Z3932⟩,⟨Z990,(R u37 Z1910 37),Z2895,Z4086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4139,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1039 u92 92),(R u37 Z1971 37),(R u121 Z2936 121)⟩,⟨(R u78 Z290 78),(R u96 Z1213 96),Z2276,Z3319⟩,⟨(R u79 Z539 79),(R u21 Z1455 21),Z2541,Z3742⟩,⟨Z898,(R u36 Z1728 36),Z2770,Z4003⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4158,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u85 Z1066 85),(R u36 Z2017 36),(R Z3099 u122 122)⟩,⟨(R Z376 u136 136),Z1231,(R u106 Z2356 106),Z3449⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 Z1527 96),(R Z2593 u122 122),Z3823⟩,⟨Z930,(R u36 Z1819 36),Z2806,Z4027⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1107 85),Z2053,Z3166⟩,⟨(R u65 Z443 65),Z1294,(R u43 Z2383 43),Z3517⟩,⟨(R u78 Z702 78),(R u63 Z1566 63),Z2645,Z3913⟩,⟨Z969,(R u101 Z1891 101),Z2859,Z4048⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1156 85),(R (R u106 Z2167 106) u122 122),(R (R (R u63 (R Z3233 u59 59) 63) u64 64) u191 191)⟩,⟨Z499,Z1358,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3610⟩,⟨Z795,(R u96 (R (R Z1655 u80 80) u92 92) 96),Z2700,Z3936⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1933 101),Z2903,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4096,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1938 101),Z2909⟩,⟨Z179,(R u85 Z1168 85),(R u43 Z2185 43),(R u96 Z3303 96)⟩,⟨(R u106 (R u78 Z504 78) 106),Z1384,Z2478,Z3633⟩,⟨(R u21 (R u1 Z842 1) 21),(R u37 (R u1 Z1666 1) 37),(R u101 (R u85 Z2736 85) 101),Z3983⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4145,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1046 21),(R u101 Z1986 101),(R u121 Z2941 121)⟩,⟨(R u79 Z331 79),Z1218,(R Z2299 u173 173),Z3328⟩,⟨(R u79 Z550 79),(R u85 Z1482 85),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3749⟩,⟨Z906,(R Z1761 u100 100),Z2790,Z4009⟩⟩,⟨⟨(R u1 Z90 1),Z1076,Z2025,Z3105⟩,⟨(R Z403 u80 80),(R u57 Z1248 57),(R u106 Z2366 106),Z3475⟩,⟨(R (R Z616 u80 80) u92 92),(R u96 Z1537 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3868⟩,⟨Z942,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R u63 Z2815 63),Z4032⟩⟩,⟨⟨(R u36 Z148 36),(R u85 Z1112 85),(R u57 (R u43 Z2076 43) 57),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z473,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u63 (R u43 Z2394 43) 63),Z3525⟩,⟨(R (R u78 Z720 78) u80 80),(R u96 Z1584 96),Z2678,Z3921⟩,⟨Z980,(R u101 Z1898 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4058⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4100,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1022,Z1957,(R u57 Z2924 57)⟩,⟨(R Z191 u100 100),Z1182,(R (R (R (R u43 Z2194 43) u44 44) u59 59) u171 171),Z3307⟩,⟨(R u43 Z516 43),(R Z1390 u92 92),(R Z2485 u80 80),Z3661⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 (R u65 Z1692 65) 101),Z2753,Z3990⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4150,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1057 21),(R u101 Z1996 101),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u79 Z335 79),(R u96 Z1222 96),Z2329,Z3417⟩,⟨Z566,(R u85 Z1493 85),Z2580,Z3773⟩,⟨Z923,(R u43 (R u36 Z1773 36) 43),Z2794,Z4014⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1081 21),Z2031,(R u63 (R u57 Z3117 57) 63)⟩,⟨(R u1 Z408 1),(R u121 Z1268 121),(R u78 Z2370 78),Z3495⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u96 Z1541 96),Z2629,Z3901⟩,⟨Z946,(R u37 Z1875 37),Z2838,Z4041⟩⟩,⟨⟨(R u36 Z154 36),(R u21 Z1133 21),(R u106 Z2145 106),(R Z3207 u122 122)⟩,⟨(R u106 Z489 106),(R (R Z1336 u92 92) u122 122),(R (R Z2429 u107 107) u127 127),Z3560⟩,⟨(R u79 Z763 79),(R u79 Z1596 79),Z2686,Z3926⟩,⟨Z985,(R u37 Z1906 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4062⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4136,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1036 u92 92),(R u37 Z1961 37),(R u57 Z2928 57)⟩,⟨(R u78 Z284 78),Z1198,(R u106 Z2265 106),(R Z3311 u127 127)⟩,⟨(R u43 Z528 43),Z1447,(R u57 Z2490 57),Z3668⟩,⟨Z894,Z1712,Z2767,Z4000⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4155,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1062 85),Z2009,Z3052⟩,⟨(R Z349 u69 69),(R u96 Z1226 96),(R (R Z2352 u14 14) u42 42),Z3443⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1518,(R Z2589 u122 122),Z3817⟩,⟨Z927,(R u43 Z1785 43),Z2802,Z4021⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1104 85),Z2047,(R u121 Z3150 121)⟩,⟨(R Z429 u137 137),(R u121 Z1280 121),(R u106 (R u78 Z2374 78) 106),Z3503⟩,⟨(R u79 (R u78 Z648 78) 79),(R u78 Z1545 78),Z2642,Z3910⟩,⟨Z959,(R u37 (R Z1888 u5 5) 37),(R Z2853 u127 127),Z4045⟩⟩,⟨⟨Z158,(R u21 Z1143 21),(R u106 Z2158 106),(R u63 Z3227 63)⟩,⟨(R u78 Z496 78),(R (R Z1340 u92 92) u122 122),Z2444,Z3603⟩,⟨(R (R u79 Z774 79) u80 80),(R u96 Z1647 96),(R Z2697 u100 100),Z3933⟩,⟨Z992,(R u37 Z1911 37),Z2896,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1040 u92 92),(R u37 Z1972 37),(R u121 Z2937 121)⟩,⟨(R u78 Z291 78),Z1214,(R u37 Z2278 37),Z3321⟩,⟨Z541,(R u21 Z1456 21),Z2547,Z3743⟩,⟨Z899,(R Z1737 u42 42),Z2771,Z4004⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4159,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u85 Z1068 85),Z2019,(R (R Z3100 u92 92) u122 122)⟩,⟨Z382,Z1235,Z2358,Z3469⟩,⟨Z600,(R u96 (R u78 Z1529 78) 96),Z2594,Z3824⟩,⟨Z932,(R u36 Z1825 36),(R u63 Z2811 63),Z4028⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1108 85),Z2057,Z3168⟩,⟨(R u65 Z449 65),Z1296,(R u63 Z2385 63),Z3519⟩,⟨(R u78 Z705 78),(R u63 Z1571 63),Z2646,Z3914⟩,⟨Z970,(R u101 Z1892 101),Z2862,Z4051⟩⟩,⟨⟨Z172,(R u85 Z1157 85),(R (R u106 Z2168 106) u122 122),(R (R (R u63 (R Z3234 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 Z500 106),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3611⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u96 (R Z1656 u80 80) 96),(R u37 (R u21 Z2710 21) 37),Z3937⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),Z2904,Z4092⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4097,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1016,(R u101 Z1939 101),Z2910⟩,⟨Z181,(R u85 Z1170 85),(R u43 Z2188 43),Z3304⟩,⟨(R u106 Z505 106),Z1387,Z2482,Z3635⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 (R u1 Z1672 1) 37),(R u101 (R u85 Z2742 85) 101),Z3984⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4146,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u21 Z1049 21),(R u101 Z1987 101),(R u121 Z2942 121)⟩,⟨Z332,(R u96 Z1219 96),(R u101 Z2304 101),Z3384⟩,⟨(R u79 Z555 79),(R u85 Z1487 85),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3756⟩,⟨Z908,Z1765,Z2791,Z4010⟩⟩,⟨⟨(R u1 Z91 1),(R u21 Z1077 21),(R u36 Z2028 36),(R u63 (R u57 Z3106 57) 63)⟩,⟨(R Z404 u80 80),(R u57 Z1251 57),(R u106 Z2367 106),Z3488⟩,⟨(R (R Z617 u80 80) u92 92),(R u96 (R u78 Z1538 78) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3895⟩,⟨Z943,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R u63 Z2823 63),Z4034⟩⟩,⟨⟨Z149,Z1129,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R (R Z481 u14 14) u42 42),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u63 (R u43 Z2399 43) 63),Z3545⟩,⟨(R (R u78 Z721 78) u80 80),(R u96 (R u79 Z1585 79) 96),Z2680,Z3922⟩,⟨Z981,(R u101 Z1901 101),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4133,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1025,Z1958,(R u57 Z2925 57)⟩,⟨(R Z192 u100 100),Z1189,(R (R (R (R u43 Z2195 43) u44 44) u59 59) u171 171),(R u96 Z3308 96)⟩,⟨Z520,(R Z1391 u92 92),(R Z2486 u80 80),Z3663⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 (R u65 Z1698 65) 101),Z2764,Z3991⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4151,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1997 101),(R u121 Z3027 121)⟩,⟨(R u79 Z343 79),(R u96 Z1223 96),Z2332,Z3424⟩,⟨Z567,Z1496,Z2583,Z3774⟩,⟨Z924,(R u43 (R u36 Z1774 36) 43),Z2796,Z4017⟩⟩,⟨⟨(R u1 Z104 1),(R u21 Z1083 21),Z2035,(R u63 (R u57 Z3118 57) 63)⟩,⟨(R u1 Z414 1),(R u121 Z1271 121),(R u78 Z2371 78),Z3498⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u96 (R u78 Z1542 78) 96),Z2630,Z3902⟩,⟨Z954,(R u37 Z1876 37),Z2839,Z4042⟩⟩,⟨⟨Z155,(R u21 Z1140 21),(R u106 Z2147 106),(R Z3209 u122 122)⟩,⟨(R u78 Z491 78),(R (R Z1337 u92 92) u122 122),Z2435,Z3598⟩,⟨(R u79 Z764 79),(R u96 Z1634 96),Z2688,Z3927⟩,⟨Z988,(R u37 Z1907 37),Z2888,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4137,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1037 u92 92),(R u37 Z1969 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u78 Z287 78),Z1201,Z2268,Z3317⟩,⟨(R u43 Z532 43),(R u21 Z1449 21),Z2511,Z3670⟩,⟨Z896,(R u36 Z1724 36),Z2768,Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4156,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u85 Z1064 85),Z2011,Z3083⟩,⟨Z353,Z1227,(R (R Z2354 u14 14) u42 42),Z3445⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R (R Z1521 u14 14) u32 32),(R Z2591 u122 122),Z3820⟩,⟨Z928,Z1810,Z2803,Z4025⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1105 85),Z2051,(R Z3155 u127 127)⟩,⟨(R u65 Z434 65),Z1282,(R u78 Z2375 78),Z3505⟩,⟨(R u78 Z650 78),(R u78 Z1546 78),Z2643,Z3911⟩,⟨Z962,(R u101 Z1889 101),(R Z2856 u127 127),Z4046⟩⟩,⟨⟨(R u36 Z159 36),(R u21 Z1144 21),(R (R u106 Z2164 106) u122 122),(R u63 Z3231 63)⟩,⟨(R u78 Z497 78),Z1341,Z2450,Z3606⟩,⟨(R (R u79 Z775 79) u80 80),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R Z2698 u100 100),Z3934⟩,⟨Z995,(R u37 Z1913 37),Z2897,Z4088⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4142,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R Z1041 u92 92),(R u37 Z1974 37),(R u121 Z2938 121)⟩,⟨(R u78 Z293 78),Z1215,(R u37 Z2281 37),Z3322⟩,⟨(R u79 Z543 79),(R u21 Z1458 21),Z2548,Z3745⟩,⟨Z901,(R u106 Z1755 106),Z2776,Z4006⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4162,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1069 85),(R u36 Z2022 36),(R (R Z3101 u92 92) u122 122)⟩,⟨Z391,(R u57 Z1239 57),(R u78 Z2359 78),Z3470⟩,⟨(R (R Z612 u80 80) u92 92),(R u96 Z1530 96),Z2607,Z3825⟩,⟨Z934,(R u36 Z1831 36),Z2812,Z4029⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1109 85),(R Z2059 u100 100),Z3178⟩,⟨Z455,Z1305,(R u43 Z2387 43),Z3521⟩,⟨(R u78 Z714 78),(R (R Z1574 u15 15) u32 32),Z2674,Z3915⟩,⟨Z971,(R u101 Z1894 101),Z2863,Z4052⟩⟩,⟨⟨Z173,(R u85 Z1159 85),(R (R u106 Z2169 106) u122 122),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 Z501 106),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3612⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u96 (R (R Z1657 u80 80) u92 92) 96),(R u37 (R u21 Z2716 21) 37),Z3938⟩,⟨(R (R Z1012 u52 52) u148 148),(R u101 Z1935 101),Z2906,Z4093⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4098,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1018,(R u101 Z1940 101),Z2911⟩,⟨Z184,(R u85 Z1171 85),(R (R (R (R u43 Z2191 43) u44 44) u59 59) u171 171),(R u96 Z3305 96)⟩,⟨Z512,(R Z1388 u92 92),(R Z2483 u80 80),Z3639⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 (R u1 Z1677 1) 37),(R u101 (R u85 Z2745 85) 101),Z3985⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4148,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u21 Z1052 21),(R u101 Z1988 101),(R u121 Z2943 121)⟩,⟨Z333,Z1220,(R u101 Z2317 101),Z3412⟩,⟨(R Z562 u107 107),(R u85 Z1488 85),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3767⟩,⟨Z920,(R u43 (R u36 Z1770 36) 43),Z2792,Z4012⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1078 21),(R u36 Z2029 36),(R u57 Z3111 57)⟩,⟨(R Z405 u80 80),Z1256,(R u106 (R u78 Z2368 78) 106),Z3489⟩,⟨Z618,(R u96 Z1539 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3899⟩,⟨Z944,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R u63 Z2824 63),Z4036⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),(R Z3205 u122 122)⟩,⟨(R (R Z484 u14 14) u42 42),Z1319,(R u79 Z2412 79),Z3546⟩,⟨(R (R u78 Z723 78) u80 80),(R u96 (R u79 Z1587 79) 96),Z2682,Z3923⟩,⟨Z982,(R u101 (R Z1904 u69 69) 101),(R (R Z2882 u52 52) u184 184),Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4134,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1028,(R u37 Z1959 37),(R u57 Z2926 57)⟩,⟨(R Z193 u100 100),Z1194,(R u106 Z2261 106),(R u96 Z3309 96)⟩,⟨(R u43 Z521 43),(R Z1392 u92 92),(R Z2487 u80 80),Z3665⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 (R u65 Z1703 65) 101),Z2765,Z3992⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4152,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R u101 Z1998 101),(R u121 Z3029 121)⟩,⟨(R u79 Z344 79),Z1224,Z2343,Z3427⟩,⟨Z570,Z1500,Z2586,Z3810⟩,⟨Z925,(R u36 Z1775 36),Z2797,Z4018⟩⟩,⟨⟨(R u65 Z116 65),(R u21 Z1085 21),Z2045,(R u121 Z3137 121)⟩,⟨(R u1 Z415 1),(R u121 Z1274 121),(R u106 Z2372 106),Z3500⟩,⟨(R u79 (R u78 Z645 78) 79),(R u78 Z1543 78),Z2636,Z3905⟩,⟨Z956,(R u37 Z1879 37),Z2842,Z4043⟩⟩,⟨⟨(R u36 Z156 36),(R u21 Z1141 21),(R u106 Z2152 106),(R Z3210 u122 122)⟩,⟨(R u106 (R u78 Z492 78) 106),(R (R Z1338 u92 92) u122 122),Z2437,Z3601⟩,⟨(R (R u79 Z771 79) u80 80),(R u96 Z1636 96),Z2691,Z3931⟩,⟨Z989,(R u37 Z1908 37),Z2890,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4138,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1038,(R u37 Z1970 37),(R u121 Z2935 121)⟩,⟨(R u78 Z288 78),(R Z1206 u32 32),(R (R Z2274 u100 100) u107 107),Z3318⟩,⟨(R Z533 u15 15),(R u21 Z1452 21),(R u121 Z2516 121),Z3689⟩,⟨Z897,(R u36 Z1725 36),Z2769,Z4002⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4157,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u85 Z1065 85),(R u36 Z2016 36),Z3095⟩,⟨Z370,(R u96 Z1228 96),(R (R Z2355 u14 14) u42 42),Z3447⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R (R Z1524 u14 14) u32 32),(R Z2592 u122 122),Z3821⟩,⟨Z929,(R (R Z1813 u100 100) u107 107),Z2804,Z4026⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1106 85),Z2052,Z3158⟩,⟨(R u65 Z437 65),Z1288,Z2382,Z3506⟩,⟨(R u78 Z654 78),Z1553,Z2644,Z3912⟩,⟨Z967,(R u101 Z1890 101),(R Z2858 u127 127),Z4047⟩⟩,⟨⟨(R u36 Z160 36),(R Z1154 u151 151),(R (R u106 Z2166 106) u122 122),(R (R (R u63 (R Z3232 u59 59) 63) u64 64) u191 191)⟩,⟨(R u106 (R u78 Z498 78) 106),Z1353,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3608⟩,⟨(R u79 Z776 79),(R u96 (R Z1654 u92 92) 96),(R Z2699 u100 100),Z3935⟩,⟨Z1001,(R u101 Z1932 101),Z2898,Z4089⟩⟩⟩,⟨⟨⟨⟨Z35,Z4143,Z35,Z35⟩,(R u21 Z1044 21),(R Z1983 u167 167),(R u121 Z2939 121)⟩,⟨(R Z296 u69 69),(R u96 Z1216 96),(R u37 Z2284 37),Z3325⟩,⟨(R u79 Z544 79),(R Z1470 u157 157),Z2560,Z3746⟩,⟨Z902,(R u106 Z1756 106),Z2777,Z4007⟩⟩,⟨⟨⟨Z87,Z4163,Z87,Z87⟩,(R u85 Z1073 85),(R u36 Z2023 36),(R (R Z3102 u92 92) u122 122)⟩,⟨(R Z400 u80 80),(R u57 Z1242 57),(R u106 Z2361 106),Z3471⟩,⟨(R Z613 u80 80),Z1533,Z2610,Z3854⟩,⟨Z936,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2813,Z4030⟩⟩,⟨⟨Z139,(R u85 Z1110 85),(R Z2060 u100 100),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z459,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u63 (R u43 Z2388 43) 63),Z3522⟩,⟨(R (R u78 Z718 78) u80 80),(R u96 Z1580 96),Z2675,Z3916⟩,⟨Z972,(R u101 Z1895 101),Z2869,Z4056⟩⟩,⟨⟨Z175,(R u85 Z1166 85),(R u43 Z2181 43),Z3301⟩,⟨(R u78 Z502 78),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2466,Z3613⟩,⟨Z830,(R u96 (R (R Z1658 u80 80) u92 92) 96),(R u37 (R u21 Z2719 21) 37),Z3981⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1936 101),Z2907,Z4094⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
