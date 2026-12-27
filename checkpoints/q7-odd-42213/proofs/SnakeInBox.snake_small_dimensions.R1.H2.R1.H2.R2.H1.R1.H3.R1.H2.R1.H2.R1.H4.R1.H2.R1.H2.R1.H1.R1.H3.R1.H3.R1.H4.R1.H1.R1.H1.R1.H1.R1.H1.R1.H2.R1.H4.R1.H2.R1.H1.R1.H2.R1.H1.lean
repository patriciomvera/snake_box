import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s2508842 : Store4 := (node (node (node (node (node (lf 57349) (lf 26391030841380) (lf 53331750412361) (lf 69827176415294)) (node (lf 110510650499207) (lf 62125695688721) (lf 15101272279) (lf 3309875)) (node (lf 5838659591) (lf 69823216672815) (lf 53332689952801) (lf 117657408552976)) (node (lf 999903581216882830) (lf 43985364615176) (lf 1080994218401956012) (lf 126456051843126))) (node (node (lf 2483101701) (lf 8560118009301034107016) (lf 101553901283135817486237712) (lf 3260675)) (node (lf 112710479093893) (lf 132503030849681) (lf 122060556427418) (lf 3162443)) (node (lf 2214764553) (lf 4362584096) (lf 9445746396616225063072) (lf 10469802012)) (node (lf 303139) (lf 1695949) (lf 132507192058031) (lf 1597540))) (node (node (lf 1105927) (lf 12685025453) (lf 132505178546321) (lf 3326229)) (node (lf 114908697043081) (lf 3557179412) (lf 14832738461) (lf 3277149)) (node (lf 981886983818403986) (lf 47834058006599) (lf 60480052543526) (lf 1925283)) (node (lf 88255274378863047984037892) (lf 7315628109) (lf 62129655382064) (lf 131955757547606))) (node (node (lf 7305658333200028598407) (lf 4058562945784431820814) (lf 47834326425623) (lf 3309861)) (node (lf 10403111059) (lf 1515688) (lf 140202833862871) (lf 3211631)) (node (lf 10805797007) (lf 127008023109831) (lf 131957033582760) (lf 524340)) (node (lf 88859811084653856798556166) (lf 5302181903) (lf 679987) (lf 139654083887216)))) (node (node (node (lf 1106053) (lf 92919941079177) (lf 53331750412305) (lf 140754602934462)) (node (lf 110512261111941) (lf 35737416605713) (lf 123159866687688) (lf 3309887)) (node (lf 10256777044238822162438) (lf 11732696719620923899950) (lf 53332622835744) (lf 15771762704)) (node (lf 6509830173) (lf 128107132035271) (lf 62129856897103) (lf 1597504))) (node (node (lf 4630683653) (lf 1433773) (lf 114912858284177) (lf 3350935)) (node (lf 9731956871) (lf 132503030800529) (lf 6241869853) (lf 3293515)) (node (lf 1476558856) (lf 1630403) (lf 59930162520101) (lf 139648446742556)) (node (lf 1351843) (lf 1695939) (lf 140203773255855) (lf 17047249022))) (node (node (lf 2617434119) (lf 11611185293) (lf 8855378520966094717072) (lf 3277079)) (node (lf 7674638247921714299016) (lf 34638307581975) (lf 53332690001999) (lf 3277151)) (node (lf 414348759850450956) (lf 56629748359175) (lf 131407143297191) (lf 100066832859176)) (node (lf 92370051022980) (lf 14832738501) (lf 141303419314353) (lf 15772418144))) (node (node (lf 2751537159) (lf 16040468655) (lf 47834259308566) (lf 3260711)) (node (lf 3556941843) (lf 549473243359494170) (lf 17114603743) (lf 3342703)) (node (lf 10403111055) (lf 7896134315035445444742) (lf 1958123) (lf 15033172020)) (node (lf 127005875314855) (lf 14027448519) (lf 1007675) (lf 127005875314855)))) (node (node (node (lf 1335431) (lf 128104447385737) (lf 62128917192781) (lf 17249059056)) (node (lf 15944059559941) (lf 62126769446953) (lf 8255152219) (lf 3195205)) (node (lf 12282159239) (lf 17114325179) (lf 123709890896033) (lf 92369446043676)) (node (lf 6509830161) (lf 7969930299079227113608) (lf 69826438291535) (lf 819264))) (node (node (lf 11074084997) (lf 1532067) (lf 123709085556937) (lf 3326217)) (node (lf 927837190414786694) (lf 3691421747) (lf 6241755165) (lf 3244369)) (node (lf 1270064574820999186) (lf 55530236715013) (lf 59380406698020) (lf 12215148598)) (node (lf 24741763391493) (lf 1925339) (lf 62129856946257) (lf 126457259802696))) (node (node (lf 11208302727) (lf 3288719399) (lf 14832836805) (lf 3293467)) (node (lf 1204243) (lf 34088551759894) (lf 69825364418639) (lf 3228003)) (node (lf 103914386137229) (lf 12027736546106405347334) (lf 127558852591782) (lf 117659019165736)) (node (lf 25841275035655) (lf 15906480269) (lf 9445818464107209818288) (lf 1925220))) (node (node (lf 40133315338245) (lf 16040583343) (lf 119311441649815) (lf 3195179)) (node (lf 10182836931262867980292) (lf 12685099180) (lf 140202699579599) (lf 85771570872336)) (node (lf 12819030159) (lf 44535120453701) (lf 62129722662957) (lf 16107044916)) (node (lf 6715398561535624495238) (lf 14966972615) (lf 8188166236) (lf 6715398561535624495238)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034123428) (lf 62127843385361) (lf 3187075)) (node (lf 112709673787525) (lf 91882494582086001678942224) (lf 6376087579) (lf 3211591)) (node (lf 963870385950048390) (lf 17114325167) (lf 8302034753247350751392) (lf 13087506460)) (node (lf 10805813393) (lf 8560262142083443753096) (lf 13503584177088541343790) (lf 17046683712))) (node (node (lf 13221601413) (lf 3288703013) (lf 123709085556881) (lf 3178773)) (node (lf 44533509398537) (lf 3691405331) (lf 14832853149) (lf 3277139)) (node (lf 14698127515) (lf 13490495621) (lf 1892455) (lf 14362632278)) (node (lf 55528088969221) (lf 6241787981) (lf 62129789829200) (lf 123159664394326))) (node (node (lf 13355835527) (lf 3154436111) (lf 1810629) (lf 3293473)) (node (lf 5570224147) (lf 104465954168982) (lf 123710025195735) (lf 3244397)) (node (lf 8117414157133615939732) (lf 113812943986823) (lf 132506789404841) (lf 15771959336)) (node (lf 56627600613383) (lf 6376005711) (lf 1007699) (lf 131956831289446))) (node (node (lf 4899086345) (lf 35737416622121) (lf 122060287959190) (lf 3326251)) (node (lf 1237015) (lf 35738356211759) (lf 9371954918371161194702) (lf 100065222246416)) (node (lf 999887088542466190) (lf 43985364631620) (lf 7315693613) (lf 109963377180726)) (node (lf 1384489) (lf 14966972559) (lf 2089087) (lf 1384489))))) (node (node (node (node (lf 155653) (lf 22542538801160) (lf 62127843434569) (lf 69826371108926)) (node (lf 110512261111943) (lf 35737416605737) (lf 14564384969) (lf 3211583)) (node (lf 5838921751) (lf 11732417495893935570990) (lf 53332555735073) (lf 123154966773776)) (node (lf 1318945) (lf 114912455614661) (lf 130307833036972) (lf 15772074038))) (node (node (lf 4630585349) (lf 483373) (lf 101553901350691461298487312) (lf 3293443)) (node (lf 112711552966797) (lf 97318390276241) (lf 1810525) (lf 3195211)) (node (lf 17593662603272) (lf 35738289045536) (lf 6913040483) (lf 126454307012636)) (node (lf 319523) (lf 1679555) (lf 140203907735759) (lf 15436636262))) (node (node (lf 1543577607) (lf 11879686285) (lf 132506252353681) (lf 3162391)) (node (lf 114910844559501) (lf 29140413874196) (lf 1826911) (lf 3293533)) (node (lf 1286173) (lf 56630151028807) (lf 56631426072614) (lf 16107462768)) (node (lf 95119098552453) (lf 14027432133) (lf 141303419363537) (lf 139652339056726))) (node (node (lf 1122313) (lf 11879702695) (lf 52232641372183) (lf 3326245)) (node (lf 84672462880915) (lf 1531963) (lf 15101321431) (lf 3244399)) (node (lf 14966595739) (lf 118211393151111) (lf 128108541313192) (lf 1597492)) (node (lf 88859811120685952352403462) (lf 7449862223) (lf 67076786634802) (lf 88859811120685952352403462)))) (node (node (node (lf 1335429) (lf 97318121824393) (lf 53331750395977) (lf 1153061708313116862)) (node (lf 110512261177481) (lf 62126769446957) (lf 1794139) (lf 3326271)) (node (lf 12282159251) (lf 11732696719070832541742) (lf 53332488618016) (lf 131951059927056)) (node (lf 35736342732817) (lf 114912455598217) (lf 62129856897071) (lf 13422362688))) (node (node (lf 4630814725) (lf 1417379) (lf 132506252353743) (lf 3178761)) (node (lf 11745239183) (lf 797232803100295312) (lf 6510321741) (lf 3342667)) (node (lf 2147663880) (lf 1613893) (lf 55531981545509) (lf 11275624488)) (node (lf 1368227) (lf 1794255) (lf 8855513644349823500462) (lf 117661166649416))) (node (node (lf 4764917767) (lf 15906218149) (lf 6107619411) (lf 3293463)) (node (lf 7674638256168252850316) (lf 34088551858214) (lf 69825498701911) (lf 3293535)) (node (lf 86322065875085) (lf 56630687948871) (lf 130857454854342) (lf 11274813480)) (node (lf 94569074278532) (lf 15906480325) (lf 9445818464107210014928) (lf 131956428636256))) (node (node (lf 4899020807) (lf 12819226791) (lf 51682885550102) (lf 3309863)) (node (lf 1946329093) (lf 12819341499) (lf 140202699612375) (lf 3252619)) (node (lf 12819062935) (lf 8486430125394151096454) (lf 1941613) (lf 819252)) (node (lf 127004935774343) (lf 14966989007) (lf 8523833435) (lf 127004935774343)))) (node (node (node (lf 1597575) (lf 128105521225897) (lf 53331750395921) (lf 17249059040)) (node (lf 9887797121271134789636) (lf 62125695639569) (lf 6241869851) (lf 3227973)) (node (lf 14429642887) (lf 12819292335) (lf 141302345441489) (lf 10469408796)) (node (lf 6510092321) (lf 8560226109437932765320) (lf 69826438291503) (lf 15435874368))) (node (node (lf 13221568645) (lf 1925307) (lf 132505178579145) (lf 3326221)) (node (lf 1187857) (lf 3959857203) (lf 12839366271999406604316) (lf 3293521)) (node (lf 1270064576834265106) (lf 1459208065542299652) (lf 55531914428452) (lf 1335360)) (node (lf 55528357437477) (lf 1053962173398220994) (lf 62129856946225) (lf 15772221512))) (node (node (lf 13355786375) (lf 4228259887) (lf 1810649) (lf 3178785)) (node (lf 1543675923) (lf 105015642742935) (lf 12913153249393756520526) (lf 3309923)) (node (lf 121506572181645) (lf 12027736550504854511622) (lf 1071984270166769830) (lf 123156577386536)) (node (lf 56628003282983) (lf 8707854109071898083468) (lf 9445818464106941382832) (lf 16107044964))) (node (node (lf 2751537157) (lf 16040452239) (lf 122609976533143) (lf 3244331)) (node (lf 10537312403) (lf 1564735) (lf 14967038159) (lf 10939924496)) (node (lf 14966513807) (lf 40136939708425) (lf 7584194637) (lf 17046683700)) (node (lf 8486322024707362447522) (lf 16040714439) (lf 999532) (lf 8486322024707362447522)))) (node (node (node (lf 1089541) (lf 8560081976655523119240) (lf 62128917192721) (lf 3195139)) (node (lf 95118293082253) (lf 91882494649641645491191824) (lf 4501428942933745877018) (lf 3227975)) (node (lf 2214780949) (lf 1144019321196298414) (lf 9445746397716005191840) (lf 109961632350236)) (node (lf 15100813469) (lf 745549) (lf 13503584176538181550126) (lf 13423370312))) (node (node (lf 11074183301) (lf 7315267629) (lf 132505178579089) (lf 3227925)) (node (lf 2951623176328392572936) (lf 92484965266054652776169490) (lf 15101305037) (lf 3342675)) (node (lf 120407060603027) (lf 13758931077) (lf 56631493189671) (lf 15033720928)) (node (lf 55528894341157) (lf 7315529805) (lf 62129789829168) (lf 14362116182))) (node (node (lf 11208417415) (lf 7449468967) (lf 120960776175764) (lf 3178789)) (node (lf 3025491222364862709779) (lf 101167352037526) (lf 140202833862875) (lf 3309933)) (node (lf 8117414155484147122316) (lf 127008023060679) (lf 128108608430249) (lf 131952670539816)) (node (lf 56628540203047) (lf 7449747535) (lf 1007667) (lf 139653412798566))) (node (node (lf 4899282953) (lf 62125695688745) (lf 118761685827734) (lf 3178801)) (node (lf 3691175955) (lf 69823350956087) (lf 1843297) (lf 9664200720)) (node (lf 999903581619568790) (lf 360328107062231048) (lf 13429734148748914294828) (lf 117659958689846)) (node (lf 26940786663461) (lf 16040714383) (lf 69826438225983) (lf 26940786663461))))) (node (node (node (node (lf 155655) (lf 26391030841352) (lf 44535523123217) (lf 140754603065566)) (node (lf 92918464454789) (lf 26941055115281) (lf 123709622509769) (lf 3244351)) (node (lf 47832446984211) (lf 11732696719620923932726) (lf 53332622934096) (lf 9664495632)) (node (lf 2214830097) (lf 128106595147973) (lf 1957999) (lf 131953610063926))) (node (node (lf 1409392645) (lf 483375) (lf 123709085573321) (lf 3318163)) (node (lf 918828892453707908) (lf 132503030833321) (lf 6510321755) (lf 3244363)) (node (lf 17593662603272) (lf 4362469408) (lf 1594330349893869602) (lf 15771861020)) (node (lf 417827) (lf 1794253) (lf 140203773452495) (lf 1925315))) (node (node (lf 2617319431) (lf 15906250925) (lf 8855446076609906966728) (lf 3211543)) (node (lf 6493974569610265067656) (lf 3557064724) (lf 53332690034775) (lf 3342685)) (node (lf 51129505521685) (lf 56630687899719) (lf 60480052314150) (lf 17046986878)) (node (lf 94569275629730) (lf 14832771277) (lf 141303419347177) (lf 15033204832))) (node (node (lf 1140924423) (lf 12819243183) (lf 51682885648454) (lf 3211559)) (node (lf 1220629) (lf 4228341787) (lf 140202833862863) (lf 3285391)) (node (lf 10805764239) (lf 127008023044231) (lf 131957033337000) (lf 13422362676)) (node (lf 127005338443943) (lf 7449731087) (lf 1040507) (lf 127005338443943)))) (node (node (node (lf 1597573) (lf 128104984289447) (lf 62127843418185) (lf 140203706269886)) (node (lf 900812293645844612) (lf 62125695672337) (lf 6376104027) (lf 3350935)) (node (lf 14429642899) (lf 12819325111) (lf 141302345490641) (lf 139647641436176)) (node (lf 53330676293661) (lf 128107668971721) (lf 69826572574799) (lf 14362001472))) (node (node (lf 9463472261) (lf 1925293) (lf 123709085573265) (lf 3227913)) (node (lf 13892722831) (lf 1080961229026328744) (lf 53332555702301) (lf 3178833)) (node (lf 2147647496) (lf 55530505183301) (lf 59930162274341) (lf 426019)) (node (lf 1351717) (lf 1925327) (lf 9372026984762365821102) (lf 123158724870216))) (node (node (lf 4765048839) (lf 15906349229) (lf 5839151123) (lf 3195163)) (node (lf 7674638256168252850312) (lf 34088551858198) (lf 69825498701903) (lf 3318163)) (node (lf 103914386186381) (lf 56630687883271) (lf 130857454854310) (lf 13087604776)) (node (lf 1368103) (lf 13758931085) (lf 9445818464107210014896) (lf 139653010145376))) (node (node (lf 40134925950983) (lf 11745419407) (lf 122610110881991) (lf 3326247)) (node (lf 3557007381) (lf 12685107355) (lf 14967070935) (lf 3187075)) (node (lf 14966546583) (lf 8486466157489704943750) (lf 7584194661) (lf 15435874356)) (node (lf 100617059360903) (lf 16040730831) (lf 8523833403) (lf 100617059360903)))) (node (node (node (lf 1335443) (lf 128105521160329) (lf 62128917192777) (lf 17248944352)) (node (lf 86321394720901) (lf 62126769446929) (lf 6376087635) (lf 3293509)) (node (lf 14429905047) (lf 140200551833775) (lf 141302345375905) (lf 100066027552796)) (node (lf 53330676293649) (lf 8560262138234951729288) (lf 61029808201775) (lf 1925184))) (node (node (lf 10000375941) (lf 1053944579064430754) (lf 114912724066449) (lf 3293455)) (node (lf 26939175837705) (lf 3557187603) (lf 15101305051) (lf 3162451)) (node (lf 10537361555) (lf 1459221259950268420) (lf 486444291670442020) (lf 1597603)) (node (lf 29139809902597) (lf 1679437) (lf 62129856716849) (lf 131954818023496))) (node (node (lf 10134610055) (lf 7449485359) (lf 1777861) (lf 3211553)) (node (lf 3422724115) (lf 855785096552431766) (lf 12913288357932669026382) (lf 3342691)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 130857387475110) (lf 11275108392)) (node (lf 30239321546759) (lf 1695823) (lf 9445818463007429755056) (lf 17046683748))) (node (node (lf 4899020805) (lf 8781505959783715618958) (lf 122060287959238) (lf 3260715)) (node (lf 10537312389) (lf 35738356244535) (lf 17114587351) (lf 92368640737296)) (node (lf 14966841495) (lf 44535120453641) (lf 7584194605) (lf 12214337590)) (node (lf 8486285992611741450374) (lf 13893165199) (lf 999516) (lf 8486285992611741450374)))) (node (node (node (lf 872488965) (lf 8560118005452542083208) (lf 101553901350691461298487368) (lf 3227907)) (node (lf 112710479126669) (lf 97318524493969) (lf 14967087323) (lf 3293511)) (node (lf 1543675913) (lf 35738356162593) (lf 9445746397716005126304) (lf 117658213859356)) (node (lf 15100813457) (lf 745551) (lf 140203907735783) (lf 14362894422))) (node (node (lf 13221798021) (lf 7315234853) (lf 132506252353737) (lf 3277077)) (node (lf 2951695242168969052172) (lf 29140480991253) (lf 15101304989) (lf 3178845)) (node (lf 120409073885339) (lf 918844288368394372) (lf 61029808136231) (lf 1335396)) (node (lf 55528894275589) (lf 6241755205) (lf 508967238280806448) (lf 126458199326806))) (node (node (lf 13355901063) (lf 4228243471) (lf 1761367) (lf 3195173)) (node (lf 10134659219) (lf 104465886920854) (lf 15101321435) (lf 3342701)) (node (lf 8117414157133615890572) (lf 118210990497927) (lf 132506789159081) (lf 139649252048936)) (node (lf 56628540137479) (lf 6375989319) (lf 811091) (lf 16108052592))) (node (node (lf 79791760605864921497911300) (lf 35737416622097) (lf 999917878962077846) (lf 3211569)) (node (lf 5838659603) (lf 69823350956079) (lf 53332690051153) (lf 13087408144)) (node (lf 999903581619568782) (lf 40136872591368) (lf 132507057627309) (lf 123157516910646)) (node (lf 22542605918217) (lf 8781650092566125265038) (lf 69827176546398) (lf 22542605918217))))) (node (node (node (node (lf 1161947396767268868) (lf 26391030824968) (lf 62128917192783) (lf 140754603065534)) (node (lf 110510650499205) (lf 62125695672361) (lf 15101272265) (lf 3277119)) (node (lf 47832446984199) (lf 11732696719620923932718) (lf 53332622934048) (lf 126453501706256)) (node (lf 4362346525) (lf 119311039013063) (lf 69826572574823) (lf 139650191573046))) (node (node (lf 2483200005) (lf 1342104577880981538) (lf 132505178595529) (lf 3326211)) (node (lf 1216014783430647814) (lf 132503030833297) (lf 53332555816989) (lf 3260747)) (node (lf 2147663892) (lf 1614019) (lf 59930162520133) (lf 131951865233436)) (node (lf 811043) (lf 1925325) (lf 140203773452463) (lf 16107724912))) (node (node (lf 4764803079) (lf 12684992677) (lf 8265082710607389065360) (lf 3227927)) (node (lf 7674566190327676371080) (lf 1499191) (lf 69825498701915) (lf 3211615)) (node (lf 144131132739452940) (lf 47833655336967) (lf 128108608413863) (lf 11274715176)) (node (lf 774711505958748292) (lf 14027432077) (lf 141303419314385) (lf 126458870415456))) (node (node (lf 40133315338247) (lf 11879702671) (lf 51682885648406) (lf 3227943)) (node (lf 1946329107) (lf 8254906427) (lf 15101321423) (lf 3309935)) (node (lf 14966595727) (lf 8486466157489772093634) (lf 1941739) (lf 14362001460)) (node (lf 100616656707719) (lf 4058707078566841466894) (lf 1007707) (lf 100616656707719)))) (node (node (node (lf 1204359) (lf 128104984289445) (lf 44535388905489) (lf 141304358904033)) (node (lf 1155085) (lf 35737416572945) (lf 6241869907) (lf 3178821)) (node (lf 118209782145171) (lf 140200551866551) (lf 141302345474265) (lf 10940022812)) (node (lf 4362346513) (lf 8560262142083443769540) (lf 69826572574767) (lf 15033172032))) (node (node (lf 10000343173) (lf 1925295) (lf 132505178595473) (lf 3293449)) (node (lf 13892968591) (lf 1080961229026328720) (lf 6510321693) (lf 3211601)) (node (lf 1270046982634954770) (lf 42336097181701) (lf 59380406698052) (lf 1335348)) (node (lf 29140078370853) (lf 1794243) (lf 1974385) (lf 13422592072))) (node (node (lf 10134560903) (lf 15906218125) (lf 1522266157846519826) (lf 3244315)) (node (lf 7674638256168252833928) (lf 30239925518358) (lf 69825364451415) (lf 3162467)) (node (lf 121506572230797) (lf 12027664488512367419398) (lf 1071984270166769830) (lf 109962437656616)) (node (lf 30239724216359) (lf 14832738445) (lf 8892402629997261095088) (lf 15435874404))) (node (node (lf 1140924421) (lf 16040452263) (lf 122610110881943) (lf 3162411)) (node (lf 3556941829) (lf 12819325083) (lf 17114587355) (lf 3219847)) (node (lf 12819062927) (lf 1646665) (lf 62129722662989) (lf 1925172)) (node (lf 127005875298439) (lf 14027448463) (lf 8255283293) (lf 127005875298439)))) (node (node (node (lf 1597587) (lf 6789194545579406164104) (lf 53331750363153) (lf 3162371)) (node (lf 95117487743109) (lf 91880723694654925561987088) (lf 8255168603) (lf 3342661)) (node (lf 118209782145159) (lf 17114325175) (lf 9445746397716005191888) (lf 10469507100)) (node (lf 10625756967207516209168) (lf 8560262142083443769480) (lf 13503521126143398363182) (lf 16107044928))) (node (node (lf 11074117765) (lf 1417261) (lf 132506252353741) (lf 3326223)) (node (lf 26940249612297) (lf 3959873587) (lf 123709890977949) (lf 3227987)) (node (lf 12550643867) (lf 13758963909) (lf 59380406452260) (lf 13423108168)) (node (lf 55528894308389) (lf 5436448837) (lf 62129722499121) (lf 139651399532616))) (node (node (lf 11208351879) (lf 4228243495) (lf 1777813) (lf 3244321)) (node (lf 1812127763) (lf 104465954168998) (lf 12913288357382577635406) (lf 3178861)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 132506789404873) (lf 126455112319016)) (node (lf 56628540153895) (lf 5436465223) (lf 1007715) (lf 15772467302))) (node (node (lf 2751602697) (lf 1450033) (lf 999917878962077846) (lf 3309867)) (node (lf 85771907383428) (lf 69823350956091) (lf 17114587343) (lf 9664102416)) (node (lf 855771900466610318) (lf 44535120437257) (lf 7315693645) (lf 13087719478)) (node (lf 8486322024707295297670) (lf 16040845519) (lf 884828) (lf 8486322024707295297670)))) (node (node (node (lf 1409359877) (lf 8560118009301034123400) (lf 101553310987325458780586000) (lf 3252619)) (node (lf 112711552868493) (lf 132503030849705) (lf 14967070875) (lf 3342663)) (node (lf 2214780937) (lf 4362584112) (lf 9445746397715736690848) (lf 123155772080156)) (node (lf 123705863938193) (lf 181425459019852) (lf 132507192058063) (lf 15033983072))) (node (node (lf 7231862348606289805445) (lf 11879686309) (lf 123709085524113) (lf 3293461)) (node (lf 97316510998665) (lf 3557179428) (lf 123709890863261) (lf 3244381)) (node (lf 12550627475) (lf 1630279) (lf 60480052543558) (lf 15436374118)) (node (lf 88253503491431971867082756) (lf 7315497029) (lf 62129789599792) (lf 15772336214))) (node (node (lf 13356032135) (lf 7449600047) (lf 52232641470535) (lf 3227941)) (node (lf 10403094675) (lf 1515702) (lf 123710025162959) (lf 3162479)) (node (lf 10805797015) (lf 127007083520135) (lf 131957033582792) (lf 12214255668)) (node (lf 88858040197222780681601030) (lf 7449731143) (lf 811059) (lf 17047576702))) (node (node (lf 92918464454791) (lf 62126769446959) (lf 122060220711062) (lf 3326257)) (node (lf 3691175943) (lf 69823216705591) (lf 53332690051105) (lf 109960827043856)) (node (lf 999903581619536014) (lf 43985364631560) (lf 131957302050988) (lf 12214632502)) (node (lf 26940786647049) (lf 1712209) (lf 69827176546366) (lf 26940786647049))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x11923f1c34508c9 0x18023f2c34b0992 0x176430047e78bca 0x5fc02e83fc8fd3) (w 0x9a6132826909ce 0x11d21c9c55b0725 0x177c16747eb89e2 0xd1423547ed8a86)) (q (w 0xc040e782ca8fdf 0x196c33981c1044e 0x185c30e86190c3e 0x161c2ff47f1800e) (w 0x139c26e83b28fe7 0x1fde2f084668feb 0x11da3fcc2b10599 0xb023fdc4df06aa))) (q (q (w 0x1b9433447fd81da 0x1ffe291853e8cd3 0x11e2400c6ef0d45 0x200e3b3877309ea) (w 0xb62402c31705a9 0xd6c23d4807862e 0x202e27184789013 0x1194406c5d90bf9)) (q (w 0x11f61ae847c901f 0x1932408c2fb0c01 0x204e363864d8dde 0x96612e82590595) (w 0xb0a40ac33708b5 0x189432548178562 0x19dc36686a88c4b 0x203a325c227073e)))) (q (q (q (w 0x621f0c3e107ca 0xbcc16c43e586ba 0x89c3148678901f 0x20662ef85328cf3) (w 0x8d2323c6eb0c8d 0xd7423d481b847e 0x1304079845a903b 0x7a42a9481f866e)) (q (w 0x208e18782349043 0x18021f2c32907c9 0x19dc11348258bd6 0x156c0f5821e8cef) (w 0x4ee09d84a0904f 0x20a61b083570f55 0x1eda415c4af0be9 0x15b42fb482d89ea))) (q (q (w 0x20c62608814905f 0x13e2419c2fb0595 0x5dc1f8849f893e 0x2004370483582fe) (w 0x20e62cb8837873e 0x1c33986eb0c39 0x20f615882be9077 0x119241fc5d70a61)) (q (w 0xbec19148418996 0x211615882ca9087 0xc6a423c1b70a65 0xc6e0bf817905de) (w 0xe62313c6290c4d 0x6dc1004629810e 0x212e2f285f49093 0x142a426c56d0f81))))) (q (q (q (q (w 0x9142e5484f882a 0x160e2e585830ba6 0x17ca428c10308d5 0x16cc2f948538aea) (w 0x215e07c812a90ab 0x1a42cc41b0a11 0x5ea30ec61f0c3a 0x15b43da461f826e)) (q (w 0x1dc095485b8f5e 0x217e03d837c90bb 0x17c2430c6790dd1 0x10541bf4863877e) (w 0x89a433c07b10cb 0x19cc113483b9076 0x21a62ef82ca8ce7 0xe7a435c5d70a5d))) (q (q (w 0x4e425046a58d4a 0x33a437c4ef10db 0x1e437a48718332 0x62438b487380f6) (w 0x176c30048758326 0x186430b800690ef 0x18660c485068c2f 0x183243cc0f908d5)) (q (w 0x3fc095487b89de 0x21fe072812690fb 0x97c2cb82f710c1 0x4b2430c5fd0c02) (w 0xac4167488180ea 0x22160cc815c9107 0xb3a2dac5b50a11 0x4aa443c4690bc2)))) (q (q (q (w 0xc5c306488980f6 0x2236077812c9117 0x562447c1b70405 0x26c0654891826a) (w 0x22562ed85f49127 0xa9c06548978582 0x226e03d888e9133 0x2276079813501c5)) (q (w 0x1d2a44fc3110c19 0xb02450c77503d2 0x4e40ac48a38bb6 0x37e06f8178914b) (w 0x17c2453c06306fd 0x200436348a98ada 0x22ae26b8801873e 0x2c2176c2ed05e1))) (q (q (w 0x3e4234426d84da 0x22be195845a915b 0xc92458c3e90a31 0x177c29848b3830e) (w 0x1ec10248b58586 0x22e62ee853e916f 0x10641bf48bb88d2 0x2be057817c917b)) (q (w 0x8d245fc5870bf9 0x137c23a48c18b4e 0x231626c84749187 0x1bfa463c10f08f5) (w 0x1502464c07b00ee 0x1bbc34848cb8a46 0x17402f82da8d23 0x16442c9864a919b)))))) (q (q (q (q (q (w 0x23462ee8542919f 0x1482469c5d70a7d 0x17942fe48d58862 0x1d8c3b787f491af) (w 0x2366271851e8feb 0x236e26c84b70a35 0x181246ec56d0be5 0x151c16d48df8b0a)) (q (w 0x128c22d454788f6 0x238e055827491c3 0x734472c33f0aa1 0x23a6468846891cf) (w 0x206a475c48108f1 0x14c2a8481b84ca 0x23be20c838091db 0x5fa313c627000d))) (q (q (w 0x2a406648f18156 0xc5618a882291e7 0x16ea411c4e108f1 0x161430648f58b0e) (w 0x23e620c85c091ef 0xd1447dc5230a85 0x23fe05683fc91fb 0x240621e8557072d)) (q (w 0x2402481c5e50bfd 0xbcc304490186be 0x8d41888608920b 0xdc12481c6920f) (w 0x92602b826c838f 0x7ca0e3c1a9038d 0xca41b641f38356 0xdb62b485aa84db)))) (q (q (q (w 0xdaa1b3c32906cd 0xca41b4436b8652 0xcf6193833c86d3 0x7c22d5c4850ff5) (w 0x6ac0fb41f18356 0x7d60d581f483ef 0x16022d6c5690b59 0x159c2bf45818ace)) (q (w 0x7260d481c88aff 0x7120e5c1a90395 0x6a440d41c58352 0x77e0d181de8ff7) (w 0x7820f1c1a303c5 0x69415d41a38346 0x6fe0d081be83c3 0x209a0e0c1a10381))) (q (q (w 0x13441f042bb8106 0x99e133826887c3 0x1a134c1a10fe1 0x186c00346238c46) (w 0x1e31080068c37 0x89a310c66f044d 0x19d4113466f8ce2 0x78634081e0844f)) (q (w 0xe7a338c6a1073d 0x1a9c1cf46758d46 0x1a86354839e8d03 0x113a1cfc6ab073d) (w 0x1ae422746a38d6e 0x1aa635d844e8d4f 0x1492227c6b5089d 0x1b5429246ab8da2))))) (q (q (q (q (w 0x1ade36985248d6b 0x190a292c6cf0a49 0x1bb436f46438dda 0x188637686208d73) (w 0x113a338c6ed0ce1 0x1bb4292444f8dda 0x1976377865c8a4b 0x19ba30dc6ef0c35)) (q (w 0x1bbc33a466f8dde 0x18b6375862c8ceb 0x197a31dc6eb0c75 0x1bac333465f8dd6) (w 0x1a4e37586928ccf 0x1a8a34dc6eb0d35 0x1bac35546a38dd6 0x1e37280068d57))) (q (q (w 0x1a02113c6e5044d 0x1b3431746818dca 0x18d636686348c5f 0x194231fc6cd0c7d) (w 0x1b3432c46518d9a 0x1a5636686948cb3 0x1aca34ec6cd0d39 0x1b3436146b38d9a)) (q (w 0x1b0e36686ca8d77 0x1a82311c6cd0c45 0x1a3434546a18d9a 0x18de34686368d17) (w 0x19b2331c68d0cc5 0x1a34318466d8d1a 0x190634686408c63 0x19fa319c68d0c65)))) (q (q (q (w 0x1e9400c467f8d1a 0xea61d480188d1b 0x62193c3270031 0xe8c00c43298652) (w 0xebe1d780188747 0x62365c74d0031 0x1e6c00c46cd8f42 0x1b463c480188d9f)) (q (w 0x62369c7a90031 0x1e7400c46d58f4e 0x1b963bb80188dbf 0x62375c7a30031) (w 0x1d8c00c46ed8f3e 0x1bf637e80188ddf 0xeca00cc7190031 0x1cd41d94017802e))) (q (q (w 0x3600683b28e33 0x1c62009c0130765 0x1d0434643b38e82 0x1ad60d386b48d1b) (w 0x149235bc1a70d6d 0x69c3554525834e 0x1aae39586ca834f 0x1b3a365c73d0d99)) (q (w 0x1ccc36846cd8e6e 0x1b463a286d28d9f 0x1b7a369c7430da9 0x1cc437246d58e72) (w 0x1b9639f86ea8dbf 0x1bba375c73b0dd9 0x1bcc37e46ed8e5e 0x6638780188ddf))))))) (q (q (q (q (q (q (w 0xafa379c1b71169 0x20ea37ec1b71032 0x6d438cc2b50566 0x154239ac2c50582) (w 0x1394009473f83d2 0x8fc0e5474d89b6 0x7ac2ad82bb043a 0x1d8e15882c08577)) (q (w 0xa543bbc56d11f1 0x10f42ae83968f13 0x8ec1df864a8f37 0x1db23cec5310a66) (w 0x18723cfc765068a 0x119c235844d068e 0x1dc42c3876c8f43 0x1e9614a83228f47))) (q (q (w 0x1e9e272842b0a2d 0x87416b830f0ff5 0xc3e0f48559043e 0x16743d4c1e90a99) (w 0x1fee0db82be8fe3 0x213a40dc8dd0bb6 0x175c2f848278326 0x10541c048b58a62)) (q (w 0x74c0ec883a9213 0x242e07d861c9077 0xe7a412c4c71049 0x16e2486c4070822) (w 0x3ac096490f8ade 0x244e14883249223 0x192248ac10d01c5 0xb32324c109000e)))) (q (q (q (w 0x246607d89178572 0xc2248dc4c70a0d 0xb32182c305044a 0x1c31e43098bc2) (w 0x246e253891a8c7b 0x247637d81990e2d 0x150a48fc4f508e9 0xd543f5492183ae)) (q (w 0x248e07386228fd7 0x249629185870a7d 0x3400980170d9d 0x24a604a80ce924f) (w 0x1b42495c1d5059d 0x24b63ef800d0026 0x24be04a8087019d 0x312479c08111e5))) (q (q (w 0x3fc48549318136 0x11f6089847c9217 0x2372499c56d0a5d 0x5a40aa49358bca) (w 0xf3401c833c926f 0x24ee2f485f49273 0x24f612982550bfd 0x19ea49fc33f06fd)) (q (w 0x1ab214dc29b0c42 0x250e21089418ce2 0x1a5a4a2c35b08e9 0x251e01483330c4e) (w 0x238a4a4c48308f1 0x4544a448e38626 0x25362ef85429297 0xb4233fc67f073d))))) (q (q (q (q (w 0x17c24a7c25304a2 0x25462bb83b710d6 0x3c24a9c5290bc5 0x13d43cc463d8c7a) (w 0x255e025854292ab 0x256612a82511195 0x14fa4adc5230a61 0x257e1ee895d87c6)) (q (w 0x14ca4abc04912ad 0xcca4b0c1b90052 0x148c2974963876e 0x259e20086a492cb) (w 0x25a61de83c10a6d 0xb724b5c3030bfd 0x17b4300496d822a 0xd6c2a5496f85ee))) (q (q (w 0x25ce291895692e3 0xdfa4bac4f50c19 0xf6c2fe497780f6 0x17ca4bcc4cd0a12) (w 0xbdc190497b8af2 0x25fe296838092fb 0x17ca4a9c5ef12a5 0x10041bf486b90d6)) (q (w 0x260e069863c9303 0xe024c2c03d064d 0x20fc4bd4987882e 0x1a443e49898af2) (w 0x5c00986ca9317 0x8ec2fb498d801a 0x18342ce8614931f 0x1cc10349918c12)))) (q (q (q (w 0x120c40449938372 0x252e27a894a932b 0x26122a9c59d0aa5 0x1e5449341a98352) (w 0x26163718596924f 0x1b2a4cbc5ed0bfd 0x73416e49998226 0x267600b83289337)) (q (w 0x267e35086db0af5 0x15324d0c6e90b2d 0x26962ab89a38b3a 0x269e13c82830ced) (w 0x5c00680130da9 0x1a1c18549a98f7e 0xd6c2ce854a9357 0x26be08b847a935b))) (q (q (w 0xcfc23f49b186ba 0x26d64b7864a9367 0x26b24dbc33106f9 0x120c4a249ad8aae) (w 0x33c0b280c8928b 0x3e419f847682cb 0x26ee18c86089373 0x26f626684c70d41)) (q (w 0x26fe26684c70d49 0x24b63ef80171259 0x17024e0c115100d 0x104c28549c38ada) (w 0x271625785068827 0x1f7a4e3c4170a11 0x26ca4e4c5690c0a 0xd744ce49cb81f2)))))) (q (q (q (q (q (w 0x4c369499d86aa 0x17c24e6c7dd002e 0x13cc23a49cf8bce 0x21c1cb49d186aa) (w 0x11041cb49d38882 0x9c41b649d58102 0x2766027839093af 0x1b424edc3bd0665)) (q (w 0x168c2c149dd8226 0xa8405580ca8b07 0x261e03c89868543 0x277e1bc83dd0a11) (w 0x277a4f0c663037d 0x1ac09549df8802 0x27964ac832293c7 0x14ba4aec34312b9))) (q (q (w 0xcf24f3c32d0aee 0x148c4ae43cb8796 0x257e4af850893d3 0xb2a4f5c6950db5) (w 0xb3a4f6c2f903b6 0x188c48589ef83ba 0x14fa4f8c6770ce6 0x257c4f9c3db07ae)) (q (w 0x2a404a86ce92bf 0x16624fac0cd019e 0xb406549f78dc2 0x16742e7402d819a) (w 0xc924fdc55913f3 0x13ac23a49fd8512 0x280608686ca93ff 0x280e2ce85570a95)))) (q (q (q (w 0x17d23f8c5590fe1 0x11cc1b44a058bb2 0x271a1f8c05d07e2 0x54c05249c78322) (w 0x3341218035079e 0x15b44354153818e 0x23b602888ec879f 0x1702503c4150a11)) (q (w 0xd0c29f4a098836 0x23443f14a0b8b12 0x42c08886aa91a3 0x3f40808626941b) (w 0x283e352839f0f42 0xd041f0c3e107cd 0x148c49943e78b1a 0x284e03c88ee9423))) (q (q (w 0x141a45ec0791179 0xc9250ac4a5098a 0x40c234498f931e 0x28660c98126942f) (w 0x116a42ac8550bfd 0x146250dc0f50672 0x110c28e4a1d833a 0x288621d83d2943f)) (q (w 0x288e2d283570a95 0x22c2512c59d0c09 0x139430548b189be 0xfbc0bf4a278b46) (w 0x28ae274860a9453 0x702516c0ed0ec5 0x161429f4a2f8cbe 0x28ce2f288109463))))) (q (q (q (q (w 0x11e251ac19d0a3d 0x86a51bc47500ba 0x11fa51cc0630552 0x16c23d4a3b8226) (w 0x28fe03c812a947b 0x275e30289d70c11 0x28ca520c2a90ba5 0x64442c4a438996)) (q (w 0x29162ed82cc90b3 0x146a523c36308fd 0x61c1904a498902 0x11f6271847c9497) (w 0x1472526c4310a31 0x138428b4a4f897a 0x62e0c5832494a3 0x14622c0c24f0b01))) (q (q (w 0xbec18f4a5389ce 0x295e0cd851894ab 0xbec1664a59897e 0x40c52ec2b114b7) (w 0x28d62748a3494bf 0x298621d809d019d 0x1422531c0e50ec5 0xdac23a4a658986)) (q (w 0x29a617982dc94cf 0xb72535c43d0731 0xbcc18f4a6d862e 0x29c612d859894df) (w 0xc7a539c1e905b5 0x13843024a7584ee 0x150c0e68a6c94ef 0x156c044821c94f3)))) (q (q (q (w 0x29f6043839094f7 0x183c1d0842b0b05 0x29fe3fb82ce8b07 0x2a0625f809d02ad) (w 0xe641f9805304d9 0x12341cf4a83871e 0xc043254a858782 0x96c0ef4a8785fe)) (q (w 0xde2544c53f0a86 0x15cc20685f1077a 0x23fe21488fe9517 0x2a361bf811f0a11) (w 0x50206fc0dd01bd 0x1fdc16642ef85de 0x344e64a8f8206 0x189c54249cd8fba))) (q (q (w 0x17d416085f3004e 0xbc10b4a91857e 0x1c641604a938076 0xbbe17781788e33) (w 0x86a415c5e51055 0x2a5604281c30546 0xdb254bc23d0bed 0xafa139c27307f6)) (q (w 0x134234436d952e 0x14c254bc107059e 0x69415f4a998ada 0x128c42541a18342) (w 0x1ae635c8598834b 0x4b2406c80d08cd 0xefc1bc4a9b80ee 0x2a7e34086a6953b)))))))) (q (q (q (q (q (q (q (w 0x2a862c284c30c15 0x2a8e2f284cb0bf9 0x23aa552c4af0a15 0x6140964aa789ea) (w 0x6860d0872c9553 0x1cb62a683f306d1 0x11aa555c5850b71 0x1cb439f4aad8236)) (q (w 0xf461e88580955f 0x14822c0c0e5115d 0x64c28348af87d6 0x4440bf4ab18996) (w 0x10f424385209567 0xf5c2ec8840956b 0xcfc4534ab792f2 0x24e649c845a914f))) (q (q (w 0x121423e4ab982ba 0x1e9e30787a688fb 0x160a540c19f1501 0x2415d4583875a) (w 0x262611c89888577 0xf9a4fac19913e9 0x20c15d43e789a2 0x25461dc89508577)) (q (w 0x211a1f3c40307cd 0x3ac49148478a46 0x4543ba49238342 0x2af60db883c9577) (w 0x2afe35286930665 0x80a560c1bd0585 0x287a561c1d900d2 0x1acc36d4a1f8c1e)))) (q (q (q (w 0x2b1e1ff837e958b 0x2b2622680fd08d1 0x21a42a04acb868a 0x14fa434c25504a6) (w 0x2b3e2918acd868a 0x2632568c1030251 0x121c28b498d8fa2 0x1140ef4ad3887a)) (q (w 0x4ac069894695ab 0x119a56bc1a1025a 0x1b1c26a4ad981fa 0xd142344adb8cea) (w 0xcb42b7852e95bb 0xae4167456f8bba 0x40c53f4adf820a 0x15b441f88dc95c3))) (q (q (w 0x15542b488c095c7 0x3400b86ee9183 0x146a572c7090026 0x138423f48af915e) (w 0x10dc25f851c95cf 0x123c24a850495d3 0x94412d85be95d7 0x125624a86a695db)) (q (w 0x2ba353c18f13f9 0x17c23b40af8632 0xd6c46249fd80b6 0x29f619c8a7c95df) (w 0x2bc62f584cf0bf9 0x192a579ca450bfd 0x2bd60d084cf09a2 0x2bde21c842d0019))))) (q (q (q (q (w 0x2be628483b90a0d 0x233a430c1a110c1 0x68439a48cf8342 0x20ee0d0883a8e6b) (w 0x185a3cec1a10f39 0x68400346178342 0x186e0d0861a800f 0x1872313c1a10c4d)) (q (w 0x684311461d8342 0x19de0d086768c47 0x19ca33cc1a10cf1 0x68431046738342) (w 0x19be0d0866e8c43 0x1e82113c1a1044d 0x68432447a18342 0x26d60d089b48c93))) (q (q (w 0x269a325c1a10c95 0x68414d49a78342 0x251e0d089468537 0x260a31ec1a10c79) (w 0x68448549838342 0x27c60d089f09217 0x2a1a507c1a1141d 0x68438c4a878342)) (q (w 0x6860d08a908e33 0x1aaa548c4010c95 0x19ac0d14afb81e6 0x188c33b4afd8c46) (w 0x2c061a4854295ff 0x2c0e4a182890c95 0x2c1603e86170c55 0x2c1e0e086230cc1)))) (q (q (q (w 0x2c26339866703bd 0x1baa585c4150b7d 0x1f2400b800d0026 0x2c3e313839e961b) (w 0xc8419282f5134d 0x27160c689c49623 0xb3c589c5df0a81 0x76c1808844962b)) (q (w 0x2c660878478962f 0x56e0ad816302b9 0x192a0b1c1b70585 0x17dc2f485e70aee) (w 0x9340ae4b1b8bea 0x1af4259424f849e 0x2c7624986bd8ce2 0xafc1608027160d))) (q (q (w 0x13441a08464963f 0x26ae11389aa9643 0x1542591c1bb057d 0x1a92592c1eb06ca) (w 0x165a593c4c9098a 0xc543064b2984aa 0x116c01783909657 0x40c1664b2d8672)) (q (w 0x7a42aa4b2f8562 0x2cce0e685549663 0x1f4259ac4cb0fcd 0x15340e68201036e) (w 0x6dc1034b378ad2 0x153402f854a9673 0x23342aa4b3b8ad2 0xd42466c56903de)))))) (q (q (q (q (q (w 0x28ea59ec6a50d36 0x17943f94b3f86ca 0x2d0e4a0841e9683 0x2bc426584d10776) (w 0x161c47a880d0b7e 0x2d1e2ba864a968b 0x1dba5a4c1d715c1 0x75c1024b4b836e)) (q (w 0x2d2e5a58206969b 0xb563c1811505a9 0xb5a5a7c34506f1 0xcfc2a74b51839a) (w 0x2d562f285f096a7 0x21e616e833f10f1 0x26343ac881b0edd 0x2d5e1d683a70762))) (q (q (w 0x221a5acc56d0b75 0x7a419f87830206 0x1efc2a6854b039a 0x178a4b8c56912e2) (w 0x4142334b5b889a 0x155c2ad82ac96bb 0xaba5afc22f045a 0x1c925b0c397087e)) (q (w 0x130c4454b63897a 0x2cdc3b74b658ad2 0x50259bc75904ee 0x5060bf81810332) (w 0x11040c0c6130b95 0x1f4413b8b4a96cf 0x2d7c3d9875900f6 0x64c3ca4b37966e)))) (q (q (q (w 0x1e5413b83229697 0x2d2c2b4860d05e6 0x10544e14b698f92 0x15645b5c7d10fba) (w 0x2db63e48b3704ee 0x15340f488430f05 0x1efc4a287b316da 0x2d2c5b487df0996)) (q (w 0x2cdc3ca82770ad2 0x2dac3d948438f92 0x2cdc13b8b5f0ab2 0x15a43d44b4b8f92) (w 0x15a45a5854c8f53 0x73443b82ca96d3 0x210c3ef82fb16d2 0x2d2c59b87a90f06))) (q (q (w 0x21143b748438f2a 0x153417981cd16d3 0x1ea43c188430c1a 0x210e59b85691696) (w 0xc260818309142d 0x1f7a5a5ca750f29 0xbcc17d8b6b8c1a 0x1e545a58b6d8ad2)) (q (w 0x2dbc08a878296df 0xda2421c84311d6 0x2d7c1098843119a 0x1e0c0f487a90aaa) (w 0x2cdc1d6856916de 0x23365398b369087 0x11ac46681030f05 0xcfc2618b370426))))) (q (q (q (q (w 0xd943df884307e2 0x23362b4805f0a9a 0x29ce3ca827714a9 0x210c53984f50fbd) (w 0x1ea4109854696df 0xda42368b6f0f06 0x2cdc1d683f1119a 0x15a459843f19086)) (q (w 0x230453987de88db 0x1e0c1198741045a 0x152a2a3cb3708da 0x2cdc2b48547041a) (w 0xfc45af89708a8f 0x2d821f8cb370a8e 0xd145a245478f36 0x1f5c2c382771176))) (q (q (w 0x25d43ef479b87e2 0x1384306484385f6 0x25b43c148c18ad2 0x1f2446087df14aa) (w 0xc7c19282f30326 0x2c22466c79504ee 0x23d408088cb0ae2 0xaa43ee879b0b0e)) (q (w 0xbf4192818f0e12 0x7e413b82f705f6 0x15c61f887d70f2a 0x1f7c3cdc4e90c19) (w 0xc7c2b482f30ae2 0xc922b8c79504ee 0x25d63e489718326 0x1f4446687bf0ae2)))) (q (q (q (w 0x210a2b8c79504ee 0x29da421c56905e6 0xad441d48cd8ad2 0x148c4f94a738566) (w 0x187435887d10846 0xdf40ec802b076e 0x2b2c4bb8205040e 0x1f5c1a2827700f6)) (q (w 0x12043df46b187e2 0x299a598c7c90d62 0xeb42718b37946e 0x69428c4b4587e2) (w 0x2d1435887be96bf 0x16bc3e487b31662 0x8b415580b3055a 0x1ac62b88759045e))) (q (q (w 0x25360eb894d1065 0xf7c1a786270d3d 0x10c01082b908c6 0x253410082d10bfe) (w 0xbec5198b4d1066 0xc9a100c5e503ae 0xe3c4e988c713aa 0x231e2718b189067)) (q (w 0x18a41ae83390d19 0x20cc1ae88c70d1a 0x8043c18741090a 0xaac22186b106de) (w 0x1f24117822d055a 0xfc43eb85710eb2 0x1dba100c2770f2a 0x18a619587d1108e))))))) (q (q (q (q (q (q (w 0xe3a3a0c3f10fae 0xeb41368741090e 0x18a4535474187e2 0x8043a08081090e) (w 0xaac3e484430d62 0x1d64117822d055a 0x8061f887d70ae2 0x8b41568b670555)) (q (w 0x17e42b48567045e 0x1ac6100857109f6 0xc8a0a0c2f30281 0x9c324474194d2) (w 0x4ac09681d901a6 0x1ec5a68205040e 0x1ecc13b845d0326 0x15c43ac82010d62))) (q (q (w 0x20ce1f887d70f2a 0x4b41038027141d 0x16440c9807b15f2 0x1f8c2ec844b0bfa) (w 0x1ecc41987bf0996 0x1e5413b82010d62 0x15c43ac83f10fae 0xbcc07c82dc8403)) (q (w 0x110c30785ca8d63 0x23422e5c5670ad2 0x210c5b44833868a 0xd3408388e89087) (w 0x234613b8970918f 0x8043ef85cb0f92 0x8b42b882ab055a 0x1f42100c795045e)))) (q (q (q (w 0x12944a189f30a46 0x64c284850715f2 0x15c63ca83f10fae 0x2d2a474c1930645) (w 0x25362b4860705e6 0x25342e484fb0c29 0x197c339494d8402 0x258a4eac1bf13a7)) (q (w 0x27cc20f86af0d22 0x14bc2e0802b076e 0x1f5c29182770a62 0xdbc3e8856d07e2) (w 0x1f74157855f0166 0xfc4117822d0b92 0x28aa157c94d0402 0x14be2b4841f85e6))) (q (q (w 0x60c0c38b631569 0x1e5429782770646 0x8bc11682ad0ac6 0x14bc53a455f87e2) (w 0x25343e482af0f2a 0xbcc17d82d4855f 0x14be03d820685ab 0x31a2e4c2f312d9)) (q (w 0x84c1704691812a 0x1abc53782d68d5f 0x806100879504ee 0x8043c182fb1695) (w 0x8063ca82af0fbe 0x82e028820b03e9 0x7d40f9805f135d 0x1abe02f8a3c855f))))) (q (q (q (q (w 0x208c4fe82d303ed 0x8bc27088c10902 0x9dc4ba820107e2 0x23f43e842d38f2a) (w 0x1f5c4a6c201039a 0x1ecc16987bf07e2 0x1f5c4a687b285a7 0x138c23a494d87e2)) (q (w 0xabc1d681e706d6 0x8bc1f882010902 0x258c35781f692c7 0xfc4100822f0902) (w 0x602357c94d0f7e 0x161c3ee82a9088e 0x15a410687d11196 0x7342b383ad074e))) (q (q (w 0xfc43eb86af0402 0x1d620c0c2d30fbe 0x9dc3d98181116e 0xaba0c0c201039a) (w 0x18a41c842d38906 0xab415584410416 0x6040fa805f045a 0x1f5c3ac8201045e)) (q (w 0x504191405f87e2 0x121c3e484f90326 0xeb411985f900be 0x8b415582770762) (w 0x15c02d800f0f2a 0x8040c082d303ea 0x15c2007c3f1045e 0x157a02bc5af16ca)))) (q (q (q (w 0xab415585cb0c1e 0x1f2202fc22f045a 0x3c3ef805f00ae 0x2cc0f982ad06de) (w 0x8040c0822d0556 0x151a007c22f07e2 0x8b424388fb067e 0x604117820b039a)) (q (w 0xfc43eb8201041a 0x1ba2007c00f0fa2 0x17e2cc80578cf2 0x3c3e488d10f29) (w 0x5062c5864a801f 0x11aa0c0c5e50be5 0x7ce20a8345151a 0x7d654486230cd5))) (q (q (w 0x2b32100c4a5119d 0x1412105c7e30bba 0x2382106c4150996 0x1641b542338656) (w 0x148c0db8a988557 0xdfc1a287be855b 0x1c242238079119a 0x1ecc1ff83ad074e)) (q (w 0x3bc07489f085a7 0xfc623b87be8763 0x142407c84c30996 0x1c2403b81910256) (w 0xe241c684410eb2 0x17441ff85cd0aba 0xe3600785670ad2 0x2142223c90b0ce5)))))) (q (q (q (q (q (w 0x129428244f98996 0x157e07d81268a8f 0xb122b8c2b10edd 0x3642f145cb81d2) (w 0x187407482b50252 0x2c3a06cc3810662 0xacc15f462981d2 0x13342c885fc8d5f)) (q (w 0x2336179860c90a3 0x130c468c5690642 0x13ec309894d8a12 0xa44c149638326) (w 0x173c1ff896292db 0x1f7400785670ad2 0x271c14c49638f2a 0x234433a84c30cfa))) (q (q (w 0x279c4af8b1b094a 0x7e43e885231312 0x64c192832104a6 0x14e41b785630f2a) (w 0x234627d861312c6 0x1e0c1b481cd1085 0x1ea42a58b3b0a9a 0xdbc1d685690ab2)) (q (w 0xa0c15989aa9087 0xc8412882c9057e 0x4ac44781b7064a 0x1d643e8876f00f6) (w 0x17e446887d71086 0x1f7427d81930c26 0xd141f848438f2a 0xc6a1f8c37f067e)))) (q (q (q (w 0x40c3df8b250162 0xfc43eb87a90f06 0x1e40c7812b01f2 0x145428984430e12) (w 0x15a42e783ff0a1a 0x3c2b383ad045e 0x25cc06c40b18c1e 0x19f414c80790256)) (q (w 0xc9449e86730cde 0x17cc2bc852312fa 0x120428c40d98bca 0x48438c431b89c6) (w 0xdfc2c9807500d6 0xc6c3df8345159e 0x212c25180d90306 0xfc62f285f30af2))) (q (q (w 0x2234286c9730c45 0x108c15a80790256 0x19dc24786b30bc6 0x25f4192893d0c96) (w 0x17942f985790a46 0x123424787e28a27 0x61c18d86bd0f7e 0xfc44f985130306)) (q (w 0x279c3e4884b0946 0x262457f43f18a46 0xc8c48c85930a27 0x14564be82fb1206) (w 0x1192468c4bd0635 0x258e1a2844b099e 0x1f5c3e883f10edd 0x7e405885c70ab2))))) (q (q (q (q (w 0x1f743e4860f0fbe 0xfc60c783248163 0x110c38485c7851e 0x260e31086d692eb) (w 0x269a4d7c2b50c91 0x223419280490c46 0x4b409580d3111e 0xa0c10349fd80f6)) (q (w 0x27f43b74a2b8366 0x1efa4fec7d112fa 0x24f418d87e715ea 0x25a425182b3063a) (w 0x6dc42582bf040e 0x60c03d8a2b0bca 0x25d43e889fd0ede 0x108a4b4c7c90fba))) (q (q (w 0x25a43ac49419282 0x1f2430787df0162 0x2c63ca87dd1086 0x184c421c1931299) (w 0x173c1ff843d0f92 0x3c2b385690aba 0x2b5c423494d8f66 0x1dbc0c9812b12e6)) (q (w 0x12942fa49698fa2 0x25a403b89430bce 0x1f44291895112be 0x14224b4c1931086) (w 0x173c0f883ff16ca 0x1f5c2ab8b3b0a9a 0x13ec0c9861312d2 0x3c2b3822f0ad2)))) (q (q (q (w 0x1f744a687590f66 0x20ec4d3820483e3 0x25cc06989610c46 0x148c095812d1456) (w 0xb8416a832092c3 0x8be242822f055e 0x294157c10b1139 0x8b42438a7d0d1a)) (q (w 0x334054826d074e 0x1e0c117819d019e 0x1a403b85150e12 0x25f44b0806300e6) (w 0x1f5c3ac800f075a 0x61c4688724814b 0x14f4102422d8306 0x123c2338465023e))) (q (q (w 0x212c2f985770d7a 0x1f9c2fe831d0b22 0x121c25e85190986 0x61c39281830bca) (w 0x8b63e4822d0f7e 0x8be0ec834d11f5 0x1f243ac822d0149 0x1f7c2ab87d10fae)) (q (w 0x1f2421e860f0b9e 0x2c43d9894d03e2 0x1f7400785670ad2 0x110c38440a58f2a) (w 0x2c60c9818f0f92 0x1f24421838d0fbd 0x17441ff87b3087a 0x7c600785670ad2))))))))) (q (q (q (q (q (q (q (q (w 0x159c2b489750ba1 0xf74352422d801e 0x142c28484a50956 0xa430e822d0f92) (w 0x4ac096804b01a6 0x7c44bb807b0702 0x15a42e880b107fe 0x1dba0f8c00f0ace)) (q (w 0xb4c3ef80d981b2 0x1ecc05883ff0886 0x1f442ac87d70aba 0x17342e881f10eb2) (w 0x1f742b38569001e 0x130c06c89c8845b 0x1f4411687c90a12 0x15742ac87b30fae))) (q (q (w 0xffc05881f10eb2 0x15a405285cd0ba2 0x1e543ee800f0ace 0xe041de850a801f) (w 0x186c33e40a58816 0x2c614c807500d6 0x146206cc2f7132d 0x24d43e841f1890e)) (q (w 0x19640cb422d801e 0xb4e03d838084db 0x187216ac2570409 0x1e6a1c6c67303aa) (w 0x15a43cd43a7862e 0x17c21d6c7df05e6 0x243228ac5e7091a 0x159e2838509094a)))) (q (q (q (w 0x173607e81010c4d 0x192c346c5e90be5 0x1c965ab800e8e13 0x11943eb833f08d9) (w 0x3c2f5844b117e 0x2c242a047598e4a 0x22fc40685d70202 0x15bc325479b8b0e)) (q (w 0x1f443d9846507ce 0x1ea4236855b067e 0xbdc3ac879b0fae 0xb1c39281f9001e) (w 0x1c9627188ea88db 0x214c2364759822a 0x28cc2f282fd0f06 0xeb63e483ad001e))) (q (q (w 0x1e0c1d3c569074d 0xeb43f38a8f0fbe 0x179445f43ad8f92 0xeb61d6879488db) (w 0xbcc460822d0fbd 0x1e6e1d687bf0f92 0x1f243f383a70fbd 0x15c416647a98f36)) (q (w 0x15c627088eb01f2 0x15c43ef47b38f06 0xeb43df87c90fce 0xeb63cd87a90f06) (w 0x15c62df823b0b71 0x1f7c17986150c0d 0x13ec00785af0ad2 0xc823cdc22d075a))))) (q (q (q (q (w 0x1f463ca87a98326 0x18621d6c3ad0f36 0xee42df479b895e 0x3c0c3831d0d7a) (w 0xee41e085b88faf 0x1f5c192828b15ea 0x3c2fd82fd05ee 0x1f5e1d684cf09a2)) (q (w 0x221a3eec3470c39 0x210e0818047008a 0x2db244ec66f0cc9 0x15cc35e494d8986) (w 0x1344267884b0be6 0xeb41d387df0bca 0x61c00787bf0f92 0x1e0c4a68b2e92c3))) (q (q (w 0x1dbc3df83ad12c2 0x17c41dc85b88edf 0x1dbc3ca47838ae6 0x2dac3eb884a8edf) (w 0x130c2b4832105e6 0x1e543b787bf075a 0x1efe44e81a28edf 0x1eca3ebc11511d5)) (q (w 0x1f7c46082f3074e 0x8b63e4876f045a 0xe9e48685730b71 0x1dbe17e82f70ced) (w 0x214c3c189bd0f2a 0x3c1d685e50bf6 0x130c2b482f316d6 0x8b43e8822d075a)))) (q (q (q (w 0x8b646987f2801f 0x17421d6c41915d9 0x73416845698c1e 0x1e562eb85408ba3) (w 0x16fa209c4ab0825 0x13141cf47b384be 0x1f46083861c8f93 0x182a3efc1dd118d)) (q (w 0x97c2a0489d8c2a 0x7ec15f48c184ae 0x14120fdc31f108a 0x6cc33b48c7882a) (w 0x40409441b38d42 0x13410248d380d2 0xf8c1ec85be929b 0x1e960c787a492c3))) (q (q (w 0x1734313834d08d1 0x124624885e292d3 0x11944bac3df11ad 0x13a450f49c989a2) (w 0x28f6307875c93fb 0x13a418b860f0c15 0x9440f14a698b3a 0x80a535c203040e)) (q (w 0x1a0c1834a75809a 0x2a663368a6a94fb 0x170258cc53d05a1 0x201c3b94b1b852a) (w 0x78631181e0900f 0xe3a592c1bb0589 0x1542598c557087a 0x155c2a94b3b83de)))))) (q (q (q (q (q (w 0x2d2e3328a6a968b 0x2d361eb83df0b71 0xe7a5abc1af0589 0x8ec1034b618bd6) (w 0xac40d7826896c7 0x2a40304269836e 0x81412d85bc96cb 0x9ec33945bd84f6)) (q (w 0x19b40f14b67850e 0x78e1a08345073e 0x17c2053c25d014d 0xfec306425d8bb6) (w 0xc5c30443fb82fe 0x29d60238a7496d3 0x11a402480430405 0xefc2e04a7594ea))) (q (q (w 0xb5a5b5c90d073e 0x41406d4b6d8356 0xd1c036837c81b7 0x2dc611e820696df) (w 0x8d248bc105122d 0x3c18a4235801e 0x241e0078906862b 0x32187c00f061d)) (q (w 0x3c009400d801e 0x5e00780168027 0x26723a6c00f0e99 0x3c57b499d801e) (w 0x3e0078b2a95ef 0x2cae2f482b70bc5 0x17025b9c00d0dd9 0xf7456d4b758522)))) (q (q (q (w 0x2de617c867696ef 0x2dee12d82571205 0x19da5beca8715b5 0x89c3644b7f84a6) (w 0x2e0626a82f905ea 0x3400b80130dc9 0x154e2ac85529707 0x2a5a5c2c33f08d1)) (q (w 0xa0433b4b878562 0x5c0098b729713 0x2e36033837e9717 0x1aaa5c7c04306fd) (w 0x8d25c8c00d002e 0xbbc0bf4b938632 0x2e564ab8a8885df 0x2c7a5cbc5db057d))) (q (q (w 0x8e418f4b998a5a 0x17d25cdc2bf163e 0xd1c2344b9d972e 0x2e862918532973f) (w 0x182a5d1c27302fd 0x41c5cf4ba58b0a 0x2e9e2b68536973f 0x8d25d4c0650255)) (q (w 0x7025d5c29f054a 0xc3411a4bad8cb6 0x148c544430d8626 0x2ebe0c886fa8627) (w 0x18125d8c6650625 0x13dc5864bb387e6 0x15742e94bb589de 0x4c5c845d3887a))))) (q (q (q (q (w 0x2ede2c585be9723 0x2ee617c827f0645 0x245c5ddc2570345 0x163c2ff4bbd95be) (w 0x11a4021837c977f 0x175c3f94bc1868e 0x2f0e11e82be8fe7 0x1dbc2ff85b3063d)) (q (w 0x2f162f285f310a6 0x2ca62ff8b29063d 0x8d25e3c42b0a39 0xc7a30fc30d0c3e) (w 0x163c2dd4bc9927a 0x2f361dc83789797 0x5f2396c72d0aa1 0x15b43b54bcf84e6))) (q (q (w 0x16862d0854c97a3 0x2c9a5e9c103024d 0x7dc5494bd58c3a 0x2f2e49e8bca9527) (w 0x2f5e264834b08d5 0x2d1a5ecc1db0a81 0x12fc00b4b478ae6 0x2bb457e4bdb896e)) (q (w 0x17041ed85ba97bb 0x85410980cc97bf 0x241e4dd890697c3 0x4ac4ddc0790ded) (w 0x14ca5f1c183033e 0xbf45e44be5857a 0x2f9e03581289793 0x16142a74be98202)))) (q (q (q (w 0x2fb61a2892497d7 0x2b6a5f7c5cd073d 0xd1c5874bf192c2 0x2fd6022854297e7) (w 0x8740fbc26303ed 0x260c2bd4bf78442 0x64420d850a9307 0x2fee21b852097f3)) (q (w 0x2c9a5fec13902ad 0xd2c5874bff8cce 0x77457f4c01869a 0x2fae19f8bea9807) (w 0x8d2602c0ad0199 0x702603c2a3053a 0xa5450449d393a6 0x2de617a8b789413))) (q (q (w 0xb72604c06f0b99 0x841624c0b861a 0x303e20b837e981b 0x2172134c1b504d1) (w 0x167c2a7485d8322 0x30461ab854e8b3f 0x5c00680130d99 0x167e1ab859e9827)) (q (w 0x1c7a09ec13d0941 0x7345f54c15830e 0x17f417b88ce97d7 0xc445c94c178c02) (w 0x2e4e186817e8623 0x142260cc30d05b1 0x13dc6094c1b8812 0x13bc5c84c1d89de))))))) (q (q (q (q (q (q (w 0x3086034812a983f 0x2192611c2b30c95 0x16240a0406d80da 0x21960d782be8283) (w 0x167a577c48515dd 0xef44a3459f8aae 0x2be27b80ae984b 0x23424fec19d13f9)) (q (w 0xae406d48d18336 0x21a60ed886881b7 0x78a5dec0051779 0x113406d41e3868e) (w 0x309e03d8ad081b7 0x63c614c0790259 0xc34478861e9857 0x13dc2d288fe91e3))) (q (q (w 0x30b60c3812691ff 0xb0a2cdc0570b35 0x5c5b94c2f836a 0x13943a6c4db0e9a) (w 0x294e2128a5296e7 0x1d12472c8e51081 0xb5a618c1ab1346 0x2c7a619c1e9062a)) (q (w 0x1ec0964c358446 0x30e607e8126986f 0x2c9416281bd0e31 0x30ee0808466964b) (w 0x146261ec10b0dd9 0x2045b24c3f885a 0x31060f7835f0222 0xb6a621c03b08b5)))) (q (q (q (w 0x2adc2844c458356 0x311e17e8bbe956f 0x3062624c1b514d5 0x3d40ae4c19988a) (w 0x2b40bf4c45812a 0x332626c4e71897 0x313e056817f07d6 0x314611e82390b81)) (q (w 0x2aba629c2650469 0x1ac41904aaf83d2 0x2e2a62ac187185a 0x1dba62bc4f709de) (w 0x21e42a74c598516 0x1fa42fe82f30b0a 0x239626588e50bb2 0x31661908c590649))) (q (q (w 0x6f456083311031 0x112c2b786a49033 0xcf22b7c4670f42 0x8c2994c5b8786) (w 0x317e15982c098bb 0x2bcc2c28b530611 0x174608185d10206 0x2bf2579c43f0731)) (q (w 0x2fac4064b53889a 0x1bb25f5c4f914fe 0x3cc4484c6181e6 0x119c1808b529123) (w 0x2d4e0818a8f14fe 0x318e16282390649 0x2fae265810317d5 0x11aa602c08b1809))))) (q (q (q (q (w 0x41c1678c65809a 0x31a60cd871698cf 0x2fca5c2cb850e7d 0x2fce1c0837f065a) (w 0x20343d083df1309 0x186c5a5498588d6 0x31ae0c1812a9697 0xcd2636c1210701)) (q (w 0xedc1be4c6f8d1e 0x30860808c2098e3 0x1fa24f1c10113c5 0x2614406846704be) (w 0x29fc6328b52930b 0x63c51f4b538206 0xc8417b89a698cb 0x4ec00b4c73864a))) (q (q (w 0x31de2c2888a98eb 0x119a5c6c4191719 0x31ee2678c798896 0x259a5aec44d16b9) (w 0x259e57c85091236 0x31f618081cf1089 0x31fe14882950de9 0x4a640c0a9018d)) (q (w 0x24aa641c3c307da 0x39422d492b820e 0x1bf42c082c4990b 0x268633c89a08b03) (w 0x321e16282b5128d 0x322615881d7059d 0x5fa645c5dd08c9 0x2ac6278177093e)))) (q (q (q (w 0x313e3738598893f 0xa6a646c44b073d 0x1e4607429b84a2 0x323e26d8a24981f) (w 0x28fa648c1d711f9 0x2a8445d4c93830a 0x22ec1798ba49543 0x3da5d2c1030612)) (q (w 0x10c428b4c9581ba 0x130c2354c97890e 0x19da5d2c103174a 0x29d43114c9985fe) (w 0xacc15a8029134e 0x1fec37e82c50bc2 0x12b42854c9b836e 0x148c4af44ad8816))) (q (q (w 0x22fc2ec87e2993b 0xb5e0f782d6993f 0x2de2650c3c30889 0x328e19283210516) (w 0x3ac096801d028d 0x24bc47986aa803b 0x321c37e40eb8332 0x1732479c1b70ff6)) (q (w 0x1cc488492f80e6 0x321e039888c9223 0x32962c4834b0ffd 0x1fea559c0a91565) (w 0xa0c1924ca78bc2 0x32ae2c285ce9953 0x32b62fe825f0b2d 0x195a3f4c5d90fd2)))))) (q (q (q (q (q (w 0x185c3474caf8c3a 0x10d42148b909963 0x131425385069967 0x141c253890c996b) (w 0x161c57844a78a12 0x32e63508ca2996f 0x1f422b7c3410add 0x96c4fb4105820a)) (q (w 0x1f4656788fd0cea 0xdfc1bc80230669 0x32ee1a28ba493ef 0x32f607780e90c4d) (w 0x32fe2ee845f0a7d 0x3172660c1df1195 0x150a62ec88d037a 0x14da65fccbf14e2))) (q (q (w 0x3152661c0210046 0x4045834c5581da 0x49c63182c5056a 0x4b2583c0ed0582) (w 0x3b45838cc5981a 0x331e1a2885e960f 0x269c4918c390c45 0x61c190832505ee)) (q (w 0x332e2e686969993 0xb72666c5df1181 0x8e447a4ccf8222 0x109c219800c91eb) (w 0x26de03a89b6884f 0x3346080834d08d5 0x328a56cc44d15b1 0x334e0c38c2d1246)))) (q (q (q (w 0x7d61a28acb03e9 0x22ea583c187160d 0x151266ac101069a 0x2b3266bc8bb0592) (w 0x11aa3f9c5870fe6 0x40c18488bb0bf6 0x30d61598c3499b3 0x1b241bf866915a9)) (q (w 0x150c56d84d5081a 0x1fbc56e85dd0896 0x1d41be4669868a 0x2b6c363861b065e) (w 0x11ac22583e309aa 0x40c3ef8a171176 0x19a2364cacb068a 0xd1445d858b0b12))) (q (q (w 0x186c49188808cd3 0x11aa3efc6650cd6 0x2204311456f8ade 0x7bc66748819246) (w 0x17b417f8600999f 0x2bf40de82be99b7 0x211448b82cd020e 0x121423a4cdd8562)) (q (w 0x120423a4cdf89c2 0x338e077861c99c3 0xe32672cb470be5 0x12d428c438d839e) (w 0x139c61f4ce789ba 0x139c5148518987f 0x33a61df857a9453 0x322e4f983d91915))))) (q (q (q (q (w 0x1422675c2a70469 0x242c1674ced832a 0xac407480ef071a 0x272e4e5837e99df) (w 0xac44d74cf18256 0x4b4160804300ea 0xd5423a49af824e 0x223c128820699e7)) (q (w 0x33ca447c1b700f6 0x1d3a67ac4df090a 0x2cc2464c8731192 0x27345c18327133a) (w 0x12140098017001a 0x13342c68602939b 0x33de25c886e9707 0x33e608b810f064d))) (q (q (w 0x33ee2ba856d163d 0x33f6095801f024d 0x33fe4c7893b0ce5 0x340622082a7019d) (w 0x2be4681c4a5073d 0x17944bc84cb1562 0x19e433786830616 0x11c2a14d058326)) (q (w 0x341e4b9812b008a 0x342613e827f1285 0x2bfa685c94f0645 0x33f409582b7008a) (w 0x246468582cd05a2 0x343e19484749a1b 0x15644fd86130ba9 0x184e208890e8bab)))) (q (q (q (w 0x243e2f485e7168d 0x1ce41ad81ab0aa1 0x13c42758b8a9a23 0x6ac008872c9a27) (w 0x112c24684648e5b 0x2f361de8bcc9a2b 0x345e2b685b713ed 0x134a68cc3c10d79)) (q (w 0x138467048019002 0x16e42b6873c9a37 0x116c25185f69a3b 0xf3c11985f69a3f) (w 0xb243f742338ada 0xcac2968d1e8593 0x34861a183789a3f 0x13c41d94d2393e6))) (q (q (w 0x12fc52644f189d6 0x29361ee864a897f 0x34960ee83490a89 0xdaa693c36b19c1) (w 0x12ec46a4d2987d2 0x34ae26888d691ab 0x16142fd889d0e89 0x16bc68e82f30986)) (q (w 0x64c503841509f6 0x2aac2aa489d8f52 0x227644e87329a3b 0x119a4cbc2ff132d) (w 0x1ce42e68d2d964e 0xccc24186970d26 0x12ac19585dd08b6 0x22d429b85310946)))))))) (q (q (q (q (q (q (q (w 0x4046964d2f8e6e 0x120c19987390d26 0x347c2ec84ab184a 0x34bc43588dd0bee) (w 0x15b439780ef01d2 0xcce072889d0e6e 0x1cf239bc4a5139d 0x1bcc39743338666)) (q (w 0xccc39e856d0d56 0x1ce600880150016 0xb744e7c2f30f51 0x282458280fb0dbe) (w 0x4b407c80431986 0x15b40d58193024e 0x5400583330e7a 0x1ce40fc889d0022))) (q (q (w 0x13a428b43338e66 0x227625a851a8e73 0x28261d584d91a4d 0x6ac612c11514d9) (w 0x34b614a83f09a4f 0x2a6a697cc2b0ddd 0x215452a4a9b831e 0xeca42ac5e505f6)) (q (w 0x12f4626815d013a 0x3943878cf70336 0x1d8c516874505e6 0x1b7c08c8a5f165e) (w 0x2c00a801108ba 0x1b3433486e48233 0x14645f084870e5a 0x7e467b83b3085a)))) (q (q (q (w 0xb8407c816d02d2 0xb1c22e8b6d05ba 0x57404e81590bf2 0x315438784bd033e) (w 0x34b437781190356 0x1b3c118822b05e2 0x2c37683330e76 0x2dda0b4c011002a)) (q (w 0x17cc234848d0ae6 0x176c2f087f70bea 0xc5c16e80f90bf2 0xbc469686ef0232) (w 0x1bb436782310456 0x6ac199873b0016 0x5a20b6c011002a 0xc5c0b682c101ca))) (q (q (w 0xbc469686ef0232 0x1bb436782310456 0x1cec00880150016 0x133c61d41198666) (w 0x3a425986230896 0x5a635d80ef01da 0x1d142f288dd0e79 0xeca08cc11902db)) (q (w 0x1b7a334c4bb096a 0x2c00a87631a4e 0x10fc55c472d8022 0x1c3c25e819f0a32) (w 0x1cb437780e501da 0x1cec24084e11a5a 0x8c411582f10666 0x1bb408c86d50d9e))))) (q (q (q (q (w 0x5b400a800b0022 0x5b608a88f08233 0x138c08c832919c1 0x8ac0c98b0c8457) (w 0x4641d183a9075e 0x4641948d1a8457 0x120c50386cc8463 0xca423f847b0986)) (q (w 0x2c3411583338232 0xebc1d183a90462 0x8ac190470f8232 0x464194891e8e5b) (w 0x1c3c2378608923f 0x16bc118891f0c2a 0x1822118c72d05e6 0x16d4586470f8c2a))) (q (q (w 0x11fc26184e30c06 0xc8c1458d0d01f2 0xea419483af05f6 0x1b4411581190746) (w 0xccc58642318462 0xebc08a847f09c6 0x4641d183a90652 0x8ae11886df0456)) (q (w 0x15442a5826f0b59 0xebc11589268463 0x9be08c83a90746 0x1bca199c0e511c1) (w 0x29d44a345ad8ada 0x14c41de80e90bba 0x1b2c5d385ad116a 0xea41d7826f1352)))) (q (q (q (w 0x26322dac1190746 0xebc1d183a9036e 0x15b44c646038232 0xea41d786030b6a) (w 0x2c122dac1190746 0x4b40938d0701fa 0x132432546038a46 0x1294140828d0e5b)) (q (w 0x2fe420985c10a12 0x1cb2140c1910836 0x142412a84ab094a 0xa362dc85c10a16) (w 0x2b5c58280e90c05 0x148c4b28d0718ba 0xffc20883930dca 0x1bbc0458329064e))) (q (q (w 0x26a42b6868d0502 0xea41d78c1304de 0x16d435581190746 0x17044c4828c8503) (w 0x26a42b6868d0502 0xebc1d183a904de 0x6ec5cb42818232 0x46c233428d90a6)) (q (w 0x17dc2ec88a309fe 0x2c34140856d11ba 0x304c13789a9090e 0x4641d183a9075e) (w 0xe4e45188dc8503 0x1b2c140845b01ca 0x1b2a140c119064e 0x1bb414084a3105e)))))) (q (q (q (q (q (w 0x16d607688968503 0x2e1a301c5871599 0x68c2068403191a 0x15942c281f90b72) (w 0x16bc37285510aaa 0x15b4376836f0652 0x9bc4d482810d96 0x4641d783a30752)) (q (w 0x26dc4f841a3839a 0x199c0d183451596 0xb3c12b86730cf2 0xa3408182b1165e) (w 0x1bb4365856d0d1a 0xea413789a90502 0x68e08c83af0746 0x7d40a0851519a1))) (q (q (w 0x2b3c29189b7065a 0x1a341a282ad12ca 0x7a42b242ad8ada 0x11922aac5550a96) (w 0x249a396c44b0a2a 0x179c2f9482f84fe 0x1034201882f0c96 0x15542c285b90b76)) (q (w 0x68c36f82ad0dca 0x1b2c2b6828d0d1a 0xdbc19485af0dda 0xe8c1d4826f1352) (w 0x68e1408119075e 0x28da137c4df146d 0x183c512428189b2 0xea62ec8468855b)))) (q (q (q (w 0x1556095896d0259 0xa161428b710be5 0x2792417c0e90c35 0x18f245ac5231182) (w 0x2752470c917165e 0xb9c3ce81ff0472 0xc45a83250642 0x3542f184970a46)) (q (w 0x148c095812701d2 0x2060408c8083ff 0x24b2173c8950ff5 0x2d723cec42d0872) (w 0x7d248fcbbd17fe 0x142a0fac07500d6 0x25b620589478956 0x221638688850e51))) (q (q (w 0x2e724eac2911615 0xf462149e58946 0x33c1f780c494ab 0x2db6264846a9573) (w 0x1f524eec10d13b9 0x2952571c7e115c6 0x2dde0d68b7193ca 0x2f862a583f708e9)) (q (w 0x9dc154852f0eb9 0x1ac024812a97f3 0x304e0748ce297ff 0x3261dc07b19e1) (w 0x2dc2621c4c10972 0x7243b981ad08e2 0x1c340c180c496e3 0x5cc251885d0a0e))))) (q (q (q (q (w 0x3e423a8a550986 0x24dc394485d8062 0x24de0c18189018a 0x644626c41719e1) (w 0x24dc0954c8d80f6 0x1edc03d8c8d0e1a 0x2dc442e848308de 0xc401d823f048e)) (q (w 0x1d740e4803b838a 0x230a237c0f9038e 0x12d4006485d86c2 0x2774461ca550976) (w 0x11bc3e6848110ba 0x173c40d87e088df 0xfcc2b1823f0496 0x33d43b981c507d2))) (q (q (w 0x277446184df08ea 0x11bc3ae87d50902 0x158e4f2877288df 0x1d7407c81c70075) (w 0xee0e4846f0f9a 0x2024237cba10fb5 0xf4c21d8ae29013 0xfac0644937925a)) (q (w 0x1c34276893707f2 0x12821fcc4c3138e 0x33c1fa892d02c2 0x105c1e9870d0192) (w 0x11fc19f897707fe 0x120c3db845307f2 0x71411f824b16ee 0x724018803d0ee6)))) (q (q (q (w 0xec0e3875d035a 0x230c26f84788063 0xc43e681c90902 0x136423c40318076) (w 0x1f540d688088077 0x1e6c39441618656 0x72c261824702b6 0xcf422c83cd08f2)) (q (w 0xf440587cd02c2 0x87a0b0c03d13ba 0x2fe42e7854905be 0x18c20a87e10ab2) (w 0x1c3419f837d06f2 0x59c06741c5930e 0xaa411841678192 0x8242a841c7841e))) (q (q (w 0x11fc0e381670422 0x148c38687db038a 0x6b41638533130e 0x22120e2c7cd0656) (w 0x1e641238c55130e 0x11bc0f487730396 0xf419587d5035a 0xf0c4ee81c50f0e)) (q (w 0xf2c3e683a1079a 0x120422887b7067a 0xf43ea81610906 0x1dcc07282c4807b) (w 0xc401e8161835a 0x71623787d4807b 0x150c3ff825b00bd 0x158c22d405f8a46))))))) (q (q (q (q (q (q (w 0xf601e81ad02c2 0x2a120b0c4bb17f5 0x142c2848a890cda 0x71e4af837706e6) (w 0x4b409580d30c91 0x256c6838331038e 0x1f543ed81c50a46 0x299467841c58326)) (q (w 0x17520e3c37306e2 0x105438687e117f2 0x1f341bf83ff082e 0x47416287728393) (w 0x2dfc1924209835a 0x1ea42bc86230566 0x49c3b980e9057e 0x15ac0e4806b0412))) (q (q (w 0x11740fc82c7038a 0x64c0e38331035a 0x12043e687d50f32 0xc401e84830f6e) (w 0xafc2ef85310a66 0xc63ea81ad0ee6 0xc9201ec83d0ee5 0x6b401e41c58476)) (q (w 0x141a018c0310f0e 0x1ac43e403d894a 0x72607682c4838f 0xf745ce8a850be5) (w 0x1fdc077846912d2 0xb142ed85e1056a 0x1f242834209857e 0x8462ba85f6841f)))) (q (q (q (w 0x3c210fc6791509 0x4ac5688187177a 0x19945dd80011086 0xb3c5bc866f0c7e) (w 0x40c16682f905ea 0x4045d48298847f 0x19dc33786230cfa 0x91e192832104a6)) (q (w 0x11a41ee848d15b5 0x91c0c9811b0fee 0xacc1628b9d01de 0x1f0c0d68773056a) (w 0x23ca125c5e10f32 0x29d43b98c9b0a5e 0xc43e187990bc2 0x15e42bb824b035a))) (q (q (w 0x17cc3ea80310ada 0xafc3b940318bb6 0x192a018c1ad0062 0x32d44e2893b07b2) (w 0x92e257850b095a 0x5760ab82ed02b9 0x2cc2176c3b70669 0x98c5b2437386b6)) (q (w 0x98e0548835093e 0xb120f8c4bd03e1 0xbec19043778472 0xfe604586f68797) (w 0xd564ce83550019 0x12741f583c51715 0x2b84473846a88a3 0x10b45c544538206))))) (q (q (q (q (w 0xef435e446f8872 0x14ce25d8b8a893f 0xc5c3af454989be 0x44c0868d0e8ac7) (w 0x1e8c4ea45d588f2 0x1d843a385af0ee2 0x10ac21b8b8a8c7f 0x2026271851a8f93)) (q (w 0x2e2a3ebc7d70ebd 0xa1c2e048358272 0x21f60c8812c850f 0x11fa442c10d0dd9) (w 0x1ac30e48c3822a 0xe2c19e48e780ea 0x2e2a1c5c45b0786 0x1d8249bc42515de))) (q (q (w 0x267637b850b032a 0x2e2c21284290ed2 0x27561e284a307fe 0x18342c28bd10b71) (w 0x142c0c6876093bb 0x12d425c87690e26 0x275625183ff13aa 0xb3c16686651775)) (q (w 0xbcc3d2876093cb 0x1bdc64980f902fe 0x1c4c5c5846f07de 0x114428884bd096a) (w 0x27543b28771078a 0x1da4413876087df 0x1d943b884a307de 0x12d43e443ef93aa)))) (q (q (q (w 0x64c285445187de 0x62438945118ec2 0x10bc4ce49d58972 0x11443b484a307fe) (w 0x275428543ef87de 0x128c1ff83ef1716 0xfbe2288769078a 0x158a228cbcf0c19)) (q (w 0xbec2ff45638206 0x2ec012812c933b 0x15b45ba402580de 0x1bdc2b68b1a8177) (w 0x27561ff843f0ed6 0xac1cf828b13c1 0x279c50580bb0b82 0x148c2b6895b12ca))) (q (q (w 0x8b62c3822c8177 0x39407a8c2d0e25 0xc8417989dc93c3 0xffc67b8713030e) (w 0x142c2db832493bb 0x29960c684af0bee 0x28924f7c95713dd 0x13cc5c54ae39a26)) (q (w 0x10fc51a4b1b89da 0x2dc605083d29663 0x2906220855d1481 0xde25bbccad0c01) (w 0x133420085fd07be 0x1f263e4851687bf 0xde41c0804706a5 0x5b60cc816c86a7)))))) (q (q (q (q (q (w 0x146a494c0851251 0x261a5bfc51f07de 0x2e7603c80410aaa 0x15602c805508fd) (w 0xb6a5e7c36508f5 0x120c40e42db821e 0xdf240ec7650226 0x116c195847b067e)) (q (w 0x2fe649a876a97a3 0x1c4a5fdc0f518c1 0x2c6c25184c10c32 0x15243b446198986) (w 0x22122a4c49d0c32 0x4fc48a46198226 0x10541548770827f 0x1ec1bc81670e8e))) (q (q (w 0x11ec5e8833f00c6 0x1d944c386f70c32 0xf0c1e6833b066e 0x2c6c3b4845b0656) (w 0x24720b3c54909c6 0x12bc27e80cf1466 0x1d1c42587710552 0x217c37b83ff082a)) (q (w 0xce43b2898706f2 0x18643af80330072 0x11d423c833f022a 0xce0b387690656) (w 0xce01981a508b5 0x17fa01cc8a90ed5 0x3841d743cd9182 0xebe1aa83390942)))) (q (q (q (w 0x1e41ff8a1d0ded 0xebc3b2837d06f2 0xcac23c8a37067e 0xcc0d2845b08ea) (w 0x1862019c1670e5e 0x59c23c845b0676 0x1dba019c1a50066 0x1d842f98193038a)) (q (w 0x180442584a50d42 0x17941da84790986 0x2f3c5fd41678ed2 0x21440c4876d0e26) (w 0xcc2f2816712f2 0x2fea0b3c80b0ed2 0x10dc18d45498226 0x1dac0d289350ee2))) (q (q (w 0x202c0c181269017 0xcc0b380f901ca 0x6242a487129017 0x3e44058769024e) (w 0x59e01980e502ce 0x2e2c2a4c4b910d9 0x44c23b83631017 0x59c0198bfb1636)) (q (w 0x221607c847890db 0x3943898189024e 0x59c58d803310da 0x136426f8b8a90db) (w 0x2b40a9831a89bf 0x61403186f708de 0x39409381290306 0x6740a988b0922b))))) (q (q (q (q (w 0xfa403180790dee 0x37c177415387ea 0x1d940a9812d0306 0x3e423b85ab07ea) (w 0x2e2c0a180e5122a 0x21b43b484df0066 0xbec3eb415382ce 0x14640c187610642)) (q (w 0x54c25a816709be 0x1dc2177c86d0ed2 0xbbc21e87d7926a 0xbbe43687690ed6) (w 0x1e409289b906fd 0xffc22186f7030a 0x30ac0ce86f6824b 0x1dc409285190ec2))) (q (q (w 0x1dac1778765126a 0xcc0728153096a 0x59c436876909be 0x1c4c51b8bfa824b) (w 0x21b43b484df024a 0x1ea2019c03302ce 0x28643b0412585f6 0x12043b4847f01f2)) (q (w 0x62455241538066 0x59e01984810ed2 0x2ff2177c1c3007d 0xfa40a944df8972) (w 0x137c5c580ad018e 0x1e437b819900c6 0x1c4c01984830eca 0xd8c0a944df82ce)))) (q (q (q (w 0x2b40bc81350dda 0x1bdc04a86190332 0xcc241876500f2 0x59c38984df1016) (w 0xd8c41a817889bf 0x2fec0a981130152 0x1e437b819909be 0x1c4c01984830eca)) (q (w 0x272c094415382ce 0xcc241876502a6 0x25403180c682a7 0x66407c86190252) (w 0xb41508cea818f 0x4dc1b186ed012a 0x31c0bc847f026a 0x202c0cc872f015a))) (q (q (w 0x1bdc20a877107fe 0x12043b48153082e 0x31e01984830eca 0x7a42ac8a951815) (w 0x2b4376836b02cf 0x51a150c72f0152 0x230c15080c9011e 0x242c06880d70ebe)) (q (w 0x18c03a82a90c3a 0x1a943a380f90086 0x246c61b8127025a 0xffc06387130312) (w 0x10543b884010816 0x1da40a984170dee 0xcc24187650902 0x31e0c88a3e811f)))))))))) (q (q (q (q (q (w 0x230c3af81250ec1 0xcc240876908e2 0x5ec056883481af 0x64c3b0412582fe) (w 0xbcc3d4876082a7 0x31c37b8713024a 0x1da406b84830eca 0x1c4c0cc80330902)) (q (w 0x12043b480c70dee 0xa8601984830eca 0x187426fc9bf12cd 0x1ac15080e7095a) (w 0x1d940a98cfd0256 0x12043b4808f0906 0x20ac3b442a18066 0x1552256c0330902))) (q (q (w 0x105c4c3837f0096 0xbcc41286a49017 0x18ec0cc81250802 0x402580f106fe) (w 0x49638980d3023a 0x20d62aa89b306f9 0x12b440586f7024a 0xa8408e811b014a)) (q (w 0x120c3b2808f01ae 0x23e01984810ed2 0xcc24188350ec9 0x35e08d811d01f2) (w 0xffc195824f07a5 0xdfc1be819902da 0x35c07f804b0ebe 0x120c3b2872f023a)))) (q (q (q (w 0x274260803301ca 0x4aa06bc08f0e26 0x1d94035812582a6 0xcc24087690906) (w 0xbbc11a42a181ae 0xf0c05480ab0dda 0x4dc60380cf018a 0x274397819902ae)) (q (w 0x1ec31e874701a2 0xa840928063003e 0x1d9438984c101ae 0x1da4072808f0906) (w 0x7e25680330902 0x1d944df88e70259 0xcc24087690906 0x259a06bc08f076a))) (q (q (w 0x120c3b280d711ce 0x12043b48189025a 0x1d9206bc01f0066 0x23c1da848309be) (w 0xcc24087690312 0x1db4189876a824b 0x59c3eb42a1867e 0xa841b2876b0dda)) (q (w 0x3e407d875f1186 0x3440928667024e 0x1d1c096806b01ae 0x1d943978189186e) (w 0xcc24087690906 0x28843b8401f803e 0x17942f988dd0ad6 0x55c09a86ed0676))))) (q (q (q (q (w 0x2fec04e84c10332 0x1c4c1b2876b01af 0x18fa092c08f003e 0x10ec09b8771180e) (w 0x66464080c502f2 0x4941b5805900a6 0x120c3b2872f08e2 0xe8401984810ed2)) (q (w 0x23c00f8713013a 0x11fc08980d6824b 0x7c38981250ed6 0x1e4626401f811e) (w 0x1d9400f86f70322 0xcc24087690906 0x23e05480ca803f 0x35e192823b0301))) (q (q (w 0x1f9c17e8503136a 0x1d9458d83b50802 0x1da400f84c30906 0x12943b080330902) (w 0x212c01984810ed2 0x4940a98508824b 0x12043b4801f0986 0xcdc1d7401f8066)) (q (w 0x207423a8bfb08b6 0x1cbc1b784831292 0x496555860c8067 0x59e00f8cf70ee5) (w 0x120c19b8bfb08b5 0x1dca150c765103a 0x1f22177c01f09ea 0x7c3b984810c1e)))) (q (w 0x1d1a189c2ef0946 0x16442f80c90552 0x1bdc51d833f00a6 0x264202cc2ef130e) (w 0x11fc1b58471939e 0xcc1d0801f0ee6 0xc4c3b484a305de 0x256c761074a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(6,119860593524869),(7,9408911456361258516642),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(14,17594132414469),(15,14429446196),(18,360305563516649477),(22,7674638256168252850309),(24,17047003262),(25,8191345278856052580404),(28,67077793349684),(29,1013430327178879126),(30,53332622925856),(42,122060220260487),(43,201764276387884),(44,4888593091566253602030130850988084),(47,311994743623349224523654709292),(54,4169401049959085973511),(64,7674750846158937096327),(71,7674638256168252833927),(82,436891499951816712),(83,1216014784571498502),(87,1148531716178313370),(88,2271810629665761341916591130017801),(93,279805582444998689669608120372),(99,53331213074449),(107,69823350808608),(108,69826370871355),(109,391843405895991315),(111,999887088206897294),(117,515043811359164434478686937128),(130,1787976884513071108),(140,1335409),(146,9408839381170336399440),(157,999920078253432979),(158,999920078253678749),(159,118210050556051),(160,34156250045217882449068076),(169,6509985825),(173,8228238752157111845004),(174,8117342099539577962636),(176,9445818456959042035872),(177,454892702778335252),(178,7674638251220450508936),(179,120410952933428),(180,1002769818758124531896023425045),(182,67103315912816914985099409),(192,1040492),(197,35737349365777),(208,36875742730930105991970822),(209,80273342496881),(210,1810559),(211,218259904036963),(212,108312969494662),(217,250091091644622525645348741157),(223,10773132750418941878276),(224,10773348923201055662084),(226,59927746158624),(227,40135865663495),(228,3557064733),(229,11544076420),(239,10846928735012546469894),(240,17531416866987303042596868),(241,222855504012178968679329153063),(248,8302034746649273958557),(249,4169428084752600719433),(250,31133455808768451700654089),(251,1035927981732978822),(253,2398355982999265624105),(255,2089338281779071533674134981754899),(256,314470321470447075264389660716),(260,463918593932034070),(261,495452590168531017),(262,4685981954812607651913),(263,123314012683421475182051360),(264,7584055341),(271,32946733884750300017180716),(275,220455974060076),(277,7932757550916841644097),(278,572019281995808830),(279,463926292795170823),(280,9372026980913873797318),(281,118757188837477),(282,102266259734690),(287,252566064549118650416376414248),(291,2271845296823007332880574973100036),(292,113260906021007),(293,240186664451457785544074067997),(295,8744747577974843482260),(300,30239925592079),(302,7248511027),(305,42207532655818064186526375102639046791),(307,68009752131199995640807559),(308,314454301432251563378183651334),(310,14942295080455551287312),(311,1013428677844263047),(313,131957436235919),(320,1013430327178879111),(322,549463896302428168),(323,508966136889843753),(326,62129185398829),(333,33852284393686771089858576),(336,8117535779062565896244),(341,1035941177416278159),(342,1148550411634614494),(343,12282208403),(349,1040442027190591623),(356,31133308234815862628343847),(361,43985364615209),(362,283753167957860360),(363,1040435979876753543),(365,968375087236694163),(371,55531511652393),(374,1459221260285812740),(375,14967038004),(386,1432213955031851062),(388,47833453936695),(390,105015642783906),(391,77077913371508819166044296),(392,140200551743650),(393,8892344073305358835764),(394,1148522920622260386),(397,1013430876867526816),(403,887298196832829572),(404,896305396087570564),(409,118760409899029),(414,112163609419908),(425,98531217821736868141146180),(426,8043748802220925706402),(435,1035945575865450695),(436,963883583378350214),(437,1035941177416278150),(438,50581092057133),(441,72846304040972139433107652),(443,29140346839060),(453,8117540284860613075076),(454,17531453724441157293981700),(457,62129185398804),(463,224306412503116),(465,923326993851793540),(467,15053052131384536809549),(468,67625804152854),(470,508946893221715985),(471,36890539545520098366575220882450604166),(472,255033179546553315131432206357),(473,119860593524899),(485,69823350890528),(486,4686022494356817854511),(487,7584129092),(488,16108069005),(495,4686022487208381456452),(496,38387453479846891496267846),(498,7933005284632488460420),(499,572019280922140745),(503,14832771124),(504,4362469393),(508,905316443028357136),(509,9408839390521353044118),(521,53331481591825),(527,1153061708313141311),(531,1085487370991116421),(547,2140070035821533782020),(551,1751949738842415122),(552,77077876473537963310186650),(553,1044962113451909175),(566,69826572509278),(567,1013429776952729652),(568,9408879932265995182145),(574,123709488177287),(584,441403896880578610),(586,1801492083522560018),(591,3542193746400837672988),(595,15053052124237509427229),(598,596752086262229796654297096244),(607,68010268680581851062206621),(632,1148540514956050595),(636,572010484829044791),(646,14942326625993236824068),(648,53332488618036),(649,30527516988283608685920260),(650,7248535643),(658,213861857525859),(663,40135395975204),(665,1013431426824650804),(675,53332622925904),(676,14899962013),(681,9408924972108949561510),(682,2545884886946606546950),(687,30238717411347),(689,1148522914178826263),(691,1837530776884461600),(692,77077913403062606678851760),(695,34155881069802362142638084),(696,62129789599789),(703,16108069036),(704,8117540225480609046564),(705,1148550411701723343),(717,38085258954455229361668140),(719,1085494517682479270),(720,1085495069048692902),(725,1013428127551529110),(726,508962286787174420),(730,6174449693),(734,4169450593401734242312),(739,4362412049),(740,118209782267967),(741,3557064723),(742,224855966539780),(744,8560329651539981877303),(745,77380144857960215047700649),(746,999917878961782916),(769,4685981958111545188425),(777,508967237811183693),(779,213856219611140),(780,118207634505780),(781,216055242866692),(782,218254266122244),(783,549700692219197857197966205078),(784,213858904293420),(785,222652312633348),(786,3318039),(787,224851335888900),(788,27203708975707365268570116),(790,3252489),(791,3318025),(792,3350793),(793,3350797),(794,3318031),(795,3350799),(797,3252501),(798,1918587496001439842308),(800,3350805),(801,3186967),(803,3252503),(804,3173083187703512612868),(805,3320765255823988736044),(806,3219739),(808,3318043),(812,3318049),(814,3219749),(815,3252517),(817,3350821),(819,3252519),(820,123709890871459),(822,3350823),(823,216057927548972),(824,213861052039244),(825,217707194990636),(826,216060075294796),(827,222105241501740),(828,224854020571180),(831,167681563672652),(832,220458121805900),(837,3350847),(838,884795),(840,62870046285209169761992837),(841,3252549),(842,3318085),(845,3252551),(846,3318087),(848,222657145061452),(849,1787978535861379090),(850,217709342736460),(851,4362444817),(852,1837518131762454546),(853,756685010740740136),(855,3959857188),(856,100616454529047),(857,3318097),(858,224307217989731),(859,222108194734179),(860,14352134404479180718126),(861,3318109),(862,3542193746400837730332),(865,3318111),(868,4649043430118823370807),(869,80273342496868),(870,900800198816596040),(871,80273342496832),(872,1143994578694602878),(873,1080944183911415920),(874,963850593599782998),(879,819735405523927094),(882,1035908187637710950),(885,1008886589873487968),(886,80273342496820),(887,657604719426961424),(889,486444288650321940),(894,55529901039657),(900,3984902086773780627500),(903,1148549861409013950),(908,1955562061586669551620),(914,15101255830),(918,59379735519302),(922,1955562061588078952454),(923,7248552027),(924,9445881507354093748432),(927,1044962120432017577),(928,6752256010983573946400),(934,9408852910117402279988),(940,15101255863),(945,3691421716),(951,1819524072808636460),(955,508962288129409041),(961,67077793497165),(964,508962288129548305),(970,67627347927078),(973,6510329885),(974,9371959419221404950654),(975,1035937871297044532),(976,14647138180724011745284),(977,1080990362929848372),(978,62126769553425),(979,9408924968811891458255),(980,6510092350),(985,508950742586228783),(991,30829748429675369062522886),(1000,2555860939762476901350322098241609),(1003,131949918986292),(1006,14647106647829904506884),(1007,10883907783855565848582),(1009,463922444504809545),(1010,463924093772251215),(1011,8523595838),(1012,110621398472192531379150926),(1013,1148536666665377993),(1014,463909248217432086),(1015,463922444504735766),(1016,1148550411634270377),(1017,4685981958110806876222),(1018,123710025072692),(1019,51682885394454),(1020,34088551882774),(1021,55528894382121),(1022,3557179421),(1023,60480052568134),(1024,3542202753600629358668),(1025,972859991340531764),(1026,1148519072331514006),(1027,828762946817474612),(1028,9445746396616225120416),(1030,572017632124526614),(1031,101167351906367),(1032,572024229194113079),(1033,2875675),(1034,990910679036272788),(1035,30240126828564),(1036,454903698095767557),(1037,62129185398825),(1039,972890232944042131),(1040,8781695141206178586793),(1041,1148541614534877334),(1042,69825498669118),(1043,508960090381426753),(1044,1040445326731427912),(1045,8523620381),(1046,1004420927826411592),(1047,1769943792024076292),(1048,972890232944042132),(1049,463922444504735782),(1051,201766424133708),(1052,33854018585810625662386222),(1053,31131979875570177766735876),(1054,3691421732),(1055,67627213692964),(1056,572010484829143110),(1057,47832446869511),(1058,34088551882790),(1059,463926291520200745),(1060,454892702644117542),(1061,1040476),(1062,1080981565628784726),(1063,508960090381426720),(1064,572024229798355023),(1065,8188207149),(1066,69826572197943),(1067,10133700616),(1068,62128917299217),(1069,131954817998920),(1070,1040455223477985487),(1071,40136872591401),(1072,314473646348514927369418973228),(1073,67076383940677),(1074,29140413947945),(1075,508960089106333737),(1076,56628540219439),(1077,7248584772),(1079,140202498285725),(1080,7674638254518985392264),(1081,92368641007625),(1082,10469777441),(1083,69825297104947),(1084,7342659925882056720471),(1085,140203706245310),(1086,53327656263688),(1087,9999482902),(1088,14942191480071667204102),(1089,30240126844950),(1090,122060287959063),(1091,391851654179504150),(1092,40134926139414),(1093,140203706269879),(1094,29139205685253),(1095,454903698095988777),(1096,990895282853224595),(1097,62870636653085369849487502),(1098,753715),(1099,6174449684),(1100,72845455256526777146785932),(1101,454903698095939622),(1102,9445746397715938082976),(1103,140203706269883),(1104,1040423327438913576),(1105,8254824468),(1106,8117553784115428565140),(1107,109410601533513),(1108,67077793423452),(1109,4649007398023202455628),(1110,83018967040070),(1111,9445746396616225054880),(1112,68010194893611054185111712),(1113,4362469405),(1114,463926291318824992),(1115,40135395975206),(1116,60480052420678),(1117,495452589698629654),(1118,62127306489873),(1119,572024230469492830),(1120,56631426015279),(1121,122060220711095),(1122,1013430327178879174),(1123,508960090515800137),(1124,109962438246409),(1125,60480052568102),(1126,140203706269759),(1127,38387490413869084560539692),(1128,123709488234653),(1129,47831507435527),(1130,9445746394416463552672),(1131,8523726942),(1132,9445746394417134698656),(1133,77379554476576516559077533),(1134,8188207205),(1135,140754602934383),(1136,26296424220596698611761156),(1137,8781474434586324025489),(1138,70126220757660545743331415),(1139,218257957208073),(1140,53330676531248),(1141,123709958054038),(1142,127558852092039),(1143,508946894630821896),(1144,549700692145365843807141281937),(1145,3726584616046985289734),(1146,4685981960860659458085),(1147,140202632265839),(1148,508966136420106257),(1149,56631627399206),(1150,463926292795432998),(1151,9408879922918737887377),(1152,72846304040972138493051015),(1153,8523726910),(1154,140754602934335),(1155,1153061707238965410),(1156,508960089106317320),(1157,218256749289476),(1158,1837530776884428881),(1159,554004883889045550),(1160,22542136090629),(1161,62126769381408),(1163,47832917008403),(1164,4161200147),(1166,88514981232656),(1167,30831187460378296322424851),(1168,463924642386993193),(1169,222653050953734),(1170,572019281996062790),(1171,119860593524800),(1172,62870636635070971340005509),(1173,391843407506776071),(1174,1144034165945630846),(1175,1842020079101992969),(1176,53199119357155448965939336),(1177,62129185767492),(1178,8523751525),(1179,69823768085966836679122996),(1180,990910678700294285),(1181,753723),(1182,69827176046639),(1183,109406776270856),(1184,33853465129440271045066768),(1185,33853243727977340482420752),(1186,127008492937417),(1187,53331683287072),(1188,122060220735638),(1189,140202162593975),(1190,319781964573900807),(1191,30239858483222),(1192,6778658893),(1193,4021845122763840700453),(1194,122609975935040),(1195,56631425687559),(1196,56631627227183),(1197,59380540940324),(1198,463924644064911433),(1199,463924644199129120),(1200,62128782958640),(1201,572013783632502857),(1202,59380540940356),(1204,15089900570890291265540),(1205,787368252881775604444546121774),(1206,53331481927712),(1207,69825297129531),(1208,6510092336),(1209,56631627014151),(1210,69825297244231),(1211,43985364631593),(1212,572024229395554336),(1213,8188108845),(1214,69823350923296),(1215,4021845115616411033608),(1216,436892599463755784),(1217,33853944789819433645621292),(1218,314470623664994976676645617668),(1219,53331213451281),(1220,6778396717),(1221,30239321489415),(1222,119860593524836),(1223,50581897322528),(1224,1148544913606688958),(1225,55528558764037),(1226,127008023060630),(1227,69826370822199),(1228,968356942811529316),(1229,104465886789671),(1230,572024230267854903),(1231,33853944789827131569438764),(1232,33854018585804027250196524),(1233,1148550411701772454),(1234,1148550411634417830),(1235,1819489987478298665),(1236,981902380337037398),(1237,4648863265240792809516),(1238,1148550411634532553),(1239,387349703685308436),(1240,972895730502393991),(1242,314465183056012789434441646124),(1243,55530236723205),(1245,79169736572937),(1246,1824027674583752780),(1247,1783495277937418316),(1248,140202162454711),(1249,62129185620016),(1250,53332622712861),(1251,53332622778385),(1252,69824827506767),(1254,4564081967666118052877509807964262),(1255,12818587713),(1256,118761685901513),(1257,30225285519868054475153412),(1258,8301976195999921086516),(1259,9445881515601102094542),(1260,65289669010057028514799751),(1261,1459217411391135748),(1262,77077212341204561871511604),(1263,436892599463739424),(1264,671109466363953174),(1265,47833655017479),(1266,118478493705750165850341382),(1267,55531914502217),(1268,463926293332353097),(1269,2990405),(1270,463906499438460975),(1271,463924641380319239),(1272,255033179546539802133392408580),(1273,56631426162767),(1274,62870636581020078424784960),(1275,11953940563712092479558),(1276,77077913394053208803508400),(1277,77077913394052657503928489),(1278,1148550411231920273),(1279,1148538315999994054),(1280,968356942006222948),(1281,1148550411634417862),(1282,753747),(1283,508960090515644448),(1284,8486515704233505390726),(1285,508963389319012425),(1286,824251100920053800),(1287,28413077566733106960474116),(1288,62129320009796),(1289,62127306473489),(1290,53332421566496),(1291,47834259308599),(1293,990910678767476869),(1294,8302034753247350751377),(1295,77077913344508114605703313),(1297,1148545463832142025),(1298,1153061708514517214),(1299,9445881516150522241214),(1300,68010194893606654997430422),(1301,454899299512557576),(1302,3691421725),(1303,14647165178680061501444),(1304,131398552535110),(1306,9445881507353825247377),(1307,122060287959175),(1308,72846340682231216505757705),(1309,122060220711047),(1310,9482711945103239266344),(1312,9445818464104860688529),(1313,572010484829003831),(1314,67624126308374),(1315,999917328668999815),(1316,9445746397716005183648),(1317,4362584093),(1318,28715308972093318854197292),(1319,9445746397715199426717),(1320,77380661308244735987212496),(1321,8302025743848468717728),(1322,120960775921797),(1323,8302034753247350751389),(1324,8302034751047790600349),(1325,571992890495352854),(1326,571992890495377430),(1327,572004985794388021),(1328,72845344589573134576918664),(1329,9999671349),(1330,62128917061661),(1331,69521425955105635424600198),(1332,1148550411634614455),(1333,88859811120683203371794438),(1334,140200014823574),(1335,12818325552),(1336,13503584177088541343783),(1337,31131795439656287464644612),(1338,391858250309730311),(1339,1153061708313141463),(1340,9408663718793965224006),(1341,69822882502617717389164677),(1342,14462814842529937571886),(1343,423386197419933718),(1344,8301958157414907936913),(1345,591805464962424588981524570308),(1346,1837528577726980174),(1347,38386715538020300621275180),(1348,88859848212345678522023942),(1349,549501282114150470),(1350,3579091732649990471703),(1351,51682885484599),(1352,240187571441019956135555612716),(1353,4665409825786960047547857780129925),(1354,8560068465856640852101),(1355,391858251249369095),(1356,123616428434603792144596998),(1357,35736879530001),(1358,490936345016475718),(1359,3320801288470640820242),(1360,633902376145341804362129260566),(1361,69826371133527),(1363,140202833797270),(1364,15944260919304),(1365,131399223705680),(1366,423386198426525717),(1367,70126220897290829648175238),(1368,572010485164728385),(1369,8191210153272293859463),(1370,9445818456959310438560),(1371,4685909895568966672416),(1372,7637744768020833730696),(1373,118207633948726),(1374,55529028624425),(1375,3320765255824928448516),(1376,454892702778163205),(1377,56627600588807),(1378,2990417),(1379,114903864623112),(1380,5839044627),(1381,56630687899667),(1382,495452590436966473),(1383,495452590638293065),(1384,47832446959624),(1385,9445818456959444811977),(1386,10846928735012546469897),(1387,2804229396312321228806),(1388,6308945939),(1389,4649011904371877331020),(1390,463918595878494230),(1391,47832447107091),(1392,51682885427238),(1393,77380661380308377271894068),(1394,981897982155816976),(1395,1148541614467629206),(1396,77380144799411770892746909),(1397,53332421533776),(1398,62127776063527),(1399,1040455223679312073),(1400,69826371084375),(1401,70125999545369695016329352),(1402,38386900045993434027507756),(1403,1013429776952729733),(1404,53332622811168),(1405,6198813155830516449320),(1406,30829305680793252013326340),(1407,2140029502323630850052),(1408,463924642588180487),(1409,18611017558423014092934938014148599854),(1410,21762140573662811898560516),(1411,3689740663647176556573),(1412,17531416839961858464342022),(1413,508967237542551600),(1414,1008926177124515936),(1415,3320765255821304053764),(1416,1819489987276906528),(1417,60480052158502),(1418,495452587550883862),(1419,572013781216305199),(1420,4095641094161963606038),(1422,3542193739803633352731),(1423,30225101070441715888963590),(1424,572004986935435337),(1425,55528894382125),(1426,454892702509727750),(1427,1783478785128718412),(1428,906210496653181138926179983422),(1429,53881573171255),(1430,8117540284314414530693),(1431,47832917008437),(1432,9445881507353825190033),(1433,130857387474983),(1434,69825498636350),(1435,8486502191785355886792),(1436,454892702644117512),(1437,1044962120432017543),(1438,30830929165428868883472390),(1439,127008492937351),(1440,69826572509246),(1441,29017540449518823783596048),(1442,9408924972109151125670),(1443,4169455102501000265774),(1444,463922444504588329),(1445,252556090025577527100190015492),(1446,62129655373895),(1447,463918595744276548),(1448,104465954168871),(1449,38387158331941710465400836),(1450,8523710556),(1451,29140078370836),(1452,62129789771824),(1453,549493036447842323),(1454,51682885427219),(1455,8302034751047790231679),(1456,1837538475210555468),(1457,490917101146767368),(1458,7305658333200229924999),(1459,1783487578738401321),(1460,140754602934455),(1461,123314603001751481291939888),(1462,436896997912920086),(1463,391853304319385607),(1464,71334740861516989099909253),(1465,1148541615004549172),(1466,508966136890007593),(1467,110621398517234025747955790),(1468,1819489987813892140),(1469,8523210791),(1470,237713202851774116047855476780),(1471,9445746397715736297524),(1472,2555821323262962247527354203562028),(1473,572019281593229374),(1474,70126220757662192326295574),(1475,391858251249393671),(1476,14905478150204336472081),(1477,119860593524788),(1478,508946894765039623),(1479,360328107061862407),(1480,981897982156013608),(1481,67102135271651103980306574),(1482,88859848212345678522023959),(1483,8254824484),(1484,2210953498543565441169770309369862),(1485,247607655189279776114624053254),(1486,40804825409135396547428369),(1487,391858252457369607),(1488,56631627382820),(1489,72544367756494956485935254),(1490,9445881440274957778999),(1491,62129185521700),(1492,17593662578695),(1493,1085469776657326242),(1494,14315123785353289572356),(1495,79171347284001),(1496,118478530806414892184436742),(1497,1153061707239252167),(1498,1148541065248735328),(1499,508963388110798895),(1500,508942495712141344),(1501,10847144917140509089798),(1502,10847144930335655264275),(1503,572024230469156911),(1504,391858252457476103),(1505,59926940893229),(1506,222109872562241),(1507,77380144799411771899764896),(1508,69827176177711),(1509,572024230469533743),(1510,51132458672198),(1513,47832447057940),(1514,29319956398883712532529156),(1515,463924093772226582),(1516,495452590436704303),(1517,1013431426018943123),(1518,279805279438555332391464910852),(1519,62129655373872),(1520,8560329700476840435910),(1521,8301759999025867030550),(1522,3726683693039764267029),(1523,40133650972679),(1524,47833654919175),(1525,8560329651540653170743),(1526,4685981958111746515017),(1527,3320805789321354469380),(1528,38085332714419274432217136),(1529,2048746225472978488259036617703428),(1530,463924642386616327),(1531,574473698252265855907775185030),(1532,8523751476),(1533,86321663098932),(1535,40134791921671),(1536,31133160660864922755940356),(1537,255033179546521786635035754500),(1538,62871780477327526306513041),(1540,1842020077893984265),(1541,824253300950188182),(1542,29138400387077),(1543,53331213467665),(1544,8781695141206782714022),(1545,218256615055366),(1546,1008892084880941089),(1547,314473646016437503046470606892),(1548,101167352086678),(1549,436900846203306001),(1550,1148540514217820232),(1551,9408843893572164190248),(1552,47831507533831),(1553,27203708975707367282163756),(1554,140202162446502),(1555,391853303446970388),(1556,40134322061329),(1557,40136536653841),(1558,35736074240020),(1559,238718270792957957),(1560,1085495069048594558),(1561,77077544224957611994587298),(1562,3689614556259667820550),(1563,40134926139412),(1564,47830903455763),(1565,8191322686632289968160),(1566,824241753930367028),(1567,8302025743848468381841),(1568,1040442027123286151),(1569,121509860581509),(1570,8117414157133615865989),(1571,572024230469181487),(1572,727939572700690847966047551493),(1573,8191286718314249896081),(1575,14905536726690467266606),(1576,62127776047141),(1577,860289795288826018),(1578,824249995636416541),(1579,140202699489332),(1580,1819524076029878304),(1581,114912388489348),(1582,454917441991213061),(1583,3959857172),(1585,292763115857379348),(1586,40136536670225),(1587,423386197420032007),(1588,123705863176220),(1589,10804707336),(1590,360328106927726613),(1591,1747451636101980164),(1592,364833905914200072),(1593,1819524072808456224),(1594,8191345273908451582099),(1595,140202632208495),(1596,51683154124822),(1597,69825095983126),(1598,571987392802971689),(1599,756683909819277361),(1600,7674566190327542120583),(1601,1076480171736342663),(1602,120960776175637),(1603,29139809861637),(1604,463901001746030614),(1605,463918595811434566),(1607,9445881516150925041883),(1608,3800484190580187258921),(1610,85772041625732),(1611,9445746397716005101769),(1612,14905541203348301398060),(1614,463926293466570784),(1615,4685981958111276752969),(1616,8855446076609906933957),(1617,1819516376227176480),(1618,508963389520404559),(1619,55530907672617),(1620,35737148137504),(1621,8892393620597372223599),(1623,158880638222340),(1624,178671847522308),(1625,8043721778971679006760),(1627,572019281995980887),(1628,34155475169369098644021280),(1629,9445881440274957803575),(1630,224853684822022),(1631,60814736668099663551592576886139109446),(1632,727941992360327176379422801926),(1633,59380405968901),(1634,29139205783557),(1635,463918595274473513),(1636,38386604798989819472560132),(1637,178676478173188),(1638,56629077106735),(1639,127006345191559),(1640,56631157776391),(1641,4169256924872653848582),(1642,60480052453383),(1643,4058747614811174461495),(1644,572013783363928119),(1645,69825297080375),(1646,252570296601175567708568535080),(1647,1148541614467653830),(1648,123709958054086),(1650,4501514510226281676846),(1651,1013430327178821792),(1652,13429734148748914237484),(1654,436900846270685201),(1655,119988027666791615414214677),(1656,8191322686632289894408),(1657,999917878962151625),(1658,123709488226505),(1659,17114554525),(1660,7932987261437885997188),(1661,34156176033039613593534470),(1662,2147663877),(1663,1783476034336047136),(1664,72845197002109745213046920),(1665,1837521980522872908),(1666,240186664156300879763207471148),(1667,463926293533294599),(1668,222853690697250034379781447727),(1669,2398355982998862823446),(1670,2398355982998661496854),(1672,1044962120633180246),(1674,51133398310982),(1675,97927160843879767234625585),(1676,4021822604766240948252),(1678,8523287566047081496656),(1679,972858890151043109),(1680,463914747386470468),(1681,463924642991120452),(1682,495452588758982663),(1684,1035942826683719814),(1685,69826371051599),(1686,7583834129),(1687,44131105681782115962200084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2508842,get4 s2508842 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2508842 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18c04e82a910e1 0x222409586f70e8e 0xa8425680f9018e 0xc4c3b481930946) (w 0x33c2256c761074a 0x12b41ff843b1376 0xe9418987690326 0x128c17787610542)) (q (w 0x16e430a88de895b 0x181226fc3ff0872 0x1da430a84151556 0x67c28c463f8ee2) (w 0x137c31f84810f93 0x1dc42b687890dee 0x7c3b982a1095a 0x1dac3b084a305de))) (q (q (w 0x116c4f08c94895b 0x1dc42b6886b0656 0x1204411831301f2 0x1dcc38984af0ed2) (w 0x1d8425183a5003e 0x15b431f44df8ed6 0x154064463f8ee2 0x18c03d87470552)) (q (w 0x18fc21d80590aaa 0x64c5ce86f7013a 0x10451b84810ed2 0x137c0a182a1095a) (w 0x1d8400f87730ed6 0x2e2a02ac4a305de 0x7c3b9836319ee 0x1661778a3b00aa)))) (q (q (q (w 0xfc0e1819902b9 0x18f406886ed012a 0x1bdc3a3806300d6 0x31c4448cfd0256) (w 0x64c0a180f9024e 0x3263b287610ed2 0x2e2c1f989cf0c19 0x1154064847f19ee)) (q (w 0x15400f877308ae 0x128c17780330ec2 0x24a2064c76900b2 0x1d1c1ff82a90332) (w 0x1bdc19f885f06f2 0x11d4195833d130e 0x1645fd80c908b6 0xcc3b2876900aa))) (q (q (w 0x282202cc4a305de 0xc4c3078a3715c6 0x7c3b980590902 0x128c177803300aa) (w 0x3260898a4680b3 0x1dcc02c863f0ed5 0xbbc0198765003e 0x3e45f140598946)) (q (w 0x12044118ce11162 0x1dcc0b38b8b00b2 0xcc3b28055003e 0x1da2019c4a305de) (w 0x1660198713095e 0x21ac45985b70ee1 0x1824195860f06f2 0xc844f082f308b6))))) (q (q (q (q (w 0x12843b580e10dda 0xcc38981870946 0x208c07c8a370ec2 0x164670833f0902) (w 0x59e00f877305de 0x39c150c8e70d49 0x49c09584b10952 0x1540b38b8b07aa)) (q (w 0x1d840198713030e 0x7c3b9882301f2 0x49a0b3c0590902 0x59c3b283af190a) (w 0x61c02a872f0946 0x33843b080330e26 0x208c07c82ef146e 0x164240801f0ee6))) (q (q (w 0x15625a85328067 0x148c4ac8d0715fd 0x59e077882e80b3 0x2ada177c3d71915) (w 0x90462943138996 0x8440b43af85d6 0x115e446845581de 0x14ba040c4350101)) (q (w 0x1b84141861b0362 0x2dbc1a08b7710c2 0x5da0d8c07b06fa 0x92609b82dd0492) (w 0x1c72256c8c90251 0x27ac17644df81da 0xac11e852d19d2 0x11942ee8b948a67)))) (q (q (q (w 0x2641e9455588d6 0x13fc09540998676 0x2cea2dbc0fd15b2 0x68c369463f86be) (w 0x1e2608c87428da7 0x26aa405c2791355 0x20e240ec27f0516 0x9542d983e3091a)) (q (w 0xf0418f86010bfe 0x180642585e50be6 0x20be25a84bb1721 0x20d619583cf0ea9) (w 0xe62147c28f0315 0x192a219c3370866 0xc842fb82530776 0x21b64c7893b064a))) (q (q (w 0x23260818a0508cd 0x1a1418382e501b5 0x142c33381930242 0x95c56583751776) (w 0x2d742658adf122e 0x1dac499877081b7 0x237e0768aa885cb 0x17cc59483c1106d)) (q (w 0x17d424685e51096 0x240c3f383e30bca 0x24562f08b9e906f 0x11a419f83711a39) (w 0x14de29b85310bba 0x246e47d8a710ffd 0x293a494c19f143d 0x13a400c86ef0886)))))) (q (q (q (q (q (w 0x60c0c3818f0c1e 0x1ccc3d483210e76 0x2c00881190e86 0x238208cc2f3002a) (w 0x2f4c1688cfd009a 0xc8239dc1030612 0x129454847438236 0x238657c85070a12)) (q (w 0x18324acc1df0a89 0x20da4b3c5d71462 0x1d7c41bc2fb10aa 0x15ec198837890ab) (w 0x26ce35083e707b6 0x2f345aa83bb1539 0xf6c5c7861c9373 0x112c226864b1366))) (q (q (w 0x1b7446b846b08ca 0x19dc33c867315ea 0x1f9c12f88d69367 0x272e09b817c9377) (w 0x2ed24f0cc310f11 0x12ec64b49eb89d2 0xdce24283729413 0x2f821fdc4f707f5)) (q (w 0x10c449b4a1986c2 0x23c60cc88f0926f 0x2db24e6c3b31399 0xbe46854a1f8682) (w 0x7d603d81f49443 0x572518cd091605 0x323a127c3d1049e 0xaa460243d18c1e)))) (q (q (q (w 0x28ee0c783229467 0x4d451fc00d0da5 0x133c5bb4a478272 0x293e5b086e9073e) (w 0x29c60c0823d1079 0x2d1a548c5e519c9 0x13442678181188e 0x12342fa4a9d8bca)) (q (w 0xf4a554c5e7154b 0x22a2051c0a30afa 0x27404048a98bca 0x12fc21f8ae48103) (w 0x294c67b84e903e2 0x28da25fc4bd090e 0x10ac3084aab89c2 0x25d2457c8af0a32))) (q (q (w 0xcbc350497587ba 0x119c4c286e70896 0x514425432f96ee 0xf6c1ec88d6828b) (w 0x5541d7817c956f 0x151206fc0df026a 0xdf2571c25704be 0x2272176c37f05da)) (q (w 0x12f450d489d89ba 0x4e425b84a095cb 0x2c0e29e880c95ff 0x2c6e0818cd90996) (w 0x2ca611182f51a19 0x1822228c13908a1 0x6d43134b3b89de 0x189c59384a696c3))))) (q (q (q (q (w 0x157a253c63d0c3a 0x244458886231246 0xe3445b455f830e 0x14cc2fb438d934e) (w 0x219c42f807b0406 0x11fc4a4833f0eca 0xcc28885070986 0xb844028193039a)) (q (w 0x7c3b980f903f2 0x3fc311838c8a67 0xa406985330ebe 0xcfc3b2885f186e) (w 0x141c261847f1292 0x3e40c9898f1276 0x24bc09640d38066 0x24344a3438d824e))) (q (q (w 0x159c26484c5073e 0x246c45a80568a67 0x11d43b6833f0ed6 0x141c26183d9128a) (w 0x120c288898f1276 0x1d940c98033003e 0x1bb40f38a6c80af 0x248e17989908acf)) (q (w 0x142c1ec84c510d9 0x15c3b381930a0e 0x7a443c8b44925f 0x1db4465876a90f3) (w 0x97c17c875f10f2 0x192c47482f304ae 0x23a63b287711462 0x27ec0808cc10ed9)))) (q (q (q (w 0x15ac4cf82f50256 0xc9434683210172 0xb8c1128bab0b32 0x13f44a186a711d2) (w 0x19b43b881930e5e 0x1a8437385f90e8e 0x159a474c4ab094a 0xe7c07c85cd0036)) (q (w 0xabc25584a50992 0x1d9c25787130ebe 0x232c4cf45678066 0x19e42cc81df0d1a) (w 0x1a9c04980bd04fa 0x3c400280a700fa 0x159c095812719fa 0x18ec31684ff0bf2))) (q (q (w 0x18cc31b8b270cce 0x132435086e7073e 0x1d1c3b084ab094a 0xc840198767095e) (w 0x2e2a049c76109fe 0x6640678a33013a 0xa2437b808b0882 0xc845bc832504ee)) (q (w 0x1db205ec7130eca 0x2f43af80930fe2 0x13243508cf70ec2 0x12ac252874709fe) (w 0xcc3b384af0e26 0x23a41cf40938ee2 0xcc3b384ab094a 0x14243b682ef07fe))))))) (q (q (q (q (q (q (w 0x1d7c3a3831710f2 0xcc3b387650b5e 0x77e2bc8180817b 0x26ea13ec4a51095) (w 0x259c2fa45678996 0x1b9c48d899e8c67 0x177465f46378d42 0x1614567876a90f3)) (q (w 0xd1450b875f1116 0x222e26587730986 0x19d4473840b06fd 0x222c43c86e10dc6) (w 0xd1426584c9098a 0x140c42548799596 0xa42aa8599186e 0x283c1be86670dce))) (q (q (w 0x7d412d86a50d42 0x40c29f82ef0816 0x20cc2ee844b151a 0xd1443c87e308d6) (w 0x2504142899e8dcf 0x15541bf89b70302 0x40433388e70c3a 0x33642c887ef0d4a)) (q (w 0x113422585d91372 0xa162ee83450a7e 0x19d44738c7106fd 0x16662cc86e10dc6) (w 0x186c3328ba515a9 0xdfc4bb802300d6 0x183c2cc83db1a46 0x1da43b882850ee6)))) (q (q (q (w 0x14fc12d844d0896 0xa162ee83450a86 0x2dfa43cc4e916fd 0x222e307816116e6) (w 0x23a65c5836b1189 0x179c2b981411599 0x5062fa85f70bae 0x9fc2d28a6f0c19)) (q (w 0x17dc0a0890f0eda 0xf54108893b0bea 0x8463078ad28283 0x10fc37b82950649) (w 0x121c5bf85170306 0x62e14a818a928f 0x62c37b843f1439 0x31624fdc765090e))) (q (q (w 0x287625484b10d42 0x179c12f81b30a61 0x1a3446e831f0bae 0x25441488b5907b6) (w 0x119a0d9c56d16ea 0x28ce2ec85e717de 0x21e20d9c1b30ec1 0x74c2a048798306)) (q (w 0x1cdc4864a6f8b16 0x7c3b34a8d8ada 0x222c07c8c6a95ab 0x7c24087731046) (w 0x1674567876c9047 0x13a4302488b8b0a 0x208c3b3888b0c1e 0x222e0d9877100f6))))) (q (q (q (q (w 0x77c41d4b118ee6 0x1e7c56588fd136e 0x3c247ec36f0eda 0x1734094812b028a) (w 0x26e45648a4f0c82 0xe6c4a88bf2828b 0xe025b6c627149e 0x2d524a8c32d12a2)) (q (w 0x35435e85e30a4e 0x113409484cf01ce 0xcc45b685cd15b2 0x17944bb82d3068e) (w 0x35603d8951149e 0x5161b883310289 0x39c26786bd1095 0x17345b68129130a))) (q (q (w 0x19e21b8c951149e 0xdc44c9893d12f6 0x293c06a814516de 0x2c442f288fd0a72) (w 0x208c3b3895109f6 0x35603d81b30ee2 0x2adc37b89fd0ee5 0xd0402a837f080a)) (q (w 0x208c3b380d507aa 0x35603d81b30ee2 0x22220a2c3411301 0x14a4535437182a6) (w 0x28cc33585e30e6e 0x1b9c31181e1141e 0x1da40a289510366 0x80a0f0c07b01aa)))) (q (q (q (w 0x78247ec1b91666 0x3f4081846308c2 0xcfc1a388fd06e2 0x1db43b8859d00f6) (w 0x6cc06a87690dce 0x1dcc02a89fc81ab 0x101455b87690dee 0x112c35283d50802)) (q (w 0x133c58841e188ca 0xf6459386a50ed2 0xdfc0d9877103c2 0x78642f832d00f6) (w 0x6141ec844b1281 0x3c423584690312 0x18744698c210202 0xdfc19681e10c76))) (q (q (w 0x6cc564885f136e 0xcec22d418580f6 0x9240f682348313 0x786088830d05ba) (w 0x10e4216828111d1 0x12ac35041ed88de 0x9260c98ca3104e 0x29ea1b8c9e30c4d)) (q (w 0x35c68244058386 0x64c4be85670fce 0xb1c3b084618996 0xb8416c463b8ee6) (w 0xb72474c2f305b3 0x11ac07c88e903d2 0x13443f3897505e6 0x6fc1de853491d3)))))) (q (q (q (q (q (w 0x197c2bb801b0be2 0x19cc57a810b0dda 0xbdc17e82dd199e 0x6fe2f2897b05e6) (w 0x14d63b08a4b0e25 0x6fc16e85dd1159 0xcfc2c285ff05e6 0x25ec430873f0a9a)) (q (w 0x23a42f285390ed6 0x1dc40f4855903f2 0x3e460c41bf8ec2 0x21840d88237065e) (w 0x33220d8c53915b2 0x1c4c0c389111842 0x226604d8898865f 0x212c456cd190301))) (q (q (w 0x133c19781431223 0xb843a385e50362 0x6c647481bf0ec2 0x1dac261897b10c1) (w 0x121c2f2819b0a32 0x2182197c771087a 0x17d417b82fd043e 0x14d40c38ca90302)) (q (w 0x6c43b2832f0e26 0x14e40df87470ec2 0x6943b488e90bca 0x2b543b9863b17f2) (w 0x110c28c41b18ee6 0xcbe55b8940837f 0x18ee0f488050361 0x21437b8c650ec1)))) (q (q (q (w 0x20163b2863b01f2 0x9dc15187770ded 0x7a418782170ee2 0x30f23bbc1b10ed6) (w 0x1d943bb804f100a 0x13c61e47778c76 0x1d9c2b68536900b 0xb6c08b822a8a6f)) (q (w 0x1dc43b080f90a6e 0x6b40e18805061e 0x1d943b581e90eee 0x1cbc61981b10c76) (w 0x101461e41178362 0x18ec08b82bb1866 0x45e0f481b10e5e 0x7a40d8810b14d9))) (q (q (w 0xaee2ad863e8457 0x49c0728339007d 0x3e43a042db831e 0x9dc121818f05b6) (w 0x22454a821b0dee 0x8ac15d86ed0386 0x8ae3b0855b03d2 0x11cc19f846b0ecd)) (q (w 0x3e400788210986 0xc540f4855b05ba 0x3e0d8872f0456 0x86c37b803702c9) (w 0x16e413b829507fe 0x1dc43b5856d0b76 0x1d8400785850b3a 0xc540f4855b05ba))))) (q (q (q (q (w 0x2240d8872f0456 0x6c42ce800e806f 0xa541fc821a82cb 0xdc2dd81cb04ee) (w 0x3c2c2876b0ada 0x8ac3b0855b03d2 0x1da2007c1650ee2 0x1d940198aa7104e)) (q (w 0x1dc40d88761001e 0x5961458324806f 0x6c43f88115006d 0x158c0d68536806f) (w 0x17447682dd0436 0xa8c3b38aaf0e7e 0x1d943b58d2d0dee 0x6c40f480370ec2))) (q (q (w 0x100c56d41cb801e 0x14544c8812509f6 0xb94198856f0986 0x1dc42b685f913ce) (w 0x17745c241258ed6 0xc5416e80f9024a 0xdc3b3872f0396 0x3c3b281b103d2)) (q (w 0x175c46e41cb8ee2 0x1d9c16e80f9024a 0x1dac3b881e9006e 0x1cbc18a800f0eca) (w 0x27c43840378362 0x122c1858b8b0a6a 0x9fc113864b0d0e 0x16ec1ff8403081a)))) (q (q (q (w 0x17e42c285a50b72 0x185204fc2370ec2 0x27c306860709d2 0x72c1098215006e) (w 0x1d8469686f70d1a 0x1d943b8876b0ada 0xb1c0d88117001e 0x6c43f881b1062e)) (q (w 0x16dc31e8c36801f 0x222c3b481930496 0xd1c47e82251276 0x614515833f01aa) (w 0x6cc3b8859d00f6 0x280c3b240378ece 0x6cc3b881b1006e 0x1da204fc00f0e8e))) (q (q (w 0x11ac0c984c3055a 0x57206ac1011842 0x25404384c11a02 0x33dc0cc86ed1716) (w 0x2fec54d86f7055e 0x6cc3b887130c7a 0x3c3a380370eca 0x15ac34640878362)) (q (w 0x9dc4d384410b9e 0x21c14788b30dee 0x1d942ab859d0c46 0x6cc3b881b1006e) (w 0x80a043c00f0e8e 0x21c03981b916a2 0xd5c1af8ac901aa 0xdc3b2809f067e)))))))) (q (q (q (q (q (q (q (w 0x6cc3b881b105c2 0x1d8400787670e8e 0x34c44440878ed6 0x208c3b487610326) (w 0x26b43b2409f80f6 0x1dac0d98771013e 0x21c00781b10e8e 0x1422007c1b1062e)) (q (w 0xbdc3f940878802 0x251a069cc9f153a 0x1d9c0698765034a 0x130c45f40d3803e) (w 0x1dc42f2876d01a6 0x2a8a06ac5f90c22 0x3543b441178f46 0x35600f8767022e))) (q (q (w 0xbcc3b5899b1195 0x1794007876d0bfe 0x61614287e2824b 0x212c35e81430a69) (w 0x26e40c284cf0bf6 0x13ec2d787650f3e 0x1db42c8801f0ece 0x121c5af4185801e)) (q (w 0x6940cd8534834b 0x1daa0d2c7e70986 0x12a425889b512f6 0x6c62f287131096) (w 0xcdc04080a303c1 0x7c451486ed0fea 0x12f4157819b1436 0x69417985fb0362)))) (q (q (q (w 0x16440c28487087a 0x1db439781250b26 0x1182051c00f01aa 0x35600f8767058e) (w 0x28e06a80a30ed1 0x1c4c61683331095 0x22ea06ac33915ca 0x3c3b6879f030a)) (q (w 0x352092c01f0ece 0x42c3768125090e 0x35605180f90222 0x1d9c06984c31019) (w 0x17e400f86110ee2 0x3c3b680d50f46 0x1da2051c0a301f2 0x7c3b380a308c2))) (q (q (w 0x6645d140a3858e 0x106c30a86f70c16 0x201a069c7690b5e 0x144206ac1f905c2) (w 0x1314264819310da 0x1dcc3b2894b0ece 0x28c06a41258ed2 0x24c2d7870e81ab)) (q (w 0xc5c09284fd01aa 0x4963b480a30ee6 0x2f2049c4fd0125 0x1c4c069877101aa) (w 0x4944e285070a12 0x1da418b8193058e 0x2f60518773001e 0x1a8445a8c4f1195))))) (q (q (q (q (w 0xb7417781cd0ed6 0x1dcc4a58767062e 0x142428384a515f2 0x34e3b2800f0eda) (w 0x6c0cc80810dd9 0x14cc20d86270dee 0x2e2c38982af01a6 0x2b6466889c50a12)) (q (w 0x2f426184f709de 0x252c3b3876d0326 0x1dcc3b2800f0ed2 0x7fc3b540bd8146) (w 0x3c42268ad901a7 0x29942998bd70c82 0x1db40c9812719fa 0x34a06ac769001e))) (q (q (w 0x49c67e80f1089a 0x21b428540d38eda 0x1a42092c4af01e3 0x2e2c37b80ad0332) (w 0x109c33883b50826 0x1c4c0698cf70c72 0x18c50a84c9024a 0x18f2069c1930256)) (q (w 0x34c56c8cd1138a 0x49c37680d50ee2 0x3e4088810b19fa 0x1d944a58767017a) (w 0x28c3b9800f0eda 0x1d9a05ec7690326 0x141c50380330dce 0x22ac24b85f481a7)))) (q (q (q (w 0x100420580d30146 0x1db43b380330a16 0x2f43b48193001e 0xdfc4738b2681ab) (w 0x2b2c41384150956 0x34c06a83450dce 0x1db43b48193017a 0x32c44fb40bd801e)) (q (w 0xdfc05d807500d6 0xbcc47b8ace8177 0xcc3b383210ed6 0x1db426180a30ee6) (w 0x2ec3b840d3801e 0x1bdc56d89fd05de 0x2f340698acb031e 0xcc2468767068a))) (q (q (w 0x13ec05187730946 0x2ee007876d017a 0xc5c3b383450c65 0x2f405187730eb2) (w 0x2ec261800f0eda 0x94412a85448177 0x1ffa069cae30646 0x1dcc261876b18ee)) (q (w 0x356007876d0146 0x146422d818310fd 0x148c49989d50656 0x121c108876b0ee2) (w 0x243c3078770830b 0xc8417982530c12 0x17dc0c381a5864a 0x128c25e87130bea)))))) (q (q (q (q (q (w 0x33843b38463030a 0x1d9406a833f07ba 0x130c007876d0176 0x2ee0518773017a) (w 0x2b3206ac7590179 0x1db43f185dd18ee 0x177453c4185801e 0x1db4235846501f2)) (q (w 0x12fc38941b1801e 0x6e60c18187031e 0x24ec4c789ab0a69 0x39422d84a3097a) (w 0x18c0dc812d116a 0x1dac24382c70722 0x6143b281b1067e 0x28c3b980bb0ece))) (q (q (w 0x2f4007876d01aa 0x128c0d285f48373 0x2594307821110f2 0x1dac291848705ca) (w 0x10f44ea8770834b 0xd2c0d2832b0372 0x1dcc0c287650362 0x1d9c05d80bd0146)) (q (w 0x13a4007876d01aa 0x3e05e80a30ee6 0x12ac28283bb0be1 0x3e00787608147) (w 0x188205dc1b30ed5 0x15d414340bd85f2 0x616252893a81ab 0x1dcc64880370ed9)))) (q (q (q (w 0x1d843b2809f0ece 0x1dac007875f0e8e 0xdc05d8770806f 0x2d143b640378e8e) (w 0x2b240e681d7067e 0x49c67e863d15be 0x262c3b3855f0206 0x6cc3b8819300ae)) (q (w 0x1d8401b836f0ed6 0x1d1c3af87690ee6 0x25d441c4037801e 0x159c26584f91692) (w 0x132c05181b31546 0x3c3af801f0ece 0x1d1c13e876b0bca 0x1d7a01bc769006e))) (q (q (w 0x1d9c02bc00f17d6 0xdc2ae8769003e 0x40c58d8a7e813f 0x1d9c265809f0eda) (w 0x3c3af8769003e 0x45c2ad8056813f 0x7c3b38769013e 0x2dc14b409f806e)) (q (w 0xc041f38a90816f 0x1dc43f3827d05fe 0x3c3af84cb0eca 0x45e16488328177) (w 0xdc3b6855900ad 0x1d943f380bb022e 0x132c007875f013e 0x15e3b4801f0ece))))) (q (q (q (q (w 0x114a04fc4c90a09 0xd2c3b2876d0ab6 0x1324081846b0682 0x1da401b800f0ebe) (w 0x140c14b85be8177 0x64418388c90446 0x2eec67e853d0326 0x19ec33586890c4e)) (q (w 0x28c33886a1073e 0x95c02685d90896 0x2a3c5ae846b08ce 0x15c01b81f914fe) (w 0x1d7c3b481030176 0x243c2f14117801e 0x14f429d82570b72 0x2ef456f82b91592))) (q (q (w 0x19ac42184a7089a 0x1cec095812719fa 0x12bc27f84fd0d42 0x2ec01b81f90956) (w 0x1314007875f0206 0x17da08bc769022e 0x29141678257121e 0x40c05d85f50bb6)) (q (w 0x45e08b800f0ebe 0x189c03e80db1591 0x4ac4218cfd0c62 0x24bc3b040db8206) (w 0x36c1cf840b034b 0x45c05d803703f2 0x3c3af8769142a 0x2ec20b81a48177)))) (q (q (q (w 0x232205dc769022e 0x1d7c3b480bb0a02 0x2ee3b48511001e 0x24a06dc1530ed1) (w 0x2d7448f8ac9068a 0x49c67e88430c7a 0x12ac25780db0256 0x1d7c08181170176)) (q (w 0x1dcc01b81f9001e 0x247a01bc76900ae 0x414313844d15ba 0x64c01985068127) (w 0xdc3b387690ec2 0x102c4558aa90177 0x2ec28883d900ae 0x1da401b87670066))) (q (q (w 0x1dac33c8a8c80af 0x263c02b892f1772 0x1d7c01985111276 0x64c00780370ece) (w 0x2152019c7690ec2 0x1d9c08182d103ae 0x3c3af82fb003e 0x1d9a01bc7470ec2)) (q (w 0x1d7c26184e1151e 0xcc1568033001e 0xca02bc0370ee6 0x167402b80bb883e) (w 0xcc01b87730c1e 0x1d9c19f8ae680af 0x3e4081892101b7 0x2ec16582d10bbe))))))) (q (q (q (q (q (q (w 0xcc007875f03ae 0x3e408180da820b 0x4142c28b150a8a 0x3c3af81d70066) (w 0x1dcc30780570eda 0xde0198747006e 0x1dac3ff833f19c1 0x1db401984e10b0a)) (q (w 0x13ec364876480af 0x1d9c3af876d0066 0xcdc3a640db801e 0x15742438a8315a6) (w 0x15c02a80db087a 0x183c2fc80370b46 0x28ec37b40578066 0x36c2e98a4104ee))) (q (q (w 0x183c05d85f9006e 0x29dc3b080570066 0x15e019860f00ae 0x240c05dcb190611) (w 0x3c3af87670206 0x15c3b982fb003e 0x3c3b0875f0eda 0xbec2e88ad4803f)) (q (w 0x156400787610ebe 0xab201bc037003e 0xdc3b9805789d2 0x2f9a00fc033003e) (w 0x27743b8403781fe 0x116c1e18c57003e 0x10c42128b8b07de 0x31945e9876501ca)))) (q (q (q (w 0x1d9c0818033031e 0x36e3b0800f0ebe 0x1bdc23784db13b9 0x7c3b8876101b6) (w 0x12f43e440db8066 0x128c0a08054820b 0x1d9c3b8819d0a32 0x7c3b280db0066)) (q (w 0xca08bc03309d2 0x61c65c414189d2 0x17dc1ea85e70ae6 0x27ec25180550bea) (w 0xdbc0a081050e26 0x3c3af8761022e 0x36c00f87710066 0x5060cd81f0822f))) (q (q (w 0x13a452b415389d2 0xcc0c58713097a 0x1bdc06d801f0ee2 0x8fa06dc761022e) (w 0x334c31e82b902ca 0x4ac67e81c700f6 0x40c00f8771024e 0x2b6a08bc00f0ebe)) (q (w 0x17045a68467081a 0xa2c2ec85e70752 0x29120b2c8530aea 0x17ca0d2c5e71702) (w 0x123401c41b18ae6 0xd040d281b115b6 0x121c3b2810302ca 0x1dc43b3877301b6))))) (q (q (q (q (w 0x1d7c01984fb003e 0x112c5f84039801e 0xea4234831d0362 0x45c08180390612) (w 0x3c3af84fb0d92 0x36c01984870eca 0x1d9c00f87710ee6 0x17642258ce48073)) (q (w 0x119c17a82f90682 0x1d9401c8a8f08d6 0x1d9c0198103090e 0x7c3b8877301b6) (w 0x3e3b0800f0ebe 0x319437b89dd08dd 0x24dc3b284e10ee2 0x1dcc3b0801f001e))) (q (q (w 0x10fc0f640398066 0x2e2a06dc00f0066 0x10c4212819b08a2 0x1e943b2871305e6) (w 0x13843b08c650316 0x1dc43b9800f0066 0xe406d86f7003e 0xe600780330902)) (q (w 0x1dcc01c8a350065 0x36e00780330902 0x2b445982770059 0x41402a86190e26) (w 0x138422e850f1006 0x36c3b0819d001e 0xc6c3b980390066 0xe4019800f033a)))) (q (q (q (w 0xe469686f68073 0xe63b0801f0ee2 0x3c01c80f9154d 0x1f5a007c0330ee6) (w 0x3e3b5800f003e 0x2f1a00fc3f50555 0xef4431403389ca 0x136c27289a88073)) (q (w 0x36e07d89f080ab 0x45e140826f0025 0x2b220d2c029157d 0xba20d9c005167a) (w 0x6e62f682b705fe 0x2bda0e5c9151255 0x1b2a0f0c8d119ee 0x38e0bb80a901c6))) (q (q (w 0x2b40b985491319 0x4443654173813a 0x290c3c841ed855e 0x84e27b898c83ff) (w 0x7fc3ea421599ee 0x5f40f6877f042a 0x2540a880e302e6 0x7fe04e814d0332)) (q (w 0x8ae26e84e71319 0x1eec121c1131401 0x5f411587c503fe 0x2740cc80e302e6) (w 0x38e0a68151012a 0x53627984ed1319 0x38c175809b05e1 0x30606083fc81c7)))))) (q (q (q (q (q (w 0xd8c135827100c2 0x4e4089801302fe 0x66444881590d96 0x53405580e3012a) (w 0x90c0bc4173813a 0x6640a68173029e 0x5ce0558095013a 0x1f540ffca430efd)) (q (w 0x1f140bc80af03da 0x12e425e814f131a 0x10b413380cc815f 0x9d406183fc829f) (w 0x1f1452187d50b52 0x17402d877f029e 0x4c0b581ed009e 0x2ac05788910d96))) (q (q (w 0x27404a80e30332 0x14c060405d8272 0x1841f480cc8183 0x9ac13882650182) (w 0x4e4009805d02fe 0x2bc44881590d96 0x38c04a809d0332 0x1760b987bb0156)) (q (w 0x98c030c1ed03fd 0x1eec04a819904ca 0x2292057c7c50faa 0x238c0ff40c18972) (w 0x332028c0bf00a2 0x1eec0558051015e 0x1f1410a87d502e6 0x26341f583f70456)))) (q (q (q (w 0x2740cc80e30182 0xabc0ff405180ba 0x1f543e280510d96 0x1eec02e82150456) (w 0x14604a809d02e6 0x17618884f702f9 0x290c3dd813f1331 0x272c0bc830d0efe)) (q (w 0x7fa057c1370e7a 0x5da05fc73d061a 0x5343dd80bf00c2 0x1f1402e87d5015e) (w 0x8d409b8159097a 0x25404d873d00a2 0x38c060898d015a 0x1463c8809d0332))) (q (q (w 0x5dc0f687630efd 0x3c0a580e50332 0x14407986cb0152 0x3e43fc405d812a) (w 0x3c0a5819902f2 0x14407986cb0152 0xc343bf82f3012a 0x14604d873d00ba)) (q (w 0x1440a68a5f0f75 0xc443c8877f0faa 0x1cf4007805d061a 0x267a028c09d0136) (w 0x17fc1f1864b177e 0x9fc4cf405d8fce 0x33dc4c640618c96 0x212c3ea84c10153))))) (q (q (q (q (w 0x2b407981570946 0x2be09a80510332 0x32c1e283eb1319 0x5540ab83af093a) (w 0x2bc0bc80f30e7a 0x2be09a80510332 0x4aa05fc42d17b5 0x2fc3e287910326)) (q (w 0x55c06280cb00c6 0x5c40ba80dd01be 0x66439e80af01f2 0x84a057c13500a2) (w 0x2b405440bf893a 0x13040cc80bf02fa 0x2a63d482fb0faa 0x2f6c05684e702f9))) (q (q (w 0x1dfc0ab80a90f8a 0x1440cc810b01ba 0x2632054c0af026a 0x2b40bd849d0982) (w 0x2fe0cc813502ee 0x2a405f80f302ad 0x2bc09a80510332 0x12ec0c440a98f22)) (q (w 0x3d407986d2815f 0x205c08e8202817f 0xbfc07d80ff04d2 0x3060eb88451912) (w 0x982061c4dd15fd 0x9642c981db10d2 0x115c48540cb8602 0x13ac09d83e481bf)))) (q (q (q (w 0x3004077876281c7 0x11ac2ec844b0146 0x4de081846715b2 0x300a09cc4ff0be9) (w 0xac43fc82cf04ae 0x4fe25d88148277 0x22520a5c10d0b55 0x306a0a6c7fd095e)) (q (w 0x2d6a0a7c39f164e 0x15841cc4155856a 0x2bc596802f06b6 0xce424284310976) (w 0x5c62ab8d1082b3 0xc0a09fc487027d 0x8f416241738d06 0x15ea0bbc18102eb))) (q (q (w 0x5e61dd8421158a 0x5ca0bdc4ab0401 0x3bc31441738cde 0xb040748b1e82fb) (w 0x7fe1f6844483db 0x572100c5db0be5 0x22440d142138336 0x3a41b84215988a)) (q (w 0x2fa4592422b81de 0x7fe1e381fe8487 0xb02125c0411649 0x206c39042598402) (w 0x98e14888b284c3 0xb9a132c1b70b01 0xe32132c2650946 0x1294200839f0456))))))))) (q (q (q (q (q (q (q (q (w 0x8ae283850915f2 0x26ca133cbff1695 0x25ec135c8610682 0x496554812484df) (w 0x622138c4c518f1 0x24c20c4c00d1886 0xd1c1bf4281815a 0x41c1a3846a850b)) (q (w 0x15b42b98060850f 0x18614585f71276 0xe542a78c83072d 0xa561288cdc851f) (w 0x188a155c4f50ba9 0x2c8c5bc8107004e 0xb3c56f82bf0582 0x1c22083c2b1108a))) (q (q (w 0xac40fd42ad90a6 0xaee1ab88fe83f7 0xa3a164c83f0be5 0x28fa02dc04f00b6) (w 0x2362147c0170026 0x1122165c8db15ee 0x245238157012a 0xb6e2c68b468013)) (q (w 0x2232172c2510f7d 0x10c414742eb80ea 0xc1e48587f885e3 0x309a185c8e70255) (w 0xb3c0e7867319de 0x1af20e7c2b10206 0x19c4637430d8682 0xc565e185f2861f)))) (q (q (q (w 0x73e1588865039d 0x1d8c18dccef0ce5 0x2cda191c2b110ca 0xcc627084751766) (w 0x1be21abc4e30f75 0x1b3a1afc7851a5a 0x2f21b1c10d0226 0x9dc07540bd85ea)) (q (w 0xebe3fc800e86e3 0x1d521e3c94f0f65 0x210c04943eb91ba 0x24e0818cfd0256) (w 0x307a1f7c83508b5 0x13dc62543f589ee 0x1d4077812887ef 0x1484272882e87f3))) (q (q (w 0x15b43aa44058a3e 0x2e4426d851a8837 0x584202842b105e 0x101649a875482c3) (w 0x1c4220fc6bd1151 0x14c6944427945a 0x7c04d8893018a 0x35e06b876e8883)) (q (w 0x12ca226c0f515f5 0x17642258a050362 0xd0455484d488a3 0x61c228846908ce) (w 0x199c5de88e70256 0x2de433986bb0d86 0x14e424484fb02ca 0xbd43a881030eb6))))) (q (q (q (q (w 0x11461b782f905f6 0x1d4a229c4fb0d91 0x112c4ae84530492 0xd1456e846b0bba) (w 0x40c3ad84510eae 0x2e9a124c2fb0ea2 0x330c0968ad7004e 0x1cdc35281b30c3a)) (q (w 0x104420387550ada 0x6ce29c8193082a 0xe141c18cab0ffd 0x10f42b44383867e) (w 0x16141f185090ea6 0x17e431b87ff07b6 0x5521c2c75b0ad6 0x300432584078bd2))) (q (q (w 0x2e840de83850696 0x15e42bb88b504ee 0x148c4b283250ada 0x241a1c2c7550eae) (w 0x2b2c150441189ea 0x21e26480868543 0x1bc37a8cb301d5 0x3ae473861d0e9e)) (q (w 0x1bd404e81991901 0x2c9c28483ff0172 0xe941da827701d6 0x10603180fd0082) (w 0xb0205cc5730bed 0xc941298c631846 0xc5c59d40eb8642 0x11463c1839e874b)))) (q (q (q (w 0x11862c7893d0b7d 0x214c159893503d9 0x3b4631446f8bca 0x8e45cb4473830e) (w 0x125e0e283250be6 0x127601c840d0701 0x2002253c43b019d 0x17942ff87e707c6)) (q (w 0x13564858128897f 0x42e088810b0da9 0x1eea26ec07911bd 0x130414744e5926a) (w 0xbfc13444eb8972 0x13be0778c2e84d3 0xbc2282c0ed001d 0x12ac05c42f1884a))) (q (q (w 0x286c6798c428173 0x12dc49444258906 0x120c3f544b789b6 0x39e0738c388a1f) (w 0x2d430e81010245 0x124c09940918122 0x194404881470292 0xb0433b8673056a)) (q (w 0x3b40c388b30d4e 0x2d627082108123 0x48e50d80f30745 0x121459688c505e1) (w 0x27342d7828e828f 0x60c1e587928293 0x10f405a85190fb6 0x2bbc3c084d9090a)))))) (q (q (q (q (q (w 0x6f44ed40b58eb2 0x15b415f83cf0bee 0x1a3412b86770d2a 0x15b43fc82cf051a) (w 0x3e415880b50fb2 0x12141b78479001e 0x2bbc3c084d90f9e 0x298c00740b58eb2)) (q (w 0xa3e3ac8781027e 0x2d667a80b50291 0x13c3694149851e 0xd6c0a380dd0722) (w 0x4fc0a48373132a 0x121405a8431066e 0xd744ec847a809f 0x91416f8a92816b))) (q (q (w 0x5641e9857f0452 0x1d6406e86d3006a 0x2d409f804f0a72 0x1c942428431066e) (w 0xe642e283d2816b 0x23ac64a802f006a 0xcdc05a84e31412 0x234409f84850862)) (q (w 0x128400640358862 0x33d44758c9502be 0x75c3bf40b5806a 0x2fdc3ff85450eaa) (w 0x14e443d82df0b0a 0xe24250816b0c22 0x2954006802f087a 0x5a0a3c5190a36)))) (q (q (q (w 0x121406e85ab0076 0x2d40a3403b806a 0x23ac670833f01ee 0xec23e84e319ea) (w 0xd40278759090a 0x1b4c21e88d08077 0x121450d847d009f 0x5a01dc03b01e6)) (q (w 0xce40278c7509b2 0xec08b8cf508b6 0x62027c485006a 0xce43ac86df145a) (w 0xec08b800f08b6 0xee0278485006a 0x136423c80e10941 0xd467a803b002e))) (q (q (w 0x52c00b4035890a 0xee01a84bb096a 0xca466f884b1259 0x33d40098669001a) (w 0x128c25a84bb0076 0x2aa468c4035806a 0x2ba201dc84b0302 0x2a1c481404f8336)) (q (w 0x187457c86a4816b 0x2aea06ec0ef0236 0x45e47580e1858e 0x175407a886f0311) (w 0x1dd45168717097a 0x120442e8733022e 0x23440358ac6822f 0xc0417f87170f7e))))) (q (q (q (q (w 0x29c43fc8883145a 0x3e40fc85390eea 0x1e2c670833f11d6 0x38408b8799006a) (w 0x12d449340e191d6 0xffc4bb41178976 0x1ec09581830a32 0x45c00780e10e96)) (q (w 0x23ac67080f9067e 0xd442e878b09c6 0x6bc5b140e18902 0x5261e0857a828f) (w 0x192a0a5c5f50be6 0x2f45d6415992f2 0x57e2b687ba817b 0x5ae12d825f1089))) (q (q (w 0x17dc2f4856d13a5 0x16fa0ebc5f506da 0x1eea114c27b02d6 0x6dc0a442459036) (w 0x52611186af0d1a 0x1c4428384c90249 0x1c62092c7510ea6 0x6bc0da85df14de)) (q (w 0x2eda12fc2c50582 0x2c0c5a9428f84f6 0x132c0818ae109f2 0x32f21b9c0ef06bb) (w 0x14cc1c4c38d1842 0xd2c45c8464871b 0xc921c8c4c90b12 0x4921b8c74b06e2)))) (q (q (q (w 0x1d4c3a58711031a 0x49627d8143095e 0xe8e66a87df12b1 0x13a418b860f0c11) (w 0xfaa1e5c1250ea6 0x9fc19089ab0bd2 0xb1c0c383250516 0xfae3ad85f90e96)) (q (w 0xea216cc31705b1 0x23742fb832d061a 0x15b42b7851510d6 0x1bd44fe875b07d6) (w 0x13ec3a5874f18ca 0x3e43aa87590ea2 0x1c42186ca0d0036 0x121c1088a1b07d6))) (q (q (w 0xc36506830d09d2 0xf2e3ac83cb07d5 0x1c4425e830d05b1 0xc5c4c882d98796) (w 0x1d5c47b88ca861b 0xc5c16e81cd061a 0xc9402086aa861b 0x39407a812d024e)) (q (w 0x69459240418326 0x1bd43aa83850812 0x1ea4192837104a6 0xffc28384a5076a) (w 0x1c4415781930a12 0x33443a583f5024a 0x13d43a884c30eae 0x3c1b782d90ea6))))))) (q (q (q (q (q (q (w 0x694419874e834b 0xc5c16e81cd0eae 0x69627a87510986 0xf4c12682e11831) (w 0x1aac050833b02b6 0xffc02081a503de 0x1c4415784c10a12 0x13d41fa8751024a)) (q (w 0x64c18b82dd0986 0x1063a582d90ea6 0x8ec4b888b30d79 0x17d40c083c1182e) (w 0x28646b85910bca 0x40c17d80bb1339 0x292c0a087108177 0x132c3ad8753087a))) (q (q (w 0x1d3c3f38b410986 0x63c0124141868a 0x2041da86f5083a 0x339c51486ab1722) (w 0x28340cd84bd055e 0x1d4c21e84870036 0x28200dc75b0e9e 0x61c00e85f50926)) (q (w 0x2ac2012c5e50e22 0x29c012801b02f6 0x1dbc31a86b30c46 0x17ec56c875512f6) (w 0x179405d87490b0e 0xbcc1a2834d0696 0x7c200dc14105ee 0x2b3c3aa4025887a)))) (q (q (q (w 0x130c0cd80250e9e 0x96551875311ae 0x17d40c081c5043d 0xbf42f28711030e) (w 0x2a443ad408185ee 0x2bc42688081004a 0x9617b82fd11ae 0x6c232844b0141)) (q (w 0xea00dc0250bf6 0x1f9c26584d11496 0x50c01d401b8036 0x292a012c4cb09a2) (w 0x134401287110102 0x28606b8320804b 0x29e35389fd0de9 0x2de405dc2d90e91))) (q (q (w 0x183c513882f014e 0xbcc44080a10eba 0x2b640c3832113c6 0x1d3c3a5879b0ea6) (w 0x60c0df40a78e22 0xcba06bc127095a 0xcac1be837900f2 0x26e406b80e508b6)) (q (w 0x1364462875d067e 0x1d3c27d848b07a2 0x217441785af006a 0x29743a441418902) (w 0x1d2c3ae800f19f2 0x394307845b015e 0xd439580d70a2e 0x35e21b80f90902))))) (q (q (q (q (w 0x20bc0a08b9109c6 0x50607c848110ba 0x4143888c2d0e95 0x120401a84ad0886) (w 0x1414468871082b7 0x56e07c815b0856 0x56c41780d71721 0x136459b40d789c6)) (q (w 0x12040a080d70756 0x35e27188eb006a 0x28dc007844d084d 0x1d643a484e30902) (w 0x50411987548283 0x35e06b875b0902 0x22cc2fa85e700c1 0x30fa030c7110e96))) (q (q (w 0x1d6a0a0c4bd033e 0x128c030884b147a 0x6742738c3f0a3e 0x1861ea842d0282) (w 0x179400d808110c1 0x5063078a268103 0x1d6c17980810eba 0x1d2c0c58a4b0d4e)) (q (w 0x1bd406b875107aa 0x22ba040c0610e22 0x56e2fc84e70336 0x1d6c63f83f10e95) (w 0x1d2c0ad875d0f4e 0x18437a8081097a 0x604137875480c3 0x26ec1da85af0036)))) (q (q (q (w 0x10dc52c84c312de 0x1d442f280611722 0x3a040c74b01ae 0x1d5435580e50496) (w 0x2043a78ae5027e 0x20444dd8749055e 0x2e4421b8a590986 0x30c3a585e500c2)) (q (w 0x91c099801c8103 0xc94328828912fa 0x67437a80e70142 0x1c442d7848b19ce) (w 0x1d2c04080d70ea2 0x1784160800e803b 0x28425486a11392 0x4fc07285e50bea))) (q (q (w 0x18400e8b91076a 0x20406b87510e22 0x1c4200ec43d0e96 0x743a58081030e) (w 0x7401280a6803b 0x1d2c06b87510102 0x39424b8718803b 0x8c033845b001e)) (q (w 0xde41bf80d30656 0x1bd41e88757068a 0xffc21b84431722 0x60c3a58061105e) (w 0x743ae860f02c2 0x1d3c39c80d70ea2 0x1d743078061105e 0x13a41084067803a)))))) (q (q (q (q (q (w 0x743ae80670103 0x1d7200ec061105e 0x106c12c4067880a 0x20bc1f780e5001e) (w 0x7600e80610eb6 0x1d741f38a1d1095 0x1d6c124874905b2 0x61c19084870e9e)) (q (w 0x18606b8751003a 0xd1466b8acb0745 0x182c2c2859d0eae 0x130c012875d0c1e) (w 0xbcc1298061014e 0x1c4445981870642 0x1d4400e84870e9e 0x2e42030c74b01ae))) (q (q (w 0x21cc25b819f14c2 0x40c05d40a780c6 0x29e0a080a70256 0x941e081c504d5) (w 0x6c425818105ee 0x94c053875d0bca 0x121c3a78277063a 0x1d2c06b8751003a)) (q (w 0x29e17985af00c2 0x1d5205dc5e504d5 0x941e080bb0af2 0x6c425818105ee) (w 0x27f43ae85e51792 0x29c192818f0dea 0x1d4400e84870e9e 0x18425e874b01ae)))) (q (q (q (w 0x943f340a78b5e 0x63c37a89fd0eba 0x35c3a880a70642 0x9603084bd0e96) (w 0x18601280670eb5 0xc2415b804d05c9 0xb341688165063e 0x1d2408184530492)) (q (w 0x1d3c3a884fb05b2 0x35c2fc875b090e 0x18400e80250e96 0x119c0818302803b) (w 0x20e4527844b0d16 0x192c4298838804b 0x2ac400d896f094a 0x159c55189750e96))) (q (q (w 0x743a984cb0146 0x6cc41c40618bca 0x6c18985090eae 0x28c2b38aa30326) (w 0x4043a585e50996 0x184420846b0896 0x6e00e87530996 0x1d243aa80410619)) (q (w 0x11ac020c0f90206 0x1d74264850907ae 0x1d4c00d874b0326 0xc343aa4061803a) (w 0x4ac023862680cf 0xe7c020846b19fa 0x2b642838af9094a 0x6c3a581930eba))))) (q (q (q (q (w 0x106030801d0ea6 0x1d2465982af06e1 0x194421874f0dea 0x33dc3a5819300d6) (w 0x1d4c22e81250e22 0x19600d875d003a 0x26ac67f8a850d19 0x3a4129861d0c4e)) (q (w 0x3c3d48497064a 0x33f4093804100c2 0x1d2c0c9812b00ca 0x29e00e87530036) (w 0x125c07489f10f7d 0x288459482b11106 0xd14209807c81af 0x2de411f864b0c5e))) (q (q (w 0x24c03e40e78326 0x12ac593839f0c5a 0x2b2407386a7131e 0x1cec06b863d0572) (w 0x1940538b291442 0x4940938cfd0256 0x1843a5819308ba 0x743a98041098a)) (q (w 0x40c033874880c3 0x104261806101f2 0x33b200dc01b0eba 0x5343a94041882e) (w 0x242c6324061803a 0x26ac68b84570532 0x17d42558a8507ba 0x19e40c988e10be6)))) (q (q (q (w 0x188433d86730d26 0x1640e0406584a6 0x264407780e90eae 0x1942ed82bf0582) (w 0x238433984c30cbe 0xc9412982f30eba 0x1d4c0c984970f52 0x27043a440658e96)) (q (w 0x1d52033c74b05ea 0x1aac67e80d100b2 0x252451b875701f2 0x1d442418945084a) (w 0x102414c40598036 0x142457c890d1462 0x1d3c02c84c3007a 0x188433c80650cf6))) (q (q (w 0xc94129849700ce 0x1c4417081930f52 0x1d4c3ae874b00c2 0x6e00d8751003a) (w 0x129411d897d02b1 0x64c5e483250956 0x1662f2884b0be6 0x17fa030c4c70079)) (q (w 0x1643a5406582d6 0x6e00d801d0ea6 0x3a00ec5df17c9 0x130c678401b8036) (w 0x8f42dd4067938e 0x2c22049c28b057e 0x2bb43ca40a7809a 0x1e52068c58708c2)))))))) (q (q (q (q (q (q (w 0x240a06bc93d04a2 0x43c23f40e78b26 0x211402487f8821f 0x4ce2ed836c824b) (w 0x1920acc3df0d49 0x188c63940658602 0x25c43e5415b990e 0xbf457a41618f2e)) (q (w 0x2d04236878301b2 0x5962f288530b0e 0x2adc2c884d107c1 0x6964bd876e8317) (w 0x127a0d9c6c50965 0x20ec58041bf8bce 0xacc15a81b504be 0x71616082c50bbe))) (q (q (w 0x7be1808a711931 0x2820f8c04b0c91 0x65420980610d42 0x656110801a8143) (w 0x111a10ec21d0035 0x221a10fc2f905ea 0x152c2a6833f039a 0xa5442242218206)) (q (w 0x9260db82c8847f 0x92e27984ed1619 0x1c62126c3e31341 0x10c190847304a6) (w 0x3b40968127064a 0x9462438ae48087 0x1c0a12fc1931829 0xe44b2426b8326)))) (q (q (q (w 0x164401d426f8aee 0xa262f285ff0fce 0x1f843ea8a110fb5 0x1f3401a87b68517) (w 0xade1dc86bc852b 0x6c3658abd001d 0xb263078a508573 0x1b7c00c82fb1495)) (q (w 0xc9c399875911a2 0xcf425d82c90da2 0x1b4c01a8c5b0902 0x26cc1a280ba8593) (w 0x61c4be40bb92de 0x2ec268803b15ea 0x1ccc4bd81811792 0xed40d185e509f6))) (q (q (w 0x1b5419b86cd0d96 0x1bba01dc3270592 0xb7407c8c6513fa 0x1b4c1e481ab0232) (w 0xc9c399803b0e8a 0x1b9208cc3370d9a 0x1b7c15c85531976 0xe841b481ab0232)) (q (w 0xb2436a83370d9a 0xc9c01d87450c1e 0x244007403b8da6 0x66c4be86ef0032) (w 0xb2436a8183033a 0xeca048c3270e66 0x2442438ce714a6 0x179442584a31792))))) (q (q (q (q (w 0x1ccc369833d087a 0xeca048c03b064e 0x116410887a709b6 0x121c01d83270da6) (w 0x46404886d08233 0x3a01dc03b067a 0x28e41be4091908e 0xcfc377885f0036)) (q (w 0xcac3698551130e 0x1bac19381ab0352 0x1bf400741198076 0x4642ac801b0573) (w 0xcac36981710d9a 0xf208cc3270d96 0x19f433a803d9552 0x64c45a83250532))) (q (q (w 0x8f40d186cf02e3 0x348c4b285771742 0xcac36689870a46 0xec37586cb0dca) (w 0x1d1427884748593 0x5c413b80a10706 0x1ccc0c9895f064a 0x15dc16483370906)) (q (w 0x2444b2823d0ad6 0x46437285231742 0xc9c19581a30da6 0x1b54365803b0dd6) (w 0x1b2c19582b88123 0x25e403089b48143 0x1cc2030c5e50996 0x6ac07c810305ba)))) (q (q (q (w 0x148c69187d08233 0x15642ae86e50d9a 0x9c409580630436 0x94c2bb80610232) (w 0x21ac17982770476 0x1ccc0c987a912e2 0x6a419581a30da6 0x1bac36583270356)) (q (w 0x28400d80910076 0x1862ae801a8077 0x152048c43d05e1 0x454085405589c2) (w 0x42e271824a8143 0xca08cc18f04d5 0x3d40c440338c1e 0x62624388d482e3))) (q (q (w 0x8520d4c19d187d 0x67416541ab8332 0x35e12a80d6842b 0x2f2211dc58f05b5) (w 0xd2c0c5424b8bca 0x9562b98d168317 0x6a135c5231a0d 0xa9400d42a38546)) (q (w 0x70e0e1801a854b 0x6a15cc5590035 0xaa400d42c98ab6 0xa7e14f801a8553) (w 0x6a14ec29d0035 0x21400d408b8116 0x1fe03f801a810b 0x6a041c0830035)))))) (q (q (q (w 0x7ac00d41e583ca 0x7a60f4801a83d7 0x6a044c0890035 0x86400d41e783ce) (w 0x85e10b801a8433 0x159200dc21b0035 0x7e4046421b83f2 0x7e60fc82e0811b)) (q (w 0x1542165c1470301 0x164c1e642d183d2 0xb6e0b58bd885b3 0x152a16ec2650d95) (w 0x1b4c2ce89e10652 0x12428942e18da2 0x226c4478b390d5e 0x1b2c172c07b036e))) (w 0x321c61b888901d2 0x5e3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(4,39881302521181483182778978484463239301),(6,119860593524869),(7,52),(9,119860593524871),(11,119860593524883),(12,702641815212294172),(13,8560081975006121230376),(14,454900949316952085),(15,126457260597391),(18,1416249785052182629973454309323360093365289006),(22,7674638256168252850309),(24,17047003262),(25,9408924968811891384480),(26,15101255881),(27,40135865565191),(28,8187912261),(29,108311694327940),(30,6510305312),(32,436900845800923153),(33,292763114984939524),(39,9445818456959444689053),(40,86321394720868),(42,1148541615004549206),(43,140203907670241),(44,8523620417),(45,574474001738252496559116836999),(46,2576168109980266115307515287126060),(47,311994743623349224523654709292),(48,132506789158952),(50,572024226576769071),(51,64983341832964722305146888),(54,4169401049959085973511),(63,79723788034088),(64,1148550411231920329),(65,110510113611816),(66,79723788017704),(67,436896997912944672),(68,110510113595432),(69,110510650499112),(70,900795251014271017),(71,7674638256168252833927),(72,123709689569481),(73,4169459592355054501933),(76,8707854109071897665669),(79,436899747228942415),(80,100615448461398),(81,67076719624269),(82,436891499951816712),(83,21460573363691889757585447),(84,86321528971364),(87,1013428677172691077),(88,2271810629665761341916591130017801),(90,38387453461827544915828780),(91,752686888506613150203798364169),(92,7584096333),(93,21103766332860490000485045421388185644),(94,247607655226182268162763169796),(95,131951932645510),(96,572013781216305193),(97,15101288605),(99,53331213074449),(100,122060220784775),(101,572013781216280623),(104,572019281995890735),(105,463909248888594464),(106,62127776047145),(107,69825900978223),(108,69826370871355),(109,255033179546539802133392449540),(110,1967626491485306554722645574828038),(111,1787959292192882711),(112,127008694263872),(113,5172559208745083154613084496306308),(115,69825901084719),(117,27203708975713964486033428),(120,3579082730948629372960),(130,8302034751047790207121),(131,3726634151794729984038),(133,122609976574048),(135,999917328065290387),(139,123709890871360),(140,123154966519841),(145,544758906843896893748045586566),(146,34088551882759),(153,67626139557933),(155,3800466180030907998261),(156,67076719632417),(157,255033179546553311831286497284),(158,999920078253678749),(159,123708817088660),(160,1148550411231813822),(162,436896997912944648),(163,490921499461754888),(164,13429734139950069620777),(165,1639377342089166892),(166,6509994013),(167,1010278759292085874705953980433),(169,1148541613997891741),(170,549493036447866899),(172,980486899010236394828512960580),(173,38385793088207380925267974),(174,8117342099539577962636),(175,117655328366678),(176,131956428636208),(177,454892702778335252),(178,572019281995948097),(179,216057591799814),(180,1002769818758124531896023425045),(181,61026586763311),(182,67103315912816914985099409),(184,981903479848280197),(185,2361467000100808409132),(186,59926940852244),(187,69822545502228),(188,277331515718223329419927584784),(189,38387490413872933992087596),(190,3320765255823652986886),(192,1040492),(194,6510305339),(196,1153045213423935648),(197,69825901289551),(202,8560118009300698333224),(208,36875742730930105991970822),(209,80273342496881),(210,14905541235786981580863),(211,218259904036963),(212,1013430876934627473),(213,8117414155483543027825),(216,8188207181),(217,15052975560844552798236),(220,69822948237338),(223,4538331438829303013404),(224,10773348923201055662084),(225,95118829854760),(226,34155954762184371162390548),(227,40135865663495),(228,3557064733),(229,391853303446970375),(231,3210062263487788654633),(235,279802256127927155684253409284),(239,8523653165),(240,9408852905716066951301),(241,222855504012178968679329153063),(242,127005338427432),(243,100616522227752),(244,127005875298344),(245,127004801294376),(246,3689587533012904771590),(247,1819524072674353205),(248,3173159765939943784452),(249,4169428084752600719433),(250,3800470679781305139209),(251,1035927981732978822),(252,1515561),(253,292768064330965033),(255,8855513638850856026253),(256,884787),(260,463918593932034070),(261,495452590168531017),(262,4685981954812607651913),(263,123314012683421475182051360),(264,9408924968812025708745),(265,8302025719655857029260),(266,77379554463065164028715141),(267,6789194543930004275240),(268,8560118009300832780328),(269,131957033336873),(270,8560118003803140194344),(271,2398360486598288793604),(272,1071984270165860407),(275,220455974060076),(276,4169324478868675223593),(277,29319919505393918195081248),(278,572019281995808830),(279,463926292795170823),(280,9372026980913873797318),(281,118757188837477),(282,102266259734690),(285,4685981962510329921594),(287,252570296601175567708568559656),(289,3726634156192642220052),(290,963832448436052009),(291,2271845296823007332880574973100036),(292,59380406329385),(293,8523358255),(294,33854018585813373099032620),(295,8855504629449289343124),(296,123708548292741),(298,11953999126449965547569),(300,7248191508),(302,7248511027),(303,123155771826209),(304,702623667833872412),(305,62126769381405),(306,118754034229289),(307,16949137695868661122944792735388860420),(308,314455812589526081664652034054),(309,56631627087879),(310,14942295080455551287312),(311,67077122334797),(312,53332421566486),(313,131957436235919),(318,8523620443),(320,62568405198181712555810952),(322,391857152945356807),(323,423386198628032519),(324,572013783967842332),(325,1144046262183510084),(326,62129185398829),(327,508963388110790697),(330,1144032511308595272),(333,33852284393686771089858576),(334,97318524297256),(335,132503030849576),(336,31133160660866022603563017),(337,97318390079528),(338,132503030833192),(340,132503030603816),(341,1148536666665009284),(342,36876406948845091201581102),(343,12282208403),(347,3542193746401039073308),(348,132506789404712),(349,1148544912465666193),(356,128108608430120),(357,571986292754423816),(360,1044962120432017448),(361,43985364615209),(362,283753167957860360),(363,1040435979876753543),(364,572024229798363183),(365,463924641380343855),(366,7969651039064260255785),(368,8560329661988497031294),(370,30528070408617470038523908),(371,55531511652393),(373,40135731445765),(374,11953940559863398596612),(375,56630687965263),(376,44130736737861005581033504),(386,1432213955031851062),(387,1787963140617969668),(389,1787969186388164626),(391,3689754181594427990020),(392,140200551743650),(393,572010484829118496),(394,67073766473773),(397,17531453764976303055118357),(401,261239018514399273),(408,77380661330765482903134408),(409,118760409899029),(425,98531217821736868141146180),(426,8043748802220925706402),(427,123710024220758),(430,4685909891718528172036),(431,1080963975791255606),(433,118207634505792),(435,1035945575865450695),(437,1035941177416278150),(438,50581092057133),(441,38386973832958183658029077),(443,29140346839060),(452,1842020079907446816),(453,8117540284860613075076),(454,4169401057654526517280),(456,508963389251969103),(457,62129185398804),(463,224306412503116),(466,140754602909879),(467,15053052131384536809549),(468,67625804152854),(470,508946893221715985),(471,4161200150),(472,255033179546553315131432206357),(483,4169324483266855952406),(487,7584129092),(495,4686022487208381456452),(498,7933005284632488460420),(499,572019280922140745),(507,9408771827179080302737),(508,40135731363845),(509,1148531717184946326),(515,441400596197974035),(520,1153061706769203362),(521,53331481591825),(527,314470925859565401035378360348),(537,8892375597402568597640),(544,569512871704852527901645709457),(551,1751949738842415122),(552,15053092665431323000910),(554,30240126607365),(555,30240126795781),(560,572024230469304367),(566,69826572509278),(567,4685981933919269093382),(568,9408879932265995182145),(584,441403896880578610),(586,1801492083522560018),(587,35737685041184),(590,549501282114150408),(595,72845344589573133771571336),(607,4685905389770248912958),(618,1787959289978093572),(622,40135731421201),(623,963856087936049173),(626,117656267923542),(629,131956228079773),(631,29140413915141),(636,572010484829044791),(646,14942326625993236824068),(647,140202162643145),(650,7248535643),(658,213861857525859),(663,40135395975204),(665,1837530776884404256),(675,53332622925904),(676,14899962013),(682,88859848194340626935234600),(691,69825498636335),(695,34155881069802362142638084),(696,62129789599789),(705,1148550411701723343),(716,2555860942179922658159066190561298),(717,38085258954455229361668140),(719,1085494517682479270),(720,1085495069048692902),(726,508962286787174420),(730,6174449693),(734,4169450593401734242312),(739,4362412049),(740,118209782267967),(741,3557064723),(742,224855966539780),(746,999917878961782916),(768,69825834000446),(769,4685981958111545188425),(777,508967237811183693),(779,213856219611140),(781,216055242866692),(782,218254266122244),(783,549700692219197857197966205078),(784,213858904293420),(785,222652312633348),(786,3318039),(787,224851335888900),(799,1044962120633344135),(801,3186967),(803,3252503),(804,3173083187703512612868),(805,3320765255823988736044),(806,3219739),(808,3318043),(812,3318049),(814,3219749),(815,3252517),(817,3350821),(819,3252519),(822,3350823),(823,216057927548972),(824,213861052039244),(825,217707194990636),(826,216060075294796),(827,222105241501740),(828,224854020571180),(831,167681563672652),(832,220458121805900),(838,884795),(841,3252549),(842,3318085),(845,3252551),(846,3318087),(848,222657145061452),(849,1787978535861379090),(850,217709342736460),(851,4362444817),(852,1837518131762454546),(855,3959857188),(856,100616454529047),(857,3318097),(858,224307217989731),(859,222108194734179),(860,14352134404479180718126),(861,3318109),(862,3542193746400837730332),(865,3318111),(868,4649043430118823370807),(869,80273342496868),(870,900800198816596040),(871,80273342496832),(872,1143994578694602878),(873,131951194325124),(874,963850593599782998),(879,819735405523927094),(882,1035908187637710950),(885,1008886589873487968),(887,657604719426961424),(889,486444288650321940),(908,1955562061586669551620),(918,59379735519302),(922,1955562061588078952454),(929,35738288840725),(940,15101255863),(945,3691421716),(951,1819524072808636460),(961,67077793497165),(964,1966243),(970,67627347927078),(974,9371959419221404950654),(976,14647138180724011745284),(980,6510092350),(991,30829748429675369062522886),(1000,2555860939762476901350322098241609),(1006,14647106647829904506884),(1009,463922444504809545),(1010,463924093772251215),(1011,8523595838),(1012,110621398472192531379150926),(1014,463909248217432086),(1015,463922444504735766),(1019,51682885394454),(1020,34088551882774),(1021,55528894382121),(1022,3557179421),(1023,60480052568134),(1024,3542202753600629358668),(1028,9445746396616225120416),(1029,311980537269035558754561916969),(1031,101167351906367),(1033,2875675),(1035,30240126828564),(1036,454903698095767557),(1037,62129185398825),(1038,38085332574790091650023473),(1039,972890232944042131),(1042,69825498669118),(1043,508960090381426753),(1044,1040445326731427912),(1045,8523620381),(1046,1004420927826411592),(1048,972890232944042132),(1051,69825834000439),(1052,33854018585810625662386222),(1053,31131979875570177766735876),(1054,3691421732),(1057,47832446869511),(1058,34088551882790),(1059,463926291520200745),(1060,454892702644117542),(1061,1040476),(1062,1080981565628784726),(1063,508960090381426720),(1064,572024229798355023),(1065,8188207149),(1067,10133700616),(1068,62128917299217),(1069,131954817998920),(1070,1040455223477985487),(1071,40136872591401),(1072,314473646348514927369418973228),(1074,29140413947945),(1075,508960089106333737),(1076,56628540219439),(1077,7248584772),(1082,10469777441),(1083,69825297104947),(1085,140203706245310),(1086,53327656263688),(1089,30240126844950),(1090,122060287959063),(1092,40134926139414),(1094,29139205685253),(1095,454903698095988777),(1097,62870636653085369849487502),(1099,6174449684),(1100,72845455256526777952116878),(1101,454903698095939622),(1102,1153045214363582624),(1103,140203706269883),(1104,1040423327438913576),(1105,8254824468),(1107,109410601533513),(1109,4649007398023202455628),(1110,4685905391419784806428),(1112,68010194893611054185111712),(1114,463926291318824992),(1115,40135395975206),(1117,495452589698629654),(1118,62127306489873),(1119,572024230469492830),(1120,56631426015279),(1121,122060220711095),(1123,508960090515800137),(1125,60480052568102),(1126,140203706269759),(1127,38387490413869084560539692),(1128,123709488234653),(1129,47831507435527),(1131,8523726942),(1134,8188207205),(1135,29139004432392),(1136,29319919442335276604948512),(1138,70126220757660545743331415),(1139,218257957208073),(1141,123709958054038),(1143,508946894630821896),(1144,67102135271651103778979985),(1145,3726584616046985289734),(1146,4685981960860659458085),(1148,508966136420106257),(1149,56631627399206),(1152,72846304040972138493051015),(1153,8523726910),(1154,140754602934335),(1156,508960089106317320),(1157,218256749289476),(1158,1837530776884428881),(1160,572009935274623004),(1161,62126769381408),(1163,47832917008403),(1164,4161200147),(1165,110621361578704934185582662),(1166,88514981232656),(1169,1148544913606688831),(1170,572019281996062790),(1173,391843407506776071),(1178,8523751525),(1180,990910678700294285),(1181,753723),(1182,69827176046639),(1183,109406776270856),(1184,33853465129440271045066768),(1185,33853243727977340482420752),(1186,127008492937417),(1188,122060220735638),(1189,140202162593975),(1190,319781964573900807),(1192,55530505183240),(1193,4021845122763840700453),(1194,122609975935040),(1195,56631425687559),(1197,59380540940324),(1198,463924644064911433),(1199,463924644199129120),(1200,62128782958640),(1201,572013783632502857),(1203,9408839381171007447110),(1204,15089900570890291265540),(1205,787368252881775604444546121774),(1206,53331481927712),(1207,69825297129531),(1208,6510092336),(1209,56631627014151),(1210,8523472967),(1211,43985364631593),(1212,572024229395554336),(1213,8188108845),(1214,69823350923296),(1215,4021845115616411033608),(1217,33853944789819433645621292),(1218,314470623664994976676645617668),(1219,53331213451281),(1220,6778396717),(1224,1148544913606688958),(1226,127008023060630),(1227,69826370822199),(1230,572024230267854903),(1231,33853944789827131569438764),(1233,1148550411701772454),(1234,1148550411634417830),(1235,1819489987478298665),(1237,4648863265240792809516),(1239,387349703685308436),(1240,972895730502393991),(1243,55530236723205),(1244,69824156344390),(1245,8523595823),(1246,1824027674583752780),(1247,1783495277937418316),(1248,140202162454711),(1249,62129185620016),(1250,53332622712861),(1252,69824827506767),(1255,12818587713),(1256,118761685901513),(1257,30225285519868054475153412),(1259,9445881515601102094542),(1263,436892599463739424),(1265,47833655017479),(1266,118478493705750165850341382),(1267,55531914502217),(1268,463926293332353097),(1269,140202699489376),(1270,463906499438460975),(1271,463924641380319239),(1272,255033179546539802133392408580),(1273,56631426162767),(1274,62870636581020078424784960),(1275,11953940563712092479558),(1276,77077913394053208803508400),(1278,1148550411231920273),(1279,1148538315999994054),(1282,753747),(1283,508960090515644448),(1285,508963389319012425),(1287,28413077566733106960474116),(1289,62127306473489),(1290,53332421566496),(1291,47834259308599),(1292,1044962121640239311),(1293,990910678767476869),(1295,436896997912944662),(1297,1148545463832142025),(1298,1153061708514517214),(1302,3691421725),(1303,14647165178680061501444),(1307,122060287959175),(1316,9445746397716005183648),(1318,28715308972093318854197292),(1321,8302025743848468717728),(1325,571992890495352854),(1328,72845344589573134576918664),(1331,69521425955105635424600198),(1332,1148550411634614455),(1334,140200014823574),(1336,69822679785517),(1337,31131795439656287464644612),(1338,391858250309730311),(1340,9408663718793965224006),(1342,14462814842529937571886),(1344,8301958157414907936913),(1346,1837528577726980174),(1348,88859848212345678522023942),(1349,549501282114150470),(1352,4685981950963377193006),(1355,391858251249369095),(1356,123616428434603792144596998),(1359,3320801288470640820242),(1360,633902376145341804362129260566),(1361,69826371133527),(1362,8188059739),(1363,140202833797270),(1364,778331),(1365,1148541614534877319),(1366,423386198426525717),(1369,8191210153272293859463),(1370,9445818456959310438560),(1371,8523489359),(1372,7637744768020833730696),(1373,118207633948726),(1374,55529028624425),(1376,454892702778163205),(1377,56627600588807),(1381,56630687899667),(1382,495452590436966473),(1384,47832446959624),(1388,6308945939),(1389,4649011904371877331020),(1390,463918595878494230),(1393,56629546967087),(1397,53332421533776),(1398,62127776063527),(1400,69826371084375),(1401,70125999545369695016329352),(1402,38386900045993434027507756),(1406,30829305680793252013326340),(1410,21762140573662811898560516),(1411,3689740663647176556573),(1412,17531416839961858464342022),(1413,508967237542551600),(1415,3320765255821304053764),(1417,60480052158502),(1419,572013781216305199),(1422,3542193739803633352731),(1424,572004986935435337),(1425,55528894382125),(1426,454892702509727750),(1427,1783478785128718412),(1429,53881573171255),(1431,47832917008437),(1432,9445881507353825190033),(1434,69825498636350),(1435,8486502191785355886792),(1436,454892702644117512),(1437,140754602909886),(1439,127008492937351),(1440,69826572509246),(1441,29017540449518823783596048),(1443,4169455102501000265774),(1445,252556090025577527100190015492),(1446,62129655373895),(1447,463918595744276548),(1450,8523710556),(1451,29140078370836),(1452,62129789771824),(1456,15089675365617135403014),(1458,7305658333200229924999),(1459,1783487578738401321),(1460,140754602934455),(1461,123314603001751481291939888),(1464,71334740861516989099909253),(1467,110621398517234025747955790),(1468,1819489987813892140),(1469,8523210791),(1470,237713202851774116047855476780),(1473,572019281593229374),(1475,391858251249393671),(1476,14905478150204336472081),(1478,508946894765039623),(1481,67102135271651103980306574),(1484,2210953498543565441169770309369862),(1485,247607655189279776114624053254),(1492,17593662578695),(1495,79171347284001),(1496,118478530806414892184436742),(1500,508942495712141344),(1503,572024230469156911),(1504,391858252457476103),(1506,222109872562241),(1509,572024230469533743),(1513,47832447057940),(1514,29319956398883712532529156),(1518,279805279438555332391464910852),(1519,62129655373872),(1526,4685981958111746515017),(1529,2048746225472978488259036617703428),(1530,463924642386616327),(1535,40134791921671),(1536,31133160660864922755940356),(1540,1842020077893984265),(1541,824253300950188182),(1542,29138400387077),(1543,53331213467665),(1544,8781695141206782714022),(1545,218256615055366),(1550,1148540514217820232),(1552,47831507533831),(1554,140202162446502),(1555,391853303446970388),(1556,40134322061329),(1557,40136536653841),(1562,3689614556259667820550),(1563,40134926139412),(1565,8191322686632289968160),(1568,1040442027123286151),(1569,121509860581509),(1570,8117414157133615865989),(1572,727939572700690847966047551493),(1576,62127776047141),(1578,824249995636416541),(1581,114912388489348),(1582,454917441991213061),(1583,3959857172),(1586,40136536670225),(1587,423386197420032007),(1588,123705863176220),(1590,360328106927726613),(1593,1819524072808456224),(1597,69825095983126),(1598,571987392802971689),(1600,7674566190327542120583),(1603,29139809861637),(1604,463901001746030614),(1610,85772041625732),(1614,463926293466570784),(1616,8855446076609906933957),(1617,1819516376227176480),(1618,508963389520404559),(1619,55530907672617),(1623,158880638222340),(1627,572019281995980887),(1630,224853684822022),(1634,29139205783557),(1635,463918595274473513),(1637,178676478173188),(1638,56629077106735),(1639,127006345191559),(1640,56631157776391),(1642,60480052453383),(1645,69825297080375),(1648,123709958054086),(1651,1013430327178821792),(1656,8191322686632289894408),(1659,17114554525),(1661,34156176033039613593534470),(1663,1783476034336047136),(1665,1837521980522872908),(1674,51133398310982),(1676,4021822604766240948252),(1679,972858890151043109),(1680,463914747386470468),(1682,495452588758982663),(1685,69826371051599),(1686,7583834129),(1687,44131105681782115962200084)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2508842 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbc4366848305b9 0xb8615c82e085bb 0x81c10189890535 0xa6e17086d2840f) (w 0x3c407484ab161d 0x9ac4af8c5d164a 0xf414d86e50a46 0x1b2c19287a904a6)) (q (w 0x1b3c0c982dd00b2 0xd4307833085bb 0x1d6436f42e18902 0x116c072876305e3) (w 0xb84368884b0946 0x1bac240803b0da6 0x20dc178430985ba 0x14e436582650536))) (q (q (w 0xb7437584810612 0x3b4251889685bb 0xec07b801908b6 0xb7616e86ce81ef) (w 0x2ad42218d2f0d99 0x116c07286d30a42 0x334443042f18076 0x272457a8983164a)) (q (w 0xbc430786d10496 0xf042f082b30336 0xb04162823d0bde 0x116c072889704b2) (w 0x68c36780f7097a 0xb7436a803b0da6 0x92c12189828077 0x1bbc15989fd0da2)))) (q (q (q (w 0xb04162823d0782 0x68c44b82591856 0x1b3c16e86d50da6 0x3de01d84870d9a) (w 0x6044bd83c10175 0x1b442f2884b0496 0x147426186cb09d2 0x1b3c24386cd0346)) (q (w 0x2ee01d82dd0daa 0x91c346897f0d5d 0x63c35385c70d96 0xffc22186ef00f2) (w 0x121c36686d30346 0x1b3c07b80e901de 0xee01d82dd0daa 0xa263b782890c01))) (q (q (w 0x5a4144897b0d95 0x179442581810782 0xec05d860f0da2 0x3b400c86cf0336) (w 0x1b5427d86d301ee 0x16d400c403b85ba 0x6601d84a3097a 0xafc47985e114e9)) (q (w 0x2ee0bb81728077 0x33fa07bcc2102b5 0x188c30e89a70292 0x321c36e873501d2) (w 0x53a0adc3891842 0x19f467f82990956 0x3a40b3861d0c4e 0x64c01e8b2501de))))) (q (q (q (q (w 0x1b920a7c7a904a6 0x1b2c0a7826b0536 0x1ea424b825302b6 0x1b3c0c98059064a) (w 0x1b5400c86eb0346 0x68e007801985ba 0x142c1ec8aa901e1 0x22d430e8cfe8513)) (q (w 0x25a4374429b84d6 0xd143e8891b0896 0x2a438242dd9596 0xfe457e40a98e42) (w 0xb0a178c04d068a 0xc2607781290042 0xc360f482b90035 0x21406743278552))) (q (q (w 0x2d2a194c0970546 0x3314021432f94ea 0xcc60c3804381da 0x192a19ec2a9094d) (w 0x12ac26684fd08c2 0x16443ff43698bca 0xa9414f823486e3 0x1a5c20189f6853f)) (q (w 0x1ac47386270d4a 0x14ec441437980ea 0xe0e2ee8103142e 0x11ba017c02f0119) (w 0x600080ef0e6a 0xb04046c0270381 0x197433782b30d5e 0xe260708792870b)))) (q (q (q (w 0xad453980491695 0x6dc0b188190252 0x4a20b1c89b00f6 0x286a1d0c0470096) (w 0x12e407143a39886 0x38e28783a313fe 0xeae3e283cf0f95 0x1d8c1d9c0e50465)) (q (w 0x6540fb821c876b 0x87613287c483ef 0x245c4f6823f1735 0xac40fd8125063e) (w 0x96c424423f85f2 0x205a1e4c27b16b2 0x29f2014c02b0052 0x2d841cf43cb8cde))) (q (q (w 0xf365a385730d5e 0xf4606a859b0b71 0x2df21ebc6930669 0x103435e43d99516) (w 0x39e17e80e687bb 0x1600280e90e31 0x293217ecacb11cd 0x17fc3ff88d71182)) (q (w 0xf862f28523119e 0xfae2bc81bb0a61 0x11fa1f7c4cb19a1 0x7942d0436b86d6) (w 0x2aac53343f18572 0xbbc16e43f589c2 0x7d44f389b706fe 0x1c8a0fac523068a)))))) (q (q (q (q (q (w 0x340d14405945a 0x62006c0170026 0x4e00a800b0022 0x178422584ef141d) (w 0x139c00640178fc6 0x12d40484409913a 0x106e243851f0a36 0x9dc06681ff0189)) (q (w 0x3162c282730b7e 0xd8a0ffc4f516d1 0x197c36c441d810a 0x123c24844258382) (w 0x23844f4864a884f 0x25b401e82f5017a 0xac44f68321092e 0x10c63b1883d004e))) (q (q (w 0x19f433a8c9d0709 0x125c01e82530532 0x10de0c987a9064a 0x2de405e850d0275) (w 0x20f424b832105ea 0x52e212814a888f 0x183c0a08b3b0019 0x1096056800c8283)) (q (w 0x5400580110345 0x4612d8b088017 0x23ba00ac1dd0fd9 0x1154484407180e2) (w 0xe4150444d8052 0x10541c88b4f06fe 0x66438342a1868a 0xa8c0e6821688a7)))) (q (q (q (w 0x4c1798311108a 0x37e06f81268027 0x85e62f898304b1 0x17a422ac14b0d5d) (w 0x104c10b80ef1356 0x94c1c2867d0532 0x64c24b89710642 0x11ce2bb85f688b3)) (q (w 0x26aa23cc5b319a9 0x11ee62f82c1199a 0x4b223ec67b0531 0x2892242c1271812) (w 0x1532245c60f09c2 0x10545ee448f83d2 0xa8c0674491889a 0x2d92067c1990136))) (q (q (w 0xd940f5807f0226 0xa06151828083d7 0xd960e386231945 0x1abc62f856d0119) (w 0x9fc33186790d1a 0x64c4b88533092e 0x124e1a38b8c811b 0x127e4b68b27140d)) (q (w 0x1a342ec8b870f7d 0x15b414688dd020e 0x41e15882bf017a 0xc64055829d04e9) (w 0x1b2055c5a703ca 0x2214644406d8692 0x7f60fe881683cb 0xab20ffc61503fd))))) (q (q (q (q (w 0x9d61e4856d169a 0x2bb40f184c50a8d 0x101c30b41e3882a 0xcd434786210a4a) (w 0x22dc101827b036a 0x35403d81e31136 0x78e1a38345082a 0x1a3414ec5bd07a1)) (q (w 0x5141a281e30ae6 0x105403d886705a6 0xc6626a867285a7 0xf2617c82f50645) (w 0xea0adc27902b5 0x125c0ad403b836e 0x5a0adc19312e2 0x11fa1e8c07b028a))) (q (q (w 0xdd619f837510ae 0x224a058c0790161 0x2b41f683110546 0x1e244eb86090c0a) (w 0x1fc04286d287db 0x130c48287a8880f 0x12860c98615140e 0x1e143ec81930861)) (q (w 0x2412218c00f0942 0x10c43d485f9105a 0x125c00244318c2a 0x1f2c22b8bb9088e) (w 0x3c218877d0f8e 0x3bc05e87f88863 0x1d8c41e88dd0236 0xfb408c40bd90a6)))) (q (q (q (w 0x13d4218818304be 0x4c30543ed8c2a 0x247441e80c5035a 0x1dd430a82df145a) (w 0x33c403c86fb00c6 0x1e5c20a8a070986 0x3c1f6878b0f1e 0x31420e817e8027)) (q (w 0x1e5c20a860b04e6 0xeba062c78f0f16 0xa8c220847f01f2 0x1bec06282f30622) (w 0x60c0c8887512aa 0xfb43c787750026 0x4e3c485f90c2a 0x143c30a84f513ad))) (q (q (w 0x62009c1ff0026 0x1fc0428157026a 0xaa453084c1013a 0x271425782888033) (w 0x8c00280b0818b 0x1620089df19e2 0x1a342968987086d 0x26ac22c896d0d5e)) (q (w 0x94c24b87810ef2 0x8e0c983250f52 0x111c31181c70f61 0x1d8c22b8b7901d2) (w 0x64c3d484970046 0x1832011c5af0bf2 0x1fe400682f30b46 0x60c08c811b0032))))))) (q (q (q (q (q (q (w 0x3a40778cf7088e 0x28b43b1871f01ca 0x4c01187c70efa 0x23343fc4023801e) (w 0x128c2da8714826b 0x1dd41af81a9020a 0xfcc55380f9026a 0x12041fa8ce107d2)) (q (w 0x3c00987590026 0x1df40a68714820b 0x41401a801282af 0x1c5402187748027) (w 0x3160c680c4820b 0x63600984710ee9 0x246442281250921 0x6a629c8923024b))) (q (q (w 0x25b417a80050c95 0x1ea41298239007a 0x1e5c0b08193107a 0x1e2a139c0130352) (w 0x634139828988e2 0x1fe20c6c013128a 0x248c139c3210236 0x6343c7877d0ec6)) (q (w 0x2dc1bf418d8026 0xf8c5a6867d140e 0x16e40b5859b0cde 0x10542b689c30d1a) (w 0x11fc07c8134816f 0x41209ac5a506c2 0x784082c715030e 0x38463286f90556)))) (q (q (q (w 0x2c2408aa701f2 0x63400989450ef2 0x316c0f0844881c3 0x12f422d85190786) (w 0x634240885d128a 0xed439040138026 0x66c00941e18e4e 0x28b43b180e503c2)) (q (w 0x4e070818d0902 0x239c1be40e183fe 0x4c3ac80e0831b 0x8c3c74013801e) (w 0x247404e833c81c3 0x303c0f0c7170df6 0x3423f833f00a6 0x33dc00980c90226))) (q (q (w 0xf5400640538e2e 0x18c03c88ab03c2 0x142c6788509094a 0x782064c96d08ba) (w 0xdac0068363010a 0xc441fd41138df6 0x2b4016889306c6 0x1bec48e82a90226)) (q (w 0x1c5c3c583ff082e 0x229c066402d8016 0x10bc2d180ad07fa 0x64437d81130552) (w 0x14c01680c90306 0x1e2c0a6871719ee 0x4c07085f90046 0xf9440f83548047))))) (q (q (q (q (w 0x143c24183a301c6 0x170c306402d8016 0x7dc0e184110622 0xf9419c80890732) (w 0x28dc23a810d05be 0x8c03084831292 0x11f2011c00b0026 0x1445586710082)) (q (w 0x25c401e896d04a6 0x1de43ba81930f52 0x4c2d785f908ba 0x33c417c80b0800b) (w 0x64c3d4897101d2 0x10600985af0ec6 0x10ec0208baf0191 0x342be85cf07fe))) (q (q (w 0x8dc44f829f0bf2 0x106005814d0026 0x33dc43d89cf0e2d 0x14c020828880a7) (w 0xae40028135029a 0x227c11a8237128a 0x8c00983f10b3a 0x242c44140058016)) (q (w 0xbd40e686730083 0x9c139821905f2 0x1e3c41e8763035a 0x8d411b80050efa) (w 0xfc444f82df053e 0x4c011859d0572 0x1a32002c00f0016 0x114a011c223133e)))) (q (q (q (w 0x29e43d88723130e 0x9c0a585290a5a 0x1abc62f85e90d1a 0xc8412984971356) (w 0xb1c2fc80c5064a 0x303c3c540538306 0x16bc029814d123a 0x7c0bf833f0026)) (q (w 0x14e08a83171186 0x29e44d5852308a9 0x26bc077849712ce 0x1eb43c780d30642) (w 0x5fc0c180530f8e 0x454461833f003e 0x4c2d785f9062e 0x252c22e8005058e))) (q (q (w 0x7a46124053800a 0x16007800500a6 0x4c002848b05c1 0x4e0c98912800b) (w 0x14e0ab81e50809 0x7ea062cabd0f21 0xb941eb40c98792 0x3a4200885f0d4a)) (q (w 0x30ec1ba896d007a 0x64c4448c37190e 0x3143ba403d800a 0x1e2a01ec005007a) (w 0xf43bc80c58192 0x14c002403d800a 0x120c4a28475005a 0x7e44e0402d807a)))))) (q (q (q (q (q (w 0xb60168005007b 0x1df2029c4411185 0x143c780c9007a 0xf2a016c00f005a) (w 0x984393403d878e 0x116c28f84bd0c1e 0x60c07280ed07fe 0xcac095812912ee)) (q (w 0x1204002885f00f6 0x338419f8aa701f2 0x3a070c00f005a 0x140708779018a) (w 0xb43ac802d006a 0xae44fc400589ea 0xe2c0918c94805b 0xe3c02d8089078a))) (q (q (w 0x120c1ad8995072a 0x33202dc00b066e 0x3160cc8a61084a 0x2984062842f0019) (w 0x161c09240cd8552 0x17f2070c99705fe 0x13cc5c940e39146 0x45421780ad1132)) (q (w 0x260a086c00b0332 0x2c2a089c8650ff6 0xf7a091c58f04f6 0x6d44cf8695066a) (w 0x52435787fb0db6 0x179411182b30d1a 0x42209ac4a50956 0x664066414b92ae)))) (q (q (q (w 0x1fc0f38b64819b 0x13b4029816c83c3 0x32029c00b0332 0x101a0f2c42d0872) (w 0xa8c0678441021e 0x68a087c00b02da 0x13c006407f80fe 0xce0cd80330c1e)) (q (w 0x7de1a1834902f9 0xb0a0fdc02b0669 0x7fe19a81fb01de 0x3d400488b108e9) (w 0x262408519006a 0x32130c34309a5 0x68a144c4c10972 0xabc4d889d10746))) (q (q (w 0xf0c00442ab8906 0x230a004c45b18b6 0x2c11a401f803e 0xb86005861e846b) (w 0x23c2188c00b1815 0x2c0b643398016 0xcf600585d482db 0x5b2005c00b053d)) (q (w 0x30c006429f89c6 0x7e00f817e86ab 0x7a0bfc4011a41 0x35c102401f822a) (w 0x1d643c240d783a6 0xd6e25d800c83a7 0x2bca1afc3bf0c95 0xce21b0c32b0116))))) (q (q (q (q (w 0xd8e2768053054e 0x6321b5cc650e19 0x1ff40e482b503f6 0xdd625886a50d26) (w 0xe2e076807b0251 0xe2c2e681b50391 0xe2e25484b1073e 0xe3e1de83b90701)) (q (w 0x34aa1cac1690d6d 0x317c18143998b1a 0x1f9c50780ef0ec6 0xc0e34086871376) (w 0x5ca1d1c4630251 0xebe26787e71376 0x3a465e88e70509 0x287c5938bd3073e))) (q (q (w 0xa16081841509fe 0xc2e27f830b164d 0xa1c65e8a1f073d 0xdfa1dac1030ec6) (w 0x11c09543b985fa 0x9061208892808f 0x27c2048c09102a5 0x6445d4415382aa)) (q (w 0x12f467b8032877b 0xc5c02781408067 0x7a4188404f8c1e 0xc460f489a48283) (w 0x2ae401f833b0889 0xa8c19480970386 0x25e2d28c10807f 0x1e42027c4e9009d)))) (q (q (q (w 0x10a400642a38a46 0xc241388c008653 0x2b64158810309f2 0x20c0d1433b8996) (w 0x4440d140838112 0x44606782128113 0x30021dfcce70019 0xf1625584ff15b2)) (q (w 0x1cd203fc08500fd 0x96c2a143c78496 0x29c418089d284b7 0x1f543e280e1024a) (w 0x20f416080270fa6 0x1a8c0ac40e18562 0x12ac25289530a5a 0xac442581810bca))) (q (q (w 0x2dc3f04159907a 0x20f40dd8159016f 0xc0615882c101d2 0x9c180835d016d) (w 0x3840dd82b10582 0x24d43e640b7907a 0x2de07080b70f96 0x102070c3730ec5)) (q (w 0x71c020c6730f7e 0x8e412982f50603 0x115c192883d0642 0xb021b9c19306bb) (w 0x20dc3e643c98e86 0x193a05bc0b706e6 0x131c3fc81311216 0x17b466d82ff05d2)))))))) (q (q (q (q (q (q (q (w 0x3a4076883d004e 0x27c21ebc2b10582 0x9c07483d714e2 0xac4065883d0582) (w 0xf964dc89bc87bf 0x12940fb80ff0029 0x1a3449d857319f6 0xb04074844d13e2)) (q (w 0x21a458540158562 0x314400a40ff82d6 0x1f8407f8415107a 0x8f447a401587be) (w 0xb0401380e913e2 0x284a07fc2b1107a 0x65c3c1856d03fe 0x37c51685e50302))) (q (q (w 0x19dc32c86730d26 0xac40658587132e 0xac406586731826 0x8f62c389971a4a) (w 0x161c065899701fd 0xac400a87cb0f9a 0xe840844015816e 0x239c265812906fe)) (q (w 0x105416082b510ee 0xa5c5b540b78c8e 0x239c05289090322 0x2e0c35080b701d2) (w 0x18840b9867b104a 0x2de33986770cf2 0x14b406382970b81 0x19f420a83530c92)))) (q (q (q (w 0x9c0f6861b0d32 0x3fe16080e9057e 0x14942f18aeb089d 0x19fa1a9c1c10cb6) (w 0x17042f1829715d6 0x31c196852d0a56 0x1ac484837f0096 0x9c074835301fe)) (q (w 0x17b415982bf0582 0x17f2063c415016e 0xc0a07fc58d099a 0x132c10685470956) (w 0x2dc2f680ff018e 0x184c1cf40c7882a 0xafc013862703da 0x1182013c2c101d2))) (q (q (w 0x31e20a80c70bca 0x314415f85db10a5 0x543cb8415018e 0x2fc01f40c780b2) (w 0x6640b684070346 0x1f0c3868b3f055e 0x1ca4261808d1a5a 0x1e640c98c55140e)) (q (w 0x1f843ed878703d2 0xfe00a836f018e 0x31e1a4806b06fd 0x22fc42884c7004d) (w 0x34405b85ed0566 0x105406385870ae2 0x952013c0590f2e 0x32f40fb868d0d2e))))) (q (q (q (q (w 0x2e44d782531356 0x125c3d4808d064a 0x64c4138a07091a 0x1f8420a80c70f32) (w 0x5600a803f004e 0x1f34013c9350f89 0x5600a803f8f96 0x48c05bc3d70645)) (q (w 0x116c66780be8173 0x9d4000830e841b 0x231c3f384a502e6 0x105406a81231212) (w 0x25d42f2807b093a 0x230c3c6400190ce 0x127400081e30986 0x242405c87750bca))) (q (q (w 0x54433833f00f6 0x31f405b40018f32 0x600087968173 0xc9414880590fc1) (w 0x600a80010326 0x1740b9827b05a9 0x60462f82630952 0x3b440d8a2d0b6a)) (q (w 0x1ec2f2849d10a6 0x3a417287c4802b 0x1766438c370256 0x48e45b80490e69) (w 0x78e13d82d5177d 0x7dc35e8ab712ed 0x179461b85f5091a 0x6000803e84ab)))) (q (q (q (w 0x143de81a90ef5 0xa1201fca070986 0x213c2528a0712da 0x401f808d0eea) (w 0x6a6002878c807f 0xdb401e42638326 0x105415881250206 0x13fc3ba893b0326)) (q (w 0xfc13181930bf2 0x12ac1da403d8002 0xf43ba88c7094a 0xfc0c9800104c6) (w 0x5c40508a6c807b 0x22ac0f48cf707aa 0x142fc87bd0e3a 0x2344c88792807f))) (q (q (w 0x142448317007e 0xf40a6836f0002 0x129450384c312da 0x333c0d1403f909e) (w 0x33dc4c884f702e2 0xc5c3c98717055e 0xdbc00080050912 0xfc0c9803d029a)) (q (w 0x2ffc1d48138807b 0x95c57e82f1050e 0x2cbc16780ef01d2 0xfe15887630206) (w 0x125c22c89e3029d 0x1f042fc879702c2 0x1e5a092c001000a 0xfc09281398326)))))) (q (q (q (q (q (w 0x4002803d0f82 0x317c199893a807b 0x10541148322807f 0x494169877a824b) (w 0xb1c16987ba82c3 0xcac132803f02c2 0x1424485f91212 0xf41b7807b0002)) (q (w 0x8ac0748bd482c3 0x321c61b896d1842 0xd1c0da8a988453 0x12941bf8a0f073e) (w 0x51427f85030956 0x8a20a2c22900f6 0xf40b087c10272 0x7b201ec001000a))) (q (q (w 0x282c2b887ff0bbe 0x129445583430b12 0x31c4b68a07109e 0xf2c1834161882a) (w 0xac449d836d0ce6 0x5840c9878c836b 0x47c1d441618f82 0x131417e82a1093e)) (q (w 0xd1420a81f306fe 0xbf444682ec823f 0x285435287d10d26 0x47c1a2896d010e) (w 0x17e40b0811f0272 0x47e01e8001000a 0xe001810907f1 0xe6c25584d7118d)))) (q (q (q (w 0x1b1c34b8003066a 0x49433786790c8a 0xa3c1a1832b007e 0x354132806d1212) (w 0x1ec3e0841510ce 0x102c28083d080db 0x1b41a2822912ee 0x12242fc803d023e)) (q (w 0xf61b78001000a 0x40c0e3816713c9 0x3282036c2b10ec6 0xfc11a80cf0502) (w 0xabc0cc840705c6 0x94c38189ab0156 0x125c69683210e3e 0x1df43c78043064a))) (q (q (w 0x1ee42fc836f00da 0xfe3e387cb000a 0x100c206844b15b5 0xbc41bf8a1708d6) (w 0x3a4090888304ae 0x10e3b18103165e 0x8340d183c31901 0x27ac1448171013a)) (q (w 0xc5c203899109ee 0x97c08c8cf7055e 0x60c021877d0f1e 0xdbc24485f9007e) (w 0x400287b90f96 0x65a01fc03d0f8e 0x72c27780e9195e 0x10e1588a2d184e))))) (q (q (q (q (w 0x3561a0840312ed 0xfa084c38b0b69 0x141b78489043a 0xe7a01fc03d0002) (w 0xea4505844b1516 0x2f4c1c18a17197a 0x47e1a281c70206 0xacc346847919f5)) (q (w 0x125c06983211356 0x17e408f878f064a 0x143dc83451596 0x214c1ec40d38f96) (w 0x1fbc1d48a0b0896 0x40c5978383142e 0x2a843f7411f868a 0x7840d14125868a))) (q (q (w 0x3e41fb836702e2 0x33dc1578317024a 0x60c3c7825f0c2a 0x14e41b7848901a6) (w 0x1df41a288bd0e06 0x143dc803f023e 0xfe01e87cb0002 0x34e2da84a906e9)) (q (w 0x122401e821d007d 0x61b78001000a 0x26ba01ecc81017d 0x1d6438a403f81da) (w 0x66c25e8808823f 0xd74240803f023e 0x65a092c3890c22 0x10432c802900e2)))) (q (q (q (w 0x28b462f80370cee 0xa62f2806514e2 0x7bc0268b8d04d9 0x46c44182cd15fa) (w 0x19401480ef01d2 0xa651682b10bca 0x235c49e89611001 0x12a425f823b02e6)) (q (w 0x6042da8c5f0ae6 0xcf201bc5e501da 0x1c3439484e3042a 0x212c251880880e3) (w 0x61c0c7861100e2 0x4940c184810712 0x1c427287c280e3 0xa641b802880e3))) (q (q (w 0xc62038c0710001 0x754134412598be 0x46c44182cd107a 0xac4277812501d2) (w 0xcfc50c82308273 0xcac42f821b0f9e 0x3942fa84a308b6 0x58603d836f0252)) (q (w 0x58407c835711d5 0x424082650bca 0x120413287d500e2 0x109a0b0c00100e2) (w 0x1342598203057a 0x69c30e86bb05da 0x1ec33986770d26 0x127442985f501d2))))))) (q (q (q (q (q (q (w 0xa44091417180f6 0x4a433b8659032e 0x912091c07b18be 0x982038c07102c2) (w 0xbec4ce822d0bd6 0x29c2a041618b0e 0x177c16040a78a7e 0x1b0c0718161014e)) (q (w 0x38e2c380d90cee 0x188c1a4892505d9 0x38c07780e90242 0x161c06c86770d2a) (w 0x5863ce88d081c7 0x7dc55b837906fd 0x17943c1846d1002 0x3a42c381810ada))) (q (q (w 0x756324812a834f 0x26bc0f0caa9034d 0xc0e041f388da 0x194c32e86430007) (w 0xd240cb82c30caa 0x230457184190bbe 0x8f40b9803701a2 0x15b42f288531682)) (q (w 0xde62f81f30302 0x179442980e701c5 0x78401b40e383e6 0x58201bc46d01c6) (w 0x1f0c614870d0186 0x22071c03f0e52 0x39424088d1097a 0x138c394819b01c6)))) (q (q (q (w 0x263e1836f007e 0x12f422d832b0515 0x39407687290902 0x13ec01b8008807f) (w 0x11dc1ff893e8013 0x38e271848111a2 0x1e1c08780c303c9 0x63c3b187290e1a)) (q (w 0xdbc2718799030e 0x240c18539007e 0x427d80370f86 0x7642a2400980e2) (w 0x63c0b940378692 0x69a061cc5f0246 0x1e0c12a80c3154a 0x542c3885303c6))) (q (q (w 0x2d0423680c10bca 0x2d5c0e2401580f6 0x2400a87c3007e 0x1c429c800109f6) (w 0x140af82588013 0x3bc1b240158012 0xf742e0403f81d2 0xc742f385ef17be)) (q (w 0xbe40eb803f017a 0x3bc1588273107a 0x254050403f81da 0x101c067833902ba) (w 0x79401f877b055e 0x13ec3c68d2d0e02 0x66c07284e9000a 0x137c1228cf7097a))))) (q (q (q (q (w 0x40048005002a 0x9fc2d980a68013 0x15d42ef847b063e 0x312430e40158582) (w 0x239c1d1403f8cce 0x1af4352830306ea 0x24d41608573056a 0xebc1f3884b0302)) (q (w 0x1e6462f84fb02ee 0x16c41c040718ec6 0x7ec2598af111ce 0x92c34a86bb0ce6) (w 0x15cc2b68575178a 0x15b415a8b070faa 0x96444b82c1058a 0x1c662f84fb00e2))) (q (q (w 0x2d9c0cb83ad116d 0x195c06a81090ce6 0x22dc12b831e8143 0xfc3398b670142) (w 0x309c469812901fa 0x1ec050cc3716ae 0x1c662f84fb00e2 0x282c3018adb0fc5)) (q (w 0x15cc68a85df0bc2 0xd1412c88970582 0x2400084fb00e2 0x11a465382ec80e3) (w 0x1a4c01f8101068e 0x2f603d80e901de 0xdf2014c02900d9 0x1b618786a50fba)))) (q (q (q (w 0x31ec1d7810108dd 0x1b2061c5e510a6 0x15cc5e54109893a 0x239c23786a50ce6) (w 0x43e2f2885300d6 0x43c24e841f0211 0xf9c2f280290186 0xacc35b84268053)) (q (w 0x17d4084817102d2 0xf9c07480ed01de 0x179403d849d03c6 0x15bc28a82ac821f) (w 0x1274087856d05ca 0x3bc014807b03c6 0xf9c2f280e901da 0x6c40b4884a8053))) (q (q (w 0xa62f28029178a 0x1af41a0840306fd 0x15cc14e410f92a2 0x42403685e9081a) (w 0x1afa091c0d500f6 0x179c259810f11ce 0x15b446e832d0bee 0xa43ea810f879e)) (q (w 0x3a4076800109f6 0x422014c00900e2 0x2fb44b189b906f2 0x1f541a285e507ce) (w 0x17dc39686bc8213 0x148c2b68ca513ce 0x332c176415f868a 0xa40af810882c3)))))) (q (q (q (q (q (w 0x1c407780ed01d2 0xa6004800109f6 0x1e42038c56d0efd 0x176c46e8721160e) (w 0x30ac38241098582 0x1f3a0afc3930f22 0x9620c3c2590ada 0x2fc109407180e2)) (q (w 0x101c0f28ccf019e 0x2a467b831700a2 0x69e05984bd0286 0x13a418b8ab30355) (w 0x69a0cfc19f097a 0x57c0c380710726 0x2400087630212 0x34b438b40718052))) (q (q (w 0x2e2447c415f8de2 0x15b414686230d1a 0x61e37d87910926 0x61c696810f0e09) (w 0x43c390418789f6 0x101c0f281108357 0x43c0548cf700a2 0x61c05981ab097a)) (q (w 0x39407780ed01d2 0xa400084fb00e2 0x317c05040518012 0x173435a407180f6) (w 0x112c55484670bc6 0x2ce415e81230bce 0x3a4077807b0a5e 0x40c021812a8143)))) (q (q (q (w 0x1a14182404380f6 0xacc58e80bd05d2 0xe6c2f381710bea 0x3a407780d50246) (w 0xa4c02180ed04f6 0x206c03880a10522 0x17e400084fb00a2 0x1dd2014c0090052)) (q (w 0x282c35e4043820a 0xb042b98d150bbe 0x1461a28259112e 0x28142c48a8b0d79) (w 0x2b7445d83a91552 0x582038c3450fde 0x3bc03880a1823a 0x34a028c10f00a2))) (q (q (w 0x9642ef856d1416 0x1441a280ed0ffa 0x427d83451596 0x74a004c0290012) (w 0x1f840008797106e 0x4e2014c009000a 0x934481405198fa 0xdea038c1730fce)) (q (w 0x2a601c8197081e 0x3e42598aa90fed 0x1f840038a6d0d82 0x90c296824b1782) (w 0xad40f487d31032 0xb143c283c10bc2 0x1d8c44b82590582 0xdf2003c3310fb2))))) (q (q (q (q (w 0x1ac2f987d30a5a 0x8fc1788afd0752 0x3bc081883d1106 0x1f043cb800701d2) (w 0x427d80090052 0x1dbc2bc87d28167 0x212c0c083c102d2 0x1f043cb84fb0c02)) (q (w 0x254c22584b2817b 0x1abc346893b0d8a 0x91c4a885cd0566 0xcc40c7807918ca) (w 0x22604a808881a7 0x794067815d05c2 0x13a40cd80ab080e 0x1c2c35380d28157))) (q (q (w 0x1f4c1578cf70156 0x2cc3c280bd0fc2 0x1c07280ef01d2 0x1e5c1988727097a) (w 0x1f0400087d909f6 0x522003c0090052 0x73c65e893b0dba 0x1a92059cc270396)) (q (w 0x26ec26884631372 0x68205ec673075e 0x14bc10282bd03a2 0x1ec4dd893d09a2) (w 0x1b6a06ac5e501d2 0x1a340a483c102d2 0x2cc2fa8071020b 0x1ec16580d50bca)))) (q (q (q (w 0x3f401f86d881ab 0x4a40b183c10af6 0x234c44b8b5704b2 0x5a2087c0b300f6) (w 0xb2c0c0876f0782 0x902088c6011096 0x2540068213015a 0xb5c0d18099188a)) (q (w 0x1f8467b831703ca 0x43c072824f0222 0x66c15784bd0e16 0x7e419887270b8e) (w 0x1ec05987850f2e 0x1f6401487c1000e 0x1e004800109f6 0x128c271819b1491))) (q (q (w 0xcc439386111096 0x1f0400287e10f2e 0x240a014c0090002 0x5dc467864b15c6) (w 0xd140c589631372 0xdb41f0409598be 0x1af403685e11276 0x3bc07682fd12d2)) (q (w 0x26e404a86a5073e 0x2b2c1a2818b12c6 0x1afc17783b880db 0xf0468a84b30d7a) (w 0x13a44b385f30bea 0x1b241988785062e 0xd1403687e10f2e 0x2400084fb0052))))))))) (q (q (q (q (q (q (q (q (w 0x105c0334001800e 0x1e3c3c680078322 0x1e443e400980f2 0x19e15482188053) (w 0x2663ed80050f79 0x2b63bd80050f0d 0x47609581f106f9 0x4b43868063064d)) (q (w 0xae411040298052 0x321c13341238b3a 0x6dc2e5889b00f6 0x5861fc89848273) (w 0x2d20b1c5e1065d 0x25e45bb8597098e 0xd4a05ac5e512da 0x212c07780e90a06))) (q (q (w 0xac42f28763107a 0xe743f4417194e2 0x2d20c3c6a3092a 0x29c41c286e102e2) (w 0x37a0b8c5e500ca 0x71c37086e302ce 0x17940328a71016a 0x3ee07d8158816b)) (q (w 0xdfc4de8ab716ed 0x1ba4090804d1372 0x7bc33c87630082 0xfe43fc888305fe) (w 0x1940b880b501f6 0x12fa07dc5e514e2 0xbfc66d8577091a 0xc020acc68d1276)))) (q (q (q (w 0x12345bb417188ae 0x149c55b8b55073e 0x178c4dc837f06fa 0x1040c38883009a) (w 0x1d8c07780e90236 0x19540b8819700f2 0x19bc11386730dd2 0xac43e281590cf2)) (q (w 0x1794032883714e2 0x42d780fb145a 0x13654f89528083 0x3ee37189bf16ed) (w 0x1043be80590ee9 0x70c042830c8083 0x1bec15281eb0346 0x1c5c0048141055e))) (q (q (w 0x1e4c3c682c71576 0x1802004c82b00b2 0x1ee40f4878f0b92 0x402080090f8e) (w 0xb2c02880b48013 0x1abc038404180f6 0x1ec16581b7111e 0x10402c877f010b)) (q (w 0x10600480010b5e 0x1043be805100b9 0x106004807b0596 0x179449e8b7b0409) (w 0x1c409a893a80a3 0x1ec02882cb00b2 0x17404287c480bb 0x7e440740858b5e))))) (q (q (q (q (w 0xb1c08a80850c02 0xb1c02e87b90002 0x42d780090082 0x1061c4878c8013) (w 0x1be202ec009106e 0x23ac22180f918ca 0x1dd402184e311a2 0x2402e877b0002)) (q (w 0x10602080088087 0x239c59283a106f9 0x19cc4c182b50a5a 0x92c0bb82c1058a) (w 0x212c2f285f30782 0xe74554886080bb 0x25ec33c86c50966 0x180419882f70f76))) (q (q (w 0x212c12583c10eb2 0x16bc02180410be6 0x2427d85e50002 0x196403580a88013) (w 0x2ffc17884d116fa 0x220c0b081ef0c46 0x19407780e918f6 0x1d8c5388103165e)) (q (w 0x1dd42f280e1145a 0x10600480010b5e 0x10e0bb8c5f00e1 0x1e3c45082b911c9) (w 0x400482c70f26 0x20645f940658082 0xc344cf894100c6 0xad40d684b10552)))) (q (q (q (w 0x72442581810df6 0xebc2d784dd0ffa 0x2a60bb82c718be 0x1e4440c861d0179) (w 0x5dc163810101fa 0xaa44fa40b598be 0x18c03c86fb0886 0x1c5c15780b50252)) (q (w 0x10c4dd84d10152 0x16bc3c984fb058e 0x1a3468c893a8153 0x134445685f4816b) (w 0x58205ec5e5099e 0x3b405e87e70d62 0x13ec3c988a10152 0x2402082c700ca))) (q (q (w 0x212020c0010b5e 0x10a032c5af0166 0x2cc03d805101aa 0x24020806509f6) (w 0x1df2020c0010b5e 0x317c02e405180b2 0x1dbc4bd87c480cb 0xf04300805902d2)) (q (w 0x2162f285f31096 0x2442054c5af00ca 0x46c2f08c7b1642 0x5a43b78497062a) (w 0x180419882f700ba 0x17942f9884b0782 0x1042d780a909f6 0x1e62004c0010012)))))) (q (q (q (q (q (w 0x1e400340418352 0x1760048040800f 0x1c186807f0e19 0xc40a082af054a) (w 0x1e00281150e52 0x7a400389a30f85 0xae40a68373015a 0x143e640078132)) (q (w 0x1e00380a98f72 0x234407c844306d5 0x138c198872911d6 0x26400380570f86) (w 0x64c09c87d4800f 0x1d6406480050f9a 0x2f600380c9015a 0x122406ac2650f75))) (q (q (w 0xdbc05e87c314d2 0x1c06480ad0132 0x1e004805d0002 0x1674091848f0ee9) (w 0x1c00087930572 0x1e8202ec0090f32 0x3bc07485cd0616 0x2f61cf80f10d4a)) (q (w 0x2854043896d01d6 0xa2075c7c70326 0x21c4b68787017a 0x64c1b98a150062) (w 0xdf2014c0eb0f9a 0x254c50780b108be 0xbac07280e91a3e 0x317c357868d1276)))) (q (q (q (w 0x116412989ab0566 0x2854043849712da 0x64c1b987a912e2 0x48c247877c810f) (w 0xae4014859d010e 0x16bc1b7848901d6 0x1c22e80090002 0xcc391402980ba)) (q (w 0x21e3ed833109d2 0x31940e680670e19 0xb1c081888305be 0x17400380090002) (w 0x1fe03f832680cf 0x40412380d31869 0x3194353888d01d2 0x1c3403c8c2b031e))) (q (q (w 0x19c3c382af00fe 0x16bc01883310e52 0xa404382b909f6 0x4004800700ba) (w 0x4014808700ae 0x81a014c05d0012 0x64449d8791036e 0x1e3c03d8229028a)) (q (w 0xa42d780070166 0x29a43ba40318002 0x2cc01887930f32 0xa400480010b5e) (w 0x21c0754031800e 0x19e0c9822880bb 0x1fe1b784890439 0x2f60db81630ff5))))) (q (q (q (q (w 0x2f43ea8a690efd 0x3a402e806700fe 0xc4059810f01de 0x1c22e802900f6) (w 0x1e00085af0012 0x1d8c004c2b10761 0x317c15880cb14e2 0xf042c88b1c8053)) (q (w 0x1a3449d89970372 0x28b41ef80290012 0xa615880cb14e2 0x102c2bb80c70005) (w 0x1f9c0bd89bd16aa 0x5cc312865f1206 0x5dc62f86770ce6 0x239c0a581288007))) (q (q (w 0xb6433b86730c4a 0xc62e582c30bbe 0x188c3f3834907c9 0x31b202ec67702e6) (w 0xe6205896d0072 0x235c57184c703ed 0x179401c85931206 0x1294026802280cf)) (q (w 0xacc357868d1276 0x1a94187818c8047 0x77c2fa84a503ee 0xe407480ef10a2) (w 0x19c011805d0bca 0xe407480ef10a2 0xa8c16c40398bca 0xa42f280310006)))) (q (q (q (w 0x1e32001c17718be 0x1e3c01487750eb2 0x1d643c740038006 0xa43ba80030072) (w 0x1c00085af0f1a 0x15ec25285f08007 0x232c4b686d903ee 0x46c48587950a8a)) (q (w 0x27c409d81db02d6 0xa615880e901de 0x10040bf80c71731 0x1a3449d83c10046) (w 0xac407480290d5e 0xe7c1ed89f68053 0x7dc65e853f0d2e 0x179c25581bb13de))) (q (q (w 0xc541b6883d0bae 0x102014c2b10052 0x9ac17640038006 0x1a5431188e70692) (w 0xf2452d40318ce6 0xbb201cc2b105f6 0x1a54311804d8692 0xba424c813080bb)) (q (w 0x19bc159896f0bda 0xc7c14c867d0c9a 0xcb41b8842280cf 0xd24063837d05da) (w 0x1fe34a86b30c46 0x39c4be80310ced 0x19c03f876e8063 0x39c018818f0242))))))) (q (q (q (q (q (q (w 0x19407480ed01de 0x64085403180b2 0x1c0c3be871f02da 0x24e200cc1830002) (w 0x6408f815d0902 0x1eec0c180e506de 0x8dc24b897b0d4e 0x179402c80390062)) (q (w 0x194076884b0946 0x42d780070006 0xaa402980cc8033 0xc6002870d0e52) (w 0x14e15889ed01b5 0x1ca43e6806301c5 0xdbc0028031022a 0x1ee4027871c8063))) (q (q (w 0x10dc01880658f86 0x96444b80ad0782 0x42d783310ec6 0xc61580190a72) (w 0x2c40ea4067800e 0x25c424b88b504d6 0x3bc0c9802908b2 0xe3c259402981d2)) (q (w 0x7742f38cbd0d8a 0x24441831506da 0x111c17a811b0242 0xcc415889ed04e6) (w 0x38a03fc0e901de 0xc439487cd00f2 0x2b40328005022a 0xcc4033802900fe)))) (q (q (q (w 0x42d780030032 0x372001c0070a72 0xfbc10587ef0b22 0x1b44b18acb0996) (w 0x1ac1764019812a 0x196c33086170d2a 0x2b7402480108053 0x177c2f08acd0a86)) (q (w 0x461a281c10586 0x1d41be802b0589 0x5d412c402b868a 0xac01480110063) (w 0xd1462f876303ea 0x4600c85af1596 0x2b8c225895d0b31 0xe0c50b87ef1176))) (q (q (w 0x2b2c1a28103165e 0xf8c12d85988053 0x2b7445d85dd0896 0xae56583450fde) (w 0x40405081671761 0x4407780290056 0xc1a285af0032 0x14ba001c0070002)) (q (w 0x255a008c1af06ee 0x35c39a82c10bbe 0x66008807b0252 0x13bc02940298082) (w 0xbc54040498562 0x3400f808f02de 0xa9c04d8893018a 0xa7c086836309c6))))) (q (q (q (q (w 0x1ca438687cd0886 0x1240568065000a 0xcc46158c5f0326 0x3e400880190052) (w 0x461b81290306 0x1ec1b780070a72 0x226c02e40118006 0x3bc03d883b0cee)) (q (w 0x1a54026401981d2 0x52436b86db0c2e 0x64159893b0ff6 0x35c07480ef0b5e) (w 0x14f44b5401f80f6 0x1a5c34185db05da 0x256c65e8167057e 0x6bc0a38ac30406))) (q (q (w 0x304077801f0446 0x4c200fc07b01ae 0x164424c84d31026 0x17b406c87a905d2) (w 0xa6159896f05ee 0x640d782830a5d 0x1ec06b801f0052 0x10400fc0e901da)) (q (w 0x20ec13c82048053 0x3a4077807b0032 0x1a3c20086b88033 0x19240ff80c7006e) (w 0x64c44480a5023a 0x143ea402f80f6 0xacc3fd802f00ca 0x3240568019044a)))) (q (q (q (w 0x3b407785af0052 0xafa00cc01f01d2 0x640d781470402 0x1ec00380010022) (w 0x132c03640118006 0xbbc66383b7002e 0x225a00cc34512ee 0x30dc2808adb1a2a)) (q (w 0xbbc66383b7002e 0x5e00c834512ee 0x5c07782dd0141 0xbbc1db80190056) (w 0x441a28cc712ee 0x42d780070006 0x24f45bd88488003 0x24342e040038bca))) (q (q (w 0x1f5400287ba800f 0x5e04580cc8023 0x13cc276805b0019 0x33dc0484019928a) (w 0xa61648018803f 0x2b42015c4350651 0xbe081888303fa 0x3da01bc07711bd)) (q (w 0x126265819315b2 0x20f411c82f50011 0x64c3b183250642 0xd3a026c2b113da) (w 0x1a740538a890b22 0x14e33786650cee 0xe84094804511f5 0xa52022c05312e6)))))) (q (q (q (q (q (w 0x6242044053800a 0x1de202dc4870836 0x643c6405d8ec6 0x43c587930592) (w 0x8ec1b48b548033 0x19648187e7104a 0x1aba033cc5f0175 0x5cc3528935145e)) (q (w 0x28c42980ff0186 0x1f9c03380ef0bca 0xc4a035c5670996 0x1b62658975155a) (w 0x1b441c81850049 0x1f9c051806700d6 0x38426585671546 0x6602c85e50032))) (q (q (w 0x963d580050f6d 0x1ae39480050e39 0x1d62f488dd0f75 0x4aa03cc0190081) (w 0x18c3d48457043e 0x6b413b8239032a 0xb1c41e82df12e2 0x1d440e40638326)) (q (w 0xc443e089710f52 0x18c05680290f86 0x26401282c900f2 0x6d2014c0190002) (w 0x210c633812b09fe 0x3a4441825715fa 0x1d8c597810301de 0xe4c3c840638562)))) (q (q (q (w 0x1e64188879700eb 0x247412740798eea 0x68c1c3885916e2 0x264431f82d10986) (w 0xa2400683371062 0x33dc18b80970f2e 0x7a415787990622 0x13ec03c80e50eea)) (q (w 0x1e2c38b82c9029a 0xa43c9814d00c6 0x91a031c0010032 0x115c17a80e9011a) (w 0x64c24b87a90ec6 0x173c1e18c1c80f3 0x216c4c8859d0572 0x1ec424487b708b6))) (q (q (w 0xef4383407b8ad6 0x1f640a780170202 0x1f6c0468cf708b2 0x125c4b8814d0e46) (w 0x6a03fc0790326 0x1e1c0f482af0106 0x1c9a047c2c90e52 0x23c0ab808d0622)) (q (w 0x24ec251807b00fe 0xbcc3468c5f01ca 0x1abc0d684fb08ba 0x125c3d482531356) (w 0x25c413b80790326 0x64014800100c6 0x2743854091829a 0x4041de802d07a6))))) (q (q (q (q (w 0x1164284814f07fe 0xcdc4c8808d0986 0xbcc0c9849709f6 0xb64b882770f52) (w 0x2365118cf70019 0xb240478091005a 0x6b42b5807b00fe 0x1abc34680e50946)) (q (w 0x1e44d58c5f1276 0x125c179825304ee 0x18c0c987a912e2 0x400c802908ba) (w 0x49200cc14d09f6 0x148c56089ef00fa 0x1e4453882b10196 0x19cc31580df0322))) (q (q (w 0xac406580090c42 0x1aa2014c3d714e2 0x6d465e8b2b094a 0xfac16d89ef0012) (w 0x1e3400287d50a46 0xac43b180ef01d2 0xb6402240058052 0x1e32014c77f0a46)) (q (w 0x1c5c014802d8556 0x140a6817718be 0x400c878b0bca 0x140402580468053) (w 0x1abc0b980d115c6 0x15b4330861d0382 0x1e0c0c089bd137e 0x161c5a088bf10a6)))) (q (q (q (w 0x11cc1cf40458bca 0x5cc33c817b104a 0x1dfc29182d9014e 0x8a023c5e510a2) (w 0x77c023893b0956 0x11438b802d0efe 0x53401480ef01d2 0x1e2c2f28851000a)) (q (w 0x1602080010032 0x148c2b6895f0045 0x1a3407484ab0022 0x1644d58c5f1276) (w 0x25c424b804d04a6 0x6400281930f52 0x32f413e839e800b 0x1f9c051833b00ce))) (q (q (w 0x21442b384cb00b2 0x2f4a011c5e507de 0x132427f84ab02fa 0xc241388137036a) (w 0x220c0ed81dd0562 0x1732014c0230206 0x14cc093812d181a 0x1062558d02805b)) (q (w 0x179c24d8ad9025d 0x1a022c4c50896 0xa5c0208045168e 0x19dc31086510cf6) (w 0x2c4c16040078cf2 0x225c2c5850315da 0x317c1c8814d000e 0x64002802d0322)))))))) (q (q (q (q (q (w 0x1c2ba8258800f 0xd342ee8bf4800f 0x173465e89690256 0xb607480ef0a66) (w 0x9c427f83c508d5 0x32f41d38c00808b 0x3a40778cd51176 0x11e016811b04e2)) (q (w 0x11c2c58b470bed 0x46c13880451276 0xe4400380ef005a 0x1422003c019000a) (w 0x2a22016c4c905de 0x142416184630bbe 0x173435684210042 0x104338866d090a))) (q (q (w 0x40409684ab094a 0xb0a023c02d024e 0x1bc010817904ba 0x2c14209839e8043) (w 0x118c02f80210b9a 0x11c283850b098a 0x4b462f8023005a 0xa409380fd0202)) (q (w 0x11e4cf82588043 0x189c02381bd0589 0x11e25284ab0082 0x199429f85950cdd) (w 0xd2c3f285550bba 0x13fc6688ad9008e 0xc40108c5f0052 0xa64f9809e8043)))) (q (q (q (w 0xef2010c021112d 0x11e0778cbd0b9a 0x104c0238041041d 0x17745fa812a808f) (w 0x300465e89690b9a 0x3bc25584a50082 0x17da020c02d01d2 0x142c26289430776)) (q (w 0xb402380410a0e 0xd340f6402d8042 0x8242fa82bd0752 0x17dc2bb8c00808f) (w 0x3a4077804700be 0x4cc2fa404b9276 0x148c014804a80bf 0x9c4022805f008e))) (q (q (w 0x84077802d0236 0x1400080070046 0x64c02040078032 0x94c4d58c5f1276) (w 0x1ea44b88497009a 0x1401180070326 0x294c1aa40058032 0x1e25e8487027e)) (q (w 0xd43c540198336 0x4002878d0f1e 0xa60a181088043 0xa4634861100b5) (w 0x16bc2fc878f0f16 0x1e6400f81088053 0xa6014878f0f16 0x212c0c084851509))))) (q (q (q (q (w 0x14640c1819d0df6 0x22842cf8487022e 0x1e3c3c5843d0f26 0x10c4dd84c309a2) (w 0xb601487970ec6 0x1e3c3c980570f31 0xa60148797005a 0x1e2c63480070e2d)) (q (w 0x1e07680e50f1e 0x400280210052 0xbfc18481528053 0x40c1c18b1714e2) (w 0xb62f282b1165e 0x1e42020c3e10f21 0x317c1d7804104de 0x1c01685e50062))) (q (q (w 0x1e1c00f8714805b 0x1e3c04087988083 0x1e5c3c588970946 0xa4003802d00ea) (w 0x1e00280010042 0x8624383b30fa9 0xd42014ccbd08a1 0x112c63d84650202)) (q (w 0x12cc016c39d099e 0x15cc34e86bb008b 0x24d40c08bc5160e 0x6741df40479096) (w 0xb240f48097087e 0x121c394872302be 0x1f52025c13f0032 0x15b43e78705034e)))) (q (q (w 0x12c07282590212 0x12e69685af0082 0x79405581510079 0xabc25e819f080e) (w 0x1de437f8cf70336 0x12c3d887b70e36 0x42201ecd2d0b5e 0xf601e814301da)) (q (w 0x2fc0cc809d02b9 0x1c7c04680cf09d6 0x22c15d8c410056 0x1c0c1648331074a) (w 0x1eb43e6877d0c2a 0x16bc023803d0f8e 0x2b9a5a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,598069),(1,572012681570410537),(2,6509994024),(3,4295401512),(4,31131979925116371207553045),(5,132503634845736),(6,14631420108),(7,52),(8,8456536150),(9,62128917061673),(10,20937633115799698439398811919068758036),(11,8892312538758226518056),(12,123708548292756),(13,8560081975006121230376),(14,454900949316952085),(15,140202833682589),(16,9371959409869985816597),(17,572013784035156021),(18,109959619199048),(19,123153826062432),(20,302091525798725963416646885382),(21,2292164853998082703996955394482216),(22,12027849149292504342600),(23,391843407708102676),(24,3557138452),(25,1148550411231936669),(26,15101255881),(27,29139809837073),(28,69823350890549),(29,3726634157843184787497),(31,982955220793479184595938246662),(32,8301940156758413983772),(33,314470623664859850544540663828),(34,57828030196642232044954321545882828828),(36,4685909891719199367209),(39,1148550411231617181),(40,1008906380612476982),(41,118205956489288),(42,1148541615004549206),(43,140203907670241),(44,8523620417),(45,140752589496480),(46,900819985864499220),(48,132506789158952),(50,4685981954810594148396),(51,38385756239762378014965780),(53,85770363387932),(54,572010484829118485),(56,314470623664859852743631028268),(64,1148550411231920329),(65,110510717607976),(66,67704531830828951119765525),(67,72846267147434506406338613),(68,6752215479142120038541),(73,4169459592355054501933),(76,126452293746774),(81,67076719624269),(84,123153758814294),(86,100064014549046),(87,1013428677172691077),(90,432395047485792284),(91,4685909874126207959081),(92,572010482681421865),(100,35737819324457),(103,7674624743720103247912),(106,972895173027995689),(115,69825901109295),(125,980486899010303955421402611788),(130,2576143347250213226017295218057237),(131,153824579269941029928238311912915077496836),(136,2576118588449206058400421578448904),(137,277331514832676017345067860009),(140,123154966519841),(158,999920078253678749),(159,123708817088660),(166,6509994013),(170,549493036447866899),(173,4132507569507912818729),(178,572019281995948097),(180,1002769818758124531896023425045),(185,2361467000100808409132),(192,1040492),(197,69825901289551),(209,9798992004),(210,14905541235786981580863),(217,15052975560844552798236),(223,4538331438829303013404),(228,3557064733),(235,279802256127927155684253409284),(239,8523653165),(241,4686022496002326732808),(242,123709689569425),(243,100616522227752),(264,9408924968812025708745),(265,8302025719655857029260),(267,33853612640327070627758100),(279,463926292795170823),(281,118757188837477),(291,2271845296823007332880574973100036),(292,59380406329385),(293,8523358255),(296,123708548292741),(300,7248191508),(306,118754034229289),(308,314455812589526081664652034054),(309,56631627087879),(312,53332421566486),(333,31133566511746492571729924),(341,118210990366877),(343,12282208403),(347,3542193746401039073308),(356,128108608430120),(371,55531511652393),(388,29140413759493),(392,9408924972109151002664),(397,17531453764976303055118357),(408,4362510365),(412,8191178622027387027601),(414,122060287959172),(429,123709890969806),(431,32946549349750620708782124),(432,70125999545369691593154600),(449,463925193283657781),(454,4169401057654526517280),(458,21103563486483044266036441504916348949),(460,69826572378191),(469,131956428505156),(471,38386752472034247281393708),(479,8302007725051845640352),(483,38385793088209030796705798),(486,2292182183344911842926694295027718),(496,38387195256956705952972844),(501,55531914305581),(515,1080944184649654312),(531,53882311630898),(537,8892375597402568597640),(560,572024230469304367),(573,38084963630896470066298900),(587,35737685041184),(623,963856087936049173),(676,14899962013),(691,69825498636335),(705,1148550411701723343),(726,508962286787174420),(768,69825834000446),(782,218254266122244),(785,222652312633348),(805,3320765255823988736044),(825,217707194990636),(827,222105241501740),(828,224854020571180),(838,884795),(845,3252551),(855,3959857188),(858,224307217989731),(889,486444288650321940),(908,1955562061586669551620),(940,15101255863),(945,3691421716),(951,1819524072808636460),(961,67077793497165),(980,6510092350),(1011,8523595838),(1029,311980537269035558754561916969),(1037,62129185398825),(1042,69825498669118),(1044,1040445326731427912),(1052,33854018585810625662386222),(1054,3691421732),(1059,463926291520200745),(1061,1040476),(1062,1080981565628784726),(1064,572024229798355023),(1065,8188207149),(1072,314473646348514927369418973228),(1077,7248584772),(1089,30240126844950),(1099,6174449684),(1128,123709488234653),(1129,47831507435527),(1134,8188207205),(1152,72846304040972138493051015),(1160,572009935274623004),(1161,62126769381408),(1173,391843407506776071),(1181,753723),(1190,319781964573900807),(1197,59380540940324),(1208,6510092336),(1217,33853944789819433645621292),(1245,8523595823),(1252,69824827506767),(1302,3691421725),(1321,8302025743848468717728),(1336,69822679785517),(1352,4685981950963377193006),(1355,391858251249369095),(1361,69826371133527),(1374,55529028624425),(1388,6308945939),(1402,38386900045993434027507756),(1406,30829305680793252013326340),(1425,55528894382125),(1431,47832917008437),(1432,9445881507353825190033),(1434,69825498636350),(1435,8486502191785355886792),(1440,69826572509246),(1441,29017540449518823783596048),(1576,62127776047141),(1583,3959857172),(1593,1819524072808456224),(1597,69825095983126),(1598,571987392802971689),(1618,508963389520404559),(1627,572019281995980887),(1630,224853684822022),(1640,56631157776391),(1648,123709958054086),(1659,17114554525),(1686,7583834129)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2508842 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (w 0x84119801f0e41 0x52010c48701ca 0xce200ac25918be 0x79406782130112) (w 0x33dc15784bd080e 0x1c6c3bc86ff09d2 0x3942d780210f6e 0x6fc2fb402181da)) (q (w 0xeac652856d11ba 0x5407680210f8a 0x34b42d7802b02ca 0x214c2ec8a968043) (w 0xbe4158810715fa 0x109c2c482b68057 0xe0c004809318a2 0xc240eb80e90056))) (q (q (w 0x1d8c17a82f91106 0x20f45168b2f0206 0x692004c0210562 0x64390860102d2) (w 0x212c0c083c10bca 0x77c3d7402181ca 0x8430081690ede 0xae42581810782)) (q (w 0x19e434f86c50089 0x92c0158c5f0062 0xae42581810782 0x2bd42f089c910c1) (w 0xbdc04280310582 0xf0412585e50c02 0xaa01ec84b0302 0xae004803d0662)))) (q (q (q (w 0x1ca439180570e4d 0x1ed2022c019007b 0x11e3d887b700ae 0x21a025c01f0fc1) (w 0x20c0d1804b1202 0x11401e80f501e6 0xf60238331090e 0x91c022c0170231)) (q (w 0x33dc1848b2301d2 0x2cbc081876305ea 0x1f14188877d0562 0x1f343e583310e3e) (w 0xac01e87c70f5a 0x400280070012 0xf600c87268057 0x2444291801d084d))) (q (q (w 0x116c19580190e42 0x62c07284a3090e 0x46c24b876e803b 0x5a42678c7b0fce) (w 0xf040c580ed1222 0x1c62023c84b0302 0x6f432584cf19a2 0x317c01882c51306)) (q (w 0x6041e0818b01ce 0x11e00480471096 0x13a400684b50421 0x18400c87290b06) (w 0xca01ec13f007a 0x1ed4019c71b09d2 0x394076803d0f6e 0x2c261813c809b))))) (q (q (q (q (w 0xd6400d8465001a 0x10cc1cb81e7067e 0x18421e80830346 0x121c128804b01e6) (w 0x1ca404087268017 0x2e01e80410016 0x1ed438d804f0ef1 0x6b4198800b0f6e)) (q (w 0xb0416284a30bc2 0x2e0268763112e 0x32f421383c10365 0xa6c13582b30d1a) (w 0x33dc00b8119048e 0xcc438f80ef01d2 0x1f2c3e2852307d6 0x11c00587cd0f5a))) (q (q (w 0x1c00280090056 0x33dc02240178002 0x5c3b1847b0642 0x1c7c3e2852307d6) (w 0x1eb43e687cb0662 0x2401580470016 0x2600380050002 0x39401a801909bd)) (q (w 0x2bc414800c8017 0x120419e8ce10a92 0x1eac3d8871b09c6 0x2407280010016) (w 0x24005400d81da 0x18442158b368017 0x23440cd84bd0a36 0x1eac38d84e30902)))) (q (q (q (w 0x14e407685f90016 0x2e0008009001a 0xcac108884d10d5 0x4fc22d80550022) (w 0x14c25e87c3090e 0x4005802500d6 0x3b40728009000a 0xaac01c877c8017)) (q (w 0x1eb43dc80a90e3e 0x1400080ed0016 0xefa005c009000e 0x1844030843d0866) (w 0x3cc02d8a530106 0x1c7425e80190336 0x362fc8035090e 0x343d5875900b9))) (q (q (w 0x5e25a835a801b 0x400483310019 0x1df2006c0070016 0xcc438f87630556) (w 0x400687ad0f72 0x2c0048007000a 0x8442c18016801b 0xd84380401780c2)) (q (w 0xd42b68d2d10d6 0x1c1648011090e 0x1405480350f82 0x24000800d004a) (w 0x2643b180148037 0x13a400b87c10036 0xd43e1800b000e 0x401280050152)))))) (q (q (q (q (q (w 0x352002c009001a 0x1e01a8005090e 0x1eac24082650f5d 0x1e0028001000e) (w 0x1ee419882ab0e3d 0x26064805100b2 0x1e3424182650f21 0x5cc03240098012)) (q (w 0x2af405b87c48017 0x20941af400d98fa 0x5cc428884712b6 0xc0ef86af00e2) (w 0x1200ac5e5036e 0x1eba004c0070012 0x206c3d74015802a 0x1eb402c8015002f))) (q (q (w 0x1c00487ad0172 0x85a004c0050002 0x7401040158062 0x92c19883c1002a) (w 0x9943c8884b0be6 0x5624384fb0bca 0x5543118073007d 0x19e43398b410d6a)) (q (w 0xf1c62f80670cee 0x6e2f2885311a6 0x134403b87831685 0x26ec0f1858f08c2) (w 0x317c1e383af0036 0x6e2f2885311a6 0x39407680190e41 0x13ec00a82650036)))) (q (q (q (w 0xbfc18d4015890e 0x2cbc0178c7d14e2 0xc41e34015802a 0x2724488401991a6) (w 0x44c08d85e118f6 0x16b400d401d98e6 0x244c09081108037 0xe54213402182ca)) (q (w 0x1a3405a8573196e 0xe6427d82b31276 0x643c5402b81da 0x5a400e4035802a) (w 0x17cc12581050782 0x7607685e51096 0x5427d80350f16 0x5600080050012))) (q (q (w 0x6e27d802f0035 0xa201ac3991521 0xd40f1858f00d2 0x214c40d802b075e) (w 0x13ec01083990bca 0x24ac134883c8043 0x3a401082b1165e 0x1400480150036)) (q (w 0xf8403840158002 0xc400186f30aee 0x8c021401b98be 0xebc00d87c50ace) (w 0xbc0188c5f0032 0x19cc117861c8033 0xc0ef86af00e2 0x3bc00e87c5036e))))) (q (q (q (q (w 0x1a6c016400381d2 0x1b405180fb1072 0x159c55184cb0046 0x34001401b8bca) (w 0x9c001c0190036 0xf342d9894c801b 0x484346827108d6 0x19c0058ad90236)) (q (w 0x132c02480b9166a 0x341c685671546 0xc1cc85e510a6 0x140008009002a) (w 0x32424b880a8007 0x1abc0c987a912e2 0x2af40564009836e 0x44004878d0556))) (q (q (w 0x2a4012814d00d6 0xc0028001000e 0x262438264800f 0x2cc439080370e09) (w 0x1f543e9860f003e 0xea004c009090e 0x2e12482e70782 0x1edc0db81c90065)) (q (w 0x1400180090f6a 0x400487af0002 0x1e42004c003000a 0x1f5400f87210662) (w 0xc002848704ca 0x1400b80088007 0x1f12001c0010006 0x14000800b02b6)))) (q (q (w 0x12004c003000e 0x1e4400080070016 0x4c3e240018012 0x1400080031036) (w 0x14000881b0f22 0x1e 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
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
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h12 h28 h30 h33 h44 h52 h53 h58 h59 h62 h64 h76 h79 h96 h106 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u106 Z2975 106) 121) 122)
  have u126 := (R u122 (R u121 (R u106 Z2978 106) 121) 122)
  have u114 := (R u122 (R u121 (R u106 Z2980 106) 121) 122)
  have u90 := (R u122 (R u121 (R u106 Z2982 106) 121) 122)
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
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2508842 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z1011 u28 28) u52 52) u148 148),Z2016,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z174,Z1192,(R u106 Z2250 106),Z3560⟩,⟨(R u12 Z521 12),Z1571,Z2444,Z3908⟩,⟨(R u79 Z776 79),(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2802 u114 114),Z4058⟩⟩,⟨⟨(R u1 Z38 1),Z1041,Z2034,Z3323⟩,⟨Z291,Z1218,(R (R Z2325 u105 105) u125 125),Z3661⟩,⟨(R u12 Z576 12),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2487,(R Z3953 u114 114)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1889 101),Z2839,(R Z4088 u114 114)⟩⟩,⟨⟨Z88,(R u85 Z1104 85),Z2056,Z3420⟩,⟨Z392,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u106 Z2373 106),Z3746⟩,⟨(R Z669 u69 69),Z1770,(R (R (R Z2616 u52 52) u59 59) u179 179),Z4008⟩,⟨Z906,(R u37 Z1913 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4129⟩⟩,⟨⟨Z139,(R Z1154 u151 151),Z2185,Z3495⟩,⟨(R u65 Z443 65),(R (R (R (R Z1446 u76 76) u90 90) u96 96) u124 124),Z2414,Z3820⟩,⟨(R u79 Z752 79),Z1808,(R (R Z2695 u114 114) u124 124),(R (R Z4035 u90 90) u96 96)⟩,⟨Z959,(R u37 Z1971 37),(R u57 Z2928 57),Z4164⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1018,Z2020,(R (R Z3260 u123 123) u125 125)⟩,⟨Z183,Z1196,(R (R Z2274 u76 76) u124 124),Z3611⟩,⟨(R Z538 u15 15),(R Z1578 u15 15),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3913⟩,⟨(R u12 Z790 12),Z1850,Z2812,(R Z4066 u96 96)⟩⟩,⟨⟨(R u1 Z44 1),(R u85 Z1060 85),Z2044,Z3328⟩,⟨(R u79 Z331 79),Z1227,(R u62 Z2339 62),Z3668⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1698 65) 101),Z2548,Z3960⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1894 101),Z2852,Z4102⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1108 85),Z2060,Z3427⟩,⟨Z402,Z1358,Z2387,Z3754⟩,⟨(R (R Z697 u30 30) u142 142),Z1775,Z2639,Z4018⟩,⟨(R (R Z933 u90 90) u114 114),(R u101 Z1936 101),Z2903,Z4136⟩⟩,⟨⟨(R u12 Z149 12),(R u85 Z1159 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3503⟩,⟨(R u12 Z462 12),(R (R Z1470 u30 30) u157 157),(R u79 Z2418 79),Z3825⟩,⟨(R u79 Z761 79),Z1813,(R u101 (R u85 Z2742 85) 101),(R Z4041 u90 90)⟩,⟨Z971,(R u101 Z1985 101),(R u62 (R u57 Z3112 57) 62),Z971⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1031,Z2025,(R (R (R Z3312 u96 96) u124 124) u126 126)⟩,⟨Z258,Z1200,(R u37 Z2284 37),Z3633⟩,⟨(R u79 Z555 79),(R u79 Z1595 79),Z2476,Z3943⟩,⟨(R u12 Z795 12),Z1866,Z2823,(R (R Z4071 u96 96) u114 114)⟩⟩,⟨⟨(R u65 Z64 65),(R u85 Z1069 85),Z2048,Z3359⟩,⟨(R Z349 u69 69),(R u57 Z1239 57),(R u62 Z2349 62),Z3691⟩,⟨(R (R Z640 u5 5) u15 15),Z1728,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3986⟩,⟨Z895,(R u101 Z1901 101),Z2862,Z4107⟩⟩,⟨⟨(R u65 Z117 65),(R u21 Z1130 21),(R u106 Z2154 106),Z3447⟩,⟨Z406,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2399,Z3769⟩,⟨Z714,(R Z1788 u33 33),(R (R Z2644 u113 113) u123 123),Z4024⟩,⟨Z942,(R u101 Z1941 101),Z2909,(R Z4143 u114 114)⟩⟩,⟨⟨Z154,(R u85 Z1170 85),Z2205,Z3519⟩,⟨(R Z484 u42 42),(R (R (R Z1548 u90 90) u96 96) u126 126),Z2425,Z3896⟩,⟨(R u79 Z767 79),Z1819,Z2766,(R Z4046 u90 90)⟩,⟨Z983,(R u101 Z1995 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z983⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1037,Z2030,Z3318⟩,⟨Z286,Z1205,(R u37 Z2291 37),Z3644⟩,⟨(R Z562 u76 76),(R u79 Z1599 79),Z2483,Z3948⟩,⟨(R u79 Z805 79),Z1870,(R Z2830 u53 53),(R Z4078 u96 96)⟩⟩,⟨⟨(R u65 Z68 65),(R u21 Z1077 21),Z2052,Z3412⟩,⟨Z372,(R u57 Z1251 57),(R u106 Z2362 106),Z3703⟩,⟨(R u79 Z648 79),(R u106 Z1753 106),Z2594,Z3998⟩,⟨Z899,(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4124⟩⟩,⟨⟨(R u65 Z127 65),(R u21 Z1141 21),(R u122 (R u106 Z2160 106) 122),Z3473⟩,⟨(R u1 Z421 1),(R (R Z1390 u89 89) u123 123),Z2409,Z3813⟩,⟨Z720,Z1798,Z2680,Z4029⟩,⟨Z946,(R u37 Z1960 37),(R u57 Z2924 57),Z4150⟩⟩,⟨⟨(R u12 Z159 12),Z1187,(R (R Z2219 u105 105) u123 123),Z3525⟩,⟨Z512,Z1558,Z2429,Z3902⟩,⟨(R u79 Z772 79),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u62 Z2771 62),Z4053⟩,⟨Z989,(R u101 Z1999 101),Z3211,Z989⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z1013 u28 28) u52 52) u148 148),Z2017,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z177,Z1193,(R u106 Z2251 106),Z3608⟩,⟨(R u12 Z522 12),(R Z1574 u15 15),Z2450,Z3909⟩,⟨Z777,Z1845,(R (R Z2804 u114 114) u126 126),Z4060⟩⟩,⟨⟨(R u1 Z39 1),(R u21 Z1046 21),Z2035,Z3325⟩,⟨Z293,Z1220,Z2329,Z3663⟩,⟨(R (R (R u12 Z586 12) u28 28) u140 140),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u57 Z2490 57),Z3954⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1890 101),Z2840,Z4090⟩⟩,⟨⟨(R u1 Z90 1),(R u85 Z1105 85),Z2057,Z3422⟩,⟨Z395,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2382,Z3747⟩,⟨Z671,Z1771,(R (R (R Z2618 u52 52) u59 59) u179 179),Z4010⟩,⟨Z921,(R u101 Z1932 101),Z2893,Z4132⟩⟩,⟨⟨Z141,(R u85 Z1156 85),Z2188,Z3496⟩,⟨(R (R Z455 u89 89) u105 105),Z1447,(R u79 Z2415 79),Z3821⟩,⟨(R u79 Z754 79),Z1809,(R (R Z2697 u114 114) u124 124),(R Z4037 u90 90)⟩,⟨Z962,(R u37 Z1972 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z962⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1021,Z2022,(R Z3261 u125 125)⟩,⟨Z186,Z1197,Z2276,Z3612⟩,⟨(R u79 Z550 79),(R Z1579 u15 15),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3914⟩,⟨Z791,Z1857,Z2813,(R Z4067 u96 96)⟩⟩,⟨⟨(R u1 Z45 1),(R u85 Z1061 85),Z2045,Z3351⟩,⟨(R u79 Z334 79),(R Z1229 u96 96),(R u62 Z2343 62),Z3670⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1712,Z2551,Z3982⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1895 101),Z2855,Z4104⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1109 85),(R u57 Z2076 57),Z3428⟩,⟨Z403,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2388,Z3755⟩,⟨Z702,Z1782,(R (R Z2641 u113 113) u123 123),(R Z4019 u96 96)⟩,⟨(R (R Z934 u90 90) u114 114),(R u101 Z1937 101),Z2906,Z4137⟩⟩,⟨⟨(R u12 Z150 12),(R u85 Z1166 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3505⟩,⟨(R u12 Z470 12),(R u85 Z1475 85),Z2420,Z3854⟩,⟨(R u79 Z762 79),Z1814,Z2753,(R (R Z4042 u90 90) u114 114)⟩,⟨Z972,(R u101 Z1986 101),(R u57 Z3117 57),Z972⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1033,Z2026,(R (R (R Z3313 u96 96) u124 124) u126 126)⟩,⟨(R Z272 u5 5),Z1201,(R u37 Z2285 37),Z3635⟩,⟨(R u79 Z556 79),(R u79 Z1596 79),Z2478,(R Z3944 u90 90)⟩,⟨(R u12 Z796 12),Z1867,Z2824,(R Z4072 u96 96)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1073 85),Z2049,Z3380⟩,⟨Z353,(R u57 Z1242 57),(R Z2351 u42 42),Z3694⟩,⟨(R (R Z644 u5 5) u15 15),(R (R Z1734 u33 33) u42 42),(R (R (R Z2565 u52 52) u58 58) u178 178),(R Z3988 u96 96)⟩,⟨Z896,(R u101 (R Z1904 u69 69) 101),Z2863,Z4109⟩⟩,⟨⟨(R u65 Z118 65),(R u21 Z1131 21),(R u122 (R u106 Z2155 106) 122),Z3469⟩,⟨(R u1 Z408 1),Z1384,(R Z2404 u15 15),Z3773⟩,⟨Z715,(R Z1791 u33 33),(R Z2645 u123 123),Z4025⟩,⟨Z943,Z1957,Z2910,(R Z4144 u114 114)⟩⟩,⟨⟨(R u12 Z155 12),(R u85 Z1171 85),Z2214,Z3521⟩,⟨(R u106 Z492 106),Z1553,(R u79 Z2426 79),Z3899⟩,⟨(R u79 Z768 79),Z1822,(R u62 Z2767 62),(R Z4049 u90 90)⟩,⟨Z984,(R u101 Z1996 101),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z984⟩⟩⟩,⟨⟨⟨Z35,Z1038,Z2031,Z3319⟩,⟨Z287,Z1206,(R Z2299 u173 173),Z3645⟩,⟨(R u12 Z566 12),(R Z1601 u96 96),Z2484,Z3949⟩,⟨(R u79 Z807 79),(R u37 Z1875 37),(R Z2832 u53 53),Z4080⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1080 21),Z2053,Z3415⟩,⟨(R Z375 u136 136),Z1256,(R u106 Z2366 106),Z3706⟩,⟨Z651,(R u106 Z1756 106),Z2610,Z4000⟩,⟨Z901,(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4125 u114 114)⟩⟩,⟨⟨(R u65 Z128 65),(R u21 Z1142 21),(R u106 (R Z2165 u105 105) 106),Z3488⟩,⟨(R Z429 u137 137),(R (R Z1391 u89 89) u123 123),Z2411,Z3816⟩,⟨Z722,Z1799,Z2683,Z4030⟩,⟨Z954,(R u37 Z1961 37),(R u57 Z2925 57),Z4153⟩⟩,⟨⟨(R u12 Z161 12),Z1189,(R (R Z2220 u105 105) u123 123),Z3545⟩,⟨(R u12 Z515 12),Z1560,Z2435,(R Z3903 u96 96)⟩,⟨(R u79 Z773 79),(R (R Z1840 u44 44) u164 164),(R Z2776 u53 53),Z4055⟩,⟨Z990,(R u101 Z2000 101),Z3231,Z990⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z1014 u28 28) u52 52) u148 148),Z2018,(R (R Z3258 u123 123) u125 125)⟩,⟨Z179,Z1194,Z2254,Z3609⟩,⟨Z528,(R Z1576 u15 15),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3910 u114 114)⟩,⟨(R u12 Z788 12),Z1847,Z2806,Z4061⟩⟩,⟨⟨(R u1 Z40 1),(R u21 Z1050 21),Z2042,Z3326⟩,⟨(R Z298 u69 69),Z1221,(R u62 Z2332 62),Z3665⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z2511 u33 33) u53 53),Z3956⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1891 101),Z2849,Z4094⟩⟩,⟨⟨(R u1 Z91 1),(R u85 Z1106 85),Z2058,Z3424⟩,⟨Z400,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2383,Z3749⟩,⟨Z684,Z1773,(R (R (R Z2619 u52 52) u59 59) u179 179),Z4016⟩,⟨(R (R Z931 u90 90) u114 114),(R u101 Z1933 101),Z2896,(R Z4133 u114 114)⟩⟩,⟨⟨(R u12 Z146 12),(R u85 Z1157 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3500⟩,⟨Z459,(R u21 Z1461 21),Z2416,Z3823⟩,⟨(R u79 Z755 79),Z1811,(R (R Z2699 u114 114) u124 124),(R Z4038 u90 90)⟩,⟨Z969,(R u37 Z1974 37),(R u62 (R u57 Z3106 57) 62),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1022,Z2023,(R (R Z3263 u123 123) u125 125)⟩,⟨(R Z191 u76 76),Z1198,(R u37 Z2278 37),Z3613⟩,⟨(R u79 Z551 79),(R u79 Z1591 79),Z2469,Z3917⟩,⟨Z793,Z1861,Z2814,(R Z4069 u96 96)⟩⟩,⟨⟨(R u65 Z62 65),(R u85 Z1064 85),Z2046,Z3353⟩,⟨(R u79 Z335 79),(R Z1230 u96 96),Z2344,Z3689⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),Z1724,Z2560,(R Z3983 u90 90)⟩,⟨Z883,(R u101 Z1896 101),Z2856,Z4105⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1111 85),(R u57 Z2080 57),Z3443⟩,⟨Z404,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2390,Z3756⟩,⟨Z705,Z1785,(R (R Z2642 u113 113) u123 123),Z4021⟩,⟨Z936,(R u101 Z1938 101),Z2907,Z4140⟩⟩,⟨⟨Z151,(R u85 Z1167 85),Z2201,Z3506⟩,⟨(R u12 Z471 12),(R u85 Z1481 85),(R u79 Z2421 79),Z3866⟩,⟨(R u79 Z763 79),Z1817,(R u62 Z2764 62),(R Z4043 u90 90)⟩,⟨Z979,(R u101 Z1987 101),(R u57 Z3118 57),Z979⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1035,Z2028,(R (R (R Z3316 u96 96) u124 124) u126 126)⟩,⟨Z284,Z1202,(R u37 Z2287 37),Z3639⟩,⟨(R u79 Z557 79),Z1597,Z2481,Z3945⟩,⟨Z797,Z1868,Z2825,(R Z4074 u96 96)⟩⟩,⟨⟨(R u65 Z66 65),(R u85 (R Z1075 u69 69) 85),Z2050,Z3388⟩,⟨Z365,(R u57 Z1245 57),(R u106 Z2356 106),Z3697⟩,⟨(R u79 Z645 79),(R (R Z1737 u33 33) u42 42),(R (R Z2566 u58 58) u178 178),Z3992⟩,⟨Z897,Z1905,Z2869,Z4110⟩⟩,⟨⟨(R u65 Z125 65),(R u21 Z1133 21),(R u122 (R u106 Z2157 106) 122),Z3470⟩,⟨(R u1 Z414 1),(R Z1388 u89 89),(R Z2406 u15 15),Z3774⟩,⟨Z718,Z1796,(R (R Z2646 u113 113) u123 123),(R Z4026 u114 114)⟩,⟨Z944,Z1958,Z2911,(R Z4147 u114 114)⟩⟩,⟨⟨(R u12 Z156 12),Z1180,(R (R Z2217 u105 105) u123 123),Z3522⟩,⟨(R u106 Z503 106),Z1554,(R u79 Z2427 79),Z3900⟩,⟨(R u79 Z769 79),Z1825,(R u62 Z2768 62),(R Z4050 u96 96)⟩,⟨Z985,(R u101 Z1997 101),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z985⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1039,Z2032,Z3321⟩,⟨Z288,Z1214,(R u101 Z2304 101),Z3649⟩,⟨(R u12 Z567 12),Z1614,Z2485,Z3951⟩,⟨(R u79 Z812 79),(R u37 Z1879 37),Z2837,Z4084⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1083 21),Z2054,Z3417⟩,⟨(R Z377 u136 136),Z1296,(R u106 Z2368 106),Z3742⟩,⟨Z654,(R Z1761 u114 114),Z2613,(R Z4002 u114 114)⟩,⟨Z903,(R u37 Z1910 37),(R (R Z2882 u52 52) u184 184),Z4126⟩⟩,⟨⟨(R u65 Z129 65),(R u21 Z1143 21),Z2170,Z3489⟩,⟨(R u65 Z434 65),(R (R Z1393 u89 89) u123 123),(R u79 Z2412 79),Z3817⟩,⟨Z723,Z1800,Z2692,Z4033⟩,⟨Z956,(R u37 Z1969 37),(R u57 Z2926 57),Z4155⟩⟩,⟨⟨Z164,Z1190,(R Z2221 u123 123),Z3546⟩,⟨(R u12 Z516 12),Z1562,Z2437,Z3905⟩,⟨(R u79 Z774 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2795,Z4056⟩,⟨Z992,Z2009,(R (R (R Z3232 u59 59) u64 64) u191 191),Z992⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R Z1015 u28 28) u52 52) u148 148),Z2019,(R (R Z3259 u123 123) u125 125)⟩,⟨Z180,Z1195,(R u106 Z2260 106),Z3610⟩,⟨Z532,(R Z1577 u15 15),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3911⟩,⟨(R u12 Z789 12),Z1849,Z2811,Z4064⟩⟩,⟨⟨(R u1 Z43 1),(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2043,Z3327⟩,⟨(R (R Z326 u5 5) u15 15),Z1224,Z2333,Z3666⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R u101 (R u65 Z1692 65) 101),Z2547,Z3957⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1892 101),Z2850,Z4096⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1107 85),Z2059,Z3425⟩,⟨Z401,Z1341,Z2385,Z3752⟩,⟨(R (R Z692 u30 30) u142 142),Z1774,Z2630,(R Z4017 u90 90)⟩,⟨(R Z932 u114 114),(R u101 Z1935 101),Z2902,Z4134⟩⟩,⟨⟨Z148,(R u85 Z1158 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3501⟩,⟨(R u12 Z460 12),(R u21 Z1462 21),(R u79 Z2417 79),Z3824⟩,⟨(R u79 Z759 79),Z1812,(R u101 (R u85 Z2736 85) 101),(R Z4040 u90 90)⟩,⟨Z970,(R Z1983 u167 167),(R u62 (R u57 Z3111 57) 62),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1028,Z2024,Z3298⟩,⟨Z247,Z1199,(R u37 Z2281 37),Z3632⟩,⟨Z554,Z1592,Z2473,Z3942⟩,⟨(R u12 Z794 12),Z1865,Z2815,(R Z4070 u96 96)⟩⟩,⟨⟨(R u65 Z63 65),(R u85 Z1068 85),Z2047,Z3357⟩,⟨(R u79 Z346 79),(R Z1232 u96 96),(R u62 Z2345 62),Z3690⟩,⟨(R (R Z639 u5 5) u15 15),Z1725,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3984 u90 90)⟩,⟨Z894,(R u101 Z1898 101),Z2859,(R Z4106 u114 114)⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1112 85),(R (R Z2086 u33 33) u42 42),Z3445⟩,⟨Z405,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3765⟩,⟨Z706,(R Z1787 u33 33),(R Z2643 u113 113),Z4022⟩,⟨Z941,(R u101 Z1940 101),Z2908,(R Z4141 u114 114)⟩⟩,⟨⟨(R u12 Z152 12),(R u85 Z1168 85),Z2203,Z3517⟩,⟨(R u12 Z473 12),(R u85 Z1487 85),(R u79 Z2424 79),Z3868⟩,⟨(R u79 Z764 79),Z1818,Z2765,(R Z4045 u90 90)⟩,⟨Z982,(R u101 Z1988 101),(R u62 Z3166 62),Z982⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1036,Z2029,Z3317⟩,⟨Z285,Z1203,(R u37 Z2290 37),Z3641⟩,⟨Z558,(R u79 Z1598 79),Z2482,(R Z3946 u96 96)⟩,⟨(R Z801 u15 15),Z1869,(R Z2829 u53 53),(R Z4075 u96 96)⟩⟩,⟨⟨(R u65 Z67 65),Z1076,Z2051,Z3390⟩,⟨Z370,(R u57 Z1248 57),Z2359,Z3701⟩,⟨(R u79 Z647 79),(R u106 Z1749 106),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3994⟩,⟨Z898,(R u37 Z1906 37),Z2875,Z4113⟩⟩,⟨⟨(R u65 Z126 65),(R u21 Z1140 21),(R u122 (R u106 Z2159 106) 122),Z3471⟩,⟨(R u1 Z417 1),(R (R Z1389 u89 89) u123 123),(R Z2408 u15 15),Z3810⟩,⟨Z719,Z1797,Z2679,Z4027⟩,⟨Z945,(R u37 Z1959 37),(R u57 Z2923 57),Z4149⟩⟩,⟨⟨(R u12 Z158 12),Z1182,(R Z2218 u105 105),Z3524⟩,⟨(R (R Z506 u76 76) u90 90),Z1557,(R u79 Z2428 79),(R Z3901 u90 90)⟩,⟨(R u79 Z771 79),Z1831,(R u62 Z2770 62),Z4052⟩,⟨Z988,(R u101 Z1998 101),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z988⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1040,Z2033,Z3322⟩,⟨Z289,Z1215,(R u101 Z2317 101),Z3651⟩,⟨(R u12 Z570 12),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2486,Z3952⟩,⟨Z818,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2838,Z4086⟩⟩,⟨⟨Z87,(R u85 Z1103 85),Z2055,Z3418⟩,⟨Z391,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2370,Z3745⟩,⟨(R u79 Z656 79),Z1765,(R (R (R Z2615 u52 52) u59 59) u179 179),Z4004⟩,⟨Z904,(R u37 Z1911 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1144 21),Z2181,Z3491⟩,⟨(R u65 Z437 65),(R (R (R (R Z1443 u76 76) u90 90) u96 96) u124 124),Z2413,Z3818⟩,⟨(R u79 Z751 79),Z1801,(R (R Z2694 u114 114) u124 124),(R Z4034 u90 90)⟩,⟨Z957,(R u37 Z1970 37),(R u57 Z2927 57),Z4161⟩⟩,⟨⟨Z173,Z1191,(R (R Z2222 u105 105) u123 123),Z3551⟩,⟨(R u12 Z520 12),Z1566,Z2439,Z3906⟩,⟨(R u79 Z775 79),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R Z2801 u114 114) u126 126),(R Z4057 u114 114)⟩,⟨Z1001,Z2011,(R (R (R Z3233 u59 59) u64 64) u191 191),Z1001⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
