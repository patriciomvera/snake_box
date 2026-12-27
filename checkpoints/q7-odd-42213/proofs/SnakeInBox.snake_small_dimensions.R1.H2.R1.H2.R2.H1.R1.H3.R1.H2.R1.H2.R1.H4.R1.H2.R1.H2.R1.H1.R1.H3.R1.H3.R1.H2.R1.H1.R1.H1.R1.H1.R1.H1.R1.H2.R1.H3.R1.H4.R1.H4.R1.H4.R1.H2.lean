import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1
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
private def s2539998 : Store4 := (node (node (node (node (node (lf 57349) (lf 11879702671) (lf 16980386013) (lf 3195173)) (node (lf 11611021453) (lf 8254890043) (lf 468430992672604198) (lf 83572547584016)) (node (lf 972861642219094152) (lf 57179973926980) (lf 132507192058063) (lf 126455917625396)) (node (lf 127004935774343) (lf 7583965201) (lf 17114816699) (lf 127004935774343))) (node (node (lf 1089541) (lf 16174686383) (lf 17114603743) (lf 3178813)) (node (lf 936845489248256136) (lf 1548469) (lf 8121098345) (lf 10201096216)) (node (lf 120958896783500) (lf 1925327) (lf 62129722499121) (lf 16643981379)) (node (lf 15637815465) (lf 14832836757) (lf 69827243532351) (lf 15637815465))) (node (node (lf 4764803079) (lf 483379) (lf 53332622934096) (lf 3195211)) (node (lf 1243022085866012676) (lf 2089151) (lf 876643) (lf 1335363)) (node (lf 303139) (lf 15906480325) (lf 1007715) (lf 136354877866086)) (node (lf 1532079) (lf 135254427353238) (lf 141304358969569) (lf 1532079))) (node (node (lf 2751537159) (lf 3422871575) (lf 15235326117) (lf 3195235)) (node (lf 1677910023) (lf 1859779) (lf 139104396091565) (lf 17046683683)) (node (lf 11342749829) (lf 14027448463) (lf 2089207) (lf 139654889193596)) (node (lf 11611185293) (lf 14967087323) (lf 3252619) (lf 11611185293)))) (node (node (node (lf 286739) (lf 16040452239) (lf 16980353229) (lf 3211559)) (node (lf 11745239183) (lf 12550824091) (lf 9076870068535266394278) (lf 13087408144)) (node (lf 1794203) (lf 57179973910536) (lf 132507191861423) (lf 136351522422836)) (node (lf 26940786663461) (lf 132505178595473) (lf 68726792364093) (lf 26940786663461))) (node (node (lf 2483200005) (lf 132503030833321) (lf 17114587355) (lf 3244351)) (node (lf 5570207763) (lf 2072765) (lf 16175145191) (lf 10201423896)) (node (lf 12819062935) (lf 1679437) (lf 508967238012370992) (lf 17046683715)) (node (lf 483373) (lf 14765719700) (lf 69827176415294) (lf 483373))) (node (node (lf 10134560903) (lf 12550824083) (lf 123709890961617) (lf 3342667)) (node (lf 1220755) (lf 2105535) (lf 1925347) (lf 15435874339)) (node (lf 1351843) (lf 15906480269) (lf 67076786634802) (lf 16108052592)) (node (lf 1053944579064430754) (lf 1777817) (lf 17249050873) (lf 1053944579064430754))) (node (node (lf 22541666230281) (lf 3355754518) (lf 129757943185604) (lf 3309933)) (node (lf 10268893319) (lf 13758931077) (lf 1957999) (lf 13087604776)) (node (lf 1368103) (lf 16040845519) (lf 16712016089) (lf 1368103)) (node (lf 8707709976289488437388) (lf 1810525) (lf 3350935) (lf 8707709976289488437388)))) (node (node (node (lf 1335429) (lf 62125695672361) (lf 1826911) (lf 3195179)) (node (lf 13892706439) (lf 68723570860085) (lf 9076870067985174806694) (lf 131951059927056)) (node (lf 12684845205) (lf 876635) (lf 9372026984762366017710) (lf 15033983072)) (node (lf 468400752277372936) (lf 132506252353681) (lf 68726725247036) (lf 468400752277372936))) (node (node (lf 11074084997) (lf 11879653521) (lf 1827023) (lf 3195205)) (node (lf 12013707411) (lf 1564735) (lf 132506789404841) (lf 138548666662936)) (node (lf 122056126677134) (lf 6241755205) (lf 141303419363537) (lf 15772418144)) (node (lf 876591) (lf 14967054535) (lf 9445881521099734106334) (lf 876591))) (node (node (lf 11208417415) (lf 33538661720085) (lf 1153045214564942040) (lf 3342675)) (node (lf 10268876933) (lf 140750240579760) (lf 68727060930605) (lf 1335403)) (node (lf 1351717) (lf 6376005711) (lf 2056419) (lf 16913358972)) (node (lf 7315267629) (lf 16711950553) (lf 17249018097) (lf 7315267629))) (node (node (lf 84122371432583) (lf 2039989) (lf 129757942939812) (lf 3244399)) (node (lf 18143619768341) (lf 6912794631) (lf 69826572574799) (lf 15771959336)) (node (lf 6912548903) (lf 6510223439) (lf 8389615707) (lf 6912548903)) (node (lf 7449485359) (lf 1567320846287716428) (lf 3277077) (lf 7449485359)))) (node (node (node (lf 1597575) (lf 11879702697) (lf 1576329145188302926) (lf 3326251)) (node (lf 79724190736521) (lf 12685107381) (lf 62129454243881) (lf 10200834072)) (node (lf 14832279693) (lf 1794253) (lf 1974385) (lf 1597547)) (node (lf 128104984289447) (lf 1080987069898670224) (lf 1153060609606779068) (lf 128104984289447))) (node (node (lf 13221666949) (lf 1466419) (lf 53332690051153) (lf 3162439)) (node (lf 1220629) (lf 1564859) (lf 1117024664621465768) (lf 12080021539)) (node (lf 53328528744465) (lf 14832771277) (lf 9445818464107210014896) (lf 139653010145376)) (node (lf 1417379) (lf 16577716423) (lf 9445881518900173848766) (lf 1417379))) (node (node (lf 1122313) (lf 32988905898004) (lf 1859683) (lf 3277151)) (node (lf 1482901) (lf 680003) (lf 16980517101) (lf 16643981347)) (node (lf 10773132750418740527108) (lf 7449862223) (lf 17114800375) (lf 138554572243056)) (node (lf 7315365933) (lf 6241869907) (lf 3162371) (lf 7315365933))) (node (node (lf 92919001391241) (lf 136351522816152) (lf 56631493189671) (lf 3342703)) (node (lf 17593863946260) (lf 127007486173319) (lf 110620845065368920025317422) (lf 139649252048936)) (node (lf 6912532487) (lf 5436448785) (lf 17114833147) (lf 6912532487)) (node (lf 4228243471) (lf 16980353243) (lf 3178785) (lf 4228243471))))) (node (node (node (node (lf 155653) (lf 16040468655) (lf 1843421) (lf 3227941)) (node (lf 13758505101) (lf 8254906427) (lf 495453140528185382) (lf 10939924496)) (node (lf 155037179535378) (lf 43985163288584) (lf 132507192058031) (lf 12080472116)) (node (lf 127005338427527) (lf 62128917192721) (lf 16846119099) (lf 127005338427527))) (node (node (lf 1409359877) (lf 132503030849681) (lf 1843423) (lf 3309885)) (node (lf 936845489248239752) (lf 16980091061) (lf 66528037642281) (lf 13087473688)) (node (lf 990895282450497676) (lf 1794243) (lf 508967238281003088) (lf 16644595832)) (node (lf 15637749897) (lf 14564237461) (lf 69826438225983) (lf 15637749897))) (node (node (lf 2617434119) (lf 417811) (lf 53332622934048) (lf 3244363)) (node (lf 10268876947) (lf 17114325179) (lf 1007723) (lf 1597603)) (node (lf 319523) (lf 13758931085) (lf 1007699) (lf 138553901154406)) (node (lf 1925295) (lf 135254830006422) (lf 17249067257) (lf 1925295))) (node (node (lf 1140924421) (lf 4228177943) (lf 15906709701) (lf 3228003)) (node (lf 1252013892092182534) (lf 1613893) (lf 16980484301) (lf 17046986878)) (node (lf 12148121765) (lf 14966972615) (lf 2023655) (lf 12148121765)) (node (lf 15906218149) (lf 16846135515) (lf 3260675) (lf 15906218149)))) (node (node (node (lf 9518817198302440767492) (lf 8781505959783715618958) (lf 1810637) (lf 3227943)) (node (lf 13892722831) (lf 16845856923) (lf 8781695141208057757862) (lf 123154966773776)) (node (lf 14698111123) (lf 745549) (lf 140203773452495) (lf 138550545711156)) (node (lf 22542605918217) (lf 132506252353741) (lf 68727664902236) (lf 22542605918217))) (node (node (lf 4630683653) (lf 11879686289) (lf 1827035) (lf 3277119)) (node (lf 5570224147) (lf 12685058221) (lf 16712016103) (lf 15771828248)) (node (lf 12819062927) (lf 5436448837) (lf 508966138500743216) (lf 17047249022)) (node (lf 876589) (lf 14497120404) (lf 69826371108926) (lf 876589))) (node (node (lf 13355786375) (lf 837768498751226002) (lf 141302345474257) (lf 3162451)) (node (lf 12147925139) (lf 1548465) (lf 2056427) (lf 15436374118)) (node (lf 1368227) (lf 8707854109071898083468) (lf 2056439) (lf 16643981419)) (node (lf 1417261) (lf 16711950553) (lf 17249050865) (lf 1417261))) (node (node (lf 1677860873) (lf 4161060886) (lf 129757943185572) (lf 3342701)) (node (lf 1237139) (lf 1613957) (lf 69826572574823) (lf 123156577386536)) (node (lf 3154452519) (lf 14966972559) (lf 1153058410315186392) (lf 3154452519)) (node (lf 1433647) (lf 68725987057755) (lf 3178773) (lf 1433647)))) (node (node (node (lf 1597573) (lf 62125695639569) (lf 69825498701915) (lf 3244331)) (node (lf 1187857) (lf 68723570810925) (lf 1908841) (lf 136349106503696)) (node (lf 12684845197) (lf 12175328519692063703106) (lf 8855513644349823500462) (lf 15435874371)) (node (lf 468400752277356552) (lf 1080987069898670284) (lf 141304224768237) (lf 468400752277356552))) (node (node (lf 13221568645) (lf 16174686377) (lf 2089183) (lf 3227973)) (node (lf 12013723795) (lf 8523341883) (lf 16712081641) (lf 139648178307096)) (node (lf 122058542629014) (lf 7315497029) (lf 141303419347177) (lf 131956428636256)) (node (lf 483363) (lf 16577716441) (lf 9445881521099734106302) (lf 483363))) (node (node (lf 13355901063) (lf 32988906012708) (lf 1153045214564942032) (lf 3178845)) (node (lf 12147957909) (lf 1597507) (lf 62129722466349) (lf 1925283)) (node (lf 29140078370853) (lf 7449747535) (lf 2056371) (lf 17046683755)) (node (lf 4094009381) (lf 15101272217) (lf 17249018081) (lf 4094009381))) (node (node (lf 92918464454791) (lf 1384601) (lf 1892455) (lf 3260783)) (node (lf 13745439023113) (lf 12027736546106338197510) (lf 69826572574767) (lf 131952670539816)) (node (lf 56627600613383) (lf 62128917192783) (lf 8389615675) (lf 56627600613383)) (node (lf 4228243495) (lf 15101305051) (lf 3211543) (lf 4228243495)))) (node (node (node (lf 1335443) (lf 97318524493969) (lf 15101321435) (lf 3178801)) (node (lf 792713258540826760) (lf 1548475) (lf 8121032807) (lf 10939990040)) (node (lf 103364428988556) (lf 1925325) (lf 62129856946257) (lf 1925315)) (node (lf 11879653541) (lf 1080987069898653840) (lf 1139548160517701820) (lf 11879653541))) (node (node (lf 13221798021) (lf 434227) (lf 53332690051105) (lf 3211591)) (node (lf 29138736029715) (lf 17114325179) (lf 1925227) (lf 12080930868)) (node (lf 158331889188880) (lf 15906513101) (lf 8892402629997261095088) (lf 15435915366)) (node (lf 1532077) (lf 135254830153926) (lf 9408965512754617893054) (lf 1532077))) (node (node (lf 1140924423) (lf 103915996995749) (lf 13060772241828601151522) (lf 3318163)) (node (lf 12147925125) (lf 811075) (lf 16175177933) (lf 16644333688)) (node (lf 95119098552453) (lf 14027448519) (lf 16712130791) (lf 139654083887216)) (node (lf 11879686309) (lf 8255152219) (lf 3187075) (lf 11879686309))) (node (node (lf 756683911430455428) (lf 1531963) (lf 61029808136231) (lf 3252619)) (node (lf 13745371906056) (lf 15503777927) (lf 110621361578709332567638062) (lf 12080144436)) (node (lf 88859811084653856798556166) (lf 62128917192781) (lf 16980599003) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 1810651) (lf 3211553) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 15101305037) (lf 3309861)) (node (lf 918828891648401540) (lf 4501284810151336230938) (lf 131407277777095) (lf 92368640737296)) (node (lf 1269907) (lf 57179302821896) (lf 140203907735759) (lf 15772057652)) (node (lf 783718705347707014) (lf 132506252353743) (lf 9372081034554964132026) (lf 783718705347707014))) (node (node (lf 2483101701) (lf 11879686313) (lf 15101321423) (lf 3326269)) (node (lf 1204243) (lf 1548461) (lf 7584161833) (lf 123155503644696)) (node (lf 120958896734348) (lf 1925339) (lf 508967238281003056) (lf 16912449603)) (node (lf 8560081976655523119240) (lf 14832672917) (lf 69827176546398) (lf 8560081976655523119240))) (node (node (lf 4764917767) (lf 12550840499) (lf 53332622835744) (lf 3260747)) (node (lf 10268876947) (lf 17114325167) (lf 1941739) (lf 15033172003)) (node (lf 417827) (lf 15906611405) (lf 1007667) (lf 139653412798566)) (node (lf 1532067) (lf 1843417) (lf 17249067249) (lf 1532067))) (node (node (lf 1677795333) (lf 4161159206) (lf 15637979301) (lf 3178861)) (node (lf 10268893331) (lf 1459208065340948484) (lf 16980484269) (lf 98967321215016)) (node (lf 12148056197) (lf 16040714439) (lf 2039929) (lf 12148056197)) (node (lf 15906349229) (lf 16846151899) (lf 3293443) (lf 15906349229)))) (node (node (node (lf 1106053) (lf 1450033) (lf 2072797) (lf 3309863)) (node (lf 113811198713999) (lf 9224227824150620029082) (lf 9076843046387410583718) (lf 126453501706256)) (node (lf 14698373275) (lf 745551) (lf 140203773452463) (lf 139650057355316)) (node (lf 468400752277372964) (lf 123709085556881) (lf 68727664902204) (lf 468400752277372964))) (node (node (lf 4630814725) (lf 16174686381) (lf 17114587355) (lf 3350935)) (node (lf 10134659219) (lf 16980091061) (lf 15638257833) (lf 131951596797976)) (node (lf 14966546575) (lf 6241787981) (lf 141303419363565) (lf 126458870415456)) (node (lf 385059) (lf 14765555860) (lf 141304358985967) (lf 385059))) (node (node (lf 10134610055) (lf 1482805) (lf 9445746397716005191888) (lf 3227987)) (node (lf 10268876933) (lf 2105533) (lf 1941613) (lf 876579)) (node (lf 1466531) (lf 1695823) (lf 2023651) (lf 16644923512)) (node (lf 3288703013) (lf 15101272217) (lf 17249050849) (lf 3288703013))) (node (node (lf 2751602697) (lf 1482921) (lf 127558517031076) (lf 3162479)) (node (lf 1237127) (lf 1630279) (lf 62129856897103) (lf 126455112319016)) (node (lf 56628003282983) (lf 8781650092566125265038) (lf 2056315) (lf 56628003282983)) (node (lf 3288719399) (lf 68725987057741) (lf 3195157) (lf 3288719399)))) (node (node (node (lf 1204359) (lf 11215841098488869093392) (lf 69825498701903) (lf 3260715)) (node (lf 44533509529617) (lf 1423171021246464044) (lf 66528037642343) (lf 138548129792016)) (node (lf 14832328845) (lf 1695949) (lf 9372026984762365821102) (lf 15436636262)) (node (lf 97318121824421) (lf 1008921229322190992) (lf 1153060609606910172) (lf 97318121824421))) (node (node (lf 13221601413) (lf 132503030800529) (lf 17114587343) (lf 3293509)) (node (lf 12013756563) (lf 8523341871) (lf 16175145129) (lf 11274616867)) (node (lf 122058542629006) (lf 7315628109) (lf 141303419347153) (lf 136354475212896)) (node (lf 10994736881380318609442) (lf 14564253847) (lf 9445881521099733975230) (lf 10994736881380318609442))) (node (node (lf 13356032135) (lf 32988906012692) (lf 1153045214564909264) (lf 3277149)) (node (lf 12147925125) (lf 565315) (lf 13429734148749316948012) (lf 16107044899)) (node (lf 29139809902597) (lf 6375989319) (lf 1859763) (lf 17047576702)) (node (lf 3020201997) (lf 1794139) (lf 17248952545) (lf 3020201997))) (node (node (lf 84122371432581) (lf 2039977) (lf 61029808365639) (lf 3285391)) (node (lf 18143619768329) (lf 15503843527) (lf 69826438291535) (lf 136350717116456)) (node (lf 3154436103) (lf 6510223437) (lf 8523833435) (lf 3154436103)) (node (lf 3154436111) (lf 139103322218715) (lf 3227927) (lf 3154436111)))) (node (node (node (lf 1597587) (lf 132503030849705) (lf 15101321435) (lf 3211569)) (node (lf 936828446616682632) (lf 16980091067) (lf 66527500754985) (lf 92369177608216)) (node (lf 120956615032972) (lf 1695939) (lf 62129856946225) (lf 16107044931)) (node (lf 11342749833) (lf 1522266157645053970) (lf 1153060608667254972) (lf 11342749833))) (node (node (lf 7231862348606289805445) (lf 3959857203) (lf 53332689952801) (lf 3227975)) (node (lf 29138736029701) (lf 1564847) (lf 893035) (lf 548899)) (node (lf 158336117121040) (lf 14027432077) (lf 9445818464107209818288) (lf 15772467302)) (node (lf 1925293) (lf 122060287819926) (lf 141304359002353) (lf 1925293))) (node (node (lf 22541666164743) (lf 846776247694688404) (lf 1892579) (lf 3342687)) (node (lf 1237015) (lf 1614019) (lf 16175177901) (lf 16912449571)) (node (lf 11611218085) (lf 14966989007) (lf 2040055) (lf 138555109113976)) (node (lf 15906250925) (lf 6241869851) (lf 3195139) (lf 15906250925))) (node (node (lf 756688309476966532) (lf 4228358203) (lf 495453140528414790) (lf 3187075)) (node (lf 17593863946248) (lf 1035941177349128326) (lf 110621361574202983892762670) (lf 13087703092)) (node (lf 96218610196615) (lf 7584096337) (lf 16980598971) (lf 96218610196615)) (node (lf 4058562945784431820814) (lf 16980353243) (lf 3293473) (lf 4058562945784431820814))))) (node (node (node (node (lf 286727) (lf 16040583343) (lf 16980386013) (lf 3326245)) (node (lf 9731956871) (lf 12819341499) (lf 9076870068535266394310) (lf 98965710602256)) (node (lf 1532059) (lf 57179973926920) (lf 140203907735727) (lf 131953475846196)) (node (lf 1384489) (lf 123709085573265) (lf 2072701) (lf 1384489))) (node (node (lf 4630585349) (lf 97318390276241) (lf 17114603743) (lf 3211583)) (node (lf 1543675923) (lf 16980091053) (lf 8121032745) (lf 126454038577176)) (node (lf 10403111055) (lf 1053962173398220994) (lf 4169459615997977296944) (lf 16913031292)) (node (lf 385069) (lf 14765719748) (lf 69827176546366) (lf 385069))) (node (node (lf 4765048839) (lf 12148170899) (lf 53332488618016) (lf 3293515)) (node (lf 12147925139) (lf 1564849) (lf 1958123) (lf 15033720928)) (node (lf 811043) (lf 14832738445) (lf 811059) (lf 16107044971)) (node (lf 1925307) (lf 2040025) (lf 17249067233) (lf 1925307))) (node (node (lf 2751537157) (lf 4161159190) (lf 15906414757) (lf 3244397)) (node (lf 1253527) (lf 1679557) (lf 9298240007368015970476) (lf 11274838056)) (node (lf 6641602578041397330052) (lf 13893165199) (lf 16712130793) (lf 6641602578041397330052)) (node (lf 15906218125) (lf 1126021967399051418) (lf 3326211) (lf 15906218125)))) (node (node (node (lf 1204357) (lf 62125695688745) (lf 16980353229) (lf 3162411)) (node (lf 11745222791) (lf 1548349) (lf 9076870068535266164902) (lf 15771762704)) (node (lf 12550627475) (lf 876623) (lf 131407143362735) (lf 15033172035)) (node (lf 468396903785332744) (lf 132505178579089) (lf 68727664771132) (lf 468396903785332744))) (node (node (lf 10000343173) (lf 132503030833297) (lf 17114587343) (lf 3178821)) (node (lf 10403094675) (lf 16980091053) (lf 136905372803303) (lf 136349643374616)) (node (lf 104463940632718) (lf 7315529805) (lf 132507192107217) (lf 15033262176)) (node (lf 483375) (lf 120960776175764) (lf 141304358953199) (lf 483375))) (node (node (lf 13355835527) (lf 33538661834773) (lf 1013431976714764496) (lf 3277139)) (node (lf 1253525) (lf 2105521) (lf 68727060930637) (lf 1925155)) (node (lf 1859747) (lf 5436465223) (lf 2023603) (lf 16912449643)) (node (lf 4094042157) (lf 16711884953) (lf 141303956250849) (lf 4094042157))) (node (node (lf 2751668233) (lf 1482905) (lf 129757540286628) (lf 3211631)) (node (lf 1253401) (lf 6912860231) (lf 62129856897071) (lf 11275165736)) (node (lf 2751782919) (lf 1712209) (lf 8523849851) (lf 2751782919)) (node (lf 4228259887) (lf 1567305453124927564) (lf 3227925) (lf 4228259887)))) (node (node (node (lf 1335431) (lf 11216124826914795126800) (lf 1576312652513886286) (lf 3309867)) (node (lf 2951695242168969035784) (lf 1423205656064114732) (lf 7584161895) (lf 139647641436176)) (node (lf 14832607387) (lf 1679555) (lf 9372022478413690945710) (lf 1925187)) (node (lf 11879653543) (lf 1080978823360118928) (lf 1153060609606910140) (lf 11879653543))) (node (node (lf 11074183301) (lf 16174686353) (lf 1843297) (lf 3342661)) (node (lf 801725406134829203) (lf 1432213954964701230) (lf 16712016041) (lf 11275624488)) (node (lf 122058542596238) (lf 14027432133) (lf 9445818464107210014928) (lf 138553498501216)) (node (lf 1433773) (lf 16577667223) (lf 9445881521099197104318) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 29140413874196) (lf 1153045214430691536) (lf 3211615)) (node (lf 1220741) (lf 581699) (lf 13429788191944845393964) (lf 16107462768)) (node (lf 10773096719422698307588) (lf 7449731143) (lf 137455464104114) (lf 136355548954736)) (node (lf 7315234853) (lf 6376104027) (lf 9482770506747171700960) (lf 7315234853))) (node (node (lf 92918464454789) (lf 2039961) (lf 61029808365607) (lf 3309935)) (node (lf 18143619751945) (lf 13893165191) (lf 69826438291503) (lf 138549740404776)) (node (lf 6912598055) (lf 7583965261) (lf 8523833403) (lf 6912598055)) (node (lf 7449468967) (lf 15101305051) (lf 3244315) (lf 7449468967)))) (node (node (node (lf 873787397950718084) (lf 11879702673) (lf 15101321423) (lf 3260721)) (node (lf 936845489248256140) (lf 16980091067) (lf 7047274537) (lf 98966247473176)) (node (lf 120958896783508) (lf 1794255) (lf 62129856716849) (lf 16107724912)) (node (lf 15637749925) (lf 14832836805) (lf 2089087) (lf 15637749925))) (node (node (lf 1105927) (lf 3557187603) (lf 53332555735073) (lf 3162443)) (node (lf 1243006692703223812) (lf 17114325167) (lf 909419) (lf 1597475)) (node (lf 1335331) (lf 14832738501) (lf 9445818463007429755056) (lf 131956831289446)) (node (lf 1433763) (lf 135254830153878) (lf 17249067261) (lf 1433763))) (node (node (lf 1677795335) (lf 4228276247) (lf 15638225061) (lf 3162467)) (node (lf 1677910035) (lf 1630403) (lf 139104396091597) (lf 16912769148)) (node (lf 12148088997) (lf 16040730831) (lf 17114783975) (lf 139654620758136)) (node (lf 12684992677) (lf 6376087635) (lf 3227907) (lf 12684992677))) (node (node (lf 9731940485) (lf 4094124083) (lf 495453140528414758) (lf 3219847)) (node (lf 17593863929864) (lf 5436399625) (lf 140203907735783) (lf 123157382692916)) (node (lf 127005338443943) (lf 6510223377) (lf 17114816731) (lf 127005338443943)) (node (lf 11879702695) (lf 15101305037) (lf 3178789) (lf 11879702695))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16a23b1c40d0b35 0x78408d47658ade 0xafc0e441df83be 0x150c2d442bf8576) (w 0x1da61a180848ecf 0x1dae2b0842f0775 0x1db6240854704d1 0x6d415a816b04c9)) (q (w 0x17842ff861302ae 0x2c2ec85df0bb6 0x1dc626c85948edf 0x1ac07e47738af6) (w 0x1dde2a282668eeb 0x1de6212841d064d 0xea401c80c9003d 0x8ec133477b874e))) (q (q (w 0x1dfe2bc85948efb 0x1e060738561077d 0x1e0e38384d90e15 0x7223c2c54b0b29) (w 0x16623c3c2b9057a 0x1d823c4c5790b7e 0x19023c5c5c30b92 0x9cc37a478d8cfe)) (q (w 0xf4c375478f84ee 0x1e46151878887a7 0x1e4e21385c708a1 0x16d23cac4950a51) (w 0x16fc3af47978582 0x1aba3c5c78b0eba 0x1e663c7869d04ea 0x165a3cdc423077d)))) (q (q (q (w 0x17cc071479d8af2 0x1e8611281c88f3f 0x7d60fc81f504c9 0x16720fcc23b04ad) (w 0x154c2cb47a389b2 0x185c32d86468f4b 0x16623d3c1b50626 0x17a430c47a98546)) (q (w 0x15f40e44619836a 0x1e0621987808f57 0x18a42fac67b0be9 0x1eb620683a88c53) (w 0x1ebe1fd840b064d 0x1c8e36d8723003d 0x1ec620784df0b39 0xef23d9c105003d))) (q (q (w 0x15d42d447b58846 0x185e30b81b48f6f 0x4c23dcc4eb0b55 0xcfc19347bb8212) (w 0x115422b836307c2 0x1efe08583e68f7b 0x9c40c281c10495 0x1dea3e0c14b04ea)) (q (w 0x1334235477b8f5e 0x1f0e03f809a8f5f 0x163a3e2c2eb0755 0xcec23447c78ade) (w 0x160c2ab47c9866e 0x1f3617183008f97 0x9923e7c2b104c9 0x15e42d847d18476))))) (q (q (q (q (w 0x1f5606e81368fa7 0x177a3ebc06d0d01 0x1f6600586130cf6 0x11a423681e309cd) (w 0x1f76016818e8fb7 0x9a23efc5530b75 0x8ec12947e182d2 0x1f9608483e68fc7)) (q (w 0x1f9e08483fd07cd 0x7223f4c0830139 0x11aa14fc29f055e 0x17a42f347eb82be) (w 0x17a62b7858a8bcf 0x155a3f6c37d0881 0xb8c23647ef8af6 0x1fce2a282648fe3))) (q (q (w 0x111a3fac37d0889 0xf1c2b547f786fa 0x7fc0cb81848ff3 0x7fe2c081c8832f) (w 0x12943fdc37d060d 0xbb43ffc06f0ffb 0x200e11d82689003 0x642402c4d10b19)) (q (w 0x37407e4807894a 0x202e1c184449013 0x177e2f085df0015 0x162a2f0c139088d) (w 0x199426a480d8666 0x203e189863f0bb6 0x482408c17f0391 0x1f640da4813820e)))) (q (q (q (w 0x205603783068fb3 0x1bca40bc37d0bc1 0x5443f848198fee 0x206e11d82548fe3) (w 0x20762c082490aad 0x6d240fc37d0601 0x151c13246138c26 0x190e32183129043)) (q (w 0xa6615582990391 0x1ea63d4855304b9 0x208e2bf842d0fc9 0x1f23e0c7c10aad) (w 0x2d412540318062 0x209604081e8816b 0x1a12413c4e50b35 0x16a2414c06f00d6))) (q (q (w 0x1764005482b8a8a 0x41409945d98bb6 0x7fe26581fe8bb7 0xc9a416c0e101f9) (w 0x15e42d9482f8212 0x65e0a581969063 0xea2419c0bd01fd 0x11b241ac0b907d2)) (q (w 0x70c3bd483785d6 0x52c16f8275030a 0x1dee17a83c700aa 0x27a41cc105023d) (w 0x15142c7483b8102 0xd141d3483d84aa 0x47c03f87b2907f 0x1ece1d1839f024a)))))) (q (q (q (q (q (w 0x1112420c22f013d 0xb0c2dd484386fe 0x211e084811e908b 0xa2e14582890aad) (w 0x212626882930b19 0x1064189878d0cad 0x21162c088448f1b 0x20ba425c55b0ad5)) (q (w 0x1de409b813306ce 0x1bc403477985be 0x11b41a0846a900f 0x21360378190905f) (w 0x1232427c4eb0b49 0x21462ad84ab08ba 0xeea429c41f0775 0xa940e448558836))) (q (q (w 0xb8c237429b8536 0x2166259870690af 0x1452318c67f0c61 0x13dc3d3485b86ca) (w 0x5c4241485d89ea 0x21862a0847c90bf 0x1152431c56f0b49 0x107c22a48658846)) (q (w 0xfdc2284867870a 0x21ae23283aa90d3 0xa32436c3810611 0xf141df486f820e) (w 0x21ce083811e90e3 0x165a43ac4cd08dd 0x12a429c487789b2 0x21ee06983aa90f3)))) (q (q (q (w 0xc2243ec4eb10c5 0x179c005487f85c6 0x12a42b1848c8bcf 0x1b4184488188ba) (w 0x221604380a09107 0x16ca443c4eb0a49 0x1174243488983fe 0x223627484909117)) (q (w 0x169a447c0330755 0x141c0ff48918ade 0x11ba283c5b90b6a 0xb0c2da48938aa2) (w 0x16e244ac1ff0392 0x1da22dbc5b70a96 0x53412545b9806a 0x161626585848497))) (q (q (w 0x144a28bc4c70a2d 0x131c2884513898e 0xbf616f82fc8a23 0x14520c2c14b0309) (w 0x13142734515898e 0x59e0a4816689cf 0x2d23b4c55d0ff1 0xf2443d40b58512)) (q (w 0x1fe6263885a8513 0x135226bc4bd09ad 0x50c0bd44d5897a 0xe7616c839c82f7) (w 0xbca172c2d505c9 0x12fc27d42f385ae 0x13f625f84fc89f7 0x116a27cc4bf09f1))))) (q (q (q (q (w 0x5040ab445b8982 0x5660a0815882af 0x21723dec2dd0f79 0xb743d9485b897e) (w 0x1dbe0a0876e8f67 0x2a2f2c5e50015 0x178c00545dd8bba 0x178e30781b48017)) (q (w 0x6d2307c6110369 0x18fc18941b58c2a 0x185632083128c23 0xc4a31fc6450625) (w 0x192418946418c8e 0x1916326839c8627 0xe72323c64f0739 0x192c1ce46498ca2))) (q (q (w 0x192e331845a873b 0x116a326c66108b5 0x19f431c445b8cbe 0x193e33e866c8c73) (w 0x18422f1c67d0bc5 0x19f41ce46118cfa 0x116e33e845a873b 0x18022f6c67f0bd9)) (q (w 0x19fc2ee46018cfe 0x183e33f860e8bbb 0x193230ac67f0c29 0x19ec2f7464d8cfe) (w 0x180e33d86028bdf 0x18ca305c67b0c15 0x19ec31e46338cf6 0x191633d86448c7b)))) (q (q (q (w 0x19ca325c67b0c95 0x19d430f46518cea 0x2e33a800a8c3f 0x18fa0dac6750369) (w 0x196c2fe463f8cea 0x18d632d86348bfb 0x19022f2c65b0bc9 0x18b430346418cb6)) (q (w 0x189631686248c0f 0x7a316c71b003d 0xb7400f431d863a 0x196e35f801e85bb) (w 0x7a32fc719003d 0xb7c00f42d385a6 0xb86170801e85bf 0x7a18bc317003d))) (q (q (w 0x1ba400f43238646 0x198e393801e8cc3 0x7a336c72b003d 0x1c5400f46738e3e) (w 0x19ee351801e8ceb 0x7a33ec711003d 0x1a2400f467f8dfa 0x7600e8326803f)) (q (w 0xc9a344c6c3064d 0x6419340138026 0xc9e36986888033 0x2d2316c6d30c59) (w 0x4fc32d40b5829a 0x197e368865e8cb7 0xb82169c6c105a5 0x51c22d42e1829e))))))) (q (q (q (q (q (q (w 0x19360a3864c88b7 0x1982325c1470c95 0x1b7c33146618d6e 0x19b6371866c8cc7) (w 0x19d2339c6d70ce5 0x1a6c33d46758d96 0x19f6363867c8cf7 0x7a33fc6bb0cfd)) (q (w 0x8f43ec401f8d06 0x96412a8155047e 0x6400e8722847f 0x14e2341c74d0026) (w 0x1c02344c4b109fe 0x7fa351c70709d6 0x16cc24484dd02fe 0x11742af84ff0d12))) (q (q (w 0xdf418446bf896a 0x16640ee87aa8d87 0x15e42da46d38b3a 0x8ac10f81c88dd3) (w 0x1c4606f85de8dfb 0x1eda38ac36f013d 0xdec18947198826 0x914437437386e6)) (q (w 0x3f413181908e37 0x12f425f85248e3f 0x50c0a0818c8e4f 0x15ec21587e68e57) (w 0x91c07580b68f57 0x1a4a3dbc0c7020a 0x1f6636d874d0dfa 0x135e320866909ad)))) (q (q (q (w 0x1f9e06f824304cd 0x1a0a42ec5610dd1 0x21c09b487b8852 0x10cc160885c912f) (w 0x2c2f848998b7e 0x226e0b884808017 0x227620680d90751 0x227e218842b0d05)) (q (w 0x1d5400980190cd9 0x228e26685229143 0x225a452c2c105a1 0x20404d48a781da) (w 0x111a455c0871153 0x12fc291437b86f6 0x38438848ad897a 0x22be03780fc8e23))) (q (q (w 0xa52458c4eb0a45 0xa042f188b38c42 0x22de30888b2916b 0x9f415b81b50c55) (w 0x162c26188b49173 0xac416848b58b22 0x22f6261858a9177 0xef245fc2410a91)) (q (w 0x15cc2c748c18862 0x23162b085ba9187 0x1c8a463c40b0d05 0x169a464c0eb01da) (w 0x1e72465c1ef03e2 0x1e1c16848cd8b7e 0x23461768306919f 0x7bc0f687f31195))))) (q (q (q (q (w 0x22962e288a48fe7 0x234e10b85e30c35 0x235612082b304c9 0x120246bc5bd0fa5) (w 0x7b413548d98a8e 0x12f445e48db83de 0x50c0a0818e917b 0x2e00580c091bb)) (q (w 0x11f246fc0450901 0x10c46f48e186b2 0x238e21985b491bf 0x233e3718755119d) (w 0xfc631f865507e1 0x195639285cb0e39 0x239626184bf0b49 0x1d6a473c5770b51))) (q (q (w 0x1d82474c5bf0b96 0x23a647487590b8a 0x105422283530b49 0x23b6053800a91d7) (w 0x3fa477c03b05b9 0xdfc18448f180de 0x23d602e882c91e7 0x162a47bc029031d)) (q (w 0xb8c1d648f989aa 0x23f606c83ac91f7 0xef2477c14911dd 0x37447fc2ed0822) (w 0x1a5c11b875a9203 0x24162bb85a69207 0x4c4483c115013d 0x21c00c84310712)))) (q (q (q (w 0xe2404f490981da 0xbd41b6490b8116 0x10c404583890a02 0x141c11682d0921b) (w 0x16ea487c5c50582 0x15f42cd49118aa2 0x232444f83bc9227 0x171415f8506922b)) (q (w 0x88415f8888922f 0x16da444c5c5045a 0x5c40c749198582 0x247619486829237) (w 0x27a48fc23705a1 0x15f42cb492180fe 0x249617183049247 0x141a493c01911dd))) (q (q (w 0x104c3204929858a 0x104c321492b882a 0x74450492d882a 0xf1c1d448a18eaa) (w 0x24c62198728925f 0x722499c35b0725 0xf0a116c22d0442 0x24de06e893585da)) (q (w 0x162a49cc2fb0781 0x10c41dd493b8ae2 0x5343f78326927b 0x6123f7c2e105be) (w 0x24fe2468487040a 0x144a4a0c1710319 0x21743e98513840e 0x250e041812490bb)))))) (q (q (q (q (q (w 0x137e26f84090efd 0x88e1118089013d 0x9724a2c0870135 0xd7c28a43a5874a) (w 0x252603588f2928f 0xdc418083550889 0x253606c825c9297 0x16ea470c2ef11c1)) (q (w 0x5e4134494f8866 0x184c2f2871112a3 0xd3c23e49538c2e 0x13a423f495586a6) (w 0x163c2b685410b76 0x121c3bd848892af 0x25661b282fc8ef7 0x4e44214485890a))) (q (q (w 0x46608c809c92b7 0x22224aec4dd057d 0x1e6a444c55f09fe 0x20c24afc3cd01ce) (w 0x22409748318b7e 0xefc1b182fc92c3 0x25962ae89638782 0x259e27682ef08f9)) (q (w 0x25a615184d91199 0x11b24b5c49b0dd9 0x58c235496d8a9a 0x1284379496f89ba) (w 0x25ce23383ac92e3 0x14924bac45d08d5 0x11743bd4977841a 0x21b24bcc55b0956)))) (q (q (q (w 0x514132497b80d6 0x172c3d1497d8286 0x1ca42b7872492ff 0x260622885c70b9a) (w 0xea24c1c5d308a1 0x166201cc3a70072 0x8ec2a449858552 0x15224c3c2db05b2)) (q (w 0x260616d82d91302 0xb5416b84a1103d 0x22fa4c5c71d1313 0xf243c042818502) (w 0x26361b7844e8f03 0x263e00e801305a5 0xb5c4c8c4a70609 0x158c1e042d585aa))) (q (q (w 0x2656154859c9327 0x226a4cbc5d508a5 0xb524ccc2db05ae 0x9b416ac6e700de) (w 0x15e415385969337 0x180c0ab42a789ca 0x1e6e06e879a933b 0xb6c16c856d0a91)) (q (w 0x267e1c3845485b3 0x26861df83630781 0x268e2ae83c7077d 0x26961d4833f0755) (w 0x15aa4d3c4e908f9 0x15642b549a98956 0x266437345c18b82 0x12ac3898493096e))))) (q (q (q (q (w 0xeec02983be8e27 0x3b417b83bc9333 0x15741e389989357 0x16411a81a4935b) (w 0x26c62e88768935f 0x15aa4d9c0ed0785 0x173e2ae83cb0b9e 0xf024dac4d908d5)) (q (w 0x156c4d449b780a2 0x1a843ff86e69353 0x174413b82750e3a 0x144c2da42d785ae) (w 0x2e412a45138b62 0x26ee06781009373 0xf0a405c1391015 0x33c3d649bd85ee))) (q (q (w 0x266c37d49bf8792 0x270604881369337 0x22424e1c54b1331 0x8cc29f49c589d6) (w 0x263e00c898e938f 0x263a491c4d91245 0x79c273498f8e2e 0x272e22e846c9393)) (q (w 0xf144e6c4030751 0x274613786a0939f 0x26024e9c0d9139d 0xf14201823b0846) (w 0x16da4c0c9d30df6 0x139a4eac35d06be 0xfdc1f349d783ca 0x1c4e389876893b3)))) (q (q (q (w 0x1c4c4c082d70e1d 0xe3c04180a285af 0xb5625a82d48e27 0xb5429f835f0a71) (w 0x15ec204822d131e 0x136443b87a31246 0xb5c39087170d82 0x146439286550552)) (q (w 0x6dc498891685ab 0x1ca42b087170d82 0x245e38b86c10536 0x15843608931121d) (w 0x266a48bc9170e52 0xb5448b856f130e 0x206a16ac2d70e42 0xb544c549178172))) (q (q (w 0xb5c39089810e1e 0xb543c086a085ab 0x24c606887c48d43 0x261c2b786a10e51) (w 0x262e20687250d43 0x1bec16ac2d513a1 0xbf41dd498b9316 0x266e0c28488931f)) (q (w 0x1c9416a86a10df5 0xb6432a85948d43 0x262c16a86fb0476 0x1a8438e84d90b0e) (w 0x1c3c16b87211312 0x10ac1df42d59302 0xb6606783aa85af 0x16c232ac401074d)))))))) (q (q (q (q (q (q (q (w 0x43c14646a18842 0xa36161871a821f 0x1e82161c563077d 0x157c24347258432) (w 0x26062b184888f43 0x262619a83d70625 0x262e15982b50f4d 0x59a4e8c3d10ad5)) (q (w 0x125c4b349db8076 0x72414f891292cf 0x6400e867a9227 0x1cfa4eec6ab0026) (w 0x7224efc49b0942 0x16642ca81e5050e 0x165606283aa850f 0x1c924f0c2930b1d))) (q (q (w 0x15542a882d110de 0x94c0eb859093c7 0x50c13449e58526 0x27a606e89e7828a) (w 0x11c24f5c06f11b9 0x13ac23f49ed85c6 0x1f1a4f7c1470286 0x1a407f49f187d2)) (q (w 0x6400e865a80d3 0x834168465b8026 0x27d6199830093e7 0x1ad231fc63f0c8d) (w 0x12944f549f78e56 0x10ac218865a93f3 0x104442749fb8d9e 0x27fe24e847e93fb)))) (q (q (q (w 0x129c500c26d0d69 0x2802501c2710db2 0x280c137869913d6 0x280e06e83c29403) (w 0x1b644f5c4a713d5 0x1afc4ae8688940b 0x1ad436a88890b8a 0x126c25384a10d92)) (q (w 0x95a344c6cf027e 0x280435c8141028a 0x222613b86988d7f 0x115a4aec28f04a5) (w 0x12544f74a0786ba 0x2826259856a93df 0x1da2505c0b90f59 0x1b52506c5d10966))) (q (q (w 0x1ad24fcca0d13f2 0x222644489f904ea 0x196a4fcc6331259 0x27bc36c465b8d9e) (w 0xd7c28b49ef9112 0x27ca507c5390a7e 0x196a4f9c2b1051e 0x14e429f8509066e)) (q (w 0x11a401d8167043a 0x15ec157829f08d6 0x13643b887a30aa2 0x87650086cf027e) (w 0x1ae40a0814512b9 0x143c243495d9402 0x72432d8a1185ea 0x25742ce84e509c6))))) (q (q (q (q (w 0x15ec37089ef0d92 0x152c2a885790afa 0x87436a86cf027e 0x25742cc421d881a) (w 0x27da10ec40d043a 0x94c4be84ad13e6 0x280435c8141028a 0x196a4aec21d0926)) (q (w 0x16c41a28429085e 0xa3c27485990f3a 0x5140a1825308fe 0x280435c81470282) (w 0x15e42b0821d0926 0x257436489ef0dc2 0x8b4168421d8daa 0x94c158828f1246))) (q (q (w 0x1b3c09f814512fa 0x87450086b90282 0xaa43d8421d8dba 0xb44158897c8cb7) (w 0x2224502479d8466 0x27cc253872a8f63 0xa3c3ce86b512fa 0x1b640a0814504a6)) (q (w 0x1cae50086b91112 0x47c3cec34509cd 0x8940cd810708d6 0x278c16881a10e4a) (w 0x94c147897d0562 0x1afc05c87b10d6a 0x504367813f028a 0x1cac2c38a010d72)))) (q (q (q (w 0x164184413f843a 0x12841d582e30202 0x1b544f480cf06fa 0xf2444486d90e56) (w 0x273209fc13f0d32 0x4fc36286bf0172 0x4fe09f86c5078a 0x87644486890db1)) (q (w 0x155a112c5cb027d 0x2d4344c1090b0a 0xd1c4fd46cf8516 0x1b3c099811b023e) (w 0x9a4392c2b101ba 0x117410e822512fa 0x126c36a86c90ac6 0x94c14781430942))) (q (q (w 0x222436c82570172 0x280435c8141028a 0x279c392897c843b 0x1c962b18a0108ba) (w 0x2420986451259 0x1c92395c6cd0d7a 0x95c05c8253051e 0x280435c81450282)) (q (w 0x3dc19983088e4b 0xdbc22084470e56 0x15bc2c584cd0a76 0xfb41f5863e8f63) (w 0xd5c27484b50f62 0x1c94364848108fe 0x1b742b782330a92 0x1af40a380090286)))))) (q (q (q (q (q (w 0x5040a282570d9a 0x27ac35a83c50d8a 0x1b8410e8a010d72 0x171411288890db2) (w 0x3cc1344225827e 0x51412b81430612 0xdf450086b90282 0x9a231fc6c50daa)) (q (w 0xeb41f487f701e2 0x2e40a1863f05c6 0x1b140a0814504ae 0x18fe50086b90daa) (w 0x8761e2821d044a 0x25f40718629056d 0x6b4004800713ce 0xf2434c40078366))) (q (q (w 0x1e6c1344009843a 0x6b600481450286 0x6b42eb8a0b0d7d 0x158c2cf8009027e) (w 0x222436a89ef0d92 0x6ce05c81f8835b 0x87609f85d50359 0x110c22383750e55)) (q (w 0x15bc2a483a907d2 0x6b407885cb0dba 0x50c13482730d32 0x2409f8147028a) (w 0x1afc05c821d0d8a 0x51e2e3813e8287 0x1b54250863f000d 0x50c370813f0b8a)))) (q (q (q (w 0x1b840a388890db2 0x27a408040078286 0x16400489eb0d32 0x1ad412b80b911ba) (w 0x51444486d9000e 0x129c0a08a010d72 0x222436c80070d6a 0x2616d864a800f)) (q (w 0x193209fc2db08b5 0xd244e4414185b6 0x5162df82a68287 0x22920a3c5cb0cb5) (w 0x156c3bd41ad846e 0x89625e8988843b 0x2592153c3f90ee5 0x12f426b4015802a))) (q (q (w 0xd262b0885c85b7 0xe661cd83150731 0xe6e245854d091d 0x116e19f83430241) (w 0x10342ce89730f51 0x249a156c0d9055a 0x129c4b5448b803a 0x135e03787d6891f)) (q (w 0x1760b9805d031d 0x254a0b9c3410b39 0x9a4133817704fa 0x9fc1324341800e) (w 0x208423f462984fa 0x192e0f881ef0c7f 0x193607480e50cd9 0x155a0acc1cd02b1))))) (q (q (q (q (w 0x7a2d6c5af0b5a 0x1a3c00c8013003a 0x196e50384508b5f 0x1a661c5840508a5) (w 0x1ad61ec83df0881 0x1ae60f681f70a51 0xb6a32ac3c50ca9 0xb6e291852903a2)) (q (w 0xef2323c3df0c8d 0xb0a024c0490096 0x169a35ec42301d6 0xcb422146bf8eee) (w 0x1c42d46c5888a 0x8fe003823e8d93 0x17722ecc0070bb1 0x1c2f345dd800e))) (q (q (w 0x177e00385de8bcf 0x185a2f2c0070bc9 0x1c30c4617800e 0x184e00386128c33) (w 0x183a2f1c0070bc5 0x1c0da460f800e 0x1b3600388b4836b 0x234a36ac0070f4d)) (q (w 0x1c00546d9800e 0x1b7600388ec8017 0x1c42370c0071171 0x1c4a94711800e) (w 0x1e003898a8e4b 0x1aba395c0c90cc1 0x5ea3b9c3c70792 0x185a306c5e50c1a)))) (q (q (q (w 0xdfc34a47778bca 0x1e6e1be87568ef7 0x1e9e0ab85e50c09 0x19f23d4c37d0a51) (w 0x1cc400e80130032 0x1f5e2f383128f63 0x20861f0836913b9 0x1ba428583e113b9)) (q (w 0xd142df855f1062 0x216e15188cd0f22 0x16fc41888210dd1 0xa8c4668791068a) (w 0x9a42a3847e9043 0x13344bb485d82e2 0x16fc27482d10d5a 0x1ab424a82a3119a))) (q (q (w 0x20842ac86af12d2 0x2772410c85b0d4e 0x20842db83e1086a 0x23343c883450b7e) (w 0x51415f48218546 0x208634d86ab1042 0x1f4242dc4b50a71 0x5ca444c177056a)) (q (w 0x52c4084173867e 0x3a40248100867f 0x184432983ee9023 0xef21eec3dd07df) (w 0x1e9a308c2c305fa 0x194e12982550052 0x7760f281dd05a1 0x13c42d283510a45))))))) (q (q (q (q (q (q (w 0x60417d848c8f4f 0x8cc37848a58ac6 0x132c2cb48b58e92 0x128445a48b9898a) (w 0x12a424448d3894e 0x122402a848691bb 0x190a476c4c9098e 0xbec4d949278012)) (q (w 0x8ec0b8826492a7 0x125424e88b492bb 0x25960b88806916b 0x11a4235827113b5) (w 0x132426281bd0966 0x25ae0a8885692d3 0x132426281930612 0x25de0b8819092e7))) (q (q (w 0xc842d786f100da 0x8dc106831b064a 0x22d64b4874d116a 0x25a62ae89ad131d) (w 0x1ea24bec2a91171 0x11aa4c4c49909d6 0x262e26484c50972 0x262c0a884991281)) (q (w 0x22d43a48473041a 0x134436a49418de2 0x9dc4b289dc931f 0x259619283210636) (w 0x25924d9c1711005 0x1d244a086f1041a 0x66c23548b5916a 0x22d426484c50342)))) (q (q (q (w 0x22d6148881a8337 0x132c4a0c561129d 0x12ac39e4965898e 0x23b40cb49c98336) (w 0x132426389c90912 0x65e0cd873d0ab6 0x121a476c55f0b65 0x132426389c98ac6)) (q (w 0x1ac118868e93c7 0x234c40a83070de2 0x1bc24f3c1970e9a 0x5444f6484d909a) (w 0x1bc0c9830513d3 0xe0434782310de2 0x279c1b785370e92 0xbb426384c5041a))) (q (q (w 0x27240cb874d11a6 0x131c0cd873d0992 0xc6c190832513ba 0x5a40cc884c832f) (w 0x132410685630922 0x124c263819b0e7a 0xc8419289dd032e 0x158c24841998636)) (q (w 0x27ae254873c909b 0x25ac18249ed8336 0x1bc44b5c06f0326 0x1d241c0868f0462) (w 0x66417689e713da 0x124c26484c5041a 0xc8419289dd032e 0x1bc4b941978636))))) (q (q (q (q (w 0x1324262896a8333 0x65a4b5c6f10926 0x5442354197859e 0x131423449738326) (w 0x1b44b949e78992 0x16bc262820d11a6 0x1d3411986f1046e 0xc94264819704ee)) (q (w 0x11a24b9c31b0642 0x6f44edc46b13b6 0x1d320dec4c9098a 0x234e0cb827711a6) (w 0xbb41cd819508d5 0x279c17183810602 0x1cf426484c5098e 0xc8411885af0336))) (q (q (w 0x1d24469831b064a 0x65612681bd12e6 0x184c05580090a91 0x18415a82b30ede) (w 0x9a4132815302aa 0x2ae11d818d0322 0xdbc39883cd10c9 0x15220c6c3070ffa)) (q (w 0x184c2f280090152 0x94c14982910c2e 0x6340c5806703f2 0x15bc055816b02de) (w 0x124417688b90ea2 0x12ec263820d0ac6 0x124c39e87170992 0x1d22033c23b0de2)))) (q (q (q (w 0x23b43aa80670952 0x131c26582cf0596 0x65c0cd873d058e 0x15bc0554067832a) (w 0x23b445c87550ea2 0x19c0b482cf0596 0x131c265820d0de2 0x1cf416387170976)) (q (w 0x19e0ca84930336 0x19a055c55f1061 0x66c39e8195095a 0x636027813680cf) (w 0x9bc0cb419580a6 0x65c0338704832f 0x65e17d899a80cf 0x1faa0cdc40308a5))) (q (q (w 0x992165c4c9098a 0x10842dd42cf9056 0x1a82192c4c70996 0xe6e26384cb0ac2) (w 0x16ca229c5dd0f3d 0x16be26384cb0ac2 0x1a860b888d904c9 0x26da3cfc06f0325)) (q (w 0x13bc36a47eb80aa 0x9c413a81bc9057 0x22e62b7858c9063 0x1b52469c2b11389) (w 0x2cc00a48d984fa 0x71c26585570496 0x9c42b385690992 0xbf200ac8310956)))))) (q (q (q (q (q (w 0x131c42d41c7809e 0x16ba2b3c067098a 0xef22d7c5c50582 0x131c43c4831878a) (w 0x216e03384c50e92 0x21e605e80bb0e49 0x187415987e70bb9 0x192c10b802d0db2)) (q (w 0x63c18482f1039a 0x5c403788150322 0xe5404985670de2 0x1c5c25d83210636) (w 0x124c39e853d06de 0x131426380670a72 0x23b63a485af0eaa 0x63c4b9c15108dd))) (q (q (w 0x13242b386f102e2 0xdbc18482e30e7a 0x124c1c8868f00d6 0x1314263853d0a72) (w 0x1c44309456780ce 0x216c2b388ec9337 0x184a2b3c6ab0e92 0x1c440fc825503a6)) (q (w 0x1c5c25d806501e6 0xb8c4f3485b8476 0xad4159885b0606 0x26040b487d104d2) (w 0x131c16587050476 0x65c176836f0992 0x13240e189e30ac6 0x131426380670a76)))) (q (q (q (w 0x216a0cbc5af0eaa 0xd020e1c0f3116a 0x94c1a0c0bb0526 0x5a40d2815103f2) (w 0x16403281c304d2 0x126c4f382e30612 0xb2c382823b1112 0x14ec1b787170976)) (q (w 0x1d5426284c700ce 0x1d340cb873d0b5e 0x27a40c742cb802a 0x12740b8806f0612) (w 0x65c39e82cb0de2 0x14ec1b780150e9a 0x1d4426284c700ce 0x1f5a0cbc7490b96))) (q (q (w 0x1b242d242cb8176 0x1b262b7843907d6 0xbca42dc23d04a5 0x90413248ed8c7a) (w 0x235646a86d89303 0x73423782e31292 0x25dc325818f02a2 0x132426284bb02e2)) (q (w 0x124c3a485af0eaa 0x12d44f586f100de 0x1d242ea8731032e 0x105427a85a4832f) (w 0x1aac0cb85668b5f 0x159e01586dc832f 0x26de2f3863705c9 0x278e21183c5089d))))) (q (q (q (q (w 0x178c33249e78806 0xc24198844693d3 0x17344be49eb86ea 0x27b62fe813c92fb) (w 0xbb442649ef8c2e 0x64c0a8846b12d6 0x1cf4403806f02d2 0x128c26484c5098e)) (q (w 0x1bc40cb80150e9a 0x5443cf496b8d56 0x14644b584731316 0x65c00a874d0946) (w 0x27ba4b5c6ab0de2 0x20524f7c4bb04fa 0x5a442649f386aa 0xb8c2378151031e))) (q (q (w 0x1bc40a830905da 0x1314263884d8e7a 0x543a684a30992 0x63a4fbc6ab032e) (w 0x5444fdc17100de 0x27dc239898b0de2 0x543a684a30a32 0x262e0cb86f10d56)) (q (w 0x148444889ef0b19 0x83c108898b0a3e 0x1d442b7896b0426 0x1bc40cb873112fa) (w 0xd4427885288a3f 0x1aac28d819892d7 0x543a681970946 0xa412886dc8333)))) (q (q (q (w 0x3f407f81930086 0x6642c6880700de 0x1d442b787170b4a 0x543a684a312fa) (w 0x94635586f1032e 0x664448806f0e3d 0x1cc428f897d0ea2 0x1d3437884a30d56)) (q (w 0xfba38fc197002a 0x162c29583d7065a 0x12ec128896b0e3e 0x25f43a8856f0e2e) (w 0x543a684a30e62 0x94628f86f1032e 0x147e30a8657082d 0x1c5c25d87c707ae))) (q (q (w 0x94428e85a5099e 0x1cc44be87510ade 0x93414a4657832e 0x9f42f1862104f2) (w 0x83c25d86570e3f 0x94428e88910422 0x65c398897d0ea2 0x16944f980150de2)) (q (w 0x1d442b7851d0a42 0x1d34251873112fa 0x9443558197002a 0x1c7c2c645218de2) (w 0x544be87510ade 0x1bc18446578976 0x83c32b87648e3f 0x65c4be87510422))))))))) (q (q (q (q (q (q (q (q (w 0x12ec1f746578de2 0xcb438f43ef8e2e 0x195c1eb83ef0662 0x94429087a70b16) (w 0x128c4be87510ade 0x1d340cb86ab0de2 0x642128c731002a 0xaa42cd43ef83e6)) (q (w 0x5bc2ef452187d2 0xaa43b146578c26 0x25ae3a884c50996 0x2132290c5210881) (w 0x1314263852309d6 0x65c25186ab0992 0x2412426c0150e9a 0x14740cc498b8566))) (q (q (w 0x27be2b781970b4a 0x65c25181990f51 0x22420ccc0150e9a 0x83c28e86d50566) (w 0x27bc20984150332 0x1c5c25d84d1099e 0x22ec3b24199832e 0x167c2c385d700ce)) (q (w 0x16341478519086e 0x542b781970332 0x147421c884c8a3b 0x25ac2b781990b16) (w 0xe6a0ccc6f104a2 0x158419242518b8e 0x9461288754864b 0xe6e2b883d70b15)))) (q (q (q (w 0x16ea28ec2c112c9 0x1632426c5610582 0x1b544b2c5730522 0x147628e875493df) (w 0x25f439841998332 0x73c36a497d8ea2 0x18b4201803893e7 0x108c1e286bd1332)) (q (w 0x15bc427873d0ac6 0x1d544be81970e62 0xc9639882b1064a 0x37413382390aad) (w 0x27de26484cb10e2 0x25f4398876504a1 0x7442914325864a 0xdf4290497d8a52))) (q (q (w 0x65c19284c50996 0xa3c40245218ea2 0xfac1f682d1000e 0x1694278837d0882) (w 0x12ec2cf856f0bae 0x10dc28c80670e2e 0x65c19285210b0e 0x1d52192c2b1002a)) (q (w 0x132c15883251282 0x1d9428e4325898e 0x662192c521064a 0x183c304451d84da) (w 0x162c19685228a43 0x21240034805899e 0x1cf24a0c5a3100a 0x27de4e289f70ac6))))) (q (q (q (q (w 0xea2290c52102f5 0x20d412a4a018172 0xe5a41ac96b0b1e 0x14a430d82150126) (w 0xc6c15a85a30bc6 0x61c28c84bb0642 0xdbc0cb83250332 0xa44201844f13ee)) (q (w 0xf14424823b106a 0x25ac19284110ade 0x14743828731032e 0x25020ccc73104a2) (w 0x12ec2b78413082a 0x65c4b583250e2e 0x944462875484a3 0x104426384cb0562))) (q (q (w 0x14743828199064a 0x70c468849084a3 0x8ec3e8826702d2 0x13cc39e856306fa) (w 0x131c2b785a7138a 0x147438282510992 0x1aac0cc819712d6 0x66442687548333)) (q (w 0xc9420884c70996 0x543a681970942 0x245a0ccc26f032f 0x101c4ca41c3851e) (w 0x9cc37842518b9a 0xc9607381968637 0x1cf44ae82b10329 0x33406182c30c5a)))) (q (q (q (w 0x30e19283bd032e 0x33640883210c21 0xc940cb83cd0186 0x108c18d81990e0a) (w 0x492061c731032e 0x150423f4195806a 0xc86275884f0637 0x14762f18621052d)) (q (w 0x65a308c1fb0a51 0x267430946ab84e6 0x1641e481008e63 0x253a408c0b9032e) (w 0x183a265c4c70996 0x1d542fd82b3056a 0x3bc25d84cb0276 0x25da265c2b1032e))) (q (q (w 0xad428c86d91022 0x1d5439e84b90566 0x132c2b08563037a 0x6f600a86f10976) (w 0xdfc03688570611 0x30c26484c5037a 0xacc36441bd8de2 0x172c2e287510eaa)) (q (w 0x14ec254853d0e7a 0x19c38b84c5098e 0x1d2225dc36f0186 0x111436284bb06fa) (w 0x66406181bd0886 0xc94129815102a6 0x664382823b1036 0x6f60cb82730de2)))))) (q (q (q (q (q (w 0xbb425487fb0e91 0x62c2b184910912 0x257412981690e7a 0x1324263823b0fa2) (w 0x1c1437881bd0186 0x14aa0c5c6ab0332 0x33c0cb419983b2 0x4bc04c811a837b)) (q (w 0x1d4164862d020a 0x1d24347853d00e2 0x11041b7837d06fe 0x6f41d4810107d2) (w 0x30c03384c5098e 0x65c1e4818b051e 0xf240664067864a 0x33c0338411032e))) (q (q (w 0x19e0cb80e7032e 0x1d3403384a70de1 0x152200ac6ab002a 0xd5c431406787b6) (w 0x266291874680eb 0x642061c1cf0a55 0xada066c18f02b2 0x189c3118295034e)) (q (w 0x141a0acc5dd0bca 0x185a0c5c90f054a 0x208435941978482 0x23da0d3c69f0d62) (w 0x13042a441bd8046 0x7440c943258986 0x12ee2b2827887b7 0x1dba261c2b311cd)))) (q (q (q (w 0x15a262c23b02a6 0x9f42d444c7810e 0x7dc29344c98aee 0x1e82265c20f0322) (w 0x141e25484ff08ba 0x162a293c29110b5 0x8ec19245e58a8a 0x16fc2e687388c4f)) (q (w 0x117427f88dc8c5b 0x18d4302468f8abe 0x1aae2a884688c0b 0x1c1a362c4a908d1) (w 0x1b2638687010d1e 0x1b12378c4cd12e5 0x1e0c38386c588ba 0x5415f47058e02))) (q (q (w 0x72600a81c8857f 0x1e1a38bc0150f79 0x5414f473d802a 0xa6600a8298853f) (w 0xa6a3a4c0150fb5 0x543bc429b802a 0x1d4600a88948e9b 0x1b4a009c0150025)) (q (w 0x5437e46d3802a 0x6600a80188dfb 0x242200ec0150039 0x541164755802a) (w 0xa1e00a8286845b 0x122a3bcc0151225 0x5419f448b802a 0x1b5c34786ca802b))))) (q (q (q (q (w 0x14aa19fc14b0dc6 0x13f629184fd041e 0x19fa3c1c573117d 0x178c45947878026) (w 0x1ef600e86628f43 0x4c00e80190ce9 0x1e1e00c87868fb7 0x137423547fb803a)) (q (w 0x16c183481182ba 0x4c00e866080b7 0x20d62a282529043 0x1ef2426c4ad1395) (w 0x163a3dec0130032 0x22404d4835906a 0x216e08381c890af 0xa7c092811f0102))) (q (q (w 0x22ce2ff8156912b 0x15e0be808f00ad 0x5f61c3838d0f79 0x14a23dec0191041) (w 0x21cc0e4482189de 0x7cc0bd4873853e 0x237627985a6917f 0x1aaa473c1d704a5)) (q (w 0x1aae3b884b509b2 0xb42196c32d0601 0x7643d048f7845a 0x1222487c1fb1213) (w 0x7fc14645038a06 0x142429e428d8392 0x22ae03988aa9227 0x722430c4eb10c1)))) (q (q (q (w 0x89c455491789ca 0x13bc0bb847e9157 0x2506267898e89df 0x253e1fb84050039) (w 0x2824b5c6b90c19 0x1d420d0c1a30342 0x10d443d41a39252 0xfdc4a787868ea3)) (q (w 0x21ee02f80fa8f0f 0x1b82494c20d0a51 0x13524b9c26903e6 0xe2c22b498f93d2) (w 0x272e084811c933b 0x1dda4f4c1d30dc1 0x22c05049f782f2 0x89c10d81c8940b))) (q (q (w 0x282e0e9851c940f 0xdfc1834a1384fa 0x285e3fc8978942b 0x220a262c1550989) (w 0x51415f4a1986fe 0x257250dc5b5028b 0xda43744a1d8562 0x1a22d9c5790b66)) (q (w 0x9c438640698272 0x287e1f087fa8dd3 0x1b0a510c08f0391 0x248c1164a2385c6) (w 0xa7c28680aa944b 0x143424440ab828a 0x289e139869a8a1b 0x23da38dc2b90e35))))))) (q (q (q (q (q (q (w 0x542864a298e7a 0x2282286c55f0392 0x72227fc4ff0a02 0x4341f34a2b89c2) (w 0x15ec1fe859a945b 0x25d62548974945f 0x245a0f3c1e70235 0xa7c2cc859d0afa)) (q (w 0x28c603087fc922f 0x14a2519c4a50f51 0x13b44154a35894a 0xd2e041834a89db) (w 0x221a415c15304a5 0x12744bb4887892a 0x25a61e3896892ef 0xa32382c5870e09))) (q (q (w 0x12f44a0428d8532 0x13b625f84ec9283 0x62a325c1770c95 0x9f40ac418b8582) (w 0x62e2e2818a82b3 0x28de252849f0e7d 0x16642ce857d1455 0x1ac07f4a2b853e)) (q (w 0x28ee0ec85249473 0x95a51ec1090265 0x129c4b84a3f82aa 0x290624d870092e3) (w 0x290e1fc84090f79 0x2652522c3e90fed 0x2ac3c44995881a 0x291e01b83ae8157)))) (q (q (q (w 0x1b4e168821f0da5 0x1ea2524c50b0b75 0x35c0924a4b841a 0x22c09b4a4d80fe) (w 0x282212c425149f 0x2946045813706ba 0x294e27182e708dd 0x29560eb81cd0a55)) (q (w 0x251e4a3835b0921 0x20da52bc0770135 0x131a52cc45d02c2 0x32433f4a5b80e6) (w 0x20e6064883894bb 0xb7252fc4a10a45 0xb9c1938019003a 0xbb41b64a6185d6))) (q (q (w 0xb1c41d873c94c7 0x1f8611d87e094cb 0x2fa02dc38100b5 0x29c16a85d90bd6) (w 0xad40b587d08bd7 0x29a6043809c94cf 0x16742be84e11451 0x25d2514c40d0b32)) (q (w 0x5142d94a6b89b2 0x16ce1548a28828b 0x11ba514c26f0d75 0x1ac34943a5874a) (w 0x2616206898494db 0x1dc4355857b14c1 0x29be0358a148d57 0xa7414f822d1225))))) (q (q (q (q (w 0x29c612087769227 0x12424c2c57b1309 0xbe6287818305f2 0x28dc37984970dd9) (w 0x28de15986168a1f 0xc8245dc20d1175 0x22ec2d34a7382e2 0x2176275885c94eb)) (q (w 0x13e253bc0591445 0x1d9c53cc5a503f6 0x117425c45438a86 0x13340a8846f08e2) (w 0x220c295819305c6 0x1bca036c21300da 0x172c4e347678b96 0x12f425f80989107))) (q (q (w 0xc0401382e48133 0x15442484027860e 0x29ee0148156938f 0x29f605e80bb0bcd) (w 0x1d6a2d9c5cb0b65 0x172c4ca4a7f8942 0x126c3a24a8189b2 0x2a1613686ba9507)) (q (w 0x221a06dc0db0cf5 0xac1824887839a 0x594175846e950f 0x2a2e2f1861a9513) (w 0x2663a3837d0131 0xeea546c37d0a45 0xd9c09b4a8f878a 0x130425f89fe9523)))) (q (q (q (w 0x2a4e26c825093ff 0xe9a280c5011115 0x2f42ef488b94c2 0x195e0b58656952b) (w 0x2a5e20e83f3089d 0x21ba117c22f0391 0x1d22437c54b0a9e 0xfd42284a998a9a)) (q (w 0x2a762bd85989537 0x2a7e07e8937060d 0x2a860a6814f0aad 0xaa40b9865b064d) (w 0x17341e286550802 0x946271825082e7 0x14f2551c3650415 0x6417e4aa586ca))) (q (q (w 0x107c4cf4aa786b6 0x2a6e20d8a9a933f 0x2aa620a84f10b55 0x16d41af85310725) (w 0xfec41145318b76 0x2aae26886529047 0x2ab607e802301f1 0x43e2be829d021d)) (q (w 0xa7653083ff074d 0xc4a2bec2931055 0xb7c1dd482b87d6 0x2ac61f488fc955f) (w 0x11b2036c38100d9 0x13b42914ab38956 0x52c0a7848c89db 0x10bc21487fa956b)))))) (q (q (q (q (q (w 0x2ae64578660956f 0x6fc0a58a1710a1 0x285e201844e90a3 0x2a82196c3310659) (w 0x5242354abb8af2 0xbbc1804abd829e 0x2aea4aac955157f 0x10c41934abb8ac2)) (q (w 0x52426c846e9583 0xd9c1e14ac3829e 0x120a562c1370ac2 0x2b02563c17905e2) (w 0xee45484ac18856 0x11cc00b896305fa 0x298441f846e8773 0xef421584311582))) (q (q (w 0x19844ae82b10772 0xf240a7814904e6 0x5c00d80110d36 0x1ada1dcc69b01ce) (w 0xd6c17e483f896e 0x1a6c1dc8a289523 0x124c42f883e8773 0x53c0a4882e907f)) (q (w 0x28a623584e7105f 0x2b060a7814910e9 0x6c24882f50fdd 0x53c0a580170022) (w 0x8742d687688fdf 0x2ad43fc814f029a 0x156c0df814f043a 0x156e451846e843b)))) (q (q (q (w 0x53c0a481b91451 0x228e06783a88b5b 0xf242208a2987d2 0xacc2f14ac986fa) (w 0x99c2ff81f30dc2 0x19407a815704d2 0x12841be871f0d86 0x6240ab4acb83a6)) (q (w 0x7c42f186070c52 0x14ac291862f0c6e 0xcc40168ac105ca 0x7e40e98acb05c6) (w 0x12841be86d11036 0x21fc1d641898476 0x2532303c0b901ee 0x181c0c486bb0542))) (q (q (w 0x19ec3fa844107d2 0xdf40a4814d1592 0x128400b801b0022 0xbb43e6846e8313) (w 0x21fe54582148f9b 0x62436d82710d75 0x15b442786749517 0x1e242cc86e310a2)) (q (w 0x4400d85190b92 0x288c1d34599802e 0x19841e3878980de 0x14642cc85ad096e) (w 0x1b6c00b801b0022 0x24ba25bc3e90312 0x1b6c2ccc23b1372 0xa3c1f48a8b0312))))) (q (q (q (q (w 0x12de1be8441096e 0x1b2a4dcc2770d35 0x14642498497043a 0x62436d89b9096e) (w 0x25944a686ba8313 0x162c14783ed0daa 0x1b040a4814d0b1a 0x133c3c6421d8da2)) (q (w 0x87225bc6d10d82 0xdf425b858d0186 0x14642d684930312 0x30e36f8aa10ada) (w 0xd341ac8a610ab5 0x99a10ec14f0292 0x17c07a87e714e2 0xb8c33d830900ca))) (q (q (w 0x1344370846f0f02 0xe6c223858f099a 0x53c0a480c307d6 0x15b42cf86d10d82) (w 0x1584550857f043a 0x124c00b801b0022 0x62436f85190b5a 0x90c0ac40c386fa)) (q (w 0x3d4134826b0476 0x19ec184806500be 0x1334237878105c6 0xfac1cd84470b1e) (w 0x52400b80110036 0x15b42cf86c1029e 0x148a0acc5611542 0x56425b852b03e2)))) (q (q (q (w 0xdf410e80c30d72 0x16b424986df0312 0x2a842bf859f0a32 0x121448c40c38ac2) (w 0x5c2e183c70776 0xc7c2c241598ac2 0x7142ae89691542 0xad44a08a5e843b)) (q (w 0x87439188910566 0x4400d867509d6 0x1b8c36f86c1002e 0x139c3e6849086b3) (w 0x161418f83190a2a 0x10541ac85631542 0x124c06186e30826 0x5240dc85190b5a))) (q (q (w 0x7140df814f0296 0x30e0c4841106fa 0x2ae4206860701f5 0x37433d866100de) (w 0x2ad41e183c9095a 0x1fbc25087f90776 0x146442885630e46 0x294c208837d037e)) (q (w 0x624061814f0292 0x53e00b801b0022 0x1afc30e827d0c1d 0x3d410a8a851036) (w 0xc2438f84b901ee 0xccc3fb8817157a 0x192c19a84d3099a 0x15943ca82db14be)))))))) (q (q (q (q (q (q (q (w 0xdf436886c10a32 0x105420980c30b0e 0x13ac1dc84970312 0x4400d814f0cea) (w 0x20fa0dcc6e3002e 0x17243b483bb05da 0x6e436d855d078e 0x1b8c0a7867509d6)) (q (w 0x104400b80110036 0x30c55d80c30312 0x53e1f5893a8187 0x16120c4c0bb0eed) (w 0x2a840e2821d0836 0x10840ac41b98aba 0x5ca0acc5d30ed2 0x26a40ac81b91536))) (q (q (w 0x30c36385d307a2 0xeec548886482b3 0x6e6201845082e7 0x440ac84a10e45) (w 0x5ca0acc0170036 0x5ce2e384210ac2 0xee4365856312bd 0x71606186c70d36)) (q (w 0x2a3c530854b0fc9 0xc0400f82ed070e 0x5641d382e312f6 0xdbc20183c50846) (w 0x5c00d801113ce 0x30e0e280c30d8e 0x5662ae83cb0775 0x13ac0b484910ce9)))) (q (q (q (w 0x37435f826b09d2 0x30c16f82e10786 0xf3407387b4838b 0xcce2b18674843b) (w 0x1b521acc4930e91 0x150414181d112ce 0x1e54427852303e6 0xa0e25084eb0642)) (q (w 0x30c16e83e9074d 0x8743d8837d0882 0xc5c191831d05be 0x87620883c90186) (w 0x11a4237819f0971 0xdf42758523099a 0x1ec439189df0cea 0xf0c1e683cf0ac6))) (q (q (w 0x1464073821d077a 0xc7416f82dd05c2 0x87606183170646 0x8940c388170429) (w 0x183c30c84b90c3a 0x148c26681d108d2 0xb8428c837d0f52 0x30c16e82d30cbe)) (q (w 0x1c8c33a849509d6 0xad415983cf882a 0x15742b1821d0cf6 0x134e1368660896f) (w 0x12dc2adc3c50f61 0x30c18b8323063a 0x1ec420183a6896f 0xc8c18e82dd079e))))) (q (q (q (q (w 0x19ec15a82b3062e 0x12dc2b1855d043a 0x19543d843cf8186 0xc5c18e82dd0646) (w 0xcd422044b78cc6 0x12dc1be85230506 0xf3c43e884f0aea 0x1c8c33a849509d6)) (q (w 0xb4c32f855d0ac6 0x105411242838186 0x1c42112c95b102e 0x5c4037871f0fba) (w 0x1874112821510ba 0x744309860f0c32 0x13ac1be87a90a46 0x1ec42118a8e844b))) (q (q (w 0xb4c32f8225079f 0xc5c191831d05be 0x87433d82830186 0xf3a25bc2b50566) (w 0xc5c191831d05be 0x162a1e7c2830186 0x104c20a85859282 0x103422086630b42)) (q (w 0x3ec07e860707d2 0x87433d837d05a6 0x1dba2d0c2b50566 0x201c0c78211005a) (w 0x97c13180e101be 0xb4c32f82b30b42 0x87433d806f0d86 0x124c2568661079e)))) (q (q (q (w 0x121c1028514843b 0xf1c1d543cf891a 0x146410e83ce8b43 0x30c18e82df05c2) (w 0x12da10ec2830b3e 0x87433a86610932 0x125425b45ad84da 0x29ca25bc21d0cea)) (q (w 0x9d4330861d8932 0x1a0c10e86750822 0xc5c191831d096e 0x9d433046bf8186) (w 0x37413481710d83 0xa0c16f86bf0786 0x12dc341821d0cea 0x30c18b8323063a))) (q (q (w 0x8762d6867f0476 0x13a42b687c10921 0x1ee42d585a90cea 0x87406182df05c2) (w 0x9c433f42838aba 0x10441e180dd0efa 0x30c16f855d0506 0xf141d34283843a)) (q (w 0xd6628c8358896f 0x13ac33a85630389 0x8742d485a70822 0x19d40b884d28b5b) (w 0x10440e2856304ca 0x7162d68545043a 0x158c2488169059d 0x1ee42d5867509d2)))))) (q (q (q (q (q (w 0x87416f82e1038a 0xf3c33a41c58186 0xb8428c8493092a 0xccc061831d05be) (w 0xa0c391859f092a 0x1ec4112867a8507 0xb4c32f83c50792 0xef42a084ef120a)) (q (w 0x169c2a2826701ba 0x13ac3dc841105be 0xc8c18e83170506 0x8742b186750186) (w 0x16ac44686748507 0x3741e184110f72 0x8ec3e8826702d2 0xb7c17081c50cfe))) (q (q (w 0x716141821d0186 0x9c412582bb11c5 0xb842ab85c30ac2 0x8760e2866d0ac2) (w 0x10cc1dd85690e91 0xb7c16e82e10a32 0x15e406183170ac2 0x8760e2866d043a)) (q (w 0x19b2141c42102b1 0xeb215dc1c50866 0x2e406182dd148a 0xaec1e180dd01f2) (w 0x19b42b080c305be 0x134414a42cf838a 0x4fc31287830b1e 0x18dc1ef85710736)))) (q (q (q (w 0xcce172878d0c5e 0x106427e86510cb1 0xac199830b099e 0x1bc239835501f6) (w 0x198425c871f102a 0x934558826d0882 0xb74169865f0a32 0x226433180dd043a)) (q (w 0xb7c15d837d0786 0x71433685610186 0x1f8c3788590843b 0xc2e11d89e50dc2) (w 0x181c0fc89e91035 0x9a40f9830b07d2 0x87433f823b0efa 0x198c1ac874906fa))) (q (q (w 0xb8428c82cf1132 0x37418b82dd0cbe 0x30c16f82bb0786 0x8760e2866d0ac2) (w 0xc7410e80e713b9 0xaec1e183170646 0x19b42b080c305be 0xc5c1dd855b038a)) (q (w 0xb7c15d8323063a 0x71433685610186 0x8760e0824a838b 0x3fa125c41b1331) (w 0x115a15dc0fd0ace 0x1772167c5d50722 0xfb4223430b8176 0xbd4280431786ea))))) (q (q (q (q (w 0x76c0f18a0e8667 0x1ba43af41db836e 0x12ac48d874486b3 0x15742e989d10926) (w 0x1acc37c806f02a2 0xf7e2068760879f 0x2ec05e8657031d 0x20d44f282570522)) (q (w 0x115e252823b00de 0xf7a24ac5d11411 0xfa4394875308ae 0x5442ae84950eb6) (w 0xf7e3af86b30df2 0x1ce41ef84a50f11 0x1acc37c875f079e 0x115e01d8a46879f))) (q (q (w 0x12cc2e8884b03b5 0x115c0b383cf0eb6 0x76e3af824d07be 0xf3e05183610135) (w 0x9dc3af83c703b5 0xfec45041db8ebe 0x1d7c13a81da87bf 0x3ac076866c83b7)) (q (w 0x298420583a688af 0x13be2188a6089a7 0x19b20edc1db06b1 0x229437c435982c2) (w 0x124c54184a708ba 0x14041ac86f88a03 0x7e43864359894e 0x140606c81510172)))) (q (q (q (w 0x156e28083c91399 0xeac01d864d0201 0x122a2b3c5010792 0x14ec1de836907c2) (w 0x8343ad836f05da 0x64c3618309060a 0x26941d481510df2 0x193423382e310d6)) (q (w 0x14041e483ab0076 0x159c02c855b0e72 0x1e447986968327 0xf241d582e30326) (w 0x1642ad87390a02 0xd8c53040798ace 0x158c16183c107c2 0x193403c8a830327))) (q (q (w 0xf241d583a90076 0x298203cc50103b6 0x2cc2ab83e30666 0x29fc1ac85630326) (w 0xeea1b1c4611506 0x156e2b1848706d2 0x115a2b3c7f50eb5 0x15a628083ab0076)) (q (w 0x16ae28c89030a75 0x16b61b283690779 0x174634b83890b55 0x189618088ff0881) (w 0x16ac2d683fb0915 0x18941b7837d0eb6 0x269403c86b31292 0xd8c1f4846705c6))))))) (q (q (q (q (q (q (w 0xea42b481db10d6 0x1ce21b1c5010756 0x14041d483630806 0xf5405287d686c7) (w 0x17c032837106ea 0xc14180848b0cda 0xf0c17682f505f6 0xb8c39487530ac6)) (q (w 0x3cc1a0403b8076 0x1c3411d81f90fc6 0x1bc03286f902be 0x1d140a887290ea6) (w 0x190c26a814e8683 0x2f414985df0cce 0x53e0fc87e30176 0x1c340af891b0df1))) (q (q (w 0xdc41ba82f1029e 0xd043618309060a 0x54439487530ec2 0xb9c01d874505c6) (w 0x1acc1b183c50e72 0x23a43c2403b80f2 0x1b0c18282ed0786 0x1ce41cf846705c6)) (q (w 0xec2c38363078a 0x86c55183c2829f 0x1de42a58a61011a 0x1d8c1588169145e) (w 0x3cc147877d04d2 0x1b8c11d81f90fc6 0x1be40af815d0e1a 0x54401d814f00de)))) (q (q (q (w 0x252434b839f08ce 0xd8c1e2873905c6 0x1c3201dc0790d66 0x155c11c825b04a6) (w 0x166c2bd84ee811b 0xd8c1cf84670552 0x86e1b485d0829f 0x96e10d842b0915)) (q (w 0x1be408f826d0d9d 0x96c3ad837d0e3e 0xb8c4a4846708c2 0x964386425b8e72) (w 0x159c36180f70542 0x2321a0c28f0eb6 0xd0410d848b07ca 0xecc0a7825b051e))) (q (q (w 0x5444a4803b0822 0x1ce403c86b30a02 0xb9c23082e3078a 0xee1b1839f08ce) (w 0x5427f82490f95 0x2362b18881090e 0x1efc0858553016d 0xec417a848b016f)) (q (w 0x129c37c815d011a 0xec5418a7f06b2 0x140423082e7073e 0xf7a01dc36303b6) (w 0x78c26d808d05ea 0x129c22e86c50df2 0x2365418a7f06b2 0x19741ba84190881))))) (q (q (q (q (w 0x7b40e786190daa 0x53e037818f0f3e 0x22c29a852d14c5 0x10f44678697060e) (w 0x86e20880f70272 0x86c22383750f19 0x86e1a687290ea6 0x10c4045873d026d)) (q (w 0x8cc10d895b0d2e 0x1be40af870d04ae 0xfec450834d029e 0x16442b88573051e) (w 0x13643b0858b0bca 0x1d4c37184cd03c6 0x2341f481510e52 0x1ce401d8501075a))) (q (q (w 0x1e43598363078a 0x674528414f83b6 0xfec39e82371142 0x86e37181390d2e) (w 0x96e02f804301f9 0x7e41a0c0bb1529 0x7dc27d867104b6 0xf0c176848108fa)) (q (w 0x86c221841111c2 0x1ca40af815d0e1a 0x86e28c83e902a2 0x1d1410d89fb0df1) (w 0x11a4362854d08b2 0xeb40468151029e 0xf1439c803b0a02 0x76c03c86b306c6)))) (q (q (q (w 0xec28083ad0816 0xd6c5328136811b 0x2a6445083c30116 0x1044206840b07f6) (w 0xdf440b84410d2e 0xeb41f4808d0eb6 0x1acc28086e30076 0xd8c1e2873900f2)) (q (w 0x158c4ae87448077 0x58c36786f90e1a 0x4c4158873d02ba 0x2284218808b026e) (w 0x1a5c206840b07f6 0x1e435986e30272 0x117c1b183c50e72 0x140401d8465075a))) (q (q (w 0x12d43fb875a811b 0x1d1424989fb0df2 0x1e435981510ac6 0xfa41b183c50e72) (w 0x140401d8465075a 0x29c4db414f811a 0x17418280fd0056 0x1be4176806f11e2)) (q (w 0x1d6c20884b50786 0x111c3fb844306ea 0x1e435981510e52 0x124c1b183c50e72) (w 0xec23283ad07d2 0x1760a7808d0a02 0x104410dc06f153d 0x159c37c837d04b7)))))) (q (q (q (q (q (w 0x124c25484ad0eb6 0xd6402e874486b3 0x1acc01d808d029e 0xd8c1e2873900f2) (w 0x1c344d986f88077 0x37422b816502c2 0x1f84246405d8076 0x3740af84ad0e1a)) (q (w 0xd8c01d83b5076e 0x17602e874508ba 0x159422b816504f1 0x76c03c803b00ba) (w 0x102c1fd80128077 0x158c17a885280bb 0x2361ff899c80f3 0x1df20a7c05f1059))) (q (q (w 0xa4432b41db8562 0xd8e4b9826686b3 0x2732195c32b05c9 0x106c1df43b3819e) (w 0x106622e8ab287bf 0xea221ec42b14c1 0x32c1d4445f87f6 0x73c0e6825888c3)) (q (w 0x122e19c87fa8903 0x1e1a277c3e106ba 0x1fea27dc38b070a 0x19fa27fc38d070e) (w 0x1152280c0e901ca 0xbd449e453586be 0x3b40758aae8acf 0x18417945698586)))) (q (q (q (w 0x1da4231899480c3 0x17241e3840d074e 0x101c32d44638e16 0x1a643c38450880f) (w 0x26a435145ab90ce 0x5644d482fc8ba3 0x267c22a84ff0496 0x157429482130d0e)) (q (w 0x115227fc4a50ba6 0x174427f45e586de 0x174c2f282750dca 0xd6c24544ff8e0e) (w 0x15fc0ac84551306 0x5662e984210b62 0x14641e5842309fd 0x270c24282828917))) (q (q (w 0x144a141c4210796 0x174c2e082830a6a 0xa0e21083cb0aba 0x26a414184b30b81) (w 0xf2c2ae85d302b2 0x15ac245885882b3 0xa0e1e5855d0ba6 0xc120e3c367038d)) (q (w 0x292c168436785e2 0x122e1208656890b 0x1aec27fc4330315 0x16da29ac7090ab2) (w 0x16c638485c30866 0x13a438383831469 0x1bf42c088e28707 0x1b942d883830d0e))))) (q (q (q (q (w 0x170c2ac86bb04ea 0x1c240ac86ff0a6a 0x24ba0acc2c1041a 0x82409a8111022e) (w 0x10cc2db82d10536 0x1c242e186bb0582 0xad43d0411182b2 0x1fb438341598566)) (q (w 0x826384855d092a 0x26b41c1c4310879 0xe9c01c80c90cfe 0x276a21ec3e9125e) (w 0x129429181b7099a 0x13a41b2851506fa 0x11744bc8707127e 0x15a400684950956))) (q (q (w 0x82435d855d0822 0x44413a86e5087a 0xad42c245358e12 0x1c1c35185a70566) (w 0x104c20a8535092a 0x1bec2ae843d0412 0x118c088870d0ade 0x3ac18e42098e12)) (q (w 0x1c241e38208887b 0x118e0ec81588413 0x1fea24ac1090269 0xe3c3fd45358212) (w 0x242c095810914ca 0xb1c35d873d0102 0x1294108852a8b03 0xa2e1458688894b)))) (w 0x1c3410482830dfd 0x88c7090222 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,314468809833471633322033012780),(4,26643054691),(5,2435204416456364179460),(9,119860593524869),(10,1040433780048076967),(12,119860593524871),(14,119860593524883),(15,657604719426961424),(19,1459223459242016838),(24,756695457309204614),(28,14765719685),(29,17047003262),(36,122060287320199),(43,7305698876042572267655),(45,508963937195270151),(46,14832746629),(48,12027736546106337992713),(51,441403896880578610),(52,436871705521192977),(54,74962256009929256201429009),(58,572025878461669447),(60,127008694272207),(70,1153054010859258061),(76,131948576833633),(85,1148557008704340130),(90,12081062043),(91,8191345281051653210259),(97,1335409),(102,88255421988844984502124548),(109,6678405983749633261592),(135,1139515171880190099),(136,12080578612),(140,8154397711225463095432),(159,26106183779),(160,26374619235),(161,138554573168781),(162,9445881522749001293986),(163,16980517069),(167,2147688455),(171,1315075283132653572),(172,4685950410921437724716),(179,810742502202318980),(185,1148544363917934726),(189,10847144907794660253702),(190,9298172442926566744188),(194,95668787273862),(196,17613609726801040847736056702350442500),(197,1148553161084747938),(198,999908531435126919),(201,1040453024454582422),(202,990900232534524037),(203,1819512526996881452),(204,4169432579004164341805),(205,140752589668560),(208,1049453073729200270),(209,77380661402831873436385442),(211,684616420914790424),(214,140203907317905),(217,9999654948),(218,1806001728584532012),(220,140752589668568),(222,468396903785209861),(225,12684795957),(226,80273342496881),(227,15436669071),(228,102266259734690),(237,12818227222),(238,140753394712749),(239,95118830026900),(243,1067456477390913684),(250,3355828239),(252,3557064724),(255,1148555905367113890),(269,74357128729086765748715545),(270,98968060420242),(273,1085481871150817420),(274,21103786607845476321382606394301464601),(278,132503634845858),(279,8892168410377152118929),(287,2150098844208105591415721020260358),(293,1108009218089877639),(296,16980385997),(301,74352775256952973648199705),(320,53881573187643),(323,77380587633858430155210914),(324,13154820249),(325,9372081031805647863963),(326,1148517422460141730),(332,103915996954786),(333,12685000866),(334,1013429777422991565),(335,139100905914530),(339,140754468872411),(342,17181941941),(349,20856405592774857411592198),(351,140200551743650),(353,127008492945558),(357,17614096554156082120614521895129235460),(359,1085491220020134033),(361,80273342496835),(362,67),(363,135254628827286),(364,14497120409),(365,2515298598550982996049172416266306),(366,887298196832829572),(367,896305396087570564),(368,124804368744580),(370,178125984538628),(377,1468229558850871302),(380,9076838540037728886919),(382,126457663250566),(389,118779396986059571631013892),(393,15053020595190753755202),(395,68725986926624),(397,554003234286264358),(398,932334193106534532),(400,4685981958661636603942),(401,986377388634980484),(402,7181320242),(403,119860593524899),(405,178126320082948),(406,57180846399558),(409,1108018015055438031),(415,89618654298214),(416,14647012061239526465542),(420,77380661434356521609445582),(421,8707854109071898083473),(428,20771337532983820851159295846537904132),(433,4649056921673768730646),(435,468430990658830343),(441,123314603042287727034376258),(445,508960090381459488),(449,1827013),(460,131956429430928),(461,68726725271643),(462,213861052080146),(466,71334962280983321915048100),(473,15101264025),(476,10939588632),(487,932341889620869256),(489,977373488384573480),(493,4021858607171692167176),(494,32040076413527476763377691),(495,1108009218089877654),(503,3837206520499544596488),(504,37480611536681379444654146),(515,1153060607929024719),(524,136904701411492),(530,1013423728363749521),(542,932334193442078852),(553,2435078316766309433348),(555,139648111247486),(557,112713163833498),(559,14698610836),(560,120960776052883),(561,4685963945359954124852),(576,29140346839060),(578,77378263064823136546259041),(581,262463237486290336104581316612),(583,126455112474729),(586,122060489080974),(594,508966136889843753),(603,15101296836),(605,98967322034297),(609,8523595835),(610,2576128482901506729126833940480006),(611,7305658333200229924999),(612,69825297096763),(613,34156139369251540314693640),(617,119861264629965),(618,1639371844329504812),(619,83572547723273),(623,1153061709319905485),(627,1135039063399170220),(630,18777536198221792417160497933645725740),(631,1004424226965717044),(636,13503521126143398363182),(637,8892344074954224336948),(638,7423673909982550660257605707481129),(639,140204243296418),(640,810732055700734004),(641,74357830281905344559308966),(643,140203907670214),(646,631419546256495266526410383522),(647,131956831748201),(648,1144046262788341934),(649,633902378359595187678180262094),(650,1144046262788145326),(651,1144045712428351662),(654,4575269945379467411500),(655,32040076422541273222185026),(656,262474118076930293647676858374),(659,68723436593188),(664,631424986976076867163420983486),(666,927853685505220660),(673,110621398472192531379150926),(685,8560329705974465683654),(691,135255434133711),(692,9076838537839309504644),(702,562979093835259945),(704,8892190930023281205300),(714,118760410390675),(716,136903962099765),(720,16711712916),(725,77380144799411771631108148),(726,131406136729750),(727,572024229798355023),(729,16980517026),(731,1153061708313116862),(732,108313439240333),(743,136905372795105),(748,1751936540138848260),(749,122058542596243),(750,1769950938648330244),(751,1787965337157812228),(752,436899746758729745),(753,1751958533056086060),(755,1842008532686258180),(756,69827377856604),(757,108099036849946628),(758,3219733),(759,3252501),(762,3252503),(766,3318049),(768,3219749),(769,3252517),(770,2662693),(771,8117035810776129150997),(773,3252519),(774,252559716987521837668862312452),(775,1769972931565568044),(776,4169432579004298559535),(777,1783483730447679532),(778,14499618272979467206722),(779,1819512527466643500),(780,1842030525603495980),(782,572019281996005417),(783,3285297),(787,7181320245),(788,4094124070),(790,141304223744096),(792,3219781),(793,3252549),(794,3318085),(796,3187015),(798,3252551),(799,495453140528119846),(800,14942340130748496445506),(801,14610298737421724516418),(802,218259098591250),(803,219908701577234),(804,224306412544018),(805,57181517258799),(807,3187055),(808,3285359),(809,163426221028544491710826299398),(810,16980385988),(815,80273342496875),(816,756685010740740136),(817,1134987379439861884),(822,1143994578694602878),(825,1080944183911415920),(826,1035908187637710950),(829,684627416702812184),(830,1008886589873487968),(831,810728206269186100),(833,1117012568181407864),(839,140203907670182),(848,468430990793490473),(849,8855473082259450224692),(853,9445872508950931947689),(858,53332421533776),(860,508963937866604583),(862,127008694272147),(864,1121476580557750312),(865,508963939007627272),(866,132506990731460),(868,6641575533350331662388),(870,4612172457768168833068),(873,77380587498733948458254481),(874,262470492037476332793191841836),(876,33853833920188962826453008),(878,2435204417556077133828),(880,4649056922774018572332),(894,102266460979345),(898,9334935305787561263156),(904,1787965337627713540),(905,1085480221950484616),(906,792713258540826705),(907,9445746394416664862917),(908,69825498669118),(909,137451571470517),(911,468418346275381273),(913,1116972980930379896),(914,17614360195764927892965315670062546948),(915,62129588469808),(917,756686660008181800),(920,32038674249289998237212676),(926,12819202210),(932,9298240004618700030148),(934,1013422079700615318),(936,1148554259388268664),(938,72845935074558868163010695),(946,69827377741886),(947,1157564203730337832),(949,140202229752006),(950,468430990793293846),(952,1153060609606951132),(953,14563606552),(954,17593863946257),(956,9335115471767049961634),(957,1134986279256858705),(958,4161183766),(959,1153061709319864540),(960,2089113),(961,68726054076475),(963,8302030241950336450612),(965,141295700902008),(967,10268639272),(968,140204712886453),(969,140202833838296),(971,1153061709118619870),(972,8053391384),(973,1117024657037074513),(974,1135039063399309484),(975,468400752277356569),(976,3910984495093021786156),(977,1153060609002799292),(978,1153060608666992819),(979,4686022496006420889679),(980,508967238012510256),(981,2072795),(982,16980312212),(983,127558516768877),(984,1008926177124515936),(985,8006774240481503223942),(987,1482899),(989,122060488753294),(990,981897982156013608),(991,1126021967399051411),(993,792713258540793989),(994,14496727173),(995,69827377725500),(996,127558517137613),(997,1108009767845454002),(999,12818202662),(1000,4161183782),(1001,9445881522749001547998),(1002,122058542530583),(1004,1116994974048518160),(1005,1035947774888738918),(1007,9408947493956987895987),(1009,4026966052),(1010,137453853442267),(1011,4160954387),(1012,936861432166858888),(1013,135254427099271),(1014,62128917299292),(1016,127558515990565),(1017,8523227183),(1018,62128917299232),(1019,62128917282848),(1021,981897982156111924),(1022,508960088904769544),(1023,508960088904769561),(1024,896278454763593753),(1025,3557081110),(1026,4612235519711716900941),(1028,83015275585544),(1029,508960090515251217),(1030,563017029805252677),(1031,277331515939624790701357154348),(1032,1085495068713132201),(1033,120958897053836),(1034,468418346409599001),(1035,508960090381033489),(1036,8855193813450471309344),(1037,4026966036),(1038,1148553160077828243),(1039,508963939007643716),(1040,4169432591649823129647),(1041,2089179),(1042,8707709976289488437393),(1043,1139548159443697837),(1044,92368640614409),(1045,1010196854899879905402200621122),(1047,15570935971),(1048,123709957914774),(1049,238708374114467845),(1050,563000534983155748),(1051,127558516768901),(1052,14765490323),(1053,936845491127328910),(1054,563000534983155732),(1056,8892267487367984693388),(1057,53332622442513),(1058,1148553160883421371),(1059,120960977436820),(1060,563017031214342189),(1062,127006747730084),(1063,572024230469492830),(1066,1108009218089877702),(1067,792729751416569992),(1069,95669055668379),(1070,4685981958661636169750),(1071,495453140528185385),(1072,4686026999605779816518),(1073,69827377872990),(1074,140752589619408),(1075,1153054010859258063),(1076,1153045214564933848),(1078,508963937061052424),(1079,135802438254779),(1080,135255031529622),(1081,9335043388884110295188),(1082,124257968619629),(1083,1153060609606951100),(1084,17614360195764928003663795611616092181),(1085,13745371906055),(1086,572025879736934494),(1087,32038674262801896899411984),(1088,132506654916774),(1089,9335137998565172445353),(1090,936845489248206983),(1091,38387859393796452441759781),(1092,69825901010991),(1093,120960910557390),(1095,118757189034117),(1096,69827377872958),(1097,138004548583588),(1098,9335043388883439091857),(1099,999903580948406407),(1100,2089213),(1101,468430992672604201),(1102,16980312245),(1103,136354408792184),(1105,14765719705),(1106,1044962122310951047),(1107,122058542555271),(1108,792728651904958600),(1109,95119098388615),(1110,62129588469840),(1111,22542136057878),(1112,4685981960860727042128),(1113,1747420847360221188),(1114,68723436593172),(1115,2150158270771006118243477641134124),(1116,69827377856572),(1117,140750105337905),(1118,8389484636),(1119,10847144917140509089798),(1120,118761148956822),(1121,68725651243067),(1122,1148555359906676926),(1123,1117014218254172280),(1124,136349576364152),(1125,69827176046639),(1126,140204713017532),(1128,109408386940936),(1129,860257356205662311),(1130,314470623812366244741155962896),(1131,9408979023553701462238),(1132,2150158270771006118244577354039340),(1133,3288719382),(1134,572024230469156911),(1135,468430992672219143),(1138,8523702366),(1139,490925348289396781),(1141,572024229395554336),(1142,1787985132394176518),(1143,108312969494662),(1144,22542136057876),(1146,22542136057863),(1147,9445818437715709345954),(1148,110016861820450415651160108),(1149,14765162565),(1150,14765555893),(1152,118753631723543),(1155,8154397726069541183630),(1156,4021867623168180912174),(1157,1085481321462112396),(1158,132506654990481),(1159,33551713361930227492012084),(1160,9408947493957323702462),(1161,633901773564598933446817456290),(1162,9150557950242924298360),(1163,1153060607593136290),(1166,1117012568180719693),(1167,1153054008510218385),(1168,936845489248256133),(1169,1153060609002537147),(1170,108308875231240),(1171,32040297801484556246286402),(1172,797199263834374224),(1173,122408425186410819356295234),(1174,119688342092277903713206338),(1175,16711909524),(1176,14496768133),(1177,1080987069898653895),(1178,135254829613127),(1179,135254828965911),(1180,1108012516422893703),(1181,68726725247067),(1184,309519165997544756919495245870),(1185,990904630581035153),(1186,792713258406576263),(1187,5152341178370925285346085134778534),(1188,468427692124086289),(1189,468427692862636064),(1191,123709890871443),(1192,56628204453895),(1193,135255434182791),(1194,468430992672677956),(1195,42374132388109497791028127430919815206),(1196,131407076188294),(1197,53332622385169),(1198,56629010014249),(1200,855780146803818641),(1201,1108011966667079814),(1202,68726724976693),(1205,18777455063624665444250617059949461508),(1206,135805256892580),(1207,1085495068713197741),(1208,131952670613609),(1210,132506990731428),(1211,544992182982221832),(1212,16712057063),(1213,508963937061117969),(1214,508967238012370989),(1215,139104395952316),(1216,4161232934),(1218,17181941979),(1219,8187830325),(1220,4685981958111477760041),(1221,8523726907),(1222,1013431976714764369),(1223,33853944816841031409844268),(1224,544974042382540808),(1225,127008090144918),(1227,1085491220154384592),(1228,135254830153863),(1229,262463237744553761984097738756),(1232,135254427426966),(1233,16711925910),(1234,14497194132),(1235,1076417492459208774),(1236,140754200355032),(1237,122060287893639),(1238,16711925895),(1239,72846340682231216505757705),(1240,16712081640),(1241,56628405936150),(1242,1139543212446990500),(1245,118757524684936),(1246,1108007568016588935),(1247,2072729),(1248,999912929481638023),(1249,138003609223303),(1250,572025879736934462),(1251,9261373541367915528358),(1252,1071984270166999238),(1253,120960977109132),(1255,1843348),(1257,1843381),(1258,1153061706366836926),(1259,1135039063399170237),(1260,1126023616800710810),(1261,8707908162161353261224),(1262,981897982155882520),(1263,131956831363177),(1264,563017029805056045),(1265,15101296848),(1266,563000534513369133),(1267,1843408),(1269,468427692728123400),(1270,222657547345936),(1271,20771378196846996932004104412875571244),(1272,121504558719036),(1273,2150158270771006118243477641109550),(1274,490949539357368390),(1275,2150190453584585906418744278794244),(1276,98229908794118235862171714),(1277,468430988847120409),(1278,1004372544080191591),(1279,544994385696464934),(1280,14765719573),(1281,135254830006295),(1282,936862533758886024),(1283,837766848812695697),(1285,4575269945379467411493),(1286,2040049),(1287,633902075796053850299794063534),(1288,9076843046387410657455),(1289,4575269946479180365861),(1290,468427692258238472),(1291,123709958062288),(1292,468427692124217361),(1293,77380661434362020241326242),(1294,105010273099817),(1295,8228243265655498244148),(1296,837764099563708551),(1298,9445872508948784226466),(1299,11342733336),(1300,14496768093),(1301,9445872508950931685538),(1302,1126021967399051451),(1303,139104060399804),(1304,508960088904769543),(1305,508967237542346793),(1307,14905541226988338266156),(1308,17593863929873),(1309,4169459613796068098093),(1310,122060489080982),(1311,238718270792957957),(1312,1035926878462746676),(1313,1139532215585407016),(1314,121503618965536),(1316,77078245480481981489340606),(1318,120958896709765),(1319,999912929481638033),(1320,7637807827212045525128),(1322,508963937866588197),(1323,6494015102006911402117),(1324,127558852354181),(1325,7305671852795540676743),(1326,810729855536627764),(1327,544997684701659216),(1328,14631420101),(1330,936853736726339726),(1331,69822545518633),(1332,936828446482432135),(1333,139104396042404),(1334,1116971880478351369),(1335,468427692258304017),(1337,4685981958661636603945),(1338,9445579712296412626993),(1339,887284450722644065),(1340,906210496653181138927253831743),(1341,1315075283132653589),(1342,15089733919008555704326),(1343,1144046255204147305),(1344,2072817),(1347,468412845562855429),(1348,129757540163717),(1350,508967238281003105),(1352,126457864577158),(1353,16980517089),(1355,123709756735696),(1356,9298271534214540787908),(1358,1153060607593504956),(1359,74357128729086765144678408),(1362,77380144848943670346965168),(1363,1035947775090065607),(1364,572019281593229374),(1365,20771479616315401206964439781539463174),(1366,17593863946245),(1367,74357129233535011038216324),(1368,13154820189),(1371,1148540514217656372),(1374,15839592611),(1375,468430991464718404),(1377,139104395755683),(1378,1148539964663251094),(1379,60480119693319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2539998,get4 s2539998 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2539998 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x826110829f1449 0x26644d084db143d 0x59c33f896d08e2 0xe9c06880c50a02) (w 0x1fea110c3c90756 0xf942ab4283853a 0x2c605680b1077e 0xf8c0c980b30aad)) (q (w 0x158c05883a90756 0x158c19940b188ba 0x298426d86c48167 0x2c405987fb0327) (w 0x1c1c4528a590cfe 0x129c250845d0dca 0x1fea14ec4931482 0x10ac05b429f87f6))) (q (q (w 0x2de1d1839f14c2 0x162c1f480c90759 0x11a438584cd0ade 0x126c05b83338e0a) (w 0x296433f80eb0166 0x129c3728493114a 0x290422e84a10e0e 0x2074286429d853a)) (q (w 0xe8c14e870c8747 0x229452c867f1022 0x158c22e86e50e0e 0x1aec52084a70942) (w 0x87428a429d8926 0xf9455b84910aae 0x158c3f5899905f6 0xfec01c421d8632)))) (q (q (q (w 0x1174058821d0cfe 0x87426987fa843b 0x12ea10ec5630ace 0x14521f1c21d0792) (w 0x121c0bf83690866 0x11742b183b1091a 0x1f2c3fd4369895a 0x5401382490652)) (q (w 0x13a42ec84890c5e 0xc1c52f806500be 0x1c1c1be829d0df6 0x21340ae82ed014a) (w 0xbd405b8469099a 0xda407585630786 0xf2434f83c50dfe 0x8744528a590cfe))) (q (q (w 0x561f184ad08ba 0xccc05bc0eb016d 0x1c34059851908e6 0x296433f85630746) (w 0x542548811114a 0xcca10ec6bb08ba 0x11cc10e80b114c2 0xe8c38680b30a32)) (q (w 0x229452c867f0ac6 0x117400a84a91022 0x29841d5421d8d76 0xcce1e480c50162) (w 0x1fec058c0b70161 0x276c0b384db08da 0x5425480b308ba 0x2982007c00f043a))))) (q (q (q (q (w 0x3c26e84690162 0x5425480b308ba 0x63c3f88304801f 0x141c0b482ed00de) (w 0x1174239870d0d92 0xeb2058c4a90a32 0x17a40b383e9006e 0x11b438584cd09ba)) (q (w 0x117423987050d8a 0x184a05bc4a90a32 0x262c31e81cd0fe6 0x13a41798191031e) (w 0x2204243834f02d2 0xbec03783050e3e 0xb8c175867f007e 0x158c2398703016e))) (q (q (w 0x2c400784a908ba 0xa7400a821d0dca 0xccc49c8322801f 0x1aec1758a610a02) (w 0x137411040b18ac6 0x2c205bc4a90d8a 0x3c34f80b70792 0x5425480b3043a)) (q (w 0x2c6075867e802b 0x9a40de82430015 0x1bec06e80fb02e2 0xc1417682f1077a) (w 0x2de03782e3053a 0x177a10ec39f0b35 0x2a7c110c06500be 0xcce07383c28647)))) (q (q (q (w 0x1a7a1a7c077079d 0xce43c34369801e 0x159403686e48747 0x12b44e443b18e0e) (w 0xec41ad835f08ba 0xa741d183870d0e 0x24cc2b183328747 0xda419c84ef0746)) (q (w 0x1a7a1d1c4fb06d3 0xe2419986870bc2 0x13bc1f4836f06b6 0xda42b183a30dfe) (w 0x4c2199c339053e 0xe2414f4369810e 0xce409c8687053f 0xe8e1f4836f088e))) (q (q (w 0xef214fc339053d 0xe541ad80e70792 0x10dc1d1869f053e 0x16aa14fc33909de) (w 0xa7c37f844b0892 0x22ec294429f89de 0x1f1c35189c5051e 0x1fec553876b0e1a)) (q (w 0xfa41b7844b07ee 0xa7c383829d0672 0x103438583330e02 0x22c423189c48747) (w 0x1dac38683b18f8e 0x1c0c1d183931266 0xa7419c83e906de 0xccc380829f0e0e)))))) (q (q (q (q (q (w 0xc721d1c40d0e16 0x3b413c8115069e 0xf0c37e813501d6 0x1c342b088450582) (w 0xd7c1b083c90762 0x11241cc83931266 0x1c0c14f87070746 0x13bc1f4836f0d76)) (q (w 0x103438585650672 0x4441998701053a 0x15741e383ba853f 0x25421a7c35b0667) (w 0x10c43fd436191be 0x172c10443a38856 0x5162b081448413 0xec62df85611435))) (q (q (w 0xef20a2c5bf0289 0x235a1f1c0e70746 0xf96282842f0ac2 0x16a2059c4a90165) (w 0xd5c180444994f2 0x112e20a83710b4a 0xbca038c07114d1 0x118e18083090082)) (q (w 0x124620a83710881 0x9f42c5890f10c5 0x12ee2b787650f8e 0x134e22e84ad1149) (w 0x13be22a829f08a1 0x1a1a27dc29d0221 0x3f4158806b114e 0x1bec00586dd0fce)))) (q (q (q (w 0x4c2280c411007e 0x1a1c04381370b02 0x3fc07c806b01ba 0xbb426386868a0b) (w 0xac06e83051292 0x14142808aad00ca 0xdbc44245018822 0x14044ad84450d0e)) (q (w 0x9cc34f84fb0466 0xaec4a4450180e6 0x1416035803f0df6 0x9cc34f85010d0e) (w 0x82c0ff450189f6 0xe4c15f835f0a62 0x28404d833d0102 0x13c02683c283ff))) (q (q (w 0x1a1c118807303fe 0x1aec3fa84110a0a 0x9cc34f84370ac2 0x136280870709f6) (w 0x10cc07682c1112d 0x264a0ffc1390d0e 0x134c372433d85f6 0x1b62269ca41094e)) (q (w 0x25dc53981cd0fe6 0x256c19e870113f6 0x3b41de84110986 0x13ee03784d30e06) (w 0x1c1c118838f0141 0x1cc52d81690642 0x1c044ad8687010e 0xef419e84110746))))) (q (q (q (q (w 0x134c27d86e501da 0x1fec1d187ba8643 0x256c34380a1071e 0x4dc040873c89f7) (w 0x1a1a280c6bb0136 0xbb4208850114de 0x13ec029804b009e 0x13c17b84d30466)) (q (w 0x89227dc0530096 0xdf4241898b0d72 0x1bec27d87070d46 0x1c0417684d30e06) (w 0x8dc050422585f6 0xdbc1bf87070d0e 0x1b9403783070ffe 0x13c17684d3044a))) (q (q (w 0x34444742258096 0xb8c2ca867e89a7 0x124176830509a6 0x1641e483a307c6) (w 0xf24451829d0816 0x16841f08a608093 0x12c33f80c5125e 0x268c26983c11342)) (q (w 0xf2402487090aba 0x54380404981ce 0x10842e384ee87c7 0x39c02489ba8843) (w 0x159408840498792 0x13ee06b8a5c89df 0x26b44d180ad05bd 0x5438445018666)))) (q (q (q (w 0x143620583a28a0f 0xea2058c0ed0161 0x1034385450d8a1a 0xef411282fc8a63) (w 0x12d429d80b10b5a 0x14ee37f8709046a 0x133c20981ef11b1 0x1a8c43e87a9138a)) (q (w 0x13340ec853b0e0e 0x1a1c29887c70bd2 0x2dc4a484910dca 0x1bec00a82eb0e02) (w 0x12434f829d0e06 0xfa417184ef0e12 0xea428686ff053e 0xc0200ac4030756))) (q (q (w 0x541d440b7931a 0x13ec1128320802b 0x1a7c2778709002a 0x232112c6ff0092) (w 0xa0c112408d8baa 0x1f92112c319062a 0xc663fd828387f6 0x3b41de89c305ee)) (q (w 0x89400a84fb0746 0xbb407683bc802b 0x216c09842258602 0x3b404388ab00ae) (w 0x22415e813680af 0x1aec1d687b30536 0x26a190c4fb002a 0x1fc08e8231024e))))))) (q (q (q (q (q (q (w 0x15c27d83210162 0x8c450240578d76 0x15c14f83fb0ff6 0xc2402c89490d0e) (w 0x1c7c372830105da 0x1c2414e83c50dfe 0x54024869f078e 0xf60ad803c89df)) (q (w 0x15a0adc3fb1395 0x22c04e829f06b6 0x1a1c02c815b0ff6 0x1436024869f00d6) (w 0x45433f82f700ad 0x1640458131020a 0x1ac343807f0162 0xeb208ac0490d3e))) (q (q (w 0x143408a87fb07f6 0x4c208ac4ef05c6 0x3b404382f70a6a 0x4541d084fb00ae) (w 0x1a7c02c806b0d0e 0x19fa08ac0150092 0x1cf4455808114ae 0x22c0988137020a)) (q (w 0x8c42a582830ff6 0x37417686870786 0x3fc07d83070272 0x1a7c14e86bb022a) (w 0x1bfc1e387090092 0x184a08ac015078a 0x4dc38882b11302 0x22c01681cd0c96)))) (q (q (q (w 0x1fec0b889fb12ee 0x152c2b182830e02 0xbb434380dd0786 0x1bc40a806901f6) (w 0x1bec27781150dca 0x1bfc024869f0e06 0xf1c384829d078a 0x2044854069802a)) (q (w 0x4dc083822d0e7a 0x45604583b70262 0x3ec03f80590139 0x8ba04ec0dd0162) (w 0x1fc490822d8446 0x41408382f70cfe 0x45404e81310786 0x12434f86bb0116))) (q (q (w 0x274098422f802a 0x724040815a813b 0x274043808909f6 0x1fec08482830b06) (w 0x12434f86bb045e 0x1a1c1be870706de 0xf1437f806906fe 0xf3c3fd4069802a)) (q (w 0x2e4118807f02b6 0x27603480b100ee 0x9e20adc1390ee9 0x3740ad8687013a) (w 0xf1437f80490d3e 0x14d204ec015078e 0x8be09b81330116 0x494095829f013d))))) (q (q (q (q (w 0x1bf404082a50236 0x1aec11782b90e7a 0x2740ad86870257 0x541e286ff0172) (w 0xa0e03480490d3e 0xcae183832b0609 0x252418380450575 0x1c6432143a186fe)) (q (w 0x17bc11783710562 0x402280c1060e 0x29c07987030df6 0x152c08a8318808b) (w 0x1b0c17687070786 0x1a1c02282bb060a 0x3cc07889eb0742 0x1bec034809d0506))) (q (q (w 0xa74024869f0d76 0xf1c38483c50dfe 0xd5c4a04045802a 0x130c43183070e0e) (w 0x10ec21f83eb071e 0x15bc3e3858d013e 0x1bf438581eb0112 0x41c14782a90536)) (q (w 0x1bec07e811d024a 0x722034c0830d76 0x21c044867f007a 0x281c051809b066e) (w 0x20c35d811d020e 0x3fc34f403d814a 0xf1c283409d8092 0x41c37e4115802a)))) (q (q (q (w 0x13c025809b0262 0x1aec1da811505fa 0x1140418315002a 0x271455482da822b) (w 0x1bec38386a306fa 0x27a141c7190e02 0xac4141838f045a 0x21c0988137020e)) (q (w 0x20c19486bb01da 0x1bc02b86e48263 0xc8406e806900b2 0x12434f813109f6) (w 0x1c241e286ff053a 0x1142058015078e 0x12434f800f022a 0x11600a83c70e12))) (q (q (w 0x111c1f488fb1291 0x1ac1bf809d0172 0x1a7c02286870272 0xf1437f829d0092) (w 0x11600a83c70e12 0x20c09282230535 0x27a02bc6bb09f6 0x15e02b8069810e)) (q (w 0x1a1c1f482370106 0x124208869f12b6 0x1c1c1b780450746 0x541e286ff06fa) (w 0x12ec0a3870a813b 0x1c0c1be8707013a 0x104400a83c50dfe 0x15a04ec0450746)))))) (q (q (q (q (q (w 0x15e041838f046e 0x4b427d829b023d 0x45635d80870112 0x87c37e829b1025) (w 0x13ec0398278825b 0x4b408a809b024a 0x21f41f141158d76 0x1c1c08a82a90e16)) (q (w 0x11041f4808300ae 0x256c34383a3013a 0x1c2437f80450822 0x1a7c00a83c7078a) (w 0xcc1d640158092 0x414044867f0136 0x1aec092811d0536 0xf14210404589f6))) (q (q (w 0x27600a870d00af 0x7fc35d812d0089 0x27437f80150e1a 0x4aa022c0490d3e) (w 0x114041807f0162 0x1bfc0ff84fb0866 0x1c34024869f013a 0x1bfc09c8687002a)) (q (w 0x116024869f013a 0x190a08ac57f0a25 0x1efc3fd834d0646 0x1a7c38186fb014a) (w 0x5438685610092 0xbac1d6412b853a 0x4ac0a3c67f0263 0x1e5c2e2870706fa)))) (q (q (q (w 0x5438680450ac2 0x13ec04e86ff0222 0x7fe27d81468257 0x7fc052822101f9) (w 0x15fc3fd834d0c86 0x1c0c37d80dd0256 0x1c34024869f008a 0x23ec182412b802a)) (q (w 0x1bec1a686430442 0x12434f829d0e06 0x1efa0ffc2ed0222 0x2940ff87fb0afe) (w 0x158409583c309f6 0x13ec0a380150e1a 0x13445786e48257 0x5438680dd00a2))) (q (q (w 0x282028c0490d3e 0x2a7c343836f0dfa 0xf9c0378505021a 0x1343fd86e50afe) (w 0x15402782f70096 0x1aec09580510786 0x1a7c022829d0ac2 0x44400a870d0092)) (q (w 0x1fa2086c09d0dfe 0x141454f868706de 0x12c02686e500de 0x1441e18055009e) (w 0x12434f829d0ac2 0x13608880150e1a 0x12434f800f05f9 0x1a1a007c3150222))))) (q (q (q (q (w 0x164372800b007a 0x3f44578aad02b6 0x37437d814f01f2 0x13ec00783c30d3e) (w 0x1584024810d009a 0x1bfc00a870d008a 0xfb41f58433013a 0x27437f88990e16)) (q (w 0x2e1f480150e1a 0x1f4a007c5bd09bd 0x15e42da8287040e 0xe4280892e807b) (w 0x16f401e404d878e 0x14607689bc807b 0xc2a02ac7730751 0x940fc409d817a))) (q (q (w 0x3ea086c833017a 0x14bc22641119052 0x714339412b8a5a 0x7fe0378990828f) (w 0x51a10fc0c30dad 0x11a2063c0c701aa 0xffc3de40d594c2 0x32c06d422d87e6)) (q (w 0xa0e13e890881b7 0xa1e061849b067d 0xa7613388bf04d1 0x15b42a089a70b75) (w 0xb6e1a980268577 0xcb42f4832f13e9 0xc660fd88628617 0xcfa190c1070269)))) (q (q (q (w 0x2b0c10f40c38186 0x34e06980da843f 0x28aa06dc2b9021d 0x10d4562410f8b96) (w 0xc8e17a855a8573 0xd3a19fc5630ad1 0x12f4141434f86ba 0xd5e2e589128507)) (q (w 0x27ea1d0c49d10bd 0x126442e43a3893e 0x1b60c3806c87c7 0x1f6a210c49b0e85) (w 0x12843ac449d8936 0x13be009814689bf 0x152227dc109020a 0x1f8a192c325124e))) (q (q (w 0x141614988b903ae 0xc6063803104b9 0x31e13f827d04cd 0x144213fc4b30b9d) (w 0xbdc09b836d040e 0x107c227420781da 0xd5403a4507870e 0xd4c1a8886280eb)) (q (w 0x10241fc849c86a3 0x172c29c835f0d56 0x8cc24984d91106 0x22da1a9c9df091e) (w 0x162c06381d9099e 0x10b451e43558b1e 0x127620e8868885b 0x1a52286c10913b1)))))))) (q (q (q (q (q (q (q (w 0x103447e45118272 0x1fdc0c587068a27 0x14b622184110d76 0x2c419086fd1241) (w 0xb043fd822f0116 0x102c1fd86870866 0x1aec0228139053e 0x5438680490d3e)) (q (w 0x1584005852c808b 0x2e00a870d008a 0xeba022c3e90bd1 0xa0c2c7404985d2) (w 0x2052058c56f0bd2 0x204420422f894e 0xa7e1c8844e8507 0x218a1c8c5cb11ed))) (q (q (w 0x134425243af9256 0x14b62098940894b 0x1c3402b800b0dfd 0x38443d400b802a) (w 0x15e18f8114802b 0x148c29481d110fd 0x7461ab8596822b 0x2a137c26f0015)) (q (w 0xa8c00542998532 0xcc6198880c863f 0x25ba1abc35f0fbd 0xa12291c45d0952) (w 0x14c62bb82410566 0x22409a81130445 0xa6c09688568447 0x14ee1fd88468a6b)))) (q (q (q (w 0x44e08989610535 0xc822adc2bd0535 0x8ae37e822b0e7a 0x122190c861109d) (w 0x3a419e404987fe 0x122e121848a8acf 0x15a2b4c2710015 0x3240a340578852)) (q (w 0x1374507457f81ae 0xb1e163873d057a 0x63a2c0c7111259 0x38426281f901e6) (w 0x1f444d982b301be 0x1074286458582e2 0x5dc32581fc883b 0x7d615a81f509ee))) (q (q (w 0x230a0fec10d0e21 0x7cc50544f78522 0x14361348267018e 0x27da2cac9c70b75) (w 0x8ec3be826903e6 0x4cc1b5812e8b43 0x22e40eb825886d7 0xb9c27345ab8526)) (q (w 0x117420c846b0b5b 0x79a20cc1670956 0x77e0ef846b03ca 0x4da0f2c5c91351) (w 0x2f416541e780a6 0x95405d86528597 0x293441c81c48b63 0xcf6076833c8b7b))))) (q (q (q (q (w 0x170617a84310785 0x2a2e7c05d0071 0x32c12e426d84da 0x33c35940cb848e) (w 0x17461e383a6848f 0x51a2f0c84913dd 0x122c13540e981d2 0xb0a245c2d504ce)) (q (w 0xa4c1ac40e981d2 0xb0a1acc25305aa 0x2302072c0e901ca 0x170c4d440e981ce) (w 0xbd421883328587 0x10660db84188667 0x4d2257c4af1361 0xa32162c089058a))) (q (q (w 0xa36162811b0102 0xfdc277c01909dd 0x13ba1fbc405129e 0x1fc1cb4405803a) (w 0xe5e00684fb023a 0x13be285842f0fa5 0x101227dc4f11281 0x2ac1fec3fd081e)) (q (w 0x7961e381e48157 0xe41f380af05b9 0xd6413440af874e 0xf1c16143598476) (w 0xf1c19985ce8587 0x145413a84188667 0x25e425783230586 0xf1c199845d0956)))) (q (q (q (w 0x7960f28569049a 0xb0e14988e70b19 0x2852199c0eb077d 0x28b21f3c6851052) (w 0x13ac546440f8856 0x106637686f30a1e 0x1ef2255c2a10015 0x23624e808d10ce)) (q (w 0xf4424ec4230371 0x1c4e243d18ba6 0x133c43e84150826 0x1212257c8b109a2) (w 0x17241e886eb0552 0x1bb450686f3092e 0x169c15886f703ca 0x1bcc0f286ed09d6))) (q (q (w 0x133c0134485941a 0x143e44c86f6804f 0x174228ac2a10e35 0x206437545cf8816) (w 0x13b22f2ca0d07a2 0x1b9c2c482930522 0xfb41f581e50dda 0xfa4249859906fa)) (q (w 0x1bcc1e886eb0bca 0x15642e1856b141a 0x9c61e382710016 0x22404f8337074d) (w 0x20c09682d10536 0x1ef421a804c8ab3 0xf1c2e186b70ab2 0x241a2acc8230582)))))) (q (q (q (q (q (w 0x27542b5c1350456 0x102c3de84350116 0x1a1416088230ab2 0x170c3cc82710272) (w 0xf4437585650d6e 0x10d6208887c84e3 0x1bac09c82770d39 0x234c376455987a2)) (q (w 0x1be450686f303ca 0x10c42b5459984e2 0x1ef4342808b069e 0x1adc20583fb0ab2) (w 0xe0c026434f8b32 0x17441a786b70ab3 0x2914375434f869e 0x283437983d1069e))) (q (q (w 0x1adc4fe804c869f 0x1be42b781e50dda 0x28343798271069e 0x1212138c50f009b) (w 0xaa426685970ada 0x9c437c81e50832 0x172450683d10dd6 0x62a026c04d0dee)) (q (w 0x10cc37985610d6e 0x10cc07585da8317 0x35c09842718582 0xd3a20cc3e9069f) (w 0x1be413886610816 0x4dc02783c2890b 0x1214160843301da 0x9e2027c6f90ac2)))) (q (q (q (w 0x154c1d681170062 0xbc019835f0b76 0x4d411583cf013e 0x56c342808b00fe) (w 0x3bc2b0804d0d6e 0x9c433080dd085e 0x146416082b901da 0x13c411818b0f7a)) (q (w 0x1e0437c40318df2 0xdaa018c0310d3a 0x236c3084033820a 0x19405e80fa809f) (w 0xb441508278813f 0x1e4c4ea83f6822f 0xb0421385c708aa 0x25c449481168317))) (q (q (w 0xb042db84e907a6 0x14640c584270b8e 0x1bd437c80310dd6 0xdbc0cd4117809a) (w 0x1bac2e38427022e 0x1baa08bc6f90062 0x171c0468031078a 0x1bcc37c80310dd6)) (q (w 0x3ac3304031822e 0x45e31487a0811b 0xa543b2892b0c45 0x2714376418b82b2) (w 0x123a0cdc6f30062 0x248403e42958166 0x12c548407d8142 0x71c040883b0136))))) (q (q (q (q (w 0x71c548807c8137 0x1cf4084812e8543 0x14c050838f154e 0x8dc04d82a10096) (w 0x3bc35b81c707ce 0x14c150412f85da 0x1ea40e3820d026e 0xc8420880ef07ce)) (q (w 0x11f42a085a70562 0x4bc37984eb05da 0x352097c0310dda 0x203c254845d07aa) (w 0x1bcc26686ef0dce 0xc2c2f487c703b2 0x4bc17680310922 0x1102150c12f05ea))) (q (q (w 0xa841be802713f2 0x1bbc373830b0bd2 0x16f2150c03105da 0xa8c13c43218552) (w 0x43c0e082bd0722 0x290c19081c18de6 0xa8437b82f505f6 0x4bc1f380ef0d6e)) (q (w 0x702150c04d05da 0x1341f480ef0d6e 0x1bdc17d83210dee 0xfa4176812f07ce) (w 0x23f413c41c18542 0x3bc1be830105c6 0xa8402682ed07d2 0x185433784488547)))) (q (q (q (w 0x1982190c3710872 0x44a1b5ca4d1072 0x14d42ad807f011a 0xc1c02c86b706d6) (w 0xfac15182fb0642 0xfa419681c10ade 0x4bc23983e70542 0xbb437786e70062)) (q (w 0x17602e8130811b 0x2a097c0d70e55 0x36400541c193a6 0x136453086c481b3) (w 0x68e21981a28543 0x1ef2151c0d70a01 0x232c294432d8862 0x8f42d8436b89e6))) (q (q (w 0xe462b788490522 0xdde19883770611 0x2a155c2ab0015 0x914005425d84ba) (w 0x57e0af800a848b 0x2a0b1c1630015 0x93413c416582ca 0x59e126816684f3)) (q (w 0x2a05ac24d0169 0x2274005424d8512 0xf4e3db800a8513 0x2a1eac8fd0015) (w 0xab400543e78f22 0xe961d2800a855b 0x2a1fbca890015 0x118400544279562))))))) (q (q (q (q (q (q (w 0x34e069800a885f 0x2a22ac5130015 0x148c00540cb8196 0xa36146800a88c3) (w 0xc1a005c5150015 0x3ea1a8c35100ea 0x3bc13c44858e22 0x159403645018aca)) (q (w 0x962287c4a10a32 0x159413c425982a6 0x101228ac1870a27 0x266a291c3fb0816) (w 0x15ae11d826914ce 0x1c92262c2b30989 0x13141598257017a 0x5c411d87d114ce))) (q (q (w 0x28fa2b6c0e101be 0xacc2b54599817a 0x15ae0aa81530fa2 0x27ca2ddc08b0f85) (w 0x14941cd827d1196 0x218c44888b90f4e 0x222a13ec56f100a 0x15841e14525878a)) (q (w 0xa3416282988b93 0xf8419c8682851b 0xb162ea88648533 0x22a21f0c0071121) (w 0x6ee0dd86930fb2 0x13521edc15307b5 0xdac29645db866a 0xa442f484910882)))) (q (q (q (w 0x15bc1be84a10f8e 0x17be06e89b28bcb 0x7de0fb81fb0fa1 0x163c4f285730e61) (w 0x6d431582b683f7 0x83c0fb8528856f 0x176c4b245738946 0x15142c645db8352)) (q (w 0x184610788208a8b 0x140a288c5110d61 0x153448841838306 0xa540c987bc8a9b) (w 0xf141d94623891e 0xea40568aae8c4b 0xf7c125841b0072 0xa543118563045a))) (q (q (w 0xf1435b848f12e2 0x92e14f8110815b 0x279a14ac38b132d 0xa543de429f870a) (w 0xa56211829f045a 0xfcc20d8a010495 0x1a741e280dd052a 0xb8c05b424b8c4a)) (q (w 0xbb420180b7874e 0x92c05683c5077a 0xb8c112424b8846 0x2be2a583a7015e) (w 0x10140578999025d 0x4444f1836f071a 0x2e411683c50d6e 0xbb405b40af8846))))) (q (q (q (q (w 0x108c05780dd077a 0x1a74056822d078a 0x8b41d4824b0c4a 0x81c21e40af878a) (w 0x167c15884250116 0x107c35b80310336 0x1d341de40b7870e 0x462088c11101ba)) (q (w 0xe1c05b808b005e 0x66c15881110a0e 0x1a7405c841f062a 0xf1403c824b0c4a) (w 0x1a12017c9cf015e 0x1004171897b0a0e 0x2bc01786f70caa 0x1a74056824b0de6))) (q (q (w 0x179a017c3c50c4a 0x58c12e40ad8082 0x24ac18c8718815f 0x1994334880f0bc6) (w 0x2de2c484d50922 0xcb2088c1f70b4d 0x2341b641198856 0x1ef4311808b0712)) (q (w 0x4be08c802f0dd6 0x140434e83c91451 0xc1417183aa840f 0x3a408082ed00b2) (w 0x1bcc3de862301ce 0xea42f2840b07f6 0x1a741e480cf040e 0x1bac01886e70a02)))) (q (q (q (w 0x8961378207805e 0x18a43c1847709f1 0x62c3228677035e 0x111c197892d1256) (w 0x1f9c24886e70fee 0x5643b287191122 0x15bc2c786ef03b2 0x8b620589428317)) (q (w 0xd5404685631405 0x4bc37989710336 0x62c09c8685045a 0x1c643b284e90822) (w 0x12440ec81591122 0x1b9c37785e90b1e 0x12ac018853b0ade 0x1bac112869d01b2))) (q (q (w 0x1cf2017c207005e 0xf0c09b854f015e 0x46407682f70122 0xd41a18a610cc2) (w 0xbc1f4812507aa 0x36425583d30a76 0x229a017c2070d6e 0x1a1417387b30232)) (q (w 0xb8c164897112f6 0xab422a85cb0ece 0x26fc34e86b70512 0xc601786f70552) (w 0xbc37b89bf0a25 0x13437a402f8062 0xdf452f402f805e 0xd631d84628063)))))) (q (q (q (q (q (w 0x13646581ed0635 0x31c13581750f41 0x10c3be408d81c2 0x185401a40438fa2) (w 0xf142e68406806b 0x466139802e8123 0x94420283f51539 0x2a4c04885cd0552)) (q (w 0x4be136802e8123 0x138c2024159894e 0x44615a811082eb 0x1f202ec0d700b9) (w 0x22c3aa853f0342 0x8c056407d8712 0x1762056c3090602 0x28da0c5c0df01c2))) (q (q (w 0xba0cdc2b50a0a 0xd14466415f82be 0x1b2a0d0c31f07ce 0x9d401741ed8772) (w 0x10c421587b0840f 0x171415f82d0844b 0x94626788b08497 0x9b602180290bd5)) (q (w 0x9ce24b84a10e81 0xc9a13ac2ed0d41 0xb12144c41b083e 0x129c38f836f078a) (w 0xbc0a3827f0e46 0x1ac184429585c6 0xb3c226801f06de 0x13342c583e90baa)))) (q (q (q (w 0xb8c14483c5157a 0xa7e0a3856f05ba 0xcdc28b85d50a6d 0x19b414f831509b6) (w 0x19d424d82dd037e 0x6fe0a3827f0e46 0x4aa0b9c3c502e5 0x17a42b1848907d2)) (q (w 0x198c0a5866d037e 0x11ac2668147136a 0xf1414488ef05c2 0x5ca095c2dd105e) (w 0xb740a581470d1e 0x14bc4ba412b8256 0x158c44084890e2e 0x1a6c0f683cd0baa))) (q (q (w 0x23bc17081470256 0x7b2095c2dd0296 0x4ac25a84a9052a 0xc12095c2dd028e) (w 0x7c0ff802f135e 0x51c246894905da 0x52c47782e305c2 0x5ce095867d05ba)) (q (w 0x44418180750da9 0x259414981a500b2 0x22e419081590466 0xbc2f483ed07d6) (w 0x197c0e2849b094e 0x19f40a582e305a6 0x26d4331856f0256 0x13340a382e111de))))) (q (q (q (q (w 0x56624982dd157a 0x19d40dfc49f040d 0xb740ac86db03ca 0x9fe16e828702b3) (w 0x30c13f81bf0db5 0x51a0acc2dd02b2 0x2a405641bf941a 0xc841278313064a)) (q (w 0x17a445c83ed07d6 0x25d42b7844b099a 0xee40f6826f0186 0x158c0b9424f8d36) (w 0x1c8c0ac81470952 0xd9c2f34173837e 0x97405d80bd0442 0xfac14783130c86))) (q (q (w 0x16bc2f488b907da 0x6b213fc0b90ade 0x3f2143c147051e 0x179c110843f11be) (w 0xfac1898643015a 0x15042c8895507da 0x2ec05e82870b1a 0x9fc3718949003e)) (q (w 0x93c0b98675099a 0x19f40ac8147038a 0xb8c477814d0256 0x2b616e865f05a6) (w 0x2b413fc4ab04b9 0x23bc16e80b9029a 0x534477827e815b 0x278447c414d85ba)))) (q (q (q (w 0x19ac18983eb0ae2 0x53405d80bd0bce 0x1c7c17782f106ea 0x2af425a802f03fe) (w 0x93c0b98675015a 0x197c0e281470172 0x19f447782e305a6 0xb740df87230256)) (q (w 0x1c7c01740ad82b2 0x2dc55e832f096a 0xa4433685e9099a 0x51c41e8293050e) (w 0x7c169865f038a 0xb8c0ac82dd1292 0x23c205bc12b0cfa 0xc220b9c71f087e))) (q (q (w 0x69402c80ff087e 0x5cc01784b5046a 0x52c4778147016e 0x56416e8949003e) (w 0x2de095867d05c6 0x2de05b80d90299 0xc24180863d00c1 0xfb41f583210c86)) (q (w 0x15bc22584cd0bd2 0x289c0618975005e 0x2b405b83b903da 0xb4c32f81c5028e) (w 0xb740ac88ef05c6 0x1b7a030c12b0cfa 0xb740a380611502 0x2b6331821f00c3))))))))) (q (q (q (q (q (q (q (q (w 0x2de33181470b66 0x69a056c01b0159 0x92406d40c384de 0x4ae2c1840e81b7) (w 0xa620a5c4311355 0x108c112414d86ba 0x15e2b0805682b3 0x13ba0b9c3150325)) (q (w 0x15e41d841938abe 0x68e2b081a2834f 0x184210fc4bd131d 0x18421342258932) (w 0x93e25e880e8493 0x132089c55b0225 0x13cc27d404d83e2 0x7462e581d083e3))) (q (q (w 0xba13fc2d508a5 0x8a40174227844e 0x86610c802e8453 0xba118c231005d) (w 0x12d401742338466 0xa26256802e850f 0xba14ac4b1005d 0x1dc0174235846a)) (q (w 0x1ce039802e80ef 0xba0cfc19f005d 0x604017417f82fe 0x5760ae802e8303) (w 0xba0b0c161005d 0x694017419d833a 0x6160c38184805f 0x12e20b3c18702cd)))) (q (q (q (w 0x61c03d41a5830e 0x61e0c3827880f7 0x22e2036c51900d9 0x172213cc29307b6) (w 0xf2416c42998866 0xa64336856d0cf6 0x197c401857d01ba 0x2dc16f806105a6)) (q (w 0x19d414fc23b02e2 0xafe0a382870952 0x68c33682490bd1 0x11bc266853309ba) (w 0x93433d83a302a2 0xa1c2548675057e 0x2dc0a3806105c2 0xe8c0a8846c8347))) (q (q (w 0x68c33d806105c2 0xafc14f824c857f 0x8140c2424d80c2 0xb842b1848d090e) (w 0x19d2102c1a305be 0x11b2102c205049a 0x92c336424d82be 0x133441a85e9051e)) (q (w 0x11b4234815102ba 0xb84030824d016e 0xeb2125c1470466 0x54412583e90366) (w 0xb84030824d08da 0x13fa0d1c2050346 0x78c0b341b38ac2 0x11b20b3c46908da))))) (q (q (q (q (w 0x5240d141e3850e 0x59c25481ec840b 0xb8403081470346 0x7b6137811901de) (w 0x1840a382870499 0x12cc0b3424b85c2 0xb8403081470d82 0x5240c381e2849b)) (q (w 0xb8403081470346 0x12720a4c1ed049a 0x92a14fc3c50baa 0x6fc391424b8292) (w 0xafe0a481c0837f 0x8dc03e83270345 0x6b433685e9099a 0x2dc12481470956))) (q (q (w 0x11ba03ec1ed0292 0x19b42f484cd040a 0x4e400f84ab035a 0x9241708061028e) (w 0x52415f867d016e 0x17a20d1c1ed0cf6 0x8142e2866d10ea 0x9241708061028e)) (q (w 0x7a0d6c0b70292 0x14ec205807d06fe 0x6b406c83d50956 0x92403081a3088e) (w 0x7e0a482bf0cfa 0x1860e0837d0e6d 0x69454c407d8c0e 0x102c21883c30ac6)))) (q (q (q (w 0xb8c17683d50a46 0x128c2b2871f045e 0x3ec03080dd0eb2 0xba030c06f0eb2) (w 0x4d20d1c22902ba 0xdac36a41358112 0x15bc1f684150872 0x136c1738470835b)) (q (w 0x1a60968068840b 0x8f42938a7b04a9 0x4b6300860f0522 0x8f61f983ff13b9) (w 0x13a42a387cf1189 0x9260b8885f1136 0xa2422e8161106d 0xafe21a89ac82c3))) (q (q (w 0xb160ac82e70b9d 0x4da167c431149d 0xb661de82d3838e 0x6fa16eca6b0e6d) (w 0x4dc08281071442 0xac0fc42df8266 0x1cc4a242e1805a 0x6840a287b085ef)) (q (w 0xd6c55241a18d8e 0x158436384fe8603 0x4400b80ac8607 0x5fc28140ad8366) (w 0xc7c2cb417f852a 0x10a40ba877e862b 0x5d60a281a707fa 0x18fa055c1930155)))))) (q (q (q (q (q (w 0x8a429f419382e2 0x522114c28709ba 0xc66009801d0032 0x7400c8013003d) (w 0x57426e89748027 0x20411381e88033 0x574235401d82ba 0x73c0cc432189ca)) (q (w 0x270c4ac83ba8333 0xc962b085b50b6e 0xc9e15c842d0025 0x2312033c3d900cd) (w 0x22c009432d8aa6 0xcde0bc876c865f 0xc92169c2c105a5 0x21b21a1c2c10866))) (q (q (w 0x8c0fc406380c6 0xd1617086c3004a 0xfac1f6858909d9 0xd6e0c588b286ab) (w 0x7f616a81fd01f1 0x1eba00ec4e50039 0xa4c398435d88b2 0xd9e40d81f9116a)) (q (w 0xf3c0f4833b0725 0x25aa051c0810146 0xcee16a834506fa 0x131a1b5c4a10d59) (w 0xbec0c0807301da 0x18f417284628303 0xbee1be86430c66 0x9fa1c2c2f11461)))) (q (q (q (w 0x128c4d98385068a 0xe1e0cc86e084ff 0x167c31680570341 0x2be15580ae80af) (w 0x6863a1806f12ed 0x2092122c2450f95 0xaae18f816309ca 0x255c32581cd022d)) (q (w 0x129c0b889770746 0xfb41bd411780de 0x3cc2ff80cc86f7 0xada0dec1bd0316) (w 0xe2e13582690482 0x90e12180a704d1 0x162a1c6c23b0af9 0x184a0ecc58f03b2))) (q (q (w 0x3740ed4393890a 0x76e2b08325077e 0xbb417f88090b91 0x1cc03b814685ff) (w 0xec61fc8012864b 0x158400783e5007a 0x47408281488773 0x102c041807300ee)) (q (w 0xbda1ddc2350e26 0x174009801f0106 0x1b7417f8a86877f 0x158407e80ff153e) (w 0x4400b801e85ff 0x16fc1a440118036 0x6e08c86b0802f 0x440a24349802e))))) (q (q (q (q (w 0x6e1a4801b028b 0xd2640d88b506a9 0x21241a480b90759 0x158440f82bb05c6) (w 0xd261f4837d05aa 0x79e0e381e705f9 0x2e40fd83e90759 0xe1c1b387e305d6)) (q (w 0x1df40a4835582ee 0x37407680eb1006 0xdf416081e70532 0x1a9c354823b068a) (w 0x167c08c86ad0d4a 0x224a0a4c01b13be 0x162c2668469033e 0xd24462854d05c6))) (q (q (w 0xbb41b2881f0576 0x51a0cfc2c10ac2 0x3ac401877d06aa 0x1440cf829901ba) (w 0x1a9c354834506fa 0x8ec08c86ad0d4a 0x15842cf801b0292 0x171c0ed401b93be)) (q (w 0x4bc00d8149878a 0xbf402982d28037 0x67e1a7814680a7 0xf0c29180eb01da) (w 0x16ea029c56100a6 0x1a540edc231064a 0xae405b80dd02b6 0x1cdc02882c104e2)))) (q (q (q (w 0x14c0a2801b0ac2 0xbec0bc85e6816f 0x7ec1f683eb0626 0xe1c1b387e30176) (w 0x167c3be8803009e 0x7ee1a2837d0476 0x2640fd80dd0571 0xd3416a89df0036)) (q (w 0x279430941fb8582 0x2ec1f485df09ee 0x7cc0bc83670262 0x8406b877d1006) (w 0x9c415c814701ba 0x1440fd872f0e5a 0x158405b823b0582 0x2de02982d50036))) (q (q (w 0x3740ad81db0d21 0xb0402882b9028e 0x158405b873304e2 0x4bc0a480530036) (w 0x14e09c8a388037 0x1f9c3e880430675 0x442df80aa8087 0xac40b485948157)) (q (w 0xf0c06e877d1006 0x2de2b0850b05ea 0x92c06b82e90759 0x148c411840504e2) (w 0x6c2b080b712a6 0x6e00881b3025e 0x259205bc7111005 0x9220a3c1a9049e))))))) (q (q (q (q (q (q (w 0x15e42b089b3126e 0x5a0a4c7370e5a 0x24dc3ff4017828a 0x1ac43a187591366) (w 0x1e042b08149002e 0x8fa00bc01b094e 0xdf41218573070e 0x9fc0b8895d070a)) (q (w 0xe3404c86ad0d4e 0xfa427b4145894e 0x1df407d82b70c0e 0x86c2b983c301ba) (w 0x1ffc1be806f05da 0x129c1c685610b3e 0x176c27b41498036 0x1c4432587250cce))) (q (q (w 0x26cc037819101be 0x16640a4873f02e2 0x26411d838d028a 0x6c25382d50b3e) (w 0xf0c15c81e6828b 0x26cc4ae80dd0562 0x158400b81450e5a 0x39200bc7810036)) (q (w 0x145400b83c91262 0x440d940178036 0x23d417f4017802e 0x9741ab892081cb) (w 0x41c09381650dfa 0x1f414681c50a46 0x18406c80ed01d6 0xbb434a83c30956)))) (q (q (q (w 0xdf43fe806d0436 0x129c2b085650eb2 0x30c0d382c100de 0x2b4008801b0b3e) (w 0x3741934061802e 0x364116838b0582 0x1a04354859f0956 0x5c4252826f0a1e)) (q (w 0x1f600d837d044a 0xf54171894b0069 0x1fd422383d707d2 0xd61be86a906f6) (w 0x13f423184cf05c9 0x18e4327834d0042 0x17e400981c50c62 0xf4c41189530bf6))) (q (q (w 0x12ac06c822d0276 0x143c340837d0b3e 0x1f401a86a70ac2 0x1ab416a826f0036) (w 0x9bc00d84a700c2 0x230c15b4035802e 0xfa4245804f0dc2 0x36407d83ad0056)) (q (w 0xbb417183c301ba 0xdf43ff86c3094a 0x6c03785610b3e 0x6c03780e48057) (w 0x9741af832c809f 0x49c00f81651242 0xc9c20286fd01da 0xf4c411822d020e))))) (q (q (q (q (w 0x12ac06c828d0582 0xac02781390d22 0xb5403080350132 0x4400b801b094e) (w 0x15a015c0110366 0xac00b83b90156 0x53c17f40358022 0x1a9403784a70e1e)) (q (w 0xac00b801b0f02 0x141798814809f 0x248408b80c106de 0x16f40e283e90042) (w 0x1bf42f6863901f6 0x17e406e80ed069a 0x101408381270bf6 0x208c146813d064e))) (q (q (w 0x13c11682c107a6 0x1bc39784ab01b2 0x143c34587810d4a 0x6c25383030e66) (w 0x5c01a85610e6e 0x6e2002c0110056 0x10cc00283c50b8e 0x5e06881ec800b)) (q (w 0x15fc00dca610759 0x7e4505881a8057 0x1c4c19780a0806b 0x13c1c48012809f) (w 0x10a02bc2350e26 0x262c159806189d6 0x1862d1806080fb 0x18429487f30229)))) (q (q (q (w 0x83c519406180fa 0x284c12b40a189e6 0xb9422540ab84aa 0x19a40aa824f0c6a) (w 0x6a44b285db0a4e 0x2b61f583ed0ade 0x154428487c90025 0x1d42060c53f0a72)) (q (w 0x442b0803d001e 0xf64218692801f 0x932061c1730d05 0x159c0df40d181d6) (w 0x1dcc45140e5818a 0xa2423541078d5e 0x442ac85d0822b 0x2cc061411787d2))) (q (q (w 0x49e06786a68187 0x28a00ec2af0039 0x414192801f006e 0x6dc44a812105ee) (w 0x440408227055e 0x1dc426c80c0806f 0x8ec2b582568147 0xed41b640c182e2)) (q (w 0x80c1cc8431026e 0xb4436980130402 0x245c2ce82bd09c6 0x48600882a9130a) (w 0x206c45a82930da9 0x53c0a4ca7d028b 0xfb418988890876 0x9620aac4150826)))))) (q (q (q (q (q (w 0xbc416541798526 0x45c0c341a785de 0x6e615e82d0836f 0x4415489170432) (w 0x24741f841c587d2 0x1044209841500a2 0xefa0edc7210e96 0xc940f6c73d14a2)) (q (w 0x443d5801d0462 0x4e40ed803c803b 0x227c16f403d8d26 0x166c41384e30e7a) (w 0x3b400e803d0a96 0x1eac41c819f001a 0x44154858707d2 0x3639a81c50b96))) (q (q (w 0x8c4192803703d9 0x4415488390f56 0x7c0ca83ac803b 0x15ec05140378afe) (w 0x28e01682e4807b 0x45c35781b70019 0x1e2c0078174801b 0x45c1f4800d0ebe)) (q (w 0x4ca006c0110b0e 0x3e08288390ab6 0x254c0b0819f1192 0x1d040cac0110ac6) (w 0x1d2c39083e902aa 0x10ac01541558822 0xae0ca81810862 0xfa4015887d0e81)))) (q (q (q (w 0x5543ab880b0d26 0x3ac007402b8eba 0x61c015400f8022 0x45c39a86af001a) (w 0x254c0b0801e8057 0x22240a441558ac6 0xc4c0aa8741029e 0x1054007874b0e42)) (q (w 0xfb41f484110876 0x524189419587d6 0x15bc0a788890b5e 0x6de46482de8293) (w 0x30c0b0873d0856 0xefa0e2c0110032 0x88c09a83890212 0x8cc16382d10536))) (q (q (w 0x6da09ac011050e 0xac40e582cd149a 0x1d2c26187650daa 0xda20dbc0110e42) (w 0xefc46481bf0212 0x4d40db834d00ba 0x2224119859f001e 0xd2a02ec1c50e82)) (q (w 0x227c1c184db071e 0x52409c869300ba 0x1c843a581c50e82 0x1fc03b853480bb) (w 0x472084c011149a 0x32408288390226 0x17439a411d8022 0xfb41f481950eba))))) (q (q (q (q (w 0x17639a875d07d6 0x1bc01f8a7d01fd 0x1c84189834f003e 0x10ec20a800f0e96) (w 0xfac1f683e90822 0x5262b18952826b 0x3042cc82b30311 0x15bc44485a9071a)) (q (w 0x10ac0a440c18476 0x20c03440c38186 0x1d02034c011071e 0x1d2c01f80c30182) (w 0xe0c1d6403f8e42 0xfc0df80c9001e 0xac02e8135069e 0x1cd4357800d0eba))) (q (q (w 0x1722006c11707d2 0x9c4464801f031a 0x95a015c4330582 0xfe17280a3017a) (w 0x343af84190055 0x2041ca400d822e 0x14e40f4820506be 0xa9426e815d0452)) (q (w 0x149202ec2870466 0x2a9a041c41b083e 0x270c2b18915083a 0x12dc2bf82e71332) (w 0x113c1e2834f0752 0x20c1e283e90147 0x28a060c00d07d2 0xa7c00640a3878a)))) (q (q (q (w 0xf2c22840c18182 0x3406083e90ba6 0x464006c00d0846 0x245450e81e68183) (w 0x1dcc3a0814b0706 0x3940df82e701de 0x15401c83a7018a 0x3407783e90ee6)) (q (w 0x284400940558182 0x166c51787790aa2 0x152060c0110ac6 0x1a4a006c00d04ee) (w 0xdc076801d102e 0xaa43ab800d1072 0xf3a01bc735081a 0x4dc464807f00ee))) (q (q (w 0x1aba02ac2310116 0x3ac1e14037806e 0x1d2c3cd84ae80ff 0x1d5c13987570e42) (w 0x47400f40c38e82 0x6ea064c1091192 0xf0c39e88c900ee 0x227c17a808b00aa)) (q (w 0x604064840b0a46 0x205c00885630d26 0x30c3578757001a 0xde39a80370eba) (w 0x30e00687f70ead 0xac08480550a45 0x4e434984330582 0x1d7c35787350186)))))))) (q (q (q (q (q (q (w 0xfec0094037806e 0x29b407f40c38816 0xfec04380c881cb 0x227c02a8013092a) (w 0x102c03480c880ab 0x11c41cf80c880d3 0xef414384dd02ba 0x26c04080dd05ee)) (q (w 0x227c02a873d01f2 0x4411980e500d2 0x4c1fd80c8810f 0x20448582f70137) (w 0x1a4c03480550e7a 0x4411980870272 0x21e3578735006e 0x26a02ac06900a9))) (q (q (w 0x26e486818100d2 0x21c01b86af01ca 0x4e404d86928193 0x21c35787350192) (w 0xa4c3094087806e 0xdd4496409b8522 0x53c2ef8443088e 0x396388809a8193)) (q (w 0x1c843a5800d0191 0x32600881b30ebe 0x14ec040890b0d05 0x1a402a855b0e7a) (w 0x2ec06481390d26 0x1abc04380b9017a 0x4401b82330e6a 0x11c1834037830e)))) (q (q (q (w 0x100c04180a280ab 0x440e44069806e 0x21e008873c8103 0xc72051c0110535) (w 0x4443940c98022 0x43e008810e822f 0xcfa09ac01114c9 0x4410441898022)) (q (w 0x65600882c6831b 0x7420d9c0110455 0x4408941b78022 0x6ee00882de8227) (w 0xa8a0bac01102e9 0xa7c01b40118022 0xff4445403780d2 0x2afa034c9a105ae))) (q (q (w 0x1e3c01b41bf86e2 0x7261098988838b 0x293a0e8c3c9006d 0x1ec0e38aa7026a) (w 0x227c26980e90296 0x4041fd840b0d06 0x3bc06780e7020e 0x1ee01b81d1038a)) (q (w 0x231a067c2911281 0x158c16b81071342 0x39c03d80ef03a2 0x1ee1038037806e) (w 0x1360b6804d0321 0x1f12083c3c7006d 0x1f1433d40d781ae 0x10cc19989ad0022))))) (q (q (q (q (w 0x157403440118aba 0xccc0a580c8826b 0xeac49783fd0706 0x37407d80b90f8a) (w 0x4d6037855d026a 0x5c413480dd00d1 0xf02034c55d0476 0x3420a5c55d1002)) (q (w 0x1f142208411135a 0x52c06e80fb0172 0xd0a068c37d00de 0x1664072414b8b86) (w 0x8ec40d88891366 0x1d1c38e81e50e7e 0x26b419980c881cb 0xeac49783830a46))) (q (q (w 0x157407280b90f8a 0x1d6c0f2814a8193 0x4d406887590192 0x79403486a68193) (w 0x17bc4b140698192 0x794353855d057e 0x1a435886ad0d66 0x1ec06480110192)) (q (w 0x360838037001a 0xccc33e857f0f89 0x462ae82c5135a 0x42034c3ff0025) (w 0xdc006810707a2 0x942006c03704ee 0x46209892b06e6 0x26c401b84b30019)))) (q (q (q (w 0xa2a006c037001a 0x117408a4037816a 0x66428e407b899a 0x34604381ba8193) (w 0x206a00bc0c5002d 0x104c20a85e1019e 0x22241be849704a2 0x9a062c87d0ade)) (q (w 0x24b40d388b10c66 0xdf424b82510826 0x1f8a013c0c510fa 0x15c34a40c582ae) (w 0x1dc2067c05900d6 0x1034090403d807a 0x11ac0ef85ac81cb 0xa2422e803708da))) (q (q (w 0x2e407287430ac6 0x734052865281cb 0x207c29581550082 0xb8c26683830d86) (w 0x952020c46d08d6 0x1f8c0a8823b01ca 0x1b0c07b87f6814b 0xfa43d6875909be)) (q (w 0x2e41d583a905c6 0xea4206873681cb 0x39605c800d01ca 0x117419183fd0751) (w 0x39435386b10512 0x8ec12a80b9014a 0x18430387f4814b 0x1cfc3a2894906fa)))))) (q (q (q (q (q (w 0xb8c00689df0e76 0x47a030c0b9075a 0x11ac2c98557016a 0x1842b1828908ba) (w 0x175c05c82a9081a 0x55205ac00d0aca 0x11b4072c3831072 0xa2422e82a9081a)) (q (w 0x15942eb80b50e5a 0x117402040b5801a 0x1a9c352837d0512 0xb5405a836b0d5a) (w 0x1f8c0a8823b04aa 0x27c40304041801a 0x18611d82550e8a 0xb9c0a189d70245))) (q (q (w 0xdc236846b073e 0x2d62b1828908ba 0x54405a80610e59 0x8ec12a80b90fc6) (w 0xad439840b58b0e 0x1acc03d88b881ef 0x1174191407b8d4e 0x18603081078512)) (q (w 0x298403081070e59 0x95405c83ab08be 0x54403d80b50476 0x10602080a50fc6) (w 0x8842ef805504d1 0x10c15a86130e22 0xb5411d807d06fa 0xd1403e80f680ab)))) (q (q (q (w 0x22404040618086 0x3ac06d807b826e 0x21c4a481550d22 0x11b419082e30706) (w 0x18439f828908ba 0x3a052c1510132 0xe0c0aa8189073e 0x277c0b0845d08da)) (q (w 0x5440e980a50926 0x296006823b04ae 0x2f41be819900a9 0x3941d640558176) (w 0x2d605c873f081a 0x2d4250809900a9 0x296006828f014a 0x1540cc806104ad))) (q (q (w 0x1d3c26f875906fa 0x156006823b014a 0xe1c26681ef0a55 0x10c144845d08d6) (w 0x1d143a9803b06fa 0x10e0068a7f0eb6 0x152422586470a85 0x2433c800305c2)) (q (w 0x6d430c836700c2 0x44428280990c26 0x18611d82570ade 0x116c27382b103b9) (w 0xdc235846d0fa2 0x1d1c22e85210ac6 0x18424984a113be 0x8ec00a825702a2))))) (q (q (q (w 0x342b781110a0a 0x9a4023832a80c3 0x18cc2ef87110442 0x2d616a80990c26) (w 0xfa432384910a85 0x2433c811f0a92 0x6d430c8563006e 0x277c3a3845d0c26)) (q (w 0x2f405d80b50942 0x175c08880610172 0x294282856f0522 0x8ec2b2804300aa) (w 0x472021c28f001a 0x62434580eb073e 0xb8c1c1897b02aa 0x8ec12b815108da))) (q (q (w 0x58414487330942 0x156006872d08ba 0x20e400d82f9033d 0xa24190840d022e) (w 0x1862b1853b08ba 0x102c042823105a1 0x77c08f811b010e 0x158c03085d7006e)) (w 0x584144800d0aca 0x15401bc0b908ba 0x10e14780430e5a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,2089081),(3,314468809833471633322033012780),(4,26643054691),(5,16778747956),(6,983093),(7,14899970195),(8,555408117558433722567942185758991324012610),(9,14631420108),(10,1677885447),(11,10268876934),(12,132506654711848),(13,120960910475412),(14,76473413536707948762505256),(15,9798992004),(19,2576175538829649066691018667499545),(21,140204376621176),(23,8560081975006121230376),(24,544997684701659233),(25,113812205387923),(26,4575269943729864425492),(27,628946084029554729127231422485),(28,14765719685),(29,17047003262),(30,77380587593332632524816559),(31,11953832471272177942553),(32,628946083770976005643596898344),(33,628946083770750803121770135577),(34,121504558719084),(36,1013428677172691077),(38,4685941425711475925000),(39,8892312542607792283784),(40,135254830080135),(41,53327991832593),(43,1085487366695616552),(45,508963937195270151),(46,1153054010791796776),(49,508963937061052421),(51,53882311630898),(52,123709890969806),(54,1116954836974510097),(56,936832844864520327),(57,79723788034088),(58,69827377619015),(59,79723788017704),(60,127008694272207),(61,8191210154922366648465),(62,314470925970250352033154793497),(63,135254830006419),(64,12483674284),(65,15101321436),(67,1564844),(70,32038821890800980639031303),(72,2072801),(76,131948576833633),(77,14610384314609596538926),(78,14499438108649850052614),(79,29138736037893),(80,572019281592967209),(81,1548462),(85,37480611401553047779131412),(86,21104030011616000391473313777149452329),(87,97868145918004),(88,4686035995257410584622),(89,16175128783),(90,39878949484324154851468084920755306500),(91,14647012061240398913540),(96,626468995062089384895389860012),(97,1810638),(98,10773168784164031627268),(99,4094124054),(100,307043285808356583421398958126),(101,103365100068916),(102,88255421988844984502124548),(103,76171218948218057182617609),(104,999893685343649912),(105,81922609283096),(106,1062977070576648398),(107,1769605),(108,1220660),(116,118761148956825),(132,120956010930216),(134,29139205824517),(135,139104395952302),(136,69827176079407),(137,103913916342413),(140,1253416),(142,120956346589329),(147,126453837250584),(149,14765744315),(150,118781573940566444449562664),(151,426024),(152,14765162629),(159,26106183779),(160,26374619235),(161,138554573168781),(162,2535563670948496279326199267049492),(163,309518863065059534166198542389),(164,15503966343),(166,1117015317967151224),(167,2147688455),(170,127008492372008),(171,1315075283132653572),(172,14966947936),(173,53327991848977),(174,11611185192),(175,11073388584),(177,11611185204),(178,11074052148),(179,8560307171478016008233),(185,132506655080653),(186,140754603188464),(188,562979093499682836),(189,10847144907794660253702),(190,9298172442926566744188),(191,9076883578784056729640),(192,127003324899368),(193,74357830281905344559308935),(194,95668719894569),(195,136349642825769),(196,127008492945540),(197,1751936540608749572),(198,16980517041),(201,495453140528119849),(202,9445877012551364821183),(203,1819512526996881452),(204,508963937866719277),(205,14905541237436584550453),(206,11074084904),(207,131956160479366),(208,76170812696508421869215769),(209,8892375573760450822184),(210,1117024664621465641),(211,2150190460838805019495259122638869),(214,1416267480067650672120021707233110163949305900),(217,122057670140046),(218,1806001728584532012),(219,9335178533710866284751),(220,140750106263727),(222,257511477366028790703314886677),(223,468430992605569092),(224,1843252),(225,12684795957),(228,4685981958111477702673),(236,68727664771117),(238,140753394712749),(241,1085491768164909096),(248,314474553079813667132507963450),(250,572014334193319983),(251,7449518127),(252,3557064724),(254,1787958191271911444),(255,544974042382540825),(258,132506722082980),(269,74357128729086765748715545),(270,9335178530960812056764),(271,4132561606655657492524),(278,112712559526033),(279,544979540074897433),(280,11879456808),(281,16174686248),(286,1013431426018902040),(289,2550308883),(290,1108009767845453876),(291,139647976980504),(301,74352775256952973648199705),(302,846774597487591476),(310,2287634976262810951701),(311,1253428),(314,896273507364093993),(316,38388006927186405009727496),(318,314474553079809162984198832194),(320,53881573187643),(321,1085481871016599694),(323,16175145000),(324,15638257704),(330,132506789404712),(334,10847144909993683369990),(335,1974497),(336,1139543212379816142),(339,140754468872411),(341,1139507474359001140),(342,17181941812),(347,4649056922773817245740),(353,563017027187785773),(359,113812205387921),(362,67),(363,135254628827286),(364,1035949974582968470),(365,11953990116502334439494),(366,8892371098198235644000),(368,4630945797),(370,178125984538628),(384,9445818463005751959728),(389,572025879132741702),(393,15053020595190753755202),(394,1153060609606910004),(395,68725986926624),(396,119860593524789),(397,554003234286264358),(399,16980090932),(405,1459223458570371076),(408,68727664648261),(411,468430990793162759),(414,15503917191),(416,14647012061239526465542),(418,508963939007504389),(423,1802373),(424,572025879132758024),(425,139103656943721),(428,309517048311104395588531273732),(429,19948899517284195561037828),(430,127554355568739),(432,468430992672440327),(433,4649056921673768730646),(435,37782842811416859837104132),(437,1080947481573662744),(443,4612235519711314026504),(449,1827013),(453,4649056913427028819990),(454,68723033874473),(456,2576175538828173128982547298197510),(457,2150098843603384418173728474595332),(459,72543666685635768194596997),(461,68726725271643),(462,213861052080146),(464,544996034964144169),(465,56627600588825),(466,71334962280983321713606708),(471,1002769819828112259811612655682),(472,139103053660364),(473,15101264025),(477,8892253962825206505512),(489,1204276),(490,14765555764),(493,4021858611570007154696),(494,32040076413527476763377691),(496,2576175537922954643422806941384748),(497,572019281995571222),(503,3837206520499544596488),(507,129757539770420),(528,1135033558257049705),(535,120960775774260),(548,110621398517234025747955790),(554,16980148276),(555,139648111247486),(560,132506654711860),(561,12027745566500336549956),(576,29140346839060),(586,122060489080974),(594,563012081197359145),(597,1548340),(603,15101296836),(605,4686036002956072681524),(609,8523595835),(610,2576128482901691196567571035996166),(612,69825297096763),(613,34156139369251540314693640),(618,1639371844329504812),(619,83572547723273),(623,1135039055815188585),(627,1135039063399170220),(635,68725651234869),(636,13503521126143398363182),(642,69827377405997),(646,4575269945378930466838),(648,9297843639466133823521),(650,83571004317737),(651,1144045712428351662),(654,4575269945379467411500),(655,32040076422541273222185026),(656,262474118076930293647676858374),(659,68723436593188),(662,21104030014093391627327606410210394158),(664,69823015378970),(669,14698381460),(673,110621398472192531379150926),(674,68726724984883),(691,127008089776263),(692,2039860),(703,16107348102),(704,2576128492272046993798199070875652),(706,314468810350093051878153986073),(716,238718270792998917),(720,2150190453584585937943940529537028),(725,572025875709927444),(727,572024229798355023),(728,163426221028544491710826356742),(732,108313439240333),(736,135255434059926),(750,1769950938648330244),(751,1787965337157812228),(756,69827377856604),(762,3252503),(766,3318049),(769,3252517),(770,2662693),(771,8117035810776129150997),(773,3252519),(774,252559716987521837668862312452),(775,1769972931565568044),(777,1783483730447679532),(779,1819512527466643500),(780,1842030525603495980),(782,572019281996005417),(783,3285297),(787,7181320245),(788,4094124070),(793,3252549),(796,3187015),(800,14942340130748496445506),(802,218259098591250),(803,219908701577234),(804,224306412544018),(805,57181517258799),(808,3285359),(809,163426221028544491710826299398),(848,468430990793490473),(858,53332421533776),(862,127008694272147),(865,508963939007627272),(870,4612172457768168833068),(876,33853833920188962826453008),(904,1787965337627713540),(906,792713258540826705),(908,69825498669118),(911,468418346275381273),(914,17614360195764927892965315670062546948),(915,62129588469808),(932,9298240004618700030148),(946,69827377741886),(957,1134986279256858705),(958,4161183766),(965,141295700902008),(974,1135039063399309484),(975,468400752277356569),(977,1153060609002799292),(978,1153060608666992819),(980,508967238012510256),(981,2072795),(995,69827377725500),(1000,4161183782),(1002,122058542530583),(1009,4026966052),(1011,4160954387),(1014,62128917299292),(1018,62128917299232),(1023,508960088904769561),(1025,3557081110),(1026,4612235519711716900941),(1029,508960090515251217),(1035,508960090381033489),(1037,4026966036),(1039,508963939007643716),(1045,1010196854899879905402200621122),(1048,123709957914774),(1051,127558516768901),(1052,14765490323),(1060,563017031214342189),(1066,1108009218089877702),(1071,495453140528185385),(1073,69827377872990),(1079,135802438254779),(1080,135255031529622),(1083,1153060609606951100),(1084,17614360195764928003663795611616092181),(1086,572025879736934494),(1091,38387859393796452441759781),(1092,69825901010991),(1096,69827377872958),(1103,136354408792184),(1110,62129588469840),(1114,68723436593172),(1118,8389484636),(1124,136349576364152),(1128,109408386940936),(1130,314470623812366244741155962896),(1134,572024230469156911),(1138,8523702366),(1141,572024229395554336),(1142,1787985132394176518),(1144,22542136057876),(1152,118753631723543),(1158,132506654990481),(1167,1153054008510218385),(1168,936845489248256133),(1169,1153060609002537147),(1170,108308875231240),(1173,122408425186410819356295234),(1174,119688342092277903713206338),(1178,135254829613127),(1181,68726725247067),(1187,5152341178370925285346085134778534),(1188,468427692124086289),(1193,135255434182791),(1197,53332622385169),(1198,56629010014249),(1202,68726724976693),(1211,544992182982221832),(1213,508963937061117969),(1214,508967238012370989),(1215,139104395952316),(1219,8187830325),(1220,4685981958111477760041),(1221,8523726907),(1232,135254427426966),(1234,14497194132),(1241,56628405936150),(1247,2072729),(1248,999912929481638023),(1250,572025879736934462),(1255,1843348),(1265,15101296848),(1266,563000534513369133),(1267,1843408),(1269,468427692728123400),(1270,222657547345936),(1279,544994385696464934),(1285,4575269945379467411493),(1291,123709958062288),(1292,468427692124217361),(1308,17593863929873),(1309,4169459613796068098093),(1316,77078245480481981489340606),(1322,508963937866588197),(1328,14631420101),(1331,69822545518633),(1333,139104396042404),(1338,9445579712296412626993),(1339,887284450722644065),(1342,15089733919008555704326),(1344,2072817),(1355,123709756735696),(1359,74357128729086765144678408),(1363,1035947775090065607),(1365,20771479616315401206964439781539463174),(1379,60480119693319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2539998 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x18240d7817b0c51 0x37c31085dd052e 0x74c16a850d0316 0x184c29080b680ab) (w 0x13c4231406185aa 0x133417186390062 0x55c235846d0bfe 0x341be819902a2)) (q (w 0x216353845d0512 0xa3c042803703f1 0x1ab41a286b30d4e 0x10c006836b0d4a) (w 0x25f439240378082 0xb541be807d09d6 0x1f8c014849b03ea 0x3411d82550176))) (q (q (w 0x40c38885f68083 0xacc14284130efa 0xa416a85770986 0x8ec12a80bb0fc6) (w 0x67c076801c8087 0x4941d688390b72 0x1d6420680858552 0x10c39281cb0a0a)) (q (w 0xa405c80bb0082 0x26416a87e304aa 0x3411d849b03ea 0xdf403e80c88083) (w 0x126c0fa82d5004e 0x24aa013c00d0476 0x224423d807d8616 0xb4415887d10eca)))) (q (q (q (w 0x4e42eb86910462 0x185c50581fd0b0e 0x7d416a85650c26 0x126c04c8041051e) (w 0x296006823b04ae 0x103400e80530d21 0xa44063875901ba 0x2640208027014a)) (q (w 0x24b2052c00d0936 0x3cc078871113d6 0x2ec39280c70992 0x26416a80a5017a) (w 0x3411d849b03ea 0x2e404240a58082 0x14143ac8035081a 0x9c05281cb0352))) (q (q (w 0x264020823b03ea 0x194a013c00d0936 0xb542068607029e 0x8ec12a80bb0936) (w 0x38419b4041801a 0x133c55583eb034e 0x1043b0896509ee 0xd141be82d50e4a)) (q (w 0x8ec12a80bb0936 0x192c3d44041801a 0x216006849b03ee 0x126c3f18a550081) (w 0x106042837d001a 0xc1c1eb81a71471 0x202c09c881713d6 0x103400e869700d6))))) (q (q (q (q (w 0x374388809b0ec2 0x214020819906c6 0x9c3ad837d068a 0x126c04c82d50476) (w 0x75c443401d801a 0x95401480bb0e4a 0xb54006823b0fc6 0x126c0fa8034804f)) (q (w 0x34275898b0476 0x201401f897a8053 0x7f4014856f027a 0x185c2fe86130c66) (w 0x126c0fa84eb1316 0x184c1a0800d0476 0x2b1c11d81f505aa 0x34275898b0936))) (q (q (w 0xa40e78a3a8053 0x13ac0fa898b004e 0x7439987390e5e 0x3401b849b0476) (w 0x46008887c803b 0x180c1a2851d0189 0x262c1be897d0c26 0x185c30c80110d52)) (q (w 0x13ac042897d1316 0x1aa435286b306fa 0xdc24d801d0d5a 0xe72008c00d05aa) (w 0x17fc09f85490d6a 0x10542d2401d82ae 0xb4361402789e2 0x104454f403780ca)))) (q (q (q (w 0xc1a020c95b007f 0x1fd202fc2f100be 0x2161be84a704b6 0x4600685150021) (w 0x2372052c5150019 0x4205bc20f07de 0x1a2008c00d000a 0x552034c9e3152e)) (q (w 0x2443a186bd0846 0x3160528011078a 0x5f411782ed10a9 0xe4403040c786de) (w 0x21240a7810d0222 0x108c43840c98ade 0x126024839681b7 0xcf44f381890afe))) (q (q (w 0x1d1403c84030846 0xb541e280c901c3 0xb84031813c8193 0x5430b80610bfa) (w 0x44428284a1116a 0x27b2031c00d0ade 0x18340cd804700b6 0x2ec078880304ce)) (q (w 0x15bc0888063017a 0x384006823b0942 0x11e06483c5086e 0x206c00a829300c1) (w 0x31416a804680b7 0x2e44e740478022 0xe4a064c8f100c7 0x5bc26240e1916a)))))) (q (q (q (q (q (w 0x3c4401826706b2 0x8ec2cc80e10176 0x15bc05b884901c3 0x44064806f05aa) (w 0x3425080c5008e 0xe40418188808f 0x1d1401cc3c50806 0x852023c011008e)) (q (w 0x105c32c861f030e 0x22b439388630702 0x6c418884bf0ea6 0x314023830f0356) (w 0x128400884370aca 0x20c50b4047801a 0x12844be836f0806 0x20e1e284eb001a))) (q (q (w 0x4404184370051 0x2443b04083808e 0xa2041c0110106 0x7e2014c56f1092) (w 0x206c032829306b6 0x18c39480ff01f2 0x2342062c4370052 0xf144f383bd06de)) (q (w 0x37407a80c98846 0x8ec40d829306c6 0x18c072c00d0942 0x10dc0418029018a) (w 0x1612014c0470022 0x31600682d50942 0x31403180e511e1 0x11c00880290106)))) (q (q (q (w 0x22b41b789e68053 0x3425080110052 0x1d62014c00d000a 0x11e01480110122) (w 0x414041c149003d 0x1f4406e82b10266 0x14842118021013e 0x1d1c00a811100c2)) (q (w 0x34002875b0e7e 0x1d6c282856f116a 0x622030c00d000a 0x100c4f380790092) (w 0x108c03080b9078a 0xa400880470e7e 0x12653380e0808f 0x1d1c38e88f102f2))) (q (q (w 0x1bc00680050eb6 0x11c03180910eb2 0x322023c0290022 0x4f403580fb01ba) (w 0x184c30b81fd0bfa 0x1d1c21b823b03ea 0x1d642d588b50936 0x34002875b0122)) (q (w 0x11c014801100c6 0x11e04886b08053 0xc00080e30539 0xa401c86a680c3) (w 0x11c00840638022 0x35c00f40c58052 0xf1416c80ed01d6 0x21f420884730022))))) (q (q (q (q (w 0x1435989c50562 0x31401486ad001a 0x2a043a1401180c6 0x3fc09c82dc8053) (w 0x18e0fc815100d6 0x7a062ca810d29 0x15406180211072 0x18c062890d0302)) (q (w 0x206c0fc8015051e 0xdfc02040158476 0x158c01f40218272 0x1cdc3bd851112b6) (w 0x44540806b0126 0x7c215800e807f 0x30c1dd81090026 0xfc062890d0302))) (q (q (w 0x4401480150172 0x1d1200ac011053e 0x2a043a74029800a 0x560088015007f) (w 0x3421083530019 0x1560b980128083 0x5fc06180810256 0x158c059845d0032)) (q (w 0x4400a804100c7 0x1060028760802b 0xf8200ac0a50029 0x23ac22484f90826) (w 0x72049c56f062e 0x1f1c05e80bb087e 0x8ec2b7881b0fc6 0x21c48f401d8a0a)))) (q (q (q (w 0xc342a1405d80ba 0x16a062c6450c8e 0x152406280030176 0xa4404d81b50012) (w 0x4b43378093003a 0x15bc08885050476 0x19c404e81fc803b 0x1414049814f0cde)) (q (w 0x1cb202dc56f0222 0x7616a873b003a 0x72007c00f003d 0x4400a851900c6) (w 0x276075811c803b 0x1cec024c04900b5 0x129c037827905aa 0xb54024405b801a))) (q (q (w 0x34253806f04f2 0x10ec21c821a8093 0x22f447285630822 0x12600684a70092) (w 0x59c1c18149001d 0x117425480c3069e 0x12402d400f8166 0x7400a80110a32)) (q (w 0x54007872c802b 0x42007c01d0022 0x3e0078015853e 0x137402c892508e1) (w 0x8200ec1a302ba 0x294031402180d6 0x3400780290022 0x1260028738801f))))))) (q (q (q (q (q (q (w 0xd7c206803d0a2d 0xa1c26c85390a7e 0x74164807a807b 0x104406e816900ba) (w 0x994147869508f6 0x9ec4c584c304ce 0xd4055825500a6 0x3c11d849b03ea)) (q (w 0x441438a81001a 0x1ac1bf8096803b 0x44c38a8444806b 0x3f44f580dd125a) (w 0x1252029c0a30112 0x22402980cf0856 0x53c2ef80350d2a 0x14e051823305aa))) (q (q (w 0x142400f80c30139 0xbc105807300ee 0x3c4044880302d2 0x7340ea80530a22) (w 0x10c3f1872502a2 0x654168828f0146 0x126c0fa859f08e6 0x8cc16a800f0476)) (q (w 0x44143800d1502 0x1f5202cc0bb017a 0x4c07e808b0862 0xd429d8695019e) (w 0x754102808700a6 0x16c40a881cb039a 0x2a0416a849b0fc6 0x3411d814f050e)))) (q (q (q (w 0x19c23a85a4806b 0x24b40d384430aea 0x14ec06789eb0656 0x177c31b8035051e) (w 0x8ec24d814f14fa 0x2e40068a8105aa 0xca01ac0bb017a 0x14ec00f801301d6)) (q (w 0xbc166807300ee 0x14ec0ce8056805f 0xbc0a887e3051e 0x1df440182b102d2) (w 0xd428880f10776 0xa1c00e80b900b2 0x445408233001e 0x745408736803b))) (q (q (w 0x76008803f0022 0xbe143819505a1 0x10200ec0150039 0x4400e80339502) (w 0xa44021401d801a 0xfe11d8878806b 0x261c01f809f06cd 0x126c0fa85050ade)) (q (w 0x17a2021c00d0476 0xc241ba843f043e 0x10c38880f505c2 0x7d4309803f03fa) (w 0x261c282823b0936 0xd600680350ade 0x3e405d8a7d0c91 0x2b1c23f843b04c6))))) (q (q (q (q (w 0x22f447286271122 0xd418884bf0982 0x342b789870936 0x218c23a8066806b) (w 0x190410f839b0bd2 0xc1418482ef06f2 0x1c4407a813d05c2 0x184c02185fd03fa)) (q (w 0x126c0fa88b50c2e 0x15bc4c385050476 0x13d41ee4043801a 0x13dc4c58531066a) (w 0x10c01f829112ca 0x14144c380350e5e 0x3424d823b03ea 0xfac0a340358ade))) (q (q (w 0x146401a403f89ee 0xa7c008801d001e 0x135449d40358022 0xc241ba843f028a) (w 0xb84032866b037e 0x126c3928619021a 0x7e40e9823b116a 0xf0a021c00d1036)) (q (w 0x13741c1808110de 0x1164143846b03c6 0x120c23f82b105da 0x7ac0bb81f70fa2) (w 0xd8c06e80df0086 0x8ec3a987290936 0x74c0a88519000a 0x3440d828f03f2)))) (q (q (q (w 0x1ce42ea802e8087 0x11cc40d828f0086 0xbe00680050466 0x69c26a83eb0b15) (w 0xc6c24183170cce 0x5dc0fb80f10e22 0x3424d87250b42 0x10e11d80bb017a)) (q (w 0xfc1b8805f0ca5 0xa444b284f7066a 0x2ec006849b0086 0xb6c189403f8476) (w 0x69c53e847d0c6e 0x15042b883ed06c2 0x126c01f82c313ca 0xa7c39c823b001a))) (q (q (w 0x143948753005e 0x4428c801d006a 0x1d4a00ec00d001e 0x27fc2c2402f800a) (w 0x1e7a01ac00d02e2 0xd201fc1530902 0xd6006849b05aa 0x25744bb864b056d)) (q (w 0xbc01f806f001a 0x126c5408041116a 0x3c008800d006a 0x191c2a4403f803a) (w 0x85c17289488087 0x192c30d862f13d6 0x26cc4bb818b01e2 0x1bc00682d50936)))))) (q (q (q (q (q (w 0xcc0064053817a 0xa7c02987388067 0x3401a8519000a 0xcc2a2825280a7) (w 0x54c1ed879f039e 0x4401f803500a6 0x1bc006800f0936 0x1840ab400f803a)) (q (w 0x26c2fa86030c16 0x206c358856f0222 0x440fc815114d6 0x1435986a70d52) (w 0x76007823b001a 0x14140a88a6b0d61 0x74007801103f2 0x3c00286b30d4e))) (q (q (w 0xfe4087401d801a 0x117426c817f01aa 0xce2b182950166 0x242a480a90189) (w 0x20413d8613036a 0x4b433785190032 0x8ec00e86a90222 0x15bc2b1845d02fe)) (q (w 0x4435380330d62 0x3c00680050d66 0xcc28286b08013 0x1acc35380110012) (w 0x26007800d000a 0x24239803d0021 0x4435885cb0466 0x46007800d000a)))) (q (q (q (w 0x200c23d8375075d 0x6607183050612 0xc00082e1004a 0xd9c006849b05aa) (w 0x22d430786170be6 0x6200ec88903f2 0xb5400182e10046 0x218a001c00d0936)) (q (w 0x152423b847900fa 0x8ec2b782430152 0xa00cc00d0936 0x17c400c80bf0002) (w 0x222416a81b50c2e 0x149c13682668003 0x2001c23b0566 0x74001860f0be6))) (q (q (w 0x1435988890d52 0x60068009001e 0x3c00080150d49 0x141400840018022) (w 0x3c00680050d66 0x2cc15040018002 0x145400040038f56 0x10241d84001801a)) (q (w 0x129c05684f68013 0x143ad400f801a 0xe0c028801e8023 0x17a200aca610262) (w 0x1d9438c81f1035a 0xfb441540199122 0x26cc480885e803b 0x46400040238c3a))))) (q (q (q (q (w 0x8e2758023004b 0x5c22080710ef5 0xeac1f483470672 0xe0c39b8319074e) (w 0x104421184310856 0x1d0c4ae82b105b2 0xce00080e7004a 0x172c1d481c30f45)) (q (w 0x21c27081b6806b 0x268455382d90a96 0x102400480e90862 0xcc2e582a7006a) (w 0x41e4800101ce 0x17a4194821e8067 0x10c4215801d0632 0xac415982d90c32))) (q (q (w 0x5c44ae85af13fe 0x299c006838d05aa 0x4073856f004a 0xb8c50c813a806b) (w 0x17f433783ab0126 0x49c00786170c1e 0x3bc16a80350e76 0x40128a67071a)) (q (w 0xe9c10f8044801f 0x10ac0ac8a610652 0xac415982d90862 0x94533838d12ba) (w 0xd6007800101ce 0x3c01a829f0e59 0xcc00083c90a32 0x298412383aa801f)))) (q (q (q (w 0x3bc16c84310856 0xf24000800d000a 0x26cc4ae80dd0562 0x400780338e8a) (w 0x3e0068025000a 0x4c20482e7074d 0x1d6416c84310856 0x944ae80230562)) (q (w 0x1d0a01ec00101ce 0x3c000803d137e 0x8e0118034807b 0x4041d58a770e59) (w 0x407781270766 0xf407380230e7e 0x41e4800f0002 0x9400280010066))) (q (q (w 0x269418c400f801a 0x5c07382d71342 0x158c00083c90ace 0x3401284a7001e) (w 0x14ec11680128003 0x3e000826e801b 0x18a009c0010489 0x5e26f8421094e)) (q (w 0x1b62011c001025d 0x8e401082650566 0x12ac06c825d0a9e 0x54402681710e9e) (w 0x1bc4bb83a3039a 0xa7c39b40258002 0x9628c80250067 0x12ac34a80d90019)))))))) (q (q (q (q (q (q (w 0xcc010c0010042 0x943a185630166 0x3c02086b1002e 0xdc05a40178046) (w 0x68439b83a30422 0xbb415a83bd078a 0x37406f825f0822 0x18744c583a10326)) (q (w 0x128c23984eb07c6 0x6144a340258eb2 0x6cc00f81b91242 0x10c404583d30292) (w 0x10dc01085d70956 0x1d6425180050aca 0x1a2010c0010ac6 0x1cdc1e28079018e))) (q (q (w 0x117403686950042 0x128c01287430ac6 0x1ac42b280170eb2 0x5e011800f0082) (w 0x115412e854f0029 0x32c3d5840d01b2 0x160430e40218002 0x20a012c2d507c6)) (q (w 0xb3a019c2eb0706 0xf4c0cf800d01da 0xd6000840d01b2 0x63c043891f09ad) (w 0x15441d2815102c6 0xc7c3d188770f4a 0xc35381710b96 0xe00084a709b2)))) (q (q (q (w 0xf0c234854b0439 0xbb42668459077a 0xc423f80dd0822 0x13ac1f1861d0742) (w 0x159435381a502e2 0xc7c35680050d66 0xc600084a70006 0xbb4019838300fd)) (q (w 0xf62b182e3103e 0xc356803108aa 0x8c00b8001094e 0x11c3524003801e) (w 0x5a001c00f0006 0x54401040319502 0x115201fc2a90746 0x439f86c305c6))) (q (q (w 0x78423380c08083 0x49401082e708ca 0x420680d908aa 0x1bc154803f0082) (w 0xc00b8031094e 0xd434540038046 0xab439982c900da 0x129c2b281c1063e)) (q (w 0x3ac49a403f8002 0xb8c1c1803303fe 0xfc00b40418ac6 0xe01880030046) (w 0x400185690eb9 0x40af8020802f 0x400b831f002e 0x53446483c28043))))) (q (q (q (q (w 0x58c04085090a7a 0x154418083f7074a 0xc543d280090a96 0x172c0c6897f1246) (w 0x26000831f09b2 0x1a4c15580870069 0x1d044c481c9041a 0x1d5c0488735063e)) (q (w 0xc00b80210012 0xf4c01940218002 0x1702018c00108aa 0xc401040358ac6) (w 0x5d43af4021802e 0xc00480210f16 0xe0008569002e 0x9d2004c0010ad1))) (q (q (w 0x70439640178562 0x7c04780808043 0x21c0b2800b026e 0xf0c057825d0a96) (w 0x104417680dd0472 0x1d94350826b04ca 0xf4c25580d90006 0x2702005c00102e2)) (q (w 0x6c1c1801f076e 0xf541a780150752 0xac415a80b107d2 0x36429d83d30006) (w 0x2cc02a40158002 0x14ec00a800b0d4e 0x9bc25380d90956 0x20c435240318002)))) (q (q (q (w 0x1c134841301ba 0x134417680750a8e 0x217c402847f0822 0x2714275861d04fa) (w 0x1aa42b782d502e2 0xeb401a80c2800f 0x254c13380d301ba 0x1d9400c84110482)) (q (w 0x42b186a905aa 0x17a429687ec807f 0xfc1598619003a 0x28401e8027094a) (w 0x1aa42b782d506fa 0x9e00180070d4e 0x8f425b842f0065 0x9c35283c500f2))) (q (q (w 0x1ab425380070d4e 0x413780030062 0x4255800c800f 0x9bc00386ae801b) (w 0x20da003c0010046 0x65a013c00102ca 0xc6135826702d6 0x3c35780050d65)) (q (w 0x1e741d64007800e 0xc2c380d9015e 0x2a007c0010aaa 0x2e00084ab002a) (w 0x19bc32881410085 0xd44448876509f2 0x5ac014803d8ade 0x6f4131826102e2)))))) (q (q (q (q (q (w 0xb5447880fd014e 0xfe000806f094e 0x1344ff81cd11a9 0x129c0b883a312ee) (w 0x12c1b6404380de 0x10c444884e9003e 0x400183d3002a 0x22c1c48921009e)) (q (w 0x12ac11b800d0a76 0x4e4021868d01b2 0x1160008003007e 0x2e253800b0e59) (w 0xcc4066860505c9 0x10c04a871f005a 0x129c0b883a312ee 0xb6000856f00de))) (q (q (w 0x402281c10015 0x3415882ce8017 0xe2c34b826501ba 0x73432581390472) (w 0x25dc01d804904ba 0x36425581710746 0xbc0148005053e 0xfc03784a70016)) (q (w 0x7a005c0010006 0x4c08580810306 0x12ac061801b023e 0x12a4013846101b2) (w 0x42b180b308ba 0xfa005c00b0027 0x6e008873f005a 0x5ac13182610079)))) (q (q (q (w 0x23c407e80a7037a 0x403784a705aa 0x17a426683f6804f 0x10c402883e9003e) (w 0xf4c020800d07aa 0xc09c869101b2 0x7e000856308ba 0x9c00f80390e65)) (q (w 0x2c008801b08e6 0xdc012400b8006 0xa02008c4a30746 0x1f1c49684590c8a) (w 0x1d9438c80190e92 0x5411683e90fce 0x1a3406c84ab07aa 0x1b0c25282e30022))) (q (q (w 0xb542c3809906fa 0x1bc2b783770a32 0x4001800b0946 0x9f41ae847e8023) (w 0xe8c27589ff02a2 0x6625182d502e2 0x2c00c80110041 0x14640d280010006)) (q (w 0x8c00584a300da 0x23b44964011800e 0x1f1c25d80b1011a 0x186200cc00105aa) (w 0x6421d801d0986 0x2141be87ff094a 0xd4428c82d50132 0x1bc2b78377016e))))) (q (q (q (q (w 0x146c1cd40198946 0x12fc208851f0436 0x6f413188910eca 0xd4416a88f101fa) (w 0x128c037856f06ee 0x764018401b8002 0xeb401a83e901ba 0x1a2c020800d002a)) (q (w 0x36425581c10e5e 0x17f400080030ade 0x158c00c801b027a 0x4423980030016) (w 0x8c00584a300da 0x3c2384011800e 0x146436182e308da 0x5c1de400f8076))) (q (q (w 0x35c22b842305b2 0xa40078049078a 0x140378519034a 0x1c011800b0946) (w 0x132c366400f8022 0xf5423783e9099a 0xdf436184a505c6 0x401d806f0006)) (q (w 0x36c06b8456802b 0x158c00a8049078a 0x128c002800f08ba 0x4400380230016) (w 0x5c416a81bc800b 0x21a005c001093e 0x22c1c482cf0506 0x23c409c8693001a)))) (q (q (q (w 0x1cd406c80dd0016 0x342005c0010382 0xe2414189211192 0x8b4006889f0116) (w 0x2c0ad8693046e 0x12ac0e0873501b2 0x4c3a0400b8002 0x1400380230016)) (q (w 0x13ac2eb8a74800f 0x161c2cf856f1312 0x972005c0010956 0xac0b288370aaa) (w 0x11cc0d2800b0ebe 0x1cd406c80230006 0x12ac00387570382 0x772005c001000a))) (q (q (w 0x50c273811b0252 0x102c01a88c907ee 0xf4c01983d50186 0x3642c3859f0bae) (w 0x12ac0e080070006 0x14005874108ba 0x154c52440038002 0x594098825d0186)) (w 0x1d7c160802b0866 0x2c3a085630006 0x400280d90956 0x12)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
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
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h44 h58 h59 h64 h78 h79 h92 h96 h100 h106 h107 h114 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u43 := (R u107 Z2170 107)
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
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
  have u105 := (R u121 (R u107 (R u106 Z2093 106) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2539998 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1158 85),(R u106 Z2367 106),Z3489⟩,⟨(R u78 Z287 78),(R u21 Z1456 21),(R (R Z2618 u59 59) u179 179),Z3895⟩,⟨(R Z613 u80 80),(R (R (R u36 Z1839 36) u44 44) u164 164),Z2838,Z4043⟩,⟨Z972,(R u36 Z2030 36),(R u121 Z3144 121),Z972⟩⟩,⟨⟨Z35,(R u96 Z1217 96),(R u107 Z2414 107),Z3598⟩,⟨(R Z404 u80 80),(R u96 (R u78 Z1538 78) 96),(R u36 Z2664 36),Z3926⟩,⟨(R (R u78 Z721 78) u80 80),(R u101 Z1896 101),Z2875,Z4097⟩,⟨(R u92 Z1033 92),(R u106 Z2156 106),Z3227,(R u92 Z1033 92)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 (R u27 Z1248 27) 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3663⟩,⟨(R (R Z484 u14 14) u42 42),(R u96 (R u79 Z1589 79) 96),(R u37 (R u21 Z2719 21) 37),Z3991⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1937 101),(R u57 Z2923 57),Z4151⟩,⟨(R u85 Z1066 85),(R u107 (R Z2220 u105 105) 107),Z3296,(R u85 Z1066 85)⟩⟩,⟨⟨(R u36 Z151 36),(R u27 Z1355 27),(R u114 Z2577 114),Z3767⟩,⟨(R u27 Z520 27),(R u101 (R u65 Z1704 65) 101),Z2794,Z4015⟩,⟨(R u114 Z925 114),(R u101 Z1988 101),(R u121 (R u107 Z3037 107) 121),Z4167⟩,⟨(R u85 Z1108 85),(R u101 Z2304 101),Z3322,(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u85 Z1171 85),(R u106 Z2372 106),Z3500⟩,⟨(R u79 Z334 79),(R u85 Z1490 85),Z2642,Z3905⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R (R u36 Z1844 36) u44 44) u164 164),Z2842,Z4047⟩,⟨Z990,Z2047,Z3178,Z990⟩⟩,⟨⟨(R u1 Z43 1),Z1221,(R u107 Z2420 107),Z3609⟩,⟨(R u1 Z415 1),(R u96 (R u78 Z1542 78) 96),(R u114 Z2674 114),Z3934⟩,⟨(R u79 Z762 79),Z1905,(R (R Z2884 u64 64) u184 184),Z4101⟩,⟨(R u21 Z1046 21),(R (R u106 (R Z2166 u105 105) 106) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1280 121),Z2472,Z3670⟩,⟨(R u106 (R u78 Z492 78) 106),(R u96 (R u92 Z1639 92) 96),(R u101 (R u85 Z2745 85) 101),Z4003⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1941 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4155⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u107 (R u106 Z2253 106) 107),(R u96 Z3303 96),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨Z158,(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R u114 Z2588 114) u122 122),Z3816⟩,⟨(R u107 Z547 107),(R u106 Z1756 106),Z2806,Z4021⟩,⟨Z936,(R u101 Z1998 101),(R u92 Z3098 92),Z936⟩,⟨Z1128,Z2329,Z3328,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1195,Z2382,Z3519⟩,⟨(R u79 Z344 79),Z1507,Z2646,Z3914⟩,⟨(R u78 Z703 78),(R u37 Z1885 37),Z2854,Z4086⟩,⟨(R (R Z1014 u28 28) u148 148),Z2057,(R (R (R Z3184 u58 58) u64 64) u190 190),(R (R Z1014 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z64 65),(R u96 Z1225 96),(R u107 (R u79 Z2426 79) 107),Z3633⟩,⟨(R u65 Z440 65),Z1553,Z2680,Z3938⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1910 37),Z2893,Z4136⟩,⟨(R u21 Z1052 21),(R u107 Z2201 107),Z3258,(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z128 65),Z1305,(R Z2484 u80 80),Z3706⟩,⟨(R u106 Z500 106),(R u96 (R Z1656 u80 80) 96),Z2768,Z4007⟩,⟨Z883,(R u37 Z1960 37),(R u121 Z2939 121),Z4159⟩,⟨(R u21 Z1080 21),(R u106 Z2261 106),(R u96 Z3308 96),(R u21 Z1080 21)⟩⟩,⟨⟨Z172,(R u96 (R u92 Z1433 92) 96),(R (R u114 Z2593 114) u122 122),Z3821⟩,⟨Z566,(R u36 Z1775 36),Z2814,Z4029⟩,⟨(R u27 Z945 27),(R u36 Z2016 36),(R u57 Z3111 57),(R u27 Z945 27)⟩,⟨(R u21 Z1133 21),(R (R Z2354 u14 14) u42 42),Z3417,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1213 96),(R (R Z2408 u15 15) u43 43),Z3525⟩,⟨Z380,(R u96 Z1527 96),Z2654,Z3920⟩,⟨(R u78 Z715 78),(R u101 Z1891 101),Z2859,Z4093⟩,⟨Z1022,(R Z2062 u100 100),(R Z3207 u122 122),Z1022⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2437,Z3642⟩,⟨Z459,(R u96 (R u79 Z1582 79) 96),(R Z2698 u100 100),Z3983⟩,⟨Z795,(R u101 Z1933 101),Z2907,Z4140⟩,⟨(R u85 Z1061 85),(R u107 Z2213 107),Z3262,(R u85 Z1061 85)⟩⟩,⟨⟨Z141,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2488,Z3754⟩,⟨(R u106 (R u78 Z504 78) 106),(R u37 (R u1 Z1677 1) 37),(R u114 Z2790 114),Z4011⟩,⟨(R Z908 u50 50),(R u37 Z1972 37),(R u121 Z3026 121),Z4163⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3317,(R u21 Z1085 21)⟩⟩,⟨⟨Z184,(R u92 (R Z1444 u91 91) 92),Z2610,Z3825⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1810,Z2829,Z4033⟩,⟨(R u27 Z956 27),(R u36 Z2024 36),(R u121 Z3132 121),(R u27 Z956 27)⟩,⟨(R u21 Z1143 21),(R u106 Z2361 106),Z3469,(R u21 Z1143 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1159 85),(R u106 (R u78 Z2368 78) 106),Z3491⟩,⟨(R u78 Z288 78),(R u21 Z1462 21),(R (R Z2619 u59 59) u179 179),Z3899⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2839,Z4044⟩,⟨Z981,Z2031,(R u121 Z3150 121),Z981⟩⟩,⟨⟨(R u1 Z37 1),Z1218,(R u107 (R u79 Z2415 79) 107),Z3603⟩,⟨(R Z405 u80 80),(R u96 Z1539 96),Z2665,Z3927⟩,⟨(R u78 Z722 78),(R u101 Z1898 101),(R (R Z2880 u64 64) u184 184),Z4098⟩,⟨(R u92 Z1035 92),(R u106 Z2158 106),Z3231,(R u92 Z1035 92)⟩⟩,⟨⟨(R u1 Z102 1),(R u57 (R u27 Z1251 27) 57),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u78 Z486 78),(R u79 Z1595 79),(R u37 (R u21 Z2720 21) 37),Z3992⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1938 101),(R u57 Z2924 57),Z4152⟩,⟨(R u85 Z1068 85),(R u107 (R Z2222 u105 105) 107),(R u96 Z3297 96),(R u85 Z1068 85)⟩⟩,⟨⟨(R u36 Z154 36),(R u27 Z1358 27),(R u114 Z2579 114),Z3769⟩,⟨(R (R Z534 u15 15) u43 43),Z1712,(R u114 Z2796 114),Z4016⟩,⟨(R u114 Z927 114),(R u101 Z1995 101),(R u121 (R u107 Z3039 107) 121),(R u114 Z927 114)⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z3323,(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1180,(R u106 (R u78 Z2373 78) 106),Z3501⟩,⟨(R u79 Z335 79),(R u85 Z1493 85),Z2643,Z3909⟩,⟨(R u78 Z651 78),(R u37 Z1875 37),Z2849,Z4048⟩,⟨Z992,Z2051,(R (R (R Z3179 u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1222 96),(R u107 (R u79 Z2421 79) 107),Z3610⟩,⟨(R u1 Z421 1),(R u78 Z1543 78),(R u114 Z2675 114),Z3935⟩,⟨(R u79 Z764 79),(R u37 Z1906 37),(R (R Z2885 u64 64) u184 184),Z4102⟩,⟨(R u21 Z1048 21),(R (R u106 (R Z2167 u105 105) 106) u122 122),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1048 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1282 u91 91),Z2475,Z3697⟩,⟨(R u106 Z495 106),(R u96 (R u92 Z1643 92) 96),(R u101 (R u85 Z2746 85) 101),Z4004⟩,⟨(R u85 (R u65 Z868 65) 85),Z1957,(R u121 Z2935 121),Z4156⟩,⟨Z1076,(R u107 Z2255 107),(R u96 Z3305 96),Z1076⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R u114 Z2589 114) u122 122),Z3817⟩,⟨(R u107 (R u79 Z551 79) 107),(R u114 (R u106 Z1758 106) 114),Z2811,Z4025⟩,⟨(R u27 Z941 27),(R u101 Z1999 101),(R Z3099 u122 122),(R u27 Z941 27)⟩,⟨Z1129,Z2332,Z3412,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1201,Z2385,Z3521⟩,⟨Z353,Z1518,Z2647,Z3915⟩,⟨(R u78 Z705 78),(R u37 (R Z1888 u5 5) 37),Z2855,Z4089⟩,⟨(R (R Z1015 u28 28) u148 148),(R Z2058 u100 100),Z3186,(R (R Z1015 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z65 65),(R u96 Z1226 96),(R u107 (R u79 Z2427 79) 107),Z3635⟩,⟨(R u65 Z446 65),(R u27 Z1566 27),(R u114 Z2684 114),Z3939⟩,⟨(R (R u79 Z773 79) u80 80),(R u37 Z1911 37),Z2896,Z4137⟩,⟨(R u21 Z1053 21),(R u107 Z2202 107),Z3259,(R u21 Z1053 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2485 u80 80),Z3742⟩,⟨(R u106 Z501 106),Z1659,Z2769,Z4008⟩,⟨Z894,(R u37 Z1961 37),(R u121 Z2941 121),Z4160⟩,⟨(R u21 Z1081 21),(R u106 Z2262 106),(R u96 Z3309 96),(R u21 Z1081 21)⟩⟩,⟨⟨Z173,(R u96 (R u92 Z1437 92) 96),Z2594,Z3822⟩,⟨Z567,(R Z1791 u43 43),Z2815,Z4030⟩,⟨Z946,Z2019,(R u57 Z3112 57),Z946⟩,⟨(R u21 Z1140 21),(R u106 Z2356 106),Z3424,(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1214,(R u107 Z2409 107),Z3545⟩,⟨(R Z400 u80 80),(R u96 (R u78 Z1529 78) 96),(R u36 Z2655 36),Z3921⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1892 101),Z2862,Z4094⟩,⟨(R u92 Z1026 92),(R Z2063 u100 100),(R Z3209 u122 122),(R u92 Z1026 92)⟩⟩,⟨⟨(R u65 Z71 65),(R u57 (R u27 Z1239 27) 57),Z2439,Z3644⟩,⟨Z462,(R u96 Z1583 96),Z2700,Z3984⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R u101 Z1934 101),Z2908,Z4148⟩,⟨(R u85 Z1062 85),(R u107 (R Z2217 u105 105) 107),Z3263,(R u85 Z1062 85)⟩⟩,⟨⟨(R u36 Z148 36),Z1319,(R Z2511 u50 50),Z3756⟩,⟨(R u106 Z505 106),(R u37 (R u1 Z1678 1) 37),(R u114 Z2791 114),Z4012⟩,⟨Z921,(R u101 Z1985 101),(R u121 Z3027 121),Z4164⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3318,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z190 u100 100),Z1447,Z2613,Z3854⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u107 Z1811 107),Z2830,Z4036⟩,⟨Z959,Z2025,(R u121 Z3137 121),Z959⟩,⟨(R u21 Z1144 21),(R u106 (R u78 Z2362 78) 106),Z3470,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),(R u78 Z2370 78),Z3495⟩,⟨(R Z296 u69 69),(R Z1470 u157 157),Z2626,Z3900⟩,⟨(R u79 (R u78 Z645 78) 79),(R (R (R u36 Z1842 36) u44 44) u164 164),Z2840,Z4045⟩,⟨(R Z983 u91 91),Z2045,Z3155,(R Z983 u91 91)⟩⟩,⟨⟨(R u1 Z38 1),(R u96 Z1219 96),(R u79 Z2417 79),Z3604⟩,⟨Z406,(R u96 (R u78 Z1540 78) 96),(R u36 Z2666 36),Z3931⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z1901 101),(R (R Z2881 u64 64) u184 184),Z4099⟩,⟨Z1038,(R u106 Z2161 106),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1038⟩⟩,⟨⟨(R u1 Z103 1),(R u121 Z1268 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u106 Z489 106),(R u79 Z1599 79),(R u101 (R u85 Z2736 85) 101),Z3999⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1939 101),(R u57 Z2925 57),Z4153⟩,⟨(R u85 Z1069 85),(R u107 (R u106 Z2250 106) 107),(R u96 Z3299 96),(R u85 Z1069 85)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u114 Z2583 114),Z3810⟩,⟨(R u107 Z542 107),(R (R Z1737 u42 42) u50 50),(R u114 Z2797 114),Z4017⟩,⟨(R u114 Z929 114),(R u101 Z1996 101),Z3052,(R u114 Z929 114)⟩,⟨(R u85 Z1111 85),(R u101 Z2316 101),Z3325,(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,(R u106 (R u78 Z2374 78) 106),Z3505⟩,⟨Z336,Z1496,Z2644,Z3911⟩,⟨(R u78 Z654 78),(R u37 Z1879 37),Z2850,Z4049⟩,⟨(R (R Z1011 u28 28) u148 148),Z2052,(R (R (R Z3180 u58 58) u64 64) u190 190),(R (R Z1011 u28 28) u148 148)⟩⟩,⟨⟨(R u1 Z45 1),(R u96 Z1223 96),(R u79 Z2424 79),Z3613⟩,⟨(R u65 Z434 65),(R u78 Z1545 78),(R u114 Z2677 114),Z3936⟩,⟨(R u79 Z765 79),(R u37 Z1907 37),Z2887,Z4134⟩,⟨(R u21 Z1049 21),(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3239,(R u21 Z1049 21)⟩⟩,⟨⟨(R u65 Z125 65),Z1288,Z2482,Z3701⟩,⟨(R u78 Z496 78),(R u96 (R u92 Z1645 92) 96),Z2753,Z4005⟩,⟨(R u85 (R u65 Z873 65) 85),Z1958,(R u121 Z2936 121),Z4157⟩,⟨(R u21 Z1077 21),(R u107 Z2256 107),(R u96 Z3306 96),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 Z160 36),(R u96 (R u92 Z1431 92) 96),(R (R u114 Z2591 114) u122 122),Z3818⟩,⟨(R u107 (R u79 Z556 79) 107),Z1765,Z2812,Z4027⟩,⟨Z943,Z2009,Z3105,Z943⟩,⟨(R u21 Z1130 21),Z2343,Z3413,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1203 u32 32),Z2390,Z3522⟩,⟨Z373,(R (R Z1521 u14 14) u32 32),Z2652,Z3916⟩,⟨(R u78 Z706 78),(R u101 Z1889 101),Z2856,Z4090⟩,⟨Z1016,(R Z2059 u100 100),(R Z3205 u122 122),Z1016⟩⟩,⟨⟨(R u65 Z68 65),Z1227,(R u79 Z2428 79),Z3639⟩,⟨(R u65 Z449 65),(R u27 Z1571 27),(R u114 Z2686 114),Z3981⟩,⟨(R (R u79 Z774 79) u80 80),(R u37 Z1913 37),Z2899,Z4138⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u107 Z2205 107),Z3260,(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2486 u80 80),Z3746⟩,⟨(R u78 Z502 78),(R u37 (R u1 Z1666 1) 37),(R Z2776 u50 50),Z4009⟩,⟨Z897,(R u37 Z1969 37),(R u121 Z2943 121),Z4161⟩,⟨(R u21 Z1082 21),Z2276,(R u96 Z3310 96),(R u21 Z1082 21)⟩⟩,⟨⟨Z178,(R u96 (R u92 Z1438 92) 96),Z2606,Z3823⟩,⟨Z570,(R u107 Z1808 107),Z2823,Z4031⟩,⟨(R u27 Z953 27),(R u36 Z2022 36),(R u57 Z3117 57),(R u27 Z953 27)⟩,⟨(R u21 Z1141 21),Z2358,Z3425,(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1215,(R u79 Z2412 79),Z3546⟩,⟨(R Z401 u80 80),(R u96 Z1530 96),Z2656,Z3922⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1894 101),Z2863,Z4095⟩,⟨(R u92 Z1029 92),(R (R Z2086 u42 42) u43 43),(R Z3210 u122 122),(R u92 Z1029 92)⟩⟩,⟨⟨Z87,(R u57 Z1242 57),Z2444,Z3645⟩,⟨Z473,(R u96 (R u79 Z1587 79) 96),(R u37 (R u21 Z2710 21) 37),Z3989⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u101 Z1935 101),Z2909,Z4149⟩,⟨(R u85 Z1064 85),(R u107 (R Z2218 u105 105) 107),Z3292,(R u85 Z1064 85)⟩⟩,⟨⟨Z149,(R Z1339 u122 122),(R u121 (R u114 Z2516 114) 121),Z3757⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),(R u114 Z2792 114),Z4013⟩,⟨(R u114 Z922 114),(R u101 Z1986 101),(R u121 (R u107 Z3028 107) 121),Z4165⟩,⟨(R u85 Z1106 85),(R u37 Z2285 37),Z3319,(R u85 Z1106 85)⟩⟩,⟨⟨(R Z191 u100 100),(R u21 Z1449 21),(R (R Z2615 u59 59) u179 179),Z3866⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1814 u100 100),Z2832,Z4037⟩,⟨Z968,(R u36 Z2028 36),(R u121 Z3138 121),Z968⟩,⟨(R Z1154 u151 151),(R u78 Z2365 78),Z3473,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1170 85),(R u78 Z2371 78),Z3496⟩,⟨(R u79 Z331 79),(R u85 Z1475 85),Z2641,Z3901⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R (R u36 Z1843 36) u44 44) u164 164),Z2841,Z4046⟩,⟨Z989,Z2046,Z3158,Z989⟩⟩,⟨⟨(R u1 Z39 1),Z1220,(R u79 Z2418 79),Z3608⟩,⟨(R u1 Z408 1),(R u96 Z1541 96),(R u36 Z2667 36),Z3933⟩,⟨(R u79 Z761 79),(R u101 (R Z1904 u69 69) 101),(R Z2882 u184 184),Z4100⟩,⟨(R u21 Z1044 21),(R (R u106 (R Z2164 u105 105) 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1271 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3668⟩,⟨(R u78 Z491 78),(R u96 (R u92 Z1637 92) 96),(R u101 (R u85 Z2742 85) 101),Z4000⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1940 101),(R u57 Z2927 57),Z4154⟩,⟨(R u85 Z1073 85),(R u107 (R u106 Z2252 106) 107),(R u96 Z3300 96),(R u85 Z1073 85)⟩⟩,⟨⟨(R u36 Z157 36),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u114 Z2586 114),Z3813⟩,⟨(R u107 (R u79 Z545 79) 107),(R u114 (R u106 Z1755 106) 114),Z2803,Z4020⟩,⟨Z930,(R u101 Z1997 101),(R u92 Z3087 92),Z930⟩,⟨(R u85 Z1112 85),(R Z2325 u105 105),Z3327,(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1189,(R u78 Z2375 78),Z3517⟩,⟨(R u79 Z343 79),Z1500,Z2645,Z3913⟩,⟨(R u79 Z656 79),(R u37 Z1880 37),Z2851,Z4085⟩,⟨(R (R Z1013 u28 28) u148 148),Z2053,(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z1013 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z63 65),Z1224,(R u107 Z2425 107),Z3632⟩,⟨(R u65 Z437 65),(R u78 Z1546 78),Z2678,Z3937⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1908 37),Z2888,Z4135⟩,⟨(R u21 Z1050 21),(R (R u106 Z2169 106) u122 122),Z3242,(R u21 Z1050 21)⟩⟩,⟨⟨(R u65 Z127 65),Z1294,(R Z2483 u80 80),Z3703⟩,⟨(R u106 (R u78 Z498 78) 106),(R u96 (R u92 Z1650 92) 96),Z2767,Z4006⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1959 37),(R u121 Z2938 121),Z4158⟩,⟨(R u21 Z1078 21),(R u107 Z2259 107),Z3307,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z161 36),(R u96 (R u92 Z1432 92) 96),(R (R u114 Z2592 114) u122 122),Z3820⟩,⟨Z565,(R u36 Z1771 36),Z2813,Z4028⟩,⟨(R u27 Z944 27),Z2011,(R u57 Z3106 57),(R u27 Z944 27)⟩,⟨(R u21 Z1131 21),(R (R Z2351 u14 14) u42 42),Z3415,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1206 u32 32),(R (R Z2404 u15 15) u43 43),Z3524⟩,⟨(R Z379 u136 136),(R (R Z1524 u14 14) u32 32),(R u36 Z2653 36),Z3917⟩,⟨(R u78 Z707 78),(R u101 Z1890 101),Z2858,Z4092⟩,⟨(R u92 Z1020 92),(R Z2060 u100 100),(R Z3206 u122 122),(R u92 Z1020 92)⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1228 96),Z2435,Z3641⟩,⟨(R Z455 u105 105),(R (R Z1577 u15 15) u32 32),(R u114 Z2688 114),Z3982⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1932 101),Z2906,Z4139⟩,⟨(R u85 Z1060 85),(R u107 Z2206 107),Z3261,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2487 u80 80),Z3752⟩,⟨(R u106 (R u78 Z503 78) 106),(R u37 (R u1 Z1672 1) 37),(R Z2778 u50 50),Z4010⟩,⟨(R Z906 u50 50),(R u37 Z1970 37),(R (R u121 (R Z2945 u105 105) 121) u122 122),Z4162⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3311,(R u21 Z1083 21)⟩⟩,⟨⟨Z179,(R u96 (R u92 Z1439 92) 96),Z2607,Z3824⟩,⟨Z576,(R u107 Z1809 107),Z2824,Z4032⟩,⟨(R u27 Z954 27),(R u36 Z2023 36),(R u57 Z3118 57),(R u27 Z954 27)⟩,⟨(R u21 Z1142 21),(R u78 Z2359 78),Z3445,(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u96 Z1216 96),(R u107 Z2413 107),Z3548⟩,⟨(R Z403 u80 80),(R u78 Z1536 78),(R u36 Z2657 36),Z3923⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1895 101),Z2869,Z4096⟩,⟨(R u92 Z1030 92),(R u106 Z2154 106),Z3211,(R u92 Z1030 92)⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2450,Z3661⟩,⟨(R (R Z481 u14 14) u42 42),(R u96 Z1588 96),(R u37 (R u21 Z2716 21) 37),Z3990⟩,⟨Z830,(R u101 Z1936 101),Z2911,Z4150⟩,⟨(R u85 Z1065 85),(R u107 (R Z2219 u105 105) 107),(R u96 Z3294 96),(R u85 Z1065 85)⟩⟩,⟨⟨(R u36 Z150 36),(R u27 Z1353 27),(R u114 Z2571 114),Z3765⟩,⟨(R u27 Z515 27),(R u101 (R u65 Z1698 65) 101),Z2793,Z4014⟩,⟨(R u114 Z924 114),(R u101 Z1987 101),(R u121 Z3036 121),Z4166⟩,⟨(R u85 Z1107 85),(R u37 Z2287 37),Z3321,(R u85 Z1107 85)⟩⟩,⟨⟨(R u78 Z284 78),(R u21 Z1452 21),(R (R Z2616 u59 59) u179 179),Z3868⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u36 Z1825 36),Z2837,Z4041⟩,⟨Z969,(R u36 Z2029 36),(R u121 Z3143 121),Z969⟩,⟨(R u85 Z1156 85),(R u106 Z2366 106),Z3488,(R u85 Z1156 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
