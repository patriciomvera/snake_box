import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s2755311 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1335363) (lf 57349) (lf 57349)) (lf 128104447402149) (lf 1695823) (lf 110621361574202983892762670)) (node (node (lf 11342520455) (lf 15772319828) (lf 11342520455) (lf 11342520455)) (lf 3288719377) (lf 9003002018649834406036) (lf 17114816699)) (node (lf 46732801122309) (lf 4501284810151336230938) (lf 139103322218701) (lf 3277083)) (node (lf 1818778) (lf 14430101703) (lf 55531914428452) (lf 3178833))) (node (node (node (lf 1597587) (lf 16912769148) (lf 1597587) (lf 1597587)) (lf 483375) (lf 13893165199) (lf 7382630448)) (node (node (lf 11610988677) (lf 126459138850916) (lf 11610988677) (lf 11610988677)) (lf 3959840787) (lf 1108004270019068102) (lf 9445872513900345000124)) (node (lf 12147925125) (lf 1548461) (lf 12913153249393756520526) (lf 3227943)) (node (lf 55528357437477) (lf 14564253833) (lf 56631426072614) (lf 3309923))) (node (node (node (lf 13221601413) (lf 13087703092) (lf 13221601413) (lf 13221601413)) (lf 7315267629) (lf 14027432081) (lf 2023635)) (node (lf 1187857) (lf 103916265447589) (lf 6241869907) (lf 1148555360443678942)) (node (lf 13745371906056) (lf 17181409456) (lf 14967038159) (lf 3326259)) (node (lf 125906229436549) (lf 745551) (lf 1925227) (lf 98965710602256))) (node (node (node (lf 891803995215036551) (lf 15301640259) (lf 891803995215036551) (lf 891803995215036551)) (lf 4228259887) (lf 8043744303020015894674) (lf 17114783959)) (node (lf 1812111379) (lf 1515701) (lf 53332555767885) (lf 3178761)) (node (lf 1532059) (lf 11953940561512599404548) (lf 1013431976714764496) (lf 3227973)) (node (lf 15503581351) (lf 5436448837) (lf 68726792429645) (lf 10201096216)))) (node (node (node (node (lf 155655) (lf 14362001443) (lf 155655) (lf 155655)) (lf 128105521160359) (lf 6375989319) (lf 1144045712696983758)) (node (node (lf 92919001325701) (lf 125358687682646) (lf 92919001325701) (lf 92919001325701)) (lf 3288670225) (lf 1761367) (lf 68727732019261)) (node (lf 10268876947) (lf 1548349) (lf 14832804045) (lf 3211553)) (node (lf 158336117121040) (lf 14430036103) (lf 9003074085041039229092) (lf 3178845))) (node (node (node (lf 2483101701) (lf 11274838056) (lf 2483101701) (lf 2483101701)) (lf 10994736881380318609442) (lf 8781650092566125265038) (lf 1007667)) (node (node (lf 1171471) (lf 139653278580836) (lf 1171471) (lf 1171471)) (lf 12148170899) (lf 14564384981) (lf 2089087)) (node (lf 7822230218758660702340) (lf 139100905971885) (lf 140202833862875) (lf 3162411)) (node (lf 55528894341157) (lf 14564237449) (lf 128108608413863) (lf 3309933))) (node (node (node (lf 7231862348606289805445) (lf 125356405981236) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879686309) (lf 1728595) (lf 2056371)) (node (lf 2951695233922430500872) (lf 9002857885867424759972) (lf 4501428942933745877018) (lf 17249050849)) (node (lf 119309428007061) (lf 565315) (lf 1843297) (lf 3277117)) (node (lf 8412526037914533249156) (lf 12175328519692063703106) (lf 1007723) (lf 117657408552976))) (node (node (node (lf 22541666164743) (lf 1925187) (lf 22541666164743) (lf 22541666164743)) (lf 4228243471) (lf 51132995510293) (lf 2023639)) (node (lf 3025491222364862709779) (lf 1515673) (lf 12839366271999406669900) (lf 3211535)) (node (lf 14832328853) (lf 15369674949) (lf 1153045214430691536) (lf 3162439)) (node (lf 1384489) (lf 7315497029) (lf 139104127590573) (lf 123155503644696)))) (node (node (node (node (lf 9518817198302440767492) (lf 15301640227) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118005452542083208) (lf 7449731087) (lf 7449976913)) (node (node (lf 10268844169) (lf 138552827412566) (lf 10268844169) (lf 10268844169)) (lf 11879702673) (lf 51682885648406) (lf 68727664902204)) (node (lf 14295408787) (lf 1423205656064114732) (lf 1826911) (lf 3178789)) (node (lf 417827) (lf 127008023044231) (lf 9003074085041038983332) (lf 3211615))) (node (node (node (lf 2483200005) (lf 123156577386536) (lf 2483200005) (lf 2483200005)) (lf 1925293) (lf 6510223437) (lf 67076786634802)) (node (node (lf 96216999387271) (lf 139653412798566) (lf 96216999387271) (lf 96216999387271)) (lf 33538661834789) (lf 14564384921) (lf 69827176546398)) (node (lf 10256777027746147745798) (lf 174830805049402) (lf 15101321431) (lf 3309867)) (node (lf 88255274414894044026257412) (lf 972891882010476680) (lf 9076843046387410583718) (lf 3252619))) (node (node (node (lf 4764803079) (lf 138550545711156) (lf 4764803079) (lf 4764803079)) (lf 12684992677) (lf 6107619411) (lf 9224480056518695862450)) (node (lf 792713258540826760) (lf 9002857885867424645268) (lf 16846151899) (lf 3195139)) (node (lf 972878684850651272) (lf 1614019) (lf 53332555735073) (lf 3211583)) (node (lf 56627600613383) (lf 1925325) (lf 2056427) (lf 9664552976))) (node (node (node (lf 22541666230281) (lf 16913031292) (lf 22541666230281) (lf 22541666230281)) (lf 16040468655) (lf 50583239688212) (lf 8389615675)) (node (lf 945853788618653843) (lf 101716973658265) (lf 139103322218715) (lf 3293461)) (node (lf 103364428988556) (lf 125907840311429) (lf 15504023779) (lf 3293511)) (node (lf 26940786647049) (lf 15906513101) (lf 1957999) (lf 15771828248)))) (node (node (node (node (lf 1597573) (lf 1925155) (lf 1597573) (lf 1597573)) (lf 368675) (lf 16040730831) (lf 7382859856)) (node (node (lf 9731940485) (lf 15033262176) (lf 9731940485) (lf 9731940485)) (lf 797232803100295312) (lf 119311441748167) (lf 141304224768237)) (node (lf 14295441557) (lf 139100906021045) (lf 69825498701911) (lf 3309861)) (node (lf 1466531) (lf 15637995717) (lf 56631493189671) (lf 3318163))) (node (node (node (lf 11074084997) (lf 15771959336) (lf 11074084997) (lf 11074084997)) (lf 1053944579064430754) (lf 15101206735) (lf 2007251)) (node (node (lf 11745222791) (lf 17047576702) (lf 11745222791) (lf 11745222791)) (lf 32988906012708) (lf 15101272217) (lf 1153061709118619886)) (node (lf 13745439023113) (lf 17248493745) (lf 140202699612375) (lf 3309873)) (node (lf 125906229469349) (lf 1044953874766004360) (lf 128108608659625) (lf 83572547584016))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 14295916691) (lf 16443547861)) (node (lf 936845489248256136) (lf 16510288050) (lf 1810525) (lf 3293443)) (node (lf 155035032051730) (lf 1613893) (lf 53332622835744) (lf 3326271)) (node (lf 96218610196615) (lf 1794243) (lf 7315693613) (lf 10200834072))) (node (node (node (lf 92918464454791) (lf 123159530176596) (lf 92918464454791) (lf 92918464454791)) (lf 1071953480082833550) (lf 134704738771093) (lf 17114833147)) (node (lf 46732801122323) (lf 4094124083) (lf 16980353243) (lf 3277079)) (node (lf 120958896734348) (lf 56630687948871) (lf 55531981545509) (lf 3244363)) (node (lf 26391030824968) (lf 15906611405) (lf 8523735119) (lf 11275624488))))) (node (node (node (node (node (lf 155653) (lf 1597603) (lf 155653) (lf 155653)) (lf 97318121824393) (lf 5436465223) (lf 140203773452495)) (node (node (lf 84122371432581) (lf 138552693194836) (lf 84122371432581) (lf 84122371432581)) (lf 26941055115281) (lf 9002984002601856041108) (lf 9372081034554964132026)) (node (lf 10182836929063844724740) (lf 12550824091) (lf 15101305037) (lf 3293467)) (node (lf 14899429518) (lf 15503843527) (lf 59380406452260) (lf 3211601))) (node (node (node (lf 873787397950718084) (lf 17046683683) (lf 873787397950718084) (lf 873787397950718084)) (lf 876591) (lf 16040845519) (lf 7248412720)) (node (node (lf 13758472325) (lf 15301697636) (lf 13758472325) (lf 13758472325)) (lf 11289668610479358230546) (lf 1108007568621101254) (lf 9445872513899808129212)) (node (lf 14295408773) (lf 16980091053) (lf 12913288357932669026382) (lf 3260711)) (node (lf 29139809902597) (lf 14564335813) (lf 60480052314150) (lf 3342691))) (node (node (node (lf 11074183301) (lf 116560312827956) (lf 11074183301) (lf 11074183301)) (lf 4094009381) (lf 123709085556881) (lf 2023603)) (node (lf 26940249612297) (lf 101716973625493) (lf 8255152219) (lf 141304359002337)) (node (lf 17593863946248) (lf 17181376688) (lf 17114587351) (lf 3178813)) (node (lf 6641602578041397330052) (lf 876623) (lf 893035) (lf 9664225296))) (node (node (node (lf 1122313) (lf 15302418532) (lf 1122313) (lf 1122313)) (lf 7449485359) (lf 1744981) (lf 2089207)) (node (lf 3422724115) (lf 12416622761) (lf 68725987057749) (lf 3211529)) (node (lf 1794203) (lf 14295867589) (lf 1153045214564942040) (lf 3260741)) (node (lf 127005338427527) (lf 6241787981) (lf 68726792429613) (lf 13087473688)))) (node (node (node (node (lf 548871) (lf 14362632278) (lf 548871) (lf 548871)) (lf 128104984289445) (lf 7449731143) (lf 1144045712696983726)) (node (node (lf 10268778629) (lf 126458199326806) (lf 10268778629) (lf 10268778629)) (lf 11215841098488869093392) (lf 52232641470535) (lf 68727731888189)) (node (lf 99516071190675) (lf 68723570860085) (lf 16980353237) (lf 3244321)) (node (lf 1335331) (lf 15503777927) (lf 8707908163813707907236) (lf 3277149))) (node (node (node (lf 4630585349) (lf 13087604776) (lf 4630585349) (lf 4630585349)) (lf 1433773) (lf 1712209) (lf 811091)) (node (node (lf 1216014781417381894) (lf 15435915366) (lf 1216014781417381894) (lf 1216014781417381894)) (lf 1532083) (lf 119311441764505) (lf 69827243663455)) (node (lf 47830433718291) (lf 16980091061) (lf 15101321435) (lf 3195179)) (node (lf 55528894275589) (lf 15638143185) (lf 131407143297191) (lf 3342701))) (node (node (node (lf 1105927) (lf 126455917625396) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 5839167571) (lf 1859795)) (node (lf 2951695242168969052168) (lf 9002857885867424759956) (lf 14967087323) (lf 141304291885280)) (node (lf 101165338624136) (lf 581699) (lf 53332690051153) (lf 3309885)) (node (lf 8412526040113556504708) (lf 1695949) (lf 1941739) (lf 123154966773776))) (node (node (node (lf 13745036271621) (lf 1597547) (lf 13745036271621) (lf 13745036271621)) (lf 7449600047) (lf 50583239802948) (lf 2056315)) (node (lf 10403094675) (lf 12416524441) (lf 12839492374438441861196) (lf 3178773)) (node (lf 12684845197) (lf 14295801989) (lf 1859683) (lf 3211591)) (node (lf 26940786663461) (lf 7315628109) (lf 130307497500845) (lf 125354526933016)))) (node (node (node (node (lf 1106053) (lf 15302156388) (lf 1106053) (lf 1106053)) (lf 8560118009301034123400) (lf 4058707078566841466894) (lf 7449976881)) (node (node (lf 11342585993) (lf 139652339056726) (lf 11342585993) (lf 11342585993)) (lf 11879686313) (lf 47834259308566) (lf 68727664771132)) (node (lf 117110136283283) (lf 12685107381) (lf 53332690034775) (lf 3195173)) (node (lf 811043) (lf 8486466157489704943750) (lf 1892455) (lf 3244383))) (node (node (node (lf 4630683653) (lf 125355600674856) (lf 4630683653) (lf 4630683653)) (lf 1433763) (lf 53331750395921) (lf 2023669)) (node (node (lf 113809185431687) (lf 16912449643) (lf 113809185431687) (lf 113809185431687)) (lf 33538661834773) (lf 15101272277) (lf 69827176546366)) (node (lf 1252047976952643590) (lf 174830805049390) (lf 140202833862863) (lf 3326251)) (node (lf 99517413531813) (lf 1044949476048404616) (lf 9076870068535266164902) (lf 3187075))) (node (node (node (lf 2617434119) (lf 139650057355316) (lf 2617434119) (lf 2617434119)) (lf 11611185293) (lf 5839151123) (lf 16980549861)) (node (lf 936828446616682632) (lf 12416606375) (lf 14967070875) (lf 3227907)) (node (lf 118759605084296) (lf 1630403) (lf 53332622934096) (lf 3244351)) (node (lf 10846892702916925472774) (lf 1695939) (lf 1941613) (lf 15771762704))) (node (node (node (lf 9739988966106397196292) (lf 17046683715) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11745419407) (lf 121510599237843) (lf 8523833435)) (node (lf 1220629) (lf 12416524441) (lf 15101305051) (lf 3326229)) (node (lf 120956615032972) (lf 125908377182341) (lf 1876069) (lf 3342663)) (node (lf 26391030841380) (lf 14832738501) (lf 8523735143) (lf 138548666662936)))) (node (node (node (node (lf 1335431) (lf 1335403) (lf 1335431) (lf 1335431)) (lf 483373) (lf 14027448463) (lf 7382859824)) (node (node (lf 95117487743109) (lf 15772418144) (lf 95117487743109) (lf 95117487743109)) (lf 1466419) (lf 9076798002144061571270) (lf 141304224653533)) (node (lf 99516071190661) (lf 16980091067) (lf 69825498701903) (lf 3326245)) (node (lf 1859747) (lf 14564335815) (lf 61029808136231) (lf 3342687))) (node (node (node (lf 13221568645) (lf 138549740404776) (lf 13221568645) (lf 13221568645)) (lf 1417261) (lf 14027448465) (lf 2007219)) (node (node (lf 13892706439) (lf 139654889193596) (lf 13892706439) (lf 13892706439)) (lf 32988906012692) (lf 1008925627905638552) (lf 1153061709118619870)) (node (lf 18143619768329) (lf 12617973936) (lf 14967070935) (lf 3326257)) (node (lf 125905424130181) (lf 647245) (lf 15638257833) (lf 9663963152))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488437388) (lf 14698602707) (lf 16443547829)) (node (lf 936845489248239752) (lf 135252279705766) (lf 53332555817045) (lf 3318163)) (node (lf 155037179535378) (lf 55531042086981) (lf 53332488618016) (lf 3350935)) (node (lf 11342766215) (lf 1925339) (lf 8389501005) (lf 10939990040))) (node (node (node (lf 9731907719) (lf 125358553464916) (lf 9731907719) (lf 9731907719)) (lf 1450033) (lf 134705007206549) (lf 16980599003)) (node (lf 29138736029701) (lf 8254890043) (lf 123709890928845) (lf 3293463)) (node (lf 14966546575) (lf 56630687883271) (lf 59930162274341) (lf 3260747)) (node (lf 97318121824421) (lf 14832738445) (lf 8523735087) (lf 12080021539))))) (node (node (node (node (node (lf 286725) (lf 14227767331) (lf 286725) (lf 286725)) (lf 128104984289447) (lf 6376005711) (lf 140203773452463)) (node (node (lf 92918464454789) (lf 139652204838996) (lf 92918464454789) (lf 92918464454789)) (lf 3288703017) (lf 9003002017000365523092) (lf 2072701)) (node (lf 10182981044251920580612) (lf 16845856923) (lf 16980386013) (lf 3326235)) (node (lf 1818766) (lf 13893165191) (lf 130307497435301) (lf 3244369))) (node (node (node (lf 1089541) (lf 17046986878) (lf 1089541) (lf 1089541)) (lf 483363) (lf 14966972559) (lf 1007715)) (node (node (lf 13758734477) (lf 15772450916) (lf 13758734477) (lf 13758734477)) (lf 1482931) (lf 1108007568553951430) (lf 9335178535360133824700)) (node (lf 14295670933) (lf 2072765) (lf 12913288357382577635406) (lf 3309863)) (node (lf 55528894308389) (lf 14027366537) (lf 495452590436827174) (lf 3178861))) (node (node (node (lf 13221666949) (lf 117659824472116) (lf 13221666949) (lf 13221666949)) (lf 7315234853) (lf 15101206673) (lf 2056419)) (node (lf 44533509529617) (lf 103915996881045) (lf 6376087635) (lf 17249067261)) (node (lf 17593863929864) (lf 140750106329264) (lf 17114587343) (lf 3195197)) (node (lf 8412526040113757855906) (lf 745539) (lf 909419) (lf 13087408144))) (node (node (node (lf 13745036271623) (lf 15435874371) (lf 13745036271623) (lf 13745036271623)) (lf 4228243495) (lf 51132995624981) (lf 16577781975)) (node (lf 3422740499) (lf 12416622745) (lf 68725987057741) (lf 3227913)) (node (lf 14698111123) (lf 15369609413) (lf 1153045214564942032) (lf 3293509)) (node (lf 15503515783) (lf 7315529805) (lf 110016824868412175078228012) (lf 116558433779736)))) (node (node (node (node (lf 286739) (lf 15033172003) (lf 286739) (lf 286739)) (lf 128104447385737) (lf 5302181903) (lf 1076488969238724782)) (node (node (lf 11342520453) (lf 14362173526) (lf 11342520453) (lf 11342520453)) (lf 11879702697) (lf 52232641372183) (lf 68726792364093)) (node (lf 117108257235091) (lf 68723570810925) (lf 16980353229) (lf 3293473)) (node (lf 303139) (lf 127008023109831) (lf 9003056068993060733092) (lf 3293533))) (node (node (node (lf 1409392645) (lf 116559507521576) (lf 1409392645) (lf 1409392645)) (lf 1417379) (lf 6510223439) (lf 811059)) (node (node (lf 1216014783430647814) (lf 15772467302) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1466515) (lf 15101272279) (lf 69827243663423)) (node (lf 47830433718279) (lf 16980091053) (lf 123710025162959) (lf 3244331)) (node (lf 88253503491431971867082756) (lf 15638143113) (lf 9076870068535266394310) (lf 3211631))) (node (node (node (lf 1543577607) (lf 12080472116) (lf 1543577607) (lf 1543577607)) (lf 11879686285) (lf 6107603027) (lf 1859763)) (node (lf 2951695242168969035784) (lf 9002839869819446395028) (lf 14832853203) (lf 3162371)) (node (lf 118757524668552) (lf 680003) (lf 53332690051105) (lf 3326269)) (node (lf 1368103) (lf 1679555) (lf 1958123) (lf 125353990062096))) (node (node (node (lf 22541129293829) (lf 1925315) (lf 22541129293829) (lf 22541129293829)) (lf 4058562945784431820814) (lf 50583239802900) (lf 8523849851)) (node (lf 12013707411) (lf 12416622761) (lf 12839492372788973043788) (lf 3227925)) (node (lf 14832328845) (lf 15369543813) (lf 6913040483) (lf 3227975)) (node (lf 22542605918217) (lf 14027432133) (lf 1067481769849749676) (lf 126454038577176)))) (node (node (node (node (lf 1204357) (lf 15435874339) (lf 1204357) (lf 1204357)) (lf 8560118009301034107016) (lf 14027448519) (lf 7449747505)) (node (node (lf 11342651529) (lf 125359358771296) (lf 11342651529) (lf 11342651529)) (lf 11879686289) (lf 51682885550102) (lf 563017030879117372)) (node (lf 10268876933) (lf 1548475) (lf 69825498701915) (lf 3227941)) (node (lf 1351843) (lf 14027382981) (lf 61029808365639) (lf 3277151))) (node (node (node (lf 4630814725) (lf 126455112319016) (lf 4630814725) (lf 4630814725)) (lf 1532079) (lf 6510223377) (lf 2056437)) (node (node (lf 11745239183) (lf 16913358972) (lf 11745239183) (lf 11745239183)) (lf 29140480991253) (lf 123709622493337) (lf 69827176415294)) (node (lf 1253401) (lf 12685090993) (lf 15101321423) (lf 3178801)) (node (lf 125905692598437) (lf 1044953874094915720) (lf 9076870067985174806694) (lf 3219847))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 15906218149) (lf 14430150867) (lf 16980549845)) (node (lf 7674638247921714299016) (lf 12349489318) (lf 14698569883) (lf 3252619)) (node (lf 972878684850651272) (lf 1728707) (lf 436900847076114464) (lf 3277119)) (node (lf 10847144907794593103878) (lf 1794255) (lf 8389501029) (lf 138548129792016))) (node (node (node (lf 9740061023700435124228) (lf 17047249022) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 16040452263) (lf 134705007239381) (lf 8523833403)) (node (lf 29138736029715) (lf 1531963) (lf 139103053766869) (lf 3211543)) (node (lf 120958896783508) (lf 8412670172895966150788) (lf 59930162520133) (lf 3162443)) (node (lf 22542538801160) (lf 15906480325) (lf 7449927759) (lf 139648178307096)))) (node (node (node (node (lf 1597575) (lf 1925283) (lf 1597575) (lf 1597575)) (lf 876589) (lf 14966972615) (lf 60480387940400)) (node (node (lf 11611021453) (lf 138553498501216) (lf 11611021453) (lf 11611021453)) (lf 3959857203) (lf 999917878962176198) (lf 9445872513900345131228)) (node (lf 117108257235077) (lf 1548469) (lf 69825364451415) (lf 3162407)) (node (lf 1351717) (lf 15638077639) (lf 60480052543558) (lf 3162467))) (node (node (node (lf 10000375941) (lf 139649252048936) (lf 10000375941) (lf 10000375941)) (lf 3288703013) (lf 123709085573265) (lf 2056439)) (node (lf 13892968591) (lf 29140413874196) (lf 1794139) (lf 1153061709118554334)) (node (lf 18143619751945) (lf 140750106329264) (lf 17114587355) (lf 3277107)) (node (lf 125906229502117) (lf 745549) (lf 15638241449) (lf 10939924496))) (node (node (node (lf 11208351879) (lf 15033172035) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 14430134419) (lf 16443416757)) (node (lf 1204243) (lf 16510288038) (lf 68725987057755) (lf 3326211)) (node (lf 155037179789339) (lf 55531042021381) (lf 123710025212121) (lf 3178821)) (node (lf 15503532199) (lf 1053962173398220994) (lf 8389500973) (lf 92369177608216))) (node (node (node (lf 92919001325703) (lf 126458065109076) (lf 92919001325703) (lf 92919001325703)) (lf 26941189333009) (lf 9003002018649834406084) (lf 16980598971)) (node (lf 46730922074117) (lf 4228341811) (lf 139103322218709) (lf 3326231)) (node (lf 1261710) (lf 12027664488512300269574) (lf 59380406698052) (lf 3293515)) (node (lf 101716168335525) (lf 15906480269) (lf 69826438291535) (lf 12080930868))))) (node (node (node (node (node (lf 548869) (lf 14228414548) (lf 548869) (lf 548869)) (lf 101716168335497) (lf 7449747535) (lf 131407143362735)) (node (node (lf 9731907717) (lf 123159664394326) (lf 9731907717) (lf 9731907717)) (lf 3288702993) (lf 9003002018649834291348) (lf 68727732019293)) (node (lf 10182981059645083369476) (lf 1126003273486450842) (lf 139103053717709) (lf 3178785)) (node (lf 53328528744465) (lf 15503909063) (lf 9003074085041039229124) (lf 3342673))) (node (node (node (lf 1409359877) (lf 98967321215016) (lf 1409359877) (lf 1409359877)) (lf 876603) (lf 16040714383) (lf 1007699)) (node (node (lf 918828891648401540) (lf 138553766936676) (lf 918828891648401540) (lf 918828891648401540)) (lf 12550840499) (lf 123709622509781) (lf 9445872510601273245884)) (node (lf 117110136283269) (lf 12685058221) (lf 123710025195735) (lf 3326247)) (node (lf 55528088969221) (lf 15638143173) (lf 131407277777063) (lf 3195245))) (node (node (node (lf 13221798021) (lf 123157382692916) (lf 13221798021) (lf 13221798021)) (lf 7315365933) (lf 1008921229322190992) (lf 2056403)) (node (lf 2951623176328392572936) (lf 6936804533563976614036) (lf 8255168603) (lf 17249067233)) (node (lf 101715094446217) (lf 1597507) (lf 9371954918371161194702) (lf 3244349)) (node (lf 8412490009117514285188) (lf 876635) (lf 876643) (lf 116557896908816))) (node (node (node (lf 22541129293831) (lf 15436636262) (lf 22541129293831) (lf 22541129293831)) (lf 7449468967) (lf 46734814781461) (lf 2023655)) (node (lf 5570224147) (lf 1515689) (lf 68725718556749) (lf 3326217)) (node (lf 10403094669) (lf 13758931077) (lf 1153045214564909264) (lf 3342661)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 139104127590605) (lf 117657945423896)))) (node (node (node (node (lf 548883) (lf 15033720928) (lf 548883) (lf 548883)) (lf 8560081976655523119240) (lf 7449862223) (lf 1144045712696787118)) (node (node (lf 92919001391241) (lf 15772336214) (lf 92919001391241) (lf 92919001391241)) (lf 97318524493969) (lf 51682885648454) (lf 68727664902236)) (node (lf 12147925139) (lf 1423171021246464044) (lf 9298167940976811344076) (lf 3326241)) (node (lf 319523) (lf 127007486173319) (lf 9003074083391570215076) (lf 3342685))) (node (node (node (lf 2483134469) (lf 117659019165736) (lf 2483134469) (lf 2483134469)) (lf 1532077) (lf 5436465169) (lf 679987)) (node (node (lf 9731956871) (lf 138553901154406) (lf 9731956871) (lf 9731956871)) (lf 1482805) (lf 123709622509721) (lf 69826438225983)) (node (lf 1252013892092182534) (lf 174826577149998) (lf 140202833862871) (lf 3260715)) (node (lf 88255274378863047984037892) (lf 1044953874766020804) (lf 9076870068535266394278) (lf 3285391))) (node (node (node (lf 2617319431) (lf 15772057652) (lf 2617319431) (lf 2617319431)) (lf 15906250925) (lf 5704933395) (lf 1728691)) (node (lf 97316511015053) (lf 9002857884217955877012) (lf 14832853147) (lf 3187075)) (node (lf 118759605084308) (lf 811075) (lf 53332689952801) (lf 3162431)) (node (lf 56628003282983) (lf 1794253) (lf 1925347) (lf 126453501706256))) (node (node (node (lf 22541666164741) (lf 16912449603) (lf 22541666164741) (lf 22541666164741)) (lf 11879702695) (lf 46734747664404) (lf 8389615707)) (node (lf 14161240211) (lf 12416622745) (lf 123709890978005) (lf 3277077)) (node (lf 14832607387) (lf 125908377247941) (lf 106993846205060452603936802) (lf 3260743)) (node (lf 26940786663433) (lf 14832771277) (lf 1135037413930401964) (lf 10201423896)))) (node (node (node (node (lf 1335429) (lf 15436374118) (lf 1335429) (lf 1335429)) (lf 385069) (lf 14966989007) (lf 7315529777)) (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (lf 11879653521) (lf 122610110882003) (lf 68726725247036)) (node (lf 12147957909) (lf 16980091067) (lf 53332690001999) (lf 3260709)) (node (lf 1368227) (lf 14564253893) (lf 61029808365607) (lf 3293535))) (node (node (node (lf 10000343173) (lf 11275165736) (lf 10000343173) (lf 10000343173)) (lf 1925295) (lf 12396644407632502292496) (lf 2007267)) (node (node (lf 13892722831) (lf 17046683755) (lf 13892722831) (lf 13892722831)) (lf 33538661720085) (lf 14564368537) (lf 69826371108926)) (node (lf 18143619768341) (lf 17248526513) (lf 17114603743) (lf 3211569)) (node (lf 99517145063557) (lf 1044953874766020744) (lf 15638257893) (lf 3342715))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 15906349229) (lf 14698586323) (lf 16980549813)) (node (lf 936845489248256140) (lf 135252279705766) (lf 9224371956933029675162) (lf 3260675)) (node (lf 1269787) (lf 1859779) (lf 53332622934048) (lf 3309887)) (node (lf 11745435815) (lf 1925327) (lf 7315693645) (lf 139647641436176))) (node (node (node (lf 84122371432583) (lf 117661971955796) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 121510599237781) (lf 114248139091603012690067514)) (node (lf 46730922074131) (lf 4228358203) (lf 14832853205) (lf 3227927)) (node (lf 120958896783500) (lf 1630279) (lf 59930162520101) (lf 3195211)) (node (lf 26391030841352) (lf 13758931085) (lf 7449927727) (lf 11274616867)))) (node (node (node (node (lf 1335443) (lf 16912449571) (lf 1335443) (lf 1335443)) (lf 385059) (lf 16040714439) (lf 60480387940400)) (node (node (lf 13758505101) (lf 139653010145376) (lf 13758505101) (lf 13758505101)) (lf 3557187603) (lf 1108007568621101266) (lf 9445872513900345131196)) (node (lf 117110136316053) (lf 16980091061) (lf 69825364418639) (lf 3211559)) (node (lf 29140078370853) (lf 14027382921) (lf 60480052543526) (lf 3228003))) (node (node (node (lf 11074117765) (lf 12080144436) (lf 11074117765) (lf 11074117765)) (lf 4094042157) (lf 15101206733) (lf 2023651)) (node (lf 927837190414786694) (lf 32988905898004) (lf 6376104027) (lf 1153061708850118878)) (node (lf 17593863946260) (lf 17181409464) (lf 140202699579599) (lf 3309875)) (node (lf 125905692565637) (lf 647235) (lf 128108541542568) (lf 92368640737296))) (node (node (node (lf 13356032135) (lf 15033983072) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 14698569875) (lf 17114783975)) (node (lf 1543675923) (lf 16510238886) (lf 68725718605909) (lf 3350935)) (node (lf 1269907) (lf 11953868503918561476612) (lf 9445746397716005191888) (lf 3195205)) (node (lf 127004935774343) (lf 1679437) (lf 7315497005) (lf 98966247473176))) (node (node (node (lf 10268778631) (lf 14227955796) (lf 10268778631) (lf 10268778631)) (lf 3288719401) (lf 8117540287063797563540) (lf 17114816731)) (node (lf 46732801155093) (lf 8254906427) (lf 15101305045) (lf 3244315)) (node (lf 14899429518) (lf 12027736546106338197510) (lf 59380406698020) (lf 3342667)) (node (lf 92919941079177) (lf 8707854109071898083468) (lf 69826438291503) (lf 1597475))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x123a33bc5c90ced 0xb7245ec3790a2e 0x4fa16ac2d50c86 0x18ec16842dd81fe) (w 0xa9416c42c7858e 0x22fe33686b485a3 0x5c2460c44b0921 0x11aa461c25104a6)) (q (w 0x1ad2462c68f0c4e 0x16ec1d948c78c4e 0x232e36385689193 0x1a8a1fbc3f7014d) (w 0xaea351c6a70c6a 0xbbc16546a781fe 0x14fc24d48cd863a 0x18dc2c848cf8cc2))) (q (q (w 0x80c19d458b8b16 0x9dc05f4203840e 0x190c32685ae840f 0x23462f986b28b23) (w 0x234e29a852b07b9 0x11fa46ac62f0921 0x120223fc4870c72 0x195434e84878c8e)) (q (w 0x2366225846c91af 0x1a4a46dc661093d 0x190425148dd8cda 0x14b41c0849d893a) (w 0x1c8e3d787228947 0x210a46fc56d0b39 0x1b1435048e1896e 0x47c24048e38cf2)))) (q (q (q (w 0x239e225848e91cb 0x238a474c7b50eed 0x158a475c31f0cae 0x21e2476c5370d8e) (w 0x221a477c4b9096e 0xb52478c4b90962 0x198c16c48f383ba 0xba417387dc91eb)) (q (w 0x23e61c385b091ef 0x128247dc66905b1 0x19b435848fd870e 0x240631386b091ff) (w 0xbb43ee4903891e 0xd8c23e490585de 0x242633686b2920f 0x2392485c6790d3d))) (q (q (w 0xe2424e48e58cba 0x243e33e8306921b 0xb2a488c6f5025d 0x45c0a549138c86) (w 0x245e1498238922b 0x161a48cc36308fd 0x174c352491b8d36 0x1b6c37d491d89b2)) (q (w 0xbbc17988268db7 0x195c32a88428df7 0x1cc43cc877c923f 0xb2a490c2290792) (w 0x249608989238552 0x103620684111205 0x1a82208c3890045 0x249e32b8903863e))))) (q (q (q (q (w 0x1cce11486df0e65 0xb52494c4550901 0x112c237492b83b6 0x24be15682d8925b) (w 0x8e2498c62d0b01 0x150c46d49338cfa 0x24de3d886f6926b 0x24e608b81191085)) (q (w 0x24ee28586550901 0x24f61da83ed076d 0x1bde37b87b10f25 0x128237ec6df0df9) (w 0x57c07847938712 0x250608882ad127f 0x7742d9c6670b65 0x251619582ca9287))) (q (q (w 0x25124a3c1d705a9 0x252632a8125054a 0x1282208c3530821 0x15b42c0494b8c9e) (w 0x253e2e986a2929b 0x1ad24a8c5310939 0x193c16d49538ce6 0x198c16d49558c82)) (q (w 0x2566317846e92af 0x1ada398c7310451 0x1414493495b8be6 0x132c1f983dc92bb) (w 0x257e2b38569083a 0x59622f816509ad 0x15b422fc5f30b39 0x258e29b818492c3)))) (q (q (q (w 0xb6a4b2c8c70921 0x259e0cb81990cd2 0xa944a2c6571289 0x25ae192834492d3) (w 0x5324b6c5091231 0x4540aa496f8122 0x25ce269854692e3 0x25d60c2817d083a)) (q (w 0xaea4bbc3690b19 0x1ec436949798c5e 0x25f6008872d12f7 0x161c2c682550bdd) (w 0xc64194823892ff 0x444bd87789303 0x13942a9497b8792 0x261632486c09307))) (q (q (w 0x15fa4c3c7b10ef1 0x146424749898c4a 0x58c27c84d69317 0x263e2f38586931b) (w 0x8e24c8c3090595 0x160218dc31b065a 0x1b7c36e4993834a 0x1b7e15480f08dbb)) (q (w 0x2656235862b0af9 0x248a4cbc2ab0ca1 0x43c4b44923821e 0x266e0d281f29333) (w 0x25a24cec2ab0471 0x3840ac499f8242 0x19b434740e188da 0x268e18483409343)))))) (q (q (q (q (q (w 0x15624d2c6810471 0x1b4c00849a7886a 0x9bc19e46d38daa 0xaf4317846c8dab) (w 0x26ae13783409353 0x50a4d6c1610301 0xfa434749af80e2 0x7844ce82d89363)) (q (w 0xa9416449b3832e 0x26de152884e936b 0x8e24dcc16102ed 0x25f411449bb82c2) (w 0x26f60de89b492fb 0x8a24dfc6290575 0x189c347472d8e5a 0x18942be49c188da))) (q (q (w 0x1de63bc83c89387 0x271619383130471 0x1b024e3c6270d25 0x192416749c98a22) (w 0x27360b184d69397 0xb2a4e7c67f0a7a 0x3fc15e49d184a2 0x275604c817893a7)) (q (w 0x1ad24ebc5e90b11 0x138423549d98c52 0x1b3c366801093b7 0x1b3e0af81808d9b) (w 0x9ec4eec3090675 0x239e28c88e693bf 0x27224d2c5d11349 0x6444e949c98cd6)))) (q (q (q (w 0xaac18349e1831a 0x279633c86b893c7 0xb2a4f3c3730b19 0x175434749e9863a) (w 0x27b607d814493d7 0x1a4a4f7c15f02e9 0xdcc23f49f18c52 0x20bc28c883c93e7)) (q (w 0x1164156865093eb 0x250622c894093ef 0x5fa4fcc50b0901 0x115424f417f81d6) (w 0xc14181865093f7 0x177418686908607 0xf244748790860b 0x2fa292c52511d3))) (q (q (w 0x2540aa49fd84e6 0x2806298856093ff 0xee2501c35908fd 0x18b42bf4a058072) (w 0x1672504c2bd140f 0x28362498a0b8c56 0x1a7c32482490591 0x2d406c4a0f849e)) (q (w 0x284e2f986b09423 0xcfc138824b0531 0xc5411c4a158686 0x285e1a1833f0496) (w 0x286622d85270935 0x19a450dc45d0941 0x19a429786ba943b 0xc7c45a89c4943f))))) (q (q (q (q (w 0xc5419082389443 0x289629b86ba9447 0x1d7a513c56d0b3d 0x674163475f8f6a) (w 0x28ae20f860e9453 0x28b62fe85ff1241 0x54a517c5710b5d 0x17cc2cf4a3180b2)) (q (w 0x28d6312859c9467 0x140451bc43f0ad1 0x210442788d29473 0x28ee298856691a7) (w 0x1a4251ec08b12e1 0x17542c14a3f8baa 0x290e26c847e9483 0x9e2522c26f0685))) (q (q (w 0x78416b4279816a 0x1b2428286a0948f 0x292e0b083069493 0x27ea526c3590761) (w 0xe41634a4f894e 0x1b1c50f4037806e 0x29460b08174943f 0x16c2529c5f310f9)) (q (w 0x17cc47f4a5580b6 0x2966514858294af 0x162431b864d0591 0x297633285b494b7) (w 0x297e1a182710d71 0xb5a36ec6dd0021 0x18cc35c4a45948a 0x79416d4a618c6a)))) (q (q (q (w 0x299614487d694c7 0x362533c0b50309 0x9d416b4a69815e 0x29ae33186790d72) (w 0xb42523c667148d 0xddc2474a6d8cce 0x29c61c583b694df 0xb524e8c9d10599)) (q (w 0x17cc30d4a73839a 0x28a61848a2894eb 0x61253bc5f10d81 0x29ee16a8a7984e6) (w 0x5e253ec26f05a9 0x15b42d04a7f807e 0x174c33586a49503 0x2a1633182d09507))) (q (q (w 0x10a2543c2890f71 0xa243ea4429816e 0x2a2e14487c69513 0x2a3602c805d01a1) (w 0x168a547c2890f99 0x13f42404a918be6 0xc6c13889e49527 0x29f653e8342952b)) (q (w 0x261e1e489870ec1 0x17542ed8a9786c2 0x2a6e322858e9533 0xc7c19f4a9d8d3a) (w 0x1af431e86be953f 0xfc12981c68d7b 0x81e21382068d7f 0x27f21fbc04107ed))))))) (q (q (q (q (q (q (w 0x65435f49fd80ba 0x1a0e2e886828d7f 0xe4a304c5cd0c11 0x1734306439386a6) (w 0x182e2e6860a8c1b 0xdd2230c35508c1 0x12b4251437586a2 0x79e0cb81e68947)) (q (w 0x17b2307c5cd0c1d 0x172c2f745ed8b96 0x71e0ca81c68bdf 0x7220e1c1950385) (w 0x6540e541c9832a 0x7160ca81c48397 0x2a12550c2e11509 0x17345154aa385ca))) (q (q (w 0x233608b88cc9457 0x74a2f2c5c30bc9 0x63c0ea41d3831e 0xa8e0c882a283ab) (w 0xdf21b0c34906c1 0xd2c1bf437d8696 0x6b60c681ac86ff 0x18021afc34906bd)) (q (w 0x171c2b746018b8a 0x6be0c681ae8adf 0x25da0d8c18d0361 0x194c4eb49778cb2) (w 0x279e32c89e693af 0x283a54ec6531539 0xd444af43298652 0x26ce33389b292bf)))) (q (q (q (w 0x2a52206c51f0819 0x170c54c4a0f866e 0x28b62e28a2c952b 0x4236cc6d90021) (w 0x1b5c00846d18da2 0x1b5e39482288023 0x8a2394c72b0451 0x1cf415142298e5e)) (q (w 0x1cbe39f82a28e57 0xf22151c7410545 0x1ddc1e4473d8eea 0x1d063bd83c88e7f) (w 0xf223bac77d0791 0x1e7c2b743c98efe 0x1dee3d1856e8eef 0x15ba3bec7a10add))) (q (q (w 0x1edc33b456f8f3a 0x1d3e3d9874e8cef 0x1da238ec7b30e39 0x1ecc36b47698f66) (w 0x1cf63d9873c8daf 0x1c4a2b7c7b30add 0x1ed43a247138f6a 0x1dfe3da87a68e8b)) (q (w 0x1ca2368c7b50da1 0x1ed439f47298f6a 0x1b963d886e48e7f 0x1c52376c7b10dd9) (w 0x1ec439047158f62 0x1d863d887608e43 0x1dda3b6c7b10ed9 0x1ebc38b47778f62))))) (q (q (q (q (w 0x1d8e3d787628e2f 0x423b7c7af0edd 0x1ebc11440118f5e 0x1d063d787408453) (w 0x1c0a378c7990de1 0x1e6438647038f32 0x1d963cc87648e1b 0x1e323b8c7990ee1)) (q (w 0x1e643cb478d8f32 0x1b663cc86d88f2f 0x1d623bac7990ee9 0x1d6c38d47598eb6) (w 0x1c163ad87048e37 0x1b9a393c75b0e4d 0x1d6c37946e78eb6 0x1d363ad874c8de7))) (q (q (w 0x1cea387c75b0e1d 0x1d6c151473b8eb6 0x1d6e43680228547 0x8a1e9c3d30045) (w 0xd44011435586aa 0x1e663ff802286a3 0x8a3cec86b0045 0xd4c0114347868e)) (q (w 0xd5e1ab802286a7 0x8a1e6c3cd0045 0x20ac01143d987b2 0x1e8643180228f3f) (w 0x8a3d1c8570045 0x21d401147a790e2 0x1ec642d80228f5f 0x8a3d9c8670045)))) (q (q (q (w 0x217c01147b58fc6 0x1f8e42080228f6f 0xf72011c7c50045 0x200c1ee40218042) (w 0x6600c83dc8f8b 0x1f1200ec01d07b9 0x20743ad43dd903a 0x1e660c587988eb7)) (q (w 0xd1a3cec81b0f39 0x66c1ab43479002 0x1f16173892a86af 0x1df23bdc1930ef5) (w 0x64c2b7477d8326 0x1dde0c987768adf 0x1e823cfc7f90f3d 0x201c3d147a19026))) (q (q (w 0x1e9e41087a68f47 0x1ec23d7c8250f5d 0x205c3d947b19016 0x1ed63ed87b48f67) (w 0x1f8a3dbc80f0f6d 0x1ef401147e38ffa 0xca632b83288047 0x2a523dec9b305a9)) (q (w 0x69450447ff8692 0x20762e9858e9007 0xae2415c1a50b05 0xd52420c1a51262) (w 0x120423f845906d6 0x25f242bc65509fa 0x68c42dc29f053a 0x71a42fc2bf0576)))))) (q (q (q (q (q (w 0x218e16689d10072 0x774433c6670b61 0x14a4299801c90d7 0x17cc5398a2690db) (w 0x17b412b86a090e3 0x11fc1fa864710eb 0x13f446b86550902 0x9041f4892091af)) (q (w 0x24c62bf85810b86 0x1a724d9c5f31095 0x7742d7487590ea 0xa2403881f8952b) (w 0x2a960d282b89533 0xd0a507ca0f0685 0x2a9e19f831b0522 0xcfa554c3590909))) (q (q (w 0x18a45524a0f941e 0x10c1644aab947e 0x2abe3ae835e955b 0x2ac616386bf02f1) (w 0x2ace2bf86250d1d 0x2ad6227844d12f5 0x17b255bc4310ab5 0xb241fc8ab984aa)) (q (w 0x18f4321869f0d42 0x2af64ac82ba9577 0x1a8c350824f1265 0x2afe4df86929267) (w 0x25f60e781d112f9 0x71a560c6790d75 0xb24165804304aa 0x2b0e35186a10c92)))) (q (q (q (w 0x2b160ce81cd03e5 0x2b1e14a82910471 0xcea564c06301b5 0x9ec19d4acb958e) (w 0x254e28a8952959b 0x2b3e21684310791 0x1a92568c10f0f45 0x27c16785ed0c92)) (q (w 0x2b4e0bc86bf013a 0x128256ac5d70c31 0x1be40994ad78c8e 0x24743114ad98022) (w 0xa9c525491d8ab6 0x38607084c895b7 0x2b762e185c50c35 0x2b7e0c7818d03e5))) (q (q (w 0x19ec29d845b1319 0xaa422e80f0931b 0xcea570c10f02be 0x1ea42f24ae385c2) (w 0xb8416c4ae58eea 0x2ba63348ae7854a 0x11ba575c5750c61 0x56c1804aed81e6)) (q (w 0x71c124833a82b7 0xb844da82cb0086 0xc0632b81e9054a 0x155a577c4db08d5) (w 0x7ca578c4db0a2a 0x2bd62bc8af383aa 0x2b0257bc2e1153d 0x8841994af98cc2))))) (q (q (q (q (w 0x15e431843318662 0x2bee17089b48667 0x2bf634f83f90bd9 0x155a57fc5430d81) (w 0x18c0fc4b0189b6 0x2ade2708ab69607 0x2be6362854315f1 0x71a582c4a90901)) (q (w 0x69c1af4b078492 0x13b2584c57d0afe 0x12fc585c73d0f12 0x2c3e28586a4961b) (w 0x1202588c3850761 0xe044674b13824a 0x2c562838906919f 0x1ac2180c32b0601))) (q (q (w 0x2c5e30c8a839506 0x17e433a84e11241 0x254c35b86b50aa6 0x6400e87ae9633) (w 0x5ec06b4b1b9172 0x2c7e04380da963b 0x1b145604b218132 0x29a603d8a689647)) (q (w 0x1862592c4d908d9 0x19d41974b278ba6 0x10ec06d4b298eb2 0x2cae04c80870032) (w 0x2cb62e185c50c31 0x6340c9857f1021 0x2cc62078618965f 0x2cce22a84a9093d)))) (q (q (q (w 0x268259ac6690a86 0x17542be4b3789c6 0xd3c430886f1673 0x138c2ad4b3b8692) (w 0x172434888b2967b 0x19b451f4b3f8b86 0x2d0e441887b1683 0xc3a59bc5d5166d)) (q (w 0xbec36b8b458e86 0x17542718ab2968f 0x2d2e2208b209693 0x2d125a6c3f904b5) (w 0x10c433782fb0e7a 0x188c34b868f085a 0x2b745a485d50342 0x103c2ac4b4f89c6))) (q (q (w 0x2b7456783c90c42 0x19bc4c38b0896a3 0x17245a34b538c4a 0x1a3a5a3c6970d1e) (w 0xbdc3594b558b92 0x160c037835e96af 0xbdc45f4b5983f2 0xc3a300c6010e66)) (q (w 0x2d640d086010442 0x1d743d68b090ada 0x2d4439e873f0e9a 0x1a3c26e85510a96) (w 0x10b42188b53147e 0x2b7c2ea86230c36 0x150424e460195ba 0x2c2633886928f5b)))))))) (q (q (q (q (q (q (q (w 0xe8c1d480b101b1 0x120424282390f62 0xb3c32782a70552 0x5e435f8099013a) (w 0x21dc32e8125063a 0x1f245a384d909c6 0x9ec144827f050a 0x202c44781e9055e)) (q (w 0x2c644485d51012 0x22440588b4f0c01 0xabc59d8ae91112 0x73c2cf40b18602) (w 0x98c35943018bee 0xd2423543a384c2 0x98c35b4601869a 0x1b144854b4f84c2))) (q (q (w 0x2d4e079814496a3 0x7d25acc2a5059d 0xcc2c14b5b80de 0x2d7e39e878096bb) (w 0xcc1af86dd0ecd 0xb841654b618692 0x1bac0834b63854a 0x78413c4b658d9a)) (q (w 0x2d9e2e3857e84f3 0x2b8a5b4c6691665 0x170c5aa4b6b863a 0x2db62b6863096ab) (w 0x2dbe0c7818d03e9 0x26525b8c23f0d2d 0x1a3a5b9c5e106b6 0x17862f083e11386)))) (q (q (q (w 0x289a5bac0550b41 0x5125bbc26304be 0x15fa5bcc06f01fa 0xd6c55a4b7b8ada) (w 0x2df6300846d08e2 0x10245bfc40f0b39 0x195c18f8b629703 0x2dd60298b749707)) (q (w 0x15f25c2c3e106bd 0x69c5ae4b878ada 0x195c18f89b496bb 0x2a8445d4b8985c2) (w 0xfac2c14b8b9712 0xcbc3594b8d87ce 0x2e4633482de971f 0x195c5acc32b16b1))) (q (q (w 0x2e5632486a09727 0x17143584b97859e 0x23ac45b4b998b92 0x11a45b04b9b9166) (w 0x2e7e18e82c6973b 0xfac2be4ba185c2 0x2e5e32b8b969747 0xb3a5d2c65d1105)) (q (w 0xe1c2d64ba78656 0x2eae2b68b749753 0x1ac25d6c5d30d39 0x2ebe28d8559080e) (w 0x1a425b3c5c316cd 0x1a425d8c5e3047e 0x11c1a849c39386 0x178c4c48bb09767))))) (q (q (q (q (w 0x2ec60f082de9313 0x64010801d0f41 0x2dc61208b70976b 0x2ede0d3806f03f1) (w 0x2ee622a84a911f9 0x7da5d2c6571749 0x20845104bbb839a 0x4942424a21863e)) (q (w 0x6545d94bbd88aa 0x170c2e3857c9767 0x2f0633a86b2977f 0x23125e1c02106a5) (w 0x155a462c3e107ca 0x19bc3494bc589c6 0x2d660928b58978f 0x8400c801d0f61))) (q (q (w 0x4945b14bc9911e 0x1e4e33487929797 0x1a925e6c44d08d5 0xc745e54bcf8cfa) (w 0x1dcc1be4bcb8cba 0x2f4e1c383b697a3 0x155a5eac09901ad 0x19142d64bd7880a)) (q (w 0x146c28a877497b3 0x146c28a877897b7 0x2bbe2268aee97bb 0x2c6e45c80211635) (w 0x156a5efc5431109 0x65416444338866 0xddc2524be18332 0x138c2ea899497c7)))) (q (q (q (w 0x2f9e18e8be097cb 0x2f0e1c083891785 0xee25f4c3e10af9 0x1a3a5f5c44106ce) (w 0x150424d4bed8cde 0xed25f8c38117df 0x2faa49ec93d06ea 0xec1d74beb810e)) (q (w 0x2ab41654bf3876e 0xd9c22083b0955b 0x1db41be4bf5810e 0xd525fbc51b17ba) (w 0x15343474bf988ba 0x2fee33685d50d62 0x2ff609289c50595 0x20ca5ffc4190c1d))) (q (q (w 0x4941674c0185c6 0x2e065c085589807 0x1ea2602c05706f9 0xd52603c3610eca) (w 0x2f5c2ad4c098712 0x101c201859c97af 0xb5a5c0cb811817 0x14e424d4c0d83ae)) (q (w 0xd7407e8470981f 0x304e2f8859e9823 0x159a60ac369038d 0x306629a8c178872) (w 0x42c60dc07f0f3d 0x55260ec14f02a6 0x11fa08dc08b0236 0x198c5074c1f89fa)))))) (q (q (q (q (q (w 0x298e3338a62941f 0x285a610c5d51385 0x295250bc6c714fa 0x643cf4a5580b2) (w 0x1b145074c238042 0x9d42d581e6941f 0x1b144f24c2580be 0x30a605a817c984f)) (q (w 0x284615c11502f1 0x30be4aa84a0985b 0x288a618c4350c45 0x1fc1aa4a5f94be) (w 0x30d621a855a9867 0x54a61bc2a90f3d 0xdac60a407780ee 0x30e621583b2982b))) (q (q (w 0x30ee366875d06c1 0x236261ec2070d81 0x2fc0c24c3f81e6 0x31063318b22817f) (w 0xcea61ec6491879 0x164416b4c438642 0x42408a879e988b 0x454041814a988f)) (q (w 0x312e22a84a09893 0x11fa626c10f0f3d 0x108c3064c4f982a 0xc54563834298a3) (w 0xc9428588e298a7 0x315e13d861a98ab 0x1ac262cc0ff08d9 0x10342094c5b8bf2)))) (q (q (q (w 0x104e22a847c881b 0x288a629cc53067d 0xd0c19f86bd04e2 0x317e57489f498bb) (w 0x3186259836908f9 0x24a2627c4b3189d 0x313c1664929894e 0x319627e86a298c7)) (q (w 0x319e16a805d0309 0x3132193c3271379 0x131423649bd8242 0x3fc2374c4d897e) (w 0x18c2634c349069a 0x1142404c6b8cda 0x138c3004c6d88fa 0x239625a88e498df))) (q (q (w 0x31c6091836b08fd 0x15f2639c3250d41 0x16b263ac34f0692 0x31de32f86030706) (w 0x31e61a6834b1315 0x2ea263dc4b70299 0xd2c2494c7d8cca 0x7ec2d74c7f869a)) (q (w 0x8400c83469903 0x321625b814e9907 0x321e1a783491325 0x322632c83690905) (w 0x1a8a645c2550385 0x199447e4c8d864a 0x1b143298c7291fb 0x6e417682c6991f))))) (q (q (q (q (w 0x16162c284849923 0xb3a649ca8110c9 0x14dc35e4c95863a 0x32662378854992f) (w 0x2c3a64dc5450d79 0x19e44ae4b0f8caa 0x32762b8897692bb 0x2a4a64fc3690b15)) (q (w 0x23c0a54ca18caa 0x12041f98482811f 0x329656383409947 0x15f2653c3f50bd9) (w 0x14442af4ca98d12 0xda42c34cab8856 0x32be07982ba995b 0x12a458ac6551629))) (q (q (w 0x61c4d34cb188aa 0x195408c89f89967 0x32d603f814c93f3 0x158a65bc5411219) (w 0x12b44864cb98d92 0x46442a4cbb8a62 0x158265ec0f308de 0x17cc4844cbf887e)) (q (w 0x324618e8c909983 0x11fa661c0710289 0x1202662c11f06d2 0x746414cc788b2) (w 0x9642f74c8390d2 0x332e22c8c889993 0x1582666c5710b19 0x1b244814ccf8a6a)))) (q (q (q (w 0x334632a8c549207 0x1444247853110b1 0x105c20c86bc99a7 0xd341a58cd299ab) (w 0x11f4323869c99a7 0xfb632a83ed07e2 0x7e266bc08b0761 0x4341a34cd98362)) (q (w 0x337612489d699b7 0x53a66fc45d11f9 0x47466d4ce1822e 0x338e376874699b7) (w 0xec2672c19d0b15 0x12dc6624ce7882e 0x33a6271846a998b 0x127a209c3690825))) (q (q (w 0x14ec24f4ceb88b6 0xba44b84ced88b6 0x47c64c49718116 0x33be08c84829933) (w 0x194c4374cf18cb2 0x161a679cc6f0b0e 0x18e4325858d1916 0xd1c156893f1917)) (q (w 0xbac0a3808b00fe 0x3cc0a6414785ca 0x24fe1a4834d08de 0x51c49f8cf110a9) (w 0x322c08e814c99e3 0x51c49f885519e2 0x21ca0a3c2e505d6 0x53a49fc5191546))))))) (q (q (q (q (q (q (w 0x51c1a68349197a 0xd340798c98828f 0x4346654c998692 0x332e03f8152997b) (w 0x16840e6895519dd 0x16dc432834f0696 0x3cc0a74147828e 0x51c42a8cef88de)) (q (w 0x33ba0a3c349069a 0x196442a8349069a 0x33ca0a3c2e9028e 0x12c442c4cef84aa) (w 0x148c37b812e99e3 0xf14007800b077e 0xd341a58493091e 0x12bc42c86a9026a))) (q (q (w 0x1592005c14710ba 0xefe288800f8856 0x60467786051375 0x194c33c858d0d82) (w 0x12dc42a8c6f10de 0x15c433388691002 0x144400581470b6e 0x26ee25881468017)) (q (w 0x26ec42c800b091d 0x33c2005c34d0696 0x2c439814718f2 0x26ee25c885c8017) (w 0x117a005c1470016 0x1b0222fc34f0696 0x33c633c8cef8cc6 0x21bc43985110be2)))) (q (q (q (w 0x31bc4c5848f0b3a 0x21541a7834d0696 0x12c425b885d10b2 0x2c43281470972) (w 0x7340ee8c928017 0x321c16a8829028f 0xd2c247893f107e 0x24fe0058861069a)) (q (w 0x20fc649cc871051 0x24fc679c2e505d6 0x320a49fc00b10c2 0x107423f84cb0a12) (w 0x19a422a849f0942 0x320e49f88590956 0x320c66d805b02a5 0x19a425584550942))) (q (q (w 0x218449f885919e6 0x2546494c838016 0x5444b4883f19b7 0x11bc63780f310de) (w 0x21546798349069a 0x24fc42c8c830962 0x218249fc00b10c2 0x26ea4b4c00b19b6)) (q (w 0x25a40a9493f927e 0xbac649493f927e 0x2c430893f12d3 0x13f432a847c927f) (w 0x31be0ee82da9377 0x674166863305a1 0xd3c1a48c990b02 0xb94152800b10c2))))) (q (q (q (q (w 0x21ba005c93f107e 0x239454984d911ba 0x2a1443982d10c82 0x47c32e82cb0612) (w 0x16c61748e5854a 0xaea49fc66900b2 0xda40054a938536 0x320c3428b3a9907)) (q (w 0x51e1a581469907 0xb624fdc66913f5 0x25a40a94c939526 0x15841b483a510c2) (w 0x334c27e84b70016 0x23921d2cc8310de 0xe9441f48e585ca 0xb521d2c4b711ca))) (q (q (w 0x321c41482eb028e 0x51e005836910c2 0xb444c5866910b1 0x20fc1728a8510e6) (w 0xd2c1d2885d028e 0x47c5c14147869a 0xa9432d82cc823f 0x53c1d4814a859b)) (q (w 0x2540a9400b8016 0x239625c814e874b 0xd241a68aed0015 0x752005c14710aa) (w 0x94c0e141478e42 0x2e174800a92d3 0x2614576c66305bd 0x16740e685f11907)))) (q (q (q (w 0x3cc4f44c998b42 0xec2669c2e1054a 0xfd41ba4cdb810e 0x1e8a679c3af17e6) (w 0x220400e80190042 0x127c1c88bf899eb 0x1e8a5fcc665093a 0x183a67bc109022a)) (q (w 0xa9c1644cf984e2 0xa3448b4cfb8372 0x33f633382d6922f 0xf2267fc44b0925) (w 0x2ee2680c3eb097e 0x199c4cb4bb98cca 0x340e02381c2932f 0x16742d0826703a5))) (q (q (w 0x341e2b8886a9a0b 0xc42214c43b0851 0x9ac17b82290e92 0x342e09d85589a13) (w 0x2f3e11c831b179d 0x343607c81010db9 0x6400e80210f69 0x1b0c5124d0f8fe2)) (q (w 0x72688c6470c82 0xb52689c439087e 0x345e4fe8d1585d2 0x104a42dc85b0575) (w 0x116c60744138cb2 0xc343494c0f8cc2 0x25425b81549a33 0x3476048814a9a37)))))) (q (q (q (q (q (w 0x341a68fc5eb0b1d 0xc9434f4d078b72 0x241e27d89069a43 0x1832691c2450d2d) (w 0xae2692c277084e 0x2912691c30d1a46 0x288c52f8d278c92 0x198c17486c7067e)) (q (w 0x34a6201837e94bf 0x2cba695c1210f31 0x2e12696c8110baa 0xb8c4a44987930e) (w 0x195c15288cc9293 0x304e60988149a5f 0xb6c0ed810f1a55 0x2aca695c2e3054a))) (q (q (w 0x62c4e24d318baa 0x18cc1648d339032 0x251c17182a51a56 0x3ac3cc4d3585c6) (w 0x8e416a830703b6 0x10c16281b3128e 0x62c695863d1a6a 0x1e6617182a51032)) (q (w 0x201440f844b18d5 0x64c0c8865d0cae 0xb2c4a38d329a57 0x1e6417182a51a56) (w 0x1e6447a88228f33 0xb423ccc2e3054a 0xb8c3cc88090cd2 0xa9431989e88f33)))) (q (q (q (w 0x1b0428884909a57 0x34ae69582d09a67 0x291a517c1e1145d 0x63c5194d35854a) (w 0xb4433188230326 0x28ce1708d35102a 0x2b7a69ac9010921 0x1e6469bc7f7159a)) (q (w 0x28cc40c89c505c2 0x17b434f47998316 0x322269cc5011467 0x1ca69dc4550952) (w 0x16f452d4d3d8dce 0x15c45d44a5b8372 0x34fe56f87f69753 0x350636086470949))) (q (q (w 0x18c26a1c5111425 0x35160c981910896 0x351e33685190d61 0x52a6a4c4e311b1) (w 0x197c35d4d4b812a 0x353e256849e9a9b 0xbb432d831319f5 0x33ee03e814a8627)) (q (w 0x2b7c2cf86130d1d 0x12143fb881509b2 0x19641b485bd0b6e 0x18c4224818f1a5a) (w 0x64415e80f30326 0x20140c687990ff6 0x184424585529aa3 0x15c440a859f0b42))))) (q (q (q (q (w 0x204432c83690b0e 0x1a3c40685d30baa 0x64c0c784d909fe 0x19641b484849023) (w 0x35444088d2d1aa7 0x3cc0c986310892 0x6340c88805057a 0x1862408c7990ff6)) (q (w 0x17c41bb83b30856 0x4e41b48d330926 0xb9c3fb81f500c6 0x35460c6818f0cc6) (w 0x35446aac2e90fb1 0xaf415c8689165e 0x1e643fd818d0322 0x19b441186270cd6))) (q (q (w 0x34fa6a8c8051022 0x1f6419d827b1a36 0xae418482bd01e6 0x1e643fd8191031a) (w 0x341c69b4d3f900a 0xddc2f8859f102a 0x64c0c784931a66 0x245c19d48158cc6)) (q (w 0x23d45b782ab0fee 0x2cbc69f88150272 0xaf415c83090d12 0x63440c818b0322) (w 0x189c33587990ff6 0x2056408866d1046 0x304c6994b6f9aa2 0x1fdc0fa81390b6e)))) (q (q (q (w 0x2cbc6aa866305ce 0x205415e82b90d12 0x189c336882316de 0x6440c788110cd6) (w 0x1e643fd8193031a 0x20561f885869023 0x1eea597c2ab05ad 0x188c3fb8435052e)) (q (w 0x297c13d880d15be 0x19b434488230676 0xae418482e91a8a 0x63440c818b0322) (w 0x1a2640887990ff6 0x204434489e10fb1 0x1fea344c7990ff6 0x253a3ddc79913c2))) (q (q (w 0xba419f48118612 0x17b256fc325129f 0x27fa5b7c3fd04b2 0x18c0fa49ff8972) (w 0x1fdc0a5818d031e 0x1eec3ec82e91a96 0x6340c882bc831f 0x3cc3fbc7990ff6)) (q (w 0x1d8c3a4418f831e 0x1a82609c31106c2 0x191c2424d378a16 0x280e0798a029a7f) (w 0x284269bc6791a6d 0x12dc4fc428f851e 0x338c08249f98c8e 0x86400680050622))))))))) (q (q (q (q (q (q (q (q (w 0x105c2b44005844a 0x63c3448004801b 0x11443398630800b 0x13b20c9c1930322) (w 0x1415c4a1187c6 0x1fec0c681910fee 0x32941fb40058f32 0x5843238259090a)) (q (w 0x5e40ba86a10d46 0x62c3fb80f3064a 0x13f436486551032 0x1a2440f818f100a) (w 0x1d3c19788c68317 0xc4409b87430922 0x14643fb82b90aae 0x6340c8818b101a))) (q (q (w 0x1a24112821f0432 0x206600287990ff6 0x156409b832f12c9 0x1d2c3a7878d1422) (w 0x87c10c83110e86 0x14640c78689044a 0x100c313898a8433 0x86415c421f975e)) (q (w 0x6340c887f70326 0x206400287990ff6 0x64e3338a2e800b 0x16002818b1019) (w 0x208a0c5c2ab1495 0x201432a800518aa 0x16344881f031e 0x2afa0c7c663184d)))) (q (q (q (w 0x14bc2b1421989c6 0x1a26174814e844b 0x6340c882bd01e6 0x20123fbc7990ff6) (w 0x9ec4b5480d93c2 0x208e25888fc9033 0x1440484b10fed 0x115432a8b048fef)) (q (w 0x34b24f0c50b12cb 0xe1c6834a2f9912 0x12a440687d8960b 0x1fec00288090962) (w 0x28bc40f480d8f32 0x1eec40284551276 0xaf407987f70fb2 0x14404818d0322))) (q (q (w 0x163cc87fb101a 0x1df2005c00b0fc1 0xd3c3bb418d869e 0x1dde1a7877a8323) (w 0x33222b7c34f0add 0x31a4005477b87fa 0x104e25484128efb 0x337a3ccc4b71979)) (q (w 0x19745de47bb8962 0xc9e32d83268fb3 0xfb23f0c65918c1 0x19a462543ed87de) (w 0x1fee32b89028fef 0x33ea402c5c31a01 0x12cc42b480985d6 0x207e2738b72901b))))) (q (q (q (q (w 0x296a42bc669185d 0x18cc55d49038cb6 0x296e2e18ae4945f 0x2b0a55dc65d17f9) (w 0x1b245534ac38cae 0x262611e8988954f 0x17824e8c9d118c5 0x139c46245e187c6)) (q (w 0x274632e89d0918b 0xf22572c1b31711 0x264a5b9c4db09c2 0x191c2c249938ada) (w 0x142c35086a3172e 0x12122c2c1250656 0x1a8c3238255194e 0x4941958927172e))) (q (q (w 0x5e25cbc6550a16 0x2ff63518bbd96de 0xaf25bbcb7703e5 0x1a40fa4c2f8356) (w 0x1461d4c4b83a2 0x31561fa86a29877 0x124a630c4450ad1 0x2b02631c4530256)) (q (w 0x1b146a64c698cc6 0x22945da4ca58cf2 0x329e3628c8c976b 0x21443f98aa31175) (w 0x50c06f8b60997b 0x1242664c005028a 0xde44bd4cdf8256 0x14460848f0256)))) (q (q (q (w 0x1cfc3c8852292f7 0x33ee26c855a99c7 0x3406330845b0949 0x34b61e484df08d5) (w 0x351600286dd1876 0x353627389b108d5 0x1436686eb0205 0x35561788d4a9aa3)) (q (w 0x53a6abc23d0361 0x17545bd4d598216 0x357630286c09ab7 0x7400c80210045) (w 0x342b14d5f8fa6 0x358617382d4801b 0x131626084c50aa5 0x358e12f82670c41))) (q (q (w 0x26ea62dc62718b5 0x14cc2b24d65894e 0x7744ab4d678872 0x3fc4014d6985ce) (w 0x200c234882a9ad7 0x35b60d285d51566 0x1864310824114b5 0xfa42ec89209adf)) (q (w 0x35c600285810afe 0x286633283871431 0x1ac266dc36b19b5 0xdfa6b9c6730a3a) (w 0x2c942b04d758ee6 0x147428f8920964b 0xa743534d77800a 0x35e63618c688d4f)))))) (q (q (q (q (q (w 0x35ee31b864b0909 0x35f62ac83e30aad 0x2c62516c0051459 0x1442f4b19800a) (w 0x25f6002897c90bf 0x1b32498c0051261 0x1400846cd800a 0x1b4600286d08023)) (q (w 0x1b7255ac0051569 0x1436946dd800a 0x1b6600286d88da7 0x1cca398c0050e61) (w 0x143964733800a 0x1b5e00286d68e5b 0x8a2394c0050e51 0x145be4229800a))) (q (q (w 0x2d1e0028b4696fb 0x248256cc00515b1 0x145ce4921800a 0x2d960028b64973b) (w 0x34225b0c00516c1 0x1442d4d09800a 0x160028d0c90b7 0x284650887410f15)) (q (w 0x32764448c9d1115 0x1cc25d4c5b71751 0x16e42d74d0d8db2 0x30326bfc57103ba) (w 0x1a945e7863d0c92 0x1b8636686e09b03 0x1b6438c4d8380ea 0x1c840e94d85835e)))) (q (q (q (w 0x147c35b4d878e5a 0x362e28c86b69b13 0x8400c801d0f6d 0x1b741e44d8d9136) (w 0x143427c8d0e9b1f 0x11c415b89c69b23 0x108c6874d9389c6 0x1b146138ac10996)) (q (w 0x195c5a888eb07f2 0x18b42cf4b51863e 0x2d463318b509b2b 0x11746cbc669093d) (w 0x31561f98c549b33 0x16ba6cdc1a50579 0x367632686430b76 0x367e12c825702f1))) (q (q (w 0x19046d0c2e905b1 0x1e242744da38c9e 0xc46c24da58e7a 0xd026c2c2b90576) (w 0x36a612b8da7849e 0x18626d5c2ef0235 0x36b62fc86b1080a 0x26d2488c6d11221)) (q (w 0x37c6a84daf85c6 0x145c28987789b63 0x23d40eb899c9b67 0x199c637499d85aa) (w 0x36d625b847e98df 0x26a26dbc36b023a 0x53c3f84db9834a 0x1a7a6ddc0f301fe))))) (q (q (q (q (w 0x36f62e585d10ca6 0x24826dfcdbb11b1 0x199c6bf4dc18616 0x3716271846c9b87) (w 0x136427186a31169 0x16dc6564dc78b96 0x32b62e785cb0cb2 0x1a7a6e4c519117d)) (q (w 0x372e2e585d10caa 0x22926e6c119029d 0xe5c2c54dcf995a 0x17342d785ad03f6) (w 0x16ca6e8c5cf0b96 0x16242c381fb072e 0x172c2e68dd10c66 0x162c4524dd18b9e))) (q (q (w 0xe5c0f9819d034a 0x17342d785ad039a 0x1d726e9c5cf0b96 0x11a45c282670dae) (w 0x160c311861b0056 0x2acc4cd81f91006 0x1754555830d0616 0x6940fc4dd5834a)) (q (w 0x17341058c809baf 0x1db41bf420b8b9e 0x190c5564c818ef2 0x195c34f4dd98c66) (w 0x2ed26edc5cb0ba2 0x18ec15e8589034a 0xf6c1eb83d10536 0x30d26eec5cf0b96)))) (q (q (q (w 0x36e45da4c35830e 0xf443518dbd09b2 0x377e2e583db07ae 0x172c1b486590b0d) (w 0x3fc0a04de18b9e 0x3796258849e9bc7 0x11c26f3c1cd05ad 0x364c2354de986b2)) (q (w 0xadc3494d9389c6 0x2a5c226866f08da 0x154c218842d1b26 0x1b2c27186c10a22) (w 0x313439f4d939b1a 0x351421b80f90f06 0x176c20280510c56 0x18842d1859f0d62))) (q (q (w 0x22e42f98a750cda 0x17446c985490d8e 0xf6c1eb83d10b9a 0x68c45a88690b82) (w 0x213c44081f303ee 0x196c32c86531bce 0x20e413d86330c76 0x8c445282990182)) (q (w 0x2f426c9c339046e 0x167c2d086dd0bea 0x1a4237862b089e 0xf4449681531a1e) (w 0x18c43483db07ae 0x36ec163884e97a3 0xe9c4408bd101e6 0x163c1ac883906d2))))))) (q (q (q (q (q (q (w 0x7dc0ce80290b12 0x20e42e785cb03e6 0x36ee5af843697a3 0x35cc28c851f07ca) (w 0x17cc53a8d350c42 0x2f426f5c8690b82 0x229413d8d9314e6 0xcfa5e8c339066e)) (q (w 0x1ae26c9c8dd0612 0x37be45c8ded8cc6 0x17342e884e31b26 0xc946de4df19102) (w 0x37c66f888b51be7 0x223a6fac5cd192d 0x1af4330855d1b7e 0x19b442788b90d72))) (q (q (w 0x174426c8693063a 0xcfc18488810b9a 0xefc358455d916a 0x22e42f9866d0c42) (w 0xc9445a855d1bea 0xefe6f8889b067e 0x35cc2358033152d 0x21a42e0844b11b2)) (q (w 0x12b45e44dbf8be6 0x159c2b284d91b7e 0x176c2158511080a 0x19b453a86210d62) (w 0xf446fa88b90be6 0x36fe44083db07ae 0x168c687806906f9 0x1db40e782e903ee)))) (q (q (q (w 0x10b428a8bdd1242 0x1ac42ed85dd05ee 0x29d446e8d470c42 0xf442f9866d1982) (w 0x21a42e083db07ae 0x36346e38def1be3 0xcd46de88b51b7e 0x174413d8881077e)) (q (w 0xf6c1eb83d10b9a 0xefe5e88839114a 0x172c6dec3690b1d 0x37b26dfc6590b9e) (w 0x364a6e3c5cd0ba2 0x1ac4310854b1be2 0x159a6c9c66d0be6 0x1884288842b0966))) (q (q (w 0x37b645a866d0d62 0x22d46f68d931b19 0x371c45c85f31be6 0xf5c1e8827b077e) (w 0x2f4441c88a507b6 0x2f462ee8920877f 0x2dec0d28aa1109d 0x1b1445a85d51072)) (q (w 0x79a6c9cdc7077e 0x164c11b82d5127e 0x2d8249fc4b102a6 0xa6c6ee89d301ea) (w 0xfa43348de70b7e 0x694625857f03e6 0x2c442781c51326 0x8c413d893f1a1e))))) (q (q (q (q (w 0x20e42b685730b26 0xf441eb83db1792 0xddc4b0493f877e 0x1f4c22285bf076e) (w 0x20e42c9806300e2 0x364c45c83bf0ae6 0x19a41528de69bbb 0x7e40fb81a5109e)) (q (w 0x37762568ddc9bdb 0x37743f884af02a5 0x24fc44d8ded00c6 0xf6c5e4883904f6) (w 0x24fe1df83d107ae 0x220442780ff1bbd 0x377e2e58c651bb6 0x6946f6c2e1109d))) (q (q (w 0x20e413d8ddd03f2 0xddc61c4ddd877e 0x16fc2f989610c42 0x264c1ac81f900c6) (w 0x3634058884f034a 0x15cc2c9827b1bba 0x2f246c988b91072 0xefc1e883d707b6)) (q (w 0xba43f84c39927e 0x7da49fc93f1872 0x356c1df4c3980e2 0x377618e82c89ab7) (w 0x37726ecc31d1bb1 0x2b9c3198dd9038e 0xefc2b98231054a 0x9ec0388dea9bb3)))) (q (q (q (w 0x24fc6c988b91072 0x377653981f29b27 0x20e41df81a504f6 0x23626eccdd9109e) (w 0x364c44084d90272 0x356c45a8dcb0d46 0x6940fc82e91a1e 0xf6c1eb83d104f6)) (q (w 0xce449f88390b96 0x37b41df8dd9066a 0x24fe17383bf9bb2 0x10d444d86c7192d) (w 0x356e2e685d50c46 0x1b1461386331a41 0x364e2e885cd0b96 0x9ec6c98d5b1169))) (q (q (w 0xf6c1eb82971abe 0x37826adc3bf07a2 0x198457f4dcb8b7a 0x37ae2e685d11bb3) (w 0x220410181190295 0x14442a984e31ac2 0x17442e686630d82 0x371c3638d8d086a)) (q (w 0xf441ed83d71abe 0x37be0798d529bdb 0x61c2ac851119dd 0x363421a8ded1a1e) (w 0x357c6e383370d8e 0xf441ed83d7052e 0x17442e6893f077e 0x22d43628df29b8f)))))) (q (q (q (q (q (w 0x356e6ad88a51b8e 0x22d42e585d11a41 0x371e21a86209a43 0x357c13d86c91b1a) (w 0xf441ed83d7052e 0x356c45c83bf0be6 0x2ed46f38a269bdb 0x3484319863b0ca6)) (q (w 0xf441ed83d71bda 0x22e445a85f3127e 0x12e41d24d219ab6 0x37842ae85649bcf) (w 0x10d4452889b0b7a 0x188428885d50856 0x1a142f98a1314ea 0x24fc6ad88b90cda))) (q (q (w 0xf6c1eb82971abe 0x348413d83bf07a2 0x37b625c81528abb 0xefc3428de70d95) (w 0x15746908d5b127e 0x2a5c01a82be9be3 0x148446c892d0d1a 0x3fc626873f0f22)) (q (w 0x37844818881109e 0x176c21788a50b7a 0x284c53a86210baa 0x172c2e086cb0a92) (w 0x19b434285f310d2 0xcdc6f88d0f1172 0x24fc6ad8d210aba 0x9ec1df82971abe)))) (q (q (q (w 0xefe1ed83d707a2 0x7340d289b719f9 0x1ae22aec1f703f2 0x2ce445a49038cbe) (w 0x32b427e8359176a 0x112c03188810772 0x144424781f70c56 0xa6422285690ace)) (q (w 0x7340ee83771072 0x9ec33385af0b5a 0x31f444782370462 0xefc45685cd0b9e) (w 0x24fe1e883d707b6 0x32b4427899b1769 0x20e4473888115ce 0x16b40e681dd06ee))) (q (q (w 0xf4413d86670b5e 0x240c45c83db07ae 0x173c63e888f0ba2 0x36341df88ad0b9a) (w 0xf441eb83db127e 0x24fe573884e91cf 0x16bc0ee88391ba6 0x17342e7827b0cce)) (q (w 0x239e47383bf115a 0x22d24dbc6dd1ae9 0x348626c84fd1342 0x26d445a83091681) (w 0x6744278b8905c2 0x22d26adc1f31336 0xb8434f884f1baa 0x356c0e682d5066a))))) (q (q (q (q (w 0x22e42e585c104f6 0x17341df88ad1206 0x199c16f43358ba2 0x24fe4cd893e9207) (w 0xcd431d8903039a 0x16ec2db8839176a 0xf6c1eb83d104f6 0x239c1df88ad0cce)) (q (w 0xcd419c82d4866b 0x16dc49f8bb491cf 0x239c0e682051072 0xefc456827b0cce) (w 0x24fe1e883d707b6 0x170426f84e31b75 0x101c4e08d5b90d2 0x175440f86230c36))) (q (q (w 0x197432b8881116a 0x136446c80b09abf 0x174436486a51b1a 0x172c1ed83d707a2) (w 0x374e33385ae9aeb 0x37861df86671159 0x18ec4e9819d0b11 0x2b9c16c884f0536)) (q (w 0x173c2e58cad1102 0xb1c0798d5e9be3 0x6740d2884f136a 0x2ed42ae81f300e2) (w 0x239c0e68de11be2 0xce419b827b1072 0xefc456893f066a 0xf441eb83db1a1e)))) (q (q (q (w 0x17342e78a94866b 0xcd42aec66707a3 0xcd61df88ad127e 0x82a49fccad1101) (w 0x172c2c585870c66 0x3cc0aa420b8b9e 0x3744105835908de 0x32b444082f3012a)) (q (w 0x82e1df88ad066a 0x22d411b8a211bb5 0x16246818586936b 0x223c2258880952b) (w 0x173463e8cad0416 0x82e1df88ad0b9e 0x8440e580430295 0x25417982af0462))) (q (q (w 0x22b419a820b03ba 0x18ec6d0420b877e 0x22942c48d5f8c66 0x7340f9899b033a) (w 0x374c2e788390b96 0x173c2e6827b0416 0x82e19a83bf115a 0x229219ac4530c61)) (q (w 0x55c0c04dd18b6e 0x374e24880e90a22 0x52a6e8c1a51ba1 0x24bc3ad4ddb822a) (w 0x7346e881f2925f 0x22b413d883911ce 0x309a473c20b077e 0x16ec4734dd18cbe)))))))) (q (q (q (q (q (q (q (w 0x82e1df88ad0416 0x22b4473c66715cd 0x82e105884f077e 0x146c2a58ab508d5) (w 0xd4a1dfc8690b82 0x124a6f0c04501d6 0x11546b24df19222 0x195422a8c6c9acb)) (q (w 0xbac16a4df389fa 0x245604a89149beb 0x1b026fbc64f1a9d 0xbc448a4df98a6e) (w 0x90c123857e85e3 0x5dc01e81749bf7 0x37f631d82d6807b 0x25f26ffc091076d))) (q (q (w 0x2f72700c29d053e 0x12c46ff4e038da6 0x38160d181f89bff 0x1a3a370c6e100e5) (w 0x2442703c66f09be 0x14c424d4e0981f2 0x383624586309c17 0x2482707c19d0571)) (q (w 0x31244974e118bee 0x17540d28b7a9893 0x385633686909c27 0x1c9270bc35d12f5) (w 0xbdc4904e198db2 0x387628c85529c37 0x248270fc0ff1579 0x175c4904e218cde)))) (q (q (q (w 0x10c0e14e238bb2 0x389e26e85529c4b 0x37606e80af0eb5 0x3d4185830d12f9) (w 0x7d415e82b9004a 0x1704118819d0386 0x8c6427883910d2 0x11b2714c4e318b1)) (q (w 0xa7415c4e2b956a 0x146c2fe86b09c5b 0x38c62cd81f49c5f 0x1a406c80dd0db9) (w 0x82c434806300de 0x69407f82be81bb 0x4ac07b81409c67 0x69c1ae85809c6b))) (q (q (w 0x7441bd8a809c6f 0x38e628f83c89503 0x1de409f80e50da5 0x2de457880ff13a6) (w 0x33fa71dc8690b82 0x37409681f700ae 0x17043bc83c90da6 0x12b45004e3d90d2)) (q (w 0x100c62d848e9c7f 0x38f406e8e349c83 0x38f643485c10792 0x223c721c6651751) (w 0x1b241928dde9c8b 0x7e403881889bbf 0xf24490870f0342 0x1fc443485c109be))))) (q (q (q (q (w 0x20e42e08dd49c8f 0x39265e5884e9bab 0xbdc72388811baa 0x1a3c51f8dad117e) (w 0x178430d85fb0cda 0x377c45a85d50c46 0x391e41c87f11136 0x392e427820b15c5)) (q (w 0x391c25f8da51ada 0x21a42e086230bc2 0x1a3c51f83091b5a 0x377c45a866d0baa) (w 0x391e3f888391136 0xbdc398870d0311 0x28fc2e088bf0e1b 0x226c6ef88b50cda))) (q (q (w 0xa1413f82890fe2 0x622726c8391c8e 0x39461e48e4f8e1e 0x3922729c8690b82) (w 0x139c1f388811056 0x12fc1448dad1ca6 0x22d433685d50d1e 0x39343f8889b1bbe)) (q (w 0x213a723c8391c8e 0x392649086a716d6 0x82c43485c109be 0x19b43f886931c9b) (w 0x562729c5f90bf6 0x113423684c901ee 0x1a3439889210e06 0x32b44408e5305ee)))) (q (q (q (w 0x170431185dd0bb6 0x17e42fd88bf10d2 0x39563f8866d0d62 0x90c0fc80711ab5) (w 0x21a42e084df1242 0xbdc49f8d5b87c6 0x3954308868f0d22 0x22fc35885fb0bf2)) (q (w 0x226c6ef88b50cda 0x391c45287f11072 0x4f40fc4e55915a 0xd640ce892d1caf) (w 0x31f42c38589111e 0x173c2e585cd0b6e 0x39666568881125b 0x3134490830b0d4d))) (q (q (w 0x396432d884f01fe 0x176c2fd85f91102 0x188c3108cad0bba 0x32b63f888690b82) (w 0x39340c482651871 0x1774308870f1212 0x21a446e8691100a 0x22d446284050cda)) (q (w 0x396e3f8889b1bbe 0xcc09e80ff19b1 0x1b5c5e68c4d0e22 0x336643485c11242) (w 0x1bc034813d1c55 0x1a3466c826503ee 0x1abc17b861b0bba 0x1abe3f888690b82)))))) (q (q (q (q (q (w 0x1e44318844b0a41 0x1dd439f82f9031a 0x184434784bf1ab6 0x396c35789090bf6) (w 0x19b443485c1118a 0x22944568cad080a 0x1fc444d8ddf116a 0x20e44568e55127e)) (q (w 0x396a656ce47114a 0x226c6ef88b50d5e 0x372357c4050fe2 0x10dc06d8787007e) (w 0x7e403180710fa6 0x1abc4408dbf033a 0x33042ed842b080a 0x17cc53a8a130c42))) (q (q (w 0x22d4336820b195a 0x1fc441c889b1bbe 0x386a357ce47114a 0x1a3c34884df09ce) (w 0x22fc35885f90c26 0x1e1e33688690b82 0x23743488e4f1009 0x32b63c3866d10d2)) (q (w 0x3942386c5c10e19 0x2424309868f097e 0x21a42e08cad0e1a 0xa143c382890cda) (w 0x226c6ef88b504fe 0x147c7224cd98fe2 0x139c3474e1b8b9a 0x386c66c8e2b8bb6)))) (q (q (q (w 0x377c45a866d0f0e 0x9fc45287f11136 0x22b449f88ad050a 0x1c34656493f914a) (w 0x1fc444d8ddf116a 0x32b6142827f0512 0x274c66ccae9109d 0x16742d1862d03d6)) (q (w 0x32b428f8409111e 0x19b45098cc10be6 0x1fc444d8ddf116a 0xa9416289d0995b) (w 0x27464278ae305c2 0x2374722c4bf1b49 0xcba727c8690b82 0xbdc72ac7290ea2))) (q (q (w 0x393e2e08e4f1cb7 0x322411882c515c5 0x1154253862d03de 0x1024447859d0b46) (w 0x22046df8e4f0a3e 0x330430c85db195a 0x82c49f85f31426 0x226c6ef88b50cda)) (q (w 0x9fc72388a50fe2 0x8c641c86af050a 0x185c484870d0d21 0x9fc14282310c2a) (w 0x22d433686af0512 0x1fc441c889b1bbe 0x19b472986b08463 0x1abe3f88ddf116a))))) (q (q (q (q (w 0x1cc4226870301c1 0x1abc34682f71242 0x22fc43485c10bba 0x19b435885f90bf6) (w 0x3863f88ddf116a 0x1a4431182f71ab5 0x382357c7f10d1e 0x17ec2fc86af0bb6)) (q (w 0x22d433688bf0d62 0x3922070c7f11bbe 0x21a42e088dd097e 0x226c6ef88b50416) (w 0x1d0c07f830e8d5f 0x170449086d7189a 0xc2c725470d90d2 0x17ec35783090e1a))) (q (q (w 0x22d431186210bba 0x226c07087f11bbe 0x24fe03884368d5f 0x1e0c726826503ee) (w 0x170446e84bf0e7e 0x184448485dd10d2 0x1fc444d8ddf116a 0x213c07a846c995b)) (q (w 0x1a45718ab51a8a 0xbdc386826503ee 0x242465683090d1a 0x17042ea85dd0c22) (w 0x377c45a820b10d2 0x213a656c7f11136 0x356c723c30b15c6 0x1a4430d83090bf6)))) (q (q (q (w 0x82c3578cad0d1e 0x2de46ef88b50cda 0x1abe44d80e10fe2 0x32b620285f90c41) (w 0x3846568e2b0d5d 0x226c6ef88b50cda 0x17546e740e18fe2 0x1d0c6ea830e8d5f)) (q (w 0x11fa6adc5c10dae 0x213c1ac81250966 0x356c0d0830d0b06 0x348417b8dcf1072) (w 0x22b42fd86af0d22 0x19b445f8a130d62 0x1fc441c8ddf116a 0x1abc4564d5b9102))) (q (q (w 0x39126e7c5f30d5f 0x39526eac8690b82 0x6746df4e2b8b82 0x38ac13281f31c8b) (w 0x24246ea88dd05ee 0x17742ed88a51b9e 0x22046ef88b50baa 0x8c40708d5b195a)) (q (w 0x373e41c87f11136 0x188c25f83e31b49 0x356c6568dcf0d1e 0x19b443485c101c2) (w 0x20e444d8ddf116a 0x2372070c2310fe2 0xbdc3864cad9c9a 0x3dc61d4cad995a))))))) (q (q (q (q (q (q (w 0x74426c8b2508d6 0x111471f84ad0c56 0x223c456859d0b46 0x32b428f84091c36) (w 0x184c2ed88a51212 0xa243e988690baa 0xa1413f87870a22 0x2c963f88ddf116a)) (q (w 0x139c1848e470e19 0x2c946d6868f0d22 0x19b41058b790f0e 0x9fc3f88ddf116a) (w 0x2742386c89b050a 0xbf46df819d0572 0x237426c84bf1242 0x9fc10588690b82))) (q (q (w 0x8c43868881050a 0x24242ea88a50bb6 0x19b407086130d62 0x1fc444d8ddf116a) (w 0x9fc2e08e5b1072 0x3843098909050a 0x20e444d8ddf116a 0x7bc5a947878fe2)) (q (w 0x115425385a31912 0x102470d888f115a 0x229435887870a3e 0x22d433685d50c26) (w 0x22043f8889b1bbe 0x20e411880e10e1a 0x19b472d86908f0f 0x1fc441c8ddf116a)))) (q (q (q (w 0xa1413f88bf0b82 0x1fc441c8ddf116a 0x12cc222856093a3 0x1e1c69089d10a22) (w 0xa243e9870d1102 0x226c41c823101c2 0x195c353884e81c3 0x136426d86a51242)) (q (w 0x17442fd86110aa6 0x1fc443485cb0b82 0x395a118c5d70bb2 0x189c235846d0af6) (w 0x1c3631086b10aa2 0xc9438685f90461 0x1a9c49042318fe2 0x188405885fb109e))) (q (q (w 0x153c28a851b0a32 0x15cc2ec85d70462 0x8c63f888690b82 0x11ac23680fd152d) (w 0x184435886270ce6 0x17042a98431085a 0x22b23c3c7f110d2 0x18844e8ce590be6)) (q (w 0x1a9426c87870a9e 0xc9411888a50ca6 0x8c63f885cb0ba2 0x374592c26503ed) (w 0x1adc33a8b211242 0x184456787d30d62 0x15644d3842b085a 0x2bc410588690b82))))) (q (q (q (q (w 0x2d4e2eb85d90fe2 0x14640588e33109d 0x32b63f8857316a6 0x1364690c3250d49) (w 0x356e2e585d10aae 0x373e2e883251239 0xefc0fc804f03e5 0x10c452d8a97048a)) (q (w 0x194c6ad851b1b9e 0x2bc45bc8cad114a 0x1fc443485c10462 0x342458c4231916a) (w 0x170438685fb0c22 0x1fc4118824710d2 0x213c07f8db8877f 0xefc2a685190162))) (q (q (w 0x38ea1dfc5730fe2 0x3fc0d2814500d2 0x146c28c80b1109e 0x15cc2eb83bf16a6) (w 0x274448e43bf8fe2 0x146c52d84310c42 0x1a9426c87870a2a 0x91c1df88a50ca6)) (q (w 0x172c2e882310612 0x8c645a87f110d2 0x2c6435886751ca9 0xefe07088690b82) (w 0x2f0442782f70d4d 0x146c28c89210162 0x175c43485c10a2a 0x213a386c7f10ae6)))) (q (q (q (w 0x11c407980ff1706 0xfac2ad47878a9a 0x1c346b783e90f0e 0x185c1df85150a36) (w 0x8c413f82850c26 0x20e43f880e110d2 0xc945874231916a 0x22d41dfc5cb0ba2)) (q (w 0x1e1e28584128e1b 0x8c6118870d1101 0x195c6ba81371181 0x35ac42789b50162) (w 0x1c3645a83250ae6 0x1c3445286531259 0x14c099492d916a 0x50c0a281f701be))) (q (q (w 0x1bf45908e3d01ba 0x24b45788b79159e 0x22b410588690b82 0x10ac30d85f914ea) (w 0x188c21a87d30862 0x35ac427492d8fe2 0x2ea445289b58162 0x24b428c888f0cca)) (q (w 0x1fc42e68a75115a 0x19cc33a8920925b 0x10c421686150d62 0x1a924e8c8690b82) (w 0x136445283250ca6 0x27442ac85530e1a 0x22d43f885cb0ba2 0x1c36496828504fe)))))) (q (q (q (q (q (w 0x22b24dac5731369 0x173430c85f31c86 0xbdc3538cd893a3 0x10c430a89211782) (w 0x223c4da88a513a2 0x1c3428a851b0a32 0x1704496827f050a 0x2202386c7f110d2)) (q (w 0xefe45a870d077e 0x144428c8b69111d 0x38411883be8e1b 0x82c1a042319072) (w 0x152435486850d96 0x138c46e83bf8612 0x19b450986ae925b 0x1abe49688810e1a))) (q (q (w 0x19b435783bf0d21 0x37e2070c0e10462 0x8c633185cd0ba2 0x226c07083bf9172) (w 0x17342e88cee8d5f 0x144407088b90e1b 0x19bc25f868e925b 0x3846c988b8936b)) (q (w 0x230409b88d893a3 0x2c646ec888e9633 0x17342e884e3178a 0x4f446a82bc96a7) (w 0x22925d4c1f90276 0x2ea40ce81a51b7e 0x2d4c4408bcb109e 0x22e435789d1116a)))) (q (q (q (w 0x27463f8883901c2 0x155c2ac84dd159d 0x22e46c988b49753 0x4b436e4cad81c2) (w 0x50c4f68cd98256 0x2c845e580dd109e 0x10ac21a8acf0fa6 0x27442ab855909ba)) (q (w 0x21a42e08b531102 0x32b407088b90416 0x3763f888390d5e 0x223a3e9c06f0da5) (w 0x22e406e89d19bd6 0x1c3206ec92d01c2 0x102c6e0470d8a22 0x21a42e086190d22))) (q (q (w 0x229472282b8925b 0x189c49685d50d1a 0x9fc248849511aa 0x22e45a98881050a) (w 0x154c27284dd01c2 0x20e406e8cad0fe2 0x68c0fa492d8d5e 0x1c7c36985f503aa)) (q (w 0x1864394872d1242 0x4dc42f868d0616 0x24b4095812d0276 0x17042a984dd09ca) (w 0x213c142827f10d2 0x32b45a988811796 0x1fc407088b901ba 0x3882496c6af1072))))) (q (q (q (q (w 0x185c2a8868f0ce2 0x17044968431085a 0xa1413f86af10d2 0x24b641c80dd195a) (w 0x2f2c348830b109d 0x10b430b89210ce2 0x155c2ac8d7d09ba 0x17045a98881125a)) (q (w 0x1fc407088b910d2 0x32b4142827f0d5e 0x1a4206ec83901ba 0x2742357c6710616) (w 0x37607088b901ba 0x374386c70d1171 0x16ec2ae40dd81c2 0x82c173896a81c3))) (q (q (w 0x226c45a86c901ba 0x24b617182d08abb 0xefa4e8c23f1241 0x37407088ad14ae) (w 0xf421dfc55d1136 0x3721e8c0dd0b76 0x7346b04cad81c2 0x17cc312859f1a13)) (q (w 0x32b44568d5b9426 0x90430c4d7581ba 0x35d40c788b89b7f 0x24826e0c8b50b9a) (w 0x260c1af4dcf89c2 0x2dec59c8035170a 0x372c45285d50ada 0x22b419887510ebe)))) (q (q (q (w 0x37041df888101c2 0x35d445c8b5301ba 0x1d7e1df87f11b82 0x260e2718b191789) (w 0x189c15d81371a65 0x2f2c348884f0c52 0x17342e8833b0612 0x198c6e087f10416)) (q (w 0x261a58cc0dd05ce 0x15646be8b8109ba 0x2ce401a8b190aae 0x22942ea856d16f6) (w 0x22b44c188811b96 0x21a42e0888f195a 0x22fc45c87f101ba 0x2bfc6e083bf0ebe))) (q (q (w 0x1d7c45f88b90cc6 0xefe6e085cd0ba2 0x1d7e3a0878b09d5 0x10ac4c3c4b30ac1) (w 0x2c661f3875e95ff 0x1c325a9c2e70685 0x2f8c2d1470d8a32 0x17cc16c81cd0c9e)) (q (w 0x19a41e888ad1ac2 0xb9c6c9888f1172 0xefc28880dd0e1a 0x15921e8c55d116a) (w 0x82c5b5455d888a 0xf8c311470d909e 0xd42ee81ae96d7 0xc2415f8a3f0d22)))))))))) (q (q (q (w 0x147c1e4871b0676 0x82c43485c10cda 0xb9c1e883bf03d2 0x369407f8e1f01ba) (w 0xc2434888dd0bb6 0xf8c30c45dd8676 0x22e21f1c5db0d1e 0x14742ee4be399de)) (q (w 0x8c445c866d0a3e 0x82c43485c105ce 0x223c44d83bf01ba 0x8c638683d10fe2) (w 0x8c406e86691259 0x17762ea86188b83 0x82c19d83091925 0x3fc06e82e70cd2))) (w 0x8c42e0884f0fe2 0x170452788808b83 0x226c1df85110cd2 0x2318462)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,548888),(6,1153045214430691535),(7,1153045214564941905),(8,1805979735667294212),(12,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,657604719426961424),(27,846777897163235461),(30,120958896783493),(59,972878684850626695),(71,828755250437587089),(88,8412530502476195242009),(95,999912378652033158),(110,15771959448),(112,15772475561),(141,972878686729740421),(143,139102516584601),(163,1787985130246430726),(173,698235057715145910666859528210),(178,1126021967399051411),(191,122055791108238),(197,16778756283),(198,222108194734179),(199,17114833134),(200,218259904036963),(201,1071984270167023791),(214,10773132750418941878276),(215,10773348923201055662084),(216,10773348927599370608644),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(233,1324083581899038726),(234,1324114368627269638),(243,1035923583082487942),(257,103365435777161),(259,131401304367238),(261,1925297),(268,4612122914324513988628),(271,4685909891720273322016),(274,9445881507354093748439),(276,1806001728584532012),(280,15771828320),(316,1071983716719779985),(327,936844941103079560),(337,1842004136921817106),(355,846777897163456660),(358,1031425481885646996),(360,16510288053),(362,1507494),(366,382835107532316694),(376,12148088985),(384,56631425884201),(385,9076897086833086128283),(386,68727664451629),(393,125906632220841),(397,1139539361270186146),(403,125906430894253),(404,9445872477612233072813),(408,21341651007),(409,4501460462632102674469),(410,549493036447842323),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,1459221259950268420),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(457,1035945575865442438),(465,69827176046639),(466,118759605215385),(479,15771828318),(484,15053020595190753755202),(486,923326993851793540),(488,15771828348),(489,932334193106534532),(492,986377388634980484),(494,119860593524899),(497,68727664918605),(502,9445872495206566863053),(507,108313439240333),(518,38387453479846891496267846),(520,968383332164452484),(521,125908847091925),(532,1071978770998018193),(537,436899746557460497),(559,8523669571),(560,981902380739747986),(575,990910679573102740),(579,9261364524272049627284),(590,122060287959238),(593,15101255887),(610,53332421533776),(658,311992929939422362203222278210),(686,1153045214564941969),(695,213861857525859),(706,9445872510600803426485),(709,1062977070777794724),(712,1071984270166614182),(729,1071984270166769830),(750,68726859538512),(752,68726255394893),(754,13429788191944442740780),(758,130307430383788),(759,138554371571884),(768,6174711875),(772,139654017630414),(773,139654017630382),(774,131407076245678),(775,139654017433774),(827,15053110685878018850874),(833,1144052860663316666),(836,14496768148),(849,1153060608667254972),(851,382838957635182617),(855,68726724976693),(862,140754603065566),(863,125355601207437),(870,1751936540138848260),(871,1818771),(872,1769950938648330244),(873,1787965337157812228),(874,1153024871049322663),(875,1751958533056086060),(876,1823994134176776196),(877,3318039),(878,1842008532686258180),(879,945855437886095507),(880,19948161548430509430849540),(882,3252489),(883,3350793),(886,3252501),(888,3318037),(889,3350805),(891,2875671),(893,101715093651496),(894,3350807),(897,3318043),(898,3350811),(903,3350817),(905,3219749),(906,3252517),(907,3285285),(909,3350821),(910,3186983),(912,3252519),(913,3285287),(915,3350823),(916,1769972931565568044),(917,1801471740275482642),(918,1783483730447679532),(919,1819486138784964626),(920,1819512527466643500),(921,1842030525603495980),(925,3350833),(926,14352044320389790793794),(927,14499618272979467206722),(928,14794766178158820032578),(930,3219773),(934,3350845),(935,3187007),(940,3350847),(941,129202415255684),(943,307041169819187842248950251586),(944,3252549),(945,3285317),(946,3318085),(948,3187015),(950,3252551),(951,3285319),(952,3318087),(954,14942340130748496445506),(955,224307217989731),(956,14610298737421724516418),(957,16913375373),(958,5704802357),(959,3219821),(963,139103590605013),(966,3318109),(969,118761685926023),(971,3318111),(972,125908376821907),(974,80273342496875),(975,756685010740740136),(976,1026900988382969956),(977,954843394345042004),(979,1134987379439861884),(982,118761685901510),(983,1143994578694602878),(984,963850593599782998),(985,1035908187637710950),(986,684627416702812184),(987,1008886589873487968),(989,127008022667411),(990,128658364104876),(994,1384583),(1001,119988322751631005075972102),(1004,990910129817288885),(1008,1031448024491663570),(1009,810728206269186100),(1019,118761685950662),(1021,1139548159779504309),(1023,4612176960270029594628),(1025,486444288650321940),(1026,15053034108739421585474),(1028,92919001415815),(1030,9335065928322052685958),(1032,1153060607592603709),(1034,73753035317191154398240964),(1036,140754468405297),(1038,9003042556542897651821),(1039,68726255427661),(1041,127008023134361),(1045,486444289657053225),(1056,454900949786730537),(1067,972895730301075622),(1069,2150098844208105591415719610859524),(1071,2150098844208105591415721020260358),(1073,604183654732200676539210301577),(1075,1044962122311188646),(1077,1044962122311188649),(1078,9408893443614701092999),(1080,101163593424997),(1082,77380587633871626778149068),(1118,463924093772251215),(1119,69827377741886),(1120,51682885672982),(1121,95118830026900),(1122,68725181653069),(1123,69825297276990),(1124,8523332619641111781512),(1125,1148541614803321040),(1126,134152566751385),(1127,1148536666665402575),(1128,69827176489022),(1129,1013432525396541492),(1130,51682885394454),(1131,77380587534781988810170516),(1132,50583374045204),(1133,1148539965267435730),(1134,69827377725500),(1135,60480052568134),(1136,977380085454241844),(1137,1148557009576755388),(1138,123707407409300),(1139,1892533),(1140,12950091770787864870978),(1141,140204712886453),(1142,140202833838296),(1143,119307280056404),(1144,119307280056406),(1145,15503655081),(1146,17114267826),(1147,12415467544),(1148,9076843046387410722982),(1149,14429913266),(1150,127008090284242),(1151,69827377872990),(1152,69826371108947),(1153,15503605926),(1154,101716972601368),(1155,9003024536647971258573),(1156,69827377872958),(1157,9445881522748867313852),(1158,122060287959175),(1159,1139514072368562330),(1160,2435078316766309433348),(1161,9113790554088039424148),(1162,101167217844377),(1163,1053944579265732770),(1164,990910679573176468),(1165,636377653753832155586510954692),(1166,626473226744986171454265884704),(1167,139104663273524),(1168,262470492037476332793191841836),(1169,1098981675520925843),(1170,9002970478057333629075),(1171,1153060609606779061),(1172,9003024538847128756372),(1173,12349415559),(1174,16510263465),(1175,1108014713298534532),(1176,2048766033420227578026672261546020),(1177,5192923329947815094563755007525026),(1178,140202229817554),(1179,3252503),(1180,84122639433780),(1181,1139529467276443796),(1182,70126110225840184721735812),(1183,831924723608170158328480210953),(1184,1745043),(1185,1071984270166769833),(1186,1139511872942653588),(1187,12349464745),(1188,139102516584617),(1189,1108004270018969779),(1190,56631627382820),(1191,17181409433),(1192,123709555400902),(1193,69825498669118),(1194,14161477798),(1195,140200082030758),(1196,46733808001044),(1197,69825901346878),(1198,1153061709319774389),(1199,77379886544991440625787077),(1200,69825901404230),(1201,17114603662),(1202,1139531666433941652),(1203,14429913251),(1204,810740302977540228),(1205,140754468405424),(1206,118761551667348),(1207,118757524668561),(1208,14496768133),(1209,9371954918370892693659),(1210,1144037465017344142),(1211,1044961022799683748),(1212,45633759518740),(1213,1182079707477549035912689670677829907248103428),(1214,2150190453584585897409895756611588),(1215,623995532908949338447685451972),(1216,9335106447525834768546),(1217,4612122919274128515097),(1218,1148553160883421363),(1219,1013431976714739920),(1220,68726255132717),(1221,572010484829143110),(1222,16980336855),(1223,76473561146694288360972484),(1224,9002839869819446263869),(1225,463926291520200745),(1226,486444291267928132),(1227,9224471042172615540923),(1228,139100570427539),(1229,454892702644117542),(1230,9408893421071289884834),(1231,139100570427525),(1232,69827377856604),(1233,17181311037),(1234,1148555905367113890),(1235,53332622442513),(1236,414377898519330836),(1237,140750106255527),(1238,1818811),(1239,184665178586136593),(1240,563017029805252677),(1241,1035926878865449012),(1242,68726725271643),(1243,30830486412040401280090116),(1244,120958897053836),(1245,9335065929974743187652),(1246,815243901531111464),(1247,67623992074260),(1248,563009333223923732),(1249,563009333827764284),(1250,1053946228801650850),(1251,68725651431484),(1252,1148553160882610271),(1253,9261364506677514371220),(1254,1126021967399051474),(1255,140202498285778),(1256,2150158270771006118243477641109550),(1257,382835108740366361),(1258,990895282047819909),(1259,9335097462319832473764),(1260,69825297104947),(1261,436895898602676292),(1262,12349472829),(1263,12348530737),(1264,139102651064468),(1265,137451571470490),(1266,1153061709319946478),(1267,8560320698775009263749),(1268,1098979476296319124),(1269,68727664844892),(1270,238708374114467845),(1271,120958896734355),(1272,68725651243059),(1273,8449599696438547349637),(1274,9371909852130196578344),(1275,9224480056518695886995),(1276,139105066983577),(1277,122060287959253),(1278,113260906021007),(1279,1013411082570768532),(1280,1013430876934693072),(1281,990910679572062229),(1282,8560262142083107954821),(1283,59380406312996),(1284,486444288650280980),(1285,60480052420678),(1286,495452589698629654),(1287,1148557008905371810),(1288,2515281262251981731508037960171586),(1289,69827176489054),(1290,1153052908595773584),(1291,1148546562940928162),(1292,1040455223679320279),(1293,1108004270018969747),(1294,118761685827731),(1295,140204511600855),(1296,103915996954748),(1297,128655545450658),(1298,1153061709118619873),(1299,60480052568102),(1300,828761847171096613),(1301,139654017376430),(1302,314470321470415540720478142508),(1303,77380587620352029118365877),(1304,972878685790216327),(1305,633901773896676366565523292332),(1306,67627347927110),(1307,1153045214430691533),(1308,1153060607929024717),(1309,1153045214162247888),(1310,118759605084293),(1311,68727664844860),(1312,68726255288356),(1313,972894630654935133),(1314,1153056756886552751),(1315,127005942497455),(1316,1139548161054613692),(1317,137451571470514),(1318,972891882009985093),(1319,1108009218291196117),(1320,120958897053844),(1321,1035944471051493460),(1322,9076843046387410083975),(1323,69827377815646),(1324,56826302738939599989284932),(1325,307042076661112988414421516332),(1326,8781690634858913120422),(1327,1148546562940747929),(1328,140754603122926),(1329,127005942497415),(1330,1143993478645424169),(1331,14899601553),(1332,114361021636743),(1333,9445881522744840306863),(1334,15503655093),(1335,109407715909714),(1336,8560329700476370092167),(1337,1507367),(1338,69826236964912),(1339,1148555360443547759),(1340,14899601575),(1341,14899675311),(1342,17181376687),(1343,990895283188695173),(1344,463926292795170823),(1345,626471412470813050467133530206),(1346,17114267829),(1347,684626311486185496),(1348,1134986279256465449),(1349,954842291477291049),(1350,792725353370058887),(1351,1026899886588960809),(1352,69825901150246),(1353,98410317651988),(1354,604186074354943536044875022504),(1355,262473514794756239832709087236),(1356,22542404493329),(1357,9261364533069014925476),(1358,77380587570812985120686244),(1359,140754468405429),(1360,2089141),(1361,17114243225),(1362,454896551270432809),(1363,9335106467317245296785),(1364,9003002017000365129797),(1365,563005482785480745),(1366,9002857885867424759941),(1367,1747442840008957956),(1368,68916889132204192324452500),(1369,563009333827960868),(1370,262468981064678267941168398340),(1371,53332018831392),(1372,130307430383781),(1373,70730019589193056174588066),(1374,382843355748802580),(1375,563000534983155732),(1376,1153061709319946462),(1377,633901773084911518939671339176),(1378,91820294275113),(1379,1053944579265675409),(1380,936845489248239625),(1381,8633923005492946550929),(1382,12617973809),(1383,15053020599039849799746),(1384,7822234720708013883476),(1385,5132053813379933015035347532415121),(1386,60479918178381),(1387,1130538760897487046),(1388,3173137230899041058820),(1389,137451571470517),(1390,876592),(1391,17181941913),(1392,14429888659),(1393,12617949360),(1394,139100369035433),(1395,2015413),(1396,1761461),(1397,4501496501875354673202),(1398,17114218662),(1399,53332421550148),(1400,572010485097603104),(1401,88859811093664354722414598),(1402,5963280993770635033587318106955782),(1403,17181941941),(1404,17114833111),(1405,134153036538020),(1406,633901773896676366566664143020),(1407,1013431976714739793),(1408,436900847009046560),(1409,75319768064036),(1410,127008962699433),(1411,1026918033095172228),(1412,68725651243067),(1413,307041169708493863709275947074),(1414,307041169782294350802996265026),(1415,1139548160517644476),(1416,7969930302377627287687),(1417,9003002018649834406069),(1418,1139529467276443853),(1419,626471412470813050467133407312),(1420,307041169819187842248950194242),(1421,1144034165945630846),(1422,8228184702364379390092),(1423,936845489248239749),(1424,114361021636741),(1425,140204713099486),(1426,283753167957860360),(1427,15905701968),(1428,1842042074837803054),(1429,8634058123376835305605),(1430,876624),(1431,135252481081510),(1432,59380003897423),(1433,135254830145749),(1434,17114521813),(1435,572025878931578965),(1436,68726255534148),(1437,16913301571),(1438,563003285440167968),(1439,16912310332),(1440,69827377799228),(1441,9298185950421410545724),(1442,1747430194417139756),(1443,4612172457768168833068),(1444,563005485268770852),(1445,112711754195077),(1446,66800715545551981398753420),(1447,69825296998447),(1448,1148557005348339736),(1449,17181311145),(1450,8389484636),(1451,572024230267822139),(1452,1139544860438995108),(1453,184668477859241989),(1454,486444287844851717),(1455,12433582936723997425730),(1456,3099395315889445421062),(1457,134153036538004),(1458,25389877416323669033009156),(1459,7181475876),(1460,14899929301),(1461,59379869655088),(1462,549495786166698034),(1463,15906668685),(1464,68725651152941),(1465,123314344747336099095494722),(1466,56631425687559),(1467,3800484168587807080484),(1468,382828510462550021),(1469,59380540940324),(1470,262473817100029646078455365636),(1471,463924644064911430),(1472,463924644199129120),(1473,16980025492),(1474,1459212464192790532),(1475,59380540940356),(1476,16980025508),(1477,99516809199740),(1478,55531578957860),(1479,11732701255109542625326),(1480,14429864102),(1481,139100368961684),(1482,9445872510600199241907),(1483,1153060608130326709),(1484,8523702366),(1485,990891432280555627),(1486,3431436709216217350150),(1487,101167217803412),(1488,12148048020),(1489,454917444675936324),(1490,134702322122836),(1491,9335151479123860553876),(1492,123315045764145496331927584),(1493,56631627014151),(1494,9445872513900345000045),(1495,572024229395554336),(1496,135255433822383),(1497,108312969494662),(1498,1026940575633997924),(1499,454889953395154949),(1500,15503909077),(1501,91812442480648),(1502,1067478470777864340),(1503,7181475908),(1504,69826370846779),(1505,70730204196258027511496836),(1506,563003286044188704),(1507,68725651497020),(1508,981902380337037398),(1509,1745077),(1510,50583642480708),(1511,626471413061316077540284399778),(1512,2535571103424878000936832075251758),(1513,8560329700476840444040),(1514,936845489248256133),(1515,53332488609824),(1516,9261373541367982907590),(1517,122408425186410819356295234),(1518,119688342092277903713206338),(1519,1004420928631717972),(1520,1098981675520925859),(1521,1126030764498731134),(1522,563005485268770884),(1523,134152768102563),(1524,486444291670548557),(1525,1044953874564259973),(1526,68726725247067),(1527,9076770979996205965510),(1528,1108004270019068111),(1529,1044953874766020741),(1530,972890232742617221),(1531,2576128492272047038839695990079494),(1532,8523395679932774629508),(1533,4686036005155565740065),(1534,9445872501804106219668),(1535,139654017458350),(1536,1026922432013565992),(1537,9002970478057132277924),(1538,1468220762757849127),(1539,1643868844672458756),(1540,7933050320628762165380),(1541,56631426162767),(1542,1107986675349708969),(1543,1148538315999994054),(1544,454914145603756037),(1545,307039355692480555021488193540),(1546,959375034069352613),(1547,1153045214564909263),(1548,140752589619407),(1549,6198795139782940852264),(1550,65288783476253002348658728),(1551,9335065929974743072916),(1552,68726255288380),(1553,70730204155725628784558120),(1554,131404995559591),(1555,140204713099502),(1556,11745312913),(1557,990895282383323269),(1558,990895283725607045),(1559,454892702778163205),(1560,59380137852945),(1561,7785255666367503343748),(1562,53332488167441),(1563,6678527591384127406120),(1564,216195324652494865),(1565,30225949706249592599789572),(1566,77078097798414408218697862),(1567,81919790997589),(1568,17114833118),(1569,12349472941),(1570,9076870068535266050214),(1571,756688860038086696),(1572,9076856531342870061190),(1573,463893304023654407),(1574,52232909922324),(1575,68010194880076613185478804),(1576,131407076384942),(1577,1153050159816654993),(1578,1153060606586691772),(1579,11879170156),(1580,414377900465627161),(1581,69825297277007),(1582,9445881512302030028962),(1583,9371761233342493351976),(1584,1153045214430691473),(1585,47833453633555),(1586,9445872506202488479932),(1587,14899675271),(1588,140754603188446),(1589,572025878730129458),(1590,9003002018649834406021),(1591,127005942497449),(1592,120960776315013),(1593,1153060609606975708),(1594,7248584771),(1595,1148545463832297679),(1596,69825498636355),(1597,117108257226888),(1598,1071984270166999255),(1599,5839020054),(1600,262474119257666047147430658054),(1601,1148553160883421350),(1602,117110337642644),(1603,55529833930793),(1604,1031443076219551892),(1605,70126147096801536703266948),(1606,140754468831452),(1607,1148557009979482332),(1608,125906229469332),(1610,1098977826827436180),(1611,140754603065569),(1612,9408947485152908165190),(1613,140754603065551),(1614,70125593703468927250366550),(1615,1062977070777933988),(1616,9335065929974743187604),(1617,9002984002601856114836),(1618,140204712976606),(1619,140204713017564),(1620,4612240016713468903485),(1621,9445746396616224137297),(1623,81917643235378),(1624,139102651064525),(1625,53332622385169),(1626,118757524668551),(1627,118761685901447),(1628,1139534415682830552),(1629,15101255815),(1630,1134976383651840024),(1631,1013431976714764493),(1632,69827377815614),(1633,184665178586120209),(1634,1031445275242569881),(1635,9003002018649833898131),(1636,25390246427772384673071110),(1637,118759605084295),(1638,9003056070092773687460),(1639,1013430876934635727),(1640,17114833109),(1641,16376045589),(1642,140754602827983),(1643,7969930297429825101957),(1644,15089828501747556081668),(1645,7969952820925654245509),(1646,9335097462319832506541),(1647,423386199231766547),(1648,118759605313689),(1649,311992929976338370547801489474),(1650,1062977070777794597),(1651,8228220748206714683528),(1652,563003285440184388),(1653,1108007568822436055),(1654,135254628827351),(1655,140204511707358),(1656,140204713033950),(1657,71637415128356456358346950),(1658,981901280825409620),(1659,954847243642388564),(1660,139654017433777),(1661,121502545084448),(1662,127005942497446),(1663,47834460635158),(1664,1148539965468762310),(1665,887308094182588581),(1666,10847149439983603220486),(1667,127008962560169),(1668,1384487),(1669,3579091732646768861193),(1670,262463237744553761983627837444),(1671,981897982155882520),(1672,140204712927443),(1673,1053966022494265479),(1674,1360025),(1675,113259966496911),(1676,563017029805056045),(1677,959367887042322580),(1678,101165338624145),(1679,73752924623204367514050724),(1680,1139548161054703836),(1681,563000534513369133),(1682,16040902799),(1683,1153059509826420911),(1684,1468229559052197894),(1685,12349513876),(1686,8275532635339373413657462557933634),(1687,16980025497),(1688,68726255484964),(1689,77078245480485820719317014),(1690,572017632124526614),(1691,9445881522748867125436),(1692,5192923331761572794916313897599148),(1693,125908511531156),(1694,15089544747482167164932),(1695,9261364524271848161428),(1696,9408947493956988100806),(1697,122604070322279),(1698,170158797759864816824706172686144343425028),(1699,572025879535558743),(1700,563003285574426644),(1701,101166412406932),(1702,563017029335531597),(1703,1108009218291196114),(1704,19949194593122984313012228),(1705,1031445275242807444),(1706,99517144965268),(1707,10773348927599706152964),(1708,972878686729740435),(1709,92917256216670),(1710,9408965512754148130991),(1711,2007193),(1712,1384614),(1713,5369094183),(1714,1139534415213011140),(1715,1153061707440685263),(1716,140203236147369),(1717,3984951630216428855321),(1718,563005484463202345),(1719,307042378892567893171361120322),(1720,2150185511497016057562679470309412),(1721,69826371084375),(1723,2576128491667288936085707345477676),(1724,140204712927454),(1725,1022438075987951764),(1726,53332622811168),(1727,1108016365720871081),(1728,42041784859019684308727457298548859042),(1729,19948751844240868136501252),(1730,2028404386586195586886435954900998),(1731,32038674249289998237229062),(1732,572017631654699070),(1733,572017632325853246),(1734,1008926177124515936),(1735,262470492037476332790507159556),(1736,1139532215585275928),(1737,17114833131),(1738,60480052158502),(1739,122060287959250),(1740,122060287959187),(1741,454892702778335252),(1742,1071983716921057446),(1743,130306893258900),(1744,16510238873),(1745,1728665),(1746,262472305979671137239970709570),(1747,140753394696365),(1748,17181810861),(1749,118759403757701),(1750,69827176529999),(1751,1098981675319500964),(1752,19949194593124084025966596),(1753,119687567288493311217205314),(1754,990909029164458132),(1755,120960574496901),(1756,3726656680787848798228),(1757,262472305868950137102397882384),(1758,9003074083391570354340),(1759,60478508638253),(1761,130857387729065),(1762,563003285440184340),(1763,60479649480721),(1764,572025878663061566),(1766,118761551495321),(1767,17614238568165740802326436309092384812),(1768,140204713033959),(1769,3210102791484173615123),(1771,454892702644117512),(1773,101165338525829),(1774,101158291316772),(1776,7342691439533838475398),(1777,382835107062530056),(1778,1108007568553951385),(1779,123707407540377),(1780,108308070047764),(1782,123707407409288),(1783,1031445275242807317),(1784,215426352397799688820620312580),(1785,9335065929974877429893),(1786,11342758041),(1787,1108009218291196083),(1789,55531914371117),(1790,135256373395622),(1791,8560257638483614703761),(1792,2150190453584401461496005454520324),(1793,2576128492272046993798198600974340),(1794,238717171281231877),(1795,68726725238869),(1796,210469755910001258964296187908),(1797,9076811512942943682758),(1798,4501446958981254275122),(1799,90713736257586),(1800,2251609940426824538008949281472556),(1801,563006585048571945),(1802,69827377856572),(1803,9683596973184652650833104695131647004783415599110),(1804,1328598175166021636),(1806,572010485164728400),(1807,382843355748802585),(1809,269902968825080357342314709038),(1810,810742502202318997),(1811,563003286044237904),(1812,4612122914325990383641),(1814,32989308690468),(1815,572024229798355023),(1816,4095641094160554164232),(1818,391859898503290888),(1819,454917444138770437),(1820,1010197459362780703868869771330),(1823,123709823836368),(1824,572008835561693263),(1825,130857387729111),(1832,262472305868936625203332784144),(1834,477416199010238508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755311,get4 s2755311 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755311 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x293a2e0c3091525 0x176c30c470d8cd2 0x1b2c5a947f1959e 0x1a1406e820b0d52) (w 0x17445f1854907a2 0x8c41df85110b9a 0x17cc51a88d081bb 0xefe5d58cfe8463)) (q (w 0xcea1e8c44b1a99 0x12e406e45cd863a 0x1d6c08480dc8ba3 0x21a617483428eb7) (w 0x220636485051919 0x28f40a78a310eb5 0x27ca3adc0dd05aa 0x17443ad48d18246))) (q (q (w 0x174644d80dd05d2 0x11fa3adc1cd0b45 0x1b1c1a1489b89fe 0x28c6312859e93e7) (w 0x22b4527c5f31426 0x14646fa80e1039a 0x3122070c0dd0ba2 0x345c02e81e70cce)) (q (w 0x8dc174818505aa 0xc4211bc0dd07ae 0x8da456c6d70e86 0xf6c1eb85490a8e) (w 0x22e211bc5d10912 0x24ba070c23701c2 0x163c0a580590076 0xae445280f3033a)))) (q (q (q (w 0x173c2e58aab0576 0x376a01dc2d501ba 0x20e43e2892f0112 0x18ec19d83090076) (w 0x2a8c47a884f0536 0x198c1748d93116a 0xee07080dd0416 0xd02070c4e50865)) (q (w 0x9ac2cf4237864a 0x4740a843d784ca 0x12c41cc84a082a3 0x694452858f0b12) (w 0x173c2e582b9033a 0x18ec01d888f01ba 0x2ba416c884f0536 0x3743348da305d2))) (q (q (w 0xe6641c803b111e 0xe64179820b0b99 0x3cc0a543db81ba 0x24bc04482bb0867) (w 0xb5416c81db0536 0xbcc01d888f0cd2 0xf6c42780dd0732 0xe66174833a8077)) (q (w 0xec18480dd0416 0x37612386228077 0x82e034812d0281 0x1441edc05703ed) (w 0x101431045cb86fe 0x1546d845cd881e 0x112c460848f0b9f 0x17544da45d18016))))) (q (q (q (q (w 0x18c42fd8af49073 0x1c9c07286731ae6 0x1dac3b986d10e7e 0x213e02a83490b96) (w 0x7e2447c5371af1 0x102424948a5806a 0x22e61218730916b 0x336436e837b0925)) (q (w 0x2bd62ed8622925f 0x12fc5e648c5918a 0x2d4e3b383c906c2 0x2e8e1ad8ba308d5) (w 0x1724113872b0c61 0x1d9c1b08d2c979b 0x3126261863097c7 0x17145b381ed144d))) (q (q (w 0x25ec1bc8b7e83db 0x7cc0d08a2c96ff 0x102c47f4c93944e 0x33fe28f848f195b) (w 0x1de21dfc37b077d 0x443698bcd16fe 0x1e3c2754b7f8896 0x124c2478cd9189a)) (q (w 0x11b423783e70692 0x34a42474d2d8896 0x35d637380749a9b 0xde46b985d50ebd) (w 0x35e64b085f314ea 0x1b74249806907b5 0x171c5e64d9399b2 0x2f1e26f8bc69b83)))) (q (q (q (w 0x3dc07e8409136d 0xb5413d8bba9b97 0x2eee170831d15c6 0x1b2419582e11585) (w 0x2b8a6ecc5731bab 0x1f2c5638ddf8656 0x376601d8dd9101e 0x37ae22285bf0765)) (q (w 0x1c46ec889d0faa 0x1cbc17a8bbb00c6 0x130c26f83590c62 0x11b423784d909b6) (w 0x23040958573055e 0x15b4247859306ee 0x4e45dd4dd98896 0x1b645bf8dd91777))) (q (q (w 0x112c2b68e371746 0x2304096812b055e 0x37e647388b09bb3 0x386e195865711c6) (w 0xcbc09d8b4f1649 0x1adc710c5590cea 0x13642758e1b0d62 0xbf43974e2b8d0a)) (q (w 0x11b41f38e2a9c67 0x1b443a88cd90f1e 0x26dc20584030782 0x4ac096846f06ba) (w 0x112c2478dd91182 0x37e65508df89c57 0x58c2228d13040d 0x258c0c085650d7a)))))) (q (q (q (q (q (w 0x81e01d85370d8e 0x37e271dc8e7115d 0x38ac71d8e3d91fe 0x11bc1ae89b70816) (w 0x4b4095844b091e 0x752715cdd91182 0x39160fa81f904be 0x39140ce80f31725)) (q (w 0x4ac07e86d10e3e 0x4b46ec8e2b0272 0x102c71e4b939182 0x3f45c98e3b136e) (w 0x4ac0968dd91c56 0x2e4e22588c1091e 0x10242a681ed1ca1 0x38d4249813f00e2))) (q (q (w 0x11b46268b7f0256 0x38dc5408b93055e 0x7b6225856d1746 0x22ec6ecc6c7067d) (w 0xb8416a4e2b863a 0x1a4c715889c9c6b 0x1cbc17c8b8305c2 0x12fc263851d0c62)) (q (w 0x3dc5bf86d90a26 0x38dc5d181ed01e6 0xabc225856d1502 0x102439e41ed9726) (w 0x31342758d2d0f12 0x112c236846f07ce 0x4fc66c8b729a5b 0x112c236854d0a2e)))) (q (q (q (w 0x1b7403481409c57 0x241bf4e3d99b2 0x336471e876b0926 0x386a723c3c90e7e) (w 0x147c6fc4e1b8a3e 0x43c531879c9c93 0xb8418e82c70242 0x2d9c455819d054a)) (q (w 0x392c7248e469c97 0x11bc62683e706ba 0x7d2725c44b08da 0x1a42498e4d80ae) (w 0x4e47224e4f825a 0x372c36884930e3e 0x3dc07e844b1c9e 0x394614481889b97))) (q (q (w 0x33646c981f10286 0x147428f83c90e1e 0x3f42258469177e 0x2682729cdcb01ee) (w 0x112c729846b0af6 0xc3a729c81f1b96 0x395e34b868f0ce2 0x3cc6e5819d1741)) (q (w 0x7b65c981ed1c96 0x1604079819d173d 0xd241a782e108de 0x7b622581ed1727) (w 0x137c41887fb1075 0xd7466c8b7f16e6 0x112c236846f09b2 0x4ac41b8829055e))))) (q (q (q (q (w 0x20d42b6863d025a 0x2e8c6698ae70cce 0x199c41a856d06f2 0x23042478ae70c66) (w 0x26f25bfc1ed0896 0x15cc18e8ab118ce 0x11b426c851105c2 0x2dfe0f68b7f0896)) (q (w 0x2e8618f86c91585 0x67455884d91a61 0x20ec2b9831d058e 0xb845bf80f31706) (w 0x14145fe41ed83da 0x138c4f54b7f8d92 0x6c410d872e9747 0x334e0958c3a8437))) (q (q (w 0x123c6e5c34b025a 0x19ac3584e4b87ce 0x19c43484e598d4a 0x7dc10b81d49cb7) (w 0x39767228d570362 0x102c1e487271c89 0x73471a4e5f8b36 0x3986015803503ea)) (q (w 0x2304236846f1c96 0x7b44608bbb0896 0x39961a48c3a9cc7 0x1c3c7284e678256) (w 0x1c3e0fc854d0792 0x82c0f68e611ccd 0x112c236846f07ce 0x1e1421b86189ca3)))) (q (q (q (w 0xd842e185c50ec2 0x1bc038854d152e 0x124c0a0813f0812 0x31341a483e71ca2) (w 0x7b4225846d08de 0x2eee5dd87859cc6 0x364c36e8d571c9d 0x6c47274e518e36)) (q (w 0x8746e087170022 0x19d42cd86b2843b 0x2d4e1de8b529b83 0xc3c121823f03f1) (w 0x355c2e54e618ce2 0x1b3438b837b1c9e 0x39443b987430e92 0x22545bf88a69cd3))) (q (q (w 0x39b632d8b629cd7 0x139c735c31d1cd6 0xabc728821d0792 0x124c20484bf0896) (w 0x3dc079844b18fe 0xc74736421d81fa 0x148c4d08e6a9cdf 0x10241b083bd07d2)) (q (w 0x39443cd87670926 0x112c23582af18fe 0x3f407b80f3043a 0xc741708dd8843b) (w 0x7da6ecc8951152 0x2d1a735c1f51aae 0x39c6311827f16e2 0x13645b984e31735))))))) (q (q (q (q (q (q (w 0x39b45c188a69737 0x4f47304e73863a 0x39cc2ad868f0d2e 0xd8473483e107d2) (w 0x39443b3849301e6 0x2e6c23582af18fe 0x1024728821d0a32 0x3dc5dd8c7f0926)) (q (w 0x112c731878501fa 0x30ea10ec1ed055e 0xac61d478587ce 0x10240158a969737) (w 0x5125ddc4930282 0x11b4715854d0056 0x5f2715c44b08de 0x9bc02e823902c2))) (q (q (w 0x2b8c16a8327137a 0x196c3fc82e116c6 0x2eea137c03b063a 0x11bc1f388c1189a) (w 0x20ca730c44b08da 0x7b610e81ed04de 0xafa10ec8f510a5 0x35ac0d2826f8d1a)) (q (w 0x211c44788529cc7 0x9ec53a4e6990a2 0x26dc739c3410ba6 0x13ac1e083251102) (w 0x211c42886c90696 0x39de01087e29ceb 0x33643c78e751cd1 0xd2c460812b025a)))) (q (q (q (w 0x11bc23683e7091e 0xa741884e758896 0x6944e982bf048e 0x1b643a58e751ad6) (w 0x4b4247834b0256 0x2304725844b1182 0x392e225846d08de 0x102c10388ff10a5)) (q (w 0x21344238e758792 0xf9c26c834b1cc6 0xf9c7258c3b09be 0x4b4095846d08de) (w 0x123c1a588c119b2 0x29d472e4e4b8896 0x15cc5fe4e798ba6 0xd0413d8e791cf7))) (q (q (w 0x1b242828881064a 0x39e642388511cd2 0x39d273ec20710a5 0x21341a584d909be) (w 0x39fe135832e9ceb 0x3a0647f88bf05ee 0x643f14e8391ba 0x13cc0af8e85803a)) (q (w 0x60435e84270a06 0x1b1c29b8963040e 0x207c73a8e8310a6 0x192457649638076) (w 0x1b1c743c663144a 0x7342cd88ff10a6 0x39e44b18e6b1cba 0x3cc07f8139108e))))) (q (q (q (q (w 0x1c7c3a887191c96 0x4ac66c86d10db2 0x123c1a588c1025a 0x1b2411b49638896) (w 0x13aa725c84710a2 0x1d2c36b878d078e 0xa7411f83110e86 0x9ec72589d3057e)) (q (w 0x39e62cd8e449c97 0x39d4429872711fe 0x112c2478847040e 0x2482744c1f509b2) (w 0xd2c47f8b990816 0x22c41bc89209d17 0xb7c3338663116e 0xa6c14e830d1d16))) (q (q (w 0x137c74489d3057e 0x7e40e6825f1c96 0x11bc1f3803503ea 0x258c07e806f08da) (w 0x2304247812d0696 0x2eea4b1c1ed0896 0xd24105884d1cce 0x171c14f86309777)) (q (w 0x5047308b9b0b92 0xd241058cd29c97 0x31341058bbb1c96 0x11b423783e70692) (w 0x38e47344bbb8896 0x1f02669c84d19b2 0x334c0a080710aba 0x144442388510d92)))) (q (q (q (w 0xf9c1a484d9189a 0x334e225846d08de 0xf2471cc27f0b99 0x37ec71e86d90e62) (w 0x274c15f829f053a 0x35ac0d285c30aea 0xd24626820b19a6 0x112c236846f07ce)) (q (w 0x147c73e4cd39776 0x213466c83c91c7b 0x1f042c98dea9c97 0x102403180711c8e) (w 0x392c249814106ee 0x334c731884d108e 0xd241f38bbb0ae6 0x11bc62684d906b2))) (q (q (w 0x258c0f6844b08da 0x334e36c872e9777 0x27f25bfc32516fd 0xd0416f83dd158e) (w 0x140c0b78649084e 0x198c1038a250d7a 0x61428e88530d8e 0x14440c0816102c6)) (q (w 0x140c742416f8076 0x100428f8853040e 0x58c0af816f0792 0x20fc2888cd90302) (w 0x148a0b7c03b109a 0x1d0449787951ca6 0x124c20488390792 0x2dfc428881f02de)))))) (q (q (q (q (q (w 0x3dc079844b0ae6 0x3fc423884d107e 0x19b41e883c882df 0x29a41cc51d0a3e) (w 0x19ec21c84450032 0x15940bc82590bce 0x220419286530d42 0x37ae01d86c90a0a)) (q (w 0x213441f83c116a5 0x11ac26c820696a7 0x124c429812d1cce 0x112c1e484090a3e) (w 0x148a723c84d107e 0x211c5a98e470776 0x37ac42888390f36 0x211c0b788491ca2))) (q (q (w 0x3fc07b883f109a 0x7b42258bbb01e6 0x1c3a0b7c9630a22 0x1c42688471c7a) (w 0x13644b18b79189a 0x11bc01a846d07ce 0x1bc0f6844b01fa 0x1674722470f82de)) (q (w 0x2484394840f0e3e 0x2d4e0fa81f904be 0x17142ce89031155 0x18b414e823f16a6) (w 0x1c3c4e982bf0536 0x12340fa81f9039a 0x31340a083e7006a 0x3f4037846d08de)))) (q (q (q (w 0x258c0b780070002 0x38846c440078896 0x9ec30e416f8d62 0x1b1465383410ba6) (w 0x102c192816f10a6 0x1dcc5b987511a52 0x4ac66c86d112f6 0x2134247834b025a)) (q (w 0x138426d84d91182 0x112c23684e310a2 0x35bc3938e7882df 0x1c3e0fa834b0792) (w 0x214c387840b162d 0x2124329832511c6 0x2de41ae80350aa2 0x138c428816f00de))) (q (q (w 0x11bc26c84db09c2 0x4b4225848f08da 0x15620b7c8c1109a 0x4dc66c83c90806) (w 0xd2c0b780fd109a 0x258e460844b091e 0x258c4edc35b13b5 0x23040b781371602)) (q (w 0xf8461d49638896 0xde45b9846b0aaa 0x1c7c38c89631cba 0x4e466c86d10db2) (w 0x21340b780fd026e 0xd2c460812d0256 0x39120b7c44b091e 0x1c7c4bd84031a16))))) (q (q (q (q (w 0x336436885c316e6 0x4ac1ae8d6b034a 0x123c1a588c1025a 0x11b427084db08de) (w 0x22b22aac44b01fe 0x7e414e823f04be 0xd44e982bf03ea 0x5142a88b2d1b96)) (q (w 0x138427185551736 0x5bc07f846d08de 0x123c095812d0696 0x21420b7c44b1182) (w 0x11ac2bd8b231cae 0x8f40a1865f0a9a 0x364c0348e4f1096 0x1b4c3a18cd9125e))) (q (q (w 0x112c6d9873d0792 0x214c28985170a22 0x38ac07b80fd0a32 0x276c41f816f109a) (w 0x39c442845558896 0x11ac1f083e91882 0x155472883c916e6 0x214c71580fd01ee)) (q (w 0x1444225883f109a 0x5bc28985190a2e 0x22da2aac00703da 0x38ac27188b31882) (w 0x15543be80ff08da 0x1c0b785110a32 0x372a003c1ed0896 0xc94739416f87ce)))) (q (q (q (w 0x26dc41d86c91102 0x11b441483c109be 0x2304096812b091e 0x209c07f846f06ba) (w 0x15560f6844b000e 0xf2420588ff09d5 0x11b41f388370aaa 0x33643c78831091e)) (q (w 0x209c07f846f06ba 0x20a40f688c10896 0x81c41e4555800e 0x11b426c855512c7) (w 0x20c4225882701fe 0xb7a2aac00703da 0xd0431e89331356 0xec32986c90d42))) (q (q (w 0x22fc1358e8a93b7 0xc344b18b0191fe 0xc244ed883b09be 0x274c15f829b053a) (w 0x1554419816f006a 0x13643fc88c1091e 0x3fc236846f07ce 0x20c40f6844b104e)) (q (w 0x31ac696416f800e 0x1b741bf829f0ada 0x1db4249814100a2 0x147c1e4877919b2) (w 0xd74626846d07ce 0x155622580ff08de 0x159421f8d131845 0x198c35d867f1ace)))))))) (q (q (q (q (q (q (q (w 0x20a42aa883d0d8e 0x3fc23684d9106e 0x20c40f6844b104e 0xec0b78511000e) (w 0x1e7c02e82de92c7 0x341441a815f0cce 0xd44e9829b0c5a 0x20a43938cd9004a)) (q (w 0xeac4bf4bbb825a 0x159431a8645087e 0x198c44786bb0ac6 0xf2428f883d0d8e) (w 0x12340c081851776 0x31344b18e611066 0x20a4418816f0a22 0xf9c1ac84d9106e))) (q (q (w 0x209c07f846d08de 0xec0f6844b000e 0xaec10b831082df 0x36243148675065e) (w 0x2c9c65349638d62 0x34a42058963107a 0x1dcc5b987510e96 0x336436886d912f6)) (q (w 0x11bc1f384d906ba 0x138c41d848f09b6 0x4b4095844b08da 0x3fc0b78e2b1182) (w 0x7b44148837104e 0x1d641974963800e 0x102c5ddc26b0792 0x238c41e86b113b2)))) (q (q (q (w 0xafc314829d0612 0x372c329803513a6 0x123c41d89631066 0x38ac26d84e31182) (w 0x11bc26c83e702de 0x20a441b80ff08da 0x112c0f68007104e 0x3945b6837e82df)) (q (w 0xf243bc86dd0eda 0x15447f866d0816 0x1fcc361895c83db 0x1b0e3ef87e90fea) (w 0x33824aec0191ced 0x1eda4b1c4b905ca 0x1b025b6c1e50216 0x1fca611c1851a4a))) (q (q (w 0x15cc3ef87e91baa 0x42c03f87a698d7 0x12e46d5814f02a6 0x2db2670c2ef1742) (w 0x2d8c33382db155a 0x2d8e44b82ef054a 0xc7c475889f10e2 0xbbc670889d0cae)) (q (w 0x17cc4274b6d8ae6 0x123c46086210816 0x2572427c35d0896 0x213c429886d0a52) (w 0x10ac22287c10512 0x32e451c8569001a 0x211c42884b90d92 0xec0b78c6b16da))))) (q (q (q (q (w 0x81e10387f4909f 0xc74558486d8fd2 0x23b24aec2ef022e 0x257442388530972) (w 0x213c26f81ed10da 0x123c460816f0016 0x15cc23683e709b2 0x7b6225846f06ba)) (q (w 0x18c407280111799 0xd740f685c90b8e 0x154237816f0016 0x7b6460844b091e) (w 0x1fb42f889ab0b69 0x17a411c8a130d62 0x1914335867d0d46 0xc7c3fd86c90c7a))) (q (q (w 0x1f6c225848f06ee 0x38c4640484f8076 0x102c54b802b006a 0x213c3f984df11fe) (w 0x1541f384d90016 0x1f7c460844b091e 0x11bc3f482070fd6 0x81e225846d09b2)) (q (w 0xdfc31887710319 0x39aa427c3c10986 0x1d9c318871b0b32 0x2a5c1b080e50986) (w 0x26ae02a83e71876 0x7e43878289086d 0x166c6b9873d0f02 0xf9c4d5803503ea)))) (q (q (q (w 0x123c1bc88c100aa 0x16546b9470f8896 0x2a5c07284c30c62 0xde4387802b1736) (w 0x112c247805507ce 0x1c6c72e470f9182 0xd843ae87670e3a 0xa142f286188e37)) (q (w 0x1dc41bf8d290816 0x391438f87250efe 0xf9c38d803503f2 0xc7c5b1477f80aa) (w 0x1e0671d87fb0cae 0x12e44d5c2e902a5 0x18c43358781108e 0xd84072875d0ade))) (q (q (w 0x1dfc031802b1736 0x1541f384d90e1e 0x1c3e460844b091e 0x1c643bfc76506c1) (w 0x23ac4b1889e8f03 0x258e26c8cbd1cd2 0xd1618f86c90689 0xbbc1a289f31175)) (q (w 0x2c38789629563 0xd4718837e8e1f 0x102c3bc8a970eda 0x112c247805511fe) (w 0x45c73749639182 0x285a5b6cdd916c7 0x285e17488f50332 0xec5b6884710a6)))))) (q (q (q (q (q (w 0xf9c005896316db 0x258e0b7870f09be 0x2a5c20588ff16d9 0x1c3c26f89630056) (w 0xf9c0b7800b040e 0x112c247846d08de 0xa6c466420783da 0x213445186310cb6)) (q (w 0x1c3e2e485c70fde 0x112c0b781ed040e 0xde40e7892083db 0x51e0a3872c840f) (w 0x2a5c37e8003025d 0x136c1f3800b16e6 0x1c6c69e876692c7 0xac452471b86c2))) (q (q (w 0x21c42058c80914b 0x267c0e382551cb2 0x15cc00582e11712 0x1f7c3f9831d0cae) (w 0x138c26d805509b2 0x324c0d0893090e3 0x15b42cd85ff145a 0x1adc0e7832e8bff)) (q (w 0x18c433a85ff144e 0x1d6436e856d01ca 0x1542258b731902 0x13644ae45ff89b6) (w 0x93c72c49318ae6 0xb6419d87bd0c76 0x22f4205884b0cce 0x112c24785ff05d2)))) (q (q (q (w 0x138c428832509b2 0x2c43889310076 0x2304225848f02de 0x1fcc5a887f48bff) (w 0x357c35048718fbe 0x214c33c86c5064a 0x17fc438895d10a2 0x13640b7857306ba)) (q (w 0x1fb22ffc4e307ce 0x2c54b88bd0f7a 0x29cc0fa49318076 0x674498802b16a3) (w 0x1fcc1708b89064e 0xa62193c7df0fd6 0xcec197824f04ba 0x30432b82ff1cb2))) (q (q (w 0x1c6c71d8d890d62 0x1d7445e840b0e9e 0x123c02a8361152e 0x2b340fc40c18016) (w 0x30438dc02b006a 0x306193831d05de 0x212c72c85e90f79 0x123c54b88bd0816)) (q (w 0x1c6c01d88490ca6 0x304428832505d2 0x2572060c00b064e 0x323a193c4d916c6) (w 0x214442988490cf2 0x17fc0608871064e 0x136422588c102de 0x30627184db07ce))))) (q (q (q (q (w 0x1fbc4268d2f1165 0x7b427180c10bff 0x5bc225846d08de 0x7b65398a4e8183) (w 0x16c238dc95d10e1 0x18f416c493183ca 0x9c01881f896c7 0x31ae17287f2979b)) (q (w 0x323e2e485c70c61 0x23fa649cd2f0fe9 0x1fcc27384df1cbe 0x7d402a800b0fde) (w 0xc74736895c9a17 0x342c26c80f31a5b 0x3042e880270062 0x2304225848f055e))) (q (q (w 0x3040798b8302de 0x102c30c4d0b855e 0x1544884d2f8806 0x2c460844b091e) (w 0x9f613e872c9a7b 0x11ac24780330b9d 0x173e005844b1182 0xabc6afc0c102de)) (q (w 0x4047044d0b9a16 0xafa6b5c00b1acf 0x24426c4c19f047e 0x35cc54b4d938016) (w 0x30ea6d5c3790be6 0x284c7224dcb834a 0x8fc12f872d0e42 0x7e40fa8629053a)))) (q (q (q (w 0x68c01582bd057e 0x123c02a8e089bab 0x376608088c10896 0xba42e888191799) (w 0x30442386c90fbe 0x2e5240cc16f1a16 0x1fac4edc9db0ca6 0xaf415d81a50612)) (q (w 0x2e563ed86c9053e 0x1545ca8dd51a79 0x11bc3f788c1091e 0x2e56225846d09b2) (w 0x38263ed86c913b5 0x1b247048e7b0fd5 0x2e54282832501e6 0xc244a74b9582de))) (q (q (w 0x1b2469e829f0576 0x123c02a8b991baa 0x3756225846f1182 0x154704c1011221) (w 0x2c6ec8dd49c43 0x2e5640c816f172a 0xd7415e829f1a79 0x3756225846f034a)) (q (w 0x15c43de85e90b1d 0x6740d18dab112e 0xf9c1ac848f0016 0xba4225846d08de) (w 0x375444a86530fd2 0x2d426d5c03b1132 0x36ac15e829f1736 0x15400582e91baa))))))) (q (q (q (q (q (q (w 0xf9c3f488c1091e 0x2d46225846d08de 0x36ae07c81011a79 0x5bc40c8b9516a2) (w 0x2d4617488e49033 0x2e563ef884701e6 0x342e685816f0182 0x2c0626f830b1601)) (q (w 0x7340fb80631bd9 0xba419d82d504f6 0xc245808dd98fe6 0xf9c247829f0576) (w 0x37b6225846d08de 0x38c62e288ff1165 0x39142cd88ff0621 0x1cb436b87210e86))) (q (q (w 0x7e414e825f1b12 0xac15e82bf03ea 0x230424780550346 0x227271ec44b08de) (w 0xaec0cf8ded1602 0x38f469e829f057a 0x123c236846f07ce 0x2c6b38e310896)) (q (w 0x2304225848f00aa 0x37b605780609603 0x5bc40c8b011a15 0x1c8c45e8e449033) (w 0x2c0637a86f90e7e 0x1cb410387211c89 0x2c040974d0b83ea 0xc42358aef09c2)))) (q (q (q (w 0x2c2e880270066 0x112c24780551732 0x5bc06088c101be 0x22f454b4b019032) (w 0x19d417b86b49c63 0xa7c15d8c131c8f 0x11bc0d1819f1a7a 0x11b42718dd509c2)) (q (w 0x38f469e4c138896 0x2e6460982bd053e 0x123c02a800b1ace 0x5bc58088c10896) (w 0x34b43f948199032 0x99c30e4b0190a2 0x22a230ec27f03ee 0x3682609c895111e))) (q (q (w 0x68c6e54d3d8cc6 0xc426b3c3e70016 0x30ec4018dfb0d1a 0x11bc1f386d30e8e) (w 0x112c247805508da 0xa7431682bf1182 0x137c1884dcb857a 0x97c36b8d0b0e86)) (q (w 0xac0fa81f91b12 0xaf415f829d1b96 0x11bc1f3800b1ace 0x112c247805508da) (w 0x1d8c1b04d679182 0x1d8e1f384eb0f16 0x15ba3c5c7750319 0xd8454b875d06f2))))) (q (q (q (q (w 0xf9c3b1868b0c62 0x227c36488688ec7 0x304c32988e30fea 0x304c6ec889c9827) (w 0x1ea42f2861b04f6 0x213c1b085950eca 0x1d8c26184df0c62 0xf9c26c800b0896)) (q (w 0xaec0d2819f0612 0x359c001829f057a 0x123c02a846d08de 0x3682427c8c10896) (w 0x22dc64786630536 0x112c060884f0fde 0x1cb2427c81902de 0x1792609c28504fe))) (q (q (w 0x137c3bc4d6787d6 0xa0c13e4dcb89ce 0x1fac4098a5e84fb 0x7d2141c03b112a) (w 0x1cb413e825f0dc2 0x38b213ec00b0da6 0xba43ef46e18616 0x1b0a6eacaa105aa)) (q (w 0x9f40f946c39a2a 0x7ca6ecc00b12fa 0x19dc11f86310b32 0x1d1c6ec830d0622) (w 0x38222ccc00b0da6 0x213c06f816f0016 0x2304225848f00aa 0x1d1e06f8d928cef)))) (q (q (q (w 0x2304225848f00aa 0x15de2bb86189b27 0x21b45b685d516b9 0x11ac0e684d90d86) (w 0x9c019803103ea 0x213c40c816f1b26 0x11ba33bc6770896 0xcfa361c46d0f0a)) (q (w 0xfa434b4785864a 0x372c6a2846b109f 0x18a4347486d8da6 0x30ec5cd8e0496db) (w 0x18c4718818c9b27 0x1d3418882fb191e 0xaf43b38765033e 0xc14f83610576))) (q (q (w 0x342c57688b685f7 0xa6c14e81cd04be 0x68c6c482bd03ea 0xbec61d8b9b1b26) (w 0x123c02a800b08d2 0x138426d88c10896 0x123c02a8d6a85f7 0xbec6d5846e9737)) (q (w 0xf842a942fb8896 0x11ac06f81011876 0x15400582fb08da 0x19dc460844b091e) (w 0x2f8a17dc16f1032 0x404002840307c2 0x11b42358b550aa6 0x123c02a82fb09c6)))))) (q (q (q (q (q (w 0x5bc005844b1182 0x23ac64942fb8cee 0x23ac6ea885291d7 0xc40fa81cd1602) (w 0x3cc0b785d1004e 0x138c26c82fb0182 0x357a475c8190cee 0x214a17dc8eb05f6)) (q (w 0x34a46b148eb9706 0x1cc413e87731336 0xa7436e86d91bb2 0xafc1ae8247053e) (w 0x2c2378803057a 0x1546d581a516ce 0x112c0b7848f1182 0x329c429427d85f6))) (q (q (w 0x2d742e9871b1602 0x20640b784d90ba2 0x30407982fb0ae6 0xbbc163481984fa) (w 0x11ac1ae85d09603 0x30417d816f1032 0x173a17dc44b04fa 0x5bc17d85cf89c6)) (q (w 0x30613e80c10cee 0x226213ec8eb1175 0x109c36042fb8a0a 0x19ec58d45d1830a) (w 0x20660288e4c8cef 0x7d2475c0a502f1 0x20642498053009a 0x2f8e6f587ea9033)))) (q (q (q (w 0x2dae3af83eb16d5 0x25a2634cc69113d 0x357e2c78969807e 0x2dae2e684bf16d5) (w 0x36826c4c97d0b3d 0x198c5128d938c92 0x3756364889e9b57 0x2b7e6208adf0fe9)) (q (w 0x38260cc819705ad 0x22ec3f98a171139 0xa0c4544a178076 0x37563628dd48507) (w 0x2b7e2888a1715be 0x7cc311819f14b5 0xb5419d81cd04f6 0x33c43fa82e9064a))) (q (q (w 0x2c6b785f10a22 0x198c6c986c099e3 0x17c467888bb0fe6 0x2c270854b1ade) (w 0x18c0fb4cf18a22 0x52c13d81cd1b27 0xba4192833b05aa 0x38b62888c410fea)) (q (w 0x52c0e68a891b25 0x1fcc17482d51a3a 0x33c423680f31c5a 0x112c56f85170a26) (w 0x2e3a56fc0c102de 0x89c11185c50e9e 0x13ac3af87890b92 0x226400786188e9f))))) (q (q (q (q (w 0x1d3a007c5c30b8a 0x112c236846f07ce 0x2c28c851d0a3e 0x1d3e56f80c102de) (w 0x40428f851d152d 0xbec364800e99e3 0x34743e5400f9132 0xbee17488690d92)) (q (w 0x32e2434cbe30fd1 0xa2417d4be38972 0xfa431182fb84f6 0x3cc28c8cf107c2) (w 0x11ac17d8b6a9973 0x3cc00788691972 0x5bc005844b0e9e 0x2b7c06085190a22))) (q (q (w 0x163c127833a801f 0x11bc15d83590612 0x20c54481f685f7 0xbec079814b00c6) (w 0x18ec15687a7037e 0x199c3de82d90536 0x17413981e70ae2 0xba416a8185039a)) (q (w 0x112c00787f3114e 0xec060851102de 0x201414f86dc801f 0x11bc40182bd06ba) (w 0x37c2041c1a508da 0xd7414f82fb8812 0x112c23782bd0106 0x3762041c1a50016)))) (q (q (q (w 0x18c42ec874f853a 0xf242b68b7b098e 0x24442498409136e 0x3e40808b6706b6) (w 0x20640058083000a 0x13aa434c44b034a 0x11ac5c684bf1b66 0x14369878f10d2)) (q (w 0x2064041810101f2 0x112c00781a516ce 0x3e060816f0016 0x13ae005829f1875) (w 0x73c2918a2d0b45 0x1cfc49081910f22 0x1d9c1b0478f8ef2 0x15bc0e785a290d3))) (q (q (w 0x21a439983610eba 0x1d8c318878f081e 0xaec0cf830b0d16 0x138c2758c8f057a) (w 0x11bc626846d09ce 0x2cfa275c44b0016 0x1d84609478f8d0a 0x13402981f706c2)) (q (w 0x1e3c54b84090926 0x2064005829d0562 0xd843b2818c8563 0x124c20780530b46) (w 0x1a2c3b18a970c62 0x13ac1588c8f0576 0x313423684e709c6 0xac6225800b08de))))))))) (q (q (q (q (q (q (q (q (w 0x2d4a275c3990fdd 0x9ec12f84eb1a16 0x18b414e8309061a 0xaf415f81f503f2) (w 0xac400081a30056 0x11b42378c4d09ce 0x30ea158c44b0016 0x18a4234869507d2)) (q (w 0x112c15a88190566 0x13ae00580f90202 0x206436982fb1b95 0x2c07c81010896) (w 0x13ac2358b3f05f7 0x112c34282b50566 0x198c35d42b58562 0x1aee15b869689d7))) (q (q (w 0xadc1858599136d 0xef4488886d0926 0x1d9c41c83610776 0x3e4080800b000a) (w 0xac422582b5191e 0x18c43388c128b33 0xd843ae87610ade 0x13402981f70b46)) (q (w 0x338c204840f0926 0x112c64781010016 0xadc46e8bc7109e 0xad423485991032) (w 0x30400782b10896 0xfa454b478f82de 0x1e3c28b85130d2e 0x11a42cc8819056e)))) (q (q (q (w 0x323c15881010016 0x5bc060800f056a 0x4bc24945998896 0xf2437c878f8812) (w 0x2c22580050022 0x2a42008c0f90202 0x18c40c881d106f6 0x1cfc3c885230cda)) (q (w 0x112c647800b1b96 0x213e27384bf09c6 0x1bfc396833102b5 0x1a1c31881910ea6) (w 0x7dc2d1861904fe 0x147c249804d00a6 0x213c2048405081e 0xbec0cf82b70022))) (q (q (w 0x166423584bf09ce 0xac407c82b5191e 0x112c00780c102de 0x18c42f1874e82b7) (w 0x124c4db856d16f6 0x4448883c1098e 0x2064041810101f2 0x56c0d2881f16ce)) (q (w 0x3040b7800b0896 0xeec1b0400f801e 0x148c6e084928107 0xba44ab415b825e) (w 0x1e4437a815a8323 0x1dd43928e450e7e 0x35ba0adc1f50016 0x258c2a584930b36))))) (q (q (q (q (w 0x38cc0fa8e4502b6 0xc01a802b0e5e 0x1cf4392875d06c2 0xf9c626800b0eea) (w 0x56e225846d08de 0xd401587231c89 0x39409789110df2 0x102420784930b3a)) (q (w 0x11bc316800b02b6 0x1c6410d412f8896 0x2400088190efe 0x11b423783e7025e) (w 0x2e24423412f8896 0x3754634415b913a 0x144428b851f113a 0x3040b7812e8437))) (q (q (w 0x5bc2ff412f801e 0x39aa097c12f001e 0x124c02680530f02 0x2c62158c0010812) (w 0x3134236800b191e 0x304097844b08de 0x73468a412f82de 0x32f470d85a310e2)) (q (w 0x1024207851f1cd2 0x112c23684d9025e 0x4be00780c102de 0x19e43318a771add) (w 0x324a17dc853056b 0x152c27082fb056a 0x1444005844b08da 0x146465e85130a2e)))) (q (q (q (w 0x3c060816f025e 0xad655187e8825f 0xbee019800b152d 0x334c166819d1031) (w 0x323c45182e501c6 0x3cc00582270fde 0xf063228586859b 0x211c2cccb510fbd)) (q (w 0x3cc5c18b948bff 0x227463588e48df3 0x3cc37c88510fe6 0x1be6097800f02de) (w 0x1444397cc4110a5 0x32f40798b830a32 0x5bc09786f90a32 0xcfa097c00f0182))) (q (q (w 0x17a40e146f985de 0x1dfe2db85b08e9f 0x257a11cc03b0471 0xec3de484f8076) (w 0xc6e01d831a8f7b 0x25fa434c03b1389 0xec511486d8076 0x258e01d898092bf)) (q (w 0x24ca00cc03b0031 0xec56349338076 0x7601d801c92ff 0x2caa010c03b0041) (w 0xec55d49818076 0x283e01d8a0e938b 0x2b2a511c03b1785 0xec6294a2d8076)))))) (q (q (q (q (q (w 0x2a8e01d8c5c9523 0x297a553c03b154d 0xec48b4a5f8076 0x2aee01d8d12922f) (w 0x3602563c03b179d 0xec4ce4acb8076 0x214c652884a8077 0x7a4342812e933b)) (q (w 0x2cae5aa88b295bf 0x85c5b8824315e5 0x1dcc3a28727061e 0x36c4249837f0ed6) (w 0x1c5c0d847458016 0x206408182430dde 0x1a5c33887450012 0x4bc17d83e907a2))) (q (q (w 0x3c003844b1656 0x304289851715be 0x1d16019846903d2 0x6c256fc14b0fe9) (w 0x33a409741b1848a 0x1d160f4844b0e8a 0x15bc31882f90e55 0x2f1c0d887110e2e)) (q (w 0x2d5417d84c7136a 0xcc234812f000e 0x3c15888190012 0x6c622581e90182) (w 0x38c3ae856f0c61 0xbec2638d4506c2 0x1c00580c10896 0x6c401981e9025e)))) (q (q (q (w 0xb36166884c8563 0x6c415887471169 0x3c01982cd0182 0x6c622581e9000e) (w 0x124c029804d1cd5 0x20646ab85cb0563 0x1d1c1bf84928adf 0x1e54389876f0ade)) (q (w 0xfa44d085230f22 0x112c0d883bb077a 0x4bc00780c1000e 0x1d14019846903d2) (w 0x1c5c20482b08363 0xb3437586ef0e7a 0x2c00480010206 0x124c2048c808563))) (q (q (w 0x1e3a166c00b0e8e 0x1c7c392873f0db6 0xc01380311c8a 0xac6158800b059a) (w 0xac442688e71155 0x6c423584bf09ce 0x1c007844b025e 0x28820d8c1e90182)) (q (w 0x1b1c35e833f0c0a 0xd0c13888688563 0xb3636382ef0df2 0xbbc14d865b1321) (w 0x213464788a30d2a 0x148e2e185c90fde 0xbec1f083e91ce1 0x112c2718ce90a46))))) (q (q (q (q (w 0x145c079800f000e 0x4bc0f480c10a26 0x34940c2452383d2 0x214c36386bd0adf) (w 0xb3435e45cb908e 0x172c7378282859b 0xa9432d89e88507 0x17fc1708d2d0fd6)) (q (w 0xf4417d846b09b2 0xa0c28e851f0cda 0x144400780070896 0x164c07981e90182) (w 0x112c38785230362 0x4bc0f4800f000e 0xad444f412f83d2 0x1b1c55141b1908e))) (q (q (w 0xad600c87e28507 0x2bec13d819d1bb9 0x1fac32d831d15c6 0xbee0f482e1064e) (w 0x1f8c19d824d1855 0x57c02e895f0472 0x6140cb827302c2 0x1f7c17482d50302)) (q (w 0x1c46c84d905f6 0x3040978511001e 0x1024671412f83d2 0x28a434b424d8926) (w 0xc9e2ea82fb9566 0x2482291cdfb061d 0x178c2e5c20716ee 0x19c429186970af6)))) (q (q (q (w 0x124c640856d0c62 0x40c00480df01c6 0x36cc1e486ed0e9a 0x144c674835d06b6) (w 0x2c007844b0a2e 0x4bc0f480c1000e 0x1a561038b768bff 0x124c20485cb1901)) (q (w 0x15ec2f188191b62 0x2f1c34986970ce2 0x1c005800f0182 0x11ac1ae881f03d2) (w 0x148a2e5c12f0896 0x2c67146ed8ce2 0x18c40718d508ddf 0x26d42bd85751032))) (q (q (w 0x1a3a37cc00b098e 0x15e42bd874b0dda 0x1d1c08188190de2 0x1bbc204849301be) (w 0x3c00385cb0df2 0x207c2ff81e90182 0x4bc225846b06ba 0x40c07186308b97)) (q (w 0x20e44d086f30aea 0x11ac1ae85cb0cda 0x2c00780c10896 0x236409781e9000e) (w 0x1fa44ae88468b97 0x1bb625f86ee8bff 0x172c2348c21025d 0x112c06f824c8de3))))))) (q (q (q (q (q (q (w 0x139c06084bf0016 0x7a400385cb09c6 0x10142078576849b 0x93408186eb0e7a) (w 0x1a345ae857d0b06 0x30425f800b0de2 0x1c007812f09ce 0x9362e5846903d2)) (q (w 0x15de13382651211 0x1bc633683a303e6 0x124c318856d1901 0x19b400480df01c6) (w 0x38dc2b68e448df3 0x40c00080270062 0x20e439386f30df2 0x2c225824d0a3e))) (q (q (w 0x4bc27380c1097e 0x172c0f48007001e 0xa8434a87308063 0x15fc34385e30c62) (w 0x1a1c57541038ada 0x1a1e36b8b44849b 0x124c072824d0c31 0x1bb42048405081e)) (q (w 0xc423784e70182 0x1c2e584e30896 0x30234ac12f03d2 0x1bb60f480070dde) (w 0x1f7c42982e913e5 0x2a040fb8e4904f6 0x124c4888053009a 0x2c34a86ed0812)))) (q (q (q (w 0xd7427380c1097e 0x17fc225803108de 0x15cc2e584d909c6 0x4bc0f48007001e) (w 0x1a442bd81028bff 0xa8407285230926 0x7ca081c56d0c62 0x39140ea80730512)) (q (w 0x39431885790de2 0x240818c810926 0x1ce00587750cda 0x18c434882f90545) (w 0x1b7440c85790af6 0x1c9c373874d00e6 0x17fc28f866d1072 0x139c018846f06ba))) (q (q (w 0x30422585cb097e 0x7a4003800b001e 0x6745b34031825e 0xba408b831d058e) (w 0x1c01887ef109a 0xc609781e9001e 0x28ba039c6290d21 0x2c8c397832b0d8a)) (q (w 0x21c439782ef197a 0x144428c8cbd04fa 0x285c5c1872e81cb 0x81c0d08d708207) (w 0x1aac33a8a27039e 0x1474640856d0c62 0x124c20480e50206 0x11b407980e301be))))) (q (q (q (q (w 0x2c007844b0012 0x7a40608511000e 0x4bc1ad80310ae6 0x67418f82c681cb) (w 0x1b4c397881905c2 0x2c28c8db3197a 0x2e0c73441038a22 0x38ea13ec103197a)) (q (w 0x6740ad85991706 0x1de436988191502 0x40c13e851d0a3e 0x3041ae835b01ca) (w 0x7a4003800b001e 0x11b40798031025e 0x396225846b0896 0x227445d82b1115d))) (q (q (w 0x32f438d872e8207 0x9f626c85110a32 0x2272150c72f10a1 0x2c1a151c7f319c2) (w 0x2e840ad8ddf0086 0xa8e17082a31706 0x211c3ef8be310a1 0x1c13e85730546)) (q (w 0x7a40608511001e 0x1364018812f0ae6 0xc945fe40e581ca 0xff46cf85ec84fb) (w 0x52a151c1790d4a 0xac617282a510c6 0x1eca17cc0210f4d 0x148e00c8021003a)))) (q (q (q (w 0x2a7a2ccc3f110e9 0x1fbc45b82ef0d8a 0x7a4007884d000e 0x172e01880e51166) (w 0x15cc23680f30561 0x2f8a158c7ef0cae 0x146444c82b109b2 0x1fbc42688b30b96)) (q (w 0x1444097803101ca 0x7a400380c1001e 0x5bc3ee40078896 0x24bc1e4400f800e) (w 0x11ac30080f706b6 0xc62258c1108da 0x2d2434b82430359 0xc445840c18baa))) (q (q (w 0x2a843fa8e3503ba 0xc62898517001e 0x2914072c869067d 0x4be36382a50cc6) (w 0x23dc3ed87f50362 0x103c46f41ad855e 0x18041ad8ce30812 0x38ea0d8c44b08d6)) (q (w 0x338c202840f0bba 0x6c45c9846b06b6 0x8840e941b18896 0xdec36c8cd30e4a) (w 0x18c42b688df0b3e 0x27ac44e42b18ada 0xac42f886bd0d8e 0x18c4608846d01c6)))))) (q (q (q (q (q (w 0x38e2b680070896 0xac619f828d1441 0x40a071c2af01c5 0x131c07189eb05da) (w 0x38e28881b1078a 0x175446c80f305f5 0x6b407188bb05ce 0xc6018800f000e)) (q (w 0x38e5a485d50d75 0x40e3f987df1a92 0x6b66a4886f1c55 0xd6c6d987150181) (w 0x20fc4288ce90363 0x40c0d680ff01fa 0x40e01880070896 0x13ac1a18681122d))) (q (q (w 0x1f6c3f488f70d8e 0x19240cb8956835b 0x198c3638a251546 0x236407f884705ce) (w 0x6b60078007035a 0x40e08180310a22 0xbee4298c590fe9 0xc622580310206)) (q (w 0x20ec674835d0361 0x4d400580070896 0x3cc6aa4103855e 0x40e46c80310206) (w 0x1fe441886c70599 0x2ac436382b08363 0x30fc0d88327113a 0x144400382ef0206)))) (q (q (q (w 0x38c41341038062 0x352a071c0071076 0x1aec06041b181e6 0x38a060c5d51692) (w 0x23dc08180310362 0x23640188135000e 0x1fe4141883081c7 0x338c2028b308207)) (q (w 0x2272141c5d5136a 0x11ac1ad828313fe 0x112c08181350016 0xc40718511000e) (w 0x207c141410381e6 0x2c00382f31076 0x40c46c4283826a 0x38e01880e30506))) (q (q (w 0xd6c6d987150181 0x112c6748d4906ba 0x30600381350016 0x20f417980f313fd) (w 0x30444f88d9000e 0xc601880e31176 0x3061a1828d01c9 0x38e1a48ab7152d)) (q (w 0x18645b88263168d 0xd2454b87ff118a 0x38e071854f0066 0xcc2898517055e) (w 0x229a072c44b19d2 0x3c07980e51922 0x396018844b08da 0x2f9a081cc911129))))) (q (q (q (q (w 0x1b1c06088130cb6 0x3c07982ed0206 0x3cc64888a88183 0x39400780310182) (w 0x26940c540c191b2 0xcec1468293122e 0x19c41f48bd081cb 0x257c349869704ba)) (q (w 0x39400741038612 0x33a408188f70fb6 0x112c00587db0fe6 0x38c67440e5800e) (w 0x39407e80ff10a2 0x38e22585170a26 0x144422581ad05f5 0x30422582fb01c6))) (q (q (w 0x7415a40c18062 0x40a072c02101c7 0x2362081c309178e 0x231454b40c18182) (w 0xcea0d6c0330016 0x40c0d6827b11ee 0x1fe400585170a26 0x1c225846d08d6)) (q (w 0x40c52f88308207 0x1c3fc883d1076 0xc606081350062 0x40e19d89ad122d) (w 0x352a0d6c3210075 0xc4079828385e6 0x65c0c840318182 0xc446c40c18332)))) (q (q (q (w 0x23c61e81848063 0x23e331880911ea 0x6462888c410061 0xa9c158c9170675) (w 0x209407982a78596 0x195c18f88d905da 0xc4225819105f6 0x843cf42b5801e)) (q (w 0x245c1a142cd8032 0xc5e19f83170643 0x4d456f82031be9 0x20f4079832505e6) (w 0x34e2193c8d9000e 0x245c49983130cfa 0xc7c1a2828d0652 0x64419343138cae))) (q (q (w 0x244a018c031056a 0xefc3f641918c66 0xc9e04c8048856b 0x3a194c6290571) (w 0x3332171c2e505c6 0x7417c42e58b72 0x3fc42342f98032 0xca434943458fd2)) (q (w 0x172e3c081ae878b 0x177642480ff0fd5 0x1a9404e809f0bd9 0x197c6ae45ff82f2) (w 0x8e40528d0e8c03 0x5e40ba816102c6 0x1804301831b1b22 0x23a052c7db0cf2)))))))) (q (q (q (q (q (w 0xb8c542460185d6 0x1a56346861a85c7 0x2aec373c08b0f3d 0x58c25c8561029a) (w 0x225a376c18102be 0xb5c0e681dd0b46 0x198c6718409081e 0x139c67146ef90ba)) (q (w 0xc82378c4bf09c6 0x1b1c190c33f062a 0x1c3e05a80d08df3 0xc428884e30541) (w 0x1940a142a185c6 0x1c6e17386f88e2f 0x211c3fe8007104e 0x2a4a150c2e30542))) (q (q (w 0xb9c30c86ef0d1a 0x1bc4202840f097e 0x139c15082af068a 0x138c003883110ba) (w 0x4543db42e38062 0x180449586ef8212 0x138c41882e305d6 0xb8e0188511000e)) (q (w 0x17c405282b51add 0x143f986790d82 0x152c28880f301fe 0x138428b8b730cc6) (w 0xa84018877d097e 0x38ac62087f2800b 0xa84002877d0a22 0x12fc10d875e800b)))) (q (q (q (w 0x2174225846f07ce 0xabc0188005068a 0x20ea002c2e30542 0x304507408f811e) (w 0x23e174808f014b 0x5d404e81610471 0x1e9a10dc31b02f2 0x454052883b0f8a)) (q (w 0x1c174808f0212 0x1628882e3000a 0x198c1738e090e35 0xa860078005011f) (w 0x15ec1228711035d 0x18a401a86910d9a 0x4ac70f82bb057e 0xad600380ff025a))) (q (q (w 0x1c04787f914bd 0x1600282a105c7 0xa8632d81b91b5d 0x7340ee85a31161) (w 0x1bc4204840f05aa 0x20f417388730062 0x1eba018c007000a 0xc7c55687c51332)) (q (w 0x214c1738657054a 0xb9c18b46019176 0x38ac6ea83168de3 0x20f4173860101fe) (w 0x22ec4128873000e 0x180600287f50062 0xc94158c1610561 0xbac41285110302))))) (q (q (q (q (w 0x20f401888bb0c02 0x310a002c005000e 0x310a018c03b0526 0x3824155803b122e) (w 0xb9c007866311ea 0x18ec5254601801e 0x52c02c86e68e57 0xb54156846d01e6)) (q (w 0x23dc22586631b42 0x2362373c135000e 0x1c47b86e70362 0x283c41d41b1826a) (w 0x1b9e09a88f70ff2 0x4d447b80c10061 0x6c427180070dce 0x2e403040318c02))) (q (q (w 0x1ff438d40b983b2 0x3c0188aa1108e 0x20c409788268183 0x4be00386fb0ff2) (w 0x6c601880c105e2 0x6c43fe86f9108d 0x1c06086fb025e 0xab43f140c18062)) (q (w 0xa6c4ee82ba825f 0xb9c01d88f50526 0xee40780071062 0xea0d8c0350d85) (w 0xc406082af068a 0xbcc3778d4a8077 0x20c4060c2f31256 0xc6018803b000e)))) (q (q (w 0xaec15e868b0665 0xec01a87628077 0xee1a582bb057a 0xc630082e30061) (w 0x24f20ecc01d0599 0x8040ff81b9036e 0x260c6b083771716 0x20f42258463091e)) (q (w 0x8141da4201800e 0x80e6b0833b0406 0x11bc247835906ee 0x138c07f88bb064a) (w 0x12ec10082fb10a6 0x112c2448463113e 0x20f400287f505ce 0x100c0070062)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,567511833541009493),(3,5839167529),(5,548888),(6,1153045214430691535),(7,92369177993301),(8,17614197995917986568899581444951810054),(12,119860593524869),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(24,17113473109),(27,846777897163235461),(29,1393940870584360860622125176600074746589495316),(30,120958896783493),(57,68726724984883),(59,972878684850626695),(65,1459221260151595012),(71,17114603689),(82,140204712591513),(88,8412530502476195242009),(92,891808944829300871),(95,999912378652033158),(96,123156644962400),(110,43984559145005),(112,563003284902903825),(113,8043708269822869651508),(114,981897982156111924),(129,999902483718676642),(141,972878686729740421),(143,139102516584601),(151,810746348211044404),(163,32040297616812779986280454),(168,7969952807728494739589),(173,1008896484806754356),(178,1126021967399051411),(183,92364815900697),(191,122055791108238),(197,16778756283),(198,222108194734179),(199,17114833134),(200,1112492474403037332),(201,1071984270167023791),(214,1148521821177716898),(215,10773348923201055662084),(216,2028451434957370807081445693210630),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(233,1324083581899038726),(234,1324114368627269638),(236,981897982156013608),(243,1035923583082487942),(246,101163593424990),(256,8264825961441586241621),(257,7969885260333503152297),(259,144296839210555928168030771995941166981159),(261,391835709247488007),(268,4612122914324513988628),(269,9335043388883439091857),(270,828761299429081140),(271,4685909891720273322016),(274,9445881507354093748439),(276,1806001728584532012),(280,69825901150270),(283,17181941936),(284,102266259734690),(294,37782953708079925550424114),(311,4612176961917619044372),(316,1071983716719779985),(318,1153060608130384020),(321,11342651540),(327,936844941103079560),(336,125906699329705),(337,76473782561665818245431444),(339,73751411801025943029694612),(344,846777896358133915),(346,309511307094165450004266950679),(355,846777897163456660),(360,16510288053),(362,1507494),(366,382835107532316694),(370,9003051565391419875492),(380,1135026966690889852),(384,56631425884201),(385,9076897086833086128283),(386,68727664451629),(393,77380587521248647590518946),(395,1153060605177176226),(397,139100905914530),(400,140749837770914),(403,7231862348606625349765),(404,67623992074276),(408,21341651007),(410,549493036447842323),(418,8264952076524132671509),(419,80273342496835),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(431,1459212463857246212),(432,1459221259950268420),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(457,1035945575865442438),(460,12617908377),(465,69827176046639),(466,118759605215385),(479,463926292795531271),(480,9261364533069216522436),(482,563000534983155748),(484,15053020595190753755202),(486,923326993851793540),(488,563017029469773901),(489,932334193106534532),(491,56631426015279),(492,986377388634980484),(493,319781964573900807),(494,119860593524899),(497,68727664918605),(502,9445872495206566863053),(507,108313439240333),(518,38387453479846891496267846),(520,968383332164452484),(521,125908847091925),(532,1071978770998018193),(537,101165338525717),(559,8523669571),(560,981902380739747986),(575,990910679573102740),(579,9261364524272049627284),(590,122060287959238),(593,15101255887),(610,53332421533776),(629,140754603163870),(657,1035947774888738918),(658,311992929939422362203222278210),(682,21103644618596432220003676026472669209),(686,1153045214564941969),(695,16040902878),(699,69827377356839),(706,9445872510600803426485),(709,1062977070777794724),(712,1071984270166614182),(716,633901773896676371514936492241),(729,1071984270166769830),(736,103915861745684),(741,30225949706237499448532996),(742,6375989296),(743,309514329740850469239978655765),(744,1148555360443547855),(750,8412526029114077519893),(752,68726255394893),(754,13429788191944442740780),(758,130307430383788),(759,138554371571884),(767,626473226745166383066574389393),(772,139654017630414),(773,139654017630382),(774,131407076245678),(775,139654017433774),(782,486432743375577096),(827,9372085538152712339582),(833,1144052860663316666),(835,3910984495093021786156),(836,14496768148),(842,563010432802463792),(849,1153060608667254972),(851,382838957635182617),(855,68726724976693),(861,4612172457768235868181),(862,140754603065566),(863,125355601207437),(865,247613700556306142509884555268),(870,1751936540138848260),(871,1818771),(872,1769950938648330244),(873,1787965337157812228),(874,1153024871049322663),(875,1751958533056086060),(876,1823994134176776196),(877,3318039),(878,1842008532686258180),(879,945855437886095507),(880,68723436593188),(882,3252489),(886,68010268698575905385250856),(888,140754468282530),(889,3350805),(891,2875671),(892,1148541612387016866),(893,101715093651496),(894,3350807),(897,3318043),(898,3350811),(902,123709958054101),(903,792729751416569992),(905,3219749),(906,3252517),(907,144128933447737351),(910,3186983),(912,3252519),(913,3285287),(915,3350823),(916,1769972931565568044),(917,137455396683963),(918,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(925,3350833),(926,14352044320389790793794),(927,14499618272979467206722),(928,14794766178158820032578),(931,108099036849946628),(934,3350845),(935,76473302878739515617616004),(940,3350847),(941,91816603738182),(943,307041169819187842248950251586),(944,3252549),(946,3318085),(948,3187015),(950,3252551),(952,3318087),(954,14942340130748496445506),(955,224307217989731),(956,14610298737421724516418),(957,16913375373),(958,5704802357),(959,9076838541688271585446),(962,17181941944),(963,139103590605013),(965,262474119626695511910847709250),(966,3318109),(969,118761685926023),(971,3318111),(972,125908376821907),(974,80273342496875),(975,756685010740740136),(976,1026900988382969956),(977,954843394345042004),(979,1134987379439861884),(982,118761685901510),(983,1143994578694602878),(984,963850593599782998),(985,1035908187637710950),(986,684627416702812184),(987,1008886589873487968),(989,127008022667411),(990,15503655084),(994,1384583),(1001,119988322751631005075972102),(1004,990910129817288885),(1008,1031448024491663570),(1009,810728206269186100),(1016,1010196855047494392588351938626),(1019,118761685950662),(1021,1139548159779504309),(1023,4612176960270029594628),(1025,486444288650321940),(1026,15053034108739421585474),(1030,9335065928322052685958),(1032,1153060607592603709),(1034,73753035317191154398240964),(1036,391858250309730311),(1038,9003042556542897651821),(1039,68726255427661),(1041,127008023134361),(1045,486444289657053225),(1056,454900949786730537),(1063,9445746394416664862917),(1067,972895730301075622),(1069,2150098844208105591415719610859524),(1071,2150098844208105591415721020260358),(1075,1044962122311188646),(1076,103915996954786),(1077,1044962122311188649),(1078,76171329691790631067287748),(1082,77380587633871626778149068),(1088,16980476129),(1095,17114833121),(1101,1013428677709955220),(1106,37936372719621),(1110,4575269945379467411500),(1116,14905446626656816316453),(1118,463924093772251215),(1119,69827377741886),(1120,51682885672982),(1121,95118830026900),(1123,69825297276990),(1124,8523332619641111781512),(1125,1148541614803321040),(1126,134152566751385),(1127,1148536666665402575),(1128,1031445275444158597),(1129,1013432525396541492),(1130,51682885394454),(1131,77380587534781988810170516),(1132,50583374045204),(1133,1148539965267435730),(1134,69827377725500),(1135,60480052568134),(1136,977380085454241844),(1137,1148557009576755388),(1138,123707407409300),(1140,12950091770787864870978),(1141,990904630581239956),(1142,140202833838296),(1143,119307280056404),(1144,119307280056406),(1145,15503655081),(1146,17114267826),(1147,12415467544),(1148,9076843046387410722982),(1149,14429913266),(1150,127008090284242),(1151,69827377872990),(1152,69826371108947),(1153,15503605926),(1154,101716972601368),(1155,9003024536647971258573),(1156,69827377872958),(1157,9445881522748867313852),(1158,122060287959175),(1159,1139514072368562330),(1162,101167217844377),(1163,102266461036706),(1164,990910679573176468),(1165,636377653753832155586510954692),(1166,626473226744986171454265884704),(1167,139104663273524),(1168,262470492037476332793191841836),(1169,1098981675520925843),(1170,9002970478057333629075),(1171,1153060609606779061),(1172,9003024538847128756372),(1173,12349415559),(1174,16510263465),(1175,1012666085185398941849200246788),(1176,9076843046387410583687),(1177,633901773675207329297907171490),(1178,140202229817554),(1179,3252503),(1180,84122639433780),(1181,1139529467276443796),(1182,70126110225840184721735812),(1183,831924723608170158328480210953),(1184,1745043),(1185,1071984270166769833),(1186,1139511872942653588),(1187,12349464745),(1188,139102516584617),(1189,1108004270018969779),(1190,56631627382820),(1191,17181409433),(1192,123709555400902),(1193,69825498669118),(1194,14161477798),(1195,140200082030758),(1196,46733808001044),(1197,69825901346878),(1199,12685000866),(1200,69825901404230),(1201,1139514621721690274),(1202,1139531666433941652),(1203,14429913251),(1204,98967322140813),(1205,140754468405424),(1206,118761551667348),(1207,118757524668561),(1208,14496768133),(1209,9371954918370892693659),(1210,1144037465017344142),(1211,1044961022799683748),(1212,45633759518740),(1213,1182079707477549035912689670677829907248103428),(1214,2150190453584585897409895756611588),(1215,102266460979345),(1216,981896880765149317),(1218,1148553160883421363),(1219,1013431976714739920),(1220,68726255132717),(1221,572010484829143110),(1222,16980336855),(1223,76473561146694288360972484),(1225,463926291520200745),(1226,486444291267928132),(1227,9224471042172615540923),(1228,139100570427539),(1229,454892702644117542),(1230,9335052399378812420148),(1231,139100570427525),(1232,69827377856604),(1233,17181311037),(1234,1148555905367113890),(1235,53332622442513),(1236,414377898519330836),(1237,14496768136),(1238,1818811),(1239,184665178586136593),(1240,563017029805252677),(1241,1035926878865449012),(1242,68726725271643),(1243,30830486412040401280090116),(1244,120958897053836),(1245,9335065929974743187652),(1246,815243901531111464),(1247,67623992074260),(1248,563009333223923732),(1249,563009333827764284),(1250,7859141737249454276770),(1251,68725651431484),(1252,1148553160882610271),(1253,9261364506677514371220),(1254,1126021967399051474),(1255,140202498285778),(1256,2150158270771006118243477641109550),(1257,382835108740366361),(1258,990895282047819909),(1259,9335097462319832473764),(1260,69825297104947),(1261,77380587539285588705771682),(1263,12348530737),(1264,139102651064468),(1265,137451571470490),(1266,1153061709319946478),(1267,8560320698775009263749),(1269,68727664844892),(1270,238708374114467845),(1271,120958896734355),(1272,68725651243059),(1274,9371909852130196578344),(1275,9224480056518695886995),(1276,139105066983577),(1277,122060287959253),(1278,113260906021007),(1280,1013430876934693072),(1281,990910679572062229),(1282,8560262142083107954821),(1283,59380406312996),(1284,486444288650280980),(1285,60480052420678),(1286,495452589698629654),(1288,2515281262251981731508037960171586),(1289,69827176489054),(1290,1153052908595773584),(1292,1040455223679320279),(1293,1108004270018969747),(1294,118761685827731),(1295,140204511600855),(1296,103915996954748),(1297,8043748802220791185540),(1298,1153061709118619873),(1299,60480052568102),(1301,139654017376430),(1302,846778996876394641),(1304,67627347927078),(1305,633901773896676366565523292332),(1306,67627347927110),(1307,1153045214430691533),(1308,1153060607929024717),(1309,1153045214162247888),(1310,118759605084293),(1311,68727664844860),(1312,68726255288356),(1313,972894630654935133),(1315,127005942497455),(1316,1139548161054613692),(1317,137451571470514),(1318,972891882009985093),(1319,69825901346854),(1320,120958897053844),(1321,1035944471051493460),(1322,9076843046387410083975),(1323,69827377815646),(1324,56826302738939599989284932),(1325,307042076661112988414421516332),(1326,8781690634858913120422),(1327,140202833363097),(1328,140754603122926),(1329,127005942497415),(1330,1143993478645424169),(1331,14899601553),(1332,114361021636743),(1333,9445881522744840306863),(1334,15503655093),(1335,109407715909714),(1336,8560329700476370092167),(1337,1507367),(1338,69826236964912),(1339,1148555360443547759),(1340,14899601575),(1341,14899675311),(1342,17181376687),(1343,990895283188695173),(1344,463926292795170823),(1345,626471412470813050467133530206),(1347,684626311486185496),(1348,1134986279256465449),(1349,954842291477291049),(1350,792725353370058887),(1351,1026899886588960809),(1352,140749837713553),(1354,604186074354943536044875022504),(1355,262473514794756239832709087236),(1356,22542404493329),(1357,9261364533069014925476),(1358,77380587570812985120686244),(1360,2089141),(1362,454896551270432809),(1363,1139534413132218513),(1364,9003002017000365129797),(1365,563005482785480745),(1366,9002857885867424759941),(1367,1747442840008957956),(1369,563009333827960868),(1370,262468981064678267941168398340),(1371,53332018831392),(1372,130307430383781),(1373,123709689569415),(1374,382843355748802580),(1375,563000534983155732),(1376,1153061709319946462),(1377,633901773084911518939671339176),(1378,91820294275113),(1379,76473561164703735578198178),(1380,936845489248239625),(1381,5132053815797784654266255417876642),(1382,12617973809),(1383,15053020599039849799746),(1384,7822234720708013883476),(1385,5132053813379933015035347532415121),(1386,60479918178381),(1387,1130538760897487046),(1388,3173137230899041058820),(1389,137451571470517),(1390,876592),(1392,14429888659),(1393,12617949360),(1394,139100369035433),(1395,2015413),(1396,1761461),(1398,17114218662),(1399,53332421550148),(1400,572010485097603104),(1402,68724846075952),(1403,17181941941),(1404,17114833111),(1405,134153036538020),(1406,633901773896676366566664143020),(1407,1013431976714739793),(1408,846776246755074196),(1409,75319768064036),(1410,127008962699433),(1411,1026918033095172228),(1412,68725651243067),(1413,307041169708493863709275947074),(1414,307041169782294350802996265026),(1415,1139548160517644476),(1416,7969930302377627287687),(1417,9003002018649834406069),(1418,1139529467276443853),(1419,626471412470813050467133407312),(1420,307041169819187842248950194242),(1421,1144034165945630846),(1422,8228184702364379390092),(1423,936845489248239749),(1424,114361021636741),(1426,283753167957860360),(1427,15905701968),(1428,1842042074837803054),(1429,16912310364),(1430,876624),(1431,135252481081510),(1433,135254830145749),(1434,17114521813),(1435,572025878931578965),(1436,68726255534148),(1437,16913301571),(1438,563003285440167968),(1439,16912310332),(1440,69827377799228),(1441,9298185950421410545724),(1443,4612172457768168833068),(1444,563005485268770852),(1445,112711754195077),(1446,66800715545551981398753420),(1447,69825296998447),(1450,8389484636),(1451,572024230267822139),(1452,1139544860438995108),(1453,184668477859241989),(1454,486444287844851717),(1455,12433582936723997425730),(1456,3099395315889445421062),(1457,16845832370),(1458,25389877416323669033009156),(1459,7181475876),(1460,14899929301),(1461,37480611550194928112386096),(1462,68726725247027),(1463,15906668685),(1465,123314344747336099095494722),(1466,56631425687559),(1468,382828510462550021),(1469,59380540940324),(1470,262473817100029646078455365636),(1471,139103523578004),(1472,463924644199129120),(1473,16980025492),(1474,1459212464192790532),(1475,59380540940356),(1476,16980025508),(1478,55531578957860),(1479,11732701255109542625326),(1480,14429864102),(1483,1153060608130326709),(1484,8523702366),(1485,232759024658543926704322306069),(1486,3431436709216217350150),(1487,101167217803412),(1489,563017030409396309),(1490,134702322122836),(1491,9335151479123860553876),(1492,123315045764145496331927584),(1493,56631627014151),(1494,9445872513900345000045),(1495,572024229395554336),(1496,135255433822383),(1497,108312969494662),(1498,1026940575633997924),(1499,454889953395154949),(1500,15503909077),(1501,274854728576339464525261037626),(1502,1067478470777864340),(1503,7181475908),(1504,69826370846779),(1506,563003286044188704),(1508,981902380337037398),(1509,1745077),(1510,26391030702085),(1512,2535571103424878000936832075251758),(1513,8560329700476840444040),(1514,936845489248256133),(1515,53332488609824),(1516,9261373541367982907590),(1517,122408425186410819356295234),(1518,119688342092277903713206338),(1519,1004420928631717972),(1520,1098981675520925859),(1522,563005485268770884),(1524,486444291670548557),(1525,1044953874564259973),(1526,68726725247067),(1527,9076770979996205965510),(1528,1108004270019068111),(1529,1044953874766020741),(1530,972890232742617221),(1531,2576128492272047038839695990079494),(1532,8523395679932774629508),(1533,4686036005155565740065),(1534,9445872501804106219668),(1535,139654017458350),(1536,1026922432013565992),(1537,9002970478057132277924),(1538,1468220762757849127),(1539,1643868844672458756),(1540,7933050320628762165380),(1541,56631426162767),(1542,1107986675349708969),(1543,1148538315999994054),(1544,454914145603756037),(1545,1783483730447704105),(1546,959375034069352613),(1547,1153045214564909263),(1548,140752589619407),(1549,6198795139782940852264),(1550,65288783476253002348658728),(1551,9335065929974743072916),(1553,1148555360443613406),(1554,131404995559591),(1555,140204713099502),(1556,11745312913),(1558,990895283725607045),(1559,454892702778163205),(1560,59380137852945),(1561,7785255666367503343748),(1562,53332488167441),(1563,6678527591384127406120),(1564,216195324652494865),(1568,17114833118),(1570,9076870068535266050214),(1571,756688860038086696),(1572,441403896880578610),(1573,463893304023654407),(1574,52232909922324),(1575,68010194880076613185478804),(1576,131407076384942),(1578,1153060606586691772),(1579,11879170156),(1580,414377900465627161),(1581,69825297277007),(1583,9371761233342493351976),(1584,1153045214430691473),(1585,47833453633555),(1586,9445872506202488479932),(1587,14899675271),(1590,9003002018649834406021),(1591,127005942497449),(1592,120960776315013),(1593,1153060609606975708),(1594,7248584771),(1595,1148545463832297679),(1596,69825498636355),(1597,117108257226888),(1598,1071984270166999255),(1599,5839020054),(1600,262474119257666047147430658054),(1601,1148553160883421350),(1602,117110337642644),(1603,55529833930793),(1604,1031443076219551892),(1605,70126147096801536703266948),(1606,140754468831452),(1607,7181320242),(1608,125906229469332),(1610,1098977826827436180),(1611,140754603065569),(1612,9408947485152908165190),(1613,140754603065551),(1614,70125593703468927250366550),(1615,1062977070777933988),(1616,9335065929974743187604),(1617,9002984002601856114836),(1619,140204713017564),(1620,4612240016713468903485),(1621,9445746396616224137297),(1622,572025878461669447),(1623,81917643235378),(1624,139102651064525),(1625,53332622385169),(1626,118757524668551),(1627,118761685901447),(1629,15101255815),(1631,1013431976714764493),(1632,69827377815614),(1633,184665178586120209),(1634,1031445275242569881),(1635,9003002018649833898131),(1636,25390246427772384673071110),(1637,118759605084295),(1639,1013430876934635727),(1640,17114833109),(1642,140754602827983),(1643,7969930297429825101957),(1644,15089828501747556081668),(1645,7969952820925654245509),(1646,9335097462319832506541),(1647,423386199231766547),(1650,1062977070777794597),(1651,8228220748206714683528),(1653,1108007568822436055),(1654,135254628827351),(1655,140204511707358),(1657,71637415128356456358346950),(1658,981901280825409620),(1659,954847243642388564),(1660,139654017433777),(1661,121502545084448),(1662,127005942497446),(1663,572025877991931983),(1664,1148539965468762310),(1665,887308094182588581),(1666,10847149439983603220486),(1667,127008962560169),(1668,1384487),(1670,262463237744553761983627837444),(1671,981897982155882520),(1672,140204712927443),(1674,1360025),(1675,113259966496911),(1676,563017029805056045),(1677,959367887042322580),(1678,101165338624145),(1679,73752924623204367514050724),(1680,1139548161054703836),(1681,563000534513369133),(1682,16040902799),(1683,1153059509826420911),(1684,1468229559052197894),(1685,12349513876),(1687,7248404551),(1688,68726255484964),(1689,77078245480485820719317014),(1690,572017632124526614),(1691,9445881522748867125436),(1693,125908511531156),(1694,17114218649),(1695,9261364524271848161428),(1696,9408947493956988100806),(1697,122604070322279),(1699,572025879535558743),(1700,563003285574426644),(1701,101166412406932),(1702,98531217857769513719308294),(1703,1108009218291196114),(1705,1031445275242807444),(1708,972878686729740435),(1709,92917256216670),(1711,604186074244249544311061151885),(1712,1384614),(1713,5369094183),(1714,1139534415213011140),(1715,13429788191944442880044),(1716,140203236147369),(1717,3136185196506557620230),(1718,563005484463202345),(1719,307042378892567893171361120322),(1720,2150185511497016057562679470309412),(1721,69826371084375),(1722,15089616805076205092868),(1723,2576128491667288936085707345477676),(1724,21103644623549703571340226257903697968),(1725,1022438075987951764),(1726,53332622811168),(1727,1108016365720871081),(1729,19948751844240868136501252),(1730,2028404386586195586886435954900998),(1731,32038674249289998237229062),(1732,18279035132505849540092631231546671108),(1733,572017632325853246),(1734,1008926177124515936),(1735,262470492037476332790507159556),(1738,60480052158502),(1739,122060287959250),(1740,122060287959187),(1741,454892702778335252),(1742,1071983716921057446),(1743,130306893258900),(1745,1728665),(1746,262472305979671137239970709570),(1747,140753394696365),(1748,17181810861),(1749,140754602959001),(1750,69827176529999),(1753,119687567288493311217205314),(1754,990909029164458132),(1755,120960574496901),(1756,3726656680787848798228),(1757,262472305868950137102397882384),(1758,9003074083391570354340),(1759,60478508638253),(1761,130857387729065),(1762,563003285440184340),(1763,60479649480721),(1764,572025878663061566),(1765,119688268305299409180672066),(1766,118761551495321),(1767,17614238568165740802326436309092384812),(1768,140204713033959),(1769,3210102791484173615123),(1770,141304223744096),(1771,454892702644117512),(1772,17614360175953655691944139750933315588),(1773,101165338525829),(1775,16980025520),(1776,7342691439533838475398),(1777,382835107062530056),(1778,1108007568553951385),(1779,123707407540377),(1780,108308070047764),(1781,1139536614907429012),(1782,891803995416363143),(1783,1031445275242807317),(1785,9335065929974877429893),(1787,1108009218291196083),(1788,12147736678),(1789,55531914371117),(1790,135256373395622),(1791,8560257638483614703761),(1792,2150190453584401461496005454520324),(1793,2576128492272046993798198600974340),(1794,238717171281231877),(1795,68726725238869),(1796,16510288035),(1797,9076811512942943682758),(1798,4501446958981254275122),(1799,90713736257586),(1800,2251609940426824538008949281472556),(1801,563006585048571945),(1802,69827377856572),(1803,9683596973184652650833104695131647004783415599110),(1804,1328598175166021636),(1806,572010485164728400),(1807,382843355748802585),(1808,210471267547021728106296811538),(1809,269902968825080357342314709038),(1810,810742502202318997),(1811,563003286044237904),(1812,4612122914325990383641),(1815,572024229798355023),(1818,1482918),(1820,52232104304681),(1821,138550612820070),(1823,123709823836368),(1824,572008835561693263),(1825,130857387729111),(1826,10847144905045612494854),(1827,69825297096763),(1834,477416199010238508),(1836,626471413061253009550160543838),(1837,68726724984891),(1840,262473514684107295087332081684),(1842,3689691126247949647876),(1850,67795191772887727686946171688317411380),(1855,174829798416442),(1856,1432214508881559613),(1857,1432214508881559644),(1859,140754602959014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755311 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21a416481fb15c5 0x358449681d70c66 0xb9c4128853054a 0x1632166c007107a) (w 0x18cc31f820503f6 0xd7416c833b1152 0xec4bd829b12be 0xb9c412887309be)) (q (w 0xd64247812d0a92 0x316407f846f07ce 0x77445881d70896 0x80416688c11ac2) (w 0x1c41e80050fea 0xc6c19f40058062 0x1445d8dd50077 0x8042a48d6103ae))) (q (q (w 0x2094003883d05ce 0x1f143d740058062 0xbcc6a581150212 0x140188007107a) (w 0xc62fb8620800b 0x8e2100c2a518dd 0x21aa102c31b14a2 0x16ec63782cd8c9a)) (q (w 0x173c4a2883a85c7 0x22c03f879f0552 0x3c0b785190296 0xbc60798007104e) (w 0x3cc17888e51061 0x30da178c007001e 0x52c466808b00fe 0x352441d8657022e)))) (q (q (q (w 0x307217dc007001e 0xbec41884b90236 0x1c413800f05e2 0x14003800f0df6) (w 0x336420183c885e3 0x3f42ac8af11afa 0xbee1a58519026e 0xa9a199c5190b9d)) (q (w 0xccc3f98657063e 0xbec3ed87df120a 0x2304178800701e6 0x112c002898b0a32) (w 0x6742e9857e854f 0x2e245728acb0ada 0x1fcc3f687eb0cae 0xc7415082010fb6))) (q (q (w 0x38ec70b88a685f7 0x8341d843338896 0x1a942f683f119e6 0xccc32b8b8915ca) (w 0xa941508b6305f6 0x12ec1ac8463063a 0xd2c23184890a92 0x23044c5805506ee)) (q (w 0x11bc1f38d490a32 0xa9c23684db09b2 0xbc417380050896 0x21441928202841b) (w 0x12ec17882e7041a 0xddc23184890a92 0x11bc1ac8d491316 0x80e002844b054e))))) (q (q (q (q (w 0x27ac184846914b1 0x32443f585d5147e 0x3cc695420d81e6 0x836336820c854f) (w 0x2b8a17dc2b102e9 0x65418e8161122e 0xbc418e82c702ea 0xcce225846d09b2)) (q (w 0x9ec6bc8c6f0f65 0xa943e28ae30f42 0xc7408781210542 0x19b41e8834905e2) (w 0x11bc2368333000a 0xa9e15382030896 0x257c199c1d71ac1 0xa9c3fe81030ffa))) (q (q (w 0xbc4173851105e2 0xfec14b80a6854f 0xac417d81710676 0xb1c0ca81b3036e) (w 0xc4a053c0f3063a 0x64416841b38d92 0x28840eb8e348323 0x243a0c8c19105a3)) (q (w 0x6dc3db891701d6 0x1f141528ddf063e 0x56e407889d02b6 0x2b8c46c827b16d5) (w 0x2082189c1b310de 0xc4a1fdc1951712 0x6440ad83fb05a2 0xbc410182a7014e)))) (q (q (q (w 0x21443648316814f 0x29c3fe884705a3 0xb9c153820305e2 0x372c74140a785e2) (w 0x83407e86d30ea6 0x1541a580df05da 0x19b4358840b1182 0x37e2258005091e)) (q (w 0x37c07982ed0321 0x63206fc2f1014e 0xbf412686310b2a 0x19b43588e471cb6) (w 0x102c1a48bba841b 0x834225848f0d62 0x1ac41a4840b0eea 0x139c26f846f091e))) (q (q (w 0x112c33688bf11b2 0x356c71d424d800a 0x6440ad83fb0366 0xbc41768203000a) (w 0x37e05380df049a 0x123c3a98e751d05 0x4b466c83d10da6 0x20fc225866d1182)) (q (w 0x64636486f082b7 0x3dc07e815b10a2 0xb420adc7df0ffa 0x211c173815b049a) (w 0x80c05380df0ffa 0xbc2053c2f1000a 0x1c05386fb122a 0x1c37d8d4a81bf)))))) (q (q (q (q (q (w 0x1f8a0adc2f1014e 0x1bec08a81091256 0x56c17880a7000e 0x12e466540a781be) (w 0x56e25c8cb481bf 0x53404586cf0f3d 0x1b720adc4b902b6 0x1aca0d9c0f701fa)) (q (w 0x19cc50942038bf6 0xa9e1bc875f049b 0x199c6838a2b1afd 0xbc60cb8d6085a3) (w 0x112c04a843308dd 0x251c4af431385d6 0x1f6c47b82fb062f 0x112c23780f301fe))) (q (q (w 0x136418980a7000e 0x1bb2189c44b08d6 0x11bc23580f309b2 0x112c189800f1062) (w 0x1428c8511000e 0x10ce4d682388627 0xac2081c95f0205 0xbac6f342b192be)) (q (w 0x30600285190182 0xd2428f851d1631 0x40a2cac0050a32 0x186a081ca7b0fb6) (w 0x18061d185cf8bf6 0xc34185868d1aee 0x40c2aa8e61056a 0x11a41e885190a22)))) (q (q (q (w 0xc4c060866d0692 0x1ffa081c005014e 0x40c46c89a10202 0x14189851f0a3a) (w 0xc4a081c2e7014e 0x3672081c1030b2a 0x29ec63782e31456 0x2a5c1df87ed03ba)) (q (w 0x147c28e86a90022 0x236408083130692 0x304081844b18b2 0x460538511000a) (w 0x17c42f98dc30fd9 0xf841f485dd0c32 0xabc46c801106b6 0x40c62c80050626))) (q (q (w 0x46060844b014e 0x42060c64d05bd 0x112c62c800711ee 0x8e2008c0a70206) (w 0x5840af879f185a 0xb540c2818100ba 0x13641748a7b12be 0x15d454b41038ff2)) (q (w 0x11b415981010c62 0xf4408188dd1342 0x1444053844b0cda 0xc4c1a4851f0a3a) (w 0x1c0088005001e 0x11b4079815a8207 0x3c41881030b2a 0x144428c83130022))))) (q (q (q (q (w 0x4600280070896 0x3e408086d31b95 0xcba081c46f08d6 0x1cfc3ba8751041a) (w 0x9ac33683d109be 0x15447f840b0206 0x40e225877d091e 0x391c07c81011a19)) (q (w 0x40c46e846d1a32 0x123c47f805504d6 0x19b445f877d1182 0x4405380050896) (w 0x65c0c888ae8207 0x31bc40b415b83ba 0x3e4710420d8332 0x2304237848f01fe))) (q (q (w 0x44053844b0efa 0xa9c0ad8d60856b 0x15241f38349000a 0x2ca20adc44b091e) (w 0x440ad42a784ca 0xaf2081c2b50206 0x7b444b415b835e 0x1b2a171c2e705c6)) (q (w 0x251c1a1833b0636 0x100c205862104f6 0xb9c0f68c81041a 0xd2435482e309b6) (w 0x123c02a837707ce 0xad408188c10896 0x2302081c0050022 0x11b462c80111736)))) (q (q (q (w 0x40e05381030896 0x53c51e81090f3d 0x3c25c82e901be 0x11b20a7c0070206) (w 0x90c0d7420d9ad6 0x2b3431042b58576 0x7b464084030816 0x136c41d82e9064a)) (q (w 0x20a400284e309c2 0x23042478055001e 0x112c0a788310022 0x29c10680070206) (w 0x112c247805502de 0x1600881031182 0x22aa007cdeb16fd 0x17140e681dd0b3e))) (q (q (w 0x1c41b82d50b8e 0x1c41b82e7000a 0x28ac2d74005800a 0x162c3bd8048800f) (w 0x9ac12386868023 0x40e2888a76814f 0x2b6a0a7cd250305 0x28d20b7c239134a)) (q (w 0xfc42b4420d8be6 0x16ba171c8750d3a 0x8f430d43138be2 0xefe12e823886b7) (w 0x1f5a1e8c5db17a1 0x140c0104403830e 0x101c6dd444b89e6 0x1222aac6230c36))))))) (q (q (q (q (q (q (w 0x112c07140a18142 0x140407240e389e6 0x34944c2457589e2 0xd455e4595830a) (w 0x1b9e02785a08bbb 0x2482376c27b0c41 0x27f2377c4e709be 0x6040be82970a6a)) (q (w 0x251c4af82b10676 0x11ba37dc2e71ac2 0x2b3c2a945798af2 0x1cbe59789168e37) (w 0xc823a2cd4d0aa5 0x58c0b9432185ce 0x1d4e18a8a4a82e7 0x13ac53081d718a1))) (q (q (w 0x1d7e31d863512ae 0x1d8e1bd83791b1d 0xcea3b7c64d0b69 0xc240bc4781852e) (w 0x1e560358cd88f1f 0x6c655e81b1057d 0x179c1b283c10d39 0x90c45643c18ca6)) (q (w 0x3c2404c2f70f8b 0xdec50646438c86 0x13842364839825a 0x21c619288e290c7) (w 0x19e435c84231581 0x23060c389ae916b 0xa5433e8afd1265 0x23161a0897f0522)))) (q (q (q (w 0x330a46cc97f0681 0x1c8460948e5830e 0x200a473ce4503f2 0x274a408c2bf1022) (w 0x10ec1d94905853e 0x24465258238921f 0x25d2489c2510385 0x22c6ed491584ee)) (q (w 0x251603f814a925b 0x194c2c3874f0b19 0xdb40e0858c8e9f 0xc6c3028dd092bb) (w 0x260e138860c92f7 0x26160b0867d13c5 0x802003c0070b61 0x784488420185da))) (q (q (w 0x16c2488c66705be 0xb4c2c88239122a 0x2a5434c89110556 0xec2169c5710cce) (w 0x1894509491580c6 0x1df414f86c29323 0x26be173833e8d87 0x23ca3c2c2e70f09)) (q (w 0xd944c748f385ce 0x62e0c58238931f 0x277654a82490b11 0x27924f1c43b01a5) (w 0x17a40c549e58c1a 0x143434e418b8d4a 0xf9452d49e98bce 0x27fe034814293e7))))) (q (q (q (q (w 0x15d42b18a3911a5 0x38640ea45759832 0x8e4303819291a7 0x19f42f385e91636) (w 0x209435086a30cf6 0x279645a89e4941f 0x1a7250bc12b12f9 0x9442c745998b32)) (q (w 0x64e30281929443 0x33ba514c5f51c21 0x27c1ff456f8ade 0x179c1b2850d0882) (w 0x28d60cf82b8945f 0x4a24eac11513a9 0x94c0bc817702be 0xcb619689d7037e))) (q (q (w 0x1182522c6671761 0x265c18380ef09aa 0x46467b40ef8556 0x13562568a1888c3) (w 0x27ea50cc5391a01 0x129c6f949fb8956 0x29461f38b9c9497 0x28922c2c65b0b09)) (q (w 0x196c4ae4a258d8e 0x27a632989e892bb 0x26da52cc34d1569 0x21a40b749b78696) (w 0x29de1a48a9682df 0x1d7a542c34b1901 0xce4397475f85ce 0xf462e183d08e5f)))) (q (q (q (w 0x1d8a549c5c31c45 0x171451447638696 0x2a5636286f09453 0x3902103c34b040d) (w 0x194c0c54a97880a 0x2a7e56e8b6a8317 0x2e5a551cb671ae1 0xba405245858b0a)) (q (w 0x62e18d818a814b 0x2ac619585051585 0x2ad633d84f105c5 0x2af631e864905bd) (w 0xedc2d9841b0c1d 0xe2c0ef80610172 0x17e42f989b680c3 0xede123861a8173))) (q (q (w 0x62533ca670865 0x22e2560c43f0872 0x180c21448b98db2 0x58c0c04ac38a8a) (w 0x2b7e0d182bc9597 0xeca195c32b15a5 0x155a569c14300c6 0x278a572c6d31b66)) (q (w 0xddc48a49e3816e 0x2b1e2f68ac6922b 0x158a575c3f702f1 0x333a579c4f10a56) (w 0x193416c4afd8872 0xe2c1a94b198c7e 0xddc06085b09647 0x1a82060c6671316)))))) (q (q (q (q (q (w 0xb7a594c6450c6e 0x6944084b318536 0x2d1614f82bc9023 0x123a5a8c12b027d) (w 0x1dc43ba8d290982 0x2d4e09684908ee3 0x34d45b1c4530171 0x2dc602781d496d7)) (q (w 0x307a169c2d30f79 0x25dc259874f0086 0x2dde2b885b706d2 0x2dfe27a850703b1) (w 0x2e2e08884591275 0x7941c5807b1bd9 0x144428c899c9727 0x2e5600d87a2933b))) (q (q (w 0x2e5e2888c4113e9 0x144428c8c410fe9 0x2e762858c8c9737 0x29fa5d0c97b11c5) (w 0xda44bb874f0086 0x2eee2b8850b0b6e 0x24ca5e1c04308fd 0xc245e3c3410522)) (q (w 0x22dc4398ae4979f 0x144428c84311882 0x155c2ad806f0256 0x2f461058145027e) (w 0x2b3a5f1c0b50635 0xaf436e81f115ba 0x123c317834d08a2 0x2f9e2ac842d136e)))) (q (q (q (w 0x16dc5078be30309 0x1f5c41288a90caa 0x2f9c2888c41110a 0x283e2c980051022) (w 0x1ff448f8ba110a5 0x2b3a507c005141e 0x262c1a684510dba 0x2e642ac842d136e)) (q (w 0x4ac5078be38a32 0x82c0a2813f00de 0x2f4426c859311ca 0x2f46228898a941f) (w 0x1efc0148bcf057d 0x2e8441e843517c6 0x155c2ac804d09b2 0x2e5c5a88145027e))) (q (q (w 0x1fe441688270caa 0x164c0028489141e 0x6c28587a2941f 0x25fa5d0c01f002e) (w 0x1f1c1928341130a 0x265c23983ae979f 0x15c41b485b70cfa 0x19541a088c512fe)) (q (w 0x2e842858bce88e7 0x201c5e748c5800a 0x30661928bc6979f 0x78460ec6491205) (w 0xd0449986a11843 0x204a615c3251267 0x1ff440883251776 0x145e786551856))))) (q (q (q (q (w 0x3062462c187118a 0x20b43df86550a16 0x61c00288c50ff2 0x10c457248c5941e) (w 0x156c28c88b710e6 0x2f8c4424a0f8aae 0x214c40188a895cb 0x164c5728be31776)) (q (w 0x36cc5f34ae5800a 0x2f8c42988730da6 0xc9457285c307d6 0x1bc0958a0f0b26) (w 0x1b141058145027e 0x276473f86b0941f 0xafc15e8e470c52 0x2f8c3b880290eae))) (q (q (w 0x35f42ac804d085a 0x2d440a2813f0aae 0x20dc4138b97107a 0x12243628a0f1052) (w 0x35a507c8c50b26 0x5840b68ae592fe 0x2dc2a9817d0856 0x1f1c4428cf50a32)) (q (w 0x142c5d0850d09f2 0x2e525a8c00509b2 0x1634169836d003e 0x194c2b885b7065a) (w 0x210c0ce81a510f6 0xafc72388e685a7 0x221428c82d3065b 0x1524244887f1086)))) (q (q (q (w 0x2d4409d83250416 0x231436280050b26 0xaf2169ca0f030e 0x694473c8e7053a) (w 0x164c45b8bbb1152 0x1d142288ace972b 0x391c42f47458aa6 0x359c311861d1826)) (q (w 0x1dac3d287450aa2 0x1b4436686dd0da6 0x31e430ec5191732 0xcb40cf81a3034a) (w 0x1a145ca85191732 0xf9c2764b958b26 0x262c31584510afa 0x1434286190172))) (q (q (w 0x13b405c8bd09743 0x2e842e985d71cb2 0x1dac3c487450aa2 0x1a1436886cd0dba) (w 0x1f8c3a2c025000a 0x214c5dd8b931092 0x213441f899d0f82 0x250432a8593172a)) (q (w 0x4ac09d8b5105a6 0xc9410586c5030e 0x1252169c8c5141e 0x221428c849116d6) (w 0x175c6d988d496a3 0x22a40d28803057a 0x2e469a4b6b916e 0x2daa5cac519092a)))))))) (q (q (q (q (q (q (q (w 0x31fc3698b951776 0x114c14f8dd296d7 0x114c5ca4b6b96d6 0x2dac4ce88530922) (w 0xb4c0a0806f16a2 0x164c10586c5064a 0x1872169c8c5000a 0xcb40cf81a3034a)) (q (w 0x1464342812b0276 0x34d40378b62865b 0xcb40a08491092a 0x20cc3a2879e865b) (w 0x20a42c98bbb1726 0x25042858655106e 0x4ac0968005105a 0x61c3df8489172e))) (q (q (w 0xa445c461d864a 0xaf415d85fb05ee 0x34d40288453118e 0x504248849511aa) (w 0x2e5c362883d0c3a 0xb4c4148837104e 0xb4e50788c50912 0xc6c15d81e11661)) (q (w 0x8e230ec6670612 0x1fac16f85e903c2 0x192433e85d31006 0x1f6c3ee86a10d46) (w 0x184472c47458cce 0x11cc3dc48b98ba6 0x343c21584350706 0x136427a85070aa6)))) (q (q (q (w 0x18745cd86550e8a 0x11ce00287e50fb6 0x1d16002850b0fc9 0x39643a1826b0dad) (w 0x1764723831113b2 0x200c15f82bd0ba6 0x1faa462c685034a 0x1fbc3ee88c51776)) (q (w 0x2e6c00287e50caa 0x1fd43ef87db0c3a 0x1f7c23986c50e8a 0x68c72242d385a6) (w 0x1c1c368871d08e7 0x12cc63047098e12 0x26409181788e3b 0x124c20489b68e8b))) (q (q (w 0x283e317829f11aa 0x14d4598c0b70309 0x13c42808cf48a6b 0x21ec2db83c096c7) (w 0x15742958cf51022 0x1c43e3853516c6 0x1b24002882d028a 0x9ec6eb887a96d7)) (q (w 0x20b435183410bce 0x7c00b87a2972b 0x33d45c98b950c3a 0x14d45b1855d0a56) (w 0x8cc14c45358d92 0x36a4401887b13b6 0xc9444083410ba6 0x210c09d85350a0a))))) (q (q (q (q (w 0x14d63648005105a 0x17c42d68397109d 0x16242c685d30c36 0x21ec32985710b6e) (w 0x11140ce81a503e2 0x1bc50787c7057a 0x2dac29a814100e2 0x20b443c820b0d92)) (q (w 0x199c00285931086 0x19542858bc68a6b 0xd7c2c0484f901e 0x200c15e85d70c5a) (w 0x2dc00c4b63834a 0xce422b80d181a2 0x10c01f87bd1aa6 0x161c4bb898f0bd2))) (q (q (w 0x15c41b485b70e9e 0x213c2858b63112a 0x1bc3e58cd90ece 0x19540a2806300e2) (w 0x1430e885d1062 0x25da30ec847101e 0x362427c5710b6e 0x2d8e05b8185082e)) (q (w 0x19542f3836f0b1d 0x164c384818896d7 0x1c26423885d1062 0x2af40ea825d0315) (w 0x1b4444a81cd0e3e 0xa240d181a503ee 0x4ec384850b11ce 0x226429a812b0c3a)))) (q (q (q (w 0x20c4105880f10ba 0x62e16988470b26 0x6740d2884f1129 0x5040378a0f057a) (w 0x211c0c5820b0b26 0x62e16985351062 0x1a8449981971579 0x1b2427e8655064a)) (q (w 0x91411e86228c3b 0x14d430e818a8e13 0x10542b2418b85a6 0x78430385b5083a) (w 0x17a42f382391a1e 0x19f433d88030fd6 0x319459486a10ba6 0x1b2433387dd0fbe))) (q (q (w 0x1fa427e87db0caa 0x62c19280050fca 0x33e4107418b85a6 0x15c40dd89e6841f) (w 0x17c42c882de85a7 0x146406086270d62 0x107c10740c18cce 0x164415e886b033a)) (q (w 0x83e0ee829b0c9a 0x21ac52a808d06a5 0x66432682ad041e 0x1444db420f8cce) (w 0x1b1410782da883f 0xb9c0ee86670de2 0xb9c7048a94841f 0x30442942db8cce)))))) (q (q (q (q (q (w 0x6440ee820f108e 0xb9c70485bb05b6 0x16020c5c18b0cce 0x204030420f8056) (w 0xa7415d40618b76 0x160608887e28a6b 0x1faa30ec11113dd 0xfb4687471f909e)) (q (w 0x13f4579800d0ad2 0x74010835090d7 0xdbe1b9836f07ba 0xd361a5834d091d) (w 0x125469a840b083d 0x146407a80fb0272 0x12cc5bb88d68817 0xd64415889491cf))) (q (q (w 0x174c32384851aa6 0xc942858b9d0d42 0x1e1432a88e71062 0x16b2473c18b01e6) (w 0x4dc5f14933872e 0x27be07a80fb025a 0x1ac42f883a71265 0x191c33584851276)) (q (w 0xc942858b290d42 0x146432a80f30cce 0x2ff2473c18b11ce 0x107421185ad0b6e) (w 0x5e426983fd19ea 0x22040078b2902ea 0x2f3a007c3250a0a 0x20b400289ef1182)))) (q (q (q (w 0xc940078879135e 0x164c00288e70cce 0xfda007c18b01e6 0xc940bc8d9f178e) (w 0xbee17382fa87ef 0x24c41e943fd901e 0x1041d383971b1a 0x191c242893b06c6)) (q (w 0x2eec5de86a50c8a 0x18740ba817902c6 0xc943338655101e 0xc9428583fd0a16) (w 0x62c079800510f2 0x1a92007c00f0d92 0x354c5de83a717b2 0xddc2f884851276))) (q (q (w 0x124424a8d350892 0x1464079859313de 0xc94333850b0caa 0x2640af87a28083) (w 0x13641fec17502f2 0x1f1c0fb86150aa6 0x125469a804b00ae 0x27bc2058b511182)) (q (w 0x10419288f3105a 0x164c002800f0a32 0x62c07d86a901e6 0x10609689fe801f) (w 0xc943fe80f305f5 0x102e00288430a16 0x220435083f71a7d 0xfde28583250d92))))) (q (q (q (q (w 0x2742ff8c210409 0x239e0bc8bbb0f82 0x211c2858325030e 0x210c3fe891f07ee) (w 0x269c4734933800a 0xfdc423899d1266 0x164c192850b0816 0x1ff4421818b01e6)) (q (w 0x3c205c005123e 0xfde07983f6801f 0x142c33d84571399 0x16c40f287ae91cf) (w 0x24ec1cb83a706d6 0x2c3c3228647090a 0x187417d8bbb177a 0xc9428588250caa))) (q (q (w 0x62c00780f30cce 0x124c28b841e872f 0x33441cb441f8922 0x1c42868b94872f) (w 0x14f42a28bcf19ea 0x20b44bd8c410d8a 0x14442880705b6 0x392007c00f072e)) (q (w 0x3c20542db8a0e 0xb6e27a82da801f 0x4121cbc4510921 0x41600586cd0dd6) (w 0x12140f2836b0f69 0x2ef45878647183a 0xc9417d861d1776 0x1f6c0c580f30a16)))) (q (q (q (w 0x1400787e50caa 0x6740d2871e85f7 0x1d1c22984908817 0x25d46f64105820a) (w 0x29f4704803a8a0f 0xbec33386c905d2 0x43408e87b68077 0x1bac47786888dd7)) (q (w 0xec17482d503ca 0x34a01dc2fb000a 0x3cc554471f815e 0x210450182be8e8f) (w 0x142c5fe491f834a 0x198c45a49338232 0xafc14f8b609277 0x13d422b847c933b))) (q (q (w 0xbc0d749af8caa 0x1d1e3a3882a805f 0x2d8c0be89730309 0x16144294973816a) (w 0x35603180d493ff 0x280e32a850b18e5 0x11f2507c3591055 0x38942424a958c8e)) (q (w 0x12cc0064aa98b1e 0x2c5625b8b149653 0x326a5a8ccd1113d 0xd4423e4b778be2) (w 0x4341f683dd003a 0x15a455a8647023a 0x195425a82e311ae 0x3cc13e42e389fa))))))) (q (q (q (q (q (q (w 0x19dc43a427d9022 0x19de25a800c87db 0x16d243ac4fd1651 0xe3e30381e3071e) (w 0x266a2afc4390abd 0x19dc1714607839a 0xc2465742e389fa 0x2ad61ee83548cef)) (q (w 0x234432389e9003a 0x13f41b789bb1716 0x53422c8c3291a3 0x27a625b8db70902) (w 0x289a594c56d1701 0x27a20f5cb7b03d6 0x2aa25c5c1190a16 0x2dc40f94b9586d2))) (q (q (w 0xba453e4b7183f2 0x29d42f981ea94fb 0xfe46d385ec972f 0x2e8632a890b11c6) (w 0x24cc5ddc58505f5 0x1a843358a13106a 0x2e844fa883d0caa 0x2042499c50b0912)) (q (w 0x27fc3a3c6550e8e 0x1a8445485d30c8e 0x142c32a88e30d46 0x284c45049ff9266) (w 0x5240c589b30e8e 0x3154242847d01e6 0x1ac419f8da90bda 0x191c35185d30a32)))) (q (q (q (w 0x161432a86a10cd6 0x52619289ff1266 0x5220c5cda90bd9 0x29bc1d841498a16) (w 0x2c5425b80910892 0x27fe08c84849267 0xd02537c6551a6d 0x2ddc30d4ba198ae)) (q (w 0x174c5bf834104f6 0x195441e890b11c6 0x242e1928a6e91c7 0x29965328c310fad) (w 0x209435185d3178e 0x238c48586550a16 0x2441dc48e3864a 0xbfc197490b896e))) (q (q (w 0x284a537c95b1426 0xf244ad8a4f054e 0x2dde3358bac854f 0x1a84323836913fd) (w 0x205c5e349ff8caa 0x27fc5dd86550f9e 0x1364350866b1426 0x52432a8557134e)) (q (w 0x52619288e30a32 0x27fe32a8a950d41 0x205c0c38bc70f9d 0x1a843358a130fda) (w 0x2b3c3ac8a6e952b 0xbec2858a94975b 0x7254ac5190caa 0x161454a438f871e))))) (q (q (q (q (w 0x52419288e3129e 0x238e5f087fc8293 0x1e7c1d8838503b1 0x36dc0488933135e) (w 0x10ac1b484b70f32 0x24ce2ab855909b2 0x322254ac1ed0fd9 0x8a43aa4bbb896e)) (q (w 0x2f460a48b50979f 0x2dde5098b7714e9 0x1a7432286471729 0x2e5632a8a750ba6) (w 0x225c5ca827b0681 0x52435185e90076 0x1d1c44a8bd1064a 0x280c2e988470c8e))) (q (q (w 0x20c42858b9d0b0a 0xce40aa41498292 0x2ef44fc8b0e8b0b 0x1d1e192850b0232) (w 0x29bc0e987230ea9 0x289c4ad837b04ca 0x2c3a0e9c5f312c2 0x5e45de86bf1396)) (q (w 0x20d417d86bf824a 0x142c192874703a6 0x1224362883d13ea 0x20cc2a481490caa) (w 0x2c84534879e8e47 0x27e622089809397 0x362534cb8d1615 0x1de03b80af0672)))) (q (q (q (w 0x694552899d1081 0x26761178a2c9083 0x33625cac6c51151 0xa445634b9d80de) (w 0x1c7c06c809f013a 0x1d143d7807b015e 0x154c3eb842b0c3a 0x142c4128655186a)) (q (w 0xde446f4ac7864a 0x49419548df8bea 0x237c45882fb0657 0x10b42ac81870fae) (w 0x2f4628587f50caa 0x694532832b10a5 0x1a145858a690bae 0x142c45b8655000a))) (q (q (w 0x7345ad86cc8657 0x2c3c1888abd0e86 0x21042e985d9053a 0x6942b68b7b0c62) (w 0x2f2c17d88531162 0x123c24880550256 0xcac1de84510986 0x1fd41928ac717a2)) (q (w 0x1c8c3a380050d0a 0x15240a486c5069a 0x87e10f85588657 0xc9428586550d7d) (w 0x17cc5418b96877b 0xc941de82fb0fda 0x2e12261c6550a16 0x212c462882b01f6)))))) (q (q (q (q (q (w 0x142c19288b9172e 0x2e6432a800505f6 0x1cf42a9875d077a 0xd3400286851616) (w 0x1d1c19584c31732 0x1b5c3c446bf8e46 0x13b413f82850cea 0x17e42a986210d62)) (q (w 0x1434286bf085a 0x13b61958b990e46 0x142c19289ef1189 0x2e6432a82fb1366) (w 0x284c22884911ae6 0xcac26183bd0ce6 0x2e235fc7230e8e 0x262c24880550256))) (q (q (w 0xf9c0d3857d0c56 0x175c2a9861914d2 0x1afc27683bb0862 0x1a141958b990986) (w 0xd343918747000a 0x2c5c0e78bac8173 0x22842f98a4f1ae6 0xc941de88a905f6)) (q (w 0x2e445186c50a16 0x5243918747069a 0x61205cc6550a92 0x1f5c3a287af015e) (w 0x214c0d28a69186a 0x142c19283bd0c3a 0x1b1443987f5116e 0x146428880050d0a)))) (q (q (q (w 0x1c8c3a385130a2e 0x2e542a481490172 0x15240a480b90a32 0xcae5cc88b68173) (w 0x29ba261c0f31005 0x13b6527895b04ca 0xda46628db70e9d 0x20d45e582fa8d7f)) (q (w 0x284449986731426 0x269c2ab85590f7e 0x2e40028685043e 0x27d441e88371052) (w 0x15240a484890d8a 0x122436289f51afa 0x2a12391c5490292 0x1e26247849100aa))) (q (q (w 0x108408e858517a9 0x1dc1d887af0726 0xda425b87990122 0x242a03bc6c50fae) (w 0x1dc3eb85b706d2 0x1b1445b40778d8a 0x5f40b0897e8b0b 0x2ec03d80d91057)) (q (w 0x1d1430e8b1b0f5e 0x20943eb8325145e 0x284425e88b98d8a 0x1a142c2842d086a) (w 0x10ac26c834d000a 0x231608c847e897b 0x24ce1b4890b896e 0x16dc0ce8b030765))))) (q (q (q (q (w 0x7da4c5c369109e 0x1fb466c81d500de 0x1c943b989331316 0x284c30a877106fe) (w 0x1244135837700aa 0x19cc4a98d73091e 0x2e6410f8a1108a2 0x156426c842b097a)) (q (w 0x14342834d0aae 0x15240a480b90e46 0x10ac21a8076843f 0x4d40058b0b0ab6) (w 0x144c28b80050912 0x1de28c85850d0a 0x30d42ad842b1171 0x21cc28588e71616))) (q (q (w 0x1434286c50fea 0x144c28b85190a22 0x87c28c858500ee 0x1de05c85490292) (w 0x2c6c3d783850851 0xc9447389810c3a 0x146428886c514ca 0x188c30c827b0be2)) (q (w 0x10c42ad84d907d6 0x52403b83df1afa 0x1ef203bc7230a92 0x76210fc2e9133a) (w 0x2c6a25ec4410876 0xa9a391c4410876 0xa9e2f988bd1ae6 0xda425b850b1189)))) (q (q (q (w 0xa9a45cc0b90ee3 0xa9e28c8a130c4e 0x17cc1538431162d 0x2d8c00e48c58a32) (w 0x121410d84570522 0x2a3210dc50b0caa 0x37b40b3816112fe 0x2bc10d817d12ea)) (q (w 0x187451787af00f6 0x142c19287d70e8a 0x122441287f5030e 0xda42a481490d8a) (w 0x293c0e6850682cf 0x86c09282fb106a 0x1d143cf807b015e 0xc943df861d145e))) (q (q (w 0x12243fc87dd030e 0x16c2283c3690a92 0x12141c581e30c82 0x6f409287b5040a) (w 0x213c2db82fb0382 0x1f6c3f6861d0ae2 0xcb20f1c3690caa 0x12c03d821b01e6)) (q (w 0x28bc3a2861d0f66 0xbec40b87cf1096 0x61c195834d06d2 0x23145e5832503c6) (w 0xd3432a8507064a 0x1b1405c81670656 0x1dc45c85490292 0x16dc30541678a16))))))))) (q (q (q (q (q (q (q (q (w 0x3641d984290522 0x1ebc05b807b070a 0x1c8c51787451636 0xc9447387d70c3a) (w 0x14643fa81870a16 0x1b141b481670a22 0x1dc05c85490292 0x123456940779172)) (q (w 0xda46da40b986ee 0x78e2f98d7282cf 0xe92102c6551715 0xee210dc2eb096e) (w 0xda425b80950b7a 0xcb6325898e85d7 0xc6a10dc21b00ed 0x3d436e43a5851e))) (q (q (w 0xbec54a450781f6 0x33443fa8b9b055e 0x86c03b81e911ee 0x1f7c1008a948e47) (w 0x23dc66887f51736 0x1c8c10d807703d2 0x16f41b483b28403 0x18ac245859c8e47)) (q (w 0x1d446b9873e8917 0xcea45cc4ed0be6 0xb9c462c297064a 0x22e44bac7d71267) (w 0x15646be842d086a 0x334403b834d0656 0x24c1d2833a9317 0x10ac4d387cf052e)))) (q (q (q (w 0x262c40b82e70ab2 0xe9610d82fb00ee 0x83e4f681ab041d 0x262e28985171615) (w 0x2b324cec5111881 0xfac31189ed864a 0x14342855b1316 0x262e28c8873116e)) (q (w 0x262c21a88c50fad 0x146403b899d05ce 0xe9603b8949074a 0x160a462c5bd12ed) (w 0x1f5a4c5c0290056 0xb9c19281ed0f02 0xe940c3807719a2 0x31044ba499d8402))) (q (q (w 0x1e024bac5110a32 0x24cc3e749ef85ce 0x1dc17d8975133a 0x8041d281870436) (w 0xed203bc0771292 0x2543cc83691646 0x213c0ca82d3096e 0x741968b148403)) (q (w 0x26bc1da84150726 0x195425b809505d6 0x641aa421b86d2 0x2c640fe82de85a7) (w 0xaf20fec64d0c7e 0xbae14d864f1bde 0x213c10081b905f5 0x8065108aa88373))))) (q (q (q (q (w 0x2f3a196c4d31b19 0x13b40e78675050a 0xe965278a1316ee 0x70a08ec11d1915) (w 0x19545ac4933807e 0x74c288856292eb 0x13f46688833107a 0x267603b88310d92)) (q (w 0xda44d7800d11a1 0x12cc27e86c9133a 0x21024cec0771062 0x81c4238bc105ee) (w 0x35cc2ec85d7023e 0x17cc5cb8961144e 0x2a0444c80051baa 0x22544ce80770292))) (q (q (w 0x1dc403b87e900ee 0x383208fc0770fd2 0x22e433a8bc105fa 0x35cc2ec85d7040e) (w 0x17cc5cb8961144e 0x225446f856d1baa 0x1dc4ce885d1132 0x24fc0fc42078292)) (q (w 0x296c39f82450f06 0x29d431083e5152e 0x5f23b8c5f31ae6 0x2bc5b18185065a) (w 0x28bc3a287b700f6 0x1dc13d83250c3a 0x37543b882890f96 0x1dc44c885d0d0a)))) (q (q (q (w 0x115c4e7432d8ae6 0x142c19681488f07 0x47e4ce811f040e 0x1b2425982e310d5) (w 0x3400e4207823e 0x19ec4ff8c5505c7 0x13f43d78a03063e 0x32ac310432d8966)) (q (w 0xe92420c5f316ee 0x7bc2e18141091a 0x25845138841172e 0x44c093832d0be6) (w 0x19544088cd10aea 0x235c07984fd133a 0x7be08f82070966 0x22a43b8871d151d))) (q (q (w 0x7bc43088a319a2 0x13f44ce80770d0a 0x47c364811f040e 0xee402d83ae83df) (w 0x1f843238a0280b7 0x1a92103c6c909fa 0x742f38b6b1226 0x1fc55d83b1070a)) (q (w 0x19546db8cc50fc6 0x191c2598369135e 0x13f43f084590c96 0x47c10381ee865b) (w 0x19ec17187b2823f 0x49c08989ff18aa 0x2044425831f0ff6 0x20d436488d701e6)))))) (q (q (q (q (q (w 0x225c45084b309fa 0x148a0f7c077023e 0x1b2434e85e7001a 0x12cc1b489af0caa) (w 0x13f40f787e10c8e 0x47e03b811f112e 0x342451341ef8f0a 0x22540f78dd50be6)) (q (w 0xfb20f7c11f00ee 0x158c006851103a6 0x13f40f486551472 0x74e36484b319a2) (w 0x345798a391769 0x13f436484b303a6 0x12520e9c11f03de 0x337a0f7c12d06f6))) (q (q (w 0x1dc5a842e388a6 0x86e2de821a870b 0x74c03b84890fd2 0x122410d43a5823e) (w 0x343a10dc11f03a6 0x26bc325898f15fa 0x12cc1b485bd0fc2 0xe9410d84fd0caa)) (q (w 0x358210dc1d3023e 0x162a1d2c48d0eb6 0x7f62de858703fa 0x2e404980c50f95) (w 0x29d430c842b0e46 0x28341bb81fd0ba6 0x7b41b485bd074a 0x195417383850be6)))) (q (q (q (w 0x74c10d820700ee 0x205c0c840b9823e 0x2e403b8897023e 0x1dc3a387e88173) (w 0x4d41de800e818b 0x3a08fc0b9018a 0x47c06281351292 0x1dc01d400f8172)) (q (w 0x2ae4167403b8172 0xe3c4b140c58d4a 0x99c0ea411f901a 0xd8c08f80c483a7) (w 0x191c327864b08ae 0x19546508c1f0c82 0xb7a062c4b309fa 0x6544ba411f83ca))) (q (q (w 0xec05c8125018a 0x1a6c0a4400f801e 0xda42c3832d0d7e 0x16dc0dc85710caa) (w 0xec157800f0172 0x36341c5890e818b 0x116422b835514aa 0x4946a941d58c82)) (q (w 0x1a6c54c87cb03aa 0x1dc0a488310fd2 0x263c0dc819d032a 0x16dc32a83690b0e) (w 0x213c01d81c10ae2 0x1de062800f0172 0xd5455d838b075d 0x313c3f089af0226))))) (q (q (q (q (w 0x70403b84fd0966 0x161c0dc85e90076 0x213c1b485b7032a 0x195405c800f0ae2) (w 0xee36b8734801f 0x1de29784ad0935 0x226205cc2cd1ad1 0xebc42684ad0162)) (q (w 0x2efc2bf8359034a 0x22342e385c30ae6 0x287c3238076818b 0x104c43f41138cd2) (w 0x22cc59584d909c6 0x16144bd83408293 0x228c08988990292 0x1f446ff87ef018a))) (q (q (w 0xe1c05c88370512 0x10ac56e827b1036 0x2e644688b7165a 0x15fc0d28df91099) (w 0x16ec2db88371146 0x22ac2e385c30172 0x228c0d28b668173 0x44e0458150818b)) (q (w 0x171c2e28a730b3d 0x138c34941518172 0x69417388368373 0x2efc1ac87d9109a) (w 0x228a0eac5c316f6 0x138c43f81d50292 0x5444598b2b09b2 0x22dc57c80b9111a)))) (q (q (q (w 0xddc03b4149911a 0x171450f86470b3a 0x52444c86690b8e 0x2e605c88b7111a) (w 0xb6432785111bc9 0x1aa419581498cd2 0x18e424d415185d2 0xcbc3ac879a83ab)) (q (w 0x88c11383c30a42 0x1724359832b078e 0x2e42a486a90b8a 0x223417088fa83fb) (w 0x26c06d4207854a 0x25fc11c83a10736 0xaac252849f0f3a 0x19a440d864f055a))) (q (q (w 0x79c3078e428137 0x2bc05a809b05be 0x1f444518185016e 0x170c41b88e51006) (w 0x19a4599887f01fe 0x2134354832b0a22 0x81c173809b8fde 0x2e40a881fd1132)) (q (w 0xddc2d2421b911a 0x7340ee84a51156 0x86c47d82d50c9e 0x171433485c70136) (w 0x1aa4103832b0a22 0x7f444c80b902a2 0x25e4236409b911a 0x11fc08e847c82a3))))))) (q (q (q (q (q (q (w 0x7f65148d88823b 0x1caa103c5d50c35 0x13c42b1421b8c6a 0x174c52986188447) (w 0x18e4688869d110a 0x21dc26b842b05f6 0x249c4c681630aca 0x89e473867b09e2)) (q (w 0xc6a166c2230972 0x2732195c0051016 0x19ec19586a10c72 0xcb602681448657) (w 0x263416684f10655 0xcae53c82de859b 0x6c6317829f0361 0xb34195864f1399))) (q (q (w 0x2732166c67b09e2 0x13c433d82cd0c82 0x6640cd8650859b 0xcbe5d882388657) (w 0xb3636485270599 0xe1642180051089 0x13aa1c7c6331bf9 0x143d1439b8a52)) (q (w 0x17b21dcc00f074b 0xef6174896b049e 0x1bc407f8803105d 0x1440588890fce) (w 0xef449383850ba6 0x13c419286a10ca6 0xb34440867b1406 0x20b21e1c6c9079e)))) (q (q (q (w 0x134c37881750986 0xf0c113880710f6 0x174c1c28653077a 0xc944408a030d42) (w 0x19ec2788927059a 0x2202113c6c9079e 0x21f40d28b7b0ba6 0x249c17d8385059b)) (q (w 0xef600784890d92 0xef21e1c00f1085 0x3c416887b0a0a 0x31ca1dec6c90de2) (w 0x1b241de86530a0a 0xd0413d8770877b 0x21fc42a85730d0a 0x21f419286f1105a))) (q (q (w 0xbec00787e5110a 0x19e4364854915ee 0xb3443d43bd877a 0xf0c17d86f1105a) (w 0x3c36483bd15ee 0xb340078806859b 0xb5c31e8a48859b 0x6f419e82990daa)) (q (w 0x2e24152831f0d92 0x1a141fd82e1154e 0x1a145d282e11562 0xe0424d43bd8d92) (w 0x315400683dc8787 0x129c6b284fd064a 0xf1e364880b100e 0x1e4c5118a1d06a1))))) (q (q (q (q (w 0x129c6b28a4b1962 0xfda1e7c22708aa 0x20bc44488110caa 0x1b2427e83cf108a) (w 0x21ec364827c879f 0xf3c41688430a0a 0x89c16683bd078e 0x2a74191893284fb)) (q (w 0xd942f383ff0d46 0x157a191c6c9087e 0xc8c67a83cf8a5a 0x89c28284ad0d92) (w 0x9f416683bd10ee 0x2344296849e87db 0xfde3348455094e 0x8021fdc6c910e9))) (q (q (w 0x1a7463286450c8e 0xfec1b78bc90bce 0x194c1f684fd07ee 0x89c36483bd04fa) (w 0xf1c0c84201859a 0x80610082cd044e 0x64213ec80b0321 0x9f20c8c2e712ce)) (q (w 0x6460c88201000a 0x3cc07f8b831089 0x1b2457b427d800a 0x141419289da859b) (w 0x20bc40588031112 0xb3444085d3108a 0x64400287e704fa 0xf0a0c8c6c90402)))) (q (q (q (w 0x7da100c52d095a 0x2fcc1aa427d92fa 0xe04100890d1b32 0x14b433484ad0872) (w 0xc8e2808322859b 0xef6256852d182d 0x6451183551c15 0xef41ee801d0042)) (q (w 0x19a411386c91472 0x6460c883c3895a 0x2f241e3c6690941 0xd544dd8cf5000a) (w 0x8400c835106a6 0x28e4282800d07ba 0x89c36484b901be 0x88a006c19105d2))) (q (q (w 0x18cc0ea41918a4e 0x12b43328e0a83ab 0x89e31e8ad68447 0xfb628d85f90d6d) (w 0x4fa1fbc4f70f05 0x2df2013c143004e 0x304409f8145009a 0x24604887c087f7)) (q (w 0xf22253c30d1469 0xac52c44c389ba 0x514238846d009a 0x1442d044f1827e) (w 0x13e5d58143009e 0x13f632e81251251 0x14061a983550935 0x1792291c51f1b49)))))) (q (q (q (q (q (w 0x2b52296c7330f56 0x28a430c455f8862 0x1400788788acb 0x65c0cd85b08aeb) (w 0x202c33283870b0b 0x14fc29c80e48b4b 0x211400783848a7f 0xdf43b6872c8b8f)) (q (w 0x2dec53a8d2f047a 0x66c0cb8a5c8b93 0x17b617488568bd3 0xcae22a86550655) (w 0x369234dc4af0acd 0x23a4290469d87d6 0x17a61c385e88d7f 0x15ec23f84d90d2d))) (q (q (w 0x15041ee46d586b2 0xd942f3858e8de3 0x1c76329819b032a 0x3502391c503197d) (w 0x6143308421084e 0x1cae227846c8843 0x1d1e5b9874d0621 0x346a378c53b0de1)) (q (w 0x10e41ee477185e6 0x158c2b384ef09f6 0xf7427d8a368f07 0x1b1c3c185330a52) (w 0x1f6c0cb8d148a53 0x1b1c297869a8f07 0x98c01d828a8d37 0x175418586230c32)))) (q (q (q (w 0x1abc60187fc8077 0x1a3c18484e51242 0x20040ca81990d22 0x19a424d47859036) (w 0x12a465883810de2 0x5c1dc87b108aa 0xcaa378c01b003e 0x1bc41ee867b0cd2)) (q (w 0x5c1dc87b11962 0x1ec2195c01b003e 0x7c00b83b9131a 0x20045fb46f18036) (w 0x1d4427647ab9036 0x17242ec84ed8e52 0x256c1eb86751036 0x1ac4312859d00ae))) (q (q (w 0x218a2e4ca4f0be6 0x1db43b987790366 0x1c741ee840106fa 0x167402b85c91026) (w 0x293c31286270ce6 0xee440d88010d62 0x1e0c00b801f0036 0x35ba0d9c6f10be6)) (q (w 0x8c21a8187156e 0x1c741ee83810852 0x6c00b801f1026 0x1eaa1eec6851002) (w 0x25842af8a2700ae 0x144428a851b07ba 0x182c2f986f10366 0xee43d88233104a))))) (q (q (q (q (w 0x164c00d801f002e 0x2e9c3fe41b38f06 0x6540cc80f301fe 0x167c602859c87bb) (w 0x1ec457c81b28b93 0x5c00f801b0772 0xf7432b87fc8367 0x2f6c35843dd81fe)) (q (w 0xc44362874b104a 0x2044342881b1002 0x176426c8629053a 0x26a45c689d3057e) (w 0x2c43f181a51006 0x1ec42f485f107ba 0x16dc3d085bb0f3e 0x6cc40b83b90b4a))) (q (q (w 0xf7600d8017003e 0xf743ed84b10bd9 0x201c0d98817070e 0x65c1dc87b10656) (w 0x6ce00d801f002e 0x143d1865d1929 0x5c0cc801f0162 0x2e7a195c1950036)) (q (w 0x65419587f905da 0x1ff42b9878301e6 0x16966d9849087bb 0x1d9c3b0880b19b2) (w 0x18ac23f835f0952 0x15fc26c84e506b2 0x206c4008ab30b06 0x6c00f80170f46)))) (q (q (q (w 0x1d8409685a48b07 0x2944254835f1016 0x1a5c36a862709ca 0x160c15b89c3147e) (w 0x3fc07d80f50f46 0x206c40085d507ba 0x7c00b81b31042 0xf763c180f30036)) (q (w 0xf242c1c4dd17d9 0x354c22488bd125e 0x174c2f783df07f2 0xda440587b30b1e) (w 0x1e8c69d884f0cb2 0x8b407f80fb01ea 0x65400d8017003e 0x208440d88010336))) (q (q (w 0x196c64a45a581e6 0x1ff42f6c1950332 0x1e0c1ee88130b4a 0x1a3a1eec1b301e6) (w 0x11c43138359103a 0x66c0ca84e308da 0x1e8c09285ec8b4b 0x6cc410865b0b4a)) (q (w 0xf7400d801f002e 0x268457688248b4b 0xaea2f6c1970332 0x1e12305c6290d16) (w 0x186430d842d04fe 0x137430583051452 0x17bc1ef86af0bda 0x1ecc3cf858f0ba6)))))))) (q (q (q (q (q (q (w 0x213c32c88c506d2 0x20040cd8195045a 0x1f8c1ee81b31042 0x6c00f80170b4a) (w 0x154c60985cc845b 0x16f421687610f3e 0xd42c58a7706c2 0x11b4238844d06b2)) (q (w 0xc2c40d81951352 0x27042ed85d3157e 0x1f8c116880709c6 0x5c1ee88130b4a) (w 0x6cc410801b003e 0x169627189c0845b 0x143d181250655 0x6c00f80170162))) (q (q (w 0x15cc3cf88030ffa 0xf7411685d50f06 0x7c00b81b31042 0x30ba0d9c2f10036) (w 0x183a116c1ab140e 0x8cc2f4838700ee 0x1de31c86330402 0x892100c3870445)) (q (w 0x136441284ad0d8e 0x175451f86970cda 0x2bea111c1b3101e 0xc7411188130cb6) (w 0x65457d4223832a 0x89611183090cb6 0x148452b8077102d 0x20946d6873f0f22)))) (q (q (q (w 0x270434584df143e 0x238c163863501e6 0xabc40d8801032a 0x207c2ea83090912) (w 0x6c00f80170f42 0x89417081b3101e 0x208203bc8070446 0x6cc40780770786)) (q (w 0x1dc27f84fc80ef 0x325203bc1b3101e 0x143d1865d024a 0x1dc40581950332) (w 0x1de00d8017003e 0x1b64228851d16a5 0x3ec07f80f509d2 0x19646de42238f1a))) (q (q (w 0x28fc34888130ba6 0x2094336819b032a 0xee400287a31042 0x65600d801f002e) (w 0x205c0cb81991205 0xe8c57f86208337 0x295c1f185111aee 0xc2c27f819b0be6)) (q (w 0x143d18195061a 0x206c40088250cda 0x1dc3f181b3101e 0x7c00b83b91042) (w 0x12cc29440778036 0x1de03b81b3101e 0x1de03b8005100d 0x174c3bd878f0d21))))) (q (q (q (q (w 0x65c0cc8b90832b 0x7c00b80770f62 0x111471f40178036 0xd541a984a48037) (w 0x25420cbc01700ef 0x12c42504199895e 0x6ce2a184a48337 0xf1a112c4d90d25)) (q (w 0x12c400b835506a6 0x1724315846a8467 0x3f436c42f187d2 0x9d4307432b81ee) (w 0x1f4a1e3c5b10b5a 0xa7c14e8c1300d2 0x6946cd899b03ea 0xfa657487e287bb))) (q (q (w 0xf7407f8bb90f45 0x1ed41a3879d07d2 0xf1c2db87a10466 0xd4c1e986a90cd2) (w 0x1e7c0e68357002e 0xeb406c43dd83ba 0x2a6401184a10756 0x1ed41aa879f034a)) (q (w 0x183c13b8cf90466 0x16dc3d083dd0b6a 0xf4c3548669078e 0xccc1ab801706a6) (w 0xd4c1ee85b50c1e 0xf4c35483570cd2 0x16ec3cf4277802e 0x9dc3f184890162)))) (q (q (q (w 0xd4c35483c70b6e 0x8cc3da866906ae 0x3632119c01707a6 0xf4c1aa82330402) (w 0x80600b83cd07b2 0x1e9c24d851111fd 0xd541a983c3095a 0x1ecc2f98669002e)) (q (w 0x19b44f542338402 0x1de43b685c884ef 0x5c334807687bb 0x2b3c142862080ef) (w 0x1d443ac879f0e52 0xd1c3ce8a6f1ac2 0xbfc50986730be6 0x293c50981cd04ca))) (q (q (w 0x8cc6c680770a22 0x5c1e683d307b2 0x257a100c2010f66 0x90c6e742ff816a) (w 0x11b42fd89d30576 0x231c35b89d90cea 0x3fc03b85110d6a 0x2ba43f183470f3a)) (q (w 0x8cc6c6895307da 0x5c1ec83cd07a6 0xd4c0cd40778402 0x1dc687801706aa) (w 0x5c1e683d307b2 0x2ee43d940778cd2 0x1dc3d1851112b6 0x1de33481970402)))))) (q (q (q (q (w 0x129403b85430f5d 0x198400b835506a6 0x322203bc0770f5e 0x290a0cbc7a308c2) (w 0x200c559819b81e6 0x65c3d085d5034a 0xd541a880050f46 0xf341e980771792)) (q (w 0x1f820cbc01707b2 0xd5400287a309fe 0xf341e980771792 0x226a100c01707b2) (w 0x200c3d180f30966 0x1e842ea83511ada 0x1e9a100c0170402 0x1dc5e482010772))) (q (q (w 0x5c1ec83cd07a6 0x1e9c25b81968403 0x2f2400287a30772 0xf641e683d300ee) (w 0x17544014197802e 0x196407987a10467 0xd541a8847d08fe 0x143d183b90f4e)) (q (w 0xf341e980771792 0x1c6a1f4c01707b2 0x604699851119b2 0x163c2f7822b0c1a) (w 0x19bc331819d0346 0x1ebc15e866b0c4e 0xd5c4d08b6d0d1e 0x2ed41a883470f3a)))) (w 0x2f241dc87a70466 0xf641e683d300ee 0x4e9802e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,712789),(3,76775866388575340004229286),(5,548888),(6,2072801),(7,16980287575),(8,623991905946860888497117528197),(11,163),(12,119860593524869),(13,123709823836305),(14,119860593524871),(16,119860593524883),(17,657604719426961424),(19,17593863946245),(23,10773348923201055662093),(24,56630217932847),(27,846777897163235461),(29,2535563674273116002681582495531024),(30,120958896783493),(32,391835709717291015),(39,3800484196624749502471),(45,1044953874766004359),(48,1144041313442013319),(57,68726724984883),(59,118207298977924),(65,1459221260151595012),(71,17114603689),(72,810732054760554512),(77,876630),(80,7231902889799566033029),(82,17114833049),(83,33551713361930227492012084),(88,8412530502476195242009),(92,8456593494),(95,999912378652033158),(96,8560329672983143260247),(98,125351506649129),(104,65893984233292621925122181),(106,7674638247921714298889),(110,43984559145005),(111,123707407409287),(112,563003284902903825),(113,8302030241950336450612),(114,981897982156111924),(119,619043772641100323060790558907),(129,1148555360442638431),(130,28412966872728175315566596),(137,972894629849669765),(141,972878686729740421),(142,40546159957511018193840255936633307289),(143,135255433822343),(151,810746348211044404),(163,32040297616812779986280454),(164,118209849270367),(167,131407076376730),(168,414377898989232148),(173,722987208043732522256977526788),(178,1126021967399051411),(179,1031445275242340500),(183,1148517422460141730),(185,120960977109132),(191,122055791108238),(197,140753395024076),(198,222108194734179),(199,17114833134),(200,9445872500154771898583),(201,1148545463832322223),(202,9298226487217513013370),(203,5645361285776856752169),(204,123709488152729),(205,972894630654484501),(214,1148521821177716898),(215,10773348923201055662084),(216,247613699965983328697571246086),(217,1148553159339819206),(220,563017030140862524),(225,810742502202318980),(226,1026919682631073957),(227,1026915284316102788),(228,1026919682362613892),(229,1026919682631049348),(233,1324119320187691014),(234,1103503968993730758),(236,981897982156013608),(241,69825901322327),(243,1035923583082487942),(245,4058770141607484596265),(246,101163593424990),(247,463922444504342535),(254,144296839372822632637295344191937674625028),(256,8301692432391032184873),(257,69827176153135),(258,139102516428953),(259,68726859538480),(261,391835709247488007),(262,69827243597894),(263,3726683684792017559557),(268,4612122914324513988628),(269,16443211963),(270,828761299429081140),(271,1040434878888485009),(273,67294743390343628106073905321132367893),(274,121504424476732),(275,138003206561990),(276,1806001728584532012),(278,486444288650149893),(280,69825901150270),(281,563005482315620372),(283,17181941936),(284,102266259734690),(294,69825901346907),(311,4612176961917619044372),(315,69827377799260),(316,1071983716719779985),(318,17614360195764927819169330526232313860),(321,11342651540),(327,936844941103079560),(336,125906699329705),(337,76473782561665818245431444),(339,38387305946432196494065730),(344,828758000290513051),(346,722987208043732520057752944644),(355,846777897163456660),(358,1044958823038181538),(360,1144041314314469545),(361,65894242622850079749456006),(362,1507494),(365,9335047913926496256052),(366,382835107532316694),(369,51682885181459),(370,9003051565391419875492),(373,8449599694786997428260),(376,6612337910546116370023561327919181),(380,1135026966690889852),(381,1139537711398584407),(383,103914721648783),(384,56631425884201),(385,9076897086833086128283),(386,68727664451629),(393,9076843046387410321519),(395,103916198240418),(397,139100905914530),(400,17181253794),(401,9335083949320517877928),(403,7231862348606625349765),(404,67623992074276),(405,14942245541958624911366),(406,144128933514870791),(407,9076838518045550149794),(408,21341651007),(409,1433769),(410,549493036447842323),(418,8264952076524132671509),(419,80273342496835),(422,6308945987),(424,887298196832829572),(425,896305396087570564),(426,950348591616016516),(427,124804368744580),(429,60480387653669),(431,1459212463857246212),(432,1459221259950268420),(439,1031444175731146949),(442,1026937276964839556),(446,1468220762757849094),(447,1468229558850871302),(450,117661972725812),(455,16443179174),(457,1035945575865442438),(459,51683154124822),(460,12617908377),(461,1153061709118447835),(465,69827176046639),(466,954843394345042007),(475,60477233561645),(476,1139490979067232343),(478,140752589611215),(479,102266125434927),(480,9445872504003733717197),(481,16980386007),(482,563000534983155748),(483,76775866388575340004491462),(484,15053020595190753755202),(486,923326993851793540),(487,9445746396616225120463),(488,37782953658532082238308398),(489,932334193106534532),(491,56631426015279),(492,986377388634980484),(493,319781964573900807),(494,2231327530823468069538875275051074),(497,68727664918605),(500,66498889729843668869095465),(502,69825498570814),(507,17114554581),(509,262473817100029646079260827668),(510,66498742345049960996716628),(513,9371594577066535952409),(517,69823325080296518278488088),(518,38387453479846891496267846),(520,968383332164452484),(521,125908847091925),(527,252569087675446006927650267140),(528,140202632470735),(532,1071978770998018193),(537,122057469034658),(549,123709890871443),(559,8523669571),(560,84122639843412),(569,88859811116179601865359365),(575,990910679573102740),(579,9261364524272049627284),(581,495452590235639891),(590,122060287959238),(593,15101255887),(595,562979093835259945),(606,981899629007347752),(609,1010196854899879905402200621122),(610,53332421533776),(618,127008694296791),(628,22290464764632299676658374218915312775243432665108),(629,140754603163870),(630,38387305946430545280221228),(632,262471096758649569834780794900),(640,609133602681357510002217107588),(643,15089733919008555704326),(657,21103644606216729521921505224951431234),(658,311992929939422362203222278210),(662,307042076882518952194490089516),(666,32989308690452),(671,9408843898519966613556),(682,267427088562042154955909234704),(686,1153045214564941969),(687,60479918317645),(690,267426181646271479103239962668),(695,140204511641822),(698,139103254085719),(699,69827377356839),(700,3726688205987186515988),(704,7859123705255805616180),(705,68726725288027),(706,1108013067185733795),(709,1062977070777794724),(712,1071984270166614182),(714,1148553160346550451),(716,77380587633871626778149073),(722,563009333559468052),(729,1071984270166769830),(736,103915861745684),(739,139102583685172),(740,12027772588649064611918),(741,30225949706237499448532996),(742,6375989296),(743,69826236514351),(744,1148555360443547855),(750,3136216737647807332357),(752,68726255394893),(754,13429788191944442740780),(759,138554371571884),(767,626473226745166383066574389393),(768,69827176529967),(771,752156666665238569),(772,139654017630414),(773,563017579627978772),(774,131407076245678),(775,139654017433774),(782,120960574783635),(801,1112504567017406611),(827,103913848479794),(833,1144052860663316666),(835,3910984495093021786156),(836,14496768148),(842,563010432802463792),(845,1148541614467711129),(846,269902968640626434002379194434),(849,1153060608667254972),(851,382838957635182617),(855,68726724976693),(861,4612172457768235868181),(862,140754603065566),(863,262472306053458114634320543810),(865,247613700556247612757293187076),(870,1751936540138848260),(871,1818771),(872,1769950938648330244),(873,1787965337157812228),(874,534854477731978009061391564837),(875,1751958533056086060),(876,1823994134176776196),(877,3318039),(878,1842008532686258180),(879,945855437886095507),(880,68723436593188),(882,3252489),(883,463924642386616327),(885,8265100695865148883040),(886,11879170128),(887,2535563671855448907461402672087084),(889,3350805),(891,2875671),(892,1148541612387016866),(893,15100879010),(894,3350807),(897,3318043),(898,3350811),(900,5369077797),(902,123709958054101),(903,792729751416569992),(905,3219749),(906,3252517),(907,144128933447737351),(911,936828446482432135),(912,3252519),(913,123709958062285),(915,3350823),(916,1769972931565568044),(917,50583239294995),(918,1783483730447679532),(919,9482734436713164488866),(920,1819512527466643500),(921,1842030525603495980),(925,3350833),(926,14352044320389790793794),(927,14499618272979467206722),(928,14794766178158820032578),(930,990909028627521669),(931,20605184110272661390041570891260182572),(934,3350845),(935,626467786025566774630070681732),(937,16778748082),(941,91816603738182),(943,1153061708782944425),(944,3252549),(945,262474421489161483201370275844),(946,3318085),(948,3187015),(950,3252551),(951,9076870067983295602854),(952,117109331009684),(954,14942340130748496445506),(955,224307217989731),(956,14610298737421724516418),(957,16913375373),(958,5704802357),(959,9076838541688271585446),(960,103366442426513),(963,139103590605013),(964,262474119405294048980687765580),(965,262474119626695511910847709250),(969,118761685926023),(970,123615875086315979421130761),(971,3318111),(972,125908376821907),(974,80273342496875),(975,756685010740740136),(976,1026900988382969956),(977,954843394345042004),(979,1134987379439861884),(982,118761685901510),(983,1143994578694602878),(984,963850593599782998),(985,1035908187637710950),(986,684627416702812184),(987,1008886589873487968),(989,127008022667411),(990,15503655084),(994,4575269945379467411493),(1008,1031448024491663570),(1009,810728206269186100),(1016,1010196855047494392588351938626),(1019,118761685950662),(1023,4612176960270029594628),(1025,486444288650321940),(1026,15053034108739421585474),(1028,4575269946479180365861),(1032,77380587498685011130130452),(1034,73753035317191154398240964),(1036,391858250309730311),(1039,68726255427661),(1041,127008023134361),(1045,97317651882126),(1052,495452589698260999),(1063,127008962683044),(1069,2150098844208105591415719610859524),(1071,2150098844208105591415721020260358),(1075,1044962122311188646),(1076,103915996954786),(1078,76171329691790631067287748),(1080,140204713083100),(1088,16980476129),(1095,17114833121),(1101,1013428677709955220),(1106,37936372719621),(1110,4575269945379467411500),(1114,1153061709319946447),(1119,69827377741886),(1120,436871705521209361),(1121,95118830026900),(1124,8523332619641111781512),(1125,1148541614803321040),(1126,134152566751385),(1127,1148536666665402575),(1129,30830043577577798159613956),(1130,51682885394454),(1132,1153024871183433873),(1133,1148539965267435730),(1134,69827377725500),(1135,56631627538511),(1136,977380085454241844),(1138,436871705521192977),(1141,990904630581239956),(1142,140202833838296),(1143,119307280056404),(1144,119307280056406),(1145,1892521),(1146,17114267826),(1147,12415467544),(1148,9076843046387410722982),(1149,14429913266),(1150,127008090284242),(1151,69827377872990),(1152,69826371108947),(1154,382835107800752147),(1155,9003024536647971258573),(1156,69827377872958),(1157,120960574849177),(1158,122060287959175),(1160,9224412471734738190498),(1162,972891881875234825),(1163,102266461036706),(1164,990910679573176468),(1165,636377653753832155586510954692),(1166,626473226744986171454265884704),(1167,66498890031566697129222185),(1168,262470492037476332793191841836),(1169,1098981675520925843),(1170,9002970478057333629075),(1173,12349415559),(1174,12349284485),(1175,1012666085185398941849200246788),(1176,9076843046387410583687),(1178,140202229817554),(1179,3252503),(1180,84122639433780),(1181,140754603188431),(1182,70126110225840184721735812),(1184,1745043),(1185,1071984270166769833),(1186,101165338624135),(1187,12349464745),(1189,1108004270018969779),(1190,56631627382820),(1191,17181409433),(1193,69825498669118),(1194,14161477798),(1195,140200082030758),(1196,46733808001044),(1197,69825901346878),(1198,1044961022799421573),(1199,12685000866),(1200,69825901404230),(1202,1139531666433941652),(1203,14429913251),(1204,98967322140813),(1206,118761551667348),(1207,118757524668561),(1208,14496768133),(1209,76775054650741063498735752),(1211,1044961022799683748),(1214,2150190453584585897409895756611588),(1215,102266460979345),(1216,981896880765149317),(1217,131407076245681),(1218,16980082875),(1219,1013431976714739920),(1220,68726255132717),(1221,59380405968901),(1222,16980336855),(1223,9335151507164830122189),(1224,69825901387870),(1225,463926291520200745),(1226,486444291267928132),(1227,9224471042172615540923),(1228,139100570427539),(1229,454892702644117542),(1231,139100570427525),(1232,69827377856604),(1233,17181311037),(1234,1148555905367113890),(1235,53332622442513),(1236,414377898519330836),(1237,14496768136),(1238,1818811),(1239,1139531116745236676),(1240,563017029805252677),(1241,1035926878865449012),(1242,68726725271643),(1243,3763487110841554223108),(1244,120958897053836),(1246,815243901531111464),(1247,67623992074260),(1248,563009333223923732),(1249,563009333827764284),(1250,7859141737249454276770),(1251,68725651431484),(1252,1148553160882610271),(1253,7674638260566366494760),(1254,1126021967399051474),(1256,2150158270771006118243477641109550),(1257,382835108740366361),(1258,990895282383364229),(1259,9335097462319832473764),(1262,604186074354943536044875063464),(1263,12348530737),(1264,139102651064468),(1265,113809185407112),(1266,9445881522749001482414),(1267,8560320698775009263749),(1268,9003002016997143945364),(1269,68727664844892),(1270,16980049969),(1271,12617851025),(1272,68725651243059),(1273,307042076661112990063823175724),(1274,9371909852130196578344),(1275,9224480056518695886995),(1276,981899629544218757),(1277,122060220833945),(1278,113260906021007),(1280,1013430876934693072),(1282,8560262142083107954821),(1284,486444288650280980),(1285,60480052420678),(1286,495452589698629654),(1287,887268506998317097),(1289,69827176489054),(1290,1153052908595773584),(1291,144296839149656700434263349706304727998468),(1292,140202431144134),(1293,1108004270018969747),(1294,118761685827731),(1297,8043748802220791185540),(1298,140204511772897),(1299,60480052568102),(1300,33551491928950896100589612),(1301,139654017376430),(1302,846778996876394641),(1303,139103590523025),(1304,67627347927078),(1305,633901773896676366565523292332),(1309,1153045214162247888),(1310,118759605084293),(1311,68727664844860),(1312,68726255288356),(1314,15503605935),(1315,127005942497455),(1318,972891882009985093),(1319,69825901346854),(1321,1035944471051493460),(1322,9076843046387410083975),(1323,69827377815646),(1324,32039670540121858879045636),(1325,307042076661112988414421516332),(1327,140202833363097),(1328,140754603122926),(1329,127005942497415),(1331,122057334734993),(1333,9445881522744840306863),(1334,15503655093),(1336,8560329700476370092167),(1337,1507367),(1338,69826236964912),(1339,32040223973969267557703684),(1341,14899675311),(1342,17181302937),(1343,990895283188695173),(1344,463926292795170823),(1346,32040297760945562395926534),(1347,684626311486185496),(1348,1134986279256465449),(1349,954842291477291049),(1352,140749837713553),(1353,32946955232168386186657838),(1355,69824827498575),(1356,22542404493329),(1357,9261364533069014925476),(1359,4575224928077240352816),(1360,2089141),(1361,250093509938992624270833991716),(1362,454896551270432809),(1364,332154806985943009991273135773549839351976),(1365,563005482785480745),(1366,9002857885867424759941),(1367,1747442840008957956),(1369,563009333827960868),(1370,65894242622850078675615876),(1371,53332018831392),(1373,123709689569415),(1374,2056358),(1375,563000534983155732),(1376,123709689569413),(1377,1148544912465641617),(1378,91820294275113),(1380,936845489248239625),(1381,1818843),(1382,12617973809),(1383,15053020599039849799746),(1384,7822234720708013883476),(1388,3173137230899041058820),(1389,137451571470517),(1390,876592),(1391,238718270792957957),(1392,14429888659),(1393,12617949360),(1394,7674683293264038183052),(1395,2015413),(1396,1761461),(1397,8117454704924431646864),(1398,17114218662),(1399,53332421550148),(1400,572010485097603104),(1402,68724846075952),(1404,17114833111),(1406,123709823844559),(1408,846776246755074196),(1410,127008962699433),(1411,1026918033095172228),(1412,68725651243067),(1413,307041169708493863709275947074),(1414,307041169782294350802996265026),(1416,7969930302377627287687),(1417,9003002018649834406069),(1419,626471412470813050467133407312),(1420,1859768),(1421,1144034165945630846),(1422,8228184702364379390092),(1423,936845489248239749),(1424,114361021636741),(1426,283753167957860360),(1427,15905701968),(1428,463926293466570784),(1430,876624),(1431,135252481081510),(1432,14899863697),(1433,135254830145749),(1434,17114521813),(1435,572025878931578965),(1436,68726255534148),(1437,16913301571),(1438,563003285440167968),(1439,16912310332),(1440,69827377799228),(1441,9298185950421410545724),(1442,29139474219027),(1443,4612172457768168833068),(1444,563005485268770852),(1445,112711754195077),(1446,66800715545551981398753420),(1447,69825296998447),(1450,8389484636),(1451,572024230267822139),(1454,486444287844851717),(1455,12433582936723997425730),(1456,3099395315889445421062),(1457,113811265822856),(1458,25389877416323669033009156),(1460,14899929301),(1462,68726725247027),(1463,15906668685),(1464,10847144908894574551076),(1465,123314344747336099095494722),(1466,56631425687559),(1468,382828510462550021),(1469,59380540940324),(1471,9335047913926496157736),(1472,463924644199129120),(1473,16980025492),(1475,59380540940356),(1476,16980025508),(1478,55531578957860),(1479,11732701255109542625326),(1480,14429864102),(1481,15503335559),(1483,572016533216993321),(1484,8523702366),(1486,123615875086324775648419849),(1488,140750105722988),(1489,563017030409396309),(1492,123315045764145496331927584),(1495,572024229395554336),(1497,108312969494662),(1498,1026940575633997924),(1499,454889953395154949),(1500,15503909077),(1501,1031441426750316692),(1502,1067478470777864340),(1504,69826370846779),(1505,8117540287062857785477),(1506,563003286044188704),(1507,77380587606836832189563025),(1508,981902380337037398),(1509,1745077),(1510,26391030702085),(1513,8560329700476840444040),(1515,53332488609824),(1517,122408425186410819356295234),(1518,119688342092277903713206338),(1519,1004420928631717972),(1522,563005485268770884),(1524,486444291670548557),(1525,1044953874564259973),(1527,9076770979996205965510),(1528,1108004270019068111),(1529,1044953874766020741),(1530,972890232742617221),(1532,8523395679932774629508),(1533,4686036005155565740065),(1535,139654017458350),(1536,1026922432013565992),(1538,1468220762757849127),(1539,1643868844672458756),(1540,7933050320628762165380),(1541,56631426162767),(1542,1107986675349708969),(1543,1148538315999994054),(1545,1783483730447704105),(1546,959375034069352613),(1548,9445872510600199028881),(1549,6198795139782940852264),(1553,1148555360443613406),(1554,131404995559591),(1555,140204713099502),(1556,11745312913),(1559,454892702778163205),(1560,59380137852945),(1561,7785255666367503343748),(1562,53332488167441),(1564,216195324652494865),(1570,9076870068535266050214),(1571,756688860038086696),(1572,441403896880578610),(1573,463893304023654407),(1574,52232909922324),(1580,414377900465627161),(1581,69825297277007),(1583,9371761233342493351976),(1585,47833453633555),(1587,14899675271),(1590,9003002018649834406021),(1591,127005942497449),(1592,120960776315013),(1594,7248584771),(1595,1148545463832297679),(1596,69825498636355),(1597,117108257226888),(1598,1071984270166999255),(1601,1148553160883421350),(1602,117110337642644),(1603,55529833930793),(1604,1031443076219551892),(1605,70126147096801536703266948),(1606,140754468831452),(1607,7181320242),(1611,140754603065569),(1612,9408947485152908165190),(1614,70125593703468927250366550),(1615,1062977070777933988),(1617,9002984002601856114836),(1619,140204713017564),(1620,4612240016713468903485),(1622,572025878461669447),(1623,81917643235378),(1624,139102651064525),(1625,53332622385169),(1627,118761685901447),(1629,15101255815),(1631,1013431976714764493),(1632,69827377815614),(1635,9003002018649833898131),(1636,25390246427772384673071110),(1637,118759605084295),(1640,17114833109),(1642,140754602827983),(1643,7969930297429825101957),(1644,15089828501747556081668),(1645,7969952820925654245509),(1646,9335097462319832506541),(1650,1062977070777794597),(1651,8228220748206714683528),(1653,1108007568822436055),(1654,135254628827351),(1655,140204511707358),(1661,121502545084448),(1662,127005942497446),(1663,572025877991931983),(1665,887308094182588581),(1666,10847149439983603220486),(1671,981897982155882520),(1674,1360025),(1675,113259966496911),(1678,101165338624145),(1679,73752924623204367514050724),(1680,1139548161054703836),(1681,563000534513369133),(1682,16040902799),(1683,1153059509826420911),(1687,7248404551),(1688,68726255484964),(1690,572017632124526614),(1693,125908511531156),(1694,17114218649),(1695,9261364524271848161428),(1697,122604070322279),(1699,572025879535558743),(1703,1108009218291196114),(1705,1031445275242807444),(1708,972878686729740435),(1711,604186074244249544311061151885),(1712,1384614),(1713,5369094183),(1719,307042378892567893171361120322),(1721,69826371084375),(1722,15089616805076205092868),(1725,1022438075987951764),(1726,53332622811168),(1729,19948751844240868136501252),(1730,2028404386586195586886435954900998),(1731,32038674249289998237229062),(1732,18279035132505849540092631231546671108),(1733,572017632325853246),(1734,1008926177124515936),(1735,262470492037476332790507159556),(1738,60480052158502),(1739,122060287959250),(1740,122060287959187),(1741,454892702778335252),(1745,1728665),(1746,262472305979671137239970709570),(1749,140754602959001),(1750,69827176529999),(1753,119687567288493311217205314),(1755,120960574496901),(1756,3726656680787848798228),(1757,262472305868950137102397882384),(1759,60478508638253),(1762,563003285440184340),(1763,60479649480721),(1764,572025878663061566),(1766,118761551495321),(1772,17614360175953655691944139750933315588),(1776,7342691439533838475398),(1777,382835107062530056),(1780,108308070047764),(1787,1108009218291196083),(1789,55531914371117),(1792,2150190453584401461496005454520324),(1793,2576128492272046993798198600974340),(1794,238717171281231877),(1795,68726725238869),(1796,16510288035),(1799,90713736257586),(1801,563006585048571945),(1802,69827377856572),(1804,1328598175166021636),(1806,572010485164728400),(1807,382843355748802585),(1811,563003286044237904),(1812,4612122914325990383641),(1815,572024229798355023),(1820,52232104304681),(1823,123709823836368),(1825,130857387729111),(1827,69825297096763),(1834,477416199010238508),(1837,68726724984891),(1842,3689691126247949647876),(1856,1432214508881559613),(1859,140754602959014)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755311 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x79c1538aed0f5d 0x70c15e822b0536 0x174c2ed858f033a 0x21b42db87b309d2) (w 0x11ec0b48233176a 0xd1c3ce835701e6 0x143d187a703d2 0x13641a882af0772)) (q (w 0x2f240cb87b507d2 0xf4c1008d8d00ee 0x8ae00b83d9079a 0x1e842ea81a51565) (w 0xfa426c822b1912 0x1e8c1dc87a706aa 0xf4c03b8bc9000a 0x8ae00b83d9079a))) (q (q (w 0x16dc39683010f65 0x3d440c886d0da6 0x18943138bb501f6 0x1a3c5598d23057a) (w 0xd5c26c847516da 0x1e8c1a883470f3a 0x8ac0cb87b5000a 0x2f241dc87a70d5e)) (q (w 0xf641e683d300ee 0x20645b042a7802e 0x15fc1f380f50c56 0x1e8452082331566) (w 0x1e9c1aa82a71aa6 0x2f2400287a30772 0xf640cb87b500ee 0xa9e00b83cd07a6)))) (q (q (q (w 0x93c61a80db0045 0xeac1d685ef0ef6 0x354c4bb858f09b2 0x6740d28bb50cb2) (w 0xee41aa835106ae 0x143d182011b1a 0xf341e980771792 0x65c3da801707b2)) (q (w 0xeb406d43e98456 0x70c12982490756 0x2ed432c858f10da 0xa9c01185d30baa) (w 0xd441ab83e91532 0xee43d381e9055e 0x1dc5e480050f46 0xf6411581970f6a))) (q (q (w 0xa9e00b83cd07a6 0x163c04e824901b5 0x93c06d409d9552 0xeb404e85ef0ef6) (w 0x8c5da886d0756 0x11e423b88e50466 0x1ed411582a701e6 0x143d387a3032e)) (q (w 0x7a41008d8d0772 0x2f241aa835106ae 0xf341e983d900ee 0x21b204ec2af002e) (w 0x19640cbc5bd0772 0x4ac6c1420186ae 0x15b40a2813f009e 0xa3c4af89ee8457))))) (q (q (q (q (w 0x93e00b809d0f3e 0xa1c147c5171241 0x188c2ac84dd0502 0x61c21a8c3501c2) (w 0x139426e828e850f 0x188c2ad855904c6 0x3d4115428f8c32 0x13c1078cc91b06)) (q (w 0x23243d9856d170e 0xd4c1a8842b0862 0x1abc14380230126 0x2f241dc87a70baa) (w 0xf643ce834700ee 0x1e7c00b83cd07a6 0x2624147404f813a 0xd1c3ce804f0c46))) (q (q (w 0xee43d385d50d5e 0xf341e980771792 0xca2027c01707b2 0x8ae182830d0352) (w 0x182c2a681370921 0x175451f86970c4e 0x93e215824e851f 0x13c115828f0076)) (q (w 0x1abc14380230126 0x1ed41dc87a70baa 0x1e7425984b71b1a 0xf6403b8bc9068e) (w 0x1e7c00b83cd07a6 0x93a153c463013a 0xa1c011803b0126 0x1e7c1a3879d1b1a)))) (q (q (q (w 0x8ac2ea86af013a 0xf341e980771792 0x1bec011c01707b2 0xee00b809d0f3e) (w 0x3cc01d89bf147d 0x93e363875e8077 0x1e9c01d890b1a1d 0xa9c23e847f0caa)) (q (w 0xd541a882010f42 0xf4c1ec80771792 0x2743cf8017079a 0x8c3b88d0e8077) (w 0x1e9c2ea84ff0d2e 0x196432a847b0f42 0x5c1e683d307b2 0xec26c809d0f3e))) (q (q (w 0x13c011828e8403 0xf4c03b8bc91b1a 0x8e00b83d9079a 0xebc1da8093088d) (w 0x16f401187a0809f 0xee43d381190f6a 0x2f241a98351009e 0xf341e983d900ee)) (q (w 0x118c04e879f002e 0xd541a8848309fe 0x8e00b82010076 0x8c15381971769) (w 0x2f241a883570402 0xf341e983d900ee 0x8e04e879f002e 0x1dc01183a51791)))))) (q (q (q (q (q (w 0x5c1e983cd07b2 0x8c5e587e28047 0x1dc5e480050f46 0x5c1ec83cd07a6) (w 0x11444da848e8047 0x1964707858e8077 0x27625a889a809f 0xeca0cbc6270925)) (q (w 0x205443642018882 0xe41d94287875e 0x9541f881c3051f 0x23fa153c86d0b0e) (w 0x1b42194c5cd0bf2 0x1ec38f434781ea 0xd5e4f88aa486a7 0xe9621e84431635))) (q (q (w 0x156a1dac4e31175 0x11c5e143b989ca 0xf363b0835e808f 0xf4e16c82ab0471) (w 0x1eba1eccce70939 0x12a422a87930222 0xfa64428d3b0086 0x1284265841d06dd)) (q (w 0x1076332845517f2 0x34628484f701a1 0x10f628484f70031 0x11c27d84ef0031) (w 0x23f44a688b0808f 0xd644548455033a 0x110e44283e90952 0x1954223cd311175)))) (q (q (q (w 0x11d623f848309b2 0x11f426c850b088d 0x2822223c455033a 0x22ec2ea847501e6) (w 0x111c32e865510a6 0x22a42218455033a 0x2214254888507d2 0x24940ed87ae87d3)) (q (w 0x111e2b888668887 0x190427f8aeb0909 0xa5c0fd872f0d96 0x7ee17383210676) (w 0x10241e288050d21 0x235407d8493125e 0xafc314862f053e 0x1b2c19f44758572))) (q (q (w 0x7ea23bc2e70a92 0xfc12981cb0cb2 0x24ac3d7403f82f2 0x13fc01f80430222) (w 0x3c4128477113e 0xb9c18b82e71126 0x4e423a403f904a 0xcbc0e688b103ea)) (q (w 0x1964242864105be 0x340c26c829b01e6 0xf1415c82bf038a 0x20941848251062a) (w 0x3c45d885310e6 0x100a0e2c83d033a 0x144420b855701a6 0x58411c80bd030a))))) (q (q (q (q (w 0x13fc284889f1636 0x5c40bc84cf09b2 0x20940e180390086 0x1b2c1a040bd92d2) (w 0x924007817909fe 0x72e54c883c82e3 0x134c20b83a50a8d 0x2bc0c2817d01ae)) (q (w 0x4443d781cb0fae 0x2f412481710086 0x67401f8969038a 0x25cc3eb403f9126) (w 0x305424184b300e2 0x2b8c12882c510d2 0x7cc0fa827b00c6 0x2b9c16a8641039a))) (q (q (w 0xb8432e819d104a 0x110a021c83d007e 0x6dc4a382d510d2 0xfc32e82e10086) (w 0xfe1f48885104a 0x3582021c07f0f5d 0xbcc08c814b03fe 0x2f601f87f5110a)) (q (w 0x70c461815f0085 0xbbc6424043855e 0x1fd463d804310a6 0x10e44280bd007e) (w 0x10c01c82e90295 0x221201cc03f0fea 0xe401f87f50232 0xfe2938cea8073)))) (q (q (q (w 0xc9a021c6251951 0x46404e40bd86e6 0x5c627f8986813b 0x71611f823d057d) (w 0x620e5c5111789 0x3920fdca230702 0x7fe265841707de 0x1bba128ca150d71)) (q (w 0xc244e142c58bf2 0xc5e27c80e4862b 0x1db439f8bdd0499 0x252c16f424d8ed6) (w 0x167c2ce81cd06ee 0x2adc5c083dc865f 0x14ec0fd84a086e7 0xe9622a8cb11666))) (q (q (w 0x1f8a07bc0f715b1 0x17545cb43dd97e6 0x100e14487c087d3 0x2dea1e7c3cf01c9) (w 0x110e2ec8a75047a 0x212a13cc27912bd 0x11d61bb838712c2 0xcf635c89830679)) (q (w 0x172223bc2891871 0x1a6c4234479849a 0x127c268865088f7 0x107424140ed81da) (w 0x196422a80ed0902 0x1212076c5710cca 0x54076441d8222 0x3b61c887f6802b))))))) (q (q (q (q (q (q (w 0x3b43f184f718d9 0x196422a87fd002a 0x3b6284847c802b 0x115400a80e506de) (w 0xe345f740158cb2 0x12a43328455002a 0xe3629f88da802b 0xe12242c6690949)) (q (w 0x1272249c4af096a 0x12be0c387df0962 0x10ec42387c119f6 0x171c0ff842b0872) (w 0xc5e1f78317082a 0x38a20ac4b11b2d 0x135407240e38872 0x175442444d18872))) (q (q (w 0x18fc4d085d30b0e 0xe3467588530c66 0xe541ce84cd0962 0x7fc26c87fd03f6) (w 0x127418b885107de 0x1b0218bc1ff0962 0x133c0c0414f829e 0x30d43e0843b01ca)) (q (w 0x1f7c1f781ff09b2 0x38c4234317862e 0x612071c3ef062e 0x7fc27b80e50836) (w 0x2114002884307de 0xb40a240e381c6 0x2ce2016c06b018e 0x295c42940c78ada)))) (q (q (q (w 0x17ec54941ff8a22 0x171a18bc57d07da 0xfcc1d9438d931a 0xe764c680e4872b) (w 0xfbe29d854101c9 0x34821f9c03314ed 0x214a20dc0e30cf6 0x329c266cd6f1366)) (q (w 0x12bc2ad84e109b6 0x10e472187c1108e 0x100420b84190876 0x1ff441f80e503f6) (w 0x104c421842b0ae6 0x13a634285c701c6 0x13f64c786451a41 0x38c329841b09d2))) (q (q (w 0x136c43884cc8837 0x211c257855b09c2 0x10ec21c8e430f82 0x7ec20084170832) (w 0x15cc3fe883f01ca 0x104c421842b0ca6 0x105e34285c701c6 0x13362f88e431365)) (q (w 0x106c1f8838d082d 0x6441e083ce882f 0xf062e384ad0d92 0x32321e7c6611169) (w 0x30643e0441b964e 0x211c3fe841b086a 0x171c26686530782 0x106e2e383cf10a6))))) (q (q (q (q (w 0x12bc55b8af11add 0x15cc41f843507de 0x13a634285c7099a 0x1f042e383ef1661) (w 0x106c362885309d2 0x210c1e088470802 0x3940fd85c70826 0x13f21e0c5c70ffa)) (q (w 0xf0220dc6530bce 0x13e41e0c41b071a 0xda40fd83ae8837 0x171a27ec4a91962) (w 0x19340784529893a 0x322c3a7815f02fe 0x21c049807b0046 0x5b40c1417f8752))) (q (q (w 0x14a405b817f01a6 0x7ec20084e90f82 0x13f4421850d01ca 0x11b20bfc7fd0b8e) (w 0x19cc0c1c46b07e6 0x1ac4218842d0c4e 0x13340bf85110aa6 0x210c26c8573109a)) (q (w 0x5fe3fe85c709fa 0x106c0bf8af910a5 0x5fe1e084170b8e 0x211c25686c91475) (w 0x5fe2e3841702fe 0xc8c0c883bd01c9 0x16f42e384ad0d92 0x10c423c419182fe)))) (q (q (q (w 0xc8e3588b170c4a 0x9321d4c5110939 0x1724235855307c2 0xc8c312862709b2) (w 0x20fc19283a90d62 0x212c3298489109a 0x644423817f0b6e 0x171c26683810802)) (q (w 0xc8c3c388428647 0x1b141e743238b8e 0xc8e2e3832310a6 0xcba1e0caf90b8d) (w 0x171c50986250cd2 0x171c16d8412865f 0x18ac2a5818285b7 0x60e55b83731ade))) (q (q (w 0x153c6b783df0739 0xcbc28a851b0306 0x20fc19182db1086 0x212c2b98489109a) (w 0x644423817f0b6e 0x171c1e08853099a 0x19345c842db8d0a 0x25a40f3858f0647)) (q (w 0x36406d80b5015e 0x9ec14485d30f82 0xcbe41386210c32 0x1ac428a854f0305) (w 0x10b412685c90c4a 0xeb4421832f0862 0xb6c25483ab074e 0x211c1e08853099a)))))) (q (q (q (q (q (w 0x16dc2de884b0322 0x1224426883f02fe 0x194c2b986850b8e 0x126c1bb859c82ff) (w 0x16c20c1c4490c56 0xe1c2b885b704ea 0x646304860f0cca 0x171a16dc07f0761)) (q (w 0xcbe0bf884908ea 0x30ca1cec0e30b31 0xfc41f743c18116 0x214c23a849d0762) (w 0xd6419288710d4a 0x3cc236846f09b2 0x21243fe83c1029a 0x112431c864702fe))) (q (q (w 0x171c22a884308ba 0x2fd41a98354879f 0x12741f7809f0882 0x1f0457c885308ea) (w 0x1ff41e787df030e 0x171c22e817f1092 0x4a44bf8b2086ab 0x11040bb85ff02c2)) (q (w 0x3921e7c09f0a1a 0x1f0419283cf1662 0x12c424c8497095e 0x191c0bf87fd06aa) (w 0x115422d845d0c72 0x2644f143558b8e 0xa5419c8a32879f 0xec41ba8981147a)))) (q (q (q (w 0xa8a1f0c3250876 0x18e4323817f19f6 0x4541ba83d88547 0xf843e084350546) (w 0x191c0bf80e503f6 0xd5422a845b0c72 0x171c22e83c10962 0xec2151c3250ffa)) (q (w 0xfd41f881151812 0xa8c28686a5177a 0x18e4323817f064a 0x171c22e83c10962) (w 0x144459841158ffa 0x3cc2ff850d01ca 0x10d43e0846d0aae 0x116c22486470ab6))) (q (q (w 0x5fc31c8355064a 0xa8e2e384551086 0x96441380db0805 0x244410483ab075a) (w 0x26cc16f88fb18fa 0x247430c827b0be2 0x19043fe854b0752 0x1a942e9864b0c9e)) (q (w 0x214c23a83250c8e 0xd5415184d910e2 0x5fc42485c70c72 0x2c8419c82d88413) (w 0x1f0421585ff0252 0x1a8410489a70ab2 0x45419282a309b2 0x191c320817f06aa))))) (q (q (q (q (w 0x115422e864f0c72 0xe7451d41158b8e 0x45442384ad0d92 0x5fc2e386470c72) (w 0x8261e185c6822b 0x1a7a12ccaf106e5 0x2fc40ea863d0316 0x4540bf832507de)) (q (w 0x171c3fe81fb01ca 0x1364646418b871a 0x34bc2a985d303ab 0x26cc23c842d0a36) (w 0x15b457c885312c2 0x1224426883f1096 0x62c0bf884907be 0x23f410488470b8e))) (q (q (w 0x214a0c5c5c7022a 0xa8e0c586c5065e 0x10b4192850d162d 0x26cc1ef856d08f2) (w 0x14441f786331096 0x20fc24e84a111fa 0x4542e38489109a 0x212410488470546)) (q (w 0x62c362885302fe 0x358c33a84ec8317 0x11e4216851b1c5e 0x26cc221859f0abe) (w 0x213441f8af910a6 0x212c2b685c70912 0x5fc4248209108e 0x5ec0b08ae482ff)))) (q (q (q (w 0xc94286809f02ee 0xfbc65987c10882 0x12c43ef87fd0a22 0x62c10488470b8e) (w 0x8264fc8b208317 0x199408a818b0949 0x5fc1c385c702fe 0x29c47f41158b8e)) (q (w 0x22fc46e82f70d1e 0x38c2b140a78cda 0x116420e40e38ace 0x7ea0bfc65906d2) (w 0x128459980f109a6 0x18cc23f83630ffa 0x115425484810c76 0xfbc1b180ec8317))) (q (q (w 0xe24250849d0c66 0x7ea076c4550952 0x27ec50e84cb0a12 0x22c3f1810d0316) (w 0x22e25587fd01da 0x14bc0c5c6c701c5 0x118c49c814c8547 0x1602045c4ab0116)) (q (w 0x14241f7432f8246 0xd5627d80e48673 0xce619c891907dd 0x7ec24f84cf0c85) (w 0x3b41b587e3093a 0xdce19c84550ffa 0x12041bac633093d 0xdce19c845506e6)))))))) (q (q (q (q (q (q (q (w 0x11541b983750905 0xce41ba43738672 0xce622a83731946 0xdce3ba87571d01) (w 0x3b619c80ed065d 0x135a197c4f71399 0x5ca19cc47d1bc2 0x2bc06b417389ee)) (q (w 0x25fc4af89b886eb 0x12a407642918522 0xe3608a885081db 0x38521aac4ef06a9) (w 0xd1a1ceca7513be 0x11041a9434781f6 0x186c0e6831286a7 0x357c1ff431383ee))) (q (q (w 0xddc3ad82de8753 0xeae24f849d0c9e 0xbe21afc02b06bd 0xaf217ccafd0a56) (w 0x21521d6c46f0c5e 0x24c21ecc86f001e 0x17ba1f0c6670716 0xfbe2c6858907ea)) (q (w 0x3bc53683190582 0x191c117865b0ae2 0xfba077c45d08b2 0x19f436f8a6d0586) (w 0x8bc07786510606 0x196c15285710cce 0x95c08782ce81df 0x78411c81bd0b12)))) (q (q (q (w 0x7c32d82a50ae2 0xa9416f401f81de 0xb3a00fc667003e 0x196c0de858904ae) (w 0x95e2b883e081df 0x95c3d180050f61 0x95e2b8895d003e 0x163402283e106a1)) (q (w 0xa942b881bd01de 0xd42077c01f0cb6 0x8a0dec58d13ce 0x47c32d81bd0382) (w 0x5c00f82a50ae2 0x24c20dec66704ae 0x17ba12bc6670722 0xdc416785890632))) (q (q (w 0x15c41a880451766 0x70403b42c18cb6 0x3bc11c82c10b1a 0x199c2d8858503c2) (w 0x95c00f865b054a 0x6f41c38571037a 0x199c08f401f8b6e 0x43c090802280ef)) (q (w 0x1f9400287e681df 0x47e002882e821f 0x199c3bf41bd905a 0xb0601181e50ae2) (w 0x8d651582350d05 0x44a161c4b71b99 0x2ce44284113896e 0xaa401143039092))))) (q (q (q (q (w 0xb1c32d81c10596 0xe461738c0c8633 0xfbe45f826b11fd 0x24ea1fac29101b5) (w 0x197449244038d8a 0x105e298870c8827 0xe6a20dc4b3120d 0x115c197439b8cfe)) (q (w 0x10762a28420865f 0x2f2210c5c30a59 0x10fc26840bd8246 0x120e07a8b4488eb) (w 0xdca08ec6590239 0x44448c43739732 0x12661018730892f 0x126e3f980ff10a1))) (q (q (w 0x11ac2368b5507e5 0x127e1b683b287e7 0x57c255c0190045 0x1e2c31844af82c6) (w 0x1443d44cb991e 0x8f611e857e899b 0x133e2db836d0b19 0x19942b885b711f1)) (q (w 0xd4e04f835289a3 0x502274c111198d 0x21f2276c06f01fa 0x1afa27ec005001e) (w 0x13f44454529989a 0x10262048cac89fb 0x14b6203840511fd 0x14fe41d800f1059)))) (q (q (q (w 0x151e132826b0b45 0x12746778c2515d9 0x105425886470c9e 0x13fc63845818a86) (w 0x58c27984d68b0b 0x115c27787e08b33 0x179e0c387d489df 0x8022f4c4b112dd)) (q (w 0x58c0a7420186ca 0x349c14c414f8cfe 0xd0c19f824b04a2 0x9460d186dc8497) (w 0xa6622d853b0909 0x15c44278369054d 0x12c466542a78cb2 0x4fc5ce814488b7))) (q (q (w 0xf2456783b88bdb 0xee65d485170a26 0x38522ffc2e90585 0x29a2f1c5e31bf6) (w 0xfba304c51909ba 0x198459946338a32 0x154c08186208c7b 0x156428889ac8207)) (q (w 0x18fe3e08435030e 0x16dc2b8865913b9 0x81c30d88490ba6 0x2b142d7464384f6) (w 0x19462db8571109e 0x1b7437981070415 0x160c5db8623159e 0x41e41f884d0baa)))))) (q (q (q (q (q (w 0xb8c08386511091 0x1a0432f86c10a22 0x141c285c710a2 0x2f3436e4657908a) (w 0x154456780410bda 0xf4405382e30c46 0x17ec2fc86090a32 0x190c2f8865710a6)) (q (w 0x18fc14b8827070a 0x211441f884d05ea 0x1f7c13d85c710a2 0x4ac5e68b648c13) (w 0x230400288e5025a 0x245c4bf88270f82 0x20fc3fe87df0c12 0xc0a304c27b108a))) (q (q (w 0x242c0b3862b06b2 0x136426e89390f12 0x10b42188851109a 0x189c337878882cf) (w 0x10c421681670d1e 0x14428884d0c46 0x62e0c5884682cf 0x10c181c73d155d)) (q (w 0x27ac34b81a70cde 0x38fa021c5d51566 0x1364271884708ea 0x188a31fc463070a) (w 0x9fc39e8207080e 0x19c418786870e86 0x2acc4f586970342 0x213440f8e070c7e)))) (q (q (q (w 0xe3442585d5107e 0x7c45b28144861f 0x1d9c1af463f834e 0x1045b08cc90bda) (w 0x18fc2e6848e86bf 0xd7c2be8a410c56 0x3b4422804118c6 0x175441f83bb1a5e)) (q (w 0x188a321c38d1086 0x1b741e485e10c7e 0x20fc4268c630076 0x1040d3830f0baa) (w 0x1784311463f871a 0x50c4da81f10e7e 0x26dc3b5812b05c6 0x2134020863f06fe))) (q (q (w 0x190c1c685d5107e 0x2a121bfc1a7061e 0xd7c63182e3136a 0xdfc5598a41171a) (w 0x20fc42686430082 0x3b4422838d0baa 0x8a1afc30f1086 0xdfe30e87451726)) (q (w 0x34bc247463f8612 0x396c51f89210c4e 0x1364272854d0c7e 0x213413f8285168e) (w 0x17542c1884b107e 0x21140c387c1071a 0xc3c421835f01da 0x41c2a782e28c7f))))) (q (q (q (q (w 0x21142ea863f0c46 0xc3c421835f01da 0x1c940e94107871a 0x15409d86d903ee) (w 0x3694260803b0922 0x188c2f084070086 0x20fc4268bb7040e 0xe3417181070baa)) (q (w 0x210c1af80ed108a 0x19ac512403b861e 0x1b1c1a08309147e 0x391c34341d38cbe) (w 0xa140e988531682 0x213401d827b04fe 0x41c423838d1096 0x11140b8403b8fbe))) (q (q (w 0x1f0428888471086 0x1f7c083830f0512 0x369402141d38076 0x74c31185cd0bc2) (w 0xc3c083803b136a 0x175441f884d0fbe 0x13644d0403b871a 0x12d40c5856110a6)) (q (w 0x152c0214107908e 0x20fc4268511020e 0x1784215803b0baa 0x140214107871a) (w 0xd6452040438bc2 0x391c343809d0342 0x232c4298b410b9e 0x211c25a804309b2)))) (q (q (q (w 0x101c215810702ce 0x141c282070c46 0x1a1441f884d0912 0x10e01d838d0baa) (w 0x138c42384931401 0x2114045884309b2 0x2761c6803b0086 0x10d44ca80911499)) (q (w 0x214c1c384b108f6 0x212c2ea809d04ee 0x21140458843071a 0x188c215803b0086) (w 0xe62021c38d0baa 0x175434b808b8612 0xe3401d804304f6 0x15fc47086d48123))) (q (q (w 0x210c312868b0afa 0xe3404889390baa 0x28fa048c03b061e 0x10c13d80910116) (w 0x81a021c38d0076 0x392048c5d503d6 0x14bc29983850836 0x298435c86bd0c8e)) (q (w 0x27633186c70736 0x2e8a083c4e5168d 0x160c49083030ce2 0x20fc42681070baa) (w 0x27442341078baa 0x69c2f885f5020e 0x2dec18080910342 0x17545c383e910a6))))))) (q (q (q (q (q (q (w 0x10e1c680430ada 0x2461e583d50a1d 0x351c1b986111c29 0x2ebc27284dd0a32) (w 0x1464336883f0ab2 0x29c09a82fb10a2 0x4d417d8851109a 0x9e41a040a78a32)) (q (w 0x12243fe86090d96 0x21446a385f10a92 0x61c3e0885305f6 0x29e4298135014e) (w 0xf2c20d80471915 0x213c1b485b710da 0xec42486590ae2 0xee2598593104e))) (q (q (w 0x210c01d84b300c1 0xbec0538847000a 0x25043f14047826a 0x12cc27f8c71008e) (w 0x29c42380051086 0x23fc27186be808f 0xf8c6d682771c0e 0x212433685f10baa)) (q (w 0x2c142dd88511286 0x20fc4268115070e 0x11c42280ed1086 0x3543e0406190a6) (w 0x340c54c81f50492 0x29e413819d12d2 0x8ec17b827f0ddd 0x17bc70a868f0c36)))) (q (q (q (w 0x1a1420083cb0ba6 0x29c2c440d58cda 0x18e424240a790da 0x1a1448480d5014e) (w 0x210c413883f109a 0x108c1c683cb01da 0x169c3078bff084e 0x15c40e681e10b56)) (q (w 0x11c42280610be2 0x11c42284d110a6 0x21144248e431092 0x28741ee4047808e) (w 0x11a053c4ad08ea 0x11e03088270086 0x208a030c0431091 0x11c3ef83851b46))) (q (q (w 0x79408987e281ab 0x199c16c82d5055a 0x11c3ef82e901aa 0x3562a18c82808f) (w 0x41e4798043104d 0x18240e18b1f0f81 0x211c12a83f11532 0x161c436819d12d2)) (q (w 0x209c1b4884f0076 0xe1432c85710b8e 0x23cc08388490fbe 0xdbc68f80e48077) (w 0x16dc01d41138cb2 0x265a01dc1071092 0x21b20b3c239134a 0xda408e858707f2))))) (q (q (q (q (w 0x171c1c28659096e 0x21242b888f30b6e 0x44a01dc03b020e 0x540304107837e) (w 0xa640724015904e 0x30d43e080870402 0x11c2b88c770fbe 0x21242db80a7108e)) (q (w 0x4c47988270086 0x18e41434061870e 0x15c41c388230962 0x211c27180610b6e) (w 0x21242db836d014e 0x4541c388510086 0x210c00988f3104e 0x56479803b002a))) (q (q (w 0xe1c252845d0581 0x199c02188490a86 0x544798827008e 0x2bc3f140158076) (w 0x11e4d98d468077 0x3262030c4b30b09 0xf9434740a78cc6 0x1052089c4e50aa6)) (q (w 0xb9c47d411d9b46 0x308c06a864903ce 0x18ac12c418b8cd2 0x145413b85f307e6) (w 0x2bc05a818b10a6 0x2adc61a84050f82 0x3b442184e3167a 0x214441f884d108a)))) (q (q (q (w 0x54692884b022a 0xb9c0f3418b82f6 0x2af410e805d04e6 0x214c3318c230c92) (w 0x295a0bdc17b002a 0x212c0bd80470316 0x5ee08a8851002a 0x3b442181cb0301)) (q (w 0xea0c5c11510a2 0x10d401287c11282 0x7bc17185590dba 0xe141dc81810a22) (w 0x21340bd818b108a 0x212c08a8851107e 0xa4406b403b802a 0x15143e080e5013e))) (q (q (w 0x214c21584350a7a 0x155c52b855909b2 0x5442587fd0a22 0xec0c2811510a2) (w 0x1e040d686ca8077 0x4543fe82e70642 0xe14083823882f7 0x35429e864d0556)) (q (w 0x1ff43318cef15da 0x153c37640d5957a 0x1b2c52b85f30682 0x454428854910a6) (w 0x4ba083c0151096 0x79c0838aed01aa 0x2bc05a80b712be 0x212400a87fd1a4a)))))) (q (q (q (q (q (w 0x1f040bd88270086 0x3562a4803b030e 0x394220809f01ad 0x134c52b88530a8a) (w 0x6140be882b0a22 0xec0c387c101aa 0x214400a884b0ffa 0xb0c1c2403b822a)) (q (w 0x34f4324856f0a86 0xec3ef82e9002a 0x295c0a4884481ab 0xba406a8853008e) (w 0x454428803b0fbe 0x92a01dc0151096 0x11e36386f91522 0x118c1c284ad0545))) (q (q (w 0x232a06ac03b108e 0x14cc0728355087e 0x38e25986c701c6 0x1b1c1cd80d51086) (w 0x32fa06ac03b108e 0x41e25980e506aa 0x13bc083843902e1 0xb9c41380431092)) (q (w 0x3544298a570a22 0x3442880151096 0xeaa08ac03b108e 0xe14097c669095a) (w 0x26cc52b8511022a 0x214442580d510a6 0x5401d8847001a 0x45628883aa81ab)))) (q (q (q (w 0xa8c42989b314ae 0x118c1c284ad0cd2 0x3442880151096 0x210a0a4c03b108e) (w 0xc0a076c14901da 0x19b44d98d7307c6 0x237c127803510a6 0x2ce41ac847d16f6)) (q (w 0x2114259883f109a 0x54425856d01da 0x209c00688510baa 0x210c3f088490086) (w 0x3b601d88470292 0x214c0f68511020d 0x212c1c8860d013a 0x115c32780d5002a))) (q (q (w 0xec423835501da 0x214a04ec1491086 0xea42e980e3073a 0x212c41380431092) (w 0x35400a800d10a2 0xd8c21f864b0c72 0xd54076845701ca 0x524421803b108e)) (q (w 0x10c320809c8087 0xec423835501da 0x1582021c1491086 0x5442580e303fe) (w 0x210c259800d10a2 0x10c21c83d50292 0x211c27f803b108e 0x560a488430076))))) (q (q (q (q (w 0xa9a019c03306c1 0x21a400a403b8b6e 0x27618f80148087 0x133206ac3e71361) (w 0xa4438740e3801e 0x33c41540e592be 0x5ac614895e81db 0x5260ce825a820f)) (q (w 0xec448680870a01 0xe1c22284ad143a 0x834509416b8cca 0x2244002888282f7) (w 0x48c08880228317 0x68607f82188223 0x10420d3c52b0b31 0x59633f853902ca))) (q (q (w 0x158a0d6c30b1611 0x13641ab41cb89fe 0x1a34507847e83a7 0xb6c01141eb89b2) (w 0x7fe25887bb070e 0x25c40a6807f0045 0x198429c8cea8403 0x86627d8918841b)) (q (w 0x46c6ac845b0045 0x8765eb83fa8237 0x10ec00e853b0309 0x2bc1a9882b01b2) (w 0x21c193423b80f6 0x8ec011836d0382 0x46a125cae1002e 0xc1a08dc2ef0962)))) (q (q (q (w 0x8a127c239134a 0xab447d425b855a 0x12c422d8a3d0046 0x9e625483a484e7) (w 0xa1e0c0842502f9 0xcd214cc2e10029 0x1641d842a3853e 0x3fc4d4405980be)) (q (w 0xa9e002888480bf 0xd6467242c19126 0x287401f81fa8587 0x86201fc669095a) (w 0x1443e42198966 0x52183c88b05b7 0x2b9c00a430f95d2 0xc865e58014863f))) (q (q (w 0xafa193c6af1241 0xc3470a8335848a 0xd5e5e5818a86ab 0x221a1afc1fb0949) (w 0x19a413c436f8aea 0xe16480846c84f3 0x3612071c0e31111 0x2b2a1c6c2bb01ea)) (q (w 0x187401143918a7a 0x3cc0f543998e8a 0x7ae0d28ab31006 0xe7663884e90045) (w 0xee20e9c1d3123d 0x2c400a43a58dba 0xea60908ad08163 0xec6043807b0f5d))))))))) (q (q (q (q (q (q (q (q (w 0xc9a1cbc513072d 0xe0c5614327860a 0xf7652a8a708707 0x2fca1f4cb0d0ab1) (w 0x2aec16943fb9582 0x2ad2169c43f0872 0x7425540198032 0x140c22584f30823)) (q (w 0x860108410882b 0x62208c5131c4d 0x17e41e84019803a 0x13e42868020803b) (w 0x135c07583508837 0x821a8c47d18da 0x11641694425887e 0x111604f81d885a7))) (q (q (w 0x158c21f852703b1 0xef61de84ad0ad2 0x13d432a83390901 0xc7400a43398cf6) (w 0x116e18e8ada8897 0x11d66688af90379 0x11ee28484a9092d 0x1efa240c5430d9d)) (q (w 0x57c1434491986a 0x25c403f81d90f3e 0x46425b814d12da 0x345c01687dc850f) (w 0x2a405780bb0f7e 0xb6012879f030a 0x2ee1a080ed0521 0xcdc05a810701ad)))) (q (q (q (w 0x1112076c7f912be 0x61441580d70a8a 0x1fe40768399015e 0xc945d040ed87ee) (w 0x17c436281d50ba6 0xc52083c663184e 0x134c41981750baa 0x11fc0ec835906d2)) (q (w 0xa444e541d592da 0x25040ec84bd013e 0x138c41687f907ee 0xc5626c81071076) (w 0x1f7425b811903a9 0x20b418a87bf1966 0x41c41d851109c6 0x1efa0eac54509b2))) (q (q (w 0x1e7c3ee80af1966 0xfdc4a08287030a 0x20ec271882d03aa 0x3d40744315820e) (w 0x1b7466c8453053e 0xb43ee81570096 0x250414381810f3e 0x152c2a683b907ee)) (q (w 0x5441b8829062a 0x754599882f1796 0x20ec33184e3105a 0x2641fa402d820e) (w 0x1943df84bd02af 0x4fc03180f50dba 0xee466c83f70286 0x1fe441b88290a9a))))) (q (q (q (q (w 0x13646db87dd004a 0x55a032c4e3105a 0x1efc1fb84bd010e 0x36dc3ee80651966) (w 0x754599882f005a 0x2f2c00a86630ff2 0x41c41d84e3105a 0x8340fd402d89b2)) (q (w 0x31c43cf8a1d08f6 0x1fe422a84a90f26 0x368c71487dc80cb 0x6cc55080150892) (w 0x1e7a083c6630712 0x19441681070902 0x6745a4883282af 0x26f417082c70632))) (q (q (w 0x28f20d9c015063a 0x7563ee88f70962 0x28c1ff84410921 0x60420e84af06ce) (w 0x3fc4e085d30a86 0x55c00981b303aa 0x4e0168065105a 0x30d402480870f7d)) (q (w 0x1e7c1b3805f033a 0x5a40b68015095e 0x20b404887dd020e 0x150c0c08ae90902) (w 0x1a142a48b350b02 0x19655080148093 0x4e01680490025 0x4e00984751075)))) (q (q (q (w 0x306a024caad0029 0x34f40a5892d055a 0x4e009811e820f 0x1f7447b8119020d) (w 0x1742083c013105a 0x151459841578a8a 0x5b621589ca82d3 0x3b406b82ff0175)) (q (w 0x14243fc809f0522 0x5a40ec40bb8882 0xfdc61a87bf0176 0xb4009882d020e) (w 0x335420a4013907a 0x14dc363856711da 0x14259882c805b 0x20c401684ad105e))) (q (q (w 0x34fa009c83d0026 0x14416402d8c6a 0x35e1c087ac8177 0x1fc0b180f10f3d) (w 0x5340ec86390c76 0x242c08c836313d2 0x1fe3fc84b71b6e 0x19ec29d890d06a1)) (q (w 0x12a4658896503b2 0x2dfc32a882f08aa 0x20b43fc883b0a7e 0x76427b807e81db) (w 0x1fe25b811912da 0x1fe03f83d5050d 0x20d450985f30229 0x3c600986691772)))))) (q (q (q (q (q (w 0x21c63883cf0879 0x20d44a08b930f3e 0x27d46598a570f7e 0x1f7433686a901e2) (w 0x10f2078c01300fe 0x12f41fa80d3016e 0x21c091809902e6 0x20d44a08b930f3e)) (q (w 0x27d46598a570f7e 0x1fc3ee80f10952 0x1fe00986a90ff2 0xe2c03b81e50edd) (w 0x25043cf40d38cce 0x1fc030883081e3 0xf8c2918276820f 0x17c44198d7311fe))) (q (q (w 0x2b9c1c580d30076 0x118c41b882901e2 0x199c03f866d0d0a 0x9da01dc013020e) (w 0xb4c2b040d39b4a 0x3c627784b30fc2 0xf8c069883309fe 0x17cc288851f0a3a)) (q (w 0x20a401d88351426 0x19b423187f9106e 0xee03f88310026 0x16143cf847b007d) (w 0xec41784550f26 0x1fc41884b30ff2 0x1fe23180ed0077 0x14fc41784a9196d)))) (q (q (q (w 0x1fc1ce84630076 0x20bc254883b0caa 0x142c231803b0a7e 0x1e7a01dc03b1076) (w 0x1fe3fc835f08ba 0x51462f80ff0029 0x21c3df81871966 0x20b400986a900c6)) (q (w 0x2d5c18840d38076 0x11bc1d682430c4e 0x1d2400a80ff1c3e 0x157c41d87411706) (w 0xdb4577883317ca 0x34c1d98359008a 0x20c45f984b10fba 0x17c4211841900fe))) (q (q (w 0xf2c1ea8401059a 0x20a41e385ad04ae 0x20b435487f9106e 0xe1c33480130076) (w 0x12f41ca83f4808b 0x2642a0853b03b2 0x1fe40698cb30f7e 0x192c3ee84850a22)) (q (w 0x12b426a83fa80ff 0x208c1c3807f1062 0x2d3203fc0450c96 0x27c4888177052a) (w 0x57c52281d912be 0xabc0e487f90a82 0x32cc3df864d0c8a 0x12b441884850a22))))) (q (q (q (q (w 0x15c41c386690942 0x34e32588230fba 0x54170831d1245 0x3b429d80d281db) (w 0x121431b807f0f3e 0x1fe1c380450c96 0x193403f81e51721 0x15e44e94045808a)) (q (w 0x1fe07f862d0c56 0x34e2ec835b0afd 0x119c076c03b1059 0x154c2628b0a820f) (w 0x154a08ac8371052 0x175c308811508ca 0x5415d81070afa 0x18c40068b891062))) (q (q (w 0x1ad45a082fd1076 0x4c2fc86751c8e 0x391c14e82b9033a 0x18442a984db1526) (w 0x20a435885fb0bf2 0x1ab418b41078026 0x1e7a08ac6750ce6 0x12c257815f0146)) (q (w 0x248439884010db2 0x5d408a8621169e 0x6ac07980f902f2 0x20a415c82bb0af6) (w 0x18a42ec85d7106e 0x41c19286750ce6 0x4c2a984d91076 0x17ec5a786208147)))) (q (q (q (w 0x176441b80a3115a 0x28e00981070cea 0x3cc07f85e90fb9 0x1efc3a683110576) (w 0x19d40518435159e 0x20a408386290ce6 0x6f42ec8013106e 0x220441840a388c6)) (q (w 0x3b42e9883b0146 0x28bc0ec40a38baa 0xf8c1f940ed931a 0x10d46b740f989c6) (w 0x3b40ec87bf07be 0x20b407c883b131a 0x1894315803b0702 0x167428a851b13ea))) (q (q (w 0x25842f9817b1066 0x1aa41bb8829106a 0xe1c0de40ed8026 0x13c2076c0ed0076) (w 0x10d46ba410781fe 0x7c00a4115959e 0x4960928014803f 0x1eb208bc1170029)) (q (w 0x1fe467681d903f6 0x6ce154801482eb 0xf220e4c6351535 0xe8c31041d587c6) (w 0x2d041c6420d8bf6 0x19b4182830b053a 0x22cc007887e84af 0xaa61778014850f))))))) (q (q (q (q (q (q (w 0x52122c24514e9 0xb2400a42cd919a 0xb2e16580148593 0x52167c2cf0029) (w 0xabc09442c7858e 0x48609080148253 0x52085c10b0029 0x197400a4127824e)) (q (w 0xb8632d801485a7 0x52176c2ed0029 0xa9400a41b7836e 0x7060e08014854b) (w 0x520e1c2af0385 0xdc00a42ef933e 0xbf65708014806f 0x5217fcb830029))) (q (q (w 0x271400a431595c6 0xc766008014862f 0xd1219bc9bd0029 0x29b400a4345855e) (w 0x5be0b7801486a3 0x2772150c2a10029 0xabc3a7435b855e 0xd9e4cc801486bf)) (q (w 0x5217dc2af05f5 0x104c00a43819602 0xabe157849a871b 0x52077c0ef0029) (w 0x46c00a43198632 0xd5e1ab80148237 0x52125c24b0029 0x2c4c00a43958752)))) (q (q (q (w 0x5622d80148753 0xd761ae8959185d 0xeb6237862f13a5 0x1a22015c02b0052) (w 0x28f406f87b10212 0xf2e2b884ce878f 0xb942b885b706be 0x381c300832685cb)) (q (w 0x207c33685d51b5a 0x21dc42c888d064f 0xd7e160800d0316 0x1ffa1e7ca990311) (w 0x177415f43d5914a 0xca429043df8202 0x9ec13588ff189a 0x152417b833b0e62))) (q (q (w 0xba4006818b111a 0x21dc4058a5f0582 0xc2c24c43f38612 0x1e6c33683df07e6) (w 0x297c37e86db0582 0x202c44687e70262 0x4001800d0316 0x4ca098c8770202)) (q (w 0x103c62685210dee 0x38121f9c8bf1212 0x23c1a0882f04f6 0xac1ef83090d8e) (w 0x23aa209c8770202 0x58c5e481290a06 0x604219840102be 0x23fc2888c4d0a42))))) (q (q (q (q (w 0x1ca43cd825d04d6 0xfcc09986f50dfa 0xc2418584130582 0x202c446854907be) (w 0xc012800d0316 0x4d443b81010002 0x137c5af41318262 0x4ec0388107086e)) (q (w 0x7dc0e68e8687bf 0x2164446854907be 0x17c430d86210bb6 0xf7e3638877192e) (w 0x1f2404f836507fd 0x18842e9842b085e 0x16dc1ad43f38c36 0x188c44586450ba6))) (q (q (w 0x101c2fa8a610d72 0x2f2420a83f30be2 0xe6c13d83df0802 0x8cc44486630d8e) (w 0x21dc047882f01fe 0x222a1adc00d0316 0x216c5768b7503c2 0xaec12e829b0c5a)) (q (w 0xd6c1a0830912be 0x4c442c880b111a 0xd6e43b86c701fe 0x29dc70f86bf06e5) (w 0x1ffa1cdc4df09ce 0x2684238846d089a 0x1f221cdc0ff0736 0xa242e983ff013e)))) (q (q (q (w 0x22241948dad06ca 0xac21efc66d0466 0xf7c41782e70666 0x6040b18bc9087e) (w 0x17e420a88ff0a22 0x340c5880b0802 0xe6a158c87701fe 0x2164446854906be)) (q (w 0x4c4006818b10ee 0x4c61ad82c10562 0x4c46f1806910bd 0xc2442c888d01fe) (w 0x202c43b895f04ba 0xd6e47883c68563 0x67c15f439b8a92 0xe6c3f380ff0562))) (q (q (w 0x257c1848333105e 0xac21cdc80b10ee 0x3fc55f860b060a 0xba417387e7105e) (w 0x62c43b83090736 0x4c46f142b1801a 0xafc0d8819f00d2 0x21dc07f88590576)) (q (w 0x139c34685548363 0x189c06a439b89be 0x11b4238844f1cca 0x7c448286d2878f) (w 0x1c41e3839b1826 0x4c46f184ed00d2 0x8cc0d8830b061a 0x62c42c888d0a92)))))) (q (q (q (q (q (w 0x4c643b80ff001a 0x1afc19d827b0651 0x17cc52b83e3189a 0x19b444482d11116) (w 0x23c19982c106be 0x3fc098882f05ce 0x21dc42c888d0a92 0x23e158800d0316)) (q (w 0x23c3f382e906b5 0x9ec562408f8a92 0xcec16a82c9105e 0xa6415282e10542) (w 0x14444448a7b0086 0x222c2f98a57144e 0xb0416a8351039a 0x340c5880b00ca))) (q (q (w 0x82021c08f0532 0x2b7a047c4f70a12 0xe8c4e8413181f6 0x36b430d89b505ee) (w 0xf8c47f89091c2a 0xd6c44341b18cda 0x77400342b185d2 0x10e421242d18b76)) (q (w 0xcce2568bd28653 0xd4651481a31b11 0x7fa1adc519149d 0x12720ffc38719ae) (w 0x12a4467435f8a86 0x57c011439b88aa 0x8f6120823c878f 0x4dc3698d7d0ef1)))) (q (q (q (w 0x342ba43df81f6 0x227420b889087e7 0x9e443c43ff9106 0xffc006880f110e) (w 0x188454b89f287ff 0xc844cd8d730c36 0xfcc44183d90a7e 0x1934168440787fe)) (q (w 0x289c457866718de 0x188454b83e514b6 0x101c1738d730c36 0xffc1f983d90d52) (w 0xb9c6fb88fa85a3 0x353a1ecc5310cd2 0x5aa1f9c18b0a62 0x1c43ea846f06b2))) (q (q (w 0xabc02e81f703ce 0x11246d18b910fe6 0xf6441d83f30c9e 0x19a41878531030a) (w 0x118c0c5889d1042 0x5ae25889aa80bb 0x1a4237844f0d99 0xd840b587e9068a)) (q (w 0x17943d287a90eca 0x188403181a307ca 0x266c0fb81f30c36 0x21744438831061e) (w 0xcea0b5c005001a 0x19a417383d30526 0x3440788870636 0xb4402e800502d6))))) (q (q (q (q (w 0x85c130826504d6 0x644721405d84ba 0x98603481f882d7 0x118c2718043110d) (w 0xabe5148a3084d7 0x1ec2168c1b30595 0x6cc1c081c1128a 0xb8408b82cd0896)) (q (w 0x70608c8bba8367 0x5c1e084b71355 0x9fc01842cd8f32 0xc6e21d8b108063) (w 0x1fca0e0c2cd0381 0x61c3e442cd8bce 0xd16166800f0fce 0x6622c84570031))) (q (q (w 0xc6a1b9c11306e5 0x146452b431b80f6 0xf6614c82d48783 0xfce2f680410a0d) (w 0x17d41bc8a0b091d 0x9c1d243ff8a2e 0xe9621d8020804f 0x101e28c85f31a69)) (q (w 0xdf2209c6a90025 0x34bc2188415849a 0x3482212c5f30c32 0x3441884250ba6) (w 0x284c0bd866b00ae 0x10964148837149e 0x1092217c0571b0d 0x295c002883b0ca6)))) (q (q (q (w 0x5d2212c03b105a 0x109400941758962 0x2640908178884b 0x16dc02281bc8867) (w 0xd9401f44378076 0xfec1ee83af0f3e 0x1fe426a84ad0652 0xe1c33285b70ae2)) (q (w 0x109421b8834807f 0x1162db804486cb 0x9be07f826f00bd 0x16241ac819d0759) (w 0x28c21d6c0ff0b0e 0x10962f9820d1ac6 0x32ec39184af0301 0xd9428884ad0802))) (q (q (w 0x139c25f88310d7e 0xd94414883709c6 0x10de01d882d0912 0xc3c08e8c590fb9) (w 0xec41683d70c56 0xeae33483aa8873 0x2f6c41884ad0a22 0x330417b84390e62)) (q (w 0x20a441b85f307c6 0x19b434982470a22 0x20d41b284371342 0x30145184437808a) (w 0x1ca435982310ed6 0x97c51842319782 0xbdc456443b8746 0x8fc202843b0462)))))))) (q (q (q (q (q (q (w 0x122441b8a750c32 0x10e4456443f8be6 0x145428d8a5b09c2 0x1b24359883105ee) (w 0x91c35286a30cd6 0xc242f9843f0ba6 0x14442b98829106e 0x20d401d882d06ca)) (q (w 0x10dc41d8653008a 0x1dac40282f08873 0xbc639487330842 0xc3c08e86a70fb9) (w 0x20c208ec03b105a 0x10ac21a843f9c7e 0x1cdc53a86190516 0x20a408e872905e2))) (q (q (w 0xec41685f30a22 0x1082178c8370912 0xeec2028619023a 0xbc62f9851105e2) (w 0xeee2028dbf0b99 0x18ac235803308d9 0x152c5ee84790ec2 0x10ac21f80338be6)) (q (w 0x20dc2ef82410c42 0x17cc1dd84891052 0xca120c03b105a 0x10ac71f88310862) (w 0x20dc1dd82410c32 0xec41684891052 0x17435942418be6 0xf9452d8033098e)))) (q (q (q (w 0x109421d840514ea 0x20dc2f9824105e2 0xec41684891052 0x20d41b285730872) (w 0x47c0098437008a 0x2ea019c03b105a 0x117425240458076 0xcdc12540bb8cd2)) (q (w 0x30d43df87f90476 0x172208fc03309b2 0x1c442f98e2f0ed2 0xd6417281af106a) (w 0x90c01a86270c56 0x11b42388151033a 0x15cc08f80ff00be 0x20b4009803309b2))) (q (q (w 0x47e329882f0076 0x17cc3138d430305 0x35e06b841a8307 0xcc08f87dd0962) (w 0x18ac07c411f905e 0x295c71784790a2a 0x176c72188350be6 0x24433689a10322)) (q (w 0x20dc417811f1076 0xcc26c85731052 0x20b400986a90a92 0xec41680050076) (w 0xfc09788348123 0x2444188045105e 0x20d42f988ff0a22 0x20c4022882f007e))))) (q (q (q (q (w 0x141441d403f8122 0x2444188033007e 0x128c0ec40338026 0x38fa01fc50309e6) (w 0x311c0a68199073e 0xfe65d803f0962 0xd640ff83f11a41 0x18e422480f308de)) (q (w 0x5d441182270402 0x1eec1c386650962 0x20ea022c03b105a 0xcc4198045166e) (w 0xec416803f1062 0x2462588970808b 0x12c4022835f1079 0x28c08d4045870e))) (q (q (w 0x157c23c851b1a5e 0x20a441b85f312c2 0x20d4419856d0912 0xfc4188033008a) (w 0x286c60d893c807f 0x3e625880330076 0xe243cf845d1269 0x1984258809101f2)) (q (w 0xcc2df803f107a 0x35c41d403f808a 0xcc419801304ee 0x4e01f84d90962) (w 0x156430c840f0e7d 0x136c03a81150dc6 0x51410e804d1316 0x96201fcab7027e)))) (q (q (q (w 0x28c18740458be6 0x19d44908b4f0c36 0x20dc2ac86b1085a 0x34c55b8af11052) (w 0xec41680331066 0x12f405d89ca8123 0x35e13d82810f7e 0x3e65e082f70239)) (q (w 0x20b441b8107061d 0x263406b41078076 0x138c2a5883b0c42 0x146c07c8921020e) (w 0x20dc06980910a22 0x3b401988331052 0x2adc209883d15e2 0x4c3ee803b105a))) (q (q (w 0x13452c86308123 0xb741078145053a 0x20cc41b830f01fe 0x34e01d882d0066) (w 0x61420d80cf0521 0xbf43df842902da 0x6a441d8c310c46 0x2a8c54985e3047a)) (q (w 0x144435580d31242 0xcc41980ed0ff2 0x2442fc85fb0be2 0x2bc44148ab7106e) (w 0xec4168413107a 0xfa069c0130fba 0x1564308857d08d2 0x24406989a70aae)))))) (q (q (q (w 0xcc4198829106e 0x4c3ee803b105a 0xfc03f830e807f 0xcc41980130fba) (w 0xa2a01fc03b105a 0x188430c80d70bb2 0x14445ed854f0e72 0x3b40c38829106e)) (q (w 0x2fec41d898d0abe 0xcc4198413107a 0x24600987dd007e 0x9ec05182fd1395) (w 0x263425e86210c32 0xcc4198bfb1076 0x1ac431281870f7e 0x4c3ee803f0122))) (w 0x69c413107a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,712789),(3,76775866388575340004229286),(5,548888),(6,2072801),(7,16980287575),(8,623991905946860888497117528197),(9,118208775528488),(10,16778747956),(11,163),(12,117112150016204),(13,123709823836305),(14,314474553006017673191443873838),(15,15504023604),(16,14631420108),(17,9798992004),(19,20771337609743961784241661903605219334),(21,3136185197056112009221),(22,1130524467044843668),(23,10773348923201055662093),(24,56630217924649),(25,15369306152),(27,846777894210412596),(28,139649050722388),(29,14295564328),(30,120958896783493),(31,968366285371277344),(32,391835709717291015),(33,123709421158486),(34,2576128494085546498271176408186912),(35,1148553160010694818),(36,9002857885867223064628),(39,584376917884760123066152296498),(44,972891881876021383),(45,1044953874766004359),(46,572025328839942191),(47,414377898519330841),(48,15101239429),(50,2089012),(57,68726724984883),(59,15503605895),(63,454917993894682649),(65,1459221260151595012),(69,11812413501),(71,14832804046),(72,7932856616912155303976),(77,876630),(78,16980090932),(80,7231902889799566033029),(81,50778906268939938762760232),(82,17114833049),(83,1148539957683175494),(88,8412152194057900466201),(92,8456593494),(93,122060220711059),(94,8449568142649289932933),(95,999912378652033158),(96,8560329672983143260247),(98,125351506649129),(99,68726389776452),(104,66801010639396920578080901),(105,7932856616912155181096),(106,68727664648261),(110,43984559145005),(111,123707407409287),(112,563003284902903825),(113,139103523487844),(114,8117418661831949516936),(118,109412682047528),(119,10000318516),(120,8449622217735689380002),(123,212951378865835038518750003204),(129,77078245480408305485086768),(130,28412966872728175315566596),(133,84122639949876),(135,117661972496408),(136,14295408774),(137,563017030140936269),(139,10268876852),(144,10000310324),(146,14295408692),(147,117107988668468),(148,7822104116319625445429),(152,238718270792998917),(163,32040297616812779986280454),(164,8707709976289488240677),(167,1148553160346550491),(168,414377898989232148),(171,140204511772879),(173,722987208043732522256977526788),(178,77077138554231571340345476),(179,631423173033954123608208277666),(180,17114456209),(181,1144041314314805454),(182,6494010598957240688680),(183,1148513574035144756),(184,123709958037712),(185,120410818642060),(189,69825901346886),(191,125908847075475),(193,9076770979990635077715),(197,138552828133500),(198,222108194734179),(199,17114833134),(200,1144045712361316558),(201,1148545463832322223),(202,9298226487217513013370),(203,67625804152854),(205,972894630654484501),(208,4612122914324513988633),(211,137454054760658),(214,68725651234869),(215,10773348923201055662084),(216,4686036005156035575874),(217,8449572657244570042420),(219,92919806599220),(220,563017030140862524),(222,117661972627496),(224,15369674905),(225,774711505958502453),(226,29140346839060),(227,1026915284316102788),(228,1130533264211607716),(229,1153045214564909269),(233,65289853135170858488602665),(234,1010196855490234269703692992578),(236,981897982156013608),(241,69825901322327),(243,1035923583082487942),(245,534854476883351220476549963817),(246,101163593424990),(247,463922444504342535),(253,981902929958592674),(254,144296839372822632637295344191937674625028),(257,69827176153135),(258,139102516428953),(259,68726859538480),(260,119858579775621),(261,391835709247488007),(262,69827176300591),(268,123709353992340),(269,16443211963),(271,1040434878888485009),(273,67294743390343628106073905321132367893),(274,121504424476732),(276,1806001728584532012),(277,68726255165485),(278,486444288650149893),(280,2576138398512739563921089086472236),(281,563005482315620372),(282,9372081034555299676359),(283,17181941936),(284,102266259734690),(285,118208372809863),(290,572013780746477605),(294,809651172998585131979917328450),(295,77075957777940727406543002),(296,123615100264526885496700934),(299,314474551345585506233505488902),(301,12013584516),(304,216195324518277127),(309,963839045975851093),(311,4612176957519572533273),(313,14429913241),(315,69827377799260),(316,139102651064482),(318,17614360195764927819169330526232313860),(321,11342651540),(323,68176902283348),(327,8560226107788530851973),(328,990889235673391244),(332,1515572),(336,125906699231284),(337,549493036447866899),(338,1466420),(339,139652204838999),(340,12416393268),(343,304564382824814867453609082918),(344,117658012614742),(346,722987208043732520057752944644),(352,139652339761278),(353,1062977070776754213),(354,21104030009140724628202379155176013868),(355,846777896022474804),(356,9002857885867223318580),(357,9002857885867223187508),(358,9297843639466133823521),(359,9002857882567748780084),(360,9002857885865209913396),(361,16443416628),(362,1507494),(365,126458065109079),(368,16443547700),(369,51682885181459),(370,76473561142190686720000053),(373,8449599694786997428260),(374,12416524340),(375,139100570034228),(380,76170628674978484984578172),(381,1139537709519003701),(382,14429610036),(383,16979755060),(384,56631425884201),(385,262470492258846274375257702404),(386,68727664451629),(387,126458200227942),(391,1761332),(393,609136625549358378688950116360),(394,12617908276),(395,7859141735599918301236),(396,8449455563653923258420),(397,972891332120027271),(398,1026922426577354792),(399,2015284),(400,1744948),(401,15235473574),(403,38388006936219995228094517),(404,15101280465),(405,14942245541958624911366),(406,144128933514870791),(407,137453853434069),(408,21341651007),(409,8560329705424642769032),(410,490925348289355796),(412,5131999341297973902823682334802054),(414,633902378359595182179011231928),(418,64685390346984377635577889),(419,14499438108649850052614),(422,6308945987),(424,1182079708142163006564723459660887477985779730),(425,13758505095),(426,572025875709927444),(427,138552827412532),(429,572013784035156006),(430,454910295165534213),(432,1459221259950268420),(435,139100570148916),(439,139103255052384),(441,2576175541549400078894363407040573),(442,936845489248239751),(446,1468220762757849094),(447,1040452474497368209),(448,846766900167999540),(449,140203236384913),(450,4685968442364458082324),(454,959370087072161844),(455,16443179174),(456,2089179),(457,1035945575865442438),(458,954845043612090420),(459,53332421566486),(460,990909028627521670),(461,140202162692303),(462,1098999269854716038),(465,69827176046639),(466,119860794851473),(468,9003002018649834405940),(469,999917878961356903),(470,604186074354943536038498705433),(472,1143994579432841342),(474,9372080965826292457557),(475,60477233561645),(476,123315045764145495862165536),(478,9445746396616157626408),(479,102266125434927),(480,572025879065796695),(481,16980386007),(482,563000534983155748),(483,10402971780),(484,15053020595190753755202),(485,1099005318040682629),(486,1787975236655292420),(487,10625756954563333857305),(488,37782953658532082238308398),(489,1107986675081248930),(490,37782953658532082439553065),(491,56631426015279),(492,1359924),(493,319781964573900807),(494,74357498236005668710121607),(495,1182071540700742911100902374766373612128714758),(496,127558852821127),(497,68727664918605),(500,20605184110272661353157096541172285472),(502,69825498570814),(503,69827377741871),(505,123615875086331373792002073),(506,8117504230224869556360),(507,17114554581),(509,8560302679978654875781),(510,66498742345049960996716628),(511,56631359103055),(513,17114833103),(515,572013784035155990),(516,69827377619015),(517,69823325080296518278488088),(518,38387453479846891496267846),(520,563003285842878544),(521,17114136616),(522,21103644623548494276518170112477904902),(523,15101255893),(525,16980353230),(526,17114521807),(527,252569087675446006927650267140),(530,69825901232175),(532,1071978770998018193),(535,32039153918680209994088487),(537,990895281846394932),(541,572017632728195119),(542,121510330744965),(545,69825901404205),(547,1044962122512515238),(549,1548340),(559,8523669571),(560,84122639843412),(569,88859811116179601865359365),(571,22542538711057),(575,990910679573102740),(576,17114521747),(577,29139474259987),(578,122060220809414),(579,9261364524272049627284),(581,495452590235639891),(590,122060287959238),(591,8560320688878397751429),(593,15101255887),(595,562979093835259945),(599,113263389139078),(606,981899629007347752),(609,1010196854899879905402200621122),(613,2474706541639984282934696663859250),(614,125358553464919),(616,127008962699430),(618,127008694296791),(629,140754603163870),(631,125909182669013),(638,139103657705574),(643,15089733919008555704326),(658,311992929939422362203222278210),(660,2150173131189781296628164591108116),(662,69827377635407),(666,32989308690452),(675,56629546967087),(686,1153045214564941969),(690,267426181646271479103239962668),(698,139103254085719),(699,69827377356839),(705,68726725288027),(709,1062977070777794724),(712,1071984270166614182),(714,1148553160346550451),(722,563009333559468052),(729,1071984270166769830),(736,103915861745684),(741,30225949706237499448532996),(743,69826236514351),(752,68726255394893),(753,572025878931587117),(754,13429788191944442740780),(767,1745049),(768,69827176529967),(771,752156666665238569),(774,131407076245678),(775,139654017433774),(793,572025878663061551),(798,140202632470741),(808,74357719596936202289545257),(827,103913848479794),(836,14496768148),(842,563010432802463792),(846,269902968640626434002379194434),(851,382838957635182617),(855,68726724976693),(861,4612172457768235868181),(863,262472306053458114634320543810),(865,247613700556247612757293187076),(870,1751936540138848260),(873,1787965337157812228),(875,1751958533056086060),(876,1823994134176776196),(878,1842008532686258180),(880,68723436593188),(882,3252489),(883,463924642386616327),(885,8265100695865148883040),(887,2535563671855448907461402672087084),(894,3350807),(897,3318043),(898,3350811),(900,5369077797),(905,3219749),(906,3252517),(907,144128933447737351),(912,3252519),(913,123709958062285),(915,3350823),(916,1769972931565568044),(917,50583239294995),(918,1783483730447679532),(920,1819512527466643500),(921,1842030525603495980),(925,3350833),(928,14794766178158820032578),(930,990909028627521669),(931,20605184110272661390041570891260182572),(937,16778748082),(945,262474421489161483201370275844),(946,3318085),(950,3252551),(954,14942340130748496445506),(955,224307217989731),(956,14610298737421724516418),(958,5704802357),(969,118761685926023),(970,123615875086315979421130761),(971,3318111),(975,756685010740740136),(984,963850593599782998),(987,1008886589873487968),(990,15503655084),(994,4575269945379467411493),(1008,1031448024491663570),(1016,1010196855047494392588351938626),(1025,486444288650321940),(1026,15053034108739421585474),(1028,4575269946479180365861),(1032,77380587498685011130130452),(1045,97317651882126),(1052,495452589698260999),(1063,127008962683044),(1069,2150098844208105591415719610859524),(1071,2150098844208105591415721020260358),(1078,76171329691790631067287748),(1080,140204713083100),(1095,17114833121),(1110,4575269945379467411500),(1119,69827377741886),(1120,436871705521209361),(1129,30830043577577798159613956),(1130,51682885394454),(1132,1153024871183433873),(1134,69827377725500),(1138,436871705521192977),(1143,119307280056404),(1146,17114267826),(1147,12415467544),(1149,14429913266),(1151,69827377872990),(1156,69827377872958),(1158,122060287959175),(1160,9224412471734738190498),(1162,972891881875234825),(1165,636377653753832155586510954692),(1166,626473226744986171454265884704),(1168,262470492037476332793191841836),(1175,1012666085185398941849200246788),(1179,3252503),(1184,1745043),(1186,101165338624135),(1191,17181409433),(1193,69825498669118),(1194,14161477798),(1195,140200082030758),(1197,69825901346878),(1199,12685000866),(1200,69825901404230),(1203,14429913251),(1206,118761551667348),(1209,76775054650741063498735752),(1214,2150190453584585897409895756611588),(1215,102266460979345),(1218,16980082875),(1222,16980336855),(1224,69825901387870),(1225,463926291520200745),(1229,454892702644117542),(1232,69827377856604),(1233,17181311037),(1234,1148555905367113890),(1238,1818811),(1239,1139531116745236676),(1248,563009333223923732),(1251,68725651431484),(1252,1148553160882610271),(1253,7674638260566366494760),(1257,382835108740366361),(1258,990895282383364229),(1259,9335097462319832473764),(1264,139102651064468),(1265,113809185407112),(1266,9445881522749001482414),(1267,8560320698775009263749),(1269,68727664844892),(1270,16980049969),(1275,9224480056518695886995),(1278,113260906021007),(1282,8560262142083107954821),(1286,495452589698629654),(1289,69827176489054),(1291,144296839149656700434263349706304727998468),(1292,140202431144134),(1293,1108004270018969747),(1294,118761685827731),(1298,140204511772897),(1299,60480052568102),(1300,33551491928950896100589612),(1301,139654017376430),(1302,846778996876394641),(1304,67627347927078),(1312,68726255288356),(1314,15503605935),(1315,127005942497455),(1321,1035944471051493460),(1323,69827377815646),(1325,307042076661112988414421516332),(1329,127005942497415),(1331,122057334734993),(1333,9445881522744840306863),(1337,1507367),(1341,14899675311),(1342,17181302937),(1343,990895283188695173),(1344,463926292795170823),(1347,684626311486185496),(1348,1134986279256465449),(1349,954842291477291049),(1352,140749837713553),(1356,22542404493329),(1359,4575224928077240352816),(1362,454896551270432809),(1365,563005482785480745),(1369,563009333827960868),(1371,53332018831392),(1374,2056358),(1375,563000534983155732),(1380,936845489248239625),(1382,12617973809),(1383,15053020599039849799746),(1388,3173137230899041058820),(1390,876592),(1398,17114218662),(1399,53332421550148),(1402,68724846075952),(1404,17114833111),(1406,123709823844559),(1411,1026918033095172228),(1420,1859768),(1422,8228184702364379390092),(1424,114361021636741),(1426,283753167957860360),(1428,463926293466570784),(1430,876624),(1431,135252481081510),(1432,14899863697),(1436,68726255534148),(1437,16913301571),(1439,16912310332),(1440,69827377799228),(1441,9298185950421410545724),(1444,563005485268770852),(1445,112711754195077),(1450,8389484636),(1454,486444287844851717),(1457,113811265822856),(1460,14899929301),(1462,68726725247027),(1463,15906668685),(1464,10847144908894574551076),(1465,123314344747336099095494722),(1466,56631425687559),(1468,382828510462550021),(1469,59380540940324),(1475,59380540940356),(1478,55531578957860),(1479,11732701255109542625326),(1480,14429864102),(1481,15503335559),(1483,572016533216993321),(1484,8523702366),(1500,15503909077),(1504,69826370846779),(1507,77380587606836832189563025),(1517,122408425186410819356295234),(1518,119688342092277903713206338),(1519,1004420928631717972),(1524,486444291670548557),(1525,1044953874564259973),(1528,1108004270019068111),(1529,1044953874766020741),(1530,972890232742617221),(1532,8523395679932774629508),(1533,4686036005155565740065),(1535,139654017458350),(1539,1643868844672458756),(1541,56631426162767),(1543,1148538315999994054),(1545,1783483730447704105),(1553,1148555360443613406),(1560,59380137852945),(1562,53332488167441),(1570,9076870068535266050214),(1572,441403896880578610),(1573,463893304023654407),(1574,52232909922324),(1581,69825297277007),(1587,14899675271),(1592,120960776315013),(1594,7248584771),(1596,69825498636355),(1603,55529833930793),(1611,140754603065569),(1614,70125593703468927250366550),(1615,1062977070777933988),(1623,81917643235378),(1624,139102651064525),(1625,53332622385169),(1632,69827377815614),(1637,118759605084295),(1640,17114833109),(1644,15089828501747556081668),(1645,7969952820925654245509),(1646,9335097462319832506541),(1662,127005942497446),(1663,572025877991931983),(1666,10847149439983603220486),(1674,1360025),(1675,113259966496911),(1678,101165338624145),(1681,563000534513369133),(1688,68726255484964),(1693,125908511531156),(1694,17114218649),(1697,122604070322279),(1699,572025879535558743),(1713,5369094183),(1725,1022438075987951764),(1729,19948751844240868136501252),(1733,572017632325853246),(1734,1008926177124515936),(1735,262470492037476332790507159556),(1738,60480052158502),(1740,122060287959187),(1741,454892702778335252),(1746,262472305979671137239970709570),(1749,140754602959001),(1750,69827176529999),(1753,119687567288493311217205314),(1756,3726656680787848798228),(1757,262472305868950137102397882384),(1762,563003285440184340),(1763,60479649480721),(1764,572025878663061566),(1772,17614360175953655691944139750933315588),(1780,108308070047764),(1789,55531914371117),(1792,2150190453584401461496005454520324),(1793,2576128492272046993798198600974340),(1796,16510288035),(1801,563006585048571945),(1802,69827377856572),(1804,1328598175166021636),(1806,572010485164728400),(1807,382843355748802585),(1815,572024229798355023),(1820,52232104304681),(1823,123709823836368),(1825,130857387729111),(1827,69825297096763),(1834,477416199010238508)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2755311 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe1407980ff05fd 0x20ec04880d30aa2 0x20f4019883317f6 0xfc01d882d0826) (w 0x52048c0130fba 0xbf40b6897f0cfa 0x391c3e240158ff2 0x5407f805f02a2)) (q (w 0x154430889a11076 0x20b40c387bf106e 0x4c3ee803f0076 0x104c41e80910bf6) (w 0x188c0d4828a802b 0x20cc03f80a30afe 0x28e01d882d0066 0x28c17e84330f3d))) (q (q (w 0x2dcc41d873b064a 0x542a984d909c6 0x1efc11d8829106e 0xec41687f9030e) (w 0x17e400987dd007e 0x104c41e80910bf6 0xa4407589ca802b 0x76404f817902ee)) (q (w 0xc944c6841b097a 0x153421489eb1076 0x17c400a85110d56 0x61c3df80ed0122) (w 0xcc41987f9007e 0x104c41e80130fba 0x141413b883a8027 0x56019883309b2)))) (q (q (q (w 0x20d426a83291c7d 0x20ec2ea81b10be6 0x20dc00a83bd0d92 0x20f401988331052) (w 0x4e00988310826 0x6f200ac10106b9 0x2212009c03b0026 0xf0c4498005001e)) (q (w 0xee17980128067 0x103201fcb6f02ed 0x24629685fd0a3e 0x40a051c2a10025) (w 0x2a1c6e340d3934a 0x143e440d78f72 0x194c07140eb8f8e 0x3b636288711022))) (q (q (w 0x3b607684030835 0x3b407f80a5021d 0x6ca076ccd110ee 0x85400940f98552) (w 0x41e08582d08203 0x42e15489450045 0x41c1708b070629 0xa0c15483810216)) (q (w 0x41c01b814a820f 0xde08b844b0552 0x4a03ec07d0025 0xbdc5e041078422) (w 0xaf43168dfa8217 0x2e3a08ac7c5115a 0x14ec6c641178c52 0xce40fd411b8a82))))) (q (q (q (q (w 0x4761c484551962 0x148208fc05d0405 0x14143412f989a 0x5b60928394829b) (w 0xea208dc5310235 0x38241e9417585a6 0x3c600b80f08333 0xc0a0d4c65305c9)) (q (w 0x26406841b38692 0x6f6131843a81a3 0x53a00ec5fb0039 0xde4048414f8a7a) (w 0xae07e802a8123 0x74a07ec6850329 0xa4c009419583d6 0x766146801283a7))) (q (q (w 0x4a0f5c2970025 0x16f400941ff8b72 0x83e2dd80128403 0x4a108c2e70025) (w 0x24c009421585da 0x25604a80128127 0x4a044c0890025 0x1e40094085810a)) (q (w 0x206040801280f3 0x4a0dbc1b70025 0x77c00941d783ae 0x7760ee801283bf) (w 0x4a0dac1b50025 0x23400941bb8376 0x76e0ed8012811b 0x79a009c2130025)))) (q (q (q (w 0x7a40e341e783d2 0x70e0f481c2838f 0x70a0f4c1e90b7d 0x70e2c6858704aa) (w 0x84e33381dd0b61 0x8760d2826f1005 0x89e0ee821105a9 0xcec11dc1d712bd)) (q (w 0x8f6108896705aa 0x3952120c6590b1d 0x289c453424386aa 0x50401482bc8497) (w 0x18bc361425581f6 0x11bc1f3836084b3 0xa0e4a0802284c7 0xb3a143c1eb0675))) (q (q (w 0x25fc5a5428d85a6 0x26b40f289fd0046 0xa4e20e81850902 0x2e4432783870909) (w 0x1cac36c42978526 0x83449042a18656 0x19b4272851b0a96 0x6ec1b680108553)) (q (w 0x774108895685a3 0xb86298887685bb 0x1a22172c0af03cd 0x35ec120410d821a) (w 0x1fcc00787e485cf 0x6562ea819485db 0x10641ee8bf30045 0x390c2db85710322)))))) (q (q (q (q (q (w 0x22720c8c3870cca 0xbc6407819504f2 0x1d541308613022d 0x47c39882290db2) (w 0x18a414f829d1bf6 0x544018233057e 0x217407f89d300fe 0xbc203fc1a51132)) (q (w 0x1fe03f88790952 0x18045c682230e61 0x9dc5a0830b0466 0x227433685d50456) (w 0x217403f888706de 0x50203fc1a51132 0x31c208bc05100aa 0x13dc0b2422b887a))) (q (q (w 0x5961cd822b181e 0x203c0b2839b1b19 0x25401d815482cb 0x70444a81950232) (w 0x25b40b2836f113a 0x34ec43c41658232 0x29a178c0f301fe 0x16ca053c5970b36)) (q (w 0x34520efc38b03be 0x6ec4f342f383b6 0x54a17bc1ff0ae2 0xea0a9c03b012a) (w 0x70444a8155032a 0x15d444e4155806e 0xb540eb823885fb 0x552181c8f50556)))) (q (q (q (w 0x23bc04a8ccb0dd6 0x21e4244836f113a 0x8a0aac03b000a 0x37640128ccb021a) (w 0x6942f182a30dc2 0x70444a856d1502 0x19b409a889911de 0xdbc44e800510f2)) (q (w 0xba401b81550912 0x77401d82d4821b 0x706086889702ab 0x43444b8667063d) (w 0x1bac031814a863f 0xb540e681e503ea 0xc7c0d2810d112e 0x7060e0800510f2))) (q (q (w 0xab43db81bf0795 0x1ef40e088950c76 0x43444b82d503ca 0x43444b866705b2) (w 0x12dc0b2410d85d2 0x266a0b2c879006e 0x70613f820704ce 0x14d2133c2ad1a79)) (q (w 0x9441e442d98616 0x9461e885db0dc2 0x43444f800502c9 0x5963318b2e821b) (w 0xc7e0ee81ff088d 0x2600480f510b5 0x7220f7c51903dd 0xcae2f581bf06e2))))) (q (q (q (q (w 0x197c16e86491449 0xb9605a82e4866f 0x72e29b84b30395 0x1f603e80890045) (w 0x22633185431845 0x37219cc10d110d 0xe4401040dd847e 0x13046244349883a)) (q (w 0x27c059802086bb 0x34a059c37501b2 0xcec13d81d303b2 0x100c192833c81a7) (w 0x23ea06cc6c50cf2 0x7640b7435f8b2a 0x854225833b03a6 0x844023416f802e))) (q (q (w 0x13943468564808f 0x3640c5421589ba 0xb540ed846086cb 0xdc604a803b0296) (w 0x37121bac20105a1 0x4a1bcc4e3138e 0x279435c81d904ea 0xe9213ac6c50cf2)) (q (w 0x1444343818882 0x6d40b283be870b 0x16742c581cd085e 0x1a3c51485d30b3e) (w 0x189c315844d01aa 0x3714185830d06b2 0x596271837908e2 0x24c143823b0025)))) (q (q (q (w 0xd7a0dac21103d6 0x84411dc6630a86 0xcf42e08a6a850f 0x1b1433c840313ca) (w 0x3cc0b2433d8cc6 0x9d4011818b05a2 0x5c04a826705e6 0xe143be82110cc6)) (q (w 0xa1c002888b111a 0xcf40c540958402 0x2543f380ff02ca 0x1df410880170402) (w 0x14445888d070a 0xadc2364095850e 0x17545a486970c4e 0xd94002826b13d6))) (q (q (w 0x198c00280951112 0x25614383850422 0x2540b2c0050085 0x51204ac16f050e) (w 0x9a133c13f0f2a 0x3ec07a8cd90e2e 0x1f940c383b904ce 0x1f1c143887706e2)) (q (w 0x5c06c81b51106 0x25443c885510fe 0x9e10082110cc6 0x9c023c663008d) (w 0xc240694027802e 0x6cc27284310d2e 0xffc5bd8583006a 0x220c43b85d51672))))))) (q (q (q (q (q (q (w 0x198c10880d90476 0x15b443f801710f2 0x25443e802710f6 0x9e0b78017008e) (w 0xd616e864d0425 0x59c04681d30025 0x16441c586050046 0xe3c4aa864d055a)) (q (w 0x8440ee82dd006a 0x9c009c017041e 0x25607f85a4806b 0x34e040808d0045) (w 0x11c2023c017008d 0x3b206cc2bd0586 0x59e01a800515f2 0x8c05d83a11b31))) (q (q (w 0xd420b7c08700f6 0x6d62ed862b089a 0x27f205ac0b503cd 0x10740c28abd05ca) (w 0x150c01a80898112 0x32bc4bf808a8427 0x34f468e829b0556 0x40a045c2e9002e)) (q (w 0x19243e48289086a 0x198c01a8d3d0116 0x1cac18681b48117 0x25402f82d91b8a) (w 0x22c3f380ff0342 0x59c109818b09c6 0xd4002809b0efa 0x6d617482728343)))) (q (q (q (w 0x68444585430111 0xe120d0c035000a 0x2220d0c1a10426 0x84e0d080350a5e) (w 0x68610981650341 0x2e4430182930041 0x2864323864f0d82 0x5c2a18387090a)) (q (w 0x22a109c1a10cbe 0x62c002888709c6 0x362045c21302ce 0x174c444862f0b6e) (w 0x138c04a82331b8a 0x1f9c07f81670316 0x140d088870116 0x84c0b28213006a))) (q (q (w 0x17946038aee8117 0x186c216824714b6 0x185c1ea40d98c42 0x113427185a508e2) (w 0xb3a0b2c42d1b8a 0xc62090c12114fe 0x192077c44b01de 0xa5c1a4408b8116)) (q (w 0x5c3548bdf0112 0x220a044c0350116 0xaea052c08b014a 0x19c0368511020a) (w 0x7dc0c281030d1a 0x2a2c68b84351862 0x21dc01a88790f8e 0x73414d81350112))))) (q (q (q (q (w 0x34f432481571a2a 0x28b2033c08b0cc6 0xaac0338d1d0cee 0x2941748d3d0536) (w 0x9c411b4067802e 0x63c20186c50c1a 0x22443b806705f6 0xfcc1dc406d8116)) (q (w 0x2bb405a817c814b 0x2fd401182ad02be 0x5a401083530726 0x2b2205ac663029e) (w 0x257c12781f7052a 0x57c5768a45039a 0x40e01a8017055a 0x16a44bf82ab15d9))) (q (q (w 0x11045f58bf51642 0xfe40a481f4820b 0x36c0bb824f00c6 0x291413d81cd12be) (w 0xab40af810315da 0x27c22081050046 0x2e4c00b83910042 0xd404480b50706)) (q (w 0x220c05281870f8e 0x19c3f284bb00da 0xd443c885510fe 0x194044808b10ee) (w 0x22c441888f00c7 0x18c3638daa80cb 0x892033c08b0fca 0x194275855d0cd6)))) (q (q (q (w 0x2362036c0630d8e 0x13ac03686810612 0x1b603186c7002e 0x159c0e483a70b11) (w 0x21ec21585d3033a 0x81c310861b1532 0x191403685f10f8e 0x14dc5128c970c6a)) (q (w 0x18c03286630d8e 0x19603380350116 0x194545853700d9 0xd60458063006a) (w 0x18e03c80850045 0x23410081bb0201 0x3694691892080cb 0x1b61f4855a80cf))) (q (q (w 0x1e62a1863d0069 0x2260e981d90331 0xaf2045c10b1159 0x90a05ac2bb1012) (w 0x57c09440db85b2 0x40e14086208203 0x1a92082c3b51109 0x19f40b0821b007e)) (q (w 0x26404280e4807f 0xb12042c0170e8a 0x22411e40e58bf6 0x1cb2044c2110cd2) (w 0xa42085c30b061a 0x20ac06780b7011e 0x8ac01140b7802e 0x19a44a0879317e2)))))) (q (q (q (q (q (w 0x42067c4a908aa 0x2341ba40118376 0x4d600b82388253 0x257a0a4c0171349) (w 0x5c4bf414f802e 0x59e00b831682af 0x28b20c7c01703f5 0x5c54841a1802e)) (q (w 0x72600b89108377 0x8120fdc017178d 0x5c10f4205802e 0x84e00b8a66840f) (w 0xa4210fc01717f1 0x5c1fa4225802e 0x8de00b82788457 0xc0a08ec0170239))) (q (q (w 0x128c2574017802e 0x14c40c0890d0e46 0x6f40fb4239895a 0x350c1d5423b839e) (w 0x25f4157423d8be6 0x636111818c8487 0x764523806504b5 0x83c2b883e1000e)) (q (w 0x4d2003c66703ba 0x82c42f406582c2 0x22fc1f78e5482c3 0x18d424342238a3a) (w 0x52419581c2848f 0x7fc2d741498c6a 0x1c5a0ffc57103ba 0x1ac36c424f830e)))) (q (q (q (w 0x9ae030828284b7 0xd0c19f81d9029d 0x9ce0e9813484e3 0x9d64a78a7d029d) (w 0xec4a0807d0295 0x1b1c0e5407d8232 0x52e0ed82d48233 0x72e4d7831b0041)) (q (w 0x76e4a0814b0045 0x7ac042806301a1 0x21604281da80c7 0x18e4a0806303b5) (w 0x65c098812d0da5 0x1cb41e8868f16da 0x144c052854d035a 0x1534171876281a3))) (q (q (w 0x1aec559419789ca 0xa067008aa484f3 0x1dd2053c511014d 0x1cc427284dd1b5a) (w 0x19b418582770baa 0x8fe11f83b68507 0xa1e2fc851b0d61 0x1da0ffc66703fd)) (q (w 0x2c9410142918c9e 0x844031429384fe 0x22ba14ac7cf00c7 0x3c076429789fa) (w 0x66c0d642af80f2 0xa44088419b85b2 0x1da148c47f08fa 0x11fc14881110c76))))) (q (q (q (q (w 0xa46668889080ef 0x37606e8709057d 0xafa161c77d10a9 0x220a122c1c5048a) (w 0x10bc2cf42c5801a 0x18b414e82cf8b3a 0x2242168c08b0576 0x8fc12242dd801a)) (q (w 0xb96045885e848b 0x1b4a122c5f30489 0x9ca179c72108e6 0xb5c19d82ab03b2) (w 0xc245a141d98422 0xd542a38e5484e7 0xaea16bc2d91982 0x1e4445407380e6))) (q (q (w 0x1e444843039162 0x77406043179176 0xc6e044888a8633 0x19b41d1857703ed) (w 0x17146a388988657 0x1abc34e81ac867b 0xd0e63c885c867f 0xd264438079113d)) (q (w 0x22fc3cb85fd025d 0x4be72a87311212 0xd4642c807910e5 0xcd6186833500e5) (w 0x217c15d862d16e9 0xa7c0148ad886bf 0xd9602682bb057e 0x188a1b8c13304a9)))) (q (q (q (w 0xcb409f4375959e 0x77433381d8865b 0xe0e16e888686f3 0x40a1c2c2c510f1) (w 0xc0994103886a 0x1d2c18882ba8713 0x80c4a987750c52 0x1d2110c22107da)) (q (w 0x153c3728145065a 0x2fa430c407597ba 0xcc44f43118bae 0xce18b838300f2) (w 0x83c26a83290665 0xcce0ff8889112a 0xe2e45480791111 0x821b8c00306e1))) (q (q (w 0xe3e2a0853b12da 0x21643be8bb910a9 0x18a405a439190ca 0xe5650e81908727) (w 0xbf21cdc9f70045 0x278443e439f8232 0x32721d0c0f301fe 0x89c14b43a5833a)) (q (w 0x150459843a78112 0x89458e816e8753 0x110404f822b02ee 0x26341d4841b0042) (w 0x225c47287cf064a 0xe861d083a7001a 0x18a414e82870e8d 0x366c6dc83ab857e)))))))) (q (q (q (q (q (q (q (w 0x15040c243b5834a 0xede721816b084e 0xb0c3e383b50f99 0x5dc59083c68777) (w 0x8401f809f02ae 0x2e4c1d483810836 0x1e44c683b70776 0x106a01fc8e5064a)) (q (w 0x1f1c5c983fd0752 0xedc43d81a51532 0x3cc07f832500f2 0xfe244809b007e) (w 0x8c1b6828f0795 0xf8420c84230176 0x194c72185b702d6 0x3403f88950ae2))) (q (q (w 0x2ee401f838700f2 0x181a006c3a70742 0xa744568b9104fe 0x6946cd82bf0536) (w 0x221407f83b70716 0x122403c809b1772 0x12241d3800d0606 0x9840378e18801b)) (q (w 0x85c14281f916e2 0x120c5dc82c3033e 0x341d383a1033e 0x1bc03488d2801b) (w 0xa140fc81f30906 0x229a01fc19f042e 0x22cc03c83b7076a 0x2ee444180ff10de)))) (q (q (q (w 0x1f5210bc489062e 0x36e454c84d90036 0x28740c888a7034a 0x1e410b889d095a) (w 0x2ee444180ff070e 0xfc00683a7115e 0x3600683a710de 0x61c14484350199)) (q (w 0x142c1bf401b80e2 0x21dc47287c9064a 0x5e404b801a819b 0x142c00dc37f0f92) (w 0x21dc06680f3064a 0x3414b82fb0706 0xab40e44097874e 0x275c0fd80230d32))) (q (q (w 0x194c2db83cb075a 0x6740d288890ae2 0x17a066cb93064a 0x64607f82bd0756) (w 0x222426c8de90351 0x6440ce81a5019a 0x25c07f88e50f92 0x21641d38383007e)) (q (w 0x3414b82fb111a 0xbec0768892807f 0x3414b83a7007e 0xe04047822a807f) (w 0x264043817313c6 0x2e4c4a081110046 0x62c65987d5012f 0x3444882970a32))))) (q (q (q (q (w 0xbe41974099807e 0xd8c55e80cd8042 0x9ac57e807703ca 0xa5c0c584ff0966) (w 0x34448809905fa 0x145c4024077807e 0x32cc61a8c3107e6 0x21bc3ea82cd1512)) (q (w 0xe9c006803f1122 0xfc0c58297012e 0x22440c5839f001a 0xfc03b88bb001a) (w 0x17cc12282d0801b 0x151c08b837c807f 0x10c42168221049a 0x26c122803f084a))) (q (q (w 0x266148889280ef 0x10d413d802d1239 0x1f241a2833b06d6 0x142c192808503b6) (w 0x195442c807701e6 0x264044800d0422 0x3fc03b402d8112 0xb401a88770582)) (q (w 0xb6006808910b2 0xb0428c821103d9 0xb4244800f006a 0x58c010402d801a) (w 0x2bc05b8b6302fa 0x1de1cc835300f6 0x1dc3e482891b8d 0x224c2f9850b064a)))) (q (q (q (w 0x3400782af046e 0x2c840804085805a 0x27c0bc822502ee 0xe041d4841b0042) (w 0x371a04cc98d064a 0x17cc04c87c71516 0x27e006802d010a 0x18b40f880d90575)) (q (w 0x17cc0228ab7028a 0x1160d181a501fe 0x9fc212843101b1 0x284a06cc5f30116) (w 0xaec0a886290a9a 0x6940d1804501b2 0x11607f82450322 0x122404d82c3013e))) (q (q (w 0x27e006802d010a 0x366161804510ed 0xf7c50981cf0725 0xffc0f18d8b05c6) (w 0x14640f7835b080e 0x3662f982c301b2 0x1f5a076c14d0135 0x221407f88e50132)) (q (w 0xb40428035013e 0x27c06c82c0813f 0xb4042803501da 0xd4160402d801a) (w 0x46c08e849c810b 0x274a04fccb10952 0x36607f8259056a 0x1d9415080e704c5)))))) (q (q (q (q (q (w 0x36438887190d9a 0xf9429440d981fe 0x173c35b86251816 0x6f402e811f084a) (w 0x3fc24485f3007e 0x122404d809f070a 0x1400782c48203 0xe12088c36f0706)) (q (w 0x44404f81010efa 0x1d940418230813f 0x47a041c7311caa 0xb92080c1cf1462) (w 0x17cc000806f0476 0x20c70f411b848a 0x402041c0ed0116 0x1a9c04141018be6))) (q (q (w 0x91408d81010116 0xe1407680ff0be6 0x444244809f046e 0xafc14e81148107) (w 0x3b404181a51b36 0x44411b838501fe 0xcc22f809f0202 0x2252019c1110912)) (q (w 0x4ac12d408385e2 0x27e09f8145065a 0x514015804d01b1 0x221206cc0ff027e) (w 0x3b603c889f082e 0xb6006802d0065 0xce01680cf1105 0x19d41eb8245085d)))) (q (q (q (w 0x256c0bd899107be 0x101c1ff81e31426 0x7bc459886f06b6 0xcc448851905c6) (w 0x2d208ac00d005a 0x46c12281cf1c02 0x22cc28c835b12b6 0x78c1ef40b590de)) (q (w 0xb8c0f7840707fe 0x224408a80b50a32 0xb4459886f0066 0x2240c54033801a) (w 0x2d6016803308c6 0x21bc45980050089 0xb40068033016a 0x11610881da8067))) (q (q (w 0x2d644e806180c2 0x4562f9824505c9 0x3cc10c82470199 0x20e427f8afd022a) (w 0x40425988b30be6 0x105c44880b510de 0xcc0068883113a 0x2a7c35b40b5805a)) (q (w 0xfc23681bd00ba 0x21bc33485f30306 0x62c25680ff1166 0x50201fc89d08c6) (w 0x454045806906be 0x22cc07f85f3048a 0x2d401f810110de 0xce016800d0066))))) (q (q (q (q (w 0x1b41f383eb170d 0x1f541668435186a 0x4a403183ff114e 0x22cc43780450246) (w 0xc5c45d8035000a 0xfe016800d0066 0xfc02ec1191139 0xb401988bb006a)) (q (w 0x1dc0b4808e807f 0x21bc42f830900db 0x123a047c0351166 0x1bc2cd86d31b66) (w 0x7cc218823f0c5e 0x120c15f82bd03f2 0x23c0cf81c501ba 0x1f5410588b310de))) (q (q (w 0x674120408f91ca 0x15ac0f985d306d2 0xc0413f861b0496 0xd404781cf0bee) (w 0xa2421a80ca811f 0x2ca05ac071030e 0x1ee590802300f6 0x2d43ea838102ae)) (q (w 0x1ba439880ad05ea 0x22cc43783470db2 0x2f2056c0f501f6 0xb340ce88a7010e) (w 0x1046258a810046 0xfac31140878096 0xe5c56787790ab6 0xa140fc813d0272)))) (q (q (q (w 0x22cc1ff80ad033e 0x3ec07a86d30a0e 0x40c05540ad90de 0x73c2fb827f04da) (w 0x1d4419883ff015a 0x250404383470dd2 0xd4437808f07ee 0xc5c006803f1176)) (q (w 0xd402e802d0066 0x3601680331176 0xb6365821104e1 0x3435485490d0a) (w 0x7415489a08067 0xfe48488bf12a6 0xcb409f89370711 0x40c2a78bdd00ea))) (q (q (w 0x17ec10683e311fe 0xb64336803f1caa 0x21da02ec09b06aa 0xe3c5b440758112) (w 0x89c18140878952 0x93c283408f8066 0x61c1dc8cd904ce 0x21f40228025052a)) (q (w 0x2ae00288ab10ca 0x4c01c8211020d 0x140ee894101a6 0xcc04780ab041e) (w 0xd44424039801a 0x23c00280390157 0x80464f40338066 0xcc22f805c8073))))))) (q (q (q (q (q (q (w 0x1440a1405d801a 0x10942a3854f00aa 0x1b4c0d786e11caa 0x2f6c5ee85d50e32) (w 0xc1422f83e30362 0x19b42f98cc11426 0x26c02e80fb01ea 0x1d2028c00d0066)) (q (w 0x2ca4292405581fe 0x30d4659838b09ba 0x48c094818701c2 0xd403181db0f92) (w 0xd4434280891126 0x3404d80510422 0x137446e40518066 0x141c36983c90216))) (q (q (w 0x22fc08980db01f6 0xcf4319851905c6 0x19b40f78c791c5e 0x97c34a405d8a92) (w 0x17dc246859f0aae 0xc3431687331a0a 0x336401482bf057a 0x4fc0a2832d0e4e)) (q (w 0x130a014c2d90772 0xb8c0ac408f89ca 0x144c228866f0992 0x2b41e88374815b) (w 0x1c0c39a828b011e 0x2ce39987310dae 0x8546b18d950575 0x2f62fb82d90aa2)))) (q (q (q (w 0x9540a080e91b05 0x168c2cf848d0c5a 0x61c2a7848b1ac6 0x112065c5f71072) (w 0xb8c012c6d3004a 0x1de4380815d0196 0xffc00280ab0e82 0x1bfa065c5f71072)) (q (w 0x144c05682e3004a 0x1402e80ab0196 0x2cc05e85f71072 0xa41ff82d9030e) (w 0x176c2188618804b 0xffc05985f7004a 0x144014818705b2 0x3419a800d0066))) (q (q (w 0xdec31586e6804b 0x3364283892f0286 0xa607a80fb0772 0xe5c2a681970929) (w 0x141c3f887628197 0x3d407d8839141a 0x3360148137072e 0x2cc1e8830d0d2d)) (q (w 0x32c0d680cd0bee 0xa40c38137072e 0xffc006802501f6 0x1682012c03300a2) (w 0x21cc1a6859d014e 0x174012834b069e 0x96006803300a2 0x75c01e81d300c9))))) (q (q (q (q (w 0x198c0ec80450676 0x22dc10884d90612 0x1a140128b55167e 0x144002805d0156) (w 0xb2012c00d0066 0xa6006868504d6 0x77c01486ef00e9 0x6c42f8831b041e)) (q (w 0xd943468dad0c02 0x95c19a866d0d52 0x4fc0068391009a 0x2ee41d24029828a) (w 0xc6c2418075041e 0x1f22019c39115b2 0xc6c03a8bb900c6 0x9dc06c803300d6))) (q (q (w 0x4fc0a2804d0052 0x224a014c391001a 0x3b405588870232 0xf61fd821e8067) (w 0x135425683870a62 0x118c01a889f1126 0x136181820f0066 0xb2014c0250052)) (q (w 0x134354868500c2 0x9ba028c00d004a 0x14b430f80c9005e 0x23fc1348c4d0a42) (w 0xe8c2fd82030312 0x1c4c394879b0e16 0x4cc37a86fd126e 0x400a802b0282)))) (q (q (q (w 0xb6419a866d0006 0xd6427384708003 0x2ffc20083b30a52 0x36c12e8a2b0c1e) (w 0x1aa42f8890911fe 0x83c02683910666 0x100412e80be8007 0x23fc35f80db0a22)) (q (w 0x137c07284e71212 0x20404982d9066a 0xe4402683270006 0x176c2e540038636) (w 0xc4d0805f08e2 0x14403a8001064e 0x13400683350722 0x21f2000c029004a))) (q (q (w 0x21e2001c88b082e 0xa644b88871772 0xe1c25682e10079 0x82015c41709aa) (w 0x2bf41238019034e 0x6627f84b30432 0xc107802b10ee 0x3cc07f80250052)) (q (w 0xdc40d740018002 0x1dcc15e87130dfa 0xf5c1be862d0ed6 0xb5c06d8409022e) (w 0x6c42ea8cc1066a 0x224a001c45f0be6 0xcc23180350112 0x105c04140038006)))))) (q (q (q (q (q (w 0x8403088868043 0x117c0d885d500aa 0x3401280030be6 0xc07f80330002) (w 0x6012800d0002 0x2282001c227112d 0x21f2010c039044e 0x174c0ce8021044e)) (q (w 0x1b4a010c2bf1c2a 0x30c0a0812d0256 0x1cd4311828b013e 0x1cc439686d70bc2) (w 0x8b46d686011b4a 0xb6419a85d504ee 0xde443e40298cda 0xa401080610612))) (q (q (w 0x1419a82d90446 0x8403082c28043 0x4c44f40218006 0x1840554029912e) (w 0x860108029000a 0x8441bc800704e5 0x1aa4001801910fa 0x8407f80f30d0a)) (q (w 0xe00680250002 0xc05580190051 0x401080ff01e6 0x56a001c00d004a) (w 0xf5c246862d04aa 0x1c54283873305ae 0x17543bc83c904ae 0x117c0d883e31072)))) (q (q (q (w 0x78c2f98a57060a 0x1e048866d1982 0x2dec0ce80a1002d 0x48c09488950baa) (w 0x844022808d06d6 0x140558685113e 0x140558061000e 0x340008003000e)) (q (w 0x10ac5964001804a 0x270426c8e3f0007 0x223420b887f01fe 0xc2b040078b86) (w 0x2d545cc84d90a22 0x21fc2598119116e 0x444c8007000a 0x752000c025001a))) (q (q (w 0x3cc00c40038a0e 0x284c2db888a800f 0x5c41ce851100b6 0x13bc32c832909fe) (w 0x19b40ca888906d2 0x105c00680010966 0x861c38394802f 0x4bc1f18e390a51)) (q (w 0x1df433685f314ae 0x9604d82d9066a 0x5e00b82390085 0x1a41f184150b45) (w 0xcac2fd82651116 0xfc3e48e55012e 0x216444388e5050e 0xb6419a809b0cda))))) (q (q (q (q (w 0x39c16b84ca8053 0x1b4c09f837d053e 0x14545ee854f0eda 0x1bc03488ff07c6) (w 0x395419585fb041a 0xb6419a809b007e 0xae33682870466 0xa0a014c0cf0051)) (q (w 0x19b41828aab0382 0xe672a803e805f 0x13640ce85d305cd 0xf60d686e10d5e) (w 0x1a447f83e31c05 0xf401c832b0bf6 0x221c017888906d2 0x19b4182809b10b2))) (q (q (w 0x3cc07d80f5019e 0x3fc10e40298052 0x941db8896807f 0x21e407f803f112a) (w 0x9601486a9110e 0x7dc3e3827b0411 0x1a40e88023016a 0x57c0b180a90096)) (q (w 0x1de40c081850da6 0x295c1f185110a2a 0x21ec1db887d14a6 0x3fc07d80f510ee) (w 0x94143802f0056 0xb0c33686a90136 0x5c00680010052 0x1b6403782f2802f)))) (q (q (q (w 0x1cb466087770546 0xb6406d87310e66 0x9633683050416 0x147c03883e31b75) (w 0xfbc14985fb041a 0xc1416c8223004a 0x65400380258cda 0x70a003c4b30a92)) (q (w 0x213c2b885b7140a 0xca422f88650053 0x21841b484ef0cb2 0x1e00384b3190e) (w 0x136428880f10189 0x1e0038b551732 0x19a012c2330049 0xacc5c68dad0446))) (q (q (w 0x7042ea82770616 0x142a48aab034a 0xc4a015c66d060a 0x15c42db81890512) (w 0x7403480410cce 0x242438386d314a6 0x88c72a86d70e5a 0x76002887f0a92)) (q (w 0x12e28f8c5b19fd 0x176c0f1818d06b9 0xa740d686af067e 0x13602580050a92) (w 0x17ec03483e31b1d 0x134111801d0526 0x3ec07a802b10f6 0x21fc1618549004a))))))))) (q (q (q (q (q (q (q (w 0x12c3368305000a 0xadc1e74007800e 0x1c1c3698e150082 0xc1436b872d07a2) (w 0x3d407d804b0cda 0x17ec0348002803b 0xe111801d0526 0x340008007002d)) (q (w 0xda401e8002800f 0x19b4182807f112a 0x3cc00288790096 0xcf40128343067a) (w 0x184c1ed40038686 0x1abc1cb849504a2 0xe41718137027a 0x351c28c8dc901b6))) (q (q (w 0xcf400180a50c66 0xd0c025866d060a 0x40068017000e 0xd411c82c08007) (w 0x1524001803308c6 0x5e1f383cc800f 0x2904085827901f6 0x6940e085d50466)) (q (w 0x7f4181401d9556 0x1374316829f109e 0xaec0ce81a30bb6 0xcd416c8073157e) (w 0x961a880b9057e 0x16dc0c9814f0035 0x18b4027401b810e 0x28a4518859f01fa)))) (q (q (q (w 0x35ec00d830312fa 0x2e426c84e509ba 0x21c449836906a2 0x213c12183028037) (w 0xf1433785db033a 0x2e400d86930d2e 0xf407a80fb06a2 0x6e1b4802501e6)) (q (w 0x9625386290609 0x1b43e4401b8036 0x2394015c0cf1126 0x2a6401540338612) (w 0x6c1848033056e 0x2e4231801d0716 0x1b5c01883028037 0x162c0b2875d0b6e))) (q (q (w 0x6740d1835906c2 0x11c42e985db0716 0x25401f805f035a 0xd4442810501fe) (w 0x1c1a480250036 0x400686850172 0x46445440078006 0x193c02c82de8037)) (q (w 0x13fc3f0839d0c82 0xda427786590652 0x425981950036 0xc00380050156) (w 0xd4153401b801a 0x3cc01e897c8057 0x38040e782bb0012 0x6740d1884f112e))))) (q (q (q (q (w 0x1c41448a9903ee 0x261b4885d004a 0x1d4a018c38100f5 0xc40ab86810556) (w 0x1f2c019c3f71282 0x285c44b40098012 0x68c15b884f0282 0xa2454c81f7033a)) (q (w 0xc2c01987cb00e2 0x217444f88950012 0xd02004c0250056 0xec405b8973029e) (w 0x2940c387d71282 0x122434288730d96 0xac231801d0012 0x4dc2a688d48073))) (q (q (w 0xfe15f82b9078a 0x33406586130d2d 0x9413f8161026e 0x106052803f0346) (w 0x9455f80bd02c1 0xcc3e6404d814a 0x1f3c0a78076809f 0x58402684d904ba)) (q (w 0x2940c38025157e 0x94020827c809b 0x106052803f0346 0x104028c0330f9d) (w 0x3cc07a813d007a 0x213c1b48187009a 0x13c052803f033a 0x2401c80a5030e)))) (q (q (q (w 0x6c0158463003a 0x3400080070006 0x61405480b4807f 0xd3401985110f86) (w 0x74004803f0083 0x6c01c802b08c6 0x340008003000e 0x1a3c05683d0807f)) (q (w 0x1ccc114808f0e02 0x94314862d0602 0x304c0fb404d87fe 0x50409586d312fa) (w 0x2b3c57a40558416 0x114c07440598792 0x16438286dd02ba 0x1540f8813b072e))) (q (q (w 0xffc0268131057a 0x125428b80d0809b 0x9fc4be814700ae 0x4dc09e81f903ea) (w 0x15607d80f5056e 0x15e0fc82f31825 0x15c037813b083d 0x82c24182bd0c5e)) (q (w 0x674427805080af 0x82c026818700ae 0x13c02a80a5004a 0xc2c01c80a5030e) (w 0x74004803f004a 0xc00d802b08c6 0x1040068001000e 0x118c00e80090072)))))) (q (q (q (q (q (w 0x1c001801b0056 0xc2004c00d0002 0x9ec0bf87d107ee 0x2b7406284d9086a) (w 0x22645aa88b7165a 0x6c015800d0012 0x60008003000e 0xe00080890fcd)) (q (w 0x19641f082350735 0x7fc18f82f709de 0x1e333820f0ae2 0x6c42f888f71889) (w 0x1aa400387eb0baa 0x43c00787ef0016 0xc00282ed0912 0x7743338001041e))) (q (q (w 0x1c19b87f4800f 0xf5c16740078002 0x19642c3819b0ad6 0x17543f5820106d2) (w 0x17cc18281b10ba6 0x1fbc0058cc10cda 0xbb4244810f0966 0x400387ed000a)) (q (w 0x11c3fa40078006 0x43f48001000e 0xc6400987f4800f 0x1c0008003041e) (w 0x154c2f889c88013 0x1394218831101aa 0x15fc2c181ab0366 0x1fbc2b685d5018e)))) (q (q (q (w 0x42006c6630002 0xda4022808d0246 0x1a1400687eb0402 0x1fd400287e507fe) (w 0x1c00487ed0782 0xbb2003c0010006 0xc0038009800a 0x2c19340038002)) (q (w 0x1fb2003c0010fde 0x1c3f58021047a 0x403c87f50cda 0x1c1e187f2800f) (w 0x425684170fca 0xa2003c0010fd2 0x13bc194865906d2 0xc25981950fd6))) (q (q (w 0x1c08787e70012 0x151a006c0010fd2 0x330472a8293122a 0xca401287ef0cda) (w 0x1fac1b4819b09de 0xc3f38009032a 0x1fa4003810f0966 0x36000800d0fda)) (q (w 0x43c00681190fe9 0x1e00080070fd2 0x2ec0b7849f0045 0x10640f2842301ae) (w 0x390c268816b0be2 0x1e400383870b6e 0x268a006c0030002 0x1f9411781b902ae))))) (q (q (q (q (w 0x144406b8b690426 0x343f68a130be6 0x19b42a486850d96 0x1fbc005802f0fd6) (w 0x1e43fa80070006 0xc8c2da400f8002 0x35c4cd85f1039a 0xe1c3348099150e)) (q (w 0x3c3f982370006 0xeba008c001000e 0x4e25489af0702 0x1f9400a808b0501) (w 0xd641bb80d70026 0x25842f983010b3e 0x7a42b684431326 0x2c3f580110fda))) (q (q (w 0x1e43fa80070fde 0x400787f30006 0xe0466d80228023 0x26bc0e5818f1436) (w 0x2642548cb106d2 0x343f685f301ae 0xc03c87f5000e 0x3c3f986690022)) (q (w 0x3600087e70002 0x23c32886151c39 0x351c3f587330be2 0x2c017804b0c66) (w 0x1b8401280070fde 0xc00287e50816 0x3e000800d0012 0x42c4018b5d002d)))) (q (q (q (w 0x175452081c11a62 0x400487ef1556 0x46001800d000a 0x52409a82eb0ea5) (w 0x161c0e181bf07f2 0x1964427819310da 0x1fac2db857106d2 0x102c00787f50022)) (q (w 0x143f286850cce 0x400680090006 0xb64079803c801f 0x143f283690012) (w 0xf42008c001001a 0x10d461885f70822 0x2c54387b901ae 0x1401987e48017))) (q (q (w 0x4400583c10fea 0x1fb41ff8e130fd6 0x1c0068009001e 0x54c000c0010006) (w 0x43425c81528007 0x260aa8000800f 0x2242005c07d0001 0x9c153400d840a)) (q (w 0x7b2007c0090016 0x3c000803b0a32 0x2c00482da801f 0x1e0008007001e) (w 0x1a14007c6cb04e9 0x2c01380430002 0x3aa008c009000e 0x9ec0f58621086a))))))) (q (q (q (q (q (q (w 0x224c19285f30676 0xec1c1888b004e 0x2400880010316 0xa003c00b000e) (w 0xe00080070962 0x34003c1b50001 0x2600388770002 0xc94057820703cd)) (q (w 0xb540018a7b030a 0x3372005c00105d2 0xcec58c87bd0b6e 0xa2431085f309fa) (w 0xce40018085086a 0x118c192800105d2 0x3600388910012 0x43d881091a39))) (q (q (w 0x246c4ea4011800e 0x16dc1f0801106da 0x462b886530002 0xa5c005851103d9) (w 0x3407581bb0022 0xc9400082e9010a 0x1c448800908c6 0xa24539899a8017)) (q (w 0x3600082e90006 0x3ac008c9850341 0xc9400580e3001a 0x24231889105d2) (w 0x118c0218001000e 0x2004c0070012 0xd4007400b8bfe 0x2434280010016)))) (q (q (q (w 0x242a482b08013 0xcea004c0070002 0x784192819919ba 0x15c433385b70182) (w 0x417481ed09fa 0xd444283850a32 0x24002800b1106 0x27b44cd400d800e)) (q (w 0xc17482d5039a 0x14441800d10f6 0xe00580010012 0x2c01a8549001d) (w 0xe00186850002 0x23bc06f84610d11 0xc003833905d2 0x600480050002))) (q (q (w 0xe00080f90fcd 0x5d2003c0010641 0x1f9a004c00109fe 0x3da005c001006e) (w 0x23944608b7900a6 0xb22006c18708ee 0x4165400f8002 0x5600082988027)) (q (w 0x49200bc001058d 0x4093401b8002 0x8600082d2803b 0x272012c0010549) (w 0x417740278002 0xbe00082fe8053 0x2c2018c0010629 0x40b340338002))))) (q (q (q (q (w 0xee000831c8073 0xd9a01ec0010091 0x41c6403f8002 0x7e000801e8083) (w 0x5b2022c00106ad 0x418740478002 0x12e00083d88093 0x6da01bc001006d)) (q (w 0x4051404d8002 0x146000828c809f 0x482029c00101dd 0xdc3f240018002) (w 0xd44494037800e 0x12e0eb804a80ab 0xaa027c04f029e 0x1401b402b800e))) (q (q (w 0x15c024800280af 0x1c02488768007 0x1b2c013801080af 0x221c00687c90376) (w 0x5402488590086 0x15c001804f000e 0x14a001c007006a 0x7b4288801518ce)) (q (w 0xac00a801f10fa 0xc0028003000e 0xfc01480228007 0x5a006c2110296) (w 0x104011801d009a 0xcc354802c8023 0xc024800b110e 0x2c4438033001a)))) (q (q (q (w 0x71a005c0030092 0x160c1b9400d8492 0x146459d8dad1682 0xc2ea866d0d0a) (w 0x11c0128a62802f 0x5401781ed09fa 0x14244818b0a32 0x133200ec0070016)) (q (w 0x1c00e80170006 0x1443c40178016 0x2e0058017000e 0xe200bc01b0031) (w 0xc01d80250096 0x1400b887a8033 0x44402240178016 0x71a00ec4890a92))) (q (q (w 0x5e4000805104a6 0x6001801b0042 0x4e010801b0025 0x6e005804905b9) (w 0x844008820f03bd 0x193c25980088023 0x17cc44580110002 0x6c426c83090be2)) (q (w 0x2c02189a11c2a 0x22242ea888d10b2 0x6001801b0092 0x26000801d0015) (w 0x4002801910f5 0x5c000400b8006 0x84456640118006 0x94009401795ba)))))) (q (q (q (w 0xde418340138422 0x5c0d885f30026 0x175463a8e150612 0x2400084890016) (w 0x3c00680308017 0xc00a8025007a 0x73423b80ea8007 0xc467e821b02ae)) (q (w 0x1c18380150006 0x940028489006e 0x2d0418485d5172e 0x24000800b0022) (w 0xe02480548003 0x2600080070155 0x400480050005 0xe))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h52 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u95 := (R u96 (R u91 (R u79 Z1585 79) 91) 96)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u157 := (R Z3589 u205 205)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755311 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3991,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1019,Z1958,Z2832⟩,⟨⟨(R u100 Z177 100),Z4119,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u56 Z1192 56),Z2166,(R u121 Z3144 121)⟩,⟨Z479,(R Z1470 u157 157),Z2369,Z3446⟩,⟨(R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95),(R u100 Z1796 100),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3689⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4014,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1050 21),(R u101 Z1997 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z290 78),Z4141,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u57 Z1254 57),(R Z2220 u75 75),Z3207⟩,⟨(R u78 Z502 78),(R u96 (R u78 Z1540 78) 96),(R Z2404 u15 15),Z3501⟩,⟨Z896,(R u100 Z1853 100),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3773⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4037,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1080 21),(R u100 Z2050 100),(R u121 Z2937 121)⟩,⟨Z353,Z1325,(R u37 Z2281 37),(R Z3263 u95 95)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u96 (R (R Z1656 u80 80) u95 95) 96),(R u79 Z2426 79),Z3561⟩,⟨Z929,(R u37 Z1879 37),Z2700,Z3901⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4087,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u21 Z1131 21),Z2112,(R u121 Z3037 121)⟩,⟨(R u1 Z411 1),(R u96 (R u91 Z1421 91) 96),Z2340,Z3351⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1735 u36 36),(R Z2483 u80 80),Z3635⟩,⟨(R u91 Z980 91),(R u37 Z1906 37),Z2770,Z3926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3997,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1024,(R u37 Z1969 37),(R Z2853 u120 120)⟩,⟨⟨Z181,Z4125,Z181,Z181⟩,(R u56 Z1201 56),Z2170,Z3167⟩,⟨(R u78 Z486 78),Z1500,(R u78 Z2373 78),Z3470⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R u100 Z1800 100),Z2589,Z3742⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4020,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 (R Z1059 u5 5) 21),Z2009,(R u57 Z2925 57)⟩,⟨⟨Z300,Z4147,Z300,Z300⟩,(R u121 Z1271 121),(R u100 Z2251 100),Z3211⟩,⟨Z509,Z1544,Z2411,Z3517⟩,⟨Z901,(R u100 Z1859 100),Z2630,Z3816⟩⟩,⟨⟨⟨Z87,Z4042,Z87,Z87⟩,(R u85 Z1103 85),Z2064,(R u121 Z2941 121)⟩,⟨(R Z376 u136 136),Z1336,(R Z2299 u173 173),(R u96 Z3306 96)⟩,⟨Z607,(R u37 (R u1 Z1666 1) 37),Z2435,Z3602⟩,⟨Z933,(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3908⟩⟩,⟨⟨⟨Z149,Z4092,Z149,Z149⟩,(R u21 Z1143 21),Z2135,(R u121 (R u91 Z3041 91) 121)⟩,⟨(R Z429 u137 137),(R u96 (R u91 Z1426 91) 96),(R Z2351 u14 14),Z3384⟩,⟨(R u78 Z704 78),(R u100 Z1752 100),(R Z2487 u80 80),Z3642⟩,⟨Z989,(R u37 Z1911 37),Z2797,Z3931⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4001,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,(R u37 Z1974 37),(R u56 Z2862 56)⟩,⟨⟨(R u100 Z185 100),Z4131,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u96 Z1216 96),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z492 78),(R (R Z1524 u14 14) u32 32),Z2382,Z3488⟩,⟨(R u21 (R u1 Z847 1) 21),Z1811,Z2593,Z3752⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4025,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1064 85),(R u56 Z2025 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z332,Z4153,Z332,Z332⟩,Z1293,(R u100 Z2258 100),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R Z536 u27 27),(R (R (R Z1576 u15 15) u27 27) u32 32),(R u79 Z2415 79),Z3524⟩,⟨Z908,(R u100 Z1866 100),Z2644,Z3854⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1107 85),(R u57 Z2076 57),(R u121 Z2945 121)⟩,⟨(R Z400 u80 80),Z1340,(R u101 Z2316 101),Z3319⟩,⟨(R Z615 u75 75),(R u101 (R u65 Z1692 65) 101),Z2450,Z3608⟩,⟨Z946,(R u101 Z1892 101),(R u101 (R u85 Z2746 85) 101),Z3912⟩⟩,⟨⟨⟨Z158,Z4100,Z158,Z158⟩,(R u85 Z1159 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u57 Z3112 57)⟩,⟨(R Z455 u75 75),Z1434,Z2358,Z3418⟩,⟨(R (R u78 Z718 78) u80 80),Z1757,(R u121 Z2516 121),Z3649⟩,⟨Z1001,(R u101 Z1934 101),Z2806,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4006,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1045 21),(R u101 Z1987 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z284 78),Z4135,(R u78 Z284 78),(R u78 Z284 78)⟩,(R Z1231 u120 120),Z2198,Z3186⟩,⟨(R u78 Z498 78),Z1533,Z2388,Z3495⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1847 100),Z2610,Z3756⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4029,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u100 Z2042 100),(R u121 Z2933 121)⟩,⟨⟨(R u79 Z343 79),Z4161,(R u79 Z343 79),(R u79 Z343 79)⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2267 100),(R Z3259 u95 95)⟩,⟨Z567,(R u96 Z1650 96),Z2420,Z3550⟩,⟨Z924,(R u100 Z1870 100),Z2677,Z3895⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1112 85),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R Z404 u80 80),(R (R u91 (R Z1390 u75 75) 91) u95 95),Z2329,Z3325⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1712,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3612⟩,⟨Z968,(R u101 Z1898 101),(R u56 Z2766 56),Z3920⟩⟩,⟨⟨⟨Z173,Z4115,Z173,Z173⟩,(R Z1180 u95 95),Z2159,(R u121 Z3132 121)⟩,⟨Z469,(R u21 Z1452 21),(R u78 Z2365 78),Z3427⟩,⟨(R (R u78 Z723 78) u80 80),Z1782,Z2551,Z3665⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1939 101),(R u56 Z2814 56),Z3982⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1021,(R u37 Z1959 37),Z2849⟩,⟨⟨Z178,Z4122,Z178,Z178⟩,Z1194,Z2167,Z3155⟩,⟨(R Z480 u14 14),(R u85 Z1490 85),(R u78 Z2370 78),Z3447⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u100 Z1797 100),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3690⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4015,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1052 21),(R u101 Z1998 101),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z291 78),Z4142,(R u78 Z291 78),(R u78 Z291 78)⟩,(R Z1256 u27 27),(R Z2221 u75 75),Z3208⟩,⟨(R u78 Z503 78),(R u96 Z1541 96),(R Z2406 u15 15),Z3503⟩,⟨Z897,(R u100 Z1855 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3774⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4039,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1081 21),Z2052,(R u121 Z2938 121)⟩,⟨Z370,Z1328,(R u37 Z2284 37),Z3293⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u96 (R (R Z1657 u80 80) u95 95) 96),(R u79 Z2427 79),Z3598⟩,⟨Z930,(R u37 Z1880 37),(R u37 (R u21 Z2710 21) 37),Z3904⟩⟩,⟨⟨⟨Z141,Z4088,Z141,Z141⟩,(R u21 Z1133 21),Z2117,(R u121 (R u91 Z3038 91) 121)⟩,⟨(R u1 Z414 1),(R u91 Z1422 91),Z2341,Z3352⟩,⟨(R u79 (R u78 Z648 78) 79),(R u100 Z1749 100),(R Z2484 u80 80),Z3637⟩,⟨Z981,(R u37 Z1907 37),Z2771,Z3927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3998,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1028,(R u37 Z1970 37),(R Z2854 u120 120)⟩,⟨⟨(R u100 Z182 100),Z4126,(R u100 Z182 100),(R u100 Z182 100)⟩,(R Z1203 u32 32),Z2181,Z3168⟩,⟨Z488,Z1507,(R u78 Z2374 78),Z3471⟩,⟨Z830,(R u100 Z1801 100),Z2590,Z3746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4021,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1060 85),Z2011,(R u57 Z2926 57)⟩,⟨⟨(R (R Z322 u5 5) u15 15),Z4148,(R (R Z322 u5 5) u15 15),(R (R Z322 u5 5) u15 15)⟩,(R u121 (R u91 Z1274 91) 121),Z2253,Z3225⟩,⟨Z516,(R u78 Z1545 78),(R u79 Z2412 79),Z3519⟩,⟨Z903,(R u100 Z1861 100),Z2639,Z3817⟩⟩,⟨⟨⟨Z88,Z4043,Z88,Z88⟩,(R u85 Z1104 85),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨(R Z378 u136 136),Z1337,(R u101 Z2304 101),(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z612 u75 75) u80 80),(R u37 (R u1 Z1672 1) 37),Z2437,Z3603⟩,⟨Z934,(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3909⟩⟩,⟨⟨⟨Z152,Z4093,Z152,Z152⟩,(R u21 Z1144 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3105⟩,⟨(R u65 Z437 65),(R u91 Z1428 91),(R Z2353 u14 14),Z3412⟩,⟨(R u78 Z705 78),(R u100 Z1753 100),Z2488,Z3644⟩,⟨Z990,(R u37 Z1913 37),Z2798,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4002,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1040,(R Z1983 u167 167),(R u56 Z2863 56)⟩,⟨⟨(R u100 Z186 100),Z4132,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u96 Z1219 96),(R (R (R Z2194 u44 44) u59 59) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z495,(R u96 Z1527 96),Z2383,Z3489⟩,⟨(R u21 (R u1 Z849 1) 21),Z1817,Z2594,Z3753⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4026,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1065 85),Z2026,(R u121 Z2930 121)⟩,⟨⟨Z333,Z4158,Z333,Z333⟩,Z1294,(R u100 Z2260 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z538 u15 15) u27 27),(R (R (R Z1578 u15 15) u27 27) u32 32),Z2416,Z3525⟩,⟨Z920,(R u100 Z1867 100),Z2645,Z3866⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4049,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1108 85),(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨(R Z401 u80 80),(R u91 Z1369 91),(R u101 Z2317 101),Z3321⟩,⟨(R (R Z616 u75 75) u80 80),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3609⟩,⟨(R Z957 u27 27),(R u101 Z1894 101),Z2753,Z3913⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4101,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1167 85),Z2144,(R u57 Z3117 57)⟩,⟨Z459,(R u96 Z1437 96),(R u78 Z2359 78),Z3420⟩,⟨(R (R u78 Z719 78) u80 80),Z1758,Z2541,Z3651⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u56 Z2811 56),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4007,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1046 21),(R u101 Z1988 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨⟨Z285,Z4136,Z285,Z285⟩,Z1235,Z2217,Z3198⟩,⟨Z499,(R u78 Z1536 78),Z2390,Z3496⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1849 100),Z2613,Z3757⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4032,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1076,(R u100 Z2044 100),(R u121 Z2934 121)⟩,⟨⟨(R u79 Z344 79),Z4167,(R u79 Z344 79),(R u79 Z344 79)⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2272 u124 124),(R Z3260 u95 95)⟩,⟨Z570,(R u96 (R (R Z1653 u80 80) u95 95) 96),(R u79 Z2421 79),Z3551⟩,⟨Z925,(R u37 Z1873 37),(R u100 Z2683 100),Z3898⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1128,(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R Z405 u80 80),(R u91 (R Z1391 u75 75) 91),Z2330,Z3326⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),Z1729,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3613⟩,⟨(R u91 Z970 91),(R u101 Z1901 101),(R u56 Z2767 56),Z3921⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4116,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1182,Z2162,(R u121 Z3137 121)⟩,⟨Z473,(R u21 Z1456 21),Z2366,Z3428⟩,⟨(R u79 Z765 79),Z1785,Z2560,Z3666⟩,⟨Z1016,(R u101 Z1940 101),(R u56 Z2815 56),Z3983⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3995,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1022,(R u37 Z1960 37),Z2850⟩,⟨⟨Z179,Z4123,Z179,Z179⟩,(R u56 Z1195 56),Z2168,Z3158⟩,⟨(R Z481 u14 14),(R u85 Z1493 85),(R u78 Z2371 78),Z3449⟩,⟨(R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95),(R u100 Z1798 100),Z2586,Z3691⟩⟩,⟨⟨⟨Z35,Z4016,Z35,Z35⟩,(R u21 Z1053 21),(R u101 Z1999 101),(R u57 Z2923 57)⟩,⟨⟨(R u78 Z293 78),Z4143,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u121 (R u91 Z1265 91) 121),(R Z2222 u75 75),Z3209⟩,⟨(R u78 Z504 78),(R u96 (R u78 Z1542 78) 96),(R Z2408 u15 15),Z3505⟩,⟨Z898,(R u100 Z1857 100),(R (R Z2620 u59 59) u179 179),Z3810⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4040,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1083 21),(R u100 Z2055 100),(R u121 Z2939 121)⟩,⟨Z373,Z1331,(R u37 Z2287 37),(R u96 Z3294 96)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u96 (R Z1658 u80 80) 96),(R u79 Z2428 79),Z3599⟩,⟨Z931,(R u37 Z1882 37),(R u37 (R u21 Z2716 21) 37),Z3905⟩⟩,⟨⟨⟨Z146,Z4089,Z146,Z146⟩,(R u21 Z1140 21),Z2124,(R u121 Z3039 121)⟩,⟨(R u1 Z420 1),(R u91 Z1423 91),Z2343,Z3353⟩,⟨(R u78 Z651 78),(R u100 Z1750 100),(R Z2485 u80 80),Z3639⟩,⟨(R u91 Z982 91),(R u37 Z1908 37),Z2778,Z3929⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3999,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1031,(R u37 Z1971 37),(R Z2855 u120 120)⟩,⟨⟨(R u100 Z183 100),Z4127,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u96 Z1213 96),Z2188,Z3178⟩,⟨Z489,Z1518,(R u78 Z2375 78),Z3473⟩,⟨(R u21 (R u1 Z836 1) 21),Z1808,Z2591,Z3747⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4023,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1061 85),(R u56 Z2019 56),(R u57 Z2927 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4149,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u121 (R u91 Z1277 91) 121),(R u100 Z2254 100),Z3226⟩,⟨Z521,(R u78 Z1546 78),Z2413,Z3521⟩,⟨Z904,(R u100 Z1864 100),Z2641,Z3820⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4044,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1105 85),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨(R Z379 u136 136),Z1338,(R u101 Z2307 101),Z3317⟩,⟨(R (R Z613 u75 75) u80 80),(R u37 (R u1 Z1677 1) 37),Z2439,Z3604⟩,⟨Z936,(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3910⟩⟩,⟨⟨⟨Z153,Z4094,Z153,Z153⟩,(R Z1154 u151 151),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3106 57)⟩,⟨(R u65 Z440 65),(R u96 Z1431 96),(R Z2354 u14 14),Z3415⟩,⟨(R u78 Z706 78),(R u100 Z1754 100),(R u57 Z2490 57),Z3645⟩,⟨Z992,(R u101 Z1932 101),(R Z2802 u120 120),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4003,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,(R u101 Z1985 101),(R u56 Z2869 56)⟩,⟨⟨(R u100 Z187 100),Z4133,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u96 Z1222 96),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R Z3183 u58 58) u190 190)⟩,⟨(R u78 Z496 78),(R u96 (R u78 Z1529 78) 96),Z2385,Z3491⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1845 100),Z2606,Z3754⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4027,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1066 85),(R u56 Z2031 56),(R u121 Z2931 121)⟩,⟨⟨(R u79 Z334 79),Z4159,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1296,Z2262,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z565,(R u96 Z1643 96),(R u79 Z2417 79),Z3545⟩,⟨Z922,(R u100 Z1868 100),Z2646,Z3868⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1109 85),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨Z402,(R (R u91 (R Z1388 u75 75) 91) u95 95),(R u101 Z2320 101),Z3322⟩,⟨(R Z617 u80 80),(R u101 (R u65 Z1703 65) 101),(R (R Z2457 u44 44) u176 176),Z3610⟩,⟨(R Z962 u27 27),(R u101 Z1895 101),(R u56 Z2764 56),Z3916⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4102,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1168 85),Z2155,(R u57 Z3118 57)⟩,⟨Z462,Z1447,Z2361,Z3424⟩,⟨(R (R u78 Z720 78) u80 80),Z1763,Z2547,Z3661⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u56 Z2812 56),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4008,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1048 21),(R u101 Z1995 101),(R (R u56 (R Z2882 u52 52) 56) u184 184)⟩,⟨⟨(R u78 Z287 78),Z4139,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1242 57),(R Z2218 u75 75),Z3205⟩,⟨Z500,(R u96 (R u78 Z1538 78) 96),Z2394,Z3498⟩,⟨Z883,(R u100 Z1850 100),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3765⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4033,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1077 21),Z2046,(R u121 Z2935 121)⟩,⟨(R u79 Z346 79),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2276,(R Z3261 u95 95)⟩,⟨Z576,(R u96 (R Z1654 u95 95) 96),(R u79 Z2424 79),Z3559⟩,⟨Z927,(R u37 Z1875 37),(R u100 Z2689 100),Z3899⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4085,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨Z406,(R (R u91 (R Z1392 u75 75) 91) u95 95),Z2332,Z3327⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1732,Z2462,Z3632⟩,⟨(R u91 Z971 91),(R u101 (R Z1904 u69 69) 101),(R u56 Z2768 56),Z3922⟩⟩,⟨⟨⟨Z175,Z4117,Z175,Z175⟩,Z1188,Z2164,(R u121 Z3138 121)⟩,⟨Z474,(R u21 Z1458 21),Z2367,Z3430⟩,⟨(R (R (R u79 (R Z771 u75 75) 79) u80 80) u95 95),(R Z1787 u36 36),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3668⟩,⟨Z1017,(R u101 Z1941 101),Z2823,Z3984⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3996,(R u1 Z7 1),(R u1 Z7 1)⟩,Z1023,(R u37 Z1961 37),Z2851⟩,⟨⟨(R u100 Z180 100),Z4124,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u56 Z1198 56),Z2169,Z3166⟩,⟨(R Z484 u14 14),(R Z1496 u95 95),Z2372,Z3469⟩,⟨Z795,(R u100 Z1799 100),Z2588,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4017,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1057 21),(R u101 Z2000 101),(R u57 Z2924 57)⟩,⟨⟨(R Z296 u69 69),Z4146,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u121 Z1268 121),Z2250,Z3210⟩,⟨Z505,(R u78 Z1543 78),Z2409,Z3506⟩,⟨Z899,(R u100 Z1858 100),Z2627,Z3811⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4041,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1085 21),(R Z2061 u120 120),(R u121 Z2940 121)⟩,⟨(R Z375 u136 136),Z1335,(R u37 Z2290 37),(R u96 Z3300 96)⟩,⟨Z605,Z1659,Z2429,Z3601⟩,⟨Z932,(R u37 Z1885 37),(R u37 (R u21 Z2719 21) 37),Z3907⟩⟩,⟨⟨⟨Z147,Z4090,Z147,Z147⟩,(R u21 Z1142 21),Z2126,(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u1 Z421 1),(R u96 (R u91 Z1425 91) 96),Z2346,Z3359⟩,⟨(R u78 Z702 78),(R u100 Z1751 100),(R Z2486 u80 80),Z3641⟩,⟨Z985,(R u37 Z1910 37),Z2796,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4000,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1038,(R u37 Z1972 37),(R Z2856 u120 120)⟩,⟨⟨Z184,Z4128,Z184,Z184⟩,Z1214,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z491 78),(R (R Z1521 u14 14) u32 32),Z2376,Z3475⟩,⟨(R u21 (R u1 Z842 1) 21),Z1810,Z2592,Z3749⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4024,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u85 Z1062 85),(R u56 Z2021 56),(R u57 Z2928 57)⟩,⟨⟨(R u79 Z331 79),Z4152,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1288,Z2256,Z3231⟩,⟨(R (R Z533 u15 15) u27 27),(R (R (R Z1574 u15 15) u27 27) u32 32),Z2414,Z3522⟩,⟨Z906,(R u100 Z1865 100),Z2642,Z3823⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4045,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1106 85),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨Z382,Z1339,(R u101 Z2311 101),Z3318⟩,⟨(R (R Z614 u75 75) u80 80),(R u37 (R u1 Z1678 1) 37),Z2444,Z3606⟩,⟨Z943,(R u101 Z1891 101),(R u101 (R u85 Z2745 85) 101),Z3911⟩⟩,⟨⟨⟨Z155,Z4099,Z155,Z155⟩,(R u85 Z1156 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R u57 Z3111 57)⟩,⟨(R u65 Z450 65),(R u96 Z1432 96),Z2356,Z3417⟩,⟨(R u78 Z707 78),Z1755,Z2511,Z3647⟩,⟨Z995,(R u101 Z1933 101),(R Z2803 u120 120),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4004,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u21 Z1044 21),(R u101 Z1986 101),(R u56 Z2875 56)⟩,⟨⟨Z247,Z4134,Z247,Z247⟩,(R u96 Z1225 96),Z2197,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u78 Z497 78),(R u96 Z1530 96),Z2387,Z3493⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1846 100),Z2607,Z3755⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4028,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1068 85),(R Z2033 u36 36),(R u121 Z2932 121)⟩,⟨⟨(R u79 Z335 79),Z4160,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1305,(R u100 Z2264 100),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z566,(R u96 Z1647 96),(R u79 Z2418 79),Z3546⟩,⟨Z923,(R u100 Z1869 100),(R u100 Z2676 100),Z3872⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1111 85),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R Z403 u80 80),(R (R u91 Z1389 91) u95 95),Z2325,Z3323⟩,⟨Z618,(R u101 (R u65 Z1704 65) 101),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3611⟩,⟨(R u91 Z967 91),(R u101 Z1896 101),(R u56 Z2765 56),Z3917⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u85 Z1171 85),Z2156,Z3129⟩,⟨Z463,(R u21 Z1449 21),(R u78 Z2362 78),Z3425⟩,⟨(R (R u78 Z721 78) u80 80),Z1765,Z2548,Z3663⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1938 101),(R u56 Z2813 56),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4013,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1049 21),(R u101 Z1996 101),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨⟨(R u78 Z288 78),Z4140,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u57 Z1245 57),(R Z2219 u75 75),Z3206⟩,⟨Z501,(R u96 Z1539 96),Z2399,Z3500⟩,⟨Z894,(R u100 Z1851 100),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3769⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4036,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1078 21),(R u100 Z2048 100),(R u121 Z2936 121)⟩,⟨(R Z349 u69 69),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R Z3262 u95 95)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u96 (R (R Z1655 u80 80) u95 95) 96),Z2425,Z3560⟩,⟨Z928,(R u37 Z1878 37),(R (R Z2695 u120 120) u124 124),Z3900⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4086,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),(R u121 Z2109 121),(R u121 Z3036 121)⟩,⟨(R u1 Z408 1),(R (R u91 (R Z1393 u75 75) 91) u95 95),Z2335,Z3328⟩,⟨(R u79 (R u78 Z645 78) 79),(R Z1734 u36 36),Z2482,Z3633⟩,⟨Z972,Z1905,(R u56 Z2769 56),Z3923⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4118,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u56 Z1189 56),Z2165,(R u121 Z3143 121)⟩,⟨Z475,(R u21 Z1462 21),(R u78 Z2368 78),Z3445⟩,⟨(R (R u79 (R Z772 u75 75) 79) u80 80),(R Z1788 u36 36),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3670⟩,⟨Z1018,Z1957,Z2824,Z3990⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
