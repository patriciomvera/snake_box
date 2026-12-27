import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s2705605 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139653010145376) (lf 155653) (lf 155653)) (lf 11879702671) (lf 14698602707) (lf 16980599003)) (node (lf 1216014783430647814) (lf 4228358203) (lf 123709890928845) (lf 3227925)) (node (lf 118759605059720) (lf 1153027620231151800) (lf 486444291670442020) (lf 3178861)) (node (lf 783718705347707014) (lf 1695939) (lf 69826438291535) (lf 1376363))) (node (node (lf 2483200005) (lf 12953460911) (lf 9003002018649834291348) (lf 9445872513900345131196)) (node (lf 1543675923) (lf 68723570810925) (lf 69825498701903) (lf 3309861)) (node (lf 120958896783508) (lf 14295867589) (lf 495453140528414790) (lf 11275468816)) (node (lf 6789194545579406164104) (lf 14832771277) (lf 16040927409) (lf 12885450816))) (node (node (lf 4765048839) (lf 483379) (lf 15101272279) (lf 9445881521099734106334)) (node (lf 12147925139) (lf 12685058221) (lf 17114587355) (lf 3277119)) (node (lf 303139) (lf 15503843527) (lf 15638257893) (lf 12886237248)) (node (lf 1925307) (lf 7449862223) (lf 2007267) (lf 15033983072))) (node (node (lf 9731907717) (lf 9002839869819446395028) (lf 1810525) (lf 1157564759124213952)) (node (lf 1252047976952643590) (lf 12953575599) (lf 1153045214564942032) (lf 3342667)) (node (lf 99517145063557) (lf 1044949476048404616) (lf 2056427) (lf 1925155)) (node (lf 11611185293) (lf 15101206735) (lf 16980549813) (lf 14227955796)))) (node (node (node (node (lf 548883) (lf 138553766936676) (lf 548883) (lf 548883)) (lf 16040452263) (lf 51132995510293) (lf 16846119099)) (node (lf 11745222791) (lf 8254906427) (lf 15101305037) (lf 3227927)) (node (lf 1269907) (lf 1597507) (lf 8707908163813707907236) (lf 3260783)) (node (lf 97318121824421) (lf 1925339) (lf 17114718439) (lf 105565196386356))) (node (node (lf 10000343173) (lf 11879686313) (lf 6308945942) (lf 9445872510601273245884)) (node (lf 10134659219) (lf 106115557187765) (lf 12913288357932669026382) (lf 3326247)) (node (lf 14966546575) (lf 14295801989) (lf 495452590436827174) (lf 116557896908816)) (node (lf 8560118009301034123400) (lf 13758931085) (lf 1153052362330144976) (lf 123158187999296))) (node (node (lf 13355786375) (lf 12550824083) (lf 15101272277) (lf 9445881518900173848766)) (node (lf 1482901) (lf 9298023808194401697964) (lf 17114587343) (lf 3260741)) (node (lf 1351843) (lf 127008023109831) (lf 1908965) (lf 1597603)) (node (lf 4094042157) (lf 16040730831) (lf 2023651) (lf 15436636262))) (node (node (lf 11342585993) (lf 3422871575) (lf 53332555767885) (lf 3227907)) (node (lf 1761431) (lf 17114325167) (lf 106993846205060452603936802) (lf 3244381)) (node (lf 125906229502117) (lf 647245) (lf 13429720636300764741676) (lf 16912769148)) (node (lf 1433647) (lf 15101206733) (lf 17114783975) (lf 123159664394326)))) (node (node (node (node (lf 1597573) (lf 138553901154406) (lf 1597573) (lf 1597573)) (lf 1450033) (lf 50583239688212) (lf 68727731888189)) (node (lf 1187857) (lf 9224227824150620029082) (lf 16980353237) (lf 3293467)) (node (lf 12550627475) (lf 1614019) (lf 1892455) (lf 3252619)) (node (lf 97318121824393) (lf 6241787981) (lf 17114718383) (lf 117659824472116))) (node (node (lf 13221601413) (lf 106114751733905) (lf 8191327264458147414166) (lf 69827243532351)) (node (lf 1220629) (lf 139100906021045) (lf 123710025162959) (lf 3260715)) (node (lf 122056126677134) (lf 125908377182341) (lf 8781695141208057757862) (lf 15771762704)) (node (lf 10994736881380318609442) (lf 8707854109071898083468) (lf 1153052362061512880) (lf 15772155968))) (node (node (lf 13355901063) (lf 32988906012692) (lf 6376104027) (lf 141304359002305)) (node (lf 14295670933) (lf 4362592303) (lf 53332689952801) (lf 3227975)) (node (lf 1351717) (lf 14027382981) (lf 1925227) (lf 14362632278)) (node (lf 7315234853) (lf 16040845519) (lf 2056403) (lf 16912449603))) (node (node (lf 9731940485) (lf 3355754518) (lf 12839366271999406669900) (lf 3318163)) (node (lf 12416376969) (lf 35738289143856) (lf 59930162520101) (lf 3244383)) (node (lf 8412526040113556504708) (lf 745551) (lf 15906676909) (lf 12886278208)) (node (lf 4228243495) (lf 14027432081) (lf 8523849851) (lf 15772336214)))) (node (node (node (node (lf 1335443) (lf 17046683755) (lf 1335443) (lf 1335443)) (lf 106114751783081) (lf 8117540287063797563540) (lf 68726725247036)) (node (lf 936828446616682632) (lf 68723570860085) (lf 53332690034775) (lf 3244321)) (node (lf 14832328853) (lf 1613893) (lf 61029808365639) (lf 3309947)) (node (lf 128104984289445) (lf 5167947789) (lf 131407143362735) (lf 12080472116))) (node (node (lf 7231862348606289805445) (lf 1466419) (lf 9076798001593970114710) (lf 69827176415294)) (node (lf 1243039678052057092) (lf 139101174472885) (lf 15101321423) (lf 3178813)) (node (lf 53330676293649) (lf 56630687883271) (lf 1908841) (lf 1376419)) (node (lf 1925293) (lf 7449747535) (lf 811059) (lf 14228676692))) (node (node (lf 9731907719) (lf 103915996881045) (lf 14967087323) (lf 17249050849)) (node (lf 117110136283269) (lf 8523341871) (lf 53332488618016) (lf 3195211)) (node (lf 10773348923200854310916) (lf 14564335813) (lf 1007723) (lf 15302156388)) (node (lf 12685025453) (lf 1712209) (lf 1728691) (lf 117661971955796))) (node (node (lf 11610988677) (lf 12416622761) (lf 15101305051) (lf 3211529)) (node (lf 101165137297544) (lf 35738154827808) (lf 59930162274341) (lf 3162467)) (node (lf 10847144907794593103878) (lf 12175328519692063703106) (lf 139104127590605) (lf 14362673238)) (node (lf 7449600047) (lf 15101206673) (lf 8523833403) (lf 126458870415456))))) (node (node (node (node (node (lf 548869) (lf 126459138850916) (lf 548869) (lf 548869)) (lf 16040468655) (lf 14430134419) (lf 16980598971)) (node (lf 9731956871) (lf 4094124083) (lf 139103322218709) (lf 3293461)) (node (lf 118759605043336) (lf 1153027620231151792) (lf 486445941139210276) (lf 3309933)) (node (lf 1035923583082487970) (lf 1794255) (lf 69826438291503) (lf 1925288))) (node (node (lf 4630683653) (lf 11879702673) (lf 1761367) (lf 9445872513900345000124)) (node (lf 1812111379) (lf 11658630518499585720364) (lf 69825364451415) (lf 3211559)) (node (lf 120958896783500) (lf 15369609413) (lf 495453140528414758) (lf 98965710602256)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 17248936113) (lf 13087801408))) (node (node (lf 9597689991) (lf 417811) (lf 15101272279) (lf 9445881521099734106302)) (node (lf 14295408787) (lf 139100905971885) (lf 140202699579599) (lf 3350935)) (node (lf 319523) (lf 15503909063) (lf 1908967) (lf 548899)) (node (lf 1053944579064430754) (lf 4058707078566841466894) (lf 2007251) (lf 15301640259))) (node (node (lf 9731907717) (lf 9002857884217955877012) (lf 53332555817045) (lf 3162371)) (node (lf 1237139) (lf 140200686117039) (lf 1153045214564909264) (lf 3178833)) (node (lf 125906229469349) (lf 1044953874094915720) (lf 1941613) (lf 1335403)) (node (lf 12684992653) (lf 1712335) (lf 16443547861) (lf 15772319828)))) (node (node (node (node (lf 9518817198302440767492) (lf 139653278580836) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12819226767) (lf 6174711876) (lf 2072701)) (node (lf 13892706439) (lf 12819341499) (lf 16980386013) (lf 3277079)) (node (lf 1532059) (lf 565315) (lf 9003056068993060733092) (lf 3285391)) (node (lf 101716168335525) (lf 1053962173398220994) (lf 16040911055) (lf 12080144436))) (node (node (lf 11074084997) (lf 106114751766673) (lf 5839044630) (lf 2089087)) (node (lf 10403094675) (lf 12953559227) (lf 123710025195735) (lf 3162411)) (node (lf 12819030159) (lf 15369543813) (lf 131407143526599) (lf 117657408552976)) (node (lf 8560118009301034107016) (lf 15906611405) (lf 1153052362330144944) (lf 125357211287616))) (node (node (lf 11208351879) (lf 1482805) (lf 1777877) (lf 9408965512754617893054)) (node (lf 1745045) (lf 1564735) (lf 9371954918371161194702) (lf 3293509)) (node (lf 1368227) (lf 118211393151111) (lf 15638241449) (lf 14227767331)) (node (lf 7315267629) (lf 14966972615) (lf 2023635) (lf 876611))) (node (node (lf 1187977) (lf 4228177943) (lf 68725987057749) (lf 3252619)) (node (lf 14429642887) (lf 1144019871287689390) (lf 15504023779) (lf 3277149)) (node (lf 125906229436549) (lf 745549) (lf 13429788191944845393964) (lf 17046683683)) (node (lf 3288719399) (lf 1712333) (lf 17114783959) (lf 125358687682646)))) (node (node (node (node (lf 1204359) (lf 139653412798566) (lf 1204359) (lf 1204359)) (lf 35737416622097) (lf 50583239688212) (lf 68727664902236)) (node (lf 2951695233922430500872) (lf 1548349) (lf 16980353229) (lf 3326235)) (node (lf 14698373275) (lf 1630403) (lf 61029942616135) (lf 3187075)) (node (lf 128104984289447) (lf 7315529805) (lf 16040714415) (lf 123157382692916))) (node (node (lf 11074183301) (lf 12953460905) (lf 9076798002144061571222) (lf 69826438225983)) (node (lf 46732801122323) (lf 16980091067) (lf 140202833862871) (lf 3309867)) (node (lf 122058542629014) (lf 8412670172895966150788) (lf 9076843046387410583718) (lf 138548129792016)) (node (lf 1433773) (lf 1695823) (lf 1153051262549885104) (lf 138551351017536))) (node (node (lf 13356032135) (lf 29140413874196) (lf 8255152219) (lf 17249067233)) (node (lf 12147925125) (lf 8523358271) (lf 53332622934096) (lf 3293511)) (node (lf 55528894341157) (lf 14564253893) (lf 893035) (lf 15033172003)) (node (lf 4094009357) (lf 14966972559) (lf 2056371) (lf 16913031292))) (node (node (lf 112709673787525) (lf 4161060886) (lf 12839492374438441861196) (lf 3326211)) (node (lf 14563860617) (lf 35738289143840) (lf 55531981545509) (lf 3293535)) (node (lf 1368103) (lf 876623) (lf 16980484301) (lf 1376323)) (node (lf 3154436111) (lf 1843409) (lf 8389615707) (lf 138552827412566)))) (node (node (node (node (lf 1597587) (lf 17047576702) (lf 1597587) (lf 1597587)) (lf 97318524493969) (lf 9003002018649834406036) (lf 141304224719069)) (node (lf 936845489248256140) (lf 35738221977645) (lf 69825498701915) (lf 3326241)) (node (lf 12684845197) (lf 55531042086981) (lf 61029808365607) (lf 3342715)) (node (lf 128105521160357) (lf 7315628109) (lf 9372022478413690945710) (lf 15772057652))) (node (node (lf 1105927) (lf 434227) (lf 123709622509781) (lf 69826371108926)) (node (lf 1220755) (lf 12953559213) (lf 17114603743) (lf 3309885)) (node (lf 158333969637392) (lf 12027664488512300269574) (lf 7047274597) (lf 12080021539)) (node (lf 1532079) (lf 6375989319) (lf 8188084274) (lf 14362001475))) (node (node (lf 11342520455) (lf 6936804533563976614036) (lf 14832853147) (lf 17249050817)) (node (lf 1237015) (lf 11732696719620923932718) (lf 9445746397716005191888) (lf 3244363)) (node (lf 99517413531813) (lf 14027366537) (lf 1941739) (lf 15435874339)) (node (lf 11879686285) (lf 53331750412305) (lf 9224480056518695862450) (lf 123159530176596))) (node (node (lf 13758472325) (lf 12953526441) (lf 139103053766869) (lf 3211535)) (node (lf 118757323341960) (lf 106115691389105) (lf 486445941139456068) (lf 3309923)) (node (lf 96218610196615) (lf 1695949) (lf 139104127590573) (lf 15033761888)) (node (lf 4058562945784431820814) (lf 14430150867) (lf 8255135803) (lf 15033262176))))) (node (node (node (node (node (lf 155655) (lf 15301697636) (lf 155655) (lf 155655)) (lf 12819226791) (lf 14698569875) (lf 17114816731)) (node (lf 11745239183) (lf 8254890043) (lf 15101305045) (lf 3326229)) (node (lf 155035032051730) (lf 1153027620231119024) (lf 9003074085041039229124) (lf 3342701)) (node (lf 8486285992611741450374) (lf 1925327) (lf 13503516619794991923246) (lf 16912810108))) (node (node (lf 4630814725) (lf 106114751766697) (lf 52232641372183) (lf 9445872513899808129212)) (node (lf 3422724115) (lf 11658900736126696767532) (lf 69825364418639) (lf 3227943)) (node (lf 120958896734348) (lf 13758931077) (lf 468430992672604198) (lf 9664225296)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 17248919761) (lf 116561118134336))) (node (node (lf 10134560903) (lf 12550840499) (lf 1777879) (lf 9445881521099733975230)) (node (lf 117110136283283) (lf 16980091061) (lf 14967038159) (lf 3178821)) (node (lf 417827) (lf 14430036103) (lf 15638257833) (lf 1597475)) (node (lf 1417261) (lf 14027448519) (lf 2007219) (lf 15302418532))) (node (node (lf 11342520453) (lf 9002857885867424645268) (lf 68725987057755) (lf 3187075)) (node (lf 14429642899) (lf 17114341567) (lf 1153045214430691536) (lf 3342673)) (node (lf 125905424130181) (lf 1044953874766020744) (lf 68726792429645) (lf 1925283)) (node (lf 15906349229) (lf 15101206735) (lf 16443547829) (lf 138552693194836)))) (node (node (node (node (lf 1106053) (lf 15435915366) (lf 1106053) (lf 1106053)) (lf 16040583343) (lf 6174711828) (lf 68727732019293)) (node (lf 13892968591) (lf 12685107355) (lf 139103053717709) (lf 3293463)) (node (lf 1794203) (lf 581699) (lf 9003074083391570215076) (lf 3309935)) (node (lf 92919941079177) (lf 1679437) (lf 16040911023) (lf 13087703092))) (node (node (lf 13221568645) (lf 12953460909) (lf 51682885550102) (lf 69827243663455)) (node (lf 10403111059) (lf 139101174472891) (lf 140202833862875) (lf 3195179)) (node (lf 14966841495) (lf 125908377247941) (lf 9076870068535266394310) (lf 125353990062096)) (node (lf 385059) (lf 14832738445) (lf 1071986469257216176) (lf 126456722931776))) (node (node (lf 13355835527) (lf 33538661720085) (lf 1843417) (lf 17249067261)) (node (lf 12147925125) (lf 4362592315) (lf 1843297) (lf 3342661)) (node (lf 1466531) (lf 127008023044231) (lf 15638241449) (lf 14228414548)) (node (lf 4094009381) (lf 16040714439) (lf 2023603) (lf 1925187))) (node (node (lf 11342585993) (lf 4161159206) (lf 68725987057741) (lf 3260675)) (node (lf 14429642899) (lf 1581121) (lf 1876069) (lf 3342685)) (node (lf 6641602578041397330052) (lf 876621) (lf 16980484325) (lf 17046986878)) (node (lf 4228259887) (lf 14027432081) (lf 16577781975) (lf 126458199326806)))) (node (node (node (node (lf 1335431) (lf 16912449643) (lf 1335431) (lf 1335431)) (lf 35737416605713) (lf 121510330671253) (lf 68727664902204)) (node (lf 114910844559501) (lf 35738222026805) (lf 9298167940976811344076) (lf 3178785)) (node (lf 10403094669) (lf 1728707) (lf 61029942616103) (lf 3219847)) (node (lf 101716705222821) (lf 6241755205) (lf 140203773452495) (lf 125356405981236))) (node (node (lf 13221666949) (lf 11879653521) (lf 9076770979996205891734) (lf 69827176546398)) (node (lf 46732801122309) (lf 106115557138605) (lf 15101321431) (lf 3326251)) (node (lf 122058542629006) (lf 1630279) (lf 9076870068535266164902) (lf 139647641436176)) (node (lf 1417379) (lf 5436465223) (lf 1007715) (lf 139650862661696))) (node (node (lf 145136138895364) (lf 32988905898004) (lf 8255168603) (lf 17249067201)) (node (lf 14295408773) (lf 69823350956079) (lf 53332622934048) (lf 3342663)) (node (lf 55528894275589) (lf 14027382921) (lf 909419) (lf 15033720928)) (node (lf 7315365933) (lf 16040714383) (lf 1859795) (lf 17046683715))) (node (node (lf 11611021453) (lf 106115288703145) (lf 123709890978005) (lf 3350935)) (node (lf 14564139159) (lf 292768064666468384) (lf 59930430971973) (lf 3318163)) (node (lf 6912598055) (lf 745539) (lf 16980484269) (lf 1597608)) (node (lf 7449468967) (lf 15101206673) (lf 8389615675) (lf 139652339056726)))) (node (node (node (node (lf 873787397950718084) (lf 139654889193596) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879702697) (lf 9002984002601856041108) (lf 141304224653501)) (node (lf 936845489248256136) (lf 68723839311925) (lf 53332690001999) (lf 3178789)) (node (lf 103364428988556) (lf 55531042021381) (lf 56631493189671) (lf 9663963152)) (node (lf 101716705222793) (lf 6241755149) (lf 16040960209) (lf 138550545711156))) (node (node (lf 2617434119) (lf 3959857203) (lf 14564384981) (lf 572024230268092478)) (node (lf 12147925139) (lf 139101174472877) (lf 140202699612375) (lf 3211583)) (node (lf 158336117121040) (lf 12027736546106338197510) (lf 197919140266084) (lf 12080930868)) (node (lf 1925295) (lf 7449731143) (lf 2023669) (lf 14362894422))) (node (node (lf 1122439) (lf 9002857885867424759972) (lf 14967070875) (lf 141304224555201)) (node (lf 5838659603) (lf 12953575611) (lf 1013431976714764496) (lf 3260747)) (node (lf 95119098552453) (lf 1044953874766020804) (lf 1958123) (lf 15436374118)) (node (lf 15906250925) (lf 53331750395921) (lf 16980549861) (lf 125358553464916))) (node (node (lf 13758734477) (lf 105565532881064) (lf 14832853205) (lf 3244303)) (node (lf 118759605059732) (lf 869299194305118384) (lf 486445941139456036) (lf 3342691)) (node (lf 127005338443943) (lf 1679555) (lf 9298226494919463764140) (lf 15302197348)) (node (lf 11879702695) (lf 14698586323) (lf 114248139091603012690067514) (lf 15772418144))))) (node (node (node (node (node (lf 548871) (lf 15772450916) (lf 548871) (lf 548871)) (lf 11745419407) (lf 1744981) (lf 17114816699)) (node (lf 13892722831) (lf 4228341787) (lf 139103322218701) (lf 3211543)) (node (lf 155037179789339) (lf 1153027620096901296) (lf 9003074085041039229092) (lf 3211631)) (node (lf 1035923583015338118) (lf 1794243) (lf 13503584176538449985582) (lf 17047027838))) (node (node (lf 9463472261) (lf 97318390276241) (lf 6308945990) (lf 9335178535360133824700)) (node (lf 225194276496244755) (lf 11658900734477227950124) (lf 12913153249393756520526) (lf 3309863)) (node (lf 12819062927) (lf 15369674949) (lf 495453140528185382) (lf 13087408144)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 17248690353) (lf 117660629778496))) (node (node (lf 11208302727) (lf 12148170899) (lf 15101272277) (lf 9445881521099197104318)) (node (lf 1220741) (lf 16980091053) (lf 17114587351) (lf 3227973)) (node (lf 811043) (lf 15503777927) (lf 15638257833) (lf 1335363)) (node (lf 3288703013) (lf 14966989007) (lf 2056439) (lf 15435874371))) (node (node (lf 1122437) (lf 4228276247) (lf 68725718605909) (lf 3195139)) (node (lf 1237127) (lf 17114325179) (lf 6913040483) (lf 3178845)) (node (lf 99517413499013) (lf 1044953874766004360) (lf 68726792429613) (lf 16912449571)) (node (lf 15906218125) (lf 14027448465) (lf 16443416757) (lf 139652204838996)))) (node (node (node (node (lf 1335429) (lf 15772467302) (lf 1335429) (lf 1335429)) (lf 16040452239) (lf 5704810516) (lf 68727732019261)) (node (lf 927837190414786694) (lf 12819325083) (lf 14832804045) (lf 3162395)) (node (lf 14698111123) (lf 811075) (lf 9003074085041038983332) (lf 3342703)) (node (lf 101716705222823) (lf 5436448837) (lf 17114718415) (lf 116560312827956))) (node (node (lf 11074117765) (lf 11879686289) (lf 9076798002144061571270) (lf 69827243663423)) (node (lf 7748434236364146507923) (lf 12685107381) (lf 15101321435) (lf 3244331)) (node (lf 104463940632718) (lf 117111747289221) (lf 9076870068535266394278) (lf 126453501706256)) (node (lf 483375) (lf 15906480269) (lf 1153052362329948336) (lf 12885778496))) (node (node (lf 11208417415) (lf 32988906012708) (lf 1794139) (lf 141304359002337)) (node (lf 14295408773) (lf 69823350956091) (lf 53332690051105) (lf 3211591)) (node (lf 1859747) (lf 8486466157489704943750) (lf 1908905) (lf 14362001443)) (node (lf 3020201997) (lf 13893165199) (lf 2056419) (lf 1925315))) (node (node (lf 1384585) (lf 4161159190) (lf 68725718556749) (lf 3293443)) (node (lf 14429642887) (lf 35738356260897) (lf 59930162520133) (lf 3211615)) (node (lf 8412490009117514285188) (lf 647235) (lf 15906676941) (lf 12080971828)) (node (lf 7449485359) (lf 15101206733) (lf 2056315) (lf 14362173526)))) (node (node (node (node (lf 1597575) (lf 16913358972) (lf 1597575) (lf 1597575)) (lf 1369121227842879504) (lf 9003002018649834406084) (lf 68727664771132)) (node (lf 792713258540826760) (lf 68723839311931) (lf 1826911) (lf 3211553)) (node (lf 12684845205) (lf 1859779) (lf 57731273252903) (lf 3277179)) (node (lf 97318121808009) (lf 7315497029) (lf 140203773452463) (lf 126455917625396))) (node (node (lf 13221798021) (lf 7084346957107568115856) (lf 9076798002144061472918) (lf 69827176546366)) (node (lf 1243022085866012676) (lf 12953559221) (lf 140202833862863) (lf 3211569)) (node (lf 122058542596238) (lf 56630687948871) (lf 9076870067985174806694) (lf 1376291)) (node (lf 1532077) (lf 6376005711) (lf 1007667) (lf 14227767363))) (node (node (lf 9731907719) (lf 99517816152213) (lf 549490837760466970) (lf 141304358772929)) (node (lf 14295670933) (lf 8523341883) (lf 53332622835744) (lf 3162443)) (node (lf 10773132750418740527108) (lf 14564253833) (lf 876643) (lf 15301640227)) (node (lf 11879686309) (lf 8781650092566125265038) (lf 1859763) (lf 17047249022))) (node (node (lf 13758505101) (lf 12953526453) (lf 139103322218715) (lf 3178761)) (node (lf 14564139157) (lf 35738289045536) (lf 57731139018789) (lf 3342687)) (node (lf 6912532487) (lf 876635) (lf 15906480301) (lf 14228455508)) (node (lf 4228243471) (lf 1712273) (lf 8523833435) (lf 125359358771296)))) (node (node (node (lf 1089541) (lf 106114751783057) (lf 9003002017000365523092) (lf 9445872513900345131228)) (node (lf 936845489248239752) (lf 68723839311917) (lf 69825498701911) (lf 3227941)) (node (lf 120956615032972) (lf 11953940561512599404548) (lf 61029808136231) (lf 10939924496)) (node (lf 128105521225897) (lf 14027432133) (lf 16040960177) (lf 139650057355316))) (node (node (lf 4764917767) (lf 3557187603) (lf 14564384981) (lf 141304358756543)) (node (lf 14295408787) (lf 16980123837) (lf 14967070935) (lf 3244351)) (node (lf 1335331) (lf 14430101703) (lf 15638257893) (lf 12885426211)) (node (lf 1532067) (lf 5302181903) (lf 2056437) (lf 15033172035))) (node (node (lf 11342520455) (lf 9002857885867424759956) (lf 9224371956933029675162) (lf 17248821441)) (node (lf 5838659591) (lf 140200686117051) (lf 1153045214564942040) (lf 3293515)) (node (lf 125905692598437) (lf 972891882010476680) (lf 1925347) (lf 876579)) (node (lf 12684992677) (lf 1513254010252525584) (lf 16980549845) (lf 126458065109076))) (node (node (lf 918828891648401540) (lf 1531963) (lf 16980353243) (lf 3178773)) (node (lf 972878684649324680) (lf 9445602264933595545776) (lf 468429893160960036) (lf 3342697)) (node (lf 127004935774343) (lf 1925325) (lf 1957999) (lf 15436415078)) (node (lf 12819243183) (lf 14295916691) (lf 17114833147) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109a2fec5590bf9 0x99240fc337093a 0x58412dc25b0b8a 0x17c431c482181a6) (w 0x77c0f0811c9047 0xb7c17181c2904b 0x209e2a3836085bf 0x1892414c3a900fd)) (q (w 0x97a312c6290b7e 0x20ae15b862984ee 0x142628485c10a1d 0x9ba287c20f011d) (w 0x12bc1c5482d8b6e 0x170c20c482f8972 0x174420d44198842 0x20c611d826e8843))) (q (q (w 0x20ce2ef85ff0c3d 0x20d607485eb0865 0x47241bc5f10c2d 0x7241cc1090182) (w 0x10da41dc0e301ce 0xcfc218c4310b96 0xca420e483d8962 0x8140c340d981b2)) (q (w 0x1e742b68794907f 0x9e413b87709083 0xb7417081c29087 0xb86273852085bb) (w 0x188a422c44b0f1d 0x106a423c5ff0ca2 0x1c5436c484981a2 0x2136172812e9097)))) (q (q (q (w 0x213e15c85e1108d 0x1f6a428c2e90385 0x1eaa429c44d0896 0x1e9242ac7710a9a) (w 0xd0c21a48578896 0x216e2f8863490b3 0x105a42ec23b04a5 0x11343d4485f8642)) (q (w 0x218e226880090c3 0x1882432c5f10c6d 0xd1421b48678bfe 0x212221bc5eb098e) (w 0x201c0e148698bce 0x21ae0a4815b02c6 0x18e2436c3450861 0x14ec3fb486f85a6))) (q (q (w 0x21ce2e6825e90e3 0x70a43ac0c901f1 0x7cc1364877844a 0xc8420c41f383ee) (w 0x21ee1f984e490f3 0x189243ec2cb05ed 0x19c4346487f8ada 0x1e2413d876e8ce3)) (q (w 0x1bd436f468d9086 0x22060d883790d66 0x97a441c5910385 0xefc2134885848e) (w 0x22261a2801c910f 0xc12445c15b04b5 0x19d435a488d85ca 0xb9409b46b58362))))) (q (q (q (q (w 0x56c16f82fe911f 0x178431148918572 0x180c0e14893858a 0x20d62638834912b) (w 0x225e3bc82790f21 0x1e3a344c7110d11 0xd9244cc0c90196 0x70a44dc363073e)) (q (w 0x170c31141d783ae 0x189244fc435113b 0xbda450c4930ae6 0xc4c44448a385a6) (w 0x229627384fe9113 0x229e0a4814b034d 0x10c2454c4ab10d9 0x17dc31c48ab896a))) (q (q (w 0x22be2b685a8915b 0x6c2458c54f114d 0x12ec27146b38d66 0x151c0bf81a89167) (w 0x22de2458892916b 0xe2a1e6c3cd0b35 0x13941e58459074a 0x43c22f43cb89c6)) (q (w 0x12ec447410f880a 0x1d443de883a911f 0x1d3441d48b981d2 0x8cc0d4483b8f72) (w 0xafc18348bb8a9e 0x22fe2478878917b 0x1072460c06b01f5 0xb4c13648c38662)))) (q (q (q (w 0x231e0638102918b 0x6c433f87130d55 0xc9c28548c98172 0x182630485da9197) (w 0x1c1e1bc884b0e0d 0x17fc32048cd8b0a 0x1abc3888668919f 0xb0c0e148d18016)) (q (w 0x8ec12748d38562 0x235e38886da91ab 0x136246cc49f084d 0x11fc22f48db8272) (w 0x15e428248dd821a 0x238611d826c91bf 0xb1e15982c70385 0xa3c17548e3824a))) (q (q (w 0x19ca472c1370262 0x91c05746738cea 0x102c18c85048ceb 0x2216060888491cf) (w 0x184a051c0a30209 0xb4c47048e98be2 0xf142bb838a91d7 0x23b618985b10b56)) (q (w 0x23be2d881dd0b51 0x70a478c5a90afa 0xa7417c48f38c0e 0xc1415d82dc91eb) (w 0xf6426c48f7860e 0x19ac334800a91f3 0x19ae08581328cd3 0x1c3a47dc29d0c2d)))))) (q (q (q (q (q (w 0x158c2d648fd8d6a 0x24061cb861291ff 0x6c2481c17d0385 0x16dc12848d191a2) (w 0x23ee47d829d120b 0x9b2357c6af0361 0x16d427d45b98b72 0x1b6e36d8378920f)) (q (w 0x70a484c2a90385 0x1ec4160c2c1055e 0x1304086845e9217 0x1c4092490d8c0a) (w 0x24462bd8506921f 0x2314489c5b70c71 0x1994331800a922b 0x19962b088f28cc7))) (q (q (w 0x190a479c3190815 0xb3c47e49178bfe 0x18d431c81f90b0a 0x246e11d82709233) (w 0x26a48ec1090241 0x1c4c347491f80ea 0x1de424f87868d1f 0x248e173864a9243)) (q (w 0x3e2492c0610131 0x124420d492781b6 0x24ae08681209253 0x1bba496c0b10819) (w 0x2492425c3791096 0xa34164492580e2 0x181e3038922925f 0x40a491c207011d)))) (q (q (q (w 0x36c215493180de 0x242615a89089267 0x137249ac4b509b9 0x19c1b34937878a) (w 0x16c41d185aa9273 0x14842da863c9277 0x24f604681348c7b 0x49249fc0850139)) (q (w 0x12ac217494180ea 0x2c412f49438802 0xaac15d81c2928b 0x251e25d86448557) (w 0x9724a4c4e70a45 0x252e0db824502de 0x25362c085831101 0x9824a7c0470201))) (q (q (w 0x254606681030056 0x121c4a9c3e909c9 0x1e343cd882e92ab 0xc1c11682dc905f) (w 0x12c427149578602 0x19c463495987ca 0x40401480fc92b7 0x257e230841892bb)) (q (w 0x188a4b0c0c904b5 0x42c14849638916 0xa4015825a92cb 0x259e2b686208053) (w 0x14ca0ebc1ff03ad 0x9140eb49698092 0x75e183825f04ca 0x1072132c089026d))))) (q (q (q (q (w 0x175c12e496b81a2 0x17a4299496d8b82 0x17042eb826092df 0x14de2f6853692e3) (w 0x25ce2f383fb12d5 0x14ba339c6730015 0x12cc21849758bd2 0x14fc2f6853292ef)) (q (w 0x1184206497989d6 0x25f61a3836492f7 0x190a4bfc4e70a49 0x150c1b249818cca) (w 0xab40e1498387e6 0xb420e4985857a 0x260e1a38982930f 0x192432285910cc9))) (q (q (w 0xde446b86c69313 0x21444c446c7863e 0x21462f485890c0e 0x19940e182e70c89) (w 0x174c2ad862091af 0xae4180825f03ae 0x191c2e3864883af 0xbc0f0816e8c8f)) (q (w 0x143e1ea850e82df 0x248a324c0311051 0x5240b748298096 0x60e0a5818282df) (w 0xd3a2cdc55d0b35 0xc44199434f8626 0x20f6220883c8667 0x61a0c0c14b0301)))) (q (q (q (w 0x52c0c241878296 0x15f62ad857c830b 0x5c20b6c14902d9 0x52c41f41718292) (w 0xf362ae83cc907f 0x20aa491c43f12e5 0x154c2b5482b8192 0x15a62a985688ad7)) (q (w 0xc7a0bcc14302f1 0xc3419d431f8616 0xcf6186833c8677 0x161a0abc14102ad) (w 0x15542c245878aaa 0x13a62ab84e88b0b 0x10da0acc14102b1 0x17c45a443781de))) (q (q (w 0x242e3a0890a916b 0x2442465c5e31195 0x179c4b549118bba 0xf2e18883ca92d7) (w 0x252a476c1b911d9 0x1294443494b837e 0x25362aa894c910f 0x2a448c1491121)) (q (w 0x199c005466f8cde 0x2e336800a8ccf 0x6c2336c6ab0361 0x1ac40d846ab8d5a) (w 0x1ab636b83788363 0xde2358c6d906f1 0x1b7c1bc46d78dba 0xde637083788db3))))))) (q (q (q (q (q (q (w 0x13a236ec6fd09d1 0x1be427446df8df6 0x1b8638b85fc89d3 0x17f237cc71b0bf9) (w 0x1c4c33645fd8e32 0x1ab638986ac8cdb 0x199a274c71309d1 0x1c5435546678e2a)) (q (w 0x1ac638a86b08d57 0x1a7a340c7110d01 0x1c44352469f8e22 0x1b4638886d08d4b) (w 0x1b2237dc70b0e11 0x1c2c00546c98e16 0x6c638581b08017 0x1a0a36bc70b0dad))) (q (q (w 0x1bd434846838dea 0x1b2e37a86ca8d23 0x1bca369c6f50da5 0x1bd433746f38dea) (w 0x1b6637a86d88cdf 0x1aa2349c6c30d25 0x1b0c34246a98d86 0x1a6e361869a8d0b)) (q (w 0x72361c7cf0039 0xc5400e43818702 0xc46188801c862b 0x7237ac7450039) (w 0xc4c00e43098612 0xc5e18b801c8627 0x721bec37d0039 0x1dd400e4387870e)))) (q (q (q (w 0x1c263e2801c8dfb 0x72385c7b90039 0x1f4c00e47118f46 0x1c563eb801c8e27) (w 0x7238bc7bd0039 0x1f0400e47198f92 0x1d163c6801c8e37 0xe2a00ec7270039)) (q (w 0x1d241c5401b8036 0x46008838a8e4f 0x1c9a00bc0170715 0x1d94361438b8eca) (w 0x1bd609f86f48d87 0xc5a184c7470611 0x51c36e4317829e 0x1b7e0a386de8dbb))) (q (q (w 0x1bf2274c14709d1 0x1d6438446fd8e72 0x1c2e3a6870a8e13 0x1c4a388c7410e21) (w 0x1db438a47138ed2 0x1c5e3a887168e2b 0x1c6a38cc75d0e31 0x1cf43a2471b8eaa)) (q (w 0x7638f801c8e4f 0x143238fc2751121 0x23423a2c6190ac6 0xd9a3a4c23f047a) (w 0x1dd62a483f30656 0x1e3625684b7002d 0xd923d1c23b04a1 0x16aa3dcc3f30a9e))))) (q (q (q (q (w 0x136a3dec5450b12 0xc123e0c4b707ca 0xcc12e47c585c6 0x4923e4c94b048a) (w 0x184a0b7c25b02de 0x22523e7c4fd0b6a 0x776312862303ba 0x19123e9c9050c2d)) (q (w 0x1ae415347d78bfe 0x1f2412f42a78cda 0x87c0e147c9848a 0xb2c17e421f8456) (w 0x224624d88ac8457 0x115a44ac4610249 0x9144b248ad8bee 0x12fc20088dc920b))) (q (q (w 0x3b405748dd8c02 0x30408482470806 0x2596121826e9297 0x102a4b9c0b1081d) (w 0x126c26a498b88c6 0x131c3eb498d88c6 0x17ac3eb498f8bd6 0x264e263864a9323)) (q (w 0x194426382e51321 0x265621e841a9323 0x1244313499781ae 0x266e1d586229333) (w 0x1c4242fc48d10bd 0x267600880170036 0x1c524cfc5b704d9 0x268640d8011002e)))) (q (q (q (w 0x18e0388063013d 0xc0a4d1c6510fad 0x13f43ab49a585ca 0x10ca4d3c141028e) (w 0x21b24d4c3fb087a 0x185440a49ab81de 0xa8a4d6c5530ab2 0x6c436049af8d72)) (q (w 0x265a4d8c28105b6 0x184a4cbc3fb0bce 0x9042dd49b38ab2 0x26de2628430936b) (w 0x3624dcc5f50c2d 0xfdc03140d98bce 0x7b40f786369377 0x26fe185840a937b))) (q (q (w 0x27060f681ef0c75 0x15aa4d2c6551349 0x270e2a986ad0e02 0x7b40f5899f1379) (w 0xf7c35686e2933f 0x17b41a1842e8dc7 0x271e32688ce938b 0x52c2ae820911a5)) (q (w 0x7b40f582729393 0x26ce2a989b29397 0x102a4e6c1c90c31 0xa5c4dc49cf8636) (w 0x274e01f852493a3 0x27560f781eb1291 0x14824ebc4e709f9 0x274a4ecc3bb0782)))))) (q (q (q (q (q (w 0x16242d849d3807a 0x277627384fa93b7 0x277e2ac85550c69 0x27860a181451189) (w 0xb3c4f1c5f90c71 0x1ebc427881893cb 0x196c3da484f902a 0x195440e49e78c9a)) (q (w 0x96a4f3c9e70f66 0xe6c27d49e9856e 0x27b61a1852c93d7 0x274a4f7c5890a86) (w 0xfdc1b049d389ce 0x183427885ba93e3 0x1836483861489e3 0xdc188490789e2))) (q (q (w 0x27d61cb837893e7 0x192a4e6c1cb1399 0x10f442c49f78b12 0x193431149f987f6) (w 0x27f62f085ff13f7 0x26724f9c14913e5 0xe3c205499d8f62 0x154c2ab84fa93ff)) (q (w 0x280e2fc86369403 0x233a4d4c9a90f6d 0x15d44334a058b1e 0xe2161c5e10586) (w 0xf9c04d4a07874a 0x6c1894a09810e 0x262411683029417 0x15a2506c65505ca)))) (q (q (q (w 0x1612507c6d90e06 0xa7c4684a118e1e 0x285623584d49427 0x27f250bc5f30c2d) (w 0x19341614a19858a 0x4400b87168587 0x192a50dc7f10036 0x27944404a1d8b9e)) (q (w 0x28863018626943f 0x288e13785b710dd 0x8b411082df1301 0xf8c1eb49818caa) (w 0x10f41fd89c4944b 0x150c1a18364938b 0x28a63018620944f 0x28ae20584f50c25))) (q (q (w 0x1882516c58d0a69 0x28be0e188d30aea 0x14b2518c01713e5 0x1b62519c6410b9e) (w 0x268251ac4a10936 0x1f9a4d0c81b0036 0x15fc31d4a37898e 0x28ee26387d49473)) (q (w 0x70a51ec3dd09b1 0x97251fc22d0442 0x982520c14d0292 0x28fc17f4a438ba6) (w 0x10e42ea8532948b 0x292615b8a40948f 0x282e19f83451415 0xd8a525c3fb01b1))))) (q (q (q (q (w 0x288a526c89b0666 0x8240c04a2385a6 0xd72104c5330a5a 0xd7a527c365005a) (w 0x163c4784a518666 0x15cc246883294a7 0x88c042809a9067 0x1644174864294ab)) (q (w 0x29163e48a4494af 0x29660a1814504e1 0x23f60ba88fd0b0d 0x275616889d505ed) (w 0x69252dc9bf0f6d 0x276426b4a5d82a2 0xc7c365870293b3 0x75401186cb8ad2))) (q (q (w 0x5d41364703881a 0x5dc1384a5f85a2 0x14840bb833a94c3 0xee41da85208677) (w 0x16b24ecc9d914c7 0xbe2532c5450b12 0x12f42174a67842a 0x16242a1852c94d3)) (q (w 0x27be2f589ee94d7 0x97a536c29d0c29 0x32412f4a6f8572 0x12e41f084e294e3) (w 0x4c4105808e94e7 0x17437e4a758266 0x29de07e8101017a 0x29e603380cd0205)))) (q (q (q (w 0x1bf20ebc5e103ad 0x18e253dc0e301ce 0x125c2134a7d892e 0x2a062b6861e94ff) (w 0x21ba541c1090df9 0x16244c04a85892e 0x11c4b449818bd2 0x2a1e2b785b292d3)) (q (w 0x245a544c0e50df9 0x36c2144a8b8ca2 0x2a3e02e8314951b 0x1bf2548c2470df9) (w 0x39c0804a9380c2 0x2a5e07186fc952b 0x252254cc4971355 0x179412f4a9b82ea))) (q (q (w 0x3f40228102953b 0x28ae2f88a2a953f 0xd82550c9710a15 0x1b1418f4aa387b2) (w 0x1d404f4aa58cc6 0x15c40b48506954f 0x2aae23588369553 0x2ab605d80c70df9)) (q (w 0x141a322c2e90c89 0x12444234aaf89d6 0x221c1e14ab1857e 0x2ace1fd84168787) (w 0xc0432382030555 0x16ca55ac8f705ca 0x273417c4ab787e6 0xfcc2714ab9853e)))))))) (q (q (q (q (q (q (q (w 0x9b255ec4411577 0x2af255fc143028a 0x16ea560c65f096a 0xd420d4ac38be2) (w 0x11ac4df4ac5882e 0x2b260558308958f 0xc3446c86450fa9 0x2b2e11d85ba8c8b)) (q (w 0x16443234acd861e 0x2b461078136959f 0x33c5644ad38c8e 0x2b5656387b69593) (w 0x16243e3853b0a41 0x17c43ea86410afe 0x1f0c187830d0b76 0xfcc22084da95af))) (q (q (w 0x2b6e225841a95b3 0x27da56ec1b10dc1 0x161c29487c70bd2 0x1f54187836f061a) (w 0x27de35a870f0a53 0xb2c3e587431572 0x2b7e16682d305a2 0x2b86030844b01f5)) (q (w 0x2b7e56f81390e4a 0x8540e180850e49 0x27dc3e68747038a 0x2b7c267861105f2) (w 0x42c08481370612 0x9ac24b85bb0bde 0x10ac21380db04ce 0xc3c3e58743061a)))) (q (q (q (w 0xb3416982d10596 0x21447149f79592 0x238e3e6874700e2 0x17fc32585cb15b5) (w 0x238c2874adb8bbe 0x2b7c499813695bf 0x424248830915b6 0x1f5456482cb061a)) (q (w 0xc344994adb85a6 0x2b7e1a0852c9267 0x1f42571c5e90b2a 0x27de3db89f715b6) (w 0x1244162890f0611 0x243e09c87250212 0x27de1868a7f13ed 0x16ec37086fb0a51))) (q (q (w 0x10ac24b826704d6 0x2b1c3e885ff084e 0xb4c16687d513ee 0xc3c18682cb05a2) (w 0x23409b452986ea 0x1ec0e1801105d2 0xa4c184812500f2 0x36c179810b0212)) (q (w 0x118426787d5092e 0x296c46c84270856 0xc343db840f0162 0x14a418587cd0e8e) (w 0x17fc2ef89fa8df7 0x27de17982930922 0x27ee13c816304b5 0x2b6e2f485890c81))))) (q (q (q (q (w 0x1bea572c30d11b1 0x14a457287d513ee 0x9f410d82c695cf 0x1c407c8097024a) (w 0xc2406d806111c6 0x1e2c08484911062 0x2b9c09c890f0e4a 0x2b2429487cd0e8e)) (q (w 0x25e08687a10df6 0x133c4e681eb1191 0xbcc17882510bea 0x8ec14e88e10b76) (w 0x2400187cb0e86 0x2b841844003861e 0x2b2409c87250212 0x1dcc13c88209193))) (q (q (w 0xbcc14981090612 0x36c001878b1192 0x25c3e8842b084e 0xc3429486fb080e) (w 0x2b7204bc7a1021a 0x238414a85bb03d6 0x11844fe878b0476 0x1d0c31589f714b6)) (q (w 0xa4c1ba830f0f96 0x1f4417b82f30392 0x38434486ae86eb 0x1f2c3a18831052a) (w 0xa9a003c009000e 0x267c00387cb0e86 0x2617982f70392 0x14a618782851369)))) (q (q (q (w 0x252c11c89f304c5 0x22642dd85e71246 0x2b1c2f8878b0f6e 0xc3c4cf8009000e) (w 0xbdc0e482930f76 0x20d2004c2f30a52 0x1edc344c3fb087e 0x1f541ba8ac70df7)) (q (w 0x3ea004c7bb0012 0x31c0308375888a 0x4e439281090612 0x19c07d406181d2) (w 0x2c420183151193 0x26a4222840f106a 0x17ac074830b0e8e 0x2416987d51476))) (q (q (w 0x1eec3d087bf00c2 0x24da004c7bf012e 0xfa400840618962 0x3a425a883d09ba) (w 0xf8426e40978886 0x25c18448e38962 0x17b44f640978f9a 0x6c1f48934921f)) (q (w 0x110c3e688e3012e 0x238e186842a812f 0x2c4067840f0f6d 0xc2c226806701f6) (w 0x25c3dd88e301b6 0xc2204bc10d0012 0x14ba04bc0970212 0x194c45949378312)))))) (q (q (q (q (q (w 0x2424280969353 0x1edc23089be8013 0x2604b8009136b 0x2b404bc44b01f9) (w 0x2b244998096939b 0x3a44ae4097936a 0xc2404b87bb087e 0x25e4da8ac9139a)) (q (w 0x1072464c8c90611 0x1dca499c5e3064e 0x25e004809704f6 0x188a4e6c2bf0c49) (w 0xb943eb82bf0b7a 0x1f5424b86510bfe 0x2b1c46c84270fa2 0x113422287bf0f76))) (q (q (w 0x27de186844b0f6e 0x2232570c2331179 0x3f2573c6550466 0x1bc07f4ae984f6) (w 0x2b4574877295d7 0x2b2420c83290612 0x10ac3dd4ac993ee 0x2bb618680db01d2)) (q (w 0x2162464c1091191 0x2bb446448598bda 0x25cc004809713ee 0x241858ac90f6e) (w 0x13243234009812e 0x177c4cc40978b1e 0x26661f984dc9193 0x142a564c5ff116d)))) (q (q (q (w 0x9c07d4aed8a9a 0x295a577c0c7024a 0x1a407c4af18bfe 0x106c1d2841c95e7) (w 0x2bde2f8886e95eb 0x1442194af98faa 0xd2c2184afb885e 0x2bfe2b6850695fb)) (q (w 0x16c2580c04f0869 0x127c57b4b03846a 0x2c1e0588250960b 0x3ea584c0cb01f5) (w 0x32c22588e301b6 0x2b1c32687d09617 0x2b943ea8b0b0f6e 0x5a585c00900ba))) (q (q (w 0x177c42f4b0d898a 0x2c3e1fd843d10bf 0x14a40e48007054d 0x1d0c17b82f3133e) (w 0x24a2003c2d30f96 0x10fc153c5df0196 0x182c003452987f6 0x103c0588374800f)) (q (w 0x1c9402b85290f6e 0xbb433080070272 0x1eec07584cd0616 0x25cc07d40078faa) (w 0x1c9602e83758616 0x2c32494c0eb088a 0xd14587843108ba 0x1f3449487b7087e))))) (q (q (q (q (w 0x34407e445d81d6 0xbf2494c277087e 0x24a456a497385ba 0x1f442f88acd0f16) (w 0x3ac00387a108ba 0x10c2003c7d50f76 0x3ac1a284451476 0x2c2c3dd80070c56)) (q (w 0x12444f40078012 0x2c44fb80fb057e 0x17fc4df840f08c2 0x3ac1858ac70fa2) (w 0x1f4222ec6fb0bd6 0x2b342f886fb8a52 0x1f5407589290f16 0x17407d445d88ba))) (q (q (w 0x118405889f7113f 0x11743db89bf081e 0x5a22ec0eb0616 0x21a41a58af508b6) (w 0x1e2c21880d10bce 0x17c457b8acd092e 0x10fc1fd80eb0f9a 0x1a243ea434b8df6)) (q (w 0xd2e22e87a10696 0xdd407e805b04f9 0x103c0588009058a 0x14ec3e343758616) (w 0x10d43e1834d09f6 0xc3c18585bd0bba 0x2bec54287d4869b 0x188c2e385ef0bfe)))) (q (q (q (w 0xd363128563069a 0xdd41a685d11139 0x26fc230800901d6 0x2b1c3e884450f42) (w 0x2422e834b0f6e 0xb2c567434b800e 0x125c26782f3058e 0x2b943ea89bf084e)) (q (w 0xa4c3e68747061a 0xd344fb87a0869b 0x4940f381c2869b 0x16f424b810b0c8a) (w 0x2c42ff8623084e 0x1894572840f0faa 0x1f343a3830d069a 0xd3620389b50616))) (q (q (w 0x1eec1a68ac70fa1 0x238c06d8724869b 0x2c221a6c7bb069a 0x112c02e87b701ce) (w 0x241a5834d0f6e 0x13144d54007800e 0xd362ee8a808697 0x137a1bac44d09bd)) (q (w 0x12d4436445d8cba 0x1eda322c44301d6 0x2c420786fb8196 0x3ea434c30b0e4b) (w 0x1134434889d81ce 0x2400387bf00ba 0x261f484dc800f 0x21a61f4832306bd))))))) (q (q (q (q (q (q (w 0x296a494c4b31579 0x4ca4dac461090a 0x58c13049f781b6 0x296e10185a89477) (w 0x194c3d08af90fa1 0x139424b865f0cb2 0x2bda540c3f309ba 0x11345404abd892e)) (q (w 0x91c20180ae9503 0x5a56ac0e5017a 0x2a02454c83d1152 0x180c51f49b5936a) (w 0x28a62b68a289503 0x2bf2572c1ff0b5d 0x19c3ba4af981d6 0xd1443488a88eeb))) (q (q (w 0x3ea434c05d01d6 0xffc49948a98162 0x2c26275850a95fb 0x259a585c4b909b9) (w 0xb4c17849678bba 0x2ac62ef8ab0961b 0x2c461e383c90c8d 0xd92561c30f1585)) (q (w 0x19c1af4b1380de 0x17b41a18534962b 0x2c6624484dc962f 0x2c6e11d82d304dd) (w 0x93a58ec40115f5 0x100c42c4b1f853a 0xfc403b809e9643 0x17fc16289669647)))) (q (q (q (w 0x16cc1e485aa964b 0x2bc63268af0964f 0xd72594c491082d 0xcfc1f18549064e) (w 0x2cb60a885089657 0xc22597c5930b55 0xc22598c0eb01ca 0x2cc421a80af068a)) (q (w 0x54c47e4b33800e 0x13fc2fa897f0a42 0xc3429d8ac30b76 0xc2c3e5874306de) (w 0x1e821b7c23b061e 0x195416580038006 0x1efc24b8ad70c96 0x13b42f7823b136a))) (q (q (w 0xdbc3e385890bd2 0x23f656685f10faa 0x2b5e21386890f75 0x1f54203830d11fa) (w 0x12443e88acd0be2 0x2b5e1868ad6966b 0x10cc59880cf1185 0x178c21f83fb0bd6)) (q (w 0xb2c17280029187 0x36c09989b50f7e 0x125c46187bb11c6 0x1f54203800715ae) (w 0x12443e88acd0be2 0x3ea001cb350f86 0x17418448c381d2 0x2b5449188c3005a))))) (q (q (q (q (w 0xc3421387bb087e 0xc22016c0d1000e 0x2b5406c8b3110da 0xb424b800707f6) (w 0xc241ff867490db 0x4c407d804300ce 0x21b43dd88e301b6 0xb424b80d1000e)) (q (w 0xc3c5802d8896 0xc20587b68007 0x102a001c30b08c2 0x2b1c3df430988d6) (w 0xb43db486d936a 0xd1c296402d90da 0xb601687d090db 0x106c19485c51665))) (q (q (w 0x248e1fd80030832 0x1efc3e88ac70df5 0x23f421346fb936a 0x1f1c2f489230f76) (w 0xc3419387c306de 0x106411d8ac30faa 0x2b1c3db86fb0006 0x1efc3e8802d0f16)) (q (w 0x2b1c3db844b136a 0xb64da87bf0fa2 0xba416387250241 0xc2c3e687470266) (w 0x1f540168003000e 0x125c47180db11b2 0x26d43df830d084e 0x1e06d82708007)))) (q (q (q (w 0x2c403784451185 0x1dcc29487b7081e 0xc3dd802d0616 0xb61938ab28007) (w 0x10ca1b7c3eb06cd 0x12fc21946fb8802 0xfcc1b347258802 0x1f0e05f8afc8f77)) (q (w 0x192a3e3c05d0201 0xb2c178487d90fa 0x15b4326861e9187 0xd9a471c5dd0bfe) (w 0x179c13048fd80de 0x1184313492381a2 0x58c05e8260936b 0x1bc0804ab38bca))) (q (q (w 0x281625b8a049587 0xcca563c1e102d9 0xe9e1ae8a4f074e 0x194c1bd83e514a5) (w 0x4400d870a94a7 0x2412566c7e3002e 0x1994160890585ce 0x2b5611782230386)) (q (w 0x2b5e05e80cd0e15 0x2bf605d80c70e15 0x9c416680a111a1 0x972468c26d14be) (w 0x2362598c163048a 0x86443b4b33866e 0x163410e85aa90ef 0x6a259ac625058e)))))) (q (q (q (q (q (w 0xcca59bc17d043a 0x14b220ac035082a 0x11441bc4b398bd2 0x17b44fc4b3b8736) (w 0x16242f4853493f3 0xb5c16c8880967b 0x5b601b816c967f 0x9640d581fd034d)) (q (w 0xb1c510425991a6 0x2d43394a218386 0x193c4a34b418166 0x5a2e5c5d10b96) (w 0x70a4a3c3e107d2 0x187c0f28b438516 0x19cc59d4b458c46 0x185c12886150042))) (q (q (w 0x9c0d04b47849e 0x1d241284027805e 0xb62f1802c8e93 0x29a62f5840114d1) (w 0x2d26037844b0205 0x1e8a5a5c06b01f1 0x115437c4b4d8812 0x9442148b41169f)) (q (w 0x18625a8c51d0b76 0x1acc2378b5383a2 0x2cc5a0866f06f2 0x2d44128824f016a) (w 0x14742dd84550776 0x2b725a8c4290856 0x11545a8829b053a 0x10a4215851d0b76)))) (q (q (q (w 0xa845a9824e95bb 0x9c4020842a96a3 0xed419e4b5381be 0x2d5e24f842896ab) (w 0x2d660a08145163d 0x1cea5adc6d90bf9 0x11143a74b5996b2 0x292e21e8a4a96bb)) (q (w 0x2d7e05e80cd0de9 0x10a206cc44b01b1 0x13f25b0c64b092e 0xd0c4bc4b638ac6) (w 0x2d962f8876a92f3 0x9824dac9b50815 0x36c0804b678bb2 0x16c5af80fc96d3))) (q (q (w 0x1cdc52c80db16d2 0x25b4037825894b3 0x4fc2b6850712e2 0x1d5c0b185e10ec2) (w 0x2da613c873684b3 0x24ca52cc44d14b2 0x245a5b5c3fb087a 0x1c725b6c5890bd2)) (q (w 0xf641fb84d70272 0x158c2b689a68e3b 0x10942a7871d0b52 0x50c29185250afe) (w 0x14ec12c471d828e 0x1d3c39b871d0a72 0x2da452c8753131e 0x50c13882cb0ed6))))) (q (q (q (q (w 0x8cc5224259828a 0x4fc15c82ff12ce 0x1d3e5b485e10ec2 0xb2c3a782590e7d) (w 0x96655f876b0bfe 0x2db44c7c2cb157d 0x9663b582590eb6 0x4fc3a78a8105fd)) (q (w 0x263c15c8b690ec2 0x1d3c4f0873e8e9f 0x1d3e326825984b2 0x1cfa4f6c4eb13d9) (w 0x5140a188c50cb6 0x9663a7876b04b2 0x1d3e32585d10871 0x29160a381450b75))) (q (q (w 0x29662f8849f0c69 0x1d2c540c46b0819 0x19d23a5c0b101a2 0x2bca33ac3ff0212) (w 0x1bc07c4b6984f2 0x9c45b8c0db16df 0x9e45b9c143028a 0x9643b3874b0e6e)) (q (w 0x19402d86f48e97 0x1cdc084827901f2 0x36c16584bb0266 0x27841388abf0ed6) (w 0x1d2c3a981450286 0xbf439f46f58192 0x5f4516474b8dea 0x1bd4415873e93c3)))) (q (q (q (w 0x3e2516c5d70b82 0x9c406d806f16be 0x9d40a28143116a 0x2d7e37a873f0466) (w 0x82452285e916c9 0x3f407c835700ba 0x9c406d82770192 0x9643b381450286)) (q (w 0x150c51686f50e7e 0xaa4598435796be 0x1d2a154c2750bca 0x263c37a873f056e) (w 0x1cfc154887704ea 0x1cdc3b0813f0dea 0x17cc3838586827f 0x1d7c3a181ad0be2))) (q (q (w 0x9643b389a70aca 0x51c2928523077a 0x1d6c09f87570a76 0x5142dd814306ae) (w 0x6b65ac813f828e 0x1dac4d282330e6d 0x93c2f8873f0526 0x5040a28a45035a)) (q (w 0x23ca0d6c13f0e76 0x113443d425988c2 0x24c21abc6590553 0x122c1ab46f5889a) (w 0x1d0e0d687670e0f 0x189a3a5cb730e6d 0xea419985dd0ada 0x102c23081250062))))))))) (q (q (q (q (q (q (q (q (w 0x1c721d4c4070632 0x259c3ad87570a76 0xb2c3b5864d16da 0x1cfc55f827111d6) (w 0x93c149873704f6 0x1d9c0a081430e96 0x5142dd85ef035a 0x1cec3a18753028e)) (q (w 0x5141294147827e 0x2c409f873b0282 0x9ec1804147828e 0x1c7610d893e835b) (w 0x16ea39fc06f01f5 0x111c27247438bee 0xcd41b1474b87e6 0x5140a180068ea7))) (q (q (w 0x9ec0328102800f 0x51629d897e8287 0x21623abc0e51641 0x177c4ca475b888a) (w 0x51c5ae475f87f6 0x1d8615f88a0828f 0x1cfa3b3c0b110b9 0x50442e80070162)) (q (w 0x1cdc09f873b028e 0x4fe18786de800f 0x13a20a0c30f0db9 0xe9420a4147861e) (w 0x10563268b6c861f 0xb2274c0d115ad 0x112c3e1402d887a 0x1b7e22287568dbb)))) (q (q (q (w 0x1f0239bc65b0ec1 0x14ec4e9473b8ca6 0x1d862ee8a288eaf 0x2c923b5c44d0ee9) (w 0x151459b47758c9a 0x1f0e21e8b2a8f83 0x2cc243dc5531675 0x9e455949318bca)) (q (w 0x263e2a289e092ff 0x273a4cac53b13ad 0x111443449a788de 0x274e1c28a5290d3) (w 0x245238fc6510e3d 0x1784517491585a6 0x27862a28b3493af 0x14c629885c90a69))) (q (q (w 0x27fa29ac24712fd 0xd4526497f88de 0x14ec397403586c6 0x11a41bc49ff8e5a) (w 0x6c5184a2988c6 0x28be0aa8252945b 0x233a518c0071549 0x11fc4494a458c9e)) (q (w 0xa0c13648938c02 0x16e42914a538502 0x136a2dcc1ef03da 0x2732552c3f3088e) (w 0x9e45384ab38ca2 0x3ac072871494e3 0x1ac437784a8957f 0xde4233840a95af))))) (q (q (q (q (w 0x2c8600386731462 0x2c9606e824304e1 0x2cae23789010815 0x102c30b80231425) (w 0x2da509c007081a 0x2cc600386630cfe 0x27a259ac27916dd 0x2cde13b80d102c2)) (q (w 0x192a59dc4490205 0x38c38d4b598b2e 0x3444f44b5d81ce 0x2a7c18849e984ee) (w 0x97c2ec8247083a 0x2cdc13b80d10bce 0xadc4f481490896 0x37406f8b3093d3))) (q (q (w 0x2d7e2458626966f 0x2d961f7848909c1 0x24f25b6c29f0c2d 0x78c5a1493d85d2) (w 0x4c408f81210416 0xf407041e38266 0x10c2105c26f04da 0x250a024c0450092)) (q (w 0x29424a1c5ed0686 0x18d2528c00d00b2 0x18da5a1c5f70946 0x1b5419e4b73905a) (w 0x2dde4bd84dc96eb 0x1c25184a51101 0x17042ea841e96f3 0x135c1c884d496f7)))) (q (q (q (w 0x2466003891896fb 0x198a4a6c0071299 0x1c0054663800e 0x199e00386668017) (w 0x19a2339c0070ce5 0x1c3374669800e 0x1ace00386b28cdf 0x1aba35ac0070d69)) (q (w 0x1c33646af800e 0x1aae00386aa8cdb 0x287a0d8c0070361 0x1c4404a1f800e) (w 0x26c600389b09103 0x234256ec00715b9 0x1c59f48d1800e 0x1d260038748967f))) (q (q (w 0x2d025a3c007168d 0x30c37e4007800e 0x19bc35381789683 0x27b62a089ec96ff) (w 0x22025c0c66f0d65 0xde25c1c6e3042a 0xe5c2b54b85800e 0x56433786a08ad7)) (q (w 0x2e26252863a970f 0x16ec206845316b5 0x2e2e24f863a96b7 0x6c00880170e35) (w 0xfac2d44b8d8ffa 0x19cc1bc4b8f8ae6 0x17cc2b288809723 0x2e4e30b86190bea)))))) (q (q (q (q (q (w 0x2e560f381e50249 0x14c4481c14b1205 0x1ab43738470972f 0x9440108b8688e3) (w 0x7d447046ad849e 0x119c59f888110ca 0x1b9e150829908de 0x23025ccc153049d)) (q (w 0x2845984b9b888a 0x127424c86da973b 0x2e862258418973f 0x1e0a5d1c329019e) (w 0x189440b4ba58466 0x2e9e2ad846108d6 0x14ba5d4c0cb01f9 0x66449b4bab8a7e))) (q (q (w 0x21b20ccc55f0aba 0xcf2436c55f0aba 0x20c2368c6db0da2 0x178c282493781b6) (w 0x2eb62af855b064e 0x2a8a5d7c5490a09 0x33c59d4aa3866a 0x2ec614c87a29677)) (q (w 0x2dd25d9c5e90c85 0x232440b4b758ce6 0x21b64368180976b 0x5b6283816d0a09) (w 0x3e2436c86d0a5d 0x3742144bb7818e 0x2eee19a84269773 0x3343614bbd892e)))) (q (q (q (w 0xd1c37a8bbf817a 0x14402681369783 0x13c02581369787 0x253e027894e978b) (w 0x6f42ae855f10d9 0x102c0118b3690db 0x12143f1842b16ee 0x125c14e84dd08c2)) (q (w 0x1fc41698af705e2 0x1f3419a886d0bda 0x1ec432c88170422 0xfe42d486531036) (w 0x2e9411b855d0ab6 0x23925e3c1bd0372 0x2bdc027804b092e 0x196440b85310302))) (q (q (w 0x16a4329881b0f62 0x8dc2ae855b07f2 0xfe60de81b9174a 0x136028804d11c9) (w 0xfe61fc844d178d 0x206c19a88d90fe1 0x1ff443685e90bda 0x132c5e2486d87f2)) (q (w 0x2ce42f682eb0302 0x7042ae852d0a62 0xfe42af8389070a 0xfe64368ba5037a) (w 0x3ec06380bb0625 0x2f1e162881690db 0x21f21fcc54307f1 0x844451487d8bd2))))) (q (q (q (q (w 0x206a451cba50f62 0x8442b088a310fa 0x21f65d287b10aba 0x1e6c06d80c916d1) (w 0xb2c0b988e104e6 0x15842f4864b0a5e 0x1fc2451c55f0aba 0x228c40d849f121e)) (q (w 0x157443e81390e62 0xfe45d287b10abe 0x141a43ec7fd0a86 0x7040de880710d6) (w 0x1fc2435c55f0ab6 0x14c42f68335084e 0x15742a1887d0a5e 0x244c13648a38abe))) (q (q (w 0xb4c4518173121f 0x2e943d8887d1036 0xa4c4b0879a90fb 0x5cc0c782f111c2) (w 0x192c0cc852f0596 0x15842a1887d0bd2 0x1ec4108855f0aba 0x96a0ccc3f9174a)) (q (w 0xb2c1788293177e 0x15742b085e90c96 0x5fc5d287b10422 0x21f61fc8189031e) (w 0x14b405580d30625 0x96c12e85bd0266 0x9cc149823901b6 0xbac1698b0d118a)))) (q (q (q (w 0x63c0c4887d1036 0x1d942ae817302fe 0x8442af81c1037a 0x9765d287b107f2) (w 0x97429882791781 0x9760cc83f90aba 0x205c29785bd16bd 0x2384149829d02e6)) (q (w 0x156c2ae856105e2 0x2e943d882110abe 0x206c2f4864a8ecb 0x15742b082cb05a6) (w 0x9743b2879a90fb 0x2e943d8887d0332 0x15141fc41998a86 0x1d9648a881a84bb))) (q (q (w 0x9762ae825d0a61 0x5cc0c98b390ec9 0x1ec42af855d04ba 0x66424b83f9174a) (w 0xd0c5de87f084bb 0x2e620ccc25d0332 0x8d4398425d8536 0x1ec43fe83f98272)) (q (w 0xa743cd4765974a 0x1d945af8a71102e 0xb4c58682f70526 0x1ec4108855b0ac2) (w 0x1d962e685bd174a 0xd8243ec29314e1 0x54427f83190b4e 0x125c0378647034e))))))) (q (q (q (q (q (q (w 0x15742158429066a 0x66440784e70a76 0x1fc443582cb04f2 0x16f43b2881b0bd6) (w 0x21d603788749147 0x228e13c88a301b6 0x844451887d05e1 0x2e943d885bd0b9a)) (q (w 0xa4c14e8bb49147 0x2e4a48ac55b0ac2 0x115437084a9099e 0x10ac21485bb066e) (w 0x1bbc0d884e70f9a 0x23425ccc5510d56 0x5545cc80df04d6 0x93c12882cd02a6))) (q (q (w 0x1f342a882f105f2 0x203c11d8a5f0422 0x23465d287b10332 0x102c01180b30cd1) (w 0x189c2308b53081a 0x245435788170fc6 0xa4c14d829d052a 0x156c2a8856111a2)) (q (w 0x203c11d8a5f0f9a 0x2e665d287b10332 0x245440b89b50fc5 0xc641278293053a) (w 0x201c283850502a2 0x228c3cd823b1732 0x1d9440d85eb0fe2 0x157c2ad85610b7a)))) (q (q (q (w 0x189a3b2cba50f62 0x1f8c2ee850504b2 0xa4c14e8915102e 0x9662af855b0ac2) (w 0xd3a451c15111a9 0x11341b280fb00a2 0x494324809500d2 0xc2405884610ffa)) (q (w 0x205c164840f0816 0x178c2ee83190fc6 0x96445185070a12 0xe140e081b90846) (w 0x664125855f0ab6 0x192212ccba50f62 0x11840588125046a 0x1f8c164840b081e))) (q (q (w 0x14242f185dd0632 0x7040dc88a30a0e 0x92c5d2855f0ab6 0x3ac07286c28383) (w 0x104c058844501fe 0x65c0b2831908c2 0x141c2828627032a 0x245440b87e30bba)) (q (w 0x1fc40e08293053a 0x157c2ad856104b2 0xd9a0e0cba50f62 0x1884222806f0b4e) (w 0xa4c2ad829d102e 0xc645d287b10ac2 0x13fc126841284b3 0x1584313846104b2))))) (q (q (q (q (w 0x201c273853b0ab6 0x205c1498199101e 0x1ec448a87e3053a 0x9342074259974a) (w 0x139c29d88a389fe 0x24543f18199101e 0x18925cccba50f62 0x156c5dac48b0cb2)) (q (w 0xcd44a68520977f 0x206c1ae8139131a 0x8d432685a70e62 0x1ec43e6855b0c4a) (w 0x203c273853b174a 0x2f0618d83190332 0x16a439883d911b5 0x1ec42ad855d046a))) (q (q (w 0x118430d8bc9974a 0x2efc3fe84451782 0x205c3f182591732 0xa6c14e8295122a) (w 0x201c5d287b10526 0x264c40d42598382 0xb2c2ae856105a6 0x264e586881a8c37)) (q (w 0x84412c861b05e1 0x9665d287b10eca 0x2e665d282d30f61 0x2e6440d84bb0c95) (w 0x2efe2ae85610596 0xa4c14e8bb5102d 0x8442ad8bbf05e2 0x28ba5dacba50f62)))) (q (q (q (w 0x1abc3348bbf816a 0x1d5c06e823b14be 0x15442ae856116c2 0x203c5d287b10f9a) (w 0xfe417b4bc18332 0x1ff45d287b10422 0x2f043f14bb5976a 0x1ec414d8295122a)) (q (w 0xb2c5cc881b174a 0x70440387f1176a 0x2e6446882590eca 0x201c12c87f1176a) (w 0x1b0a0e0c7650382 0x69c07380e302c2 0x1cc4064806916d2 0x84413c82f90272))) (q (q (w 0x12ec3fe8ba50f62 0x1d942ae85610c96 0x84446181c10f36 0x8444c98ba50f62) (w 0x21aa12ccba50f62 0x2de2435c8070bca 0xb4c43788650b06 0x1ec43e685510be2)) (q (w 0x230e0cc880f174a 0x23460a2842504e5 0xcdc23584670951 0x90c134842b1426) (w 0x1ec43e685510b76 0x203c0bb8175174a 0xc740ab49158332 0x183c308840b09fa)))))) (q (q (q (q (q (w 0x1aac34f86ef122a 0x154446881750d5e 0x664407853b09ce 0x2e943d88297053e) (w 0x183e13c887482af 0x2346214887581b6 0x1ff20abc79b02ae 0x192c24b84bb142a)) (q (w 0x15840ab82cb05de 0x206c5d287b10aba 0xa7c14b89a71186 0x17842f388170fc6) (w 0x55e3cd8ba50f62 0x1e6c0a88279034d 0x12ec26b87fc9187 0xbbc40d864b092e))) (q (q (w 0x15742b082cb05a6 0x3e412b81a6922b 0x8e413780db04f2 0x21ac12c815710fa) (w 0x1d940e0879b0fe2 0x192c5de836084af 0xb4c48a881b07b2 0x13fc18c82570596)) (q (w 0x139c2ae85611186 0x203c435853b04b2 0x1d940e0879b0332 0x95e3f88ba50f62) (w 0x674014805f0d85 0xa4c43e824704ae 0x1fc4435825902ae 0xa60e0879b0eca)))) (q (q (q (w 0x17e0e681d509f9 0x9e406480e901f1 0x55e01481c10f36 0x186c178829312c1) (w 0xa40ab819d032e 0x8443b281c10f36 0x206a014cba50f62 0x55e30d82d30bd6)) (q (w 0x65e29d8bad100d 0x67614a829b0d69 0xa7458641c19452 0x1114035836484af) (w 0xce406f842a84b3 0x153c01487828c37 0x38c57940298f06 0x18fc09847658176))) (q (q (w 0x26407c8115025e 0x1aba08ac08301ce 0x119c309463f8d3e 0x36c454486b8be6) (w 0x10c243ec429081a 0x111421848a981d2 0x11c0c881849187 0x24560298b008323)) (q (w 0x156c0c981890a0d 0x178c2afc0290abe 0x6640c1802892c3 0xcd43dc4993837a) (w 0x6440b98447028a 0x6644078029037a 0x284e4c98961100e 0x161c580c6b50e1d))))) (q (q (q (q (w 0xa0402f81f91733 0x1cc409c82f905ee 0xef427382110aa2 0x284c3fe81451292) (w 0x64c0cb8ba50f62 0x203c4c98961100e 0x8d401481730332 0xa5c17a4a139326)) (q (w 0xe6c319894d1386 0x136426b81d108a2 0xc641ec84ff09f6 0x112c09c836306ca) (w 0x6f40c882110f9a 0x51419a858109ce 0x1ec44a482350e62 0x5cc0c98197174a))) (q (q (w 0x284c4b088070052 0x65e4c98199101e 0x65c3fe84470f71 0x25844038145066a) (w 0xa40c881731326 0x65e0cc880f037a 0x1ee411b8a510309 0x6e42768145066a)) (q (w 0x5cc4078ba506fe 0x6f40cc80290322 0x61a0c2c3f3032e 0x201c2a4836500a6) (w 0xa40c883f3030a 0x1422029c199037a 0x14a0c2c1930312 0x93a029c7fd089a)))) (q (q (q (w 0xc2440b423782a2 0x157c0c285dd0632 0x1f8c014855b0f06 0x1f8a0c2c053032e) (w 0x14ec27381971146 0x6644078185100e 0x169c5d38bc885eb 0xd8402981970fc6)) (q (w 0xa4c17a837f8632 0x51419a81bd0322 0x5cc0cc880f100e 0xbe217ac1850052) (w 0x14c10882f507f2 0x1e0c0c98ba50f62 0x13c36142f58052 0x1d940648039166a))) (q (q (w 0x63c09c8731012a 0x51419a818906c2 0x201c5d287b100a6 0x64c0b9880f030a) (w 0x6f40cc80290322 0x6441bf40958632 0x201c0a28335037a 0x5cc0cc880f030a)) (q (w 0x1f8c20780290326 0x1e6c12d80b1032e 0xa40c7818905ea 0x2541848bc6828b) (w 0x8440a2829305f2 0x1ec402981970fc6 0x60c17a879b174a 0xa60148199037a)))))))) (q (q (q (q (q (q (q (w 0x18ea029c5f10c29 0x11944a6409585a6 0x60e24f84d2828b 0x18d20c2c54f0b55) (w 0x13720c8c4a10b02 0x19ba0c9c4b50876 0x12140c941978eae 0x66633687008327)) (q (w 0x1ada17ac3f30b5d 0x110449a437f8cce 0x17841628b5e87f3 0x27b221dc55b0ac2) (w 0x90c2dd44fb8bda 0xfd61fa84dc8abf 0x16be2f984510c25 0x1ade36b86eb08e5))) (q (q (w 0x1ada36bc44709b9 0xa1c0834701872a 0x5e435586a2850f 0x203e4148136900f) (w 0x10aa21dc43b102d 0x16c04747578eae 0xe140de8b6901f2 0x6f447280c904f2)) (q (w 0x1940b081a09147 0x39c13986c302e6 0x9e445180db01c6 0xb4c31580290f06) (w 0x10ec3d88af7092e 0x228e15b82fc8877 0xbd249ac44d01f9 0xa42ad855d0cbe)))) (q (q (q (w 0x124361443b8876 0xbd24aec10112ba 0xa42ad855d0cb2 0x49217ac7fd102e) (w 0x1c238496180fe 0xf04228887b007a 0x2bdc3d1826f0c6e 0xe6c11d82d311d6)) (q (w 0x17c414e8615106e 0x1f342a887b105ea 0xbd63fe843b0f36 0x264e32e848b1399) (w 0x19436149c38ab6 0x2ba454f810301c6 0x2c4226878304f6 0x27b621d879b0f46))) (q (q (w 0x192436180571139 0x48409281090062 0x6e424280cb0832 0x18dc0fa8b788063) (w 0xbf4165882311c2 0x1f8c595878304f6 0xa8414c844d0062 0x1f342a889ed0526)) (q (w 0x270c40b85f10052 0x2572018c43b0f36 0x1e0c13d80fd0176 0x1fc422184b501d2) (w 0xc63fe82f50062 0x61202bc2790de9 0xa42ad855d0ca6 0x1ff4018881b0f06))))) (q (q (q (q (w 0x135c09c87308063 0x16b401883d907ee 0x127c46887828373 0x6e217ac0311036) (w 0xa42ad855d0a9e 0x1e0c018849f0373 0x1ae4152443b9036 0x150c29842a58cda)) (q (w 0xb2c06d880e8d73 0x16b4470827107ee 0x1bc45d854f02e6 0xa42ad83850aba) (w 0x1334265823b04f6 0xc42118389070a 0x1ec43c182f50f36 0x1945db42f58876))) (q (q (w 0xe262308120870b 0x156c2ae864d0309 0x15140c341858052 0x1b0c0b081ab0342) (w 0x1a45b4876501ce 0x6f409c87310877 0x132e13c80310052 0x9e401481bd0875)) (q (w 0x10ee2368a3c837b 0x7b410a82cd1101 0x1f342a882f905e6 0x84c16882f6842b) (w 0x85414b829f0d6a 0x127424c843b06f2 0x132c0de87310372 0x1e0c0c288170192)))) (q (q (q (w 0xc43e685510f62 0x228a0c2c79b05ea 0x61413b802905ca 0x19a20c2c79b05ea) (w 0xb3435741bd81be 0x19042de8620842b 0xa4c14e88170c9a 0x6e60dc87828997)) (q (w 0x9ec32a80291119 0x1e0c17a81b90f62 0x1a7c5c981588373 0x154444086af08da) (w 0xbe22a8c0310f9a 0x15440e38b51099e 0xb44323864d102e 0x8ec2ae82cb059a))) (q (q (w 0x85a2a8c031092e 0x4e406f80dd06fe 0x238413781eb038e 0x842a882f105e6) (w 0xbd43e68251049e 0x126424e81850476 0x132c01887b10372 0x156c2ae85610f62)) (q (w 0x6e424b818505ea 0xb9432a86468063 0xbd40dc84970062 0x3a45cd40318aba) (w 0x82c005868a830b 0x6e62228aea8017 0x69210bc44501f9 0x21740b981510a9e)))))) (q (q (q (q (q (w 0x1ec4014815711c2 0x31c05d86c300b6 0xa601887f10162 0x3e20abc4450e7d) (w 0xa40ab42f580ca 0xdfe2228ac28053 0x132e018827b0fe2 0x1fc413c80c90371)) (q (w 0x1e6a2a8c7830062 0xc43f885510052 0x5cc47040298f06 0xa22adc2cb0aa3) (w 0x1fc407487830996 0x2d433440298062 0x132e0a8885c8063 0x2e722aec27b06fd))) (q (q (w 0x193c3eb4561807e 0x196416289628c43 0xc6c4f5840a8d17 0x1cc61de885a8d87) (w 0x1d5a3c1c4a5084e 0x20c1a747578672 0x1e6e1b0809d079e 0x1ec62c485e9119d)) (q (w 0x285a1b8c37108e5 0x118c36d47cd88ce 0x109c5be84d5076a 0x159c30a47e389ae) (w 0x1ff64e783788fe3 0x2672407c00316e9 0xdd240bc4790912 0x17bc31a481b8916)))) (q (q (q (w 0x17d430a489d8c4e 0x25761858a309147 0x16ea4b1c2d30c6d 0xe5451849c38bfa) (w 0x2dcc28f8272939f 0x2dd437784a905a6 0x26224f5c3bb0cce 0xde24f6ca0d0576)) (q (w 0x128c25285f11656 0xa6c0a98254941b 0x1fc614f87f09427 0x245a50bc64f1591) (w 0x245e2f4859705d2 0x137a51ec65306e9 0x1743894a518ca6 0x32415b816e9593))) (q (q (w 0x15242d9416f84ee 0x28e42984ae98ada 0x2bae2ff834c9473 0x228a5afc6d3027d) (w 0x113446048a3852e 0x25be275896e9183 0x22da5b4c3bd1139 0x155c2dd48b78c9e)) (q (w 0x150c59e4b938ab2 0x109c01185609737 0x158600184290816 0x18e41de85f706f1) (w 0x15241ae4ba58c76 0x2e725d3c44d07e6 0x2eb601f8b9d8006 0x4024f1c2d713c5))))) (q (q (q (q (w 0xb643574bb5889a 0x18e25dbc8230542 0x2ce22fcc5f90502 0x2ef629f858909d6) (w 0x11cc37586c9063d 0x1b6409f4473872a 0x1b1419b81468d93 0x18442dd831f0d8e)) (q (w 0x1b6a0a3c39508e6 0x1422239c46f08ce 0x1ea2362c56d0a92 0xda41b846eb8916) (w 0x10344e7840e86e3 0x114c14286f8939f 0x7de0fb8080850b 0x184a229c84f0f31))) (q (q (w 0x2bac3d5484f8b6e 0x8ec5c94bc18f66 0x1e54471879c978f 0x9dc12d4bc98f3e) (w 0x2f365aa84d29797 0x220a5e7c46b0ac1 0x17244c488cf0516 0x1b14282814903be)) (q (w 0x259c2b685dd0a92 0x1934362c0290bfe 0x26262268aba9107 0x262255dc48b0551) (w 0x196c3d44bd18cb2 0xbc5634bd38cb2 0x2f5632e8800958f 0x1ea25ebc48b09bd)))) (q (q (q (w 0x1ed25ecc6510c9e 0x29a5eacbd917aa 0x16245d94bd981ba 0x2f6e4c487a89767) (w 0x17a427585891755 0x2f7632c87929757 0x8c5efc0030d8d 0x2f8e2e7850497c3)) (q (w 0x14125f2c5c90a09 0x3744b24be78a7e 0x2fa60118b7492cb 0x2f9a5f5cb370855) (w 0xa416f4be789d6 0x70e01481c285bf 0xb721e5c0290795 0xa438f42dd8052))) (q (q (w 0x23de01488f68e3f 0xb02163c029058d 0xa448442c18052 0xaae01482aa9213) (w 0x255a478c02911e1 0xa442849578052 0x2616014898490a3 0x235a469c02911a5)) (q (w 0xa400848d78052 0x77601481dc8023 0x5a10fc029043d 0xa400d40178052) (w 0x1e36014878c8037 0x28fa4ebc02913ad 0xa44c04a3f8052 0x282e0148a0a9303))))))) (q (q (q (q (q (q (w 0x2ad2434c02910d1 0xa45a24ab58052 0x21de0148876968b 0x2b524f0c02913c1) (w 0xa44a34ad58052 0x28860148a20928f 0x25ca0f1c02903c5 0xa451649738052)) (q (w 0x2e5e0148b96945b 0xcf2014c0291205 0x38c38949038da6 0x2fbe05080b697db) (w 0x2fc632f82b712ad 0x2b5a5f9c0110e4d 0xbe25fac42b0776 0xb443594bf7827a))) (q (q (w 0x26be33689ae97f3 0x137a5fdcb3f15ad 0x6c3894bfd8c9e 0xfa41f089a097ff) (w 0x3006431848b09ba 0x1c6240dc64f1035 0x300e008801b002e 0x2fc2602c4611431)) (q (w 0x242c12d4bf184ea 0x195455a490b8162 0x2e165a98b84956b 0x2d4a55ac7391569) (w 0x2b9c55a4b538476 0x269c5c24ab5892e 0x9ec34687850476 0x126424e8003156a)))) (q (q (q (w 0x195c4c44b85881a 0x2ad424b827b0ef6 0x8741604ab5970a 0x1c440b0825b0356) (w 0x210c59a80e301ce 0x153c03780b10e82 0x2d4c0034b858ee2 0xde45c28789180f)) (q (w 0x12641848a810636 0x2e163d98003093a 0x1ea424b865317b5 0x1e7a55acab5170a) (w 0x153c0d58161180e 0x38c07387150466 0x2c41bc806f01f2 0x12641848a810636))) (q (q (w 0x1e1c13d8003093a 0x9ec05886f4970b 0x2e14400840d0f0e 0x2ad655a881d0f6a) (w 0xc1418382b505bd 0x242416f8300856b 0xad615a8219044a 0x2426037854f0f75)) (q (w 0x58c2a585e51541 0x6c00b8bf29543 0xc1c11282de970b 0x16842824bdb8602) (w 0x164415589a50b3e 0x27b432385bd0b92 0x1ce424b865505ca 0x16863be840b0632))))) (q (q (q (q (w 0x2b9a604cab50f0e 0x143c5b04ae784f6 0xa4406d80e70b9a 0x19940858133026a) (w 0x864118822510ee 0x143e172827b05fa 0x14225b0cae71811 0x302e2a5815f0ae2)) (q (w 0x17d41cb8b511101 0x185c30c81e90b6e 0x302c4b982930556 0xc2418c8aa10f3e) (w 0x9ec001849d0932 0x202c119876d0162 0x200432f88f6981b 0x1db413d8233181a))) (q (q (w 0x2d8455a8c09103a 0x25c4149874496c3 0x2d865b0840c8e8b 0x58c2f2874504b5) (w 0x272a604c8430e8b 0x24c08582e713ee 0x7a40f9813b0386 0xe6435784d900aa)) (q (w 0x1a6433b8299071e 0x19a433186ad06f2 0x8ec5a98b51000e 0x2cc01187410f42) (w 0x2c418c8c090f12 0xc6460587710f56 0x125c24e84990612 0x27de3d587b30ee2)))) (q (q (q (w 0x12a2606c6f50f51 0x28c4607c36906d6 0x1c37b80b30046 0xc64604878916a6) (w 0x1e8405889f70816 0x2ad43d587b30ee2 0x27de2068b610f6a 0x1ff65a980070ff9)) (q (w 0x75e2f08a4903ad 0x292616e887705f9 0x1c3b7868d03ad 0xb8418d833906f2) (w 0x17a42bf840b0efe 0x125c17289a30c8e 0x126424e86510006 0x91443b41d78162))) (q (q (w 0x290412d825f0e3e 0x21da38fc5e10572 0x268e4468bdb055a 0x2ad613d86510e7a) (w 0x75c13d871f0ffa 0x12744fb80030162 0x1bf20ebc40d0932 0x251c3fec0110036)) (q (w 0x138c23b83e116c3 0x1dec226845d12aa 0x304643b83049813 0x1d524d1c6511345) (w 0x9ec05889a30dea 0x19440eb8c09081a 0x6b20ebc49713ee 0x302632882bf05ca)))))) (q (q (q (q (q (w 0x75e0eb89f70b42 0x91c07381610e29 0x168612f8b3504b6 0x9ec2f082b9125a) (w 0x2d4c3344c138f0e 0xc205831b173e 0x6aa60ac0b3016a 0x305e13d897302be)) (q (w 0x9bc39a81f70125 0xe3c06d82110462 0x1bc2a680f9182e 0x19dc33d839900aa) (w 0x1c331866706f2 0x202c205823b16a6 0x2d405982bf182a 0x9ec3b680030162))) (q (q (w 0x1e7c24c849d0f0e 0x21da0fbc40d1826 0x22f41808121051e 0x1db405882bf0916) (w 0x10344008bd504f6 0x27dc0eb878703ee 0x7de52b88d683af 0x234c33dc2e9159d)) (q (w 0x7dc2e6825f10ef 0x279c2f085ff0586 0x2b3e3da87410c16 0x1c440b98165034d) (w 0x36c07180e704e2 0x1eac42a806f01f2 0x1c20583790636 0x2b3c3c4823b16a6)))) (q (q (q (w 0x10343b887a10162 0x2b3e17481c290ab 0xc6c3d589e70d89 0x102c003831906f2) (w 0x21543468b53081a 0x182c24b849d0932 0x75c3da87a113ee 0x56c57888d68d8b)) (q (w 0x178412f825b0b9a 0x16f42ce8a4490ab 0x13842ff86230c4a 0x26741d1861e91af) (w 0x1f5c588890d0b7a 0xb1c2ff82e90b96 0x125c37584e111ae 0x2f543da87a90e82))) (q (q (w 0x75e0eb86c513ee 0x272a2e5c5bd10e5 0x259417b866901be 0x2ae435946c585a2) (w 0x21ce36286eb93a2 0x2fbc21549cb8f0a 0x1bc2a78361066a 0x8c4e580230632)) (q (w 0x1b644fbc6810496 0xf641c784d1173e 0x26fc2068499093a 0x26ec37e4a458816) (w 0x2d2c56a80e301ce 0x27c24ddc7390e42 0x18625eac0690a9e 0x2f842dd85fd0ace))))) (q (q (q (q (w 0xbbc0bc851d0d66 0x259459282d1059a 0x1a9405b80050486 0x12745cf86d90d02) (w 0x1cb22fec0230932 0x2f5618c831b17aa 0x36c21583350bfa 0x4e44dd8aa1166a)) (q (w 0x2c41258a4509b2 0x10342058319137e 0x13e40ac49bb83ae 0x2e7c1278b510d3e) (w 0x186430b83970b6e 0x29163c2876f053a 0x301c36286eb0f39 0x10342058023137e))) (q (q (w 0x2e7c1bc86d90dd7 0x126424e838f09a2 0x10aa5f7c40b137e 0x301c2fecb370bfa) (w 0x126424e83791827 0x30562058023137e 0x20b260cc29d0c31 0x306e595861905de)) (q (w 0x8c4df879d166e 0xc4a60ec40b072e 0x1d9411a811500c6 0x1bc1fb88b106c2) (w 0x306440487330a96 0x305418d8397183a 0x26fc0118a450632 0x2fbc26c81390816)))) (q (q (q (w 0x4560eb840d1376 0x2e7c36c85fd1395 0x1d960118499093a 0x18641778b371059) (w 0xe3c1cb8b2b09b2 0x9e4177c7850eca 0x102c01189bf0496 0x1b6460986ea8ecb)) (q (w 0x126424e8b9f06f2 0x26fc20680230eca 0xa2375c1d70816 0x17a42c48bab0c0e) (w 0x1bc1fb82350f36 0x2024399854b1816 0x136409c8c1d1832 0x1bac18d838f072e))) (q (q (w 0x108c08a8765148a 0x8c18c89bf092e 0x4560eb840d0816 0x102c01189bf05dd) (w 0x21ca177c1d7081a 0xf644fb48b18bfa 0x103420589bf09b2 0x12745cf86d90bfa)) (q (w 0x102c01189bf0932 0x17f612581d7081a 0x26ee20583971835 0x26ec4e5caa11011) (w 0xe3c26c8b3501b6 0x103405885fd0636 0xbbc0eb840b0632 0x2ef8496))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,67),(3,15089819494550180372486),(4,1013431976714764493),(5,25994340371182922812669956),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(19,6789194545579405975685),(20,1040433780048076967),(22,125908847091925),(24,119989023840511190087385094),(26,70126110225840184721842312),(36,999917878961578119),(38,9371945897976021762183),(41,69827377856572),(43,123707206213780),(47,468429893160902701),(48,8302025743849005637831),(49,114361021636741),(74,69826371108929),(75,140754602811582),(81,155035032051733),(108,117112082702469),(135,1126021967399051411),(138,349852647448569597684290347410287609176149),(159,222108194734179),(160,224307217989731),(161,972883633726718085),(162,21104030009139818081447655068085469228),(163,1182075624421513838254412326181958480250159108),(171,118208842612884),(172,1315106069726666756),(182,604186074354943536044875022504),(183,1026941674273022120),(184,1026919682631049348),(188,1324114368627269638),(192,95668787273862),(193,572010485164728400),(194,14429618321),(195,126455515504774),(200,572024229798355023),(201,123709488275664),(203,122407539720160235898421252),(204,1643872141999194156),(206,15089914069593136472110),(214,1153027620231151785),(216,1806001728584532012),(220,968375086297038996),(222,14647106643978392584196),(224,17614238568164229386743457245607403566),(225,102266259734690),(235,311992930271486276827269996608),(238,633901773675207329297907171490),(241,8191345249715840270484),(249,3355828239),(251,77380661420849020724936866),(260,74357498236005667501834374),(261,1252047979570151442),(266,14610298723676822290476),(267,118209849245844),(271,869296994543485073),(277,869298094524989503),(283,90713736257586),(299,572025876515299376),(300,1044953325010206865),(301,846777897163456660),(302,454899300049502253),(306,999903582626168967),(322,15053110685878018875453),(323,155037179830299),(338,37480611406061045989883948),(339,139102718173394),(340,17181712604),(341,106115557081250),(346,77380661164109754352869538),(352,103915996954786),(353,140204712566957),(355,139100905914530),(366,106115691282594),(367,1148524020670759074),(368,495453140528439366),(375,343035201771637155427382233873737415581781),(378,828755250236260485),(388,68725986992196),(391,125359158239381),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,1459221259950268420),(409,1026937276964839556),(413,807170154911494033511581073447),(414,1468229558850871302),(421,118761685901447),(422,1153060609606852828),(423,1035945575865442438),(427,16980386012),(439,1044953874564677768),(440,1567320846489067599),(442,140752589668572),(444,15053020595190753755202),(446,923326993851793540),(447,118209849401494),(448,932334193106534532),(450,101166412382341),(451,986377388634980484),(452,103364428988509),(453,119860593524899),(467,71637415128356456358346950),(468,9335178509518388756565),(481,38387453479846891496267846),(485,9445746394416664862917),(486,1144045712428294318),(506,1013431976714764433),(508,123709823836368),(522,140204712976574),(524,990910679573102740),(528,9261364524272049627284),(536,999917878962077846),(539,140202229817479),(541,563003284902903825),(553,8117134914162153488436),(558,9335065933273747882177),(568,262472305979671137239970709570),(569,119688268305299409180672066),(613,11073396756),(628,99515802632276),(632,4612176966318350024741),(637,130857387729111),(644,1062977070777794724),(647,77077212224099430446678103),(660,16980304085),(664,1071984270166769830),(666,125906229469331),(667,8781690634858913120422),(680,11207688245),(685,12819161141),(686,118210453381270),(687,8188084243),(688,3468402264857574277141),(692,1639370194458083372),(693,1639378441399214124),(702,1135037413527748780),(706,1648378493358686254),(707,1648386740299874350),(717,1144045712428351662),(720,628947291368774205591784685694),(727,68726725271643),(732,468430989384081446),(741,1112492474403037332),(764,69825297096763),(771,1148553160883421371),(772,74357940935341590908985522),(774,4612172464368527114300),(775,12148088982),(781,6912925703),(784,9408979023552627589310),(786,1153060608667254972),(788,9002880406064584867988),(798,38387453524891684802445374),(799,1319612968828518444),(802,15101255815),(803,1153061708313116862),(804,108313439240333),(817,1751936540138848260),(818,1148555905367113890),(819,1769950938648330244),(820,1787965337157812228),(821,122058542899350),(822,1751958533056086060),(823,1823994134176776196),(824,3318039),(825,1842008532686258180),(826,959366236499771539),(829,140754602934447),(832,3252501),(833,3318037),(834,3350805),(836,17114521813),(837,1139548161054613685),(838,12415664180),(839,3186971),(840,3318043),(841,3350811),(845,3350817),(847,3252517),(850,3252519),(852,3350823),(853,1769972931565568044),(854,247607957346947703477347958790),(855,1783483730447679532),(856,14499618272979467206722),(857,1819512527466643500),(858,1842030525603495980),(859,307041169819187842248950251586),(860,130857387475110),(865,468429893161099341),(866,119989097627494083740303364),(867,262473514794756239832709087236),(868,262474119626695511910847709250),(869,4021840609817492029444),(872,262474119257666047147430658054),(873,3318087),(875,1013431976714739920),(876,14942340130748496445506),(877,14610298737421724516418),(878,15369674899),(879,15503909011),(880,14757962780698666025018),(881,32039854998555396720312336),(883,2576175536713549185944262510354485),(885,343035366809554582134731885088329786105932),(889,3318111),(890,123707407540372),(892,15053110685878018850874),(893,9076798003793396162710),(894,92368775725188),(896,307041169819187842248950194242),(897,32946918347691286984171581),(899,2072801),(900,1026900988382969956),(901,954843394345042004),(904,864771401797632064),(905,1134987379439861884),(906,1143994578694602878),(907,963850593599782998),(908,1035908187637710950),(909,1008886589873487968),(910,936844941103079560),(911,77078355922229802220986516),(914,1108005919353659542),(915,810728206269186100),(920,572025878461669447),(923,16980222145),(925,1148541614803321039),(927,118758598426772),(929,69825565777970),(930,567035782147082346309694234716),(932,2150098844208105591415719610859524),(933,140752589652181),(935,631423777755100336306609701014),(937,1044953873960206407),(939,56631627538439),(941,127008023134358),(943,1139531666433941652),(944,1153060608197230779),(946,2810145734042719261012853419407271191829291029),(947,9999654948),(949,15369773189),(954,140204712960181),(961,69827377684559),(966,1148541615004549255),(973,574473699359187608764872269960),(977,4026966036),(984,1153061709319823582),(988,1013428676703101064),(989,1044958823105200264),(990,9445881513402145570985),(992,1040432680737775752),(993,125908511531215),(994,9445881489759491457199),(995,118759605059719),(996,73752887558569537844977832),(998,68725584339004),(999,4612172464368527310884),(1001,563000534983155732),(1003,9445881522749001416894),(1009,980480551227332701892322541600),(1016,563017030409134125),(1022,981897982156013702),(1027,32040297616812779986280454),(1031,3763487110841554223108),(1035,1013431426019229760),(1037,140204712927454),(1039,56631359103055),(1040,846777897163497605),(1041,69827377741886),(1042,95118830026900),(1043,8523332619641111781512),(1044,113260906021007),(1045,134153372082354),(1046,8254898198),(1047,1013432525396541492),(1048,4161183766),(1049,1153061709319676109),(1050,140202229817554),(1051,69827377725500),(1052,103366240919692),(1053,116558367064148),(1054,123709488226454),(1055,126456656355462),(1056,1067452076055625780),(1057,12416622656),(1058,119309091897396),(1059,9408979022452780179644),(1060,9003002018649834406069),(1061,12950091770787864870978),(1062,1148524018187550862),(1063,68726725247027),(1064,9445881510652762488994),(1065,14563410004),(1066,42540468506031001307075497059574628500),(1067,119309897203776),(1068,1040450275608510614),(1069,69827377872990),(1070,3557064724),(1071,1139529467276443853),(1072,119309897302080),(1073,139652540383328),(1074,69827377872958),(1075,9445881522748867313852),(1076,125909182636167),(1077,68726725238869),(1078,7969889745238882320518),(1079,69827176415297),(1080,1026943867390058592),(1081,67134066213267951044958179019213504516),(1082,12148088855),(1083,77380661434346623252996258),(1084,990910679573176468),(1085,15053034108739421585474),(1086,7969605981075069919317),(1087,1153060608197492924),(1088,262470492037476332793191841836),(1089,1148557008570138820),(1090,1098981675520925843),(1091,69824827482127),(1092,968383332164452484),(1093,6936804533563641110676),(1094,1153061705292906672),(1095,1148541612990840974),(1096,69825498669118),(1097,140754468692149),(1098,103364026269789),(1099,117660160016436),(1100,9999908916),(1101,1044953874564694152),(1102,626471413061253009550160543838),(1103,118757323341959),(1104,140754468577468),(1105,68726725025851),(1106,468430992873914404),(1107,1044936279962443912),(1108,122060287959238),(1109,1013428677844189334),(1110,572008835897319450),(1111,9445872507302470000848),(1112,20290026505984460051328742076027872442942619865928314831151108),(1113,1153061707440652496),(1114,1040432680804884615),(1115,1148557009979449525),(1116,10134519894),(1117,869295894495019144),(1118,1153060605781278896),(1119,118761551667348),(1120,123705125666961),(1121,122060220711062),(1122,69823350849574),(1123,118759604945029),(1124,1139548160517644476),(1125,1044961022799683748),(1126,274854729019115366590001463342),(1127,9445881522749001547998),(1128,99517144481879),(1129,1139514621721690274),(1130,4026966052),(1131,77380661434348274735349948),(1132,69825498636358),(1133,436899746759057425),(1134,16980336855),(1135,76473561146694288360972484),(1136,4161183782),(1137,140204712960220),(1138,9371945894126522908814),(1139,73753182904656193364131925),(1140,69827377856604),(1141,69823350874150),(1142,77380034150470326601253037),(1143,1153052362061512877),(1144,77380550686333686760734924),(1145,13221199957),(1146,562985691106377760),(1147,1153027619828400290),(1148,114905475416096),(1149,563000535318700052),(1150,1044953874766004393),(1151,1071984268623085677),(1152,563017029805252677),(1153,1824013929413140486),(1154,1148555356550946997),(1155,309516445619316224125420584997),(1156,123709555245225),(1157,58035228558568526572945429),(1158,140202498285778),(1159,69825297104934),(1160,9335097462319832473764),(1161,69825297104947),(1162,9076770979996205637767),(1163,1153061709319823535),(1164,314473646127153998484904353836),(1165,3557081110),(1166,120958896734355),(1167,936845491127328910),(1168,1144031964371361887),(1169,959367887847833764),(1170,114358941237381),(1171,101165002981399),(1172,140754602959063),(1173,120960977436820),(1174,9999974485),(1175,9298023808193998979227),(1176,8449455565305607004329),(1177,1031443076219551892),(1178,123707407384724),(1179,10133946421),(1180,1044953874766004357),(1181,1153052362061488304),(1182,1148539964663128218),(1183,936845491261546632),(1184,990895283725566097),(1185,1040455223679320279),(1186,9002857885867424759829),(1187,123709689569415),(1188,495453140528439334),(1189,14429888659),(1190,314470321470415540720478142508),(1191,118759605198983),(1192,9002983986656991133829),(1193,1153045214430691533),(1194,1153060607929024717),(1195,1153027620096901282),(1196,1153045214162247887),(1197,14497022085),(1198,3689691126247949647876),(1199,972894630654935133),(1200,66498447197157975984832644),(1201,69827176546369),(1202,5838979091),(1203,1153060609606852796),(1204,9076843046387410083975),(1205,972894631594852533),(1206,1022420481855627428),(1207,9408884439714383839398),(1208,1022418282630906004),(1209,7121289990348714901666),(1210,9408911461862038323366),(1211,9408852906269715513494),(1212,127008962699430),(1213,14831755284),(1214,8560329700476370092167),(1215,68725181653069),(1216,1148544911525945506),(1217,1040455223477338247),(1218,1139516821281816738),(1219,73752444949314401467441285),(1220,17181712606),(1221,53332421550148),(1222,572010485097603104),(1223,1108012515215138985),(1224,140204712845505),(1225,139104060448961),(1226,59380540940324),(1227,120960709206197),(1228,123709958095064),(1229,77380587633871627382005948),(1230,981897982156210240),(1231,8523227183),(1232,1144034165945630846),(1233,9408978994412817555618),(1234,140200686092464),(1235,68726255427661),(1236,140202833805520),(1237,122060287959175),(1238,16912310332),(1239,32038895677780574549164076),(1240,38085074315869460290191404),(1241,8389484636),(1242,76473782561670214143615044),(1243,972895730905170070),(1244,68725651243067),(1245,37782326446715028153573398),(1246,69827176046639),(1247,6174711875),(1248,69825296998447),(1249,122106156919084357356306482),(1250,127008492937429),(1251,1148557009711120606),(1252,1139542110049312935),(1253,623981023954209838955053940836),(1254,1153060608667254977),(1255,30226281734106831722168324),(1256,68725651284027),(1257,9408974512256620175567),(1258,3837386693622905561120),(1259,77380587633839737786450082),(1260,3837386691975785865248),(1261,9445881511203122577584),(1262,486445941273698372),(1263,8523702366),(1264,77380587570814084632092834),(1265,8523595835),(1266,69825297129531),(1267,141295700901952),(1268,117110941851817),(1269,15952663001182005323465532663205511172),(1270,77380661402821426129911970),(1271,140203236540631),(1272,1044943978355630216),(1273,108312969494662),(1274,123314455468331288261861442),(1276,127008023158934),(1277,1031427680908943508),(1278,1148557007965880501),(1279,1035953268285317136),(1280,58830852235332),(1281,69826370846779),(1282,9445881522749001441487),(1283,66800715437450194964250757),(1284,113811265822860),(1285,8043748802220791185540),(1286,1010197460063806521014512951362),(1287,269902968788186869195566759980),(1288,1837529677708247086),(1289,454899300049461268),(1290,563003286044188704),(1291,140204712927413),(1292,140204712886453),(1293,981902380337037398),(1294,9408947493957323702462),(1295,21103644601263457654040081686669410348),(1296,76473561164703735578198178),(1297,69825297129494),(1298,1071978770998018190),(1299,1040450275608494216),(1300,123314344747336099095494722),(1301,4686036002406786629717),(1302,981897982156251301),(1303,454892702778163205),(1304,30225949706249592599789572),(1305,633902378211985201893505482950),(1306,122408425186410819356295234),(1307,1004420928631717972),(1308,70126220825214540153864254),(1309,73752924434039987816964244),(1310,140202833854684),(1311,106115355779234),(1312,1098981675520925859),(1313,9261364504478491115668),(1314,2810138926234979678617497544288312538438311940),(1315,609136625549340423124380074134),(1316,58337607609948269775757474),(1317,118211795656837),(1318,70126110225840184721735812),(1319,1044953874766020741),(1320,1148541614937571544),(1321,4094124070),(1322,114360954527884),(1323,1153061709118619823),(1324,572025879535558743),(1325,9445795942808658780335),(1326,8560081976655522889765),(1327,56629211316271),(1328,56628204453895),(1329,468430992672694351),(1330,9408902454111483855017),(1331,292766964148076561),(1332,1148538315999994054),(1333,1148553160413692102),(1334,563017030878896181),(1335,76473560971029160861778068),(1336,1098981675319574697),(1337,140752589619407),(1338,8191282194922742087814),(1339,7969822201691040301188),(1340,118759605313669),(1341,11275526276),(1342,122604070322238),(1343,14965989446),(1344,68725986992148),(1345,92369379704964),(1346,122604070322241),(1347,9445777926760882086064),(1348,968366288995926148),(1349,9408979023553499766974),(1350,10134208599),(1351,950348591616041092),(1352,815249950120132740),(1353,756685011478978694),(1354,118759604945031),(1355,92369111269508),(1356,118761685311583),(1357,495453140528439343),(1358,8449455563656138211476),(1359,118759605043335),(1360,8449491592453157101716),(1361,1044942874816946247),(1362,1153045214564942037),(1363,936845491127328904),(1364,9003056068993060610221),(1365,572025878663045180),(1366,11275509894),(1367,9003074085041173471396),(1368,140204712829121),(1369,1148557009039884481),(1370,9408978994412549120052),(1371,1153051262550024368),(1372,563000535318634528),(1373,17181941985),(1374,122604070346817),(1375,1144032512986611838),(1376,15101255873),(1377,118759605215382),(1378,9003002018649834406021),(1379,98967322140813),(1380,1134987379641188476),(1381,8188084277),(1382,981901280825409620),(1383,1148522920823586978),(1384,1076482369484349590),(1385,9445881505702812704918),(1386,1148517422661386385),(1387,311992929976338370547801489474),(1388,1153045214564942039),(1389,1153061709118496990),(1390,94294077224445336403391048912892987858681093609930758),(1391,9076870068535266394319),(1392,1153060605781278889),(1393,1148545463832297679),(1394,9445804952206936891567),(1395,17114341545),(1396,1153060608197394608),(1397,1153061709319807196),(1398,9003042556542897692836),(1399,990910677895004293),(1400,140204713099439),(1401,828755250236260497),(1402,9002984002601856114836),(1403,69827377741889),(1404,999917878962151559),(1405,9076798002144061571207),(1406,116558232862804),(1407,9335151507164830122148),(1408,1652879341253935148),(1409,9445804950007913455761),(1410,572025878663061569),(1411,81917643235378),(1412,9003056070092773687460),(1413,1013430876934635727),(1414,69823350931504),(1415,139102651064525),(1416,1153061706366836926),(1417,1044953874766020777),(1418,972891882010476677),(1419,1071984270166909094),(1420,1013431976446263501),(1421,69823350874134),(1422,9076798003793396162695),(1423,562985691106394148),(1424,20771337617170997999964174930765987844),(1425,112711754195080),(1426,5838782483),(1427,1153051262549876912),(1428,9335151498367663227076),(1429,68727664713805),(1430,1062977070777794597),(1431,9445795942808591663279),(1432,2435204416456364179460),(1433,572013784035156047),(1434,99517144940692),(1435,3210030734989714432004),(1436,9408911461862038323398),(1437,1013427026495864965),(1438,1148545463832068262),(1439,314468809833471633322033012780),(1440,959359089606967428),(1441,69826371084375),(1442,633901773896676362166604251298),(1443,170161456337575601869779096912309474443270),(1444,117110337773716),(1445,101165137297553),(1446,418881499220639797),(1447,15053110685878018891834),(1448,563000534513369133),(1449,5838905351),(1450,1468229559052197894),(1451,69825498636310),(1452,77078245480481981489201327),(1453,171522918112265731708899511823562497736724),(1454,123155436830816),(1455,179776997064803),(1456,8302016732800856195240),(1457,1067410293070250020),(1458,140752589668557),(1459,9002961468658854166676),(1460,5132053815797784654234914101256263),(1461,125908511531156),(1462,563017029805154349),(1463,101166412382356),(1464,101166412365847),(1465,69826370846742),(1466,30830486412040401280090116),(1467,8302034751047789617172),(1468,2576128491667288936085707345477676),(1469,1022438075987951764),(1470,53332622811168),(1471,30830043577577798159613956),(1472,262463237744553761983627837444),(1473,17614096561584327188230061121174118446),(1474,981897982156111924),(1475,30225580658762184805892100),(1476,572017631654699070),(1477,572017632325853246),(1478,1008926177124515936),(1479,1153060608801571021),(1480,262470492037476332790507159556),(1481,876594),(1482,130306893258900),(1483,71939646596761015184359593),(1484,38085258972469627871150124),(1485,140203236311206),(1486,234199826416320516),(1487,119687567288493311217205314),(1488,120960574849172),(1489,14765695109),(1490,1010197459362776192571587182654),(1491,125909182496964),(1492,118761551495318),(1494,319784162389303300),(1495,1099008066820260036),(1496,68723436593172),(1497,1153061709118496958),(1498,123707407384712),(1499,980486899120957393865433104437),(1500,6308945939),(1501,13355434071),(1502,140203236565190),(1503,454910295165779973),(1504,77380661285711338512613440),(1505,122059146903687),(1506,122058542735495),(1507,876597),(1508,8117378109642684268596),(1509,869298094323564692),(1510,98531217871284161563123718),(1511,37782510954693660795895829),(1512,16980386014),(1513,141304223498304),(1514,68916077389842123378434064),(1515,1153060607929073880),(1516,391840657116921875),(1517,77380661164111953577451682),(1518,1157564204535513140),(1519,32040223973969267557703684),(1520,32040223973969267557703701),(1521,9261364533069216522436),(1522,9113790580479540109508),(1523,1099008066954502340),(1524,252563344687448504474666156038),(1525,3210048757086751465476),(1526,1134990128218931324),(1527,41874332963426115582068258945156915265),(1528,1013416031178530978),(1529,65894058146388948185825332),(1530,2555846082366163931532537604096022),(1531,10625756967759084126224),(1532,14905446628856175214636),(1533,2150173131189928839054456693186604),(1534,9408979012007554154712),(1535,76170370343991457789018236),(1536,76776124611462226206769248),(1537,1035947774888738918),(1538,140204712566877),(1539,15089828512195668254741),(1540,140204712665257),(1541,125907236135081),(1542,7084378479554569437248),(1543,1576329145255452749),(1544,77378373754334915199312034),(1546,171519927166726103691036998417324712402965),(1547,574473396352879371023644115080),(1548,563009333223759925),(1550,41874332928760771798526127109600190485)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2705605,get4 s2705605 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2705605 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b722fec5b7049d 0x9c45f482d1059a 0x36c4fbc42b1062 0x8ec60c873315e6) (w 0xe5c60e80b316a6 0x2fbc26c8139182a 0xbbc52280b1093a 0x102c4df840d0046)) (q (w 0x1d9420642ef83ae 0x2cc4fb4add83ae 0x16243cd49f78476 0x8d41fb8af38b62) (w 0x1ccc40480690a9a 0x136409c8c1d1832 0x1bac18d838f072e 0x26fc2118add148a))) (q (q (w 0x103420580230632 0x456177811503ae 0x12745cf86d91161 0x202a177c0230932) (w 0x1d94177831b0e8a 0xc644df80b10496 0xbbe40e87870816 0x1e7c60389f51831)) (q (w 0x103408a881d05de 0x127424c89bf0816 0x153c1b0411583ae 0x1bae4b88aec85df) (w 0x92c3a2c3bb17d5 0x1d96206840b0046 0x10433682d104e5 0x22c605b8b310cfe)))) (q (q (q (w 0x14744dfc6b50281 0x2c942dd82d109de 0x10ac45880a512ca 0x11542d78b6d166e) (w 0x27443b284ef95ae 0x92c001811503ae 0x16be206840b0046 0x16bc3c286f50ffd)) (q (w 0x1d9620680b1022a 0x26ec37886f310e5 0xda40118b370952 0x272c378c40b06d6) (w 0xc64058824b0006 0x1e12439c40b0636 0x92c00188730de2 0x103408a81d70eca))) (q (q (w 0x102c01187448ecb 0x16ba277c4ef081a 0xc08a81d70de2 0x1e122d7c40d0496) (w 0x16be3b285af04f2 0x1d16008801717fd 0x2d4412784f90d59 0x2d4c11d8c19053a)) (q (w 0x1d96205840d0166 0x8c001811509de 0x75c4e8840d0816 0xe5c60c86f089df) (w 0x1034001811509de 0x1cfa277c1d70816 0x71c17846f1889a 0x1bc239fc24f0d5a))))) (q (q (q (q (w 0xeec439c42b01b6 0x303c3ff878515ae 0x14740bc48b18dee 0x9bc13882d11377) (w 0xa6c35949cb884a 0x272c43949f5852a 0x1a9c45884550b76 0x301c5a9823b0cde)) (q (w 0x1e143ce87ff0166 0x2c4001811509de 0x16bc206840b0046 0x17f430b411583ae) (w 0x1ee22d7c4f909df 0x14223dcc44d00de 0x270a458c54b0ada 0x259421589cb059a))) (q (q (w 0x2dc59b8005014a 0x45430580a58006 0x1b6420680230496 0x1a943408499093a) (w 0x75c205831b173e 0x1dd408a40b78006 0x270e05b877d0f0e 0x136409c8aa117a9)) (q (w 0xc6405886c7071e 0x2cdc215833504f2 0x102c01180030496 0x126405b89c3081a) (w 0x2d8205bc1d7093a 0x121c22688b314e6 0x193c2268bfd08ee 0x125c3c388b38ef6)))) (q (q (q (w 0x7da4e1c0b7022a 0x1fe42f4864d0586 0x125c2ff80570eaa 0x218e4318ac28587) (w 0x10ac17080db0586 0xb0e13c83bb0782 0x2cd412380e70e35 0x17841628a711042)) (q (w 0x982522c0b104f2 0x2912550c14d0292 0x200245bc5ff116e 0x2b5c22788b71802) (w 0x45424b80b10586 0xc6c4e180b70006 0x22de22689088587 0xb0e20582c30819))) (q (q (w 0x234c2e682e90fad 0x178455089fb04c2 0xba456947d782c6 0x1e1c50b877a9213) (w 0x25c430e850c9387 0x17840b189fb0fae 0x1bd43fb461d84f2 0x1baa30ec2790c3a)) (q (w 0x9e430e880b02c6 0x2c42f084971386 0xb0c206840b0632 0x10aa05bc115016e) (w 0x3d606d80f50ea6 0xb0e2f482e916b1 0x29230ec1490385 0xde434086a5180e)))))) (q (q (q (q (q (w 0x126424e8b9f0db2 0x19342a78af28dd7 0x1bc39683f7046a 0xe3c3be84d90272) (w 0x182c21186eb0636 0x102c01183190006 0x1cb60eb8115081a 0x2d2c5a980db13ed)) (q (w 0xbb413e876f0e42 0x1d4e09c80b10006 0x1534215833513e1 0x1f5e59b872300de) (w 0x302c48482b30c39 0x17fc32689671162 0x1f5c5a989f701b6 0xe3c26c81390ea6))) (q (q (w 0xc30584970dd6 0x103420580230632 0x75c08a80b7093a 0x206c3c9461d8e5a) (w 0x1bc43d887f88e5b 0x10ac170875381b6 0x193424b83bb0782 0x139c3a9842a8f63)) (q (w 0x2b5c22a85bb1396 0x22cc24b864d0f62 0x303c0588115092e 0x19bc3538c070dee) (w 0xc205802316a6 0x75c11d840d0166 0x1bdc607831f0c3a 0x125c3968c070d9a)))) (q (q (q (w 0x103420580230006 0x2de30e8115016e 0x153437880f50de9 0x2f940fb445580de) (w 0x19342b6854b1816 0x7de3aa85dd0bfe 0x1e6c2d6852b0a09 0xfdc11a856d06c2)) (q (w 0x4e4037854d0e6a 0xe3c40584d90bba 0x182c21186eb0636 0x8c18c8003022a) (w 0x75c20687870816 0x125c5e841d7816e 0x45405b81d71002 0xadc05287b2816f))) (q (q (w 0x39c389801f1042 0x1e1413c8b3501c6 0x11ac2308a190162 0x1aa423484510db2) (w 0x2dc0018a290d0a 0x20a401340a5893a 0xba449e81350402 0xe4160811b00e2)) (q (w 0x3c03281611042 0x2cd407180e70e26 0x9e3c282790192 0x27f208ac2cd16b5) (w 0x9a08dc64d10ee 0x29420783191432 0x2dc2358461092e 0x70c1748264804f))))) (q (q (q (q (w 0x75e32b82b4814b 0x99623084971479 0x1ffa15ac0c90de9 0x2c450c878500ae) (w 0x2b5c2378395081e 0xc05b845108c2 0x2cd43bd452b804e 0x251c03386fc8c3b)) (q (w 0x1a1622684dd01f6 0x1cb600b80110df9 0x78c084810d0d09 0x118424b87390d0b) (w 0x15c1dd842b01b6 0x10ac06d80c90c3a 0x9c05b852b0776 0x15e14b82f2804f))) (q (q (w 0x11ac3c986f50edd 0x39c393452b816e 0x16c5da80c70176 0x187605d80c70e4e) (w 0x11ac3c9876f0a56 0x2fd2295c027016e 0x11bc3c5845101b6 0x1dba3a9c0b708d6)) (q (w 0x11ac3c987b18de2 0x1d4e0138753016e 0x1d4c3ebc0f714a1 0x125c23587930a56) (w 0x14ae01380b708c2 0x456121811512c9 0xce44a4851d0cd2 0x161c3268adb0f2e)))) (q (q (q (w 0x1bac362840f0d8e 0x39c2158727003e 0x17fc24b80db01c6 0x1b6438686db099e) (w 0x1e2c2288469093a 0x1e743b78ab50f12 0x2dc01387930a56 0x19a427381148d8b)) (q (w 0x193456d831d0f2e 0x1e742ff878b1792 0x1c9c01d8115881e 0x125c05880bb018e) (w 0x114423486db08c2 0x2ad43c4878b093a 0x9c295879d0ede 0x1d5c3cb470d816e))) (q (q (w 0x17fc08a864d15b6 0x1bac20786c70f3a 0x1b6c2308497003e 0x1e2c24e845108d2) (w 0x1e743b78ab50f12 0x9c3c980b70a56 0x8445287968d8f 0x193456d84090dd6)) (q (w 0x1b6c2ff8bc9022a 0x1144234878b093a 0x1e743b78ab50f12 0x1b1c393803b0a56) (w 0x125c36281e30212 0x2dc39e870d08c2 0x235a08ac0270f26 0xdd2362c64f058e))))))) (q (q (q (q (q (q (w 0x14ac3ce81150c9e 0x9c05b8461092e 0x11bc3df8ad6804f 0x45605b846b08a2) (w 0x45c04482f50e35 0x4cc09b82ab0212 0x10ac28780db05ca 0x125c13d81150776)) (q (w 0x2dc23587550ef6 0x87411481c2822f 0x1acc0e2802885eb 0x149c16882cd0ff2) (w 0x692287c17311c2 0x143c293c54f05ea 0x78c337810b00de 0x93c05880b502a2))) (q (q (w 0x2d4c11d80dd0f46 0x1dec3df8461092e 0x11ac1e0829d0eaa 0x4541dd842b01b6) (w 0x2dc23581170f52 0xa1c5ec4115804e 0x103c012866912ca 0x2d4c11d8c0704a6)) (q (w 0x238c3fb41178d26 0x1d408581c2850f 0x143e16381250242 0x28a423481170db5) (w 0x11440138003093a 0x1c207452b816e 0x2b5c25483950dee 0x45c37444a988a2)))) (q (q (q (w 0x114425483710dda 0x14ac00184a996a6 0x99401380b7022a 0x1a740ac4027816e) (w 0x99605886f0822b 0x24a1fac44d07e9 0x16ea295c1cf038e 0x36c43146939376)) (q (w 0x2b5c1dd842b0d8f 0x1e1c22887b504f6 0x1f5405b846b08de 0x9e415a46e9804e) (w 0x2dc23588010f0e 0x2c443942b5804e 0x2b5c3d183bb0dd7 0x1ba415a879f053a))) (q (q (w 0x1144235846f1002 0x9c3ea8787016e 0xb1406485a0856b 0x45c3cf82790bc2) (w 0x12742348a29173e 0x1f543c380b708a2 0x45e01382b5103a 0xb1453885d30d15)) (q (w 0x207408b88010bc2 0x16860138787056a 0x45c2d084a90f3d 0x2dc01387d5056a) (w 0x2de2a78362804f 0xbba08bc5610819 0xf6418c833500de 0x10340588b6e856b))))) (q (q (q (q (w 0x12a623f899c85df 0x22341e98201011d 0x42432a884d0266 0x2d2c02e80670dfa) (w 0x23a2b0c2e501f2 0x213409983d3002e 0xc0c1108a3f0216 0x1e144f382bf0e6e)) (q (w 0x16ec09d85f30122 0x139c2b0868d0476 0x1b6c18f8b75089e 0x135426983b5071e) (w 0x1dc417284270e72 0x1b3433486990162 0x103420580230ce6 0x167c54545618006))) (q (q (w 0x2acc18188470b7a 0x11ac3c28651057e 0x37c172856108c2 0x1dc421480db01ba) (w 0x36c1774561804e 0x168613d82ef8852 0x19cc27982850b75 0x103c01289cf0ba7)) (q (w 0x2c4345c85d0f46 0x8ec001806f01f2 0x37c604860f0f3a 0x9ec21480db01ba) (w 0x9c2b085a108d6 0xad615a84d28b43 0x234a36dc40b084e 0x13244ce46e98406)))) (q (q (q (w 0x4340f146f78982 0xfac4ce86f708fe 0x1bc2a7836107c6 0x9c36d470d8e82) (w 0x8ec34546db8ac2 0x17a44c782c68d17 0x207c38687ad0752 0x1a2c0588c071452)) (q (w 0x36c2ff87410ac2 0x109c19a842901ba 0x1ecc50c878916a6 0x1b6c013846108d6) (w 0x174a1d4c5a10006 0x103c1298251145e 0xed437283de8ac3 0x45c09c8007071e))) (q (q (w 0x135420684d30816 0x10a4213803f0006 0x1e14307879c87bf 0x28643b745a181b6) (w 0x158c4f087968ba7 0x8427f850309ce 0x118400184091662 0xfdc39144ff8e7a)) (q (w 0x153c3f183610272 0xc6418e866900de 0x2f2432684ff081e 0x109c01f83350006) (w 0x16842e9860f01ba 0x36c1ef846108d6 0x13fe1d480270852 0x209c27580770665)))))) (q (q (q (q (q (w 0xfdc2968063013e 0x151c2f48589046a 0x207c09c88110e66 0x1c3348a290fc6) (w 0x1bc06e868b016a 0x11ac19a84070f0a 0x13fc2138429007e 0xc01383a907be)) (q (w 0x1c8409c87e28a07 0x2c405a8b4b0cd2 0xbb406e868b04fa 0xfc125846b01b6) (w 0xf7c27f84270852 0x168600180270752 0x27c092821b058d 0x10522e9c3ed00ee))) (q (q (w 0x1e6a2adcb9b0ab6 0x174c199c0630666 0x1d74397823507ee 0x1934575854f0ab6) (w 0x207c09c842300de 0x1c3348a290fc6 0x37434580b1016a 0x11ac2308335080e)) (q (w 0x13fc2138429007e 0xc01383a907be 0x10a21d4c5a10a06 0x54427e44ff804e) (w 0x168608481e28a07 0x1dea22bc5f308ad 0x32449a460f8c1e 0x12ec342468b81b6)))) (q (q (q (w 0x1a2c13c87390192 0x118421480db0c1e 0x424393460f822e 0x3e40f1806500b6) (w 0x16c5da41e38e7a 0x78c05d80c70e4e 0x78c3eb87b083c7 0x183c3b787930976)) (q (w 0x10a406d811708c2 0x13042648b8c822f 0x9c1d4811683c7 0x158401289ce822f) (w 0x13cc0a3460f84a6 0x9430884670b76 0x944206840f084e 0x1ffc058814790ba))) (q (q (w 0x2a3411d89a316de 0x1dec3df87a904f6 0x13e44e744f38eaa 0x16dc11f80250c2a) (w 0x1a161288255081e 0x73c0e3809317ed 0xed41df86ad00aa 0x93c5a68473120e)) (q (w 0x19e434b823b0eca 0x28405a86670cd2 0x1efc1dfc29d0d0a 0x183c2064685807e) (w 0x17ec359460f881e 0x139c52f83790b76 0x156c3fc45fb866e 0xcd418d825d0bf6))))) (q (q (q (q (w 0x2d433780070476 0x13045c6468b8f7e 0xe341b081f707c6 0x1a2c3fb8a310a9a) (w 0xcd43bd87bf0632 0x17ea0fbc0b50ffe 0x8ec12e84e70d86 0x1ab414a86b28bf7)) (q (w 0x2dd42fd82868d17 0x7dc205846106e2 0x19bc3ff877b00de 0x1efc00386ed016a) (w 0x1a1411d80dd0c1e 0x13cc2148427007e 0x45c1d480270f7e 0x122c48486c483ef))) (q (q (w 0x4942448016850f 0x70c10f81db011e 0xaac085810d0606 0x2424099864707aa) (w 0x195c25d82e5111e 0x36c37887390ee2 0x7dc05880270852 0x9c11d814683b7)) (q (w 0x76c00181170752 0x87e06e860e828f 0x51c11d8b530852 0xc08b802703b6) (w 0x76e049813c828f 0xdc601f8003077d 0x1e1432784bb050d 0x36c1b886f10e72)))) (q (q (q (w 0x10a40fb84270162 0xea408b8027028e 0xa1e00b87fc83ef 0xa6c5c343bf92aa) (w 0x21741288561004a 0x1034207823b01ba 0x109c01f837103ee 0x45c00181470852)) (q (w 0xbba08bc0270752 0x21d427f414788d6 0x45c3cf81f78f0e 0x1334363842885df) (w 0x8ec5a9821e86e3 0x10a406d8b6f0162 0x1f540138801028e 0x45c3da878704f6))) (q (q (w 0x1ed413d837105de 0x51e08b8787004e 0x29720fbc11703ed 0xb1c127817d0436) (w 0x268408681210526 0x204c39a85470ba6 0x20741d9881f0272 0x11ac51487e308c2)) (q (w 0x1bc378880107be 0x2c406d876d0f0e 0xfc05a8669000e 0x8ec3ea80b3084e) (w 0x1e7c01381470852 0x183a10fc11703ee 0x8ec06e8251053a 0x10a4213803f0faa)))))))) (q (q (q (q (q (q (q (w 0x51c08b81f70f3e 0x29ba013c21f004e 0x91c5e787850bc2 0x3e4033805d0dfa) (w 0x1dbc24f842901b6 0x2a7c54b41178162 0x1dec22680fd14f2 0x45e3b780b1022e)) (q (w 0x20ac033805d1521 0x36c2f080c901f2 0x127c54084290f0a 0x4940b4807e828f) (w 0x32415b816f04b6 0x11845bb83f507d2 0x5be2268a79081a 0x125c21480db14ed))) (q (q (w 0x1dec2268a7902de 0x45e3b78117028e 0x25940a3c1f102f1 0x1a3408b416f964a) (w 0x2d8a08bc0270ee2 0x42c52441f782a2 0x1fa177c121043f 0x47417e83ad0462)) (q (w 0x87e10f82dd05de 0x96c0a4815b02c2 0x18c416c86928463 0x1b42177c26f04e2) (w 0xef413385bb0a32 0x109c31a830b007e 0x10a42378467081e 0x9c2f88823081a)))) (q (q (q (w 0x32415b823086e3 0x1682118c68d022e 0x127c60643a981c6 0x45c11880c9004e) (w 0x1a3437a42318d1a 0x9c24f81170f26 0x89416e43df8462 0xf7a0d6c1ad060e)) (q (w 0x127c11887930c3a 0x8963468117004e 0x8c611288d1022d 0x1a341efca8d16dd) (w 0x5c21fac117044a 0x13ce0d081a90a96 0x1e54420854b0b55 0xafc32d81ac89ff))) (q (q (w 0x45c3c4873d0d1a 0xfd405883710f3a 0x284208bc231044a 0x7d402081790d52) (w 0x10ac5b982730a3e 0x89601382d3094a 0x1034118c4610751 0x8c420543718e72)) (q (w 0x8c639c83710046 0x1bf41b8c44d113d 0x2834339801f0462 0x127c3bd84970ee6) (w 0x122c1d44231804e 0xdc407d80670dfa 0x8c43c28739089a 0x9c24f877b092e))))) (q (q (q (q (w 0x89406d80df0192 0x9c08b82d312ca 0x5e448186a68463 0xfd61de851f03ea) (w 0xfc169863b121e 0x14660138429084e 0xea2118c1170462 0x36c59a43a98032)) (q (w 0x32408b82250462 0x158627386c28463 0x14622d0c1631611 0x5c2118c1170462) (w 0x694031809f03c2 0x2c41f98b7680c7 0x1e4c06d844d0de2 0x146424b849f044a))) (q (q (w 0x9c08b82310ede 0x89605880f8822f 0x1c02118c9bd05e1 0x127c18584a50946) (w 0x19a4239430b804e 0x103c20580b3016a 0x15b42ee8be28bf7 0x2b82307c34d0a96)) (q (w 0x147419e461d8cb6 0x1a9c31886d30b76 0x1094177827104de 0x76c17b42ef894a) (w 0x76e169899f03e6 0x1a1639f829b0d15 0x1540ed81790ac2 0xe7434c86770d46)))) (q (q (q (w 0x198c333866f0722 0x17ec05a86b70cd2 0xb4c4758003081e 0x1b9c5a641798476) (w 0x128c00181790616 0xbbc21580dd094a 0x45c013823b16a6 0x17c43738b4682f3)) (q (w 0x2e42185c0030476 0x103c1298395004a 0x36c06e82650723 0x128c25282ef0856) (w 0x9c0018b530476 0x994207439d822e 0x1abc16c8ba484cb 0x940e686730cd2))) (q (q (w 0x2d3412985618bf2 0x3741328409072a 0xe74213842901b6 0x9c0018b530476) (w 0xef42fd4265822e 0x8941c8439d90b6 0x3743d4806f04f6 0xbbc215817901b6)) (q (w 0x8ec24f84a3094a 0x45c013800316a6 0xe542b0422584ca 0x8ec207825304a2) (w 0x9ec5b743918006 0x72404945618f52 0x14ac12741c983a6 0x135c357813b0392)))))) (q (q (q (q (q (w 0xed444382d905ae 0x8ec2348a29174a 0x72634c84270006 0x198c33b80550ac2) (w 0x2c405a8c070cd2 0x10a406d80dd0722 0x99411284270a32 0x45c013800316a6)) (q (w 0xb4c0ed868483a7 0x15820edc0030476 0x36c0ed82258de2 0xc6c1cc838f0856) (w 0x12941bc82ef00aa 0x9c11d849f0946 0x19bc60380b10816 0x198c33b86690d32))) (q (q (w 0x2cc0018b53016a 0x76e08b81d3081a 0x208c41b82d7176d 0x896058822484cb) (w 0xc7c1bc84e70e85 0x134c1da838f16aa 0x10a406d8225063f 0x1b540ed84270a32)) (q (w 0x103405a8c070d9a 0x2d4c11d81d30816 0x74e08b80270006 0x117406e830b0f09) (w 0xbbc3b8844d0856 0x2d4c11d846102f2 0x1dec2528497022e 0x5e60e98027093e)))) (q (q (q (w 0x301c5068bd10f09 0x127c3bd8179081a 0x45c0138003092e 0x2bbc37e417983a6) (w 0x1dec084844d06e2 0x15415f81c90242 0x198c1ce86770f0a 0x2d460384090cd2)) (q (w 0x2d4c23083910162 0x10a406e80db084e 0xc0bc85190ee2 0x76e0e98117004e) (w 0x25545778b9512c1 0x23044c9865d0916 0x1dea177c2bf089a 0x9943c282ef063e))) (q (q (w 0x301c33486cd0daa 0x102c20680b1016a 0x1dc406d80dd03b6 0x5e421385190852) (w 0xc5a9823b03a6 0xc0a013c117004e 0x2fc43d74117947e 0x18dc24f82d30ff6)) (q (w 0x15542ac87630c6a 0x9c3cc80270f02 0x20140588a9c82f3 0x11520e9ca01081e) (w 0x27ac18e88050192 0x16ec12187cb06ee 0x1fec21585570ab2 0x11ac14981d30632))))) (q (q (q (q (w 0x1e042a986130c2a 0x15642dd82390f32 0x28ea0e9c0270aae 0x280420788050162) (w 0x9842818a3083b7 0x46a132c0b10046 0x118424b88190ec6 0x996132840d05df)) (q (w 0x74c40a85e103b6 0x1e043e5836d0aa6 0x90c11c81790f32 0x9c2ab85590b76) (w 0x76c2f2880483a7 0x32437841db9402 0x154c309846b0ff6 0x1784132430b8ab2))) (q (q (w 0x74c06d830b102a 0x5e43e5836d0aa6 0x16ec11c81db0486 0x1e643c085570ab2) (w 0x1ee43fd41d3804e 0x15642a9861308d6 0x2512132c0270f02 0xbbc161840d11a6)) (q (w 0x99440a85ff0bc2 0x10ac19a8339101a 0x20643b181d301be 0x16ec11c849702f2) (w 0x9c3cc85570ab2 0x11ac0eb87fa83a7 0x15643b185530c26 0x1184496871e83af)))) (q (q (q (w 0x1ebc0eb8453102a 0x20643cc878103a6 0x1e620bcc02702f2 0x9c0bc878104f2) (w 0x20142f085a082f3 0x151c185831d102a 0x148c18c880d16ea 0x8e4134842703b6)) (q (w 0x36c06e80df0b76 0x15541b985590852 0x5e413c87cb0aae 0x5e601387810f32) (w 0x9e0bc8bc7004d 0x7e40bcc1d5135d 0x75e0af891083a7 0xadc410888b043d))) (q (q (w 0x9962c6852e83b7 0x9a60e186651209 0x141a161c6590699 0x70a177c56d0a96) (w 0x24440e1430b8af6 0x7f4469893112da 0x1bc2a681a70356 0x16c389431f82c6)) (q (w 0xb0412d433980ca 0x15fc297436d8192 0x1045ba43718c6e 0xe460f481c286e7) (w 0x96c122815b0385 0x114e160839d84be 0x22d41a385a30a61 0x5d4291445582fe))))))) (q (q (q (q (q (q (w 0x140e071872688bb 0x6a28cc56716f1 0x1422295c4790912 0x191a2abc56f0646) (w 0xbd42c881a9040a 0x9e442a82b111a6 0xbd42c884fe8ac3 0x182c39e82b3058e)) (q (w 0x11dc2438b8489ff 0x8c616a82308af7 0xd3a2d0c0e717d9 0x168e1b18367078a) (w 0x14222fdc57f0a61 0x191e2a681650656 0x142a342c025081d 0x1c52349c5bd0b92))) (q (q (w 0xdca351c0e701c6 0x10ac21482710776 0x1aa65e6842686e7 0x7f40c346b7973e) (w 0x1b160d581a70d87 0x102a363c17304e1 0x119c44046cd9452 0xa4c11546db88de)) (q (w 0x1bb60f889b08dcb 0x6642b446f584e2 0x1ee41e588b68333 0xb9c335470187e6) (w 0x1c36086811e8cd7 0xc1a38fc2ab17b5 0x86418243078556 0x68a171c71f05c6)))) (q (q (q (w 0x2e02182c1490296 0xcd42fd471f82ee 0x1cbe234894c8bf7 0x1d0e1298685139d) (w 0x118c083868f0d39 0x29c14d829502b2 0x94c206800101ba 0x29e11d874304a2)) (q (w 0x944129829b02b1 0x89c10d81c28d1f 0x89e31f81588437 0x2fe22e9c4930ba5) (w 0xb746084753859a 0x6b60d682bd055a 0xacc16382f5165d 0x7360e682a4855b))) (q (q (w 0x2ba152c94d0c79 0xb1c31142bd8b9a 0x12a624984a88eaf 0xc023b2c14905dd) (w 0x162c298430185ba 0x1f2e2ba82de8f63 0x16c238ec06d0e39 0x17407c47d78b16)) (q (w 0x10543e585aa8fc7 0x14ca3e5c9810b12 0x1c36a47fd809e 0x14b240dc40d0d52) (w 0x188c2cf85bd0b82 0x18d416585ef0606 0x189436883bd1712 0x206c230846908c6))))) (q (q (q (q (w 0x23642148335007e 0x122c3bd459f893e 0x2ada410c22103ba 0xc0c3bd82dd0aea) (w 0x29cc39648418a72 0x44c22682a9090e 0x1714148877b0222 0xbec51f88210c06)) (q (w 0x2c9c51641119082 0x14143008a3f0646 0x29cc1c541138a0e 0x1134154848708ee) (w 0xc2cf81110eaa 0x44615f80270a72 0x2bfa148c22d0601 0xa4445e42fb8bba))) (q (q (w 0x44615f87390222 0x6b2148c56d02e1 0x14e4180c06f114e 0x446013811104f6) (w 0x259c3b085cf0225 0x6b2089c56d0bba 0x1d743bf81ad84f6 0x1f2c3c341118222)) (q (w 0xa1a2cfc5390e72 0x229a396c47f0926 0x165c297482180de 0xc0613d83008b2f) (w 0xb8a2cfc5390b3e 0x1d743bf82e384f6 0x9c088859f1026 0x167e1de8be88223)))) (q (q (q (w 0x17843e48a3f1179 0x44c39c868d0ede 0x44401385390e72 0x1f2415c876e8f93) (w 0xae60d681118222 0x8cc15c827b0609 0x44608880270a72 0x44215cc27b1041)) (q (w 0x6b43c041118cb6 0x277a182c1110ec6 0x19443fd8819093e 0x44608883050cba) (w 0xc0439c81130ef9 0x14ec32d80270a72 0x44615f8111004e 0x259c23085cf11cd))) (q (q (w 0xc062ee856d10fe 0x2ba2089c5490225 0xb7408b430587e6 0x217427b840e822f) (w 0x25ec30742dd804e 0x28fa328c40f0632 0x1540e4465d8ec2 0x19a440d86790393)) (q (w 0x127c5a98c070cce 0x2d40598abb0f52 0x4443c487af0f42 0x1ea443087008ec3) (w 0x21063b082dc8f93 0x14e418087ab0a76 0x211e0888789004e 0x127c33c81c90d51)))))) (q (q (q (q (q (w 0x89433386690daa 0x2d4c05a80b3180e 0x8961a087b08393 0x9c29d88410f11) (w 0x23cc30746798222 0xab42548b331452 0x1f243288761180e 0x14e43a087af0f42)) (q (w 0x211c01387710f12 0x44433c87ab0ada 0x16245c786f68c1f 0x1ed42ff853915b6) (w 0x194608880270c1e 0x259c3a082ad0951 0x14ec3d58bc10ada 0x14e430586510f5a))) (q (q (w 0x183c3da85ff0ee2 0x165a156c111004e 0x12a62f481c30052 0x242a2cbc32311bd) (w 0x16c40c7817d0312 0x26741f1858b044a 0x1f5a112c8931142 0x15cc2d9460f87c6)) (q (w 0xbd4307899d07d6 0x183e3a086010c06 0x1784112897b0c45 0x1dc429d87ad0c1e) (w 0x44401382ad0a72 0x149a112c2ad058a 0x16ac2d989c906b6 0x259c46982b1043a)))) (q (q (q (w 0x58c45885070b9e 0x8943d5856d0ee2 0x44401385390e82 0x14ba112c2ad0bc2) (w 0x26740e180290b32 0x1d042e386010c06 0x1d04421831e8053 0x36c1b942ad8ee2)) (q (w 0xb7405a80b30392 0x1e84013853b0476 0x279c3b887890f5e 0x72608882250c16) (w 0x8742d68351172d 0x189c16382b30b1a 0xc8c014840b08c2 0x13ac0eb85050632))) (q (q (w 0x177401385390e82 0x4443b887ab0ada 0x118415a840a8053 0x9c46c8513113a) (w 0x8944f38bd3093e 0x1eac2b685dd0c16 0x72401487ad0ee2 0x28a447942b18222)) (q (w 0x207c0a88c071162 0x1e8411d824f0f46 0xa43d687ab0f5e 0x2f4c3b882b10526) (w 0x44411287890392 0x2f422a87108053 0x1bc3e0839d019a 0x14e43b887411086))))) (q (q (q (q (w 0x9c3d5853b0f5a 0x89401485e1058a 0x44401482ad0222 0x44617381c28053) (w 0x2b7a0e4c223127d 0xf8c5c242258b16 0x219c52b82c6855b 0xac62b685dd0bfe)) (q (w 0xace300847f0c4d 0x2b3a15ac1730bf5 0x14fc557431f85ce 0xd6e33789f486a3) (w 0x187a185c6030615 0xa1a22ac5790926 0xc2c312453f8982 0xc2e24582c70c46))) (q (q (w 0x124c1f680770761 0x2bf21f6c5790646 0x11044a145798196 0xa1630882848b1b) (w 0x28122abc5490aad 0x177417745998c9e 0x17ee0a7876485df 0x892182c6590609)) (q (w 0x177422a42258a86 0x183e2f68a4688ab 0x9a2121c24317b1 0x2a8422942698582) (w 0x1846226870088a7 0xe72327c6550f95 0x1774185439d9482 0x194618686d08617)))) (q (q (q (w 0xac20edc27503b5 0x5d42dc42758c9a 0x16e617289ec8563 0x174a0b7c00502dd) (w 0x193427f45d380da 0x19e61868ba489ff 0x3d2354c9df1231 0xc1b940f581e2)) (q (w 0x1784162888486e7 0x17ee2ee85fa8da3 0x16e21d4c0bb0751 0xb1427f45b98caa) (w 0x19e64ef867889ff 0x1c0616280c90b95 0x136a3b0c2e713ad 0x14b23b2c4af08ee))) (q (q (w 0x164c2d847b1878a 0x29cc1df459387c6 0x8361068ad0877f 0x118418c8be30c4d) (w 0xfa41f080108f93 0x245c3b0841487d3 0x219a3e5c64d0bfe 0x43409947d79336)) (q (w 0x1ba637485a89083 0xc3e081830f06bd 0xcca38ec3f70e39 0x174e1fb806d0ba6) (w 0x12b43c6801b17e5 0x234c1ce478d896e 0x210e5bf88ea873b 0x211e3be853b0efd))))))))) (q (q (q (q (q (q (q (q (w 0x14e420787c90819 0x118c32847c9804e 0x10a401f881b08d2 0x2156383877a909b) (w 0x9c42387390f95 0x218601482ed04fa 0x236448782b50c75 0xb4c42a82b5893e)) (q (w 0x14e442388610f0e 0x1aa242ac029004e 0x127c46c889d077a 0x1aa631385ef0052) (w 0x177411285971719 0x17744da422589d6 0x167c3e448618ada 0xb1431d85ef10c2))) (q (q (w 0x1774169886f01ba 0x10a446c803f0ada 0x2522cfc029093e 0x23642cfc59f0a26) (w 0xa40018027093e 0xc14374830090c7 0x218c3bd865907e6 0x15b413e87750f0e)) (q (w 0xa4176853910aa 0x2c2a374c0270e72 0x8c5ce477587c2 0x1184205840d1036) (w 0x2ce410285c1168a 0xc3419a803f1736 0x1ce429c8429084e 0x125c2c484150a22)))) (q (q (q (w 0x211c2ff864d15b6 0x12b41434205804e 0x2e3c102877b0b32 0x19342c48adb0bd2) (w 0x9c42385390bfe 0x170616982b4840b 0x9c42385390ef6 0x1d941df481b8052)) (q (w 0x206c32c83f3089a 0x2572102c2050f0e 0x134c050803f071e 0x220c24b8429084e) (w 0x103420580230632 0x1dec3c388e308c2 0x8921dfc20509da 0x218435485c70c02))) (q (q (w 0xd4428881c503be 0x141418c840b08c2 0x8142b685dd09d6 0x1aa61df80270a72) (w 0xfc32882c516d1 0x262c23489df0852 0x1184288849f11b2 0x172c11247658816)) (q (w 0x1ba43b282c50566 0x141418c840f0162 0x13ac354816d077e 0x14e4102856d0bba) (w 0x21343cb4225804e 0xc3401383bd0a26 0x127c4ef88d9012a 0xa41df82250ef6))))) (q (q (q (q (w 0xc641628860812b 0xc342cf8094844b 0xefc3bd849f11b2 0x2561028029004e) (w 0x11dc243858f050d 0x1e1c1f988e30b52 0x9c32c856d0a72 0x5b2159c095040a)) (q (w 0x5b6275835103be 0xf44165828d0269 0x166c1ea82f10386 0x16a410881d90406) (w 0x14e40b683f3060a 0x19642b685dd0e72 0xc120b6c2930c56 0x5b446983f314b6))) (q (q (w 0x25432c82b30602 0xa429c82050ada 0x170204ac0270e72 0x18a0b6c0270a72) (w 0x4e439a823507ee 0x5cc5bf81eb05ee 0x19bc037875311c2 0x8ec05980b504ba)) (q (w 0x20643cf82dd16a6 0xc01385391016 0xbd447684a880c7 0x2b6c1738b390982) (w 0x17fc32684150b12 0x18e0318800840b 0x17a4102814b0a5d 0x14e401480630b12)))) (q (q (q (w 0xa362888095004e 0xbd40e185750f79 0x193420a8af105ce 0x144404a802900c6) (w 0x1c1c146814f0b92 0x202c29d881280c7 0x1e5429d8796851b 0x27fc11a85d28567)) (q (w 0x7ac17b813905cf 0x19bc3a988e116fe 0x2c405980b504ba 0x1fe416e8b530476) (w 0x108c29d875d101a 0xc04a8539080e 0xc0601480270566 0x73c1c7809305cd))) (q (q (w 0x93c02a895d038e 0x27d433b840b0102 0x198c514867d0d16 0x2d400386690cde) (w 0x29c52f80b10166 0x1fdc40f8b530476 0xc0440188050eb2 0x25429c84070846)) (q (w 0x9c03182b30006 0x21c43fc40638052 0x18e38380628103 0xc6c205887b0a01) (w 0x18dc12683790b6a 0x2c345a1863b1712 0x1c5bf899f03ea 0xb745a98965016a)))))) (q (q (q (q (q (w 0x5b43fd82d311d6 0x1e4a053c0030a22 0x17043fb41cf8b82 0x9c29c81cf014e) (w 0x252053c02900c6 0x29c16ec6590c22 0x23aa173c301014f 0x200c3fb88d90a2e)) (q (w 0x29c15982e7004e 0x1c1c0148063004e 0x5041428aca80c7 0x8ec603840b049e) (w 0x29e28887d5081e 0x28845a981e91085 0x2cc05a840b08c2 0xa4053840f0006))) (q (q (w 0x5440eb851109da 0x15b4282831906a2 0x13ac2fd82050bba 0x29e0138539012a) (w 0x81405381cf0f3d 0x25427585fb0052 0x29e013853900c6 0x17ec2b6848b13c1)) (q (w 0x18c04a80a70cb2 0x207c6038a28814f 0x118447188191026 0x29c031840f0816) (w 0x2d41ad41418006 0x2d4c52f824f0166 0x2064409823b10ba 0xa4c46a41cf8006)))) (q (q (q (w 0x5440e7864d10ce 0x2540a083191162 0x29c031856d0bba 0x8dc17741418052) (w 0x73c2e48274839f 0x1934433823b0526 0x15b42ee81411002 0x50604a80630bf6)) (q (w 0xbe410888f90b65 0x193427f8866839f 0x177427681410f3e 0x50604a80630ada) (w 0xc6412a81511161 0x2543e4840f0526 0x109a0ebc56d0bba 0x7d45bf42058a26))) (q (q (w 0xb4c475863b0a2e 0x127c46c8a23007e 0x8de0148003004e 0x2d4c0ba835b0e7d) (w 0x1fec16988eb0476 0x2cc05a82370ff2 0x18c276800303ae 0x75e0148141014e)) (q (w 0xb4c487851711b1 0x75c3cb8793093e 0x29c01480270282 0xc1410e830a814f) (w 0x18c05386590bf6 0x3242294063812a 0x9e403787c1014f 0x50604a80630bc2))))) (q (q (q (q (w 0x15820ebc5e10739 0x4e424b89ff00d2 0x16c41ec84d909a6 0x2a840eb821d0b22) (w 0x301420680b104f2 0x504146864d0102 0x25401480270a72 0x209a0a0c0630bc2)) (q (w 0x22d41a381dd0b4e 0x75c06680bd0e36 0x9e403787c111a6 0x103c18c840d08c2) (w 0x178404a816d0eaa 0x2f6014814100c6 0x3360eb806f0f81 0x332014c16d0051))) (q (q (w 0x2c4014875504f2 0x5040318095017a 0x20443a8b568053 0x25401381410052) (w 0x173c112402980c6 0xa40b182ef1162 0x1d72014c063012a 0x25d2031c7590a76)) (q (w 0x52c0a7876d0b12 0xa616e8028812b 0x5c00d8011062d 0x3360738502817b) (w 0x284c12a81550e91 0x556300861e8283 0x5b623d848d050d 0x4da0ebc65b0ee1)))) (q (q (q (w 0x121c56641dd810e 0x1504465422588ee 0x7fc0e1423789d6 0x42c03c839083ff) (w 0x19bc090812513ea 0x50213ac01f01aa 0x128c456414193ea 0x8f611e8250850b)) (q (w 0x247216ec0c30e4d 0x10421642e78186 0x1d5a177c0df04e2 0xdc2180c5df0922) (w 0xc2e2e385cf0bde 0xc42186c4830e95 0xcb41c580170036 0x43c00d432d8662))) (q (q (w 0x11ec2468b848663 0x198c33f80b886a3 0x84127435b8006 0x33c38d437186b6) (w 0x20c04c438f817e 0xe7c1e480168723 0xc3632c830c873b 0x28420dbc1b700fd)) (q (w 0x78414843bd8d6a 0x16c18581a51192 0x3f20f0c54505ea 0x1c6c0f0827d10a6) (w 0xb9c09282750216 0xa414984910242 0xbb43aa87fb0006 0x36c16989650196))))))) (q (q (q (q (q (q (w 0x23ac0b98b1b01be 0x9d61b887a283c3 0x259406f81e10476 0x78601482d31636) (w 0x18943018575022d 0x1dea08bc4910c46 0x7845e987a9035a 0x6b618688010eaa)) (q (w 0x6b60d6830d0f25 0x6b40f0c7070fb5 0xae439c41ad8052 0x1bdc33d83008523) (w 0x2ac43a085ff1066 0xc2e2a180948573 0xdc613d806f1175 0x45a1dfc17b09e5))) (q (q (w 0x1db408bc2bf0bbe 0x17fc1748b44857f 0xd36300834c88a7 0x2b6a23dc6c70a65) (w 0x344314448d895a 0x13ce264867a8953 0xd9227fc2e5012d 0xa4c583450187c6)) (q (w 0x140e2ef86230836 0x1aca2b0c38b0629 0x13cc088457585ae 0x130408d4111812e) (w 0x1ce408b87708237 0x166e0fa8880822f 0x106c07d83ff151d 0xae415f87b48b3f)))) (q (q (q (w 0x112c5d1859e857f 0x39c07183108b3f 0x2e8c225859f0832 0x25c1fe82868b4f) (w 0x17fc2ef84530a06 0x124422587391066 0x1d82229c23b0f0e 0x13ce2ff809709e6)) (q (w 0x13cc143816d0235 0x1ce43c3876f1066 0xfd446c411b88a6 0x37c31d891304da) (w 0xfd624f8b5705a6 0x169a08bc1170236 0x46e2ef80cb0922 0x45c3bd44538eb2))) (q (q (w 0x88e11181c2822f 0x24ca279cbb906b5 0x177c2d345038896 0x32c24887410b63) (w 0x133408b865b0b97 0x12443b685b08ba7 0x1cf42d345b18196 0x18464ef88188bf7)) (q (w 0x45c32683f50b61 0x161208bc5d3099a 0x19422c2c63503f2 0x174e2138429007e) (w 0x189622580cb0831 0x1872314c3271741 0x9d230ec11704f6 0x1ed213ac6230526))))) (q (q (q (q (w 0x2eec1b242b98572 0x45c225806f0a9e 0x9d2311c4d707b2 0x17fc11d85df0052) (w 0x1c7428742758922 0x18d639a84910196 0xae409c82750eda 0x188c5dc861d022e)) (q (w 0x18d215cc23b05de 0x19344f3876d0272 0x9e45a446358c16 0xa424888990bf6) (w 0xae42fdc1170bbe 0x45e08b86230c6a 0x187408b83f50b95 0x1bc2a68366822f))) (q (q (w 0x238a15cc3270896 0x3740de43f58922 0xb441668806837b 0x73a2a6c83104e2) (w 0x73e4b384610526 0x15b42ff88e30c9a 0xc0230ec79f0b97 0x109423d43018eba)) (q (w 0x19ec1804425866a 0xc062ff864d15b6 0x45c24f864d057d 0x6c412e8452857f) (w 0xb3428e85bb0dc2 0x2c944b28bc70856 0x127c305827501ba 0xc0452f861b0932)))) (q (q (q (w 0x8ec08b84970c9a 0x16c42fd83f5057e 0x76a08bc117093e 0x1db43da879f01ae) (w 0xafe36986a684eb 0x17fc2b681cf11c5 0xe8c1cf8504839f 0x1eb429d87aa8603)) (q (w 0xb542c186368747 0x114e1fe890c87eb 0x45e08b87550235 0x1abc33781bd14c1) (w 0x45a23dc2cd0ea6 0xfac0084117861a 0x2841ad430d87c6 0x16c616987868a3b))) (q (q (w 0x17ee2598441085d 0x151e1a185470a65 0x1eba311c46b0c2d 0x10ba31ac79914da) (w 0x293c188467d8b86 0x89e01082268d17 0x23a353c5f114d9 0x4cc09783d30086)) (q (w 0x11dc1ba404381e6 0x5340a785da811f 0x23e255808e81e7 0xdd63c780290f21) (w 0x1aa608b80290e15 0x2b32370c44112b1 0x19f2374ca1b0052 0x3a4080467d8b7a)))))) (q (q (q (q (q (w 0x17ee2f585fa8def 0x2ce2229c47d08a5 0x2de238ec5950692 0x226239ac29f052e) (w 0x18823a4c791004e 0x1c8a310c5eb0966 0x29f4219474b80d6 0x17462e385d10bde)) (q (w 0x1d5e2e685d9085d 0x1d8625184a508e1 0xb2c16986210e29 0x299433085b28c43) (w 0x100424a47658a8a 0x17bc2f586890bb6 0xc5c41b86170e2a 0xa4c162871308c2))) (q (q (w 0x1c4a2edc3a5099a 0x265c3858309058a 0x176e18c87170bb6 0x1f6a3dec0270f4d) (w 0x14ca3e4c029022e 0x17b41a1814b029e 0x245434547d58ea2 0x17b436f844506ba)) (q (w 0x45c1ba468b8686 0x11e41c543758f22 0x53c0a58536900b 0x201624488048a6f) (w 0x1cf444c85e704c5 0x5240a68293053a 0x5400c800f0e16 0x11c61cd84709037)))) (q (q (q (w 0x1c52413c5290ed1 0x212c25348338d12 0x212e1698b729087 0xb5430a839b0a31) (w 0x17c441b885b059e 0x8dc384809510ca 0x1f54013870b1036 0x5400780190a86)) (q (w 0x8de3b187470292 0x14e404a82d310c9 0x64388875d046e 0x1f5211bc015001e) (w 0x1da435482cf8a86 0x3c00c857f046e 0x14da11bc75d002a 0x95c39342d58686))) (q (q (w 0x20840d282790422 0x1da40a5814900de 0x3c00c80150d52 0xb543a885430dfa) (w 0x1d740078019002a 0x1064230861884af 0x17a42a1852e85ab 0x1d7411b82570e2a)) (q (w 0x64388814f0296 0x1ce211bc015001e 0x9e437e42578a9e 0x5240a689230a33) (w 0x14de0078019002a 0x108c2d1806f0df9 0x5411b85110896 0x4923aec00f0032))))) (q (q (q (q (w 0x192409c8755090a 0x84411a82f9003a 0xb2439c806f034a 0x6fc0a581b50a6e) (w 0x1c443ae84071036 0x640a486a90ed2 0x7612b8015001e 0x8423d889516a1)) (q (w 0x297c46a82f10166 0x1fc14e87a30476 0x84411a87270592 0x1bc41081a504f2) (w 0x9c03187390aae 0x5240da801d0e9a 0x1d8c3a381bf0296 0x1aa43b482370a22))) (q (q (w 0x5400780190e22 0x3dc2d1401d84ae 0xc6439c806f1042 0x108c2888015081e) (w 0x1e8c393407f8162 0x2c403f881b09d2 0x1da411b8257003a 0x3c00c87110d52)) (q (w 0x5437e401d802a 0xb5203fc00f0032 0x20ca0dac31909f2 0x6d430684f1106e) (w 0x1c2c21f823b11aa 0x3c38b853b1036 0x1e8c05880150032 0x1c4411b88271036)))) (q (q (q (w 0x6400787170e16 0x29b441341b5802a 0x1da20dfc5630bde 0x17ac3b685290d4e) (w 0xfec2b181bf01e6 0xc9c28687590bc6 0x5240da87590bc6 0x1c4438b870b029e)) (q (w 0x3ce00a800f0032 0x98c2ed84850ea9 0x13a42f3899712d6 0xfec21f80f30e7a) (w 0x1c5c0a4814d0e16 0x3ce00a800f0032 0x5240a6851904c1 0x6400a800f0e7a))) (q (q (w 0x6d6064873c829b 0x1d520dfc8350e29 0x125c230846b1332 0x11140df8af7106e) (w 0xa4c00a800f0032 0x1c443b4814904b6 0x146400a800f0032 0x6d40a685c30bc2)) (q (w 0x5400780190e2e 0x53639e801d01e6 0x6d625e84c30715 0x6fe2ff864d12cd) (w 0x2212bc29d1555 0x2d400540098912 0x18a005c23b0166 0x18e28881490aae)))))))) (q (q (q (q (q (q (w 0x28d433c88910549 0x19643b6875505a6 0x1d8c3a388a10c9a 0x1da44fa86b5071a) (w 0xa4c14e82950536 0x18c52f87630f46 0x22e40ab40638476 0x5400c800f0e2e)) (q (w 0x23840bb800a854b 0x2c4152807e85ab 0x8dc00e814d00c6 0x5400780190e22) (w 0xf3c1ea874e80c7 0x111437d407f8bd6 0xa960da85eb0716 0xa9403fc07f026d))) (q (q (w 0xb2c1698715036a 0x6d600a800f0032 0x3cc3a382d50f45 0x53403188b9036a) (w 0x1c4411b801d0e2e 0xa9600a800f0032 0xb5607e815704f9 0x10c21c5c8dd0715)) (q (w 0xe2c2588061126e 0x1c4422186210916 0x18600c8015001e 0x1da2018c0b30061) (w 0x534152829d0716 0x1c4400e871700c6 0xe2e00a800f0032 0x23840bb800b0819)))) (q (q (q (w 0x1d8c35a87471452 0x8ec52f838b0766 0x1da40308755046e 0xa9414a829b053a) (w 0x3cc38b8063029a 0x3c00c8711003a 0x22e40da4061802a 0x7438b806300c2)) (q (w 0x5400780190e22 0x29d41e78130803b 0x157439c40618862 0x3c45c801d0e2e) (w 0x232a031c019002a 0x3ce0a781490a92 0x1ce2098c0150af1 0x4c620381311692))) (q (q (w 0x64098827b0df9 0x3e00e8015001e 0x7401385390521 0x3e031800f0e9a) (w 0x64200ac48112a5 0x123c31240198b6a 0x18e19d8522803b 0x22aa098c47509bd)) (q (w 0x10e20a6c44301d2 0x2c44af414f898e 0x119424e8880836b 0x19438b423788da) (w 0x1641c8429180b6 0x7b4166823680b3 0xbe417984d909ae 0xa4235881c846f))))) (q (q (q (q (w 0xcee11d8b1e854b 0x5443b380d70f3d 0xf3e3f38b6b0717 0x6e21eac7fd0411) (w 0xa3445241b984f2 0xfec0a888591026 0xdc55f83191016 0xde3f383cf087a)) (q (w 0x151c22c80a916f5 0x1140c689a10e2a 0xd8c1f183eb0056 0x27e41a189c506ba) (w 0x14e4146843d0bda 0x6362ef8b288153 0x2e621aec38b0fcd 0x139c29282e103ea))) (q (q (w 0xcd41a488130717 0x19f2274c3b31032 0x11f44d084e9098a 0x159c2778299091e) (w 0x11842f387cf0f3e 0x5441ae8419083a 0x1e1c01b80a907f6 0x2a63f383cf1016)) (q (w 0xfec054818d1039 0x1f9c21e87e7006e 0x7540e582f8806f 0x207424881248153) (w 0x5c414982a1005e 0x1db413a81db11aa 0x1bb40e287b502a2 0x1e1a017c26f04e2)))) (q (q (q (w 0xcec3cf418d80de 0x45c40e815102c2 0x76e3f380370fea 0x1e7c13c86a301f1) (w 0x76c08b881d0676 0x63406587f502a2 0xde3c387e7006e 0x63608f892f0249)) (q (w 0x9ba019c0330285 0xbc46a41438dea 0x36c35181650476 0x1e7c06581511032) (w 0x87a017c7b513d2 0x42441288d50526 0x16c38a81510eda 0x32c017838501f2))) (q (q (w 0x1f9c13d89e90f3e 0xbe3c380370f6a 0x1bea01bc0cb0fcd 0x121436b41db8956) (w 0x9d632989da843f 0xd76235897f09b1 0x421e7c0e50869 0x2e12274ca0b067e)) (q (w 0x143622c83c70742 0x3ea0b8c1b302e1 0x3943934519818e 0x2e12294c0eb0a47) (w 0xfc452a453788fe 0x133c17b454780ee 0xfbc5c2455d8c76 0x1f1418343e587ca)))))) (q (q (q (q (w 0xb5c16c89ae860f 0x18361f88b848bb7 0x23dc4ab82210555 0x1a8e1f58a868c43) (w 0x88611089850cb9 0x2e1232ec56f17cd 0xb43e183eb08fa 0x289a15cc76f0572)) (q (w 0x12fc5c246a780de 0x271435383eb078e 0x10f415c82b30ede 0xf1e24784168573) (w 0x1434353c4451151 0xaca1e2c3c506ea 0x10bc294834302ca 0x14da217c4450866))) (q (q (w 0x2eb21e2c3a1078a 0x14de21384290046 0x11144d583f700c1 0xf640c1879101d2) (w 0x116c3c9850d08c2 0xf161e283a1092a 0x1e2432a82e30edd 0x1cf41fb872311b6)) (q (w 0x1e4c1e2879f07b2 0x11e41f242e388c2 0xe84156847d05c6 0xb8e32a8ada855b) (w 0x22a21e2c2d30bb5 0x153c47e450d892e 0x1aa646e83748bb7 0x44a353c4bf0d4d)))) (q (q (q (w 0xc32089c65b130a 0x1bc1b28a4d0d4e 0x1dbc15c8539088a 0xae615983750686) (w 0xab41a6c34d1709 0x44c35185b30b26 0x14e439e865b0442 0xd32110c2b90ada)) (q (w 0x1a8c2d982ad07c6 0xd3615c856d0a72 0xf8c353c6a91709 0x36c46146d787d6) (w 0x1cf4274857f1096 0x16b43548b8507a2 0x1e7c29c856d0dae 0xae41ba834d0c9a))) (w 0x354c2210f12 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,67),(3,15089819494550180372486),(4,123709958062285),(5,25995041365478721703813126),(7,163),(8,119860593524869),(10,1153045214162231501),(11,119860593524871),(12,572013784169455695),(13,119860593524883),(14,14295867588),(19,6980034645),(20,16979255381),(22,125908847091925),(23,139649050722388),(24,14647097636781151133702),(25,972883633726857349),(26,70126110225840184721842312),(27,139647976980564),(33,8006742707586993356937),(36,999917878961578119),(38,9371945897976021762183),(41,69827377856572),(43,562985691710447648),(44,114358941220999),(47,468429893160902701),(48,67103352950410354069995654),(49,98531513050719486512644174),(63,9408839394920540651670),(64,1035953273654026336),(71,1153060607929049303),(74,127558852305022),(75,140754602811582),(81,155035032051733),(82,77077212192565436492202119),(83,1098979476296286377),(84,59927746158624),(91,972886384317898888),(94,124809201172684),(102,98966181019700),(108,117112082702469),(121,15369674915),(122,1044942878105854039),(135,1126021967399051411),(136,1153061706232332450),(137,1139536612759552162),(138,1747451633954234372),(139,16980287575),(141,16980287650),(152,9445746397715938083029),(159,222108194734179),(160,8194355953691415560143200380420102),(161,38085074315868360040349718),(162,21104030009139818081447655068085469228),(163,1324114369768120326),(166,15101255878),(167,9408947481311798935702),(170,9445872510601273245915),(171,118208842612884),(172,1315106069726666756),(182,1139532216055480488),(183,161635055099923),(184,1026919682832375940),(188,32947139582506186584784942),(192,95668787273862),(193,572010485164728400),(194,14429618321),(195,126455515504774),(198,76170444067904166254772364),(200,572024229798355023),(201,123709488275664),(203,122407539720160235898421252),(204,32947139744644019507281964),(206,15089914069593136472110),(214,9372085527155850346583),(216,1806001728584532012),(218,972894630654484501),(219,918837137985609860),(220,968373437029597332),(222,1787976885251268612),(223,140204712960188),(224,17614238568164229386743457245607403566),(225,102266259734690),(228,114360954527880),(230,37480611406061045989883941),(231,633902378470212595669413666848),(233,274855635860936928313903366196),(235,141304224088128),(237,9076811514592278274198),(238,999912929481638033),(240,139102448779348),(241,1148541065248735328),(249,3355828239),(251,1067443828376248418),(255,860289795288826018),(258,499957289911566423),(260,74357498236005667501834374),(261,1252047979570151442),(262,131406539120790),(266,14610298723676822290476),(267,118209849245844),(269,837766848812695697),(271,123709958037712),(272,1139516820677271604),(273,837766849014022289),(274,9335065932723455115348),(275,32040223829836485148057621),(277,869298094524989503),(280,572024227247915055),(283,20771337609743962300903640347586166816),(286,32989308690452),(289,47830500802579),(299,4686035998007666155573),(300,1044953325010206865),(301,846777897163456660),(302,454899300049502253),(306,9076843046387410395302),(308,1148517422460141730),(314,9408884439714115485872),(322,572007736318550042),(323,119860593524904),(326,1144040764491153513),(328,963863238788849750),(338,9371513496330056687701),(339,139102718173394),(340,17181712604),(341,106115557081250),(342,121510062096436),(344,57181517258799),(345,1035953270701236276),(346,8560329651540653170750),(348,1139536062130757684),(350,9113637413006729183379),(351,2679079),(352,103915996954786),(353,1139548160047980764),(355,139100905914530),(359,15503482966),(362,7969961819327608045716),(366,7859123705255805616180),(367,1148524020670759074),(368,495453140528439366),(369,1148555359436914881),(371,120960574783635),(375,51682885386247),(378,102266461036706),(381,1139538264443338916),(384,9003056068993060839629),(386,139103590686896),(387,9445881489759491457186),(388,68725986992196),(389,15503483006),(390,14631444613),(391,68916926151806324590444680),(392,887298196832829572),(393,896305396087570564),(394,950348591616016516),(395,124804368744580),(399,140200551743650),(406,1031444175731146949),(408,9224371956932157210771),(409,38552277396536743466247048768114532488),(412,1135000024628928636),(413,68723839246372),(414,1468229558850871302),(421,118761685901447),(422,9445872475412873682996),(423,1035945575865442438),(424,9335047913926496256052),(427,16980386012),(429,378313914779222020),(430,563003285440143392),(438,828761848916770978),(439,1044953874564677768),(440,12953395366),(441,3763527631693596999684),(442,139102583685172),(444,15053020595190753755202),(446,923326993851793540),(447,118209849401494),(448,932334193106534532),(450,101166412382341),(451,986377388634980484),(452,103364428988509),(453,2555846084784310768201623002365996),(455,1008923424519667808),(456,936828446482432135),(462,1076480171736342663),(465,1035953271506542656),(467,71637415128356456358346950),(468,14899970195),(478,33551602663459632861003820),(479,3732409078685243293086793719668868),(481,38387453479846891496267846),(482,4685950410921437724716),(483,9002984002601856114884),(485,9445746394416664862917),(486,1144045712428294318),(487,9076770979996205891731),(490,74357498236005667501834391),(495,828755250101600343),(498,1013429776953016372),(500,123709689569413),(502,139103590523025),(506,572024229798092847),(508,123709823836368),(522,140204712976574),(524,990910679573102740),(528,9261364524272049627284),(530,609136625549358371544742027314),(535,4990022472863264880671207912710196),(536,999917878962077846),(539,140202229817479),(541,563003284902903825),(553,17114554581),(554,1153060609606852813),(555,563001636642578458),(558,495453140528414767),(568,269902968640626434002379194434),(569,119688268305299409180672066),(573,144296839149656702550584550842952958754820),(582,9445881521098727366875),(596,9002970480806381134002),(613,11073396756),(628,981902929958592674),(631,563000534983155748),(632,4612176966318350024741),(633,3468379745205874638852),(637,130857387729111),(639,140754602811585),(640,1044953874698911880),(641,125908377288852),(644,1062977070777794724),(646,118761685827679),(647,9335043388883439091857),(652,118757323243653),(654,378315014492176388),(657,7932910682650155450420),(659,6862949995027451101320),(660,968372886065676340),(661,123709890871443),(664,1071984270166769830),(666,125906229469331),(667,423386198359572501),(671,1148540514352070824),(675,13758750865),(678,262474118335216239175805353990),(680,11207688245),(683,15369609380),(685,1148557008704159797),(686,38387453493360987906490416),(687,8188084243),(688,65894242622850078675615876),(692,1639370194458083372),(693,1639378441399214124),(698,14905541226988338266156),(700,10000318548),(701,9335065932723052249140),(702,1135037413527748780),(706,110621398517228527652814911),(707,1648386740299874350),(710,127008694296791),(713,1153049061848645807),(715,9335151507164830122189),(716,1148557009711014095),(717,2251609936497372893390938084573223),(719,9003002016997143920788),(720,138548599619708),(721,70126184012817578937352326),(723,1098999269652971668),(727,37782953708079374922121269),(728,139649251549247),(732,1148553159809441954),(736,8560329651540653170753),(741,77078356097894921062064160),(744,9261238420729274294334),(745,32040297778966558713430092),(749,118761216049321),(764,69825297096763),(765,1148541614467727558),(766,67623992074276),(771,1148553160883421371),(772,74357940935341590908985522),(774,8043721781721263382580),(775,70126220933327874010955926),(776,17046528094),(781,6912925703),(782,5132024103119745602017147184644128),(784,140750441873570),(785,563017030140862524),(786,14765695172),(788,125908847075476),(794,7084360440965059412075),(798,38387453524891684802445374),(799,1319612968828518444),(802,15101255815),(803,129757741392005),(804,108313439240333),(807,9408979015856448610466),(808,32040297760945562395926534),(814,1099005318041018564),(817,1751936540138848260),(818,1148555905367113890),(819,1769950938648330244),(820,1787965337157812228),(821,140202632241302),(822,1751958533056086060),(823,1823994134176776196),(824,3318039),(825,1842008532686258180),(826,959366236499771539),(828,15053115172981817532478),(829,140754602934447),(830,1103503968993730758),(832,3252501),(833,3318037),(834,46731727372293),(836,17114521813),(837,70126220901799928511389858),(838,12415664180),(839,88255274473445787856699396),(840,3318043),(841,1112516666678870180),(845,3350817),(847,3252517),(849,1153049063325278384),(850,3252519),(851,1139523969114079284),(852,9334971334588875218996),(853,1769972931565568044),(854,247607957346947703477347958790),(855,1783483730447679532),(856,14499618272979467206722),(857,1819512527466643500),(858,1842030525603495980),(859,65803398119358245669280176909593362438),(860,130857387475110),(865,126455716831366),(866,70126183868677649702387846),(867,11207589910),(868,262474119626695511910847709250),(869,4021840609817492029444),(870,123314344747331700579139650),(872,139100570427539),(873,3318087),(875,139102248140852),(876,14942340130748496445506),(877,2535563671855448907461402672087084),(878,15369674899),(879,15503909011),(880,140752589611215),(881,32039854998555396720312336),(882,869295894963937341),(883,2576175536713549185944262510354485),(884,9335034403677772824780),(885,1013402830729953301),(888,123706400751764),(889,3318111),(891,118761685713032),(892,15053110685878018850874),(893,9076798003793396162710),(894,92368775725188),(896,139104798310581),(897,32946918347691286984171581),(899,2072801),(900,1026900988382969956),(901,954843394345042004),(902,120960977109132),(904,864771401797632064),(905,1134987379439861884),(906,1143994578694602878),(907,963850593599782998),(908,1035908187637710950),(909,1008886589873487968),(910,9408884439714182652111),(911,2150190453584585906418744278794244),(914,1108005919353659542),(915,810728206269186100),(918,139103053660328),(919,21103746035596512793178755023663218732),(920,572025878461669447),(922,21104029996757999467943174895263260718),(923,16980222145),(925,1148541614803321039),(927,2028404388097684947838993942331398),(929,247613699965951801848831819782),(930,1135026966690889852),(932,963869286303858740),(933,98965240840208),(937,1819512527936544812),(939,999917878962077875),(941,127008023134358),(943,1139531666433941652),(944,2576128491969815615467284274446402),(946,623993114946593604402905743529),(947,9999654948),(949,15369773189),(954,123709823844559),(961,69827377684559),(966,9408852910117267865652),(973,574473699359187608764872269960),(977,4026966036),(984,74357719601440902302277839),(988,15101116585),(989,1044958823105200264),(990,963875880353570880),(992,1040432680737775752),(993,125908511531215),(995,118759605059719),(996,139103254085719),(997,1148557008704020642),(998,68725584339004),(1001,563000534983155732),(1003,77380661434362020106969276),(1009,101165137297543),(1016,563017030409134125),(1026,123709890871459),(1027,32040297616812779986280454),(1031,3763487110841554223108),(1035,1013431426019229760),(1039,56631359103055),(1041,69827377741886),(1044,113260906021007),(1045,134153372082354),(1046,8254898198),(1047,1013432525396541492),(1048,4161183766),(1050,140202229817554),(1051,69827377725500),(1052,103366240919692),(1053,116558367064148),(1054,123709488226454),(1055,126456656355462),(1056,122060489080982),(1057,262472306053458114634320543810),(1058,119309091897396),(1059,126459139391593),(1060,9003002018649834406069),(1063,68726725247027),(1064,9445881510652762488994),(1065,14563410004),(1067,119309897203776),(1069,69827377872990),(1070,3557064724),(1071,1139529467276443853),(1074,69827377872958),(1076,125909182636167),(1077,68726725238869),(1078,7969889745238882320518),(1079,69827176415297),(1084,990910679573176468),(1086,7969605981075069919317),(1088,262470492037476332793191841836),(1092,968383332164452484),(1094,1153061705292906672),(1096,69825498669118),(1099,117660160016436),(1100,9999908916),(1101,1044953874564694152),(1104,140754468577468),(1105,68726725025851),(1106,468430992873914404),(1108,122060287959238),(1111,9445872507302470000848),(1115,15101100201),(1116,10134519894),(1117,869295894495019144),(1118,1153060605781278896),(1119,118761551667348),(1122,69823350849574),(1123,118759604945029),(1126,274854729019115366590001463342),(1127,9445881522749001547998),(1129,1139514621721690274),(1130,4026966052),(1132,69825498636358),(1133,436899746759057425),(1134,16980336855),(1136,4161183782),(1137,140204712960220),(1138,9371945894126522908814),(1140,69827377856604),(1141,69823350874150),(1142,77380034150470326601253037),(1143,1153052362061512877),(1144,77380550686333686760734924),(1146,562985691106377760),(1147,1153027619828400290),(1149,563000535318700052),(1151,1071984268623085677),(1152,563017029805252677),(1159,69825297104934),(1161,69825297104947),(1165,3557081110),(1167,936845491127328910),(1168,1144031964371361887),(1170,114358941237381),(1171,101165002981399),(1172,140754602959063),(1173,120960977436820),(1174,9999974485),(1179,10133946421),(1180,1044953874766004357),(1181,1153052362061488304),(1184,990895283725566097),(1189,14429888659),(1190,314470321470415540720478142508),(1191,118759605198983),(1192,9002983986656991133829),(1197,14497022085),(1201,69827176546369),(1202,5838979091),(1203,1153060609606852796),(1204,9076843046387410083975),(1207,9408884439714383839398),(1208,1022418282630906004),(1209,7121289990348714901666),(1211,9408852906269715513494),(1212,127008962699430),(1214,8560329700476370092167),(1215,68725181653069),(1216,1148544911525945506),(1217,1040455223477338247),(1219,73752444949314401467441285),(1220,17181712606),(1222,572010485097603104),(1224,140204712845505),(1226,59380540940324),(1227,120960709206197),(1228,123709958095064),(1230,981897982156210240),(1231,8523227183),(1232,1144034165945630846),(1234,140200686092464),(1235,68726255427661),(1236,140202833805520),(1237,122060287959175),(1238,16912310332),(1239,32038895677780574549164076),(1240,38085074315869460290191404),(1241,8389484636),(1243,972895730905170070),(1244,68725651243067),(1247,32040297805993102333558828),(1248,69825296998447),(1250,127008492937429),(1251,1148557009711120606),(1254,1153060608667254977),(1256,68725651284027),(1257,9408974512256620175567),(1258,3837386693622905561120),(1260,3837386691975785865248),(1261,9445881511203122577584),(1262,486445941273698372),(1263,8523702366),(1265,8523595835),(1266,69825297129531),(1271,140203236540631),(1273,108312969494662),(1274,14905446628856040955950),(1276,127008023158934),(1281,69826370846779),(1283,66800715437450194964250757),(1284,113811265822860),(1287,269902968788186869195566759980),(1290,563003286044188704),(1292,140204712886453),(1293,981902380337037398),(1294,9408947493957323702462),(1295,21103644601263457654040081686669410348),(1298,1071978770998018190),(1300,123314344747336099095494722),(1301,4686036002406786629717),(1303,454892702778163205),(1305,633902378211985201893505482950),(1306,122408425186410819356295234),(1307,1004420928631717972),(1308,70126220825214540153864254),(1311,106115355779234),(1313,9261364504478491115668),(1317,118211795656837),(1319,1044953874766020741),(1321,4094124070),(1322,114360954527884),(1324,572025879535558743),(1327,56629211316271),(1329,468430992672694351),(1331,292766964148076561),(1332,1148538315999994054),(1333,1148553160413692102),(1334,563017030878896181),(1337,140752589619407),(1338,8191282194922742087814),(1341,11275526276),(1343,14965989446),(1344,68725986992148),(1345,92369379704964),(1346,122604070322241),(1348,968366288995926148),(1351,950348591616041092),(1353,756685011478978694),(1354,118759604945031),(1356,118761685311583),(1357,495453140528439343),(1361,1044942874816946247),(1362,1153045214564942037),(1363,936845491127328904),(1364,9003056068993060610221),(1366,11275509894),(1368,140204712829121),(1372,563000535318634528),(1374,122604070346817),(1375,1144032512986611838),(1376,15101255873),(1378,9003002018649834406021),(1379,98967322140813),(1380,1134987379641188476),(1381,8188084277),(1382,981901280825409620),(1386,1148517422661386385),(1388,1153045214564942039),(1393,1148545463832297679),(1394,9445804952206936891567),(1395,17114341545),(1400,140204713099439),(1402,9002984002601856114836),(1403,69827377741889),(1404,999917878962151559),(1405,9076798002144061571207),(1408,1652879341253935148),(1409,9445804950007913455761),(1410,572025878663061569),(1414,69823350931504),(1415,139102651064525),(1416,1153061706366836926),(1417,1044953874766020777),(1418,972891882010476677),(1419,1071984270166909094),(1420,1013431976446263501),(1421,69823350874134),(1422,9076798003793396162695),(1424,20771337617170997999964174930765987844),(1425,112711754195080),(1426,5838782483),(1428,9335151498367663227076),(1429,68727664713805),(1430,1062977070777794597),(1435,3210030734989714432004),(1437,1013427026495864965),(1438,1148545463832068262),(1439,314468809833471633322033012780),(1440,959359089606967428),(1441,69826371084375),(1443,170161456337575601869779096912309474443270),(1447,15053110685878018891834),(1448,563000534513369133),(1449,5838905351),(1454,123155436830816),(1455,179776997064803),(1458,140752589668557),(1459,9002961468658854166676),(1463,101166412382356),(1464,101166412365847),(1468,2576128491667288936085707345477676),(1470,53332622811168),(1471,30830043577577798159613956),(1473,17614096561584327188230061121174118446),(1474,981897982156111924),(1477,572017632325853246),(1478,1008926177124515936),(1479,1153060608801571021),(1481,876594),(1482,130306893258900),(1487,119687567288493311217205314),(1489,14765695109),(1491,125909182496964),(1492,118761551495318),(1495,1099008066820260036),(1496,68723436593172),(1497,1153061709118496958),(1500,6308945939),(1502,140203236565190),(1503,454910295165779973),(1505,122059146903687),(1506,122058542735495),(1509,869298094323564692),(1515,1153060607929073880),(1518,1157564204535513140),(1519,32040223973969267557703684),(1520,32040223973969267557703701),(1525,3210048757086751465476),(1533,2150173131189928839054456693186604),(1537,1035947774888738918),(1539,15089828512195668254741),(1543,1576329145255452749),(1547,574473396352879371023644115080),(1548,563009333223759925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2705605 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4c31d8497085d 0x155c2e485d50ede 0x16b42bf86a90b2e 0xd34326879f0dae) (w 0xae42b685dd0a72 0xd36110878906ea 0x10be25f84c51709 0xae42b686470edd)) (q (w 0x1aa609c82f68b2f 0xdd43c98bdd011d 0x1aa4169861c811f 0x124291461d8272) (w 0x2e141b283d1107a 0x11041f9873d09d2 0xfcc16185a9090e 0x14e43c98bdd011e))) (q (q (w 0x1dbc17a86030b2e 0xdd439e82b90ada 0x8d4391861d069a 0x1e241a682110ede) (w 0x12629c82b90442 0xdd4161883d0af5 0x23c30e8792811f 0x14a439186030f12)) (q (w 0x191c11a82f50466 0x15242b683750e7a 0x1f0c1a8408f8422 0x1dba110c375005a) (w 0xb4c3cf408f811e 0x1e4c2a485cb05ee 0x13a215cc08f060a 0xfdc12c83ed11ba)))) (q (q (q (w 0xdd439e81390e46 0x23c18287930a92 0xf34074820c84b3 0x13541ec84970b5a) (w 0x24e2106c37509b2 0x13a439383eb0646 0x1cf424b88dd0752 0xdd41a284450a92)) (q (w 0x2e0c00c8a628587 0xb0c4f284d71382 0x1e5c106846108d2 0xdd43cc878b0686) (w 0x1242e5879f131a 0xc143c982590572 0x1524110878f011e 0xf6c3a540198ada))) (q (q (w 0x27041ec8b8306ca 0x14344f28b7d09ae 0x1e643c584450032 0x1e7c4c682b906ea) (w 0x1e4c12c85490b96 0x8843c7808f060a 0x2e1415681548033 0x44c35185b30b26)) (q (w 0x23c00c87890cb6 0x177439e856d0a92 0x23e0338a8e8033 0x44e074842f0861) (w 0x2e120aac68d06fd 0x1ec1d8420d810e 0x17c17c4221864a 0x118c4f28a1f1706))))) (q (q (q (q (w 0x131c26a84d70f3e 0x14940fa8a75092e 0x1e4c09c82e113b2 0x1243cc878b07f2) (w 0x1e5c273833f066a 0x1c8c00c87950686 0x1e24587878f071a 0x1c9c08480ed0e6e)) (q (w 0xfac2b984930442 0xd1439e88dd09d2 0x17ac4e340ed86ea 0xfdc2a78b028443) (w 0x16b40fb81a484b3 0x1dbc2a7823500da 0xb84292857f02e6 0x1e5c27383350092))) (q (q (w 0x643ca83750686 0xb1a00cc0ed07ee 0x26ac29140498392 0x1114589406d8862) (w 0xdd41f5876f0a9e 0x111408940ed8032 0x3b607686a68227 0xdec00c811306e9)) (q (w 0x130c110401981da 0x161431c40ed8b1e 0x184c0e9885a8227 0x17c441188370502) (w 0xaac15d83be83a7 0x16c13d800d0466 0xacc1198c1683ef 0x1cf422287490a72)))) (q (q (q (w 0x1cf4155894f01f2 0x13c0bd805b04f6 0x9ec45d422182fe 0x137a110c22100b6) (w 0xf1a156c4e3055a 0x10c42de842f0642 0xfec21e8345086a 0x33c4c340ef81de)) (q (w 0xae6037876e8567 0x101c161c89901f5 0xae621f80e90572 0xb72170c5ed0865) (w 0x123c21742dd81aa 0xc1443c842e860b 0x10cc22d82bc860b 0x1c9c036852909d2))) (q (q (w 0xfec39e80ef0652 0xca4294406d860a 0x1b420d85bd0866 0x74a036c30507f6) (w 0x9042cd42bd95ee 0x2cfc432826f04e6 0xaf425082bd0936 0x23a406d81d50aca)) (q (w 0x10cc3ce8795106e 0x16f42ef85e308c2 0x1e4c036841d0832 0xc141fd87990f16) (w 0x2b41c3406d890a 0xfec274832908be 0x16fc33e843315f6 0x1b420d84190b7a)))))) (q (q (q (q (q (w 0x1b618283fb0e7a 0x10cc20c832f0a51 0x1b457a83050b7a 0x1b6036848f07f6) (w 0xb72056c65f0029 0x2e12036c06d01de 0x1c32077c4ab0962 0x10f403642bd88fa)) (q (w 0xa2c0ec81fe80db 0x17e40fc8b0083ff 0x128c5a188230226 0x1cc1d843058be2) (w 0x13ac5544073865e 0x1822197c5410bca 0x794131434d880a 0xd462f281690a0e))) (q (q (w 0xdee3bb80290ef1 0xcb62f1832d0a09 0x115a1bfcac70761 0x114446643b188ce) (w 0x18e431b81ef0782 0xe6c30589ad05e2 0xa7441b85f114da 0x11d4240828683df)) (q (w 0xc442a18362877f 0xe4c44043c78626 0xbe4179861903da 0x5e21e6cab913a2) (w 0xafc0a341798502 0x51c1384281867a 0x72c30a414784de 0x216a0e5c29f05e2)))) (q (q (q (w 0x60215fc82303f2 0x14c41eb804b040e 0x81e32a84fe8303 0x78a112c4830449) (w 0x35c16e41e38976 0xf462268a7285bb 0xf3a1ebc5e70951 0x132403f43cf8806)) (q (w 0x5e62a9817880ff 0xef2140c0410501 0x52c34543bd8aaa 0xb5622282d48297) (w 0xf32005c0030015 0x2c343d343cd9366 0x14ec40443ed8fea 0x158c59644059022))) (q (q (w 0xc642048c1909de 0x19240c64409853a 0xc64375840e8833 0x10763dc88b7066a) (w 0xdfe2b7837f0aad 0x102c20689b317c1 0x10d62a98634885f 0x125c22bc44d09b9)) (q (w 0x12e41a0818088c7 0x19720c0c3f30b16 0x12bc27044758646 0xa43c2448388f2) (w 0x18442e944a9883a 0x10bc23084630973 0x2cac315851107e6 0xc12231c7830be2))))) (q (q (q (q (w 0xddc3e6886b03aa 0x13b4254878308c6 0x1c0c20543058a22 0xdac23387cd10d6) (w 0x441898bbc86ef 0x6044d0801b002e 0xc2c20e80270a72 0x12241bf4181860a)) (q (w 0x60419184750bca 0x12320c0c41d07e6 0x1372182c6530c0a 0x11e41f9844d095e) (w 0x10ba0c0c1810617 0x115a1bfcb2b0f06 0x81442d445788c2 0xa1c230873a840b))) (q (q (w 0x1e1c18c83230816 0x81419a87b9174e 0x1134254830b084e 0xfcc22b4463804e) (w 0x26a43c34457892e 0xecc2178b2b0be2 0x2e9c3dd805d069e 0x115c2058319116e)) (q (w 0x14e4211837708c6 0x12a40c084ed07e6 0x10ba1a7c027089a 0x17c41bf44639656) (w 0x115c4c486530f0e 0x13b41bb841d092e 0xecc2e9437f8952 0xc8c2058c0308de)))) (q (q (q (w 0x109c19a8ba70632 0xc2c276837706fe 0x6041a7880d0952 0xddc27a840a8303) (w 0xc2e013846710d6 0x9c0c0841d108d 0xdde515842e869f 0x12e424b84dd08c2)) (q (w 0xc2c2f887831656 0xd3c28883f3004e 0x136a1bfc62b089a 0xe9c1d5833514fe) (w 0x162432988f10b52 0x11343c2837f0f0e 0x14e40148407083a 0xd3c0c083f3004e))) (q (q (w 0x19940fe852e8303 0xa120fec5e90b9e 0x1b242dd4105820a 0x1b9c12842859726) (w 0xd3e3c1823b180e 0xa8402981d111a9 0x17cc228861683a3 0xe9e01487dc86ff)) (q (w 0x63409281df0071 0x1e9a0efc3a1073e 0x142a1cfc7a50302 0xdca20ec5410656) (w 0x45c3ef43738a2e 0x12d422bc7ed0052 0x115a246c65917ae 0x1cc2246c48d0882))))))) (q (q (q (q (q (q (w 0xedc42d44a98776 0x45c3bb43b98772 0x130442044b98f0a 0x9c21887f289af) (w 0x32c38987e51786 0x4cc08480fb018e 0x70c11481a089b7 0x1c4c0a880890096)) (q (w 0x2c406380f704a6 0x1f9207bc3390ed2 0x137e3f980270896 0x137a270c4db088a) (w 0xbd43b244df85aa 0x137c24a8405172a 0x1bc4195832506b2 0x1e40ae80390896))) (q (q (w 0x42c42087690386 0x3e413c827b01f6 0x57609981090672 0xeac01c819b0b59) (w 0x1ec0ef818d074a 0x83c100808d0e8a 0x210409b815d0366 0xce407c827904f6)) (q (w 0x1fca01cc1330212 0x112422187e50302 0x42419c84e080f7 0x1d94202415d8266) (w 0x149c2bb83eb02be 0x1ec0ae876905ea 0x22402580170386 0x9ec01c87130116)))) (q (q (q (w 0x4dc3b480f901f6 0x42419c810b1082 0x132c0d240398266 0x1ee3b4853905ea) (w 0xce403d80f709b5 0x42c09b804b0162 0x42406387130476 0xe4064879d0266)) (q (w 0x12e25781308073 0x1eea03dc0670a31 0x2427440898796 0x43423c845e8013) (w 0x4c61448b4e81ef 0x70c3a28167140d 0x494389810b021a 0x1da41608839023a))) (q (q (w 0x49c094803882bb 0xe8411a809e8253 0x47c07c82ed04fa 0x2c29d802682cf) (w 0x71c01e8b7f0d5a 0xbc441888e103d6 0x1f9401c80b30596 0x59c3a282bd08b2)) (q (w 0xa4c3d188d50042 0x8ec094811d023e 0x3e40ae879d04fa 0x20c04380850fa2) (w 0x1a43c2412985da 0x145c21341298252 0xb4c2e0890f1022 0x207424f80270a72))))) (q (q (q (q (w 0x23da0aec1810ffe 0x1da43c2823304f6 0x66e085838882cf 0x5760ae81670f65) (w 0x5fc0fb8c170809 0x32419c87130352 0x36c1c28b6f0176 0x1e14119827b0852)) (q (w 0x207424f815d0cc2 0x14e40c087ff0ed2 0x132c0d5415d804e 0x2ec06483390f3a) (w 0x59e01385390162 0xb44347829b0c7d 0x1aa427b802505f2 0x9fc42e840f0272))) (q (q (w 0x8d417a87b30e66 0x1da440a823b0466 0x84401381810ffe 0x6cc064879c8367) (w 0x2ee20b3c0b102ce 0x1a7c2348663173e 0x94347840d0d3a 0x103c11d8b5309ee)) (q (w 0x9e43d9879d10ba 0x2054058816704f6 0x9c0c087ff0fa2 0x103c27b874282cf) (w 0x6ce11d802710ba 0x4a40c683a10131 0x1d14399807700d2 0xe417c84c90272)))) (q (q (q (w 0xb2c0e281c709ae 0x8ec3d9873f02b2 0x1f44331869d0f3a 0x1d4c2a88b3c8073) (w 0x2054276825d080a 0xe204cc23b0a72 0x25ba01cc79d049a 0x297c470881102e6)) (q (w 0x235414d89f50ea6 0x19bc04c88090072 0xcd406d81b3016a 0x205421384291772) (w 0x57401385390fa2 0x6043ff8b5302ce 0x1e7411d827b0f66 0x297c09f409984f2))) (q (q (w 0x1abc205831b1596 0x19bc51483790df2 0x1c14a829b0cd2 0x217446a80b3016a) (w 0x1e11d87d1102a 0x102c01c831901e9 0x20543398a29081a 0x59c01385390fa2)) (q (w 0x26424e8499000e 0x1ecc13c879d16a6 0x1ffc0ae862b04f6 0x2d434240398302) (w 0x10ac28b82808253 0x9c06e8b2512ca 0x19cc27b86cc81bb 0x1c09480dd0072)))))) (q (q (q (q (q (w 0x2d4c04c849d0932 0x9ec13c87b30f3a 0x6043ff87d1102a 0xe60ae862b004e) (w 0x56c3ce8b53000d 0x70c17a81ab02a2 0x1da424b84990c0e 0x6043ff862b0a72)) (q (w 0x1f040ae85890bd2 0x9c0378039080a 0xe40b383de800f 0xe40b38b708133) (w 0xe40b38b6e8253 0x5945de86c4827f 0x4fc2d080e700ca 0x1c094842b066a))) (q (q (w 0x9c29c8099093a 0x1ffc3d9803902ba 0x195418340078302 0xe400387690466) (w 0x11ea003c78502ba 0x19c564403994be 0xacc2ec89508133 0x276a094c1030b42)) (q (w 0xf5421c413f8caa 0x57620085ed097e 0x4a407e416789d6 0x262094c5e701a2) (w 0x26606880fb0cea 0x10ac19a830d06bd 0xca406c87f307fa 0x36c07885a101d2)))) (q (q (q (w 0x26622581290132 0x1c3f980e90371 0x26606480990fca 0x2d9a068c5bf1485) (w 0x11143e340f18b86 0x2643c2412981d6 0x63629d89dc8133 0xb0a0d9c549061d)) (q (w 0x1e3c2308ba3019a 0x176a0dcc76f00de 0x114c0668329061a 0x1dbc037878f0586) (w 0x7de1f989a883bf 0x40a0efc84503bd 0xebc2be42018196 0x2b441741e783ce))) (q (q (w 0x17c029420f855a 0x11940e9405f8ace 0x127c15f41d3893e 0x543c682ac84ff) (w 0x194c55240158ca6 0xace26386408503 0x21b2111c22f0445 0x8be218834500d6)) (q (w 0x17c447481790c2d 0x8be222822e82f3 0x184a15ec3cd09b1 0xafe23684d30726) (w 0x19b2161c33517d5 0xcc06642f585a2 0x211403781010356 0x1e24203876f04f6))))) (q (q (q (q (w 0x1e4c03687910b82 0x1e442e087890466 0x1dbc2a7879300da 0xca419381708067) (w 0xdc40d585a3030e 0x153c119827b0442 0xcc0378407108a 0x1e4458287890ede)) (q (w 0x1e4c00c879d00da 0x16ec5158b5e8067 0x208c06f8267067a 0x236410284290f06) (w 0x11ac2f88027093e 0x1e743c980330f1e 0xb640bc406d8032 0x552066c46b05a6))) (q (q (w 0x1c8a0aac76f01d2 0x16ac12c82110d52 0x153c0aa82ed0cc2 0x21942bf88e90ac6) (w 0x11ac0368791019a 0x643ce80330f1e 0xce3c9862b0ede 0x832036c3e70c19)) (q (w 0x1a404f809d00ee 0x21140dc409d846a 0xdd43ce879308d6 0x1b404e40cd8846) (w 0xfdc46d872280db 0xb0c1b0409d87b2 0x102c18c8023013a 0x1e7c3c581df081a)))) (q (q (q (w 0x1bc06687930066 0x1e2204ec76f0a9e 0x1e7c3b7809d15ce 0x24b40ab40338066) (w 0x1e74235876f01d2 0xae43c787930032 0x52019c0330f22 0xab200ac0330892)) (q (w 0x6043c884b30886 0xcc32980150f1e 0x1c9c03280fa802b 0x1b403081090232) (w 0x11e45c28af901d2 0x186019848901de 0x100407485d101ed 0xcc25a84dd07ca))) (q (q (w 0x18400a879f05a6 0xfcc55e821e80c3 0x6043c780150f3e 0x1e7401980610f22) (w 0x1e4200ac7890032 0x1124221878f0302 0x543b740198066 0x12d43c840158032)) (q (w 0x197c00c820e80c3 0x182036c033002a 0xab4036878f0302 0xcc00a865f0032) (w 0x262208008802b 0x148200cc659115d 0x121c50d40338776 0xe54480406188ee)))))))) (q (q (q (q (q (q (q (w 0x12b425b8a1a80db 0x33651f82fc813b 0xa2431886b50261 0x2594168821481df) (w 0x1a8434f86830172 0x13ca08cc02102b2 0x45c1d3415585de 0x55c582880882af)) (q (w 0x5c623e892a82af 0x208c31b83c1141d 0x127c3c185d2830f 0x77e02e8a948373) (w 0x8363f980070fc9 0x1a5409d83dd0ad1 0x83e35a866d0e0a 0x7ea07bc4af01ed))) (q (q (w 0x7cc2c181750562 0x267c0fd421585b2 0xb640f9858302ea 0x88614c89b883f7) (w 0x13e412cc3970d95 0x102c5a884ef0c32 0x8ec23587d3016a 0x9c40f8871e84cf)) (q (w 0x1bea144c23b1062 0x21e2156c5eb097a 0xf4c09742b18902 0x8fc2dd42b98266) (w 0xb0e1d5857c847f 0xbbe3fa81810fcd 0xc3e3a681810ea1 0xc9650d81811599)))) (q (q (q (w 0x1f7a158c4470561 0xef219cc7ed0302 0x1f243f4433d8952 0x516236814486b3) (w 0x1ad21a6c34d0035 0x11e4008429f853e 0xfcc04443718912 0xfe01f880e8113)) (q (w 0xdd60148a81000d 0x15a1c2c4990851 0x5bc05c4057859a 0x14c41ce836482df) (w 0x84337438986c6 0x94412e875301be 0x23841388b25049e 0x2a1c9c23b0006))) (q (q (w 0x23ac129800b807a 0xe5611d82d31636 0x8ec137800b04d9 0x36c0b9860e8017) (w 0x26da1d2cb1b11d6 0x25a44be43a781d2 0x21417481348757 0x47403a8268810b)) (q (w 0x14ac1894135810a 0xfa4527437186e2 0xd1c4b48362875f 0xf3600885608797) (w 0x13e022804f0711 0xe263d280290f4d 0xd321e6c0170799 0x2ac18842498492))))) (q (q (q (q (w 0x2ae20b8ac508be 0xbd21a6c29d0f45 0xca42d142f5859a 0xf5615b801487a7) (w 0x12c0568a73050d 0x2b623089cc8097 0xf76558899106f5 0xf7e2f587390b71)) (q (w 0xf7a1f2c0cb117d 0x18921efc787098e 0x114c10382870642 0x10a43bc43e988c2) (w 0x42415c440f87be 0x1ec02e82870dfa 0x32c22580fb117e 0x2c8429d880e882f))) (q (q (w 0x134c011897f076a 0x9c1848375084e 0x135c20b877708d6 0x1e043b980db01be) (w 0xf743c2840f1772 0x1e1c1ef877905ca 0x8e41eb8776881f 0x20c400a82b704de)) (q (w 0x2cac28b8650856f 0x10ac02082b7004e 0x1e143c0882d04e6 0x10624c849d07ba) (w 0x2cac30984f5085d 0x16dc1b98270856f 0x3742158023056e 0x11ac013830906ea)))) (q (q (q (w 0xe34103828681bb 0xb6c35e86b1040f 0x16dc2fa827103e2 0x1ddc229804105da) (w 0x103c24e849901ba 0x1dcc3c083dd0f0a 0xade3c383df0ef2 0x54134822d1349)) (q (w 0x7a40f882710476 0x184c14981d51362 0x1ddc15b83e90c2e 0x1ce43c0804101ba) (w 0x1e1c1ee878505da 0x1de42078499093a 0x81c5cf404187be 0xc241ba8023037a))) (q (q (w 0x36c26b84170eee 0x1e043b9840f0082 0x1de417283dd0f0a 0x14fa020c78707be) (w 0x13240ee42078992 0x604223877683bb 0x139425b83be845b 0x6043bb42b789c6)) (q (w 0xade22382b686e7 0x1ddc0c089290ef1 0x1dec32b83f3056e 0x12a020c7870082) (w 0x1de40c08777088e 0x293a15bcac10cbe 0x36c53d842d066a 0xe1428988cc866b)))))) (q (q (q (q (q (w 0x36c20b43d7885a 0x208c15f82cb07ae 0x12e42f88a5904fe 0xe0c3c087730eee) (w 0x1de431589210766 0xf5e15b877b0082 0x17c4595830b06ed 0xa43c2837788d6)) (q (w 0x1dec3bc83d707bb 0xf5e1d98041056e 0x2be42188a4f1511 0xf8c1eb8445067e) (w 0xf7e26283d78a72 0x208c19a82cb082d 0x1043bb84b90896 0x125c1ef877907ba))) (q (q (w 0xadc3bd853907ae 0xf8c1d983830082 0xcfc22283a6866b 0xcd4013877907af) (w 0xcfe19f83a6866b 0x22042738acb03a5 0x23a415f8567077a 0x17e413f8a590be2)) (q (w 0x9fc2fc820f106e 0x23a40ea818309aa 0x29ec20b41d3906e 0xb2c0e984611746) (w 0x1de449084b91046 0xcd43bb844b067e 0x18ac17687810ee6 0xe0c02082b70ef6)))) (q (q (q (w 0x2a2421841d38766 0x83e21e8a4b1356 0xa1a19ac543162d 0x2b42b9838391ba) (w 0x85a056c2ed03ae 0x1034058800b0d1a 0x1e1441680db015a 0x74c17688230c72)) (q (w 0xe0a056c4230082 0x28c54041d78e6e 0x1acc44086910762 0x188c15f85f903aa) (w 0x75c3c2846b11d2 0x1e043b980ad0c5e 0x160415b877b03a6 0x2532051c0410b06))) (q (q (w 0x75459585bb0506 0x146c311846b11d2 0x1dec051849b0c5a 0x2b63b98041056e) (w 0x74c05681d70f09 0x238452989ae815b 0x11ac474862303aa 0x18b405681d70f0a)) (q (w 0x1e042c180a30c66 0xadc3bd81d305da 0x28d435d40a38082 0x2b61e282a31046) (w 0x8ec13880db0eb5 0x1e043b98a53015a 0x150c29685d505da 0xcd40b985ed0686))))) (q (q (q (q (w 0x159c4d385f10c46 0xadc3bd846b11d2 0x74c0eb87850082 0x28c3bf84fb0efa) (w 0x2a0c09940a38afe 0x1114074807b1356 0x216c43284970596 0x74c05181d70f0a)) (q (w 0x12a41bb40a38082 0xdec01388d90f0a 0x1dec20380a30ef2 0x2202051c041056e) (w 0x248413f82bf0bf2 0x18ac3c087730ef2 0x17c4309861703aa 0x2cfc41140ad8082))) (q (q (w 0x179c57a828683af 0xa6400a82dd02e2 0x211c2738063129a 0x125c4e289ab0efe) (w 0x1ac427686cf03ae 0x1043c08773141e 0x108c0ea829303a6 0x28c3bb843d07f6)) (q (w 0x1df423e802c82e3 0x5c41c68565050e 0x28c3bb81d3015a 0xadc3bd86130c2e) (w 0x72016c0410be2 0x74c22782870642 0x134a00ec0a30eee 0x7401683b90942)))) (q (q (q (w 0x7602082b70ef6 0x17408680af0df9 0x3ec14385c30b8a 0x32c53d83210b3e) (w 0x1ce42258ba30c4a 0x74c00e8461005b 0x2aa00ec0a30eee 0xa1c30084bf1356)) (q (w 0xfec21e8b0f0ebe 0x12e40b685df0ef2 0x743bb87390f0a 0x1de200ec1d30146) (w 0x29b2055c777004e 0x1b8a056c29d0bfa 0x1dc409c897f103e 0x1e043b9801d0616))) (q (q (w 0x1dec0b6c0290f0a 0xed401f4171845a 0x109c21480230142 0x5c43c283091502) (w 0x1dec225877706f6 0x5201fc423045a 0x6043bc40d781ae 0x74e504828682e3)) (q (w 0x85e2c88ae50c85 0x26da064c0c90029 0x1ce4392828709d2 0xa0e2628286845b) (w 0x1bf2123c2470029 0x79448f80730106 0x42c15582c903b2 0x47c092850f0212))))))) (q (q (q (q (q (q (w 0x4ba039c0770e72 0x88c085812303fe 0x20c1c8809b008a 0x1cc06a80c30dfa) (w 0x11603b873914aa 0x1ce40a81170fc1 0x236203bc2770029 0x17f2041cb8b0a3e)) (q (w 0x2a417c8a6d038e 0x3ac4fc409b8536 0x3560ad80148153 0x520adc82b0029) (w 0x97c00a41d984c2 0x7fe131801483cb 0x5212dc25b0029 0x30400a40d381a6))) (q (q (w 0x31606280148183 0x5212fc5e10029 0x179400a42618bce 0x9de13c801484c7) (w 0x520b0c1610029 0xabc00a4245848a 0x58e0b1801484f3 0x520b4c1690029)) (q (w 0x92c13e416b82d6 0xa8e162801484fb 0x52155c2c10029 0x25c400a42af91a6) (w 0xb064a58014856f 0x52162c9970029 0x36400a42c99496 0xb7629a801481b3)))) (q (q (q (w 0x52190cad50029 0x286400a426984d2 0xdb61b6801486ef 0x521c1c7010029) (w 0x1f2c00a43918da2 0x6b612581ac874f 0xb521d8cbcb0029 0x92c21a42d58496)) (q (w 0xf161258418876b 0x521a8c3510029 0x34400a40998132 0x3c6078801481a3) (w 0x52053c0a70029 0x4d400a432f865e 0xf764248014826b 0x11200ac20f0029))) (q (q (w 0x6cc1b240458496 0x6ce1f9865f0552 0x1882107c4eb0839 0x92e3a8827b0cbe) (w 0x18dc41183c11085 0x92c3bc42a98be2 0x2d434282548497 0x14bc49d80bc84ab)) (q (w 0xf7e14981fe817b 0xfa6155894104d1 0x9e6122827903fd 0x22a214bc297053d) (w 0x214155429f898e 0xfcc0c94085826a 0x14c1bf8470826b 0x22943ee4193906e))))) (q (q (q (q (w 0x181425e86408557 0xa4003440f8bd6 0x16f42e681d8800f 0x106607482d4882f) (w 0x1d0427485011339 0xc8c2b78bae883b 0x111407580fa885b 0x2ec1be405d80ba)) (q (w 0x92c3f44435818e 0xbd408a444f88d6 0x45605a800b11aa 0x11ac47d84090611) (w 0x7d40fc88e088b3 0x117e57387f483f3 0x6c60d886c105b5 0x40a22fc45f0ef1))) (q (q (w 0x1f8c38b44718192 0x5ac12384779172 0x98c064825b03ca 0x152c0d541e58526) (w 0x58c16e82910422 0x86c36381a088f7 0x12ec101864a8437 0x5cc3f481a1014e)) (q (w 0xfb413881390596 0x1cac17682f905e2 0x7943a880db0436 0x105c06882dd0522) (w 0x3240ec82450472 0x3e423d816304c6 0x1de416e82910192 0x34645c80f8814f)))) (q (q (q (w 0x91c1d8816b08ed 0x98c064815b07aa 0x140a053c0a70f4e 0x15241b341a18196) (w 0x1b74079808f0896 0xf8c1e6408f864e 0x23c36e83fd0742 0x23e0d083270c4a)) (q (w 0x3ce1ff83fd0799 0x5a62b881690a11 0x13240d0c5c91439 0x80e33d826883cb) (w 0x12e210dc2df0c85 0xfcc10f4271800e 0x12e32f804a843f 0x2c62148c4850ee9))) (q (q (w 0xa4414383ef150a 0x4d43bc82710be2 0x87a025c04b0ee2 0xa02025c04b095e) (w 0xefc02587870976 0x1dc2025c4470522 0x9140664135803a 0x208c165815b07aa)) (q (w 0x1dc43468041093e 0x12c3bd82710e72 0x123c0e940cd84c2 0x114c19083e900ea) (w 0x169a0adc73904d2 0x1ce409c84d508c2 0x1dec06680d704c2 0x151c14341d38096)))))) (q (q (q (q (q (w 0xba421480db03ba 0x169a10fc45302b6 0x9161308739091e 0x35c0e9821f0e41) (w 0x3341388b050f0e 0x9120e9c04b0ef6 0x1c4504421f81ae 0xa5c53342458642)) (q (w 0x10ec02b83790d6a 0x29ec12287210272 0x87c143808d026e 0x1ce43c081e905d2) (w 0x127424b84530ee6 0x84c14b40578932 0xde43a982f305ee 0x1c8409c843b0db2))) (q (q (w 0x15c134815b038a 0x1e1c0e9849d0932 0x1e0406b80cd160a 0x1dec13887730e72) (w 0x6f41c240578096 0x841ed86af0db2 0x1e8c11b82cd0ea6 0x23d40f6843b0676)) (q (w 0x26c14e813905e6 0x1dec3b987810272 0x18ac02087710096 0x112046c27100ae) (w 0x247a022c48f07e2 0x774335831f0446 0x21c1f3892514f6 0x1c840228287040e)))) (q (q (q (w 0x114c02b8739011a 0x1fc4314877c808b 0x118415f8781143e 0x17c414e883708ca) (w 0x12c3bd827f00ae 0xb2043c77304e2 0x20dc23080870766 0x1e1c4908135053a)) (q (w 0x1dec1388423008a 0xb606580570096 0x1e1c01686890ef1 0x12e0fc8636808b) (w 0x93a02bc4bf0505 0x178c3be823b09e2 0x32c1fd84610836 0x14c0168779087e))) (q (q (w 0xa7409a4087808a 0x185a043c087011b 0x1142f88087011a 0x15c2748014808b) (w 0xb43bc8739043e 0x11f41624015808a 0x1140168779002a 0x542488784802b)) (q (w 0x15c4d58b40808b 0x217c022875f158a 0x543c285df087a 0x56016877907f6) (w 0xb631585b11045 0xa4c151800b04a1 0x18e448985ef0c4e 0x1ddc003878505a6))))) (q (q (q (q (w 0x1e142ee856d002a 0x12d456c402d805a 0x28c3b840458cb2 0x543bb802d00af) (w 0x164549809e805b 0x1d405286fc80b3 0x19ac111805900e2 0x1ce426380e90752)) (q (w 0x1640b6877880b3 0x13541ec81390e42 0x238c3c2846b09a6 0xb402087710f0e) (w 0x8ba02cc0150eee 0x3a4116407181d2 0x12cc56c4075888a 0x1dec01687870ca6))) (q (q (w 0x1643bd817100b2 0x2352016c0150eee 0x14dc5404059838e 0x6043bd84590612) (w 0x543bb8779000e 0x4c10440878ee2 0xc3452740138bda 0xf2c1ce83aa811b)) (q (w 0x13ac009808d0dfa 0xd0c27d85ed0a82 0x740438013888a 0x574016877f0a82) (w 0x150400e80870686 0xb6016877f09d6 0x4c1a1854102cd 0x1dec24b89988027)))) (q (q (q (w 0x110400a877708d6 0x1ddc016846b0ef6 0x6143904087802a 0xd7420981390162) (w 0xdac1cb86ef094e 0x1e040cc86ab06d2 0x743b889d10846 0x1dc41fa80150eee)) (q (w 0x185c47481d5003a 0xb427685f1010e 0x1d2009c0130efe 0x189c2e385cf085a) (w 0x4c3c285dd0ada 0x16d4367806280eb 0x21e50186370d56 0x2b6203ac29300e9))) (q (q (w 0x16c4179408d8cb2 0x4e40388720813f 0x1dec04f80718e72 0x1d400e8771011a) (w 0x1e14315802d092e 0xc0427440138026 0x142c015836306ce 0xcac20085d50b86)) (q (w 0xc52015c7390a92 0x1ce4201802b1356 0x1e1c41a802d092e 0x1e6a009c4450026) (w 0x1c84111806b07ee 0xd7413481390376 0x1ce4288842f02d2 0x14e422c846b09da))))))))) (q (q (q (q (q (q (q (q (w 0x1dec18483190156 0x543bb80070302 0x1094215402b8ef2 0x14142b18b37109e) (w 0xac3bf84eb0bd2 0x116418c802304c6 0x1043b8830906ea 0x248424e849908d6)) (q (w 0x60429c877b093e 0x1c01687730156 0x543bb80130ef2 0xae00a83728027) (w 0x20c2016c16b03fd 0x45201ec8e1007a 0xa7447d823b16a2 0x236582800680eb))) (q (q (w 0x324160805d0df9 0x27e074844500f6 0x27c12b872d0f09 0x1de42228013067e) (w 0x23600a8777011a 0x1d5c57c802d0df9 0x11142748287079e 0x11fc24982a30bd6)) (q (w 0x4c00a873906f6 0x10ba016c0c904c6 0xd7404f87790932 0xedc268802d0f0a) (w 0x4c23084ed092e 0x543bb808d0f0e 0x1de401f887c8147 0x4e4390806b013e)))) (q (q (q (w 0x4c23080a309aa 0x10ba01fc0150eee 0x127424c8495071a 0x2143bc878508b6) (w 0x1c84038802d0192 0x13642698139092e 0x11842768739007e 0x2343c384cd0026)) (q (w 0x1162016c0150eee 0x1de405580070a72 0xfe01680150eee 0xab4218849309d1) (w 0x1d422280e90f0a 0x118427687390f02 0x1ddc04687870026 0xfc211802d002a))) (q (q (w 0x131c038402d892e 0x118401f802d09aa 0x15c04687870026 0x1a016c0150eee) (w 0xac3bd403f88c6 0x11e4143402b805a 0xb43bd80130912 0x1bf41958b1480af)) (q (w 0x13a41f0883d01ca 0x21a4244847900ae 0x1dec01587790882 0x4e39c8013005a) (w 0x9f43c383df106d 0xd7c4f9801d0ca6 0x2ab437e806712b6 0x1b8433e80e50eae))))) (q (q (q (q (w 0xf8441e84b115f2 0x11e43c2828709d2 0x1ce4230848b0912 0xd541fc402b888a) (w 0x2ab407480fb029a 0xae322802b088a 0x11144ad827d06ed 0xb540948434805b)) (q (w 0x1e1446e828704fa 0x27c074833f04ae 0x111439c801d0ee2 0x543bb802b0ef6) (w 0x30642d7830880af 0x1bf2033c46b053a 0x17ac25e8b1d021e 0x228410b82c680d7))) (q (q (w 0x1ac14383eb0ae6 0x19342ff80ed005a 0x1dc404f80670f0a 0x15c3c380410bd6) (w 0x1df400a87770e72 0xac3bd84450026 0x1062c38062805b 0x11fc249833f050d)) (q (w 0x99a016c02d088a 0xb43c2809f053a 0xac3bd801d0ee2 0x112015c0150eee) (w 0xac0b8402d8916 0x372022c0150eee 0xdd459b8429093a 0x19c18e8057800e)))) (q (q (q (w 0x7418587710816 0x1c022877b08d6 0x1df43b9802b0ef2 0x4e00a87770026) (w 0x4a00ac3430299 0xf243d8401d84f6 0x14050854c8057 0xb6402540058476)) (q (w 0x160425283c2808b 0x89c277404b8772 0x18e14e89d10fa6 0x15d2035c2d303dd) (w 0x18a038c2d903a2 0x8ec5a888e105a2 0x1f9c01487f480c7 0x2361a185fa810b))) (q (q (w 0x27e15c8829025d 0xa639480290e55 0xd5a050c44d03ed 0x18632c83d100c2) (w 0x3e2051c1ab0025 0x58c00940a58192 0x30412381d88157 0x37616783c6819b)) (q (w 0x1a076c4450ded 0x2a9c134410f8612 0x1f8a094c1c90642 0x8cc4b9412f81ce) (w 0xec40a4807701aa 0x23c3ed41358026 0x3241ea81348293 0x16e02d8012826b)))))) (q (q (q (q (q (w 0x3720adc1a70025 0x37622284230dbe 0x2de1888313016d 0x130c38e85cf05c5) (w 0x4fc5888b8c82bb 0x18143aa89811276 0x16242f482e50c86 0xaca0b1c5430caa)) (q (w 0xc0a0b3c5ff0bd6 0xef20b4c65505be 0x16dc48989630782 0x5b6010851c82d7) (w 0xaa20b8c831007a 0x6320c2c46708de 0x64a036c56500da 0x208c2c185810e6a))) (q (q (w 0x4820c9c5f10c6e 0x1f5a060c1090182 0x111405b41998bfe 0x3c18840b780de) (w 0x6ae08b8712834f 0x6ac38b843d1651 0xc5438981a70bbe 0x2dc00941ab801e)) (q (w 0xe1c0d586e9016f 0x1c4c007838106fa 0x6ee2a780128357 0x53e2f580e9029d) (w 0x4c2039c00700e5 0x12cc04e41318c62 0x7262ac83b4813b 0xf72077c55901dd)))) (q (q (q (w 0x20141b841d384c2 0x77650a800683ab 0x2a6a0f7cb2b000d 0xc2c00341f78b06) (w 0x81e2aa88cc83ff 0x12a104c5f10461 0x8a4009404b866e 0x35606a80128427)) (q (w 0x4a10cc2190025 0x152c009421f8466 0x89e2a280128447 0x4a114c2350025) (w 0x87400941898312 0x67e0cf8012843b 0x4a0c7c18f0025 0x1bc009406980d2))) (q (q (w 0x196032801280df 0x4a0b0c1610025 0x5f4009417b82f6 0x5fe0bf801282fb) (w 0x4a0afc15f0025 0x654009416582ca 0x62e0c58012832b 0x4a116c2770025)) (q (w 0x6a400941a38346 0x4e0d280128353 0x61a0d2c9df03ad 0x2ac28541878aa6) (w 0x5a438a41d784c6 0x13bc0b4c8e90526 0x14140a8815f0ac6 0x69c0eb81ab0a16))))) (q (q (q (q (w 0x25ca117c21f062e 0x57c2778293003a 0x8c610f81ab02a2 0x158c2b881690c31) (w 0x1c4410f82310a12 0x69c0eb846b08b2 0x107a0b4c1ab062e 0xc5411784610ece)) (q (w 0x75c2f1850b02a2 0xc5c0b4870b034e 0x2b4388422f8a92 0x142c2b18151045e) (w 0x5a438585e3065a 0x75c0d58381070e 0x2b618b81a70a92 0xc4c056814d0e35))) (q (q (w 0x11140378362815b 0x1eac04787a482d3 0x1bc0dd8362845f 0xa4c17e87108463) (w 0x6ac133833b107e 0x28c0d4871b02a2 0x1c240eb806f174e 0xc5c0d385390a76)) (q (w 0x1c2c288800f0626 0x8d62f48a6a8467 0x1c5a118c44b0461 0x14ec11bc0b7004e) (w 0x87c11942458e12 0x9c22c8711003a 0x91405685490e2e 0xc4c118870b0356)))) (q (q (q (w 0x53c38b40ad834e 0x1c2429d8233804e 0x8c438580ad0156 0x8d438c8315034e) (w 0x8ca056c3170626 0x1c22119c313062a 0x8cc29c853b03ae 0xc4c11a8719034e)) (q (w 0x167410d41d7862e 0x1c442df85710b4a 0x142c284869306c2 0x14ec384806f08b2) (w 0x1c640d381ab0a72 0x2b418b8313046a 0x1c2a056c23703ae 0xc4c0d380ad0462))) (q (q (w 0x87c00e8306815b 0x7e422e41d78caa 0x3c18982308437 0xf640c14231834e) (w 0x53419241838e2a 0x60c1b042338e36 0xc4c0d3806f015a 0x9c29c81ab08d6)) (q (w 0x1c2c00780b70e2e 0xe1c1c082330462 0x8c4007831306fa 0x254189852c815b) (w 0x89c38a83170b12 0x7d40b540958bd2 0x2de13782730482 0x13641db837f0579))))))) (q (q (q (q (q (q (w 0x25604a871482d7 0xb4c4b187f1016d 0x1bc0d440b78be2 0x10e41a984328307) (w 0x1de03b82fe834f 0x6ae109821d0385 0x38434e800102b1 0xa5414d86710cda)) (q (w 0x5dc128825313ea 0x8ec136800b04de 0x3862358c188003 0xf4a0acc06f01f5) (w 0xd92006c00d0896 0x2cea0bbc06f0376 0x16c056423180ca 0x8d60dd889a8467))) (q (q (w 0x2b211bc2930241 0x91607380e381c6 0x94e1a3817f0a61 0x74080c06f0201) (w 0x40e00e810284db 0x9be191854906dd 0x34e069816104b5 0x96e05186c302b5)) (q (w 0x39e0738b5d02ca 0x64a0b2c2130145 0xb4c0a487f700da 0x9c2f887fb0f7e) (w 0x1b621183590ffe 0x1bc0ef838f0205 0x7401387db10a6 0x292036c06d0f52)))) (q (q (q (w 0xde401f834f045a 0x1efc0ff81ef0096 0x1bc29d85f10ff6 0x1f6c21183590ffe) (w 0x14440368081011e 0x2d7419580f48097 0x1bc29c804b01ce 0x12e288806d0102)) (q (w 0xb5c14c8965168d 0x1b611d85f113c6 0x184c0e182930335 0xd440c381e90412) (w 0xde411c82410d6a 0x72c06484a3050a 0x4d43d482d310de 0x13b43fd87550f7e))) (q (q (w 0x7bc02587f909d6 0x1e0c01385390be2 0x108c1ac87ff0292 0x2b2c03689be814b) (w 0x2940e8804516a6 0x1fec3df84ed0f06 0xd643ff804b0be2 0x36c136406d8846)) (q (w 0x1a943d4814710a6 0x1fec2f880450d5e 0x8ec3df806b03a2 0x12c21183590ffe) (w 0x15945bc8112814b 0x39e35a870f0be2 0x1e417e82190385 0x1c6c165801d0216))))) (q (q (q (q (w 0x32c1738237024a 0x1f6c052803b007a 0x14c23086db0526 0x1fec3aa80e70c26) (w 0x1140e8806d0fee 0x1efc03587a90be2 0x108c1ac87ff0096 0x108c1ac87ff0f06)) (q (w 0x259401e8b468077 0x278c16b8299094a 0x1fec3df823b0076 0x108c1ac87ff0be2) (w 0x228c2b282068077 0x2962f88963035e 0x72c4b182090779 0xef2073c2d30be2))) (q (q (w 0x40e25285f10396 0x1f4056808b1719 0x43408581c300f2 0x1d5406081250242) (w 0x2f1402686b880f3 0x23940848127015a 0xbac1d681b6809b 0x2440268133023a)) (q (w 0x1a6c339813d003e 0x1184474856506f2 0x36c06f88e500f2 0x7a44cf80b705ee) (w 0x39c14980c90206 0x128c252857f014a 0x21bc4b18965092e 0xec09a87a905a6)))) (q (q (q (w 0x12c3fc806d0fee 0x1fec3df862b0be2 0xee21183590ffe 0x96012802310b9) (w 0x12e21583bb0851 0x1d5432a821f060d 0x13600e803b1002 0xcec0a8806f0025)) (q (w 0x108c1ac87ff045a 0x1b60dd804d0f52 0x1e60b08b5d01f1 0x1b603681bb0305) (w 0x54419d80c900f1 0x108c1ac87ff0146 0x1e6037804d0f52 0x14241d9856f1719))) (q (q (w 0x2441e284d708e6 0x118434b813d02da 0x199c0de81c50136 0x37c3fb86ad00c6) (w 0x2c401082cb01b6 0xd34470891b0726 0x62c14e823b0676 0x2c940dd8079045a)) (q (w 0x1fec3df806d02e6 0x1343d4803b1002 0x18e21183590ffe 0xc7c48d80db013d) (w 0x20043aa836d0216 0x63c0c481730076 0x10c5ae80fc80db 0x6ec18f815b00ca)))))) (q (q (q (q (q (w 0xcec1a681510162 0xec40082690216 0xd643ff804d0f52 0x8a410e806d0846) (w 0x18c10987550356 0x303c0258bfa8087 0xec3df8bb906fe 0x1bcc21183590ffe)) (q (w 0x1343d487fb0ea6 0x1b45a9866e80db 0x54c1c9875304d6 0x8414e87fb0f7e) (w 0x108c1ac87ff0676 0x4ca036c04d0f52 0x155c1e281e301ea 0x654204840b08c2))) (q (q (w 0x2c4085831f033e 0x944178806d0fee 0x1ea4108829d0476 0x108c1ac87ff009a) (w 0x6ac1148043045a 0x200403182130eaa 0x1b43fb81490076 0xa7411d825105e2)) (q (w 0x18c1088043045a 0xd643ff804d0f52 0x54c27e403b8846 0x7445e40438ace) (w 0xb9403b404d843e 0xe8410b4063843e 0x15cc0cc861f055e 0x94a036c25f0bfe)))) (q (q (q (w 0x28a03bc1bb0b12 0x5ec02381c301aa 0x1e60478404808f 0x1f600e806f01d9) (w 0x22e113817d04c9 0x4400b801b0159 0x15c410985b28023 0x21a405640178446)) (q (w 0x23bc0fe401b8ed6 0x68a048c58904ea 0x1940564047808e 0x1e9202dc05b013f) (w 0xec3f440a58f7a 0x19c2358074816f 0x30606a836c80eb 0x39e3268223039d))) (q (q (w 0xb2c23f80970021 0x19343f5800111c6 0x135c00840978fde 0x72440a407f80fe) (w 0x1b6036801081db 0x874023809f0145 0x88c064836d04f2 0x2ac1168263019a)) (q (w 0x27e0cb8288808f 0x29a066c48d1021 0x30413440a7845a 0x7444640c1845a) (w 0xab421a84e881eb 0x10dc074829f02b2 0x56207ec445001e 0x194c271410381b6))))) (q (q (q (q (w 0x42e22084b307e6 0x452086c0b105a9 0x2cc0018753013e 0x25a04fc00b059a) (w 0x17fc32687eb08aa 0x297c04f820d04ba 0x95411d87a300ea 0x10203ac0270fde)) (q (w 0x27d40ce86d30e1e 0x10627389d513b2 0xa41fb82290665 0x22843f580410272) (w 0xa74106864d037e 0x18ac03780750526 0x1fa43f787ed0376 0x11ac0b54029804e))) (q (q (w 0x27a020c00703ba 0x1e8c46a81c70fde 0x95400182f90082 0x207c1cb8bde8083) (w 0x7fc08780e10392 0x297c04b4075800e 0x8ec1148b23041a 0x1d43f5872b08b2)) (q (w 0x10612a80410272 0x1c10681bf0fd5 0x10203ac293053a 0x14ec03a81bb00de) (w 0x19c22c88028083 0x2dc02084571022 0x28407e81bb0052 0x23840f680928053)))) (q (q (q (w 0x4ec0ba81f300aa 0x198c34c86af0cee 0x17d45a88b530062 0xd744bf83990b6e) (w 0x8c5ef80b3007e 0x7fc0878375103e 0x83423587af0006 0xe243d387a90a76)) (q (w 0xa43d6839f014a 0xfdc024402981fa 0x259c07381390e52 0x1bc00787dd0c9a) (w 0x8fa01fc7e50bfe 0x5c4279835b01de 0x1063d188d50042 0x6f41218385020d))) (q (q (w 0x1a4411d8a2f0cde 0xaac2b589948093 0x1abc3828049049a 0x10414a89f5033a) (w 0x139c27687b70fc2 0x8ec12e861b14be 0xfe3ed87df007e 0x10604d84cf16a1)) (q (w 0x46423685651831 0xe1402580411102 0x5c40b684f3059a 0xd3452f861b0042) (w 0xfc11d80498676 0x1f643ef87b70fc2 0xa43ed80fd0f4a 0x2bc4163403f8142)))))))) (q (q (q (q (q (q (w 0x23540a882fb0b92 0x12e00781bf0526 0x8ec08c804102a9 0x1061a6833b0042) (w 0x1f843ed804b0fca 0x12e3ee87a50fb2 0x238c00c858f0449 0x44424180108033)) (q (w 0x3c19d81510aae 0x643f2865307e6 0x12c1f98653002e 0xfc29c853b0fba) (w 0x3f401487a50fbe 0x96c0b080ac8033 0xa611680eb01ca 0x8b401480c901fd))) (q (q (w 0x592014c06f088a 0x6ec014403f81aa 0xe0c578404b8032 0x9c3a8822d0182) (w 0x1cac1fb812880ab 0xe2a03ac7510272 0x136455c83191546 0x834235830913a2)) (q (w 0x139c03a89d900aa 0x18ac03780a70fd6 0x1fa43f787ed0032 0x9c02581bb014a) (w 0x11c202ac10b0097 0x24e226806f045a 0x9a4008858f11dd 0x12ec33d8b650906)))) (q (q (q (w 0x194c1f981bb061e 0x12e00c804b00aa 0x6402585390051 0x56c0bd825a8053) (w 0x156037822d06da 0x11a04bc53b0fd5 0x8c02b4047801e 0x8e0ff810f06ea)) (q (w 0x20401180970fd9 0x12c00c80470006 0x1e8401140818052 0x155c04e8202812f) (w 0xfcc32980ab002e 0x60419c853b0fd6 0x12c00780290102 0x20ec07c40178032))) (q (q (w 0x1d34064805502c2 0x640dd822d00de 0x6041254017802e 0x195410f80f48033) (w 0x2240d94017802e 0x6ec037801d089a 0x12e32a80628053 0x12a02ac4c10021)) (q (w 0x17540a7404b87aa 0x372031c71d0692 0x89c03781690656 0x2064bc817f0686) (w 0xebc201804f0629 0x16341a1808d12ee 0x19340b3404f8882 0x374534830c8113))))) (q (q (q (q (w 0x89c03784450296 0xd0c2c4833500ee 0x23600b89ef0baa 0x2e3c2ad834100a9) (w 0x17a4106864d119e 0x15600b82270b12 0x15414e8267016d 0xc6c35b4055811a)) (q (w 0xc436a86ff0a7a 0x2d4c205840d180e 0xe243d387b308d6 0x1e843d787a9014a) (w 0x5c288808d00aa 0x23bc18f86428063 0x16242f483f30122 0x5c11380310ca6))) (q (q (w 0x5740084031801e 0x1562c48655081e 0x134c2f7849705c5 0x154106846b0c26) (w 0x24ec32783d90ac6 0x89c0b1813f0b56 0x3c10f86550b12 0x13a04dc031002e)) (q (w 0x26c00c800f044e 0x28ca00cc0170062 0x5f40d440318bd2 0x832027c227043a) (w 0x23400c800f074e 0x92404a409b802e 0x83c0458ae30386 0xcbc055826308ea)))) (q (q (q (w 0x89c2f4862b09d6 0x13c060408b80ee 0x181a04ac22d00de 0x17a403a84d5092e) (w 0x8a03ac46b0b12 0x1d40e140238006 0x8b4037803f009e 0x23400c800f0046)) (q (w 0x8e04d8017044e 0x6401180970f4d 0x12c04680b7011a 0x24ec02a40238032) (w 0x87c32a8589044e 0x194c2cc806c807f 0x156007808a8097 0x79c147828b0245))) (q (q (w 0x16a40d582c31766 0xfbc49d88ef0122 0x12c02a89d30022 0x162411383050ca6) (w 0x6400b85e9001e 0xbd433f40198046 0x1401080b902e2 0x249a002c04102a6)) (q (w 0x5cc0bf891b0af2 0x20a40348b228047 0x1fc09b81ab0a5e 0x28dc03186070342) (w 0x18ac07481710596 0x1f941a6833b001e 0x17a411385890112 0x5c01f80190f4a)))))) (q (q (q (q (q (w 0x84c0b980bc807f 0xc7c26484c111c2 0x193420a88cf0596 0x10611385890bd2) (w 0x1619d80050699 0x144400780410fca 0x1f643ed87e1002e 0x1e9201fc019007e)) (q (w 0x64007803f03ae 0xc40d588ec8033 0x17a425d860710a2 0x194c18282270b12) (w 0x25400780170032 0x103200cc00f002e 0x96407040318166 0x33c056403f96a2))) (q (q (w 0x2ec06387148083 0x15646e80108097 0x1e8a026c65b0099 0x258a031c85d039a) (w 0x16a036c5590aaa 0x7e431d40758212 0x1d4099407f85b2 0x104c012866680eb)) (q (w 0xf4105800b0d0e 0x96018823b0006 0x2b2018c15f0145 0x3da02ec05d00f6) (w 0x22620081db0b8e 0x22e247847d0021 0xe02046c7250021 0x3c4b94091801e)))) (q (q (q (w 0x25e007836c812b 0x46a04dc00f0a1d 0x3c004409d801e 0x27e00784348013) (w 0xc2007c00f1111 0xd2c04840318446 0x2862df84208123 0x107c08f82bb0c91)) (q (w 0x29608483ff05ce 0x102053c44b0401 0x124404d4041817e 0x102c033803e8137) (w 0xfe23588fb016a 0xa2033c07501f5 0x23c40440298cbe 0x2ae01e880680eb))) (q (q (w 0x882059c4571021 0x1fb205acbb1036a 0x1fca05cc81301fa 0x1fe205ec81d01fa) (w 0x3f43d340bf819a 0x3f440040c18f6a 0xa5411e40c78fd2 0x33e169800a819b)) (q (w 0x16614d80591619 0x235401e80cf02d9 0xa741698b1b069a 0xb4c05588ea819f) (w 0x5cc24b8a388157 0x35616988eb074a 0x386571859503c9 0xca039c0730fdd))))) (q (q (q (w 0x258c043863b0b6a 0x1f9a019c2d300da 0x114c00840878032 0x3dc00840e181c2) (w 0xac43ba80a101e6 0x22050c485088e 0x92c3d340098112 0x39e02c80328113)) (q (w 0x1eec4c183290159 0x3be22381bb00b6 0x30e07780c30141 0x1c077c205004d) (w 0x2dc03087f281e7 0x3d6001806a80c3 0x3de2e381d50661 0xd9207dcac10f59))) (q (q (w 0x2b2083c34107c2 0x394075805b118e 0x42072c01d0202 0x1fd400c830507ca) (w 0x113408387a700d6 0x89c001806f0052 0x3ae05b80610fda 0x33c05f4015802a)) (q (w 0x3ac00a80fb0172 0x89c1a180d4802b 0x1ea205cc7f9018e 0x3ac00a80b900fa) (w 0x2b 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2150190463861488566463151882018862),(1,67),(2,309517050119137544432907722805),(3,8322211925),(4,8302034751048260313238),(5,387356301359226901),(6,8560325195777566638213),(7,118210855846020),(8,14631420108),(9,1044931881714614408),(10,56081536172085),(11,17114644692),(12,2089172),(13,125909182636178),(14,1581241),(17,8523224516203597430837),(18,414378450422841397),(19,6980034645),(20,1843393),(21,9076843046387410673871),(22,16980386007),(23,139649050722388),(24,1031425481550176392),(25,314470019275912677503250317356),(26,70126110225840184721842312),(27,139647976980564),(28,17614360247760827948069403178936975364),(29,15033172055),(30,4161183751),(31,4612122914324849532978),(32,14295408774),(33,4612154448320548741165),(34,69827176079407),(35,1876020),(36,20771337624602265345212722594630246450),(37,139647977046142),(38,2072769),(39,127005942472840),(41,69827377856572),(42,139102651007180),(43,29319771931447926460940292),(44,69823350874157),(45,1196169),(46,972895727079555218),(47,4686036001857030864941),(48,117656066457686),(49,37480611406059396386897940),(50,1122437),(51,999917877283963028),(52,1187977),(53,4686036000755170156597),(54,8523702337),(55,137),(56,14905541237436584550453),(57,14362312811),(58,138552760303716),(59,17114652807),(60,1135033564229763177),(61,14496743557),(62,1761473),(63,69825297031215),(64,15504023767),(65,4685936918815998197799),(66,1144053407936053374),(67,14228111444),(68,123709420126272),(69,14832804046),(70,9076770979995937505430),(71,1876181),(72,972895730904744068),(73,1843252),(74,869298094524989612),(75,101166748041268),(76,16912449588),(77,1139527815391248529),(78,2072789),(79,13758537862),(80,15101239444),(81,1044936280432214152),(82,73752592523257645295100048),(83,14295695496),(84,127008023158919),(85,314468810276134934399429230636),(86,9798992004),(89,126458199507046),(90,7969952814323684827189),(91,15034138720),(94,138546921832534),(96,105561572687936),(97,15503990997),(98,117107988783156),(99,123153758814294),(100,1220660),(102,35738087759892),(103,572025877924683829),(104,828743704424513622),(105,103366442131508),(107,14295408692),(108,117112082309172),(110,1040449720550473860),(112,9408884439713310146750),(113,10134536324),(114,14497276097),(115,314470019275912677503250374702),(118,138551350878261),(119,4686036001306805198933),(120,950360687451996212),(121,572013783833829461),(122,572025878998425653),(123,611610389675613401105065730182),(126,2089175),(129,14496727063),(130,85233956170207278378991634),(134,968379483067686933),(139,16980287575),(151,12349243527),(152,1837536825943253055),(154,1581108),(160,8194355953691415560143200380420102),(161,38085074315868360040349718),(162,2576175538225075449395465035399212),(166,15101255878),(170,3468379745207820918788),(171,8412287309746323251265),(172,14496743572),(176,11074052148),(180,127557778849988),(182,378322711207911430),(183,88866230803818928398311428),(187,14497218758),(188,38388006873149258003284014),(191,15503515783),(192,15100207189),(194,2576175536713659902441901108248638),(198,59380540940356),(200,572024229798355023),(206,15089914069593136472110),(210,314474552378742799696000466988),(211,9076798001593970106518),(212,1044936280432230536),(214,9372085527150213128245),(216,38085074315869460088864812),(220,314474552821518711106858311756),(221,233),(224,17614238568164229386743457245607403566),(228,105561505751093),(232,69827377405997),(233,990910679573217332),(236,9002839868169239298100),(240,139102448779348),(247,67076048461901),(251,572014334193737775),(253,69825900986415),(255,6107619413),(262,138552828133500),(266,572014334193319983),(269,468430992672464943),(271,1581233),(272,68725651234869),(275,1908967),(277,869298094524989503),(278,1515572),(279,105559827841088),(280,123709353820293),(281,9799016580),(282,118761014739080),(287,67076786397203),(290,1237124),(291,12013690932),(299,4686035998007666155573),(302,454899300049502253),(304,16443416628),(307,563003285440004149),(311,125908578574472),(326,1144040764491153513),(337,16980090932),(338,9371513496330056687701),(339,139102718173394),(340,2576175536713659888931101622157374),(346,8560329651540653170750),(347,1022418281489924148),(351,563017030140936269),(352,14429610036),(356,118211795263540),(362,968379483068465205),(368,8523395679932775022742),(375,1144038014773264510),(412,1035951623716372582),(414,314474553005986137548154847276),(422,68723839246356),(428,139103255052384),(452,1139528367697559616),(456,139100570148916),(458,4685860351023786663972),(463,1013427578131185728),(465,1035953271506542656),(491,1761487),(498,14497259725),(523,1112490274037334068),(524,118210386100277),(526,574470072655547270768698130496),(551,7896075727001489162325),(553,17114554581),(556,70126146709437536547643445),(559,117660697215062),(686,38387453493360987906490416),(687,8188084243),(700,10000318548),(764,69825297096763),(785,563017030140862524),(798,38387453524891684802445374),(823,1823994134176776196),(828,15053115172981817532478),(832,3252501),(840,3318043),(850,3252519),(858,1842030525603495980),(882,869295894963937341),(899,2072801),(919,21103746035596512793178755023663218732),(944,2576128491969815615467284274446402),(949,15369773189),(977,4026966036),(989,1044958823105200264),(1035,1013431426019229760),(1041,69827377741886),(1048,4161183766),(1051,69827377725500),(1067,119309897203776),(1069,69827377872990),(1074,69827377872958),(1076,125909182636167),(1088,262470492037476332793191841836),(1096,69825498669118),(1099,117660160016436),(1101,1044953874564694152),(1116,10134519894),(1122,69823350849574),(1130,4026966052),(1134,16980336855),(1136,4161183782),(1140,69827377856604),(1141,69823350874150),(1151,1071984268623085677),(1159,69825297104934),(1165,3557081110),(1179,10133946421),(1190,314470321470415540720478142508),(1237,122060287959175),(1238,16912310332),(1265,8523595835),(1274,14905446628856040955950),(1293,981902380337037398),(1298,1071978770998018190),(1306,122408425186410819356295234),(1324,572025879535558743),(1327,56629211316271),(1356,118761685311583),(1375,1144032512986611838),(1382,981901280825409620),(1410,572025878663061569),(1421,69823350874134),(1487,119687567288493311217205314),(1492,118761551495318),(1500,6308945939),(1503,454910295165779973),(1537,1035947774888738918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2705605 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x2e600a80c30075 0x2fe07a81ad0419 0x1460bf80510a65 0x562061c2451751) (w 0x1f9a06ac34d0162 0x60405c8019017e 0x2fe00a84230076 0x2e405f8029073d)) (q (w 0x2e600a803b0846 0x1124059824501a9 0x6ec00684230672 0xec21180b90672) (w 0x30a05fc06f002a 0x2fc3d6801d0462 0xec05c83390892 0x37205cc0150846))) (q (q (w 0xd0c05481690652 0x2e2054c22700de 0x5b41284005800a 0x32c04d40bf849e) (w 0xfec170409b8e56 0x26c3f940c3887e 0x18ec09c84970186 0x7a40f581f505ee)) (q (w 0x1b405f82950156 0x36c02c88c5007a 0x101c28880b91062 0xc03582d30476) (w 0xd04512409b8a22 0x56450d812b025a 0x162422580e108a6 0x1fd403b83e50082)))) (q (q (q (w 0x10611380a90896 0x384165893702b1 0x1440e83e50196 0x1444020811701da) (w 0x89c22582ed080e 0xb4c15a809b0083 0x144405c82270082 0x1de21f80e48083)) (q (w 0x26e02080c108be 0x30e34086a502dd 0x35611d80df017d 0x944127802102a9) (w 0x11b411040dd8476 0x7c406e8b9f05b6 0x1afc06a88311236 0x9444d680210186))) (q (q (w 0x2e411d8003049e 0x32c08181428043 0xa84225823b0f5e 0x8620381170042) (w 0x84061c01d014d 0x30c3d9402180de 0x26c08b806f0042 0x562010c0410a22)) (q (w 0x32c21480db10ae 0x26e05c849f080e 0xb2c149821f05f9 0x7424f882301ba) (w 0x87c11582b481ab 0x127c06e8293044e 0x26c05c8407003a 0x26e28880410042))))) (q (q (q (q (w 0x1e9a053c06f014d 0x10604d80410152 0x23a42c5802b11fd 0x175c05284610116) (w 0x42405785cd0b8a 0x16c03488b907fe 0x89c04d802100ca 0x6a2010c0cb043e)) (q (w 0x7420380210046 0x86020821f044e 0x26c02680770fe5 0x1ed2010c0410042) (w 0x8ec00c87e7007e 0x7fc0f781b88047 0x17c403587a50f4e 0xae0e480030046))) (q (q (w 0x2ac10881f50ab9 0x940a880cd0026 0x5cc3ec83950016 0xb4c02c88c5056a) (w 0x8340398389010a 0x2e403782270056 0x8ec01080190a22 0x1bc01a84188027)) (q (w 0x89c1a184450102 0x109a009c0210026 0x127c52c89e3067a 0x17c402281d10172) (w 0x235437288e08043 0x28c0d4815102e6 0x1bc113801d043e 0xf5c04640138026)))) (q (q (q (w 0xd0c44d844501d2 0xae222806f044e 0xfe11d80030091 0x20443d6880d0009) (w 0x2d40d840058026 0x36c12288310652 0x10c065844b02b2 0xe8c11784e70436)) (q (w 0x45c076808f080e 0x1400980ed007e 0x28201fc407022e 0xfc020c0b70196) (w 0x2ee4098823e807f 0x7c16680390d6a 0xc06d82451062 0x139c0ac823b14be))) (q (q (w 0x32c3d9823b04ba 0xfc0398075003f 0x45c2258407000a 0x56201cc06f0186) (w 0x32c0dd800d1172 0x4c01c806f0896 0xe604e87f2801b 0x1d8201fc01d014d)) (q (w 0x20dc41185530736 0xb4c14e800300a6 0x69434881048087 0x278c0388191028a) (w 0xc00281d11772 0x127c2f8863914b2 0x127c07682bf000b 0x1042f88117080e)))))) (q (q (q (q (q (w 0x10603780c3001a 0x1d4039844b003d 0x10405980c3022e 0xaa200fc01300de) (w 0x208c1cd8451099e 0xc1798053106e 0x34169829d0fde 0xfc3d3400d803e)) (q (w 0x7c01c801f001a 0xa4c0188094801b 0x8c133821f003a 0x9c00380b7051a) (w 0x3400b87e705de 0x1eb200fc06f0026 0x12011c00300d6 0x72415f802301e6))) (q (q (w 0x17c43058013093e 0x10c1cf4005803e 0x3400280b70302 0x20c4874005803e) (w 0xe6169849f0063 0xe2401c870706b1 0x4c002820d0166 0x7a002c01f001a)) (q (w 0x3bc06a40218042 0x7c0028021093e 0x7c01480b6803f 0x134106401f800a) (w 0x160068005003e 0x17c400181850c2d 0x1fbc169829d04ae 0x1f6400980170fea)))) (q (q (q (w 0x8aa00fc005001a 0x188c1498025043e 0x1e9c05b801d089e 0x17c43ec801f0112) (w 0x3400b80050fea 0x19e431e401d8026 0x11a40ce894d146a 0x943d180cd0282)) (q (w 0xc448800b0002 0x7ec02c87ef0fb2 0xb4c01e87ed0476 0x3400b80050fea) (w 0x1400e80610026 0x7c29d8000803f 0x1fb43f787d903f6 0x143fa82d30476))) (q (q (w 0x16009800d002e 0x74106804d0711 0x1062002c00d000a 0x1cba006c0050196) (w 0x940fd80e7019a 0xc3f288110016 0x224402c823b0846 0x5e009800505a6)) (q (w 0xf5c566838d1299 0xc05f88dd052a 0x940e087a2803b 0x39c2c0801d0016) (w 0x8ec036800303f6 0xf458d80590846 0x7600282d31122 0x2ac04f8a9900fd))))) (q (q (q (q (w 0x237406682d51806 0x743ef800b07ae 0x16458d80db002e 0x1b4006844505a6) (w 0x5e00284230026 0x4402583450469 0x3a41eb88dd05aa 0x3f42118017017a)) (q (w 0x5e002806f088a 0xa7406782670fcd 0x1407e8423002e 0x125c2fc4017801a) (w 0x27c3d180631356 0x237416a80110162 0x8ec10a87af088a 0x4c07e87ad0f6a))) (q (q (w 0x5c1eb80e90f66 0x434206401d800a 0x7400fc46b01d2 0x3400280170f4a) (w 0x5dc05d800e802f 0x141f982d500f6 0x7600284450ffe 0xc6c208839b0319)) (q (w 0x19bc2af85f71102 0x33400089f5177e 0x146c00e81e10f46 0xb5401980b10b02) (w 0x164036800d0006 0x5411d821511d6 0x2c6c06d82d3007a 0x560028423002e)))) (q (q (q (w 0x543d4802d0f65 0x31a00ac005002e 0x5c00a80bd005a 0x33a00ac0050846) (w 0x2200ec0050846 0x110c0a680e9096a 0x5400b801d0f52 0xb2c0334009800a)) (q (w 0x2c400580e9096a 0x304063834d0886 0x5c00a80090fce 0x1407e8423001a) (w 0xfec15380788013 0x2b32005c0050026 0x1f7446e83d704de 0x2006c4450fca))) (q (q (w 0x2c00681fb00da 0x8ec29d844500de 0x6002842305a6 0x300c05d800f1135) (w 0x1bc1eb807b05aa 0x204407488dd088a 0x14e400280130002 0x9bc02a40018012)) (q (w 0xf5c1d1844500de 0x43d980050026 0x145443240018012 0x4c475802305a6) (w 0x69a005c0010012 0x1372006c17701ee 0x1ea41f984ab102e 0x8bc137841d003e))))))) (q (q (q (q (q (w 0x14ec222806f07ae 0x400587ad0746 0x2429c80050026 0x116446e80bc8003) (w 0x32005c0050846 0xfcc3dd84ab157e 0x31c3b5801b10d2 0xf5c00884010016)) (q (w 0x111403787e704de 0x4060828d011e 0x108c00980090a72 0x12000c00501fa) (w 0x11c000c00100fa 0x91c06281d8800b 0x24404540098002 0x41fd81d30582))) (q (q (w 0x36000822c8017 0x111406482c100b9 0x35a007c00101d2 0x413040118002) (w 0x5600082a28027 0xada00bc001112d 0x4164401b8002 0x7e00080d8803b)) (q (w 0xe42010c001012d 0x40bc40238002 0xa600080f0804b 0x322016c0010131) (w 0x420b40338002 0xf600081348073 0x58201fc00100ad 0x406940418002)))) (q (q (q (w 0x600080928087 0x2002022c0190fe9 0x2a023c0190302 0x15e2005c01d087a) (w 0x6ec07f8035068a 0x14006844500de 0xd611980f8803b 0x2e00580e90039)) (q (w 0x2c3ec8017014d 0x10c45c80348017 0xcc00680150046 0x1bc02180d0802b) (w 0x8342f886230526 0x342038033002a 0x2e007800b0fd2 0x5600281570f55))) (q (q (w 0x108c1c482d30061 0xb408b800b093e 0x51401240178016 0x216c0fb82d700be) (w 0x2c24f83a31046 0x1427385110006 0x2c00a8017160a 0xb4c11382b4802b)) (q (w 0x2c21183890fbe 0x1c0168015022e 0x10407140078016 0xcc010812f01f2) (w 0x1eb4037804f00de 0x34003800b160a 0x2c01d803d002a 0x3405340018002))))) (q (q (q (w 0x202c005c019000f 0x7a00ac001000a 0x3fc45c80410052 0x34008806f0896) (w 0x4400780448023 0x1c043400f8002 0x3c00a853b004e 0x17b401540078002)) (q (w 0x43fa80071026 0x3fc02880ac801f 0x1bc2258227003e 0xe4014801b001a) (w 0xbc01b80130012 0x340038813010e 0xc7401f40078002 0x11c15281ff0816))) (w 0x14000880b080e 0x2c001800f000e 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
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
  intro h14 h15 h20 h27 h28 h41 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u80 := (R u79 (R u78 (R u76 Z804 76) 78) 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2705605 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4140,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1158 85),(R u121 Z2102 121),(R u121 Z3137 121)⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1449 21),Z2366,Z3415⟩,⟨(R (R u76 Z616 76) u80 80),(R Z1655 u80 80),(R (R Z2566 u58 58) u178 178),Z3810⟩,⟨(R Z983 u91 91),(R u101 Z1894 101),Z2823,(R Z4028 u20 20)⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1217 120),Z2169,Z3206⟩,⟨(R u1 Z408 1),Z1518,Z2390,Z3495⟩,⟨(R (R u78 Z720 78) u80 80),(R u100 Z1749 100),(R (R Z2615 u59 59) u179 179),(R Z3900 u20 20)⟩,⟨Z1036,(R u101 Z1933 101),(R u120 Z2892 120),Z4065⟩⟩,⟨⟨(R u1 Z104 1),(R u57 (R u27 Z1248 27) 57),(R u100 Z2254 100),Z3258⟩,⟨(R u78 Z491 78),(R u78 Z1543 78),(R u79 Z2424 79),Z3610⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1797 100),(R u100 Z2676 100),Z3988⟩,⟨(R u85 Z1073 85),(R u37 Z1972 37),(R u121 Z2932 121),Z4086⟩⟩,⟨⟨(R u76 Z178 76),Z1338,Z2329,(R Z3313 u124 124)⟩,⟨(R (R Z534 u12 12) u15 15),(R u79 Z1587 79),(R Z2485 u80 80),Z3670⟩,⟨Z923,(R u100 Z1867 100),(R u101 (R u85 Z2746 85) 101),Z4006⟩,⟨(R u85 Z1108 85),(R u100 Z2042 100),(R u121 Z2979 121),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4146,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1168 85),Z2135,(R u121 Z3150 121)⟩,⟨(R u79 Z343 79),(R u21 Z1462 21),(R u78 Z2370 78),Z3425⟩,⟨(R u79 (R u78 Z645 78) 79),Z1659,Z2590,Z3822⟩,⟨Z1016,(R u101 Z1901 101),(R u120 Z2837 120),Z4035⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1221 120),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z3210⟩,⟨(R u65 Z434 65),Z1527,(R Z2406 u15 15),Z3506⟩,⟨(R u79 Z765 79),(R u100 Z1753 100),(R (R Z2620 u59 59) u179 179),Z3907⟩,⟨Z1040,(R u101 Z1938 101),(R u120 Z2906 120),Z4070⟩⟩,⟨⟨(R u65 Z118 65),(R u121 Z1280 121),(R u76 Z2262 76),Z3262⟩,⟨(R u78 (R u76 Z497 76) 78),Z1548,(R u79 Z2428 79),Z3637⟩,⟨(R u85 (R u65 Z862 65) 85),Z1808,(R u120 (R u100 Z2685 100) 120),Z3992⟩,⟨(R u21 Z1078 21),(R u101 Z1987 101),(R u121 Z2936 121),Z4090⟩⟩,⟨⟨(R u76 Z184 76),(R u27 Z1355 27),Z2340,Z3321⟩,⟨(R u79 (R u76 Z545 76) 79),(R u79 Z1599 79),Z2511,Z3745⟩,⟨Z927,(R u37 Z1873 37),(R Z2776 u56 56),Z4014⟩,⟨Z1129,(R u100 Z2048 100),(R u121 Z3036 121),Z4124⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4152,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1182,(R (R (R Z2142 u41 41) u58 58) u170 170),Z3168⟩,⟨Z353,Z1496,(R u78 Z2374 78),Z3447⟩,⟨(R u79 Z656 79),(R u101 (R u65 Z1692 65) 101),Z2594,Z3854⟩,⟨Z1021,(R u37 Z1907 37),(R u120 Z2841 120),Z4040⟩⟩,⟨⟨(R u65 Z68 65),Z1225,Z2218,Z3227⟩,⟨Z459,Z1533,Z2413,Z3522⟩,⟨(R (R u79 Z772 79) u80 80),Z1758,Z2643,Z3913⟩,⟨(R u21 (R Z1059 u5 5) 21),Z1957,(R u120 Z2910 120),Z4074⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u37 Z2278 37),Z3294⟩,⟨(R u76 Z501 76),(R u27 Z1558 27),Z2444,Z3645⟩,⟨Z883,(R u100 Z1845 100),Z2700,Z3998⟩,⟨(R u21 Z1083 21),(R u101 Z1998 101),(R u121 Z2940 121),Z4099⟩⟩,⟨⟨(R u78 Z284 78),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2351 u14 14),Z3326⟩,⟨(R u76 Z599 76),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2548,Z3753⟩,⟨Z934,(R u37 Z1879 37),(R u120 Z2792 120),(R Z4019 u20 20)⟩,⟨(R u21 Z1140 21),(R u120 Z2053 120),(R u57 Z3106 57),Z4128⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4160,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1213,Z2165,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z401 u80 80),Z1507,Z2383,Z3471⟩,⟨(R u78 Z704 78),Z1712,Z2606,Z3871⟩,⟨Z1028,(R u37 Z1912 37),Z2851,Z4044⟩⟩,⟨⟨Z87,Z1235,Z2222,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R (R Z481 u12 12) u14 14),Z1539,(R u79 Z2417 79),Z3598⟩,⟨Z797,Z1785,Z2647,(R Z3982 u20 20)⟩,⟨(R u85 Z1064 85),(R u37 Z1961 37),(R u57 Z2927 57),Z4082⟩⟩,⟨⟨(R u100 Z174 100),Z1331,(R u101 Z2304 101),(R u120 Z3304 120)⟩,⟨Z505,(R u27 Z1571 27),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3663⟩,⟨(R Z906 u20 20),(R u100 Z1855 100),(R u37 (R u21 Z2720 21) 37),Z4002⟩,⟨(R u85 Z1104 85),Z2011,(R u121 Z2944 121),Z4114⟩⟩,⟨⟨(R u78 Z290 78),(R u76 Z1434 76),(R u78 Z2359 78),Z3352⟩,⟨(R (R u76 Z612 76) u80 80),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2560,Z3765⟩,⟨(R Z959 u20 20),(R u37 (R Z1888 u5 5) 37),Z2796,(R Z4024 u20 20)⟩,⟨(R u21 Z1144 21),(R u120 Z2057 120),(R u57 Z3118 57),Z4134⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4141,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1159 85),(R u121 Z2106 121),(R u121 Z3138 121)⟩,⟨(R u79 Z331 79),(R u21 Z1452 21),Z2367,Z3418⟩,⟨(R (R u76 Z617 76) u80 80),(R Z1656 u80 80),(R (R Z2567 u58 58) u178 178),Z3816⟩,⟨(R Z984 u91 91),(R u101 Z1895 101),Z2824,(R Z4029 u20 20)⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1218 120),Z2170,Z3207⟩,⟨(R u1 Z411 1),(R Z1521 u14 14),Z2394,Z3500⟩,⟨(R (R u78 Z721 78) u80 80),(R u100 Z1750 100),(R (R Z2616 u59 59) u179 179),Z3901⟩,⟨Z1037,(R u101 Z1934 101),(R u120 Z2894 120),Z4066⟩⟩,⟨⟨(R u65 Z115 65),(R u57 (R u27 Z1251 27) 57),(R u76 Z2256 76),Z3259⟩,⟨(R u78 Z492 78),Z1544,Z2425,Z3613⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1799 100),(R u120 (R u100 Z2679 100) 120),Z3989⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z1983 u167 167),(R u121 Z2933 121),Z4087⟩⟩,⟨⟨(R u100 Z180 100),Z1339,Z2330,Z3317⟩,⟨(R u79 (R u76 Z539 76) 79),Z1588,(R Z2486 u80 80),Z3689⟩,⟨Z924,(R u100 Z1868 100),Z2753,Z4007⟩,⟨(R u85 Z1110 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2980 121),Z4119⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4147,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1169 85),(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z3158⟩,⟨(R u79 Z344 79),(R u85 Z1475 85),(R u78 Z2371 78),Z3427⟩,⟨(R u79 (R u78 Z647 78) 79),(R u37 (R u1 Z1666 1) 37),Z2591,Z3823⟩,⟨Z1017,(R u101 (R Z1904 u69 69) 101),(R u120 Z2838 120),Z4036⟩⟩,⟨⟨(R u65 Z64 65),Z1222,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z3211⟩,⟨(R u65 Z437 65),(R u78 Z1529 78),Z2409,Z3517⟩,⟨(R u79 Z767 79),(R u100 Z1754 100),Z2632,Z3908⟩,⟨Z1041,(R u101 Z1939 101),(R u120 Z2907 120),Z4071⟩⟩,⟨⟨(R u65 Z126 65),Z1288,(R u100 (R u76 Z2264 76) 100),Z3263⟩,⟨(R u78 (R u76 Z498 76) 78),Z1553,Z2429,Z3639⟩,⟨(R u85 (R u65 Z868 65) 85),Z1809,(R u120 Z2686 120),Z3995⟩,⟨(R u21 Z1080 21),(R u101 Z1995 101),(R u121 Z2937 121),Z4091⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u27 Z1358 27),Z2341,Z3322⟩,⟨(R u76 Z547 76),(R Z1601 u91 91),(R u121 Z2516 121),Z3746⟩,⟨Z929,(R u37 Z1875 37),(R Z2777 u56 56),Z4015⟩,⟨(R u21 Z1130 21),(R u120 (R u100 Z2049 100) 120),(R u121 Z3037 121),Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4153,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1190,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R Z376 u136 136),Z1500,(R u78 Z2375 78),Z3449⟩,⟨(R u79 Z660 79),(R u101 (R u65 Z1698 65) 101),Z2600,Z3866⟩,⟨Z1022,(R u37 Z1908 37),(R u120 Z2842 120),Z4041⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1226 120),Z2219,Z3231⟩,⟨Z469,(R u78 Z1536 78),Z2414,Z3524⟩,⟨(R (R u79 Z773 79) u80 80),Z1763,Z2644,Z3916⟩,⟨(R u85 Z1060 85),Z1958,(R u120 Z2911 120),Z4077⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2284 37),(R u120 Z3298 120)⟩,⟨(R u78 Z502 78),(R u27 Z1560 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3649⟩,⟨Z901,(R u100 Z1846 100),(R u37 (R u21 Z2710 21) 37),Z3999⟩,⟨(R u21 Z1084 21),(R u101 Z1999 101),(R u121 Z2941 121),Z4100⟩⟩,⟨⟨Z286,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R Z2353 u14 14),Z3327⟩,⟨(R u76 Z600 76),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2551,Z3755⟩,⟨Z936,(R u37 Z1880 37),(R u120 Z2793 120),(R Z4020 u20 20)⟩,⟨(R u21 Z1141 21),(R u120 (R u100 Z2054 100) 120),(R u57 Z3111 57),Z4131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4161,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1214,Z2166,Z3196⟩,⟨(R Z403 u80 80),Z1511,Z2385,Z3475⟩,⟨(R u78 Z705 78),Z1729,Z2607,Z3872⟩,⟨Z1030,(R u37 Z1913 37),Z2858,Z4045⟩⟩,⟨⟨Z88,(R u57 (R u27 Z1239 27) 57),Z2250,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u78 (R u76 Z486 76) 78),(R u78 Z1540 78),(R u79 Z2418 79),Z3603⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R Z1787 u36 36),(R u60 Z2649 60),Z3983⟩,⟨(R u85 Z1066 85),(R u37 Z1969 37),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185),Z4083⟩⟩,⟨⟨(R u76 Z175 76),Z1335,(R u101 Z2311 101),(R u120 Z3305 120)⟩,⟨Z512,(R Z1577 u15 15),Z2482,Z3665⟩,⟨Z920,(R u100 Z1857 100),(R u101 (R u85 Z2736 85) 101),Z4003⟩,⟨(R u85 Z1105 85),Z2020,(R u121 Z2945 121),Z4115⟩⟩,⟨⟨(R u78 Z291 78),(R u76 Z1437 76),Z2361,Z3384⟩,⟨(R (R u76 Z613 76) u80 80),Z1637,(R (R Z2562 u58 58) u178 178),Z3773⟩,⟨Z968,(R u101 Z1889 101),Z2797,(R Z4025 u20 20)⟩,⟨(R Z1154 u151 151),(R u121 Z2093 121),(R u57 Z3124 57),Z4135⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4142,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1166 85),(R u121 Z2109 121),(R u121 Z3143 121)⟩,⟨(R u79 Z334 79),(R u21 Z1456 21),(R u78 Z2368 78),Z3420⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R Z1657 u80 80),Z2588,Z3817⟩,⟨Z985,(R u101 Z1896 101),(R Z2829 u56 56),(R Z4032 u20 20)⟩⟩,⟨⟨(R u1 Z45 1),Z1219,Z2188,Z3208⟩,⟨(R u1 Z414 1),(R Z1524 u14 14),Z2399,Z3501⟩,⟨(R (R u78 Z723 78) u80 80),(R u100 Z1751 100),(R (R Z2618 u59 59) u179 179),Z3904⟩,⟨Z1038,(R u101 Z1936 101),(R u120 Z2899 120),Z4068⟩⟩,⟨⟨(R u65 Z116 65),(R u121 Z1268 121),(R u100 (R u76 Z2258 76) 100),Z3260⟩,⟨Z495,(R u78 Z1545 78),(R u79 Z2426 79),Z3632⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1800 100),(R u120 Z2680 120),Z3990⟩,⟨Z1076,(R u101 Z1985 101),(R u121 Z2934 121),Z4088⟩⟩,⟨⟨(R u76 Z181 76),Z1340,Z2332,Z3318⟩,⟨(R u76 Z542 76),(R u79 Z1589 79),(R Z2487 u80 80),Z3696⟩,⟨Z925,(R u100 Z1869 100),Z2770,Z4008⟩,⟨(R u85 Z1111 85),(R u120 Z2045 120),(R u121 Z2981 121),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4148,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1170 85),(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z3166⟩,⟨(R u79 Z346 79),(R u85 Z1481 85),Z2372,Z3428⟩,⟨(R u79 (R u78 Z648 78) 79),(R u37 (R u1 Z1672 1) 37),Z2592,Z3824⟩,⟨Z1018,Z1905,(R u120 Z2839 120),Z4037⟩⟩,⟨⟨(R u65 Z65 65),(R u120 Z1223 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3225⟩,⟨(R u65 Z443 65),Z1530,Z2411,Z3519⟩,⟨(R u79 Z769 79),Z1755,Z2641,Z3910⟩,⟨(R u21 Z1049 21),(R u101 Z1940 101),(R u120 Z2908 120),Z4072⟩⟩,⟨⟨(R u65 Z127 65),Z1305,(R u100 (R u76 Z2267 76) 100),(R u120 Z3292 120)⟩,⟨(R u76 Z499 76),(R u27 Z1554 27),Z2435,Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),Z1811,(R u100 Z2689 100),Z3996⟩,⟨(R u21 Z1081 21),(R u101 Z1996 101),(R u121 Z2938 121),Z4092⟩⟩,⟨⟨(R u100 Z186 100),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2343,Z3323⟩,⟨(R u79 Z551 79),Z1606,Z2541,Z3749⟩,⟨Z930,(R u37 Z1876 37),(R u120 Z2790 120),Z4016⟩,⟨(R u21 Z1131 21),(R u100 Z2050 100),(R u121 Z3039 121),Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4158,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1196,Z2161,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z395,Z1501,Z2376,Z3469⟩,⟨(R u78 Z702 78),(R u101 (R u65 Z1703 65) 101),Z2601,Z3868⟩,⟨Z1026,(R u37 Z1910 37),Z2849,Z4042⟩⟩,⟨⟨(R u65 Z70 65),(R u120 Z1227 120),Z2220,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z479,Z1537,(R u79 Z2415 79),Z3525⟩,⟨(R (R u79 Z774 79) u80 80),Z1765,Z2645,Z3917⟩,⟨(R u85 Z1061 85),(R u37 Z1959 37),(R u57 Z2923 57),Z4078⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z1314 u28 28) u58 58) u154 154),(R u37 Z2290 37),(R u120 Z3299 120)⟩,⟨(R u78 Z503 78),Z1562,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3651⟩,⟨Z903,(R u100 Z1851 100),(R u37 (R u21 Z2716 21) 37),Z4000⟩,⟨(R u21 Z1085 21),(R u101 Z2000 101),(R u121 Z2942 121),Z4101⟩⟩,⟨⟨(R u78 Z287 78),Z1431,Z2356,Z3328⟩,⟨(R u76 Z601 76),(R (R Z1630 u64 64) u160 160),Z2553,Z3756⟩,⟨(R u27 Z954 27),(R u37 Z1882 37),(R u120 Z2794 120),(R Z4021 u20 20)⟩,⟨(R u21 Z1142 21),(R u100 Z2055 100),(R u57 Z3112 57),Z4132⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4167,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u120 Z1215 120),Z2167,Z3199⟩,⟨(R Z404 u80 80),Z1513,Z2387,Z3488⟩,⟨(R (R u78 Z718 78) u80 80),Z1732,Z2610,Z3898⟩,⟨Z1032,(R u37 Z1914 37),(R u120 Z2888 120),Z4048⟩⟩,⟨⟨(R u1 Z102 1),(R u57 Z1242 57),(R u100 Z2251 100),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u76 Z488 76),Z1541,Z2420,Z3608⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z1788 u36 36),(R (R (R Z2670 u20 20) u36 36) u56 56),Z3984⟩,⟨(R u85 Z1068 85),(R u37 Z1970 37),(R u121 Z2930 121),Z4084⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1336,(R u101 Z2317 101),Z3306⟩,⟨(R u27 Z528 27),(R u79 Z1582 79),(R Z2483 u80 80),Z3666⟩,⟨Z921,(R u100 Z1865 100),(R u101 (R u85 Z2742 85) 101),Z4004⟩,⟨(R u85 Z1106 85),Z2026,(R u121 Z2977 121),Z4116⟩⟩,⟨⟨(R u78 Z293 78),(R (R Z1442 u91 91) u124 124),(R u78 Z2362 78),Z3385⟩,⟨(R (R u76 Z614 76) u80 80),(R Z1653 u80 80),(R (R Z2563 u58 58) u178 178),Z3774⟩,⟨Z969,(R u101 Z1890 101),Z2804,(R Z4026 u20 20)⟩,⟨(R u85 Z1156 85),(R u121 Z2096 121),Z3129,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4143,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1167 85),Z2117,(R u121 Z3144 121)⟩,⟨(R u79 Z335 79),(R u21 Z1461 21),Z2369,Z3424⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z1658 u80 80),Z2589,Z3820⟩,⟨(R Z988 u91 91),(R u101 Z1898 101),(R Z2830 u56 56),(R Z4033 u20 20)⟩⟩,⟨⟨(R u65 Z62 65),Z1220,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3209⟩,⟨(R (R Z429 u41 41) u137 137),(R Z1525 u14 14),(R Z2404 u15 15),Z3505⟩,⟨(R u79 Z764 79),(R u100 Z1752 100),(R (R Z2619 u59 59) u179 179),Z3905⟩,⟨Z1039,(R u101 Z1937 101),(R u120 Z2905 120),Z4069⟩⟩,⟨⟨(R u65 Z117 65),(R u121 Z1271 121),(R u100 Z2260 100),Z3261⟩,⟨(R u78 (R u76 Z496 76) 78),(R u78 Z1546 78),(R u79 Z2427 79),Z3635⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1801 100),(R u100 Z2683 100),Z3991⟩,⟨(R u21 Z1077 21),(R u101 Z1986 101),(R u121 Z2935 121),Z4089⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u27 Z1353 27),Z2335,Z3319⟩,⟨(R u79 (R u76 Z543 76) 79),(R u79 Z1595 79),(R u57 Z2490 57),Z3742⟩,⟨Z926,(R u100 Z1870 100),Z2771,Z4013⟩,⟨(R u85 Z1112 85),(R u120 Z2047 120),(R u121 Z2982 121),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1171 85),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3167⟩,⟨(R Z349 u69 69),(R u85 Z1487 85),(R u78 Z2373 78),Z3441⟩,⟨(R u78 Z651 78),(R u37 (R u1 Z1678 1) 37),Z2593,Z3825⟩,⟨Z1020,(R u37 Z1906 37),(R u120 Z2840 120),Z4039⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1224 120),Z2217,Z3226⟩,⟨Z455,(R u78 Z1532 78),(R u79 Z2412 79),Z3521⟩,⟨(R (R u79 Z771 79) u80 80),Z1756,Z2642,Z3911⟩,⟨(R u21 Z1050 21),(R u101 Z1941 101),(R u120 Z2909 120),Z4073⟩⟩,⟨⟨(R u65 Z128 65),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2276,Z3293⟩,⟨(R u76 Z500 76),Z1557,Z2439,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),Z1817,(R u120 (R u100 Z2692 100) 120),Z3997⟩,⟨(R u21 Z1082 21),(R u101 Z1997 101),(R u121 Z2939 121),Z4094⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2346,Z3325⟩,⟨(R u79 Z556 79),Z1609,Z2547,Z3752⟩,⟨Z932,(R u37 Z1878 37),(R u120 Z2791 120),(R Z4017 u20 20)⟩,⟨(R u21 Z1133 21),(R u120 Z2051 120),Z3105,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4159,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1205 u20 20) u56 56),Z2164,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R Z400 u80 80),Z1504,Z2382,Z3470⟩,⟨(R u78 Z703 78),(R u101 (R u65 Z1704 65) 101),Z2604,Z3870⟩,⟨Z1027,(R u37 Z1911 37),Z2850,Z4043⟩⟩,⟨⟨(R u65 Z71 65),Z1229,Z2221,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R (R Z480 u12 12) u14 14),(R u78 Z1538 78),Z2416,Z3546⟩,⟨(R (R u79 Z775 79) u80 80),Z1782,Z2646,(R Z3981 u20 20)⟩,⟨(R u85 Z1062 85),(R u37 Z1960 37),(R u57 Z2925 57),Z4081⟩⟩,⟨⟨(R u76 Z172 76),Z1322,(R (R Z2299 u41 41) u173 173),Z3300⟩,⟨(R u78 Z504 78),(R u27 Z1566 27),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3661⟩,⟨(R Z904 u20 20),(R u100 Z1853 100),(R u37 (R u21 Z2719 21) 37),Z4001⟩,⟨(R u85 Z1103 85),Z2009,(R u121 Z2943 121),Z4102⟩⟩,⟨⟨(R u78 Z288 78),(R u76 Z1432 76),Z2358,Z3351⟩,⟨(R u76 Z607 76),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2557,Z3757⟩,⟨(R u27 Z956 27),(R u37 Z1885 37),(R u120 Z2795 120),(R Z4023 u20 20)⟩,⟨(R u21 Z1143 21),(R u120 (R u100 Z2056 100) 120),(R u57 Z3117 57),Z4133⟩⟩⟩,⟨⟨⟨Z35,Z1216,Z2168,Z3205⟩,⟨(R Z405 u80 80),Z1515,Z2388,Z3491⟩,⟨(R (R u78 Z719 78) u80 80),(R Z1735 u36 36),Z2613,Z3899⟩,⟨Z1033,(R u101 Z1932 101),(R u120 Z2889 120),Z4049⟩⟩,⟨⟨(R u1 Z103 1),(R u57 Z1245 57),(R u76 Z2253 76),Z3247⟩,⟨(R u76 Z489 76),(R u78 Z1542 78),(R u79 Z2421 79),Z3609⟩,⟨Z830,(R u100 Z1796 100),(R u120 Z2674 120),Z3987⟩,⟨(R u85 Z1069 85),(R u37 Z1971 37),(R u121 Z2931 121),Z4085⟩⟩,⟨⟨(R u100 Z177 100),Z1337,Z2325,(R u120 Z3310 120)⟩,⟨(R u27 Z532 27),Z1583,(R Z2484 u80 80),Z3668⟩,⟨Z922,(R u100 Z1866 100),(R u101 (R u85 Z2745 85) 101),Z4005⟩,⟨(R u85 Z1107 85),(R (R Z2034 u36 36) u56 56),(R u121 Z2978 121),Z4117⟩⟩,⟨⟨(R Z296 u69 69),Z1447,(R u78 Z2365 78),Z3412⟩,⟨(R u76 Z615 76),Z1654,(R (R Z2565 u58 58) u178 178),Z3800⟩,⟨Z972,(R u101 Z1892 101),Z2806,(R Z4027 u20 20)⟩,⟨(R u85 Z1157 85),(R u121 Z2100 121),(R u121 Z3132 121),Z4139⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
