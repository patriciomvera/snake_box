import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s2753601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125357211287616) (lf 57349) (lf 57349)) (lf 4228259887) (lf 15906480325) (lf 9298226494919463764140)) (node (lf 112711552868493) (lf 12416606359) (lf 121510599237781) (lf 8523833403)) (node (lf 6241624077) (lf 1432213955031851054) (lf 123709890928845) (lf 3195173)) (node (lf 11745435815) (lf 1630279) (lf 486444291670442020) (lf 3252619))) (node (node (node (lf 106662426886276) (lf 876611) (lf 106662426886276) (lf 106662426886276)) (lf 35737416622097) (lf 16040730831) (lf 16040960177)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 531476438915268630) (lf 139105067180253)) (node (lf 270353) (lf 2089151) (lf 12913288357382577635406) (lf 3211569)) (node (lf 468400752277372964) (lf 8486466157489704943750) (lf 4058752127208773959718) (lf 9664552976))) (node (node (node (lf 1543577607) (lf 125358687682646) (lf 1543577607) (lf 1543577607)) (lf 12953460905) (lf 123709085573265) (lf 811091)) (node (lf 117110136283283) (lf 4362575931) (lf 8255152219) (lf 572024230804963390)) (node (lf 319523) (lf 106115557105825) (lf 17114587343) (lf 3342661)) (node (lf 8560118009301034107016) (lf 1044949476048404616) (lf 15638257893) (lf 16912449571))) (node (node (node (lf 1122313) (lf 139653278580836) (lf 1122313) (lf 1122313)) (lf 32988906012708) (lf 14430150867) (lf 16980549845)) (node (lf 14429642887) (lf 139101174472891) (lf 68725718605909) (lf 3326211)) (node (lf 125905692598437) (lf 1613893) (lf 1013431976446263456) (lf 3293521)) (node (lf 4094042157) (lf 1925327) (lf 1925347) (lf 12080144436)))) (node (node (node (node (lf 155655) (lf 138551351017536) (lf 155655) (lf 155655)) (lf 7449600047) (lf 1695823) (lf 13503516619794991923246)) (node (lf 1215997189231337478) (lf 12819161239) (lf 8117540287063797563540) (lf 16980598971)) (node (lf 10805797015) (lf 140200686117051) (lf 1008927827197329612) (lf 3326245)) (node (lf 127004935774343) (lf 12027664488512300269574) (lf 9003074085041039229124) (lf 3342715))) (node (node (node (lf 4630585349) (lf 16913031292) (lf 4630585349) (lf 4630585349)) (lf 11215841098488869093392) (lf 14966972559) (lf 130857723298000)) (node (lf 1812127763) (lf 4228341787) (lf 999917878962176150) (lf 1139548161054703836)) (node (lf 6509830161) (lf 35738356260897) (lf 123710025162959) (lf 3195187)) (node (lf 101716168335525) (lf 13356277897) (lf 131407277777063) (lf 11274616867))) (node (node (node (lf 4764917767) (lf 138552827412566) (lf 4764917767) (lf 4764917767)) (lf 1466419) (lf 14027432081) (lf 2056437)) (node (lf 116560313360530) (lf 8389107771) (lf 14967087323) (lf 140204511707358)) (node (lf 29140078370853) (lf 869299194305052832) (lf 53332690051105) (lf 3293511)) (node (lf 385059) (lf 630851) (lf 15638257833) (lf 11274838056))) (node (node (node (lf 2751537157) (lf 139653412798566) (lf 2751537157) (lf 2751537157)) (lf 103916265447589) (lf 14430134419) (lf 16443416757)) (node (lf 262166) (lf 139101174472877) (lf 68725987057749) (lf 3178765)) (node (lf 99517413499013) (lf 11953868503918561476612) (lf 106993846205060452603936802) (lf 3342687)) (node (lf 7315234853) (lf 1679437) (lf 68726792429613) (lf 123157382692916)))) (node (node (node (node (lf 548883) (lf 14362001475) (lf 548883) (lf 548883)) (lf 12819226791) (lf 6375989319) (lf 16040911023)) (node (lf 11745222791) (lf 104465954029718) (lf 9003002018649834291348) (lf 2072701)) (node (lf 14966595727) (lf 12953575599) (lf 69825498701915) (lf 3326247)) (node (lf 1035923583082487942) (lf 15503843527) (lf 9003074083391570215076) (lf 105562780467216))) (node (node (node (lf 11074084997) (lf 123159530176596) (lf 11074084997) (lf 11074084997)) (lf 106114751783057) (lf 53331750412305) (lf 130857454665904)) (node (lf 10134659219) (lf 16845873339) (lf 123709622509781) (lf 9335178535360133824700)) (node (lf 6510092321) (lf 35738289143856) (lf 15101321423) (lf 3211583)) (node (lf 128105521160359) (lf 15638143175) (lf 1044962122311188646) (lf 1597475))) (node (node (node (lf 11208302727) (lf 15033262176) (lf 11208302727) (lf 11208302727)) (lf 11289668610479358230546) (lf 1712273) (lf 2056419)) (node (lf 5838659591) (lf 4362575917) (lf 16846151899) (lf 1148555359906676926)) (node (lf 55528088969221) (lf 565315) (lf 53332488618016) (lf 3244363)) (node (lf 10994736881380318609442) (lf 745539) (lf 15638241449) (lf 123156577386536))) (node (node (node (lf 11342520455) (lf 17047576702) (lf 11342520455) (lf 11342520455)) (lf 134702322458773) (lf 50583239802948) (lf 8523800679)) (node (lf 6107127827) (lf 1135012671898730668) (lf 8389402717) (lf 3326221)) (node (lf 1026915284316102788) (lf 13758931077) (lf 59930162520133) (lf 3309933)) (node (lf 15906250925) (lf 5436448781) (lf 16980484325) (lf 15772057652)))) (node (node (node (node (lf 1597573) (lf 15301640259) (lf 1597573) (lf 1597573)) (lf 16040583343) (lf 7449731087) (lf 140203773452495)) (node (lf 26939175837705) (lf 12953526441) (lf 531476438915366982) (lf 68727664902236)) (node (lf 999903581619568782) (lf 17114325179) (lf 69825364451415) (lf 3260715)) (node (lf 26940786663433) (lf 15503777927) (lf 61029808365639) (lf 117657408552976))) (node (node (node (lf 11074183301) (lf 15772319828) (lf 11074183301) (lf 11074183301)) (lf 11879686313) (lf 15101206735) (lf 974899)) (node (lf 10403111059) (lf 16845856923) (lf 123159866687700) (lf 69827243663423)) (node (lf 15101075617) (lf 106115691421857) (lf 17114587355) (lf 3178821)) (node (lf 8560118009301034123428) (lf 15638143185) (lf 7047274597) (lf 15301640227))) (node (node (node (lf 11208417415) (lf 126459138850916) (lf 11208417415) (lf 11208417415)) (lf 1532083) (lf 6107603027) (lf 1859763)) (node (lf 14429642899) (lf 68723570810925) (lf 1810525) (lf 3227907)) (node (lf 88255274378863047984037892) (lf 1614019) (lf 1013431976714764496) (lf 3178833)) (node (lf 1532079) (lf 1679555) (lf 876643) (lf 15771959336))) (node (node (lf 756683911430455428) (lf 9002839869819446395028) (lf 121510599237843) (lf 8523849851)) (node (lf 119859250946194) (lf 69823350956079) (lf 8389369933) (lf 3244315)) (node (lf 56628003282983) (lf 125908377247941) (lf 59930162274341) (lf 3244399)) (node (lf 15906349229) (lf 7315628109) (lf 16980484269) (lf 13087801408))))) (node (node (node (node (node (lf 155653) (lf 126456722931776) (lf 155653) (lf 155653)) (lf 7449485359) (lf 15906611405) (lf 1957999)) (node (lf 94567664820356) (lf 12819308711) (lf 121510330671253) (lf 114248139091603012690067514)) (node (lf 32987496529932) (lf 1432213954964701230) (lf 139103322218709) (lf 3227941)) (node (lf 127005338443943) (lf 56630687948871) (lf 486445941139210276) (lf 3187075))) (node (node (node (lf 1089541) (lf 1925187) (lf 1089541) (lf 1089541)) (lf 35737416605737) (lf 14966972615) (lf 16040730801)) (node (lf 7674638256168252850312) (lf 4094124083) (lf 122610110881991) (lf 139105067180221)) (node (lf 532513) (lf 17114325167) (lf 123710025195735) (lf 3244337)) (node (lf 468396903785332744) (lf 14027382981) (lf 4353900032388126785574) (lf 15771762704))) (node (node (node (lf 2617319431) (lf 126458199326806) (lf 2617319431) (lf 2617319431)) (lf 11879653521) (lf 14027448465) (lf 811059)) (node (lf 117110136283269) (lf 68723839311931) (lf 6376087635) (lf 572024230268092478)) (node (lf 417827) (lf 7121298999747529801888) (lf 9371954918371161194702) (lf 3162439)) (node (lf 368675) (lf 1044953874094915720) (lf 15638257893) (lf 17046683683))) (node (node (node (lf 1140924423) (lf 15435915366) (lf 1140924423) (lf 1140924423)) (lf 4026966066) (lf 14698586323) (lf 16980549813)) (node (lf 2214780937) (lf 139100906021045) (lf 6241869909) (lf 3350935)) (node (lf 99517145063557) (lf 55531042086981) (lf 1013430876934635680) (lf 3342673)) (node (lf 7315267629) (lf 1794243) (lf 2056427) (lf 13087703092)))) (node (node (node (node (lf 286727) (lf 139650862661696) (lf 286727) (lf 286727)) (lf 11879702695) (lf 5436465223) (lf 13503584176538449985582)) (node (lf 9731956871) (lf 104465954128038) (lf 9003002018649834406036) (lf 17114816731)) (node (lf 14966595739) (lf 12953575599) (lf 1135030266232520908) (lf 3211559)) (node (lf 11745419399) (lf 12027736546106338197510) (lf 9003074085041039229092) (lf 9663963152))) (node (node (node (lf 4630814725) (lf 17046683715) (lf 4630814725) (lf 4630814725)) (lf 11215908654132681342992) (lf 16040714383) (lf 130857723297968)) (node (lf 3422740499) (lf 12819341499) (lf 972895731106496662) (lf 1139548161054703804)) (node (lf 6510092321) (lf 35738356162593) (lf 140202833862871) (lf 3227955)) (node (lf 92919941079177) (lf 14564335815) (lf 131407143297191) (lf 12080021539))) (node (node (node (lf 4765048839) (lf 139652339056726) (lf 4765048839) (lf 4765048839)) (lf 3959857203) (lf 15101206733) (lf 2007267)) (node (lf 116560313360516) (lf 35738221977645) (lf 16846135515) (lf 140204511707326)) (node (lf 55528357437477) (lf 869299194036617376) (lf 53332622934096) (lf 3342663)) (node (lf 483375) (lf 876621) (lf 15638257833) (lf 13087604776))) (node (node (node (lf 2751602697) (lf 16912449643) (lf 2751602697) (lf 2751602697)) (lf 103916265447573) (lf 14698569875) (lf 1040503)) (node (lf 180232) (lf 139100905971885) (lf 6510321749) (lf 3195149)) (node (lf 125906229502117) (lf 11953940561512599404548) (lf 15504023779) (lf 3309923)) (node (lf 7315365933) (lf 5436448837) (lf 68726792233005) (lf 125356405981236)))) (node (node (node (node (lf 9518817198302440767492) (lf 14362894422) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 11745419407) (lf 7449731143) (lf 17114718415)) (node (lf 13892968591) (lf 104465551376534) (lf 1761367) (lf 68727732019293)) (node (lf 14966841487) (lf 140200686117039) (lf 53332690001999) (lf 3162411)) (node (lf 1384489) (lf 13893165191) (lf 9003074085041038983332) (lf 9664225296))) (node (node (node (lf 13221568645) (lf 125358553464916) (lf 13221568645) (lf 13221568645)) (lf 12953460911) (lf 53331750395921) (lf 129757943038128)) (node (lf 10403094675) (lf 12819325083) (lf 14564384981) (lf 1139544861982818492)) (node (lf 53330676293649) (lf 35738289143840) (lf 17114603743) (lf 3277119)) (node (lf 97318121808009) (lf 14564253833) (lf 1071984270166769830) (lf 14227767331))) (node (node (node (lf 13355786375) (lf 15772418144) (lf 13355786375) (lf 13355786375)) (lf 1482931) (lf 15101206673) (lf 2056403)) (node (lf 1252047976952643590) (lf 68723839311917) (lf 14967070875) (lf 3162371)) (node (lf 55528894341157) (lf 581699) (lf 123710025212065) (lf 3260747)) (node (lf 1433773) (lf 876635) (lf 1908905) (lf 125355600674856))) (node (node (node (lf 9731907717) (lf 139654889193596) (lf 9731907717) (lf 9731907717)) (lf 6936804533563976614036) (lf 6174711890) (lf 8523800663)) (node (lf 1270064576834265106) (lf 1135012671898681516) (lf 68725718556749) (lf 3293455)) (node (lf 1026919682362613892) (lf 15369674949) (lf 55531981545509) (lf 3342701)) (node (lf 12684992677) (lf 6241755205) (lf 15906676941) (lf 138550545711156)))) (node (node (node (node (lf 1204359) (lf 15302418532) (lf 1204359) (lf 1204359)) (lf 8781505959783715618958) (lf 4058707078566841466894) (lf 140203773452463)) (node (lf 44533509398537) (lf 106115288703145) (lf 423386199232135190) (lf 68727664902204)) (node (lf 999903581619536014) (lf 17114325179) (lf 69825364418639) (lf 3309867)) (node (lf 26940786647049) (lf 127008023109831) (lf 61029808136231) (lf 123154966773776))) (node (node (node (lf 13221666949) (lf 138552693194836) (lf 13221666949) (lf 13221666949)) (lf 106114751766673) (lf 1712335) (lf 1007715)) (node (lf 14161207443) (lf 9224227824150620029082) (lf 1794139) (lf 69826438225983)) (node (lf 123708011454609) (lf 106115691323553) (lf 140202699579599) (lf 3195205)) (node (lf 8560081976655523119240) (lf 14564335753) (lf 57731273498665) (lf 15435874339))) (node (node (node (lf 13355901063) (lf 15301697636) (lf 13355901063) (lf 13355901063)) (lf 1466515) (lf 5704933395) (lf 1728691)) (node (lf 1237127) (lf 8389107765) (lf 53332555817045) (lf 3252619)) (node (lf 88255274414894044026257412) (lf 1630403) (lf 8302034753247350751392) (lf 3211601)) (node (lf 128655344124076) (lf 1925325) (lf 1007723) (lf 138549740404776))) (node (node (lf 9887797121270329483268) (lf 9002857884217955877012) (lf 119311307530389) (lf 8389615707)) (node (lf 4093911067) (lf 1432179870104240174) (lf 123709890978005) (lf 3277083)) (node (lf 56627600613383) (lf 125907840311429) (lf 486445941139456068) (lf 3285391)) (node (lf 8707709976289488437388) (lf 14832771277) (lf 15906480301) (lf 116561118134336))))) (node (node (node (node (node (lf 286725) (lf 12885778496) (lf 286725) (lf 286725)) (lf 4228243495) (lf 14832738445) (lf 69826438291535)) (node (lf 112159850864772) (lf 12416508055) (lf 134704470204565) (lf 17114833147)) (node (lf 50579682574348) (lf 12953575611) (lf 139103322218701) (lf 3260709)) (node (lf 11342766215) (lf 47834057990151) (lf 130307497681061) (lf 3219847))) (node (node (node (lf 872488965) (lf 1597547) (lf 872488965) (lf 872488965)) (lf 35737416605713) (lf 16040714439) (lf 15906709681)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 122609976533143) (lf 139104664527069)) (node (lf 794657) (lf 1581121) (lf 140202833862875) (lf 3309873)) (node (lf 468400752277372936) (lf 14564253893) (lf 4353927054535982366758) (lf 138548129792016))) (node (node (node (lf 4764803079) (lf 14362173526) (lf 4764803079) (lf 4764803079)) (lf 12953460881) (lf 15101206733) (lf 679987)) (node (lf 98966046916740) (lf 4094124085) (lf 6376087579) (lf 572022031244836926)) (node (lf 811043) (lf 869299194305118384) (lf 1843297) (lf 3211591)) (node (lf 483373) (lf 1044953874766020744) (lf 128108608659625) (lf 98967321215016))) (node (node (node (lf 2751537159) (lf 15772467302) (lf 2751537159) (lf 2751537159)) (lf 3557179428) (lf 14295916691) (lf 16443547861)) (node (lf 2147663880) (lf 106115557138605) (lf 8389369947) (lf 3211529)) (node (lf 125906229469349) (lf 46734412128261) (lf 1859683) (lf 3211615)) (node (lf 4094009381) (lf 1925339) (lf 1941613) (lf 116560312827956)))) (node (node (node (node (lf 548871) (lf 14227767363) (lf 548871) (lf 548871)) (lf 12819243183) (lf 6376005711) (lf 17114718439)) (node (lf 11745239183) (lf 104465954128022) (lf 9002984002601856041108) (lf 17114816699)) (node (lf 10805764239) (lf 1581247) (lf 1826911) (lf 3227943)) (node (lf 15503581351) (lf 12027736550504384708614) (lf 8707908163813707907236) (lf 92368640737296))) (node (node (node (lf 9463472261) (lf 17047249022) (lf 9463472261) (lf 9463472261)) (lf 106114751783081) (lf 8781650092566125265038) (lf 1071986469257216176)) (node (lf 5570224147) (lf 12685107379) (lf 999917878962077846) (lf 1139548161054572732)) (node (lf 4362346513) (lf 35738221944865) (lf 15101321431) (lf 3277107)) (node (lf 101716705222823) (lf 15638077639) (lf 1071984270166999238) (lf 12885426211))) (node (node (node (lf 9597689991) (lf 125359358771296) (lf 9597689991) (lf 9597689991)) (lf 3557187603) (lf 1843409) (lf 2007251)) (node (lf 1237015) (lf 4362575925) (lf 14832853147) (lf 140204511576254)) (node (lf 29139809902597) (lf 869298094524989600) (lf 53332622934048) (lf 3162443)) (node (lf 876591) (lf 647235) (lf 1908965) (lf 116559507521576))) (node (node (node (lf 9740061023700435124228) (lf 16913358972) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 101716973625493) (lf 8043744303020015894674) (lf 974951)) (node (lf 2147663880) (lf 864795044787683500) (lf 68725987057741) (lf 3244301)) (node (lf 125906229436549) (lf 14295867589) (lf 1053968771944571074) (lf 3178861)) (node (lf 11879686309) (lf 6241787981) (lf 13429720636300764741676) (lf 126455917625396)))) (node (node (node (node (lf 1106053) (lf 15033172035) (lf 1106053) (lf 1106053)) (lf 16040452263) (lf 5302181903) (lf 17114718383)) (node (lf 927837190414786694) (lf 12953526453) (lf 52232641470487) (lf 68727731888189)) (node (lf 855771900466610318) (lf 17114341567) (lf 69825498701911) (lf 3195179)) (node (lf 26940786663461) (lf 15503909063) (lf 1892455) (lf 13087408144))) (node (node (node (lf 10000375941) (lf 126458065109076) (lf 10000375941) (lf 10000375941)) (lf 11879702673) (lf 1513254010252525584) (lf 1007735)) (node (lf 12013707411) (lf 16845889723) (lf 15101272279) (lf 2089087)) (node (lf 12953329809) (lf 35738289045536) (lf 140202699612375) (lf 3326271)) (node (lf 101716168319113) (lf 15637995657) (lf 1071983720075411622) (lf 14362001443))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 12550840499) (lf 1728595) (lf 2056371)) (node (lf 1237139) (lf 8389140541) (lf 14698569883) (lf 3187075)) (node (lf 55528894275589) (lf 680003) (lf 123709890961617) (lf 3293515)) (node (lf 1532077) (lf 12175328519692063703106) (lf 893035) (lf 126455112319016))) (node (node (lf 11342520453) (lf 9002857885867424759972) (lf 5704925252) (lf 7986798679)) (node (lf 12550627475) (lf 1564735) (lf 6241820749) (lf 3162391)) (node (lf 1026919682631049348) (lf 14295801989) (lf 59930430971973) (lf 3162479)) (node (lf 11611185293) (lf 7315497029) (lf 15906676909) (lf 139650057355316)))) (node (node (node (node (lf 1597575) (lf 15435874371) (lf 1597575) (lf 1597575)) (lf 1450033) (lf 14027448519) (lf 9372022478413690945710)) (node (lf 6493974569610265067656) (lf 105565532881064) (lf 531476438915366934) (lf 68727664771132)) (node (lf 999903581216882830) (lf 1564847) (lf 12913153249393756520526) (lf 3326251)) (node (lf 57727649128485) (lf 118211393151111) (lf 4353927054535982596166) (lf 125353990062096))) (node (node (node (lf 13221798021) (lf 139652204838996) (lf 13221798021) (lf 13221798021)) (lf 12953460909) (lf 14027448465) (lf 1007699)) (node (lf 14161240211) (lf 1548349) (lf 6376104027) (lf 572024230805094494)) (node (lf 123158188531856) (lf 106115557171377) (lf 14967038159) (lf 3227973)) (node (lf 8560118005452542083208) (lf 1044953874766020804) (lf 7047274537) (lf 876579))) (node (node (node (lf 13356032135) (lf 15772450916) (lf 13356032135) (lf 13356032135)) (lf 1482805) (lf 6107619411) (lf 1126034062429536434)) (node (lf 14429642887) (lf 8389107757) (lf 68725987057755) (lf 3260675)) (node (lf 99517413531813) (lf 1728707) (lf 1013431976714764448) (lf 3244369)) (node (lf 1417261) (lf 1695939) (lf 1941739) (lf 139649252048936))) (node (node (lf 95117487743109) (lf 9002857885867424645268) (lf 121510330785941) (lf 8389615675)) (node (lf 6241624091) (lf 11732696719620923932718) (lf 139103322218715) (lf 3293467)) (node (lf 10846892702916925472774) (lf 125908377182341) (lf 486445941139456036) (lf 3309935)) (node (lf 1433647) (lf 15906513101) (lf 139104127590605) (lf 117660629778496))))) (node (node (node (node (node (lf 548869) (lf 15772155968) (lf 548869) (lf 548869)) (lf 7449468967) (lf 8707854109071898083468) (lf 69826438291503)) (node (lf 112161729912964) (lf 12013854871) (lf 9003002018649834406084) (lf 16980599003)) (node (lf 50581561671692) (lf 12953575611) (lf 139103053717709) (lf 3309861)) (node (lf 15503532199) (lf 56630687883271) (lf 130307497435301) (lf 3277179))) (node (node (node (lf 2483101701) (lf 16912449603) (lf 2483101701) (lf 2483101701)) (lf 35737416572945) (lf 16040845519) (lf 15906513073)) (node (lf 1204243) (lf 4228341811) (lf 999917878962176198) (lf 139104127525053)) (node (lf 4362346513) (lf 35738356260913) (lf 15101321435) (lf 3326257)) (node (lf 468400752277356552) (lf 15637995717) (lf 4353927053985891008550) (lf 139647641436176))) (node (node (node (lf 2617434119) (lf 15772336214) (lf 2617434119) (lf 2617434119)) (lf 7084346957107568115856) (lf 1712333) (lf 549504032302579762)) (node (lf 116558232961156) (lf 68723570860085) (lf 4501428942933745877018) (lf 4686022498755334094910)) (node (lf 1351717) (lf 869299194305118368) (lf 53332690051153) (lf 3227975)) (node (lf 876589) (lf 1044953874766004360) (lf 1908967) (lf 105564391079976))) (node (node (node (lf 1140924421) (lf 138553901154406) (lf 1140924421) (lf 1140924421)) (lf 4026966052) (lf 14698602707) (lf 16443547829)) (node (lf 2147663880) (lf 139101174472885) (lf 53332555767885) (lf 3326217)) (node (lf 125905424130181) (lf 55531042021381) (lf 6913040483) (lf 3318163)) (node (lf 3020201997) (lf 1053962173398220994) (lf 68726792429645) (lf 117659824472116)))) (node (node (node (node (lf 286739) (lf 14228676692) (lf 286739) (lf 286739)) (lf 16040468655) (lf 7449747535) (lf 16040911055)) (node (lf 13892722831) (lf 101167016493206) (lf 9003002017000365523092) (lf 16846119099)) (node (lf 14966595735) (lf 17114341567) (lf 53332690034775) (lf 3260711)) (node (lf 15503515783) (lf 14430101703) (lf 9003056068993060733092) (lf 98965710602256))) (node (node (node (lf 10000343173) (lf 117661971955796) (lf 10000343173) (lf 10000343173)) (lf 11879702697) (lf 1712209) (lf 130857723101360)) (node (lf 369322658980085779) (lf 12685107355) (lf 999917328870719638) (lf 1139548160517701820)) (node (lf 6509830161) (lf 292768064666468384) (lf 140202833862863) (lf 3309875)) (node (lf 101716168335497) (lf 14027382921) (lf 1071984270166999206) (lf 548899))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 3959840787) (lf 15101206673) (lf 2007219)) (node (lf 5838659603) (lf 68723839311925) (lf 14967070931) (lf 140203706269886)) (node (lf 55528894308389) (lf 1597507) (lf 53332622835744) (lf 3195211)) (node (lf 876603) (lf 876623) (lf 15638241449) (lf 117659019165736))) (node (node (node (lf 9731907719) (lf 17046683755) (lf 9731907719) (lf 9731907719)) (lf 103915996881045) (lf 1744981) (lf 974935)) (node (lf 262152) (lf 1135012671898730676) (lf 6510321741) (lf 3293453)) (node (lf 810742502202318980) (lf 15369609413) (lf 1876069) (lf 3195245)) (node (lf 12685025453) (lf 7315529805) (lf 13429788191944845393964) (lf 12080472116)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (lf 12819226767) (lf 7449862223) (lf 16040714415)) (node (lf 1187857) (lf 12416622761) (lf 52232641372183) (lf 68726792364093)) (node (lf 999887088542466190) (lf 1564859) (lf 69825498701903) (lf 3244331)) (node (lf 22542605918217) (lf 14430036103) (lf 61029942616135) (lf 116557896908816))) (node (node (node (lf 11074117765) (lf 14227955796) (lf 11074117765) (lf 11074117765)) (lf 106114751766697) (lf 1513262256791060496) (lf 974931)) (node (lf 14161191059) (lf 12550824091) (lf 15101272277) (lf 69827243663455)) (node (lf 15100813457) (lf 35738154827808) (lf 14967070935) (lf 3350935)) (node (lf 6789194545579406164104) (lf 14027366537) (lf 1908841) (lf 15033172003))) (node (node (node (lf 13355835527) (lf 139653010145376) (lf 13355835527) (lf 13355835527)) (lf 12148170899) (lf 5839167571) (lf 1859795)) (node (lf 14429642899) (lf 4094074925) (lf 9224371956933029675162) (lf 3195139)) (node (lf 88253503491431971867082756) (lf 811075) (lf 123709890961569) (lf 3342667)) (node (lf 1925293) (lf 1695949) (lf 909419) (lf 11275165736))) (node (node (lf 11342585993) (lf 9002857885867424759956) (lf 6174711876) (lf 2056315)) (node (lf 14698373275) (lf 69823350956091) (lf 8389369941) (lf 3277079)) (node (lf 1368103) (lf 15369543813) (lf 57731139018789) (lf 3211631)) (node (lf 15906218149) (lf 5167947789) (lf 16980484301) (lf 12885450816)))) (node (node (node (node (lf 1597587) (lf 15436636262) (lf 1597587) (lf 1597587)) (lf 35737416622121) (lf 14966989007) (lf 16040960209)) (node (lf 7674638247921714299016) (lf 1531963) (lf 531472590289027094) (lf 68726725247036)) (node (lf 1318945) (lf 17114325167) (lf 12913288357932669026382) (lf 3178801)) (node (lf 57727649128457) (lf 127008023044231) (lf 4353927054535982596134) (lf 126453501706256))) (node (node (node (lf 1105927) (lf 123159664394326) (lf 1105927) (lf 1105927)) (lf 11879686289) (lf 15101206735) (lf 1007667)) (node (lf 7748434236364146507923) (lf 35738222026805) (lf 6241869907) (lf 572024230805094462)) (node (lf 303139) (lf 106115557171361) (lf 17114587351) (lf 3293509)) (node (lf 8560118009301034123400) (lf 972891882010476680) (lf 7047258153) (lf 1925155))) (node (node (node (lf 7305658333200028598407) (lf 138553766936676) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 33538661834789) (lf 5839151123) (lf 16980549861)) (node (lf 1761431) (lf 106115557187765) (lf 6510321755) (lf 3293443)) (node (lf 95119098552453) (lf 1859779) (lf 1013431976714698912) (lf 3260753)) (node (lf 3288703013) (lf 1794255) (lf 1958123) (lf 105565196386356))) (node (node (lf 112709673787525) (lf 12416606375) (lf 121510599237829) (lf 8523833435)) (node (lf 6241624097) (lf 1432213955031851066) (lf 139103053766869) (lf 3178789)) (node (lf 10847144907794593103878) (lf 8412670172895966150788) (lf 468429893160960036) (lf 3342703)) (node (lf 3288719399) (lf 14832738501) (lf 139104127590573) (lf 123158187999296))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x9f2341c5db0d05 0xa32139c2730c9e 0x19e4360487584a6 0x21e622b849c90ef) (w 0x21ee34c863d08e1 0xc26184831303b5 0x21f631b863d0d81 0x126e25086370935)) (q (w 0x128635986490d5d 0x164a31bc53b094d 0x16ba2c6c58d0c96 0x194c36445938cb2) (w 0x14c429383e68d5f 0x18e4322849c8d67 0x1244326848890ff 0x1aa4329848a8913))) (q (q (w 0x1a1435444918cc2 0x115c23948818cc2 0x221633c869c9107 0x221e294838f0959) (w 0x222606183750919 0x1914445c2cd04c5 0x1c3e3bd870e911b 0x223e3f985f10fd5)) (q (w 0x224641d85f11065 0x224e42a81391011 0xc1e183831103b5 0x1ab2188c5670b39) (w 0x115c24c48958d0a 0x22662f88880912f 0x1fec404880b1002 0x1f6c44c87d29137)))) (q (q (q (w 0x1d3a44cc7cd0fba 0x198c44a489d8f0a 0x1572450c2e7113f 0x76a451c1390a66) (w 0xc8414848a58646 0xa32454c187114f 0x174440048ab8642 0x17c42c448ad8f8e)) (q (w 0x22c6455880a915f 0x1af2459c3950955 0x14b425448b58cf2 0x22e631e86bc916f) (w 0x13ac23b48bb8932 0x22fe1b68486917b 0x1aaa460c6790d7d 0xe5c25648c38d0a))) (q (q (w 0x225e3378896918b 0x1afa463c5b91099 0x8dc0ed48c98cd6 0x2336120834c9197) (w 0xc0a467c2f50669 0x234631f824b0d7a 0x2242469c5f10941 0x235635684a10cc2)) (q (w 0x235e33186610fc9 0x1b02012c0250205 0x1d9c3aa48d98cd6 0x236e0e883d50e36) (w 0x177c46ec61503b5 0x238617082e911bf 0x9da471c185051d 0x22ea472c0c104ae))))) (q (q (q (q (w 0xd1220ac4150832 0xe5c01044198482 0x239e30a862a9177 0x1ab2474c2f50519) (w 0x1ab2475c66305ce 0x41408184d9057a 0x744371871c91db 0xc340c282908e3b)) (q (w 0x23c622b847491df 0x76a479c6430afd 0x7b40ed48f58d12 0x23e61cb84aa91ef) (w 0x16ca47dc25b0041 0x60414848fd830e 0x240618c81da91ff 0x22ea481c30d0519))) (q (q (w 0x159c2bf48bb86b6 0x241e2f284a0920b 0x18a2484c67f0d81 0x1a1c26b490b8be2) (w 0x243e2828558921b 0x742488c64508e9 0x109430e471b8e36 0xe6447d828e9227)) (q (w 0x193c35448fb830e 0x245e120834a922b 0x24662fc82390c65 0x6fa48dc87d0939) (w 0x247e2e9891d8482 0xf1a490c14f04cd 0x1a72491c42f00c2 0x89c3cb492589b2)))) (q (q (q (w 0x150e2698542924f 0x1972494c3730b1d 0x1914131492b8d1e 0xf5444e8776925b) (w 0x24c634286c8925f 0x1c5c499c7810db1 0xbac0ed49358026 0x24cc3a8493785c6)) (q (w 0x1b42499c3d50026 0xb5434e49398caa 0x24f63c087509277 0x126249fc2bd0d35) (w 0x16224a0c6730a2a 0x1b8c37049438bfa 0x1b8e12b80be8dc3 0x251623886410af5))) (q (q (w 0x9dc18b81f303b5 0x251e129887504f2 0x16224a4c2590cb9 0x6824a5c47106c2) (w 0x9640ed494d829e 0x115c3398498929f 0x254e33c869892a3 0x19724aac64108e9)) (q (w 0x13ac23949578d0e 0x10742fd83e692b3 0x256e1ad86310c56 0x257631881f10c51) (w 0x76a4afc6290c02 0x10bc2a849618d1a 0x25962f2869892c7 0x1b6636d86d90025)))))) (q (q (q (q (q (w 0x1b6e108820b0689 0x259e132864508e5 0x3b24b4c2bd0d39 0x119c495496b80d6) (w 0x25be167869c92db 0x3a24b8c71d0efd 0xfd434c4973819a 0x6344a7828c92eb)) (q (w 0x25e6129827492ef 0x9644bdc2b50cb9 0x25f60c681db12ee 0x1afa4bfc18303b5) (w 0x24d40e8498185ea 0x260e31f8262926b 0x7424b7c96f059e 0x18f434c47178e2e))) (q (q (w 0x18ec2bd498588e6 0x262608f80ee930f 0x76a3a8c75107a9 0x18f434e498b85be) (w 0x3ba4c7c471131b 0x2444132499180c2 0x26560f982769327 0x1b024cbc5ff0b15)) (q (w 0x1b4c00949998c7e 0x13ac2a646d38daa 0x266e092854c8dab 0x126a4a8c51512a1) (w 0x178c4b0499d819a 0x1a2c29c86d092c3 0x2686286854c933f 0xaea4d1c36108e1)))) (q (q (q (w 0x1a1436549a584b2 0x182417b8970934f 0x25c635e86c10412 0x163a4d4c7830dfd) (w 0xc8436849ab86fa 0x26be31f869c935b 0x92414649b184c6 0x1f3c28a87dc9367)) (q (w 0x119412d865c936b 0x26e618d86d0936f 0x153a4ddc1870f8d 0x13ac44149bd823e) (w 0x270623084a8937f 0xade15c82b70cb9 0xae61ea889d0ec9 0x1a344dc45218a42))) (q (q (w 0x26e6066849e913b 0x262a4e1c227066d 0x271613b898b85ca 0xbca4e3c1f305e1) (w 0x1e6a177c2ef03aa 0x47c2af42f380d6 0x14b42ad49c989b2 0x2736230848c9397)) (q (w 0xb544e7c123066d 0x274e321857c93a3 0x13dc44149d584ca 0x18c41fe862a93af) (w 0xd1c118898a87fb 0x7b413a49d98696 0x276e0f886ab0caa 0x11ca4eec08d0145))))) (q (q (q (q (w 0x11341df49df89ee 0x14a425349e1896a 0x273625889cc93c7 0x7440ad89a90e25) (w 0x119c29184a69353 0x279e23484aa93cb 0x16a431949e981b2 0x14ac36645a98c5e)) (q (w 0x21b44c549eb861e 0x14cc36649ed85ce 0x27c62b3859e93df 0x1d6c39dc7850e75) (w 0x19e427b869c93e7 0x22c606688b093eb 0x75412a817104e9 0x181430388da93ef))) (q (q (w 0x27ee2b585ae93f3 0x158a4fec2330695 0x280628289ff888a 0x1ace3f187f10d65) (w 0xd1c1a6823d060d 0x281629685609407 0x281e21f85290ac1 0x282630183810b69)) (q (w 0x282e0bb80cd051d 0x271a506c4d90911 0x271e13c82770556 0xd1c1a6823b060d) (w 0x2846046821a941f 0xc244c5823b0699 0x276609d89d90626 0x1672509c18d0515)))) (q (q (q (w 0x180c35e4a158c06 0x286626c8884942f 0xa2a50dc66b10ed 0x12c44e04a1d861e) (w 0xbc0188272943f 0x288e2f886aa9443 0x95447bc20d11ed 0x9f61a6827704fa)) (q (w 0x18c2512c66f10f1 0x4a513c5cd089a 0x14ac25646e18dc2 0x15ac2e085b09453) (w 0x28b6119898a9457 0x262a517c18f051d 0x28c61a6834b0616 0xa2c30a860d0321))) (q (q (w 0xc7c4804a338d96 0x199c0b682789203 0x28de10a828a946b 0x28e6342831f0d96) (w 0x94c43a8211051d 0x28f634481db1477 0x220a51fc3810931 0x265413c4a4189b2)) (q (w 0x290e29584a8932b 0x291627b82d51109 0x21d2523c2f50515 0x159c2d14a499202) (w 0x251e51d89469497 0x10b2526c30f10e9 0x28e449b4a4f811e 0x25843654a5184a6))))))) (q (q (q (q (q (q (w 0x29561b9817094a7 0xf1252bc279091a 0xd2a52cc44d0b8e 0x162252dc139060e) (w 0x76a52ec5f306de 0x1b2a52fc2e905c2 0x15ac2d64a618caa 0x2996186829094c7)) (q (w 0x258252cc39914b1 0x299e36786cd0c2a 0x1cf2534c2d510cd 0x24f61b583d5127a) (w 0x183444e88a514cd 0x28c45168a02914b 0xb9411e834c945b 0x29ae32885909463))) (q (q (w 0xc6c3664a6d8d52 0x1aaa537c96103b6 0x9dc13e86550bba 0x5c213ec2e7068e) (w 0x1872538c03703ea 0xd6c1d0461d8bbe 0x15b61af856c8743 0xdfa236c35d08d9)) (q (w 0x12d4443437f86b2 0x18062ee8600910f 0x2932489c5df1225 0x17542f74a4d852a) (w 0x17b62ea85ec8bdf 0x5fa0bec14102f9 0x50c128417f8282 0xdae1a8836a84a3)))) (q (q (q (w 0xe321c4c3530711 0xd4c1c5438d86a6 0x55e09f81568717 0xda2305c5d70c15) (w 0x175c304436986a2 0x15a62ec85688c13 0x56a0acc13f02b1 0x36c477415b827e)) (q (w 0x24a6332892891df 0x26aa4cbc65f132d 0x197c53649ab8cca 0x276e17589da94db) (w 0x256a46ac69111a9 0xd6c47d41d783ae 0x105628d841491f7 0x27e24adc6750b49))) (q (q (w 0x1b7c00949f98bae 0x1b5e36b80128dbf 0x742009c6dd0025 0x1c540e846dd8e26) (w 0x74638c81d08e27 0x94238ac72b04a1 0x1ca412847198e5a 0x94639782508e53)) (q (w 0xf52395c74d07a9 0x1d4c1ea472d8e9e 0x1d363aa83d48e5f 0x15a21eac75707a9) (w 0x1e1c34145698ed6 0x1a0e3c486828e9f 0x1d0a37ac7830de9 0x1e0c3ba47438f06))))) (q (q (q (q (w 0x1b763c186dc8ea7 0x1baa395c7830e55 0x1e1438046eb8f0a 0x1d563c2876e8e03) (w 0x1c4a36bc7850dad 0x1e1439447138f0a 0x1cb63c2872c8e53 0x1c32381c7810e05)) (q (w 0x1e0439e470d8f02 0x1d1e3c087468e7b 0x1c1238ac7810e29 0x1dec3af47058ef6) (w 0x4e3bd80128eaf 0x1cba0e8c77b03a1 0x1d9c377472f8ef6 0x1bce3b386f28ddf))) (q (q (w 0x1cfa37ec7670df9 0x1d9c3a4473f8ece 0x1d7e3b387608e93 0x1d3236fc7670dbd) (w 0x1cdc39a474d8ece 0x1c2639b87088e6b 0x1b9a388c7370e21 0x1cdc37846e78e6e)) (q (w 0x1c9e39b87268de3 0x821eec3dd0041 0xd64010435d86ba 0x1cde3d8802086b3) (w 0x823b0c8250041 0xd6c010434f869e 0xd7e1af802086b7 0x821ecc3d90041)))) (q (q (q (w 0x1f2c01043e387c6 0x1dae40d80208ecf 0x823b7c80f0041 0x20a401047758ff2) (w 0x1e0641680208ef7 0x823c1c8130041 0x205c0104785903e 0x1e263f180208f0f)) (q (w 0xf9a010c7950041 0x641f3401f803e 0x7600e83e68033 0x15a21f3c29911dd) (w 0x198c4ed4569828a 0x1ec64bb82908f2b 0x234220ac6730829 0x190c13247cb8c72))) (q (q (w 0x1fe60a789d48fc7 0x203e00e801906b9 0x204e23286af0c26 0x205e0a788f304c1) (w 0x17dc409852f101d 0x124423284630bba 0x124633085030916 0x1224232837506b9)) (q (w 0x203e33085030916 0x204e126824b1269 0x206e1338263029a 0x11342e68373078d) (w 0x11341bb83c6903f 0xb3419b48258b9a 0x20b60c385b09053 0x23462f9844b0c51)))))) (q (q (q (q (q (w 0x9da477c1f90d59 0x1954346899505e2 0x25de480828c91e7 0x275622685d30789) (w 0x17540f183f511b5 0x9e24edc57d0afe 0x198c1298a7382c6 0x23ce32488f294eb)) (q (w 0x14bc53bc43f0ab1 0x29ee0a7826094f3 0x8c453ec30b0695 0x1ab253fca0f14be) (w 0x180c35f4a818c9e 0x2a0e32886770b6a 0x12aa542c4b30919 0xaf419b4a87819a))) (q (q (w 0x2a2e01c82749513 0x76c4fbc9f704aa 0xd341a38795041a 0x1ce41b4434d84fa) (w 0x116c22c8932951b 0x2a460a3857e951f 0x98a549c065151d 0x7c447a49119222)) (q (w 0x24d247ac4a10d5a 0x1b3249ac17902f6 0x198c1a64a958d0a 0x7dc0b8434d85ce) (w 0x195413a82770072 0x68254bc4a10d5a 0x25e4145814702ee 0x27dc13b4a9984a6)))) (q (q (q (w 0x8c40ed49f784aa 0x144448442318476 0x131e33f84c68477 0x1bde00986f701a5) (w 0x24260a0813f0341 0x11d254dc0d7017d 0x4d43ce4a9d86a2 0x11cc0348a92953f)) (q (w 0x1542549c4eb01de 0xa5454c4aa189d6 0x37c4814a99861a 0x2a9612982951547) (w 0x25ca553c5710c8d 0x14442a64aa9823e 0x3a2556c4db1557 0x2a52505c1a11416))) (q (q (w 0x72c1804aaf8a7e 0x15cc32342ff85fe 0x2ac614a89788603 0x1ab2559c66d0b39) (w 0xc5454a4ab58d12 0x2aaa55cc53f156f 0x3041ac4aab89be 0x5441b44abb872e)) (q (w 0x282a55ec57b0afa 0x94c14a8979028e 0x2afe31d8abc9417 0x1dd2560c2d1066d) (w 0x37c2544ac38186 0x304061834e958b 0x2b2620186ac958f 0x1dd2565c507117d))))) (q (q (q (q (w 0x2b3600c801d003e 0x21c400c801d0f01 0x2b4626c8472959f 0xd0a569c3150691) (w 0xa541464ad5852a 0x2b66552880095af 0x1ee256ac30d15a9 0x2b6e09f81450afa)) (q (w 0x2b7623084b30951 0x14fc56e4adf81be 0x2a1c0764ae181be 0x2b8e0708780950f) (w 0x1542462c0dd1189 0x1a6c4354ae589d2 0xd2a573c5d50bb6 0x176c34c4ae9861a))) (q (q (w 0x2bb6259848a95d7 0x221434e867b0a41 0x23e606e88f895df 0x69c2c1806906d1) (w 0x2bce33e869c95e3 0x19a44444af58592 0x80410186be9113 0xd541a8847095ef)) (q (w 0x80410186c495f3 0x1cac22c847295f7 0xfbc20685ef0eda 0x175457c85510a9a) (w 0x2a5257ec1e3024a 0x2bfe46185f90612 0x276c580c19b01dd 0x1cb40e781cd0bb2)))) (q (q (q (w 0x1ac0774b038eb6 0x2c0e5818435160b 0x68a583c25304f5 0x2c2603280ed008e) (w 0x2c0a585c3d31525 0x10345858b0395f2 0x2be409285510a9a 0x2bf44a2836315b6)) (q (w 0x17bc3aa872095fb 0x2c2e0f183ef0456 0x2c36395876d0bdd 0x2c3e2ea81e307de) (w 0x78c586c5d51619 0x159c30486bc9623 0x7140ef89db0c76 0x1cb439087770456))) (q (q (w 0x1c7e36e871e9627 0x1cac3ac4b158456 0xd5c55e4b17886a 0x10d43ad873b0e5a) (w 0x2c6e1ca84a69633 0x9da58ec1e30bdd 0x2af258fc253052a 0x1d5458e8b190bb2)) (q (w 0x2af621a875b0e76 0x160a508c31d1421 0xfac1f78b199602 0x33456e4b21957a) (w 0x89c07687fb1647 0x14342888b2100d6 0xc8454a4b21881a 0x37c56e883d164b)))))))) (q (q (q (q (q (q (q (w 0x2a94590850d164f 0x4942a6855115fa 0x2ca62ec857c9643 0xa9c595c7150e2d) (w 0x177c10a8936965b 0x2cc630486be965f 0x2b7e41d850d15bd 0xc3c1a282e514cd)) (q (w 0x3643bd4b33852a 0x2b744448b3581c2 0x2b7a59bc4610966 0x2bf4092854d1642) (w 0x8ac39383d495bf 0x2bdc0f085d50bce 0x221428885170d32 0x191a57ec66b0cf2))) (q (q (w 0x20841ab8b150546 0x2bdc0f083550f5e 0x19ac33c888515fa 0x2bae2ea8aea95fb) (w 0x14442a8840d162e 0x2c8633c86990bce 0xd5c38b87150c8d 0xb0c1aa87af0022)) (q (w 0x2bdc5758afd1642 0x22140f0866b0cf2 0x1a7a57ec25d160a 0x2ce62f48b2183c2) (w 0x15442068aeb1525 0xd8c4a24b3b95f2 0x2cee59d8b3d8bce 0x1c9459fc75f0869)))) (q (q (q (w 0x2ce459d81c90456 0x2cee59e8551081a 0xb0c59fcb3f0e35 0x2be42068aeb15de) (w 0x2bce1618af295df 0x18b2577caef0aa1 0x1eec5a0c60d0b8e 0x1d4c1c4860b0b42)) (q (w 0x179421a87590e86 0x2c0a287c315b6 0x2cec10f8aef0282 0x10342178b39043a) (w 0x16865828b3d0aa2 0x2ce45758af51629 0x1bac03d81048ea7 0x1bae03484350eb6))) (q (q (w 0x1d6636c875d0869 0x148426286eb01dd 0x2b4a577c40d15d6 0x20ac4c58b3b826a) (w 0x2bbc41187f70f26 0x261c34c4aef8aa2 0x2bba4c3c5e707d6 0x2ce410e875303fa)) (q (w 0x1d4e0928551130e 0x8ac1b4873f0e49 0x4fc0a281c90afe 0x261c59c8753000a) (w 0x2cfa392c1250aa2 0x15444c3840d15d6 0x27cc21a475395e6 0x4fc0a2857f06d2))))) (q (q (q (q (w 0x1c9410f8753000a 0x15444c3840d1672 0x2bf42d08b05024a 0x202a392cadf024a) (w 0x1c944cd49f38a7e 0x2b7e02485a28e4b 0x2bbe10181ff13e1 0x15f259cc06901dd)) (q (w 0xd8c5474b3f8ace 0x2d0e57c847308ee 0x2bfe33182e715fd 0x10445a2c4170b39) (w 0x198c1738b1e968f 0x2d2601c8170963f 0x1b3256fc04715bd 0x202c34283210a7e))) (q (q (w 0x1b643914b4b9012 0x2d361f583688e47 0x2b6a5a7c53f10e5 0x18c25a8c1c91616) (w 0x159c2bd4b538c1a 0x198c173897896ab 0xc3c1a24b57852a 0x7141fc8b0c96b3)) (q (w 0x160a5adc9db0afa 0x1afa5aec3f307f2 0x8ac30481c505f6 0x1ccc393877d15ee) (w 0x1cbc1ea874d0c76 0x2c4459f857d0bb2 0x15243358b0116ba 0x15245828517097a)))) (q (q (q (w 0x2d7e06f82928e5f 0x1ddc26d873b1699 0x1af420786091626 0x160c31d85d91672) (w 0x2d445808b3f0afa 0xfb43358afb1616 0x11845764b138a9e 0x4945828b1295db)) (q (w 0xc1a397c7250e5e 0x1bd40694b138bf2 0xb9c4834b518eda 0xd5c41387f70af6) (w 0x1c9426c872f06a2 0x2d861fc8b108e5f 0x2cc25b1c1311601 0x236c39682f70eee))) (q (q (w 0x15f459f863b0bb2 0x2d8c598c66b16ba 0x12f428b8b6115b6 0x1cbc111821f0e4a) (w 0x2d9e38e877296cb 0x1af25b4c5d5163a 0x1af25b5c5db0bae 0xbdc11d4b6d8c76)) (q (w 0x25c25b0cb6916c2 0x2d842be8b3f0c76 0x15f25b0c66b16d6 0x1af417b863b16d2) (w 0x19ac5b0840f0d8a 0x34c0744b6187da 0x2b6c58e876d0dea 0x2d8c5848b61001e)))))) (q (q (q (q (q (w 0x1c945b2854f07da 0x1cbc111821f0262 0x20ec3348aec801f 0x2c065808b3096cb) (w 0x2cc617b868111b1 0x2d862a78b6316c1 0x66c58e8b5101d9 0xd5c1e4857f0af6)) (q (w 0x3c006801106a2 0x1482007c72f0262 0xe3420d4521897a 0x1cbe5528b4a871b) (w 0x20ea5a8c3f90af5 0x3c3974b6f8cd2 0x2dc6228862c8e5f 0x219c5b9c60d0b8e))) (q (q (w 0x16b25bac8730f4a 0x18342e38b77872a 0x19b42b38ade96f3 0x2df6230848e96f7) (w 0x2d6a5b1cb630e5d 0x2d7425e85210bb2 0x176426d872c8a43 0x2c742c1857d169a)) (q (w 0x10d43ad873b0eaa 0x2cfc0bf473b96ba 0x148439d854e8eab 0x1cee22883c08a43) (w 0x1e9c3adc5c7072a 0xb040814b4d90d2 0x2da43b986f100f6 0x13ac5934b5b963a)))) (q (q (q (w 0x16b42b2857c96ff 0x18342e383950bca 0x2dfc439886716ea 0x19b45254b75843a) (w 0x14342088b751497 0xd8429f8b4c96ff 0x2d745ba8b5b0b06 0x102c52586f70152)) (q (w 0x6642908b7f0a9e 0x2c2411180ef00c2 0x4c4113821f01d2 0x3c3928b631672) (w 0x1aa2290c72f0262 0x160e33186850bca 0x1cbe3e087c315b6 0x209c41585830af5))) (q (q (w 0x1cbc290835106ae 0x3e39284d9001e 0x145c2a7840f0d79 0x160e2ea8b288a43) (w 0x2b5a397c2f70665 0xf41ac4ad784a6 0x1c94278800e9653 0x1c96060876a801f)) (q (w 0x12ac444848b072e 0x3a406684610966 0x2d6e33184d9169b 0x20ca5b1c06501dd) (w 0x49442f8b5b09d6 0x22225adc00f09e2 0x38406c876b0966 0x20cc56e8b7588c2))))) (q (q (q (q (w 0x2e06056847296ff 0x1ee45c08b630ded 0x3a40988b391032 0x15342868b7f0262) (w 0x1daa56ccad90262 0x2dfe00c801f003a 0x3e0078b5b15b1 0x1d5256cc1e31641)) (q (w 0x52c0f581a11612 0x1cc439987130e1e 0x2afc29047559212 0x137c277874d0bde) (w 0x1b7438d87390eda 0x1d54181866b1212 0x1d5619a83370542 0x2bc40bf87110e81))) (q (q (w 0x6845ae8b09167e 0xcdc3aa814b03d6 0x54403481a68eab 0xd842598486957f) (w 0x20dc2bd866308c2 0x2bc62ea85d910d6 0x2c265a78b371075 0x22ca476c68511d9)) (q (w 0x21a4590c4610966 0x2c2433188ed107a 0x2c2633689f091db 0x2c2407e897311d9) (w 0x82417c82050202 0x17ba07ec337066a 0xf242bd82d116ce 0x3f43aa835106ae)))) (q (q (q (w 0x242426c84f115e2 0x13ac19b83350542 0x198c5b740fd801e 0x121c55d84aa8203) (w 0x118425988890916 0x40456b88ed8ff6 0x1fec1ba8b7c9577 0x38406c8b1f0eea)) (q (w 0x1fea578c10116ca 0x30c3bd4ac39586 0x2aee4b98aba966f 0x38406c8ac315e1) (w 0x13c426c810111da 0xc2c4f68a0a91db 0x136447681011576 0x3f607e800f09e2))) (q (q (w 0x3f2476c60d0b65 0xbd436040fd89d6 0x3f609280fc9577 0x15342868b2301d1) (w 0x33428684ac9587 0x2c8e074854d15e3 0x41438e83f107a9 0x2c9c05482f90a22)) (q (w 0x10345b180e90dee 0x2afc2a8854d0a1a 0xb0416a883b066a 0x20dc3fd833705a2) (w 0x2b0e56187b3101a 0x2b0a566c8071599 0xcda561c0fd001e 0xb9c5054b2785aa))))))) (q (q (q (q (q (q (w 0x2b0e5528ac29417 0x25161f583ef1289 0x116c032806b0eb1 0x10344a2847301de) (w 0x2ce457c85510a9a 0x3f400787599212 0x1e9a07ec1251586 0x1bc43b14ac3848a)) (q (w 0xfc61f8807b086a 0x1d5c00983c90869 0x2a426280f30df6 0xb4407483f1020a) (w 0xa84077806500d6 0x2afc4848337066a 0x4162a8854d081a 0x24c21e4c6810d7d))) (q (q (w 0x17e446143f18c26 0x1232262c66305d6 0x180c4c046f186b2 0x1d5e3348b4c8df7) (w 0x217c3b1c131164d 0x4c419b82bd113e 0x2d3e0bb8292969b 0x217a5adc01f06b5)) (q (w 0x15342868763152a 0xcd417a8b4d09b2 0x3f4400800f0262 0x6840f289a88ec7) (w 0x3bc149806902ee 0x218417c825301be 0xcd417a82a10ec6 0x9744008131066e)))) (q (q (q (w 0x3f43dc885b001e 0xfac1f7887a8ec7 0x15342068a9310f7 0x1ee442d84e90aa2) (w 0x1d5c41949a99032 0x2a4e450885f1352 0x26a44198b751499 0x26a457f885e9353)) (q (w 0x2a4c26c854d0a1a 0xaf454c49a990ba 0x2a4e33484f1110a 0x2a663a687710bd9) (w 0x221434c887b03d6 0x19e455684e90aa2 0x2bfc549883295ff 0x206442d86790a42))) (q (q (w 0x26a64d488610cd6 0x282a549c77f0c11 0x4944d4885f0cc6 0x3e00780fd0ec6) (w 0x153207ec19f01dd 0x2e0437b419f89d2 0x13ac07780e900ca 0x1ee43ab88331672)) (q (w 0x1d5e00785bf1032 0x118425989a1094d 0x26a622a84728ec7 0x282e06f850d095e) (w 0x13643b188330a9a 0x16f442c83950eae 0x18ca007c00f0b7e 0x3a3abc3491626))))) (q (q (q (q (w 0xbd44d3400f824a 0x24dc15e86150666 0x211c2788849113e 0x185449b47638ffa) (w 0x1d4a57fc89f1262 0x1534113821f0446 0x21243a9cb270b7e 0x1d8c2a6850d15fe)) (q (w 0x1d8e3fe87b5108e 0x1c6a397c2c30e5d 0x236a589c21f0446 0x2c9e19a82d305f2) (w 0x1d343978b13066e 0x19e427684dd0a42 0x16fc5b04b4d8cd6 0x2c025aec223043e))) (q (q (w 0x88c10f85bf1622 0x2d345ae84bd0a2e 0xcd417c87549603 0x1ed45a684ef1602) (w 0x16fc3fe88451022 0xbe419a475588de 0x261c57e8b269603 0x20443da888515e6)) (q (w 0x14442a8840d108a 0x3c42085bf0a9a 0x18440c685ae964f 0x2af41f58b18969b) (w 0x41455ec227161e 0x15442068511164e 0x1d8c42587550a9a 0x16fc3fe881108de)))) (q (q (q (w 0x21223aac00f1082 0x153428685a115fe 0x211c35a84eb0eb2 0x1d5441788410b7e) (w 0x103458b45a1801e 0x15342a88945044e 0x212c55684eb0eb2 0x20443aa882f0b42)) (q (w 0x21042df87fd108a 0x1ed43a945a1801e 0x240454a47538ffa 0x1d4c42484c5108e) (w 0x168426c854d0a1a 0x2af23a9c00f1082 0x14442a8840d1022 0x16fc3fe84d90a9a))) (q (q (w 0x1ff426c810508de 0x251458141058b7e 0x1444082882f0eb2 0x10343a9884b164e) (w 0x168426c854d0aa2 0x21042df87b50ffa 0x13c44244105801e 0x299a2d0c4d91142)) (q (w 0x1d4e1878b33047a 0x16843aac54d0a1a 0x6400e87828b43 0x1baa3acc847003e) (w 0x3bc07480a900d6 0x20443da8b630db2 0x261c2f48751157e 0x154434c851115fa)))))) (q (q (q (q (q (w 0x19e429084f10a9a 0x212c33588451022 0x21042df81050b42 0xc2c1a245a1801e) (w 0xc341a246eb852a 0x2d2255ec2950ec7 0x2c7c5ab8abd0f2a 0x168442482e7052a)) (q (w 0x4940078193020a 0x1b0c3388608801f 0x1ccc18141058d82 0x2bf632886d08b43) (w 0x95c060899514ad 0x1b3252bc8890cd2 0x2bfe34284c51202 0x412581c1770345))) (q (q (w 0x236c3bb82f70d02 0x18d436141058e5a 0xc2453346c38d8a 0x8cc1848a528d8b) (w 0x179c34c4a53847a 0x91409a8348961f 0x114409a87569633 0x118458d4757848a)) (q (w 0xe541e24b1b8966 0xf7c2854b278b8e 0x2d2634486aa9667 0x15322bac5750d31) (w 0x18442d94b5d881a 0x24dc2fc86aa96c3 0x745944b6583b6 0x2dbe278854c96cf)))) (q (q (q (w 0x2dd636486510b59 0x1d3249dc4f11275 0x1d425bec5170a22 0x16ca5c1c5170a22) (w 0x2b3a5c2c60f0722 0x12ba567c871003e 0x37c4554b878cae 0x2e2e0bb828e9713)) (q (w 0x15425c6c4d90a99 0x8cc0ed4b8f8866 0x1b244384b91847a 0xc225c9c5df0bc6) (w 0xe5c5ad4b95898a 0x3041ad4b5b871e 0x2e662308888972f 0xcda5cdc371078d))) (q (q (w 0x17842b64b9d85a6 0xf1401983bc8adb 0x2e7e1bf83bc8067 0x9da5d0c0c10919) (w 0x11a41ae4a8b9516 0x2e961298b889747 0x22025d3c61312bd 0x1b2a5d4c5f70a0e)) (q (w 0x284a5d5c6150646 0x120c13d4bad863a 0xb944d086c48907 0x2bbc19a49a1868a) (w 0x2ec657c880c975f 0xe225a3cb470a9d 0x1cfc3b84bb38096 0x15425dac5ed06d6))))) (q (q (q (q (w 0x1c7c1144b5d96ba 0x103c205859c8e3f 0xcda5a3cb47176f 0x6041454bb9844a) (w 0xe540c388ec9777 0x58c0e04bbd8ba6 0x2f061b38476977f 0x18ec36886030b3d)) (q (w 0x2f0e336869d0cee 0x17b25e2c2cf0d35 0xb40434bc78eda 0x1b52016c0a10146) (w 0x10e42b040878256 0x108c1d040a18a62 0x9f6331827c9793 0x12225e5c50d0931))) (q (q (w 0x17c43544bcd8a06 0x297c5c88a7c979f 0x294a5e8ca0305c2 0xaf44924a538c1a) (w 0x2f562f2858c97a7 0x230a5ebc5f30c65 0x185452f83450c42 0x16ac0c84bd9934e)) (q (w 0xd1a2d5c05d042a 0x29525edca310612 0x3345124a5586ea 0x2f7e21783c097bb) (w 0x2f86369873906d5 0x21da5f1c56b0b15 0x86451b4be58ce6 0x35406d8766946f)))) (q (q (q (w 0x2fa623084aa97cf 0x28725f5c67510f1 0x2fb60c6861b14c2 0xa425f7c0590321) (w 0x49436a4bf182ee 0x7c60f8834497e7 0x121a20ac4150835 0xdc04e441b88c2)) (q (w 0x2fde55289b497eb 0x2fe625b8373090d 0x12825fdc20b0321 0x11343194bfd8a06) (w 0x29fe09d8a7e97ff 0x30061698ad9066d 0x29da464c6791191 0x11342b04a778a52))) (q (q (w 0x11ca602c4b51807 0x11d2261c4bd0986 0x1972603c35106aa 0x19e43234c098ad6) (w 0x121c01d848a9817 0x303e09280e8981b 0x2be2608c1250aa1 0x4ac2a64af989d2)) (q (w 0x305628a80869827 0x156260bc6150d9d 0x1d3a60cc44d096a 0x114c2af474f83a2) (w 0x30761c885ac9837 0x16fc2bf4c1f8c32 0x308e30686c89843 0x30961aa83531281))))))))) (q (q (q (q (q (q (q (q (w 0xcca613c12b0665 0x14bc3674c2985aa 0xdcc2464c2b8c26 0xd440a78c20985b) (w 0x19946164c2186ae 0x30be6108818985b 0x2042618c1f702dd 0x15043674c33893e)) (q (w 0xcc5cf4c358c26 0x113425a85f7173f 0xb6c1314c3797fe 0x30ee23a880c9873) (w 0x30f625484230955 0x158261fc2270669 0x16c2544c41826e 0xe742564c43894e))) (q (q (w 0x31162f8858a873b 0x1562623c0590955 0xdcc2c44c498a1a 0x2a162308a849897) (w 0x12cc565c6611595 0x13644cd4c4d88c2 0x314632f8bce989f 0xcca629cc071019)) (q (w 0x315e16a8c558246 0x18ca62cc52d1189 0x83c3144c5b8482 0x317e295855898bb) (w 0x2d22630c127066d 0x8343174c638be2 0x319e298855a98cb 0x135a511c65f1445)))) (q (q (q (w 0x1b3a634c5250d16 0xd6a635c41f0842 0xd546054c6d9886 0x194c3544c6f86ae) (w 0x31ce1ca85b298e3 0x982620c5331881 0x10ec3184c75859e 0x31e6210862a98ef)) (q (w 0x1ebc38f4c7b8c66 0x248c2a8471f9042 0xef2491c12501de 0xe3c21d85cd06e6) (w 0x31fe0a3858c98fb 0x18ba640c6170c55 0xdcc20d4c8398d6 0x321623384a88837))) (q (q (w 0x1622643c6570b11 0x193432b858f1862 0x322622683c69863 0xa4a645c2cd0665) (w 0x24043d84c8d8642 0x9241494c8f9046 0x1ae4649c6471923 0x32561ab835505ea)) (q (w 0x2f3e32f8685179d 0x229a64bc1770b45 0x292c41580cd02ee 0xd541a98941093e) (w 0x1f2264cc5b90cde 0x16e42df881d030e 0x140c33084869937 0x327e0c3828e993b))))) (q (q (q (q (w 0x230a650c66f0931 0x136435841f183e2 0x94c33382789947 0x14be29783f0994b) (w 0xd3a0fac1f502dd 0x59c149839904b6 0x323c14e81a9105a 0x170c2c7858903ee)) (q (w 0x7f43a74c8f8ad6 0x76c15282cf0596 0x92412c864704c2 0x20843d783551046) (w 0xa723a7c3d106ae 0x1d3c14682930352 0x163c2c4814703ee 0x169a3a7c25d064a))) (q (q (w 0x1b44149860302ee 0xd5c1a986510cb2 0x168c14e8bf0994f 0x329c3a785b70ba2) (w 0xdcc1908c8f103a 0xc941ab89411056 0x126428680cd04ba 0x20441a98355093e)) (q (w 0x12dc40a474f8cca 0x301c406874f17e3 0x6ec10e88288e9f 0xecc0ed834f02be) (w 0x164c2d8861b0732 0xa4c32c825904b6 0x4c44a0882b0642 0x61c25b85cb102a)))) (q (q (q (w 0x334603880d1046 0x1f241a98355093e 0x92c1314c8f9842 0x1c4c655c2bf1953) (w 0x81c0a9817d0e16 0x16e4525859d0afe 0x20646108c8f103a 0x20843d783530e9e)) (q (w 0x20441ab8351001a 0x1adc4d6882a8e9f 0x1ade301850d0cee 0x2cb419982a31655) (w 0x2cae00888210f5e 0x88c19a8c950605 0x1ca4387873102fa 0x3459581c50e32))) (q (q (w 0x71610381770022 0x205423a84b71019 0x1adc32381c50262 0xd541a9859d0b46) (w 0x716066835706a2 0x11d428a8bf11019 0x1f2414b88ab1056 0x126406681c50b7a)) (q (w 0xd441aa8353093e 0x1d3c3f082531022 0x11342e6890a838b 0x1ade478880c8607) (w 0xd446128815096e 0xd4435b47299022 0x3d415d46b79022 0x9a40ed8961069e)))))) (q (q (q (q (q (w 0x170c494816b02da 0xc8412988230ad6 0x89c5b987929217 0x2c1c15e8337043a) (w 0x15fc2bd81470bca 0x4c448588190b7e 0x19a425b8ac7102a 0x6340c787c90d6e)) (q (w 0xc841468c8d052e 0xd4406687291056 0x1d3c3f0825306ae 0xd4c24f81c5103a) (w 0x9da0e2c81106aa 0x12cc0e246b7852e 0xa5c0b28ca4838b 0xd540e28c3a8e53))) (q (q (w 0x329c40e41c586a2 0x7dc362474f8ad6 0x199441189290b12 0x24e4646479386e6) (w 0x168c2ce81770c06 0x16dc2e1881d1217 0x20ac186874f0f26 0x12644a080cd0a1a)) (q (w 0x12dc4088815093e 0xd5c1aa83530966 0xd5461d81c50fee 0xd442bf474f86a2) (w 0xc2c4e2479386ae 0x247c038828b158e 0x208c2df8c9b0f92 0x24e614a866904a6)))) (q (q (q (w 0xa4406680e11865 0x262c563830b0316 0x1e4c0a3897904f2 0x94c33482951272) (w 0x20641aa882306a6 0x20aa3c9cc07101a 0x250440e80cd1152 0x204440a8c99093e)) (q (w 0x1f2414c84b3096e 0x20343c987e11842 0x1fdc3a78819180e 0x7161aa8353038a) (w 0x20543e4856b001d 0x204425a8bbd16f2 0x2074335882b0cde 0x30ba3a7c1c50cda))) (q (q (w 0x2ef45bc87c90ad6 0x20ac40e874f0fc2 0x19bc335866d1022 0x10041bf41c5838a) (w 0x2e9a1bfc3bd0066 0x1dba3a7c3d7087e 0x20e400e8019003e 0x12a41cf8ba28f27)) (q (w 0x95413a4823895a 0x8b446548a982ca 0x60c11781be9197 0x271622b849e9273) (w 0xf1c21280530741 0x12f41ea4ac7877a 0xf40b74b2b87f2 0x168c103817c96e7))))) (q (q (q (q (w 0x15ac4164ba38b3a 0x293e21e8a4e974f 0x1b8a5f8c4e9131d 0x72617c4650182) (w 0x269a619c439088a 0xaac0ed4c3b9202 0x323e35686a903f2 0x325601c802f036d)) (q (w 0x106a409c81304c5 0x17145d3441b8cca 0x22fe28088be8b8b 0x1ee25d3c40b0715) (w 0x16f42dc87a90e52 0x9dc05887369933 0x32961858bba9937 0x2782653c4550c8d))) (q (q (w 0xe043db806106c2 0x1eec2d1800f0346 0x15fc2e985c70f52 0x115c3da85cd0f72) (w 0x4fc0a181410c8e 0x19e433585b7028a 0x1cac22e838893c3 0x1eec2cf85a30c0a)) (q (w 0xda439c85c70e86 0x1ee456d857f0bce 0x50c0a085cd0c8e 0x51409f800b000a) (w 0x19ac2db87bd0f5e 0x29ca002c9e10cf2 0x238a3a1c6690186 0x12cc5cc47af81c2)))) (q (q (q (w 0x13c409289a08f7b 0x26860958b6e91c7 0x18ba4f0c493001d 0x19b4539c59f0c06) (w 0x114456d87bb0bca 0x89c3c585cd0b8e 0x1eb45b7c909043a 0x50414b82950f52)) (q (w 0x2dba5ccc5b7028a 0x2dbe2db81450282 0x2dbc656c5d30f51 0x32be0c2873696df) (w 0x3a264dca8b1935 0x1efc5168cb1823e 0x1eb452680cd1732 0x1600287c316de))) (q (q (w 0x1eec301866f0b3d 0x171c2628c3b001e 0x5143df81410b9a 0x1ea400287c10b6e) (w 0x2d1c21a4b6f8ba6 0x171c3b887bb0ebe 0x514098854f0bde 0x5040d1806b0386)) (q (w 0x26f20e1c5b7027e 0x7243df8bd11616 0x1eb414a87ad0f82 0x145403583f50386) (w 0x24240d1857f0afa 0x19ac2e687b9001e 0x174c3d48b6f0f86 0x16dc0a2813f0282))))))) (q (q (q (q (q (q (w 0x1ac0d141c3800a 0x29fc3c5813f0282 0x29cc3dd49bd8f7e 0x1ee42be85c70bca) (w 0x51409f81410b9a 0x30ea539c66b0b6e 0x19b42cf84c50c06 0x171c53987bb0f86)) (q (w 0x504484821d089a 0x1f042db81450f7e 0x32b40e187b7000a 0x76c2b6897a800b) (w 0x1efc138815d02ca 0x198c52287c08387 0xaac3e187ad04ea 0xa5c1298319060a))) (q (q (w 0x315c18687ac84e3 0xc6617a86630f82 0x7044bdc1231321 0x9d44c581ef0f5a) (w 0x70c13881db0632 0x1efc06080b70f66 0x61c43a8a3b000a 0x70e14b8253051e)) (q (w 0x76c0f783191515 0xbc3d981c104e2 0x70c39b874302c6 0xa3c51d8875030a) (w 0xa5c00282530f7e 0x58c01781bc8387 0xc6606d873684e3 0xa5c002828904e2)))) (q (q (q (w 0x48c07442718162 0x291412087ac948b 0x1cdc0b1802f0382 0x2c4138828b00b2) (w 0x1412981c3019a 0x8340dc41c3852e 0x29ce18e829084e3 0x115c6054b0b8302)) (q (w 0x19a433187b30f82 0x122a5b7c1450286 0x11543db87b3096e 0x191c26c84f109ee) (w 0x24dc3e08679110a 0xaf40a287bf0286 0xa4406a83189733 0x58c5cc8181063a))) (q (q (w 0x94c5b7827704f2 0xc6633781c3052e 0x29d43d989d70f81 0x35406d87370e86) (w 0x94c18c87c31156 0x6e218cc1c3052e 0x364106873702c6 0x140c08a3b0516)) (q (w 0x2e6612982970f5e 0xc64656c0df0f69 0x32d662b87c09967 0x21d417a81c314ea) (w 0x32d265bc2971966 0xacc0ed89950cc6 0x32dc39b8469017e 0x2e64659887505ea))))) (q (q (q (q (w 0x1efc18c87b50f5e 0x2fe0e1829704a6 0x21d414580b9195d 0x5740ed83050576) (w 0x9dc139864902c6 0xa5c12987bf1316 0x329405f87ad0386 0x94c14b80bf0f5a)) (q (w 0x136452a848e8173 0x1f044fa87b3110a 0x161c53840bf963e 0x114404f862d0782) (w 0x89c03083810f16 0x50448481a30b46 0x70e3d48145027e 0x140e180bf0f59))) (q (q (w 0x2fe64c82bd0172 0x19bc368850d0939 0xc6622883c68567 0x27ea4caccad1475) (w 0x70c3d649fb831a 0x242410e8005146e 0x2e43d489950cde 0x1eda0e1c25304f2)) (q (w 0x8743df89d911c6 0x19e465380be91c7 0x2c7c3e088e30f86 0x50c13b82790386) (w 0x8741298a3703a6 0x68c035878b1212 0x2e43d48145027e 0x8444ca866f0282)))) (q (q (q (w 0x115c15940bf8426 0x19a45b787b30f86 0x28dc10880bf0c92 0x19bc51d80cd04a6) (w 0x28dc50840bf932a 0x63405f87ba8387 0x874035878b0386 0x4fc0a089090346)) (q (w 0x2fe05c87a904a6 0x16fc3dd89fb0f71 0x94c51b80bf0b7a 0x2fe05c87a9000a) (w 0x484554809d0f15 0x1cdc01a802f01d2 0x334109820b0316 0x27651d80bf0162))) (q (q (w 0xa2c1858a450f59 0x94c51d80cd013a 0x1841c0805e813b 0x1cec3c5405f8b46) (w 0x3ba05fc3610702 0x3a4066809100be 0x62c33781450282 0x30c06087370246)) (q (w 0x16f404e82950f5a 0x2fa02fc0b90f52 0x11d42d1822700c2 0x1ecc22b89090346) (w 0x4fc0a085bd00be 0x2e43d48005028a 0x27433782950f5a 0x1ee42f2857c80bf)))))) (q (q (q (q (q (w 0x184422889fb0c5a 0x242410e82270f16 0x27ea048c145027e 0x2442df87b90c22) (w 0x1402f80bf8f76 0xa543d680b90f52 0xe54515405f813a 0xace2df87b90387)) (q (w 0x1ea4002818d0122 0x27414a87ad0172 0x1d1c3bc40918f6a 0x167c209860b0712) (w 0x2c0a086b50b46 0x16f433681c9028a 0x18c2005c0b90f52 0x89c301878b08a2))) (q (q (w 0x504484859f043a 0x19b43d681c9828a 0xa5400285bd11c7 0x2443dd80b90f52) (w 0x1eea02fc09d00be 0x3264471400b8016 0xa5404887bb00be 0x1405c87a9013a)) (q (w 0x72633781c88123 0x2e43d480051932 0xa543d6809100be 0xa543d680bf013a) (w 0x2e43d48005013a 0x1f0c5bc87b480bf 0x7a048c66b0cde 0x2ca41b7846912ae)))) (q (q (q (w 0x2762f8858b0b12 0x143405fc0df095d 0x191c35e845511c7 0x183c04e87c10cf2) (w 0x63c2d687c30c06 0x50c159839516f2 0x15ac04881450f7e 0x16f43dd85bf0f72)) (q (w 0x162426c8964813b 0x1edc1b98bf90567 0x115422b85150f66 0x1f0c33c86470d7a) (w 0x5140a186030c1a 0x1a3c00f49578ad6 0x5ac2f9873703b6 0xdcc494858902da))) (q (q (w 0x19dc32384570f66 0x17c0a287bf0286 0x16bc0c780910cce 0x1ee42b585ad0722) (w 0x16f43dd80050b7e 0x1f0a39bc0b90f52 0x126433c850d135a 0x1cdc32e84550c8e)) (q (w 0x50c4ab85ad0702 0x1eec2b58091028a 0x199c04e87b50b7a 0x2e43d485bf0f72) (w 0x11c2048c253000a 0x1a2422b87379946 0xd841b981db0f66 0x17c42c5858902d6))))) (q (q (q (q (w 0x1ed404887c1126e 0x17c12987bf013a 0x1ee42b580050cce 0x1ea42de87bb0b7e) (w 0x8745ac40918172 0x2e43d480911212 0x17c3df898b052a 0x2dbc06d8c9a813b)) (q (w 0x262c14a866f04a6 0x2743e1805f0f7e 0x265645c849c813b 0x87400284510c65) (w 0x1ac3c58909135b 0x24409f81410346 0x1ee24ecc0b90f52 0xf1c1b083730afe))) (q (q (w 0x4fc22b87b3096e 0x302c3e047b3828a 0x50c22787b3137a 0x21d20a2c66f028a) (w 0x1f0c14a86c105ea 0x2f7c2a747b3949a 0x2ac41c080e30b0e 0x2b6c5b78941093a)) (q (w 0x1edc28a87b30c7a 0x27452687c3028a 0x143df82951316 0x1ac3c5806100be) (w 0x24409f81410346 0x179433780b90f52 0x17c43e0409d93b2 0x5162f2867915b6)))) (q (q (q (w 0x17c43e089570c61 0x1eec2288adb0cce 0x179404e87ad0392 0x874002866f13b2) (w 0x68c035878b1212 0x1ea4048813f0282 0x15ac5bc40058172 0x5143e1800b013b)) (q (w 0x179456d80050f6a 0x38464d400b8122 0x7dc0ed830515ae 0x262c14a82531562) (w 0x2b6a02fc05f0f7e 0xb5434d41458cce 0x2b6c2f887c10393 0x2c0a2805f0f5a))) (q (q (w 0x143da80910bca 0x2e25a83c6800b 0x1ac3c580051359 0x4fc0a089090346) (w 0x1604880b90f52 0x30b202fc16b132d 0x269a048c4610966 0x5740dc40b98c1a)) (q (w 0x51628686ce8283 0x1e2e33c85150d79 0x167a3d4c4f10aa1 0x12d425447ad8b7a) (w 0x60e0c18b608f67 0x67a3dac0cd095d 0x119452b47b7824a 0x199c16f88a88f73)))))))) (q (q (q (q (q (q (q (w 0x48407747bb8536 0x262c18489fc8f7f 0x245a3e0cbdb1462 0xdcc24747c3861e) (w 0x184c63b48a98cca 0x6241cc85b09213 0x245e0af81c08313 0x268a4abc2590515)) (q (w 0xaf448349a389b2 0x4fc0a18264920f 0x297a002c0050f56 0x1454609413f8c2a) (w 0x113425b85628287 0x102c31e89408f57 0x4c419b49ad8a42 0x27662dc8a4a937b))) (q (q (w 0x18ac31984210c39 0x17dc225863293fb 0x15a61ab85689423 0x106a515c4b518b1) (w 0x12dc40f441b8966 0x28de14b8a74903f 0x2dea52bc5b91611 0x91459d4a718b72)) (q (w 0x2b6e3328bf894eb 0x24e2584c65f18c5 0x12cc63e49398b92 0x2cae2ea8b2a9677) (w 0x203a0c1c5c90305 0x1a14479480f896e 0x2d862dc8b3e91e7 0x1d3a5b7c4b514ed)))) (q (q (q (w 0xa54516474f87c2 0x2c3e1f68b0e945b 0x31ba54bc663152d 0x19bc4e24b7b8cd6) (w 0x2d963318b64938b 0x2cca5ccc5bb1209 0x19cc4ca4b3387ae 0x32400b80ca932b)) (q (w 0x32e339878a8193 0x25123c5c4f31679 0xc7c5f6494587da 0x261e1f68986967b) (w 0x216243dc4f310f5 0x1e7a5edc5bd0b7e 0x279a5efc79d0b72 0x5745ab49e78162))) (q (q (w 0x136c27383d497db 0x159c0a7857e97f3 0x2d9e00f8b669817 0x99262cc5b91815) (w 0x1940d14c6382aa 0x145f04c6f82f6 0x31de11f863297c3 0x2b443544c7d8bf2)) (q (w 0x326e2b6865c9933 0x1282653c75f0ee1 0x113c2b14cad8802 0x117c067849e995f) (w 0x32d6226855e9967 0x14114871f0e45 0x1c8e1868ad68e3f 0x19725bfc85d16fd))))) (q (q (q (q (w 0xbac2504cb78d0a 0x14145bf4cb98bf2 0x323c5334cbb89fa 0x1494498861503f2) (w 0x225435485f716fe 0x1a1442e852f1976 0x113425b85589977 0x32fe067849c997b)) (q (w 0x24ca660c5bf0fb9 0x2fac24c80cf0706 0x1d9428f4933800a 0x13642a8451f8e5a) (w 0x2e5e0618b968ecb 0x2e5c24783a50915 0xf542708470972f 0x2fae00286e117c2))) (q (q (w 0x330e279897508e1 0x1542662c1df02b5 0x13c43d24cc78252 0x15ec0f485ee9993) (w 0x82665c6410afe 0x1e8c00e8019003e 0xc3414c8290999b 0x33462588c9c999f)) (q (w 0x2ee235bc2530d6d 0xe544f24bb9825a 0x19fc28c86bc93cb 0x33563a5838a99a7) (w 0x1428c851b11b5 0x192c32b848e99af 0x153c1f6854c99b3 0x25c6002897087db)))) (q (q (q (w 0x206a4fcc00513f1 0x1449a481b800a 0x276e00289da926b 0x4a369c0050da5) (w 0x1436b4013800a 0x2a3e0028a8e8daf 0x1b62370c0050dc1 0x1436f46d9800a)) (q (w 0x1c6e002871a8dbf 0x1c5a38ec0050e39 0x1436e4717800a 0x1c4e00287128dbb) (w 0x2d0a0e8c00503a1 0x1437b4b43800a 0x41600281048def 0x2cb246dc00511b5))) (q (q (w 0x145894b2d800a 0x2c560028b149627 0x204a5b4c00516d1 0x18e44cc4005800a) (w 0x204e36f871a8c73 0x2666420814f0f9d 0x302c2be83f50bdd 0x76a605c14f0ace)) (q (w 0x1954344828f0302 0x7dc0f6862c99b7 0x56436f870699bb 0x1c5c386817c99bf) (w 0x6400e878699c3 0x18a2671c853003e 0xf52672c5f7088e 0x3642544ce78dc2)))))) (q (q (q (q (q (w 0x17c43194ce988d2 0x32b2676c44d19d7 0x53c1324cad87fe 0x4fe09f89a699df) (w 0x33c60df80310371 0x21a248ac6551229 0x3e2679c66b0cda 0x1fd207cc0bd09aa)) (q (w 0x1a7431f867904c6 0x74c0ec82ec99eb 0x16860e885a099ef 0x25e267cc15304c1) (w 0x143c3a84cfb852e 0x19cc11d4cfd8a26 0x3406101860899ff 0xa444bb8181129d))) (q (q (w 0x340e27b89b0929f 0xefa682c9010da1 0x341e1ba8489005e 0x123a684c2970e85) (w 0x1f62685c6690186 0x18a2686c5bf0482 0x343e2ee85df089a 0x312a688c4e908e5)) (q (w 0x17842ee86650b86 0x344e12287a29897 0x34366868c4b10b9 0xe2a68ac6dd0e71) (w 0x1aaa68bc7510e8e 0x34662ee85e30cc6 0x1622689c06b1a25 0x17842ee83730cca)))) (q (q (q (w 0x338c0948aa09a37 0x20e41f283db07c2 0x18a42178d0f1a36 0x91466685dd0bbe) (w 0x17341ed83e507c2 0x34762e685889a37 0x217268fc1770515 0x12dc2b0485d9a36)) (q (w 0x177c18686ca9a37 0x6441454d218bc6 0x344c3ec4d2381b6 0x1fc41298d1e9a27) (w 0x16ec0d381a5029e 0x1f64186821d1a26 0xa543f84d2590ba 0x87468981a7029e))) (q (q (w 0x349442e87d90b76 0xa2c5f7828c90bb 0x94c6918ad697df 0x2176120885c9a27) (w 0x1fc4686894d16fd 0x33441c8ad71896 0xe043ec849b12a2 0x16bc2d68177030e)) (q (w 0xf941f083db043a 0xc3436588710a2a 0x17845bb88470bc6 0x338c42e88650bbe) (w 0xf6c1f083e51a1e 0xf8609c811a87b7 0x26721f2c6e119a9 0x21922f0c2930702))))) (q (q (q (q (w 0xf6e1ed885d0b8e 0x178e2c58b730b11 0x20e601d80b306b5 0xb543f88d1910d9) (w 0x87419b8829057a 0xcd23f8c3db100e 0x48c19a485d8256 0x21b62308cd090cb)) (q (w 0x140c33084611819 0x26761658cf892a3 0x13640a14b7399c2 0x268e4d186b09897) (w 0xa2a668c65b0f65 0x33e614b8cd584a6 0x34360f281eb0af9 0x24d2687c64f0515))) (q (q (w 0x12b268cc24b049a 0x94c14e4d2381be 0xa4a692c2930522 0x34a617a8d27819a) (w 0x27ba695c7030e2d 0x48c3f849ef8642 0x311a1edc3db100e 0x14b425347f180ba)) (q (w 0x182c38e877e988f 0x34be274896e9a5b 0x27e2698c6790d35 0x51c1334d3389ba) (w 0x1ea609287a89a6b 0x143428a84ad108d 0x4bc076854f019a 0x11443ec87a300d6)))) (q (q (q (w 0x18ac2e983ad0772 0x17742ef862f085e 0x21c442983ad87b6 0x5ba1dcc8071a42) (w 0x11341dc47d98072 0xf6c2ee85df0c5e 0x201e14a8d128773 0x1af2423c24b04c1)) (q (w 0x156a438c5170c0a 0x1db2690c52d0962 0x1b7c5894d378dba 0x52c11181a69a73) (w 0x29c424b8ba29a77 0xa4a69ec5670cda 0x33c0754d3f8322 0x5441b3857e9a83))) (q (q (w 0x5ec1c389d89a87 0x351e28d83d49a8b 0x4b442984530f45 0x113431747a38262) (w 0x35261ed85dd0bbe 0x153c28683ad1725 0x10bc3d18d4910a6 0xf6c2ee85df0c5e)) (q (w 0x198457643ad8772 0xf6e17b83c88773 0x156a2eec4b51395 0x1cc417d45df896a) (w 0x1a436f47a38e26 0x344370485381de 0xb1c34d49cb819e 0xaf42504aed8cfa))))))) (q (q (q (q (q (q (w 0x352627488829727 0x1b26a5c4f11335 0xa645744d4d8242 0x353e277855095d3) (w 0x287a6a8cbb900d9 0x9241314a1f81be 0xbdc38d4d53857a 0x115c6614d5585f2)) (q (w 0x99c0a4881a9987 0x356620983d49aaf 0x167a6adc12b07d9 0x4ac2a84d5d8c76) (w 0x2e3e2768b8e9abf 0x167a0a2c2f50289 0x1b526b0c2050412 0x13646094d638252))) (q (q (w 0x359621783be9827 0x30fa6b3c2bd184d 0x19144ac4c3f8266 0x15c08b4d699116) (w 0x35ae32f858a80af 0x35b603280d101d5 0x2ce26b7c9d70fb5 0xb446aa4d718246)) (q (w 0x2c926bac3371ae7 0xac0d34d778a66 0x1b841c3849e9af3 0xa8c1984d7b9396) (w 0x11c26bec251054e 0x191a5a8c36316a2 0x176c0e787198e32 0x21843318cba9aff)))) (q (q (q (w 0x182a65dc84d10be 0x27c46c0c9d90826 0x1dfc58e8b61032a 0x2cc26c1caef0ee6) (w 0x181438d83d50a32 0x2d840ca89f10bae 0x1b7c3b98d83163a 0x87c111866f1af6)) (q (w 0x13043234b1d9a8a 0x160c0cb89f09b07 0xe0c5a24d858bae 0x35fc1ea8b459266) (w 0x3a406789cb0026 0x159c6a2812309c6 0xfcc1a8825d0cde 0x115c23a836708e6))) (q (q (w 0x126420988b49b0f 0x44c69f4d898a36 0x28c60d808d0116 0x3bc035879f026e) (w 0x213c129844d0246 0x115c23984d91b0e 0x34fe096806c8227 0x24cc36b870b1a79)) (q (w 0x138c0748a71019e 0x44c3eb87d50246 0x11cc1f983510cde 0x44e22b847506ce) (w 0x130c2088b1116c1 0x350443c849f0336 0xd443378b1d019e 0x11d41b3847307e6))))) (q (q (q (q (w 0x2d143a84b1d88ae 0x115c00986d91afe 0x1a4c12786468027 0x66c2088b6113b6) (w 0x33c6a08879093e 0x351458e84e10026 0xfcc1a8866f0ace 0x115c23a836708e6)) (q (w 0x2a242504b1d843e 0x219c03081130c4a 0x136409189df01de 0x44e6c3845708e6) (w 0xe0409b8bcb1835 0x18403583c10f3e 0x19bc226812301de 0x11cc23a836109b2))) (q (q (w 0x361c427811308ae 0x3445988d388227 0x14cc5128869019e 0x4dc60d88630a1a) (w 0x89c58e879f109e 0xd4426c825d0226 0x115c23a836708e6 0xf0422684b88227)) (q (w 0x183449846258786 0x1e846aa87a70f4a 0xcdc1688cb5026e 0xc643cd4a89866a) (w 0x3bc0358a890972 0x34428681230dbe 0xe0424f8499019e 0x19bc249846f0c4a)))) (q (q (q (w 0xd441b0847309b2 0xc662e3845708ea 0xc62544c12301dd 0x1a54198431992f6) (w 0x35f40bf8647040a 0x15cc36b86df0e16 0x3ac0d281a701a2 0xd9c1a884571a82)) (q (w 0x1c6c10281a0963b 0xb4c32385d90ae6 0xcdc6be82a10d2a 0x33c07186df066a) (w 0x1943128381093e 0x171c18c8b1d00c2 0x11cc337849308de 0x11d41b3835106c2))) (q (q (w 0x38e12e859508ae 0x124c1c0897b0c49 0xccc15481028633 0x1ec2c1871b0582) (w 0x1b4c07786e90336 0x33c06881230dbe 0x19bc2378319093e 0x11cc1f9835106c2)) (q (w 0x89c22b847506ce 0x38c2e3821f0446 0x4dc2b140e38226 0x1a565d384988227) (w 0x38c374c0cd1489 0x34400940e3937e 0x48c27180e9019e 0x11d41f983510cde)))))) (q (q (q (q (q (w 0x2c762b3845708e6 0xf5457f851b0fb9 0x12644e5850d0986 0x11bc3ed8319093e) (w 0x11d41f9835106c2 0x171c3eb845708e6 0x306a5a2c3ad0faa 0x275c5a24d398a66)) (q (w 0xd9c12e8b1d0cde 0x38e071845708ea 0x35fa58ec3210171 0x17a434d4b458bb2) (w 0x35fe360880a9afb 0x361e22b84e308e5 0x159c6a18b510026 0x33c12e84570cde))) (q (q (w 0x202a6c5ca2501a2 0x1c8c6c6c7ff1aee 0x364633786bc9b1f 0xbec0fe89370d59) (w 0x1a041d686630d86 0x13ac6c78d910cee 0x11cc26c80cd01c6 0xf9420986d70e62)) (q (w 0x33c068847506ce 0x19bc24c8d8b144a 0x1c8c4044d8b88ae 0x38c6c58d9193ae) (w 0x5fa6c5ca25019a 0x5fe0d181a703fe 0x364e3c88c1b0ffd 0x2c7c5ab8039018d)))) (q (q (q (w 0x13642378d931b2b 0x1e9460d88549b2f 0x47c2a48d9713be 0x33c6a080e900d6) (w 0x130c26c8013014e 0x38c12e866f08e6 0x350c6a28d8b0a1a 0x4e22b856716a2)) (q (w 0x144c07489cb17f1 0x2d4622b84730a92 0x272c370806501d5 0x365e28d8d8c9a83) (w 0x1d1424f80090715 0xf5439689cb1a82 0x20145a88d971b33 0x11d41f984c30cde))) (q (q (w 0x2d5a6cbc45708e6 0x363a6cdc583028e 0x104428d849f019a 0x365c6cd8d9916a2) (w 0x11cc1f984c30cde 0x363e22b847506ce 0x104424f80cd1b21 0x21aa6c8c4570cde)) (q (w 0x36446cc4d9793ae 0xfcc1b38d8f1b2e 0x19bc23984750986 0x12c0d14d8f88ae) (w 0x362c0098d8e9b23 0x4e22b8a9d01c6 0x2a5a54ec0cd0e45 0x13646b78d8b85ce))))) (q (q (q (q (w 0xa542b7845708e6 0x4e07180130f8e 0x2f82071c66f19a5 0xd4c0688cd3819e) (w 0x365e1f984991b1f 0x68c2e181770b61 0x15ac6cb80290056 0x115c24c83811006)) (q (w 0x19dc35e4d999002 0x17346754d9b8d62 0x1ffc3c8844f1b3b 0x2ce440084eb0242) (w 0xa401581a7043a 0xfcc06880cf17c2 0x19bc24c835308e6 0x367e512845708ea))) (q (q (w 0x202c6cf88b51011 0x68c0bb859b191a 0x36645f080290056 0x34406780cd04a6) (w 0x19bc24c8353144a 0x115c239847507e6 0x1c3411187169b33 0x68c0bf81a703fe)) (q (w 0x2cc46cb80290056 0x5fe068866f16d6 0x1c3622b8d711b2d 0x21cc6cfc2531919) (w 0x368e33e869a9b43 0x11cc23a870d1b31 0x4c51284570cde 0x299614a8a648e1b)))) (q (q (q (w 0xa401581a302ee 0x33423984751b2e 0x1c3422b866f144a 0xd445f0470d8026) (w 0x364a6d2c0cf1b33 0x136428681230242 0x369459c8549023e 0x4c23a8d6d07e6)) (q (w 0x364e386845708e6 0x364a6cfcd9f1015 0xac0d1817714ca 0x4c0668da50052) (w 0x11cc23a83f31ada 0x17341e04d9388ae 0x216c42887a1089e 0x1a40358549127a))) (q (q (w 0x3a41c0841100c2 0xfcc6c9849f01d6 0x11d4261836106a2 0x4c22b866f08e6) (w 0x2c94405470d8e1a 0x369e1f585509b27 0x36a60d18cc50349 0x2a246d5c02917c1)) (q (w 0x4c51280cf01a2 0x11cc23a83f30f92 0x24f26d6c70d08ae 0x127c07584110052) (w 0x36c601480ee9b5f 0x11d42398b510a92 0x351c3ee4b5188ae 0x1f6c0148d771396)))))))))) (q (q (w 0x1f4409189df01de 0x36b42618daf16a2 0x1f5c3e480130cde 0x115c239847507e6) (w 0x130c6d74dad8e1a 0x11cc23a83f310f2 0x1f1c54e8db388ae 0x1f5c3e4866f1b5a)) (w 0x9c70d0026 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,262463237818372264577114095620),(5,8560302678328850546824),(7,1026920227353051177),(9,815243898510827605),(12,1053962173398220933),(14,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(18,270233571573178373),(22,62871669684270893737582734),(25,1044953874766020741),(43,8191250673024153862279),(47,9335097462319832539309),(67,53332622876737),(72,125908511531156),(78,140203236565207),(80,123709555335328),(92,140204712976574),(95,122060220809414),(100,14228553877),(101,572025879535558743),(113,69826371084375),(124,14161494171),(126,57727649128480),(128,134702322122836),(130,21103644601263457654040081686669410348),(137,1013430876934635665),(159,9408979016953410076861),(160,70124486754715918436475046),(161,572010485164728385),(162,140203705229375),(171,10773132750418941878276),(172,10773348923201055662084),(173,10773348927599370608644),(190,1324083581899038726),(191,1416238894521019099867199541776131056675921943),(193,127006881996969),(196,1044962122310951047),(207,563003286044188704),(225,127008962699430),(226,1777731),(228,68727664902209),(232,1806001728584532012),(235,8781695134059420057773),(248,631425893596514972658419826861),(250,810740302977540228),(280,1053948428160475281),(285,572022030372397118),(296,1819486138784964626),(312,70124745022643199228035236),(313,846777897163456660),(318,9334921797192333394068),(345,604184865318429943426855182458),(347,1099002567986733211),(348,12950091770787864870978),(375,138551351550132),(377,1008885487810977801),(383,174830805057599),(384,36876591384756232254799909),(385,139104194699489),(387,128655814025388),(388,1148546560793501868),(392,4353927054535982620742),(396,8560244121080213069889),(422,626468390451434468412533047456),(423,80273342496835),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(436,1459212463857246212),(437,1459221259950268420),(447,71637415128356456358346950),(452,1468220762757849094),(453,1468229558850871302),(454,6612337908430164117279736797970438),(462,8191327264457945694343),(464,1035945575865442438),(470,235),(476,1139531666433941652),(484,572022031244574779),(490,15053020595190753755202),(492,112709740839044),(493,572022031244599355),(494,113809252466820),(496,8302034738402198470798),(497,120406322233476),(498,30830486412040401280090116),(499,12953395335),(502,53332622811168),(504,140204712902863),(510,130857454641328),(522,38387453479846891496267846),(524,869299194305118377),(525,125908847091925),(566,981902380739747986),(577,604181540181999570305777287332),(580,990910679573102740),(584,9408979012007151444116),(589,51682885550102),(592,139104060407996),(609,6376087637),(610,140204712566957),(611,4685896383670841393178),(655,311992929976338370547801489474),(656,4686022498754461556768),(663,140204712927439),(673,9371954918370892693659),(692,222108194734179),(694,15436906723),(698,4612235515313066311749),(705,58830852235300),(710,1062977070777794724),(713,1071984270166614182),(720,4649056922773817245740),(724,1062976519612530855),(725,131404995559591),(738,127008962560169),(750,1013430876867526816),(751,8302034753247283642528),(752,7342659923133277651031),(753,604186074354943536044875022504),(758,1639370194458083372),(759,1639378441399271468),(768,1135037413527748780),(772,1648378493358686254),(773,1648386740299874350),(782,1144045712428351662),(786,8560253137083010941064),(795,9408812373322977894598),(796,69825297104947),(833,15053110685878018850874),(842,807172572689305748030863581190),(855,140203706269907),(857,1013432525396541492),(859,1098981675319500948),(865,69826371108926),(866,1148546562739675308),(873,1751936540138848260),(874,53332622876704),(875,1769950938648330244),(876,1787965337157812228),(877,869298094524981415),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,7748447747163028619411),(883,3350793),(884,1237057),(885,869298094323663023),(887,3318029),(888,604180029024783576821882994820),(889,3318031),(890,3186967),(891,3173137230899041058820),(893,1076465322825826422),(894,3318043),(896,3219749),(897,3252517),(898,3285285),(900,3350821),(903,3285287),(904,3350823),(905,1769972931565568044),(906,1787960941393371154),(907,1783483730447679532),(908,990388908019675465351933886482),(909,1819512527466643500),(910,1842030525603495980),(911,1176501089039917271056484411686916),(913,12953493654),(914,68916630846242718391238756),(915,3350833),(916,125906229469332),(917,14352044320389790793794),(918,14499618272979467206722),(919,572025876515348512),(922,3350847),(923,626473226745202394264494555204),(925,1044943978355630216),(926,3252549),(927,3318085),(929,7859141737249454235781),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,9408974512256620175567),(936,14610298737421724516418),(937,140202632290485),(938,9408708771832266457120),(939,9335106471166140186769),(940,981902380337037398),(941,1040449724577095816),(943,3318097),(944,80273342496875),(945,106115490054320),(946,121502545084448),(947,756685010740740136),(949,1026900988382969956),(951,954843394345042004),(954,864771401797632064),(957,1134987379439861884),(960,1143994578694602878),(961,963850593599782998),(962,1035908187637710950),(963,1008886589873487968),(964,810728206269186100),(965,563007134804648013),(969,981901280825409620),(970,1139511872942645421),(977,3910998008641085620268),(980,8389402704),(981,123709823819936),(982,4353927053985890770982),(983,968375086901174407),(984,8634116662475946819734),(985,1013431976379170966),(986,999917328870719511),(987,68725987065941),(988,7969952807730374049939),(989,1031430430090764457),(990,118211795656837),(991,139272),(992,9408893426019897614496),(993,1148524020200972448),(997,96113661366432238636785710),(1004,810742502202318997),(1009,6644211748),(1016,972895731106242695),(1020,486445941139087401),(1027,8486371573100229017768),(1031,1139534415078260870),(1033,262463237744553761983627837444),(1035,3837377668281373466665),(1037,262463237818372264577114382342),(1039,125909182619784),(1041,8523395679932774531204),(1042,1031448024222597253),(1044,35737685065760),(1046,1044962122311188649),(1052,896324638145159302),(1059,32989308690468),(1065,14942159959822279262214),(1070,53330676531248),(1074,4362584112),(1078,1139534415213011140),(1080,4686022498754864357455),(1082,104465954152598),(1083,572025880072405054),(1084,531476438915391510),(1085,68725181653069),(1086,69825297276990),(1087,51682885394454),(1088,1148557009039884501),(1089,6174728277),(1090,69827377725500),(1091,123709488226454),(1092,972894631594729605),(1093,4362510386),(1094,5570568245),(1095,1067452076055625780),(1096,1067469668241670228),(1097,1134995625105686592),(1098,1148557009576755388),(1099,51682885673030),(1100,66497118752335100499361832),(1101,66498004196050638557839424),(1102,140203706269883),(1103,1148557007965880501),(1104,1148557007965921461),(1105,1148541614803321025),(1106,1148546563343892652),(1107,140200081932438),(1108,1031445275242807444),(1109,140200082030742),(1110,1049444273005002792),(1111,9335151507164830122180),(1112,7084378484500895105047),(1113,1040450275608510614),(1114,572025880072536158),(1115,1013428677844287638),(1116,572022031244836947),(1117,118210855846020),(1118,6510256196),(1119,9003024536647971258573),(1120,572025880072536126),(1121,1148557009576886460),(1122,122060287959175),(1123,1026943867390058592),(1124,69827377872958),(1125,1053948428160475305),(1126,869298094524932256),(1127,105007722922016),(1128,1071984270032773325),(1129,139103590645948),(1130,9335178522162772082772),(1131,139104663273524),(1132,69827176415294),(1133,262470492037476332793191841836),(1134,1148549312323993772),(1135,140203773083820),(1136,1148557009240989885),(1137,118211594469471),(1138,9002970478057333629075),(1139,1148547662922252463),(1140,101167016362047),(1141,1139548159443738805),(1142,1148545463832068262),(1143,9335178535360200933549),(1144,5839167556),(1145,9408969986663807099028),(1146,76473561155696537263022254),(1147,1053947328648847525),(1148,118761685926023),(1149,8523292079546071957636),(1150,1071984270166769833),(1151,855785096015585430),(1152,140203437580460),(1153,106115221569686),(1154,468430992873914404),(1155,139102985756733),(1156,140203303493808),(1157,5172564151738129653347540500496454),(1158,9335052421375286984858),(1159,9335065933273479381197),(1160,46733808074805),(1161,1144045712428294318),(1162,139104060407987),(1163,70124486732196270763475077),(1164,1139538263033618601),(1165,4686004471161141313558),(1166,8560158546095726968968),(1167,869295894495019144),(1168,55529364168745),(1169,1044953873959886940),(1170,121504424476732),(1171,7822068051783042080809),(1172,1044961022799683748),(1173,9003029041896664555698),(1174,5570527285),(1175,13540387581146570522690),(1176,140204713033950),(1177,1315888263552598458348155313837068493636288516),(1178,2150190453584585897409895756611588),(1179,1139539361270243502),(1180,1040432680737775752),(1181,68727664812097),(1182,262473514794756239832709087236),(1183,103912238432364),(1184,572010484829143110),(1185,76473561146694288360972484),(1186,468429892288651341),(1187,9003065051450283573396),(1188,1126034062429536443),(1189,604186074354943536038968729682),(1190,3837377660034230853670),(1191,77077654932444201771933846),(1192,9335065929974877429893),(1193,69827377856604),(1194,6644473924),(1195,104466155503782),(1196,6510256210),(1197,4058752127208035762214),(1198,130857454665901),(1199,76171108339870595209101516),(1200,140204578291884),(1201,114905475416096),(1202,130300517498972),(1203,50583239565348),(1204,103912238432348),(1205,22542136033297),(1206,9003029041897000100018),(1207,68725651284021),(1208,2576168112700570624422407651729452),(1209,1237024),(1210,563017029805252677),(1211,9408893421071692562582),(1212,1098981675520925860),(1213,1122369),(1214,4949487369053198098335022022189206),(1215,8634116660276118233255),(1216,860257356004376686),(1217,8254881845),(1218,68726725247061),(1219,563007134804615245),(1220,1318920),(1221,1053948428361834670),(1222,68725651431484),(1223,563000536661000252),(1224,1122336),(1225,46733808017444),(1226,572017632124526614),(1227,9335097462319832473764),(1228,8412679160296561352741),(1229,6510329948),(1230,454899300049502253),(1231,140203706245310),(1232,68725987065921),(1233,626473226745202399219209117778),(1234,1126004373065261210),(1235,140204713033918),(1236,14160724053),(1237,8560320698775009263749),(1238,38387748641262869798314016),(1239,68725651243059),(1240,68725651243061),(1241,104465953898547),(1242,9371909852130196578344),(1243,1126034062429560979),(1244,680108420758126662),(1245,1040437078246555688),(1246,53330676514864),(1247,6510272597),(1248,999917878962200726),(1249,292766963879641105),(1250,47834460635158),(1251,623995531359238163929329189012),(1252,1013431975908450337),(1253,1842020080779714564),(1254,9003024536098215329940),(1255,4362567728),(1256,8389140528),(1257,486445941139071012),(1258,1013428676703101064),(1259,8389320789),(1260,56631627399206),(1261,17282012711237326575327518455906025508),(1262,7674638264415596716168),(1263,8389304402),(1264,1026938924687958057),(1265,8302007728900404797638),(1266,1040455223679320279),(1267,972895730300788883),(1268,118761685827731),(1269,1148555359034204353),(1270,869298644079460476),(1271,17114808545),(1272,4353927054535982620710),(1273,1004420927289540672),(1274,69827377668156),(1275,73752887558569537844977832),(1276,314470321470415540720478142508),(1277,1071984270167023791),(1278,9372008966515296960686),(1279,1013430876934611104),(1280,1139534415280054432),(1281,1053948428294750368),(1282,1013428677844271264),(1283,1013428677844263072),(1284,1040455769877504071),(1285,968382777911902293),(1286,972894630654935133),(1287,8633945524590595014801),(1288,1139538264174731440),(1289,1040435979876712623),(1290,8818075149170713051206),(1291,1076430138118160478),(1292,121504558719036),(1293,69827377741886),(1294,1148524020201046182),(1295,123709958054101),(1296,846777897163235461),(1297,139105000005820),(1298,51682885672982),(1299,130857253478576),(1300,9408852906269715513494),(1301,15101255815),(1302,128655813943456),(1303,1040432680938946695),(1304,869295895300382880),(1305,77078245228254560880230534),(1306,8449437547608159715461),(1307,1139510222869659781),(1308,1148557005549879471),(1309,101167217893526),(1310,76473819410093777517641878),(1311,896281203341713490),(1312,14831771733),(1313,9408852906269715611798),(1314,532502),(1315,101167016493119),(1316,9408893421071893889174),(1317,468430992873930790),(1318,140200686035094),(1319,1071978770998018193),(1320,9408979016953141592245),(1321,1148546563343655089),(1322,959375034069352613),(1323,60480052568102),(1324,1040455223477338247),(1325,8634089642527450071212),(1326,1099005867797004493),(1327,1139539361538744494),(1328,140203706007731),(1329,1071984270167023814),(1330,106115020144790),(1331,140202632265900),(1332,1135033556780195901),(1333,9261364533069014925476),(1334,9335115476717939490980),(1335,1148546562739519660),(1336,56631627014151),(1337,101166815166614),(1338,140200686092433),(1339,1013430876934693071),(1340,1148541614803321039),(1341,454896551270432809),(1342,869295894964854944),(1343,9335106467317849456785),(1344,1139548159443697843),(1345,75868618468384028733915198),(1346,1098996520874180756),(1347,7969961829224419688456),(1348,532488),(1349,9002857885867424759941),(1350,1747442840008957956),(1351,262468981064678267941168398340),(1352,743151119899574340),(1353,1837529677708247086),(1354,140204712902846),(1355,76472970796818191319736488),(1356,269902968788186869195566759980),(1357,7933045805483725848723),(1359,1026926828717899792),(1360,53332018855968),(1361,118210453504178),(1362,14429986997),(1363,36876591420795475506798642),(1364,1319063),(1365,69825498669088),(1366,572010485097603104),(1367,140204712845502),(1368,1098984424568430756),(1369,495453140528414790),(1370,1139544860908814523),(1371,140204712902849),(1372,140204712845505),(1373,860257356004376670),(1374,106115490029744),(1375,468429889805295621),(1376,35737349496864),(1377,1144020420103487504),(1378,122060287959250),(1379,72241878047170970334658756),(1380,9335178535360200810684),(1381,1139529467276443853),(1382,981897982156210240),(1383,1144034165945630846),(1384,14831755346),(1385,1148524020469465248),(1386,869298094323663008),(1387,106115624247446),(1388,68725651152941),(1389,1031448024491663570),(1390,122060220833942),(1391,4353900032388126400519),(1392,17114521813),(1393,9371914346387263750270),(1394,563003285440167968),(1395,16912310332),(1396,106114684625056),(1397,8389484636),(1398,68726724976693),(1399,4353900032388327940143),(1400,972895730300346391),(1401,68725651284027),(1402,8389361723),(1403,572024230804594735),(1404,68725986992195),(1405,572022030170726447),(1406,1148548762098712766),(1407,1148557008905683125),(1408,571992890025566240),(1409,752158315127275528),(1410,2751725585),(1411,1098981675319459988),(1412,139103590383803),(1413,101166815191190),(1414,37480722203628425615786028),(1415,563017030409265229),(1416,37480722203628425615786033),(1417,14905446628855839596585),(1418,32038895664264827462058000),(1419,32039854998555396720312336),(1420,106115624304785),(1421,127008492937429),(1422,17114833127),(1423,139101174407316),(1424,127008023158934),(1425,7969961822620572418080),(1426,17114833118),(1427,1040450275608494216),(1428,108312969494662),(1429,15053034108739421585474),(1430,32038858743756181790359570),(1431,1139542110049312935),(1432,69825297129531),(1433,138553499295951),(1434,1135025313731870844),(1435,76170185763930494244798588),(1436,2751725573),(1437,125908511531215),(1438,1148544911526002863),(1439,486445941273698340),(1440,1148547662855405744),(1441,32040260876468462655946756),(1442,14757926742553046450194),(1443,35667149065323536439697440),(1444,1139544861982556347),(1445,968379481457655872),(1446,127558852821167),(1447,104465551245351),(1448,3911146645022921367618),(1449,1148545463832150192),(1450,486445941273698372),(1451,139101174407332),(1452,1148524020469530800),(1453,8634058129426028748932),(1454,53332488609824),(1455,118210252128422),(1456,59380540940324),(1457,2751725575),(1458,9335178529859219923118),(1459,8634058124478226407589),(1460,37480722140567033904218156),(1461,69826908086366),(1462,572022031244877918),(1463,123709823836367),(1464,1071986469256954001),(1465,17614319628469840621752187167046950918),(1466,9408911461862038290630),(1467,1071984270166999255),(1468,140203236540631),(1469,69827377520690),(1470,122408425186410819356295234),(1471,1026940575633997924),(1472,50583239319571),(1473,119688342092277903713206338),(1474,127558852665510),(1475,1022439175633813654),(1476,140202162454706),(1477,101167016362023),(1478,121502545199136),(1479,563003284902903825),(1480,128655813984433),(1481,139104060407869),(1482,9408979016953410085045),(1483,73752592523266994566766726),(1484,463926291520102436),(1485,8560262142083711697029),(1486,562985690770808864),(1487,70126110225840185393381574),(1488,73752444949314404689027219),(1489,727944410248868925175312482310),(1490,140202162454709),(1491,1468229559052197894),(1492,140204712829133),(1493,17114808495),(1494,127005942497455),(1495,292185285143143903719556767776),(1496,14227832899),(1497,1468220762757849127),(1498,4021840609817492029444),(1499,4353900032388126875727),(1500,35738154803217),(1501,855785096216961193),(1502,140203236450473),(1503,70124486754715918167769221),(1504,55531511914501),(1505,5172564151737207253092909745405990),(1506,563017030878896181),(1507,1747456585514975276),(1508,1035950524204638342),(1509,1004367593928802374),(1510,9335065929974743072916),(1511,140204712960220),(1512,1139539361538703520),(1513,121508719468666),(1514,1044961020786016365),(1515,1044961021591658672),(1516,77078356151940871813054648),(1517,126459138875433),(1518,83019436843093),(1519,1035953268285317136),(1520,30225949706249592599789572),(1521,9003074085041173471396),(1522,572025878461734974),(1523,92369111253032),(1524,972895731307823254),(1525,170158797759864816824706172686144343425028),(1526,1139516820744937641),(1527,8486358059002610696360),(1528,563003285440069692),(1529,6510329941),(1530,53198824209243672341971077),(1531,76773910803985302521897000),(1532,123314344747336099095494722),(1533,1035925232349929606),(1534,1139540463198052540),(1535,129757943177392),(1536,563000535318634528),(1537,123709958062240),(1538,123709958054048),(1539,696387),(1540,9224471042172816867506),(1541,901257829137551587253078556713),(1542,9003002018649834406021),(1543,794646),(1544,6510313552),(1545,121502545199169),(1546,572010484829167681),(1547,140202632265903),(1548,123709958095063),(1549,1013431976714305681),(1550,1071984270166999247),(1551,1148545463832297679),(1552,55529833930793),(1553,140204511650014),(1554,69825498636355),(1555,53330676531260),(1556,68723839320096),(1557,140202833731774),(1558,1031443076219551892),(1559,959366236768223379),(1560,70126147096801536703266948),(1561,1053966022494265479),(1562,17114456254),(1563,626467785988668793330532401328),(1564,8389042226),(1565,1148557009174216876),(1566,972895731106570390),(1567,436884902143926289),(1568,1148541614534819985),(1569,999917878962176135),(1570,9335151507164830122148),(1571,1013428677844287686),(1572,1013430876934635615),(1573,995365343147515969),(1574,139102651064525),(1575,14831853662),(1576,139105000005852),(1577,1736771),(1578,4362584124),(1579,8389140542),(1580,463926291520200745),(1581,1062977069368484009),(1582,1062977069368352943),(1583,9408852908468806017232),(1584,35738154827793),(1585,55528894382085),(1586,1071986467646464175),(1587,8302025743848535875744),(1588,9408852908469007302810),(1589,140201759989950),(1590,67103352950441143683924100),(1591,468430988847120391),(1592,1139544861982818515),(1593,1071984270166909094),(1594,562985691106394148),(1595,1062977069368320145),(1596,1062977069435707568),(1597,129757943029936),(1598,1139538263033618577),(1599,1062977070777794597),(1600,1062977069301235887),(1601,9408911464059450671280),(1602,999919528296767638),(1603,9003074085041039106244),(1604,1044958823105200264),(1605,35738289086496),(1606,140199679279254),(1607,76473782561669116780339374),(1608,104464745938995),(1609,57430101426334379604197458),(1610,6789194545579406041221),(1611,6161744002556537618502),(1612,9335178535360132718674),(1613,9224471041622993944754),(1614,9335065929974743187652),(1615,1040432680939102358),(1616,51682885648454),(1617,9335178535360133562461),(1618,869295895099072681),(1619,2990417),(1620,4027015221),(1621,4362559541),(1622,139101979844796),(1623,1013430876934242449),(1624,1318934),(1625,64877025083411),(1626,123709958095008),(1627,9408979022453182972082),(1628,139102986346669),(1629,8412530518421664464992),(1630,123709958095061),(1631,531476438915366931),(1632,1144006672785416293),(1633,563017029469773901),(1634,10773348927599706152964),(1635,53332488618001),(1636,1134986277444886544),(1637,110016824845891427021455428),(1638,981897982155816976),(1639,106114214838422),(1640,1013431976378917014),(1641,247614304797868557027942383620),(1642,104465954152614),(1643,2576128491667288936085707345477676),(1644,1022438075987951764),(1645,76473819410093776913637526),(1646,1071984268623061157),(1647,247607956756593339174915981316),(1648,32038674249289998237229062),(1649,1008926177124515936),(1650,139104194724045),(1651,262470492037476332790507159556),(1652,122060287959187),(1653,1139538264443191472),(1654,1139538264443330736),(1655,55528894382121),(1656,8560118009301034123397),(1657,17047535735),(1658,1144013269787967548),(1659,105565801316527),(1660,104465752727718),(1661,1098981675319500964),(1662,119687567288493311217205314),(1663,572010485097619518),(1664,1648378493358686257),(1665,68725181481013),(1666,9408965508356302946476),(1667,8117540287063663362181),(1668,959366238378991749),(1669,8117526774614708363397),(1670,468429893160902701),(1671,134702926594214),(1672,68725986992210),(1673,69520355926838725850808488),(1674,1463728156904374316),(1675,262474119257666047147430658054),(1676,2150190453584401461496005454520324),(1677,1013431976244936864),(1678,1099008066820260036),(1679,104465954127911),(1680,8302025743299115614368),(1681,122060287959238),(1682,864795593335423126),(1683,104465551376407),(1684,97867675459607),(1685,1319612968828518444),(1686,38085258972469627871150124),(1687,563003285440045109),(1688,69827377856572),(1689,21104030009139818081447655068085469228),(1690,11073454133),(1691,1643872141999194156),(1692,1148541614802862225),(1693,3837377666631099293704),(1694,727940178971597776978400575511),(1695,79791502351457235413024772),(1696,15089828501748629782532),(1697,3837377684775725506565),(1698,463926292795170823),(1699,1010197459362780703868869771330),(1700,68725987008597),(1701,8389402718),(1702,9740061033046283960324),(1703,53331683287072),(1704,653651988001061495690041016324),(1705,12685041717),(1706,14905541226988472623148),(1707,32038969460250520578236422),(1708,123314529255307582965866562),(1709,53332622811201),(1710,4538430527368699109414),(1711,53332488618049),(1712,4353900032388126728239),(1713,53332622876689),(1714,972886384317628497),(1715,103910358917182),(1716,53332018733109),(1717,9335115478367811158180),(1718,5838807047),(1719,1134999470913265704),(1720,4362412037),(1721,14905541226988472623165),(1722,122106193731489567728861216),(1723,17114833121),(1724,3837233542096905895941),(1725,1012670619247540833864292384772),(1726,563017030409093165),(1727,76773873644757289095659582),(1728,110621361574201334557949990),(1729,4353873005292334759986),(1730,35667259750294327371571209),(1731,6107619413),(1732,4686036009552672604239),(1733,76472970796820940098805928),(1734,1139516267297505344),(1735,30226355566147163803279364),(1736,3837242545447534395399),(1737,1139532764401352768),(1738,1139527266910773394),(1739,2393571949651942433280503247462404),(1740,3689691126247949647876),(1741,5132053815797784654234915712122974),(1742,139103590547632),(1743,7084364967106554347584),(1744,9297974255951700541564),(1745,68726724984891),(1746,30226355566146061204504580),(1747,436899746557763616),(1748,722988418703555085364703068164),(1749,30225949706249592599814150),(1751,160630891486103301066701098933236682735638),(1752,4630773765),(1753,35667222838782984276426774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753601,get4 s2753601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x99a386c8ab0fe9 0xbd43634a9d8d2e 0x994124863f051a 0xf540a78d8d0826) (w 0xd4c40287df1012 0xf52363c4570932 0x36161a983e51b0a 0x35d65898d750669)) (q (w 0x35dc3fa4dad9662 0x99a6dac7f30fd2 0x36e60a78db7859a 0x36141e78dad1b6a) (w 0x138c363812301de 0x1b7c23983f3019a 0x12641a98d4101a2 0x11d451280cf0cde))) (q (q (w 0x33c5f089d708ae 0x12641a98a2501a2 0x11cc23a83f30cde 0x166c36146c788ae) (w 0xcb41338db502fe 0x5fe33784990656 0x1f7c6c2c0ff04cd 0x11d42398a2502fe)) (q (w 0xbd46bf417f88ae 0x99414888a70c7e 0x34e43c74d7f8fbe 0x286c13387f50fd2) (w 0x35fc096832b065a 0x69c08f817702fe 0xa40158b390346 0x11d426c86c706ce)))) (q (q (q (w 0x33422b866f08e6 0x5fe009829d144a 0x1bc195c01f0f11 0x171c1e08a1100e6) (w 0x113c2af8527048a 0xd8407781210f1e 0x1b1e1d687ed0272 0x1e3c22785c70781)) (q (w 0x1024363806100d6 0x138c49983d50fda 0xe043f787e90fe6 0xd4c51280d11396) (w 0xd8426c866f0932 0x115c23a847307e6 0x99c0f585ee8d8f 0x1b1c6bfc7f9029e))) (q (q (w 0x12641a989cb0ee6 0x11d41f98a250cde 0x19bc6cb845708e6 0x115c2398475144a) (w 0x149c19546c793ae 0xb42af84290116 0x29b43c785fd089e 0xd24174816f0242)) (q (w 0x1fa43f587f3061a 0x3614195c3ad023e 0x69c4eb821d09b2 0x11d41b083670056) (w 0x8c0348b3908e6 0x4c22b817f0d8e 0x1fbc6d28dae82ff 0x334a214c3511ada))))) (q (q (q (q (w 0x11d41f983511ada 0x191a363c45708e6 0x36ac2ed85d9049a 0x10a436380eb1b66) (w 0xfcc1a884c31ada 0x10a622b847308ea 0x1fbc4e58d471b69 0x47c60d878e8d8f)) (q (w 0x1b1c07580e900d6 0x1364261850d0fd2 0x11cc23a83f306a2 0x1dcc2f746c788ae) (w 0x99c1268d0d1a82 0x1fe40a7857104ca 0x11d41f983510d8e 0x19bc214845708e6))) (q (q (w 0x10a60bf801313ae 0x1f7a128c6df04a1 0x275c19545718246 0x136459c80230ae2) (w 0x8741b3847306c2 0x115c23a802b034e 0xcae21480690026 0xa74458880519ad)) (q (w 0x1b1c18682928d8f 0x924125832d03c2 0x7fc195826504ce 0x3340d181a702ee) (w 0x11d407583f30056 0x1c0348b3908e6 0x4c22b817f0852 0x54c1334007937e)))) (q (q (q (w 0x13046ac417f8596 0xcae6aa88d90d86 0x1f6c12482cf04c5 0xcaa214cd771156) (w 0x5fc4e5832b8dbe 0x34406783f306ce 0x334e1f98d8e8d8f 0x99413383290c71)) (q (w 0x36ac0778cd30056 0xa7421487dd0d8e 0xfcc3eb87c90f8e 0x12643e2847308ea) (w 0x33c06684570cde 0x1c0098a2501a2 0x297c2e387569a83 0x32a40a9871b03fa))) (q (q (w 0x48407f878d04ce 0x189207fc3ad0fae 0x3fc07780610b8e 0x1f5420988b50fb6) (w 0x11bc6c3893307aa 0xfcc1b087d70926 0x19bc24c838108e6 0x33c36f87d11a82)) (q (w 0x11d41b389cb01a2 0x4c51284570f8a 0x35ba07fc0070f92 0x1f4407f87dd1aee) (w 0xac6c240ff800e 0x3fc6d580ef19a6 0x289424c80cf01a2 0x11d41f987c90cde)))))) (q (q (q (q (q (w 0x4c22b87c508e6 0x11469f40ff800e 0x272c24f80eb01d2 0x10a2669c66f0dce) (w 0x146c24f87dd019a 0xd9c66983d50822 0xfcc3eb87c90cde 0x1f4422b847308ea)) (q (w 0x1f1c14e80ff0986 0x34fe00380130f8a 0x272c6a0c0291511 0x10a43ee851b07aa) (w 0xa7469f8db3019a 0x1f5c3e4866f0f8e 0x115c239847507e6 0x1f1407f84c30fa2))) (q (q (w 0x3532009c013000e 0x127c07580e9008a 0x146c1ea86e71396 0x130c23983f30cde) (w 0x10a622b847506ce 0xa40158d8501dd 0x4e465a46e79396 0x3fc28680131a7f)) (q (w 0x1c23984d90fa2 0xbea009c9bf08ae 0x3fe10483d50e6a 0xef26a6c2d31af9) (w 0x35be2e38d59889a 0x35f630685331261 0x368a6c3c5cd0c65 0x1cfc1b54d8f8586)))) (q (q (q (w 0x1b841954d978e0e 0x35e60148d788657 0x16c251ec3ad1479 0x2aec1464da5831e) (w 0xc1c1464abb8cee 0x171c4764dad875a 0x524165826691db 0x32623780c89b5f)) (q (w 0x1a0634082a10d81 0x36ee2e0860d14c5 0x36f64268d7710c1 0x30ea6dfc74d0ad1) (w 0xeb44804c3b875a 0x13cc27087509203 0x17c42e6858c9b83 0x211e16388469b87))) (q (q (w 0x2f82560c2231581 0x3716239847507e6 0xa9626082a50d05 0x13064048bcf1001) (w 0x234c15e8d3514d9 0xaac46e46838be2 0x370c0f98a671262 0x23761d686851446)) (q (w 0x68a69ac0451b21 0x34d424f80470082 0x34d65928856808f 0x167a0fac03703e9) (w 0xb5c1334d91926a 0x18343654dc78292 0x351e28c8d469b93 0x1b326e5c1790b49))))) (q (q (q (q (w 0x2bfc4374dcd861e 0x374603d81029b9f 0x1f7a6e7c3ad1b9d 0x16226e9c7f5156e) (w 0x17042c44dd58ca2 0x37662ff816e9baf 0xc226ebc56b1bad 0xeb40ed4309875a)) (q (w 0xc1e1d6830683b7 0x25f23d8c3ad0f61 0xeb44a3497d875a 0x262e1d6898a928f) (w 0x280a4afc3ad12bd 0xeb44524a03875a 0x28b61d68a2c914b 0x296a47bc3ad11ed))) (q (q (w 0xeb452f4a5b875a 0x24de1d6893694bf 0x2942537c3ad14dd 0xeb45244a51875a) (w 0x25de1d689769493 0xd3200cc3ad0031 0xeb4507434d875a 0x23d61d688f4941f)) (q (w 0x72118c3ad0461 0xeb400f401d875a 0x1d5e1d68756803f 0x2d9257fc3ad15fd) (w 0xeb43624b65875a 0x2f661d68bd88d8b 0x1f025c8c3ad1721 0xeb45ca47c1875a)))) (q (q (q (w 0x294e1d68a52972b 0x2d6a5e8c3ad17a1 0xeb453f4b5b875a 0x323e1d68c8e94ff) (w 0x30ca465c3ad1195 0xeb45b34c33875a 0x34161d68d0496cf 0x4fa4bfc3ad12fd)) (q (w 0xeb44a7413f875a 0xeb61d68cda929f 0x1e2266dcaeb10d5 0x36c1484ddb8032) (w 0x81c10288c89bbb 0x1a4e3498aa69bbf 0x1fca553c63f0d35 0x7c3bd4dd39ba6))) (q (q (w 0x10e461980191bc3 0x743c24c33888a 0x1a6f1c019003e 0x35ec1ea40078326) (w 0x3796190828a9af7 0x232a6f3c24115d1 0xc541a5834705be 0x37ae0c0898a9bd3)) (q (w 0x376e00f801d1bb5 0x5846f6c5f50b15 0x17d42c64def8b9e 0x253a6f8c5cf02c2) (w 0x24045334df38642 0xc3409c83469beb 0x37e617088ca9bef 0x1d9a5cacb950831))))))) (q (q (q (q (q (q (w 0x2e523b3c019003e 0x232c53e4b9585ce 0x29f646682e114be 0x305a537cbab14dd) (w 0x37ee49b8bab8646 0x37f63318a510d6d 0x76c12c81090575 0x2b7c5d1494f929e)) (q (w 0x37fe2bc815895bf 0x4a700c63f04c1 0x746f04e03852e 0xb2c38d4de18032) (w 0x3543b54e05857e 0x380434e4e0781b6 0x38266cb81589c03 0x382e0bb89d910cd))) (q (q (w 0x1632706c1fd126d 0x2ffa707c5cf0be2 0xb2c46d4e118ba6 0x37ee6fd889e9c27) (w 0x385612185d3037d 0x5dc0c3895b109d 0xc8420884170516 0x12f427a88150a3e)) (q (w 0x1f4470182531106 0x27124adc9bf000e 0x24045dd4e17819a 0x3a406688aa9c33) (w 0x3876129811f1c37 0x37a440481231c35 0x380c1298d771c3a 0x256e4ad89d70026)))) (q (q (q (w 0x147a6f4c4eb0fd1 0x18c0764e1b897a 0x386e70d888280c7 0x26fc70ec9d71b69) (w 0x8e40ed495b92b6 0x174c0dd8e1f845e 0x21542868d349c43 0x1dea69ac9d7137e)) (q (w 0x388e3ed880907ce 0x15e40f486ff02b1 0x18fc015869b0da6 0x33c488826304ce) (w 0x3632712c00701a2 0x32d42a288930272 0x88611088289c4f 0x40c0f3800500f6))) (q (q (w 0x1b6437686f901e6 0x48c65482670056 0x3440678e27059a 0x11d428f8411093e) (w 0x14343378457180e 0x34d42a284bd09b2 0x220c27a84f712b6 0x199c0b28cfa92b7)) (q (w 0xc7418b81da9a6b 0x4e46fc8ae89c53 0x2d4442b8ae99bee 0x1c3ee880b0532) (w 0x256c4eb88731056 0x5f47068d349bf3 0x1c2c69e85a510c2 0xa464f86d710d2))))) (q (q (q (q (w 0x105c06680d1019e 0x11d407480ef0822 0x380c27a81231c36 0x1f74337845704a6) (w 0x2d444eb8873000e 0x220c4ad882b1bf2 0x79c04c807a9a7b 0x3cc17a8103065e)) (q (w 0x61c37686f90526 0x167401488690db2 0x190c12580ef04ce 0x222c09182cd0492) (w 0x127c06680d1019e 0xfcc70d8411082e 0x2d4469e87f508ea 0x12f433784571bf2))) (q (q (w 0x20ac00387dd1106 0xa643ef409992b6 0x8dc4a741e79c06 0xcbe1878345045a) (w 0x359237cc02b1265 0x253e077854f00c2 0x172c1b389331005 0x191a456c457115a)) (q (w 0xa963708573054a 0x1aac319820f126d 0x198c2fb844719ca 0x14e42a08acc8ae7) (w 0x387c30a862e92b7 0x1aac1fd82e3126e 0x198c34285f70d52 0x98c63182a496a3)))) (q (q (q (w 0x1282152c47504ca 0x25744804d3d83e6 0x198c49b86ac9acb 0x33412988aa9bf3) (w 0x330a706c099144a 0x295c2cf8beb0c76 0x1fb430180230706 0x6140c386d10f12)) (q (w 0x14cc453832102ee 0x1c3424c865504b6 0x33406880cf1b6a 0x38343f087e9144a) (w 0x26fc04c866f08ae 0x380c70e470d8026 0x338a386c9bf0e1a 0x18c25f5c5390a82))) (q (q (w 0x224a706c44d0ba6 0x22541a186d91b82 0x9941c182bd0056 0x924327884f04c6) (w 0x37cc4558187046e 0x20543ff8299199e 0x11cc26c80070fa2 0xd0e190845708ea)) (q (w 0x371270dc2cf1c49 0x9941528e1d8056 0x205433788ab0492 0xa92455c45708ea) (w 0x1744149884d0492 0x1e6a152c8150362 0x18403b80ef025a 0x11d41b082a50786)))))) (q (q (q (q (q (w 0xc841a18e1b1156 0x34406784990702 0x12e42398a25019a 0x19bc22b849308de) (w 0x1f4440a870d0132 0x22c2152c9bf000e 0x389a1a1c0cd1206 0x11cc26c89d70a66)) (q (w 0x1b2152c2a508ae 0x5fc372871b0442 0xac6d586d70dbe 0x48c125826701de) (w 0xfcc067888b059a 0x301c003847308ea 0x115c33784990092 0x26438682a5144a))) (q (q (w 0x183411c862a80db 0x743b342218b92 0xac1658cde854b 0x115c4ac88568e1b) (w 0x37da455c06d0ecf 0x6044eb887314be 0x22ac51280cd199e 0x1c3ee80990532)) (q (w 0x24ca455c06d1016 0x48c27180ef0052 0x21a423a847307e6 0x1fd47018253193e) (w 0x1c3ee866f08ae 0x344066806d1056 0x22c64558099144a 0xb3427186f904cd)))) (q (q (q (w 0x26451280d11056 0x11d4337847307e6 0x22ac03684571162 0x21a42e583188df3) (w 0x126423a83610df2 0x264337845708de 0x22ac03680070fba 0x2661298c9e80db)) (q (w 0x172c64f86591059 0x22ae58f88928df3 0x94c6d680d51c45 0x9cc0ae816304fa) (w 0xc2c0c08cd484fb 0x1c455827d13da 0xaec0c081da84fb 0x3832455c307199e))) (q (q (w 0x22c612085d3158e 0x2c405983ad1155 0x11bc1298bed1b2a 0x9f4516889305ce) (w 0x4c4df89d704fb 0x36c06a87749157 0x24dc0c0831d0522 0x240e3318a370d6e)) (q (w 0x15fc1b183671af5 0x2c404c88030ace 0x20040a380c7014e 0x11bc69a8cfb1516) (w 0x146c28c866f08ae 0x24ce3fb825300da 0x2c4063822f1929 0x24dc0c0831d0522))))) (q (q (q (q (w 0x240c331846f1266 0x32560c28ddc9267 0x4c45589331011 0x2ba43f948ab93ae) (w 0x22ac3f487df1267 0x79c4eb89bf0026 0x16642b448ab8026 0x368c15386930c8e)) (q (w 0x15a633c86bd0d02 0x1af4209835101fd 0x15a422b866f0932 0x1af41a884130e9a) (w 0x13cc27084750932 0x115c33c8a1b1106 0x9f207fc06d0cde 0x3fc009829b137e))) (q (q (w 0xaec0ed427d9156 0xa443ba81810166 0x57471483ad192a 0x198c1298cfb1516) (w 0x38a447f40b39206 0x33405982eb126e 0x3fc4048a250167 0x22ac009827d03ce)) (q (w 0x79c07f893284fb 0x22ac13e87e90fbe 0x70207fc013137e 0x5943dd85d11196) (w 0x35406d878683cf 0xeb60ef833684fb 0xfcc1ea8d4119a5 0x115c441847506a2)))) (q (q (q (w 0x146c28c80ff000e 0x574714459980da 0x8340db468199f6 0x24dc3404693926e) (w 0xb446a88a888d03 0xd4c36b832b0dca 0x115c33784990092 0x289444183f31a82)) (q (w 0x1c03680ff0b32 0x166451280cf11e2 0xcae31d88d881ff 0x166635f8d010661) (w 0xcc236bc43f0abd 0xac6ff46e595ee 0xb3c34d826703d2 0x10a43738db29157))) (q (q (w 0xf5407f80070cde 0x1b428d851907e6 0x10a644188f106a2 0x1cc42b488ab05f5) (w 0x3704396874d0e06 0x82433c8cc309c2 0x126445a841308ea 0x11cc22b866f180e)) (q (w 0x1b400384571436 0x3752270c42901fe 0x31442e785f10cbe 0xac19482668ad3) (w 0x33c6d58dc501de 0xfcc1a884570d8e 0x1b1e44586390092 0x19bc24c80ff00da)))))))) (q (q (q (q (q (q (q (w 0x1b9e2148a2508ae 0x1dc07781210f21 0x11bc456862500c2 0xe041a883610926) (w 0x189622b866f0932 0x22ae2a288931bcd 0x124312829915d2 0x138c22b866f0932)) (q (w 0x10a40038a250dce 0x189647883f309c2 0x1b9e67881750371 0x126237cc8fb0df1) (w 0x289422b866f0d8e 0x23fc52f84188d8f 0x21543ff8299061a 0x23c436384eb019a))) (q (q (w 0x138431280ff144a 0x4c441806d0852 0x1b65c883488027 0x167c06a809910c5) (w 0x1c3c011817d0ec2 0x7340e78b4504a2 0x1f5c41085d90bae 0x33c52240ff8fde)) (q (w 0x216c2e2886284a3 0x127c2c18381070e 0x1c1400080d102ae 0x1f5c0e38b4501fe) (w 0x2ba4128880481ff 0x3fc44184f710d6 0x145417a8851192a 0x115c32386bd0d7e)))) (q (q (q (w 0x17642eb85db0cde 0x1fbc70180070fae 0x167c43140ff8026 0x17642eb8177030e) (w 0x1f5c3378de5038f 0x94c07f886f000e 0x3fe00987ef1c06 0x289406681c7051d)) (q (w 0x1c00987d70cde 0x21bc52386be84a3 0x71c2eb85db1aee 0x21ba20cc66f0fae) (w 0x2142214c5151bca 0x277c43584290832 0x92400387d7038e 0x19bc2ec85db0c8e))) (q (q (w 0x924128801308ae 0x115c2ed866f0c8e 0x2912128c0130bb2 0x21bc35f82f51a4e) (w 0x9242eb88511aee 0x20145e2886b038e 0x115c32382510532 0x19bc00387d70bb2)) (q (w 0x4c2ea85db01fe 0x9460668c8c81ff 0x14542a4886f01d2 0x11cc0e3824901fe) (w 0x19bc32380070fae 0x4c2ec84570bb6 0x334646886e81ff 0x71c07f8a250d7a))))) (q (q (q (q (w 0x19bc22b86470492 0x1f5c2ec85d70bb6 0x262a003c0070026 0x9bc3494013994a) (w 0x4e129801281ff 0x10661a286fb0c55 0x265a214c3a10781 0x1dc70a44e182c2)) (q (w 0x189630885ae8a93 0x18ba349c5310dad 0x1a9c11786c78c2e 0x145443c4705926e) (w 0x17c42e7858a8e1f 0x24e41d9818290f3 0x9540ae81da915b 0x126a12ac27704e6))) (q (q (w 0x16c02b48d98706 0x1c1621f870480af 0x23ee2f9836f0b19 0x376a499c4c90a11) (w 0x1b9249cc4fd0a0a 0xe1424c46e585f2 0x28fe51f83c2870b 0x163246cc51b11b1)) (q (w 0x2d162e8816706ee 0x1dea667c02b1221 0x17b2669c0d501b6 0xc741494cd59a6e) (w 0x3406223863299bf 0x236a1bfc37f17fd 0xe0c6734d2782a6 0x19642da4ce7870e)))) (q (q (q (w 0x371401584749a6f 0x139c49e4d4184ca 0x11d423980031aa3 0x46a84d419a82) (w 0x35ee69581589aa3 0x9926e0c6df1aa9 0x21e2386c2630e1a 0x37de32f8c510ca2)) (q (w 0x76a6ffc0671395 0xa4c32c82590c4a 0x38741334e039c52 0x37543544e159222) (w 0x386e32f85fd06de 0x135a70ec02704cd 0xd12711c6ad0c9a 0x904712c5f9060e))) (q (q (w 0x1a141974e278532 0x69a715c29914fa 0x53c2be4e2d843a 0x109c54a4e2f8ace) (w 0x2a5a718c6850d96 0x155e173834d0aae 0x2c1254bc12f12d5 0xba43d84e33825e)) (q (w 0xd1e1868139068e 0x8c271ac2bd04cd 0x4d4507834b05c2 0x1b6c5f74a0f861a) (w 0x241c3fc46db8516 0x17e4184490784ce 0x38de0c68e0297df 0x38e605c85f91201)))))) (q (q (q (q (q (w 0x230a712ce250d55 0x18c271dc0b917de 0x82c2d94e3d8c1e 0x16246ec858e9c7f) (w 0x2fbc3154dd98cbe 0x2fbe529860d0172 0xdde1bb816d0b1d 0x2e441b78c7b16cd)) (q (w 0x2d9e2c585890d0e 0x31ee3e885bf1099 0x18c4315844d0be2 0x197c6224e418b6e) (w 0x18444ac8e40988b 0x232c0df4e439722 0x2c243288b669c8b 0x2d9e2f8865f1446))) (q (q (w 0x2e445ff8959109d 0x2f6c2f88b6705c2 0x2182723c5b70faa 0x2d9c5f78cc19982) (w 0x17c44304e498b6e 0x1f7430885bf0c56 0x16dc5c88bef14be 0x186c4d34e4b85c2)) (q (w 0x39267258e489c9b 0x239a725c61b0b5d 0x288c1708a5f1722 0x1a142db8bdb0be2) (w 0x1fac2df87c491cf 0x21a447387d49c9f 0x2e443088a2691cf 0x16fc4ac885b10a2)))) (q (q (q (w 0x33b43e84a278fae 0x19444a54ced8fa6 0x17c44698a2309b2 0x171c5f74e518cbe) (w 0x394e183828a97df 0x297c17483091c99 0x393603587be8613 0x344a5b3c5cd16cd)) (q (w 0xa54129830f1472 0x2ba614c8ae89473 0x36725f6cbed060d 0x2aa447f4d13889a) (w 0x9346e24aa994fa 0x2d9c4264dc5980e 0x395e726879c9cab 0x16fc2db8b670eae))) (q (q (w 0x225e1a988969cb3 0x32d272cce59000d 0x18447204e5b95a2 0x3446ab4e419722) (w 0x28947238a271cbb 0x225c0fe819308ae 0x1fb244bc0070b7a 0x64c4df88971c82)) (q (w 0x239a44bc0070b7a 0x390472348e79c92 0x1c52f82e108ae 0x297c47388970a2a) (w 0x396415e82e105ce 0x225e00381930b7a 0x128434985f70549 0x96415d80f71482))))) (q (q (q (q (w 0xc341a48b910d12 0x239e44b87d10272 0x904513c2990ec5 0x28b2473c9bf11ce) (w 0x2fb41a24e418272 0x2f825f6c29b0482 0x11ca5f0c8f11b62 0x33c22b8be109ea)) (q (w 0x113448c4e4781a2 0xd4472380e89c93 0xa641a24e4791e2 0x390c3ea4e598482) (w 0x15dc1334e438b72 0x6043734e5f91e2 0x390c46586e78532 0x1c2db84570ade))) (q (q (w 0x25645c88cec9c87 0x33b600385b708ae 0x23c41b08ad10ad1 0xc1c5544e6188ae) (w 0x297c7218ced0532 0x225c17382e105d2 0x1364341489791ce 0x2aa60fe8d5691cf)) (q (w 0x2b32676cb091721 0x288c31586870c1e 0x16240f981ed195a 0x17c42b5858b0bc6) (w 0x16f440088030cbe 0x390e2db81930b7e 0x28941248d290c71 0x1454478857704ca)))) (q (q (q (w 0x2f747014e63800e 0x16e440180070b6e 0x2b325eec897000e 0x388a732c4fd0a0a) (w 0x17dc0848acd0d0e 0x2e1473284a1196a 0x24645ee850d1c06 0x26ec73187ff089a)) (q (w 0x1f7c2db85b91006 0x225c0038e430f8e 0x388e730880097bb 0x1c72187c717ba) (w 0x3347014bdd912e 0x17dc26b8acc9ccf 0x195c0ed86a9055e 0x20b40c186510c96))) (q (q (w 0x127c51283810a1a 0x113473289191cce 0x26ec5c28e630ffe 0x19bc22b85b91006) (w 0x390c3e387df0b6e 0x388c44b8bdd000e 0x225c0038e430f8e 0x1834672895a97bb)) (q (w 0x202c34285b71846 0x388e44b800717ba 0x200c2dc8ad10981 0x202c34884571c46) (w 0x130644b800717ba 0x392a110c5f90441 0x250a4bfc1db12fe 0x10ec71e494386de))))))) (q (q (q (q (q (q (w 0x111c2fb863297bb 0x1a2470f8bdd159a 0x29043564e238d0e 0x16e44018e230cc6) (w 0x13042db85bf0f8e 0x1ffa520c897000e 0x18441178e0d137e 0x1f1c2608a41126e)) (q (w 0x1c2dc88030b7e 0x10ec3144a41912e 0x76c56686111c47 0x17c45118b090d0e) (w 0x18ac1d18e3e9c7b 0x38f449b86110c52 0x15ac02f858906de 0x198c2db85bd1006))) (q (q (w 0xedc71043a38be2 0x8bc3158633165e 0x1944511893705c6 0x1f1c0b28e0f0b16) (w 0x290440085f10746 0x198c44b80070b6e 0xd8423a43a38982 0x130670b8292876f)) (q (w 0x2b3a44bc51517e5 0x76a520c60d0c1e 0x2d342508b2f8bf2 0x38f635686510d12) (w 0x18aa71fc31b03b5 0x2772725c5f903de 0x149c00c49dd846a 0x30763078c1c9cc7)))) (q (q (q (w 0x30ea732c20b0c55 0x16ec59f4e698c2a 0x399610a8e64967f 0x39ae2f181ed0b15) (w 0x1b0435e82f713f1 0x1a245a681da9cdb 0x17045f14e6f8ca2 0x39c64ac884c97c7)) (q (w 0x39ce21c85310ab1 0x3ba73ace290f61 0x2c9273bc06b025a 0x17f464c4e798a1a) (w 0x39ee5f58b249933 0x35042398d5108e9 0x354629c82a49a83 0x178a73ec74d1aa9))) (q (q (w 0x98273fc6a90ca2 0x19407642618f96 0x157450086b28f97 0x378a740c0a11272) (w 0x92c46d4e838a72 0x3a1e26c8c8e9d0b 0x265a66fc18d19bd 0x16424cbc5ff1a7a)) (q (w 0x186c4fd4d3d83e6 0x2f426a846c8c37 0x2f612c89490576 0x3422236c4b513c9) (w 0x12c44a849e584a6 0x26614b809892a3 0x2e1247dc5cd11f5 0x19ac45a4d098b8e))))) (q (q (q (q (w 0x34e609b8d389d13 0x21e25cac29b1729 0x199c1bb48798cbe 0x30762e38c1c86ef) (w 0x2bfa547c355151d 0x78c5b44e8b8a7e 0xf961a983e496d3 0x21c26d5c3531b55)) (q (w 0xa6c00948718ce2 0x79e14d81e68027 0x29f2466c2991199 0x35dc73d4a7d8532) (w 0x2e5e3348b969cf7 0x345a1a8c3511279 0x2c7c481493d86a6 0x22ae19288aa9207))) (q (q (w 0x339a58fc2971bf9 0x344c61b4ce786a6 0x302e2dd8c0a986f 0x3fa55dc6551575) (w 0x16ec71740ff84d6 0x25c65b5897084d7 0x39b2197c32f1199 0x1146d548cd8ce2)) (q (w 0x1f0e14c87c29a2f 0x240a6d5c2db1a05 0x19cc3874903852e 0xd0e35a83428e1f) (w 0x2d92197c299065d 0x37f634283230636 0x38be29384fd0ab1 0x1ab42508689165d)))) (q (q (q (w 0x10ec30b86309cdb 0x2b1e56386289d1b 0x1ac2747c6550525 0x375626c83611baa) (w 0x91a457c5cd115d 0x2f744ae8247949e 0x194402f4e918722 0x24dc5848a2303b6)) (q (w 0x62749c629041e 0x230a74ac4450872 0x5744bc4ac99592 0x3a4c6894e97926e) (w 0x3a6602883c09d27 0x3b474dc0610781 0x198c17189f69d3b 0x83426486ce9d3f))) (q (q (w 0x17342b9862b0a12 0x24dc30a8c510be2 0x6fa2b9c6851446 0xb8c49b8e1f0302) (w 0x952750c6630d6e 0x33404c4ea3926e 0x15ac1db85889d4b 0x16fc43488610be2)) (q (w 0x16dc22b87dd0b7a 0xc9414e8663000e 0x16e43ea43b78746 0x11ca753cbdb0fa6) (w 0x16dc22b88f11baa 0x16f44274dd5800e 0x305463d4ea98fa2 0x39bc4d14eab800e)))))) (q (q (q (q (q (w 0x2f8c02f858904d2 0x268e2f886630ad6 0x268c756cc151d51 0xa742db84571d56) (w 0x268e00383a3064a 0x240405c85731d4d 0x268c1db4eaf898a 0xc9414e80071d5e)) (q (w 0x13021dbc46f0746 0x16cc3188381041a 0x1c2db818d0c22 0x38f449b844d0983) (w 0x16dc22b8ea715a2 0x268e00382530cc6 0x3abe3ee85bd10d1 0x268c2f8844d1d25))) (q (q (w 0xc9414e80070b6e 0x260a1dbc3b70746 0x153c35e86c30652 0x14544a0840b0826) (w 0x24f24c1c66f08ae 0x12444184e709b6 0x260c3378457093a 0x268e22b85151282)) (q (w 0x2dfa72fc2cd1cbd 0xd844784e939c5e 0x15ac00385b70b12 0x25c2758c65f0be2) (w 0x14544a08d9b0826 0x19dc1d1866f08ae 0x250c6714eb38d62 0x250e2b5865f183a)))) (q (q (q (w 0x1cde2f8865f0e6d 0x38c35e863f1a81 0x14544a089830b2e 0x165e337800708ae) (w 0x113449b86150c51 0x17c434285731446 0x260e60a83a28ae7 0x19bc28a8b6b1345)) (q (w 0x319e21c8c669a83 0x8443258c13191d 0x12641c088ed0b5a 0xe8c2db866f08ae) (w 0x308c286860d0172 0x8460038ea70d0a 0x14945bf85bf0549 0x33941088c7b0a5e))) (q (q (w 0x16dc342860d1846 0xe8a108c0071d4e 0x31f43ce4c139d56 0xfcc5f08e75025a) (w 0x23c423980cf019a 0x16fc42d8d6d1b66 0x3a9c1db85b708ae 0x19bc6038c13089a)) (q (w 0xe8c00382111982 0x3aac72f87d29d57 0x397e1d180071c9e 0x76c2fc87950c65) (w 0x397c74f82530982 0x113475383b70b6e 0x1c1088cc11826 0x1cda260ceb10423))))) (q (q (q (q (w 0xd8402f89371cde 0x2d342f8865f0b12 0xfac6cc4c138ad6 0x3abc5688bce9cbf) (w 0x84400384570982 0x3acc34389428983 0x16540ee81f30e6e 0xd8423884d917c6)) (q (w 0x17c432f856b0b12 0x115c00385b70422 0x304c2f147378982 0x17c432f856b0e6e) (w 0x115c00385b70422 0x250e32c828c8e6f 0x130400387371d59 0x7cc2f147378746))) (q (q (w 0x4620f9c56b17c6 0x109c17a811f055e 0x10ac198833703b6 0x8740f7820f0c3a) (w 0x7cc2268d130c52 0x1ad42f8865f0b6e 0x31746894119857a 0x394408c8937089a)) (q (w 0x8442f887370982 0x1c1d185b708ae 0x84658e87668233 0x88605c82211201) (w 0x20b406683811389 0x1c2db81871c06 0xaf43258e3c8857 0x15dc26c82670856)))) (q (q (q (w 0x113448c88f108e6 0x16dc22b88610fea 0x35f41088119000e 0x16e443442118422) (w 0x17dc5c9442b90c2 0x16e42bb8de304ce 0x23c423984d91ce2 0x14e41908e31000e)) (q (w 0x1fb2260c457164a 0x10aa2bbc7eb0b72 0x1c10885770982 0x1cde463884e8983) (w 0x8442608d770855 0x272c6a34211800e 0xd9c18c89c50932 0x23c4239836107e6))) (q (q (w 0x1c2db845708de 0x2144260c66f180e 0x1b0a463c5951a82 0x1964301829305ea) (w 0xe0406685b10b66 0x2f8e28a8941093a 0x16dc33784570fd2 0x213262ec187000e)) (q (w 0x61c62e88c717c6 0x1c2db866f08ae 0x231e1d182110232 0xd8470183191c2d) (w 0x1c2db846f11e2 0x1c2db844d1232 0x231c1d18119030e 0x218c4d1884e8633))))))))) (q (q (q (q (q (q (q (q (w 0x1c18c85770b72 0x2132463c3a30422 0x301c42c885b0b2e 0x1c18c8577118e) (w 0x13022cbc3a30422 0xe8c10885b910c6 0x18e2260c0070632 0x47c1948cb50a1a)) (q (w 0x33c5f0870d1c2a 0x36cc1f984d901a2 0x130442d88f108e6 0x301c08c819308ae) (w 0x84400383190aee 0x8462cb83a30cde 0x215c3428c991cf5 0x84432f8457137e))) (q (q (w 0x8744b186328633 0x51c7074329866e 0x11d415e836104ce 0x197c08c84571baa) (w 0x1fa2260c2110be2 0x13041d18319182a 0x165e06d87808633 0x90c3c781271c8d)) (q (w 0x15bc18c84c11a26 0x84608c83a30422 0x15243d3813301d1 0x61c11080cd10ae) (w 0x378a099c2970132 0x2d4461d8427099e 0x2dfa18cc4c515fe 0x2d4461d8427099e)))) (q (q (q (w 0x131418c85b915fe 0x4cc2b6842b196e 0x3a8a099c66304a6 0x4cc00344c18cc6) (w 0x4ce10881190746 0x16dc337845717c5 0x133e08c8187000e 0x1e6c386c12d01d1)) (q (w 0xe8c09984cf0a92 0x2640668187052e 0x1cda267c2110232 0x133c09980071306) (w 0x1e9a099c1191cc2 0x61c06685490e1a 0xa5c1d182210132 0x32da267c2110232))) (q (q (w 0x198c2b6842b0632 0x32ec2dc84cf04a6 0x84409985450d22 0x11ca18cc119000e) (w 0xe040c18a831d0e 0x198c3378457138a 0xa2c17a8099019a 0x84414b818704a6)) (q (w 0x76a18cc3190232 0x133e3318937156a 0xa4422982170059 0x47c09680cd17be) (w 0x6fc03080ef01d6 0x133c0c0822f1422 0x136465c82970b6e 0x1c22b831908e6))))) (q (q (q (q (w 0xe8c08c82110266 0x7c00c835e842f 0x288c3828319803a 0x21e427e85050ca2) (w 0x4cc10b81651bee 0x1ab208cc1190422 0x25fa099c6510c96 0xa2a108c65904b2)) (q (w 0x1a9c267818104e2 0xa5c12981650b1a 0x241a10bcd3505d6 0x9341324271829e) (w 0x15266aa83348747 0x3a2386c0cf01d1 0x55400248c781a2 0x1262483c17f04ce))) (q (q (w 0x1d243a68ba7097e 0x36c06a87889307 0x26fe34386a89347 0x12dc6ec80391799) (w 0x15ac2e183731252 0x17c40f988d29507 0x141c1524ab58b82 0xdb45664b5189fe)) (q (w 0x48453f8796974f 0x484507879a979b 0x143455b89b4941f 0x143428a8d92936b) (w 0x2f86308863097bf 0x31763ab824514be 0x26ac64cc0390911 0x2c7441e4cbb86fa)))) (q (q (q (w 0x171c4ae8e749a83 0x350427f85071482 0x13640a18551085e 0x2c4c2a44d478232) (w 0x350436f85151662 0x152608c880d106e 0x350619b819b04cd 0x2aea6bec5c71c79)) (q (w 0xaf46be4d938a2a 0x351c2a486611a82 0x36bc03480cd019e 0x15266b680ef01d2) (w 0x3342288c7d1ce9 0x171c71980e90f1e 0xb346a045498a92 0x153473c87dc9a8f))) (q (q (w 0x23bc4404daf8286 0x1aa2477c6610d0a 0x1f746c986ad03f2 0x39d46d784d911de) (w 0x1f3433080e9019a 0x464192829d0a92 0x2f7c2a645498cde 0x36be2e38c5c97bf)) (q (w 0x14542178ab70f4e 0x38cc2a685510a1a 0x170c4cb4bdf97be 0x9c44008e750ad6) (w 0xa7472180e9019a 0x11446d749978fbe 0x36ce18680b90f4e 0x31762e38c5d0f2d)))))) (q (q (q (q (q (w 0x98c318863f142d 0x19846be82bd067a 0x2a0250bc5c718ba 0x1ec41468d9305d2) (w 0x19bc08c830d142e 0x36bc3c74a818a2a 0x14542a7842f1502 0x38cc07480cd1b66)) (q (w 0x15245ef84d9132e 0xba471b8a5e9503 0x33426c85c71afa 0x19844da80e90a9a) (w 0x124c54087cd0f8e 0x297a2a4c5490232 0x15224dac2bd1552 0x322c3fa4549824a))) (q (q (w 0x2a0617a83211016 0xccc13182f51365 0x2f7e20983e49553 0x98c183818d1921) (w 0x317615e82e914be 0x20f4580c21f1601 0x1b7c6a08d771c0a 0x203441b88310ff6)) (q (w 0x12dc22781129afb 0x44e42b87a70a06 0x351e2818d470ffd 0x195414785f912f9) (w 0x4cc35684a10ca6 0x351c4cb8d41057a 0x4640348d7d0cc2 0x34406780cd053a)))) (q (q (q (w 0xb34483499781de 0x35f62fc8bfc9a8f 0x7e4199891511d1 0x39d42818d7d057a) (w 0x265c3e687c70fa2 0x152414e80cd0232 0x1e3c09b8e80932f 0x1fa425b80ef00d6)) (q (w 0x4644cb87e50f8a 0x1fe24cbc0e90a92 0x364e2f28d7d8b7e 0x20026d7c1230ff5) (w 0x390c2818271156a 0x36bc33081230ffe 0x15c44cb81190a92 0x12dc6574571932e))) (q (q (w 0x127c20883e4956b 0x32be322824d10fe 0x15c46d7c1230f8d 0x23c08d4571932e) (w 0x14143c949978a62 0x143450b4db389fa 0x20f44cb8db31836 0x4ec1a3830d1aee)) (q (w 0x1ac0668797089e 0x1f3433780ef01d2 0x17dc25043478232 0x306c293879318ba) (w 0x265e18689971b66 0x3344cb81210f2d 0x265e08f81190fca 0x15ac2e188910b15))))) (q (q (q (q (w 0x51c0a788330cbe 0x3ac0348caf04ca 0x20c46b68347132e 0x19bc34887e50f9a) (w 0xd221a3c1190b2a 0x265e3cd830d048a 0x31743e880ef00d6 0x24a250bc7e9019a)) (q (w 0x28a6eac56b0b86 0x28e047811b083e 0x51c0a78dd51099 0x1fa462e89969bb3) (w 0x23d40c68e8e932f 0x265a6fbc3490d5a 0x15c40668a170242 0x376413249978a92))) (q (q (w 0x16540758069195e 0xbcc0774a179ada 0x285c4cb811f026a 0xd1c33787d10fd2) (w 0x37da179c5490ae2 0x334186899798ba 0x37662818661142f 0x53c55a8a830f39)) (q (w 0x1ac0348caf04ca 0x19bc2ca8dd901d6 0x3a02541cd6d0a06 0x3032541ca83096e) (w 0x19843568653096e 0x1141f24caf8a06 0x93443f849f0822 0x32bc15e82630c8a)))) (q (q (q (w 0xc344cb8be70046 0x19842818a170b2a 0x2a0c3e28a1701d6 0x4e428186610cde) (w 0x15c42a4834705e6 0xd1e10681da85e7 0xf960c38e491c05 0xc1c35581f70371)) (q (w 0x327c14886550676 0xcee53e81870532 0x15261208e270c65 0x98c29082f91c25) (w 0x191431e845d10fa 0x14545f18b3107da 0x312c71e45718cde 0xcca4cbc7e90fea))) (q (q (w 0x9240918a451a52 0x2a0e1668a1784c6 0x265e1108187132e 0x38f45f3c515189d) (w 0x8844cb87ff1016 0x285e0c38a16932f 0x10bc48c89731c05 0x1fd409885150a9e)) (q (w 0x8840c38a170fd2 0x202c4968be2942f 0x285c33787df0ffe 0x61c1108997057a) (w 0x285e29c8dda932f 0x2b340928a811c61 0x2a0635a84ff0a0e 0x15c2625cb690af9))))))) (q (q (q (q (q (q (w 0x14545b58be306aa 0x164c2f045718cde 0x1af417a86030b66 0x14545f1863d10fa) (w 0x265e4cb82f28bc3 0x15c407482511079 0x235c41887fb0262 0x4644cb864f0cc2)) (q (w 0x16ca128c2f3030e 0xe040dd855f0c46 0x21fc24f80610a1a 0x20b22b8c64501d6) (w 0xf92311c35f06b6 0x1bec72543e58dd2 0x15c2374ce030526 0x1ba406680e9023e))) (q (q (w 0x99c124863f028e 0x61c71e82bd04c6 0x1fec28185451b1a 0xf943ef866f0232) (w 0x1fea128c25105e6 0x94433088d71506 0x94617981870232 0x1c6a1f2ce05120d)) (q (w 0x131a2b8c2c105a2 0x1c6a263c51908ba 0x12374c2c505ae 0x9420a9c26702a6) (w 0xcea128c2f30b96 0x33464f8c5d0c9e 0x29f408f829901d2 0x1bee1848e2a8677)))) (q (q (q (w 0xcec3f485e10fe9 0x1bec57481870cde 0x94617982510b96 0x2b2a179c0290afd) (w 0xa4a19dc5f718e2 0x196414546fb84b2 0xe0430182f50b6a 0x127424d899510fa)) (q (w 0xb2c1d682668b6b 0xeb609b8c1a8597 0xde400e801f06b1 0x61c2f0437986fa) (w 0xd54650437d8ce6 0x1945ef499786a6 0x2f7e076849b132a 0x2c5a3e5c0d10f95))) (q (q (w 0x12744ca841308ba 0x1454339849b152e 0x246e339891a932b 0x2a5e27f85071bb5) (w 0x12625f1c2af05d9 0x282643e86c31412 0x2a4a4e9c9d314f5 0x321c6164a938e3a)) (q (w 0x19842f883730b9a 0x179471a88c298bb 0x327e0a78b61190f 0x198427f8463090d) (w 0xc261848e3a9943 0x14e444a88e10d9d 0x2ea433082a516a2 0x2dfa470c315186a))))) (q (q (q (q (w 0x198444a8a2309fe 0x1b325a8cba90d0a 0x32be3428ba912b6 0x4fa694c43b0c5d) (w 0x314378413f862a 0x7400c801f06ba 0x198409f889509fe 0x97418a8c351752)) (q (w 0x1bc41908cae8de3 0x17c42e081f28de3 0x363632d828a83e7 0x23fa5c5cb8b14ad) (w 0x49414c8dd992e6 0x289c1748a5f060e 0x110c3174a278482 0x39740744df78f4e))) (q (q (w 0xc3458c87a69c1f 0x327c6f14e139c66 0x4fc44a8b5109fe 0x30d45d4866111c2) (w 0x4fc1974b51862a 0x2d465a8832f8d0a 0x297c0fe81251c1d 0x385e415886f057a)) (q (w 0x28c08a85430235 0xa6c1a24115811a 0x14e45d545438482 0xba41708ddb03b6) (w 0x389e18a8c3505ce 0x13fc6ed8b951471 0xc2461a8e27112a 0xc2618a86611752)))) (q (q (q (w 0x28e614d815d04e9 0x28e2241c4830b21 0x150c71283070caa 0x2e5617382410536) (w 0x1e563ca8ced02e1 0x2b3418dc31b1869 0x2a2c3ca4e2596ca 0xa545ab8253157a)) (q (w 0x18ba3cac2e7172a 0x389e20f85f903de 0x741ae80c5091d 0x17f41bc801f0032) (w 0xc8c6474e2b8cc2 0x19144a043238d0a 0x15a434383789c6f 0x1a1c628456998a2))) (q (q (w 0x2134135884e9c77 0x38f63f4826b8fa2 0x355a721c01f0189 0x3ec6d84e479ada) (w 0x1db426380f10da6 0x302c6a283f5161a 0x20544278e3d18b2 0x21340a7826705ae)) (q (w 0x9c2078c7e90fa2 0x7f472340fb8a06 0x206442d82bd14be 0x131e00c8e4285af) (w 0x39fa586c5bf01f5 0x198417485f10b9a 0x338c30b8d289817 0x297c60584ff0a0e)))))) (q (q (q (q (q (w 0x15bc72a85f1067a 0xd2c08f8e0e9817 0x1f444288815060e 0x2e4417482bd0fd2) (w 0x34a652f81fd05c2 0x302c6948ced0ec5 0x16443ec848e8ec7 0x297c5c886c68fb3)) (q (w 0x2ea473d46c785c2 0x30ec71389309817 0x2f8c6344d298c26 0x2f8e23185030fba) (w 0x3ec43085251979 0x308a5f1c50317c6 0x33047538c698a4a 0x1a8e2fc86a317c6))) (q (q (w 0x2c365bf8b0d0549 0x29e628184b714f1 0x218466080fb0fb9 0x1a8c5868a7917c7) (w 0x22045f146a38bee 0x39a2351c6a30a06 0x30ea53cc937098a 0x227c27f8ce30c26)) (q (w 0x227e5d484c514f2 0x2d5c14a8a8b02e1 0x395253cc2e704a6 0x2eaa5f1c56f05ce) (w 0x110c3cd4db18a82 0x389e10e82270c5e 0x38f62818cb10f55 0x140c65c8e69099d)))) (q (q (q (w 0x33466f88689c87 0x24c298811c9c8f 0x3bc03581129c93 0x390c40587dd0246) (w 0xe04049842c8227 0x392e24e849f0a1a 0x392c0668e291c91 0x17dc566843f0c2e)) (q (w 0x115423180f90d52 0x76428186610ca6 0x392652f8e6c81f3 0xa641838a0f1bb1) (w 0x283e3308e4903a6 0x30ea6ecc3151869 0x141c6714e4b898a 0x39562b48e5189fe))) (q (q (w 0x138470f8c8103b5 0x173c2f886510d12 0x124429284c689c3 0x38bc56744919752) (w 0x38345088615098f 0x8bc25b844d0ba6 0x32062818cb9099e 0x397628184b71ce5)) (q (w 0x1ab415785f905d9 0x1a1c23184d70d52 0x15a2157c5030cc2 0x1d041b442ed89c2) (w 0x398605880c48ad3 0x39a625b84450ab1 0x297a736c2951b15 0x18743174e718302))))) (q (q (q (q (w 0x38ac6388c9c9cff 0x31c6281866106f2 0x133a5acc29916b1 0x10fc3634c9d9972) (w 0x53c643857c9c57 0x227c3f44c878ace 0x30d46d88e3e913f 0x38fe2a08e829b63)) (q (w 0x13fc5b2831b1bc5 0x1fb471f8dfb1756 0x37ea18dcba90d0a 0x30d45bf84ff0a72) (w 0x384a5b2c7eb1bfa 0x2dca6fec80b1c2e 0x1e543fa4e138c8a 0xb271fc6611016))) (q (q (w 0x3a060e9802d846a 0x19843e287950f8d 0x2aac3a68d749d07 0x3a1e2b883369aeb) (w 0x23863e388e10fb9 0xf5458b80670dc1 0x3bc38688c71d1f 0x14542a783ed1556)) (q (w 0x1f542b38b47118f 0x1f5c3e482511d4e 0x3a7e092866f11c2 0x3a0e74f825d1d05) (w 0x274a74fcb511005 0x1ab444082bd0bca 0x274e342814f0cc2 0x171c05c860d1ac9)))) (q (q (q (w 0x13642a5842f1d3e 0x16fc3308c9f13a6 0x327e26c827093a7 0xd226b2c5bf0a9a) (w 0x385c097830d1586 0x274c4058d65023e 0x14345928dfc93a7 0xc243ef49d393a6)) (q (w 0x3a0c4e98ac39c7e 0x22844ad8dfa93a7 0x2eac71248a19752 0x1a1445084ff12b6) (w 0x228612e83091752 0x274e4e9825d1c7e 0x2eae28a81251ac9 0x35965a38e33162d))) (q (q (w 0x9443f685671556 0x153c1f68b6b184a 0x385e33785bf0a2a 0x14847198aab162d) (w 0x136470b88eb0cee 0x30941f6854f0a9a 0x494337851516d6 0x359270bce831756)) (q (w 0x33466f88030ace 0x2aac26c8c9d132a 0x30941f6854f0a9a 0x19bc28a85bf16d6) (w 0x3a0c5d587df04a6 0x26564e981251c2e 0xc261848bef16a1 0x2a7a4e9c80110c2)))))))) (q (q (q (q (q (q (q (w 0xc2c16b83491c66 0x153426c8e490466 0x1f4c09285150cc2 0x1e5216bc9d31002) (w 0x200416b87eb0cc2 0x321c42742d7932a 0x1f443308bef113e 0x3c244fcc7b109a)) (q (w 0x94426c8e510812 0x1f44348825d04e2 0x227c42b884d18f6 0x1fa2078c2d70ffe) (w 0x1ffc33080f10f2a 0x30d46a840f185ae 0x1f745d48321164a 0x1e560788db905af))) (q (q (w 0x227e6948a171649 0x6544f886031c95 0xbd405c831b167e 0x17942df8333066e) (w 0x1ab444f82bd1102 0x4ac5d486850cc2 0x4ac73c854c8637 0xc6e337831b09b2)) (q (w 0x102c1888e470935 0x15c44e14881881e 0x137c440874d162e 0x19bc2a7854d07da) (w 0x4ac415886f0b7e 0x65452b488183fa 0x2f8244fcb3f032b 0x114444f88690b8e)))) (q (q (q (w 0x8741138b110f4e 0x1ddc2b8860b066e 0x20ac437872d0e9a 0x171c5a6489f83fa) (w 0x15ec2b2856710d2 0x13bc2a883eb07de 0x2204289850f113e 0x15c2440c12b0b7e)) (q (w 0x89c61f83371ac2 0x227e095874d162e 0x227c1f583ef0af5 0x3a422bdc5bf0ace) (w 0x15ec43485c71482 0x1434289850f085e 0x141c2a68551159e 0x220464e84d909fe))) (q (q (w 0x20ac3fa82530256 0x1e5416b831b10de 0x19bc07883250d22 0x2d845a38d2685af) (w 0x94475387d50ace 0xccc19b82f916d2 0x309434882cd1556 0xfb412e8b3116d6)) (q (w 0x36e4095866f0a2a 0x15ee1688bb88637 0x26b43cacb1711b6 0xfb426c8c9d03fa) (w 0x4ac555854f0a9a 0x19bc5b58c250f8a 0x26b2440c5151662 0x1a469d489f8cde))))) (q (q (q (q (w 0xfb444f8d74932b 0x2cc45b58c250a9e 0x19bc18d88810a2a 0xb5e07882d70256) (w 0xb3419b821f1c1d 0xb5c3e9881910b6 0x4ac5d48b6501e2 0x2c5a18dc0f105ae)) (q (w 0xb345558337044e 0x216c2a783ed113e 0x145409587d31032 0x2aac44f87949103) (w 0x1454598854f07da 0x216c64e81fd0f2b 0x22043f5812b1032 0xc6c4308515171a))) (q (q (w 0xb5e07882d70256 0x1c34429431b9816 0x22065898e8690a7 0x46a280d117bd) (w 0x2cc444088530012 0x1aec0ca89da8013 0x159c19b833305ee 0x125c0cb89d8832b)) (q (w 0x179407480ef16c2 0x146c0ca82bd0942 0x342a429c0090a32 0x9f432b888186ea) (w 0x213c2e38cdf169a 0x32740fe825310a6 0x214440a82710fd2 0x3c44268c7b0fa2)))) (q (q (q (w 0x214e16b831b10ae 0x3a24d6c5c717b9 0x274e3378311092e 0xe444ae818d048d) (w 0x171c3078bdd1a12 0x66c4ed42478876 0x274c35d80ef066a 0x213c2b381950582)) (q (w 0x242868519048e 0x214c72884091602 0x1f444288815064a 0x215c078884d18f6) (w 0x3c409182d70636 0xb9c1b987d881e3 0x234c328865305d2 0x17c4330819598a2))) (q (q (w 0x1f1c4708515189e 0x65444d424781e2 0x15bc33081190d22 0x256c46e41958be2) (w 0x7cc378847f16a2 0x141c2f886611186 0x65656181951bfa 0x2d5c375816b03b5)) (q (w 0x7ce1738b0919da 0x6560ca88a11016 0x18a216bc3730d05 0x153c18dc42f0b9a) (w 0x19dc35e8603024a 0x14542f8866f18a2 0x65428a8c4f032a 0xba417385e2832b)))))) (q (q (q (q (q (w 0x17c462888d30ca2 0x3c40ca824688ff 0x10bc10e862e832b 0x123a123c54f066e) (w 0x9be3308a6d04de 0xcdc10e82271bed 0x4ac13783790c2e 0x1a4444c87f5193a)) (q (w 0x194c5e785f10ade 0x234c15e8c510d0e 0x180c0958246891f 0x19dc2f8866f0d7a) (w 0x145446982bd18a2 0x123e08c82d7091e 0x154410e842f1b0d 0x17c409582cd066e))) (q (q (w 0x320a341c48f09b2 0xcdc199821d05ea 0x17c43fa8ddb0c26 0x51412346eb857a) (w 0x2b3c49b86150666 0x24da0a2c2bd0be2 0x258c31742478c2e 0x5141238337043a)) (q (w 0x13fc26c85f10dd6 0x123c34182bd0a0e 0x185c18d8550828b 0x1fd4241816b03b6) (w 0x230c3288655159e 0x4ac0a28a231612 0x13fc26c85f10cc2 0x50c341848f0a0e)))) (q (q (q (w 0x3c40ca848f09b2 0x3c45f18762828b 0x34a47284195828a 0x17c43308bcf1186) (w 0x76a123c14501e2 0xb5c078431b846a 0x185c71389ce85af 0x1fa449b826f06f2)) (q (w 0x3144329868705ae 0x1ffc3e880f10be2 0x9be15e8145032a 0x214440a8b011c1d) (w 0x1f443f48123057a 0x16dc71142d78ffe 0x1e6c2218e80891f 0x24c19b811f024e))) (q (q (w 0xb5c49b86171c4e 0xaf413785071ca2 0x1ffc3e880f10be2 0x5141238857032a) (w 0x389c2108d86848f 0x123a137c337043a 0x31f216bcea90c1e 0x23c74081db0b9a)) (q (w 0x47c093879b0886 0x23e2f882cd04de 0x9be17a827d0525 0x49c3cd84430059) (w 0x24c1378335023e 0x185c71381a102ee 0x51c0b6816b03b6 0xb5c04787e90906))))) (q (q (q (q (w 0x194432a85071ca2 0x91c5118b0911a6 0x5143e881950ffe 0xb633080f10be2) (w 0x23e1a983550931 0x3c62a7889f118d 0x63c14541458a2a 0x2aac44f874c832b)) (q (w 0x88c6aa854f07da 0x91e28a83370666 0xb2137c1d10e65 0x35cc42e42d78a8a) (w 0x3ba1aac12b066e 0x3341464025804a 0x1a44e544438492 0x123e44f854e8907))) (q (q (w 0x412341cb6b10dd 0x123c1688b011556 0x1bae0958515048e 0x356a378c515091d) (w 0x82430447338a2a 0x18f443e87638d7a 0x1274024893c90a7 0x137c2a640498932)) (q (w 0x125c74e487d8a1e 0x1ccc37548998702 0x1cce00e835c8dd7 0x227e43780b910c5) (w 0x32ba450c0230f11 0xca2191c6610646 0x2f3c51184d9057a 0xc8a194c5f10d0a)))) (q (q (q (w 0x10cc6a7432396a2 0xb5c513880a8867 0x17441b983c091c3 0xbac70c8936927b) (w 0xc8a4adc253052e 0xc8e2a684d904a2 0xb5c191832f0fbd 0x1a0c07888e08647)) (q (w 0x3c6191866f011e 0x1974191c0190e65 0x18540ed82ad0a72 0xbd454a86cb1c62) (w 0xaf42b68c27136e 0x2ea444a8bcf11de 0xab634282510cc2 0x3bc58b806719cd))) (q (q (w 0xab2399c38310fa 0xab6078854d09b2 0xbce077815505e5 0x1a0c07480cf0e65) (w 0x19bc047854f07da 0x1cce337888d0932 0x1e543a68afb06a9 0xfb4337808f10fa)) (q (w 0x1a0c39987f50de2 0x3c6078866f055a 0x8ec07182f90c11 0xab40a288688477) (w 0x19bc04780f110c6 0x1f8c56f40f184a2 0x3bc24b89cb004e 0xab6388866f01d2))))))) (q (w 0x23821aacab71009 0x125e07885151cf2 0x34404d80270e3d 0xb2c10082a7049a) (w 0x99c13180e901de 0x26e41482cd184e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,262463237818372264577114095620),(3,6980034645),(4,21103644618595827461851376943899156512),(5,8560302678328850546824),(7,1026920227353051177),(9,106115557138601),(12,119860593524869),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(18,32987496529925),(22,1139533865322610775),(25,1044953874766020741),(35,35667148993257142550298631),(36,2393586807350302404074756339515468),(43,999908529421893767),(47,9335097462319832539309),(49,17593662578695),(54,869299194305134752),(67,53332622876737),(71,64877494984771),(72,125908511531156),(76,127005741097110),(77,29319661223950890450616352),(78,140203236565207),(80,123709555335328),(81,62568921720526574835605640),(89,76471642469111448348393495),(92,140204712976574),(94,619043772456578838027178574011),(95,122060220809414),(100,12080816213),(101,572025879535558743),(113,69826371084375),(120,76472417214301961118736416),(124,42041399436285020763322904014075125824),(125,76472860084782366611382313),(126,57727649128480),(127,626455393059973521956687487112),(128,134702322122836),(130,21103644601263457654040081686669410348),(137,626465669814933508035835838560),(138,42207532655818064223487422742362464392),(140,16979255381),(153,139103456428220),(159,140204712665277),(160,70124486754715918436475046),(161,572010485164728385),(162,4685950429614880342048),(169,262473816140686350512723902468),(171,10773132750418941878276),(172,10773348923201055662084),(173,10773348927599370608644),(190,1324083581899038726),(191,55529699713069),(193,127006881996969),(196,1044962122310951047),(202,1040435979876712583),(207,563003286044188704),(225,127008962699430),(226,1777731),(227,761200154166255720),(228,68727664902209),(232,1806001728584532012),(235,8781695134059420057773),(237,12483674284),(243,1031430429688012936),(248,631425893596514972658419826861),(249,139103590424757),(250,98967322140813),(264,9408884439711028183209),(267,9335097462317819273385),(272,140204712976553),(280,106115355779217),(285,7423676387373565113076313223708737),(291,2576128492271751800856476037488672),(296,139103724535895),(298,73751411801025943365296276),(304,787363113913812902760973451300),(309,69521647352037471857410101),(311,1436706559140151340),(312,9335043350396437700649),(313,846777897163456660),(318,123155436830816),(338,981897982156013608),(342,8295763050555049690791765879357472),(343,76472860125377992693645492),(345,604184865318429943426855182458),(347,1099002567986733211),(348,12950091770787864870978),(357,35737685041184),(363,1139527814988177495),(374,9335183030712350187689),(375,138551351550132),(377,3837377684773577949189),(383,174830805057599),(384,36876591384756232254799909),(385,139104194699489),(387,12953575596),(388,140204712829121),(392,4353927054535982620742),(396,124809201172684),(397,102266461061265),(401,981900731069595794),(404,77078356097894921062064160),(405,69825632911422),(407,140204712665257),(413,9335151500566887833805),(417,1148519071995133975),(419,105015844151468),(422,76472970675218802156044448),(423,80273342496835),(424,32040223973969267557703684),(426,1148557008099434560),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(436,1459212463857246212),(437,1459221259950268420),(443,1044961022799421573),(444,1031444175731146949),(446,8560329674632410701911),(447,574473095302142208667154956464),(450,4353854987594686390279),(452,1468220762757849094),(453,1468229558850871302),(454,6612337908430164117279736797970438),(462,8191327264457945694343),(464,1035945575865442438),(465,3557064723),(470,123709958094993),(475,1139512421825306709),(476,1139531666433941652),(484,572022031244574779),(490,15053020595190753755202),(492,112709740839044),(493,572022031244599355),(494,113809252466820),(496,8302034738402198470798),(497,120406322233476),(498,1000287592003346625994043015174),(499,12953395335),(502,53332622811168),(504,140204712902863),(510,130857454641328),(522,38387453479846891496267846),(524,4787223128977630237435773951361142),(525,125908847091925),(532,574473699359187614263772512390),(533,1144040764491153513),(537,53331481591825),(545,104465953087511),(566,127008694296791),(575,76473561146694287958220968),(577,15089828501748629823497),(580,990910679573102740),(583,4685909895568966672416),(584,631425892895673820141607043252),(587,76472417214301960648785952),(589,51682885550102),(592,139104060407996),(608,9334881263145949929620),(609,6376087637),(610,140204712566957),(611,628950012817071529995900911742),(615,1139531664151920812),(624,1139548709803647145),(655,311992929976338370547801489474),(656,4686022498754461556768),(663,140204712927439),(673,869299194305093801),(676,9335097450772745912489),(683,626466576952132673365574328488),(692,1837514832556367876),(694,15436906723),(696,1819512527936528430),(697,9408979015856314548405),(698,4612235515313066311749),(699,1035953270701236276),(701,4362444817),(705,58830852235300),(710,1062977070777794724),(713,1071984270166614182),(715,1143997328278978686),(716,7423676388583081251012150938812476),(720,4649056922773817245740),(724,1062976519612530855),(725,131404995559591),(730,571983914862439014447174049814),(738,127008962560169),(750,1013430876867526816),(751,8302034753247283642528),(752,70126220681077910997311575),(753,604186074354943536044875022504),(758,1639370194458083372),(759,1639378441399271468),(768,1135037413527748780),(773,1648386740299874350),(781,1148545463832322223),(782,1144045712428351662),(785,8560329674633686073476),(786,1044962122311000230),(795,9408812373322977894598),(796,69825297104947),(832,9335151484621620101289),(833,139645896450142),(841,123709823770784),(842,807172572689305748030863581190),(849,42041460313224997124156164564180779061),(855,140203706269907),(857,1013432525396541492),(859,1098981675319500948),(865,69826371108926),(866,140202632290476),(867,9335115465172194959549),(873,1751936540138848260),(874,53332622876704),(875,1013431976714690720),(876,1787965337157812228),(877,69520355926840925075423400),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,7748447747163028619411),(882,4686022498752313917487),(883,574473094121388438569734209705),(884,1819512527668027438),(885,38387305919405099762327593),(887,3318029),(888,572010484829118496),(889,3318031),(890,3186967),(891,3173137230899041058820),(892,1040432680334966916),(893,104466155356310),(894,3318043),(896,3219749),(897,3252517),(898,76472860120867794385805481),(900,3350821),(902,5838733331),(903,572010484829167638),(904,3350823),(905,1769972931565568044),(906,1787960941393371154),(907,1783483730447679532),(908,990388908019675465351933886482),(909,1819512527466643500),(910,1842030525603495980),(913,12953493654),(914,68916630846242718391238756),(915,3350833),(916,125906229469332),(917,14352044320389790793794),(918,14499618272979467206722),(919,572025876515348512),(922,3350847),(923,1035953273654026336),(925,1044943978355630216),(926,3252549),(927,3318085),(929,7859141737249454235781),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,9408974512256620175567),(936,14610298737421724516418),(937,140202632290485),(938,9408708771832266457120),(939,1139538262027108497),(940,981902380337037398),(941,1040449724577095816),(943,3318097),(944,80273342496875),(945,906210496653208160525018054719),(946,121502545084448),(947,1144037459110846549),(949,1026900988382969956),(951,954843394345042004),(954,864771401797632064),(957,1134987379439861884),(960,1143994578694602878),(961,963850593599782998),(962,1035908187637710950),(963,1008886589873487968),(964,810728206269186100),(965,563007134804648013),(969,981901280825409620),(977,3910998008641085620268),(980,8389402704),(981,123709823819936),(982,4353927053985890770982),(983,968375086901174407),(984,1040435979876663446),(985,1013431976379170966),(986,999917328870719511),(987,68725987065941),(988,7969952807730374049939),(989,1031430430090764457),(990,118211795656837),(991,139272),(992,1148524020201070752),(993,140200685936800),(997,47831507533831),(1004,332154806985943009991273135773549839351976),(1016,972895731106242695),(1020,486445941139087401),(1027,8486371573100229017768),(1031,1139534415078260870),(1033,262463237744553761983627837444),(1035,3837377668281373466665),(1037,262463237818372264577114382342),(1039,125909182619784),(1041,8523395679932774531204),(1042,1031448024222597253),(1046,1044962122311188649),(1052,896324638145159302),(1059,68723436593188),(1065,110621398499214129143373902),(1070,53330676531248),(1074,4362584112),(1078,1139534415213011140),(1080,572024229798355023),(1082,104465954152598),(1083,572025880072405054),(1084,1139536614974103716),(1085,68725181653069),(1086,53332421566496),(1087,51682885394454),(1088,990909030104211589),(1089,6174728277),(1090,69827377725500),(1091,123709488226454),(1092,972894631594729605),(1093,4362510386),(1095,1067452076055625780),(1096,1067469668241670228),(1097,1134995625105686592),(1098,1148557009576755388),(1099,69825498636373),(1100,70125372265940914912419872),(1101,66498004196050638557839424),(1102,140203706269883),(1103,1139515167785967718),(1104,810728206268530693),(1105,1148541614803321025),(1106,140203236507820),(1107,140200081932438),(1108,1031445275242807444),(1109,1135030814108885116),(1110,1040450823283663017),(1111,1139544861513105604),(1112,569520428118585573869822156969),(1113,1040450275608510614),(1114,572025880072536158),(1115,1013428677844287638),(1116,572022031244836947),(1117,118210855846020),(1118,6510256196),(1119,9003024536647971258573),(1120,572025880072536126),(1121,1148557009576886460),(1122,122060287959175),(1123,38387305919405100567642144),(1124,69827377872958),(1125,106115355779241),(1126,2576168108166656024956687278940204),(1127,105007722922016),(1128,1071984270032773325),(1129,139103590645948),(1130,9335178522162772082772),(1131,139104663273524),(1132,572013783364001814),(1133,262470492037476332793191841836),(1134,1148557008570138820),(1135,140203773083820),(1137,118211594469471),(1138,9002970478057333629075),(1139,1139536612960215093),(1140,101167016362047),(1141,1139548159443738805),(1142,140203236311206),(1144,5839167556),(1145,9408969986663807099028),(1146,9335151500565008490670),(1147,105015844151461),(1148,118761685926023),(1149,15369609380),(1150,1071984270166769833),(1151,855785096015585430),(1152,17114325164),(1153,1139510222869659712),(1154,468430992873914404),(1155,262473816140708872359621541894),(1156,140203303493808),(1157,5172564151738129653347540500496454),(1158,9335052421375286984858),(1159,9335065933273479381197),(1160,46733808074805),(1161,1144045712428294318),(1162,139104060407987),(1163,70124486732196270763475077),(1164,1139538263033618601),(1165,572008835561537558),(1166,8560158546095726968968),(1167,869295894495019144),(1168,55529364168745),(1169,1044953873959886940),(1170,121504424476732),(1171,7822068051783042080809),(1172,1044961022799683748),(1173,9003029041896664555698),(1174,5570527285),(1175,13540387581146570522690),(1176,140204713033950),(1177,1008928926910283980),(1178,2150190453584585897409895756611588),(1179,139100905971886),(1180,9335065932723052249140),(1181,68727664812097),(1182,8449568166842102784136),(1183,103912238432364),(1184,572010484829143110),(1185,124807321944214),(1186,468429892288651341),(1187,1098979476296089748),(1188,1126034062429536443),(1189,604186074354943536038968729682),(1190,3837377660034230853670),(1191,7969885260327395508256),(1192,1139534415213011077),(1193,69827377856604),(1194,6644473924),(1195,104466155503782),(1196,6510256210),(1197,1148557005885448361),(1198,130857454665901),(1199,9298230997419579539660),(1200,140204578291884),(1201,114905475416096),(1202,130300517498972),(1203,50583239565348),(1204,103912238432348),(1205,22542136033297),(1206,9003029041897000100018),(1207,68725651284021),(1208,314473646569875856253933592620),(1209,1237024),(1210,563017029805252677),(1211,1148519071996018838),(1212,1098981675520925860),(1213,1122369),(1214,604184562976222497390690885782),(1215,77077581330138582339649705),(1216,860257356004376686),(1217,4516061533593977851806283570440522258583142406),(1218,68726725247061),(1219,563007134804615245),(1220,1318920),(1221,106115557138606),(1222,68725651431484),(1223,563000536661000252),(1224,1122336),(1225,46733808017444),(1226,3837377666631099293701),(1227,6308945987),(1228,8412679160296561352741),(1229,6510329948),(1230,454899300049502253),(1231,140203706245310),(1232,68725987065921),(1233,98966181019700),(1234,1126004373065261210),(1235,140204713033918),(1236,14160724053),(1237,8560320698775009263749),(1238,15503843504),(1239,68725651243059),(1240,68725651243061),(1241,104465953898547),(1242,626455997522545502666789036038),(1243,1126034062429560979),(1244,680108420758126662),(1245,1040437078246555688),(1246,53330676514864),(1247,1139544861982818523),(1248,999917878962200726),(1249,292766963879641105),(1250,47834460635158),(1251,623995531359238163929329189012),(1252,1013431975908450337),(1253,1842020080779714564),(1254,9003024536098215329940),(1255,4362567728),(1256,8389140528),(1258,1013428676703101064),(1259,8389320789),(1260,56631627399206),(1261,17282012711237326575327518455906025508),(1262,936844940499099784),(1263,8389304402),(1264,1026938924687958057),(1265,8302007728900404797638),(1266,117110136447109),(1267,972895730300788883),(1268,118761685827731),(1269,1148555359034204353),(1270,869298644079460476),(1271,17114808545),(1272,4353927054535982620710),(1273,1004420927289540672),(1274,69827377668156),(1275,73752887558569537844977832),(1276,314470321470415540720478142508),(1277,1071984270167023791),(1278,9372008966515296960686),(1279,1013430876934611104),(1280,1139534415280054432),(1281,106115490054304),(1282,1013428677844271264),(1283,1013428677844263072),(1284,571996608583544968053508464702),(1285,968382777911902293),(1286,972894630654935133),(1287,76472823222879346142552160),(1288,1139538264174731440),(1289,1040435979876712623),(1290,8818075149170713051206),(1292,121504558719036),(1293,69827377741886),(1294,1148524020201046182),(1295,123709958054101),(1296,846777897163235461),(1297,139105000005820),(1298,51682885672982),(1300,9408852906269715513494),(1301,15101255815),(1302,12953493664),(1303,1040432680938946695),(1304,869295895300382880),(1305,77078245228254560880230534),(1306,8449437547608159715461),(1307,1139510222869659781),(1308,73751596286481079238762665),(1309,101167217893526),(1310,9335183005970720981142),(1311,574469467454411868849589379154),(1312,1076487319165960318),(1313,9408852906269715611798),(1314,532502),(1315,101167016493119),(1316,1148519072197345430),(1317,468430992873930790),(1318,140200686035094),(1319,1071978770998018193),(1320,1148557005885472949),(1321,140203236270257),(1322,959375034069352613),(1323,60480052568102),(1324,1040455223477338247),(1325,1013416031379914924),(1326,1099005867797004493),(1327,139101174472878),(1328,140203706007731),(1329,1071984270167023814),(1330,106115020144790),(1331,140202632265900),(1332,1135033556780195901),(1333,9261364533069014925476),(1334,9335115476717939490980),(1335,140204511576236),(1336,56631627014151),(1337,101166815166614),(1338,140200686092433),(1339,1013430876934693071),(1340,76473561128660095622021288),(1341,454896551270432809),(1342,139101174309024),(1343,1139534413736378513),(1344,631425892748054818359301906496),(1345,11140603957),(1346,1098996520874180756),(1347,7969961829224419688456),(1348,532488),(1349,9002857885867424759941),(1350,1747442840008957956),(1351,32039670540121858879045636),(1352,743151119899574340),(1353,33551602663459632861003820),(1354,140204712902846),(1355,9335047913926496256052),(1356,269902968788186869195566759980),(1357,7933045805483725848723),(1358,563009883046584356),(1360,53332018855968),(1361,118210453504178),(1362,14429986997),(1363,68726724984883),(1364,6789077394807375437856),(1365,69825498669088),(1366,572010485097603104),(1367,140204712845502),(1368,1098984424568430756),(1369,495453140528414790),(1370,1013430876732915857),(1371,140204712902849),(1372,140204712845505),(1373,9261094269805526958174),(1374,106115490029744),(1375,468429889805295621),(1376,35737148137504),(1378,122060287959250),(1379,71335183682459998453629124),(1380,9408979025752925774012),(1381,1139529467276443853),(1382,981897982156210240),(1383,1144034165945630846),(1384,14831755346),(1385,1148524020469465248),(1386,869298094323663008),(1387,106115624247446),(1388,68725651152941),(1389,1031448024491663570),(1390,122060220833942),(1392,17114521813),(1393,9371914346387263750270),(1394,563003285440167968),(1395,16912310332),(1396,139103321989289),(1397,8389484636),(1398,68726724976693),(1399,4353900032388327940143),(1400,972895730300346391),(1401,68725651284027),(1402,8389361723),(1403,572024230804594735),(1404,68725986992195),(1405,572022030170726447),(1406,1148548762098712766),(1407,140204712902837),(1408,571992889958408224),(1409,752158315127275528),(1410,2751725585),(1411,1098981675319459988),(1412,139103590383803),(1413,101166815191190),(1414,5132014198391907843783021036896309),(1415,563017030409265229),(1417,14905446628855839596585),(1418,32038895664264827462058000),(1419,32039854998555396720312336),(1420,106115624304785),(1421,127008492937429),(1422,17114833127),(1423,1148557005348479124),(1424,127008023158934),(1425,7969961822620572418080),(1426,17114833118),(1427,1040450275608494216),(1428,108312969494662),(1429,15053034108739421585474),(1430,32038858743756181790359570),(1431,139104127238318),(1432,69825297129531),(1433,138553499295951),(1434,1135025313731870844),(1435,76170185763930494244798588),(1436,2751725573),(1437,125908511531215),(1438,1148544911526002863),(1439,486445391383175204),(1440,1148547662855405744),(1441,32040260876468462655946756),(1442,129757741392005),(1443,35667149065323536439697440),(1444,1139544861982556347),(1445,968379481457655872),(1446,127558852821167),(1447,104465551245351),(1449,1148545463832150192),(1450,486445941273698372),(1452,1148524020469465257),(1453,981902929958592644),(1454,53332488609824),(1455,118210252128422),(1456,59380540940324),(1457,2751725575),(1459,139103590424764),(1460,4575283464424686755886),(1461,69826908086366),(1462,572022031244877918),(1463,123709823836367),(1464,1071986469256954001),(1465,17614319628469840621752187167046950918),(1466,9408911461862038290630),(1467,1071984270166999255),(1468,140203236540631),(1469,69827377520690),(1470,122408425186410819356295234),(1471,1026940575633997924),(1472,50583239319571),(1473,119688342092277903713206338),(1474,127558852665510),(1475,1022439175633813654),(1476,140202162454706),(1477,6789203542329541845093),(1478,121502545199136),(1479,563003284902903825),(1480,12953534641),(1481,139104060407869),(1482,1139544859096817833),(1483,8117526774614909689990),(1484,463926291520102436),(1485,8560262142083711697029),(1486,562985690770808864),(1487,70126110225840185393381574),(1488,73752444949314404689027219),(1489,727944410248868925175312482310),(1490,140202162454709),(1491,8043739796120914100288),(1492,140204712829133),(1494,127005942497455),(1495,292185285143143903719556767776),(1496,14227832899),(1497,1468220762757849127),(1498,4021840609817492029444),(1499,4353900032388126875727),(1501,855785096216961193),(1502,140203236450473),(1503,70124486754715918167769221),(1504,55531511914501),(1505,5172564151737207253092909745405990),(1506,563017030878896181),(1507,1747456585514975276),(1508,1035950524204638342),(1509,1004367593928802374),(1510,76472860080327700821737505),(1511,140204712960220),(1512,139101174431904),(1513,121508719468666),(1514,1044961020786016365),(1515,1044961021591658672),(1516,9408979022450968215736),(1517,126459138875433),(1518,127558852665520),(1522,572025878461734974),(1523,121504558489687),(1524,972895731307823254),(1525,1148541065248735328),(1526,1139516821214765225),(1528,563003285440069692),(1529,6510329941),(1530,53198824209243672341971077),(1531,76773910803985302521897000),(1532,123314344747336099095494722),(1533,1035925232349929606),(1534,1139540463198052540),(1535,129757943177392),(1536,563000535318634528),(1537,123709958062240),(1538,123709958054048),(1539,696387),(1540,9224471042172816867506),(1541,140204712829024),(1542,9003002018649834406021),(1543,794646),(1544,6510313552),(1545,76473118420332916683481170),(1546,572010484829167681),(1547,140202632265903),(1548,123709958095063),(1549,1013431976714305681),(1550,15503999183),(1551,1148545463832297679),(1552,55529833930793),(1553,140204511650014),(1554,69825498636355),(1555,53330676531260),(1556,68723839320096),(1557,140202833731774),(1558,1031443076219551892),(1559,959366236768223379),(1560,70126147096801536703266948),(1561,1135030815786934396),(1563,76473118393303624419164336),(1564,8389042226),(1565,140204713033900),(1566,972895731106570390),(1567,436884902143926289),(1568,1148541614534819985),(1569,999917878962176135),(1570,1139538264443338916),(1571,1013428677844287686),(1572,1013430876934635615),(1573,2515276312909971341079932716826660),(1574,139102651064525),(1576,139105000005852),(1577,1736771),(1578,4362584124),(1579,8389140542),(1580,463926291520200745),(1581,1062977069368484009),(1582,1139536614303375508),(1583,9408852908468806017232),(1584,35738154827793),(1585,55528894382085),(1586,1071986467646464175),(1587,1013430876934627488),(1588,1148555359436939483),(1589,140201759989950),(1590,67103352950441143683924100),(1591,468430988847120391),(1592,626466879183592093268825456820),(1593,1071984270166909094),(1594,562985691106394148),(1595,1062977069368320145),(1596,1062977069435707568),(1597,1026943871617933408),(1599,1062977070777794597),(1600,76472860084838447074058366),(1602,999919528296767638),(1604,1044958823105200264),(1605,35738289086496),(1606,140199679279254),(1607,9335178535359059845294),(1608,104464745938995),(1609,57430101426334379604197458),(1610,104465954054279),(1611,6161744002556537618502),(1612,8117540287062857785477),(1613,9224471041622993944754),(1614,139102986346670),(1615,9334520931189858410537),(1616,1139531116745236676),(1617,9335178535360133562461),(1618,869295895099072681),(1619,2990417),(1620,4027015221),(1621,4362559541),(1622,139101979844796),(1624,1318934),(1625,64877025083411),(1626,123709958095008),(1627,9408979022453182972082),(1628,139102986346669),(1629,70126147164368727669645445),(1630,123709958095061),(1631,531476438915366931),(1632,1144039660952993897),(1633,563017029469773901),(1634,10773348927599706152964),(1635,53332488618001),(1636,1134986277444886544),(1637,110016824845891427021455428),(1638,981897982155816976),(1639,382838957232398341),(1640,1013431976378917014),(1641,138548599619708),(1642,32947139744644019507281964),(1643,2576128491667288936085707345477676),(1644,1022438075987951764),(1645,16912310364),(1646,1071984268623061157),(1647,127005539819670),(1648,32038674249289998237229062),(1649,1008926177124515936),(1650,139104194724045),(1651,262474421489161483201370275844),(1652,122060287959187),(1653,1139538264443191472),(1654,1139536612759666865),(1655,55528894382121),(1656,8560118009301034123397),(1657,17047535735),(1658,1144013269787967548),(1659,105565801316527),(1660,104465752727718),(1661,1098981675319500964),(1662,119687567288493311217205314),(1663,572010485097619518),(1664,129757943013552),(1665,68725181481013),(1666,1148555359906676908),(1667,8117540287063663362181),(1668,15503843494),(1669,8117526774614708363397),(1670,468429893160902701),(1671,134702926594214),(1672,68725986992210),(1673,139103590686896),(1674,1463728156904374316),(1675,3689691127350883926025),(1676,2150190453584401461496005454520324),(1677,1013431976244936864),(1678,1099008066820260036),(1679,104465954127911),(1680,8302025743299115614368),(1681,122060287959238),(1682,864795593335423126),(1684,140204712779965),(1685,1319612968828518444),(1686,38085258972469627871150124),(1687,563003285440045109),(1688,69827377856572),(1689,21104030009139818081447655068085469228),(1690,125906699329705),(1691,1071983718196207782),(1692,140202833838225),(1694,73753182891143743202107565),(1695,123709958095041),(1696,2398346974699693801481),(1697,3837377684775725506565),(1698,463926292795170823),(1699,32040260759363875550642182),(1700,68725987008597),(1701,8389402718),(1702,563017030409134125),(1703,53331683287072),(1705,12685041717),(1706,14905541226988472623148),(1707,32038969460250520578236422),(1708,1044958823105216708),(1710,4538430527368699109414),(1711,53332488618049),(1712,4353900032388126728239),(1713,53332622876689),(1715,103910358917182),(1716,53332018733109),(1717,9335115478367811158180),(1718,5838807047),(1719,1040455223477846212),(1720,4362412037),(1723,17114833121),(1724,468412297619251205),(1725,262473513614020486333089488900),(1726,59380406329385),(1727,110016824845891426551504937),(1728,110621361574201334557949990),(1729,4353873005292334759986),(1730,51130847756321),(1731,129757741711536),(1732,4686036009552672604239),(1733,76472970796820940098805928),(1734,116011228922022),(1735,68726725025851),(1736,1315893708569132548068715563213403113769811972),(1737,130298906320937),(1738,1139527266910773394),(1739,1319609671501783044),(1740,3689691126247949647876),(1741,5132053815797784654234915712122974),(1742,139103590547632),(1743,7084364967106554347584),(1744,9297974255951700541564),(1745,68726724984891),(1746,1044962122311188615),(1747,436899746557763616),(1748,722988418703555085364703068164),(1749,8389304373),(1750,869295895099048086),(1751,105564390883361),(1752,17114456236),(1753,9335065932723455115348),(1754,810717210481524788),(1755,4362510372),(1756,55529699713065),(1757,140203236565190),(1758,1139536058506838112),(1759,262474119626695511910847709250),(1760,2576128482901765028581510140182532),(1761,139103590449316),(1762,30226281806182569916547076),(1763,3557138473),(1764,140204511649982),(1765,35667370430758767548555305),(1766,140204511576257),(1767,1139532763663155307),(1768,663558832861343970122931503108),(1769,8191165085937522180148),(1770,127008962683044),(1771,1099008066954502340),(1772,17114456257),(1773,981897982156111924),(1774,104465954029703),(1775,69827377356839),(1776,1135026966690889852),(1777,1035947774888738918),(1778,140200082030758),(1779,12953395360),(1780,1008905278819311668),(1781,869298644079419559),(1782,9003056068993060544676),(1783,1099004218327802025),(1784,125907236135081),(1785,1148519071593341078),(1786,17114579116),(1788,1139548159443640494),(1789,1148557008100360373),(1791,15089828501747421814793),(1792,563000534983155748),(1793,1044962118687047830),(1794,14905446628856040955950),(1795,125354460086372),(1796,30225949706237499448532996),(1797,9298194932881452474438),(1798,130856984641705),(1800,129757473013929),(1801,17614319673037797840691154200448786438),(1802,247613700556306164502466019334),(1805,1139538264443289805),(1806,32988905676805),(1807,12483698857),(1808,837762450564874376),(1812,1564844),(1813,9335115474518043795645),(1814,797194311400980488),(1815,1139534415481471184),(1816,140204712779966),(1817,6509895697),(1818,12684009508),(1819,572010484829044787),(1820,140204713025767),(1821,139103590645979),(1822,139103322152982),(1824,15101075637),(1825,1148557008301629621),(1826,70124818818631641123307656),(1828,1139544860908855470),(1830,335889),(1831,1026919682362122292),(1832,9335061429123894853728),(1833,869295895099048102),(1834,76473007708334482619965536),(1835,125353990062121),(1836,106115624304809),(1837,1013431972687159378),(1838,139103322153167),(1839,3689713644246086500356),(1840,98966181159044),(1841,1013432525530955909),(1842,129757942767783),(1843,1044962118687047703),(1844,1013431976714739917),(1845,604186074354943536044875063464),(1846,9335079442971306139816),(1847,1139548710005170348),(1848,1139516821281775783),(1849,123709823844559),(1850,127005942448278),(1851,4362412049),(1852,17114832991),(1853,140204712755296),(1854,2576128490155799620174094575067180),(1855,76775497444674020832575662),(1858,2150158270771006118239079124811820),(1860,69827377872990),(1861,140204712845493),(1862,127557241798831),(1863,2150158271677774314969486728437766),(1865,626466576952128178013760749668),(1866,123709689569413),(1867,76473560930495114478198953),(1868,8560226107788530868359),(1869,1044949476048404489),(1872,76473118208637345113211016),(1874,127005741096983),(1875,126459139391593),(1876,1035951070872674400),(1879,1144040760464621673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c2156c2ad07a9 0x26c6a746099cf2 0x1824437882b055a 0x144c28a82d70326) (w 0x26e24b80f10a1e 0x143404d8b250fe9 0x21a204dc0f10a2a 0x143428a809b164a)) (q (w 0x32da04dc25101e2 0x34d4356847d0ada 0xa5c129895b04ee 0x2922078c6850cc2) (w 0x33414b8a3b1d2e 0xb5c04d82ad81d2 0xb9c5f644978cc2 0x2ce14b80b28c13))) (q (q (w 0x174c0df806101cd 0x24dc70f818101cf 0x1824059829705c6 0x39c11788f48e3f) (w 0x1adc0608775030a 0x198430480b30e3e 0xb5c04d89e5052e 0x24da059c54d09b2)) (q (w 0xaf461382f511fe 0x28f435640e7852e 0xa5c073897902ba 0x1364066871f8cc2) (w 0xb5c059854d01d2 0x3043c040b38136 0x202c4f2890307ce 0x174449440f181e2)))) (q (q (q (w 0x165e06a859687cf 0xf74399ce291929 0x25e456780c102ba 0x39c27f85070d6e) (w 0xa5c4f285970e3e 0x2cc28a80f1092e 0x165404d82d70cc2 0x3c6480828a81cf)) (q (w 0xab443485970131 0x19844f280b30a2a 0x494073809b05ae 0x2ce732891e8137) (w 0x19bc2478683118d 0x8ec02440e78a2a 0x3444c1877d10a6 0x50c074854f07da))) (q (q (w 0x12637885150cde 0x8ee40185b91001 0x47c28a808f01cd 0xa641848bd10856) (w 0x26c16b866f0476 0xa2c7388b6681cf 0x2f3a156c299060e 0x4940a243099502)) (q (w 0x1fdc40283091016 0x85c2c48659055a 0x39c2f883731be2 0x26c2db82d70cc2) (w 0x18241be880a81cf 0x88404d85b704a2 0xd72073c2d701ce 0x242423182178032))))) (q (q (q (q (w 0x61413f81ad196e 0x2ea43308685136e 0xab40668aa8855b 0xb5c1668a8301d2) (w 0x15dc098856d0b6e 0x512156c0e70136 0x10ac28a8b6b184a 0x26c098866f055a)) (q (w 0x11f4356414581ce 0x1a144ad8cb7163e 0x1302156c2530cc2 0xa5c0c081850e4a) (w 0x381c147430993ca 0x94c4f282970612 0x207443180488613 0xab421583090b72))) (q (q (w 0xb5c2b68131028a 0x982024c0e70136 0x1cd431681df0c06 0x10bc10e8afb1aaa) (w 0xcdc19983d50e9a 0x21f4378854f07da 0x2dac612812b059a 0xd7a0a2c66f0a2a)) (q (w 0x13fc694801f003a 0x19845e788c31752 0x36dc3fa42618be2 0x250c0d48292855b) (w 0x38a44d183098cb2 0x5160a382ad028a 0x19443308e350d61 0x11f606d835e855b)))) (q (q (q (w 0x370c2c482610289 0x19841b98b451be2 0x17c4073809b0b6e 0x6e2073c2d70092) (w 0xb8c49b8e1f0302 0x39c14b81651a6a 0x26c2db82d70092 0x188a073c2510093)) (q (w 0x123204cc09901b6 0x130445681830752 0x26423280c11d42 0x39c4f282970cc2) (w 0xb5c024809b0b6e 0x2660668c0e8093 0x1bfc36988210db9 0x92c12680d102b2))) (q (q (w 0x3a416582670402 0xb3419b833304c6 0x39e70e80ee8137 0x1f7a04dc2cd0136) (w 0x1b7a0a2c80101f6 0xbdc58982618e1a 0xb5e0918333066e 0xea63ee86a31129)) (q (w 0x123e3c780fb0f39 0x1f1a24bcd3d0fb1 0x4e40a246098272 0x140c3d58ea70c12) (w 0x17345634145805a 0x2b32351c5f106e6 0x3e47398e2f1596 0x51465c8a79193a)))))) (q (q (q (q (q (w 0x1a8c281866f0cc2 0x124c01684b7089a 0x140c33083a881f3 0x17dc58641458f8a) (w 0x2aec7398e2f0d52 0x51414e8e3d019a 0x113425b86610f8a 0xc942818cbd0a1a)) (q (w 0x3ec6de41458cde 0x123a07dc6911b6a 0xaf419b8227026e 0x33407d8abb0d5a) (w 0x19840a2829d1c7a 0x1eac08f80490cde 0xc942818cbd0a1a 0x140c330833a81f7))) (q (q (w 0x38bc1524145896e 0x245bf433b9ce6 0x23c3418e731c5e 0x51419d81131602) (w 0x3e419280fb1c86 0x47c28686a31d4e 0x12dc22687ab197a 0x19bc249802d0a06)) (q (w 0xdc0b740098092 0x3e609b8c66806f 0x3ee1e380530779 0xa4a089c11f1609) (w 0x4e43d5433b81b6 0x18cc35385488753 0x283c72885d30876 0x12400487ff0482)))) (q (q (q (w 0x123c28183a8891f 0x38bc7398acc8a93 0x140c0a2844d096e 0x1e6a247c48f0a92) (w 0x397464045498242 0x12460588568d47 0xe1c31f8b728d4f 0xbdc4f883110d7a)) (q (w 0x29c470946ff85f2 0x19bc2cd849b0932 0xe1c0bf8ce08e3f 0xbdc35d89f10622) (w 0x304260417f85f2 0x325413e878711fe 0x351a392c29713ca 0x1bfc38f85a3070e))) (q (q (w 0xbe439287e902fe 0x64c33782f505ee 0x1242b38851102a 0x29c4067881282ff) (w 0x18e448d8607133a 0x322a3cac6c31662 0x318c3ca47d98246 0xc7434047958c72)) (q (w 0x1fa2340c6610e4a 0x1a9c0bf86810fb2 0x131a0bfc049109a 0x5142268cbd0922) (w 0x3974281825d096e 0x12dc2488cbc898f 0x140c26386a30fea 0x24247817f1cba))))) (q (q (q (q (w 0x117c4ce8dc08923 0xf92263c49d10fe 0xe1c26380cf0dbe 0x2dac37f871f0b46) (w 0xbe417b85670cde 0x714624899687cb 0xbcc1f244c7889a 0x1eac286811f011e)) (q (w 0x23e2b3866f197a 0xf963378b6b0f29 0x97c323849501d1 0xafc35689db0cee) (w 0xcd41998aef057a 0x333212fc5670cde 0x1b5c2af844b055e 0x97c08f812d1836))) (q (q (w 0xf94286851b0a32 0x97428183250cc2 0x23e28184c7011e 0x1acc14b88ff099d) (w 0x113465e80cd1232 0x140c71e85d3028a 0x874706425f85ea 0x47c36183350c06)) (q (w 0x97c65e87ab0a1a 0x5fc2818193011e 0x23e24784910012 0x5142268e731d25) (w 0x23c12fc503096e 0x23e247800902fe 0x23c39b85b904bd 0xe1c24d408f8092)))) (q (q (q (w 0x117c65f417f81a2 0xabe0c2878684bf 0x26a15fc7330f01 0xe1e0c9809b8246) (w 0x140c176c2ed18a1 0x2b6c32b83e687cb 0x31e472a448f82ca 0x173c2f8824118b6)) (q (w 0xe1a248c0490ffe 0x124624883878ade 0x12424886810fd1 0x23e004808f07ca) (w 0x1244278ae90011 0x35dc43443e5811e 0x1246024808f109e 0x3a417c80d1120d))) (q (q (w 0x125609187d9059a 0x124442c8863103a 0x124604783e51006 0x3040ae87330f09) (w 0x2c2c49b84c119f6 0x198406689e5052e 0x200c24887ed148a 0x1246047800907ca)) (q (w 0xf9440183870011 0x1fb21c3c08f0922 0x242488387091e 0x124047884f0a06) (w 0x23e18289a48013 0xb21c3c2510011 0xb61c380490d02 0x12632b85cb0311))))))) (q (q (q (q (q (q (w 0x436149810d0435 0x32740c68e671c79 0xe1c00485c71972 0xcea004c02d0a06) (w 0x76464e402d831e 0x86e0c38cf88313 0x211219dc12301d9 0x1f5c4378863177a)) (q (w 0x14ac25a84a6870f 0x16b40eb81da87cb 0x1944345868d169a 0xc3c3068a530d96) (w 0x13a420d8836891f 0x12464358cdb09b2 0x227c43582d515cd 0x2934260c321100a))) (q (q (w 0x130443744c790de 0x216c0a785828983 0x218c260848f0b82 0x172c2d844c190de) (w 0x27442d44cf872a 0x160e422886f10c6 0x218c43785c9091d 0x2f14110886a8d03)) (q (w 0x13043eb8681100a 0x218c43785db0baa 0x160c2df83868443 0x1fbc06f84c6870f) (w 0x88642283870442 0x290a1c3c5bd1565 0x196c5c444c181be 0x2112260c4b50982)))) (q (q (q (w 0x30c51a44c781be 0x24ec175886a8b07 0x199c402816b12f2 0x1a062ed8a4d1492) (w 0x21bc402830f17b1 0x1a9e2db83288d47 0x1a9c2cf81771505 0x124432f86a30262)) (q (w 0x17642eb86810fde 0x229a340c86f0cda 0x2d840a787d7038e 0x1a8e2dc866d0baa) (w 0x1a8c3f782531715 0x175c263868110b6 0x21bc11084c110a2 0x13a434e44c1908a))) (q (q (w 0x6400f8760898f 0x13c466d4681803a 0x373c14e46a390d6 0x10d42a7850d156e) (w 0x1d740be81931c66 0xe243a587470e22 0xf3c2ce859f0096 0x17642eb83cb039a)) (q (w 0x884437866d0d46 0xca4402417d8982 0x16e43eb885b0532 0x1a8c0be85b70b7a) (w 0x5f6260822110de 0x5f4098853f06a9 0x5f6422886f0d46 0x16f42ce838107c9))))) (q (q (q (q (w 0x27ac3eb86530cda 0xd562ec85d70532 0x141400e80190ec1 0x290c642864d191e) (w 0x14ac54a868519d2 0x1a8e25a88508797 0x2a54212831f0795 0xc7e514852b1262)) (q (w 0x175c14b83870fad 0x2f143f743cb8bb2 0xe0418f886b0796 0x176c2ea86a31452) (w 0xc7e4288355100a 0xd5623084b1094d 0x13040be80df063d 0x5f6110886f108a))) (q (q (w 0x8863f78bc51009 0xc7e17a850d0d85 0x1eb21e5c50d16d5 0xf2a260c5d90bae) (w 0x33407543cb8cd6 0x1a9e06f88868d47 0x183c53146d7908a 0x1c461ca88628dff)) (q (w 0x196c14981770b4e 0x37c25684a90702 0x17642eb88c905ea 0x1da238fc86b0cd6) (w 0xf3c28e82fb0e6a 0x7361e981cd039e 0x21140be84b50e3d 0xbee25a8ce8839f)))) (q (q (q (w 0xbc0c080ff0515 0x1d845458a37126e 0x94c14b87af05f6 0x141434040ff8cc6) (w 0x63464e42fb89fa 0x176c35f82f50526 0xf3e129866b0bae 0x13040bb89810525)) (q (w 0x175c2ed83cf10c6 0x1f5c06f82530cd6 0xa3207fc2fb01fe 0x216c14e85f1122a) (w 0x1fbc2ea81931afa 0x10437b43cf864a 0x734124888a87a7 0x1a0c2eb85db0d7e))) (q (q (w 0x1b5c0e780ff0fde 0x21140be866b0d6a 0x12d44ea46818a8a 0x61c43185a70702) (w 0xa3414981af02ee 0x7341e787d70d02 0x37c35f868305ea 0x175c2ed866b01fe)) (q (w 0x5f42a286b50bb2 0x1b5c0e782fb108a 0x1d8207fc17d0796 0xa320d7c0d901c2) (w 0x176c35f82f501be 0x2d6c25541cd8bae 0x313425984ff035e 0x6be230841b0f7a)))))) (q (q (q (q (q (w 0xe546098455095d 0x20dc0bb84c110c6 0x12440d785cd0526 0x14343eb800f01be) (w 0x1afc341829705ea 0x21142eb85db039a 0x214433582530d6a 0x12bc2608710835f)) (q (w 0x734148865b02ee 0x175c2ed86bf05ea 0x1ad434180df0a1a 0x1f405241cf8cd6) (w 0x8c40ed83b30756 0x96425784a90ec2 0x1d5a03ec65b04b6 0x1f414981910b86))) (q (q (w 0x46c045808d14be 0x12440e7829d026a 0x38cc6be87a110b6 0x1afc17a85d50fae) (w 0x37c28685d70bb6 0x1fbc33586b50d06 0xe045c3887880fb 0x218c2dc85a710b6)) (q (w 0x5dc0c381c70352 0x1bda0d4c5d90bae 0x994323802708b6 0x1040d482930492) (w 0x2f1407480ef10d6 0x175414c88050262 0x1afc17a88210bb2 0x2b7441b85d70bb6)))) (q (q (q (w 0x1ad434180df0a1a 0x6bc03e87ef0cd6 0x21140be80ff10a2 0x218c1c085a68353) (w 0x196c0bb8187095e 0x1f40d481cd0522 0x176c35f82f50bb2 0x1a0c06f850d0bae)) (q (w 0x5f433586b5035e 0x1f642280ff10a2 0x2f120bec92d08e5 0x13ec2ad41a98bca) (w 0x15942c541af8a4e 0x71e0d0859f028e 0x215441d881f10bd 0x73e1fa85ec839b))) (q (q (w 0x2edc20686410931 0x296c16f8b9085f7 0x156216fca311406 0x1ff21d5c4fd089a) (w 0x23fa1e5c7fb0012 0x314442043cf8532 0xeac25b882e8923 0x48460d87968983)) (q (w 0x13f465a45a7823e 0xb346a0809a8d03 0x1a0409c87fb092a 0x169c0778d77107a) (w 0x2441b880d0fca 0x2eea24ac4fd0982 0x1f3414b82531c52 0x1ab449b82eb00d6))))) (q (q (q (q (w 0x1a1c27e86910202 0x2a2400481370f2e 0x125447583cb196a 0x12d4260868709fa) (w 0xf4c07744958756 0x9340158123148a 0xaf4131891104ce 0x2cba1e9c1191022)) (q (w 0x128432684d701ee 0x37e43f383d30d5a 0x3ba1e9c1190d0e 0x13f41e944c18082) (w 0x34fc3fe43d3892a 0x125408c84fd07a6 0xa721e9c3ab096a 0xa340c0821307c2))) (q (q (w 0x3a21f0c31d0526 0x42460d87990242 0x135c25a83e1019a 0x1a1c326864f0cc6) (w 0x125408c83ab09fa 0x93470a45a787a6 0x4e467b46818c8a 0x1ff2341c6ad196a)) (q (w 0x37c34188eb148a 0x15b2341c119019a 0x47426a865d18a2 0x94c1498cdf0426) (w 0xf4c2d38683063a 0xc7634384fd092a 0x92425a82630fcd 0xaf408c831d07c2)))) (q (q (q (w 0xf4c2d386830d5a 0x1a1c27e83ab092a 0xf4e02e8292863b 0x1f9a18ec5230639) (w 0x3921f0c7e50232 0x14946e640e5819a 0x197c4da86ac89ab 0x3bc03282711082)) (q (w 0x169e47587e71022 0x306a248c5bf0921 0x169c09087990a4e 0x124634384fd0922) (w 0x124224ac5270929 0xc7453e87cf01fe 0x46424a40ff8272 0x34644a640ff81fe))) (q (q (w 0xaf41a4821d157e 0x9946e38835061a 0x9740a7825104ce 0x1f342df8837101a) (w 0xa541a644918012 0x243f245a794fa 0x124624888328d07 0x29f42d386830012)) (q (w 0x288c2f88e2a8daf 0x1b5c62886d71b66 0x2e4468946d78012 0x124236bc6d70d12) (w 0x1b5c2d3868314fa 0x3652248c1390012 0x140c2a9882f19d2 0x7cc2d38d8b0aae)))))))) (q (q (q (q (q (q (q (w 0x9c22a9c491052a 0xe3c25345578b7e 0x1f3c2ab88408b4f 0x27a41ac46838fce) (w 0x254462688f916b6 0x3fc23084b110da 0x20ca341c5030d06 0x47c59c45578aae)) (q (w 0x1dc439f8369180a 0x12d42b046d79afe 0x15fc1fa86d68e23 0x53c6be8cef0c86) (w 0x1e5a36bc5290b7e 0x33408f813b12d6 0x1c7e21c88870ac2 0x1f942ab86d71b65))) (q (q (w 0x1a0c41787cd1066 0x155e24885530d22 0x12d46d985290e3d 0x17f419f84a08d07) (w 0x1a0c5b787931402 0xda19fc4b501fe 0x101c2508a6d05d2 0xde222836f0bfa)) (q (w 0x12d401b8a770f25 0x2f3407288868d07 0x1e5c03586831b66 0x1f3407f833f14fe) (w 0x155c2488553105e 0xd546748c6c81cb 0x12c44a88c710a52 0x194c24b433f88c2)))) (q (q (q (w 0x17f43548bfd0ca2 0xcfc72e83790eb2 0x155c32f80e50a06 0x2ba424880ff0aa6) (w 0xce447f8a5e81cb 0x44c3cc43398532 0xa540f98a7f069a 0x39408c8ae90f9e)) (q (w 0x21041228cea8227 0x367219fc5b70b7e 0x2d24118434d848a 0x113c1a64231867a) (w 0x1f3c077806b0f32 0xcf6072811915d2 0x259a1a6c66b1095 0x2ba419e899909b2))) (q (q (w 0x39408c81130fce 0xcfc19e884104e2 0x3bc0358799089e 0x44c3f38ae90f9e) (w 0x259a19ec0e50232 0x2b44536433f9b0a 0x244413183610c8a 0x197c1188349057a)) (q (w 0x47c19f81471332 0xc3408c81210f32 0x2ba4090879914fe 0x39408c81130fce) (w 0x17c44204231867a 0x1f9c57487cf1afa 0x46411885e50226 0x12d42d3411381ca))))) (q (q (q (q (w 0xd0425042318a52 0x33a4019835c867b 0x10e41c78231118a 0x259a19fc529096a) (w 0x141401b4341829e 0xd565828ccc806f 0x29dc11884d91351 0xd541524491896a)) (q (w 0x7cc01b83558922 0x3940898ae901fe 0x1e3a01bc13b023e 0x1824582879d04e2) (w 0xdc1aa85051cda 0x3fc192811f0276 0xde072811315d2 0x311a072c4b5140d))) (q (q (w 0x7c00c8b5b06ba 0xdc50080e5003a 0xde08984b501fe 0x378c1ac8b5b1add) (w 0x12d400e801f0032 0x17dc19e8a1083e7 0x7cc19ec5051402 0xd562db84b50b7a)) (q (w 0xcfc1aa833d0549 0x12d457480ff0b6e 0x210201bc0370226 0x1e4a07fc7cf0b7e) (w 0xeaa089c7590232 0x13245ad433d8a46 0x16b21aac9e715ba 0xd621d5c6190736)))) (q (q (q (w 0x1c5a248c0e101b2 0xa3224bcc0115e6 0x38a406f8293035a 0x154e2958a94835b) (w 0x3a407780411685 0xe4437f45579782 0x1a0e2f2869e8b4f 0x3d417846d7857a)) (q (w 0xa454740f5985e 0x3bc23b84730082 0x1142d146ff81d2 0x11653880ed0086) (w 0x1c7e234825b1535 0x1c961ad835d094d 0x2e42399c0070ff9 0x4b44e1473584b2))) (q (q (w 0x1da609c8de68ebb 0x51c31f81a90b19 0x6a6167826704c6 0x1e5608c80091061) (w 0x95614d898b04a9 0x1e8629d85351bb5 0xf863f3800907c1 0x52c59f81e30341)) (q (w 0xae615c851c8297 0x288a28ec4d90d3d 0x104446d47ab8d0a 0x1ebe22d84728f5b) (w 0x11ca3ecc50113fd 0x10445b647e3931a 0x13c44a948298b3e 0x167c5d9859c90a7)))))) (q (q (q (q (q (w 0x2236275896690f3 0x281244fc4e91309 0xaf43f148a78272 0x13ec2ae48ad89ee) (w 0x238606f8c8c918f 0x32da2eec44f0bb9 0xe22475c2530cc6 0x1d1c43c48ef8822)) (q (w 0x19a424348f59706 0x241e12e80c49207 0x26c248ac2530cb9 0x246e26c891985b6) (w 0x1dd219dc0cd0675 0xc4c178492d8246 0xf02178c2ab03a6 0x16450e493b8892))) (q (q (w 0x25461298295149a 0x256e2b38d61175d 0x74c0f681f713f9 0x25ae09c80a083ef) (w 0x30c24c0c03d1931 0x2b8a4c1cc2d06e6 0x9640ed499781ae 0x265c443499d9b5a)) (q (w 0x118445f84fb159e 0x2bc407449a38966 0x21ca4a7c125129e 0x2c41aa850705b6) (w 0x118413388f90f02 0xe5c4a743558966 0xd543fa80c10f02 0x19940a389a310ae)))) (q (q (q (w 0xe420d83730966 0x278a1aac83d0122 0x13ec00c439b8736 0x8c44a7c9810a02) (w 0x268e23084b1132e 0x215a4d4c2db1c01 0x5ca4d1c9a30132 0xd543ee8493001e)) (q (w 0x19844d48872936b 0x51c4c0848d09b2 0x26a601c803d08c2 0x26a24e1c12501dd) (w 0x26d44f087f50966 0x26a641e83550fba 0x11844a785290951 0x14a41ce494f8962))) (q (q (w 0x13ec0608acf0f02 0x19a4481848d0a02 0x12c4230894f02e6 0x208c5cc886882e7) (w 0x1f7443081470a5a 0x5cc01e83610962 0xd544d189a910ae 0x10ac4824173907a)) (q (w 0x11840a388b310d2 0xf44cb836110c2 0x27c08880a4873b 0xd54259839c813f) (w 0x2c466c4111907a 0x2b3c3c084cf0992 0x111c018804f0356 0x2c6c1de83c30876))))) (q (q (q (q (w 0x10ac2598b21072a 0x4bc077439d8b6e 0xef42268857099f 0x74c4898cdc929f) (w 0x26a63348ba09347 0xe541d789a302ea 0x1c43d38781129e 0x1184030803100ee)) (q (w 0x7dc0ba43af8ba6 0x38020fbc7811352 0x1fd426c873f0dd2 0x8c0b1898106d2) (w 0xc441fa820703ee 0x21cc2bf857d0b46 0x33cc56785671942 0xe541cb844710d2))) (q (q (w 0xf0c1e38381071e 0x51c43785d3075e 0x4441ce886108c2 0x44641e835502e6) (w 0x34b20b9c2db04cd 0x159c2d18311040e 0x20f4259811083ef 0x7ac0f183368223)) (q (w 0x3a408f8a2c840f 0x15ac2d84355819a 0xebe0a38172873b 0x1fd4425800910e6) (w 0x44441e83550dd3 0xd5439186e886ab 0x26a21aac111107a 0x12dc64446e988ca)))) (q (q (q (w 0x22a415e851c929f 0x260616a88728a3b 0xafe14b80c1057d 0xafc14b8597128d) (w 0x5740b187f50cd2 0x18c11449a38fea 0x1c4c36f872101a2 0xcdc19982010e36)) (q (w 0x26a6167826680c7 0x21cc0a387dd1346 0x268e405884b0012 0xda410282a71a29) (w 0x26d60d08331157e 0x1ce436e824f0da5 0x20ac4378d7106d2 0x444425866f008e))) (q (q (w 0x19141aa880b028e 0x15fc43789b5043e 0xd5440585bf0c86 0x179c4d182d5028e) (w 0x20f400488730bd2 0xd5440581111096 0xa9c10285a0808f 0x51c43781a110ca)) (q (w 0x3abc1b98dd6849f 0x315239cc1930cca 0x1db436e82c3054e 0x24439886f0bda) (w 0x202c088884b107a 0x127a4d1c04706aa 0x1734067825f1132 0xcb438a837308a2))))))) (q (q (q (q (q (q (w 0x2bcc34e8717059e 0x87c3d389a307f2 0x21cc437824f044e 0x444425866f0012) (w 0x191431f83551016 0x179402388610e72 0x207c42b424f907a 0x81c0d3813100c2)) (q (w 0x51c39c824f0446 0x17941aa880b107a 0x1fd2127c04710c2 0x93c3ee81651352) (w 0x21cc0a3804710c2 0x444425883d0012 0x18fc0e483551016 0x212c41e800910e6))) (q (q (w 0x11e1aa880b0222 0xd5440580091301 0x273c41e81111096 0x10d2127c3551016) (w 0x1ce62a8854d081a 0x1bb636c86ed1ba1 0x1bb4067845f015d 0x368c15483f90f96)) (q (w 0x88c59c85a115e6 0x20ac43787dd044e 0xb5409183330402 0x1ada057c00910e6) (w 0xafc2cb878101ea 0xa5c0ae8163192a 0xb5419982f5015e 0x1fd4334824f0246)))) (q (q (q (w 0xd54405804718ea 0x212c0048873028e 0x3182023c83d0222 0x3d611380af85aa) (w 0x11d4239836111cd 0x93e2918c848223 0x122a154c3951add 0xafe33484650182)) (q (w 0x2e0403283f71b31 0x2ce4077810708ee 0x77c133410781d2 0x21ec2a8435583c2) (w 0x17ec68043f789d2 0xe5412887e68b2f 0x2d6c1c780188d6f 0x107c1fd8dda8ddb))) (q (q (w 0x13ec6ed48e78992 0x268e10c81da9303 0x2b7429b86ed0955 0x26a606f8461189a) (w 0x208c06e80d70e49 0x31600a80c481bb 0x281c49c89ff1bb5 0x112c6ed4823867a)) (q (w 0x3643c449b5887e 0x158c29189b4939f 0xcc3c449d38aba 0x180c226895e93ab) (w 0x3a242868c0293c3 0x278424983e10fe6 0x16f400387e50fb2 0x1fb424983e10f8a))))) (q (q (q (q (w 0x16f400387e5096e 0x346a4f0c7ed0f8a 0xf843f98e890a1a 0x180c00387e50926) (w 0x278e3e285bd0c52 0x254c26c86b30abd 0x11344f185e50be6 0x1fcc3f6813913c2)) (q (w 0xd224f0c49307c2 0x19e446482f5127e 0x18cc31885e50c06 0x90424983e10fe6) (w 0x268a49fc44d13c2 0xaac319863103f2 0x278650c855e9347 0x24fa4f1c6031d11))) (q (q (w 0x1f644c0493f8272 0x4e425889d3140e 0x1b746b088c893a7 0x73c1fa876d13f2) (w 0x2bd416e864108b2 0x1f8c4ef869908ee 0x19e43f787e109ee 0x104415c49ff8ce2)) (q (w 0x1f142de89fe9403 0x1f9c4e987e50ade 0x18ca4e9c7ed127e 0x24e421f86c719da) (w 0x1fcc447865f08fe 0x208a23fc56f13a6 0xc42363c139096a 0x180c25d8e891402)))) (q (q (q (w 0x179c319862b136a 0x1f8415e869b0bca 0x1fcc33c85450fde 0x1e3a411c7ed0ce2) (w 0x223e08f813b160a 0xbd450d850d1809 0x1fac411888f0692 0x24fc3f386c70fe6)) (q (w 0x1fb43e285bd08fe 0x5dc351829288ff 0xc1c12c806b034a 0x1e3c3f687c50b7a) (w 0x874122823d1722 0x165c4b0447f88fe 0x24243188ddb0c2a 0x1a8e346868b1722))) (q (q (w 0x1e3a363c7350689 0x275c3f94735825e 0x14fc3f348238232 0x1bfa4e9c7f51046) (w 0x47c0cf8ae5081a 0x13a434e82bd0692 0x223c60249ff8fde 0x376c1f489ff0fd2)) (q (w 0x1b3c33b868b0c26 0xc3c4e98dcd1ba6 0x1fd441187e7064a 0x8f44e986c49047) (w 0x2f5a411c7f51046 0xc1437d488f888e 0x8cc52f8cec8df7 0x2df4218854a93a7)))))) (q (q (q (q (q (w 0x17b43b687710e56 0x11b41b68dda8863 0xe6e230839b0552 0x106c59d88bf1301) (w 0x11841cd85770cca 0x134432e439b8962 0x2d605880b50952 0xef22a5c5f31bad)) (q (w 0x22fe58d839511ce 0x10bc2288cc70f1d 0x1e3a473c41b09b2 0xf1c0308077099e) (w 0x16f43e2837311ce 0xdcc20d88bf0fda 0x4bc07648bf8b6e 0x2c9c03080770f1e))) (q (q (w 0x239e23088b3019a 0x111c20f85371bb5 0x15dc7278b1b11ce 0x1fa220fc4b3117e) (w 0x18b21cdc41f0736 0x1c3f2441f843a 0x59c1f348bf8fce 0x10e42368dda87cf)) (q (w 0x26061fd850a91cf 0x1fa24ffcd5f0fbd 0x1144226878f198e 0x18da500c4d9085e) (w 0x1076210841d0d5e 0x1f8a210c5f51bad 0x1abe16a863789ee 0x1f8e3f781230dfd)))) (q (q (q (w 0x1f1422685d30015 0xd841d6878f1cee 0x3bc23b893900c2 0xf8429687e30812) (w 0xd9437b400b8246 0x2c02084771702 0x1f8409180e901de 0x3012005c3e10926)) (q (w 0x14b400587df0272 0x24e470d400b87c2 0xcf42bb838f1bb6 0x113425a82a9077a) (w 0x308a1b2c3e10b6e 0x297c5b347a18f42 0x1b5428b85568fc7 0x87461b87e909d6))) (q (q (w 0x1fac2db87ef066e 0x48c1cd87e5057a 0x280e1f08577072a 0x1a143068ce50f41) (w 0x1fd23d0c3e10b6e 0x1e862bb87a11406 0xe6c3f2842f1541 0xffc1e04a0387c2)) (q (w 0x1e246ed86ad00ea 0x11a42338049183a 0x16dc329864d0cae 0xf842bb83951c9e) (w 0xf84471854c8093 0x4cc4164a078262 0x280c0248a0709b2 0xe5472785b70262))))) (q (q (q (q (w 0x281e2bb83e10f42 0x12d41b28cad173d 0x1e8450387e9089a 0x15dc1ca839b0b6e) (w 0x264257436587c2 0x1242fb8ddb0a6e 0x2f740c18a5f18b6 0x1f7c1208c370fd2)) (q (w 0xe6c2db8e4f06ca 0x1262bb83e1072a 0x12422887351405 0x1f7c1208c370fd2) (w 0x393c1cd85b706ca 0x1262bb83e1072a 0x280421d8e3b1bb5 0x17c42db888f0c66))) (q (q (w 0x14f46ed41838092 0x15ac3f643658a6e 0x16dc3e28e6b0b7a 0xf8418e87e88737) (w 0x6b612c81ac863b 0x60c1cd82391c3e 0xf84024865f0be2 0x106c59d8a968093)) (q (w 0x347c0e3418387c2 0x153417a87f50d76 0x197c098885d0652 0x24e20e3c66d0be2) (w 0x13640e387e90462 0xa743e2821d07c2 0x15ac3f686570cb2 0x17c42e6865f1cd6)))) (q (q (q (w 0x314402489d30fbe 0x17c432f8e6b0ca2 0x6b41f041c78b9a 0x6b60e38e1f0472) (w 0x6b4689812b0fd1 0x344c3f486d5038f 0xe6e0c187e5035a 0x11cc2bbc455017d)) (q (w 0xf84550850d0a8e 0x6b46898de88a8f 0x252a35dc1830fca 0x180c2ce86410aca) (w 0x1aec2a8842f0c5a 0x151c1c086b70fda 0xca43fa866b0736 0x17c432f8049038e))) (q (q (w 0x6b468987e90b9a 0x26fa0c1c1830fca 0x18cc7468ddb1402 0x60c3ef87e3111e) (w 0x197c2f885cd035a 0x6b62278c408307 0x15620e3ca971819 0x1fa422684b51272)) (q (w 0x20e4486432987c2 0xca409484328737 0x1bb2219c3e1071e 0x118462684870736) (w 0xf841cb87e511ae 0x1bfa064c0c90737 0xee42a3c7e509d6 0xe3c19487ef0192))))))))) (q (q (q (q (q (q (q (q (w 0x1bfc3f240c987c2 0x1fbc26c8a970ab3 0x32425985468d6f 0x4a43f784330d6e) (w 0x18141c7850d0652 0x3261f083950fda 0x180c06489310fe9 0x1fac02483110a1a)) (q (w 0x1fb433683810306 0xee2064c3e1072a 0x1f9426c84b30736 0xca409486d50a9a) (w 0x1f92094c3e1071e 0x14b462687e91ac6 0xf84064812906ca 0x37c64240c98f1e))) (q (q (w 0xec41cdc6ed0253 0x91431786310bee 0xc4430180c908a2 0x19b41c081830fd6) (w 0xf841ca87ed0092 0xf842fb839a8867 0xc5c12c8b5e8737 0xc5e11a823f03b6)) (q (w 0xd8c0988b171541 0x1bb425984bb0fca 0x17942fb839b16aa 0x32404b87ef0fc2) (w 0x1fd421987df0c0a 0xca418886031262 0xe040c187eb071e 0xe543f680490cda)))) (q (q (q (w 0x4a41f0439b87c2 0x15445568b168253 0x101c05284d9023e 0xfa4626807f0fca) (w 0x33a43c481290dda 0x18b41d883b5074e 0x1fbc3f083170736 0x3242288097072e)) (q (w 0x18142b385a302ee 0xc4430189310fea 0x60c3f5838f0652 0x1fb4024866d0702) (w 0x6ea03fc3e1072a 0x1dc12185d31522 0x25c0bb8a4a812f 0x1dc1e383610ace))) (q (q (w 0x60c3f580490ba6 0x11441ca87ed0702 0xf8403f84a30192 0x8d40c88316812f) (w 0x3241f08395072e 0x17dc1b24097812e 0x12418886030c5e 0xe543f6866d0702)) (q (w 0x11440c187eb07c2 0x1fe04b807f0192 0x1fa41eb852d0651 0x1364005409787c2) (w 0x29dc3f485030fca 0x12d418e80971bb6 0x2a3a005c3e10fd2 0x2d1c1888a570096))))) (q (q (q (q (w 0x1d944a289591782 0x1fbc26c8a970fca 0x24c4301800b0092 0x308c3f685670cda) (w 0x2e4c0c187eb0d0a 0x1f7c2fc812b0666 0x2a5417a8ab914de 0x1fd434283e10016)) (q (w 0x25e1f087f50a7e 0x29625688c5139d 0x2fcc00540c98a6e 0x235c23081c68253) (w 0x4a61f081290fca 0x376c6268bf30fc9 0x1fc1f081290192 0x49400540c98016))) (q (q (w 0x12cc3f286d50253 0x32600583e10192 0x1fc064846711c5 0x13ac2ab41c787c2) (w 0x376c62687e5046b 0x32428b8129038e 0x1fac1f087ef012e 0x8d204bc00b0306)) (q (w 0xf82064c7ef024a 0x292094c07f11c6 0x3243f284b31a0e 0x1e3c097854d09b2) (w 0x102403f87eb149e 0xf8404b81830876 0x4941f6407f8016 0x19fc43c87450e5a)))) (q (q (q (w 0x183c35e87ed0c76 0x1fbc3f0807f0c06 0x19ac20480490926 0xf8404b83f10fea) (w 0xf8429e81290016 0x3243f54049812e 0x11843f284090306 0x12404b800b07c2)) (q (w 0x184c29d89308017 0x1fe2e085a68093 0x157204bc7630d81 0xa3a052c5611402) (w 0x24f2064c25b01b2 0x1fca094c0710726 0x14046ed41838016 0x15342868ac4838f))) (q (q (w 0x136428087e9024a 0x14346a5423588c2 0x1fa423084a90487 0xc5e23088b70306) (w 0x32c411a844b1a41 0x1fa211ac317019a 0xc5c0668235181e 0x6e00d80c4846b)) (q (w 0x49407480cd1381 0x121c41c84d6818b 0x8d41b280c4862f 0x148c2948dda818b) (w 0x3143f48235143e 0x7860f08334818b 0x60a062c4b30189 0x864498423589e2)))))) (q (q (q (q (q (w 0xc7634286cd191e 0x71a194c8df1a09 0x124459041c789f6 0x114409436586ea) (w 0xe6e336856715de 0xd1a17dc40b05f5 0xd320f7c2ab03de 0xa41b443478cde)) (q (w 0x11cc1f98d98869b 0x2440643a788ea 0xe646d243b1904e 0x15ac0b58dec876b) (w 0x102e2e183f18cce 0x37840ed846b1255 0x1b8a219cc1d169a 0x128e1298277050a))) (q (q (w 0x199c12985f30865 0x15ac1da83770ef6 0xa4a219c40b0b86 0x8660c689fb0432) (w 0x151e2128a5d003d 0x11ac333856b0b62 0xaac14182768b4f 0x307400f428384a6)) (q (w 0xaae2c7858b0802 0x15ac05e887504d2 0x11a423286530cce 0x16ba134c46b0176) (w 0x2dc13482830b4e 0x16ba134c6670ad6 0x197434785b10a8e 0x199c2b5825304d2)))) (q (q (q (w 0x21d413682aa8507 0xad414184a30162 0x197415b82b10d1e 0x199c129856b04d2) (w 0xa0e16a87fa84d3 0x9a40c6840b03b5 0x76c1368dec8557 0x94c0588219051e)) (q (w 0x15ac15582690cce 0x162c0fc827a8557 0x8620fcc66702d6 0xaac0fc81db01aa) (w 0x7e6129856b04d2 0x1e0a10cc56b0769 0x7e410c876f076e 0x3343874269852e))) (q (q (w 0x1dbc3c187810f0e 0xa540ca887506ee 0x7e4129856b061a 0xaae0658786832b) (w 0x32c1da83770f0d 0x236a158c1f90ad6 0x144428b82d307ee 0x67c17b82f90d3a)) (q (w 0x20fc09888c909d2 0x211441787fd1022 0xac60ca86790562 0xac41da83770f01) (w 0x2f2158c1f90ad6 0x2eb449b81db1cde 0x17c714866704a6 0xddc134405f8ad6))))) (q (q (q (q (w 0x215202fc56b00be 0x20ec4248809182a 0x654158805f10e6 0x63c1bb835a817b) (w 0x7e42b585af0b5a 0xeb2134c60d032b 0x1af403c84d90a1a 0x187c05e83c112a6)) (q (w 0x19cc2c486790bca 0x1e0c1ac87810ef6 0x15ac10c862306b6 0x65430181f90cce) (w 0x15ac1bb826900be 0x163c4d5835880bf 0x16b40c7835b02da 0x7e4333856b0b5e))) (q (q (w 0x12dc15540bd80be 0x17c430f8433077a 0x11c1ad87830b12 0xed41bb83731baa) (w 0x11bc05e86030c1a 0x7e4333856b00be 0x2f61cf8da480bf 0xd641bd860f0031)) (q (w 0x7cc4298786832b 0xf7452085f10ef6 0x16240b685e507b2 0x76c4b681950b1e) (w 0x16c42d6818d07e2 0x7e433382530b2a 0xe542b5805f017a 0x13dc4a9405f80be)))) (q (q (q (w 0xdec2c841958bca 0x17a0fcc66702da 0x87c2d0405f8b86 0x262c0b58ab08433) (w 0x28ba134c667060e 0x4643e742ab81c2 0xb6c40442b18f9a 0x19941bc8588856b)) (q (w 0x7d60fa8406856f 0xb4e3f989d70fc9 0xde6231801b0919 0xdee27d85010549) (w 0x10821cfc25911ed 0xf1a1d6c66506e6 0x236a1dbc36d088e 0xccc34f820107de))) (q (q (w 0xfc66008af3066e 0x100659c87cb0db1 0x1a6c2cc83f9125d 0x12f433c866b110a) (w 0x286c20b86790d3a 0x1a344bf440b9192 0x17346b544218ca2 0x8344b044338be2)) (q (w 0x3022106cb531846 0xa64652446b8cca 0x18ec50a86d08947 0x82445a45478cee) (w 0x140c728459197ca 0x169e2998bea8b33 0x287a2e1c66911c9 0xc2c1e746238a5a))))))) (q (q (q (q (q (q (w 0x1ade1728a38879f 0x135235dc5011cd1 0x4dc2ee44d58d16 0x1b8e2e6888e8bbb) (w 0x1072154c4b50551 0xc2c134441d8a76 0x14ee01b88aa84d3 0x239a387c1ef1345)) (q (w 0x175c5494735888a 0x1b9e0e986e68ec7 0x52a2b9c5cd0ae5 0x19d417d414b8b76) (w 0x16ee33985e085f7 0x125a2dac6730b69 0x16e4022449795d6 0xfc657583f0808b))) (q (q (w 0x217a1cdc5b90735 0x5022f0c8670b72 0x86c18283071196 0x9a42154141830e) (w 0xc162db8141061e 0x271233ac44d16a5 0x11cc1f980eb1a2e 0xd423b2c8f108ae)) (q (w 0x1d9451280030822 0x3346494765938a 0x19e446489c505ea 0x380a3d0c4570cde) (w 0x27141b080cd1be2 0x61c00385b711e2 0x20222e2c5c50702 0x204e3f987e39506)))) (q (q (q (w 0x330c2ec83571b7d 0x146c07186790f42 0x176622b866f0932 0x380c11e85f517fd) (w 0x271406685d91026 0x17c2ca856f0232 0x16bc301839d0702 0x176600385b70ad6)) (q (w 0x151428688931cb5 0x23ea3d0c4570232 0x1e920fac5f303ea 0x16a412281191c9a) (w 0x51c6db45a9889a 0x202447883610b1a 0x176400385b70b52 0x17c3f985c50fb6))) (q (q (w 0x3343b245a98232 0x23c423983f31cea 0x4644358457053a 0x1a041c283508bb3) (w 0xaf41338263029a 0x209c435856f0576 0xfcc34784bb0232 0x3dc22b847508e6)) (q (w 0x176419283070f42 0x17143ed856f0cde 0x378425d805f0fe6 0x96460e81190be6) (w 0x2d342d485f503b6 0xaee00385b70ad6 0xaea110c5d50441 0x152a15dc45713be))))) (q (q (q (q (w 0xd6c6dd438586de 0x2b3c00f801d0032 0xdbc56881f48a97 0x115c02f8c1d0a96) (w 0xaec2e2856b089a 0x16a63458c688a97 0x16a408c89d710e5 0x219a15dc2bb0a96)) (q (w 0x14ec404454b8b7a 0xa46cc453b8232 0x3bc06780d107e6 0x48c522847308ea) (w 0x255a2e2c53b08ae 0x15bc2e245d99202 0xaec43385bd0fb6 0xaee4eb8119000e))) (q (q (w 0x23c407583611d35 0x27141c080070b6e 0x1c4eb85e08b8b 0x1f6a340c2bb0232) (w 0x2d4a3b2c85f0b7e 0x275c29d47a194a6 0x275c3b2453b864a 0x464003853b1027)) (q (w 0x464409453b8576 0x171215dc2bb000e 0x11bc54182d31d4a 0x275c40481870232) (w 0x14ec340844d0232 0x82c2d742bb8576 0x37d2169c65112c2 0xdbc0f945c58a66)))) (q (q (q (w 0x1654154807f08da 0x19ec25e869c8d03 0x204e08c8832897b 0x77c2be48399082) (w 0x214e14a8e5283bf 0x223e3fd82bb0ff9 0x22ae08c80091069 0x210a45bc4c30571)) (q (w 0x104c74448ab9156 0x103474448d78822 0x37bc0ed440f881e 0x238e4a188ff11bf) (w 0x237a472c0e10525 0x238a46fc65904b2 0x1f32471c28d04b2 0x231a473c7db0012))) (q (q (w 0xffc5cf45278a4e 0x13ec56d43ff877a 0x232c0dc48c788c6 0x1eee14d81650f76) (w 0xa42465c12f0f49 0x1d448b48f799a6 0x1b6467e8a3e91ff 0x344030802909ce)) (q (w 0x3a40778473019e 0x209c43588f106c2 0x11bc25c85b708ae 0x215433780070926) (w 0x193c47144578576 0x2154092845691e3 0xfac1a844578576 0x245e0b381c0921b)))))) (q (q (q (q (q (w 0x1b32495c36f1275 0x642497c68b0a72 0x5ba2d5c5ab1d32 0xeb46ea807300be) (w 0x1f6c2de88670eca 0x1ec413f846a9263 0x3a40668e291c06 0xe445484cb024a)) (q (w 0x3784231805f02de 0x24c40e683c10722 0x37541b983ad070a 0x1d942db846f0cca) (w 0x11442de88670b7e 0x14dc05f41cd8fb6 0xe544958de108ce 0x1844e1407f80fe))) (q (q (w 0x2124340885500fe 0x16dc0e6883b08ae 0x1d943ed85bd10ce 0x1a3c231846a80ff) (w 0x30740ed8de104b2 0xe141d6856b169a 0x219c22b883b0cca 0x16dc3b287db0b7a)) (q (w 0x1a047198854839b 0x1fc3d281cd1092 0x1f6c3b285bd10ce 0x7364f68ab080ff) (w 0x20ea233c253051d 0x16e45aa468189d6 0x7c617481f08d1f 0x24723b2c05f1085)))) (q (q (q (w 0x220c3f2491d830e 0x120c07748838fce 0x88c5ce448381d2 0x24c616a83f09257) (w 0x15342a8840d0a1e 0x113425a88a69273 0x2943ec86b2914f 0x229c45f8139096e)) (q (w 0x343469846b38b6e 0x14542c8493b8bd2 0x29629980a49297 0x1b3c4da895d0419) (w 0x2a32106c60d0b52 0x13a4441472b8e56 0x4c4572488388de 0x120c3a0834c92af))) (q (q (w 0x47c052496d81de 0x19cc10687f4814b 0x25fe24d849f0a1a 0x2e6a11fc23f0635) (w 0xc4494431b80ea 0x31da4d1c6571862 0x81c69849ab8bea 0x19e43358096937f)) (q (w 0x14843a6877d0a2a 0x19ac2ca87e10fde 0x1fcc27684dd0cf2 0x49428a899b04a2) (w 0x96c45049c18fea 0x35540c7828d0dbe 0xea43ef8d25053a 0x2b6c3f58e4f1276))))) (q (q (q (q (w 0x228617a87e10fde 0x17240c385930525 0x190406680d11142 0xbd4301849b08aa) (w 0x2f9445a88d71b12 0x9443f9866b04be 0x1f9420481c70a36 0xb5469848a18576)) (q (w 0x1f7c6aa874d0bce 0x1afc0ee87eb0ed2 0x180c0ed88df01c6 0x196412c85930c4a) (w 0x19ac3f087ef0c9e 0x61c2e488a10cf2 0x121a2c9c2510fe6 0x25fc25b837508aa))) (q (q (w 0xb406680d50f12 0x180c35f82f50526 0x19ac41685af0702 0x61c2e482bb0fca) (w 0x55c1f985808c4b 0x1c0c2f380230d32 0x1c5c66b80d50f12 0xbdc17c8293005a)) (q (w 0x35343f087ef05ea 0x315c3ef41578cf2 0x18942b281570b03 0x25c42c981870326) (w 0x19ac45087eb1a9a 0x1fcc33c85950fbe 0x19044dc48d784a2 0x1afc17a81570526)))) (q (q (q (w 0x20b42d783810c06 0x35344b888d70c96 0x19e433585950fd6 0x61c2e481931142) (w 0x1f7c2c982510fe6 0x19942b5862482af 0xaec3f2867902ae 0x1da42c982510fe6)) (q (w 0xaec1d487e482af 0x1f2c16b45938fd2 0x1fbc16a81231672 0x9443f987c50fc2) (w 0x1fa40ab85930fbe 0x30742b5895e82af 0x71c30782510b8e 0x1f940ab8a010a02))) (q (q (w 0x1fd44e087e90576 0x13a4505899a82af 0x1f941b082a90fd2 0x15dc2384593818a) (w 0x11c606287e509d2 0x1cd44f488c513a9 0x11c623887e9096a 0x12d439a89e913a9)) (q (w 0x15dc3db87e88aef 0x22d430185b3031e 0x171c2c984710a1a 0x3143f2866b072a) (w 0x1fd40ab81830fce 0x96c06a8c8c82af 0x3232238c18702ae 0x61c2e583b50cb2)))))))) (q (q (q (q (q (q (w 0x38822bbc0db02ae 0x15dc3c4815f00ea 0x11c60c381d508e2 0x12941c0849b0fcd) (w 0x108468288fd0a1a 0x172c1088293019a 0x55c2388901030e 0x28ca108c1570c1a)) (q (w 0x16b40c786510cb2 0xc9414e860d11da 0x108610881570b8e 0x4c4286820d0fd1) (w 0x34606887cb0936 0x114431685e51b1d 0x27443c7821d1626 0x1f843f786df01ea))) (q (q (w 0xf843f985c70c1a 0x83610887c502ae 0x1e240d1825b1a3d 0x834011806902a2) (w 0xe041cc8cb301a2 0x55c14e85c70842 0x19bc3e285bf064a 0x1b42068c2110fce)) (q (w 0x68e32984551796 0x1f7c106c5c7091d 0x376a068c15701a2 0x84630685a911a2) (w 0x10860ed89611291 0x220c3f283ad0cca 0xe040d182110fd2 0x36ec30d860d183e)))) (q (q (q (w 0x1fac2b581570b6e 0xf843f9866f01a2 0xeb421042118fce 0x36ec4fd83810346) (w 0x15ac0ab860d0b82 0x22fc33287e70cde 0x34606887eb0422 0x1b3a108c6b51045)) (q (w 0x3440ab860d0a7e 0x60a068c1570642 0x335c46641578d5e 0x274417b82f903c6) (w 0xc943f087ef0b02 0x34c427284f90cf2 0x3443f682d5110a 0x3141f087f30fce))) (q (q (w 0x27fa0c1c1570fca 0x1fcc09887e11262 0x143c28983250016 0x1f943fa8ae10fce) (w 0x60c11a87e902ae 0x2c3f989a10fd2 0xfc42a843ad8fd2 0x1b321f8c4f105aa)) (q (w 0x11c633b833305ea 0xeb40ab86230fc9 0xb54238869c8937 0x1fcc65e80a509b2) (w 0x1fd40ab87e5096e 0x126c1f083ad0306 0xeb40c187f50a66 0x55e2f281c8814b))))) (q (q (q (q (w 0x60e22880771279 0x15620e4c6a31b99 0x10345c787ef018a 0x13c408f854d0aa2) (w 0x4d43c7800b0fe6 0x1fd21d6c0a50fbe 0xeb43f385150392 0x1544217854d0a1a)) (q (w 0x2c3f984f1023e 0x1f120e4c0a50fbe 0x1e3c0e485d31c66 0x72605287df026a) (w 0x8f433b896915a5 0x14543fa86c51b9a 0x72405287df0a1a 0x266c11a800b0fe6))) (q (q (w 0x1edc3f24235846a 0x1fcc11a87e7018a 0x11454743ad8016 0x21e44fc82a30c8e) (w 0x1d1c2dc85671782 0x7ac58b8b830862 0x145c33c89530d3a 0x21ec274866d0a22)) (q (w 0x8443e242a395ca 0x49415187f50f86 0x1f9c06287e5075a 0x1fb43f087ef046a) (w 0x72405287df01a2 0x2a8a005c00b0fe6 0x72618680df11e2 0x1f7a108c075122d)))) (q (q (q (w 0x16f43e280a50ed2 0x157a11ac0d10fda 0x22fc2998dd9038e 0x8d409c844d0926) (w 0x2c3f480a50fbe 0x1fd4359893e838f 0x2943ef80d1038e 0x10620e3c00b0fd2)) (q (w 0x1a7434c82bd0bca 0x11fc14c824109ee 0x19e406887ed0cda 0x2c3f480370fe6) (w 0x3143f280a50fbe 0x1f7c35981c70fce 0x31600587e9014a 0x376c2fd86b30c65))) (q (q (w 0x37d418786cf0c26 0x27ac3468b910a56 0x13544da81c70fce 0x2943ef80c50fea) (w 0xfc2005c00b0fd2 0x10341f840a58256 0xb54062c4bd0aa2 0x71e34589ea81a3)) (q (w 0x198c4e989f71721 0x1d9211ac24105ce 0x262c00542a38cda 0xf8605c8842875b) (w 0x106622685c70f41 0x1d62218c44d1161 0x2a238c4fd0a0a 0xfcc4ba447f85ce)))))) (q (q (q (q (w 0x9542e18b3687e7 0x95614d86691316 0x279435b830711ed 0x2414d866904a6) (w 0x6040c282548937 0xefa12ac0090936 0x126e25b88c71866 0x2aac1f682fb162d)) (q (w 0x494077806b0a9e 0x295424d88550a2a 0x1fc413886b02d6 0x254443981cd0fb6) (w 0x63c433805100ba 0x94c3348a8b0ef6 0x126e14a898b0b86 0x4d44498e330f49))) (q (q (w 0x126c0b881ed15aa 0x2a2c0e687db064a 0xa544c582530cd2 0x7346698a64839b) (w 0xa54334898b1516 0x94c42941cd84a6 0x129609a8bf48937 0x12dc08a455999a6)) (q (w 0x1ac3d287b9026a 0xa543bd8cd30fb6 0x1e9208ac0610616 0x1840358115094a) (w 0x1fc3ed81471606 0x45610582130316 0x2932185c0c1166d 0x82c10981150ab2)))) (q (q (q (w 0x2c0c03587a500c2 0x62c1858279028e 0xa5403f866904a6 0x7340e9849b0fb6) (w 0x273442a41158926 0x160c13c800f007a 0x19a40708b350616 0x215201ec84904a6)) (q (w 0xc2c00787f10962 0x2b5c147894704d2 0x4544248461007a 0x1f6c334829504a6) (w 0x15f41fa896c807b 0x2440941158afe 0x231403987248317 0x113c25a89e9077e))) (w 0xd941e141cd872a 0x2c02f8800889f 0x937 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,262463237818372264577114095620),(3,6980034645),(4,16980287575),(5,1474612),(7,1026920227353051177),(9,106115557138601),(12,119860593524869),(13,12080816263),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(18,32987496529925),(22,127006345150599),(25,1044953874766020741),(27,16980385985),(30,9298118385985264091260),(34,4353895527688987475975),(35,139649050722388),(36,140204712845519),(43,999908529421893767),(47,15504023733),(49,144294180267732053650733324581469654499332),(54,869299194305134752),(62,876630),(63,138549740404841),(67,53332622876737),(71,1126006022332702874),(72,125908511531156),(75,110621398517237324282839118),(76,1237089),(77,450407795855368232),(78,140203236565207),(79,8228184702363708260488),(80,123709555335328),(81,62568921720526574835605640),(82,4612122917074501124161),(87,68723839205393),(89,71335183515809217437311112),(90,604183051560720600715033223315),(92,140204712976574),(94,1044962122311327879),(95,122060220809414),(98,309514329777766464941046857760),(100,118209849376915),(101,572025879535558743),(104,37782510959200007927373856),(110,1040453574210543748),(113,69826371084375),(114,123709488226464),(115,32988905865221),(120,1148519071996018854),(122,68723839148049),(124,1013430876934627473),(125,1044953874766004359),(126,57727649128480),(127,1026938374059794518),(128,134702322122836),(130,21103644601263457654040081686669410348),(131,3689763192640899457056),(134,71938096831555947965235361),(136,1139536605511041077),(137,9335034403677772824780),(138,2109620692289602063271939333718048),(140,16979255381),(148,8449568166842706763911),(153,139103456428220),(159,140204712665277),(160,8560329687830376128681),(161,572010485164728385),(162,139103322153165),(165,463926289976598566),(169,262473816140686350512723902468),(171,130300517498945),(172,10773348923201055662084),(173,10773348927599370608644),(185,8389042212),(190,50583239622709),(191,56631157776391),(193,1031441425945141393),(196,139102986395829),(197,139103522553943),(202,130300651741269),(207,563003286044188704),(209,77077802600975678533460038),(212,8560320682276428455989),(214,140202833805457),(215,8302021240249244057760),(225,127008962699430),(226,1777731),(227,1148541614736203969),(228,1031442525121347753),(230,8523409194030191902865),(231,1639370194458026028),(232,1806001728584532012),(235,8781695134059420057773),(237,12483674284),(239,3984965149814423953453),(240,292768064733552672),(243,1031430429688012936),(247,12819341489),(248,77078356151918331623309485),(249,8302016736099391078502),(250,69219120677191388044361896),(251,20937734520420380095639771244407504940),(252,8707894651364148945029),(259,59927746158624),(262,17114652865),(264,8560320675682782093445),(267,8043730788922128744582),(268,311992928832496105195600969769),(269,127006345175209),(272,864790092891242603),(280,123709488251087),(282,1139516820946329777),(285,1035953271506542656),(287,12483698833),(289,14966300769),(291,2576128492271751800856476037488672),(295,1013430327178879126),(296,139103724535895),(298,7859182269645496221783),(303,64877494984723),(304,14942254549158349291524),(308,125907034955957),(309,69521647352037471857410101),(311,1436706559140151340),(312,9335043350396437700649),(313,846777897163456660),(318,123155436830816),(321,954868682508107837),(337,1031441974559694934),(338,981897982156013608),(340,127008694264004),(341,1040449723772059783),(342,76473265976266162195308580),(343,8264902545177924632672),(344,1139528367697362984),(345,604184865318429943426855182458),(346,1135012663509098549),(347,71335183677961896652873934),(348,262472306053458114634320543810),(349,15100207189),(351,990910679572979859),(357,35737685041184),(361,77078282337941882249027756),(363,2576128489248662484062457617760260),(367,1013416031379955872),(374,1139536614571810985),(375,138551351550132),(376,1148556456263917743),(377,3837377684773577949189),(381,468430991934496847),(383,174830805057599),(384,36876591384756232254799909),(385,139104194699489),(386,58337718281403863309205609),(387,12953575596),(388,1022421580360491158),(389,9298118379386046562428),(392,4353927054535982620742),(395,340322912878049595222113151707324710297734),(396,124809201172684),(397,8560262142083711967365),(398,1148557009576771804),(399,122608365330542),(401,981900731069595794),(404,1148555358832640172),(405,69825632911422),(407,140204712665257),(412,9334921799940307165334),(413,10133970952),(414,1139534415481471191),(415,127558450077903),(416,454914145603985449),(417,1148519071995133975),(419,17047404663),(422,1459212463857246217),(423,80273342496835),(424,32040223973969267557703684),(426,3557171245),(428,108311694327940),(429,109411205955716),(430,116008275722372),(431,124804368744580),(434,127008023158981),(436,1459212463857246212),(437,1459221259950268420),(443,1044961022799421573),(444,73752555643291295095881863),(445,8302030245798761267240),(446,8560329674632410701911),(447,574473095302142208667154956464),(450,134155922612429),(451,495452590436827177),(452,1468220762757849094),(453,1468229558850871302),(454,6612337908430164117279736797970438),(461,17614360282423148789742580150055354372),(462,1044962122512515238),(463,105015374389413),(464,1035945575865442438),(465,3557064723),(467,3689731665791421562884),(468,123709823819969),(469,9408884439714182652111),(470,106115557081140),(471,11073986613),(472,68175560081475),(474,127558852821127),(475,1044953875101622408),(476,1139531666433941652),(484,572022031244574779),(485,1139528366354497600),(487,106114617516182),(489,896320791397974151),(490,15053020595190753755202),(492,112709740839044),(493,572022031244599355),(494,113809252466820),(496,9408979005958091751510),(497,120406322233476),(498,1148541614467727558),(499,1031448573777354885),(502,53332622811168),(504,37782510936674313209126944),(505,68727664648261),(507,563003285440143392),(510,130857454641328),(511,70126110248360382821957830),(512,14647106643979600658450),(517,314474552821518694062750154812),(519,69827377635407),(522,38387453479846891496267846),(524,140203236532417),(525,125908847091925),(526,1148536666665394383),(527,1071986469257216049),(528,9408938480159857950892),(532,574473699359187614263772512390),(533,1144040764491153513),(536,69521536635569527254950057),(537,139103590695076),(545,104465953087511),(551,70126220906306277253628040),(555,138546787311701),(563,101167217819798),(565,9224412494277075681458),(566,127008694296791),(568,9335065932723589333078),(574,124804704387204),(575,139101174472756),(577,1842020080779862048),(580,990910679573102740),(583,140203303690433),(584,118210721669252),(586,139103322202196),(587,14610384306913283522592),(589,1040437073750261812),(592,139104060407996),(593,106114818891945),(606,68725852823612),(608,2147672071),(609,6376087637),(610,140204712566957),(611,563017030140862524),(615,6509699080),(618,140202833830081),(624,1139548709803647145),(654,69218862431772756050681964),(655,311992929976338370547801489474),(656,4686022498754461556768),(659,1013430327178862752),(663,140204712927439),(669,123708010848341),(673,869299194305093801),(675,631416522428849307759711936582),(676,123154966773793),(677,1135033558256918569),(681,1148557008301646014),(683,3911164657772029132832),(692,1837514832556367876),(694,15436906723),(696,1819512527936528430),(697,1148557008570056885),(698,4612235515313066311749),(701,4362444817),(705,8449568153646822473861),(710,1062977070777794724),(712,4686036009553142407215),(715,127557107581101),(716,1139532216055480416),(720,4649056922773817245740),(723,140202699489376),(724,140203236532443),(725,591805464962388550286618984615),(730,69822255232231323395088406),(733,8560329672983143260247),(737,959370087072440467),(738,17114603692),(748,1148520721666113702),(750,123709823836305),(751,8302034753247283642528),(752,1135033565236396137),(753,604186074354943536044875022504),(758,1639370194458083372),(759,1639378441399271468),(768,1135037413527748780),(772,1013402285940146216),(773,1648386740299874350),(781,1148545463832322223),(782,1144045712428351662),(785,15101255893),(795,8389304380),(796,69825297104947),(826,1148545463832289456),(832,1135023662652203101),(833,130300517253180),(839,59380540940356),(841,123709823770784),(842,807172572689305748030863581190),(851,15101255887),(855,8389304385),(861,123709958037709),(865,69826371108926),(866,140202632290476),(867,869299194305118387),(873,1751936540138848260),(874,53332622876704),(875,130304812490844),(876,1787965337157812228),(877,69520355926840925075423400),(878,1751958533056086060),(879,1823994134176776196),(880,1842008532686258180),(881,15369609392),(882,4686022498752313917487),(883,70126110122239799630094505),(884,972894630655205523),(885,38387305919405099762327593),(886,119861197504711),(887,3318029),(888,572010484829118496),(889,3318031),(890,3186967),(891,3173137230899041058820),(892,1040432680334966916),(893,106115422797974),(894,3318043),(895,3911124121526622322720),(896,3219749),(897,3252517),(898,76472860120867794385805481),(900,3350821),(902,5838733331),(903,127557309030589),(904,1013431976379154592),(905,1769972931565568044),(906,1787960941393371154),(907,1783483730447679532),(908,990388908019675465351933886482),(909,1819512527466643500),(910,1842030525603495980),(911,118207835963539),(913,12953493654),(915,3350833),(916,125906229469332),(917,262470492258846274375257702404),(918,14499618272979467206722),(919,572025876515348512),(921,963875880353570880),(923,1035953273654026336),(924,12396648917279309037584),(925,1044943978355630216),(926,3252549),(927,3318085),(929,7859141737249454235781),(931,3252551),(932,3318087),(934,14942340130748496445506),(935,9408974512256620175567),(936,14610298737421724516418),(937,140202632290485),(938,9408708771832266457120),(939,1139538262027108497),(940,981902380337037398),(941,1040449724577095816),(942,35738154770449),(943,3318097),(944,80273342496875),(945,4095636594410358423596),(947,1144037459110846549),(948,15101075625),(949,1026900988382969956),(951,954843394345042004),(954,864771401797632064),(957,1134987379439861884),(960,1143994578694602878),(961,963850593599782998),(962,1035908187637710950),(963,1008886589873487968),(965,563007134804648013),(969,981901280825409620),(970,139103254085719),(977,3910998008641085620268),(980,8389402704),(981,140204712960188),(982,2150170653798176453410861072367660),(983,6174711827),(984,1040435979876663446),(985,1013431976379170966),(986,999917328870719511),(987,68725987065941),(988,7969952807730374049939),(989,8560320680630919962790),(990,118211795656837),(991,139272),(992,1148524020201070752),(997,47831507533831),(1004,1013428677710028960),(1009,1135012670354718773),(1020,486445941139087401),(1027,8486371573100229017768),(1031,1139534415078260870),(1035,3837377668281373466665),(1037,262463237818372264577114382342),(1039,125909182619784),(1042,1031448024222597253),(1044,314472437348917348592530284582),(1052,1139536064413335652),(1059,68723436593188),(1065,869294245831606438),(1070,53330676531248),(1074,4362584112),(1078,1139534415213011140),(1080,572024229798355023),(1082,104465954152598),(1083,572025880072405054),(1084,807172572984498698003656917070),(1086,53332421566496),(1087,51682885394454),(1088,990909030104211589),(1090,69827377725500),(1091,123709488226454),(1092,972894631594729605),(1093,4362510386),(1094,53332018634788),(1095,1013427578131185728),(1096,1067469668241670228),(1097,1134995625105686592),(1098,1148557009576755388),(1099,69825498636373),(1100,70125372265940914912419872),(1101,66498004196050638557839424),(1102,140203706269883),(1103,68726725288021),(1105,1148541614803321025),(1106,140203236507820),(1107,15101255873),(1108,1031445275242807444),(1109,139103657705574),(1110,12684599381),(1111,1139544861513105604),(1113,1040450275608510614),(1114,572025880072536158),(1115,262472306053440099686055247938),(1116,572022031244836947),(1117,118210855846020),(1118,6510256196),(1120,572025880072536126),(1121,1148557009576886460),(1122,122060287959175),(1123,125909182669013),(1124,69827377872958),(1125,1134986279256858657),(1127,105007722922016),(1128,1071984270032773325),(1129,139103590645948),(1130,9335178522162772082772),(1132,572013783364001814),(1133,262470492037476332793191841836),(1134,1148557008570138820),(1136,140202162405542),(1137,9003042536750883086486),(1138,968378385436033159),(1139,756672912958324776),(1140,101167016362047),(1141,1148557008368713909),(1143,1468225711097044998),(1145,9408969986663807099028),(1146,11601985140022611045789817076392574660481166966850),(1148,118761685926023),(1149,15369609380),(1151,8560118009301302583429),(1152,17114325164),(1153,8117540287063797563573),(1154,468430992873914404),(1155,81923415244853),(1156,140203303493808),(1157,5172564151738129653347540500496454),(1158,32040223973970916959363076),(1159,9335065933273479381197),(1160,46733808074805),(1161,1144045712428294318),(1162,1126034062429536437),(1164,8389361717),(1165,14832082997),(1166,8560329687830376030344),(1167,869295894495019144),(1168,55529364168745),(1169,1044953873959886940),(1170,121504424476732),(1171,7822068051783042080809),(1172,1044961022799683748),(1173,562985690569449504),(1174,864771401797632033),(1175,17114554558),(1177,1008928926910283980),(1178,2150190453584585897409895756611588),(1179,139100905971886),(1180,37782510945686460266192928),(1181,4686036001857030864941),(1184,572010484829143110),(1185,124807321944214),(1186,468429892288651341),(1187,1098979476296089748),(1189,4686036009553343733807),(1190,3837377660034230853670),(1191,1044958822903873672),(1192,140200686035079),(1193,69827377856604),(1194,6644473924),(1195,563003285440168001),(1196,6510256210),(1197,35667149065325183559393312),(1198,130857454665901),(1201,114905475416096),(1202,130300517498972),(1203,50583239565348),(1204,103912238432348),(1205,123709555335361),(1207,68725651284021),(1209,1237024),(1211,1148519071996018838),(1212,1098981675520925860),(1213,1122369),(1214,604184562976222497390690885782),(1216,1135030266232520913),(1217,574473397201542190603923783812),(1218,68726725247061),(1219,563007134804615245),(1220,1318920),(1221,106115557138606),(1222,68725651431484),(1223,563000536661000252),(1224,1122336),(1225,46733808017444),(1226,3837377666631099293701),(1227,1144032512986611838),(1228,8412679160296561352741),(1229,6510329948),(1230,869295894830612630),(1231,140203706245310),(1232,68725987065921),(1233,574473397090852727759310225545),(1234,1126004373065261210),(1235,140204713033918),(1236,139102718189781),(1237,1044961021591396497),(1238,15503843504),(1239,68725651243059),(1240,68725651243061),(1241,104465953898547),(1243,1126034062429560979),(1245,1040437078246555688),(1246,53330676514864),(1247,4686035980413802225696),(1251,623995531359238163929329189012),(1252,1013431975908450337),(1253,1842020080779714564),(1256,8389140528),(1259,8389320789),(1260,56631627399206),(1261,17282012711237326575327518455906025508),(1262,936844940499099784),(1263,8389304402),(1264,68010268644528310065274940),(1265,131400163369054),(1267,972895730300788883),(1268,118761685827731),(1271,17114808545),(1272,4353927054535982620710),(1273,1004420927289540672),(1274,69827377668156),(1276,314470321470415540720478142508),(1278,9372008966515296960686),(1282,1013428677844271264),(1284,571996608583544968053508464702),(1286,972894630654935133),(1288,1139538264174731440),(1289,1040435979876712623),(1293,69827377741886),(1294,1148524020201046182),(1296,846777897163235461),(1297,139105000005820),(1301,15101255815),(1302,12953493664),(1303,1040432680938946695),(1309,101167217893526),(1310,9335183005970720981142),(1313,9408852906269715611798),(1314,532502),(1315,101167016493119),(1318,140200686035094),(1319,1071978770998018193),(1320,1148557005885472949),(1321,140203236270257),(1323,60480052568102),(1324,1040455223477338247),(1327,139101174472878),(1328,140203706007731),(1331,140202632265900),(1332,1135033556780195901),(1333,9261364533069014925476),(1337,101166815166614),(1338,140200686092433),(1339,1013430876934693071),(1341,454896551270432809),(1342,139101174309024),(1345,11140603957),(1346,1098996520874180756),(1347,7969961829224419688456),(1349,9002857885867424759941),(1354,140204712902846),(1356,269902968788186869195566759980),(1358,563009883046584356),(1361,118210453504178),(1362,14429986997),(1363,68726724984883),(1365,69825498669088),(1367,140204712845502),(1368,1098984424568430756),(1370,1013430876732915857),(1372,140204712845505),(1373,9261094269805526958174),(1374,106115490029744),(1375,468429889805295621),(1376,35737148137504),(1380,9408979025752925774012),(1382,981897982156210240),(1383,1144034165945630846),(1384,14831755346),(1387,106115624247446),(1388,68725651152941),(1390,122060220833942),(1392,17114521813),(1395,16912310332),(1397,8389484636),(1398,68726724976693),(1401,68725651284027),(1402,8389361723),(1403,572024230804594735),(1404,68725986992195),(1406,1148548762098712766),(1407,140204712902837),(1408,571992889958408224),(1410,2751725585),(1411,1098981675319459988),(1412,139103590383803),(1415,563017030409265229),(1417,14905446628855839596585),(1418,32038895664264827462058000),(1419,32039854998555396720312336),(1420,106115624304785),(1421,127008492937429),(1422,17114833127),(1424,127008023158934),(1425,7969961822620572418080),(1426,17114833118),(1428,108312969494662),(1429,15053034108739421585474),(1430,32038858743756181790359570),(1432,69825297129531),(1433,138553499295951),(1434,1135025313731870844),(1436,2751725573),(1437,125908511531215),(1438,1148544911526002863),(1439,486445391383175204),(1440,1148547662855405744),(1441,32040260876468462655946756),(1443,35667149065323536439697440),(1445,968379481457655872),(1446,127558852821167),(1447,104465551245351),(1449,1148545463832150192),(1450,486445941273698372),(1452,1148524020469465257),(1454,53332488609824),(1455,118210252128422),(1456,59380540940324),(1457,2751725575),(1459,139103590424764),(1460,4575283464424686755886),(1464,1071986469256954001),(1466,9408911461862038290630),(1467,1071984270166999255),(1468,140203236540631),(1469,69827377520690),(1472,50583239319571),(1473,119688342092277903713206338),(1474,127558852665510),(1478,121502545199136),(1480,12953534641),(1482,1139544859096817833),(1483,8117526774614909689990),(1489,727944410248868925175312482310),(1490,140202162454709),(1491,8043739796120914100288),(1492,140204712829133),(1496,14227832899),(1498,4021840609817492029444),(1503,70124486754715918167769221),(1505,5172564151737207253092909745405990),(1506,563017030878896181),(1507,1747456585514975276),(1508,1035950524204638342),(1511,140204712960220),(1512,139101174431904),(1513,121508719468666),(1514,1044961020786016365),(1517,126459138875433),(1522,572025878461734974),(1523,121504558489687),(1524,972895731307823254),(1528,563003285440069692),(1529,6510329941),(1531,76773910803985302521897000),(1532,123314344747336099095494722),(1533,1035925232349929606),(1535,129757943177392),(1536,563000535318634528),(1537,123709958062240),(1538,123709958054048),(1539,696387),(1542,9003002018649834406021),(1543,794646),(1544,6510313552),(1547,140202632265903),(1548,123709958095063),(1550,15503999183),(1551,1148545463832297679),(1552,55529833930793),(1553,140204511650014),(1554,69825498636355),(1556,68723839320096),(1557,140202833731774),(1558,1031443076219551892),(1560,70126147096801536703266948),(1563,76473118393303624419164336),(1564,8389042226),(1565,140204713033900),(1566,972895731106570390),(1567,436884902143926289),(1569,999917878962176135),(1570,1139538264443338916),(1573,2515276312909971341079932716826660),(1574,139102651064525),(1576,139105000005852),(1577,1736771),(1579,8389140542),(1580,463926291520200745),(1581,1062977069368484009),(1582,1139536614303375508),(1583,9408852908468806017232),(1586,1071986467646464175),(1587,1013430876934627488),(1589,140201759989950),(1591,468430988847120391),(1593,1071984270166909094),(1594,562985691106394148),(1597,1026943871617933408),(1599,1062977070777794597),(1602,999919528296767638),(1604,1044958823105200264),(1608,104464745938995),(1611,6161744002556537618502),(1613,9224471041622993944754),(1614,139102986346670),(1615,9334520931189858410537),(1616,1139531116745236676),(1617,9335178535360133562461),(1619,2990417),(1620,4027015221),(1621,4362559541),(1622,139101979844796),(1625,64877025083411),(1627,9408979022453182972082),(1629,70126147164368727669645445),(1630,123709958095061),(1632,1144039660952993897),(1634,10773348927599706152964),(1636,1134986277444886544),(1637,110016824845891427021455428),(1639,382838957232398341),(1640,1013431976378917014),(1641,138548599619708),(1642,32947139744644019507281964),(1643,2576128491667288936085707345477676),(1644,1022438075987951764),(1646,1071984268623061157),(1648,32038674249289998237229062),(1649,1008926177124515936),(1651,262474421489161483201370275844),(1652,122060287959187),(1653,1139538264443191472),(1655,55528894382121),(1656,8560118009301034123397),(1657,17047535735),(1658,1144013269787967548),(1662,119687567288493311217205314),(1663,572010485097619518),(1665,68725181481013),(1666,1148555359906676908),(1667,8117540287063663362181),(1668,15503843494),(1669,8117526774614708363397),(1670,468429893160902701),(1671,134702926594214),(1672,68725986992210),(1673,139103590686896),(1675,3689691127350883926025),(1676,2150190453584401461496005454520324),(1677,1013431976244936864),(1678,1099008066820260036),(1681,122060287959238),(1682,864795593335423126),(1685,1319612968828518444),(1687,563003285440045109),(1688,69827377856572),(1689,21104030009139818081447655068085469228),(1690,125906699329705),(1691,1071983718196207782),(1692,140202833838225),(1697,3837377684775725506565),(1698,463926292795170823),(1700,68725987008597),(1701,8389402718),(1702,563017030409134125),(1705,12685041717),(1706,14905541226988472623148),(1707,32038969460250520578236422),(1708,1044958823105216708),(1710,4538430527368699109414),(1712,4353900032388126728239),(1715,103910358917182),(1716,53332018733109),(1718,5838807047),(1719,1040455223477846212),(1723,17114833121),(1724,468412297619251205),(1725,262473513614020486333089488900),(1726,59380406329385),(1728,110621361574201334557949990),(1729,4353873005292334759986),(1730,51130847756321),(1731,129757741711536),(1732,4686036009552672604239),(1734,116011228922022),(1735,68726725025851),(1736,1315893708569132548068715563213403113769811972),(1737,130298906320937),(1739,1319609671501783044),(1741,5132053815797784654234915712122974),(1743,7084364967106554347584),(1744,9297974255951700541564),(1747,436899746557763616),(1748,722988418703555085364703068164),(1749,8389304373),(1751,105564390883361),(1752,17114456236),(1755,4362510372),(1756,55529699713065),(1757,140203236565190),(1761,139103590449316),(1762,30226281806182569916547076),(1763,3557138473),(1764,140204511649982),(1765,35667370430758767548555305),(1766,140204511576257),(1770,127008962683044),(1771,1099008066954502340),(1774,104465954029703),(1775,69827377356839),(1776,1135026966690889852),(1778,140200082030758),(1781,869298644079419559),(1784,125907236135081),(1785,1148519071593341078),(1786,17114579116),(1788,1139548159443640494),(1789,1148557008100360373),(1791,15089828501747421814793),(1792,563000534983155748),(1793,1044962118687047830),(1794,14905446628856040955950),(1796,30225949706237499448532996),(1797,9298194932881452474438),(1798,130856984641705),(1800,129757473013929),(1807,12483698857),(1812,1564844),(1814,797194311400980488),(1816,140204712779966),(1817,6509895697),(1819,572010484829044787),(1820,140204713025767),(1824,15101075637),(1826,70124818818631641123307656),(1828,1139544860908855470),(1830,335889),(1835,125353990062121),(1836,106115624304809),(1839,3689713644246086500356),(1840,98966181159044),(1841,1013432525530955909),(1842,129757942767783),(1847,1139548710005170348),(1849,123709823844559),(1851,4362412049),(1853,140204712755296),(1854,2576128490155799620174094575067180),(1855,76775497444674020832575662),(1858,2150158270771006118239079124811820),(1860,69827377872990),(1861,140204712845493),(1862,127557241798831),(1863,2150158271677774314969486728437766),(1866,123709689569413),(1875,126459139391593),(1876,1035951070872674400),(1879,1144040760464621673)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e9a252c8f30015 0x1566245848908c6 0x20ea2afc7490711 0x2c522bbc84908ae) (w 0x53c0b9435586aa 0x27f41dd80b28b03 0x2ed2059c2410c66 0xe4c1de459387ea)) (q (w 0x16be20685508727 0x1ce22fdcb5d0aad 0x37ac3dd43f787ee 0xb6c27889ae8c4b) (w 0x14546a5468d9872 0x1ace25989a88d47 0x53c36983f9178d 0x35b467a8dc71a62))) (q (q (w 0x1ade00582db02e6 0x2472369c2950015 0x37d22e5c2990b96 0x1b1c36d47258a56) (w 0x1b6e16d8d308d8f 0x1cd63ee87f910c1 0x210a39cc06b0f2d 0x165a3b2c66f0cda)) (q (w 0x16044194597847a 0x20ba3c4c2bb0f9a 0xebc47d478f9b56 0x1eee3c787890f43) (w 0x174c03a85cb0851 0x1eec1b883d7002a 0xdc4538577089a 0x1f3c582879886e3)))) (q (q (q (w 0xdc4720800a8853 0x172e28083a886e3 0x30ac00c437186e2 0x32223ddc30f09aa) (w 0x12241d0802f0b8e 0x113400c84fb1a0e 0x25ac1ba84b7002a 0x28473147c3896e)) (q (w 0x259a3e2c1390ac2 0x1f123efc82f1332 0xaec41e47c5889a 0x84430047e19096) (w 0x9042e98e1111fe 0x1ada300c0370532 0x1ade0058c39049a 0x2c3c782bb0f9a))) (q (q (w 0x7143008139145a 0x1f0c2bb87c50fc2 0x8c45383710f76 0xd8463f4371806e) (w 0x53435b46018bca 0xaec40687cd02e6 0x1f8401b85770f1e 0x4e4516800b0ed2)) (q (w 0x1eee2e68bfe8d6f 0x30ac3ac82bb0f25 0x1ade35b830f09aa 0x10c41df81ad00f1) (w 0x7c20c835906b6 0xc3c26a8c2b003a 0x25a458c4419889a 0x4ec55a84d9061a))))) (q (q (q (q (w 0x35bc1df843100f2 0x7c33c835906b6 0xdc00e8de1159e 0x4ee25b8419089a) (w 0x28220cca2d0015 0x1adc09d8139096e 0x4ec27d83a88277 0xef209dc3710d6e)) (q (w 0x38406c849106b6 0x7c1ac83bc8863 0x10c412786ed003a 0x1bb226ac4b5067e) (w 0x12d406c89e9049e 0x4ee453813a8d6f 0x1e4e42182bb1069 0x247a3e1c7530015))) (q (q (w 0x1e243c747c58532 0x36c06a83d88f13 0x165c6f9861c8f1f 0x174c37c83cf1c1a) (w 0xf3e1eb82990482 0x15dc52687890015 0x18ba37cc6e3006e 0x27842f2850d13c6)) (q (w 0xd243f082bd1a62 0xdc2bb844d0df2 0x5bc47d87888df3 0x28b400586f9047a) (w 0x15dc1e7830d0272 0x229c2e5878f006e 0x2a09dc3710276 0x7a41334371954a)))) (q (q (q (w 0x172e16c8d31079f 0x23d2312c6251a69 0x2c3c16e82c913f2 0x159c2dc8551110a) (w 0x19ac40888431082 0x145c28885150cf2 0x174c0a08625154a 0x145403e8125052a)) (q (w 0x10d465385ec8df3 0x154421ace3307de 0x1a742b782dd12a6 0x145c37c8bf7001e) (w 0x2c092899b0a2a 0x1be627886790d6a 0x21242bb82550079 0x2c37c8aa5007b))) (q (q (w 0x1be6552883e84ab 0x1a741ba80c31419 0x19e415e89f51062 0x31ec0a087368f13) (w 0x19a441880070b6e 0x2a2a0a0c2950cce 0x50412982950f12 0x27d43dc88308f13)) (q (w 0x2c413b82bd0026 0x94c14a87890f0e 0x249445447898282 0x9e415e801302e2) (w 0x1e1c05d80b10b86 0x94c4298059052a 0x2364395857e8177 0x213c27c84e50ace)))))) (q (q (q (q (q (w 0x21345098885028e 0xaf44c58c7b04f2 0x2a2c3a180c30b06 0x12e423780bb0046) (w 0xa5424981410f12 0x33433c8851102a 0x94c4298059060e 0x9042e98bbe8177)) (q (w 0x2ee05d86f88283 0xd4418819503f5 0x5a454582730cd2 0x2ec11e82e504fa) (w 0x1c8c0058253052a 0x2c09d825510aa 0x150c5298bfa806b 0x43c52640bb868a))) (q (q (w 0x215c0b4c7c10ea6 0xa540b44171852a 0x1cb42f5871282d3 0x168c209860b0eee) (w 0x2bd431d867b0b3e 0x33cc278869f0d3a 0x20ac757887310d2 0x284c0c0816910de)) (q (w 0x5dc4c5830703fa 0xaf40b88253052a 0x94c172885305ca 0xa541828cc082d3) (w 0x19a4558419584d2 0x3aba12ac83d008e 0x9a62db842b0c4a 0x9a410d805f1981)))) (q (q (q (w 0x5043ee4195832a 0x2a2c5108667001e 0x212c1868ad7132e 0xa5412a8195000e) (w 0x4ec0b4817104a6 0x254405d8a1c8283 0xd40b48141061e 0x2c12982950276)) (q (w 0xb9c11a8abc806b 0xd60058295006a 0x18ba0a0c6ed095d 0x109c34486a11722) (w 0xe3c14084a70cba 0x39242cc843b187a 0x5a633084610966 0x20c40b8cc9f12cd))) (q (q (w 0x1f44426814f02d2 0x6563ca883e82d3 0x86e3e78e330f31 0x159c0a7812f0229) (w 0x62c47383b10f2e 0x65410d80090232 0x45675386911156 0xc069c0d301d5)) (q (w 0x1bd439f8369069a 0x34342f7876d0ee2 0x31bc59f83f51242 0x20cc2b3814f18b2) (w 0x53c0b840038f9a 0x17ea075ce330f3a 0x1e34097817189d6 0x1a4400180eb0fa6))))) (q (q (q (q (w 0x303a001c07d1d4e 0x11cc015845b0dee 0x101c26c896708ee 0x301c22385f7195a) (w 0x14f43268140846b 0x8d4284801d1c92 0x64400a803f0106 0x75404786fb01ee)) (q (w 0x20e35980df0926 0x7ec00a84050109 0x259c14981470322 0x128435584d90c9e) (w 0x20c5c881db0bf2 0x20e72c80df1632 0x1a841eb84471cfd 0x1a1c7248b910a12))) (q (q (w 0x5a2042c6490d12 0x2c6408a86c70106 0x39645b3856d1d4e 0x20c00188348107) (w 0x1b1c0b486b3010a 0x4ec58c81150926 0x3964753856d006a 0x23a001cb67061a)) (q (w 0x8f45c887b10212 0x20ba041cbd1068a 0x6543e780ff01d6 0x171c122862116ee) (w 0x2102042c25d04a2 0x12ba07fc7cf1afa 0xe542d882850216 0x1794042834901fe)))) (q (q (q (w 0x1284099864d0cc2 0x171c5b38e591c92 0x216041825d04a2 0x4262fb84cd0a11) (w 0x11ca099c7bf0f2d 0x25320a0c66b1172 0x5043ee88611982 0x8741e080610266)) (q (w 0x14241a48447195a 0x12bc2868b190216 0x16c43018177050a 0x1aac325864d16ee) (w 0x2d9c1ca86b30212 0x136404185c71cb2 0x364c3554083899a 0x1f3c42087df0cc2))) (q (q (w 0x23c04284d90106 0x9741288e5916ce 0x47406f84288107 0x47c2848933099a) (w 0x198422883b5012a 0x128435586330c96 0x76c4d685f90b2e 0x9440418b9100da)) (q (w 0x20e2e38e5904ba 0x47c319896319c5 0x1b42fc859709b2 0x39bc7248c1d1722) (w 0x192432886890d0e 0x4ec00185c70106 0x432001c30d006a 0x2d34308818d0cb2))))))) (q (q (q (q (q (q (w 0xd0441840838b8e 0x1ce2042c7d1109a 0x17ec3e9408f81d6 0x23e077808f0f9a) (w 0x124c03e86b3010a 0x4ec26c8135022a 0x20c753811f006a 0xc11981d900da)) (q (w 0x2165b3830d1cb2 0x3fc58c86b3011d 0x47c2a6851500fa 0x21425085e50e6a) (w 0x76403680831d4e 0x3964001823316ce 0x1caa047c035061a 0x13bc26f802b168e))) (q (q (w 0x2d842b38b5509d6 0x1f5c3e487d50fa6 0x279c3b540959d4e 0xee460688f90dda) (w 0x192432986870966 0x3fc27588d51066 0x23c04a82710316 0x3a9c679811f006a)) (q (w 0x8cc0ec806d0106 0x2d9c1868e590006 0x21425085f70bca 0xd472c813b04d6) (w 0x8cc0ec806d0106 0x17945b3830d0006 0x355a001c0850942 0x49407480ef0082)))) (q (q (q (w 0x206442d884d0fa6 0x114179815280db 0x1f243ea8567024a 0x1f42042c9210fae) (w 0x3a9c03680851242 0x297c0fe82bd19e6 0x17941ca80fe80db 0x634128862b0b66)) (q (w 0x97403685c70c22 0x2102036ca5f0466 0x4ec03640858316 0xac2036c0350006) (w 0x2408c81330e72 0x2567268798811f 0x2d7c04780eb8f9e 0x3994319865908a2))) (q (q (w 0x173432f85f10bc6 0xc3401a825d00da 0xc52f823305d2 0x3541f1811280db) (w 0x2cc7308c5d0392 0x33c403885f10dc6 0x391474686e70106 0x174c53e83390302)) (q (w 0xb84119806d0532 0xd412e800314be 0xfd41a64003861a 0x34ca036cb61120a) (w 0x18fc5e2408389da 0x2ce08c883e811f 0x7c207fc08f04c5 0x3c0054109861e))))) (q (q (q (q (w 0x22ca085cd2f001f 0x12f41f8410d8862 0x95c060827a822b 0x2ce0598830823b) (w 0x2b32019ce950065 0x1f6a099c4450872 0x1ff20a0c7c705aa 0x4643fe415385aa)) (q (w 0x1ed407641698ff6 0x5c609281708317 0xa920c6c52d1081 0x158c2ae84450a46) (w 0x122a072c0e5096a 0x1a1c27f8661062e 0x75616489f88393 0x149c3ec80a10549))) (q (q (w 0xe82050c3250c12 0x19dc4b2405780ae 0x1f3c00482b083b3 0x13c43ed41f19572) (w 0x4943aa41fb83e2 0x1f6c34682358016 0x2a0f8c1fb03e2 0x194c24641fb9516)) (q (w 0x7c43ee42558c92 0x1f44295871083e3 0x1f72134c7dd03e2 0x346c0f887d10a66) (w 0x9a43e782bb0f9a 0xa92134c1f10fa2 0x15541fd841d038e 0x1f4415d87cf04d2)))) (q (q (q (w 0x1f3c07287dd03e2 0x3960f887d10576 0x1f340f884b70fa1 0xdec45141c781ca) (w 0x7c43e8831518d6 0x3943e681c704d2 0x1f4419286090fba 0xaec3e640e583e2)) (q (w 0x1f3425b80a0838f 0x7c645387cf0a76 0x22f42758da70dfd 0x1a343e842698fae) (w 0x1f6a0f8c03503e2 0x39435a81f10006 0x7c62e38c7281cb 0xe64016818f1a6d))) (q (q (w 0x9ae1248c38805b 0x19d2140c9bf1aa9 0x112c48742958b8e 0x185463286ca8563) (w 0xb9e29f8df485c3 0x98a12bc2570015 0xcdc10082cb1d0a 0x192453542e98666)) (q (w 0xc16190892e85e7 0xc5e4358009106d 0x34e2165c1230595 0x9b40df433989b2) (w 0x574005438f8376 0x9d613a800a82bb 0x2a13cc2790015 0x9dc00543b590ea)))))) (q (q (q (q (q (w 0xb96172800a84ef 0x2a13dc27b0015 0x304005427384e6 0x30e061800a8183) (w 0x2a136c26d0015 0x19a400543f18cc6 0x101e333800a880b 0x2a14dc29b0015)) (q (w 0xa5c005416382c6 0x94e129800a852f 0x2a171c2e30015 0x5ac005416582ca) (w 0x5b60b6800a82d7 0x5ba14ec25d0539 0x9740ba416f84ba 0xbbe12e82ee82eb))) (q (q (w 0x2a175c2eb0015 0x251c005441d92f2 0x10e6526800a8863 0x2a222c9c70015) (w 0x2944005448d926e 0x12f651d800a8973 0x2a080c1010015 0x131400544df95fe)) (q (w 0x13be745800a898b 0x2a291cb070015 0x2e94005453b9112 0x157612e8c308aab) (w 0x2a2b1c7bd0015 0x2e5c00545838e52 0x16ce403800a8b2f 0x2a2f1cd0b0015)))) (q (q (q (w 0x368400545eb947a 0x17e66cf800a8bdf 0x2a304cdfb0015 0x79c00540138026) (w 0x182e69a800a83cf 0x2a308c7050015 0x15cc005437786ee 0x150e2a1800a8ae7)) (q (w 0x2a310cb950015 0x327400541898312 0xb7e16f800a8c4b 0x942326cdf90015) (w 0x974730425184ba 0xafe15f800a8c9f 0x2a331c9030015 0x1ba40054667922a))) (q (q (w 0x170e2e1800a8cd3 0x2a33ac9510015 0x97411046a191d6 0x7d612e81f48443) (w 0xde20fcc1f90015 0x97400d437984ba 0x17e02f800a8037 0x2a363c8530015)) (q (w 0x9744d1446788ce 0xa8e151800a8dcf 0x2a01ec03d0015 0x2204005411d823a) (w 0xc2e185800a8dd3 0x260a05dc0bb0015 0xe3c005425d84ba 0xa401389928017))))) (q (q (q (q (w 0x21dc20b82b88053 0x99a15cc6790d7e 0x3543c1438f999e 0x36ac20c40d581b6) (w 0x20bc01b85770272 0x1bee320859e8df3 0x3012382c2bd04f5 0x18d46ae47118a56)) (q (w 0x91e09582468c6b 0x62082c3ed0209 0x209401888fb049e 0x14143764723896a) (w 0x17743cb472989fa 0x1cae44280f509b2 0x77a396c4f912a5 0x14d436441df83c6))) (q (q (w 0xdc1e546c98d16 0x212239ac4930f2a 0x1ce641d88550c46 0xdc3fd86230795) (w 0x20fc35988308e87 0x215239cc7390e86 0x1d4e40487438276 0x1fa39ac7390e6a)) (q (w 0x46422b47398ed2 0xa646688aa288af 0x1eca3aac52d01be 0x7323b4c5770a5a) (w 0x1ac3d2847506c2 0xa4c02a81a50322 0x1f6c3b4865b08aa 0x14b408d87390eaa)))) (q (q (q (w 0x2154404889301be 0xa02ac46f0aee 0x73639a80550d6a 0xa340c881b10635) (w 0x85c1ca865b0526 0x12b4254835d0266 0x28ac4438ce9190a 0x1ffc29680df096a)) (q (w 0x11bc02a81cd02d2 0xbe410082050e6a 0x3a02ac2f503fa 0x13ec566413380be) (w 0x12d469141b18a02 0x34720e6c52d072a 0x20fa0fec36f0be6 0x85e23786f912b2))) (q (q (w 0xd3410b8db90ff9 0x35f42bf83f50c8a 0x204412686e10e82 0x53c67786430086) (w 0x35e43e785bf129a 0x33bc321857f034e 0x10e3e785bf029e 0x236a10bc24116b1)) (q (w 0x5942c6431b8a42 0x8cc1a2434d8ba2 0x269c0f7862a8467 0x15fe714829086df) (w 0xaf40a987ab1091 0x18ae34688488ba3 0x297c315465b8f56 0x10a32dc65b0df3)))))))) (q (q (q (q (q (q (q (w 0x21044f880ef0332 0x1be41a4811f0cb6 0x210c3b285b30b7a 0x1f3c18786030c1a) (w 0xc3c34685b28087 0x16cc34681328b67 0xc3c02189a71092 0x91404a40438f9e)) (q (w 0x10e3e7883f0086 0x10c60b8243107d 0x30ec424830f0276 0x4ec02181d30c2a) (w 0x298425140438ffa 0x85c00986f90c2a 0x4ec187883f0086 0x4e416f40138ffa))) (q (q (w 0x25616687fc8087 0x5042a685130229 0x15a08ac7cf0fa2 0xada02bc551023e) (w 0x85e28583190be2 0x1e6a121c7bf0f49 0x1a3412142b78f7e 0x85c27f82b700c2)) (q (w 0xfec22684510876 0xdcc1e183bd00c2 0x328410b42438b9a 0x2cec2e68373189a) (w 0x17341b98922856f 0x140c0ca42df89b2 0xe841d78dd48947 0x128c12188551666)))) (q (q (q (w 0x7c1ad43af85be 0x15ac6ea8c1d0062 0x11344c485608947 0x14042518bc900c2) (w 0x90c1d7881f118e 0xbc3738c2c8487 0x142a1d7c37300ea 0x193c56e84c90f42)) (q (w 0x215404885cd075e 0xb7c1218623056e 0x2440588adc875f 0x1b2436d88568947) (w 0xe42c685e50c3e 0x260426484a307c6 0xadc42a83af078e 0xb7c12180910c46))) (q (q (w 0xe82048c5cd06e6 0x142a121c3d7070a 0x195c03881fd103e 0xde46168c5d04ba) (w 0x199404880150036 0x241a00dc5cd06e6 0x122432b84651976 0xdcc332801b090e)) (q (w 0x10ec094401b8b9a 0x1194191855d06ba 0xe4a048c5cd06e6 0x85a094c01d0876) (w 0xd741de8663089a 0x17341ad83d907ba 0x9761b9801b0cd2 0x4a6094844701f5))))) (q (q (q (q (w 0xade1bb86570a75 0xadc1b9812904b9 0x1f42094c5cd0036 0x15c12ec79b1c9a) (w 0x136446383df085e 0x15ac07d8451099a 0x173415b83e31886 0x6c33184c90cd2)) (q (w 0x15e094846306e6 0x15c1a686270015 0xf8c07d805300ba 0x118c6168669056e) (w 0xdcc2e6801b0252 0x3bc08f811680a7 0x118c33184c9099a 0xf0c026804f00c2))) (q (q (w 0xadc09483e300a6 0xdcc00d86690b9a 0x594608825c809b 0x10bc228804d1252) (w 0xf8c33184d901f6 0xadc09488c708c6 0x17341b9801b0cd2 0x13c458287da8037)) (q (w 0x10bc60881251992 0x2410d404d88a2 0x114400d84b3009a 0x14e1b981a8809b) (w 0x85a02bc42f0f51 0x4bc3cc40fb89fe 0x76a08bc8cb0012 0x240426b80f7182e)))) (q (q (q (w 0x1454439868b01ef 0x143417688491bc2 0x10bc2a8854f09b2 0x1346f8843b088e) (w 0x114402b811706e6 0xc8a026c01b0966 0xaba02bc46508c6 0x1ffc120891f0422)) (q (w 0x1ffa094c5cd0352 0xdcc0d481290532 0x65442a83bb0b9a 0x111c21d8057009a) (w 0x4a600d84b70966 0xd3431382970381 0x17341b9812902ca 0x972094c01b0776))) (q (q (w 0x10ec02b804d08a2 0x84600d84b7088e 0x5cc0a382990381 0xdcc0d487ff0482) (w 0x85e00d84b70b9a 0x30408e85e50a39 0x199410b8165069a 0x12cc0ca885506e6)) (q (w 0x13410881290776 0x12dc223843b00ae 0x2f5434d404d8036 0x30e40b9863f028e) (w 0x4762e6837305b6 0x12dc259819510aa 0x8744e841298036 0x79c02e87ff0016)))))) (q (q (q (q (q (w 0x3043c380710782 0x17341b988a90bc6 0x1a7a005c01b096e 0x2c26c84810e0a) (w 0x65442a804d0cca 0x179400d84b70966 0x24a432c8373069a 0x2e2e6812902ca)) (q (w 0x184c1e084231a09 0xf9c048816480bb 0x195c231892903fa 0x2e2e686650016) (w 0xf04028804f0525 0x227404981da80a3 0x24e3098541085a 0x194434581fd19c5))) (q (q (w 0x51c716862c83cf 0x1b442d388fb0be6 0xcec14942118b9a 0x79c10886150b56) (w 0x199403083b30126 0x12dc3e885cd06e6 0x2404129805f0036 0x16e02d83d283cf)) (q (w 0x1b442cb86510565 0x2f2430985470346 0xf041c0805b0742 0x213c75487ff03ce) (w 0x17c01a82531202 0x1342e683730cca 0x65442a883f0cde 0x6c25b800b0966)))) (q (q (q (w 0x5ac2c641a38252 0x4a40d181e78bea 0x55a0d1c3730b9a 0x1ffc0ca88550cf2) (w 0x12cc0d18857006a 0x55e094801b096e 0x83c13e85ab1a49 0x1634314863302da)) (q (w 0x17c01a8e2902ae 0x4a40f3800b009a 0x6c25b83730b9a 0x25662d80948017) (w 0x2f3c314842701f5 0xdcc2f88ba911ba 0x3ee00d84b70b9a 0x242094c54115f9))) (q (q (w 0xbbc4d2409188c6 0x132426686c50652 0x16320abc9010d16 0x25413341a38d06) (w 0x17c46e18009028e 0x6c25985cd06e6 0x244c1e04095809a 0x18cc31481b3045e)) (q (w 0x240404c83088367 0x16246eb858d0366 0x37c402685cd0cca 0x142a0d9c00b06e6) (w 0x92413242118996 0x8442c286650cba 0x6cc2f98479028e 0x84600d84b7012a))))) (q (q (q (q (w 0x85e42481431011 0xc6402e83b30125 0x21ca02ec65102ae 0x4942a685150d1a) (w 0x1364259805d0c56 0x6cc2f982111252 0x17341b98df1012a 0x176005804d0036)) (q (w 0xc6430985411a09 0x21245f3887302ae 0x17d432884b30d1a 0x23ec6e189290b1a) (w 0x6c00585cd06e6 0x6c25b8b32812b 0x9fc143897c8367 0x18ac2b585bb08d6))) (q (q (w 0x6cc00c83a10996 0x11e4005846f008e 0xdcc01883c10486 0x6c259804d0b9a) (w 0x17404a816f002a 0x108c6fa41b38cca 0x90c0d981570032 0x5bc00a80310782)) (q (w 0x12cc2e683730cca 0x17404a801b009a 0x55e599861c80bb 0x17d40d9c1ed0c65) (w 0x25402685cd00ba 0xc6db83ca80bb 0x12cc237805d01f6 0x2540a3804d0036)))) (q (q (q (w 0x18a4107815680bb 0x13644a985e50c66 0x148a04ac4d9042e 0x11c439858d0dae) (w 0x107a04ac4d9012a 0x5dc2cf81a10c06 0x16f406a8e291a4a 0x51c0b687cf0aca)) (q (w 0x370c00488ab0b12 0xd42c180950be2 0x1994237834700be 0x2c02684b70966) (w 0x1740f3801b0902 0x125a04ac3730b9a 0x167c43c81790e8e 0x55e2b28afd0c06))) (q (q (w 0x55c2c481d90ccd 0x15442a6840d0a1a 0x212442185bd0262 0x17c3b287cf0026) (w 0x12dc497850a82af 0x13407d81e71202 0x173400d805d012a 0x151a0bcc5f306e6)) (q (w 0x4946a5850d1132 0x7663e388030b7a 0x136434f869905aa 0xfbc2878a9883db) (w 0x15442a68c01081a 0x83e26c8aeb0256 0x4942a88b470869 0x7642de869d03d6))))))) (q (q (q (q (q (q (w 0x7b410787c71006 0x242a0ecc56509b2 0x1534669850d1132 0x1fc40488670262) (w 0x16342b2816d03b2 0x15bc0ab81790b12 0x240423c84d90cca 0x1d941b985cd03ce)) (q (w 0x12042c184b300be 0x2c02e8035038a 0x6c026809501f6 0x91409a80a280bb) (w 0x24bc3d2829d0632 0x1f6c4948e331286 0xc8400585cd02de 0x1fe02680fb19a6))) (q (q (w 0x238c14c809b1135 0x11bc2b7807f0326 0xc8435a805d0cca 0x47402680fb19a6) (w 0x3da03fc01b0766 0x378204ac68b0a72 0x3ec08e807f0126 0x6c23d8095009a)) (q (w 0x2c423e407f80ba 0x7f447d81f50612 0x1341b9866500fe 0x2bf203fc32100ba) (w 0xf0400c8bc90c26 0xbc6ea88fb1252 0x25403f80150072 0x13425985cd06e6)))) (q (q (q (w 0xc8400d847b00ba 0x17d40d9858c805f 0x1fe02685cd06e6 0xbc00981a91091) (w 0x6c25985cd06e6 0xbe03f804d01f6 0x82028c05b00a1 0x38dc132405b899e)) (q (w 0x24e315838100ff 0xf040da81ab0afd 0x12cc02680b10126 0x11c2f881470036) (w 0x5bc005846f005e 0xe41b985890bea 0x24e33285cd1252 0xf040c1806100b5))) (q (q (w 0x2c026809306b6 0xdcc2c485f502de 0x173449480390cca 0x14c3e287fc80b7) (w 0xf041c0807f1092 0x5bc02d818500e2 0xe402385f10bea 0x11bc4948589028e)) (q (w 0x1342e683730cca 0x6c259802f0016 0x2c156862a80a7 0x1740a3801b0966) (w 0x5ba02dc0530b0a 0xbd40668cdd0612 0x1af4360887f0c06 0x99431f805b0a2a))))) (q (q (q (q (w 0x12cc1a3804d0b9a 0xe40a380530036 0x2c237802f008e 0xfb4747854e8073) (w 0x49455580ef0de2 0x14202dc51504be 0x1fe1af80519c52 0x219c28a817f00b5)) (q (w 0xd1c424886b10e6 0xe46e181c50d1a 0xdcc01780530ad6 0xbe005801b0966) (w 0xf540418dcb0e39 0x16f426e84ed05b2 0x1f3c57689531a62 0x250442288491086))) (q (q (w 0x10946828047038a 0x1d941e083811792 0x102460e80150062 0x59c2f285f10bea) (w 0x194c22a80570122 0x22a4494858903fa 0x1994237802f19b2 0x6c25985cd06e6)) (q (w 0x5602e800b009a 0xddc232805106b9 0x1740268cd91152 0x94c1b985cd03ce) (w 0x2641da401b802a 0x17340f3826d1c52 0x54005801b06e6 0xbc03f8928805f)))) (q (q (q (w 0x94c00d80c10186 0xdcc026801503ce 0x346413240158b9a 0x4543ed401b832e) (w 0x1f443e3812b0f92 0xbe2a287db09e2 0xcca01cc45711cd 0x14c42b0404d8502)) (q (w 0x39f2028c441026e 0x1f7444284f909ca 0xccc11282f51856 0x1f1c0a08127015e) (w 0x39420487c90fae 0x188c3e780390012 0x92028c0510f1a 0x894397806301e6))) (q (q (w 0x1c3402683370dfa 0x12ec0d781370f1a 0x50401c87c90fae 0x1f1c31187cf0012) (w 0x98c33140258142 0x1d346c4864508aa 0x19bc34e804d09ca 0xa941f4836d0cf2)) (q (w 0xe43e487d7004a 0x240a0805106f6 0x2843e386230f9e 0x2846d74025889a) (w 0x14cc65e4025804a 0xdec01287dd0073 0xba012c4b700a2 0x3943e3402f864a)))))) (q (q (q (q (q (w 0x24249802f009b 0xc6a017c0250fa2 0x13b426e81e30e5e 0x2f1409886e5066e) (w 0x19ac33c82cf110a 0x29420689a080a3 0x14e34e867b0aa2 0x4c40a0805789e2)) (q (w 0x1f443e480e50f8e 0x1f6a012c691004a 0xbc3e780250d66 0xbe0258ce0804b) (w 0x943e681410c6d 0x2a744b3404b8fb6 0xd840a3899280bb 0xcca031c5890b16))) (q (q (w 0x1914088407f83c2 0x1d1443c40839116 0xf2435f87130c76 0x7fc31a40918ce2) (w 0x16ba049c67115ee 0x943e6826909d6 0x28601281c6812b 0x1f3409880950da9)) (q (w 0xfac37f4025804a 0x94026409588ee 0x28c05087d08147 0x28e34b84768143) (w 0xcf4152852d121d 0x3a406688870096 0x2843e784b50246 0x12e07287c7089a)))) (q (q (q (w 0x13402580250fa1 0x5ac17986aa804b 0x11fc18383f10bfe 0x464004883c8097) (w 0x15a2026c8a71096 0x146c20a40a18dc2 0x92052c40f0c0a 0x13c434040af8c16)) (q (w 0x3ce346883a81cb 0x3de3cb81190f31 0x3ee01b81230ff9 0x18bc04186170919) (w 0x11c421f8337043a 0xaf42f880370ffa 0x1a4c0fe87588223 0x44462886510d0e))) (q (q (w 0x1514005865f105e 0x5f4308400b81f6 0x47c15e81370852 0x140c417847109b2) (w 0x28443ac40fb8016 0x10a427085cf1c3e 0x31443438689026e 0x2e005811f01f6)) (q (w 0x2c24075823f1a25 0x288c469847109c2 0x704012400b8016 0x3ee0b2802481d7) (w 0x1dac3b785bf000d 0x4562de80068223 0x338a08ec1bd0049 0x294c1fe8b5318d6))))) (q (q (q (q (w 0x183418a86cb0d16 0x2bf45bc41278b8e 0x14f429b8ce2826b 0x31340e486ec8283) (w 0x1d8a0abc39708c2 0x8bc30e4165882e 0x120b3c6290c66 0x10419982cb0402)) (q (w 0xb3407780e9066e 0x1324201875882db 0x5e6522880882df 0x60e3cc82bb0f2d) (w 0x293a0cbc1310f35 0x1a3a0d4c3910c1e 0x1b620d5c5e707e6 0x2fa0d9cabf04be))) (q (q (w 0x38c40b741bd86b6 0x240444a84df1186 0x1a14564416f87e2 0x71e24183d48383) (w 0x5b20e4c65f115d 0xdf401241d98262 0x78e4838a8483c3 0x72400741e786b2)) (q (w 0xd641af8543004a 0x1dec23f80370f0e 0x12c007802483db 0xd640f381ed0c42) (w 0x1e0c01b87870cc2 0x1dea025c77b0012 0x136459141e78012 0xd74098835b0cc6)))) (q (q (q (w 0x12c3ba886d0f0e 0x79c3c1877b06b2 0x78c0f387830966 0xd6433081e70f06) (w 0x1d5c010404b8ef6 0x17ec012812f0ba6 0x1dac3b08967029e 0x1dbc1af83590392)) (q (w 0xefa0f1c77b0096 0xdc226877512f6 0x12c1ac835b0a12 0x79e3bd83d907c6) (w 0x17ec0f181310ee9 0x1dac3b0817d057a 0x1dbc1af83590392 0x78e3c3877b0096))) (q (q (w 0x12c08981e7096a 0x1dec1ee83d907c6 0x35a43ba41e789b2 0x12c3b786b50006) (w 0x354c65b41ed8ef6 0x1dec1af835d112a 0x7fe2e9802483eb 0x11342dc84d504e2)) (q (w 0x1dac0f6878703e6 0x44c1af83590392 0x1e043bd81ed8096 0xf641ee81e703ea) (w 0x381417441e787c6 0xf8c0f641f58e9a 0x7b63bd83dd07b2 0x174c0b3844d03c5))))))))) (q (q (q (q (q (q (q (q (w 0x16544b3814f004a 0xd7c1ac81c90ed6 0xf7402586b50ede 0x7cc0f141678ef6) (w 0x7b426c86a502ce 0xf641f1804b0226 0x59e0f3877b07ba 0xd6c1ae83e503c5)) (q (w 0xf8c08981670f02 0x12c3bd83dd07b2 0x2d1c4ad81f483c7 0x9419787750262) (w 0x136427384db04e2 0x19b42b385b903c6 0x2de41f287850f0e 0x7243b581670f02))) (q (q (w 0xd641a7835f0ec2 0xf8c089835d06b6 0x1dbc1ee83d90ef6 0x115c1d841678096) (w 0x79e22b831683c7 0x115a06ac0df01a9 0x14b40a041ed93ae 0x4b609681968283)) (q (w 0x1f620cbc5db0441 0xc4c11941f3896e 0x83e00a857283eb 0x1b1a108c6730b21) (w 0x19cc4a5421784a6 0x8862ea8cd48437 0x2d2112c623186d 0x175454c40b5816e)))) (q (q (q (w 0x24e1018092816f 0x1b9207fc2cf01fd 0xe0c05242338cf2 0x1162b38044814b) (w 0x92121c25312ed 0x8e40124237846e 0x57e0af80248473 0x920aec15d0049)) (q (w 0x904012422d845a 0x9762e780248483 0x92132c5c90049 0xa6c01242698532) (w 0x8be117802484db 0x9203bc0770049 0x58c012407180e2 0x9fe14b802482c7))) (q (q (w 0x920c0c1810049 0x5840124187830e 0x1d603a802482c3 0x920dac1b50049) (w 0x6e40124185830a 0x6de0db80248373 0x920dfc1bf0049 0x64c0c840258376)) (q (w 0x1e60c980788323 0x44a0c9c1930539 0x12c1ee83e3037a 0x6ee3bd835d07b2) (w 0x354007827f1575 0x4640dd850d0282 0xf8c089865d0ede 0x94c1ec804b07ba))))) (q (q (q (q (w 0x1a843c0866b07e2 0x1dec0b3835d06be 0x1dec1ac835f0392 0x44e4a987808097) (w 0x2fc28687b70281 0x12c1ec835d06b6 0x6ee25a8d5882cf 0x59e00a81670edd)) (q (w 0x6f620380fb0b1d 0x1dba0e4cdab0095 0x9040df4281802a 0xa5e0c385b0850f) (w 0xa661ae835b150d 0x14341ad835d0315 0x184259876f033e 0x154421783c1077a))) (q (q (w 0xf8c0dd8ce30096 0xd6c0ff83d907ba 0x1dc39d418b86b2 0x18414c429b83fe) (w 0x13a43b784b30786 0xa6c010812f0316 0xd640ff81bb19c6 0xf8c1ec835b0096)) (q (w 0x6143ba402187ba 0x23e0478c74825f 0x13c41a781311271 0x6f20c5c7870096) (w 0x36ec08941bb84ba 0x18341ad85ac8227 0x24420dec78106be 0x28e02e85790146)))) (q (q (q (w 0x6f214cc68d0095 0x14cc3c041bd84ca 0x136402582db110a 0xa6e1ac89070912) (w 0x13644428dcd0f01 0x241c244825505b6 0x9561ac804b0536 0x241c24484d912dd)) (q (w 0x9543ba83590096 0xa643c34255896e 0x172c3d1425584aa 0x9540e4876e8533) (w 0x4ec4e887748393 0x1dac2b385a30332 0x19b42db81ff0b9a 0xefc3c283c70702))) (q (q (w 0xd64154844d096a 0x66607780610096 0x6660cc88a71259 0x13c41a780d10a99) (w 0x1e1c3ba81310096 0x840b3800e81a3 0x6643c381c90926 0x1e141ad811282cf)) (q (w 0x6ec2c485bd0bca 0x7241af8359080e 0x1e1c27480070b6e 0x12c0b387830576) (w 0x1e1444b81bc8227 0x44c3b581110b72 0x11bc00382bb0f0e 0x3562088c1670f06)))))) (q (q (q (q (q (w 0x1dd41ad818b096e 0x7241ac81ff006a 0x4443b781670f06 0xefc0d680788227) (w 0x34425b844d06b6 0x7241ac8781006a 0x1e608981110ede 0x335c22e825f0e31)) (q (w 0x159c05281ab0e9a 0x74438d86790cde 0x12dc1ad8d6e81a3 0x62e088876f06b2) (w 0x1e1c28a86f1012d 0x1dfc06887850316 0x2c043978d4d0e3a 0xd3c01a87750246))) (q (q (w 0x1e0c33781c90ec2 0x12c33c811302ce 0x1cb2025c76b00f2 0x44414040798bce) (w 0x295c42f404b8096 0x61c132802481a3 0x215407285508223 0x18ca089c42f089a)) (q (w 0x44a0c5c3c10b0e 0x62c228844d025a 0x940df82691012 0x38a44724025802a) (w 0x8bc11c81db04b2 0x15dc2de8071004a 0x961ce801510ce 0x9a4089c7e304fd)))) (q (q (q (w 0x28ba0c5c187025b 0x16c432c818b01b6 0x17842df81870732 0x63c2a5418b90be) (w 0xe5c2bb418f830a 0x63c0c58015004a 0x6d40648166804b 0x232c077418b8062)) (q (w 0x59c47d86b710aa 0x18403a80770316 0xa1a0b3c0150aee 0x19146e2418f84d2) (w 0x6ee0c787e2836b 0x6ec13f80fb0239 0x70c43385bd02ce 0xa3a0b3c0150aee))) (q (q (w 0x5d412d827f19a6 0x209c0ec41bb8096 0x8e404802310d6 0x63c011894f10a9) (w 0x8e018816306ea 0x1dc066811701d9 0x63c147885500c2 0x96c3f182690276)) (q (w 0x8c02581bb02ba 0x8e0b3885f0b7e 0x217c2df812d0371 0x9ca018c02302ce) (w 0xa3c0f780b10fc6 0x96412081130516 0x1de11c822f03b6 0x1d408e8a8304fd))))) (q (q (q (q (w 0x90440480770ef6 0x217c2df80230062 0x1d459a402382ce 0xd942598b210786) (w 0x16fc2f08023072a 0x2fa011c16710be 0x19643018b5f063e 0x195c0f8860d10e6)) (q (w 0x8c2bb83950b62 0xc1a011c1670bc2 0x9a408e828b02be 0x48c4678b5e8063) (w 0x1de404819304a6 0x2c616680e702d9 0x2c2011c0250045 0x209c43580258246))) (q (q (w 0x44e3d786de81cf 0x45e25783a50951 0xc42096c26d0689 0x8bc0ed415f8c0a) (w 0x9a450e41678472 0x14b4417416d830e 0x22e04581908327 0x6ee24982511155)) (q (w 0xa3c17a86591411 0x61c2da80cd0522 0x16fc55f80a08387 0x158c33487868143) (w 0x1974242871e8393 0x96c37684d109a6 0x45c3c38be90ada 0xdd41b6849106ca)))) (q (q (q (w 0x248208bc46111f2 0x1940d241d1859e 0x9941ca844e83b3 0x956606864e83e3) (w 0x10142458bd304ed 0x45e08b81c884db 0x5d40ed82590061 0x6fc08e8237045a)) (q (w 0x45a018c265030e 0x45e23088f9002a 0x6fa0bac79510a9 0x726148828f073e) (w 0x964148818103b5 0x3aa116c9771202 0x36ac41842778472 0x61c13281be8503))) (q (q (w 0xa6e2df894c850f 0x127214ec2c71951 0x472152c49f0822 0x7bc0dc411d8392) (w 0x181c46041c98516 0x35843d642a985f2 0x27e435f8311116a 0xab633c86710ace)) (q (w 0x1cda157c51502fd 0x14d467142b3802a 0xb2e0668c90856f 0x213216fc2bd1a05) (w 0xa34134814f002a 0xc3c13182670492 0xaf416f883105d3 0xb7e42a803501be))))))) (q (q (q (q (q (q (w 0x4b612083150259 0x94c33a80bb0515 0x64205dc30f0da6 0x8f42ec899d00b2) (w 0xd140fa82411722 0x74c1734059861e 0x30e20c8c1270322 0x9a40c880e90596)) (q (w 0xc3c09380bb00b2 0xd2411e82e68323 0x6d441841d3823e 0x30e40b982e9029e) (w 0xfc0708b3905b6 0x16413481d30322 0x215416f830f0176 0x60410b403f824e))) (q (q (w 0x6520c8c2e5075a 0xb820dac85509de 0x704354848d07f6 0x7061f886850bee) (w 0x20c20e9cdb91099 0x74c5e7808309fe 0x53c041884c83a7 0x338c5d488311b6e)) (q (w 0x6d40ca804903a6 0xc72041c8550ffe 0x19845d48599056e 0x1c3c55741b58092) (w 0x7fc2fb84470942 0xb340be84d91cf6 0x65404181b51062 0x1b220dac7ff10aa)))) (q (q (q (w 0x7042468acd0c2a 0x1fea0e9c13f0092 0x136427f81f582fa 0x74c09f8bcf057a) (w 0x2ea40fa42178f56 0xaf426c8217159a 0x74c09f8049179e 0x53c44641d38f56)) (q (w 0x166134805883eb 0x115c42f81f5001d 0x17d429a86c483eb 0x1b8c48486331bc2) (w 0x38cc3d2824508a2 0x11bc2bb81f50b9a 0x3344d9826283eb 0x542f04217981e))) (q (q (w 0x7400f8198847b 0x66628284fd0032 0x2342122c0370ff5 0x257416942b78b82) (w 0xb4e3068b530597 0x7c00e80190095 0x76046808a8033 0x7e29385310031)) (q (w 0x22e15e84d902f9 0x14cc046c4b71805 0xb860ae841c85bf 0x119a172c8e90665) (w 0x38613f818501c2 0xfc413f82eb05c1 0xb9e39987fa85c3 0x5ba174c27f0aa9))))) (q (q (q (q (w 0x70400c416f8972 0x131413f816e85db 0xbbe25f8d8282df 0x2034278828300a5) (w 0x180423b40538256 0xbce2748967113e 0xbf217ccd770aed 0x24bc00c426f84de)) (q (w 0x2ae442a42fd9856 0x1bdc22d8958860f 0x3bc01480410613 0x1ad45a5431381d2) (w 0xbcc0518800862b 0x35a418a84e9130a 0x7a42c942f383fe 0xe3c48882670146))) (q (q (w 0x1ffc0da82cf01fe 0x15e470440a385e6 0x99c48884f303d2 0xb3c4b780ff071e) (w 0x662179c0e703d3 0x306417983178092 0xc5c07342f38a56 0x28a18cc52b1832)) (q (w 0xad40be42f385e6 0xbcc60c84d9062e 0x2c2051c0a30a56 0x1fec40688370262) (w 0x20ea0bec0a31062 0x113462f83171236 0x28e051817d096a 0x35a40ca81e910a9)))) (q (q (q (w 0x36ac2bb417d8146 0x5f40f482f8856b 0x5a415a417d8146 0x1fea051c0a302fa) (w 0x20dc058405380a6 0x28c3fd8123101a 0x14e029883a8163 0x2520bec0b105d1)) (q (w 0x9da0cfc19f081a 0x184066824302ba 0x7a613f80ef01d2 0x5be003816f0aed) (w 0x5bc274819f12ad 0xb9c422883f0262 0x5be00380b102fa 0x67e2c6836108ed))) (q (q (w 0x11cc06684551485 0x36c4238417982f2 0x15dc26285330c12 0x5bc0be82e70d5e) (w 0x21a0b7c0b1000e 0x3aa062c2d5018a 0xcdc077821d00c2 0x9fc07d80af057a)) (q (w 0x13a44c68d108487 0x68a13bc0af057a 0x21020d1c98f06c2 0x464455820f0b72) (w 0x90e09182428233 0x1cdc0728af90189 0x4642bb81230486 0x5f40b785b70162)))))) (q (q (q (q (q (w 0x202413b823a818b 0x2c406281690ffe 0x68a062c17d02de 0x3ec2bb85d109ee) (w 0x1e4c2dc88410232 0x16dc0be80c50576 0x21f2062c0b102de 0x7bc0db41198256)) (q (w 0x48c0f441698512 0x2c406287fb03fe 0x31629a80188163 0x5be131844301d1) (w 0x5f60748dff01dd 0xd2c15e811f02dd 0x904187826900b2 0x14e400c40598162))) (q (q (w 0xbc430a8c1707fa 0x4b423f8909075a 0x2c402c81ff0482 0xa5c32c88e080b3) (w 0x1641ca8265030e 0x38e41b788c28163 0x112c00c412d8c1a 0x308c32882d30756)) (q (w 0xa5a0b7c5a90a56 0x9941ca816d0cb2 0x10820d1c0590146 0x343c6c686590212) (w 0x9a40c3816d167a 0x28c02c8577061e 0x62051cdab0346 0x42602481c10d92)))) (q (q (q (w 0x68e03880750379 0x94c13f81871bc9 0x28e05181bd80b2 0x1620f4c52f05d9) (w 0x28c058882f04a2 0x1640c38a828163 0x9a41358a1c83df 0x2c441d81ef0ff6)) (q (w 0x1660518059030e 0x22945ba816703ad 0x9943068533113a 0x1640de40a38b52) (w 0xb1c33e84c680b3 0x6f620883868163 0x5360a68d791325 0x15da0ebc36b08e9))) (q (q (w 0x2e442f41ef87c2 0x2e602c85bf17b6 0x7bc107809d10cd 0xc944de81b483df) (w 0x13ac08941b5859a 0x1940f2815b0e0e 0x23840bb81a50342 0x1eac2bb882704a6)) (q (w 0x26f42b78b39057a 0x16422b800f0262 0x20fc2778854841f 0x83c2de81ee8487) (w 0x1640da8243001e 0x4a0dac45705ea 0x219a0f7c457062a 0x16f405c809d03a6))))) (q (q (q (q (w 0x7d440440b980b2 0xc1c55c81f483a7 0x115c0da80131696 0x21320dac0590d6a) (w 0x36ac0da41f5813a 0x90e0fe8018841f 0x16fc427805f1099 0x27440da42778b7a)) (q (w 0x123c04e88008513 0x16fc01a8803052f 0x56a15ac5b70b7a 0x6945e181e500d2) (w 0x200c2b781770342 0x27cc099800f0bf2 0x16435a823501be 0x83c15a82c78926))) (q (q (w 0x1ad417f87310e02 0x13a414482f500b2 0x126c401420f836a 0x16f42df8dab006a) (w 0x1641078013000e 0x20fa107c289036a 0x213c2de8007007e 0xa2410787ff024e)) (q (w 0x6d602c81b50d22 0x2a5402481c10189 0x2fc40e7869e8093 0x35e423b40c589d2) (w 0x227c2c984768383 0x19240fe41cf89d2 0x1dc145420f8ca2 0x219c10780d102ee)))) (q (q (q (w 0x1a2c301860d0032 0x14ac36686cf0caa 0xbd461580590aa6 0x6d417c8325036a) (w 0xcdc4e4869c80ef 0x1a6426c8c18841f 0x56c38487730bda 0x8140d081a5004e)) (q (w 0x83c16782c30b42 0xaec03e80590d6a 0x112c1f4867700ee 0x14ac366868b0032) (w 0xa260da82f51856 0x16841028a5714d1 0xaec03e820f0586 0x64144844b0d22))) (q (q (w 0x19dc34586030c1a 0x1ad429586cd0d9e 0x1dc17a81b51856 0x19dc0a9820e8513) (w 0x14cc17e89ef0896 0xc940da82bb05ea 0xb2a03bc0770512 0x18346e482950b8e)) (q (w 0x4ec4044289889a 0x4ec0fe8800856b 0x1a2c00c86510c92 0xbd42958c2b0d9a) (w 0x6d403b82bb0026 0x295c05d880283fb 0xa8413782050536 0x7f427b869d057a)))))))) (q (q (q (q (q (q (w 0x180c03e80590d6a 0x183415a86cd0cee 0xbd42a9852b0d9e 0x6d403b82bb0026) (w 0x1944345824280ef 0x5bc3668bdb0c92 0x16dc61580590a56 0x2ec14487928177)) (q (w 0x299a05dc0590b7a 0x7742e2416f8a56 0xbd40da80bb00ee 0x21520dac86500ef) (w 0x74e557805903a6 0x19041f98d170b45 0x69423984770c7a 0x53405889350536))) (q (q (w 0x2c633684e90f5e 0x1c1c0bb81d90225 0x70406f82c70bf2 0x1f402c86b50162) (w 0x2c627487f7000e 0x2c4401860d0269 0x2c60da81d30ffe 0xfc2748dab0469)) (q (w 0x6d40e986910162 0xfc3ff40b18a7e 0x5361878808826b 0x2c20ecc30d03dd) (w 0x217441f40b18642 0x1c03b80b10026 0x1dc16883308163 0x7640e940778162)))) (q (q (q (w 0x7be003801303b3 0x7bc27482d91c01 0x74a0a4c0590292 0x1ffc480803f0d22) (w 0x2f0a01fc0070026 0x17e40bb81a103ca 0x4cc06f89f31006 0x13a402c86b5046a)) (q (w 0x4c01f81ef0292 0x2c40ee8077000e 0x7ac34c403f8642 0x2a5415a40778d3a) (w 0xc5c60c40b18a56 0x53405841338a56 0x4ce6d580b18266 0x7043d786411b21))) (q (q (w 0x19b427b89df15ea 0x2c403e87f71006 0x1834301816f03ba 0x1c009852b0d9e) (w 0x1f0c01f81b500b2 0x6d4009852b0266 0xfe190803f000e 0x217c5bc864b0259)) (q (w 0x1642df85b7013a 0xd46d580b8813b 0x16dc14b8803061e 0x2e602c85bf0b7a) (w 0x16f44018dab0069 0x2e4009845700b2 0x123c6a487fe8267 0x2e400984570b6e))))) (q (q (q (q (w 0xfc0da80b98266 0xfc19080ba8293 0x35a4041403f8292 0x2ee6d58059064a) (w 0x22f420684c31219 0x2ce407285510a9a 0x1c03e80490246 0xc9404180bb0ade)) (q (w 0xfda024c32100b2 0x1d7c3b680c5065a 0x13a4579871b0dba 0x12635780488177) (w 0x1640928b39039d 0x764274856f15b2 0x1a4409a803f0092 0x312a024c04903b2))) (q (q (w 0x205c321824b06c6 0x3a062c14f14f6 0x1c02c80831ad2 0x20e35783250092) (w 0x1c02c8dab001d 0x20c0ec8691026a 0x143426f40498092 0x4c2bb8d69010e)) (q (w 0x15bc0854083800e 0x87c11180830176 0x124009883f044e 0xfc02c800700fa) (w 0x33ac05d88668093 0x87c111879f08a2 0x4cc4278863044e 0x16dc2de85bf17b6)))) (q (q (q (w 0xfc10e80590092 0x42430a848c8107 0x87c05d40878f56 0x2ee2748ad9044e) (w 0x15dc420865f0259 0x1642df85b7013a 0x1240418457013b 0x20c697805e8213)) (q (w 0x216c05d410b8212 0xfc02485bf0216 0x12405c810900b2 0x115c02e808e8173) (w 0x7d43ff883f04ee 0x16fc0ce80b9024e 0xfc02c80830092 0x361a02ec3190093))) (q (q (w 0x217c3d285f508a6 0x89c024821d09be 0x1c9402e803f00b2 0x15da02ec0490a56) (w 0xaec02e88410016 0xb34062405d8092 0x13640bc4083843e 0x20c26f84b51832)) (q (w 0x17401f8059064a 0x12417c80490a56 0xaec058801280bb 0xc5c5e740838092) (w 0x274433879310b2 0x20c02e85bd0b7e 0x17602482bb00b2 0x172041c5f50f75)))))) (q (q (q (q (q (w 0x116c1cd408f8d5e 0x2b444008af51672 0x3064041811f09b2 0x7743fb88030e22) (w 0x87403e87250276 0x4c295805d007e 0x16402482bb011e 0xfc10e829480bb)) (q (w 0x14a01fc05d0092 0xfc4188325164a 0x2f3c13888328093 0x20ec02c854d09b2) (w 0x176286812b007e 0x18540918b8d0c49 0x20ec19089a700ba 0x14344d0850d007e))) (q (q (w 0x12601f88310092 0x14e1928b1d00a5 0x12401f8d771075 0x83c69c892680bb) (w 0xbf434e844b09b2 0x14cc4f783210cee 0x164024805d059e 0x149426f405d807e)) (q (w 0xce43cb408383d2 0x19dc14180f50d3a 0x20ec02c832513de 0xfc024805d0106) (w 0x16f402988348093 0x14e01f80590092 0x18342d482b70031 0x174029883080bb)))) (q (q (q (w 0x20d44198dbb0722 0x16402485bd0b7e 0x38cc3cb4049807e 0x1fec079813f14ea) (w 0x14e01f80590092 0x1f0c20c810f0871 0x1243fd883100a6 0x4ec3fd4053807e)) (q (w 0xfc024805300b3 0x12627f8018807f 0x14e09582d500ad 0x15e10e8061036d) (w 0xfa02ecc0f10a9 0x13ac41e408395c2 0x27614e8298811f 0x106c00c856d0169))) (q (q (w 0x193c4838c3d189a 0x96414640b188c2 0x6205ace2903b6 0x2e6158833d14ee) (w 0x2c205dc2550915 0xee42438c0d06ca 0x2c633084610966 0x12d4443824f0031)) (q (w 0x3ac5948c88818b 0x3ae0ff804b00ea 0xcf450886ed0449 0x1ca41ff40f3896a) (w 0x42e28080188213 0x76142801d0235 0x14645f282110f45 0x9a40d18030821f))))) (q (q (q (q (w 0xc635a816d04b6 0x380a093c1610841 0x19c36f412b830e 0x4b621e801880cf) (w 0x1c603a80710095 0x6203ac7671079 0x8cc40d41339ce6 0x4fe4558866826b)) (q (w 0x22da0a4c0370ff9 0x36ac41e416d8822 0x5e6122883a82df 0x6766548d7b04cd) (w 0xbe2ce802f0b3d 0x21ca0a4c1491091 0x68e24987e10012 0x23220dacaa704c5))) (q (q (w 0x6de3d18a1b02ca 0x70643480831085 0xaaa009c0131095 0x6e40c580bd0cb2) (w 0x9941208269031e 0x264408840bd830e 0x21cc04188488223 0x124c0f0813e8317)) (q (w 0xb642f48d30831f 0x1de45c18096839f 0x766629802483a7 0x21da0f0c8110049) (w 0xa743d188c902ca 0xa2a0b2c66b0b96 0x86c427818704d6 0x21420f4c30d04d2)))) (q (q (q (w 0x2052065c5d70196 0x20c3fe41eb984a 0x20c42b41ef9016 0x140c05c41f5907e) (w 0x20c41541fd8962 0xf3c0da42059022 0x377c14d41b585b2 0x83e33c866b15ee)) (q (w 0x34a024c5070091 0x5641268001004e 0x1bda000c26704c6 0x98c133824d004e) (w 0xb1413140278082 0x130407440d38496 0x5260a4883e844b 0x215a11ac1791061))) (w 0x62c0a48083009a 0x9b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,723041006976861454567500775464),(1,17047724225),(2,262463237818372264577114095620),(3,6980034645),(4,16980287575),(5,1139536614907363414),(7,1026874047126208553),(9,117656200593472),(10,1876181),(12,14631420108),(13,2150190453584401429969158661021700),(14,569519520464859544133446017065),(15,8302039254647753506976),(16,968354193227153448),(17,1135034660587274345),(18,58278545989685),(19,3173137251242355122185),(20,46732801024005),(22,130857387409543),(23,19608344265358635009359050810507755560),(24,9408879934463071920168),(25,8560302679978654875781),(26,1581108),(27,16980385985),(28,140202833838293),(30,1135024766794563636),(31,2089172),(33,123708011642932),(34,531481387656806407),(35,139649050722388),(36,139103053717710),(37,9798992004),(38,7121010734181099683904),(40,38388006936217794929762357),(41,68725986836545),(42,572025328839942191),(43,6789149506826500636681),(44,123709285892160),(45,38387748681800764405334022),(46,138553498501142),(47,15504023604),(49,73753182904656193364074549),(51,14942159947176888836102),(54,97926828775478587331739657),(56,9799016488),(58,1144037464882528343),(59,68727664771117),(60,69827377799245),(62,876630),(63,35738289020960),(65,2089175),(66,139103523487844),(67,1148557008570081332),(69,121508719140917),(70,123709958037664),(71,1144030862041161821),(72,21103725760616665366321801553984733228),(73,572014334193311791),(74,3911124121526823665696),(75,110621398517237324282839118),(76,1237089),(77,450407795855368232),(78,38388006936199652786479150),(79,8228184702363708260488),(80,2048731366867555177328948107427846),(81,140203236532264),(82,572025879065714767),(87,125906698272808),(88,1139531666433941557),(89,1139533865390080096),(90,101166748106902),(91,32946918338680239438708780),(92,9335065933273747882199),(93,73752592536779443454271541),(94,127008022994984),(95,122060220809414),(96,117107988783156),(97,117107988668468),(98,123709488201878),(100,118209849376915),(101,1008876143908839511),(104,9298185902041758228518),(105,483381),(106,10134519894),(110,1040453574210543748),(112,118206560108584),(113,69826371084375),(114,138552692973661),(115,138546787131445),(117,68010047175521831861927976),(120,1148519071996018854),(121,1139538264174813360),(122,68723839148049),(123,1139528367697166352),(124,1013430876934627473),(125,125905154768936),(126,57727649128480),(127,68726725025845),(128,134698496589876),(130,172881056634407381060016889311419118747680),(131,3689763192640899457056),(132,5132024102819174781987519360303312),(133,1013431426824708302),(134,70126220906306277052383364),(135,314474552821469166011654029356),(136,1040428281952010272),(137,14942277077604128309252),(138,56630687997993),(139,8265114240753186111540),(140,53332421566529),(142,8560118003802200670248),(147,631423172960167147313370013736),(148,1148548762098589886),(149,1044962118686916648),(150,119860794851473),(151,7084301905715446415400),(153,1013430877068918988),(154,172884213976857675218808403820790675742726),(157,1843393),(159,126458199507046),(160,122609976574048),(161,572010485164728385),(162,139103322153165),(164,963838496421363776),(165,463926289976598566),(166,1148556456263385152),(169,963875881762865213),(171,9335052419175995318471),(172,10773348923201055662084),(173,10773348927599370608644),(174,95118829191208),(175,38387748672796864625107014),(176,125905692565544),(177,90718635196456),(178,38388006936220543574515758),(179,12483698728),(180,57733181584610906826932264),(181,125905692565556),(182,262472306053440099685920989250),(183,1144030862041391157),(184,58280895062101),(185,8389042212),(186,123153624596567),(188,1013426472713093184),(190,1842020080779788305),(191,56631157776391),(192,11745419304),(193,1013427578130792464),(194,11208286248),(195,15503515688),(196,139102986395700),(197,138546921832534),(198,1026944425064693846),(199,70122383569145649756299304),(200,106115556081704),(201,1013432525932642388),(202,139103255052384),(203,105561505751093),(204,1139534415615680718),(206,262473513687838988925099376644),(207,8707908163809546305621),(209,1144038008866963543),(212,127008492871825),(213,563017030543646797),(214,140202833805457),(215,8302021240249244057760),(216,8302030245798761463872),(217,65965332872681738106645553019825233926),(218,8389042221),(219,314474552821518692962768633900),(220,8560118009300832780328),(221,139095066730549),(222,4058747620860166266921),(223,8560118009300832550952),(224,126452293746774),(225,69822255056585990125314088),(226,1777731),(227,262470492369526738817313480736),(228,70124671235668553455927336),(230,15503990999),(231,572025878931218477),(232,563005483121025065),(233,65799361959466036279362873540796317762),(234,2576175538225075417860921794994220),(235,11953940566461274226692),(236,116555346616373),(237,12483674284),(239,468429893160804397),(240,963828600145453109),(241,8322211907),(243,8322375767),(244,4543737634461145249948193339596840),(245,123153825849411),(246,712789),(247,105561572687936),(248,8523368657785120161832),(249,123709353992352),(250,123153758814294),(251,20937734520420380095639771244407504940),(252,8707894651364148551732),(253,9002857885867223064628),(254,1139534415682789589),(255,1908776),(258,8456421443),(259,59927746158624),(262,17114652865),(263,4686036000204541780009),(264,572025878461734959),(267,855785090780201013),(268,311992928832496105195600969769),(269,572025878663061551),(272,4021840609816753848364),(274,262151),(278,1148519071593185320),(279,11879702568),(280,123709488251087),(281,4686036009551196028975),(282,954831297166606400),(283,106114751766568),(284,11879686184),(285,1035953271506542656),(286,1135033564229763177),(287,12483698833),(288,12953460776),(291,314468810091766577252987797545),(296,139103723774005),(297,1466420),(299,12013690932),(302,15638241320),(303,64877494984723),(304,14942254549158349291524),(306,15638257704),(308,12953526312),(310,4381527900320891116878976013778996),(313,846777896022474804),(314,9002857885867223318580),(315,1008864047334326313),(316,9002839868169239298100),(317,9002857882567748780084),(318,123155436830816),(319,12415565864),(320,1008922873152929845),(321,954868682508107837),(323,1040432680804614184),(333,454892702644117542),(334,8389091381),(337,1031441970398674996),(338,531472590289100822),(340,4686036009553746206767),(342,172884213733463819398723349341585698930732),(343,572013784035155975),(344,1139534415682797773),(345,1035951073892573280),(346,138553565610048),(348,21104030026471885288900696440482316350),(349,15100207189),(351,990910679572701236),(363,2576128489248662484062457617760260),(367,140202833780896),(368,139099831173160),(369,139100906020916),(370,6789203542326521593888),(371,963886881375584320),(373,139100905906228),(375,531478638341349426),(381,468430991934496847),(384,36876591384756232254799909),(385,139104194699489),(386,2089179),(388,29319624348477689283264516),(389,9298118361792853803060),(392,4353927054535982620742),(393,3579055706601280675872),(405,69825632911422),(415,127558450077903),(416,454914145603985449),(417,1148519071995133975),(424,32040223973969267557703684),(426,32038895664267026686656528),(436,1459212463857246212),(440,14429986868),(447,574473095302142208667154956464),(451,495452590436827177),(452,1468220762757849094),(453,1468229558850871302),(454,6612337908430164117279736797970438),(455,46733271146501),(461,17614360282423148789742580150055354372),(465,3557064723),(467,3689731665791421562884),(468,123709823819969),(470,106115557081140),(474,104465953898548),(475,1044953875101622408),(490,15053020595190753755202),(493,572022031244599355),(502,53332622811168),(504,16980549684),(505,68727664648261),(512,14647106643979600658450),(514,16443416628),(515,16443547700),(517,314474552821518694062750154812),(526,1098981675520786484),(533,1144040764491153513),(536,1098979474215698484),(537,139103590695076),(546,623995531359238163929127616564),(555,8322211925),(563,101166211055668),(566,127008694296791),(568,9335065932723589333078),(577,1842020080779862048),(582,139100905914420),(586,139103322202196),(594,9408969986663806828596),(606,101166815035444),(655,311992929976338370547801489474),(656,4686022498754461556768),(676,123154966773793),(683,3911164657772029132832),(684,604181238061297198581121450048),(687,1824005133320118278),(694,15436906723),(696,1819512527936528430),(698,4612235515313066311749),(699,138552828133500),(701,4362444817),(704,68726255165481),(720,4649056922773817245740),(733,8560329672983143260247),(737,959370087072161844),(748,1148520721666113702),(750,123709823836305),(751,8302034753247283642528),(752,1135033565236396137),(757,9335183005970116821044),(758,1639370194458083372),(759,9297906693159586332724),(781,1148545463832322223),(785,15101255893),(786,139102986289204),(794,554003234286264358),(795,8389304380),(796,69825297104947),(806,1139548159443583028),(826,140200685658164),(838,8389402677),(842,807172572689305748030863581190),(849,69827377766487),(851,15101255887),(855,8389304385),(857,16980304085),(861,123709958037709),(865,69826371108926),(876,1787965337157812228),(879,1823994134176776196),(884,990909030103818292),(885,38387305919405099762327593),(887,3318029),(888,572010484829118496),(889,3318031),(890,3186967),(891,3173137230899041058820),(893,4353927054535982473254),(897,3252517),(900,3350821),(902,5838733331),(903,127557309030589),(905,1769972931565568044),(906,1787960941393371154),(907,1783483730447679532),(909,1819512527466643500),(910,1842030525603495980),(913,8449622213886458642565),(915,3350833),(917,4564074539116273034472543920554025),(919,572025876515348512),(923,1035953273654026336),(926,3252549),(927,3318085),(929,138551418126432),(932,3318087),(934,14942340130748496445506),(935,9408974512256620175567),(936,14610298737421724516418),(937,138546787385408),(941,1040449724577095816),(942,35738154770449),(943,3318097),(945,4095636594410358423596),(965,563007134804648013),(969,1035951623716372582),(977,3910998008641085620268),(980,8389402704),(983,6174711827),(997,47831507533831),(1020,486445941139087401),(1031,1139534415078260870),(1044,314472437348917348592530284582),(1052,1139536064413335652),(1059,68723436593188),(1070,53330676531248),(1080,572024229798355023),(1090,69827377725500),(1095,1013427578131185728),(1096,1067469668241670228),(1097,1134995625105686592),(1099,69825498636373),(1107,15101255873),(1110,12684599381),(1115,262472306053440099686055247938),(1117,118210855846020),(1118,6510256196),(1122,122060287959175),(1129,139103590645948),(1133,262470492037476332793191841836),(1143,1468225711097044998),(1152,17114325164),(1160,46733808074805),(1164,8389361717),(1173,562985690569449504),(1178,2150190453584585897409895756611588),(1181,4686036001857030864941),(1186,468429892288651341),(1193,69827377856604),(1194,6644473924),(1197,35667149065325183559393312),(1203,50583239565348),(1209,1237024),(1219,563007134804615245),(1226,3837377666631099293701),(1231,140203706245310),(1237,1044961021591396497),(1238,15503843504),(1240,68725651243061),(1243,1126034062429560979),(1245,1040437078246555688),(1253,1842020080779714564),(1256,8389140528),(1260,56631627399206),(1261,17282012711237326575327518455906025508),(1262,936844940499099784),(1263,8389304402),(1268,118761685827731),(1272,4353927054535982620710),(1276,314470321470415540720478142508),(1282,1013428677844271264),(1293,69827377741886),(1297,139105000005820),(1301,15101255815),(1314,532502),(1315,101167016493119),(1323,60480052568102),(1324,1040455223477338247),(1332,1135033556780195901),(1337,101166815166614),(1375,468429889805295621),(1376,35737148137504),(1395,16912310332),(1397,8389484636),(1402,8389361723),(1404,68725986992195),(1408,571992889958408224),(1412,139103590383803),(1417,14905446628855839596585),(1419,32039854998555396720312336),(1421,127008492937429),(1422,17114833127),(1424,127008023158934),(1429,15053034108739421585474),(1430,32038858743756181790359570),(1432,69825297129531),(1436,2751725573),(1439,486445391383175204),(1440,1148547662855405744),(1441,32040260876468462655946756),(1447,104465551245351),(1450,486445941273698372),(1455,118210252128422),(1457,2751725575),(1460,4575283464424686755886),(1464,1071986469256954001),(1469,69827377520690),(1472,50583239319571),(1474,127558852665510),(1489,727944410248868925175312482310),(1496,14227832899),(1522,572025878461734974),(1529,6510329941),(1532,123314344747336099095494722),(1538,123709958054048),(1539,696387),(1543,794646),(1548,123709958095063),(1551,1148545463832297679),(1552,55529833930793),(1554,69825498636355),(1556,68723839320096),(1557,140202833731774),(1564,8389042226),(1566,972895731106570390),(1567,436884902143926289),(1570,1139538264443338916),(1574,139102651064525),(1576,139105000005852),(1577,1736771),(1579,8389140542),(1580,463926291520200745),(1587,1013430876934627488),(1591,468430988847120391),(1604,1044958823105200264),(1611,6161744002556537618502),(1613,9224471041622993944754),(1616,1139531116745236676),(1617,9335178535360133562461),(1621,4362559541),(1625,64877025083411),(1630,123709958095061),(1634,10773348927599706152964),(1637,110016824845891427021455428),(1641,138548599619708),(1643,2576128491667288936085707345477676),(1648,32038674249289998237229062),(1651,262474421489161483201370275844),(1652,122060287959187),(1655,55528894382121),(1657,17047535735),(1662,119687567288493311217205314),(1663,572010485097619518),(1668,15503843494),(1671,134702926594214),(1673,139103590686896),(1676,2150190453584401461496005454520324),(1685,1319612968828518444),(1688,69827377856572),(1697,3837377684775725506565),(1698,463926292795170823),(1701,8389402718),(1702,563017030409134125),(1706,14905541226988472623148),(1715,103910358917182),(1718,5838807047),(1728,110621361574201334557949990),(1730,51130847756321),(1734,116011228922022),(1735,68726725025851),(1739,1319609671501783044),(1741,5132053815797784654234915712122974),(1748,722988418703555085364703068164),(1749,8389304373),(1761,139103590449316),(1763,3557138473),(1770,127008962683044),(1774,104465954029703),(1797,9298194932881452474438),(1812,1564844),(1817,6509895697),(1830,335889),(1835,125353990062121),(1839,3689713644246086500356),(1847,1139548710005170348),(1851,4362412049),(1860,69827377872990)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2753601 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x129c1e2846900e1 0x99425a844d0a5a 0xc4014243872a 0x93e35a824590ce) (w 0x2c8212ac0030ff9 0x1ad412a82598132 0x2f43fd425b849e 0x96e127825b105e)) (q (w 0x96c42482591075 0xac72f424f849e 0x8944b385510f5e 0x4940b884eb117a) (w 0x213a127c24f0057 0x50212cc803114e 0x1ffa12dcb1b189a 0x91412180bd817a))) (q (q (w 0x91635a824f0292 0x2c8425980490175 0x20f205dc66108c2 0x1344d680bb0056) (w 0x62c0f780830482 0xae12281c10026 0x301205dc9731641 0x9401542458a5a)) (q (w 0x7c4406402b80fa 0xe544f48c0700e2 0x71640e81c51022 0xc3fd402b8056) (w 0x93e092831283e3 0x13d46cb426b83e2 0x2b43d7815908ea 0x10401486f70746)))) (q (q (q (w 0x5d20acc0e901de 0x9940c7826f856a 0x79c0128493027e 0x49c6ea418f83c6) (w 0x3634687856b0c36 0x5340c382690062 0x21cc13285771012 0x6ec249813f031e)) (q (w 0x186409441278056 0x940934129983e 0xae01581e703c6 0x213c359824f1069) (w 0x2d7a01bc803006e 0x186c0ed41279c52 0x99413480310bb2 0x26412d414d830e))) (q (q (w 0x124c01b40999642 0x1f440e8025103a 0x1f401240378926 0x20c249826a831f) (w 0x112409641bb98a6 0x96e0418002825b 0x6ec12d81cd0ffd 0x4c405d40998132)) (q (w 0x6ee40a80248177 0x124c03e86230176 0x1f401b809903b2 0xc40040378926) (w 0x188c066805c8133 0x209c127405d9642 0x176249805d1076 0x2ee26c85dd0f49))))) (q (q (q (q (w 0x2024433805d0e85 0xdc413818f006e 0x1ad412a40378926 0xdc09f825100bb) (w 0x9444228811004a 0x212a12ac037027e 0x4fc12a8251163a 0x8041aa4251806e)) (q (w 0x33bc14d824b0c72 0x542dd885f02ee 0x15dc4358e330b8e 0x4fc01588490a2a) (w 0x2122015c251006e 0xdc128802b04de 0x9444358827004a 0xdc106813e8057))) (q (q (w 0x944404802b10e6 0xde44982de8057 0x209c43580250055 0x30f4024402b84a2) (w 0x118460780b1019a 0x20c13540498966 0x174058c04918a6 0x7c2009c0b10026)) (q (w 0x4c22b8009007e 0x1760f3807c8027 0x4c02e804903b1 0x76400481e08093) (w 0x4e02e80490026 0x3a2024c05d0049 0xefc650812d0a92 0x35c038802106ea)))) (q (q (q (w 0x55c46284ad019a 0x188c62684b30282 0x1540b686c28043 0x5644f8831119c2) (w 0x138c27a81e513f2 0x9341d187af04c6 0x19b407480d30dee 0xa60778029044a)) (q (w 0x47c00182450ffd 0x124c35a802900ab 0x3142014c021046a 0x18c3288a230116) (w 0x16e404c865f0be2 0x8d435a80290b6e 0xa6249807d0042 0x52415d800902f1))) (q (q (w 0x301c11a4063832a 0x8603180210052 0x27e41a888290b49 0x1ebc23a84e309ea) (w 0x167a014c66d015a 0x1b7c320871b0c0e 0x2ce400d8029074e 0x371c07480ef044a)) (q (w 0x15433685bd01a6 0x1acc11a805d0d6a 0xa6a00dc02100c6 0xe8c6c28d190736) (w 0x159c6a1834119de 0x371c069801b029e 0x18c359823500ba 0x1fda00dc0210b7a)))))) (q (q (q (q (q (w 0xe35a801b0006 0x124c001804d03dd 0x18141c4400380c6 0x1c6c3a4802f1746) (w 0x19a00dc7130e16 0x3a40778225019e 0x4c02480028043 0xacc41840038056)) (q (w 0x2044311880c8053 0x78c6038815005f 0x20f2001c0130006 0x4e04188570c46) (w 0x7fc1c08c970239 0x33407784ab00c2 0x9a43368c0f024a 0x542f0885f0ace))) (q (q (w 0x118401585951012 0x126001883b0966 0x24c677824b16d1 0xe8c59f83f50142) (w 0x217c0a78c5918de 0x39c02485bd002a 0xc41d802b104e 0x21ac413805a8093)) (q (w 0x19b40248849055e 0x93a024c02b0006 0xc4138049112e 0x2340f9801e8093) (w 0x943a9401f896e 0xc024886b104e 0xaf411b83448093 0x3341348217045a)))) (q (q (q (w 0x20244398c0f0642 0x209c01280030092 0xfa026c00310d6 0x9401bc855006e) (w 0x21cc4358827009a 0xa6a026c0030092 0x34438b885f0406 0x2ce449a8401002a)) (q (w 0x303c09280d3019e 0xfc43588271b8e 0x62c015804d10e6 0xda015c0030092) (w 0x124439802b01ce 0x5846ea40038006 0x20f2015c14d0062 0x1a340014031807e))) (q (q (w 0x14404e8be4806f 0x3094065821b0a2a 0xbec2a740498a8a 0xb6c013404d8a26) (w 0xc07780e9038a 0x14609c801e804f 0x4e0098031107e 0xe54296803301b9)) (q (w 0x215c425846d096a 0x994009846f007e 0x2009c1c103de 0x1db43b986f50e12) (w 0x96442140018bda 0x20fc09d87fc8067 0x2f422685de80ab 0xae41048e890a1a))))) (q (q (q (q (w 0x5941fc84d909ca 0x71416d8d31110a 0x15401980130cd6 0xdc0018027023e) (w 0x20543118c528027 0x42dc82ac804f 0x221469884e509f2 0x9c14e81b505b6)) (q (w 0x229c42b400180aa 0x154000808303de 0x601b80030026 0x1ffc42b802b007d) (w 0x7a43ff4013909e 0x34c40be8b2a804f 0x4dc16d8791110a 0x12dc0d8855b023e))) (q (q (w 0x1fdc4dd888f1a12 0x9c226813b1006 0x594108850d0a36 0x28c40540278926) (w 0x9c009813b1006 0x4e00080370006 0x213415684f91231 0x16544188029002a)) (q (w 0xa7408781ed102a 0xab44004027836a 0x5409d823b0fee 0x179c5aa40298b2a) (w 0xa411d880107e6 0xaec02c80150276 0x6d414e810f004e 0x1272013c6790b2a)))) (q (q (q (w 0x13e41a182a50a3e 0x2464124864509ca 0x215c134866f1872 0x202a015c8150ffe) (w 0x1364015813b0072 0x7b416d80311362 0xc0008013004e 0x229c4224001806e)) (q (w 0x7c41b4013900a 0x214409c80130576 0x601b8001100a 0x4e40182430ff9) (w 0x4ec3fe86230ff5 0x9e1ca837e803f 0x87440e81470221 0x274401281730246))) (q (q (w 0xc0008325032e 0x14640bf80048057 0x345d1400587a2 0x16e400288db19ce) (w 0x190c12681550e16 0x98c13387130442 0xc940cb8cab036a 0x34c41fc80a50552)) (q (w 0x1616788850cde 0xd4c1e685b903ed 0x32ac0da80250136 0x14192866f032e) (w 0x1600180010056 0x99c2bc82330339 0x6d403e80ff1222 0x3633582cf071e))))))) (q (q (q (q (q (q (w 0x63a015c4fb0215 0x14006802f805e 0x6ea006c0030002 0x401b800d10a2) (w 0x32f43a7802a8003 0x1a4429981ff002a 0x7d4311884b0006 0x160028001006e)) (q (w 0xc002803f02dd 0x5442040018002 0x1ff2002c62303a2 0xc000800500a2) (w 0x36ac01740058c46 0x1fec453882e801b 0xc0028dab001a 0x1a342c0884c800b))) (q (q (w 0x43468281002a 0xab2002c0050006 0x211c0db810f0bce 0x74410781cf0ff2) (w 0x4d2006c14f0b7e 0x2002015c66b059e 0x3401280150276 0x308400a8818801b)) (q (w 0x13641d4400d801a 0x36006819715d6 0xae6b681b50055 0x20dc629802500b1) (w 0x4002800d0576 0xab40db400d8006 0x16fc10787f90bce 0x20c2012c29d036a)))) (q (q (q (w 0x213400a802f83da 0xac08780250092 0x7ac06581b5053a 0x40018005001a) (w 0x1aec6158018801b 0x9629983050642 0x12dc43081ad1cad 0xaec0188581002a)) (q (w 0xc2c080008057 0x401580028067 0x2132000c00d000a 0xc00a80330d1a) (w 0xfc03a40038002 0x3400280010006 0xe06f80c48003 0x322452c83750095))) (q (q (w 0x1625b81ff00e2 0x3600082e31611 0x9e2015c0010085 0xce00082570182) (w 0x88201bc3ef016d 0x221469884f9040e 0x34c427c82208073 0x1dc3d14043910a)) (q (w 0x15c077404995ea 0x413f812313a2 0x12cc311811680ab 0x328c0cf40578002) (w 0x19446b38001080e 0xda02cc5f1188a 0x14842a685510a22 0x1bc039804a806f))))) (q (q (q (q (w 0x19e000827480b7 0x9ea037c00104f1 0x413940738002 0x1de00080c080eb) (w 0x95a045c0010185 0x41f8408d8002 0x26600084048127 0x94a04dc001080d)) (q (w 0x40ad409d8002 0x28e000816a8143 0x1072056c00105d5 0x421840b18002) (w 0x2f600083ac816f 0x1232060c0010889 0x425e40c38002 0x34600084a48197))) (q (q (w 0x402069c0010e29 0x459640d78002 0x3e000800e81bb 0x3312073c00103f5) (w 0x42f540ff8002 0x42e0008da88203 0xed2088c0010bdd 0x40c441178002)) (q (w 0x4d60008624825b 0xafa09cc0010c99 0x42e141418002 0x53600086748293) (w 0x17a0a7c00103f1 0x4233405f8002 0x55e00082a282ab 0xd201ec0010079)))) (q (q (q (w 0x437440358002 0x56e000830a82b3 0x3ea0b0c00106e1 0x40b140fb8002) (w 0x596000827e82c7 0x2ba0aec00102b9 0x417040af8002 0x5b6000826c82d7)) (q (w 0x642070c00101c1 0x4043416f8002 0x60008276810f 0x5ce3fd82690055) (w 0x212a0bec6fb13bd 0x6040e4417f807e 0xb920c4c25d0186 0xaf404e80e9019a))) (q (q (w 0x63e0918165015e 0x6e20c8c0df0169 0x97412080bd0302 0x59407d80150ff6) (w 0x202205ec18f015e 0x3ec04e816f0312 0x3ee0c780af02ca 0x3ec05e88ad015d)) (q (w 0xec05380c6815f 0x8940348dc30dee 0x26c03980ef01d2 0x2bc4068493013a) (w 0x157c589403b802a 0x18d41ed85a510e2 0x11442e6862d0c06 0x68410e82270f2e)))))) (q (q (q (q (q (w 0x28c637812702ee 0x124c03e809d028e 0x20d405785bd0ce2 0x2dc2039c05f002a) (w 0x82c10a87970b9a 0x2b4061875d024e 0x20c4039803b057a 0x21c41e8123013a)) (q (w 0x8c201dc015015e 0x234c35581990ca6 0x72039c03b0136 0x49c3cb80cb026e) (w 0xbd40c9875d01be 0xaf405680c30666 0x2bc04e803b00e6 0x224402f84930246))) (q (q (w 0x7600a883b0ade 0x10a01bc03712a5 0x2c042b7892b05aa 0x48c00e80310e5e) (w 0x18d200ec015015e 0x180c09386bf02ee 0x1e9422886311356 0x27442e8c3f043a)) (q (w 0x16f435a805f19e6 0x2fe201dc5cd015e 0x180c089863510e2 0x1144085863100ca) (w 0x1c7438b87a50e06 0x87411182271626 0x124c03e80af0ade 0x1ce2e68827003a)))) (q (q (q (w 0x6840f28d2b0141 0x5dc0398087866e 0xec17a82f716be 0x124c03e809d0ade) (w 0x16f40918b391602 0x4f201dc855015e 0x84c316811b08a2 0x2cc40ed86030a1a)) (q (w 0x37c192829f07b6 0x1ce714809d024e 0x2c4c2758bb10225 0x51c0518c6f00e6) (w 0x5442e8059043a 0x33cc59c849300fa 0x48c00e86b500be 0x17342f880af0b7a))) (q (q (w 0x139c22d81d680e7 0x29e39f81130dbe 0x2b61a983570b45 0x29c38180650215) (w 0x15bc1118b130e2e 0x74249807d015e 0x7940538d54817b 0xcdc0d281a100ca)) (q (w 0x5dc05680c7817a 0x15bc17a82f716be 0x2c04249807d013a 0x1ad402f8cf31672) (w 0x2bc2de8123003a 0x2f40bd80a681f7 0x1f4057856f1626 0x1ca08dc01d0926))))) (q (q (q (q (w 0x6f2039c03b01f6 0x1afc04886c30c76 0x1e6c228862d0c06 0xcd403f821d044e) (w 0x1af2048c5bd1602 0x180c31a85a511de 0x1144085862d00ca 0x1c5c3cd87490e06)) (q (w 0x87411182271626 0x173403e80af0ade 0xbdc5af8177010e 0x15bc2e6809105ea) (w 0x2c04249807d013a 0x1ad402f8cf31672 0x17c405785bd0246 0x2f201dc03b00e6))) (q (q (w 0x18b40bb860307b6 0x1e7c0518451024e 0x217461f8059043a 0x33cc59c8b01013a) (w 0x48c057801d0d6a 0x17342f8805f103a 0x2d7c0bb80c680b3 0x15bc02c82f505ee)) (q (w 0x2c04249807d013a 0x48c057801d1672 0x217202cc05f103a 0x1ce057812301fa) (w 0x21e09180fd015d 0x15bc6aa8b63014d 0x2bc59c849300fa 0xcdc1688123003a)))) (q (q (q (w 0x48c02c8073010e 0x17c433884f103a 0xc24607403b8076 0x166057806500d2) (w 0x46c04782c1020d 0x16f4102856f043e 0x17c59c84930382 0x2bc00e8015007e)) (q (w 0x29c38340698246 0x68403281e50142 0xbd45af8177034a 0x15bc034885d066e) (w 0x7042de8205013a 0x7402f8b390926 0xec0fa8123015e 0x33a4025403b8926))) (q (q (w 0x37c2968a2b0e46 0x1a625a85cd067e 0x17f432b814f1175 0xc25484ad19d2) (w 0x1ce29680df096a 0xda01dc0690075 0xde57c867909d2 0x44c22d84f303ad)) (q (w 0x72034c56f0dbe 0x21a200ec03b0d5e 0xc4057805f022a 0x31ba01dc03f002a) (w 0x1c6c38180a701fe 0x18b430183db0e2e 0x88c113879908a2 0x16f40ab856f043a)))))))) (q (q (q (q (q (q (q (w 0x1f42e68b391602 0x2bc02f88431022 0x48c00a882f02fe 0x1941844087803a) (w 0x3341498177034a 0x16f44088b39013a 0xcd417a805f1086 0x17c400580b3010e)) (q (w 0x48c00a882f0aee 0x2e522801d015e 0x1cf40508c6f00d1 0x1cbc38b871b0e06) (w 0x2c0459c800b1256 0x48c2b7817f0b7a 0x204403e8015105e 0x2bc00e805f1086))) (q (q (w 0x1bc408c81048017 0x1ac07b40698a2a 0x51c10e823f034e 0x1a2430184330c5a) (w 0x26c3588d9b0ca2 0x1ae2e680af002a 0x10bc03582bd048d 0x14540a1854f09b2)) (q (w 0x74091880d106e 0x17c00a88350b7a 0x8438d406b815e 0x8fc56083db0306) (w 0xc0c689800d0c06 0x15dc448806b1062 0x15bc40688370cde 0x5400e80311602)))) (q (q (q (w 0x3605781230016 0x1cbc49582830085 0x15bc0188b01001a 0x2bc0918325002a) (w 0x24ac01b8000801b 0x19bc091856f000e 0x2c0068457015e 0xec005800d0576)) (q (w 0xb9a005c00b002a 0x20ba006c8030b7a 0x2c00a87fb02c2 0x49402c80ee803b) (w 0x1ffc00587f7003a 0x1cc40440378016 0xe041c3403b8016 0x11641f980bf13f2))) (q (q (w 0xb7423b84550c82 0x18dc27b89df0592 0x1fdc00e803b0cf2 0x14b4057805f1006) (w 0xd400587fd006e 0x202c0b0884a803b 0x2c00a803f003a 0x17c00a800c803b)) (q (w 0x74249800b015e 0x1c40df400b806a 0x524073804a801b 0x22c02540158132) (w 0x38405b801d80ee 0x37c04c800f02ca 0x20ea01dc00b006f 0x32c05a816b00a6))))) (q (q (q (q (w 0xec406800f02ca 0x1ba01dc00b01be 0x10e04c808b02c6 0x6040c280c30029) (w 0x2740b58e290522 0x14c424401582ca 0x59402180d5002a 0xec4178811001e)) (q (w 0x2da00ac00b013a 0x10c025807701b2 0x26404e816501c2 0x20c402b883e8077) (w 0xdc3fe4015802a 0x2c00a87fb0ffe 0x154428b8094802b 0x38a40b580e50a9a))) (q (q (w 0x3c0b280df051a 0x5403e809d08de 0x6a01bc00b0246 0x256c03f85670582) (w 0xbd439b884f0666 0x1040aa828d030e 0x59407480ef019a 0x48c335807d013a)) (q (w 0x11d200dc00b109a 0x3a422d80ab0602 0x6940d080650db2 0xc9c195857c8083) (w 0x15e5988b690336 0x1ae452b84370719 0xbd414981770082 0x1ec0818057066a)))) (q (q (q (w 0x22427184f50e9a 0x1d243af81130152 0x1c5c37b86ef0de6 0x1f404e8b310e36) (w 0x1abc5608b011672 0x33411280ef1cee 0x106335812301d2 0x10440af875b109d)) (q (w 0x11d427a8361116e 0x10437b845b0f5e 0x3bc112879b00c2 0x459c8e7701d2) (w 0xdc42688150036 0x54335807d0246 0x7540be401b8016 0x154440489450c6e))) (q (q (w 0x200c11d81dd02d6 0xa340bb89bb1c52 0x2fcc28880df02aa 0x3c0b2812509d6) (w 0x6c40087f70ffe 0x2c04e80150cd6 0x21140b8883e8037 0x2c00a801b1082)) (q (w 0x22c0b18074802b 0x1dc0b6401b8096 0x6e0a4801a806f 0x350a020c57508ed) (w 0x5202bc36712aa 0x6045394015806a 0x15ec58b405982ca 0xfb42a7811900d2)))))) (q (q (q (q (q (w 0x136098804d12b6 0x2411e880910be 0x16540f185150ce6 0x6146ee405f8016) (w 0x16e4026406582ca 0x17c2bb88390ff6 0x115c28a86730926 0x4fa026c00b03c6)) (q (w 0x1740b2804d0386 0x13628a86730926 0x6040c280c30035 0x13400a405f82ca) (w 0x1a63518014809b 0x52c06e404d809a 0x38c17784990b36 0x1454339845d19fe))) (q (q (w 0x10043a8406b8ace 0x1b62038c13107da 0x1ac0e98763132a 0xfb4038867f01c6) (w 0x97c59886f10286 0x209c2df8b010f96 0x1454339885f10d6 0x1ae004800b0262)) (q (w 0x1ac038c0091011 0x1baa035c04d002a 0x1ac3fd8837101a 0x1a400a804d08ae) (w 0x20042df82e6809b 0xd402640698016 0x2c042885e809b 0x1340ba801480d7)))) (q (q (q (w 0xccc17a811680e7 0x594021827d05aa 0x1ffc0398123013a 0x11744ed4075809a) (w 0x34c0a88abf0c8e 0x159c052870d0dbe 0x1f2c00088150ce6 0x353458087170e36)) (q (w 0x1cbc428884d0cf2 0x5402687ff0246 0xa941c540018016 0x1f2c067845f1966) (w 0x1d24000840100ef 0x1d4580871b0e2e 0x19cc6a681230e5e 0x19e44288815109a))) (q (q (w 0x5402687ff00e6 0x5401780350016 0x42460c4001809a 0x7f425a844d03fe) (w 0x66409640158016 0x3cc00a81670a52 0x6640c680b8805f 0x210400084b50d4e)) (q (w 0x136005885f0016 0x136026849300d5 0x431186af1065 0x1ce026800b1082) (w 0x210403981611001 0xb5401c40738016 0x8cc02681230e5e 0x134039867305aa))))) (q (q (q (q (w 0xaec02888328073 0x401c880100e6 0xac400140398016 0x12d4311883b0326) (w 0xe0470540038002 0x11a44f480c9021a 0x59407080eb002e 0x7fc22684b501e6)) (q (w 0x8bc0b28190802f 0x5e00080170472 0x1140af80bb1685 0xe041ca88671c9a) (w 0x14b406f8b39095a 0x425a866b0246 0x30643538198809b 0xc00b804d0a5a))) (q (q (w 0x326a001c07d0002 0x3640648101030e 0x5ac073804b08d2 0x24c04e816501c2) (w 0xc01c40178016 0x8c0c385e08007 0x16fc017800b0b6e 0xe400080030b6e)) (q (w 0x274410e80ea8007 0x64c0b280e119d2 0x1abc00084b50c46 0xb5439540238006) (w 0x8c35780010c46 0x39343c840038006 0x28144048137002a 0x12d4001852d114e)))) (q (q (q (w 0x9a00ac001089a 0xbc00985e10482 0x2c2db84b5089a 0xc00f80008027) (w 0x2bd422c82ac8047 0x159c49d84f713be 0x1f400081cd1006 0x5400187f70f16)) (q (w 0x200ac0230072 0x10200ac015114e 0x7c00984f70cf2 0x542dc85bf0c46) (w 0xe01c80010006 0x155a009c01d101d 0x276426c89f10826 0x1640bb81391086))) (q (q (w 0x33408e81010256 0x20bc07780e900c2 0x59471480650026 0x48c422816b03fe) (w 0x4ca009c66b0002 0x12542818145096e 0x136409a4015905e 0x18409b8b8113ba)) (q (w 0x3bc11287990dee 0x54726805701d2 0x212409188110026 0x1ab2009c001089a) (w 0xa2c5c2870f08e2 0x5ac0b281871cde 0x16dc2dc85bf027e 0x24c04e844d0026))))))) (q (q (q (q (q (q (w 0xc01c80011092 0x504032804a8027 0x12dc02182f509b2 0xb544178333110a) (w 0x27400081650d5e 0x171c1db40158246 0x6bc00c884300b6 0x4dc07c82ad0282)) (q (w 0x136427c84e5096e 0x3d4442882f0f32 0x353400a81530d5e 0x211440880390e5e) (w 0x1ff400986790246 0x4e000844d0006 0xcd4030821d050d 0xa3c066812301da))) (q (q (w 0x5940c3828b05ea 0x16fc4218015813a 0x1ff401c80130b72 0xe000813b0006) (w 0x1cfc077814700d9 0x48c15e85710162 0x8411440138b72 0x77c389871b0e42)) (q (w 0xc199833705ee 0xaec009801f8072 0x48c4ad85670002 0xe400185b90ce6) (w 0x78c06b8015027e 0x415d849303ce 0x34c32340138006 0x335c38b845d04be)))) (q (q (q (w 0x6ac15480a511b6 0x338405640218ace 0x11416a8ae7003e 0x1a4433985670552) (w 0xc39786791a9a 0x504025401f8072 0x136417a8065096e 0x218c40e88850816)) (q (w 0x54021801f14d2 0x1a44000809d0246 0x194075401f8026 0x136417a821d0282) (w 0x12dc4428333066e 0x16e4091801514d2 0x1a4401c8001003e 0x843c9401f8026))) (q (q (w 0x203409180150e5e 0x19e46a6801f106e 0xaec33984930026 0x4e01c80030002) (w 0x5e4031803d00e1 0x7e15d84930a8a 0x13640a0812f0019 0x10c14f8af502ce)) (q (w 0xa2006c1ff013a 0x425b800d021e 0x6ac49d88050006 0xac33c80390ace) (w 0x72006c0130002 0xa2c14780c101b6 0x27400688031376 0x26401586910026))))) (q (q (q (q (w 0x119401b400d8002 0x8ec25b8005011a 0x4c000802b001a 0x7c0b9800b0cf2) (w 0x415d81650026 0x1c341cd40058006 0x1fc19a8b390582 0x48c0f181e70666)) (q (w 0x2ce41308d54801b 0x78c0f3800d1582 0xc01c81230f96 0x1d2403b86de801b) (w 0x3459c82d70ae2 0x2c043e581e303ce 0x3600186730246 0xb5c00880dd16f5))) (q (q (w 0xb5462b8b3915ce 0x48c58087cb0d22 0x1400686791a9a 0x2006c0030072) (w 0x460068003003e 0x4e2b3893b0559 0x12200fc0511009 0x14642728a1b0422)) (q (w 0x8ac28681b28043 0x136408f81210ab6 0x72c57a87270906 0x400983d50ea2) (w 0x24ec0528d4500f2 0x16fc00186730ace 0x2bd408740138072 0x159c49d801309ca)))) (q (q (q (w 0x4e00180390b7e 0x1e442ad81a90361 0x25c08f81210a1a 0xf543a6877d0906) (w 0x11343fb80030ce6 0x8e4018001096e 0x7417a86030059 0x6c42ac8a1b1d12)) (q (w 0x12dc04c84090a36 0x8401140278002 0x1e40098803004e 0x7c3fb844d096e) (w 0x19e401c80010276 0x4ec03440138006 0x400680110026 0x600280030926))) (q (q (w 0x295a001c16f0035 0x26da002c0011b02 0x3c2006c04b01a2 0x62c425816b00be) (w 0x460008165013a 0xa3c05b818502b5 0x334c04c8165013a 0x10c01d80110012)) (q (w 0x32008c09d02ca 0x61402a400d803a 0x274023806f003a 0x404c846f02ca) (w 0x3604c800c8027 0x340c28973051d 0xc9402180110026 0x59404e85950ada)))))) (q (q (q (q (q (w 0x291a008c00b0246 0xaf406183330302 0x48c0b2809d002e 0x4c35788728027) (w 0xfc21580071096 0x42ca80110062 0x5a405840118016 0xa2c027890102ba)) (q (w 0x10c0068185051e 0x360b2809d0132 0x42b68869007e 0xc9400880150016) (w 0x12c02781688023 0x27404c803300ce 0xd4405401382ca 0x4a008c0010022))) (q (q (w 0xa2c147890102ba 0x59404e8043030e 0x340a680028027 0xc40b280130ada) (w 0xe000800b0022 0x44001846f007d 0x21cc029880a8007 0x20ac0078009006a)) (q (w 0x3600580030002 0x27c4ee808103b5 0x319c2ad805b0032 0x2bd40d784d90282) (w 0x8742d08137053e 0x3d44e882010f4e 0x202c091892b1852 0x12dc43781a30276)))) (q (q (q (w 0x4311884b089a 0x400688570006 0x103428781c6801b 0x4943d48d4b130e) (w 0x256c00240118b7e 0x1a52002c0030b7e 0x33f41b4854f1996 0x267c094801907d2)) (q (w 0x14433860d0b8e 0x1d2c3b9877f02ee 0x44420083210e82 0x1f2c06680cf1396) (w 0x19bc0988b3900ba 0x20c03585bf001e 0x3a400580010006 0x3c0048131001a))) (q (q (w 0x16029800b0006 0x2bd44e882191851 0x20840f1892b09e2 0x40078131000a) (w 0x42002c00b0006 0x1fdc0388801100a 0xc0078035000a 0x2d3c4ec40058016)) (q (w 0x117c0ac8ce704fa 0x213c2b3864708aa 0x139427c85e51682 0xa9c57a8d8f09b2) (w 0x1e6c22885a10cfa 0x3d417a821d043e 0x24ac6148b3913a2 0x5d43ff866f0246))))) (q (q (q (w 0x14426885103ea 0x404e800d006a 0x34012800b0006 0x7d2002c0010062) (w 0x4001800b001e 0x3623780048013 0x21842df80070011 0x2c0018001000a)) (q (w 0x31429682b0801f 0x291435780cd0316 0x21842df8007096a 0x2c00180050002) (w 0x16fc003817f001e 0x1400188611016 0xfc0058001001a 0xfc430400f801a))) (q (w 0x2e000800b001a 0x1c0bf88a70011 0x3c000800b0b7e 0x18005001a) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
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
  intro h10 h12 h14 h15 h28 h44 h58 h60 h64 h76 h79 h81 h91 h100 h120 h123 h128 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4071,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1131 21),(R u101 Z1937 101),Z2804⟩,⟨Z289,(R u91 Z1370 91),Z2156,(R u57 Z3118 57)⟩,⟨(R u14 Z691 14),(R (R Z1578 u15 15) u27 27),Z2366,Z3489⟩,⟨(R u91 Z967 91),Z1765,(R (R Z2566 u58 58) u178 178),Z3854⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4091,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1190,(R u101 Z1987 101),(R u120 Z2889 120)⟩,⟨Z403,(R u21 Z1449 21),(R (R Z2195 u44 44) u171 171),Z3192⟩,⟨(R u14 (R u12 Z788 12) 14),(R u91 (R u79 Z1598 79) 91),(R Z2408 u15 15),Z3546⟩,⟨(R (R Z1011 u28 28) u148 148),Z1817,(R Z2617 u179 179),Z3912⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4125,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u120 Z1226 120),Z2046,(R u57 Z2926 57)⟩,⟨Z495,(R u14 Z1503 14),(R u37 Z2284 37),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,(R u79 Z2428 79),Z3641⟩,⟨Z1041,(R u100 Z1867 100),(R u120 Z2674 120),Z4013⟩⟩,⟨⟨⟨Z141,Z4147,Z141,Z141⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u121 Z2093 121),(R u121 Z2978 121)⟩,⟨(R u91 Z558 91),Z1530,Z2335,Z3327⟩,⟨Z922,Z1712,(R Z2486 u128 128),Z3694⟩,⟨(R u21 Z1078 21),(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4077,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1144 21),Z1958,(R Z2829 u56 56)⟩,⟨(R (R Z321 u5 5) u15 15),(R u91 Z1384 91),Z2165,(R u121 Z3138 121)⟩,⟨(R u79 Z751 79),Z1583,(R Z2377 u78 78),Z3496⟩,⟨Z972,(R Z1787 u36 36),Z2588,Z3872⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4100,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1205 u56 56),(R u101 Z1999 101),(R (R u120 Z2906 120) u128 128)⟩,⟨(R u1 Z417 1),(R u21 Z1461 21),(R Z2219 u123 123),(R Z3205 u128 128)⟩,⟨(R u14 Z792 14),Z1609,Z2413,Z3555⟩,⟨Z1017,(R u100 Z1848 100),Z2627,Z3981⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4131,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1235,(R u100 Z2050 100),(R u121 Z2931 121)⟩,⟨(R (R Z508 u76 76) u78 78),(R u14 Z1510 14),(R u101 Z2304 101),(R (R Z3258 u123 123) u128 128)⟩,⟨Z894,(R Z1656 u128 128),Z2439,Z3649⟩,⟨(R u21 Z1049 21),(R u37 Z1874 37),(R u120 Z2680 120),Z4020⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4153,(R u12 Z155 12),(R u12 Z155 12)⟩,Z1325,(R u121 Z2106 121),(R u121 Z2982 121)⟩,⟨(R (R (R (R u12 (R Z588 u10 10) 12) u28 28) u44 44) u140 140),Z1541,Z2341,Z3372⟩,⟨Z926,(R Z1734 u36 36),Z2511,Z3757⟩,⟨(R u21 Z1083 21),Z1905,Z2771,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4083,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1166 85),(R u37 Z1969 37),(R u120 Z2839 120)⟩,⟨(R u79 Z343 79),(R (R u91 Z1392 91) u123 123),Z2169,Z3158⟩,⟨(R u79 Z759 79),(R u79 Z1587 79),Z2385,Z3506⟩,⟨(R Z985 u81 81),(R u100 Z1797 100),Z2592,Z3903⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4115,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1216,Z2020,(R (R u120 Z2910 120) u128 128)⟩,⟨(R u65 Z434 65),(R u85 Z1482 85),Z2250,Z3209⟩,⟨(R u12 Z796 12),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u79 Z2417 79),Z3608⟩,⟨Z1024,(R u100 Z1852 100),(R Z2644 u123 123),Z3990⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4135,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1256 u27 27),(R u120 (R u100 Z2056 100) 120),(R u121 Z2939 121)⟩,⟨(R u12 Z521 12),(R u14 Z1514 14),(R u101 Z2316 101),(R Z3263 u123 123)⟩,⟨Z899,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1882 37),(R u100 Z2689 100),Z4025⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4161,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1334,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3010 57)⟩,⟨(R u14 Z625 14),(R Z1550 u78 78),(R u14 Z2345 14),Z3380⟩,⟨(R Z932 u81 81),(R u100 Z1751 100),Z2547,Z3816⟩,⟨(R u85 Z1106 85),(R u37 Z1909 37),(R u120 Z2790 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4087,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1170 85),(R u37 Z1974 37),Z2849⟩,⟨Z365,(R u91 Z1425 91),(R (R Z2191 u44 44) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z774 79),(R u91 Z1592 91),Z2394,Z3522⟩,⟨Z995,(R u100 Z1801 100),Z2606,Z3908⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4119,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u120 Z1221 120),(R u100 Z2042 100),(R u57 Z2922 57)⟩,⟨(R u65 Z443 65),(R u85 Z1493 85),(R (R Z2272 u76 76) u124 124),Z3226⟩,⟨(R u79 Z813 79),Z1635,(R u79 Z2424 79),Z3632⟩,⟨Z1037,(R u100 Z1861 100),(R u60 Z2649 60),Z4001⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4141,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u57 Z2070 57),(R u121 Z2943 121)⟩,⟨(R u91 Z554 91),Z1518,Z2329,Z3321⟩,⟨Z906,(R u101 (R u65 Z1692 65) 101),(R Z2482 u128 128),Z3689⟩,⟨(R u85 Z1066 85),(R u101 Z1890 101),(R u37 (R u21 Z2719 21) 37),Z4029⟩⟩,⟨⟨(R Z188 u76 76),Z1338,Z2144,(R u57 Z3106 57)⟩,⟨(R (R Z669 u69 69) u78 78),Z1562,(R u14 Z2349 14),Z3445⟩,⟨Z943,Z1755,Z2560,Z3821⟩,⟨(R u85 Z1111 85),(R u37 Z1913 37),(R u120 Z2794 120),Z4066⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4072,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1133 21),(R u101 Z1939 101),Z2806⟩,⟨(R (R Z294 u69 69) u78 78),(R u91 Z1372 91),Z2161,Z3129⟩,⟨(R (R u14 (R Z692 u10 10) 14) u142 142),(R (R Z1579 u15 15) u27 27),Z2367,Z3491⟩,⟨Z969,Z1782,(R (R Z2567 u58 58) u178 178),Z3866⟩⟩,⟨⟨⟨Z35,Z4092,Z35,Z35⟩,Z1193,(R u101 Z1995 101),(R u120 Z2895 120)⟩,⟨Z404,(R u21 Z1452 21),Z2201,Z3193⟩,⟨(R u14 (R u12 Z789 12) 14),(R u79 Z1599 79),Z2409,Z3547⟩,⟨(R (R Z1013 u28 28) u148 148),(R u100 Z1845 100),(R Z2618 u179 179),Z3913⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4126,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u120 Z1227 120),(R u120 Z2047 120),(R u57 Z2927 57)⟩,⟨Z505,Z1504,(R u37 Z2287 37),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z847 1) 21),Z1653,Z2429,Z3642⟩,⟨(R u21 Z1045 21),(R u100 Z1868 100),(R u100 Z2676 100),Z4015⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4148,(R u12 Z146 12),(R u12 Z146 12)⟩,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),(R u121 Z2096 121),(R u121 Z2979 121)⟩,⟨(R u12 Z570 12),Z1533,(R u14 Z2336 14),Z3328⟩,⟨Z923,Z1729,(R Z2487 u128 128),Z3696⟩,⟨(R u21 Z1080 21),(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4078,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1156 85),(R u37 Z1959 37),(R Z2830 u56 56)⟩,⟨(R u79 Z331 79),(R (R u91 Z1389 91) u123 123),Z2166,(R u121 Z3143 121)⟩,⟨(R u79 Z754 79),(R u91 Z1584 91),(R Z2379 u78 78),Z3500⟩,⟨(R u91 Z979 91),(R Z1788 u36 36),Z2589,Z3898⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4101,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1206 u56 56),(R u101 Z2000 101),(R (R u120 Z2907 120) u128 128)⟩,⟨(R u1 Z420 1),(R u85 Z1475 85),(R Z2220 u123 123),(R Z3206 u128 128)⟩,⟨(R u14 Z793 14),Z1614,Z2414,Z3557⟩,⟨Z1018,(R u100 Z1849 100),Z2639,Z3983⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u57 Z1242 57),(R u120 Z2051 120),(R u121 Z2932 121)⟩,⟨(R (R Z511 u76 76) u78 78),Z1511,(R u101 Z2310 101),(R (R Z3259 u123 123) u128 128)⟩,⟨Z896,(R Z1657 u128 128),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u21 Z1050 21),(R u37 Z1876 37),(R u100 Z2683 100),Z4021⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4158,(R u12 Z158 12),(R u12 Z158 12)⟩,Z1326,(R u121 Z2109 121),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R (R (R (R u12 (R Z589 u10 10) 12) u28 28) u44 44) u140 140),Z1544,(R u14 Z2342 14),Z3373⟩,⟨Z927,(R Z1735 u36 36),(R u121 Z2516 121),Z3773⟩,⟨(R u21 Z1085 21),(R u37 Z1906 37),Z2773,Z4042⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4084,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1167 85),(R u37 Z1970 37),(R u120 Z2840 120)⟩,⟨(R u79 Z346 79),(R (R u91 Z1393 91) u123 123),Z2170,Z3166⟩,⟨(R u79 Z770 79),Z1588,Z2387,Z3517⟩,⟨Z989,(R u100 Z1798 100),Z2593,Z3904⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4116,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u120 Z1217 120),Z2026,(R (R u120 Z2911 120) u128 128)⟩,⟨(R u65 Z437 65),(R u85 Z1487 85),(R u100 Z2251 100),(R Z3210 u128 128)⟩,⟨Z797,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u79 Z2418 79),Z3610⟩,⟨Z1027,(R u100 Z1853 100),(R Z2645 u123 123),Z3995⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u121 (R u91 Z1265 91) 121),(R u120 Z2057 120),(R u121 Z2940 121)⟩,⟨(R (R Z538 u15 15) u27 27),Z1515,(R u101 Z2317 101),Z3317⟩,⟨Z901,(R u37 (R u1 Z1672 1) 37),Z2465,Z3666⟩,⟨(R u85 Z1060 85),(R u37 Z1885 37),(R u120 (R u100 Z2692 100) 120),Z4026⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4167,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1335,(R (R (R (R Z2140 u10 10) u44 44) u58 58) u170 170),(R u57 Z3011 57)⟩,⟨(R (R Z644 u5 5) u15 15),(R Z1552 u78 78),Z2346,Z3388⟩,⟨(R Z933 u81 81),(R u100 Z1752 100),Z2551,Z3817⟩,⟨(R u85 Z1107 85),(R u37 Z1910 37),(R u120 Z2791 120),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4088,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1180,(R Z1983 u167 167),Z2850⟩,⟨Z372,Z1431,(R (R Z2192 u44 44) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z775 79),(R u79 Z1595 79),Z2399,Z3524⟩,⟨Z1001,Z1808,Z2613,Z3909⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4122,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1222,(R u120 (R u100 Z2043 100) 120),(R u57 Z2923 57)⟩,⟨(R u65 Z447 65),Z1496,Z2276,Z3231⟩,⟨Z823,Z1640,Z2425,Z3633⟩,⟨Z1038,(R u100 Z1862 100),Z2651,Z4003⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4142,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u121 (R u91 Z1277 91) 121),(R u57 Z2074 57),(R u121 Z2944 121)⟩,⟨(R u91 (R u79 Z555 79) 91),(R u14 Z1519 14),Z2330,Z3322⟩,⟨Z908,(R u101 (R u65 Z1698 65) 101),Z2483,Z3690⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z4032⟩⟩,⟨⟨(R Z270 u5 5),Z1339,Z2147,(R u57 Z3111 57)⟩,⟨(R u14 Z674 14),(R (R Z1574 u15 15) u27 27),Z2356,Z3446⟩,⟨Z946,Z1757,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨Z1128,(R u101 Z1933 101),(R u120 Z2795 120),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4073,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1140 21),(R u101 Z1940 101),Z2823⟩,⟨(R (R Z295 u69 69) u78 78),(R u91 Z1375 91),Z2163,(R u121 Z3132 121)⟩,⟨(R (R u14 (R Z693 u10 10) 14) u142 142),(R u91 Z1580 91),Z2369,Z3493⟩,⟨(R u91 Z970 91),Z1783,Z2574,Z3868⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4093,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1196,(R u101 Z1996 101),(R u120 Z2898 120)⟩,⟨Z405,(R u21 Z1456 21),Z2214,Z3201⟩,⟨(R u14 (R u12 Z790 12) 14),Z1606,Z2411,Z3550⟩,⟨(R (R Z1014 u28 28) u148 148),(R u100 Z1846 100),(R Z2619 u179 179),Z3916⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4127,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1228 120),(R u100 Z2048 100),(R u57 Z2928 57)⟩,⟨(R (R Z506 u76 76) u78 78),(R u14 Z1506 14),(R u37 Z2291 37),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1654 u128 128),Z2435,Z3644⟩,⟨(R u21 Z1046 21),(R u100 Z1869 100),Z2677,Z4017⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4149,(R u12 Z149 12),(R u12 Z149 12)⟩,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),(R u121 Z2100 121),(R u121 Z2980 121)⟩,⟨(R (R (R u12 (R Z586 u10 10) 12) u28 28) u140 140),Z1537,(R u14 Z2339 14),Z3352⟩,⟨Z924,Z1730,Z2488,Z3752⟩,⟨(R u21 Z1081 21),(R u101 Z1901 101),Z2753,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4081,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1157 85),(R u37 Z1960 37),(R u120 Z2837 120)⟩,⟨(R u79 Z334 79),(R (R u91 Z1390 91) u123 123),Z2167,(R u121 Z3144 121)⟩,⟨(R u79 Z755 79),(R u91 (R u79 Z1585 79) 91),Z2382,Z3501⟩,⟨(R u91 Z980 91),(R Z1789 u36 36),Z2590,Z3900⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4102,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1213,Z2009,(R u120 Z2908 120)⟩,⟨(R u1 Z421 1),(R u85 Z1478 85),(R Z2221 u123 123),(R Z3207 u128 128)⟩,⟨(R u12 Z794 12),Z1620,(R u79 Z2415 79),Z3559⟩,⟨Z1020,(R u100 Z1850 100),(R Z2641 u123 123),Z3987⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u57 Z1245 57),(R u120 (R u100 Z2054 100) 120),(R u121 Z2933 121)⟩,⟨Z512,(R u14 Z1512 14),(R u101 Z2311 101),(R (R Z3260 u123 123) u128 128)⟩,⟨Z897,(R Z1658 u128 128),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3661⟩,⟨(R u21 Z1052 21),(R u37 Z1878 37),(R u120 (R u100 Z2685 100) 120),Z4023⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4159,(R Z164 u36 36),(R Z164 u36 36)⟩,Z1328,Z2112,(R u60 (R u57 Z3001 57) 60)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R Z1547 u78 78),Z2343,Z3375⟩,⟨Z929,(R u100 Z1749 100),(R Z2537 u81 81),Z3810⟩,⟨(R u85 Z1103 85),(R u37 Z1907 37),(R Z2776 u56 56),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4085,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1168 85),(R u37 Z1971 37),(R u120 Z2841 120)⟩,⟨(R Z349 u69 69),(R u91 Z1421 91),Z2183,Z3168⟩,⟨(R u79 Z771 79),(R u79 Z1589 79),Z2388,Z3519⟩,⟨Z990,(R u100 Z1799 100),Z2594,Z3905⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4117,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u120 Z1218 120),(R (R Z2034 u36 36) u56 56),(R u57 Z2919 57)⟩,⟨(R u65 Z440 65),(R u85 Z1488 85),(R u100 Z2254 100),Z3211⟩,⟨(R u79 Z811 79),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2420,Z3612⟩,⟨Z1029,(R u100 Z1854 100),(R Z2646 u123 123),Z3997⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4139,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u121 Z1268 121),Z2064,(R u121 Z2941 121)⟩,⟨(R u91 (R u79 Z550 79) 91),(R u14 Z1516 14),(R u101 Z2320 101),Z3318⟩,⟨Z903,(R u37 (R u1 Z1677 1) 37),Z2472,Z3668⟩,⟨(R u85 Z1062 85),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2710 21) 37),Z4027⟩⟩,⟨⟨(R u100 Z183 100),Z1336,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),(R u57 Z3013 57)⟩,⟨(R u79 Z656 79),Z1553,(R u14 Z2347 14),Z3422⟩,⟨(R Z934 u81 81),(R u100 Z1753 100),Z2553,Z3818⟩,⟨(R u85 Z1108 85),(R u37 Z1911 37),(R u120 Z2792 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4089,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1182,(R u101 Z1985 101),Z2858⟩,⟨Z400,(R (R Z1446 u76 76) u124 124),(R (R Z2193 u44 44) u171 171),(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u79 Z776 79),(R u91 (R u79 Z1596 79) 91),(R Z2404 u15 15),Z3525⟩,⟨Z1002,Z1809,(R Z2615 u179 179),Z3910⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4123,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u120 Z1223 120),(R u100 Z2044 100),(R u57 Z2924 57)⟩,⟨(R u65 Z450 65),Z1500,(R u37 Z2278 37),(R (R Z3232 u64 64) u191 191)⟩,⟨(R (R Z829 u76 76) u78 78),Z1643,(R u79 Z2426 79),Z3635⟩,⟨Z1039,(R u100 Z1865 100),(R u60 Z2656 60),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1288,(R u57 Z2076 57),(R (R u121 Z2945 121) u123 123)⟩,⟨(R u79 Z556 79),(R u14 Z1520 14),Z2332,Z3323⟩,⟨Z920,(R u101 (R u65 Z1703 65) 101),(R Z2484 u128 128),Z3691⟩,⟨Z1076,(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z4033⟩⟩,⟨⟨Z285,Z1340,Z2150,(R u57 Z3112 57)⟩,⟨(R u14 Z681 14),(R Z1575 u27 27),Z2358,Z3447⟩,⟨(R Z957 u27 27),Z1758,(R (R Z2563 u58 58) u178 178),Z3824⟩,⟨Z1129,(R u101 Z1934 101),Z2796,Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4074,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1142 21),Z1957,Z2824⟩,⟨(R (R Z298 u69 69) u78 78),(R u91 Z1381 91),Z2164,(R u121 Z3137 121)⟩,⟨(R (R u14 (R Z697 u10 10) 14) u142 142),(R u79 Z1582 79),Z2372,Z3495⟩,⟨(R u91 Z971 91),Z1785,Z2586,Z3870⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4099,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1199,(R u101 Z1998 101),(R u120 Z2901 120)⟩,⟨Z406,(R u21 Z1458 21),(R Z2217 u123 123),Z3204⟩,⟨(R u14 Z791 14),Z1608,(R u79 Z2412 79),Z3551⟩,⟨(R (R Z1015 u28 28) u148 148),(R u100 Z1847 100),(R Z2620 u179 179),Z3917⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4128,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1229,(R u120 (R u100 Z2049 100) 120),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R (R Z507 u76 76) u78 78),Z1507,(R Z2299 u173 173),(R Z3237 u191 191)⟩,⟨Z883,(R Z1655 u128 128),Z2437,Z3645⟩,⟨(R u21 Z1048 21),(R u100 Z1870 100),(R u120 (R u100 Z2679 100) 120),Z4019⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4152,(R u12 Z152 12),(R u12 Z152 12)⟩,(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u121 Z2102 121),(R u121 Z2981 121)⟩,⟨(R (R (R u12 (R Z587 u10 10) 12) u44 44) u140 140),Z1539,Z2340,Z3359⟩,⟨Z925,Z1732,(R u57 Z2490 57),Z3756⟩,⟨(R u21 Z1082 21),(R u101 (R Z1904 u69 69) 101),Z2770,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4082,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1159 85),(R u37 Z1961 37),(R u120 Z2838 120)⟩,⟨(R u79 Z335 79),(R (R u91 Z1391 91) u123 123),Z2168,(R u121 Z3150 121)⟩,⟨(R u79 Z757 79),(R u91 Z1586 91),Z2383,Z3503⟩,⟨(R u91 Z982 91),(R u100 Z1796 100),Z2591,Z3901⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4114,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u120 Z1215 120),Z2011,(R (R u120 Z2909 120) u128 128)⟩,⟨(R (R Z429 u10 10) u137 137),(R u85 Z1481 85),(R Z2222 u123 123),(R Z3208 u128 128)⟩,⟨(R u12 Z795 12),(R (R Z1627 u28 28) u160 160),Z2416,Z3560⟩,⟨Z1023,(R u100 Z1851 100),(R Z2642 u123 123),Z3989⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4134,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u57 Z1254 57),(R u100 Z2055 100),(R u121 Z2934 121)⟩,⟨(R u12 Z516 12),Z1513,(R u101 Z2313 101),(R (R Z3262 u123 123) u128 128)⟩,⟨Z898,Z1659,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u21 Z1057 21),(R u37 Z1880 37),(R u120 Z2686 120),Z4024⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4160,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1331,Z2117,(R u60 (R u57 Z3002 57) 60)⟩,⟨(R (R (R (R u12 (R Z591 u10 10) 12) u28 28) u44 44) u140 140),(R Z1549 u78 78),(R u14 Z2344 14),Z3378⟩,⟨(R Z930 u81 81),(R u100 Z1750 100),Z2541,Z3811⟩,⟨(R u85 Z1104 85),(R u37 Z1908 37),(R Z2777 u56 56),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4086,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1169 85),(R u37 Z1972 37),(R u120 Z2842 120)⟩,⟨Z353,(R u91 Z1422 91),Z2188,Z3178⟩,⟨(R u79 Z772 79),(R u91 (R u79 Z1591 79) 91),Z2390,Z3521⟩,⟨Z992,(R u100 Z1800 100),Z2600,Z3907⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4118,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1219,(R (R Z2037 u36 36) u56 56),(R u57 Z2921 57)⟩,⟨(R u65 Z441 65),(R u85 Z1490 85),(R u100 Z2260 100),Z3225⟩,⟨(R u79 Z812 79),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u79 Z2421 79),Z3613⟩,⟨Z1036,(R u100 Z1857 100),Z2647,Z3999⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4140,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u121 Z1271 121),(R u57 Z2067 57),(R u121 Z2942 121)⟩,⟨(R u79 Z551 79),(R u14 Z1517 14),Z2325,Z3319⟩,⟨Z904,(R u37 (R u1 Z1678 1) 37),Z2474,Z3670⟩,⟨(R u85 Z1064 85),(R u101 Z1889 101),(R u37 (R u21 Z2716 21) 37),Z4028⟩⟩,⟨⟨(R u100 Z186 100),Z1337,(R (R (R (R Z2143 u10 10) u44 44) u58 58) u170 170),Z3105⟩,⟨(R u79 Z660 79),Z1557,(R u14 Z2348 14),Z3427⟩,⟨Z936,(R u100 Z1754 100),Z2557,Z3820⟩,⟨(R u85 Z1109 85),(R u37 Z1912 37),(R u120 Z2793 120),Z4065⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4090,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1187,(R u101 Z1986 101),(R u120 Z2888 120)⟩,⟨Z402,Z1447,(R (R Z2194 u44 44) u171 171),(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨Z777,(R u91 Z1597 91),(R Z2406 u15 15),Z3545⟩,⟨Z1008,Z1811,(R Z2616 u179 179),Z3911⟩⟩,⟨⟨⟨Z88,Z4124,Z88,Z88⟩,(R u120 Z1224 120),(R u120 Z2045 120),(R u57 Z2925 57)⟩,⟨Z455,Z1501,(R u37 Z2281 37),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1644,(R u79 Z2427 79),Z3639⟩,⟨Z1040,(R u100 Z1866 100),(R u60 Z2662 60),Z4006⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,Z1293,(R u57 Z2080 57),(R u121 Z2977 121)⟩,⟨(R u91 (R u79 Z557 79) 91),Z1527,(R u14 Z2333 14),Z3325⟩,⟨Z921,(R u101 (R u65 Z1704 65) 101),(R Z2485 u128 128),Z3692⟩,⟨(R u21 Z1077 21),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z4035⟩⟩,⟨⟨Z286,(R u91 Z1369 91),Z2154,(R u57 Z3117 57)⟩,⟨(R u14 Z687 14),(R (R Z1576 u15 15) u27 27),Z2361,Z3488⟩,⟨(R Z962 u27 27),Z1763,(R (R Z2565 u58 58) u178 178),Z3825⟩,⟨(R u21 Z1130 21),(R u101 Z1936 101),Z2797,Z4070⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
