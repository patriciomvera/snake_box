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
private def s2753601 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15436636262) (lf 57349) (lf 57349)) (lf 876589) (lf 5436465223) (lf 1908913)) (node (lf 11342520453) (lf 3959840787) (lf 9003002018649834291348) (lf 69827243663455)) (node (lf 1237015) (lf 4094074925) (lf 69825498701911) (lf 3326251)) (node (lf 55528894275589) (lf 125907840311429) (lf 4353927053985891008550) (lf 123154966773776))) (node (node (node (lf 106662426886276) (lf 139652204838996) (lf 106662426886276) (lf 106662426886276)) (lf 4094009381) (lf 1712209) (lf 2007219)) (node (lf 2951623176328392572936) (lf 6936804533563976614036) (lf 123709622509781) (lf 2089153)) (node (lf 1476558856) (lf 1432213955031851066) (lf 14967038159) (lf 3227973)) (node (lf 1026919682362613892) (lf 127008023109831) (lf 128108608659625) (lf 876579))) (node (node (node (lf 11074183301) (lf 15772450916) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 15101206673) (lf 974935)) (node (lf 1812127763) (lf 12953526453) (lf 14967070875) (lf 3178761)) (node (lf 14966595727) (lf 35738356260913) (lf 6913040483) (lf 3244369)) (node (lf 26940786663461) (lf 1044953874766020744) (lf 2056427) (lf 105565196386356))) (node (node (lf 11208351879) (lf 11215841098488869093392) (lf 51132995624981) (lf 16846119099)) (node (lf 3556941843) (lf 12550824091) (lf 68725718556749) (lf 3178789)) (node (lf 53330676293649) (lf 811075) (lf 130307497435301) (lf 3285391)) (node (lf 97318121824393) (lf 1053962173398220994) (lf 69826438291503) (lf 123158187999296)))) (node (node (node (node (lf 155655) (lf 1925315) (lf 155655) (lf 155655)) (lf 876603) (lf 7449731143) (lf 974931)) (node (lf 112709673787525) (lf 12148170899) (lf 531476438915366982) (lf 572024230805094494)) (node (lf 1237139) (lf 106115557187765) (lf 12913153249393756520526) (lf 3309873)) (node (lf 99517413531813) (lf 56630687948871) (lf 1071984270166999238) (lf 138548129792016))) (node (node (node (lf 2483101701) (lf 14362173526) (lf 2483101701) (lf 2483101701)) (lf 11879686309) (lf 1513262256791060496) (lf 1859795)) (node (lf 97316511015049) (lf 9002857884217955877012) (lf 123159866687700) (lf 16980385985)) (node (lf 12550627475) (lf 12953575611) (lf 1843297) (lf 3211591)) (node (lf 56627600613383) (lf 14564253893) (lf 1908965) (lf 98967321215016))) (node (node (node (lf 1543577607) (lf 15772467302) (lf 1543577607) (lf 1543577607)) (lf 12819226791) (lf 5704933395) (lf 2056315)) (node (lf 10134659219) (lf 105565532881064) (lf 53332555817045) (lf 3195149)) (node (lf 999903581619536014) (lf 292768064666468384) (lf 1876069) (lf 3162451)) (node (lf 57727649128485) (lf 876623) (lf 68726792233005) (lf 117659824472116))) (node (node (lf 13356032135) (lf 11879702673) (lf 46734747664404) (lf 68726792364093)) (node (lf 696341) (lf 35738222026805) (lf 123709890978005) (lf 3309861)) (node (lf 123158188531856) (lf 1859779) (lf 9003056068993060733092) (lf 3187075)) (node (lf 97318121808009) (lf 7315529805) (lf 16040911055) (lf 15772155968)))) (node (node (node (node (lf 548883) (lf 17047249022) (lf 548883) (lf 548883)) (lf 1925293) (lf 4058707078566841466894) (lf 1007667)) (node (lf 9731956871) (lf 33538661720085) (lf 531476438915268630) (lf 572022031244836926)) (node (lf 14429642887) (lf 139100905971885) (lf 15101321435) (lf 3277107)) (node (lf 125906229469349) (lf 12027736546106338197510) (lf 1071983720075411622) (lf 12885426211))) (node (node (node (lf 4630683653) (lf 125359358771296) (lf 4630683653) (lf 4630683653)) (lf 15906218149) (lf 123709085573265) (lf 16980549861)) (node (lf 7674566190327676371080) (lf 12416508055) (lf 8255152219) (lf 3187075)) (node (lf 6241394709) (lf 12953575599) (lf 436900847076114464) (lf 3162443)) (node (lf 127005338443943) (lf 15638143175) (lf 1925227) (lf 116559507521576))) (node (node (node (lf 2617368583) (lf 16913358972) (lf 2617368583) (lf 2617368583)) (lf 16040452239) (lf 14430150867) (lf 8523833435)) (node (lf 10403111059) (lf 8254890043) (lf 6241869909) (lf 3293455)) (node (lf 532513) (lf 35738154827808) (lf 59930430971973) (lf 3309923)) (node (lf 468396903785332744) (lf 1695949) (lf 15906676941) (lf 12080472116))) (node (node (lf 2751537159) (lf 11879686289) (lf 117112149942421) (lf 68726725247036)) (node (lf 5704687637) (lf 68723570860085) (lf 139103322218709) (lf 3227943)) (node (lf 811043) (lf 11953868503918561476612) (lf 61029942616135) (lf 9663963152)) (node (lf 8560118009301034123428) (lf 5167947789) (lf 140203773452495) (lf 14228676692)))) (node (node (node (node (lf 1597573) (lf 126458065109076) (lf 1597573) (lf 1597573)) (lf 1417261) (lf 13893165199) (lf 549504032302579762)) (node (lf 13892968591) (lf 32988905898004) (lf 999917878962176150) (lf 2089213)) (node (lf 1543675913) (lf 1564735) (lf 17114603743) (lf 3326271)) (node (lf 125905692565637) (lf 13893165191) (lf 7047274537) (lf 14362001443))) (node (node (node (lf 13221568645) (lf 138553498501216) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 15101206733) (lf 16443547829)) (node (lf 1204243) (lf 104465954128022) (lf 14967087323) (lf 3260675)) (node (lf 270233571573268492) (lf 1564847) (lf 15101321433) (lf 3293515)) (node (lf 15503581351) (lf 1044953874766020804) (lf 1007723) (lf 11275165736))) (node (node (lf 9597689991) (lf 26941189333009) (lf 14430134419) (lf 16980599003)) (node (lf 1220629) (lf 12819341499) (lf 6510321749) (lf 3326231)) (node (lf 6510092321) (lf 1597507) (lf 468429893160960036) (lf 3342701)) (node (lf 101716168335525) (lf 1794255) (lf 139104127590605) (lf 12885450816))) (node (node (lf 9740061023700435124228) (lf 7084346957107568115856) (lf 8117540287063797563540) (lf 16980484285)) (node (lf 98966046916740) (lf 68723839311925) (lf 1826911) (lf 3195179)) (node (lf 29139809902597) (lf 15369674949) (lf 4353927054535982596134) (lf 9664225296)) (node (lf 8560118009301034107016) (lf 14832771277) (lf 1941737) (lf 15033983072))))) (node (node (node (node (node (lf 155653) (lf 876611) (lf 155653) (lf 155653)) (lf 385059) (lf 6376005711) (lf 1712305)) (node (lf 11342585993) (lf 11289668610479358230546) (lf 1761367) (lf 69827243663423)) (node (lf 5838659603) (lf 68723570810925) (lf 69825498701903) (lf 3178801)) (node (lf 88253503491431971867082756) (lf 125908377182341) (lf 131407277777063) (lf 126453501706256))) (node (node (node (lf 1089541) (lf 123159664394326) (lf 1089541) (lf 1089541)) (lf 3020201997) (lf 53331750412305) (lf 2056419)) (node (lf 2951695242168969052168) (lf 9002857885867424759972) (lf 14564384981) (lf 17114603713)) (node (lf 2147663880) (lf 1432213955031851054) (lf 17114587351) (lf 3293509)) (node (lf 1026919682631049348) (lf 118211393151111) (lf 1908967) (lf 1925155))) (node (node (node (lf 13221666949) (lf 138553766936676) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 1728595) (lf 8523800679)) (node (lf 3422740499) (lf 12416622761) (lf 14698569883) (lf 3211529)) (node (lf 855771900466610318) (lf 35738356260897) (lf 106993846205060452603936802) (lf 3260753)) (node (lf 22542605918217) (lf 1044953874766004360) (lf 1941613) (lf 12080144436))) (node (node (lf 13355835527) (lf 11215908654132681342992) (lf 51132995510293) (lf 2072701)) (node (lf 46732801122323) (lf 16845856923) (lf 6241820749) (lf 3195173)) (node (lf 12953329809) (lf 1614019) (lf 9003074085041039229124) (lf 3309935)) (node (lf 128104984289447) (lf 1679437) (lf 13503516619794991923246) (lf 125357211287616)))) (node (node (node (node (lf 286727) (lf 16912449603) (lf 286727) (lf 286727)) (lf 10994736881380318609442) (lf 5302181903) (lf 974899)) (node (lf 112711552868493) (lf 1532083) (lf 423386199232135190) (lf 572024230805094462)) (node (lf 14429642899) (lf 139100906021045) (lf 12913288357932669026382) (lf 3326257)) (node (lf 95119098552453) (lf 56630151012359) (lf 1071984270166999206) (lf 139647641436176))) (node (node (node (lf 4630585349) (lf 15772336214) (lf 4630585349) (lf 4630585349)) (lf 12685025453) (lf 15101206735) (lf 1859763)) (node (lf 97317584773263) (lf 9002857885867424645268) (lf 1794139) (lf 1843393)) (node (lf 14698111123) (lf 12953575599) (lf 53332690051153) (lf 3227975)) (node (lf 10846892702916925472774) (lf 15637995717) (lf 15638241449) (lf 105564391079976))) (node (node (node (lf 2617319431) (lf 138553901154406) (lf 2617319431) (lf 2617319431)) (lf 11745419407) (lf 6107619411) (lf 8523849851)) (node (lf 10403094675) (lf 1531963) (lf 68725987057755) (lf 3244301)) (node (lf 999903581216882830) (lf 35738289143856) (lf 59930162520133) (lf 3211615)) (node (lf 57727649128457) (lf 745539) (lf 13429720636300764741676) (lf 123157382692916))) (node (node (lf 7305658333200028598407) (lf 106114751766697) (lf 50583239688212) (lf 68727664902236)) (node (lf 3556941829) (lf 4362575931) (lf 139103322218715) (lf 3326245)) (node (lf 303139) (lf 1613893) (lf 9003074083391570215076) (lf 3219847)) (node (lf 101716168319113) (lf 5436448781) (lf 16040911023) (lf 138551351017536)))) (node (node (node (node (lf 9518817198302440767492) (lf 117661971955796) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925295) (lf 14966989007) (lf 811091)) (node (lf 11745239183) (lf 32988906012708) (lf 122610110881991) (lf 4686022498755334094910)) (node (lf 1761431) (lf 1135012671898730676) (lf 123710025162959) (lf 3309875)) (node (lf 125905424130181) (lf 12027736550504384708614) (lf 1908841) (lf 548899))) (node (node (node (lf 4630814725) (lf 126458870415456) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 15101206733) (lf 16980549845)) (node (lf 7674638247921714299016) (lf 12013854871) (lf 6376087635) (lf 3195139)) (node (lf 6241624097) (lf 1564859) (lf 53332622934048) (lf 3195211)) (node (lf 11342766215) (lf 14564253833) (lf 893035) (lf 117659019165736))) (node (node (node (lf 2617434119) (lf 17046683755) (lf 2617434119) (lf 2617434119)) (lf 8781505959783715618958) (lf 14698586323) (lf 8523833403)) (node (lf 14161207443) (lf 4228341811) (lf 8389369947) (lf 3162391)) (node (lf 794657) (lf 12953559217) (lf 59930162274341) (lf 3178861)) (node (lf 468400752277372936) (lf 1679555) (lf 15906676909) (lf 15772057652))) (node (node (lf 1140924421) (lf 12953460905) (lf 121510599237781) (lf 16980599005)) (node (lf 46732801122309) (lf 8389107771) (lf 139103322218701) (lf 3260711)) (node (lf 1351717) (lf 11953940561512599404548) (lf 61029808365639) (lf 92368640737296)) (node (lf 8560081976655523119240) (lf 7315628109) (lf 140203773452463) (lf 14362001475)))) (node (node (node (node (lf 1204359) (lf 14227955796) (lf 1204359) (lf 1204359)) (lf 3288703013) (lf 16040845519) (lf 2056437)) (node (lf 1187857) (lf 103916265447589) (lf 972895731106496662) (lf 17114833121)) (node (lf 2214780937) (lf 69823350956091) (lf 140202699612375) (lf 3350935)) (node (lf 125906229436549) (lf 15503909063) (lf 7047258153) (lf 15033172003))) (node (node (node (lf 10000375941) (lf 139653010145376) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 1843409) (lf 16443416757)) (node (lf 1543675923) (lf 101167016493206) (lf 16846135515) (lf 3293443)) (node (lf 414348759649124364) (lf 17114325167) (lf 15101304993) (lf 3342667)) (node (lf 15503515783) (lf 972891882010476680) (lf 1941739) (lf 15771959336))) (node (node (lf 10134560903) (lf 35737416605737) (lf 14698569875) (lf 16980598971)) (node (lf 172051) (lf 16845873339) (lf 68725987057741) (lf 3244315)) (node (lf 4362346513) (lf 565315) (lf 486444291670442020) (lf 3162479)) (node (lf 92919941079177) (lf 1925327) (lf 139104127590573) (lf 13087801408))) (node (node (lf 9731907719) (lf 1466419) (lf 9003002018649834406036) (lf 16980353213)) (node (lf 116558232961156) (lf 4362575917) (lf 53332690034775) (lf 3244331)) (node (lf 55528894308389) (lf 14295801989) (lf 4058752127208773959718) (lf 13087408144)) (node (lf 385069) (lf 15906480325) (lf 1941713) (lf 15301640259))))) (node (node (node (node (node (lf 286725) (lf 1925187) (lf 286725) (lf 286725)) (lf 483375) (lf 7449747535) (lf 1071986469257216176)) (node (lf 9887797121270329483268) (lf 1482931) (lf 52232641470535) (lf 69827243532351)) (node (lf 5838659591) (lf 8389107765) (lf 69825364451415) (lf 3211569)) (node (lf 88255274378863047984037892) (lf 8412670172895966150788) (lf 131407143526599) (lf 9664552976))) (node (node (node (lf 872488965) (lf 125358687682646) (lf 872488965) (lf 872488965)) (lf 7315234853) (lf 53331750395921) (lf 2056403)) (node (lf 2951695242168969035784) (lf 9002857885867424759956) (lf 15101272279) (lf 2072801)) (node (lf 2147647496) (lf 1432213954964701230) (lf 17114587343) (lf 3342661)) (node (lf 1368103) (lf 127008023044231) (lf 15638257833) (lf 16912449571))) (node (node (node (lf 13221798021) (lf 139653278580836) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 5839167571) (lf 8523800663)) (node (lf 5570224147) (lf 12953526441) (lf 9224371956933029675162) (lf 3326217)) (node (lf 999887088542466190) (lf 35738356162593) (lf 15504023779) (lf 3293521)) (node (lf 26940786663433) (lf 630851) (lf 68726792429645) (lf 13087703092))) (node (node (lf 11208417415) (lf 106114751783081) (lf 50583239802948) (lf 68727732019293)) (node (lf 172037) (lf 9224227824150620029082) (lf 8389369941) (lf 3227941)) (node (lf 15100813457) (lf 1630403) (lf 9003074085041039229092) (lf 3342703)) (node (lf 128105521160359) (lf 5436448837) (lf 13503584176538449985582) (lf 126456722931776)))) (node (node (node (node (lf 548871) (lf 16913031292) (lf 548871) (lf 548871)) (lf 1433773) (lf 7449862223) (lf 1007715)) (node (lf 112161729912964) (lf 1466515) (lf 531476438915366934) (lf 572024230804963390)) (node (lf 14429642899) (lf 106115557138605) (lf 12913288357382577635406) (lf 3195187)) (node (lf 125905692598437) (lf 56630687883271) (lf 1044962122311188646) (lf 11274616867))) (node (node (node (lf 1409392645) (lf 138552827412566) (lf 1409392645) (lf 1409392645)) (lf 12684992677) (lf 1712335) (lf 1728691)) (node (lf 97317584773257) (lf 12416606375) (lf 6376104027) (lf 139654889996480)) (node (lf 14698373275) (lf 1581247) (lf 53332690051105) (lf 3293511)) (node (lf 10847144907794593103878) (lf 13356277897) (lf 15638241449) (lf 11274838056))) (node (node (node (lf 4764803079) (lf 139653412798566) (lf 4764803079) (lf 4764803079)) (lf 16040452263) (lf 5839151123) (lf 8389615707)) (node (lf 12013707411) (lf 4228358203) (lf 6510321755) (lf 3293453)) (node (lf 1318945) (lf 35738289143840) (lf 59930162520101) (lf 3293535)) (node (lf 216195324652584968) (lf 876635) (lf 13429788191944845393964) (lf 125356405981236))) (node (node (lf 1122313) (lf 11879686313) (lf 121510599237843) (lf 68727664902204)) (node (lf 5704425477) (lf 68723839311931) (lf 139103053766869) (lf 3162407)) (node (lf 319523) (lf 55531042086981) (lf 9003074085041038983332) (lf 3277179)) (node (lf 101716705222793) (lf 6241755205) (lf 17114718415) (lf 139650862661696)))) (node (node (node (node (lf 1106053) (lf 123159530176596) (lf 1106053) (lf 1106053)) (lf 1925307) (lf 14966972615) (lf 811059)) (node (lf 13892722831) (lf 32988906012692) (lf 122609976533143) (lf 17114718399)) (node (lf 14429642887) (lf 1135012671898730668) (lf 15101321431) (lf 3211583)) (node (lf 99517413499013) (lf 14430101703) (lf 7047274597) (lf 1597475))) (node (node (node (lf 10000343173) (lf 15033262176) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 1712333) (lf 16980549813)) (node (lf 7674638256168252850312) (lf 12819161239) (lf 8255168603) (lf 3227907)) (node (lf 6241296397) (lf 17114325179) (lf 53332622835744) (lf 3244363)) (node (lf 15503532199) (lf 15637995657) (lf 909419) (lf 123156577386536))) (node (node (node (lf 4764917767) (lf 17047576702) (lf 4764917767) (lf 4764917767)) (lf 1450033) (lf 14295916691) (lf 114248139091603012690067514)) (node (lf 14161240211) (lf 4228341787) (lf 53332555767885) (lf 3227927)) (node (lf 4362346513) (lf 12953526449) (lf 486445941139456068) (lf 3195245)) (node (lf 468400752277356552) (lf 1925325) (lf 16980484301) (lf 138550545711156))) (node (node (lf 2751537157) (lf 11879653521) (lf 134704470204565) (lf 16980598973)) (node (lf 117110136283283) (lf 35738221977645) (lf 139103053717709) (lf 3326247)) (node (lf 29140078370853) (lf 14295867589) (lf 61029808136231) (lf 98965710602256)) (node (lf 8560118005452542083208) (lf 6241755149) (lf 9372022478413690945710) (lf 14362894422)))) (node (node (node (node (lf 1597575) (lf 15772319828) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 16040714383) (lf 2007267)) (node (lf 26939175837705) (lf 101716973625493) (lf 999917878962077846) (lf 17114833089)) (node (lf 17593662603272) (lf 69823350956079) (lf 14967070935) (lf 3178821)) (node (lf 810742502202318980) (lf 14430036103) (lf 15638257893) (lf 15301640227))) (node (node (node (lf 11074117765) (lf 126459138850916) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 15101206673) (lf 1040503)) (node (lf 3422724115) (lf 104465954029718) (lf 14832853147) (lf 3326211)) (node (lf 414364153214566412) (lf 2089151) (lf 8302034753247350751392) (lf 3178833)) (node (lf 1035923583082487942) (lf 1044949476048404616) (lf 1958123) (lf 138549740404776))) (node (node (lf 11208302727) (lf 35737416605713) (lf 8043744303020015894674) (lf 17114816731)) (node (lf 3556941843) (lf 12819325083) (lf 6510321741) (lf 3277083)) (node (lf 6509830161) (lf 581699) (lf 486445941139210276) (lf 3211631)) (node (lf 128104447402149) (lf 1794243) (lf 1957999) (lf 116561118134336))) (node (node (lf 11342520455) (lf 3959857203) (lf 9002984002601856041108) (lf 9335178535360133824700)) (node (lf 116560313360530) (lf 68723839311917) (lf 69825498701915) (lf 3260715)) (node (lf 55528088969221) (lf 15369543813) (lf 4353900032388126785574) (lf 116557896908816)) (node (lf 368675) (lf 8707854109071898083468) (lf 1941681) (lf 15302418532))))) (node (node (node (node (node (lf 548869) (lf 1597547) (lf 548869) (lf 548869)) (lf 876591) (lf 6375989319) (lf 1007735)) (node (lf 95117487743109) (lf 12550840499) (lf 52232641372183) (lf 69826438225983)) (node (lf 1252047976952643590) (lf 8389107757) (lf 69825364418639) (lf 3244337)) (node (lf 88255274414894044026257412) (lf 1630279) (lf 131407143297191) (lf 15771762704))) (node (node (node (lf 1409359877) (lf 126458199326806) (lf 1409359877) (lf 1409359877)) (lf 7315365933) (lf 1513254010252525584) (lf 2056371)) (node (lf 88520417992845) (lf 9002839869819446395028) (lf 15101272277) (lf 2072769)) (node (lf 1270064576834265106) (lf 12953575611) (lf 9371954918371161194702) (lf 3162439)) (node (lf 56628003282983) (lf 8486466157489704943750) (lf 15638257833) (lf 17046683683))) (node (node (node (lf 1105927) (lf 15435915366) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 6107603027) (lf 7986798679)) (node (lf 3025491222364862709779) (lf 106115288703145) (lf 1810525) (lf 3178765)) (node (lf 999903581619568790) (lf 35738221944865) (lf 1053968771944571074) (lf 3342673)) (node (lf 26940786647049) (lf 647235) (lf 68726792429613) (lf 116560312827956))) (node (node (lf 13355901063) (lf 11879702697) (lf 50583239802900) (lf 68727731888189)) (node (lf 434197) (lf 1548349) (lf 8389369933) (lf 3260709)) (node (lf 15101075617) (lf 1728707) (lf 8707908163813707907236) (lf 3252619)) (node (lf 101716705222821) (lf 6241787981) (lf 17114718439) (lf 12885778496)))) (node (node (node (node (lf 286739) (lf 17046683715) (lf 286739) (lf 286739)) (lf 1532077) (lf 7449731087) (lf 1007699)) (node (lf 1215997189231337478) (lf 1482805) (lf 531472590289027094) (lf 572024230268092478)) (node (lf 1237127) (lf 139101174472885) (lf 123710025195735) (lf 3227955)) (node (lf 99517145063557) (lf 12027664488512300269574) (lf 1071984270166769830) (lf 12080021539))) (node (node (node (lf 2483200005) (lf 139652339056726) (lf 2483200005) (lf 2483200005)) (lf 11611185293) (lf 14027448465) (lf 1126034062429536434)) (node (lf 6493974569610265067656) (lf 12819308711) (lf 6241869907) (lf 3162371)) (node (lf 119859250946194) (lf 17114341567) (lf 53332622934096) (lf 3342663)) (node (lf 11745435815) (lf 14027382921) (lf 1908905) (lf 13087604776))) (node (node (node (lf 1543626759) (lf 16912449643) (lf 1543626759) (lf 1543626759)) (lf 16040583343) (lf 102157552558725185994768402) (lf 8389615675)) (node (lf 14161191059) (lf 4094124083) (lf 68725718605909) (lf 3326221)) (node (lf 270353) (lf 35738289045536) (lf 55531981545509) (lf 3318163)) (node (lf 468400752277372964) (lf 12175328519692063703106) (lf 16980484325) (lf 126455917625396))) (node (node (lf 1140924423) (lf 12953460909) (lf 119311307530389) (lf 68727664771132)) (node (lf 5704687637) (lf 4094124085) (lf 123709890928845) (lf 3211559)) (node (lf 417827) (lf 55531042021381) (lf 1892455) (lf 3342715)) (node (lf 6789194545579406164104) (lf 7315497029) (lf 17114718383) (lf 14227767363)))) (node (node (node (node (lf 1204357) (lf 125358553464916) (lf 1204357) (lf 1204357)) (lf 128655344124076) (lf 16040714439) (lf 679987)) (node (lf 11745222791) (lf 29140413874196) (lf 999917878962176198) (lf 1148555359906676926)) (node (lf 2214780949) (lf 1135012671898681516) (lf 15101321423) (lf 3277119)) (node (lf 125906229502117) (lf 15503843527) (lf 57731273498665) (lf 14227767331))) (node (node (node (lf 11074084997) (lf 15772418144) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 14027432081) (lf 16443547861)) (node (lf 7674638256168252833928) (lf 104465954128038) (lf 6376087579) (lf 3252619)) (node (lf 6241624085) (lf 17114325179) (lf 53332488618016) (lf 3260747)) (node (lf 11745419399) (lf 14564335753) (lf 876643) (lf 126455112319016))) (node (node (node (lf 4765048839) (lf 139654889193596) (lf 4765048839) (lf 4765048839)) (lf 35737416622121) (lf 14698602707) (lf 17114833147)) (node (lf 7748434236364146507923) (lf 8254906427) (lf 68725987057749) (lf 3277079)) (node (lf 6509830161) (lf 7121298999747529801888) (lf 486445941139456036) (lf 3309933)) (node (lf 97318121824421) (lf 1695939) (lf 16980484269) (lf 139650057355316))) (node (node (lf 2751602697) (lf 12953460881) (lf 9003002018649834406084) (lf 16980484317)) (node (lf 117110136283269) (lf 4362575925) (lf 1135030266232520908) (lf 3162411)) (node (lf 55528357437477) (lf 15369609413) (lf 4353927054535982596166) (lf 105562780467216)) (node (lf 8560118009301034123400) (lf 14027432133) (lf 1958125) (lf 15033172035)))) (node (node (node (node (lf 1597587) (lf 138552693194836) (lf 1597587) (lf 1597587)) (lf 7315267629) (lf 8781650092566125265038) (lf 2007251)) (node (lf 44533509398537) (lf 134702322458773) (lf 999917328870719638) (lf 2089185)) (node (lf 2147663892) (lf 1432179870104240174) (lf 17114587355) (lf 3195205)) (node (lf 1026915284316102788) (lf 15503777927) (lf 15638257893) (lf 15435874339))) (node (node (node (lf 13221601413) (lf 15301697636) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 1712273) (lf 974951)) (node (lf 5570207763) (lf 104465551376534) (lf 16846151899) (lf 3350935)) (node (lf 10805764239) (lf 1581121) (lf 1859683) (lf 3211601)) (node (lf 1384489) (lf 1044953874094915720) (lf 1925347) (lf 139649252048936))) (node (node (lf 13355786375) (lf 35737416572945) (lf 1744981) (lf 17114816699)) (node (lf 5704425491) (lf 16845889723) (lf 8389402717) (lf 3293467)) (node (lf 6510092321) (lf 680003) (lf 130307497681061) (lf 3244399)) (node (lf 101716705222823) (lf 1925339) (lf 69826438291535) (lf 117660629778496))) (node (node (lf 9731907717) (lf 3557187603) (lf 9003002017000365523092) (lf 2089087)) (node (lf 116560313360516) (lf 8389140541) (lf 53332690001999) (lf 3309867)) (node (lf 55528894341157) (lf 125908377247941) (lf 4353927054535982366758) (lf 117657408552976)) (node (lf 483373) (lf 1695823) (lf 15906513073) (lf 15435874371))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x47a32ac5b90ca9 0x1884155485981de 0xa1415c42a18542 0x216e325868c8557) (w 0x119242ec4450919 0x1a3242fc66b0c1e 0x122a430c6090c1e 0xe12245c4910c12)) (q (w 0xa52248c6390c76 0x18742b6460981de 0x18ac2c545678ace 0x182c30b848c8adb) (w 0x120430f847890c7 0x1206222846688f3 0x1272432c64b0cdd 0x11f2433c513072a))) (q (q (w 0xa52434c0f706f6 0x21ae30b82f701ce 0x21b6146828b025d 0x1f32379c7610de5) (w 0x205a437c7d50b9e 0x1faa438c81f0b9e 0x85a0b3c83902ce 0x15da194c3290662)) (q (w 0x1dac39943318a82 0x21d61ce806a90e7 0xae243bc33d0579 0x173c2b14879867a) (w 0x1fb243ec37910f7 0xe6c24d487f90f2 0x220e32586889103 0x1a22442c5150931)))) (q (q (q (w 0x222624488878c1e 0x11aa445c5010a69 0xdd423b488d89b2 0x2246325868a911f) (w 0x6240c88841042d 0x22561ce849c9127 0x20c244bc65b05c9 0x18f434548998b2a)) (q (w 0x227613582169137 0xc9244fc37508f1 0x2286308827d0d12 0x228e31a86330f8d) (w 0x1a32012c0250271 0x1d3c39c48a58c7a 0x229e10583cf0dfe 0x22a62de85ef042d))) (q (q (w 0xa92455c1b30575 0x2222456c0f50512 0x82205c40b081e 0xc6415c440f873a) (w 0x82c35f87009113 0xcb40d982bc8e03 0x22c62228468915f 0x1b52459c6150ab1)) (q (w 0xfdc1e046d58ece 0x1afc36c43f7877e 0x22d611482168db3 0x163a45bc39d0935) (w 0x6bc15e48b9836a 0x22f619a82169177 0x103a45fc32d0571 0x15042ac440f86ca))))) (q (q (q (q (w 0x230e328868c9183 0x1312462c62d0575 0x185c23448c78cb2 0x1bfe37f820a9193) (w 0x7da465c4170be9 0xf0a466c5af04e6 0x19ba467c42100da 0x130429348d1898e)) (q (w 0x23561bc856891a7 0x235e1e788730eb9 0x73a46cc31d0bc6 0x1d9c35a48db82e6) (w 0x237e00986fb11bb 0x11fa470c311042d 0xc2c47048e3898e 0x4c46e873491c3))) (q (q (w 0x21b40a548dd879e 0x189c34b48e58572 0x23a617f866e91cf 0x1222475c7670e69) (w 0x158a476c6450a02 0x1afc35e48ef8bb2 0x1afe14480d68d7b 0x23c623286130aa9)) (q (w 0xa94199822d042d 0x23ce14282ab054e 0x158a47ac28b0c5d 0xf0a47bc46506d6) (w 0x5ec0e748f980fe 0x23f6145821691f7 0x18ba47fc64b0cd5 0x3c423349018cb2)))) (q (q (q (w 0x85a482c4d91207 0x170c33549078cbe 0x1adc35a80129213 0xa5c30b84668d6b) (w 0x242e03b81228d6f 0x1d92486c2f90cdd 0x40408f490f8e02 0x244e1f7866a9223)) (q (w 0x24560dc88fd0571 0xa8a48bc0d908d5 0xb7c3174919850a 0x85c48a828b1237) (w 0x6c410b491d8372 0x237e46f820a923f 0xbe4490c6110529 0x1bec105490d921a))) (q (q (w 0x119c307866a8df7 0x249630685549247 0x85a39ac735079d 0x183c33749278612) (w 0x492495c4651253 0x232414b492d80da 0x24c611682a4925f 0x1592499c0ef052d)) (q (w 0x184434649358bb6 0x24e626a8464926f 0x1abe35886af0025 0x14ca358c4d908cd) (w 0x54c299493b89b2 0x24fe080848a927b 0x1a5a483c5c1120d 0x250e32e89418a3e)))))) (q (q (q (q (q (w 0xb924a2c4f90a65 0x36408f49478516 0x243a4a5c1011293 0x1a3412185e30636) (w 0x1da4370490f8d12 0x253e1c18568929b 0x4924a8c33d0d2d 0x1844337495381d6)) (q (w 0xae24abc29512ab 0x14043df495984f6 0xa34317495b8f66 0xcdc34b495d88aa) (w 0x257e0da87aa866f 0x3c44b0c4d90901 0x2596065814492c7 0x18ba4b3c4510931))) (q (q (w 0x1d2a170c2e305c2 0x1434171c3cf10e6 0xcde32f833690e7 0xd424b4c101091d) (w 0xc34493496b84be 0x25b61168314924f 0xc5a4b7c0d308b9 0x14f2189c313041e)) (q (w 0xdac23c43178a2a 0x25ce228847c92e3 0xbfc4bac15106a1 0xa5c30a855692ef) (w 0x25ee272848092f3 0x25bc317497d81e2 0x17041ef85bf1012 0x25fe04980b492df)))) (q (q (q (w 0xeea4c0c4e508cd 0x125a4c1c4a50876 0x12844b949858a26 0x61c4a686f6930f) (w 0x143c24b494d8416 0x116424d498988ae 0x249a4c6c10d1317 0x15e24c7c30f10a2)) (q (w 0x1dac38f49918a82 0x19ba4c9c73f0e3f 0x21fa4cac64b09ca 0x1a415d49978202) (w 0x1784453499980ce 0x15142c5499b8bbe 0x17741c38590933b 0x69408082ba933f))) (q (q (w 0x268e26384789343 0xa9c15282d912d9 0x94e049825292db 0x15da4d2c1b9056d) (w 0x18f442d49a78bba 0x26ae19782b69353 0x15624d6c4a112cd 0xdc15049af86d6)) (q (w 0x91c45a49b1806a 0x26ce320885c916b 0x163235ec6bd0025 0xaea4dac5450b3a) (w 0xcec45e49b78376 0x18e40cd82a68677 0x26e612682b6917b 0xa1415582490575))))) (q (q (q (q (w 0x26f632d82171377 0xa9a4dfc3870911 0xbfc43249319262 0xc6415b49c189ca) (w 0x271619d82aa9387 0x19f24e3c5410af9 0x26ec47949c98c92 0x272e19782aa91e7)) (q (w 0x67a4e6c095083d 0xa9c23e89cf86f2 0x10ec2d183c093a3 0x2756278847a93a7) (w 0x275e2e883770ac5 0x16224ecc0f11301 0xcb415e49db8a8a 0x274e1cf89d293bb))) (q (q (w 0x1c824efc2ff1095 0x23ae1b983cf11d6 0x278601e822f033d 0xe9a2fac5bd0be9) (w 0xda42a343a786ca 0x11761b3845c8a8f 0x12421c2c3630709 0x1294433449186c6)) (q (w 0x232e2de88ca90cf 0x17324e5c2c11395 0x16cc2e545cd8b66 0x6ae0b681aa8b97) (w 0xa0a0d6c16d0359 0xd7c227428382de 0xdce1ad8372889f 0xe4a1c7c35d071d)))) (q (q (q (w 0xd741c8439386ba 0x60e0b581828723 0xdc22f2c5b50bc9 0x16d42f1437186b6) (w 0x150e2db85428bc7 0x61a0c2c16b0309 0x43c457418782d6 0x235631b88d4915f)) (q (w 0x253a49ac6311269 0x141c205494f8c6e 0x266e2da899a8817 0x4a35dc6bb0025) (w 0x1ae400946b38d66 0x1ae637b820a8027 0x82a37bc6f90415 0x1c3c141420b8dfa))) (q (q (w 0x1bf638882828df3 0xa0a386c70d0505 0x1cc41e742838e26 0x1c4639983ce8e1f) (w 0xf3a389c737079d 0x1cec1e747318e72 0x113e3a4844e879f 0x19522a1c7510a85)) (q (w 0x1dbc32a47338eda 0x1b4e3b486d28cab 0x1c9a376c7690dd9 0x1da43ad47278ed2) (w 0x1ae63b486b88e6f 0x113a387c7690e1d 0x1dac364444f8ed2 0x1b8e3b586e28d93))))))) (q (q (q (q (q (q (w 0x1aca39cc76b0ea9 0x1dac37b46b38ed6 0x1c363b5870c8def 0x1b92388c76b0e21) (w 0x1d9c37846e58ece 0x1c863b387208de3 0x1be2395c7670e55 0x1d8437346f98ece)) (q (w 0x1cee3b087428dcf 0x82a009c7610025 0x1d84389420b8ec2 0x1b363a786cc8e27) (w 0x1b7a368c74f0da1 0x1d3c39146df8e9e 0x1cb63a7872c8e47 0x1d323a1c74f0e89))) (q (q (w 0x1d3c35d47458e9e 0x1cc63a787308d77 0x1baa38cc71b0e31 0x1c6c37a46eb8e36) (w 0x1b1638d86c48deb 0x1c2a367c71b0d9d 0x2024010470b8e36 0xf5e1eb80208e37)) (q (w 0x821b3c3670041 0x1e54010436386c6 0x1d3640380208e93 0x821acc3590041) (w 0xda4010436586ca 0xf4e1e9802086d3 0x821eec3dd0041 0x1ff4010474f8f5e)))) (q (q (q (w 0x1d563f880208ea3 0x823adc7db0041 0x20440104761901a 0x1da63fa80208ecf) (w 0x823b5c8010041 0x1f14010476d8ff2 0x863bd80208edf 0xf8200fc01f07c1)) (q (w 0x741f040198032 0xf8616288ae803b 0xaf22a1c1710a85 0x1914205477b922a) (w 0x1e5630588a08817 0x25e23d7c615052d 0x5ec2ae47c582f6 0x5ec45982928fb7))) (q (q (w 0x11541bd83668fe3 0x18cc278847b08f2 0x9fc13e88de8feb 0xa6414a81790ff3) (w 0x16a41bc83c28ffb 0xdf41e148018876 0xd42403c5a90876 0x6d42c6480985ee)) (q (w 0x24c418a82a4901b 0xae2408c6270cbe 0x16bc1e048a18676 0xfbc45348af8876) (w 0x155c2ac85b3043e 0x24560c782a69167 0x20424bcc635050a 0x6cc1b348118c36))))) (q (q (q (q (w 0x6d42c548c5918a 0x27960bd829293c7 0x126a4f3c4a308f9 0x10415149e98202) (w 0x27b638e837093d7 0x27be2ab860d0cd5 0x27c6224844711b9 0x15624f9c0e90249)) (q (w 0x1c44f849f582e6 0x2326464829493ef 0x237e0d381a911bd 0xadc0b981a5039d) (w 0x230a4fcc2851232 0x39409248c389fa 0x4c36b810693f7 0x5b40b581ce93fb))) (q (q (w 0x280608580d693ff 0x11a2501c0e908cd 0x281e1ad8a0581d2 0x494233807513ed) (w 0x14da4fbc4d901d2 0x3a408f4a0989b2 0x27e616089f89417 0x27e2506c0df023d)) (q (w 0x44c45f49f9865a 0x1862507c2850582 0x13f42994a118a96 0x47a50ac4c91427) (w 0xc8a4d0c1cf1342 0x1862190c321040a 0xb0448c43238a9e 0x286631f8576942f)))) (q (q (q (w 0xaa250dc5230d2d 0x287e06c8a1d82e6 0x13242994a21850a 0x284e2668a129447) (w 0x28961ce80f506c5 0x15542ab817d06e1 0x5cc06c89a0944f 0xa141608919054a)) (q (w 0x28a63068a269343 0xd42515c0db0275 0x3dc3ad4a2d85f6 0x28c60898498945f) (w 0x28ce07a80f706b1 0x1aea51ac4f5111d 0x7c3ad4a3781b6 0x1d9a51cc019003a))) (q (q (w 0x28ee42a8019003a 0xae251ec2c106ad 0x283c3f14a3f8582 0x28f61968a3c9483) (w 0x5ac0b885570f39 0xb040b989189487 0xd6c1b087fb0ab2 0x11442518498948b)) (q (w 0x291a524c113148f 0x48a525c1130a46 0x4543b349e993d2 0x22560888894949b) (w 0x213a527c4d70a6d 0x29462d985b90cda 0x19aa529c0d908f5 0x128c23d4a558b72)))))) (q (q (q (q (q (w 0x19bc326887294af 0xb343454a5990ca 0x296e39888730dfe 0xdc245bc111116d) (w 0x29760ea855d00ea 0xbcc52fc64f0cdd 0x21a631d886894c3 0x298e11d823d0d15)) (q (w 0x29961af835b08c9 0x299e11d823d0d21 0x7440b680530d5d 0x3b406f85530246) (w 0x109c233846500ee 0x1d5c3878743088e 0xfa420185cd0ea6 0x16cc53285370a66))) (q (q (w 0x492534c21f02a6 0x71c1548a6b81b2 0x16dc459828502e6 0x1cfc3888209040e) (w 0x7441428a1c94db 0x37c1e786bd00a6 0x49409187e701b2 0x29b4213807704be)) (q (w 0x29be14282a8943b 0x1c4091805303a1 0xf361e689f694e3 0x29b6187863514da) (w 0x109c539c07713e5 0x4f2536c40314da 0x1c44100808501d2 0xb9c213873f0d92)))) (q (q (q (w 0xf345398a65143a 0x14dc299840314da 0x290c532863502a6 0x29a4478836f06da) (w 0x14cc20189f6879b 0xf3442781530a6e 0x29a452188f106da 0x1ce438243cd94ca)) (q (w 0x87c1f482630b9a 0x1c3c3a985cc943b 0x16cc10f83e914d3 0x29d603a81d094db) (w 0x87c534c5b314d1 0x15042f1868894ef 0x7fc10d88b30c1a 0x1c44382875d04c6))) (q (q (w 0x29ee35c870294f3 0x1c3c39e4a7d84c6 0xd845134a7f884e 0x109c39f871f0e22) (w 0x2a0e1cd84969503 0x1c92542c21f0b99 0xd6c01883710d7a 0xa1416082a4950f)) (q (w 0x289a545c0d91513 0x1ce45428a810b6e 0x2a06213873f0e3e 0x6e4129c33904a5) (w 0x207440c82170bd6 0xc2c546ca470efa 0x3640808a6f0622 0x5cc0e381250246))))) (q (q (q (q (w 0xfa42aa855d0a82 0x18d412a8a8107ca 0x2a460808a46951f 0x1dc12f81230fba) (w 0x100c27c84fd151e 0x2a4e34c8820951f 0x13e454ac113148e 0x2a660188124952f)) (q (w 0xf345078a8f152d 0x2a3e0a985330a6e 0x41c2db86d9079d 0x238236cca710aae) (w 0x16dc2ab4a978372 0x2a7637c86fa9537 0x2a5c4264a9f85a6 0x9344704a9790aa))) (q (q (w 0x178c3454aa18b7a 0x207c27c8a489547 0x45408687609493 0x128c5238869154b) (w 0x2a3c5244aa788a2 0xf361e681530a66 0x1714131870b079d 0x19ac531821d0b66)) (q (w 0x192c43284fd0a06 0xb3c30c4a498c7a 0x1e4c401836114fa 0x2924531821d06be) (w 0x292631e864b10ca 0x29fc52ac5b314a9 0x171427e85370806 0x178a547c64b0cd6)))) (q (q (q (w 0x15452d854d0afa 0x41c0058a7100a6 0x1dc092812301be 0x87431e8a63151e) (w 0x1d8c38986d710ca 0x171427e8a650e62 0x14dc201864b0cd6 0x1be430c454d94aa)) (q (w 0x1e4c00883610df6 0x292454782ed06be 0x18f43258a6314aa 0x229a524c865043a) (w 0x1b5c083800b05e6 0x291236bc0bb0e26 0x1b5c3f787d90c76 0x1dc12f81250246))) (q (q (w 0x100c52a828f1492 0x18f453184fd0a6e 0x1714432821d05ce 0x15362a6864b0cd6) (w 0x1b5e2f185410c31 0x29160b6816b03a1 0x171c524c21d0ce1 0x100c52a89f694b7)) (q (w 0x23c24fbca650a6e 0x27dc547c5c506da 0x2aa63a1842693ef 0x27dc10182630e12) (w 0x2a3c29b840314b6 0x2aa655486fe93ef 0x100c52a8a5905da 0xbb452f4aab94ca)))))))) (q (q (q (q (q (q (q (w 0x2aae555853694bf 0x2ab62f385a30c09 0xe3c2f2857b0f3e 0x109c39e87270e6e) (w 0x5c43d38a430b86 0x95c555816d0016 0x108452d825513ee 0x29cc54785370806)) (q (w 0x29545308a7c8af7 0x18ec3ee473d94b6 0xa8414282c10552 0x74406c89f782e6) (w 0x2145154aab824a 0x109c39f86c90d66 0x109a364c07500e2 0x2aaa515c6b50e82))) (q (q (w 0x296425b82e70d92 0x2aae2018a5510e6 0x1f64557c6a1101d 0x19aa555c5371556) (w 0x24962e283e5124a 0x296c39e82391555 0x1cf60a98537124a 0x98c1b887230e11)) (q (w 0x5ac0b882030ab2 0x249452d873d000a 0x2aa2384c1530a6e 0x14dc492840314aa) (w 0x264c213473d94be 0x5c42ac83711327 0x95c39e800502d6 0x24942018a5b0e12)))) (q (q (q (w 0x29c2384c1530a6e 0xb9c07286b513ee 0x1d1428683cb14b2 0x295453086ff0df6) (w 0x48c52280bb01b2 0x1dc12f8259024a 0x15342bd89250e12 0x296c0a985370806)) (q (w 0x148c3f64259879a 0x96612c893c879b 0x2642286c0550af9 0x492384c23d0472) (w 0x155a3a2c07501da 0xdb44f849f78a82 0x296e532846708d6 0x2aa6160898f0541))) (q (q (w 0x101c555c40d0aed 0x2a6603a8a989563 0x49409180bb0d79 0x2a22559c1c702fa) (w 0x143255ac635061e 0xc42ac450d80a6 0x1ad43834ab782fa 0x2ae61f283708e0f)) (q (w 0x290a55dc52310ad 0x155255ec203143a 0x2acc53a4abf8a82 0x29d63a987590d5e) (w 0x1fa431a88e10551 0x2aa61428aa90fd6 0xb0431a830f1231 0x2b0642787e71567))))) (q (q (q (q (w 0x2aa609280d91551 0x2b0e55989cb10ad 0x98c38284dd0e21 0x71c5608aa9046e) (w 0x29a2562c1730436 0x22cc2ab81ff07e6 0xfb41f9855c94d3 0x1cd406d86b4958f)) (q (w 0x7fc18f868a9593 0x1d8c53182630bc6 0x1cc430687170e16 0x155c2db8713079e) (w 0x2b145638a7713ee 0x140c256852d0c7a 0x202c35387d88e27 0x13c09a80a0958b))) (q (q (w 0x13e05d817d13fa 0x13c5638a770db1 0x48c0928a450176 0x12b4281871300ee) (w 0x113a027c52d0a56 0x28623084af017e 0x1b5a05fc113057d 0x1a343448a9f080a)) (q (w 0x194c05d87370142 0x29f409181250e06 0x86c0e38ac104c6 0x286533828f02e6) (w 0x1d74264871f1571 0x1a2420285e314f2 0x157430685b71532 0x2af405089f70aae)))) (q (q (q (w 0xf9c31e8a67143a 0x114452b40a18a6a 0x18d453987dd026b 0x2aa44dd82c10fd6) (w 0x49406c81230202 0x1834534444f80ee 0xafc18c88c30d1a 0x113c0b981d1034a)) (q (w 0x108c0918a450202 0x54c29a80a100ee 0x131c142804f14ce 0x13e562863d04b2) (w 0x28651384630aa9 0x113e3a986d3020d 0x2a32230c3f314ed 0x229a36bc25508c6))) (q (q (w 0x1b5c2aa85b709ba 0xd34343831b1322 0x29bc17383110616 0x48c092810101b2) (w 0x57c0b981c70382 0x18d412d825704be 0x70628184ad09f2 0x1c4418d875d1545)) (q (w 0x27dc30685b7114e 0x1b5e31e8ac70aae 0x140c2308a430382 0x95c31e8259095a) (w 0x1d620e0c04f04b6 0x16cc54286d98e02 0x16e42da86888e07 0x287630686888e27)))))) (q (q (q (q (q (w 0x133445384050142 0xc6c38187010e4a 0x36453782e7069a 0x5cc0b581c7024a) (w 0x14d41f3825b04ae 0x289e31e871302be 0x1c0c230831b1185 0x27dc306890e948b)) (q (w 0x18f43898a450aae 0x18343818556948b 0x101434886890636 0x29161f3863d148a) (w 0xdc42318107023d 0x1d4c3ab86d30e46 0x5c45218559150a 0x29c45228005001e))) (q (q (w 0x70429a83e7144e 0x95c0af82590c6a 0x282007c04f04b6 0x194c34585e30a82) (w 0x229c3ae87210636 0x28631e87110e6a 0x70640f863b0269 0x49406c80a109aa)) (q (w 0x140c23086d7038e 0x95c0af84c7095a 0x11863d2884f04b6 0x29ce18d86531149) (w 0x229c2aa84051439 0x28542318a730e06 0x289c092863b103e 0x14d41f38a45038e)))) (q (q (q (w 0x3c42787a508c2 0x95c0af863d04b2 0x48a007c04f04b6 0x15540e38a85089e) (w 0xd6c1b083c50ab2 0x57c007800d0022 0x1a9c3f6400f809e 0x12b4439404f8d32)) (q (w 0x11862318a86889f 0x1fac50ec6a110ad 0xe4c2084a79809e 0x2a361f985548727) (w 0x1182551c63b103d 0x3c53c446181b6 0x2af621f86049553 0x212c560c5e70b46))) (q (q (w 0x1622565c8570f12 0x179c2d18acd8736 0x136454a81c0959f 0x1432568c0d9098e) (w 0x286a569c63f0a82 0xa1415f8a971542 0xb9c33a834d0632 0x11fa33ac63514de)) (q (w 0x2aec5684a1b88a2 0x4044fe8ad30cea 0x3c12c80bb01b2 0x48c092817d02e6) (w 0x19d6554815f038e 0x12b422785b714d1 0x36c53a444f958e 0x714230855d150a))))) (q (q (q (q (w 0x2b1c5388123023e 0x16dc264871088c3 0x2a142ae85571572 0x109c39f871f0e72) (w 0x27dc0d6471f958e 0x1d643778a8514d3 0x49405d86bd0d66 0x1c7c29a4a7583a2)) (q (w 0x10fc1de444f889e 0x2a5e2d1839b0e3f 0x4e2550c84d0f16 0x1d64367808505d6) (w 0x2a52568ca850e06 0x14fc2ab4ad589b2 0x168c1cd85c30b12 0x215c4258acb0bce))) (q (q (w 0x271a565c25515aa 0x101c56589c78c7e 0x148c5504ad589f2 0x2b2c568855d06d6) (w 0x271c4fe80c1158e 0x113c56a85350802 0x29d403681c50232 0x11845638a7104b6)) (q (w 0x113e0af825f04ae 0x15043a986ed0359 0x7442ae8559150a 0x2b1c22780751532) (w 0x3c12c867514e2 0x113e554825702be 0x27ea230c2eb0699 0x1a643d3467580ea)))) (q (q (q (w 0x1a6440746ed8f4a 0x3c376844f1016 0x14d42028688801f 0x16cc54d444f8a06) (w 0x27ee18d834c8ddb 0xd8a51fc285147d 0x137c0074a75808a 0x3d43a8400f84b2)) (q (w 0x21a423d839d04b3 0x40422884a30936 0x47c06c8a56950b 0x131c52bca8508a2) (w 0x287c0924a858c6a 0x205a50fc07114e2 0x54c4218a8509b2 0x21a2542c00f09be))) (q (q (w 0x45408687510946 0x2a6640b8a4708a2 0x2a6e06f80c508cd 0x27f4550c07113e5) (w 0x1d143fd879d1536 0x2a640af8a0b02be 0x29040af853309f2 0x7c00e87509483)) (q (w 0x2a145204a998032 0x87c524400f801e 0x29262f386969483 0x89c0e78a7114d1) (w 0x1c5c37b86f302ee 0x113a534c9ff0e2a 0x137439885cd1452 0x1bfc38e8753099a))))))) (q (q (q (q (q (q (w 0xc9431e89ff0d72 0xd3c1a882cd14d2 0x6b437a87249453 0x2b1c53889f714ba) (w 0x28a40bb8227039e 0x1d40ea4a2986a2 0x128c23b4a5d82fa 0x155431a845106d6)) (q (w 0x16cc2db884f1036 0x2aec553881e94d3 0x1144251888094e3 0x1a64410884d150b) (w 0x18fc4c84a7194e2 0x4dc4888a70954f 0x90c18e823f154e 0x1732538c351069e))) (q (q (w 0xf142aa82fb0db2 0x29c4514835b06c2 0x27fc26384df14d2 0x13641a8834f059a) (w 0x18d455146d9801e 0x11dc512849a94d3 0x1144251886908f6 0x29a451f8a258fba)) (q (w 0x1f741bd8a1a94e3 0x4540868ab50eb6 0x1f720e0ca690382 0x3dc3b04a1b945e) (w 0x4044a481c0945f 0x286c0e04a7194e2 0x29a45128115021a 0x26820e0c4df098e)))) (q (q (q (w 0x29a4538832b131e 0x3c26f84c70382 0x179c2c741c18db2 0x49451081d48db3) (w 0x70626c81c09437 0x702510c3190d19 0x2a4408f41c182a6 0x14cc27c813501b2)) (q (w 0x40427c849c944b 0x2a4608f853314e3 0x2a8e18c81a5017d 0x4ec38083eb079d) (w 0x2a54060831d09fa 0x29bc06c811f13fa 0x287c55181cf02e6 0x14cc14284f90806))) (q (q (w 0x207c1a78a5d0a6e 0xb9c17d82eb05fe 0x1fbc40d87dd06a2 0x28e2512ca250f2e) (w 0x3c5124a398fd2 0xbfc1a84a258382 0x18ec53487dd152b 0x2682512c00f144a)) (q (w 0x283c51249a1861e 0x37c35a8740944b 0x1c403b8a5b084e 0xb9c52c4aa394ca) (w 0xfa44784aa99436 0x1dc51548f187ca 0x119c092844900e2 0x14cc20188f101d2))))) (q (q (q (q (w 0x27fc3a28a650a6e 0x2aee0e0800f1457 0x154c3354a25944a 0x27c439a8465096a) (w 0x74c54d80530d6a 0x2954551812303aa 0x12d62018a650e8a 0x1b22512c1531449)) (q (w 0x29643888307096e 0x3c4ff8a950fb2 0x1dc213873f14aa 0x14dc2998403124a) (w 0x1b54083473f8382 0xd3c52f823f0df6 0x74c0298a5513fe 0x1b5609181250176))) (q (q (w 0x1f743ec863b1551 0x7540bb8a550daa 0x14dc49285330806 0x1b560e0800f0e7e) (w 0x1cfe55c83e51325 0x1bec2a086f10359 0x73c3768559047e 0x1d1a4c9c34f13fe)) (q (w 0xfac04284270d9e 0x4c1e2842687d7 0x12dc09386dd0e76 0x47c1f5813b0182) (w 0x264c0b98a6f01b2 0x1c403b873f05f6 0xd3c17382cd1436 0x100c52e89ff06a2)))) (q (q (q (w 0x4ee53485370a66 0x1274085811107ad 0x128c51c8869072a 0x1fac22884f509da) (w 0x14cc27c813b0fba 0x1b540e08a25001e 0xf16329868a8383 0x54c55d8a0f0381)) (q (w 0xfae31d8a568383 0x1a64421815f1529 0x1b3e0d282be896f 0x48c0e986210202) (w 0xd9236ac3191436 0x1a6442146dd803e 0x1f8c00784b68e77 0x8844a644b78382))) (q (q (w 0xafc03a81a5039e 0xc7414281130daa 0xc6416684b7108a 0x57c1a882e7069e) (w 0x20fc007828f0fc6 0x217a25bc1c10f3a 0x27e236ac3e507d2 0x18ec26f886505ce)) (q (w 0x1cc43ab85ca8e7f 0x19ac36a82270e8f 0x285426b853710ca 0x1cfc40b494d8c96) (w 0x20fc325844f129a 0x1a84422863d0ff6 0x25363b285e28e7f 0x1cfc42186351341)))))) (q (q (q (q (q (w 0x3c0e084b702a6 0x7060e589f2801f 0x27f20e5c4d70a65 0x49408f80711536) (w 0x205c3a284d901d2 0x166c3fd879d07d6 0x251424b43eb801e 0x280a25bc4510946)) (q (w 0x44c27c849f0886 0x131c25b88170a66 0x166441e839b07d6 0x3e0a9800f0b36) (w 0x137c1f5c6991059 0x95c12d873c896f 0x2a542cd853304be 0x1e6425b8699105a))) (q (q (w 0xbb44fd44b78fbe 0x95c12d86fe8e7b 0xbf418e88a68e7f 0x1cfc1a88945869e) (w 0x132c22787310e7a 0x264e31e864b09b6 0x166c29a8a271489 0x4924d0c25b04ae)) (q (w 0x29dc36b81c70142 0x140c12d82570b36 0x2864c989a1095a 0x2841a7831d1451) (w 0x1fcc3cc899309ba 0x117c2cd87df1052 0xc741a740a18c76 0x24942a689448daf)))) (q (q (q (w 0x1fcc3cc886514be 0x13f429b84031052 0x3c412859b0a66 0x17ac0dc858a928b) (w 0x168c53788e11327 0x1504092882701b2 0x15540b981c70a7e 0x29b454083e50aba)) (q (w 0x2514416813b04be 0x14cc29b840309fa 0x18ec25b882f0142 0x1f7c3f9882b08be) (w 0x28600788250b36 0x28ac299857b07d5 0x20942cd867f09b2 0x4ee00780a11026))) (q (q (w 0x23c412f840314fd 0x136451585330a6e 0x204c09d882f142a 0x1f7c41487f30142) (w 0x28600788250b36 0x1da209dc4b51025 0x20ac00f8019003a 0x30403b86c8896b)) (q (w 0x36435a8125023e 0x1e641428a89143e 0x4ec31d82e70fe6 0x24942e3873514ba) (w 0x219433584fd0a9a 0x113c26f85330a6e 0x20a43f987990c96 0x284350882f0c7a))))) (q (q (q (q (w 0x4ee00788250b36 0x28409d86a71059 0x178a007c153001e 0x286346868f0c86) (w 0x1a5a09dc7170649 0x24c44e844b78c46 0x21a431d828901ea 0x15ee0d281d08a9b)) (q (w 0x1d7418d86530141 0x1192050c711114e 0x181c34746c9888e 0x1714335468f8d22) (w 0x128c2288a828d23 0x2dc09f80b28e2f 0x168c1cd83c0827f 0x26861ec84f6928b))) (q (q (w 0x14ca4e8c5510cd5 0x137453f49f98806 0x17ac2c749fb899a 0x287e00e8a749437) (w 0x1cc2512c4df0a65 0x1cd2513c50309fa 0x163a514c50309fa 0x28ea515c5e9072e)) (q (w 0x127a51dc855003e 0x44c43c4a458c52 0x2966263853294af 0x1632536c4250a6d) (w 0x1b7253bc49f0c52 0xd9236ec395073a 0x11444344a8181ea 0x2a5617e83509507)))) (q (q (q (w 0xfde1fb8385077d 0x2a8e21f807f0781 0x2aa603d843f0781 0xee22a3c5bf0a8d) (w 0x11f201cc3c10072 0x27ac1524abb81ea 0xeac55d836493d7 0x2b1e5418451073a)) (q (w 0x295a565c45906cd 0xce44d24a57850a 0x2b56074898095a3 0x1fba56bc709069d) (w 0x2ac429a4ad994ca 0x2b6e02b838e9563 0x172c1b987230ead 0x17141b6885e95bb))) (q (q (w 0x27e64fc853690bf 0x15da53dca7b04c1 0x2ac456fc4050802 0x2b8612e83509563) (w 0xaaa571c1af056d 0x6d436c4ae59296 0x7e236cc5af0736 0x3b42354ae7831e)) (q (w 0x17742bc4ae986de 0x19bc324860d0d2e 0xbe43364aeb8c7e 0x2bbe0ac893a95db) (w 0x1222578c415074d 0xb9c4684af389f2 0x2bde2e1856695eb 0x1a412685870379))))))))) (q (q (q (q (q (q (q (q (w 0x273e1bd89ce95f3 0xef257dc6410919 0x1c741b94afd8842 0x114c23f4aff8d5e) (w 0x2c0e2a285649603 0x26e2582c64510b5 0x114424d49b9849e 0x2c26323885c960f)) (q (w 0xaf2585c0650379 0x54c49d4b0d834a 0x102e2058410961f 0x2ba208c45108ed) (w 0x4bc0a54b11807a 0x2c4e507895a825f 0x2c56253837908ed 0xd4258bc115160d))) (q (q (w 0x226a58cc2fd1482 0x12cc233489b8c96 0x3bc23444b3895a 0x18ba58dc35b06be) (w 0x192c30c4b1d8a8a 0x11dc021847a963f 0x2c8e0a9811e9643 0x54c29b4b2581d2)) (q (w 0x299626b8a64964f 0x54c594c0e7023d 0x2236074888c9657 0x2bba596c1590a65) (w 0x3c44584b2f8a02 0x2cce17b82949663 0x1622399c20b0e65 0x2cde2f88b35872e)))) (q (q (q (w 0x23b259cc59b0ab1 0xd3259dc35f06ba 0xbfc1a64b3d82b2 0x2cce0788b32967f) (w 0x2ce25a0c37908f9 0x2ce61b0835b02f6 0x1fea5a0c6371681 0x8c40ce4b439672)) (q (w 0x39c1828294968b 0x281650287ee968f 0x126a4eac63313a9 0x18125a4c499082a) (w 0x97c1a74b4b8bd6 0x125c0338498969b 0xe8e1d1849c969f 0x126a5a8c5cf0ac9))) (q (q (w 0xde42b14b5380ca 0x279e22889e696ab 0x114425186331469 0x2d5e263893c946b) (w 0xd325accb1b0fdd 0x2d7617f8b5b82a2 0x4925afc5151129 0x5541a84b6180ee)) (q (w 0x2d9622a8b4096c7 0x2c7a5b3c5170a79 0x163a5b4c36106be 0xbe41494b6b8736) (w 0x200c3c98a7a96db 0x494467853694f7 0xde41dc48cf82a6 0x2dbe1ca842d0b52))))) (q (q (q (q (w 0x11925b8c1730acd 0xde42084b7389ae 0x2dd622b84988823 0x158a5bbc6290ac5) (w 0x187c3148569168a 0x2de621d83c2968b 0xd325bdc2f70ce1 0xcf415f4b7d85ee)) (q (w 0x201419d877a96ff 0x186413d82be9703 0xd841af83190d06 0x2e1612085e49707) (w 0x11da5c3c1a50af9 0xaea5c4c4f10c66 0x9541a54b8b836a 0x131c33e4b8d8632))) (q (q (w 0xa1431c82a6971f 0x8be117819c9723 0xafc1cf828d06b1 0xb240ec880d0326) (w 0x15a42b182311702 0x1cca5c0c5450b3e 0xb4417c82f5046e 0xa2c30c8293042e)) (q (w 0x1e4c1af880504f6 0x1cce1e583611006 0xae415f81d90591 0x158c0b982310e66) (w 0x1cce147833f0ad2 0xafc2ee81a50b01 0xd74311862b0d2e 0xb245864b9386c2)))) (q (q (q (w 0x1ccc2c985ad0afa 0xcf45c087ff1726 0xd84476880f06f2 0x13e4080828f067e) (w 0xd741af848f0912 0x1fda399c6370fe6 0x1fbc3998b0d894e 0x95440447339636)) (q (w 0xd640c581f31703 0x17cc1cf83b3042e 0xa2c146856d0b1a 0x203c19e82bf0c56) (w 0x169c3fb815f11da 0x1fbc40281b5094e 0xd7c24781011636 0x2e4e59c87ad06ba))) (q (q (w 0x186408b82d70699 0x1bdc174827d052a 0x9040bf81ab0dde 0x16544e385770ab2) (w 0x1fec59c8b930ffe 0xd7c1ae848f0e66 0xd6c00688030f26 0x203a16bc7f306c2)) (q (w 0x13e4324868112a2 0xb3c54e46818bba 0x200c3c98a9f069a 0x2e0c19247338022) (w 0x1c540d5825b069e 0x7fc37e870d0de6 0x694008800d0e66 0x129c3f741ff8482)))))) (q (q (q (q (q (w 0x57c08b87f708d2 0x15f4340861903fe 0xd6c1af835d0aee 0x1fba0ffc10106c2) (w 0x203c2348501161a 0x6445c8887901b2 0x16543d687fb0586 0x122408081ff0b32)) (q (w 0xd6c1af835d091e 0xb5c3e182850fe6 0xc9607488b083ff 0x1fdc25386818fde) (w 0x1c363f9835b1676 0x1a063f9835b0d01 0x241c1ac812905c9 0x65c0cd829b042e))) (q (q (w 0x20142a2859f11aa 0x1de2399c33d050a 0xd4412a825f1582 0x5cc2e18a6f05ce) (w 0x1fec2cd85590aaa 0x28cc3fb815f0e66 0x1eb4340863b094e 0x2dfc16181b90376)) (q (w 0x1c34407833d0572 0xa141b0835b0202 0x7fc3ff82d70f86 0x1fcc1af835d091e) (w 0xb5e16182a483ff 0x2e420ffc4a303fd 0x2812340c2c30322 0x7fe1ad835f03fe)))) (q (q (q (w 0x6942ee88e716fd 0x2aba386c57d0aee 0x129c3f987f711da 0x1f641af835d0946) (w 0xd6c1af8a0503fe 0x1eb42a2800e83ff 0x129436c8acf0fee 0x18f440786410fe6)) (q (w 0x1cce0ff863f0ffe 0x2b3c3d685451685 0x1ffc39987c30db2 0x18f431f87f3101e) (w 0xeea0ffc1ff0c82 0x7c3aa46d980fe 0x1cce40e801d0032 0x127424c83a51595))) (q (q (w 0x64414382a28ef3 0x2276132889c91cf 0x28160d8826703ed 0xf3a519c445091d) (w 0x67254ec3f3095a 0x9040d54aaf808a 0x2032560c5770afa 0x10bc4e64acb8a8a)) (q (w 0x38c07986bc885f 0x2c3626b892a939b 0x2d0e22a80f50d7d 0x724b2c0c912c9) (w 0x7ba5c1c42b0866 0xa525c9c041006a 0x18dc20847f98ff2 0x2e56181866e8823))))) (q (q (q (q (w 0x223a2d0c5a11595 0x10041c8488f89de 0x1e34340879c9597 0x1d225cbc5990b2a) (w 0x2b8a5ccc2a50192 0x110c30c4b9b8656 0x1b41b58982973b 0x3c0e883870f36)) (q (w 0x168c3c6879f0afa 0x16a43ce85590b5e 0x5b430c84450f32 0x164c0b8816b02de) (w 0xe3a4c1c64b0c7a 0x15f42ef870f0896 0x168c393879f0af2 0x15642e283710e3a))) (q (q (w 0x16a430c879d1486 0x2c002816f02da 0x1e843c9817102d6 0x260c325863d0b26) (w 0x18ec07b89148e4f 0x1e8608a88aa8f27 0xe2438e87370bc9 0x17144e38aa706e2)) (q (w 0x1e74521879f0ab2 0x140b685a90b46 0x164c101817102d6 0x128c563898c800b) (w 0x22dc3a447378c76 0x1e6422884a30e6e 0x1cde3cb8727000a 0x12455c4a31505)))) (q (q (q (w 0x1e5c45587990e4e 0x56451240058e6e 0x2456241800e8e6f 0xeec34f879b0952) (w 0x18fc2be836b070e 0x10fc3ce879f0ab2 0x1b43b885a90b46 0x5b44ff81d104be)) (q (w 0x117c2c9817102d6 0x1600287270f4e 0x1600285af0f19 0x2e624c1c1b30e91) (w 0x5344a54a2593d6 0x1435087909297 0xaea002c7270f4e 0x1a643d247278226))) (q (q (w 0x2ac42134a83800a 0x168c3ab879f0e86 0x5c40af85350b9a 0x5b40e8807703fa) (w 0x1e920fec59302d6 0x2722563c7910d4e 0x7f456349c9898e 0x15642ab850107de)) (q (w 0x18f42d4879d001e 0x16bc3c68a830f4e 0x142c9817102d6 0x1435287a483fb) (w 0x246a002c1fd0f36 0x6240c882170a8e 0x1e920fec7a3053e 0x1e4415186351382))))))) (q (q (q (q (q (q (w 0xcd419382d90f4e 0x1e4214fc2c3050a 0x18d43d28b5d065a 0x54449643358632) (w 0x8ac3c881f91237 0x85c19a82a3124e 0x33c3cb81fd053e 0x36400287a301ea)) (q (w 0xaec0da82ab1376 0x27aa0fec2c3050a 0xa7c10b822b066a 0x63c01a879703f2) (w 0x6cc0fe87490f26 0x1e8c15d89bb0556 0x7f61618005050a 0xa7e0c7803503e9))) (q (q (w 0xa7c19ac10f0e91 0x3241618005056a 0x27060a8811e853f 0x7e44e082730f21) (w 0x1943a4818f006a 0x404064829f056e 0xb0c002828503fa 0xce415e41fd81b2)) (q (w 0x111458f429f835e 0x18ec31a87970f4a 0x11ea541c17102de 0x110c3cd8797094e) (w 0x186426384df09ca 0x23843d2864b10ca 0xb9c0b887a302de 0xaf40848334958f)))) (q (q (q (w 0x63c56381af0672 0xa1454182a5054e 0xcd632081fd0586 0x1e94563c0e912f5) (w 0x1d243c989790f2e 0x1e9c43c8109021e 0x7f41618285066a 0x1d240c781f0866b)) (q (w 0x26ec15b810d048e 0xb0c3d08005035e 0x44c3cc4b99850a 0x1e925d0c335173f) (w 0x7f44bc8ba396ba 0xb0c5d082ab0632 0x24c431a8ba2974b 0x116406b82dd042e))) (q (q (w 0xaac18c8ba50e92 0x1e643d08b991742 0xb0c14287a3066a 0x3444c140d783fa) (w 0xc9c17282ab056e 0x186c0c78189042e 0x1e8c49382a50542 0x1e440fe82c3050a)) (q (w 0x35c3c88b9b01ae 0x11fa068c2850586 0x1e5c43284c7139e 0x35e55a87a5132a) (w 0x18141de856113c1 0xe1c3b8843f0166 0x7442be825f00da 0x5c40b5816d13fe))))) (q (q (q (q (w 0x35c3c841fd8f1a 0xb9c068800503fa 0x13e424640d7972e 0xf0a16ec6410d2e) (w 0x2e7c4dd4335887e 0x260e0dc899c9263 0x144dc81fd0f21 0x24c432089ff04aa)) (q (w 0xa1415380d10f1a 0x192c5ce80d683fb 0x2ad43d286a10f4e 0x5bc15282a703fa) (w 0x95414289b9041a 0x3443c6817113fe 0x35e12589310c82 0x1e5c3d3844505b9))) (q (q (w 0x35c30d863b1506 0x40414289b90492 0x35e49886411376 0x1e7a0fec9b904a5) (w 0x1dc40fe81b901ae 0x27fc0e8825500ee 0x1e34142816b02da 0x260c3ce40d781a2)) (q (w 0x35c2cc859b0f3e 0x1e3400282851372 0x2af43b840d781a2 0x252c057877083fb) (w 0xec01a811f029e 0x92c12281b70e92 0x35c064810101b2 0x27043c840af9376)))) (q (q (q (w 0x40405782b70656 0x35c06c82851376 0x1b41c3806a815f 0x1c7c3b840d78afa) (w 0x492124c36b070e 0x47c080809701ae 0x6dc320817102da 0x3dc07a874902a2)) (q (w 0x2bc06c82c10f22 0x25e068878d0b32 0x15f412f806d0491 0x11144ff81d108d2) (w 0x5b42cc80970f2e 0x1e34002817102d6 0x364160879101a2 0x155a04bc0af0c82))) (q (q (w 0x260c302879d0b86 0x97c3b885eb087e 0x5c40b589ff04aa 0x1e742f5898281af) (w 0x9263cf80d70b36 0x3443c68005012e 0x25e05782c10f22 0x1e74129c39b1369)) (q (w 0x6e406b82dd8b36 0x1e44068878d000a 0x35e3cc80af0582 0x17941c7872b0ebd) (w 0x19fc2be85790812 0x80c0b8800b02da 0x3443c685990c7e 0x1ab42e783848017)))))) (q (q (q (q (q (w 0x128c252804307f6 0x10fc30283c1077a 0x1b41c385dd0ee2 0x15f42bc825504be) (w 0x5ac0b689ff03a2 0x166431f879102e2 0x1e3416080050016 0x35c3cf879901a2)) (q (w 0x1e7a04bc0af012e 0x80e06b800b8016 0x10fc1e084a50d59 0x97c03683870ee2) (w 0x5b44ff81d10afa 0x1e4431f817102d6 0x95412f81fc8c37 0x1400785cf13fe))) (q (q (w 0xb043c880d10f1a 0x7f4352879a83fb 0x25c5cb82030c36 0xb043cc80d70f3e) (w 0x14068878d015e 0x5c40b685790bba 0x35c3cf8b970c7e 0x192c3d340d7812e)) (q (w 0x12a4222869f0c32 0x173c1bc87a50f2e 0xf042e189f70f3a 0x1dc421f8605077a) (w 0x97c03683870bba 0x7442be857904aa 0x5ac0b7816d13fe 0x7f6320848302e2)))) (q (q (q (w 0x3443c68005172e 0xb043c880d7012e 0xb043c88249015e 0x3443c68005015e) (w 0x1e9c5678798812f 0x7a057c63d0c82 0x29d41bb84591202 0x35e2e785650ac6)) (q (w 0x13e4101c113093d 0x186434484430493 0x17a406b87a50c96 0x6ec2c487a70bba) (w 0x5bc16e839b159e 0x151405781710f46 0x16643cf859b0f3a 0x158c263890885bb))) (q (q (w 0x1e6c1bc8b150c37 0x110c22285010f2e 0x1e9c32586190d12 0x5c40b785dd0bce) (w 0x198400f49018a8a 0x65c2e88749042e 0xde446a85630336 0x192430c84450f2e)) (q (w 0x25c0b887a302de 0x162c0dd80af0c72 0x1e742a28589072e 0x16643cf80050b36) (w 0x1e9a498c0d10f1a 0x122432584f912a2 0x24c431784430c32 0x5bc4808589070e))))) (q (q (q (q (w 0x1e7c2a280af02e2 0x18e416e87990b32 0x3443c6859b0f3a 0x1192057c285000a) (w 0x196c2228931971e 0xdac1bc82170f2e 0x173c2b28563032e 0x1e6405787a511c2)) (q (w 0x25c14287a305ba 0x1e742a280050c72 0x1e342cc879f0b36 0x43c51240af81a2) (w 0xb0432082851506 0x1e9c04b87a3124e 0x221c24642dd8d42 0x198422188f4910f))) (q (q (w 0x85c54186190b0a 0x21c32583bd0032 0x2dc3d2803f0112 0x14043cd81650d4a) (w 0x4240878749110e 0x17742f385e90f4e 0x7f43cf843f0c0a 0x5bc08082dd0f22)) (q (w 0x25c00281710f46 0x1dc403689ff04aa 0x5ac0b681d100ee 0x1904068878d015e) (w 0xde42ac879c807f 0x1e5c25383c306d6 0x21e0b8816b088a 0x238434489c90a65)))) (q (q (q (w 0x1ab4280815f0c6a 0x190404b87a30f36 0x18142f387a70bba 0x74403b8771087e) (w 0x27fc12a816b02da 0x2bc3c881fd0f3e 0x161600280d10f1a 0x1a943a4cb1f0f49)) (q (w 0x179c3d38585010e 0x7f43cf843f0c0a 0x140b8816f0f22 0x1dc403689ff04aa) (w 0x5ac0b681d100ee 0x1904068878d015e 0x21c35487488b0b 0x19040b8816f087a))) (q (q (w 0x1a3418c82aa8e93 0x1e5e4e587a70582 0x1e9408d8a590cf9 0x183c3258a83091a) (w 0x1e6c28087970c92 0x249c4e587a70e92 0x143d1803f0b0a 0x1dc3b8806d012e)) (q (w 0x2bc0b5816d03a2 0xfe32080d10f1a 0x46c2b08afd0a69 0x23b42468a17070e) (w 0x1e5c3078a431506 0x1e9c3a4879b0a02 0x1e8c49382dd1396 0x1dc40368097000a)))))))) (q (q (q (q (q (q (q (w 0x5ac0b681d100ee 0x1904068878d015e 0x1e9216ec03f0b86 0x170c3258a430b9e) (w 0x109c3a187628b0b 0xf9c344844f0bc6 0x14040af85350a66 0x241c35647498c82)) (q (w 0x21e22180870c5e 0x192c27c83370f4d 0xe1c04386190912 0x85c3d289010b12) (w 0x18e42e985cf0a8a 0x7f43cf843f1486 0xfc2e182dd0f22 0x5c43d1816f0c82))) (q (q (w 0x1b404b8005050a 0x5b40e880770ee2 0x3443c680af02d6 0x21e2a28ace807f) (w 0x1e642c287a70016 0x2bc2e18a43007e 0x28fc08a8a248017 0x8c40fec217064e)) (q (w 0x249c1608285142e 0x290a16ec0970f46 0xbfc33645858c72 0x290c2e787a50f2f) (w 0x2c2c282dd0f22 0xfc3cc80af0b86 0x6ec06b86ac8017 0x2b3c2f489b5094a)))) (q (q (q (w 0x35e1cd8545128a 0x35c3cf863f0af1 0x5b421f86050bba 0x35e12a81710f46) (w 0x249c50b819703f9 0x1e8c31c80d70582 0x2bc04b8005050a 0x10f425283c2812f)) (q (w 0x3c2ac879b06d6 0x1e6400580970f3a 0x1b403b8771007e 0x5ac0b689ff03a2) (w 0x3443c6800502e2 0x65c49a4005815e 0x11442518b408017 0x25e2a28acc807f))) (q (q (w 0x2232057c18903e1 0x140434440d186d6 0x137c29b40d78c96 0x5c62cc857882db) (w 0x127a0d8c1b11435 0x54c0e541fd8202 0x153622a854c85bb 0xb1c31c830911cd)) (q (w 0x16160a781248613 0xa5a3b8c15d0a65 0xde423f478d81ce 0xa2c15b47918c6e) (w 0x5ac0b782968f33 0x25c20b5c0050f1e 0x1404596416f81b2 0x1e3c073816a8f37))))) (q (q (q (q (w 0x183c4764005800a 0xd420b5c44f0802 0x16544e3478f82be 0x150e1b085428f3b) (w 0x10423cfc4a516bd 0x129c40044118946 0x1e9616189788f47 0x2b4a3d3c595154d)) (q (w 0x18dc58a48018b2a 0x24062d28a0491cf 0x2a7249ac4a316dd 0x16940d8494b8b66) (w 0x1fd625387f48363 0x27da408c6571021 0x138442f49718b2a 0x1a461f3869090bf))) (q (q (w 0x28ca4bcc63d16d1 0x165c460499d8c82 0x26861e889a0936b 0x3fa443c645110d) (w 0x35a07ec0fd002e 0x138454740d78c8a 0x23c61f388f081ff 0x1b52492c3e71249)) (q (w 0x3244c546d589c2 0x26e60c48ab29317 0x272626484d5079d 0x27fe2a0817b0ab1) (w 0x281600280e5146d 0x27fa50dc01f143d 0x60414b4a1f8b2a 0x6a403881d0944b)))) (q (q (q (w 0x28de0028afe9467 0x1d5a521c5470c5d 0x40c2474a598e86 0x29ec3834a83889a) (w 0x28fa383c00504c2 0x210454c4a7b865a 0xd3418d873e951f 0x281415482e706a2)) (q (w 0x140a8812501b2 0x195e32b862e9533 0x1efa54ec1030919 0xe2446e4aa78b36) (w 0x1458484890206 0x1c443a5850a91bb 0x1d2e40788530a17 0x11ea540c0f71501))) (q (q (w 0x2a06540847f0752 0x1192569c457093d 0x1af451b83cf099e 0x244c2324afd800a) (w 0x86c0c34aff89c2 0x2c560ab85369613 0x173258fc4df0f11 0x184c2ac8555044a)) (q (w 0xcb416282bc965b 0x2da62508b8896bf 0xb5a5b7c0ef0f89 0x56c57042d7850a) (w 0x26261cd898895c3 0x1a2236cc37b0db1 0xe425c4c6510a0a 0x29cc4cd4b978e5e)))))) (q (q (q (q (q (w 0x171c29e84f90d12 0x219433684c7099e 0x2e66002864b0c7a 0x142828507114d) (w 0x182613e8608973b 0x2e7e30e862908fd 0xf9e29a83e70a65 0x266a487c005121d)) (q (w 0x143fe499b800a 0x237e00288de8ffb 0x1aba459c0051165 0x1400946af800a) (w 0x1ace00286b28027 0x1af24f8c00513e1 0x1435a46bd800a 0x1aee00286ba8d6b))) (q (q (w 0x1c0237fc0050dfd 0x1437d4701800a 0x1ae600286b88df7 0x82a37bc0050ded) (w 0x1452d420b800a 0x27f600289fc94b7 0x229a050c0050141 0x1454f48a7800a)) (q (w 0x1cfe002873e953f 0x2b2253ec00514f9 0x145434ac9800a 0x1c0e0028702950f) (w 0x27323fcc0050ff1 0x182c49b4005800a 0x25e2cf80968c17 0x85a49bc6bb0dfd)))) (q (q (q (w 0x189c32d82bb035e 0x8c41148604939b 0x1e435786c09743 0x1bec37881aa8d83) (w 0x6400e876c9747 0xf3a5d2c837003e 0x43424c4ba78d7a 0x5ec14b4ba988b2)) (q (w 0x18f431f884c9757 0x4ee105813a975b 0x24625d7c17f0525 0x13ec39a4bb18586) (w 0x19144614bb389fe 0x2ede11e85e2976b 0xaf445081af11f9 0x1394078895691fb))) (q (q (w 0x2eee19d86969773 0xdec23c80350775 0x2efe1618792977b 0x2f0631d80f708fd) (w 0x166c5e1c2730f75 0x2f1e26b8466978b 0x16ec31b859f16a9 0x9dc3c34b558b7e)) (q (w 0x2f2e35c871c9793 0x16f42c580690b11 0x33c38d4bcd8b7e 0x17044f582a50c5e) (w 0x1cac1c84bcf8b7e 0x16645e14bd18e6a 0x2f2603b8bc89787 0x16ec1bc86370ac5))))) (q (q (q (q (w 0x2a2c2354bd38b7e 0x2abc1bc881d09ae 0x21442b1856506d6 0x1a9c3008353174a) (w 0x16fc2dd82110d56 0xd4e1ea83df07b6 0xada545c5a90ac5 0xdac2354bd5834a)) (q (w 0x73c0b982910ace 0x215426b886517aa 0x1a843008355174a 0x1f4c40e88510d56) (w 0x188431c86370c62 0xf5412a8bc306a6 0xcb42dd83df07b6 0xada1a9c8410f76))) (q (q (w 0x1eea5e1c10f037a 0xa145ea4bd79792 0x7540e9817b0fa6 0x9545eb859717b3) (w 0x2f6e1a987bb065a 0x7540bd82c10fa5 0x1eec2cb825517ae 0xae21a9cbdb06a6)) (q (w 0x28fa585c2b71616 0x18ba5e1c2851786 0xa142df85c108a2 0x9cc1a94bd78c76) (w 0x2f6e073829886a7 0x2e5a058c08d0161 0xe1c49f4b978d7a 0x168c424493f857e)))) (q (q (q (w 0x5cc2b24bdd86a6 0x1f4c13d86211266 0x26740808a3f0572 0x20ac2dd8b55103a) (w 0x16f42c48387159a 0x2f245ec4b558b7e 0x1eec5aa8a8f178a 0x2f74196835504aa)) (q (w 0xf6c1ef83531092 0x16fc4f1435587aa 0x2f741aa89e38b7a 0x158a1a9c3531092) (w 0x8441aac565155e 0xb22547c5bf0b76 0x18ec40e4aaf86a6 0x2d5622184450c5e))) (q (q (w 0x13e428a882b0912 0x19bc0a684c70a7a 0x9542df85c106a2 0x18f432583530fd2) (w 0x16fc2e08b54978b 0xe1c17f8bc496ab 0x1a94428869f10aa 0xd4c13c87e90882)) (q (w 0xab455782130422 0x2abe2de85bf0b16 0x45c31d84671039 0xc64173834f179e) (w 0x14f41558bc5098e 0x122424784f90202 0xe1c12a828516aa 0x2d561a987e90c7a))))))) (q (q (q (q (q (q (w 0xa5440e862114a5 0x185c22184450572 0x13e424584890202 0x19bc18c84c70a7a) (w 0x2d543e982f90696 0x2abc1cd882b02ca 0x21443258255179a 0x215431e87e90d4a)) (q (w 0xd4c13c84410d3e 0x294e1c382130422 0x2abe2de85bf0b11 0x1d423480330399) (w 0x14141e786bd01da 0x122408181050a0e 0x2074222899d15fe 0x192c40285b1094e))) (q (q (w 0x20aa0e6c3870c7a 0x162c0d281cd0736 0x214442a8aaf14a6 0x16fc2de86a50d3e) (w 0x1d220e6c7bb04aa 0x23b43078861063a 0xe6c1c3882b0a02 0x20dc04d856f10aa)) (q (w 0x1fa41088279039a 0x25423a4c21306a6 0x25462de85c109f2 0x294e02180cb06c9) (w 0x21423a4c749155d 0xd4434c8aaf85fe 0x73441b874902b2 0x168c1a987e904aa)))) (q (q (q (w 0xd4c0ac87e8839b 0x210444985648e93 0x16fc2dd82150426 0x2d560ac834e9127) (w 0x2da25e2c151069d 0x168c4f14b6988a2 0xbd45d741cd839a 0x9d43c349e39746)) (q (w 0x26be4d7847e975f 0xbdc1a8815b175d 0x2ebe1a987e904aa 0x1fa25e4c18f0e35) (w 0xada5c6c353171a 0x2f661618bcd850a 0x2e365d787d3171a 0x224e42086391125))) (q (q (w 0xd4c3f48635155d 0x11c41df4aaf8fa6 0x7a44b7899908de 0x246415d8bcf0c5e) (w 0x1704161828505ae 0x2e3455782e70b7e 0x155a0f4cbaf0fa6 0x7d2238c221044e)) (q (w 0xb0c14287a11792 0xb0c14282bb021a 0x1e860f48baf0fa6 0x1e840f682850e4d) (w 0x7a65d787d303d2 0x7b62ca8bd31081 0xada393c1130579 0x44c24e47a18c42))))) (q (q (q (q (w 0x2634554836292df 0x2ea24ccc3b91546 0x187c5374aa38a2a 0x44c5cc849905ce) (w 0x17143e981650a2a 0x20742a0855513fe 0x201c021837b1082 0x11041b583ad14ea)) (q (w 0x1664109821104f2 0x73442487bb094a 0x1c6c40283530fd2 0x2a8c38d88f9073a) (w 0x21442528999073a 0x84413c84410d4a 0xd4c0f488370426 0xd2c18e8a9e91f3))) (q (q (w 0x186423280df0cd2 0x156422288b1044a 0x207450f85410aaa 0xdac1be837b1082) (w 0x5403f83a7077a 0x166432585b107b6 0x1fa40e688490c86 0x2666415825506a6)) (q (w 0x2a8e25383251039 0x159407784910fa5 0xf5440e83851162 0xe161b585bf0b76) (w 0x27fc3e984911531 0x5cc1c28bd31082 0x1b40e981d50352 0xf541b58aa30782)))) (q (q (q (w 0x166412a88050b62 0xd4c3f481cd1092 0x52418c8b5c870b 0xef41dc80a90a72) (w 0x1c6c084828d070a 0x20ac0b283db074e 0x26641a987e9039a 0x1ec04880b0870b)) (q (w 0x23e40b28999070a 0x20dc22086a510a2 0x84c108827907aa 0xe161a981e90f76) (w 0x23b43ce844d11bd 0x1aa248c8050b62 0x14e603d8091021e 0x1ad44c885e10df5))) (q (q (w 0xe3438d80b911be 0x5f424883870a72 0x21042a0855902ee 0x20142d88bd306f6) (w 0x190c109821104f2 0x1eec2cc850114e6 0xe140f481cd1092 0x12461b583530fd2)) (q (w 0xe142488b2f1039 0x238a248c3530fd2 0x1e6c319845512ca 0x2b403f84a90e36) (w 0xef429c83b90152 0x84413c843f0d5a 0xf6c33f85270426 0xe140f4852907be)))))) (q (q (q (w 0x20ac24883530fd2 0x2b618c812e8153 0x23b400d809110c2 0x2a41c383a700ce) (w 0x85441585270a02 0x84413c83df07b6 0x7340f4867f0426 0x2a61c2852906a6)) (q (w 0xafc15e82850591 0xd3c18c8113025f 0x7a412a80a902be 0x2a61c283530fd2) (w 0xc640f4c101057d 0x1a5c27c8736870b 0x1a6442885c1067a 0x215434f88370b7a))) (w 0x2a61a987e90152 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(5,9335097462319832539309),(7,1026920227353051177),(9,1805979735667294212),(12,1053962173398220933),(14,1053962173398220935),(15,1053962173398220947),(16,657604719426961424),(18,2213753418328215461893),(28,1044953874766020741),(31,125908511531156),(39,16979574848),(67,140203236565207),(75,130857387729111),(80,21103644601263457654040081686669410348),(84,129208186970278),(86,67103426606780060422750271),(87,70124486754715918436475046),(88,515044717905919157466534314116),(95,118210252128422),(104,13221240917),(107,572025879535558743),(126,14228553877),(127,563007134804648013),(151,864795593335423126),(154,1098999269787607188),(157,4649056922773817245740),(159,7674638251220450508936),(179,1134995625105686592),(181,38387748641262869798314016),(182,68725986951200),(183,990910679572062229),(184,4353927053985890770982),(193,10773132750418941878276),(194,10773348923201055662084),(195,10773348927599370608644),(213,1324083581899038726),(214,1324114368627269638),(216,127006881996969),(224,472924693406752800),(229,563003286044188704),(230,15772475569),(244,104465551376407),(246,1058473470075936871),(254,999917328870719511),(255,1777731),(257,122060220809414),(261,1806001728584532012),(279,810740302977540228),(292,118211594469471),(297,127008962699430),(300,68916630846242718391238756),(321,1819486138784964626),(335,101166815191190),(336,846777897163456660),(341,104465954152598),(363,1098981675319500948),(366,68725987065941),(368,1099002567986733211),(369,12950091770787864870978),(388,1031430430090764457),(393,138551351550132),(395,8302025743849005645984),(400,174830805057599),(401,36876591384756232254799909),(402,5839167556),(404,128655814025388),(408,4353927054535982620742),(410,1044953873960280200),(411,140203706269883),(413,140203437580460),(425,15772164273),(426,604186074354943536044875022504),(428,80273342496835),(433,108311694327940),(434,109411205955716),(435,116008275722372),(436,124804368744580),(440,1459212463857246212),(441,1459221259950268420),(450,97867675459607),(455,1468220762757849094),(456,1468229558850871302),(457,6612337908430164117279736797970438),(465,8191327264457945694343),(467,1035945575865442438),(482,572022031244574779),(486,1004420927289540672),(487,15053020595190753755202),(489,112709740839044),(491,113809252466820),(494,120406322233476),(496,12953395335),(499,53332622811168),(501,140202094854230),(507,70126110225840184721735812),(517,38387453479846891496267846),(519,118210855846020),(520,125908847091925),(535,1071978770998018193),(551,4686022498754461556768),(558,981902380739747986),(560,35738289135648),(568,468429893160902701),(572,990910679573102740),(576,50583374045204),(581,51682885550102),(601,52232909922324),(602,981902380337037398),(603,1148548762098712766),(645,311992929976338370547801489474),(646,4353900032388126400519),(673,222108194734179),(675,15436906723),(678,7969952807730374049939),(691,1062977070777794724),(694,1071984270166614182),(701,752158315127275528),(706,1342316552),(720,127008962560169),(741,1639370194458083372),(742,1639378441399271468),(753,1648378493358686254),(754,1648386740299874350),(762,1144045712428351662),(772,46733271195701),(773,69825297104947),(781,604184865318429943426855182458),(810,15053110685878018850874),(811,9408979022453182972082),(826,2751725573),(832,125906229469332),(839,69826371108926),(840,563017030409265229),(855,1751936540138848260),(856,53332018872340),(857,1769950938648330244),(858,1787965337157812228),(859,414377898519330836),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,7748447747163028619411),(864,19948751844240868136501252),(866,3350793),(868,50583642480708),(870,3318029),(871,104465551245351),(872,3318031),(873,3186967),(874,68725181653069),(875,571992890025566240),(876,7969952820925654245509),(878,8634058129426028748932),(879,3318043),(881,3219749),(882,3252517),(883,3285285),(885,3350821),(886,58830852235300),(888,3252519),(889,3285287),(890,3350823),(891,1769972931565568044),(892,1787960941393371154),(893,1783483730447679532),(894,1801471740275482642),(895,1819512527466643500),(896,1842030525603495980),(897,37480722140567033904218156),(899,1176501089039917271056484411686916),(900,4353900032388327940143),(901,3350833),(902,5172564151738129653347540500496454),(903,14352044320389790793794),(904,14499618272979467206722),(905,69826908086366),(907,127008492937429),(908,3350847),(911,1044943978355630216),(912,3252549),(913,3318085),(915,118210252177574),(917,3252551),(918,3318087),(920,14942340130748496445506),(921,981901280825409620),(922,14610298737421724516418),(923,68725987065921),(924,3219821),(925,140203034378340),(926,572025876515348512),(927,14905446628855839596585),(929,3318097),(930,46731995906053),(931,269902968788186869195566759980),(932,129204495327265),(933,76771438557433324471173196),(934,80273342496875),(935,756685010740740136),(936,1026900988382969956),(938,954843394345042004),(941,864771401797632064),(944,1134987379439861884),(947,1143994578694602878),(948,963850593599782998),(949,1035908187637710950),(950,1008886589873487968),(951,810728206269186100),(952,53332622934033),(956,8523395679932774531204),(957,8634116662475946819734),(966,3557179428),(967,53330676514864),(968,1031445275242807444),(969,7859141737249454235781),(970,96113661366432238636785710),(971,68727664902209),(972,104466155503782),(973,572010485164728385),(974,56631627399206),(975,15101255815),(976,134702926594214),(977,125909182619784),(978,1139510222869659781),(979,60480052568102),(983,54429382639636),(994,3984965149811403989012),(1005,3984965149812410720297),(1016,3837377668281373466665),(1018,1139534415078260870),(1020,2150098844208105591415719610859524),(1022,2150098844208105591415721020260358),(1024,56631627014151),(1027,1031448024222597253),(1028,35737685065760),(1030,1044962122311188649),(1032,9408969986663807099028),(1068,46732801212438),(1069,572025880072405054),(1070,531476438915391510),(1071,68726255427661),(1072,69825297276990),(1073,51682885394454),(1074,69827377725500),(1075,123709488226454),(1076,972894631594729605),(1077,5570568245),(1078,14631198875),(1079,1067452076055625780),(1080,1067469668241670228),(1081,311992929939422362203222278210),(1082,7932847631706153353351),(1083,140200081932438),(1084,140200082030742),(1085,9335151507164830122180),(1086,9335151507164830122197),(1087,7084378484502506225728),(1088,1040450275608510614),(1089,572025880072536158),(1090,1013428677844287638),(1091,572017632124526614),(1092,101167016362047),(1093,572010484829126688),(1094,6510256196),(1095,9003024536647971258573),(1096,572025880072536126),(1097,1058473467928977508),(1098,122060287959175),(1099,9334908288592877338778),(1100,1026943867390058592),(1101,69827377872958),(1102,1053948428160475305),(1103,990910679573176468),(1104,9408893421071692562582),(1105,139104663273524),(1106,69827176415294),(1107,262470492037476332793191841836),(1108,140203773083820),(1109,118211795656837),(1110,9002970478057333629075),(1111,1013428676703101064),(1112,47834460618772),(1113,17282012711237326575327518455906025508),(1114,1053947328648847525),(1115,118761685926023),(1116,1071984270166769833),(1117,855785096015585430),(1118,8449437547608159715461),(1119,106115221569686),(1120,468430992873914404),(1121,572022030372397118),(1122,7785354754355667026052),(1123,9335052421375286984858),(1124,382843355748802580),(1125,1144045712428294318),(1126,869295894495019144),(1127,8560262135479393812500),(1128,121504424476732),(1129,9371954918370892693659),(1130,1044961022799683748),(1131,13540387581146570522690),(1132,21103746043025664075431042373938323519),(1133,743151116342337574),(1134,1315888263552598458348155313837068493636288516),(1135,2150190453584585897409895756611588),(1136,1139539361270243502),(1138,8191336257911761584270),(1139,1031448024491663570),(1140,68727664771137),(1141,262473514794756239832709087236),(1142,572010484829143110),(1143,76473561146694288360972484),(1144,468429892288651341),(1145,9003065051450283573396),(1146,1126034062429536443),(1147,604186074354943536038968729682),(1149,3837377660034230853670),(1150,77077654932444201771933846),(1151,69827377856604),(1152,1040432680737775752),(1153,50583239802933),(1154,53332018872373),(1155,140204578291884),(1156,130300517498972),(1157,22542136033297),(1158,563000535318700052),(1159,2576168112700570624422407651729452),(1160,10133700628),(1161,563017029805252677),(1162,1026938924687958057),(1163,81919790981188),(1164,1098981675520925860),(1165,9194446868),(1166,4949487369053198098335022022189206),(1167,8634116660276118233255),(1168,67623992074260),(1169,563009333223923732),(1170,563007134804615245),(1171,1053948428361834670),(1172,68725651431484),(1173,563000536661000252),(1174,9194176532),(1175,382843355278901268),(1176,626473226745202394264494555204),(1177,46732801359908),(1178,125908511531215),(1179,262463237744553761983627837444),(1180,436895898602676292),(1181,53332622876704),(1182,6510329948),(1183,7342659923133277651031),(1184,1148555359906652350),(1185,140203706245310),(1186,1040450275608494216),(1187,1126004373065261210),(1188,9999482902),(1189,15053034108739421585474),(1190,1837529677708247086),(1191,8560320698775009263749),(1192,17114685535),(1193,29139205685253),(1194,68725651243059),(1195,563000534983155732),(1196,104465953898547),(1197,9371909852130196578344),(1198,1126034062429560979),(1199,1040437078246555688),(1200,53332153114644),(1201,53332153114677),(1203,999917878962200726),(1204,680108420758126662),(1205,292766963879641105),(1206,623995531359238163929329189012),(1207,122060287959238),(1208,59380540940324),(1209,9002984003701568995476),(1210,4362567728),(1211,8389140528),(1212,69827377520690),(1213,68725315903508),(1214,68725315903541),(1215,7674638264415596716168),(1216,68725181661204),(1217,1071984270167023791),(1218,8302007728900404797638),(1219,9003024536098215329940),(1220,1040455223679320279),(1221,972895730300788883),(1222,118761685827731),(1223,869298644079460476),(1224,4353927054535982620710),(1225,127558852821167),(1226,69827377668156),(1227,7084378484500895105047),(1229,314470321470415540720478142508),(1230,47834460635158),(1231,1040455769877504071),(1232,138553499295951),(1233,972894630654935133),(1234,1040435979876712623),(1235,8818075149170713051206),(1236,69827377741886),(1237,1148524020201046182),(1238,1013431976379195542),(1239,4949452701291341344343972727504932),(1240,846777897163235461),(1241,51682885672982),(1242,463926291520102436),(1243,1040432680938946695),(1244,1139516820744937641),(1245,101167217893526),(1246,76473819410093777517641878),(1247,896281203341713490),(1248,4362256404),(1249,101167016493119),(1250,9408893421071893889174),(1251,468430992873930790),(1252,123314344747336099095494722),(1253,140200686035094),(1254,76473819410093776913637526),(1255,959375034069352613),(1256,4612235515313066311749),(1257,1040455223477338247),(1258,9335065929974743187604),(1259,1099005867797004493),(1260,68725181661237),(1261,1071984270167023814),(1262,106115221471382),(1263,1135033556780195901),(1264,125355601207437),(1265,17614319628469840621752187167046950918),(1266,454896551270432809),(1267,1098996520874180756),(1268,7969961829224419688456),(1269,9002857885867424759941),(1270,1747442840008957956),(1271,4612172464368527310884),(1272,262468981064678267941168398340),(1273,5704515592),(1274,743151119899574340),(1275,486445941273698340),(1276,53332488609824),(1277,32040113307017273584140304),(1278,3173137230899041058820),(1280,7933045805483725848723),(1281,6174711890),(1282,222655533981702),(1283,5704925251),(1284,53332018855968),(1285,5704515606),(1286,46731391844371),(1287,14429986997),(1288,36876591420795475506798642),(1289,69825498669088),(1290,572010485097603104),(1291,1098984424568430756),(1292,495453140528414790),(1293,8634058124478226407589),(1294,138551418142844),(1295,463926291520200745),(1296,860257356004376670),(1297,436900847009046560),(1298,454892702778163205),(1299,122408425186410819356295234),(1300,119688342092277903713206338),(1301,127558852665510),(1302,35737349496864),(1303,76170185763930494244798588),(1304,122060287959250),(1305,468430988847120391),(1306,139102651064525),(1307,30225949706249592599789572),(1308,981897982156210240),(1309,1144034165945630846),(1310,869298094323663008),(1311,106115624247446),(1312,68725651152941),(1313,9224471041622993944754),(1314,1022439175633813654),(1315,122060220833942),(1316,1148555359436914878),(1317,17114521813),(1318,9371914346387263750270),(1319,563003285440167968),(1320,16912310332),(1321,896324638145159302),(1322,8389484636),(1323,140202162454709),(1324,2990417),(1325,262473817100029646078455365636),(1326,468429889805295621),(1327,68725651284027),(1328,8389361723),(1329,572024230804594735),(1330,68725986992195),(1331,572022030170726447),(1332,134702322122836),(1333,9999482888),(1334,436899746557460497),(1335,1098981675319459988),(1336,972895730300346391),(1337,69825297129531),(1338,108312969494662),(1339,70126220933327874010955926),(1340,8456732736),(1341,12953493654),(1342,32038895664264827462058000),(1343,32039854998555396720312336),(1344,73752592523266994566766726),(1345,64877025083411),(1346,127008023158934),(1347,3099395315889445421062),(1348,1098984424568430740),(1349,1099008066820260036),(1350,3837377684776262672452),(1351,9003069581441411481768),(1352,65289927250907729248911380),(1353,139102449025108),(1354,562985690770808864),(1355,1040449724577095816),(1357,50583239319571),(1358,531476438915366931),(1359,32038858743756181790359570),(1360,46731995906055),(1362,1135025313731870844),(1363,1144006672785416293),(1365,35667149065323536305479750),(1366,1148547662855405744),(1368,35667149065323536439697440),(1369,139101174407332),(1370,139101174407316),(1371,3837377684772772552709),(1372,1459212464192790532),(1373,73752444949314404689027219),(1374,1071986469256954001),(1375,486445941273698372),(1376,727944410248868925175312482310),(1377,7121258454154461823100),(1378,8322048064),(1379,8389320789),(1380,262470492037476332790708486148),(1381,1468229559052197894),(1382,1071984270166999255),(1383,140203236540631),(1384,127005942497455),(1385,999919528229519510),(1386,8389304402),(1387,292185285143143903719556767776),(1388,14227832899),(1389,1468220762757849127),(1390,4021840609817492029444),(1391,4353900032388126875727),(1392,35738154803217),(1393,855785096216961193),(1394,855785096418074656),(1395,70124486754715918167769221),(1396,55531511914501),(1397,5172564151737207253092909745405990),(1398,563017030878896181),(1399,53332622876737),(1400,1035950524204638342),(1401,1004367593928802374),(1402,121508719468666),(1403,1044961020786016365),(1404,131404995559591),(1405,51682885648406),(1406,170158797759864816824706172686144343425028),(1407,563017029335531597),(1408,9003002020299101733012),(1409,9003074085041173471396),(1410,572025878461734974),(1411,972895731307823254),(1412,10773348927599706152964),(1413,8486358059002610696360),(1414,563003285440069692),(1415,6510329941),(1416,53198824209243672341971077),(1417,76773910803985302521897000),(1418,53332488618001),(1419,972895731307823239),(1420,563000535318634528),(1421,5704802357),(1422,9224471042172816867506),(1423,1134986277444886544),(1424,9003002018649834406021),(1425,6509740052),(1426,6510256150),(1427,6510313552),(1428,3557031958),(1429,6509994006),(1430,110016824845891427021455428),(1431,572010484829167681),(1432,47834460618805),(1433,46733606690866),(1434,1071984270166999247),(1435,1148545463832297679),(1436,55529833930793),(1437,69825498636355),(1438,53330676531260),(1439,68723839320096),(1440,1031443076219551892),(1441,959366236768223379),(1442,70126147096801536703266948),(1443,8389042226),(1444,972895731106570390),(1445,8707908164912011411631),(1446,292768063391268881),(1447,999917878962176135),(1448,9335151507164830122148),(1449,7969961829224420794503),(1450,53330676531248),(1451,14831853662),(1452,14227628085),(1453,4362584124),(1454,8389140542),(1455,106114214838422),(1456,22542136016913),(1457,35738154827793),(1458,1031443076219043987),(1459,8302025743848535875744),(1460,1139534415213011140),(1461,1071984270166909094),(1462,562985691106394148),(1463,3984965149813551570985),(1464,1062977070777794597),(1465,563003285440184388),(1466,999919528296767638),(1467,9003074085041039106244),(1468,1044958823105200264),(1469,563009333223759925),(1470,35738289086496),(1471,140199679279254),(1472,97311141568544),(1473,1053966022494265479),(1474,1648386740299874343),(1475,6161744002556537618502),(1476,572022031244812375),(1477,1040432680939102358),(1479,9335178535360133562461),(1480,1031425481885646996),(1481,6789194545579406041221),(1482,563017029805056045),(1483,30830486412040401280090116),(1485,869295895099072681),(1486,2576128491667288936085707345477676),(1487,1022438075987951764),(1488,1071984268623061157),(1489,32038674249289998237229062),(1490,1008926177124515936),(1491,262470492037476332790507159556),(1492,122060287959187),(1493,454892702778335252),(1494,17047535735),(1496,1098981675319500964),(1497,119687567288493311217205314),(1498,572010485097619518),(1499,1648378493358686257),(1500,68725181481013),(1501,9408965508356302946476),(1502,8117540287063663362181),(1503,959366238378991749),(1504,8117526774614708363397),(1505,69520355926838725850808488),(1506,4362584112),(1507,563003285440184340),(1509,1463728156904374316),(1510,104465954152614),(1512,262474119257666047147430658054),(1513,129208187396309),(1514,104465954127911),(1515,129207046414517),(1516,104465752727718),(1517,4026966052)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753601,get4 s2753601 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753601 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f4c56f85411081 0xf9c40e84cb14fe 0x57c0e585350a66 0x212431f88050b62) (w 0x12461a987e9039a 0x1bea29cc2e70f1d 0x133c33545c18dca 0xb9c4ba471b8c9a)) (q (w 0x1c9e18c872691c7 0x6f2054c6010151 0x2c5a0f0c05d03c2 0x2d4a47cc1bd00d2) (w 0x75c2b2496580d2 0x2a42df85bb03c6 0x23e24ffc6371333 0x5940584a998946))) (q (q (w 0x78430083c08163 0x1a41088279087e 0xd4c0548213037a 0x2b41a74aa3839a) (w 0x129c41b852702be 0xf6c10a867f1546 0xd4c3f4825507be 0x6f403080650036)) (q (w 0x73410980a91532 0x18042488850815b 0x1a7c41b89510d32 0x1eec2cc80ad10aa) (w 0xd4c13c809b1092 0x2b610981cd0422 0x129c3ce8387115d 0x2a410981e1034a)))) (q (q (q (w 0x27fc42081cd1092 0x1c043b24215815a 0x18ec5d843df8bca 0xd4417382f70fa6) (w 0x1fa40eb825502be 0x20dc05480ad06a6 0x75c2b340ad842a 0x3bc46441e383c6)) (q (w 0xd4c5c087e8842b 0x1f4c57282a08923 0xd3c24882e70632 0x75c0ef825506a2) (w 0x2a413a878702b6 0x2c20ebc3530fd2 0xd4c13c81e10882 0x5410883d500c2))) (q (q (w 0x2a410981d7037a 0x23aa030c837039a 0x193451b857d0716 0xc407183ef0c1a) (w 0x255c586866f0ce2 0x69440285b105f2 0x734424863f0152 0x135c1a987e90a92)) (q (w 0x2c603080ad103a 0x18e43dd88db0ac9 0x9542df85bb1126 0x7862a480a9034a) (w 0x21443188999151d 0x16a40f087d30162 0x214417c8b0c8163 0x78c3e9863106d6))))) (q (q (q (q (w 0x16643dd88931332 0x16ec2a485a90162 0x20740e688490152 0xd4c3f48061015a) (w 0x179434385328163 0xb3438087651392 0x1d241a8834f0486 0x75c3dd81cf02ee)) (q (w 0x207412a88050b62 0x18fc4c88409015a 0x1fa403085950f3a 0x2124058884106a6) (w 0x18605481a5039a 0x266a054c64b0cd9 0x54c0b640ad8996 0x1e1c0ae816c8163))) (q (q (w 0x14ba0e6c421087e 0x16c451487350996 0x73430241d7900a 0x7362dd85bd00c2) (w 0x20da0f0c2c11785 0x1a9c42886ab039a 0x9f414941cd8fd2 0x140c2ef868884f3)) (q (w 0xa5c075837086a7 0x298c53e438b9266 0x1d44a98a5d02ba 0xe2c13e827f0d6a) (w 0x18f440285b10e42 0x5ec3f486a110aa 0x109c26587708717 0x1d040eb8a290e6a)))) (q (q (q (w 0x28cc2e285c70716 0x16c40bd8a1f12e2 0x18f43258353100a 0x75e3f486a110aa) (w 0x14044d4831903c1 0x21240eb87d3001e 0x16bc2d188410f76 0x21440e685930b52)) (q (w 0x215435586a7106e 0x73610987e90d42 0x14f20ebc9510e6d 0x1b220f0c5150942) (w 0x1ae43a9438b899e 0x5dc12d81d48923 0x20042438ac08a4f 0x5b2300c5410c7e))) (q (q (w 0x108421d883702be 0x16ec2de85af0c0a 0x75c356416d80c2 0x75e331833f0a52) (w 0x1aec46f873f03a5 0x2ec55b88050b62 0x48c09285271002 0x1c9c1a646c98a82)) (q (w 0x1f4c16482f90e4f 0xcfc10988f917ae 0x5ec07782988e93 0x6f415f477185f2) (w 0x84c18c879f0226 0x1dc43e9828516ba 0x1eec2528749103a 0x129c36c808c8e93)))))) (q (q (q (q (q (w 0x119a046c3d50422 0x218c46e8119099e 0x84622288050b62 0x1cc414181031419) (w 0x186410885050a0e 0x207442f84450ee2 0x2d404883a7011a 0x1d244158165016e)) (q (w 0x1d403880770f0e 0xf6c39e86c900da 0x1eec03088050b62 0x18f442485410c96) (w 0x40c06f8120811b 0x5f41b785588423 0x6a41c6879c87ab 0x1b6628383ce87b7))) (q (q (w 0x210441b81510119 0x21542c985a90b46 0x20dc21d869f0c0a 0x16ec2de816d03ae) (w 0x27ea046c1cd00c2 0x29cc29a86c900ee 0x20142d885010f36 0x16a442085411562)) (q (w 0x18430285a31092 0x57c31e85bb0b7a 0x47c06186b482db 0x285407789330e6a) (w 0x75e40285b10e8a 0x207454c82f70e4d 0x25c451983ef03ae 0x1f4c164817b143e)))) (q (q (q (w 0x2ac40b6882b001e 0x168c42088490a82 0x84c2de86050b52 0x1eec19f80610b76) (w 0x57c34c88550c7a 0x21443528837039a 0xfd4564416d811a 0x74c0928051005a)) (q (w 0x97c03b80a3014a 0x14d43c384ad0a06 0x5b4210843f0a6e 0x21543dd88050b62) (w 0x20dc0e6815f0d32 0xb604688510d4a 0x1084566888b1055 0x164c2cc86051092))) (q (q (w 0x16fc2dd85bd005a 0x1a6442a87bb00c2 0x1a9441b81cd02be 0x1182016c08d10a2) (w 0x200444940518636 0x3bc07687d31592 0x4d2051c8050b62 0x135405140a58c66)) (q (w 0x49406c80a5103a 0x212426388510246 0x28e2de85bf159a 0xdcc52384691039) (w 0x3140808ac10a82 0x1cac35a811f071e 0x28a456486f10e42 0x12b431e88050b62))))) (q (q (q (q (w 0x1404415850309f2 0x2f4c55f8840818b 0x13541f683f3103a 0x28c039806f018a) (w 0x14044158acd1092 0x14d43c384ad0a06 0x1814210843f0a6e 0x16fc2dd85bd0b5e)) (q (w 0x1a6442a81bf00c2 0x2144352883702be 0x144758468818b 0x1f4c26a89c913e2) (w 0x16540f68893103a 0x1e1c039806f1092 0x16c421f80a3159a 0x164c30288050b7e))) (q (q (w 0x20ac2dd85bd00c2 0x14d425685030a02 0x164c30284210a6e 0x215441b815f018a) (w 0x16ec2de86990d4a 0x234016885100c2 0xc6c1e2402d839a 0x236252831680c3)) (q (w 0x14f2051ca9b13f9 0x1c5418f40c5894a 0x1d435d41358dee 0x113435a416d824a) (w 0x26cc08b8480839b 0x40c08286bc83af 0x193c178866c83db 0xc5e16182aa8427)))) (q (q (q (w 0xfd626b81d70395 0x1e2230c4df1279 0x137429b45b1829e 0x16f657080788b77) (w 0x1bfa2dfc1131359 0x2bfa364c31d0636 0x4c41a64727888a 0x1d2620483ce8263)) (q (w 0x15e23b8c15907cd 0x56429b47878c1a 0x1f4e26d8a6c8f77 0x1fa611f82430af1) (w 0xeea402c1571275 0xb9c59e481d8842 0x20de0b08b4c9057 0x210659986171209))) (q (q (w 0x1592031c0630289 0x41409048498c62 0x25ec3de485180e2 0x222e0a8874490ab) (w 0xd44449c2fb0d91 0x236e01981d4915f 0x8fc16682210dfd 0xd440e981d50d76)) (q (w 0x45c08c8105069e 0x1af41c6848e91f3 0xb3c1a5495183da 0x11924ccc28305a6) (w 0x18624d6c36d151a 0x16e410486fd8dfa 0x1e7420485e493f7 0x2836258861893ff))))))) (q (q (q (q (q (q (w 0x16d437681c31321 0x23741c48aaa94db 0x4c4fd83cf151b 0x134408f810303da) (w 0x19042a083db02a2 0x119c1f6835b051e 0x2a3e222846906de 0x141c24484091105)) (q (w 0x2a8e0ad80789533 0x1ad44fd8a8d0e69 0x212a009c4450026 0x20cc22289810d4a) (w 0x2441d34a8d951e 0x2a3e1de80b50832 0xefc1de843b0951 0x213c36488569553))) (q (q (w 0xd4417d86a50d3e 0xcd43c04aab869e 0x49403b8aab0952 0x40c08281510d76) (w 0x117c5548387091e 0xd6c1b586410906 0xcd62d1844508d2 0xcd2555c1510249)) (q (w 0x199c1a543359236 0x26640d68619047e 0x153c35986bb0dde 0x4840e981d5020a) (w 0xdbc1ad84450422 0x1bfc11f81ce8423 0xbf430c85b70a9e 0xd444cc82cd0cce)))) (q (q (q (w 0x40c08d86bb069e 0x1c45548387091e 0x168c19a821100da 0x119c320848308be) (w 0x11a41b7835b06d6 0x46e147856f088a 0x120c1c3891b1551 0xd3416a81388423)) (q (w 0x21437686ff05d6 0x1abc09286c7038e 0x40c08281510d76 0x190422f8211091e) (w 0x119c1f6835b06d6 0x97c222846906de 0x46c2d1825704b6 0x2b2c244411b951a))) (q (q (w 0x46e4b0811a866b 0x47c08181050025 0xd6c320815109a2 0x1114233846907da) (w 0x141c3df46678a82 0x7b425983cf0d32 0x1ef4108848f0912 0xfb41ad836b08be)) (q (w 0x1ee4222846708d2 0x1efa363c7b70b46 0x25ec36347b78d3e 0xdbc14786670c82) (w 0x46e08d844508d2 0x46a363c5b713f5 0x171c336411b81d2 0x266634687ec9237))))) (q (q (q (q (w 0x11144fdc4d108cd 0x1a6c3f64a8d81d2 0x2abe53d8aa98fc2 0x29ec55bc6a50fc1) (w 0x119c080811b09b2 0x1faa566c4451366 0x2b34572c97b14f6 0x2b364d981010236)) (q (w 0x7440ea82390359 0x2b360748acc95ff 0x2ad4559804101f5 0x2d3622f8ab7162f) (w 0x20e25a9c97b0fd5 0x2d4c4c08b818d56 0x40c08f852d169a 0x119c25980130172))) (q (q (w 0x2b3408d828f0c82 0x15044d683d507b6 0x2722009c0e9088a 0x14b427f811f03da) (w 0x4824d6c44508ce 0x2d360f686bd00e2 0xe425a9c5071551 0x2d34394848f0012)) (q (w 0x2e361e7871103da 0x19043f389ad16a6 0x119c23483ed0966 0x5cc5594b53888a) (w 0x4045574b998dda 0x26b42038507091e 0x19045a98b99171a 0xdbc23383ed0966)))) (q (q (q (w 0x2b92557c44508d2 0x1904203848f0202 0x25ec4274ae5888a 0x2d4c5728b8c96a7) (w 0x12cc1f6836f155e 0x1114320846708d2 0x2b9602b81d0955f 0x2b3400980e9155d)) (q (w 0x4e2228a070236 0x2152503c10114f5 0xdbc4d687b50d52 0x1ee43d6844508d2) (w 0x2b3408d80130f56 0x19045c4401381d2 0x2abe0818a368237 0x1224566c35d020a))) (q (q (w 0x6942c64b5387da 0xac01981d10b3e 0xe1c3f2854516a6 0x2e263f184450912) (w 0x2e6633e86490d11 0x111423384d9156d 0x2adc44187ea956f 0x6942ba8b7f0fda)) (q (w 0x28dc015803303a2 0x40c08082851712 0x12241ae89b3020a 0x119c23483ed0c82) (w 0x96c37d4ab7888a 0x2bfc0ea82390de2 0x2d4c015803303a2 0x414320871314e6)))))) (q (q (q (q (q (w 0x11144458b529713 0x2ebe1428b7e9117 0x193c3364bc390ae 0x11a44458ab69793) (w 0x26cc222864108ce 0x74c0fd81ac9117 0x7ee57f8b09030e 0x1aec539873f11f1)) (q (w 0x222a47cc103020a 0x28f2445c01301d2 0xb044ee4ab7861e 0xcc0e881a513bb) (w 0x119c2348b530056 0x111432089b30202 0x222e009888b01d2 0x40c5e7c35b146d))) (q (q (w 0x2f5e35287ea97a7 0x14b40a889810fc2 0x21441f68bd30e8a 0x1114233801308d2) (w 0x2ebc3f64bdd9116 0x6944ee8bdc975f 0x2f4c015803303a2 0xfb442880130202)) (q (w 0x2f76222846708d2 0x1e1421e85a90779 0x14b4475883f106a 0x101c036807500ee) (w 0x123c090811f070e 0xdac1ad83ed17ba 0x190423384690966 0x1e164458013088a)))) (q (q (q (w 0x1194445c3e50a6d 0x2c240e94bdd9392 0x3a43c24bdf83a2 0x2f860158a368f0b) (w 0x26cc08181051556 0x11a41f687ad0026 0x2f8e3c2844508ce 0x484203802b11d5)) (q (w 0xac0924be5891e 0x119c4d6852d17cf 0x1efa4d6c44508d2 0xac34d81ed0db2) (w 0x5444c081250f7a 0x12cc5f289ad0f6a 0x1eb4009864117c6 0x119c23483ed0f72))) (q (q (w 0x2f925f1c785088a 0x11a41f6885d0966 0x281c5f4c44508ce 0x1eb43208be30f56) (w 0x4e3c280130f72 0x4a3c2cbdd079d 0x21e43eb401381d2 0x2f763348298940f)) (q (w 0x184415c83190d25 0x2aa4204893304f6 0x1f043f583cf02f6 0x1114244835d0fce) (w 0x2e5c53683ce8d27 0x22bc1a74a6d86ba 0x1f5a457ca730e7e 0x2aa63ea87cb0d36))))) (q (q (q (q (w 0x5ec5f1c2f70531 0x29b41e488af1552 0x13443498151024a 0x1aec23383ed0202) (w 0x12241ae8b4d020a 0x11a44d981030c82 0x40c51b897b088a 0x12241ae89b3020a)) (q (w 0x119c23483ed0c82 0x15d434743c9888a 0xd1c14c8aa91712 0x1a4e3208489068a) (w 0x1f04457c1330531 0x11a423389b30d26 0xc644cc4693888a 0x24cc15e88770c22))) (q (q (w 0x1a7c3e549998f82 0x26a414c87d714db 0x1a4c4cc8345068e 0x1d140e881d5034a) (w 0xf241b7802b0066 0x404222864108d2 0x1a7c3eb43459366 0x1f043e588f90793)) (q (w 0xd1407780ed0fa2 0x12241ae89b30592 0xd1600984450c82 0x1f2c349c6a90fa9) (w 0xa6411385cc91f3 0x1d6447c8b6f02f6 0x1904244835d03da 0x119c23483ed1366)))) (q (q (q (w 0x26cc3208b53088a 0x25ec222846708d2 0x22bc47c499981d2 0x119c234803312f6) (w 0xd144cc80ed0e8a 0x2e321a2c013088a 0x1f0455485070cce 0xd6c25986410fa2)) (q (w 0x1114234846707da 0x47c28389968ccf 0x2d3409982f7079e 0xa642d9827b04fe) (w 0x12cc5b7817b1266 0x119c23483ed06b6 0x2f92099c667088a 0xd6c42887d117a6))) (q (q (w 0xd6c4288aae8ccf 0x1114233846907da 0x16dc13f86189333 0x4845f48be10b72) (w 0x4cc333c6671332 0xd6c25988510c82 0x1114233846907da 0x4c1a282c912f6)) (q (w 0x12cc42886668267 0x119c23483ed06b6 0x1d642e64667888a 0xa6413f8471169a) (w 0x2dbc0bd854b1266 0x11a41f6835b11f2 0x1904333844508ce 0xd14009813312f6)))))))) (q (q (q (q (q (q (q (w 0xa0e35d82828267 0x1f02099c0e90265 0x25ec47c45cd82a2 0x4c07687450b9a) (w 0x1f9c5ce45cd8266 0xafa333c2c9132e 0xd1c10e8667065a 0x24cc14c827b04fa)) (q (w 0x7540d282390b9a 0xfb4019810103a2 0x1d1423384690242 0x4cc00380ed00ea) (w 0x1e0098445068a 0x7b41e784010a69 0x258407687d1022e 0x1114320848906ba))) (q (q (w 0xdb449c41339366 0x258408b8a230266 0x28da099c4451366 0x2724232853107ca) (w 0x1ba409981fb0712 0x7b435986bb0dde 0x258407681170232 0x26cc08281030fa2)) (q (w 0x1114320848906ba 0x26b208cc445120a 0x4643e187d101d2 0x1c48280070026) (w 0x5fc14c4007888a 0x12c43a4411985ea 0x4ce36488a50d1e 0x1ef413d82f90529)))) (q (q (q (w 0x4ca0bfc69b10f2 0x4640f681338d76 0x40c1f680ef06de 0xfb456641fb820a) (w 0xa641a1860a868b 0x4941a280331266 0x5fc3df81fb17c2 0x1ee43d687ab0592)) (q (w 0x3bc233846907da 0x111432084890f52 0x26cc08281030202 0x27ea298c0070026) (w 0x111400387a901de 0x1a9c3de45cd8026 0xf3c20488830ccf 0x119c1f687b90b9a))) (q (q (w 0x1ed429886410912 0x3bc234836f03da 0x4c4d984450f52 0x2152298c0070f5a) (w 0x3bc29887bf0d36 0x1c00987b50f52 0xd1401988ae8a63 0x4142988be1024a)) (q (w 0x19044d984890206 0x119c23483ed0f5a 0x4c22287a901de 0x1345514345800e) (w 0x7b42478121023e 0x5fa298c6410d8a 0x141c24787bf0202 0xdbc29883cf080e))))) (q (q (q (q (w 0xfb43dc87ad0c82 0x1ed4222846708d2 0x1eac16483450966 0x1c00987a901de) (w 0xac0a889528b9b 0x1efc28383cf03da 0x17345f4810102fe 0x1eb432087ab0592)) (q (w 0x119c23483ed0f72 0xd1425987b5088a 0x4c00387a901de 0x47c02685b082ff) (w 0x1b140f6848f0242 0xfb43208507079e 0x11a41b784b308ce 0x21522d8c44501de))) (q (q (w 0x1eb42d887bf0d3a 0x4c3d480ef0f72 0x17360bf8345000e 0xac01988af12a5) (w 0x3bc3d686c583da 0x141c35187be8e93 0x17345f48749079e 0x1ed41a284b302fe)) (q (w 0xfb43dc87ad0c82 0x1ea4077846708d2 0x258c0098445000e 0x4e00380130f52) (w 0x90c1e78719063d 0xbf617e891a82ff 0x168c1a2c43b0771 0x1d261768bc88b9b)))) (q (q (q (w 0x236a099c6bd0265 0xb44de48558056 0x236e0dd858c915f 0x23e63248a210571) (w 0x246e01683290571 0xbe013802f03a9 0x24ce0ba82f50531 0x1aa07ec45f01f9)) (q (w 0xb34346406b8122 0x179c4ed40918ca6 0xb419d42cd8b3a 0x138426787348677) (w 0x173c2d485668ca7 0x9e617882789273 0x28da4a9c25b1459 0x2586233846907da))) (q (q (w 0xb4625882d10ca9 0x742258c04d15c9 0x12c424780530092 0x12c635387e080a7) (w 0xf411746558d4a 0x8be354883a807b 0x25ee34e869b0fc1 0x25ee4bd822f0fd9)) (q (w 0x15fa36cc5050db1 0x2acc3e54999834e 0x214a4dec8390fc2 0x1a943e549fb8d32) (w 0x288e04281389443 0x1192516c6230ac5 0x16742b14a3789b2 0x176e2ed819c9547)))))) (q (q (q (q (q (w 0x2a8a098c1370261 0x21bc31881378a8a 0x85a437c7cd0f9e 0xb41944217805a) (w 0x1dee016877a8653 0x23ca48ec02d1239 0xb449348f3805a 0x22d601688b4924f)) (q (w 0x2712470c02d11c1 0xb445049c5805a 0x6601680189143 0x7a00ec02d0039) (w 0xb436e401f805a 0x2276016889c8dbb 0x286a551c02d1705 0xb45dd4a1b805a))) (q (q (w 0x247e016891e955f 0x273247ec02d11f9 0x2954427402d805a 0x2ace00c876e939b) (w 0x1862566c10f0579 0x8fc44d40bd817a 0x19945084ae58482 0x2846308866c8ccb)) (q (w 0x645a6c01f0ec1 0x2a8e219842b1546 0x6400f801d0ed5 0x1e0df800696a7) (w 0x280a5b7c951079d 0xcf415b4a03888a 0x2e2648187d69707 0x2aca5c6c1af124d)))) (q (q (q (w 0x1592559c01f003a 0x16ac0c68bbb8ba6 0x6342e9856697a7 0xcf447e4be58b56) (w 0x6400f874e91fb 0x14362868ac08e9f 0x123a5f5c5530309 0x7b409186bd009a)) (q (w 0x1904222815f01be 0x2fbe308829297db 0x2d325f8c2c30025 0x1f525a6c019003a) (w 0x4243a84bf381e2 0x3bc3e54bf5821e 0x2fbe5f7866e97ef 0x2fe60d2879d1095))) (q (q (w 0x159a5fdc23711c1 0x2fb25fec5ab0b9e 0x13645014bed81da 0x9d42d781f697ff) (w 0x2b8e19d8ae29803 0x142a601c4d90f95 0x2fb44d64c05895a 0x2fb60378122935b)) (q (w 0x2aa2602cc051405 0x9b410b4c07958e 0x16bc0f98c0984ce 0x303634c88389817) (w 0x1d825ffcac717fe 0x303e3de87eb07c2 0x154c11286e10309 0x1844019866d0d5e))))) (q (q (q (q (w 0x40c10a82950532 0x304600380ef020a 0x2ec25ffc69f17fd 0x85a609c6390322) (w 0x8ba60ac3390666 0x280c3f6885709b2 0x2722117cbff158e 0x304a4d6c4ff135a)) (q (w 0x15fc42281ab17f6 0x1acc42686ef0c02 0x414081802b1716 0x494203840d0202) (w 0x5446028469023e 0xa145f884e301d2 0x1c3df8641088a 0x8bc4d68ac710ae))) (q (q (w 0x18065018bff101e 0xd24111809d0109 0xafc09383190272 0x1ad40da86cb0db6) (w 0xa642bb802b109a 0x9ec30a827d024a 0x40c599815105ee 0x10342478101020a)) (q (w 0x11a41f68c05080e 0x26b430087d701de 0x12b43208445045e 0x203c00387bf1406) (w 0x75c299409d97fe 0x2fc416287c083af 0x27426c81d68447 0x8be01988dc83af)))) (q (q (q (w 0x49429a806d1039 0x153c16886188693 0xa5c14a8a250d7a 0xa1443c42d188d2) (w 0x153e04e89b30202 0x15e457e860d0e4d 0x177401183890f4e 0x6d434b876f0f9e)) (q (w 0x21dc19e81a50366 0x1224313828d0a32 0x4140818aa9140e 0x1f0c3e589b30202) (w 0x27432084450a9e 0x301a2a7c01303ae 0x153e0eb854f17e2 0x180628f85251749))) (q (q (w 0xd5c35a865302cd 0xe2417380330d3a 0x9ec4198295052e 0x23f443c81b504d6) (w 0x1fdc3f082c516be 0x11a448180070f6a 0x30421abc33d088a 0xcc4b046db85f2)) (q (w 0x21e413d829705a2 0x111423487f70c82 0x20c413d82d0903b 0x1fdc0f285ad057e) (w 0x4940ad878083cb 0x7941df806d0106 0x1b6c40e846906d6 0x12241c3833d06ae))))))) (q (q (q (q (q (q (w 0x26cc08081050206 0x117c2548bf71206 0x27432084450906 0x1ed43fb854f051e) (w 0x265a0ebc1d7000e 0x75a0f2c101117e 0x743a741d78d3e 0x6440c783f685a3)) (q (w 0xe1c56181dd03b6 0x40424483f516be 0x1904222845f1366 0x2e220eec0070f7e) (w 0x20ec25481dd09b2 0x274222848308be 0xcb418b41dd83ae 0x1efc3eb89b30202))) (q (q (w 0x75c04e897d000e 0xc5c4bd8856862f 0x75c3f681dd0a52 0x49401588dc83bb) (w 0x119c1f6815109a2 0x2e2c42680e908d2 0x11143eb8bf1050a 0x203c00387bf0c82)) (q (w 0x26cc082810103ae 0xa6218bc1dd013a 0x203c17b84d1045e 0xfb404e89b3020a) (w 0x3bc23486411206 0x7740eb8445062e 0x21342d38210845f 0x3bc234836b045e)))) (q (q (q (w 0x111422f8489062e 0x1c3df809d0c82 0x2e2a04ec1dd03ae 0x10041e741d7850a) (w 0x14d450a83e703da 0xd74280811701da 0x27447685011366 0x77622286b1088a)) (q (w 0x303a117cab51071 0x1aa4142891b0212 0xc5e1508189031e 0x263c19581af1799) (w 0xc5e003822f062e 0x2d7c17281af042d 0x324065802d0652 0x117c14289b9162e))) (q (q (w 0x225a1abc167061e 0x63c3b6889d0196 0xcb41428ab7061e 0x1aac41c89bd07c2) (w 0x2b1c187c31706ae 0x1d6a18bc01303ba 0xce415e810f0212 0x1e9416b88e1035e)) (q (w 0xdbc5b743578c6a 0x1f942a0855906da 0x3ec05c80c903ae 0x2ec44f587e302e6) (w 0x1904222845f1826 0xa1404e85070a0a 0x99c5c943f58fb2 0xce415e80c901f6))))) (q (q (q (q (w 0x117c1fa88e1035e 0x2b321fac3570c6a 0xfd43f543f78366 0xc5e5638013062e) (w 0xc5c3e586930f81 0x4c1118ac703ba 0x18642b98542862f 0x2445e482d30cca)) (q (w 0x5fa1fac64b0d12 0x1224344840906b6 0x1cc41fa84450c82 0x1224344835b0812) (w 0x120427084cf08d2 0x1904222864b1352 0x774187417f813a 0x3a40bf8013058e))) (q (q (w 0xb9410b430f862e 0xaf43ad81af0196 0x62460a802d07ee 0x18d41428bb113d6) (w 0x305445d402d86ae 0x404016831111c2 0x5fc3f589b3005b 0x4c187822301d2)) (q (w 0x5fc3494013862e 0x4c3e587c101d2 0x7e2009c1dd062e 0x64418485ad113a) (w 0x424087876c82ff 0x88e10d835083bb 0x14c4187c15117cd 0x11a41ad83ed079e)))) (q (q (q (w 0x1c22280e90902 0x27428385050026 0x2ec40c48c14862f 0x16f4555453191c2) (w 0x1acc09986c305f6 0x1904244805506ba 0x12041f6830f088a 0x4c18b89b301d2)) (q (w 0x40c1928007013a 0x2292009c3171366 0x2cc400941338c1a 0x1a2c5db834a861f) (w 0x150e3558bd6862f 0x2faa2a7ca630695 0x19b414c82250066 0x1b145f4457385f2))) (q (q (w 0x4c00386410b62 0x14141f683cf08c6 0xc3c1ad809d0a0e 0x1ad432945b19406) (w 0x11a423280e301e6 0xfd42b9831e8b7b 0x1c4439886e50e2a 0x1c9c23184cf0ca6)) (q (w 0x10242de82430c96 0x2c6c24480551106 0x24da18fc4450c82 0x2e5404880e301e6) (w 0x90c18f886508ce 0x26cc244888300aa 0x111432589a91636 0x4c04e80070c82)))))) (q (q (q (q (q (w 0xd0c14c40918b62 0x2f844b081250066 0xd6c22281fb0206 0x182c02a83ed08c6) (w 0x4c04e81fb9666 0x26cc22286410912 0xc3c04885430b62 0x19040fd8488863f)) (q (w 0x20e20fdc9b3088a 0xc3c0fd84d90962 0x16c4048831f0026 0x11144814091813a) (w 0x211a009c0130122 0x1d342bc810903ae 0xa0c37980230356 0x16d410382090d8e))) (q (q (w 0x1f443dc88030b6e 0x40c06f89c08123 0x20fc2d08846813b 0x123c3768387071a) (w 0x1b9c00081050306 0x1ee410086c70122 0x1aa404e87e68123 0x37c24084e5109e)) (q (w 0xc6441a83f70122 0x1864344868b0a02 0x16d42dc8641088a 0x2fc400387b90b6e) (w 0x211a048c0130fa2 0x16d40d281b50af2 0x19045c1809d8b6e 0x24442980070f72)))) (q (q (q (w 0x4c3e88bf1050a 0x40404e82ba8123 0x4c3dc86411366 0x270c34541fb800e) (w 0x16d42dc869b10a6 0x80632087b9013a 0x81e2808b8310a5 0x213c10382011069)) (q (w 0x1c3dc809d13b2 0x16dc2dc861904f6 0x4c22286410122 0x190430c827b03f6) (w 0x4c2db84450b72 0xc640f489c083f7 0x20d434d88530d16 0x3bc04e827b0b6a))) (q (q (w 0xb143f38aed109e 0x16dc222861903f6 0x24432080070f72 0x7a600985b30b72) (w 0x214c08f810116fd 0x9ec0f485010a5a 0x3bc3dc8903013a 0x16e43208619000e)) (q (w 0x4c04885b7088a 0x4045bf88528123 0x27404889b30d12 0x1904222861904f6) (w 0x1ee42db85b50b72 0x249a003c0070026 0x62419d40139736 0x4e14280128123))))) (q (q (q (q (w 0x162a0f4c0831801 0x16ac2b241fb8bd6 0x1ad45d942018b9e 0x24041d981b0840f) (w 0xa1c0c482168413 0x122a141c2a50542 0x19c03142878712 0x17441bb856680c7)) (q (w 0x13ac2798ab2861f 0xfd618e854e863f 0xa1a240c9bf077d 0xdf42b342878a0e) (w 0x2322258c5ad0326 0x43c3b044cf8066 0x12442e544eb8212 0x13ce19a852e8923))) (q (q (w 0x14b61c68389174d 0x11a22a7c62b0b21 0x15ce14b89610066 0xc2d0c4d511d5) (w 0xe2b9846908ce 0x6122b9c0010b41 0x1cc0f645a18b82 0xa2c0fd82168b63)) (q (w 0x16f660a82bf0c56 0x2a3a2f5c0290531 0x9540ea46538106 0x1a4e0ae890a8ccb) (w 0xa62362c15d16c1 0x176c2b446c785ce 0x15a22edc6310ac6 0x1cba1bec37d0336)))) (q (q (q (w 0x111423384f3000a 0x166c41840058c82 0x18c45a844f38f6a 0x1b9e55388448db7) (w 0x1ea2379c5f30b15 0xada3a7c7cd0b36 0x6d44dc87a58652 0x161240ec2c7050a)) (q (w 0x53408f487780ee 0x85c48f86f2912f 0x22961bb88ee8de7 0x195445fc501161d) (w 0x25fa46ec66314f2 0x17a459a48ef84d2 0x24062cb89f691fb 0x240e1aa82290ac9))) (q (q (w 0x1a34344831b1335 0x196c4c982169217 0x1674581491b8c46 0x258660a877a923f) (w 0x25f603b815b0249 0xc233857308d1 0x15ce39886c88007 0x48a149c7950525)) (q (w 0x40c35d479580e2 0x17ce2f9898292ff 0xb9406a84c308b9 0x262206ac28b11ea) (w 0x146c56942e5894a 0x130e1428bbe88bb 0xc3a0ebc2c303ad 0x168c515430f8b52))))))))) (q (q (q (q (q (q (q (q (w 0x262631e88828a37 0xdf2100c6310401 0x168c47e437d8c72 0x265e1af89f091fb) (w 0x21ba381c21f0e05 0xd745cb486f8cc6 0x26ce1ae8be0935b 0x4a1a9c64306a5)) (q (w 0xb1c0bf4013858e 0x26e631d8a8082ff 0x2f421adc35b11d5 0x2ad41ab48eb86ba) (w 0x26fe19f854286af 0x23e2296c35d0a59 0x191c4a848f98c4e 0x243e389890e92a3))) (q (q (w 0x26ca485c6431215 0xc145dc49b3809a 0xd5e16183569393 0x19f20f2c67f03c9) (w 0x2766263836b145a 0x6243dc5a910f5 0x10ba4f8c4330856 0x24624fbc5250be2)) (q (w 0xef2501c8e10312 0x1b41de4a2580ba 0x14ca516c1231457 0x7da540c6b51766) (w 0xc2c4708c09035e 0xa0a547c63505ae 0x4040eb4aa791c2 0x22c44ec84669553)))) (q (q (q (w 0x27660038593088a 0x2ade3da85991065 0x2b0e0038b2f09e5 0x2132569cb2f156d) (w 0x248257ec7bf0b32 0x1a2434780ef0686 0x23b420084090a6a 0xd0e32084450a02)) (q (w 0x1426a84c911d5 0x1904222848d00aa 0x111428088ed0686 0x2e64204890e800b) (w 0x1904222850111da 0x248633e864911ba 0x18c447e88a51749 0x18c44984b038a8a))) (q (q (w 0x3bc00149318b9e 0x15c408d86890c22 0x111428088ed0686 0x2372001c641000e) (w 0x1c4c0024343965e 0x2d9a2b8c6410a02 0x2b0c46e4b178856 0x1c34c86e70d4a)) (q (w 0x238448d89309587 0x18c42b1836b0016 0x2e2a289930b9e 0x28dc48dc6991075) (w 0x11142a2856306d6 0x173c31880070b26 0xf945e74a379586 0x28dc34c8afc9663))))) (q (q (q (q (w 0x19645814a37800e 0x86411689311242 0x1194263891f0ade 0x18c42a2856306d6) (w 0x1c2c98ac30b9e 0xd52116ca37088a 0x18c42a2822d0016 0x1c2c98ac30b9e)) (q (w 0x18ac15c422d888a 0x1c1168ad28cb3 0x8b635288dd146e 0x1f5a2b8cb1b0ae1) (w 0x1a6441d869912c6 0x24c61c3899c9243 0x213251bc6a51241 0x1f3a561c8450b2a))) (q (q (w 0x2b0a569c7cd0b2a 0x22644194b038d32 0x12240f686d89133 0xfb41b78211133a) (w 0x3bc458846706d6 0x1c2c9844508be 0x15c441a86411636 0xc6434742118ade)) (q (w 0x163c31585dd057e 0x12341c381010b1a 0x1f2c1b7c50111da 0x1c2c98641088a) (w 0xdbc4184571836a 0x11140da85710422 0x8b400385930c82 0x84635288dd146e)))) (q (q (q (w 0x165442380051065 0x1c1088ad31636 0x20c2002c8dd146e 0x2c6c41e883f0006) (w 0x1c1088ad3000a 0xe35288dd146e 0xdac14c817317f9 0x11144ec846905ce)) (q (w 0x3c42e78631045a 0x2cbc3e540038006 0xe00188dd1242 0xa002c10f0ecd) (w 0x58450540038d4a 0x40441d81e90f16 0xb0c0eb81b50d32 0x18d455340f19606))) (q (q (w 0x237407880068423 0xdba078c003045a 0x1c2c98641088a 0x47a2b8c22d036a) (w 0x15c40f4878102b6 0x6d416188dd01e2 0xc11681d70202 0x84449881b083d3)) (q (w 0x75c08081e901b2 0x7a6001822d0586 0x3c400383431131 0xdac19240f183d2) (w 0x3c4001819117fa 0x641b44003845a 0xa078c01d003e 0x141c4d640038d4a)))))) (q (q (q (q (q (w 0x18ac14586f283d3 0x64433c8566845b 0x113c46c43259826 0xa5a1a1c8610d12) (w 0x1b241a7457184fe 0x2366081811e8db3 0x1fe246ec105023d 0x248608c82990302)) (q (w 0x1cc456584af0911 0x1b241a649318e5a 0x43c084876e93b3 0x6b602581ac946f) (w 0x28e2218c4310a79 0x1ec0354aa786ea 0x2b2e020847880d7 0x1b624a7c383129e))) (q (q (w 0x140453986d98e7e 0x1fbc40d8a930d76 0x71c14c4b038006 0x140447c4b2f86a2) (w 0x2cd617b8b2e9667 0xc3ee879b1525 0xae443681469527 0x47c299810109f2)) (q (w 0x6842c185da828f 0x28ec00c8a1b0d2e 0x29c0558095046a 0x196415e816911ca) (w 0x47c0808529028e 0x1f5a053c53309f2 0xc6419e87ed16fa 0x2ac053877a8157)))) (q (q (q (w 0x14cc27a84ed0a02 0x19ec33986771526 0x47c08082c9098e 0x1f744998b02814f) (w 0x49403a88510f8e 0x2ae001811f0206 0x2d5435d82e90e7d 0x281c429880f069a)) (q (w 0xc643138b3310fe 0x1aec4ec4147867a 0x1f443e187c10fae 0xb9c2c1c699052a) (w 0x9ec31385d70cfa 0x176e10c86330572 0x29e430885010d19 0x19f4173834d0b06))) (q (q (w 0x176c18c81470bae 0x198c05389610432 0x40c092807510a2 0x47c08080ab0c66) (w 0x2562053c2c90c82 0xbdc1a682950632 0x1ea43d5811f0202 0x29e35382c9014e)) (q (w 0x1ae0dd839f00d5 0x29a055c4091359 0x95c36b40a782a6 0x160e17b8920828f) (w 0x25ea2ebc6a51235 0xba436c45db966a 0x1fdc4998b2f0d76 0x176c3528655106a))))) (q (q (q (q (w 0x494082810300ea 0x176c35287b48bb7 0x47c0538a21014e 0x19ce2cd87c48bb7) (w 0x176c05381510ca9 0x176e0a887aa814f 0x19de2a2859f11a9 0x2540a484130169)) (q (w 0x2d602689ac812b 0xd32123c247042d 0x9ec0a889c1070a 0x2d5a1c2c2f7052a) (w 0x6d41c2467b8a02 0x183c22583428daf 0x57c28083e706de 0x1f443e187cb0fae))) (q (q (w 0x19042b786990dae 0x24fa1a1c0a7036a 0xc642ee858f0ada 0xdbc30788610d12) (w 0x6d4027836f8a02 0x29c1a187e10c82 0xda41b2880c8687 0xd0e35283428daf)) (q (w 0x1b6617582fb0dfd 0xbbe17783010dfd 0x1a9c05385a70685 0xc0613e8294814f) (w 0xc642c8862b056d 0x221c43083870bba 0xa621a1c48d0916 0xd8a111c2f50446)))) (q (q (q (w 0xe0c1bf801d003e 0x19140da836e85eb 0x29a1c1c5a506ff 0x1c4055459181ce) (w 0x2ae091848b110e 0x1b223cac1050f29 0x4c44b08a050432 0x2ac3cd8101020a)) (q (w 0x3941c182c90f52 0x1f44053856f01b6 0x28840af85010f86 0x29fa053c5910f82) (w 0x123444384090896 0x1404322848b0d26 0x29e35380a68263 0x123424784ff0169))) (q (q (w 0xe0e1ba847e816b 0x29c23fc6990fad 0x2d409140a78b22 0x13b427a8ab28b23) (w 0x21fe225848c90db 0x2184347899f0911 0x1fc40b78298910f 0x1c044a6416f82f6)) (q (w 0x16a45bb8b4091cb 0x24ce31985cf06f2 0x18cc276845308ed 0x253631682b6927f) (w 0x25662218613135d 0x2540a188d30291 0x62415140938126 0x185c4764143858e))))))) (q (q (q (q (q (q (w 0x1f6e1b587da91a7 0x3e24b0c72506e1 0x14c35d497b8192 0x9f413f80310e7e) (w 0x27943f882990c2e 0x19042cd817b0dda 0x1fc630b89e28ddb 0x56417b86ed1011)) (q (w 0x267e072811e8ddb 0xd424d7c0e503d9 0x1cc35e49d98db2 0x2374503c3cf14fe) (w 0x284c073812511b2 0x2376280853507ce 0x1b624d7c9af0d89 0x97c41b83510fd2))) (q (q (w 0x2a4e0ac873114fe 0x2a4c1f283e90aa9 0x2b822aac59b0a82 0x29fc4538ae185f6) (w 0x5ae320816a9607 0x2c0a293c0750a4d 0x14d41f38a1302d6 0x5b2581c50114e6)) (q (w 0x27620b6ca0511b2 0x41405549d98e7e 0x5b4004800107b6 0x2f02004ca7313b2) (w 0x9a410b40ab86f6 0x7540d681ce82db 0x38607086bc835b 0xd7e1ae835f0911)))) (q (q (q (w 0x237629a816b11b9 0x6ec15b4b2f8a02 0x284c0b587309667 0x96c364853507ce) (w 0x2cd62808351069a 0x2d525a8c6a70f55 0x224e0ac83511126 0x2c0c18e8a6716a9)) (q (w 0x120c34c87bf12b6 0x5643dc87ad0c82 0x394012812492b7 0x2d464ad8b50804b) (w 0xf3c09889af14fd 0x284c1f3853502d6 0x29e43f3850102a6 0x2d4433186a7158a))) (q (q (w 0x26be03a81ec8263 0x47c09180711591 0x5ac29a4ac583da 0x2d7e389885282d7) (w 0x2cb2562cac5079d 0x7b439287591572 0x2b1420084890916 0x14d45af84cd0cea)) (q (w 0x166c1af83e70a66 0x1aa55cc1590c82 0x3dc4e087670202 0x2d2a035c0d901ea) (w 0x29bc33c88e104d2 0x15742d1817300d6 0xfa41f2884d0f16 0x14dc2aa8421084a))))) (q (q (q (q (w 0x1bb43eb8ac509ba 0x13ec40788530cea 0x1a6455c850109fe 0x166c31980030cc6) (w 0x4c40ac864116a2 0x51c50980a080d7 0x140459a816b05f6 0x4c45a8855582b2)) (q (w 0x1a6442287fb107e 0x14040b5455d80d6 0x1bb6280877082d7 0x4c434c88450aba) (w 0x90c2f1406b80d6 0x183c430855d8d12 0x123402a88ea8ee3 0x25444d648618912))) (q (q (w 0x47c09180db00e2 0x23ae33a81ed091e 0x69c2f249ad879e 0x13ec26685329573) (w 0x21345588a92958b 0x158c2aa853f0a8a 0x173c2d4895b16be 0xf9c1af83790d32)) (q (w 0x1ac32086330a6a 0x2eca549c131158a 0x19d427f89ad039a 0x15f43b28ab8839b) (w 0x113424286bd0aee 0xe1c2438a2c935b 0x15dc55c857c945b 0x26b44758765145a)))) (q (q (q (w 0x73426e85370842 0x14fc2a2884d1466 0x214c2b181730cea 0x16a449c895b101e) (w 0x2b1432086990b9e 0x2a4c1bc84ff0a02 0x564098806b0c66 0x1bb42aa41cd8262)) (q (w 0x2bf43ff884709bb 0x164c1bc85630a8a 0x4c43198b510b32 0x1ac2e78699039a) (w 0x4c600e836680d7 0x3820e6c0230edd 0x133456440e181d6 0x14cc1f3848b0802))) (q (q (w 0x10942dd44cd8a6a 0x1e42668bb3084b 0x36c35a86b30d86 0xde41de4079804e) (w 0x2b8c47044cd8b5a 0x155614282c30622 0x1b0e30984850aed 0x48c22680eb0d81)) (q (w 0x19041af8afb023e 0x2b22360c48b071a 0x2bec08f844b01d6 0x1bb632083e706be) (w 0xd7c5af88dd009d 0x1f0246ec6990c82 0x237646e88eb8d4e 0x1bb2098c0190261)))))) (q (q (q (q (q (w 0x48c2458423009a 0x14b2360c5350d82 0x2b140928a7f00e6 0x1e2376c38901ce) (w 0x48c08f848b009a 0x40c376407986be 0x1ac0df8b5f0d82 0x19041af853507ce)) (q (w 0x1b06320886b0912 0x2c0c3988a671125 0xf9c320835f158a 0x1b043eb86ed82d6) (w 0x2374320869916be 0x46c18e85e28d83 0x2cbc42645e39186 0x1b0442387cf0d32))) (q (q (w 0xd7e053864106be 0x7b401487af0a19 0x190408f8125090e 0x3744a844878dea) (w 0x13a243c48701d6 0x1c1a027c35f0a02 0x9fc082809f0052 0x494111823b05a6)) (q (w 0x2cf414c8295023e 0x27e40482f701ce 0x12143618b850af9 0xf3c3ae84870c26) (w 0x16ea242c6410e22 0x214c4078485013e 0x140403581bf0d32 0x13c1af84fb09fe)))) (q (q (q (w 0x13e1af850108fe 0x140402786991099 0x2712027c0a706be 0x40416189bb1406) (w 0x13c0df864100f2 0x246204fc63300d6 0xb0c14282b70122 0x18cc04f809d0aaa)) (q (w 0x246027806b0c82 0x1e2016c2c30059 0x39408e409f8c82 0x122c0fb852d00da) (w 0x39657d844d0b5e 0xc2c4708c09035e 0x476353802d0586 0x302432d85fd0cf9))) (q (q (w 0x3d43ad81b301ca 0x284c016811d05ae 0xb0c31986a70fda 0xf9c035804f0986) (w 0x2d7c0488533098e 0x2382016c0910c82 0xb9c59e83191176 0x304c3a840e58586)) (q (w 0x17f44b881f70366 0x19f403685c30bf2 0x5cc0c488af024a 0xb5c48c80d901ea) (w 0x18cc16184c301ca 0x27c2638101023b 0x2440168b5f0a66 0x13c03581bf0c82))))) (q (q (q (q (w 0xf8407a8766805b 0x1a643f684c306ae 0xd5e2d688d48123 0x3640c489111141) (w 0xa142aa82d71232 0x13c319835f8586 0x424002448580d6 0x121e60a83f6800b)) (q (w 0x28ec07a818907ae 0x13b427a82d71232 0x130c002811d01ca 0x140404884850586) (w 0x13c0358633005a 0x2461a187ec805b 0x624072c33b056d 0x1a7448c87e512be))) (q (q (w 0xa1416181bf0aaa 0x3d41f0876a823b 0xb426187e5156a 0x2421f0c06b009e) (w 0x75c0da881d0202 0x1904319811d07c2 0x13c03582c3005a 0x75c376884c8123)) (q (w 0x1a645af809f0202 0xb404881bf0c82 0x75a048c06b009e 0x14041af884d000a) (w 0x1ac31984c30122 0xb60a9802d009e 0x2182027c3791271 0x24c43b187710bc6)))) (q (q (q (w 0x1e429a83e7020a 0x5ac28086410f36 0x1f942ca87e280f3 0x27e01686a70123) (w 0x1a643f68153165d 0x1a9c3ec87e70f82 0x1ac04f8379064a 0x1fb204fc02d0b26)) (q (w 0xb42c986a706fe 0x27e035809f0d32 0x2cba08ec0e70709 0x2b0c28087131676) (w 0x57c3208ad30d32 0x842192c09f005a 0xb0c0d781b304b2 0x2fd415d42598986))) (q (q (w 0xa1426182c304b2 0x1ffc423807884b3 0x1a6456182590b2a 0x1ac0df815f064a) (w 0xa4a03cc09f005a 0x1c64302821b0bba 0x108412a8a670d92 0xd441a683cf0e62)) (q (w 0x2b140b5853507ce 0x1c4c59d815905ee 0x2f8a12cc6410a02 0xc963eb829381ce) (w 0x18ac32c81d9057d 0x96460a8a3706bf 0x1b1a12cc173064a 0x18cc5cf867d01b2)))))))) (q (q (q (q (q (q (w 0x43c1b443258c46 0x158c34c8258870b 0xde42588be51272 0x27c01685930c66) (w 0x27e03580790b9e 0x238460481af03e1 0xb0c0c88c130616 0x164c0358079013e)) (q (w 0x27e0538079805a 0x75e0eb810f0dad 0x8240d883ad08f9 0x115407a8a8f0422) (w 0x130c161863303ae 0xb42c9809f0363 0x2caa016c06b00f2 0x200c35c406b8202))) (q (q (w 0x4140c286e10d5e 0xa6411d827d04fe 0xd3414a811f0446 0x1e617b80e706a2) (w 0x1e404fc5eb0249 0xc9203cc2f701ce 0x236435d41d782e6 0xc6c39f8209940a)) (q (w 0x9660a8834d06a2 0x28cc4188173009d 0x1b62027c02d07b6 0x19d40a382590412) (w 0x19542eb804f02a2 0x20d441987b5156e 0x13e352802d0fee 0x2c5a185ca050db1)))) (q (q (q (w 0x17c1dc43ad82ca 0x43c15f43e18786 0x14360168654890b 0x1864377827f0d65) (w 0x6ae3f486850356 0x278a2aac02d0bad 0xcc4344838d0c22 0x16ee18e831b1322)) (q (w 0x122c24488010fe1 0x4622ebc6410aea 0xe340d58ba301d6 0x1a1c4c883310d86) (w 0x46618e831b0a82 0x1db445d80f50421 0xb0c26183f703ba 0xe3407385828357))) (q (q (w 0x4642dd85d70afa 0xc6c18e81ab0f96 0x1fdc0df86410632 0x4660168541106a) (w 0x160e21684350031 0x14c22ddc15116f9 0x6ae31981ab0672 0x4640d585bb0f95)) (q (w 0x1a9401688310aaa 0x226208cc04f0a1a 0x46601681190d4a 0xce6082838d0915) (w 0x1db21c6c44d1539 0x121c3b345318366 0x1e60a880788aab 0x18a41ab45d7837e))))) (q (q (q (q (w 0x175a2f1c19111ce 0x143628685d78a92 0xb428681ab0f95 0x46602781190d4a) (w 0x46401686a91065 0x20cc34d884c8a1b 0x24822f5c02d0232 0xbdc594831d020a)) (q (w 0x1ffc0a885bb01ce 0x1f942f5883d108e 0x1daa2ddc1190a1a 0x2ec407a8189090e) (w 0xb0c14f88e10422 0x84631981010986 0x110c24781e90919 0x36c3fa89d5008e))) (q (q (w 0x270409180d9004e 0x1f3c10884a702a2 0x14343f285eb0b76 0x464419804f0c82) (w 0x175c0274027805a 0x464013850d0fca 0x11c2f187ce808f 0x20cc278804f004e)) (q (w 0x1db2013c02d0232 0xcb416080411666 0x1f844de822f050a 0x1f8411780f5051e) (w 0xb40138663014e 0x13e016891a808f 0x1bec0b986f10359 0xd4447182fb14de)))) (q (q (q (w 0x4660a887b5106a 0x6b633c8b4b11c1 0xd04309805304b1 0x5cc459860d0d16) (w 0x10fc5db81ad14de 0x97c37b87810eba 0x15bc08c825504b6 0x14142838675014e)) (q (w 0x20d432081470012 0x54402887b50fee 0x21444bf40098b46 0x276400480d91382) (w 0x5440a3867500a2 0x1ed441a87f70c66 0x20c40238027009e 0x29c0134009805a))) (q (q (w 0xb40d58008808f 0x6c40534009808e 0xb4004859309e6 0x1212004c6a5004e) (w 0x6d45ec402d8376 0x13e0a88122808f 0x15142cf863310f9 0x206a004c009004e)) (q (w 0x273426384d70822 0xbfc5284027909e 0x272c3f389fb109e 0x169c2c6405190a6) (w 0x1a8442941198736 0x2bb434c884e8357 0x16e42d981ab0fce 0x44c02841ab90a6)))))) (q (q (q (q (q (w 0x14641481ab0fa2 0x28620d5c5990aed 0x3dc45e41ad8b32 0x7a626b866e8363) (w 0x8463e88aed0fcd 0x8be18c84f90d1d 0x5c214fc4f90e25 0xa7a0b8c5b70b6a)) (q (w 0x17a44ed429f8c7a 0x121e1cd8846890b 0x18b415f81a50b02 0x44c24e8499070e) (w 0x16dc2da889b0632 0x144252884f0c7a 0x14414f86a51052 0x43408a874c853f))) (q (q (w 0xc6408982b88a1b 0x16ee2da85b90d16 0x13b428686dd0935 0x10444558a350946) (w 0x110c24f450d88a2 0x5c4423839b0016 0x16a415f881b034a 0x3c08980270a1a)) (q (w 0xb0c18c84f90f72 0x16e42dd868b16be 0xa1433f88290b6a 0x121a005c8350c7a) (w 0x18b40d2849f02e2 0x1a2c18c85bb057a 0x44c27c85b50b72 0x5c631e867f16be)))) (q (q (q (w 0x9c0b886a70591 0x16cc3dc8673107e 0x13e4523881b01de 0x18f433f8b5f0226) (w 0x291410040278fa2 0x16542c0883f070e 0x6d404e81d9108e 0x2762db85b5034a)) (q (w 0x1864014844913f9 0x27415f827b052e 0x47c092884f0092 0xb143f3815f15da) (w 0xc6440185b70b66 0x3bc2da85b90d16 0x44c27c8a471036 0x1f4431e867f16be))) (q (q (w 0xa7c41a800b004e 0x160204ec82900a2 0x6d424f8847070e 0x16ec15e862d034a) (w 0xc642db8027013a 0x13e42da85b90d16 0x19fc0058b5f0226 0xa7c41a80510c7a)) (q (w 0x170c576400b9052 0x1444274853c804f 0x27628b843080a3 0x15e40b9853f0ac9) (w 0x1e8c4214171839e 0x172a14fc839103e 0x184c244443187de 0x1f7a243cadf0806))))) (q (q (q (w 0x22ea286c7dd0012 0x1240924511858a 0x160603482be8a2f 0x16de3e380030f91) (w 0x20ba2ddc395092d 0x12942dd45d78c7a 0xe41b345bb8a26 0xe542dd88951752)) (q (w 0x178e28984a50856 0x2d4c1b186dd0b99 0x129400e801f0032 0x12d400187328bd7) (w 0x291c25c86dc8bf3 0x4341b1462d9316 0x297c37d4673822a 0x77c15c46799632))) (q (w 0x77e60a8113057e 0x47c092804914b5 0xe5c242468595d2 0x1a6e2e18670890b) (w 0x4a65a181290629 0x119c024802b132d 0xc5608f812508d6 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,16979255381),(2,139648111247486),(3,6980034645),(4,16980287575),(5,876630),(7,1026920227353051177),(9,106115557138601),(12,119860593524869),(14,119860593524871),(15,119860593524883),(16,657604719426961424),(18,32987496529925),(19,1067421839351357493),(22,127006345150599),(23,468400752277233669),(28,1044953874766020741),(30,98967322140813),(31,125908511531156),(35,127006345175209),(39,4362256392),(40,8302021240249244057760),(41,35667148993257142550298631),(48,572022031244599355),(49,999908529421893767),(53,10134233141),(60,450407795855368232),(67,140203236565207),(70,1013430876867526816),(72,1035953271506542656),(73,42207532655818064223487422742362464392),(74,62568921720526574835605640),(75,130857387729111),(78,8302025743848468381841),(79,270245116848013317),(80,21103644601263457654040081686669410348),(81,27808467073959402814881796),(82,1139531666433941652),(83,139103724535895),(84,69827377856572),(85,990909030104211589),(86,21104030009139818081447655068085469228),(87,70124486754715918436475046),(88,8389402704),(90,2393576902318572556032703302017028),(94,4501537032622733172755),(95,118210252128422),(98,8302034753247283642528),(104,13221240917),(106,619043772456578838027178574011),(107,572025879535558743),(112,1842008535035191302),(114,1148519071996018854),(120,124809201172684),(126,12080816213),(127,563007134804648013),(140,1040455773166313638),(141,69826371084375),(142,11140603957),(148,623986162184127141704098824339),(151,864795593335423126),(152,981900731069595794),(153,69825632911422),(154,3910998008641085620268),(155,1099008066954502340),(157,4649056922773817245740),(159,7674638251220450508936),(161,73751596286481079238762665),(163,571992889958408224),(179,1134995625105686592),(181,572010484829118496),(182,102266461061265),(183,544758907138607916221928480809),(184,332154807046797635611054952442116213907494),(191,1031430429688012936),(193,10773132750418941878276),(194,10773348923201055662084),(195,10773348927599370608644),(213,4353927053985891008553),(214,495452590436827177),(216,8449568153646822473861),(224,472924693406752800),(229,563003286044188704),(230,810728206268530693),(235,626468994877572400713565511733),(238,123155436830816),(239,968371788299206825),(240,8302025743299115614368),(241,8707894634869595381927),(242,1148519071995133975),(244,563017030140862524),(246,1842020080779714564),(253,1044962122311000230),(254,999917328870719511),(255,1777731),(256,1139536614974103716),(257,122060220809414),(259,2150175607069896720337864199553028),(260,14942254549158349291524),(261,1806001728584532012),(264,7084360440965059412075),(265,68726724976693),(266,46733808074805),(267,12483674284),(273,292763115857379348),(278,9408884439711028183209),(279,122608365330542),(291,105015844151468),(292,118211594469471),(297,127008962699430),(300,2576128489248662484062457617760260),(316,68723436593188),(321,73751411801025943365296276),(323,572013783364001814),(329,4362510372),(335,9297771570875368996948),(336,846777897163456660),(341,104465954152598),(358,140203236565190),(360,981897982156013608),(363,1098981675319500948),(366,68725987065941),(368,1099002567986733211),(369,12950091770787864870978),(370,127008694296791),(375,1819512527668027438),(378,1031444175731146949),(382,563017030409134125),(384,32989308690452),(388,1031430430090764457),(389,32038969482772916761436166),(391,15369609380),(393,138551351550132),(394,32039928803546090067722260),(395,7423676388583081251012150938812476),(399,9335065932723052249140),(400,174830805057599),(401,36876591384756232254799909),(402,626468994877572400713564594212),(404,12953575596),(408,4353927054535982620742),(410,807172572689305748030863581190),(411,140203706269883),(412,56631157776391),(413,17114325164),(417,571983914862439014447174049814),(418,1044958823105216708),(420,65289300052602024003633172),(425,572024229798355023),(426,604186074354943536044875022504),(427,1031448573777354916),(428,80273342496835),(429,32040223973969267557703684),(431,1022421580360491158),(433,108311694327940),(434,109411205955716),(435,116008275722372),(436,124804368744580),(439,70126220681077910997311575),(440,1459212463857246212),(441,1459221259950268420),(446,1044961022799421573),(447,8560329674632410701911),(449,9003002017000365596820),(450,124804704387204),(453,68725584339012),(454,64877494984723),(455,1468220762757849094),(456,1468229558850871302),(457,6612337908430164117279736797970438),(465,8191327264457945694343),(467,1035945575865442438),(470,1013430876934627473),(482,572022031244574779),(484,123707138752564),(486,1004420927289540672),(487,15053020595190753755202),(489,112709740839044),(490,3837377684775725506565),(491,113809252466820),(493,463926292795170823),(494,120406322233476),(495,38085258972469627871150124),(496,1044953874766004359),(499,53332622811168),(501,140202094854230),(506,4686022498752313917487),(507,104465954054279),(517,38387453479846891496267846),(519,118210855846020),(520,125908847091925),(530,53331481591825),(535,1071978770998018193),(536,1639370194458026028),(551,4686022498754461556768),(558,1148538315932745878),(560,8389402718),(568,468429893160902701),(572,990910679573102740),(575,139100301541428),(576,574469467454411868849589379154),(578,127558852845775),(579,35667149065317488052002886),(581,51682885550102),(584,32947139744644019507281964),(600,129757741392005),(601,52232909922324),(602,981902380337037398),(603,1148548762098712766),(609,117110136447109),(614,8449568166842102784136),(615,3136216737647807332357),(622,38387305919405099762327593),(629,138548599619708),(633,1026943871617933408),(645,311992929976338370547801489474),(646,1139528366354497600),(648,869299193432580246),(651,17593729712135),(653,15503843494),(659,3837377666631099293701),(662,262474421489161483201370275844),(664,8264902545177924632672),(668,103910358917168),(673,15100510272),(675,15436906723),(678,7969952807730374049939),(679,1071983718196207782),(682,76773578722060132148084862),(686,906210496653208160525018054719),(691,1062977070777794724),(694,1071984270166614182),(696,29139474219027),(697,2576128490155799620174094575067180),(701,752158315127275528),(704,896320791397974151),(705,14631444613),(706,1342316552),(712,2393576902318572556038201128665092),(720,262473513614020486333089488900),(728,15089828501747421814793),(731,1139528367697461300),(733,123709488251087),(734,1044962118687047830),(735,123709958054101),(736,1319612968828518444),(741,1639370194458083372),(742,1040455223477846212),(747,139652338999382),(749,105564390883361),(753,127558450077903),(754,1648386740299874350),(757,8302016736099391078502),(761,1148545463832322223),(762,1144045712428351662),(764,9335034403677772824780),(768,1148541065248735328),(772,46733271195701),(773,69825297104947),(781,604184865318429943426855182458),(790,4482947377491612484049614721409156),(809,4706088545150464891001835246321809),(810,16979329088),(811,9408979022453182972082),(812,124807321944214),(818,797194311400980488),(819,106114147385384),(825,118210721669252),(826,2751725573),(827,127008962683044),(828,119688268305298858082418720),(829,121504558489687),(832,125906229469332),(834,32040260876468462656159764),(839,69826371108926),(840,563017030409265229),(841,53329065590801),(845,130300517253180),(855,1751936540138848260),(856,53332018872340),(857,1769950938648330244),(858,1787965337157812228),(859,414377898519330836),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(863,7748447747163028619411),(866,53329065574417),(868,14905541226988472623148),(870,3318029),(871,104465551245351),(872,3318031),(873,3186967),(874,68725181653069),(876,1819512527936528430),(877,1139538264443338916),(878,981902929958592644),(879,3318043),(881,3219749),(882,3252517),(883,1144039660952993897),(885,3350821),(889,77077581330138582339649705),(891,1769972931565568044),(892,1787960941393371154),(893,1783483730447679532),(894,990388908019675465351933886482),(895,1819512527466643500),(896,1842030525603495980),(897,4575283464424686755886),(900,4353900032388327940143),(901,3350833),(902,5172564151738129653347540500496454),(903,14352044320389790793794),(904,14499618272979467206722),(907,127008492937429),(909,68726725238869),(911,1044943978355630216),(912,3252549),(913,3318085),(915,563017029469773901),(917,3252551),(918,3318087),(920,14942340130748496445506),(922,14610298737421724516418),(923,68725987065921),(924,3219821),(925,140203034378340),(926,572025876515348512),(927,14905446628855839596585),(929,3318097),(930,46731995906053),(931,269902968788186869195566759980),(932,68726725025851),(933,76771438557433324471173196),(934,80273342496875),(935,1026919682362122292),(936,1026900988382969956),(938,954843394345042004),(941,864771401797632064),(944,1134987379439861884),(947,1143994578694602878),(948,963850593599782998),(949,1035908187637710950),(950,1008886589873487968),(951,810728206269186100),(956,8523395679932774531204),(957,1040435979876663446),(962,8275485590897981956027835883208736),(963,4538430527368699109414),(966,3557179428),(967,53330676514864),(968,1031445275242807444),(969,7859141737249454235781),(970,47831507533831),(971,68727664902209),(972,104466155503782),(973,572010485164728385),(974,56631627399206),(975,15101255815),(976,134702926594214),(977,125909182619784),(978,869295895099048102),(979,60480052568102),(987,123706333446184),(989,53332488618049),(994,3984965149811403989012),(1001,563003284902903825),(1005,7268503610982702424105),(1012,4353900032388126728239),(1020,2150098844208105591415719610859524),(1022,2150098844208105591415721020260358),(1024,56631627014151),(1026,53332622876689),(1027,1031448024222597253),(1030,1044962122311188649),(1032,9408969986663807099028),(1045,103910358917182),(1051,436884902143926289),(1056,53332018733109),(1060,9335115478367811158180),(1064,47831507435527),(1066,468412297619251205),(1068,46732801212438),(1069,572025880072405054),(1070,531476438915391510),(1071,68726255427661),(1073,51682885394454),(1074,69827377725500),(1075,123709488226454),(1076,972894631594729605),(1078,9335047913926496256052),(1079,9334935305786890158132),(1080,1067469668241670228),(1081,311992929939422362203222278210),(1082,7932847631706153353351),(1083,2751627281),(1084,140200082030742),(1085,1139544861513105604),(1087,531476439183843350),(1088,1040450275608510614),(1089,572025880072536158),(1090,1013428677844287638),(1091,571996608583544968053508464702),(1092,101167016362047),(1093,436899746557763616),(1094,6510256196),(1095,9003024536647971258573),(1096,572025880072536126),(1098,122060287959175),(1099,10804707348),(1100,1035953273654026336),(1101,69827377872958),(1102,106115355779241),(1103,990910679573176468),(1105,139104663273524),(1106,9335151507164830122189),(1107,262470492037476332793191841836),(1108,140203773083820),(1109,118211795656837),(1110,9002970478057333629075),(1111,9335183005970720981142),(1112,47834460618772),(1113,17282012711237326575327518455906025508),(1114,105015844151461),(1115,118761685926023),(1116,1071984270166769833),(1119,69825498636373),(1120,468430992873914404),(1122,7785354754355667026052),(1123,9335052421375286984858),(1124,382843355748802580),(1125,1144045712428294318),(1126,869295894495019144),(1127,8560262135479393812500),(1128,121504424476732),(1129,572010484829044787),(1130,1044961022799683748),(1131,13540387581146570522690),(1132,47830903455763),(1133,1044962122311188615),(1135,2150190453584585897409895756611588),(1136,139100905971886),(1138,33551602663459632861003820),(1139,1031448024491663570),(1140,68727664771137),(1141,139100301033524),(1142,572010484829143110),(1143,936844940499099784),(1144,468429892288651341),(1145,1098979476296089748),(1146,1126034062429536443),(1147,604186074354943536038968729682),(1148,9261094269805526958174),(1149,3837377660034230853670),(1150,15503999183),(1151,69827377856604),(1152,486445391383175204),(1153,604186074354943536044875063464),(1154,53332018872373),(1155,140204578291884),(1156,130300517498972),(1157,2576168108166656024956687278940204),(1158,563000535318700052),(1159,314473646569875856253933592620),(1160,10133700628),(1161,563017029805252677),(1162,1026938924687958057),(1163,81919790981188),(1164,1098981675520925860),(1166,604184562976222497390690885782),(1167,1099008066954502308),(1169,563009333223923732),(1170,563007134804615245),(1171,106115557138606),(1172,68725651431484),(1173,563000536661000252),(1174,9194176532),(1175,382843355278901268),(1177,1139536614303375508),(1178,125908511531215),(1179,262463237744553761983627837444),(1180,139103590449316),(1181,53332622876704),(1182,6510329948),(1183,1139531116745236676),(1184,1148555359906652350),(1185,140203706245310),(1186,1040450275608494216),(1187,1126004373065261210),(1188,9999482902),(1189,15053034108739421585474),(1190,116011228922022),(1191,70126147164368727669645445),(1192,123616465476733269268643844),(1193,35737148137504),(1194,68725651243059),(1195,563000534983155732),(1196,604181237950323944081884602404),(1198,1126034062429560979),(1199,1040437078246555688),(1200,1837514832556367876),(1201,53332153114677),(1202,972895731106242695),(1203,999917878962200726),(1204,680108420758126662),(1205,292766963879641105),(1206,623995531359238163929329189012),(1207,122060287959238),(1208,59380540940324),(1209,9002984003701568995476),(1210,4362567728),(1211,8389140528),(1212,69827377520690),(1213,98966181159044),(1214,35736879530001),(1216,68725181661204),(1217,1071984270167023791),(1218,8302007728900404797638),(1219,9003024536098215329940),(1220,69827377872990),(1222,118761685827731),(1223,869298644079460476),(1225,127558852821167),(1226,69827377668156),(1227,32039670540121858879045636),(1228,35667370430758767548555305),(1229,314470321470415540720478142508),(1230,47834460635158),(1231,2147663877),(1232,138553499295951),(1233,972894630654935133),(1234,1040435979876712623),(1235,8818075149170713051206),(1236,69827377741886),(1237,1148524020201046182),(1239,15089828501748629823497),(1240,846777897163235461),(1241,3689691127350883926025),(1242,463926291520102436),(1243,1040432680938946695),(1244,8117526774614909689990),(1245,101167217893526),(1247,15101075580),(1248,4362256404),(1249,101167016493119),(1251,468430992873930790),(1252,8389304373),(1253,140200686035094),(1254,16912310364),(1255,959375034069352613),(1256,4612235515313066311749),(1257,1040455223477338247),(1259,1099005867797004493),(1262,106115020144790),(1263,1135033556780195901),(1264,125355601207437),(1266,454896551270432809),(1267,1098996520874180756),(1268,7969961829224419688456),(1269,9002857885867424759941),(1270,1747442840008957956),(1271,4612172464368527310884),(1272,123709689569413),(1273,5704515592),(1274,743151119899574340),(1275,1148544912465641617),(1276,53332488609824),(1278,3173137230899041058820),(1279,110621361574201334557949990),(1280,7933045805483725848723),(1282,222655533981702),(1283,2150158271677774314969486728437766),(1284,53332018855968),(1285,5704515606),(1286,4353873005292334759986),(1287,14429986997),(1288,68726724984883),(1289,69825498669088),(1290,572010485097603104),(1291,1098984424568430756),(1293,981897982156251301),(1294,138551418142844),(1295,463926291520200745),(1296,139100301295668),(1297,5435873958800129803247055141994500),(1298,8560226107788530868359),(1299,122408425186410819356295234),(1300,119688342092277903713206338),(1301,1044949476048404489),(1302,70125372265940914912419872),(1303,76170185763930494244798588),(1304,122060287959250),(1305,468430988847120391),(1306,139102651064525),(1308,981897982156210240),(1309,1144034165945630846),(1310,869298094323663008),(1311,106115624247446),(1312,68725651152941),(1313,9224471041622993944754),(1315,122060220833942),(1316,1148555359436914878),(1317,17114521813),(1318,9371914346387263750270),(1319,563003285440167968),(1320,16912310332),(1321,896324638145159302),(1322,8389484636),(1323,140202162454709),(1324,2990417),(1325,262473817100029646078455365636),(1326,468429889805295621),(1327,68725651284027),(1328,8389361723),(1329,572024230804594735),(1330,68725986992195),(1332,134702322122836),(1333,9999482888),(1334,140199812923444),(1336,972895730300346391),(1337,69825297129531),(1338,108312969494662),(1339,70126220933327874010955926),(1340,8456732736),(1341,12953493654),(1342,32038895664264827462058000),(1343,32039854998555396720312336),(1344,17614238565688953697295509570730377220),(1345,64877025083411),(1346,127008023158934),(1347,3099395315889445421062),(1348,1098984424568430740),(1349,1099008066820260036),(1350,6107619413),(1352,65289927250907729248911380),(1354,562985690770808864),(1355,1040449724577095816),(1356,4686036009552672604239),(1357,50583239319571),(1359,32038858743756181790359570),(1360,46731995906055),(1361,1135030815786934396),(1362,1135025313731870844),(1363,8043739796120914100288),(1364,127005741096983),(1365,4362240008),(1366,1148547662855405744),(1367,1148555359906676908),(1368,35667149065323536439697440),(1369,981897982156111924),(1371,1035951070872674400),(1373,73752444949314404689027219),(1374,1071986469256954001),(1375,486445941273698372),(1376,727944410248868925175312482310),(1377,1144040764491153513),(1378,53332421566496),(1379,8389320789),(1380,262470492037476332790708486148),(1381,8117540287062857785477),(1382,104465954029703),(1383,140203236540631),(1384,127005942497455),(1385,1035953270701236276),(1386,8389304402),(1387,292185285143143903719556767776),(1388,14227832899),(1389,1468220762757849127),(1390,4021840609817492029444),(1392,4362444817),(1394,69827377356839),(1395,70124486754715918167769221),(1396,55531511914501),(1397,5172564151737207253092909745405990),(1398,563017030878896181),(1399,53332622876737),(1400,1035950524204638342),(1401,1004367593928802374),(1402,121508719468666),(1403,1044961020786016365),(1404,131404995559591),(1406,1144040760464621673),(1407,88859885123832280323784710),(1408,9003002020299101733012),(1410,572025878461734974),(1411,972895731307823254),(1412,10773348927599706152964),(1413,8486358059002610696360),(1414,563003285440069692),(1415,6510329941),(1416,53198824209243672341971077),(1417,76773910803985302521897000),(1418,53332488618001),(1419,1013430876934627488),(1420,563000535318634528),(1421,5704802357),(1422,9224471042172816867506),(1423,1134986277444886544),(1424,9003002018649834406021),(1425,6509740052),(1426,6510256150),(1427,6510313552),(1428,3557031958),(1429,6509994006),(1430,110016824845891427021455428),(1432,3689713644246086500356),(1434,2576128492271751800856476037488672),(1435,1148545463832297679),(1436,55529833930793),(1437,69825498636355),(1439,68723839320096),(1440,1031443076219551892),(1442,70126147096801536703266948),(1443,8389042226),(1444,972895731106570390),(1446,1135026966690889852),(1447,999917878962176135),(1450,53330676531248),(1451,14831853662),(1452,14227628085),(1453,4362584124),(1454,8389140542),(1456,22542136016913),(1457,35738154827793),(1458,1031443076219043987),(1460,1139534415213011140),(1461,1071984270166909094),(1462,562985691106394148),(1464,1062977070777794597),(1465,563003285440184388),(1466,999919528296767638),(1468,1044958823105200264),(1469,563009333223759925),(1471,140199679279254),(1472,138551418126432),(1473,140200082030758),(1475,6161744002556537618502),(1478,869298644079419559),(1479,9335178535360133562461),(1480,1031425481885646996),(1484,5132053815797784654234915712122974),(1486,2576128491667288936085707345477676),(1487,1022438075987951764),(1488,1071984268623061157),(1489,32038674249289998237229062),(1490,1008926177124515936),(1492,122060287959187),(1493,454892702778335252),(1494,17047535735),(1495,7084364967106554347584),(1497,119687567288493311217205314),(1498,572010485097619518),(1501,9003056068993060544676),(1502,8117540287063663362181),(1504,8117526774614708363397),(1505,9297974255951700541564),(1506,4362584112),(1507,563003285440184340),(1508,68726724984891),(1509,1463728156904374316),(1511,3689691126247949647876),(1513,1099004218327802025),(1514,104465954127911),(1517,4026966052),(1518,4612176961917619044372),(1519,722988418703555085364703068164),(1522,125907236135081),(1526,17593662578695),(1527,563000534983155748),(1529,1135006070466060309),(1531,1008905279020638229),(1532,9298194932881452474438),(1537,1008905278819311668),(1540,12483698857),(1541,837762450564874376),(1542,140202765942880),(1545,125906699329705),(1546,1564844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753601 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c025804d0af9 0xa34500404b9002 0xd9c24b404d88b2 0x1c3ef46c186ca) (w 0x1b1e0ad896a8d87 0x5cc30880270acd 0x9e17c8299052a 0x1b5e00180091029)) (q (w 0xa0e16389270505 0x1b863e480090b6d 0x5dc480821f039d 0xb8e171850882ef) (w 0x229a284c4c70ce1 0x112423346ed880e 0x1bd649484668de3 0x1c1e2bc8adb0aed))) (q (q (w 0x1bd2389c4d71245 0x139417386f581d2 0x1cce0898b7e8e33 0x195a046c43d0119) (w 0xe3a21ec2850c6a 0x3a418a4657880e 0x37c07686ba8ee3 0x1fc627c89888f5f)) (q (w 0x1fd6514872b0e0d 0x3e2400c63b08ed 0xa143174809851e 0xc140738956903b) (w 0x13e080804e907b 0x2c02430c1510eb5 0x10dc1de486b8c76 0x272c03289aa886f)))) (q (q (q (w 0x2b5a43ec2850582 0x2792449c5410fd2 0x11456548a192aa 0x2d041bc8b449177) (w 0x230e0858a4c917b 0x223c2748a3b10ce 0x47a46ec4a308a2 0xd260a9834914e2)) (q (w 0x18b427a830510ad 0xa6445b87670192 0x18b606c84a308a2 0x3d43b3839d0691) (w 0x237441d862d0fae 0xde4251863702e6 0xfc02080d90822 0xe844c243499042))) (q (q (w 0x13bc27480188743 0x230c2dd862d9176 0x2fba46ec4510942 0x2cac3eb48e3860a) (w 0x245446e883b0202 0x237646e883b0f7e 0x1efc241800f0341 0x238c42b491b8692)) (q (w 0x22ec23e84c70c66 0x104022845102e6 0x24860a9812491c7 0x24543eb84a311c5) (w 0x20841a487bf1236 0x18b4289849891c7 0xe8a316c4a108a2 0x3d451d87670a26))))) (q (q (q (q (w 0x200423e84ef09d2 0x114431681a10c76 0x26d442641a18942 0x21140b985150ef2) (w 0x1141b584a10f7e 0x2374471883b0342 0x12620d0c8210692 0x2b0c46043a38972)) (q (w 0x5cc440862d909a 0x230c1b5884508a2 0x50405b48dd808a 0x128c46e40b38166) (w 0x21120a0c8210692 0x3245cf462d8c5a 0x28ec3b381190972 0x10d401b805b03b6))) (q (q (w 0x1c5c1dc83bf085a 0x2b0c2518a850736 0xe8c23c41198b26 0x48c092810101b2) (w 0x10d451d883b02ba 0x11441dc842d0876 0x8344658ba08747 0x237631d8aba9197)) (q (w 0xe6c1d788cb0346 0x1f43c587670746 0x114403680370106 0xb1435643a38b5e) (w 0x23740d1822903ee 0x2fba1d7c1a50ece 0x1f5c263872305de 0x8c0c788bb06e2)))) (q (q (q (w 0xcc41f78241075e 0x215c2ac85570afa 0x2eb451d8541127e 0xe6c1ce8435109a) (w 0xf0c5bc8387072a 0x214c2d783a3077e 0x464422845102e6 0x20841a481a10282)) (q (w 0x50618282988233 0x15f4198824107bd 0x128c08c41a18a82 0x87c1a841199042) (w 0x63c0024241844e 0x47c06d8a8685df 0xe8e355883a8693 0xf6c2e2834902a6))) (q (q (w 0x5cc426862d1202 0x215c17787bf0202 0x46441788210012 0x249c4f542ef908a) (w 0xb041428ad1000a 0xbbe410863b05de 0xbbe177819b0009 0x5021a4c5450b19)) (q (w 0xebe0b9814181ce 0x1f5c417800910ae 0x46441082ef07bf 0xbbc53d83de85df) (w 0x2372177c1191042 0x129c5bc43df88aa 0x1e4417385088c5b 0x22ee17f88568a13)))))) (q (q (q (q (q (w 0x155616180f50aa9 0x1554161800511e5 0x6240c787d70c76 0x2fb413048cb8fae) (w 0x1bdc35d8705020a 0xd441a6823b0dfe 0x101c256874a91bb 0x57c08b8863091e)) (q (w 0x2fbc07588dd022f 0xbe413f827d0532 0x203c42987bf1196 0x1904004885702e6) (w 0x1d2e30b87ed105e 0xdc411f82d31795 0x232e0e7834b14ba 0x1c7435c82810d5d))) (q (q (w 0xc4555428186e2 0x203c429828100ea 0x464417864100a6 0x185c17787ed02e6) (w 0x156442988cb04ae 0xbbc3f6859b0c2a 0x17143a582ff02e6 0x208400488570b8e)) (q (w 0xbbc3f68119105e 0xb4c11f813a8503 0x5cc42981cf178a 0x2bf41bc8136847f) (w 0x2d6a357c1bf0c6e 0x1d4c35c82ed05a6 0x2442b88530b96 0x1fb408c882f1042)))) (q (q (q (w 0x123a176c28105de 0x16a4081838d145a 0xd1c37c8379087e 0x297c33786fb05f2) (w 0x95c3c582ed07e6 0x215c429823f04be 0x46441786410012 0x185c30882ef0fda)) (q (w 0x170c14088450d5e 0x1e8c41d423f9042 0x9040ea815f00da 0x5cc357823f04b6) (w 0x170c17787ed1042 0x45a11fc281108a 0x8ec09d41178c2e 0x45c1208351069a))) (q (q (w 0x9f414c8bef07e6 0x1efc0c887d705f2 0x214c1408845047e 0x2084004885702e6) (w 0x1fb408c882f0c82 0x215c308879705de 0x46441788210012 0x22ea08bc2ef0fda)) (q (w 0x20bc17787ed0012 0x1fb44ba88210232 0x1abc373423f85de 0x100c21342818f7e) (w 0x14a176c5370a66 0x1ce435985cb12b2 0x15040368afe80a7 0x25644f08619016e))))) (q (q (q (q (w 0x28143ab85cb0a92 0x5cc06c80530dde 0x14e35a86cb1446 0x40c22680db018d) (w 0x594220879500a6 0x137c2e1883b0502 0x2f2416a84c707e6 0x1e2c09d8a5f0c9e)) (q (w 0x1efc12f825b0cea 0x95431d880f10a6 0xbfc0a8834d0476 0x215c0b98b6d0fae) (w 0xb5a029c0090c82 0x155400287670252 0xb0c0c4818f07ee 0xbfc1a6831900a6))) (q (q (w 0x1f5c31d823f02a2 0xbbc3f6811716da 0x20bc004885702e6 0x2d8a029c8210232) (w 0x45e12f80c785fe 0x173208cc50f16e9 0x3d423d41298736 0x2f3a11fc63b08aa)) (q (w 0x11ac54d807107e2 0x47c33a8125027a 0x86c14c413d81d2 0x1b5429b4281843a) (w 0x29c3e442d589ae 0xe5400c42d78736 0xfe455942ef8dba 0x2aca1f8c4b90826)))) (q (q (q (w 0xbbc24d43f789d2 0x114451a8a470a3a 0x42c36044418226 0x3e2085c7790222) (w 0x4343b740f9802a 0x155601c876e8223 0x1c3c51384230a5d 0x108e2e587530eae)) (q (w 0x4a417283751565 0xfda1d0c4510742 0x18dc2088935111e 0x128422883a115a6) (w 0x126425f862e8743 0x4da066c0c9019a 0xfc41dc43f78ba2 0x1dd21f8c7170736))) (q (q (w 0x131c210843f162a 0x57409246af8822 0x1b404187750d67 0xfc06c86af0786) (w 0x1f3c2cc87a906f2 0x164c1bc841107e2 0x1dd40ae812287e3 0x4044a2806d0106)) (q (w 0x2aca357c4511102 0x1abc21a84130a3a 0xfc4569874f0e2e 0xe843e543f18946) (w 0x95430243a187e2 0x1f2400387c687e3 0xd5e0c983568827 0x10ae21582e51565))))))) (q (q (q (q (q (q (w 0x1f02357c3f909ed 0x174c09b46c18f76 0x1b7627286f48d97 0x34443746f585fe) (w 0xe843e3856f0a92 0x34637082e50f96 0x136449d85030d09 0x1f343e886a50f96)) (q (w 0x5441d087c701d2 0x1c7634c87d70dc2 0x23aa39cc1531221 0x584504471d8e3a) (w 0x1f04210843f0eea 0x1f1c35287cb0d4e 0x103a0b0c6e10742 0x44c0a582030256))) (q (q (w 0x1ea425884570a3a 0x17d42cc8251049e 0x1a641ec80d10f9e 0x1c742e781610c0a) (w 0x21d2068c5930dc2 0x8043b781d903d6 0x80c3148459118a 0x1b842e784b10226)) (q (w 0x1f3c2cc87a90e3a 0x2acc20d8485083a 0x58430280d105de 0x164c370871d0b9e) (w 0x93412780be81a3 0x229431585450bea 0x58430280d107a2 0x173c31885930d32)))) (q (q (q (w 0x2aca068c6e10e3a 0x1f3a095c51d0a42 0x1ea448185990a8a 0xa2c0ef414b8b26) (w 0x52c1368c0902c3 0x1c7431885cf01a2 0x24d443640d18dc2 0x5c20a5c6e10822)) (q (w 0xc643eb868717aa 0x57c5aa86990a66 0x5c631f85cf0c62 0x5c43e585bb063d) (w 0x1ea412a86e1098e 0x1f3c314862b0592 0x16a431889030a8a 0x34435387c10b9e))) (q (q (w 0x19f429c87ca82e3 0x240c31181710d4a 0x9542d485cf0c62 0x1b820b8c6a70f82) (w 0x5c4604826d02c2 0x1a940ac87ca82c3 0x1a943e5893b02e3 0x80a0ecc14b0f8e)) (q (w 0xc41ad41df8886 0x119423383e50063 0x13e43e8852b03be 0x28543708a090a06) (w 0x1f1c3528c028403 0x14fc47b42518296 0x18142ee85770c26 0x1f3c12885370842))))) (q (q (q (q (w 0x764100838705ae 0x5c434c87d70c7a 0x173c318854901a2 0x58435287cb0b52) (w 0x52e475814b0f8e 0x2c820b0c0e90d61 0x294c463417190da 0x28840ab842483b3)) (q (w 0x11dc0ec82ee8403 0x1f1c4518451146a 0x3f40ecc6e1073a 0x1f1c26c877081fb) (w 0x1f4407e80a504a3 0x1f1a07ec6e11442 0x1f44263886d0ee2 0x3f4251825085af))) (q (q (w 0x55c3e8820105ae 0x177c1ca84f91442 0x11fc370839b0f9e 0x52c3e680d10662) (w 0xe6c3e7863f070e 0x76405240fd8dc2 0x14cc3e384c70946 0x1b8451081571276)) (q (w 0x1f2c40287c682af 0x55c0958515146a 0x3f63ba86e101fa 0xbbc0abc11316e9) (w 0x2fa0ecc6e10baa 0x9c410b83330516 0x29fc504420184d2 0x12ac3e3836d02be)))) (q (q (q (w 0x76455f82ef0946 0x1f443e185c30baa 0x1f042ef80fd0136 0xcc434c87d70d4e) (w 0xe1c0a587cd1442 0xe6c3e780d10c7e 0x55c37041d98dc2 0x14dc50a8a7e82af)) (q (w 0xff405b84c7029a 0xf8c51a80890f8e 0x2ea43b7815705de 0x18141d883b50756) (w 0x1f443e1820103b2 0x3f421f809b073a 0x177c2a0857d034a 0xcc42ee86990fae))) (q (q (w 0xe1c0a587cd1442 0xe6c3e780d10c7e 0x27d40f940898dc2 0x26e04182750b5e) (w 0x150404d81a5138d 0x16bc04183c306d6 0xe1c0a587cd01a2 0x3f421f839b0f9e)) (q (w 0x26e37080890926 0x22205bc5150f95 0x58207ec6e10256 0x28d43e383d5132e) (w 0x177c0d480fd07c6 0x1a643eb81ab0afa 0x18fc1c380d10fa2 0x1f341cd87cf0a82)))))) (q (q (q (q (q (w 0x26c3d486e10296 0x2263708089016e 0x26e24e88950221 0x2c3c51040b78a3a) (w 0x228c228817081fb 0x3f637080fd0f8e 0x2acc51a8b0f0f8d 0x22437080fd016e)) (q (w 0x54c51040b79442 0x128c3e3893b01fb 0x2de51086e1016e 0x22405b84570491) (w 0x136434241118dc2 0x28d43e380e902af 0x140c07e81111566 0x1b843e8847f016e))) (q (q (w 0x2de510814b0f9a 0x1f44074815302ad 0x22412486e081fb 0x128c5de809a8223) (w 0x14cc26380fd0f8e 0x1f34217877502ba 0x52c21683ff0112 0x22651086e1016e)) (q (w 0x1ca4388815307cd 0x1f3c30686510e0e 0x2242ee85e90d12 0x34424187d10f86) (w 0x1a643eb863d07fe 0x44451086e1016e 0x22605b86e10a42 0xffc0a580fd0f99)))) (q (q (q (w 0x288437084510f8e 0x1212044c089016e 0x1574346409b8b3a 0xa3408682ba816f) (w 0x1f41cc84cc81a3 0x44604487d481fb 0x2aca0a5c4f916ad 0x1f2c289815789de)) (q (w 0x4aa0a5c4b90296 0x28c20a5c14b113e 0x28c20a5c14b08a2 0x1f2c0a9853309f2) (w 0x58622884c709de 0x114424c84f908c1 0x114444281110f96 0x58421c81e082e3))) (q (q (w 0x5c408080d9112e 0x2c8c3e541618296 0x3640b8810102c2 0x6c07c41618296) (w 0x47c08089668037 0x4ac0a9814b01b2 0x144c55940f982c2 0x1f2c0b085bf0a1e)) (q (w 0x8741a740f981f2 0x3e625180f88257 0x2aba0a5c4df0221 0x13a40ab41619152) (w 0xdec3398a8482af 0x1c24025893682e3 0x121a0d5c63f0a82 0x8ac12341d98802))))) (q (q (q (q (w 0x19042eb41e185b2 0x87601583708403 0x8ae40580090fdd 0x2eea123c39f11b5) (w 0x167c31c8545032e 0xa9415886be8493 0x93c15f4251850a 0x7a127c1b91306)) (q (w 0x1634134c41713ae 0x9d622d86390a8a 0xa1416c82af0549 0xfec47e801e855f) (w 0xa6c158c5690aca 0x18e42a280d50556 0x34c22c84550c4a 0x9d42c540d588b6))) (q (q (w 0x151406780d5055e 0x9a42c540d58c72 0x35431786610b1a 0x9a631c8545050a) (w 0x324155829d0561 0x198416f826904a2 0x35431782e105b6 0x35631c82850a8a)) (q (w 0x85a128c2ff0fb9 0x6e606a81b90492 0xaec10b829d1775 0x18e414280c9049e) (w 0x6e62a281b901aa 0x65c2b282330551 0x42412742338c72 0x3540dc8233042e)))) (q (q (q (w 0x91a06ac2850a8a 0xdf41b241b98a8a 0x15142c585890376 0x17dc2b1423381aa) (w 0x18e42a281b906c6 0x15141be823301aa 0x8ce1d288da8373 0x9262e184e511fd)) (q (w 0x18e40cd83810ad5 0x6e62cf81b8849f 0x285a134c2570275 0x18e41948927032e) (w 0xa6e08a89b684eb 0xabe31b82f50ac5 0x1f1a158c03d07f9 0x11f216bc7d5158e))) (q (q (w 0xb4216cc4530036 0x22d216dc4e909de 0xde436542df8516 0x10d41e142e18c6e) (w 0xfa445342f586ea 0xd441a686710476 0x161218fcb1914be 0x1e5435a433381ce)) (q (w 0xfcc46b436d8cea 0x18f4432866d062e 0x192c33784ad0c96 0xc5e44d89a9081a) (w 0xe06311865f0de5 0xe562e785a91091 0x1a5a1d0c6371639 0xe96324860d134e)))))))) (q (q (q (q (q (q (q (w 0xeae58282431105 0x22b21d8c5190c01 0x14542df43b58c76 0xfee195851087ab) (w 0x2320a1c30d0285 0x1294094408d82ca 0x9d619582748253 0x23921fec4330855)) (q (w 0x165c0bb441b8b6a 0x76632381d882ef 0xdba06ec0dd0ae1 0x19141a1436f8c8a) (w 0x109652a86788687 0xc7a025c5950095 0x16540d5431f94aa 0x212c2ca88428357))) (q (q (w 0xca444e80ae8857 0x2be0da8047064e 0x2bc19782751585 0x170c5b843278b26) (w 0xdac2318b7b17de 0x4743f5443385f2 0x1744158830e8873 0x119c52a80308563)) (q (w 0x16cc108403188ca 0xfde1bb83f68423 0x1faa22dc5991095 0x11f60018463937e) (w 0x4141f6802b179d 0x119c23481250206 0x111407481511382 0xcec3cc447f88fa)))) (q (q (q (w 0x2b1c2a4847e890b 0x4841b58a2a88ff 0xe1c00385931162 0x2b1c2154487933a) (w 0x124e23f8003000e 0x12c6421859b0f79 0x11f619f8ac708f9 0x1c0018ac70961)) (q (w 0x2aa4243447f88fe 0x117c074811d05ae 0x2b1c3f581b50006 0x11f4249843b0006) (w 0xddc2f542d788fe 0x15bc094809b05ca 0x1934256866e88fb 0x121e001881688ff))) (q (q (w 0x86c2ab4493904a 0x12b616087a48437 0x143e3ee82d70fbd 0x144600180091031) (w 0x209a289c4b305c5 0x10244c445118a22 0x100c4c44519880e 0x2f4c10b4405880a)) (q (w 0x14e608a82be8a57 0x14ae315828b0a55 0x15763de80090f61 0x15ae22984e911cd) (w 0x644184889d03e1 0x5743c44309858e 0x165e27582bc8ae3 0x135435a8bb30901))))) (q (q (q (q (w 0x40c082806d0056 0xdac08f812508ce 0x1114405884f1162 0x120c22f84a90b26) (w 0xb5c41c8641000e 0x10042648ac88903 0x14d442e853300aa 0x202c427848907ce)) (q (w 0x3b416b8839088a 0x7b44a8859080ab 0x13ec3c28641088a 0x3b406f805509fe) (w 0x1114405884f0902 0x54c32082d71072 0xd6a02ac2d71072 0x64c0fc435b87ca))) (q (q (w 0x10de1bb84368803 0x6f657c8a250379 0x19dc03f81b90339 0x166442584b105c2) (w 0xab41d044818f7a 0x40460a85bd0ef6 0x12ec0a980e7023e 0x1f540ce80410f22)) (q (w 0xe5c5a684530372 0xfdc240829f077a 0x18dc33b837905c2 0x166c258859308be) (w 0x1ef421f85991096 0x115c28e8202853f 0xe6c21b8b4d08af 0x2fcc49044378136)))) (q (q (q (w 0x1ec03f876101aa 0x11f441c843700da 0xa7c40f8055105a 0x1ef42cc884b0b26) (w 0x114c1d040d58962 0x85c5a6828b0cc2 0xb842a2899311fa 0x207c14fc63707ee)) (q (w 0x1ef42cc884b00aa 0x1b1221bc5930962 0xa7c40f81b917e6 0x10dc416847d1072) (w 0x166442580d50f12 0x3563de85930962 0xaea14fc98f142d 0x136440f4437850a))) (q (q (w 0x12062ca8abe88fb 0x293a258c1b9104d 0x11140af846507ca 0x1f1c3e485b700aa) (w 0x1f443ca8a808993 0x37c264815f0f86 0x1f1c222846701da 0x26bc09244c98f92)) (q (w 0x96c54a4591823e 0x16de17f831e8b3f 0x14cc29b840309f6 0x171c23880a88b77) (w 0x16f628083aa88e3 0x13222dfc70f13d9 0x293a264c45f09ae 0x19141e445d582be)))))) (q (q (q (q (q (w 0x9c40b645d7891e 0x2d1401b88d482db 0x90405442718c52 0x192c31e80b68bd7) (w 0x113c39887630a02 0x18f42b787c30fa2 0x1f5426d84cb0c96 0x54c280893d014e)) (q (w 0xa340e646018fae 0x1b240dd82b90d76 0x1aac3e0812f0592 0x239c3e6874f08e2) (w 0x73618c87c30fa2 0x16940da856d057d 0x184c0808105039a 0xc642ee848b0886))) (q (q (w 0x2c1444185191532 0x29c3ea863d071a 0x1f1c1ff81570a0e 0xbfc054410585ae) (w 0x1f0436487310b8a 0x1a2c10c87cd0d56 0x177410b852b0236 0x18ac145856d03f6)) (q (w 0x18f43e187d10c42 0x6d42d281050c96 0x11da0e6c0a70faa 0x175c253837b0886) (w 0xb408081090ede 0x17743458319057e 0x18f4406858b070e 0x6d42d282d70f8e)))) (q (q (q (w 0x60c1f6855a83f7 0x1b942e280230cd6 0x1bec5ce81090ede 0xc6c18e82bf005a) (w 0xbf43e187d10632 0x2d743e041838c96 0x7ec29f81830a33 0x243c0e681b5037e)) (q (w 0x18f408287cd05fa 0x1f54325856f0f82 0x184c4b4455b814e 0x1a2c18c8183057e) (w 0x20342c583870bba 0xbf4487855b0c3a 0x192c31e856f0f9a 0x6d42d281bf020a))) (q (q (w 0x1f040e680a70faa 0x18dc2a281fa820b 0xb5c3e3864b020a 0x1aac0e680a70faa) (w 0x60e35587ca820b 0x54433a879504b1 0x7363e187d105fe 0x1f0405387d50f52)) (q (w 0x4163e581050306 0x7340c1c6ab0f81 0x168c1cb88b90f52 0x55c2f480a70faa) (w 0x1f2c16b87c7020a 0x22e2082c7d70c02 0x29da0abc5a50736 0x2241cd87d50fe2))))) (q (q (q (q (w 0x6d40ab85dd0226 0x188429541578b4a 0x4140ab87c8839b 0x94c3e641578fae) (w 0xd540cc891e83f7 0x187c22c85d10ede 0x26c22b82031566 0x13e42a2859d0466)) (q (w 0x161c04487d51312 0x1f242ee87cd03f6 0x26e0ab87d7020a 0x25a0abc2cf0df1) (w 0x4143e487cd0136 0x186406f8156812f 0x152c101844308ce 0x24f447f84f91452))) (q (q (w 0x4a43e584d703d2 0x192c3e187d106d6 0x3e43e3863d10be 0x135c0ef84648137) (w 0x15520abc0f90f8e 0x12941fe898d112a 0x15520abc1570f96 0x66625283fd131a)) (q (w 0x6ec0cc82dd0f95 0x13e444185dd0b1e 0xe6c2d1809b02ae 0x1f2407c87c70c7a) (w 0x1f5c08280970222 0xa340848b7e812f 0x2dfa04dc1b5012e 0x6d42d382470c56)))) (q (q (q (w 0x302a082c10f012e 0x4143b7818b0102 0x26e0da820f0136 0x12541c3848b0f91) (w 0xe0455788b909f2 0x169c11682bf0202 0x25c04d833b036a 0x1f2a04dc0970bce)) (q (w 0x1a5c34f84f90e6e 0x168c2f385890c46 0x41604b86e10faa 0x55e3ca815f14d9) (w 0x10fc30285c30e91 0x25dc3ba82550e7e 0x1f0c3e886bb022e 0x1b843ea85a30bce))) (q (q (w 0x66604d87a9012e 0x1dbc0e8828d17a9 0x664011807502fa 0xe1c1cf8a8302ae) (w 0xcfc04b82c9020a 0x1f2432087a90b36 0x2bcc34b41058136 0x1f020abc6250886)) (q (w 0x41604b81050d42 0x23d20ccc6a1012d 0x18dc0e8c217120e 0x1f2c26487c705c2) (w 0x179c1c381570d3e 0x25c2c982cd0be6 0x4143e685450f52 0x1f5432081990f82))))))) (q (q (q (q (q (q (w 0x26e04d87c90dc2 0xe1c0ab82e103a1 0x179c2ce82cd1306 0x1f243208545012e) (w 0x1f3404d84130c6e 0x135c474409b820a 0x1a5c34f86490f96 0x1a843ea87c10a46)) (q (w 0x26c04b85e70d32 0x41407c87c6820b 0x25e04b833d0136 0x242a04dc6f50221) (w 0xc6c18e821f173a 0x1f0c3e8851912ee 0x134c273864b067e 0x1f3c17f88650152))) (q (q (w 0x1b843ea87c9012e 0x41604d87c701f2 0x57c3e185b70d81 0x13fc19f80890faa) (w 0x1f5c52587c909f6 0x52c3e5809b0f8e 0x1f5439b87cb020a 0x14da04dc7cb0112)) (q (w 0x44626f82ff063e 0x26e04d81050791 0x136c29783e90cd5 0x10fc04184cc820b) (w 0x77e35087d68333 0x24f404d87c10a02 0xb743e3414b8296 0x1f540a587c901f2)))) (q (q (q (w 0x12c4cb41fb8112 0x1c1c4cd82cf0c32 0x1cac2ca854115d2 0x89c53f8a290846) (w 0x140c32588ff0cde 0x1b5426b863f09fa 0x7ec0a981df149e 0x52c3e480f90f8e)) (q (w 0x25c3e787c30fa2 0x2243ea809b0f82 0xfec0e682b88113 0x3e60408400812f) (w 0x2243e5809b0305 0x26e0ac81108113 0x11fc29b84030221 0x16120c1c2ff0297))) (q (q (w 0x18fc25841cd81d2 0x7ee493808883bf 0x28ba107c3ed1225 0x18ec4938283076a) (w 0xca42cb422d858e 0x18ec14284c30286 0x8b20a1c009058e 0x240a181af0366)) (q (w 0x15ac55183ba8287 0x76453f422d894e 0x1dc29a8a1307ce 0x20e42808153024a) (w 0x213c0cb89cf045a 0xa7c3de80d51016 0x21f442b8a8901b2 0x6ec425805d00d2))))) (q (q (q (q (w 0xa1431d89eb0ec2 0x8b61608927076a 0x58c0b386c50f11 0x8b40cf8229147a) (w 0x36414f87bd067e 0xa1431d89eb1512 0x27720b3c2c1124e 0x249c4f5816709d6)) (q (w 0x59e14282c10c76 0x2c42114c2850959 0x91e275822d82c6 0x15340b184a70125) (w 0x13ac3de80770f12 0x1b419582c10ec2 0x24c11687888127 0x5cc2bd806d00ee))) (q (q (w 0x92c0db80d50f7a 0x3d45174093848a 0x24c12389ca845b 0x1e2403682450496) (w 0xa9c0b9857b00ee 0x18ec14281b7045a 0x8a43de82c101aa 0x24e2418167041a)) (q (w 0x3c02289871071 0x2a9411681b1054e 0x20b4142863b022a 0x25942508838808b) (w 0x23cc13a822d001e 0x11440228a3f0576 0xb041428093105a 0x121a022c7bd0c76)))) (q (q (q (w 0x5c41df40938012 0x2240dc87e282cf 0x8a64088088836f 0x11ec23c8453154d) (w 0xa0e396838e848f 0xa7e4168055103d 0x502140c28114f9 0x131c45042c782f6)) (q (w 0xc7e1f78adc859f 0x131c33487db08f1 0xd56277889e8657 0x14da1c0c3990771) (w 0x27e434243998806 0xb5616a82ec8793 0x2552184cb8d0611 0xfb65a3830509be))) (q (q (w 0x11021fdc50108c1 0x2ec10343fd8946 0x1f4c36287950a66 0x209a05dc15d0d26) (w 0xc3a200c6410c7e 0x3bc35b4413875e 0x20bc16b88208847 0x170c1b58b708883)) (q (w 0x19cc1b283b888af 0xbba232c115021a 0x1294086898d0232 0xd562538354890f) (w 0x122e41382d71031 0x22224ac2c51199 0x89414c44a1941e 0x130e18180a90963)))))) (q (q (q (q (q (w 0x1fd2184c3091825 0x1a4418382f31336 0x15042ca853710ca 0x18f43f98827104a) (w 0x140c27e85010c96 0x16bc0578309141e 0x140400581530582 0x109c52c85ca8993)) (q (w 0x14dc362842787d2 0xc1c54480d911fe 0x19bc2a4863905ce 0x140c2648b13001e) (w 0x2240a9893d0a02 0x132626f864b0cfe 0x20b414f81430089 0x2242648a0f008b))) (q (q (w 0x132650788228287 0x19bc1bd80f71345 0x192c1738995102a 0x13cc0578898899b) (w 0x18ec40a80070b26 0x27aa057c2c10c72 0x2bc14282c1099a 0x26542a68814899b)) (q (w 0x32415282e70026 0xa1416084cd0eda 0x23443c844cd815e 0xa9c1738013033e) (w 0x1db406980c9076a 0xa1425680650582 0xa1c2df85588027 0x20cc27384d30a82)))) (q (q (q (w 0x20c44d2886502e6 0xb9c49384f3054e 0x27ac3c980f70362 0x12a422f80130046) (w 0xb0424180af099a 0x40432588350fee 0xa1425680650652 0x9cc2d78ae68027)) (q (w 0x4e00984c880cb 0xec40a82490469 0x6544f582a10c76 0x4c137830d03ba) (w 0x1e42009c2850582 0x4c044403b898e 0x1aac0a1883914f6 0x1a8441d40138112))) (q (q (w 0x1c442e486f6815f 0x15f420485e50eba 0x2984306864d0af2 0x2eb426f86710cde) (w 0x203c57e8857109a 0x26940d786a110a6 0x6944938329046e 0xb9c05782850582)) (q (w 0xa1418684ad061a 0xb0419386e681a7 0x18ec50b414384ea 0x2bf20cac82100a6) (w 0x67e2c98ac30612 0x67c02381b90dcd 0x1943df40478286 0x27ac4d88639001e))))) (q (q (q (q (w 0x20bc1968a3f1186 0xb040ca8047000e 0x1aac06980af050a 0x1a9c04480130d42) (w 0x11e36b88228027 0xf22032c1070241 0x24c41240af89b2 0x23041f7821c8127)) (q (w 0x136c05640d392e2 0x41e3088aec815b 0xcaa090c0031045 0x5ec4f787c501b2) (w 0x65608382948287 0x2220b7c2cf02dd 0x1194440400f801e 0x44623f8110833f))) (q (q (w 0x6c614480f50551 0x205210ec4fb10fd 0xe5c4fb41218242 0xe64f88038846b) (w 0x1eac11bc2ff0f79 0x9be17f87de8493 0x9d63ee80030fbd 0x2ba0fec1fd0245)) (q (w 0x11145b940af82a6 0xb06179899a850f 0x2422031c063074d 0x154401842cf8c92) (w 0xc622287270cd6 0xc52184c9eb0111 0x3a444684d91116 0xfb43da43278f72)))) (q (q (q (w 0xcae33380130d56 0x153a1e4c5a316d5 0xb61cf802d0376 0x1b22204c27b168d) (w 0xa2404444658bd6 0x213c004881a8513 0x544073822288ff 0x7cc14e81f68447)) (q (w 0x6260c480888993 0x222151c2a30111 0xaac04442a7854e 0xa9615280888557) (w 0x222186c30d0111 0xa8404442a98552 0x3d607a80888543 0x22207bc0f70111))) (q (q (w 0x18d4044429d853a 0x13ce31d8088899b 0x22228cc6390111 0xb0c044418f831e) (w 0xa1614280888587 0x2220c8c1910111 0x66c0444197832e 0xb2614782c88337)) (q (w 0x68a0cec28f0339 0xa3c18941a3851e 0xc4618880888627 0x222295c9190111) (w 0x25b4044452f91e6 0x153647080888a97 0x2222a7c9bb0111 0x21a4044455194d2))))))))) (q (q (q (q (q (q (q (q (w 0x156652b80888aab 0x2222adc28f1689 0x1a04044456d9156 0x16165c880888af7) (w 0x2222c3c9b90111 0x22bc044458b9782 0x165e5e180888b1f 0x2fda2cecbaf0111)) (q (w 0x5fc04445a7851e 0x16de609808882ff 0x29a1bec37d0111 0xa3c4bd40a7851e) (w 0x8fe11f80888b7f 0x2222e4c8010111 0xf7c04445d7903a 0xed61da808887bf))) (q (q (w 0x22201ec28f0079 0x21ac04445e590fa 0x10f621e80888bd7 0x2fca108c28f0421) (w 0xa3c1584601851e 0x93e12780888563 0x6a16cc28f05b1 0x6e4044401b851e)) (q (w 0x12b625680888373 0x9c221bc4370111 0x77c0444271851e 0x116022808883bf) (w 0x2220d8c1b10111 0x8b404440ab8156 0xa3e14788bc845b 0x24ba044c4c90111)))) (q (q (q (w 0xb8a015c02b0052 0x192c345885b081a 0x3cc267829885c7 0x43c08487688993) (w 0x18763098578899f 0x1e1a30fc2e70551 0x56459a46078c0e 0x2861f380a08c43)) (q (w 0x6231ac0db11b1 0x201c01b830f0232 0x2343be4639894a 0x18ee4328117098e) (w 0x86a323c4e711fd 0x2e043f5421b843e 0x15600180548cbf 0x28e2330c1b9001d))) (q (q (w 0x25ba274c4ef09d2 0x199e28a839b094a 0x19e61bb85d11515 0x229a118c2310339) (w 0x6442b34681889e 0x10cc58645ad8b5a 0x10ce26b890d05f2 0xfaa342cc150579)) (q (w 0xfb441643eb84de 0x1a4635087de8d0f 0x442358c2f70fbd 0x1ed4124853309fe) (w 0x53403141118f66 0x173c15740638a6e 0x1e22157c4f701e2 0xccc3c046bf8666))))) (q (q (q (q (w 0x1b41f686be8d83 0x10b415784ed0d82 0x1b41fc843b087e 0x16a41bc83bf0772) (w 0x28d449f82ae87f3 0x1afe49a85a906f2 0x16a41bc80e7119d 0x13c402346c1898e)) (q (w 0xe9c1d7867689e3 0x13c41fc88391342 0x14ec0a243af8d82 0xdc00f836489e3) (w 0x14ee2a2867711fa 0x2d9406580c909e1 0xe9c20c8af106ca 0x1e8c2b584ef0a76))) (q (q (w 0x2d02065c3f9075e 0xde4040803504e2 0xebc3d180cb04e3 0x104c27b40cb8b52) (w 0x9c42df8a470972 0x1afc41c803f0b52 0x9c636080cb07aa 0xebe01f80c9148d)) (q (w 0xf7402085fb0acd 0xf0c35784b9075e 0xfc1ea86bf04e2 0xfe2d483790196) (w 0x32e1e883f7074d 0x1f433c87a309ed 0x2d04499828f0c52 0xfc00a801b05b2)))) (q (q (q (w 0x6e2d483790c6e 0x18a422a894f1011 0x18dc00d847708f2 0x3f200dc5a906f2) (w 0x4c42ad8367085a 0xfe2d4837908aa 0x3f600e842d0701 0xee42e4843b055d)) (q (w 0xd941e983d706ce 0xde400d83df0b52 0x3f421a83e084e3 0xdf4314855481fb) (w 0xde407e8270851f 0x3f62d4801b051e 0x9c63c088770f69 0x15ac1ec842100c6))) (q (q (w 0x12f42638b4101b2 0x2d3c2a283e1087e 0xf7c2d4828f07ba 0xde400d85c90972) (w 0x222031c0fd08a6 0x1a403185ad0bfe 0xa3c1ee83e100be 0x3f42298b4107be)) (q (w 0x17e1bc85a90036 0x364092814d0289 0x2d042e484b9097a 0x16402d806d08a6) (w 0x3f41ee805f077e 0x6c1ef85a9051e 0x2c9c138405986f2 0x10fc02c88d50322)))))) (q (q (q (q (q (w 0x36426383e10842 0x114c1ee8b410b92 0xf7c14780fd0ad6 0x6e2d483790036) (w 0x1e2402ccb610f79 0x114c3c880d907da 0x10fc5938153098e 0x8c42b1405f8842)) (q (w 0x17c2c180f111aa 0x10d42d483790c6e 0x137c5a6405f885a 0x162031c42d086a) (w 0x17ac06c8b1f09be 0x131c0a9805f00c6 0x10fc2108379164e 0x574535879080b3))) (q (q (w 0x1dfc314807709da 0x242b187b3096a 0xde431b80590b9e 0x10fc00d84a30b52) (w 0xea02cc42d086a 0xbe40138bef01b2 0x1084058403b86f2 0x240ae877e80bf)) (q (w 0x75c2b140638ae2 0x18dc2e789390b5a 0x16b207ec5a906f2 0x1a843f580790bf6) (w 0x3f4416850110ae 0x152429b8535098e 0xde402c81bf0842 0x128c21f805f00c6)))) (q (q (q (w 0x114c09840598036 0x3e4298405f88aa 0x9c3f08273119a 0xb143f040fd8b52) (w 0xde4073802701fa 0x11c41c83b70b52 0x6c25384a300b2 0x17fc16181f881fb)) (q (w 0xde407e81910b5a 0x3f600d83b70b52 0x1e0408b80130fc1 0x128c0238839087e) (w 0x6c25380590f6a 0x1e043da80770666 0x6c2538059087e 0x5cc16281f88263))) (q (q (w 0x9c3f082730282 0x129c2d4837901ce 0x170c28441458036 0x6442d680f50362) (w 0x20e41bc8637028a 0x3f41db84a3008e 0x10b402f80590262 0x16600d84a7086a)) (q (w 0x18440b98af70cd9 0xde41828b470282 0x11c41c80fd8b52 0x4c600d84a70946) (w 0x1f84044825512ed 0x1f41de817f00d2 0x1e442c580f50eda 0x6c25385a906f2))))) (q (q (q (q (w 0x11cc30f867080d3 0x16431b8069098e 0x129c25180471072 0xde42d685c30036) (w 0x4c40c888d50c56 0x105455740698b52 0x642044c5ed077a 0x235433c8357007e)) (q (w 0x18dc034862908a6 0x17dc4a040698b52 0x17402d82be828b 0x26410b405d877a) (w 0x17b4292841f066e 0x197433c8ba48133 0x1994302417f8c46 0xec418785d102e6))) (q (q (w 0xafa0d8c5a90d2e 0x6c42f781bd009e 0x1b41d9809902fe 0x1ed42d483790c6e) (w 0xa140dc801b094e 0x19c2c0404f8676 0x161c311861a80cf 0x17b41d281570d2e)) (q (w 0xe1c03383a715e2 0x2adc3f0804f077a 0x4c142833b1066 0x16a41bc86370372) (w 0x20e4411864100b2 0x129c03484a3008e 0x159a027c1310036 0x13c034c5d3032e)))) (q (q (q (w 0x13e1bc85a90262 0x128c02380130d59 0x6c253804f0262 0x20b435386b0809f) (w 0x55e29284b68263 0x251a01fc453007d 0x12f435081610626 0x5fe19d865d0972)) (q (w 0x1a1a0d8c69b0acd 0x170c30285dd01ae 0x15c20dec27311fe 0xdfc299814d0ca6) (w 0x9cc0de882d0a02 0x3e40028096837b 0x16a40de8329058a 0x13c02c801b0946))) (q (q (w 0x1a84139837917ca 0x2f6a002c6a7098e 0x24e400481730262 0x6c25183790cc6) (w 0x78c0f382b6812f 0x29fc037820681f3 0x48c4cf85330806 0x54c10e80dd0a6e)) (q (w 0x17b407883e30d0e 0x3e41af86050202 0x2734356833b02fe 0x159c315840102e6) (w 0x16a431b8563026e 0x131c02c84a70946 0x25c0ff837917ca 0x1600d8005009e))))))) (q (q (q (q (q (q (w 0x1e32037c4bb09ed 0x157c31b862f04f6 0x1744236817300de 0x6c2538097000a) (w 0x2241d9809881f3 0x226311817f01e2 0x14cc28083ed10ad 0x128c044868702a6)) (q (w 0x174407c88d5098e 0xde45f28097000a 0x13c02c801b0b52 0x17b42928aae800b) (w 0x19ec42b817f01e2 0x188c25183ed105a 0x24e446a85670ba6 0x13c2d48379061e))) (q (q (w 0x129c4d040898036 0xacc48e40978036 0x15141b783a1055a 0x641d384bb0d0e) (w 0x13c22f8053012e 0xdc1de80cb08da 0x128c02c85a906f2 0x2240ce80150036)) (q (w 0x1e2204bc637000a 0x4fc33587bd0d26 0xae42e185fd0202 0xb2431386490ac6) (w 0x10543508697096e 0xcec0bf8019082e 0xdc1de80cb012e 0xde431b819d002a)))) (q (q (q (w 0x13c02c84a30b52 0x22401e801b098e 0xb24585403d800a 0x17d204bc6a10d2a) (w 0x158c31580971342 0x83417085d31742 0x16a41bc8637007a 0x22400d8059094e)) (q (w 0xa4c2864005800a 0x128c22f80050d4e 0x1604481730036 0x15e40e785dd07e1) (w 0x133c60a812f034a 0x66c3d9853f0b32 0x24288856302e6 0x15ec35685cf1272))) (q (q (w 0x18dc10081b90026 0x11cc02c84a70946 0x16a400280690036 0x1cac212403d86f2) (w 0x17742bc8707034e 0x175a044c53f096e 0x13e40448563059e 0x57c29b85330806)) (q (w 0x1a4441688270b32 0x2260dc84010f66 0x129c31b806f0bad 0x1a64002801b08da) (w 0x13da037c5d1007a 0x129c0378623028a 0xf434c80690676 0xde42d4801b000a))))) (q (q (q (q (w 0x28b41d2406f8ba2 0x16640a9846109f2 0xbfc065c7ab0fca 0x3e626386710cd6) (w 0x100c1f484fb0e8d 0x56429b85331632 0x109a097c4c714aa 0x19d429b8ab10176)) (q (w 0x1664337822702a6 0x4bc3d587e50196 0x14fc2638a5501f2 0x13e4516870c8177) (w 0x212c0af853309d6 0x66c05d80d50fd6 0x1bc2b185670a7e 0x131c31b85490112))) (q (q (w 0x16a4034833b08da 0x128c0dc840106f2 0x4c0ff84730af6 0xf434c804f000a) (w 0x252002c01b00b2 0xb24078827702c6 0x188c32c81450f12 0x1ef446a85670d8a)) (q (w 0x13c2d48379033a 0xf634c84eb067a 0xf40df807914f1 0x36407e867f0a92) (w 0x58201ec01b0766 0x197428f84c5025a 0xf404c8b4c80df 0x1bc02c869901fa)))) (q (q (q (w 0xf6002801b08de 0xac41af80c90709 0x18dc01e8679061e 0xcf4002805906f2) (w 0x2bc42f684b6807b 0xc3c46a83bd0032 0x5402080350cee 0x16a41bc806f007a)) (q (w 0x11bc00280590946 0x2e8201ac33d0036 0x158c2b3862b012e 0x8345f282e10ba6) (w 0x1642d483790c6e 0x1a44013882c807b 0x128c2d48379006a 0xf434c80d90036))) (q (q (w 0xd6033805c804f 0xa5a01ec6b30041 0x1a1c1c3805d91a6 0x7ac0ed868480cf) (w 0x1640648067077a 0x5cc00d84a301b2 0x117c01380530b9e 0x158c2e9819d009e)) (q (w 0x16a446a804106f2 0x1b401e40678c6e 0x19c1b283bd0332 0x67402780d900b2) (w 0x18dc1bc85630ba6 0xf62d488d50082 0x20b401d84950fbd 0x1f41de838700ba)))))) (q (q (q (q (q (w 0x174c0ce803d0366 0x5cc02080530b9e 0x18dc22f88d50ac6 0x13c02c85a906f2) (w 0x128c013846f01b2 0xc94343403b8036 0x5cc00d84a3009e 0xec2af800506f2)) (q (w 0x2e841af819c807b 0x218c2ee83190202 0xf428086890d1a 0x1642d482970c22) (w 0x6c251820101b2 0x14c02081730076 0xf6027845f004e 0x5ac1f38a070a69))) (q (q (w 0xe340a98a13024a 0x305401a40418a02 0x10202ec369006b 0x215c42585010672) (w 0x80406c882d109e 0xf449c81ff07da 0xde4013803b0a8a 0x9e027801b0946)) (q (w 0xf3c05689990e01 0x166426584db0606 0x1ecc10988ff0152 0x23b4414882d104e) (w 0x105c557805303fe 0x10041de838715e2 0xffc47e8015006e 0x64c2e185cf0ba6)))) (q (q (q (w 0x1894221805f007e 0x1e4446a85630cf2 0x18dc22f8027173e 0x6c25185a906f2) (w 0x56002804f00b2 0xdf422a803506cd 0x1402c8b9f0f22 0xa141bc85a900d2)) (q (w 0x1ce41554005802a 0x16a4034829d182a 0x13c00280d906f2 0x17446a401b802a) (w 0x1407a80f70036 0x16400a8069050a 0x1642002c5a906f2 0x1ef200ac36d01b6))) (q (q (w 0x1eac0ac87ad0222 0x14a43de84df0f6a 0x9e02a855c8037 0x1eda01ac4650699) (w 0x131c195824910ca 0x9c0048165013a 0x15ca01dc3d50f66 0x1efc43284e709a6)) (q (w 0x31c1a6825d0d3e 0x1ee43d5824902aa 0x2419583ff0f5a 0x1dcc1ea87b3004e) (w 0x49c012403b8076 0x1b7c12e873d11ba 0x1dcc31a803506a2 0x1ee4255805102ca))))) (q (q (q (q (w 0x2412480270f5a 0x1aac3d583d50f66 0x110c14a85c8804b 0x134c3988a990c2e) (w 0x192c320866f006a 0xf8c1aa837501b2 0x1eb43dc802505a2 0x92401d82db004e)) (q (w 0x1eac1ea87b30012 0x176a012c43b0d56 0x129c3db80250d56 0x6e19f801a804b) (w 0x6c013c32b0f55 0x943da80090906 0x87c39e86808037 0xfd41a884db0996))) (q (q (w 0xbe44328aed02be 0x1cda01ac63d0c96 0x193429b809b0806 0xf626f803b8cde) (w 0xcac3d5815f0492 0x198c01287b50f5a 0x941fe87bc804b 0x2e8a00dc01b0f66)) (q (w 0x2f74211402580ae 0x4ac1a6403f81de 0x18343948706809f 0x190c1e2868b0dee) (w 0x298c11c860680af 0x13641cc40598c86 0x24ec00d87b1064e 0xf9418a405d82be)))) (q (q (q (w 0x245c154405f88d6 0x1a6334846a80cf 0x1ef411b89950f7d 0x6c3d886a50d3e) (w 0x1743da406f804e 0x9c00d87b100de 0x9e35e89608037 0x10142ef85070815)) (q (w 0x1be2db801a80bb 0x1dfa044c4df08f9 0x6a04ac77d0006 0x64400d409783f2) (w 0x26e14380548133 0x1d443aa859b000d 0x2b62cc8006813b 0x2b3a05dc1f50035))) (q (q (w 0x14745d240c7896e 0x103420d40cb8a42 0x88c11d87f881ab 0x47c1a88049069a) (w 0x3c607382f7024a 0x10ba07cc15f0f01 0x120207ec3970bd2 0x1ad2088c5c5041e)) (q (w 0x80a093ca5d071a 0x541e7412b86ca 0x18c443d412d9766 0x4c60af80f0825f) (w 0x279a09bc37f0035 0x1a9c3b0413f9012 0x5560048760828b 0x172406c84c71521)))))))) (q (q (q (q (q (q (w 0x57c319836512e6 0x1d6c5b4876d06ce 0x1da43b08363028a 0x5543b484a302aa) (w 0x18cc0aa8769027e 0x1d6a09fc76106c6 0x4fc3aa86a71082 0x16bc00d41458ec2)) (q (w 0x514352876c82ab 0x15411541458ec2 0x58e02a847e82c3 0x1520bfc113099d) (w 0x14540654191958e 0x3e60ad80f88197 0xeaa0adc5b90421 0xa1425641938c8a))) (q (q (w 0x66e32285bc8333 0x3320cec5b30921 0x16cc3a340cd819e 0x16611e8058819f) (w 0xfd20cac2f90329 0xe2402e41a78c96 0xae076802a80bb 0x5ba025c5410095)) (q (w 0x9ac00d41438286 0x6fe136801a837b 0x6a0c5c18b0035 0x99400d41898312) (w 0x76e139801a83af 0x6a0f1c5ab0035 0xb1400d41e78b4a 0x7e6133801a83eb)))) (q (q (q (w 0x6a041c0830035 0x63c00d407d80fa 0x806161801a831f 0x6a0d7c1af0035) (w 0x63400d41b5836a 0x206040801a831b 0x6a0f5c1eb0035 0x7c400d41b38366)) (q (w 0x7be0f7801a83e3 0x6a0fbc1f70035 0x3a4057401b83e6 0xc60188054815f) (w 0xf5c1ee812b0bf1 0x1d841b383d3027e 0x3c10088f88257 0x4ac27c80cb02fe))) (q (q (w 0x17e431787550006 0xf4c09f83d707ba 0x1d9c31e84cd050a 0x5141b38369087a) (w 0xd8c1b4812f0ec2 0x23fc3b340038ec2 0x13e416e80ca8257 0xf4c1b383650406)) (q (w 0x12941a2412f8006 0x140978754827f 0x146404c8568825f 0x7ce4e48002828b) (w 0x7da103c0050ea9 0x6d42c6420d83b6 0xd9c1b289e88423 0xd941b381fc8427))))) (q (q (q (q (w 0x128c3aa81cb09f2 0x10841de83b900da 0x4fc5d280030a6e 0x5541e983d707ba) (w 0x1c7a0fec36306ca 0x84a10ec1550106 0x1d5425183bf00da 0x840ae81fd09ae)) (q (w 0x55409f8ba5043a 0xf4c1b2800306c6 0x1d6a010c3d707ba 0x41c5b6413f8366) (w 0xd640af85ba820f 0x5763b6800309be 0x4aa0a2c1e30289 0xd942c4412b859a))) (q (q (w 0x7f63b383690bce 0xfc2a980690429 0xfb4001406981de 0x7f60f381fc8427) (w 0x11e407384c71219 0x1d6c1b180031012 0x1db210ec4a70d56 0x4d2109c21d0426)) (q (w 0x7cc3aa421d8986 0x27cc3aa41f38426 0x25dc3ad421387aa 0x15042be81c50d56) (w 0x164c0aa85a90ea2 0x1dac1e183870c7e 0x4a421d84a50776 0x84c036800306c6)))) (q (q (q (w 0x4a435588608253 0xd640c185328253 0x1d6c0af800309be 0x4bc00741838eda) (w 0x1db40f984830042 0x1ad421240218252 0x4aa094c04b1126 0x16642e1876b06ca)) (q (w 0xd8c28c81450ac6 0x1c2c981f306d2 0x1da416b876d09ae 0x7f2095c0030042) (w 0x2742ca876b117e 0xb5c3b6812b0ea2 0x843b4845f000e 0x5742538344813b))) (q (q (w 0x554009875b06ca 0x843b481f306c6 0x60a095c09d0eaa 0x7cc3b380130d3e) (w 0x112c1c686fc825f 0x1740888731173a 0x1bfc32586410a82 0xd942e641458416)) (q (w 0x2743aa8363094e 0x14040b580b682bb 0x5143b5815d0eda 0x1cf417e87010eca) (w 0x4c3ad8151028e 0x19040f9874d06b2 0x192c09580210ed2 0xe3a8812f0006)))))) (q (q (q (q (q (w 0x81a095c5c50c8d 0x6a001c003013a 0x14da04ec1b503ce 0x108421d88390112) (w 0x1ab422e8a1a825f 0xddc2b08605083a 0x5161e083bd094a 0x10fc21d80f9025d)) (q (w 0x7dc0fa87eb028a 0x6e002829f0036 0x85c1458c150a71 0x21d400d81f9037e) (w 0xa7c2cc811500fa 0x6e1a480051096 0x7d407cc4390401 0x26da0a2c1b5025f))) (q (q (w 0x16343158145021e 0x10ac2cd81b5073e 0x6ec22d41459086 0xe7414f415d8366) (w 0x5740a280050036 0x7ac06880208037 0x15c40924145806e 0x121c10088390c02)) (q (w 0x514010830f01a2 0x207c03680810106 0x832010c005053e 0x60e21c815d83ea) (w 0x60c10080990175 0x94c42585990042 0xaea010c005053e 0x68c146820109d6)))) (q (q (q (w 0x202c09841838006 0x8e3f58023109e 0x574011862d1071 0x8e01b818f06f6) (w 0x20c08080630245 0x57415d883900da 0xa3421c81f50d56 0x8c00181830312)) (q (w 0x8e01088430b36 0x210c2cd812f03e1 0xa8201bc0230042 0xaec0f080c90872) (w 0xa2c0ed80f9056e 0x18e0df81f9042e 0x20405d811d0401 0x76c3f580630ec2))) (q (q (w 0x210c2cd8023006e 0x20455240238042 0x5c42518a85077e 0x166c21580230736) (w 0x80a011c0211086 0x18ac2ee80bf045e 0x18a41e485e710ae 0x8c14f839b0b1a)) (q (w 0xca2010c0210856 0x7d405d82b70316 0xbdc04f80f08047 0x6c010403781ce) (w 0x860a880368037 0x1aea031c80b109e 0x1262041c7af0de2 0xcc204fc49f0752))))) (q (q (q (w 0x7e410b40c98bbe 0x7d44d540f1837e 0x145440940f9836a 0x120c0538510825f) (w 0xc6431588868263 0xd0c08082bd0576 0x29740134183836a 0xf7c3b640278b36)) (q (w 0x11d4026418b8ada 0xbbc25f84c10c5e 0x1db45838547051a 0xdd43398171013e) (w 0x13622888b706f6 0x27e2cd82f902dd 0x59a0b7c07103a5 0xa920b3c1e70736))) (q (q (w 0x6ee279847b15ea 0x8a026c04d0315 0x75c0d182170516 0x6d40fb80bb037a) (w 0x14026402383ce 0x20e2026c451116e 0xb7c0fb418b8dae 0x16120d1c2bd0576)) (q (w 0x272440a41bd8132 0x6d40f381f6838b 0x7ae2cd88fa83af 0x12320f9c2f10601) (w 0x2ea103c48f080e 0x7840f840bb8346 0x1a3856e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,9798992004),(2,1876181),(3,6980034645),(4,16980287575),(5,876630),(7,1026874047126208553),(9,1581108),(10,15091224629179664637984),(12,119860593524869),(13,1135034660587274345),(14,119860593524871),(15,119860593524883),(16,58278545989685),(17,69823878667338338674319400),(18,32039153918680209994088487),(19,2048731366867555177328948107427846),(21,46732801024005),(22,130857387409543),(23,468400752277233669),(24,302089107283003952454703890501),(26,38388006936217794929762357),(27,477417848747499552),(28,8560302679978654875781),(29,37782510945674915326951456),(30,4612122903879489126432),(31,563009882509713444),(32,314472437201311862008496422918),(34,1135024766794563636),(35,139103255052384),(37,531481387656806407),(38,8265114240753186111540),(39,35738289020960),(40,8302021240249244057760),(41,139649050722388),(42,8322211925),(43,21103725760616665366321801553984733228),(44,572014334193311791),(46,572025879065714767),(47,32039928803547739469381652),(48,572022031244599355),(49,138546787131445),(50,10256777025546788864006),(51,604171565252566992884712636468),(52,563009883583717429),(53,10134233141),(55,125906698272808),(60,450407795855368232),(62,9195020328),(64,9195003944),(65,14942277077604128309252),(67,140203236565207),(68,138552692973661),(70,123709823836305),(72,1035953271506542656),(73,139103523487844),(74,1139528367697166352),(75,8560118009300698333224),(76,125905154768936),(77,53332153114692),(78,1040428281952796712),(79,65289853135170858824146985),(80,172881056634407381060016889311419118747680),(81,27808467073959402814881796),(82,1139531666433941652),(83,139103723774005),(84,69827377856572),(85,990909030103818292),(86,56630687997993),(87,58280895062101),(88,8389402704),(89,8228184702363708260488),(90,2393576902318572556032703302017028),(91,110621398517237324282839118),(93,8560118003802200670248),(94,4501537032622733172755),(95,118210252128422),(98,8302034753247283642528),(99,9408911461311678439614),(100,38387748672796864625107014),(101,122609976574048),(102,73752813911220776453972115),(103,32946918338680239438708780),(104,118209849376915),(105,97926828775478587331739657),(106,4095636603756207259692),(107,572025879535558743),(110,3557064723),(112,1842008535035191302),(114,1148519071996018854),(120,12483698728),(122,117107988783156),(123,117107988668468),(124,1148544911525953576),(126,127008492871825),(127,563007134804648013),(130,563017030140936269),(131,563009331411722276),(133,1040453574210543748),(136,563017030543646797),(139,68723839148049),(140,1013430327178879126),(141,69826371084375),(142,11140603957),(144,1139533865390080096),(147,65965332872681738106645553019825233926),(148,170160791683032704197450590749427494961156),(149,69827377799245),(150,17614238573117501033254939201622056992),(151,1013432525932642388),(152,139095066730549),(153,69825632911422),(154,3910998008641085620268),(155,8560329651540653170728),(157,4649056922773817245740),(158,3689763192640899457056),(159,7084301905715446415400),(160,8389042212),(161,534854476883351222128501760041),(162,7932847639952155000872),(163,571992889958408224),(165,309514329777766464941046857760),(170,1908776),(171,1148548762098589886),(173,105561505751093),(174,1044941227563221032),(176,8322211907),(177,8322375767),(179,8523368657785120161832),(181,572010484829118496),(182,12483698833),(183,468400752277372935),(184,127008023158981),(187,463926289976598566),(191,10134519894),(193,69822255056585990125314088),(194,10773348923201055662084),(195,10773348927599370608644),(196,95118829191208),(197,123153624596567),(198,125905692565544),(199,90718635196456),(200,712789),(201,572025878461734959),(202,563009331411722260),(203,125905692565556),(204,106114416164916),(205,572025878663061551),(206,4021840609816753848364),(207,70126220906306277052383364),(208,20937734520420380095639771244407504940),(209,70124671235668553455927336),(211,4686036009551196028975),(213,17614360282423148789742580150055354372),(214,495452590436827177),(215,11745419304),(216,70126147029229946415054908),(217,11208286248),(218,15503515688),(219,1040437073750261812),(220,15504023604),(221,4381527900320891116878976013778996),(222,1031425479670136872),(223,11879686184),(224,472924693406752800),(226,1008922873152929845),(229,563003286044188704),(230,5704392712),(232,9408938480159857950892),(235,1040432680804614184),(236,468430991934496847),(237,12953460776),(238,123155436830816),(239,1031441970398674996),(240,12819341489),(241,15638241320),(242,1148519071995133975),(243,15638257704),(244,563017030140862524),(245,454892702644117542),(246,1842020080779714564),(247,6789194543930004275240),(248,8560118009300832780328),(249,68723436593172),(250,12953526312),(251,8560118009300832550952),(252,11879702568),(253,106115557081140),(254,8523053361275547402280),(255,1777731),(256,12415565864),(257,122060220809414),(259,531472590289100822),(260,14942254549158349291524),(263,68727664648261),(264,1044962122311188520),(266,46733808074805),(267,12483674284),(269,468429893160804397),(270,2576175536712479175697799565393940),(276,9408969986663806828596),(278,9298118361792853803060),(281,1044962122311327879),(282,140203236384913),(287,990910679572701236),(288,59927746158624),(291,604181238061297198581121450048),(295,8707894651364148551732),(296,954868682508107837),(300,2576128489248662484062457617760260),(308,311992928832496105195600969769),(311,963875881762865213),(314,1139528367697559616),(316,68723436593188),(320,262462633281675482617090310160),(321,1824005133320118278),(322,1466420),(324,12013690932),(333,1040449723772059783),(335,138552828133500),(336,846777896022474804),(337,9002857885867223318580),(339,9002839868169239298100),(340,9002857882567748780084),(341,104465953898548),(352,2576175538225075417860921794994220),(355,68726255165481),(358,140203236565190),(362,101554380970547025157554192),(363,15100207189),(369,21104030026471885288900696440482316350),(370,127008694296791),(374,12396648917279309037584),(378,1044953875101622408),(382,563017030409134125),(384,32989308690452),(388,9002857885867223064628),(389,32038969482772916761436166),(390,106115557072948),(392,139100905906228),(395,314474552821518694062750154812),(399,490947339595644932),(400,174830805057599),(401,36876591384756232254799909),(408,4353927054535982620742),(410,807172572689305748030863581190),(412,56631157776391),(413,17114325164),(425,572024229798355023),(429,32040223973970916959363076),(438,14647106643979600658450),(439,8560329672983143260247),(440,1459212463857246212),(441,1459221259950268420),(449,9003002017000365596820),(453,68725584339012),(454,64877494984723),(455,1468220762757849094),(456,1468229558850871302),(457,6612337908430164117279736797970438),(458,139103590695076),(465,139650929770592),(470,1013430876934627473),(474,959370087072161844),(486,1004420927289540672),(487,15053020595190753755202),(490,15101255893),(493,463926292795170823),(499,53332622811168),(501,1148535565609254973),(502,8389402677),(509,69827377766487),(510,16980304085),(512,15436791927),(516,12013510709),(519,118210855846020),(520,125908847091925),(525,4095636594410358423596),(529,50583239565348),(533,1135033565236396137),(536,1639370194458026028),(537,70126146709437536547643445),(539,101166211055668),(544,1144038014773264510),(551,4686022498754461556768),(555,1044961014946766885),(560,8389402718),(561,138553565610048),(568,4686036001857030864941),(578,1148520721666113702),(581,1035951623716372582),(585,1139536064413335652),(592,14429986868),(600,490925348289355796),(601,52232909922324),(609,572025875709927444),(612,46733271146501),(614,16980549684),(622,38387305919405099762327593),(628,8302030245798761463872),(629,138548599619708),(633,16443416628),(645,311992929976338370547801489474),(647,1013427578131185728),(648,139103657705574),(649,2150173131189781296628164591108116),(651,17593729712135),(652,16443547700),(653,15503843494),(659,3837377666631099293701),(661,1098981675520786484),(662,262474421489161483201370275844),(663,1098979474215698484),(673,15100510272),(675,15436906723),(677,623995531359238163929127616564),(678,139100905914420),(679,101166815035444),(680,134698496589876),(684,140202162454580),(691,1062977070777794724),(711,9335183005970116821044),(715,9297906693159586332724),(718,7084297404314439647284),(719,562985690569449504),(720,262473513614020486333089488900),(723,1008859098793811989),(728,15089828501747421814793),(735,83023128199221),(736,1319612968828518444),(741,1639370194458083372),(746,563003285440168001),(753,127558450077903),(754,140200685658164),(761,1148545463832322223),(771,554003234286264358),(772,46733271195701),(773,69825297104947),(782,4353927054535982473254),(784,314468810091766577252987797545),(796,8449622213886458642565),(797,4564074539116273034472543920554025),(810,16979329088),(811,1468225711097044998),(815,138546787385408),(816,1040384846008320041),(819,15503990999),(826,2751725573),(827,127008962683044),(839,69826371108926),(840,140202094542912),(841,53329065590801),(858,1787965337157812228),(859,414377898519330836),(860,1751958533056086060),(861,1823994134176776196),(862,1842008532686258180),(865,963875880353570880),(866,53329065574417),(867,35738154770449),(868,14905541226988472623148),(870,3318029),(871,104465551245351),(872,3318031),(873,3186967),(874,68725181653069),(876,1819512527936528430),(877,1139538264443338916),(878,8389304380),(881,3219749),(882,3252517),(885,3350821),(886,2150170653798176453410861072367660),(888,50583239294995),(890,8389304385),(891,1769972931565568044),(892,1787960941393371154),(893,1783483730447679532),(895,1819512527466643500),(897,4575283464424686755886),(901,3350833),(905,563009333559468052),(907,127008492937429),(908,12684599381),(909,68726725238869),(912,3252549),(913,3318085),(918,3318087),(920,14942340130748496445506),(921,140202162405542),(922,14610298737421724516418),(925,140203034378340),(926,572025876515348512),(927,14905446628855839596585),(929,3318097),(930,46731995906053),(932,68726725025851),(967,53330676514864),(970,47831507533831),(973,572010485164728385),(974,56631627399206),(975,15101255815),(976,134702926594214),(979,60480052568102),(983,1824004582758588422),(994,3984965149811403989012),(1012,4353900032388126728239),(1020,2150098844208105591415719610859524),(1022,2150098844208105591415721020260358),(1028,81923415244853),(1045,103910358917182),(1051,436884902143926289),(1054,8389361717),(1056,53332018733109),(1064,47831507435527),(1066,468412297619251205),(1068,46732801212438),(1069,572025880072405054),(1074,69827377725500),(1075,123709488226454),(1080,1067469668241670228),(1081,311992929939422362203222278210),(1084,140200082030742),(1089,572025880072536158),(1092,101167016362047),(1094,6510256196),(1096,572025880072536126),(1097,35667149065325183559393312),(1100,1035953273654026336),(1101,69827377872958),(1107,262470492037476332793191841836),(1113,17282012711237326575327518455906025508),(1119,69825498636373),(1124,382843355748802580),(1132,47830903455763),(1135,2150190453584585897409895756611588),(1143,936844940499099784),(1144,468429892288651341),(1151,69827377856604),(1152,486445391383175204),(1154,53332018872373),(1169,563009333223923732),(1170,563007134804615245),(1172,68725651431484),(1173,563000536661000252),(1174,9194176532),(1175,382843355278901268),(1180,139103590449316),(1185,140203706245310),(1188,9999482902),(1189,15053034108739421585474),(1190,116011228922022),(1193,35737148137504),(1198,1126034062429560979),(1199,1040437078246555688),(1201,53332153114677),(1211,8389140528),(1212,69827377520690),(1214,35736879530001),(1216,68725181661204),(1220,69827377872990),(1222,118761685827731),(1229,314470321470415540720478142508),(1236,69827377741886),(1237,1148524020201046182),(1241,3689691127350883926025),(1249,101167016493119),(1252,8389304373),(1256,4612235515313066311749),(1257,1040455223477338247),(1263,1135033556780195901),(1278,3173137230899041058820),(1279,110621361574201334557949990),(1282,222655533981702),(1285,5704515606),(1286,4353873005292334759986),(1288,68726724984883),(1294,138551418142844),(1295,463926291520200745),(1300,119688342092277903713206338),(1305,468430988847120391),(1306,139102651064525),(1312,68725651152941),(1313,9224471041622993944754),(1316,1148555359436914878),(1317,17114521813),(1320,16912310332),(1325,262473817100029646078455365636),(1326,468429889805295621),(1327,68725651284027),(1328,8389361723),(1329,572024230804594735),(1330,68725986992195),(1337,69825297129531),(1338,108312969494662),(1340,8456732736),(1343,32039854998555396720312336),(1345,64877025083411),(1346,127008023158934),(1347,3099395315889445421062),(1350,6107619413),(1355,1040449724577095816),(1359,32038858743756181790359570),(1360,46731995906055),(1366,1148547662855405744),(1374,1071986469256954001),(1375,486445941273698372),(1376,727944410248868925175312482310),(1377,1144040764491153513),(1378,53332421566496),(1382,104465954029703),(1386,8389304402),(1388,14227832899),(1392,4362444817),(1394,69827377356839),(1397,5172564151737207253092909745405990),(1399,53332622876737),(1410,572025878461734974),(1412,10773348927599706152964),(1414,563003285440069692),(1415,6510329941),(1419,1013430876934627488),(1420,563000535318634528),(1421,5704802357),(1424,9003002018649834406021),(1426,6510256150),(1428,3557031958),(1429,6509994006),(1430,110016824845891427021455428),(1432,3689713644246086500356),(1435,1148545463832297679),(1436,55529833930793),(1437,69825498636355),(1439,68723839320096),(1443,8389042226),(1444,972895731106570390),(1450,53330676531248),(1452,14227628085),(1454,8389140542),(1468,1044958823105200264),(1472,138551418126432),(1473,140200082030758),(1475,6161744002556537618502),(1479,9335178535360133562461),(1484,5132053815797784654234915712122974),(1486,2576128491667288936085707345477676),(1489,32038674249289998237229062),(1492,122060287959187),(1493,454892702778335252),(1494,17047535735),(1497,119687567288493311217205314),(1498,572010485097619518),(1506,4362584112),(1507,563003285440184340),(1519,722988418703555085364703068164),(1527,563000534983155748),(1532,9298194932881452474438),(1542,140202765942880),(1546,1564844)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2753601 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x82e18e85e11121 0xcc444187e90dd9 0x190c2a0899b0d16 0x140419c420d8c96) (w 0x87e00288988427 0x6620e6c0770399 0x66618681fb035e 0x1f72111c0050855)) (q (w 0x64001422b8d52 0x14aa00cc01f003a 0x22241a6401d8312 0x6cc08a8436803f) (w 0xc4400e41158402 0x1f7200ec4cd0402 0x8042ac422f8d86 0x3b4094831e8463))) (q (q (w 0x37e1c5871b01be 0xea076c4af1419 0x5643f784df04a2 0x1c4c22b846a8077) (w 0x4a626b80ef0846 0x1244fe84491209 0xae42c81250056 0x1f8a11bc67f14f1)) (q (w 0x135c491812900d2 0x55442080ef046e 0x1a4112831e8253 0x65426482150532) (w 0x1f842d38c0d05f2 0xda034c69f0252 0x1f743f7881b02be 0xde34f8069102a)))) (q (q (q (w 0xee40f803b0fb9 0x21ca034c0370461 0x1b5458c805f01be 0xa7a06fc1cb0806) (w 0x37c2ea41298d32 0x208c0af812909ae 0x8bc41388290fe6 0x1c33f80690802)) (q (w 0xdac315806681bf 0x19e28c85670aca 0x2bba06fc69f01bd 0x25a0a5c2ff0296) (w 0xd44092825500da 0x1bc0de82e701b2 0x2f1a0e5c2010132 0xb9c06c84d71252))) (q (q (w 0x856100806f037a 0x6c6495836b0361 0x52a112c1510395 0x89444c808914ca) (w 0xdc34c829f02a2 0x52e03480df0b26 0x1f843f582150121 0x37c01b814b04ea)) (q (w 0x13940d8414b80d2 0x1a6404c829f07d6 0xb5c2458595104a 0x37c2c980690296) (w 0x56456240df806e 0xad40f081ee8297 0x5440aa81ca8363 0x25c30183c08397))))) (q (q (q (q (w 0x15f4036818f070e 0x4240d281230006 0x21e415b8101021e 0x80414284a9067a) (w 0x54440b85950a82 0x1a7c31f81cb02aa 0x37c3ee881900d2 0x16c40924069806e)) (q (w 0x1a8403440df823e 0x844315873280d3 0x1a41cd81e7036a 0x3e431582108213) (w 0x1a401b81e70736 0xdc34e829e8397 0x7f201bc9c90396 0x2e0a0e5c07d0102))) (q (q (w 0x1a41428201036a 0x1a201bc03703c3 0xdc0848813014e 0x1a40da811c8213) (w 0x7d420489aa823b 0x42440f811d0fba 0x78401b8069036a 0x1a607186f0806f)) (q (w 0x38e178864f03d1 0x24ba084c4070359 0x3ce0bc80f310aa 0x212a08ec37308d1) (w 0x5e60948699010e 0x78617b878f1819 0x61c37484d90105 0x74c0e780710442)))) (q (q (q (w 0x202c1428733034a 0x15243a28699053e 0x154007815f0f1e 0x16640bc41e9806e) (w 0x784606800f03d2 0x19fc53c8055006e 0x786043883082f3 0x20c20f4c9c902f1)) (q (w 0x16642cd88330372 0x8464bb817883fb 0x85635080870fc5 0x16642cd80130fca) (w 0x88403a8186844b 0x6940e781d315d6 0x3c2ce87e50a92 0x1a8408983cd0cc2))) (q (q (w 0x8c624180370cfe 0x1c5437181e9044a 0xc6401b867f0642 0x7a60bc84d70422) (w 0x272400981b70fc9 0x1a4400385990b36 0x8440bc803703d2 0x6de35087e082f3)) (q (w 0x19c20bcc21102f2 0x7a626b8b0d0862 0xbe42a802f08d5 0x135c389831f08d5) (w 0x5e634f81788423 0x26cc2be4225978a 0x11ac3078613041e 0x74c575829108ce)))))) (q (q (q (q (q (w 0x38c46f81eb039e 0x18fc26b806901e6 0x6940b7808281c7 0x44c118859d0dd2) (w 0xdc33f80e3005e 0x135c3ec80070016 0x1f942f380c6805f 0x89411b87e1005e)) (q (w 0x1faa017c5230d42 0xcf401740c7865e 0x1a445aa8822805f 0xbe0038179005e) (w 0xbc0bc82fb0695 0x135c1818bee81c7 0x3ce01b8175046e 0x6940e7822115d5))) (q (q (w 0x44c1e687e50b3a 0xdc33f86a10cc2 0x6dc11b80f309ae 0xbc07180070d22) (w 0x89c335402f867a 0x1a7c01740e38cde 0x166c043873a805f 0x272411b4087806e)) (q (w 0x166410a87e50026 0x4a079c0370b36 0xdc2cc87e51392 0x5be079869100aa) (w 0x13fc52486490061 0xb341c3848909f2 0x1f843f184d70136 0xcf422280550d42)))) (q (q (q (w 0x190401b859b151a 0xc60b780f30d22 0xbe34f802f044a 0x3a420184b306b5) (w 0x22429b8533111a 0x2c34c81510e8a 0xdc6068549000e 0x7a41a382d48137)) (q (w 0x1bfc35c87430ea6 0x26a079c4d714be 0x19d4108409b8dea 0x290401b815301d2) (w 0x26c11b84d70a92 0x26e04d81b7005e 0xdc6068841001d 0x5d637a809b000e))) (q (q (w 0x1c01b89c9001d 0x26c0ba8237036e 0x1a64079884a8137 0x211c12f825704b6) (w 0x16642cd816f1066 0x5be01780370136 0x290412f825701e5 0x21c09440f389ae)) (q (w 0x6e2043c09b02de 0x26c2c9816f0866 0x20fc0794129810e 0xbc04d859b0252) (w 0x26c0188087006e 0x15401f81068063 0x7843f0882303fa 0x166c0e480310d42))))) (q (q (q (q (w 0xbc01b816f0136 0x1a6401d402f8d3e 0x1a7c0178815067e 0xc435087dc8063) (w 0x1aac3ee402f805e 0xde27680188063 0xee0ac82ff0079 0xf612a806d03dd)) (q (w 0xba01fcb2b1071 0x136441040879496 0x28e26c80a28137 0x332079c1f30439) (w 0x28d420880190a8e 0x11442df88091692 0x85c14582b8819b 0x5c40664107982a))) (q (q (w 0x128c05284771642 0x1bea066c63308a2 0x62094c2f10606 0x46625288670232) (w 0x20404b8a7516f1 0x4d204bc1550006 0x5662828b050326 0xa340fa81cb0045)) (q (w 0x742011c67f01f2 0x1cc35d40f9831a 0x20403e800280e7 0x20844b1883a80fb) (w 0x5be0d387fc8103 0x1f7a0b8c5111095 0x272441041758d52 0x6de115881e82f3)))) (q (q (q (w 0x72630485a10531 0x962bb80250af1 0x215a0bac1751059 0x72e24184410012) (w 0x226a0e8ca110529 0x78609a89a901aa 0x7a64268087104d 0x514119862b0535)) (q (w 0x76c0fa815d03e2 0x2720a2c1b503ce 0x21c416409d925a 0x4dc0b8415d90ae) (w 0x171c05441378906 0x28a405b41ef8606 0x2d6401042118ebe 0x8763f98020842b))) (q (q (w 0x4d444d80d510b5 0x35631e84c303e6 0x20cc0da8409056d 0x89619681f50336) (w 0x35e2da80d71069 0x1f7a113cb3b0fed 0x20ea115c7ed010e 0xc02118c823010e)) (q (w 0x21c407423385d2 0x12c40e842378fe6 0x2b940f541d18606 0x8e6325863d14c6) (w 0x19201bc4f5006d 0x61413f80010052 0x60738299052a 0xa6413f802913f9))))))) (q (q (q (q (q (q (w 0x2ca2014c049052a 0x47a032c0e70a2e 0x5d441141858a2e 0xf0422c807c82eb) (w 0x129421d8515092e 0x1f9211ec39b03ce 0x1f7a124c84b0d4e 0x1ac54242538d4e)) (q (w 0x996124825304bb 0x99440981450fb9 0x97440f42658492 0x9761248265105a) (w 0x14dc03480331661 0x136444680650d6e 0x9740778153015e 0x1f9435588328067))) (q (q (w 0x1c5c51a80ca80cb 0x32e0a287e080d3 0xcc0ba8249047a 0x36426380a48067) (w 0x40427c811f0a66 0xca052ca850e2e 0x1fba019c00b0042 0x263458d807d02ce)) (q (w 0x1ffc0ff87f30736 0x1f72019c03301df 0x54c01541458d4e 0x59e0a2802b81ce) (w 0x4dc0ffc4630315 0x84241817103ce 0x19da09bc16102c6 0x1e842a285f301f2)))) (q (q (q (w 0x6d40fa8023129a 0x79c14f87eb018e 0x120c0b8813710ae 0x55a063c0330262) (w 0x31a07ccb370be2 0xcc0b181610042 0xff401588188067 0x31e3f286a91066)) (q (w 0x85a098cc15017d 0x7d401184850be6 0x1a209bc1b503ce 0x31a034ca8500d6) (w 0x1ffc01087ff0906 0x82035c4830016 0x120c0b340c78016 0x199c3f0415796b2))) (q (q (w 0x1a603481570d4e 0x82052c15f0149 0xf5405281578fee 0x1a410a84830016) (w 0x1a6241800b00d6 0x2a141ea8101007d 0x207c405802a807f 0x1e2201fc483007e)) (q (w 0x2e02035c4c7011a 0x1a43f5884b007e 0x120c034880b018e 0x5c40538252807f) (w 0x20a43f98021007e 0x1a601f8171014e 0x9f4305823b0501 0x210c0d28bab03d6))))) (q (q (q (q (w 0x1b142d1800506de 0x20b4280829f109e 0xfc0b8803301ce 0x7fc416403380d2) (w 0x8401f80690066 0x2874034884f1016 0x213c01080690fd6 0xda019c0691016)) (q (w 0x2cac06681011692 0x59a01bc4a308a2 0xfe129803716b2 0xfc02a80090289) (w 0x1a60b1800a807f 0xfc03480370429 0x854004821c806f 0xde0348037007e))) (q (q (w 0x6da01fc0690041 0x11c0ba82d70012 0x2b042ef838e808f 0x1bbc37f872d004a) (w 0x40c03940258dee 0x1ce08f8125030a 0xfe01b803f0ca9 0x1fba046c21f1029)) (q (w 0x1fdc052c7f307aa 0xdc01f81611636 0x20ec1ea8820806f 0x2e1c05d403f810e) (w 0x126c0368155070e 0x2cac0a98101024a 0x15040fa863f01ce 0x1fac002842b1086)))) (q (q (q (w 0x128c22880330ade 0x1c0a053c037103e 0x2a1c02c8bab04fa 0x37448083ef004e) (w 0x210c0bd8a1f1466 0x18c0538599000a 0xdc40f80331016 0x202c0738040804f)) (q (w 0x9c4168213109e 0x9e01980370c7e 0x202c01388bf0055 0x8432f4027806e) (w 0xdc013884f1016 0x213c405802114f2 0x63433b4027806e 0x2082011c1370046))) (q (q (w 0xfb4013402b805e 0x4a426588648067 0x3ac07086b5079e 0xe34582810501e6) (w 0x35c0cd8501006a 0x192c1098b3b06a6 0x14d201ac63f0a52 0xa201bc4ff03b2)) (q (w 0x49408f80ef060a 0x1a8c4174029804e 0x42a01fc03f1046 0x12941cd85150072) (w 0xbc41d882f05ca 0x8ac0f3803f08be 0x1bac000403983d2 0x172c3a987590da6)))))) (q (q (q (q (q (w 0xfe35587de8003 0x10ec06240419046 0x90c4c484f90196 0xfcc26384d305c6) (w 0xc14054886501aa 0x19401c863d01de 0x9c014814d0082 0x2d62014c0e70066)) (q (w 0x83201cc7f707aa 0x134c27380010b2a 0x74418288650152 0x6020803903e6) (w 0x404383a30455 0x9c01480e70082 0x8c01740018066 0x8e41987e11076))) (q (q (w 0x252a014c2250fc1 0x1ddc43280a901be 0x14f40a68165060a 0x143c28d84a709d2) (w 0x1aac3f287d912be 0x13e428380290876 0xa624180d50326 0xe6355869f0fd9)) (q (w 0x9c07380290046 0x20f2011c0010066 0x14418820d09ce 0x1fdc2b78815011a) (w 0x7440f981590322 0x1f6410687e28053 0x15bc00286ab0122 0x83c2e28abe8083)))) (q (q (q (w 0x1aac02080910fc6 0xa416b8031000a 0x15bc0e881f302b2 0x1232014c0e70c96) (w 0x139c0f282070a16 0x20f413d861709a6 0x20ec0fa8641168e 0xa401c87f70fc2)) (q (w 0xcc01380010046 0x8e35587e68003 0x60198001106a 0x1aac3ef83d50fb9) (w 0x1ffc0b9809c8053 0x840a0815104aa 0xcfc0ad80e712ee 0x1fe201cc0270002))) (q (q (w 0x1661e585050672 0x229c296800d1581 0x604377859500b2 0x1bdc0ce861504fe) (w 0x8cc0e882950532 0x174105833f02b6 0x219432080a907e6 0x682006c0e705f2)) (q (w 0x1e41ae83c70b2a 0x39c11981d10042 0x3419f864102b6 0x3601380010072) (w 0xa642a981a70391 0x74400581951192 0xe631e82f90992 0xe402cc0a5018d))))) (q (q (q (q (w 0x9c00080e7001a 0xe441a81568073 0x20ba000c0010066 0xcc11883d50d3e) (w 0x5e2006c00d0002 0x4013800d005e 0x27c00288248003 0x401f84a707aa)) (q (w 0x162006c3d5004e 0x344e480311392 0xb1c418400d804e 0xfb40e2800507da) (w 0x3600680270002 0x7840ac85c50419 0x8e40f7814304f2 0xce0bd859b013e))) (q (q (w 0xe631e82f902dd 0x1401fc6ab0fc5 0xce25380330042 0xcc59c80050ff5) (w 0xcc355815a8067 0x21440e880388067 0x2d6401080308073 0x3401982d71036)) (q (w 0x782010c0270002 0x8e43e285c5041a 0xce0f981d10b36 0x1402cc1911029) (w 0xd406a40639062 0x56401980630336 0x35c0e881f30072 0x34010822701ce)))) (q (q (q (w 0x2112010c001004e 0xac16380050d3e 0xb1c000403385ae 0xcc0134035804e) (w 0x6010800d0002 0x1401a83ed1061 0x202013c001004e 0x340008027005e)) (q (w 0x44c08c40018042 0x274c1bd8002801b 0x129c0aa807d16f2 0xa2407a82a68043) (w 0xfa406740278002 0x139c120819c8067 0x67201ac8650152 0xe643280a909ce))) (q (q (w 0x18e53080e30269 0x5444bb803d0249 0x13201ec0010402 0x13600084a307aa) (w 0x428c8b8f00cd 0x173c36d86231056 0x14dc27e803280cb 0xa019c44f0a66)) (q (w 0xa8a033c07b00fe 0x415340798002 0x1fe00082a880f7 0x3d2040c0010541) (w 0x407b408d8002 0x27e0008288813b 0x13ca052c0010999 0x428c40a78002)))))))) (q (q (q (q (q (q (q (w 0x2ee00082848153 0x65a062c001030d 0x418840c78002 0x336000852a8197) (w 0x7ea067c0010a5d 0x42a540d58002 0x376000854c81af 0x8a206fc0010a9d)) (q (w 0x437c40e18002 0x39e000855081c7 0x3a075c001153d 0x4184400f8002) (w 0x3ce0008b0881df 0x2f7a07ac0010b1d 0x42cb40f78002 0x42e00082aa820b))) (q (q (w 0xed208cc001047d 0x42f241298002 0x4de000824e826b 0x10da0a0c0010371) (w 0x40ef41438002 0x1160008044828b 0x2aa009c0010025 0x411640ab8002)) (q (w 0x56e00084a082af 0x63a04cc0010131 0x410041678002 0x5d6000818882df) (w 0x6f2037c00100dd 0x400e41798002 0x5ee00081ba803b 0x66208ac0010229)))) (q (q (q (w 0x40fe41818002 0x61e30e8ad48003 0x68a0c4c02f105d 0x6360f180dd035e) (w 0x2ec08f8101003d 0x5e406c806f05ce 0x41a00fc15102de 0x6bc0f841798226)) (q (w 0x1f740f181db01aa 0x1bc0b78099000a 0x6343f540d5803e 0x5bc04c80bb0302) (w 0x1ba00fc01f00de 0x7e00f80d50e32 0x27f402180b901f5 0x47c0c280751272))) (q (q (w 0x2a403f80d9024a 0x7c3f784830176 0xa0c39f4043800a 0x181c030857f06a6) (w 0x10fc2d486050bba 0x73c12a825f0efa 0x31c5198131034a 0x120c00580bb02e6)) (q (w 0x206400f85990c86 0x2af2037c141000a 0x914126877d0b52 0x32c06e86c70262) (w 0x2054037804305ce 0x1a6441081510176 0x21c43528005003e 0x10e002881f0a92))))) (q (q (q (q (w 0xe2019c03311fd 0x51c2a4859f05fe 0x544021802b0e7a 0x312021c005003e) (w 0xd440e782210b82 0x19fc19f86ac80df 0x52421f816880ff 0x177427c824b0c0a)) (q (w 0xb2c0308a73042e 0x2ec0988113067e 0x2b640414099982a 0x28cc04c873f09b2) (w 0x19412a8173018e 0x120c005800516aa 0x19fc0a08bad0e8a 0x7c2cc81510086))) (q (q (w 0x47204cc5a90b9e 0x20c35d84d50892 0x15f205cc7230f5e 0x3da065c35d06c2) (w 0x1bec05c86e500e2 0x7c2a4825b0e7e 0x35602184830016 0x1c411080b90d91)) (q (w 0x3541a881d3039e 0x2fc0d280cb01f7 0x2ec2a483190636 0x1d140a384830016) (w 0x10c33f8141175a 0x52600f859902a2 0x1cfc06a81a90171 0x120c005801f0a92)))) (q (q (q (w 0x52404c41698086 0x1834084409980fe 0x177434580570d1e 0x97c3c0843f0c0a) (w 0x51c1a7804f04aa 0x195c34440578b32 0x1c42ee86070afe 0x1b9421f80f70c0a)) (q (w 0x1cfc37d87810e5a 0x152412a825b04be 0x1bc2d4800b003e 0xc6418d80bf034a) (w 0x2ec2a485a900ae 0x1d140a384830016 0x10c33f8141175a 0x173c00f859902a2))) (q (q (w 0x35202bc07f0132 0x18140d285dd00c2 0x1e0c063843f0262 0x2d5441b806504aa) (w 0x2eb43a281470176 0x54400f80430cfe 0x16a42e781410ffe 0x2fc0d280fa80cb)) (q (w 0x152403283190636 0x51c241800b0176 0x54400f80430e8a 0x2d52032c1410ffe) (w 0x7c0a880430382 0x10c0e0801e80df 0x2a8405c407f82a2 0x120c00585490d92)))))) (q (q (q (q (q (w 0x544021801f0e8a 0x1bc03f835105f6 0x20cc3ff815100ca 0x15e02b81411096) (w 0x1c403a80a31649 0xbac09e4065803e 0x152412b81690136 0x120c0f48599046e)) (q (w 0x1401781410e8a 0x1be0a8801f0086 0x88406280b90dd1 0x6940e981cf00e2) (w 0x2d541a88319017e 0x8dc05d854900de 0x1d1424181e90b32 0x54400f80430282))) (q (q (w 0x15e24180570462 0x1e7c31c8ba90005 0x16a42f181130a2a 0x4dc207406f894a) (w 0x12745d485d90c52 0x44c252800d0932 0x1bc02b400d8a2a 0x192c26b803280af)) (q (w 0x138408e403394ca 0x1ebc35d80830892 0x1bd4021406f8a92 0x2b4426404380ae) (w 0x14015801f0282 0x3cc5194057805e 0x1bec37f86e50172 0x10fc30285dd00c2)))) (q (q (q (w 0x95412d825f0efe 0x51c2cc81450a92 0x1fcc00585a90e8a 0x62400f8141104e) (w 0x10c0a880051026 0x74c03880a280c3 0x2ec08082bf034a 0x209c2cc87f30e8a)) (q (w 0x1841a783190282 0xa7c2e786a50242 0x7c0a880051026 0x282c40940618086) (w 0x1840218151000a 0x314519806e80c3 0x1bec37f86e50e42 0x1d14030859f0e7a))) (q (q (w 0x15240c48599028e 0x2c002881302a2 0x10c0a088270fe6 0x52c0504061803e) (w 0x252037c50102d6 0x9540b681d500ee 0x17741ca860502e6 0x19f45cc86230cb6)) (q (w 0x16a400f80050152 0x1d4173862080eb 0x1e6c29a84c70842 0x5443f7881b0a02) (w 0x1440c85990086 0x205203ac01f0282 0xa7c43880750d4a 0x10c01585490c82))))) (q (q (q (q (w 0xe2021c061000a 0x10c39e859f04a2 0x142a4802b028e 0xe600f8151067e) (w 0x1c2cf80330001 0x7c32081510a92 0xb5c030803900aa 0x1402b80610072)) (q (w 0x1664117403380c2 0x56c40940398fca 0x10e01980050fba 0x54c07480650249) (w 0x1f8401987d90086 0x343f540578066 0xe1c0d6400d8066 0x111c10782031336))) (q (q (w 0xc1c23584430c26 0x1b74272898105e6 0x10c006864b01d2 0x7c0a087e50fb2) (w 0xcc3ef80570a2a 0x56c417400d8026 0x14017800d0fda 0x1401c400d8066)) (q (w 0x120c019801f0282 0x7da002c013001a 0x3bc001400d80fa 0xa00fc0a70252) (w 0x33c019c08d013a 0x29c007816f022a 0x10e00280398226 0x41c00e803b103d)))) (q (q (q (w 0x1fbc007816f01be 0x10e00281130086 0x29c04e816700f5 0x6cc06e801e80af) (w 0x7460a82bd035e 0x20b200fc16f0176 0x15c0bf801f0076 0x204c3f9800f02de)) (q (w 0x7e00280bb0086 0xc046810d019d 0x2ec0b7811500ae 0x1344114043814e) (w 0x1f7a00fc01f102a 0x7c3ee87e10072 0x140c02f401f800a 0x22406c85330a6e))) (q (q (w 0x5d400e82e70102 0xae418c8c15069a 0x117c007816f0226 0x54400f800b0176) (w 0xbac0124039800a 0xd34449804f0a82 0x6d418c88991066 0x40402481430572)) (q (w 0x5bc074811f024a 0x54431e800b0176 0x11a2012c0051062 0x47c22480c30646) (w 0x73c03887af0d6a 0x4cc2ab404983a6 0x29cc38181c70682 0x1e9c2148392809b))))))) (q (q (q (q (q (q (w 0xafc0d280490d06 0x4e4026834f0632 0x13442718731010a 0x1d0c04180c1011e) (w 0x27f436686d10e5a 0x2ec53986ff0df6 0x254c0a387450016 0x614092897d0dea)) (q (w 0x18f40a8811f0202 0x32454b88328093 0x138c1b58513080e 0x27f422486f108d2) (w 0x6143c0806d0092 0x3a44be811f024a 0x1fdc01280010e8a 0x2c0a880391062))) (q (q (w 0x96002801f0c7a 0x23c436e82c1030d 0x86400e85370fd6 0x257c60a87e50122) (w 0x44c0a182b9034a 0x54c26c8b0f09fa 0x1f643f0800f02de 0x7c31e80250fc6)) (q (w 0x208a012c0050176 0x944128829015e 0x20200fc005003e 0x96001809d02ce) (w 0x9201cc08d02f5 0x274423540258252 0x7e009801e8093 0x52c0378ae114fd)))) (q (q (q (w 0xdc44983e70a6a 0x1fac421803782be 0x140432280090446 0x136002856f02c2) (w 0x17e0b781b31599 0x124c3ee8595006d 0x1914241804d053e 0x140b080550a02)) (q (w 0xdc0c18170806f 0x1914241806902de 0x37401240378a02 0x1360b781af0366) (w 0x7a01bc037003d 0xde01b806187f6 0x12242ba817701d5 0x112c5da811b01da))) (q (q (w 0x1962a085010c8a 0x57c1f3836d0e69 0x106c29386b480df 0x194408d80650422) (w 0x5ac3cd83e700de 0x51c3ca838d14e6 0x210c427880b0b36 0x140af85010c8a)) (q (w 0x243f540658012 0xdc00f806500df 0x206c3f784dc80cb 0xdc02a80650fba) (w 0x8ba01bc061003e 0x15600287e30b36 0x210a01bc013006d 0x7a030c0050126))))) (q (q (q (q (w 0x42a032c0370316 0x77417f834d0632 0x54405d816f00ae 0x1c601b87e100ca) (w 0x297430c844b1165 0x1d635d80e302fa 0x40c22680bd023d 0x19142a0805d00ea)) (q (w 0x1bfc3ca80010fee 0x192c17e81470df6 0x54439e88351062 0x1400f80370fc2) (w 0x2a0c10383908003 0x1d63ca8103089a 0x1bec396800106da 0x1cf403881470dfe))) (q (q (w 0x20c432282fd02a2 0x19432588350fee 0x1400f80370fc2 0xdc00f80590026) (w 0x1442186a50003 0xf5437a8816803f 0x7c00288250002 0xdc0ad87e2806f)) (q (w 0xd201bc005104a 0x7c0a8873d05fe 0xdc32282ff034e 0x14000803f003e) (w 0xf54352881e803f 0xe1c5fc40358002 0x11644c680d1033e 0x5bc08a8097002e)))) (q (q (q (w 0x55421d84a50d4a 0x7e40b78178802f 0x5e0008017037e 0x12c064806b14b5) (w 0xe6c42580e9039a 0x44c3a2849d070e 0x129431e81510a2a 0xd400b86a50002)) (q (w 0x290a00bc00b0002 0x43406880f5036a 0x74077800308b2 0x29405d816f022a) (w 0x5c00f4035800a 0x6c0da842a802f 0x166c35280050b26 0x5e00f8001002e))) (q (q (w 0x2ea44bb8255012d 0xf54097816f022a 0x5c37a8001094a 0xf5417f863a8037) (w 0x5c00d86f50002 0x6e0008543002f 0xde00b80290001 0x2b5453084470419)) (q (w 0x1f942a0847109ca 0x3fc00580010cce 0x7c00d80170fb2 0x1aac000400b806e) (w 0x192c024400b8016 0xa42a180e909ca 0x7c00080170016 0x4352882c8017)))))) (q (q (q (q (q (w 0x17c00140178016 0x15c18c84c70232 0x204c1a68865094e 0x40b786f505fe) (w 0xbd200dc1510176 0x6441380670b46 0xeb4106811900a2 0x139c26984a702ca)) (q (w 0x2194409877f098e 0x6c13786f5022e 0x1fcc00f873d05fa 0x5c32581511052) (w 0x421d800b0fbe 0x1b412a81d6802f 0x4040a88123069e 0x6d415b83190576))) (q (q (w 0x209c00dc0bb02de 0x7c00b85950b36 0x4355800b0fbe 0x4940b980d28017) (w 0x1b6418580cd0e46 0x5e2ca815105ce 0x1c14502807304c1 0xc6c10d86f70dfe)) (q (w 0x7c005834d06a2 0x416b80170053 0x544449804b0a82 0x7c00585950c8a) (w 0x584073801b02e2 0x416b848302c6 0x38c30c40178016 0x2e7437d844b071a)))) (q (q (q (w 0x444105805d114e 0x2e8c06540378a82 0x12c17f8a510052 0x198c32285410416) (w 0x2c39e864b05fa 0x4640014029803e 0x131c18c805f094e 0x211c3ff8865062e)) (q (w 0x6c02b802913be 0x198c00080bb02a2 0x17c04b4029802e 0x131c18c82550232) (w 0x129c432834d06a2 0x16540a8801b13be 0x198c00f80010052 0xdc2454029802e))) (q (q (w 0x1fbc0a8801b0e7a 0x192c17e80291036 0xb5c3228483002e 0x5e00f800b0002) (w 0x6dc023804500dd 0xa616b84830a52 0x131c08c813f0019 0x15c1658a6101e2)) (q (w 0x102006c1550176 0x4253800d02b2 0x44423887e70016 0x1aac325801f0a82) (w 0xca006c0170002 0xadc15d80d7021e 0x2ec00687e512be 0x29c3558663002e))))) (q (q (q (q (w 0x115401c400d8002 0x2442538021013e 0x5c00086ab001a 0xa401880050c96) (w 0x416b816f002e 0x23640d5400d8016 0xd3c33a82eb0616 0x5840b1834d009e)) (q (w 0x1b2200bc1510f2a 0x5c4a986750412 0x51c3ca816102c6 0x5e005801f02a2) (w 0x1b6439680750d75 0x58c00b867504b2 0x5440a3879502c2 0x25e200bc00b0c8a))) (q (q (w 0x294412c801101d6 0x198c17f8b5d0cea 0xbf40a881470f2a 0x7c00680170c96) (w 0xa400040118016 0x83200bc0110016 0x18a010c54108e2 0x141426989a90326)) (q (w 0x98c27c81268053 0x131c0a6814f0a7a 0x814530870b002a 0x401083cf0e6a) (w 0x11c402e83db0256 0x166c00586450a82 0x29840ac4021803e 0x1504238802109a6)))) (q (q (q (w 0x86005801f0b36 0x1ddc29e80fd09d1 0x2dc0a6814f09f2 0x1cc439a8763002a) (w 0x1f640058645079e 0x1f9400084a70876 0xc642ee802c802b 0x91c4d489890066)) (q (w 0x29c1ff850709d2 0x52016c001094e 0x843f2802d0052 0x1f6421d84a70256) (w 0x7c00086ab0046 0x15200ac00b0c96 0x4400b80150d56 0x3400584830002))) (q (q (w 0x2e0c080248003 0x3600089ff0f4d 0x4600180e112b9 0x20bc00e804d01c9) (w 0x40b780bb02ba 0x33c0d98156802b 0x29c0b780bb0576 0x10c00a800909d6)) (q (w 0x5605d816f00ae 0xf2008c0330021 0x1ec06c80330366 0x117c0b780bb00a6) (w 0x4200bc001014e 0x252406b4011814e 0x6cc15d82b70202 0x5433180170022))))))))) (q (q (q (q (q (w 0x151c19f80a700ae 0x5440b780bb0ade 0x6bc4e14015800a 0xd417380dd069a) (w 0x5e0a8816f0176 0x20bc00b86f510ad 0xac0178ac3000e 0x14000856f002a)) (q (w 0x5d40d880cc802b 0xaec15b805b0676 0x29c02b80110366 0xbc008c16f0176) (w 0x140008547109a 0x5619f80150036 0x1e4001805b0361 0x5bc05d80a7004e))) (q (q (w 0x5400987ec8007 0x5d400140158002 0x6d415b82bb0676 0xe0b780bb00ae) (w 0x151c00881350015 0x54015816f0006 0xba001c001000a 0xe00a800308be)) (q (w 0x4c42b803b0fd9 0x4407800f0012 0x85a005c0050006 0x6405988ef0116) (w 0x46458b853d00ce 0xb2c5308051098e 0x1e2c12a813b02ca 0x2cfc08b89770476)))) (q (q (q (w 0x1aac3f681510b3e 0x10ec25388530396 0xc00083d5105e 0x2e000800b1076) (w 0x249420184fb0259 0x166c0a980b108c2 0x166c449800c8023 0x2cb419a400d8006)) (q (w 0xf8c5d983710a6a 0x168c4a180f90032 0x694006884b0bce 0x1c9439787590eca) (w 0x7b4082836d067a 0x1a43ca81010206 0x3c320815f0cea 0xc04380610b36))) (q (q (w 0x34a00ac0050002 0xc2cd800d0386 0xf8c26382ec801b 0x110c4a180190706) (w 0x212c05a85e7046a 0x1d04392833d001a 0x1e241b686bd0ec6 0x1a4c06c80db140a)) (q (w 0x19d400a811f0246 0x2c04380a700c2 0x1904004815f0f2a 0xec0028003001e) (w 0x25dc1348b3e8013 0x5842cf84df14c2 0x3c0af80091006 0x2600280030002))))) (q (q (q (w 0x1bc3f187e70021 0x3c00980090fb2 0x1e72004c0050006 0x2ac29681dd0d9e) (w 0x150430c8443089a 0x139c2e18aad1066 0x29843a484c709a6 0x10fc09d864f05a6)) (q (w 0xc6412a82570f02 0x2cfc33a8977022e 0x1f8432081510b3e 0x20c441a82310316) (w 0x2ec00580130012 0x1a7c00280030002 0x26000802b0016 0xc002800f0461))) (q (q (w 0x117c004400b8002 0x166c003800a801b 0xc0008009108a 0x1a940ae400f800a) (w 0x21142cd80070dea 0x1400180090002 0xbc00087ed001e 0xbc422400f801a)) (q (w 0x60008005001a 0x166c00386ab0015 0xc004800f0002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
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
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  intro h12 h14 h15 h28 h44 h58 h60 h64 h76 h79 h81 h91 h100 h120 h123 h128 h188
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
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753601 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4090,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1048 21),(R u37 Z1959 37),(R u128 (R u120 Z2903 120) 128)⟩,⟨(R u100 Z183 100),(R u57 Z1254 57),Z2169,Z3225⟩,⟨Z512,(R u14 Z1517 14),Z2388,Z3525⟩,⟨Z903,Z1757,(R Z2620 u179 179),Z3909⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z4123,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R u21 Z1081 21),Z2011,(R u121 Z2934 121)⟩,⟨(R Z375 u136 136),Z1335,Z2250,(R u128 (R u120 Z3299 120) 128)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R Z1576 u15 15) u27 27),(R u79 Z2426 79),Z3635⟩,⟨(R Z933 u81 81),Z1808,Z2677,Z4005⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4143,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u120 Z2057 120),(R u60 (R u57 Z3002 57) 60)⟩,⟨(R u1 Z417 1),(R u91 Z1421 91),(R u101 Z2317 101),Z3351⟩,⟨(R u79 Z759 79),Z1608,(R u57 Z2490 57),Z3691⟩,⟨Z990,(R u100 Z1869 100),(R u101 (R u85 Z2746 85) 101),Z4035⟩⟩,⟨⟨(R u65 Z126 65),(R Z1205 u56 56),Z2124,(R u121 Z3150 121)⟩,⟨(R u14 Z465 14),(R u85 Z1490 85),Z2346,Z3488⟩,⟨Z797,(R u37 (R u1 Z1678 1) 37),Z2586,Z3823⟩,⟨Z1021,(R u101 (R Z1904 u69 69) 101),Z2824,Z4070⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4094,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1057 21),(R u37 Z1970 37),(R u57 Z2921 57)⟩,⟨Z286,(R u121 Z1271 121),(R (R Z2191 u44 44) u171 171),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u91 (R u79 Z550 79) 91),Z1527,(R Z2404 u15 15),Z3550⟩,⟨Z920,Z1782,(R Z2641 u123 123),Z3916⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4127,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1103 85),(R (R Z2037 u36 36) u56 56),(R u121 Z2942 121)⟩,⟨Z385,Z1339,(R (R Z2272 u76 76) u124 124),(R u128 Z3306 128)⟩,⟨(R u79 Z656 79),(R u79 Z1582 79),Z2435,Z3644⟩,⟨Z946,(R u100 Z1846 100),(R u120 (R u100 Z2685 100) 120),Z4017⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4149,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1166 85),(R u57 Z2074 57),Z3105⟩,⟨(R u65 Z434 65),(R (R Z1446 u76 76) u124 124),Z2330,Z3373⟩,⟨(R u79 Z775 79),(R (R Z1627 u28 28) u160 160),Z2541,Z3697⟩,⟨Z1002,(R u37 Z1880 37),Z2773,Z4040⟩⟩,⟨⟨(R u65 Z130 65),(R u120 Z1218 120),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3178⟩,⟨(R u14 (R u12 Z472 12) 14),Z1501,Z2356,Z3495⟩,⟨(R (R Z829 u76 76) u78 78),(R u101 (R u65 Z1704 65) 101),Z2591,Z3866⟩,⟨Z1027,(R u37 Z1908 37),(R u120 Z2838 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4102,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1064 85),(R Z1983 u167 167),(R u57 Z2925 57)⟩,⟨(R u79 Z331 79),Z1305,(R (R Z2195 u44 44) u171 171),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u79 Z556 79),Z1544,(R u79 Z2412 79),Z3559⟩,⟨Z924,(R Z1788 u36 36),(R Z2646 u123 123),Z3987⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4133,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1109 85),Z2046,(R u121 Z2977 121)⟩,⟨Z401,(R u91 Z1375 91),(R u37 Z2284 37),Z3318⟩,⟨(R u14 Z684 14),(R u79 Z1587 79),(R (R Z2457 u44 44) u176 176),Z3661⟩,⟨Z969,(R u100 Z1852 100),Z2700,Z4023⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4159,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u85 Z1171 85),(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨(R u65 Z443 65),(R u21 Z1456 21),(R u14 Z2336 14),Z3388⟩,⟨(R u14 (R u12 Z789 12) 14),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2553,Z3773⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1889 101),(R u120 Z2791 120),Z4044⟩⟩,⟨⟨(R u12 Z149 12),(R u120 Z1224 120),Z2152,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R u14 Z478 14),Z1507,Z2367,Z3501⟩,⟨(R u21 (R u1 Z849 1) 21),(R Z1734 u36 36),Z2600,Z3898⟩,⟨Z1037,(R u37 Z1912 37),Z2849,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4117,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1076,(R u101 Z1997 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨(R u79 Z346 79),(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2219 u123 123),(R u128 (R u120 Z3292 120) 128)⟩,⟨(R u12 Z567 12),Z1553,(R u79 Z2418 79),Z3612⟩,⟨Z928,(R u100 Z1798 100),(R u60 Z2656 60),Z3997⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4139,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R u120 Z2051 120),(R u121 Z2981 121)⟩,⟨Z406,(R (R u91 Z1390 91) u123 123),(R u101 Z2304 101),Z3323⟩,⟨(R (R u14 Z692 14) u142 142),(R u91 (R u79 Z1596 79) 91),(R u128 Z2467 128),Z3668⟩,⟨(R u91 Z980 91),(R u100 Z1865 100),(R u37 (R u21 Z2720 21) 37),Z4028⟩⟩,⟨⟨(R u65 Z115 65),Z1188,(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨Z459,(R u85 Z1475 85),(R u14 Z2342 14),Z3430⟩,⟨(R u14 Z793 14),Z1659,(R (R Z2565 u58 58) u178 178),Z3817⟩,⟨Z1017,(R u101 Z1895 101),Z2796,Z4065⟩⟩,⟨⟨(R Z164 u36 36),Z1229,Z2165,(R u128 Z3199 128)⟩,⟨(R (R Z506 u76 76) u78 78),Z1513,Z2382,Z3519⟩,⟨Z897,(R u100 Z1752 100),(R Z2616 u179 179),Z3904⟩,⟨Z1041,(R u101 Z1933 101),(R u128 (R u120 Z2896 120) 128),Z4086⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4091,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1049 21),(R u37 Z1960 37),(R u128 (R u120 Z2905 120) 128)⟩,⟨(R u100 Z186 100),(R Z1256 u27 27),Z2170,Z3226⟩,⟨(R u12 Z516 12),Z1518,Z2390,Z3545⟩,⟨Z904,Z1758,Z2627,Z3911⟩⟩,⟨⟨⟨Z35,Z4124,Z35,Z35⟩,(R u21 Z1082 21),Z2020,(R u121 Z2939 121)⟩,⟨(R Z378 u136 136),Z1336,(R u100 Z2251 100),(R u128 Z3300 128)⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),(R (R Z1578 u15 15) u27 27),(R u79 Z2427 79),Z3639⟩,⟨(R Z934 u81 81),Z1809,(R u120 (R u100 Z2679 100) 120),Z4006⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4146,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),Z2064,(R u57 Z3010 57)⟩,⟨(R u1 Z420 1),(R u91 Z1422 91),(R u101 Z2320 101),Z3352⟩,⟨(R u79 Z771 79),Z1609,Z2511,Z3692⟩,⟨Z992,(R u100 Z1870 100),Z2753,Z4036⟩⟩,⟨⟨(R u65 Z127 65),(R Z1206 u56 56),Z2135,Z3158⟩,⟨Z469,(R u85 Z1493 85),(R u14 Z2347 14),Z3489⟩,⟨(R u79 Z811 79),(R u101 (R u65 Z1692 65) 101),Z2588,Z3824⟩,⟨Z1022,Z1905,(R Z2829 u56 56),Z4071⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4099,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u57 Z2922 57)⟩,⟨Z289,(R u121 (R u91 Z1274 91) 121),(R (R Z2192 u44 44) u171 171),(R (R Z3233 u64 64) u191 191)⟩,⟨(R u79 Z551 79),Z1533,(R Z2406 u15 15),Z3551⟩,⟨Z921,Z1784,(R Z2642 u123 123),Z3917⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1104 85),(R u100 Z2042 100),(R u121 Z2943 121)⟩,⟨Z387,Z1340,Z2276,(R u128 (R u120 Z3310 120) 128)⟩,⟨(R u79 Z657 79),(R u91 Z1584 91),Z2437,Z3645⟩,⟨(R Z957 u27 27),(R u100 Z1847 100),(R u120 Z2686 120),Z4019⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4152,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1167 85),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨(R u65 Z437 65),Z1447,Z2332,Z3375⟩,⟨(R u79 Z776 79),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2547,Z3752⟩,⟨Z1008,(R u37 Z1882 37),(R Z2776 u56 56),Z4041⟩⟩,⟨⟨Z139,Z1219,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z473 12),(R u14 Z1503 14),Z2358,Z3496⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,Z2592,Z3868⟩,⟨Z1029,(R u37 Z1909 37),(R u120 Z2839 120),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4114,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1068 85),(R u101 Z1986 101),(R u57 Z2926 57)⟩,⟨(R u79 Z334 79),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2201,(R Z3237 u191 191)⟩,⟨(R u91 (R u79 Z557 79) 91),(R Z1549 u78 78),Z2413,Z3560⟩,⟨Z925,(R Z1789 u36 36),Z2647,Z3989⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4134,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),(R u100 Z2048 100),(R u121 Z2978 121)⟩,⟨Z402,(R u91 Z1381 91),(R u37 Z2287 37),Z3319⟩,⟨(R u14 Z687 14),(R u91 (R u79 Z1591 79) 91),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663⟩,⟨(R u91 Z970 91),(R u100 Z1853 100),(R u37 (R u21 Z2710 21) 37),Z4024⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4160,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1180,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨(R u65 Z447 65),(R u21 Z1458 21),(R u14 Z2339 14),Z3422⟩,⟨(R u14 (R u12 Z790 12) 14),(R u128 Z1647 128),Z2560,Z3810⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1890 101),(R u120 Z2792 120),Z4045⟩⟩,⟨⟨(R u12 Z152 12),(R u120 Z1226 120),Z2156,(R u128 Z3187 128)⟩,⟨Z479,(R u14 Z1510 14),Z2369,Z3503⟩,⟨Z883,(R Z1735 u36 36),Z2606,Z3900⟩,⟨Z1038,(R u37 Z1913 37),Z2850,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4118,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1077 21),(R u101 Z1998 101),(R u121 Z2931 121)⟩,⟨Z353,Z1325,(R Z2220 u123 123),(R u128 Z3293 128)⟩,⟨(R u12 Z570 12),Z1557,Z2420,Z3613⟩,⟨Z929,(R u100 Z1799 100),(R u60 Z2662 60),Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4140,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z2982 121)⟩,⟨(R u1 Z408 1),(R (R u91 Z1391 91) u123 123),(R u101 Z2310 101),Z3325⟩,⟨(R (R u14 Z693 14) u142 142),(R u91 Z1597 91),(R u128 Z2477 128),Z3670⟩,⟨(R u91 Z982 91),(R u100 Z1866 100),(R u101 (R u85 Z2736 85) 101),Z4029⟩⟩,⟨⟨(R u65 Z116 65),Z1193,(R u121 Z2109 121),(R u121 Z3138 121)⟩,⟨(R u14 (R u12 Z460 12) 14),(R u85 Z1482 85),Z2343,Z3445⟩,⟨(R u12 Z794 12),(R u37 (R u1 Z1666 1) 37),(R (R Z2566 u58 58) u178 178),Z3818⟩,⟨Z1018,(R u101 Z1896 101),Z2797,Z4066⟩⟩,⟨⟨(R u100 Z174 100),Z1235,Z2166,(R u128 Z3200 128)⟩,⟨(R (R Z507 u76 76) u78 78),(R u14 Z1514 14),Z2383,Z3521⟩,⟨Z898,(R u100 Z1753 100),(R Z2617 u179 179),Z3905⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u128 (R u120 Z2899 120) 128),Z4087⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4092,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1050 21),(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨(R Z270 u5 5),(R u121 (R u91 Z1265 91) 121),Z2181,Z3227⟩,⟨(R u12 Z521 12),(R u14 Z1519 14),Z2394,Z3546⟩,⟨Z906,Z1763,Z2632,Z3912⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4125,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u21 Z1083 21),Z2026,(R u121 Z2940 121)⟩,⟨(R Z379 u136 136),Z1337,(R u100 Z2254 100),(R u128 (R u120 Z3304 120) 128)⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R (R Z1579 u15 15) u27 27),(R u79 Z2428 79),Z3641⟩,⟨Z936,Z1811,(R u120 Z2680 120),Z4013⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4147,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u57 Z2067 57),(R u57 Z3011 57)⟩,⟨(R u1 Z421 1),(R u91 Z1425 91),Z2325,Z3359⟩,⟨(R u79 Z772 79),Z1614,(R u121 Z2516 121),Z3694⟩,⟨Z995,(R u37 Z1874 37),Z2770,Z4037⟩⟩,⟨⟨(R u65 Z128 65),Z1213,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3166⟩,⟨(R u14 (R u12 Z470 12) 14),Z1496,(R u14 Z2348 14),Z3491⟩,⟨(R u79 Z812 79),(R u101 (R u65 Z1698 65) 101),Z2589,Z3825⟩,⟨Z1024,(R u37 Z1906 37),(R Z2830 u56 56),Z4072⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4100,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1060 85),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨(R (R Z298 u69 69) u78 78),(R u121 (R u91 Z1277 91) 121),(R (R Z2193 u44 44) u171 171),(R (R Z3234 u64 64) u191 191)⟩,⟨(R u91 Z554 91),Z1537,(R Z2408 u15 15),Z3555⟩,⟨Z922,Z1785,(R Z2644 u123 123),Z3981⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4131,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u85 Z1107 85),(R u120 (R u100 Z2043 100) 120),(R u121 Z2944 121)⟩,⟨Z396,(R u91 Z1369 91),(R u37 Z2278 37),(R u128 (R Z3313 u124 124) 128)⟩,⟨(R u79 Z660 79),(R u91 (R u79 Z1585 79) 91),Z2439,Z3649⟩,⟨(R Z962 u27 27),(R u100 Z1848 100),(R u100 Z2689 100),Z4020⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4153,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1168 85),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R u65 Z440 65),(R u21 Z1449 21),(R u14 Z2333 14),Z3378⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),Z2548,Z3755⟩,⟨(R (R Z1010 u28 28) u148 148),(R u37 Z1885 37),(R Z2777 u56 56),Z4042⟩⟩,⟨⟨Z141,(R u120 Z1221 120),Z2144,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z474 12),Z1504,Z2361,Z3498⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,Z2593,Z3870⟩,⟨Z1032,(R u37 Z1910 37),(R u120 Z2840 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4115,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1073 85),(R u101 Z1995 101),(R u57 Z2927 57)⟩,⟨(R u79 Z335 79),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2214,(R u128 Z3246 128)⟩,⟨(R u91 Z558 91),(R Z1550 u78 78),(R u79 Z2415 79),Z3608⟩,⟨Z926,(R u100 Z1796 100),(R u60 Z2649 60),Z3990⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4135,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R u120 (R u100 Z2049 100) 120),(R u121 Z2979 121)⟩,⟨Z404,(R u91 Z1384 91),(R u37 Z2290 37),Z3321⟩,⟨(R u14 Z689 14),(R u91 Z1592 91),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u91 Z971 91),(R u100 Z1854 100),(R u37 (R u21 Z2716 21) 37),Z4025⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4161,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1182,(R u121 Z2100 121),Z3129⟩,⟨(R u65 Z450 65),(R u21 Z1461 21),Z2340,Z3425⟩,⟨(R u14 Z791 14),(R u128 Z1650 128),(R (R Z2562 u58 58) u178 178),Z3811⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1892 101),(R u120 Z2793 120),Z4048⟩⟩,⟨⟨(R u12 Z155 12),(R u120 Z1227 120),Z2163,(R u128 Z3188 128)⟩,⟨Z495,Z1511,Z2372,Z3506⟩,⟨Z894,(R u100 Z1749 100),Z2613,Z3901⟩,⟨Z1039,(R u37 Z1914 37),Z2858,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4119,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1078 21),(R u101 Z2000 101),(R u121 Z2932 121)⟩,⟨Z365,Z1328,(R Z2221 u123 123),(R u128 Z3294 128)⟩,⟨(R (R (R u12 Z587 12) u44 44) u140 140),Z1562,(R u79 Z2421 79),Z3632⟩,⟨(R Z930 u81 81),(R u100 Z1800 100),(R u120 Z2674 120),Z4001⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4141,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),(R u100 Z2055 100),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u1 Z414 1),(R (R u91 Z1392 91) u123 123),(R u101 Z2311 101),Z3327⟩,⟨(R (R u14 Z697 14) u142 142),(R u91 (R u79 Z1598 79) 91),Z2483,Z3689⟩,⟨(R Z985 u81 81),(R u100 Z1867 100),(R u101 (R u85 Z2742 85) 101),Z4032⟩⟩,⟨⟨(R u65 Z117 65),Z1196,Z2112,(R u121 Z3143 121)⟩,⟨(R u12 Z462 12),(R u85 Z1487 85),(R u14 Z2344 14),Z3446⟩,⟨(R u12 Z795 12),(R u37 (R u1 Z1672 1) 37),(R (R Z2567 u58 58) u178 178),Z3820⟩,⟨Z1019,(R u101 Z1898 101),Z2806,Z4068⟩⟩,⟨⟨(R u100 Z177 100),(R u57 Z1242 57),Z2167,Z3209⟩,⟨(R (R Z508 u76 76) u78 78),Z1515,Z2385,Z3522⟩,⟨Z899,(R u100 Z1754 100),(R Z2618 u179 179),Z3907⟩,⟨(R u21 Z1045 21),Z1957,(R u128 (R u120 Z2900 120) 128),Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4093,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u21 Z1052 21),(R u37 Z1969 37),(R u57 Z2919 57)⟩,⟨Z285,(R u121 Z1268 121),Z2188,Z3231⟩,⟨(R (R Z538 u15 15) u27 27),(R u14 Z1520 14),Z2399,Z3547⟩,⟨Z908,Z1765,Z2639,Z3913⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4126,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1085 21),(R (R Z2034 u36 36) u56 56),(R u121 Z2941 121)⟩,⟨Z381,Z1338,(R u100 Z2260 100),(R u128 (R u120 Z3305 120) 128)⟩,⟨(R (R Z644 u5 5) u15 15),(R u91 Z1580 91),Z2429,Z3642⟩,⟨Z943,Z1817,(R u100 Z2683 100),Z4015⟩⟩,⟨⟨⟨Z88,Z4148,Z88,Z88⟩,(R u85 Z1157 85),(R u57 Z2070 57),(R u57 Z3013 57)⟩,⟨(R Z429 u137 137),Z1431,Z2329,Z3372⟩,⟨(R u79 Z773 79),Z1620,(R Z2537 u81 81),Z3696⟩,⟨Z1001,(R u37 Z1878 37),Z2771,Z4039⟩⟩,⟨⟨(R u65 Z129 65),(R u120 Z1215 120),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3168⟩,⟨(R u14 (R u12 Z471 12) 14),Z1500,(R u14 Z2349 14),Z3493⟩,⟨(R u79 Z813 79),(R u101 (R u65 Z1703 65) 101),Z2590,Z3854⟩,⟨Z1026,(R u37 Z1907 37),(R u120 Z2837 120),Z4073⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4101,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u85 Z1062 85),(R u37 Z1974 37),(R u57 Z2924 57)⟩,⟨(R (R Z321 u5 5) u15 15),Z1288,(R (R Z2194 u44 44) u171 171),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u91 (R u79 Z555 79) 91),Z1539,Z2409,Z3557⟩,⟨Z923,(R Z1787 u36 36),(R Z2645 u123 123),Z3983⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4132,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1108 85),(R u100 Z2044 100),(R (R u121 Z2945 121) u123 123)⟩,⟨Z400,(R u91 Z1372 91),(R u37 Z2281 37),Z3317⟩,⟨(R (R Z669 u69 69) u78 78),(R u91 Z1586 91),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3651⟩,⟨(R u91 Z967 91),(R u100 Z1851 100),(R u120 (R u100 Z2692 100) 120),Z4021⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4158,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u85 Z1170 85),Z2086,(R u57 Z3112 57)⟩,⟨(R u65 Z441 65),(R u21 Z1452 21),Z2335,Z3380⟩,⟨(R u14 (R u12 Z788 12) 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3756⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 (R Z1888 u5 5) 37),(R u120 Z2790 120),Z4043⟩⟩,⟨⟨(R u12 Z146 12),(R u120 Z1223 120),Z2147,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨(R u12 Z475 12),(R u14 Z1506 14),Z2366,Z3500⟩,⟨(R u21 (R u1 Z847 1) 21),Z1732,Z2594,Z3872⟩,⟨Z1036,(R u37 Z1911 37),(R u120 Z2841 120),Z4081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4116,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1996 101),(R u57 Z2928 57)⟩,⟨(R u79 Z343 79),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2217 u123 123),(R Z3263 u123 123)⟩,⟨(R u12 Z566 12),(R Z1552 u78 78),(R u79 Z2417 79),Z3610⟩,⟨Z927,(R u100 Z1797 100),Z2651,Z3995⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4136,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R u100 Z2050 100),(R u121 Z2980 121)⟩,⟨Z405,(R (R u91 Z1389 91) u123 123),(R u37 Z2291 37),Z3322⟩,⟨(R u14 Z690 14),(R u79 Z1595 79),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u91 Z979 91),(R u100 Z1862 100),(R u37 (R u21 Z2719 21) 37),Z4027⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4167,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1187,(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨Z455,(R u21 Z1462 21),Z2341,Z3427⟩,⟨(R u14 Z792 14),Z1653,(R (R Z2563 u58 58) u178 178),Z3816⟩,⟨Z1016,(R u101 Z1894 101),(R u120 Z2794 120),Z4049⟩⟩,⟨⟨(R u12 Z158 12),(R u120 Z1228 120),Z2164,(R u128 Z3198 128)⟩,⟨Z505,(R u14 Z1512 14),(R Z2379 u78 78),Z3517⟩,⟨Z896,(R u100 Z1750 100),(R Z2615 u179 179),Z3903⟩,⟨Z1040,(R u101 Z1932 101),(R u128 (R u120 Z2887 120) 128),Z4085⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4122,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1080 21),Z2009,(R u121 Z2933 121)⟩,⟨Z372,Z1334,(R Z2222 u123 123),(R u128 (R u120 Z3298 120) 128)⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),(R (R Z1574 u15 15) u27 27),(R u79 Z2424 79),Z3633⟩,⟨(R Z932 u81 81),(R u100 Z1801 100),(R u100 Z2676 100),Z4003⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4142,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),(R u120 (R u100 Z2056 100) 120),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u1 Z415 1),(R (R u91 Z1393 91) u123 123),(R u101 Z2316 101),Z3328⟩,⟨(R u79 Z755 79),Z1606,Z2488,Z3690⟩,⟨Z989,(R u100 Z1868 100),(R u101 (R u85 Z2745 85) 101),Z4033⟩⟩,⟨⟨(R u65 Z118 65),Z1199,Z2117,(R u121 Z3144 121)⟩,⟨(R u12 Z463 12),(R u85 Z1488 85),(R u14 Z2345 14),Z3447⟩,⟨(R u12 Z796 12),(R u37 (R u1 Z1677 1) 37),Z2574,Z3821⟩,⟨Z1020,(R u101 Z1901 101),Z2823,Z4069⟩⟩,⟨⟨(R u100 Z180 100),(R u57 Z1245 57),Z2168,Z3211⟩,⟨(R (R Z511 u76 76) u78 78),(R u14 Z1516 14),Z2387,Z3524⟩,⟨Z901,Z1755,(R Z2619 u179 179),Z3908⟩,⟨(R u21 Z1046 21),Z1958,(R u120 Z2901 120),Z4089⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
