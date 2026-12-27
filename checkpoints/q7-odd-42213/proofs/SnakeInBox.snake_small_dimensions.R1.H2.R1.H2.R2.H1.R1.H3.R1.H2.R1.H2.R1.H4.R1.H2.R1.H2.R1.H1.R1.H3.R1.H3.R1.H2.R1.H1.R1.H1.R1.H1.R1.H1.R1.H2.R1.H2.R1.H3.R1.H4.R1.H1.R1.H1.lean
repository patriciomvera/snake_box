import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s2613628 : Store4 := (node (node (node (node (node (lf 57349) (lf 1107989974220161190) (lf 140202833862871) (lf 3195211)) (node (lf 3422724115) (lf 869299194305052832) (lf 128108608430249) (lf 105565330604086)) (node (lf 56628003282983) (lf 14631420108) (lf 16712130775) (lf 56628003282983)) (node (lf 7449485359) (lf 46734814781461) (lf 3178761) (lf 7449485359))) (node (node (lf 13221568645) (lf 4362575931) (lf 53332622934096) (lf 3162467)) (node (lf 14295670933) (lf 14295867589) (lf 69826438291503) (lf 123158724870216)) (node (lf 127005338427527) (lf 6376005711) (lf 1040507) (lf 127005338427527)) (node (lf 11215908654132681342992) (lf 51682885648406) (lf 3293467) (lf 11215908654132681342992))) (node (node (lf 13356032135) (lf 69823216705591) (lf 1062977070576468132) (lf 3187075)) (node (lf 119859250946194) (lf 127008023060679) (lf 1153051262549885104) (lf 119859250946194)) (node (lf 468400752277356552) (lf 1712209) (lf 2089087) (lf 468400752277356552)) (node (lf 11289668611578937106450) (lf 14832853147) (lf 3326247) (lf 11289668611578937106450))) (node (node (lf 13490004101) (lf 17114341567) (lf 8781695141208057757862) (lf 1884262)) (node (lf 15101075617) (lf 468418346611146760) (lf 2023603) (lf 15101075617)) (node (lf 7315267629) (lf 15101206729) (lf 141304358772929) (lf 7315267629)) (node (lf 846776247694688404) (lf 121510666338508) (lf 3277119) (lf 846776247694688404)))) (node (node (node (lf 1106053) (lf 1107989974220161190) (lf 17114603743) (lf 3178833)) (node (lf 14161191059) (lf 1153027620096835744) (lf 16712016073) (lf 123157516910646)) (node (lf 56628540203047) (lf 7315529805) (lf 17114783927) (lf 56628540203047)) (node (lf 4058562945784431820814) (lf 46734747664404) (lf 3178765) (lf 4058562945784431820814))) (node (node (lf 13221666949) (lf 4362575917) (lf 1153045214564942032) (lf 3342691)) (node (lf 47832446984199) (lf 1630279) (lf 16040911055) (lf 123159530176596)) (node (lf 1035927981531652230) (lf 5302181903) (lf 8523833403) (lf 1035927981531652230)) (node (lf 106114751766697) (lf 122060220809414) (lf 3293473) (lf 106114751766697))) (node (node (lf 40134925950983) (lf 11732696719620923932726) (lf 1892455) (lf 100065222246416)) (node (lf 1318945) (lf 127008023044231) (lf 811091) (lf 1318945)) (node (lf 1044931881915957384) (lf 44535388905489) (lf 69827176546366) (lf 1044931881915957384)) (node (lf 12550856883) (lf 53332555817045) (lf 3260715) (lf 12550856883))) (node (node (lf 7379454313395251101828) (lf 12819292335) (lf 1908841) (lf 100066832859176)) (node (lf 29140078338053) (lf 1044949476249747652) (lf 1859795) (lf 29140078338053)) (node (lf 4094009357) (lf 6107603027) (lf 1157564758855778496) (lf 4094009357)) (node (lf 9002857884217955877012) (lf 69825498701915) (lf 3178821) (lf 9002857884217955877012)))) (node (node (node (lf 1409359877) (lf 8254906427) (lf 140202699579599) (lf 3277139)) (node (lf 46732801122309) (lf 46734143692805) (lf 1941613) (lf 116561118134336)) (node (lf 10847144907794660253702) (lf 14027432133) (lf 2039929) (lf 10847144907794660253702)) (node (lf 11745419407) (lf 1098999269653364884) (lf 3277077) (lf 11745419407))) (node (node (lf 4764803079) (lf 106115557138605) (lf 1153045214564843680) (lf 3244397)) (node (lf 10738630792) (lf 47833655336967) (lf 140203773452495) (lf 123159664394326)) (node (lf 57727112241189) (lf 4058707078566841466894) (lf 139654822838458) (lf 57727112241189)) (node (lf 11879653521) (lf 1108007568553951430) (lf 3227941) (lf 11879653521))) (node (node (lf 9740205138888510980100) (lf 106115691405495) (lf 56631493189671) (lf 1376296)) (node (lf 158336117375009) (lf 1646665) (lf 2023669) (lf 158336117375009)) (node (lf 483375) (lf 123709085573321) (lf 9445881521099734106302) (lf 483375)) (node (lf 33538661834789) (lf 6510321749) (lf 3309873) (lf 33538661834789))) (node (node (lf 13892706439) (lf 9371810785588751548590) (lf 66527500509225) (lf 126455112319016)) (node (lf 12148088997) (lf 1044949476249731208) (lf 2040053) (lf 12148088997)) (node (lf 15906250925) (lf 12470404365078758055954) (lf 3219847) (lf 15906250925)) (node (lf 34638307680279) (lf 69825364451415) (lf 3342661) (lf 34638307680279)))) (node (node (node (lf 4630683653) (lf 12550824091) (lf 1843297) (lf 3277151)) (node (lf 14295408787) (lf 112713432342661) (lf 15906480301) (lf 136352327729216)) (node (lf 100616656707719) (lf 15906480325) (lf 136905708437736) (lf 100616656707719)) (node (lf 26941189333009) (lf 1761367) (lf 3227927) (lf 26941189333009))) (node (node (lf 11208302727) (lf 69823350956091) (lf 15637979301) (lf 3285391)) (node (lf 1310856) (lf 12027736546106405347334) (lf 1153052362330144976) (lf 139653010145376)) (node (lf 216195324652584968) (lf 16040714439) (lf 8188166204) (lf 216195324652584968)) (node (lf 3959857203) (lf 6376087635) (lf 3211559) (lf 3959857203))) (node (node (lf 13490004103) (lf 12953575607) (lf 468430992672604198) (lf 1638472)) (node (lf 15100813457) (lf 44535120437257) (lf 2007219) (lf 15100813457)) (node (lf 12483674284) (lf 123709085556937) (lf 9408965512754617893054) (lf 12483674284)) (node (lf 32988906012708) (lf 123709890978005) (lf 3244349) (lf 32988906012708))) (node (node (lf 2951695242168969052172) (lf 35738289143856) (lf 15638257865) (lf 109963242962996)) (node (lf 810742502202318980) (lf 181425459019852) (lf 2007221) (lf 810742502202318980)) (node (lf 8707709976289488437388) (lf 14698602707) (lf 3293443) (lf 8707709976289488437388)) (node (lf 34088551858198) (lf 123710025195735) (lf 3260743) (lf 34088551858198))))) (node (node (node (node (lf 155653) (lf 135252682399922) (lf 15101321431) (lf 3244363)) (node (lf 5570207763) (lf 1153027620231151792) (lf 2040041) (lf 109963377180726)) (node (lf 30239321546759) (lf 1679437) (lf 16712130743) (lf 30239321546759)) (node (lf 4228243495) (lf 51132995510293) (lf 3211529) (lf 4228243495))) (node (node (lf 10000375941) (lf 4094124085) (lf 53332622934048) (lf 3195235)) (node (lf 117110136283269) (lf 13758931077) (lf 1648378493358686254) (lf 126457259802696)) (node (lf 127005875298439) (lf 7449747535) (lf 1007707) (lf 127005875298439)) (node (lf 106114751783081) (lf 47834259308566) (lf 3178785) (lf 106114751783081))) (node (node (lf 1122313) (lf 69823216672815) (lf 1099005867595432100) (lf 3219847)) (node (lf 14966841505) (lf 118210990497927) (lf 1007715) (lf 14966841505)) (node (lf 97318121824393) (lf 53331750412361) (lf 69827243532351) (lf 97318121824393)) (node (lf 12282405043) (lf 16846119067) (lf 3162411) (lf 12282405043))) (node (node (lf 11342585993) (lf 12819325111) (lf 9076843046387410583718) (lf 2031736)) (node (lf 1351717) (lf 114912455614661) (lf 2056419) (lf 1351717)) (node (lf 4094009381) (lf 15101206673) (lf 17249018081) (lf 4094009381)) (node (lf 1098981675319574692) (lf 123160135106764) (lf 3309887) (lf 1098981675319574692)))) (node (node (node (lf 1204357) (lf 4228358203) (lf 140202699612375) (lf 3211601)) (node (lf 945853788618653843) (lf 1613893) (lf 16712016041) (lf 126456051843126)) (node (lf 56628003266567) (lf 6241755205) (lf 16577781975) (lf 56628003266567)) (node (lf 11879702695) (lf 50583239688212) (lf 3244301) (lf 11879702695))) (node (node (lf 1105927) (lf 4094074925) (lf 1013431976714698912) (lf 3342697)) (node (lf 1252030384766599174) (lf 47834058006599) (lf 16040911023) (lf 126458065109076)) (node (lf 1384489) (lf 7449862223) (lf 17114816731) (lf 1384489)) (node (lf 11879686313) (lf 135254830145746) (lf 3326241) (lf 11879686313))) (node (node (lf 40133315338245) (lf 11732696719620923932718) (lf 61029942616135) (lf 105562780467216)) (node (lf 53330676293649) (lf 963883583378350214) (lf 811059) (lf 53330676293649)) (node (lf 1044931881915941000) (lf 53331750363153) (lf 69827176415294) (lf 1044931881915941000)) (node (lf 12282388627) (lf 6510321755) (lf 3309867) (lf 12282388627))) (node (node (lf 1207006484530044932) (lf 140200551833775) (lf 66527500755017) (lf 105564391079976)) (node (lf 1315075283132653572) (lf 936859236700815496) (lf 1859763) (lf 1315075283132653572)) (node (lf 7315365933) (lf 5704933395) (lf 3162371) (lf 7315365933)) (node (lf 1098981675319459988) (lf 53332690001999) (lf 3195205) (lf 1098981675319459988)))) (node (node (node (lf 2483101701) (lf 12819341499) (lf 14967038159) (lf 3178845)) (node (lf 1243022085866012676) (lf 1459208065542299652) (lf 200118431744044) (lf 117660629778496)) (node (lf 10847144912193109417990) (lf 14832771277) (lf 1153058410315284712) (lf 10847144912193109417990)) (node (lf 16040452239) (lf 1098995421161226388) (lf 3293461) (lf 16040452239))) (node (node (lf 2617434119) (lf 105565801365676) (lf 1153045214430625952) (lf 3309933)) (node (lf 10738630792) (lf 56629748359175) (lf 140203773452463) (lf 126458199326806)) (node (lf 26940786663433) (lf 14027448519) (lf 8255152189) (lf 26940786663433)) (node (lf 12953460881) (lf 1794139) (lf 3260709) (lf 12953460881))) (node (node (lf 9740205152082650513412) (lf 12953575611) (lf 61029808136231) (lf 1474612)) (node (lf 1319057) (lf 44535120453701) (lf 2056437) (lf 1319057)) (node (lf 163831125229612) (lf 14027448521) (lf 9445881521099733975230) (lf 163831125229612)) (node (lf 33538661834773) (lf 6510321741) (lf 3277107) (lf 33538661834773))) (node (node (lf 927837190414786694) (lf 1581121) (lf 1621353597059530792) (lf 139649252048936)) (node (lf 12148121765) (lf 647245) (lf 16712114389) (lf 12148121765)) (node (lf 12684992677) (lf 14430150867) (lf 3227907) (lf 12684992677)) (node (lf 30239992635415) (lf 69825364418639) (lf 3162439) (lf 30239992635415)))) (node (node (node (lf 4630814725) (lf 16845856923) (lf 53332690051153) (lf 3293535)) (node (lf 117110136283283) (lf 14295834821) (lf 15906480301) (lf 139650862661696)) (node (lf 127005875314855) (lf 13758931085) (lf 140754200477928) (lf 127005875314855)) (node (lf 35737416605737) (lf 52232641470487) (lf 3277079) (lf 35737416605737))) (node (node (lf 13355786375) (lf 35738356211759) (lf 15906414757) (lf 3309935)) (node (lf 10738630792) (lf 12027736550504854511622) (lf 1153052362330144944) (lf 136354877866086)) (node (lf 468400752277372964) (lf 13893165199) (lf 8188035132) (lf 468400752277372964)) (node (lf 3557187603) (lf 8255168603) (lf 3227943) (lf 3557187603))) (node (node (lf 9731907717) (lf 140200686117047) (lf 495453140528185382) (lf 1736788)) (node (lf 15101075617) (lf 468418346611163204) (lf 2056439) (lf 15101075617)) (node (lf 1417261) (lf 14027432137) (lf 17249067257) (lf 1417261)) (node (lf 32988906012692) (lf 123709890928845) (lf 3162431) (lf 32988906012692))) (node (node (lf 7674638256168252833928) (lf 35738289143840) (lf 15638257833) (lf 123157382692916)) (node (lf 1368103) (lf 1695949) (lf 16443416757) (lf 1368103)) (node (lf 1433647) (lf 14430134419) (lf 3318163) (lf 1433647)) (node (lf 30239925518358) (lf 140202833862875) (lf 3293511) (lf 30239925518358))))) (node (node (node (node (lf 155655) (lf 135252212596902) (lf 140202833862863) (lf 3293515)) (node (lf 3422740499) (lf 1153027620231151776) (lf 1908937) (lf 116560447045686)) (node (lf 56628540153895) (lf 5436448837) (lf 17114783975) (lf 56628540153895)) (node (lf 7449468967) (lf 50583239802948) (lf 3293449) (lf 7449468967))) (node (node (lf 13221601413) (lf 35738221977645) (lf 53332622835744) (lf 3228003)) (node (lf 954862087049461892) (lf 14295801989) (lf 1648386740299874350) (lf 139651399532616)) (node (lf 819750800968704134) (lf 6375989319) (lf 1007675) (lf 819750800968704134)) (node (lf 11879702697) (lf 51682885550102) (lf 3211553) (lf 11879702697))) (node (node (lf 22541129293831) (lf 11732417495893935570990) (lf 1099008066618687652) (lf 1179664)) (node (lf 122056529363086) (lf 127007083520135) (lf 1007699) (lf 122056529363086)) (node (lf 1044931881915957412) (lf 53331750412305) (lf 69826438225983) (lf 1044931881915957412)) (node (lf 12550840499) (lf 9224371956933029675162) (lf 3195179) (lf 12550840499))) (node (node (lf 13490069641) (lf 140200551866551) (lf 9076870068535266164902) (lf 2080894)) (node (lf 29140078370853) (lf 110514274869385) (lf 2056403) (lf 29140078370853)) (node (lf 3020201997) (lf 1728595) (lf 17249018049) (lf 3020201997)) (node (lf 1098981675319574676) (lf 1826911) (lf 3326271) (lf 1098981675319574676)))) (node (node (node (lf 1204359) (lf 4094124083) (lf 14967070935) (lf 3293521)) (node (lf 1220629) (lf 46734412161093) (lf 15638012073) (lf 139650191573046)) (node (lf 56628540137479) (lf 7315497029) (lf 16577781943) (lf 56628540137479)) (node (lf 12819243183) (lf 1098999269653364932) (lf 3178773) (lf 12819243183))) (node (node (lf 1543577607) (lf 11658630518499585720364) (lf 1153045214564941984) (lf 3178861)) (node (lf 1252047976952643590) (lf 56630151028807) (lf 17114718415) (lf 136353669906516)) (node (lf 26940786663461) (lf 6375989263) (lf 17114816699) (lf 26940786663461)) (node (lf 12953460909) (lf 135254360342726) (lf 3178789) (lf 12953460909))) (node (node (lf 40134925950981) (lf 11732696719620923899950) (lf 61029808365639) (lf 126453501706256)) (node (lf 158333969637392) (lf 1035941177416278150) (lf 679987) (lf 158333969637392)) (node (lf 385069) (lf 12396576851988690042896) (lf 69826371108926) (lf 385069)) (node (lf 12550824083) (lf 6241869909) (lf 3326251) (lf 12550824083))) (node (node (lf 9731956871) (lf 17114325175) (lf 66527500754985) (lf 109962437656616)) (node (lf 1315079681447600132) (lf 1044945627757707400) (lf 1728691) (lf 1315079681447600132)) (node (lf 11879686309) (lf 6107619411) (lf 3187075) (lf 11879686309)) (node (lf 1499191) (lf 69825498701911) (lf 3227973) (lf 1499191)))) (node (node (node (lf 4630585349) (lf 12819325083) (lf 17114587351) (lf 3211615)) (node (lf 1243039678052057092) (lf 1459212463857246212) (lf 1941709) (lf 123158187999296)) (node (lf 100617059377319) (lf 15906513101) (lf 1153058410315284712) (lf 100617059377319)) (node (lf 1450033) (lf 9003002017000365523092) (lf 3326229) (lf 1450033))) (node (node (lf 4764917767) (lf 1564735) (lf 23757373539) (lf 3342701)) (node (lf 1310868) (lf 56630687948871) (lf 1144045712428351662) (lf 139652339056726)) (node (lf 57727649128487) (lf 14966989007) (lf 7315628093) (lf 57727649128487)) (node (lf 1466419) (lf 6376104027) (lf 3309861) (lf 1466419))) (node (node (lf 9731907719) (lf 140200686117051) (lf 495453140528414790) (lf 1490998)) (node (lf 1581217) (lf 57729259987013) (lf 2007267) (lf 1581217)) (node (lf 1433773) (lf 15101206735) (lf 9445881521099197104318) (lf 1433773)) (node (lf 29140480991253) (lf 6241820749) (lf 3178813) (lf 29140480991253))) (node (node (lf 44533509529617) (lf 35738356260897) (lf 1908967) (lf 100067638165556)) (node (lf 11611185285) (lf 745549) (lf 16712114357) (lf 11611185285)) (node (lf 15906218149) (lf 14698586323) (lf 3252619) (lf 15906218149)) (node (lf 34638307581975) (lf 12913288357932669026382) (lf 3211591) (lf 34638307581975)))) (node (node (node (lf 10000343173) (lf 1548349) (lf 53332690051105) (lf 3318163)) (node (lf 12147925125) (lf 117111478853765) (lf 1957999) (lf 116561655005256)) (node (lf 127004935774343) (lf 1695823) (lf 140754200461544) (lf 127004935774343)) (node (lf 26941055115281) (lf 52232641372183) (lf 3293463) (lf 26941055115281))) (node (node (lf 11208351879) (lf 69823350956087) (lf 1099008067021586628) (lf 3342703)) (node (lf 155035032051730) (lf 118211393167559) (lf 1071986469257216176) (lf 139653412798566)) (node (lf 468396903785332744) (lf 16040714383) (lf 67077457805372) (lf 468396903785332744)) (node (lf 3959873587) (lf 4501428942933745877018) (lf 3260711) (lf 3959873587))) (node (node (lf 110510650499205) (lf 12953575599) (lf 9076870068535266394310) (lf 1753174)) (node (lf 12953329809) (lf 468414498119122952) (lf 2023651) (lf 12953329809)) (node (lf 3288703013) (lf 114912724066449) (lf 17249067233) (lf 3288703013)) (node (lf 29140413874196) (lf 123160135155924) (lf 3211583) (lf 29140413874196))) (node (node (lf 1204243) (lf 35738289045536) (lf 15638257865) (lf 126455917625396)) (node (lf 30239724216359) (lf 1794253) (lf 17114800375) (lf 30239724216359)) (node (lf 3288719399) (lf 14698569875) (lf 3326211) (lf 3288719399)) (node (lf 34088551759894) (lf 15101321435) (lf 3342663) (lf 34088551759894))))) (node (node (node (node (lf 141838207991812) (lf 135252682399910) (lf 15101321423) (lf 3342667)) (node (lf 10403094675) (lf 1153027620231053472) (lf 1908905) (lf 117659958689846)) (node (lf 56627600613383) (lf 6241787981) (lf 17114783959) (lf 56627600613383)) (node (lf 7449600047) (lf 50583239802900) (lf 3326217) (lf 7449600047))) (node (node (lf 11074183301) (lf 4362575925) (lf 53332488618016) (lf 3309923)) (node (lf 47832446984211) (lf 954875284611965060) (lf 17114718439) (lf 117661971955796)) (node (lf 1035923583082487942) (lf 7449731143) (lf 8523833435) (lf 1035923583082487942)) (node (lf 12953460911) (lf 1108007568553951430) (lf 3244321) (lf 12953460911))) (node (node (lf 40133315338247) (lf 96114251527134608856891438) (lf 1099008067021340836) (lf 98965710602256)) (node (lf 122058542678158) (lf 127008023109831) (lf 1007667) (lf 122058542678158)) (node (lf 1044928033423917192) (lf 53331750395977) (lf 69827176546398) (lf 1044928033423917192)) (node (lf 12148170899) (lf 1810525) (lf 3244331) (lf 12148170899))) (node (node (lf 13490266249) (lf 17114325179) (lf 9076870067985174806694) (lf 98967321215016)) (node (lf 29139809902597) (lf 114912455614601) (lf 2056371) (lf 29139809902597)) (node (lf 7315234853) (lf 5839167571) (lf 17248821441) (lf 7315234853)) (node (lf 1098977826827436180) (lf 53332690034775) (lf 3350935) (lf 1098977826827436180)))) (node (node (node (lf 9798992004) (lf 4228341811) (lf 17114587355) (lf 3227987)) (node (lf 46732801122323) (lf 42336097181701) (lf 15638012073) (lf 109964048269376)) (node (lf 10846928735012546469894) (lf 7315628109) (lf 16577650871) (lf 10846928735012546469894)) (node (lf 12819226791) (lf 990909030104334484) (lf 3227925) (lf 12819226791))) (node (node (lf 2617319431) (lf 106115557187765) (lf 9445746397716005126304) (lf 3195245)) (node (lf 10805747849) (lf 56630687899719) (lf 17114718383) (lf 139652204838996)) (node (lf 22542605918217) (lf 7449731087) (lf 16846119099) (lf 22542605918217)) (node (lf 12953460905) (lf 135254830145734) (lf 3195173) (lf 12953460905))) (node (node (lf 40134926016521) (lf 11732696719070832541742) (lf 61029808365607) (lf 139647641436176)) (node (lf 158336117121040) (lf 1035945575865442438) (lf 67076786634802) (lf 158336117121040)) (node (lf 483373) (lf 12396644407632502292496) (lf 9445881521099734106334) (lf 483373)) (node (lf 1482805) (lf 53332555767885) (lf 3178801) (lf 1482805))) (node (node (lf 13892722831) (lf 17114325167) (lf 57731273269289) (lf 123156577386536)) (node (lf 11611218085) (lf 1044949476249747592) (lf 9224480056518695862450) (lf 11611218085)) (node (lf 12685025453) (lf 5839151123) (lf 3195139) (lf 12685025453)) (node (lf 34638307680295) (lf 69825498701903) (lf 3293509) (lf 34638307680295)))) (node (node (node (lf 2483200005) (lf 16845889723) (lf 17114587343) (lf 3244383)) (node (lf 12147925139) (lf 13758963909) (lf 1941677) (lf 126456722931776)) (node (lf 127005338443943) (lf 14832738501) (lf 140754200477940) (lf 127005338443943)) (node (lf 35737416622121) (lf 1098999269653250196) (lf 3211543) (lf 35737416622121))) (node (node (lf 4765048839) (lf 35738356244535) (lf 1892579) (lf 3211631)) (node (lf 1212552) (lf 56630687883271) (lf 15906513073) (lf 126458870415456)) (node (lf 26940786647049) (lf 14966972615) (lf 8188166236) (lf 26940786647049)) (node (lf 3691421747) (lf 8255152219) (lf 3326245) (lf 3691421747))) (node (node (lf 11342520455) (lf 106115691372719) (lf 495453140528414758) (lf 1572928)) (node (lf 1843361) (lf 40136939708425) (lf 2007251) (lf 1843361)) (node (lf 1532079) (lf 123709085573265) (lf 9445881518900173848766) (lf 1532079)) (node (lf 33538661720085) (lf 12839366271999406669900) (lf 3195197) (lf 33538661720085))) (node (node (lf 2951695233922430500872) (lf 35738221944865) (lf 16712016103) (lf 105565196386356)) (node (lf 12148056197) (lf 745551) (lf 2007253) (lf 12148056197)) (node (lf 15906349229) (lf 14295916691) (lf 3260675) (lf 15906349229)) (node (lf 34088551858214) (lf 12913288357382577635406) (lf 3227975) (lf 34088551858214)))) (node (node (node (lf 11074084997) (lf 35738222026805) (lf 53332689952801) (lf 3342687)) (node (lf 14295408773) (lf 13490495621) (lf 69826438291535) (lf 117661166649416)) (node (lf 127005875364007) (lf 5436465223) (lf 2056315) (lf 127005875364007)) (node (lf 35737416572945) (lf 51682885648454) (lf 3326231) (lf 35737416572945))) (node (node (lf 13355835527) (lf 69823350956079) (lf 1099008067021586596) (lf 3252619)) (node (lf 14698373275) (lf 127007486189767) (lf 1153052362061512880) (lf 139654620758136)) (node (lf 468400752277372936) (lf 8781650092566125265038) (lf 7248511036) (lf 468400752277372936)) (node (lf 3691405331) (lf 14967087323) (lf 3309863) (lf 3691405331))) (node (node (lf 11342520453) (lf 140200686117039) (lf 9076870068535266394278) (lf 1835104)) (node (lf 15100813457) (lf 468418346611163144) (lf 2023635) (lf 15100813457)) (node (lf 4094042157) (lf 15101206733) (lf 17249067201) (lf 4094042157)) (node (lf 32988905898004) (lf 123160135155916) (lf 3244351) (lf 32988905898004))) (node (node (lf 1543675923) (lf 35738154827808) (lf 15638257833) (lf 139650057355316)) (node (lf 25841275035655) (lf 1794255) (lf 16712130791) (lf 25841275035655)) (node (lf 4228259887) (lf 1744981) (lf 3350935) (lf 4228259887)) (node (lf 104465887019174) (lf 123710025162959) (lf 3162443) (lf 104465887019174))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe7a360c2af073d 0x81a361c2b507d6 0x7aa0ffc1ff09c2 0x80a0f0c1e109b2) (w 0x14842a541eb8386 0x1b161b383a0840f 0x1b1e29b84c50709 0x95612a825f02b1)) (q (w 0xe92364c4c50a95 0x135422346cb855e 0x3f40fb44418882 0x171c07581530486) (w 0x15cc2b685750b5a 0x1ca223c0070ad6 0x13ac22f40738326 0x13942a7419389c2))) (q (q (w 0x131c0fc46cd89be 0x1b461fe83008d9f 0xe3a369c4cd0741 0x7e21c7c39709ae) (w 0xd9c1c34397836e 0x1b5e28383aa8dab 0xea61d484df075d 0x2e21d7c6390b79)) (q (w 0x9740ac45bd81ae 0x35405c425384a6 0x1b66050839084bb 0x146a36dc367073d) (w 0x180228dc51d09a2 0x1584216451d8c86 0x9be13781588dbb 0xdcc36fc4150dad)))) (q (q (q (w 0x1b8e13681fe8dc3 0x1b96284826d0405 0x80a373c48d0879 0xb041d646e98a1e) (w 0xe7c26285468dd7 0x1b6627d86d88ddb 0x152a377c2c30751 0x165c05546f1847a)) (q (w 0x194c050865a8de7 0x1bde2cb80ac8deb 0x10ca37cc1a902b1 0x6dc0ee46fb86c2) (w 0x15ee2bd859c8dfb 0xbe42e5861d0c09 0x12bc0ac459d82a6 0x1c0628185168dff))) (q (q (w 0xcbe194832f0dd9 0x80a376c2c3001d 0x9841434703846a 0x15fc2e6470581aa) (w 0xdcc1c845cd82a6 0x1c2628482028e0f 0x1662385c11903fd 0x70c0f245998c7e)) (q (w 0xbb418882ee8e1b 0x167e2bf859e8e1f 0x5b40ac47118156 0x99613281588e27) (w 0x1c5633d80e10ced 0x1c5e35480e10d21 0xe2238cc1af0295 0x100c1d4471b86ce))))) (q (q (q (q (w 0x1c7e293854a8e3b 0x812390c0d50161 0x13341c447238a12 0x172e2e581528e4b) (w 0x1c9e06b84090861 0xcdc1df83170601 0xa1a394c4310866 0x143c102472b835e)) (q (w 0x9e01384428e5b 0x2ca397c29b0725 0x148429d473180ca 0xd0424a84bc8e67) (w 0x1cde11e81f68e6b 0x1cca39cc4f10a31 0x6dc0ec473b844e 0x1cfe29784ee8e7b))) (q (q (w 0x76a3a0c4c70a75 0xfb41cf4743899a 0xbe428e86368e8b 0x1bc23a4c4a30e8f) (w 0x1d2e1f68737098e 0x15ca3a6c1b703ed 0x1c2e3874f8c7e 0x1c3a786028ea3)) (q (w 0x124429c474f85f2 0x1d5600d813c8ea7 0x1c2b785710de5 0x1bce11a81f68ae3) (w 0x9c23abc3670e89 0x9c606380c5042a 0xe2a2bec57f0af9 0x147c29b457f811a)))) (q (q (q (w 0x148424885368eb3 0x98c0b981588eb7 0x70c0f581e703ca 0x1d7e12c82028ebb) (w 0x1d862b685e90525 0x5623b1c2f90bfe 0x148429b47658392 0x1da611e874c8ecf)) (q (w 0x110a3b5c3e5073d 0x131c0fb476d81c6 0x1dc61a584268edf 0xc023b9c4f10a25) (w 0x12fc25d83330932 0x12fc0b884b88eeb 0x1dde296815882e3 0x1a3bcc1b703f5))) (q (q (w 0xe1a2b9c5750ae6 0x14da2bac1dd099a 0x18b4249477b861a 0xbe42ff856d0efb) (w 0x1e063b282028eff 0x70c0f14783823e 0x1e1e08b81588f0b 0x1e123a8c75102a5)) (q (w 0x131c0ed478981e6 0x1e360db81da8f17 0x171c0a9478f844e 0x1e4626581f68b8f) (w 0x1e4e1c384c50a6d 0x562301c60305f1 0x131429d4795845e 0x7723ccc3850f2f)))))) (q (q (q (q (q (w 0x5cc0f2479b8e4a 0x1e7e263854a8f3b 0x1a3d0c3cf0709 0x15aa2b6c56d0ad6) (w 0x108a2b5c0070ec2 0xf44211476187ca 0x14ac20785588f47 0x190c2ee8244881f)) (q (w 0xe8a3d2c2f90c02 0xfb421147a786ce 0x1d4e11387528f53 0x76a3a0c74103b5) (w 0x13343a247ab836a 0x1ebe14d82f08f5b 0x15623d8c29b0719 0x46c335426784ce))) (q (q (w 0x1db409e47b38d02 0x13ce27985188edb 0xeaa043c0870189 0x86427747b586e6) (w 0x67c13f42198436 0x1ede02180b08437 0xfdc17c851d0c29 0x99e29682668a3b)) (q (w 0x19123dcc0670175 0x13d428c47bb8196 0x1e5611887948f7b 0x79a3dfc1730465) (w 0x55c11947c181ee 0xccc215415782aa 0x12fc18a84ba8f87 0xe8c26484548f8b)))) (q (q (q (w 0x96c20085528f8f 0x190c2f547c98a1e 0x1f2e02082048bd7 0x16721f0c3e10851) (w 0x11623e6c49f0942 0x10dc22f47cf8992 0x1f4e082845a8fa3 0xa1a3eac5030e71)) (q (w 0x14842a347d7834e 0xa240d682528fb3 0xd5421847db850a 0xd541ff84308fbb) (w 0x10e621c83928fbf 0x2d2233c2a908cd 0xe3a3f0c0b9003a 0x11dc39c47e3878e))) (q (q (w 0x84c3df447789fe 0x56227fc1e703ca 0xa241288257035a 0x1f3c1d147bf850a) (w 0x142412d82008fcb 0x7400f81e08fcf 0x1f262b087c8803b 0x1fa6238846d0d45)) (q (w 0x1aca3f5c4910889 0x1c4a3f6c6ab06ce 0xec2314713831a 0x1fc605083928fdf) (w 0x135626a84eb03cd 0x1fce27d83730fe1 0x118a2bec57d000d 0x1fd621b84750a16))))) (q (q (q (q (w 0x1e523fbc04f05c1 0x95c3ca47f9834e 0x1f023fdc289050e 0xabc1d147c189f2) (w 0x1ffe241851a8ffb 0x992400c2af08b5 0x63c102426584d6 0x7aa401c1c303d6)) (q (w 0x1e740f348058a1a 0x1b5e20086d68f3b 0x1d72403c09d0f81 0x14240f5475d9006) (w 0x1ddc2a8480384b6 0x36c12982869013 0x145624185149017 0x7fa406c43708b9))) (q (q (w 0x14842a4480f84b2 0x154c25787769023 0x8d42a948138aae 0x205e0e186e4902b) (w 0x129c133826f1025 0x1fe43df42678a0a 0x6b4144426f8ff6 0x138c22247bf8462)) (q (w 0x155426d85568ff7 0x1ce19e80728aab 0x1e0a19ec4fb0fe1 0xfcc19745578a1a) (w 0x15e62bc8006865f 0x1a2b7c56f000d 0x170c0a940078aee 0x170e2e281528aef)))) (q (q (q (w 0x7020a9c5c902a5 0x17fc17c41c18ba6 0x172630082f88b8b 0xbe22e9c60505f1) (w 0x183c1b842f98c0e 0xdc630883708bff 0x10d2300c6250869 0x188c21a46058c52)) (q (w 0x183e31384348c0f 0x176a21ac6210869 0x19042f945db8c82 0x15de32085768be7) (w 0x10d22e2c6410b89 0x190c2d744358c82 0x175e32185d68b5f 0x15ba308c6430c5d))) (q (q (w 0x190c2e1456f8c86 0x172632185c88b87 0x163a303c6430c0d 0x18fc2d8458f8c7e) (w 0x16ee31f85ba8b63 0x17da2f6c63f0bd9 0x18fc2ff45f78c7e 0x180631f86008bff)) (q (w 0x17e22d9c6390b65 0x18e400345f98c72 0x54e31c8152800f 0x164a2c2c61d0b09) (w 0x18742d045938c3a 0x16a630e85a88b43 0x17ea2f7c61d0bdd 0x187430645fb8c3a))))))) (q (q (q (q (q (q (w 0x186e30e861a8c1b 0x174a2bcc61d0af1 0x179c2f245d38c3a 0x16de2f385b68bcb) (w 0x161a2e0c5e70b81 0x179c2ca45878bce 0x16ae2f385aa8b2b 0x1d422abc55703fd)) (q (w 0x1eba2f3c1bb0372 0xa7c178461d890a 0x118a310c48506c2 0x189608d86238a1a) (w 0x10fc0e284970465 0x13e426a81e103ce 0x12e2313c48701e2 0x79a314c49506be))) (q (q (w 0x1c22317c0f1038e 0xa2c1c9463984ca 0x26404f800e8c7f 0xd8424782ee8c83) (w 0x11fc25384ba8c87 0x1e0e11386528977 0x1ebe20283550851 0x117c24b81170eed)) (q (w 0x141425384bb0aa2 0xe5225dc487086e 0xda43a747f18516 0x1c940ed481986d6) (w 0x40408387508e4b 0x38c07d813a9037 0x207e11a8280903b 0xe2a410c3e90e3d)))) (q (q (q (w 0x6fc0fc4823861a 0x143c0e1875e904b 0x209e1e483848ebf 0x20a61e483e90845) (w 0x932415c1130275 0x1a320a8c24902a2 0x7e2124c25904c2 0x41422c424d899a)) (q (w 0x20be08181fa905b 0x17822eac5d50459 0x20ce125883182a6 0x6f426748358416) (w 0x20e620983a8906f 0x156241dc5250a75 0x6042a4483d8a0e 0x5f43b7883f82fe))) (q (q (w 0x15dc2e7476f82fe 0x171430445cf8342 0xa0c11888128c13 0x1162141c55f04b6) (w 0x5f40fe48418996 0x5fc0fb484382fe 0x211e0af853e908b 0x1a6a424c2211075)) (q (w 0xd422c484b882a 0x844125484d8066 0x214625384be909f 0x8e4429c5290a95) (w 0x215e253855490ab 0x129c23e82c108b9 0x1094191854690b3 0x8e413d485b87de))))) (q (q (q (q (w 0x217e20a868c90bb 0x4f2430c34305bd 0xc3417c4863802e 0x211e0b0884690cb) (w 0x1baa433c4a70ab1 0xf94103486986e6 0xc1418486c690d7 0x21be0b5877e90db)) (q (w 0x1d42438c63d0945 0x148c29d48738452 0x2176110885c90eb 0x21de0cb819b0b95) (w 0x117a43cc23f04f9 0x204a43dc4ab023e 0x142412d8283035a 0x178412742838abe))) (q (q (w 0x21fe271855890fb 0x204a440c3690709 0x2022441c55f04aa 0x157c0d681a704aa) (w 0x11f425387c49013 0x22162af84a71012 0xea2443c3650709 0x3fc09f48898552)) (q (w 0xfbc1f485d29117 0xfbc1f48602911b 0x209e1b48826911f 0xc02448c4150d49) (w 0x1562449c40d0826 0x69c0ac48958672 0xaa41d841a7835a 0x28e051800e912f)))) (q (q (q (w 0x28a44cc2c10751 0x41409d40a38136 0xa641ae82ea9137 0xdec007405d80ba) (w 0x13f42ad85128533 0xa4c2f7863286bb 0x5ac00c889d8926 0x4240fb489f870e)) (q (w 0xc7c22a48a18476 0x141c42c48a38646 0x156424e845690b3 0x229629d851f0986) (w 0x145a453c2270a71 0xbf41ee45178a02 0xa6c19e42fd87c6 0xf762bb877c867b))) (q (q (w 0x10c21f1c34b0849 0x2ea454c40706a2 0x2022455c061013a 0xb32404c505094e) (w 0xeb41ff88ad8076 0x124422048af8756 0x1fbe01c87ee9163 0x2da459c4950981)) (q (w 0x3a45ac2050072 0x122439c48b780b2 0xeac19b82cc9173 0xdec45ec3ad1177) (w 0x95414248bf8a02 0x11ac33848c18f7e 0x135422148c38cda 0x1ce0398558918b)))))) (q (q (q (q (q (w 0x231e0c8850d024d 0x792039c4e700e5 0x1f3c36048c989f6 0x8d40ff80fb0f9f) (w 0x232e157846b040e 0x233624b80f3087d 0x1d5a467c437087d 0x156c28a48d1855e)) (q (w 0x156e1b983ac8a2b 0x7fa469c29b071d 0xcbc19848d581f6 0x235e1b084c08663) (w 0x23661e583e70845 0x236e114884704fd 0xe1a46ec3610861 0x133a46fc3b50772))) (q (q (w 0x4140fd48e18a42 0x23961b1842e91c7 0x1172433c50510cd 0x141425888e7857e) (w 0x23ae07881e091d3 0x23b628284a70a9d 0x15523e1c3ff0f85 0x1c9a477c4ad080a)) (q (w 0x35405a47278aba 0x23ce28583ac91e3 0x1c1247ac17501f1 0x2da47bc55f035e) (w 0x142c37548f980ce 0x12b420b85548dd7 0x23f62d880ea91f7 0x23fe1d583370759)))) (q (q (q (w 0x1cc2480c0e10169 0x18c058473181a6 0xc5c1c9490381a6 0x67c13e49058722) (w 0x14562788514920f 0x1bc21aec4f106b9 0x158c28946f18a42 0x158c28d45138a02)) (q (w 0x1d2e082874a9213 0x1cba485c3ed0de1 0x94c140472f89ee 0x243616282ec84a7) (w 0x136e26d84e50755 0x2e2377c4030ddd 0x100446e490f80b2 0x234e05088d29223))) (q (q (w 0x244e1b080d70865 0x25c0e3837b0115 0x10a620084288117 0x1cba310c0610c41) (w 0x10dc221472f86ee 0x142c1608464922b 0x246611e81f8922f 0xde41d5491b836e)) (q (w 0x247e11381d8923b 0x1baa490c5010e71 0xd4c25f492386f6 0x2496046878c897f) (w 0xe121d3c2cd074d 0x284383492787a2 0xde420683aa8e0f 0x24ae11a82089253))))) (q (q (q (q (w 0x18be27c80970c5d 0x10f2496c1cb0409 0x135c274844311ea 0x24be1b082f091eb) (w 0x812397c0990e5d 0x35c05a49318236 0x8401480b69267 0x24de28184f2926b)) (q (w 0x13ca3dac50f0f69 0x80a49cc5030906 0x120c39c493b8f56 0x22e628188b88e73) (w 0x79a49ec3110979 0x2e249fc1c309f2 0x16ec089494180ce 0xd3c30685be9287))) (q (q (w 0x251e078893e928b 0x3a42cc43710b1 0xa624a4c097013a 0x142c1d483ab0592) (w 0x8dc03f87508533 0x252e0fb88a103f6 0x78a39cc50f0e71 0x1be24a6c0f1038a)) (q (w 0x143410041a38346 0x253e282845c8df3 0x1192434c50b10d1 0x16724a8c4a70a0a) (w 0x43a4a9c2410486 0x43e22a8459030a 0x15f24aac4370c49 0x1e624abc08f0122)))) (q (q (q (w 0x854060495987a2 0xd441ac83008183 0xd462f381da842b 0x14ea060c0c10189) (w 0x6c2b843598456 0x76c0ef81b70376 0x126c22245e78706 0x255623d8954888b)) (q (w 0x14e4187816707b9 0x20bc075495b8a76 0x171c2bc85b10152 0x59c29f495d8b96) (w 0x258611581d912bf 0x2a40fd80370745 0x259618f82b892c7 0x1cca4b3c08d0da9))) (q (q (w 0x10041d44969878e 0x1f4608f87d092d7 0x79a4b6c2c10fe9 0xc3416d496f89da) (w 0x145e27a851692e3 0x25ce24e83e50aa9 0xec218cc319054d 0xa1a4bac55909ca)) (q (w 0x8c412a497781c2 0x14841f685468463 0x25ee1e886d492f3 0xa624bec4930a71) (w 0x110a4bfc0d70fc2 0xf7a4c0c43f0632 0x3541294983877e 0x13e4117894c84a7)))))))) (q (q (q (q (q (q (q (w 0x25361698420845f 0x1f5a4c2c0c90ec1 0x23043df879504aa 0x117c19c82ca84ab) (w 0x230602b80b08faf 0x12fa312c7d70c49 0xcd421944bf895a 0x1f5e29384ce866b)) (q (w 0x10923e8c50d0fa1 0xd8c21849878682 0x147c2a9498981be 0x1c1e27d87069317) (w 0x1ec23d7c55d0f5d 0x143c2ad47b189ee 0x22fe00688be931b 0x952442c5051109))) (q (q (w 0x143c1d842558abe 0x118426e8464931f 0x119627e851488c3 0xbe227ec3d510d9) (w 0x230a28ac3c9079e 0x1814267486d8fd2 0x29c0f8857d1187 0xe8410382b1055e)) (q (w 0xd9c1488991873e 0x23924c9c367070a 0x8340fb48e58aba 0x1e4422b49958416) (w 0x265e0c0817f0f23 0x1fc24ccc2af08a9 0x1fc61cf82db06ca 0xe1a4c4c4011311)))) (q (q (q (w 0x24052499b8992 0x18541fa499d801a 0xf341c2499f8b92 0x15f42b589a185f2) (w 0x29c0df81fa9347 0xf543bd8384934b 0x14ec00c8872934f 0x24a439c387070a)) (q (w 0xb7a4d4c56d0b1a 0x26ae15586db0642 0xd3a4d6c15d01d9 0x16b407649af833a) (w 0x26ce04b80b49363 0x10b205dc0e10175 0x2a44d44335866a 0x10041d849b5814e))) (q (q (w 0xee41b849b78a0e 0xee6114853a86e3 0x7e40fb80330159 0x26ee01d83a89373) (w 0x26f629383f10a8d 0xae24dfc6cf0a91 0xc1c21149c18bfa 0xd0c2ce49c3884a)) (q (w 0x271e1598458938b 0x10dc08d847b08bd 0x5d40b684bc9393 0x272e2b6858082db) (w 0x273607585790b69 0x9ec13f823710ed 0x274628783aa939f 0x1fae27584d90fd5))))) (q (q (q (q (w 0xf5a4e9c9bb0165 0xea21ebc5c50c26 0x2732309c299059a 0x27360ec81db002e) (w 0xac408584a108b5 0xbe430189570c02 0xaac1cf410b8b3a 0x255c30249d587e6)) (q (w 0x21f24ebc2af0562 0x1fc4d4487d82a6 0xfac1f3860293b3 0x27760c084a293b7) (w 0x7fc31c81150ec9 0x277e146874e8ecb 0xe3a498c50d1261 0x27224f0c29d013e))) (q (q (w 0xf441c349c98a1a 0x27961f6820693c7 0x117a4f3c03b0595 0x28405a49e988ea) (w 0x180c2fb82b893d7 0x27be300860293db 0x7da227c44f03ed 0xfb44c949f1820a)) (q (w 0x41409f49938a42 0x27c60db89f093e7 0x1ffa4fac2a70881 0x4143bc49f78aca) (w 0x27ee11185ca93f3 0x154205dc09f0175 0x15f44e049fd8a0a 0x28061b784ce93ff)))) (q (q (q (w 0x133a501c601099d 0x29c1d04a058a86 0x282604c80b4940f 0x9c2505c0c904e1) (w 0x1e7c0fb4271807e 0x16e40b185c2941b 0x284611d859c941f 0x1b02509c39d03f9)) (q (w 0x39c0ec4a158d92 0x210439b4a17844e 0x15bc37b4a19820a 0x286e2ae84b88def) (w 0x1423e7c2af0f9d 0x2a43f249cb9396 0x4143e747e5856e 0x148c1e68536943b))) (q (q (w 0x41442081f6943f 0x28861f28a0c9083 0x22b61d688ad0165 0x15c2511c22704f1) (w 0x284c5064a25811e 0x284e082823d1432 0x50e01c8143024d 0xb32513c5cd0c79)) (q (w 0x38c0ec4a298082 0x28b629085389457 0x1f32517c3670709 0x13244cc4a318796) (w 0xa2c3f14a338d82 0x28d601f82cc8fc7 0x762465c3ed1195 0x127c2a34a378372)))))) (q (q (q (q (q (w 0x114c09e4a3987de 0x28f643b827e9477 0x15ca304c609069d 0x14da51fc5c70206) (w 0x14e2520c523076a 0x109a521c5250446 0xc9416d4a45879e 0x8e42e54a478642)) (q (w 0x1d1c4ee4a49847e 0x29361b389a69497 0x1e8a51ec85d1479 0x130c22b47a38192) (w 0x294608289a4949f 0x15ca529c04f05bd 0x8dc2e34a558152 0x296608687e494af))) (q (q (w 0x296e0c1818708ad 0x271a52ec09f016d 0x4b40ec49c7820e 0x166a52fc2790e9a) (w 0x2d2530c9b9000e 0xf4429d4a638192 0x299e148838a94cb 0x312483c0cb120d)) (q (w 0x2442b9403f807e 0xc401b813e818b 0xd44ec4a698572 0xd9c362839f14d7) (w 0x29be00d814094db 0x2202538c3250745 0x17c417c8293076a 0x4fc01687a694e7)))) (q (q (q (w 0x268215bc107056e 0x133a4d0c5f10526 0xc9c3ec4a75876e 0x29e61f9839f14ef) (w 0x21d2472c40911c9 0x200c32b4875879a 0x44a53dc6650caa 0x29f609e814102fa)) (q (w 0x4f23f3c7e70cc9 0x14944be4a7f806e 0x17142ce862d1503 0x70c3914a83879a) (w 0x2a1e2928538950b 0x3b409f814d0225 0x29f2544ca7d135a 0x114c19382f90b82))) (q (q (w 0x1a04542869a9517 0x2a3e1398a7a951b 0x1522540c2211501 0x16d45444a91847a) (w 0x2a4e2b785790b72 0x40c17c828d13fd 0xfc411e8a1303fa 0x2a561b383a3064a)) (q (w 0x4fa54bc3050525 0x15aa54cc13d135a 0x167254dc01505ae 0xbe254ec7d9064e) (w 0xfc41f98521149a 0x16e422a8a7c953f 0x5f42ce85c30656 0x2a72550c13d0282))))) (q (q (q (q (w 0x2a763ec8207030e 0x1ae23d2c1870f49 0xba2551c689102e 0x1a0a552c47d06c2) (w 0x15744894aa7902e 0x16ec54449138cb2 0x2aa62e286030b5a 0xb5c15789911511)) (q (w 0x17042db85210ec6 0x28ec4f6499185f2 0x264414880150036 0x2aae1e687d9064e) (w 0x2ab626781f31531 0x18142d685c11511 0xc2c5554aaf886a 0x1b141b3839f006a))) (q (q (w 0x133c1db8aa89557 0x2aa65498085155e 0x18142da83b71559 0x2ab62bd80aa876f) (w 0x2a9635e8aa50d49 0x1ae435b847912a1 0x29ec33b49518d42 0x60c076813a94f7)) (q (w 0x21dc13c824f029a 0x16dc26785250a66 0x17c42f785db086a 0xa4c15a80850bd2) (w 0xd418587630ad6 0x16741108a829563 0x8845434ab3879a 0x184454085c2956b)))) (q (q (q (w 0xad453e85b90c23 0x4f40be819b1566 0xc2c00a801b0282 0xb5c1578aa89503) (w 0x29ec5408ab10556 0xf3401a830b06ce 0x4143aa856a9553 0x1d3a3aaca9b055e)) (q (w 0x2a92558c2910556 0x4f407d89511226 0x1d54558856b0036 0xf3455480a71536) (w 0xc2c14583c71556 0xd415483870712 0x244e3628367073e 0x2ac42be8579076d))) (q (q (w 0x1d5454d83670522 0xede1858035014e 0xa4400d8a3b0571 0xc9c30189910bee) (w 0xd9c1cf80350fb2 0x2a3c32949918d8a 0xa2411882869477 0x8c607086650ac2)) (q (w 0xd9c1cf82a912a2 0x65407d89518ca6 0x15ac00d8141027a 0x28ec05383b70eaa) (w 0xe7c01a830b1322 0xede1e686c506ce 0x29c19387d91475 0x5416b8a9b0ec6))))))) (q (q (q (q (q (q (w 0xc2c48983cd076e 0xe7c01a83870712 0x16721dbc6c506ce 0x171a3aac2b50202) (w 0x5453749139286 0xe1c1e883b69287 0x48c23143b786ce 0x94412b81589323)) (q (w 0x218e008886284a3 0x29be00880170281 0x29bc0cd8a2713b9 0x2834193818514da) (w 0xe7c509823d0a9a 0x21da547c85506ce 0xd403f8a6f155a 0x2a1432a4aa58ae2))) (q (q (w 0x5c09e80fb0cca 0x2392542ca6d0022 0x199432f864501ae 0xf1c5368a6f033e) (w 0xf3454587d891cb 0x5c09e803507aa 0x73c1db8a6d0022 0x2a2e3628367073e)) (q (w 0x4f454581f5040d 0xedc5368011002e 0x15c2545c1cf0d8a 0xbe2554c39f006a) (w 0xd9c5544aab851a 0x6642e34aa98d8a 0xe7c00c8a6a955b 0x2ade1b386c5070a)))) (q (q (q (w 0x2a2c0e78ab9876e 0x39411281de9517 0x28960488a249577 0x215403f80351549) (w 0x2a2c1db8677151e 0x2a3e3628367073e 0x2a96072815f03bd 0x152c193852705f1)) (q (w 0x5840a04abd8a9a 0x2ac4120871e957f 0x1bf4072856b088e 0xe7c01a81b7014e) (w 0xe1c1c4830b0d8a 0x275c3eb471f86ce 0x23c1b3828d1562 0x2a4e00c8a928faf))) (q (q (w 0xba61b0848505d1 0x1c7e37e80e70e3d 0x2b0616b82af14f9 0x2b0e01a80910ae1) (w 0x214a03cc0791395 0x39422348538482 0x2445544447836e 0x23405a4ac5811e)) (q (w 0xedc33d8a8f01c2 0x88c54e4a8b9516 0x2aa40dd81db079a 0xc2c1cf80e701ca) (w 0x2a3e1b383870712 0x6e41e6822b1539 0xe7c54781dd03be 0xd9c1c383890616))))) (q (q (q (q (w 0xd9c1cf8035144a 0x90c2e34a8f8d8a 0x111c0ec82070456 0x1c7c048857310a6) (w 0x2a3c223c1b7014e 0x1b141cf80351516 0x1b0c53e471f86ce 0x165c2cd85c9075e)) (q (w 0x1d542dd8a7c875f 0x2aa361c13d0b8e 0xe1441383cf075e 0x29b40088019002e) (w 0x1fc1b3839f006a 0xc9c52543af8d8a 0x7d408283cf0a9a 0x29bc09e8385104e))) (q (q (w 0x29b40088019002e 0xe7c36283b7075e 0x152a1d7c71f06ce 0x25ea294c5290416) (w 0xd9c1cf8035144a 0xd41d784470d8a 0x1c7c3628367073e 0x129c21b894e875f)) (q (w 0x2b042b5444788ea 0x15ac1e68ab08e3f 0x1c7a3aac30b01ce 0xe24185856f0b72) (w 0xd9c1cf8035070e 0xf34361471f8d8a 0x4f40a08aa502fa 0x7740dc871f002a)))) (q (q (q (w 0xe1c1c4830b0eaa 0x1b141b3839f006a 0xaac15789ee8e3f 0x17a415a84348eab) (w 0x133c3aa82930ec6 0xf34525c30b0a66 0x6ec0ed83671517 0xe1c1c4871f0006)) (q (w 0x1c7e1db8367073e 0x1ae2547c5090411 0x180a480c69b1202 0x2ab254ec3d5079a) (w 0x272c09e419d833a 0x15cc2e3819d02fa 0x28de1118a369397 0x2a4e15782d71525))) (q (q (w 0x4fa552c07f1585 0x272c09d407980f2 0x2ab61158aa99036 0x2512561cac50e3d) (w 0xb8453e819f060e 0x29b4008801714de 0xaac1578a93070a 0x1fc2b8494586ce)) (q (w 0xd9c1cf8035158b 0x1cc43234ac78d8a 0x29bc0cf8a850cf2 0x2341d78945158e) (w 0xe7c01a871f00fe 0x191e56186c506ce 0xabc17c85c10225 0x28ec32b41138556)))))) (q (q (q (q (q (w 0x191e3238ac3075e 0xc2c558860f14e9 0xd9c0db83870712 0x3f42e3471f855e) (w 0x15aa51dc13b128b 0x29d61c383890616 0x4ea542c1051295 0x39c37e4ac381fa)) (q (w 0x1c7c53a4ac78122 0x1c7e563857906ce 0x89410f88771475 0xe1251dc1b703b2) (w 0x133c54e85231556 0xaac1b381b713ae 0x1c7c56385730afa 0x171a555c0a70152))) (q (q (w 0x133c13c82110476 0x2a14067860f033e 0x28ec11380e5139e 0x1e2108c5a7036e) (w 0x133c0358525128a 0x259430782f30652 0x15f42fe857913fe 0x14fa2c5c5730b16)) (q (w 0x268c1c28945861a 0x171a4b2c573153a 0x4b4292874d02fe 0xad4307858b099e) (w 0x6dc07281d712ca 0x28ee2bc857306ce 0x8ac4e58aa90b15 0x34451d81d90446)))) (q (q (q (w 0x15e41b381b70422 0x1c7c55585730b4e 0x162e05480a7158e 0xe7c2c58a6d076d) (w 0x1c7e32386c506ce 0x17324e5c4c70a6d 0x133c3058525135e 0xf3430082f90b92)) (q (w 0xaac1708307153a 0x3f400c838514de 0x4409e81f3020a 0x162c1db871f002e) (w 0xd9c32386c5073e 0x23944a88656935f 0x3ec5378195135e 0x5c008813d020a))) (q (q (w 0xedc38f8019070a 0xebc362839f0b16 0xe121d7c3670c8e 0xd9c1cf83d1129a) (w 0xc7c18289a0876f 0xe14210809112ae 0xd41db83d1070e 0xebc1b386c5073e)) (q (w 0xebe1e883ae876f 0xebe1d783b71571 0x129c547803d024d 0x154c2aa84e7095e) (w 0xb7c14943b78a12 0xa341588ab0895f 0x9b41db80c68b17 0x191e0188a7e876f))))) (q (q (q (q (w 0xe8c019802d0279 0x15c41d146478c8e 0x116c0c384a48e3f 0x275c307810513e2) (w 0xbd41dd8a73099e 0x18f41b381b705ee 0x230e2a188c291cb 0x1df24a6c4a713f9)) (q (w 0x77c0738abb0ada 0x222a3bec1db0376 0x174c2ce804910ee 0x65c2bb488b8ec6) (w 0xcc249813f0c5a 0x222c19283a3005a 0x131c0dc85390efa 0x2aec0ef81db01ce))) (q (q (w 0x2ac438f477d844e 0x1c7e1b381bb0ad6 0x4041fa87cd08b5 0x17242ce86010c2a) (w 0x4bc16f488b8c06 0x17c4302829308b6 0x4dc097818892a3 0x10d4080845a8313)) (q (w 0x62416f82930bd2 0x25442f285cd02a2 0xc84196832b07e6 0x14cc52584cf1116) (w 0x7740ed80e50446 0xf543be83d10e3e 0xd9c1c488df070e 0x4fc0cc834e8313)))) (q (q (q (w 0x12430580ff05be 0x1d8c2e4859d0562 0x17bc319897c81ff 0xe8c01682df0526) (w 0x74407f83250642 0x191c07284c70372 0xa4c2f7860e8333 0xb401982df08b6)) (q (w 0x133c1d183210656 0x88c2998a4b01fe 0x191c072819903b6 0xe1c1ea83d10312) (w 0x3fe1b3838911be 0x8ac0be86c31541 0x4f40a084cb0372 0x39c00a81dd03be))) (q (q (w 0x237c1ea80ff0002 0x3fe1b383870712 0x15ac2b88ac10745 0x131c1c1853d061a) (w 0x191c2b785b903a6 0x23c048836703aa 0x2a742b88a708313 0x2441b386470ae6)) (q (w 0x6241c28199811e 0x62607f836703aa 0x14fc0e8c30d0925 0x18d4113896103ab) (w 0x14f61dd84ce869f 0x15c41d1858b13ae 0x182e1b3808f0122 0x141421b84a713d1))))))))) (q (q (q (q (q (q (q (q (w 0x142412d85528d87 0x88c55689fe8e3f 0x15c44b283a303ae 0x17c4305829305e6) (w 0x624047809112ae 0x1a2a305c0ff06ce 0x92438f85530a0a 0x124c29f477d8cae)) (q (w 0xa4c2f7863312cb 0xc841d1802d05be 0xe0c048899f064a 0xd9c32381d701ca) (w 0x75c3998875128a 0xd9c1c1860b0c8e 0x1dfa4d0c3af01fe 0xfac1f3853f061a))) (q (q (w 0x191c07281d71342 0xebc07f83830c16 0x2ac1d1460b86ce 0xbe42cd89a1864a) (w 0x2441b38957000e 0x65c5414007811e 0x29241fa459b87aa 0x172430a859b04f2)) (q (w 0xf541da83d10ba6 0x33c127827a8b37 0x172c0a985a90bc2 0x124c3008630935f) (w 0x149454384cf13d3 0x116c0cf8197135e 0xe8c0168033027e 0x166c192832b07e6)))) (q (q (q (w 0x27fe1ea83d106ce 0x18541fa852112f9 0xf442e985c90c66 0x14e24bec3d5076a) (w 0x1c7a4f4c4cf13d2 0x28ee34486950abe 0x147c51d855d0ef9 0xcc480845b13d2)) (q (w 0xc9419583f30746 0x75c00389ff12fa 0xed41ea819901ca 0x624305838507a2) (w 0xebc1f280ff011a 0x15f44a840ff86ce 0x222c05383210656 0x14cc52584cf0746))) (q (q (w 0xf441ea80e50446 0xe2437e88df03b6 0x6dc4b18ac7070e 0x5fc03c418986ce) (w 0x1ac4ae80fd0e9a 0x15b42c481b701ca 0x1ac29981d880d7 0x1f4c30284cf0a4a)) (q (w 0xcac16d821101a2 0x2a741928321065a 0x255c1e8838307aa 0x15b42d185730af2) (w 0x6dc4b18189011e 0x2392035cac706ce 0x2a7c563808f0af2 0x6dc4b1818912ae))))) (q (q (q (q (w 0x2b0c2e5407986ce 0x3340eb8223033a 0xc3421389610a7e 0x6dc17c83f5060a) (w 0x3944b240d18c3e 0x66617981b703b2 0x3f43a6817f0275 0x6640eb822b0b96)) (q (w 0x1f4c30284cf0a4a 0x1e406883250656 0x168c0358385069e 0x15e42b98635153e) (w 0x62404789570ada 0x6dc4b18ac7075e 0x2a22035c0ff06ce 0x1e61d187fd05ae))) (q (q (w 0x346149857d010a 0x2a6414985ef0b69 0xe8c016803305be 0x3fe00083250642) (w 0x12454c80330745 0x174c3b185b50562 0x231a0c4c00101fe 0x16fc03c4199807a)) (q (w 0xe8a03cc07f0b6a 0x641b385711526 0x6242e98079033b 0x1e61b38019051a) (w 0x10f2108c0190ec6 0x29c412432d88ea 0x16260df8a05069f 0x4f415c81f30745)))) (q (q (q (w 0x15f400d8291002a 0xd9c3078589099e 0x5409e460b87e6 0x1df64d2857d0036) (w 0x209633f86c30cf9 0x40c463c0311531 0x40c46383a291cb 0x231e2d7856f0152)) (q (w 0x1df42f981050571 0xa4c2db85e911ca 0x1552472c2f514e6 0x116424e84cb0de6) (w 0x15f2480c1050fa6 0xd3c54a81fd0206 0x254600c89b5047a 0xcb24b2c0fb0d85))) (q (q (w 0x213c267432d886e 0x26944318092909f 0x27fe00c89a892fb 0x3f4040884f069d) (w 0x179400c877d0afa 0x276c3008189109f 0xf9c1f683eb05f2 0x213c4e083a2940b)) (q (w 0x131c2618963136a 0x1ac1b3828d149a 0x641d783ed07d6 0x1ac1d78367140a) (w 0x211c0b1882a9383 0x175c2e0822d029a 0xe8c15c85f50bfa 0x16cc07645d793b2)))))) (q (q (q (q (q (w 0x24c0b185f58b22 0x14942eb80050c8e 0x8441868a4d0a7e 0x1ac1b389c100f2) (w 0xe0c1d783e707d6 0x59c07645d78032 0xd9c2eb89268bfb 0x133c10681c08baf)) (q (w 0x17f42d685b3086a 0x8441dd8a4110ea 0x3fc32380050032 0x7061b383af00d6) (w 0xe8c26782d7155d 0xd9c0ce807f0102 0x133a0cec01900d6 0xa4c04085e9086a))) (q (q (w 0x8441dd819d1346 0x6403583af06ce 0x2b14538419d8382 0x641d781c1033a) (w 0xb454c419d86ce 0x29a40e0c3a30066 0xe8a106c647135a 0x17e41068ac50572)) (q (w 0xfd430a86190b5e 0xbd4146830d0ece 0xebc1b3819d05e6 0x67600c838300d6) (w 0xc940e044358bae 0x16342c885c50b66 0x70600280010126 0x27b43aa88e1133d)))) (q (q (q (w 0x26a41d18081064a 0x15ec4d045c5958a 0x29f42dc85bf0b92 0x17140018011002e) (w 0xed41ea85c58382 0x1ac1b38435070a 0x239221ac5d7075e 0x2a40c483a30562)) (q (w 0x20ae03583af06ce 0x1794125820b0a75 0x267c1dd84cf0c0a 0x1d9c0b589528bcb) (w 0x3f42f283f10e66 0x26a404089a5069e 0x26d41d183251056 0x175c03583af06ce))) (q (q (w 0x179600c8383086a 0x181c2fc820d109d 0x185430c861f0b5e 0xc343b3801907ea) (w 0x179417982f5051a 0x175c03583af06ce 0x1ada106c383086a 0xf544cf45e58d86)) (q (w 0x27742a44607876a 0x133c4d481ef14de 0x1804081863b0b12 0x2a742ca897d0ba6) (w 0xd9c54f852107aa 0x7be1d783b500d6 0xe142eb83af0c0e 0x16261b38435041a))))) (q (q (q (q (w 0x10ac05982e708c5 0x35c21b850508f2 0x1a5434d86970d1e 0x199411885e485cf) (w 0x65407d82e7104a 0x1ac4da8a6f10c6 0xf1c2eb808d07ca 0x83416d83f3070a)) (q (w 0x162419283a30642 0x8361b38435075e 0x24a118c525106d 0x1d8c2ca87fd00fe) (w 0xeda173c01905f2 0xede33b867f0abe 0x191c15b85b31359 0xd9c04989a90b22))) (q (q (w 0x65409d42b780d6 0x10d60f0828101c6 0x1a3407d81c30fcd 0x195c1248255086a) (w 0x10d41db8674886b 0x87415b8a510256 0xc34213853f0192 0x249c00c82e7060a)) (q (w 0xf94035836707a2 0xfb41f5820d011a 0xe8a1dbc3af07ce 0xbcc19280ff158a) (w 0x10d6070865e81ff 0x197c32a856704dd 0x2d2231c65701aa 0x23403584630e2a)))) (q (q (q (w 0x218c4d443b7876e 0x4144d287e500d6 0x4f2106c3b7041a 0x41430543b791aa) (w 0x19ea231c77d0bee 0x95433245899546 0x83432b897b086a 0x31a21ac06b0ca6)) (q (w 0x9640ff82030332 0x4ac32a81998386 0x118a2c8c65301aa 0x2a7c54e85d30312) (w 0xfcc1f8806b06ce 0x118e1ea8521075e 0xd9c36a83890b22 0x195c10683e500d6))) (q (q (w 0x29a2106c3af086a 0x170c2f984358202 0x1441d185830b02 0x191c09d8141158a) (w 0xe8c21a813e8b23 0x24c002807f00a2 0x17cc2bb85850b26 0x164407685ad0b6a)) (q (w 0x14fc065822904ee 0x1e4182830d084e 0xf9c1f5806b0422 0x8341e88849075e) (w 0x1e61b389270032 0x27fa21aca51056d 0x40e1a781fd0206 0x8a40a085fd0a7d))))))) (q (q (q (q (q (q (w 0x16742d8887705ae 0xfac4ed85d30ec6 0x14fa16bc84907ce 0xc14186842704ea) (w 0xe8c081823b05ae 0x249c00c8079136a 0x1ac1d7836707a2 0x40409d4079841a)) (q (w 0x14fc11485c301da 0x186c18685af10ee 0x6741fa899f0c2a 0x212403c806b075e) (w 0xd9c10683850032 0x191c2fa80928207 0x65c09d42d7800a 0x11442db85cd0bfa))) (q (q (w 0xe8c3fe84cf14e6 0x290403f80810772 0x40c15b82f50776 0x1e403583af033a) (w 0x8341c280191092 0xe1400c80ff06ce 0x3fe03583af06ce 0x40e1d18325133d)) (q (w 0x1e4035836713b2 0x6761ea83af076a 0x161605586110b2d 0x66c55983250746) (w 0x6740018a6f032e 0x3fc1da83d50382 0x83403583af06ce 0x180429e83f481ff)))) (q (q (q (w 0x3f40a985c70c32 0xb5c4d48081134a 0x6764da83a3064a 0x21d429f830d133d) (w 0x212403c819d0452 0x26d41d18325086a 0x3fc03583850032 0x6761d78367041a)) (q (w 0x1ac1b389b50205 0xebc1da80ff00f2 0x171a081c19d07aa 0xb5e11085331406) (w 0x149406785a910ed 0x7d416b89e904f6 0xc941d1843583e6 0x66c0cf81051566))) (q (q (w 0x40c5378863032e 0xebc1b3819d07aa 0x3fe07f8079041a 0x67c114895b0275) (w 0x14411f82391492 0x11442268a991022 0x2041d187fd099e 0x174c0e082b713b2)) (q (w 0x148452685c507e6 0xd9c03583f100f2 0x3fc54f85870b6e 0x2aca028c20d075e) (w 0x14453781970336 0x1ac1b38211070a 0x29341d783f307e2 0x14610680ff0a42))))) (q (q (q (q (w 0x254450981ef0709 0xd9c07f83f300a2 0x146106806b075e 0x60c03cc0cf04f9) (w 0x3b4149813b009e 0x65c2db85ab0bde 0x2abc16b86050c1e 0x3fe29984cf0452)) (q (w 0xb7c027813300f1 0x16a42f08293049e 0x17342e581530be2 0x21407f845b0202) (w 0xc8419583a30ae2 0x8840c4899f064a 0x67c4d740798452 0x13c14940ff832e))) (q (q (w 0x16d42d485ef019e 0x40e09d813f01da 0x9fc08181831225 0x27a429280ff04f2) (w 0x40e067827e81ff 0xa4c16f804f0266 0x18d431985ab0bde 0x116c26185390926)) (q (w 0x33a07fc0ff08aa 0x17ac2d4829314a6 0x9fc12785dd0bc6 0x53c0a6819b04f2) (w 0xe8c2b8808501fe 0x267c19283210656 0xe2403580790312 0xf544bd83af11be)))) (q (q (q (w 0x8341b38051070e 0x65c0cd858480f3 0x5454081410746 0xe240c480030036) (w 0x14446f838707aa 0xd9c1d7806b041a 0x884114888a81ff 0x50402780ce8267)) (q (w 0x14e40cd816704fe 0x133c3aa81330b36 0x17042d585ed01a2 0x2a7c30187630b6e) (w 0x3fc03c83f30a42 0x237c1c4806b0312 0xe1c1ea897b075e 0x1e6106836700a2))) (q (q (w 0x8a4068c23b0b95 0x33c43b89cf04fa 0x1694307804f0462 0x29d446385791356) (w 0xcac3e9806b0312 0x267c19283a3014e 0x25ec46f838908c6 0xebc028838707aa)) (q (w 0x1ae03c8367041a 0x65c0cd819f0869 0x6c00a8141027a 0xcac1d187d300d6) (w 0xe24231899f064a 0xe1c1ea897b11be 0x144106807906ce 0x15dc2ea4051875e)))))) (q (q (q (q (q (w 0x1e604b800e80d7 0x255c067c1b712c5 0x6bc3df880a81ff 0x123c49741338ace) (w 0x1fac29f418980ce 0x3c427c821d03ce 0x13e4462419d91d6 0x9520e0c0f1090e)) (q (w 0x14432841ef81aa 0x8464b089cc841b 0x1102127c8f70419 0xade24380ef092e) (w 0x1d92127c24f0cc9 0x139c2a942d784da 0xebe284826d0dca 0x10d6153805f0295))) (q (q (w 0x1b944818073018d 0x1ce28488c104da 0x31a127c24f0cad 0x1562038c0710182) (w 0x30627381c50dfe 0x210a07fc36701fd 0xd3c13e85730152 0x236c2e544638476)) (q (w 0x23c0db82108a67 0x14ca108c227019e 0x28ac22045339092 0x14f629d8491098e) (w 0x43a231c4630a65 0xb9c088410f909a 0x141a789a50476 0x276c2c785bb0126)))) (q (q (q (w 0x1600c83e707d6 0x23402881c10ca1 0x1b541b383850516 0x7644b088fc85cf) (w 0x14ec18684c713b6 0x161633382270a7e 0x14cc13f817f04f5 0x118c33a8533844e)) (q (w 0x1b541b383850032 0x46c452867c8b0f 0x9b4371878301f6 0x161c299858f8a12) (w 0xc1420f89db0ba6 0x16141f383eb07ca 0xd9c1c286d50032 0x3fc002458780a2))) (q (q (w 0xf9c1f582f90caa 0x14fa002c367070a 0x166e33a8591844e 0x293429f82750d9d) (w 0xc3400c89b50b57 0x166c2c88367070a 0xd9c1c28005061a 0x161c21380c900e6)) (q (w 0xf9402882e70b0a 0xd9c1c28019011a 0x16aa002c24f0daa 0xb9e1b38385061a) (w 0x6722c3c4c703b1 0xd9c1c2828b011a 0x16422d7c6730b57 0x16bc33f80ff10ca))))) (q (q (q (q (w 0x1b5402880050d1a 0xfac1f38367070a 0x251c33945af849e 0x1b540468051000a) (w 0x32c32745af8b5e 0x1433f85331206 0x642d78585011a 0x93c1b383850daa)) (q (w 0xc342c8453380a2 0x14299867f0ba6 0xfac1f383850b5e 0x19a2002c24f06ce) (w 0x1b540468051033a 0x6761b383850516 0x14ce02889330cdd 0x161619289b50745))) (q (q (w 0xd9c1c28019039e 0x8ec0fe45af8daa 0x26a42c680370aee 0x173430245b38126) (w 0x2694267823b08a2 0xe8c2d98081069e 0x267c1dd83b9136a 0x21240ce85af0103)) (q (w 0x640e78005049e 0x67636a8367070a 0xb9c30b861b08c5 0xbcc00c89b507ea) (w 0xb9e1b3838505ea 0x6740e785ab0cd2 0x1b54002824f00a2 0xeee23d8914833b)))) (q (q (q (w 0x110422a847b0d15 0x38c4cf83250656 0x21d426384c303b2 0x166c11384910a76) (w 0x1402886690cea 0x93c0ce83850516 0x8441c3446386ce 0xd9c2c2421186ce)) (q (w 0x14423182110102 0xe1c1c28019000a 0x206127884906ce 0xc342cd859105cd) (w 0xe141c380050102 0x2061b3824f033a 0x172a0cec4510221 0x18e2173c21f044a))) (q (q (w 0x144339893f01e6 0x2040e186d5011a 0x20436a808d128e 0x16162c3853a88c7) (w 0x19c423c82df0cd9 0xe8c22a8441005a 0xc94190832b01c6 0x131c261899f03b2)) (q (w 0xc3429d8875000e 0x199c2c882270922 0xe14231828b03da 0x1404086d506ce) (w 0x19fa2cdc051049e 0x93c23183e50b1e 0x12ba231c0810b36 0xe8c2da802d0bde)))))))) (q (q (q (q (q (q (q (w 0x764192832101d6 0x1c263899f12c2 0x89c186853b10ea 0xe1400c84630b22) (w 0x93c02883670daa 0x1604081ed000a 0xe8a040c0670c85 0xa2c0e0424f8562)) (q (w 0x196406b87b88383 0x93e054824e88c7 0x1912257c0d70cbd 0xf44002458f81a6) (w 0x16ae07887848b37 0x16be2cd86070009 0x118c05880431355 0x52c25b84408b67))) (q (q (w 0x3c42ae8487085e 0x1c6c007828b00ae 0x16cc0468097013a 0xf9402886510cbe) (w 0x142d784af078e 0x157421744b78b36 0x3c41dd442f8682 0x46439143bb89f2)) (q (w 0x12de25b86528b37 0x16be0d281ab02b1 0x16ce00283d10cbd 0xc2c30f89570711) (w 0xfd61da899f07ea 0xeba2ddc5ad01d5 0xebe32a86570ac2 0xeba2e2c0e10cad)))) (q (q (q (w 0xfd21d7c5b307ca 0x291c17082db0062 0x1b9404687aa87eb 0x35c1f2822700e6) (w 0xebc02886510caa 0x15aa039c5b3096e 0x23437e83890036 0x16ea1d7c2d10f72)) (q (w 0x179c37e856d0456 0xc841fa83830522 0x19641ea83b5133e 0xc941d180a7075e) (w 0x10641da8051133e 0x17141ea8367019e 0x16cc00284b700e6 0x57403b43af841a))) (q (q (w 0x1ee432c43f582ca 0x23452384af0a66 0x89c1d1878d0bce 0xf544cf83af064a) (w 0x16cc20c8005076a 0x12dc0398367019e 0x1ce0ce84ce800b 0x5620cec4f90b55)) (q (w 0x1992131c26904c6 0x298c2114005800a 0x9a61e886d5011a 0x251c33d43af800a) (w 0x14ce29183bc896f 0x16ae1b38ab7070d 0x19642d9c2af0cc1 0x23e432a81c31262))))) (q (q (q (q (w 0x166a2eac0510ca2 0x27432a800f0386 0x14432885d5012e 0xb84204842e8b37) (w 0xe0c058804308c6 0x2ac432c442f878e 0xd9c47c842f0712 0x29c1e683d5006a)) (q (w 0x15c2de442f8b36 0x10bc04b809d001e 0xe7c32f84af041a 0x194c2d586c506ce) (w 0x2a2a217c3af000a 0xe1c1c4839f0036 0x29d22cdc6fd03b6 0xe240dd801b0b16))) (q (q (w 0x21d41b381db03be 0x57403b81028b57 0xaac4e6805302ca 0x76454e831f0652) (w 0x169451281b70422 0x2442b785730b06 0x40e11385ab00fe 0x19820b2c3af0cbd)) (q (w 0xe7c15482af12aa 0x195432887b90cb2 0x234002805106ce 0x133a108c1650b8a) (w 0xe142c589d70a46 0x1ee432c82ab153a 0x33c2b9839f0ca2 0x1441b38211036e)))) (q (q (q (w 0x244047808d000a 0x8460b2842f0b8a 0x158412d81a9050d 0x195432882d70cae) (w 0x5960b280510b8a 0xd9c0b281b70b35 0x596108842f000a 0x40a06fc0df0c89)) (q (w 0xd9c1cf803500a2 0x10bc0b280050d8a 0x24c2002c665075e 0x1d5426741038386) (w 0x90c0394165879a 0x1ce0fc81fb0a86 0x83c267844d0c1d 0x27b2107c5210a8e))) (q (q (w 0x8462c584cf089a 0xe7c2a383270f49 0x7c410842d786ce 0x174c10782d7014e) (w 0xe7c2a38035064e 0x1b141ea83cd0712 0xd9c29082070daa 0x4cc32f41f1800a)) (q (w 0x4ce00283ed01aa 0x8bc24681a30295 0x4cc10641a381e2 0x46c0a141338cae) (w 0x7fc14080b1022a 0x4cc329414384b2 0x23c404681f08267 0x21c2099c6570266)))))) (q (q (q (q (q (w 0xdc0f8c1110b82 0x26fc0fe8453030a 0xb72108c3670746 0xb5e14883890022) (w 0x7c2194c29113bd 0x28341938453030a 0xd4028823d0a9a 0x143628367073e)) (q (w 0xfcc028821083e3 0x2aca108c005047a 0x1ee434143af8942 0x40c330442f928e) (w 0x12bc21787fd0caa 0x4049442f87da 0xd9c217807f0156 0x2a7c2cf8595041a))) (q (q (w 0x7041c4442f800a 0x7061068367085e 0xac41d1802d05b9 0x15240ad83ae885f) (w 0x40c11a82630cc2 0x148432a800f0e16 0x1b541b383890616 0x25c04e8103800a)) (q (w 0xfcc09981c1011a 0xe220e0c20d000a 0xd9c19482d7136a 0x4cc002823d069e) (w 0x250432c43af8152 0xe741d7844d895e 0xfc41f981c10422 0x834002813307da)))) (q (q (q (w 0x166454e88728383 0x148410380ab047e 0xd9c1cf803510aa 0x1b1403f80050d8a) (w 0x704002836713aa 0x14840b240ab8266 0x17c007416586ce 0xebe05888c10423)) (q (w 0xeba229c4b70d11 0x114c2b8807d01ae 0x298c212407d806a 0xe2414882d300fa) (w 0x1b141b3839f0156 0x40a03ec20d0382 0x23404e809713aa 0x4cc03e800506ce))) (q (q (w 0x9a4226407d841a 0x7c40e0820d00fa 0x1f632981330382 0xb82055c08d11f1) (w 0x1c25783070f6e 0xd9c2178389011a 0x141f883ed00fa 0x118a003c367070a)) (q (w 0x4ce1c48103811a 0x2c20e0c00706ce 0xe24134c08d095e 0xd9c0e086a100ce) (w 0x1e003800507da 0x9e20e0c16703b1 0x1942169c54913ba 0x3aa003c051000e))))) (q (q (q (q (w 0x89c0ef853902ce 0x9642b3872a875f 0x14429083af0cae 0x35c1c1807d000a) (w 0xc2c17c85b70522 0x1c00283f307e2 0x1e00283ed089a 0x1a3a1d7c83f04f1)) (q (w 0x133c52681430216 0x89c1158223011a 0x1ccc36a821d03a6 0x1f400283670a42) (w 0xfcc00380d71282 0xfb432f800507e2 0x12bc05a4007800a 0x162c0dd81648217))) (q (q (w 0x1e00386548287 0x77c0b3801b01d5 0x19420b2c2270a72 0x2a72003c051000e) (w 0xe1404780910ae6 0x59412241d38712 0x174c2d885dd041e 0xe0c1e68a9d0b92)) (q (w 0x74c0c38521149a 0xe7c01a87d9064e 0x2443a8416586ce 0xe1c1ac8529011e) (w 0xd40c381650e66 0x81c362839f0fb2 0x1402883670a42 0x50a003c00700fa)))) (q (q (q (w 0x148452681d3079a 0x50e002836713aa 0x1cc0fc85c11185 0x6dc1b3839d055e) (w 0x74e18382da82cb 0x29c2be832905f2 0x1440b283a305ae 0x1f40038367019e)) (q (w 0x59600283f307e2 0x17ec26784510571 0x7ec0fc85bf0a86 0x1ce1f9839d00e6) (w 0x774185801b0e9d 0x29c081820f8712 0xfcc0b280730746 0x33c0db805107e2))) (q (q (w 0x1c03e800506ce 0x33c0a186da8207 0x50e003807d06ce 0x15cc2e382431579) (w 0x14a400d81630afa 0xc2c2f381dd05af 0x29c0a181330706 0x6dc08186db0d8a)) (q (w 0x1f40028367019e 0x9a41074103800e 0x1cc1d180a700ce 0xfc41f981650d42) (w 0x33c0db805107da 0x1c03e800506ce 0xc2c16b40738206 0x6dc1c481dd03b6))))))) (q (q (q (q (q (q (w 0x5a40af80768207 0x1dc1fa81d880ef 0x90421285c7019a 0x2af418f832f0486) (w 0x1b6c0db83cf0a2a 0x1604029810b0b4e 0x24407f85730ada 0x29c0a18103011a)) (q (w 0x1cc36d81f10d8a 0x141b380cf00a2 0x42a028c00700fa 0xe1c046800507da) (w 0x42a029c36700a2 0x2a5c2104073811a 0x14c36d87d700e6 0xe1c04880ff0be2))) (q (q (w 0x33c0db8051070a 0x1c03e800506ce 0x5ac0354005841a 0x1ea2028c187000f) (w 0x278c32f405387a2 0x279c0a4407386ce 0x1f6255845e80ef 0xb6a081c0cb0ee1)) (q (w 0xf444c941338612 0x57e18c843e8287 0x110c21f80290631 0x137427081e702cb) (w 0x202c0b9828882d3 0xf44517417381b6 0x8360c2854883e3 0x83e24a82970881)))) (q (q (q (w 0x64c19c85af00ed 0x46c49889550392 0x64e11f83ae80ef 0x9a6113878b114d) (w 0x1c92144c49d08c1 0x130c4cc42d78036 0xc661e8873a860f 0x2842197c7cb001d)) (q (w 0x62c0944339846e 0xe7610e881e8253 0x7ec1d7c1831069 0x10be1af843287eb) (w 0x342144c2a90511 0x283c08840d1846e 0x11361a587f68223 0x2e405a805900f1))) (q (q (w 0x12a447340799156 0x114e23a88ce88a3 0xb9a231c2630aad 0x8f44f844ab8af2) (w 0x8f44f88660896f 0x12ce25987d08a2b 0x2ca2abc0e503b1 0x9e030829f004e)) (q (w 0x201a2c0c049027d 0x121410745838386 0x162e2ae8988841f 0x11422cdc50d10f5) (w 0x11b44f9445188fa 0x16ae201897e8b4f 0x1c2060c4e10181 0x13440b44071801a))))) (q (q (q (q (w 0x426084899682d3 0x44a03bc47f00ed 0x20644d141138562 0x13860188a9a8563) (w 0x662038c2ff00e1 0x22e4346419981aa 0x32c1f145af8d4a 0x19bc23686b687c7)) (q (w 0x170623686608b7f 0x1716339846d0d79 0xa9a2eac2750f15 0xf12171c2e30622) (w 0x112c1cf40bf817e 0xd5e1ab842a878b 0x21e2225c1b50411 0x1bc06345d7832e))) (q (q (w 0x6360c6815880df 0x179608d850d0c49 0xfc41b685270779 0x6e60dc81da877b) (w 0x1b2424e8467073d 0xdc1d244678a9a 0x50201bc0a903f6 0xa841804527833e)) (q (w 0x6dc072895c8543 0x17ce1b683a08bcf 0x16362b6858d0129 0x17d62c6801703b1) (w 0xe822fbc36f140d 0x17f62c68ac506de 0x181612180fd0e99 0x21c2303c0a9105d)))) (q (q (q (w 0x13241cf460b8b9a 0x185626686c08c23 0x23ea30bc3fb11d9 0x25cc3e3461984c2) (w 0xd5420384308c3f 0x18ee0b882648c4b 0x149a321c2410b95 0xddc45b4527809e)) (q (w 0x1bd44f083910166 0x191e2fb858c8167 0x1be2337c0dd050d 0x61c25146758246) (w 0x131436486778a8e 0xe8401a89ec8cf7 0x17d43c6467d873e 0x19fe55386788beb))) (q (q (w 0x2952367c9030c89 0x5414a46d5814e 0x276a371c2df05b6 0x17d2372c6e30bda) (w 0x11ac34745f5836e 0x11ac35246f98d2e 0x11ac33046ff8d7a 0x1c5604f88f48e17)) (q (w 0x116a126c24d0ff9 0x1632391c7c703ea 0x1dd40ac472580fe 0x14ac296859b08ba) (w 0x129c40489fd09c6 0x7fa296c25b0abe 0x11b422a459b9452 0x1cae1bd88ae88ab)))))) (q (q (q (q (q (w 0xe323a7c4a91019 0x1d0c1c347518542 0xd6c25a816c8e87 0x4ea0aac15505f6) (w 0x3f451f416d8026 0x15cc54e858c8eab 0xff41ec842a8ecb 0xe3c38a838c8ee3)) (q (w 0xd5e2038356871f 0x184645183210c21 0x117c22e80410249 0x1f6c3fc880a8e2b) (w 0xa441c447758f7e 0x82602082088efb 0xc0238fc3fb0e3d 0xb1c4a747838666))) (q (q (w 0xa241cf44b18962 0x96437442898fb2 0x111c02086c28dd3 0x155e11585568f17) (w 0x136626c84ed1209 0xbe22fec6470bf9 0x1434946478796 0x87437a81e48f4b)) (q (w 0x7240d341e5839e 0x1c062788700834f 0x1ea61b683f10d81 0x38c26387530881) (w 0x1d4e11381df03b6 0xe7a3b9c4830ee5 0x74a3d5c36d076a 0xc3c1eb41d38616)))) (q (q (q (w 0x23c0488a608f6f 0x23c06247b9836e 0x434159845a818b 0x23c1b583868f7f) (w 0x1f4619982cc8f8f 0x10b23ebc797070d 0x1f961fc87db87b2 0xe523f3c4150761)) (q (w 0x28e27d83c70146 0xe561b68a41073d 0x1c620380d700e1 0xe8a36ec0e10db9) (w 0x27c1c947eb898a 0xe4e05088c8813f 0x86a108c0570421 0xf4c213421b8196))) (q (q (w 0xb1c3a747f7868e 0x1d3e113873c858f 0x10ba1fbc3f70841 0x1f94180442f87b6) (w 0x9fa3efc7df085e 0x1d523f2c16b02c2 0xc841a647f98446 0x7e21a6c4270846)) (q (w 0xc1414a43f587ea 0x3842b387de860b 0x1ffe2b187fe8fbf 0x1d4a403c3f91239) (w 0x1438d84690516 0x20360d781448ea7 0x184a04fc29d013d 0x89c492429d8806))))) (q (q (q (q (w 0x20662ae88508c27 0x207e1e884fd084d 0xdfc1e386f50721 0x1f463e883a88723) (w 0xd54412c35f0601 0x20be164898c9057 0x14c241bc1bd0ea9 0x86610c84ef0786)) (q (w 0xf0e242835b1165 0xcb2163c50b058d 0x1e2c1654531892a 0xc4c1ef4843888e) (w 0xdac3aa81fa87bf 0x157c476484d899a 0x2146280891c909f 0x1b8a432c8b10a7d))) (q (q (w 0x207421f48718bda 0xe1c00c8762903b 0x18445b4873870a 0xa4400b838890f3) (w 0xa343d0438981da 0xb1e23a82c68f43 0xb6a33bc6770a95 0xfbc1a18547064e)) (q (w 0xb8401882ba864f 0xd0c21042bb85b6 0x1443ec487b87de 0x81c399820b0a6e) (w 0x141c44140518a42 0x222e16488f29107 0xeaa451c50f1259 0x8a412248ab8a16)))) (q (q (w 0x1f640c385290b3a 0x174c2f185210a96 0x22be2b3842e848b 0xc1616f830505b9) (w 0x33242bc55f10ad 0x8f448348b1809e 0x9418d82a69167 0xc6e18f8610804b)) (q (w 0x5be109816f0319 0x19dc2948187144d 0x14841f889bd040e 0xe7c264810e831b) (w 0xcdc44a410f874a 0x5dc3c242cb8596 0x13e421b80f3087e 0x31f88f2)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,6980034645),(3,4021678471983831351342),(14,103366240837765),(18,116561655931021),(19,9003056067342115274885),(27,423386197420032007),(31,999908529421893767),(40,572008835897098292),(41,572010484829167648),(46,923348437818286213),(53,2361457992901419450412),(55,999912929481719953),(56,15101190279),(57,123151141478420),(59,1040449175090028713),(60,13490364576),(62,9076843046387410395302),(64,123708548628649),(67,999887088206897294),(69,118209647952019),(79,1098995421161267333),(81,7859258839086304116829),(85,13490266133),(89,73752592523262044146401332),(93,1013427027099844741),(95,9224371956933029675195),(96,9408839381174900383916),(98,1787975784867209222),(103,391858251249393671),(104,1819489987813892140),(111,15100813328),(127,15089828512194930057237),(129,436899746289295377),(132,468430989786751023),(133,1212512),(135,727940178971566247381821734952),(136,252558206272996199300352745478),(137,222855504012178968679329153063),(148,1035927981732978822),(153,4021858624766025973828),(161,4685909891720541708343),(168,1432213955031851062),(169,220455974060076),(170,76775349870719781553152165),(171,12886450351),(175,604184865207686417045010022532),(178,73753035303672658330419349),(180,9113736524087724253348),(182,3837138962656239099909),(183,12819341489),(184,1153052362061512877),(185,1153045212618424485),(196,123708548612265),(198,38387158318430913126965292),(201,572024227247915055),(204,999905232430735528),(206,103366375415977),(209,905329640121639048),(211,106115154469041),(220,32989308690452),(224,490925348289396781),(232,200118431686700),(233,468425493705203782),(234,1639360846528741420),(240,103366241058964),(242,1098977826826780733),(245,135252682399925),(247,17114341557),(248,53332153114692),(255,12752183462),(259,8523595838),(260,9076694405056833142919),(262,572024227046481959),(263,13758963876),(264,11342594185),(266,123709689569481),(268,76775866442615785679896731),(269,436884902009708561),(279,106115422920873),(280,53881573171255),(290,38386863166017186210226230),(292,106115690905654),(294,3800421132488084480022),(295,391858252457369607),(296,106115691372716),(297,106115489988780),(298,140200686035104),(302,1581192),(305,12819292332),(306,140200551833772),(307,1153061707843354796),(308,59377990410260),(311,1153027619761332384),(312,628940642682630724100044357767),(321,1148539963723669685),(324,70126220681077909386616914),(332,127008492937348),(334,8302003220352303415428),(336,119861063303365),(344,25692551701199523959324676),(347,13154754729),(349,807168341448901064183173947460),(355,15503909071),(357,631424986976031819071848169606),(361,906210496653136089734894305340),(363,3136216737647807332357),(369,954878033323925636),(371,1819489987679658030),(372,123708548628676),(380,224306412503116),(382,15034196180),(386,97926828689894800309157892),(387,4538394495273078022217),(396,572010484694786101),(397,468430991934496847),(399,1040442027123581101),(403,38387896246746154290192452),(404,27203967239142594794635270),(406,134156258173124),(407,9076694401208206639236),(408,38387453479846891496267846),(410,1153045214430617760),(412,27203708975713965157310508),(414,117112082866357),(422,101553347930352102320373776),(423,47832917008403),(424,18135842856281024290144260),(427,1013430876330262673),(428,67076383744045),(430,17114800360),(440,14757823148216879308818),(452,88254721147695765486141477),(455,73753035276651610053705896),(456,1098995421160382516),(457,117110606307506),(458,59379735519302),(459,34088551882774),(462,869291495843684413),(467,609136020754357694537387278470),(468,14899929286),(471,4648867771589668995111),(475,7010586963918794817544),(476,67076383842349),(477,127006747828393),(478,572007736318550042),(481,140751247319216),(482,4095650118955552137298),(491,3542193746401240399948),(494,490934144717930540),(495,123160135155921),(496,77379554490088414751883468),(497,436900845800923153),(506,38083524775852071021019158),(507,866596112242166784197556568142),(519,1148553160883396798),(532,9445881507354093740240),(535,1153045213960839328),(538,574468258824028433212132106404),(540,9003060563795521085588),(544,129757942939812),(546,9003029034199143522468),(547,17114652870),(549,1107989974220062771),(550,3837359656632179826705),(551,4095641109555126394930),(552,1108012517094449353),(553,134156258173092),(554,4464607518428148318249),(560,1071984270166769830),(561,15503646892),(562,2089209),(563,609136323133165828765366542398),(571,2040039),(597,19647295310230786880356356),(599,1319008),(600,9408884439714182652111),(601,1148545463831945391),(603,4685936901221664596009),(605,9445881510650615038121),(607,9445881511201511907504),(618,124806717800596),(620,117111747141780),(621,16846143703),(624,342312608973602825),(633,136905708339413),(638,5704917069),(639,9002875904114224939156),(649,1121530463204942039),(650,8486074266796889120809),(651,140754200223925),(653,17181909224),(654,4649007398023202455628),(659,3837251565841264443409),(662,9408947490659057017015),(664,134155922415812),(665,423388948615282714),(670,8560172015657754787893),(682,1153061708313116862),(683,29140413947945),(685,135254360367302),(693,2804229396311381688324),(694,213856219611140),(695,216055242866692),(696,243207025469734916),(697,218254266122244),(698,414377898519330836),(699,213858904293420),(700,222652312633348),(701,3318039),(702,224851335888900),(703,81919790981188),(704,3837251556495415623687),(705,12282404997),(706,50581561843748),(707,67623992074276),(708,1008875592206434356),(709,140202833797265),(710,378313914779222020),(711,1318928),(712,59379802447925),(713,3318037),(714,3350805),(716,3252503),(717,8486430125394151063735),(718,3320765255823988736044),(719,3350807),(720,3318043),(723,4464575966839121977352),(724,3318049),(725,15503990999),(727,1144051203006070838),(728,3252517),(729,126449676263495),(731,3350821),(733,1747420847360221188),(734,1843336),(735,8486511172590022500448),(736,126451958226985),(737,216057927548972),(738,9371981909726180876393),(739,217707194990636),(740,216060075294796),(741,222105241501740),(742,224854020571180),(743,2361444477154332344336),(745,222657145061452),(746,4538191810746502094868),(747,571992889958408224),(749,3187007),(754,574474002033391393988452622470),(755,1764713253186938012756388855562244),(757,3219781),(758,3252549),(759,3318085),(761,51683154124822),(762,3099323250600973582342),(763,51682885427219),(764,3285319),(765,3318087),(766,3468379745205874638852),(767,14647120165776485146642),(768,26643054691),(769,217709342736460),(770,571987392802971689),(771,391843407506776071),(772,3542180230654153293840),(773,4095636594410358423596),(774,3318097),(775,27112816739),(777,81917978796085),(778,463922444504735795),(779,9445881521098727366875),(780,140754602811585),(781,3318111),(782,117111948648584),(783,5192928265382676990855906528378902),(784,15101141125),(785,8560329705973257527462),(786,140752589545632),(787,105565264355476),(788,1153052362061652173),(791,12148088979),(796,140200014921900),(797,77380661366798127675728055),(799,1098995421160833093),(800,14295408774),(801,14905541203348301398060),(803,1837521980522872908),(823,1153027620231053457),(826,1040435979809603719),(827,13503588686185123004494),(829,13503588675189469765710),(830,252568181091784311385539313736),(831,1148527860974534708),(864,463922444504809545),(865,17114652838),(866,51682885672982),(867,59379802611780),(868,69825297276990),(869,463922444504735766),(870,1153061708313116883),(871,11342610448),(872,123710025089228),(873,51682885394454),(874,1787976884513071108),(875,140202833797330),(876,120960574963893),(877,51682885673030),(878,1148541614937571521),(879,17114521810),(880,17114521813),(881,97926828689898649003040838),(882,2109610787862593415526467190202438),(883,9003074081740625051817),(884,118210453495986),(885,127008023134409),(886,968384434159108228),(887,123709488177287),(888,69825297129527),(889,105007051849766),(890,9999908916),(891,387322213545590788),(892,8486403099393105141824),(893,1153045214430568608),(894,30240126828564),(895,9371981927318366920809),(896,17181909175),(897,135252212596799),(898,140754602696880),(899,120960709206197),(900,140200484724914),(901,126451958227017),(902,1098981675453816980),(903,1044947826982305928),(904,1842001935952134150),(905,105015844151461),(906,609138438975003871658447847592),(907,954851638131720256),(908,1044941227764777096),(909,47834460618772),(910,15101255878),(911,77380661420837475651690679),(912,12953223304),(913,33249297426088228964261943),(914,378315014492176388),(915,17114603728),(916,9445746390018014355616),(917,74357424422001727719497865),(918,118209782366374),(919,14295834771),(920,13490094225),(921,8523579452),(922,1071984268421759057),(923,571992890495352870),(924,16711868599),(925,69825162911797),(926,32989040255012),(927,74357940935341590908985522),(928,50581561843732),(929,414377898989232148),(930,572010484829143110),(931,201766424133708),(932,4095636601008770613294),(933,38387195238940657437827113),(934,34088551882790),(935,35737819324452),(936,9003002019749346033870),(937,391859901187923988),(938,17531453724441157293981700),(939,572010484829167686),(940,16845209692),(941,15905841244),(942,1108019661034135700),(943,118210453495989),(944,122602056810528),(945,3320765255824928448516),(946,3431445690026991599620),(947,8523710556),(948,571992890495377446),(949,122601385640006),(950,604184865207614306663943946248),(951,69822679752751),(952,1013430326977495200),(953,17181909238),(954,1153045212618465440),(955,140204578291884),(956,30240126844950),(957,67076383940677),(958,382851053202341893),(959,490941842641748012),(960,1107989974220128428),(961,119860794851527),(963,1040433780048076967),(964,1098981675453817005),(965,17114652807),(966,32989040254996),(967,35737819324436),(968,4058752127206357917734),(969,59379802611732),(970,106115557138606),(971,6174695484),(972,50583239688252),(973,382843355278901268),(974,1098977826827509908),(975,69825297104947),(976,436895898602676297),(977,88517196365909),(978,963875880353570880),(979,47834460635158),(980,572013783632502857),(981,51133398310982),(982,572010484829044787),(983,140202833838287),(984,120960574963913),(985,8523260544995784310824),(986,122060220833975),(987,4021822604766240997454),(988,25995041347460474903633926),(989,79171347292193),(990,136905708339381),(991,4058752127207096115207),(992,99517748904069),(993,8302025743298712887456),(994,1153052362061488304),(995,50583239565331),(996,9408965501208202059959),(997,1107994922022486151),(998,38387490413869084560539692),(999,3837386689776091471910),(1000,8486502191235197370502),(1001,4058752127206894788649),(1002,16712007863),(1003,50583239622676),(1004,8523726942),(1005,9445746397715938058400),(1006,1153045214564835488),(1007,123709488275649),(1008,1310853),(1009,117107921231941),(1010,59927746158624),(1011,1148553159339819206),(1012,1035937873579024425),(1013,67625804152854),(1014,1035945576267300947),(1015,9076843046387410083975),(1016,40545916528959928319303275651009159238),(1017,118211795779765),(1018,127008023036070),(1019,53331481927712),(1020,151045309478389147428267900932),(1021,1130537662727880868),(1022,463918595878494230),(1023,2040033),(1024,4058752127208035786790),(1025,140200686051509),(1026,127006345191605),(1027,135255031505111),(1028,140203236270257),(1029,1153045212618424492),(1030,1044941227764793508),(1031,12953510054),(1032,8523726910),(1033,9445881518899099844780),(1034,9445881521099733975103),(1035,17114259637),(1036,9408884439714115485872),(1037,31131979875570177766735876),(1038,604186074354929992805298602025),(1039,53332018831392),(1040,69825498669118),(1041,490942942623146004),(1042,123709689569486),(1043,53332421550148),(1044,572010485097603104),(1045,15101280465),(1046,3837386691973973729321),(1047,1040449725718257799),(1048,175375997321260),(1049,4648867771589467684908),(1050,4648867771589669011500),(1051,16624611785777595736539140),(1052,14430101702),(1053,6174507067),(1054,9408965508355497582782),(1055,69827176046639),(1056,3837386676580274069545),(1057,1148544912935469256),(1058,247725470584791078),(1059,6174416941),(1060,6174548027),(1061,1004420927289540672),(1062,210474894029341685010047090692),(1063,1148555359436914881),(1064,136904097620183),(1065,69825297080375),(1066,69825297129531),(1067,1148544913472233662),(1068,140203236450505),(1069,572024229395554336),(1070,69823350923296),(1071,1004420926618452022),(1072,3837359659931050491912),(1073,468396903785209861),(1074,1044942876696084540),(1075,1148555359436914878),(1076,127008023158985),(1077,14966317118),(1078,1035937876733272169),(1079,490941842641748029),(1080,119989724897865631441428550),(1081,27808614647920792275877960),(1082,6107603004),(1083,1819489987478298665),(1084,13490077833),(1085,572010485164662857),(1086,4648863265240792809516),(1087,9408947493957323702462),(1088,50583642480708),(1089,1148539965200146604),(1090,1148544912331448513),(1091,116004651442244),(1092,14899929159),(1093,127008023134343),(1094,1824027674583752780),(1095,1783495277937418316),(1096,1004420927826411592),(1097,14967038156),(1099,1108007568553951303),(1100,127008492937417),(1101,3837386668332997222436),(1102,4021732521227411881988),(1103,269898736994379865885369737277),(1104,463906499438460975),(1105,118209782268051),(1106,5172623582532897584992720542728230),(1107,67077457584181),(1108,1153045213558153376),(1109,127008492937426),(1110,609136020496080757307890466964),(1111,1013427027905618080),(1112,10625653384416623599625),(1113,4685909879623900274705),(1114,1107986125593673863),(1115,110510717608068),(1117,74357424376962982667149446),(1118,9076834030390989095046),(1119,1121522765482492051),(1125,55313042265356193239851081),(1126,1099005867595309229),(1128,4685936918815998386249),(1129,120960574890165),(1131,9445795942809799827632),(1132,53332421566496),(1133,50581897322528),(1134,1153045214564786336),(1137,463901001544704022),(1140,9408884439714182586569),(1142,1153061709118496990),(1143,1153061707440578750),(1144,1581204),(1151,135254360342735),(1152,633902377325937933076073472041),(1154,1098995421161300116),(1155,436884902143926289),(1156,16712007905),(1157,572010484829003831),(1158,8560329692229227577479),(1159,13490192519),(1160,9445881507353758081184),(1163,8781695141207319584934),(1164,571992890495352854),(1165,571992890495377430),(1166,135254830178519),(1167,35737685082148),(1168,16712007895),(1169,127008023060627),(1172,16510574807),(1173,1107986125593821247),(1175,1044958822098567304),(1177,1843348),(1178,1613957),(1179,136904768659639),(1180,16711852215),(1181,9076653868803640696852),(1182,8781713156154913759408),(1183,100617461989524),(1185,468412297619251205),(1186,50582702825532),(1188,12147925126),(1189,2089249138005804045390101610545156),(1190,1153061709118496958),(1193,38386715538020300621275180),(1195,1842018980395655174),(1196,53332018757692),(1199,50581561778213),(1200,50581092057133),(1202,17114652711),(1203,81919790997589),(1204,14832099388),(1205,140202833797318),(1206,127008023060646),(1207,1098994319703179412),(1208,4021858626415561875526),(1209,1153061705090981983),(1210,77078097870495646521802942),(1211,1153045212618539184),(1212,69826371133527),(1213,53332153114644),(1216,73753035303672658330419332),(1217,123160269398220),(1218,122606351818844),(1219,114905475432480),(1221,9445881518899099844731),(1223,999917328870719671),(1224,74357498236005667501957255),(1226,33539064520742),(1228,4058752127208774099017),(1229,54432000286740),(1230,116560313360519),(1234,47832447107091),(1235,67075914219597),(1236,234198726703366148),(1240,1747425245675167748),(1241,12148015251),(1243,1148541614467727558),(1244,10256777048639016419346),(1245,122060220211335),(1249,53332622811168),(1250,240187571441019956135555612716),(1251,3837386691974174941191),(1252,130857387352233),(1253,7248511027),(1254,18135842874295424141901830),(1256,122060220809399),(1257,999917325514866823),(1258,572004986935435337),(1260,234199826416320516),(1262,1648378493358686257),(1265,53332018872340),(1266,69825498636350),(1269,14295670944),(1270,30830929165428868883472390),(1271,459421593857802316),(1272,463904850171043881),(1274,71335183601388607151308932),(1275,2040001),(1276,463901001746030614),(1277,1819487788119474220),(1280,549493036447842323),(1284,14295498899),(1285,76774980764688875326128161),(1290,4685936917166730846270),(1291,292763116192997381),(1292,38387232159441056772317225),(1293,9408911464061128679632),(1294,31435871762645741338026025),(1295,7248502869),(1296,1004372540053184550),(1297,35738289086512),(1299,201764276387884),(1300,1035941177416278183),(1302,8523710524),(1304,314470321470447075264389660716),(1305,4058752127208505663561),(1306,1035941177416278159),(1307,3959857188),(1308,572024229798355023),(1310,14905541204448148529184),(1313,7248240693),(1314,436895898468458528),(1318,67076048461901),(1319,554003234286264358),(1323,14610114074992051601452),(1324,468430991934283783),(1325,468430992672546863),(1326,14295302277),(1327,19647332235249081842548777),(1330,67076719550524),(1331,414377899861377029),(1332,807168341448865030987638505513),(1333,319784162389303300),(1335,468400752277233669),(1339,69825297244231),(1340,69824827506767),(1341,864760401983094836),(1350,7084364967104943226934),(1352,572024230267854903),(1362,3136266277794537988117),(1370,7248289851),(1375,4021858607171692167176),(1378,243207025671061508),(1379,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613628,get4 s2613628 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613628 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26021bec37d0e7d 0x13e421b80f3063e 0x2014109870c863f 0x2012044c4f90112) (w 0x143404484ef042e 0x22627c81c3086e 0x5dc0f4809b063d 0x47c0ac80f3087e)) (q (w 0x2c27c81c3086e 0x70c102400b8112 0x1a92005c50d0016 0x188a044c67308e2) (w 0x10dc28681230f96 0x160c005800f0386 0x47e27c88cc8017 0x48e28682c91321))) (q (q (w 0x5de27c80f30889 0x13e412887950f11 0x2e23a800a8427 0x14ca10bc63503a1) (w 0x1d22128c369079a 0x15240c0832b076a 0x229c18782790a96 0xb2611387330a42)) (q (w 0xf6418fc3db0601 0x11160e4871287b7 0xbc2277c0d70ee1 0xc242ce452986b6) (w 0x9fc13d853f02fe 0x1a299c8db1092 0x131c39b40078416 0x3c40b286268c23)))) (q (q (q (w 0x11fe23f843709f2 0x14e4169830f0e8d 0x14ec1da85210e66 0x2044103832b0a42) (w 0x10941e589c485a7 0xeb2311c9c30846 0x1dbc5134627859a 0xa3c099467393ba)) (q (w 0x172c0e985790ece 0x14e2099c4a10f9a 0xa3e114827902c2 0xe6c0de844f0461) (w 0xd3c12683f10266 0x8c652c82af040e 0x17dc360836d0265 0x296411882410a8a))) (q (q (w 0xc244b84133855e 0x124a118c1d30ece 0x61c3ec424d8c6a 0x492227c2070737) (w 0xcfc286803d0322 0x18620c8c45d08c2 0x14043de433f8abe 0x1c3620688508c33)) (q (w 0x84a389c52b0e3d 0x1424296421384ae 0x14b62b3877484af 0x22b21c7c4f7071d) (w 0x2443be471f91fe 0x1d1e1b088188e7f 0x1dbe341846b0d15 0x15aa0d1c0670345))))) (q (q (q (q (w 0x14f42c84771861a 0x14f6113828b0706 0x3c411787871019 0x1c6a117c437023e) (w 0x2ae0c4828b0156 0x204411a844b099d 0x235a225c3670a42 0x38446e4775892e)) (q (w 0x1064257477d8ace 0x1e1e1e387858856 0xcb23c4c3e50f09 0xafc0c847958922) (w 0x6461b084a9080e 0x1e22254c2970a61 0xb44439867d078e 0x1484526844906c2))) (q (q (w 0x6323c4c36714f2 0x1e2443a8a1f02d6 0x636224836714f2 0x21d450f889f1101) (w 0xbd61b382f5079a 0x1423481910601 0x1c520c8c0ab086e 0x1e2625e845f0316)) (q (w 0x13443c484a70cc9 0x11a40c884950952 0x2ac21b8361000a 0x129c50d4191831a) (w 0x114418084950cca 0x1423481910a1a 0x6460c6843706c2 0x11462ae852b0c2d)))) (q (q (q (w 0x3843be83bf0df5 0x114433246178ace 0x1e120c6c18d0322 0x29e443983c707fa) (w 0xb441b38521149a 0x64633283b306c2 0x157420c84af11b9 0x1f620c8c19107f6)) (q (w 0x99440943b3878a 0xf1c3d743c58a12 0xa2c14b83850602 0xaa404082e90b8a) (w 0x6341b3839f0766 0x1e1a040c0050322 0x17120c8c3e506c2 0x21cc4d385210e4e))) (q (q (w 0x24bc02c82cf063a 0xe14145818905d2 0xe6417a80810322 0xd84168846906ce) (w 0x21ca040c005031a 0x17040024189949a 0x63404080ab0ce2 0x1ddc0c5845e8103)) (q (w 0x5c2055c50509c6 0x11a425384511056 0xd7c21a418b8aba 0x125c15b80ef0982) (w 0x11a40c5886d0356 0x1574133418b8aba 0x6463858658831b 0x10241bf818b031a)))))) (q (q (q (q (q (w 0xef20c5c0050102 0x27bc267418d817a 0xeec078815e84cf 0x112a0afc43709f2) (w 0xade4e4850d093a 0xbe419489570e35 0x29e41f882b70d06 0x11a41b38289149a)) (q (w 0x6ec26584c7000a 0x1a3215bc11d0056 0x1da174c39900ee 0xfc42e940778732) (w 0x183c4ea82890777 0x1a0c2908a4d099e 0xd9c17482b700ee 0x474224800508d2))) (q (q (w 0xa2453c83ba80ef 0x148452684cf0c1e 0x1124002846906ce 0x62c03b81b7023a) (w 0x194c0c586650102 0x14234837f02be 0x9c203bc0090102 0x11840bd827d0192)) (q (w 0xa3c24e860b0ce6 0x7b4224823d1522 0x11c4347415f8a42 0x6f40af42718cd6) (w 0x29341f283f104ce 0xd9c290828914f2 0x9c4224800508d2 0x36c296415f800a)))) (q (q (q (w 0x6dc0af80db8ca6 0x11a414483f104ce 0x148452684490316 0x20403b836714f2) (w 0x234390415f800a 0x19cc505827c8513 0xa3c39b83e5037a 0x9c411e86f11522)) (q (w 0xe401e81210512 0x11240c5815f01f6 0x7b41b38a790a42 0xf6002808100ee) (w 0x4e2090c3290cd9 0x6c00a887703e6 0xac413885d30f4e 0x48423880db13da))) (q (q (w 0x99c0db81bd037e 0xf438d8387079a 0x1484526802b0892 0x14040807714f2) (w 0x2c33c403d86ce 0x2c333415f8d06 0x57e0af84710cd2 0x11c434182590ce9)) (q (w 0x1d4c0dd82710242 0xe1c1e68267036a 0x293401584490e36 0x57c1b38a790a42) (w 0xfc417c4121800a 0x4844ab863d0cee 0x293453c803d02be 0xac22483670a42))))) (q (q (q (q (w 0x224002808100ee 0x62c040800500ee 0x1d9c1ac8492807b 0x23c4ab87650c6a) (w 0xca203bc5210122 0xf343d38267010a 0xd9c38d838705aa 0x1952044c005149a)) (q (w 0x1423483990bca 0x194421b803d0102 0xd9c127800508e2 0x22201ec0810cb2) (w 0x2261b38a790a42 0x194a090c18b0cc9 0x11fc0afc08900ee 0xd9c53c844906fe))) (q (q (w 0x11c43288521149a 0x8bc0af418b800a 0xd9c53c844908d2 0x140c58521149a) (w 0x57e0908081007a 0x22403b852d0ccd 0x29340c580d502be 0x11c4090852114f2)) (q (w 0x20401e844906ce 0x6440408659000a 0x1cf201ec0050102 0x1de1158a2d02ce) (w 0x20629183b50a75 0xe9a044c3471489 0x1a4a006c50f001a 0x48634c8691007a)))) (q (q (q (w 0x110a0afc8450275 0x1e220c5c479053e 0x117407b80f105c6 0xcb422984370a16) (w 0x144a07bc4f908ea 0xec14e41f38906 0x1c7406b87e10172 0x9c61928a76845f)) (q (w 0xa2619183210fb1 0xa760c1818708b5 0x10c2158c3fd0fb5 0x152215bc42d0626) (w 0x1ca449742d58c22 0x157c13084ba85c7 0xf6436c42e9835e 0x11d438a432386ea))) (q (q (w 0x27404b832e874f 0x135c4b743b58386 0xda41b583288777 0x26ea1dec38b070e) (w 0x1b5a1fec0b90806 0x120c30c440986f6 0xf341ea8608886b 0x254c2cf89b8879b)) (q (w 0x13341b4836b05f2 0x112e1f6844e86d3 0x2182227c3c70ecd 0x13c40f9445d8556) (w 0x85e2e6821683e7 0x287a22fc3430849 0x11fe31a82f90926 0x14843b380070a75))))))) (q (q (q (q (q (q (w 0xd943b585588977 0x11d412b44f189ca 0x148e2b087128a27 0x11442ae86290601) (w 0xc6c17c452d894e 0x14ce29984268ab3 0x116e0be818108b5 0xf4c21083090a6d)) (q (w 0x167e20d86e48ac3 0xd94264889708b1 0x179611d85768b8b 0x25b219fc33f1085) (w 0x222450c460f81f6 0xcec51a461188da 0x121c108814a8677 0x8460d7862f01e2))) (q (q (w 0x1f720afc0fd02bd 0x9543294667880a 0x129c21b83a684ab 0x69c10143a78a0a) (w 0xfec36e41a7850e 0xc2c3bd420387b2 0x8f408282d4850f 0x10dc23a811e85ab)) (q (w 0x135c26f875c8617 0xd3c11d8a5687b3 0x16d42d88593012a 0x17f21a7c01701d6) (w 0x2c3294037806e 0x16d60df88368b27 0x17f61f68a790cf9 0x182a334c1d10715)))) (q (q (q (w 0x15844a9466b8f9a 0x19b62908077040e 0x2272338c2231075 0x258429f8673861a) (w 0x1d042628091070a 0x19d60db83d114ca 0x1e4c1c5801b1139 0x102c48e46798dfa)) (q (w 0x6ec500467d8a0e 0xf1620083c48dbb 0x1b9635a803d0d5d 0x1c2e32e803d0cb5) (w 0x142412d80e1034d 0x9bc32941a78ace 0x1c4e01c81fe84df 0x8d429d821d0509))) (q (q (w 0xf1c1f28521040e 0x199406a86fb0862 0x69e0d383610ace 0x1bee359803d0d55) (w 0x182a141c2830ca5 0x69c32c471584e2 0x118c0d68280834f 0x59c0ef428184b2)) (q (w 0x1c6e1158a2d08c7 0x196a390c27300a1 0xe74399472787a2 0x2cc3934729840e) (w 0x1c8406a83c707a2 0x194c12c81eb09a2 0x8440cc40b38cb2 0x2ce32980b307ca))))) (q (q (q (q (w 0x1426f833d0d51 0x2c10985bf03d6 0x1d7c358400b8346 0x19640d380b30016) (w 0x200c332400b8ca6 0x28c2005c6530016 0xb9c51e40b387a6 0xdf418041998bae)) (q (w 0x84629e87988347 0x1732109c0fb0ed9 0xd84171433d8452 0x71c04d81e885c7) (w 0xdf61f385f28137 0xf4411382110e81 0x14f601987b88423 0x8f448d876903ba))) (q (q (w 0x14f40fb45bf836e 0x7f229ec1b703f2 0x297a2dac1f90b6a 0x1c8611385f3836e) (w 0x23c048822b0ff1 0x1d7e11e87208ea7 0xbe23b5c21d12b1 0x7340d143498692)) (q (w 0x7361f783bc8347 0x70611581c10a71 0xbee17f82fb07c1 0x2fa17fc2370bc9) (w 0xc0205fc379081a 0xde615888af0c4a 0x194a01fc03f059d 0x7bc32942cf93d6)))) (q (q (q (w 0x28e051865283df 0x1ba0c4c3670311 0x10141ed43e1882e 0x10b2202c4310866) (w 0xd541ed830107f6 0x20e21edc42f080a 0x11f448b43fb857a 0x81c4a98244882f)) (q (w 0xa241f78420848b 0x299443787668863 0xfa429083d10462 0xa6c1c745e587de) (w 0x189623e8746871f 0x194a3a3c2a10659 0x10d432945178a2e 0x117e1f5845e886b))) (q (q (w 0x194a3b6c2270e81 0x13340e041c7838e 0x1e1626987fa8ef7 0x9fc453815d0b0d) (w 0x194a2c3c2250fca 0x79c32941e383c6 0x7ae0f5865283cf 0x194a050c0a10ca5)) (q (w 0x78432941e983d2 0x13e627c865283c3 0x194a052c1cf0149 0x2743294097812e) (w 0x13d627a8652813b 0x194a27dc4fb0ca5 0x71432941c38386 0x3c60788652838b)))))) (q (q (q (q (q (w 0x3e2079c0f30ca5 0x1b6432940f9839e 0x1d763ae86528db3 0x194a00ec01d0ca5) (w 0x1fcc3294787902e 0x1e763ce86528f13 0x194a27fc4ff0ca5 0x135432947af8f82)) (q (w 0x1ee6469865289ab 0x194a045c08b0ca5 0x24fc32947bd9292 0x1c1e38386528f83) (w 0x194a317c62f0ca5 0x73c4ce47db9366 0x160e2c186528fcb 0x194a3f9ca8d0ca5))) (q (q (w 0x67432940c18182 0x5a60b48652833b 0x194a03cc0790ca5 0x79432943938726) (w 0x186630c865283cb 0x194a0bbc1770ca5 0xc8c329411f823e 0x3de07b86528647)) (q (w 0x194a1ddc3bb0ca5 0xf6432943b5876a 0x26e04d865287b3 0xe3a185c30b0ca5) (w 0x121417741cf839e 0x10dc0c5438f86c2 0xa2413882de8317 0x1bf43a9813c8ca7)))) (q (q (q (w 0x24416b81de8ff3 0x1304188844083bf 0x13dc3a842d7892a 0x1354221431186e6) (w 0xcf6110833c8983 0x20423a8c4150751 0x37412a47fb92a6 0x14ac205854e81bb)) (q (w 0x584516454f8a0e 0x586072822b0276 0x19e2401c3d913a1 0x14841e8838b050e) (w 0x1e4c4118678900b 0x203638586628cf3 0x10f2409c0e5157d 0x205e14b8495090a))) (q (q (w 0xe1c1c5830d06d1 0x20ae18784929047 0x164241bc0a111e1 0xbfc2dd483987a2) (w 0x16ee048853d0e7a 0x61e0c281870e99 0x2b241dc9650d65 0x1cdc0fe8035037e)) (q (w 0x1664082846d1082 0x166611e85c70c16 0x20ae0a7882b1485 0x1872422c4c70a71) (w 0xf7a30ec72f10f2 0xdd430e8215842a 0xf7c24281ce87bf 0xbb418a8782839f))))) (q (q (q (q (w 0xa6c27b848d0dce 0x1cbc43c837509d2 0x1ee20e7c1cf0c3a 0xdd430e81cf042a) (w 0x85623c890c839f 0xfa178c8b705e1 0xb0c32f84270192 0x85417683bf0782)) (q (w 0xd041e380590602 0xd4c1b087b10626 0x13dc04f848505e2 0x3c14d81cf0e5e) (w 0x13dc39781cf013e 0x27e40b8300807f 0x21fa0e7c4e30a56 0x1574477421589ba))) (q (q (w 0xc6018857c8537 0x2082161c4f71209 0x1dfc2bb888d0736 0x124c43d862d0c66) (w 0x1584105816b0a6a 0x81c53283d10ece 0x11d429642f18a42 0xc8423f4313858e)) (q (w 0xdd624880f6862b 0xe6e146834705b5 0x442bc89fb1351 0xd1c4d382e106d6) (w 0x5ac1de877f051a 0x29942f287670566 0x11ac1f483ef07a2 0x5f4527436b8a42)))) (q (q (q (w 0x128440843bf907e 0x143c1bd83b08783 0x1d34019839687bf 0x6dc4b085ba88f3) (w 0x932246c2270eda 0x1e842c880eb0b6e 0x89c53284c50b0a 0x2582126c76d0122)) (q (w 0x29941268493898e 0x3141de424d844e 0x122624486188a5b 0x160229ac57f03d1) (w 0xdbc3fe457988e2 0x2841ec86d88aff 0x90c106874c87b3 0x180c3048870841b))) (q (q (w 0x127c1f983308b03 0x67432843318512 0x21241c181b8833b 0x4401842218442) (w 0x1e4a018c2e105b6 0x8f4164438387a2 0x90c03b86428b77 0x18261e886848c07)) (q (w 0x187635782110d35 0x1a24342803d0d0d 0x1b6607886508c87 0x26ea037c0d300dd) (w 0x2d405b80e11306 0x1c1c3c483170142 0x52e0a586508dcf 0x3a383c09d11e1)))))))) (q (q (q (q (q (q (q (w 0x197c070872f8fb6 0x159428b47838e0e 0x1e4e23588408a2f 0x1fa21d6c4e90759) (w 0x3841fe47a18fea 0xff632e87830cbe 0x108439480750c9d 0x1b9c02a87270846)) (q (w 0x1ef44784075832a 0x3a03ac0750f07 0x1d41f289bb0e0e 0x1ccc33240758fb6) (w 0x7410e87270e0f 0x7bc06a8074803b 0x7be02c878280eb 0x1d61fe80750cb9))) (q (q (w 0x1cbe02c80d50e5d 0x25c0e384f903cd 0x723d8c0e30f07 0x354010878904aa) (w 0xf940288664803b 0xec39383a90ea2 0x7413980690dce 0x1543d8800e80a3)) (q (w 0x5040f7801d00a2 0x10c1fe865d00ea 0x20dc153401d8ca2 0x114c22184950042) (w 0x11a43f484f9086e 0x146491800e8043 0x15604b81c703cd 0x18402c8783001d)))) (q (q (q (w 0x1cba010c6510042 0x22a03ac021003e 0x3740e3837b0432 0x142c3f78069001e) (w 0x1d43f484f9086e 0x742348021003e 0x7612e86510cba 0x1c62010c43106d1)) (q (w 0x74078801d090e 0x15c317800e80d3 0x198c00e806900be 0x189a00ec65d0a2e) (w 0x2dc00f80610776 0x4e2004c09d0012 0xfc32c401f802e 0xfcc14487f080d3))) (q (q (w 0x22e236800480eb 0x1ca06ec6f511e1 0x36c00e80dd011a 0x1bfc002401d91e2) (w 0x15c32840738d7e 0x36e23b866080af 0x287206ec477117d 0x71e1f680f188de)) (q (w 0x19420f7c03f0d05 0x51c32842198916 0x11d43e28300828f 0x138c4274255858e) (w 0x952144c4110962 0x20242af84a70a9e 0x96c17483a684ab 0x23a40e7425f84be))))) (q (q (q (q (w 0x134c12a8475067e 0x141412f855109c6 0x5e212fc55f094e 0xcac3054179835a) (w 0x5c39241ad9522 0x2032174c479054f 0x134428184ff0142 0x70c3898039040a)) (q (w 0x9cc064890f045e 0xf432e407180e2 0x1c603885bc845f 0x1e740718263076d) (w 0x11c40e184f90f82 0x1c43de893286d3 0x16c3dd865e80e3 0x1c4064809d0162))) (q (q (w 0x13d4281875c80b7 0x1c6038865e874f 0x196411a81cd040d 0x234287890f03d6) (w 0x1972015c6f50056 0x1bd4046802b12f6 0x25c332800f0e4e 0x16c3c380c90142)) (q (w 0x19641b486628057 0x1eec36780650ca2 0x32405880430196 0xae038802b074e) (w 0xef202dc2ab00e9 0x2102038c53d08f2 0x157421440758552 0xaae287892a839b)))) (q (q (q (w 0x1f9a1b4c48f0ca1 0x13ec04d43a78a0e 0x2fe29780be8137 0x3206cc0d906ad) (w 0x354140400d86f6 0xd5e2ae83c48503 0x7921dbc4f90981 0x13ec1c841e5844e)) (q (w 0xeee0c083be8723 0x13c21dfc3d10799 0x14840c943c589be 0xad615a83308327) (w 0x4ca198c0e70bcd 0x6a4328413388d6 0x6ae0d586508353 0x19420d7c1af0ca1))) (q (q (w 0x11ec32843cd890e 0x1046240865087fb 0x19420d8c1b10ca1 0x18c32841a5834a) (w 0x19e033865080c7 0x194202fc05f0ca1 0x45c3284115822a 0x47608e8650822f)) (q (w 0x194208dc11b0ca1 0x46432840ef81de 0x5160a286508233 0x4920a4c1490ca1) (w 0x4ac09341258256 0x3e609580f8824f 0x4ae11588131459 0x110a214c4911395)))))) (q (q (q (q (q (w 0x3e2218c4f90db2 0x5d6221843d02ea 0xbb221ec1af0291 0xfc34842ed80ce) (w 0x46400744438d1e 0x2bc0a5447b8d02 0x20e041858c8903 0xe4a0c7c18f0249)) (q (w 0xf3421843938386 0x121e10c89088863 0x109c19080810a65 0x17c451800e8103) (w 0x7a627d81e88917 0x123e23b89f70d2d 0x6960d581a502b1 0x2b42d6800301d5))) (q (q (w 0x87c112857b0aee 0x4340ed81dd05ce 0x6dc0fb853d03f2 0x19c1b482ee821b) (w 0x1a2c365868283bb 0x17c05d42e78d0e 0x2e4389800e8177 0x8d4275846685df)) (q (w 0x143408d81ff040a 0x2e402b800e88cf 0x156c47f859a8983 0x1ada26fc50f06e6) (w 0x9ac09344f18c1e 0x248c0e588a30e12 0x1840338059001e 0x13a440b426b816e)))) (q (q (q (w 0x145e10c892089eb 0x13fc0ab81270401 0x14240e18393116a 0x49e27d80a1003a) (w 0x20f20abc5410b11 0x20b424e84cb0de6 0xd72100c1050fa6 0x474230435d8432)) (q (w 0x17c52e42c5858a 0xa96152878888c3 0x23fc161c2c30601 0x14be45d855a89ff) (w 0x14ce1d4833b018d 0x69207cc15501f1 0x55639681490392 0xa5e14b84850a51))) (q (q (w 0x1eba294ca210c21 0xdec376409d813a 0x14be1b9852e8aa3 0x1902245c11b0915) (w 0x162605c857b80ae 0x4a40a3459b816a 0x11140a441298296 0x562222c1ff040a)) (q (w 0x9940e481ff022a 0x12bc05c42658c72 0x1e3c2ab894a8b5b 0x20422f3c1b7020a) (w 0x183e15781330e46 0x203a313c06704b9 0x8f4169462f8236 0x46c1fe81488c73))))) (q (q (q (q (w 0x6c00c86fc8293 0x1e3411183308ca3 0x88c0dc43318dfa 0xe8c19283a08373) (w 0x157c0d78704864b 0x10dc23a82128743 0x11140a342138d86 0x8fe11f83c0888b)) (q (w 0x1ae434a82550d6d 0xda425382c484ab 0xf0601f86a4858b 0x1f61fe811700f9) (w 0x169a08bc1050f21 0xed440146cf833e 0xbee1aa82fa876b 0xd561e686d90881))) (q (q (w 0x102431086ef001d 0x5c60b880aa8813 0x1e12310c4a71032 0x3d624d80f50546) (w 0xc02151c67d0601 0x1b344db449b8a56 0x240408b82a9093a 0x80c18046cd8802)) (q (w 0x26da101c0e1085e 0xd5c07a800f0412 0x1f2400684e509ce 0xa6c18085090802) (w 0x1302006c52304b6 0x2ee0708a090176 0x3d615884070601 0x3a203c4850ee9)))) (q (q (q (w 0x72c260c05700be 0x25e04b875c89cf 0x1a42126c6090499 0x1434345238f4a) (w 0x228408646098d0a 0x8d429e410d836e 0x12361e8848c8dcf 0x136e28384db0aa5)) (q (w 0x1b640d880630295 0x108a376c649079a 0x1bce11383d10102 0xf44081819d0dd9) (w 0x108c040821d0cfe 0x1bb2040c6f307a2 0x934341467f8f0e 0x3ac2d88630849b))) (q (q (w 0x77c2c2895903a2 0x56c113883907a2 0x32c33f824d04ca 0x11a410840818102) (w 0x204002848c8197 0x784145876a8103 0x3ae1e686d9076e 0xe2c248828b06a9)) (q (w 0x3ae075808d0706 0x3aa040c08107a2 0x20423483d10422 0x20632f86570cb6) (w 0xb32075c831048d 0xea417d84ed0f96 0x204200855d13a2 0x1b9c26d42478a0e))))))) (q (q (q (q (q (q (w 0x1e34200803d0aba 0x20411382470caa 0x10c2123c0810e16 0x13a41af81cd062e) (w 0x19f417d86d70602 0x20420082470aba 0x195c32d8081045e 0x9844c540818742)) (q (w 0x27d20e6c21d0a76 0x3bc2404247892e 0x9ac13283690356 0x20403386550172) (w 0x6dc4b08678849b 0x195c1cc848c84cb 0xa8a126c65f049a 0x1024126426b87f6))) (q (q (w 0xf74134424d8102 0x93432d42698372 0xa8e108865e849b 0x934385808106d2) (w 0x10744b0424d8cae 0x93432d42fb8b0e 0xd3c17d8036849b 0x1e3c3a78017036e)) (q (w 0x1b7c004855085f7 0x2628383fb0ea2 0x25aa18bc0050cb9 0xd562008507076a) (w 0x10fc14584eb0a69 0xed624884f90882 0x26040824d0011 0x1e5c4f143b7862e)))) (q (q (q (w 0xa2c432443187a2 0x78c10e843f8f32 0x52c39381a5038a 0x13e436c80670cbe) (w 0xedc126808108d2 0x196c2888009101a 0x20603385bc8013 0x1060a380410251)) (q (w 0x220f1c21d0769 0xb8c1c740098742 0x9361b4806701c2 0x48c08d848b0889) (w 0x142091c3fd086e 0xb0420882ed053e 0x1dc208ec96d023a 0xa8a14fc08f0122))) (q (q (w 0x114a151c00907fa 0x134c3bb80ef092e 0x7dc11a884b107a 0x1f407d87b3036e) (w 0x14142a084370d86 0xb8e1518009094e 0x29c4b0857d08fd 0xe143d38291051a)) (q (w 0x1ecc18e81b7019e 0x111c36188430552 0xa4634983670d1e 0x2415187b30d85) (w 0x3fc315847285db 0xa4416882ed04ca 0x1a54291869307a2 0x2422482e30546))))) (q (q (q (q (w 0x1884258882481ff 0x157420088ed09c6 0x3fc117829188a2 0xc0207fc00907fa) (w 0x129c2af854f0512 0x3fc12f80088513 0x5640e281e681ff 0x1b6427c807d02ca)) (q (w 0x97e1fe84370616 0x23a40ac81a3001d 0x13e4254818b00fa 0x141421b830b0db2) (w 0x141412f82c507fa 0x1f632d80ff0012 0x80207fc1070af1 0xeac1d484e50552))) (q (q (w 0x3141a8418b8a0e 0x8062928a648347 0x19c42e342a38446 0x278a162c7c70ae6) (w 0x164c34042e393b2 0x62e236818a85db 0xbba1a8ca6f14cd 0x163419842ef8fc2)) (q (w 0x19ba1c7c1b70c0e 0x5b409f425b84b6 0x2444a1879a82db 0x216435043ab81ce) (w 0x60c2bc856c876b 0x744339887d0c5a 0x1614110883901ca 0x2440478797070a)))) (q (q (q (w 0x23e11383d10e82 0x7464b086731071 0x197c03e8541011d 0x1a0c42c868a811f) (w 0xdec04e800e876f 0xcec03683a709da 0x40c32480d3018e 0x13d436f406d85a2)) (q (w 0x13e4036868304d6 0x1b62a0885f046a 0x219c28f83750a6d 0x8d4036809d894e) (w 0x1b62a0885f07a2 0x287c00982d90ce5 0x147409d813f104e 0x108c43e83210306))) (q (q (w 0xac21388db103e 0x1f42a0884900da 0x1b6047839907a2 0x11c41db85930cc1) (w 0x23c03e806d08da 0x103c15f809e80db 0x129c223843709f2 0x11c434586830a0a)) (q (w 0x27e03e860908da 0x23c03682350f0e 0x296c075406d8cbe 0x14ec2c284c301ca) (w 0x13240eb89e2811f 0x3ac40d8a5b0276 0xeac151808f0456 0x1a3a047c3d10f8e)))))) (q (q (q (q (q (w 0x1a02063c25710b2 0x261413740eb803a 0x195a081c55f0506 0x23c33086550a26) (w 0x23e03e854100da 0x11c4063c0c70cc1 0x1954047846908da 0x29ea047c06d00fa)) (q (w 0x23c2a080eb0206 0x1a5a047c3d100da 0x4e2005c00b0b26 0x155c02281d7075e) (w 0xc3426380cd0a7e 0x3141498a4d103e 0xf444bd81f10122 0x27a135c00508e2))) (q (q (w 0x17ac2d4826b0016 0x5442ee85e30bbe 0x1974002846d08e2 0x8d403e8541011e) (w 0x85a005c65f00da 0x6dc41c89590aae 0xbfc4d8406d844e 0x23c114895e811f)) (q (w 0x169c082813b0026 0xf440ea89588027 0x108c18a8426811f 0x18b40478275103e) (w 0x8ec11b82ff0b9a 0x1b0c330415187a2 0x14fc0b3813b01f6 0xf4400981510452)))) (q (q (q (w 0x2c11b823b00da 0x105c448401380fa 0x3ec33084a710ce 0x1504049807f03f6) (w 0xc3414985f10b2a 0x14fc263851f0032 0x8a41dc843112b2 0x4c236847102a2)) (q (w 0x1f411a83d100da 0x756005823b046e 0x1fc0fd83251075 0xa4c2f885950126) (w 0x131400c830d0ec6 0x256443a853f098e 0x54411483b90862 0x1b4009846d08e2))) (q (q (w 0x8dc11d81d507a2 0x1bda009c00b00fa 0x1f1c5638093805a 0x19d40eb826482a3) (w 0x54409f813908e2 0x1f1c2ab87550ef2 0xf4456381b70546 0x16dc1c4815e82a3)) (q (w 0x18b431a86730aee 0x1e5c53784c70a4a 0x14ec4ac808f0a7e 0xe0a0eac3d10fae) (w 0x8b2132c3d10cd2 0x3b607685b10bb2 0x75410583af0276 0x250c537838a83ab))))) (q (q (q (q (w 0x6fc03f81fa845b 0x8b40a881d4837f 0x33421341d587a2 0xa4c135c2d9009e) (w 0x17742f185eb0b52 0xc340b381410496 0xf4411689590a7e 0xfda0b3c14d029e)) (q (w 0x9be14982f309fa 0x17ac2d4861b04d6 0x1b1c12585dd0bc6 0x58c0b58141143e) (w 0x53c1e8822d02ce 0x19ca0a0c1d5029a 0x10c44ac853f0032 0x19cc1c5416787a2))) (q (q (w 0x272a0eac3d10706 0x21340fd83850ce6 0x4e40ea81bf0126 0x5441e883af01da) (w 0x50423881670416 0x6c00a81388127 0xe2c008801e802b 0x24c03580fd002a)) (q (w 0x5441e881670416 0x92a008c14108e2 0xc3414985e90bb6 0xf442a089590a7e) (w 0x9ba00ac07d08e2 0x17742f185eb0c36 0x5ac50f86c70496 0xe641e88541002a)))) (q (q (q (w 0x5340a7807d08e2 0x10c400c8958802b 0xe0c00c86c68037 0x4400a801b02d6) (w 0x1f42a083990282 0x461e880130016 0x10841f288670cc1 0x147c303856b09fa)) (q (w 0x19cc4d285371396 0x8d42a08167075e 0x14238846d07a2 0x1f44bd81f10032) (w 0xae42638606802b 0xa4c19283a3149a 0x177c2f585f90daa 0x53412585dd0bc2))) (q (q (w 0x11c400c8015029e 0xd9c4bd81f108da 0x4c008865d000a 0x2e005807d0a82) (w 0x14ec29c83d507b9 0x2e005865e8023 0x2534312847d02e1 0x4e1b0855d094e)) (q (w 0x360d382d10019 0x136a00dc02502f1 0x6a00fc55d0802 0x205c24c817701e6) (w 0xf400f865c8037 0x2e11a800b003f 0x154c3f484d3039d 0x1f428384010522))))))))) (q (q (q (q (q (q (q (q (w 0x96234829b0aba 0x9437d80130d3d 0x4e03e846d08e2 0x9e4113802b0ca9) (w 0x1ae005802584fa 0x132414384e108b1 0x75c1c3838b098a 0x206c09d813f114a)) (q (w 0xf443e383ab0546 0x1f42a08a7b0127 0x124440e40ed8a0e 0x1f429b84750d86) (w 0x854269851f07a2 0x3b434b84a710ce 0x1982076c06b0d2a 0x24e42b807d0126))) (q (q (w 0xf44049810301d5 0x1ac28380ed0cbe 0x17141714093882a 0x8b42d38105005a) (w 0x27433040ed87a2 0xf4411685b501da 0x9e411381ed0a0e 0x3ce049800b00fa)) (q (w 0x210424e82a912e9 0x197a08bc507022e 0x1d52079c41501e6 0xf443a682a30f8e) (w 0x14ac00d83008273 0x154c25684d309c6 0x157c44181cd0aaa 0x27400dc5070d2e)))) (q (q (q (w 0x9541e8822d0272 0x1f40f68541022e 0x24e005809301e6 0x2b1c4f8813904a9) (w 0x24e20a8092813b 0xca2079c26d0d01 0x92407941178092 0x940a6c5410283)) (q (w 0x63a012c0930016 0x19840b8c6c30f16 0x7b428380ed02ef 0x2c03e8279044e) (w 0xf4411685b5082a 0x94005807d0126 0x98434b41798cbe 0x3b40d3c171031f))) (q (q (w 0x3b603e81ed0a0e 0x16d407682611095 0x15041e8809d045a 0x9403e80930016) (w 0x1432e865f02f2 0x2c1148278804b 0x8ac2c24093804a 0x27603e80e507a2)) (q (w 0x3ec09d81631149 0xbb442586970fe6 0x1f42a080eb0206 0x197c04e83d10a0e) (w 0x9404980050cba 0x155a04ec093029a 0x5ac29b40ed836e 0x219c00d41038a76))))) (q (q (q (q (w 0x197420a801b8cba 0x7dc08281a707a2 0x3b408184c70a3e 0x24c012800b07a2) (w 0x27403e81ed000a 0x129c33040258cbe 0x5dc200855d0aaa 0x1ac0f6855d0d9a)) (q (w 0xc5c005807d004a 0x195c006865480d7 0x10042ae8555094e 0x14035865d001b) (w 0x1ac0798093804a 0x24e04985410492 0x7c0c781ed02e1 0x2c049807d0d9a))) (q (q (w 0x1574002806b0cba 0x8440f5401f804a 0xedc28384690d6e 0x1f400f847108da) (w 0xed40658592804b 0x11c423683b7004a 0xedc136807d003e 0x1f400f847108da)) (q (w 0x1a2c1088786804b 0x1ae23684690d6e 0x27a049c00b1445 0x24c04ec59302e2) (w 0x1f400f802500d6 0x11a406383b6804b 0x1ae03e847108da 0x126a049c5c100f9)))) (q (q (q (w 0x2214223894d066e 0x1a04341855f10ae 0x219c28f8188813f 0xaa41cf83e507d6) (w 0x95c34a83d1088e 0x27e1b38469013e 0x27c063c26d02e1 0x197403e847105ea)) (q (w 0x9404fc09300d6 0x269c1ee4025803e 0x131c26680f39396 0x3ec09281f702f6) (w 0x8a40f686c30f16 0x1b0c07d899507a2 0x197c00582790126 0x40e012807d003e))) (q (q (w 0x4c439e87530df9 0x1a5c00e81318e9a 0x1f400f846d0016 0x1d3209dc103004a) (w 0x4ec012800b12ca 0x1a3c24a828882d7 0x11a4253885901ee 0x7da0bbc07d08e2)) (q (w 0x13e407d832d0852 0x7c41e8828b0d86 0x4ec0b581770cba 0x940f6865f0206) (w 0x1a2a012c01f0016 0x4c03e846d04da 0x3ee012801f007a 0x5c434f83610c75)))))) (q (q (q (q (q (w 0x11a407d84a70522 0x4c2ae807d08e2 0x3ee012801f007a 0x2444064827d031d) (w 0x11b400586fb0fd2 0xf4009807d0aba 0x7b40b88025003e 0x9401e801301f6)) (q (w 0x85a005c07d003e 0xf4441c89591092 0xab416e4013844e 0x28dc187877f026e) (w 0x66c55a88490442 0x271a00fc22710ea 0x171c00881a30986 0x77c0cd8197003e))) (q (q (w 0x4c32f4011844e 0x1f4005819b032e 0xd341a1847e8027 0x23c13b881f084e) (w 0x15dc2e6860d0c5a 0x7e1e888490b96 0x65c0cd801302ae 0x4e005807d033e)) (q (w 0x198440d80450279 0x23c04881d7018a 0x15dc2e7862d04ca 0x2c42387c70b8e) (w 0x961e8807d0ce2 0xf4429d8a4f0cc1 0x75c270813c808b 0x13244f189a7070a)))) (q (q (q (w 0x1f1c22b8a4f08b6 0x19840c0817d07a2 0x940be8181008a 0x3aa012c07d0016) (w 0x4c012850703d6 0x197c00985410282 0x65c0cd801e8027 0x4c32e401f833e)) (q (w 0x20ca009c093000a 0xa8c09c817f00da 0x961e88847158e 0x11603e801f0015) (w 0x131c26681bd01e5 0x20cc41a820080db 0x414084806d03ee 0x1a5a036c3d1108e))) (q (q (w 0x114036808f803a 0x1f40058541004a 0x4c2022c0130cbe 0x141c047840b102a) (w 0x12fc1e183010a56 0x11b400f86970abe 0x1fa4234800b032a 0x272c0fb406d80fa)) (q (w 0x7c400a80190ce6 0x1b400ac65d12f6 0x197c1e88847003e 0x4c0228471026a) (w 0xc02009c00b00fa 0x66269852b0a62 0x102c21087350601 0x125c49e404587ca))))) (q (q (q (q (w 0x14ac3bb80190602 0x11432a84b310ce 0x129c1e88475058e 0x31c00581950026) (w 0x4c002807d0cba 0x12443ac801a8033 0xb1c0b880f7008a 0x129c224819508ea)) (q (w 0x19740f683d10026 0x642a08025003e 0x197c002807d0016 0x6400f806a8033) (w 0x27200dc07d0016 0x6423480130422 0x6404f801b00fa 0x1d340bf88348037))) (q (q (w 0x940bb8014804b 0x7b4423801f02ce 0x4c2a083d10036 0x2c00c813508e2) (w 0x1982009c65f00fa 0x1f400586590022 0x65432a8357080e 0x46009855d0016)) (q (w 0x67c1aa858b0c91 0x44005801300fa 0x4418980128023 0x1a8c20383568023) (w 0x11b423882910d16 0x65403e801108d2 0x46009855d0016 0x1f42c5818b0c99)))) (q (q (q (w 0x44005819f0802 0x4c189807d0026 0x32005c013045e 0xf4005865d029a) (w 0x63c26d400d8026 0x100403e855d0316 0x4c01e800b0cba 0xc4c32e400b801a)) (q (w 0x196c0058013007a 0x1b8a006c6e10017 0x1dfc52140118bde 0x16542f84013829e) (w 0xdcc0508904802b 0xd643bf401989f6 0xaa41ef401b8ece 0x9602184c105be))) (q (q (w 0x109a022c00d0cc9 0x148400d406b8e4e 0x106c00dc3e907de 0x1ae022808900d6) (w 0x108c1a58343077d 0x196432d806b084a 0x61c088878c80d7 0xcc2a6853d021a)) (q (w 0x24642df8769047a 0x1a5a019c855036e 0x94058406d8246 0xa341c08266804b) (w 0x6dc4ab80310f7e 0xa342fd82ba8063 0x21ec00d860306d6 0x19442b7401b8486))))))) (q (q (q (q (q (q (w 0x26e429e85970716 0x1f63e381b708f2 0x1982044c0ef0295 0xa3409185490f9a) (w 0x9d40b1821f098a 0x1d0c1c3838b0aea 0x234287841d07d2 0x3243dd80630162)) (q (w 0x151c2ea854c811f 0x894131893a8127 0x6c40a4409d82b6 0xf241e787cd0cc2) (w 0x24c42a87bb00c6 0xe1c13a86c88127 0x23c04e80930e86 0x18c28780b1011a))) (q (q (w 0x3243dd86590caa 0x143c036408f808a 0x193403782cc80db 0x1164036862f04b2) (w 0xaa416f8047005e 0xe1c1de8365131e 0x9404687e51336 0x19541f783e50192)) (q (w 0x114047841d083e 0x1c0a012c65900d6 0xe1c05286c90396 0x2c403d808d0046) (w 0x192c0d8850f00c6 0x5640d487288047 0x1ba40ff81c9022a 0xd2c1a0802304b2)))) (q (q (q (w 0x195406487270842 0x1ac022808f004a 0x107403e40238cb2 0xe64332823d0066) (w 0x96011806b001a 0x196420f83990035 0x8c02283d100fa 0x1ca200dc39900d6)) (q (w 0x195c064801b035e 0x1ac012804507a2 0x142c091401b8cb6 0x6e00d81910caa) (w 0x8e0d780d50739 0x1c9c399807d0cae 0x6c1cc80450632 0xaac3cf401b8cb6))) (q (q (w 0x45c16f4025836a 0xca4443402f85b6 0xab426184548067 0x4f2023ca39093e) (w 0xec2024c049020e 0xce15482b30066 0x1240ae83bb0341 0xd2c2e8852d01fe)) (q (w 0xe6c017888d111e 0x11c1f283e90066 0xc64332402f8f8e 0xa043304033801a) (w 0xbc432b821d005e 0xcc32a850f0e66 0x3400d86650e4e 0xc417c402f8cb2))))) (q (q (q (q (w 0x10841f485450a86 0x11341a5828d10f6 0x17cc23c84aa8063 0x82019c605047a) (w 0xe1c38d8383061a 0x173c0a840218716 0x904010803100ee 0x181456387c70066)) (q (w 0x1c9c332887b00e2 0x6c017800d0732 0x155c1ee40218cb2 0x17bc14a8326805f) (w 0x28dc31980e70efe 0x14840a78a431056 0x1e02018c3cb07a6 0xf4434a403384c6))) (q (q (w 0x1aaa024c691008f 0xffc188406387a2 0x8ac2e3406b87f2 0x24a4180406d8446) (w 0x9742bd88f080df 0x1ee1b4808880e3 0x12d424c81ab0979 0x19c0aa81150066)) (q (w 0xce28783fb06d2 0xa5c107806101f1 0xaf40ee407d890a 0xeec09f408986a6) (w 0xc7c035408f8202 0x8d4299406b87fe 0x22f43f280b68127 0x27e4fb8656813b)))) (q (q (q (w 0x13cc28c84d70139 0x140423b82190982 0x1d7c32a409d81ba 0x1ce404f809d0cca) (w 0x1f4180409d88ca 0x11dc28b83fb0e1a 0x2763318465013a 0x148439987b70a71)) (q (w 0x31623787ce8163 0x46c10284e70889 0x1e62063c50d07fa 0x1db4048822703a2) (w 0x15741ed40dd87a2 0x162449940ef81ae 0xb5c12340f381ae 0x3ee2b3824c81f3))) (q (q (w 0x110a07fc9f70d35 0x4261bf810393ee 0x372086c9f70d1d 0xfb43654111836e) (w 0x3d43ee8300822b 0xf7207ac42f0562 0x36c33141178472 0x198c10c851a81b7)) (q (w 0x198c2b286568247 0x8f450a41238246 0x195404e865d07da 0x24dc06d81230cca) (w 0x48e32d86630432 0x1a02098c9370d19 0x27dc24187d501e2 0x198c07f83ed091e)))))) (q (q (q (q (q (w 0x4d6091809d0cba 0x45604e81150cb9 0x31209bca170ae1 0x1d141b78137020e) (w 0x1974157874b07da 0xabc3d68115013a 0x197409a812301b6 0x2a42fa40db813a)) (q (w 0x6dc47180a9814e 0x197433184770d7a 0x48c06d8227013a 0x120c0984115826a) (w 0x198c06d86af022a 0xce206dc66308ca 0x198a08ac1f906fa 0xfb41e041098212))) (q (q (w 0x48e04e865d01b6 0x48c08486f10cc9 0x24dc32a410981b6 0x196c33182190212) (w 0x198a084c66306ba 0x1d7c35e41038206 0xf02091c66308ee 0x40e0818123096e)) (q (w 0x198c081893903dd 0x198c232810901b6 0x35c07a40db8cb6 0x36c32f86630ac6) (w 0x27c33140db8cb6 0x11943ab80fe813f 0x36c04e865d0cc6 0x1974331848f055e)))) (q (q (q (w 0x120c10840f5813a 0x3d606d80f50cc6 0x198c07a84870cbd 0x198c232812281ff) (w 0x93c2f3809e8207 0x36c07f83670e7e 0x27c081809d0cba 0xd7c368409d81fe)) (q (w 0x12bc2168433066a 0x197c3318563078e 0x1cec04f40ff81ea 0x40c380868c8207) (w 0x197c2b1809d01fe 0x198c232866301ea 0x198c39985ae813b 0x36c1e88227013a))) (q (q (w 0x119406d809d0222 0x27632f8663013e 0x27604e87ff0cc5 0x27404fc0210cb5) (w 0x27401086ae81b7 0xabc30f86ca81eb 0x40e42281da81ff 0x42635e800d0d65)) (q (w 0x446343800d0d19 0x48e04e80210d55 0x19dc25183e90ff5 0x4c629087f710b6) (w 0x17fc1b882f70cf5 0x45e1878116826b 0x3434941378e66 0x3435c41398d36))))) (q (q (q (q (w 0x11432e413b8d62 0x8ac2318102827b 0x1e340b186fc8207 0x52611e853c8283) (w 0x7e209bc193026d 0x6dc1208a3705d2 0x53e24f847e829b 0x1cf423c8149054d)) (q (w 0x89c11e891b0f1e 0x274235860e8293 0x266419586c082a3 0x3a426184c50eca) (w 0x1cf405389610382 0x11ac0db8a590282 0x167a074c22b013a 0x1b2c3fe879703a6))) (q (q (w 0x2742358005055e 0x5562cf86148283 0x14157874103b6 0x16120abc09d08d6) (w 0xabc15389cd02aa 0x1fc04e846b000a 0xb6a0acc14102ae 0x56e1a383d3128a)) (q (w 0x1d120aec49d0c51 0x2c20b1c5210ef6 0x11ac00282b50f52 0x702058c227013a) (w 0xabc0db80e90fd6 0x11c4018867081d3 0x16944584031813a 0x188c30585c308ba)))) (q (q (q (w 0x112c1f689790062 0x59e04e8471000a 0x4de16981371459 0x1422580310b95) (w 0x16720b5c09d08e2 0x1604009804f011e 0x5ac04e84710462 0x1ea415a82310ba6)) (q (w 0xabc04e8471000a 0x1b8c1ca8558811f 0x17c4157800507ba 0x9ac16f416b8b9a) (w 0x5ac1a383d305b6 0x27423885cb0b52 0x41c3e74177855e 0x28dc1e9859f054e))) (q (q (w 0x11c400281b90ce2 0x312083c2af013a 0x420bcc80112e6 0x20ac3bf86330636) (w 0x19c452181d30f56 0xabc04e8471000a 0x58c02785808023 0xad4118808f0256)) (q (w 0x27423880050f52 0xa7413c408f855e 0x1294183412b832e 0xbcc0e9863d0a76) (w 0x11c4008816b0b9a 0x4604782af013a 0x5ae04e80210d39 0x191a0bec00b0d5d)))))))) (q (q (q (q (q (q (q (w 0x124c1ac418187a6 0x40e0818268830f 0x94406683450cd5 0x223421184210fb2) (w 0x6262bb85a30b96 0x140c5c3670765 0x64e2d58660831f 0x46c0ff41958cba)) (q (w 0x16ec1648687046a 0x65432f41a18d66 0x3842b38378832b 0x69e079865e8347) (w 0x6a604e80c70c85 0x6a400585bb0d5d 0x197c04e803d034e 0x52a0d4c1950732))) (q (q (w 0x5cc40580f900be 0x48407d81af0ace 0x14441fe81a70352 0x2740ca865f0732) (w 0xe6407986fa81f3 0x2740ca80f90cbe 0x31e063865481e7 0x3cc063837f05f5)) (q (w 0xbec07940f98892 0x27407c813c82e7 0x76415381da81f3 0x6a61b988aa832b) (w 0x3e406384490b75 0x3e609e809c818f 0x76c0ec8017006d 0x12c1704017836e)))) (q (q (q (w 0x8c00b40378696 0x195a011c3ed040e 0x1a1a025c071018e 0x50c34740c78c5e) (w 0x2c30e890b0d22 0x68434941ab813a 0x2c0d586b50343 0x274025844901e6)) (q (w 0x37434d41ab87fa 0x2740db800b0d5e 0xbd452685fc81bb 0x16ec348869306ce) (w 0x6ac16880dd0a42 0x6ae025844901e6 0x6ac08ec11d0035 0x274025844901e6))) (q (q (w 0x27400586648357 0x1c5436d41b58096 0xfb44bc802310a6 0x1484106807701e6) (w 0x11240d5865d037f 0x1124079811d036a 0x120d5c09d0096 0x1abc34d86b50196)) (q (w 0x1a12065c09d0016 0x119c34081c18632 0x3cc1f6804b0356 0x3cc02580cb0892) (w 0x12c06581a10892 0x1a0a065c44901e6 0x6ac233868505e2 0x112407981b507da))))) (q (q (q (q (w 0x46c21e41a18096 0x1b1208dc41100ce 0x1d5c1f6897b154a 0x68408d86850393) (w 0x6ac025844901e6 0x32c06381b50196 0xfec03740c78356 0x12c08e80c680df)) (q (w 0x12e04e844901e6 0x31e1bf82fb0cad 0x1e3c1bf80e9069d 0x3bc35240cb8e9e) (w 0x197c07986570196 0x12c33040c7818e 0x8742af82848197 0x15fc2fa411b81aa))) (q (q (w 0x2742358a590152 0x1994130811a823b 0x19641bf80cb023a 0x2ec32f40c7818e) (w 0x31e063865c8177 0x46e02581730d2d 0x18fa063c03f018d 0x130405782dd06ee)) (q (w 0xf3422240af8086 0x2dc230809908f6 0x13dc05786810a12 0x1a6c34782af0b36) (w 0x27402586970df2 0x5404a4099818e 0x1fc000802d060a 0x6540aa81868003)))) (q (q (q (w 0x56c0ab800102b2 0x196400ac2af0282 0x12c0c8822706fe 0x69c04c80cb013a) (w 0xe84332407f807e 0x1fe04e813d00fe 0x1a0434780770265 0x25604e89790d2e)) (q (w 0x32c3b780150d05 0x12c04a890b044e 0x5603f809d06fe 0x1a0434780e902a1) (w 0xfcc1f883d68133 0x28b43998207061e 0xdfc057c23d044e 0x1a0a063c0f30132))) (q (q (w 0x3cc04c80c70162 0x172200ac07f002a 0x8c408785b90f52 0x1a0c3ec82af093e) (w 0xfb4011868b0ede 0x2ec063c04b013a 0x5600a807f06fe 0x2cc12285a10319)) (q (w 0x5c42986031472 0x25e408d80770bee 0x2ce1f685210a96 0x196200ac03f0029) (w 0x32c0d3809d1196 0x197401f801500fe 0x1ce03986ae802b 0x1fe04a890b0381)))))) (q (q (q (q (q (w 0xf448d82270151 0x3cc32f86430132 0x1444004807300fe 0x1fe04e804b002a) (w 0x143b783b3037d 0x2741f680c706ce 0x54434e40958096 0x197c321803d00ee)) (q (w 0x1cc03f809501e6 0x12c00a80090a22 0x1ec1294073813a 0x37433a81af043a) (w 0x1abc372868d0cbe 0x27402580150012 0x1de039806705a2 0x1ee34585bb0d2d))) (q (q (w 0x1ec0c780b30d09 0x5402583ed0ac2 0x48203dc0770a42 0x197c321803d015e) (w 0x1dc00a851100f6 0xa7c3b3407b813a 0x18c4bd80cf070a 0x12c34586ab0fda)) (q (w 0x1dc03982d1002a 0xfb40c7802280c7 0x1a140c586088047 0x541f680630046) (w 0x197a011c07700f6 0x1ec039802301f6 0x5400486648047 0x1aaa004c09d0096)))) (q (q (q (w 0x62c29140638392 0x196a039c3ed0d22 0x18c039822714ca 0x8c0f680150096) (w 0x1a72039c0090a42 0xf409080810162 0x144403980f30cbe 0x1ce0048015013a)) (q (w 0x54025806301e5 0x18e004802303da 0xfb40c780150cb5 0x25da004c0630012) (w 0x8c2b381af04b2 0x1974004865f00e6 0xe640a486548013 0xe6409e86570012))) (q (q (w 0x6a00ac09d0012 0x54004862700e2 0x21c2604023813a 0x23c420185bd0676) (w 0x24025865f0e3a 0x54011862701aa 0x1bc1ad8032802b 0x143c04e800d0096)) (q (w 0x1ed2011c009002a 0x6c2cd84df0186 0x2400a809d0096 0x12c39584c08037) (w 0x2600480150a1e 0x56011801b0cbd 0x6c00a80090b59 0x145432b40098046))))) (q (q (q (q (w 0x4f400ac0090caa 0xbaa00dc09d0732 0x2dc0528935130e 0x248c43480b90192) (w 0x6c44c83e50582 0x3c49180148037 0x8e00d806100b2 0x44409c86cf0c9d)) (q (w 0x3c49180230d7a 0x10c032806100b2 0x2400683990036 0x12dc278401b813a) (w 0x1a2409d86950ed2 0x27400483990036 0x24459858e8037 0x1a0c1f1858e8047))) (q (q (w 0x6a405a83e50046 0x8e1b9888b0c82 0x32421187e305b9 0x2d41f282a90086) (w 0x142c0d4855b016e 0x1a3c1b9888b0c82 0x27c00d80150046 0x34332801b013a)) (q (w 0x82200dc65f013a 0x1ed438f84d90186 0x24a4180852f0ab6 0x8e287837311fe) (w 0x8c046822703b5 0x23fc2ad8a29004a 0x1ed41f2850f06e6 0x24a41614023807e)))) (q (q (q (w 0x23fc011882f0c82 0x195c00d850f06e6 0x174c1a286448047 0x223432d8829084a) (w 0x2439887bb0332 0x96287806f0606 0x274006807d0011 0xce00d850f00de)) (q (w 0x17417587bb130d 0x1bc01280a50052 0xb0444c887907ca 0x6c28780331246) (w 0x8c06d86570046 0x11404e401b8cbe 0x10aa00dc01b0047 0x100c38e87c3104a))) (q (q (w 0x6c2d58014804b 0x201c4b48024802b 0x35c11380150a1e 0x2741cc813d0036) (w 0xe43d040158cae 0x2404e803b00b2 0x222c01f87e88037 0x1f94004809d06e6)) (q (w 0x14200dc01b016e 0x1c3c037402580c2 0x11a4330850b0582 0xa6004809d08da) (w 0x11b401480250cc1 0x196400d8009013a 0x274004801b88e2 0x11c432c4015802a))))))) (q (q (q (q (w 0x1bac26b8816804b 0xa621b850b00de 0xea40ba82e504b9 0x134426e840d004e) (w 0x1f4242806f0602 0x35404e800d0012 0x9e01483fb002a 0xc043b3830307b9)) (q (w 0x1734209840d0302 0x28e411a82410a66 0x1814076802713e2 0x5406a85210012) (w 0x113a01cc6610067 0xc0c27b838d07ba 0x104c20688930542 0x27c411a82410a66))) (q (q (w 0x2430280ed004e 0xee1b9801501aa 0xe401d87df0d6d 0xcc0914039802a) (w 0xc0c0a74033804e 0x100c44987d90d52 0x90429985cd07ca 0x3b401389f1046a)) (q (w 0x5406a80090c0a 0x8c01c80330cc2 0x24a427f40238caa 0x142c1b9888b0c82) (w 0xa5201cc0230067 0x334001844d050e 0x18dc2678131026a 0x54c2f686010b52)))) (q (q (q (w 0xc42e385cb0b86 0x6dc01184490732 0x9cc010860502d6 0x3d429080ed002a) (w 0x2400680270072 0xb1c1804003813a 0x197a006c50b1252 0x159c15b40038006)) (q (w 0x8c0018403001a 0xe32a801501aa 0x96437481cb05dd 0x54001800d81aa) (w 0xe04e80090036 0x1a4a00ac1a30cbd 0x195a00dc0030292 0xb8200dc01b1216))) (q (q (w 0x16441848a69061a 0x454096812f0746 0x27e43bc80830302 0x39c2e685fb07d6) (w 0x8dc0688017054e 0x89c3c7891f0476 0x6dc30380ed0e42 0x6c07c86570012)) (w 0x1b86fe 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,31435170691785998995726343),(1,1761333),(2,6980034645),(3,4021678473083544305710),(4,434216),(5,17114497145),(6,14429986999),(8,255041944922859834693151719465),(9,405366852517584949),(10,14295769184),(11,3468379745208492286005),(12,118211795853364),(13,7859177723709838778421),(14,1581108),(15,436895897461596201),(18,109959283810345),(20,15503909065),(21,100609676443681),(23,32946032750835767664033833),(25,15503909077),(27,3837359656632179630085),(30,123703179010133),(31,1745097),(32,70126183936238790938525736),(35,1008911875889078336),(36,1008922877649199168),(41,572010484829167648),(42,134151425646644),(43,9195020328),(45,4949452701289053853503239628644425),(47,9195003944),(51,13490004008),(52,1744968),(53,1013432526336352469),(54,217707396374574),(58,7342272572326658105385),(60,13490192436),(68,118211393167400),(69,544992185599828009),(71,4685936913317500461097),(73,8486502191234593062975),(75,1108019661033857076),(77,959370085729984564),(78,983093),(80,14295408692),(81,7859258839083149664308),(84,3210111804183201357847),(85,77078282337941882249027756),(87,38386936939485979962957877),(95,120960977658043),(96,9408839381174766108724),(98,3800452665382795550758),(108,123709823770769),(111,15100813328),(117,100059853537332),(118,30240126902313),(119,17114603733),(120,3800452665382795665449),(123,71939794170722952454520884),(127,633902376145346312359803166742),(129,342309309365207060),(131,255044967753976255424116367383),(132,1035897191648772182),(133,1212512),(134,136902620020800),(137,222855504012178968679329153063),(139,38387416581843048680767532),(140,100616522227752),(143,127558516842548),(144,9150598488138068787264),(146,819750800901324841),(147,9408875422616436244521),(148,70126183859667699789512744),(149,31435871654547254780747817),(155,572013232131637292),(158,8456708182),(160,31133418915280304684310550),(161,4685909891720541708343),(162,1044931881714614312),(163,1044926384022028328),(164,572004436038574133),(165,1044931881580167208),(166,4685851329530209673237),(168,38387195193896963911622700),(173,3837359658831538864188),(174,1153049063056842863),(175,3837170492802037260324),(176,4685941398223551012902),(177,4685909891719534911533),(178,73753035303672658330419349),(179,2576118588751437549338924010537001),(180,9113736524087724113972),(182,468400752277372933),(183,12819341489),(184,1148544911391768617),(187,17115778054885978168976252952725782569),(188,5192928265382676990851507542106150),(190,116556689252436),(192,224306882388046),(195,6174449709),(196,21103462054623753400749202885654708250),(201,15101255782),(202,3099323249501260668934),(206,103366374359080),(209,15101239489),(210,12483698728),(212,127008492937429),(214,2576168107864461350941290377101356),(216,11879456808),(220,3959857172),(225,12282388532),(226,12550823988),(227,38387195238940657974698025),(240,103365100077108),(241,70123748560647611488903220),(242,1098976171250950205),(243,1098976176620339252),(244,7859159749997756579892),(245,135252682399796),(247,117110202761270),(248,53332153114692),(249,16711950551),(257,9445881507353623904449),(259,8523595838),(263,13758963876),(265,77078024051979853190471688),(269,436884902009708561),(287,69825901109295),(292,106115690905654),(301,9445881489759424348305),(303,9076838532340676722728),(312,8523472967),(327,67074571878445),(332,127008492937348),(334,468430990793498671),(337,53332018683957),(338,118211795263540),(354,27808430036345073612931076),(357,631424986976031819071848169606),(359,14295498804),(362,4685968447310448222249),(371,69521130735124712574599190),(380,224306412503116),(382,15034196180),(389,15503564852),(401,123709756710964),(407,9076694401208206639236),(408,26296165957182364370239506),(414,224854490456110),(415,1148544912935420097),(420,15052948532648913477649),(424,31435465893736024822325253),(428,67076383744045),(436,15638011944),(446,53332421566486),(455,215426956307248639224936808452),(456,117112081981492),(457,117110606323764),(459,34088551882774),(461,3837359663229853835334),(468,14899929286),(470,135255165690054),(476,67076383842349),(482,9408911450314413629510),(486,1908776),(492,120960574742580),(496,1148531717184946321),(497,436900845800923153),(506,38083524775852071021019158),(514,9445881507353623920800),(516,140202833797321),(538,16711868468),(540,9003060563795521085588),(543,1044925279678144572),(545,105558754000960),(547,17114652870),(549,69825498636335),(550,3837359656632179826705),(559,436896997912944672),(562,2089209),(571,2040039),(572,34088551882759),(579,16711950376),(580,136903627710516),(583,16710942784),(605,4685887361076544569390),(618,124805576818740),(631,123709756711120),(636,2007092),(657,963886881375584320),(659,3837251565841264443409),(660,4361032538128893993128264437407782),(665,8486502191234593308832),(682,1153061708313116862),(683,29140413947945),(688,67076719624269),(694,213856219611140),(695,216055242866692),(697,218254266122244),(702,224851335888900),(705,12282011700),(711,1318928),(713,15503646772),(716,172883549220833401560516293576421726847017),(720,3318043),(725,15503990999),(729,126449676263495),(730,2287643987311497232388),(739,217707194990636),(740,216060075294796),(741,222105241501740),(742,224854020571180),(743,2361444477154332344336),(747,571992889958408224),(754,38387232132433204245766214),(763,51682885427219),(768,26643054691),(770,571987392802971689),(771,391843407506776071),(772,963886880704495670),(776,549710361891531115279700910121),(777,81917978796085),(779,123709756612801),(780,136904768675892),(796,572013232131637303),(808,37936842579973),(809,572014332582895624),(819,1153061707440578720),(822,38386973864502624180953141),(824,6174498869),(825,490931946432856068),(864,463922444504809545),(865,17114652838),(873,51682885394454),(874,1787976884513071108),(876,11073388584),(878,549493036447866899),(882,9371959417022582866041),(887,123709488177287),(888,69825297129527),(899,17046405180),(901,123709421158521),(904,1842001935952134150),(905,104465886683271),(907,954851638131720256),(910,15101255878),(915,14227873885),(921,8523579452),(923,571992890495352870),(924,16711868599),(930,572010484829143110),(931,9003074084490545111246),(932,4095636601008770613294),(934,34088551882790),(938,17531453724441157293981700),(941,15905841244),(942,1108019661033865268),(944,122602056810528),(947,8523710556),(953,17181909238),(956,30240126844950),(958,123709957939393),(963,17114259508),(964,118211795779636),(965,17114652807),(969,36573806401422976568713257),(970,134155922341997),(977,88517196365909),(989,79171347292193),(995,50583239565331),(1000,8486502191235197370502),(1002,16712007863),(1004,8523726942),(1012,1035937873579024425),(1019,53331481927712),(1020,257517220095776412160860913672),(1023,2040033),(1024,4058752127208035786790),(1026,314466089565883026525785522196),(1030,136354543091924),(1032,8523726910),(1041,2576135918400793430707230954848276),(1046,3837386691973973729321),(1049,4648867771589467684908),(1056,3837386676580274069545),(1057,1148544912935469256),(1060,6174548027),(1070,69823350923296),(1073,468396903785209861),(1077,14966317118),(1085,572010485164662857),(1097,14967038156),(1101,3837386668332997222436),(1108,1153045213558153376),(1128,4685936918815998386249),(1132,53332421566496),(1155,436884902143926289),(1157,572010484829003831),(1180,16711852215),(1203,81919790997589),(1213,53332153114644),(1228,4058752127208774099017),(1234,47832447107091),(1257,999917325514866823),(1266,69825498636350),(1292,38387232159441056772317225),(1302,8523710524),(1305,4058752127208505663561),(1308,572024229798355023),(1330,67076719550524),(1333,319784162389303300),(1335,468400752277233669),(1340,69824827506767),(1352,572024230267854903),(1378,243207025671061508),(1379,382836208453361669)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2613628 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x29e401a87110301 0x13340dd86d30e8a 0x28b42b08239005e 0x14844f283ed0e66) (w 0x8611380090896 0x197200dc01b0ca9 0x184c08540238006 0x6e32a801b0cae)) (q (w 0x652013c14d0371 0xbe0db839708f2 0xdf41d282710cd9 0xcc42b9886303ea) (w 0xfb401385f70b8e 0x181c076860513ca 0x173a018c009036e 0xcc43288a6f006e))) (q (q (w 0x1b41fa80a70daa 0x2407681b70446 0x19c41e98012806f 0x5c1be883307d6) (w 0x3b401b80a9005e 0xbe2009c0310012 0x3343fb845f11b2 0x5fc2d1813f009e)) (q (w 0x1d34073857d0ada 0x4c07e815f134a 0x1a400481b70c0e 0x541bf82730046) (w 0xb841a485ce8027 0x19440268a6f0ca6 0x133c198838f06da 0x171c2e686010dba)))) (q (q (q (w 0x148430281b7004e 0x5600480ed02a2 0x6a00bc6670405 0xf2c08940138026) (w 0x59c0b1816106b2 0x112c2908009011e 0xfb42b081ef004f 0x1a1c00d82730cbe)) (q (w 0x68c29080030026 0x155c0bb402f8036 0x3140c28107099a 0x2451982e70d82) (w 0x7bc32f868704e6 0x1a34001833f0d16 0x4c00d803f005e 0x26642658556806f))) (q (q (w 0x404083849d02ee 0x9240bc80ff0aaa 0xcfc345803707ca 0x9cc00481ef007e) (w 0xbc346855f0d0e 0xc009865f0036 0xdc0708016806f 0x6c017868d0abe)) (q (w 0xe6c40240138026 0x2f43fc818903ae 0x16843bc802d006a 0x1f1c2e58755058a) (w 0xa8c56386050e66 0x1a9c35a814907a2 0x182432f80ed0016 0x27400480030026))))) (q (q (q (q (w 0x1401886ae802f 0x1824005865f002e 0x5e04e80030026 0xf94180815d0fb1) (w 0x185c3be88a9090a 0x27400586e50d3a 0x1c5c00a85670006 0x8c00280af0242)) (q (w 0x106400586e50c12 0x14440098003002e 0x86c3224013813a 0x56004865f044e) (w 0x66c53780011589 0x4ac0ad80110206 0x4c0f682af0282 0x240118227000a))) (q (q (w 0x9b41f088428003 0x1964000858f0cc2 0x54113821b007e 0xc32f80210cca) (w 0x24011801303da 0x4409b86648003 0x4fc072818301de 0x67c293804f04f2)) (q (w 0x411380230012 0x1012008c03f0cb2 0x13bc3a340158aba 0xf1c248866101b2) (w 0x19943998a2d011e 0x37c3228363002a 0xfc27b86590022 0x411380230012)))) (q (q (q (w 0xfb42b080268003 0x8c00981ed0a42 0xb7c10985b28023 0x11341a5804f0516) (w 0x4433280230012 0x19942af825a802b 0x195c00980110366 0x1a427b80150c8a)) (q (w 0x195a008c0010cbe 0x600080110346 0x196a008c70b0139 0x601180050002) (w 0x2404e803f0049 0x4e32d80058002 0x24433987670cc9 0xf444bd81f1030e))) (q (q (w 0x423880230026 0x274002800b0012 0x197c00280108003 0x14a2000c0030002) (w 0x15ba001c23d020a 0x16642cb819b02da 0xacc0de8085015a 0x2864250873703fa)) (q (w 0x11c416a849f020a 0x47c1194005847a 0x79c0e28001079a 0x13e405084d503c2) (w 0x400e80010db2 0x274c04d800e8013 0x241c1f2821d0b1e 0xe4405082070e66)))))) (q (q (q (q (q (w 0x1f42008c00106e6 0x10e44e984b90352 0xf9424e84910b1e 0x20443b389070022) (w 0xfc05084f9040e 0x41b98391054a 0x15a4004865d047a 0x1d2008c5410832)) (q (w 0xea434b8013846a 0x224c06982990a66 0xa94145844d0c96 0x1a4c23887890032) (w 0xdfc00886990886 0x46000803f0012 0x81c1f286110cc1 0x19740198663047a))) (q (q (w 0x4c29940158012 0x1ac34b83a901ae 0x1a5423880330646 0x5434c84430d26) (w 0xfc004837f0022 0x16c3a440118002 0x158425d83c70796 0x27943ec80f10486)) (q (w 0x242c34c844308e2 0x14841bf84f907da 0xb3a009c0010142 0x5632f800101ae) (w 0x7400480110026 0xcf40ad40118002 0x129431b863d0b92 0xfac1f388410476)))) (q (q (q (w 0x41407882af1002 0xcf40c0401388e2 0x12f424885390a6e 0x49428f80ab02f6) (w 0x129c18e83330596 0x1b0c3c581710a0a 0x11d41858843088e 0x4c33086650002)) (q (w 0x4f41cc803f03da 0x56c00385368027 0x129431b85c907a6 0x2104416829d0986) (w 0xabc40083eb07ce 0x4238810501e2 0x28c21d81e8800f 0x124429c8537043a))) (q (q (w 0x30428f80ab097a 0xcdc19982cb078a 0x5c428284a70552 0x11d442184470f16) (w 0x1a6c00386970616 0x7405081ed0026 0x409e8399007e 0x1e008800900d2)) (q (w 0x1c32f80ef0cc9 0x1bc2003c6630022 0x14842eb885d035a 0x1e00386548023) (w 0xf6409383c70e0d 0x164c0008393043a 0x1e0008009000e 0x5140a3816f0e25))))) (q (q (q (q (w 0x421a40138232 0x42a00bc65d000e 0x400b890b0142 0x1c23286648033) (w 0x2d200cc0190037 0x197c1f683e30b1e 0x7bc050801b0ffe 0x6400b8001000e)) (q (w 0x240e3801a8033 0x123c00b803f021a 0x3ac00a80070032 0x1c49c80010032) (w 0x260f18766800f 0x2fc0d24015887e 0x19c107814b0602 0x41e686d90112))) (q (q (w 0x13a43b083b0802f 0x1eec0e281e702ca 0x52c02081b1034a 0x97c39384f900ae) (w 0x5c1e686d902d2 0x4003841905fa 0x3c02f81288033 0x5a412f80190037)) (q (w 0x13e402a82fd002e 0x10641e686d9000e 0x5200bc65d0002 0x56242813d0002) (w 0x38c330846d1135 0x143554015802a 0x1662002c6af0d3a 0xb5411f83b91472)))) (q (q (q (w 0xf4409e88490a42 0x16d200cc007000a 0x8a42f2882314d6 0x1bc43b3887b06a2) (w 0x4243518639047a 0x141e8801f0032 0x1600080070fd2 0x4407b841d0eb5)) (q (w 0x1bc4548828f093a 0x11240038521047a 0x16002813d0002 0x4635780030d55) (w 0x441e8801f0029 0x1954003800b0052 0x4400580048023 0x5c3318655000e))) (q (q (w 0x2453240058cba 0x106400386910092 0x195a004c0010a42 0x160028001003a) (w 0x1952008c01d0d31 0x1c00586651216 0x2200ac663000a 0xe6429184690db2)) (q (w 0x1c00e800b0d36 0xa2c3ca40098002 0x11b41c287670d2e 0x1a6c29184f90012) (w 0x1a4402383670016 0x1c1cc801d0832 0x4400a80050002 0x196a002c001002a))))))) (q (q (q (q (q (w 0x1e8c03c4009800e 0x1974332800107da 0x14004848908ca 0x242c08640118002) (w 0x2423286650286 0x120c30c865d0022 0x1a3200ac001000a 0x54345868311a2)) (q (w 0x186432e84650012 0x14241801108ee 0x40f340058002 0x4600084f88013) (w 0x71200ac0010385 0x43ae40178002 0x7e00087868033 0x5a2010c0010b05))) (q (q (w 0x42c940238002 0x9e00086d8804b 0xaa00ec0010039 0x402a40298002) (w 0xb6000819c8057 0x7aa017c001012d 0x1bbc00d40018002 0x9c008802b06d2)) (q (w 0x8c1d681648063 0x15c02080070062 0x9c008802b0036 0x2432f8487101a) (w 0x15c0a581a5002e 0x1c008802b0036 0xf340138449000a 0x16002865e8013)))) (q (q (q (w 0x195c001c0030cc9 0x7cc2048663003a 0x1e4c06b8092802f 0x1a3c38e84030552) (w 0x74224800b0006 0x7cc00b80070cc6 0x1c3ff880c8007 0x2400280030017)) (q (w 0xc0c980048007 0x24003870a8013 0x16ac35d4009800a 0x14001800b03e6) (w 0x1ab2001c6550012 0xf34009400582fa 0x84015800e8013 0x2400180270022))) (q (q (w 0x26001802d004e 0x54010832f0751 0x8d443580030a1e 0x143c0088001005e) (w 0x198c1cc813d0006 0x1afa000c0030e72 0xc01286bd0116 0x2e00380050012)) (q (w 0x45a007c0010cb9 0x9ec39981970336 0x140f2827f145a 0x2400a80070022) (w 0x198a002c0030052 0xa4029865f007a 0x7c00540138006 0x3c00180050026))))) (q (q (w 0x120c3ea8002800b 0x11b42914005800a 0xe6400e86970d32 0x240018025000e) (w 0x3432b4009800a 0x1400180090cba 0x1400086928013 0x444b380188003)) (w 0x12400180090a06 0x1400386910002 0x2428187730ac6 0x1d0006))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h75 h76 h78 h79 h92 h108 h114 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613628 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1389 u92 92),Z2414,Z3663⟩,⟨(R u1 Z414 1),(R Z1653 u92 92),Z2683,Z4050⟩,⟨Z943,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3028 121),Z943⟩,⟨(R u21 Z1133 21),Z2126,Z3351,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z65 65),(R u62 Z1504 62),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3765⟩,⟨(R u76 Z501 76),(R u114 Z1755 114),Z2824,Z4105⟩,⟨Z981,(R u37 Z1960 37),(R u62 (R u57 Z3106 57) 62),Z981⟩,⟨(R Z1206 u56 56),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3447,(R Z1206 u56 56)⟩⟩,⟨⟨(R u65 Z130 65),Z1566,(R u114 Z2590 114),Z3866⟩,⟨(R (R Z669 u69 69) u78 78),Z1799,(R u120 Z2911 120),(R (R Z669 u69 69) u78 78)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2011,Z3211,(R (R Z1015 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),(R u101 Z2311 101),Z3506,(R Z1256 u17 17)⟩⟩,⟨⟨(R u76 Z182 76),(R u79 Z1589 79),Z2643,(R (R Z3954 u14 14) u78 78)⟩,⟨(R u76 Z822 76),(R (R Z1844 u44 44) u164 164),(R u121 Z2938 121),(R u76 Z822 76)⟩,⟨(R u21 Z1080 21),(R u120 Z2054 120),Z3300,(R u21 Z1080 21)⟩,⟨(R Z1335 u92 92),(R (R Z2380 u78 78) u126 126),Z3610,(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R Z1393 u75 75),(R u79 Z2418 79),Z3689⟩,⟨(R u65 Z441 65),(R Z1658 u92 92),(R u114 Z2687 114),Z4056⟩,⟨Z954,(R u37 Z1908 37),(R u121 Z3038 121),Z954⟩,⟨(R Z1154 u151 151),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3372,(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z70 65),(R u62 Z1515 62),(R Z2482 u108 108),Z3774⟩,⟨Z532,Z1765,(R u120 Z2838 120),Z4115⟩,⟨(R Z988 u81 81),(R u37 Z1971 37),(R u57 Z3118 57),(R Z988 u81 81)⟩,⟨Z1219,(R (R Z2218 u75 75) u108 108),Z3473,Z1219⟩⟩,⟨⟨Z151,(R Z1576 u15 15),Z2594,Z3902⟩,⟨Z777,Z1811,(R u57 Z2926 57),Z777⟩,⟨(R Z1040 u92 92),Z2024,(R (R (R Z3233 u59 59) u64 64) u191 191),(R Z1040 u92 92)⟩,⟨(R u121 Z1274 121),Z2330,Z3522,(R u121 Z1274 121)⟩⟩,⟨⟨Z190,(R u79 Z1596 79),Z2647,Z4018⟩,⟨Z900,(R Z1865 u108 108),(R u121 Z2942 121),Z900⟩,⟨(R u21 Z1084 21),(R u57 Z2070 57),(R Z3313 u126 126),(R u21 Z1084 21)⟩,⟨Z1339,Z2385,Z3632,Z1339⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u21 Z1462 21),Z2425,Z3703⟩,⟨Z479,Z1727,Z2753,Z4068⟩,⟨(R Z959 u17 17),(R u101 Z1932 101),Z3052,(R Z959 u17 17)⟩,⟨(R u85 Z1167 85),(R Z2166 u108 108),Z3417,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1537,(R Z2486 u108 108),Z3813⟩,⟨(R (R u76 (R Z612 u75 75) 76) u92 92),Z1774,Z2849,Z4124⟩,⟨Z993,(R Z1983 u167 167),(R (R Z3155 u117 117) u126 126),Z993⟩,⟨(R u120 Z1227 120),(R Z2222 u75 75),Z3491,(R u120 Z1227 120)⟩⟩,⟨⟨(R Z163 u12 12),Z1580,Z2610,(R (R Z3943 u14 14) u78 78)⟩,⟨(R (R (R Z800 u12 12) u14 14) u15 15),Z1818,(R u121 Z2930 121),(R (R (R Z800 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1050 21),Z2042,Z3259,(R u21 Z1050 21)⟩,⟨Z1293,(R u62 Z2341 62),Z3550,Z1293⟩⟩,⟨⟨(R u79 Z344 79),Z1601,Z2667,Z4027⟩,⟨(R u114 Z924 114),(R Z1870 u108 108),(R u121 (R u114 Z2974 114) 121),(R u114 Z924 114)⟩,⟨(R u85 Z1106 85),(R Z2086 u33 33),Z3320,(R u85 Z1106 85)⟩,⟨Z1353,Z2394,Z3641,Z1353⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u85 Z1490 85),Z2435,Z3754⟩,⟨(R u76 Z489 76),Z1751,(R u120 Z2795 120),Z4076⟩,⟨Z970,(R u101 Z1937 101),(R (R Z3102 u92 92) u108 108),Z970⟩,⟨Z1188,Z2170,Z3425,Z1188⟩⟩,⟨⟨(R u65 Z117 65),Z1557,(R u114 Z2583 114),Z3823⟩,⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R Z1788 u33 33),(R u120 Z2906 120),Z4140⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1996 101),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190),(R (R Z1010 u28 28) u148 148)⟩,⟨(R u57 Z1242 57),(R u37 Z2287 37),Z3500,(R u57 Z1242 57)⟩⟩,⟨⟨(R u76 Z176 76),(R u79 Z1585 79),(R (R Z2618 u59 59) u179 179),(R (R Z3949 u14 14) u78 78)⟩,⟨(R u79 Z812 79),Z1831,(R u121 Z2934 121),(R u79 Z812 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2048,Z3263,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2356,Z3601,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R Z377 u136 136),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u114 Z2676 114),Z4038⟩,⟨(R Z930 u81 81),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u121 (R u114 Z2981 114) 121),(R Z930 u81 81)⟩,⟨Z1128,(R u121 Z2102 121),Z3325,Z1128⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),Z2409,Z3647,(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1390 u75 75) u92 92),(R u79 Z2415 79),Z3665⟩,⟨(R u1 Z415 1),(R Z1654 u92 92),(R u120 (R u114 Z2684 114) 120),Z4053⟩,⟨Z944,Z1905,(R u121 Z3029 121),Z944⟩,⟨(R u21 Z1140 21),Z2135,Z3352,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z66 65),(R u62 Z1507 62),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3767⟩,⟨Z505,(R u114 Z1757 114),(R (R Z2829 u53 53) u56 56),Z4107⟩,⟨Z982,(R u37 Z1961 37),(R u62 (R u57 Z3111 57) 62),Z982⟩,⟨Z1213,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3469,Z1213⟩⟩,⟨⟨Z141,Z1571,(R u114 Z2591 114),Z3868⟩,⟨(R u79 Z760 79),Z1800,(R u57 Z2923 57),(R u79 Z760 79)⟩,⟨Z1021,Z2016,Z3227,Z1021⟩,⟨(R u121 Z1265 121),(R u101 Z2322 101),Z3517,(R u121 Z1265 121)⟩⟩,⟨⟨(R u76 Z184 76),(R u79 Z1591 79),Z2644,(R (R Z3958 u14 14) u78 78)⟩,⟨Z883,Z1845,(R u121 Z2939 121),Z883⟩,⟨(R u21 Z1081 21),(R u120 Z2057 120),(R u120 Z3307 120),(R u21 Z1081 21)⟩,⟨(R Z1336 u92 92),(R (R Z2381 u78 78) u126 126),Z3611,(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1449 21),Z2420,Z3690⟩,⟨(R Z455 u75 75),Z1712,(R u114 Z2688 114),Z4058⟩,⟨Z955,(R u37 Z1910 37),(R u121 Z3039 121),Z955⟩,⟨(R u85 Z1156 85),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3375,(R u85 Z1156 85)⟩⟩,⟨⟨Z88,(R u62 Z1518 62),(R Z2483 u108 108),Z3800⟩,⟨(R (R Z533 u12 12) u15 15),Z1770,(R u120 Z2839 120),Z4117⟩,⟨Z989,(R u37 Z1972 37),(R u121 Z3143 121),Z989⟩,⟨(R u120 Z1221 120),(R (R Z2219 u75 75) u108 108),Z3475,(R u120 Z1221 120)⟩⟩,⟨⟨Z154,(R Z1577 u15 15),Z2600,Z3903⟩,⟨Z797,(R Z1813 u97 97),(R u57 Z2927 57),Z797⟩,⟨(R Z1041 u92 92),Z2029,(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z1041 u92 92)⟩,⟨(R u121 Z1277 121),(R u62 Z2332 62),Z3524,(R u121 Z1277 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z1597,Z2655,Z4019⟩,⟨(R (R Z906 u17 17) u50 50),(R Z1866 u108 108),(R u121 Z2943 121),(R (R Z906 u17 17) u50 50)⟩,⟨(R u21 Z1085 21),(R u57 Z2074 57),Z3317,(R u21 Z1085 21)⟩,⟨(R Z1340 u92 92),Z2387,Z3633,(R Z1340 u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u85 Z1475 85),(R u79 Z2426 79),Z3742⟩,⟨(R (R Z480 u12 12) u14 14),(R (R Z1735 u33 33) u50 50),(R (R (R Z2776 u50 50) u53 53) u56 56),Z4069⟩,⟨(R Z962 u17 17),(R u101 Z1933 101),(R Z3099 u108 108),(R Z962 u17 17)⟩,⟨(R u85 Z1171 85),(R Z2167 u108 108),Z3418,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1550 u78 78) u126 126),(R Z2487 u108 108),Z3816⟩,⟨(R (R u76 (R Z613 u75 75) 76) u108 108),Z1775,Z2850,Z4126⟩,⟨Z995,(R u101 Z1985 101),(R u62 Z3168 62),Z995⟩,⟨(R u120 Z1228 120),Z2276,Z3493,(R u120 Z1228 120)⟩⟩,⟨⟨(R Z165 u12 12),(R u79 Z1582 79),Z2613,(R (R Z3944 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1819,(R u121 Z2931 121),(R u79 (R u76 Z808 76) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u120 Z2043 120),Z3260,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨Z1294,(R u62 Z2343 62),Z3559,Z1294⟩⟩,⟨⟨(R Z349 u69 69),Z1606,(R (R Z2670 u50 50) u56 56),Z4033⟩,⟨(R u114 Z927 114),(R u37 Z1873 37),(R u121 Z2975 121),(R u114 Z927 114)⟩,⟨(R u85 Z1107 85),(R u121 Z2093 121),Z3321,(R u85 Z1107 85)⟩,⟨Z1355,Z2399,Z3642,Z1355⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u85 Z1493 85),Z2437,Z3755⟩,⟨Z495,(R u114 Z1752 114),(R u114 Z2798 114),Z4078⟩,⟨Z971,(R u101 Z1938 101),(R (R Z3103 u92 92) u108 108),Z971⟩,⟨Z1193,Z2183,Z3427,Z1193⟩⟩,⟨⟨(R u65 Z118 65),Z1558,(R u114 Z2586 114),Z3824⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1791 u33 33),(R u120 Z2907 120),Z4151⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1997 101),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190),(R (R Z1011 u28 28) u148 148)⟩,⟨(R u57 Z1245 57),(R u37 Z2290 37),Z3501,(R u57 Z1245 57)⟩⟩,⟨⟨(R u76 Z178 76),Z1586,(R (R Z2619 u59 59) u179 179),(R (R Z3950 u14 14) u78 78)⟩,⟨(R u79 Z813 79),(R (R Z1839 u44 44) u164 164),(R u121 Z2935 121),(R u79 Z813 79)⟩,⟨Z1076,(R u120 Z2049 120),(R u120 Z3295 120),Z1076⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2366,Z3606,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z405,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u114 Z2677 114),Z4041⟩,⟨Z936,(R u101 Z1889 101),(R u121 Z2982 121),Z936⟩,⟨Z1129,(R u121 Z2106 121),Z3326,Z1129⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),Z2411,Z3649,(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1391 u75 75) u92 92),Z2416,Z3668⟩,⟨(R u1 Z420 1),(R Z1655 u92 92),(R u120 (R u114 Z2685 114) 120),Z4054⟩,⟨Z945,(R u37 Z1906 37),(R u121 Z3036 121),Z945⟩,⟨(R u21 Z1142 21),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3357,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1511,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3769⟩,⟨(R Z510 u78 78),(R u114 Z1758 114),(R (R Z2830 u53 53) u56 56),Z4113⟩,⟨(R Z983 u81 81),(R u37 Z1969 37),(R u62 (R u57 Z3112 57) 62),(R Z983 u81 81)⟩,⟨(R u120 Z1215 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3470,(R u120 Z1215 120)⟩⟩,⟨⟨Z147,(R Z1574 u15 15),(R u114 Z2592 114),(R (R Z3896 u14 14) u78 78)⟩,⟨(R u79 (R Z772 u75 75) 79),Z1801,(R u57 Z2924 57),(R u79 (R Z772 u75 75) 79)⟩,⟨(R Z1037 u92 92),Z2020,Z3231,(R Z1037 u92 92)⟩,⟨(R u121 Z1268 121),Z2325,Z3519,(R u121 Z1268 121)⟩⟩,⟨⟨(R u76 Z185 76),Z1592,Z2645,(R (R Z3960 u14 14) u78 78)⟩,⟨Z894,Z1848,(R u121 Z2940 121),Z894⟩,⟨(R u21 Z1082 21),Z2064,(R u120 Z3308 120),(R u21 Z1082 21)⟩,⟨(R Z1337 u92 92),Z2382,Z3612,(R Z1337 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1452 21),(R u79 Z2421 79),Z3694⟩,⟨Z459,Z1723,(R u114 Z2689 114),Z4064⟩,⟨Z956,(R u37 Z1911 37),(R u121 Z3040 121),Z956⟩,⟨(R u85 Z1157 85),(R Z2164 u108 108),Z3412,(R u85 Z1157 85)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1521 u14 14),(R Z2484 u108 108),Z3810⟩,⟨(R (R Z534 u12 12) u15 15),Z1771,(R u120 Z2840 120),Z4121⟩,⟨Z990,(R u37 Z1973 37),(R u121 Z3144 121),Z990⟩,⟨(R u120 Z1223 120),(R (R Z2220 u75 75) u108 108),Z3488,(R u120 Z1223 120)⟩⟩,⟨⟨Z157,(R Z1578 u15 15),Z2606,Z3911⟩,⟨(R (R (R Z798 u12 12) u14 14) u15 15),(R Z1814 u97 97),(R u57 Z2928 57),(R (R (R Z798 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1044 21),(R Z2034 u56 56),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩,⟨(R u121 Z1280 121),(R u62 Z2335 62),Z3525,(R u121 Z1280 121)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1598 79),Z2656,Z4022⟩,⟨(R (R Z908 u17 17) u50 50),(R Z1868 u108 108),(R u121 Z2944 121),(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1103 85),(R u57 Z2076 57),Z3318,(R u85 Z1103 85)⟩,⟨Z1341,Z2388,Z3635,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u85 Z1487 85),(R u79 Z2427 79),Z3752⟩,⟨(R (R Z481 u12 12) u14 14),(R (R Z1737 u33 33) u50 50),(R u120 (R u114 Z2791 114) 120),Z4070⟩,⟨Z967,(R u101 Z1934 101),(R Z3100 u92 92),Z967⟩,⟨Z1182,Z2168,Z3420,Z1182⟩⟩,⟨⟨(R u1 Z103 1),Z1553,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3817⟩,⟨(R (R (R u76 (R Z614 u75 75) 76) u92 92) u108 108),Z1782,(R Z2858 u117 117),Z4132⟩,⟨Z996,(R u101 Z1986 101),(R u62 Z3178 62),Z996⟩,⟨Z1235,(R u37 Z2278 37),Z3495,Z1235⟩⟩,⟨⟨(R u76 Z172 76),Z1583,(R (R Z2615 u59 59) u179 179),(R (R Z3945 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z809 76) 79),Z1821,(R u121 Z2932 121),(R u79 (R u76 Z809 76) 79)⟩,⟨(R u85 Z1060 85),(R u120 Z2045 120),Z3261,(R u85 Z1060 85)⟩,⟨Z1296,(R u62 Z2346 62),Z3598,Z1296⟩⟩,⟨⟨Z373,Z1609,(R u120 (R u114 Z2674 114) 120),Z4034⟩,⟨(R u114 Z928 114),(R u37 Z1875 37),(R u121 Z2976 121),(R u114 Z928 114)⟩,⟨(R u85 Z1109 85),(R u121 Z2096 121),Z3322,(R u85 Z1109 85)⟩,⟨Z1358,(R Z2406 u15 15),Z3644,Z1358⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1500,Z2439,Z3756⟩,⟨(R u76 Z499 76),Z1753,Z2806,Z4103⟩,⟨Z972,Z1958,(R (R Z3104 u92 92) u108 108),Z972⟩,⟨Z1194,Z2188,Z3428,Z1194⟩⟩,⟨⟨(R u65 Z126 65),Z1560,(R u114 Z2588 114),Z3825⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),Z1796,(R u120 Z2908 120),Z4153⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z2000 101),(R (R u62 (R Z3183 u58 58) 62) u190 190),(R (R Z1013 u28 28) u148 148)⟩,⟨(R u57 Z1248 57),(R Z2299 u173 173),Z3503,(R u57 Z1248 57)⟩⟩,⟨⟨Z180,(R u79 Z1587 79),Z2641,(R (R Z3951 u14 14) u78 78)⟩,⟨(R u76 Z820 76),(R (R Z1842 u44 44) u164 164),(R u121 Z2936 121),(R u76 Z820 76)⟩,⟨(R u21 Z1077 21),Z2050,(R u120 Z3298 120),(R u21 Z1077 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2378 u78 78) u126 126),Z3608,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z406,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2679 120),Z4043⟩,⟨Z941,(R u101 Z1891 101),(R u121 Z3026 121),Z941⟩,⟨(R u21 Z1130 21),(R u121 Z2109 121),Z3327,(R u21 Z1130 21)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R u79 Z2412 79),Z3651,(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1392 u75 75) u92 92),(R u79 Z2417 79),Z3670⟩,⟨(R u65 Z437 65),(R Z1657 u92 92),(R u120 (R u114 Z2686 114) 120),Z4055⟩,⟨Z946,(R u37 Z1907 37),(R u121 Z3037 121),Z946⟩,⟨(R u21 Z1144 21),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3359,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z69 65),(R u62 Z1513 62),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3773⟩,⟨Z528,(R Z1760 u97 97),(R u120 Z2837 120),Z4114⟩,⟨(R Z985 u81 81),(R u37 Z1970 37),(R u57 Z3117 57),(R Z985 u81 81)⟩,⟨(R u120 Z1217 120),(R Z2217 u108 108),Z3471,(R u120 Z1217 120)⟩⟩,⟨⟨Z148,Z1575,(R u114 Z2593 114),Z3901⟩,⟨(R u79 (R Z775 u75 75) 79),Z1808,(R u57 Z2925 57),(R u79 (R Z775 u75 75) 79)⟩,⟨(R Z1039 u92 92),Z2022,(R (R (R Z3232 u59 59) u64 64) u191 191),(R Z1039 u92 92)⟩,⟨(R u121 Z1271 121),Z2329,Z3521,(R u121 Z1271 121)⟩⟩,⟨⟨(R u76 Z187 76),(R u79 Z1595 79),Z2646,Z4017⟩,⟨Z897,Z1851,(R u121 Z2941 121),Z897⟩,⟨(R u21 Z1083 21),(R u57 Z2067 57),(R u120 Z3310 120),(R u21 Z1083 21)⟩,⟨(R Z1338 u92 92),Z2383,Z3613,(R Z1338 u92 92)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u21 Z1458 21),(R u79 Z2424 79),Z3701⟩,⟨Z469,Z1725,(R u120 Z2692 120),Z4067⟩,⟨(R Z957 u17 17),(R u37 Z1913 37),(R u121 Z3041 121),(R Z957 u17 17)⟩,⟨(R u85 Z1166 85),(R Z2165 u108 108),Z3415,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z91 1),Z1527,Z2485,Z3811⟩,⟨(R u76 Z602 76),Z1773,(R u120 Z2841 120),Z4123⟩,⟨Z992,(R u37 Z1974 37),(R u121 Z3150 121),Z992⟩,⟨(R u120 Z1226 120),(R (R Z2221 u75 75) u108 108),Z3489,(R u120 Z1226 120)⟩⟩,⟨⟨Z160,(R Z1579 u15 15),Z2607,Z3917⟩,⟨(R (R (R Z799 u12 12) u14 14) u15 15),(R Z1817 u97 97),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R (R (R Z799 u12 12) u14 14) u15 15)⟩,⟨(R u21 Z1046 21),(R Z2035 u56 56),Z3258,(R u21 Z1046 21)⟩,⟨Z1288,Z2340,Z3545,Z1288⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1599 79),Z2657,Z4025⟩,⟨(R u114 Z922 114),(R Z1869 u108 108),(R u121 Z2945 121),(R u114 Z922 114)⟩,⟨(R u85 Z1104 85),(R u57 Z2080 57),Z3319,(R u85 Z1104 85)⟩,⟨Z1352,Z2390,Z3639,Z1352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u85 Z1488 85),(R u79 Z2428 79),Z3753⟩,⟨(R u76 Z488 76),(R u114 Z1750 114),(R u120 (R u114 Z2792 114) 120),Z4072⟩,⟨Z969,(R u101 Z1936 101),(R (R Z3101 u92 92) u108 108),Z969⟩,⟨Z1187,(R Z2169 u108 108),Z3424,Z1187⟩⟩,⟨⟨(R u1 Z104 1),Z1554,(R u121 (R u114 Z2516 114) 121),Z3820⟩,⟨(R (R (R u76 (R Z615 u75 75) 76) u92 92) u108 108),Z1785,(R u120 Z2901 120),Z4134⟩,⟨Z1001,(R u101 Z1995 101),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z1001⟩,⟨(R u57 Z1239 57),(R u37 Z2284 37),Z3496,(R u57 Z1239 57)⟩⟩,⟨⟨(R u76 Z175 76),Z1584,(R (R Z2616 u59 59) u179 179),(R (R Z3946 u14 14) u78 78)⟩,⟨(R u79 (R u76 Z810 76) 79),Z1822,(R u121 Z2933 121),(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1066 85),Z2046,Z3262,(R u85 Z1066 85)⟩,⟨Z1305,(R Z2351 u14 14),Z3599,Z1305⟩⟩,⟨⟨(R Z376 u136 136),Z1620,(R u114 Z2675 114),Z4035⟩,⟨(R u114 Z929 114),(R u37 Z1879 37),(R u121 (R u114 Z2980 114) 121),(R u114 Z929 114)⟩,⟨(R u85 Z1111 85),(R u121 Z2100 121),Z3323,(R u85 Z1111 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2408 u15 15),Z3645,(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1501,Z2444,Z3757⟩,⟨(R u76 Z500 76),(R u114 Z1754 114),Z2823,Z4104⟩,⟨Z980,(R u37 Z1959 37),Z3105,Z980⟩,⟨Z1199,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3430,Z1199⟩⟩,⟨⟨(R u65 Z127 65),Z1562,(R u114 Z2589 114),Z3854⟩,⟨(R u79 Z660 79),Z1797,(R u120 Z2910 120),Z4166⟩,⟨(R (R Z1014 u28 28) u148 148),Z2009,(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190),(R (R Z1014 u28 28) u148 148)⟩,⟨(R u57 Z1251 57),(R u101 Z2304 101),Z3505,(R u57 Z1251 57)⟩⟩,⟨⟨(R u76 Z181 76),Z1588,Z2642,(R (R Z3952 u14 14) u78 78)⟩,⟨(R u76 Z821 76),(R (R Z1843 u44 44) u164 164),(R u121 Z2937 121),(R u76 Z821 76)⟩,⟨(R u21 Z1078 21),(R u120 Z2051 120),(R u120 Z3299 120),(R u21 Z1078 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2379 u78 78) u126 126),Z3609,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1632 u28 28) u64 64) u160 160),(R u120 Z2680 120),Z4049⟩,⟨Z942,(R u101 Z1895 101),(R u121 Z3027 121),Z942⟩,⟨(R u21 Z1131 21),Z2117,Z3328,(R u21 Z1131 21)⟩,⟨(R (R Z1388 u75 75) u92 92),Z2413,Z3661,(R (R Z1388 u75 75) u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
