import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s2613087 : Store4 := (node (node (node (node (node (lf 286725) (lf 1499191) (lf 1108016365720846534) (lf 116560447045686)) (node (lf 3422740499) (lf 1597507) (lf 67076786634802) (lf 138554572243056)) (node (lf 14698373275) (lf 14027448463) (lf 69826371108926) (lf 14698373275)) (node (lf 1925293) (lf 14967087323) (lf 100065222246416) (lf 1925293))) (node (node (lf 11074183301) (lf 16845873339) (lf 893035) (lf 15436636262)) (node (lf 10182981044251920580612) (lf 1630279) (lf 16980582645) (lf 10182981044251920580612)) (node (lf 319523) (lf 132505178595473) (lf 3178773) (lf 319523)) (node (lf 4228243495) (lf 139103053766869) (lf 126454038577176) (lf 4228243495))) (node (node (lf 1122313) (lf 2072765) (lf 132507057627309) (lf 136353669906516)) (node (lf 1237015) (lf 1794253) (lf 2039929) (lf 1237015)) (node (lf 1368103) (lf 1744981) (lf 3178813) (lf 1368103)) (node (lf 16174686383) (lf 69825364451415) (lf 16643981347) (lf 16174686383))) (node (node (lf 11611021453) (lf 17114325167) (lf 140203773452463) (lf 138553498501216)) (node (lf 17593863946248) (lf 15906513101) (lf 17114816699) (lf 17593863946248)) (node (lf 1035923583082487942) (lf 51682885648454) (lf 3211615) (lf 1035923583082487942)) (node (lf 12148170899) (lf 53332488618016) (lf 139649252048936) (lf 12148170899)))) (node (node (node (lf 9518817198302440767492) (lf 30239925518358) (lf 1108016365720617126) (lf 12214689846)) (node (lf 14161191059) (lf 811075) (lf 2007251) (lf 139654889193596)) (node (lf 120956615032972) (lf 16040845519) (lf 1148555360443547838) (lf 120956615032972)) (node (lf 11879686309) (lf 1810525) (lf 136349106503696) (lf 11879686309))) (node (node (lf 1105927) (lf 68723570860085) (lf 1941739) (lf 16643981379)) (node (lf 12147925139) (lf 127007486173319) (lf 2072821) (lf 12147925139)) (node (lf 29140078370853) (lf 132506252353681) (lf 3293473) (lf 29140078370853)) (node (lf 12819243183) (lf 15101305045) (lf 138548666662936) (lf 12819243183))) (node (node (lf 1677860873) (lf 1564735) (lf 9298240007368015970476) (lf 15435874390)) (node (lf 47832446984211) (lf 1925327) (lf 136905708437720) (lf 47832446984211)) (node (lf 88859811084653856798556166) (lf 46734747664404) (lf 3211583) (lf 88859811084653856798556166)) (node (lf 11879686289) (lf 140202833862875) (lf 100066832859176) (lf 11879686289))) (node (node (lf 918828891648401540) (lf 17114325179) (lf 9372026984762365821102) (lf 131956831289446)) (node (lf 84122707067016) (lf 15906611405) (lf 68727664771132) (lf 84122707067016)) (node (lf 97318121824421) (lf 136904298930389) (lf 3309923) (lf 97318121824421)) (node (lf 1482805) (lf 123709958062288) (lf 116560312827956) (lf 1482805)))) (node (node (node (lf 1597587) (lf 855784546461073558) (lf 7584145449) (lf 139650191573046)) (node (lf 1220629) (lf 1859779) (lf 2023635) (lf 1220629)) (node (lf 104463940632718) (lf 6510223439) (lf 3162371) (lf 104463940632718)) (node (lf 12684992677) (lf 53332555767885) (lf 92369177608216) (lf 12684992677))) (node (node (lf 10134560903) (lf 1548475) (lf 1941613) (lf 17046683715)) (node (lf 12147957909) (lf 4765294601) (lf 2007221) (lf 12147957909)) (node (lf 11611218085) (lf 1728595) (lf 3309863) (lf 11611218085)) (node (lf 16040452263) (lf 14832804045) (lf 12214255651) (lf 16040452263))) (node (node (lf 92919001325703) (lf 1432213954964701230) (lf 110620845065368920025317422) (lf 16643981398)) (node (lf 10268893319) (lf 5436448837) (lf 8523849851) (lf 10268893319)) (node (lf 100616656707719) (lf 121510599237829) (lf 3195211) (lf 100616656707719)) (node (lf 16174686353) (lf 17114603743) (lf 11274993704) (lf 16174686353))) (node (node (lf 13892722831) (lf 17114325167) (lf 1085498367919390896) (lf 16108052592)) (node (lf 118757524668552) (lf 7449731143) (lf 1139548161054572732) (lf 118757524668552)) (node (lf 92919873962120) (lf 136354476007636) (lf 3285391) (lf 92919873962120)) (node (lf 29140413874196) (lf 15906414757) (lf 12080472116) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 1107989974220062870) (lf 991345) (lf 1597526)) (node (lf 29138736029701) (lf 14295867589) (lf 2056371) (lf 29138736029701)) (node (lf 122058542596238) (lf 6510223377) (lf 3252619) (lf 122058542596238)) (node (lf 15906349229) (lf 12839366271999406669900) (lf 13087473688) (lf 15906349229))) (node (node (lf 13355835527) (lf 1548469) (lf 16980517101) (lf 126458065109076)) (node (lf 12147925125) (lf 43985163288584) (lf 16712130743) (lf 12147925125)) (node (lf 12148121765) (lf 6107619411) (lf 3244331) (lf 12148121765)) (node (lf 8781505959783715618958) (lf 53332690034775) (lf 15033172003) (lf 8781505959783715618958))) (node (node (lf 92919001391241) (lf 12819292335) (lf 140203907735759) (lf 15033262176)) (node (lf 12282159239) (lf 7315497029) (lf 17114833147) (lf 12282159239)) (node (lf 127005875364007) (lf 9003002018649834406036) (lf 3342667) (lf 127005875364007)) (node (lf 3557187603) (lf 1843297) (lf 15771959336) (lf 3557187603))) (node (node (lf 792713258540826760) (lf 1556668) (lf 1007699) (lf 16913358972)) (node (lf 1532059) (lf 4058707078566841466894) (lf 2089087) (lf 1532059)) (node (lf 385059) (lf 6376104027) (lf 3219847) (lf 385059)) (node (lf 1098981675319574676) (lf 134155586797732) (lf 138550545711156) (lf 1098981675319574676))))) (node (node (node (node (lf 155655) (lf 34638307680279) (lf 1108016365720846502) (lf 12214517814)) (node (lf 3025491222364862709779) (lf 565315) (lf 2023669) (lf 139654083887216)) (node (lf 12684845205) (lf 14966972615) (lf 140204578824383) (lf 12684845205)) (node (lf 1532079) (lf 14832853147) (lf 9664225296) (lf 1532079))) (node (node (lf 13221666949) (lf 16845889723) (lf 909419) (lf 1925187)) (node (lf 10268876947) (lf 5839118407) (lf 2040053) (lf 10268876947)) (node (lf 417827) (lf 132506252353741) (lf 3227925) (lf 417827)) (node (lf 7449468967) (lf 14832853205) (lf 15771828248) (lf 7449468967))) (node (node (lf 1677795335) (lf 12685058221) (lf 16980484301) (lf 138552693194836)) (node (lf 47830433718291) (lf 1925325) (lf 136905708437720) (lf 47830433718291)) (node (lf 30239724216359) (lf 51132995624981) (lf 3244349) (lf 30239724216359)) (node (lf 11879686313) (lf 69825364418639) (lf 16912449571) (lf 11879686313))) (node (node (lf 13758505101) (lf 2089151) (lf 131407143362735) (lf 139653010145376)) (node (lf 17593863929864) (lf 14832738501) (lf 2072701) (lf 17593863929864)) (node (lf 1035927981531652230) (lf 51682885648406) (lf 3318163) (lf 1035927981531652230)) (node (lf 12550856883) (lf 1013431976714764496) (lf 100067638165556) (lf 12550856883)))) (node (node (node (lf 1106053) (lf 34088551759894) (lf 9076870067985174806694) (lf 131953610063926)) (node (lf 10403111059) (lf 1614019) (lf 2007219) (lf 10403111059)) (node (lf 120958896783508) (lf 14966972559) (lf 1148555359906676926) (lf 120958896783508)) (node (lf 12685025453) (lf 53332555817045) (lf 138548129792016) (lf 12685025453))) (node (node (lf 4764917767) (lf 68723570810925) (lf 1958123) (lf 16644595832)) (node (lf 14295408787) (lf 113263053914246) (lf 16980549845) (lf 14295408787)) (node (lf 29139809902597) (lf 1080987069898670284) (lf 3178789) (lf 29139809902597)) (node (lf 16040468655) (lf 15101305037) (lf 139648178307096) (lf 16040468655))) (node (node (lf 2751668233) (lf 69823216705591) (lf 1957999) (lf 876630)) (node (lf 47832446984199) (lf 1794243) (lf 16712122584) (lf 47832446984199)) (node (lf 100617059377319) (lf 50583239688212) (lf 3277119) (lf 100617059377319)) (node (lf 16174686381) (lf 15101321435) (lf 11274838056) (lf 16174686381))) (node (node (lf 9731956871) (lf 12819292335) (lf 1974385) (lf 136354877866086)) (node (lf 972861642219094152) (lf 15906480269) (lf 68726725247036) (lf 972861642219094152)) (node (lf 92919941079177) (lf 123709622493337) (lf 3342691) (lf 92919941079177)) (node (lf 33538661834773) (lf 123709823844560) (lf 12080300084) (lf 33538661834773)))) (node (node (node (lf 106662426886276) (lf 1107989974220161190) (lf 991335) (lf 14227767363)) (node (lf 29138736029715) (lf 1613893) (lf 2023603) (lf 29138736029715)) (node (lf 122056126677134) (lf 7583965263) (lf 3187075) (lf 122056126677134)) (node (lf 11611185293) (lf 68725987057749) (lf 98966247473176) (lf 11611185293))) (node (node (lf 11208302727) (lf 16980091067) (lf 68727060930637) (lf 17047249022)) (node (lf 14295441557) (lf 5436399625) (lf 16443416757) (lf 14295441557)) (node (lf 99517145063557) (lf 5839167571) (lf 3326247) (lf 99517145063557)) (node (lf 12819226767) (lf 16980353237) (lf 1597475) (lf 12819226767))) (node (node (lf 84122371432581) (lf 12819325111) (lf 140203907735783) (lf 16912449622)) (node (lf 12282175639) (lf 6241787981) (lf 8389615675) (lf 12282175639)) (node (lf 127005875314855) (lf 119311307415701) (lf 3244363) (lf 127005875314855)) (node (lf 8855234388183685070992) (lf 17114587355) (lf 123156577386536) (lf 8855234388183685070992))) (node (node (lf 11745222791) (lf 12819341489) (lf 1085498367919390896) (lf 16643981419)) (node (lf 155035032051730) (lf 5302181903) (lf 1139548160517701820) (lf 155035032051730)) (node (lf 96768366002312) (lf 123159866671256) (lf 3342703) (lf 96768366002312)) (node (lf 32988905898004) (lf 134156258132164) (lf 15772057652) (lf 32988905898004)))) (node (node (node (lf 13221568645) (lf 9076653868811560468630) (lf 8121098281) (lf 15033172035)) (node (lf 46730922074117) (lf 13758931077) (lf 1859763) (lf 46730922074117)) (node (lf 53328528744465) (lf 62128917192721) (lf 3293443) (lf 53328528744465)) (node (lf 15906218125) (lf 12839492372788973043788) (lf 116558433779736) (lf 15906218125))) (node (node (lf 11208417415) (lf 16980091061) (lf 16175177933) (lf 14227955796)) (node (lf 14295408773) (lf 12175328519692063703106) (lf 17114783975) (lf 14295408773)) (node (lf 11611185285) (lf 5839151123) (lf 3260715) (lf 11611185285)) (node (lf 11879702697) (lf 69825498701915) (lf 15435874339) (lf 11879702697))) (node (node (lf 684626317392527492) (lf 1564855) (lf 140203907735727) (lf 15772418144)) (node (lf 1253401) (lf 7315628109) (lf 16980599003) (lf 1253401)) (node (lf 127005338427527) (lf 9002984002601856041108) (lf 3178845) (lf 127005338427527)) (node (lf 3691405331) (lf 53332622934096) (lf 131952670539816) (lf 3691405331))) (node (node (lf 936845489248256140) (lf 12752224432) (lf 1007667) (lf 17046683755)) (node (lf 1794203) (lf 14027448519) (lf 69827176546398) (lf 1794203)) (node (lf 483363) (lf 6241869907) (lf 83572547584016) (lf 483363)) (node (lf 1098977826827436180) (lf 1099008066618687652) (lf 139650057355316) (lf 1098977826827436180))))) (node (node (node (node (lf 548871) (lf 34088551858214) (lf 1071983720075411622) (lf 123157516910646)) (node (lf 10134659219) (lf 581699) (lf 2056437) (lf 138555109113976)) (node (lf 12684845197) (lf 16040714439) (lf 1148555360443678942) (lf 12684845197)) (node (lf 128655344124076) (lf 14967070875) (lf 116557896908816) (lf 128655344124076))) (node (node (lf 13221798021) (lf 9224227824150620029082) (lf 876643) (lf 16107044931)) (node (lf 99516071190675) (lf 6912925767) (lf 16712114389) (lf 99516071190675)) (node (lf 811043) (lf 123709085556881) (lf 3195163) (lf 811043)) (node (lf 7449600047) (lf 123709890928845) (lf 131951596797976) (lf 7449600047))) (node (node (lf 1677795333) (lf 16980091061) (lf 16980484269) (lf 139652204838996)) (node (lf 47830433718279) (lf 1695939) (lf 16712122612) (lf 47830433718279)) (node (lf 30239321546759) (lf 50583239802948) (lf 3309885) (lf 30239321546759)) (node (lf 97318390276241) (lf 12913153249393756520526) (lf 17046683683) (lf 97318390276241))) (node (node (lf 13758472325) (lf 12819325111) (lf 140203773255855) (lf 15435915366)) (node (lf 84122774184073) (lf 15906480325) (lf 68727664902236) (lf 84122774184073)) (node (lf 1384489) (lf 47834259308566) (lf 3162467) (lf 1384489)) (node (lf 12282388627) (lf 123709958095064) (lf 12080144436) (lf 12282388627)))) (node (node (node (lf 1597573) (lf 105015642742935) (lf 8121098343) (lf 136351656640566)) (node (lf 14161207443) (lf 1630403) (lf 2056439) (lf 14161207443)) (node (lf 120958896734348) (lf 16040714383) (lf 1148553160883421374) (lf 120958896734348)) (node (lf 11879686285) (lf 68725987057755) (lf 139647641436176) (lf 11879686285))) (node (node (lf 4765048839) (lf 1423205656064114732) (lf 1925347) (lf 16912449603)) (node (lf 117110136283283) (lf 126457193447558) (lf 16980549813) (lf 117110136283283)) (node (lf 10773096719422698307588) (lf 1008921229322190992) (lf 3211559) (lf 10773096719422698307588)) (node (lf 12819226791) (lf 16980386013) (lf 11274616867) (lf 12819226791))) (node (node (lf 84122371432583) (lf 69823216672815) (lf 69826572574823) (lf 1925206)) (node (lf 10268893331) (lf 1053962173398220994) (lf 16712106200) (lf 10268893331)) (node (lf 96218610196615) (lf 119311307530437) (lf 3350935) (lf 96218610196615)) (node (lf 11879653521) (lf 140202833862863) (lf 13087604776) (lf 11879653521))) (node (node (lf 113809185431687) (lf 140200551833775) (lf 132507124990160) (lf 138553901154406)) (node (lf 118757524684948) (lf 1695823) (lf 1139548161054703836) (lf 118757524684948)) (node (lf 96768366002340) (lf 136903762026649) (lf 3342701) (lf 96768366002340)) (node (lf 32988906012708) (lf 13060772241828601151522) (lf 123157382692916) (lf 32988906012708)))) (node (node (node (lf 1089541) (lf 1107989974220161174) (lf 8121016361) (lf 14228676692)) (node (lf 46730922074131) (lf 5704884293) (lf 2056419) (lf 46730922074131)) (node (lf 122058542629014) (lf 6510223437) (lf 3195139) (lf 122058542629014)) (node (lf 15906218149) (lf 68725987057741) (lf 100065759117336) (lf 15906218149))) (node (node (lf 13355786375) (lf 16980091067) (lf 68727060930605) (lf 14227783764)) (node (lf 117108257235077) (lf 581641) (lf 17114800375) (lf 117108257235077)) (node (lf 12148088997) (lf 6107603027) (lf 3162411) (lf 12148088997)) (node (lf 16040583343) (lf 9298167940976811344076) (lf 14227767331) (lf 16040583343))) (node (node (lf 92918464454789) (lf 1564859) (lf 132507192058063) (lf 17046683734)) (node (lf 100615582834823) (lf 7315529805) (lf 8523833435) (lf 100615582834823)) (node (lf 127004935774343) (lf 9003002018649834406084) (lf 3260747) (lf 127004935774343)) (node (lf 1466419) (lf 17114587343) (lf 126455112319016) (lf 1466419))) (node (node (lf 13892968591) (lf 12752224432) (lf 132507124760752) (lf 16644923512)) (node (lf 155037179789339) (lf 7449862223) (lf 9335178535360133824700) (lf 155037179789339)) (node (lf 96768365985928) (lf 136354006204568) (lf 3252619) (lf 96768365985928)) (node (lf 846776247694688404) (lf 134156258132132) (lf 131953475846196) (lf 846776247694688404)))) (node (node (node (lf 11074117765) (lf 4228358203) (lf 925737) (lf 15033983072)) (node (lf 46732801155093) (lf 14295801989) (lf 1728691) (lf 46732801155093)) (node (lf 158331889188880) (lf 132506252353743) (lf 3326211) (lf 158331889188880)) (node (lf 8707709976289488437388) (lf 123709890978005) (lf 10201251864) (lf 8707709976289488437388))) (node (node (lf 13355901063) (lf 1548461) (lf 16175177901) (lf 15772319828)) (node (lf 14295670933) (lf 1695949) (lf 17114783927) (lf 14295670933)) (node (lf 12148056197) (lf 14698586323) (lf 3309867) (lf 12148056197)) (node (lf 132503030849705) (lf 53332690001999) (lf 1925155) (lf 132503030849705))) (node (node (lf 756688309476966532) (lf 17114325175) (lf 132507191861423) (lf 131956428636256)) (node (lf 18143619768341) (lf 14027432133) (lf 16980598971) (lf 18143619768341)) (node (lf 127005875298439) (lf 9003002017000365523092) (lf 3277149) (lf 127005875298439)) (node (lf 12282405043) (lf 53332622934048) (lf 136350717116456) (lf 12282405043))) (node (node (lf 936845489248256136) (lf 1556656) (lf 811059) (lf 17047576702)) (node (lf 12550627475) (lf 14966989007) (lf 69827176546366) (lf 12550627475)) (node (lf 10994736881380318609442) (lf 6376087579) (lf 92368640737296) (lf 10994736881380318609442)) (node (lf 9002857884217955877012) (lf 134156257886372) (lf 12214362166) (lf 9002857884217955877012))))) (node (node (node (node (lf 286739) (lf 34088551858198) (lf 1108012517094375590) (lf 126456051843126)) (node (lf 10403094675) (lf 680003) (lf 2007267) (lf 139654620758136)) (node (lf 103364428988556) (lf 13893165199) (lf 1148555360443678910) (lf 103364428988556)) (node (lf 7315234853) (lf 9224371956933029675162) (lf 126453501706256) (lf 7315234853))) (node (node (lf 7231862348606289805445) (lf 1548349) (lf 1007723) (lf 16107724912)) (node (lf 117108257235091) (lf 5839052807) (lf 16712114357) (lf 117108257235091)) (node (lf 1351717) (lf 132505178579089) (lf 3293467) (lf 1351717)) (node (lf 11879702695) (lf 139103322218709) (lf 136349643374616) (lf 11879702695))) (node (node (lf 22541666230281) (lf 16980091053) (lf 15906480301) (lf 15033172054)) (node (lf 47832447000599) (lf 1794255) (lf 136905708437720) (lf 47832447000599)) (node (lf 56628540153895) (lf 50583239802900) (lf 3162431) (lf 56628540153895)) (node (lf 132503030833321) (lf 12913288357932669026382) (lf 98967321215016) (lf 132503030833321))) (node (node (lf 13758734477) (lf 140200551866551) (lf 8855513644349823500462) (lf 15772467302)) (node (lf 119307280507017) (lf 13758931085) (lf 68727664902204) (lf 119307280507017)) (node (lf 22542605918217) (lf 51682885550102) (lf 3228003) (lf 22542605918217)) (node (lf 12550824083) (lf 123709958095056) (lf 13087703092) (lf 12550824083)))) (node (node (node (lf 1597575) (lf 135801968320663) (lf 925799) (lf 138550679928886)) (node (lf 7748434236364146507923) (lf 1728707) (lf 2023651) (lf 7748434236364146507923)) (node (lf 14966546583) (lf 1712209) (lf 9408965512754617893054) (lf 14966546583)) (node (lf 15906250925) (lf 68725718605909) (lf 10200834072) (lf 15906250925))) (node (node (lf 9597689991) (lf 12685107381) (lf 2056427) (lf 16913031292)) (node (lf 10268876933) (lf 581701) (lf 2007253) (lf 10268876933)) (node (lf 99517413531813) (lf 1080978823360118928) (lf 3227943) (lf 99517413531813)) (node (lf 11745419407) (lf 139103053717709) (lf 12080021539) (lf 11745419407))) (node (node (lf 92918464454791) (lf 1432179320012849198) (lf 69826572574799) (lf 16107044950)) (node (lf 100615582834835) (lf 1679437) (lf 2056315) (lf 100615582834835)) (node (lf 127005338443943) (lf 117112149942421) (lf 3162443) (lf 127005338443943)) (node (lf 16174686377) (lf 15101321423) (lf 116559507521576) (lf 16174686377))) (node (node (lf 11745239183) (lf 17114325175) (lf 132507124990128) (lf 139653412798566)) (node (lf 118757524684936) (lf 5436465223) (lf 1139548161054703804) (lf 118757524684936)) (node (lf 792726454291169416) (lf 136904298930329) (lf 3211631) (lf 792726454291169416)) (node (lf 32988906012692) (lf 1892579) (lf 126455917625396) (lf 32988906012692)))) (node (node (node (lf 2483200005) (lf 1107986125593821334) (lf 843817) (lf 704579)) (node (lf 46732801122323) (lf 5704818693) (lf 2056403) (lf 46732801122323)) (node (lf 122058542629006) (lf 7584096337) (lf 3227907) (lf 122058542629006)) (node (lf 12684992653) (lf 68725718556749) (lf 10201096216) (lf 12684992653))) (node (node (lf 11208351879) (lf 12685058221) (lf 13429734148749316948012) (lf 123159530176596)) (node (lf 117110136316053) (lf 565257) (lf 16712130791) (lf 117110136316053)) (node (lf 11342749829) (lf 5704933395) (lf 3195179) (lf 11342749829)) (node (lf 16040452239) (lf 1826911) (lf 704547) (lf 16040452239))) (node (node (lf 92919001325701) (lf 17114325179) (lf 132507192058031) (lf 126458870415456)) (node (lf 12282159251) (lf 6241755205) (lf 8523833403) (lf 12282159251)) (node (lf 100617059360903) (lf 8117540287063797563540) (lf 3293515) (lf 100617059360903)) (node (lf 3691421747) (lf 1144037465621479630) (lf 11275165736) (lf 3691421747))) (node (node (lf 927837190414786694) (lf 12752224432) (lf 132506990543024) (lf 16912449643)) (node (lf 1269907) (lf 7449731087) (lf 1139544861982818492) (lf 1269907)) (node (lf 368675) (lf 136354476007576) (lf 3187075) (lf 368675)) (node (lf 1098981675319574692) (lf 129757540286628) (lf 136351522422836) (lf 1098981675319574692)))) (node (node (node (lf 13221601413) (lf 12819341499) (lf 991273) (lf 15435874371)) (node (lf 46732801122309) (lf 954875284410613892) (lf 9224480056518695862450) (lf 46732801122309)) (node (lf 303139) (lf 123709085573265) (lf 3350935) (lf 303139)) (node (lf 1433647) (lf 15101305051) (lf 123155503644696) (lf 1433647))) (node (node (lf 13356032135) (lf 16980091053) (lf 139104396091565) (lf 131955623329876)) (node (lf 117110136283269) (lf 1679555) (lf 16577781943) (lf 117110136283269)) (node (lf 810742502202318980) (lf 14295916691) (lf 3326251) (lf 810742502202318980)) (node (lf 11879702673) (lf 69825498701911) (lf 16107044899) (lf 11879702673))) (node (node (lf 9731940485) (lf 1564847) (lf 140203773452495) (lf 136354475212896)) (node (lf 13745371906056) (lf 14832771277) (lf 17114816731) (lf 13745371906056)) (node (lf 819750800968704134) (lf 9003002018649834291348) (lf 3293533) (lf 819750800968704134)) (node (lf 12550840499) (lf 53332622835744) (lf 138549740404776) (lf 12550840499))) (node (node (lf 936845489248239752) (lf 1540272) (lf 679987) (lf 136355548954736)) (node (lf 12550627475) (lf 16040730831) (lf 69827176415294) (lf 12550627475)) (node (lf 1433773) (lf 4501428942933745877018) (lf 98965710602256) (lf 1433773)) (node (lf 1098981675319459988) (lf 1892455) (lf 13087719478) (lf 1098981675319459988))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x13d2345c2a506c1 0x124c10c44f58766 0x122c0ff42118422 0x77410a41f583ea) (w 0x86626884fe83ff 0x41a346c33306c5 0x6120c8c1910326 0x95e12b819384c2)) (q (w 0x1a2347c47909fd 0x1214279469185ce 0x2740f744f389ee 0x8e40fc44f783ae) (w 0x1a5615283668d27 0xfde1fb848707f9 0x5f412681430409 0x14642958539025a))) (q (q (w 0x2428885170a26 0xff60db80768287 0x1a5e249849b0805 0x12ac26d843909d9) (w 0x1a6e02480e08d33 0xb3234ec47b040d 0xd8a34fc3cf0796 0x12241ab46a188fe)) (q (w 0x125c1ac435786be 0x12ac26c84ec86bf 0x1a9619983468d47 0x13b2353c48303f1) (w 0x97c0c246a9891a 0x4d40b846ab84aa 0x1abe26c84f08d5b 0x132e26684830995)))) (q (q (q (w 0xd82266c5790aa1 0x129426146b18666 0x12f413782148d67 0x1ade23c84fa8d6b) (w 0x136427746b986c2 0x14962bc85248d77 0x7c235ec1c30309 0x12d432a46bf83ae)) (q (w 0x1b0e21c84f28d83 0x1b1625084ab0c81 0x1b1e25684ab0bd1 0xaec29e85630aad) (w 0xbdc35c46c982fa 0x73c13b42f385e6 0x12b411d84f085ef 0x1b2e131827c8d73))) (q (q (w 0x14fe0be851f0a7d 0x612366c4bd0429 0x12ac1ac46cf89ba 0x6240c246d18766) (w 0x18ae31580128da7 0x84236ac3330691 0x99c0c246d78296 0x1b6625a84c484cf)) (q (w 0x97c12a818f0309 0x14f629e817c8db7 0x9f236ec38307c9 0x1a3c1b146df839e) (w 0x1b8e120827e8dc3 0xd6a372c38909d1 0x134427446e7853a 0x1bae17083f28dd3))))) (q (q (q (q (w 0x128c26446ed85ba 0x6b40d382748ddf 0xc0c1c283d68de3 0x15ba379c1190222) (w 0x15be22882bb099a 0xf6a37ac3bf06c1 0x75c10246f78712 0x1bee26c85048df3)) (q (w 0xfcc1fc81950891 0x63c0ca81748dfb 0x50410446ff8892 0x1c0e0eb81ec8e03) (w 0xe1a382c3330de9 0x4e40fb470781f6 0x8d412381848e13 0x91e28f851c846b))) (q (q (w 0x61228ec43109c9 0x1344272451f83c6 0x1c3618b83da8e17 0x12dc262470f876e) (w 0x1c4e12982788e23 0xaaa38ac4cf09d1 0x110416642ab851a 0xa3423a846f05f6)) (q (w 0x11d40c7846c8e2f 0x1c6e25184c48e33 0x131426584a506e5 0x1c7e27081848e3b) (w 0x822390c0c706cd 0xefc390472383ae 0x9f411e86aa8e43 0xc6c1ef472584fe)))) (q (q (q (w 0x1c9e25384c48637 0x145e28c85170011 0x11b228cc4a307e5 0x46c1f0432d865a) (w 0x1ca607c811488db 0x382395c4b70e35 0xb64272472d808e 0x56428f821485b3)) (q (w 0x1cc60ee81f68e5f 0x1cc2399c14f0309 0xc5c23647358272 0x1cde0eb81ee88db) (w 0xaea29cc53902f9 0x8bc0c245538aa6 0x12640fe47398486 0xf4c38346b98d72))) (q (q (w 0x840fc470789be 0x1cf604e81f08e77 0x15f239fc4a10989 0x11141fa457d8092) (w 0x1d0e23d84fe8e83 0x144628985110011 0xd92289c25b04e9 0x3041b34745818e)) (q (w 0x1a9604e86a48e8f 0x10bc38f47498726 0x47c091873c8e3f 0x15262a4824e8e7b) (w 0xd623a5c4d90a0d 0x8223a6c0910712 0x11fc104474f818e 0xfe23a8c0c706ca)))))) (q (q (q (q (q (w 0x9bc2874753853a 0x1d5e01f82aa8eab 0x13a23acc0f70215 0xf7a3adc1ef08f6) (w 0xa741ab475d8632 0x17441df85e08ebf 0x1d8e19c86f48ec3 0x1d9605580f7011d)) (q (w 0xcaa3b3c2690a1d 0x1da603c807d00c6 0x42a3b5c36d0d65 0x8ac273476d81f6) (w 0x3041b24435886a 0xaec26685608edf 0x1d9e2708766899b 0x132203bc1af00ed))) (q (q (w 0x1ce40fc44c9894e 0x1dce09e81fa8ee3 0x37a264c36f0991 0xb8423747758096) (w 0x1cd40c2477788ea 0x6fc39c47798e72 0x45a3bdc27d04f2 0x113427d477d80ea)) (q (w 0x12941b484c68eff 0x1e0e030810c8f03 0x1cc60ee873b0e61 0x1cee118823d0309) (w 0x1de23c2c3d10a11 0x1de6109825304b2 0x1e1e01e803f042d 0x17da3c4c30508d1)))) (q (q (q (w 0xfbc201478b8946 0x9fc12c873a8f1b 0x1cec389478f84fa 0x1e3c0e581c1030a) (w 0x1e3e26884fa8e27 0x17ce2f385f30d3d 0x9e413f81cb0d55 0x1e46150840a8d3f)) (q (w 0x1ce435581a704f9 0x7243554793846e 0x6e23cac27904fe 0x1e4c35581bf00de) (w 0x1e4e3ca82370e72 0x94c12c81cb0309 0x6123cbc27904fe 0x3e4112479984a6))) (q (q (w 0x1e7607c810a8f37 0x101a369c1a90da5 0x11343c7479f806a 0x121c24d81f68f43) (w 0x121c24d81fa8f47 0x1e9e0d585068f4b 0x9e2123c2470011 0x12c43b947a98492)) (q (w 0x1eae15283648ee7 0x85a133c26d04cd 0x9b60ee81ff035a 0x8423d6c4bf03fd) (w 0x1c7c28347af834e 0x1ece355827c8f63 0x1d2a3dac3a706b1 0x9f23dbc2350356))))) (q (q (q (q (w 0x8423d7c2590f5e 0x12e437747b984b6 0x1ef626884fc8f77 0x1434284845b0e3d) (w 0x114c3b381930f7f 0x72c13f41938976 0x9a428447c1846e 0x14323e1c71f030a)) (q (w 0xff2285c50b091a 0x7c34843fd861a 0x1de01b80768a1b 0xa7a233c42b08cd) (w 0xa34156429f8516 0x11a62158468855b 0x7fa224c4290891 0x12e439346918972))) (q (q (w 0x1e2621587888f8b 0x10da349c0b10d25 0x124c35344378842 0x52609081488d4f) (w 0xfb2228c42308a1 0x47c09643ed884a 0x1d062548740825b 0x1cba3a9c4af0ea5)) (q (w 0x60438b472f897e 0x1bfe21486fe8303 0x50a179c3c305e5 0x146c0044143823e) (w 0x2628a80088a37 0x5f228ac53502f9 0x14ec0be45358a6e 0x14de2a782ba82fb)))) (q (q (q (w 0xaea29dc5510575 0x155c15d454f8aaa 0xaee2ac82ba8aa3 0xfb22aac56707d9) (w 0x15a41f645578ad6 0xfb62b283ec8ab3 0x14522a3c5770a8d 0x15dc29b45158aee)) (q (w 0xfb62bb83ec8a6f 0x14d2004c5790011 0x15e429d45358af2 0x148e2ba85228a77) (w 0x1552297c5750a5d 0x15c40be45558aea 0x153e2b8854e82fb 0x14a2293c5630a4d))) (q (q (w 0x158c2af45298ac6 0x146e2b1851a8abf 0x14ca2a8c5630aa1 0xb1400945338a9a) (w 0xa3e1478012858b 0x4a145c28b0025 0xa04009454d8b66 0xa3614680128503)) (q (w 0x4a148c2910025 0xb2c00942bf857e 0x158e2e680128597 0x4a2b2c6150025) (w 0x18cc00945678c5e 0x15ae31380128ad3 0x4a2b8c6190025 0x188400945758bfe))))))) (q (q (q (q (q (q (w 0x15e62cc80128aef 0x4a2ccc61d0025 0x4416640138bce 0x3600682cc8023) (w 0x1cc2007c00f0599 0x4942ab42cd894e 0x156609285588aaf 0x15521f6c12507d9)) (q (w 0x1cbc1084555824a 0x9ce13987b68b67 0x3400780110c55 0x12fc20345cd8cea) (w 0x7ea2ffc1530bcf 0x1b3230ac13503c2 0x114c237461984ce 0xcec15385168c3b))) (q (q (w 0x1a5a310c36306ce 0x33c009462788a6 0x53c38f462f81aa 0x18742838403087a) (w 0x18ce1f784bb08a6 0x8d4139826104f9 0x6fc0e4879884c3 0x9f2139c27f04f2)) (q (w 0x98413c46cd84b2 0x1c5e01081f684c3 0x13cc278818f0d9d 0x1cbe26c85088d9f) (w 0x7260e481bf0309 0x1e6a398c24904e9 0x7242c447b783be 0x76c10347c78cea)))) (q (q (q (w 0x1f2e04883488f93 0xeee1c583bb07b9 0x1f3612d82630c21 0xd6223fc47f040d) (w 0xba427847cf817a 0xba41d085cc8fa3 0xba626c86bb09e2 0x15a20a2c1450411)) (q (w 0x1f4e33e800d001e 0x19da3eac26304f5 0x1086210842709ce 0x874128817d0a95) (w 0x94626984e882fb 0x134e14382830689 0x7e22a5c6ab04f5 0x9bc39747d783ba))) (q (q (w 0x157404a839a8fb3 0x153e2a9854f0a2e 0x13ea2aec49909e1 0x13fa3edc4270846) (w 0x12b435c47dd89ae 0x1ae6229850a895b 0x822025c04b01c5 0x2fc2b3416782ce)) (q (w 0x1f8612484fe8fbf 0x9ea26bc4d709f9 0x1f8e13187bf0396 0x100a3f2c57308a1) (w 0x15c23f3c45702b2 0x1934008800d001e 0x1fae24a850e8fd3 0x72c0e082570f61))))) (q (q (q (q (w 0x8e405e87d68f63 0x74413d47ed8966 0x1fc616f807a8fdf 0x1f4a3f9c4dd09dd) (w 0x1ce23e9c67d0022 0x1e543c9877b036a 0x72c0e081848ef7 0x1e4e24c81fa8397)) (q (w 0x57a3fac23903e9 0x57e20384010362 0x1aea38bc71703f1 0x2f43b847d18fa2) (w 0x1fde26986128ee3 0x9823aec11b0eb9 0x1b32130c25d097a 0x1e5c11982350396))) (q (q (w 0x1fe621e82568f2f 0x1ec625d84530f61 0x4423cfc0330f3d 0x1b6c27747fb80de) (w 0x1b6e392824104f2 0x3c23fec4130ba9 0xfd23ffc0ed0062 0x176a400c43d0272)) (q (w 0xfc41ae48038832 0x201e1528704900b 0x14e057805301d1 0x1c92404c03b02c1) (w 0x1aba405c2310392 0xd8a406c2410766 0x314123480f818e 0x154c15d86210186)))) (q (q (q (w 0xa8c17982f88c43 0x1aa426242f3889e 0x1e5217cc4a30872 0x6ac39d444f9016) (w 0x1c9413182790a16 0x8de11b87088d53 0x13ca384c1c904e9 0x43c084480b874e)) (q (w 0x4840918204821f 0xa1c14287449023 0xa1c04e83489027 0x204c30b48158506) (w 0x120240cc5fd102f 0xe4c269481b89a2 0x207e18782b8903b 0x1202410c0870501))) (q (q (w 0xdbc1f2482383ae 0x209e22d850a904b 0x20a628581b70231 0x18c2410c0b51041) (w 0x12a4278482b8dea 0x2ec140482d844e 0xca41f34087810e 0x20c609a81f4905f)) (q (w 0x141625d84530a09 0x20ce143828506c9 0x15c41ac41f0b95 0x10e425484ec906f) (w 0x20ee1e6850a9073 0x20f6008800d0501 0xe24269483f863a 0x184a420c61309a7)))))) (q (q (q (q (q (w 0x1852269c4d30752 0x1642c146158962 0xae420f83190b96 0x3b4020836b0c36) (w 0x22c141828501d2 0x1dbc41b80e88117 0x22c1408287050a 0x22e30b88411042)) (q (w 0x160e140883701d5 0xf9a3b7c24109e5 0x3a402082b9061e 0xd941b080c1076e) (w 0xa1c142861706e2 0xd2404884c10506 0xae614182870c26 0x18c431281cf0d95))) (q (q (w 0x186c30b86f50832 0x107c2e582b906d6 0x3b215cc287050a 0xa1c14283650182) (w 0x208615c86171042 0x185a41bc45f0815 0xa1c14280c106ca 0x210c07b85829087)) (q (w 0x184c3e5808b0572 0x22c14182871042 0x160e191883e8117 0x142a38bc4b10e2d) (w 0x13d2410c45907aa 0x8fc27744f58956 0x20fe22284a909b2 0x22c40bc8170b2d)))) (q (q (q (w 0xecc3fb408b8bfa 0x6a436747f78712 0x188c3fb872504f2 0x22c31482410942) (w 0x12841b487b48fef 0x18a4248876a8f6b 0x12941b686e70116 0xa04043808b0c52)) (q (w 0x21e07b85fd102e 0x21c309881d0c35 0x160a043c7f70c5a 0xdbc26545838c46) (w 0x21c04586290dcf 0x18c2043c5fd102e 0x165a045c6250f42 0x1e8630d836f1026))) (q (q (w 0x13c23fbc7450b2d 0x1e84261848d0206 0x40e30d83a70942 0x40c3da84910985) (w 0x40e30d84a10f42 0xe1417e8323001d 0x165a261c3e507d6 0x1ac440983b7104a)) (q (w 0xeb4309861b050a 0x186a081c61b0206 0xf4404546b189a6 0x188c1f284c3076e) (w 0x186c081862d0d62 0x22e30b861f0f42 0x21a081c4a703f1 0x22e39585fd0116))))) (q (q (q (q (w 0x18c4261c4b50e35 0x185c14382850dea 0x5543c6408b8116 0x172c30f84bb08a6) (w 0x1064312841f0826 0x21c14382851056 0xc6a358c08b0c52 0x1f2c075431b8236)) (q (w 0x185a3c6c283050e 0x2cc30946b18d62 0x20d2075c0eb0f1a 0x210415c478d80a2) (w 0x210c07582b986d6 0x1e8606880e881d7 0x1b72075c78d01d5 0x3ac40b46dd870a))) (q (q (w 0x18a404386b10c36 0x20c2043c5fd0116 0x8e4085408b8472 0x206415c859681d7) (w 0x160e00785828573 0x20f2358c33f06b1 0x6b413e478d801e 0x10e43f941ad82da)) (q (w 0xc7431185828f6b 0x1e36311878c8b07 0xfe23e5c19b0891 0xd8430b47f387de) (w 0xa141f283b7102f 0xae626982b9050e 0xe1a269c4ab1019 0x142a40cc3c909be)))) (q (q (q (w 0x1e3240ec2fd05fe 0x20961e7878d8796 0xb841aa849709d9 0xfaa170c4ab05ba) (w 0x20941f4482b8756 0x66422448259056 0xe1e1cf83869057 0x18a23c6c2fd0f19)) (q (w 0x187a418c2b90dde 0x20c441ac4b7081e 0x160a41ec2b90c52 0x21c41e8625070e) (w 0x20c4248848d104a 0x1bba2c1c8250f1a 0xae43148625106a 0x160e41285830646))) (q (q (w 0x160c1b787f70c2d 0xa1c14282b90c52 0x18c03f42b98bfa 0xbfc2374327864e) (w 0x148c2a1458388ee 0xa1c14288168a47 0x30413181148a87 0x185c37a88330c62)) (q (w 0x186c0438287050a 0x21e2a183b70572 0xa0602880570501 0x85c10881e30da5) (w 0x172c0a9817102e6 0x188c209841f0c3e 0x79410b4287810e 0x187c2e581530502)))))))) (q (q (q (q (q (q (q (w 0xa060438413083e 0x5c215cc4bf0c3d 0x244074454382a6 0xa0614082868bfb) (w 0x1422143c4bd0ea9 0x188e13786b50932 0x18961d384ab06a9 0x1daa369c153042d)) (q (w 0x2cc07647558972 0x104c15c82808f1b 0x12e438d4281810e 0x18a23fbc0870573) (w 0xa0642187f70502 0x1fde0ee84b103f5 0x12c409a80a503f5 0x3fe07f8224814b))) (q (q (w 0xfe2112c1350fed 0x1a84104435386a6 0x3400885648fef 0x7da31ec63d001e) (w 0x1af240bc13503be 0x6f40b946bd8376 0x12fc1094825829e 0x20ce19983649063)) (q (w 0xaea41ac4bb0801 0x1b2216dc2db06f2 0x1a32364c24b049a 0xfbc2ff483d818e) (w 0x25c04f82469083 0x3c00885789087 0x19a22d1c5a3001a 0x81a422c4130832)))) (q (q (q (w 0x612350c0c70d42 0x13b40cc8847843e 0x91c16d44ed89e2 0x13a40f784e7002e) (w 0x34c10842db83da 0x212e11584e89093 0xfea426c37101d9 0xc34233484f888e)) (q (w 0xb41b2430d836e 0x1202233c0cb0412 0xefc34648518666 0x7e4042854c90a7) (w 0x4e43cc42cd859a 0x215605c854c8f33 0xb3242bc0d90a99 0x129c0ee803b0472))) (q (q (w 0x129c0ee85bd0ef2 0xa4c1fb42cd8972 0x21662de87388ef3 0x216e16684b904da) (w 0x216c0fb85bd0f31 0x12e413684a703ba 0x1c5a166c2cd0d22 0x5d413281850316)) (q (w 0x2a42a681330032 0x85c13681ff02a2 0x5c20c5c1dd0b7a 0x215c00cc1330032) (w 0x2152099c085041a 0x21409982130076 0x1ab2099c1dd0316 0x83c00c854d0062))))) (q (q (q (q (w 0x7da00cc133010a 0x774099848310b2 0x8440d4816c8063 0x4d400c80310296) (w 0x107c2d64019844a 0xb342e080190063 0x4ce35b83628033 0x7ea023c04701c5)) (q (w 0x4843a7418b893a 0x8ec13c41f78246 0x642d888110492 0x83625d874a83ff) (w 0x924408420f88a6 0x9b620a85ba844b 0x2142166c2e5053d 0x1dfa348c1250246))) (q (q (w 0x16da356c4d1077e 0x1ade00c85b103ee 0x1c5e3bf872b0b75 0x1e6626883bf09f5) (w 0x163c1b686910b69 0x12d42e284d10d6e 0x7fc2e184c50996 0x14220ffc5b7094e)) (q (w 0x2dc04544a78976 0x1ce440b81848d6f 0x5b41fa814f087a 0x73c25883ef026a) (w 0x106420f85bf0b5a 0x21460ff85c10b7a 0x205e258822f102d 0x16c4112823904e9)))) (q (q (q (w 0x16f440b86bd0032 0x6420a85ac8033 0x7fc2e088510b76 0x100c18282aa8033) (w 0x35402880e883ff 0x15c0f2854c844b 0x54c11280e9042e 0xab4069854d897e)) (q (w 0x73c0b94225844a 0x214642085ba855b 0xc23d4c7a91021 0x104c2dd80d30a9a) (w 0x15343aa85c08a9b 0x7b411387a90b62 0x16bc2da811f0166 0x1c5a2a6c1230032))) (q (q (w 0x16fc12e85c5077e 0x89c2de871304f2 0x7b435983690b72 0x48c00c85af023e) (w 0x1e7c15546b38972 0x73c201817308aa 0x16b41f781531082 0x106420f85bb0b7e)) (q (w 0x7fc2ff47178826 0x1acc38b85c083ff 0x104c2dd47178b6a 0x1acc2e08717097e) (w 0x1fe430e46b38b6a 0x1d3c2d8461d8c66 0x4842a6858f0d66 0x1ec430e454d8246)))))) (q (q (q (q (q (w 0x10642dd85ad0b7e 0x16ee2de8413083e 0x187625a84a50989 0x13442e285bb0b82) (w 0x16b22a6c5b50a9a 0x9b60e787b104da 0x48c25a881b0b89 0x1c6c2a68333024a)) (q (w 0x171413687d48b5b 0x1a440f684d1044e 0x16bc08f85bd0246 0x10642df854d0032) (w 0x9e2136c5ad0b82 0x16b6113854d84b6 0x16ee00c873d0b5d 0x7b22dfc24104f1))) (q (q (w 0x16bc08f8123105a 0x9b42e183ad0032 0x4940918481099e 0x89442846338666) (w 0x30442642258826 0x8942d882090d23 0x17041a081230242 0x16ec2c785c10062)) (q (w 0x48c0f840318c66 0x48600c85af023e 0x1b6a018c0310122 0x12842de84c5091a) (w 0xc613685c30062 0xd72112c4b90989 0x116c11a458f892e 0x17061d986c28b77)))) (q (q (q (w 0x411685230141 0xc40bd8177000e 0x48c0f681f104da 0x600c85af023e) (w 0x1202003c2fd07d5 0x48c19c852389aa 0xb4c1cd4125824a 0xd74384850c8737)) (q (w 0x16c424b819b04b6 0x7dc27884f301f2 0x244120810d0216 0x425585bd0242) (w 0x170c01885b5074e 0x93c34745b184da 0x3742a083630a8e 0x7dc0f683dd045a))) (q (q (w 0x16c42dc83bf0242 0x5e40bb811f0246 0x642d7826d02f6 0x93c37045bd8002) (w 0x157c1cd83df01ba 0x8b42a085450a8e 0x9b40bd817902ee 0x7dc0f683bf0062)) (q (w 0x47c0918121024a 0x16f400080190b5e 0x42d885b88003 0x440685c48003) (w 0x170c01885b50956 0xa7a000c5b704da 0x89c13f4019804a 0xc61408596804b))))) (q (q (q (q (w 0x155208fc2890ab1 0xa242ab41218512 0x49614483ec8247 0xc20bbc2eb0f95) (w 0x205401841799026 0x7de25a872682f7 0xb82116c1d10fa9 0x12a43da424f85be)) (q (w 0xa061d0869884db 0xba2144c4d90fa1 0x12cc3b842e18956 0x6b60dd81ac85d3) (w 0x1022179c3c305e5 0x2921cdc405091e 0xc4c17940a583c2 0xe2c1c882ba85e7))) (q (q (w 0x12b424b88048627 0x9141d984f109e6 0x107c3fe4245817a 0x91c09184808723) (w 0xa9c15280c90406 0x21c1b083630432 0xccc14b80010402 0x822101c333068a)) (q (w 0x2b430a43ed828e 0x10260638774880b 0xa9419d80c306c9 0x15061ba83e4895b) (w 0x37a2a2c4bd0fb1 0x13642534547818e 0x1440a88170894f 0x14ec2b083c682a3)))) (q (q (q (w 0x3240ed8208878f 0xe5c16c83448a77 0x155e230850e8aab 0x156606880cd0b31) (w 0x157e24584830da5 0xf6a003c00707c9 0xeac1f345618726 0x98c3c245978646)) (q (w 0x16c6138877c8b5f 0x42c0d98197108d 0x44e08a81130212 0xf720cbc69d09f9) (w 0x14420d9c3df05a6 0x400442d38002 0x91e00082468013 0x146a288c0010a2d))) (q (q (w 0x429e45178002 0x14f6000853e8a37 0x145229cc0010a71 0x429a45158002) (w 0x14fe000854e8a6b 0x18820bec00102f9 0x4364454f8002 0xb6e00082da8b6b)) (q (w 0x18aa000c0011085 0x5222dbc0a3015e 0x85a28bc5170a62 0x54c20145318d2e) (w 0x12dc33745b987de 0x3c2cc45bd896a 0x170e32d8011001a 0x1d2a2e2c2470575))))))) (q (q (q (q (q (q (w 0x1ccc1cd45bb8b76 0x14dc2ad83988c2b 0x14de09d83f68733 0x156e1e182a306c1) (w 0x84430c814b0a3d 0x171614a85c48a3f 0x81a30cc4bf0da5 0x1762310c1d7018e)) (q (w 0xfd2319c671039e 0x10a416183f30032 0xf41554019885a 0x107c20c86328d33) (w 0x12fc2dc469d8cea 0x1b261df82188d67 0xe6a01ac0350555 0xfc20046d38542))) (q (q (w 0x1b6e216842b0806 0x102a370c1210aa5 0xefc10147178556 0x103c338472789a2) (w 0x1284277473d839e 0x10ac0e8832c89df 0xb0e21482c90586 0x19d420684150c65)) (q (w 0x10a421784ee865b 0x661b48018885f 0xcb425184cb0586 0xb0c20886708587) (w 0x51c39142c38bb2 0x84c4048214865b 0x10be120842e89df 0xaaa161c73d0585)))) (q (q (q (w 0xb2421584010db6 0xb0c33384b7085a 0xb2625d85068587 0x10b601b803b0231) (w 0x1d1a161c2c30d39 0x102c2ecc21b0542 0x2bc0744633897e 0x1b6e06483628d3b)) (q (w 0x1d12391c7430409 0x139a23fc0c708fe 0x10bc33c44e789a2 0x19f4356864c885f) (w 0x1cac333871b096a 0x10ac161846f0ce2 0x132a217c42f0852 0x10bc32d84a30032))) (q (q (w 0x10be1df83da8033 0x2743ad464d862e 0x199e1c683da8cb7 0xcfc0f280d70ec9) (w 0x19f639882188cf3 0x1fda39ec24109e9 0x3141234743828e 0xddc36840c38186)) (q (w 0x52429a852c8e8f 0x155619985548e9f 0x1dba3aac01b06ad 0x2ec3af4765875a) (w 0x82e0a0820a8ebf 0x10ac20c846f0ce1 0x6433a82c30852 0xb0e02b869c8033))))) (q (q (q (q (w 0x1afa214c0cb0a21 0xbc43c7442b824e 0x83a338c3c306c2 0x98c253467584de) (w 0xd1416883e0894f 0xac406f42d18626 0x3e408842b186ca 0xccc15883488627)) (q (w 0xb4616882ba8563 0x85c25f84bd0cdd 0x1f8c11e87be8693 0x15061d6854087c3) (w 0x123436786f10435 0x6425484f104f6 0x1184138874a8d3b 0x1094240474b8976))) (q (q (w 0x135415d4771884e 0x1a74254855c8efb 0x1a7612587dc8abb 0x50e0eb81290285) (w 0x1e1622983ef1069 0x1ea61cb838f0aa5 0x6430887130d05 0x20e06480828f6b)) (q (w 0x100a3e5c4530591 0x1f4625d83ef08a6 0x1f6625e825d0a11 0x1bea06ac0d50acd) (w 0xf9a3f1c4bb08c2 0x3243e447f98646 0x1ff61f783f28f93 0x61212bc01904ad)))) (q (q (q (w 0x6435541858032 0x16ce00c85b28d57 0x8d2392c0190e49 0x6439c42358032) (w 0x1bf600c86fc8e73 0x1a7a39dc0190e75 0x640c9469f8032 0x99e00c82668327)) (q (w 0x1eca3cac0190f29 0x643e147b38032 0x3600c800c8f87 0x1b3a139c01904e5) (w 0x640e446cf8032 0x3e00c800e8393 0xba2008c0190021 0x643bd42e98032))) (q (q (w 0x72e00c81ca8ef7 0x1e5a3d8c0190f61 0x6413047978032 0x1c4e00c871284c3) (w 0x113a384c0190e11 0x64354444f8032 0x13b600c84ec8d53 0x44a35ec0190d79)) (q (w 0x642a541138032 0x185600c86148a97 0x16ea399c0190e65 0x6428f45bb8032) (w 0x17ec25385ee8033 0x32c1538364894f 0x147e066856686cb 0x4a402c2390d3d)))))) (q (q (q (q (q (w 0x3641084809801a 0xf1e2da83c6901b 0x15da408c0110acd 0x204e0068011001e) (w 0x9f413c822f0d79 0x75c233481584c6 0x1eca40dc00108cf 0x9e23e0c1cf0f82)) (q (w 0x1cea416c73904ae 0x73c28587d508b6 0x3c404483584c6 0x95a421c0111013) (w 0x211e13c827f0386 0x2146098843d07e9 0x9e242ac05102c5 0x10f41fb485784c6))) (q (q (w 0x73c39243f78262 0x216e355827890b3 0x188a00cc26f0031 0x9f2311c4bd01a6) (w 0x1af242ec2570d7a 0x94e13f827904a6 0x8cc11a86bd0d99 0x9c4413425384a6)) (q (w 0x209e199881a8d9b 0x48a42fc47b03d9 0x3c40848618a7a 0x217c2744811801a) (w 0x218e186811890bf 0x61425d82690a16 0x9c441447c38f86 0x12ec13885569053)))) (q (q (q (w 0x1f0e41487c28aaf 0x1fce25881350fe5 0x2172414c25704f9 0x211e4238231047a) (w 0x21760de81c70309 0x612432c0c70561 0x434085806101f2 0x9940c24867846a)) (q (w 0x3dc089426584d6 0x35606a860e8227 0xd12434c1e50c31 0x126c2ff486b8f52) (w 0x6840a4486d8c32 0x21c629d87c910df 0x6cc06182ef0575 0x37404d83df0776))) (q (q (w 0x1e8206ec285077e 0x334089428580a2 0x9fc0e186aa8227 0x1af43d943bb84f2) (w 0x1e861dd823f0466 0x91a2e2c2970b89 0x7f2439c0950136 0x5540b848758e72)) (q (w 0x148e091852290ef 0x12fc42087890b71 0x21e611a82788b73 0x148a29ac5350a91) (w 0x148e14b85c5048e 0x152606c80d70c55 0xd8243dc7890805 0x376199868d01ba))))) (q (q (q (q (w 0x45a43ec3330f55 0xd40b9487f861a 0x2206098874082e7 0x220e06680d10c55) (w 0x1732442c4570805 0x1732443c31f064a 0xf4c2e64889879e 0x1ba637486869117)) (q (w 0x1c9a3cfc79f10ed 0x1442b347278726 0xb94224487780ae 0xb341fa488d87ea) (w 0x2c439c81f4911f 0xfd401182cc9123 0x124c0fd802387f2 0xeac00842cd891e))) (q (q (w 0xccc1a24893873e 0x225e063887c912b 0x214a227c44f0afd 0x11942874853818e) (w 0xf241e685cc88cb 0x222e1ea888a9133 0x20261cf88931011 0x1a5c182885d02e5)) (q (w 0x54c30c886d03c6 0x147e068851e82e7 0x19aa42ec44b0735 0x21b619987ab8f56) (w 0x143a449c45f0555 0x1d6a186c119061a 0x69c0b1489b8122 0x9d20b1c17502e2)))) (q (q (q (w 0x6840be41a78e76 0x220a0bec6210412 0x9a439440af815e 0x9ae135821a84d3) (w 0xeea2dcc1530b72 0x8c639286bd0462 0xfaa394c4bb10fd 0x1ca42d743eb8646)) (q (w 0x20742e684df0dba 0x142c1f283e905be 0x4222d7c26307a2 0xdcc26546dd81f6) (w 0x2076150885c8e53 0x17322dcc4bf0b71 0x117c37d485d85fe 0x21fe11a84f08df7))) (q (q (w 0x1b3a095c12b0285 0x50e39282790352 0xc0e18182fb07cd 0x153201cc0390555) (w 0x20fc12b489d8482 0x141c184872e913f 0x46c396430989b2 0x11e08d80468a0f)) (q (w 0x9cc13e82330391 0x171614185c484e7 0x13be10986f109dd 0x1aaa378c43f04ad) (w 0x1bc435d472d887e 0x1cc0c246bb841e 0x6a437b86ce8de3 0x1eba0d4c6e304f2))))))))) (q (q (q (q (q (q (q (q (w 0x9b40e546e381a6 0x8d4230820c84db 0x1184201420d913e 0x17d420d85c6913f) (w 0xe243bc83449143 0x1aac0c4818f09e6 0x904199827904fe 0x9fe43d84068313)) (q (w 0x17c23bcc2550f6d 0x1ccc44f47b79046 0x61243dc4bb030a 0x12fc298443f887e) (w 0x3ec03385cc8a63 0x2072033c10b021a 0x66c083489f8282 0x229613285b29147))) (q (q (w 0x19a2453c12b03d9 0x56413548a98d16 0x34c431828684d7 0x4a40f6428784de) (w 0x2be057810a8253 0x1c5a135c4bf04d5 0x1ce03a8073036e 0x91203ac3d50b61)) (q (w 0x12fc3f342458962 0x20e0ed80828b63 0x1ca166c4830599 0x13441014073835e) (w 0xf8613183e08407 0x135a001c00310e1 0xa0c29144d78496 0x1c5e1b484ca8a47)))) (q (q (q (w 0x44a041c33b0105 0x1f8c27641138146 0xbec20044ed8e5e 0x107420b86688e5f) (w 0x13cc26e843e8fc7 0x86a21fc23509e2 0x2222279c48d0932 0xc1434c47e78796)) (q (w 0x5ce359884102e6 0x119234cc4bb0df5 0x1a42232c3d504e2 0x107c40146918682) (w 0x1c8c44f85008df7 0x1782391c3bf0dea 0x126c10a4803883e 0x9242804863891e))) (q (q (w 0xe6c24d844b0436 0xd8c15080c1080e 0x1bd61df84bf0dea 0x181a438c4130bdd) (w 0xd430a48898826 0xd60c18457104a 0x60e24a848709e1 0x20c424d81e310f5)) (q (w 0x182a243c15304ce 0x10642fa48258832 0xedc1df84a690f7 0xedc2a28760894f) (w 0x1d861d9876e8a8b 0x1b3a357c20d0d5d 0x9043b7c27b037e 0x18fc33a86449157))))) (q (q (q (q (w 0xacc3b1854e8ceb 0x1abc2f080450622 0xf740d983df0712 0x173c255854501c6) (w 0x62402585cb0bae 0x160412087948097 0x12c2e480470567 0x96c1398584808f)) (q (w 0x9ce0c483b30097 0x90421f81c104f5 0x12641df86328a8b 0x13c42c681ab02b2) (w 0x60c3b7827b0d9e 0x12c25582410d5e 0x46c139818904b6 0x11e023811b0566))) (q (q (w 0x5640d5c1d50435 0x8fc11a81ef04ca 0x168a0f7c4bf044e 0x1652139c3a1075e) (w 0x432023c047113a 0x157205dc05f0176 0x30412d83ad0482 0x6242e786370eea)) (q (w 0x1b3c0ac84f28567 0xecc2a7c27b09e2 0x12ac06081ef04b6 0x1dd402385ed0566) (w 0x153a2aec0470ba6 0x7be060825b03de 0x30412d82410a9d 0x153e3ba83a70956)))) (q (q (q (w 0xe9c255876f0af9 0x7bc06f825b0482 0xe9c255854f0b8e 0x37e02382b30aba) (w 0xe9c0f7c2410285 0x18142a7c4ab0567 0x11c0c480df0c02 0x118c181840a81bf)) (q (w 0x110c0c285a302b2 0x13c426e84db088a 0x12ac25f880b0306 0x6242cd859f074e) (w 0x11c06f85950482 0xe841d785cc808f 0x54c25f81fe81bf 0x94c388860c8307))) (q (q (w 0x7fe02381890d8a 0x1d4a181c4430d45 0x17621d0c3ef026e 0x924225839b0d2e) (w 0x1bd423c868f09f6 0x17fa1d7c4bf077e 0xdfa2aec291051a 0xdfe1e0833909aa)) (q (w 0x13b2023c253008d 0x94e26c84bb07a2 0xecc3b0872d0a89 0x62430084ab104a) (w 0x3d2023c1ff008e 0xeba07ac37d0a4a 0x126c41841ff82a6 0xa8422582490816)))))) (q (q (q (q (q (w 0xd8c1b381330d1e 0x1e441b0437d897e 0xebe280868f0896 0x65c22586d308fd) (w 0x65e063820b018e 0x20c29680f506c5 0x87428b81490676 0x1cdc0d08043008a)) (q (w 0x75c31082090a8e 0x20e0638201010e 0x145a07ac3a71155 0x129c3fb83630676) (w 0x92412680f50bda 0x114024857f032e 0x80404385470086 0x20c36385e9018e))) (q (q (w 0x6241ff804702ca 0x3d426985fa81eb 0xffc0c480830bd2 0x4ca07ac165008e) (w 0x1c843fb8149913e 0x1afc0b380828417 0x171a0b3c0c703ae 0x3d42a381670812)) (q (w 0x1d6207ac04707fe 0x31c10541678156 0x89c0a1420b877e 0x6242cd84ab0e6e) (w 0x6242cd83a70b26 0x6a210ec0f5008e 0xefc3ca857b0632 0x89c0c4859b0956)))) (q (q (q (w 0x164c10e859f0e6e 0x9ca023c04701ea 0x12ec13186af0612 0x166c25580470b56) (w 0x1c8a023c0f50312 0xd9a07ac3bf0d1e 0xb60658209005a 0x1d2c25583b310fd)) (q (w 0x6a626c81890b36 0x100c182800f0555 0xd743998299080e 0x123424b84dd09b6) (w 0x8761d383ef0956 0xa6400780110515 0x111410e4273853a 0x9041d9876509e2))) (q (q (w 0x9041d98142843b 0x9042e043058956 0x18f41ba80068613 0x42c086838505d6) (w 0x9041d687650a82 0x6243ae804a800f 0x18040038637077e 0x11c0488189060a)) (q (w 0x12e1988362800f 0x16fa085c3310e8d 0x219a23fc6210492 0x1a276c275037e) (w 0x24410e447f88fe 0x8760c486c70bd2 0x87610e820b0bd9 0x13b612083b309d9))))) (q (q (q (q (w 0x141c350857f0492 0x17a40638091094e 0xacc2f644a78312 0x1b1c10e85c7094e) (w 0x624003847f0bd2 0x1c42003c04707fe 0x7ba003c0070942 0x12a412941ef875a)) (q (w 0xc143228637075a 0x1a0a10ec0070312 0x1c34382538832 0x106431f42b389a6) (w 0x6241598641060b 0xecc3e685448567 0x80425582b3000e 0xf64085846688ff))) (q (q (w 0x141c276858c8217 0x9240d0810b0a2e 0x31c0eb86210412 0x1c04883ff0c22) (w 0x87402380930132 0x83a085c47f010e 0x42e159810b04c6 0xedc35086750c01)) (q (w 0x136410785050492 0xacc235810b0c8a 0x42e39580070312 0x17ec0c484d30bd1) (w 0xd8a003c10b000e 0x6861e0810b8672 0x167c0c4854f0b35 0x1484050420f800e)))) (q (q (q (w 0x169a050c03105a6 0xcec36d421d8832 0x1c10e85a48567 0xb4e20f85a6843b) (w 0x7fe00381ff0b22 0x7b4113843909e9 0x2843688017092e 0x6241bb859b0122)) (q (w 0xefc01682b307b2 0x8740ff859503ae 0x164c2d58047041e 0x6a200bc72b000e) (w 0x21a2003c017000e 0xa743154017819e 0xb7417f800e805b 0x5160658144808f))) (q (q (w 0x21220d4c53d0fc9 0x37c18141ff82a6 0x1aea107c3d51116 0x31c283421d841a) (w 0x8fc12b85ba85bb 0xbe41a885188607 0x132c39f848f0872 0xce61e4850485f3)) (q (w 0x1d4219dc2631041 0x102a1b1c147054a 0xf56231815b0552 0x132a205c49106b9) (w 0x12343c0447f86da 0x1752253c3a71072 0x92c45344d9881e 0x13b60eb81450566))))))) (q (q (q (q (q (q (w 0x7b40a287dd0255 0x1f6c0eb82b309da 0x7b606987b8828b 0x11e63bf84790d15) (w 0x1bea276c15d1061 0x13407444f18612 0x13ec0d28450809b 0x326064842888a3)) (q (w 0x91a0ffc26f03fd 0x19ba04cc0990126 0xcf438344298826 0x13c63d084f089f7) (w 0x140620087570805 0x7f2282c1410fed 0xe0c1da43f187e2 0x10040c081848707))) (q (q (w 0x125426f84e10b62 0x97422987b10592 0x14443d480a08303 0xe741f140a18062) (w 0x124c3cd42c98796 0xf443544517891a 0x17a40c485ea8a43 0x14f61e487d88a4b)) (q (w 0x17422a0c40f0cfd 0x62431e4545883e 0x1064327454f8fd2 0x13ee1d184fa8af7) (w 0x15f63c7881d06c1 0x3fe26e823301fd 0xfe3c2803f0fa1 0x8ce13983a506a9)))) (q (q (q (w 0x1d4a094c22b0251 0x11e226ec13d0f4a 0x6d42984581877e 0x14c60bf81590b66) (w 0x9e22c6c1e30395 0x6c37f45a38e76 0x54402b855c8b77 0x5e00b815302e2)) (q (w 0x5c60c484f10c6d 0xf122dfc4f10a49 0xa8c1b343c5899a 0x17061d483e4899b) (w 0x13922e5c39d07c9 0x6c423444338866 0x158a0d8c4070802 0x103c20e85770fe6))) (q (q (w 0xae42ba45d38516 0x11ac25186fc8bab 0x1fa40c4828b0522 0x176616582bf058a) (w 0xa4423584e30df9 0x159425282bf0516 0x1dac00345ff8bb2 0xda431244b7896e)) (q (w 0x12d42b485810b86 0x159c25b85770e36 0x1fa4147828b0bfe 0x174c16582bf058a) (w 0x18aa2e1c5d90aca 0x19fa2e1c5c30832 0x1bac37e45d3883a 0x17fe1b1866e8bb3))))) (q (q (q (q (w 0x16f636083630b79 0x1e603f830100f1 0x1aaa312c3bd06cd 0x89c38146338262) (w 0x1a3e1d883548ceb 0xa1f5c3a507d5 0xe8c1ac44ad895a 0x1a8e11d882a8d2f)) (q (w 0x1aa6191843b08ed 0xe0417e82df1085 0xc8c18e880885fb 0x160417c85f48703) (w 0x130c2fd84b70bde 0xbe62f585f90a4a 0x12de18e83231085 0x17d423c83b707c9))) (q (q (w 0x14941b483a7094e 0x17e426185fb0bd6 0x17aa1d3c2f90bda 0x1b9c1d385ef000e) (w 0xbe62fc82f90bda 0x17bc20788590be9 0xd8c11285e2874f 0x164c2e384a308f3)) (q (w 0xe9c2f585ef0dce 0xfe417285ba874f 0xbe2253c13707ea 0x1312292c3170ac2) (w 0x13162fb84b50f16 0x17da2b0c58d04ed 0x14942f444cb8996 0x1c4423c85ee8a4b)))) (q (q (q (w 0x164c25288590b8e 0x17dc26585eb06da 0x1a7c0e0873a88f3 0x1c9c2f544a58e4a) (w 0x17dc26285fb05f2 0x178a17cc4790bd2 0xbe62fb82f90572 0xdb42c9875d089d)) (q (w 0xbe42fa84cb0a4a 0x13142fd85eb077e 0x1cac1d342f98bee 0xbe617c85ed0bee) (w 0x8d4136436d883e 0x79c047426d8382 0x9cc21d87fc874f 0x1140218510889f))) (q (q (w 0xc3c21785ea8087 0xaaa022c5ed0712 0x21c401fc785007e 0x1142fd832b8656) (w 0x16fc16f83b5058e 0x10641c085f4808b 0x45a022c0450703 0x55400980f704aa)) (q (w 0xbec180839b0c2a 0xb7c17e884305fe 0x10642fa84af10a2 0x107c2e383a107de) (w 0x17ea022c871008a 0x114163832b085e 0x17b416f8389061e 0x11617c85eb0702)))))) (q (q (q (q (q (w 0xeea16fc45109fd 0xbe217ec14d0e76 0x106417c430190e2 0xab41c0c5f50657) (w 0xf92156c05105fa 0x1d52022c3e9008a 0x130417c42fd816a 0x11461d2884285f3)) (q (w 0x1a6a23cc3a30db9 0x1ac03d44c58236 0xe761ce845080f7 0x2202228c1b508d1) (w 0xb9c14f446987de 0x954189401f803e 0x1dc08841c98392 0x77410f81f880ef))) (q (q (w 0x87c04687ac843f 0x1eb2044c4b10112 0x88411187d7010a 0xfbc25f8089093e) (w 0x7f2044c4b103ba 0x4e41fa81990152 0x7741f78159030a 0x85a046c0890962)) (q (w 0x12fc04681dd010a 0xfd40cc81fc810b 0x9aa046c4b10272 0x214046818501ae) (w 0x2160ee83ef0112 0x12c409e80230ee5 0x5743c385e68113 0x77406bc3ef097e)))) (q (q (q (w 0x1f1420f862a843f 0x21410f855d0ac6 0x2260ee83ef0112 0xa2a10fc4b11001) (w 0xba2110c3f90ea6 0x2241f785b103ba 0xa3409e82208447 0xfbc201840102ba)) (q (w 0x12fc04480850962 0xc4e2e1856a85d3 0x8862588221027a 0x4e4046834f07f1) (w 0x1e242818267093e 0x179c01e826b0436 0x7741f7822102ba 0x12fc04480850962))) (q (q (w 0x213a042c22305d2 0x1cd2044c4b10272 0x23625882650e72 0x2a605480b90625) (w 0x2e637d85d30bb9 0x54600c813102a1 0x86e32081890ca1 0x20da111c49d0d1d)) (q (w 0x5760ae84bf0552 0x170a026c0d10099 0x12c409e81f903c2 0x21bc104426783ea) (w 0x6943c7426b840e 0x3e408b42e98432 0x2fe05f84dc8803 0x3fa24fc4df0a79))))) (q (q (q (q (w 0x96404640ff84aa 0x60625e8180811b 0x18920d4c4230351 0x5fc01a42558546) (w 0x966209866c806b 0x1822265c40d0cd9 0x109621384250f6e 0x109e2d4809d0bf1)) (q (w 0x1202265c4cb0d01 0x20cc12480c10356 0x6ae19984d10f7a 0x3c006828d0f09) (w 0xce226ec7d30022 0x1444435433989be 0xc7419184dc8a07 0x13e422983390e32))) (q (q (w 0xa7c00d817489bb 0xfdc09884770646 0x13741c881c7087a 0x13762098812838f) (w 0x71c1e882570a15 0x71c12b45118682 0xe7c40c45258682 0x137422d81850202)) (q (w 0x12440c9851108b2 0xd040e385250f7e 0xf443fc810187a2 0x1a02080c1010756) (w 0x211c05c41938832 0xc4a080c1010982 0x2a443a41c7801a 0x75c43d84b1026a)))) (q (q (q (w 0xeae26080b903aa 0x15443d480f306fd 0x92c08f81210a4e 0xeac3b882050902) (w 0xccc0a0814f0a76 0x209404384d107fe 0xfbc26080b90306 0x3ce0c48193108a)) (q (w 0x8163b886e10901 0x12c43f981351119 0x75c1d5887b02fe 0x3cc2be83c1040a) (w 0x2e40c18087104a 0x130442283ff07de 0x64c33884d10aaa 0x223a079c3330312))) (q (q (w 0xfbc25887f3026a 0x209406c85b886ff 0x5ec10281d503ae 0x15f41e0837f10f6) (w 0x19c4079800b02aa 0x94c1ff84d10aaa 0xd0405c88450326 0x2e619984c10312)) (q (w 0x12fc150844b0355 0x1b52079c8410d66 0x109415d85c50002 0x155433883c101e6) (w 0x11f423d83330afa 0x183a0d5c17b03b2 0xa40c481ab02e6 0xd04005837f02aa)))))))) (q (q (q (q (q (q (q (w 0x94e0b986108357 0x156c2be83c10aa1 0x15541d5c481023e 0x21c307860909a2) (w 0x62412981ab02e6 0x5541ff80b90666 0x155421283aa82e7 0x21c1ff833309a2)) (q (w 0xc29186d48357 0x21c0eb8533104e 0x94e199855b0402 0x1b540488285084d) (w 0x208c26a82bb052a 0xccc2ad82530246 0x80404381650052 0xffc0d581890cee))) (q (q (w 0xd04005837f02aa 0x4040b9820103ae 0x73c028816e8357 0x1afc04181270b56) (w 0x3042fe416f82ca 0x24028852d04d6 0x27404f80970b56 0x75c04381ab02de)) (q (w 0x40405c81730402 0x5540b2802907fe 0x21cc15685928013 0x178c0ed85c50daa) (w 0x81415d811f01e6 0x15f42ad83c10aa2 0x17e42f284d10aaa 0xdfc00485f10bf6)))) (q (q (q (w 0xccc0c4834102aa 0xa400583ff0202 0x3ce20f85de8013 0x40405c880506d9) (w 0x5be40285c6823f 0xf0410281d7023e 0xffc08080b90afa 0xccc33884d10aaa)) (q (w 0x62400480f302f2 0x21cc074859082e7 0x6ae2eb80910576 0x6ac1c783c10405) (w 0x13442aa8029083e 0x3cc0bc83330ce2 0x5cc019803b0312 0x175c2e2403b8012))) (q (q (w 0x75c0ed811f02e7 0x1b541a3838f040a 0xa41ff81790076 0x3cc33884d10aaa) (w 0xee19981890012 0x107c2e480850b8d 0x76420f8172810b 0xd1c141838f040a)) (q (w 0x155401483ff0daa 0x624079867109a2 0xaea08fc0850666 0x12041e081eb0842) (w 0x42b9812305be 0xec042811f02f6 0xccc26885550ce2 0xffc08080b908d6))))) (q (q (q (q (w 0x62400480f30052 0x2608080091006 0x15b4385884b086d 0x27c04b80010142) (w 0x2042e2402989a2 0xabc1c78833040a 0x155419986d5068e 0xaec1e082de8077)) (q (w 0x1b9408940818ae6 0x15d41bf85e303d6 0xd0404880e900ae 0xb0c0898574812f) (w 0x165404b83470712 0x3041f780090306 0xf0410283b71066 0x13442aa867106c2))) (q (q (w 0x172204bc33307fe 0x40405c80970e26 0x60c3084097883e 0xa9c1b280970bc2) (w 0x240808333083e 0x20ca002c00507de 0x1600280c5054e 0x25e2eb81830c11)) (q (w 0x134436a82830075 0x20201dc3330ce2 0x2140c1808710e6 0xffc04b803b013a) (w 0xccc338841f07de 0xf9204bc4d10aaa 0xabc1db83450712 0xccc04b8745107a)))) (q (q (q (w 0x2408080b908d6 0xd0406d8375000a 0x25428140978982 0x219415182af0136) (w 0x17840c186110e8a 0x107c04b867b0c62 0xfbc00481010666 0x21642f04009800a)) (q (w 0x25620f81010172 0x25e08088590171 0x175c01d802902dd 0x13443388555012e) (w 0x11ac199841f012a 0x24018800507fe 0x202002c1010172 0x25c07940098efa))) (q (q (w 0x15da002c189000a 0x542d080a5050a 0x91c048887310e2 0xd94001803b04a6) (w 0x24299841f0722 0x199426885550c3e 0x62412c83330ce2 0x11ac20980050852)) (q (w 0x2e2001c1010172 0x40400188890e26 0x61c3814003800a 0x84a002c22b09ce) (w 0xd8c32b400984ca 0x2ac35840158c8e 0xee42881848053 0xea040c8630dae)))))) (q (q (q (q (q (w 0x13d201dc49b03c6 0x78c0404095846a 0xf2c2e54081842a 0x31c112860e812f) (w 0x194c25186e70b52 0x21f4388866c8143 0x194c05086430946 0x3ec1c340a18e2e)) (q (w 0x205c35e816c814b 0xc34240c5826a 0x19dc06e41018142 0x3760808661077e) (w 0x38e36a82b701c5 0xac177838b0a7d 0x6cc1ef868d07ba 0xccc316867706c2))) (q (q (w 0xae04d81010cc2 0x30c07082b51065 0xac1de83b905a2 0x18b433b80e30136) (w 0xae08086610666 0x2042040c48b0101 0x116c366877707a6 0x1fbc0e8833b0e76)) (q (w 0x46c2c5819304c6 0x1a1408086610056 0x1b5415787048057 0x1a2406e81010cc2) (w 0x64c342402b8056 0x105442c85de8137 0x17e2061c6850cda 0x89c0e58145045e)))) (q (q (q (w 0x177c316827904fa 0xefc07a82490dbe 0x183c06181010cc2 0x30e344809b0e26) (w 0x21dc2fc842b02e9 0x16a404880a30162 0x26a051c60f0056 0x54204dc0a3039e)) (q (w 0x28e100856701aa 0x28c010801704b1 0x33c0f286b48043 0x16a4342809b0042) (w 0x16a2010c0c30056 0x404010802b0d22 0x16a41a0884c8137 0x8608080210056))) (q (q (w 0x4dc0b187850325 0x8428f80d100ae 0x80404d88330542 0x1a14061802b0b52) (w 0x1ad404084ca8043 0x12f406981ff04de 0x16a434280210c1e 0x1a1407980c30056)) (q (w 0xae20b866c8043 0x177c015872b0041 0xae155815e8043 0x20606383bf0e85) (w 0x1e4a010c2310041 0x12240c5409b890a 0x190c01086528147 0xcd419b85c48187))))) (q (q (q (q (w 0x171a067c34b068e 0x35617c85f7083e 0x122c24d88850075 0x60a06ec153097e) (w 0x112c27e824909da 0xfbc0a984bf0806 0x36c00385f909a2 0xcac06a85f501ba)) (q (w 0x21206ec5eb0bf6 0xbe42fb81650402 0x5c09b862e810b 0x2142e380dd0b26) (w 0x14c401d887a81bb 0x171c06e855f0c32 0xee17c85f7010a 0x4a00bc131002d))) (q (q (w 0x11a425381310f3e 0x122c24d81e50c4e 0x12fc1ff83490032 0x4e0a9803b09f2) (w 0x63c02d801b0a6d 0x5c0b68543038a 0x210401e84870262 0x4e01d801302a6)) (q (w 0xbe42fb81811141 0x672009c0130076 0x10f41fb8131003e 0xf6c16a84e4802f) (w 0x4c4384019872a 0x1a7a009c2f90bee 0xcec01f401b8482 0x11c41c6851c8077)))) (q (q (q (w 0x9343cc844b0ade 0xc4407a846b09a2 0x17942f8830f062a 0x17e42098381039e) (w 0x4c2f185eb0b7e 0x17dc43880d50bda 0x3d4438403f85f2 0xbe42fb80130bc6)) (q (w 0x1cea02dc5ed0bd6 0xbb40e7854b006a 0x643cc838d0ade 0xfc02d824d085e) (w 0x104c25783ef10a2 0x17a41c0846b10e2 0xefc2fc84d10e4e 0x17942f885eb0b7e))) (q (q (w 0x17dc2f680130bc6 0x35200cc0d505f2 0x6600c85fb108e 0xd62f480030bd5) (w 0x6417c85f706d6 0x6419d839c807f 0xc741e683e680b7 0x110441440858032)) (q (w 0x114c25b884308e6 0x6418087b10672 0xd42fd805b010a 0x16e17c85f70032) (w 0x171c0e786a90be5 0xbe42fb8019083e 0x151c04886dc810b 0x12dc2bf80690092))))))) (q (q (q (q (q (q (w 0xe8442883e70652 0x17ac00185e9095e 0xfbc04280130bc6 0x171c0e786a910e2) (w 0x6417c85f7083e 0x4c1d680188027 0x13a4113869e8093 0x16c02485f909a2)) (q (w 0x17ca009c0130712 0x6401f804507d6 0x17dc01a80130b26 0x4e1c0801905f2) (w 0x205c00940198e72 0xfe11d8012806b 0x159a022c2d705b1 0x3140ba8033080a))) (q (q (w 0x4d440b86bd017e 0x2b43ef404989e2 0x2161f7821e80b7 0x31625d84df0a11) (w 0x12cc3d1835303e9 0x3761d1876c81ab 0x38e08287fb0e75 0x29207ac25f0e75)) (q (w 0x8a412840a58796 0x4163d785a28203 0x44e08a830b0221 0x191208fc56109dd) (w 0x18f20a2c6550006 0x18e20a8c7e90006 0x4a0afc6490006 0x1cec3ce41638fda)))) (q (q (q (w 0x3ca0b7c1c10396 0x191a024c0c30092 0x66445140f382e2 0x4620b8c19107ea) (w 0x114415581b7007a 0x28433041738f12 0x3161e480c48143 0x5e605d81670b85)) (q (w 0x820bdc25b1019 0xac20c0c1890e92 0xe0c083409d813a 0x42e1dc810a8307) (w 0x61e00980bd0fe9 0x32e06582a706cd 0x33a0c5c2f30b69 0x48c09080010f52))) (q (q (w 0x610080871046 0x1a5a043c45f1075 0x9c408b40cf867a 0x184416411780de) (w 0xfc2030c117020e 0x71a083c49d069e 0x4a090c011001e 0xe84015412383ee)) (q (w 0xa2015c3ef0016 0x8e400940298752 0x176c39584d88323 0x8e43bc4193894a) (w 0x67644d80f08333 0x89c11c84f70025 0x6de0e587d48357 0x64c2ee84a50df5))))) (q (q (q (q (w 0x121424b835a8327 0x71e39d8856838b 0x1a20ecc4850b1d 0xb0406e8479047a) (w 0x2f605e801283b7 0x78e1d8829906ad 0x4a058c0b10025 0x12bc22741e183c2)) (q (w 0x7ae121801283cb 0x4a097c12f0025 0x7ec00941f78d26 0x7e60fc801283f7) (w 0x4a0ffc22f0025 0x7f400940b7816e 0x7d60fa801283fb 0x4a102c4b10025))) (q (q (w 0x12cc00940ad815a 0x7760ee80128427 0x4a0efc1df0025 0x4e40094135826a) (w 0x4f609e80128273 0x4a09fc1e9027d 0x1e8c009421f8992 0x8be3d28012844b)) (q (w 0x4a11ac77b0025 0x3ac00941038206 0x8e635b801281d7 0x4a11dc82d0025) (w 0x1f040094243902a 0x9463538012848f 0x4a045c08b0025 0xb3400942539122)))) (q (q (q (w 0x916122801284b3 0x1a05fc0bf0025 0x1a8c009400783d2 0x236046801283d3) (w 0x4a110c2210025 0x2a400940898112 0x97e13380128153 0x4a04dc09b0025)) (q (w 0x12400940a38146 0x35606a80128093 0x4a02dc05b0025 0x1840094085810a) (w 0x41e083801280c3 0x4a133c7cf0025 0x6640094237846e 0x190439586388027))) (q (q (w 0xeb425481428333 0x2c4045426b8482 0x145422684d684df 0x4b4240852b024a) (w 0x13a40cf809f0686 0x89c39d87370e06 0xeec00284d103ae 0x5941378847028a)) (q (w 0x18d413580c30c06 0x1294327409f8c96 0x1aaa04fc09f024b 0x15ec0e7827b002e) (w 0x27c2ce84f7044e 0x22a00bc6350c06 0x8941fd408b8122 0x10c41498205026a)))))) (q (q (q (q (q (w 0xf12096c70b0696 0x134427e821905ea 0x9d401a86bc833f 0xe3c1cb819f0492) (w 0x51404581ab025a 0x27c2ce80170486 0x30c30b864b07b2 0x151431a860304d6)) (q (w 0x1064389864e802f 0xec40904017802e 0x92c09540358746 0x643c1823a8117) (w 0x30e11783f8813f 0x18603081170031 0xedc1df88350c89 0x184c31d85530366))) (q (q (w 0x12b4021411784aa 0x184c07081170a5e 0x18d4063810b0b9e 0x1bc28281b881c3) (w 0x98c39d83b708b6 0x42e0e787d5106a 0x104c08bc20b0c71 0x46c2c2810b0c8a)) (q (w 0x173c31a80c701c2 0x1fdc0a3811681c3 0x38431a83bf018e 0x1fdc0a4836681c3) (w 0xe7c18e863c8217 0xedc1f2859707d2 0xd8c1ba86390216 0x130431a80c701b6)))) (q (q (q (w 0xc1208bc0e10c6e 0xa9c40f412b88d6 0x1d3c1f48043008a 0x24c1048539078e) (w 0xf040eb8083000a 0x93412583b70786 0x18e40cb810b048e 0x18dc2e783750826)) (q (w 0x4ac31f80e1022e 0x36c309863b018e 0x10e26884c10c6a 0x7ea010c1890041) (w 0x5b2022c4830926 0x1942041c17510aa 0x24e05b82510ed6 0x106c32781c10a95))) (q (q (w 0x4e40ef81850126 0x2dc25781f503f2 0x24e0c882390ba2 0x194205bc1d503f5) (w 0x6b404140e18e36 0x1cac0e786df0c66 0x20e32880e10972 0x1924041840f0c9d)) (q (w 0x492041c6510e56 0x1cac32485d10822 0x1be2041c0830ca2 0x1ffa070c1a3034a) (w 0x7d409e857106e2 0x2c40fb819103c2 0x24c00b82050982 0xbdc08f40938106))))) (q (q (q (q (w 0xfec0cd8026822f 0x123c3f5411f8276 0x4ae1df8132824b 0x412096c13903f9) (w 0x38427e410581a6 0x7c171818281c3 0x7d409c885a803f 0x86a09dc0b10322)) (q (w 0x1a54328414789a6 0x173439588128293 0x65e17f872e8307 0x82070c24d01c1) (w 0xb04197419b8e4e 0x1d34274419f858e 0x1a141c981988347 0x101a0d2c3ff0e56))) (q (q (w 0x180a0d5c4031126 0x6b630286010006 0x64a03bc11300ed 0x20c3944113826a) (w 0x12840f783b30982 0x4d625082410286 0x7ea0a1c1750325 0x12640fc417583c2)) (q (w 0x1e9c13b41b3890a 0x64a0e0c257030a 0xfb40c9405180a2 0x103c30541ef83ae) (w 0x1eec3958607094a 0x103c32e41f786de 0x195c302871303f3 0x4120fbc72b03ee)))) (q (q (q (w 0x19ba082c5810f9a 0x130c39581050c9a 0x160430841058726 0x130c39581050c0e) (w 0x7f6252860a820b 0xefc0fe87131151 0xccc39581050f6a 0x7ba082c1f70986)) (q (w 0xa5c2a980c90462 0xee41de8895052a 0x4ec06d80310d16 0x130c356867b0666) (w 0x19ba018c393020a 0x130c39580310e4e 0x12943414031820a 0x41426180310336))) (q (q (w 0x195c25281f88063 0x20c37380310e56 0x8404140318982 0x1eca018c4c10062) (w 0x105c0c98851039e 0x18fc38d84a3091e 0x32601884c10332 0x1c6c25a85810c89)) (q (w 0x130404180c90332 0xc601886e70c6e 0x60a064c1a30e6d 0x11fc01841058466) (w 0x103c20c866a8063 0x159c18483128307 0x159c165854e8333 0x6660cc82c5057e)))))))))) (q (q (q (q (q (w 0x79207fc1e701fd 0x84c13341a3857a 0x79e102823683cb 0x30a083c213020d) (w 0x80c01040c3840a 0x7de245822283df 0x38a0fcc4230add 0x12ec0d540e381ea)) (q (w 0x416257810481eb 0x64a0d5c1c30325 0x6ec0c9412f825e 0x70e0e681928377) (w 0x64a0e6c1cf0325 0x6f40c9416982d2 0x16602c8192837b 0x64a02bc0570325))) (q (q (w 0x13c0c9405580aa 0x52e0a58192809f 0x64a0a6c14d0325 0x5540c9414f829e) (w 0x54e0a9819282ab 0x64a098c1310325 0x5ac0c94137826e 0x5b60b6819282d7)) (q (w 0x4fa0b0c16502c1 0x5940e9413f82ca 0x1760b2805c8327 0xe240b2c70b0ad1) (w 0x81408983f8839f 0x80e113854a83a7 0xfe409fc195027d 0xfca0cac4a30a32)))) (q (q (q (w 0x101a09fc3f9027e 0x12bc1fc420b82a6 0x89613281a68447 0x44c33a87310df1) (w 0x8c60b48141024e 0x8c42ba814b0449 0x45a0a5c1690262 0x734365411784ba)) (q (w 0x80c275819882d3 0x734059835d0712 0xfcc0988431051e 0xa2c18984af0446) (w 0x12bc09f42038522 0x4ec10182910516 0x5963c281648407 0x15d4105c4bf0415))) (q (q (w 0x1e142b483bf03de 0xe4c2b884130aee 0x80c2b282910332 0x7be189841f051a) (w 0xb140f781510b31 0x54610182bf0596 0x5460a880310c55 0x92412d86210ae9)) (q (w 0x7be2b881510af2 0xfe2101c13f0399 0x9ec11381f3024e 0xa2c0f784af0406) (w 0xd720f9c3130522 0x24414584af051e 0x7320f9c3a903e6 0xc4c113827b083e))))) (q (q (q (q (w 0x12bc1fd41ef83de 0x217c27581270862 0x664148828b03de 0xddc147835483df) (w 0x13040a8828b095e 0x7be0f7838903e6 0xc4c39087130ae9 0x15dc15281510af2)) (q (w 0x1c72101c5710e56 0x18ac1018569096a 0x7cc2cc815103de 0x15d401284f683df) (w 0x7bc2b281cd0572 0x9618981510af2 0x15e400181810b31 0x7bc2b2857102a2))) (q (q (w 0x18ac0ca80248303 0x96148828b0302 0x5442bc83630ba9 0xa2c0e9872b0aee) (w 0x15c431580250522 0x15dc14681648303 0x74c1f984150862 0xa441458313040a)) (q (w 0xc2cc8393004a 0x5960cc85710302 0x940b281630ac9 0xd743c281ce832b) (w 0x1ff4218828f051a 0xd8c20485770122 0x84c0e981950aea 0x942b881650aca)))) (w 0xa2c14881510af2 0xa8c1990626 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,20771662150585075091130328788819681286),(1,123703179010133),(2,572025875844210733),(3,1139537709519003701),(4,1107986125593870502),(6,119860593524869),(7,119860593524871),(8,119860593524883),(9,16778747956),(10,8486511133003174191129),(11,123709286195286),(12,12685000756),(13,2072817),(15,76170591772478738989023380),(16,8322211925),(17,1099002568120762517),(18,80273342496821),(20,1099002018633785491),(21,9076838532890836254853),(22,9150544435592261845112),(24,2039961),(26,131956228137166),(28,13826056335),(29,17114734823),(31,16980090932),(33,64077754475586547997925401),(34,135800693096500),(35,1076480171736342663),(36,138546787590196),(37,116004785676310),(38,84122572824711),(39,79723788034088),(40,84121834545192),(41,84122707042437),(42,79723788017704),(43,84121834528808),(44,84122371432488),(45,9298118361792853803060),(46,684622468900487209),(48,9408839361381476212788),(51,74961518311344329976873080),(57,1108012517094187151),(58,140201625510042),(59,855775748757307536),(60,932341889620869256),(61,936845489248239751),(64,38387195238940656766623769),(65,10268639318),(66,132506654711860),(67,1148544913673674942),(68,1017926228882333748),(69,21103644531930654356122563617545666566),(70,12819292212),(73,10268360756),(74,1139548160517644462),(75,123709756735701),(76,15089733919008555704326),(77,137999716352052),(78,391859900382388246),(79,9408830365177337749556),(80,138555176222816),(81,116009483796532),(82,137454054760658),(84,131951395651636),(86,117107988783156),(87,74961518230260843644379256),(88,10268876852),(91,1098968478964416563),(92,1144046254868324437),(93,990909028627521669),(94,14295408692),(95,14295277620),(97,107763146588212),(98,1148544913673773246),(100,4949442797771026957728874957824053),(101,51682885427207),(103,1098998720098902164),(106,977398229745565748),(107,127005875388551),(110,120410818969748),(111,9335169515514951745656),(112,572024226576769071),(113,103913916342413),(117,120956615032884),(121,139103254290528),(122,1148544913740447878),(127,16980074643),(128,68725651234869),(129,1121499673254854708),(130,557138912105542943020329926758),(131,8744716073670656098356),(133,8522967770889374326806),(135,1004423673317326988),(137,11073388584),(139,9408947495606792192183),(143,73752813807614341028053125),(144,131956026753228),(145,17114800180),(146,1148548762098712766),(148,562979093835259945),(149,572017632325853206),(150,9002857882568352759860),(151,95118829191208),(152,11611185192),(153,572017632124526614),(154,16980582486),(155,11074052136),(156,11611185204),(157,1253428),(158,11074052148),(159,9003029029247045247017),(161,96768030212136),(162,1144038014638342265),(163,140204713115768),(164,1116958685198532630),(165,6161955694830848868392),(166,96218475716648),(167,127005338427432),(168,9798992004),(169,127005875298344),(170,127004801294376),(174,9408879933364500881543),(175,1035951623581409382),(176,1035923583015108649),(177,14295687220),(179,120960574783635),(180,17114734632),(181,91820295004200),(182,96768164659240),(183,132505916547220),(184,1099002565503434900),(185,9372026984761560514759),(186,1098968478965194804),(187,138554573168781),(188,8117526762516657520753),(189,12282282119),(190,20937491084450417059085756914458632214),(192,80273342496888),(193,16644882545),(194,12483674284),(195,14295531572),(196,16979255381),(197,21103786607841244490623569241645178924),(200,1548340),(201,8855234388183684874281),(203,1108012517094465743),(205,572010484829167671),(206,65287639575434805530558517),(207,131956093886608),(208,69825095983126),(209,1085494518420775117),(210,9298199461219823001693),(211,12752126126),(212,33854018585804027250196524),(213,11879686184),(214,954863184681631798),(216,76775866424604137023455430),(217,138001326964788),(219,140203907317946),(221,11879702568),(222,132503030849576),(224,9408965512751262154924),(225,11879456808),(226,1130522268021588116),(227,2089134),(228,97316846575758),(229,16174760113),(230,16174686248),(233,124257967702056),(236,1130524467044843668),(237,986405426315788420),(238,12282388532),(239,12550823988),(240,12013690932),(241,118761551667348),(242,990910679573217332),(243,11946795060),(244,1080994216388567092),(245,12684992564),(246,12282282137),(250,103365100077108),(251,972894631259308211),(252,277332120254960645426268094510),(253,1098976176620339252),(254,12214730806),(255,12685107252),(258,2007092),(261,1040455772025577512),(262,140204712976573),(263,9408979024652004925560),(264,104465886920854),(268,69827377741886),(269,139104865648760),(270,1148557009576927463),(271,1121531562246217780),(272,8855455086004157857844),(278,140203907317905),(279,124805576818740),(282,1187892),(285,140199410892852),(290,16980287540),(295,1139529467276435661),(297,95668518723636),(298,53332153065494),(300,135803914453044),(303,846758102799622196),(304,17114833079),(306,12819292332),(308,140202632241302),(309,2072801),(310,16980517041),(313,119861063303365),(319,76775866424604137023193254),(320,139104395944149),(323,77078245453459833969107097),(324,1148557009576632508),(327,116008275722372),(335,116561924366468),(341,13826056326),(345,51682885427219),(348,2039991),(349,15053020595190753755202),(356,1013430327178862800),(361,136349642727448),(365,170161456337575601869779096912309474443270),(366,3579060193706555678737),(368,77078356169943726322843768),(372,69827377741871),(377,69826572378191),(382,8117540287059971874949),(385,1148557009711145149),(390,631424986976148929156377723030),(393,131951194325124),(397,508960090515251217),(403,1085480221950484616),(406,463901001746030614),(413,17114734799),(427,990910679573102740),(431,9261364524272049627284),(433,463918594066292761),(434,47834259185671),(446,69822218338743175975985174),(460,262472305979671137239970709570),(461,130857387475110),(467,7748474768760792842387),(471,609136323133165828765366542398),(490,9076838540037728886919),(496,140204243296478),(501,1085491219751674061),(502,463901001544704022),(510,131401304367238),(512,122058542899342),(516,391843406902665236),(517,9113790571682171748500),(534,122058542735495),(535,572010485164728400),(537,563017031214661709),(538,563017031214342189),(543,1139544862318362798),(548,1135039063399170220),(562,1148555360443424943),(563,391858251249393671),(566,508960090381033489),(591,140202833830071),(594,241),(609,2089209),(610,53327991848977),(614,51682885623830),(630,1040435979809603719),(632,16980287609),(633,1130507972356915350),(637,17114554581),(640,1108016365720846542),(643,436871705521209361),(645,140203706269886),(646,108313439240333),(649,12617965744),(651,135802438254779),(653,1819512527466643500),(656,2089185),(660,3318049),(666,3910993502292410744876),(672,136355548954727),(675,391843405828882440),(676,1116993323036344440),(678,1540279),(683,1148555359436914863),(684,1008890439305035872),(704,572019281996030039),(705,132506990534832),(716,1008886589873487968),(726,1499197),(727,9408956502255955804280),(729,1040435979809554582),(730,2576128490155799620174094440783916),(731,1116976830227726456),(734,9187591007088241090585),(736,123709958062293),(742,1117012568181407864),(745,136355548954665),(748,9298258023415256064196),(767,76775275615304244483399705),(782,17114800341),(784,391847256133115929),(785,140202632208537),(789,1116972980930379896),(806,572019281593335895),(813,4612100396326377136153),(819,563003286044237904),(824,572025877991931983),(828,14295687315),(830,846773495492747358),(842,56631157776406),(844,1148557008704356559),(846,69825297080375),(848,423386197889835033),(850,414379000178581529),(853,1564844),(858,140200014921878),(860,1148550411634589886),(863,30240126828564),(865,139104395952316),(866,139104663568468),(868,572025878663061566),(869,2089136),(872,1139529467276443796),(876,17114800372),(881,12282355865),(884,9372062950879570657340),(886,134155586904269),(887,16712122584),(888,102266125279367),(889,9371954905175142088846),(891,121502545199184),(894,9298258023415256023236),(896,91812912316438),(897,32989040255012),(900,104466222629009),(902,62128917299292),(903,122603130593372),(906,137997098647612),(907,16711950549),(909,2040054),(911,140204578291884),(914,176),(916,136904231780504),(917,2040039),(923,32989040254996),(925,1548462),(926,139105000063189),(928,139103388934308),(930,391858252256043033),(937,124259109470341),(941,563000534983155732),(943,120960776315013),(947,1148553160883421371),(948,72543814246061062355009672),(966,118761551241366),(971,16980517047),(972,572025879535558743),(973,1126004373065261234),(981,9150620954450769625110),(984,140203907670193),(993,1148549861274386582),(995,1116994974048518160),(996,47832917008403),(997,1148555360108077246),(1002,17114300592),(1004,140204511576247),(1008,105011884277854),(1009,16108011561),(1011,1117016417612955768),(1016,8154384215269987958924),(1022,134156258173124),(1027,572013784035156053),(1031,423386199232012313),(1037,1012661249408333507039676768277),(1041,549493036112338997),(1042,131953610137654),(1045,1135039063399170237),(1047,1085491220154384529),(1052,139105000104156),(1055,17114833069),(1061,563017029805056045),(1065,4685909891720541560857),(1069,1540268),(1070,9150661540731674001528),(1072,3911169165218134999084),(1078,9150620954450769649686),(1084,16980099246),(1089,1116976830361927800),(1091,9150598490336890331256),(1093,1148554259388268664),(1099,463918596079673369),(1100,9408956494009484279928),(1106,127005875339414)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2613087,get4 s2613087 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2613087 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x3ca021c0430c85 0xc42d0416584d6 0x73423b41958e56 0x107c0ccc3230876) (w 0x12fc0a98008839f 0x1afc0f8882503aa 0xa3c06b88248013 0x89c24e833f0e06)) (q (w 0x24048810d06ba 0x5dc2238127026e 0xfbc1f983f903a6 0x107c0e7866909e2) (w 0xe9414c84130832 0xa843a24009895e 0x118427681b10c1a 0x14040c0873b036a))) (q (q (w 0x1274198833f021a 0xaf4048835d0922 0xdac2d383a50ca2 0x4dc1f9844302ee) (w 0xa6425783ef07f2 0xb040d1867f083a 0x16ca06bc3690012 0x82c13282ab007a)) (q (w 0x183406b86be807b 0x49c22382bd007a 0x19fc20e83f90226 0xfbc1f982c10346) (w 0x241b48299095e 0x105c0cc867e81af 0x2406b866b0306 0x741fd400986d2)))) (q (q (q (w 0xc021401d85d6 0x35e08981868087 0x85c124849b075d 0x54c1be80c10422) (w 0x3340a84127897e 0x3f41d340cd81a2 0x7409e802681fb 0xfbc09b8752803b)) (q (w 0x3e43788180804f 0x45608a811901ee 0x4de01884130cbd 0x4dc32b815303d9) (w 0x666018865f083e 0x92c11487c905b5 0x68e0eb84d10d3a 0x6d6018841f0cbd))) (q (q (w 0x1aac0c280730221 0x3f404781710926 0x1442cc833f01ee 0x9c2ac80b301d2) (w 0x4dc32b83ef036a 0x218207ec637095e 0x38423388230346 0xccc338813b000a)) (q (w 0x134432c861b01fa 0x19840cc8605026e 0x16018865f01e6 0x197a070c1370cad) (w 0xec32e80310832 0x16002866301c2 0xcc0c2812f0285 0x98c35c403b829a))))) (q (q (q (q (w 0x11840d5818481c3 0x1424285827b09c2 0x19b41b1860e81e7 0x21c062812081fb) (w 0xee01d816c818b 0x44007800d02a1 0x3e04b83cf001b 0x12a4222813107e9)) (q (w 0x14402b80248023 0x160028646804b 0x1f4031806d0241 0xc7c090405180f6) (w 0xff2028c051064a 0x1c4006406d81a2 0x1b2c0dd81c680e3 0x25e0e1827480f7))) (q (q (w 0x7d2068c0050b3d 0xfe401182e51056 0xfbc089820507ea 0xb940f481f48223) (w 0x8141fa83f90046 0x582090c3ef0226 0x13cc08c842d035e 0x4b2097c28701a6)) (q (w 0x97a096c20503d6 0x1ea054c1910152 0x3ec0304131883e 0x4ec2ca406187a6) (w 0x13c02a831281f7 0x15626780c8809f 0x1c6193807100f9 0x125422e86ed0019)))) (q (q (q (w 0x168203ec47708de 0x17c0c040c9881e 0x146027807900a2 0x14403f80630019) (w 0x1f2027c04f110e 0x20e426d88390872 0x422028c43f039a 0x2ac07b816701c6)) (q (w 0x18e236858880bf 0x37a02fc05f02a1 0x73402884390b06 0x1cec42d40518956) (w 0x1e639281bb0356 0x13602680530c55 0x1bc0dc844b0265 0x70c13d873b029e))) (q (q (w 0x864124831b0b12 0x160433583bf018e 0x1832029c67f0ca2 0x1c3428053024e) (w 0x19fc2c083bf0cd6 0x14e2d386510d0e 0x65c28081730361 0x18ac39d816680fb)) (q (w 0xbec1cd8155029e 0x9ca03fc02705fe 0x1f403f848d014a 0x1f9c1a683ef07ce) (w 0xfbc25780090dfa 0xe241ba818304d6 0x1fe33f80530cbe 0xcbc02382fb0735)))))) (q (q (q (q (q (w 0xfbc2ec86ed033e 0xf8c1db810a808f 0xa418980c7008e 0x1f2023c75f095e) (w 0xb2419e80a5091a 0x11c0e1804f0796 0xa41f7831302aa 0xe24257875f0306)) (q (w 0x19fc343865f04d6 0x27432040298ca2 0x1fc32880c70052 0xf2014c0530b4e) (w 0x9fc201817f08c6 0xf61f784bf02a6 0xa4306867f0306 0x19ac2c0865e8053))) (q (q (w 0x1e328800704d6 0x1732014c5d30051 0x1a12023c1050012 0x1e343867f000e) (w 0xf430680c70215 0x13a2027c6870ca2 0x1a1c00384d10052 0xf0c2da862080a7)) (q (w 0xf4306804f0456 0x19443398629083a 0x169c33586870cfe 0x10ca027c053000e) (w 0xa433f868709a2 0x1902027c04f000e 0x31c0d040538d4a 0x864174853480fb)))) (q (q (q (w 0x404425807d0782 0x134401485a70ce6 0x19440278687000e 0x1c1ff8182800f) (w 0x51c34240078cfe 0x118439d4029800e 0x13e25d80f30a16 0x13a023c497008d)) (q (w 0x19fc1db841d04c6 0x95415d404f8cd6 0x31c39b80cb0132 0x169c30686730c52) (w 0x13341cc407d8ca2 0x183406386730c52 0x169c1a0807d0ca2 0x31412486a080fb))) (q (q (w 0x1f416783950cbe 0x19ac0148007009e 0x13e32885a70c1a 0x8ac06381d702f9) (w 0x1c27c86510ce6 0x13c03ec60d0b4e 0x9cc0fb404f8052 0xc4c0ae84ed0b9a)) (q (w 0xfbc3af84fb0cf2 0x9741c483d906ee 0x242d7407f800e 0x1fc04cc65f018a) (w 0x9ea03fc00704ba 0x5e403585490392 0x1ae12e867f0176 0x13e335807f009d))))) (q (q (q (q (w 0x24404ec00903c5 0x1944407860c8157 0x13c1bc837b00fe 0x197a027c66b0b4e) (w 0x13c1ba81a50b5e 0x1c335802909c6 0x98c00480c4809f 0x11c3ec407f8b82)) (q (w 0x2ee242835e808f 0x117c08682e70b99 0x2ec2ab850f0e76 0x13ec13184bb06ae) (w 0x121424b80548197 0x32c01a845f0a1e 0xedc30684bb0122 0xc5c1ed875b04c6))) (q (q (w 0x1c33f865f06ee 0x156027866b0052 0x1fc44c80ab0eb5 0x19ac014800700aa) (w 0x196c3204055809e 0x169c027802900aa 0x15403e802880ab 0x7140ae802c80ab)) (q (w 0xd422f850f024a 0x1d6c04886790196 0x1c12e84bb06ee 0x21c023402d876e) (w 0x974335802d093e 0x1c22016c3b7000e 0x1ac01a845f0ece 0x197c031825d0976)))) (q (q (q (w 0xedc2d380070cfe 0x242e04047844e 0xedc0168047018a 0x26003825d0cd6) (w 0x97404c870d0cfd 0x14c3358009000e 0xa42d3865100aa 0x1e2528541009e)) (q (w 0x11bc23b824f10b9 0x6ec43c40098502 0xc4a014c6cb04c6 0x53c0aa818501fe) (w 0x9c1f7839b0e82 0x220c0b580e8805b 0x11e013802d0736 0xe6c05381550295))) (q (q (w 0xb6013802d008e 0x86c016844b0255 0x160433580070d0a 0xe2016c67f0ca2) (w 0xb401cc6f3060e 0xfbc44180110d56 0x160433583d9004e 0x1a1410d80290d0e)) (q (w 0x4633f8651000e 0x81c159808b0e05 0x19441df81d7054e 0xefc1b386290ce6) (w 0x83413c402d8ca2 0x19ac016868704c6 0x4434281d707da 0x9d40c780948023))))))) (q (q (q (q (q (q (w 0x56410a823f0932 0x160433584bf114a 0x34c12d86870422 0x1944008860d04c2) (w 0x19fc342821b000e 0x3c405a88828023 0x14410d402d81de 0x115c1a8843e808f)) (q (w 0x10e43fe846f0012 0x86c34a866b04da 0x2632883bf0ca2 0x13e25e8303022d) (w 0x13c028c32d0c19 0x24343821d0cd6 0x843628011008e 0x1ca004c6510d0a))) (q (q (w 0x4625d8557092a 0xd74084823d0a19 0x13e07b833f02ce 0x199c1ca84350315) (w 0xefc26882190e1a 0x12c1ae4053862e 0x1c54287404b8532 0x1832031c4bb00ab)) (q (w 0x1a1c339862900a6 0x1b8c39d40538ca2 0x1c029806b8a9a 0x4bc02840538cfe) (w 0x612039c0070cd6 0x12742ab873b0f36 0x1f6131835d03b2 0xe2401a845f00c5)))) (q (q (q (w 0x220c14e811f00fa 0xfbc05984af01d2 0x18e003826300e6 0x18c1b881a50339) (w 0x1c131807309c6 0x432031c3d900a6 0x1cec0d38185031a 0x39c08c82690022)) (q (w 0x4605982630196 0xe2401a845f00a9 0x4625d82630022 0x3942db802f0231) (w 0x183440d875a805f 0xaec01780ed01a6 0x6941998345052a 0x18c008864106e2))) (q (q (w 0xedc1dc83bd00e6 0x194427186730c52 0x14c131800707b2 0x220a017c00900f2) (w 0x3a4445810f00ca 0xd6003805300c6 0x98c003801100e5 0x12bc025401180a6)) (q (w 0xd4008888b0ca2 0xe241c986410166 0x19fc003802f0e1a 0x46004807900a6) (w 0x1a1a017c3930dd1 0xd61db83bf01c2 0xd9c17881290351 0x864126824b0256))))) (q (q (q (q (w 0x188c028404b83ae 0xefc01a86870cd6 0xd60038651076e 0x19aa025c6950095) (w 0x69c0ac8051882e 0x1dc07c81cb00a7 0x96c33c8211009a 0x2cc025860d01a6)) (q (w 0x1c343802f0c82 0xbe328803508d6 0x1b2c0a487b10cd5 0x1e40088035005e) (w 0xa434240098012 0xa601280e88023 0x3dc047848b009d 0x3a40128059067e))) (q (q (w 0xe241c986410166 0x107403c4025800e 0xd637b8358805f 0x12e41f820f0f85) (w 0x13fc12681f90f31 0xefc235862905da 0xaa026c4d10ca2 0xae257829d0816)) (q (w 0xac09f81db04e5 0x19fa027c3ef095e 0x17c027402f805e 0x1341cd80330056) (w 0x105c33582010182 0x19440cd86410166 0xe40d38457000e 0xe341ec84170cd6)))) (q (q (q (w 0x3a41c4816f072a 0x190400d86850166 0x194406086870336 0x13441df87e1000e) (w 0x1944343801b0d0a 0x1a1434384d109d2 0x1ec4028402b8036 0xae01586cb0073)) (q (w 0x842026c7970d09 0x2cc12d816f00a6 0x1341c483930c82 0x1e4017802b0c1a) (w 0x13a400380090182 0x1834343804d09a2 0x2403c802f0056 0x12643e58050809b))) (q (q (w 0x183402686b504ba 0x24060802f0056 0x220c08a400980f2 0xf5c03385cd00ca) (w 0x18a412485b505da 0x86408686870ce6 0xefc1c4838d072a 0x1c05980dd0456)) (q (w 0xf640cd8641044e 0x10ba015c6510d0e 0x4741ee402f8632 0x93428d8529005e) (w 0x1a1c1df86730432 0x1a14114822b0056 0x59c44180288057 0xe2401380070166)))))) (q (q (q (q (q (w 0x66c3208009044e 0x194433f85810cd6 0x1a1c33f864d0d0e 0x73433e40278ca2) (w 0x1a141df8009044e 0x19443438027008e 0x160401e866a804f 0xa632886870cfe)) (q (w 0x183401481cd0a25 0x10740048227004e 0x6c01540278cfe 0x2400380db004e) (w 0x16b4004401b8ca2 0x1ca00dc01b0c1a 0x222c34c804b0182 0xa24008821b04c6))) (q (q (w 0xb8432880210d8a 0x1a1410d8009044e 0x86c170833b0036 0x6c00482270d0a) (w 0xe2405780248023 0x960038009044e 0x9a4287806d0801 0x3e428b80250e1e)) (q (w 0x6ec0d5871f030a 0x89c1318275012e 0x1c00480110036 0xf82008c5d30cfe) (w 0xedc13181b70a2e 0x5a401c87d4804b 0x24113801b0022 0xbcc20780008013)))) (q (q (q (w 0x6199836509a2 0x197c003836b0f19 0x432040118012 0x9ac34280110003) (w 0x1944004865f0c1a 0x1484343867f0ce6 0xb2008c0090cbe 0x1c1b583a905fa)) (q (w 0x220c00080090cbe 0x1c30686510ce6 0x2432f826b0d0a 0x429086868003) (w 0x2432f80110cfe 0x6003806b094a 0x166a003c0310b55 0x20c2ce40098062))) (q (q (w 0x6e01885a48023 0x1e2013c1350ca5 0x6000872b0fc6 0xa639584110cad) (w 0x3a000c4a50001 0xda41d483e507d6 0xae0988644801f 0x603c841f0001)) (q (w 0x5d40a8402d8276 0x5b40a1803300b6 0x44c10281cd017e 0x406b402f8002) (w 0x91400080488063 0x41c1ab40398002 0x2f401f86d10e7a 0x2f405d80010766))))) (q (q (q (q (w 0x9ac1bb80010766 0xe601c802d0d0a 0x130c34085810d11 0x19b40508027005e) (w 0x3f2017c0390e56 0x16a4017872b0572 0x91401c8027005a 0x24c2ce40278002)) (q (w 0x4ec169402f8002 0x1d4a01cc0010062 0x7ea01ec001027a 0x2da01fc1e1015a) (w 0x5042a382090122 0x7340a1816d0082 0x40638113040a 0xfe000803e8083))) (q (q (w 0x1944023c41f0061 0xcc154839a8093 0xc84038403380ba 0x31c262858903a2) (w 0xfbc22a803d0066 0x3401883630cd6 0xddc0f18205019e 0xe406d804907b2)) (q (w 0xce00080bd008e 0x125c13d80130f8d 0x131401a82490322 0x31c10283bf0d92) (w 0x36c1ec8377017a 0x9c019867f062e 0x402380490072 0x1d407b82208027)))) (q (q (q (w 0x1264096823b07aa 0x117c44582630a1e 0xcc00986870976 0xddc0f180cf001a) (w 0xfbc06d820507b2 0xe402483630cd6 0x405e80470062 0xe1422a800c8027)) (q (w 0x744194882f08ea 0x644075810d00d2 0x19ac1f78085007a 0xc401c804906c6) (w 0x4c32f809d0752 0x174c00080bd008e 0x1832009c0470062 0x4009804702c6))) (q (q (w 0x1bbc05e80448027 0xce00080130226 0x8bc14c882b07e9 0x9c27182050186) (w 0x193a01ac0bd0002 0x4c39586490822 0x6cc0ef81c08073 0x61c0c881390206)) (q (w 0xf60008013017a 0xe625280390061 0x640ff81bd0075 0x54401980d50002) (w 0x2fc1028113007e 0xea40f2403b8002 0xea01fc4910002 0x11e0098195082e)))))))) (q (q (q (q (q (q (w 0x6c2c0861d000d 0x4c01c8195008e 0x131411a8586808f 0x4c395803b06c6) (w 0x401c8047018e 0xcc01a80d48093 0xd600080490226 0x1cac040861d0bfd)) (q (w 0xd401c80470026 0x40c0ef87088093 0x9242c380bd0322 0x1cac06386c90a0e) (w 0xf4337404b8002 0xd4024804b0b7a 0x4c3958027008e 0x3c06840278072))) (q (q (w 0x3c32b40358026 0x1cac01d803506c6 0x1044019400f8026 0x654068801b06d2) (w 0x131a007c00f0026 0x3a00dc369007e 0x9c018803906c6 0x3c00d8656801f)) (q (w 0x4c3958205004e 0x1874308400f8002 0xe4252860b0b02 0x4c007872b0c0e) (w 0x6c38b86048037 0x40b18013001e 0x4e09d85a6801f 0x27c1da801f0111)))) (q (q (q (w 0x18400780190476 0x66c2d540198002 0x3c098802d0b36 0x4c00080fb005e) (w 0x107c03c40138002 0xe4c36186848037 0x7e00786410712 0x3c32088530ca1)) (q (w 0x9601283dc804f 0x9408d822d0b11 0x64400f80270d0e 0x6c30680010cfe) (w 0x84328401f8026 0x8600d800f0c82 0x5dc22487f10219 0x3dc03a8768804b))) (q (q (w 0xfec09e815100ba 0x11840dc815b004a 0x640bf81bf00de 0x1624131829307de) (w 0x1a1c1a2866b0122 0xccc1b1840905ba 0x8140c886510336 0x138c23580db07b2)) (q (w 0x3c320839300f2 0x183400f80210002 0x22009c0130036 0x66c0034009801e) (w 0x4c04980090986 0x201c30840198002 0x130c00480190c0e 0x4009872b0126))))) (q (q (q (q (w 0x13040cd80108013 0x242cd80130b2a 0x48c2d54011801e 0x400980090022) (w 0xf6400787288013 0x2600480db0026 0x812008c0010321 0x40ee40138002)) (q (w 0x7e000821e8033 0x94a010c001045d 0x412c40258002 0xbe000808c804f) (w 0x28a018c0010135 0x40f340338002 0xe600080b0806b 0x44a01dc0010089))) (q (q (w 0x400e403d8002 0xfe0008110803b 0x2a2022c0010241 0x409640478002) (w 0x3c013801e8003 0xb42d24049807a 0x3c01f404b894a 0x191c20f8040807f)) (q (w 0x106004865d0096 0x3c02087290cbd 0x10602580db0012 0x19fc39588970cd1) (w 0x193c007863f0006 0x7f40258041094a 0x18dc27c80b88083 0x104235800f0c8e)))) (q (q (q (w 0x9c377404b8012 0x197c01e800f06e6 0x1600480050096 0x1420d80290cbd) (w 0x169a002c0410012 0x9c38d4029805a 0x103401f815e804f 0x11ac004800f02ca)) (q (w 0xa601480050082 0x5e00780170009 0x3c00b81650085 0x1601480050012) (w 0x31c19980450f55 0xa400286510c82 0x9c020846b001e 0x10420e800f007a))) (q (q (w 0x5e0158640800b 0xe09880030cc5 0x9e00281310ca9 0x14013807b0d0d) (w 0xa6c02b801c804f 0x294186800d019a 0xec1e8827108ca 0x9401080330062)) (q (w 0xfc01e80130072 0x197c020846b0312 0x5c01380030d0e 0x36002800f0012) (w 0x762d380c710d9 0x407a81d50e01 0xb9414f84490016 0xfbc1fa802307f2)))))) (q (q (q (q (w 0x1042358013003a 0x31c3438189007a 0x5c001800d0b4e 0x9c0078009000a) (w 0x1b6402485aa8003 0xe004801301a2 0x195432288970cdd 0x439580030db2)) (q (w 0x6002800f0026 0xe2d381310b55 0xa005c1310289 0x197a001c005005a) (w 0x16ba006c6630262 0x34005868706ea 0x24007800301b6 0xe002804108d6))) (q (q (w 0x1e0018005000d 0x1c25a801f0191 0x1cac020800901a2 0x2400a40078006) (w 0x400380030e56 0x142ff86548017 0x400380030e56 0x181a000c00b0a42)) (q (w 0x6b4306872b081e 0x3c00480410002 0xdc0e481928003 0x9d40bd80d902ae) (w 0xbc03c8011008e 0x129433f8019006a 0x415c80010036 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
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
  intro h15 h28 h36 h44 h52 h58 h59 h64 h78 h79 h81 h92 h96 h100 h107 h114 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u96 (R u79 (R u78 Z806 78) 79) 96)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2613087 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1341,(R Z2641 u116 116),Z4054⟩,⟨(R u1 Z420 1),Z1659,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4163⟩,⟨(R u79 Z660 79),(R u101 Z1988 101),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u79 Z660 79)⟩,⟨(R u85 Z1064 85),(R u101 Z2304 101),Z3902,(R u85 Z1064 85)⟩⟩,⟨⟨(R u65 Z69 65),(R u85 Z1482 85),(R u37 (R u21 Z2710 21) 37),Z4090⟩,⟨(R Z481 u14 14),Z1765,(R u121 Z2973 121),(R Z481 u14 14)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2047,Z3412,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1140 21),Z2361,Z3933,(R u21 Z1140 21)⟩⟩,⟨⟨Z141,(R u96 (R u78 Z1542 78) 96),Z2795,Z4121⟩,⟨Z512,(R u101 Z1891 101),Z3052,Z512⟩,⟨Z936,Z2117,Z3598,Z936⟩,⟨(R u96 Z1217 96),Z2394,Z4011,(R u96 Z1217 96)⟩⟩,⟨⟨(R u78 Z287 78),(R u96 Z1588 96),Z2850,Z4139⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u101 Z1934 101),(R u121 Z3144 121),(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨(R Z985 u81 81),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3752,(R Z985 u81 81)⟩,⟨(R u121 Z1271 121),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4033,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z2645 u116 116),Z4059⟩,⟨(R u65 Z441 65),(R u37 (R u1 Z1678 1) 37),(R u121 Z2933 121),Z4167⟩,⟨(R (R u78 Z719 78) u80 80),(R u101 Z1998 101),(R Z3260 u128 128),(R (R u78 Z719 78) u80 80)⟩,⟨(R u85 Z1103 85),Z2329,Z3915,(R u85 Z1103 85)⟩⟩,⟨⟨Z88,Z1507,(R u101 (R u85 Z2736 85) 101),Z4097⟩,⟨(R u78 Z491 78),Z1810,(R u121 (R u114 Z2977 114) 121),(R u78 Z491 78)⟩,⟨Z894,Z2057,Z3473,Z894⟩,⟨(R u85 Z1157 85),(R u78 Z2368 78),Z3938,(R u85 Z1157 85)⟩⟩,⟨⟨(R u36 Z159 36),Z1553,Z2803,(R Z4126 u107 107)⟩,⟨Z528,(R u101 Z1896 101),(R (R Z3102 u92 92) u116 116),Z528⟩,⟨Z959,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608,Z959⟩,⟨(R u96 Z1222 96),Z2411,Z4018,(R u96 Z1222 96)⟩⟩,⟨⟨(R Z296 u69 69),(R u79 Z1595 79),Z2856,Z4150⟩,⟨(R (R Z612 u80 80) u92 92),(R u101 Z1939 101),(R (R (R Z3181 u58 58) u64 64) u190 190),(R (R Z612 u80 80) u92 92)⟩,⟨Z1016,Z2261,Z3773,Z1016⟩,⟨Z1288,(R (R Z2486 u80 80) u128 128),Z4039,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1388 u92 92),(R u52 Z2654 52),Z4064⟩,⟨Z459,(R u101 (R u65 Z1704 65) 101),(R u121 Z2937 121),Z459⟩,⟨(R (R u79 Z771 79) u80 80),(R u36 Z2016 36),Z3317,(R (R u79 Z771 79) u80 80)⟩,⟨(R u85 Z1107 85),Z2340,Z3922,(R u85 Z1107 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u96 (R u78 Z1529 78) 96),Z2753,Z4101⟩,⟨(R u78 Z497 78),(R u36 Z1822 36),(R u121 (R u114 Z2981 114) 121),(R u78 Z497 78)⟩,⟨(R u114 Z922 114),Z2064,Z3505,(R u114 Z922 114)⟩,⟨(R u85 Z1168 85),(R u78 Z2373 78),Z3985,(R u85 Z1168 85)⟩⟩,⟨⟨Z175,(R (R Z1577 u15 15) u32 32),Z2829,(R Z4130 u107 107)⟩,⟨(R u79 Z543 79),(R u37 Z1906 37),(R u57 Z3106 57),(R u79 Z543 79)⟩,⟨Z970,Z2154,Z3663,Z970⟩,⟨(R u96 Z1228 96),(R u79 Z2418 79),(R Z4024 u107 107),(R u96 Z1228 96)⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1599 79),(R Z2908 u116 116),Z4155⟩,⟨(R (R Z617 u80 80) u92 92),(R u37 Z1970 37),(R Z3207 u128 128),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1039 u92 92) u116 116),(R (R Z2270 u100 100) u107 107),Z3823,(R (R Z1039 u92 92) u116 116)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u114 Z2586 114),Z4044,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1392 u92 92),(R u52 (R u36 Z2664 36) 52),(R Z4084 u107 107)⟩,⟨Z473,(R u114 Z1755 114),(R u121 Z2941 121),Z473⟩,⟨(R (R u79 Z775 79) u80 80),(R u36 Z2029 36),Z3322,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1111 85),(R Z2351 u14 14),Z3927,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z127 65),(R u96 (R u78 Z1538 78) 96),(R u114 Z2790 114),Z4117⟩,⟨(R u78 Z502 78),(R (R (R u36 Z1840 36) u44 44) u164 164),(R u121 Z3029 121),(R u78 Z502 78)⟩,⟨(R u114 Z927 114),(R u57 Z2076 57),Z3521,(R u114 Z927 114)⟩,⟨Z1180,Z2383,Z3999,Z1180⟩⟩,⟨⟨Z184,(R u96 Z1584 96),Z2840,Z4135⟩,⟨(R u79 Z555 79),(R u37 Z1911 37),(R u121 Z3132 121),(R u79 Z555 79)⟩,⟨Z980,Z2166,Z3670,Z980⟩,⟨(R u57 Z1245 57),Z2435,Z4029,(R u57 Z1245 57)⟩⟩,⟨⟨(R Z400 u80 80),(R (R u96 (R (R Z1655 u80 80) u92 92) 96) u128 128),(R u57 Z2924 57),Z4159⟩,⟨(R u79 (R u78 Z647 78) 79),(R Z1983 u167 167),Z3211,(R u79 (R u78 Z647 78) 79)⟩,⟨(R u21 Z1049 21),(R u37 Z2278 37),Z3868,(R u21 Z1049 21)⟩,⟨(R Z1337 u92 92),(R (R u114 Z2591 114) u116 116),Z4048,(R Z1337 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1353,(R Z2642 u116 116),(R Z4055 u107 107)⟩,⟨(R Z429 u137 137),(R u37 (R u1 Z1666 1) 37),(R u121 Z2930 121),Z4164⟩,⟨(R u78 Z703 78),(R u101 Z1995 101),Z3252,(R u78 Z703 78)⟩,⟨(R u85 Z1066 85),(R u101 Z2311 101),Z3904,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z70 65),(R u85 Z1488 85),(R u37 (R u21 Z2716 21) 37),Z4092⟩,⟨(R u78 Z486 78),(R u36 Z1770 36),(R u121 (R u114 Z2974 114) 121),(R u78 Z486 78)⟩,⟨(R u21 (R u1 Z847 1) 21),Z2051,Z3415,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1142 21),(R u78 Z2362 78),Z3935,(R u21 Z1142 21)⟩⟩,⟨⟨(R u36 Z150 36),(R u78 Z1543 78),(R u114 Z2796 114),Z4122⟩,⟨Z516,(R u101 Z1892 101),(R (R Z3099 u116 116) u128 128),Z516⟩,⟨Z941,Z2124,Z3601,Z941⟩,⟨(R u96 Z1219 96),Z2399,Z4013,(R u96 Z1219 96)⟩⟩,⟨⟨(R u78 Z288 78),(R u96 (R u79 Z1589 79) 96),Z2851,Z4140⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u101 Z1936 101),Z3158,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨(R Z988 u81 81),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3756,(R Z988 u81 81)⟩,⟨(R u121 Z1274 121),(R Z2483 u80 80),Z4034,(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2646,Z4061⟩,⟨(R u65 Z443 65),(R u101 (R u65 Z1692 65) 101),(R u121 Z2934 121),(R u65 Z443 65)⟩,⟨(R (R u78 Z720 78) u80 80),(R u101 Z1999 101),(R Z3261 u128 128),(R (R u78 Z720 78) u80 80)⟩,⟨(R u85 Z1104 85),Z2330,Z3916,(R u85 Z1104 85)⟩⟩,⟨⟨(R u1 Z103 1),Z1518,(R u101 (R u85 Z2742 85) 101),Z4098⟩,⟨(R u78 Z492 78),(R (R Z1813 u100 100) u107 107),(R u121 Z2978 121),(R u78 Z492 78)⟩,⟨Z897,(R Z2058 u100 100),Z3488,Z897⟩,⟨(R u85 Z1159 85),(R u78 Z2370 78),Z3939,(R u85 Z1159 85)⟩⟩,⟨⟨(R u36 Z161 36),Z1566,Z2806,(R Z4127 u107 107)⟩,⟨Z532,(R u101 Z1898 101),(R (R (R Z3103 u92 92) u116 116) u128 128),Z532⟩,⟨Z967,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3610,Z967⟩,⟨(R u96 Z1223 96),(R u79 Z2412 79),Z4020,(R u96 Z1223 96)⟩⟩,⟨⟨(R u79 Z331 79),(R u79 Z1596 79),Z2859,Z4151⟩,⟨(R Z613 u80 80),(R u101 Z1941 101),(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z613 u80 80)⟩,⟨Z1018,Z2262,Z3774,Z1018⟩,⟨Z1294,(R (R Z2487 u80 80) u128 128),(R Z4040 u107 107),Z1294⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1389 u92 92),(R u52 (R u36 Z2655 36) 52),Z4081⟩,⟨Z462,Z1712,(R u121 Z2938 121),Z462⟩,⟨(R (R u79 Z772 79) u80 80),(R u36 Z2017 36),Z3318,(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1108 85),Z2341,Z3923,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1530 96),Z2767,Z4102⟩,⟨(R u78 Z498 78),(R u36 Z1825 36),(R u121 Z2982 121),(R u78 Z498 78)⟩,⟨Z923,(R u57 Z2067 57),Z3506,Z923⟩,⟨(R u85 Z1169 85),(R u78 Z2374 78),Z3990,(R u85 Z1169 85)⟩⟩,⟨⟨Z178,(R u96 Z1580 96),Z2837,(R Z4131 u107 107)⟩,⟨(R u79 Z544 79),(R u37 Z1907 37),(R u57 Z3112 57),(R u79 Z544 79)⟩,⟨Z971,Z2158,Z3665,Z971⟩,⟨Z1231,(R u79 Z2424 79),Z4025,Z1231⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1634 96),(R Z2909 u128 128),Z4156⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 Z1971 37),(R Z3208 u128 128),(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1040 u92 92) u116 116),(R (R Z2271 u100 100) u107 107),Z3825,(R (R Z1040 u92 92) u116 116)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R u114 Z2588 114) u116 116),Z4045,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1393,(R u52 Z2665 52),Z4085⟩,⟨Z474,(R u114 Z1757 114),(R u121 Z2943 121),Z474⟩,⟨Z795,Z2031,Z3325,Z795⟩,⟨(R u85 Z1112 85),(R Z2354 u14 14),Z3929,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z128 65),(R u96 Z1539 96),(R u114 Z2791 114),Z4118⟩,⟨(R u78 Z503 78),(R u37 (R Z1888 u5 5) 37),(R u121 Z3036 121),(R u78 Z503 78)⟩,⟨(R u114 Z928 114),(R u57 Z2080 57),Z3522,(R u114 Z928 114)⟩,⟨(R u96 Z1213 96),Z2385,Z4003,(R u96 Z1213 96)⟩⟩,⟨⟨(R Z189 u100 100),(R u96 (R u79 Z1585 79) 96),Z2841,Z4136⟩,⟨Z565,(R u37 Z1913 37),(R u121 Z3137 121),Z565⟩,⟨Z981,Z2167,Z3742,Z981⟩,⟨(R u57 Z1251 57),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4030,(R u57 Z1251 57)⟩⟩,⟨⟨(R Z403 u80 80),(R (R u96 (R Z1656 u80 80) 96) u128 128),(R u57 Z2925 57),Z4160⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u21 Z1053 21),(R u37 Z2281 37),Z3895,(R u21 Z1053 21)⟩,⟨(R Z1338 u92 92),(R u114 Z2592 114),Z4049,(R Z1338 u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z1363 u28 28) u59 59) u155 155),(R Z2643 u116 116),Z4056⟩,⟨(R u65 Z434 65),(R u37 (R u1 Z1672 1) 37),(R u121 Z2931 121),Z4165⟩,⟨(R u78 Z705 78),(R u101 Z1996 101),(R Z3258 u128 128),(R u78 Z705 78)⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z2317 101),Z3907,(R u85 (R (R Z1075 u69 69) u81 81) 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1496,(R u37 (R u21 Z2719 21) 37),Z4095⟩,⟨Z488,(R u36 Z1773 36),(R u121 Z2975 121),Z488⟩,⟨(R u21 (R u1 Z849 1) 21),Z2052,Z3443,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u21 Z1144 21),Z2366,Z3936,(R u21 Z1144 21)⟩⟩,⟨⟨(R u36 Z156 36),(R u78 Z1545 78),(R u114 Z2797 114),Z4123⟩,⟨Z521,(R u101 Z1894 101),(R (R (R Z3100 u92 92) u116 116) u128 128),Z521⟩,⟨Z944,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3603,Z944⟩,⟨Z1220,(R Z2404 u15 15),Z4015,Z1220⟩⟩,⟨⟨(R u78 Z291 78),(R u79 Z1591 79),Z2852,Z4148⟩,⟨Z593,(R u101 Z1937 101),(R (R (R Z3179 u58 58) u64 64) u190 190),Z593⟩,⟨Z989,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3765,Z989⟩,⟨(R u121 Z1277 121),(R (R Z2484 u80 80) u128 128),Z4036,(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1384,(R u52 Z2652 52),Z4062⟩,⟨(R u65 Z447 65),(R u101 (R u65 Z1698 65) 101),(R u121 Z2935 121),(R u65 Z447 65)⟩,⟨(R (R u78 Z723 78) u80 80),(R u101 Z2000 101),(R Z3262 u128 128),(R (R u78 Z723 78) u80 80)⟩,⟨(R u85 Z1105 85),Z2332,Z3917,(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1524 u14 14) u32 32),(R u101 (R u85 Z2745 85) 101),Z4099⟩,⟨Z495,(R (R Z1815 u100 100) u107 107),(R u121 Z2979 121),Z495⟩,⟨(R Z906 u50 50),(R Z2059 u100 100),Z3500,(R Z906 u50 50)⟩,⟨(R u85 Z1166 85),(R u78 Z2371 78),Z3981,(R u85 Z1166 85)⟩⟩,⟨⟨Z172,Z1571,Z2811,(R Z4128 u107 107)⟩,⟨(R u79 Z539 79),(R u101 (R Z1904 u69 69) 101),(R (R (R Z3104 u92 92) u116 116) u128 128),(R u79 Z539 79)⟩,⟨Z968,Z2145,Z3613,Z968⟩,⟨(R u96 Z1225 96),Z2416,Z4021,(R u96 Z1225 96)⟩⟩,⟨⟨Z333,Z1597,(R (R Z2906 u116 116) u128 128),Z4152⟩,⟨(R (R Z614 u80 80) u92 92),Z1958,(R Z3205 u128 128),(R (R Z614 u80 80) u92 92)⟩,⟨(R (R Z1037 u92 92) u116 116),Z2265,Z3817,(R (R Z1037 u92 92) u116 116)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2511 u50 50),Z4041,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R Z1390 u92 92),(R u52 Z2656 52),Z4082⟩,⟨Z463,(R u36 Z1723 36),(R u121 Z2939 121),Z463⟩,⟨(R (R u79 Z773 79) u80 80),(R u36 Z2022 36),Z3319,(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1109 85),Z2343,Z3924,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u78 Z1536 78),Z2768,(R Z4114 u107 107)⟩,⟨Z500,(R u52 (R u36 Z1828 36) 52),(R u121 Z3026 121),Z500⟩,⟨(R u114 Z924 114),(R u57 Z2070 57),Z3517,(R u114 Z924 114)⟩,⟨(R u85 Z1170 85),Z2376,Z3995,(R u85 Z1170 85)⟩⟩,⟨⟨Z179,(R u96 (R u79 Z1582 79) 96),Z2838,(R Z4132 u107 107)⟩,⟨Z546,(R u37 Z1908 37),(R u57 Z3117 57),Z546⟩,⟨Z972,Z2164,Z3666,Z972⟩,⟨Z1235,(R u79 Z2428 79),Z4027,Z1235⟩⟩,⟨⟨(R u79 Z346 79),(R u96 (R (R Z1653 u80 80) u92 92) 96),(R (R Z2910 u116 116) u128 128),Z4157⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 Z1972 37),Z3209,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R (R Z1041 u92 92) u116 116),(R (R Z2273 u100 100) u107 107),Z3854,(R (R Z1041 u92 92) u116 116)⟩,⟨(R Z1335 u92 92),(R (R u114 Z2589 114) u116 116),Z4046,(R Z1335 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u21 Z1449 21),(R u52 (R u36 Z2666 36) 52),Z4086⟩,⟨Z475,(R u114 Z1758 114),(R u121 Z2944 121),Z475⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),Z2045,Z3327,(R (R (R Z798 u14 14) u15 15) u32 32)⟩,⟨Z1128,Z2356,(R Z3930 u107 107),Z1128⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u78 Z1540 78) 96),(R u114 Z2792 114),Z4119⟩,⟨(R u78 Z504 78),(R u101 Z1889 101),(R u121 Z3038 121),(R u78 Z504 78)⟩,⟨(R u114 Z929 114),(R u121 Z2096 121),Z3524,(R u114 Z929 114)⟩,⟨Z1215,Z2387,Z4006,Z1215⟩⟩,⟨⟨(R Z191 u100 100),(R u96 Z1586 96),Z2842,Z4137⟩,⟨Z566,(R u101 Z1932 101),(R u121 Z3138 121),Z566⟩,⟨Z982,Z2168,Z3746,Z982⟩,⟨(R u121 Z1265 121),(R (R (R Z2458 u44 44) u64 64) u176 176),Z4031,(R u121 Z1265 121)⟩⟩,⟨⟨(R Z404 u80 80),(R (R u96 (R (R Z1657 u80 80) u92 92) 96) u128 128),(R u57 Z2927 57),Z4161⟩,⟨(R u78 Z650 78),(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u78 Z650 78)⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z2291 37),Z3900,(R u21 (R Z1059 u5 5) 21)⟩,⟨Z1339,(R (R u114 Z2593 114) u116 116),Z4051,Z1339⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z2644 u116 116),Z4058⟩,⟨(R u65 Z437 65),(R u37 (R u1 Z1677 1) 37),(R u121 Z2932 121),Z4166⟩,⟨(R (R u78 Z718 78) u80 80),(R u101 Z1997 101),(R Z3259 u128 128),(R (R u78 Z718 78) u80 80)⟩,⟨(R u21 Z1083 21),Z2325,Z3911,(R u21 Z1083 21)⟩⟩,⟨⟨Z87,Z1500,(R u37 (R u21 Z2720 21) 37),Z4096⟩,⟨Z489,(R u36 Z1774 36),(R u121 Z2976 121),Z489⟩,⟨Z883,Z2053,Z3447,Z883⟩,⟨(R u85 Z1156 85),Z2367,Z3937,(R u85 Z1156 85)⟩⟩,⟨⟨Z158,(R u78 Z1546 78),(R u114 Z2798 114),(R Z4124 u107 107)⟩,⟨Z522,(R u101 Z1895 101),(R (R Z3101 u92 92) u128 128),Z522⟩,⟨Z945,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3606,Z945⟩,⟨Z1221,(R Z2406 u15 15),Z4017,Z1221⟩⟩,⟨⟨(R u78 Z293 78),Z1592,Z2855,Z4149⟩,⟨Z600,(R u101 Z1938 101),(R (R (R Z3180 u58 58) u64 64) u190 190),Z600⟩,⟨Z992,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3769,Z992⟩,⟨(R u121 Z1280 121),(R (R Z2485 u80 80) u128 128),Z4037,(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1387,(R u52 (R u36 Z2653 36) 52),Z4063⟩,⟨Z455,(R u101 (R u65 Z1703 65) 101),(R u121 Z2936 121),Z455⟩,⟨(R u79 Z763 79),Z2011,Z3263,(R u79 Z763 79)⟩,⟨(R u85 Z1106 85),Z2335,Z3920,(R u85 Z1106 85)⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1527 96),(R u101 (R u85 Z2746 85) 101),Z4100⟩,⟨(R u78 Z496 78),(R u52 (R u36 Z1821 36) 52),(R u121 (R u114 Z2980 114) 121),(R u78 Z496 78)⟩,⟨Z920,(R Z2060 u100 100),Z3501,Z920⟩,⟨(R u85 Z1167 85),Z2372,Z3983,(R u85 Z1167 85)⟩⟩,⟨⟨Z173,(R (R Z1574 u15 15) u32 32),Z2814,(R Z4129 u107 107)⟩,⟨Z541,Z1905,Z3105,Z541⟩,⟨Z969,Z2152,Z3661,Z969⟩,⟨(R u96 Z1226 96),(R u79 Z2417 79),Z4023,(R u96 Z1226 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1598 79),(R (R Z2907 u116 116) u128 128),Z4153⟩,⟨(R (R Z616 u80 80) u92 92),(R u37 Z1959 37),(R Z3206 u128 128),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1038 u116 116),Z2268,Z3820,(R Z1038 u116 116)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R u121 (R u114 Z2516 114) 121),Z4043,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1391 u92 92),(R u52 (R u36 Z2657 36) 52),(R Z4083 u107 107)⟩,⟨Z469,(R u36 Z1727 36),(R u121 Z2940 121),Z469⟩,⟨(R (R u79 Z774 79) u80 80),(R u36 Z2028 36),Z3321,(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1110 85),Z2346,Z3926,(R u85 Z1110 85)⟩⟩,⟨⟨(R u65 Z126 65),(R u96 Z1537 96),(R Z2776 u50 50),Z4115⟩,⟨Z501,(R u52 (R u36 Z1834 36) 52),(R u121 Z3027 121),Z501⟩,⟨(R u114 Z925 114),(R u57 Z2074 57),Z3519,(R u114 Z925 114)⟩,⟨(R u85 Z1171 85),Z2382,(R Z3997 u107 107),(R u85 Z1171 85)⟩⟩,⟨⟨Z181,(R u96 Z1583 96),Z2839,Z4134⟩,⟨(R u79 Z550 79),(R u37 Z1910 37),(R u57 Z3118 57),(R u79 Z550 79)⟩,⟨Z979,Z2165,Z3668,Z979⟩,⟨(R u57 Z1239 57),(R Z2429 u107 107),Z4028,(R u57 Z1239 57)⟩⟩,⟨⟨(R Z349 u69 69),(R (R u96 (R Z1654 u92 92) 96) u128 128),(R (R Z2911 u116 116) u128 128),Z4158⟩,⟨(R u79 (R u78 Z645 78) 79),(R u37 Z1974 37),(R Z3210 u128 128),(R u79 (R u78 Z645 78) 79)⟩,⟨(R u21 Z1045 21),(R (R Z2274 u100 100) u107 107),Z3866,(R u21 Z1045 21)⟩,⟨(R Z1336 u92 92),(R (R u114 Z2590 114) u116 116),Z4047,(R Z1336 u92 92)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u85 Z1475 85),(R u52 (R u36 Z2667 36) 52),Z4089⟩,⟨Z479,(R Z1760 u100 100),(R u121 Z2945 121),Z479⟩,⟨(R u21 (R u1 Z836 1) 21),Z2046,Z3328,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1129,(R u78 Z2359 78),Z3931,Z1129⟩⟩,⟨⟨(R u65 Z130 65),(R u96 Z1541 96),Z2794,Z4120⟩,⟨Z505,(R u101 Z1890 101),(R u121 Z3040 121),Z505⟩,⟨(R Z930 u81 81),(R u121 Z2100 121),Z3525,(R Z930 u81 81)⟩,⟨(R u96 Z1216 96),Z2388,Z4009,(R u96 Z1216 96)⟩⟩,⟨⟨(R u78 Z284 78),(R u96 (R u79 Z1587 79) 96),Z2849,Z4138⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u101 Z1933 101),(R u121 Z3143 121),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨(R Z983 u81 81),Z2169,Z3747,(R Z983 u81 81)⟩,⟨(R u121 Z1268 121),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4032,(R u121 Z1268 121)⟩⟩,⟨⟨(R Z405 u80 80),(R (R u96 (R (R Z1658 u80 80) u92 92) 96) u128 128),(R u57 Z2928 57),Z4162⟩,⟨(R u79 Z656 79),(R u101 Z1987 101),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u79 Z656 79)⟩,⟨(R u85 Z1060 85),(R Z2299 u173 173),Z3901,(R u85 Z1060 85)⟩,⟨(R Z1340 u92 92),Z2594,Z4052,(R Z1340 u92 92)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
