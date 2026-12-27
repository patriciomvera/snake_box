import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s2720984 : Store4 := (node (node (node (node (node (lf 155653) (lf 15369543813) (lf 139104127393965) (lf 3424627)) (node (lf 5570207763) (lf 16040845519) (lf 2056315) (lf 5570207763)) (node (lf 125906229502117) (lf 1794139) (lf 3522823) (lf 125906229502117)) (node (lf 483379) (lf 17114587343) (lf 3342663) (lf 483379))) (node (node (lf 7231862348606289805445) (lf 127008023044231) (lf 139654017630414) (lf 3473789)) (node (lf 14295408787) (lf 1008921229322190992) (lf 68726792364093) (lf 14295408787)) (node (lf 96768164659336) (lf 68725987057749) (lf 3326235) (lf 96768164659336)) (node (lf 828761849185206420) (lf 1859683) (lf 3473749) (lf 828761849185206420))) (node (node (lf 1140924421) (lf 181425459019852) (lf 1666398938913718322) (lf 1884262)) (node (lf 1532059) (lf 1531274456545771588) (lf 1720444884832075870) (lf 1532059)) (node (lf 15906250925) (lf 15101305045) (lf 3440943) (lf 15906250925)) (node (lf 12819325083) (lf 125909249589412) (lf 3277151) (lf 12819325083))) (node (node (lf 1215997189231337478) (lf 15906480325) (lf 17114783959) (lf 139652339056726)) (node (lf 1318945) (lf 9076798002144061571270) (lf 141304291852512) (lf 1318945)) (node (lf 7449600047) (lf 12913153249393756520526) (lf 3277117) (lf 7449600047)) (node (lf 8523341883) (lf 7047274597) (lf 3539301) (lf 8523341883)))) (node (node (node (lf 1204357) (lf 56630687948871) (lf 8523735143) (lf 3424633)) (node (lf 12013756563) (lf 6510223439) (lf 8523833435) (lf 12013756563)) (node (lf 3154436103) (lf 6376087635) (lf 3293453) (lf 3154436103)) (node (lf 12550824083) (lf 53332690051105) (lf 3260747) (lf 12550824083))) (node (node (lf 4764803079) (lf 13356277897) (lf 7449976881) (lf 3383707)) (node (lf 954862087049461892) (lf 5704933395) (lf 1711436585126035516) (lf 954862087049461892)) (node (lf 483375) (lf 12839492374438441861204) (lf 3309861) (lf 483375)) (node (lf 170428463464486) (lf 1876069) (lf 3408215) (lf 170428463464486))) (node (node (lf 1122439) (lf 1679437) (lf 2023603) (lf 117661971955796)) (node (lf 14832328845) (lf 121510330671253) (lf 141304358985967) (lf 14832328845)) (node (lf 15906349229) (lf 139103053717709) (lf 3375413) (lf 15906349229)) (node (lf 68723570860085) (lf 56631493189671) (lf 3408225) (lf 68723570860085))) (node (node (lf 13892722831) (lf 5436465223) (lf 25233924200) (lf 138553498501216)) (node (lf 1843361) (lf 9076798002144061472918) (lf 3195139) (lf 1843361)) (node (lf 16040452263) (lf 140202833862875) (lf 3277119) (lf 16040452263)) (node (lf 17114325167) (lf 1621361843598311524) (lf 3506535) (lf 17114325167)))) (node (node (node (lf 2483101701) (lf 1468229558850871302) (lf 8523735087) (lf 3539321)) (node (lf 5704425491) (lf 53331750395921) (lf 16980599003) (lf 5704425491)) (node (lf 11745419399) (lf 14832853147) (lf 3277077) (lf 11745419399)) (node (lf 33538661720085) (lf 1585320401457348640) (lf 3457359) (lf 33538661720085))) (node (node (lf 10134560903) (lf 972891882010476680) (lf 1657385142991847472) (lf 3506559)) (node (lf 2214764553) (lf 14430150867) (lf 1153060609606910140) (lf 2214764553)) (node (lf 3288703013) (lf 123709890978005) (lf 3309863) (lf 3288703013)) (node (lf 16711622837) (lf 59930162274341) (lf 3539287) (lf 16711622837))) (node (node (lf 1187977) (lf 6241755205) (lf 1859795) (lf 136353669906516)) (node (lf 990895282853200012) (lf 990909030104334484) (lf 9445881521099733975230) (lf 990895282853200012)) (node (lf 3288719399) (lf 1826911) (lf 3522869) (lf 3288719399)) (node (lf 12685107381) (lf 13208337187768711561254) (lf 3514795) (lf 12685107381))) (node (node (lf 26940249612297) (lf 7449731143) (lf 141303956299961) (lf 139653278580836)) (node (lf 1315079681447600132) (lf 15101272279) (lf 3293443) (lf 1315079681447600132)) (node (lf 1450033) (lf 15101321431) (lf 3547567) (lf 1450033)) (node (lf 55531042021381) (lf 7315693613) (lf 3260783) (lf 55531042021381)))) (node (node (node (lf 4630814725) (lf 15503909063) (lf 140203773452495) (lf 3375485)) (node (lf 5704687637) (lf 14027448465) (lf 16846119099) (lf 5704687637)) (node (lf 12416508069) (lf 53332555817045) (lf 3473689) (lf 12416508069)) (node (lf 1387141674136010772) (lf 8302034753247350751392) (lf 3293523) (lf 1387141674136010772))) (node (node (lf 13355901063) (lf 118761216049288) (lf 1007667) (lf 1736788)) (node (lf 153933775536136) (lf 14430134419) (lf 2089087) (lf 153933775536136)) (node (lf 7315234853) (lf 14832853205) (lf 3244331) (lf 7315234853)) (node (lf 8254890043) (lf 13134568226422339960868) (lf 3277149) (lf 8254890043))) (node (node (lf 13758505101) (lf 14027432133) (lf 17114800375) (lf 125358687682646)) (node (lf 855771900466610318) (lf 1540282755446358086) (lf 141304358969569) (lf 855771900466610318)) (node (lf 4228243495) (lf 69825498701911) (lf 3506487) (lf 4228243495)) (node (lf 139100905971885) (lf 1108016365720846502) (lf 3391845) (lf 139100905971885))) (node (node (lf 7674566190327676371080) (lf 16040730831) (lf 140754200477880) (lf 139654889193596)) (node (lf 15369347237) (lf 136904298930389) (lf 3449251) (lf 15369347237)) (node (lf 1466419) (lf 17114587355) (lf 3342661) (lf 1466419)) (node (lf 15369609413) (lf 68726792429613) (lf 3457393) (lf 15369609413))))) (node (node (node (node (lf 155655) (lf 125908377182341) (lf 130307430383788) (lf 3252619)) (node (lf 10109185075051814354963) (lf 16040714383) (lf 8523849851) (lf 10109185075051814354963)) (node (lf 125906229436549) (lf 6376104027) (lf 3178761) (lf 125906229436549)) (node (lf 417811) (lf 9371954918371161194702) (lf 3162443) (lf 417811))) (node (node (lf 1105927) (lf 1035945575865442438) (lf 131407076245678) (lf 3506557)) (node (lf 12147925125) (lf 1728595) (lf 1711436586065690716) (lf 12147925125)) (node (lf 101166211170440) (lf 68725987057741) (lf 3293473) (lf 101166211170440)) (node (lf 846776247694688404) (lf 6913040483) (lf 3490133) (lf 846776247694688404))) (node (node (lf 1188959098322862084) (lf 1695949) (lf 2056439) (lf 2031736)) (node (lf 1794203) (lf 1531274456545771540) (lf 1720444884832075838) (lf 1794203)) (node (lf 12684992677) (lf 139103322218701) (lf 3457327) (lf 12684992677)) (node (lf 12550824091) (lf 129757741613220) (lf 3318163) (lf 12550824091))) (node (node (lf 9731956871) (lf 15906611405) (lf 16577781975) (lf 125359358771296)) (node (lf 6509830161) (lf 8191327264458147414166) (lf 141304157634784) (lf 6509830161)) (node (lf 91277957943850287122137102) (lf 12913288357932669026382) (lf 3309885) (lf 91277957943850287122137102)) (node (lf 8523341871) (lf 66527500755045) (lf 3359079) (lf 8523341871)))) (node (node (node (lf 9798992004) (lf 56630687883271) (lf 7449927759) (lf 3449251)) (node (lf 7748434236364146507923) (lf 53331750412305) (lf 8523833403) (lf 7748434236364146507923)) (node (lf 6912598055) (lf 8255168603) (lf 3211535) (lf 6912598055)) (node (lf 102266662445202) (lf 53332689952801) (lf 3293515) (lf 102266662445202))) (node (node (lf 2617368583) (lf 14027366537) (lf 7315529777) (lf 3408255)) (node (lf 14429642899) (lf 6107619411) (lf 141304224653533) (lf 14429642899)) (node (lf 163831125229612) (lf 12839492374438441861196) (lf 3326245) (lf 163831125229612)) (node (lf 20804255794) (lf 59930162520101) (lf 3424599) (lf 20804255794))) (node (node (lf 9731907717) (lf 5436448837) (lf 2056419) (lf 123159530176596)) (node (lf 14832279693) (lf 990910679573217476) (lf 141304358887615) (lf 14832279693)) (node (lf 15906218125) (lf 14832804045) (lf 3391797) (lf 15906218125)) (node (lf 68723570810925) (lf 61029808136231) (lf 3440993) (lf 68723570810925))) (node (node (lf 13892706439) (lf 6376005711) (lf 3080313) (lf 139653010145376)) (node (lf 1351717) (lf 9076798001593970114710) (lf 3227907) (lf 1351717)) (node (lf 16040583343) (lf 15101321435) (lf 3309887) (lf 16040583343)) (node (lf 139650796044462) (lf 1941613) (lf 3539303) (lf 139650796044462)))) (node (node (node (lf 4630585349) (lf 14430101703) (lf 69826438291535) (lf 3187075)) (node (lf 46732801122323) (lf 5436448785) (lf 16980598971) (lf 46732801122323)) (node (lf 15503581351) (lf 14967070875) (lf 3375385) (lf 15503581351)) (node (lf 1387141674136125476) (lf 1585320401457250336) (lf 3490127) (lf 1387141674136125476))) (node (node (lf 11208302727) (lf 114362498449544) (lf 1657384043480219696) (lf 3539327)) (node (lf 18790744084) (lf 14698586323) (lf 1153060609606779068) (lf 18790744084)) (node (lf 4094042157) (lf 139103322218715) (lf 3326247) (lf 4094042157)) (node (lf 16644513972) (lf 13134568226422340206660) (lf 3490139) (lf 16644513972))) (node (node (lf 1207006484530044932) (lf 7315497029) (lf 1859763) (lf 138552693194836)) (node (lf 990895282450497676) (lf 990910679573102740) (lf 9408965512754617893054) (lf 990895282450497676)) (node (lf 4228259887) (lf 53332690034775) (lf 3359031) (lf 4228259887)) (node (lf 139100906021045) (lf 127008828350631) (lf 3539297) (lf 139100906021045))) (node (node (lf 44533509529617) (lf 7449862223) (lf 136905775325369) (lf 138553901154406)) (node (lf 1315106069726666756) (lf 136904298930391) (lf 3326211) (lf 1315106069726666756)) (node (lf 1369121227842879504) (lf 15101321423) (lf 3178821) (lf 1369121227842879504)) (node (lf 1459212463857246212) (lf 8389501005) (lf 3285391) (lf 1459212463857246212)))) (node (node (node (lf 10000343173) (lf 14430036103) (lf 140203773452463) (lf 3391869)) (node (lf 46732801122309) (lf 123709085573265) (lf 2072701) (lf 46732801122309)) (node (lf 12416508041) (lf 68725987057755) (lf 3490073) (lf 12416508041)) (node (lf 101716973740181) (lf 9445746397716005191840) (lf 3375445) (lf 101716973740181))) (node (node (lf 13356032135) (lf 647245) (lf 811091) (lf 1753174)) (node (lf 155035032051730) (lf 14698569875) (lf 69827243663423) (lf 155035032051730)) (node (lf 7315365933) (lf 16980353243) (lf 3260715) (lf 7315365933)) (node (lf 4228341787) (lf 130307497435301) (lf 3293533) (lf 4228341787))) (node (node (lf 11610988677) (lf 14832771277) (lf 16712130791) (lf 126458199326806)) (node (lf 999887088542466190) (lf 188022797295698) (lf 141304224751841) (lf 999887088542466190)) (node (lf 3154436111) (lf 69825498701903) (lf 3522871) (lf 3154436111)) (node (lf 16980091061) (lf 1071983720075411622) (lf 3424613) (lf 16980091061))) (node (node (lf 7674638256168252850316) (lf 14966972615) (lf 1153058410315055288) (lf 7674638256168252850316)) (node (lf 12148056197) (lf 16711885013) (lf 3514795) (lf 12148056197)) (node (lf 434227) (lf 140202699579599) (lf 3211591) (lf 434227)) (node (lf 13758931077) (lf 13429788191944442740780) (lf 3482023) (lf 13758931077))))) (node (node (node (node (lf 141838207991812) (lf 1026937276964839556) (lf 138554371571884) (lf 3375481)) (node (lf 10134659219) (lf 8781650092566125265038) (lf 8389615707) (lf 10134659219)) (node (lf 1026919682631049348) (lf 6241869907) (lf 3227913) (lf 1026919682631049348)) (node (lf 12550840499) (lf 1843297) (lf 3195211) (lf 12550840499))) (node (node (lf 1006706695) (lf 14027382981) (lf 139654017433774) (lf 3539325)) (node (lf 14295408773) (lf 5839167571) (lf 1711436586065690684) (lf 14295408773)) (node (lf 101166882275464) (lf 68725718556749) (lf 3178789) (lf 101166882275464)) (node (lf 846777897163456660) (lf 194620404039779) (lf 3539285) (lf 846777897163456660))) (node (node (lf 9731907719) (lf 1794255) (lf 2023651) (lf 2064508)) (node (lf 14698111123) (lf 1531270608053633044) (lf 1720444884831944766) (lf 14698111123)) (node (lf 11611185293) (lf 15101305037) (lf 3522863) (lf 11611185293)) (node (lf 9224227824150620029082) (lf 1892455) (lf 3342687) (lf 9224227824150620029082))) (node (node (lf 113809185431687) (lf 15906480269) (lf 2039929) (lf 126458870415456)) (node (lf 158336117121040) (lf 9076798002144061571222) (lf 3162371) (lf 158336117121040)) (node (lf 11879702695) (lf 12913288357382577635406) (lf 3326269) (lf 11879702695)) (node (lf 1432213954964701230) (lf 8121032807) (lf 3424615) (lf 1432213954964701230)))) (node (node (node (lf 1089541) (lf 1468229559387799623) (lf 7449927727) (lf 3473785)) (node (lf 1220629) (lf 5436465169) (lf 13946306041455445753914) (lf 1220629)) (node (lf 6912532487) (lf 104576584825608357357961242) (lf 3522833) (lf 6912532487)) (node (lf 1482805) (lf 53332555735073) (lf 3342667) (lf 1482805))) (node (node (lf 4765048839) (lf 14564237449) (lf 1657385143260479568) (lf 3441023)) (node (lf 14429642887) (lf 5839151123) (lf 141304224653501) (lf 14429642887)) (node (lf 1433773) (lf 12839492372788973043788) (lf 3162407) (lf 1433773)) (node (lf 20804157478) (lf 55531981545509) (lf 3473751) (lf 20804157478))) (node (node (lf 9731907717) (lf 6241787981) (lf 2056403) (lf 125358553464916)) (node (lf 846764701211852940) (lf 990910679573217428) (lf 9445881521099734106334) (lf 846764701211852940)) (node (lf 8707709976289488437388) (lf 16980353237) (lf 3424565) (lf 8707709976289488437388)) (node (lf 1423171021246464044) (lf 13208364209916567371846) (lf 3473761) (lf 1423171021246464044))) (node (node (lf 13892968591) (lf 7449747535) (lf 25233924200) (lf 126459138850916)) (node (lf 55528894341157) (lf 14564384981) (lf 3252619) (lf 55528894341157)) (node (lf 16040452239) (lf 123710025162959) (lf 3326271) (lf 16040452239)) (node (lf 1613893) (lf 8389501029) (lf 3211625) (lf 1613893)))) (node (node (node (lf 2483200005) (lf 15503843527) (lf 69826438291503) (lf 3219847)) (node (lf 3556941829) (lf 6510223377) (lf 17114816731) (lf 3556941829)) (node (lf 15503515783) (lf 9224371956933029675162) (lf 3408153) (lf 15503515783)) (node (lf 1387141674136125460) (lf 1585320401323032608) (lf 3227987) (lf 1387141674136125460))) (node (node (lf 13355786375) (lf 118760544960648) (lf 1007715) (lf 1179664)) (node (lf 18790645768) (lf 14295916691) (lf 1139548160517701820) (lf 18790645768)) (node (lf 7315267629) (lf 15101305051) (lf 3162411) (lf 7315267629)) (node (lf 4228358203) (lf 13134568226422340206628) (lf 3178845) (lf 4228358203))) (node (node (lf 9731940485) (lf 7315628109) (lf 1728691) (lf 139652204838996)) (node (lf 990895282853150860) (lf 1761367) (lf 141304359002361) (lf 990895282853150860)) (node (lf 3288719375) (lf 69825498701915) (lf 3408183) (lf 3288719375)) (node (lf 16980091067) (lf 131407143297191) (lf 3195235) (lf 16980091067))) (node (node (lf 82209907429028706310520840) (lf 100949364644900102929432590) (lf 141303956054201) (lf 139653412798566)) (node (lf 12148121765) (lf 16711885015) (lf 3350935) (lf 12148121765)) (node (lf 11879702673) (lf 140202699612375) (lf 3227973) (lf 11879702673)) (node (lf 1459221259950268420) (lf 8389500973) (lf 3375473) (lf 1459221259950268420)))) (node (node (node (lf 13221568645) (lf 15503777927) (lf 131407143362735) (lf 3416479)) (node (lf 10182981059645083369476) (lf 15101206733) (lf 68727732019261) (lf 10182981059645083369476)) (node (lf 12416589989) (lf 68725718605909) (lf 3522841) (lf 12416589989)) (node (lf 846777897163571364) (lf 9445746397715736690848) (lf 3391829) (lf 846777897163571364))) (node (node (lf 1122313) (lf 745549) (lf 811059) (lf 1835104)) (node (lf 155037179789339) (lf 981902380739747986) (lf 69827243532351) (lf 155037179789339)) (node (lf 11879686309) (lf 123709890928845) (lf 3309867) (lf 11879686309)) (node (lf 8254906427) (lf 129757741859012) (lf 3342685) (lf 8254906427))) (node (node (lf 13758472325) (lf 15906513101) (lf 16712130775) (lf 136353804124246)) (node (lf 999903581619568782) (lf 188022327492678) (lf 141304291885304) (lf 999903581619568782)) (node (lf 7449468967) (lf 69825364451415) (lf 3178813) (lf 7449468967)) (node (lf 16980091053) (lf 1108012517094375590) (lf 3457381) (lf 16980091053))) (node (node (lf 7674638256168252850312) (lf 16040714439) (lf 136905708208312) (lf 7674638256168252850312)) (node (lf 15369412773) (lf 16711950553) (lf 3547567) (lf 15369412773)) (node (lf 3959857203) (lf 14967038159) (lf 3227975) (lf 3959857203)) (node (lf 15369674949) (lf 139104127590605) (lf 3359091) (lf 15369674949))))) (node (node (node (node (lf 1106053) (lf 1630279) (lf 1957999) (lf 3408249)) (node (lf 12013707411) (lf 1712209) (lf 8389615675) (lf 12013707411)) (node (lf 1368103) (lf 8255152219) (lf 3326217) (lf 1368103)) (node (lf 12148170899) (lf 53332690051153) (lf 3244363) (lf 12148170899))) (node (node (lf 2617319431) (lf 14564253893) (lf 7449976913) (lf 3359103)) (node (lf 14295670933) (lf 6107603027) (lf 1711436586065559612) (lf 14295670933)) (node (lf 101166882259080) (lf 12839366271999406669900) (lf 3227941) (lf 101166882259080)) (node (lf 4228276263) (lf 15504023779) (lf 3359063) (lf 4228276263))) (node (node (lf 9731907719) (lf 14631420108) (lf 2023635) (lf 2080894)) (node (lf 10403094669) (lf 1531274456545656852) (lf 1720444884026638398) (lf 10403094669)) (node (lf 15906218149) (lf 16980386013) (lf 3211569) (lf 15906218149)) (node (lf 1548349) (lf 57731273252903) (lf 3375457) (lf 1548349))) (node (node (lf 11745239183) (lf 8707854109071898083468) (lf 25233924200) (lf 136354475212896)) (node (lf 1319057) (lf 9076770979996205891734) (lf 3187075) (lf 1319057)) (node (lf 16040468655) (lf 123710025195735) (lf 3211583) (lf 16040468655)) (node (lf 17114325179) (lf 8121032805) (lf 3457383) (lf 17114325179)))) (node (node (node (lf 1409359877) (lf 1468220762757849094) (lf 8523735119) (lf 3506553)) (node (lf 3556941843) (lf 6510223437) (lf 17114833147) (lf 3556941843)) (node (lf 1324114368627269638) (lf 16846135515) (lf 3490067) (lf 1324114368627269638)) (node (lf 29140480991253) (lf 1585320401457348688) (lf 3490125) (lf 29140480991253))) (node (node (lf 9666409167489381498887) (lf 118761216065732) (lf 1657385143260479536) (lf 3473791)) (node (lf 117657878806662) (lf 12470404365078758055954) (lf 1153060609606910172) (lf 117657878806662)) (node (lf 12483674284) (lf 12839492374438441812044) (lf 3211559) (lf 12483674284)) (node (lf 20804255782) (lf 57731139018789) (lf 3490135) (lf 20804255782))) (node (node (lf 1122437) (lf 7315529805) (lf 2056371) (lf 126458065109076)) (node (lf 990895282853200020) (lf 972894631594852500) (lf 9445881521099734106302) (lf 990895282853200020)) (node (lf 1433647) (lf 16980353229) (lf 3506485) (lf 1433647)) (node (lf 1423205656064114732) (lf 13208364209916567371814) (lf 3490145) (lf 1423205656064114732))) (node (node (lf 26940249612301) (lf 6375989319) (lf 25233924200) (lf 138553766936676)) (node (lf 55528894275589) (lf 136903762043093) (lf 3260675) (lf 55528894275589)) (node (lf 8781505959783715618958) (lf 140202833862871) (lf 3350935) (lf 8781505959783715618958)) (node (lf 55531042086981) (lf 7315693645) (lf 3309933) (lf 55531042086981)))) (node (node (node (lf 4630683653) (lf 13893165191) (lf 13503584176538181550126) (lf 3342715)) (node (lf 5704425477) (lf 15101206735) (lf 17114816699) (lf 5704425477)) (node (lf 126455515504774) (lf 1810525) (lf 3424537) (lf 126455515504774)) (node (lf 1387137825643986964) (lf 9445746397716005191888) (lf 3277139) (lf 1387137825643986964))) (node (node (lf 11208417415) (lf 118761216065672) (lf 1007699) (lf 1474612)) (node (lf 18790744072) (lf 14698602707) (lf 1153060608667254972) (lf 18790744072)) (node (lf 4094009381) (lf 139103053766869) (lf 3195179) (lf 4094009381)) (node (lf 4094124083) (lf 13134550210374361710628) (lf 3244381) (lf 4094124083))) (node (node (lf 11611021453) (lf 100344827939109294114897932) (lf 1126035161941164210) (lf 123159664394326)) (node (lf 12819112087) (lf 52232641470535) (lf 141304359002337) (lf 12819112087)) (node (lf 7449485359) (lf 53332690001999) (lf 3424567) (lf 7449485359)) (node (lf 12685058221) (lf 1108016365720846534) (lf 3375461) (lf 12685058221))) (node (node (lf 6493974569610265067656) (lf 14027448519) (lf 140754200477912) (lf 139654620758136)) (node (lf 11611185285) (lf 15101272277) (lf 3416479) (lf 11611185285)) (node (lf 11879686289) (lf 14967070935) (lf 3293509) (lf 11879686289)) (node (lf 14295867589) (lf 68726792429645) (lf 3408241) (lf 14295867589)))) (node (node (node (lf 13221666949) (lf 127008023109831) (lf 140203773255855) (lf 3441021)) (node (lf 12147925139) (lf 14027432081) (lf 68727731888189) (lf 12147925139)) (node (lf 12416491657) (lf 53332555767885) (lf 3293467) (lf 12416491657)) (node (lf 846777897163571348) (lf 9445746396616225063072) (lf 3424597) (lf 846777897163571348))) (node (node (lf 1140924423) (lf 745551) (lf 679987) (lf 1867876)) (node (lf 1269907) (lf 1744981) (lf 69826438225983) (lf 1269907)) (node (lf 12685025453) (lf 139103322218709) (lf 3326251) (lf 12685025453)) (node (lf 12819341499) (lf 129757741858980) (lf 3211615) (lf 12819341499))) (node (node (lf 918828891648401540) (lf 14832738501) (lf 17114783975) (lf 138552827412566)) (node (lf 999903581619536014) (lf 188022797295686) (lf 141304291885280) (lf 999903581619536014)) (node (lf 4228243471) (lf 69825364418639) (lf 3244349) (lf 4228243471)) (node (lf 1564735) (lf 1108016365720617126) (lf 3506533) (lf 1564735))) (node (node (lf 7674638256168252833928) (lf 13893165199) (lf 140754200232120) (lf 7674638256168252833928)) (node (lf 15369281669) (lf 1117015867454570708) (lf 3383707) (lf 15369281669)) (node (lf 3557187603) (lf 17114587351) (lf 3293511) (lf 3557187603)) (node (lf 14295801989) (lf 139104127590573) (lf 3391859) (lf 14295801989))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x19ee104835705b1 0x172a33ec34d0969 0x69228bc5170c16 0x131233fc0a301f6) (w 0xa9416d46818906 0x50c0a280cc8d07 0x128c21b82c08287 0x1a1621b84c4828b)) (q (w 0x17dc343c61d0bb1 0x1a2e04c81948d13 0xdec170468d82f6 0x18a42d3468f88c2) (w 0x1a4e31485528d23 0x5ec05981ab0a26 0x187430d46958132 0x128c34bc5c90c37))) (q (q (w 0x111c22684cc8d33 0x131421c81aa8d37 0x13e427d862d0ab2 0xb6a34ec5ab0b5e) (w 0x284005469f887e 0xb2c166801f0d43 0x1a9622682cc8d47 0x12ba353c17b0355)) (q (w 0xa9416146a9891e 0x1ab631486268d57 0x47c0cf46af8c32 0x111c17446b18346) (w 0xdb410982e385c6 0x1ad60ff82ce8d67 0x10b4251861b0bed 0x1ade26d863c8bef)))) (q (q (q (w 0xe8c1e646b98c8a 0x190c17d86388d77 0x189c31486048d7b 0x166a360c46b0d7f) (w 0x1b162d386c38c52 0x17f627f85fd0881 0x191c363c4d50c89 0x1b2e30a85848d93)) (q (w 0x12ca366c2f70c79 0x18a42e346cf891e 0x11da369c6270da3 0x6c423f46d589aa) (w 0x1b661f284308daf 0x16b236dc6c90c85 0x152236ec5e70bf6 0x18742ce46df8d26))) (q (q (w 0x11aa371c5c90dc3 0x169a372c4f90c12 0x8641ee46d18da2 0x173e2e885ce8dcf) (w 0x1302374c21905cd 0x182c2cf46eb8906 0x1bb621b84c08b3f 0xb2a377c61d0b91)) (q (w 0x181c23546f183ee 0x1bd62ce86f389ee 0x12c237bc2a5058a 0x86c17446f9891e) (w 0xb8a174c46106fe 0x135c36746fb8436 0x1bf631486188d9f 0x65c379c6f30a95))))) (q (q (q (q (w 0x56c0d446ff82f6 0x7dc169415b82be 0x1c0e13284b48e03 0x17d2382c17b032d) (w 0x170c2c547078c52 0x1c2609582410a7a 0x2a385c187033d 0x13d429f470d8436)) (q (w 0x1874303453f8256 0x76c259470f8a96 0x1c4e1a682cc8e23 0x1c5619c834b048d) (w 0x1c5e11a8259046d 0xb9a38cc61d0a95 0x284169471b8436 0xb4238ec1f70696))) (q (q (w 0x3f40fe81a308aa 0x1c862e885a28e3f 0x1c8e22c84d508f1 0x182223cc1b108f1) (w 0x1b8430347258c16 0x18a631485e28e4f 0xb12262c4890989 0x14f40954729887e)) (q (w 0x11ee22c847a8a7b 0x492383c7070c4d 0xd1c388472b822a 0xaec06283148e5b) (w 0x13fc2a981ac818b 0x1a8e38a86a28aa7 0x115a397c60b0c3d 0x294169430f861e)))) (q (q (q (w 0x91c005834b03ee 0x1a8e35182b3056a 0x1012398c34b0e01 0xc4c1c1473384c2) (w 0x36606f80d904f6 0x115a13dc1fd0781 0x182c2d543138932 0xb6616c862d0707)) (q (w 0x155a24cc48f0999 0x13aa2abc62d0c16 0x51c20245ab8c06 0x4ba39ac3bd0782) (w 0x161a0e9c1d303b2 0x76612080050b56 0xe3a2d5c3eb0949 0x5ec0c946998d32))) (q (q (w 0x1ce630185868e6f 0x1cee061833b0629 0xefa39ec3fd0779 0x124c22b473f87fa) (w 0x10f40d447418312 0x1d160bd81a88e87 0x7560ea81dd025d 0x37c06d81c103d5)) (q (w 0x70627a84f281b7 0x49c1e081410e65 0x7ae0d880fd077e 0x1764160843b0765) (w 0x16ba279c4f70b3a 0x17662ac84f58ba2 0x2c385c09f0e15 0x128a3a3c67f0e67)))))) (q (q (q (q (q (w 0x1bbc2a547498906 0x1a5e34b83948ddf 0x11da3a5c2ef08ed 0x125c097474d85f6) (w 0x17662ec81ac892f 0x1d3e31b817b05be 0xe4a28ec4fd0a39 0xfb42514751852a)) (q (w 0x167e2cf861e8ea7 0xfac0f684a3058e 0xb0a3aac3bf0782 0x187c2d184a7086e) (w 0x15342a784f909f6 0x10fc0d644f98d1a 0x13b427580048a9b 0x13b60e3868c89d7))) (q (q (w 0x168e0cb843f0585 0xb1a3abc2530945 0x13f42ad4759811a 0x19fc0c3800a8ab7) (w 0x44c097475b833e 0x1d7e04c87048ebb 0x128a27ec4fd0aa1 0x14e4095455187d6)) (q (w 0x128c2cf82c28a73 0xb0c21b84a28ec3 0x1d962cd86190ec7 0x4ba2c3c5870481) (w 0x17e23b3c1d703a2 0x17362e685f98bf6 0xde43b4c0c30629 0x187428a476b892a)))) (q (q (q (w 0x2240c5454b8a96 0x71606081c48113 0x14523b6c3ff077d 0x1394002476f8dc2) (w 0x6c43a344e589ce 0x13dc2ce82c289cf 0x1676348854889ef 0x2ca3a3c5d905b9)) (q (w 0x18fa3b8c2c30ede 0x128c1f583ed077a 0xb040d681ed0872 0x13ec2cd86190ab2) (w 0xb742d385af09fe 0xc841e98107054a 0xf4e10c863b040e 0x191227fc5530ec9))) (q (q (w 0x76c27343d387a6 0xd6401d81070e9e 0x86431d849b0d92 0x133a273c20707a6) (w 0x77c32384cf891e 0x16bc27d8559035e 0x41c31d82a505ba 0xd6423c874e89f7)) (q (w 0xf4c27384fb0c76 0x41c22d82070432 0x5ec0d643d387aa 0xf4e1e9863887ab) (w 0x139e1a48337048d 0xf4c01d82150d45 0x11f201dc3d305f6 0x153416e43d385f6))))) (q (q (q (q (w 0x80e10183c089f7 0x33a05cc0950171 0x10e4253454d817e 0x1b441c94553832a) (w 0x153c2a945a785be 0x72c25245538c46 0x1b2c2df45af87ea 0xd961b286a38482)) (q (w 0x1b2e23b82fd0c79 0x1b2a368c6df0329 0x11da36fc45b0076 0xdc41cc474f85fa) (w 0x167e2cf82c08ee7 0x191c26c803b0c79 0x10f41da46df8dbe 0xb7421d83cc8eeb))) (q (q (w 0x1de6033807c8eef 0x18b23bdc4090981 0xe9c1ee477d8c16 0x15c06a477f88b6) (w 0x176e39785da8f03 0xd9e15b836705c1 0x1b1634186c50585 0xf3c25286fd0bc5)) (q (w 0x11f22f1c3a307da 0x1b7416e46fd85fa 0x1e1607581a48f07 0x1c223c3c27d0849) (w 0xf42209c413082a 0x10242f147898876 0x1a2421745e38906 0x1e3621a83cc8f17)))) (q (q (q (w 0xe7e1a1829d073d 0x189a3bec77d0bc9 0x17ec2f346278d86 0x1b0e1f684a48bcf) (w 0x11f22eec5fb0bb9 0x81c1ee478f88b6 0x1cbc3044791820e 0xb72397c4a70c13)) (q (w 0x1a4430247898f12 0x1afe35f84668f27 0x1e56233879305b5 0x1afc3404797854a) (w 0x119c39382c28f33 0x1e6e01a83dc8e4f 0x6723c9c79308cd 0x117c1ee479d88a6))) (q (q (w 0x1e8622981a08f3f 0xb8a0e0c1c10009 0x118c1ee47a386de 0x1e9e30484668f4b) (w 0x8da3d4c3a3079d 0x181c23347ab843a 0x1ebe204842e8f5b 0xa123c2c1c70f09)) (q (w 0x182c2f2428580d2 0x1ec619f82cc8bcb 0xefa362c2a50d89 0xbf423f47b38282) (w 0x90439c85748f6b 0xbc4359457583ea 0x1ce622e874a8d67 0xba2044c1c30111))))))) (q (q (q (q (q (q (w 0x12439541c3815a 0x1cae22d86fc85d3 0x122f1c3e10bc5 0x13a400244f189e2) (w 0x16277800489d3 0x20a017c501005d 0x14d409540838a1e 0x140629b812a89df)) (q (w 0x58a095c53b0255 0x15040b1450f8a86 0x58e2a281628a6b 0x90229bc5830481) (w 0x1624120453b8b0a 0x150e2c582408a83 0x95a120c58d0481 0x164c13a42578b1e))) (q (q (w 0x9d62c882748a8b 0xaba2c1c599055d 0x165c15745858b2a 0xc362d9830c855f) (w 0x11021d2c5d50749 0x180422045898bfe 0x123630b848c8883 0x143a2c4c61d0b11)) (q (w 0x17ec13a450f8bf6 0x1106305844084eb 0x20a28dc5d10a35 0x174412b40838ba2) (w 0x15162e8854484af 0x1432186c5d10619 0x15c4017450d8ae2 0x58e2b88162805f)))) (q (q (q (w 0x13ba296c6130a59 0x184c29b44ef8c26 0x13a630a84e88a6f 0x14ea280c6150a01) (w 0x18541d2453b8c2a 0x14163018504874b 0x15f2293c6030a4d 0x180c2c245718c06)) (q (w 0x16162f985f08afb 0x4aa002c5f30009 0x17cc2a0412b8be6 0x14262e185088a83) (w 0x148a28fc5c30a3d 0x170c2bb45238b86 0x15fe2e1857e8aef 0x13c22c5c5c30b75))) (q (q (w 0x170c2a144f18b86 0x160e2e185828a87 0x14aa2b6c56f0ad9 0x15bc290452b8ade) (w 0x14ce2b785328a43 0x1592283c56f0a0d 0x7fc00545658ade 0xb34169856f856a)) (q (w 0x156c0d5458d867e 0x12ca2c8c6330b1f 0x4122c9c4030292 0x4541748123027a) (w 0x11a43878194827b 0x61c0d0459582f6 0xf9c337459781fa 0x164e2c984ae8b33))))) (q (q (q (q (w 0x6aa2d9c69d0d05 0x15cc0f945bb82f2 0xed421a84a28b87 0x7622e8c6870c36) (w 0x100a2eac2a9054e 0x1ca40ca45f1828e 0x13422f9c7190dc2 0xd5426245fb891e)) (q (w 0xa241478240898b 0x180624484c08bff 0xfbc21646038bfe 0x18061aa86008c17) (w 0x1cea309c1850389 0x18562488377056e 0x61c15c80ab0115 0x68a30bc09f017e))) (q (q (w 0xfea2ddc08d0b76 0x6aa1fdc5430bde 0xc6416045ef8306 0x19be23085fa8c3b) (w 0x6aa394c2630805 0x14288473b887e 0x14460738634800b 0x8c23a5c2ed0599)) (q (w 0x29c16647b7842e 0x98c25947b9869a 0x1eee109868e84c7 0xf321a4c3490de1) (w 0x6a2378c3a30812 0x13403f41a98872 0xfac21647bd80aa 0x1f0614783948f7f)))) (q (q (q (w 0x1b0a37dc0ad0df5 0x15740e647c38906 0x6e60dc855d89de 0x1f161f683210ba1) (w 0x15a60f2812b0ad1 0x6e425147c7836a 0x2b438d41b98952 0x1f2624384a68e37)) (q (w 0x1f2e0a981570985 0x6a60a981510352 0x1f36231821905c1 0x1f3e15882ed05c9) (w 0x191a002c0050139 0x1774306409d86fe 0xe8c23683b50fa3 0x9bc13983cc8fa7))) (q (q (w 0x1f5e28e86108fab 0x1e923ecc24b03e5 0xe8c1d947a58432 0x16e4048832c8fb7) (w 0x1f762c3854109d6 0x12ca3a5c2b10e95 0xeca3efc1a3089e 0x1f5c23747e184aa)) (q (w 0x1f8e10c83d68faf 0x1f9615882ed0dd1 0x12d23f3c48b0985 0x176c1d947e98926) (w 0x1fae1fb824b0946 0x1f3617682b10f99 0x8da3f6c4070981 0x112c1ec47ef8432)))))) (q (q (q (q (q (w 0x1fce2ad85ea8fe3 0x1fd61ad83550a85 0x1fde1ad83550b0d 0xb3230ec2a70c39) (w 0x91a3fcc2b105de 0x1be23fdc37706fa 0xa441ca46f989aa 0x11441ee4291863e)) (q (w 0xfb427947fd85d6 0x84c12344f38642 0xa7c0fd82388fff 0x200624284a283f7) (w 0x200e109837d05c1 0x8d2402c299046d 0x7ea403c717040a 0x1c5c150404d809a))) (q (q (w 0x7411741fb846e 0x8141174809846e 0x20360e384a89017 0x203e1c886e30585) (w 0x1264211c16b0845 0x98c37c466f8cde 0x1be615c800a84c7 0x1b4e1c886d30981)) (q (w 0x1da408c06700f5 0x9e4212481380c6 0x1f563ea8392902b 0x205e2ef87210581) (w 0xfdc3f583b3086e 0x7bc0a247eb8496 0x51630d86e107ee 0x13c440cc10d0359)))) (q (q (q (w 0x434107481b8a7a 0x9a41e6420f879a 0x2a136c7d504da 0x1f403f806300aa) (w 0x20761ba82e08fab 0xb1a40fc13901e1 0x119a410c1f1012e 0xf622e5c5cb0e4a)) (q (w 0x12e4392c3d70dbe 0xa5c1ce482388b2 0x120c2fb482586e6 0x162431545f78812) (w 0x18ac30d86c2904f 0x11ee26c847a9053 0x1c9a065c0cb00f1 0xaf422b482b854a))) (q (q (w 0x1eb634387ac857b 0xb6a019c0330f35 0x1e6e1c885c70d22 0xe52416c6910d05) (w 0x176c25445cb8b96 0x20be21b879a8bb7 0x7d2418c7a10781 0x12a20fac4e50ae6)) (q (w 0xec1ec45738d2e 0xe9c1de403b87ae 0x116c1d3803a8d2f 0x20d620784c09067) (w 0x1b7616f86dd0799 0x20de07885270b0d 0x20e617a8219045d 0x10243bd87070859))))) (q (q (q (q (w 0x20ee17a847c8e0f 0xb2a304c6090945 0x1dda41ec2f703fa 0x144a3bbc6910c52) (w 0x1df4261482d905a 0xe8c1f083b4907f 0xd4c155879a9083 0x1b04261479b8636)) (q (w 0xc2416146c18906 0x1bd416048438606 0x211634986048deb 0x115a423c1ab08d6) (w 0x5ec0ca4457874e 0xb2c00f82cc9093 0x212e302846a803f 0x213605281ff05a5))) (q (q (w 0x1f4623487d10765 0x117c20c821507ad 0x214623187e2909f 0x11aa429c1fd059d) (w 0x118c17348558c1e 0x1ba623186e890af 0xb7242cc3bb05a1 0x86411a47938f26)) (q (w 0x202e404880a90b7 0x16c242ec52701e5 0xe9c13d485f8b1e 0x218e0fe83c290c3) (w 0x219622e82ef05c9 0x65236ac4590da9 0x11da433c5fd0a92 0x97c167486988b6)))) (q (q (q (w 0x86438b486b859a 0x136422c847690db 0xb8401c82e490df 0x21c613084028073) (w 0x117415882ef0071 0x21ce05682ea8073 0x1a261d986890859 0x134243ac0e90735)) (q (w 0xef2211c4cd0846 0xbb41a444cd83fa 0x38c3a848778562 0x211e21c88468ea3) (w 0x1bea43cc44d0965 0x4543cf487b86fa 0x16223cfc21d074e 0xbc437d487d82f6))) (q (q (w 0xa741cc487f86e2 0x220e20486c09103 0xb3242ac51b10a9 0x52c2024885856a) (w 0x222615a8852910f 0xe62445c3a70781 0x164068437386e6 0x22360a4840481a3)) (q (w 0x2d2447c3350629 0x3ac1e1476f8ede 0x224e08a81229123 0x2ca44ac0490245) (w 0x1a7c0d648978132 0x184e0f386129133 0xb8c17282210df1 0x59c21246f988c6)))))))) (q (q (q (q (q (q (q (w 0x3f40c2819c9137 0x1f9623187e4913b 0x227e0f081e30e11 0x1f42450c2f908ed) (w 0xa6414247d187da 0x4bc0ea87e8850b 0x24c04d81c08fd3 0xa5c14e82469147)) (q (w 0x1a4c34f81aa914b 0x6fc09748a78d22 0x6fe25984af0292 0x62e043819b0315) (w 0x20720cdc55b0b49 0x14e2257c461056e 0xc2c246481d90ba 0x64c09c84a8891b))) (q (q (w 0x217630d87190396 0x1a440d6802d05b9 0x22a630886050ab6 0x2ca455c4f50d05) (w 0x81c16f47d78fae 0x11ee17e847a915b 0x2ca3c1c78307a1 0xd4416d485590aa)) (q (w 0x1bb637682da915f 0x214a2ecc5d905b5 0x9ea458c2b105da 0xe9c3f148b388a2) (w 0xabe2a082ae8fc7 0x130a41dc45d1075 0x113417545578aae 0xd443bd48b589a6)))) (q (q (q (w 0x22e62d482dc916f 0x22ee24183590981 0xb42355c3210d55 0x8741ee48bd83fa) (w 0x97411c48bf822a 0xef612e83bc9183 0x994461c14b0805 0x231e18f87c0918b)) (q (w 0xcb23bcc1750ef1 0x7b434b48c9849a 0x13e619084f89197 0x221a3bec77d0ef5) (w 0xac4432488784ca 0xee22d803a90cb 0x115a436c2f510d9 0xbdc2c6445788b6))) (q (q (w 0x1bc61f086f08b1b 0x5123e9c3e30fa5 0x123c1314145864a 0x4f6003813c84c7) (w 0x1f42337c4610cdd 0x39c3ea47d187ce 0x1fae19287ea8fab 0xf6e1ed844507bd)) (q (w 0x4f2131c4d504c5 0xc7c120413d8092 0x113442c43df8632 0xd3425984b70fbe) (w 0xb4242cc0a703b6 0x12dc226814710e2 0x29c0ed87110fbe 0x231406a48cd869a))))) (q (q (q (q (w 0x11b42f98606919f 0x234607781968be7 0x2262469c4d70931 0x2ca44cc6930d22) (w 0x1d0c1e7482d905a 0xb6a3a1c15702a6 0x235e1a988d58556 0x14ee29d85bf06c5)) (q (w 0x6b22dfc3ef0765 0x1d5c16048d98306 0x236e30d86e1064a 0x134a46ec41b07b5) (w 0x176c42048df8836 0x238626a84988bb7 0x238e1828309071d 0x5460a8815d0861))) (q (q (w 0x11aa41ac4371069 0xd4171472f8e5e 0x2ac37c48e58062 0x1c22473c00906e2) (w 0xedc1da825307e2 0x118c10c836684a7 0x12241ae84c086cf 0x211e42384c291d3)) (q (w 0x1c222c0c5810421 0xb42475c35d06be 0x9341c848ed88a2 0x7fc11a48ef8726) (w 0x13c4298810e91e3 0x23d62a085b891e7 0x139428148c99192 0x116447044e58086)))) (q (q (q (w 0x78c2ab87448a07 0x3522abc10b082a 0xc9a470c14b0292 0x10b247bc5370b6a) (w 0x103c26088f984d6 0x18342fc86050d5a 0xd5c1a9858691f7 0x13f437085a291fb)) (q (w 0x18422d1c6110c0e 0x163e0bd84690b1e 0x84247fc20707b5 0x1f5a480c5870ae2) (w 0x26405a4903811a 0x241e28e80b4920b 0x1602484c3f50e11 0xab42c445818382))) (q (q (w 0x156c39d82dc9217 0x1cee30286910c22 0xed2486c01501e1 0x1e22487c1370276) (w 0x149c29c47898416 0xc74251491181e2 0x6723ecc7d9090a 0x103438449138892)) (q (w 0x245e24184a4922b 0x102424188290985 0x24661ac838e9053 0x246e1f883ef0e11) (w 0x164634e869f0b21 0x206a16cc2d90ef5 0xb7a34ec095011e 0x207c1d9469f86b2)))))) (q (q (q (q (q (w 0x23c0ec481f876e 0x5f60be8192923b 0x1dca2f9c0990be5 0xc0c251477385e2) (w 0xc6c2ff491f890a 0x1292490c3910726 0x1c22491c4870392 0x120c3bd49258266)) (q (w 0x10c2828538924f 0x16e41954505826e 0xbdc1cc45418a82 0xa401384fa8b73) (w 0x41c0d9812489f7 0x24a605b81ad007a 0x14ba05ec1bb0179 0x93421941bb8a02))) (q (q (w 0x128c126842c9257 0x17e4303861b07e6 0x6ec087492d8c1a 0x236e15288da8377) (w 0xf3a497c107035d 0x24c6204877b086a 0xf3a3c4c10d0f11 0x482499c15902c2)) (q (w 0x9ac2184105820a 0x135c2fd426b84e6 0x70410582dc926b 0x7bc3f082c0926f) (w 0xc1e18385fc8fc3 0x1292195c23f0655 0xd1412343f987f2 0xe243eb4939866a)))) (q (q (q (w 0x181c37082a50586 0x2f4041493b88da 0x7042f781830107 0x7c427d82410a42) (w 0xb1405a884304a2 0xa9416e826f0586 0x243c1fc40bd8d06 0x13020c1c35d113e)) (q (w 0x24f625a83f98902 0x15d249fc25103e9 0xb7405a826f0026 0xb1412886831086) (w 0x6624a0c2a50586 0x4ac2b049438942 0x236c120412b839e 0x15861ae835f0906))) (q (q (w 0x9c613482710859 0x2516192831d0b0d 0x5f24a3c3470c79 0x8ec195417d8392) (w 0xb0c49f82c48657 0x252621c84a2927f 0xc0c2a082551255 0x135c31e492b84d6)) (q (w 0x6042fe494b8c8e 0x253e0d385fc929b 0x14ea4a6c4871299 0x1e14254495184de) (w 0x99447084028f0b 0x76c24780d5096a 0x7bc49b824084cb 0x208416182c10122))))) (q (q (q (q (w 0x58421848e1854a 0x6040f2838b02a6 0x22a40d780b70ada 0x240401680290482) (w 0xb0447082dd03de 0x147437086910bf2 0x181c302860d0ab6 0xd5c1a9846d0c22)) (q (w 0x1d4c32248e1854a 0xc2c23686070c36 0xb740f7826f0a76 0x181437086910582) (w 0xa94470846d0c0e 0x18dc04c87268617 0x23860bd88a88e4f 0x3f441849539146))) (q (q (w 0xfac40681a29063 0x7b41e083c308a6 0x181c370861b0582 0x3f4322808d08da) (w 0xc2c31f82a50e4e 0xf411a430b9056 0xb0416e820703da 0x14411a480d854a)) (q (w 0x203405b80e30c6a 0xb0416e81ed040e 0x181428e86e10d22 0xbfc23686110c0e) (w 0x119416a82bf070a 0x1cb431e42ff854a 0xa9439382ff1296 0xbfe1858647091e)))) (q (q (q (w 0x254a185c1e9025d 0x1540104727854a 0x203621c81928e5b 0x1814348826f05b9) (w 0x43a415c2a508ce 0x44409149538792 0x15c02c840292ab 0x237a4abc0d5096a)) (q (w 0x1f7246fc45f03d2 0xc0c04b80b709f6 0x156c18f83890642 0x181434886110a3a) (w 0x24ec17f835708ce 0x1e4e15287929277 0xc94181882b0a75 0x105a415c64505fe))) (q (q (w 0x55c04b8091126e 0x10b449582c50b0a 0x93412885c10b8a 0xd8c37086910bf2) (w 0x181c302860d0a82 0x1e4c1f5846704de 0xc5c15281db096a 0x126c49d82ff0606)) (q (w 0x55e49d882b091e 0x14ea20bc0fd1115 0x15061818321064a 0x16163c9826f05fe) (w 0x2da0abc1570c6d 0x20c2f745c1807e 0x65c162801909d6 0xa94470817b0e4e))))))) (q (q (q (q (q (q (w 0x184427e855b0c1e 0x20e29086070dc2 0xc7c23388fd07be 0x55c17f830306ae) (w 0x2f605e89408a43 0x181c37086050d22 0x183c308855b0a3a 0x4ba415c46d0e4f)) (q (w 0x35406780570182 0x228c16248fd83aa 0x14ec1b182510b8a 0x20c2db453b8606) (w 0xc0c29d832b0b7a 0x181c37082a511c2 0xbfc2c2852108da 0x254c2fe408382ae))) (q (q (w 0x113c07e895682af 0xbfe0ed819f034a 0x20e3cb80830c8d 0x91a195c33b048d) (w 0x43a290c3790702 0x23642f7853b82b2 0x17c22787028b0b 0x3540cf82ff01ea)) (q (w 0x1e5a17fc67f034a 0x16aa2dbc08306b2 0xe9c0d183bf038e 0x10f40c1863f01fa) (w 0x22a432081af02f2 0x25c0e08937005a 0x2f416e808d0122 0x156c307835f054a)))) (q (q (q (w 0x1a1c37086110a3a 0x1a4424188db0c36 0x119c30385610c0a 0xbfa05ec6370106) (w 0x19140ed894701d2 0x2f4415808d0c7a 0x1f20c1c6370b6e 0x3d408e805f0536)) (q (w 0x12f40f1815680bf 0x17a08ec1ab035a 0x4740bc81a30d62 0x14bc124824700d6) (w 0x8c0e084e90482 0x77c06f405f8016 0x4bc0bc806d0356 0x16c05781a3048e))) (q (q (w 0x17c00380fb00ba 0x33c06080c3017e 0x76c4a380e901aa 0x19140468091012e) (w 0xb543c9882b0c7a 0xd7c1ae8351054a 0x18442ad86050106 0x2f40c1863708da)) (q (w 0x84202dc7970b6e 0x17e08785310afe 0x1ae04880970381 0x1f82036c4110985) (w 0x2f634386e10746 0x1602087c411085d 0x4dc079415784e2 0x16241e482108307))))) (q (q (q (q (w 0x6ac29884bd0afe 0x1e4c1af811d035a 0xa94470817b0106 0x181430386110ab6) (w 0x16e3cb805b08da 0x82041c78707b1 0x157208ec3c3110e 0x6d40b0829b8276)) (q (w 0x1a0437584a70946 0x1d5217fc4830642 0x1db22b0c4350742 0x18c417f45ab81f2) (w 0x1a0c2d484f50c36 0x81c45c42ff86b2 0x1ac602d86428b6f 0x125e09784970c25))) (q (q (w 0x117c46f841b0fe1 0x247c13783628c27 0x1774348862105ba 0x44c30943638bae) (w 0x146c27a89408c27 0x1c0e2aa85590dc2 0x4ba3aac4090f19 0x74c44e879d0eda)) (q (w 0x74e091812702ca 0x125a3c6c41b1045 0x1e240e044978ece 0x1d9a3c9c67b0482) (w 0x1e5e0d287a10f1a 0x74a3f0c817076d 0x110430f41d381fa 0xf408381228fe3)))) (q (q (q (w 0x43e3e5810e902f 0x17f41e781a70985 0x21042eb86290d5a 0x1602415c3a30812) (w 0x7bc3f04581805a 0x1ac2758241128a 0x10ba3f0c091012e 0xfb441548878262)) (q (w 0x209c3f3482b8906 0x22520c0c48b0302 0x28c2f1800b020e 0x244c0d081c7013e) (w 0xa94322882b01d6 0x1ed426d86fd0892 0x24dc2e28362904f 0x21042eb86910d06))) (q (q (w 0x24404b81a101d6 0xd8e1f682a5011a 0x28c005804912a9 0x244c0d08767013e) (w 0x8242a045c58892 0x1c8416e86830586 0x21042eb85df0d22 0xfb41b185c501d6)) (q (w 0xe1415288270cf2 0x136c37e844908f6 0x1cac320863f0f6a 0x12444943638d62) (w 0x90c10282328a83 0xf6c0b3889b102a 0x12408a82e9043a 0x116426a847885d3)))))) (q (q (q (q (q (w 0x61407a812e8b8b 0x175e3b3819f034a 0x18f417fc2ff0c89 0x18a43c9472b86c6) (w 0x15cc30c87eb0d22 0xe8c19082a50952 0xa2410485a68f27 0x16dc46e45a786ae)) (q (w 0xfb408980eb0ba2 0x190432385d70f2e 0x2c05f80dc8b6f 0x15402c81110a42) (w 0x5d40338077024a 0x38c31a81e900a2 0x3ac3f0407781c2 0x71c3ad81a50046))) (q (q (w 0xe8c1f685a70f26 0x25c04882a50b6e 0x2342eb80770f36 0x191431f83210c8e) (w 0x7bc0f8883680ef 0x10d448783b3076a 0x18fc1f687530952 0x168439085dd0c46)) (q (w 0x1b14161835706a6 0x18f403b82a50642 0x1914358872b06c6 0x23a4104824080ef) (w 0x190420486f1017a 0x16a401182e900d6 0x3ec341863f0eb6 0x76c31885e9034a)))) (q (q (q (w 0xa9415f808d1156 0x2a035c3590b8a 0x190433f870b05d2 0x2f62e282bf03b6) (w 0xfac384888704a5 0x24f4245810b0412 0x10243bd89310de2 0x2f40ed863f0746)) (q (w 0x1b1418b831f0632 0x1a1c2f385f90c62 0x1a0c2d485ad09ea 0x18f4323835900d6) (w 0x1ac41b180770b8a 0xefc0fc888c80d7 0x111448983c100ef 0x7aa0f8c0fd0dfa))) (q (q (w 0x20c43d081eb845a 0x105a129c47d01fa 0xf3a174c3a703d6 0x24221b1c40d0216) (w 0x112412943b587e6 0x1912129c0fd0342 0x7ac1e0448b8642 0xed425481c70f3a)) (q (w 0x18a44a6862306c6 0x166c390835706a6 0x158432082c30d8a 0x116423e864505d2) (w 0x18f424582ff0c8e 0xa940f88253011a 0x7ae03580fd0d62 0x165a0f8c4db0f69))))) (q (q (q (q (w 0x1cca129c00b013e 0xd6432342e983b6 0x124027825285ff 0x18dc03581eb03a6) (w 0xb14008876e80d7 0x94e0ae84c283d7 0x190a20fc41f09a5 0x1ae02d806b0362)) (q (w 0x1d3a290c31710e9 0x21d22b0c45909b2 0x1ac31b4597868e 0x63e0c783b680d7) (w 0xb741af80291201 0x14542d480b50d06 0x26c0ab459b854a 0xb741d1802d0126))) (q (q (w 0x17f42fc81ad032a 0x18842ad84fd0d22 0xa9436186250c32 0x6ca04dc17b07da) (w 0x9dc1114157831a 0xf6a111c2350472 0x82436e45b7880e 0x1c0c35345c586be)) (q (w 0x3e43d981208bcf 0x146c39089408cff 0x153e2a4854f0d22 0x1cd237ec0990d1a) (w 0x11141e0470b88a2 0x1cce07f82010e57 0x1a0c0d6826f0b01 0x1ea22c0c2a505ba)))) (q (q (q (w 0x59408b474f907e 0x2bc00380a8822f 0x26c2a74007810a 0x1c2204dc0990d1a) (w 0x1714054c325063a 0xa941f683a30ec2 0x120c2ab84090906 0x1d7c1d682c4815f)) (q (w 0x166c38c86e10b12 0x2bc3b08325063a 0x5ec04c82a507da 0x120c04d81cb0392) (w 0x3cc00c81ea8137 0x1f1a057c4ef0a4a 0x166e0d681eb82b2 0xd6436245c58d4e))) (q (q (w 0x38c14a83948edf 0xb0c371838e8f27 0x1e5e2a5868c8dc7 0x26c2b0c5610c8d) (w 0x2ba04dc06b0d62 0x1d7c35381ad02b2 0x153c38181c90396 0xa940bd809b0dfa)) (q (w 0x26e322806b0132 0x1a9c0d681cb03d5 0x1c841ac855b0aa6 0x26416186c50b4a) (w 0xa9431e817b0642 0x191404d806b015f 0x82c10481d88137 0x7ae10385b683b3))))))))) (q (q (q (q (q (q (q (q (w 0x65c49f80190589 0x15d22a9c7190dc2 0xb141618001063e 0x1f2000c6e10aa6) (w 0x217c341455380d2 0x43410587468aeb 0x106c0f484ce8b6f 0x4dc09544cf88be)) (q (w 0x26a3cdc1b50e07 0x1b223d9c6b10d6e 0x1ac404d849b06b2 0x13dc2aa46b18f66) (w 0x4c013850489ef 0x2d4346875f058a 0x147427e86e1035a 0x16a40f081e30ab6))) (q (q (w 0x1a0c2d980e30b62 0x26436d817b105a 0x16c15287b30d62 0x26e04d849b00d6) (w 0x12ca045c4490115 0x2fc15e450583aa 0x17341c940898112 0xd3c19542bd885a)) (q (w 0x12cc20983f88657 0x1a343af81c7026e 0x16c427a84fd0c62 0x78418b8319063e) (w 0xd642ba86c505b6 0xfe60bd8099054a 0x16c425984fd09d9 0xa9436282db062e)))) (q (q (q (w 0xe2427b44138132 0x13440ef86950d4e 0x123c22c841306a2 0xea276c099054a) (w 0x112c24086310fda 0x104c320848189ea 0x191c1ac83f905b6 0x209227bc2a509da)) (q (w 0xccc3b8824701c2 0x2ca199c3170686 0x12cc07081c70f2e 0x104c1a883330736) (w 0xa9417e84770886 0x13dc31e83338132 0x1d1a035c06b0136 0xf641eb8107040e))) (q (q (w 0xa0414180da8687 0x3643bf40db883a 0x10940b4816b02da 0x120434140d981b6) (w 0xea06dc3590826 0x1244123403b880e 0x232c160416d8b26 0x91a1cdc3170956)) (q (w 0x304061812f083a 0x354067805900ae 0x33e35b88330736 0xb1206dc0db0c81) (w 0x13f4370875f075e 0xa9434185b10b52 0xe6e1ac806b0132 0x18d43708007019d))))) (q (q (q (q (w 0x38c0e385a901b2 0x20b437e868301c2 0x12e41c282d5057e 0x18fc4198099031a) (w 0x36c15283590736 0x142c03040078c82 0x409b82750a02 0x16a42d683190ebe)) (q (w 0xe340da810b078e 0x1a0c362854f01c6 0x1bf42db85d90aea 0xd64152817b105a) (w 0xf84000c4090132 0x2f2003c06b000e 0x74a030c1b10752 0x18431f8417045a))) (q (q (w 0x18dc32081b108fa 0x12b43ce4061800e 0x11f411683c10786 0x11e40d880fd03a6) (w 0x18dc03083e10c7e 0x18da003c06b000e 0x1b2432384ed08f2 0x1b2a003c49b000e)) (q (w 0x18f2003c0070d6e 0x1b5c31b833307f2 0x116c32084590c8e 0x186003847308e2) (w 0x116c32083e100d5 0x12417440bd800e 0x18f4000863703a6 0x2f431f81f10e66)))) (q (q (q (w 0x116c323864100c2 0x6035800708b2 0x1e10081030781 0xf62030c3e70cc5) (w 0x3fc445406b8836 0x60c34640bd8402 0x1c9c23540cf8ebe 0xf9433640d98132)) (q (w 0x190c06c863681b7 0x1d7403541038002 0x1cf2035c45f025e 0x10741ec418383f2) (w 0x124c123812f0eba 0x1bd20e9c4430922 0x105c0f684b3062e 0x3f439f876d03a6))) (q (q (w 0x18fc32081db074e 0xa9408183e707ca 0x74e000864300b6 0x68c0bcc1790b01) (w 0x24404b855b0d22 0x1bdc3088605011a 0xefc0f684ad08d6 0x190407e83a7082e)) (q (w 0x40c1f383e50c7e 0x4321805b03a6 0x40e19d84b28003 0xc2a0e9c10703d5) (w 0x52c06641e783ce 0x7ae14c80788297 0xe4a0f8c78b1081 0x102c48a42758516)))))) (q (q (q (q (q (w 0xa7c02c82668517 0x99e1fe81f9069e 0x1f8a174c2f106cd 0xf943d7430b88c6) (w 0xcee23187fc8667 0x16121b3c10b0e85 0x7840c040038006 0x7c61f081f08303)) (q (w 0xb441dd814710e1 0x67c22784b508aa 0x76c05381a5069a 0xebe42c88cc8737) (w 0x10ba044c0c30111 0x1fcc1e843bb8276 0x1e0c21e8746878f 0xfe6100823487b3))) (q (q (w 0x104e1c081e9083d 0x15c0f5c06903d5 0x91c20e8724883f 0xdce14b8372889f) (w 0x1c1206dc3e701b5 0x2282238c61109fa 0xad4389447389b6 0x145c05944818142)) (q (w 0x15405280d48957 0x4e4098843280ab 0x51c0a0812081ab 0x226c0968104895b) (w 0x4b622d8472820b 0x80e1d380ff0405 0x11ac20388ff0e75 0x1a4c49786ad108e)))) (q (q (q (w 0x205c05a44739096 0x18442ad851d035a 0x5ec37f80eb08d6 0x13b623281b30c6e) (w 0x6ea27bc2ad11e5 0x56427d8137036a 0x1a9c0d680b51092 0x156c28e84fd0d22)) (q (w 0x1bfc23586110c0a 0x74c376450b82f6 0x145e34f889903a7 0x1fa406080d10805) (w 0x3060bb8175025e 0x18e2068c0a10a99 0x1dfa096c643025a 0x5d406083a70106))) (q (q (w 0x2c08a845b0242 0x71c075805501a2 0x1561a68195032e 0x226416d81e309ed) (w 0x145a041c691114e 0x3061ac86910d5a 0x38407180550c69 0x152405a80b3007a)) (q (w 0x1b5436d80c10a26 0x4b435e863d10d2 0x13b424d86430c72 0x15631b817b0002) (w 0xb7a060c45b0e99 0x4b60d680d1805a 0x302276c34d0a09 0x1b3438940c189aa))))) (q (q (q (q (w 0x22a401682a30d3e 0x6b40f1863911e6 0x18142ad86910d4e 0x5ec000846b0c22) (w 0x1244159876889ef 0x13dc3214491869a 0x23c04a808d078a 0x20a27bc0550c6e)) (q (w 0x20e348889901a2 0x8e4166821d0add 0x2a068c2fb046e 0x7422882b50066) (w 0xbec06882cd05a6 0x107440a401d88b6 0xacc0fb83d7048e 0x1c4c169822508a2))) (q (q (w 0x119435e834d003a 0x12e4046800108b6 0x431c805509ee 0x40e081824681a3) (w 0x89624784cf09d9 0x100a20ec0d10c8d 0x23740ea867d095a 0x1c4c45e822703ee)) (q (w 0x8b41a6848f05a2 0x100e1a682d10e26 0x2fc33e88c301a5 0x4f4089800b03aa) (w 0x22f420181ff03ee 0x2fe1a6848f05a2 0x4ba069c4fb09c9 0x75433e81c50802)))) (q (q (q (w 0x213c265841b048e 0xa8c22882b30686 0x117c24780bf08aa 0x6cc0bd808d044a) (w 0x18e205fc055083a 0x2fe05f813d8002 0x7dc1a1844f1029 0xb4c15184510566)) (q (w 0x116c17d801d0e26 0x23405f817b069a 0x140a00ec0d100aa 0x7202ac4190702) (w 0x40a00ec0bf0182 0x133c02a81d504c6 0x7432a84d5091e 0x7605f80d10002))) (q (q (w 0xd7446a40558c6e 0x30615682da817f 0x1e2068c0e711f9 0x9e4123410380c6) (w 0xacc16541b384b2 0x152c42441c5866e 0x10ec1e341d58166 0xf6421f8747035a)) (q (w 0x164c13082d2844b 0x240a12cc48f0d52 0xbdc1cf825901c2 0x966247833f0b26) (w 0x111c15188af0bf5 0x21240ef808d05a2 0x184427e855b0d4e 0xe5a131c6050d22))))))) (q (q (q (q (q (q (w 0xe5a14bc2f7052e 0x1a9a14ec2f7053a 0x76c31b43378da2 0xe7e22f864086bb) (w 0xcb21e3c4090dd9 0x233c33e432d91ea 0x82435d43d9869a 0x102447444018816)) (q (w 0xe29980028807 0xa2419682ab0f29 0x126c1c9839111de 0x5c4494441d8002) (w 0x172c19682550866 0x10fe23280010936 0x2dc04a808f01a5 0xd4c21f82950166))) (q (q (w 0x5ec0c6841d06ae 0x173c30286910a3a 0x156c30685f90c1e 0xcb2069c46d0c22) (w 0xf2c104842d04aa 0x424d838f0c82 0x7940da8848883b 0x24040ec856d012a)) (q (w 0x1074144828f0bfe 0x30416f82db0556 0x63402a84b9025a 0x173c302869109fa) (w 0x56430685f90c1e 0x156c353817b035a 0x70220ec46d0c22 0x165421fc095011e)))) (q (q (q (w 0x113e2b681e5036a 0x1e406e80c701a1 0x91c14c80690ef2 0x14422782410492) (w 0x18d43c4834d0922 0xd441ab83530c82 0x6b40ef8159083a 0x34c07080e30d4e)) (q (w 0x18142ad86910c52 0x11b40bd80550c22 0x134a03cc4b9031a 0x10b420383cb073e) (w 0x126c1ca87dd04aa 0x1e4c28840c7891e 0x18dc1a6871f07b2 0xd4c0ef80c7070e))) (q (q (w 0x17bc16e835106ae 0x1415680c111b2 0x23400784fb06ba 0x123c00080b3016e) (w 0x29c38f8264800b 0x3841ae8637069a 0x1a442e785f9000a 0x183c306855b0a3a)) (q (w 0x1e423786110c0a 0x1e614c8552800b 0x17a063c57f0a61 0x10dc32388350ef6) (w 0xb7c16d8159005a 0x1a4400288a71132 0xbfc23786050d5a 0xb5c1e64005800a))))) (q (q (q (q (w 0x4c1dc405f8876 0x3f443040138022 0x34e1f2864081a3 0x18fa156c00500aa) (w 0xe7e00282ff87ce 0x141cf80d101a5 0x23bc1964005855a 0xacc3b540d18722)) (q (w 0x8e401a822e855b 0xe7e149842c806b 0xb5c1ecc4bd129d 0xf1c37888470f52) (w 0xf6442342d78812 0xb5c4a543d98d5a 0x1b3c0e3826285af 0x98e002863d067e))) (q (q (w 0x96600282590c79 0xd4414b829d02d9 0xcfc12c8647078e 0x1ab434880050c7a) (w 0x1ab416b84670c0a 0x119c30286910c52 0x1406d863f0746 0x5b6098833281b7)) (q (w 0x20f212cc20b05bd 0x18f214bc0fd1166 0x7f4131429d800a 0x144a5864708da) (w 0xf2402f83d8800b 0x6b420487770dda 0x1a44308855b02f6 0x11b430286ad0c52)))) (q (q (q (w 0xa5c31b4005800a 0x36c14e833f000a 0x154002c64101a6 0x114422388be80ab) (w 0x12d42f881a281b7 0xa5e13084b484c7 0xbdc3d880db0b19 0xa740028055014e)) (q (w 0x19f41308262800b 0x1ee4169844d08aa 0x29c1cd81db08ea 0xbc41704055869a) (w 0xbcc43741db86de 0x98e372861e84c3 0x1d3a14ec61b0951 0x19ba16bc1e30216))) (q (q (w 0x1eb43ed439b89ae 0xf66002863a878f 0xdb4178821305c1 0x113e4228744883b) (w 0x76a23ac46111a5 0xdc42cb41db88c2 0xd6c20784c68923 0xab619c82ac895b)) (q (w 0x3e05b800f0165 0x82e086820b0449 0x132e230836f1269 0x12dc25a848f09c1) (w 0x9c01483d0896b 0x115417043d1816e 0x16c31d44498892 0x133e147860a896f)))))) (q (q (q (q (q (w 0xcda269c28b0859 0x14325433782f6 0x1afc26144e58002 0x95447b44c38906) (w 0xd86351836089db 0x220223ac36f08e9 0xa0c45a4345868a 0x37e06f846104fe)) (q (w 0x24c13fc2a90585 0xa0e2b281ce8127 0xaa6280854702e5 0xf3a27bc1e10fcd) (w 0xc6c400420f841e 0x1b8430d87628a07 0x2342282c46b0c0e 0x3bc38c86870eea))) (q (q (w 0x145e2ce82dc8a27 0x13c2298c58b064d 0x1092278c091012e 0x14ce1ee83d702d2) (w 0xb2a2a5c571041d 0x3b4406454d8682 0xb2a2a7c5af0396 0xef439a455385f6)) (q (w 0x112c12f8296877b 0xa5e04784e884bf 0xf3e1e785e50a69 0x1a32081c0470205) (w 0x202a274c2a50a2e 0xc8433c4517842a 0x159619183948a6b 0x1b0a2b6c4fd0e6d)))) (q (q (q (w 0x13f431081930872 0xfb442085e10bba 0x2ac056800a8adf 0xf5c14082e08aeb) (w 0xa04171457f88c6 0x9bc480458184fa 0x162e2cd81aa8b0b 0x11ba2c6c3410b71)) (q (w 0x9e428b459787ce 0x90e1eb85330486 0x1a4444c879105bd 0x160406b839c87af) (w 0xe762a5853881af 0xb9a28bc4db08ed 0x21dc3e783770ffe 0x7c00545338562))) (q (q (w 0x1c6c40180ab09ce 0x139e158845d0a66 0x111c1a4883d0b25 0x136c19f88a10886) (w 0xd26055800a867f 0x2102223c5750df1 0x4c61f883330262 0xfb4199c3e10fb5)) (q (w 0x7840f1855c87e3 0x152e2c886808a67 0x12ac1ca458186b2 0x8ae11582d2872b) (w 0x1a3a169c4830e5d 0x9de13c82770d36 0x117417782b105c1 0x214c0fe870a8957))))) (q (q (q (q (w 0x81c1e6459185f6 0xf36151843b05c2 0x8641d3816907b9 0x5a6210842508c6) (w 0xd221cdc36f0735 0xb02210c2e30df6 0xaba160c0970baa 0x215a040c3090102)) (q (w 0x28416842218442 0xb2a157c1fd056a 0xb8c3fd81f70696 0x2b415882ed0436) (w 0xad648789108437 0x86c168c0a50d41 0x2194042800a85c7 0x2b411040398072))) (q (q (w 0x8861a587fa810b 0x1fea184c1370771 0x22a110c2210e02 0x15d43ff82e50622) (w 0x86c0ff800b0842 0xac416682210562 0xac443582b1059e 0x1ea10dc2e30117)) (q (w 0xbb410d406380c6 0x86e24a842280f7 0x13440df816b0931 0xe43fc416b891e) (w 0x7e15882ef003e 0x47c1ee82291115 0xe622d83a70236 0x1bfa0dfc095052d)))) (q (q (q (w 0x2e605c80950022 0xca2081c29f0205 0xc3a110c32f047a 0xaec18942298576) (w 0xefc0a481a2852f 0x28c01042e38202 0x27c051800a8043 0xa6e0da829a813f)) (q (w 0x31e10880c70a75 0xc3e0d5853b0359 0x1532160c2c1058d 0xdec13b431185f2) (w 0x37e1c080de84ef 0x31a189c21f0afd 0x93446440c7805a 0x90e22d8242849b))) (q (q (w 0x2a194c3e307a1 0xcbe3cf80bd817a 0x25c048817905c5 0x7e43938405011a) (w 0x25e07e8417077e 0x18da0bcc2ff00b5 0x156c1e283a7012e 0x11ac30286910c22)) (q (w 0x34c000817901b2 0x4e439b409780b6 0x184427e81cb122e 0x1d2206cc6070c36) (w 0x14dc2da83b5064e 0x18b41c182da82f3 0x18ea171c3590ef6 0xf4631c83b9812e)))))))) (q (q (q (q (q (q (q (w 0x120c3a944178c86 0x126610083c08843 0x6de0db81b50355 0x14ee23183a70dcd) (w 0x2212081c0590205 0x161416d454d8142 0x6c43c7457f85ba 0x4002864e8b0b)) (q (w 0x36606c846a8b27 0x1ffa2cec3411099 0x30c44745ad868a 0xacc198883c8b67) (w 0xf2e1e586ec8b6b 0x1502246c1bd0919 0x175c24b809f01ea 0x16de10b82368a83))) (q (q (w 0x176a1e3c3e3078d 0x67c0d081c701d6 0x17fc2b2419f87da 0x24841ab83530482) (w 0x14de29b85c28343 0x14f438485770fb1 0x13c429e424b8496 0x47c12e83c289e3)) (q (w 0x47e0fc8717045e 0x129a2b2c4df08ed 0x93c251429b8536 0x86a253c323071e) (w 0xbc42d6421b848a 0x10c409a82a88aef 0x113c2364135885a 0x113e12887568553)))) (q (q (q (w 0x12322d6c0170a6d 0x6f60de84bd0a7e 0x91a246c6f30d19 0xe0406e45b986ee) (w 0x20d444f438183ce 0x1d543bd45c38d0a 0x175615982468b9b 0x1ad22ebc731059a)) (q (w 0x26427c45db814a 0x72c3b7859a89f3 0xc840bd88490d4e 0x1aac2d284fd0ab6) (w 0x21fc005459b8132 0xdae1b585b28b4b 0x105408583670a1d 0x143a2d9c1e302b6))) (q (q (w 0x1054085850f8352 0x1c322f0c1e302b6 0x31624a8375018a 0x7942f8c1c91091) (w 0x150c0ec856b012a 0x10dc1558209094e 0x13f416d80c105be 0x181434886070c36)) (q (w 0x42c353860f0b9e 0x11ac308855b035a 0x564381456b82f6 0x17ee0d681ab036e) (w 0x1aca305c33d0e01 0x5fc48546638156 0x19be3d389168cdb 0x22422d1c0990b45))))) (q (q (q (q (w 0x182a33ec3eb03da 0x248c384460b85ee 0x66609c81988d03 0x2a346c1cb122e) (w 0x164c32d401b8036 0x139627286568b27 0x50c1df81490295 0x52604a891c8287)) (q (w 0x115a0a5c297048d 0x216a14bc4950576 0x44c46e445785ea 0x21342a6800a8d1f) (w 0x1a6e0e081a08d2b 0x90a351c34d0ff1 0x90a354c2f50432 0x189c45d46b18f0e))) (q (q (w 0x264323863b0d56 0x42cd86448c4f 0x435586448d67 0x124473800a8d57) (w 0x153619c854c8d6b 0x1afe15882ef0595 0xa72014c0290afd 0x1d6c1f685a9038e)) (q (w 0x87431f8683013e 0x184c34783a706a2 0x18dc0d885410f1a 0x4322859b0642) (w 0xa7632384650d7a 0x173c2a0c7930c69 0x6b411b85590532 0x10641ed81070236)))) (q (q (q (w 0xce41a58247042a 0x1dac0d94215862e 0x8dc1ed80db0596 0x1a5410e8049022a) (w 0x166c31c878f042a 0x1614322863702f6 0x36e323829d0daa 0x8d41ed81b3046d)) (q (w 0x87402481150367 0x29400542158d2a 0xac404286a30902 0xa762d78680814b) (w 0xea20cc8ad0efd 0xcc3d5457f8742 0x186c3c287c48067 0xcb2309c32107da))) (q (q (w 0x5aa181c3930606 0x7a406e416b89aa 0x40c00540dd80ce 0x15c24b404d809a) (w 0x2022066c0dd019a 0xdc0d944d5914a 0x161431b40318062 0x6ce000863a806f)) (q (w 0xbd401b45858c72 0x1a3e25c84de8d03 0xc940f7859f0ea5 0x18f417e80368b3f) (w 0x11e434780da8d47 0x126c1c2863708b6 0xbd431d44798d46 0x11e601b84790d1f)))))) (q (q (q (q (q (w 0x11e40d9c1b30c89 0xdc23286bd0d02 0x63400e863a806f 0xbd4340c03708f3) (w 0x9f408c877e8d47 0x66e0cd82c48233 0x63400e80a50c75 0x29631c86a3006e)) (q (w 0x41c0d681ed0335 0x4643bf82a31116 0x2640bd821f0626 0x1e3c01b83a7014a) (w 0x1b5441981690d46 0x63400e863b0d46 0x13c38b4119806e 0xb84055800b0ff6))) (q (q (w 0x86422882e7010a 0xafc351845b0d52 0x1b543408119014a 0x1adc43440858d46) (w 0x91a042c0850d46 0x8dc13c8815095e 0x14ec08f80390226 0x2963c782190616)) (q (w 0x50c36f80e703f5 0x21c0c4806b0cfe 0x91c0fe82970112 0x294042845b0e6a) (w 0x208c264884f0972 0x21a401c832f074e 0x1ae3c78037031a 0x1ac0fc88c10d2d)))) (q (q (q (w 0x21426f878f0072 0x6240a5403990d2 0xe42a6820480d7 0x8a2004c2470012) (w 0x11f42a982cf0316 0x18e201cc2bb08b6 0xdc04286450c4e 0x22606d863a810f)) (q (w 0x21e04381198972 0x47e3d2811b08ad 0x47c31e803b010d 0x91c03580090072) (w 0x18f2004c45b08fa 0x8642574039810e 0x137c41184070072 0xe64348085048e))) (q (q (w 0x2c12382b30bb5 0xee01c8009043a 0x45408d88f10015 0x2401c803b07ba) (w 0x137a004c45b08fa 0x2144348009109e 0x56401381ba8013 0x156c28e86a7016a)) (q (w 0x1d1c0e581c90b62 0x26415284e905ba 0xe60bd86570c96 0xdc31e859b0c71) (w 0xee31d80850c8a 0x16e4035c45b1005 0x114422d821905c2 0x12e4044863c810f))))) (q (q (q (q (w 0x21c434808509be 0xd2c2a940098012 0x20e2043c00903ee 0x2260fb86bf04b6) (w 0x46e3d2811b10d9 0x21408d811909bd 0x466434878f0012 0x46e02780490691)) (q (w 0x21c01d886d0dd2 0x18f408c800908a2 0x23ac31886ea8013 0xb740e581c909ea) (w 0x101c103814f09d2 0x116c1a182430d62 0x214322803702f6 0xd1201dc647054a))) (q (q (w 0x21f412385a9115e 0x112c22883a106d6 0x1d8418b83730076 0x26431f83ed0b3e) (w 0xa9432380e90906 0x18e404280090c8a 0x72c433403b806e 0xfa42f683a50a02)) (q (w 0x179c04d81e303c2 0x120c01d83a910d2 0x5ec1e284650c8e 0xdc04c80850c8a) (w 0x244378639054a 0x414212403b8c76 0x12412285b507b6 0x1a5410a821d022a)))) (q (q (q (w 0xdc0c683410b3a 0xee01d800910de 0x224158806b048d 0x201a035c00905d2) (w 0x1354052806b0d6a 0xec10c800905d2 0x127c3b286bc8013 0x6fc2c48337093a)) (q (w 0x6ac2bd85550d26 0xf7406382110742 0xb7416d820704de 0x5ec22d83c508ca) (w 0xdc04280090c8a 0x7240dd403b820e 0x6fc0cb884901da 0x1a9c18781590a5e))) (q (q (w 0xec2d8855b09fa 0x214322817b078a 0x15fc2c4403b806e 0x18c406d84831176) (w 0xe416e85a909ea 0xbec17e817b078a 0x214004864505ea 0xb401d4039806e)) (q (w 0x1a3c004403b8072 0x2d4192802880d7 0x1b8404c82c31086 0x192c1ac80da8053) (w 0x156428d84f50052 0xec0d685d90aaa 0x5ec1e2806b0072 0x191417d82fd006e))))))) (q (q (q (q (q (q (w 0x1af2014c0850012 0x1194014806b054a 0x41c20c40298012 0x18b42ad8383035a) (w 0x101c1ac88bb0c66 0x192c326883301b6 0xbec17e803702f6 0xa404280090c8a)) (q (w 0x2432282fd015e 0x260358037010a 0xe6c23a827701ad 0x6c431b402986de) (w 0x249c35787c2806f 0x9c4077824a8073 0xb5c38383331246 0x10241f686f11082))) (q (q (w 0x17e431685e50d0e 0x186c24185af0c5e 0xee1f089270c56 0x91a035c1ed0d11) (w 0xb92042c34506e6 0x2a043c2b90156 0xa9417140899012 0xda410d409b8906)) (q (w 0x1b4a052c00908b2 0x43427840ab886e 0xec416340af8216 0xd7c0f18178818f) (w 0x1bac36084f7125a 0x181c30d848311d2 0x35e23586050d5a 0x18da053c0a70c6d)))) (q (q (q (w 0x113420940db833e 0x61c31b40ef8f76 0x466002813c820b 0x18da08fc1d70c6d) (w 0x67431b40f581ea 0x50e0d18636827b 0x18da0a5c1a50c6d 0x3ec31b40a38146)) (q (w 0x53e0c2863681f7 0x18da0c2c1d10c6d 0x40431b40fd81fa 0x61e38886368203) (w 0x18da0c4c7670c6d 0x1e8431b418b8f3a 0x67630b86368337 0x18da0cfc5bb0c6d))) (q (q (w 0xebc31b41a38fbe 0x6ae4898636834b 0x18da0d6c4970c6d 0x1c31b41b184ca) (w 0x760c6801c800f 0x18da02ac0550c6d 0x27c31b40218042 0x6363098636813f)) (q (w 0x193a066c0cd0c6d 0x83a0e8c6510012 0x206a0ebc3a30812 0x1f2c49241fb89ee) (w 0x23ec217891f036a 0x17e4303861b0cde 0x1ab437584c30c1a 0x120c234892d0c0a))))) (q (q (q (q (w 0x744000865a841f 0x135c178802883a3 0x1e040d640298996 0xbc43f742118312) (w 0x53c0c28142842b 0x8760ce85a48437 0x6220cdc19b0781 0x15ba066c0cd01ba)) (q (w 0x1eea06ec1cb01da 0x1a82076c2b105da 0x21342d2421f909a 0xac416680a105e2) (w 0x198c123422985e2 0x90e114833d0662 0xb2411888e50035 0xb3c0ff85a48037))) (q (q (w 0x22943ff836d0036 0xcc415882f1048e 0x6e1218229067a 0x1a4444c81d305bd) (w 0x181423984bf0d5a 0x22ec06b41d388d6 0x35e23586050d5a 0xaa20ffc0010c89)) (q (w 0x12920aec15d02c2 0xa643db41618872 0x8c613187488453 0x226434f83cb0105) (w 0x254356869106b2 0x28605088888487 0x1bb2114c0470451 0x1a6a122c6910d5a)))) (q (q (q (w 0x3e28d85cf001e 0x91a125c4f504b2 0x102412242598532 0x4040a1424586b2) (w 0x98e45283968203 0xd720b5c45902d5 0x24f421c81c70d16 0xadc1b542658982)) (q (w 0x250c2d14271892a 0x9de30884fd0132 0x6dc0d781090ab9 0x6be3ac81428213) (w 0x102421b88b70799 0xa5e28e889684fb 0xc22154c8a50ee5 0x128416342b38276))) (q (q (w 0xb26238846c8577 0x12ca166c77d0de1 0x1d12167c4b10e52 0x78c34986ad04a6) (w 0xb6e190850484a7 0xf544828027061d 0x33e06785250a5a 0x632a80010cc1)) (q (w 0x1bd423584370c11 0x76e10c81da85bf 0x203a067c17b019d 0x28c0a140ab8156) (w 0x6d60da87e685c7 0x17da173c1e300d9 0x91a184c3f30646 0x1902187c37506f6)))))) (q (q (q (q (q (w 0x136405243138012 0x7462c981d0814b 0x40a197c3e10801 0x1540d2410381ce) (w 0x3be23080ee80ab 0x3320d2c41505ad 0x39c10840cd81ce 0x136073804c8423)) (q (w 0xca20ebc3e103ad 0x16c06b42d78746 0xca607e83c081af 0xf3a198c56d0c21) (w 0x24cc0ae815b0216 0xaec2f9433386ce 0x1b8404c82770762 0x440cb42778c0e))) (q (q (w 0xb92008c095016a 0x1732113c2eb044e 0x47215dc6310bd2 0x192208ec0ff0402) (w 0x5d440842eb86e2 0xb741e483d4866f 0x140e8433d8876 0x3ca00ec2d5003a)) (q (w 0xcc04441d1802a 0xc2c1d3816904f2 0x65a019c21908c6 0x2132044c08f02fe) (w 0xce4062417f8e2a 0x316076817f095e 0x11f213cc32b0969 0x9f42fe4339806e)))) (q (q (q (w 0x48a13ec6290d5a 0x1c1208bc127022e 0x15a200bc019002e 0xd0e1f6854f1246) (w 0x4821b4c0451025 0xcc423640f781ee 0x15c0bb814c8243 0x51c09340f981f2)) (q (w 0x12dc31c41418282 0x53613786ba828f 0xb1a137c305060d 0x2642d182db0cfa) (w 0xc1e19086070dc2 0x1f402c8065048d 0x20640fa406380c6 0x9dc032c3f3002e))) (q (q (w 0x12e025800a80fb 0xc6c19184a109a5 0x9de24d85fa83eb 0x1414163827f00f9) (w 0x5ec13b86450642 0x190430386e10ab6 0x13f43af848d0132 0x18f4069846b0c22)) (q (w 0x3a413882a880fb 0xb0c151841c84ef 0x118413b83171272 0x11ac30386e10132) (w 0x11aa03ec63900fa 0xf4213bc645060e 0xffc07c407d80fa 0x6b4209824681f3))))) (q (q (q (q (w 0xd7413380f90c2a 0x50a13fc48f08c2 0x2b411343079206 0x1e19480070016) (w 0x2b62298455020a 0x2b605680fd060d 0x1344211841f03cd 0x113400341e781ce)) (q (w 0xad2003c1e70896 0xe8c3e8801906c6 0x181431486070d0e 0x67400341e788ce) (w 0x1e028837f08c2 0x6b41f5841304f1 0x119407580f50fa6 0x82113c35d091e))) (q (q (w 0x1c343ff80fb00ba 0x13c00540218466 0x1efc25a405d8092 0xc5c18c836504e6) (w 0xd7404e80ac84e7 0x38c13f8634815b 0x18f423084b9015a 0x1d440098042815b)) (q (w 0xd9428380b707d6 0xc5c18c83df096a 0x184428e805b08ca 0x231c1ae86070d0e) (w 0x18f4233860f0b9e 0x7b402880208027 0x172c1608635050e 0x18540ce80130f26)))) (q (q (q (w 0x12e446382d704da 0x181c37086110a3a 0x183c2e786050c52 0x18fc1d1863d08ce) (w 0x5c41b44013815a 0xfac462809f0866 0xc5c1c684b512ae 0x82021c0e108ca)) (q (w 0xe3c40f828703da 0x14412083650a56 0x15d406f4021833a 0x6c439681df0656) (w 0xb0c0f6808d033e 0x18d407082a70c3a 0x7bc2df40df81c6 0x102c0a6838e82e3))) (q (q (w 0x37c0b880210512 0x185411380431042 0x4c071863500a2 0xd74056863f0746) (w 0x16c25c8645091e 0x1b84308855b08c2 0x181431486070d0e 0x18342fc860f0b9e)) (q (w 0x4e31e864108ce 0x1e4c31a80070c7d 0x121c0f340078642 0x1f141f687530952) (w 0x126c19084e3000e 0x181c30d84650026 0x1904233860f0b9e 0x1e0a3807d0c7a)))))))))) (q (q (q (q (w 0x6ba009c04f0239 0xf0c1df81ed08a6 0x3bc0c481428043 0x15dc12380fb0892) (w 0x21fc138821d013e 0xbc41b780e9068a 0x34c0a3800700fa 0x3fc24c40078c72)) (q (w 0x1f614f82588087 0x206c1458367085d 0x64c04a81cb0942 0x5ec164808902fa) (w 0x18a430884fd0ab6 0x11a430685f90c0a 0x41c1ea408987ca 0x17c40e5881c815b))) (q (q (w 0x206a069c5950dfe 0xd0c49180df8bde 0x172a077c17b07da 0x1194463839304e6) (w 0xadc3a080bc823b 0x60c2d58247025e 0x14ec0898115074e 0x48c08d833a817b)) (q (w 0x156c04e80ad0432 0x11ac37f861101d6 0x26425c846502ae 0x9dc17f40ad800e) (w 0x2b431e81470b0a 0xae4018800a815b 0x8640ed87a309aa 0x105c08dc2f105d2)))) (q (q (q (w 0x2b60038465015a 0x2f20a1c09905b5 0x2f622f83a7109e 0xcac08a809f0421) (w 0x214442783dd0836 0xb7a08ac21908be 0xefc1e083eb03da 0x4f20a6c3a701fa)) (q (w 0x1854123413d829e 0xb8a0abc299053e 0x97c1db820501d6 0xe840ab823303da) (w 0x864028811508a6 0x181c3438007017a 0x1fa08ac0ad06ba 0x15e073805702ee))) (q (w 0x18d407182950239 0x183408a85cf0bf2 0xbfc236835d0c1e 0x2b416a84b90c7e) (w 0x191431e8007017a 0xff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1144053407936053374),(1,224870932463635),(2,139102516093015),(3,140203169316985),(4,2040039),(7,129661906276584401133518854),(8,1387262620415180805),(9,138553834242181),(11,169329421623301),(13,15101255893),(14,1139477233024032821),(15,1121518367771648213),(16,841870561786871402707760619572),(20,1148557008637272279),(23,15975195640698048151559),(24,8523377665533124206727),(25,9371986446866953461906),(26,118761216049287),(27,16711622708),(28,4686036001307275018300),(29,4686036001307275018293),(33,15369781381),(37,80274080735366),(38,118761014313105),(42,1139547610224959540),(43,114360820310152),(45,66527433515093),(46,1196169),(47,108202919607636519708975187),(48,1026943868463816800),(49,65894131807253458274287751),(50,51513832128341371639922343792664264722),(53,59543655386162644095090768),(54,1720444884831682607),(59,9298190461722317791396),(60,932341890627543176),(61,1761493),(62,14631444625),(63,77077286110168108206334037),(64,28715161434176124608938005),(65,15237582618118167650308),(66,8302034753247485034656),(67,1108007568621101203),(68,309521583627836574689952964644),(69,118761685950612),(73,1531274456545533971),(75,8120885333),(77,4686036001307006525525),(78,14967038078),(79,10000318516),(80,125908578640019),(81,10000310324),(82,140204444491995),(83,14295408692),(84,37782363340203724858834988),(85,314470019017617731374547206164),(86,1148534461332889653),(87,3800412117041284440085),(92,1261074419674251269),(95,188025011920983),(96,188022797295635),(98,1148538315999994069),(99,102762716512365694136131604),(101,66800826099900788803485832),(102,9408839361381476212788),(103,767615921975682200304536166404),(104,871547267936407505181686218784),(105,6247291679508379252143445181104132),(106,1657381842846064677),(107,4686036011203483730007),(108,572025880273395757),(109,455615737116792044564228309044),(110,563006585048571949),(111,767553956484448348547955654660),(118,140202162692303),(119,517280711551957286551751179353949907288068),(122,11611185204),(123,792728653314195589),(124,1139536612423999633),(125,11074052148),(126,15369281588),(128,8449455560357066211380),(129,13758505095),(130,12013690932),(132,11437260582415413641223),(135,115465993148859566548385839),(139,1035929080371937414),(140,16979533911),(141,140203236532439),(143,12684992564),(144,544992733543440420),(149,558479892791279660),(150,12618969113984703545351),(152,111234310058350045316292653),(154,111225234156660445778657296),(158,846779546632224820),(160,130304477339784),(161,4612231013362437890101),(162,1878069770868924493),(163,117661972242536),(164,3320765255823652986886),(165,846777896022474804),(166,69823915254547073863426100),(167,12550823988),(168,1657381842846081063),(173,170427658133519),(174,544996584786927663),(176,1711436585125773363),(177,130870278536229392593764366),(180,1144045712361316558),(181,1148557009912316124),(182,111225861422535541751390245),(188,63140905975317195086882775011676340270),(191,118761551675525),(192,572017632392921147),(193,139103590695117),(194,12685107252),(195,1153060609606778932),(196,12685000756),(197,1022420481855488052),(198,8458220411392071066916766610006068),(199,881444743769184429126483075093),(204,11363685274753373151252),(205,8449491592452016078900),(206,14429610036),(208,15054128499941815541792),(209,77380587498732847335899188),(210,4686022491058282995759),(212,1720545490481061935),(213,1112492474402897972),(214,140199410892852),(217,14362312789),(218,1720444884026368059),(219,20804247611),(220,114852565035847539765919788),(221,3763397025106856566790),(222,4575346525265165926444),(223,216057591799814),(224,224851335888900),(225,140202229817479),(226,1139531116745236676),(232,1315106069726666773),(233,1040401341032030295),(234,32988905865236),(235,108210888704659154067439694),(236,31133160660864922755940356),(245,932333093527847048),(248,4058770141607484588068),(250,61147023364829248202679521109130821676),(253,63476924660176884187768687360223625220),(255,8322211925),(257,127008962683013),(261,57181517570055),(263,4686036011203483762792),(264,9408830365177337749556),(266,1040455223410819208),(269,102815344263220),(270,123709487611956),(271,990910679572717702),(272,1567320846489067604),(273,8486475169086804394118),(274,468430991934406694),(276,972891332120027271),(277,8117540287063730061449),(280,572025880273846364),(288,224306412503116),(289,15237582615368918540309),(290,1860056472005386327),(293,1062190336439185413056065962002),(294,4575211414528975315022),(297,1860056473280094255),(299,129661279064764051601522700),(304,140204444491991),(305,9445746397716005208280),(306,7748643116132403840887018452926549),(307,139103590523025),(309,1657381843852976176),(311,1860040528415645746),(314,12986944728737727643665),(317,125909249728676),(318,68626385290013861669694386643634241586),(321,1842040421409570860),(322,1071978770998018193),(325,4095641104608263618604),(328,12986944723789791100945),(331,238049972101152),(333,940872213290248463011321118766),(334,7707625171273678506501643878965294),(340,1013430877068910752),(342,17114554581),(343,125908847075475),(345,13134550210372348387373),(349,15790984941429569863750),(350,33249445004549917436936224),(358,4686022490508392906822),(359,9445872513899270996140),(360,14295408774),(361,572025880273715260),(364,38387896242240905932324934),(365,4612231013362437890068),(371,210015244730415),(372,127008694296791),(373,1013432525932642388),(383,15301812329),(385,7139715218935013361936429298057248),(388,38388006927213896290402381),(389,130857387729111),(390,129661795582611912733114394),(391,140202699579596),(392,1121520016569286852),(393,2039910),(405,16980353230),(406,4575211414528975290444),(407,1612345298226176079),(409,7261870197505498377578058785112111),(411,936844940499099788),(412,136905708208180),(414,12618969118933311479861),(415,1139547610023657685),(417,940927521794141847427580600366),(418,1013431976446238880),(420,118207634522244),(430,16980090932),(432,3542202753600629358668),(433,1612345848116297775),(435,13209264929842041069615),(437,137454054760658),(441,1013430876934627488),(448,9408771817283475685518),(449,3449175),(458,436899746758787092),(462,59485184133954048623355364925325557804),(463,13577299093589848596497),(474,4612176960270029504558),(476,14362288213),(477,13577299091387939422253),(478,1135033015347060932),(483,544994935452770372),(488,14363033721),(489,136905708183736),(490,20804182054),(491,15238118617401183158359),(492,139102583955577),(504,1603350193733673028),(508,1031443075212312709),(509,37480722248671019093557292),(513,1720444883556851799),(523,16644751572),(527,932340241360101512),(528,1711437685778587740),(543,224853684822022),(544,1896082519909613618),(547,1040453574210543748),(551,1711436586065436741),(572,139103724814389),(573,140204444491960),(576,139102718173331),(581,138544975421525),(582,66526158225461),(584,1153060607929024727),(595,114860939934234693262360653),(597,1121518367436087494),(598,1720444883154100286),(602,9335169523762027266236),(610,1720444883154198590),(614,129757741859029),(615,13577299091390624178253),(618,1013429777422925957),(626,1139533865389334624),(627,1139547609419669717),(629,218254266122244),(630,4021822604766240997454),(631,213858904293420),(633,126035128849273411945013316),(634,3514711),(635,210015244632123),(636,563003285440004149),(637,1540401502701559815),(638,3547445),(639,37782916774054981290737684),(640,216057927548972),(641,1711436585126076507),(644,3318029),(645,544991635843751956),(646,3547409),(647,8620969961438410949266135018946574),(648,1318928),(649,126034501659974902866935813),(651,1139547611433017560),(654,3547417),(655,3318043),(656,1153045214564909149),(657,3318049),(659,3252517),(664,14942295096402295554124),(665,571991791386394668),(666,9372080965826292457557),(667,3320792278522472734724),(668,217707194990636),(670,222105241501740),(671,224854020571180),(672,193523710959708),(673,222657145061452),(674,129661352860747545828704270),(677,572025878461734974),(680,1711498158918287452),(681,1121517267790217412),(683,572024229797994543),(685,3547447),(686,274751466596843564),(688,16711950462),(690,9372081033456257859800),(692,567488191557648428),(693,311998673296354776368242417717),(696,3252551),(697,37782916796576829731733536),(702,14647120165776485146642),(704,572025878663061566),(705,14942268070955837972498),(706,16980295892),(707,217709342736460),(708,1878068121400131634),(709,1396185157811453996),(710,1013431976244936864),(711,66527433310261),(712,9298280535365206507668),(713,1139537163924217958),(714,544992733543440404),(715,25233924197),(716,1135032458745421929),(723,463924093772226592),(726,3320792278522472734741),(727,1711436586065240109),(729,1052357243690982083009507115055),(731,972891882613964935),(736,153933775511559),(737,115457101669579656977285164),(738,11437548812791632511020),(741,4464580493531446640672),(743,3514721),(744,126035128867289459990429732),(746,117112150016204),(747,990910679573184660),(748,423386199231971366),(750,3481957),(752,128462463042712374295805999),(753,4686036001307274739750),(759,20804255763),(760,1387177408666705940),(764,3481969),(765,1396184058299826213),(767,224306882363473),(768,1720444884026663003),(769,123324527485182122243375185),(773,123709353992340),(778,16980336855),(781,3416445),(782,1531277205727518788),(788,3383655),(822,15385134050510213914643),(823,4686036011203349512252),(829,12618036870511105556559),(833,188022797295701),(834,1720444882952806462),(835,3416421),(836,33249445004552116728627268),(838,114859316629765052390809620),(840,3383639),(841,3383607),(842,120960776315014),(844,37783433354953239219109968),(846,767553956336851877960142389269),(847,1540300898059345990),(850,1130524467246309524),(851,20804255797),(853,1531277205459083284),(854,3383679),(857,53332153114677),(860,141303955292256),(866,423388948346871828),(867,141304358969468),(874,140204713124056),(876,13577348634285194215472),(878,33249297426094277889024070),(880,3416405),(881,29319919527918515348176916),(885,1720444885033402462),(887,2892085),(888,1612358492500041798),(893,122060287959175),(895,66524010545172),(900,3320765255823988736044),(902,118210855846020),(903,3088693),(906,14832804046),(910,118761551667347),(912,3514709),(913,140204713124024),(917,135805055565988),(919,563017031751532604),(923,169328817643556),(924,140754200223957),(933,120960709206164),(934,140754200477909),(936,193520556818449),(937,1711436586065633372),(943,169330495365156),(944,37783433354950489835978772),(946,15200680126069894455316),(956,936844940499099784),(969,193520556802065),(970,544992735825420370),(972,4686036011203080994878),(973,558480992504234021),(980,13208364209916567396390),(990,936845490254913669),(992,1585320401323008032),(993,1711437685778587708),(994,126035128849273411945013284),(995,567488191758975020),(996,1711436584052031547),(998,127008492937429),(1001,544994935452770340),(1002,936845489315389576),(1003,66527433064468),(1005,13134568226422474448964),(1006,307037240588845604124800106500),(1010,127008023158934),(1012,1139540462862188716),(1016,1715938534814793778),(1018,1824027674583752780),(1019,1783495277937418316),(1021,14967038156),(1023,119861197504711),(1026,972891332254245000),(1036,170431214927879),(1037,767553956336838364962102591492),(1040,1531279404817883141),(1044,4686036001307274756156),(1047,4538335942979625869344),(1053,16711868600),(1056,1603340847884836900),(1060,169328817643540),(1066,8120434708),(1070,15385147558008279416877),(1073,129757741752484),(1079,140204444491992),(1080,130307430326444),(1081,9076798001593970114695),(1083,139102651064525),(1084,1153060607593439420),(1085,118761685901447),(1087,15101255815),(1089,572025880273805374),(1106,15101280465),(1108,1697904893777821703),(1112,125908511531156),(1117,14093884498193632993367),(1131,188022998655063),(1137,1585320401255948368),(1139,1040455223477985427),(1141,38386900045993434027507756),(1142,1022438075987951764),(1145,3763342978061292322820),(1148,13577299093589848744015),(1149,13909417055807135875151),(1154,153937332576264),(1155,29058301960),(1158,1315079681447600149),(1159,13134550210374361653293),(1164,12987079838376689066064),(1165,4021845121114304888878),(1169,1711436585125765173),(1171,1720444885033345118),(1188,1711436585126035507),(1192,4649011904371877314631)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2720984,get4 s2720984 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2720984 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x24340e685270abd 0x12a416d8487121e 0x13cc1f68753075a 0xbfc343861b0f8a) (w 0x11ac0a686070c7e 0x1fc05680070642 0x2f60d9807f8c7a 0xc840a3814d05fd)) (q (w 0x1fc0568007017a 0xb744a883d6817b 0x534348831d064a 0x11ac0308605074e) (w 0x1394334805b054a 0x117c25c80bd0cae 0x16e03f80ad000e 0xf4402d811b000d))) (q (q (w 0x19c0ba816e800f 0x16e20d811303d2 0x21ca003c0070c71 0x402033c00b0e1a) (w 0xc8c3e0407f823e 0xde406180cc815b 0xc8406382da817b 0x1cbc09d84a2818f)) (q (w 0x4060e487c8819b 0x7d2022c0450095 0xc0c2e5404b8bf2 0x44e237860f0b9e) (w 0x314386871d0ffd 0x31607682ed02fe 0xac423082ed05c2 0x8aa08ac37f000e)))) (q (q (q (w 0x8bc018825b043e 0xbb410c87e5046a 0x574263403183ee 0x6d4095411d83c6) (w 0x6543cd8196823f 0x13f435682648277 0xaf42e985c707d6 0x10241ad82890726)) (q (w 0x1ffc4028246828f 0x5be17784e682af 0x114407f834905c9 0x7e41fe81830786) (w 0xfe20b8c6fb08ba 0xc3c26f417d809e 0x5fe22e874d03ee 0x98a0c1c2070599))) (q (q (w 0x29626c80a506de 0x5c400587ff02f9 0x77407c41718df6 0x29617980a481f3) (w 0xdc407486150109 0x5f6245863c810b 0x1bbc3af41978c72 0xf0c31a80eb0ea2)) (q (w 0x1fec0fc83fd04ce 0x18540b8419f86a2 0x5c622e819f010e 0x15c414b85eb03ad) (w 0x51e1f081470b0e 0xcdc11c88710fd1 0x14402c829f00ae 0x51c07080e30c6a))))) (q (q (q (q (w 0x2432082d50ff6 0x1340ab40598c7e 0x185431a804502af 0x1640a380e3010e) (w 0xc5c16a81710c7e 0xc64004864108ba 0xbd431c863d063e 0x137c39c404582de)) (q (w 0x11602284b9032e 0xc5c323809d02d5 0x65c04e801e828f 0x14d432a409d862e) (w 0x724025851882d7 0x272025c1d50166 0x1163218045028e 0xe1432286b90921))) (q (q (w 0x276022864305e6 0xadc18a844b0085 0xaa404380c30016 0xbcc22e80e910fe) (w 0xd842fa88f88087 0xb540bd803b04fa 0xf841d184830812 0xc94021863f07da)) (q (w 0xe1400f8639063a 0x2432082f308ba 0xdc418b80a50c8e 0x7e0228643013a) (w 0x78c0ad81510a1d 0x2761b1839c808b 0x1a12052c0990729 0x94c27e86ad0276)))) (q (q (q (w 0xe3c21b85d30b8e 0x3da061c17b0dc6 0xdac12340f7809e 0xbc41a380848277) (w 0x38c14a80a4810b 0x2940ab8634814b 0x21c005804f0c2a 0xbd40b786390df6)) (q (w 0x12240c140a588ba 0x99c02c82370c7e 0x18d4195828700a2 0x2ac12480e30186) (w 0x2941a8837d0ff6 0x10240b786390132 0x126c32386410c7a 0x37a02cc2f50012))) (q (q (w 0x1a4c31483630f8e 0x9f430c40a58eca 0x120c1f083a30842 0xbd422e85648157) (w 0x1ffc26a405980b2 0x10c04383350016 0x18fc1b8887f068a 0x19040bd80ab01d2)) (q (w 0x117428b86450012 0x7c02c864705ea 0x5fc16540438c86 0xac406287150956) (w 0x10c36a826101da 0x3da02cc64305ea 0xa84202810702ee 0xf0c1f5825d09fe)))))) (q (q (q (q (q (w 0x3fc10082390426 0x21c005804f07f2 0x98422e837f0386 0x11dc36382f50daa) (w 0x2640bd82f508ba 0xbd436a8644809f 0xe8c1f680a48157 0xc4c006863f07c2)) (q (w 0xdfc0e180870016 0x72c25c82f508ba 0x26427c804f0392 0x16431c80ab0c7a) (w 0x190c0218261003e 0x17fc184400d82f6 0x91a00fc3550fea 0x944344404390f6))) (q (q (w 0x13e196824d04aa 0xaec21b84f50cf5 0x1661ac8209059a 0x1712043c0190a6d) (w 0x10fc02540a582f6 0xd5c1c483870482 0x12e10583230636 0xa54071882f0d31)) (q (w 0x144c29b83f08157 0xfb405985150d0e 0x1884243829c8187 0x1a242ee840d0516) (w 0x3161d183ed0fb6 0x1f6a061c5a70185 0x23c2d6824b0bbe 0x37e2d383ed0186)))) (q (q (q (w 0x15cc2e481910ba1 0x2b614783ed015a 0x206a06fc32301bd 0x38c2e040ed8cda) (w 0x12941af83b481ef 0x1894493840309ee 0x6542a484fd0d5a 0x120c204817b0aae)) (q (w 0x714114824681ff 0x91c180804e820f 0x8dc14382991232 0xf8402c86dd040e) (w 0x41c0fe863f0746 0x171c3a88635009a 0x191424081ff048a 0x191c02483590812))) (q (q (w 0x19141a686d50d2a 0x18ec17d83130c7a 0x7fc31c800d0c86 0xef2026c00d0c76) (w 0x7f411c855308a2 0xa1c01a404f85f6 0x164404682d1072a 0xcfa01ac2fb03fa)) (q (w 0x190c322805985f2 0x18ec0ff8639009a 0x3431d404d801a 0x4446b81d8820f) (w 0xd64060817b0d3e 0x186c1c185cf094e 0x18b4318851d09fa 0xd6445d86330c56))))) (q (q (q (q (w 0x18f4060c4090906 0x41c321804d0626 0x12c0568394828f 0x18fc0f680dd018a) (w 0x1a54024804f046a 0xd5c1a982fb0936 0x18fc05681d88097 0xe5401a8095011e)) (q (w 0x81c02583170696 0x30a056c3530936 0x175c31f8249011a 0x12410b804f048e) (w 0xafc24d86950096 0x3ba025c35305f6 0x156c27e861b10ba 0x174c2e480950c7e))) (q (q (w 0xd2c3c98395006a 0x894085804b062e 0xab40bd849b015a 0x1c5201ac0e30c8e) (w 0x13c11a8223042e 0x240fe80a100ba 0xa642db404b85f6 0xe02027c103048e)) (q (w 0x1a420f81eb0192 0x14402786950e2a 0x13e15686350a22 0xf8402782950069) (w 0xd617d86470c7e 0xf8407180df0155 0x13e15f804f07da 0x121415587f10a05)))) (q (q (q (w 0x5ec1d183ed009e 0x12c01a86470c7e 0xc4c24d800d05f6 0x41c321804d028e) (w 0x1ac18840358c7a 0x16341b985d5050e 0xec1a880e9068a 0xe8c1f083ed0812)) (q (w 0x2431f86410c8e 0xbe4437834105f2 0xd4006849b0096 0x18e201ac04d0c86) (w 0xee08380350d66 0x2a4475820905b1 0x12e24182a5064a 0x1b143b083f311d5))) (q (q (w 0x155c0e481cb0096 0x12e152848301fe 0x18e201dc03b0c79 0x12c2b04035806a) (w 0x2640048641009a 0x34321803b0c76 0xdac452400d806a 0x1814121850a806b)) (q (w 0xf5201dc00d08d6 0x574022404b8376 0x1ab4308855b02f6 0x11ac30685f90c0a) (w 0x7843534045801a 0x4e40b6404d8ab6 0x65400a808f1036 0x56006817b0e6e))))))) (q (q (q (q (q (q (w 0x249a027c1330775 0x164c339401f803e 0x21742b486a680d7 0x2860bd861b0202) (w 0x196a054c1610329 0x197a055c675022a 0x402056c679022a 0x18ea061c92309da)) (q (w 0x32632380c5822a 0x37632b81150cd5 0x2a206fc17b0d39 0x1652054c1cb0332) (w 0x4ac006812103a2 0x184207fc5390a4e 0x406006846f009a 0x3fa081c0b1005d))) (q (q (w 0xa3c1fd40ff8202 0x114244835b085e 0x156c129811d0352 0x17e430286ad0c22) (w 0x1044006846f0c1a 0x93c1b0410181fe 0x6a4022842f04d6 0x181435686110ab6)) (q (w 0x34237860d0bf2 0x78c24484c70822 0x1044080804585ce 0x11bc30286ad01fe) (w 0x17ec2ca40ff801a 0x11bc308855b0dfe 0x32080c17b001a 0x17fc21941078b1e)))) (q (q (q (w 0xeac2c4411d9236 0x51e47184330273 0xe341d9843b0619 0x8f40f98147084e) (w 0x12ec3a88173023a 0x181c343840f097e 0x18342fc860f0b9e 0x14fc2bc800d08de)) (q (w 0x180a08ec5010a8e 0x3dc26781350fea 0xf5401380b7023a 0x4ac28f81210176) (w 0x78429f853d0096 0x26404a808f020e 0x14742ad817b0202 0x17e430286ad0c22))) (q (q (w 0x3fc006846f0c1a 0x1bc1d68256823b 0x160c14984330b12 0x183c30387091236) (w 0x1be29e860d0bf2 0xecc213842900e9 0xc3402981f30876 0x12fc25d806f047a)) (q (w 0x1844286860f081e 0x14fc2bc86070d0e 0xe7a029c53d0a12 0x10ba037c7091236) (w 0x1622039c42d00e6 0x1bc24484c10102 0x17e430286ad0c0e 0x6f42c4406f8c1a))))) (q (q (q (q (w 0x8fc14685830a8a 0x1cc1f783ab00de 0x2dc0728053005a 0x2ec1ea802b004e) (w 0x147c29181210442 0x14f4025812b0b7a 0x23c08381e10a7e 0x5ec0808099012a)) (q (w 0x14742ad860f0c0e 0x11bc30685f90c22 0x4e40c9402b801a 0xb630884fd0c0e) (w 0x3fa029c43d031d 0x652015c11d0056 0x150c21c8563039e 0x13f4256806d098a))) (q (q (w 0x4a430286ad0c22 0x1ce1c587d680df 0x12240ca82830bfd 0x10c403984c10872) (w 0x184427e806f02a6 0x133c09486050d5a 0x11bc30685f90822 0x940b1406f801a)) (q (w 0x44c21580b7004e 0x9623786110a3a 0x5442188155005d 0x83401280b10716) (w 0x161c1d9843f0ae2 0x131c2d684350482 0x1844256806d098a 0x181435686070d0e)))) (q (q (q (w 0x18342fc8411099e 0x9604c800d08de 0xb425e810301a1 0x15f402981cf041a) (w 0x16b42b1843f0ae2 0x18442a182410b0e 0x183c2e786070d0e 0x23c04c800d08de)) (q (w 0x10bc21882890c02 0x940ac815f02a6 0x181435684cf00de 0x34237860d0bf2) (w 0x104402284110252 0x181435680ff0056 0x1d2a012c00d08de 0x198432a802b869a))) (q (q (w 0x23404c80c5005b 0x9400680ad0202 0x8dc15c805c804b 0xba4452837105c2) (w 0xbe10c846305e2 0x11633881150cb1 0x14e10182af0015 0x1b63e688770ff5)) (q (w 0xb1c18f83890b85 0x5c05c861d058a 0x13f428e855b019e 0x1ab430386e10c22) (w 0x264006846b0c0a 0x341f38639002f 0x1f34329406f80da 0xc2c0b48281002e)))))) (q (q (q (q (q (w 0x4541f3806f0b32 0xc41234017801a 0xc63e6837d06ee 0x5e32080170049) (w 0x1b431c8011019d 0x13f428e855b02f6 0xf9c006846b0c22 0xf4482406d801a)) (q (w 0xba431c88a5042a 0x147403686690036 0x5c006846b0c22 0x123200bc0250c82) (w 0x156c01886550b16 0x4540bd846b0c22 0x18ec00680170156 0x5c00e8644802f))) (q (q (w 0x4dc4244017801a 0x193a00ec00d0dfe 0x9604680990056 0x34235870f0039) (w 0x18e2012c673004a 0x13f400e80990062 0x94006846b0c22 0x11e40354017802e)) (q (w 0x5e322800d002e 0x13dc00a804f023d 0x17e435684fd0812 0x1814314817b0b66) (w 0x11ac30686110ab6 0x18540214015801a 0x45400a802d05a2 0xf9443b82ed057e)))) (q (q (q (w 0xccc0064025801a 0x9400b402b82f6 0x341f28014804b 0x742c54015802e) (w 0x195404c848d002f 0x13f42ad817b002a 0x11ac01281150c22 0x3408c863b001a)) (q (w 0x11c03140158c8a 0xf5200ec7bd0016 0x156c0258907004e 0x186c34684fd0be2) (w 0x94c30884fd0c0e 0x5423586050906 0xbb40454025801a 0x18e4012808d0c76))) (q (q (w 0xb601d80250132 0x156c0bd80171091 0x5e235861109fa 0xee01680c90019) (w 0x4b405b83890141 0xf540ac88f309f6 0x142c3538095011e 0x184428e855b02f6)) (q (w 0x11ac30286910c0e 0x54016803b001a 0xee0038654805b 0x14f400683e5003d) (w 0x18340bd85e10a7e 0x1ab402680d90ab6 0x3423586110c0a 0x5e0068017003f))))) (q (q (q (q (w 0x10bc02283eb0999 0x5741b383a10746 0xae00683e50056 0x3542ff88190381) (w 0xf600683e502f6 0x248c02283eb10c5 0x3ac01e80df01de 0x284191831b0112)) (q (w 0x184427e855b0056 0x181431486070c36 0x34235860d0bf2 0x7c00b808f012a) (w 0x24c03282c6802f 0x2640a1875f018e 0x5c003865502d6 0x156c24d817b003e))) (q (q (w 0x181c370861109fa 0xb400a800d08d6 0xc8c0a480b2802f 0x15ac05083570712) (w 0x181434888d70c0e 0xf54085810d0a3a 0x3423586110ab6 0x13f4054401f8182)) (q (w 0xae303861b0c22 0x54016801f002d 0x7e26a8446802f 0x9600680250191) (w 0xb632d801b0c9d 0x192a019c8e70065 0xc633286570062 0x86417882eb003d)))) (q (q (q (w 0x4ea00fc01b05d2 0x182c1b986a50baa 0xf6074834105ee 0xc4016801f0c92) (w 0x940468099002e 0x178400880d2803f 0x14742ad860d02f6 0x1814356861109fa)) (q (w 0x83c1f6800d08d2 0x32400683e50812 0x155c0fd4025801a 0x1ab4308855b02f6) (w 0x120c20485af0c0a 0x54012808f012a 0xf9423486070c36 0x34064800d003e))) (q (q (w 0x96285800c803f 0x184118831700a5 0xd7c06b8023076a 0x20c0e980bf0096) (w 0x192c353825303c2 0x1a44308855b0cca 0x9404a80990c0a 0x181c30d84830b5e)) (q (w 0xd2011c00d08d6 0xc5c17b83990d4a 0x2dc151823101c2 0xd7c01388a9076a) (w 0x2fc1ea804b06a2 0x94c0f086390106 0x14742ad817b0d4e 0x16bc30286910c22)))))))) (q (q (q (q (q (q (q (w 0x11ac303861b0906 0x2640468023001a 0x5c00f8025012a 0x14c42944023802a) (w 0x1cdc25280f307e6 0xc1421b85af014a 0x23cc1a180a11152 0x5ec35383d502b2)) (q (w 0x186c30884fd0ab6 0x8c006846b0c0e 0x9404780950132 0x8e00a8017003e) (w 0x3640f0801101d9 0x5ec353833d0aae 0x13f428e855b0c0e 0x11ac30286910c22))) (q (q (w 0x1f6a008c483001a 0x2122012c44f07ee 0x13f42ad802b014a 0x9e006846b0c22) (w 0x794193823b0185 0x6fc21f85670b7a 0x28413780270132 0xcf41ea810d0216)) (q (w 0x18442ad817b0d4e 0x181434886070c36 0x8c008800d08d6 0x3600b8015003e) (w 0x46320802f0c75 0xca00ac07d0039 0x29c458401785e2 0x7632283d9001a)))) (q (q (q (w 0x190a00fc00d0671 0x1cac1e9401d803a 0x3401b80fd03fa 0x86c097401d803a) (w 0x9e0c583be8047 0x1fc476834b0809 0x114c00e849b014e 0x7f4431827b001a)) (q (w 0x9a00ec00d01fa 0x3f4093813f0282 0xdf40334027801a 0x110c1fe80a3048e) (w 0x61c25a88790346 0x340ce861506ba 0x59c011402b89c2 0xa1403480790196))) (q (q (w 0x3e407387ff00fa 0x3f430a832b069e 0x18e2011c00d00a2 0x534320402d803a) (w 0x8c41fa85331106 0x191c0be864505a6 0x3400e8007070a 0xac2c2402f805a)) (q (w 0xe1418b802b803a 0x3407e801d000e 0xcac1be80228063 0x16143c9802b0c6a) (w 0x3f400e8007070a 0x183c2e78031001a 0x82011c02f08d6 0x34370861b0aa2))))) (q (q (q (q (w 0x8e01186428043 0x4f2015c0371075 0x2522017c00d030a 0x17640f186190536) (w 0x120c1ac8581048a 0x340154031801a 0x8b404f819a8057 0xce00680fd0092)) (q (w 0x9c0918165025d 0x3f40178033024e 0x3401b847d001a 0x6cc04d863a804f) (w 0xbe00680371076 0x8c01384590c8d 0x9c0178640804f 0x8e011802d0012))) (q (q (w 0x29a013c00d0295 0x34082402f801a 0xd600680f08067 0xd72021c00d029d) (w 0x340c44045801a 0x126006819c808f 0x6b2025c00d0355 0x342ae404d801a)) (q (w 0x14e00681b8809f 0x14ca02ac00d00a9 0x3406d4061801a 0x196006818c80c7) (w 0x842033c00d0145 0x3410e4069801a 0x1b6006810880d7 0x3f201bc00d006d)))) (q (q (q (w 0x3407d406f801a 0x1d600680f480e7 0x1caa006c00d0179 0x1e6222804b00ee) (w 0x120c16981c70041 0x190400484168043 0x1174179801e80ff 0x20e011863c8103)) (q (w 0x22604180850c89 0x137431c85210041 0xd4424d84b9003a 0x181c30286ad0dd6) (w 0x20420483e508d2 0x1bc044808305e2 0x20c04086430c82 0x5e04184b9002e))) (q (q (w 0x8600b83b90059 0x1cac02584db00ed 0xdc00f847f088a 0x1bc00e865105fa) (w 0xdc03c801e805b 0x84321401f80de 0x7e17e801e8097 0xb40d9849b0096)) (q (w 0x5e00b80830042 0x199a010c03b0ca1 0x214056402d81ba 0x1ac03380128077) (w 0x5c01d849b0027 0x46c01480128077 0xb401d80170cee 0x1982009c0170046)))))) (q (q (q (q (q (w 0x74009865d000e 0xb5420b4013802e 0x7a009c01d0026 0x20c040847b0002) (w 0x5c00e8013006e 0x18ec03d86388003 0xb3c249812e8027 0x5e000817702ea)) (q (w 0x243a00ec35b04e9 0x138400b401f8d0e 0x11431a8511002a 0x1043ee8854802b) (w 0x38c00e80b7007e 0xc7c18c8615002a 0xafc25c8321032e 0x184428e863d0092))) (q (q (w 0x190c235860f0b9e 0x108400b8644803b 0x1f540ba84e1008e 0xe3c07182870c6a) (w 0x18f431f84b90722 0x1b427540178002 0x51406680610fee 0x18442ad848305a6)) (q (w 0x181c37088210c36 0x3dc275402388d6 0x185400a82910fee 0x2cc04880230c8a) (w 0x2084308851d0972 0x7400b86e10c7e 0x186c30785cf00ba 0x18f4024846b0c0e)))) (q (q (q (w 0x17ba014c0010c86 0xb4c066802300c2 0x186c308855b0906 0x52011c46b0c0e) (w 0x38c01186450c2a 0x17400e80170052 0x18f4024863f0972 0x183c2e786070c36)) (q (w 0x4c000864308d6 0x431f40138c76 0x4c015863a802b 0x152c0d380308027) (w 0xa9434185a90b12 0x190431c81970746 0x126c0098359002a 0x1432240178906))) (q (q (w 0x18e400980058c86 0x18200ec01303fe 0x19bc303843b003e 0x165c1f387990f2a) (w 0xd6431f864307da 0x76000801d0026 0x400e80550c89 0xbec01b847e803f)) (q (w 0x7c24d84df003a 0x6cc31c401f8972 0x4e00f801305aa 0x5a011c1750249) (w 0x4c00f801d0012 0xbc01e40138c7a 0x761f18024802f 0x4a00dc01b0c71))))) (q (q (q (q (w 0x1431c401f802e 0x9a404e4025812e 0x2cc03880b48053 0x151c0b9801b015e) (w 0xa436c401b8a02 0x1bc4204863b0036 0x4c41f083a306c6 0x147427b8013002a)) (q (w 0x17e430386870c22 0x18a43d486ad0c1a 0x541f084690c0a 0x4400940158812) (w 0x13bc29280348023 0x4600a80108037 0x18ec008802b0c85 0x5623280250023))) (q (q (w 0x4c04b80170c99 0xaca012c0010022 0xe140bc804f089e 0x1a1c47d8013012e) (w 0x17e408786070c36 0x541f684830c1a 0x181435683e70022 0xfb433780bf036e)) (q (w 0x181434886110ab6 0x4400a83e708d2 0x16431c4015804a 0x4c0ff86450c86) (w 0x1102009c0150022 0x187c0d3862900be 0x20a401c85e30c32 0x102424180110f86)))) (q (q (q (w 0x7c200ac3a307c2 0x6040278133026e 0x541528409034a 0x1fc1f683e10746) (w 0x4416a863f0c72 0x7c00980010906 0x6c14780d48023 0x132009c0190a6e)) (q (w 0x14403e805b00ae 0x2c0888022802b 0xcc03a8073025e 0x4fc097400b8086) (w 0x45c09181270222 0x18c021800b004e 0x1a2005c0370012 0x3418b807d0ef2))) (q (q (w 0x2e07380510016 0x2102006c0110c8d 0xfb41f8832f010e 0x7424380128033) (w 0xcbc00c83c70fa6 0xfb428183a306c6 0x684001800e8027 0x5431a80e301ee)) (q (w 0x17e415680130c82 0x1a1c30d86290b9e 0x183c306855b0a3a 0x165c30886070c0a) (w 0x18ec31f800505fe 0x400681150042 0x18f2001c6430022 0x440018021002e))))))) (q (q (w 0xafc00386428007 0x12a2001c00d0006 0x17743118053121e 0x18a42d0872106c6) (w 0xf841d187650d56 0x17242a0400587da 0x1404680650016 0x18e4322863f07c2)) (q (w 0x1c8c004864107a6 0x1164015863b006e 0x400880030c8e 0x11641e98723032e) (w 0xc31e80370c8e 0xdc323847b0022 0x110006 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h11 h12 h20 h27 h28 h32 h44 h58 h59 h64 h78 h79 h91 h96 h100 h116 h120 h122
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u84 := (R (R (R Z4019 u20 20) u32 32) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u97 := (R (R Z4066 u32 32) u96 96)
  have u53 := (R (R Z4073 u32 32) u96 96)
  have u117 := (R (R Z4074 u32 32) u96 96)
  have u56 := (R (R (R Z4075 u32 32) u96 96) u120 120)
  have good : Claims4 f s2720984 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u100 Z1754 100),Z2799,Z3837⟩,⟨(R u1 Z415 1),(R u101 Z1998 101),Z3105,(R u1 Z415 1)⟩,⟨Z927,Z2276,Z3349,Z927⟩,⟨(R u57 (R u27 Z1248 27) 57),(R u79 Z2428 79),Z3651,(R u57 (R u27 Z1248 27) 57)⟩⟩,⟨⟨Z87,Z1811,(R (R Z2853 u117 117) u120 120),Z3877⟩,⟨(R u78 Z492 78),(R Z2061 u120 120),Z3178,(R u78 Z492 78)⟩,⟨(R (R u84 Z1038 84) u116 116),Z2341,Z3449,(R (R u84 Z1038 84) u116 116)⟩,⟨(R Z1338 u122 122),Z2488,Z3712,(R Z1338 u122 122)⟩⟩,⟨⟨(R u12 Z152 12),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R u57 Z2929 57) u58 58) u59 59),(R (R Z4072 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z2138 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R u79 (R u78 Z647 78) 79)⟩,⟨(R u85 Z1106 85),(R u78 Z2368 78),Z3539,(R u85 Z1106 85)⟩,⟨(R u85 Z1487 85),(R (R Z2591 u116 116) u122 122),Z3754,(R u85 Z1487 85)⟩⟩,⟨⟨(R (R Z321 u5 5) u15 15),(R u101 Z1937 101),(R u121 Z3037 121),Z4132⟩,⟨Z777,Z2217,(R (R Z3315 u96 96) u120 120),Z777⟩,⟨(R u21 Z1144 21),(R Z2404 u15 15),Z3602,(R u21 Z1144 21)⟩,⟨(R u27 Z1566 27),(R u56 Z2648 56),Z3783,(R u27 Z1566 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1782,(R u56 Z2811 56),Z3860⟩,⟨(R u65 Z449 65),(R u56 Z2019 56),(R u57 Z3117 57),(R u65 Z449 65)⟩,⟨(R u27 Z953 27),(R u37 Z2287 37),Z3378,(R u27 Z953 27)⟩,⟨(R u121 Z1280 121),Z2439,Z3666,(R u121 Z1280 121)⟩⟩,⟨⟨(R u1 Z92 1),(R u100 Z1848 100),(R u56 Z2863 56),Z3881⟩,⟨(R Z509 u76 76),(R u57 Z2074 57),(R (R Z3184 u58 58) u64 64),(R Z509 u76 76)⟩,⟨(R u21 Z1050 21),(R Z2352 u14 14),Z3495,(R u21 Z1050 21)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),Z2541,Z3718,(R (R (R u27 Z1363 27) u28 28) u59 59)⟩⟩,⟨⟨(R u100 (R u84 Z177 84) 100),Z1905,(R u121 Z2938 121),Z4114⟩,⟨(R u78 Z706 78),Z2161,Z3239,(R u78 Z706 78)⟩,⟨(R u85 Z1111 85),Z2372,Z3563,(R u85 Z1111 85)⟩,⟨Z1507,Z2610,Z3759,Z1507⟩⟩,⟨⟨(R u79 Z335 79),(R u37 Z1959 37),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64),Z4139⟩,⟨(R u79 (R u78 Z807 78) 79),Z2221,Z3319,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1168 85),Z2411,Z3610,(R u85 Z1168 85)⟩,⟨(R u79 Z1599 79),(R (R Z2671 u20 20) u36 36),Z3791,(R u79 Z1599 79)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z1788 u33 33) u36 36),(R u56 Z2815 56),Z3864⟩,⟨(R u12 Z463 12),Z2026,(R u121 Z3137 121),(R u12 Z463 12)⟩,⟨(R u84 Z968 84),(R u101 Z2311 101),Z3417,(R u84 Z968 84)⟩,⟨Z1305,(R (R Z2458 u44 44) u64 64),Z3684,Z1305⟩⟩,⟨⟨(R u65 Z116 65),(R u100 Z1866 100),(R (R u56 Z2884 56) u64 64),Z3885⟩,⟨(R u12 Z576 12),(R u121 Z2093 121),(R Z3206 u122 122),(R u12 Z576 12)⟩,⟨(R u21 Z1077 21),Z2356,Z3505,(R u21 Z1077 21)⟩,⟨(R u84 Z1435 84),Z2560,Z3724,(R u84 Z1435 84)⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R u37 Z1910 37),(R u121 Z2942 121),Z4121⟩,⟨(R u78 Z721 78),(R Z2168 u122 122),Z3260,(R u78 Z721 78)⟩,⟨(R u21 Z1130 21),Z2382,Z3570,(R u21 Z1130 21)⟩,⟨(R u78 Z1532 78),(R Z2618 u59 59),Z3763,(R u78 Z1532 78)⟩⟩,⟨⟨Z370,(R u37 Z1970 37),Z3085,Z4147⟩,⟨(R (R Z904 u17 17) u20 20),(R u100 Z2254 100),Z3325,(R (R Z904 u17 17) u20 20)⟩,⟨Z1182,(R u79 Z2415 79),Z3620,Z1182⟩,⟨Z1732,(R u56 Z2766 56),Z3822,Z1732⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u100 Z1799 100),Z2849,Z3873⟩,⟨(R u12 Z475 12),(R u100 Z2044 100),(R u121 Z3150 121),(R u12 Z475 12)⟩,⟨(R u84 Z1017 84),Z2330,Z3436,(R u84 Z1017 84)⟩,⟨(R (R Z1314 u28 28) u58 58),Z2483,Z3704,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z129 65),(R (R u100 Z1870 100) u116 116),(R u57 Z2925 57),(R (R Z4068 u32 32) u96 96)⟩,⟨(R (R (R u12 Z591 12) u28 28) u44 44),(R u121 Z2106 121),Z3211,(R (R (R u12 Z591 12) u28 28) u44 44)⟩,⟨(R u21 Z1083 21),(R u78 Z2362 78),Z3521,(R u21 Z1083 21)⟩,⟨(R u21 Z1456 21),(R Z2567 u58 58),Z3746,(R u21 Z1456 21)⟩⟩,⟨⟨(R u78 Z288 78),(R u101 Z1932 101),(R u121 Z3026 121),Z4125⟩,⟨(R u79 Z771 79),(R (R Z2191 u44 44) u59 59),Z3296,(R u79 Z771 79)⟩,⟨(R u21 Z1140 21),Z2388,Z3578,(R u21 Z1140 21)⟩,⟨Z1544,(R Z2642 u116 116),Z3776,Z1544⟩⟩,⟨⟨Z401,(R u101 Z1987 101),(R (R Z3100 u116 116) u122 122),Z4167⟩,⟨(R u84 Z922 84),Z2261,Z3333,(R u84 Z922 84)⟩,⟨Z1235,(R u79 Z2424 79),Z3641,Z1235⟩,⟨(R u100 Z1750 100),Z2771,Z3829,(R u100 Z1750 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1758,(R (R Z2802 u117 117) u120 120),Z3854⟩,⟨(R Z429 u11 11),(R u101 Z2000 101),(R u57 Z3106 57),(R Z429 u11 11)⟩,⟨Z929,(R u37 Z2278 37),Z3351,Z929⟩,⟨(R u57 (R u27 Z1251 27) 57),Z2429,Z3661,(R u57 (R u27 Z1251 27) 57)⟩⟩,⟨⟨Z88,(R Z1817 u97 97),(R (R Z2855 u117 117) u120 120),Z3878⟩,⟨(R u78 Z502 78),Z2064,(R (R Z3179 u58 58) u64 64),(R u78 Z502 78)⟩,⟨(R (R u84 Z1039 84) u116 116),Z2343,Z3473,(R (R u84 Z1039 84) u116 116)⟩,⟨(R Z1339 u122 122),(R u57 Z2490 57),Z3713,(R Z1339 u122 122)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R u101 Z1889 101),(R u121 Z2935 121),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z2140 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),(R u79 (R u78 Z648 78) 79)⟩,⟨(R u85 Z1107 85),Z2369,Z3540,(R u85 Z1107 85)⟩,⟨(R u85 Z1490 85),(R (R Z2593 u116 116) u122 122),Z3756,(R u85 Z1490 85)⟩⟩,⟨⟨(R u79 Z331 79),(R u101 Z1939 101),(R u121 Z3039 121),Z4133⟩,⟨(R u12 Z795 12),Z2218,(R (R Z3316 u96 96) u120 120),(R u12 Z795 12)⟩,⟨Z1154,(R Z2406 u15 15),Z3603,Z1154⟩,⟨(R u27 Z1571 27),Z2649,Z3784,(R u27 Z1571 27)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1785,(R u56 Z2812 56),Z3861⟩,⟨Z455,Z2020,(R u57 Z3118 57),Z455⟩,⟨(R u27 Z954 27),(R u37 Z2290 37),Z3384,(R u27 Z954 27)⟩,⟨(R (R Z1282 u81 81) u91 91),Z2444,Z3668,(R (R Z1282 u81 81) u91 91)⟩⟩,⟨⟨(R u1 Z100 1),(R u100 Z1857 100),(R u56 Z2875 56),Z3882⟩,⟨(R u79 Z551 79),(R u57 Z2076 57),Z3198,(R u79 Z551 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z2353 u14 14),Z3496,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59),Z2548,Z3719,(R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u84 Z179 84),(R u37 Z1906 37),(R u121 Z2939 121),Z4115⟩,⟨(R u78 Z715 78),(R Z2164 u122 122),Z3246,(R u78 Z715 78)⟩,⟨(R u85 Z1112 85),(R u78 Z2373 78),Z3564,(R u85 Z1112 85)⟩,⟨Z1518,Z2613,Z3760,Z1518⟩⟩,⟨⟨(R u79 Z344 79),(R u37 Z1960 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4140⟩,⟨Z883,Z2222,Z3321,Z883⟩,⟨(R u85 Z1170 85),(R u79 Z2412 79),Z3611,(R u85 Z1170 85)⟩,⟨(R (R Z1601 u91 91) u96 96),Z2753,Z3792,(R (R Z1601 u91 91) u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u100 Z1796 100),Z2823,Z3866⟩,⟨Z469,(R u56 Z2027 56),(R u121 Z3138 121),Z469⟩,⟨(R u84 Z969 84),(R u101 Z2317 101),Z3432,(R u84 Z969 84)⟩,⟨(R (R Z1310 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3686,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z117 65),(R (R u100 Z1867 100) u116 116),(R (R u56 Z2885 56) u64 64),Z3886⟩,⟨(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44),(R u121 Z2096 121),(R Z3207 u122 122),(R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44)⟩,⟨(R u21 Z1078 21),Z2358,Z3506,(R u21 Z1078 21)⟩,⟨(R (R (R Z1443 u76 76) u91 91) u96 96),(R Z2562 u58 58),Z3739,(R (R (R Z1443 u76 76) u91 91) u96 96)⟩⟩,⟨⟨(R (R Z272 u5 5) u14 14),(R u37 Z1911 37),(R u121 Z2943 121),Z4122⟩,⟨(R u78 Z722 78),(R Z2169 u122 122),Z3263,(R u78 Z722 78)⟩,⟨(R u21 Z1131 21),Z2383,Z3572,(R u21 Z1131 21)⟩,⟨Z1533,Z2636,Z3764,Z1533⟩⟩,⟨⟨Z373,(R u37 Z1972 37),Z3088,Z4152⟩,⟨(R (R Z906 u17 17) u20 20),Z2255,Z3327,(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R u79 Z2417 79),Z3632,(R (R Z1203 u20 20) u32 32)⟩,⟨(R (R Z1734 u33 33) u36 36),(R u56 Z2767 56),Z3823,(R (R Z1734 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u100 Z1800 100),Z2850,Z3874⟩,⟨Z479,Z2046,Z3158,Z479⟩,⟨(R u84 Z1023 84),Z2332,Z3437,(R u84 Z1023 84)⟩,⟨Z1317,Z2484,Z3707,Z1317⟩⟩,⟨⟨(R u65 Z130 65),(R u37 Z1873 37),(R u57 Z2926 57),(R (R Z4069 u32 32) u96 96)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u121 Z2109 121),Z3226,(R (R (R Z639 u5 5) u14 14) u15 15)⟩,⟨(R u21 Z1085 21),(R u78 Z2365 78),Z3522,(R u21 Z1085 21)⟩,⟨(R u21 Z1461 21),Z2586,Z3747,(R u21 Z1461 21)⟩⟩,⟨⟨(R u78 Z290 78),(R u101 Z1933 101),(R u121 Z3027 121),Z4126⟩,⟨(R u79 Z772 79),(R (R (R Z2193 u11 11) u44 44) u59 59),Z3302,(R u79 Z772 79)⟩,⟨(R u21 Z1141 21),Z2390,Z3579,(R u21 Z1141 21)⟩,⟨(R u78 Z1545 78),(R Z2643 u116 116),Z3778,(R u78 Z1545 78)⟩⟩,⟨⟨Z403,(R u101 Z1995 101),(R Z3101 u122 122),Z403⟩,⟨(R u84 Z923 84),(R u100 Z2263 100),Z3337,(R u84 Z923 84)⟩,⟨(R u57 (R u27 Z1239 27) 57),Z2425,Z3644,(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u100 Z1751 100),(R Z2778 u53 53),Z3830,(R u100 Z1751 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R Z1763 u97 97),(R (R Z2803 u117 117) u120 120),Z3858⟩,⟨(R u65 Z434 65),Z2009,(R u57 Z3111 57),(R u65 Z434 65)⟩,⟨(R Z934 u81 81),(R u37 Z2281 37),Z3353,(R Z934 u81 81)⟩,⟨(R u121 Z1268 121),Z2435,Z3663,(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z89 1),(R u100 Z1845 100),(R (R Z2856 u117 117) u120 120),Z3879⟩,⟨(R u78 Z503 78),(R u57 Z2067 57),(R (R Z3180 u58 58) u64 64),(R u78 Z503 78)⟩,⟨(R (R u84 Z1040 84) u116 116),Z2346,Z3488,(R (R u84 Z1040 84) u116 116)⟩,⟨(R Z1340 u122 122),(R (R (R Z2511 u17 17) u33 33) u53 53),Z3715,(R Z1340 u122 122)⟩⟩,⟨⟨(R u84 Z173 84),(R u101 Z1895 101),(R u121 Z2936 121),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u78 Z651 78),(R (R Z2141 u44 44) u58 58),(R (R Z3234 u59 59) u64 64),(R u78 Z651 78)⟩,⟨(R u85 Z1108 85),(R u78 Z2370 78),Z3543,(R u85 Z1108 85)⟩,⟨Z1496,Z2594,Z3757,Z1496⟩⟩,⟨⟨Z333,(R u101 Z1941 101),Z3052,Z4134⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),Z2219,Z3317,(R (R (R Z801 u14 14) u15 15) u32 32)⟩,⟨(R u85 Z1156 85),(R Z2408 u15 15),Z3604,(R u85 Z1156 85)⟩,⟨(R (R Z1577 u15 15) u32 32),(R u56 Z2652 56),Z3787,(R (R Z1577 u15 15) u32 32)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1786 u33 33) u36 36),(R u56 Z2813 56),Z3862⟩,⟨Z459,(R u56 Z2021 56),(R Z3129 u53 53),Z459⟩,⟨(R u27 Z956 27),Z2299,Z3399,(R u27 Z956 27)⟩,⟨Z1288,Z2450,Z3670,Z1288⟩⟩,⟨⟨(R u1 Z104 1),(R u100 Z1859 100),(R (R u56 Z2880 56) u64 64),Z3883⟩,⟨(R u79 Z556 79),(R u57 Z2080 57),Z3199,(R u79 Z556 79)⟩,⟨(R u85 Z1060 85),(R Z2354 u14 14),Z3498,(R u85 Z1060 85)⟩,⟨(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59),Z2551,Z3721,(R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u100 Z180 100),(R u37 Z1907 37),(R u121 Z2940 121),Z4116⟩,⟨(R u78 Z718 78),(R Z2166 u122 122),Z3258,(R u78 Z718 78)⟩,⟨Z1128,(R u78 Z2374 78),Z3566,Z1128⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z2615 u59 59),Z3761,(R (R Z1521 u14 14) u32 32)⟩⟩,⟨⟨(R u79 Z346 79),(R u37 Z1961 37),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),Z4141⟩,⟨Z901,(R u100 Z2251 100),Z3322,Z901⟩,⟨(R u85 Z1171 85),Z2413,Z3612,(R u85 Z1171 85)⟩,⟨Z1712,(R u56 Z2764 56),Z3794,Z1712⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u100 Z1797 100),Z2824,Z3868⟩,⟨(R u12 Z473 12),(R u56 Z2031 56),(R u121 Z3143 121),(R u12 Z473 12)⟩,⟨(R u84 Z972 84),Z2325,Z3433,(R u84 Z972 84)⟩,⟨(R (R Z1311 u28 28) u58 58),(R (R Z2461 u44 44) u64 64),Z3701,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z118 65),(R (R u100 Z1868 100) u116 116),(R u57 Z2923 57),(R (R Z3903 u32 32) u96 96)⟩,⟨(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44),(R u121 Z2100 121),(R Z3209 u122 122),(R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44)⟩,⟨(R u21 Z1080 21),(R u78 Z2359 78),Z3517,(R u21 Z1080 21)⟩,⟨(R u21 Z1449 21),(R Z2563 u58 58),Z3742,(R u21 Z1449 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u37 Z1913 37),(R u121 Z2944 121),Z4123⟩,⟨(R u78 Z723 78),Z2170,Z3291,(R u78 Z723 78)⟩,⟨(R u21 Z1132 21),Z2385,Z3574,(R u21 Z1132 21)⟩,⟨(R u78 Z1536 78),Z2639,Z3767,(R u78 Z1536 78)⟩⟩,⟨⟨Z376,Z1983,Z3097,Z4153⟩,⟨(R u84 Z920 84),(R u100 Z2257 100),Z3328,(R u84 Z920 84)⟩,⟨(R u84 Z1214 84),Z2420,Z3635,(R u84 Z1214 84)⟩,⟨(R (R Z1735 u33 33) u36 36),(R u56 Z2768 56),Z3826,(R (R Z1735 u33 33) u36 36)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u100 Z1801 100),Z2851,Z3875⟩,⟨(R Z484 u14 14),(R u100 Z2048 100),Z3167,(R Z484 u14 14)⟩,⟨(R u84 Z1026 84),Z2335,Z3439,(R u84 Z1026 84)⟩,⟨(R Z1336 u122 122),Z2486,Z3708,(R Z1336 u122 122)⟩⟩,⟨⟨Z141,(R u37 Z1875 37),(R u57 Z2927 57),(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R Z2112 u97 97),Z3227,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R u85 Z1103 85),Z2366,Z3524,(R u85 Z1103 85)⟩,⟨(R u21 Z1462 21),(R (R Z2588 u116 116) u122 122),Z3749,(R u21 Z1462 21)⟩⟩,⟨⟨(R u78 Z291 78),(R u101 Z1934 101),(R u121 Z3028 121),Z4130⟩,⟨(R u79 Z774 79),(R (R (R Z2194 u11 11) u44 44) u59 59),(R (R Z3312 u96 96) u120 120),(R u79 Z774 79)⟩,⟨(R u21 Z1142 21),Z2394,Z3598,(R u21 Z1142 21)⟩,⟨(R u78 Z1546 78),(R Z2644 u116 116),Z3780,(R u78 Z1546 78)⟩⟩,⟨⟨Z404,(R u101 Z1996 101),(R (R Z3102 u116 116) u122 122),Z404⟩,⟨(R u84 Z924 84),(R u100 Z2266 100),Z3339,(R u84 Z924 84)⟩,⟨(R u57 Z1242 57),(R u79 Z2426 79),Z3645,(R u57 Z1242 57)⟩,⟨(R u100 Z1752 100),Z2796,Z3833,(R u100 Z1752 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1765,Z2806,Z3859⟩,⟨(R u65 Z440 65),Z2011,(R u57 Z3112 57),(R u65 Z440 65)⟩,⟨Z936,(R u37 Z2284 37),Z3359,Z936⟩,⟨(R u121 Z1271 121),Z2437,Z3665,(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z91 1),(R u100 Z1846 100),(R u56 Z2862 56),Z3880⟩,⟨(R u78 Z504 78),(R u57 Z2070 57),(R (R Z3181 u58 58) u64 64),(R u78 Z504 78)⟩,⟨(R (R u84 Z1041 84) u116 116),(R Z2351 u14 14),Z3491,(R (R u84 Z1041 84) u116 116)⟩,⟨(R u27 Z1352 27),(R u121 Z2516 121),Z3716,(R u27 Z1352 27)⟩⟩,⟨⟨(R u100 Z174 100),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z2937 121),(R (R Z4078 u32 32) u96 96)⟩,⟨(R u78 Z702 78),(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),(R u78 Z702 78)⟩,⟨(R u85 Z1109 85),(R u78 Z2371 78),Z3546,(R u85 Z1109 85)⟩,⟨Z1500,Z2604,Z3758,Z1500⟩⟩,⟨⟨(R u79 Z334 79),Z1957,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z4138⟩,⟨(R u79 (R u78 Z805 78) 79),Z2220,Z3318,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1159 85),Z2409,Z3608,(R u85 Z1159 85)⟩,⟨(R u79 Z1595 79),(R u56 Z2658 56),Z3789,(R u79 Z1595 79)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1787 u33 33) u36 36),(R u56 Z2814 56),Z3863⟩,⟨(R u12 Z462 12),(R u56 Z2025 56),(R u121 Z3132 121),(R u12 Z462 12)⟩,⟨(R (R Z959 u17 17) u20 20),(R u101 Z2310 101),Z3408,(R (R Z959 u17 17) u20 20)⟩,⟨Z1296,(R (R Z2456 u44 44) u64 64),Z3677,Z1296⟩⟩,⟨⟨(R Z113 u11 11),(R (R u100 Z1865 100) u116 116),(R (R u56 Z2881 56) u64 64),Z3884⟩,⟨(R (R Z562 u76 76) u91 91),(R Z2086 u33 33),(R Z3205 u122 122),(R (R Z562 u76 76) u91 91)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R Z2355 u14 14),Z3500,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59),Z2557,Z3722,(R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59)⟩⟩,⟨⟨(R u100 (R u84 Z183 84) 100),(R u37 Z1908 37),(R u121 Z2941 121),Z4117⟩,⟨(R u78 Z720 78),(R Z2167 u122 122),Z3259,(R u78 Z720 78)⟩,⟨Z1129,(R u78 Z2375 78),Z3569,Z1129⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z2616 u59 59),Z3762,(R (R Z1524 u14 14) u32 32)⟩⟩,⟨⟨Z367,(R u37 Z1969 37),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z4146⟩,⟨Z903,Z2252,Z3323,Z903⟩,⟨Z1180,Z2414,Z3613,Z1180⟩,⟨Z1729,(R u56 Z2765 56),Z3816,Z1729⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u100 Z1798 100),(R Z2832 u53 53),Z3872⟩,⟨(R u12 Z474 12),(R u100 Z2042 100),(R u121 Z3144 121),(R u12 Z474 12)⟩,⟨(R (R Z988 u81 81) u91 91),Z2329,Z3434,(R (R Z988 u81 81) u91 91)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2482,Z3703,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u65 Z128 65),(R (R u100 Z1869 100) u116 116),(R u57 Z2924 57),(R (R Z4035 u32 32) u96 96)⟩,⟨(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44),(R u121 Z2102 121),(R Z3210 u122 122),(R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44)⟩,⟨(R u21 Z1081 21),Z2361,Z3519,(R u21 Z1081 21)⟩,⟨(R u21 Z1452 21),(R Z2565 u58 58),Z3745,(R u21 Z1452 21)⟩⟩,⟨⟨(R u78 Z287 78),Z1931,(R (R u121 Z2945 121) u122 122),Z4124⟩,⟨(R u79 Z756 79),Z2181,Z3293,(R u79 Z756 79)⟩,⟨(R u21 Z1133 21),Z2387,Z3575,(R u21 Z1133 21)⟩,⟨(R u78 Z1543 78),(R Z2641 u116 116),Z3775,(R u78 Z1543 78)⟩⟩,⟨⟨Z400,(R u101 Z1985 101),(R (R Z3099 u116 116) u122 122),Z4166⟩,⟨(R u84 Z921 84),(R u100 Z2260 100),Z3331,(R u84 Z921 84)⟩,⟨(R u84 Z1220 84),(R u79 Z2421 79),Z3639,(R u84 Z1220 84)⟩,⟨(R u100 Z1749 100),Z2770,Z3827,(R u100 Z1749 100)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z1808,Z2852,Z3876⟩,⟨(R u78 Z491 78),(R u100 Z2050 100),Z3168,(R u78 Z491 78)⟩,⟨(R u84 Z1029 84),Z2340,Z3447,(R u84 Z1029 84)⟩,⟨(R Z1337 u122 122),Z2487,Z3710,(R Z1337 u122 122)⟩⟩,⟨⟨(R u12 Z146 12),(R u37 Z1879 37),(R u57 Z2928 57),(R (R Z4071 u32 32) u96 96)⟩,⟨(R u79 (R u78 Z645 78) 79),Z2117,Z3231,(R u79 (R u78 Z645 78) 79)⟩,⟨(R u85 Z1104 85),Z2367,Z3525,(R u85 Z1104 85)⟩,⟨(R u85 Z1475 85),(R (R Z2589 u116 116) u122 122),Z3752,(R u85 Z1475 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u101 Z1936 101),(R u121 Z3036 121),Z4131⟩,⟨(R u79 Z775 79),(R (R (R Z2195 u11 11) u44 44) u59 59),(R (R Z3314 u96 96) u120 120),(R u79 Z775 79)⟩,⟨(R u21 Z1143 21),Z2399,Z3601,(R u21 Z1143 21)⟩,⟨Z1553,(R Z2645 u116 116),Z3782,Z1553⟩⟩,⟨⟨Z405,(R u101 Z1997 101),(R (R Z3104 u116 116) u122 122),Z405⟩,⟨(R u84 Z925 84),(R Z2272 u76 76),Z3341,(R u84 Z925 84)⟩,⟨(R u57 Z1245 57),(R u79 Z2427 79),Z3649,(R u57 Z1245 57)⟩,⟨(R u100 Z1753 100),Z2797,Z3835,(R u100 Z1753 100)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
