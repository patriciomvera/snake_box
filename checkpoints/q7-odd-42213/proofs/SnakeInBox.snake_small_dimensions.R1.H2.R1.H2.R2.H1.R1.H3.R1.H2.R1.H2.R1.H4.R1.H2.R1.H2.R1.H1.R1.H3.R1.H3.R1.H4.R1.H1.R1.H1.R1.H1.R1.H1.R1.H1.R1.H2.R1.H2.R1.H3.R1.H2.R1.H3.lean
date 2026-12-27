import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s2738067 : Store4 := (node (node (node (node (node (lf 57349) (lf 1116994424494424216) (lf 17114800375) (lf 57349)) (node (lf 12013723795) (lf 15906480325) (lf 3277077) (lf 12013723795)) (node (lf 125905424130181) (lf 9224371956933029675162) (lf 126456051843126) (lf 125905424130181)) (node (lf 7583703081) (lf 9076870068535266394278) (lf 7583703081) (lf 7583703081))) (node (node (lf 13221798021) (lf 103915996946589) (lf 16846119099) (lf 13221798021)) (node (lf 99516339626117) (lf 7583965201) (lf 131951059927056) (lf 99516339626117)) (node (lf 127004935774343) (lf 6510338135) (lf 131956428636256) (lf 127004935774343)) (node (lf 12550856883) (lf 1117020816129425576) (lf 12550856883) (lf 12550856883))) (node (node (lf 1122313) (lf 139650796011694) (lf 1040478) (lf 1122313)) (node (lf 118209782145171) (lf 1728659) (lf 98966515908636) (lf 118209782145171)) (node (lf 6789194545579406164104) (lf 15101304993) (lf 2080894) (lf 6789194545579406164104)) (node (lf 846777897163571364) (lf 140203907735727) (lf 846777897163571364) (lf 846777897163571364))) (node (node (lf 112711552966797) (lf 127007486173319) (lf 141304359002337) (lf 112711552966797)) (node (lf 8117414155484147122316) (lf 14430036119) (lf 131952670539816) (lf 8117414155484147122316)) (node (lf 12684992653) (lf 1044961022799544484) (lf 12684992653) (lf 12684992653)) (node (lf 9076653869361651925142) (lf 8892402629997261095088) (lf 9076653869361651925142) (lf 9076653869361651925142)))) (node (node (node (lf 1204359) (lf 12819325083) (lf 17114783959) (lf 1204359)) (node (lf 1220629) (lf 8707854109071898083468) (lf 3211559) (lf 1220629)) (node (lf 810742502202318980) (lf 16980353243) (lf 138550679928886) (lf 810742502202318980)) (node (lf 132503030849705) (lf 9076870067985174806694) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 4764803079) (lf 851282596235411612) (lf 1024060) (lf 4764803079)) (node (lf 1237015) (lf 132506252353741) (lf 98966247473176) (lf 1237015)) (node (lf 819750800968704134) (lf 140202833862871) (lf 126459138850916) (lf 819750800968704134)) (node (lf 1482805) (lf 139104396091597) (lf 1482805) (lf 1482805))) (node (node (lf 2751602697) (lf 507952) (lf 141304358756543) (lf 2751602697)) (node (lf 1677901844) (lf 1810629) (lf 1277980) (lf 1677901844)) (node (lf 8560118009301034123400) (lf 9445746397716005126304) (lf 138555109113976) (lf 8560118009301034123400)) (node (lf 846777897163456660) (lf 131407143362735) (lf 846777897163456660) (lf 846777897163456660))) (node (node (lf 114909770817679) (lf 4765294601) (lf 141304224751857) (lf 114909770817679)) (node (lf 123156108116120) (lf 2040023) (lf 100067638165556) (lf 123156108116120)) (node (lf 12819243183) (lf 843846) (lf 12819243183) (lf 12819243183)) (node (lf 101717107974313) (lf 679987) (lf 101717107974313) (lf 101717107974313)))) (node (node (node (lf 2483200005) (lf 9224227824150620029082) (lf 2039929) (lf 2483200005)) (node (lf 29138736029701) (lf 14966972615) (lf 3342661) (lf 29138736029701)) (node (lf 56628540153895) (lf 139103322218653) (lf 1753174) (lf 56628540153895)) (node (lf 1080961229026328744) (lf 136905372803303) (lf 1080961229026328744) (lf 1080961229026328744))) (node (node (lf 10134560903) (lf 8523341879) (lf 141304224653533) (lf 10134560903)) (node (lf 3691192343) (lf 1008921229322190992) (lf 125354526933016) (lf 3691192343)) (node (lf 22542605918217) (lf 1008928926708973774) (lf 1884262) (lf 22542605918217)) (node (lf 103916265447603) (lf 130307497500845) (lf 103916265447603) (lf 103916265447603))) (node (node (lf 92919001325703) (lf 15369609413) (lf 9445881521099734106334) (lf 92919001325703)) (node (lf 10268893321) (lf 1761367) (lf 139648446742556) (lf 10268893321)) (node (lf 1532079) (lf 827460) (lf 1532079) (lf 1532079)) (node (lf 30239925518358) (lf 925744) (lf 30239925518358) (lf 30239925518358))) (node (node (lf 7674638256168252850316) (lf 5369266184) (lf 1157564758855909600) (lf 7674638256168252850316)) (node (lf 55528894275589) (lf 2039961) (lf 1474612) (lf 55528894275589)) (node (lf 11745419407) (lf 6912786470) (lf 11745419407) (lf 11745419407)) (node (lf 136901614297257) (lf 2023603) (lf 136901614297257) (lf 136901614297257)))) (node (node (node (lf 11074084997) (lf 8389107741) (lf 16980599003) (lf 11074084997)) (node (lf 10537312403) (lf 16040714383) (lf 3219847) (lf 10537312403)) (node (lf 100617059377319) (lf 139103053652125) (lf 139652339056726) (lf 100617059377319)) (node (lf 3691405331) (lf 132506789388457) (lf 3691405331) (lf 3691405331))) (node (node (lf 11208417415) (lf 140200551833775) (lf 1153060609606779068) (lf 11208417415)) (node (lf 5838921751) (lf 1728595) (lf 136349643374616) (lf 5838921751)) (node (lf 26391030841352) (lf 6510329936) (lf 139653412798566) (lf 26391030841352)) (node (lf 103916265447589) (lf 140203907735783) (lf 103916265447589) (lf 103916265447589))) (node (node (lf 684626317392527492) (lf 1630279) (lf 9445881518900173848766) (lf 684626317392527492)) (node (lf 119859250946194) (lf 51682885550102) (lf 123156577386536) (lf 119859250946194)) (node (lf 15906250925) (lf 128108474179749) (lf 15906250925) (lf 15906250925)) (node (lf 101717107859607) (lf 141303419363505) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 10134659219) (lf 14631420108) (lf 3227907) (lf 10134659219)) (node (lf 95119098552453) (lf 14832853203) (lf 139650057355316) (lf 95119098552453)) (node (lf 16040452239) (lf 128108608413863) (lf 16040452239) (lf 16040452239)) (node (lf 136901614280857) (lf 1859795) (lf 136901614280857) (lf 136901614280857))))) (node (node (node (node (lf 141838207991812) (lf 12819341499) (lf 16712130791) (lf 141838207991812)) (node (lf 14161207443) (lf 13758931085) (lf 3326229) (lf 14161207443)) (node (lf 99517413499013) (lf 1810525) (lf 1490998) (lf 99517413499013)) (node (lf 62125695639569) (lf 8781695141208057757862) (lf 62125695639569) (lf 62125695639569))) (node (node (lf 1105927) (lf 139100905971885) (lf 1144052860663316666) (lf 1105927)) (node (lf 12147990677) (lf 132506252353743) (lf 139647641436176) (lf 12147990677)) (node (lf 127005875364007) (lf 8523620447) (lf 136354475212896) (lf 127005875364007)) (node (lf 12282388627) (lf 139104396091621) (lf 12282388627) (lf 12282388627))) (node (node (lf 1677795335) (lf 4161241136) (lf 1040446) (lf 1677795335)) (node (lf 118209782145159) (lf 1810643) (lf 100066027552796) (lf 118209782145159)) (node (lf 8560118009301034123428) (lf 123709890896033) (lf 136355548954736) (lf 8560118009301034123428)) (node (lf 846777897163571348) (lf 132507191861423) (lf 846777897163571348) (lf 846777897163571348))) (node (node (lf 918828892453707908) (lf 127008023044231) (lf 141304358969585) (lf 918828892453707908)) (node (lf 8117414157133615890572) (lf 122609976533143) (lf 136350717116456) (lf 8117414157133615890572)) (node (lf 15906349229) (lf 1062975421309026468) (lf 15906349229) (lf 15906349229)) (node (lf 9076626847213796245654) (lf 9445818464107209818288) (lf 9076626847213796245654) (lf 9076626847213796245654)))) (node (node (node (lf 9798992004) (lf 16845889723) (lf 17114783927) (lf 9798992004)) (node (lf 15944596496403) (lf 14027448519) (lf 3309863) (lf 15944596496403)) (node (lf 1026915284316102788) (lf 15101305037) (lf 139650191573046) (lf 1026915284316102788)) (node (lf 97318390276241) (lf 132506789404901) (lf 97318390276241) (lf 97318390276241))) (node (node (lf 2617434119) (lf 1135011022429847708) (lf 8389361724) (lf 2617434119)) (node (lf 1677910035) (lf 123709085556881) (lf 100065759117336) (lf 1677910035)) (node (lf 1035923583082487942) (lf 140202833862863) (lf 1867876) (lf 1035923583082487942)) (node (lf 32988906012708) (lf 139104396091565) (lf 32988906012708) (lf 32988906012708))) (node (node (lf 2751668233) (lf 491568) (lf 140204578824415) (lf 2751668233)) (node (lf 1677901832) (lf 1810581) (lf 131951865233436) (lf 1677901832)) (node (lf 8560118009301034107016) (lf 15504023779) (lf 139654620758136) (lf 8560118009301034107016)) (node (lf 1499191) (lf 1144046262788145326) (lf 1499191) (lf 1499191))) (node (node (lf 6493974569610265067656) (lf 5436399625) (lf 141304224686305) (lf 6493974569610265067656)) (node (lf 1351717) (lf 1761433) (lf 117659824472116) (lf 1351717)) (node (lf 11879702671) (lf 843814) (lf 11879702671) (lf 11879702671)) (node (lf 101717107974297) (lf 2056439) (lf 101717107974297) (lf 101717107974297)))) (node (node (node (lf 4630683653) (lf 1548349) (lf 17249018041) (lf 4630683653)) (node (lf 10182836931262867980292) (lf 16040714439) (lf 3195229) (lf 10182836931262867980292)) (node (lf 1324087979945549830) (lf 16980353229) (lf 131955757547606) (lf 1324087979945549830)) (node (lf 1080961229026328720) (lf 132506789404841) (lf 1080961229026328720) (lf 1080961229026328720))) (node (node (lf 11208302727) (lf 1040447) (lf 141304224653501) (lf 11208302727)) (node (lf 5838675991) (lf 1080978823360118928) (lf 126454038577176) (lf 5838675991)) (node (lf 26940786647049) (lf 1144036915530088654) (lf 131956831289446) (lf 26940786647049)) (node (lf 101716973740181) (lf 1080994217999302828) (lf 101716973740181) (lf 101716973740181))) (node (node (lf 84122371432581) (lf 125907840311429) (lf 9445881521099734106302) (lf 84122371432581)) (node (lf 102265051635858) (lf 51682885648454) (lf 98967321215016) (lf 102265051635858)) (node (lf 12483674284) (lf 827428) (lf 12483674284) (lf 12483674284)) (node (lf 34088551759894) (lf 7583957040) (lf 34088551759894) (lf 34088551759894))) (node (node (lf 7674638256168252850312) (lf 1695949) (lf 3162371) (lf 7674638256168252850312)) (node (lf 1315106069458231300) (lf 16711950489) (lf 131953475846196) (lf 1315106069458231300)) (node (lf 16040452263) (lf 128108608643271) (lf 16040452263) (lf 16040452263)) (node (lf 136901614297241) (lf 2056419) (lf 136901614297241) (lf 136901614297241)))) (node (node (node (lf 13221568645) (lf 103916399665309) (lf 16980598971) (lf 13221568645)) (node (lf 12147925139) (lf 1712209) (lf 83572547584016) (lf 12147925139)) (node (lf 127005338443943) (lf 9298167940976811278492) (lf 125359358771296) (lf 127005338443943)) (node (lf 12282405043) (lf 136904835899561) (lf 12282405043) (lf 12282405043))) (node (node (lf 13355901063) (lf 105015844192430) (lf 1139548160517701820) (lf 13355901063)) (node (lf 100615582834835) (lf 5839151123) (lf 138548666662936) (lf 100615582834835)) (node (lf 26391030824968) (lf 6510313552) (lf 1966192) (lf 26391030824968)) (node (lf 103916265447573) (lf 132507192058063) (lf 103916265447573) (lf 103916265447573))) (node (node (lf 756688309476966532) (lf 6912925767) (lf 9408965512754617893054) (lf 756688309476966532)) (node (lf 103914654638229) (lf 14430134423) (lf 125355600674856) (lf 103914654638229)) (node (lf 12684992677) (lf 130307497435301) (lf 12684992677) (lf 12684992677)) (node (lf 105015642742935) (lf 141303419347177) (lf 105015642742935) (lf 105015642742935))) (node (node (lf 12013707411) (lf 14027432133) (lf 3252619) (lf 12013707411)) (node (lf 125905692598437) (lf 16846135515) (lf 117659958689846) (lf 125905692598437)) (node (lf 8781505959783715618958) (lf 127008828350631) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136901614182553) (lf 1859763) (lf 136901614182553) (lf 136901614182553))))) (node (node (node (node (lf 1106053) (lf 12685107379) (lf 16712130743) (lf 1106053)) (node (lf 12013756563) (lf 15906611405) (lf 3178789) (lf 12013756563)) (node (lf 125906229502117) (lf 68725987057693) (lf 131953610063926) (lf 125906229502117)) (node (lf 7583703057) (lf 9076843046387410583718) (lf 7583703057) (lf 7583703057))) (node (node (lf 1543577607) (lf 139100905971869) (lf 2072701) (lf 1543577607)) (node (lf 12147925125) (lf 123709085573265) (lf 85772107743256) (lf 12147925125)) (node (lf 127005338427527) (lf 8523604055) (lf 138553498501216) (lf 127005338427527)) (node (lf 12550824083) (lf 132507057823949) (lf 12550824083) (lf 12550824083))) (node (node (lf 1677795333) (lf 4161241136) (lf 8523595838) (lf 1677795333)) (node (lf 963853893275631750) (lf 1728709) (lf 117658213859356) (lf 963853893275631750)) (node (lf 8560081976655523119240) (lf 15101206689) (lf 138554572243056) (lf 8560081976655523119240)) (node (lf 828761849185206420) (lf 140203773452495) (lf 828761849185206420) (lf 828761849185206420))) (node (node (lf 113261375783055) (lf 117661570228358) (lf 141304358969569) (lf 113261375783055)) (node (lf 6375858199) (lf 9076798001593970114710) (lf 138549740404776) (lf 6375858199)) (node (lf 15906218125) (lf 1062977070777794724) (lf 15906218125) (lf 15906218125)) (node (lf 9076653869361651826838) (lf 9445818464106941382832) (lf 9076653869361651826838) (lf 9076653869361651826838)))) (node (node (node (lf 1089541) (lf 12550824091) (lf 16577781943) (lf 1089541)) (node (lf 29138736029715) (lf 14966989007) (lf 3244337) (lf 29138736029715)) (node (lf 1026919682631049348) (lf 16980386013) (lf 123159664394326) (lf 1026919682631049348)) (node (lf 132503030833321) (lf 136904835916005) (lf 132503030833321) (lf 132503030833321))) (node (node (lf 4764917767) (lf 1564735) (lf 139105067180253) (lf 4764917767)) (node (lf 30238247673875) (lf 132506252353681) (lf 117657945423896) (lf 30238247673875)) (node (lf 1384489) (lf 140202699612375) (lf 136354743648356) (lf 1384489)) (node (lf 32988906012692) (lf 139104127590605) (lf 32988906012692) (lf 32988906012692))) (node (node (lf 84122371432583) (lf 1613893) (lf 140204578824383) (lf 84122371432583)) (node (lf 1677885448) (lf 1613973) (lf 136349911810076) (lf 1677885448)) (node (lf 1433773) (lf 15436906723) (lf 139654889193596) (lf 1433773)) (node (lf 34088551858214) (lf 1974385) (lf 34088551858214) (lf 34088551858214))) (node (node (lf 7674566190327676371080) (lf 4698177544) (lf 1157564759124410608) (lf 7674566190327676371080)) (node (lf 55528894308389) (lf 2040033) (lf 123157382692916) (lf 55528894308389)) (node (lf 16040468655) (lf 6912786470) (lf 16040468655) (lf 16040468655)) (node (lf 136901614297269) (lf 2023651) (lf 136901614297269) (lf 136901614297269)))) (node (node (node (lf 9463472261) (lf 4094074909) (lf 1153058410315186360) (lf 9463472261)) (node (lf 99516071190675) (lf 13893165199) (lf 3318163) (lf 99516071190675)) (node (lf 1324114368224616454) (lf 14832738461) (lf 136353804124246) (lf 1324114368224616454)) (node (lf 1466419) (lf 136904835915945) (lf 1466419) (lf 1466419))) (node (node (lf 13355786375) (lf 8523341879) (lf 1153060609606910172) (lf 13355786375)) (node (lf 47832447000599) (lf 1080987069898670224) (lf 1245208) (lf 47832447000599)) (node (lf 26391030841380) (lf 1843297) (lf 136354877866086) (lf 26391030841380)) (node (lf 103915996995749) (lf 1135039063399170220) (lf 103915996995749) (lf 103915996995749))) (node (node (lf 92919001325701) (lf 15369543813) (lf 9445881521099733975230) (lf 92919001325701)) (node (lf 119857237680274) (lf 51682885648406) (lf 100066832859176) (lf 119857237680274)) (node (lf 11879686309) (lf 6778552356) (lf 11879686309) (lf 11879686309)) (node (lf 105015777091751) (lf 132507192107241) (lf 105015777091751) (lf 105015777091751))) (node (node (lf 7674638256168252833928) (lf 1794253) (lf 3187075) (lf 7674638256168252833928)) (node (lf 1315106070263537668) (lf 136354475983000) (lf 136351522422836) (lf 1315106070263537668)) (node (lf 12819226767) (lf 131407277777095) (lf 12819226767) (lf 12819226767)) (node (lf 101716973658265) (lf 2056403) (lf 101716973658265) (lf 101716973658265)))) (node (node (node (lf 11074117765) (lf 139100906021045) (lf 17114816731) (lf 11074117765)) (node (lf 99516071190661) (lf 7584096337) (lf 92368640737296) (lf 99516071190661)) (node (lf 100616656707719) (lf 1826911) (lf 126458870415456) (lf 100616656707719)) (node (lf 12550840499) (lf 136905372803241) (lf 12550840499) (lf 12550840499))) (node (node (lf 13356032135) (lf 139650796044470) (lf 1153060608667254972) (lf 13356032135)) (node (lf 100615582834823) (lf 1761491) (lf 139648178307096) (lf 100615582834823)) (node (lf 101716168335525) (lf 15101321377) (lf 2031736) (lf 101716168335525)) (node (lf 101716973625493) (lf 132507192058031) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 756688309946753158) (lf 6912794631) (lf 141304359002361) (lf 756688309946753158)) (node (lf 103914386137229) (lf 14967038151) (lf 126455112319016) (lf 103914386137229)) (node (lf 11611185293) (lf 1062977070778040516) (lf 11611185293) (lf 11611185293)) (node (lf 7010591510958326464662) (lf 9445818464107210014928) (lf 7010591510958326464662) (lf 7010591510958326464662))) (node (node (lf 14161191059) (lf 15906513101) (lf 3260675) (lf 14161191059)) (node (lf 99517145063557) (lf 16846151899) (lf 123157516910646) (lf 99517145063557)) (node (lf 1450033) (lf 131407143297191) (lf 1450033) (lf 1450033)) (node (lf 833265998702641304) (lf 1728691) (lf 833265998702641304) (lf 833265998702641304))))) (node (node (node (node (lf 1204357) (lf 16845873339) (lf 17114783975) (lf 1204357)) (node (lf 7748434236364146507923) (lf 15906480269) (lf 3309861) (lf 7748434236364146507923)) (node (lf 125906229436549) (lf 191323345494044) (lf 136351656640566) (lf 125906229436549)) (node (lf 1369155862660448272) (lf 9076870068535266164902) (lf 1369155862660448272) (lf 1369155862660448272))) (node (node (lf 2617319431) (lf 139100905906333) (lf 1024092) (lf 2617319431)) (node (lf 6641530511650192507012) (lf 132505178595473) (lf 92369177608216) (lf 6641530511650192507012)) (node (lf 127005875298439) (lf 140202833862875) (lf 139653010145376) (lf 127005875298439)) (node (lf 837769598330101906) (lf 132507057823917) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 1677860873) (lf 507964) (lf 141304358887615) (lf 1677860873)) (node (lf 1253401) (lf 14161584277) (lf 123155772080156) (lf 1253401)) (node (lf 8560118005452542083208) (lf 17248821409) (lf 139654083887216) (lf 8560118005452542083208)) (node (lf 846776247694688404) (lf 140203773452463) (lf 846776247694688404) (lf 846776247694688404))) (node (node (lf 113261375774854) (lf 5436399685) (lf 141304358904033) (lf 113261375774854)) (node (lf 123705863938193) (lf 1843415) (lf 139649252048936) (lf 123705863938193)) (node (lf 11879702695) (lf 1892455) (lf 11879702695) (lf 11879702695)) (node (lf 9076653868811560468630) (lf 9445818463007429755056) (lf 9076653868811560468630) (lf 9076653868811560468630)))) (node (node (node (lf 1409359877) (lf 16845856923) (lf 16577650871) (lf 1409359877)) (node (lf 29139004497941) (lf 16040730831) (lf 3350935) (lf 29139004497941)) (node (lf 1368103) (lf 15101304989) (lf 125358687682646) (lf 1368103)) (node (lf 132503030800529) (lf 128108608659625) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 4765048839) (lf 516151) (lf 139105067180221) (lf 4765048839)) (node (lf 47830433718291) (lf 1080987069898670284) (lf 123155503644696) (lf 47830433718291)) (node (lf 26940786663461) (lf 140202699579599) (lf 139653278580836) (lf 26940786663461)) (node (lf 32988905898004) (lf 139104127590573) (lf 32988905898004) (lf 32988905898004))) (node (node (lf 92918464454791) (lf 178127595151364) (lf 140203773386943) (lf 92918464454791)) (node (lf 10805780631) (lf 120960373522580) (lf 138548935098396) (lf 10805780631)) (node (lf 1532077) (lf 1876069) (lf 1532077) (lf 1532077)) (node (lf 34088551858198) (lf 925776) (lf 34088551858198) (lf 34088551858198))) (node (node (lf 7674638247921714299016) (lf 5369282568) (lf 1157564759124345056) (lf 7674638247921714299016)) (node (lf 55528088969221) (lf 1843353) (lf 126455917625396) (lf 55528088969221)) (node (lf 12819226791) (lf 6912786470) (lf 12819226791) (lf 12819226791)) (node (lf 101717107875993) (lf 2023635) (lf 101717107875993) (lf 101717107875993)))) (node (node (node (lf 10000343173) (lf 8389107765) (lf 17114833147) (lf 10000343173)) (node (lf 99516339626131) (lf 16040845519) (lf 3285391) (lf 99516339626131)) (node (lf 1324114369164140550) (lf 16980353181) (lf 138552827412566) (lf 1324114369164140550)) (node (lf 3691421747) (lf 136905372803301) (lf 3691421747) (lf 3691421747))) (node (node (lf 11208351879) (lf 140200551866551) (lf 1153060609606910140) (lf 11208351879)) (node (lf 47832446984211) (lf 1080987069898653840) (lf 131951596797976) (lf 47832446984211)) (node (lf 22542538801160) (lf 6510329948) (lf 138553901154406) (lf 22542538801160)) (node (lf 103915996995733) (lf 1135037413527748780) (lf 103915996995733) (lf 103915996995733))) (node (node (lf 92919001391241) (lf 125358017388676) (lf 9445881521099197104318) (lf 92919001391241)) (node (lf 119859250954395) (lf 47834259308566) (lf 117659019165736) (lf 119859250954395)) (node (lf 12685025453) (lf 130307766132901) (lf 12685025453) (lf 12685025453)) (node (lf 105015777091735) (lf 141303419363565) (lf 105015777091735) (lf 105015777091735))) (node (node (lf 1543675923) (lf 1794255) (lf 3195139) (lf 1543675923)) (node (lf 99517413531813) (lf 14967087323) (lf 138550545711156) (lf 99517413531813)) (node (lf 16040583343) (lf 131407277777063) (lf 16040583343) (lf 16040583343)) (node (lf 136901614280873) (lf 2056371) (lf 136901614280873) (lf 136901614280873)))) (node (node (node (lf 11074183301) (lf 139100906021021) (lf 17114816699) (lf 11074183301)) (node (lf 12147957909) (lf 6510223377) (lf 100065222246416) (lf 12147957909)) (node (lf 127005875314855) (lf 69825498701911) (lf 1835104) (lf 127005875314855)) (node (lf 12148170899) (lf 1080992019110461608) (lf 12148170899) (lf 12148170899))) (node (node (lf 7305658333200028598407) (lf 139650796044462) (lf 2089087) (lf 7305658333200028598407)) (node (lf 118209782161559) (lf 1794259) (lf 92369446043676) (lf 118209782161559)) (node (lf 101716705222823) (lf 15101305041) (lf 2064508) (lf 101716705222823)) (node (lf 103915996881045) (lf 140203907735759) (lf 103915996881045) (lf 103915996881045))) (node (node (lf 756688309946753156) (lf 127008023109831) (lf 141304359002353) (lf 756688309946753156)) (node (lf 8117414157133615939724) (lf 16577650887) (lf 1376296) (lf 8117414157133615939724)) (node (lf 15906218149) (lf 1062977070778040484) (lf 15906218149) (lf 15906218149)) (node (lf 9076653869361651925158) (lf 9445818464107210014896) (lf 9076653869361651925158) (lf 9076653869361651925158))) (node (node (lf 10403111059) (lf 14832738501) (lf 3293443) (lf 10403111059)) (node (lf 125906229469349) (lf 16846119067) (lf 125356540198966) (lf 125906229469349)) (node (lf 3288670225) (lf 9076870068535266394310) (lf 3288670225) (lf 3288670225)) (node (lf 1116994424628641944) (lf 1126035161941164210) (lf 1116994424628641944) (lf 1116994424628641944))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb4a2a7c22f048d 0xc5c266455184b6 0x7741f881e4899b 0x7960cd81e083bb) (w 0x28605080fd0391 0xb622a9c2350889 0x96c16c45558642 0xfc41fd83808aaf)) (q (w 0x3fc07b83b28ab3 0xff41638281038e 0x157602380ca8ab7 0x73a16ac3e905a9) (w 0x10d22afc0b9032e 0x2cc2aa4561882e 0x159622e85608ac7 0x15822b3c3eb0869))) (q (q (w 0x139c27284db0746 0x105c21c44db89c2 0x105c11184388ad3 0x105c21b456b88c2) (w 0x15be23085688adb 0x10f22b8c0f702a5 0x27c27c45738746 0x15de0cf81c28aeb)) (q (w 0x26c00545798136 0x15f620581e08af7 0x9222bfc2250871 0x7bc2744581845a) (w 0x7ac26a458389a6 0x130a2c1c58303ea 0xe1a2c2c4bf03de 0x7722c3c11f081a)))) (q (q (q (w 0x8dc0a945898232 0x100422e8414846f 0x16360fb84148b17 0xfbe1f783fd03c5) (w 0x15ba2c7c4190601 0x2ec0054591861a 0x16562858593817a 0x11ba2bdc0a50af5)) (q (w 0x9222cbc3b707c2 0x166e11885998302 0x12aa2cec17d0495 0x13a22cfc4a903da) (w 0x167e2cf81f303f2 0xb4a2d0c0ed0355 0xa7419c42d3863e 0xb4a2d2c31f0b47))) (q (q (w 0x86412542d38572 0x16a618f85528b4f 0x16ae0c082330491 0x65c0e645ad896e) (w 0x16be20b8450839b 0xed2024c0490935 0x16c61ae836102be 0x4222d9c22302a5)) (q (w 0x8742d945b5803e 0xf4a2dbc1c30b67 0x8cc22245b98302 0x7122dec31f0b77) (w 0x9542d845bf8ae2 0x17060cb81aa8b63 0x54a2e1c19b0389 0xeb41af45c5833a))))) (q (q (q (q (w 0x172610981c28b8f 0x172e10f822702a5 0x21a2e6c3230671 0x6841ff4087833e) (w 0x25e04b85768b9f 0x7322bbc1a102a5 0xa7419d41cd8462 0xf940ac83dc8ba3)) (q (w 0x5bc0ea823a8ba7 0xa442288459083e 0x175601e841504ca 0x17522ebc2dd08b1) (w 0xdf41bc840305d2 0xf742e983b68bab 0x176e20f81528bb3 0x13ac2eec2170495))) (q (q (w 0x5f409f812903da 0x73427545df87ca 0x43c27d812903ee 0x12c0c08138839b) (w 0x73408f84d70bc3 0x73608785df0a26 0x12c2efc29d04dd 0xf9426b85130bc7)) (q (w 0xa2c0e681670236 0xf412c851904ca 0x178a0e6c37906fa 0x2d416c45e584b2) (w 0x17a62f284d48bcf 0x14122f5c19703a1 0x99414583e50b52 0x17b42d485e88bdb)))) (q (q (q (w 0x17a601e812902ce 0x12c2f7c0b30195 0x13822f9c4d30be3 0x5f41f285f58be2) (w 0x99414585f30bba 0xf42f481ed0b4a 0x17de1bc837d039a 0x17dc2fcc5f109cd)) (q (w 0x17b42a345f7839a 0x99414583e50bdb 0x142c19085e68bf7 0x47c09f85fb0b4a) (w 0xf412c81cd0bee 0x736174837906fa 0x12d22fbc1810bb9 0x32a0e6c5d5039a))) (q (q (w 0x73420a45d58152 0xa0e6c3790806 0x9b223cc47b08f2 0x15dc0f0447b8096) (w 0x66c0e045778246 0x17f60cf800a8bf7 0x54a050c1c30142 0x4142fd45ff8236)) (q (w 0x180e0f685c28c03 0x86e110821b02a5 0x17f2050c1f70142 0x17f60e481c301fa) (w 0x16fe1fb82070b7d 0x181622e84630a89 0x18142a684690a8d 0x4a420d85ce8c0b)))))) (q (q (q (q (q (w 0x174c0b3813f02a6 0x7c0e145cf87ca 0x182600c805a8c0f 0x69a305c15b0385) (w 0x7b42fd4085810a 0x12c023849c8c1b 0x18460f681e48c1f 0xa309c3af06bd)) (q (w 0xb5a239c47508e6 0x2840944475816a 0x185604480c88143 0x144a30bc41708a5) (w 0xf9430cc4d70bc2 0x99230dc28b04be 0x43c30d861d85d2 0x12d41bc837d007a))) (q (q (w 0x18862f084e68c3f 0x17a6168810f0bd2 0x99414583e50bda 0x48c30b861f05a2) (w 0xf40b781670236 0xde420184b506fa 0x43c2d286208bdb 0x4a40ea8617096a)) (q (w 0xde420a803d0bda 0x90a30fc40306fa 0xb4c2e742438466 0xa2c2f884e709c2) (w 0x185c168825904ca 0xdec01e812903aa 0xde420a85ed096a 0xb4e30f840306fa)))) (q (q (q (w 0x187e1f2828b04c9 0x179c2d7831f0a8d 0x96428282650522 0x17aa310c2d10c3e) (w 0x169428584f9016a 0xb4413282910b5e 0x47c0fb813f0c42 0xdf401e810f05a6)) (q (w 0xde42018415096a 0x16bc2e6851885a7 0xba41328291053a 0x100c169837d007a) (w 0xba430f85128b9b 0xdf401e813f0b9a 0xb4c1bc8403082a 0x10e41098242827f))) (q (q (w 0x144c2e783f50586 0xa2c30d85e102fa 0xba426b82650a32 0x4fc09481d50c2e) (w 0xf408785ed05a6 0x105425a837b06fa 0x17d209fc3790806 0x43c17486190b46)) (q (w 0x12d409f832308d2 0x168c28242d3823e 0x16a42d185128b9b 0xc8c16982e90b9a) (w 0x1462169c13f08d2 0x168c17485cd8642 0x1094169845d0c0a 0xc0c19b413f827e))))) (q (q (q (q (w 0x4a40cd85b685a7 0xb3c00d800a8b6f 0x7140a583fd033e 0x15ec2fe80f702ae) (w 0x3f4160800a8037 0x17142bd81c507fe 0x9dc050831b0036 0x16fc174826504e6)) (q (w 0x47c08d81f70bfa 0x15ec1bd83790806 0x9642b1401b807a 0x12d417484d70143) (w 0x16fe09f83350036 0x171616b83e903a1 0x104c22c45cf816a 0x4fc1be84030846))) (q (q (w 0xf4132829104ee 0x17b612a83608bd7 0x7342f4c5e90a89 0xedc1f0846f0c32) (w 0x116c160800b0bda 0x6c40dc85eb07fe 0xdf41bc810f0806 0x4fc00d84b506f6)) (q (w 0x5bc0a8814d066a 0xa2c139812302ce 0x6c601e82650522 0x116c00585ed0b2d) (w 0xcd40e283f7033e 0xa4414582730af6 0x165a2f5c41504ca 0xb042cbc00b020e)))) (q (q (q (w 0xa2c13983ff08b6 0x6d420a82650522 0x5bc0b381b10bd6 0xdec09f8335029a) (w 0x100c01e837906fa 0x118c2e78618836b 0x6c420a81b50846 0xde4087840304b2)) (q (w 0xcd409f801b096a 0xf4132827702a2 0x6c42f884fa8363 0xba409185bf096a) (w 0x186c30f85e88363 0x100c20981cd08b2 0x4fc1be8379021e 0x12d401e82650522))) (q (q (w 0x67c22d8596836b 0x10540e181c907ee 0xdf41bc8403036a 0xcd409f801b0af6) (w 0x48c0b3816f029a 0xa4414582730362 0x6c601e82e904ca 0xf820dac04b0195)) (q (w 0x2c08383b70b3a 0x116c1ff846f0582 0xa440a982070406 0x84c13282730516) (w 0x10540e1815b05d2 0x4a40f6819b0c06 0x100c2bd801b0362 0xdf41bc803d066a))))))) (q (q (q (q (q (q (w 0x8aa00dc13f06f6 0x4da0d8c163040e 0xf413241cd81da 0x97c05084fa86f7) (w 0x5c60b880668143 0x2841bdc2e906f5 0x173c28840a1896a 0x97c25a810f04b2)) (q (w 0x332050c0a106f6 0x17c425a4597811e 0x145c050811f09ca 0x604125413f827e) (w 0xdee12f837a8b7f 0x12c066413f827e 0x17ae10b84288bd3 0x8b4123413f827e))) (q (q (w 0x135c18f84e68bfb 0xb040d183fe8c0b 0x4fc2f984ea8c33 0x6e12f801b096a) (w 0x187400d811f0141 0x1b200dc2f1007a 0x11a41f2405380a6 0x4fe11782488143)) (q (w 0x83e107820d07fd 0x99230dc17f0495 0x56c115461f8522 0x175c30f84588c43) (w 0xbce17985268baf 0x10540f981fb0251 0xf417985d702de 0x13f42e7850c85e7)))) (q (q (q (w 0x964176861f895e 0x188e174801b021e 0x100c31181d50bad 0x100c20a837d007a) (w 0xbb429345d786f2 0x6c17985d70c47 0xbce201837906fa 0x4e22ebc1ed0829)) (q (w 0xa041af41398096 0x188e00d86228c4b 0x12bc23185e10a41 0x119400d810f05e2) (w 0x187a2f0c2f30c46 0x47c12c810f05e2 0x188c23285e109b2 0xbce1bd801b05e6))) (q (q (w 0x8fa1bdc3250b75 0xe122ddc14d029e 0x1786201838d0696 0x187e00380050189) (w 0x1832311c3c702a5 0x2a303c19b0c0e 0x42c0e046278182 0x78a314c14f033a)) (q (w 0xf2a315c03b007a 0xd2c1c0462d8526 0x18c604f81c48c5f 0x7140e182030c41) (w 0x18ce04f81c28c43 0x111231ac3a3086d 0x96c2894637864a 0x18ee01a83848c73))))) (q (q (q (q (w 0x70231ec3f308a5 0x49c0f1463f87f6 0x190e12d82d68c83 0x8fa1b8c25b06e1) (w 0x8e411b423f8406 0x191608381c4846f 0x114c323c17303bd 0x192620584170472)) (q (w 0x66c0f2816f03c5 0x71211fc1e5047e 0x5fc250460b8c16 0xa841e9464b8302) (w 0x79611b81e48c9b 0x70a327c1550321 0x79211fc19b047e 0x19242d941e58816))) (q (q (w 0xe40ef46518336 0x19561a5837e8ca7 0x195e21a83f306c5 0x115e22b83eb08b1) (w 0x184201bc03702e1 0x8340424171880a 0x83620285d6810b 0x181a0d8c42f0361)) (q (w 0x10342bb445983da 0x11fe23f80028aef 0xa23bc4770005 0x1264249400388fa) (w 0x11de24c847688fb 0x11fa001c4970005 0x123c241447f892a 0x123e2bb81dc8907)))) (q (q (q (w 0x157a249c0ed06a5 0x3b41aa4495845e 0x85410b84ce86ab 0x8bc05c81ce892f) (w 0x133e20683848933 0xaa41ee4577823e 0x58c21c42a9874a 0x64a2ebc3b307bb)) (q (w 0x8ac0e1419382d2 0x181e1fb841f0c16 0x91a2bec2370af9 0x85412546118466) (w 0x19360c2864c8cb3 0x16bc22a81770475 0x3f40e2465b882e 0x864260465d8336))) (q (q (w 0x175c21a44c1842e 0x197e10c854e8baf 0xb3a330c3170871 0x84c1254663849a) (w 0x67400f81c08ccb 0x57c1d946298c52 0x19a620b84548ccf 0x70c00f815f0215)) (q (w 0x10f421c83f70382 0x67431481c2803f 0x6660cc81ce8c53 0x102433440ad815a) (w 0x19b61f481ce8cd7 0x1202337c41b0871 0x2c406540038006 0x19c601082568903)))))) (q (q (q (q (q (w 0x19c2339c29d07a5 0xa1421c46718502 0x19de05881ce8ceb 0x19ca33cc4290a7d) (w 0x66c0ff467b8302 0x16ba33ec1c9038e 0x48c2d9467f88be 0x19f407583528d03)) (q (w 0x19aa341c2470426 0x394341468588be 0x1a0429c40e5818e 0x1a0e0b985b28d03) (w 0x334065808901c9 0x1a1e19b812d0096 0x19f2001c0030125 0xb41b7468981d6))) (q (q (w 0x11e4246436f8056 0x12361dc83e488f3 0x1a2e0e383f70871 0x392346c3230881) (w 0x32c0668089025a 0xaf416740e58266 0xb423d824d0d1f 0x11ee22f8540805b)) (q (w 0x185a348c53f0a76 0x8b40f386810d06 0x66c3458213048e 0xd44204826706da) (w 0x1a4429f85410a06 0x2a409780eb0606 0x4cc06580cd0112 0x1a1c33d80e50672)))) (q (q (q (w 0x84c12340e58d1a 0xdb621c812f845a 0x1202072c0e506a5 0x39607283530266) (w 0x198e15e80a30cc5 0x22403b802d0005 0x4cc07780cb019a 0xb618183050352)) (q (w 0xd4a077c0770005 0x14ac34380e5005a 0x39605481b4805b 0x2a099c04b0275) (w 0x2243444681814a 0xb3a341c0cd0276 0x1a0a343c2bd0146 0x16ba341c12d018e))) (q (q (w 0xeac2b64689877e 0x117c2b4468d8446 0x84c02586828d23 0xbd2016c02d0496) (w 0xb60168335018e 0x1a0e1de81230701 0x9c2346c45f0d19 0xaf417242718096)) (q (w 0x1a5618982788d27 0xe141bf817302a5 0x10e41d583f30836 0xba40164697887a) (w 0x17ec22c810a805b 0xef41c3469983da 0x1a7618283368d37 0xee422883f30701))))) (q (q (q (q (w 0xdfa34fc39108c6 0xee400d845107e6 0x1a7e23183910d3e 0x1a8618282190855) (w 0xce2351c45d0ad9 0xce2352c29d063a 0x96417246a7853e 0x86412346a98152)) (q (w 0xdfc0b981288d57 0x19d435146ad870a 0x1abe17d84228ceb 0x1ac61d483130ac1) (w 0x1312359c67b0a25 0x194434c46b58d42 0x86c0e1469983da 0xb428846b78146))) (q (q (w 0x10dc0af860c805b 0x117420b86510d32 0xa3c1e5469983da 0x2c411781ce8d73) (w 0x1af614082568d77 0xe0235fc11903bd 0x100421f837f05e6 0xa44171826485e7)) (q (w 0xc8419b42e38076 0xd6e1ad82ce8d83 0x1c4039801500c5 0x1c61188246802b) (w 0x902039c0a903b9 0x185a11ec23d02a2 0xe8c21a42418816 0x190620686408d87)))) (q (q (q (w 0x42a019c0330c75 0xd7a31dc1c50c16 0x1052362c3a7020a 0xe4420a46c78806) (w 0xe02365c4030d93 0xce2366c37f0036 0xd2c1af46cf8642 0x1b4e1cb84148da3)) (q (w 0xd2c1ae46d588c6 0x5dc32346d7871a 0x1b6609385e08c8f 0x66c202865302e1) (w 0x1b6e23486d28ca7 0x105c22e86510871 0xe601c812a8dbb 0x100c1c6834b0d99))) (q (q (w 0x100c1c684148257 0xe8c2b386da8dbf 0x1b6e11086008acf 0x322370c34b07fd) (w 0xee422846e3811e 0xcac22b4451880e 0x422373c3bf0dcb 0x65c33b46e982be)) (q (w 0x8c42214677846a 0x1bb60dc835e8dd7 0xd22377c19507fd 0xd2c1b046f1861e) (w 0x1bd611882448de7 0xc06193841d0601 0x2d40cb8231039d 0x1be60b183b48def)))))))) (q (q (q (q (q (q (q (w 0x15ba37dc3c307bd 0x47c0a346fd861e 0x1c0623585728dff 0x10d2381c40f03cd) (w 0x1c1620b83a308be 0x1582383c4690829 0x1c2e186870988c2 0x1c1a386c11f03c5)) (q (w 0xcac344470f8722 0x5760ae81088d13 0x170a388c1e90385 0xd82389c1e901fe) (w 0x85c12342cd859a 0x1c5e0b683ca8e2b 0x172c1de818907bd 0x6240a44719887a))) (q (q (w 0x10340ef471b8236 0x1c7e203837e8e3b 0x1c861dc8407070d 0xd740ad80210211) (w 0x1c8e1a585768043 0x1c96160809b010d 0x73a120c2370481 0x1ca605a872785aa)) (q (w 0x10d40b1820302a5 0x6cc0d3472b8872 0xec41b1407b80f6 0x1c8e1c787228367) (w 0x1972396c29d0d9d 0x51a32ec1e9013a 0x18ba00bc0fd002e 0x1724123462f8246)))) (q (q (q (w 0x1cbe08286128b93 0x1cc61dc84070c2d 0xe74399c4630829 0x100423284148e6b) (w 0x1cde182833a88cb 0x99234dc11b0d35 0x1cee1c087398526 0xee4179473d8aee)) (q (w 0xa1c0b283b28e7f 0x179e12d85e682cb 0xce2317c40d0c5d 0x118c36447418536) (w 0x1cfe1c8873e8d93 0x1cc2329c1ed0ca5 0x101c364473188be 0x1a7e203869e8d93))) (q (q (w 0x1b82366c4030d99 0x11a42b347438806 0x1c6e1c9871a8acf 0x181a34dc3930d35) (w 0x105c33a4607882e 0x1b760f686dc8ceb 0x17a38cc3930e31 0xad202ec05d000a)) (q (w 0xe1a02fc2b704e6 0x1b5215ac38307da 0x117433a42b78802 0x1a2c1fa835a8707) (w 0x89418b8439087a 0x19c416743878146 0x15fc345843d07ea 0x15fe18b80a3044a))))) (q (q (q (q (w 0x38a024c04b0091 0x16ba071c43d02ca 0x7c420a416588c2 0xe743834675880a) (w 0x1b56140843c8d17 0x70a3a2c11106e1 0x19d23a3c01f0596 0x96c1b44749873a)) (q (w 0x105c20583fe8e97 0xeac111843c8e9b 0x1d4601381128e9f 0x146028811d028d) (w 0x17323a9c3210aad 0xc0c19b83238646 0xc9619285528b9b 0x188e20386230711))) (q (q (w 0x1c423aac45d0b5d 0xa9413c47118336 0xfe416742a58556 0x5f414d83e68eaf) (w 0x12e4175851487cf 0xba417884ac8eb3 0x12da3acc7590eb7 0x122c08a475d85e2)) (q (w 0x122c089475f88fe 0xdbe03b836f08fe 0xe023b0c55903c5 0x1d8e1a5811f071e) (w 0x1d9628780ed09ad 0x3ce079847f090d 0x19d420a84010a15 0x1d562008754890f)))) (q (q (q (w 0x1d9e20084030a71 0x50a13fc27f0da9 0xad236ac1490032 0x4407942b58bfe) (w 0x8a2079c1ab035a 0x17ea3b4c14d02a2 0x7ac322476b83d2 0x8dc22d409d813a)) (q (w 0x1c36206870c8edb 0x1dbe0cb80b5039d 0x12c3b8c0ed0275 0x1dd620687628ee7) (w 0xe0201ac03504c9 0x18ac1c447778716 0x77c01c81e08ef3 0x78620384528073))) (q (q (w 0x18c23bdc25506c5 0x11d2318c19b03d6 0x77a336c0b50cda 0x2a40f3477d8336) (w 0x2e42ab477f845a 0x1ce11680728f03 0x6ba099c1810265 0xfa42a8478381d6)) (q (w 0x1e1e087836a8f0b 0x11e23c4c2d105e9 0x1160c380450086 0x17420c3c6ef039d) (w 0xb5424c41cf8606 0x51216ac3210172 0x2cc0644479821a 0x45e08b81368ddf)))))) (q (q (q (q (q (w 0x14e23c5c3cf0a75 0x1e360f1840d0816 0xf423c7c32704f1 0x49c1c247918302) (w 0x45e24481168f27 0xe2c1dc834b0e3d 0x1e5620581e68e3f 0x1e5e230845f0a41)) (q (w 0x15cc10987830cad 0x740ae47838746 0xd2c1dc877682bb 0x2f40054777880e) (w 0x1e6e1f9835c8f33 0x5923cec7770a75 0x6623cfc407078e 0x1e7429840b7816e))) (q (q (w 0x1dda0ccc52b0a82 0x109c29f479d821e 0x3ec1d3835e8f43 0xe3c37947a38732) (w 0x7923d2c0ff0de7 0x8dc35f45938b26 0x11842e585688d7f 0x6240c681528ad3)) (q (w 0x1ea618082788f4f 0xcc23b5c0ff0ed5 0x1eae3348617052e 0x185a3d6c15b0879) (w 0x16cc21c47af878e 0x1ece0be81408f63 0x105c29087970d85 0x1ed60d1870c8f2f)))) (q (q (q (w 0xe4c1dc818d07bd 0x1ee60cd870c8f6f 0x1034391862d0ec5 0xe641d1879a8ec7) (w 0xd4c295479b8d86 0xe123ddc0eb01fe 0x8da39dc3950e76 0x102c0ef814102ae)) (q (w 0x1efe01a81488f7b 0x18b41498153031a 0xe542ac857702ee 0x78c0d083fb03ba) (w 0xe5436347c1880a 0x1f0e07d86128d8f 0x3223e2c3bd0701 0x11ac36147c7816a))) (q (q (w 0x1f2e13a83328f93 0x1f361af82810769 0xfc40e4821d0cb5 0x11742c647cf838a) (w 0x6742b847d18802 0x86c2b8c1c30392 0x1f56019873a8fa7 0x1f5e193832b04f1)) (q (w 0x1cea39ac4010e69 0x111c2ac47d9823e 0x1f6e08f870d03ba 0x1f6a3eec62b0015) (w 0x10143ec47df872a 0x1f8605d81e28fb3 0x9e239dc4030e75 0xc442b447e3875a))))) (q (q (q (q (w 0x1a6c2e586968623 0x1a5e2e584388ad3 0x1f960a983c904f1 0x105c22982970cd1) (w 0x1ce639c86ac88a7 0x4223f3c3ab046d 0xbdc13c47e982b6 0x1fae08f814885ef)) (q (w 0x10ea3f6c3c70701 0xeac3db47ef8766 0x54c2ff87ec8f6f 0xeac0a947ed880e) (w 0x1d8620687608fe3 0x9023f9c16707bd 0x172c11387f58782 0x1fce0b987f28fef))) (q (q (w 0x8dc1df82f708a9 0x10e41d583a90482 0x102c22f84170ada 0xf561ea82408ff3) (w 0xf523fdc0050211 0xe2c36843d58756 0x1ff61e382408da3 0x1d4036816b0321)) (q (w 0xeb418c843480eb 0x10d413e85d682d7 0xebc3d686128633 0x1ffe0ad83628f5b) (w 0x272400c3c70c5d 0x7a43dc409d8336 0x1460f780508f73 0x1a0a344c4610d11)))) (q (q (q (w 0x102c3b64683881a 0x1f7e0f887de8edb 0xf523fbc45f0fed 0xe4c2b443d587b6) (w 0x25e112809687b7 0x1c3a1c3c3870afd 0x1ca425345698806 0x11440fc822d063a)) (q (w 0x117420b86c90e62 0x8dc1d786a283f3 0x192401c86990ca2 0x66c20281ed08ba) (w 0xe8c37686348073 0x10f420d87f08aff 0x79a324c5cb0872 0x16ca376c3eb07ee))) (q (q (w 0x15ae2b7856b0ffa 0x164a314c21d0c51 0x7ac0cd809d0c16 0xe41c6820c8b27) (w 0xf14179403988ba 0xf92179c34b071a 0x8ea387c72b02d2 0x16cc2b847298406)) (q (w 0x200e1f587c48fe3 0x861a580210da1 0x117c39887b7046d 0x72c32e85948da3) (w 0x16cc33781528b2b 0x1c6c01a82b48cbb 0x10e2337c151077a 0x12c26f47b787e6))))))) (q (q (q (q (q (q (w 0x134a403c0cd100b 0x1cb427048098096 0x1a5618486949017 0xf92406c67b096d) (w 0xf742b0480f877a 0x84c30843dd882e 0xc7416983dc8c23 0x105c3988451046e)) (q (w 0x84c33084a485a7 0x12dc0c0824b0cb2 0x198624984b08cb3 0x12d2408c12302a5) (w 0x117c29348138dde 0x9441b1481588d6 0x16fc25b4817875a 0x206e1bd84bc9033))) (q (q (w 0x1f0240ec3950ce9 0x1f0608f81f10fbe 0xe543ec803b0aed 0x207e0b481528fb3) (w 0x1cf608f840d0e79 0x654064877f048d 0x17b23bfc215035a 0x203a410c34b0202)) (q (w 0x11ac324818f055a 0xc441ee87fc855b 0x79a407c30d08c2 0x1dba411c2370342) (w 0xc5c34b4825845e 0xa2c15282b28d2f 0xa3c1c442a584f6 0x9ec15285ff04f2)))) (q (q (q (w 0xb3c0718349044e 0x87c1f983f50832 0xc341a480e30632 0xe041498278854b) (w 0xb3c2ff8251070a 0xfac1fa841b0832 0x1f2a159c38f0696 0xe2218cc5d704e6)) (q (w 0x106419982970522 0x17fc18c83eb07e6 0xcf40718227043e 0xace18682b281c7) (w 0x9e40a282bf06b5 0x1cf4149816d0066 0x103439187750ec6 0x9e218cc38f0696))) (q (q (w 0x17c4271433384a2 0xfae2d184ca8693 0x45a39ec3350f11 0x1664269411788ee) (w 0xe543e086748ec7 0x95c002861c8eeb 0xe8c05087570516 0x46c0c487c50752)) (q (w 0xe44201871907b6 0x11a418b8649077a 0x203c07140a183fa 0xc5c20682d1054a) (w 0x1bf2152c38f01c7 0xcf42518669025e 0x1034152812f81ce 0x10d44078318854b))))) (q (q (q (q (w 0xd2c3e182b302d6 0x38a0b5c11f062e 0x11c152816b025e 0x139a071c40d05a2) (w 0x32c02580e3101e 0x1502071c2d105ea 0x132407182f508c2 0x23c1bd808905a2)) (q (w 0x17f40f040e39026 0xc442308213078e 0x142c27e84170dfa 0x23c1bd80e30986) (w 0x1d7a071c0b31026 0x744065804b0086 0x65c05a808d0122 0x5ae116855e825f))) (q (q (w 0x38c4098367025d 0xf743fe869681c7 0x1aea097c417062e 0xea43c741e1832e) (w 0x101c38584510d12 0x134426382a5882e 0xe4c15642b3902a 0x12c02384e70946)) (q (w 0x38c15983170bde 0xa941bd8813011e 0x11e1bd80e3102a 0x149c09781e109f9) (w 0x204c04782b3008e 0x1cf41bd80e3102a 0x38e1e28332808f 0x15a20f0c3030d81)))) (q (q (q (w 0xdec2a040a18142 0x4bc2f884be854b 0x4be22e881d011e 0x1cc2156c32107d5) (w 0x131c26182ad02d6 0xab641284fc82d7 0xace13982750661 0x117409583c70d2d)) (q (w 0x2842eb4311882e 0x196c15682b30622 0x5ac18b8439043e 0xa9420b845d025e) (w 0x23c04482d105da 0x11e02384031026 0x6aa097c4b509e2 0xacc32d416b87d2))) (q (q (w 0xab6177851e854b 0x6160c081850939 0xc460f780bb0f69 0x64a18cc37b0a4d) (w 0xbbc09741938b76 0x8542668438867b 0x168429643db8426 0x42c0e343eb8e0a)) (q (w 0x10d604787c68217 0xefc2d7828d07c5 0x1cac1d581570d2a 0x1fe42058417046e) (w 0xe8c1c58020893b 0x128c15383e28043 0x13363c08506854f 0x6ac0d6801106dd)))))) (q (q (q (q (q (w 0x154416c83e90172 0x1d3216cc25b06e2 0xf741a68229040a 0xdbe18482bf0e0a) (w 0x1eac184878507d5 0x102c3fb8769093a 0xcd416884e3099a 0xc8420b83db0352)) (q (w 0x35410843db8a6a 0xfae16a850681ab 0xb3a24ec2bf07fd 0x1c04c84cd8d7a) (w 0xffc10281a70452 0xc2415f83dd0ac2 0x15a415b834d04f2 0x1ac4200841703fa))) (q (q (w 0x1cc41b787aa8133 0xdbc34a872a86df 0xb4404c87f70ed2 0x105c20082f1066a) (w 0x8a410283fe8133 0xafc38283dd069a 0x105c39887ab0612 0x157e3b4872906df)) (q (w 0x69c16780070d79 0x36c035407b80f6 0xad4050803501ba 0xafc03d83ff069a) (w 0xf9419881750562 0xf040c4865b0c2e 0x89c10f87050ac2 0x1cd42af83170c92)))) (q (q (q (w 0xb4404c839d0e92 0x100435882f1066a 0xc2413c407b882e 0x105c03d84390133) (w 0x55c1f1407b8d62 0x17c426a40a18756 0xe7416a84ab01b7 0x1fdc11d816907ca)) (q (w 0xbc410180a10452 0x1d54146840108a6 0xdba03dc07b077e 0xc241e084390d2e) (w 0x37620b87ab0c2e 0xd72050c28d0141 0x5d61d185670592 0x1b0c3cd84190665))) (q (q (w 0xccc20c86c2843f 0x4ac36b83bb0592 0xfa432142298746 0xac608881d1051b) (w 0x4a416580050215 0x42e0b785b30cba 0x1a4435e81bb0ead 0x99418480050ac2)) (q (w 0x42c390829104f2 0x1cfc398822907f6 0x12cc34f86c90722 0xb440e580b90aae) (w 0xbc4190868d0d62 0x12ac01c86988217 0xbc425e82f10216 0xe419085e68073))))) (q (q (q (q (w 0x6d40fc84dc8217 0xb241b241f9816a 0xe8c1cb86350372 0xcc615b84170e0a) (w 0x42e01c810b03f1 0xcc4085869901b5 0x199c21b410b8072 0x1e0a0fcc1c907ee)) (q (w 0xb3a198c2cf0112 0x3721b2c3630b6a 0x13f21b7c40b046e 0xb441ee836f0b82) (w 0x16ba1d5c4ed01da 0xefc20582410142 0xf8e19384508143 0x101c22b83a10e1d))) (q (q (w 0xc34344832b077e 0x2e4393455f8546 0x1cc4228831d045a 0x13f420b87450a3a) (w 0x16cc1e082418482 0xefc12045618d1a 0xc2413c84d90d1a 0x13642b086b10d22)) (q (w 0x1c04d84cc8483 0x9e415f830101a6 0x105c358870b0abe 0x7fc25e862901a7) (w 0x72c186838705de 0x13363fa865c8603 0x1d3c17784bd0956 0x34c2734561861a)))) (q (q (q (w 0x1f3a069c30d070e 0xafc19382cf0ce2 0x105c186855f04f2 0x1854193c70b0d62) (w 0x34a1c3c0c703fe 0x2d40ff8629036a 0xc9a069c0c70396 0x1d3c266432783fe)) (q (w 0x2cc1c344cd861a 0x2243774387899a 0xe1e1c385f8899b 0x1f0c3d386fb02a5) (w 0xe641d183f30836 0xd400284788abf 0x157c10f447984ca 0x44412d85ce843f))) (q (q (w 0x49413083888223 0xe3c3f641258792 0x10e410983aa8abf 0x1d2426c86dd082e) (w 0xf1c15987548757 0x14743b884ed0cba 0x12bc02580b50562 0xf7428d82d105e2)) (q (w 0xac629084d90302 0x1b74257877309d9 0x60415884fd05e2 0xac6290851b09b2) (w 0x13f42b3c0b50195 0x12c2cb84ed0d32 0xd340c345a189b2 0x13b40fb86c70586))))))))) (q (q (q (q (q (q (q (q (w 0x168420b80b5086a 0x131c2008453045a 0x4ea0c3c695062e 0x1262024c64b0092) (w 0x197205cc0b9051a 0x904276428d8e9e 0x10d624984dc8483 0x124c26c82d309a9)) (q (w 0x10d63a58495086a 0x146c29482d309fd 0xb4e3a58495086a 0x13bc1f283c10cb9) (w 0x8b40be87310742 0x10e410982470496 0xcdc14d830307ba 0x105c20883210d9e))) (q (q (w 0x90616982410e96 0x1502169c74b0a39 0x90628f82410b7a 0x1bb21b7c36f09d1) (w 0x8b426a80a9021e 0x11142a9855706e2 0xb4426d860509ba 0x1544098816a8743)) (q (w 0x96c136832306e2 0xe842de82d10a72 0x6a40108331049a 0x1c141a783cd084a) (w 0x15cc10986c307ea 0x195c0df82ce8043 0x5f40bf82a68263 0x4c419983c30496)))) (q (q (q (w 0x109426d84f9051a 0x1c141d1834f079a 0x84c361841907ea 0x78401085bd0ae6) (w 0x84c2a740218482 0x1a5405084fd0263 0xe8c1e687970ada 0x8418c80210482)) (q (w 0x28630285a28043 0x1c720b5c1570321 0x8429d417f824e 0xcd423d851f0e5a) (w 0x137c3c8853b0882 0x6fe22085408043 0x82120c7910a75 0x90426f40218642))) (q (q (w 0x60e0c183d2854f 0x1e22191c37b09cd 0x1402198c3350822 0xdc639880dd0816) (w 0x91c11682d9037e 0x4b419a82d1042a 0xc1a16cc1a90042 0xdc2183c48908fa)) (q (w 0xcd4168841706da 0x15c38d864886db 0x128c29c84d103de 0x1d2c010836d0a16) (w 0xa7c0d482d505b2 0xb6619b83030672 0x1d2c29c83930fd5 0x128c0f7818f00ae))))) (q (q (q (q (w 0x8416c845f0a16 0x63e19c829f05aa 0x10e41b786510a05 0x160c168841707ba) (w 0xc0c19a812d037e 0x84c2fe8588837f 0x15d438885950fe2 0x6fc22f850b09f2)) (q (w 0x63c09685830d82 0x8622082d50042 0x63e2a087310a61 0x8601085a30a75) (w 0x92a0dfc74b0a61 0xc0c109833b07ce 0x105c382845f0c6a 0xc84010429f8746))) (q (q (w 0x1afc2d940218662 0x102c0cd81e90446 0xaee15d800285b3 0xabc13e827b06b9) (w 0x6742ad83fe84f7 0x105c20387ed043a 0x23e047877e84fb 0x14aa157c7450965)) (q (w 0x1ffc1b243318926 0xdb63c884b686cb 0xbbc25e86650add 0x147a1b7c181061a) (w 0x4c13640218042 0xc3410f87c88027 0x4c42b7421f88d6 0x6fa1b8c30d097a)))) (q (q (q (w 0xe86010833d867a 0x12f21e0c2ef0041 0x84235841101a6 0x7fc00f821300e2) (w 0xc3420881cb064e 0xe84010846b0782 0x10441c3856081a7 0xdec193c02108d6)) (q (w 0xc02069c3a101a6 0x842358411070e 0x7fc00f821300e2 0xf0418684110396) (w 0xc061d0802108d6 0x10641d4812504f1 0x184421c843d0f6e 0x1034235800b051a))) (q (q (w 0x29418083270a06 0xc340df80d30136 0xdc2069c0210742 0x8425384b70b36) (w 0x4ca092c3c101a6 0x7242a384e701d6 0xc342a782130ade 0x7fc09286eb051b)) (q (w 0x841e083a10396 0xdba092c41101a6 0xf0425384b70b56 0x15aa180c0d30042) (w 0xc9e26a84e708c2 0x49419385f10601 0x6fc010830d0742 0xdbc25b412586f6)))))) (q (q (q (q (q (w 0xdbe3778301894e 0x201c1c3c5ad094d 0x34c092808906de 0x12aa069c0210782) (w 0x12f41b8856f05b2 0xe8401082ef061a 0x1502092c37b01a6 0x8418681310ade)) (q (w 0x10343be41318dd6 0x11843d742d983d2 0x16cc16c850b080e 0x17f4111821d0bfe) (w 0x1c4428543a98426 0x4c41bd83a90ade 0xe84010830d037e 0x47c16c40d381a6))) (q (q (w 0x49426680d28263 0xff41ad843a81a7 0x17c4257412587ee 0x19f409281c285b3) (w 0x1c6038828c824b 0xe2c1d187f31005 0x129a146c34b0f92 0x10440e581ff00e2)) (q (w 0x1c6010833d05de 0xdc425b81810de9 0x1c6120807086b7 0x1c41b8c46b0519) (w 0x34c0df82130b66 0x494010833d061a 0xc3420881cb03fe 0x34c010833d05de)))) (q (q (q (w 0x4961bd832680e3 0x49425b85ab0601 0xa3419e82ef03ff 0x6fc0698021061a) (w 0x6fc18681250be2 0x8419e85b300e2 0xc06083877a851b 0x6fc18681ff0679)) (q (w 0xa3423581250be2 0x8419e82ef061a 0x6fa0ffc071037e 0xdb2092c30d024a) (w 0x34c092830d0e02 0x7fc09285f1067a 0x8419e82ef00e2 0x7fe3e384a680e3))) (q (q (w 0x7fc3e3837106b5 0xbbc18682130b66 0x1c404481bf01a6 0x12da0ffc021067a) (w 0x8c426f87c70b32 0xc340ff870106de 0x1c404480d305de 0x191c3bc41ff8042)) (q (w 0x12ac005840d0246 0x6ec2d981250bd2 0x6fc069834b036e 0xcf4052809b0112) (w 0x2241c3836e824b 0x1c40ff81250e02 0x84069830d05de 0x1c60388089100e))))) (q (q (q (q (w 0x1564092c16d0289 0xce2ff81530066 0x140c0dbc6eb0a81 0x674019800a83ff) (w 0x7fa019c3f1033e 0x87c1af827d0e26 0xe8407f87a50042 0xd2c038838f0f86)) (q (w 0xffa146c1bf01a6 0xd7c21781ff081a 0xe3c3e180ff0066 0x1f1c25a40338696) (w 0xcc3b585030112 0x87c13e828d058e 0xd7c3d287c31042 0xbbc1c7834b01fe))) (q (q (w 0x34c01080710742 0x1d1429a4021837e 0x1c6010803389c6 0x34e302844109cd) (w 0x1fe20dfc2d109b2 0x138a0ffc02107b6 0x8427a852d0926 0x444269421f85e2)) (q (w 0x12e213ec4ef0952 0x16f4285428d8be2 0xcf62f984a8864f 0x78603d81e10d21) (w 0x147426c8111095d 0x162c1cf81e106b7 0x87c03881cb03fa 0x129c30285e680e3)))) (q (q (q (w 0x12ca1b7c2d109ba 0xdbc3a285390dee 0x87c038835b86b6 0xcc22e835a80e3) (w 0x9f410f802100e2 0x1f9c3514033843e 0x1004168807b01ba 0x8427184d51016)) (q (w 0x840ff850680e3 0x105c32c407b83c2 0x87c03d80710be2 0xac42eb40718066) (w 0x165c26383170756 0x148c27e84af0096 0x105c038851b09b2 0xce019821f0042))) (q (q (w 0x1982038c2d101a5 0x16f429c407b8be2 0x1c603d807081a7 0x136203dc5bd0979) (w 0x87c019807105b2 0x12e422e807a8067 0xb4423482f480e3 0x138c2f1854280f7)) (q (w 0x6fc2f1853a81bb 0x1c403d80dd08ba 0xcc10f802104b6 0x87c19e82d30a62) (w 0x1c6249852c8067 0x1ee01082ed09c5 0x1ec176802100e1 0xbb427a40718066))))))) (q (q (q (q (q (q (w 0xce010803300e2 0x139a038c0210a79 0x159c259407b8216 0x376010853505e2) (w 0x374280869901a5 0xbc4259804b0a3a 0xcc26e80210a6a 0x10fc08540338e96)) (q (w 0xcc17784b881a7 0x8427185f10042 0x138c177828c81bb 0xcc17680dc8217) (w 0x37605a85028067 0x13f40dfc04b0acd 0x16f40f0c4d9095e 0xe44178812f041a))) (q (q (w 0x7fe03884690066 0xe44097820d03c1 0x6fc28541e188d2 0x784069803900f6) (w 0xbc4097820d03fe 0xcc03884690722 0x1ee33d85468073 0x34e0df867b0a09)) (q (w 0x34e069869900f5 0x4bc069872d096d 0x10e410e82a481a7 0x105c0e781e18bae) (w 0x34c27084e70d32 0x34e097840305a2 0x1c20e7c41703c1 0x34e019803901a6)))) (q (q (q (w 0x1a640e7818709f9 0x4bc06984af0a4e 0xcc038840305a2 0x34e03882f10072) (w 0x37602580dd0195 0x1d1c18982cb03f1 0x169425b401f803e 0x16f406940dd81ba)) (q (w 0x7b4332801e81a7 0x12bc025856709fa 0x13642908181025e 0xcc03880d305e2) (w 0x16ac290401f8072 0x117401c84d90a4e 0x16da069c071003e 0x194c0ef81230af6))) (q (q (w 0x4bc20181ed0336 0x1ee06e807a830f 0x1ec273823109a9 0xce019822d030e) (w 0x1ee12481810a75 0xb4403d80a109c1 0x34c178845d0066 0xce038801f0072)) (q (w 0xd2425c403985da 0x8401c810a80e3 0x1e7409b40338066 0x12d4075804b005a) (w 0xbac05184df0cfa 0x86427884c90262 0x14fc33c85eb0426 0x14c42a08511031e))))) (q (q (q (q (w 0x180427840398822 0xa7c0ea853f0bd6 0x84c11b838b0eee 0xd4203dc22d048e) (w 0x75436d40a18cc6 0x1324050852b0332 0x109c10c84f10606 0x14fc33c82370bd6)) (q (w 0xee4233816508ae 0xca4298840f079a 0x7a40a140a18a82 0x8dc33540d38f76) (w 0x17ac29f84610f86 0xd2c1c780d309e2 0x902069c11f0652 0x10c23f40dd8142))) (q (q (w 0x42e06480cb011a 0x47c07e81e90281 0x9041e884df02fa 0x32c05080410a76) (w 0x1ef40e440a18a62 0x66c08f80fd03d2 0x59617584b4826f 0x90401c807b005a)) (q (w 0x1ee426f80dd0a3e 0x61e28885410a62 0x90401c807b0661 0x150429880dd0a3e) (w 0x1e2a01cc5030a22 0x121a03dc53b053a 0x3761ca81f10fbe 0x63e06080c30d01)))) (q (q (q (w 0x61a0e7c2e90a21 0x61a0c7c511031e 0x12d402580cb0152 0x5fc31341d583d6) (w 0x182c322823703ca 0x63c38984df03aa 0x66c28885410a62 0x2c052864482ff)) (q (w 0x63e0cd80c10186 0x147a0bfc17f0a55 0xf4414e817d01a6 0x137c08f8199079e) (w 0x14ac0bf84f10072 0x150429881cf0a7a 0x1ea069c5030a22 0x147c2f5853f0da2))) (q (q (w 0x150401c84df05ce 0x73c29e85030a22 0x4dc26f40398a62 0x22428f8041005a) (w 0x2c06480a10196 0x2fc06080c3096a 0xe427881870152 0x73c29e80d3069e)) (q (w 0x14c42a085110a06 0x28616d83ee8073 0x42c245804b0ea1 0x40c3d940bf8196) (w 0x8b411b84df0492 0x66c0c781df005a 0xdac08780bf09e2 0x30c005800d081e)))))) (q (q (q (q (q (w 0x2a406580410182 0xe4173851f0a06 0x14fa006c5110a82 0x13242fd86a10446) (w 0x34e0f286db020a 0x10da081c5eb0a7d 0x132422483af0b96 0x23c17282370472)) (q (w 0x96408780a103ba 0x40c20b836906d6 0x150420780d309e2 0x2fc0558476811f) (w 0xdac01781130912 0xd4c07880ed06d2 0x66c3c381e28143 0x23c29580a109e2))) (q (q (w 0x147c281840f001a 0x36288803905ce 0xd5c0af83d50765 0x194430686a30706) (w 0x17ac278408f841a 0xd4412686870143 0x32c05487028157 0x137c082804b046e)) (q (w 0x66c0f480a3038e 0xdac087810309e2 0x84c26480ab0a56 0x1e842148303060a) (w 0x14442a0800d0a7e 0xa9a055c0390a06 0x44a05fc1e90d22 0x80410a812d060e)))) (q (q (q (w 0x140c18180bf09e2 0x14aa05fc213084a 0x99c22f83510c6a 0x2fc2e8833b0a76) (w 0xda412e836b082e 0x150417480ab0426 0xe425a800d0a22 0x2fe1a8852a801b)) (q (w 0xce418182670d86 0x117c342831d066e 0x34123822d00f6 0x1504055841706d2) (w 0x3625a80390a22 0x144400682e70a3d 0x1952006c51105d6 0x8cc22140398776))) (q (q (w 0x1c52006c00d0157 0x11a411440d38466 0x42e17484fa81e3 0xeec170862b04c9) (w 0x44e1c0838503c6 0x4de06586a904dd 0x57e36a80590291 0x5fe1a588110711)) (q (w 0x3e065800f0191 0x11c20c3c49709ed 0x63e21e843b082e 0xf638f803d0eed) (w 0xd820c1c2a10305 0x5dc3b04199871a 0x73e0a68123091e 0x1bfa062c0790189))))) (q (q (q (q (w 0x2a0eac1f1072a 0x47c0a3805100aa 0xf82028c31103de 0x15542754055876e) (w 0x1c742e682370c16 0x1d8c27941e18826 0x82c21182390d6e 0x10541b983910c32)) (q (w 0x2074040840303ae 0x167c40480ca83af 0x75c0f2c1df03da 0x100c054801f0636) (w 0xb3c00d808104ee 0x1c149812b04ae 0x1e401d826504e6 0x7e40e81cb0106))) (q (q (w 0x13ac0ebc02d09ad 0x8b40f241ef895a 0x78440e81ef003e 0xbb420180a904b2) (w 0x95c167801b0102 0x9cc00382930256 0x20c03c803b04ca 0x18d200dc2f10396)) (q (w 0x1cda00fc41708be 0x5cc1e54081853a 0x9e2041c38506fe 0xd2c12f83ff05fe) (w 0xd841c586f883c3 0x95408383010cfa 0xd8a0f2c34b0e26 0x83a0d8c1b90362)))) (q (q (q (w 0x12720f7c7250582 0x121407a41f9883a 0xac00880af08e6 0x4e409d80cd0196) (w 0x11da008c1810096 0x1dbc00140af811a 0x4442854003816e 0x3d61d2835c816f)) (q (w 0xac0654139872e 0x12c09b402b8086 0x6661a5819883ff 0x19a10ac4670919) (w 0x18b43b0406782f2 0x29a0bcc2e1039e 0x18f436640a7800a 0xa6403341cf8802))) (q (q (w 0x1c7c01e826480cf 0x74424481148433 0xcbc204867e822b 0x117c358421f877e) (w 0x68c06081e28453 0x2405341a3881e 0x8c612a868e814f 0x115439581770b5d)) (q (w 0x95622f8241882e 0x97616e82df08b5 0x1f0a133c1770795 0x12ea13ec34b071e) (w 0x2ba146c4e503f6 0x55c40f40af8122 0x5c301429f8406 0x3f408f81e9072a)))))))) (q (q (q (q (q (q (q (w 0x129c0c184b6802f 0xa8617784b48307 0x19bc139828b00a9 0xfec35b81890d36) (w 0x7dc1ce82e90d9a 0x76404340558806 0x79a043c19b0386 0x48c31782a582ee)) (q (w 0x30413242a7881a 0xe040f382930563 0xffc1058009099e 0x10341a5819b0582) (w 0xb6404d808685b3 0xb041ff820f040e 0x21e0cd834b081a 0x58c16cc09b038d))) (q (q (w 0x48c0a9810506be 0xb6e043819b0696 0x11341af83a704cd 0x78c1ff8153037a) (w 0x1e403e82a703ce 0x133c14980870336 0x10341a582db0702 0xd7c0b181c680fb)) (q (w 0xac415341bd820a 0xa4c03e81bd02a6 0x21c16d84cf0702 0x66c1a5840d0012) (w 0xccc07a827880fb 0x79c10583ff057e 0x66c1be82650076 0xd2c34186c502a6)))) (q (q (q (w 0x2a043c3bb081a 0xac609380f5820e 0xac416dc5ed0015 0x21c1c282b1824e) (w 0x21e206834b00fa 0xb6e005810705b5 0x1f41a582b10701 0xb1c1b042b1881a)) (q (w 0x8dc1ff8105037a 0xa9c0f3862d089a 0xb6c09384cf0076 0x103403e819b0696) (w 0x21e15880870562 0x1f61a5807d05b5 0x6f620682630f25 0x1f61a5808700fa))) (q (q (w 0x32a043c1830935 0x1f843ee41838c1e 0xa9e0cd809d03d6 0xe3c1c680710a29) (w 0xa9c2f884b680e3 0xe3c270840d06f2 0xe2c289807d0716 0x18dc27342b180fa)) (q (w 0x8b411b82450302 0x16740bd42c7829a 0x79c01d8265052a 0xdd41c7819b058e) (w 0xac403e8379081a 0x584037417b8426 0x81c1258153030a 0x794005805b0c32))))) (q (q (q (q (w 0x99413982950516 0x77c0f381bb0076 0xac41c6819b0696 0x1034153816b0426) (w 0x5ec2d9838f06f2 0x12fa0b5c07d0716 0x9140c084e50d56 0x86c2d9816b045a)) (q (w 0x1f41c7821302f6 0x60426f416b8562 0xac403e838f02f7 0x3c02182ba848b) (w 0x2a406580c905ae 0x9242d3822d03ce 0x66c0d484a709ca 0x926153802104b2))) (q (q (w 0xd04158c06300e9 0xbd402482cf061e 0x3ac1ac81050c12 0x9cc14581c703ca) (w 0xb5c132857b0572 0xe340cd80a90076 0xa9c124802104b2 0xe2c1bc816b048a)) (q (w 0x126206807d071e 0x66c024858103cd 0x914206807d06f2 0x103415380708093) (w 0x1444024807d06f2 0xbec14282788093 0x35a038c2310602 0x5ae12882cf062a)))) (q (q (q (w 0x1c940f781e105fe 0xffc038800b0182 0x98c12f82bd0af6 0x66c1a5840d0092) (w 0xbfc15e816a8093 0xebc18b818e80e3 0x5fc21180d7044e 0x1c413c8297065e)) (q (w 0x7bc17282ff05ce 0xe341c580c10e4a 0xaf41ff804900fa 0x1c6206834b0336) (w 0x71c21682850df1 0x5ae11881070602 0x1c0c14b844b04cd 0x30c09382e50712))) (q (q (w 0x2940b5418f881a 0x2c04d807082d7 0xaf41ff818f02d6 0xe2c0cd834b081a) (w 0x71a038c04900fa 0xa920b5c1050446 0x10340a9817f0246 0x35a0c7c0490336)) (q (w 0x63c08281c70442 0x66c39281ef05fe 0xd2c20686190136 0x129c30d849a81af) (w 0x191c0bf41e18306 0x182c0f7c20702a6 0x26c024819b0af2 0x88e1a5840d0c32)))))) (q (q (q (q (q (w 0x12dc25e81810485 0xa6c1384227894e 0x93417a80e70de2 0x1abc23682fd059e) (w 0x26c160822b0846 0x205c13c40e7840e 0xc8c26b422b8832 0x89c11580e70463)) (q (w 0xe240a986230792 0x2ec0f0804903b2 0xe3c03880d70152 0x81c03e838b071a) (w 0x6e41a5840d0c32 0xd0c3d440e78446 0x94435c828f01d2 0x5840d8806f00d6))) (q (q (w 0x39c0a6822102ae 0x16c03f86190582 0x7641c48067000e 0x1241a5840d0446) (w 0x2a405d81e10012 0x1f41c5838f01ae 0xc3c19f82b080cf 0xb3c17a83410616)) (q (w 0x19c0e38359020a 0xe341c5819b03c2 0x16c05482c100e2 0x241c780d70176) (w 0x19e04d800700fa 0x18c03a8183010d 0xd04185830f067e 0xd6408282cf05ea)))) (q (q (q (w 0x66c0338213038e 0xb04038838d0716 0x35c05d805b0152 0x1c03e8009071e) (w 0x107c31140078136 0x108c13b83ca80b7 0x18c20e80e280c7 0xc0400581270712)) (q (w 0x71c11081630362 0x10340a6814f020a 0x1f41c5819b0696 0x8c2033c0070092) (w 0x84c11380cb0096 0x2a41678359038e 0x1c41c7818f0d5e 0x10341a5819b07fe))) (q (q (w 0xa82035c07d0716 0xc3c00a80758306 0x2a416782f50682 0x79c139829906b2) (w 0x6441e586b9038e 0x1ac0a882070416 0xe3c1c6838900b6 0x1c4024807d0716)) (q (w 0x10341a5819b07fe 0x81c07a81c680b7 0x16c1bb812702fe 0x1c024807d00ce) (w 0x10341a5819b07fe 0xc4c167405b83d6 0x54c1e4833304f2 0x106420d816b02fe))))) (q (q (q (q (w 0x66c1ff804900b6 0x70a02dc40d0696 0xffc02d860b03de 0x1240cd834b081a) (w 0x19e189843a80b7 0xf1c035c0ab0a81 0x124206817f02a6 0x21e0bd824a80ff)) (q (w 0x21c06bc5f50a25 0x21c40c84a6810f 0x21e07581c70426 0x16e4054826b05ad) (w 0x43c25e823703ce 0x60409d813506f6 0x103425684a7096e 0xb5c13583ce81c7))) (q (q (w 0x4cc26b85ef0166 0x66c04380e301ae 0x1c403e838b071e 0x6ca02dc05b0572) (w 0x2f402d4087820a 0xe241e582370f2a 0xe2c0cd840d024e 0x544139804900fa)) (q (w 0xd2c128808700fe 0x2c04e805a8167 0x94404380070166 0x6ec06a405b8696) (w 0xf2c20f823703be 0x49c0cd840d02a2 0x32405584bc8167 0x2cc311818f0152)))) (q (q (q (w 0x28c00581270712 0x16c04480a5013e 0x12403e838b081a 0x21c13a8273000e) (w 0x151a02dc34b04a2 0x4628c84e70022 0x6a400882330886 0x1c41c7838b069e)) (q (w 0x7e413c401180fa 0x206c2564087878a 0xe2404380710022 0x66c02d8049024e) (w 0x1902008c40d0696 0x440f58049817a 0x87403f40118336 0xc040f281c7075e))) (q (q (w 0x2c052809d020e 0x66c1a5805b0022 0x1e003807d071a 0x8fa008c0c30c81) (w 0x16e0cd860b0afa 0x9f440b87e900cd 0xd2c20681e7046e 0xeb420b8127000e)) (q (w 0x1f61a5881680e3 0x157a033c41700cd 0x1f403387e902b6 0x6841d680070696) (w 0xbd2033c27900e2 0x2f406185e10e16 0x49c1d680670076 0xaac03a406784f2))))))) (q (q (q (q (q (q (w 0xc2c1b1815d0512 0x2f406182f50666 0x1c8c13c80070152 0x1c6093834b0bc2) (w 0xaac02e8065007d 0x77202ec30b0512 0xaf4172844f0402 0xf1c2f0805d05ea)) (q (w 0x574093840d0712 0x1c8c003834b06c6 0x19624b81aa80bb 0x13cc26984c10b7d) (w 0x1d60ca806509ee 0x1d41ff844d03cd 0xe2413c82c3062a 0x134a03ac127081a))) (q (q (w 0x65403284f30b72 0x91c350818680cb 0x13642dc852080fb 0x16142dc84ca80ff) (w 0x79c116807f00fa 0x1a406f80650f1a 0x17c026803f01b2 0xbbc03a82890536)) (q (w 0x574084814f00ba 0xccc1b180eb0fd2 0x10fc00383670396 0xd2c206872304f2) (w 0x2c0338071024e 0x77c05e8200807f 0x54c11b81a103ce 0xe241e3803f0762)))) (q (q (q (w 0xd2c20687230bc2 0x2c13c8127000e 0x136199835c807f 0x200407d882302a5) (w 0x176206838f0de6 0x18406f83450511 0x3641d880a706ca 0xfbc0d08237059e)) (q (w 0x174100862b03ba 0xd2c20683330616 0x49c13c803b000e 0x176005803f05da) (w 0xccc0cc86e90dad 0x17417a877500bf 0xfc01d8263000e 0xa0c36b403f8016))) (q (q (w 0x9c2e2405d850e 0xbc00140278052 0x19b43e381d3001e 0xe3c4104003816a) (w 0xbe1c580388053 0x44a01cc45d011d 0x10741f14061881a 0x7a43e9406588ce)) (q (w 0xe02033c40d0d36 0x101c1f985db02ce 0x9e4130802e80d3 0xbe201834b0272) (w 0xfec0d087a302a5 0x1d6127826c80e3 0x1ab2030c11f00c1 0xee40e7407d84ca))))) (q (q (q (q (w 0x94013407f88c6 0x9e1798218804b 0x72c06e82e10e45 0x87c34a408f887e) (w 0x108410840a784aa 0xd2c1c586c48167 0x18fc16681c88187 0x35e30384f081ab)) (q (w 0x36631d80950015 0xe341a587cd0331 0xbb427e40dd8212 0x38e396850481bf) (w 0x13ec071873f064d 0x37e1a580df05d2 0x1a0c0f8807100c1 0x1502030c34b071a))) (q (q (w 0x13c41a5873f01a6 0x135a038c53f000e 0x6f428980e38cf6 0x3ca073c38d0696) (w 0xd3c2fb81ad011a 0x1b62079c5f5042e 0x139403885450bca 0x1d7433d84a681eb)) (q (w 0x1dd207dc07105e2 0xd2c07d81078fb2 0x1074179805e81f7 0xd2c201861900c6) (w 0x1c06e814f029a 0x65407980f480bf 0x18b401f8275010e 0x8c36c826101ce)))) (q (q (q (w 0x3740a6805f0016 0x100c08380fb018e 0xd2c366800709e2 0x8e1748071071a) (w 0x6142ee867b09c9 0x1c27881990202 0x186a01fc02304a6 0x151427084a1042e)) (q (w 0x13c40cc8101007e 0x8c0388253000e 0xfc01b806e807f 0x9941c281230c9e) (w 0x664080801905d2 0x9cc02e825304f6 0xcd41c6834b0806 0x16c4011800500e2))) (q (q (w 0x8c038838d0696 0x41c04781788033 0xd2c0f8811f0e46 0x144c0718023871a) (w 0xba40038019025e 0x6407880df05e2 0x4bc237401981be 0xbb429240378a1a)) (q (w 0x6042ee84f0807f 0xbb401f852109b2 0x17e06f8019000e 0xbc409782ed0a19) (w 0x6400382e900be 0xc64286400781be 0x1cfc176805f85d2 0xbe43a140638696)))))) (q (q (w 0xdec286406f8842 0x64031800680e3 0x1c0308022800f 0xb84083400781be) (w 0x77c00cc3fb0aee 0x7c420187db088e 0x8e1ca8675023e 0x100c0ef801903b9)) (w 0x661ca811f03e2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,391847256132911129),(3,136904701681718),(6,704566),(7,1677901829),(8,8523364137141049639047),(9,38484316323845),(10,515044718053547161499015979150),(11,9187518980838741319813),(12,1121523313560445097),(13,5050891984292289759015621016428596),(15,1148557009375502524),(16,16979533911),(17,9408961005306229743785),(18,47832446869511),(19,9408961006405741748438),(20,127008962322565),(21,2617450503),(22,8412530502476195242009),(23,75264524642111616764641415),(25,139103523110999),(26,117661570228361),(27,5213208214222508853697872986832992),(28,9408979025199143248053),(30,1148550411634647175),(31,138555176222816),(34,33851730910286570626088969),(35,76473081297118850762317849),(36,8523224525002509590663),(38,8707908163813708087502),(40,8560329682331811217561),(41,62870046267194771252543621),(42,343046002966324820440256761756661417484385),(45,9076626847213997441172),(46,1121523316177870989),(47,139654688669792),(50,1148550411634614491),(51,596756921707370948774153396372),(52,77078282337941882249027756),(53,254),(55,75264155698218545339392178),(56,123159664648288),(57,828762947890700311),(58,1459221259547115524),(61,1966177),(62,4990047236500344315688310736748678),(63,77078208564476386293039201),(64,68727060832285),(65,628947897750361596845895565510),(66,100067639189659),(67,77078097875004194689745074),(75,1139511872942481555),(76,139103053660364),(78,1031424932129742981),(80,1474685),(83,9408979023553701331159),(85,127),(86,34088551653395),(87,1769943792292634630),(89,8080529691580627828890),(91,76773504727881966606950425),(92,6912925751),(95,1867844),(97,1085494519158710445),(98,963853893275656326),(105,8523849781),(106,8560320677882342318244),(107,9408969982263881269300),(108,564556275180358766081812250756),(109,819747496997077017),(113,963862686818115670),(114,10133774361),(119,1918587497101152796676),(120,9335174030110903541857),(129,2064437),(133,136901412175926),(136,463918594066292761),(138,118478493705750165850341382),(139,252556090025577527100190015492),(146,72241877799447149084442760),(149,1121527164602982497),(151,1139537711398584407),(152,1040435979809628329),(153,62125158727705),(155,74357129229057795259834376),(159,450608),(175,574459795310133834047684739206),(178,1761304),(184,1121500773102297238),(186,76473745654669071571763384),(201,1144046259566682256),(204,1121523316177797284),(209,968375087236694163),(218,2751668246),(219,2080823),(223,47832447131673),(230,454892702174330888),(234,9187518980837935972488),(235,68916667739741308687400985),(255,74357129229057795259965465),(262,1153058409375260853),(263,1108009767241474203),(266,77077913376038260135559344),(268,9408924972111030304974),(269,103915996954781),(276,140204713058509),(283,140200551833772),(286,17047216310),(288,9445881522749001416924),(302,9408965508355027689662),(307,1144046262788145343),(318,1139537714687090857),(319,1153060606586691772),(326,9298280511169976664088),(335,12819341489),(336,1843224),(340,77380144857964065217847501),(342,1253472),(343,8486186868882201190424),(345,123160269340877),(346,71939646596761015184359593),(347,1148554810352246968),(361,126458870366295),(362,6510272567),(364,846776247694688403),(365,8560320698772861632646),(369,14966907031),(377,1148554809681158351),(379,122610379243724),(392,1040432130579177619),(396,139653009899607),(402,8523538487),(409,125908712800453),(426,55529901039657),(438,131951596216344),(445,1040471),(449,1148557009912176828),(494,1153061709319733421),(501,1116992771199869015),(552,9445881521099398504670),(556,1121499673590669445),(562,1148554809748234424),(570,391858252256043033),(572,38552236797052796731534861818641326246),(576,3691192328),(577,3350805),(679,491575),(684,1071984270166614182),(686,1677901841),(689,53332152991769),(690,1148557009912430812),(691,47832447000584),(692,1139547611097522360),(696,6936804533563708219540),(699,8560329705973257527465),(701,12147925126),(702,9408668240540568223894),(703,5192923331761462132468469508546741),(704,1564720),(707,8781695141206178586793),(709,1148557009912398008),(710,9445854497302006636713),(711,9335052421375286984858),(712,140204712927420),(713,9408870902524001067156),(721,7584096350),(724,69825498636343),(726,1080947481975791640),(729,139100905971886),(733,17047216301),(734,8523620439),(737,828762948898160788),(739,9335097462319832735908),(740,828761849185075262),(743,391851654179504153),(745,9445818464106941382829),(746,10133643272),(747,77380587633869427754893516),(748,633901471333153050184327495884),(751,62128917102600),(752,1121523316177813670),(756,2751668244),(757,1024053),(760,5838807065),(762,1080956277062557721),(765,846777897297813668),(767,1040433780048076967),(773,828761849185280148),(776,1548415),(777,9335097462319832473764),(779,9445881522749001547966),(780,1126035161940942995),(783,117657945956485),(784,76169374120719644240347284),(786,8560320698774472663204),(790,1144046262788087982),(792,100617461989529),(793,846777897163571353),(796,1080981565830127687),(800,8523224525002509566087),(806,925713),(808,77380661434328480975610037),(809,1121500773102297223),(815,8389058589),(818,1548336),(825,7584096304),(826,1153058409375260841),(827,69822679785497),(828,2064444),(829,7584096297),(837,9335174032860353331369),(839,120960709066900),(841,1108007568553853078),(842,16980353230),(843,1153060609606402205),(846,68725987065885),(847,9408961006405741690977),(848,8389402653),(850,14966202465),(851,6510329873),(857,1080981564823355433),(858,963856090553655382),(859,828761849185288349),(860,1144046262788169902),(864,6510313559),(867,1153058409308160169),(868,1148554810352263352),(869,1153058409979633848),(870,9187550532977523703905),(871,6510272592),(873,9445854497302611009720),(874,8560118009301034123397),(875,1121526065091354820),(879,1153058409308528824),(880,9224480049372071608498),(881,29139004497942),(882,9445881514501254799550),(883,9445881516150522241214),(885,1040439),(892,1135039063399170237),(898,1148557009375502556),(899,9335174032860353724600),(900,1148557009039925468),(902,8523224525002509721750),(904,846777347407683732),(907,1144046262788145329),(910,8523251547150365376678),(912,9408924972660920205478),(918,7584096343),(919,9335097462319832539309),(921,9408961009155191931064),(924,4990064567963310287404147288637574),(925,75264155684703894810968198),(927,1148554810352263394),(928,14026547294),(929,9224493560170953719986),(933,843863),(937,56631359102998),(938,1148557009912447198),(939,124809335308436),(940,8053768216),(941,16710811672),(942,136905304703000),(943,3763315956463528099844),(944,71939646596753318401589398),(946,8412679160296561352741),(947,136905774579814),(949,1031427681043259561),(950,9408965508355497320620),(955,1148550411634647206),(966,55617340012335922936791142),(968,925737),(972,824242854582960260),(975,9408979015306290380975),(978,1040457421158785193),(982,77380587552798587014054061),(984,9445872513898734067886),(988,1040432131384615062),(991,574468863360720706075104714918),(1000,9408979025202364457129),(1001,6789217066326523355284),(1002,5050929127934815293999836757803145),(1003,140202833862860),(1006,74356280539203979342659716),(1009,1139541013222342862),(1010,8818584118607547416748),(1015,626473226597592430477972045996),(1016,9334881263145949929620),(1021,810742502202318983),(1026,11274493961),(1030,1080947479962525720),(1038,1153058409308151977),(1042,47832447229977)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2738067,get4 s2738067 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2738067 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0xdc09786730a25 0x5543f7403788de 0xdc3f881c10596 0xa7c176817d08de) (w 0x99c139867503e2 0x18b42bb83fb07e6 0x1c011801902ee 0x15c201bc2e9072a)) (q (w 0x16ec0a9810d0406 0x524018800b00f2 0x47c01b86d50286 0x18b42bb83fb0e1a) (w 0x1c011801902ee 0x14a01bc1f1072a 0x5240058193003a 0xc4406780d1017a))) (q (q (w 0xfec386803700a2 0x18b435c82990aee 0x7c4011817704ce 0x8e00c8395023e) (w 0x52400e806d0325 0xc4406780d10fba 0x6200ec11f00a2 0x11ba01bc17d0b02)) (q (w 0x7c400a809705da 0x3a404b846e802b 0x16ec0868015068e 0x1b540a1815f0016) (w 0x7c4201801d006e 0x9cc00c8675023e 0xb8413282950516 0x16200ac03b072a)))) (q (q (q (w 0xe540ea81430316 0x12ba00cc11f03e2 0x1b04289401d8196 0x524020801d0bbe) (w 0xb3c181801902aa 0x7c400582570622 0x9cc12c8395023e 0x3e4028401984ca)) (q (w 0x1e400c401d8c3e 0x1db4232801d0016 0xfcc1fc80a9002a 0x1564171803b05c2) (w 0x8c2c383810ec2 0x1c20181f1023e 0x12aa00ac503072a 0x36c085401985e2))) (q (q (w 0x17d200cc019002a 0x144a00ec75d002a 0x19ec00ec01d05d2 0x1d6a011c01509be) (w 0xb4278403785a2 0x11641098428805b 0xee0cd804901b2 0x4cc07586650bf5)) (q (w 0x13640c0803b095e 0xec01985248077 0x28401dc2e90a1a 0x8c00e80150032) (w 0x1432024c2ed000e 0x146292812f05d2 0x6401d82f10092 0xbb40118007003a))))) (q (q (q (q (w 0x17ac0284015802a 0x540f981ed09e2 0x5600c82ed0046 0x2243ab873f0631) (w 0xd540d78303049a 0xfc10b80ed0856 0x143400a851b0066 0x66096800705d2)) (q (w 0x13640f886c900bd 0x6600a84fd0032 0x161c38880790fb9 0x4c40cd83d9053e) (w 0x304038401d8f72 0x740a480310016 0x100c08f80170f72 0x8340f686c90a4e))) (q (q (w 0xbc425740238722 0x13c401184d901ca 0x8e00a84fd0032 0x100c02d86410af5) (w 0x13c4011819b03da 0x6617684fd0032 0xef402a40238b7a 0x28c3e9803b829a)) (q (w 0x14640e85028093 0x12c0e6802b022d 0x12c066808d0122 0x135c28787650057) (w 0x13c4028800706ce 0x541c88503041a 0x12d2029c75b05d2 0x5428186cb03e6)))) (q (q (q (w 0x8e011805280ab 0x14bc015c0ed0055 0x144003836709ce 0x8c1c8820d09e2) (w 0x8e02a8503002a 0x8dc18e87410ba5 0x8c34f83b900fe 0x140c00a80190722)) (q (w 0x5c008800a8047 0x7c408f81a30336 0xac01640118a06 0xba428784ad09ae) (w 0x1e00c800706ce 0x26c00d80670c41 0x740a480310016 0x5c09887b90022))) (q (q (w 0xe4420184f10336 0x5401184690032 0x34c281811f03e2 0x4417880068023) (w 0x1c1748516800f 0x16f400a802308d2 0x8c23185410032 0x67c16c4007802a)) (q (w 0x561eb835e8023 0x153a00bc2d5000d 0x16342788019842e 0xe54201875d08c6) (w 0x3fc06a401b800e 0x8e39684ac803b 0xae17684af05d2 0xc7c34e80490949)))))) (q (q (q (q (q (w 0x118c38385410a7e 0x100c1a7802b096e 0xe5417484ad0d8e 0x1be2024c2ed095e) (w 0x9441af83d70866 0x4ac3d280ff003a 0xe5402484b10696 0x7617684af0d8e)) (q (w 0xac00d85a90a81 0x12bc00e812f0976 0x1c17484ad05da 0x76097875a8037) (w 0x741468019000d 0x4b40fb84f103f6 0xae17684ae803b 0x6e00e82f10035))) (q (q (w 0x7620d81a50e85 0x17fc0a981250701 0x1461e286e48093 0x1502015c2f10055) (w 0x8c0154053864a 0x1b3c14d85d88047 0x118c1dc869f0566 0x12b40158425066a)) (q (w 0x14c01184b70722 0x1561a784ad000e 0x1c1a5873f00a5 0x8c25b80550962) (w 0x18940cc4023895a 0x8e178802280a7 0x8a02ac09f09e1 0x1bc13c4023806e)))) (q (q (q (w 0x1ec40a98383033a 0xf1c0fe872f0b66 0xbcc20b845d0b16 0x12ec1a5838d0256) (w 0x1c0e582f10962 0xde011802b0036 0x12ec253857f1019 0xac1c6834b0046)) (q (w 0x1c0e586df03fa 0x106c3f240598036 0xac09580590832 0x72c36f81fd0e5e) (w 0x8c25d801b000e 0x9fa015c34b071a 0xeb42e386d70372 0x72c36f81fd0056))) (q (q (w 0x8c25d801b000e 0x16b2015c38d0696 0x12c425d802b08d2 0x1504011801b094e) (w 0x1d62015c2f1006e 0x104417884bb0066 0xac1a780230036 0xeec199802e8037)) (q (w 0xe341a580528047 0xbe37580068057 0x135a019c2ed0a3d 0x5c019403785d2) (w 0x67410780b280a7 0x8c10d8153057e 0x30c0958739077a 0x100c17481d70696))))) (q (q (q (q (w 0x13c400d80070396 0x8e02983910066 0xdc01982e90d65 0xea011c0530046) (w 0x13c40fb84030d16 0x1f4a01bc0330046 0x7dc01b803b8146 0x4aa01bc02309e2)) (q (w 0xcc1a580ff002a 0xe5420184f10b1a 0x11ba00ac023006e 0x25c0054037844a) (w 0x52401a846f04c6 0xf241e386d5070a 0x28c3e9811b02da 0x70c1e38036806b))) (q (q (w 0xd41fd80a30fa6 0x13c42c681f7066a 0x5401183950806 0x28c27840358066) (w 0x116c3528512806f 0xad4112846f04ba 0x1f4c30581c302a2 0x1b341f983fb006e)) (q (w 0x14c0198335006a 0x100c278858d03ee 0x5600a8023072a 0x1722011c1770075) (w 0x8c366803707f6 0xcc278839503ee 0x159a011c015045a 0xd617481d7100a)))) (q (q (q (w 0x8c01984f10256 0xca01dc0070036 0x1c00d8023006a 0x174070402389e2) (w 0x8243a180870586 0x100c051823b033a 0x5dc10d80070396 0x1134011834b09e2)) (q (w 0x5411e803b002a 0x6da00ac0070396 0x135c33d8513004e 0x6c003805303ae) (w 0x8e174803309e2 0x1442013c6b50a2d 0xcc17480358b7a 0xba4013403b8a82))) (q (q (w 0xe5401d87d1002e 0x5401984f10046 0xe0c17b8438802b 0x1b8a00bc41708ba) (w 0x11c00384c50162 0x6c06380150352 0x7f414884788047 0x5bc1c885690e42)) (q (w 0xacc30b85d702d2 0x1a5c12083dd078e 0x100c1768023062e 0x540d480070396) (w 0x105c22e801b018e 0x4a2011c02f0a82 0x9e2f0813d0ff6 0x10c414983c90dbe))))))) (q (q (q (q (q (q (w 0x1b5c0cc8279075e 0x72c16483090626 0xbb4286812b000e 0x31c00a81a9008e) (w 0x9a017c0230036 0x1c0e582930792 0x1f2013c0150352 0x161a580050052)) (q (w 0x5c1d68205010d 0x54c1e585650482 0xe341a587ad0806 0xafc20c86e08053) (w 0xec3f1804c8077 0x240148151034e 0x14084813d0e76 0x100c36f87ad004e))) (q (q (w 0x540d480070396 0x1efa002c38d0696 0xf2c38b808302e6 0x2c160801c8013) (w 0xf242f081530242 0x9f408080090526 0x104c22e867b09ae 0xe341a58403000a)) (q (w 0x143407885130256 0x6a4023802305da 0xbc00d80c7002a 0xbcc33b8540800b) (w 0x8c00d8015000e 0x6a402380e28013 0x7600d80c7002a 0x54410280170795)))) (q (q (q (w 0x17fc3ea8048802f 0x2142c7801d002e 0xb1400482790076 0x1401581990c26) (w 0x4ac0788513005e 0xd2c1c682ed0a1a 0x1c0e584030046 0x31c00a81a9008e)) (q (w 0x52002c2e90036 0x1428b80070032 0x2bc08a400585d2 0x65c06580c90086) (w 0x141b381bf016a 0x1600a80070036 0x1572003c1f709e1 0x5c427840098162))) (q (q (w 0x5e010853e802b 0x13c200cc0f709e1 0x714278401b8382 0x8e0f684f0803b) (w 0x13c2013c09509e1 0x7d42784029814a 0xbe07e84f08057 0x13c201dc1e909e1)) (q (w 0x66c278404383d6 0x1260ce84f0808f 0x13c2026c0ff09e1 0x17ec2784053820a) (w 0x17610684f080b3 0x13c202fc5b309e1 0x1adc27840618ca2 0x19e32984f080c7))))) (q (q (q (q (w 0x13c2036c5c309e1 0x274278406f8af6 0x1e63b584f080e3 0x13c203ec59309e1) (w 0x18cc27840398072 0x16e02d84f080ff 0x13c2041c2db09e1 0x4427840858c62)) (q (w 0x21e20486928023 0xf7a046c2f10a29 0xe2047c617053e 0x119c37340398046) (w 0x1e603c84de8123 0x5603380c50029 0x137a033c14b09bd 0x51c26f404d809a))) (q (q (w 0x23e22f808e812b 0x137a04bc39d09bd 0x6426f409b831a 0x2761cd84de8033) (w 0x137a04fc39909bd 0xe4c26f40a1871e 0x2960f884de8147 0x137a057c18909bd)) (q (w 0x13c26f405780ae 0xbe01784de809f 0x137a01dc03b09bd 0x46c26f40b18232) (w 0x2f609084de8167 0x137a060c11f09bd 0xac26f40c3823a 0x1e00384de8057)))) (q (q (q (w 0x137a062c14309bd 0x52426f40c78282 0x3460a284de819f 0xd82069c12d0251) (w 0x5bc06940d5809a 0x11c021807e81a7 0x366200873280ff 0x36e22182350019)) (q (w 0x1b2033c09b00cd 0x25c06c406d809a 0x77c14f80c48137 0x366199868e818b) (w 0x1a206ec38b0551 0x1a61dc82150ba6 0x9e05d802700b5 0x12040048045027d))) (q (q (w 0x11600c80668013 0x19e0ed829f018d 0x28c05780b3019d 0x2ce14086f8815f) (w 0x34a05dc3ad0e11 0x9e201ec777007a 0xee4233806501ba 0x9ac2ea808680cb)) (q (w 0x1ec28f408784b2 0x33e0e5800c818f 0x40c053c409014d 0x29c29f40d3818e) (w 0x376168800c814f 0x4dc07780870025 0xaf420480cb019a 0x8bc05680088027)))))) (q (q (q (q (q (w 0x31c004c3cd01ba 0x1ea056c2e702ca 0x120c24840a7814e 0x21c00080750126) (w 0x7fc0da801300ee 0xaf420486a10bd2 0xb44016834f0096 0x29c0698165015a)) (q (w 0x31a000c2e70a3e 0x59400480010652 0x1ec11481028013 0x4197832d04f2) (w 0xc0c06c802c8027 0x17a419b80130112 0xcbc18e82d102ca 0x147c0048001065a))) (q (q (w 0x14f2000c0010652 0x2841af400985d2 0x12e04e84148027 0x12b2009c34b0025) (w 0x1cb42884075811a 0x1ee004851f00ef 0x158a043c0090a21 0x14f400285330c72)) (q (w 0x1ec29080090a26 0x1d4190851e80f7 0x147c2d1807b0012 0xbb429e807b0eba) (w 0x29420a40098a7a 0x20940434075880a 0x9041df809880f7 0x24e11484010eaa)))) (q (q (q (w 0x25c03a807b0a05 0x21a03ac53d0012 0x1d4231854106f6 0x21c2f880090a7a) (w 0xefc2e982368013 0xfb40ba40758122 0x2425a407b8da6 0x32004c53d05e2)) (q (w 0x2c40ef4087836e 0x25e00085108123 0x5c0044087810e 0x1502004c5eb010e) (w 0x429340998002 0x26428840a58a1a 0x29e19a82f48133 0xa8c02880750079))) (q (q (w 0xf623382190716 0x114200bc0170a21 0x194151832b00d2 0xbac00b405188ce) (w 0x141c308807e802f 0x19600482f1064a 0xbc42a5807d07d5 0x234004806500aa)) (q (w 0x5e1758017055a 0x91c06480c300e5 0x1b4109808900de 0x12d202ac03b00f2) (w 0x8406d4065802e 0x1a629f80210132 0x1452039c2e90a7a 0x1d6034807306f6))))) (q (q (q (q (w 0x1f60398017014d 0x1f5c3cf874b0a69 0xc342c880bb00be 0x1d42a5807d0a46) (w 0x1a42a480730a2a 0x30c03740698012 0x11c03c806d018a 0x1d6003804d080a)) (q (w 0x25203ec009013a 0x173c137810f0082 0x151414e825b0083 0x14dc2d4854d056e) (w 0x1c026803f000a 0x1f42848009013a 0x5c25d80730a22 0x17c4288403f80d2))) (q (q (w 0xfc00b84bb00e6 0x1c234807a807f 0x147a03dc009013a 0x1cc03482ed006a) (w 0x23c14b8694806b 0xe5c00f87050126 0x7e22e84010746 0x5402f816f0189)) (q (w 0x1014023807900da 0x2404e8007009a 0x17405b8538802b 0x11a41cb807b003e) (w 0x10200fc009000a 0x2742c58547053a 0x7c088804d000e 0x142a00fc00904b6)))) (q (q (q (w 0x1c04e858b002a 0x5c00f85f10012 0x144401f8065006a 0x12a00ac06900e6) (w 0x13f40888017800e 0x149c200845d0072 0x19401a82ed002a 0x1a40398511007e)) (q (w 0x2400b40158012 0x14e43b3845d0be2 0xfc0328035002a 0x1cc03480050a22) (w 0xc940b28510802b 0x4c0598360802f 0x13400a84250142 0xb5404c401f8012))) (q (q (w 0x12ba01ac2ad002e 0x12f400084ad05aa 0x12ca01cc035002e 0x12b404f80510172) (w 0x2e4256403f8002 0x342020c4bd0002 0x20c24d80bd009e 0xed4008864d02b2)) (q (w 0x4c00f80d50502 0x104259834b0142 0x134212803f096e 0xe40048015097a) (w 0xaba008c035002e 0xe41b684ad007a 0xd425e80010022 0x8bc0014001802e)))))))) (q (q (q (q (q (w 0x21c00a865f0007 0xc04340018002 0x36000800c8007 0x1e62000c0010a05) (w 0x1504205857d004e 0x1c402180530b7a 0xbd40048047010a 0x3400082d10a3e)) (q (w 0x2402a40118542 0x4400680010be2 0x12dc04084a48023 0x4417884b48027) (w 0x2403a8010802f 0x5c2f880ce803f 0x440008397003e 0x7e03e8010802f))) (q (q (w 0xdc02d80a90ea5 0x101400284b30026 0xbc40118017001a 0x2400a80010022) (w 0x4006801f0be2 0x401980108003 0x36004801a8003 0xa2008c0090039)) (q (w 0x2402340138012 0x5e0048048802b 0x18200dc00900b1 0x2406b401d8012) (w 0x8e004802c803f 0x1ba013c00900c5 0x2402140298012 0x1e0048006805b)))) (q (q (q (w 0xba015c0090055 0x2401d402f8012 0x6600480188067 0x11201ac00900fd) (w 0x5c0a940098012 0x4c0178010802f 0x2400b80268027 0x21a004c0a3015e)) (q (w 0x7c30c40178e96 0x242005c0290016 0x102c01980150472 0x2e205800a803f) (w 0x8dc00c80670035 0x30c0f181df0062 0x5400980270016 0x2e00f840b0066))) (q (q (w 0x12d415682d5010d 0x141402b80088027 0xc8435385a3093e 0x130c177851f0056) (w 0x5c00985010956 0x14fc32f8009810e 0xab2009c0870042 0x2400984ab0d42)) (q (w 0x2604380210a7e 0x9a405f40038006 0x1d7c0e883e908ea 0x32c007808b004a) (w 0x5c05a80030192 0x140c0008009010e 0x2c29c40038a7a 0x2600080ab069a))))) (q (q (q (w 0x4403380310051 0x1ac11b8019001a 0x24060878d0e3a 0xc0198015002e) (w 0x18e41b440038156 0x26002853305d2 0x26c00482e900ed 0x1e0358003000e)) (q (w 0xba417682d30a19 0xe0018005000e 0x25a002c5f10045 0x1ac281851f05aa) (w 0x19e422f801c800f 0x12d401680350426 0x292003c06b000e 0x1405580030be2))) (q (w 0x14ec0018001000e 0x17c404340018542 0xa000c0030002 0x10f22) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h32 h33 h36 h44 h52 h53 h58 h59 h64 h79 h96 h106 h108 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u22 := (R u53 (R u21 Z1048 21) 53)
  have u23 := (R u53 (R u21 Z1052 21) 53)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u38 := (R u53 (R u37 Z1876 37) 53)
  have u45 := (R u53 (R u37 Z1885 37) 53)
  have u42 := (R u106 Z2117 106)
  have u117 := (R u53 Z2700 53)
  have u54 := (R u53 (R u37 (R u21 Z2710 21) 37) 53)
  have u55 := (R u53 (R u37 (R u21 Z2716 21) 37) 53)
  have u49 := (R u53 (R u37 (R u21 Z2719 21) 37) 53)
  have u61 := (R u53 (R u37 (R u21 Z2720 21) 37) 53)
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
  have u15 := (R (R u53 Z3975 53) u79 79)
  have u17 := (R u53 Z4005 53)
  have u81 := (R u53 Z4007 53)
  have u97 := (R u53 Z4093 53)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2738067 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z1446 u96 96),(R u121 Z3026 121),(R u1 Z3 1)⟩,⟨(R u65 Z446 65),(R u101 Z1937 101),Z3417,(R u65 Z446 65)⟩,⟨Z925,Z2325,Z4058,Z925⟩,⟨(R u32 Z1200 32),Z2642,(R u32 Z1200 32),(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z71 65),Z1543,(R u121 Z3150 121),(R u65 Z71 65)⟩,⟨Z502,(R u36 Z2030 36),Z3914,Z502⟩,⟨Z972,(R u15 Z2389 15),Z4137,Z972⟩,⟨(R u121 Z1274 121),(R Z2697 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨Z141,(R (R Z1604 u79 79) u96 96),(R (R (R (R (R Z3232 u55 55) u59 59) u61 61) u64 64) u191 191),Z141⟩,⟨Z554,(R u121 (R u106 Z2100 106) 121),Z3944,Z554⟩,⟨Z1036,(R u108 Z2474 108),(R u53 Z4160 53),Z1036⟩,⟨(R Z1336 u122 122),Z2841,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩,⟨⟨Z293,Z1810,Z3293,Z293⟩,⟨Z722,(R u108 Z2205 108),Z4030,Z722⟩,⟨(R u85 Z1110 85),(R Z2591 u122 122),(R u85 Z1110 85),(R u85 Z1110 85)⟩,⟨Z1390,Z2908,Z1390,Z1390⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u85 Z1487 85),(R u121 Z3037 121),(R u65 Z25 65)⟩,⟨Z459,Z1957,Z3500,Z459⟩,⟨(R Z930 u81 81),(R u106 Z2361 106),Z4063,(R Z930 u81 81)⟩,⟨Z1215,Z2646,Z1215,Z1215⟩⟩,⟨⟨(R u1 Z92 1),(R Z1547 u96 96),(R (R (R (R (R Z3180 u54 54) u58 58) u61 61) u64 64) u190 190),(R u1 Z92 1)⟩,⟨Z512,Z2051,Z3923,Z512⟩,⟨(R Z983 u81 81),Z2414,Z4141,(R Z983 u81 81)⟩,⟨Z1288,Z2793,Z1288,Z1288⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z3247,(R u36 Z160 36)⟩,⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R u108 (R u106 Z2154 106) 108),(R u53 Z3955 53),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1040,Z2485,Z4165,Z1040⟩,⟨(R Z1340 u122 122),Z2851,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩,⟨⟨Z388,(R u36 Z1822 36),Z3301,Z388⟩,⟨(R (R Z826 u79 79) u96 96),(R u108 (R u106 Z2252 106) 108),Z4034,(R (R Z826 u79 79) u96 96)⟩,⟨(R u85 Z1157 85),(R (R (R (R (R Z2615 u49 49) u52 52) u55 55) u59 59) u179 179),(R u85 Z1157 85),(R u85 Z1157 85)⟩,⟨Z1422,(R u57 Z2928 57),Z1422,Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1496,Z3052,(R u1 Z43 1)⟩,⟨Z473,(R u101 Z1995 101),Z3641,Z473⟩,⟨Z945,Z2371,(R u53 Z4127 53),Z945⟩,⟨(R Z1230 u96 96),Z2678,(R Z1230 u96 96),(R Z1230 u96 96)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1560 32),Z3198,(R u65 Z116 65)⟩,⟨(R u15 Z518 15),(R Z2059 u100 100),Z3932,(R u15 Z518 15)⟩,⟨Z992,(R Z2430 u79 79),(R u53 Z4148 53),Z992⟩,⟨Z1315,Z2798,Z1315,Z1315⟩⟩,⟨⟨Z175,(R u106 Z1755 106),Z3258,Z175⟩,⟨(R u108 Z600 108),Z2170,Z3960,(R u108 Z600 108)⟩,⟨(R u85 Z1066 85),(R (R (R (R (R Z2562 u49 49) u52 52) u54 54) u58 58) u178 178),(R u85 Z1066 85),(R u85 Z1066 85)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R (R (R Z2881 u52 52) u54 54) u55 55) u64 64) u184 184),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z403,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),(R Z3315 u96 96),Z403⟩,⟨Z903,(R u108 (R u106 Z2265 106) 108),(R u53 Z4044 53),Z903⟩,⟨(R u85 Z1167 85),(R (R (R (R Z2619 u52 52) u55 55) u59 59) u179 179),(R u85 Z1167 85),(R u85 Z1167 85)⟩,⟨Z1429,(R u121 Z2938 121),Z1429,Z1429⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u32 Z1516 32),(R u121 Z3137 121),(R u65 Z64 65)⟩,⟨(R u106 Z492 106),(R u101 Z2000 101),Z3868,(R u106 Z492 106)⟩,⟨Z967,Z2375,Z4132,Z967⟩,⟨(R u57 Z1251 57),Z2686,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨(R u65 Z128 65),Z1597,(R Z3207 u122 122),(R u65 Z128 65)⟩,⟨(R u15 Z531 15),Z2064,Z3937,(R u15 Z531 15)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z4153,(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1325,Z2837,Z1325,Z1325⟩⟩,⟨⟨(R Z189 u100 100),Z1765,Z3262,(R Z189 u100 100)⟩,⟨(R (R Z670 u69 69) u79 79),(R (R (R Z2195 u44 44) u59 59) u171 171),Z4025,(R (R Z670 u69 69) u79 79)⟩,⟨(R u85 Z1106 85),Z2583,(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z1375,Z2894,Z1375,Z1375⟩⟩,⟨⟨(R u65 Z434 65),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3321,(R u65 Z434 65)⟩,⟨Z921,(R u101 Z2307 101),Z4049,Z921⟩,⟨(R u85 Z1171 85),Z2630,(R u85 Z1171 85),(R u85 Z1171 85)⟩,⟨Z1436,(R u121 Z2942 121),Z1436,Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u85 Z1475 85),(R u121 Z3027 121),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R u101 Z1938 101),Z3420,(R u65 Z447 65)⟩,⟨Z926,Z2329,(R u53 Z4059 53),Z926⟩,⟨Z1201,Z2643,Z1201,Z1201⟩⟩,⟨⟨Z88,Z1544,(R Z3155 u117 117),Z88⟩,⟨(R u106 Z504 106),Z2045,Z3917,(R u106 Z504 106)⟩,⟨Z980,(R u15 Z2392 15),Z4138,Z980⟩,⟨(R u121 Z1277 121),Z2790,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u36 Z150 36),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),(R (R (R (R (R Z3233 u55 55) u59 59) u61 61) u64 64) u191 191),(R u36 Z150 36)⟩,⟨Z558,(R u108 (R u106 Z2144 106) 108),Z3945,Z558⟩,⟨Z1037,Z2476,Z4162,Z1037⟩,⟨(R Z1337 u122 122),Z2842,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩,⟨⟨(R Z298 u69 69),Z1811,Z3295,(R Z298 u69 69)⟩,⟨Z723,Z2214,Z4031,Z723⟩,⟨(R u85 Z1111 85),(R Z2592 u122 122),(R u85 Z1111 85),(R u85 Z1111 85)⟩,⟨Z1391,Z2909,Z1391,Z1391⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R u85 Z1488 85),(R u121 Z3038 121),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z460,(R u101 Z1985 101),Z3505,Z460⟩,⟨(R Z932 u81 81),(R u106 Z2366 106),Z4064,(R Z932 u81 81)⟩,⟨Z1220,Z2674,Z1220,Z1220⟩⟩,⟨⟨(R u1 Z102 1),(R Z1550 u96 96),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z102 1)⟩,⟨(R u15 Z513 15),Z2052,Z3924,(R u15 Z513 15)⟩,⟨(R Z985 u81 81),Z2416,(R u53 Z4142 53),(R Z985 u81 81)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2794,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩,⟨⟨(R u36 Z161 36),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z3251,(R u36 Z161 36)⟩,⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R u108 (R u106 Z2156 106) 108),Z3957,(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,⟨Z1041,(R u121 Z2516 121),Z4166,Z1041⟩,⟨Z1341,(R Z2856 u117 117),Z1341,Z1341⟩⟩,⟨⟨Z400,(R u36 Z1825 36),Z3304,Z400⟩,⟨Z883,(R u108 (R u106 Z2253 106) 108),Z4040,Z883⟩,⟨(R u85 Z1158 85),(R (R (R (R (R Z2616 u49 49) u52 52) u55 55) u59 59) u179 179),(R u85 Z1158 85),(R u85 Z1158 85)⟩,⟨Z1423,(R u121 Z2935 121),Z1423,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1500,(R u108 Z3097 108),(R u1 Z44 1)⟩,⟨(R Z484 u42 42),(R u101 Z1996 101),Z3743,(R Z484 u42 42)⟩,⟨(R (R Z957 u17 17) u23 23),(R u106 Z2372 106),Z4129,(R (R Z957 u17 17) u23 23)⟩,⟨(R Z1232 u96 96),Z2680,(R Z1232 u96 96),(R Z1232 u96 96)⟩⟩,⟨⟨(R u65 Z117 65),(R u32 (R u15 Z1563 15) 32),Z3199,(R u65 Z117 65)⟩,⟨(R u15 Z519 15),(R Z2060 u100 100),Z3933,(R u15 Z519 15)⟩,⟨Z1001,(R Z2434 u79 79),Z4150,Z1001⟩,⟨Z1317,(R Z2802 u117 117),Z1317,Z1317⟩⟩,⟨⟨Z178,Z1757,Z3259,Z178⟩,⟨(R (R Z665 u69 69) u79 79),(R (R (R Z2191 u44 44) u59 59) u171 171),Z4017,(R (R Z665 u69 69) u79 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R (R (R (R Z2563 u49 49) u52 52) u54 54) u58 58) u178 178),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R (R Z2885 u52 52) u54 54) u64 64) u184 184),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z1366 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z404,(R u101 Z1889 101),Z3317,Z404⟩,⟨(R (R Z906 u17 17) u22 22),(R u108 Z2268 108),Z4046,(R (R Z906 u17 17) u22 22)⟩,⟨(R u85 Z1168 85),Z2623,(R u85 Z1168 85),(R u85 Z1168 85)⟩,⟨Z1430,(R u121 Z2939 121),Z1430,Z1430⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1532,(R u121 Z3138 121),(R u65 Z65 65)⟩,⟨(R u106 Z495 106),Z2011,Z3895,(R u106 Z495 106)⟩,⟨Z969,Z2379,Z4133,Z969⟩,⟨(R u121 Z1265 121),Z2688,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1600 u79 79) u96 96),(R Z3209 u122 122),(R u65 Z129 65)⟩,⟨Z541,(R u57 Z2080 57),Z3938,Z541⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),(R u53 Z4154 53),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1326,Z2838,Z1326,Z1326⟩⟩,⟨⟨(R Z191 u100 100),(R u36 Z1773 36),Z3263,(R Z191 u100 100)⟩,⟨Z709,(R u108 Z2200 108),Z4026,Z709⟩,⟨(R u85 Z1107 85),Z2586,(R u85 Z1107 85),(R u85 Z1107 85)⟩,⟨Z1384,Z2896,Z1384,Z1384⟩⟩,⟨⟨(R u65 Z440 65),(R u101 Z1932 101),Z3322,(R u65 Z440 65)⟩,⟨Z922,(R u101 Z2310 101),Z4055,Z922⟩,⟨Z1180,Z2636,Z1180,Z1180⟩,⟨Z1440,(R u121 Z2943 121),Z1440,Z1440⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u85 Z1478 85),(R u121 Z3029 121),(R u65 Z19 65)⟩,⟨(R u65 Z449 65),(R u101 Z1939 101),Z3488,(R u65 Z449 65)⟩,⟨Z927,Z2345,Z4061,Z927⟩,⟨(R u32 Z1202 32),Z2644,(R u32 Z1202 32),(R u32 Z1202 32)⟩⟩,⟨⟨(R u1 Z90 1),Z1545,Z3158,(R u1 Z90 1)⟩,⟨(R u106 Z505 106),Z2046,Z3918,(R u106 Z505 106)⟩,⟨Z981,(R u15 Z2401 15),Z4139,Z981⟩,⟨(R u121 Z1280 121),Z2791,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩,⟨⟨(R u36 Z156 36),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u36 Z156 36)⟩,⟨(R Z560 u79 79),(R u108 (R u106 Z2145 106) 108),Z3951,(R Z560 u79 79)⟩,⟨Z1038,(R u108 Z2479 108),Z4163,Z1038⟩,⟨(R Z1338 u122 122),Z2849,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R (R Z1813 u97 97) u100 100),Z3296,(R (R Z350 u69 69) u79 79)⟩,⟨(R u15 Z743 15),Z2222,Z4032,(R u15 Z743 15)⟩,⟨(R u85 Z1112 85),(R Z2593 u122 122),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨Z1392,Z2910,Z1392,Z1392⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1490 85),(R u121 Z3040 121),Z35⟩,⟨Z462,(R u101 Z1986 101),Z3547,Z462⟩,⟨(R Z934 u81 81),(R u106 Z2367 106),Z4124,(R Z934 u81 81)⟩,⟨Z1221,Z2675,Z1221,Z1221⟩⟩,⟨⟨(R u1 Z103 1),Z1553,Z3192,(R u1 Z103 1)⟩,⟨Z515,Z2057,Z3930,Z515⟩,⟨Z989,Z2420,Z4145,Z989⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2796,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z172,Z1712,Z3252,Z172⟩,⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R u108 (R u106 Z2158 106) 108),Z3958,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,⟨(R u85 Z1060 85),(R (R (R Z2537 u81 81) u97 97) u117 117),Z4167,(R u85 Z1060 85)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),Z2859,(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z401,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),(R Z3312 u96 96),Z401⟩,⟨Z898,(R u108 (R u106 Z2261 106) 108),Z4041,Z898⟩,⟨(R u85 Z1159 85),(R (R (R (R Z2617 u49 49) u52 52) u55 55) u179 179),(R u85 Z1159 85),(R u85 Z1159 85)⟩,⟨Z1424,(R u121 Z2936 121),Z1424,Z1424⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u32 Z1512 32),(R Z3100 u122 122),(R u65 Z62 65)⟩,⟨Z488,(R u101 Z1997 101),Z3756,Z488⟩,⟨(R (R Z959 u17 17) u23 23),(R u106 Z2373 106),Z4130,(R (R Z959 u17 17) u23 23)⟩,⟨Z1235,Z2682,Z1235,Z1235⟩⟩,⟨⟨(R u65 Z118 65),(R u15 Z1572 15),(R Z3205 u122 122),(R u65 Z118 65)⟩,⟨Z522,(R Z2062 u100 100),(R u53 Z3934 53),Z522⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2435,Z4151,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨Z1319,(R Z2803 u117 117),Z1319,Z1319⟩⟩,⟨⟨Z181,(R u106 Z1758 106),Z3260,Z181⟩,⟨(R (R Z666 u69 69) u79 79),(R (R (R Z2193 u44 44) u59 59) u171 171),Z4018,(R (R Z666 u69 69) u79 79)⟩,⟨(R u85 Z1103 85),(R (R (R (R Z2567 u52 52) u54 54) u58 58) u178 178),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨Z1372,Z2886,Z1372,Z1372⟩⟩,⟨⟨Z405,(R u101 Z1891 101),Z3318,Z405⟩,⟨(R (R Z908 u17 17) u22 22),(R u108 (R Z2274 u100 100) 108),Z4047,(R (R Z908 u17 17) u22 22)⟩,⟨(R u85 Z1169 85),Z2626,(R u85 Z1169 85),(R u85 Z1169 85)⟩,⟨Z1434,(R u121 Z2940 121),Z1434,Z1434⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z1533,(R u121 Z3143 121),(R u65 Z67 65)⟩,⟨Z499,(R u36 Z2028 36),Z3900,Z499⟩,⟨Z970,Z2382,Z4134,Z970⟩,⟨(R u121 Z1268 121),Z2691,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1602 u79 79) u96 96),(R Z3210 u122 122),(R u65 Z130 65)⟩,⟨Z546,(R u121 (R u106 Z2093 106) 121),Z3939,Z546⟩,⟨Z1017,(R u108 Z2468 108),(R u53 Z4156 53),Z1017⟩,⟨Z1328,Z2839,Z1328,Z1328⟩⟩,⟨⟨(R Z192 u100 100),(R u36 Z1775 36),Z3291,(R Z192 u100 100)⟩,⟨Z714,(R u108 Z2201 108),Z4027,Z714⟩,⟨(R u85 Z1108 85),(R Z2588 u122 122),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z1388,Z2906,Z1388,Z1388⟩⟩,⟨⟨(R u65 Z441 65),(R u101 Z1934 101),Z3323,(R u65 Z441 65)⟩,⟨Z923,(R u101 Z2316 101),Z4056,Z923⟩,⟨Z1182,Z2639,Z1182,Z1182⟩,⟨(R Z1441 u96 96),(R u121 Z2944 121),(R Z1441 u96 96),(R Z1441 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u85 Z1482 85),(R u121 Z3036 121),(R u65 Z21 65)⟩,⟨Z455,(R u101 Z1941 101),Z3495,Z455⟩,⟨Z929,(R (R (R Z2354 u38 38) u42 42) u45 45),Z4062,Z929⟩,⟨(R (R Z1205 u22 22) u23 23),Z2645,(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩⟩,⟨⟨(R u1 Z91 1),Z1546,(R (R (R (R (R Z3179 u54 54) u58 58) u61 61) u64 64) u190 190),(R u1 Z91 1)⟩,⟨Z506,Z2047,Z3922,Z506⟩,⟨Z982,Z2411,Z4140,Z982⟩,⟨(R Z1282 u81 81),Z2792,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R u36 Z159 36),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z3246,(R u36 Z159 36)⟩,⟨Z565,(R u106 Z2152 106),Z3952,Z565⟩,⟨Z1039,(R u108 Z2480 108),Z4164,Z1039⟩,⟨(R Z1339 u122 122),Z2850,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R u36 Z1819 36),Z3298,(R (R Z352 u69 69) u79 79)⟩,⟨Z818,(R u108 (R u106 Z2250 106) 108),Z4033,Z818⟩,⟨(R u85 Z1156 85),Z2594,(R u85 Z1156 85),(R u85 Z1156 85)⟩,⟨Z1393,Z2911,Z1393,Z1393⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u85 Z1493 85),(R u121 Z3041 121),(R u1 Z37 1)⟩,⟨Z471,(R u101 Z1987 101),Z3613,Z471⟩,⟨Z936,(R u106 Z2368 106),Z4125,Z936⟩,⟨Z1227,Z2677,Z1227,Z1227⟩⟩,⟨⟨(R u1 Z104 1),(R u32 (R u15 Z1559 15) 32),Z3193,(R u1 Z104 1)⟩,⟨Z516,(R Z2058 u100 100),Z3931,Z516⟩,⟨Z990,Z2425,Z4147,Z990⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2797,(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩,⟨⟨Z173,(R (R (R Z1737 u33 33) u38 38) u42 42),Z3257,Z173⟩,⟨(R u108 Z598 108),(R (R u106 Z2168 106) u122 122),Z3959,(R u108 Z598 108)⟩,⟨(R u85 Z1062 85),Z2541,(R u85 Z1062 85),(R u85 Z1062 85)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R (R (R Z2880 u52 52) u54 54) u55 55) u64 64) u184 184),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩⟩,⟨⟨Z402,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),(R Z3314 u96 96),Z402⟩,⟨Z899,(R u108 (R u106 Z2262 106) 108),Z4043,Z899⟩,⟨(R u85 Z1166 85),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),(R u85 Z1166 85),(R u85 Z1166 85)⟩,⟨Z1428,(R u121 Z2937 121),Z1428,Z1428⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u32 Z1513 32),(R u121 Z3132 121),(R u65 Z63 65)⟩,⟨Z491,(R u101 Z1998 101),Z3823,Z491⟩,⟨(R (R Z962 u17 17) u23 23),(R u106 Z2374 106),Z4131,(R (R Z962 u17 17) u23 23)⟩,⟨(R u57 Z1239 57),Z2684,(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u65 Z126 65),Z1592,(R Z3206 u122 122),(R u65 Z126 65)⟩,⟨Z528,(R Z2063 u100 100),Z3936,Z528⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z4152,(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1320,(R Z2804 u117 117),Z1320,Z1320⟩⟩,⟨⟨Z184,(R (R Z1761 u97 97) u100 100),Z3261,Z184⟩,⟨(R (R Z668 u69 69) u79 79),(R (R (R Z2194 u44 44) u59 59) u171 171),Z4024,(R (R Z668 u69 69) u79 79)⟩,⟨(R u85 Z1104 85),Z2580,(R u85 Z1104 85),(R u85 Z1104 85)⟩,⟨Z1373,Z2887,Z1373,Z1373⟩⟩,⟨⟨(R u1 Z408 1),(R u101 Z1895 101),Z3319,(R u1 Z408 1)⟩,⟨Z920,(R u101 Z2304 101),Z4048,Z920⟩,⟨(R u85 Z1170 85),Z2627,(R u85 Z1170 85),(R u85 Z1170 85)⟩,⟨Z1435,(R u121 Z2941 121),Z1435,Z1435⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1536,(R u121 Z3144 121),(R u65 Z69 65)⟩,⟨(R u106 Z501 106),(R u36 Z2029 36),Z3902,(R u106 Z501 106)⟩,⟨Z971,Z2388,(R u53 Z4135 53),Z971⟩,⟨(R u121 Z1271 121),(R Z2696 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨Z139,(R (R Z1603 u79 79) u96 96),Z3211,Z139⟩,⟨Z548,(R u121 (R u106 Z2096 106) 121),Z3943,Z548⟩,⟨Z1020,(R u108 Z2472 108),(R u53 Z4158 53),Z1020⟩,⟨Z1331,Z2840,Z1331,Z1331⟩⟩,⟨⟨(R Z193 u100 100),Z1808,Z3292,(R Z193 u100 100)⟩,⟨Z721,(R u108 Z2204 108),(R u53 Z4028 53),Z721⟩,⟨(R u85 Z1109 85),(R Z2589 u122 122),(R u85 Z1109 85),(R u85 Z1109 85)⟩,⟨Z1389,Z2907,Z1389,Z1389⟩⟩,⟨⟨(R u65 Z443 65),(R u101 Z1936 101),Z3325,(R u65 Z443 65)⟩,⟨Z924,(R u101 Z2322 101),Z4057,Z924⟩,⟨(R u32 Z1199 32),Z2641,(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z1445 u96 96),(R (R u121 Z2945 121) u122 122),(R Z1445 u96 96),(R Z1445 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
