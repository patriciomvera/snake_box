import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2703167 : Store4 := (node (node (node (node (node (lf 57349) (lf 12416622745) (lf 1925227) (lf 1376363)) (node (lf 11745239183) (lf 1630279) (lf 8523849851) (lf 131956697071716)) (node (lf 18143888236565) (lf 13893165199) (lf 3326251) (lf 18143888236565)) (node (lf 1433773) (lf 68725987057693) (lf 11275534360) (lf 1433773))) (node (node (lf 1409359877) (lf 68723570860085) (lf 110016382146554406048989228) (lf 12080627764)) (node (lf 10403094675) (lf 40136872591368) (lf 139104060407996) (lf 16912466044)) (node (lf 6509830173) (lf 101553901350691461298487312) (lf 3162443) (lf 6509830173)) (node (lf 15906250925) (lf 69825498701903) (lf 1376284) (lf 15906250925))) (node (node (lf 2617319431) (lf 1432213954964701230) (lf 69826572574799) (lf 16107724912)) (node (lf 810731505810817156) (lf 1679555) (lf 3195139) (lf 810731505810817156)) (node (lf 1351717) (lf 8855446076609906966672) (lf 3342685) (lf 1351717)) (node (lf 1450033) (lf 1153045214564942032) (lf 12080021539) (lf 1450033))) (node (node (lf 40133852209157) (lf 811075) (lf 62129655382064) (lf 835670)) (node (lf 18143619751945) (lf 14832738445) (lf 3293463) (lf 18143619751945)) (node (lf 783718705347707014) (lf 51682885550102) (lf 9663905808) (lf 783718705347707014)) (node (lf 11289668610479358230546) (lf 127558718357668) (lf 1335403) (lf 11289668610479358230546)))) (node (node (node (lf 9518817198302440767492) (lf 4228358203) (lf 1007723) (lf 1376382)) (node (lf 44533509398537) (lf 47833655336967) (lf 8523833403) (lf 1925222)) (node (lf 2213753419977885646860) (lf 62128917192783) (lf 3309873) (lf 2213753419977885646860)) (node (lf 1532067) (lf 15101305051) (lf 109961363914776) (lf 1532067))) (node (node (lf 2483200005) (lf 4094009373) (lf 132507057823949) (lf 1597526)) (node (lf 29138736029715) (lf 936859236700815496) (lf 69827243532351) (lf 29138736029715)) (node (lf 6509830161) (lf 132506252353743) (lf 3293515) (lf 6509830161)) (node (lf 12684992653) (lf 12913288357932669026382) (lf 13422362652) (lf 12684992653))) (node (node (lf 4765048839) (lf 4228358177) (lf 110620845065368920025317422) (lf 1597566)) (node (lf 1252013892092182534) (lf 1794243) (lf 3293443) (lf 1252013892092182534)) (node (lf 99517413531813) (lf 14832672917) (lf 3178861) (lf 99517413531813)) (node (lf 7583703057) (lf 1153045214564843680) (lf 1335363) (lf 7583703057))) (node (node (lf 92919001325703) (lf 55530505183301) (lf 9445818464107210014896) (lf 16912449622)) (node (lf 17593863946248) (lf 7449747535) (lf 3178789) (lf 17593863946248)) (node (lf 128104984289447) (lf 8255152219) (lf 13087408144) (lf 128104984289447)) (node (lf 32988906012708) (lf 61029808136231) (lf 16912449571) (lf 32988906012708)))) (node (node (node (lf 1204359) (lf 4501284810151336230938) (lf 68727060930661) (lf 12080300084)) (node (lf 7674638256168252850316) (lf 98531217785703672605851654) (lf 68726792364093) (lf 16107044971)) (node (lf 999887088542466190) (lf 62128917192781) (lf 3326271) (lf 999887088542466190)) (node (lf 4094042157) (lf 16980386013) (lf 10201382936) (lf 4094042157))) (node (node (lf 10000343173) (lf 68723570810909) (lf 139104127590573) (lf 15302418532)) (node (lf 10182728842672787832836) (lf 1044949476249731208) (lf 69827176415294) (lf 10182728842672787832836)) (node (lf 123705863905425) (lf 132505178579145) (lf 3260753) (lf 123705863905425)) (node (lf 4228259887) (lf 1843297) (lf 835612) (lf 4228259887))) (node (node (lf 13355835527) (lf 4161241120) (lf 1974385) (lf 13422608456)) (node (lf 10268893319) (lf 6241787981) (lf 3178761) (lf 10268893319)) (node (lf 125906229436549) (lf 14765555860) (lf 3244399) (lf 125906229436549)) (node (lf 132503030849681) (lf 59930162520101) (lf 704547) (lf 132503030849681))) (node (node (lf 110512261111941) (lf 13758963909) (lf 9445818463007429755056) (lf 15033262176)) (node (lf 828750302635278484) (lf 7449862223) (lf 3260711) (lf 828750302635278484)) (node (lf 8560081976655523119240) (lf 14832853147) (lf 125353990062096) (lf 8560081976655523119240)) (node (lf 103915996881045) (lf 60480052314150) (lf 12080971828) (lf 103915996881045)))) (node (node (node (lf 1597587) (lf 1548349) (lf 68727060930605) (lf 12080472116)) (node (lf 1812127763) (lf 1646665) (lf 68726725247036) (lf 1032299)) (node (lf 2214830105) (lf 62127843385361) (lf 3293509) (lf 2214830105)) (node (lf 7315365933) (lf 53332690034775) (lf 138548666662936) (lf 7315365933))) (node (node (lf 13221666949) (lf 138551150198956) (lf 1957999) (lf 1925187)) (node (lf 99516071190661) (lf 745551) (lf 17249042656) (lf 99516071190661)) (node (lf 417827) (lf 123709085524113) (lf 3178845) (lf 417827)) (node (lf 7449600047) (lf 53332622934048) (lf 16912449564) (lf 7449600047))) (node (node (lf 1122313) (lf 1597507) (lf 62129722499121) (lf 138551887888456)) (node (lf 1237127) (lf 7315628109) (lf 3277077) (lf 1237127)) (node (lf 1368103) (lf 52232641372183) (lf 3252619) (lf 1368103)) (node (lf 132503030800529) (lf 55531914428452) (lf 15302156388) (lf 132503030800529))) (node (node (lf 15944059559941) (lf 125907571875973) (lf 811091) (lf 15033417824)) (node (lf 1270064574820999186) (lf 14966989007) (lf 3195179) (lf 1270064574820999186)) (node (lf 385069) (lf 53332555816989) (lf 9664708624) (lf 385069)) (node (lf 103366241058964) (lf 132506789159081) (lf 1376342) (lf 103366241058964))))) (node (node (node (node (lf 155653) (lf 12416524441) (lf 893035) (lf 1925288)) (node (lf 13892722831) (lf 47834058006599) (lf 8389615707) (lf 138553766936676)) (node (lf 33537319477269) (lf 1712209) (lf 3178801) (lf 33537319477269)) (node (lf 1417379) (lf 68725718491165) (lf 98966247473176) (lf 1417379))) (node (node (lf 2483101701) (lf 4094074925) (lf 110016824881924623630434348) (lf 13422362691)) (node (lf 84672462880915) (lf 43985364631560) (lf 1153060608667254972) (lf 84672462880915)) (node (lf 2214797329) (lf 123709085573321) (lf 3195211) (lf 2214797329)) (node (lf 12684992677) (lf 69825364451415) (lf 12080021532) (lf 12684992677))) (node (node (lf 4764803079) (lf 1564859) (lf 69826572574767) (lf 16912449603)) (node (lf 1237015) (lf 1794253) (lf 3227907) (lf 1237015)) (node (lf 55528894341157) (lf 6107619411) (lf 3211615) (lf 55528894341157)) (node (lf 7583703087) (lf 1013431976714698912) (lf 12080930868) (lf 7583703087))) (node (node (lf 40133852274697) (lf 1614019) (lf 141303419347177) (lf 876630)) (node (lf 144128933447761928) (lf 1695823) (lf 3162395) (lf 144128933447761928)) (node (lf 97318121824421) (lf 1794139) (lf 10939924496) (lf 97318121824421)) (node (lf 1482805) (lf 129757741613220) (lf 1925283) (lf 1482805)))) (node (node (node (lf 1106053) (lf 4094124059) (lf 1941739) (lf 12080144436)) (node (lf 1771031555610981269512) (lf 56629748359175) (lf 2072701) (lf 16107044966)) (node (lf 3394471143134332141588) (lf 53331750412305) (lf 3326257) (lf 3394471143134332141588)) (node (lf 1053944579064430754) (lf 139103322218715) (lf 10201251864) (lf 1053944579064430754))) (node (node (lf 4630683653) (lf 8389107757) (lf 132507057823917) (lf 15033172035)) (node (lf 15944596496389) (lf 8560226109437932765320) (lf 69826438225983) (lf 15944596496389)) (node (lf 10805780625) (lf 123709085573265) (lf 3342667) (lf 10805780625)) (node (lf 15906349229) (lf 12913288357382577635406) (lf 704540) (lf 15906349229))) (node (node (lf 10134560903) (lf 4228259873) (lf 110621361578709332567638062) (lf 13422477384)) (node (lf 1252047976952643590) (lf 1053962173398220994) (lf 3318163) (lf 1252047976952643590)) (node (lf 125905692598437) (lf 1802436) (lf 3309933) (lf 125905692598437)) (node (lf 11216124826914795126800) (lf 1153045214430625952) (lf 1597603) (lf 11216124826914795126800))) (node (node (lf 110511187370119) (lf 55530236715013) (lf 8892402629997261095088) (lf 1032278)) (node (lf 17593863929864) (lf 6375989319) (lf 3309861) (lf 17593863929864)) (node (lf 97318121808009) (lf 6241869851) (lf 109960827043856) (lf 97318121808009)) (node (lf 32988906012692) (lf 60480052543558) (lf 16912769148) (lf 32988906012692)))) (node (node (node (lf 1335431) (lf 12819341499) (lf 62129722662989) (lf 123157382692916)) (node (lf 7674638256168252850312) (lf 98531217821735768159698950) (lf 68727664902236) (lf 16108052592)) (node (lf 999903581619536014) (lf 53331750395921) (lf 3350935) (lf 999903581619536014)) (node (lf 7315267629) (lf 16980353229) (lf 10201423896) (lf 7315267629))) (node (node (lf 11074084997) (lf 139100906021045) (lf 8855504637150434525356) (lf 835651)) (node (lf 10182836931262867980292) (lf 647245) (lf 69826371108926) (lf 10182836931262867980292)) (node (lf 1335331) (lf 132506252353741) (lf 3293521) (lf 1335331)) (node (lf 7449485359) (lf 53332690051153) (lf 876572) (lf 7449485359))) (node (node (lf 13355901063) (lf 34088887386144) (lf 62129856946257) (lf 13422649416)) (node (lf 1253527) (lf 7315529805) (lf 3211529) (lf 1253527)) (node (lf 6641602578041397330052) (lf 14765555860) (lf 3285391) (lf 6641602578041397330052)) (node (lf 97318390276241) (lf 59930162274341) (lf 1335382) (lf 97318390276241))) (node (node (lf 92919001391241) (lf 125907840344261) (lf 1007715) (lf 15772418144)) (node (lf 828746454143238280) (lf 7449731087) (lf 3309863) (lf 828746454143238280)) (node (lf 8560118005452542083208) (lf 122060556427418) (lf 9664512016) (lf 8560118005452542083208)) (node (lf 103366442524836) (lf 132506789388489) (lf 1376323) (lf 103366442524836)))) (node (node (node (lf 873787397950718084) (lf 4094124085) (lf 62129722466349) (lf 15772057652)) (node (lf 3422740499) (lf 44535120453701) (lf 140754468831452) (lf 1925246)) (node (lf 53328528777241) (lf 62128917192721) (lf 3342661) (lf 53328528777241)) (node (lf 11879686309) (lf 69825498701915) (lf 10201579544) (lf 11879686309))) (node (node (lf 13221798021) (lf 1564735) (lf 69826572574823) (lf 1597547)) (node (lf 10268876933) (lf 745539) (lf 17248944352) (lf 10268876933)) (node (lf 811043) (lf 132505178546321) (lf 3195229) (lf 811043)) (node (lf 11879702695) (lf 53332622835744) (lf 1032220) (lf 11879702695))) (node (node (lf 13745036271623) (lf 565315) (lf 62129789829200) (lf 13422805064)) (node (lf 1253401) (lf 14832771277) (lf 3326229) (lf 1253401)) (node (lf 1324083581831888902) (lf 51682885648454) (lf 3187075) (lf 1324083581831888902)) (node (lf 1080961229026328720) (lf 59380406452260) (lf 835619) (lf 1080961229026328720))) (node (node (lf 112161729912964) (lf 15369609413) (lf 811059) (lf 15301656676)) (node (lf 1270064576834273307) (lf 14027448463) (lf 3244331) (lf 1270064576834273307)) (node (lf 483373) (lf 68725718605853) (lf 10200776728) (lf 483373)) (node (lf 1368215) (lf 131957033566408) (lf 15033761888) (lf 1368215))))) (node (node (node (node (lf 155655) (lf 101716973658265) (lf 909419) (lf 16107503728)) (node (lf 13892968591) (lf 56630151028807) (lf 8389615675) (lf 15301853284)) (node (lf 51129505521685) (lf 53331750412361) (lf 3211569) (lf 51129505521685)) (node (lf 1925293) (lf 12839366271999406604316) (lf 10201096216) (lf 1925293))) (node (node (lf 4630585349) (lf 4094074909) (lf 110016824868412175078228012) (lf 13423370312)) (node (lf 1220629) (lf 43985364615176) (lf 69827243663455) (lf 1220629)) (node (lf 53328528744465) (lf 132505178595529) (lf 3244363) (lf 53328528744465)) (node (lf 11611185293) (lf 69825364418639) (lf 548892) (lf 11611185293))) (node (node (lf 2617434119) (lf 1564847) (lf 69826438291535) (lf 16913031292)) (node (lf 47830433718291) (lf 1695939) (lf 3252619) (lf 47830433718291)) (node (lf 55528894275589) (lf 5839151123) (lf 3277151) (lf 55528894275589)) (node (lf 3288702993) (lf 1153045214564941984) (lf 548899) (lf 3288702993))) (node (node (lf 9740205138888510980100) (lf 1630403) (lf 141303419347121) (lf 1925206)) (node (lf 17593863946260) (lf 5436465223) (lf 3293467) (lf 17593863946260)) (node (lf 101716705222823) (lf 6376104027) (lf 11275468816) (lf 101716705222823)) (node (lf 29140480991253) (lf 1062977070777794724) (lf 16107044899) (lf 29140480991253)))) (node (node (node (lf 1335429) (lf 4228341811) (lf 1958123) (lf 13087703092)) (node (lf 114910844690577) (lf 56630687948871) (lf 68727732019293) (lf 16912449638)) (node (lf 3394471143134332092428) (lf 53331750395977) (lf 3227955) (lf 3394471143134332092428)) (node (lf 1417261) (lf 16980353243) (lf 123155503644696) (lf 1417261))) (node (node (lf 4630814725) (lf 8389107741) (lf 139104396091597) (lf 15033983072)) (node (lf 29139004497941) (lf 1044945627757707400) (lf 69827176546398) (lf 29139004497941)) (node (lf 15100813465) (lf 132505178595473) (lf 3178833) (lf 15100813465)) (node (lf 1433647) (lf 15101321435) (lf 15033171996) (lf 1433647))) (node (node (lf 11208302727) (lf 4094042145) (lf 132507191861423) (lf 123158724870216)) (node (lf 10268893331) (lf 1679437) (lf 3326211) (lf 10268893331)) (node (lf 99517145063557) (lf 1802388) (lf 3342701) (lf 99517145063557)) (node (lf 97318524493969) (lf 6913040483) (lf 13422362659) (lf 97318524493969))) (node (node (lf 92919001325701) (lf 11953832472922519257092) (lf 9445818464107209818288) (lf 125359358771296)) (node (lf 101715631349909) (lf 7449731143) (lf 3211559) (lf 101715631349909)) (node (lf 6789194545579406164104) (lf 6376087635) (lf 9664380944) (lf 6789194545579406164104)) (node (lf 29140413874196) (lf 60480052543526) (lf 1032227) (lf 29140413874196)))) (node (node (node (lf 1597575) (lf 12685107355) (lf 62129722662957) (lf 125356405981236)) (node (lf 1204243) (lf 113812943986823) (lf 68727664902204) (lf 16912449643)) (node (lf 1318945) (lf 62128917192777) (lf 3178821) (lf 1318945)) (node (lf 4094009381) (lf 1135030266232520908) (lf 15771828248) (lf 4094009381))) (node (node (lf 10000375941) (lf 139100905971885) (lf 9298240007368015970476) (lf 1597542)) (node (lf 10268876947) (lf 745549) (lf 141304224686305) (lf 10268876947)) (node (lf 303139) (lf 123709085556881) (lf 3342673) (lf 303139)) (node (lf 4228243495) (lf 53332690051105) (lf 1925148) (lf 4228243495))) (node (node (lf 13356032135) (lf 4161142816) (lf 62129856946225) (lf 15772221512)) (node (lf 10268893319) (lf 6241755205) (lf 3293455) (lf 10268893319)) (node (lf 8412490009117514285188) (lf 52232641470535) (lf 3309935) (lf 8412490009117514285188)) (node (lf 132503030833321) (lf 59380406698052) (lf 15033720928) (lf 132503030833321))) (node (node (lf 110512261177481) (lf 15369576645) (lf 1007699) (lf 131956428636256)) (node (lf 828750302635278472) (lf 4058707078566841466894) (lf 3326247) (lf 828750302635278472)) (node (lf 8560118009301034123400) (lf 1810525) (lf 15771762704) (lf 8560118009301034123400)) (node (lf 103366442524820) (lf 132506789388457) (lf 1597608) (lf 103366442524820)))) (node (node (node (lf 1089541) (lf 4094124061) (lf 68726792429645) (lf 131953475846196)) (node (lf 3025491222364862709779) (lf 44535120453641) (lf 140754468831420) (lf 138554572243056)) (node (lf 2214830097) (lf 101553310987325458780586000) (lf 3293511) (lf 2214830097)) (node (lf 12685025453) (lf 53332690001999) (lf 286748) (lf 12685025453))) (node (node (lf 1105927) (lf 8523341883) (lf 62129856897103) (lf 1925315)) (node (lf 12147957909) (lf 12175328519692063703106) (lf 3162371) (lf 12147957909)) (node (lf 1351843) (lf 132506252353681) (lf 3277149) (lf 1351843)) (node (lf 12819243183) (lf 53332488618016) (lf 1376291) (lf 12819243183))) (node (node (lf 40133852209159) (lf 581699) (lf 62129789829168) (lf 15033172054)) (node (lf 18143619768341) (lf 15906513101) (lf 3211543) (lf 18143619768341)) (node (lf 11745435815) (lf 51682885648406) (lf 3219847) (lf 11745435815)) (node (lf 3959857203) (lf 129757943210180) (lf 1335398) (lf 3959857203))) (node (node (lf 1216014783430647814) (lf 15369543813) (lf 679987) (lf 15301697636)) (node (lf 1270064576834265106) (lf 14966972615) (lf 3260715) (lf 1270064576834265106)) (node (lf 876603) (lf 68725987057741) (lf 10200834072) (lf 876603)) (node (lf 104465954029718) (lf 131957033566376) (lf 15302197348) (lf 104465954029718))))) (node (node (node (node (lf 548871) (lf 1531963) (lf 876643) (lf 16912810108)) (node (lf 26939175837705) (lf 56630687899719) (lf 8523833435) (lf 876646)) (node (lf 51131384569877) (lf 62127843434569) (lf 3244337) (lf 51131384569877)) (node (lf 1925295) (lf 12839492372788972978204) (lf 13087473688) (lf 1925295))) (node (node (lf 4630618117) (lf 8389107765) (lf 139104396091621) (lf 704579)) (node (lf 15944596496403) (lf 1044949476249747652) (lf 69827243663423) (lf 15944596496403)) (node (lf 6509830169) (lf 114912858284177) (lf 3260747) (lf 6509830169)) (node (lf 15906218149) (lf 12913153249393756520526) (lf 1597468) (lf 15906218149))) (node (node (lf 4764917767) (lf 4228358193) (lf 69826438291503) (lf 1032259)) (node (lf 47830433718279) (lf 1794255) (lf 3260675) (lf 47830433718279)) (node (lf 10773348923200854310916) (lf 12470404365078690807826) (lf 3318163) (lf 10773348923200854310916)) (node (lf 7583703085) (lf 9445746397716005126304) (lf 1597475) (lf 7583703085))) (node (node (lf 92918464454791) (lf 1613893) (lf 9445818464107210014928) (lf 16107044950)) (node (lf 13745371906056) (lf 6376005711) (lf 3326235) (lf 13745371906056)) (node (lf 97318121824393) (lf 6241869907) (lf 98965710602256) (lf 97318121824393)) (node (lf 33538661720085) (lf 61029808365639) (lf 16107462768) (lf 33538661720085)))) (node (node (node (lf 1597573) (lf 8254906427) (lf 1941613) (lf 109963242962996)) (node (lf 7674566190327676371080) (lf 56630687883271) (lf 68727731888189) (lf 1032294)) (node (lf 855771900466610318) (lf 62127843418185) (lf 3277119) (lf 855771900466610318)) (node (lf 3288703013) (lf 15101305037) (lf 125354526933016) (lf 3288703013))) (node (node (lf 9463472261) (lf 68723570810925) (lf 139104396091565) (lf 15301640259)) (node (lf 29138736029701) (lf 1044949476249747592) (lf 69827176546366) (lf 29138736029701)) (node (lf 15100813457) (lf 123709085556937) (lf 3211601) (lf 15100813457)) (node (lf 3288719399) (lf 15101321423) (lf 15301640220) (lf 3288719399))) (node (node (lf 13355786375) (lf 4161241136) (lf 131407344681134) (lf 125357748158536)) (node (lf 10268893331) (lf 5436448837) (lf 3350935) (lf 10268893331)) (node (lf 125906229469349) (lf 1605780) (lf 3211631) (lf 125906229469349)) (node (lf 132503030849705) (lf 1876069) (lf 13423108168) (lf 132503030849705))) (node (node (lf 110511187370117) (lf 11953940561512599404548) (lf 9445818464106941382832) (lf 15033221216)) (node (lf 6789122479188201341064) (lf 5302181903) (lf 3227943) (lf 6789122479188201341064)) (node (lf 8560118009301034123428) (lf 14967087323) (lf 123154966773776) (lf 8560118009301034123428)) (node (lf 32988905898004) (lf 56631426072614) (lf 1335422) (lf 32988905898004)))) (node (node (node (lf 1335443) (lf 104466222637210) (lf 68727060930637) (lf 12080431156)) (node (lf 1543675923) (lf 113263053914246) (lf 68727664771132) (lf 16913358972)) (node (lf 18143888220177) (lf 53331750363153) (lf 3227973) (lf 18143888220177)) (node (lf 7315234853) (lf 1826911) (lf 131951596797976) (lf 7315234853))) (node (node (lf 11074183301) (lf 103916332548268) (lf 9298226494919463764140) (lf 876611)) (node (lf 12147925139) (lf 647235) (lf 17249042672) (lf 12147925139)) (node (lf 319523) (lf 132506252353737) (lf 3277139) (lf 319523)) (node (lf 7449468967) (lf 53332622934096) (lf 16107044892) (lf 7449468967))) (node (node (lf 7305658333200028598407) (lf 4026925088) (lf 62129856716849) (lf 131954818023496)) (node (lf 1237139) (lf 7315497029) (lf 3178773) (lf 1237139)) (node (lf 8412526040113556504708) (lf 47834326425623) (lf 3342703) (lf 8412526040113556504708)) (node (lf 132503030833297) (lf 59380406698020) (lf 15301640227) (lf 132503030833297))) (node (node (lf 110512261243017) (lf 13490495621) (lf 1007667) (lf 138553498501216)) (node (lf 828750302635262088) (lf 14027448519) (lf 3162411) (lf 828750302635262088)) (node (lf 8560118009301034107016) (lf 68725987057755) (lf 138548129792016) (lf 8560118009301034107016)) (node (lf 101167217803412) (lf 128108474212521) (lf 13423149128) (lf 101167217803412)))) (node (node (node (lf 872488965) (lf 8389107771) (lf 68726792429613) (lf 138550545711156)) (node (lf 10134659219) (lf 43985364631620) (lf 140754468700348) (lf 16107159664)) (node (lf 53328528777233) (lf 101553901283135817486237712) (lf 3342663) (lf 53328528777233)) (node (lf 11879686285) (lf 69825498701911) (lf 1335324) (lf 11879686285))) (node (node (lf 1543577607) (lf 8523341871) (lf 62129856897071) (lf 16107044931)) (node (lf 12147925125) (lf 1695949) (lf 3187075) (lf 12147925125)) (node (lf 1368227) (lf 8855378520966094717072) (lf 3293533) (lf 1368227)) (node (lf 8781505959783715618958) (lf 141302345474209) (lf 1376419) (lf 8781505959783715618958))) (node (node (lf 13745036271621) (lf 680003) (lf 62129789599792) (lf 15301640278)) (node (lf 13745439023113) (lf 15906611405) (lf 3277079) (lf 13745439023113)) (node (lf 11342766215) (lf 47834259308566) (lf 83572547584016) (lf 11342766215)) (node (lf 3557187603) (lf 129757943210148) (lf 1925155) (lf 3557187603))) (node (node (lf 9731956871) (lf 8412634141899923931268) (lf 67076786634802) (lf 15772450916)) (node (lf 12550627475) (lf 16040714439) (lf 3309867) (lf 12550627475)) (node (lf 10994736881380318609442) (lf 53332555702301) (lf 10939990040) (lf 10994736881380318609442)) (node (lf 12416622761) (lf 128108407095464) (lf 1376358) (lf 12416622761))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd6a351c28706b5 0x12c2352c28d073a 0x11d425846a78902 0x1aae14383608d53) (w 0x9fa356c43b095d 0xd2c1a684270072 0x18c07440398936 0xebc1d682ca8d5f)) (q (w 0x1ace23e835c8d63 0x1ad606680d10035 0x11f411280ad03d5 0x13c62a984f08d6f) (w 0xfaa35cc12d01e9 0x2f41a646bb879a 0x1afe2ae85228d7b 0xd6c360c4750959))) (q (q (w 0x1b16138834a8d87 0x168a363c4dd0191 0x9c41a946c9817a 0x1b3619b83ca8d97) (w 0x1b3e1ba840f0941 0x11dc0ee84ad0481 0x1b4e05e85f08da3 0x138236ac0bd0c1d)) (q (w 0x2f431044cb8996 0x13fc2a3852889c3 0x7d236bc17f057a 0xbcc36146d9816e) (w 0x133c28042ef85de 0x1aa41ad42f382fe 0x1b0e0af81fc8a03 0x17c236dc47b07b1)))) (q (q (q (w 0x168236ec2010406 0x5740fe46df8406 0x4f409f81728dc3 0x1b9624384b08dc7) (w 0x12ca27fc4ff02fd 0x1aa41ae46e78876 0x1ad632486b48dd3 0x1bae1c08231092d)) (q (w 0x1bb618180590561 0xf82377c481092d 0x11dc24b46f184ea 0x1bd61cf835a8de7) (w 0x153a37bc3150775 0x112437cc2bd0d7e 0x1bf611282568df7 0x2427d85590985))) (q (q (w 0xf840d384348dff 0x8d40c5470187ba 0x1c161ba83508e07 0x1252119c2330e05) (w 0x15642924703844e 0x1c2623983d68e0f 0x15ea266c4cf0999 0xc541de44cf845a)) (q (w 0x11bc0d084668e17 0x1c3611382508343 0x68623381a1086d 0x95a21bc1270e19) (w 0x106424a4467844e 0x1c3e0e082568e1b 0x22388c31b0775 0x155a261c4c50986))))) (q (q (q (q (w 0xb5c24944c585e6 0x1bfe37f817e8e27 0x5fa38ac315053d 0x11cc1ea44fb89f6) (w 0x149629282bc8e2f 0x7d238cc05901d5 0x49c1dd41a38346 0x1c7621883de8e37)) (q (w 0x2238fc4770961 0x39225ec4bf097a 0x1c8606184bf814a 0x6e4224823d0989) (w 0x3aa262c4ad0962 0x1840754723815e 0x1c9e09383b88e4b 0x942387c70f08d5))) (q (q (w 0x72412b47298476 0x1cb637981ea8e57 0x1cbe056822703d5 0x1cba271c55b09c5) (w 0x89c1c086f38de6 0x1cc605680e48e5f 0xee2375c4810dd5 0xe7c3044733873e)) (q (w 0xd0c37a47358bf2 0x1ce603980928e6f 0x125239dc12b01e9 0xd7a39ec419045e) (w 0x1afc2a1473f8186 0x76439c46bf857a 0x1d0613383528e73 0x95a3a1c1190b59)))) (q (q (q (w 0x9423a2c22d0232 0x11ec1eb4747822a 0xd7c23c83ea8e93 0x1d3604080928e97) (w 0xfb23a7c43b0959 0x111c36b4751879a 0x11e41f74753888a 0x1d5e21d83ec8eab)) (q (w 0x7da3acc47307d5 0x1204256475b817a 0x183430d86b08ebb 0x1d7e20884948d63) (w 0x1d8607a803101e1 0x127a040c081037d 0x99c1ec41bf8722 0x1276213849c8ec7))) (q (q (w 0x1d723b2c0bd069d 0x133400447678876 0x1da62408492899b 0x7da3b5c28707e1) (w 0x10ec22f476d82a2 0x68c0fb476f8632 0x56411d81fc8347 0x1dce21d845c8ee3)) (q (w 0xa1c3bac3cd07dd 0x1de61c8834c8eef 0x16c23bdc481095d 0x145a3bec68d045a) (w 0x113a383c2bd0e0e 0x99414b444f881a 0x9fe131827e852f 0x10ca0b0c13f02c1)))))) (q (q (q (q (q (w 0x102c21a44338816 0x55609e8154886b 0x55a0a9c13d02a5 0x100c2124157827a) (w 0x108e2018422884b 0x56a210c4030841 0x4e40f0415b826e 0xd1e12f834683c3)) (q (w 0xa4a137c25b04dd 0x974148429384ba 0x112e202844a8523 0x1122136c25b04d9) (w 0x4d40a34449880a 0x1ad62f786b4828f 0xbba01cc2c90071 0x10143a942ef874a))) (q (q (w 0x132626480088ea7 0x22260c4c10011 0x13dc0bf4009898e 0x13de27c817e898f) (w 0x7820bfc4fd02fd 0x148415e41e18a1a 0x13f629182bc89f3 0xaf2286c5270579)) (q (w 0x14ac15e45218a52 0xd1e29b8346857b 0x13e2263c55b098d 0x157429d44f98ab6) (w 0x13062ae84c08a47 0x13f227bc55d09ed 0x156427744fd8aba 0x145e2ac851689df)))) (q (q (q (w 0x14c20f0c55903c1 0x154c00445278aa6 0x5fe2a9817e8013 0x1352286c5530a19) (w 0x151c27244d58a8e 0x14662a3851889cb 0x14ca28ec5470a39 0x151c29f45298a8e)) (q (w 0x13262a384c88a57 0x1442290c5470a41 0x144c27345118a26 0x13d628984f489cf) (w 0x142a26dc51309b5 0x18f400d450b8a26 0xb16162801a8a27 0x6a131c2630035))) (q (q (w 0x18ec00d45318b8e 0x96612c801a8a67 0x6a132c2650035 0xb2400d42c18582) (w 0x14de2fa801a8593 0x6a29dc6310035 0x191400d453f8c4a 0x154e324801a8a8f)) (q (w 0x6a2acc6410035 0x18d400d455b8c52 0x161e2c3801a8abb 0x6a2e3c62d0035) (w 0x15a400d45f58c1a 0x6e2d3801a8ad3 0xb2a00cc0190595 0x3c16545a78b96))))) (q (q (q (q (w 0x5600a82ca801f 0x144a165c5e30b4d 0x4cc29845138bc6 0x14ce2f085328a63) (w 0x14da12cc5c904b1 0x176429d45378b7e 0x14fe2e7853e8a77 0x154a2a3c5eb0a8d)) (q (w 0x179c2ac45538bde 0x156e2e9855a8ab3 0x161a2aec5dd0ab9 0x17542e345878afe) (w 0x171e2e185f48b4f 0x6a2b1c5630ad1 0xb0c01c401b8b3e 0x15a623d81ec8073))) (q (q (w 0x172e11282270b71 0x178e0ef81dd0dfd 0xcdc1f982750561 0x68c01981548beb) (w 0x9e4158460d83ee 0x98a312c3f3066e 0x7da314c0d5019e 0x6ac24f462d829e)) (q (w 0x2ec29b44338866 0xfe41574631816a 0xb5c36b4635866e 0xf5c1ec84030326) (w 0x183c14386168c77 0xd1414484c28c7b 0x185a320c35d06c2 0x952322c61d0876)))) (q (q (q (w 0x99415646498392 0x1bfe06780d50c52 0x168a3bfc14d03ed 0x126a3c0c227045a) (w 0x33c2e344338866 0x49c385478381aa 0x1e1601b81f28e17 0x1e1e1eb84730925)) (q (w 0xaf2372c39b0dc9 0x3aa3c4c3090622 0x1b3c230478b8156 0x2426f46cf877a) (w 0x152c21240cb8196 0xe6c1dc478d8a42 0x1e4600484d88f1f 0xac23c7c3790f1d))) (q (q (w 0xa5415447938692 0x1e5e1c986c48f2b 0xfaa3ccc0a70991 0x154a3cdc3cd0876) (w 0x1e7634d800f002a 0x1e7e201840508b5 0xf523d0c2f108b5 0x18bc32187a38822)) (q (w 0x1a523d2c25b04c2 0x1e9e2018409092a 0xd323d4c4810ebd 0x102424947ab814a) (w 0x1ebe24284968f5b 0x1ec60d881b3095d 0x1ece0d881b30965 0x108a3dac0a501d5))))))) (q (q (q (q (q (q (w 0x1ede20184f90a92 0x131c28147b98326 0x14b627c852c8a07 0x64c21147bb863e) (w 0x20612280808f7b 0x1eb23dfc40707ad 0x64424c47ad8806 0x1f0610f87ae8323)) (q (w 0x2ca1e8c3d108fd 0x11c1f747918f22 0x6cc0d787508f87 0x1f1e1e683d68f8b) (w 0x1f2617582f107d5 0xf623e1c0450f85 0x130c28347cb8056 0x1f36167826c8a0f))) (q (q (w 0x14923e7c3cd07a9 0xad418f47d1860a 0xb641ed42b58572 0x29c1c347d385aa) (w 0x149428684c30a7a 0x1ef4179854c8fab 0x101425647bd8806 0x122425847d78812)) (q (w 0xb641ea47d9847a 0x1f761e687c28fb7 0x12b23efc40f0935 0x1f861d083bb05d2) (w 0x9423dfc4030f7d 0x12341e847e3847a 0x123638b849487a3 0xa923f2c03b04c5)))) (q (q (q (w 0x2dc29d47e7862e 0x6400a853a8fd3 0x64c0c847eb801e 0x1fb6133834a8323) (w 0x1f923f7c0bf0a8d 0x1f404547e5827a 0x22e24484ae80fb 0x152e290854b0841)) (q (w 0x9523f1c21f0fc5 0x542ad47f1847e 0x1fce3328019001e 0x1b5a3fac50f0481) (w 0x9ac15047f78fb2 0x1fee1e683d88ff3 0xe523fec2d30925 0xe041dc47ff858e))) (q (q (w 0x200e007827e9003 0x20161d0839b0a41 0x1e72403c3050775 0xef23cec69b0032) (w 0x4f40f948098626 0x203605f801a9017 0x2032407c4830925 0x2dc1a7480d816e)) (q (w 0x1e163c281f49023 0x17f23f3c0630fcd 0x174074481383fe 0x205e3e28254902b) (w 0x2066134841d07a9 0xeea40dc285053d 0x140c0e547c98f92 0xba417283ea8a07))))) (q (q (q (q (w 0xf523e4c7c9103b 0x112a40fc25b04c2 0xa7c31148218a9e 0x95a411c25d04b6) (w 0x11d424b4825838a 0x20a626f80c8904f 0x244049802f00f5 0x20ae06181fc805f)) (q (w 0xb8403d482d82b2 0x23c049819f006a 0x1ee25a849a806b 0x1232047c4270935) (w 0x1182049c2270822 0xa141f5419f8636 0x68c0aa4285887a 0xb863aa86a282ab))) (q (q (w 0x8ec06181fd02b2 0xa1c35387558d56 0x20c6181846c905f 0x1332419c4410959) (w 0xaf432080c5018e 0xbbc17a48358a4a 0xbd6220828305df 0xee241bc2750695)) (q (w 0x95a41cc3770732 0x1c520c8c22b0322 0xf0a38ac25b04ba 0xcf41e3483b825e) (w 0x97439f483d896a 0x97437a473f84be 0x9741af483f84be 0x164150484184be)))) (q (q (q (w 0x44e17d81129087 0x96e12d825d0541 0x3ca17dc275069d 0x9d41f2484580ee) (w 0x21261128250908f 0x3be095807301dd 0x7a2425c83f0c55 0x9741ad484d844e)) (q (w 0xe5c1e0484f84be 0x214e1d783c090a3 0xac242ac0a503d5 0x4641284857864a) (w 0x208a42dc22d10b3 0x1ed41a648238606 0x208e19b88228f6b 0x95a42ec27506a5))) (q (q (w 0x1bc312485f823a 0x21861d783c28c4b 0xfaa386c22b0e19 0x117a431c26104ba) (w 0x218a18cc1c90632 0x1dc30648638876 0x18dc2e285028c1b 0x3ac37683bc8a07)) (q (w 0x1bb609082508b8b 0x2196034806d04b1 0xac2433c0bb01e5 0x80c2f94869866e) (w 0x97437a864690d7 0x188a436c62704be 0x21b4315486f84b6 0x21ac39f86b890db)))))) (q (q (q (q (q (w 0x17ca39fc86d0c4e 0x4b407880b510ca 0x219639f886b10da 0x33c12c806f10dd) (w 0x1cfc02c88650096 0x219605a82fa8e7f 0xd2a435c1b70895 0x4b4078486d8722)) (q (w 0x21c61cb83c290df 0x3ca439c07701e9 0x14a4279460d8c1a 0x21de0ff81f490eb) (w 0x7ca316c1ff0c59 0xd9415e4879829e 0x6dc0ad487b85b2 0x161a43ec3eb07de))) (q (q (w 0x165400780150032 0x220605b80a290ff 0xcbe191832f0029 0x126c0d582130315) (w 0x34c0fe41ab893e 0x178e2f181ea9107 0x1b12442c22f092d 0x65c24c4887871e)) (q (w 0xa42444c22f03d2 0xa1c1f7488b85ca 0x223e06c8530911b 0x223609d81371119) (w 0x1bba3abc7570bb5 0x2fc3bf489186ea 0x176c44685d09127 0x48440048958b9a)))) (q (q (q (w 0x1c1e38387cc9003 0x1d5a44ac3f91129 0x17b42f2813b026e 0x1dfa09bc5bd112a) (w 0x17960ff80b98172 0x1d5e06a80cf0a61 0x7fc446860d0b99 0x2f431685db0ba2)) (q (w 0x173405c87568b9b 0xc40b940b983fe 0x27c0fd888f029a 0x5da018c1ff026e) (w 0x95c07581c100b2 0x29409b859d0232 0x7cc10c80b90afa 0x9140fe40b983fe))) (q (q (w 0x14c20fdc15d026f 0x7f410b815f0142 0x5240fd818b0486 0xc405c803703e2) (w 0xc60ff85df0266 0xdd401bc76306a1 0x4cc11985e90dde 0x86409d81350bbe)) (q (w 0x7f406b888e8173 0x53405c815d048a 0x175c0ff81f503ee 0xc62f680310c5a) (w 0xd7205cc1ff1125 0xc42de41338d82 0x4ee19c82b08063 0x85e20782190941))))) (q (q (q (q (w 0xd1a298c2d7053d 0xe5c3a743478a1a 0x12041cf84ac8afb 0x173610280ee8b7b) (w 0x16722e8c11701d5 0x2943a0459d844a 0x4d42ce81e88baf 0xc609c80310b82)) (q (w 0x1d32051c0ff0145 0xbe41e54135839a 0x73616883868273 0x1bd217cc39f0e4d) (w 0x16763f082e508ea 0x11c22e0c12704ad 0x1612238c42d0666 0x7fc3bf45858e7e))) (q (q (w 0x177e201887a8bb7 0x1e3201cc38d0071 0xafc3ff45e98806 0xc1c1d282f48bdb) (w 0xc4055879885eb 0x1b060a281ec860f 0xd7a393c3390795 0x1cfe1438345018a)) (q (w 0xc40e585030a0d 0x141e14383ea8a07 0x19fc3f54741879a 0x10bc11a84a28e9b) (w 0x1d5e19b83c08947 0xd723b1c04102b5 0x57c0b9477f818a 0x150c1d4478d80d2)))) (q (q (q (w 0x191c34c879989fa 0x1ffe143835e8fd7 0x55605e81550eb5 0x1d7a43dc11f0779) (w 0x108a384c4110e12 0x108e1ec83d5032e 0x5400780190ac5 0x4e41e2488d8aea)) (q (w 0x6bc0db845e8273 0x20ce23a8832911f 0x2092449c22b092d 0x105436b48958246) (w 0xc41ec83d705ae 0x121c1d184ac912f 0xe8c1d286d69133 0xb441dc489b8062))) (q (q (w 0xc4262489d8776 0x1d4e0188752898b 0x12f231dc0310c75 0xc400444bd8062) (w 0x130601884c08013 0x130a266c0310999 0xc426444c38062 0x13fe01884fe8993)) (q (w 0x13ea179c03105e5 0xc426344fb8062 0x13de01884f6898f 0x19020bfc03102fd) (w 0xc406546418062 0x1fde01887f68197 0x1f5236bc0310dad 0xc43c847d58062)))))))) (q (q (q (q (q (q (q (w 0x1ef601887bc8f23 0x178a41ac0311069 0x57c0ba40318062 0x143429e45e380d2) (w 0x13fa44fc1cd0a7b 0x13cc0ad48a18992 0x228e04b87c30992 0xa2422484c30aa1)) (q (w 0xa2635186f505da 0x22963dd81c50dad 0x229e32c83170aed 0x22a60d3819b08d5) (w 0x134603284bd09a1 0x22ae0a384c909d5 0x22b627d84ef02b5 0x169a457c31508bd))) (q (q (w 0x19cc00c800f002a 0x22ce26682bc9163 0x22d61828283053d 0x14e627c85390709) (w 0x7a40f580291155 0x12b4173845a9157 0xa0c1ad48b78882 0x130436348b9874a)) (q (w 0x5fe0bf87f48d8f 0x7ca3fac14303d1 0xe6429248bb83fe 0x6cc22448bd873a) (w 0x9dc05d8352917f 0x230e24086ac9183 0x1652462c3810b69 0x14b418e48c781ea)))) (q (q (q (w 0x22641cf83a505a6 0x10ec3b9813308be 0x1b5a464c6390802 0x4941de48cb8832) (w 0x58e0b183de824b 0x2336157833903b5 0x1d6a3d5c7ab03d5 0x8040aa48cf8402)) (q (w 0x234611285b482ab 0x234e03b80d30d71 0x1fd2466c6351199 0x235645687f58446) (w 0x232246bc11d0b69 0x11cc28383eb06b2 0x1a4c21d86ad0966 0x1a240e0857503b2))) (q (q (w 0x70446b82549193 0x220a464c6651192 0x4642da48838406 0x220c46cc59511af) (w 0x236e0e082570476 0x7fc0fa872103f9 0x86412488d10c36 0x8ec441859511b6)) (q (w 0xf5a390c69b1192 0x93a0cac1950332 0x1aa435148c9844e 0x1c6e1cf871a91a3) (w 0x180a46dc12704a9 0xa1c17047218e42 0x45409388c685c3 0x20ae11d882a918f))))) (q (q (q (q (w 0x586026816702c1 0x1c84205816902c5 0x1ddc33f860302c7 0x1a2432a872102b2) (w 0xa0446641678cca 0x5840ac81850eea 0x1c840b48167030e 0x180c0b1867f0d12)) (q (w 0x23761798556919b 0x6540dc88df8896 0x114412b82550412 0x6142ba81db0252) (w 0xf340e08401030e 0x19cc3ba875105da 0x180c0b1867f119a 0x61639081590d12))) (q (q (w 0x8341d5835508fd 0x1b5c1298543041e 0x1b3c1b2821909fa 0x18e420083bd0776) (w 0x1d4421f82ed0382 0x104c20a82af0606 0x99c3d1869707aa 0x61c0b08167055a)) (q (w 0x233433987750502 0x1a4c390815902d2 0x19fc1e6818503b2 0x616344860302c6) (w 0x231c09380d30b29 0x5844668673030a 0x1c843018165030e 0x1edc10f825282cb)))) (q (q (q (w 0xd9416c84ab0ea6 0xf541de83bb032e 0xabc133830307b2 0x70431c8129055a) (w 0xf340b3818702c2 0x15d43ba8281088a 0x1d4421d869303b2 0x19fc390815902d2)) (q (w 0x180c344816502c6 0x5a431a867282d3 0x1dd421d82810d26 0x58c33f81650ea2) (w 0x5840ac81670c06 0x58634481870e42 0x1b5a0b1c14103d1 0x120424a4165887e))) (q (q (w 0x5a626484f282cf 0xddc3a9418590fa 0x76e0a081ee830f 0x230a1d5c2870f35) (w 0x11e428345438476 0x11f435146358d46 0x1c6e18a871a8d9f 0x1c8620a84130dad)) (q (w 0xef23d1c2670e09 0x1bac2da48c5918a 0x20be1cf882e8dd7 0x7a2463c0af0d81) (w 0x111425648cd83ba 0x49c46248e18742 0x122c1d884b8918b 0xa8c143866491c7)))))) (q (q (q (q (q (w 0x15d4031868911cb 0x10342358303067a 0x612473c1610816 0x1cfc151806100ba) (w 0xf3431c8665050e 0xc8443a887c91d3 0x2064031805d053a 0x228a43ac3cd103a)) (q (w 0x1d04150844704d6 0x3ac33282870eee 0xf3431c887501d2 0xe8c1ad48758cfe) (w 0x21d2475c2870686 0x1a2433f88e911ae 0x19cc34d88e707ea 0x131c2a448758d26))) (q (q (w 0x32e0ef80ca91cf 0x180a190c52d0641 0x14b62ca88e310ea 0xc0c19b88c50ce5) (w 0x102c20683f908d6 0x14b4301865502c2 0x15d2296c5950d26 0x49c0918673067a)) (q (w 0x195418188e890eb 0xfd433f868907f2 0x584234846d0c06 0x14b4349840b081a) (w 0xb541de452d8b2a 0x1992462c30d054a 0xc0c1dd88e3873e 0x19541fc88e988d6)))) (q (q (q (w 0x23b60b0840b081a 0x130c135802907b1 0x3a407587dd012e 0xef2477c3cd0c72) (w 0x1f6e18682690fb6 0xee41b386a30cc9 0x17414e887c91e3 0x148429284f311de)) (q (w 0x1f6c47183bb11e2 0x18e420083cd0f92 0xfd447448e3824e 0x584205840d0cfe) (w 0x174260850491d3 0x1a22477c1cb00c2 0x1a6c47688e911c6 0x1a5c25a8673024e))) (q (q (w 0x18c47248e38d26 0x2396181833d0aea 0x19cc1de83750935 0x21d432a868911ca) (w 0x11a423683f90606 0x14b434b860311c6 0x584205840d0d26 0x8f404544698b2a)) (q (w 0xb94419835a8a5b 0x31406384cc9067 0x1214110849490eb 0x121c3a7868891c7) (w 0x1dcc34448e588d2 0x10ec34448e985a6 0x23c6234845f11db 0x1b5a479c2290b69))))) (q (q (q (q (w 0x23c441988f311d2 0x100447288d904ae 0x8f411f84690c72 0x23b425948338d36) (w 0x20cc34d846911cb 0x109616984249067 0xfb2419c8330cc9 0x4cc23980c7115a)) (q (w 0x1f64344843b0e9e 0x1a6c2ca84690802 0x199423481c70386 0x64c22d48339066) (w 0xb4422f48e988be 0x100408c824b0a72 0x92e23485950c72 0x226c16882d908b5))) (q (q (w 0x8f41258257038e 0x18e420084ab047e 0x20cc1d183a508d2 0x235e46b82508497) (w 0x86434d85950496 0x1a5c1c8840b0942 0x2943bc48ed8ce6 0x39404c80fc91e3)) (q (w 0x16d43bc80a50216 0x95c0e384ff09ca 0x100411f823d11b2 0x1a6c1d1859508d2) (w 0x102c25082191066 0x86447688d70722 0x1a5c20583910942 0x26633285950ce6)))) (q (q (q (w 0x20cc332839f0d35 0x50438440998132 0x18b40fb82190cfe 0x26430181ff10ee) (w 0x1ca40fe410b88d2 0x144c061822d02be 0x29405b80e50b6a 0x16540ff810b0172)) (q (w 0x42e46c80990c06 0x105c29c45b58c36 0xe941d186ef092a 0x18e4200869b0902) (w 0x46423486651066 0x16542da8099044e 0x124c168845a8803 0x92c3774469882e))) (q (q (w 0x89c128869b0132 0x10042da80990cca 0x8fc11e84fe8497 0x1a6c37580988803) (w 0x266085861b0496 0x42e21d87590d59 0x180a125c0b50131 0x144a249c0990406)) (q (w 0x1d8407880690496 0x4b4249860301ea 0x92e339809901a6 0x15d2249c18f03d1) (w 0xc0c19d83bb0252 0xfb2289c46b0496 0x10ec3a7857588e6 0x220c0ac86890b2b))))))) (q (q (q (q (q (q (w 0x16d604c824b073e 0xe7c2da823b11c9 0xfe428945b58496 0x5860b0840b081a) (w 0x220c0ac82e10d11 0x1a8c34440998132 0x195404c823b0d52 0xe7c2da869302c2)) (q (w 0x26634d86030496 0x20220b0c1210779 0x135c058424b86fa 0x6e41f6440b897a) (w 0x264332440d836a 0x135e02881108133 0x1002289c1230c91 0xa3c1af45b58452))) (q (q (w 0x11fa301c875099a 0xbb43ae461b86d2 0x18e620f849485db 0x7ba324c45b0d21) (w 0x50c0f74655844a 0x8ac31c46658446 0x19ce19b82a68c73 0x19fe2ca87710dcd)) (q (w 0x12c202bc07f00ad 0xf92104c4890412 0x2332244c42707e6 0x10c40a946898442) (w 0x41c08282508863 0x62e04c818a820f 0x682349c0990e01 0x26411941a18132)))) (q (q (q (w 0x3e04c800e8467 0x6200ac0990029 0x26440140198132 0x6ae04c81aa8d2f) (w 0x1b1a04cc099065d 0x151a197c585012e 0x3c2e3469b819a 0x1c0606c81fc8dd7)) (q (w 0x1d6603b83f910d1 0x1bae00c80150dd5 0xfd40a5842b07c9 0x1dc601f82a28857) (w 0x200e00780190a6d 0x7a2404c7c310f9 0x88c27f483388ee 0x8b42d048698436))) (q (q (w 0x235e06b853a919b 0x158246cc833092d 0x4f40fb48e58246 0x23ce09685ac91db) (w 0x94247ac12b0ac1 0x10441ed48f7843e 0x16e02d80e891f3 0x62a361c0d50d85)) (q (w 0x22ea47dc1cf03aa 0x90c0c548fd829e 0xf3443e48ff848a 0x1aea481c4ed1203) (w 0x5400d49058872 0x11ba483c00f0032 0x200a484c33707f2 0x57c3804803802a))))) (q (q (q (q (w 0x243602c816c9217 0x243e06b80d90b4d 0x12ba488c0d70b0d 0x23fc44149138886) (w 0x22ec0a488fe922b 0x1dc35c49178466 0x8ca48cc53f0b4e 0x65c0f4491b8dc2)) (q (w 0x12bc22a824e923b 0x89c24a873d0802 0x22fc127491f8902 0xca41e34921895e) (w 0x1ec41274923896a 0x249e221845c924b 0x1492494c0690a7d 0xa7a495c15b09de))) (q (q (w 0xfb434342d185a2 0x24b6203840502b2 0x1aea437c0d310dd 0x31c264492f8c7a) (w 0x1c760a5871c9263 0x23a499c3af1245 0xfd41ef4935896a 0x8cc43c4937884e)) (q (w 0x6ee0b981770376 0x151a43cc0690aa5 0x6ea49cc06d00d2 0x249a0ddc14f0dc6) (w 0x464072493b8f62 0x232e20b88ca927b 0x24da26bc05309ad 0x9cc1f2493f829e)))) (q (q (q (w 0x18c15144298852 0x250e0f283d89283 0x249a492c23f1249 0x17407349278386) (w 0x34434d4945818e 0xac417b82968d37 0x1a429d4947855a 0xc7e094831e9293)) (q (w 0x10824a5c04107dd 0x48c39548e791ce 0x25360a186d68e57 0x22ca4a7c4ef1179) (w 0x5b24a8c28f051a 0x1cc48a814b03a6 0x3ec27184e883a7 0x7b4111814681f7))) (q (q (w 0x132420044e383d6 0x67e0e4819e92a7 0x7ba4aac05f0e45 0x4a438849578046) (w 0x1dbe0e4876e8e23 0x1d2a126c24d08c1 0x22b24acc0c7051e 0x24dc2f3495b838e)) (q (w 0x30c33f495d827a 0x694048467f86ba 0xf7421883e0834b 0x9e40a883e08863) (w 0x173c03b86e282a3 0x1b8e239874e84f3 0x6400780150a7d 0x12b411e875292bf)))))) (q (q (q (q (q (w 0xeb440149618962 0x2596191885292c7 0x10024b3c0d301e9 0xb4c2f449698a42) (w 0x25ae0ee86d68bd3 0x8da16ec2dd0865 0xb7424d44338426 0x25b60e1886885bb)) (q (w 0x1b0a0b2c43d02c9 0xfcc21446c38406 0x1e36101878c8853 0x178a238c4b508e1) (w 0x80c46945e38406 0x1ef60c987bc91a7 0x74a363c5850d8d 0x100c46541d38406))) (q (q (w 0x1c8620187209197 0x5924a8c25d12a1 0x1f5c2624165880a 0x225e3df8896898b) (w 0x25be1d6838b0781 0xb824b8c13f0465 0x17a422f497382b2 0xc94226846e8bd3)) (q (w 0x48c03180ea92eb 0x484093857a92ef 0x25ee18a85b692f3 0x25f60e381c305e5) (w 0x1d324bfc23303e9 0xc8c430498192de 0x218606c85528647 0x127a2f2c5e50d69)))) (q (q (q (w 0x86c45549838466 0x1dc32b498582f6 0x31407246578b2e 0x262606380e4930f) (w 0x19940f781450061 0x222c1b3835a9317 0xd72445c51d0a42 0x222c1b3898d818e)) (q (w 0x263e184888b8a42 0x15ea4c8c2250af5 0xcac1e149938242 0x157c08f857a932b) (w 0xa7439b8834823f 0xeea39bc061060a 0x12d433c49978b3a 0x9444b682549333))) (q (q (w 0x8fc489496d8802 0x6f60de818a9227 0x266e1c68393120d 0xdd42d682f90b75) (w 0x267e0e38400933b 0x262a4d0c8691315 0x269611f89a38492 0x92407280c51261)) (q (w 0x13fa124c1eb0d82 0x95a498c21d0452 0x1b6a4cfc251133e 0x1b060a286c104d6) (w 0x21a24d3c02507b1 0x25b64b6899f02f2 0x942033c06700ad 0x7740f549919322))))) (q (q (q (q (w 0x4ee13a813a9353 0x70412381db02dd 0x7bc0c7825683b7 0x2b42d049ab8446) (w 0x26be097883c935b 0xb2c00a801904c5 0xd4213ec27d04f6 0x263c4b646978d2e)) (q (w 0xe7c093889d0fae 0xe7c17c83bb0dee 0x49c128498f824e 0x96c06f88409363) (w 0x1b9411f828884b7 0xc1441a83431132 0xb3c1504289873e 0x205606388149367))) (q (q (w 0x1f5c46282890775 0xa2605780a9073e 0x8da462c86904ad 0xd0c1ae49b5842a) (w 0x161420549b78746 0xeec3c787d08817 0x11dc48947d1913a 0x26ee0e485649373)) (q (w 0x26f605a80bb0b4d 0x23ca4dfc2251315 0x98c43649c1844a 0x5400780190596) (w 0xf2c09c80390666 0x4e625a83910d9a 0xe341a549c3825a 0x271e05a8558938b)))) (q (q (q (w 0xd6a3d5c6b30f55 0xc5c32849c988f2 0x3041a846518ae6 0x273625188fe9397) (w 0x15ba4a2c9450061 0x45425f49cf865a 0x12fe1c886cd0ef2 0x22c61c683931161)) (q (w 0x251208bc1170d5d 0x1abe0f781430d82 0xe424d842d0d2d 0x1a5e4e1859a8937) (w 0x10bc1d689b506e5 0x1b061c8807b093e 0x11b421c87410d1d 0x1e74216807a928b))) (q (q (w 0x126a360c3910d82 0x3aa24dc391017a 0xd4405281f1121a 0x2e40ff815d04fe) (w 0x73c1c882c3093e 0x10b4199894483e3 0x166c08c81f10f3a 0x1a1432d85bb0936)) (q (w 0x7c61c88983039e 0xfe4238896f0f39 0x260c0e781f1066e 0x2b44bb41f18722) (w 0x248c09785bb0af2 0xe4432d8621075e 0x1af2216c9c30b36 0xdb432044718722))))))))) (q (q (q (q (q (q (q (q (w 0x154427e88750c06 0x9a4225854f0aae 0xf5439f86bb04d6 0x166c34783cd050e) (w 0x1a1434c86470cb6 0x73c226846d081e 0xb8c2288983035a 0x10b423885ef0652)) (q (w 0xdb61c889650722 0x127c10a842f046d 0x1ee1c8837300f6 0x214a04fc09f0181) (w 0x11f446a43738652 0x111c226c7dd085b 0x1ddc3a086ab0d46 0xe7c3ec87d70bee))) (q (q (w 0x1124368449b8c12 0x1b5c287854f0fea 0x1ecc182850d09fa 0xeec44e878f04a2) (w 0x1f5c09082250dfa 0x11442fb85a10fb2 0x126c304883f073e 0xef224dc5fd0bf6)) (q (w 0x214e186864186fe 0xf5c14d84790de9 0x95c3de818f07b6 0x260c0d686d71262) (w 0xee418283750a42 0x4843c788530776 0x182439a85a10fb2 0x122c2f985bf0c02)))) (q (q (q (w 0x17dc24d85f108a2 0x24c412b449b8bf6 0x126e24d85fc8deb 0xaf43dd805f0999) (w 0x2b407589871312 0xe7c1dd889d0f1e 0x25164608154921b 0xf343e387c91299)) (q (w 0x8fc3de85ff129b 0x8943c7825104ae 0x1f643eb883f0916 0x26261cf889d08a2) (w 0x262c3de81e50f8d 0x26242d041e584ae 0x26d609085a09313 0x8a444a49899312))) (q (q (w 0x16743dd86d713a3 0x25140d6858113a7 0xee444e83751306 0x1684090878f0776) (w 0xa6422885bf0be2 0xe7c3ec87d7107e 0x17f424d86091312 0x22743c789d28937)) (q (w 0x25161cf87d90776 0x2f406982010c19 0x126e24d85fa8403 0xbe04881a9005d) (w 0x10cc0698215021d 0x78c01781d7046e 0x15ec2b08083093a 0x45409081291336))))) (q (q (q (q (w 0xbe41db83b90606 0xe4c1ba8609073e 0x744017410f811e 0x15841198085065a) (w 0x4a42d1859f1336 0xdd439981150242 0x43c304849d0726 0xbe2fd849b011e)) (q (w 0x1482042c1210b75 0x267c22b808f9132 0x1674302810f84ae 0x1f5c41f83bb113a) (w 0x86430489b5073e 0xdd424f402f805e 0xbc39a89b50772 0x1d3c23a867e805f))) (q (q (w 0x1d3c23a86a283af 0x8de40585c2842b 0x10ec3b9842508bd 0x109605e8350865b) (w 0x17ea219c7df0ee5 0xd5c099402f805e 0x126e21d879b0cfe 0x10040a187490fe9)) (q (w 0x1bf412881b10f7a 0xec1a8449d844a 0x1b4c36e81550eb6 0x1674290849d0be2) (w 0x1f6444e83bb08a2 0x18241cf878f0976 0x17cc1d8802f0916 0xee09085fd0c02)))) (q (q (q (w 0xec1ba87350771 0x16d446d403b8242 0x20d20aac12104ae 0x236a2dac7370f16) (w 0x16d44a2823f0f66 0x1e3c44e83bb0b3a 0x114430487350b3b 0x16d609086010be6)) (q (w 0x2ac075801f0211 0x2ae1888640803f 0xec2c085b50975 0x1fd201dc3b1005e) (w 0xa6c26281430db6 0x1a8c4aa82b48cff 0x21a426285290992 0x8fc24381270446))) (q (q (w 0xd0c1ae80c50dca 0xee01d85a08db7 0x1aea1c3c53d070d 0x1a6229ec43d051a) (w 0xe7c4cb47338fae 0x12b40dc84488e93 0x1ef623a86a90f17 0x3223efc97b0775)) (q (w 0x83423f480b83be 0xa1c3f682a0906b 0x255640483608fdb 0x25ee351828708f2) (w 0x1ccc29084f30bfe 0xee41dd8379060a 0x1cd442980db0b0a 0xe641bc83b88e6b)))))) (q (q (q (q (q (w 0x1cd639a85f69313 0xee44cdc375106d 0x29432a84e093a7 0x12ec24482fb0282) (w 0x1cd44e9839f04ea 0x168401d83b1005e 0x18142da85808077 0x114425d403b8076)) (q (w 0x16841d8802f0076 0xde43c4402f936a 0x259a01dc3bb0772 0x132c064448980ee) (w 0x1aac022834509e6 0xb8617086a312f6 0xd0c27685230399 0x1a3a0e6c6a312f6))) (q (q (w 0x1ccc29284ef12f6 0x227406d85851312 0x2142dd83bb060a 0x12744bd867a8a47) (w 0x1e3c3e8852109de 0x265c3ec87d708a2 0x19fc1ad449d913a 0x7341a184870cf6)) (q (w 0xee444e849d113e 0x1f5c22889970776 0x13bc4708524893b 0x1a8c4bd84750686) (w 0x1f2c19745b58fae 0x1fd4332814308f6 0xd741ad84c5008e 0x1c5a197c343090e)))) (q (q (q (w 0x269433284b10f6e 0x11c14d80c9012e 0x153c3de835d06b6 0xe1c27e84df076e) (w 0x1f5c2c2832f0a1a 0xfc363432f8242 0xd84151826b068a 0xc1414188b51172)) (q (w 0x11442da867b065e 0x1312197c585093a 0x1f4c1ea814308e6 0xb5414f82870cf6) (w 0xacc18683b705b2 0xace22880db065e 0x185c2b980bd0b99 0x153c3de835d0186))) (q (q (w 0x36c2c2878f09fa 0x22744cb87d708a2 0x30c0778650865f 0x1b2444f834306ba) (w 0x227418b85b5065e 0x16144cb83bb0772 0x1b743eb829901b6 0x1b740778572865f)) (q (w 0x4a436482e101a6 0x148c159832f0242 0xace06d802f0916 0x50403b83f902ed) (w 0x16144a687c70ca6 0x1c1a170c20301b6 0x1f1c1ea817d028a 0xf343e487b905c2))))) (q (q (q (q (w 0x70422880db0b0a 0x9440d886850d1e 0x122c4c482250dfa 0x22741dd82b3005e) (w 0x18320bec0850b76 0x188405e865b0bca 0xacc017817d0dba 0x9440d888a482fb)) (q (w 0xb863c782250dfa 0x149c43488250569 0x137426f84cb09ee 0x11fc1f384c4856b) (w 0x32404b809b1356 0xd6c11f8047056a 0x121c372889906ba 0x1f6417083870686))) (q (q (w 0x1f5c22880db0b0a 0x22741dc83bb132e 0xa041e689548137 0x1dc1fc82af0c2e) (w 0x1bd2064c6150c1e 0x23b44bf81ad114a 0x148427780c9017a 0x36c2c2878f0a4a)) (q (w 0x22744cb87d708a2 0x1f6436e83bb0606 0xbc159848b0136 0x30c37040c982fa) (w 0x23b44bf835d0476 0xe1c2d183430dca 0x26c36e80c90d92 0x122c4cb83b9113a)))) (q (q (q (w 0xacc06d8585005e 0x16a204dc17d0fae 0x48410180d310e6 0xacc04d80c9822a) (w 0x25ec345409b805e 0x26240bec52509de 0x1bdc18286910b6e 0x227404d80db0b0a)) (q (w 0x1af430e42b38776 0xd4c31480f2865f 0x1dc36f80f287ab 0xd0c1ae80c30b52) (w 0x36c2c285b3070e 0x16bc3e785b0893b 0xd2c12a826708b2 0x2d400d86c30476))) (q (q (w 0x16dc184849d0176 0xee41ba889d0776 0x1a2c3ee898a893b 0x9443d581b1014a) (w 0x89437e80d301e6 0x1a4432b832f0406 0xcbe06d85850d02 0x80c265c0d301dd)) (q (w 0x80c07944dd8ad6 0x137403b87ab0186 0x12b434c86d689bf 0x2940f5847703ba) (w 0x6c40e3845709be 0x161411286fd04a2 0x1dc39d44df81b6 0x2ec36a85670f06))))))) (q (q (q (q (q (q (w 0x137c36e834d017a 0x262419783090636 0x22741ba82b3093a 0xbc24583bb0772) (w 0x80c017409b8136 0xc2626585608567 0xace01782b30252 0x8ec14085010b75)) (q (w 0x57c36180d500ce 0x2ec05a801b0ac2 0xbc09081290566 0x20c22740678136) (w 0x4ac0398739026a 0x1b44249408388d6 0x9440d888bf0396 0x25ec30b82250dfa))) (q (q (w 0x144427a850b0a9e 0xde439982bd09fa 0xee444e8305062e 0x24fc06d85850776) (w 0x19c017812108a2 0xde4348817c8137 0xee444e86f7060a 0x48406d85850776)) (q (w 0x88c387409b8136 0x1a3c44c84c50872 0x185c399838706d2 0x22741818305039a) (w 0x161424583bb0772 0x24fc21383f501b6 0x25cc2d840d588a2 0x11444ae856103a6)))) (q (q (q (w 0x19c01780d50252 0x57c00d40d58136 0xc240e980bb016a 0x4a42cf86df0ac2) (w 0xbc04d80d50fbe 0xfdc158409b80ce 0x1b0a06ac27500ee 0x14fc11281358e52)) (q (w 0x5f605d80b50daa 0x71429084010cb5 0x89412884dd0616 0x5f4316860f0dfa) (w 0x227406d858506f2 0xee418180d50ca6 0xbc033809b0776 0xeec18180d50b52))) (q (q (w 0x32404d8067005e 0x20a033c02f0136 0x454244408383b2 0x10143a086868137) (w 0x100c20286488193 0x13f40db882082fb 0x32606487410eee 0xa8c14f802504dd)) (q (w 0x1f6c4a787628567 0x1ddc1e6843f0546 0xc1618a82870e82 0x1a3c06483cd0fb5) (w 0xcbe06d858508a2 0xcbc34f83050d1d 0x36c2c286990d0a 0x19c1cc839d073e))))) (q (q (q (q (w 0xacc28b88bc860b 0xef414f82d5065f 0xc5c04185788913 0x1a3c14384890606) (w 0x36c2c283f5084e 0x20e1cf8699079e 0x1a7a18bc2870d1d 0x16140418489062a)) (q (w 0xc5c34c83cf01b6 0x19c0178305073e 0x19c1cf80848107 0x4d42a940838106) (w 0x2ec05a84e1044a 0x34c04d80f30b76 0x20c32d80770406 0x19e0178067073e))) (q (q (w 0x20e22d82d9070d 0x21605780a90999 0x22f41dd829d06c1 0xde43ea409b90a6) (w 0xee444e836105ca 0xc4c32041358776 0x26c0328135117a 0x29c26184c109a6)) (q (w 0x20c1de40658042 0xad4405847e8107 0xd6c11f83e7008e 0xda4372889906ba) (w 0x1614170889f0686 0x265c44e83b90776 0x10ec047409b8fb2 0x265c2da809b12da)))) (q (q (q (w 0x122c2c8889d0b36 0x23e03385930b0a 0xee204dc3f70375 0x161a09ac5b506fe) (w 0x1b840af897f016e 0x2e40ff857f03fa 0x6ec48589108377 0x94a0ddc0b903fe)) (q (w 0x227445287530452 0x12cc35284470776 0x6ec11d86e50d52 0x164c2c287d9026a) (w 0x160c2cd802f0af6 0x19c2c88067011e 0x26c24d858e826b 0x1624388855f00ea))) (q (q (w 0x4d42c881ff042a 0xbc04785830b36 0xd541f5408f80ce 0xe7c2cd409b88f2) (w 0x19c4c98067011e 0xd1405784d080cf 0x213c1ae80e501d2 0x1f52047c361051e)) (q (w 0xd740728343015e 0x4d644e83b9109e 0x73635186b70399 0xd8418580430269) (w 0x23e1dd808f01d2 0x3ac3dd805f12a1 0x4d614680ad1312 0xd0c35b87c9113d)))))) (q (q (q (q (q (w 0xd143c8422988f2 0xd84010804300ca 0x213c07480e506ba 0xfd4213846a8043) (w 0x11fc0e081e50c9e 0x8fc21c83e704ae 0x1f6437288990db6 0xd5c06383030cb6)) (q (w 0x31409a889f06d2 0x2274399884f011e 0xee4245828d0776 0x1c8c0a289a680cb) (w 0x15343e68422853b 0xf3414e84cd0a36 0x109c13a83dc856b 0xad403283f90b5e))) (q (q (w 0x23c0628135018e 0x1ccc427802f039a 0x19c1dc83bb113a 0x31409a85b70916) (w 0xee40e68733011e 0x19c42783bb113a 0x144436840658916 0x115c0e189b103d6)) (q (w 0x1bf411280ad0076 0x1d3c2dd403b8776 0x19401d889f06d2 0x122c11486a506b6) (w 0xee41dd889d109e 0x55201dc0670e66 0x26244a285210f66 0x168c3a4889d109e)))) (q (q (q (w 0x196427889d0b6a 0x1b9c25d82470865 0x1d240328451021e 0xec4399803b0c42) (w 0xdd444e83bb109e 0x3aa01dc0670772 0xeec42787370512 0x8fc2244065913a)) (q (w 0x155444f86e51132 0x263c032888b121a 0x1a1c30b868f0e92 0xeec1dc889d0076) (w 0xee033848b109e 0x21d401185691011 0x19607280eb06b2 0xaf41c384ef015a))) (q (q (w 0x23e1cc839d117a 0xe741de80830156 0x13d403240838732 0x2bc054860280cb) (w 0x1e24041406580ca 0x20e04d80650732 0x31c04480230a05 0x26ac0d8820d03be)) (q (w 0x7bc0f580e501d6 0x1bf411280ad1362 0x26c43583ee8113 0x153c032847906aa) (w 0x16ea032c4fd057a 0xe7c1de80ab86fe 0x2242dd410f8076 0x1a643238065021e))))) (q (q (q (q (w 0xec1cc839d073e 0x1484462406580ce 0x23a044c31108ae 0x1a6424583bd0156) (w 0x20c21f8089073e 0xe741cf848b0d32 0x194033803b0732 0xec1cf86470c42)) (q (w 0x20e4b581ea80cb 0xec1cf80650d1d 0x1b844b881fc8077 0x7fc10c89b10476) (w 0x57c47e853a80cb 0x118c23287c702ea 0x128402c84bb081e 0x2dc0a080eb093e))) (q (q (w 0x19443b81f3014a 0x2261d881ff0172 0xee401083750186 0x19c017848b0e66) (w 0x7e2047c03b03c6 0x128420787c70282 0x43e1fb86f08157 0x242a09ac0d710c1)) (q (w 0x524162815591fe 0x21dc0f9879d016e 0x224032838d0726 0x17bc0ff80b9026a) (w 0x19c017808f073e 0x941ed40898076 0x1674347408f8046 0x127a0e6c7330b62)))) (q (q (q (w 0x1ccc01080c300ca 0xdd40e684510976 0x19c1d8848b0772 0xbc01d808903c6) (w 0x841cf868e8043 0x49c04486330112 0x1e5c00a402180ce 0x271415682f7052e)) (q (w 0xbe13a807701aa 0x178c3c681d502ad 0x19648588d68077 0x128c4c188ff0dc2) (w 0x1fa44bf406783fe 0x2e40ff815d02be 0x12f431b84c68113 0x77c063814709d2))) (q (q (w 0x26ac0f781b103ba 0x95c12881eb01ca 0x3aa0abc225015a 0x2b40ab81cd92ae) (w 0x842fd4157844a 0x8644d686ae841b 0x6dc2f886010be6 0x17dc2fe87410eee)) (q (w 0xe442ff8581093e 0x8a610689c3096a 0x8a4144c3911269 0x25042b24229841a) (w 0x20623780810606 0x8644bb80a50155 0x7040e882570aca 0x46421c81590102)))))))) (q (q (q (q (q (q (q (w 0x260c14387410eee 0x17dc2c085fd0b42 0x12d41c885bf0bfe 0xffc106822908e2) (w 0x2061068391126a 0x12d41b9896f1005 0x7464b7887e8157 0x20419b87970155)) (q (w 0x1822040c20d0722 0x2ae30285fd0f36 0x1dcc22f82d309f9 0x22b40ad81c709da) (w 0x114356823d047e 0x1d2c1f8889908e6 0x182417a843b0a0e 0xa1c2f986010c0a))) (q (q (w 0x24c2106c0810bee 0x8342ff4229860e 0x262c4dc81ea841b 0x168405286d3044a) (w 0x1824055828f069a 0x181430085f30bfa 0x20401085fb0722 0x842fd8391106e)) (q (w 0x144c18e42b5841a 0x148427e84010a5e 0x117422f84150826 0xc8c138896285c3) (w 0xce409782a70786 0xa0444c82e11376 0x14f430480ab0876 0x17cc14c83fd0bfa)))) (q (q (q (w 0x17ec1c886050c02 0x83415a85810042 0x17ec1c888370102 0x1032040c20d0042) (w 0x13c15340ab88f6 0x13842cd404f8562 0x20604085fe841b 0xad63a084ab0d55)) (q (w 0x11fc27681df0981 0xbde20684a902b6 0x116c44784131255 0x220c12281aa860b) (w 0x6ae2ea877702b2 0x57c12b81db04a1 0x2944de81151382 0x1dc46083d501ea))) (q (q (w 0x17540d5864d07f2 0x6ae01080d30406 0x944236811d139d 0x245411d842f03aa) (w 0x1ddc21c815903fa 0x76e10185d50e82 0x1dc192879301e5 0x8940ed864d07f2)) (q (w 0x34c0d588b10b5a 0x1af20d5c0210406 0x19341fc89751162 0x81405e897f039e) (w 0x56448a41db8baa 0x25fc0c081db0eee 0x6ac30980bd040a 0x26f20d5c0210baa))))) (q (q (q (q (w 0x175446083d50076 0xee101807707f2 0x6ae01081ab0cd9 0x1f3c14f82d30f6d) (w 0x1408080f883b7 0x7ac0ad82510422 0x13cc43484e703ba 0x9a429082bd0ea6)) (q (w 0x23441d184a503b6 0x220c48a823b031a 0x1ddc0db844502b2 0x175433882870e82) (w 0x22c41a48856800b 0xfe403b803b01e6 0x122c0f180050c9a 0x2664069820308a2))) (q (q (w 0x16010866d0356 0x184c05e81fb12fd 0x175410180d3000a 0x8ec3a340058042) (w 0x220c07a8613044a 0x56403b82010b5a 0xeac06987510c9a 0x19d410186790876)) (q (w 0x2042c2858d000a 0x742002c0210cda 0xee3cb833712ca 0x3e625a836d03e1) (w 0xad2080c0bf0b0d 0x6ae1e682871012 0x1f74351842d0b05 0x8f415a84ab0376)))) (q (q (q (w 0x111c3bb85930476 0x1ee25a807a83a3 0x24cc1e3833310fd 0x4544c841db896a) (w 0xe440f1807b03b6 0x15fc4e681ba83b7 0x7460e8874083e3 0xee25a83910075)) (q (w 0x744468839703b5 0x7c42c1803b0b12 0x270c2c784b50722 0xee00280810d2e) (w 0x1d8407a80b510f1 0x80c09680d310de 0x166c002808103a3 0x14fc1d5855883b7))) (q (q (w 0x1d8407a80b500d2 0x80c09680d310de 0x2d44a441f191a6 0x34c437876101ea) (w 0x7c60f88203025a 0x22b444b81430b05 0x8ec11e823f0376 0x1dca0ddc5930b0a)) (q (w 0x157c0e48253042e 0xe5c1e18115025e 0xc1418181bb0dce 0x14f43a88899051e) (w 0x164c1c885850f36 0x1dca0ddc43b079a 0xa3c4568721038e 0x1e6c29e87511132)))))) (q (q (q (q (q (w 0x80611f823d0876 0x7c42c781bb0b2d 0x14040803b03b6 0xee0108678800b) (w 0x13b43f680610981 0x1cfc15a81ab0fba 0x15ba0ddc62b0c9a 0x1004434833b112a)) (q (w 0x31414084c90556 0x18ac1ae835b0fba 0xbda0edc23f0ce2 0x12ac3a886bb051e) (w 0x7c61e6862b03b6 0x9dc0f886b70b59 0x6ec1fc801d00e2 0xa3c23b88d4803b))) (q (q (w 0x8f43a886bb095a 0x11341ad4071847e 0xa720f8c3e906c2 0x25426485ad0232) (w 0x2a44c340958c56 0x15bc091829d0992 0x2542d3815f00ae 0x76a02bc90f0c56)) (q (w 0x2bc23e83d904ce 0x10044d087f50286 0xa041fc862b00ae 0x1c40f883ef051e) (w 0xf34338823d047e 0x22b4057866480af 0x1aec04d828f05ee 0x8f41e684ab0ea2)))) (q (q (q (w 0x2dc4bf4095847e 0x243c2d381db8dc2 0x17540ff80b91216 0x15bc09187b48423) (w 0x7402b805900ea 0x18ac33880950376 0x267405689be803b 0x7c41f7828f003a)) (q (w 0x844309809500e2 0x18ac11d823d047e 0x7601083cd0ce2 0x1fd43ee80c51141) (w 0x1f6438f86e9088e 0x46442440578966 0x1c7c46380568377 0x840dd85ac80af))) (q (q (w 0x91448b401d803a 0x8462ea8211042f 0xec108801d0c25 0x1b0200ec0210cda) (w 0x188425a836d03c6 0x1400e85ef01f2 0x1fd44a940f98102 0x9161ae86b3068a)) (q (w 0xf643e382d703c9 0x21a44d0814301ba 0xd5c264847f0802 0xfbc1478245018a) (w 0x1f5c03884a703e2 0x1c611f823d079a 0x12ac04a87410ca5 0xa7405789a483cb))))) (q (q (q (q (w 0x1f5c0f8c0710002 0x213a0f2c3cd03ca 0x794122c82310a2 0xa7403841e588a2) (w 0x1b341cb8115109e 0xf3422881e50eae 0x15e3eb805680e3 0x18c4bb88a301d1)) (q (w 0x86424f41e58246 0x1ec446425384a2 0x20f449183c70666 0xe5c12981150246) (w 0x78c25a839100ae 0x12d4122848b00e2 0x1f740b440718722 0x1ee39f82b50356))) (q (q (w 0x242c37080d70a7d 0x173c0ff80b91306 0x6ae03087f882d3 0x260a03dc28700f6) (w 0xeb40ff82cb0dc2 0x1d5c06186b112ca 0x12d41c884bf0f2e 0x94c0b4860e84a7)) (q (w 0x12d4122823b00f6 0xac150407b8722 0xae031897703ca 0x111c1cb89af0ace) (w 0x18f43a088d10eee 0x5a20f2c3cd0c1e 0x18ea0b4c5cf11fe 0x86410e88bb0282)))) (q (q (q (w 0x158408c825504a2 0xe5c1d189af0056 0x23443bb8447088a 0x128c0b482870e82) (w 0xe4425a824503ca 0x3e4038807b079a 0xae0408005003a 0x95421c81c11211)) (q (w 0x1b341cb81150966 0x1c403d802b0eae 0x20400e84b50722 0x7aa015c00501f2) (w 0x13dc2608223015e 0x25ec063847d09da 0x1c639f86ab0d46 0x31c45682231129))) (q (q (w 0x26bc3a583f10ae2 0xa1c03883970956 0x8f433e84b5048a 0x25944c04071847e) (w 0x12d41c88797066e 0x176405c806680f7 0x1c40dd85ae80cf 0x1ec32780670c2a)) (q (w 0xe4425a80f90056 0x760028081003a 0x9041a1820f1069 0x24261850f0a4a) (w 0x31c14783608013 0x19e1a2877e8057 0x1c614e80af1345 0x1ee0ef80a90491))))))) (q (q (q (q (q (q (w 0x3e6143873f0309 0x1f3a0b4c2110c25 0x132420989a10bae 0x2682004c3cd0012) (w 0x103400480a900f6 0x2634c853d079a 0xa3c1af86b70b75 0x1c4004407b818e)) (q (w 0x10341c8869900f6 0x1a7c002803b079a 0x76c2a94009803a 0x7fc05c890b026a) (w 0x8ec2f780090c42 0x16ea004c0810c8e 0x1c600480050376 0x52403dc1550aa5))) (q (q (w 0x86443b88bb016e 0x2e42dd811904a2 0x1c42f7862103fe 0x1a1400280810012) (w 0x1a4404a81f08013 0xd5417b4071879a 0x1efc3eb828f028a 0x10ec100879b0ea2)) (q (w 0x18fa038c3cd00e2 0x6ec2db409590c6 0x61604a848b00e2 0x1fd417087c51159) (w 0x22c14784770812 0x1e6c1d586ad0ea2 0xe941d181850876 0x84245807100ae)))) (q (q (q (w 0x2dc3bc4057812a 0x7fc05c890b0ab2 0x14ca038c6750c3a 0x2e40fe890b01ae) (w 0x80430c892d03fe 0x254010823b00e2 0x5240aa855880e3 0x86443b88bb016e)) (q (w 0x2e42db811904a2 0x6162f3861d03fe 0x102417087c512b5 0x22643a8808b051e) (w 0x14f43cd83ab0d5a 0x15c03881850876 0x55a02bc0950042 0x15c2d780718232))) (q (q (w 0x1400e80090102 0x85c03281fc8117 0x185440980b90112 0x2402b85d90116) (w 0x160408005003a 0x1ad2004c3f7005d 0x4c407b80f50176 0x166a00ec20300e6)) (q (w 0xee040803b03a2 0x10ec25784730a0d 0x62c05187e480af 0x26f449b871d07ba) (w 0xfd42ea86c30dc2 0x5da032c203084e 0x10ac0a582671086 0x19412188ff11f6))))) (q (q (q (q (w 0x17541fa820301a6 0x74a032c021050e 0xc641f8856f02b2 0xa1c03286750876) (w 0x17542c680090c9a 0xec00280810042 0x21bc3b089c680cb 0x20b41f8408981a6)) (q (w 0x1b0c044843b0e96 0x22611d82870406 0x3c43b080b51231 0x22406982030d86) (w 0x99c43640898476 0xe5c1e18303053e 0x22e1c8828711a2 0x1d8435c80b51251))) (q (q (w 0x22c069820301e2 0x24010812d0112 0x1403282890076 0x106c3b940098102) (w 0x22b427681c709fa 0xfc4022808982b6 0x226414382f50e96 0x22e11f823d0876)) (q (w 0x1ab20a5c391106d 0x162428384730116 0x164c2cb843b0296 0x1403282890012) (w 0x22a004c03b0b0a 0x15c21d8507080e 0xf3c03885ac8077 0x19601081690042)))) (q (q (q (w 0x1d8a045c1dd1309 0xc3c2a282a309e2 0xd0c1f787990752 0xa1c35587ff08f2) (w 0xf3c03885ba8297 0x16da0abc009000a 0x2541e780710076 0x1524123832c82b7)) (q (w 0x5a604584c71156 0x71c111891d0ee5 0x11ec23986ad02d2 0x10ec045808907da) (w 0x138c10580fa82d3 0x77c054809d03d6 0x17a449340038006 0xa9a04ec1790386))) (q (q (w 0x194c181827507ee 0xc04e81690f3e 0x4cc140828d06aa 0x25641e780710e96) (w 0x5a2001c43b1132 0xa341ac809d0fae 0x22207dc43b1132 0x1ab41d28133847e)) (q (w 0xfac23984070dc6 0x31404580fb07e2 0x10ec4ac88990006 0x55c04a815b0b6e) (w 0xa241e7848b00e2 0x24040800500ca 0x10fc21e814a8007 0x1ffc3a5825f080a)))))) (q (q (q (q (w 0x17bc48d408b850e 0x7fc10c82510476 0x30c2dd811911fa 0x8434f86210116) (w 0x183a045c0650512 0x196a07dc85d0c5a 0x1941c8808b106e 0x2dc48585588117)) (q (w 0x8ec05c81ff0c5a 0x16a20a5c1850c3a 0x55e052893d106e 0x16543eb87d90111) (w 0x22641468359013a 0x8f409940898876 0x101c37186ad074a 0x2241f883eb08e6))) (q (q (w 0x256444c80fb02ae 0x2540a5843b0076 0xf3c24580030116 0x1403282890722) (w 0x1572001c0090102 0x3d43b080b500d2 0x80c09680d310de 0x8433785910102)) (q (w 0xc34740058006 0x8fc063898a8013 0x6ec05682250e62 0x1a1c31985b10232) (w 0xc00280090cf6 0x5240aa855c8013 0x8cc4bf88bb016e 0x30c05c81ff03f6)))) (q (q (w 0x23c449e40658bba 0x2430b80650b62 0x84001866f0102 0x1c42d84009800a) (w 0x2400283cf0043 0x29431640898006 0x185c03285b1127a 0x20400280090112)) (q (w 0x4541e140058006 0xc1c39284c88013 0x20604b840a80cb 0x226348831502f9) (w 0x219a045c0bf0ed9 0x10141f5406f80de 0x9d880e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,16979386455),(2,2072663),(4,1013431976714698785),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,80273342496796),(14,1013402835159752830),(15,2213753419977885687813),(16,459422143412084761),(21,463922444504342535),(23,9335097462318154719385),(24,2150098844208105591415719610859524),(26,66800826099900788803485832),(27,990873288660762660),(28,1153060609002791112),(29,4685981958110806876226),(39,1044949476249731207),(43,4685981958110806876222),(45,144128933447737351),(50,1002753497152480338513062150150),(51,51682885181459),(55,905324690440110213),(56,450407795049865241),(61,55616934143431705388679294),(62,5476443726140886613743508215889926),(64,1033125767164584837124),(65,17614096554156082120646062487361650708),(66,15089733919008555704326),(68,131948576776265),(69,125906430894213),(71,59380405968901),(73,563012082606833717),(74,131949919002691),(76,1013429776953188487),(77,495452590235639891),(78,7181492294),(79,810731505945059460),(81,102814404739219),(85,56629077106735),(92,12148088965),(100,20937612818534210775861838628795260994),(101,25994340330651076257693700),(106,1031438677367398553),(119,6789163011584847675537),(124,255045269985431162927821406212),(128,6678405983749633261592),(131,51131451678741),(133,572019281995808830),(135,125907571646628),(137,8191295734861366821014),(139,328778717394550801),(143,684626314707345432),(146,436899746758729745),(154,10134519934),(155,101166815166614),(156,139104395993248),(157,8560320698224447987848),(163,1315106069726666756),(168,1044961021121699973),(169,810742502202318980),(176,53332488618013),(177,90713736257586),(178,279808000370424893023302664236),(179,69827377856572),(191,4649056922773817245740),(195,21104030009139818081447655068085469228),(197,102266259734690),(200,68725651120160),(202,55531914371117),(207,62129655521297),(208,633901471333153050184327495884),(209,101167217877140),(210,62870636653088118829883534),(213,454903699236659205),(222,860289795288826018),(223,140754468741308),(230,2213847997219260760069),(235,6788973838407111000151),(240,1787960941393371154),(260,69825297096763),(262,81922072412184),(266,4685981958111276752969),(276,262463237855234218180017823750),(281,1139514621721690274),(283,103366442377268),(293,563003284902903825),(294,508966136889974817),(300,80273342496835),(301,391853304252145685),(305,887298196832829572),(306,896305396087570564),(310,1459208065542299652),(311,1459221259950268420),(316,8560118005452340666440),(318,125908712800453),(319,1026932878649892996),(322,508963389319012425),(328,12027736546106405347334),(329,12027736550504854511622),(331,13826056326),(345,11953940563712092479558),(350,15053020595190753755202),(352,923326993851793540),(354,932334193106534532),(356,986377388634980484),(357,119860593524899),(360,418877101442646084),(366,9445872508401713119441),(374,572025878461669447),(375,38387453479846891496267846),(377,1842030525603495980),(378,572019280922140745),(380,572010485164728345),(381,15369576596),(387,14942159953224739758086),(388,6789163011584712474640),(399,831929559901757939104627621921),(400,2271892347914856037619194541916176),(401,1013430876330598560),(407,17614299425299583302691257629165535298),(419,262470492332655769768214151186),(441,1153054010859290831),(469,4685981958111746515017),(488,37782953708079925550268453),(490,66497709210290991930605700),(512,1819524075560099884),(518,56631426015279),(528,13429734148748914294828),(530,120959433875609),(532,1085493418036633764),(536,76473118411307575420452996),(538,1135039063399170220),(539,563003283896442905),(549,13503584177088541343790),(551,16040706222),(563,68723033899040),(564,563017031214809165),(582,563009333827764284),(606,1751936540138848260),(608,1769950938648330244),(609,1787965337157812228),(610,38387896282777701094899756),(612,1823994134176776196),(615,83571272818712),(616,21763099804354644795244548),(618,3318031),(619,999908529421893767),(621,3350805),(626,3318043),(631,3252519),(634,3350823),(635,1769972931565568044),(636,14352044320389790793794),(637,1783483730447679532),(638,14499618272979467206722),(639,1819512527466643500),(643,495452590436966473),(645,3350833),(646,14794766178158820032578),(651,3252549),(652,3318085),(654,3318087),(656,14942340130748496445506),(658,14610298737421724516418),(660,3318097),(661,3318109),(662,8523726907),(664,490936345016475718),(665,80273342496875),(667,92368775725188),(668,262472305979671133941301526556),(669,1026900988382969956),(671,900800198816596040),(673,860257356205662311),(675,1134987379439861884),(677,2271899778577775274351287710793772),(681,80273342496894),(684,1080944183911415920),(685,80273342496854),(686,80273342496870),(689,657604719426961424),(698,67627347927078),(702,1004372544080191591),(706,548888),(707,684627416702812184),(723,1008886589873487968),(734,572025879535558743),(736,53330340872217),(738,574464933982412659306904363028),(739,810728206269186100),(741,16911933493),(742,6678482547142590365841),(744,130618134431408136),(749,99517144924293),(751,15053034108739421585474),(758,138553499295951),(762,1085493419378811016),(769,1012666085185398941849200246788),(781,441403896880578610),(786,8892362091551219982469),(792,92369245610118),(794,495452590168531017),(796,68727664844845),(798,900818887359651892),(802,1080962875139153972),(825,8892375602350102462660),(836,68723436593188),(841,9298240004618901356740),(845,1134991228871409788),(849,463922444504809545),(851,69827377741886),(853,463922444504735766),(856,1013432525396541492),(857,51682885394454),(860,1013411081497002120),(861,60480052568134),(862,14765432985),(863,12950091770787864870978),(865,104464947290247),(866,14765629641),(868,84122639171612),(869,120960038019220),(871,463922444504735795),(875,262470492037476332793191841836),(876,103366442524819),(878,12416393268),(885,981897982156111924),(886,53330475188253),(887,69827377725500),(888,127558718398628),(889,4612100382582011830297),(891,508960090515644448),(892,13540387581146570522690),(893,2271904730338006202848682145497134),(894,29140279623709),(895,70125113858433385780805764),(896,104465954029703),(897,68727664902197),(898,13154549853),(900,563012082606768164),(901,508960090381426713),(902,68727664943149),(905,563017029805252677),(906,62128917127235),(908,75318694191124),(909,4685981954812271992857),(915,9445746396615218036881),(917,62126433706001),(918,563000534983155732),(919,563003283292266521),(926,563017031214342189),(927,463918595274121235),(928,495452590638293065),(929,123151745032217),(930,68722698199065),(932,572010484829118496),(933,495452589698629654),(934,1026940575633997924),(935,572024230469492830),(937,314470321470415540720478142508),(938,55614388154938324832272447),(940,8892344063958235553945),(941,101167217803417),(942,69827377872990),(943,563017031214735420),(945,161631296610313),(946,13154820249),(947,572025879736934494),(948,69827377856604),(949,495452589698654246),(951,572019281995833361),(952,360328107061862407),(953,572019282331623472),(954,56631627399206),(955,463926292795432998),(957,69827377872958),(958,16912269373),(960,12080619581),(962,103366442524805),(963,563009333827960868),(965,906210496653181138927253831743),(967,572010485097168925),(970,7674777890300112208007),(971,16980222153),(972,311992929976338370547801489474),(976,508966137896763471),(977,9932873797),(978,138553766846531),(979,16912310332),(980,572025879736918076),(982,8389484636),(983,68725651243067),(984,69827176046639),(989,2271892346101135253292025345753104),(991,7181475876),(992,8389361723),(993,56631425687559),(994,56631627227183),(995,59380540940324),(996,463924644199129120),(999,59380540940356),(1001,55531578957860),(1003,8523702366),(1004,8523595835),(1006,56631627014151),(1008,572024229395554336),(1009,69827377455136),(1010,108312969494662),(1011,436889300592959505),(1013,4649011904371877331020),(1015,9297974246605583335548),(1016,69822209974304),(1017,119860593524822),(1019,2576128491365168170659189658861612),(1021,56631627382820),(1022,563017029805285453),(1023,463918595878494230),(1024,68725987065885),(1025,119860593524904),(1026,122408425186410819356295234),(1027,436900846203641888),(1028,1324114921872998423),(1030,99515802632220),(1031,68726725247067),(1032,13154820243),(1034,391853301903335431),(1035,463926291117498400),(1036,563005485335814217),(1037,463914747386470468),(1038,56631426162767),(1039,7248584771),(1043,68725651431484),(1044,1801453046631383046),(1045,101166210342935),(1047,55615273738274249043009609),(1048,9445818464107209556049),(1049,67623992074276),(1051,15369732297),(1052,563003285842878496),(1053,1013431976714698897),(1055,69825498636355),(1056,5839020054),(1058,7416419872881677353108),(1059,1062977070777835684),(1061,123153825849411),(1062,68723033915428),(1065,436891499951816733),(1066,81917643235378),(1068,34088887230489),(1069,68723637723161),(1070,125908846977172),(1071,32988570296337),(1074,125907571515539),(1077,13503584177088541343783),(1078,16980385988),(1079,123707407409300),(1080,1013430876397371487),(1082,15089828501747556081668),(1083,103366241099924),(1085,436899746758762513),(1086,1324114921872998406),(1088,99516138307731),(1090,563017029805056045),(1091,15101173961),(1092,563000534513369133),(1095,62127776063527),(1096,121504558719036),(1097,68727664771117),(1098,32988368936977),(1100,69826371084375),(1101,2576128491667288936085707345477676),(1102,53332622811168),(1104,262463237744553761983627837444),(1105,255045269210546299798540165124),(1107,9298059812248247607377),(1108,8892402627796626940069),(1109,247607957346947703477347958790),(1110,3910970977696532979718),(1111,508967237542551600),(1113,262470492037476332790507159556),(1115,572024230469533775),(1116,572004986935435337),(1117,103366241099940),(1120,120959769190533),(1121,572025879736934462),(1124,68723637919792),(1125,309519165997544756919495245870),(1126,11275313213),(1127,12148048025),(1128,4685936917166730846270),(1132,563000534983155748),(1133,53330475089945),(1134,1652879341253935148),(1135,311994743918519647700338982956),(1136,572024229798355023),(1137,68726724976693),(1138,79167052021785),(1139,277331515939669825596911108140),(1140,62129789599789),(1141,572013783632502857),(1143,18610672720312785016853349397329739785),(1145,88520954478620),(1146,88520953921552),(1147,68723637968928),(1148,563012082606833700),(1150,125906699329705),(1151,12819202210),(1152,1324114922074324998),(1153,1765467685556633606),(1154,131398552559686),(1155,119860593524764),(1157,104465954054279),(1161,69827176570927),(1166,490925348289396781),(1167,14905541237437054664757),(1168,906210496653181138926179958844),(1170,69827176136751),(1171,69826572550191),(1175,60452932304050584812183604),(1176,1819512527667970077),(1179,1139543212245196964),(1180,9297920205609078169724),(1181,572024230469533743),(1182,15944596504596),(1185,3726683693039764267029),(1187,1044945627622998150),(1189,463924642386616327),(1192,262474421489161483201370275844),(1199,981897982156275784),(1200,314473646016437503046470615084),(1203,101165808427144),(1204,314468809833471633322033012780),(1206,14905541230839514701856),(1211,40133852299281),(1212,10201341985),(1213,1324114921604702281),(1214,1842034377115516977),(1219,391830761445163027),(1220,436899197472735261),(1221,262473816140686350512724017158),(1222,423386199231766535),(1226,8302034753246746378385),(1229,15369576541),(1231,14905541230839514759200),(1236,32989308690452),(1237,29140078297108),(1240,53330475188249),(1241,364833905914200072),(1243,69825095983126),(1246,1008890439170834528),(1249,139104395993241),(1252,54432134520902),(1253,8117450196925415571588),(1256,24740957986833)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2703167,get4 s2703167 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2703167 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x102420187030d29 0x226044865281f7 0x22a2099c7030c31 0x60415f8331089e) (w 0x55620787028297 0x55e1d683890785 0xf0a0adc3af1329 0x1962089c3af0226)) (q (w 0x5a633b86830bea 0x5de40e82e71391 0xb0c1638039067d 0xcdc41b82dc8073) (w 0x4bc1e0838b0072 0x32a01cc38b078a 0x3ac0f5803f00c2 0x142e940cb81ca))) (q (q (w 0xe61d6803882f3 0x12ba0bec0ad0b55 0x87c44d41818aea 0x172c30f41858456) (w 0x8e20ddc2570f02 0x33407fc88101fe 0x7461bb82bc819b 0x3a4020804307dd)) (q (w 0xe0400d41d38fba 0x8b436481f483b7 0xf920f2c1e30432 0x7ac0a0847702aa) (w 0x125a0aac22703de 0x1430841f19336 0x170c36481f883f7 0x4f410c8227045a)))) (q (q (q (w 0xd0c1b2835a8403 0x83e16a82d08417 0x84620884590565 0xe9a10bc2d90a71) (w 0xdd424c421d8d7e 0xfe42ac424186a6 0x7c429d875f0b7e 0x2f42e381eb08ee)) (q (w 0x4c0068017014a 0x60c11c81f883e3 0x90e0028189027a 0x104404987a30931) (w 0x14ec2df83f90bce 0x7c412185c705f6 0x5c00285eb0402 0x9e2049c013001a))) (q (q (w 0x24c14c85bf0406 0x7c609e83de8127 0x93c121c11d0395 0x12ac47b85090a72) (w 0x1fdc3a98521073e 0xeac20f8447088a 0x103c0f8853b0e82 0x1bbc24a820b05b2)) (q (w 0xa1c2f085c90902 0x4c00285eb0402 0x4c2a9800d002e 0x1e62122c00d002e) (w 0x145422582b3062a 0xbc429084f90aaa 0x141c1f7835b036e 0x11d42408483041e))))) (q (q (q (q (w 0x172424a849908e6 0x142f582870bc2 0x15641fa85368493 0x4b41e1425388a6) (w 0xdd41d983970baa 0x11cc23c849706b6 0x99c14f830307d6 0x804124840f07c6)) (q (w 0x142f585d9027a 0x99c14f8253050e 0x1764124840f07c6 0x17ac1008287027a) (w 0x24c29f8245000a 0x4c00680170bba 0x2447b42498afe 0x3242ea87530802))) (q (q (w 0x82c1d9841f0a42 0x172424b849506ea 0x20643a082010bc2 0x17ac0bb8303079a) (w 0x261cb8287000a 0x94e24084830191 0x82c20f87f70191 0x94c24b84950012)) (q (w 0xa1c2f085c902ee 0x6dc1e688190402 0x142f587410eee 0x4f4102875a8013) (w 0xd7c1a284c084a7 0x262c3b188a309da 0x9402082530b8e 0x114400482a3053e)))) (q (q (q (w 0x1ddc1ff83fb036e 0x9241e783cd0e82 0x14fc1438201048a 0x172400285eb0126) (w 0x4c00680170bc2 0x902004c57f0bba 0x206a049c26707a6 0x342ad4201903a)) (q (w 0x14da120c013002e 0xbac36b410f821e 0x260048240848b 0x90609e83f30de1) (w 0x1d2a124c2310035 0x94e21d88c31056 0x100212ac4ab0bdd 0x17bc2f085c9100a))) (q (q (w 0x22bc22d81c705b2 0x49c37b831504aa 0x1b5a12ac0090e16 0x23dc1be84910f42) (w 0x49c12885e10b92 0x236c0e181c706ca 0x142ad41c78012 0x1bdc38581c70bd6)) (q (w 0xc54009800d002e 0x8da0e3c009024e 0xe042cf42378472 0x71e12a81c684d3) (w 0x17ac20882690931 0x8640fc425582f2 0x29409e85c304aa 0x1e1c3d183da84ab)))))) (q (q (q (q (q (w 0x79c049848c84d3 0x17ac208825504d2 0x203a0f3c0a502f2 0xb7c42e425586ee) (w 0x60c13a83e3086a 0x79c2ec80a5027a 0x5e40e385cf08a2 0x173c09e810e83cf)) (q (w 0x4c00b800d038e 0x150c2f7410f8bb2 0x5c0ff855d03fa 0x9a609f8013001a) (w 0x67c26880c50ab5 0x394075803f011e 0x104400485c9024e 0x5e42f581e7021e))) (q (q (w 0x71c0098017001a 0x43e116859e811f 0x67e0c48183046d 0x8e20e3c3890789) (w 0x79e0c1818902f2 0x24f406182690b7d 0x2f42c380a50036 0x17ac0f3813d03f2)) (q (w 0x4c00b800d02f2 0xd0c1d1898c827b 0x2b405483850992 0x17720bcc52b015e) (w 0x12dc393853f0076 0x1754097837508a2 0x17bc377872b0ac6 0x2411385c9011e)))) (q (q (q (w 0x4f42e380050bd6 0x156c0098017001a 0xee0098017001a 0x50c241838302c9) (w 0x238c3af849908b6 0x23e11884110f8e 0x4f601d82630695 0xb243f980050729)) (q (w 0x4f401d82c1058a 0xfdc047853a82cb 0x1dc15482ad0606 0x21b42a3801b0182) (w 0x98c12c834f02ca 0x14dc0f1895f04ca 0xec16482c1058a 0x5961fb8692811f))) (q (q (w 0xd42047c08f0ab9 0x79e1ba8381101a 0x12640a082191175 0x1d3211bc4110f0e) (w 0xd2c1ba823702ca 0x98c22880050a8e 0xb14164895f0fe6 0x23c2e3803b0582)) (q (w 0x8c4379408f8a6e 0x141a0b2c3750036 0x5944e542378876 0x151c131816583c6) (w 0xb0416287f3000a 0x9a62c3803b0592 0x56411d81ff03f9 0x1ffc1f888c30186))))) (q (q (q (q (w 0xa1c21d874f0136 0x142a38481011e 0xb2416082c50fe6 0x14dc2a9855d0076) (w 0x241a047c2690b8e 0x92424b409b86f6 0x1d942e3813d06ea 0x1fcc002854704c6)) (q (w 0xec16482c1058a 0x58c1f1413d811e 0x126420784110e9a 0x151c131801b0462) (w 0xb0416287f3000a 0x4f423b803b0592 0x58c3b285c682c7 0x58e01d808f04c6))) (q (q (w 0x215401d82630e0a 0xdd424784250b8e 0x23c09e847702c6 0xb043f980050a8e) (w 0xec1648263058a 0x4f623a835e811f 0x130205dc0bb069d 0x103440b41638152)) (q (w 0x29c4c34249879a 0x18402e80f884d3 0x9e611685ba81f3 0xfbc35d81b711bd) (w 0x13d42ef4289879a 0x64c12b428f90fa 0xbcc2ef41998332 0x17bc05b807a853b)))) (q (q (q (w 0x11ec01b407b83fe 0x21dc10c849706ea 0x11dc350862100f6 0x5240a6866b000a) (w 0x72a01bc1410c42 0x132428280c700b6 0x9440d884ff09ee 0xd943f5405b84ae)) (q (w 0x374359835f05d6 0x2bc02d82ab824e 0x77c0ee81ef11b2 0x1a643048037044e) (w 0x1435081410c8e 0x107c20e847d0cd6 0x19ac00286a10822 0xaae23e82aa806f))) (q (q (w 0x95c12881b102fd 0x236416c82ab0332 0x188411381dd03de 0xdc3428609029e) (w 0x1435081410d32 0x9e424a40378cd6 0x143508477006e 0x3fc43b40378cd6)) (q (w 0x242c03d81350aa6 0x18240ff8149029a 0x46411682510476 0xdc42686210b76) (w 0x19ac00286a10282 0x21dc0668552806f 0x18841068149029a 0xdc2cd866b000a))))))) (q (q (q (q (q (q (w 0x5fc0cc849480f7 0x1ec42681dd08ee 0x95c0d881410d32 0x1a84128823b0d86) (w 0xdc2cd866b000a 0x19ac00286a1045a 0x19e203dc5bb0c12 0x4740908579003a)) (q (w 0x166c03d86090b76 0xb3c137401d806e 0x1ee116885e806f 0xd3205dc2770175) (w 0x4b407b40ff816e 0x9c4497861481ef 0x1baa09ac61704f6 0x302106c3350656))) (q (q (w 0xccc37542798016 0x63c3e342ab8652 0x116a15ac4150ee6 0x1e0442f42bf862a) (w 0x17426142c38b46 0x5842d142c780c2 0xaae1c482aa82c3 0x582168c1270779)) (q (w 0x184c0b0c3750606 0xb7e03f811085bb 0x8342b381c90585 0x187c0b086130712) (w 0xaac16e416183f6 0xaca0b0c1610c3a 0x18f414f420d8a2e 0xb0e3c584b08557)))) (q (q (q (w 0xa7c15280430525 0xf240b083c48527 0xb7640085a282c3 0x6e4104822b0dad) (w 0xb8624084b10eba 0x602008c01104f1 0x74c45041818876 0x58a13cc3cd0f8a)) (q (w 0xb940bb4163815e 0x84c0ce81bc82ef 0x5f60be858a837b 0xb0c10481b911b9) (w 0x12041d188990d4e 0x84e012826c8413 0xd841ad84791011 0xb9600286428587))) (q (q (w 0x179a17bc08f0ab1 0x4642d5403b8076 0xc4600285f8860b 0x1bea13ec27d07b9) (w 0x6cc22a82f106ca 0x1e9c12784b1095e 0x120438182d90916 0x200a189c2270dde)) (q (w 0x40218bc389071e 0xcc41584101816e 0xb4c36b431984e2 0x95c12884990362) (w 0x17420c8c1910f82 0xb6437c4329815a 0x120437784951242 0xbc4240849706ca))))) (q (q (q (q (w 0x26c2195c77b0d4e 0x21ac35d432d821e 0x64c24a433f8eea 0xa7a1a4c22b049e) (w 0xbd4174842104d6 0x14c2135c4050a42 0xbd6107876905a6 0x9ac17487710985)) (q (w 0xd6c1a183450dae 0x226c2a6875d06c2 0x9ae27f82f309f6 0xd4635381b90eb9) (w 0x40201dc2410075 0x1f5c1704101817a 0x6463d681908483 0x59a099c4030265))) (q (q (w 0x8ac44a42e1881e 0xd5e00782f686ab 0xe8c0b389131195 0x125a1acc481074a) (w 0xf5a1aec48306ca 0xbac176435f831e 0x40c08286ee85db 0xba4173875c8207)) (q (w 0xe00185b886c3 0xfc21b4c0050c0d 0xa820dcc1b50372 0x71a01bc2a3006e) (w 0xe2441b41c7875a 0xde62ed869a86db 0x229c1dd839f0d41 0x81442280f70cee)))) (q (q (q (w 0xde42e68577023a 0x68c06640f78b72 0x81407b89390db2 0xe2435e40cd8c0e) (w 0x19a405e80cc81ef 0xe7c3aa88d0819b 0x6540b34205850e 0xe7c1a84195883e)) (q (w 0x149427782c286a3 0x182c30c82f5088a 0xfac1a181fb0c3e 0xa8a161c479050e) (w 0x154427e82c71366 0x1d8a1bcc44b0a9e 0x9402e84c109da 0xde417482010546))) (q (q (w 0xd0c30586190586 0xfbc1f581b7068a 0x20a2012c479050e 0xa1c17a84450a1a) (w 0x6ea100c3450686 0x45419c85670392 0x1ea0b0c1610782 0xa6c1ad41bb8392)) (q (w 0xb0e1ce88068537 0x2162174c19902cd 0x59a1a2c5a30f02 0x187a1bfc6ef042e) (w 0x18440fd839f05ba 0x52c3ac815285bb 0xfcc21482730c4a 0xd6411e80568297)))))) (q (q (q (q (q (w 0x22440b04215842a 0x182c3c082150c1e 0x15f40fd861f0c22 0x187430f84810c2e) (w 0x16f20b0c1fb096e 0x58430942158c8a 0x7ec30f8611042a 0x943e1820082c3)) (q (w 0x186435586a308f2 0x1d8c3bb40258c16 0xf0c18182b30546 0xdd41a28583025a) (w 0x13e437784f30a2a 0xe8c25581850a42 0x18f417a8025072e 0x114430586190c1e))) (q (q (w 0x111c30881fb0c3e 0x2582012c617088a 0x8fc0c982019136 0x18641a28745047a) (w 0x9210ac4810c16 0x18441a58135110e 0x168c11686ef06ea 0x187c0b082dd0c26)) (q (w 0xaac307402583f6 0x1ac41e18303066e 0x4b41a58267004a 0xdec1c182150b06) (w 0x8b4377816706ea 0x58416e86130b46 0x7ec30f86110c2e 0x6441de40258c42)))) (q (q (q (w 0x5861c0822d026b 0x6461be87fd076d 0x12520fdc12102c1 0x8561878417049a) (w 0x1fba126c2d50e25 0x8c42bd4273816e 0xace11087ae8557 0x2f416ec38f0d95)) (q (w 0xd1614a82a6861f 0x7f205cc0b90049 0x7ba025c04d0096 0x8bc0b3804d832e) (w 0x3360668598832f 0x19721acc0050cc1 0x1432f4387800a 0x1fec16b82128713))) (q (q (w 0xdf40c3438b8f8e 0xe9e23b8702830f 0x262a1d4c80512d9 0x8ac17943ab807a) (w 0xe9e1d381ea875f 0x13141e2c28304d5 0x5861ae8160878f 0x104424680930e11)) (q (w 0x2f605e80248127 0xd5a1e4c8cd0c0d 0x8721abc019002a 0xe4c1ab421d890e) (w 0x247424a4393871a 0x46447243d9845e 0x15940dd860487b7 0x251a1efc339066e))))) (q (q (q (q (w 0x135c14b427784ee 0x79e0f3802487c7 0x10021f2c7850049 0x20cc38142e985d2) (w 0x66444d43e7844e 0xe9429c811d0fc6 0xf143fb43e985b2 0x1f642d0811d0332)) (q (w 0x249437782d907d2 0x120401282270e06 0x1594304836301ee 0xcdc19e88030bee) (w 0x18042f983c30666 0x4b409c8607062e 0xf6401240f78bf6 0xbb423e826b0d7a))) (q (q (w 0x25ea199c4811172 0xf1627e86fb09da 0x17cc1e2837b0b41 0x4e430384510c02) (w 0x1e021f8c2cd025a 0xcce19981670d7a 0x1bbc44986a30411 0xccc1e283f10686)) (q (w 0x120422886010be6 0x1a9c11e823f059a 0x4b409c86070eba 0x18c41d585fc8413) (w 0xf24012814b014a 0x8242fb830f05ba 0x182440186a7047e 0x17cc07b8397075a)))) (q (q (q (w 0x4e430383170c02 0x1cb207bc5fb025a 0x4e62d082270702 0x95c0d889ab0105) (w 0xddc1dc408384a2 0x110c3d8845e8297 0xb7600286948413 0xc3e08c80ad1355)) (q (w 0x95c381818f1065 0x92199c2230332 0x7dc01241498292 0x7d60fa802483ef) (w 0x3020fcc1f90049 0x2dc01240c183c6 0x2fe05f8024816f 0x920a6c14d0049))) (q (q (w 0x53c01241ff83fe 0x54e0f18152829f 0x9211ac2350049 0x7cc01243ab8d7a) (w 0xeb63b2802483e7 0x920d1c1a30049 0x203401242338466 0xfc645d8024878b)) (q (w 0x10c21fdc8fd0049 0x54401243fd83c6 0x7960f2802482a3 0x9204fc1e3013d) (w 0x204401240ff81fe 0x101e36c802487ff 0x92099c1e30265 0x78c00841018202)))))))) (q (q (q (q (q (q (q (w 0x22e04580248023 0x920f1c8cf0049 0x9cc01240cd819a 0x36406b855a804b) (w 0xebe10f83ae84e7 0x38a205c89d0fed 0x1e404384c3018e 0x4341b580fc80f3)) (q (w 0x77c27280790212 0xd540f584ff09f6 0x2b408c822d0e8a 0x21e118872c80f3) (w 0x85a071c6ef0199 0x426377816706ba 0x1492086c19306bd 0x2bc06e84c3113a))) (q (q (w 0xd563f086d6842f 0x16841dc839d02c1 0x5862fc85fb0792 0x17b21aec2db0729) (w 0xc4616d83410622 0x15dc2dc831b10f5 0xe4c2fd81390d3a 0xdd418882a9052a)) (q (w 0x2643ca83568273 0x20dc13a836d071e 0x2ec43282f700d6 0xa5619387948133) (w 0xd615480510069 0xdbc1b880d105bd 0xe4c095803506ba 0x1ac0528139052a)))) (q (q (q (w 0x3d40468174806b 0x2340768110811b 0x1441a0836f06e2 0xb6c1ae805300aa) (w 0xbc06a82ad0bda 0xbec1d6803507ee 0x219417b809900d6 0xbe13a88370176)) (q (w 0xac4153806b04c9 0xef408a83e2806b 0x5a404385ac80a3 0xdbc1b8838d00a2) (w 0xf3c0358015055a 0xdd417d80a50532 0xcdc41b82db0606 0x2ec1f98035064a))) (q (q (w 0xeb4017803b10ca 0x1dc1fe405184ea 0x99416482ad072a 0xd416d833700a2) (w 0x20dc05d802f07e6 0x9d401d8865075a 0xe54213827c805f 0x15ec0928560806b)) (q (w 0x15dc194859880a3 0x15bc194858c80a7 0x47c1de40558b5a 0x14c017872f00d7) (w 0x1540288059005e 0xcec1928035071a 0x16418182db066e 0xbc13a82ad054e))))) (q (q (q (q (w 0xa5a028c37507e6 0x14400280538bda 0x46c2e240558762 0x1540be85ab0b16) (w 0xdd41f9802f04ea 0x21e1c8838680ab 0x154043805300a1 0x11bc1df811080a7)) (q (w 0x5ac17e830105fe 0x27c0a980a10032 0xbec01981a70182 0xbc13a83e107ba) (w 0xe3c1b6833707e6 0xce02880530bea 0xbc019801105f5 0xd12008c2750696))) (q (q (w 0xd2019c015064a 0xb14153834b066e 0xfcc01d82650582 0xd613a801107fe) (w 0xd40198331009d 0xfcc008815104ea 0xd6035858c8067 0x53c01a82d10bf5)) (q (w 0x13c181833b0de2 0xdb4164834b06ea 0x441ff81510066 0xfcc01782750076) (w 0xce0c882408023 0x181a01ac227074d 0x168409085f302c2 0xec430383810bf6)))) (q (q (q (w 0x59c0cc829c809f 0x16841e48119092e 0x120424585f30c02 0xf2442c823d047e) (w 0xda424583a50b42 0x14e174825080a3 0x8b440a80650c12 0x19c2f986010232)) (q (w 0x44c07b405586d2 0x8ec1ba80d3025a 0x17ec1b486a70dde 0x160411688010c12) (w 0x16842fb836900aa 0xf24377860880ab 0x14097815b06ea 0x25a2035c5f906d2))) (q (q (w 0x1824377838306f6 0x47403d8251038a 0xb8c2f986010792 0x17e41b480050b42) (w 0x7a035c06b0aca 0x7143f1805b01fa 0x9a4029825709ca 0x4b409785810aca)) (q (w 0x17cc300836302ae 0xf242d0845106d2 0x200a00fc5f9000a 0x1ac18b801f0d8a) (w 0x3dc2c0401f866e 0x168403583b10232 0x159200fc01f0bf2 0x59c492833d07d2)))))) (q (q (q (q (q (w 0x125c2c0812d0786 0x1541cb83a300a2 0x180424083c9003e 0xda400283b10be6) (w 0x182403583170bf2 0xe5c3b385fe803f 0x1430484b70782 0x1ac00f8605062e)) (q (w 0x1682028c5f906d2 0x17e41b4805107be 0xa0c01188b280a3 0xd2c133829f054a) (w 0x7ac1c1837b03be 0x168401e872d03de 0x2944668631017a 0xc0c18b85f30c02))) (q (q (w 0x71a011c317069a 0xcd40978357096e 0xd3405289770aca 0xc5c00280230b02) (w 0x17dc1b4801f00d6 0xf2a011c5f900a2 0x1ac18b8131096e 0x6ec2b280050046)) (q (w 0x18142fc83690b42 0x267c3044055803e 0xe5c033881500ca 0x20ec08c85f30c02) (w 0x6ec2b280550b02 0x17dc01185a10792 0xc5c00f860500a2 0x17e41b4800500d6)))) (q (q (q (w 0x8e24083c6803f 0x17ec002804f0b41 0x1f8c1aa401f803e 0x95c1be83770326) (w 0x1bbc3818127124a 0x52a027c481044e 0x11ec4a140518736 0x7ec173880080ab)) (q (w 0xe0424b8483077a 0x7e00f85f880b7 0x26a2032c0491159 0x223c2ba406b8436) (w 0x15d203dc43b0412 0x1dea043c7b1035e 0x11dc444408d888e 0x27e20086ec8133))) (q (q (w 0x11a4296823f1135 0x1c3421d88c30ece 0x16142c880a18902 0x21c205dc59b0b26) (w 0xdec2c68961025e 0x161419d857b0702 0x802060c3750902 0x120408e837b0fc6)) (q (w 0x1074060855f0af6 0x133c0718167124a 0x442c783cd032a 0x166424085930b0a) (w 0x142c0e540c18b22 0x64c4b083a50bbe 0x1494190820c81a3 0x11141d282ee81ab))))) (q (q (q (q (w 0x18e420040e386c2 0x34406a824f01db 0x38c2908053023a 0x59c492820b0702) (w 0xbd42bd822d0dde 0x16140608589050e 0x16442cb84810b26 0x166c2cc80bb0b32)) (q (w 0x133c24b40bb800a 0x90c29c40c18902 0xb642ef83b50a16 0x133c1288167049e) (w 0xd2422280c106ca 0x1614353877b088e 0x346240823b0b26 0x164c2c284cf0655))) (q (q (w 0x1642068c23b01a2 0x8ec068877b0876 0x3de1fd801e81a3 0x1fc2068c0d10b35) (w 0xaf402983af0f62 0x4a412580510a42 0x53c00f40538902 0x1a6034801e81fb)) (q (w 0x872088c173003d 0x223c25788db05a6 0x22b40da81c3124e 0xc2024c2eb0092) (w 0xfc128830f0362 0x89407580e504ae 0xa40404113815a 0x25e43a1858c8053)))) (q (q (q (w 0x1b7405e886e8103 0x3be077801e8237 0x16b408e856f0dba 0x46e05e811b01a6) (w 0x4a40908309003d 0x46e36e811b017a 0x69205dc0bb0b15 0x4c47f81f30336)) (q (w 0x14b4024411f80fe 0x15c08581810966 0xce42db85a90876 0x1262d985a5067a) (w 0x47c0ce81a90121 0x16ec2d8807f0092 0x20408a811907b6 0x4c47f818d0476))) (q (q (w 0x12608d80bb0236 0x12402bc90b003d 0x35c05c801a8093 0x6c051823880ff) (w 0xf1405c81a303ea 0x124245801f00fe 0x142d540498232 0x464024807f8b72)) (q (w 0x1f3a024c11b0176 0x7a048c41d049a 0x12602480a383fe 0x1f6413582870045) (w 0x226c08c87e28047 0x249401183a50212 0xec4087863902ce 0x14cc04780090902))))))) (q (q (q (q (q (q (w 0x151c29d82cd04b2 0x9c413d853f000a 0x98c2f782630ab6 0x2e61fa801e8047) (w 0x1e41f840bb85ee 0x1f8c2b1801b0472 0x9642998115025e 0x156c0c481830fca)) (q (w 0x1e6131848b0012 0x1e40ab83230595 0x7c3778375124a 0xbdc13f83370902) (w 0x8e0118263021e 0x154c01180050bd5 0x7c2011c2630ab6 0x151c08780bb05c2))) (q (q (w 0x8c2ad8263000a 0x98a011c2630bde 0x1443fb40798012 0x17bc240839f0fc2) (w 0x12340c981b1083a 0x49c087832d0b82 0x96429980050a8e 0x1e429d826304ce)) (q (w 0x1462ad80230b4e 0x98c00480ad0035 0x8640ed849880f3 0x294207807903f2) (w 0x1e63f280230b4e 0xbdc03c80b903e1 0x1c6203cc26300a2 0xfd40ec8171024e)))) (q (q (q (w 0x1f9c2b1813f003e 0x14fc3f2826705ee 0x169c02882630076 0x98c03c80090046) (w 0x17ac49b801e8047 0x98c3f282f70046 0x142a3402380a2 0xfe400f403b8ab6)) (q (w 0x89408c80ca80a3 0x2ee204813280f3 0x792065c40311cd 0x101437d40d7844e) (w 0x42e201854a8213 0x26a043c1b3010d 0x1204492409b86c6 0x38e14680e2821f))) (q (q (w 0x74a08dc4170421 0x75400f411f879a 0x4a60a4801e824b 0x7a097c3f7003d) (w 0x1cc00f4133839e 0x1d603a801e80e7 0x7a03bc077003d 0x53400f406d80da)) (q (w 0x4fe101801e8273 0x7a0a4c15d003d 0x5bc00f414b82be 0x53e0b6801e829b) (w 0xde200fc175003d 0x3f41f04151880a 0x1dc02882ac82a7 0x56e05c83e082af))))) (q (q (q (q (w 0xd3a0aec40f07cd 0xe741cc81fb078a 0x79c12c81270772 0x57e2d380230076) (w 0x56c1ee814102b9 0xec01182f70172 0x4fc417855a82b7 0x57601d855d0aa6)) (q (w 0x20a004c0db0011 0xa9408e855306c2 0x10741e9809b0ac6 0xd4396805900e6) (w 0x34c05286b903de 0x8c4299825910de 0x169c00d803b027e 0x9940ab853f02ba))) (q (q (w 0x2416082c50046 0xeb40ad853b05ee 0x2e40a940098046 0x26e113872c8037) (w 0x161c01181650075 0x180c2ab41538012 0xa1c064833f0686 0x45c05941578e7e)) (q (w 0xaf426c887501ce 0x81447583210a1a 0x28c151881d02ae 0x1cfc40c81ab01f2) (w 0x23c2998259050e 0x161c2ae83cd02a6 0x23e2ad803b0012 0x67c132867302bd)))) (q (q (q (w 0x23c29f80510146 0xec245802305ee 0x156c0a980090b0e 0x8c0a9801b0a76) (w 0x734089400985ee 0x46400dc0ad044a 0x23e32186950047 0x2ce09281330315)) (q (w 0xaba005c00b04ed 0xda089c07700a2 0x142cc41178a36 0x10c02380e68233) (w 0x7040a5801e8087 0x1bfc0798257137a 0x4fc03b85d50016 0x3d403489bc8017))) (q (q (w 0xb3c190401f81e2 0x23cc116800a808f 0x1934028801f022a 0x34c09f83870cee) (w 0x7e07e81e28017 0x19b4085819308ce 0x2cc41840e78c56 0x1d4c02082070546)) (q (w 0x1d0431c89010872 0x10614384810eee 0x10406a811d01cd 0x17541168167081e) (w 0x23ac15e84f50972 0x2c14382f501c6 0x19c431580a10cea 0x42a059c3870cee)))))) (q (q (q (q (q (w 0x1da4449840f0082 0xaf427a80b30a72 0x2c14388eb05ea 0x12e407184810baa) (w 0x19c431580a10cea 0x7da005c3870cee 0x2c337404181fa 0x2ce11089a88017)) (q (w 0x232005c00b0cf1 0x1034122408d847e 0x1d4c25786bb0eba 0xf5a06ac481079a) (w 0xaa073c41f0286 0x5dc0ab411d873e 0x3e440c81ab0546 0x22092c3cd050e))) (q (q (w 0x3e00c8015001e 0x56034806d02a5 0x28c11a812903e5 0x2e005865c8033) (w 0x186a034c97d0579 0x23c2dc406d86ce 0x1daa094c599011f 0x6dc456413382b2)) (q (w 0x7ac055817e8287 0xa0448240ab8166 0x55e090898882a7 0x16da031c06311dd) (w 0x16b20acc63f0036 0x8b402d415b8036 0x34009800880b7 0x48402d400d802e)))) (q (q (q (w 0x70402c814e8027 0x166009857a802f 0x238a02dc0130b51 0x162085c17b0216) (w 0x136c28d40598b0a 0x14403b8318829f 0x57e40286f682bb 0x8ca0b0c02d04dd)) (q (w 0x3447f4165801a 0x5ae00683d482d3 0x52006c00d0379 0x4cc129416d816a) (w 0x1d72099c2870876 0x13220b7c441074a 0x5b44b3405f80be 0x4b609f812d10de))) (q (q (w 0x15da00ac0cf0029 0xbc34140cf8256 0x1cc4b3412b8b32 0xdcc00740738262) (w 0x45e43a8116801f 0xcba098c1b707dd 0xe7406441718766 0x442c740c98732)) (q (w 0xc7c1db40118b12 0x57e429815e82e7 0xe8428e82d50525 0x1bdc4b681758752) (w 0x1c5418a870b0e36 0xa640448159024e 0xea20acc68f024e 0x1c2c37b82bf05b2))))) (q (q (q (q (w 0x6c2db81270876 0xa640448095024e 0x49c00d85ba82f7 0x564044817b0c8e) (w 0x18ac0ad40898532 0x20604480810ce2 0x25b41de839f02e9 0x16144bc83150dee)) (q (w 0x166c2c685930b2e 0x57c2bd40898102 0x23a429684ff12f2 0xc54044843b00f6) (w 0x165c2c9858d0b36 0x1a3203dc0810b0a 0x6c2d5408186b2 0x6e33183050c4e))) (q (q (w 0xbcc17685df0eb9 0x1bbc28c811b08aa 0x1c0c23387e3021e 0x120439e8227123e) (w 0xfac03283ec8113 0x23240e1845500cb 0x7ac20c847b0156 0x46e00281288157)) (q (w 0x114c15241298036 0xe1415d8899058e 0x146429584fb02c2 0x2ec113891f021e) (w 0x1a3c20b84110832 0x7bc20881df00e2 0x89c01a809b03d6 0x1a8a0acc0b30762)))) (q (q (q (w 0x11f414282370fd6 0x7ac20b820b08f6 0xa1c11380350136 0x1ec1d8812902b2) (w 0x142dc409b8036 0x4a600d809b015a 0x22410a81790ddd 0x120412d8227123e)) (q (w 0xec42dd80ad0b66 0x26c09480ad00f6 0x1d7c010407b8036 0x8611381eb08ee) (w 0x226113872b0ac1 0x16da04dc0df022d 0x1ec31f86910046 0x1b5c0dc877a80f7))) (q (q (w 0x23ac17a81970ea6 0x37e059828701c6 0x164208bc07b0b15 0x1614050412980f6) (w 0x4a42cb81190b26 0x1ec2cd811700f6 0x16c4056807880f7 0x45e011807e80f3)) (q (w 0x1e608d863300f1 0xa8208dc34707a1 0xf4c163898b0086 0x7bc27d80cb03be) (w 0xb64087819703d6 0x89c37784810e06 0x10142de86708087 0x2ec027866e8253))))))))) (q (q (q (q (q (q (q (w 0x22e41bf41599096 0xf6406e847d136e 0x10c0bc84010666 0x2ec1898023047a) (w 0x1c0c11386ef05b2 0x5641d886330902 0x1e403d866108a2 0x1cbc2d840438d1e)) (q (w 0xddc08d810a80f3 0x77434488e30566 0xa2c08f80368217 0x13ec28c84c9058e) (w 0x132414580368237 0x100403182790a32 0x94412b823f047a 0x46e08d84fe82b3))) (q (q (w 0x86c08d80870fe1 0x46e0028676810f 0x18d43558445042d 0x27439f839f023a) (w 0xa08ec8eb050e 0xa1c04e802301be 0x21e043815882b7 0x1f1c23e809b0ffd)) (q (w 0x66412b818f03d2 0x2bc39f80870446 0x11a043c287013a 0x1aac15082a3074a) (w 0x21c09180dd01c2 0x1144475815b023a 0xda023c287013a 0x13ac25e851900ba)))) (q (q (q (w 0x1140a1405d89d2 0x11f428383ef0ffe 0x2740a381ed08f6 0x50c1f74045850e) (w 0x7b4117847b0a0e 0x184150802d03de 0x2cc143809d0002 0x8bc02683a6805b)) (q (w 0xb402e8045009b 0x1cfc14380b3024a 0xb40118002805b 0x11c143809d08a2) (w 0xbc40988150805b 0x1ffc3a584790686 0x11639f82870d56 0x31c04d81631205))) (q (q (w 0x11c01680af008a 0x112a016c28708a2 0x13d44568557032e 0xfbc40480b3036e) (w 0xb94420825b0a0e 0xb415b800704c2 0x114400d8287013a 0x1482016c04300f6)) (q (w 0x214c3c78805100e 0x10e112809f0242 0x1f8a022c02d0b21 0xddc3fb86d7076a) (w 0x162a023c48111c2 0x41c1bf405d805a 0x37c29080470802 0xbd447586ef011a))))) (q (q (q (q (w 0x11e113828701c6 0x1ffc413820f02e1 0x1b3a030c2870d56 0x1cb40f5807b82e2) (w 0x1ec46c4087850e 0x25c14380291156 0x26e2c28061010e 0xdf414f82d70931)) (q (w 0x16408c409d861a 0x166a02cc05d005a 0x4642c98585008e 0x11e022805d005a) (w 0x23ac06f810306fd 0x1642cd822701c6 0x17408c80470666 0xb42c98585008a))) (q (q (w 0x39401f80ea805b 0x11e16e8662808b 0x1660028627022e 0x3ac02280c500bd) (w 0x164047404581ca 0x211a02ec07900b3 0x1694027405f825e 0x42a03cc0bb0e5e)) (q (w 0x1a141e684110f92 0xdf40a0840f00be 0xacc34488e30152 0x192c0bf86270166) (w 0x170419981b100f2 0x89c09384370176 0x17e02e8059005a 0xec441f8129009d)))) (q (q (q (w 0x1e61be81d0809f 0x23e1ce81770775 0x21d423c894b01d1 0x1e44a880850c06) (w 0x2a4057837d06ee 0x2644424085811e 0x2ec09380848133 0x97c130847e810b)) (q (w 0x2cc1598485010a 0xccc0d8817f03ba 0x49c21b80bb0b82 0x17402f804f044e) (w 0x31c148404f80b2 0xe8c1a189b706b6 0x14ac02ec3850572 0x247c03884170a3a))) (q (q (w 0x89c37787a902ce 0x2b4010405f8176 0x282010c05f0b76 0x17e22880bb012a) (w 0x16bc03a812f0275 0x1d605280930112 0x89c01a806b0155 0x1d42d440858176)) (q (w 0x21405685ad015a 0x86113802100be 0x16bc189817901d9 0x120405d885d0b4a) (w 0x1bbc0b382d906ea 0x17e2d480a5044e 0xbcc28f854100b9 0x2ec02f806b009a)))))) (q (q (q (q (q (w 0x1bbc0b382d9021e 0x18cc011405d844e 0x17605d805d00bf 0x17405d805f0b75) (w 0x1760168059009e 0xdfc1e6805500d9 0xd4c13385a50b5e 0xdd405d822710ba)) (q (w 0x89c37780e3014a 0xccc2004055815a 0xe8c4db86a701ba 0x154311837f02f2) (w 0xb6407180bb015a 0x15611386ef02ce 0xaec1d1802b0061 0x2544003887c8057))) (q (q (w 0x514276802b0dae 0x13dc065847b03be 0x1ac02681eb03de 0xb64071808d0176) (w 0x15411386ef02ce 0x2b42dd40078042 0x97415b82888057 0x1342dd802300e2)) (q (w 0x1c05d802b00d6 0x13c016802100ba 0x162c003c01b00b2 0x2cc08287e28037) (w 0x164c2c2837b01aa 0x1c0c20e857b000e 0xf3407382270dde 0x4400381190902)))) (q (q (q (w 0x6c2cd8007005a 0xd2008c0070b22 0x862088093014a 0x29417d4023844e) (w 0x8c2c7827502aa 0xb42c480110b2e 0x8e00d80070232 0x4bc2c782ab0041)) (q (w 0x162400885970046 0x6c0038119005a 0x2c4e18668800f 0x2c09680068023) (w 0x3d200dc0070017 0x8600380f102da 0x36c0f4802903d5 0x540104023800e))) (q (q (w 0x16c200ac00712ce 0x36c2c2801b0026 0x1d7c064401b800e 0x36c2c286ab027a) (w 0x22b2010c287000e 0x843e1802303ba 0x1d043bb8819036e 0x89c2d483cd01ce)) (q (w 0x1c06d85850026 0xdc0a780b08043 0xa604b8001007e 0x26c011807b0131) (w 0x18404e80870052 0x1c06d8585050e 0x4c11380210b52 0x3ec00380db0b0a))))) (q (q (q (q (w 0x1c005801b000a 0x8400286a08043 0x20c052816a8043 0x4d41ba837d1182) (w 0x89c00380db0b0a 0xeec18588f48047 0x20e407d8023073a 0x1406d85850026)) (q (w 0x4fc00a811500ee 0x84011c00b000e 0x7240674021800e 0x45400385b90dfa) (w 0x1a82014c0050d3a 0x1972010c0050042 0x84335402b825a 0x1614417805a8043))) (q (q (w 0x2c003813f01b6 0x8c00380210036 0x814005401b800e 0x204003813f0042) (w 0x54c0d040238036 0xc0c028815d0226 0xe7c1dd80290972 0xbc04080210762)) (q (w 0x5408a80db0256 0x1400d80230cb2 0x1c0058007027e 0x4e00985aa8017) (w 0x2c00380db0b0a 0x6e003800b0056 0x71405280ef0ad9 0x48402186fd1356)))) (q (q (q (w 0x36c2c280d30b56 0x1c09f86630042 0x15b2011c00b0c96 0x4403986670ede) (w 0x4fc01080230cba 0x198432580070036 0x2d401d40218016 0x7f403780f30296)) (q (w 0x894128823b01a6 0x5408a80770b56 0x1c010801b027e 0x23ac3a940078016) (w 0x1c00f400b8e82 0x3940a5882a802b 0x864052802504a2 0x12405180f70082))) (q (q (w 0x6e00380150b32 0x1400fc0150b15 0x4bc1f040218036 0x8e00380fd04ea) (w 0x524128882b01c9 0x8640b280a50092 0x8405180f70082 0x7da00dc0070036)) (q (w 0x1da2010c007016e 0x1622012c4170706 0x1c07e81e30046 0x13d44bd81088053) (w 0xd44094807906ee 0x16f40c883b90586 0xae24083b1073e 0x3440fe814b0201))))))) (q (q (q (q (q (q (w 0x1c00d80a30082 0xbc41478494805b 0x1d2c09e8479104e 0x1aac14387ff007a) (w 0x30c2c882190202 0xb405180f70082 0xa42c2801b002a 0xaa00ac007003e)) (q (w 0x32a00fc39f0dee 0x1bbc0b383830332 0x7f411d885a8053 0xb62d4802b81b2) (w 0x534088800d0095 0x36003814b0146 0x19ac461823b0e01 0x3405c86610cce))) (q (q (w 0x84004814b01ee 0x6c051808b01fa 0xac2db402f800e 0x16c409985ba8063) (w 0x3aa01ac0070146 0x28c0248745002e 0xac01a4017800e 0x8c016802f0062)) (q (w 0x3405c801b0296 0x28c04580210012 0x5400380fd01ee 0x5600381f6801b) (w 0x2fa00dc007016d 0x1c0f94021800e 0xae00381648047 0xf92016c00703c1)))) (q (q (q (w 0x1c07f402f800e 0xd600384068063 0x33201bc00703c5 0x1c05e403b800e) (w 0xfe0038138807b 0xeaa020c0070091 0x1c0514043800e 0x1e00380188093)) (q (w 0x6612e826107dd 0xe7c3a481570815 0xd401780088097 0x6c0108008805f) (w 0x8401f80148037 0x52c015802e8043 0x1c0b481fd0292 0x4c33440078092))) (q (q (w 0x1240108273000e 0xea003c65d0c4e 0xee2009c007000a 0x61c005852902e6) (w 0x11140ca81910802 0x1a9c3ae823d080a 0x16bc240839f079a 0x341cf88010b0a)) (q (w 0xe7c40085b08017 0x2e00380130016 0x4e0248149026d 0x55c02589d10f75) (w 0x92444e83bb00fe 0x1a0c0938205011e 0x124172839f000a 0x12402b402f801a))))) (q (q (q (q (w 0x11c0178080806b 0x1eea017c0070016 0xeec00f805306ee 0x212c09487e105f2) (w 0x1c1cf81270322 0x2e017800b0902 0x1a0a00fc8010b5d 0x202017c00d0712)) (q (w 0x2c1cf804903ae 0x954019403b800e 0x7a019c8b70f52 0xca00fc00d073e) (w 0x1204245839f0f4a 0x1c00f800d0822 0x1a005c03b0016 0x19ba00fc00b0236))) (q (q (w 0xe0c1bd86d701c6 0x16b411686ef021e 0x120431c86710c56 0x7c02087e30cda) (w 0x1e00680070016 0xf4003813f10dd 0x7e006858f0017 0x1043f1822d0051)) (q (w 0xbc116810f005e 0x162a014c00d0b5e 0x461d886670022 0x4fc02180d71121) (w 0x4600380110b16 0xe41c88797001d 0x3e0038669096a 0x3a408680a700c5)))) (q (q (q (w 0x198406183cd127a 0x95c0d685ab0026 0x189c0df82190056 0x1c33484b50082) (w 0xa4008800f0c96 0xc401a8008801f 0x84004c23b06ea 0x16ac11682510dde)) (q (w 0x199c00780410092 0x1f8c06a8590801f 0x3041c1837b0082 0x164c24086390af6) (w 0xa42c2800b0232 0x5041c5400b801e 0x8a4011851901d6 0x4602082191262))) (q (q (w 0x141418380450395 0x8f408684f709fe 0xa4007825104ae 0x4407c80ea8027) (w 0x47c1e680130452 0xa400780410492 0xb7417280810006 0xb423f4003801e)) (q (w 0x226c27d834300ce 0x462d985a50dae 0x1e9c00988ad0031 0x38c08f8011045a) (w 0x122c1e68091011a 0x3c3f184810c72 0x24195400f8052 0x1df434386330dde)))))) (q (q (q (q (w 0x122c0208021001e 0xe00580490006 0x92415a852d00c9 0x26001843b079a) (w 0x104331865f0cc2 0x104004400b801a 0x204005802f05ba 0x1bbc1bd80688013)) (q (w 0x5bc1168745004a 0x19f400f85af0fc6 0x2400580030c5e 0x1f2006c00d0082) (w 0x9b41098001004e 0x91c230829b063a 0x146c29a84d50d4e 0xebc27f8479030a))) (q (q (w 0x23e43df83d70fa6 0x8ac10f80070762 0x2420884811276 0x8a000c0030016) (w 0x22dc10c80010282 0x10443b4881f02ce 0x12040018049001a 0x19ac000c0410012)) (q (w 0x1e000859a8007 0x4003801d006d 0x1400086a0800f 0x52c00b40038006) (w 0x54052801b0b76 0xc0008049003a 0xe 0x0)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h20 h27 h28 h32 h44 h52 h58 h59 h64 h78 h79 h91 h96 h106 h108 h122 h123 h188
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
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
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u124 := (R u123 (R u121 (R u91 Z3029 91) 121) 123)
  have u127 := (R u123 (R u121 (R u91 Z3038 91) 121) 123)
  have u115 := (R u123 (R u121 (R u91 Z3040 91) 121) 123)
  have u107 := (R u123 (R u121 (R u91 Z3041 91) 121) 123)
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
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2703167 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u91 Z1423 91),Z2700,(R Z4028 u20 20)⟩,⟨(R u79 Z334 79),Z1765,(R u57 Z3106 57),Z4144⟩,⟨Z672,(R u101 Z1997 101),Z3525,Z672⟩,⟨(R u85 Z1060 85),Z2345,(R Z3922 u20 20),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z37 1),Z1507,Z2776,(R Z4049 u127 127)⟩,⟨(R u65 Z437 65),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R Z3209 u122 122) u125 125),(R Z4167 u127 127)⟩,⟨(R u32 Z793 32),Z2035,Z3661,(R u32 Z793 32)⟩,⟨(R u85 Z1106 85),Z2390,(R (R Z3943 u20 20) u78 78),(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1579 u15 15) u27 27),Z2814,Z4096⟩,⟨(R Z506 u78 78),(R u101 Z1890 101),Z3319,(R Z506 u78 78)⟩,⟨Z883,Z2061,Z3749,Z883⟩,⟨Z1182,(R Z2482 u108 108),Z3983,Z1182⟩⟩,⟨⟨Z156,(R u37 (R u1 Z1678 1) 37),(R (R (R Z2885 u52 52) u64 64) u184 184),(R (R Z4126 u107 107) u115 115)⟩,⟨Z576,(R u101 Z1940 101),Z3428,Z576⟩,⟨(R Z985 u115 115),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3896 u78 78),(R Z985 u115 115)⟩,⟨(R Z1256 u27 27),(R (R Z2591 u113 113) u122 122),Z4007,(R Z1256 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u21 Z1449 21),(R u37 (R u21 Z2720 21) 37),(R (R Z4033 u20 20) u127 127)⟩,⟨Z372,Z1774,(R u57 Z3118 57),(R Z4149 u115 115)⟩,⟨(R Z692 u142 142),Z2019,Z3550,(R Z692 u142 142)⟩,⟨(R u85 Z1069 85),(R u106 Z2356 106),Z3928,(R u85 Z1069 85)⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1514 32),Z2791,(R Z4084 u107 107)⟩,⟨Z462,(R Z1866 u108 108),Z3227,Z462⟩,⟨(R u32 Z797 32),Z2045,Z3668,(R u32 Z797 32)⟩,⟨(R u85 Z1110 85),(R Z2406 u15 15),(R Z3949 u78 78),(R u85 Z1110 85)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1609 32),Z2829,(R Z4102 u127 127)⟩,⟨(R (R Z533 u15 15) u27 27),(R u101 Z1898 101),Z3325,(R (R Z533 u15 15) u27 27)⟩,⟨Z920,(R u106 Z2161 106),Z3810,Z920⟩,⟨(R u32 Z1202 32),(R Z2486 u108 108),Z3991,(R u32 Z1202 32)⟩⟩,⟨⟨Z175,Z1724,Z2907,(R Z4131 u107 107)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u37 Z1961 37),Z3488,(R (R (R Z590 u28 28) u44 44) u140 140)⟩,⟨Z1022,(R u37 Z2284 37),Z3905,Z1022⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),Z2613,Z4013,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1470 u157 157),Z2764,(R Z4040 u107 107)⟩,⟨Z403,Z1788,Z3178,Z4154⟩,⟨(R u79 Z772 79),Z2025,Z3612,(R u79 Z772 79)⟩,⟨(R u21 Z1078 21),(R u106 Z2367 106),(R Z3933 u115 115),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z63 65),Z1519,Z2797,Z4088⟩,⟨(R Z481 u42 42),(R Z1870 u108 108),(R (R (R Z3234 u59 59) u64 64) u191 191),(R Z481 u42 42)⟩,⟨Z821,Z2049,Z3692,Z821⟩,⟨(R u21 Z1131 21),Z2435,(R (R Z3954 u78 78) u115 115),(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),Z2859,(R Z4107 u115 115)⟩,⟨(R u79 Z543 79),(R u37 Z1907 37),Z3351,(R u79 Z543 79)⟩,⟨Z929,(R (R u106 (R Z2168 u105 105) 106) u122 122),Z3821,Z929⟩,⟨Z1218,Z2548,(R Z3997 u107 107),Z1218⟩⟩,⟨⟨Z183,(R u106 Z1749 106),Z2911,Z4135⟩,⟨(R Z614 u108 108),(R u37 Z1972 37),Z3503,(R Z614 u108 108)⟩,⟨Z1038,(R u101 Z2311 101),Z3910,Z1038⟩,⟨Z1331,(R (R (R Z2619 u52 52) u59 59) u179 179),(R Z4017 u20 20),Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1500,Z2768,Z4044⟩,⟨(R u1 Z417 1),Z1818,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4160 u127 127)⟩,⟨(R u32 Z789 32),Z2030,Z3639,(R u32 Z789 32)⟩,⟨(R u21 Z1085 21),Z2383,Z3938,(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z70 65),(R (R Z1550 u78 78) u96 96),Z2806,Z4092⟩,⟨Z499,(R u37 Z1879 37),(R (R (R Z3313 u96 96) u124 124) u127 127),Z499⟩,⟨(R u21 (R u1 Z847 1) 21),Z2055,Z3742,(R u21 (R u1 Z847 1) 21)⟩,⟨(R u21 Z1144 21),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3959 u78 78),(R u21 Z1144 21)⟩⟩,⟨⟨Z141,Z1659,Z2875,Z4112⟩,⟨(R u91 (R u79 Z555 79) 91),(R u37 Z1913 37),Z3417,(R u91 (R u79 Z555 79) 91)⟩,⟨Z936,Z2188,Z3854,Z936⟩,⟨Z1227,(R (R (R Z2565 u52 52) u58 58) u178 178),Z4002,Z1227⟩⟩,⟨⟨Z258,Z1754,(R u57 Z2926 57),(R Z4140 u127 127)⟩,⟨(R (R Z640 u5 5) u15 15),(R u101 Z1986 101),Z3519,(R (R Z640 u5 5) u15 15)⟩,⟨(R u21 Z1044 21),Z2333,(R Z3917 u127 127),(R u21 Z1044 21)⟩,⟨(R (R Z1339 u89 89) u122 122),Z2692,(R (R Z4024 u20 20) u107 107),(R (R Z1339 u89 89) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u91 Z1428 91),(R u37 (R u21 Z2710 21) 37),(R Z4029 u20 20)⟩,⟨(R u79 Z335 79),Z1770,(R u57 Z3111 57),Z4146⟩,⟨Z683,Z2011,Z3545,Z683⟩,⟨(R u85 Z1061 85),Z2349,Z3923,(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z38 1),(R u32 Z1511 32),Z2777,Z4079⟩,⟨(R (R Z455 u89 89) u105 105),(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z3210 u122 122),(R (R Z455 u89 89) u105 105)⟩,⟨(R u32 Z794 32),Z2042,Z3663,(R u32 Z794 32)⟩,⟨(R u85 Z1107 85),Z2394,(R Z3944 u78 78),(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u91 (R u79 Z1591 79) 91),Z2815,Z4099⟩,⟨Z512,(R u101 Z1891 101),Z3321,Z512⟩,⟨Z901,(R u57 Z2076 57),Z3752,Z901⟩,⟨(R u32 Z1191 32),(R Z2483 u108 108),Z3984,(R u32 Z1191 32)⟩⟩,⟨⟨Z159,(R u101 (R u65 Z1692 65) 101),Z2896,(R Z4127 u107 107)⟩,⟨(R (R Z586 u28 28) u140 140),Z1958,Z3441,(R (R Z586 u28 28) u140 140)⟩,⟨Z1016,Z2276,Z3899,Z1016⟩,⟨Z1288,(R (R Z2592 u113 113) u122 122),Z4008,Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1455 21),(R u101 (R u85 Z2736 85) 101),Z4036⟩,⟨(R Z374 u136 136),Z1775,Z3158,(R Z4150 u115 115)⟩,⟨(R Z694 u142 142),Z2020,Z3551,(R Z694 u142 142)⟩,⟨(R u85 (R Z1075 u69 69) 85),Z2358,(R Z3930 u107 107),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u1 Z44 1),(R u32 Z1515 32),Z2792,Z4085⟩,⟨Z470,Z1867,Z3231,Z470⟩,⟨(R u79 Z808 79),Z2046,Z3670,(R u79 Z808 79)⟩,⟨(R u85 Z1111 85),(R Z2408 u15 15),(R (R Z3951 u78 78) u107 107),(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z116 65),(R u32 Z1614 32),Z2830,(R Z4104 u107 107)⟩,⟨(R (R Z538 u15 15) u27 27),(R u101 (R Z1904 u69 69) 101),Z3326,(R (R Z538 u15 15) u27 27)⟩,⟨Z922,(R (R (R u106 (R Z2164 u105 105) 106) u108 108) u122 122),Z3816,Z922⟩,⟨(R Z1205 u20 20),(R Z2487 u108 108),Z3992,(R Z1205 u20 20)⟩⟩,⟨⟨Z176,Z1728,Z2908,(R (R Z4132 u107 107) u127 127)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u37 Z1969 37),Z3495,(R (R (R Z591 u28 28) u44 44) u140 140)⟩,⟨Z1027,(R u37 Z2285 37),Z3906,Z1027⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2615 u52 52) u59 59) u179 179),Z4014,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u85 Z1475 85),Z2765,Z4041⟩,⟨Z404,Z1791,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4155⟩,⟨(R u79 Z775 79),Z2026,Z3613,(R u79 Z775 79)⟩,⟨(R u21 Z1080 21),(R u106 Z2372 106),Z3934,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1533,Z2802,(R Z4089 u115 115)⟩,⟨(R Z484 u42 42),(R u37 Z1873 37),(R (R (R Z3236 u59 59) u64 64) u191 191),(R Z484 u42 42)⟩,⟨Z830,Z2051,Z3694,Z830⟩,⟨(R u21 Z1133 21),Z2437,(R Z3955 u78 78),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2862,Z4108⟩,⟨(R u91 (R u79 Z544 79) 91),(R u37 Z1908 37),Z3352,(R u91 (R u79 Z544 79) 91)⟩,⟨Z930,(R (R (R u106 Z2169 106) u108 108) u122 122),Z3823,Z930⟩,⟨Z1220,Z2560,(R Z3998 u107 107),Z1220⟩⟩,⟨⟨Z184,Z1750,(R u57 Z2923 57),Z4136⟩,⟨(R Z615 u108 108),(R u37 Z1974 37),Z3505,(R Z615 u108 108)⟩,⟨Z1039,(R (R Z2325 u105 105) u125 125),(R Z3911 u115 115),Z1039⟩,⟨(R (R Z1336 u89 89) u122 122),Z2685,(R Z4020 u20 20),(R (R Z1336 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1501 32),Z2769,Z4045⟩,⟨(R u1 Z420 1),Z1819,(R (R Z3205 u122 122) u125 125),(R Z4161 u127 127)⟩,⟨Z790,Z2031,Z3641,Z790⟩,⟨(R u85 Z1103 85),Z2385,(R Z3939 u127 127),(R u85 Z1103 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1553,Z2811,Z4093⟩,⟨(R u106 Z500 106),(R u37 Z1882 37),(R (R (R Z3315 u96 96) u124 124) u127 127),(R u106 Z500 106)⟩,⟨(R u21 (R u1 Z849 1) 21),Z2056,Z3743,(R u21 (R u1 Z849 1) 21)⟩,⟨(R u85 Z1156 85),(R (R (R Z2460 u44 44) u64 64) u176 176),(R (R Z3960 u78 78) u127 127),(R u85 Z1156 85)⟩⟩,⟨⟨Z146,(R u37 (R u1 Z1666 1) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),(R Z4113 u127 127)⟩,⟨Z565,(R u101 Z1933 101),Z3420,Z565⟩,⟨(R (R Z957 u20 20) u27 27),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3866,(R (R Z957 u20 20) u27 27)⟩,⟨(R Z1232 u96 96),(R (R (R Z2567 u52 52) u58 58) u178 178),(R Z4003 u115 115),(R Z1232 u96 96)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u106 Z1755 106),(R u57 Z2927 57),(R Z4141 u115 115)⟩,⟨(R (R Z642 u5 5) u15 15),(R u101 Z1988 101),Z3521,(R (R Z642 u5 5) u15 15)⟩,⟨(R u21 Z1046 21),Z2339,(R Z3918 u78 78),(R u21 Z1046 21)⟩,⟨(R u123 (R u91 Z1387 91) 123),(R (R Z2694 u115 115) u124 124),(R Z4025 u20 20),(R u123 (R u91 Z1387 91) 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1434,(R u37 (R u21 Z2716 21) 37),(R Z4030 u20 20)⟩,⟨(R u79 Z346 79),Z1771,(R u57 Z3112 57),(R Z4147 u127 127)⟩,⟨Z684,Z2016,Z3546,Z684⟩,⟨(R u85 Z1064 85),(R Z2351 u42 42),Z3926,(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z39 1),(R u32 Z1512 32),Z2778,Z4080⟩,⟨Z459,(R (R (R Z1844 u44 44) u52 52) u164 164),Z3225,Z459⟩,⟨Z795,Z2043,Z3665,Z795⟩,⟨(R u85 Z1108 85),Z2399,(R Z3947 u78 78),(R u85 Z1108 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u91 (R u79 Z1596 79) 91),Z2823,Z4100⟩,⟨Z516,(R u101 Z1894 101),Z3322,Z516⟩,⟨Z903,(R u57 Z2080 57),Z3754,Z903⟩,⟨(R u32 Z1196 32),(R Z2484 u108 108),Z3989,(R u32 Z1196 32)⟩⟩,⟨⟨(R Z164 u20 20),(R u101 (R u65 Z1698 65) 101),Z2900,(R Z4128 u107 107)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u37 Z1959 37),Z3447,(R (R (R Z588 u28 28) u44 44) u140 140)⟩,⟨Z1020,(R u37 Z2278 37),(R Z3900 u20 20),Z1020⟩,⟨Z1296,(R Z2593 u122 122),Z4009,Z1296⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1458 21),(R u101 (R u85 Z2742 85) 101),Z4037⟩,⟨Z399,Z1782,Z3166,(R Z4152 u115 115)⟩,⟨(R Z697 u142 142),Z2022,Z3557,(R Z697 u142 142)⟩,⟨Z1076,(R u106 Z2361 106),Z3931,Z1076⟩⟩,⟨⟨(R u1 Z45 1),(R u32 Z1516 32),Z2793,Z4086⟩,⟨Z471,(R Z1868 u108 108),(R (R (R Z3232 u59 59) u64 64) u191 191),Z471⟩,⟨(R u79 Z810 79),Z2047,Z3689,(R u79 Z810 79)⟩,⟨Z1129,(R u79 Z2412 79),(R Z3952 u78 78),Z1129⟩⟩,⟨⟨(R u65 Z117 65),(R u32 Z1620 32),Z2842,Z4105⟩,⟨(R u79 Z539 79),Z1905,Z3327,(R u79 Z539 79)⟩,⟨Z923,(R (R (R u106 (R Z2166 u105 105) 106) u108 108) u122 122),Z3817,Z923⟩,⟨Z1214,(R u57 Z2490 57),Z3993,Z1214⟩⟩,⟨⟨Z181,(R Z1734 u42 42),Z2909,Z4133⟩,⟨Z603,(R u37 Z1970 37),Z3500,Z603⟩,⟨Z1036,(R u37 Z2287 37),(R Z3908 u107 107),Z1036⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2616 u52 52) u59 59) u179 179),(R Z4015 u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u85 Z1481 85),Z2766,Z4042⟩,⟨Z406,Z1798,(R (R (R Z3180 u58 58) u64 64) u190 190),Z4158⟩,⟨Z777,Z2028,Z3632,Z777⟩,⟨(R u21 Z1081 21),(R Z2379 u78 78),Z3935,(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z66 65),Z1544,Z2803,(R Z4090 u115 115)⟩,⟨(R u106 Z489 106),(R u37 Z1875 37),Z3304,(R u106 Z489 106)⟩,⟨(R u21 (R u1 Z836 1) 21),Z2052,Z3696,(R u21 (R u1 Z836 1) 21)⟩,⟨(R u21 Z1140 21),Z2439,(R Z3956 u78 78),(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2863,Z4109⟩,⟨(R u91 Z546 91),(R u37 Z1910 37),Z3388,(R u91 Z546 91)⟩,⟨Z932,Z2181,Z3824,Z932⟩,⟨Z1221,(R (R (R Z2562 u52 52) u58 58) u178 178),Z4000,Z1221⟩⟩,⟨⟨Z186,(R u106 Z1752 106),(R u57 Z2924 57),Z4137⟩,⟨(R Z616 u108 108),(R Z1983 u167 167),Z3506,(R Z616 u108 108)⟩,⟨Z1040,Z2329,Z3913,Z1040⟩,⟨(R (R Z1337 u89 89) u122 122),Z2686,(R Z4021 u20 20),(R (R Z1337 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨Z35,(R u32 Z1503 32),Z2770,Z4046⟩,⟨(R Z429 u137 137),Z1825,(R (R Z3206 u122 122) u125 125),Z4163⟩,⟨(R u32 Z791 32),Z2033,Z3649,(R u32 Z791 32)⟩,⟨(R u85 Z1104 85),Z2387,(R Z3941 u78 78),(R u85 Z1104 85)⟩⟩,⟨⟨Z88,(R u32 Z1557 32),Z2812,Z4094⟩,⟨(R u106 Z501 106),(R u37 (R Z1888 u5 5) 37),Z3317,(R u106 Z501 106)⟩,⟨(R u85 (R u65 Z862 65) 85),Z2057,Z3746,(R u85 (R u65 Z862 65) 85)⟩,⟨(R u85 Z1157 85),(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3981 u20 20),(R u85 Z1157 85)⟩⟩,⟨⟨Z150,(R u37 (R u1 Z1672 1) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),(R Z4124 u107 107)⟩,⟨Z566,(R u101 Z1934 101),Z3424,Z566⟩,⟨(R u91 Z967 91),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3868,(R u91 Z967 91)⟩,⟨(R u57 Z1242 57),(R (R Z2588 u113 113) u122 122),(R Z4004 u115 115),(R u57 Z1242 57)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u106 Z1758 106),(R u57 Z2928 57),Z4142⟩,⟨(R (R Z644 u5 5) u15 15),(R u101 Z1995 101),Z3522,(R (R Z644 u5 5) u15 15)⟩,⟨(R u21 Z1057 21),Z2343,Z3920,(R u21 Z1057 21)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z2695 u115 115) u124 124),(R Z4026 u20 20),(R u91 (R Z1388 u89 89) 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z1447,(R u37 (R u21 Z2719 21) 37),(R Z4032 u20 20)⟩,⟨Z365,Z1773,(R u57 Z3117 57),(R Z4148 u115 115)⟩,⟨Z690,Z2017,Z3547,Z690⟩,⟨(R u85 Z1068 85),(R Z2354 u42 42),Z3927,(R u85 Z1068 85)⟩⟩,⟨⟨(R u1 Z42 1),(R u32 Z1513 32),Z2790,(R Z4083 u107 107)⟩,⟨Z460,(R Z1865 u108 108),Z3226,Z460⟩,⟨(R u32 Z796 32),Z2044,Z3666,(R u32 Z796 32)⟩,⟨(R u85 Z1109 85),(R Z2404 u15 15),(R Z3948 u78 78),(R u85 Z1109 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u32 Z1608 32),Z2824,(R Z4101 u127 127)⟩,⟨Z521,(R u101 Z1895 101),Z3323,Z521⟩,⟨(R Z906 u20 20),(R Z2086 u42 42),Z3756,(R Z906 u20 20)⟩,⟨(R u32 Z1197 32),Z2485,Z3990,(R u32 Z1197 32)⟩⟩,⟨⟨Z173,Z1712,Z2906,(R Z4129 u107 107)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u37 Z1960 37),Z3449,(R (R (R Z589 u28 28) u44 44) u140 140)⟩,⟨Z1021,(R u37 Z2281 37),Z3901,Z1021⟩,⟨Z1305,Z2606,Z4010,Z1305⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1462 21),Z2753,Z4038⟩,⟨Z401,Z1785,Z3168,(R (R Z4153 u115 115) u127 127)⟩,⟨(R u79 Z771 79),Z2023,Z3610,(R u79 Z771 79)⟩,⟨(R u21 Z1077 21),(R u106 Z2366 106),Z3932,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z62 65),Z1518,Z2794,Z4087⟩,⟨Z473,(R Z1869 u108 108),(R (R (R Z3233 u59 59) u64 64) u191 191),Z473⟩,⟨(R u79 Z812 79),Z2048,Z3690,(R u79 Z812 79)⟩,⟨(R u21 Z1130 21),(R u79 Z2417 79),(R Z3953 u78 78),(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R (R Z2858 u115 115) u127 127),Z4106⟩,⟨(R u91 Z541 91),(R u37 Z1906 37),Z3328,(R u91 Z541 91)⟩,⟨Z924,(R (R (R u106 (R Z2167 u105 105) 106) u108 108) u122 122),Z3820,Z924⟩,⟨Z1215,Z2541,Z3994,Z1215⟩⟩,⟨⟨Z182,(R Z1737 u42 42),Z2910,(R Z4134 u115 115)⟩,⟨Z612,(R u37 Z1971 37),Z3501,Z612⟩,⟨Z1037,(R u101 Z2304 101),Z3909,Z1037⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z2618 u52 52) u59 59) u179 179),(R Z4016 u127 127),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1496 u89 89) u125 125),Z2767,(R Z4043 u115 115)⟩,⟨(R u1 Z408 1),(R (R Z1817 u107 107) u115 115),(R (R (R Z3181 u58 58) u64 64) u190 190),Z4159⟩,⟨Z788,Z2029,Z3635,Z788⟩,⟨(R u21 Z1083 21),Z2382,Z3936,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1547 u78 78) u96 96),Z2804,Z4091⟩,⟨(R u106 Z495 106),(R u37 Z1878 37),(R (R (R Z3312 u96 96) u124 124) u127 127),(R u106 Z495 106)⟩,⟨(R u21 (R u1 Z842 1) 21),Z2054,Z3703,(R u21 (R u1 Z842 1) 21)⟩,⟨(R u21 Z1142 21),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3957 u78 78),(R u21 Z1142 21)⟩⟩,⟨⟨Z139,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2869,Z4110⟩,⟨(R u91 (R u79 Z550 79) 91),(R u37 Z1911 37),Z3412,(R u91 (R u79 Z550 79) 91)⟩,⟨Z934,Z2185,Z3825,Z934⟩,⟨Z1224,(R (R (R Z2563 u52 52) u58 58) u178 178),Z4001,Z1224⟩⟩,⟨⟨Z187,(R u106 Z1753 106),(R u57 Z2925 57),Z4139⟩,⟨(R Z617 u108 108),(R u101 Z1985 101),Z3517,(R Z617 u108 108)⟩,⟨Z1041,Z2332,Z3916,Z1041⟩,⟨(R (R Z1338 u89 89) u122 122),Z2689,(R Z4022 u20 20),(R (R Z1338 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u32 Z1504 32),Z2771,Z4048⟩,⟨(R u65 Z434 65),(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R Z3207 u122 122) u125 125),(R Z4164 u127 127)⟩,⟨Z792,Z2034,Z3651,Z792⟩,⟨(R u85 Z1105 85),Z2388,(R Z3942 u78 78),(R u85 Z1105 85)⟩⟩,⟨⟨(R u1 Z90 1),(R u32 Z1562 32),Z2813,Z4095⟩,⟨(R u106 Z505 106),(R u101 Z1889 101),Z3318,(R u106 Z505 106)⟩,⟨(R u85 (R u65 Z868 65) 85),Z2060,Z3747,(R u85 (R u65 Z868 65) 85)⟩,⟨Z1180,Z2477,(R Z3982 u20 20),Z1180⟩⟩,⟨⟨Z152,(R u37 (R u1 Z1677 1) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),(R Z4125 u107 107)⟩,⟨Z567,(R u101 Z1939 101),Z3427,Z567⟩,⟨(R u91 Z970 91),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3895,(R u91 Z970 91)⟩,⟨(R u57 Z1245 57),(R (R Z2589 u113 113) u122 122),Z4006,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z331 79),Z1761,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨(R u79 Z656 79),(R u101 Z1996 101),Z3524,(R u79 Z656 79)⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2344,Z3921,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u91 Z1422 91),(R (R Z2697 u115 115) u124 124),(R (R Z4027 u20 20) u115 115),(R u91 Z1422 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
