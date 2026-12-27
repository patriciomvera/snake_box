import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s2579618 : Store4 := (node (node (node (node (node (lf 57349) (lf 56627600613383) (lf 5839052807) (lf 1007699)) (node (lf 684626317392527492) (lf 3154436111) (lf 14966972559) (lf 1148555360443678910)) (node (lf 1677910023) (lf 9002857885867424645268) (lf 139103053652125) (lf 13087408144)) (node (lf 6375612439) (lf 139100905971869) (lf 495453140528185382) (lf 126455112319016))) (node (node (lf 2483200005) (lf 468400752277372964) (lf 7047094281) (lf 2056403)) (node (lf 44533509529617) (lf 35737416622121) (lf 1008921229322190992) (lf 3227941)) (node (lf 18143619768329) (lf 1531963) (lf 6376087639) (lf 123155503644696)) (node (lf 18143888220177) (lf 8523341883) (lf 1925227) (lf 13087801408))) (node (node (lf 2617434119) (lf 876591) (lf 1794243) (lf 8523833435)) (node (lf 29138736029715) (lf 12953460909) (lf 51682885648454) (lf 3244349)) (node (lf 88520954912905) (lf 35738222026781) (lf 6510329936) (lf 15771861020)) (node (lf 106113677861009) (lf 35738289143840) (lf 15906480301) (lf 1597547))) (node (node (lf 1677795335) (lf 7315234853) (lf 15906480269) (lf 139105067180253)) (node (lf 99516071190675) (lf 33538661720085) (lf 1794139) (lf 3342701)) (node (lf 119857237680274) (lf 95509714830349899919622172) (lf 1859683) (lf 15033720928)) (node (lf 10773096719422698307588) (lf 581699) (lf 140203773452463) (lf 139653010145376)))) (node (node (node (lf 1335429) (lf 88859811084653856798556166) (lf 118211393151111) (lf 679987)) (node (lf 95118293082253) (lf 4058562945784431820814) (lf 6510223439) (lf 9408965512754617893054)) (node (lf 5838659603) (lf 4161159190) (lf 1135028616763637916) (lf 9664552976)) (node (lf 6375530511) (lf 9298010295745849426076) (lf 9076843046387410583718) (lf 139649252048936))) (node (node (lf 10000343173) (lf 97318121824421) (lf 57179973910536) (lf 1728691)) (node (lf 7674566190327676371080) (lf 35737416605713) (lf 679955) (lf 3227943)) (node (lf 13745371906056) (lf 4228341787) (lf 8523604055) (lf 138548666662936)) (node (lf 53328528777233) (lf 1040447) (lf 1007723) (lf 12885778496))) (node (node (lf 10134560903) (lf 1417379) (lf 5436448837) (lf 17114833147)) (node (lf 3556941843) (lf 12953460881) (lf 122610110881943) (lf 3227975)) (node (lf 119307817394313) (lf 68723570860061) (lf 6510215200) (lf 11275624488)) (node (lf 1335331) (lf 106115691421857) (lf 1957999) (lf 17046683715))) (node (node (lf 1677795333) (lf 15906250925) (lf 7449747535) (lf 1139548161054572732)) (node (lf 99516071190661) (lf 32988905898004) (lf 14832853203) (lf 3342703)) (node (lf 33537319477269) (lf 139101174472891) (lf 1099008067021586596) (lf 1335403)) (node (lf 11611218085) (lf 1630403) (lf 16040960177) (lf 139653412798566)))) (node (node (node (lf 1597575) (lf 127005338427527) (lf 1035941177349128326) (lf 2007267)) (node (lf 918828891648401540) (lf 12819226791) (lf 53331750395921) (lf 3227907)) (node (lf 5838659591) (lf 106115288703145) (lf 69825498701915) (lf 85772107743256)) (node (lf 4362346525) (lf 69823350956091) (lf 860263) (lf 117659824472116))) (node (node (lf 13221601413) (lf 128104447385737) (lf 12175328519692063703106) (lf 2007221)) (node (lf 1204243) (lf 106114751783081) (lf 14698569875) (lf 3244331)) (node (lf 84122774184073) (lf 16845873339) (lf 123710025162959) (lf 92369446043676)) (node (lf 53330676293657) (lf 105565935583406) (lf 2056427) (lf 14362001475))) (node (node (lf 11208351879) (lf 1925295) (lf 14027432133) (lf 17114816699)) (node (lf 1677893637) (lf 3959857203) (lf 9076798002144061571222) (lf 3244363)) (node (lf 7969822186296669536392) (lf 35738221912093) (lf 123709890961569) (lf 12886237248)) (node (lf 811043) (lf 7121298999747529801888) (lf 13503584176538449985582) (lf 14362173526))) (node (node (lf 2751602697) (lf 15906349229) (lf 4058707078566841466894) (lf 2089087)) (node (lf 810733704834072708) (lf 103916265447573) (lf 14967070875) (lf 3309947)) (node (lf 121508719763613) (lf 106115557138605) (lf 1099008067021340836) (lf 17046683683)) (node (lf 99517413499013) (lf 630853) (lf 15638077617) (lf 17047576702)))) (node (node (node (lf 1089541) (lf 26940786663461) (lf 4765294601) (lf 2023651)) (node (lf 95667176464518) (lf 16040583343) (lf 15101206733) (lf 3350935)) (node (lf 117657878806662) (lf 105565532881064) (lf 6510338135) (lf 98966247473176)) (node (lf 6509830169) (lf 4362592303) (lf 1908967) (lf 15772057652))) (node (node (lf 1105927) (lf 8560118005452542083208) (lf 1925325) (lf 2056315)) (node (lf 10134659219) (lf 11879702673) (lf 5503483924) (lf 3178801)) (node (lf 101715631349911) (lf 16845856923) (lf 140202699579599) (lf 117658213859356)) (node (lf 123705863938201) (lf 35738356162593) (lf 1941709) (lf 15435874371))) (node (node (lf 13356032135) (lf 3288703013) (lf 15906480325) (lf 68727664902204)) (node (lf 3557007381) (lf 12550840499) (lf 123709622509721) (lf 3309923)) (node (lf 102814874558611) (lf 68723570810925) (lf 1013431976714764448) (lf 1597603)) (node (lf 1859747) (lf 869299194036617376) (lf 17114718415) (lf 126458870415456))) (node (node (lf 84122371432581) (lf 3288719399) (lf 14966972615) (lf 69826371108926)) (node (lf 47830433718291) (lf 9002857885867424759972) (lf 139103053766813) (lf 10939924496)) (node (lf 8117414157133615890572) (lf 139101174472877) (lf 61029808136231) (lf 11274838056)) (node (lf 1368103) (lf 1630279) (lf 130857723101360) (lf 1368103))))) (node (node (node (node (lf 9518817198302440767492) (lf 3154436103) (lf 6912794631) (lf 1007667)) (node (lf 756683911430455428) (lf 7449468967) (lf 16040714383) (lf 1148555360443547838)) (node (lf 47830433718279) (lf 4228276247) (lf 1135030266232520908) (lf 117657408552976)) (node (lf 6375858209) (lf 139100905906333) (lf 9076870068535266394310) (lf 11275165736))) (node (node (lf 4630683653) (lf 468396903785332744) (lf 57179973926980) (lf 2056371)) (node (lf 2951623176328392572936) (lf 35737416622097) (lf 1728595) (lf 3309861)) (node (lf 18143619751945) (lf 4228358203) (lf 8523604059) (lf 126454038577176)) (node (lf 35736342732825) (lf 8523341883) (lf 893035) (lf 117660629778496))) (node (node (lf 4764917767) (lf 876603) (lf 1925339) (lf 8523833403)) (node (lf 1677893651) (lf 11879686289) (lf 51682885648406) (lf 3277117)) (node (lf 119307817394325) (lf 68723839311931) (lf 53332622835744) (lf 138548935098396)) (node (lf 123705863905425) (lf 35738289045536) (lf 16980484301) (lf 1925315))) (node (node (lf 2751537159) (lf 7315365933) (lf 1695823) (lf 139104127525053)) (node (lf 99516339626131) (lf 32988906012708) (lf 6376087635) (lf 3211631)) (node (lf 119859250954395) (lf 95509714816837451367415836) (lf 13060772241828601151522) (lf 15435874339)) (node (lf 10773132750418740527108) (lf 680003) (lf 131407143362735) (lf 15435915366)))) (node (node (node (lf 1597573) (lf 96218610196615) (lf 127007486173319) (lf 67076786634802)) (node (lf 112710479126669) (lf 11879702695) (lf 5436465169) (lf 3162371)) (node (lf 188423) (lf 3355754518) (lf 1135030266232406172) (lf 15771762704)) (node (lf 6375858199) (lf 1564735) (lf 9076870068535266164902) (lf 105565196386356))) (node (node (lf 11074084997) (lf 101716705222823) (lf 647245) (lf 9224480056518695862450)) (node (lf 7674638256168252850316) (lf 35737416572945) (lf 6107619411) (lf 3309863)) (node (lf 17593863946248) (lf 4501284810151336230938) (lf 8523604047) (lf 139648178307096)) (node (lf 53330676293661) (lf 8523341871) (lf 1941739) (lf 15772155968))) (node (node (lf 11208302727) (lf 1532077) (lf 7315529805) (lf 16980599003)) (node (lf 29139004497941) (lf 7084346957107568115856) (lf 119311441649815) (lf 3342663)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 123710025212113) (lf 12080021539)) (node (lf 303139) (lf 106115691323553) (lf 69826438291535) (lf 17047249022))) (node (node (lf 2751537157) (lf 12684992677) (lf 6375989319) (lf 1139548160517701820)) (node (lf 99516339626117) (lf 101716973740197) (lf 16846135515) (lf 3252619)) (node (lf 88521223397517) (lf 103916399665309) (lf 1062977070576468132) (lf 1925283)) (node (lf 99517145063557) (lf 1728707) (lf 16040927441) (lf 16912449643)))) (node (node (node (lf 1335443) (lf 783718705347707014) (lf 1035945575395639430) (lf 2007251)) (node (lf 918828892453707908) (lf 11745419407) (lf 6510223377) (lf 3252619)) (node (lf 118207768879251) (lf 106115288703129) (lf 6510338139) (lf 10200834072)) (node (lf 6509830173) (lf 4362592303) (lf 7047274537) (lf 123157382692916))) (node (node (lf 11074183301) (lf 6789194545579406164104) (lf 1695949) (lf 17114783975)) (node (lf 1543675923) (lf 11879702697) (lf 671812) (lf 3260715)) (node (lf 101715094462613) (lf 12819325107) (lf 140202833862871) (lf 98966515908636)) (node (lf 53330676293649) (lf 139650796044462) (lf 1941613) (lf 14362894422))) (node (node (lf 13355835527) (lf 1925307) (lf 14832771277) (lf 16846119099)) (node (lf 3556974613) (lf 3557187603) (lf 9076770979996205891734) (lf 3293515)) (node (lf 7969822190145161576584) (lf 68723839311917) (lf 123709890896033) (lf 548899)) (node (lf 1351843) (lf 869299194305118384) (lf 17114718439) (lf 15772336214))) (node (node (lf 2751668233) (lf 15906218125) (lf 14027448519) (lf 69827176546398)) (node (lf 1237015) (lf 134702591025301) (lf 9224371956933029675162) (lf 83572547584016)) (node (lf 6936696433977169445004) (lf 106115557138589) (lf 1892455) (lf 17046986878)) (node (lf 12148121765) (lf 565253) (lf 130857723298000) (lf 139654889193596)))) (node (node (node (lf 1409359877) (lf 26940786663433) (lf 5436399625) (lf 2023635)) (node (lf 113261375783055) (lf 16040452239) (lf 123709085556881) (lf 3178773)) (node (lf 1253401) (lf 105565532881048) (lf 69825498701903) (lf 105563317338136)) (node (lf 4362346513) (lf 69823350956079) (lf 15638257833) (lf 138550545711156))) (node (node (lf 1543577607) (lf 8560118009301034123400) (lf 1695939) (lf 8523849851)) (node (lf 10403111059) (lf 106114751766697) (lf 557076) (lf 3211569)) (node (lf 119307817394327) (lf 9224227824150620029082) (lf 1144037465621479630) (lf 123155772080156)) (node (lf 106113677893777) (lf 35738221944865) (lf 1941677) (lf 15436636262))) (node (node (lf 7305658333200028598407) (lf 4094042157) (lf 13758931085) (lf 8389607484)) (node (lf 3556941829) (lf 12148170899) (lf 15034163414) (lf 3342691)) (node (lf 120407060603027) (lf 68723570810909) (lf 1013431976714698912) (lf 14362001443)) (node (lf 1351717) (lf 869298094524989600) (lf 17114718383) (lf 15033262176))) (node (node (lf 92918464454789) (lf 4228259887) (lf 16040714439) (lf 572024230268092478)) (node (lf 1677910023) (lf 9002857885867424759956) (lf 139103322218701) (lf 92368640737296)) (node (lf 2214813719) (lf 139101174472861) (lf 495453140528414790) (lf 13087604776)) (node (lf 3154452519) (lf 5839118407) (lf 130857454665904) (lf 3154452519))))) (node (node (node (node (lf 1106053) (lf 6912598055) (lf 98531217821735768159698950) (lf 811091)) (node (lf 756688309476966532) (lf 4228243471) (lf 8781650092566125265038) (lf 1148555359906676926)) (node (lf 5838675991) (lf 4228177943) (lf 1008927827197264028) (lf 123154966773776)) (node (lf 4228079639) (lf 9298023808194401697964) (lf 9076870068535266394278) (lf 15771959336))) (node (node (lf 4630814725) (lf 468400752277372936) (lf 57179302821896) (lf 1859795)) (node (lf 2951695242168969052172) (lf 35737416605737) (lf 712787) (lf 3326245)) (node (lf 144128933447761928) (lf 4094124083) (lf 69825364418639) (lf 10201423896)) (node (lf 53328528777241) (lf 516143) (lf 909419) (lf 123158187999296))) (node (node (lf 4765048839) (lf 10994736881380318609442) (lf 1053962173398220994) (lf 8255135803)) (node (lf 29139004465171) (lf 12953460905) (lf 47834259308566) (lf 3309885)) (node (lf 119307280490633) (lf 33539064504349) (lf 6510329888) (lf 139648446742556)) (node (lf 123708011454617) (lf 35738154827808) (lf 16980484269) (lf 16912449603))) (node (node (lf 22541129293829) (lf 11879686309) (lf 5436465223) (lf 1139548161054703836)) (node (lf 86321931657349) (lf 32988906012692) (lf 549490837693284378) (lf 3244399)) (node (lf 119859250946194) (lf 106115557187765) (lf 1892579) (lf 15436374118)) (node (lf 99517413531813) (lf 811075) (lf 9372022478413690945710) (lf 15772467302)))) (node (node (node (lf 1204359) (lf 127005338443943) (lf 127008023044231) (lf 2023669)) (node (lf 112711552868493) (lf 12819243183) (lf 53331750412305) (lf 3187075)) (node (lf 5838659591) (lf 4161060886) (lf 1826911) (lf 138548129792016)) (node (lf 1318945) (lf 4362592315) (lf 9076870067985174806694) (lf 12080144436))) (node (node (lf 13221568645) (lf 128104984289447) (lf 745549) (lf 2072821)) (node (lf 7674638256168252850312) (lf 11215841098488869093392) (lf 14698602707) (lf 3162411)) (node (lf 17593863929864) (lf 12819341499) (lf 123710025195735) (lf 10469269532)) (node (lf 35736342700049) (lf 140200686117051) (lf 1958123) (lf 138551351017536))) (node (node (lf 13355786375) (lf 1925293) (lf 7315497029) (lf 16980598971)) (node (lf 1946361877) (lf 1466419) (lf 9076798002144061571270) (lf 3162443)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 123710025212065) (lf 12080930868)) (node (lf 319523) (lf 106115557105825) (lf 69826438291503) (lf 123159664394326))) (node (node (lf 22541666230281) (lf 11611185293) (lf 7449731143) (lf 9335178535360133824700)) (node (lf 702645114753925252) (lf 99517816152213) (lf 14832853147) (lf 3187075)) (node (lf 103914654638235) (lf 139100906021045) (lf 1099005867595432100) (lf 16912449571)) (node (lf 12148088997) (lf 1859779) (lf 16040927409) (lf 16913358972)))) (node (node (node (lf 1597587) (lf 1035923583015338118) (lf 5436399685) (lf 2007219)) (node (lf 5301985295) (lf 16040452263) (lf 15101206735) (lf 3293443)) (node (lf 118207768879239) (lf 101716973658265) (lf 53332690001999) (lf 10939990040)) (node (lf 2214797329) (lf 532543) (lf 7047274537) (lf 126455917625396))) (node (node (lf 13221666949) (lf 8560118009301034123428) (lf 1679555) (lf 17114783959)) (node (lf 3422724115) (lf 106114751783057) (lf 671764) (lf 3309867)) (node (lf 119307280507029) (lf 12819325083) (lf 140202833862863) (lf 105563585773596)) (node (lf 88521223381137) (lf 1581121) (lf 1639370194860736556) (lf 15033172035))) (node (node (lf 11208417415) (lf 1053944579064430754) (lf 15906513101) (lf 2072701)) (node (lf 29139004465157) (lf 483379) (lf 9076798002144061472918) (lf 3342667)) (node (lf 7969822190145161560200) (lf 68723839311901) (lf 1013431976714764496) (lf 1597475)) (node (lf 1368227) (lf 869299194305118368) (lf 16040911055) (lf 138552827412566))) (node (node (lf 84122371432583) (lf 8707709976289488437388) (lf 14966989007) (lf 69827176546366)) (node (lf 1677910035) (lf 134702322458773) (lf 139103322218715) (lf 85771570872336)) (node (lf 8117414157133615939724) (lf 139101174472885) (lf 61029808365639) (lf 98967321215016)) (node (lf 12148056197) (lf 13758931077) (lf 130857723297968) (lf 12148056197)))) (node (node (node (lf 2483101701) (lf 57727649128485) (lf 7047094341) (lf 2023603)) (node (lf 113261375774854) (lf 8781505959783715618958) (lf 14027432081) (lf 3178789)) (node (lf 18143619768341) (lf 101716906541208) (lf 6510338127) (lf 13087473688)) (node (lf 6509830161) (lf 8523358271) (lf 15638257833) (lf 139650057355316))) (node (node (lf 2617319431) (lf 8560118009301034107016) (lf 1794255) (lf 8389615707)) (node (lf 7748434236364146507923) (lf 11879686313) (lf 1761367) (lf 3244337)) (node (lf 119307280507017) (lf 1548349) (lf 1843297) (lf 126454307012636)) (node (lf 123705863938193) (lf 292768064666468384) (lf 16980484301) (lf 876611))) (node (node (lf 1122313) (lf 7315267629) (lf 15906611405) (lf 68727664902204)) (node (lf 83417800140907063963435012) (lf 12550824083) (lf 14564376728) (lf 3178861)) (node (lf 120409073885339) (lf 68723570745373) (lf 1013431976446263456) (lf 14362632278)) (node (lf 29140078370853) (lf 1597507) (lf 16040714415) (lf 15772418144))) (node (node (lf 92919001325701) (lf 7449485359) (lf 13893165199) (lf 140203773386943)) (node (lf 204823) (lf 9002839869819446395028) (lf 123709890863261) (lf 98965710602256)) (node (lf 4228128795) (lf 103915996946589) (lf 495453140528414758) (lf 117659019165736)) (node (lf 2751782919) (lf 6912860231) (lf 129757943038128) (lf 2751782919))))) (node (node (node (node (lf 1204357) (lf 6912532487) (lf 127008023109831) (lf 811059)) (node (lf 86321394720901) (lf 7449600047) (lf 1712209) (lf 1148553160883421374)) (node (lf 188435) (lf 4161159206) (lf 1135030266232520860) (lf 126453501706256)) (node (lf 6375563287) (lf 9298023808194401632412) (lf 8781695141208057757862) (lf 138549740404776))) (node (node (lf 9463472261) (lf 468400752277356552) (lf 57179973926920) (lf 1859763)) (node (lf 6493974569610265067656) (lf 26941055115281) (lf 745555) (lf 3211559)) (node (lf 17593863946260) (lf 8254890043) (lf 6376054863) (lf 15771828248)) (node (lf 35736342732817) (lf 8523341871) (lf 876643) (lf 126456722931776))) (node (node (lf 9597689991) (lf 1433773) (lf 1679437) (lf 114248139091603012690067514)) (node (lf 1946329107) (lf 11879653521) (lf 51682885550102) (lf 3350935)) (node (lf 119309428007061) (lf 68723570860085) (lf 53332622835744) (lf 11274616867)) (node (lf 123708011454609) (lf 106115691421881) (lf 15906480301) (lf 16913031292))) (node (node (lf 22541666164741) (lf 12685025453) (lf 6376005711) (lf 1139548161054703804)) (node (lf 99516339658901) (lf 29140413874196) (lf 14967087323) (lf 3285391)) (node (lf 1286173) (lf 106115557187741) (lf 1099008067021586628) (lf 1925155)) (node (lf 95119098552453) (lf 1614019) (lf 16040960209) (lf 138553901154406)))) (node (node (node (lf 1335431) (lf 127004935774343) (lf 963883583311200390) (lf 2056437)) (node (lf 112711552966797) (lf 16040468655) (lf 6510223437) (lf 3195139)) (node (lf 712727) (lf 34088216215574) (lf 53332690034775) (lf 139647641436176)) (node (lf 2214830105) (lf 4362592315) (lf 1908841) (lf 13087703092))) (node (node (lf 10000375941) (lf 128104984289445) (lf 745551) (lf 16980549813)) (node (lf 7674638256168252833928) (lf 11215908654132681342992) (lf 14430134419) (lf 3195179)) (node (lf 88520954929301) (lf 12685107355) (lf 140202833862875) (lf 10940022812)) (node (lf 53328528744465) (lf 140200686117039) (lf 1925347) (lf 139650862661696))) (node (node (lf 10134610055) (lf 1532079) (lf 7315496973) (lf 17114816731)) (node (lf 29138736029701) (lf 434227) (lf 8191327264458147414166) (lf 3195211)) (node (lf 7969822190145161576596) (lf 68723839311925) (lf 123709890961617) (lf 12885426211)) (node (lf 417827) (lf 106115288670369) (lf 13503516619794991923246) (lf 126458199326806))) (node (node (lf 1677860873) (lf 15906218149) (lf 7449862223) (lf 1139544861982818492)) (node (lf 810731505810817156) (lf 103916265447589) (lf 14967070931) (lf 3219847)) (node (lf 86322065875085) (lf 139100906021021) (lf 1099008066618687652) (lf 16912769148)) (node (lf 11342749829) (lf 1613893) (lf 15906709713) (lf 17046683755)))) (node (node (node (lf 873787397950718084) (lf 1384489) (lf 7047012421) (lf 2056439)) (node (lf 113809185431687) (lf 12819226767) (lf 123709085573265) (lf 3326211)) (node (lf 83573018345606) (lf 106115288604825) (lf 69825498701911) (lf 92369177608216)) (node (lf 4362346521) (lf 8523358271) (lf 860201) (lf 12080472116))) (node (node (lf 13221798021) (lf 8560081976655523119240) (lf 1794253) (lf 16577781975)) (node (lf 3422740499) (lf 12953460911) (lf 5503483924) (lf 3326251)) (node (lf 88520954929289) (lf 16845889723) (lf 140202699612375) (lf 13087506460)) (node (lf 106113677893785) (lf 35738356260913) (lf 2072813) (lf 15033983072))) (node (node (lf 13355901063) (lf 1417261) (lf 14832738501) (lf 8389607532)) (node (lf 1946329093) (lf 417811) (lf 9076798001593970114710) (lf 3318163)) (node (lf 3959660571) (lf 33538661785629) (lf 8302034753247350751392) (lf 1335363)) (node (lf 1466531) (lf 869299194305052832) (lf 16040911023) (lf 139652339056726))) (node (node (lf 92919001325703) (lf 1433647) (lf 16040730831) (lf 69827176415294)) (node (lf 1677910035) (lf 6936804533563976614036) (lf 123709890977949) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 106115557073053) (lf 61029808365607) (lf 105564391079976)) (node (lf 6641602578041397330052) (lf 112163408068740) (lf 1071986469257216176) (lf 6641602578041397330052)))) (node (node (node (lf 4630585349) (lf 216195324652584968) (lf 5436383241) (lf 2056419)) (node (lf 1187857) (lf 1450033) (lf 15101206673) (lf 3195173)) (node (lf 13745439023113) (lf 105565532782744) (lf 8523620447) (lf 117657945423896)) (node (lf 6510092321) (lf 516155) (lf 1908905) (lf 12885450816))) (node (node (lf 4764803079) (lf 876589) (lf 1925327) (lf 8389615675)) (node (lf 1220629) (lf 106114751766673) (lf 52232641372183) (lf 3178813)) (node (lf 119309428007063) (lf 35738222026805) (lf 53332689952801) (lf 10469859356)) (node (lf 123708011454621) (lf 35738289143856) (lf 16980484269) (lf 1925187))) (node (node (lf 22541666164743) (lf 4094009381) (lf 14832738445) (lf 8389492796)) (node (lf 86321931657363) (lf 1482805) (lf 15034163352) (lf 3309933)) (node (lf 102265051635858) (lf 95507501207548606221221916) (lf 1013430876934635680) (lf 15033172003)) (node (lf 29139809902597) (lf 565315) (lf 140203773452495) (lf 138553498501216))) (node (node (lf 92919001391241) (lf 4228243495) (lf 16040845519) (lf 1148555360443678942)) (node (lf 5838675991) (lf 9002857884217955877012) (lf 139103322218653) (lf 105562780467216)) (node (lf 4228128791) (lf 139100905971885) (lf 468430992672604198) (lf 123156577386536)) (node (lf 6912548903) (lf 6912925767) (lf 1007715) (lf 6912548903))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xf02323c5a90c8d 0x1fde0c887f5872a 0xc023fcc3ff0981 0x19da17bc2f70c2a) (w 0x1fee1d486158c76 0x12ca3fec4a50985 0x9523ffc6570c02 0x19da400c3ad075e)) (q (w 0x183c33548038c02 0x34c172466b8cde 0xc4c17d466f859e 0x14e4266480586e6) (w 0x181c18548078c6a 0x34c09348098afe 0x203628f87fa9017 0x15ae2b586110ae1))) (q (q (w 0x9141d381fb060d 0x1a4c34e86b103c2 0xc34586910d1a 0x186c310867e8ae3) (w 0x20463018308901f 0x182426148138cee 0x205e1678308902b 0x129425a4819821e)) (q (w 0x207631a84d09037 0x129408785290985 0x133c30d84d4903f 0x135606582e4899f) (w 0x1e6a410c2910429 0x185c33248238b6e 0xc541898776904b 0x1b3e37786ce904f)))) (q (q (q (w 0x1c6a414c5b70acd 0x20ae41387170622 0x19da416c6490ccd 0x187417d482f872e) (w 0x20ce15d82549063 0xa061428281060d 0xb9a142c2c507b5 0x16dc3354835859e)) (q (w 0x1e2c18b8774906f 0x1b5c3694839904e 0x20ee12284310d6a 0x19a241ec2db05f5) (w 0x1ada41fc62f06ea 0x130235bc2450d32 0x18bc33448419006 0x193412a48438702))) (q (q (w 0x211e1328254908b 0x1404424c5bd0cd5 0x12e630484b89097 0x21363c981c50f15) (w 0x213e3e681c50f45 0x1e92428c2c50479 0x8e2429c1b9036e 0x19da42ac1d303aa)) (q (w 0x16dc2f946418c82 0x216632584f290af 0x91242dc5b70be9 0x13fc42146b58d6a) (w 0x139c22b84449087 0x21762ae855f08f2 0x56e258815b09e5 0x12c60db80e702a9))))) (q (q (q (q (w 0xf6a42fc2c50475 0xc1a430c1b706f6 0xe541df4863872a 0x219e1cb830690cb) (w 0x21a6148828b07a1 0x18aa435c0e502a9 0x146426046538ca6 0x21be0cf854490db)) (q (w 0x173c21886cf0dc5 0x21c61ce83c28d9f 0x192433f4873833e 0x21de375869090eb) (w 0x95243cc0030d62 0x185243dc36d06fe 0x21dc368487d873a 0xb8a43bc4310006))) (q (q (w 0x145c260487f859e 0x220e2e185689103 0xc1a442c33d05f5 0xe0c12a4887859e) (w 0x1a6434b438386de 0x1a6616d80bc8d2f 0x164109c1d50425 0x12cc1f785669113)) (q (w 0x2236286887c9117 0x12d2447c397110d 0xea4183489181b2 0x196a44ac2cf1127) (w 0x182425948978c76 0x103e1f4840e9133 0x111244dc4a50981 0x17ec2fa84730b82)))) (q (q (q (w 0x9a42f9489d87d2 0x194412a489f8bf6 0x228e23985fa9143 0x195a452c0cd0e65) (w 0x22a62b488a78b66 0x1a4634986910005 0x1a4e148828b07ad 0x4aa455c51f0a89)) (q (w 0x3cc18648ad80da 0x194e2568652915f 0x12ea458c44d0cad 0x83412a48b3817e) (w 0x22de0698834916b 0x91243cc8790489 0x181c18346b18d62 0x12d430086569173))) (q (q (w 0x1b4636884309177 0x95245ec36504a9 0x196a1bec37d06d6 0x230625988bf8c02) (w 0x15a2461c24b0761 0x9ac17d48c58b6e 0x232606982e6918f 0x2292465c0fd1015)) (q (w 0x180c41748a581a6 0x1cc03786fa919b 0x23462e28568919f 0x19da469c0fd0619) (w 0x1a2c00148d58c06 0xea4469468b8d1a 0x22862d888a08d1b 0x23260e581cf1191)))))) (q (q (q (q (q (w 0x4aa46bc06d0e05 0xe5418648d98202 0x2376324868091b7 0x4aa46fc2cf0615) (w 0x143426848e181fa 0x22405548e381e6 0xb94301865a91cb 0x1df428b878891cf)) (q (w 0x2a603c80a891d3 0xc2a475c07f0159 0x36417248ed81e6 0x221a478c35b11df) (w 0x2fc25a48f3872a 0x2a604380a891eb 0x22f247bc35b0e69 0xb1c47548bd86e2))) (q (q (w 0x23e630084b691d7 0x23ee2b684590ad1 0x17d247ec529105d 0x27247fc5fb08aa) (w 0x1cc11242938526 0x1314302857a9203 0xf5415a88bc9207 0xafc40042b587b2)) (q (w 0xf62482c3d507b6 0xb241ec4907856e 0x242e29884cc9213 0x24361ed826505ed) (w 0x22f2487c1bf02f1 0x952488c3750fda 0x15ba1b3c36706ee 0xb041ed491387de)))) (q (q (q (w 0x172c2e6883a922b 0x2466302857e922f 0x54a48dc5650b09 0x14a43fd491d8096) (w 0x24561b88914923f 0x1572490c4150965 0x1562491c4950a62 0x53a492c52d09ee)) (q (w 0xbda493c1530052 0xa2c1ec492981ce 0xa401582f69257 0x24be2db8666925b) (w 0x211a498c0bf05ed 0x1342c44847851a 0xc0416c88469267 0x1a02180c3db05f6))) (q (q (w 0x24d6319858d0c3e 0xbe2483c801120d 0x19fa49bc6110c4e 0x189c17e49398ba6) (w 0xa3c340493b8c22 0x24fe22a855e927b 0xa4a0c4610125 0x18cc2c246978d2e)) (q (w 0x251629684ce9287 0xadc1ec82990bf1 0x252629984ce928f 0x15942cc86370b11) (w 0x253603884289297 0xbf24a7c24f070d 0xbf24a8c63103ea 0x14cc40e48c7918e))))) (q (q (q (q (w 0x25562db856e92a7 0x1a024abc6390cd9 0x14405349599142 0x1407640a78096) (w 0xda412a495b801a 0x93c1c4495d86f2 0x15942c1495f848e 0x258e31d867492c3)) (q (w 0x1a1c34185db1141 0x1f9c1aa873c92cb 0xc241c5868292cf 0x15ba4b4c6030c72) (w 0x25b6332896b8c3e 0xc0431185ab0ccd 0xc061ba83d505f6 0x1a1634286170d0d))) (q (q (w 0xa4a343c2db0231 0x16b42f2405180a2 0x10461f484108527 0x8521fbc3e707ed) (w 0xfa4209421583aa 0x7de0e981f68827 0x211a2f2c1d51041 0x39c402482183a6)) (q (w 0x16d62d185b4900b 0x1012104c1cd0411 0x16942e8440587c2 0x173e2d285ce8ba3) (w 0x7822b1c5a70ac5 0x72c0f141e18396 0x12c618984b083c7 0x2342423c62d1105)))) (q (q (q (w 0x6d405448838c5a 0x234608788da8153 0x217246dc62d12d9 0x93444e485d87ce) (w 0x245e2d28916913b 0xa2b8c1cb0ae1 0x1a3c00146958d2a 0x1a3e35682448007)) (q (w 0x912356c6af0489 0x1b3421842458d66 0x1ace36984308d5f 0x158a218c6d50861) (w 0x1b642b146cd8db6 0x191e37886468ac7 0x1aba347c6ed0d1d 0x1bbc34f46af8dda))) (q (q (w 0xe37780028d3f 0x1a82356c6ef0d59 0x1bac35446a18dd6 0x1b2637586c88d53) (w 0x1a52122c6e70489 0x1b5c35946958dae 0x1a9636386a48d67 0x5a363c7c3002d)) (q (w 0xfac00b443b8876 0xf9e1f3801687d7 0x5a369c755002d 0xf7400b46d58f82) (w 0xfa61f4801687bb 0x5a1f6c3ed002d 0x110400b4435886a 0x1b5e3bd80168883))))))) (q (q (q (q (q (q (w 0x5a36cc7a1002d 0x1f2c00b46db8f8e 0x1bae3d980168dcf 0x5a376c7bb002d) (w 0x1edc00b46ef8e3a 0x1c763c780168de3 0x5a380c701002d 0x5422240178e6e)) (q (w 0x1cde3ac8444802b 0x1112005c00b0889 0x1dac39b40118022 0x1b1e3b586c6888b) (w 0x1b52369c1c90da5 0x1d5c1ee46d58ed2 0xfb60ec83ec87bb 0x158a366c1d10d99))) (q (q (w 0x1d2436b456383a2 0x1b663a886d88daf 0x1b9a36dc76f0db5 0x1d7437546e78ee6) (w 0x1bb63b286ec8dd7 0x1bc2377c7150ddd 0x1d3438e46f18ec2 0x1be637c87008e3b)) (q (w 0x1d0a00bc72f002d 0x21e2380c34d069e 0x77c169c2d305a2 0xc2239bc2e905ca) (w 0xe1a3aac395021e 0xbf42b482d90b76 0x7b4318893b05ee 0x12642f947598b3e)))) (q (q (q (w 0xea440c477b8b72 0x1e8616782e48f1f 0x1ece0f682db05f9 0xd343dbc39d0781) (w 0x16742e985f48f77 0x1a0c14c83b08f83 0x1aca3e1c64910ea 0x1cca3e3c5270a42)) (q (w 0x15523e5c34f06aa 0x25be29a896d892a 0x1fda4b8c3951031 0x834450497386aa) (w 0x1f0434085850b76 0x167c2b286330ba6 0x25de07e830892eb 0xc224bcc3af07b1))) (q (q (w 0xcc17c497b859a 0x12a4253887692fb 0x25fe06684ba90ef 0xb924c0c0cd0259) (w 0x9a442249838972 0x1a0a134c66b0cd2 0x3f44bd48458c92 0x261607b869092f7)) (q (w 0x19024c3c38b07a1 0x188426946418a22 0x262e28985449313 0x26361d480fd1025) (w 0x263e0e681cb0441 0x3dc4c8c2d70611 0x265628885449327 0x49a4cbc6351089))))) (q (q (q (q (w 0x1934334499981ea 0xd8c12286c29337 0x26760ff857e86c7 0x267e1d4851f0cf1) (w 0x2c00880150db1 0x268e04380ae9343 0xc2a4d2c603060d 0x4437349a783fa)) (q (w 0x19da4d4c7f10016 0x17c46c43a38746 0x261608089849357 0x168c2d486590fd5) (w 0x1afe35f835e935b 0x195a4d7c38b07ad 0x18fc32d49b18b52 0x1a224dac3491367))) (q (q (w 0x9f433a49b78c6a 0xf7c25949b984f6 0x182418349bb87c6 0x76c11149bd896a) (w 0x9e44d289b8937f 0x1a3c35c49a584f6 0x23824e0c2af0d73 0x181c2bf49c380e6)) (q (w 0x270e0cc89c2938b 0x271e13d82790619 0x26c24e4c27b060d 0x72c11149b18b46) (w 0x96c32f49cb839a 0x273e1a189b2939b 0x15fa4e8c1990a89 0x174c3f349d38086)))) (q (q (q (w 0x34409649d58d0a 0xdcc3a149d780ce 0x1044e949d986ea 0x276e34886bc93a7) (w 0x17ea4eec38b060d 0x169433949df8ba6 0x17fc33949e18b52 0xe44321867693c7)) (q (w 0x279e2e9868493cb 0xf024f4c073084d 0xdc1f349eb8722 0xd0c1c783c093db) (w 0x27c60ff822293df 0x27324f9c0210445 0x174c34449cd84ba 0x27de1cc83c293eb))) (q (q (w 0x18524fcc3950785 0x1dbc48849fb8a3e 0x3f4093491186ea 0x27b60e989ec93fb) (w 0x133a4ffc18b024d 0x1eac4d04a018a1a 0x28061fc8a009343 0x1c3a501c6390d11)) (q (w 0x3f41854a058592 0x28262ec8874940f 0xdfc505c5bf1059 0x112c3ff4a0d8c5e) (w 0x1b7c2da4a0f8892 0x284e1318a118d66 0x27aa50ac6e90b9d 0xa9435a49eb8686)))))) (q (q (q (q (q (w 0x443754a178542 0x28663e980150016 0x12ca50dc39511a5 0x19343364a1d894e) (w 0x23364668308943f 0x2562510c80112c9 0x256616082b71002 0x288e07983f9099d)) (q (w 0x1fca512c64d0ccd 0x45c2694a278a3e 0x146c28886d09453 0x1fc400a89a89457) (w 0x28b62e486789353 0x28be16082b704a9 0x28c62d8867f0fe1 0x28ce0eb81d305f1))) (q (q (w 0x1c1a518c5ad1461 0x28344004a358926 0x28de31182fc941b 0x28e607983f909ad) (w 0x28ee26b86250b11 0xbda51ec33d1181 0xb241ed4a3f86e6 0x1cbc1b98a329483)) (q (w 0x291631c86569487 0xbea466c3971199 0x7fc110497d92fa 0x292645784ce948f) (w 0x19ca525c4af07d5 0x22c0bc4a4d8c76 0x29462ed8680949f 0x12d2151c2a313ed)))) (q (q (q (w 0x73c18549f7819a 0xc22529c0fd039a 0x151a52ac0fd072a 0xab252bc4890a3a) (w 0x85411b46b98d72 0xe4c102830694b3 0x2976103830a94b7 0x2aa52fc3f90845)) (q (w 0x17da013c0ad004e 0xf12530c59d0ba6 0x16cc32f42a98552 0x299629b84cc94c7) (w 0x17fc34485c90af9 0x1962533c65b0c72 0x11ec2084a69869e 0x2ee05d816494d7))) (q (q (w 0x59628584370a0d 0x2432283c1ab0a89 0xc02285c80106e2 0x16dc33243018c5e) (w 0x20a536c62d121b 0x53c0a980f1001a 0x174c4ac4a6f924e 0x1342084a718c66)) (q (w 0x29d62d9856a94e7 0x1264008800b0105 0x12c4994a77893e 0x29e624986fa9267) (w 0x25741e985e91059 0x1b5a53dc8dd0bb6 0x20041ea4a7d80f2 0x43c3fe4a7f922a))))) (q (q (q (q (w 0x15a419e8a629503 0x25440fa862705ee 0x16443c04a838c62 0x2a0e0748a82950b) (w 0x2a1e0a7804902a9 0x1fe2544c93b0ad9 0xcf444b47f99232 0x16ec0f985689233)) (q (w 0x2a362b285689517 0x29ea547c0e30dad 0x121c2fc4a7b941a 0x2a4e35086d09523) (w 0x2a3a54ac2b707a5 0x27341e24a8f81d6 0x138c25a4a9786a6 0x7340e7830689c7))) (q (q (w 0x2a6e08284c49533 0x208254ec3110509 0x20861ed83d5066a 0x15624c0c1a51301) (w 0x6e42ac4a9f838a 0x2a8e0d881269543 0x1512552c5db0d09 0x2aa628c8aa78326)) (q (w 0x27d2555c49f0ab5 0x7d417f49f58c66 0xc540f682f6955b 0x24e63198938955f) (w 0x1a12558c2290b09 0x24ba559c5d90a6a 0x18c43d94ab58c5a 0x5860db8160956f)))) (q (q (q (w 0x19aa55cc63709a5 0x208417b4abb86f6 0x7b418882f69043 0x19241bc8666957b) (w 0xe2c1844abf8c5a 0x171455f4ac181fa 0x2b0e24b855c957f 0x11e6268847909a5)) (q (w 0x25da562c1c5029d 0x1fc0a54ac7859e 0xce419a86829593 0x2b2e15583c28673) (w 0x2b1a566c2cf0c15 0x6fc2ad4acf8752 0x2b4e0cb812a95a3 0x15e266805709a1))) (q (q (w 0xf0a56ac409099d 0x2b661ca8ad7833e 0x15b256dc34f0cdd 0x157a423c84707ee) (w 0x1bc0954add8932 0x2b861ad82e495bf 0xc02571c38b1549 0x121c2a04ae58626)) (q (w 0x185c310805695cf 0x24fe49f866a95d3 0x2b82575c4990aad 0xc4c0784ae1859e) (w 0x1fea576c153029a 0x65c1e04aef8a1a 0x2a72579c39515e3 0x7b417e4af586ea)))))))) (q (q (q (q (q (q (q (w 0xb6c25780bc95ef 0x155257cc11301c2 0x19345174afb8a66 0x8d414883d895fb) (w 0x16dc5124aff8566 0x2c0614685f8944b 0x14c456ac11515a9 0x2c162b2856c9607)) (q (w 0x53242cc52d10b1 0xefa583c0f300ba 0x193c2794b09872e 0x11dc3424b0b8a5e) (w 0xea41844b0d88ea 0x2c461cb8308961f 0xb8a589c4ad00ad 0x192455a4b15869e))) (q (q (w 0x2c6604580ae962f 0x2ad258dc381106d 0x17d258ec6490702 0x135258fc5fd08ee) (w 0x1d4c35c4b21859e 0x2fc3d046b98f7a 0x1ef60ed856a8ea7 0xf02591c5dd0be9)) (q (w 0x17642fd4b258356 0x2ca628c8544964f 0xf02595c4110999 0x12b42684b2d833e) (w 0xf8c1f084c4965f 0x2cc62dd856a87c3 0x2432414c62d1051 0x14ea486c62d0c92)))) (q (q (q (w 0x18ec47e4437886e 0x1eee0c887ba91fb 0xbf2599c63105f9 0x2cd631881ed01c2) (w 0x282259bc5330cfd 0x16442bd4a098a6a 0x2cee1c082fe9673 0x292a59ec8150615)) (q (w 0x18dc26784d1081a 0xe3405988789497 0x21e61838a5b0616 0x2cfe0f682d905f1) (w 0x8ea419c2b11065 0x160a5a0c20d0566 0x18dc2074b438c66 0x20ea5a2c5850b0e))) (q (q (w 0x7da5a3c3a1074e 0xe0439a4b49806e 0x9541c18a1e9697 0x32406d8696969b) (w 0x4400a86ee969f 0x21625a8c7270016 0xc2242cc4f5095a 0x9525a9c105102a)) (q (w 0x19a43328271065a 0xcc014823296ab 0xb4e16982e48067 0x299631a84ad14c9) (w 0x2d5e249819d0a8d 0x133a5acc4db029d 0x171c2b74b5b89b2 0x4444d381e08b8f))))) (q (q (q (q (w 0x1ad435886950d42 0xb8c130865e934f 0x1142624b5d86b2 0x1ff25afc1110616) (w 0x1ecc3694b618a32 0x173a3d9c07700fa 0x3fc0924b638dc6 0xd540c883c0824b)) (q (w 0x2d9e2868a6696cb 0x1b4e07080e90da5 0x2da624f81c30159 0x1d1a5b5c5bd1059) (w 0x14cc4224b6d8b2e 0x18a417e4b6f8c6a 0x2dce0f9888296e3 0x1c4a5bac10f0615))) (q (q (w 0x18cc46e4b7794a6 0xe5454c4b798ba6 0x2ddc189874f16f7 0x2dfe1ba8ab496fb) (w 0x19245bf83950e9d 0x219a5c0ca990ee2 0xf4a5c1c1cf039a 0x1d9c0e48b7f15fa)) (q (w 0x2a6257ec37516fa 0x1d3c57e8b7d8716 0x108a57ecb811706 0x164c3b14b7f889a) (w 0x2e0e28686849703 0x11641fb4b858b92 0x2e2631084d6970f 0x7141ec4b8b8d12)))) (q (q (q (w 0x73c0e68b74971b 0x8e410688bc96eb 0x166c55781ed0f66 0xc4c3b381c90c62) (w 0x10343698b7b0e9e 0x52c0e086f6971f 0x272c079805d00e2 0xc4c0e781cd0616)) (q (w 0x2db437bcb7b0e9e 0x10343698b8f0e8e 0x107c2a0875e96db 0x134c25d850d09b2) (w 0x272c05f80f309ae 0x7342cb86f70616 0x2e1c2b64b8f839e 0x15940f68a830ad2))) (q (q (w 0x2bf43b686310b36 0x1d1c5bd874f0626 0x2a0e31b8b6d171e 0x1d1a3d9c6d30f65) (w 0x2fc17e86f703da 0x2dec3a78313096a 0xbf410786d295fb 0x1d1c16281ed046a)) (q (w 0x128c57e858f0b2e 0xc4c54186130c52 0x1522369cb7b0e9e 0x1b4c5bb4a838926) (w 0x2bf607984d68da7 0x1b4e3698b750eb5 0x2d162c384731689 0xc443188365167d)))))) (q (q (q (q (q (w 0x18c403b87b296db 0x2ddc5bd874f0622 0x2db4419859f047a 0x1d9c0e4831103da) (w 0x1bda3d9cb7b0e9e 0x1bde36987630b26 0x1bdc05f84190975 0x7440e689cb0afe)) (q (w 0x1d8c3d987470b26 0x22f20e8cb770da6 0x1b4e53f8915120e 0x1bde2c2847b081d) (w 0x1d8e162859d0475 0xb9a3d9c1991651 0x7443a581cb039e 0x241e19e8ab49067))) (q (q (w 0x157a4e5c5db12b9 0x6642a34a7f88ea 0x2df65be83d69653 0xc5c5c7c07d02a9) (w 0x73c0e688ec9723 0x2e4e02e822291db 0x14045cac03707ed 0x18b433585690ace)) (q (w 0x2e660db83d6972f 0xcf414f83b70e9e 0x187c5cb4b9b8716 0x1cb4171833d156a) (w 0x73c2db883301b2 0x2e5e0e8874b0396 0x2e762de84990bf9 0x157249fc4fb127d)))) (q (q (q (w 0x1c4a5cfc1c3093e 0x2e6c11048c99192 0x3642cf872d0e8e 0x1c4c5cb858f039a) (w 0x72c17182e714a6 0x2a640e781d10e96 0xdec42547138eda 0x294e31c86828edb)) (q (w 0x1d1c10f8b9b1531 0x5340a7805d062e 0x72c0e688ed09b2 0x1cb40df8b750eb6) (w 0x7443a5871306b6 0xb8c5bd874f1192 0x7443a581cf0396 0x1d3c1628b7c839b))) (q (q (w 0x20343af421f96f6 0x1c4c41980bf039a 0x1d1c5c0898e839b 0xf5c10f829f14e2) (w 0x2a64171838b067a 0x72c3b381c9039e 0x2dec3a781d10e96 0xb8a0e4c1cd0ee2)) (q (w 0x7240db872d06b6 0x7443a581cb039e 0x7265bd874f0e26 0x2dda0e5c5d30821) (w 0xf942b141c98392 0x73e1f286cc839b 0x2d020e8c62d1449 0x18c459f421f8b3a))))) (q (q (q (q (w 0x158e18a8b3487cb 0x29da151c19b0545 0x18642c546cd892a 0xb6c2b145878b0e) (w 0x162e3178a7a8ac7 0x2a12389c4ff1635 0x7fc185472d8b2e 0x1d2e27f87348e8f)) (q (w 0x2e523a7c4590cd5 0x13742ac475b88ae 0xab435c89da8ebf 0xc9418346b98392) (w 0x22e42be47678646 0x20ce13e827b0ee3 0x19aa45cc3ff0af5 0x2e7a1bfc5bf06fe))) (q (q (w 0x1b9a464c53309b2 0x3c2476c1150226 0x13124c7c00d000a 0x12b426b49db87fe) (w 0xb5c1854a258c6a 0x12ca53dc10914ef 0x1a6c06e4a859162 0x78a54cc1c90d16)) (q (w 0x3840a74b1b84b2 0x6a42a44b358226 0xa541194b3f8926 0x2d061628232852b) (w 0x2dd628f85190fad 0x2dde0c9819d0de9 0x4400580150df1 0x29fc2ac4b7b8e16)))) (q (q (q (w 0x4240888a9894ff 0x13fc3364b7d820a 0x18d429984d69703 0x126427e855a972f) (w 0x2e861a9865a9737 0x133a154c1ad0551 0x133a5d1c05500b2 0x130a5d2c049009a)) (q (w 0x19d25d3c0ff0a42 0x125c0054ba99022 0x3fc5694bab8936 0x245e0e48916975b) (w 0x1a2a39bc1c90e6d 0x724001468b8392 0x21de0e488768007 0x1a4234bc1c90d2d))) (q (q (w 0x72434a46918392 0x1ad60e486b48d2b 0x1ac235bc1c90d6d 0x72434746b18392) (w 0x1ab60e486ac8d1f 0x20ea122c1c90489 0x72450b483b8392 0x27060e489c0942f)) (q (w 0x26121b1c1c906c5 0x72443c49858392 0x2d1e0e48b4690f3 0x2d3a169c1c905a5) (w 0x7244d34b4f8392 0xa7c24385fc8393 0x2bc61ce8af0934f 0x1aae34a86ab0411))))))) (q (q (q (q (q (q (w 0x1ad25d7c4e70a75 0x1a443724bb18d2a 0x7e411946e58b9e 0x2ed6249870c9767) (w 0x17da5dbcb4f0861 0x1a543514bb98526 0x443784bbb83c2 0x2ef63ee80150016)) (q (w 0x285a5dfc6970861 0x2f061e083c5071a 0xbe449682db0ddd 0x2f161ba8b169787) (w 0x15f25e3c1bb07ad 0x20625e4c30b0c0e 0xe9c4434bcb8716 0x115c3a74bcd840a))) (q (q (w 0x19ac32585048e9f 0x272c46e4bcf8cce 0x71426c855e9397 0x22d60ea88b497a3) (w 0x2f4e08a8ba50299 0x2f565258411099d 0xb8c17280211775 0x72e23981ca9777)) (q (w 0xffc2008b4f039d 0x2f660598a9897af 0x152425a848910ed 0x173a5edc3f107e6) (w 0x36447345cf84fa 0x117422a855691cf 0x23be1a688ee97bb 0x26a45efc6351461)))) (q (q (q (w 0xfc45df4be18016 0xb401a815497c7 0xb143c24be587ee 0x159c5ca856897cf) (w 0x2fa62d785ab0872 0x20d25f5c59717cd 0x16642c24bed817e 0x16b41178ab097df)) (q (w 0x1642c1422f8b5e 0x16bc2d68ab18b0a 0x2fce05f881a97e3 0x1c9a5fac6310f31) (w 0x7d417b4bf781ce 0x16c4317866697f3 0x14345404bfb8b56 0x2ffe0ff830697fb))) (q (q (w 0x2ffa600c1ff0449 0x3cc40b4bff859e 0x2f9e2c98be69807 0x234a602c61309ad) (w 0x147c5de48d383fe 0x18542918916980f 0x76c4894c098cea 0x16bc2d582270852)) (q (w 0x302e0ca812a9227 0x1e1414f80711801 0x110c21f82c916f6 0x4a25f3cbe70872) (w 0x147c2a04c0d81a6 0x30461d4830c981f 0x1ad2609c0f303fe 0x24445fd4c15868e))))) (q (q (q (q (w 0x27fa60bc2510fda 0xb145f34c19832a 0x306e0e3855e97cf 0x1ff260ec6330d01) (w 0x16643f24c1f820a 0x18ec32b4c2197ce 0x285635b8a149847 0x71c095806f16f5)) (q (w 0x110c21f8439031a 0x309e01a83f6984b 0x10e431882f70ade 0x84a614c5af0b56) (w 0x18342b44bf197e2 0x89c0fc81db0b0a 0xa7c5f58071044a 0x1e141648b7b0b56))) (q (q (w 0x16bc5f387e5058a 0x16b421c843f0886 0x15a45a4856696f7 0x2fae5f8858497cf) (w 0x2dea5f8c6890fe1 0x3a43634b7b9842 0x225c4884c2181c2 0x15448e4c2b867a)) (q (w 0x30b60c88870923b 0x1f4a617c49f0be5 0x30c63f88637103e 0x30be2d585ad185d) (w 0x2dec128824d0596 0xa7c43987f09867 0x1eac6198c358fba 0xd543f64c3396f6)))) (q (q (q (w 0x30cc3198bea986f 0x2fae12885af0b5a 0x2eb2619c19710e1 0x119c5df4bad80e6) (w 0x2fae2cc8bea9873 0xb1c3854c3b8b3a 0x30d43d54c3d8366 0x23541834c3596f6)) (q (w 0x2fde5fb874091ab 0x6ac0d8879905ee 0xefc1e18887067a 0x16141c581f90456) (w 0x30d43198689045e 0x16b42d887dd1876 0x2dec3d5829f0b5e 0x38c363422f97d6))) (q (q (w 0xd5417b874101d6 0x1fb41c583bf067a 0x16c431988750d12 0x2dec3d5829f0b5a) (w 0x2fac114822b041e 0xf0c0c0830c81c7 0x38c3f8839711aa 0x2dec3d5829f03f2)) (q (w 0x16143198c3081c7 0x38e2d785ad01c6 0x1d042c2860d1701 0xd3c1a681f90fda) (w 0x16c41df8887067a 0xa7c2d785ab0b5a 0x1a22075cb7b0f56 0xe2c1cb87f10c66)))))) (q (q (q (q (q (w 0x1e62114c5ad0b62 0x8a411780e301d6 0x2fac2ce8b7b0f56 0x1fc41cb884081c7) (w 0x1f4c61d85850c66 0x16bc2d68059081a 0x38c2868b7b0f56 0x2b643ee40eb87f2)) (q (w 0x1eac071829f0a66 0xe5c46a422996f6 0x1eac114822f8fe2 0x7e4071850d16f6) (w 0x18dc2d685af0b0a 0x10fc075840f1876 0x16b461d858681d7 0x8b45a1822e8453))) (q (q (w 0x16bc2d6822903f2 0x14345f58b7b0f56 0xf0a071c0eb01c6 0x12fc18640eb987a) (w 0x8b60cb83c28453 0xf0c163819b0e15 0x2dec3d5829f072a 0x1dc59a86c6845f)) (q (w 0x16c431a8b36897f 0x7ac11c48418b5a 0x27144334b3780fa 0xe2c56b4beb83fe) (w 0x30c65bd87ab053e 0x2b623fcc3ff0ff1 0xb2c61787dd053e 0x1eac128824d045e)))) (q (q (q (w 0x7fc3fc42cb96f6 0x1a1431a850d0fa6 0x1fe62d685b10d02 0x1fe2617c1b10785) (w 0x163c07187e51862 0x6ac5fb4c318596 0x226e1ff889a97ef 0x1a1431a850d0fa6)) (q (w 0x1f942d685b10d02 0xe2c0754c3581c6 0x2dec3d5829f186a 0x1b1a075cc310f0a) (w 0xd543a04c3181be 0x30ee31e8656986b 0x27160ff89c5060d 0x1eac1ca80e30fca))) (q (q (w 0x21043e983ff16f6 0x8bc3c280e30fca 0x3ac3ee82cb0b1e 0x30f628688d481d7) (w 0x143461fc1ff11a9 0xb1c26c855d0f0a 0x1f7438587270be2 0x21cc0c6819b032e)) (q (w 0x1f94165829f0786 0x3ac3f8839701c6 0x5322f8cb7b0f56 0x2352539c4d314e6) (w 0x7fc1cb8beb0452 0xb2c2c7822f0f0a 0x2dec3d580e30fca 0x17c43e980eb0fe2))))) (q (q (q (q (w 0x3ae35b86e881c7 0x1962114c1b117ed 0x16b42fa422f8c76 0xba2165c0e30b56) (w 0xdcc3a045f183b6 0x6340d283db0dd3 0x12942594b7b81c6 0x3106069898297ef)) (q (w 0x1992621c51f0fe1 0x31162d585b109fe 0x17d2623c0530821 0x16ac2d68c498b32) (w 0x2dec2a44c4b81c6 0x109a5bdc4870fba 0x1f4c38583ff00de 0xc445bd8841093e))) (q (q (w 0x163c62587e5090e 0x16ac2d685f90bea 0xffc3e94b7b81c6 0x12840378841084e) (w 0x121c21f84390e16 0x2e0e5c18546989b 0x1f744bb81990716 0x1e641678c4d093e)) (q (w 0x121c2fa858f16f6 0x38c2d585ad0bf2 0x234a5bdcc4b0fca 0x163c3fc8c4d8716) (w 0x16ac2d680e30bea 0x312c3f28b7b0f0a 0xf6c0d086e88ff3 0x2dee0718c250256)))) (q (q (q (w 0x16b4612c59f0be9 0xa627c0e30b56 0x270435d83a11326 0x96441982af004a) (w 0x89411184290806 0x1e140ff807313d2 0x10e4250809f189e 0x121c3df85a1087e)) (q (w 0x17d42c787e50bf2 0x1fc42d585ad01c6 0x2dea157c7ab0ff2 0x1c2c037831101fa) (w 0x16b407185f9093e 0x76c2b749e98b56 0x1e140ff86310446 0xfbc3f285af13d2))) (q (q (w 0x1c2c03784870852 0x17e42fa858f093e 0x27a607185ab0b5a 0x77c5bdc9850d61) (w 0xc2c41982a70742 0x7fc6008bff0446 0x1e64167859f0f0a 0x1fc43df85a113d2)) (q (w 0x1f942fa858f0ff2 0x17e424f870b00de 0xabc07185ab0b5a 0xa9e39387ab1896) (w 0xc1a157c2d105c5 0x172c33947f985aa 0x1a3c36e49e98a36 0x313e34a8a169897))))))))) (q (q (q (q (q (q (q (q (w 0x6b43ee849f0e15 0xaac4fc4c518362 0x17e4628849f0e16 0x314e07185ab0b5a) (w 0x121c62985490fb9 0x16ac2d685f918a2 0x167c3c24c5181c6 0x38c2fa8c5118a7)) (q (w 0x1c9c15385ab0b5a 0x1c9e19e8af0854f 0x1aea628c48f0a91 0xab403480610006) (w 0x18bc1c08b808d77 0x10a25c0c5ab0b62 0x7f43484c5580e6 0x31661858c578d62))) (q (q (w 0x1f9262dc62d0cd9 0x40c34b4c5d83fe 0x18c42b740f981f2 0x18b42b74c5f83da) (w 0x1a5a630c5af0b56 0xfbc62f4c63808a 0x1a9e35686a698bf 0x822632c6370fc9)) (q (w 0x69c1e046a78d4e 0x2fec24f833d0e16 0x38c2d585ad0bf2 0x1eac1ce8b810e82) (w 0x1eaa5c0cc170fda 0x2fba47ecb8111fa 0x1f9431b840d0426 0x9442d6821717d6)))) (q (q (q (w 0x143426783f90b5e 0xa9c26c87ab10fa 0x2fee5c088fd0fa6 0xc540a98927097d) (w 0x1f4c26c8bfb0f0a 0x1b9225fc2a711fa 0xb5c3df8c1303fa 0x3cc18682830612)) (q (w 0x44c3638019072e 0x2e3a5fdc2a7022a 0x1b1c5fd8785062a 0x12fc08a81131842) (w 0xe5c33a887d08de 0x13645c0863b0f56 0x12fe15388fd0fa6 0x6340dc8c350f6d))) (q (q (w 0x2e0415387ab097e 0x249c5d286c6897f 0xf6247ec2a702a6 0x12fc0e283130766) (w 0xa9c071825304a2 0xffc3f244bf8ce2 0x1c2c0388599084e 0x17d42fc8487093e)) (q (w 0x2e0607185ab0b5a 0x16b45c08c530be9 0x2e063ee80e30b56 0xaac038862d1225) (w 0xcf43a949138f0a 0x19ac306861314e6 0x6e427f8c450b3a 0x1c2c47787411226))))) (q (q (q (q (w 0x17d42fc8487093e 0xb3c1cb830901e6 0x1fb45c087d309b2 0x38c2d5843f0b5a) (w 0x12fc3cc87ab054e 0xd3c44b47538fba 0x1e643d587531227 0x2aea3a9c7dd097e)) (q (w 0x1e843cc4a7389fe 0xecc1eb4b8f897e 0x1d0406c8b8f067a 0x16ac129825114e6) (w 0x12fc3cc867101c6 0x89a539c2a7038a 0x1a5402e86b5134a 0xb8406480db029a))) (q (q (w 0xa9c3df85a1017e 0x29cc48f87ec971f 0x304e0798b0e97f7 0x2e3c0a681fd1725) (w 0x2e3e15380bf05c2 0x1f945c9c3a917fd 0xa9c3b580e51496 0x134261ac2cf1826)) (q (w 0xb431b856f0c26 0x1dac0ed8bd50822 0x133c2d785ab087e 0x1dac5c788348ed7) (w 0x136461a8bd3029a 0x1e641678c13054e 0x37c47e476b897e 0x1dac3c28317029e)))) (q (q (q (w 0xd641a3835b0e82 0x13645778c130cb6 0x18ec1678bfb0fa6 0x1d4c0e28a730fda) (w 0x1f7415384bf0f32 0x54c03b8c20897f 0x1b1a3a9c2a7029e 0xa9c03b807d0ac6)) (q (w 0x23f624f85f88ed7 0x1fc45c088410fa5 0xb8a25fc7dd097e 0x163c16547dd84b2) (w 0x1c2a25fc4bf0597 0x17fc2be48418926 0x2e060fe8a9894e7 0x146408788150ea9))) (q (q (w 0x8cc2ce8214971f 0x43c5b04bfb847a 0x221a609c4bf16c3 0x15f210cc3bf0432) (w 0x12fa61ac27f050e 0x1eac1ca83c1033e 0x314e01683f6988b 0x319e15384390296)) (q (w 0x6340d486e907a1 0xa9c18984bf01c6 0x1ba454885468dd3 0x12fc07185ab0b5a) (w 0x2a4655387408dd3 0x1c2c0e083d106e6 0xc4c25f80e30dd2 0x5fc62c4c69854e)))))) (q (q (q (q (q (w 0x1684064839f074a 0x1e643c282cf0f7e 0x16ac2d685f898b3 0x31642a3848701c6) (w 0x7741c58c69097e 0xb3c3d082e303be 0x31141c58c690f32 0x317c4604c598f0a)) (q (w 0x1c2c0e083d11222 0x16bc2d582510dd2 0x316418b838b01c6 0x1c2a374cc45054e) (w 0x52c62fc07f16ae 0x12fc153818d18d7 0x7045644c6d817e 0x31b42a384930e16))) (q (q (w 0x2fc1538317097e 0x7e403e82329593 0x454089830b0d8e 0x2b2415380e301e6) (w 0xb3c3d082e303b6 0x316418b8c130fa6 0x1ba43cc8c45054e 0x2b266348c448dd3)) (q (w 0x31663f2863717dd 0x16bc2d681f903fe 0x305a634cc130fa6 0x31a418386030cb6) (w 0x305e3c28c450dd2 0x38c0a281ed0465 0x6342a24c6d854e 0x1c2a638c4bf18df)))) (q (q (q (w 0x24c2a280a70352 0x39c6108c6d0e82 0x1d4c3b5814b01d2 0xc4c0718439049a) (w 0x31ce15384bf18e2 0x1f40aa84c90cfd 0xecc61086c70c6a 0x31c463981150226)) (q (w 0x16c41898ac9182e 0xa9c12982510b5a 0x2b266228c130fa6 0x221c5ff81f918b1) (w 0x304c3e985af0b5a 0x1e643c286e9182f 0x317c1194c599592 0xb8c0fc8c5f83b6))) (q (q (w 0x12fc07182cf110e 0xc5c56487990dd2 0x1ba662282a718b2 0x12fc0cf8545097d) (w 0x311625184b49593 0x1eaa62cc3f30975 0x39c5484ac99592 0x88a548c4bf054e)) (q (w 0x31d60a5805d18d2 0xbdc0ed878518e2 0x1ba419e82a70626 0x2b22548cac91522) (w 0x1b1a548ca9118e6 0x4540898c2117f2 0x1f4c15383131522 0x2b24374833d1826))))) (q (q (q (q (w 0xcf407189ae9523 0x2fe65648c710dd2 0x14141ad8c5b0fd9 0x110c21c85b10e82) (w 0xcf425f853d0b56 0x1e645fc8c1698b7 0x20d25fcc7851522 0xa9c07180bf18be)) (q (w 0x221c0fc8c6b097e 0x38c63883d10716 0xcf425f82a7062e 0x2fe454887990dd2) (w 0x31c41e84c5f9592 0xcf407183090716 0x2b245fc83170dd2 0xa9c62f82cf01e6))) (q (q (w 0x30da374ca910f32 0x1d0428283c10cda 0x39c11482f105e6 0x16ac22184390b62) (w 0xbc625f853d054e 0xb6c31586351885 0x12fc2d785b1095e 0xbce3748c130fa6)) (q (w 0x2f6425d83ef18c1 0xbac18483070082 0xa9c08d87bf059a 0x59c00c8aad0f32) (w 0x1e64317866d0a0a 0x110c21c85b10b56 0xc1a175c4bf0a7a 0x135c166840d18ba)))) (q (q (q (w 0x1f4c2d785b10c56 0x2a46374850d1826 0xfcc54c8bd91321 0x128c6228ac98966) (w 0x59c153811b0f7e 0x1e64317866d0a0a 0x110c21c85b10b56 0x12ca5fcc4bf0a7a)) (q (w 0x88c3048c378832 0x76c0ff8beb060e 0x18dc17f87f10fca 0x2fe4548861d0c6a) (w 0xbcc17586c70072 0x1f4c1ca82f10c5e 0x2fc2175c7991826 0xbcc1d8860d0a3e))) (q (q (w 0x94c12885ad0b62 0x2fc6374850d097e 0x18ac1668c69060d 0x2ab25fcc5af0b62) (w 0x18745564c5d8c52 0xbc45fa8c5d17f2 0x1e143d58799072a 0x1efc56484b485e3)) (q (w 0x3192556c2a70236 0x128c1838a9103fe 0xe45fa8aad0c12 0x59c5f882f10d8e) (w 0x1e6460987d3072a 0x2c92178c7850f56 0x1fb4178874106aa 0xe5425f878505d6))))))) (q (q (q (q (q (q (w 0x10418342eb8f56 0x22fc3018811155a 0x1d041c087ed0cb6 0x12fc19e83c10356) (w 0x313a178c3950f32 0xb5416b806300d6 0x31a418382230442 0x1efc2d082f703b6)) (q (w 0x2f6c25d47ed872a 0x2fc61082290072 0x1e6417882eb0fda 0x1e1415387bf0b42) (w 0x135a114c4bf0f56 0x39461842eb8c52 0x6cc56542f1854e 0x23bc30488908fdb))) (q (q (w 0x8a41ca8c169523 0x135a114c7850f56 0x187431486c7009a 0x24b431882fb05e6) (w 0x6dc1b980e70296 0x1ba42868c130fa6 0x1522179c2a70626 0xa9c0c681c11082)) (q (w 0x16c44db47ab897e 0x143460987d30b5a 0x12fc62185ad8dd2 0x20f436345b18dd2) (w 0x2f6a41ec2a71842 0x1efc2d084bb0326 0x2fc63a4841897e 0x7d441e80391082)))) (q (q (q (w 0xc4c3188c2903b6 0x20f63a087ab054e 0x20f46158bdf0fe1 0x304c3e9825105e6) (w 0x8a43c286e90a1a 0x18dc28f8a308453 0x1f4c1c58bff0fca 0x12fc374850d1826)) (q (w 0x8a43cc87850b62 0x1fc41d885ac8453 0x1ba412982510a3e 0x1dac0a542f3897e) (w 0xc5c0db80e70b5b 0x1dae153822905e6 0x8cc1c581f9110d 0x20d419e81db07a2))) (q (q (w 0xbc403b82cf05ca 0x6dc18b80e3017e 0x8c42b742f1854e 0xfe426b860d17d2) (w 0x1b1c24984af084e 0x1f403f80770e16 0xbc4633814b00ba 0x16ac0db876b0f32)) (q (w 0x143460987d30b5e 0xbcc18b84bf0dd2 0x2dda118c229054e 0x1d4c6368bdb014e) (w 0xc5c07187bf0b42 0x12fc05f84bb0452 0x24c610803905e6 0xa9c126843901d2))))) (q (q (q (q (w 0x20741d940938462 0x12d425180930286 0xa9c1298251017e 0x1ba42868c130fa6) (w 0x1eac2d640938b62 0xa9c17983170126 0x316c17240938452 0x24c3cc80d9059e)) (q (w 0x2f82049c2310e82 0x45408986c70a1a 0x147c2218439087e 0xa9c04984bf0dd2) (w 0x1a42049cc130fa6 0xb2c04940a781b6 0x38e02282248127 0x8a60cb80ff024d))) (q (q (w 0x38a118c46d1499 0x3e434b84c500be 0x3e631e865a81c7 0x2d2a126cba70861) (w 0x13f44d0425186ea 0x114111425389ee 0x17e081805f098a 0x1f82081c5190efd)) (q (w 0x18fc32c42a78e26 0x3fc03981288597 0x1a5c58d805e85e3 0x19d202fc6a501c6) (w 0x191c30540e3872e 0x1ea41f8843085e7 0x12cc16f83e100be 0x3445d684a5174e)))) (q (q (q (w 0x131423582f10186 0xf4660f84a501fe 0x10e61118b1b0449 0x19742ac84ff0fd5) (w 0x1f6c39f86c506be 0x168c2d48243047e 0x4ac2188695031a 0x1cc1f8840109ba)) (q (w 0x46c25e8ba70966 0x131423580cd0a1a 0x34406183e100be 0x14641da84a505be) (w 0x307c17880ff07a2 0x131420c8128847f 0x90e07f84a5096e 0x1de420086970499))) (q (q (w 0x11ac06180d10f06 0x3fc3fe84a5098a 0x12cc1f8823f0486 0x29a43d440ff894a) (w 0x1b0a11fc5a30b52 0x1c72122c361048a 0x9360058011002a 0x10c4178c3f10965)) (q (w 0x2a6c2358ba707a3 0x30c3c6879700be 0x3fc252824301a6 0x604094405f983e) (w 0x17c068806713ae 0x34c121405f983e 0x3fc02f87750487 0xf86516858681ff)))))) (q (q (q (q (q (w 0x10fe3cd890d0f39 0x2efa165c3430595 0xf6a221c3f307f6 0x2f1439544bf86ea) (w 0x27ca2d0c7190e52 0x8411345ab8036 0x169c30545ad8036 0x71425f45af8b52)) (q (w 0xd2c17444bf8626 0xd2c58445b183ba 0xe8e32183a28c8f 0x1b0e16781dd0ae1) (w 0x1b1e32183230ced 0x16642e985651685 0x1c2e31689548dd3 0xfec1ff86b30399))) (q (q (w 0x1d0435982f28e83 0x1d2c3d242f387f6 0xabe1a382ae8e83 0xe3e1c783990d61) (w 0x1d2e06d81df1069 0x7ec443827b0449 0xfc421886450392 0x12940ee84b30832)) (q (w 0x89a0e4c3fb059e 0xd84259825b0832 0x12940e482e3064e 0xf420e4c0d9059e) (w 0x2f5c30581c90c7a 0x1b0425282cf0b5e 0x180c32b41c987f6 0xd8648687ac864f)))) (q (q (q (w 0x236a1e8c31305ed 0x16dc41b833d0be2 0x1f6c27f873e8be3 0xfc420084428c8b) (w 0x13140868b4e8887 0x12941f884430862 0x43629385210192 0x1312360c05d0449)) (q (w 0x2d3c252810f0392 0x206c4b880c90d22 0x12941678b5f0e96 0x174c60e41c99376) (w 0x1dae22685b48ea7 0x174c5f747858cbe 0x16023ccc6330aca 0x1d7c39047ab83fe))) (q (q (w 0x131401d84268ebf 0x13123dfc46b08ce 0x100403184390082 0x43df86b30d46) (w 0x13ec504824c8803 0x1e4c3ce843f09ea 0x10045df424d8126 0x159a21fc5210a4e)) (q (w 0x1e643f747bf8c3e 0x16642b347d38fc6 0x42608489908fcb 0x1fc63ce87990f29) (w 0x7fc3e984430965 0xe54468810903f2 0x129408784c51376 0x1ccc06384428fa7))))) (q (q (q (q (w 0x1e5c334837b107b 0x210427f883c9083 0x18b432484b30f2e 0x12943c9879d0f16) (w 0x714572483d9376 0x1cac3b987e10f5e 0x4241cf82f29083 0x1484294843f016a)) (q (w 0x2556011810f098a 0xc4c0e2850b07a9 0x187442249918126 0xdd4189880105f6) (w 0x1c843b087a5157e 0x25524f9c0930c5e 0x12944dd895587e2 0xdd44c84a2d9036))) (q (q (w 0x28c63b487250f52 0x27cc5188a2d0965 0x14343e9883d1082 0x1484294881b017e) (w 0x1f4e252810f098a 0x7e40ff87990fcd 0x1fac2528954907b 0x26ec25287d30966)) (q (w 0x2a040e487d39036 0x15943f2484181fe 0x1e54411862d0fcb 0x2006049880092ab) (w 0x217212ac09304a9 0x24c1c1485d8126 0xdf6049837c8707 0xd9a45ec0931179)))) (q (q (q (w 0x24c4ae43678126 0x21ee049887a92bb 0x2a15ac0930569 0x24c482400b8126) (w 0x9a60498268920b 0x52008c0930021 0x24c4ac40158126 0x27ce0498a2092b3)) (q (w 0x1b32285c0930a15 0x24c2c546cd8126 0x28860498a2e8b17 0x2832369c0930da5) (w 0x24c5384a0d8126 0x20860498820945b 0x2d32517c09316a9 0x24c5d54a318126))) (q (q (w 0x22d604988b494e3 0x2102049c0931395 0x2a0428c82170caa 0x10c422485489397) (w 0x26ec54c86970356 0x26c43f54aad8046 0x1dcc3cc87649593 0x1e643d34ae583aa)) (q (w 0x1e643ec4b1b8f5e 0xf6414788bc9697 0x2d3618981c51322 0x1a144b486330e46) (w 0xdcc1ea4b559696 0x1f843a28313038a 0x1fc45728b550e56 0x182c0fc838b1636)))))))) (q (q (q (q (q (q (q (w 0x31c05a8a7b0212 0x26ec3e3843f039a 0x14a401180bf0a1a 0x17c54081c916c2) (w 0x736252810f042e 0xc4c16686311109 0x1e5c2d787a90cba 0x10fe2d185a90e4a)) (q (w 0x1f4c21f83f10399 0x2d8425280bf1502 0x12cc10b805f0392 0x71439d41cd894a) (w 0x2d34342443f836e 0x43c4ed450b8a16 0x7360e685af894a 0x1c723e3c9bb0885))) (q (q (w 0x73440d47d38016 0x22163188804839b 0x42418681fd1559 0x2c6e4b981cc94f7) (w 0xe5446881091701 0x72425284b30046 0x85c0e6805f1376 0xe4c35a4b1b9636)) (q (w 0x2c6e58d881a969b 0x112406384011559 0x6ac2a484b50966 0x17c4dd81c9094a) (w 0x2a0428785150fd6 0x73410b8b1b1082 0x2d417944019396 0xe3426285170f8e)))) (q (q (q (w 0x10040118b7d14f6 0x12d425987eb1376 0x2a042878515094a 0x17c0e489cb1082) (w 0xfc40e682171636 0x1afa02fc4a50966 0x5436d40b58d1e 0x5400886ec8393)) (q (w 0x3fc38b41cd8016 0x176c45e40ff80be 0xdcc0df8a9c85e7 0x176427b8b508803) (w 0x1afe390875f1736 0x1c6c3afc0d30969 0x1d7c39547c78f16 0x142c3bf475f8f3a))) (q (q (w 0xb3c5af450b8e92 0x71447a850a9083 0x142e02f84a50efe 0x2002179c2f307a5) (w 0xf641ed89cb86e2 0x22f440083d494f7 0x29ee53d82b10576 0xf641ed83771001)) (q (w 0x18c45444aad858a 0x27ca544c1ed0b3e 0xbf458dc3710c3a 0x2d560f68631157a) (w 0x2c6a5bec3110e2a 0x18c455e82fd1486 0x14345be80cd03da 0x2c6e07f80bf0622))))) (q (q (q (q (w 0x33455e83730e89 0x3fc58d80bf0e56 0x200258dc4a5096a 0x167c34285f50b76) (w 0x6fc38a86bf058a 0x1c6406c87110e42 0x146407f850d097a 0x3fe58d84a50ebe)) (q (w 0x5435fc0110fa5 0x1e3429084428ebf 0xf6c15d88008fa7 0x1f4c54d4b7d87aa) (w 0x3fc06180d30966 0x129425a84a51636 0x209c28c850a81ff 0x432285c05f0a1a))) (q (q (w 0x12cc28587751376 0x17c2528789096a 0xc5c5aa450b81fe 0x75c0e98b328fa7) (w 0xc5c28687d3104f 0x36421f47d3817e 0x852599c84d1637 0x8f411a87c100ee)) (q (w 0x167c40081e90b76 0x2d561d782c5062e 0x74c0ea859f0469 0x146459983d916aa) (w 0x142c3e98317058a 0x7a459847d381fe 0x12f45ba4b318b3e 0x7b457f88bc9667)))) (q (q (q (w 0x2bfc40c879c95ff 0x7141ec83db0716 0xb142cf8b330fc2 0x142c3e98773062e) (w 0x3fe25284b501fe 0x25a417f833d0cb9 0x15ac30c86270b66 0x18c40f6859f0ada)) (q (w 0x2fc08284b307de 0x1c6c3d787ad0a1a 0x12943e3805f0eee 0x142e25284b501fe) (w 0x1e7c544810d0f15 0x20e232ec3ef017e 0x1294259865d021a 0x142c02f87770f3e))) (q (q (w 0x176c33f410d81fe 0xbf41be861d0c46 0x7b43188aaf0eb2 0x129408684b48a17) (w 0x2c00a86d6821b 0x12cc2218a9a8cbb 0x1e7c287881b0186 0x1cd2221c4a50e36)) (q (w 0x110c3d2884313ee 0x1924252871b0f8e 0x110e08680ff0f5e 0x2bdc30e82d90f85) (w 0x17c3bb862f0a1a 0x179c43a47c7817e 0x1924334866b0c1a 0x276c3d345e78ab6)))))) (q (q (q (q (q (w 0xdbc3e1810f0c66 0x1cd43a088530bce 0x1f1c3c587d381b2 0x12d43d2850d094a) (w 0x43422187af094a 0x12d23e3c0ff0a32 0x1e943e388390fa6 0x3fc3d784430a32)) (q (w 0x143402f84a5021a 0x436306883081ff 0xb8a221c34f0cbd 0x318c26247c78c06) (w 0xe5408788d10212 0x3fc29385210862 0x129425980231376 0x129417840ff9036))) (q (q (w 0x166c58240ff81fe 0x2c00881c88213 0x2eec12c83be8393 0xd2c35a44c585c6) (w 0xd543984521867e 0x1c8406987928a4f 0x206637085b48fa7 0x15aa418c7c70cb5)) (q (w 0x1c62421c59f0b6e 0x25a6452871101b2 0x1e72544c5c90d09 0x63c0934b0592e2) (w 0x2d5626d81549667 0x42631881ed0211 0x179a5c0c19b0de5 0xaf412a45e78706)))) (q (q (q (w 0x1a740f04ba78566 0x7140dc87349757 0x2f1616283d6975b 0x19fa07fc0ff1501) (w 0x13e44d04bd788f6 0x54008801697b7 0x1fc0a64bdf8016 0x2fa6135866a97c3)) (q (w 0x1bd231ec63d09c9 0x19725f7c1b90386 0x1dc119465d8022 0x167c11d4bf18416) (w 0x2fe64118c2497eb 0x1eda5f1c3f317c5 0x34434b4c13831a 0x207c07f4c178186))) (q (q (w 0x307e24a855a81ff 0x1efa610c9b9077d 0x29b42cf85b70c5a 0x1aa635486d08f7f) (w 0x1f8a3eec25b0fb9 0x169c2d288b90212 0xfbc02f80ff0f06 0x12dc05f8af69173)) (q (w 0x182c16688b90c62 0x17c3c185a70b52 0x22e607f8797094a 0x1cfa57bc9b101fd) (w 0x2fc06682ff0702 0x2bdc3f582290c5e 0xc443d483150e4a 0x12942d4860b059a))))) (q (q (q (q (w 0x1e5c45c81ed0b4e 0x17e07f805f0f06 0x169c2d484a51599 0x162202fc05f01fe) (w 0x33439540ff8dee 0x33439042298e8a 0x290c3a846f78e76 0x290e0f488829173)) (q (w 0x2a0a57bc5d70b09 0xbcc3424c258366 0x127c2af42f3858a 0x30ae2ee85f89853) (w 0x30c62db859f0ad1 0x952494c3811251 0x220c12a4c438b8a 0xa2c43d83e5126e))) (q (q (w 0x1b6a1f2c239047a 0x15a262dc07d00ee 0xdf417b4c5d970e 0x17242c24c5f81ce) (w 0x21541f24c618cea 0xfb442343e583da 0xf961f2807d00ee 0x15b42b48035170d)) (q (w 0x186430e82fd006b 0x21563018674908f 0x2e1e27b84fd0029 0x318e399837b0f15) (w 0x1aaa632c2830ce9 0x127c37e46ab807a 0x2aae0de8aaa98cf 0x28ba634c2990705)))) (q (q (q (w 0xfda517c8750532 0x121c52f4c6b83de 0x158c2cf83e494bf 0x18cc43a43e583da) (w 0x143449c4c6d8bbe 0x1416273850498e3 0x31ce55e89370069 0x1afe27b8b870d7d)) (q (w 0x31d627a84fb0ebd 0x4a2610c39b1841 0x17242c34c7780c2 0x31ee012898298f3) (w 0x31f630686190ad9 0x261a63fc28b0429 0x312c2da4987867a 0xe3e348838e9897))) (q (q (w 0x17f2405c1971015 0x6fc5564c818b76 0x2df61b38b7c955b 0x320e0db836707b5) (w 0xf625bec1b716f9 0x2df65be83af0562 0x32160e981d50469 0x2df2643c18d07b5)) (q (w 0xfe463c4b7d836e 0xb9c1a581e098f3 0xb3c5884c8985ca 0x2d361c68b4c9623) (w 0x2c8a3dfc3ef0f7d 0xdbe1b78383174e 0xdbc0e88ba7163d 0x91258fc59f0b6e))))))) (q (q (q (q (q (q (w 0x3643a24c8b84be 0x2f6e2808bda991b 0x1b0a647c1d31861 0xa3413446c383be) (w 0x324630f8ab484d3 0x2112649cabf1001 0x2116324868108fe 0x22b264ac6171569)) (q (w 0xf7c5f148ad835e 0x2f8e0ff868c87bf 0x7da64bc5bf1001 0xde43a74c9984d6) (w 0x15a401b8b4907ee 0x18b42db85990ace 0x325c2fa4b498aca 0x325e51685d316f2))) (q (q (w 0x7d464dc74f07ed 0x231631688c4993b 0x32122f0c5e10b09 0x327264fc715062e) (w 0x2d242b4856706ea 0x1cb431685650b6e 0x326c2b34b498b1e 0x159461885b703de)) (q (w 0x32762c78c9b8c5a 0x70422984770941 0xf6c2fe85f5038a 0xb1418b85b7106e) (w 0x2d242c78c9d0e46 0x25742eb885a993b 0x1fa264fc2c5193e 0x16dc2fa85db103e)))) (q (q (q (w 0x327c3b282c512ba 0x17c2c78b49193a 0x12f45ba8a80993b 0x2ad430f888a993f) (w 0x3272650c62d0b6e 0x85c18e4c9d8b5e 0x175c4ae4ca385be 0xb1464d8ca58bea)) (q (w 0x19543a687951046 0x16445a482430b1e 0x288264dcc9d00be 0x7b46394c9d83a2) (w 0x18bc1ba8c738622 0x17c2c78b491936 0x192c2ea89a09693 0x9943a78ab50bea))) (q (q (w 0x15a45f3856704d6 0x1e9c31685b70aca 0x326e2c782170b26 0xdbe3a8836f17b5) (w 0x2ad41b788910e69 0x195425283610b6e 0x326c3bb878b0b1e 0x17c40f87af0c92)) (q (w 0x22d42f043619692 0x1e9a1b7c63304aa 0x15a42b285e18b22 0x16dc2cb877703da) (w 0x18bc5a4805f0b1e 0x574279436186c2 0x17ca5a4c6130c1e 0x7e463c4c9b8bba))))) (q (q (q (q (w 0x329e325865c98f3 0x1482546c5991519 0x19346214ca98d2a 0x170c28086649887) (w 0x19a4621866a9957 0xfcc34a4c438706 0x17145f48882995b 0x2fa627f8c429107)) (q (w 0x2892621c1dd05c5 0xc5459b4a258a6e 0x30c63168c30966f 0x32aa647c1d9191d) (w 0xf8c43b4cab8c5a 0x21de4dd8a9887c7 0x28ea54cc5931801 0x26ec5ec4a3b8c6e))) (q (q (w 0x255632a895497b3 0x2df253dc31114f5 0xc541f24b7d862e 0x2fa63168be887cb) (w 0xbca126c24d0f35 0x183442342f38622 0x202e07e880a908f 0x20ca600c63118e5)) (q (w 0x13fc2f34833840a 0x2bfe1888afe8bcf 0x323a285c3150a15 0x18b41f24c738c5a) (w 0x239e1ad88e687cb 0x4b21f2c3e50a15 0x323e0d6850b80de 0xb9a657c3df096d)))) (q (q (q (w 0xa7c5d94cb183be 0x6ac0d887109767 0xa9436383629967 0x6c461783c10542) (w 0x1c54066872e985f 0x32de1488798996b 0x1cc265cc0790299 0x1cf265dc717019a)) (q (w 0x19e265ec723019a 0x145c44088d518f2 0x31e622883f69103 0x16dc31685651115) (w 0x2a341358be69117 0x222c396426b8aca 0x222e02f858f094a 0xdbe5d3889d06dd))) (q (q (w 0x2fda20bc4170965 0x16dc2b2856707de 0x227602f858f0c5a 0x3245f3c0db1951) (w 0x20d44208a5b05c6 0x12943f787e9059e 0xcf443f4cbf9376 0x76c65f882d1983)) (q (w 0x222c5fb83ef1086 0xd8444e85b70c5a 0xb3c42084c4905b 0x324650833d072e) (w 0x129441689bb1036 0x85c02f858f06c2 0x16443ca43619116 0x17c44e83611037)))))) (q (q (q (q (q (w 0x20b61f784b286c3 0xd8425281ed1086 0x266c12a43619116 0x250a420c62f10f6) (w 0x7540ec87730ba6 0x222e039812c9087 0x9a61ea826907b5 0x1ad244ec28d04a9)) (q (w 0x1ad24a1c34106a2 0xb924cdc34506ae 0x9641e24ca185a2 0x220265fc34b05d2) (w 0x131a440c5171006 0x116088830b008a 0x185c30f863918c1 0x31860d883c08223))) (q (q (w 0x9a61bd81bf04d1 0x52661c1ad15bd 0x12ac261415b82b6 0xe9c0fd88868957) (w 0x1634241805a998b 0x43c466440b8816 0x35434a45298a52 0x2a3206ac99b018a)) (q (w 0x7fc5034cc78c5a 0xb3c3a34cc9859e 0x17ec58684a09997 0xb1418b83d28943) (w 0x9ae2cc826a961b 0x167442d4ccd8b6e 0xde4400809290b7 0x230e12388c286f3)))) (q (q (q (w 0x125460f847f0bf1 0x25745108c2a999f 0x14bc49c436986d2 0x2e9c59182549857) (w 0x16dc30f864d1486 0xa7c3604a438b3e 0x2c8e29a8c6c8d83 0x1d563aa860913b5)) (q (w 0x2f021bfc37f1081 0xa841e149db9286 0x276e4ed83931783 0x21e228bc5171501) (w 0xe6c5e048798b56 0x2f060c987449503 0x318a15cc2b904a9 0x28cc3a6425184a2))) (q (q (w 0x318e0ff8bc89467 0xf124f0c9e10fdd 0xf121a8c351054a 0x30434b49a7934e) (w 0x269c2a44c6d819e 0x19242db8ab5067a 0x11542288566934f 0x334e30c884499a3)) (q (w 0x1c8a66ac5910fd1 0x33660d88cd78b22 0xc1648183050b01 0x103a3aac1050ea9) (w 0x240e2c1858500b2 0xe461c883410781 0x222a1cdc39b077d 0x6cc37a4cdb8346))))) (q (q (q (q (w 0xe5c3c441b38356 0x337e276850299bb 0x4400580150da9 0x16942c9857c99c3) (w 0x17544b04ce38b4e 0x258630984cc8bab 0x27fe069818313fd 0x338627a84fb19c1)) (q (w 0x169e2d385a51671 0x2ce61e9833b1441 0x29a262bc1fb18ad 0x55c1954ce58b66) (w 0x315c4c2830a82af 0x261616780c1019e 0x22262c288890b05 0x29b2495c2911255))) (q (q (w 0x1042673c64b09ea 0x28e42134ce980ae 0x7643154ceb8256 0x65437f4ced83ae) (w 0x1b40964cef832e 0x33ce1b0879099e3 0x17e267ac531183d 0xfbc2f84cf788f6)) (q (w 0x33ee467812c99f3 0x286267ec06d1815 0x20c0aa4cff86c2 0x18942c64d0181e2) (w 0x21d2681c637099a 0x248c0054d058c6a 0x29bc08a81131a02 0x13fc27d84d9038a)))) (q (q (q (w 0x442084a6f89ea 0xea41874d0188e6 0x19740e682cf03fe 0x13d427d8c751352) (w 0x133c491830f81e6 0x13d40e2855d1a02 0x282a683c4d909f6 0x133440083c70c26)) (q (w 0x34046838635132e 0x13ec26c81c50aba 0x2bb2505ca6f09ea 0x54005830f0106) (w 0x282c29885330022 0x13fc27d84d9038a 0x2c3c4d44a0b89ea 0x2bb426680f30a66))) (q (q (w 0x20c1f483eb059e 0x31d400880150016 0x13fc27d84d9038a 0x248c505863709ea) (w 0x236a505c4d9038a 0x76c5ef845508a2 0xb3c3d082e301b2 0x29fc41b833d06f6)) (q (w 0x13642ac852d17a2 0x12643af4455838a 0x29fc296845511b7 0x7145058bd10ab2) (w 0x1d7c24d8a0b89b2 0x14b453f8bd10e9a 0x11540e284d90ab2 0x18d431b830e88ab)))))))))) (q (q (q (q (q (w 0xfa41f58bd5099a 0x29c40088015088a 0x13ec26c84970a96 0xd142b8430f89ea) (w 0xc243d081fd020e 0x20d40ef81dd110e 0x26a416780d90752 0x14cc670865d17be)) (q (w 0x7144dd855d0a62 0x13d427f84fb09b2 0x34146818d068937 0x754222847308ee) (w 0x13642a5830f1416 0xc3e22a84f509f6 0x157424d853118e9 0x13640e28455061e))) (q (q (w 0x11562988ac2861f 0xc4c1ba8a331939 0xc3c16f862f097e 0x10444a28014861f) (w 0x216c4c780f10262 0x24ac57a84d917ea 0xac41ec829910c2 0x4c60e2830f062e)) (q (w 0x2f4224dc60d1049 0x15c627d854b8932 0x205c38e41318262 0x53c54380f30226) (w 0xe2c57a84d90262 0xc3c18b82b107b2 0xcc5c84131838a 0x714158892b0262)))) (q (q (q (w 0xce187831709b2 0x15c4222895d0509 0x71418b8ce70066 0x18344b04033861e) (w 0x71449180328263 0x185c4c4403389b2 0x15c60028116861f 0x133c26984ef0a75)) (q (w 0x177c2038b4289df 0x177e1ad8b208a77 0x2096095801b024d 0x26a42dc05f0f21) (w 0x71c05644818902 0x1ba402c8798815b 0x25861ac8c429257 0x12d401d801f07c5))) (q (q (w 0x2626093812d0976 0x2ec24e3c9c70785 0x209409582d5007a 0x264c4e38309061a) (w 0x187431484cc807b 0xfa41f584cc9417 0x29c63fb86d894df 0x15aa53fc05f0f45)) (q (w 0xb940ed860319ca 0x2ee2561c34f05d2 0x1d7a587c43308a2 0x1112590c5390a6e) (w 0xb146424b9189ee 0x2ee62db8cc69763 0x15725fac76f03a6 0xe5c4214c4389b2))))) (q (q (q (q (w 0x2e4627e8b90990b 0x16142e489631085 0x32140ea81d90c6e 0x3fa642c76517ea) (w 0x3fe0ec81d5001e 0x3fc31985290ee5 0x1d9436c8c850eba 0x3fe009800f0012)) (q (w 0x3fe07f85990ec9 0x2ea2294c5331a09 0x114c2224c85872e 0x3fa663c55d0ab2) (w 0x164c5f54ce58b5e 0x1b643fb80169a07 0xcf4009800f0012 0x196c30188629a0f))) (q (q (w 0x341c1c0876f03fe 0xbf419e83150dae 0x3fc0e981d705fe 0x243a687150db2) (w 0x33b2684c013001e 0x1bac31a8649188a 0x1b6400b89730ede 0x33b600780090026)) (q (w 0xe5c6818a0111a9 0x33b43734a0183fe 0x28cc0a381331402 0x1b6437580ff1a0e) (w 0x2fc009800f0012 0x29c2099c74d01ce 0xcf400780090026 0x4cc3a483151466)))) (w 0x3c3a680e7002e 0x99c0090026 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769950938648330244),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(19,7674638256168252850309),(25,1139534415212847257),(26,1099005867595169941),(30,262463238002880236610539167766),(34,51682885386247),(40,13825794191),(43,9076798002144061571207),(47,852055),(73,77078356160925530878091426),(83,14647012061239258005510),(84,7674552683927042113669),(86,68009752068149049088393352),(90,262462633392378466706752110620),(93,119859250946199),(106,262463237855265752723526688774),(113,69827176546369),(117,1652879341253935148),(124,8389353532),(127,12886237286),(129,1008898681883779112),(132,127006747828393),(134,1112492474403037332),(136,9261310487120478986302),(146,391830761445163016),(152,1103503968993730758),(153,73751559280387546025738292),(171,4501284810151336230941),(173,75566055071188231870718099),(176,8043649699386536173714),(178,138553499295900),(217,702640713217089569),(228,1135026966690889852),(229,1148549310646378630),(230,1035947774888738918),(231,27381252195),(232,16980082875),(240,1315075283132653572),(241,1315079681447600132),(251,810742502202318980),(260,10847144907794660253702),(265,95668787273862),(266,126455515504774),(268,2398355985748044619813),(271,1040432680737775752),(276,1144000077460652053),(278,35738289045529),(279,69827377856572),(280,572025878461669447),(287,105561505751093),(289,5838905369),(290,307041168638452088749129302044),(294,9076608801475580919860),(296,1139514613868953628),(297,8302030241949530955840),(298,102266259734690),(308,626471412655424642681155109021),(309,9003074084488598683816),(320,3355828239),(322,869298094524932256),(329,1144045712428351662),(330,72240106916522971331068040),(337,4362461201),(339,9372085499666516394080),(340,292766964148019217),(343,68723436593188),(346,58337681387915715420618897),(348,837766849014022289),(357,68726725025851),(361,2150098844208105591415719610859524),(373,9076798001593164652694),(376,671821),(377,77077212224100530763669666),(379,846777897163456660),(384,76471679362599595298521236),(386,4058752127208035762239),(391,1130522268155822230),(403,8389492787),(412,1148553159809392795),(424,292758717542432797),(432,2072663),(433,307041168527758110209454997532),(435,869298643609600157),(436,76473265890690621108625570),(439,42373970153603864579779157329649672354),(444,9408979023550479835298),(446,851279847053607069),(447,1139531664151920802),(449,1139514621251829917),(455,262463238002884740209226858500),(456,571992890763640861),(461,571992890830880815),(465,8523595835),(488,7121289988698641997972),(494,80273342496835),(495,3911115110478472429574),(496,70126220825214540153864254),(497,3911083585281550499844),(498,631416522502897520874376863892),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(507,13691822212),(512,1013416031178530973),(514,12027736550504854511622),(517,609136323133350497794323972231),(519,117661570228358),(520,126457663250566),(521,126458200121478),(523,7047102535),(536,15053020595190753755202),(538,923326993851793540),(539,1144037465621381325),(540,88255421988844984502124548),(541,932334193106534532),(543,869283249036984348),(544,986377388634980484),(545,68726725025845),(546,119860593524899),(554,8302007728900203085969),(572,9076770979996205965462),(576,122607224619151),(589,139104798736604),(592,631421359682109179315149471888),(597,51683154124822),(600,7969862734086948462728),(604,4563820564),(607,9335065917328211706009),(610,1338799984786681399450123550998534),(615,999917878962077846),(618,270245118056046617),(625,6376087572),(631,628947897159993720095716720790),(642,1008928926910218396),(643,53332622712861),(645,17593863929873),(651,8523620439),(656,14905446628856040955950),(659,6198808639032118452264),(660,1148557009174143191),(669,9408884439714182652111),(677,8302025743298578620569),(689,99517144965267),(693,129757942939812),(696,83573018345605),(707,1071984270166769830),(709,77078356160925530475372706),(720,7121127828872801714200),(723,7181492294),(725,468396903785209861),(726,468400752277233669),(727,843863),(728,292763115857453076),(730,200118431744044),(739,9003029034199143522468),(743,1648378493358686257),(744,1648386740299874350),(746,1108013067185807558),(751,68723033743385),(752,126456722956352),(754,126456656355462),(755,631425892895669293448812560541),(760,1139531665157562388),(778,69827377741886),(798,563001636575395866),(800,69825498669118),(802,1139532208941039644),(803,571992890361118765),(809,74357940935341591244529842),(814,981897982156013608),(821,139104060407996),(823,4026966041),(834,140203706269886),(835,963869838073323654),(837,1751936540138848260),(838,8523137049),(839,1751958533056086060),(840,1787965337157812228),(841,869298093920936096),(842,1823994134176776196),(843,1842008532686258180),(844,7748447747163028619411),(847,3219749),(848,3252517),(850,3350821),(851,262474118076930293647676858374),(852,10884056434532395089986),(853,252559716987521837668862337028),(854,1769972931565568044),(855,14352044320389790793794),(856,1783483730447679532),(857,14942340130748496445506),(858,1819512527466643500),(859,1842030525603495980),(860,1176501089039917271056484411686916),(861,1338760365869130634451910846971913),(863,68010231742057156204273716),(864,797212457570738214),(865,2576128482901506729126833940480006),(867,69825297096763),(868,3252551),(870,1013429776952918153),(871,274854729019115366590001463342),(872,14610298737421724516418),(873,9408708773487171616928),(874,80273342496875),(875,756685010740740136),(876,864771401797632064),(877,1134987379439861884),(882,274853519207743932435632537604),(883,1143994578694602878),(884,17114652870),(885,963850593599782998),(886,1035908187637710950),(887,684627416702812184),(888,1008886589873487968),(891,1008892088639291413),(892,657604719426961424),(896,1134992872366907445),(901,139103389122724),(905,139103321890973),(910,810728206269186100),(915,103912372183065),(918,15436415081),(923,2150098844208105591415721020260358),(928,9335047902374241239068),(931,56628204609558),(933,3557105669),(935,139101979844796),(937,140204511649982),(938,56630687834137),(940,76169411014207791055470740),(941,14832672933),(943,981897982156111924),(945,8523265057948307865736),(947,4094124070),(949,200118431686700),(950,139101979811997),(952,495453140528119846),(957,130857454805197),(962,1639378988470599724),(967,8523538485),(972,17114652838),(976,4026966036),(981,495453140528185385),(985,6510272537),(987,69823350931488),(989,69823350874141),(990,129757942939685),(991,139102986248261),(992,1148547662855143593),(993,9408979023552426016954),(995,67623992074276),(997,810733703222796349),(1001,1008905282778824725),(1006,29140413980717),(1010,134156258173124),(1014,436884902143926289),(1016,810739200848347188),(1018,4362567712),(1019,4362567709),(1020,4161232934),(1021,8523849822),(1022,6308945942),(1023,8389492804),(1024,1148524020670759074),(1025,69825297276990),(1026,9002880402216092672153),(1027,9408812373322977894598),(1028,468430990793293846),(1029,4362510361),(1030,8523849825),(1031,140203706269907),(1032,8254898198),(1033,69825297104918),(1034,51682885394454),(1035,4161183766),(1036,224307687555116),(1037,126455917649972),(1038,9408839395470833500310),(1039,1040471),(1040,58337607600939420448153748),(1041,130304208502836),(1042,17593863946245),(1043,101167217795220),(1044,139103792021700),(1045,833265441161150488),(1046,1613906),(1047,69827176415297),(1048,68723503702052),(1049,57181517258799),(1050,3557064724),(1051,16980345020),(1052,833250047998459944),(1053,262470492037476332793191841836),(1054,1148556451766411303),(1055,1139548159443738805),(1056,9335043392732535292066),(1057,127558852305022),(1058,1148557009710866622),(1059,1112516663658848420),(1060,139102986543292),(1061,139101979771037),(1062,6641553030194527731764),(1063,7895931627206777421888),(1064,8560158546095726952584),(1065,725165861937872960),(1066,69826370846771),(1067,139104194724048),(1068,1139534415481462938),(1069,117659824619572),(1070,8302007725051375820960),(1071,8560158546095726968968),(1072,9334921797191997825177),(1073,4362485798),(1074,4362567728),(1075,69823350849574),(1076,7121289990348647751840),(1077,65288783381671362859958405),(1078,53332153090118),(1079,6510329921),(1080,69823350833184),(1081,69825498456112),(1082,1148557009711120606),(1083,15717068780756244143063044),(1084,144297005627674729323015748231728120111110),(1085,1139514621721690274),(1086,69827377741889),(1087,4026966052),(1088,8560329651540653170750),(1089,1139538264241963181),(1090,869294245831483545),(1091,4161183782),(1092,74357719601440902301991080),(1093,22542136057876),(1094,122604070346817),(1095,69823350874150),(1096,5503361053),(1097,8523235366),(1098,8523259942),(1099,8523849788),(1100,557107),(1101,6912983127),(1102,860289795288826018),(1103,130857454665901),(1104,1148555905367113890),(1105,1071984268556165296),(1106,98966515687445),(1107,15905824890),(1108,9003056067339631960186),(1109,8523620384),(1110,436871705521209361),(1111,10133946406),(1112,68727664648261),(1113,1220676),(1114,1040433780048076967),(1115,3557064729),(1116,9002839869818438942748),(1117,8389492756),(1118,869298644079460514),(1119,8389287996),(1120,8389165116),(1121,12886466733),(1122,139103792021668),(1123,9002839869819446468756),(1124,1148541614467260561),(1125,3557031961),(1126,69825297129494),(1127,92368640614409),(1128,5839003686),(1129,56629009915929),(1130,69825297104934),(1131,7895855029175781105673),(1132,17593863831559),(1133,8302016732800855998516),(1134,1148557009711120574),(1135,3557081110),(1136,2147688456),(1137,9076770979996205047831),(1138,62870636653085369849487502),(1139,8389042205),(1140,9371909852130196578344),(1141,7674606730971398152334),(1142,9371914347487110922366),(1143,35737685082141),(1144,68723033915421),(1145,4362510374),(1146,1220690),(1147,7084252354570109820981),(1148,8254947348),(1149,1099005867595505828),(1150,1071986468787191953),(1151,130857454641328),(1152,468400752277372953),(1153,74357719601440902302318798),(1154,77076142290422957662797969),(1155,16980590653),(1156,869299194036486289),(1157,74357239914028594649227462),(1158,17114833116),(1159,68010194790013415992754316),(1160,869298644079460476),(1161,69827377504309),(1162,869295895300382880),(1163,314470321470415540720478142508),(1164,12684615805),(1165,1108016365787996326),(1166,7969822193993922060423),(1167,8523849815),(1168,5503590471),(1169,1013428677844263072),(1170,8302021240249377882269),(1171,7969822190145161576581),(1172,9334881263145278742681),(1173,17114652807),(1174,846777897163235461),(1175,139105000128700),(1176,846777897163456533),(1177,9076843046387410083975),(1178,9408911461310067622054),(1179,1022420481855627428),(1180,140204511650014),(1181,1022418282630906004),(1182,9408965512751396298927),(1183,9335065929974206136480),(1184,1067447680156934276),(1185,14905446628856040898589),(1186,8302021240249378193558),(1187,8707800057628622971040),(1188,9408852906269715513494),(1189,127008023036070),(1190,468418346275381265),(1191,9298023808193663434908),(1192,828761849185075333),(1193,9408852906269715611798),(1194,1139518469944688692),(1195,9335151509363249086587),(1196,9408947493955041632418),(1197,85772108734599),(1198,1139516821281816738),(1199,1135011022027219100),(1200,562979093835259945),(1201,69827377872958),(1202,9408947485158747242658),(1203,9298194926832661831741),(1204,98966516727829),(1205,1130537662727880868),(1206,1013431976714764495),(1207,1148541614803321039),(1208,5839003701),(1209,8389140509),(1210,9408879913571211092130),(1211,4161159193),(1212,9408708773486836179104),(1213,12012994585),(1214,9002857885867424759941),(1215,4563640345),(1216,53328260309000),(1217,37387422310420),(1218,8052379075887457743594241323638805),(1219,7121271971551084273725),(1220,3911061066180949385236),(1221,6510305312),(1222,8523595801),(1223,98966516703367),(1224,631417429234187251788138356884),(1225,4160954387),(1226,69825498669088),(1227,1148557008100319422),(1228,17593863929875),(1229,14905446626656480772125),(1230,468430992672604201),(1231,8523726945),(1232,981897982156210240),(1233,62870636594536924620849285),(1234,8523227183),(1235,9408979015847454973984),(1236,1144034165945630846),(1237,22542136057863),(1238,16912310332),(1239,869298093987987519),(1240,1024107),(1241,8389099579),(1242,8389091357),(1243,9408965508355497582782),(1244,69827176046639),(1245,67),(1246,4161060884),(1247,743151115872550920),(1248,32038895664264827462058000),(1249,6509895705),(1250,468430990793490473),(1251,292768063793922070),(1252,27491079413798),(1253,9408708777335999340706),(1254,8389009453),(1255,8389140539),(1256,6510329881),(1257,468430992672219143),(1258,9408974506756511072358),(1259,22542136057861),(1260,869298644079050780),(1261,14905446628854698606621),(1262,12818202662),(1263,1148545463832150192),(1264,17046528094),(1265,69826371149918),(1266,69825297129531),(1267,140203236507838),(1268,572024229798355023),(1269,572025876515348512),(1270,108312969494662),(1271,68723839295520),(1272,468430988847120392),(1273,9408947485158948569250),(1274,1148555359436914878),(1275,5503164441),(1276,4362469408),(1277,69827377766462),(1278,2147688468),(1279,52231030611993),(1281,9408947493956987895931),(1282,1144020420103487504),(1283,3355754521),(1284,1148557009711014095),(1285,999917878962077875),(1286,9408978994413287415970),(1287,8389271629),(1288,32947139699609123953328172),(1289,32947139699609123953328189),(1290,33551602663459632861003820),(1291,14905446628855839596585),(1292,981902380337037398),(1293,4362387481),(1294,745540),(1295,9335151509363249086651),(1296,106115355779234),(1297,999917878961037335),(1298,1148538315932745878),(1299,1144052852139499615),(1300,609131789255712101704511144070),(1301,119688342092277903713206338),(1302,1148544911525945506),(1303,5172640922157994983524606187921570),(1304,626471413061253001856599474333),(1305,1098981675520778292),(1306,1035907085978312785),(1307,9261364504478491115668),(1308,9076798001593969074199),(1309,70126220933327874010955926),(1310,12684599364),(1311,7121271974300132548756),(1312,869298094524858513),(1313,1139548708326940834),(1314,16845348972),(1315,468430989316923428),(1316,8191327264457340993574),(1317,69823657410009289765077124),(1318,69827377872990),(1319,66498484090639526938181777),(1320,1148555360443285679),(1321,1148553159809417339),(1322,4362485785),(1323,6510207008),(1324,574473697957081921931403395206),(1325,56629211316271),(1326,56628204453895),(1327,114912320618564),(1328,9408902454111483855017),(1329,15905824828),(1330,1148538315999994054),(1331,5172623582532897679568863211520038),(1332,563017030878896181),(1333,131407076188294),(1334,16980590812),(1335,609133602681357510002217107588),(1337,554003234286264358),(1338,127556503502957),(1339,2550317075),(1340,756683908745666600),(1341,9408708771837098868896),(1342,50780529785106249844572200),(1343,117660629925952),(1344,571992889958408224),(1345,6509821969),(1346,68727664689229),(1347,7969822190145161560199),(1348,140202632265839),(1349,1099005867595309229),(1350,134156258173092),(1351,6678478045741919027240),(1352,4362510365),(1353,10810269458237556883522),(1354,869299194305118383),(1355,68723839180832),(1356,56628070391816),(1357,47834259308569),(1358,869298094323605664),(1359,8302034753247350628505),(1360,8302034753247350333593),(1361,436884899660742676),(1362,140202632265903),(1363,6510329885),(1364,6510272541),(1365,1013431976714281105),(1366,77077322904561673680732317),(1367,846776247090618516),(1368,9076870068535266394247),(1369,140202833731774),(1370,16980590780),(1371,828761848581095571),(1372,8523368657784919343254),(1373,1139540462862344349),(1374,869298094323605652),(1375,140204712665261),(1376,12818202649),(1377,8560172024452035813396),(1378,68010047216058627024666772),(1379,4161183769),(1380,2064491),(1381,292768063391268881),(1382,67076786634805),(1383,8523259929),(1384,8302034753246813757597),(1385,35735805804552),(1386,8191327264457945718919),(1387,53330676531248),(1388,6510092336),(1389,68723839246361),(1390,1013430876934611104),(1391,17593863946257),(1392,68723033743380),(1393,140202632142911),(1394,10939777126),(1395,14026547294),(1396,1130525566757953671),(1397,8302034753247350726816),(1398,4381478367606713826228097866858628),(1399,14966317181),(1400,69823350931481),(1401,4362567705),(1402,1139516820744904864),(1403,9076843046387410395302),(1404,968373436022988947),(1405,9408852908468806017232),(1406,9076798001593970114583),(1407,70124818832140790737944736),(1408,1071986467646464175),(1409,8302007728900203028615),(1410,1144013269855035457),(1411,7969714099905477402633),(1412,69823350931504),(1413,9408852908469007302810),(1414,869299194304995481),(1415,628944875140655633598753669294),(1416,69823350874134),(1417,9076798003793396162695),(1418,562985691106394148),(1419,17114833084),(1420,62871706577752443885592712),(1421,7121168376110975983637),(1422,140204712566941),(1423,1139524516520935581),(1424,9408843898519966613556),(1425,1148557008704381135),(1426,436884902144081949),(1427,1148545462288638128),(1428,53332622835737),(1429,609136020754362200886062203014),(1430,53330676531260),(1431,9076798003793396162710),(1432,13154754729),(1433,15944596504596),(1434,65289927187903518518485139),(1435,8560104494653659881605),(1436,619028357324096069213833412762),(1437,76473560916982665657426068),(1438,51682885287958),(1439,6509797393),(1440,7121271967703197057160),(1441,9408911461862038323398),(1442,71939646596776409890603142),(1443,314468809833471633322033012780),(1444,9039904516195933970589),(1445,1148541061422694496),(1446,1819512527936544812),(1447,1842008535035191302),(1448,981897982155882520),(1449,51682885484569),(1450,67707741933633084106899592),(1451,6510329873),(1452,67707741933633084106915988),(1453,8302034750497363271830),(1454,68723033915437),(1455,47834259144711),(1456,794711),(1457,1765472083670319150),(1458,68723839320093),(1459,5172623572859092951346105104695334),(1460,8301827550826086908040),(1461,1148557009576632508),(1462,106115422920873),(1463,1148557008301646014),(1464,9002961468658854166676),(1465,1139538264241643693),(1466,139652338819167),(1467,85771571437601),(1468,140204712976574),(1469,262463237744553761984097738756),(1470,9408708765239559299225),(1471,490949539357368390),(1472,684626312559861784),(1473,9408911438763300356128),(1474,140200484135007),(1475,1013431426018943123),(1476,9261373532570748764310),(1477,631423777755100336306609701014),(1478,8301904132363334844569),(1479,6510272577),(1480,1013431426018992285),(1481,69825901010985),(1482,13691822245),(1483,9408852905719624155286),(1484,7121298999746992775321),(1485,1013431975707672733),(1486,1139538264174731440),(1487,1013431976445812881),(1488,68727664549933),(1489,999917878961823879),(1490,999917878961578119),(1491,102266461036706),(1492,69826370846742),(1493,1747420847360221188),(1494,1013398437112578076),(1495,1144037465621504206),(1496,1044941228771451043),(1497,6789163017631221293095),(1498,1134986279256858705),(1499,262470492037476332792856092678),(1500,16980435108),(1501,163426221028544491710826299398),(1502,1008926177124515936),(1503,262470492037476332790507159556),(1504,1144000075715584033),(1505,4949373464363045048728027246149656),(1506,869299194304995488),(1507,7121298999746992775313),(1508,495453140527923222),(1509,12818505781),(1510,69825901010991),(1511,76473561164705936614850716),(1512,8302025743298779947161),(1513,67103352950413652806238343),(1514,549710667369995814319500083332),(1515,9408965512753544028359),(1516,15717068780757343856017412),(1517,9335047910077265846336),(1518,8744770122914773704864),(1519,981897982155915292),(1520,65288229979346952348926097),(1521,69825900912665),(1522,7969912282480754557081),(1523,2150098845719558045365482402496518),(1524,1139534412461129885),(1525,4685941425713019625513),(1526,9999654948),(1527,1013398437112283152),(1528,55617081744409742328144007),(1529,1220695),(1530,15503483004),(1531,712772),(1532,8781460923787038916660),(1533,55617081739906142700634246),(1534,1826903),(1535,56629010014249),(1536,1044941229039984809),(1537,10133946421),(1538,9076901588234025877654),(1539,8265123243004034801759),(1540,2576175541549621358745259415650348),(1541,13745371881480),(1542,29138736037896),(1543,8523620432),(1544,8523137046),(1545,88519209394236),(1546,122106119944511073196294188),(1547,1842008533156143110),(1548,427876600894357521),(1549,8302025743848535761041),(1550,1148555359906750654),(1551,1013431976714690720),(1552,572024227247915055),(1553,8523849836),(1554,6510092305),(1555,13691822229),(1556,1013430876934242449),(1557,1148555359436939483),(1558,69823350833181),(1559,172884047579947012402277855221646461468697),(1560,139103388901540),(1561,69823350833177),(1562,468430992672546863),(1563,5503508489),(1564,2150170653798360943369593620054020),(1565,8389492827),(1566,122604069830694),(1567,572013783833624617),(1568,37387422310425),(1569,8302034750498034417817),(1570,1728532),(1571,126457663250575),(1572,130857723289776),(1573,4021867631414518071340),(1574,105010273001497),(1575,2150098845719447346883892655210500),(1576,6510190624),(1577,13691822217),(1578,468418346275381273),(1579,262463237744544753136515039236),(1580,163845),(1581,9297920205609078169724),(1582,9003056067341846872196),(1583,55617266207344130883035289),(1584,436884902144081945),(1585,495453140527947798),(1586,572024227046481959),(1587,1013424827203485712),(1588,9335128966624020021405),(1589,112163407863973),(1590,15089733919008555704326),(1591,10805321822),(1592,140204511649887),(1593,16979927203),(1594,9335065932723052249140),(1595,13745371906055),(1596,14027366532),(1597,270245117183557637),(1598,135805256892580),(1599,126455716831366),(1600,127557308907693),(1601,58337459990954185596313753),(1602,69826370871318),(1603,869298094524989473),(1604,88253983147315782721110020),(1605,307041168638452088749129244700),(1606,1144000075715223573),(1607,35735805788177),(1608,16980402364),(1609,1148557006153965730),(1610,16980566204),(1611,9408979015856448610466),(1612,851279296895164548),(1613,1062977069368598703),(1614,1139516821214732450),(1615,17046446167),(1616,32989308690452),(1617,101715026550825),(1618,626468995062089370050976153762),(1619,9335183018066892357672),(1620,2150098845719558045365482201071620),(1621,139104999809181),(1622,1823995786665541638),(1623,32039855003058992589193222),(1624,238718270792957957),(1625,702645111263600673),(1626,89620667891733),(1627,140203236253871),(1628,65287897906426778783719557),(1629,756690509506084885),(1630,1035913686403563541),(1631,292763115857379348),(1632,12684009508),(1633,35735805804561),(1634,69822545518633),(1635,68010268689595097966469280),(1636,56628405936153),(1637,56628405936150),(1638,9335151506612389576872),(1639,8707876633667238756512),(1640,1099005867595538637),(1641,1148557008435798206),(1642,139653412798569),(1643,126454038601752),(1644,8486186878780624609313),(1645,292756517713813524),(1646,1144006668691431464),(1647,1135030266232406171),(1648,1139534415615606891),(1649,58830784634918),(1650,12886237271),(1651,16980386011),(1652,609136020754362200886062203079),(1653,4990022472863264538348699038982152),(1655,105562780213273),(1656,184665178586120209),(1657,139102583685172),(1658,1013430876867518624),(1659,1062963875161890992),(1660,1139531656634736660),(1661,756683904383131668),(1662,22541666271249),(1663,1139530566855147724),(1664,1035947775090065607),(1666,1148557009174118615),(1668,9002875888718846525464)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2579618,get4 s2579618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2579618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c31789730edd 0x1d3436c80e70266 0x4ce009800f0012 0x3422457c395115d) (w 0x1d3467281330c62 0x14e422241338e2a 0x74c3854a018a6e 0x7fc479470b83b2)) (q (w 0x1b6407f86d714e3 0x33b6009800f0012 0xd343b7884b0e5d 0x340e3d0833d069e) (w 0xcf41a7884b0edd 0x1ac435081e09a0f 0x1af41564d098ed2 0x81c348819b055b))) (q (q (w 0x34241c688870782 0x33b410b875704b2 0x23bc3978d0710fe 0x296c68180c901b6) (w 0x4cc36c80ff059e 0x2194009800f0012 0x1b64477872f1a0e 0x4c0078009059e)) (q (w 0x104451246bd8266 0x2f82676c00f088a 0x2ffc184874901e6 0x1be426c87a1017e) (w 0x6340cf819b0ec2 0x1bac07f83950782 0x1c5467282cf0db2 0x4cc009800f0012)))) (q (q (q (w 0x33d4673844497c3 0x1d2267ac4ff0372 0x1dbc1cb8bff18e6 0x1b645f080ff069e) (w 0x4cc00780090026 0x29e06480a69a07 0x3cc6768d030ee5 0x4cc2b98395102e)) (q (w 0x339437586bd01fe 0x3c00480130db2 0x1524247883a9a07 0x1d5c0cf898b1a0f) (w 0x296c68184630ed2 0x1dbc3978cf50ec2 0xd3c1a6833f0696 0x4cc16786bd17c2))) (q (q (w 0x1b6407f8ce50dd6 0x1c5400780090026 0x81c201858081ff 0x1af625484b48267) (w 0x30d441d4be18192 0x1da43ab8605094e 0xb9c191825f096a 0x109a672c2cf0f42)) (q (w 0x74c5a04cf58b22 0x60c2a44b4183aa 0x104426b41838a82 0x1a0c34286210bb2) (w 0x18f43b74d038c6a 0x1cbc1f184310eda 0x339406c80db169e 0x62c6818a01088e))))) (q (q (q (q (w 0x1d5c079810b030a 0xe2c2c885730ed2 0x3c00983a90dce 0x36400b41858012) (w 0xf6419e81b70f42 0x1d2418b82c5161a 0xe2c0c2830b03fe 0x1bac16780ff0e2a)) (q (w 0x3c00980090b5e 0xc5c2cf8bb0830b 0x6145ff87578e92 0x10420c2c0ff0e2a) (w 0xcf445f476988e6 0x18c405f8a33096a 0x1c5407f8313104e 0x12d2500c76f0e9a))) (q (q (w 0x6145004b0d917e 0xdd43178a329763 0xc4c5d88ce58e9a 0x1c5407f81850e9a) (w 0x2ec628e8540830b 0x1be41c581c11211 0x2d0436b807117fe 0x240098cf500ba)) (q (w 0x6141fe8489001e 0x1d72484c0ff0e2a 0x339450045af8b5e 0x278a484c90901fe) (w 0x7fc3d5857d08d6 0x299466349e38b96 0x7142d784d90a66 0x1c5407f89090ec2)))) (q (q (q (w 0x3c0c284630822 0x29343b745af8ae6 0x14961b085251403 0x1bac019852b1401) (w 0x16bc3b985cb0a4a 0x2400989090ec2 0x61407f8715001e 0x164c4f181848a4b)) (q (w 0x3fc29283170dae 0x3c00980090e2a 0x24262dc85f88b5f 0x1be467682c9093a) (w 0x109c26080710dd6 0x1724234846f0c0a 0xc2c2c0857f01e6 0xb3c2d786e707fa))) (q (q (w 0x1b5c38e81ff0b26 0x118c29283170626 0x240098573030a 0x61607f8715001e) (w 0x23ea292c5331885 0x1d320ecc1d903a6 0x2fc0698cb51676 0x16be08d81d303ae)) (q (w 0x34c2d7862f0e99 0x1d341898ce48b5f 0xc4c0738a3e91f7 0x278e0e9871501fe) (w 0x110453784d9180d 0x1a52500c4350876 0x303251fc0c301a2 0x1aa41044b3b80e6)))))) (q (q (q (q (q (w 0x14c402b420987f6 0x1aa6296805687f7 0x193c328836f1685 0x24e42e9859d0c3e) (w 0x91c1d7838686df 0x127c60d4b41865a 0x22b607e88ac9687 0x301e17280db03c1)) (q (w 0x303607080e90dd5 0x306e03c80750dd5 0x310e03b807d0dd5 0x32d6155819b0789) (w 0x1fa22eac4070ba9 0x11fc2674cc79296 0x1cc4f8447f88f6 0x184020812a99cb))) (q (q (w 0x18dc203890a99db 0x33d622885f89217 0x3426131825d0789 0x17ea46cc06111b1) (w 0xd1c62b4b45968a 0x34361678b149a17 0x1f92687cb3f1381 0x31ae3168bb918d6)) (q (w 0x20dc19e8cf91881 0x34462968b2e99f3 0x344e18882c50469 0x152268ac19b1595) (w 0x167c2fe4d17941e 0x44c2694d198b72 0x34762868bd49a37 0x139c23a84530ebd)))) (q (q (q (w 0x139e14d809c88eb 0x1c7268fc32d0765 0x2602690c1150226 0xa6412a498180e6) (w 0x349640f87909a47 0x2902693c51f0f39 0x2b743af4a418376 0x34a6673892318ea)) (q (w 0x156246dc49511b5 0x1afe4918b9b0d7e 0x348a470c18f11c1 0xcb42fe85fb04e2) (w 0x1bf40388a9884e3 0x1bf44b48cf09a47 0x7140e381bf0e32 0x1b454c4cf1831a))) (q (q (w 0x34ae286854480db 0xf5a696c3af14a1 0xb5462b4d2f86ce 0x6dc4bc8c829a63) (w 0xe841d380b492f3 0x34d60c987329a67 0x17a69bc3670e65 0x21342924d398b2e)) (q (w 0x1e5269dc3b50f26 0xa7c51682c91a46 0x166447f4d238e9a 0x1e4c24c8d3a9a7b) (w 0x34fe0ce85489a77 0x3506243849d0dfa 0xca427280b309c5 0x96434786af0d16))))) (q (q (q (q (w 0x2a64111869d1066 0x1e341f984190872 0xff40ff85970f2e 0x16ac05986908653) (w 0xca450e84b70da2 0x17fc30283fd060e 0x2f242c081330c0e 0x174c3ca81ff0afa)) (q (w 0x1e342dc85f90b92 0x350422385970f2e 0x348c69c87911a76 0x174c62443298f3a) (w 0x340457e830c8873 0x203c2fc838b0c9e 0x139631a86850cfe 0x1d7c07983f91449))) (q (q (w 0x17242ec8bc90b02 0x10e43ca81ff09ca 0x27cc59085970b76 0x1d3469183291642) (w 0x34e43c8879d0c6a 0x1e4c5b385448653 0x24c0c68cf10f36 0x31341e983d9067a)) (q (w 0x18d43a6831d03fe 0x164c69c87910f3a 0x1e5410b83290e32 0xb2403686fc8127) (w 0x1c643ca8093053e 0x27443c9406d8652 0xca438c850d0a66 0x24e69c87910f3a)))) (q (q (q (w 0x6340c78d3707b5 0x91c18e80fd0256 0x28b4039809313e6 0x18d4194871900da) (w 0x1e4410b874d0f3a 0x257464e406d9a72 0xb7405e4093856e 0xb7631b85d4817b)) (q (w 0x1042194c5b90fc9 0x139a21cca651626 0x18434844838906 0x136442d44e580d2) (w 0x11dc23a887489cf 0x1e4c24385411a4e 0x153c2a98d288b03 0x121c60745d599e6))) (q (q (w 0x1602345c5d50f26 0x1754345879d0c6a 0x64c2a4458199e6 0x1d7c27c8733090e) (w 0x160463a879308a6 0x16dc63587748b03 0x2f622eac81b0b2e 0x13043fe80230086)) (q (w 0x1306406879a8087 0x206a345c5810f26 0x140c27584751272 0x1a2c3ce858108a6) (w 0x1ba4495840e8ffb 0x1e743e58896881f 0x1dd446d836f09ee 0x1e6c23a874d0b2e))))))) (q (q (q (q (q (q (w 0xdbe3fe881b0b02 0xf641968b310711 0xb1441c83db17ca 0x4924aec78b0eea) (w 0x1c644b481a100de 0x236c27b873312ba 0x153c2c084530b2e 0x1ff424f86fd0aa6)) (q (w 0x2b7a092c36f0f22 0x25720d0c0f30342 0x1ccc0d0871912e6 0x165c46d86bf165e) (w 0x127c37e81250c6e 0x1ff42a785531036 0x16043cd845308ea 0x1c44ae8718824b))) (q (q (w 0x1f2c1fc842700de 0x1e4444b8637099a 0x13a449c805f0f3a 0x236c37e84eb09ee) (w 0x121c2a78553093e 0x16043cd845308ea 0x24e43ce41a1824a 0x13a60cc854886df)) (q (w 0x13ac1b781a10d15 0x160422981a10a06 0x1f2c3fb41a188ea 0x13a624384e886df) (w 0x20e2345c3f10975 0x147c3ce897900da 0xb241da87190e9a 0x2bf60cf878a8ffb)))) (q (q (q (w 0x15242a08d350ffa 0x1bf2274c4e9090e 0x121c2a484e9033a 0x13a64c78bd2833b) (w 0x245c1f8894d12b9 0x225c1d4867506ba 0x1da4532879d0c76 0x121c3c6897309d2)) (q (w 0x138424f86fd08a6 0x1afc39989b511b6 0x1e4c2a984750a9e 0x6843ca8125033a) (w 0xf7a274c5810f36 0x109c254840307fa 0x25a403784b50976 0x1bf427084e90e32))) (q (q (w 0x154c24f88db0d7e 0x1e5c0ce87930a9e 0x1e540928475090e 0x203c403419d8342) (w 0x11d61cb8d328343 0x496092819d10b5 0x67623b84730341 0xc2448b86091509)) (q (w 0x11de31d839701c6 0xda439987f70f15 0x49427f8c75067a 0x19dc31c8a6d156a) (w 0x1e6c2db874d0752 0x25a40d1898886d3 0x13a639987970e32 0x267a2c0c9d314b9))))) (q (q (q (q (w 0x324c42246bf8b92 0x147c4c647fd8c6a 0x10de2198436908b 0x34124a6c2c9178d) (w 0x12da4aec5d90a72 0x78e0f183f30042 0x150216ec59905b9 0x15524c4c51b0912)) (q (w 0x31d42998ce711b6 0x2cb24c7ccf309ce 0x4ec2664a5d872a 0x1ec4d14b2189ae) (w 0x247440d84e680f7 0xc5c1da8793109a 0xb14641491d841e 0x3c24d1c3170e9a))) (q (q (w 0x52c002800d02ce 0x2d9e18b805500ee 0x2d9c0e08b3f0df9 0x268c399491d923a) (w 0x1e6a48ec20b123a 0xf64430838b13f6 0x2df44d1879d0562 0x1ccc0db83170e9a)) (q (w 0x54c690885a9347 0x163c42f44e789ce 0x268c3c984e710bf 0xc5c0028733036e) (w 0x217a273c91d00ee 0x217e48e8077062e 0x3408a80f10295 0x4942ac40f1800a)))) (q (q (q (w 0x3c442d491d8aba 0x59c03b831710be 0x2a0c37e40f189ce 0x63442681c109cf) (w 0x12ca078c3b501e2 0x27ca42fc0d107c6 0xf7c25949a38c6a 0x2ae62068ab89507)) (q (w 0x1cca5b3c2c911f9 0xb240574bc786de 0x14345754be58382 0x14b4298875e95d7) (w 0x10a40378c669893 0x319e12d83c2989b 0x19fa0d7c1af15bd 0x96c01e4adf8c1e))) (q (q (w 0x1924517868298d7 0x320e19a889c945f 0xc6018845b07ed 0x17ec33f8651174d) (w 0xcb4133889c88b7 0x7fc1dc830c913b 0x233c0944c939532 0x1c7c0658738993b)) (q (w 0x3ec1c740cb8f22 0x18c4545438f81ea 0x1cc2cb84249517 0x7d41fa856e99e3) (w 0x7cc2e343f58c62 0xd8438f45c78c62 0x349e1b0877c9a47 0xb8c38088f70f59)))))) (q (q (q (q (q (w 0x34ce0cd870491ef 0x1ce269ac6e10ed5 0x18f2478c7d511e2 0x112c41d463d894e) (w 0xf141e0865f04f6 0x2ee269bca97139e 0x1d6e2db87e50eb6 0x219a1c8c3911a0d)) (q (w 0x8341be4d078c06 0x211c55787590b0a 0x159431881ed006a 0x2b921bec59d062a) (w 0x2b923acc671030a 0x344a69cc6710ae6 0x234c3a687490b3e 0x74c69c8765102e))) (q (q (w 0xe2c3ac80fd03aa 0x210c2c887648eb3 0x1d6440048438b1e 0x24e414688a08eb3) (w 0x217c25d4d3993be 0x1c76257871c90bf 0x3ae2e789a501d5 0xd4c1df825d0cb1)) (q (w 0x308c2258b7e84bb 0xe5c1aa83be8b9f 0x120614b8480934b 0x14925bfc4ff1555) (w 0x12b43544525838a 0x346e2578d1a8d53 0x2c7a0cec5390339 0x31cc5214b1f98e6)))) (q (q (q (w 0x31ce3168ccc9487 0x9c2134c4ff04d1 0x14e40d04271913a 0x28562d28a148343) (w 0x339222cc459161d 0xe4c4e34b0f8b2a 0x28062868a00938f 0x1f9a666c9b11a6d)) (q (w 0x34c3cd4ce58b22 0x16cc3de4d378e52 0xd3c1f784431062 0x2db445a8d128f7b) (w 0x22d62b28a8b03da 0x1ba2689c5b30fc9 0x54008800b07d2 0xa2c44449a99352))) (q (q (w 0x30aa69dc5f70b0a 0xd4c01e4c2b8c9e 0x25cc3a2403d832e 0x350e27b8ad09a83) (w 0x1612154c3530551 0x18cc30f88a10516 0x125424c89a88517 0x163c2e98c2b113e)) (q (w 0x2962124c2490ce2 0x12641fb8005005a 0x16ec59881e90bfa 0x91c124872d057a) (w 0x32dc45042498b1e 0x210c2e989390d0a 0x13dc47b49a98ce2 0x1c6a598c2cf06c2))))) (q (q (q (q (w 0x2c560dc8729162a 0x20d405f80d302f2 0x2c2c19a838502be 0x7b440d82cf1662) (w 0x193c33f8c7d03b6 0x127c00883f70122 0x163c1b084950932 0x1d6440789a90e5a)) (q (w 0x17c1248bfd0d0a 0x2c2a0afc005001a 0x2c540b943859662 0x142425a80bf01a6) (w 0x6e447b4b15859e 0x2c544b7855b09ba 0x206c16783850022 0x2442b681db03da))) (q (q (w 0x320c306861907ee 0x116c13885b9058e 0x140af85f30bf6 0x163c2528361097a) (w 0x1d6440789a90e5a 0x19c44218bfd0d0a 0x7320afc05f0492 0xb1c04c43858b22)) (q (w 0x125424285fb052e 0xb3c1b088f68133 0x116c598815a88b7 0x7b40f7881b0882) (w 0x17c1c2872d03b6 0x56c416856c82b7 0x193c33f860d0c32 0x104c3bd8099070a)))) (q (q (q (w 0x12f4342875902be 0x19c4421858f094a 0x9245fe89a90e5a 0x164439e409980be) (w 0x17c209c89102bf 0xc40bb445b894a 0x2c2c31280350ada 0xcb419a84f71692)) (q (w 0x18c447a82fe890b 0x1294242845b1036 0x26a42ec83850b1e 0x954199832d17fa) (w 0x210c12480990bb6 0x3ba199c05f0ce2 0x2440ba81770372 0x3422d8b311556))) (q (q (w 0x7b40f7815b1036 0xcd4196833303b6 0x228412a872d0eb2 0xe1433888430bb6) (w 0x2ff44d480990bb2 0x116a048c05f0492 0x13dc209415b82ba 0x7b440d815b1616)) (q (w 0x176c12a872d094a 0x26a404c85d9070a 0x92404889650c36 0x17c338884317fa) (w 0x17a40028a5882b7 0x31f42b483f7005a 0x2594306861902b6 0x19c4421858f0122)))))))) (q (q (q (q (q (q (q (w 0x9245fe89a90e5a 0x1604c85db00be 0xf940dc845b1035 0x156c2aa84dd0286) (w 0xb143388843097a 0x1cb400284991a32 0x17c1248bfd1352 0x7b4448881a8123)) (q (w 0x13f422b815f0ad6 0x1cb400285b90122 0x12941248bfd1352 0x3172002c05f0b1e) (w 0x1594318810903da 0x2662cb87868123 0x17c25284171535 0xf645e5879c82b7))) (q (q (w 0x71418b88b5058a 0xb42f4823c82bb 0x7b4048837d0ad2 0x2c142b286310212) (w 0x1e24421858f06c2 0x2463d7805f0b2e 0x1ebc04883151609 0x163c395878902ba)) (q (w 0x17c2cb800502b6 0x207c3f94091923e 0xd8404880050213 0xd8448f8ce48123) (w 0x1402f809119aa 0x8bc130887e800b 0x91c4a7409186b2 0x4ac0808c1682b7)))) (q (q (q (w 0x10c4272815d825a 0x26620f7c51b1456 0x1a40308697182e 0x143d1415d82ba) (w 0xdf64e482208667 0x245c14384691429 0xe1630a8a4d0a82 0x13521f2c59f1801)) (q (w 0xc8c184441386b6 0x3a41e84417864a 0x16dc4b58ab488b7 0x14cc02b44858c5a) (w 0x31e469d40578c6a 0x18dc0fa81ed09ab 0x16643f28a8d0aca 0x69c56544e58c62))) (q (q (w 0x19c06881288bd3 0x13fc0de8c2880cf 0xcf457887e8837b 0x1c8c5bf884b0a66) (w 0xd843e781bd09b2 0x6f43b687a6837b 0x7342988b7e837b 0x6f61b087cf037a)) (q (w 0x1f3c0de852d16fd 0xd843e741bd86c2 0x734298896c8be7 0x10cc5748b2a839b) (w 0x1eda30dc6210c2e 0xcf41bd87a70336 0x1c1c32487e91096 0x339c0e68cab037a))))) (q (q (q (q (w 0x33e20dec5f309fe 0x1c4c3ca81cd81a6 0x6f426c872309fe 0x11ac11841bd8be6) (w 0x20b60b488968463 0x22d623484671499 0x23de1a7819b0781 0x1f5248bc34f0789)) (q (w 0x7224a7c4d9000a 0x6742ae496b8932 0x1564229855c92db 0x26a667481309333) (w 0x10924e4c3df0849 0x7fc4044a2b87f2 0x21c43f94a598b26 0xbf42f6860d0d02))) (q (q (w 0x22741c382d90662 0x2cdc119829f04ce 0x3a40f582f70ede 0x7e418641eb876a) (w 0x7ae3d6839503d6 0xe5417b833d0779 0x7ac3c382ab03ea 0x70c386818d01e6)) (q (w 0x5540dc81c50f5a 0xf620f5c94f01d2 0x1b6a133c2c5062e 0x1f7a1dec0e901c2) (w 0x17b63d68005171e 0x25d454dc5bb0eb1 0x33943b782c50f82 0x17b602f81090bda)))) (q (q (q (w 0x1f9c37483f910d9 0x4242f687870b26 0x143ef84a500be 0x17b64a78ac48213) (w 0x8442c380530539 0x35441a45878b32 0x1d436d40d590fe 0x44c36d47c180f2)) (q (w 0x14741ef486d822a 0x12a428380390976 0x3a447a87430db6 0x158c55780bf01ce) (w 0xe544c583c1067a 0x1f9a4a7c7eb033e 0xc1c36d81ff1256 0x7d417d82cd05b6))) (q (q (w 0x297419e82f70c62 0x1eb44a78787072a 0x314428e86b292eb 0x129c0cf89db0a0e) (w 0x25d407388f50e86 0x1f143f5894f0f0e 0x141c1b149758f5a 0xa941508a5d13ca)) (q (w 0x1fac4a788710f0e 0x147c3d6819f05be 0xd8a4a7c9750fe6 0xf0420b825b84b6) (w 0xe540cf83c3138e 0xc2416b8c56958b 0x1fdc1a88341061a 0xe543e287eb0f0e)))))) (q (q (q (q (q (w 0x289c2834acb8322 0x2c5618a894e960b 0x1a0251bc60f146d 0x2cc608487d50c6a) (w 0x1f7c58a83c914f5 0x1dbc598867f0a66 0x2cde08487d50c6a 0xa525b8c61316e1)) (q (w 0x1f7c58a8911079a 0x1b6c0a8815503d6 0xbdc51b8b3718b6 0x13c40b14b37862a) (w 0x2074197816d16ff 0x2cdc0898699166a 0x2dc417b81090faa 0x2dfc2684b37862a))) (q (q (w 0xbf4197816d0c1a 0x54462d82db0d32 0x2dc417b81090faa 0x289c2a2416d862a) (w 0x4dc0f587df065f 0x1f540c6816d10da 0x316a0b6c3150212 0x2cdc0b68155166a)) (q (w 0x5b618a81090faa 0x1dbc3f98a7b12e9 0x2a9c4ec4699862a 0x1a643388a27162a) (w 0x2cde0c6832e8d33 0xf3459b82951661 0x28dc58a89110792 0xa5618a82f70d32)))) (q (q (q (w 0x13643ef86990292 0x4243ea82f702da 0xa520b6c1ed062a 0x54426c87df03da) (w 0xc540b6811500ee 0x253a0b6c1090faa 0xc542a48bb50382 0x311402b4295831a)) (q (w 0x1b6c05f81090faa 0x5b40a180e901c2 0xf8a34cc2950fbe 0xfc41f988030a56) (w 0x1fcc1ce84bb096a 0xe405f87eb0d32 0x5b407480e10db6 0xa543ef81c50f5a))) (q (q (w 0x17344a187f6852b 0x2ae429587e70d66 0x180425188030cea 0x1a661ce87c50fd6) (w 0x24463b786d312e9 0xa540a984d90fbe 0x316c18a80e910da 0x4243ea816d01c2)) (q (w 0x129c25483de9287 0x23d425d8989129f 0x13643ef89430fe6 0x1b6c01c829502a6) (w 0x3a4070886d18b6 0x1fac18a816d017e 0x12d20b6c1090faa 0x150214ac4bb129e))))) (q (q (q (q (w 0x52c3e08bb5144e 0x1fac4c48295017e 0x45401c800d0fe6 0x109a4a1c1090faa) (w 0x1804245867b08da 0x1c3425a82950752 0x2e943e080bf0a1a 0x13640a9814f00ba)) (q (w 0x2643f589430fbe 0xe400687f302da 0x122e08487d5022a 0x12dc4ed81071959) (w 0x14ac34c8191119a 0x53405f80e70e86 0xe43e287eb09b2 0x345438687c1022a))) (q (q (w 0x1f540b68787072e 0x10bc215800d0212 0x1f9c206894a8857 0x146c46a81f903fe) (w 0x4243ea842b0fbe 0x10ae0b683970f0e 0xbc441d82a510e5 0x279446a880303f6)) (q (w 0xe5c32087c50fd6 0x5b43c387df0a3e 0x122c18987ad0856 0x2fc14a442f8fe6) (w 0x10ac21784d9029a 0x1fac68a870d0f82 0x45401c800d0f0e 0x1eb41cb81090faa)))) (q (q (q (w 0x122c3f9816d0626 0x7242dc83f48857 0x101c2688b2f0c4a 0x2fac3f386371496) (w 0x1f543b784cf07f2 0x5b404c87870212 0x122e2cc891a885f 0x4243ea86370b92)) (q (w 0x19ee0fc81ff0fce 0x10bc28688d50cf2 0x1fcc1cb816d0f0e 0x2a041a88390885f) (w 0xe4628381ab0a36 0x7ec52e825b10e5 0xe4451389e511aa 0x10bc26c87df0c82))) (q (q (w 0x1f5416f87c50fd6 0xe5c0b687870212 0x21dc25a425b8fe6 0xb5c0fe842f9596) (w 0xc2418680190c12 0xe5c12d80f310da 0x4243ea811b05be 0x96e0b687870fe6)) (q (w 0x2a0a34cc02b0db5 0xc3430482d703fa 0xea429585230612 0x289c3ef85ed01e6) (w 0x1fcc21583bd0fd6 0x1eb4189816d0f0e 0xea4409487384b6 0x235248dc0f31027))))))) (q (q (q (q (q (q (w 0x1f7c1d4899f0cf6 0xc4c439891b0bda 0xef43f9825b0f5a 0x96e0b687870856) (w 0x315c11143bd9222 0x78c06380d7083e 0x1a8425384e3143a 0x122415086b10d66)) (q (w 0xf0c1a889db0682 0x6ac592854918a2 0x31e3e287eb0a0e 0x105c3b3804117b1) (w 0xa8415283f306c6 0xf041e184b3096a 0x1ac21443418a7e 0x42c36883df0d22))) (q (q (w 0x2b14289851d020e 0x46c3e287eb0682 0xef418987ad018e 0x26417882df0f0e) (w 0x28ac26b434182da 0xf8c25183df00d6 0x42c28683410a3a 0x262c4378c51020e)) (q (w 0x18d43f5819f158a 0x1eb406381090faa 0x26412d83bd0626 0xd0616f816d0f0e) (w 0x1eb41a8c3130da5 0x96c3b7886f077b 0x144c28e86d08857 0xb5c34882f10856)))) (q (q (q (w 0xc2400c81fd0c12 0xd04079886d061a 0x4243ea87c50fd6 0xef21a0c16d0f0e) (w 0xd0412d876f072a 0x12bc4a943418fbe 0x10ba1dec4d90226 0x182416b80190236)) (q (w 0xe54186830903fa 0x21b41a887870f5a 0x5b416f876f01e6 0x10ae08487d504b6) (w 0x1884299847f0cfd 0x18d426c842b12a6 0x4243ea825b0682 0x1f041fa8082885f))) (q (q (w 0xef40b6814d17a6 0x7245ee89530c4a 0x18d42158d11085e 0x1f5426c825b0a66) (w 0x128c47a83410212 0x136412d842b12a6 0x96e1a081090faa 0x2e94257869916e1)) (q (w 0x4dc0f5434189a2 0x96c08487d510da 0x1f7c5828742826f 0xaac38681c3036a) (w 0x7ae0c687f310e2 0x203c3f385c90f55 0x252431083f91272 0x2640f5853312a6))))) (q (q (q (q (w 0x1f540b6878704b6 0x1d0a0f5c7ad0212 0x1fb438681b5018e 0x96c3c382df072a) (w 0x31e0b687ad0132 0x4da1fac3951a29 0x13640f5825b0272 0x31c3ef81090faa)) (q (w 0x5446958340818f 0x1f5431a8313031a 0x31c0e287df0212 0x2ed42a1413784b6) (w 0x128c40e81eb8a1a 0x1f540e0818d11ea 0x31c0e287df0212 0x254209bc13704b6))) (q (q (w 0x1c421383f91416 0x1e1c08487d5176a 0x1c34189816d0132 0x31c0e287df0382) (w 0x21b409781eb04b6 0x63408487d5026e 0x31c0e287df0382 0x18a4463412f84b6)) (q (w 0x143431884d71346 0x1c4213854307f2 0x4bc0a1813b176a 0x4243ea876f0c6a) (w 0x5b404c818d0f0e 0x1f7c0e0870d0626 0xcbc12d80c7038a 0x63406381c50fbe)))) (q (q (q (w 0x28841ed409984b6 0x1e6c0dc8bc6818f 0x21343c9853319e6 0x236c44f8d38825f) (w 0x1d342e98c2b0d0a 0x4ee2c7881b026f 0xf020b6c1b10a91 0xb0c15c41eb8686)) (q (w 0xae630989a884b7 0x140a161ca3f0d69 0x34d2197c433087a 0x57421843418d6e) (w 0x10c42da8c3a82bb 0x6ac4ca442b8dc2 0x119420243918722 0x305c21284290d96))) (q (q (w 0x19c4036411f823e 0x150e4378792885f 0x9d22f6c50d0a66 0x1a2c274467b8062) (w 0x31d427f846312d2 0xda2345c83709d3 0x14cc3ce850d111a 0x9f4539865686d3)) (q (w 0xe641e185b504f2 0x1b7c4f78a971076 0x295c0ae43998d66 0x32e20aec98b18a2) (w 0x33342a445b581ca 0x195a365c3550d33 0x5723e0c5410896 0xfc462a415d8332)))))) (q (q (q (q (q (w 0xea428f8c3e8fdb 0x1e7441b8c730f2a 0x17e240ec775085e 0x4942db80930d7e) (w 0x10bc3ce874d103a 0x123c3f646bf8eea 0x1e7435f84c08fdb 0x10be3c98775085e)) (q (w 0x13063ba859710b5 0x15fa35fc5970ee9 0x128c302830b1472 0x2f64649481d8c12) (w 0x10640b685490356 0xd02436c403082a 0x17fc52d86571742 0x16ac436857f0c0e))) (q (q (w 0x7fc40e84b50966 0x1f921a0c9cf0f2e 0x1a243078639114e 0x16642b288890522) (w 0x174c25987f107de 0x1a3a2bfc79d0f2a 0x1b7418387f18726 0x21b61f9876b18ae)) (q (w 0x15943748a5f1a75 0x16cc43685d30b32 0x180425486571742 0xd043ca857f0c12) (w 0x1e7431a85ed0d7e 0x273c260878d0f2e 0xd06406878b0eea 0x17243ca86370915)))) (q (q (q (w 0x219c07181f903fe 0x219a245c6090c02 0x255406e81ff05ae 0x1abc1f783f30d36) (w 0x122c17884b50966 0x19043cb878d0722 0x7ba06ec989072e 0x6c461787ed1326)) (q (w 0x19042cb878d0f2e 0x1e5c1c880dd072e 0x1dd43cd84c10f1a 0x19244838a5c81bb) (w 0xd043cd80dd0f3a 0x3763c9842f0f16 0xf7a0f7c80d0f25 0xf7a059c0b313a6))) (q (q (w 0xc34184820705ae 0x159c2c885610166 0xfbc2cf862d12aa 0x1e5c25a84b31046) (w 0xf8a059c79b01ba 0x108c212848f0036 0x15e44a587948683 0x1b3a217c1f907f2)) (q (w 0x1e5c2ea8591088e 0x10bc1a0448b8f1a 0x1041ef82950916 0xc1c18486750506) (w 0x2cc30486010952 0x1e4c32089890f2e 0x2ce1d481ef0f36 0x216a0f7c5b90bed))))) (q (q (q (q (w 0x163c440442f8166 0x2cc3c8842f1036 0x1c62059c3a90f26 0x1cca217c7930f66) (w 0x3743a68b7d1552 0x10bc3c980b30f3a 0x10bc5c7878a885f 0x6ac365442f8f26)) (q (w 0x2df455387328917 0x3743a685430f16 0x13063c980b30f3a 0x150e0c98b7d0e65) (w 0x1c643c6879702b9 0x130626085618f26 0x1e7406e859f134d 0x1e6c2bfc7930166))) (q (q (w 0x3743a68b7c8bdb 0x17de2b080b30f3a 0x11f404b871d09ad 0x1434059879d0c6a) (w 0x10bc3c88d210982 0x9dc04e469b8ac2 0x1384512883b00a6 0x3484045869b0ebe)) (q (w 0xb1c475807b015e 0x124c37e807f036a 0x345c2a4848708ce 0x15fc3cd89cf152e) (w 0x1e5c39985f70f16 0x1e7406e87930f1a 0x1e442b084c10166 0x9cc4a0407b885e)))) (q (q (q (w 0x1d7c6238a2484e7 0x10bc3c880b30f3a 0x1e2c4b9879a8bef 0x23422f89a3121a) (w 0x1a6c1398a610bee 0x1434059879d0e9a 0x1e4403d81670982 0xb1c05788eb085e)) (q (w 0x2362b080dd00fe 0x3e42a484670d95 0x9ce2bf879b06aa 0x37410b878d1072) (w 0x1e4c2b0807b0982 0x234017814a88bf 0x158403f845f015e 0x17b2017c0dd058e))) (q (q (w 0xbc0e0878b12e6 0x9ca017c07b0ac2 0x1e4c03d84c10f1a 0x1e4c01784e680f7) (w 0x2362438548805f 0x2fea017c793005e 0xbc690807d03ce 0x3c416289a3048e)) (q (w 0x1d3422f807b0f16 0x1e44059879d01ba 0x1584260850d085e 0x1e4c3a68542805f) (w 0x1584059879d01ba 0x1e4c0178afd005e 0x14cc26c891c805f 0x1ee01780050f22))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c679895d131d 0x4bc0dc813b178e 0x2ce017853d00f6 0x172423f80f31751) (w 0x236c2aa8c7517f2 0xdbc14f879b19ce 0x1ccc1cb802f10e2 0x2cc3ce84d906d2)) (q (w 0xbc0dc818d0f16 0x1e6c3e587b681bb 0x6340dc80dd19e6 0x1e2c059879d005e) (w 0x2cc3db879c81bb 0x3c639981910f96 0xbc67984d91a51 0x66c2918398825f))) (q (q (w 0x206c37e86150b9e 0x11f420388eb0f2a 0x1e343cb84cf07f2 0x494059879d072e) (w 0x13dc3af84631892 0x1e6c078802f09fa 0x148c23b413b825e 0x258c4e38a15119a)) (q (w 0x28520f3c39703d6 0xc34291828308ee 0x196c1a18353119a 0x118c09d80f312c6) (w 0x1e3427e84f70ebe 0x3c431d8397005e 0x2cc3ce812f0f36 0x173c1fc894481e3)))) (q (q (q (w 0x285441d80f30b22 0x66c15181e713d6 0x1854237863b04ba 0x1bf4270839712c6) (w 0x22342ab849f11b6 0x1e6c017878d0f2e 0x3c4059879d025e 0x374059879d1a4a)) (q (w 0x143c840b38f16 0x1bf206ec02f09b2 0x3741fa8369173e 0x1dd401780050f22) (w 0x2ce3c580dd0166 0x159450a82771111 0x172423783430b32 0x258c12e8615112e))) (q (q (w 0x18dc3c583970c76 0xbc00287910f2a 0x4ee639883681e3 0x1e54078879b09d2) (w 0x3c6059878b005e 0xb54347869d03c5 0x219c12c82a10c12 0x3c40ff8b0f1532)) (q (w 0x1c643ba879700e6 0xc32078c78b0166 0x7fc2c98beb1446 0x2d4c3c841e7872e) (w 0x7ae017850d0a66 0xbc0f58599026d 0x3c43ce80b30e32 0x286a078c78b072a))))) (q (q (q (q (w 0x1e5438c813783fe 0x2cc3c5877501e2 0x19c429e824c81e3 0xf20f5c635005e) (w 0xe2c01ecaf301fa 0x1e343cb874d12ca 0xbc29980b30e32 0x852126c78b0c6a)) (q (w 0x8d411e82158096 0x9ce15e859f03d2 0x3c4059831b049a 0x1e520f5c1eb0bb6) (w 0x7ac126c7910eaa 0x7ae05987190f16 0x1e2c059824d0e31 0x236c2cf85fa849b))) (q (q (w 0x19fc328864f174e 0x7ac12685330c6a 0x7ae078802f0e9a 0x308a126c4871899) (w 0x2fe42fa831b8b66 0x7ac3ce80f10b3e 0x21c40d686fc86d3 0x2cc38c829f058e)) (q (w 0xda41b7c78b01e2 0x12da1b4c1eb0f3a 0xcf430083c1023a 0x1efc3458c850cea) (w 0x17244b1879b09d2 0x7ac3ce839706d2 0x2cc38c878b005e 0x47c47c41eb81e2)))) (q (q (q (w 0xe5c64286750202 0x172412685fa823f 0xdbc5ce85d5023e 0x1e341b084e90f7e) (w 0x15cc0598719005e 0x1e2c07881eb0b3a 0x4042718cae823f 0x219c186811d0c12)) (q (w 0x2854075828310e2 0x273c23783971326 0x18ec4b1825d0c2a 0x1e5c1cb811f0f36) (w 0x15cc05987190f16 0xa7c116411d83d6 0x174c46d83950bf6 0x167408e879d1856))) (q (q (w 0x2cc38c80f103d6 0x33aa059c02f0f16 0x1bf4256806f032a 0x14cc243849f11b6) (w 0x3202078c635005e 0x14cc3a689a30582 0x167c059802f0f3a 0x1dd40028791024a)) (q (w 0x1b601780b300da 0x14cc05982491345 0xbc3a680050f22 0x47e0c689fc823b) (w 0x3c4568855b114a 0x1e44299811d00da 0xbc059879d000a 0xf7c10386ce80db)))))) (q (q (q (q (q (w 0x14ac29184b307e2 0x19dc33a82830c12 0x2044346899312ee 0x1e343cb80fd0752) (w 0x40463b406d80da 0x247208ec29501e3 0x4bc3cd80dd15de 0xed4426807b0f3a)) (q (w 0x1c64017853d0166 0x1bc605402f80da 0x1ee1f184b680db 0x19cc1ab8469168d) (w 0x129c22487a11006 0x36444884bb0c02 0x2a9c39c40b38a82 0x24c25f40dd8f9a))) (q (q (w 0xf6c5ba8c6e824b 0xf4c50681250f9a 0x1d7418983750126 0xbcc28680dc824b) (w 0x213c1e488ab0fae 0xdcc1da818d038a 0x2bfa097c3e50eba 0x1d741f2812f0b3e)) (q (w 0x6c2c88428825f 0x12ec507869501d6 0x21c44dc883b0d6a 0x42c0c083df13d6) (w 0x18ec12e8963020e 0xe7430a85230a56 0xa0c542883a81d7 0xc24186860905aa)))) (q (q (q (w 0x18ec12e896301d6 0xe7430a85230a56 0x7ae0fd837c81d7 0x17e2116c0d90f41) (w 0x176424a8685113a 0x13d427d8a190a6a 0x1d7453685b7156a 0xd4401742498c92)) (q (w 0xda629a8c1e849b 0x174c2b285991111 0x235c54c436f8c66 0xba1bec29f0592) (w 0x234c3e743e5917a 0x1ce2217c77d06de 0xcf41bd87a101b2 0xe2c5ff87ce88bf))) (q (q (w 0x24c41b83d70eb6 0x1df422f875d0c5a 0x1c0c26e8b4288d3 0xc5c38f88cb032a) (w 0x11a422f82c507b6 0x33fc5218ab488ef 0x117c23b84f509f6 0x3f4036445f88d2)) (q (w 0x11de5b6802e88d3 0x11f627a84fb1431 0x1e8225fc375005d 0x22f41b3802f0196) (w 0x32e19e811b0eba 0x130629785351431 0x19d226ec0cd1619 0x138e1cb81ff1a0e))))) (q (q (q (q (w 0xfee35483fb0021 0x139e2b285991515 0xafe1b882bf07ad 0x190c16a83a10655) (w 0x13a60d883c48657 0x185433a846f1421 0x155e10c887e8a87 0x34422b0c3a50d55)) (q (w 0xb5c698457f8226 0x17b608487d48bab 0x17de1ba809307b5 0x173410288330511) (w 0x26ca140c3a70502 0x9fc6454289868e 0x9fe1858309082e 0x19de31a8537165d))) (q (q (w 0x7c22481011871 0x152409684a9094e 0x12d44bf8545024e 0xcea00fc1a5019a) (w 0xcee12a87591142 0x1ce2224c0050fad 0x1450c468b800a 0x1aa600287ce8d37)) (q (w 0x143be8cfd0e05 0x2b616480ac8d57 0x1f041c2817d0c79 0x147c30a86c70a8a) (w 0xe1661182630c76 0x116a357c0990e51 0x261c44b41f183e2 0xd843e6445b8c2a)))) (q (q (q (w 0x1b3e3ad8a6c8d7f 0x2a37ec3610e71 0x5ca38cc4fd09ee 0x3e4365471d99be) (w 0x12ae28784aa8d97 0x2f9a287c34f0f41 0x2c4417182e70216 0x28ea399c2cf1376)) (q (w 0x2c4444780f303f2 0x73c5a782948e9b 0xc320e7c9bb159a 0x17564dd83090baa) (w 0x15623aac4991341 0x1d7e39a8bad04a6 0x1dd64dd83591a15 0xad648289cb0569))) (q (q (w 0x1dd606480db0ee9 0xfa23c5c50d10dd 0x1e1a38cc719170e 0x1ce2293c7770a4e) (w 0x242a3c6c7a306aa 0x3f456947918946 0x1e561b087a28f27 0x183c0988bd70571)) (q (w 0xae61f78ac28263 0x15542ae81b90a11 0x1fc2219c43d0866 0x14b432e438d871a) (w 0x1e5e1b9802e8abb 0x15c23cdc5370cb9 0xdc417c4007800e 0x2a1c36b457183e6))))))) (q (q (q (q (q (q (w 0x1e7625880e7125a 0x14e4403847b10e9 0x2d7c5dd47b38c6a 0x196c3d08601018a) (w 0x316167835b16ba 0x6340e08a790a91 0x7c017871706a2 0x1d243c1877911ce)) (q (w 0x19241bc8ab48f7f 0x18d43df87870f97 0x1e243a48aa90efa 0x13e44ae865c8f7f) (w 0x1fc669387ed8a02 0x16fc2de879b13e5 0x1d243f8866b12ba 0x1e6e693863506f6))) (q (q (w 0x1fc63a485bb1345 0xd4417f897b0e2d 0x7cc13a816b02de 0xb041bb87490c62) (w 0x13cc3a489a3005e 0x193c341838b095a 0x5ae39887f10c6a 0x1bec0b7c4931a7d)) (q (w 0x13440a381790112 0x1c5c0798979036e 0xe2c0b58ac7102e 0x18d4256864f0d06) (w 0x268c160873106ee 0x2fb40bc41478e92 0xed44bc81b71072 0x5e40dd88ce82d7)))) (q (q (q (w 0x6640958127017e 0x76c0b5871701fa 0x17041bb808f04ea 0x5ae3a489a30582) (w 0x4d40c681270e2d 0x2ec0bb8175017e 0x16ec2fc40bb81e6 0x20aa0bac473026b)) (q (w 0x22417c86fb035e 0x2ec0d0417784da 0x3cc40b802f02ee 0x188c1c5817509ae) (w 0x203c33f86850c1e 0x51c0b5865d0bb2 0xddc1258635076a 0x1d244d182c10e62))) (q (q (w 0x14f422985028177 0x17e431c88a6828f 0xff4238416b8cfe 0x10ac04a851d0912) (w 0xabc0538b4f0d62 0x76c0f9802f106a 0x1704047813304ea 0x19743c0872d088e)) (q (w 0x5ac2e485d90ba6 0x1e1c3c18779028e 0x20e204ac2570c6a 0x6041ed8717102e) (w 0x15040c1818d0332 0x2520a3c3b50a92 0x268c16083770f36 0xd0425940958e92))))) (q (q (q (q (w 0x135c1ef829507f2 0x51c07981070912 0x20e439688170266 0x17240ae871712f2) (w 0x24e433f838b0f02 0x138425684eb0d06 0xddc16080bb012a 0x1d243c187791346)) (q (w 0x25631a8731076a 0x18f42448bb70529 0x1de42a2854102f6 0x197408584470f06) (w 0x18f424486b28177 0x15045ae817d0d6a 0x205c1cf83a50a8a 0xd4401782cf0176))) (q (q (w 0x1d243c18779036e 0x1974223879b0f0e 0x6ec1648b188177 0x1742a38487119e) (w 0x1c5c0cc80fd0256 0x14e429b865d0176 0x25639880950a1a 0xcf41b9866f005d)) (q (w 0x60c0c088168177 0x1e243df8094828f 0x1de444d8208812b 0x18041d287c10f06) (w 0x12ac2638b3d0612 0x43c40a80450986 0x1df43cd87870a32 0x1e243df8731012a)))) (q (q (q (w 0x2564be802e808b 0x5d603480cf0251 0xf5c1ec83730639 0xafc18e83d882ef) (w 0x81410382c28343 0x7e43cc8780835f 0x182416a84b5035e 0x6841c58977061a)) (q (w 0x11a437d81c701fa 0xb0412b87830ef2 0x1df429987491346 0x1143bf8789000a) (w 0x1da453241a18236 0x126432e8c2b1626 0x13640e285251246 0x14cc31a81a10e2e))) (q (q (w 0x1143bf80050efa 0x24c401740458f12 0x6be1c288968343 0x5f445a863d1075) (w 0x15043e082630756 0x308c30a865b0a8a 0x147c102c3a30c76 0x92e415802e8413)) (q (w 0x1cb2136cce70cb9 0x17c3be42bf85ba 0x196c5098c228587 0x144431d85cf0683) (w 0x147c43743518a36 0xf61ca803c86e7 0x554543811314f9 0x2b721c2c1c1029e)))))) (q (q (q (q (q (w 0x11c6491865d09f6 0xcf41ba87a1005d 0x13ec2de8cbb0cd6 0x32ec08e43758eda) (w 0x11ce23187170f06 0x125423984ff15a1 0x2c0434044738a62 0x39c01744ab8bb6)) (q (w 0x10f429b843881cf 0xb6e16d802e8873 0x1f1a189c313005d 0x34241e28a6904b2) (w 0x166c600443d8696 0x13ae0ce85248987 0xba0f2c1e5005d 0xbe401744f3900a))) (q (q (w 0xbf617e802e85f3 0xba17dc2fb005d 0xdc4017436586ca 0xbfe17f802e86e3) (w 0x3ba17bc2f7005d 0x38401740ef85be 0x3a6074802e81c3 0xba28cc62f005d)) (q (w 0xbd4017462f8c62 0xc46188802e85eb 0xe2218ac315005d 0xbb4017438985be) (w 0xb6616c802e85db 0xba1b5c36b005d 0x7b4017436d86da 0x7ce0f9802e83db)))) (q (q (q (w 0xc720fac1f5005d 0xb7c18c431d85be 0x7de16f81f68633 0xba177c2ef005d) (w 0x12c401743818702 0x18c648a802e8963 0xba3b4c92d005d 0x2544017479b90f6)) (q (w 0x1f0649b802e8f7f 0x257a3e3c93b005d 0xc0401747f185be 0x1a1e343802e8603) (w 0xba401cab7005d 0x162c017480593b2 0x1b4e369802e8b17 0xba403ca0d005d))) (q (q (w 0x2af40174815951e 0x208e557802e9037 0xba415ca9d005d 0x20fc01748219042) (w 0x213657c802e907f 0xba42dcb1d005d 0x1c4c01745638ac6 0x21b659a802e8e27)) (q (w 0xba439cbc3005d 0x264401742a7854e 0x1f4e16f87d290eb 0xba179c2f3005d) (w 0xb7c4b4487b910a 0x221653d802e9103 0xba446caf5005d 0x22e401744018802))))) (q (q (q (q (w 0x436086802e9137 0xba413c827005d 0x211c01748a598be 0x229e494802e908f) (w 0x9aa45ccb73005d 0x2104017426b85be 0xdfe1bf802e9083 0x32621e8c3d1005d)) (q (w 0x278c01748bd85be 0x233616f8d36918f 0x4ea2e3c5c7005d 0x1394017413b85be) (w 0x26604c802e85bf 0xba272ca37005d 0x1abc01748d796e2 0x17de2fb802e8d5f))) (q (q (w 0xba092c125005d 0x4bc01748db981a 0x7c60f8802e825f 0xba273c4e7005d) (w 0x15c401742b5856a 0x1e763ce802e8ae3 0x1e8a017c4c3005d 0x10e20ddc1bb14aa)) (q (w 0x3344fe44c389b2 0xdbc3e748eb831e 0x364189830086df 0x33408e48f5817e) (w 0x112459187ce91f3 0xc2418583a9040e 0xa5425a86090216 0x23d43e8847d08c6)))) (q (q (q (w 0x1d743e888f90e3e 0x11f423184ff0d16 0x241625f883691eb 0x1a2a22fc8f508be) (w 0x7140df8d2311d6 0x23ac38f445f88be 0x23d60df868b038a 0x241e1ed833d0cb5)) (q (w 0x2ab4224863b058a 0xc5c09782cf11e2 0x23d422f85ed0eba 0xcf45608bc4825f) (w 0x1c7c47a82cf0cde 0x10043454911825e 0x1c7c184860913ee 0x11241d48911025e))) (q (q (w 0x1d7448888f5110a 0x4be097871f01fa 0x98c3d887d11421 0x18ec33a846f0cb6) (w 0x17b430a85231846 0x86c051440188be 0xc1c0c48181014a 0x2a1422786090612)) (q (w 0x4bc3be8401141e 0x17245b387030c2a 0x308c2d9863b0cea 0x28e1d4845f0bda) (w 0x29645a8231084d 0x62605187990891 0x21d4200c0fd0e3d 0x7fc0c487ce889f)))))))) (q (q (q (q (q (q (w 0x1df43b3818983f2 0x6243be48b5825e 0x1b141af4189825e 0x1c7c0668101147e) (w 0x182425a80bf10ea 0x6244438307061a 0x1ec43ae83b504c6 0x22d419e80a30892)) (q (w 0xc1c3ba844e8313 0x22ec1938811017e 0x1d743e881890cae 0x4bc3be845f0bda) (w 0x62619e80a30892 0x23d43ae824d0801 0x315a200c0a30892 0x36c06489611366))) (q (q (w 0x113e16788870f42 0x113c20088110cb5 0x17b43d887d10312 0x626097877d08be) (w 0x1d740ff8a2d0f9d 0x113e4a686aa8803 0xc2c0ff87530f9d 0x17b432d86030c72)) (q (w 0x1124097877d08be 0x1aae0c4838b0146 0xf5c09784010ef9 0x6241c586ab067a) (w 0x1006051844911ea 0x1c7c4fb844f0d15 0xc2c30482cf0626 0x1aac19e83d50802)))) (q (q (q (w 0x6241c5812f11ea 0x28b41be87ce8803 0xf5c189871f06fb 0x1df447a875d07aa) (w 0xe2c0518449025e 0x93438f444f8312 0xcf43cb868b09ba 0x117c2f6875d089e)) (q (w 0x28e051844911ea 0x113e1ec86c10295 0x1a541cf83a50d69 0x1aae08384008d17) (w 0x42c355874b0d15 0x100418180a312c2 0x1f44097877d0312 0x28e22f85ed0f62))) (q (q (w 0x4be06d8c7b05d1 0x2b1a0c4c0cd1665 0x76c24242e98716 0x17f4228856a8607) (w 0x33c65844018b72 0x3164dd80c488a3 0xdae16c836b05fd 0xa7222fc7c70ad9)) (q (w 0x93c1c38b41079a 0x14bc27b8aaa849f 0xe1e31d8c08853b 0x19fa297c1c10499) (w 0x1aae31a864f0a6e 0x115c3118c2705fd 0x12fc41b8ab5090a 0xd8408446c18c5e))))) (q (q (q (q (w 0xfe42bc8a488213 0x21d6299896c8eeb 0x27141c58a890f55 0x23d60c988aa916b) (w 0x5ee0bd817d0611 0x5f60fe810b0615 0x14cc2928453153d 0x213c59f87388a4b)) (q (w 0x1aca427c7a3036e 0x15242a2848f0a26 0x152424987028d67 0x2eaa488c18d0382) (w 0x2cb443f838d871a 0x22742fa491581b6 0x1ef4460489d91ba 0xb343a347bd869e))) (q (q (w 0x76c17e47478efa 0xeb43ae80c691bb 0xb3c55f88f0818f 0x1df42c9836e91e3) (w 0xf941bb88f09237 0x1d743ac83af018e 0xa0c1438886818f 0x1f5c06382668507)) (q (w 0x237c079844e84cf 0x1f3c3d081ff017e 0xadc516833d1236 0x31c3ae83d907aa) (w 0x1b4c13387d70efa 0x136a063c7d70eba 0x1d40a581510386 0xfd4184870301e6)))) (q (q (q (w 0xb3416d86eb072a 0xbdc17d877d03ea 0x11f2133c62f1046 0xa7c41b8b69012e) (w 0xe541fa83c30e06 0xc1c5d983c2812f 0x1dc17c82cd072a 0x64446d862f03da)) (q (w 0x113e13380e70e72 0x2c5c3e68b7501b9 0xfd43818075012e 0x113c3be87390322) (w 0x39c46d878d0faa 0x25e19e83b504ce 0x1ce2133c2db05f5 0x6340c8814b01ce))) (q (q (w 0x158c62180970fea 0x8cc14f8864889f 0x310c227811900aa 0x46604b81ed0ac6) (w 0xa7c0cf8b690f99 0x32d41df83c10e06 0x1260278049072a 0xe5c0fc87990fad)) (q (w 0x1d1c184830b0f9e 0x236c17e82cd01e6 0x25c08c877d0092 0x3ac3eb404f8c5e) (w 0x1ce41c087990faa 0xbec3d887d10fee 0x13c0fa86eb05b6 0x25c02488db0c5e)))))) (q (q (q (q (q (w 0x1df40ff87cf03f2 0xe54079830d0232 0x88c16d88dc8093 0x13e0a5805d1836) (w 0x1f52227c0970fe9 0x1f5c44b81110d9e 0x1f3c1dc85990f32 0x76c0fc81ff044e)) (q (w 0xb6c2cb82fd009e 0x18bc0a5805d1836 0x63404b81190efa 0x64439c40498092) (w 0x113c02480e7009f 0x25e0cd87028093 0x31a024c44f0092 0x39c39c81931156))) (q (q (w 0x70405187cd16b2 0x204a088c0490f46 0x44407980c70a3e 0x1e8c05187cd0382) (w 0x136c54341118092 0xb6c1e881f50dd6 0x18bc07384f30f2e 0x46602487a30146)) (q (w 0x4943ea863b0681 0x146c28885490922 0x1f4439c80dd0352 0x28c08c87cd0f62) (w 0x1e8c06381110e06 0x28c3e689110092 0x1a2a024c0490f46 0x1e8417185ab03ba)))) (q (q (q (w 0x1943454111859e 0x1f5454c870312c2 0xf5c58b829f0592 0x5f40838111067a) (w 0x7fc2c98bff11be 0x19616787b10fa2 0xcf432c85b304d5 0xf5c3ea860f0c72)) (q (w 0x28b42e98b79183a 0x1df43ae80650f9e 0xebc5ff836e80cb 0xc5c3be80650716) (w 0x19c43ae824d018e 0x704427870280cb 0x1c7a032c7a300ca 0x11a438140c78196))) (q (q (w 0x1f5420987390376 0x2b0406383d7162e 0x952063c2cf0e3e 0x31c188847704e6) (w 0x1943ae85d30bb6 0x2e0a063c7a3058a 0x16ec24387cd0eb2 0x167c2fa85fb0146)) (q (w 0x1d74442818d058a 0x44669586848197 0x17ec08cc4871651 0x462092c6850a1a) (w 0x167c09241198a1a 0x1f3406582cf1582 0x1e8c16280c70146 0x1ce2063c0650e3e))))) (q (q (q (w 0x4440c681a502ee 0x32e38f85f91536 0x1ce402e818f0255 0x1c0c0e38177015e) (w 0x130407e846119fa 0x1c7c2fc877d0d0a 0x17e454d80cb0f9a 0x1f3424c84c08197)) (q (w 0x10ba088c6850232 0x1c7c088838b075e 0x1df43ae837c8223 0x46408880ca8233) (w 0x3f45e440cb8e3e 0x176c3e7891b03fe 0x1df406585c90ba6 0x19438f87a3018e))) (w 0xcb 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769950938648330244),(2,1843287),(3,10201784453),(5,119860593524869),(8,119860593524871),(10,119860593524883),(11,702641815212294172),(15,477434891244642329),(19,7674638256168252850309),(23,1040437629412515892),(24,1613965),(25,1139534415212847257),(26,1099005867595169941),(30,563008231967301657),(33,232759024547804914917421809685),(34,106114147401768),(36,963871485595402292),(39,963856087936147489),(40,13825794191),(43,9408852906269715611783),(47,852055),(50,140202094542912),(51,22541666271237),(54,1677901841),(61,32039412254174128237494276),(70,14026547232),(72,69827377405997),(73,139101174374562),(74,9002857885867223064628),(75,963849490866380833),(76,138548733771828),(81,123709421002838),(82,572025879132758024),(83,1787965339506745350),(84,7674552683927042113669),(86,8301971688004395319432),(89,38387305919408948052926493),(90,262462633392378466706752110620),(93,106115556941849),(94,7748474768760792842387),(98,562997785734217757),(106,32038969428721474224758790),(110,1008923974744916054),(112,84122639949876),(113,69827176546369),(115,86321931657268),(116,84122639835188),(117,572025879266869313),(119,684629066775560245),(120,1677885447),(124,8389353532),(127,12886237208),(129,1008898681883779112),(132,1015895),(134,1112492474402766900),(142,58279350968340),(143,10804731924),(151,4026966021),(152,77078097902025242429817047),(153,60480119693319),(154,130855843791021),(155,56629211242521),(157,1139537714083070005),(163,436901396026400801),(171,4501284810151336230941),(173,1135012671898640540),(174,58280626372633),(175,126454307037212),(176,8043649699386536173714),(178,138553499295900),(181,77078097870495646051860605),(182,53331683188761),(183,794641),(186,29138736037893),(189,3355713563),(190,3355779079),(193,6510215231),(194,10939588632),(196,1946361878),(206,1148536666665394383),(208,846777896021688341),(215,69827377766466),(217,702640713217089569),(222,1139537164662710374),(228,1135026966690889852),(229,1148549310646378630),(230,139102985297945),(231,36876148667402063456935942),(232,16980082875),(236,134155989524643),(240,1315075283132653572),(241,1315096174658945061),(242,95119098552372),(243,67103352950395507508256809),(245,468401852191678500),(246,11342749748),(247,1071984268623323312),(248,7121289984299857125428),(249,11611185204),(250,11074052148),(251,774711505958502453),(258,4686036002956274024514),(260,572025879267123266),(265,95668787273862),(266,126455515504777),(268,2398355985748044619813),(271,1040432680737775752),(276,1144000077460652053),(278,4026966045),(279,69827377856572),(280,69827377619015),(287,105561505751093),(289,5838905369),(290,307041168638452088749129302044),(292,1148557008301637718),(293,833201118925619224),(294,9408708761391134351412),(295,42374254122180900571708623038769758350),(296,1139514613868953628),(297,8302030241949530955840),(298,102266259734690),(301,102266460979345),(302,563017027993190445),(307,9002857885865209913396),(308,76473561115149296941154461),(310,9335065924476580724776),(312,1044949475578585250),(319,307041168638452084350478680086),(320,572014334193319983),(321,7449518127),(322,869298094524932256),(324,8389091381),(325,631425288912419899384035377314),(329,1144045712428351662),(330,58279350927366),(334,1148541614735728785),(337,4362461201),(339,9372085486470296240180),(340,562985690569318417),(342,14610042008051426590736),(343,68723436593188),(346,77076142272396464391069748),(348,8559852238092166930452),(351,118211392897129),(353,117659019313192),(357,68726725025851),(361,2150098844208105591415719610859524),(364,12550823988),(365,12013690932),(366,15503909071),(367,1071986469190164532),(372,12818227225),(373,9076798001593164652694),(374,98417364869172),(375,103916265316404),(376,671821),(377,77077212224100529958305844),(378,134701248585780),(379,846777896022474804),(380,9002857885867223318580),(381,9002857885867223187508),(382,9002839868169239298100),(383,9002857882567748780084),(384,76471679362589149803741236),(385,139101375791141),(386,4058752127208035762239),(391,1130522268155822230),(392,106115288604724),(393,106115288473652),(394,101716168220724),(396,105565532782645),(397,15905841277),(398,101716101103669),(403,8389492787),(404,134155922415812),(405,69823015378970),(407,138553499295951),(409,123709420994624),(412,1148553159809392795),(413,631407757643117854173751951514),(424,314474552821527718306448457794),(432,2072663),(433,307041168527758110209454997532),(434,106115557187636),(435,869298643609600157),(436,1148541614803247264),(437,9002853371271070253108),(438,139100906020916),(440,106115557072948),(441,8523620417),(442,76472860048802502356959272),(444,9408979023550479835298),(447,1139531663682060340),(448,139100905775156),(449,1139514621251829917),(450,4381532846943113480004655666831400),(451,314474552710721136029979852844),(452,9298010295745312423989),(454,32038932580268223836233732),(455,262463238002884740209696759812),(456,38387305919393554822930461),(460,20771337627079958923166353430308986912),(461,571992890830880815),(465,8523595835),(478,1148541614467260563),(488,7121289979352054923316),(494,80273342496835),(495,3911115110478472429574),(496,70126220825214540153864254),(497,3911083585281550499844),(498,869298643609600052),(499,887298196832829572),(500,896305396087570564),(501,950348591616016516),(502,124804368744580),(506,4362412049),(507,13691822212),(509,74357239914028594649202823),(512,127557107581092),(514,12027736550504854511622),(517,609136323133350497794323972231),(519,140203236442318),(520,126457663250566),(521,562979093835128857),(523,4094124054),(533,123315045764135049763504172),(536,15053020595190753755202),(537,76170628670472685797105817),(538,923326993851793540),(539,139653010940109),(540,9408947489558740271319),(541,932334193106534532),(542,562985691106353184),(543,869283249036984348),(544,986377388634980484),(545,68726725025845),(546,119860593524899),(548,139653077975166),(552,238718270792998917),(554,8302007728900203085969),(556,76775349870719781284741294),(557,58337459990946486665846878),(559,73753035168549273930465332),(564,204817),(568,626465669999509053855686197288),(569,626465669888788044922154582056),(570,38387305766268417840873500),(572,9076770979996205965462),(574,9335065932723589333078),(575,1076479072627450006),(576,122608365469839),(577,16040190086),(578,139101375791268),(581,37782510936674313209126941),(589,139104798736604),(592,631421359682109179315149471888),(597,9408965512754483560623),(600,7969862720892540354612),(604,4563820564),(607,139101174472756),(608,9408852910117939150934),(609,77078097834468499038855321),(610,1338799984786681399450123550998534),(615,999917878962077846),(618,4990062093292194452270970297450628),(622,68723503505433),(625,572017632728326185),(626,1130504672546816052),(627,15503564852),(628,436884902009765913),(629,77077323008161510090875033),(631,628947897159993720095716720790),(642,1008928926910218396),(643,53332622712861),(645,17593863929873),(647,68723839246356),(651,8523620439),(652,16980549684),(656,14905446628856040955950),(658,77077323008161509956657305),(659,9298023796647515365416),(660,1148557009174143191),(663,9408708761390664523828),(669,9408884439714182652111),(673,21104030036376312666483325587518111788),(677,8302025743298578620569),(683,292768064666509353),(686,68010305569566948811145256),(688,252559717614711136174987091972),(693,129757942939812),(696,9002880403865360244788),(703,74357239927539943622254739),(704,468430992672440327),(707,8781690615065086386311),(709,77078356160925530475216948),(720,7121127828872801714200),(723,7181492294),(725,468396903785209861),(726,468400752277233669),(727,139099159863317),(728,292763115857453076),(730,65287897924442826694860933),(739,1017926228882333748),(743,572025879132741702),(744,1648386740299874350),(746,3910988990995329368068),(751,68723033743385),(752,126456722956352),(754,126456656355462),(755,631425892895669293448812560541),(756,292768063391244305),(758,16913186940),(760,1139531665157562388),(761,139103657705574),(763,9334921797191058325556),(778,69827377741886),(781,9261301474976778084557),(791,2007092),(792,869295894763405364),(798,68725785714714),(800,69825498669118),(802,1139532208941039644),(803,571992890361118765),(809,74357940935341591244529842),(814,981897982156013608),(821,139104060407996),(823,4026966041),(827,1148538315999994006),(829,8707750515283405938852),(834,140203706269886),(835,963868736682508340),(837,32038969473756369778688004),(838,8523137049),(839,1751958533056086060),(840,1787965337157812228),(841,869298093920936096),(842,1823994134176776196),(843,1842008532686258180),(844,309514329593235973809168154656),(845,1013429777288773836),(847,3219749),(848,3252517),(850,3350821),(851,262474118076930293647676858374),(852,126458938441830),(853,140203706245335),(854,1769972931565568044),(855,138546787024920),(856,1783483730447679532),(857,14942340134596787060768),(858,1819512527466643500),(859,1842030525603495980),(860,1176501089039917271056484411686916),(861,1338760365869130634451910846971913),(862,163859),(863,139103255052384),(864,139101174267956),(865,2576128482901506729126833940480006),(867,69825297096763),(868,3252551),(869,309514329150460072294518882333),(870,1013429776952918153),(872,14610298737421724516418),(873,9408708773485896532020),(874,80273342496875),(875,756685010740740136),(876,864771401797632064),(877,1134987379439861884),(882,274853519207743932435632537604),(883,1143994578694602878),(884,17114652870),(885,963850593599782998),(886,1035908187637710950),(887,684627416702812184),(888,1008886589873487968),(891,1008892088639291413),(892,657604719426961424),(894,139102583488540),(896,1134992872366907445),(901,16980148387),(905,139103321694260),(908,68010231742054406217244806),(910,5111721884058499449252898944483468),(915,103912372183065),(918,15436415081),(921,38387305775271218646384658),(923,2150098844208105591415721020260358),(928,9335047902374241239068),(933,3557105669),(934,574474001885821943895133003829),(935,139101979844796),(937,140204511649982),(938,8302016732800856096832),(939,106113812078632),(940,140200686117036),(941,139104597369053),(943,557140121031331022552951160860),(945,8523265057948307865736),(947,4094124070),(948,846777894210412596),(949,200118431686700),(950,139101979811997),(952,495453140528119846),(954,67103352950386711415283774),(957,130857454805197),(962,1639378988470599724),(965,14966071361),(966,7896071240446439505981),(967,8523538485),(968,8523409190731657109587),(969,4362280968),(970,139102583783488),(971,106115556941876),(972,17114652838),(973,1139514621251829812),(974,294036036458637761729548613876899446685736),(976,4026966036),(981,495453140528185385),(985,9408979007059281985743),(987,69823350931488),(989,69823350874141),(990,127551737962549),(991,828760197904244788),(992,1022420481855488052),(993,9408979023552426016954),(995,1022418281489924148),(997,1148557009710751906),(1001,1008889885857587221),(1006,29140413980717),(1010,134156258173124),(1014,77078356048347633345077288),(1016,1135011021691519029),(1019,4362567709),(1020,4161232934),(1021,8523849822),(1022,9408979006508989161634),(1023,8389492804),(1024,1148524020670759074),(1025,828755250102034484),(1026,869298640253255708),(1027,9408978994413287260212),(1028,468430990793293846),(1029,4362510361),(1030,8523849825),(1031,140203706269907),(1032,8254898198),(1033,8523595798),(1034,6198813155830515793960),(1035,4161183766),(1036,224307687555116),(1037,869298093518127156),(1038,74357129228999522687541286),(1039,1040471),(1040,58337607600927875240460340),(1042,17593863946245),(1043,101166009712692),(1044,139103792021700),(1045,869298093518225460),(1046,572025874367619093),(1047,69827176415297),(1048,68723503702052),(1049,57181517258799),(1050,3557064724),(1051,16980345020),(1052,833250047998459944),(1053,262470492037476332793191841836),(1054,1148556451766411303),(1055,1139548159443738676),(1056,9335043388884110295092),(1057,10939777129),(1058,8523620377),(1059,1112516663658709044),(1060,139102986543292),(1061,139101979771037),(1062,968358592548855860),(1064,8560158546095726952584),(1065,725165861937872960),(1066,69826370846771),(1067,139104194724048),(1068,1139534415481462938),(1069,140204712370228),(1070,8302007725051375820960),(1071,3911061066183365304326),(1072,9334921797191997825177),(1073,4362485798),(1075,69823350849574),(1076,7121289990348647751840),(1077,65288783381671362859958405),(1078,65289927187891973176582196),(1079,6510329921),(1080,69823350833184),(1081,4949373464362417805378079053742104),(1082,9408852906269715587232),(1083,15717068780756244143063044),(1084,144297005627674729323015748231728120111110),(1085,869292595154722868),(1086,69827377741889),(1087,4026966052),(1088,85772107948053),(1089,1139538264241963181),(1091,4161183782),(1092,74357719601440902301991080),(1093,22542136057876),(1094,1139516819939524660),(1095,69823350874150),(1096,5503361053),(1097,8523235366),(1098,8523259942),(1099,8523849788),(1100,557107),(1101,9002839859916190416924),(1102,631425893670504636228209975458),(1103,130857454665901),(1104,1148555905367113890),(1105,1071984268556165296),(1106,55617007907890002828402740),(1107,9334881253798960111668),(1108,9003056067339631960186),(1110,53329065615377),(1111,10133970982),(1112,68727664648261),(1113,1220676),(1114,9408839333890665005097),(1115,3557064729),(1116,1139538264241578036),(1117,8389492756),(1118,851272699623800885),(1119,8389287996),(1120,8389165116),(1121,12886466733),(1122,139103792021668),(1123,89620734181400),(1124,1148541614467260561),(1125,3557031961),(1126,1134990677303009301),(1127,92368640614409),(1128,5839003686),(1129,56629009915929),(1130,69825297104934),(1131,950360687451996212),(1132,2147688455),(1135,3557081110),(1136,1946361864),(1137,9076770979996205047831),(1138,62870636653085369849487502),(1139,8389042205),(1140,9371909852130196578344),(1141,237593),(1142,9371914347487110922366),(1143,35737685082141),(1145,4362510374),(1146,8523620381),(1147,562985691710398481),(1148,58279351001113),(1149,1139516819536814132),(1150,1071986468787191953),(1151,130857454641328),(1152,468400752277372953),(1153,74357719601440902302318798),(1154,139102986444852),(1155,7121271971551084781690),(1156,130855844028592),(1157,8523409190731657134287),(1158,17114833116),(1159,68010194790013415992754316),(1161,69827377504309),(1162,262472607177973247735996153877),(1163,562985691106377760),(1164,12684615805),(1167,8523849815),(1168,5503590471),(1169,1013428677844263072),(1170,8302021240249377882269),(1171,7969822190145161576581),(1173,17114652807),(1175,139105000128700),(1177,9076843046387410083975),(1178,9408911461310067622054),(1180,140204511650014),(1182,9408965512751396298927),(1183,9335065929974206136480),(1187,8707800057628622971040),(1189,127008023036070),(1190,869299194304897169),(1195,9335151509363249086587),(1196,9408947493955041632418),(1197,85772108734599),(1198,140204712845519),(1200,562979093835259945),(1201,69827377872958),(1202,9408947485158747242658),(1203,9298194926832661831741),(1205,9298172442926567243900),(1207,1148541614803321039),(1208,5839003701),(1209,8389140509),(1211,4161159193),(1212,77076142272404161106780313),(1216,53329065648153),(1217,37387422310420),(1218,8052379075887457743594241323638805),(1220,8523620431),(1221,6510305312),(1222,8523595801),(1225,4160954387),(1227,1148557008100319422),(1228,1013431976446238880),(1229,14905446626656480772125),(1230,468430992672604201),(1231,8523726945),(1232,981897982156210240),(1233,9408839394919600980130),(1234,572025876515258397),(1235,9408979015847454973984),(1237,22542136057863),(1238,16912310332),(1239,869298093987987519),(1240,1024107),(1242,8389091357),(1243,9408965508355497582782),(1244,69827176046639),(1245,67),(1246,4161060884),(1247,743151115872550920),(1248,32038895664264827462058000),(1249,6509895705),(1250,468430990793490473),(1251,35737282281494),(1252,262474723720575851159925882886),(1254,8389009453),(1255,8389140539),(1256,6510329881),(1257,468430992672219143),(1258,9408974506756511072358),(1259,22542136057861),(1261,14905446628854698606621),(1262,12818202662),(1263,1148545463832150192),(1264,17046528094),(1267,140203236507838),(1268,572024229798355023),(1269,572025876515348512),(1270,108312969494662),(1271,68723839295520),(1272,468430988847120392),(1273,9408947485158948569250),(1274,1148555359436914878),(1276,4362469408),(1277,69827377766462),(1278,2147688468),(1279,52231030611993),(1280,4990005125682344693487488872734815),(1281,9408947493956987895931),(1282,1144020420103487504),(1283,3355754521),(1284,1148557009711014095),(1287,8389271629),(1288,32947139699609123953328172),(1290,4095636594410358423596),(1291,14905446628855839596585),(1292,981902380337037398),(1293,4362387481),(1294,745540),(1295,9335151509363249086651),(1296,106115355779234),(1298,1148538315932745878),(1300,609131789255712101704511144070),(1302,1148544911525945506),(1303,77078356160953570572337314),(1304,626471413061253001856599474333),(1305,1098981675520778292),(1306,1035907085978312785),(1310,12684599364),(1311,1823994134646661126),(1312,869298094524833937),(1314,16845348972),(1315,468430989316923428),(1317,69823657410009289765077124),(1318,69827377872990),(1319,66498484090639526938181777),(1320,1148555360443285679),(1321,1148553159809417339),(1323,6510207008),(1324,56629546786838),(1325,56629211316271),(1326,6510092348),(1329,15905824828),(1331,5172623582532897679568863211520038),(1333,131407076188294),(1334,16980590812),(1335,609133602681357510002217107588),(1336,56629211340841),(1337,554003234286264358),(1338,127556503502957),(1339,2550317075),(1343,117660629925952),(1345,3911115112678099664902),(1346,68727664689229),(1347,7969822190145161560199),(1350,134156258173092),(1352,4362510365),(1353,10810269458237556883522),(1354,869299194305118383),(1355,68723839180832),(1356,56628070391816),(1360,8302034753247350333593),(1361,436884899660742676),(1362,140202632265903),(1363,6510329885),(1364,6510272541),(1365,1013431976714281105),(1368,9076870068535266394247),(1369,140202833731774),(1370,16980590780),(1372,8523368657784918950023),(1373,1139540462862344349),(1379,4161183769),(1380,2064491),(1382,67076786634805),(1383,8523259929),(1384,8302034753246813757597),(1386,8191327264457945718919),(1387,53330676531248),(1388,6510092336),(1389,68723839246361),(1391,1148553161353314526),(1392,68723033743380),(1393,140202632142911),(1394,10939777126),(1395,14026547294),(1396,1130525566757953671),(1397,8302025743848334164063),(1398,4381478367606713826228097866858628),(1399,14966317181),(1400,69823350931481),(1401,4362567705),(1403,9076843046387410395302),(1405,9408852908468806017232),(1409,8302007728900203028615),(1411,7969714099905477402633),(1412,69823350931504),(1413,9408852908469007302810),(1414,8389099540),(1415,56627600588825),(1416,69823350874134),(1419,17114833084),(1421,7121168376110975983637),(1423,139102113833117),(1424,74357129229057803179794585),(1426,436884902144081949),(1427,1148545462288638128),(1429,609136020754362200886062203014),(1430,53330676531260),(1436,619028357324096069213833412762),(1437,29139809804310),(1439,6509797393),(1442,71939646596776407676010630),(1444,9039904516195933970589),(1445,1148541061422694496),(1446,1819512527936544812),(1447,1842008535035191302),(1448,981897982155882520),(1450,67707741933633084106899592),(1451,6510329873),(1452,67707741933633084106915988),(1453,8302034750497363271830),(1454,68723033915437),(1456,794711),(1457,1765472083670319150),(1458,68723839320093),(1460,8301827550826086908040),(1461,1148557009576632508),(1463,1148557008301646014),(1467,85771571437601),(1468,140204712976574),(1469,262463237744553761984097738756),(1470,9408708765239559299225),(1472,684626312559861784),(1474,140200484135007),(1476,9261373532570748764310),(1477,631423777755100336306609701014),(1478,8301904132363334844569),(1479,6510272577),(1480,1013431426018992285),(1481,69825901010985),(1482,13691822245),(1483,9408852905719624155286),(1484,7121298999746992775321),(1485,1013431975707672733),(1486,1139538264174731440),(1487,1013431976445812881),(1489,999917878961823879),(1490,999917878961578119),(1492,69826370846742),(1494,1013398437112578076),(1495,1144037465621504206),(1496,6510215247),(1499,262470492037476332792856092678),(1500,16980435108),(1501,163426221028544491710826299398),(1502,1008926177124515936),(1503,262470492037476332790507159556),(1504,1144000075715584033),(1510,69825901010991),(1511,76473561164705936614850716),(1512,8302025743298779947161),(1514,549710667369995814319500083332),(1516,15717068780757343856017412),(1517,9335047910077265846336),(1519,981897982155915292),(1520,434195),(1521,69825900912665),(1522,7674714813513627435144),(1524,1139534412461129885),(1526,9999654948),(1527,1013398437112283152),(1528,55617081744409742328144007),(1529,1220695),(1530,15503483004),(1531,712772),(1535,56629010014249),(1537,10133946421),(1538,9076901588234025877654),(1539,88253798679875045894193189),(1543,8523620432),(1544,8523137046),(1545,88519209394236),(1546,122106119944511073196294188),(1547,1842008533156143110),(1548,427876600894357521),(1552,572024227247915055),(1553,8523849836),(1554,6510092305),(1557,140203236532443),(1558,69823350833181),(1560,139103388901540),(1561,69823350833177),(1562,468430992672546863),(1563,5503508489),(1565,8389492827),(1566,122604069830694),(1568,37387422310425),(1570,1728532),(1573,4021867631414518071340),(1575,2150098845719447346883892655210500),(1576,6510190624),(1577,13691822217),(1578,468418346275381273),(1579,262463237744544753136515039236),(1580,163845),(1584,436884902144081945),(1585,495453140527947798),(1586,572024227046481959),(1587,292768064733552672),(1588,9335128966624020021405),(1589,2150098845719594974884076846260246),(1590,15089733919008555704326),(1592,140204511649887),(1596,14027366532),(1599,126455716831366),(1601,860284847150874779),(1603,869298094524989473),(1604,88253983147315782721110020),(1605,307041168638452088749129244700),(1606,1144000075715223573),(1607,35735805788177),(1608,16980402364),(1610,16980566204),(1611,9408979015856448610466),(1613,1062977069368598703),(1614,756683903913345044),(1615,17046446167),(1616,32989308690452),(1617,101715026550825),(1618,626468995062089370050976153762),(1619,9335183018066892357672),(1620,2150098845719558045365482201071620),(1621,139104999809181),(1625,702645111263600673),(1629,756690509506084885),(1630,1035913686403563541),(1631,292763115857379348),(1632,12684009508),(1633,35735805804561),(1634,69822545518633),(1635,9371914372227129131110),(1636,56628405936153),(1637,56628405936150),(1639,8707876633667238756512),(1640,1099005867595538637),(1641,1148557008435798206),(1642,139653412798569),(1643,126454038601752),(1644,8486186878780624609313),(1645,292756517713813524),(1646,1144006668691431464),(1648,1139534415615606891),(1649,58830784634918),(1650,138553901154409),(1651,16980386011),(1653,4990022472863264538348699038982152),(1654,21442624430087),(1655,105562780213273),(1656,38487470710809),(1658,1071986467445186736),(1659,1062963875161890992),(1661,756683904383131668),(1662,22541666271249),(1663,1139530566855147724),(1664,1035947775090065607),(1665,77077507502623843809411206),(1666,1148557009174118615),(1670,68723839246372),(1671,262472607141070750190433304605),(1672,9076811514592278274198),(1673,134155922341997),(1674,35738288988177),(1675,68725986926624),(1677,9076770979995400216723),(1678,534855084334876789054897160287),(1679,139650796069038),(1681,139102583455768),(1683,139102583586856),(1685,14966071328),(1686,1148555360443310255),(1687,58337681351883070110957725),(1689,1008885487811174433),(1694,130857387532464),(1696,1144000075715813441),(1697,8302034752697057943709)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2579618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cc42a285150d95 0x31e3be877f0a4e 0x2bda065c1f911a1 0x298c2b541118422) (w 0x49664d879a8233 0x6ac3bc80c70f0d 0x59c3bf87770e62 0x1fec3c340c78a7a)) (q (w 0x69628f83a282ef 0x1c5c334833d0cdd 0x11c20d4c033107e 0x1364673833d1826) (w 0x1df41b9877f106e 0x1c5c43e81090f0e 0x9ae43e87868377 0x6ec1358727106d))) (q (q (w 0xdd42398ca68377 0x33ea135c03314da 0x156c65d818d038e 0x14c424a827395a2) (w 0x1572164c7170586 0x2f442ac89230932 0x32721a0c1c509b2 0xf7c3058c17016e)) (q (w 0x100c2ba83e30862 0x10a421383f307e2 0x127c32e88cf09c2 0x1de43c184870932) (w 0xd041398716816f 0x9ac0bb42738586 0x1ddc2b9872d0586 0x23d439841778376)))) (q (q (q (w 0x1e1c2db8abb0587 0x1ddc3bc87830412 0x6ec0bb877f06df 0x114437877682ef) (w 0x170c32e41bb82ee 0x18d42998a2e86eb 0xdf63a48d270c5a 0xa8c66180d116f5)) (q (w 0x1bec67d89ef0552 0x6343bc87831556 0x149c65d8b0c8547 0x136438b82a307c7) (w 0x1ddc24c85550ab6 0x10be299837d0f0e 0x1364261896f0cb9 0xf8c3c3444f8c6a))) (q (q (w 0x19742568cea87c7 0x156c1b481ad090e 0x2aac15186fb119e 0x1cb4227871707c6) (w 0x18d43c387770ae6 0xa8e1be842f0a66 0xa8a1b4c0f91075 0x5dc3c482a3808a)) (q (w 0x31020bbc1bb0efe 0xae61a780d30572 0x1dfc0bb80050ef9 0xa3c1bf41778376) (w 0x33445ce88570276 0x6ee31685650b32 0xfdc0dd815d0efd 0x16dc5dc87e5006e))))) (q (q (q (q (w 0x1de43a487830c5a 0xa3e0bb87810e2e 0x1121bfc1b10a89 0x1e0c1bf8777040a) (w 0x2634022442f8ef2 0x1dec32e444f8e2e 0xb742cc85d31856 0x1dda230c0050efa)) (q (w 0x11843c4887d089e 0xa3c3c3842f0efe 0xa3e0bb87810e2e 0x1df41a0887d0eed) (w 0x9b2147c28f000a 0xb7414787870376 0x1e043a480050efa 0xdcc1b741bb82ee))) (q (q (w 0x6ee0dd877f04db 0x11843bb886f0efd 0x1e040dd8789008a 0x96443f417782ee) (w 0x2fdc02184b48377 0x1dfc063837f0f7a 0x349c08484a5000a 0x10aa021c7770efa)) (q (w 0x33744b140c788ce 0x17243c385d30f12 0xdbe2e98788851f 0x308c32b8a030f11) (w 0xdfc2d982de86ff 0x161444482910f7a 0x5dc2868777051e 0xdfe3c386370aca)))) (q (q (q (w 0x5dc1bf851f0089 0x9b4486878886ff 0x308c3c4437f86fe 0x16cc2db84610f0e) (w 0x1352217c37f0efe 0x10bc2b38569006e 0x1e22217c6370aca 0x84c1488689112a)) (q (w 0x7e4217860f0c5e 0x5dc2868ab10b0a 0x258a217c6370aca 0x10bc227c5c90752) (w 0x11ce31684618f0e 0xdba23bc9ff0e2d 0x10ba239c42f08e6 0x136455044d586de))) (q (q (w 0x1cc426a896308ee 0x1dfc0bb850d11ce 0x11de21785c906fe 0x4ee23b813b0f0d) (w 0x38c23bc63914d9 0xdd21bec37d0f12 0x2104335864b0bc6 0xdf43bb84bf0352)) (q (w 0x1dfc2b287491172 0x11cc21785c906fe 0x10bc1b784610276 0x11dc3c3413b8b32) (w 0xeac0d4c9630cea 0xdbe09d87810b9a 0xdd61f8848f0845 0x34021becc670781)))))) (q (q (q (q (q (w 0x188426685550c36 0x1364578871686ff 0xcf4325877706fe 0x20dc536826b0936) (w 0x14342db826d0efe 0x31a135c13b02ee 0x1a4420184270b9e 0x3444f586b10d6e)) (q (w 0x323c0d682a90186 0xf8c55586fb119e 0x14343bc87830eee 0x31e38b87870b22) (w 0xf7c0d480c31831 0x10a42358403016e 0x1bec46784e1084e 0x121c24c849f0cba))) (q (q (w 0x1c5c06382c904e6 0xdbc0bb850d0f06 0x18ec09d87810b22 0x149a05bc26b0f0e) (w 0xd042ac88970372 0x5dc28680b709b2 0x21da05bc26b0f0e 0x6c0918695182a)) (q (w 0x314421484a902d2 0x28441f8848f150a 0x308c2018263052a 0x144428d865b06a2) (w 0x1dfa061c63b0b22 0x9ac3c380c3016e 0x5dc3bc878306de 0x10c205bc13b0f02)))) (q (q (q (w 0x29ca061c5230a56 0x2842063c9b904f2 0x20c407c826105e2 0x1e0c1a78443117e) (w 0xe62068c7870ef2 0x1e0c2898123833e 0x1e1c02287770ef2 0x100c00d887682d3)) (q (w 0x10a425d84a902da 0xbc424783750916 0x5a40b6c42d07e2 0x1de43c3859101a2) (w 0x1ddc09d878102ee 0x1e2448680b7008a 0x3460bb851d016e 0x1e2406882a30efd))) (q (q (w 0x2de09d8781016e 0x1df40bb80050205 0xd5458640b7816e 0x1cb461a40d18e62) (w 0x1e0c3f28c4b0f02 0xfbc1f885430b66 0x12d425d8605094e 0x18ec32d835d0692)) (q (w 0x22ec0688777008a 0x239c31787790f06 0x7d404140d18e62 0x7141c28155150e) (w 0xd54293883907a2 0x1cc44738655067a 0x34465d84d9017e 0x1dda068c0050efa))))) (q (q (q (q (w 0x34444b804512e6 0x136438b40d18e62 0xf040c681a310ea 0x143be8b6f0716) (w 0x69c22a86fa8207 0x143be84d90782 0x19740818789073a 0x197408187891826)) (q (w 0x1e1c05b84fb09ea 0xa52081c73101a2 0x68c093812d0076 0x40c09dc7171976) (w 0x197423187310f06 0x3443c384fb09ea 0x23e438b4103816e 0x143be87830066))) (q (q (w 0x1ddc3c1813a82d3 0x13d432e846302d2 0x2dc068878709f6 0x4e404a413b8e62) (w 0x11fc43a86d70c52 0x2b5429483bd0f66 0x2c8204ac53109b2 0x17e430b862108f6)) (q (w 0x21c414f8ab50b6e 0x1974298818d0aa6 0x1df405b84fb09ea 0x2dc27a8471000a) (w 0x1e24002877d09b2 0xcf41a6813b012a 0x118c0b487770206 0x18b427d84f50cba)))) (q (q (q (w 0x143be80d10f0e 0x3aa04ac0b70e62 0x13fc3c387790f06 0x1e22068c095016e) (w 0x1df426c80d110ea 0x13dc32e81b9000a 0x34605b809509fa 0x1e1c3bc87830079)) (q (w 0x40e38b80b709fe 0x205409cc0390529 0x40a09dc783017e 0x2a4a068c09501a2) (w 0x940f084a707e2 0x22dc25a84bb0207 0x80c05a416981a6 0x4060808417061a))) (q (q (w 0x1b141af832512ed 0x11d408e8101147e 0x59c3bc878302d2 0x308c31d865b04c6) (w 0x1e72080c777008a 0x1ddc43d824b05b6 0x1e440e7411d8e2e 0x29c3588bcd0f02)) (q (w 0x118c3bc8783052a 0x10440b41778c76 0x5dc1d48041910e 0x1c5c26c811d068e) (w 0x308c19e82630202 0x18ec002865b0efa 0x3443bb8045037e 0x13dc3c3865d08c6))))))) (q (q (q (q (q (q (w 0x2dc04a84ff09fa 0x3461048044812b 0x2543bf87790f06 0x78435288188203) (w 0x180441882f10886 0x143c06d834f0cb6 0x4743018b5c823b 0x4043bb834f0cb6)) (q (w 0x4761f78d128203 0x40431788c10cbe 0x13b442686d682ef 0x140c0fa89031562) (w 0x1664194856d051e 0x25405b8655065e 0x1594080862f0e2e 0xc422b871c834f))) (q (q (w 0x23a402141a982ca 0x69c2cc86370c66 0x39c0bb833d0352 0x309437d81b5076a) (w 0x19540b2877f0202 0x10e38b8095016e 0x596289851d0245 0x1de43c1851d02da)) (q (w 0x10c3c0872d10de 0x10e04a877f0202 0x1e0c02180d10eed 0x57404a877f0ef2) (w 0x2543bf87790f06 0x10c42d87868087 0x16dc255879a81a3 0x6ac2a48487156a)))) (q (q (q (w 0x1dfc3a480d10e62 0x18d43c38649012a 0x1ddc02181090efa 0x1dda068c671008a) (w 0x11633880451522 0x34402287ed0e61 0x4243be8787016e 0x29c14a40458086)) (q (w 0x254607877e81a3 0x17e2080c0450f12 0x121c1b987770126 0x16dc3a485c90202) (w 0x2543bf80430f0e 0x15ea080c0450f12 0x19cc2ff86011242 0xafc0808c0f0a3e))) (q (q (w 0xb743c080950efe 0x2dc27c85010cba 0x10c084877d0f0e 0x40a05bc0450f12) (w 0x97c44884bb1312 0x1cc406c88350f42 0x1dfc3bc8783016e 0x2de0228789012a)) (q (w 0x1e2404a82c30efd 0xdcc3c44101808a 0x5b60db83008207 0x1d2408187771072) (w 0x1dfc4c480b70276 0x4040228789012a 0x1c5a021c0430f0e 0x1dfc3bc878302ba))))) (q (q (q (q (w 0xbfa021c043012a 0x2fc17f40459166 0x2dbc634866a812b 0x26fa05bc4ff0a52) (w 0x2ffc4e286c10832 0x16dc3f2872303fe 0xfbc1d485970c5a 0x63c44580428203)) (q (w 0x40602181010207 0x9fa09dc4fb1091 0x20d44fe82e5031e 0x28a0bbc2cf01fa) (w 0xc5c02141a786c2 0x73e01981a6835b 0x1c444408101096d 0x1c5430984a304d2))) (q (q (w 0x18dc20384d68203 0x3cc0808bff0e46 0x348c29883a9102e 0x4060e7831d0086) (w 0x1c5408087fd0e55 0x348a080c1cf1a46 0xa52101c1cf12ba 0x1a3c34e81e10002)) (q (w 0x8b441a834506ae 0x9a639287111102 0x118c1678281163e 0x80c3958101042e) (w 0xeac134426b839e 0x178c0fc8be9060e 0x15942cd85830b12 0x85c38a8463059e)))) (q (q (q (w 0x9ac3918637080e 0x348c08082030e56 0xb743914101839e 0x73c69181010b22) (w 0x241fb870a8203 0x125c322855a8407 0x27f4384818d031e 0x34c298817708d2)) (q (w 0xed432a853d034e 0x22043d041018202 0x16f43b6866b067a 0x33840bb426989f6) (w 0x4041da8655039a 0x339c5a8417781a6 0x73c134810102ee 0x14c4485837e8203))) (q (q (w 0xc3a0bbc6210c2e 0x5422283e9022e 0x5dc2de83fb0016 0x20fc33586170c42) (w 0x339c08081cf097e 0x2234066810282ef 0x14c42a68bdf16a2 0x13fc67381cf0202)) (q (w 0x2f52081c17709f6 0x2c00a8445022e 0x74c17f41cd8022 0x10ec076826983ae) (w 0x198467b84cc81db 0xbec1e7892f0c2e 0xb6c2578519097e 0x2e464a84d084d7)))))) (q (q (q (q (q (w 0x40425f84af04d6 0x40c0e68923092a 0x73c673817709f6 0x3b4574892e8173) (w 0x40428c84bf0172 0x13ec08181cd09fe 0x2e60e78ce702ee 0x11fc04985b70bf1)) (q (w 0x125405c8009000e 0x339c0e78103039a 0x3b2003c17709f6 0x2e60098009001e) (w 0x18240fe85231505 0x3b6184830d1026 0x73c27f80b90125 0x40e08084bf0a32))) (q (q (w 0x17e40bbc2990765 0x40c1eb85b703a2 0x1ff4003854f0aa2 0x14640e784ff0172) (w 0x2f7a003c101097e 0x13d40038b5111d6 0x24140e784ff09f6 0x1312003c1a70202)) (q (w 0x135a05cc9bb059e 0x221a081c4cd027e 0x5aa09fc3a718ca 0x11c04e84830a6a) (w 0x127c04488e5015e 0x66c14f87210de6 0xf041df818d033e 0x1aca023cb650e22)))) (q (q (q (w 0xfc43b408994ae 0x6e21484230036 0x1f5a01fc31710a1 0x6a40bc409d86c2) (w 0x69e26c875e82f3 0x20ba0d4c4d908a9 0x9243eb8a6d0c72 0x13a0e6c0070f46)) (q (w 0x1e8c0e6804f89fe 0x1e6a0e7c50d000e 0xa7c2fc8a910bba 0x11f439c8495078a) (w 0x1c3d1875d09fe 0x21c2135c33d0b6e 0x1e8c667826d853e 0x9243eb85b7000e))) (q (q (w 0x156c28681cc84e7 0x192c1398a190932 0x156a0e6c26b14da 0x73e0e68499039e) (w 0x2864667825b012d 0x29b4325864d039e 0x16dc00387a30eba 0x1e8c0e6804f039a)) (q (w 0xcf43db404f800e 0x1c3d1804f031a 0x19d2027c2490fae 0xe7413685f90b92) (w 0x18e439c84950322 0x20dc55a84ff08fa 0x9242db87d7009e 0x122027c0070f46))))) (q (q (q (q (w 0x8f402140978626 0x73644b87e08323 0x176c34086230f7d 0xf9431a80e90626) (w 0x73e00483711002 0x73c11ec1f507a1 0x12fc11e41cf81d2 0x3a411e424981d2)) (q (w 0x1f8412480991232 0x15ba0e7c097039e 0x1f1c32f85b30c5e 0xac3b4833d005a) (w 0x13640aa8099005b 0x3a40e781c50602 0x73e04b83130012 0x20c11ec9191055))) (q (q (w 0x71430a850d173e 0x12d425480ec8493 0x2bb423780bf01e6 0x185433a81550962) (w 0x24641ea838b0492 0x1b5431d823d0086 0x71443680330132 0x1bb2076c4d90626)) (q (w 0x9343ac89e7030a 0x21b4318811b0a66 0x8f626c8313038a 0x21b411e80ed0dcd) (w 0x3b618981c509b2 0x8f628c84bf05f5 0x1bc407088211099 0xc4c04b81cf01da)))) (q (q (q (w 0x225c12687e08493 0x1d84124833d04d7 0x38416d823d0132 0x73c07683130de2) (w 0x268c0e64249812e 0xdc41b2816309e2 0xbea136c761067a 0x214c13682738c5e)) (q (w 0x8f404c8249076a 0x1bc407082db109a 0x25c0e780ed0626 0x103416e84ee81db) (w 0x133a0e7c6710c6e 0xe1a11ec11515de 0x173c1d4834906ba 0x8f41fc8591112e))) (q (q (w 0x4544dd81cf0fb2 0x2ebc57441cf887e 0x19c42048837156a 0x10dc282883e847b) (w 0x19c411e84cf061e 0x4540e78099097e 0x29420e7c3b510a6 0x8f600783e50792)) (q (w 0x8f459c85710eb1 0xc3c26986130c52 0x58431a800f0626 0x4540e787e10cee) (w 0x2a5419d423d801a 0x183c31182f904ca 0xb6451042498626 0xc4c1e982491672)))))))) (q (q (q (q (q (q (q (w 0xf942ed824e8493 0xed442984bf06e2 0x9b62c889c4849f 0x9b402181e50465) (w 0x9241c587590796 0x16402987d9049e 0x8f41fc840d009a 0x73c3f0867702c2)) (q (w 0x454007800d0626 0x206a006c09701da 0x1c44f840538792 0x1c1402981618086) (w 0xf2417b81db0382 0x189420540538626 0x120414b8b210136 0x73e206811500b6))) (q (q (w 0x83c02180710445 0x1f640e7823d83f2 0x4340e0870500a6 0xc4c1e482f703b6) (w 0x1f64017804280a7 0x14c017c5910b2e 0x50c04b80ed0792 0x582029c00d0292)) (q (w 0xc4c17b81db03da 0x139434041618b22 0x7fc11185db03b6 0x2fc20e7c59100e2) (w 0x18d40e7804303da 0xf3404c88970fc2 0x58419e84bf07ca 0x1c1400783130fb2)))) (q (q (q (w 0x24d43f041618382 0x84402d88970536 0xcf425f83e50132 0x189c17d41cf801e) (w 0xa6c04d42118c22 0x8f402d840b0b1a 0x73c17b81db0422 0x26e0e087050626)) (q (w 0xbc021821f07c9 0x18dc206809b0b2e 0x50c0a4805302c2 0x4540078313001a) (w 0x262006c09701da 0x14e19e84bf04d6 0x184c31481db05f1 0x5140218ab9044e))) (q (q (w 0x26e08a805d00ee 0x3c029831307a9 0x586162804280a7 0x88a0e7c3130509) (w 0x2fc0ed84b70832 0x182431782fb05f2 0x7fc1368307059a 0xe2c18981cf0086)) (q (w 0x89c14f83da839f 0x454189814b00ba 0xcdc622862a843f 0xbb42b281f304aa) (w 0x76c10f80bf05ea 0xd210fc637001e 0xf443e0862f0b32 0xbc0e787d9043e))))) (q (q (q (q (w 0x1d8a10fc0530626 0x87c0218077041e 0xbc02981cf0fb2 0x51426941cf8626) (w 0x163402d86250422 0x83e08a8637081a 0x17403b89f10085 0x8f60f68042843f)) (q (w 0x87c02d83f904da 0xb3417c405b83b6 0x10c0ff862f060e 0x83c3ec805b17e2) (w 0x21a414c8297051a 0x14c1c58115039e 0x3b40068313005e 0x20040e6402f812e))) (q (q (w 0xcf425f83710132 0x3c0068053005e 0x11744a3400d81da 0xbe1f286cd0abe) (w 0x185454c809b0fd1 0x165c03b804300ba 0xf541ed838b053e 0x14c4008802f0086)) (q (w 0x2e94286852d0a66 0x2a1c08a815300ee 0x71401984d90132 0x3b40068313001e) (w 0x284387400d812e 0x1d42a2854108b6 0x1c3a017c29f0626 0x116c05086e700f2)))) (q (q (q (w 0xbc14f85450a82 0x1b9a017c31310da 0x3a40164053901a 0xbc2868ba500a6) (w 0x1d12016c31310da 0x225c017c70f167e 0x1da403c833d0f2e 0x9dc4e0405b8626)) (q (w 0xbec3a283e5136a 0xb6c4e6862f10f6 0xed437387ef0ee6 0x20c04f880d0626) (w 0x16e016805b028a 0x21ec286861d05d5 0x2cfc24987450a82 0x1d4026880d0e1e))) (q (q (w 0xb6016813d00b6 0x6dc0e0880d005d 0x174c383402d805a 0x143435a816b1066) (w 0x2244e68545136a 0x121c24987090dea 0x70431a829f0a92 0xbe4dd818d036e)) (q (w 0x9ec1838603120d 0x16e14f831304f2 0x343a04dc72f0499 0x2b241da809b136a) (w 0xbc02d89cd0caa 0x16c463824c80b7 0xb608d802d005e 0x1c3a017c1850ec9)))))) (q (q (q (q (q (w 0xb404b405b901a 0x16b4586402d801a 0x197c31f826118ae 0xf4419e89ad0cb6) (w 0x19544dd80b101c2 0x1e64029409b83b6 0x112c1b4409f8dda 0x152431f826108ce)) (q (w 0x2ddc32d865f0a8a 0x1e419e8797135a 0x195418989bb0ed2 0x1e404d809e80f3) (w 0x8940fd8a9903f2 0x1e6021805d044e 0x2e9426b814511ad 0x151451a850d0c6e))) (q (q (w 0x13403a81150a92 0x39c3cb83d08137 0x1d45bb809a813f 0x27c54c831300f2) (w 0x174021822703b6 0xb60068097005a 0x1e607082db05f9 0xb602185970059)) (q (w 0x12ea04dc37103e1 0x1224508409f8ed6 0x284428e85410896 0x12ec22685a31376) (w 0x180432d8263094e 0x2fc00688bb096a 0x3a612680528143 0x3b618988270499)))) (q (q (q (w 0x225c0fc81ff198d 0xf44166833d0616 0x3a407681f50f7e 0x132c0218313104e) (w 0x5540798113022a 0x16a074c3130296 0x7cc17b405b8926 0x279c3b240ed86e2)) (q (w 0x3b44d18759030a 0x15142a4850d00b6 0x46c074818d0382 0x25c01680a10626) (w 0x39c0b6402d801a 0x242202dc8fb0626 0x2f3c1e9845302ee 0x24c2db81d1106e))) (q (q (w 0x3429e831300b6 0x26447d84bf0a32 0x18d42c5405b805a 0xb404c88fb00b6) (w 0x1512016c0970626 0x2e8a02dc50d16ee 0xf242f282f70286 0x6342a2850d05e6)) (q (w 0x8cc2ce81d5049a 0xb1418981ed007e 0x286006802d012e 0x1d4a074c16f0df1) (w 0x58c20883ad0ca2 0x52468d867708f2 0x12bc426824d16fa 0x1fc07480130226))))) (q (q (q (q (w 0x3431a80a100ee 0x268a050c097005a 0x26c2978b7d00b6 0xb404b80a10012) (w 0x167c01f405b801a 0xfe01681ed005a 0xc4c0a0880301d1 0x25e03f807d00ee)) (q (w 0x200a04dc1af0dcd 0xc4c4dd809b01c2 0xb401f807d00ee 0x28604c800d00b6) (w 0x25c05088fb0bed 0xfc016800d0626 0x18bc0708266801b 0x183c31182fa805b))) (q (q (w 0x25e1898272807f 0x200412a893d07a5 0x43401f82d903e6 0xf440e980970626) (w 0x286002800c812f 0x38600684bd09b5 0x2a1c016809b0de1 0x26404b89bb01c2)) (q (w 0xac0e983130bee 0x3425e8b5507a2 0x44412a402d8626 0x7cc2c7872d0d0e) (w 0x136c02f81511036 0x844086800d097a 0xb641e881d30626 0x1cb204bc31304e6)))) (q (q (q (w 0x20c02f858f1266 0x844086800d1036 0xac01681c10626 0xae05083d1012e) (w 0x28842ed88ff0941 0x210c1f2858f0a5e 0xdc4006805f0eb2 0x19c4050802b06ca)) (q (w 0x1f845548744805b 0x12fc04c8797123e 0x3401680a10056 0x10a006c00d17e6) (w 0x13f42a5402b80ee 0x1de11c8042805b 0x174c2078a2d1145 0x2ef2041c5990dd2))) (q (q (w 0x25e16e859911fe 0x14e429d861f1271 0x174c35580968137 0x20a04bc761145a) (w 0x9d2050c0970ec2 0x136427540e18582 0x3b62378a1481d3 0x4360cf81970e41)) (q (w 0x1c0a088c19f1a65 0x67c3784141800a 0x5162cf88288287 0x5261f381d907ed) (w 0xcf400b890f0db1 0x260c1ad82b908ae 0xc41fb80d301de 0xfbc08d81490c5e))))))) (q (q (q (q (q (q (w 0xfb44f688c50db6 0x252c63c885c81df 0x3fc01784d9038a 0xf9c0ea80ef0e2a) (w 0x1194201885e81df 0xfdc2238c55084a 0x10c01786ed00e6 0x3bc2c7859f0b32)) (q (w 0x3be1f383ef0daa 0x3be07780050dd5 0x230425d833d0129 0x34c546802e812b) (w 0x1ffc04a84bb0b66 0x2aec36c414983ae 0x260444580170362 0xbc02184570b5e))) (q (q (w 0x2fd461885b70406 0x1bc44f683ed0ede 0x5e20a8c3e701de 0x5c38a81b70062) (w 0xd6c05f80d30db2 0x230425d833d069e 0x54432a81490c5e 0xf9c07789ed07de)) (q (w 0x52636d870b01df 0x4d20a8c19913f9 0x15bc132851f15ce 0x16dc31680ef07da) (w 0x91c37382930db6 0x1f9445e81f7162e 0x51431685b70ade 0x10ec36d80ef07da)))) (q (q (q (w 0x179c00b41358292 0x34c093818d0346 0x3cc2ed84d90dde 0x14cc5cb852914de) (w 0x33fc1f583e90c6a 0x52421d84350882 0x4d437880070db2 0x13fc2f841458db6)) (q (w 0x3bc06987bb002e 0x1c36c81450dce 0x55636d81350de2 0x3cc27f830f14d9) (w 0x13645488b11002e 0x514373815516a2 0x4d437880070db2 0x1b6c2208cff07d2))) (q (q (w 0x4d60a4843b086a 0x16820a2c0130291 0x14cc2604149801a 0x58e58d800c82ab) (w 0x2b20b6c1b50b69 0x18d421c40ad893e 0x5de5c8871882df 0x1d6a0bcc4d90a49)) (q (w 0x175c2c341a38c5a 0x73e31a84c2839b 0x117a0eac5a31895 0x65c4fc41d98c5e) (w 0x7c62d18a1083db 0x31a098c60d0261 0x18ec61040c784fa 0x49633181248407))))) (q (q (q (q (w 0x10a107c9bb0d15 0xaf402142118576 0x7960f28042843f 0x10a11cc2b10085) (w 0x166c02142498b3e 0x93e1888042849b 0x10a132c2c70085 0x8ac02142678566)) (q (w 0x1fe03f80428457 0x10a03ec07d0085 0x834021420b8416 0x7a60f48042841b) (w 0x10a135c3150085 0x8cc0214235846a 0x8ee11d80428467 0x84a021c2370085))) (q (q (w 0x85c0fb4213842e 0x8de10b831e83ef 0xc62042c2170109 0x31ac5784217842e) (w 0xe5c07e81971866 0xf0c63583c084e7 0x137c30b8a2884ff 0x12fc0068007156a)) (q (w 0x110467f83eb07d2 0x1b6c0a284350876 0xb546274285826a 0xe541868307020e) (w 0x88c0358063051b 0xf7436a81ff0442 0xa1436c856f03b6 0x163c3f286ed0492)))) (q (q (q (w 0xfb407785b70ace 0x4d609a86db0a32 0x34537878b0db1 0x57402986ef0c6a) (w 0xa1609a83dd0daa 0x3cc0aa8c110dcd 0xfac1f484d314de 0x3472147c4bd086a)) (q (w 0xa4e60887fb01e6 0x3cc5de88df0509 0x1b9c31a84d3051e 0xfac1f481350526) (w 0x7fc21d8441086a 0x21f437342858dda 0x4d443786f1172e 0x1b9a147c3eb07d2))) (q (q (w 0x137c08b868d172e 0xa4e1f583e90dde 0x5fe0bf818b0a89 0x7fc5ff829791be) (w 0x50c62881648533 0xa6402d86d910de 0xa4c26c8bbd00a6 0x10d41ee86d503fe)) (q (w 0x4d425e843b0882 0x9242cc82850dda 0xb544e040538b1e 0x16e2348a1b140e) (w 0x50e317823d0ad9 0x262c37481230dd9 0x1524373848f0912 0xf7436a819f1846)))))) (q (q (q (q (q (w 0x159c2d983e9026a 0x14c1f680ef0c5e 0x133426c811682cb 0x12f431a8155172e) (w 0x45c07586e6822f 0xf7436a81650de2 0x10d41f583e9026a 0x252c58786ec81d7)) (q (w 0x76c1f4822303f2 0x3bc1f6862f0ada 0x34377807300a6 0x7da075c0eb0db2) (w 0x27445de416584de 0xfa44f981170a1a 0x10ec220843507d6 0x76c45b426f8c6a))) (q (q (w 0xa4e07785bb0ad6 0x9bc2b5831b0dcd 0x3ac09a829303ee 0x2ef2137c0ef00a6) (w 0x10d414284d90532 0x3ac2b9843b0882 0x159a137c26f0dde 0x1b620b2c56d02ca)) (q (w 0x3ac09a826f0f7a 0x2cec377426f80a6 0x258c526818b1402 0x1ba42c186e70b92) (w 0x594306826f0dda 0x4d407783ed01d6 0x2d6a075c05307d2 0x2b1c40b86ef01e6)))) (q (q (q (w 0x27ec30a86f10a1a 0x14c0a183e90752 0x3ac09a83ed01de 0x1b640b0823a82cb) (w 0x4f446f87bd03f2 0x133426b810301e6 0x50c1f583e9026a 0x40e1f680ef00a6)) (q (w 0x1b6409ec1ad12f1 0x1324473828f002e 0x1b620c5c50d026a 0x7e41ca823b035a) (w 0x134c07988df102e 0x1be4132807f0316 0x18d4081850d16ae 0x2ef41f680ef0286))) (q (q (w 0xfac02980eb022e 0x164421a843b0882 0x3ae1f486e90dda 0x2ef4075815d0ddd) (w 0xfac1ee86d5022e 0xfa421d8441086a 0xf7436a82090dce 0x113c37340eb826a)) (q (w 0xfb437486370b06 0x45c3734103826a 0x40c376859102ca 0x14c21a83eb07d2) (w 0x4f2029c0eb0de2 0x1d5c07f40eb82c2 0xa4410940ff8236 0x45e12481428207))))) (q (q (q (q (w 0x50e3748c230dcd 0x16640b2ca751845 0x74c0c2802f15ca 0x165c02f86eb00a6) (w 0xbe09a811b01de 0x1b9a01dc03b041d 0x164437686e90a2e 0xfa402986eb00be)) (q (w 0x1a6a0c2c02f01fe 0x10ec0c286f100a6 0xbc07f84350882 0xbc66486ee805f) (w 0x74c0b28ae4830b 0x61437680530b32 0x22ea0b2c13501de 0x74c2b585b301a6))) (q (q (w 0x59412480ef00a6 0x59609a802f0dde 0x1bac01782430ddd 0x65c36c416582ca) (w 0xbc09586ee830b 0x62e01786ef01fa 0x143429987fb0dcd 0x3bc03981168477)) (q (w 0x59401786ef07da 0x1e5c520418b8316 0x63c0ca80170df2 0x62c0b2802f0dde) (w 0x4a40798d02832b 0x1b9c066853313ce 0x1e5c1e38919002e 0x1bbc1278073026a)))) (q (q (q (w 0x3360ca8165005e 0x62c377818f002d 0x118c14a4195805e 0x2fc56880f11722) (w 0x15b42b782ff0bde 0x14c0e981d70c5e 0x1bbc1f680ef0daa 0x6540668165005e)) (q (w 0x1bbc0c281350476 0x1a62066c18b005e 0x3c62a4846701f2 0x15bc05f85b31175) (w 0x14c3cb81d304d2 0xfb407782370c5e 0xf7400f801702ca 0x4d406686f10daa))) (q (q (w 0x3bc08b802f0dde 0x151200bc16507da 0xcf40d880f981e2 0x18bc0298a331136) (w 0x334378801f002e 0xbc37786d507ba 0x50a00bc13502ca 0x74c2d986ed07d2)) (q (w 0x45c2b685670b26 0x5941f680ef0c5e 0x5c375805f0b1e 0x7a40214017826a) (w 0x84c126402f843e 0x174c30f85830b1a 0x1af434a40439272 0x3be12783d280a7))))))))) (q (q (q (q (q (q (q (q (w 0x4d610f826704a9 0xd1c1688c07055d 0x2f20a1c69f0d5a 0x27744db40bd82b2) (w 0x1eac4ce85c90c0e 0x9940c8415983fe 0xea442a8976830b 0x6560838ca88317)) (q (w 0x74e0c88c7f00ed 0x1f820ebc23904a9 0x20d211cc81f0142 0x3282011c0250046) (w 0x2e142634025868e 0x1f84184838b060a 0xffc00682cf103e 0x164408782390fb2))) (q (q (w 0x2d2a087c2390fb2 0x17c40f87e10b22 0x32e08787a50196 0xf02087c11113f1) (w 0x2d343fc41118302 0x315a11cc2a5142e 0x1f6211dc34306a6 0x25e3f087a5012e)) (q (w 0x12fc134c1a3106d 0x20d43a7830284df 0x18b42db8bcf01b2 0x6b443042858e76) (w 0x18d41bc428f82c2 0x2ffc0be820e8527 0xebc1ec81ad12c2 0x32439d8367056e)))) (q (q (q (w 0xb8c01080d902c6 0x1d843ed82cf0f42 0x3419e80a10fb2 0x23fc039824882c7) (w 0x63c07e8bbd0256 0x1cec2ed85370a72 0x1e5c1f289a31442 0x1c843b0837106ca)) (q (w 0x9220c7c7df02c6 0x2ef407e88ff1996 0x176c552864f0a72 0xd9c15b83af1a5a) (w 0x1c840c785df0e76 0x1f643ef876102c6 0x1c120b1c6350142 0x205c1c5894d00da))) (q (q (w 0x3f416784130e76 0x77c2d58834831f 0x2ffc4b0820f841e 0x41c08582cf03fe) (w 0x1f643b087db01d6 0x1cea075c7210142 0xf4a075c0eb11ce 0x332c1c58161035a)) (q (w 0x63c39080eb102e 0x27f2075c0a10fb2 0x1d640c681e50342 0x58412780ef0da6) (w 0x63e00687210ec2 0x63441289ab0005 0x25642e883d70dc6 0x11b414382d70716))))) (q (q (q (q (w 0x318c185830d0b92 0x3f4001c1ff14b2 0x34390818f0343 0x1f643b087b501d6) (w 0x1f7c0b186350142 0x1e6c22984aa81d7 0x19242de8b6b0cca 0xcb40e841638a32)) (q (w 0x2ef429b87c3132e 0x18d44ae876102c6 0x1f620c7c7df0d7e 0x265c49c838b17fe) (w 0xa1e32486bf0a6e 0x2ef45488cab0e75 0x19243d2818f050e 0x63e3ef86bf12ba))) (q (q (w 0x13e43e18b49145d 0xe0a143c6350a6e 0x92444e873b0bb6 0x1d842db8b171522) (w 0x1afc0c786350f4a 0x176c35542998fbe 0x18d40b1879b1342 0x8b214dc29312ba)) (q (w 0x24345ed8735067a 0x2c5c14d829312ba 0x2400781448537 0x176c19c83b0828b) (w 0xaa60cc88ca8547 0x15ba157c1e50eb1 0x642158c5b919ea 0x82c025825503ca)))) (q (q (q (w 0x14e469e81c88417 0x1aac0a28a2d13ce 0x1c32159c5ed0ba6 0x76c24e822300e2) (w 0x7242dc82b10bf2 0x1a14307861f0a72 0x5144ac86ab0d02 0x6742fd42b18c6a)) (q (w 0x79417c419d8bb2 0x268c098862306e2 0x18d42ec85390cfe 0xabc17b42b7849e) (w 0x9a2077c24f01de 0x1212157c5b7194a 0x1e8425d833d07de 0x323415dc83503b6))) (q (q (w 0x1d1215ec28f001a 0xafe19e837b045a 0xaec1c58b991919 0x24c13487e917fe) (w 0xaba134c00d057e 0x1212049c0930b32 0xcf40ed8bcf0e9e 0x16dc31687a1106a)) (q (w 0x83457b42af81b2 0x12fc33342bb849a 0x7fc3b842bf8a32 0x4400a80cc8587) (w 0xb1627d84f50016 0x159c4628b9d1729 0x29b4198861f026a 0x16dc32a8145106e)))))) (q (q (q (q (q (w 0x2a62163c2490c5a 0x274a038c0710556 0x1dd416142c98c0a 0x2312168c3a9138a) (w 0x8f409282db9922 0xb8e32a81450492 0x4a425a82c90529 0x7da164c59100e6)) (q (w 0xb7a01bc883006e 0x25bc4b541f78b6e 0xb9626c81cf15f6 0x9242dd821f0bf9) (w 0x2bec4b7875485d7 0x10ca176c4d9039e 0x8f42b542f1892a 0x15c59542f38492))) (q (q (w 0x5a202bc6350a66 0x1cd412984630592 0x34c3d0835b06b2 0x2b7a0b4c7a90f3e) (w 0x1dec0e442538c1a 0x2e6a164c59905ba 0xbc43a181c90372 0x17b446680d909b2)) (q (w 0xbd62cc877a8393 0x174c4ef889f0515 0xa601480808517 0x2063f388d30e51) (w 0xf6a0e3c1c70569 0x2e3215ac1ad038a 0x440b242fb835a 0x2e6a180c00b002a)))) (q (q (q (w 0x73c1804303837e 0x13401740e981d2 0x1aac51281cb0bd6 0x3a2017c5331a86) (w 0x193c180404d82f2 0x18d42998ab30d06 0x1c8c2ef873c8397 0x203c5cb43018fce)) (q (w 0xc341fc85c901e6 0x14cc0ff88b50586 0xc2e0df8d2e860b 0x1b6391806d0e0d) (w 0x5a105c20b0469 0x2e00a80110016 0x5844ef88ff092a 0x562e98c2b049a))) (q (q (w 0x10c2c68055172d 0x187c2e9880f0c66 0x17e2021c5331272 0x101c00584990b82) (w 0x3c0b240438086 0x1f9a02ac0130012 0x2a188c7f31726 0xb400543138802)) (q (w 0xb60e28923124a 0x175c10681cd1689 0x5841858565049a 0x17140f48568839b) (w 0x1f40b2420d8c5a 0x57439141658056 0x322218bc7b9062b 0x32c3e643198c0e))))) (q (q (q (q (w 0x1f140ae86ae863b 0xe7c1d28244863f 0x51e0a38548848b 0x26ec1ca80fd04fd) (w 0x2ba453584cc84ff 0x18d434186850c42 0x1f0c1b68b16864b 0x25740b1800b0a6e)) (q (w 0x3e2194c63501fe 0x9244d340f9869e 0xf1412c8914865f 0x1482198c87f0f42) (w 0x1f9c52d83310112 0x26ec16780f90fd6 0x1cf411e88a48663 0x9dc1c983c31066))) (q (q (w 0x9ac4dd842b0d6e 0x26c423380f106aa 0x2a5c2a48545139e 0xcbc19880991a2e) (w 0x1faa198c9bb01fe 0xfbc51e4337847e 0x92411e81d905ee 0x16cc1f782f283b3)) (q (w 0xcc60cf83308673 0x23141c58cd30015 0x76c5968cab09f2 0x163c548887f02be) (w 0x2c5c19e890d0c92 0x9ac19480488677 0x12ea19dc3610676 0x76405f88bb0672)))) (q (q (q (w 0x33943de81d984d6 0xcc6198858f0676 0x2a197c19f065d 0x18d44ae816f02c6) (w 0x1ca219dc655028a 0x4344dd80f902ba 0x3e61978331066e 0x30ea18fc7eb063d)) (q (w 0x1c8c0918a1d0672 0x26c44dd815d1362 0x15242a284671a2e 0xcbc07c831f021a) (w 0x14344b240f98662 0x57c17582710a0e 0x25740058cab08a6 0x163c324890d162e))) (q (q (w 0x5bc31a86711086 0x48c2c887ce8247 0x163c3de8ce50212 0x189401a82fe8247) (w 0x271c07984d10c52 0x3c4215833d0d6e 0x2a5c2a4850d08ce 0x273c31785451a2e)) (q (w 0x33944dd810d1362 0x8f42c786350676 0x17ca078c4df0246 0x107404a42718b22) (w 0xf0c13c8307059a 0x119c21586b70726 0x151468b8a970a92 0x33644d889cf1376))))))) (q (q (q (q (q (q (w 0x18bc078827119ca 0x137c07c8123047a 0x1f400b40958662 0xdac133820b0322) (w 0x1e412480e7114a 0x3c611e826b0c5e 0x164453f87510535 0x160207cc0950f4e)) (q (w 0x7c406886570bfe 0xb3c5ae85910da2 0x1524244898b0247 0x9c63d4879f18a2) (w 0x18f2175c4891761 0x51c2a0432f8a26 0xcbc0918a0f0663 0x9c4167817b05d6))) (q (q (w 0x1eb43d387a90f3e 0x1eb40ec809501f2 0x1c6a07cc09501f2 0x1e7c3d480f902ba) (w 0xe341e04095812a 0x3e6686834f087a 0x23cc1ca82070171 0x2e628780c9069e)) (q (w 0x1cea091c7a50532 0x2643b080f112e6 0x1f343d281230652 0x48e3ec859100be) (w 0x1e9414c82490571 0x1ed43ed803c83b3 0xcec3ef872104e3 0x48c26f872103b2)))) (q (q (q (w 0x1e942c8805f0f9a 0x9fa04ac0950fb2 0x9ac0244123832e 0x28bc50482c48093) (w 0x73c09881c903b3 0x18d4299805509b2 0xa1c2de800a8393 0x1ca43888a09016e)) (q (w 0x2a4433787a10392 0x2de31a8055012a 0x2dc0e4c04f0bd9 0x19aa05bc095000a) (w 0x9fe4ae85bf058a 0x2c12a833510b1 0x257409d827f0bb6 0x2a09dcb6f0a52))) (q (q (w 0x73c17282f109fa 0x1ca213fc53309b2 0x4ec380827f1016 0x25402a80b7067a) (w 0x2de04a80050392 0xbc40dc89990015 0x9fe29984d9039e 0xc9437a838b11ed)) (q (w 0x195426c88c904fe 0xab2143c8e70a66 0x10412c80a711ee 0x72c1c582ad877e) (w 0x296c07c818d1736 0x21fc14387230e22 0x8fc1678adb0f42 0x14cc1a7812f1376))))) (q (q (q (q (w 0x3e605b88e7012a 0xe54686834f0559 0xd3c16787a114b6 0x3e435480050f62) (w 0xb1a05bc095016e 0x1aba07cc95d058a 0x25407c87eb0246 0x115c08b41cb816e)) (q (w 0x2c312849915f6 0x13640e782f100ae 0x195404a8533016e 0x23c13a40578396) (w 0x794327800b0b82 0x14cc55989650d06 0xa8c585408f8c6a 0x14cc25684f70d56))) (q (q (w 0x125459341178c6a 0x92411e84010016 0xa7c08bc11704eb 0xe2c3fb83bf0e22) (w 0xa1e31a853312ca 0x18d41238395008d 0x2e041e14047850e 0x23a143c29f04ca)) (q (w 0x1c441ca8287022e 0x254023833d06aa 0x11e02b81cb016e 0x18435c405795e6) (w 0x11a40f6824100d2 0x45e4dd803d0f26 0x45a0f6c5d902d5 0x23a08bc38b1326)))) (q (q (q (w 0x14cc08b8965043e 0x1cfc01e408f8c6a 0x7b2047c9bb011e 0x23a08bc00b092a) (w 0xcf41a983550686 0x2dc04a804700ae 0x3c06640478396 0x48a02bc0130012)) (q (w 0x15c023408f8fc6 0x140244047812a 0x334091871e819b 0x1405b80470fa2) (w 0x14cc0ec4047812a 0x239c17940b78c6a 0x142439a845708ba 0x4c405b87ad04fe))) (q (q (w 0x1d4426c81cf05da 0x11c04a83330a66 0x3e607c8332819b 0x2aac37f8cef0a15) (w 0x239c06981690e6a 0xa7413a41318a66 0x1bfc0c482650e6a 0x1eb4098846901fa)) (q (w 0x1e9c066871b01f2 0x11e04a80470666 0x256108875907a9 0x100c08582071011) (w 0x3e601184ba819b 0x169a098c29b0e85 0x12ec2a48295082a 0x63452b813101b2)))))) (q (q (q (q (q (w 0x1d0a0b4c3b507b6 0x62619e8293045a 0xf4c1c5804102d1 0x28d42a441698312) (w 0x6241ed818d02d2 0x5a414287de82d3 0x340c483db0382 0x58407f81ad12f2)) (q (w 0x321c68b4169808e 0x2d3c5dd842b067a 0xbac06682950192 0x2d740af873d0e7e) (w 0x26ec00682cf11ce 0x58407f81ad12f2 0x3aa07fc169008e 0x195407f87d90b22))) (q (q (w 0x3fe023867102d2 0x5141da829b0e51 0xcec18f41458552 0x111c2154145828a) (w 0xa540ce8b4f0016 0x26ec17580cd0492 0x16444d882cf16ba 0x5bc0b089b1062e)) (q (w 0x11c07f84df028a 0x92411e831282d3 0x5bc0b08715056e 0x26ec4d8815c82df) (w 0x137c0a2816902de 0x2c5a07fc04701fe 0x1f642c880eb0526 0x11c33880ff0ec2)))) (q (q (q (w 0x1e5c04a83da81ff 0x75a04ac24f037e 0x1a0c1eb86510422 0x196c3ac8a5282d3) (w 0x4ea0b7c33d06e2 0x45a0c4c0570526 0x221c07981f9005e 0xc0c185838b102e)) (q (w 0x18d439488e70e22 0x14cc4d1824702c2 0xbe026818900ae 0xcf408f82e902d1) (w 0x18d401780d30cde 0x11c07f80570a66 0x17940148232805f 0x71c1e980ef12b6))) (q (q (w 0x93c04a837103ca 0xbc0238161001a 0x3fc29980571346 0x17244db4029808e) (w 0x13631084cc805f 0x57a02bc1b710d5 0x58402a813d018a 0x335a02ac05f0212)) (q (w 0x19402f80550486 0x1560148047076a 0x63402e81050255 0x335c11e86d30322) (w 0x19402f858f1086 0xa41da867102c2 0x11c02a824f001a 0x11e4ae82c48053))))) (q (q (q (q (w 0x15a41f786270089 0x16cc022c62f0ad6 0x24007801680ab 0x7c3a140098026) (w 0x3e4dd87df0fd6 0x4e46083ef0231 0x74a04ac2670321 0x2a02cc07700b2)) (q (w 0xcf402a40778a6e 0x1624206848280ab 0x1c82028c0510b0a 0x68c48640c5863a) (w 0x1e640fc88f281df 0x5fc18340ff8052 0x1e640fc82cf11be 0x3fe07f87a50052))) (q (q (w 0x3be01480ef0bd9 0x14ec082c4990015 0x14cc49c861f0516 0x1ef42f641179856) (w 0x2408b8005009e 0xccc014824d01fe 0x2412680ff022e 0x26c00540ff8052)) (q (w 0x31c204dc5d30d56 0x17b432b85410c72 0x325c24385b30136 0x2844ef85f511fe) (w 0x240b085d3049a 0x3fc00a80ff0052 0xfbc3ff40158052 0x18bc2b4856d0b66)))) (q (q (q (w 0x3fe2b2823d0137 0x25740b186ab0015 0x95416c82fc8233 0x8f431782bb006a) (w 0x934004856509ce 0x3fe12680fe827b 0x1eb40afc7eb0245 0x18cc2e981190d5e)) (q (w 0xa400a800901fe 0x5407f40ef81de 0x232077c0ef0052 0x28436989df031a) (w 0x3bc1278161049a 0x23600a80290012 0x1e6413a822b0279 0x540148c2b0c66))) (q (q (w 0x3042b04015811a 0x3f450388250256 0xb3c0cc8151158e 0xfe45c48682811b) (w 0x332c45a838b01e6 0x562077c63517fe 0x1344267862107f2 0x293a07fc0f30c6a)) (q (w 0x29c1694159836a 0x1a4414486b082d3 0x155a0bfc9bb17c2 0xe540fd8817032a) (w 0x626167817d11e6 0xc34631838b005d 0x2f6453b402f83fe 0xe94358419590ee)))))))) (q (q (q (q (q (q (w 0xbfa0cec5d5073e 0x9c04241c1980a 0x71e3e08034810b 0x72e3f380731531) (w 0xba0e7c2d90ca5 0x132017c59301fe 0x18d445a802f07f2 0x10144e4402f8b26)) (q (w 0x105c0be821b020e 0x20ec36482d50ece 0xa841528c510da2 0x67c4c58a5d14ae) (w 0x28fc445404d95b2 0x16b462c40ff9356 0x766480823b03af 0x79616781eb01a9))) (q (q (w 0x332c0ff8107041d 0x81e167817d17fe 0x674094839f1309 0x520cec0fd158e) (w 0x58c03b420f8b2e 0x1de31a899712ba 0x1ac20b1c7851181 0xe941cf817d02d2)) (q (w 0x1faa0b4c2cf1376 0x5a2108c0090536 0x19410880150e96 0x36402941698212) (w 0xe940be82450d6a 0xc8c167874b1376 0x19400a821102d2 0x5a61ca80538212)))) (q (q (q (w 0x24098884b1079 0x36419e800b002a 0x21fc11085390a6e 0x95c0ee8965106a) (w 0x18d400a800902d2 0xe540848065041e 0x22b438641318716 0x7c0078805129a)) (q (w 0x1dc35787eb0f5a 0x2408480650262 0xe5400a89bb0716 0x2f843a5803a801f) (w 0x89200fc2cf12c2 0x315c46f801f0b2e 0xb3c1448be112c2 0x195456489bb0e96))) (q (q (w 0x1a940f181ea803f 0x18fc36e86e10d1e 0x196c0b188bf0c06 0x22201dc6551592) (w 0xe9435a80b50326 0xc8c32a8ac91376 0x60a00fc01f0076 0x984113803b883e)) (q (w 0x1ffa098c8c10cbe 0x97c13182270076 0x542cb801f0262 0xa62007c00f072a) (w 0x1f3403b86350f96 0x7e00481090fbe 0x1e9201dc67101d5 0x1f3401d8131872a))))) (q (q (q (q (w 0x7c32a820f00be 0x382007c38b001e 0x72c35740318062 0x5429987e701de) (w 0x174c26c832481c3 0xbe20b4c5330d0a 0x1e9c11b80ef03e6 0x171c0f980308397)) (q (w 0xf4c65180318b82 0xcf40b481cb0582 0x187c30780150cb6 0x1a142e986390c46) (w 0x2acc341864f0016 0x14cc004863512ca 0x3840b4c00500ca 0x2dbc29986850ba6))) (q (q (w 0x3c002839500ca 0x7a007c20f0716 0x3cc5c540e195b2 0x271418685c907f2) (w 0x72e31a81ff0586 0x41c5ec8c571379 0x1f6c0eb85d50216 0xd0c086811b15b2)) (q (w 0xefc070834f06aa 0x26ec00a800f0786 0x265c0e589d481c3 0x1db4553873c83bb) (w 0x1eb20f1c7e70f4e 0x78c0f5cb790566 0x2c286801517fe 0xc7a108c5370a72)))) (q (q (q (w 0x7c0ee821100ee 0x315a108c0150012 0x26ec443828917c2 0x2a10dc6551592) (w 0x176430f864f0062 0x268c0b786850d06 0xc631a80090f4e 0x72c0eb821b13ce)) (q (w 0x3c0708211002a 0x72e3a5821a82df 0x1e9c00680fd0e45 0x1b7c04f88ba844f) (w 0x42c0c9869510ee 0x15144dd80fd020e 0x75c2ea809f8a1a 0x195400a800f1592))) (q (q (w 0x64c01d87a48327 0x84432a816f0396 0x386007801501c2 0x40e3cc892b0205) (w 0x3cc16681db0381 0xc34183822107f2 0x1f620b7c1ff138a 0x434073816f0206)) (q (w 0xcf41e180e10c6a 0x63c1aa873b069e 0x3c00a83bf076a 0x320c2fc416f95b2) (w 0x22c0ac817308ba 0x43400580e7093a 0x14dc33e810f1186 0xd5439d816f0a72)))))) (w 0xcf456c818f069e 0xed41e183bf031a 0x54070800f0012 0x21b))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,2843679882733143546441091717388170630598434838),(2,1843287),(3,16980385985),(4,163),(5,14631420108),(6,12953264180),(7,17113276464),(8,119860593524871),(9,127554355699772),(10,2089000),(11,9798992004),(13,257515709196742786362407821330),(15,1148541063033487456),(17,4630945797),(18,68723436593172),(19,7674638256168252850309),(20,17114644520),(21,84121834545192),(22,8302007728899263537305),(23,9408839395470832623657),(24,5172583968452563177349272501223476),(25,1139534415212847257),(26,1099005867595169941),(27,626467785914859289138797387817),(29,77078319168370286485373024),(30,563008231967301657),(31,1130506872912248884),(32,4161183751),(33,5172603778213643898598333277913261),(34,1062977068026069044),(35,1148557008301695191),(36,963854438668599336),(38,262474724163383286121189875753),(39,139103322161238),(40,74357498236005668642996367),(41,9408397959134265647148),(42,1044925280818798644),(43,65289115531151080688779397),(44,70126183936239890450153512),(45,3910930445299886637081),(47,852055),(50,140202094542912),(51,22541666271237),(54,1035911486843437078),(56,56629211242513),(59,9408979006507848056884),(60,9002839860471919697972),(61,32039412254174128237494276),(62,84121834528808),(63,84122371432488),(64,9298194924635114946601),(65,1148544912935362722),(66,4219177000816017149921387940462633),(68,1824016129711423520),(70,3763572676488044281881),(71,126450682830873),(72,69827377405997),(73,139103724642466),(74,8560118008750942519336),(75,8265109688217842221120),(76,138548733771828),(77,1044959369370771508),(78,139654957023358),(79,67402226566411757988012036),(80,1148544913606451296),(81,123709421002838),(82,572025879132758024),(83,1787965339506745350),(84,7674552683927042113669),(86,1013416028762390664),(89,38387305919408948052926493),(90,262462633392378466706752110620),(91,9408979022453115904162),(92,563006582632652840),(93,106115556941849),(94,7748474770410060284051),(97,15053115179580162408514),(98,123159664394264),(99,572014334193311791),(101,123155570753623),(102,6980165639),(104,14647192218971268358150),(106,32038969428721474224758790),(110,1008923974744916054),(112,77077286110156012235653164),(113,69827176546369),(115,86321931657268),(116,631418941572175000628421140533),(117,631425590627289386889652273248),(118,4095636603756207259692),(119,77077212323132438330384425),(120,729669461564882984),(124,3556933637),(127,1823994135720493081),(128,139103321989173),(129,140203236253737),(130,123709689569486),(132,1015895),(134,77077286110108730618413100),(136,427877702889340951),(139,9408884439714115543202),(140,77078356160950271567216692),(142,134155921629253),(143,10804731924),(145,7114072089),(146,626467785730337810705343070260),(151,4026966021),(152,123158187999295),(153,60480119693319),(154,102266460979240),(155,56629211242521),(156,74224149053460),(157,9408979012007084130466),(158,1108012514274607144),(159,69827176079407),(160,123709420601360),(161,118781573940566444449562664),(162,631418941240133601251583557729),(163,53332689944629),(164,869264005636980760),(168,6509764628),(170,1148541615004549206),(171,4501284810151336230941),(172,66498484090637877402304657),(173,1135012671898640540),(174,58280626372633),(175,138546787131417),(176,12953460776),(177,200119505354796),(178,689131016530862120),(180,9408852891970023784512),(181,77078097870495646051860605),(182,7969700589106730508421),(186,29138736037893),(187,8302030241950000717958),(188,9408852905719288570009),(189,3355713563),(190,3355779079),(191,37782842811416860105424900),(193,6510215231),(194,8560118002702353498152),(196,3911007016939516403716),(197,8523726873),(199,9408848389469840867369),(200,8560118009300698333224),(202,15717437733653766312345604),(206,262463237560077312398479917060),(208,347128891935198186821422328782735672680473),(209,16980435165),(210,8523620411),(211,557140120994437534405532057628),(212,8302003220899375030417),(214,106115288473640),(215,69827377766466),(217,702640713217089569),(221,32988906004525),(222,1139537164662710374),(227,73753035132520476911509556),(228,123709420437590),(229,562984041838903337),(230,69823767986877196697575464),(231,74357940935341591244529716),(232,16980082875),(233,70126183868674899044253736),(234,490934144717930540),(235,57177826205701),(236,20771337627068775436921137836459237394),(238,631416523351488255918757888041),(240,1315075283132653572),(241,69520798351413833859055680),(242,262474722835019529689472671750),(243,67103352950395507508256809),(244,11611185192),(245,1148544911324184640),(246,77078097798430355365429373),(247,1071984268623323312),(248,4021795574921199894572),(249,11611185204),(250,11074052148),(251,1139541563112349748),(257,572025876515356719),(258,4686036002956274024514),(259,3911178174616077434921),(260,572025879267123266),(261,4705979597358883394684320961953832),(262,1139538264241578024),(263,2089065),(264,631417127814398063233345257534),(265,95668719894569),(266,126455515504777),(267,105565531840553),(268,2398355985748044619813),(269,4611965270744296136708),(271,11879686184),(275,1035883993683623959),(276,1144000077460652053),(278,4026966045),(279,69827377856572),(280,69827377619015),(282,8560118009300832780328),(284,14905446628855235551270),(286,11073388584),(287,105561505751093),(292,1908776),(293,833201118925619224),(294,15638257704),(295,106115287646248),(296,1139514613868953628),(297,140204176163038),(298,102266259734690),(301,102266460979345),(302,563017027993190445),(306,11879456808),(307,11879702568),(308,76776124467314048420003881),(309,101715093651496),(310,56629546958889),(311,139103724642356),(312,1008875042450710553),(313,572015431222042649),(319,77078319195397383284564121),(320,572014334193319983),(321,7449518127),(324,8389091381),(325,9408970008657193992354),(326,262463238002821688166518407172),(327,1139516819134160936),(330,58279350927366),(331,53330542239782),(332,9408848389469840867381),(333,1148557007630123072),(334,1148541614735728785),(339,9372085486470296240180),(340,6509994009),(343,1139533861496463389),(344,42374254122188759253699946481671544870),(346,8301904131263286157352),(349,1108012517094187048),(350,9372085506263317725224),(351,1139548160517480500),(353,495453140528119849),(354,1139534415615680718),(355,139103322210344),(356,76171108326355947365261436),(357,68726725025851),(360,67103352950395507575676969),(361,2150098844208105591415719610859524),(364,12550823988),(365,139103791710372),(366,15503909071),(367,1071986469190164532),(369,9335047911177783246888),(372,12818227225),(373,794703),(375,103916265316404),(376,9298172445126060269721),(377,129755525840936),(378,130857387696333),(379,846777896022474804),(380,9002857885867223318580),(381,8301904132362797785128),(382,9002839868169239298100),(383,9002857882567748780084),(384,9298194926836017578037),(386,77077323003596880587767849),(391,1130522268155822230),(392,9372081023002708713513),(394,8486186879330716229698),(396,88255237579957639766507524),(397,15905841277),(398,123159664861280),(402,9408875427566454497470),(403,8389492787),(405,69823015378970),(407,68725987041306),(408,6510215221),(409,123709420994624),(432,2072663),(433,307041168527758110209454997532),(435,869298643609600157),(438,139100906020916),(440,106115557072948),(441,8523620417),(446,35738289020960),(448,139100905775156),(451,314474552710721136029979852844),(452,9298010295745312423989),(455,262463238002884740209696759812),(456,38387305919393554822930461),(461,571992890830880815),(465,8523595835),(495,3911115110478472429574),(496,70126220825214540153864254),(506,4362412049),(507,13691822212),(519,140203236442318),(533,123315045764135049763504172),(536,15053020595190753755202),(542,562985691106353184),(548,139653077975166),(552,238718270792998917),(556,76775349870719781284741294),(564,204817),(578,139101375791268),(604,4563820564),(610,1338799984786681399450123550998534),(622,68723503505433),(625,572017632728326185),(627,15503564852),(628,436884902009765913),(647,68723839246356),(651,8523620439),(656,14905446628856040955950),(683,292768064666509353),(693,129757942939812),(703,74357239927539943622254739),(723,7181492294),(725,468396903785209861),(728,292763115857453076),(743,572025879132741702),(746,3910988990995329368068),(751,68723033743385),(752,126456722956352),(756,292768063391244305),(758,16913186940),(761,139103657705574),(778,69827377741886),(791,2007092),(800,69825498669118),(803,571992890361118765),(823,4026966041),(829,8707750515283405938852),(834,140203706269886),(838,8523137049),(839,1751958533056086060),(840,1787965337157812228),(841,869298093920936096),(842,1823994134176776196),(843,1842008532686258180),(848,3252517),(851,262474118076930293647676858374),(852,126458938441830),(855,138546787024920),(856,1783483730447679532),(859,1842030525603495980),(860,1176501089039917271056484411686916),(861,1338760365869130634451910846971913),(862,163859),(864,139101174267956),(865,2576128482901506729126833940480006),(867,69825297096763),(872,14610298737421724516418),(882,274853519207743932435632537604),(883,1143994578694602878),(891,1008892088639291413),(894,139102583488540),(905,139103321694260),(921,38387305775271218646384658),(923,2150098844208105591415721020260358),(928,9335047902374241239068),(933,3557105669),(934,574474001885821943895133003829),(937,140204511649982),(940,140200686117036),(943,557140121031331022552951160860),(947,4094124070),(966,7896071240446439505981),(967,8523538485),(970,139102583783488),(971,106115556941876),(973,1139514621251829812),(976,4026966036),(987,69823350931488),(989,69823350874141),(990,127551737962549),(992,1022420481855488052),(995,1022418281489924148),(1001,1008889885857587221),(1006,29140413980717),(1010,134156258173124),(1016,1135011021691519029),(1019,4362567709),(1021,8523849822),(1027,9408978994413287260212),(1030,8523849825),(1032,8254898198),(1035,4161183766),(1038,74357129228999522687541286),(1039,1040471),(1046,572025874367619093),(1047,69827176415297),(1049,57181517258799),(1050,3557064724),(1051,16980345020),(1054,1148556451766411303),(1058,8523620377),(1059,1112516663658709044),(1065,725165861937872960),(1069,140204712370228),(1073,4362485798),(1075,69823350849574),(1081,4949373464362417805378079053742104),(1084,144297005627674729323015748231728120111110),(1086,69827377741889),(1087,4026966052),(1088,85772107948053),(1091,4161183782),(1095,69823350874150),(1097,8523235366),(1098,8523259942),(1099,8523849788),(1100,557107),(1104,1148555905367113890),(1107,9334881253798960111668),(1108,9003056067339631960186),(1111,10133970982),(1112,68727664648261),(1113,1220676),(1114,9408839333890665005097),(1122,139103792021668),(1124,1148541614467260561),(1130,69825297104934),(1132,2147688455),(1136,1946361864),(1137,9076770979996205047831),(1139,8389042205),(1142,9371914347487110922366),(1143,35737685082141),(1146,8523620381),(1150,1071986468787191953),(1158,17114833116),(1161,69827377504309),(1163,562985691106377760),(1167,8523849815),(1169,1013428677844263072),(1171,7969822190145161576581),(1177,9076843046387410083975),(1180,140204511650014),(1183,9335065929974206136480),(1189,127008023036070),(1195,9335151509363249086587),(1200,562979093835259945),(1201,69827377872958),(1203,9298194926832661831741),(1208,5839003701),(1220,8523620431),(1221,6510305312),(1222,8523595801),(1225,4160954387),(1229,14905446626656480772125),(1231,8523726945),(1233,9408839394919600980130),(1234,572025876515258397),(1237,22542136057863),(1239,869298093987987519),(1242,8389091357),(1245,67),(1248,32038895664264827462058000),(1249,6509895705),(1250,468430990793490473),(1254,8389009453),(1255,8389140539),(1259,22542136057861),(1261,14905446628854698606621),(1263,1148545463832150192),(1264,17046528094),(1268,572024229798355023),(1274,1148555359436914878),(1282,1144020420103487504),(1283,3355754521),(1290,4095636594410358423596),(1295,9335151509363249086651),(1304,626471413061253001856599474333),(1311,1823994134646661126),(1314,16845348972),(1315,468430989316923428),(1317,69823657410009289765077124),(1318,69827377872990),(1323,6510207008),(1325,56629211316271),(1331,5172623582532897679568863211520038),(1334,16980590812),(1336,56629211340841),(1343,117660629925952),(1346,68727664689229),(1347,7969822190145161560199),(1350,134156258173092),(1352,4362510365),(1356,56628070391816),(1361,436884899660742676),(1365,1013431976714281105),(1368,9076870068535266394247),(1369,140202833731774),(1370,16980590780),(1379,4161183769),(1380,2064491),(1382,67076786634805),(1383,8523259929),(1387,53330676531248),(1388,6510092336),(1392,68723033743380),(1393,140202632142911),(1397,8302025743848334164063),(1399,14966317181),(1403,9076843046387410395302),(1409,8302007728900203028615),(1411,7969714099905477402633),(1412,69823350931504),(1415,56627600588825),(1416,69823350874134),(1419,17114833084),(1426,436884902144081949),(1437,29139809804310),(1439,6509797393),(1446,1819512527936544812),(1448,981897982155882520),(1452,67707741933633084106915988),(1456,794711),(1457,1765472083670319150),(1458,68723839320093),(1460,8301827550826086908040),(1468,140204712976574),(1479,6510272577),(1481,69825901010985),(1485,1013431975707672733),(1490,999917878961578119),(1492,69826370846742),(1494,1013398437112578076),(1499,262470492037476332792856092678),(1500,16980435108),(1503,262470492037476332790507159556),(1504,1144000075715584033),(1510,69825901010991),(1520,434195),(1521,69825900912665),(1522,7674714813513627435144),(1526,9999654948),(1527,1013398437112283152),(1535,56629010014249),(1537,10133946421),(1544,8523137046),(1553,8523849836),(1557,140203236532443),(1558,69823350833181),(1561,69823350833177),(1563,5503508489),(1566,122604069830694),(1576,6510190624),(1577,13691822217),(1579,262463237744544753136515039236),(1584,436884902144081945),(1590,15089733919008555704326),(1605,307041168638452088749129244700),(1615,17046446167),(1620,2150098845719558045365482201071620),(1625,702645111263600673),(1630,1035913686403563541),(1631,292763115857379348),(1632,12684009508),(1634,69822545518633),(1636,56628405936153),(1637,56628405936150),(1642,139653412798569),(1645,292756517713813524),(1649,58830784634918),(1651,16980386011),(1654,21442624430087),(1656,38487470710809),(1662,22541666271249),(1666,1148557009174118615),(1670,68723839246372),(1672,9076811514592278274198),(1674,35738288988177),(1675,68725986926624),(1679,139650796069038),(1681,139102583455768),(1685,14966071328),(1696,1144000075715813441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2579618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ffc004829b0fcd 0x43e00a8103002a 0x1e9c68285c90585 0x5be33881490d5e) (w 0x5bc08d829b0101 0x43c08180150012 0x40c0f14081802a 0x1aba087c01517fe)) (q (w 0x2c08781191386 0x143429c85370cfa 0x5431a80090102 0x271440e8c368103) (w 0x89a087ca9903fe 0x18d4087816f8206 0x175404f8015001e 0x19540e58ac903ae))) (q (q (w 0x54070800f0102 0x2ffc403409f821a 0x1e9404b80eb021f 0x19c4070810d013e) (w 0x27e00780150012 0x27c0328ad70f99 0x63a04fc05f001e 0xf0c1df8353033e)) (q (w 0x27c0078015076a 0x194040821081c3 0xb3c4b0408180be 0x196c1318656821b) (w 0x1944fa803082e7 0x5bc3a982268063 0x18e4408830703fe 0x20408681730c06)))) (q (q (q (w 0x54070809f001e 0x1d645ff807682df 0x5bc3d2809701d6 0x27c12b80e100ca) (w 0x3c00a80090ce2 0xd3c1df407780be 0x1a0c327800a813f 0x38629986351566)) (q (w 0x1f9c2e98c2b0591 0xefc19e813b060a 0x1dc004800f002a 0x174c5cd873c81d7) (w 0x386299868501c2 0x9fc391899303b1 0x4ec4dd87e30e7a 0x40c1aa8009067a))) (q (q (w 0xc14075835501c2 0x1dc1df83c3031a 0x1aa2070c00f002a 0x542e485d30586) (w 0x1c7c07382fe81d7 0x88409082cd03b6 0x2a640ff830d060e 0x48408186a88243)) (q (w 0x1e3404f868504a6 0xf0c19e804f0bda 0x3ac1da805f077e 0x3c03b801501c2) (w 0x50407381588243 0x13f401e83f50e3e 0x1f444dd812102aa 0x13c2f6878d013e))))) (q (q (q (q (w 0x1dc1df80e1067a 0xed402f800f002a 0x11e023890c813f 0x3862998179034d) (w 0xbc407080e90ebd 0x772070c53309b2 0x17c032853302d2 0x38439140e9802a)) (q (w 0x3863f388e7158e 0x342ea80670e45 0x1d6412b80e1044e 0x5402387e30f4e) (w 0xc14074810301c3 0x27c032800f002a 0x752007c07700be 0x3a03bc327150a))) (q (q (w 0x1224215400f841e 0x58c1dd8d170a92 0x273c34786b70dba 0x29c400a409f9376) (w 0x3a43f1818881d3 0x3a600a89bb0e96 0x2c5c08c85db0f35 0x3dc55141198c6a)) (q (w 0x3de4dd8695147e 0x3dc41e87eb0471 0x1abc0d889ab13ae 0x3c00480e90232) (w 0x5c45ac40e9802a 0x1ce407980bf0e3e 0x85c66587a10cde 0xcf41da805f1522)))) (q (q (q (w 0x2c942868ae281ef 0x216c3cd873901ba 0x2c5c486833d01ee 0x17b402f80150012) (w 0xed40c780e90f9e 0x14a06ec05f002a 0x512029c00f0fba 0x181c029809909be)) (q (w 0x1eb415885c90afa 0x2414d87e7107a 0xe2c02f8065002a 0x43a029c0dd0102) (w 0x63c00f87df0716 0x5400480530fb2 0x86c62b8296803f 0x26ec3a5828917c2))) (q (q (w 0x14e4e686551592 0x195456482a1013d 0x540078099939a 0x1244246842a813f) (w 0xe7c0c189c10d6e 0x273432a8ac91376 0x182416a807681bb 0x37418340778c06)) (q (w 0x27340ff883300ee 0x1e9c006831481bb 0x14c04f80dd1376 0x195400a800f1592) (w 0x4c403b8306813f 0x1e94152883303fe 0x27c3ec87cd0076 0x3c02f801f0caa)))))) (q (q (q (q (q (w 0x330408c401f802a 0x4243f387cf162e 0x7e107801e813f 0x40c5bc87eb0099) (w 0x17c00f8573002a 0xe2c0f5404d9376 0x13600f804d0102 0x5402680a1031d)) (q (w 0x121c0f7404d803e 0x143429b85410016 0x16cc52280308103 0xb7408182df0102) (w 0x174c2b9829f0b32 0x14c04c8065003e 0x17c00a800f009a 0xd3c09882188063))) (q (q (w 0x13432a803b1a1a 0x7c2b98671012e 0xc400a805f0f9a 0x193c29b89f48077) (w 0x40c16f85b90016 0x1f3401d85d305ba 0x7c00a805f0062 0x11c00fc0150b2e)) (q (w 0xee407f86ae8063 0x20f418280ef0472 0x3c01887e70fd6 0x5400f85331376) (w 0x1362cc81168077 0xee00f80090076 0x164c10e8117013d 0x7c004803b0b1e)))) (q (q (q (w 0x140e4800f002a 0xdc40d0403b803e 0x26ec33880ef0d5e 0x11c3d689a30c6a) (w 0x1401d80650a66 0x14e00a801f0012 0x91c2e98c2b0085 0x1f9c2c980528087)) (q (w 0x11c3d689a30086 0x2401d80650a66 0x14007829f002a 0x7b4005403b803e) (w 0x11e555829d09fa 0x232426c802f0e0d 0x299a029c533002a 0x7fc182838b076e))) (q (q (w 0x20629986350e46 0xec0408137011d 0x3c00a82ab00a6 0x12640b54053803e) (w 0xa442c684070016 0x10c342861f1142 0x14c2e98c2b1272 0x3c01d829f0012)) (q (w 0x165c00f85330c6a 0x21e414a4043802a 0x22d420183fd00ee 0x3ac2fc405383fe) (w 0x14c0aa85b9072a 0xa94150803b053e 0x127c00287b10fa2 0x5400782ab0282))))) (q (q (q (q (w 0x14e021801f0d52 0xa7c029859913bd 0xaac0218141093e 0x14e00f800f002a) (w 0x163c2c989df0d51 0x10c0a0849f00a6 0x3c14f80150556 0xe2c0704043803e)) (q (w 0x14cc00a802f064a 0x7c002804300ca 0xddc4d78304805f 0x1c6c39189a3037e) (w 0x1e5c00140538a66 0x18d4338806d0dfe 0x136402980fd1376 0x10c0028065005e))) (q (q (w 0x54007829f003e 0x127c02340038012 0x3f42348b3b0006 0x3c14f800900a6) (w 0x136429986350076 0x10c0328015005e 0x5a2001c01f000a 0x1c8c007c3050716)) (q (w 0x5401784d90076 0x7c002804300ca 0x194007803a808f 0x5400f80050086) (w 0xc041138128801f 0x11c039800f197a 0x195401784d90006 0x1402180650076)))) (q (q (q (w 0x132001c015003e 0x1402180650012 0x165c001400f803e 0x2a001c015001e) (w 0x3e2e98c2b05ea 0xb4a00ac06f0d75 0x3d403486950a42 0x32fc093812d01f6)) (q (w 0xbe12c8b4c803f 0x262c52b8c51177d 0x5440cc81750182 0x2342d380fd019a) (w 0xe3c00a812a8077 0x7c21e80cf0182 0xd3c48b83c104f6 0x108420d803a802b))) (q (q (w 0x3f40cc812b0a8e 0x560cb80148077 0x10e3d78a910e89 0x11e06f80e50dcd) (w 0x12bc08980df0179 0x122420f807a809b 0xe5402040538a8e 0x11c0a581ad0f5e)) (q (w 0x144c36880d10072 0x2bc04388ed0fde 0x1c3c03f81b504ca 0x152424384930912) (w 0x1cac2a28c510006 0x1ea2032c9bb0006 0x147c032406d851e 0x20d464587a080cb))))))) (q (q (q (q (q (q (w 0x196032854480df 0x1de00187ef02b9 0x2784029407b9376 0x1a4030807b0a3e) (w 0x14e0698c51025a 0x10a032c0650006 0x1d1447387f3057a 0x19428f80030e56)) (q (w 0x10e00180530a8a 0x1fbc05f8139008d 0x14e29f8146808f 0x2f940a5808711d9) (w 0x1224387804700fe 0x6b42a084870926 0x1cac029819f0f5e 0x38a023c18d0006))) (q (q (w 0x10a029c5a90b4a 0xa0c33c4065833e 0x1045db407b874e 0x6bc1d4806f0c82) (w 0xe8c03d806f891e 0x59c03fc51f0a82 0x20602389891376 0x10c040806d1591)) (q (w 0x262403f406d80ca 0x11c032806d0e4a 0x6644dd81670086 0xc5e040478086) (w 0x10c023851f00db 0x1504244806e80ff 0x278405983a300f6 0x1b44dd800300fe)))) (q (q (q (w 0x10e021804700ca 0x88a023c20d1461 0x1fca031c0630402 0x14f43a288e7055e) (w 0x76c19e848480cb 0x1fbc0c4406d87de 0xdcc3a5800300f7 0x9a43f9407f9376)) (q (w 0x10c44c5817b065e 0xcc43958697091e 0xb3c154817d05d6 0x1ebc3f78be10e96) (w 0xcc2040c0030012 0x1be4c481a500de 0x21e0b38081198a 0x20404385a5133d))) (q (q (w 0x1fe02189bb00fe 0xe5c2ab80411951 0x1ba040c053198a 0x2f840408cc511ea) (w 0x1b425d406f8e96 0x2b2406c822d106a 0xc032806f0e7e 0x19603f80431376)) (q (w 0x9342db8565008d 0x41c34840478012 0x7a433d856a80db 0x223a037c21f0b76) (w 0x6f43ec407f83fe 0x10c46368126810f 0x1364016408d81fa 0xd1c1ac86b0805b))))) (q (q (q (q (w 0x129c1f881f0811f 0x25e25a84bb0cae 0xd9a04fc00904a9 0x243cd40a18012) (w 0x2f60048a4a815f 0x49206ec00904b5 0x2404140e18012 0x3a600480f08107)) (q (w 0x2da075c0090399 0x2409a40b78012 0x3c6004820a81df 0x24a07bc0090515) (w 0x13fc16340098012 0x53c06f81648127 0x42c03640fb82a6 0x3fe26c8b0280db))) (q (q (w 0x6442b5845918a5 0x91c10f85bb03d2 0x8d410a81908207 0x70c0d482c48217) (w 0x29b430f88c4821f 0x4661018736822f 0x4863ea80070f45 0x7a092c10d0339)) (q (w 0x1c39440c7818e 0x1f8403287d68253 0x48c3d741318006 0x40600187f30202) (w 0xb1a091c0030fd1 0xc3f941358346 0x27402187e0826f 0x4da09cc1370006)))) (q (q (q (w 0x2b3c0918139026a 0x7e41fc894a8273 0x76c1f7822319e2 0x18b42db8bb90fca) (w 0x4c209dc0730b2e 0x4ec0e44131959e 0x2b3c09181370262 0x1eba098c1090272)) (q (w 0x33b404641398006 0x664289851d18a2 0xc3f78a070076 0xf5a01dc2cf1376) (w 0x6fc05d808d85d2 0x177c3a2803b0fc2 0xee001813902c2 0x1cc16784510249))) (q (q (w 0xc3f7803b0f92 0x1f8201dcacf0262 0x1fbc01e40bb8006 0xec092c0030f92) (w 0xb6a01dcacf0262 0xcf404641318492 0x4e40b087a1023e 0x30ca046cacf01a6)) (q (w 0x14c2c88197018e 0x34c4dd803b011a 0x1a8c18c857c818f 0xf0c34a827904fa) (w 0x1a400f838f01ea 0x1644093812d00c2 0x18614c87e0803f 0x32fa00fc197003d)))))) (q (q (q (q (q (w 0x23401d801f032e 0x1a600187ee803f 0x1f2200fc0c7003e 0xbc63040d38006) (w 0x1a54290887f09d2 0x296c03081b111b2 0x1a41da82cf0202 0x5406080cf01a6)) (q (w 0x31c03480d3003e 0xea00ac03b011a 0x225200ac0151992 0x1a840f080010d4e) (w 0x9431d813f011e 0x76c5dc87a10e52 0x1cac3918725106a 0x1ca2000c0150006))) (q (q (w 0x20d404881db1772 0x1cac3918001002a 0x1caa000c0150006 0x5400fc00306e6) (w 0x4a40328720805f 0x185419080ec8077 0x1bc1c5809f12c6 0x22043e980a101d6)) (q (w 0x4126813f0086 0x18ec31b85650576 0x1cac39180090e52 0x1c6c00a871f0006) (w 0x2443944061802a 0x1c8c38d80610012 0x18600a80030e56 0xe5c5888111105d)))) (q (q (q (w 0x10c09a87d280df 0x5438f80010e46 0xd2c0dd8b088003 0x44898728811b) (w 0x54001872b00c2 0xd8448f87288003 0x1c6a030c001002a 0x5439184bd0106)) (q (w 0x18439540838002 0x44b880150106 0x18601d871a8003 0x1caa041c0150e3e) (w 0x28600a8003101a 0x258c02085cb01a1 0xcf40df83d70716 0x2b843d086b10e22))) (q (q (w 0x2f3439289bb004a 0x9600a80030e56 0x4cc2e785cb0855 0x1ac435b80a70806) (w 0x1cac5e687251376 0x3062c880150006 0xd1c19581870611 0x9406083a10746)) (q (w 0xc39580a10e42 0x20c00a871b02c2 0x1c42012c001059e 0x10c47787210126) (w 0x9400a871f059e 0x9448980150e52 0x9600a80030e56 0xc39580910105))))) (q (q (q (q (w 0x92049c025002a 0xc3958093011a 0x42c8805f002a 0x9600a80608003) (w 0x18b43f282c5006d 0x15942cc8bb90b6e 0x1c8201bc00105ba 0x1ca40128037005e)) (q (w 0x5f40bf4025802a 0xde662874b005f 0x400a8725059e 0x94030c0030e56) (w 0x1c7a012c0150e46 0x9201dc0150076 0x4001872b00fe 0x1c7c01d871b002a))) (q (q (w 0x540304025802a 0xa943234025804a 0x9400a80030e56 0x9408680830002) (w 0x42cb805f0002 0x1f9c043873c8003 0x9609087cc802b 0x4dc00180070fc1)) (q (w 0x7e428683e08077 0x17e1cb888f0e9a 0x1d1201dc03b0271 0x28c3d140618006) (w 0x20e1a7811880ff 0x21e3eb891300fd 0x24e2049c1c90639 0x347c15a40a181ee)))) (q (q (q (w 0x2d8a051c16105f6 0x1fec4b181430a56 0x24409f83a90183 0x28c31d89130f52) (w 0x400186370576 0xe5402084c4818f 0x2bac33c40c98192 0x6e40bb85c90016)) (q (w 0x3cc3a185851a22 0x223c58888ef03f2 0xe5c167805f081a 0x28c09a87ad026e) (w 0xc2b282dd0576 0x17e00084d90c6e 0x4540b28057002d 0xad202bc0fb0226))) (q (q (w 0xb40b080a30fe2 0x205a051c0010006 0x13641d487fb11c6 0x1eec00a40cf8002) (w 0x15a068c1231226 0x14d40504057835a 0x1f5c20780a1892a 0x24c126807f1226)) (q (w 0x31a069c0010f9e 0x4fc06040c78aca 0x3061d480910c76 0x34c12680c700bd) (w 0xcb40818388818f 0x7140d683d9056a 0x92401681610066 0xc00080d10f4e)))))))) (q (q (q (q (q (q (q (w 0x32428740d181a6 0x195405187af069e 0x934063805f059e 0x26ec069800301a2) (w 0x15e02b800080bf 0x18b457b81a3008d 0x223c3ef873b03f2 0x159412689130f76)) (q (w 0xc743ec86370176 0x1f7a023c05f0002 0x1f6c05d80090182 0x17c02387a50fb2) (w 0x3e050800e808f 0x11c00080050195 0x2862b9880d00bf 0x17a02bc1b700ad))) (q (q (w 0x1ef43d740a391ea 0x1e8a060c0030a2e 0xc06087d71226 0x272060c57300be) (w 0x3042f6879506e6 0x15cc02f8003049a 0x3062b9805f0086 0xc063cb610fad)) (q (w 0x284064c57300be 0xa3c05186fc8143 0x30400080a10bda 0x17c02180c90ae6) (w 0x24c000405f8ae6 0x112464f831c8143 0x207c000805f0052 0xa448987d68147)))) (q (q (q (w 0xc72060c0a300be 0x26ec060807f0412 0x28c3eb87d10002 0x1f5a060c05f0052) (w 0xa405180c986e6 0x304000809300be 0xa3c37e40cb8146 0x44dd851f0166)) (q (w 0x17c3e880290fae 0x30401285ed0f2a 0x10c012c0a30196 0x18042bc80e28053) (w 0x8c00e84b7084a 0x26ec29082e10d2a 0x190c0cd86b8803b 0x1bc09787b7077e))) (q (q (w 0x2340298733003a 0x11c1678281111e 0x41c1cb8041097a 0x7601480251622) (w 0x8e49181050abd 0x13646738bad0e82 0x76c09840438f4a 0x10c11680d5067a)) (q (w 0x1ea44dd83a90082 0xb3c14080010f5a 0x7401284bd008e 0x339c011401d8052) (w 0x136403084ff0372 0x4e409b80bb1522 0x940148001003a 0x76c1248568803b))))) (q (q (q (q (w 0x20d430686190b66 0x128c05380cf1846 0x15dc32d8acd011e 0xea4443804112c6) (w 0x2f34012823f1376 0x11c48987a50c76 0x9400e84bd0052 0x8c05c81388047)) (q (w 0x12f40148047003a 0x1644023401d804a 0x7401284bd06e6 0x335400e805f0bc2) (w 0x76001805f003a 0x8e01280570001 0x10639d80330e85 0x1f7c0e2816107b5))) (q (q (w 0xb9c0ed8131035a 0xb3c11680d9067a 0x401280230082 0x1f7c147873a8083) (w 0x94000804109b2 0x266c07c86948087 0x41c021822d01b2 0x26ec1d480cd0612)) (q (w 0x1f6c02382cf0502 0x12f4000804109b2 0x36c25d4041804a 0x23c1c3806d1162) (w 0xc242d2865b068e 0xa044dd83a912c6 0x104048863b059e 0x164401284bd008e)))) (q (q (q (w 0x10601284bd008e 0x136401188e700c1 0xa4020803b0176 0x741da80250002) (w 0x29c35e8080803b 0x155c19f86b10e96 0x223c662839703fa 0x2ec3d287db011a)) (q (w 0x8e032801d1376 0x1cdc00e82a10735 0x9600e85b11376 0x5c00c8b1100f5) (w 0x53c54380f30226 0xc00e89bb042e 0x401181b909b2 0x741fa870c8033))) (q (q (w 0x2e942968011127e 0x136410b815300ea 0xcf408a80ff0372 0x26ec0298083004a) (w 0x742d880170072 0x2fc00080df01ca 0x1c3a008c0230032 0x85c0a983f500ea)) (q (w 0x6e426c8003003a 0x39400b81150046 0x44000801901be 0x77c5f6814e8023) (w 0xe7468a818917de 0x7400089bb0f76 0x14c10b839d1806 0x8c00084d9003a)))))) (q (q (q (q (q (w 0x6454880608033 0x1b1c36140118022 0x2f43d088350a1a 0x1e9c0a78927017e) (w 0xc245ff80f3020e 0x85c16783a902fa 0x401184d91376 0xc00887af0f52)) (q (w 0x4429e8853003a 0x55a00cc0010046 0x41c3618643068a 0xea40be830903ca) (w 0x8e00e89bb059e 0x1cd400187af0f52 0x72008c0110032 0x1f62008c0110b2e))) (q (q (w 0x6600e80bb1726 0x963f388e70e79 0xc4401980650031 0x7400180110002) (w 0xb45c980248053 0x4400080650032 0x660148655003a 0x643f782070fd1)) (q (w 0x740018029021a 0x8e01187428033 0x4011802d0fbd 0x8e00883b50076) (w 0x6600c80090021 0x19400c87eb0045 0x1f843ed80368033 0x8e00e810d059e)))) (q (q (q (w 0x18439f8cc5005d 0xb3c473874b005a 0x8c008801d021a 0x400180650032) (w 0x17ca008c01d0b2e 0xea43ca8bff0012 0x418e801d06e6 0xc00885ed013a)) (q (w 0x4440680c68013 0x418e80090006 0x4405040018022 0x429e85ed06c2) (w 0x21c00040098022 0x1e3c00480110006 0x4400180010892 0x2603a80168003))) (q (q (w 0x45a008c001039d 0x66000823d0492 0x76000836d03a1 0x8e00080490e3d) (w 0xcf42d987c10ad1 0xa602e88e0804b 0x16a016c05304e5 0x2c3c54c82591066)) (q (w 0x99c078402f83fe 0xde00080448067 0xcf41c08cb30781 0xde00085b7006e) (w 0xe600980551845 0x1cac1cb80370d5e 0x92411e826b0006 0xfbc45940378002))))) (q (q (q (q (w 0x16dc46282f30f8e 0xee0008249047a 0xd43128d2b09ad 0x3bc0d982d905fa) (w 0x4540c8805904ca 0x211c09e862f0056 0x40748249047a 0x5c03e81d2806b)) (q (w 0x211c09e80350083 0x92411e862f00f2 0x9400940358002 0x18bc01a872b1846) (w 0xec3578249047a 0xc0008023006e 0xd60008038804b 0x2b6201bc593148d))) (q (q (w 0xe600086af0132 0x9200dc4a90035 0x30f40f3403b8072 0x218a021c39703fe) (w 0x39c1c082ff059a 0x276a022c0010c5e 0x1143a281ab0112 0xa32022c1ff0fde)) (q (w 0x11e031822300d6 0x7fc02281db006e 0x27a024c5970fde 0x175c1778053943e) (w 0x68c0fb8bb909ce 0x15600085b70c5e 0x1541b980490245 0xc012803b1376)))) (q (q (q (w 0x1261b981228077 0x11600183730089 0x1f8c09183910e79 0x18bc54688a7008a) (w 0x11a022c0010b6e 0x165c0ff803719c6 0x2bc02940378092 0xdc0d181f70bae)) (q (w 0x16dc02281db03e6 0x44dd862f0072 0x322012c0250076 0x7e00f80250006) (w 0x2cfc01581850dfd 0x3a403c87350082 0x211c09e862f001a 0x960008249047a))) (q (q (w 0x8d419e804b10e5 0x1c6c0b088970322 0x8f431786af004a 0x96000824b0492) (w 0x2bc1b680330081 0x231438d87c100f2 0x211c09e80250d82 0x924125823d0c5e)) (q (w 0x3439540258002 0x94019c0010272 0x20b400d40258006 0x345c1f8848f150a) (w 0x5cc288809703e2 0x165c10289891846 0x1abc31d87a90037 0x1c9400d40378002))))))) (q (q (q (q (q (q (w 0x1abc31d8037001a 0x7fc449401b8002 0x2a3417f87a7059a 0x39c12885b70c5e) (w 0xde000800d0e6a 0x88c14a806b0329 0xe600081ff00c6 0x1540d1803f0cd1)) (q (w 0xdc0ed80390f4e 0x18bc128873501ce 0x23d4000800d0f52 0x9400d85971312) (w 0xde4dd80030066 0x18e44f488f50071 0x9bc0ed82bf0e46 0x1c9438d85970d82))) (q (q (w 0x26ec00d85b7006e 0x401280030066 0x1c7c00687a28037 0x6e00f801b0002) (w 0x1f040158095015d 0x9245dc88c50082 0x411e862f00f2 0x965c7801a803f)) (q (w 0x29fc2c7823d0069 0x42400187af097a 0x1e9a019c001001a 0x164c2598c23023a) (w 0x1ebc53f862f0066 0x3408484a50006 0x1caa019c001097a 0x6c01980030a2e)))) (q (q (q (w 0x1dc422801b804a 0x22a200dc01b1376 0x71c17b40258f82 0x18bc3cb824f0067) (w 0xde0008249047a 0x96000862f0049 0x9201cc0010135 0x18bc0194025867a)) (q (w 0xd8402740338002 0x27c2eb81f70077 0x427386af003a 0x4135801e807f) (w 0xb1424a82e2803f 0x6c00f87210032 0x417c401f8002 0x11e00082fe808b))) (q (q (w 0xb62024c0010c5d 0x41b6404b8002 0x15600081f480a7 0x2ba02bc0010495) (w 0x41b140598002 0x17e000871280b7 0x522031c001054d 0x405a40658002)) (q (w 0x1b6000884680d7 0x1aba037c00105bd 0x427340758002 0x1ee00080e680ef) (w 0x1b0203ec0010f2d 0x407040818002 0x21e000823c8107 0x9aa006c0010019))))) (q (q (q (q (w 0x412740898002 0x1e60008078811b 0x7da047c00101d1 0x409e40918002) (w 0x7e00f80228003 0x16a04ac10900ea 0xb540c087b706fa 0x23542e6830d060e)) (q (w 0x343d284e3072e 0x59c02f87db0e42 0x2540ff80750036 0xfcc06b84b880b7) (w 0x100c616828d060e 0x7fc3ed873b04da 0xfe41874099872e 0x1364021409b956a))) (q (q (w 0x24c02d89bb0132 0x26604a801b0212 0x13641d48c3d05a1 0x24c04c87a50b26) (w 0x7fc084801b001a 0xa7c47e4099812a 0x17242f48c2d0de6 0x4a438d839709c6)) (q (w 0x16c04c87210e22 0x25403a801b0b6e 0xcf4079809a80b7 0xe543fb830d04da) (w 0x1ebc03184d900c2 0x42404980310fc2 0x1caa018c1ff0036 0xc43908d23016e)))) (q (q (q (w 0x1d400d8049003e 0xc602d80650212 0x11419e80870025 0xac0c880ef0096) (w 0x12404480790082 0x4e12480870ae6 0x21c00180350e55 0x4e01880130492)) (q (w 0x41c43383df1131 0x172c0668c110a46 0xae27183970c2a 0x16543ed81ff0176) (w 0x4c018801b0f4a 0x5b40044041801a 0x12e2004c07b029a 0x1a5418383f30042))) (q (q (w 0x88c11c8395019a 0x2402e80b1044a 0x22bc671807b029a 0x70c6a081ff0b26) (w 0x136402180710e1e 0x164c57782d08043 0x3400180210272 0xcca010c9bb09b2)) (q (w 0x164c67184490056 0x8400681ff0006 0x8601880130082 0xf7c34b85ab096d) (w 0xb5c54285230186 0xc1c11884030c12 0x18ec0ff826d0c2a 0xc39583a90b26)))))) (q (q (q (q (q (w 0x8439280311376 0x1644ab40138026 0x68c2e485d70cea 0x8602485b70122) (w 0x28540088277013d 0x16cc2dc82cb0016 0x9742e4846f00de 0x1d431d896310fa)) (q (w 0x1e9405d83970042 0x1dc00682dd0c6e 0x1f6439080c50aca 0x86009801b0092) (w 0xcf4383810f106d 0xfc00a87f707ea 0x175c04f401580ea 0x1c8a015c07700de))) (q (q (w 0x7401587a7002a 0x16dc00f8007009e 0x1e00d80750212 0x1fa4085829f1349) (w 0xcc000815b0e7a 0x924044808f00da 0x560068655010e 0x258c1a1835301d9)) (q (w 0xc3200ec8970c2a 0x6e403d8225160e 0x744b382a103f6 0xe5c32a8597112e) (w 0x7413b8212803f 0x258c2e485851562 0x5c2bf800a8063 0x2ac01389330116)))) (q (q (q (w 0x6e431b84d916d2 0x18dc0184017893e 0xe5c00f85650b32 0x1c001801509b2) (w 0x2200fc0130042 0x2a406e88ed009a 0x1c3c5f7849f002e 0xe545b283f500c2)) (q (w 0x166416e863700a2 0x5400f81230aca 0x13640018013000e 0x3cc68840098042) (w 0x16e40fc800b061a 0x258c2e4806f0b0a 0x166416e86370752 0x2409c87a70aca))) (q (q (w 0x34009800709b2 0x76c02340098042 0xa840fd833d0442 0x1ec1cb801d112e) (w 0xc444b861d0f1a 0x15942cc83970b2e 0x8c3e784490666 0x12400180050012)) (q (w 0x340098021000e 0x172418d806e8013 0x2006c39712c6 0x1a4c109400180ae) (w 0x2d4200ac5851562 0x27c28680111736 0x542e485d7149a 0x5631b81bf00fa))))) (q (q (q (q (w 0x111c4b183a703a9 0x1f9403783f70b92 0xe40b985b300aa 0x5438889b51846) (w 0x18dc006871b0002 0x1cac38f863b05ba 0x1dc2cc800f000a 0x1c00487230aca)) (q (w 0x601080130092 0x1f843ed89bb04e5 0x21a003c01b0006 0x1e9404081db161e) (w 0x1f7a003c01b000e 0x6c000800704e2 0x234012865a8013 0x2f8c007c0870492))) (q (q (w 0x1f7c31d80090f4a 0x400187e1000e 0x115c00540078036 0x14c32680110cda) (w 0xb7431b87e50056 0x4243ef87cd0b6e 0x262b2801b0092 0x9dc3b3825f00d5)) (q (w 0x7e4109822f0446 0x1bc55885850b66 0x2e31b85990aca 0x59c00585c90315) (w 0x1e94007859700e6 0x2431d87db001a 0x2e00d80030fc2 0x2c37b8173012d)))) (q (q (q (w 0x3c0398597014a 0x46c4dd800d0f4a 0x1f64004863b0002 0x6c00187e1000e) (w 0x1c40f87cc800f 0x1e00d80030fc2 0x4c416284950105 0x2612480870032)) (q (w 0x1c004815f0001 0x258c2d282728017 0x3e1cb800d9376 0xf2008c0010016) (w 0x44dd801100d2 0x26ec016400b8016 0x8a466d80608023 0x46c001813700be))) (q (q (w 0x2c00780118022 0x42007c001000e 0x4003800b024a 0x342f6400b801e) (w 0xc22483970076 0x2e0058001000e 0xdc0c880290e85 0x21c3d6808d02c2)) (q (w 0x21c01a400d8492 0x2c004800d0492 0x1372007c001000e 0xdc0198061067a) (w 0x340078139011a 0x924043800b0002 0x1b92004c0070012 0x264c0fe81fb0a56))))))))) (q (q (w 0x1a344c680671752 0x22006c0fd0752 0x26ec006800117c6 0xba006c0010012) (w 0x3e2cb807300d2 0x63424f89330109 0x4ac3878a05015a 0x46c07e8cfd00a2)) (q (w 0x166416e863700e6 0x4e400787e90aca 0x2c0038003001a 0x1fa000c0010012) (w 0x1c0058001000a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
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
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h36 h42 h44 h46 h58 h59 h60 h64 h91 h100 h106 h114 h120 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2579618 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z946,(R u36 Z1774 36),(R u57 Z2924 57)⟩,⟨(R Z189 u100 100),(R u21 Z1141 21),(R u101 Z1999 101),(R Z3259 u128 128)⟩,⟨(R u27 Z520 27),Z1340,Z2375,Z3905⟩,⟨(R u15 Z731 15),Z1545,(R (R Z2619 u59 59) u179 179),Z4027⟩⟩,⟨⟨(R u1 Z43 1),(R (R Z1011 u28 28) u148 148),(R u36 Z1837 36),(R u121 Z2940 121)⟩,⟨Z373,Z1187,(R Z2059 u100 100),Z3491⟩,⟨Z570,Z1447,(R u15 Z2395 15),Z3931⟩,⟨Z788,(R u27 Z1566 27),Z2700,Z4066⟩⟩,⟨⟨(R u1 Z102 1),(R u21 Z1052 21),(R u101 Z1898 101),(R u57 Z3117 57)⟩,⟨Z462,(R u120 Z1223 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3601⟩,⟨Z602,Z1503,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3956⟩,⟨Z820,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u120 Z2795 120),Z4093⟩⟩,⟨⟨(R u36 Z150 36),(R u21 Z1083 21),(R u101 Z1941 101),Z3192⟩,⟨Z488,Z1305,Z2276,Z3817⟩,⟨(R (R Z666 u69 69) u79 79),Z1524,Z2488,Z4000⟩,⟨(R Z906 u50 50),(R u37 (R u1 Z1672 1) 37),Z2850,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z959,Z1809,(R u57 Z2928 57)⟩,⟨Z287,(R Z1154 u151 151),(R u36 Z2016 36),Z3263⟩,⟨(R u27 Z528 27),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z2380 u106 106),Z3912⟩,⟨(R u15 Z742 15),Z1551,Z2644,Z4033⟩⟩,⟨⟨(R u65 Z63 65),Z1016,(R (R (R u36 Z1844 36) u44 44) u164 164),(R u121 Z2944 121)⟩,⟨Z401,Z1196,(R u57 (R u42 Z2074 42) 57),Z3501⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u21 Z1461 21),(R u15 Z2401 15),Z3938⟩,⟨Z792,(R u27 (R u15 Z1572 15) 27),(R u37 (R u21 Z2720 21) 37),Z4073⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1061 85),(R u37 Z1906 37),(R u121 Z3132 121)⟩,⟨(R u42 Z469 42),(R u120 Z1228 120),Z2203,Z3645⟩,⟨Z609,Z1510,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3982⟩,⟨Z830,Z1635,Z2806,Z4101⟩⟩,⟨⟨(R u36 Z156 36),(R u85 Z1106 85),(R u37 Z1961 37),(R Z3207 u128 128)⟩,⟨Z499,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u101 Z2307 101),Z3825⟩,⟨Z683,Z1530,(R u114 Z2589 114),Z4007⟩,⟨(R u114 Z922 114),(R u101 (R u65 Z1698 65) 101),(R u120 Z2889 120),Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z981,(R Z1814 u100 100),(R u121 Z2932 121)⟩,⟨(R Z296 u69 69),(R u85 Z1166 85),Z2026,Z3321⟩,⟨(R u27 Z532 27),Z1431,Z2385,Z3918⟩,⟨(R u15 Z780 15),Z1557,(R u60 (R u36 Z2655 36) 60),Z4040⟩⟩,⟨⟨(R u65 Z68 65),Z1031,(R u37 (R Z1888 u5 5) 37),(R u121 (R u114 Z2981 114) 121)⟩,⟨Z406,Z1213,(R u121 Z2109 121),Z3521⟩,⟨Z593,(R u85 Z1482 85),Z2413,Z3943⟩,⟨Z796,(R (R Z1600 u79 79) u91 91),(R u101 (R u85 Z2746 85) 101),Z4083⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1068 85),(R u101 Z1932 101),(R u121 Z3144 121)⟩,⟨(R u42 Z474 42),(R u57 Z1242 57),Z2219,Z3665⟩,⟨Z615,Z1514,Z2474,Z3988⟩,⟨(R u21 (R u1 Z849 1) 21),Z1653,(R Z2830 u56 56),Z4127⟩⟩,⟨⟨(R u36 Z160 36),(R u85 Z1111 85),(R Z1983 u167 167),Z3211⟩,⟨(R Z510 u106 106),Z1326,(R u101 Z2317 101),Z3871⟩,⟨Z713,Z1537,(R u114 Z2593 114),Z4015⟩,⟨Z926,(R u42 (R u36 Z1723 36) 42),(R u120 Z2904 120),Z4161⟩⟩⟩,⟨⟨⟨Z35,Z990,(R u36 Z1822 36),(R u121 Z2936 121)⟩,⟨(R (R Z347 u69 69) u79 79),(R u85 Z1170 85),(R u120 Z2051 120),Z3328⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z1442 u91 91) u124 124),(R u15 Z2389 15),Z3923⟩,⟨(R u15 Z784 15),(R u15 Z1561 15),(R u120 (R u114 Z2674 114) 120),Z4045⟩⟩,⟨⟨Z88,Z1039,(R u101 Z1892 101),Z3105⟩,⟨(R u65 Z434 65),(R u120 Z1218 120),(R (R (R (R u42 Z2142 42) u46 46) u58 58) u170 170),Z3545⟩,⟨Z597,(R u85 Z1493 85),Z2425,Z3951⟩,⟨Z816,Z1614,(R u120 (R u114 Z2791 114) 120),Z4089⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1077 21),(R u101 Z1937 101),(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨(R u42 Z478 42),(R u121 Z1268 121),Z2256,Z3773⟩,⟨Z650,Z1518,(R Z2484 u128 128),Z3992⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1657 u128 128),(R u120 Z2840 120),Z4134⟩⟩,⟨⟨Z178,(R u21 Z1130 21),(R u101 Z1995 101),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z516,Z1336,Z2365,Z3899⟩,⟨Z723,Z1541,Z2613,Z4020⟩,⟨Z936,Z1765,(R (R u120 Z2909 120) u128 128),Z936⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u27 Z953 27),(R u36 Z1775 36),(R u57 Z2925 57)⟩,⟨(R Z190 u100 100),(R u21 Z1142 21),(R u101 Z2000 101),(R Z3260 u128 128)⟩,⟨Z521,(R u27 Z1353 27),(R Z2376 u106 106),Z3908⟩,⟨(R u15 Z734 15),Z1546,Z2641,Z4028⟩⟩,⟨⟨(R u1 Z44 1),(R (R Z1013 u28 28) u148 148),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u121 Z2941 121)⟩,⟨(R Z375 u136 136),Z1190,Z2064,Z3495⟩,⟨Z576,(R u21 Z1449 21),(R u15 Z2398 15),Z3933⟩,⟨Z789,(R u15 Z1569 15),(R u37 (R u21 Z2710 21) 37),Z4069⟩⟩,⟨⟨(R u1 Z103 1),(R u21 Z1057 21),(R u101 Z1901 101),(R u57 Z3118 57)⟩,⟨(R u42 Z463 42),(R u120 Z1224 120),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3602⟩,⟨Z604,Z1504,(R (R (R Z2457 u44 44) u46 46) u176 176),Z3959⟩,⟨Z821,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u114 Z2796 114),Z4094⟩⟩,⟨⟨(R u36 Z151 36),(R u21 Z1085 21),Z1958,Z3204⟩,⟨Z491,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u37 Z2287 37),Z3820⟩,⟨(R (R Z668 u69 69) u79 79),Z1525,(R Z2511 u50 50),Z4003⟩,⟨(R Z908 u50 50),(R u37 (R u1 Z1677 1) 37),Z2851,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z968,Z1810,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z288,(R u85 Z1156 85),(R u36 Z2018 36),Z3317⟩,⟨(R u27 (R u15 Z529 15) 27),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z2381 u106 106),Z3913⟩,⟨(R u15 Z743 15),Z1553,Z2645,Z4035⟩⟩,⟨⟨(R u65 Z64 65),Z1020,(R u37 Z1873 37),(R u121 Z2945 121)⟩,⟨Z403,Z1199,(R u57 Z2076 57),Z3505⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R Z1470 u157 157),(R u15 Z2402 15),Z3939⟩,⟨Z793,(R u15 Z1573 15),(R u101 (R u85 Z2736 85) 101),Z4074⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1062 85),(R u37 Z1908 37),(R u121 Z3137 121)⟩,⟨Z471,Z1229,Z2205,Z3651⟩,⟨Z612,Z1511,Z2463,Z3983⟩,⟨(R u21 (R u1 Z836 1) 21),Z1640,Z2823,Z4102⟩⟩,⟨⟨(R u36 Z157 36),(R u85 Z1107 85),(R u37 Z1969 37),(R Z3208 u128 128)⟩,⟨Z502,Z1316,(R u101 Z2310 101),Z3854⟩,⟨Z699,Z1532,(R u114 Z2590 114),Z4008⟩,⟨Z923,(R u101 (R u65 Z1703 65) 101),(R u120 Z2891 120),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z983 u91 91),(R Z1815 u100 100),(R u121 Z2933 121)⟩,⟨(R Z298 u69 69),(R u85 Z1167 85),(R u36 Z2029 36),Z3322⟩,⟨Z542,Z1432,(R u15 Z2386 15),Z3920⟩,⟨(R u15 Z781 15),(R u27 Z1558 27),(R u60 Z2656 60),Z4041⟩⟩,⟨⟨(R u65 Z69 65),Z1036,(R u101 Z1889 101),(R u121 Z3036 121)⟩,⟨(R u1 Z408 1),(R u120 Z1215 120),(R (R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58) u170 170),Z3522⟩,⟨Z594,(R u85 Z1484 85),Z2414,Z3944⟩,⟨Z797,(R (R Z1605 u79 79) u91 91),Z2753,Z4084⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1073 85),(R u101 Z1933 101),(R u121 Z3150 121)⟩,⟨(R u42 Z475 42),(R u57 Z1245 57),Z2220,Z3668⟩,⟨Z616,Z1515,Z2476,Z3989⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1654 u128 128),(R u120 Z2837 120),Z4128⟩⟩,⟨⟨(R u36 Z161 36),(R u85 Z1112 85),(R u101 Z1985 101),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z512,Z1330,Z2325,Z3895⟩,⟨Z718,Z1538,Z2594,Z4016⟩,⟨(R u114 Z927 114),(R u42 (R u36 Z1727 36) 42),(R (R u120 Z2906 120) u128 128),Z4167⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z995,(R u36 Z1825 36),(R u121 Z2937 121)⟩,⟨(R (R Z350 u69 69) u79 79),(R u85 Z1171 85),Z2052,Z3412⟩,⟨Z565,(R (R Z1443 u91 91) u124 124),Z2390,Z3925⟩,⟨(R u15 Z785 15),Z1562,(R u114 Z2677 114),Z4048⟩⟩,⟨⟨(R u1 Z90 1),Z1040,(R u101 Z1894 101),(R u57 Z3106 57)⟩,⟨(R u65 Z443 65),Z1219,(R (R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58) u170 170),Z3546⟩,⟨Z598,Z1496,(R Z2432 u79 79),Z3952⟩,⟨Z817,Z1620,(R u120 (R u114 Z2792 114) 120),Z4090⟩⟩,⟨⟨Z139,(R u21 Z1078 21),(R u101 Z1938 101),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u42 Z479 42),(R u121 Z1271 121),(R (R (R Z2270 u100 100) u106 106) u124 124),Z3774⟩,⟨Z651,Z1519,(R Z2485 u128 128),Z3997⟩,⟨Z883,(R Z1658 u128 128),(R u120 Z2841 120),Z4135⟩⟩,⟨⟨Z179,(R u21 Z1131 21),(R u101 Z1996 101),(R (R Z3237 u59 59) u191 191)⟩,⟨(R u15 Z517 15),Z1337,Z2369,Z3900⟩,⟨(R u15 Z725 15),Z1542,(R (R Z2615 u59 59) u179 179),Z4021⟩,⟨(R u27 Z941 27),(R u36 Z1770 36),(R (R u120 Z2910 120) u128 128),(R u27 Z941 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u27 Z954 27),Z1791,(R u57 Z2926 57)⟩,⟨(R Z191 u100 100),(R u21 Z1143 21),Z2009,(R Z3261 u128 128)⟩,⟨(R u27 Z522 27),(R u27 Z1358 27),(R Z2377 u106 106),Z3909⟩,⟨(R u15 Z736 15),Z1548,Z2642,Z4029⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1014 u28 28) u148 148),(R (R (R u36 Z1842 36) u44 44) u164 164),(R u121 Z2942 121)⟩,⟨(R Z377 u136 136),Z1193,(R u57 (R u42 Z2067 42) 57),Z3496⟩,⟨(R (R Z587 u44 44) u140 140),(R u21 Z1452 21),Z2399,Z3934⟩,⟨Z790,(R u27 (R u15 Z1570 15) 27),(R u37 (R u21 Z2716 21) 37),Z4070⟩⟩,⟨⟨(R u1 Z104 1),(R u21 (R Z1059 u5 5) 21),(R u101 (R Z1904 u69 69) 101),(R u57 Z3124 57)⟩,⟨Z465,(R u120 Z1226 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3603⟩,⟨Z606,Z1506,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3960⟩,⟨Z822,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u114 Z2797 114),Z4099⟩⟩,⟨⟨Z153,(R u85 Z1103 85),(R u37 Z1959 37),(R Z3205 u128 128)⟩,⟨Z496,(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2299 u46 46) u173 173),Z3821⟩,⟨(R (R Z670 u69 69) u79 79),Z1527,(R u121 (R u114 Z2516 114) 121),Z4004⟩,⟨Z920,(R u37 (R u1 Z1678 1) 37),Z2858,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z969,Z1811,(R u121 Z2930 121)⟩,⟨Z289,(R u85 Z1157 85),Z2020,Z3318⟩,⟨(R u15 Z530 15),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2382,Z3916⟩,⟨Z777,(R u27 Z1554 27),Z2646,Z4036⟩⟩,⟨⟨(R u65 Z65 65),Z1022,(R u37 Z1875 37),(R u121 (R u114 Z2977 114) 121)⟩,⟨Z404,(R Z1205 u56 56),(R u121 Z2102 121),Z3517⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),(R u85 Z1475 85),Z2409,Z3941⟩,⟨Z794,Z1583,(R u101 (R u85 Z2742 85) 101),Z4077⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1064 85),(R u37 Z1911 37),(R u121 Z3138 121)⟩,⟨(R u42 Z472 42),Z1235,Z2217,Z3661⟩,⟨Z613,Z1512,Z2465,Z3984⟩,⟨(R u21 (R u1 Z842 1) 21),Z1646,Z2824,Z4124⟩⟩,⟨⟨Z158,(R u85 Z1108 85),(R u37 Z1970 37),Z3209⟩,⟨(R Z507 u106 106),Z1322,(R u101 Z2311 101),Z3866⟩,⟨Z700,Z1533,(R u114 Z2591 114),Z4013⟩,⟨(R u114 Z924 114),(R u101 (R u65 Z1704 65) 101),(R u120 Z2892 120),Z4159⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z988 u91 91),(R u36 Z1819 36),(R u121 Z2934 121)⟩,⟨(R u15 Z320 15),(R u85 Z1168 85),(R u120 Z2045 120),Z3325⟩,⟨Z547,Z1434,Z2387,Z3921⟩,⟨(R u15 Z782 15),(R u27 (R u15 Z1559 15) 27),(R u36 Z2657 36),Z4043⟩⟩,⟨⟨(R u65 Z70 65),Z1037,(R u101 Z1890 101),(R u121 Z3037 121)⟩,⟨(R u1 Z414 1),Z1216,(R (R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58) u170 170),Z3524⟩,⟨Z595,(R u85 Z1487 85),Z2416,Z3946⟩,⟨Z814,Z1606,(R (R Z2776 u50 50) u56 56),Z4085⟩⟩,⟨⟨(R u65 Z128 65),(R u85 (R Z1075 u69 69) 85),(R u101 Z1934 101),Z3158⟩,⟨Z476,(R u57 (R u27 Z1248 27) 57),Z2221,Z3670⟩,⟨Z617,Z1516,(R Z2482 u128 128),Z3990⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1655 u128 128),(R u120 Z2838 120),Z4131⟩⟩,⟨⟨Z172,Z1128,(R u101 Z1986 101),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z513 15),Z1334,Z2358,Z3896⟩,⟨Z721,Z1539,Z2606,Z4017⟩,⟨(R u114 Z929 114),(R u114 Z1757 114),(R (R u120 Z2907 120) u128 128),(R u114 Z929 114)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1002,(R u36 Z1830 36),(R u121 Z2938 121)⟩,⟨(R (R Z352 u69 69) u79 79),Z1180,(R u120 Z2053 120),Z3488⟩,⟨Z566,(R (R Z1444 u91 91) u124 124),(R u15 Z2391 15),Z3927⟩,⟨(R u15 Z786 15),(R u15 Z1563 15),(R u120 Z2680 120),Z4049⟩⟩,⟨⟨(R u1 Z91 1),Z1041,(R u101 Z1895 101),(R u57 Z3111 57)⟩,⟨Z455,(R u120 Z1221 120),Z2170,Z3547⟩,⟨Z600,Z1500,Z2435,Z3954⟩,⟨Z818,(R (R Z1627 u28 28) u160 160),(R u120 Z2793 120),Z4091⟩⟩,⟨⟨Z141,(R u21 Z1080 21),(R u101 Z1939 101),(R (R (R Z3183 u46 46) u58 58) u190 190)⟩,⟨Z480,(R u121 Z1280 121),(R (R (R Z2273 u100 100) u106 106) u124 124),Z3810⟩,⟨Z654,Z1520,(R Z2486 u128 128),Z3998⟩,⟨Z894,Z1659,(R u120 Z2842 120),Z4136⟩⟩,⟨⟨Z181,(R u21 Z1133 21),(R u101 Z1997 101),Z3257⟩,⟨(R u27 (R u15 Z518 15) 27),Z1338,Z2370,Z3901⟩,⟨(R u15 Z727 15),Z1543,(R (R Z2616 u59 59) u179 179),Z4024⟩,⟨(R u27 Z944 27),(R u36 Z1771 36),(R (R u120 Z2911 120) u128 128),(R u27 Z944 27)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u27 Z956 27),Z1808,(R u57 Z2927 57)⟩,⟨Z284,(R u21 Z1144 21),Z2011,(R Z3262 u128 128)⟩,⟨(R u27 (R u15 Z524 15) 27),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R Z2378 u106 106),Z3911⟩,⟨(R u15 Z737 15),Z1550,Z2643,Z4032⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1015 u28 28) u148 148),(R (R (R u36 Z1843 36) u44 44) u164 164),(R u121 Z2943 121)⟩,⟨Z400,Z1194,(R u57 (R u42 Z2070 42) 57),Z3500⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u21 Z1456 21),(R u15 Z2400 15),Z3935⟩,⟨Z791,(R u27 Z1571 27),(R u37 (R u21 Z2719 21) 37),Z4072⟩⟩,⟨⟨(R u65 Z115 65),(R u85 Z1060 85),Z1905,Z3129⟩,⟨(R u42 Z466 42),(R u120 Z1227 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3613⟩,⟨Z607,Z1507,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3981⟩,⟨Z823,Z1633,(R u114 Z2798 114),Z4100⟩⟩,⟨⟨Z155,(R u85 Z1104 85),(R u37 Z1960 37),(R Z3206 u128 128)⟩,⟨Z497,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3823⟩,⟨Z671,Z1529,(R u114 Z2588 114),Z4006⟩,⟨Z921,(R u101 (R u65 Z1692 65) 101),(R u120 Z2888 120),Z4152⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z972,(R Z1813 u100 100),(R u121 Z2931 121)⟩,⟨Z293,(R u85 Z1159 85),(R u36 Z2022 36),Z3319⟩,⟨(R u27 (R u15 Z531 15) 27),(R (R (R u27 Z1367 27) u59 59) u155 155),Z2383,Z3917⟩,⟨(R u15 Z778 15),(R u15 Z1556 15),Z2647,Z4037⟩⟩,⟨⟨(R u65 Z66 65),Z1028,(R u37 Z1879 37),(R u121 Z2979 121)⟩,⟨Z405,(R Z1206 u56 56),(R u121 Z2106 121),Z3519⟩,⟨Z592,(R u85 Z1481 85),Z2411,Z3942⟩,⟨Z795,Z1588,(R u101 (R u85 Z2745 85) 101),Z4078⟩⟩,⟨⟨(R u65 Z125 65),(R u85 Z1066 85),(R u37 Z1915 37),(R u121 Z3143 121)⟩,⟨Z473,(R u57 (R u27 Z1239 27) 57),Z2218,Z3663⟩,⟨Z614,Z1513,Z2472,Z3987⟩,⟨(R u21 (R u1 Z847 1) 21),Z1649,(R Z2829 u56 56),Z4126⟩⟩,⟨⟨(R u36 Z159 36),(R u85 Z1109 85),(R u37 Z1972 37),(R Z3210 u128 128)⟩,⟨(R Z509 u106 106),Z1325,(R u101 Z2313 101),Z3868⟩,⟨Z702,Z1536,(R u114 Z2592 114),Z4014⟩,⟨(R u114 Z925 114),Z1712,(R u120 Z2897 120),Z4160⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z989,(R u36 Z1821 36),(R u121 Z2935 121)⟩,⟨Z333,(R u85 Z1169 85),Z2046,Z3327⟩,⟨(R (R Z559 u79 79) u91 91),Z1437,Z2388,Z3922⟩,⟨(R u15 Z783 15),(R u27 Z1560 27),(R u60 (R u36 Z2667 36) 60),Z4044⟩⟩,⟨⟨(R u65 Z71 65),Z1038,(R u101 Z1891 101),(R u121 Z3039 121)⟩,⟨(R u1 Z420 1),(R u120 Z1217 120),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),Z3525⟩,⟨Z596,(R u85 Z1488 85),Z2420,Z3948⟩,⟨Z815,Z1608,(R u120 (R u114 Z2790 114) 120),Z4086⟩⟩,⟨⟨(R u65 Z129 65),Z1076,(R u101 Z1936 101),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190)⟩,⟨(R u42 Z477 42),(R u57 (R u27 Z1251 27) 57),Z2222,Z3756⟩,⟨(R u15 Z621 15),Z1517,Z2483,Z3991⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1656 u128 128),(R u120 Z2839 120),Z4132⟩⟩,⟨⟨Z175,Z1129,(R u101 Z1987 101),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u27 Z515 27),Z1335,Z2359,Z3898⟩,⟨Z722,Z1540,Z2607,Z4019⟩,⟨Z930,(R (R Z1760 u100 100) u106 106),(R u120 Z2908 120),Z930⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1010 u28 28) u148 148),(R u36 Z1831 36),(R u121 Z2939 121)⟩,⟨Z353,Z1182,(R u120 Z2057 120),Z3489⟩,⟨Z567,(R (R Z1445 u91 91) u124 124),(R u15 Z2392 15),Z3930⟩,⟨(R u15 Z787 15),(R u27 (R u15 Z1565 15) 27),(R u120 (R u114 Z2686 114) 120),Z4065⟩⟩,⟨⟨(R u1 Z92 1),(R u21 Z1048 21),(R u101 Z1896 101),(R u57 Z3112 57)⟩,⟨Z459,Z1222,Z2188,Z3598⟩,⟨Z601,Z1501,Z2444,Z3955⟩,⟨Z819,(R (R (R Z1628 u28 28) u64 64) u160 160),(R u120 Z2794 120),Z4092⟩⟩,⟨⟨Z149,(R u21 Z1081 21),(R u101 Z1940 101),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z486,Z1288,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3816⟩,⟨(R (R Z665 u69 69) u79 79),Z1521,(R Z2487 u128 128),Z3999⟩,⟨Z897,(R u37 (R u1 Z1666 1) 37),Z2849,Z4139⟩⟩,⟨⟨Z184,(R u21 Z1140 21),(R u101 Z1998 101),(R Z3258 u128 128)⟩,⟨(R u15 Z519 15),Z1339,Z2371,Z3903⟩,⟨(R u15 Z730 15),Z1544,(R (R Z2618 u59 59) u179 179),Z4025⟩,⟨(R u27 Z945 27),(R u36 Z1773 36),(R u57 Z2923 57),(R u27 Z945 27)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
