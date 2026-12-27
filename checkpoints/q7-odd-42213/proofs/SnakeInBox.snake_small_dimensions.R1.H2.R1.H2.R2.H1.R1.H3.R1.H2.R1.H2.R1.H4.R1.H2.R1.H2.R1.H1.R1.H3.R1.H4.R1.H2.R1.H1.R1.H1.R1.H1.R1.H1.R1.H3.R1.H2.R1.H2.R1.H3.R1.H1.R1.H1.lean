import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2675448 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11274838056) (lf 57349) (lf 57349)) (lf 417827) (lf 963883583311200390) (lf 17181909208)) (node (node (lf 756688309476966532) (lf 15301697636) (lf 756688309476966532) (lf 756688309476966532)) (lf 1417379) (lf 1728595) (lf 3162411)) (node (lf 30238247673875) (lf 3691405331) (lf 123710025195735) (lf 3309923)) (node (lf 981886983952621714) (lf 4094074909) (lf 843817) (lf 13087473688))) (node (node (node (lf 2483101701) (lf 126455917625396) (lf 2483101701) (lf 2483101701)) (lf 125906229469349) (lf 1695939) (lf 3195139)) (node (lf 1187857) (lf 11879686309) (lf 1540282755446358086) (lf 3424567)) (node (lf 87421443301523) (lf 134702322458773) (lf 123710025212121) (lf 3506547)) (node (lf 1302559) (lf 4362592303) (lf 15906676941) (lf 117658213859356))) (node (node (node (lf 1543577607) (lf 14362001472) (lf 1543577607) (lf 1543577607)) (lf 88859811084653856798556166) (lf 13758931085) (lf 3227925)) (node (lf 10134659219) (lf 4228243495) (lf 136904298930329) (lf 3424585)) (node (lf 7895918115861830975622) (lf 105015642742935) (lf 7315693667) (lf 3539325)) (node (lf 1318945) (lf 1441187619047702560) (lf 17248919761) (lf 125354929586206))) (node (node (node (lf 1122313) (lf 1597547) (lf 1122313) (lf 1122313)) (lf 2751766537) (lf 8781650092566125265038) (lf 3522845)) (node (lf 3556974613) (lf 35737416605713) (lf 123160135155868) (lf 3490135)) (node (lf 972865490711134356) (lf 16845889723) (lf 6912794663) (lf 13087408144)) (node (lf 53330676293649) (lf 565253) (lf 2056403) (lf 14362001443)))) (node (node (node (node (lf 1106053) (lf 125355600674856) (lf 1106053) (lf 1106053)) (lf 1466531) (lf 4765294601) (lf 25502253116)) (node (node (lf 112710479126669) (lf 15772467302) (lf 112710479126669) (lf 112710479126669)) (lf 1532079) (lf 6107619411) (lf 3326251)) (node (lf 47830836387863) (lf 12148170899) (lf 123710025097375) (lf 3178861)) (node (lf 33537319477269) (lf 103916332548268) (lf 991273) (lf 126454038577176))) (node (node (node (lf 4630814725) (lf 12214337590) (lf 4630814725) (lf 4630814725)) (lf 125906229436549) (lf 1925339) (lf 3260675)) (node (lf 114908697059469) (lf 12684992677) (lf 119311441748167) (lf 3359035)) (node (lf 100615985504407) (lf 1098977826827436180) (lf 141302345441489) (lf 3408249)) (node (lf 86441664369572614550798358) (lf 4228309039) (lf 1957999) (lf 10469859356))) (node (node (node (lf 4765048839) (lf 876608) (lf 4765048839) (lf 4765048839)) (lf 100616656707719) (lf 5436465223) (lf 3293463)) (node (lf 12013756563) (lf 12819243183) (lf 6376087635) (lf 3244363)) (node (lf 18143619751945) (lf 104465886920854) (lf 7315693605) (lf 3441023)) (node (lf 18144022437905) (lf 1597507) (lf 130857723101360) (lf 136350046027806))) (node (node (node (lf 1677795333) (lf 123159664394326) (lf 1677795333) (lf 1677795333)) (lf 92919941079177) (lf 6510223437) (lf 3293473)) (node (lf 83417800140907063963435012) (lf 11879702697) (lf 6510338139) (lf 3490139)) (node (lf 1269787) (lf 1548349) (lf 127008828350631) (lf 126453501706256)) (node (lf 88521357631633) (lf 125357547602052) (lf 1728691) (lf 15301640227)))) (node (node (node (node (lf 1204359) (lf 136350717116456) (lf 1204359) (lf 1204359)) (lf 55528894341157) (lf 1477224662940811272) (lf 25636487262)) (node (lf 113809185431687) (lf 1053944579064430754) (lf 14698569875) (lf 3227955)) (node (lf 47832446984211) (lf 6863008549520194945170) (lf 1008928926708908190) (lf 3342701)) (node (lf 121506572230805) (lf 1564735) (lf 1941739) (lf 86871887822876))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 8412526040113556504708) (lf 7315529805) (lf 3350935)) (node (lf 7674638247921714299016) (lf 15906349229) (lf 999917878962176198) (lf 3375425)) (node (lf 118209782161559) (lf 34638307680295) (lf 9445746397715736690848) (lf 3539321)) (node (lf 122606218076311) (lf 105015642808479) (lf 13503516619794991923246) (lf 92369580261406))) (node (node (node (lf 13355786375) (lf 14362894422) (lf 13355786375) (lf 13355786375)) (lf 127005338427527) (lf 7449731143) (lf 3424537)) (node (lf 29138736029715) (lf 12819226767) (lf 16846151899) (lf 3375445)) (node (lf 1261025489527668744) (lf 4094124083) (lf 1099008066820260036) (lf 85771570872336)) (node (lf 53330676293663) (lf 811075) (lf 811059) (lf 12080930868))) (node (node (node (lf 84122371432583) (lf 15772336214) (lf 84122371432583) (lf 84122371432583)) (lf 96768366002340) (lf 12396644407632502292496) (lf 3309861)) (node (lf 86321931657349) (lf 11879686289) (lf 6510338127) (lf 3375457)) (node (lf 10404369013426366930962) (lf 4094124085) (lf 127008761233574) (lf 86871619387416)) (node (lf 123705863954577) (lf 6912925767) (lf 16443547829) (lf 1925155)))) (node (node (node (node (lf 1597587) (lf 13087703092) (lf 1597587) (lf 1597587)) (lf 99517413531813) (lf 1695949) (lf 17249018081)) (node (lf 113810124955783) (lf 7315267629) (lf 186922480205844) (lf 3506485)) (node (lf 47832446984199) (lf 1387141674136125460) (lf 1585320401457250336) (lf 3342703)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 1941613) (lf 98966515908636))) (node (node (node (lf 11074183301) (lf 15772074038) (lf 11074183301) (lf 11074183301)) (lf 56628540153895) (lf 14027432133) (lf 3547567)) (node (lf 1543675923) (lf 3288719399) (lf 999917328870719638) (lf 3522881)) (node (lf 100615985488007) (lf 1396146124410372118) (lf 106993846205060452603936802) (lf 3391869)) (node (lf 8191210140627843104918) (lf 105015575691422) (lf 17248936173) (lf 10603749406))) (node (node (node (lf 11208417415) (lf 15302418532) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 14966972615) (lf 3195163)) (node (lf 29139004497941) (lf 1450033) (lf 9224371956933029675162) (lf 3539285)) (node (lf 119307817394325) (lf 12685107355) (lf 1099008066820014244) (lf 92368640737296)) (node (lf 53330676293661) (lf 1859779) (lf 2007267) (lf 1335360))) (node (node (node (lf 92918464454789) (lf 15033262176) (lf 92918464454789) (lf 92918464454789)) (lf 96768365985928) (lf 15101206733) (lf 3326247)) (node (lf 702645114753925252) (lf 3691421747) (lf 6376054863) (lf 3514795)) (node (lf 102814874558611) (lf 35738221912093) (lf 843877) (lf 98966247473176)) (node (lf 123705863905425) (lf 118211393151111) (lf 140754200461528) (lf 16644333688))))) (node (node (node (node (node (lf 155655) (lf 13087604776) (lf 155655) (lf 155655)) (lf 811043) (lf 1035941177349128326) (lf 16846119099)) (node (node (lf 24740957921293) (lf 15772450916) (lf 24740957921293) (lf 24740957921293)) (lf 1532077) (lf 712787) (lf 3195179)) (node (lf 47830433718291) (lf 92484965266054652776169490) (lf 123710025195679) (lf 3342691)) (node (lf 1286173) (lf 95507501207548606221221916) (lf 991333) (lf 117657945423896))) (node (node (node (lf 4630585349) (lf 12080472116) (lf 4630585349) (lf 4630585349)) (lf 125905424130181) (lf 1794255) (lf 3219847)) (node (lf 44533509398541) (lf 12685025453) (lf 1540282755446358038) (lf 3473719)) (node (lf 100615582834835) (lf 846776247694688404) (lf 123710025179297) (lf 3539315)) (node (lf 34636831121435) (lf 4362592287) (lf 15906676909) (lf 123155772080156))) (node (node (node (lf 2617319431) (lf 15033172032) (lf 2617319431) (lf 2617319431)) (lf 100617059377319) (lf 15906480269) (lf 3326229)) (node (lf 10403094675) (lf 7449468967) (lf 136354476007638) (lf 3490121)) (node (lf 7896026202252887867526) (lf 104465887019174) (lf 6778806309) (lf 3359103)) (node (lf 18144022470681) (lf 11806208975238779502624) (lf 17248919729) (lf 126454441230366))) (node (node (node (lf 22541666164743) (lf 1925315) (lf 22541666164743) (lf 22541666164743)) (lf 3288670217) (lf 1712209) (lf 3522847)) (node (lf 1946329093) (lf 35737416572945) (lf 121510666272924) (lf 3539287)) (node (lf 972861642219094152) (lf 12550824091) (lf 61029808365639) (lf 117657408552976)) (node (lf 87046200935750735069642768) (lf 6778560517) (lf 2056371) (lf 14362632278)))) (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 1859747) (lf 663623) (lf 3113020)) (node (node (lf 112710479093893) (lf 136354877866086) (lf 112710479093893) (lf 112710479093893)) (lf 1925295) (lf 5839151123) (lf 3178801)) (node (lf 30238247673863) (lf 12550856883) (lf 122610245099679) (lf 3195245)) (node (lf 10478020867438799912972) (lf 103916332548252) (lf 893035) (lf 10201423896))) (node (node (node (lf 9463472261) (lf 12214362166) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 1053962173398220994) (lf 3293443)) (node (lf 114908697059465) (lf 11611185293) (lf 122610110881991) (lf 3440955)) (node (lf 118208171548823) (lf 9002857884217955877012) (lf 8302034753247350751392) (lf 3424633)) (node (lf 86441664369572614550798350) (lf 4228309023) (lf 7449927759) (lf 136349911810076))) (node (node (node (lf 9597689991) (lf 1925184) (lf 9597689991) (lf 9597689991)) (lf 127005875314855) (lf 6376005711) (lf 3326231)) (node (lf 14161240211) (lf 12819226791) (lf 6376087579) (lf 3293515)) (node (lf 1261025489527685140) (lf 855784546461073558) (lf 6778560549) (lf 3506559)) (node (lf 35736342749209) (lf 565315) (lf 140753461969072) (lf 11274616867))) (node (node (node (lf 22541666230281) (lf 125358687682646) (lf 22541666230281) (lf 22541666230281)) (lf 97318121824393) (lf 5436448785) (lf 3178789)) (node (lf 86321931657363) (lf 11879702673) (lf 53332690034719) (lf 3211615)) (node (lf 10404224882845128286226) (lf 35738222026805) (lf 131407143297191) (lf 15771762704)) (node (lf 123705863954589) (lf 1630279) (lf 1126034062429536434) (lf 15302156388)))) (node (node (node (node (lf 1335431) (lf 100067638165556) (lf 1335431) (lf 1335431)) (lf 55528894275589) (lf 647245) (lf 25636487230)) (node (lf 96217938927759) (lf 1417261) (lf 981902380672499858) (lf 3375413)) (node (lf 30238650327047) (lf 1482805) (lf 1843297) (lf 3211631)) (node (lf 88521223348365) (lf 35738356244535) (lf 1958123) (lf 10469269532))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 1368103) (lf 5436448781) (lf 3416479)) (node (lf 7674638256168252850316) (lf 15906218125) (lf 999917878962176150) (lf 3408193)) (node (lf 100615985488019) (lf 34638307680279) (lf 9445746396616225063072) (lf 3187075)) (node (lf 122606218076303) (lf 105015844192430) (lf 16040911055) (lf 98966650126366))) (node (node (node (lf 10134610055) (lf 15033172035) (lf 10134610055) (lf 10134610055)) (lf 127005875298439) (lf 7449862223) (lf 3490073)) (node (lf 1677893651) (lf 16040583343) (lf 14967070875) (lf 3391829)) (node (lf 119307280507029) (lf 4228341811) (lf 1099008066820260004) (lf 86871082516496)) (node (lf 35736342732825) (lf 1614019) (lf 679987) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 136353804124246) (lf 92918464454791) (lf 92918464454791)) (lf 792726454291169416) (lf 15101206735) (lf 3162407)) (node (lf 99516339658901) (lf 11879653521) (lf 6510338079) (lf 3408225)) (node (lf 87421711769747) (lf 35738221977645) (lf 130857387475110) (lf 10200834072)) (node (lf 88521223381137) (lf 5839052807) (lf 2039929) (lf 1335403)))) (node (node (node (node (lf 873787397950718084) (lf 117659824472116) (lf 873787397950718084) (lf 873787397950718084)) (lf 95119098552453) (lf 1679555) (lf 17249009888)) (node (lf 113811198828687) (lf 4094009381) (lf 22817570836) (lf 3522869)) (node (lf 84022336846697872777953286) (lf 1387137825643986964) (lf 193520556818464) (lf 3482023)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 7315693645) (lf 100066027552796))) (node (node (node (lf 13221666949) (lf 136351656640566) (lf 13221666949) (lf 13221666949)) (lf 30239724199943) (lf 14832771277) (lf 3383707)) (node (lf 1812111379) (lf 4228259887) (lf 136904298930391) (lf 3547567)) (node (lf 118208171532423) (lf 1396149973036613654) (lf 15504023779) (lf 3416479)) (node (lf 8191210140627843104910) (lf 35738356260897) (lf 16040960177) (lf 13087522846))) (node (node (node (lf 13355901063) (lf 15435874371) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 16040714439) (lf 3244315)) (node (lf 1946361877) (lf 35737416622121) (lf 123709890977949) (lf 3359063)) (node (lf 119307280490633) (lf 16845873339) (lf 1892455) (lf 98965710602256)) (node (lf 35736342700049) (lf 1613893) (lf 2007251) (lf 1597475))) (node (node (node (lf 92919001325701) (lf 15772418144) (lf 92919001325701) (lf 92919001325701)) (lf 876591) (lf 123709085556881) (lf 3424553)) (node (lf 810733704834072708) (lf 3959857203) (lf 6376054815) (lf 3539297)) (node (lf 120409073885339) (lf 4362575917) (lf 6913040425) (lf 100065759117336)) (node (lf 1335331) (lf 127007486173319) (lf 17181909236) (lf 98967321215016))))) (node (node (node (node (node (lf 548871) (lf 117659019165736) (lf 548871) (lf 548871)) (lf 1351843) (lf 5436399685) (lf 138004414546106)) (node (node (lf 86321394720901) (lf 136354743648356) (lf 86321394720901) (lf 86321394720901)) (lf 1925293) (lf 745555) (lf 3244331)) (node (lf 17044108140551) (lf 12282405043) (lf 123710025162959) (lf 3391845)) (node (lf 33537319477275) (lf 103916399665309) (lf 8120999977) (lf 123155503644696))) (node (node (node (lf 2483200005) (lf 15772057652) (lf 2483200005) (lf 2483200005)) (lf 99517413499013) (lf 1925327) (lf 3227907)) (node (lf 26940249612297) (lf 11879686285) (lf 1540278906820018198) (lf 3506487)) (node (lf 118207768879251) (lf 1098981675319574692) (lf 123709890961617) (lf 3252619)) (node (lf 34636831121431) (lf 4228341815) (lf 15906480301) (lf 125354795368476))) (node (node (node (lf 2617434119) (lf 15301640256) (lf 2617434119) (lf 2617434119)) (lf 96218610196615) (lf 8707854109071898083468) (lf 3211543)) (node (lf 14161191059) (lf 7449600047) (lf 123159866687640) (lf 3162443)) (node (lf 1253401) (lf 104465887019158) (lf 59930162520101) (lf 3383707)) (node (lf 35736342749213) (lf 1441187619047604256) (lf 140753462198480) (lf 10604077086))) (node (node (node (lf 1677795335) (lf 16643981379) (lf 1677795335) (lf 1677795335)) (lf 10920688686960707141640) (lf 6510223439) (lf 3211553)) (node (lf 3557007381) (lf 11215841098488869093392) (lf 123160135041180) (lf 3359067)) (node (lf 972865490711134344) (lf 16845856923) (lf 61029808136231) (lf 123154966773776)) (node (lf 87046201075363972919820304) (lf 125907840311429) (lf 1859795) (lf 15033172003)))) (node (node (node (node (lf 1335429) (lf 11275165736) (lf 1335429) (lf 1335429)) (lf 1351717) (lf 663621) (lf 25502253116)) (node (node (lf 918828892453707908) (lf 16643981419) (lf 918828892453707908) (lf 918828892453707908)) (lf 1532067) (lf 14698602707) (lf 3211569)) (node (lf 47830433718279) (lf 12282388627) (lf 122609976598687) (lf 3244397)) (node (lf 88521223397525) (lf 103916332482716) (lf 909419) (lf 15771828248))) (node (node (node (lf 10000343173) (lf 13087719478) (lf 10000343173) (lf 10000343173)) (lf 8412526040113757855906) (lf 1679437) (lf 3318163)) (node (lf 6493974569610265067656) (lf 15906218149) (lf 119311441649815) (lf 3178813)) (node (lf 100615582834823) (lf 1098981675319459988) (lf 9445746397716005191840) (lf 3449251)) (node (lf 122606352326807) (lf 4228243487) (lf 7449927727) (lf 10603487262))) (node (node (node (lf 10134560903) (lf 16643981376) (lf 10134560903) (lf 10134560903)) (lf 127004935774343) (lf 7449747535) (lf 3375385)) (node (lf 7748434236364146507923) (lf 11745419407) (lf 1558297154224275482) (lf 3342667)) (node (lf 1261021641035644936) (lf 1531963) (lf 13134568224772871192612) (lf 3539327)) (node (lf 53328528793625) (lf 581699) (lf 140753327751344) (lf 11275624488))) (node (node (node (lf 1677860873) (lf 126458199326806) (lf 1677860873) (lf 1677860873)) (lf 97318121808009) (lf 53331750395921) (lf 3195173)) (node (lf 99516071190675) (lf 97318390276241) (lf 6510338135) (lf 3293535)) (node (lf 10404368998033204142098) (lf 35738222026781) (lf 130857387704518) (lf 136349106503696)) (node (lf 88521357598865) (lf 5839118407) (lf 16712114405) (lf 15435874339)))) (node (node (node (node (lf 1597575) (lf 12080119860) (lf 1597575) (lf 1597575)) (lf 88255274378863047984037892) (lf 745549) (lf 25636356158)) (node (lf 113810124972175) (lf 3288703013) (lf 22817685572) (lf 3391797)) (node (lf 47830836371463) (lf 33538661834773) (lf 53332689952801) (lf 3244399)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 1925347) (lf 10940022812))) (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 30239724216359) (lf 7315497029) (lf 3449251)) (node (lf 7674638256168252850312) (lf 8707709976289488437388) (lf 972895731106496662) (lf 3440961)) (node (lf 118208171532435) (lf 1396149973036711974) (lf 1859683) (lf 3219847)) (node (lf 7010483411371519295630) (lf 105015844192414) (lf 16040911023) (lf 100066161770526))) (node (node (node (lf 11208351879) (lf 15033983072) (lf 11208351879) (lf 11208351879)) (lf 6715398561535624495238) (lf 14027448519) (lf 3522841)) (node (lf 1946329107) (lf 16040452239) (lf 14698569883) (lf 3424597)) (node (lf 119307817394327) (lf 11584834534455804051482) (lf 1062975421309026468) (lf 9663963152)) (node (lf 53328528777241) (lf 1630403) (lf 203416228479026) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 125359358771296) (lf 92919001325703) (lf 92919001325703)) (lf 92919873962120) (lf 123709085573265) (lf 3211559)) (node (lf 99516071190661) (lf 797232803100295312) (lf 6376087639) (lf 3440993)) (node (lf 102815008792731) (lf 35738221977629) (lf 1071983720075411622) (lf 10939990040)) (node (lf 123705863938201) (lf 6912794631) (lf 3080313) (lf 1925283)))) (node (node (node (node (lf 1089541) (lf 123157382692916) (lf 1089541) (lf 1089541)) (lf 125905692598437) (lf 1794253) (lf 3162371)) (node (lf 927837190414786694) (lf 7315234853) (lf 1761367) (lf 3359031)) (node (lf 84023517438318590189256710) (lf 1387141674136010772) (lf 1585320401457250336) (lf 3359091)) (node (lf 8117414155484147122316) (lf 4362592311) (lf 7315693613) (lf 10469507100))) (node (node (node (lf 13221798021) (lf 548928) (lf 13221798021) (lf 13221798021)) (lf 56628540203047) (lf 14832738501) (lf 3490067)) (node (lf 1812127763) (lf 3288719375) (lf 123709622509721) (lf 3375433)) (node (lf 118209782210711) (lf 11437260579116744491030) (lf 8634112179769926238370) (lf 3441021)) (node (lf 8191210140627843072142) (lf 35738221944865) (lf 17248936145) (lf 117658348077086))) (node (node (node (lf 13356032135) (lf 15436636262) (lf 13356032135) (lf 13356032135)) (lf 26940786663461) (lf 13893165199) (lf 3277083)) (node (lf 29138736029701) (lf 35737416622097) (lf 123709890863261) (lf 3408215)) (node (lf 720660063086346376) (lf 12819325107) (lf 7449927751) (lf 100065222246416)) (node (lf 53328528744465) (lf 630853) (lf 2007219) (lf 1335363))) (node (node (node (lf 92919001391241) (lf 136354475212896) (lf 92919001391241) (lf 92919001391241)) (lf 10994736881380318609442) (lf 14027432081) (lf 3457321)) (node (lf 1237015) (lf 3557187603) (lf 6375989279) (lf 3195235)) (node (lf 102815008776339) (lf 4362575901) (lf 991335) (lf 10201071640)) (node (lf 303139) (lf 127008023044231) (lf 140754200461528) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 123156577386536) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1368227) (lf 581701) (lf 3113068)) (node (node (lf 95118293082253) (lf 15435915366) (lf 95118293082253) (lf 95118293082253)) (lf 1433763) (lf 679955) (lf 3309867)) (node (lf 30238650343447) (lf 12550840499) (lf 123710025162911) (lf 3424613)) (node (lf 33537051025429) (lf 103915996946589) (lf 827433) (lf 125354526933016))) (node (node (node (lf 4630683653) (lf 136351522422836) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 1794243) (lf 3252619)) (node (lf 44533509398537) (lf 15906250925) (lf 1540282755446259734) (lf 3522871)) (node (lf 87421443301511) (lf 1098981675319574676) (lf 123709890961569) (lf 3375481)) (node (lf 52229017165847) (lf 4228341791) (lf 1067481769849749676) (lf 126454307012636))) (node (node (node (lf 4764917767) (lf 15435874368) (lf 4764917767) (lf 4764917767)) (lf 127005338443943) (lf 1695823) (lf 3277079)) (node (lf 14161207443) (lf 11879702695) (lf 136354006220952) (lf 3195211)) (node (lf 18143619768341) (lf 100617260679318) (lf 7315693637) (lf 3408255)) (node (lf 53328528793629) (lf 1441187618913386528) (lf 140753462198448) (lf 15771877406))) (node (node (node (lf 22541666164741) (lf 16644595832) (lf 22541666164741) (lf 22541666164741)) (lf 97318121824421) (lf 53331750412305) (lf 3244321)) (node (lf 3556941829) (lf 97318524493969) (lf 1826911) (lf 3391835)) (node (lf 972865490711117960) (lf 9224227824150620029082) (lf 131407143526599) (lf 125353990062096)) (node (lf 88521357631641) (lf 112163408068740) (lf 1859763) (lf 15033720928)))) (node (node (node (node (lf 1597573) (lf 15771959336) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 663561) (lf 25502253116)) (node (node (lf 87420906365063) (lf 16644923512) (lf 87420906365063) (lf 87420906365063)) (lf 1925307) (lf 14430134419) (lf 3309873)) (node (lf 47832447000599) (lf 12550824083) (lf 1008928926708973774) (lf 3309933)) (node (lf 86322065875085) (lf 103915929829532) (lf 876643) (lf 136349643374616))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 8412490009117514285188) (lf 5436448837) (lf 3326211)) (node (lf 7674566190327676371080) (lf 12684992653) (lf 122609976533143) (lf 3350935)) (node (lf 118207768879239) (lf 1499191) (lf 9445746397716005126304) (lf 3506553)) (node (lf 87421577519247) (lf 105015911309471) (lf 7449731119) (lf 10940039198))) (node (node (node (lf 11208302727) (lf 14362001475) (lf 11208302727) (lf 11208302727)) (lf 127005875364007) (lf 6375989319) (lf 3408153)) (node (lf 1220629) (lf 16040452263) (lf 14832853147) (lf 3178833)) (node (lf 1261025489527685128) (lf 4228358203) (lf 130307497435301) (lf 83572547584016)) (node (lf 35736342749201) (lf 680003) (lf 811091) (lf 12080021539))) (node (node (node (lf 2751668233) (lf 14362173526) (lf 2751668233) (lf 2751668233)) (lf 792726454291169416) (lf 6510223377) (lf 3227941)) (node (lf 99516339626131) (lf 11879686313) (lf 53332690001951) (lf 3318163)) (node (lf 10404369013426501156891) (lf 4362575931) (lf 130857387704486) (lf 85772107743256)) (node (lf 123705863954585) (lf 6912860231) (lf 16712114357) (lf 15436374118)))) (node (node (node (node (lf 1335443) (lf 12080144436) (lf 1335443) (lf 1335443)) (lf 88255274414894044026257412) (lf 12175328519692063703106) (lf 210014103650366)) (node (lf 96217938911367) (lf 4094042157) (lf 22817685524) (lf 3424565)) (node (lf 47832447049751) (lf 1387141674136125476) (lf 193520556818512) (lf 3285391)) (node (lf 8117288054694580748428) (lf 4362592315) (lf 2056427) (lf 92369446043676))) (node (node (node (lf 13221601413) (lf 12214689846) (lf 13221601413) (lf 13221601413)) (lf 30239321546759) (lf 5167947789) (lf 3514795)) (node (lf 7674638256168252833928) (lf 1433647) (lf 999917878962077846) (lf 3506497)) (node (lf 118209782145171) (lf 1396149973036711958) (lf 6913040483) (lf 3375485)) (node (lf 8191075032088930599054) (lf 105015844126878) (lf 1076488969238724782) (lf 10603724830))) (node (node (node (lf 13355835527) (lf 15301640259) (lf 13355835527) (lf 13355835527)) (lf 8486285992611741450374) (lf 14027448463) (lf 3162395)) (node (lf 3556941843) (lf 8781505959783715618958) (lf 16846119067) (lf 3490133)) (node (lf 119307280507017) (lf 12819341499) (lf 1099004218327990436) (lf 10939924496)) (node (lf 35736342732817) (lf 1728707) (lf 2056437) (lf 524323))) (node (node (node (lf 84122371432581) (lf 126458870415456) (lf 84122371432581) (lf 84122371432581)) (lf 96768366002312) (lf 14027448465) (lf 3309863)) (node (lf 99516339626117) (lf 1466419) (lf 6376087583) (lf 3490145)) (node (lf 120407194837147) (lf 4362575925) (lf 8121016421) (lf 92369177608216)) (node (lf 123705863938193) (lf 127008023109831) (lf 141303956283609) (lf 16643981347)))) (node (node (node (node (lf 1409359877) (lf 125356405981236) (lf 1409359877) (lf 1409359877)) (lf 99517145063557) (lf 1925325) (lf 3187075)) (node (lf 927837191354310790) (lf 7315365933) (lf 52232641372183) (lf 3408183)) (node (lf 84023517546408279781031942) (lf 103915996995749) (lf 193520556703776) (lf 3391859)) (node (lf 8117414157133615890572) (lf 35738356146207) (lf 13429720636300764741676) (lf 13087506460))) (node (node (node (lf 1105927) (lf 1597504) (lf 1105927) (lf 1105927)) (lf 56628540137479) (lf 15906480325) (lf 3178773)) (node (lf 82814444134824463330082835) (lf 7449485359) (lf 136903762043033) (lf 3408201)) (node (lf 118209782145159) (lf 105015642841255) (lf 1876069) (lf 3506557)) (node (lf 8191210140077751713934) (lf 1441187619047702576) (lf 17248936113) (lf 123155906297886))) (node (node (node (lf 7305658333200028598407) (lf 1925187) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3288670247) (lf 16040714383) (lf 3293467)) (node (lf 1677893637) (lf 35737416605737) (lf 123160135155916) (lf 3424599)) (node (lf 7969714099905612644488) (lf 12819325083) (lf 7449927719) (lf 9664200720)) (node (lf 53330676293657) (lf 827461) (lf 2056419) (lf 1597603))) (node (node (node (lf 684626317392527492) (lf 126459138850916) (lf 684626317392527492) (lf 684626317392527492)) (lf 1433773) (lf 15101206673) (lf 3522857)) (node (lf 17044108140563) (lf 3959873587) (lf 105784551419033653416149022) (lf 3228003)) (node (lf 981886983818403986) (lf 4094074925) (lf 8121016361) (lf 10201096216)) (node (lf 319523) (lf 1035945575865442498) (lf 16712106200) (lf 11274813480))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bd2448c3f10941 0xcb2449c6510e5a 0xe1c191c3230bba 0xd1244ac0f7044a) (w 0x87c1914897860a 0xeac30a489981ee 0x227624184a29137 0x227e15482ab0329)) (q (w 0xc62382c73b0e09 0x1b6a450c2f901c2 0x1d1434e48a38e8a 0xcdc453c64d114b) (w 0x22a607082f90296 0x1ce2455c4f31135 0x22be37988ad8e76 0x672458c51b0c0e))) (q (q (w 0x15620cec441087a 0x2722aac5550bb2 0x179c2b7455985aa 0x67c1ac81809167) (w 0x1d2430a4181832e 0x22de36f88b58c6a 0x22e628485030855 0xcda45dc5d30945)) (q (w 0x120c24b48bd85f2 0x3b407a801a917f 0x230e3a287429183 0x182c30a88c58e6e) (w 0x3bc0ca48c789f6 0x49c00d48c982e6 0x22dc25148cb8242 0x45e241811709f6)))) (q (q (q (w 0x233631d87430c2d 0x1c9a467c1ef02c9 0x23462fa87430e8a 0x234e36d87450da1) (w 0x1b1a46ac73b0d65 0x1d1437848d78e6a 0x147446dc74311b3 0x18ec38e85d491bb)) (q (w 0x18ec3a1861491bf 0x1a5a471c6b111c3 0x1cec36948e58e5a 0x17d2474c6f311cf) (w 0x1b6a475c6350e56 0x23b628c88d991b2 0x1bda46cc8d90941 0x23c635b88ef8df2))) (q (q (w 0xc6a479c8d50d29 0x1b5247ac6330d2a 0x8842ab48f78e5a 0x18cc379851e91f3) (w 0x23ac37a48fb8da6 0x23fe46e861491fb 0x86411088830521 0xe7430a4901840a)) (q (w 0x2416126805e9207 0x17d2483c7450d61 0x1b4c484c6330e52 0x23ae47586b49217) (w 0x15dc43a490d878a 0x244639a8658921f 0x1d0c31d86b10789 0x46e322811a9227))))) (q (q (q (q (w 0xcd448ac8a50d61 0x8641484917878a 0xc6c48486949233 0xe741e2490985f2) (w 0x6da48ec8eb1237 0xbe418d491f83ce 0x248e2ee85fe9243 0x18b43244925868a)) (q (w 0x1a1c37786ca8c93 0xd1a493c27d082e 0xc2419349298492 0x24b61c883449257) (w 0x24be31a86d50935 0x1a2613e86310d11 0xd22498c5db0969 0x92402f49338492))) (q (q (w 0x24de2ee8346926b 0x79c3e449398bfe 0x24f618283269277 0xa42325c6310c95) (w 0x1cec34a493f8542 0x1fe4433801a9283 0x1b5c37c869890cf 0x251612585729287)) (q (w 0x1d0a4a3c2430691 0x23ec24d4907920e 0x252637c86d691f7 0x252e0fa81e70f7d) (w 0x1ad44a6c72d0e55 0x12644738728929f 0x254e24189518bea 0xd1a4aac507096d)))) (q (q (q (w 0x174c24c49578bd2 0x256e343827c92b3 0x6a4aec24d04ed 0x4943ddc7af0f76) (w 0x1ef24afc12b025e 0x257c3f188511196 0x8241a387d49197 0x24541e0495f840e)) (q (w 0x2396472873c92c3 0xe044b1c60b0632 0x1cb439e496581b2 0x25a6472860a92cf) (w 0xe741e0496b863a 0x1a5431986b312db 0x182234ac2f90632 0x1344302496f8b32))) (q (q (w 0x1722268c28b0512 0x229439b49718b4e 0x25ce1ce860b066a 0xe7419a497586ee) (w 0x3c4075801a92ef 0xe744b0833492f3 0x235646a873892c3 0x3c40b3497b8782)) (q (w 0x19ec39686b492fb 0x1164269850e8cf7 0x17aa269c1bd036a 0x25a418b497f8c06) (w 0x260e27684a09303 0x1dc24c2c63b0db6 0x261e07e81c1037a 0x1c4a4c4c1d10ee1)))))) (q (q (q (q (q (w 0x262e2d8841711ae 0x22d619a88b50d41 0x1d244c6c72d0dbd 0x264639686c0931f) (w 0x1d244c9c72d0d41 0x265e3928624932b 0x17aa4ccc0070d0a 0x265c364499b8c0a)) (q (w 0x16c24cbc417000e 0x267630a86110742 0x17ac1a283610c09 0xd94302499f861a) (w 0x268618485eb019a 0x18cc4d1c7390c15 0x22be457860a934b 0x246419449a78a3e))) (q (q (w 0x26a617c83169233 0x1b424d5c3050651 0xf7c24a89ad930a 0x26be24185ed0f0e) (w 0x26c6369873b0d7d 0x127426289af0bfd 0x9e24d7c51307d6 0xda419349b380f2)) (q (w 0x26de17c8334936b 0x18524dcc1e90379 0x13cc47f49bb91b6 0xd7c1d948ff8746) (w 0x18ba4dec1bd036e 0xc24066462f8c62 0xf7c47c87868c63 0x170c13c48f987b6)))) (q (q (q (w 0x1df24dfc2210aa6 0x1de44e0c2f912ea 0x1d3c0f088fa9387 0x10ac4d0847d019e) (w 0x8642e482910c06 0x17ac3c6820704ce 0xd6c19249c58612 0xbbc14883070bd6)) (q (w 0x33c49749c784f2 0x180c30389a10e7a 0xc244e285eb0b32 0x87c10c801b0522) (w 0x17fc25484ad138e 0xf544e0877d0ef2 0x1e3402e8233040e 0xcb44e1492f8ef6))) (q (q (w 0x126c067860b06d2 0x1afc31986d30e72 0x24bc03082690822 0x24be3bd823307d6) (w 0x270a4d0c5ef1385 0x8cc4d0892f11f2 0x174c19a492f8ef6 0xdf41e149a1892a)) (q (w 0x16c400082bf01d2 0x18fc3228713023a 0x1b14363861f0c46 0x174c2438417067a) (w 0x125424d84e90a2a 0x1b5445586150c26 0x18d434e87430d66 0x1ce439e863b0c66))))) (q (q (q (q (w 0x23e42cc86070e6e 0x1de42e4839d0bde 0x1d3c4e082f30efa 0x118c234846508de) (w 0x92c123877b125e 0x15a42b582330ab6 0x1e0c1fb877f0f16 0xebc15482908003)) (q (w 0xc1444b8329064e 0xe8416f827c867b 0xddc1e083c7072e 0x1dc409e833d0ef2) (w 0x1a1c4ce84f30a2a 0x1b2c311862d0e26 0x121406784170d8e 0x1e342ad84950936))) (q (q (w 0x1df43bf878b0ee6 0x6a28ac7470d66 0xc1419380f701de 0xddc1be87790ede) (w 0xc2c2f5462d86d2 0xa4424686030d0f 0x15442d085a30856 0x1e341ed83df0f0e)) (q (w 0x11a4232851491f3 0x18d436a87390c66 0x1df4316860b0e7a 0x1de409e833c8a2b) (w 0x9840e883170ee2 0x33c28a84110a3e 0x23e424a849b0ba6 0x1afc37986970daa)))) (q (q (q (w 0x1ce439e86330c6a 0xf5412a862d0c16 0x15a402e820707d6 0x1ddc3c183f70f1a) (w 0x9863be89af0002 0xcec28f88ab130d 0x145634f86f30e8e 0x18d43a485b10c25)) (q (w 0x22d419a84f10d42 0x125c1f080e88d43 0x1a842e98301092a 0x187c311863f0e26) (w 0xdf413e86810d06 0x181c305829f06de 0x23e61ce86d30e72 0x11a423284e91315))) (q (q (w 0x1d1c28a86150c26 0x27041ce88f90c66 0xb34165824f0ef6 0x156c3be8261056e) (w 0x1dfc3c587730466 0x145625685fe84c3 0x13cc31986f30a35 0x182c3b8873903a2)) (q (w 0x1df43bd8377027a 0x17bc25987791382 0x1e0c13085db0bee 0x1cda130c233135e) (w 0x1be437048f99146 0x24aa4c3c6a5125f 0xc2c148492b81de 0x182c1dd8614935f))))))) (q (q (q (q (q (q (w 0x1bc439b87490a36 0x1b6c36f863b0c6a 0x9524e0c4830942 0x17242f782c70c5a) (w 0x118c1bb85990ef2 0x1cdc28b860b0c0e 0x5aa4e1c2070de2 0x133424b816b8176)) (q (w 0x1b1c36a8417090a 0x1cf431186350cb2 0xeec4ce860b0e26 0x145c28d846503b2) (w 0x188e30a83a3072e 0xddc31685ef0ef1 0x1bcc31987390c16 0x142c215842d0c46))) (q (q (w 0x240c1d1877b0ee2 0x1dfc3c5878d0c2a 0x18ec372874309ce 0x27043c180011386) (w 0x156c1f583d50efa 0x139c2b5805d040e 0x26da000c26108b2 0xe7445a4261873a)) (q (w 0x18b607284968c47 0x22d232cc5ef0bf5 0x1e1a363c4f30756 0x42fd46e58b0e) (w 0x1dec12587768003 0x8cc18b8973041e 0x182c39e86350d2e 0x1b5424a85d306ee)))) (q (q (q (w 0xddc305873d0c6a 0x270e2cc85c4933b 0x1df24e2c5870eed 0x1de43c383df133a) (w 0x600085ef0bda 0xf024cec7370c15 0x146a4e4c51b11e2 0xf7c42248d991b2)) (q (w 0x273624184a09397 0xf024bdc97b0c15 0x22bc28d48f391e6 0x172c15385c4915f) (w 0x1822153c5c50b4e 0xddc4b049cf91aa 0xce24e8c2f903be 0x1be436149d3930e))) (q (q (w 0x195631c86548d87 0x246a4eac3df0935 0x1acc40a89d783be 0x276616c87390c66) (w 0x1d6c03683df0821 0x16642e282f308c6 0x27661f589d90c0e 0x172a4edc5990b8d)) (q (w 0x20540ef851f08c6 0x181c39c86330de6 0x204c2b589d913b6 0x12522e5c5ef0496) (w 0x1b042e549d987be 0x205416c89d68b97 0x1ad439e860713b6 0x276e06d879893af))))) (q (q (q (q (w 0x204c4eb86350b95 0x17ec125856b0bde 0x275e2f685fa8b97 0x1cf22e5c5cb103e) (w 0x277e24d89dd91ee 0x155c2cc83db0c0e 0x25244ea49e18aa6 0x274430588330e7e)) (q (w 0x20ca4e8c0e106ee 0xf7c10a49e393aa 0x1c30e861f0cd6 0xa44f183390216) (w 0xc6418d837f03fa 0x125c1e585d3090e 0x1a7434b86d50936 0x1cdc39e863b0c6a))) (q (q (w 0x3844ea49e381c2 0x189c312800693cb 0x175434283cf13cf 0x7f42a2821304fa) (w 0xc6c1d481010216 0x1c7434c83350672 0x1b5c31d86370d3a 0xbe442289e50da2)) (q (w 0xdc41bf89d101c2 0x278c303858b0c16 0x20a4119825b0496 0x17b4125823313a2) (w 0x151632c85cb0bf6 0x125a2e5c5ed13c1 0x1cf42e986350daa 0x1c764b4860b0632)))) (q (q (q (w 0x10424e8c5ed0aa1 0x125a4d8c49b1362 0x21124d6c483135a 0x174c24b49e38b0e) (w 0x17b44f149e58636 0x38438e83770bf6 0xddc3ff49e98002 0x1b5431a873d0c16)) (q (w 0x27ae07083df0936 0x27a44f589d71011 0x207a4f4c0010a8a 0x27b63fd89eb8b0e) (w 0x6e24f7c2830c09 0x17b44f649f182ea 0x42a285fb0bde 0x13cc3de454593d2))) (q (q (w 0x1b544d049e989da 0x1cf431d86350d3a 0x10e41f349a18e6e 0x27ce2a985c9007a) (w 0x10ac4fac48d12fd 0x16442d185a10522 0x27e61ef881e93ef 0x3844fdc3770e39)) (q (w 0x27fe344871893fb 0x2584350837b06de 0x1f2c40687fd073a 0x28062cc85c88d43) (w 0x147c3038a0388c6 0x18d4379873d140b 0x281e36986d50c66 0x282637887371409)))))) (q (q (q (q (q (w 0x1c38987350c41 0x42c278858d0b62 0xcec48186130402 0xf7c4194a0b866a) (w 0x283e21a8606941b 0x1b2431984170e72 0x13a41e286270d66 0x9ec15f85af0c4a)) (q (w 0x282c00386130c2a 0x125c31d80df0e86 0xf2c0ef8a071412 0x80419d81010216) (w 0x26d213dc3350ba6 0x182c2f785af819e 0x1b4c39c89f9092e 0x1acc13386330aaa))) (q (q (w 0xb1c2e183c504aa 0xbdc2e9827b05b2 0x77c1198207066a 0x9ee19789fd07b6) (w 0x2824312c2d90789 0x151c2cf46278d62 0x105c362861f0e12 0x162c21a84e909e2)) (q (w 0x182c303851b06f6 0x18cc31b87390dee 0xf2c1e286b30d6e 0x1ce437b8a04936b) (w 0x1acc35b86330c6e 0x3bc03787968def 0x33c01c81510036 0x17bc1828327064a)))) (q (q (q (w 0x27444fc8a0d0496 0x147c37a86350ca2 0xf6c10385c908c6 0x282e206851e940b) (w 0x181c39c86330de6 0xdf45028a118b32 0xb6437b83c106d2 0x18ec34e827b136a)) (q (w 0x27f40ef855b0c4e 0x93c4d7834484f7 0x28444e846f7840e 0x225a4dac3db0ad2) (w 0x27e450685ef0a2a 0x9ec1c8839d136a 0x15ac02e83d513fa 0x27da13dc1df0ad2))) (q (q (w 0x81c12786f7067e 0x204a28ac5910b46 0xa4424d830701c2 0x170c2d189f7140e) (w 0x99c4f949b59072 0x91c4da89d10aa6 0x27424dac5ed040e 0x1ed24f9c5ed13e6)) (q (w 0x11bc279875d1372 0x1afc37984110a36 0x166430387390c66 0x126c06d879b13e6) (w 0xb2c163806f140e 0x26d412a87fd059a 0x17410383eb07aa 0x26d61fb85690ad6))))) (q (q (q (q (w 0x27cc163826704a9 0x268430385990aa6 0x81c1ea89b5073a 0x15a42b5805d0466) (w 0x267a4dac5ed03be 0x6c1f3841d083e 0x267e4e88553007a 0x12a44da85158a2a)) (q (w 0x17b42ff84ab095a 0x15a402e820707aa 0x1fea4dac27b07ee 0x24f44f649b98b0e) (w 0x18cc39c860b06d2 0x118c070851f0de6 0x27ce50385c90936 0x225c2cb83610521))) (q (q (w 0x8b611683050bd6 0x27cc4fbc0cf0935 0xa8411649f3940e 0x28161828324845b) (w 0x182c1bb846f0eb5 0x126c36a86350e7a 0x3844f64a1191f6 0xbc41518a051422)) (q (w 0xd842f54a1183be 0xa4437b830b1427 0x209250ac24f040e 0x165c2f589fd060a) (w 0x27cc1168a11142a 0x81c2fb84ad0952 0x92c0ef85690ad6 0x18e433f422d849e)))) (q (q (q (w 0x1a9e31c86a68cff 0x27ce4fe89b513d9 0x18cc16c86b30789 0x174c24a86d3140e) (w 0x189c31d869d066a 0x27cc1258813073a 0x9ec0ef856b0466 0x9ac4e346d393fa)) (q (w 0x6a135c20704ce 0xc9c44c89c78612 0x1ce4305836913e7 0x147c3cd86f30c66) (w 0x126c23180cf01b6 0x20e41358a070b92 0x99c5034a11840e 0xbdc2e98325092a))) (q (q (w 0x182c34e8369066a 0xe7431389a10c76 0x77c11982471422 0x1b0403784109343) (w 0x147c35086f50c6a 0x172424a84630ba6 0x95415b82c7140e 0x17fc254822d1342)) (q (w 0xfac1ea86d30bde 0x17411982070ab6 0x9ec0ef85690ad6 0x91c148422d936a) (w 0xcb43fe8387070a 0x1e6c2a6820d0b0e 0xeda350c2071066 0x225c19e85eb06c2)))))))) (q (q (q (q (q (q (q (w 0x12b4350824f060a 0x15a410385ef0bfe 0x207c12589b88d43 0x1c1c4bb86a11026) (w 0x174c06780db0d3a 0x18ec31a84810b9e 0x282439e84950936 0x16642e18607140e)) (q (w 0x26d44fe822d0b22 0x15ac11981df04f6 0x1ffa116c5450002 0x1a86422827b8b0e) (w 0x1452360c5ed133d 0x1a842f685ff095a 0x17410383d50902 0x145612583f70ad2))) (q (q (w 0x17fc25684a90d81 0x1a84360c3d50bda 0x18d439e86070b32 0x81c28a84950daa) (w 0x1456125856900ba 0xab425684a91429 0x27442ab85ff0b22 0x14541ed89cb0bda)) (q (w 0x38449045158ad2 0x1a5c41488150da7 0x834303873d0c6a 0x17b44e885570b32) (w 0x18e631c869a8d2f 0x126c10686d90da6 0xf6c40a80e10b96 0x9f22e5c8290d2e)))) (q (q (q (w 0x40410986979332 0xce436983a90216 0x18dc34e8699066a 0x126c36886d70c76) (w 0x1f5c41e88491396 0x1c741bf8371108a 0x8cc070882905f2 0x15a428a85cb102a)) (q (w 0x181a28ac22d0002 0x89c50245cb8b32 0xc421f83e68c6f 0x8844df85530aae) (w 0x1b0412a469b8bde 0x10742f586050512 0x6c1f3848f0612 0xf544e88553007a))) (q (q (w 0x1a762f6805d040e 0x1d7c16682c70161 0xc401b89ab04aa 0xf9c231846f019e) (w 0x153c21f84110936 0x81c1f583d507b6 0x17b4037825b00ba 0x1b5439c86330d7e)) (q (w 0x1664303873d0c6a 0x1edc09a81be8a9f 0x181426b88291156 0xa2416682cb09a2) (w 0x2852268c20704aa 0xc242f584d1026e 0x89c114801b091e 0x13462f682070aae))))) (q (q (q (q (w 0x1d0c268854f0ffd 0x1a6c30387370c76 0x1741ea85910b32 0x8b42a280010ad2) (w 0x107c34e44d18a2a 0x154c01e822107ce 0xf5428a84d113a2 0x1fea268c5ed0ad2)) (q (w 0x9f22a2c7ff13fa 0x277424b454f8d0a 0x1cdc30346858c0e 0x1a162e986848d37) (w 0x2a444c88c90035 0x7744de879d0ebe 0x172450381c103aa 0x12b425487b704d6))) (q (q (w 0x20a42ff88ab0956 0x81c1ea824b048e 0x17bc2b4856b00ba 0x1b4431d87431096) (w 0x18d439e86070b32 0x182c1b4827b0daa 0x126c36a86350e7a 0x542054c8451396)) (q (w 0x1b2420b426b8382 0x8b405485148c6b 0xa42054c4d10002 0x27cc34ec387070a) (w 0x212c3ce86a1048e 0xf5411685150bde 0x33c268805d040e 0x2a600080a901b6)))) (q (q (q (w 0xcb4193821f138d 0x178c1ad8918845b 0xe4193432d8b2e 0x1456017808089a3) (w 0xc6a2f1c2a9064d 0xeac45446c181c2 0xb6413c46c9820e 0x22a607089da8daf)) (q (w 0x240a064c0c90621 0x1bc431dc63b0e86 0xf123a1c1df0a3a 0x1b43ac48c98d6a) (w 0x224c28f491980de 0x267e1ed84989333 0x1e724d0c1070675 0x53a4dac1df03aa))) (q (q (w 0x271e19d89b9914e 0x1a4edc8e70c9d 0x16ba30ec61f0c3a 0xeac4d045af85ee) (w 0x27ce06385ea8c3f 0x260a33ec71b0cf9 0x13142ff471b8906 0x274c2524a078a26)) (q (w 0x282607089ac93a7 0x129a4e0c4ed1381 0x270440a4a1181fa 0x17bc1f58a09142f) (w 0x206c4fe88409413 0x52a504c5ef1412 0x281a50cc49713b6 0x22943134a079412)))))) (q (q (q (q (q (w 0x189e420839d12ee 0x600080a9140d 0x25b4054c9a50d65 0x281e085814e92db) (w 0x1942504c1770855 0x286e35a86518e5a 0x100246cc4ed11b1 0xe5c4ff4a1d87aa)) (q (w 0x184430a82c50b62 0x288617c8338943f 0x25c2511c5d30949 0xc8c184801b0452) (w 0x53a4b8c5ef064e 0x19ec1324a259436 0x289e037814e8cf7 0x18ce31987390c0d))) (q (q (w 0x542514c5dd0689 0xb645014a2b81ba 0x28b602e8a1c9407 0x195a517c0870165) (w 0x23b425346578e66 0x28c617880b291db 0x2852519c5870f49 0x27be2f0859713de)) (q (w 0x172430282830b4d 0x161c4354a158b2e 0x28de2768804946b 0x1ffa51cc1730199) (w 0x147a51dc8290496 0x32c24948f191e2 0x28fe24985ea947b 0x188a520c4bf0bfd)))) (q (q (q (w 0x1f405a462385f2 0x45e1d581169487 0x29164bc81e702c1 0x258e1c080e512c5) (w 0x291e06781c102c1 0x274c07e89ad11b2 0x120c17c83eb0466 0x161c40248d98bee)) (q (w 0x59c465807b13a7 0x1ef44bc81e7148a 0x21ac4b186c70f42 0xf54103823311b2) (w 0x17dc2f6800100ba 0x277c30548d985f2 0x272c3ce838101ca 0x8cc31189df8bda))) (q (q (w 0xf5402e85f7148a 0x4ac25984e7040e 0x1b1a311c5f70bb6 0x25d43db82f90466) (w 0x8cc17c88d90c46 0x74445746238002 0x13cc41486c786ee 0x1e6c072849a91b3)) (q (w 0x1cb45068a450daa 0x182c417873d0256 0x1ed441483771382 0xfac103862311b2) (w 0x17b4000805d07aa 0x139c30a46238bee 0x1c72524c39111b3 0x12cc3d08a4b81ca))))) (q (q (q (q (w 0x1ce439d87471492 0x29141bb89c10c16 0x29142ed83eb13be 0x4a451483d50bee) (w 0x23ce479831693bf 0x1cd438585870b3d 0xeb422685b10e26 0x18442c58431053e)) (q (w 0x181c30585170c2a 0x1cb439b86f10e92 0x129c36d86df0e8a 0xfac363884109e6) (w 0x1c2e09880fd09e6 0x71e1c081c7115d 0x704524c9bb0a35 0x1e741c8897902c2))) (q (q (w 0xf5451486c7038e 0x1ffa0e3c4f30bee 0x4c438588051382 0x71e1f5855b038e) (w 0x4c43de89c10f6d 0x22bc523871c8e17 0x1ef24bcc7b706ee 0x25e427384ed0966)) (q (w 0x92c4ef81c70e16 0x81c2ed85f70c46 0x71e000805d07d6 0x134c0b9833f147d) (w 0x188e1ea81e7123e 0x1e84385c3811495 0x108c22e89ef0c46 0x17fc25f87bd0802)))) (q (q (q (w 0x144c2b4805d07aa 0x17aa311c1c70002 0xd7c0648605147a 0x3261ea84d3036e) (w 0x117406481c10c4d 0x21c420082f90846 0x81c11984bf105e 0xc4c289805d07aa)) (q (w 0x29043de40c98bfe 0x139c27686230192 0x71c000856b0ad2 0x189e22c840089a7) (w 0xf5452087bd0192 0x80c4ff40c980ba 0x113416285d50b62 0x162c14f8371062a))) (q (q (w 0x182c28b86110c2a 0x1bc43a487210c0e 0x1d1439686f90e6e 0x26b436d86df0dc2) (w 0x100236fc4830e36 0x188c2ff8459097e 0x156c26986df0192 0x15a402e83d507d6)) (q (w 0x3260e380010ad6 0x17aa188c3111335 0x284a1b1c36506c6 0xc441b181bb06ba) (w 0x1b7a188c1210926 0x4a4188435d89da 0x108c22e835d0f7a 0x17fc25f81550802))))))) (q (q (q (q (q (q (w 0xf541f5855b040e 0xc4c000856900ba 0x189a0aac0c9038e 0x174188c3d5095e) (w 0x1f1c095840086cb 0x3241b28155084a 0x326000805d07aa 0x13cc1f5855b0dbd)) (q (w 0x1b1c42041558192 0x290406484f302aa 0x1282064c1c70002 0x235c3754155931a) (w 0xb3405641c7882e 0xe261ac838886cb 0x6da269c2cd0139 0xb8c1e3462382e6))) (q (q (w 0x1b1e4c384a48c4f 0x22ba36fc5ef0bfd 0x1e64370c37d03b2 0x4ac2598a4509ce) (w 0xe8c0e88a488dd7 0x25e63d988d789e6 0x81c2ff85db0dd6 0x12fc36f805d07aa)) (q (w 0x425f86df102a 0xfac4e046eb8192 0x205406486eb1036 0x27444e540c98192) (w 0x181c24a859907b6 0x1b6c3a287370da2 0x21041f584831306 0xe3236dc6eb0ad2)))) (q (q (q (w 0xb1c4b849878552 0xc1400d8255044a 0x8b419183270612 0x20ba112c5ef040e) (w 0x1b5424a848312e6 0x155c39e83db0e5a 0x17242cc85a70c1e 0x8b61b482f7063e)) (q (w 0x124c2f582291429 0x17bc46083290036 0x20bc45587bc863f 0x1cec0df87471382) (w 0x17ac39c80cb018e 0x27442cc86050c1e 0xc7c00583e7045e 0x91c127822d0652))) (q (q (w 0x9fc14482c70596 0x17bc2b483eb0466 0x8941b4845d0846 0x106422c84550db6) (w 0x23043758401084a 0x15ac0648001040e 0x290a116c3d500ba 0x4a419e431f85e6)) (q (w 0x1d8c0f6831f04aa 0x147c279846f0f7a 0x1cec0ec86f30a36 0x17bc10389a30f42) (w 0xda4116869d1382 0x115422e86db044a 0x230420084250832 0xfac10386eb0192))))) (q (q (q (q (w 0x42b5805d07aa 0xe2c141838e8193 0x106422a82a6844b 0x17b425f8401084a) (w 0x1741ea85fb0c02 0x606480010ad6 0xcea064c35d142d 0x2822116c3c5122a)) (q (w 0x22e40de81b908ba 0x10fc2a9431f87aa 0x130436f438b8aae 0x100622a852a871f) (w 0x185222ac9dd0929 0x1b5627d85698746 0x182a36dc1290689 0x1ce645f86eb93ba))) (q (q (w 0x268245cc38101ca 0x23061ce81071372 0x131248ac2cd013d 0x12c440d497187ee) (w 0x268606d879a9337 0x125a4d1c0db117d 0x18642fd46eb8dd6 0x9fc14183b69373)) (q (w 0x27be29d857093bf 0x28124ffc5050961 0x12d2268c30509a2 0x219a504c137091e) (w 0x148c25a4a15826e 0x234c24b45238972 0x1741a34a17913a 0x16b44934a3d80b6)))) (q (q (q (w 0x14ec2b74a3f8b56 0x291602781649487 0xfc445f88d30949 0x27743064a478906) (w 0x1c1e39687068c1b 0x1cb628084db0a59 0x292e0b2802d02c1 0x1802526c5ed0bfd)) (q (w 0xd5c4c34a4f8c32 0xd124c3c329064e 0xd0a528c39101fa 0x259c3954a53849e) (w 0x228c393472b8c16 0x29560ba836692cf 0xc8a52bc98f1139 0x15b252cc02d005e))) (q (q (w 0xb2449f4a5b8b52 0x29760288570927f 0xc9252fc7470c25 0xca2530c5d90bce) (w 0x1a531c5d90bce 0x94c1a3462f8c5e 0x299e08b87c894cb 0xeda534c0930379)) (q (w 0xe8c4634a6b86ae 0x29b6144838c918f 0x29be2f882290651 0xc1444b82cb068d) (w 0x29ae44b8a6b14e3 0x17aa2f1c5e30651 0x1aec35c4a7386b6 0xd2416681bc8d73)))))) (q (q (q (q (q (w 0x11fc05b4a758762 0x29e601a819e94ef 0x13ec36a898f0945 0x3f409487c914f7) (w 0x29c419e8a6a94fb 0x1182535c305064e 0x1540564a7f812a 0x3142f54a81809e)) (q (w 0x1ce606d87389507 0x2a16008800901f1 0x296a543c0590685 0x14ec2b64a5b87d6) (w 0x285e2418a169513 0x5563a484fb02a9 0x2432331c6bb0cc5 0xdf43cd4a8b8746))) (q (q (w 0x2a3e1be87a6951b 0x244e36a83a31225 0x1562548c4fb0c29 0x15448a455988be) (w 0x134e02a84d2922b 0x16da302c5970c09 0xf541ff45b78b26 0x100e1ea840287ff)) (q (w 0x124a29ec3d90a79 0xf4c1f3449387ae 0xfa61e983e887cf 0x96212ac20704a9) (w 0x81c12b4259840e 0x169e2c885a684af 0x8aa117c205045d 0x814118422b840a)))) (q (q (q (w 0x2a4e2f78a048463 0x24fa4d5c5ef1355 0x162c2cf493f840a 0x9060ff82408b3f) (w 0x16c2181c2010605 0x163c29c45b18b1a 0x8560fe82148a73 0xcb210bc1fd042d)) (q (w 0x7ac18f432d8bae 0x23060e588c0863f 0xcf251fc58d147d 0x17bc4df433d94e2) (w 0x18ae3158006937f 0x1a310c621000d 0x18f405f40078c52 0x18a6340827c817f))) (q (q (w 0xc0a13ec68304f9 0x1aa41aa43038d22 0xd5635583548c7b 0x105a340c6c5082d) (w 0x1b3420b46838d96 0x1a4637384cc882f 0x14e2266c6e90999 0x1c0c29c46a98dfe)) (q (w 0x1b1637e85388d57 0x175229cc7010a71 0x1c8c2ea46cb8e3e 0x175639085d48d9b) (w 0x1a4231ec7450c79 0x1cec36546918e76 0x194e37c86528d97 0x133205fc6f9017d))))) (q (q (q (q (w 0x1aec33044cd8df2 0x19ce39986728cc3 0x1a02314c7330c51 0x1cd433646818e66) (w 0x188639a86208cdb 0x1b1213ec73504f9 0x1c9432046bb8e6a 0x19be392866e8c83)) (q (w 0x1aa2181c7250605 0x1c5c00346a98e4a 0x197e377865e800f 0x1bb2334c6ef0cd1) (w 0x1bbc31546c58dde 0x1a0e37786828c57 0x190a33cc6af0cf1 0x218c00d46438d5e))) (q (q (w 0x1086210801a8d5f 0x6a1ebc3d70035 0x1f6c00d43d387a6 0x1ba6430801a8dcf) (w 0x6a1e4c3c90035 0xf6400d43d587aa 0x106e20d801a87b3 0x6a213c4270035)) (q (w 0x216400d46ed9006 0x1be641f801a8ddf 0x6a37ec8510035 0x217400d46ff905a) (w 0x1c0e3c0801a8e03 0x6a38bc8550035 0x1d8400d471f9032 0x6e3cf801a8e43)))) (q (q (q (w 0x10aa00cc0190855 0x3c21547238fbe 0x5600a842a801f 0x1aba215c7f50e45) (w 0x82c29e46af8fea 0x1b9e0fd86e68a7b 0xf22374c7f30dd1 0x82c1ec43c98fba)) (q (w 0x13462f784d087b3 0x14e2355c2030d55 0x80c35d45398406 0x1aa610186a88d77) (w 0x1bba376c7cd0dd9 0x1f6437c46ef8fd6 0x1bf63f186fc8df3 0x1c0237fc7d50dfd))) (q (q (w 0x1dd438147018fde 0x1c5e3f387168e07 0x1c8238fc7d10e3d 0x1e5400d47218eae) (w 0x1bde37b83488037 0x8ba391c1d111fd 0x644334725805e 0x1cce447800f002a)) (q (w 0x1cd6096812310cd 0xcda39dc24b0ae1 0xe323a2c74d0d4e 0xca42a983070b46) (w 0x8842f88a630646 0x88418483288eaf 0x17d44a783c08ec3 0x1e7e1f888208f03))))))))) (q (q (q (q (q (q (q (q (w 0x129c24583f313cd 0x87c19447db8946 0x160c3e047df860a 0x200e2c188328fe7) (w 0x20661bb837d0f31 0x20b64ab824907ad 0x1c7a41fc583103d 0x15ba428c12d0246)) (q (w 0x2a041a348558496 0x16a43094859827e 0x218601c832490bb 0x218e2438485132d) (w 0x23ea4a7c0db0935 0x276c24d499781b6 0x36c54bc151152b 0x239c4ac83189533))) (q (q (w 0x4f444b49599282 0x2a7608089e69537 0x5b254fc4e90c29 0x13ac28d40bd817a) (w 0x123c09a80cc89d7 0x3bc0b983091543 0x47c00386469547 0x2a960a38336823f)) (q (w 0x37c069810b0c5d 0x52a553c151029e 0x18ba554c10101a6 0x2aa4553806700c6) (w 0x2a7c46d851a954f 0xc0419b4aa989d2 0x1262556c1011557 0x13a428d4aaf819e)))) (q (q (q (w 0x34c07f814a9563 0x125c2e9833681ff 0x193c32688e7114a 0x8ba559c1070296) (w 0x2364259422f8542 0x1434285873291b3 0x5400c86f8956b 0x21405b4ab7801e)) (q (w 0x23c04380ac9573 0xe9e1d386149577 0x2af60318105029d 0x1eda54ec10b1539) (w 0x41c19b4abf827a 0x2b0e461864c9583 0xe0a562c58b0c11 0x4fc50a43838d5a))) (q (q (w 0xaec15f86128d5b 0xf3c1e58494942b 0xaec15f8616958f 0x1b3e34086ce9593) (w 0xc0e1a983030a9d 0xaee15d82b90675 0x183a1a9c58b0c0d 0xdbc305460f852e)) (q (w 0x19c06f81509597 0x2b3e32a8730959b 0x18420b8c1710355 0xe5c30a41ab8b1a) (w 0x2b4e1b483c095a3 0x13c428e844d0c21 0x2b5e1cb83c095ab 0xf0256cc03d07a5))))) (q (q (q (q (w 0x5c256dc36f072a 0x18c5034171857a 0xaf6279851a80c7 0x183a503c59f0c0d) (w 0x81456c460f8532 0x2b7609e834a95b3 0x16c255bc84b156d 0x13c430a47158e2a)) (q (w 0x2b861cf83c495bf 0x2b8e04a84770165 0x11dc2d983f708c1 0x181a572c50d012a) (w 0x1c3c2cf4ae78862 0x1c642d84ae98d06 0x2af407f869695d7 0x1ae432a8adb159a))) (q (q (w 0x249a576c2df05b6 0x13ac5658ae70896 0x1bec3a0851f0a36 0x2bb616f82db15da) (w 0x3fc1cf837b0d2d 0xf1c56d8acd157a 0x1bec35c8655078a 0x10c449346978a36)) (q (w 0xdec56a86070a3e 0xdbc56b4aef9562 0xb6c16f895a95af 0x16d4127856e95e3) (w 0x3c00a86fc95e7 0x2b5a57ac8710032 0x182a46acacb11aa 0x4040b64af786d2)))) (q (q (q (w 0x18f4328814f020e 0xbfc1e086b10d6a 0x22120b6c36f0726 0x2bee2c48af98b0e) (w 0xf0257ec6b90781 0x2b444934aff91c6 0x2c0e24284949603 0x1f2250dca1b02a1)) (q (w 0xea44ad4b05827a 0x53c453861e960f 0x2bb434b461f820e 0x229c556469789e6) (w 0x18d420b89e7154e 0x2a9e2da8572914f 0x2892576c5ff095a 0x220434b4b0981fa))) (q (q (w 0xf1234bc8570fd2 0x1a5c3e04b0b9436 0x123c25c46978b0e 0x21fc12980010dde) (w 0xf041b484d10b02 0x33c0a886510d6a 0xe442c38883067a 0x4f444b895f068e)) (q (w 0x2c362f783050d2e 0x2af407f8acd13cd 0x2c3e2c38832957b 0x2c3657d806f161a) (w 0x278a588c4f3115d 0x11a45804b0d961a 0x1474558844d05b6 0x1ad437a8617078a)))))) (q (q (q (q (q (w 0x54432686511186 0xcf414880cf0526 0x220c44087e910ae 0x29c41c883af0b0e) (w 0x1a5c09e889712be 0x2c3c4f184e70bde 0x1a5e0378afb161a 0xf0257dc37d12f5)) (q (w 0x13a434149cf939e 0x13a431a4b0d89e2 0x230c3094b1389e2 0x1d0c27888a6962b) (w 0xe7420683e107ba 0x85c33d83c4881b 0x1874315866b15e2 0x235454b837b01be))) (q (q (w 0x271c085810112da 0x271c085840d073a 0x2204189839d1552 0x269210bc8570fd2) (w 0xe74554816d15de 0x1c06d865d115a 0x23bc5568151159a 0x1adc45288c30ca2)) (q (w 0xf1435886b30d6a 0x8d411b839d04be 0x22043f48857042e 0x1a5c03789e30b0e) (w 0x85e234851882db 0x97e10482050649 0x103625c85e50ae1 0x5b60b681df13c5)))) (q (q (q (w 0x146635888a5066d 0x15c42b682cf04a9 0x197632888c8859f 0xcea29ec5950a79) (w 0x23a424b467b914a 0x218419346978a36 0x218624783d68e87 0x229e28d88db0c21)) (q (w 0x232617580930165 0x2b820b6c16d1469 0xfac20849c785ba 0x2c5e2cd860695df) (w 0x8fc19c4b19915a 0x256c2a7862b153a 0x2d401580b29637 0xb8617083c68057))) (q (q (w 0x126a58ec90b158d 0x182258fc3e301be 0x16c1884b2186ee 0x17f625f85fc8623) (w 0x1386272841d09c1 0x272272c7090b3d 0x2c8e0dc81b705a2 0xee2592c6cb0e8d)) (q (w 0x582144c3b50512 0x1d2c30943b58262 0x14420143b9925e 0x29760278a5c964f) (w 0x128a594c5a10aa9 0x2cae28d86f11146 0x1d1a596c1310965 0x10dc0c54b2f934a))))) (q (q (q (q (w 0x2cc603b8166886f 0x12d2599c001068d 0x100a4abc13112ae 0x123c25a84b308b2) (w 0x7b40938164966b 0x15f44054b3780e2 0x58402681669673 0x2cf609581609677)) (q (w 0x154a59fc4ed100d 0x1bb25a0c5a3044e 0x15ba5a1c0eb01e2 0x1b6a5a2c56d0002) (w 0x234c4ec4b478762 0x14ec2a948919122 0x2d261f889c091a7 0x1dc0ae4b4b9016))) (q (q (w 0x14ec4e84b4d81e2 0x24c16380ac969f 0x4cc09c86ec96a3 0x2d5607786ec96a7) (w 0x2a1e1828a87112d 0x2d125abc3df129d 0x19bc31a4b598a76 0x18de1c3863696b7)) (q (w 0x2d525aec0f714dd 0x6c40cb4b5581ee 0x183c1e341ad835a 0x184a307c37b0363) (w 0x132424b4b5f91a2 0x2d8e08784a496c3 0x25424b3c9670be9 0x25461e583cf01c2)))) (q (q (q (w 0x1c9a5b2c8e7158d 0x2da62fa8b67914a 0x2dae2f6853b0bd5 0xcda5b6c2f90631) (w 0x75454c4b6f873a 0x2a5654a814a9533 0x2bea5b8c0db03aa 0x14b25b9c1c50736)) (q (w 0x239c24a4b758c32 0x198c1d581a896ef 0x6a645584f30e9a 0x147a4bec07b12f9) (w 0x41c0d44b7983aa 0x2dee1cd83c48353 0x2df6276839d116d 0x11561be84550c15))) (q (q (w 0x26162fa89850e4d 0xf3c2fa86cb0e51 0x215a5bfc2f907a2 0x1c9c2fa4b818b06) (w 0x2e1658e88649707 0x6f25c3c57d10b5 0x884191409b8136 0xf3c1e689849713)) (q (w 0x2e2e39885f4930b 0xbe41bb88df1339 0x10024cec3d1079e 0x22c0c044018a0a) (w 0x2e362c488008303 0xc6222bc4570379 0x17c43b04b8f81ca 0x2e4639785f48ec3))))))) (q (q (q (q (q (q (w 0x3f44b3c9670949 0x2e56156822a9727 0x17d204dc5090135 0x242c24b472b8e56) (w 0x1b44451871a9217 0xf3425f8495109e 0x14c25cbc3cb079e 0x116425a453188ea)) (q (w 0x11f42e64b998966 0x2b0617c8ac09737 0x2e760f6807d02b9 0xf024cec99d1079) (w 0xb8c1e245198a32 0x2e862f78326973f 0x1b2a5d1c4c1149d 0xeac5604ba585f2))) (q (q (w 0x2d965b286dc9583 0x4ec1fcc3f9096d 0x2ea609d84b8974f 0x12ec2fcc6190bf1) (w 0x2eb61f385569757 0x53a5d7c61910a5 0xf344c14bb180da 0x13b44814983879e)) (q (w 0x2ed64c2884e9767 0x18525dbc1cd0a35 0x194c5c84bb991a2 0x2eee0e583c09723) (w 0xbdc2f882210651 0x33c5bf86cb102e 0xf3c2fa89530e52 0x160c42b83d10796)))) (q (q (q (w 0x240a5bfc5891002 0x123c0664bbd91a2 0x2efe09280ed0612 0xfe25e0c8eb078d) (w 0x14ec2ab43f9825e 0x2f161ce83be9787 0x21925e3c2f916dd 0x219430c8b1d0c02)) (q (w 0x2d945b14bc9963a 0x12ec42783cd079e 0x2f2441584c10efe 0xc5a5e4cb1d10ca) (w 0x237430b4bcb86ee 0x1b7c4ce8816979b 0x2e5c429499d9056 0x26764ce8bc9179f))) (q (q (w 0x2f4623e8089016d 0x3840a881df1079 0x1dfc56386d90caa 0x2f4e5e48853133a) (w 0xf040a885af11bd 0x17bc41e839d03be 0xf441e78bd3102e 0x195435c86d11056)) (q (w 0x26743bf8ac70db2 0x147a2d7cbc910a6 0x1bcc41e81df081e 0x1dfc2d78ac711ce) (w 0x16be5e48853133a 0x1542415c0850329 0x7641e0499d8a76 0x1d403d83c8958f))))) (q (q (q (q (w 0x16be2d78b848793 0x24fa5c2c48d0965 0x9dc1a383490616 0x216c400824b04ea) (w 0x16bc42f857d0b12 0x293443281311793 0xc341a34bd38b5e 0x216c400824b0792)) (q (w 0x4c45eac57d0b12 0x2f542d74bd78b5e 0x21945eb8bd297ab 0x214c5da8bd3949a) (w 0xf261e48b8c976b 0x2e361e783cd1725 0x2e0c45184fb0941 0xf345c688cf0f72))) (q (q (w 0x2ed45e9884f079e 0x7bc5578160919f 0x2ed41e584fb0f72 0x228c250872911ce) (w 0x2f4c42783cd0e4e 0xf22557c5f5079e 0x16bc4678aaf0246 0x233e12582748793)) (q (w 0xf261e48a4d10c9 0xf3c1e68b650949 0x16bc098884f01fa 0x17ec2dc8b44955f) (w 0x17b42608b4f10a6 0x2f225b2c53b0792 0x2abe4328aaf17aa 0x2f3a5b2cb8716ca)))) (q (q (q (w 0x2d944328b838982 0x1b7c06443c98792 0x15e45cb80c9879a 0xf2442b898510ca) (w 0xf261e48b80930b 0x16bc492c1311249 0x42014b65897e 0x12cc25a8459147a)) (q (w 0xcfc25f81310bb6 0xf244328b650b5e 0x12fc2ff8985109e 0x261442783c910ca) (w 0x12fc2d781311272 0x261442783c910ca 0xcfc5d18852867f 0xcfc1e48864867f))) (q (q (w 0xf261258346867f 0x24e6018803b02c5 0x255e027805112ad 0x32630080c9175d) (w 0x213c098893907d1 0x16bc526833f0192 0x2e0c52688570af2 0xcfe2dc85528193)) (q (w 0x261618285f10651 0xca2064c0c9155d 0x2abe2f8822101da 0x8aa5b2c1f502b9) (w 0x8844c24b818556 0x2e1e1bb83c09707 0x21825c6c8bb0671 0x218625b84b307fa)))))) (q (q (q (q (q (w 0x24161fe808f1209 0x2e4e26e8089032d 0x9da5cbc4bf1499 0x259a5d7c24705d2) (w 0xea449349678906 0xf41154bb5874a 0x2f3e29d873a9793 0x2f4e0f081d10ea5)) (q (w 0x18ba4c4c1df1311 0x1c0a5eac0d701ce 0x1e3400780150032 0x2f661af817e97af) (w 0x229408788bb066d 0xd5c1484bdb9146 0x2f7e5ec81b697bb 0x182a5f0c3810c15))) (q (q (w 0x130c0b04be386fe 0x86c17682728987 0x12f425b421b80f2 0x12425242738262) (w 0x1c9c35388a30672 0x2f2a5f2c1190e62 0x22720fec1fd0402 0x120c27685d5125e)) (q (w 0x29aa5f3c2030402 0x2fa63f881fb0bde 0x2fae34988c30da9 0x2ee25f6c7130b61) (w 0x1f925f7c4fb0746 0x3f45f44bf19756 0x2fa60a8814f019e 0x29225f9c8ef0a35)))) (q (q (q (w 0x2f9c07e88970722 0x29ba5fac1df09da 0x48c3738bf781ea 0x5b25fcc305025a) (w 0xd845414bf597ea 0x92c14886e70a7a 0x1fc40fd82190492 0x1f92541c5ef060a)) (q (w 0x3dc3734bf597ea 0x74c3d687930272 0x29ea5fdc0c10396 0x1eb43f08bfd8906) (w 0x3dc3738139027e 0x193a5ffc0c101fa 0x1e4c1be814b134a 0x3f40678bfb17fe))) (q (q (w 0x2ffe30c865897f7 0xa44063835b0d0d 0x8a429d824f0dce 0x1fa43f68a870686) (w 0xf042c385810722 0x1bc0a786530d6e 0x77c2f187f103f6 0xc9c1b48bff0fca)) (q (w 0x2fec2f789ab060a 0x1845f44c0181fa 0x24fc35a82770ca2 0xd0c1c883570782) (w 0x2fa61b483050fe2 0x1b9c196853d13e5 0x2fa402c82430496 0x30043e58b83043e))))) (q (q (q (q (w 0x2ffc3f281df03f6 0x2fec4d585ef064e 0x1f82196c7d7060a 0x253a39cc4bb0e72) (w 0x1cfc47b88ef1416 0x1ce43f2860b0e7a 0x1e4c0e983690bfe 0x29c43f8869d0fae)) (q (w 0x1ce619685ef03f6 0x24fc37382ab1501 0x1d541d780ef0522 0x74c0ed87ad0f26) (w 0x1fc40fd81c10396 0x282e1108a8293e7 0x118c29487230fc9 0x1ac1718b0a8a53))) (q (q (w 0x2d40c980b08e47 0x230c27986148163 0xf1430c86b10fca 0x15429480b105b2) (w 0x1d5407786e7009e 0x27cc2ff85fb0e46 0xc941a38a0b0f96 0x1ce419380cf09a2)) (q (w 0x1eb41c885ef060a 0x29c40fd8291075e 0x64e19688970fe2 0x1adc3f288ef0579) (w 0x1e4c1be83c10c32 0xa441d787ad0326 0x17ec3f881fb044e 0xc941a3839113e6)))) (q (q (q (w 0xc1439c832709a2 0xcb444b8a710bde 0x64c30c8bf48327 0xd1c50587cb0bf6) (w 0x1ce419384d1064a 0x225c53885ef060a 0x1dca0c9c7d7065a 0x22fa15ec193071e)) (q (w 0x237c53586d1019e 0x1f845f3848301fa 0x7ec10085ff097e 0x1dcc2f782030fe2) (w 0x64e15e87e50326 0x24a215ec1310969 0x924373432d827e 0x2e0c557834701ea))) (q (q (w 0x1b9a294c30517f2 0x1fa2391c12d0246 0x15dc3f647398aee 0x87c03d88cf0eab) (w 0x1fdc29487e90e46 0x92c3aa47238326 0x1fa41828723068e 0x14a60c987f70a52)) (q (w 0x284a391c5db0199 0x86411082910a7a 0xc863f881fb0642 0x1eb43eb81cb15f5) (w 0xe442948773075e 0x1fdc2f887388eab 0x2b3c0a847398326 0x74c03088cf8bea)))))))) (q (q (q (q (q (q (q (w 0xc9415187d704f2 0xc843aa82910e72 0x7ec06280ef0f26 0x33c29487730fe2) (w 0x92c3f6889714e2 0x64c3fb8305068e 0xa8c39c87428643 0x1e4c13c87550522)) (q (w 0x1b9c10f80f7005a 0x92412587ed0642 0x7ec1a38a71112e 0x9d20fdc3050fe2) (w 0x1f5a190c21f005a 0x4e43f087ad17de 0xd0419086e7027e 0xd0606081930fee))) (q (q (w 0x1f5c0e98b910295 0x16437380f70f26 0x3f406083410686 0x64c3fb830503f6) (w 0x7ee06785290ee6 0x7ec5c185830fd1 0x290a0fdc1930fee 0x16243e54341849e)) (q (w 0x64e0c987f703f6 0x7ee23f81f90169 0x245a294c95702c9 0x25da373c20103fe) (w 0x1ce610081ff16d2 0x12e23aac0731209 0x17f22b3c5eb0ace 0x265430945fd8bde)))) (q (q (q (w 0x7fc4bb839d0f27 0x1eb60c987d30402 0x181a3e5c43f07cd 0x77c373851f1406) (w 0xe7436f84bf0ee6 0x1a7c45687ad0b52 0x1f4c4bb86a511de 0x2fc40ff82010326)) (q (w 0x33c4f041ff8bde 0x7fe0ff87d68dcf 0x80c10084830d95 0x80e27686108403) (w 0x240a3b9c1450989 0x1f4c27682010e8e 0x1f5c0ff87e10326 0x1fda0ffcbff0fca))) (q (q (w 0x64c3e981ff0e72 0x11bc28f41938fae 0x8061238aa683ff 0x15bc39cc45b1439) (w 0x1f4e1d183c08f5b 0x182a3f0c4bb0c01 0x25a40fe47e58e82 0x1f5c0c987cf06ee)) (q (w 0x7f601e83e68327 0x14e2064c0c90efd 0xf44354453987a2 0x1aae1e886aa8d53) (w 0x32235dc3d10d75 0x17c431b477f92a2 0x1d5609d87548c6f 0x2cd23e7c1f71725))))) (q (q (q (q (w 0x73c4e347d78022 0x1fb60ec8afa8fd3 0x29223f8c1d5132d 0xc2455747f783aa) (w 0x15fc2c2887e920b 0x10f4220819a922f 0x255e2c48b3892a3 0x1aa24cbcabf1051)) (q (w 0xb141a7854f147e 0x181c30a8611053e 0x1b2c348874b06a6 0x227436e892f115a) (w 0x16bc18081110176 0x2ee0c98483065e 0xa7c162834f0a9d 0xd4c30386150c22))) (q (q (w 0x1b7449788ad0e96 0x18741f98119094a 0xcbc2d7863f0c82 0xd3c58346418326) (w 0xd4c3038615053e 0x1b7449788ad0e96 0xa7c2a746a98326 0x1d1c39b81ab0c0e)) (q (w 0xd3c1d486cb11be 0x13324e3c1930666 0xc5420b80e9030e 0x1d2c45686cb06a6) (w 0x1aac4e386150e8e 0x1aa425083ed07e2 0x43c4f3862b0c5e 0x190419785af0232)))) (q (q (q (w 0x18a427241878326 0x185414f834f0752 0x22b43a583530c0e 0x61c44e86dd125e) (w 0xf841ef84830176 0x237a05dc19307ba 0x444199862f0d56 0x128c30a83f307e2)) (q (w 0x16bc45188c30942 0x125a0c3c193065e 0x1cdc368860b0176 0x120c1ef83e1030e) (w 0xa7c3448aea8177 0xfb41f8834f0752 0x18440d586070c16 0x230c39f84a10c2a))) (q (q (w 0x125436889491146 0x2ee0c984830176 0xc720c3c2130635 0x228c5c643339286) (w 0x15e442244cd914a 0x1aa60878a468c83 0x9d24e3c10f0299 0x3ea4f9c0750492)) (q (w 0x129207dc0110012 0x79c0bf4a0387e2 0xce2505c1bd037e 0x1252509c1110602) (w 0x290e45688e7141e 0x64c30e863f01d1 0x291e07a8b308c7f 0x2a0e09280ed02c1)))))) (q (q (q (q (q (w 0x1c5a553c58310e9 0xf22557c1270242 0xbe44ba4abf8bba 0x3c00c872092eb) (w 0x18fa567c76b002a 0x2bee08781110232 0x2c1e23c84dd0a5d 0xb82585c37b0c15)) (q (w 0xabc5ee42e183b6 0x247c0cb819905a2 0x11408e42af8372 0x249a08ec337066a) (w 0x2cc60c984f509f2 0x11d623d8475001d 0x287a59ac1cb029d 0x64c51f4a1f8326))) (q (q (w 0x18760c9861c947f 0x1882003c193000d 0x64c43146218326 0x18be0c9862e90c7) (w 0x18aa4f3c19313cd 0x64c4ad462b8326 0x1a260c9868892b7 0x18a22a7c1930a9d)) (q (w 0x64c13e46298326 0x1f6e0c987da84fb 0x2c0208fc193023d 0x64c4934b018326) (w 0xc0e0c98302924f 0x2af2578c19315e1 0x64c54e4abd8326 0x2c6e0c98b1a953b)))) (q (q (q (w 0x2f525b4c1931769 0xe8c5dd41938326 0x2e461bb860a971b 0x219a5c9c3df0a99) (w 0x9025dac0eb01e2 0x256a33bc62b0cee 0x13cc2b44bbb8c56 0x2f5645983468ad3)) (q (w 0x17225eec53b10a9 0x2bf43a645b78b6e 0x7441d1856915fb 0x85431586708ad3) (w 0x256c32d81708ce3 0x5920b8c62b13ce 0x5438b465b80fa 0x2f9e43d8019001e))) (q (q (w 0x26da5f4c62f082d 0x8f42d683a90f26 0x123c09b84b28f27 0x2fc62cd892697df) (w 0x2fd613b802f04e1 0x2fe64308403096d 0xc5c18c80250ce1 0x13e41f684a08ce3)) (q (w 0x46e310811a97f7 0x300612683fd0ae1 0x16c231fc0b90c7d 0x90c4d74c03857e) (w 0x2e3a4d7c349068a 0xf745f44b8f86ea 0xbe40878336980b 0x18e447389e4980f))))) (q (q (q (q (w 0x154a4f2c7310e52 0x203a0fec55103fa 0x107c0fe4c098b12 0x2afa0fec5950b22) (w 0x14450e441f8262 0x15bc02e856c9817 0x303e2ca8593181b 0xc9c2f580c50d5d)) (q (w 0x165e2ca85970e86 0xd1a357c3fd1751 0x13b405d47438262 0x304611c89b69753) (w 0x28fa609ca3f0c25 0x3056309861509ee 0x53260bc5ed03f9 0x19540a64c1981c2))) (q (q (w 0x307608784cc9837 0x307e2ca85930ad9 0x2842610c10f094d 0x154a508c34b07d6) (w 0x2f242a84c23841a 0x3c40ae4bc98aa6 0x291602c8a44984b 0x21ec30c847f0b89)) (q (w 0x16542c88593168a 0x309c604888e984f 0xa16145828505ea 0xbd624a802715f5) (w 0x2bee02d80571379 0x20e25f4c44b17d1 0xb642b7824b123a 0x164c5a2888f050a)))) (q (q (q (w 0x1daa48ec84b0b2a 0x212c48e81e105e6 0x154a3b5c87b050a 0xa3c14588831202) (w 0x2152480c5950b22 0x1c9a42ac5950b26 0x3dc0bf48e191c2 0x6e42b680c307aa)) (q (w 0x3f40d383230f8e 0xf1419d83690382 0xecc1ce88e1178a 0x164c119824d04ce) (w 0x10a4147828b0fea 0xcbc14282d90b2a 0x1cc435386b91096 0x5fe2ca85930ade))) (q (q (w 0x212c16c8377077d 0x5fc39888250d72 0x5fe425839d0bea 0x293c133c4bb1439) (w 0x5fc4478c0f0ada 0x1dac2ca84250b26 0xe8c0e583c482ff 0xa3e42a88388517)) (q (w 0x15ba0bfc28502fe 0x10a62ca859300ba 0x5fc2738bbd1095 0x209417c88b48ed7) (w 0x223c2ff839d0bde 0x164c2b782330ed6 0x12ac273884b0b2a 0x10a450e828f02fe))))))) (q (q (q (q (q (q (w 0x5fe60f8285084a 0x1ca4142c3771349 0x212c212c5f5051f 0x1dae18283428853) (w 0x1fd644185f11201 0x222421488250aee 0x15e4444442982fe 0x305c441485582fe)) (q (w 0x10a6214888f10aa 0xefa42ac61910f5 0xddc1ce887b8152 0xca4079838c91c3) (w 0x17741a14901864a 0x5fc2c08888923b 0x249a0bfc429101e 0x30261b7842986f6))) (q (q (w 0x303e1c880fd0695 0x57a60bc1df0789 0x1c62593c4b5164e 0x1742014c1f8d12) (w 0x30a616c891a984f 0x171a615c9fd0f19 0x30b62c8859302fe 0x2d144448b491095)) (q (w 0x290443885930b2a 0x21c2618c5ef185f 0x13b406781c1167a 0x23bc28b871d0a3e) (w 0x30bc2fb860b0e7e 0x5fc61685c908c6 0x15a43e385910b26 0x30c4412884b06ee)))) (q (q (q (w 0x304a2fbcc2d10aa 0x2a1c2cb47c79552 0xe441ce8839060a 0x182c30783690f8e) (w 0x1ae44568b191186 0x147c37d86f30de2 0x222446a85c908c6 0x16442c98b4503be)) (q (w 0x212c0bf885f0b2a 0x30b442a85f70f1a 0x5fc0fe888282ff 0x212c2fb8c2a82ff) (w 0x20920bfc17f104a 0x212c0bf85ef13fa 0x25620bfc5f70f1a 0x286c1e341fd81c2))) (q (q (w 0x22dc45d87448b23 0xe7408789030b27 0x165e4ee89d88b2b 0x292c43045f78c0e) (w 0xc5a3a2c1ef0256 0x15c201478d841e 0x20e61ef84988f8f 0x52a42ac4ed1841)) (q (w 0x1fd4407485f8202 0x203e17d83168feb 0x21c627885ab0c21 0x220e07083df12b1) (w 0x1c22444c3df1605 0x1b3c23848b78c52 0x194310868c88e3 0x184a346c2e500d2))))) (q (q (q (q (w 0xb0c34446cf872e 0x153c11b89e69177 0x40c086862e846f 0x235602d8a1c8207) (w 0x2e1a50dc3c90805 0x9f433a4b3d83be 0xe5c4ad4b878482 0x120c5214c138742)) (q (w 0x16242c187f49843 0x20923fac17f111e 0x5fc44787f5084a 0x1134493417f9096) (w 0x209603d8c248feb 0xc5a425c11913cd 0x18e41df89b704ba 0x191a447c6b90d4e))) (q (q (w 0xf9a003c11d000e 0xc3451c46478062 0x2e7e0f08b9e9473 0x309617c83770631) (w 0x1bba615c0e713cd 0x1842616c0f701de 0x13e42508c2f88a2 0x30ce07780cc9863)) (q (w 0x1822227c44f185d 0x137455b4c2f8b3a 0xe445af4c3589b6 0x30e62418838986f) (w 0x53261dc39d0c25 0x102624c84a50812 0x2c844244c3d8906 0x30ba620c58b187f)))) (q (q (q (w 0xdbc3044c2f86f6 0x311612985709887 0x1852623c58f11bd 0x23c02f4c49874a) (w 0x312e341853880bf 0x153a407c371101d 0x1e421cac395073e 0xd45c0439f83de)) (q (w 0x82410383429703 0x2fe08880be989b 0xa42555c1111555 0x5fc37b429182fe) (w 0xcf60bf833c8def 0xc7a34ec17f0d39 0x5fc153431f82fe 0x24fe0bf893e854f))) (q (q (w 0x3a535c17f14d5 0x5fc00a400f82fe 0x660bf8018802b 0xaba23ac17f08e9) (w 0x5fc4d742af82fe 0x26be17f88de82ff 0x313e06480b90235 0x1c7a628c29f0b3d)) (q (w 0x4e41a44c53801e 0xe661cc895a98ab 0x1bfa1c1c6290705 0x1c0262bc00f0032) (w 0x31660078019002a 0x2f960c982f917c9 0x314e00c801518a5 0x316e10e85a30aa5)))))) (q (q (q (q (q (w 0x317610e85a30aa9 0x317e00780190dd9 0x49c04c8bdf0379 0x204c070877a97bf) (w 0x1dc407087b298c3 0x2f962418be498c7 0xc5c3388295077d 0x19c61be8796852b)) (q (w 0x31963c280e11039 0x1292633c1db0ea1 0x8141944c6987e6 0x3943bc4c6b8412) (w 0x31a2636c8a90ede 0xe7c3d14c6f8232 0x7b43a8439f9296 0x7cc3a9494b83ce))) (q (q (w 0x9da4a5c94b0f22 0x8845e14c7185e6 0x4b44994c738be2 0xba417782909267) (w 0x31de0f387b698eb 0x31a263cc1eb0f6d 0x8845024115822a 0xebc1484a058be2)) (q (w 0x39c6274c698762 0x31f62ee8a5498f7 0xaba4d0c9a10ef5 0x3dc38142af82e6) (w 0xc5a63fc76f01de 0xf221b9c3730422 0x5462f4c81861a 0x315e00a8c5698bf)))) (q (q (q (w 0x902641c3050791 0x284c5558c858582 0x40c2248416990f 0x37c28e8ab1042e) (w 0x40e1e684ed028e 0xd0a1e6c24b0685 0x49c0ae44498bce 0x4841574c8980ea)) (q (w 0x30161f08c04855f 0x322e09981390e2d 0x323606980df0c5d 0x251a157c017055d) (w 0x1aac36549478762 0x31a44f88290991f 0x324650a83be93e3 0x324e10483c90fdd))) (q (q (w 0x323a14dc29b0429 0x323e1f083df0c5e 0x183631683810c19 0x325609481ef02c1) (w 0x325e09c813310cd 0x1e3a64cc7ad0ae1 0x58264dc7ab01b6 0x128264ec1f50982)) (q (w 0x24bc477889d0206 0xa7c1c141038906 0x32860848a7a993f 0x17aa375c37d0dd5) (w 0x3e2651c3d907ae 0x32960608009025a 0x2fd250bc4ed142d 0x302c13b4ca785d2))))) (q (q (q (q (w 0xb4c22d829105de 0x179c1a488b30e76 0x1b52605c3470616 0x1b43b6415582aa) (w 0x165e2cb860a9953 0x32ae090812710cd 0x1cca656c5b50add 0x7840ff4caf89b6)) (q (w 0x5cc391832683ff 0x1cca391c30901de 0x15e44454cb18a12 0x13b45be889c9967) (w 0x30f265ac10f16fb 0x1cc55d4c3d925e 0x32de16481bc9577 0x154a090c1210dfd))) (q (q (w 0x1a7419147cb8f96 0x23a44ec4cb981e6 0x306e60d86e29977 0x2c9617f8b250c25) (w 0xc8c18382190521 0x32fe34e8cbd864e 0x2caa55dc2ed1575 0x241184cc1839a)) (q (w 0x9d413b82a11932 0x13bc6604cc38bb2 0x3306161861289df 0x53a33dc23b0cf5) (w 0x1374657465d8cba 0x33161658cac995f 0x2732663c24b1815 0x13e41f68903131e)))) (q (q (q (w 0x32461d08c90931f 0x15ca664c0650299 0x92c64c4ccb8b52 0x5fe634817e999b) (w 0x1efa090c1270241 0x23e444e4ccf94f6 0xf5247cc4ed0c16 0x120c4484cd1947a)) (q (w 0x250e4a18b8e9123 0x962412c1e71049 0x9e413a8b8f858e 0x2dde5bb874699a7) (w 0x22dc2cf4cd587b6 0xbe44a1862c916f 0x182c4628bb28c5b 0x299e533883a9287))) (q (q (w 0x330a66bc10f1431 0x17641258ccd14ba 0x285a661c9d70bf6 0x81c1384cd9821e) (w 0xfac6654cdb840a 0xe661c983989997 0x179c1858cad0521 0x287266ecc690696)) (q (w 0x32ec28b405780ae 0x1ce639c82ce9977 0x306e27d8c1b1139 0x211a602c3cb1809) (w 0x25c1484cdf8af2 0x338602c8570812f 0x338e403858510e9 0x22824cfc0cf133d)))))))))) (q (q (q (q (w 0x208a14dc6d30536 0x16044454ce5974a 0x33a62c1884c99cf 0x1e1a675c57d108d) (w 0x33be3c48ced8af6 0x33c643a857b10ed 0x154a679c1d30f45 0x332a150cbc90542)) (q (w 0x2bcc1484cf58466 0x33e62c0887699ef 0x1bda67dc2b30329 0x4a40b24cfd98d2) (w 0x340635983be99ff 0x1642681c2b7124d 0x1b6a2c8c06f03a6 0x341663482910616))) (q (q (w 0x124a683c3bb0a35 0xefa26ac0cb09aa 0x13541b348e391c6 0x2562343c30b0d0e) (w 0x1c4433495987b6 0x2fde1828bf69a13 0x218a090c1290241 0x32408d4863879e)) (q (w 0x18fe064863e8237 0x31ea05fc301017d 0x31ac65f4c7b81c2 0x97e12f8cbc997f) (w 0x1d1219ecc6b0679 0x445ef47458a0e 0x29ae6358a6a97bf 0x2c92001c003190d)))) (q (w 0x6ac50f4b25874a 0xf2e1e58c8e943f 0x2aea05fc48b017d 0xe044d24abb83d2) (w 0x18d7 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1121523314164293729),(1,93702598165064096694992915),(3,421964425521710937570674693505602948218884),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,7674638256168252850309),(43,117661570228367),(47,59847953106111429574983815),(49,10330424401798990340103),(75,6862963503626974257287),(77,68009715161149554038136982),(84,2629692),(88,62870636581021727692275848),(93,6308945975),(94,10404368998033204142103),(95,15827698258648691277843),(100,548888),(125,98966516703367),(127,1261025489930362899),(129,129661205300313452152299541),(138,1540278906819698695),(139,5838921759),(141,16321605477540953080250372),(142,6288235297788053268561628361850898),(143,212945636025492529259076435972),(144,716156463525953590),(170,391858252256124959),(181,10404224882845128286229),(182,8412530502476195242009),(184,1753254225954763819422961832527388271059811970501207703556),(191,6752283043033209102486),(192,4462669916623847844076646281920645),(195,11363649242107861958661),(201,1842008535035191302),(206,7564052382712138514580),(212,3578916065873425023001),(213,25636462686),(214,67405731727066671241920652),(216,14020966683638172590112),(227,12950091770787864870978),(253,8301827550826086908040),(254,1878038432035807257),(255,193520556580881),(256,127006881996969),(257,210014103674967),(266,10773348923201055662084),(267,1585320401457225760),(269,779215655408902277),(274,12685050012),(277,810742502202318980),(278,19647332212727234408218646),(279,1026918033095172228),(280,1026919682631049348),(283,17613609726801645310645872814238875652),(288,10847144907794660253702),(298,819750800968704134),(299,1035923583082487942),(300,1035927981531652230),(303,9002857884217687482516),(304,1396151622304178214),(307,9187491977934352736390),(309,1261096408027660296),(313,8302034750497363517593),(317,11275116608),(318,1769972931565568044),(322,27984928821),(324,12819284126),(325,1441187618107940889),(327,25300574261),(328,102266259734690),(330,3568538476257635046128936893837132156448686086),(333,762659319474222659128772468740),(336,73753182891143742128267432),(339,1153052361793077452),(343,549711874266461908909560070291),(349,1396146124343336982),(350,7969961829224420925593),(359,8523413684433464918150),(368,11806208974138261053457),(378,6896234691593818120354094314086421),(385,262462330902642123870004674578),(392,14966907031),(399,68009604521225754697244822),(400,815244452427899013),(401,103366241058964),(406,968374537145360519),(409,1535760461839237140),(414,9002835366218543841428),(415,9482725463602797232292),(416,1071983720276615343),(425,3113067),(426,15495544278082228994074),(430,459420494144782389),(433,1099002567986733211),(434,53199193175658590463164552),(441,11363649248705133297709),(449,262462633392378466706752110620),(452,103915929829531),(453,1099004218328064164),(455,136904298635417),(458,14610298723676822274079),(460,14905446628856175190060),(463,725163659088871452),(467,210013029621791),(474,7969961814378463568020),(476,23019241534),(484,1040432131183288470),(485,126034280199949234162778118),(486,1040435979809603753),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(499,13691822212),(500,15302434948),(508,8191327264457945718919),(511,126458200178887),(512,68010194893611054185111712),(513,126457663250566),(516,846853755896435891037435772948),(518,8523395679381877997718),(523,15053020595190753755202),(525,923326993851793540),(527,9039945045841385169049),(528,932334193106534532),(530,8120705077),(531,986377388634980484),(532,2150158270771006118245676865765422),(533,119860593524899),(539,85836574302007384460206100),(548,124807321936038),(551,25636233287),(554,45084540674077),(555,67103094659984316997820566),(568,262472305868950137102397882384),(570,1013429776952729733),(585,119861130453138),(609,74961665921310322167300244),(614,15237433991081509568534),(616,1121499673590669445),(617,113260906021007),(618,14363025563),(624,15034196124),(626,1747456585514975276),(629,1585320401255530527),(631,3579060208549291565078),(650,756695457309204614),(652,19647332235249081641074710),(657,8302003222551192674454),(660,65289927183388373549236359),(664,77379554490087314904318097),(668,222108194734179),(670,15436906723),(674,98967321116697),(679,1783483730447679532),(682,129757741613220),(684,131401304367238),(691,5071206587893929989214439466221718),(692,53330676514847),(712,19647258394221893283684372),(713,14130629346659406372886),(714,423386198091161625),(715,6778667068),(719,1639370194458083372),(723,130307430383788),(727,1491011),(728,1648378493358686254),(731,8707899145068238733486),(741,3113197),(746,235302065684530),(753,1098977826827509908),(763,7248584786),(764,136905574064344),(766,1153058408234393753),(770,16846110906),(774,59379131260957),(775,1711543784623677472),(782,1751936540138848260),(783,2029313002488157380616),(784,1769950938648330244),(785,67101286662874168734933134),(786,1441249191900200992),(787,11806208974137992675345),(788,1751958533056086060),(789,1823994134176776196),(790,369330907263705117),(791,1842008532686258180),(792,7748447747163028619411),(793,3416172),(794,14610298737421724516418),(795,1031424932129906845),(796,3547445),(797,227055459901495),(798,15237289861050295271450),(799,15717068780757343856017412),(800,15301664832),(801,3350805),(803,13691822217),(804,3318039),(805,3350807),(808,3449113),(809,3514649),(810,3547417),(811,3186971),(812,17181909173),(813,7969754636150751019153),(814,19647332181193240051105800),(815,3318043),(816,3547421),(817,3547423),(820,3318049),(822,3219749),(823,3252517),(824,756690503667785768),(825,3186983),(827,252559716987521837668862312452),(828,3350823),(829,15237289858300710666247),(830,3481897),(831,3547433),(832,14352044320389790793794),(833,14942340130748496445506),(834,7248175124),(835,619043772456578825932416442551),(836,1842030525603495980),(838,1338760365869130634451910846971913),(840,1878052727767580698),(842,2398346975800010735636),(843,436900846404632596),(845,3375212),(846,851279847053607069),(848,15302197312),(851,3547447),(852,463918594066161684),(853,224307217989731),(854,9150553435095270719608),(855,8523395679382683246727),(860,3547457),(861,216060880781411),(864,1387137825643986969),(865,3514697),(866,3318111),(867,1400667318371532822),(868,247727118711250969),(869,229254751731762),(870,237501088940082),(871,210014103412795),(873,1387138925356941337),(874,210012559908895),(875,92919739514929),(877,855784546461016217),(879,16711876789),(880,53332622712861),(882,125354526449688),(883,1099004218327728277),(884,80273342496875),(885,45084339052564),(886,756685010740740136),(887,1026900988382969956),(891,1040435979809554582),(892,80273342496832),(894,963850593599782998),(895,819735405523927094),(896,1035908187637710950),(897,684627416702812184),(898,3416421),(899,3449189),(901,434205),(906,1783486482179801134),(907,1008886589873487968),(909,188022998622278),(910,4026966036),(911,810728206269186100),(912,657604719426961424),(913,6936791010669057196179),(914,1026915284316102793),(917,991292),(918,77379554476576516559077533),(921,1117012568181407864),(922,9150409303414520447096),(924,72241841135667322746634374),(925,1040455772025577641),(929,968374537145335961),(930,69823768090473732022460569),(938,8523364128893101547655),(939,1031423831812833428),(944,1031423831812767891),(949,104465887043750),(953,123159866687513),(959,8120721461),(960,544971293200973856),(966,11363649245956354228265),(969,56628540252207),(975,1035926876180766772),(982,8523413693230698774662),(989,711649014467035166),(995,126457663250575),(997,9003042556542964760708),(999,8301958157414907936913),(1001,1441187618913255455),(1003,1035946675980648595),(1005,119998505593084561080893444),(1007,9002835366219214913669),(1008,140754200305879),(1010,3539004),(1012,1441187618040832017),(1014,53330676531229),(1016,436893148883689497),(1017,125354929758238),(1018,2251609936497483573855380341899308),(1019,436900845062430745),(1025,125356540370998),(1031,169328750534692),(1036,98966516015165),(1042,6235715655576512020613),(1045,56825417187140972093513861),(1046,63777589254200074196631684),(1052,186923755388948),(1055,125356406153268),(1061,119989097627488584571437060),(1064,6752319063033396625460),(1066,12618009843414642122777),(1068,532369531816794499237045960839),(1070,25637543998),(1071,10330424396850718212115),(1072,69823657410009289765077124),(1073,3911083585281550499844),(1075,1116972980930379896),(1080,210013633912911),(1085,35738289143856),(1089,1878056573977665561),(1092,22817841243),(1095,1072075721353374567144484126761),(1096,56631627595863),(1097,2892057),(1098,99517413433477),(1099,104465887043734),(1100,846776247090651269),(1101,210013029589023),(1102,188022797295638),(1103,6383316631413488566420),(1104,1387141674270367769),(1105,3383639),(1106,3383607),(1107,60479649857568),(1108,98966515687445),(1109,210013230915615),(1110,3416445),(1111,53332622671904),(1112,59380138229792),(1113,130857387319462),(1114,423372453524684838),(1115,32947139744644019507281964),(1116,5838905373),(1117,15089936610131060293671),(1118,1396149973036736534),(1119,22817726484),(1120,2398324448454548594696),(1121,3383679),(1122,3137917),(1123,47833118375967),(1124,7674633752569565028492),(1125,689133764974657566),(1126,227056533880894),(1127,544953148775759880),(1128,3137657),(1129,1099008066954502308),(1130,117661570228375),(1131,6510092319),(1132,14094285368045203537982),(1133,3137889),(1134,1724931989905735712),(1135,227055728476210),(1136,35737819324464),(1137,423374103261970480),(1138,3121461),(1139,3416405),(1140,2892117),(1141,2629753),(1142,29319919505397767626555414),(1143,3514721),(1144,176478126473248),(1145,19647332235247982129479712),(1146,1878030185027371028),(1147,3449173),(1148,53332152909846),(1149,436893148883714068),(1150,2891897),(1151,436893148682387487),(1152,73751338000537200243277977),(1153,210013029670967),(1154,1031423831812808851),(1155,3137857),(1156,544965795038658580),(1157,8120844308),(1158,544971293200875552),(1159,1026943868463800416),(1160,3219739),(1161,391848904930623519),(1162,113260906135695),(1163,126459139006505),(1164,92368640614409),(1165,1441187618577842208),(1166,134702926586022),(1167,67101249760377172994998414),(1168,1387138925356941332),(1169,16711876787),(1170,9187451444437120901273),(1171,262470492037476332793191841836),(1172,824256599686299783),(1173,1098981675319402643),(1174,100617260548159),(1175,3514711),(1176,1103500670391599254),(1177,855784545856987271),(1178,59848580340445931772117127),(1179,134702456684694),(1180,972885831676248197),(1181,9150310226421875671070),(1182,1098981675453816980),(1183,105015844151461),(1184,3416373),(1185,436896996973314103),(1186,1071983718196240553),(1187,824254950418931862),(1188,3514709),(1189,725163654659670032),(1190,3449209),(1191,186921540362265),(1192,7564052382712339865754),(1193,66526292508692),(1194,8302007728899599098006),(1195,15436415097),(1196,1878109350535798804),(1197,1819512527466643500),(1198,1040428282288341127),(1199,10939973686),(1200,2398346975799809458208),(1201,3557179421),(1202,29140413816857),(1203,66526292525078),(1204,2531388),(1205,32988905898004),(1206,35738154885152),(1207,25503309884),(1208,8523404687681248616600),(1209,292766964819312678),(1210,35737819324454),(1211,1396151622304153638),(1212,810734800855375924),(1213,35738289143840),(1214,7969754636151019479173),(1215,9003029041896664555698),(1216,32988906012708),(1217,188022998622275),(1218,1031424932129833108),(1219,9002871395016837922964),(1220,711652310518341665),(1221,274854729019115366590001463342),(1222,3449175),(1223,47834057941047),(1224,3449161),(1225,3449143),(1226,3137847),(1227,968356937307963422),(1228,154487893917728),(1229,67103352927916547201744948),(1230,1099008066954502340),(1231,186930198388818),(1232,819740904289386517),(1233,186922815430681),(1234,3416124),(1235,53331683147808),(1236,1387141674270367780),(1237,1121496924677243028),(1238,53332152991764),(1239,1860040527677186103),(1240,360326457660178440),(1241,792726454156796037),(1242,85768416796697),(1243,1396149973036736550),(1244,16712106209),(1245,23690199102),(1246,67102098387169056237207694),(1247,77682671420237203461447816),(1248,53332152991809),(1249,140753461969005),(1250,92369178107928),(1251,10330568524683177787400),(1252,3579091724402914983968),(1253,15301386304),(1254,188022797295686),(1255,486424498045157408),(1256,1121526064957112516),(1257,117659019288662),(1258,22817841172),(1259,17181909221),(1260,22817841234),(1261,2793753),(1262,3121493),(1263,12819210398),(1264,1099004218327728148),(1265,15301345321),(1266,207261498900500),(1267,1787965337157812228),(1268,117658348167263),(1269,125356405588009),(1270,125356406538292),(1271,127008962560166),(1272,4503148070659668846165739286274198),(1273,824251651548455047),(1274,9003029041897000100018),(1275,22818234436),(1276,125356405727284),(1277,4362510356),(1278,4362510361),(1279,8302007728900404797638),(1280,130855843790957),(1281,1540287703248683030),(1282,1031427681043259561),(1283,1711567976228552748),(1284,972895730301067411),(1285,4503234731298638596562915014361230),(1286,125356539945014),(1287,25501999173),(1288,846811137941312940441556729943),(1289,1396163716931960851),(1290,25635987503),(1291,53332152598548),(1292,369312763308326932),(1293,62267022338551338585211014),(1294,117661570228358),(1295,14093771891158370754604),(1296,1396146124611698710),(1297,1540278906014556182),(1298,1445673074249875464),(1299,1261030437799796758),(1300,134702926586006),(1301,10330415389651463372805),(1302,117661570228391),(1303,62870636653085369849487502),(1304,7674624745369370738828),(1305,125354794885148),(1306,125358687567913),(1307,963862685744357416),(1308,63475357754257671850197139),(1309,1040423327438913576),(1310,109413689344135),(1311,33551491928950896100589612),(1312,136905573982361),(1313,27985068109),(1314,972869339471618183),(1315,7969808679346279424133),(1316,53332622688288),(1317,972865490711134341),(1318,16711983320),(1319,16711950552),(1320,100617259835415),(1321,1040435979809603759),(1322,75564874335441879278280861),(1323,210562785665046),(1324,103366240837765),(1325,127008760520775),(1326,127008760733831),(1327,27918188606),(1328,124807187701924),(1329,124806717800596),(1330,1040432131183132807),(1331,1116992773750194263),(1332,67102393539577835217404049),(1333,1098978926540275860),(1334,103915594285212),(1335,1031423832416747653),(1336,100617462079638),(1337,9003029036947452944562),(1338,8191178623676855869590),(1339,8301827554674377588872),(1340,66497856797758229383905413),(1341,391858251920302102),(1342,614073573487179781710100971585),(1343,71939277558301698171330705),(1344,6494006103054195196039),(1345,7969961813278951940243),(1346,85772108734599),(1347,104465887043719),(1348,130857387729094),(1349,544971292261220383),(1350,819740898450972726),(1351,1035913683047817277),(1352,210012559884319),(1353,1121499673590669476),(1354,306262368525139988),(1355,306262368525123592),(1356,436886549196644360),(1357,968378385771700383),(1358,14647012062339038109700),(1359,210013231210558),(1360,7932901679850289528979),(1361,968373436358566035),(1362,93694038664124370534998037),(1363,125359358943328),(1364,53332421361696),(1365,1396163717401862163),(1366,1396149973036507155),(1367,8264857501485405077600),(1368,193520556793888),(1369,2287643980713756401684),(1370,9150589481488032718968),(1371,119860593524800),(1372,62870636594536924620849285),(1373,6383334645262242160775),(1374,119996218070693340481052697),(1375,1103508914581086358),(1376,1396146124611641369),(1377,3137817),(1378,25502244924),(1379,11806353092076257116189),(1380,210013029539887),(1381,25501900859),(1382,1261030437799796741),(1383,981897982155816976),(1384,210013029670971),(1385,1441255788969967648),(1386,1720568578212225056),(1387,175926223003680),(1388,108312969494662),(1389,1441187618846146591),(1390,7932955736241568268447),(1391,210013231112254),(1392,11806208967541325561887),(1393,7637744768021773295756),(1394,1040449725315408017),(1395,25502031949),(1396,269902968788186869195566759980),(1397,1837529677708247086),(1398,75264635322568359554629783),(1399,1477290084553752584),(1400,14905446628855839596585),(1401,127008761110703),(1402,981902380337037398),(1403,3113149),(1404,136354743648297),(1405,67102725612504056029503623),(1406,1724914395572043808),(1407,423374103261970464),(1408,63472786966907651102848931733105393708),(1409,22817759300),(1410,9150553435095270621214),(1411,9445746397714998100125),(1412,1445738495661514760),(1413,25501900845),(1414,14942340134597927993410),(1415,125356539822121),(1416,53330340741151),(1417,14610298741271156064322),(1418,27716862014),(1419,25502195789),(1420,27985223757),(1421,3456759802610970293228846808983953707041439748),(1422,991299),(1423,186923754921989),(1424,208914457567285),(1425,549707643026093256057979797638),(1426,495449840583925815),(1427,4665489063924366846413394807013524),(1428,125907840303268),(1429,3579091736498884837398),(1430,8191327264458147291289),(1431,3137596),(1432,262472003526792244406432153644),(1433,75264155563089663045582945),(1434,10330469432297236119560),(1435,972864940955279495),(1436,126455112474664),(1437,972865490711117959),(1438,11806353092076257058841),(1439,1008898681883779112),(1440,1099004218327867565),(1441,6198813158030546354216),(1442,1121527164602957921),(1443,824256600089026713),(1444,56631359103041),(1445,8486258931975944937512),(1446,5903665252851260727429),(1447,1121526065091354820),(1448,52896666541324006669254792),(1449,6752265023136403062824),(1450,6678478045741919027240),(1451,186923754954777),(1452,1121527164602982497),(1453,10810269458237556883522),(1454,1031423832416821381),(1455,8121073726),(1456,186923352809492),(1457,12617964804669589348377),(1458,8301741982433502462088),(1459,3088695),(1460,262470492037476332793527459884),(1461,9224493560170953719986),(1462,1387141674270367764),(1463,1396151622304153622),(1464,436886549196644374),(1465,35737819144221),(1466,9187491980684071469216),(1467,25703366724),(1468,1585320400517308441),(1469,11806208971389683367967),(1470,436896996973273110),(1471,66526292500535),(1472,98967322140813),(1473,1031424932129874068),(1474,999919528296767638),(1475,262474118076930293647676858374),(1476,1031427680908943508),(1477,3539065),(1478,1441187618913247257),(1479,1035927981732978822),(1480,25501900853),(1481,1603340847750594596),(1482,1067452079008948356),(1483,136904567349401),(1484,972895731106570390),(1485,1153051260737683601),(1486,6235715653377287422097),(1487,11806353092076256960529),(1488,1121499673456427156),(1489,16711950489),(1490,1878054926186635317),(1491,8191327264457945768071),(1492,6510272567),(1493,136905574064343),(1494,9003042556543434522756),(1495,127005338443912),(1496,1261025489527685137),(1497,1720428389808480311),(1498,9150292209824074612856),(1499,1585320401456848921),(1500,8120942654),(1501,262463237744553761983627837444),(1502,66526762246199),(1503,968373436022988947),(1504,544971293066657824),(1505,1099005318040944804),(1506,1441187618913443888),(1507,1396151622304178198),(1508,73753182891143742128226472),(1509,1387144422915194916),(1510,4058720597062372016160),(1511,1040457421293019305),(1512,7563957791726800871560),(1513,711647912471830561),(1514,1071983717189468310),(1515,981897982155882520),(1516,981889732597473426),(1517,15237433991081979469849),(1518,1071983720276615337),(1519,549711271537550549223010934919),(1520,25501802525),(1521,25501802541),(1522,123626574292476865271996437),(1523,1008926177124515936),(1524,2150170653798360943369593620054020),(1525,169880385495071),(1526,1765472083670319150),(1527,999917878961954963),(1528,2211045120615058287348242096439340),(1529,235851754487840),(1530,96768366002309),(1531,1031424932129742981),(1532,549710667369995814319500083332),(1533,188022327492687),(1534,47833118138390),(1535,16711950517),(1536,1040455773166313607),(1537,1648378493358686257),(1538,3911115110478472429574),(1539,11437373172956055117849),(1540,262470492037476332793661726766),(1541,69823362113460034210119830),(1542,130857387704455),(1543,824256599484260375),(1544,11437445230550093045801),(1545,1819512527936544812),(1546,945817322658087977592191025183),(1547,11806353092076257017881),(1548,1261037034399776776),(1549,3209873094159282372616),(1550,15237433991081509568537),(1551,1652879341253935148),(1552,27985109069),(1553,1099008066820259877),(1554,1387144423049437204),(1555,126457663250599),(1556,1441249191900143648),(1557,14647012061239258005510),(1558,8412530535465772695652),(1559,208913987805229),(1560,1720563079983022159),(1561,63475284052849770200481939),(1562,1013431426018943040),(1563,12818784366),(1564,186923755429908),(1565,210014103412791),(1566,129669839200694827579785236),(1567,208914457911349),(1568,25502244917),(1569,208914457567291),(1570,1040455772025577607),(1571,227056332455986),(1572,210013029621815),(1573,262474119626695511910847709250),(1574,12752183459),(1575,16321605477540953281576964),(1576,1639370194458083389),(1577,981897982156111924),(1578,855784545655709831),(1579,981897982156128310),(1580,1035947774888738918),(1581,1099004218327802025),(1582,125907236135081),(1583,981897982156013608),(1584,819754098428919829),(1585,810734804546076693),(1586,1008905282778824725),(1587,5756032705080064180249),(1588,860288145685758111),(1589,27984830493),(1590,98966516727829),(1591,1540278906819895303),(1592,92919873806472),(1593,1040457421158785193),(1594,102266461036706),(1595,725165861937610782),(1596,1013398437381013534),(1597,1992487067235100303366),(1598,75566903486297736943493277),(1599,6678405983748827086872),(1600,1040432130579153043),(1601,1040432131384615062),(1602,10847144917140509089798),(1604,6235720160275651002503),(1605,8264965591174996852832),(1606,1842008533156143110),(1608,1720550983878541359),(1609,824251651481321574),(1610,8302007711304795758740),(1611,9150409306713055330424),(1612,1040455773099180166),(1613,1116978479696379925),(1614,9187491944945446731924),(1615,269902967459890680502558244892),(1616,391858251920302105),(1617,75566866538752097593114756),(1618,824244503850426503),(1619,96218610188421),(1620,1116971880478351369),(1621,9150301217023463555192),(1622,127008761045158),(1623,9150598491985956544632),(1624,74961702855362755492569208),(1625,136354877866085),(1626,436896996973273113),(1627,67101913924231918769062030),(1628,6678505071188846551193),(1629,454916894987272272),(1631,9002826355171669549204),(1632,210010882039847),(1633,77380439974334148487053481),(1634,127008761176239),(1635,8523359632990726799510),(1636,1261021641035644935),(1637,127004733988935),(1638,8523413693229625057414),(1639,67705675501939924488691734),(1640,7342628397935618048132),(1641,8486322021958314688646),(1642,25704308818),(1643,3210102794233623814164),(1644,436896996301938708),(1645,11812544675),(1646,69822218365786218780942486),(1647,15435866176),(1648,1040455772025315463),(1649,1026943871618064480),(1650,15385395264237142163511),(1651,136354877866025),(1652,16643825728),(1653,15436030016),(1654,1026904284836732952),(1655,1035953268821663768),(1656,1035953273653952553),(1657,8264843959344669401113),(1658,127001042673703),(1659,8523413677836462293154),(1660,126458870366249),(1661,71635791567149200395419796),(1662,8523220015354494574742),(1663,7969817686545936883848),(1664,1873533183275270192),(1665,433311053604868139712348897324),(1666,6752292051881731285145),(1667,12986944728736788373565),(1668,74959046177398833338679416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2675448,get4 s2675448 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2675448 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f7a3a2c4bd0e89 0x3ac1574bdf8846 0x13be08484ee855f 0x20d2643c06f138d) (w 0x15e43c34c8f8b02 0x342e2c08788997b 0x1552686cc050931 0x1b40a84d0f87ce)) (q (w 0x140c6584d1183b6 0x331c22d88d49963 0x27c246acbdd179e 0x2212534cc6914d2) (w 0x5dc0dc4d138af2 0x345e5da81609a2b 0x1dba52dca5b0c2d 0x197268cc1d903be))) (q (q (w 0x21da035c06b03b6 0x1dc0af465d8af2 0x34760f5852e9a37 0x207a65bccb71379) (w 0x15e443a4d1f8af2 0x1ec42c287c09a43 0x20242bb880a9a47 0x15fc43b4917922e)) (q (w 0x16143d24d25900e 0x16242c188089a4f 0x34ae21c83e69a53 0x2f22696c5e70689) (w 0xaa629d88d30552 0xe8c27d8a5b0941 0x243e487887694b7 0x21fa697c0fd198d)))) (q (q (q (w 0x15742504d318afa 0x34d62be88209a67 0x32fa69bc57d1069 0x160c3774d3981e6) (w 0x34c62c18d309a77 0x1faa69ec5830f0d 0x161c43a4d3f8b06 0x1dda6a1c8071a83)) (q (w 0x2b5450f4d458dca 0x224e449814a9a8f 0x35261048207068d 0x1fea6a5c2f70695) (w 0x352467e4d4d8b12 0x6bc23a80ae99fb 0x324c6054d4f82ee 0x1cea605c24b0ab6))) (q (q (w 0xa42649cccd00b6 0x16a43084d518592 0xfac37885731186 0x23b627688ed0a3a) (w 0x28426a9c8fd0a35 0xe442d485731166 0x228c27686150c22 0xf5439d4a119186)) (q (w 0x7ac6a74d5587b2 0xde44ad4d4f810a 0x24440b74d5786da 0x11242ba416f8996) (w 0x18541f585a90722 0x228c46184a70c22 0x68c0c2816e8893 0x122c05f86750946))))) (q (q (q (q (w 0x1a41a786770482 0x52c5b682c100ca 0x228c6038339138e 0x1cbc35386550c72) (w 0xbe42fa87310e4e 0x2fe087832f0b5e 0x128c1d4848b0ced 0x16bc4518bdb099a)) (q (w 0x129a0b7c10f065e 0x31e43ce42c18092 0x1e5c2c487aa8917 0x1f6c22887149223) (w 0x1852228c4a70c22 0x114438ac611058a 0x1334160816e88a3 0x11420b7c8a3021e))) (q (q (w 0x2ec2160c8a31186 0x1224251445183b6 0x48c640448989ea 0x1f6e04780ae899b) (w 0x1d724e3c68915d5 0x3645b64aeb88de 0x2ec62c1884481b3 0xf5a5edc2ff1775)) (q (w 0xe944ad442b8856 0x11a423284169903 0x356e234851e9ab3 0x35761d082db0789) (w 0xa421acc3590369 0x1c40ae42eb85d6 0xde416f83c69abf 0x184416285b086f3)))) (q (q (q (w 0x1e440948b9c9ac3 0x212a6b1c79b0ea2 0x15dc42241118222 0x160c3d2484b908e) (w 0x359e2be87889acb 0x1ec26b4c5ad0c25 0x7c42974d6b98d2 0x35be22e81ba9adb)) (q (w 0x28b62b68a2d0add 0x1daa6b8ca5d02bd 0x1904423476b8496 0x35d62c087fa9ae7) (w 0x1a2e17286290d15 0x1d4208dc3f30235 0x201a6bbc1d903c2 0xe743fe4d798b0e))) (q (q (w 0x9f41b583169af7 0x90433b86750426 0x2aac19b811906e6 0xbe43538639136e) (w 0xb9c1b2826e8233 0x34042821f1972 0x137a109c07d03e6 0x10ec2928241899e)) (q (w 0xb9e05b819f032a 0x273a1b2c1f70a5d 0x24c42ff436b86ee 0x1624406443b897e) (w 0x149609883490496 0x309c211845d1415 0x21e427987c50a4a 0x139c25984b9097a)))))) (q (q (q (q (q (w 0xc2c18685e90692 0x6aa292c131068a 0x163461b852511a2 0x12fc4924525906e) (w 0x1b7c61f88228bd3 0x162c30b8747115a 0x17a41c884bf0b1a 0x12cc2ed85fe8bd3)) (q (w 0x12fc09885e909ce 0x17a4292888c8bd3 0x16cc5444525906e 0x19d625d8a4e8bd3) (w 0x17d439488ad06a5 0x24964378675111a 0xdae0e583a306d5 0xe443e2813d0689))) (q (q (w 0x16340d5861309e6 0x6ac461869a8357 0x21bc43c83050b16 0x208c4fe88488357) (w 0x24c6070814a8d37 0x1e2c49281ab0d35 0x6ae41b886f0a4a 0x14961be81d912d9)) (q (w 0x2c8211bc235046d 0x115c295469b8b32 0x4c41a544578a12 0x12d42868402924b) (w 0x28f450e44038966 0x15c41a385b3095a 0x175c63e4a0b8ade 0x15b402e8254987f)))) (q (q (q (w 0x252461e4c7d8ade 0x15e44354c3d8ca6 0x160c4354d7d90da 0x36065d188729aff) (w 0x1d4a1d9c2d30765 0x1d7a6c1c1db0396 0x7266c187b70392 0x9da6a6cd4d104d)) (q (w 0x20126c2cbf500fe 0xaac5e44d878b12 0x17942ba42ab8aa6 0x141429845758962) (w 0x44e08989e68a63 0x37c0a880230935 0x1bcc47386fb0caa 0x3661c080d89b13))) (q (q (w 0xe063088ccb0941 0x332e0a7801f0295 0x362e1bd836f1661 0x218a46cc5e111b1) (w 0x126c24b80410046 0x10a2020c14b02a2 0x10a645689a51596 0x24342fa8b670575)) (q (w 0xbfc0218bba8577 0xcdc19d8ccb029e 0x1a9c55686550576 0x285215dc5f50e62) (w 0xf5c25848d191a2 0xb4c5ea4b6787aa 0x1bde13f824f0dee 0x15a2000c001126d))))) (q (q (q (q (w 0x1964661493786ee 0x330e273861097ab 0x36365fa82ef18d1 0xc74106869b0aa9) (w 0x10e42db469b86ee 0x1ec6aa45b78832 0x1334125827513e6 0x27ce2418a18899b)) (q (w 0x363e103820b0ae1 0x17b42ab8b9513a1 0xa042f78900972b 0xa0614682050412) (w 0x1f9a2bdc57b0ddd 0xddc3dd85690cea 0x1be425f86df0e3e 0x2406009800d002e))) (q (q (w 0x11405c80250ced 0x26a418c825d0572 0x1a9c31c83bf178e 0x25d442e874d0d72) (w 0xddc3ee839d05f2 0x82c10387ef0ade 0xae616c88e084bb 0x25d411c87cd19b6)) (q (w 0x2404095895f04ba 0x5c37c86df0e3e 0x8e625f8013001a 0x31346a48121076d) (w 0x4c00680170dfe 0x1fba090c28d050e 0x82c10385791932 0x97600987f90472)))) (q (q (q (w 0x81c00987ad13dd 0x8fc14a42878416 0x18e41308aab1822 0x18243a086b90d4e) (w 0x1c04090839d05f2 0x154c2cc8377050e 0x81412e87eb0bda 0x1f8c37c87dd0416)) (q (w 0x1fe4140871f0472 0x1dd400b800d0026 0x24941ce86fe8243 0x3410480170722) (w 0x2d7a104c2070026 0x81c105856f0b52 0x3262104c7ef0412 0x82410582070026))) (q (q (w 0x4c00687ef0df2 0x71c27f4209802e 0x1dd42be8208838f 0x39c00341218242) (w 0x30aa003c2f901ae 0x121c24b420981ae 0x6da12ec0d70473 0x98625b8b2308ba)) (q (w 0x82e10582050715 0x184a140c4230c09 0x18cc3944287874a 0x4f4534428d8bea) (w 0x12f40958954852b 0xcdc0328bda8717 0x264c0a78ccb155a 0x37c31547758ca2))))))) (q (q (q (q (q (q (w 0x161c37747ad81a6 0x14240f78bde8fbb 0x1fbe0e789128fd7 0x1bf2470c5e51689) (w 0x1bf2480c0ed01ea 0x2d92489c123025a 0x1ec37e492581e6 0x784313495580ea)) (q (w 0xb8c0e783c68c4f 0x2576039895c878f 0x15424afc3f70bd1 0x142c5c249938b42) (w 0x23ce1bb88f296cb 0x189e23788f10c4d 0x23c60328045029d 0x27fa5edcce1059d))) (q (q (w 0x79c15749ff87ee 0x65c1c4819e855f 0xe262808b84832f 0x1b7a5e1c5ed1785) (w 0xdf44b64bdf897e 0x2fe62838bf89823 0x296a615c89f0455 0x2b8252dc8a31186)) (q (w 0x1194341892715e2 0x183c28f84eb08d2 0x22b435b86fb1596 0x2b8632786530caa) (w 0x31363038b0b0b3d 0x11a423286351112 0x1c3645688e70e1a 0x1ae430783950789)))) (q (q (q (w 0x2bc4386851f0df6 0x35621cac8ad1596 0xe54379851f09d6 0x289c082862b0c5e) (w 0x2b8455e80ff159a 0x23f428f40ff83be 0x17d4413410595ce 0x3574586895a872b)) (q (w 0x183e27688ae89d7 0x204c1c886db0f65 0x1c3648186150daa 0x60620e84dd0301) (w 0x25ea16ac2d5013d 0x2b861be88fd8746 0x1c7a3f7c2e30fdd 0x2a6264cc12f024a))) (q (q (w 0x174c4ec4ccb80de 0x11bc4cc8d1099c3 0x4ec09a8b669333 0x11e46294b6790c2) (w 0x27745ab4d5988e6 0x364669a882693bb 0x1b426c9c1a7038d 0x120c34b4b15962a)) (q (w 0x135626a83629b2b 0x365e1d283a90705 0x2d146ccc5d90bfd 0x139c276899a9b37) (w 0x367668f88209337 0x18526cfcbd513ae 0x11f462945938b26 0x13b408785929b43))))) (q (q (q (q (w 0x17ac26b86048b27 0x276c64344d786c6 0x276c45f4da39346 0xc3c06649db990e) (w 0x36962d0899c861f 0x12e2449c8930a3d 0x117c16a4da7827a 0x1a403289e685ab)) (q (w 0x36a6023863e88bf 0x365a6d5c8190e55 0x92c5054d97873a 0x12fc0958b849417) (w 0x36be21184de9b5b 0x30ec3ba82bf0789 0x4f43bc8813073a 0x3f447f87b31b5a))) (q (q (w 0x1ae437a8823102e 0x147c37888c30df6 0x5c60b883c48eeb 0x7443bc8dad0f65) (w 0x174c52148ff83be 0xe7461d8337147e 0x36ce28587b29b63 0x36d627983a30c2d)) (q (w 0x314a6dbc1350e3d 0x2ac431a4db9812a 0x35866b086149b77 0xa526dec0710fb5) (w 0x119428b429583d2 0x1e455c4dbf89e2 0x37c43184949573 0xc3409b83469b83)))) (q (q (q (w 0x13be24184ee9b87 0x20526dbc13b1b6d 0x13cc3d981e91032 0x2eda6e2c1c10a36) (w 0x14146294bb789e6 0x86c66e4dc78a02 0x7dc295421b8496 0x2e7e1ce8b9e9b93)) (q (w 0x7d400580f10301 0xdc22083e68303 0xd5c1518d50806f 0x92c19089aa8547) (w 0x844844321843e 0xd2a010ca2b01ba 0x92c45985730622 0x22ce48c814c8623))) (q (q (w 0xf22484c07d18e1 0x14ec5a04a2b827a 0x12444bf4c718be2 0xd04169834a8923) (w 0xd5c193497f849e 0x31c44b4d51860a 0x3162f880c51aa2 0x225a063c1371439)) (q (w 0xd6c1b0893d0182 0xc1429d80c50bd6 0x1b9c19540c58be2 0x354611385530562) (w 0xc1429d824f0522 0x372e06280170be2 0x372c18280c1068d 0x154c158832a9b9b)))))) (q (q (q (q (q (w 0x1efa6e7c5f1044e 0x374e4348dd18daa 0x373c14880c712fd 0x15c42b7845b1b9a) (w 0x4400b80c51b96 0x29ba062c3050a76 0x31e2f882290dce 0xcac148849314e5)) (q (w 0x287437385a30846 0x17c400482290aa6 0xd04103825307aa 0xc1429d856f0ada) (w 0x14ec6a84341818a 0x15c2211c5f1060a 0xc1429d8253147a 0x29ce2c4886692ff))) (q (q (w 0xf4c2a885b90cb2 0x14ec4bf8d550dda 0x31c1a080c50be2 0x259a063c3050a76) (w 0x19643fc8b5f181e 0x363c2a985b907d6 0x31c10282070fc6 0xc1429d83410b52)) (q (w 0x17c45a040c78be2 0xd0653986ec840f 0x3a4bfc3fd1889 0x29ce1e983e50b66) (w 0x8a42dc86590681 0x27d453985570aa2 0x363c12784230522 0xc142b88bcf0ada)))) (q (q (q (w 0x31c4bf80c50be2 0x27d467b424f8a76 0x8a42ab83e5001e 0x17c4182842307aa) (w 0xfdc29d897f018a 0x2eb2062c0c7049e 0x31400682050416 0x1e42062c5f10a76)) (q (w 0x4b453240c78396 0xd0609f8a64849f 0xa2e14581cb1449 0x108e3b281cf0f7d) (w 0x11062218441169d 0x24fa348c4850d21 0xd3c64f4a258616 0x106420e850e94e7))) (q (q (w 0x15bc123869c8a1f 0x8843738b890eae 0x357a3abc53b0be2 0x11fc1b24b41824e) (w 0xcdc642833886cb 0x4dc50d8a08975b 0x370424d4a1b865a 0xe261c48474981f)) (q (w 0x11d660188d1183d 0xdec1df82990c11 0xb1616286108533 0x300e0f784c119fd) (w 0x21ea199c3330931 0xcea43dc39d06fa 0x120c08786c78d8e 0x6ee0ba81ba983f))))) (q (q (q (q (w 0x36b2489c1311225 0x4c421d4c458a16 0x264e2f689928877 0x29ca294c12d0a51) (w 0x16344e34a738b16 0x29a60f48a68938f 0x86a2dbc43f0b6d 0xb8c035421b801a)) (q (w 0x7760ee899880d7 0x27ca4cccb99164d 0x78431349f381b6 0x1e06480068c4f) (w 0x2c9e4178bc51081 0x2f163e185770f81 0x295e27d8a571521 0x2a462c78ce5106d))) (q (q (w 0xe4407e8d4b0d95 0x17d45af89670e52 0x16644ce4c858906 0x15bc1638c7c993f) (w 0x140c68e4ce58b92 0x15fc3e14cf789b6 0x267c2aa4cff8f62 0x25ba4cfc2211706)) (q (w 0x25be502899f06d2 0xb824cfcd330c21 0x176465f42e186f6 0x11825c1c73b0402) (w 0x15f43d3446188e6 0x311c62586ca9a3b 0x31cc11087ca988f 0x32123e5c53b0be2)))) (q (q (q (w 0x2f3c5ee83eb0b52 0x30140c98952979f 0x13d45e78a91082e 0x120c1c08c211862) (w 0x1ca43bf82fd0ba2 0x17d439388c31146 0x243e5824d007e 0x174624e88d485fb)) (q (w 0x2fec1c084f50d05 0x1b2c45188c30a72 0x1ca43938c2111ab 0x17442d788370bea) (w 0x4c2ad848305fa 0x235217ec24d0a7e 0x1ca43938c211522 0x16bc2ad84830bea))) (q (q (w 0xc1e589528ba3 0x16bc17c867917ca 0x1cc43538729065e 0x17421e5c4830bea) (w 0x243e5824d0a7e 0xbf617e832f05f2 0xc042e8cc050929 0x311c29c8bcf1026)) (q (w 0xe045fd84f50d06 0x239c61088a31186 0x205c2fa87290e4e 0x9343e582fd1046) (w 0xfc004855b0906 0x9943d842fd8a7e 0x704012801f15f6 0xadc16183c513ce)))))))) (q (q (q (q (q (q (q (w 0x271c23a85730c6a 0x30ec14c85a90b1a 0x16bc01f855b073a 0x16243ff4539865e) (w 0x311c17f853891ab 0x30c461084e709ea 0x16bc2ad84830702 0x19fc35c8117065e)) (q (w 0x230c4518729115a 0x1a9c1ce8aab0e4e 0x14fc46a85f50e62 0x26f43d8453985fa) (w 0x9400f81c104ca 0x18d423a89e7078a 0x139c27a858d05fe 0x240c61d829912ee))) (q (q (w 0x94450988d5073a 0x14e4119805900aa 0x1a9c35c803f0ab6 0x308445687310cfe) (w 0x228c4618c310e52 0xcbc24185f50e4e 0x7e17e8b7f022e 0x125a128c80d1809)) (q (w 0x17d439488e7003e 0x3143fd401f8906 0x242a29cc5890ffa 0x2b1420b467f8906) (w 0x358436584f5062a 0x1dfc0c987190d56 0x30c400f85390cfe 0x22b461088a31186)))) (q (q (q (w 0x120c2fa87290e4e 0xbf429f803f0ab6 0x320c147883e803f 0xbf66948139108a) (w 0x1e943c381eb1911 0x254c07180df019e 0x200c1808c0513ce 0x215c31a8c4705fa)) (q (w 0xfc2ad85831102 0x13d461887291842 0x228c1c084fb0fe6 0x120c2fa87271186) (w 0x7e00f8d29049a 0x128405c84f50ba1 0x160c440848312ce 0xbf620384948173))) (q (q (w 0x30c439488e70172 0x17d439388a31186 0x2f8c2cf40b98906 0xe060c987110c0e) (w 0x1cac30e829f09c9 0x22b407180d50c0e 0x22fa071c5f50e52 0x13d46b0440791ce)) (q (w 0x101a272c719082e 0x2e62fa87290172 0x31bc4b38d2f1005 0x1c9c45180b907e6) (w 0x12746948d3f0bea 0xc5439540b98906 0x57403d87cb1026 0x1dec0f78497019e))))) (q (q (q (q (w 0x7c24e8ccd0f6a 0x259c07e88e70a76 0x30c425084f5188e 0x1c9c61088c31146) (w 0x14fc2ad85f50e52 0x2c8218ac4830172 0x27c414988d50b3e 0x1c2c57987090f2e)) (q (w 0x1ff43d881ef0d02 0x1ddc3e6880d0a72 0x30c427a8c21062a 0x22b405c853b0a7e) (w 0x3f42c488c30e52 0x120c25084e712ce 0x4542fa87271146 0x1424183f318de))) (q (q (w 0x162fa87271146 0x1408683f312cd 0x20346668836800b 0x16bc64684e4821b) (w 0x19fc0708539199a 0x14ec2ad849d021a 0x230c4518c310b12 0x1ca461084830e4e)) (q (w 0xbf45b1410d8bea 0x2e400f8483021a 0x228c39488e7000a 0x9e2086c5f50e4e) (w 0x1d5c2a980310b76 0x17c463982210f96 0x9c24a41158a76 0x19e4321800301d2)))) (q (q (q (w 0x19fc27280e30702 0x14fc2ad81151522 0x239c39886a70192 0x228c6188589115a) (w 0x308424187271186 0xcbc09085f50e52 0x13d4128849481d3 0x23541ce89031556)) (q (w 0x239c39886a701d2 0x230c4518c310b12 0x17d439484830e4e 0x333408a881281d3) (w 0x3a433f83810a72 0x14ec29f849d0242 0x1ca461088ad0192 0x434002801f0bea))) (q (q (w 0x322438040058172 0x1e9c3c4890503ea 0x38c6468d35003a 0x19fc1e5862f019e) (w 0x45c63780030f86 0x160c698858912ae 0x139433c87310d4e 0x221c3948c2110b6)) (q (w 0x1c9c45188c31862 0x15f400284830bea 0x7e14788468007 0xc69b896f1a6a) (w 0x1ca4456895711ce 0x15f42418d310bea 0xa744d44003800a 0x1cc431c837f0c12)))))) (q (q (q (q (q (w 0x29b2002c729115a 0xaf437f40b984fe 0x2e32071c3d507ae 0x281a074c6d5120e) (w 0x22b43a686b90532 0x42c646410d8e8e 0x117c128c151029e 0xaf62788b13082e)) (q (w 0x1943178c8d10bd 0x210217ec25100d2 0x1c5a18ac84d0006 0xcda1c0c125025e) (w 0x17a21a8c351069e 0x14ec4c9801507f6 0xe7457e8c3a8797 0x34ac672440783a6))) (q (q (w 0x234c29d82290442 0x2d8a250c5f1133a 0xee62b0855f0772 0x19e03380df0299) (w 0xbfc1988299046d 0x1445fc42378602 0x12f40f78a4b02ca 0x238a180c12b0716)) (q (w 0x8dc19d43318746 0xcbc2d7839d066e 0x11342258610846f 0x1600285f48897) (w 0x1e022b0cc5b0521 0x15822e8c377039e 0x271a2b0c5e70616 0x79c68a462f869e)))) (q (q (q (w 0x19e62d48c3a8c87 0x17b44dc467f8ade 0x5dc26d84d88d03 0x1c662b2861089b3) (w 0xbc4043804f0159 0x2d1c634825700aa 0x179c29d8d2d068e 0x2b6452e85b68eaf)) (q (w 0x154c53a82af016e 0x10f428784390542 0x2e5401b83e7087e 0x10fe5a685ed0eae) (w 0x2f6a3abc49d0ee5 0x123428584b91b4e 0x217e0f68b408f03 0x125c24284871809))) (q (q (w 0xc141a348e38936 0x2da4325811c9217 0x174c2428487082e 0xacc22185a68c97) (w 0x110e27687148567 0x17da2d3c1df0a3d 0x19e42b949538b36 0x1b743a384a507d6)) (q (w 0x27e424a4679902a 0x43c119867911ce 0xbfc28c46799026 0x288c19b451986de) (w 0x16424b7c8a51146 0x20543cc8c6d1032 0x1d3461d45918ef2 0xcec60f86a70aba))))) (q (q (q (q (w 0xe7408784830772 0xfcc6468c3c8773 0x1a9c610874d09ca 0x19e24f3c69f0d4a) (w 0x279c19d823313de 0x43c241881707d6 0x20842ca84f9073a 0x205441188130772)) (q (w 0x30ec17f88ba8cf3 0x1d2c14c833709ca 0x1ac439b86a71842 0x307c37186dd125e) (w 0xee433c84a512de 0x205c2ca839d09f2 0x43c40a88230906 0x367c4098ba30ef2))) (q (q (w 0xbaa1dcc619093a 0x1a0440f42eb85e2 0xee61dc87fb0b0e 0xee61dc86751035) (w 0x256a252c5ed1755 0x13cc4dd44e58f5a 0x36dc3bc87b3176e 0x207440a839d1932)) (q (w 0x139c52446798772 0x1a9c4618db09177 0x26ee37d86f30de2 0x23fe47f81d11b65) (w 0x1d6c17981e91571 0xdec3ba846308de 0x1ecc3f6897b0f32 0x292427384f30966)))) (q (q (q (w 0x205447f848d073a 0x2e123bac3b9103a 0x23fc1ce86791176 0x1dd41dc881d102a) (w 0x23fe2798a488eeb 0x293468f49e783a2 0x23844cd4a139042 0xee440e83f70b66)) (q (w 0x1b6432a82fc91c3 0x120452089d90ef2 0x10a24cdc8170bb6 0x193c3268c8d0cf6) (w 0x4ac3bc82fd152a 0x27e44cd84b301fa 0x208c20b8815103e 0xf945a7467b902e))) (q (q (w 0x3c216867b0b42 0x292427384f111c2 0x279c3d987751552 0x20541dc881d073a) (w 0x4ac412467b9426 0x7643bc87758f32 0x279c3d9867b03be 0x20541dc881d073a)) (q (w 0x1de43ba87b28cf7 0x20540ef81d103b2 0x22ea3bac3b9103a 0x207451484b30722) (w 0x25e23ccc5db0772 0xee440e8799027a 0x204c3ba85ff102a 0x116450d467b8cf6))))))) (q (q (q (q (q (q (w 0xcb438f8a0917de 0x12ca3bac67b1246 0x1dd4409867b0cf2 0x1d6a3ccc5ff0bb6) (w 0x77c0f087790cb6 0x12bc1ce8a490382 0x204c1dc881d102a 0x196e3cc84e70eea)) (q (w 0x176c32d86790969 0x19ec3ba88130bfe 0x1a440b586968cb7 0x304c51f865f090a) (w 0x229c379836f06f6 0x146c45786e11492 0x196e32d89ec82d7 0x196a32fc4191b5d))) (q (q (w 0x32d4409465b949a 0x151c27688b08cf3 0x20540ef8a4d103e 0x196c40d83b9103a) (w 0x1254474851a8a8f 0x20540ef848309da 0x196c40d83b9103a 0xf8c6d445478a8e)) (q (w 0x263424a8497113a 0x1d2424189c111ce 0x20542ee870d0e8e 0x207427685470ef2) (w 0x17fc32d881b0772 0x206a1f1ca4d103e 0xdf40ec865b0c1e 0xee440e83e3102a)))) (q (q (q (w 0x128c013863e87c7 0x239c4c688bf092a 0xa4c50f87470e92 0xfc43d9812919fa) (w 0x204c1f983ed0f3e 0x2ea44e086e111ae 0x20740a2881509da 0x12fc40d84830772)) (q (w 0x16a445344a387c6 0x206c2768547968a 0xee440e877903be 0x77c2a3463f902a) (w 0x151e40a83b9103a 0x1c7a32dc6f31ab5 0x5fc6e182ef17ea 0x19ee3e8813d0496))) (q (q (w 0x2c64386c2fd082d 0x30ec3a687470caa 0x77c40b88231026 0x1dd640a83b9103a) (w 0x1dd44bf867b13d9 0x13c429f8b450b52 0x151c27987b309d2 0x1e661dc881d0ef2)) (q (w 0x4344568b0b1825 0x1d6a086c70f0e8e 0xa4c1bd82950c4e 0x184c5788c130b22) (w 0x1f44586810d0d9e 0x1ecc27388171046 0x1fec1dc881d09e6 0x26445774591902a))))) (q (q (q (q (w 0x356c62986f50f02 0x2074216846907ba 0x30ec40946cf8772 0x1b3c5868591021a) (w 0x205c41187fb00de 0x13cc3d9881503be 0x2d642d487790a8e 0x207c4af83b9103a)) (q (w 0x356c15e45918f32 0x1a9c32a88ef155a 0xe7461d874d0e96 0x77c40b88231026) (w 0xee440e84e9102a 0x1ecc33d85908d9f 0x16a4367897f09e6 0x151c1dc881d16b2))) (q (q (w 0x18fc3cc881f0ef2 0x263420584a68a8f 0x13b447686150e92 0x331c1e680fd0722) (w 0xee440e87d10496 0x1de40ef89ed1036 0x19e440a83b9103a 0xee440e87791036)) (q (w 0x77c52443cd902a 0x164640a83b9103a 0x10a44618a150789 0x1bcc37886b91632) (w 0x205440b88230df6 0x1ecc09e8d2c8853 0x18fe1ce83a31026 0x314c2b385a50b91)))) (q (q (q (w 0x33c0ca8177035e 0x2dc0598061152e 0x37141758291010e 0x249c3ad82b715ca) (w 0x169c6ad846308de 0x13a43d9842914aa 0xdec27384f309e2 0x16441b4881906de)) (q (w 0x208c3e8863f12f6 0xee440e81df102e 0x17942f385d9102a 0xbae2ef853b103e) (w 0xafc32986b71235 0x205c409877505fa 0x20541dc881d03be 0x4f45998da68acf))) (q (q (w 0x356c20b89270ace 0x13c427487b30852 0xdbc1bd84e709e6 0xbac1c8897b0b22) (w 0x20740ef88171046 0x17942f388150772 0xf344fc853b103e 0x1de42a385e70a76)) (q (w 0x2c6432d42eb8946 0x10a61758d9c879b 0xf8c2a3c49d0989 0x9e21f1c3b90946) (w 0x317417785b70c8e 0x4f44a3817f043a 0x26ec6ad8a3e82ff 0x159e1ce8aa90a32)))))) (q (q (q (q (q (w 0x11a41ee87ad1361 0x153c4ad810b08be 0x159c080836f147e 0x29241bd86cf0b5a) (w 0x204c1ce896d1552 0x1f4446b87b302fe 0x1de40ef88171046 0x20541dc881d0946)) (q (w 0x206c21482eb1042 0xbac4108d7507c6 0x181c5858ae882ff 0x303c27489490e7e) (w 0x77c234840502d6 0xf8e46b83ef07ea 0x1eb46098d6912b5 0xdec47388c311c6))) (q (q (w 0x269c37986f106de 0xf8c202c1df0b4e 0x281a1f1c3ef07ea 0x14fc1f143ef8e22) (w 0x205c40a83b9103a 0x2084214817f1046 0x5fe251877905d6 0x17d40ef8bf30e5d)) (q (w 0x5fc1ca42eb89da 0x5fc6a98826872b 0x29cc30543b989da 0x110c30a83f58c0e) (w 0x13b40ea87271186 0xee41ca8729115a 0xe560bf882705d6 0x209a1dcc17f1a99)))) (q (q (q (w 0x209a214c17f0006 0x28c2251c17f107e 0x10a440e4567810e 0x14fc2514395872a) (w 0xd2e61b834a8853 0x2b74251c5dd0ac1 0x2d7c1c883a30f66 0x14ec5ee8cad0b52)) (q (w 0x92c40a8429103e 0x209c1ca881b0fa2 0xcbc29c439582fe 0xe5440f817f104e) (w 0x209c1ca87fb0b0a 0x1414139439582fe 0xe8c3d9427387ee 0x10a627385070c2a))) (q (q (w 0x96c197853913d5 0x20fa29cc17f104e 0x5fc41388510446 0x1f441ca8779099a) (w 0x20fa1cac5390ff6 0x2afc1e486f70ac2 0x1f4429c87fb072a 0xad21cac17f104e)) (q (w 0x3c468d44cd806e 0x15860bf8d908a73 0x2b9c28b4395872a 0x6260c4849a8b23) (w 0x2ef22d2caad0579 0x61434845df89da 0x11341d483f5124e 0x312430886150a2e))))) (q (q (q (q (w 0x208c6a985911206 0x23bc39388c3102e 0x22b4303829f0e5e 0x204c39585f50e52) (w 0x6160bf8827072a 0x2da408284350311 0x208c1ce83a907ea 0x181c14f88e7102e)) (q (w 0x1cac2fa8729115a 0x5fc41383951026 0x6160c284f109d2 0x186c3ad82f30b8d) (w 0x23bc40e83b903fe 0x5fc30385990e5e 0x20542d48729115a 0x2d7c0bf88270bea))) (q (q (w 0x20740c2817f104e 0x62623b8da0830b 0x2dc05a80891b71 0x6240f382f300fa) (w 0x204c40c896c8313 0x7d40e08815072a 0x36ac41343f5830a 0x1ec0af444d82fe)) (q (w 0x9840b981910e3e 0x314c1fc812b0312 0x61426e8dc709b6 0x12dc1fb8d348313) (w 0x314c6e3817f104e 0x11340c284dd09b6 0xb0c6d889c68323 0x230c31d833b09ee)))) (q (q (q (w 0x1c9c1b7837b0d4e 0x2d7c39587310e52 0x1ecc0c880fd0bea 0x136c62984470312) (w 0xe740c2881709ba 0x5fc41383951026 0x15f44e34189889a 0xa640e787e915ae)) (q (w 0x1cc435c8729115a 0x1c9c461861508a6 0x6461ce8b5f0bea 0x1ecc09588d909b1) (w 0x35643ad848d0322 0x230c214852b08fe 0xe740c285f50e4e 0x5fc41383951026))) (q (q (w 0x206a0c4c44d0312 0x6140c481918006 0x20541fa817f104e 0x209c25e81908313) (w 0xee20c2c18502fe 0x31f20c2c1850312 0x9620c4c9c7056e 0x2d846864191809e)) (q (w 0xcec0a385d30216 0x11d4161891b12ee 0x114c1ce8aad138e 0x230c14c86151596) (w 0x1ae435388e7115a 0x2d7c39887290e4e 0x204c411839d0bea 0x5fc4138395102a))))))))) (q (q (q (q (q (q (q (q (w 0x15842ad81850ef2 0x16a44e1860682ff 0x9860858cc8830b 0x11743e3439591c6) (w 0xfd64f48a488773 0x2b5c545857d08e9 0x1ae414c8b5f034e 0x13f439488ad0e62)) (q (w 0x17d439388c30c2a 0x290c49344298746 0xcec2e982ff0586 0x1a9c5af8429066e) (w 0x22b439886b90532 0x185427b84fd0e52 0xe8c2fa87271186 0x147414b87f48853))) (q (q (w 0x2b2454f83a7042e 0x230c47787d31b6a 0x1cc4393872f0d72 0x85e1d181d1121a) (w 0x2ba2226c5db14d5 0x11d630a861308a6 0x1c7225bc32302fd 0x38466c451d81c2)) (q (w 0xa862dd82a08ac3 0x286432785d311e9 0x271a2ddc0e11262 0x13b46ca463f947e) (w 0x136628184d88cb7 0x140e56089951135 0x8c217810b17d1 0x147c0a88487090a)))) (q (q (q (w 0x125c4a7851b0296 0x1cc432a81d501b6 0x1cbc477872911ce 0x3844f240238bea) (w 0x19e600187a083ab 0xd2233dc00315e9 0x271a367c04f009a 0xa7418e444f889e)) (q (w 0x80a14ec37f0c12 0x1bde5a285a9165e 0x275c29d86191062 0x1c7e46182028e23) (w 0x1d6e59088e50639 0x33ea3bac203105d 0xac644f85530562 0x18642dc8b451061))) (q (q (w 0x1a0441847798a76 0x29043a387748f03 0x27f41bb877b134a 0x20a42a9822102fe) (w 0x2d142d485ed0b72 0x1dd64eb853b0f02 0x1c7e45f871f0da1 0x5fc41483770e21)) (q (w 0x1dec4fe88288e23 0x5fc388882f097e 0x5d40ce4711949a 0x2a5c3cd80cf070a) (w 0x315c6d283db1996 0x81c148830713ea 0x3fc3da85b30b6a 0x1dec037882903be))))) (q (q (q (q (w 0x1f542d785ed097e 0x1e045a28a4d106e 0x1c443ba87fd0a76 0x80c66a89d08e23) (w 0x1e045a285a90ef2 0x20bc4eb84830a76 0x128c50547118e22 0x2bcc4eb85bf19b6)) (q (w 0x124400c47758a76 0x3144fe817e8923 0xddc29d86f68ef3 0xb9a37bc0c502fe) (w 0x154c15482ab0a2a 0x142c5eb42a98a76 0xaa42d185a1052a 0x1dc4313874f03d2))) (q (q (w 0x1dbc3c1893712fe 0x17b415085b30eee 0x1c74067870b0242 0x31437b817f06ee) (w 0x14ec5a287750ef2 0xf40d78c2a8553 0x2f2451787bd087e 0x1d8c4a589d10aa6)) (q (w 0x189c2dc85bd126e 0x12fc4eb87a1100a 0x1c7406786f70552 0xa843bc81210e16) (w 0x2d1428985ed0eea 0x3140bf83770a76 0x324c60541af949a 0x6be0d787108543)))) (q (q (q (w 0x2b64186848f16d5 0x80a154c53b12fe 0xaa4420848316ee 0xf9c141841d0c0a) (w 0x154c5e483db007a 0x17b44eb85b913a2 0x31429d8b450b52 0xa0e3ba8a4c807b)) (q (w 0x6bc29d8b45007a 0x24640a8403d8e22 0xaa61f2800e835f 0x374a155c45b04cd) (w 0xc7463284bf1a0a 0x1d0439b86391186 0x5fc42183771642 0x2c8452d873685cf))) (q (q (w 0x2fac1bb83170ba6 0xc741b58782863b 0xdae4728b20863b 0xddc18e8c630eb5) (w 0x38460d431d82fe 0x1edc420810900de 0x5fc18e87ff0efa 0x14846b785e8863b)) (q (w 0x122c0ba8197186a 0x2104241860d0f3a 0x17a21f2c1a102fe 0x136c0dd800f08ba) (w 0x138c30186868377 0x149c29081bb044a 0x1d6a0ddc0c50a76 0x10fe0bf837718da)))))) (q (q (q (q (q (w 0x6ec21f81eb032d 0x12ec18e8c6907ca 0xe414882e70982 0x168c102820d1702) (w 0x2f0c5ca89930b32 0x2bcc06285ed169e 0x120c43440398a76 0x1e1447b84bf092a)) (q (w 0xddc30589fd0e7a 0xe41ed86811086 0x1c4452680c502fe 0xa0c5ee4039807a) (w 0xa8201cc7110072 0xd242f3873b095a 0xf62ff824b0686 0x1f040ddc4831941))) (q (q (w 0x283424c428390d6 0x11ec29942e798c2 0x4a453d87c0863b 0x1cfc59043e581fa) (w 0xe24295443f9292 0x2a5a1c4c507027a 0x5fa271c0db03a6 0xe46a0450b82da)) (q (w 0x4f410d8d548a2b 0x34443df87650eaa 0x220c359864f171a 0xc4c3f3878518ca) (w 0x86c20f8a408437 0x86e1bb824b1b86 0x3f40948483199d 0x1efc6c68c8a883f)))) (q (q (q (w 0xf420f878501d2 0x331c4348c930bb2 0x21d43f383770436 0x1454403824b0072) (w 0x1774505403d9062 0xf442140e98bb2 0x24f40608cd0807b 0xc142df82a3128a)) (q (w 0x129a10dcc830ed6 0x13ec1f58749131a 0x261c4348b830daa 0x1341ec80c1026e) (w 0x1efc505821b04ee 0xc846418c8b01fa 0xc143f3824b0ed6 0x196442185ef0bfe))) (q (q (w 0x5fc01c88751af2 0xa9a01ec831007a 0x306133841908e6 0x293c30c80390ada) (w 0x28ca10dc9b90bb2 0x22c0d642678e16 0x7ac0078b0709ba 0x99c0bf408b89b2)) (q (w 0x1cdc4618610835b 0x111427385991642 0xec23c8b0709ba 0x22c4f1800f0066) (w 0x16cc0d684d903d6 0x176c0a0821b0b52 0x293c4dc84bb0bae 0x2400580391746))))) (q (q (q (q (w 0xce30c865902fe 0x22e30c82ab0181 0x30626e84db001d 0x3043cb81d30ffd) (w 0x70423f84e70a5e 0x228c0a588b3113a 0x30e436c86d10caa 0x20243bb880501c2)) (q (w 0x86c25d85b317aa 0x19640bf8ba3149e 0x2407e86190072 0x19d40a140338066) (w 0x2400580331746 0xce02d808a8017 0xddc21f85490665 0x28340bf8c6105ce))) (q (q (w 0x20cc41489b90bde 0xf441784830072 0x2e8c01e86190fc2 0x1ec2045c03d00b7) (w 0x120c1418a7b0b0e 0x1f745a940c18d42 0x3f46a280c10266 0x28d440240c18976)) (q (w 0x324c2b882530182 0x26e401984bb0bb2 0x2c0458ba3149e 0x1a82005c03d0072) (w 0x12ec6a48cc713fa 0x19640bf800b149e 0x1b9401c803d0c32 0xce01e80391746)))) (q (q (q (w 0x20240708b151871 0x16a401988050eee 0x29941a2821b0722 0x352425d85dd198e) (w 0x2e8c01c8a4f1372 0x186432c817f0016 0x2e01e805b007a 0xce24184ed1975)) (q (w 0x20ba01ec039161d 0x120c0678167097e 0x276424d807d03da 0x1cf40ff88f70eba) (w 0x269430587b50de6 0x16e1ef8377126e 0x20bc019840b1381 0x20a402d817f17be))) (q (q (w 0xe4419800b0ef6 0x146a02dc03d0ffa 0x22e39f88ef09da 0xbcc0f48ab90dfd) (w 0x1d743da8aa3007e 0x36fc4d0846310c6 0x276458f81ff176e 0xf7c1e6849b0b4e)) (q (w 0x23dc477808b105e 0x51441b873d0e7e 0x22e4fe817f03be 0x33c4ae8aeb11f5) (w 0x179c2b983270b7e 0x1bfc1268c0107fa 0xda454688991256 0x17bc0ef83df0c16))))))) (q (q (q (q (q (q (w 0x22c4fe817f0cb2 0xf43fe805b1052 0x131400580391066 0x27f40bf85ef0bfe) (w 0x2c02d81450a26 0x1b843cd403d9052 0x17ec074860080b7 0x1c7c420408b807a)) (q (w 0x1e32060c9fd01c2 0x80c402886b19c2 0x1cf431c88c311ee 0xddc30587410e6e) (w 0x5fc01c86a101d3 0x2d142d4808b0cb2 0x35120a0c00b0bb2 0x180425f86a113fa))) (q (q (w 0x22c32c817f0072 0x278a045c5fb0282 0xfdc2b941418072 0x366464941438b66) (w 0x2c2898cc7098a 0x2fd41ea41ad807a 0x2d1439d897f0b7e 0xf46e1808b0016)) (q (w 0x25142df8bf48437 0xf2419684ad1aaa 0x86c2ec85e70bfe 0x1ffc51d81ad1b86) (w 0x22c3ec803d0282 0x18bc305408b828a 0x1cfc30a82030e2a 0x167436889491186)))) (q (q (q (w 0x120c23285f713b2 0x10ea019c4ed0066 0x652081310002 0x22c3be80331082) (w 0x2c01c855b108a 0x4005408b807a 0x279c3de4001807a 0xd1c1a181290722)) (q (w 0x5fc2d480e88283 0x179c1828b450542 0x2c045803d0072 0xf412589d281d3) (w 0xf404581410002 0x21ac00080e90016 0x274a000c0390002 0xe43f1886b035a))) (q (q (w 0x5064fe850a81d3 0x25ec3d883911535 0x2d543cb41ad9622 0x6b41b4837d064e) (w 0x77c2f783050682 0xf42c387770a8a 0x282a129c00b0116 0xc842ff834107b2)) (q (w 0x92c6e185ef060a 0x179c10d4267807a 0x27f43b881211456 0x92c133817f126e) (w 0x86e045803d0016 0x94c40481410f0d 0x22c00080e90436 0x22a000c0390016))))) (q (q (q (q (w 0x313c16040e993fa 0x1c741f9873701ce 0x3a406489c10c16 0x24dc00084ed0ab6) (w 0x3a604583770016 0x1e941f28c2d14d5 0x93c24180330dc2 0x13b404580390ab6)) (q (w 0xf4182800b0002 0x1314074817f0bde 0x3a40bf85ef0bfe 0x2c2898001093a) (w 0x2e0238c7a8003 0x32b2019c2410329 0xc44df4039848e 0x14ec32c87cb18e6))) (q (q (w 0x14e403883d6807b 0x1adc0d8404782be 0xdec3278653115a 0x3a61c985188117) (w 0x1cdc11988c30cfd 0x25d20a0c60b12e6 0x2ea400041b18466 0x9065d187828437)) (q (w 0x1acc3a38c910231 0xcbc2d78ba50d9a 0xe741bb848305f2 0x15041b589a88233) (w 0x4661bb81190a86 0x1e1c127c53b0281 0x1e2c3be83770232 0xbe412d855b1746)))) (q (q (q (w 0x9040008bff02fe 0x46412788748483 0x96c2ad82f906ee 0x34e208cc00110f2) (w 0xdf46c587a3056e 0x21d44a980bb0b2e 0x4640bf85ef022a 0x1e1443488430906)) (q (w 0xcbc2d7824110f2 0x86c08cc1210002 0x40f0896c8483 0x6c4484425386ee) (w 0x5fc12987630002 0x232c5ce41b19082 0x93413c8901043e 0x1ef403e890905e6))) (q (q (w 0x13c4681825e84a7 0xda41bd836f019e 0xf3447d8aa91492 0x1d8c0f0846f134e) (w 0xe7446b83df04a6 0x6c42f7811510d6 0x16bc120886f1082 0x4640908001065e)) (q (w 0x1e0228006822b 0x239c5be82f5117d 0x2ecc4a1874706ee 0x6c6241832f0b5e) (w 0x1e0c3be80010306 0x250a120c119022a 0x9043b7825386fa 0x46408a877d0f06)))))) (q (q (q (q (q (w 0xda40a041158002 0x1534106832314c6 0x36fc32541198002 0x4642cd859d11ae) (w 0x27542e985cf019e 0x23dc38388ef092a 0x1d0439e873f0d4e 0x1274000832f0b5e)) (q (w 0xf43c383df0f16 0x2f7c36f84bb0f0a 0x78445d4119822a 0x4ec126874f081a) (w 0x226438183fd0eaa 0x1dc41b4876f1546 0xe7446b860b0fda 0x12ec3c280010232))) (q (q (w 0x46608a8bdf0dbe 0x3f430b8995178d 0xe7425884b509ce 0x5042ec85f88483) (w 0xddc17c81150976 0x99e000811902fe 0x1d043538007178d 0xe744ba85690c16)) (q (w 0x1c19a428386ee 0x1e12003c2f9066e 0xddc38e82670506 0x4640bf8115093a) (w 0xe0425942678002 0x1e8c0e084e712fa 0xddc4b18961116a 0xbe45a2856f0466)))) (q (q (q (w 0x12fc52085db0bb2 0x2f2a150c001073a 0x139c30b874d0c72 0x8341ea812510c2) (w 0x9042b5827117ea 0x186415085a90b7e 0x17642ed8c01073a 0x99c25f8a410c02)) (q (w 0x408c817f05f2 0x1df408cc121022a 0x58447389f68483 0xa24309812b0e8e) (w 0x44c19b42678722 0x35c07380070c6a 0x23bc24d88891b7e 0x1d2c35388e71632))) (q (q (w 0x16bc309874d0e8e 0x44e1ef82f9065e 0x1be406185590369 0x594525816100fa) (w 0x70409585a904ce 0x4ac25984e7114e 0xf7c08983ab0f6e 0x21242d4849d065e)) (q (w 0x176c5268001108a 0x17646008bdf02fe 0x90425f8d9b1482 0x210a061c119022a) (w 0x30c08c81139746 0x4564e280c38482 0x2e94355819311c5 0x46619785af11ce))))) (q (q (q (q (w 0x1e1a0c9c6810f09 0x5fa0c9c193022a 0xe7408941b58dbe 0x184a089c1930002) (w 0xbfc3a384f9138e 0xb6c0a089a50176 0x14ec05483bf05be 0x201c089855b10ea)) (q (w 0x21a400088430186 0x201c2c38193097e 0xbe444740a98186 0x1b7c0bf82418fca) (w 0x30c40381130152 0x622054c8430002 0x1a22089c55b0b52 0x30841f78977046a))) (q (q (w 0x1d1c2c386a7115a 0x179c0898c3b0e9a 0x21a45d0898f05ee 0x5fc3d18bdf01e6) (w 0xddc1be837b06de 0x64c19780a906d2 0x30c403884310f2 0xddc12040a98002)) (q (w 0x262c265863c8227 0x2a20c4c453138e 0x2102054c1931746 0x42f68ba91482) (w 0x30c13d41938152 0x2a20c9c193108a 0x64c3be421b8436 0x8d610d87828327)))) (q (q (q (w 0x2da120c1ed1b79 0xe7408942678b7e 0xa861f38bc284f7 0xd6c0dc81591741) (w 0xc1c26a8b6b06c2 0x124c28785b50522 0x144c061822b0dbe 0x2d6429d85ed0242)) (q (w 0xfd2153c41d0152 0x64c0d0839b03a2 0xf9a155c0a90002 0x16e45a78553054e) (w 0x2400889d718e2 0x2d6406185ed0e72 0x4197853b0152 0x2415587bd1196))) (q (q (w 0x30c11a832f0e72 0x21ac5ac853b0002 0x211ac0a90436 0x201411a817f04f6) (w 0x86e0c980c30436 0x8d60c9839d0001 0x201410d853f1469 0x13b4524421b8186)) (q (w 0xa9e11a821b0152 0x76410d81b10001 0x86e0c980a9054e 0x45610d8bdf0229) (w 0x3ac55085e70281 0x904059841b0366 0x14e423e808910c2 0x12fc622812b18be)))))))) (q (q (q (q (q (q (w 0x1ec43ac87970286 0x25d408982330eee 0x2b1c17c821b0242 0xf040f081d10382) (w 0xddc05483bf05b2 0x64c11a811502fe 0x622153c0010186 0x184c1b9842d0586)) (q (w 0x230c4a08c5f0c2a 0x1ac43598143188a 0x8cc40687770f62 0x15a44ba8113054e) (w 0x4540bf82f906ee 0x30c19785af0ab6 0x86c0c980a90002 0x93c4044115846a))) (q (q (w 0x5fc17c83770226 0x64c00080c317be 0x62608a82350436 0x4346df8b030d05) (w 0x23bc2168da507b6 0x1d1c3a58bd711ce 0xa44309830713ea 0x5fc10385a90b6a)) (q (w 0x17b429d8b5912be 0x1e2c3bb87870226 0x48419785af0312 0x64c05480010186) (w 0x2a608a82350436 0x19343538067046d 0x25bc37186b10e6e 0x120c1ce810f16c6)))) (q (q (q (w 0x30e0e989f280cf 0x1eda089c00f0855 0x77c0e689b502e6 0x6261fe8572822b) (w 0x1e820c9c6710ffd 0x232103c84106fa 0x23605a80af054a 0x86e43a816d1011)) (q (w 0x372211ac1f70639 0xf74598423788f6 0x8a41548bc2849f 0x105c2328bcc854f) (w 0xcbc2d782fd057a 0xb7c27542ab9552 0x1adc1438617182e 0x16bc32686531186))) (q (q (w 0xa1e0ef839d065e 0xa1c51381010555 0x1f14143c1df073a 0x2cd215ec7b70f62) (w 0x36c6d142e7820e 0xc765ff817e85eb 0x6d40548145098a 0xdf40bb87a28643)) (q (w 0x16642d089cf17ce 0x6f40df81c10942 0xb2c16688c10f7e 0x12b4255839d0466) (w 0x2a242b78c7d12e2 0x14ec0a28001065e 0x5fc01e880700de 0x6fe05481b50976))))) (q (q (q (q (w 0x6740cd80cf04d5 0x1efc3d1869d02ea 0x19541ed82e709c6 0x1d342208da5087a) (w 0xc1c4fa8c3b17ce 0x31c44af85b50522 0x17bc00081bf0b52 0x201c03787e70a76)) (q (w 0x6d425d817f007a 0xc8425d88430152 0x12ec6a1419b836a 0x2b345dd41bf836a) (w 0x2b5c6ae8aad00c6 0x16bc35c86a70caa 0x71a031c39d065e 0x8b435981071632))) (q (q (w 0x271c16182bf1236 0x240c61d84531596 0x1d043a68889185e 0xe7419785af0db2) (w 0xc9c0678d10845b 0x30044ae85e70eca 0x1e8c49588990e2e 0xf0416c836906fa)) (q (w 0x8b435c8655078a 0xe7443c849d0ab6 0x1c5c10f89b2845b 0x1d9455182f312ba) (w 0x72c0ed87a30f7e 0x40df822d03a6 0x21d40bf85ef0152 0x12ec42181b50976)))) (q (q (q (w 0x2a20cdc19b036a 0xc740cd81b50ee6 0x6d43ab80a88337 0x18420dfc19b0a26) (w 0x7a448c81511586 0x139c28881c1019e 0xd8c25c8951033a 0x541e5869d0b52)) (q (w 0x17bc18389f512be 0x16d40bf8c710522 0x13141fe8bdb16b2 0x144c0da80a9028a) (w 0x14ec000832f0336 0x72430f82bc845b 0x2a40c680af1232 0x66c5ac85a90002))) (q (q (w 0x178452a8367064e 0x10b41198055045a 0x544f780370872 0x257c1fe83cb14ba) (w 0x17bc18389f50d3a 0x6d40548145098a 0x5fc63882910a26 0x14ec0cd8b590b6a)) (q (w 0xf541b18c32815f 0x2bc16784a9095a 0xa4418389f5054e 0x14ec2f78001065e) (w 0x13144af817f18e2 0x144c0da80a9028a 0x2be0cd8b590b6a 0x34102820b0541)))))) (q (q (q (q (w 0x2be0bf85ef015e 0x230c35b8a151235 0x105c17e864d0ca6 0xdec1b784f1124e) (w 0xf34554897b1492 0x20340ef839d031b 0x2bc0b688090ffe 0x2a40cd817f0b5e)) (q (w 0x2be0df8001065e 0x16a42ce8d970c25 0x1cfc2b986070c16 0x252412683fd1186) (w 0x3bc24d86f90da2 0x60c0bf80cf01ee 0x4540d442059092 0x24c31887b702d2))) (q (q (w 0xff416b807f07b2 0x2ebc6538aed0952 0x80401c82e90b6a 0x21141028cbf048e) (w 0x4420803d1396 0x6d42f780a9028a 0x66c057817f037e 0xb9c5c987c080ff)) (q (w 0x1acc35a87050ca2 0xda42e483c10b32 0x3614551892b0156 0x14410684c507b2) (w 0x14d413882d700c2 0xba42da8baf194e 0x51412382010072 0x5fc28981b50bde)))) (q (q (w 0x1fc1ce80a903be 0x1460cd80af0002 0x2d141ec824d0311 0x193427388cc8157) (w 0x1840268151081a 0x45612683fd04ee 0x2a5c080845f1625 0xf7c1e68a95114e)) (q (w 0x16fc08a86ef0dd2 0x3bc26280ab0b52 0x14465f80cf01ee 0x17bc0a2832f0b5e) (w 0x5fc32c8513036a 0x1fc1ce80a903be 0x1460cd80af0002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16711999542),(1,15100485719),(2,66524144902189),(3,767548818549701477223274577941),(5,2619680881985705926677),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(15,207273377710133),(16,84629271732816998652125189),(17,36573917189971610389684249),(21,7674638256168252850309),(25,554663938278502418191620407436),(27,1613965),(28,127008761045161),(30,1121523316177674409),(32,841883855432492677154583289876),(35,35893435875760034625076810092987433105),(40,9187519005578356826164),(43,117661570228367),(45,6715317457704769298486),(47,59847953106111429574983815),(49,1072088112953683557489525915673),(51,32039744268544210326855705),(53,2398355975300804952081),(69,154485746147360),(70,515044717463179285298995593348),(75,6862963503626974257287),(77,68009715161149554038136982),(84,16711999512),(85,616566079173750576227887906913),(87,9187518984686159503412),(88,62870636581021727692275848),(92,12685009052),(93,6308945975),(94,10404368998033204142103),(95,299612320325443395514253123604),(96,963830799906807833),(97,391848903655497750),(98,127008962437301),(99,5829873724570430832665),(100,548888),(108,1387138925356883993),(113,534855082711522775972787028022),(116,292766415063351318),(125,98966516703367),(127,32040113185411285068800025),(129,129661205300313452152299541),(130,1711434385364459552),(134,14906694148495428386881),(136,14647106643980540108804),(137,8043730788922128744582),(138,38385819532160206864687482319342346260),(139,5838921759),(140,8458027278842373185730122355220486),(141,215423027261337808645434523652),(142,6288235297788053268561628361850898),(143,212945636025492529259076435972),(144,1335320),(160,8523413611307753463858),(161,127008023109798),(170,391858252256124959),(181,2150190462955089309125512664449054),(182,8412530502476195242009),(183,1022569303526504009374862876676),(184,16071133696815857519239044383785803754171855907266814355226628),(191,1474612),(192,8301958157964865118341),(194,208924390850671),(195,11363649242107861958661),(198,2150185511193899100394489737642009),(200,1035927981531652233),(201,92369446215720),(203,66497561681378247422673036),(205,136904700592180),(206,7564052382712138514580),(213,7181353014),(214,4361171205549579470784910680457248),(215,10330933365181732036628),(216,436896996973273116),(218,16711876660),(221,47833118138393),(223,136904700518452),(227,2150173131189928875084353894891550),(228,86871082541081),(234,207261498900505),(238,436884899660726289),(253,8301827550826086908040),(254,1878038432035807257),(255,193520556580881),(257,210014103674967),(258,38385819514825420053701619551134212148),(259,117658213859389),(260,1787965339506745350),(261,134155788198051),(265,6678482549341814923397),(266,10773348923201055662084),(267,933443363538366714278230630431),(269,68917036674622783079759897),(274,12685050012),(277,810742502202318980),(279,1026918033095172228),(280,1026919682631049348),(282,77379554481080115515334801),(283,68010268698602297154052241),(284,22817177619),(288,7674561691126296838279),(295,262472003526760719209040560172),(296,123622995529544924586516488),(297,436896996973273117),(298,819750800968704134),(299,1035923583082487942),(300,1035927981531652230),(302,22817447955),(303,9002857884217687482516),(304,1261038133911388167),(307,77682302390743850795761800),(313,8523409190181364228249),(317,35737819324457),(318,1769972931565568044),(320,16846020794),(321,29319624258399651435315221),(322,27984928821),(323,272378848756014107760089440281),(324,12819284126),(325,2398292919408463626248),(326,991340),(327,25300574261),(328,102266259734690),(330,549710363957796167558068674705),(332,1711543784623816749),(333,762659319474222659128772468740),(334,1711537186748604436),(337,105016045478050),(340,1031444175261311109),(341,46525211180001064819190506963020750866),(343,8191345248066774179987),(344,604183958513146043694744551572),(345,15906668685),(348,97311141584949),(349,20106723535092572172617941517043179542),(352,124825354434387697194942468),(354,210013029654575),(362,131402243891334),(368,1441187617906565137),(371,10330469445491778330632),(373,544988887064780825),(378,391843406902698009),(382,15090697696477651927065),(384,8302003220349753483417),(385,262462330902642123870004674578),(391,7748474768760792842387),(392,8781690633207967834281),(394,136354543091776),(398,16711950388),(399,68009604521225754697244822),(400,136904701558836),(406,968374537145360519),(408,423374103127654431),(414,9002835366218543841428),(415,9482725463602797232292),(416,1040449723704950919),(421,6752310062980900266094),(424,1396149423549374486),(425,3113067),(426,15495544278082228994074),(428,57430950143215849929097358),(430,459420494144782389),(434,9445746397716004708497),(444,11806208965891655467037),(449,262462633392378466706752110620),(452,4564086919728838596097461105860741),(453,1013428126947205273),(455,136904298635417),(458,102769025321349202344878100),(460,14905446628856175190060),(463,725163659088871452),(467,210013029621791),(473,131404458836150),(474,7969961814378463568020),(476,15436669071),(483,11806208974137992667153),(486,55531847393312),(489,887298196832829572),(490,896305396087570564),(491,950348591616016516),(492,124804368744580),(497,262474421858141397922720784409),(499,13691822212),(500,15302434948),(503,1837677561887948844),(508,8191327264457945718919),(511,126458200178887),(512,68010194893611054185111712),(513,69521204589670399349014662),(514,2150190462954572809298648051687430),(515,4058576463180920496153),(516,846853755896435891037435772948),(523,15053020595190753755202),(525,923326993851793540),(528,932334193106534532),(529,8264852992934283845665),(530,8120705077),(531,986377388634980484),(532,4464589483686459007007),(539,85836574302007384460206100),(541,1121514518004293785),(545,210013231177775),(548,124830114095222513684111382),(549,25636249679),(550,950360138837049492),(551,115456511409787648252166188),(552,1261043631469543441),(554,45084540674077),(555,557139516568425717738950090902),(559,1787965337627672585),(560,8781663611061588770958),(568,262472305868950137102397882384),(570,7748150371563726288815945375268908),(580,188022595969046),(581,1013398431139610652),(584,73752813852667382349578387),(592,8781713155606768435381),(593,8449433042908752453794),(594,136904567431383),(603,103365100077108),(609,74961665921310322167300244),(614,8707750515283405938852),(616,1121499673590669445),(617,113260906021007),(618,1099002568255168667),(619,1099002567986659483),(624,15034196124),(626,262463237744553761984097722374),(631,53332152672281),(641,423368605099614233),(645,8412152194057900466201),(654,4026966041),(657,8302003222551192674454),(658,53330676473885),(660,7969961814378463568007),(664,77379554463065167384281233),(668,65287897924442826694860933),(670,15436906723),(674,98967321116697),(675,123159866179671),(679,1783483730447679532),(682,129757741613220),(688,436896996302168089),(691,7674624745370176069774),(692,53330676514847),(698,71939609662750368669941926),(701,8412372896833289904169),(712,1711561378957606989),(713,436896996771946521),(714,423386198091161625),(715,6778667068),(719,1639370194458083372),(722,3456996639637436611134615939193338300987605017),(723,1585320400517603353),(727,1491011),(728,1648378493358686254),(731,1035940627458949294),(733,238710573607624726),(741,3113197),(744,4464404833901908058129),(746,235302065684530),(751,544988887064780855),(753,1098977826827509908),(756,127008962633926),(764,136905574064344),(766,1153058408234393753),(775,53332152909856),(782,1751936540138848260),(784,1769950938648330244),(785,67101286662874168734933134),(786,1441249191900200992),(787,436884902009708561),(788,1751958533056086060),(789,1823994134176776196),(790,369330907263705117),(792,7748447747163028619411),(793,3416172),(794,14610298737421724516418),(795,1031424932129906845),(796,3547445),(797,227055459901495),(799,274849892430330135542183084076),(800,15301664832),(801,67103463518287554891948182),(803,13691822217),(804,3318039),(805,421967748997400592367323203096325849858072),(808,3449113),(809,3514649),(810,3547417),(811,3186971),(812,17181909173),(813,53332152680468),(814,126458870407264),(815,15034196175),(816,3547421),(817,3547423),(820,3318049),(822,3219749),(823,3252517),(825,3186983),(826,16711950551),(827,252559716987521837668862312452),(828,1013427574372507676),(829,8302016735549635264633),(830,3481897),(832,16711983329),(833,14942340130748496445506),(834,7248175124),(836,1842030525603495980),(837,32038674262801896899411984),(838,1338760365869130634451910846971913),(840,229254483370010),(842,2398346975800010735636),(843,436900846404632596),(845,114859317089171247850758164),(846,851279847053607069),(851,3547447),(852,463918594066161684),(854,9150553435095270719608),(855,8523395679382683246727),(860,3547457),(861,216060880781411),(864,1387137825643986969),(865,3514697),(866,3318111),(867,26297162157932335384018966),(868,247727118711250969),(869,229254751731762),(870,237501088940082),(871,104465886683271),(873,1387138925356941337),(874,210012559908895),(875,92919739514929),(877,855784546461016217),(880,53332622712861),(883,1099004218327728277),(885,45084339052564),(886,756685010740740136),(887,1026900988382969956),(892,80273342496832),(894,963850593599782998),(895,819735405523927094),(896,1035908187637710950),(897,684627416702812184),(901,434205),(902,5679337159514505195038023350485017),(907,1008886589873487968),(908,1720431688813174823),(909,188022998622278),(912,657604719426961424),(913,6936791010669057196179),(914,1026915284316102793),(917,991292),(918,77379554476576516559077533),(921,1117012568181407864),(922,9150409303414520447096),(929,968374537145335961),(930,8523409190178344132761),(944,1031423831812767891),(949,1040435979809628329),(959,8120721461),(969,56628540252207),(982,1823994134646661126),(989,711649014467035166),(999,8301958157414907936913),(1003,1035946675980648595),(1005,62870046294216368882516103),(1007,9002835366219214913669),(1010,3539004),(1013,8301967165713808564359),(1014,53330676531229),(1015,391848904460853265),(1016,436893148883689497),(1017,125354929758238),(1019,436900845062430745),(1025,125356540370998),(1031,169328750534692),(1045,56825417187140972093513861),(1046,63777589254200074196631684),(1052,186923755388948),(1061,126459139006528),(1066,12618009843414642122777),(1068,532369531816794499237045960839),(1070,25637543998),(1071,716156463324733575),(1075,1116972980930379896),(1080,210013633912911),(1085,35737819283485),(1089,1878056573977665561),(1092,22817841243),(1096,56631627595863),(1097,3579028655863706599444),(1098,99517413433477),(1099,104465887043734),(1100,846776247090651269),(1101,210013029589023),(1102,188022797295638),(1103,6383316631413488566420),(1104,1387141674270367769),(1105,3383639),(1106,3383607),(1107,60479649857568),(1108,98966515687445),(1109,210013230915615),(1110,3416445),(1111,53332622671904),(1112,59380138229792),(1115,32947139744644019507281964),(1116,5838905373),(1118,1396149973036736534),(1119,22817726484),(1120,2398324448454548594696),(1121,3383679),(1122,3137917),(1123,47833118375967),(1124,7674633752569565028492),(1125,689133764974657566),(1127,544953148775759880),(1128,8120573999),(1129,1099008066954502308),(1130,11275280448),(1131,6510092319),(1133,3137889),(1134,1724931989905735712),(1135,227055728476210),(1137,1531282152656896006),(1139,3416405),(1141,2629753),(1143,3514721),(1144,1261029338288168967),(1145,2398355981899552555040),(1147,3449173),(1148,53332152909846),(1149,436893148883714068),(1150,35738154696735),(1151,53330474958879),(1152,7896021699202881994838),(1153,210013029670967),(1154,1031423831812808851),(1155,3137857),(1156,92919873872017),(1157,100617462005910),(1158,544971293200875552),(1159,1035953273654157408),(1160,136350717411356),(1161,824242854582845526),(1162,113260906135695),(1163,126459139391609),(1165,1441187618577842208),(1166,134702926586022),(1167,67101249760377172994998414),(1168,1387138925356941332),(1169,16711876787),(1170,8301850071023783952520),(1171,262470492037476332793191841836),(1172,824256599686299783),(1173,1098981675319402643),(1174,100617260548159),(1175,3514711),(1177,855784545856987271),(1178,59848580340445931772117127),(1179,53330676457503),(1180,972885831676248197),(1181,9150310226421875671070),(1182,1098981675453816980),(1183,105015844151461),(1184,3416373),(1188,3514709),(1190,3449209),(1191,186921540362265),(1192,7564052382712339865754),(1194,7895967656007152246870),(1195,15436415097),(1196,1878109350535798804),(1197,1819512527466643500),(1199,127008962699471),(1202,29140413816857),(1203,66526292525078),(1204,2531388),(1205,32988905898004),(1206,35738154885152),(1207,15237402456538739040278),(1210,35737819324454),(1211,1396151622304153638),(1213,35738289143840),(1215,1040455773166428295),(1216,32988906012708),(1217,188022998622275),(1218,1031424932129833108),(1220,711652310518341665),(1222,3449175),(1223,47834057941047),(1224,3449161),(1225,1121522216464916676),(1227,968356937307963422),(1228,569517707998579912017085382804),(1230,1099008066954502340),(1231,14094852760017815920722),(1233,186922815430681),(1234,3416124),(1235,53331683147808),(1236,1387141674270367780),(1237,1121496924677243028),(1238,53332152991764),(1239,1860040527677186103),(1242,85768416796697),(1243,1396149973036736550),(1246,67102098387169056237207694),(1247,77682671420237203461447816),(1248,53332152991809),(1251,4095636594410358423596),(1252,3579091724402914983968),(1253,15301386304),(1254,188022797295686),(1255,486424498045157408),(1256,1121526064957112516),(1258,22817841172),(1259,17181909221),(1261,391843406902665236),(1262,209463743324185),(1263,12819210398),(1264,1099004218327728148),(1271,127008962560166),(1272,4503148070659668846165739286274198),(1274,9003029041897000100018),(1275,22818234436),(1277,4362510356),(1278,4362510361),(1279,8523409190731657134287),(1280,130855843790957),(1281,1540287703248683030),(1282,1031427681043259561),(1287,25501999173),(1288,15238051037014467027031),(1290,25635987503),(1291,53332152598548),(1292,369312763308326932),(1294,117661570228358),(1295,14093771891158370754604),(1296,1396146124611698710),(1298,860288146155643045),(1302,1071983720075542734),(1307,963862685744357416),(1308,63475357754257671850197139),(1309,1040423327438913576),(1310,109413689344135),(1311,33551491928950896100589612),(1313,27985068109),(1314,972869339471618183),(1315,7969808679346279424133),(1316,53332622688288),(1317,972865490711134341),(1318,16711983320),(1320,100617259835415),(1321,1040435979809603759),(1323,47832916811798),(1324,103366240837765),(1326,127008760733831),(1327,27918188606),(1328,124807187701924),(1329,124806717800596),(1330,1040432131183132807),(1331,1116992773750194263),(1332,549700692145365843257385468049),(1333,1098978926540275860),(1335,1031423832416747653),(1336,100617462079638),(1339,8301827554674377588872),(1340,66497856797758229383905413),(1342,614073573487179781710100971585),(1343,71939277558301698171330705),(1344,6494006103054195196039),(1345,7969961813278951940243),(1346,85772108734599),(1347,104465887043719),(1351,1035913683047817277),(1353,1121499673590669476),(1354,306262368525139988),(1355,306262368525123592),(1356,436886549196644360),(1357,968378385771700383),(1358,14647012062339038109700),(1359,210013231210558),(1361,968373436358566035),(1362,93694038664124370534998037),(1363,125359358943328),(1364,53332421361696),(1366,1396149973036507155),(1367,8264857501485405077600),(1368,193520556793888),(1369,2287643980713756401684),(1370,9150589481488032718968),(1371,119860593524800),(1372,62870636635070971340005509),(1373,6383334645262242160775),(1374,119996218070693340481052697),(1376,1396146124611641369),(1377,3137817),(1381,25501900859),(1383,981897982155816976),(1384,210013029670971),(1385,1441255788969967648),(1386,1720568578212225056),(1387,175926223003680),(1388,108312969494662),(1389,1441187618846146591),(1390,7932955736241568268447),(1391,210013231112254),(1392,35736275640349),(1393,7637744768021773295756),(1396,269902968788186869195566759980),(1401,127008761110703),(1403,3113149),(1404,136354743648297),(1406,1724914395572043808),(1407,423374103261970464),(1408,63472786966907651102848931733105393708),(1409,22817759300),(1410,9150553435095270621214),(1411,9445746397714998100125),(1412,1445738495661514760),(1413,25501900845),(1414,14942340134597927993410),(1416,53330340741151),(1419,25502195789),(1420,27985223757),(1421,3456759802610970293228846808983953707041439748),(1422,991299),(1425,549707643026093256057979797638),(1426,495449840583925815),(1427,11806880077555700301872),(1428,125907840303268),(1429,3579091736498884837398),(1430,8191327264458147291289),(1431,3137596),(1432,262472003526792244406432153644),(1435,972864940955279495),(1436,126455112474664),(1437,972865490711117959),(1438,11806353092076257058841),(1439,1008898681883779112),(1441,6198813158030546354216),(1442,1121527164602957921),(1444,56631359103041),(1445,8486258931975944937512),(1446,5903665252851260727429),(1448,52896666541324006669254792),(1449,6752265023136403062824),(1450,6678478045741919027240),(1451,186923754954777),(1452,1121527164602982497),(1453,10810269458237556883522),(1454,1031423832416821381),(1455,8121073726),(1456,186923352809492),(1457,12617964804669589348377),(1458,986407080079646870),(1459,69823657410009289765150852),(1460,262470492037476332793527459884),(1461,9224493560170953719986),(1462,1387141674270367764),(1463,1396151622304153622),(1464,436886549196644374),(1465,35737819144221),(1466,9187491980684071469216),(1468,1585320400517308441),(1469,11806208971389683367967),(1473,69822771817656272775520404),(1475,262474118076930293647676858374),(1476,1031427680908943508),(1477,3539065),(1479,1035927981732978822),(1480,25501900853),(1483,136904567349401),(1484,972895731106570390),(1485,1153051260737683601),(1487,11806353092075787198481),(1489,16711950489),(1491,8191327264457945768071),(1492,6510272567),(1493,136905574064343),(1494,767611684168060962188527058950),(1496,15301812288),(1498,9150292209824074612856),(1500,8120942654),(1503,968373436022988947),(1504,544971293066657824),(1505,1121523316177797284),(1506,1035953269224972318),(1507,1396151622304178198),(1512,7563957791726800871560),(1513,711647912471830561),(1516,981889732597473426),(1518,1071983720276615337),(1519,136903627546777),(1520,25501802525),(1521,25501802541),(1523,1008926177124515936),(1526,1765472083670319150),(1527,999917878961954963),(1528,2211045120615058287348242096439340),(1531,1031424932129742981),(1534,47833118138390),(1536,1040455773166313607),(1537,9187491959239500570760),(1538,3911115110478472429574),(1539,11437373172956055117849),(1540,262470492037476332793661726766),(1542,130857387704455),(1543,102762605728309663215329286),(1544,35737819152413),(1545,1819512527936544812),(1546,945817322658087977592191025183),(1548,1261037034399776776),(1550,15237433991081509568537),(1551,3210048754887929675801),(1552,27985109069),(1553,1099008066820259877),(1554,1387144423049437204),(1555,126457663250599),(1556,1441249191900143648),(1559,208913987805229),(1562,1013431426018943040),(1564,186923755429908),(1565,210014103412791),(1566,1932092070575652884),(1567,9039760383413524357277),(1568,25502244917),(1569,208914457567291),(1570,1121516718168203417),(1572,210013029621815),(1574,1711567976228552769),(1576,1639370194458083389),(1578,855784545655709831),(1580,1035947774888738918),(1583,981897982156013608),(1587,5756032705080064180249),(1588,860288145685758111),(1589,27984830493),(1591,1540278906819895303),(1592,127008962420909),(1594,102266461036706),(1595,725165861937610782),(1596,1013398437381013534),(1597,1992487067235100303366),(1599,6678405983748827086872),(1600,14905446627756126617644),(1603,10330568524684251570196),(1605,8264965591174996852832),(1606,1842008533156143110),(1607,126456051449897),(1608,1720550983878541359),(1610,8302007711304795758740),(1611,9150409306713055330424),(1613,1116978479696379925),(1614,9187491944945446731924),(1615,1099005318040944749),(1616,391858251920302105),(1617,75566866538752097593114756),(1618,824244503850426503),(1619,96218610188421),(1620,1116971880478351369),(1621,9150301217023463555192),(1622,127008761045158),(1623,9150598491985956544632),(1624,9150598493085333971064),(1625,136354877866085),(1626,436896996973273113),(1627,67102098400679855119319182),(1628,6678505071188846551193),(1630,125354526957592),(1631,9002826355171669549204),(1632,210010882039847),(1633,25637412974),(1634,127008761176239),(1640,7342628397935618048132),(1641,8486322021958314688646),(1643,3210102794233623814164),(1645,11812544675),(1646,69822218365786218780942486),(1647,15435866176),(1649,1026943871618064480),(1651,136354877866025),(1652,16643825728),(1653,15436030016),(1654,1026904284836732952),(1655,1035953268821663768),(1656,1035953273653952553),(1657,8264843959344669401113),(1658,127001042673703),(1659,9445746396065931976861),(1660,126458870366249),(1663,1035920283876139038),(1664,1873533183275270192),(1666,6752292051881731285145),(1667,12986944728736788373565),(1668,74959046177398833338679416),(1669,126454038077464),(1671,1062975419832369284),(1672,1261043631469527057),(1673,136354743648359),(1675,614083547383473059176660385912),(1676,702645111263600673),(1677,65287897906426778783719557),(1678,126454307168284),(1680,125359358795872),(1681,1026913084621398046),(1682,1035951070872805472),(1683,1026906485067948060),(1684,15302197369),(1688,15436906617),(1691,126456051998774),(1693,1026900988382969977),(1694,125354527105048),(1699,945892579249729309272317460512),(1700,12282257558),(1703,557121078272726585324201902213),(1705,66526963810336),(1707,14905446628856040898589),(1709,193520556679200),(1710,1441187618040913952),(1713,418470887030793752442518601744),(1714,125354795540508),(1715,126454038732824),(1716,210013633626159),(1717,57732960169641026544533534),(1718,77379554490089513994674321),(1720,571996610428368013457378934919),(1721,15436906560),(1723,702640713217089569),(1725,819747495520755752),(1726,126459139768406),(1727,125358687854678),(1728,1013427574171172950),(1729,711647910324084761),(1731,117659019452502),(1732,194065949990917),(1737,17614218290707897344691027106951602199),(1739,32038858784290777862602780),(1746,1099005318041018564),(1747,8191322758108935544991),(1757,980554900497293900763814707232),(1759,23623114831),(1761,118209782268051),(1768,14094321365498490183745)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2675448 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14ec110833f16b1 0x5fc32c819b0bde 0x146057805100ff 0x3dc07780ab0989) (w 0x6d40bf80a9028a 0x2aa057c19b0a26 0x32fc12382d3194e 0x21141448aa3040a)) (q (w 0xcbc420803d1396 0x1440cd85ef0002 0x2aa01ec17f037e 0x298c10f84c51546) (w 0x2a40a28b45015e 0x5fc0cd8513036a 0x131408a8ca28157 0xd8406780f701de))) (q (q (w 0xecc65f8cdb060e 0x2ac2d485b50b7e 0x17bc0a2832f0512 0x1441c88513036a) (w 0x77c000817f0cb2 0xf6054819b007a 0x27d455b89511325 0xecc34e830706be)) (q (w 0x14ec5ac895f0b6a 0x1ffc2c9816d1082 0x17bc0e081df0fb2 0x2a41c8819b02fe) (w 0x1692055c001065e 0x2adc3538655085a 0x184c18389f50e9a 0x16a41d98aa9114e)))) (q (q (q (w 0x5b44af853b16b2 0x16bc42487ff1082 0xe440cd817f0bde 0x2ac000832f0152) (w 0x264a057c051007a 0x12342624115833a 0x124400a811282d3 0x33c0f481ae8227)) (q (w 0x44c4c9811512a2 0x51429d8b6b02d2 0x66c28981b50bde 0x419782890152) (w 0x5fc183803d0156 0x1441af836106ae 0x20341e682aa8227 0x2ab4089816d0436))) (q (q (w 0x30ec3a686a70caa 0x5fc2d485b30766 0xcbc05483910a26 0x14401e80ab0002) (w 0x632089c19b015e 0x2d640b6821b101a 0x144c0bf85af0226 0x419780a90722)) (q (w 0x2bc028803d0156 0x2a40a285470336 0xf60cd8513036a 0xdf423487a9050d) (w 0x1ae447783c10a3e 0x26d461d874d0e96 0x2a401e8001073a 0x5b40cd8b590b52))))) (q (q (q (q (w 0x5fc0548321093a 0xc1c4fa40518336 0x16d46d28ab70522 0xf6c5e182270b66) (w 0x1443ec879d1532 0x1bc0b6853b16b2 0x2a401e817f0bde 0x146190849d0336)) (q (w 0x2d642d48193080d 0x1e5c3ff80a90002 0x2a743798dba8157 0x239c234846500d2) (w 0x2d5c3f88a9916e2 0x16bc055821b07be 0x144c0bf8001065e 0x203424e80a9136a))) (q (q (w 0x1440cd803d0f2e 0x103c47d40518642 0x256a055c3df152e 0x2924586825f056e) (w 0xf341b4836f06f6 0x1e743d4839d12da 0x16bc05580cf01b6 0x1e92055c9b5065e)) (q (w 0x1fc05588450a4a 0x2a401e85ef0002 0xf6028817f0336 0x2592028c2dd0a9d) (w 0x2a401e800105f2 0x13241ee8b6880ff 0x184c24b849b1b7e 0x230c4a488ef0c22)))) (q (q (q (w 0x83418d86930d32 0x16a428e837f13c2 0x16bc2f6853b16b2 0x38400082f9065e) (w 0xf405489fd1092 0x13a41d48bf08157 0x36fc30886130c0e 0xcbc2d78b450b52)) (q (w 0x2a7445e40af8002 0x166c242863516d2 0x16bc6df86070baa 0x239c37986a7065e) (w 0xbe40c389490e7e 0x1b6431c86d30422 0x2bc29a80e113aa 0x1bcc36888c31092))) (q (q (w 0x8444a4873f11ce 0x18e445083710da6 0x3844fe89d50db2 0x211401e80010152) (w 0xf405489fd0156 0x1a644a4849a8157 0xddc45483df1142 0x4189879d0f4a)) (q (w 0x502057c03d0152 0x45617c811386ee 0x14b40e086c90915 0x4564ff8115186a) (w 0xddc48188830e8d 0x141c28187b70f82 0x17642ed811509ce 0x2a400085f90c32)))))) (q (q (q (q (q (w 0x2be05784bb007a 0x210c1bb851d0151 0x210a057c0af007a 0xf400082f90226) (w 0x2bc25280af0a76 0xf203fc07f0156 0x1fc42080a913fa 0x23cc2cc8c2280ff)) (q (w 0x1022055c377139e 0x175432a86dd1292 0x38424186cd0d96 0x408782f90b1e) (w 0x2be054807f007a 0xe941d4837f170d 0x1a6460383391142 0x5340328c3d0d4a))) (q (q (w 0x43c17c855b190e 0x2a403f803d0002 0x2a401e80e1015e 0x31bc27c81188227) (w 0x3842418839113a 0x193c32688e71146 0x43c01e855b0226 0x1fc05780a90002)) (q (w 0xf61ed869a8003 0x1be203fc1d318cd 0x267a054c1350276 0x8d2057c8a31186) (w 0x14c43968c5f09ba 0xec412b41138976 0x1bb41868345068e 0x4a45a6411596a6)))) (q (q (q (w 0x3740a6411983d2 0x8f419d406980d2 0x8f411f84e4826b 0x112c34889268283) (w 0x164414f83ad0346 0x1854395851b0a2e 0x23bc39488ad0c0e 0x1c9c46183a70e5e)) (q (w 0x2020a6c4f30bea 0x85a015c0b50056 0x4408408189e6 0x64c4b641699016) (w 0x17d4408416d8ffe 0x185422988e2830f 0x1ca439388e71186 0x1d620c4c5f516be))) (q (q (w 0x7040e786190226 0xddc5b986950f2e 0x7140b641138ffe 0x2aca0c6c7ff0f2e) (w 0x3cc3bb819b8396 0x2014089817f031a 0x1ffc1d580cf022e 0x33c1d5819a8227)) (q (w 0x44c408419b8ffe 0xfc49b88070312 0x1ddc0798b4302fe 0xeac3ff818d0336) (w 0x317a089c0cf101a 0x1f5c376418995c6 0x14e423e80890482 0x7640f087970eb2))))) (q (q (q (q (w 0x12fc3ff80010382 0x248c36d418d8256 0x6344bd83911af6 0x1ec44fe8777097e) (w 0x6363ff893706ee 0x1ec40cdc3a311fd 0x5fc5ef877703be 0x4320cec7ff031a)) (q (w 0xdbc51f86130af2 0x4360ef897b06f6 0x4341c88a9b1af5 0x6840b584e9161a) (w 0x2f7c3bb81df033a 0x2034400818d02fe 0x10b43ff80011016 0x43c53587fc831b))) (q (q (w 0x45a5419d81fa 0x1ffc0c688050347 0x68e0d187fe831b 0x1bcc0ef8a370a35) (w 0x20143ff88bf11ce 0x6be079817e8353 0x5fc07981930c15 0x22fc4a4873f13f6)) (q (w 0x1ff20dfc0cf0ffe 0x1e5c0ec81ad02da 0x5fc07981930ffe 0x1ffc0df880513f6) (w 0x225c0bf40f3819e 0x6a606781a8835b 0x1ae43318171023d 0x121c242837b06de)))) (q (q (q (w 0x1a5c4e486fb1b12 0x2c208fc1df0a36 0x1b6423b86b90c4a 0x1204246849718be) (w 0x60c08f84e70972 0x2a1451e804f00aa 0x242c5388257007e 0xcbc44b83050722)) (q (w 0x33c000880d1002 0x6a424e87ff03be 0x2c607e87770a8a 0x6dc0bb818f0311) (w 0x47e5aa81e9011e 0x2c43fe81df02d9 0x33c3ff81dd0eb2 0x5b60c680f30eee))) (q (q (w 0x7a408f808f196d 0x3f42a2816d16aa 0x2c43fe81130f62 0x33c3ff81dd0eb2) (w 0x47e0c680f30eee 0x44c08f84e702d5 0x203440080b10ffa 0x1d640ef80011016)) (q (w 0x1ddc06787ff03ba 0x18ca058c18d01e6 0x1194327808b15d2 0x224c0a5848507be) (w 0x20040588a19152a 0x1ffc0ef80cf101a 0x23ea045c0f30eee 0x77c04583dd08d2))))))) (q (q (q (q (q (q (w 0x1ffc06780f30eee 0x200403284048117 0x1ffc000880b101a 0x2c41f184108163) (w 0x356c23486f51322 0x12fc3bb83cd07ba 0x4405880d1002 0x5fa058c4130ffe)) (q (w 0xddc0da40f397be 0x2c46ad86f3134a 0x11c4cc40b18ffe 0x1ddc09584bf0fae) (w 0x77c3d887970eb2 0x7040e881d903c2 0x11e3ff80010f9a 0x269a089c1ed1a35))) (q (q (w 0x11bc0b081e70326 0xfe437681130eb2 0x4ac62f87d70a1a 0x22c0238001188a) (w 0x1ec2089c4bf031a 0x44e3ff811311ae 0x29aa08fc8d70ffd 0x4320b6c5ef027a)) (q (w 0x35ec554816b161a 0x2034000880b1002 0x47c3d8816d0ffe 0x2c408987770a8a) (w 0x5fa023c08b008e 0x68c402408b8612 0xddc4b640b1808e 0x44e268817e821b)))) (q (q (q (w 0x47e3f286610315 0x5fa0b5c38702fd 0xc940bf416d8432 0x626194817e82e3) (w 0x5fa0c5c89502fd 0xcac0bf418d864e 0x68e44c817e831f 0x5fa07bc0f702fd)) (q (w 0x3b40bf40ef81de 0x3d607a817e81db 0x5fa0d4c5ef02fd 0x87c0bf41bf8be2) (w 0x806182817e83bb 0x5fa102c30702fd 0x8840bf4211870a 0x866113817e842f))) (q (q (w 0x8aa10dc22902fd 0xc4c118421f8626 0x89618982248443 0x1512113ca9302fd) (w 0xcf40bf42298626 0x8b64df817e8457 0x5fa118c69d02fd 0x19640bf42359356)) (q (w 0x9ae52c817e84bf 0x5fa143c5e302fd 0x29c40bf428994d6 0xa9e537817e8543) (w 0x5fa155ca6102fd 0x2a8c0bf42bd94c6 0xb4e3b0817e859f 0x5fa16bc93d02fd))))) (q (q (q (q (w 0x2d540bf4305950e 0xc2631b817e860f 0x5fa18dcb8902fd 0x2d740bf4321977e) (w 0xc962fe817e8647 0x5fa193c63102fd 0x24140bf4329930a 0xcce541817e8657)) (q (w 0x3ea19aca4702fd 0x2fdc0bf40fb8626 0xcf663f817e8673 0x5fa19fc72302fd) (w 0x32e40bf435b940a 0xd8e495817e86c3 0x5fa1b3c76b02fd 0xe3c0bf42138426))) (q (q (w 0xdce492817e86d7 0x5fa0cbc313032d 0x3140bf43139706 0xe06250817e818b) (w 0x5fa1c2c90b02fd 0x24040bf43878fbe 0xe4e226817e871f 0x5fa1d2cc7102fd)) (q (w 0x244c0ae417f833a 0xe9e5338872833b 0x71a1d6c57d10d9 0x71e309861508a6) (w 0x1bf21d9cb611b25 0x21b21e4c1390266 0x63a1e5c0010b02 0x155a1f1c2050422)))) (q (q (q (w 0x38c38142bd857a 0x7ac58340e38242 0x724044879c83d7 0xd2a1f2c1a10386) (w 0xe425785a90946 0x1f6429d89ef17ba 0x28ec4148001109a 0xc44414403984b6)) (q (w 0xb5404f82d10a06 0x1e745e880b300e6 0x7241f281c305e6 0x11e43db84e70382) (w 0x21140008ce8813f 0x2adc04f86c90072 0x141c3db85050a02 0xeac1b388288073))) (q (q (w 0x139c5dc409f8722 0xe404f8001109a 0x213201cc5070f6e 0xe601c800111aa) (w 0xe4a04fc6190649 0x1eaa0e1cb2d0262 0x11fc01541c98cf2 0x126c21a864a8057)) (q (w 0x15fc4394311892e 0xd2e0008d7c864b 0x8b619589550459 0x8cc0f089090ec5) (w 0x21a417c89750156 0x21cc2f6839d1b02 0xd62055c873045a 0x31d40ac815300aa)))))) (q (q (q (q (q (w 0x5c466982750546 0x85c4aa82790312 0x27ea0a9c7e30656 0x1ef40a981598506) (w 0x2ac2f385ff11ae 0xcbc00081450bda 0xd2c4398d8110d2 0x562055c8731082)) (q (w 0x97c6c08869028a 0x2ae42088730156 0x9e40a9c20d12d5 0x3961ba80e505e6) (w 0x46405684771229 0x33c0ce80351572 0x9e41bb820d12d6 0x1e840f982f31212))) (q (q (w 0x2ac417807d01ca 0xddc4d340359082 0x1d8c237884103c2 0xd66c08869006a) (w 0x3d41c789131251 0x244c14440e58402 0xd40d480e5070e 0xd643980ab105e)) (q (w 0xd440283cb10e5 0x2ae19c8912806b 0x17d2072c5890069 0x22c0c640818102) (w 0x6760d781668233 0xda418d81af040d 0xa0e15586e6845b 0x396072822d1009)))) (q (q (q (w 0xefc1c88933164d 0x17d439886b90dae 0x85c0728035071e 0x1b5a116c32b12aa) (w 0xc6e10b832b12aa 0xd45c586b9164d 0x85c116832901ca 0x23ac01a422d8636)) (q (w 0x7440fd88688637 0xefc1e0876305b2 0x232c1cd831b078e 0x1360048053009a) (w 0x17d439886a716dd 0xe3c0c482f701fa 0x8b4402882f009a 0x1360df803501ca))) (q (q (w 0x232c427886f0851 0x20bc01a804d0436 0x8b46c3404d8156 0x271a029c841006a) (w 0x162443940ab8afe 0x168c10c855481cb 0x215438c816e83f7 0x230c45184ed183a)) (q (w 0x156c4ab416f81ba 0x7c60f8852a8433 0x18a458682c5153d 0x36fc384870f15d2) (w 0xe8c57e422d8b3e 0x2e8c40342c58daa 0x25340c3431b8162 0x309a0c3c6150e92))))) (q (q (q (q (w 0x7bc1c5834908ae 0x35ec1d181310f62 0x201425e81870722 0x18520c3c8110006) (w 0x1cbc46188ef1a0e 0x201c39585f50e4e 0x1ddc18d8811030e 0x11c40341878ab6)) (q (w 0x8a412f4047894a 0x204405888070c32 0x11fc6b642198432 0x11c4ab88108657) (w 0x1ffc10c8186808f 0xd3c14f822c830f 0x1854395828d0b22 0xd3e0708d108433))) (q (q (w 0xddc070803d03f9 0xe8c3ff403d915a 0x17d439388c30c2a 0xc40285070f62) (w 0x18540628d7a83fb 0x1c9c31c88c3007a 0x20442fa87310e52 0x202c3bb87ff0002)) (q (w 0xe2404e4359830e 0x25fc0f78b67037a 0x35ec3d88af30262 0x18540fe83910746) (w 0x1c9c461853b0f9a 0x1ffc25e895f0bea 0x44088003100a 0x2761ac81871016)))) (q (q (q (w 0x23bc04e8219100d 0x1c9c39788ad1186 0x200440685f50e52 0x202c00088110a7e) (w 0x35ec5af409d830e 0x61e2d480011022 0x61c0fec4250189 0x20420c3c0011022)) (q (w 0x8663ff800103fa 0xa1414685990701 0x61c10c85f50e52 0x86600088110ffe) (w 0x5721acc4bd1659 0x1a038c071025e 0x864023400781c2 0x2740018b3e808f))) (q (q (w 0x204210cc047100a 0xf218dc2190636 0x1d641a7864f1282 0x1ddc30c836504be) (w 0x201c3ff84e70636 0x27410c88110162 0x13040f78b74807b 0x1cf447b89a30eee)) (q (w 0xf43cb81930c16 0x2c440384fb0f62 0x11c40282191022 0x97a01ec09d09ce) (w 0x129430c88051172 0x64c39540478f2e 0x2012023c0471022 0x276408800312be)))))))) (q (q (q (q (q (q (q (w 0x1ec41c583f71671 0xddc0e187fd0852 0x1414400880d0e56 0x12944084193897a) (w 0x12f41fc8b430326 0x137426d8c5f0a0a 0x20420c9c047007a 0x20120e1c0031746)) (q (w 0x317a0c9c1c30326 0xf426e84db013a 0x70e01f88e2813b 0x86640680cf060e) (w 0x11c408809d1671 0x12541ee8c4c813b 0x1b7438788e7115a 0x120c3548b630f5a))) (q (q (w 0x32846b5431b87e2 0xc6c3fe83050612 0xfc25288050906 0x8a429f88010f9a) (w 0xd3e000880b0eee 0xc8c08a8ca10f61 0x43bb82290402 0xcea08ac483069e)) (q (w 0x1ff418d823f1af6 0x280c37186a7022a 0x2004402848302fe 0x440581bf0a7e) (w 0x8a404e834f060e 0x12940c98777008e 0xf745ad4047813a 0x126c0148215090a)))) (q (q (q (w 0x239c07081d5092e 0x8ec1c1409d8e52 0x45608583510676 0x1164db80451179) (w 0x2042023c0470ffd 0x11c40380b1084a 0x1cac408417f8ffe 0x64e02388070162)) (q (w 0x303426783210dd9 0x61c26f821b145a 0xf432f8da50aae 0x5fc0df8777008e) (w 0x10f401941878a76 0x61c019c4e1006e 0x7cc0d7819306d2 0x1cbc47781ff0eb2))) (q (q (w 0x2c4408817f0bea 0x11c01e84e1100e 0x2c440889570eee 0x5fe3ff8047100e) (w 0x303c2e98aa50209 0x45454f8c05092a 0x1ff41ca8d9701a6 0xa7c1b4880d05ae)) (q (w 0x1954353828d0e56 0x1ca445688e70e62 0x23bc6df87271186 0x2c440885f50e5e) (w 0xdbc082822c822b 0x6fc10c811503be 0x230c4778dbf013a 0x1c9c39788e7115a))))) (q (q (q (q (w 0xa342fa829f0e52 0x14fc400880d0e56 0x204401e84e10306 0x5fc02388070162) (w 0x11e10488e2807b 0x10624d842f0081 0x5a2058c9f7031d 0xf44048d290af2)) (q (w 0x36c0e98cd6807b 0x462c41058906 0x140439941158e66 0x161c600803c82d3) (w 0x230c66089b682ff 0x34f20c3c3a9114a 0x1e220c9cd67018a 0x1e3a0eac0010af2))) (q (q (w 0x7f46b342098afa 0x7f63be85830f0e 0x187210cc35b0079 0x2eb2080c1010216) (w 0x4045108c190086 0x10e14d866b0ce6 0x4061d480051901 0x10a019c033033d)) (q (w 0x1cc435386550c72 0xc41742298bea 0xaa4594422d9062 0xbe4021423b801e) (w 0x8a617c82288087 0x8fe25e8bfd10e5 0x104214fc377118d 0x30140f1846b014a)))) (q (q (q (w 0x13d424f86670c6a 0x2f1c63789030222 0x1b743a383c1077e 0xa14359869f0d7e) (w 0x120c1bb80e701ae 0x263c5d4829f1172 0x160401e40a593f6 0x78e02987828223)) (q (w 0x21d213cc2790079 0x16242c1803d05a6 0x13f427b89268553 0x17642f3818c85a7) (w 0x85e10b803c85af 0xc1e076808b0311 0x1db208cc0ed0231 0x11bc47d431b866a))) (q (q (w 0x4bc433433587be 0xc1d3434f824a 0x1cac43e4351893a 0x120c27680ae86b7) (w 0x21f21b2c8bf0da2 0x1d401e43678afa 0x409287d680eb 0x9d401e4125897e)) (q (w 0xb3c038886684eb 0x1c60958b4d035e 0x1eea1bac00110d9 0x7221c1c7910426) (w 0x84c0ee87a3046a 0x1ef400187c88427 0xc6e18d8866870f 0xe260e981c50ee1)))))) (q (q (q (q (q (w 0x31e1c480c70edd 0x26243df81cb0f09 0x1c5c0ec801a8713 0x7640e88790872b) (w 0x346467987848737 0x6c0e287ba8753 0x1ef21e3c0f501da 0x7141c343cb8006)) (q (w 0xe1e26084bd0392 0x1eec0eb80770ea5 0x1dc3a843e58f22 0xf940e281cf0036) (w 0x58459d81670246 0x29141a3401b8382 0xe1c00d83c7194a 0x1db200dc1c10402))) (q (q (w 0xd1a1c3c7630006 0xf9610083c7809e 0x1baa1fac01b0252 0x255c43984058906) (w 0x75c1c3808f126a 0x57460180cf0392 0x299418083ff07ea 0x4840e082010fd6)) (q (w 0xfd600d8129028a 0x12f44338003071d 0x59460180f501da 0x1cca1ffc12902ba) (w 0x109c1b5838f0006 0x56c20d842101c6 0x48419780f501da 0x14c6bf40e3828a)))) (q (q (q (w 0xe321c7c4bd0006 0x22140df8119050e 0x120c1be817d0b2e 0xe3c4338873064e) (w 0x1dc26084bd0392 0x12f40e481d7070e 0x38c64a83930982 0x6c09483f507fe)) (q (w 0x255a00dc1c10402 0x2552071cd29018a 0x12f41b980e30006 0x6bc1c98a39192a) (w 0x6b2071c01b0252 0xf94433818b18d2 0xdcc1c98a3901c6 0x5140908129193a))) (q (q (w 0x1c92071c01b035e 0x6fc1b089df04d2 0xa2415081ad068e 0x6bc0a281210402) (w 0x5f6071801b0233 0x109c001836b0e65 0xce4026841b0842 0x4b409881450242)) (q (w 0x73c18d404d8246 0x244a134c1c10f92 0x73c1e5431b8006 0x9a418d8077070e) (w 0x4b4091815706d6 0x5f6071817d0262 0x13409880031afd 0x6bc0e0817d02ba))))) (q (q (q (q (w 0x8fc3e4404d8036 0x59c07e84c1009a 0x6bc071817d02ba 0x1f0200dc1c10036) (w 0x419c87c30af2 0x3f45fe87c90f76 0xd4091812d0252 0x7443dd404d8262)) (q (w 0x2f4c21140e38e2e 0x7441098ce282fb 0xce407a8131038a 0x48c071817d009a) (w 0x84e00d8129025a 0x1efc0ec83831a45 0xce40be804d0426 0x4a4096812301c6))) (q (q (w 0x75c3d1404d8036 0xa841b08d770eca 0x3d40ae8077005e 0x6c0a281210382) (w 0x28e438b40e3809a 0x6bc0ae839307ca 0xf94154871683af 0x8fe0d482888427)) (q (w 0x38c0ae821310fa 0x84e00d81c1009a 0x442134c40510d1 0x299443b8269065a) (w 0x84c06780ed072a 0x8043df81d70f46 0x38c026801b0382 0x299419689568223)))) (q (q (q (w 0xd943d041d78402 0x1e9c06781d70427 0x75e0d7820114ca 0x75c3d584bf0425) (w 0xe545328b370f4e 0x6bc076839b1aee 0x13400d8201019e 0x24420ebc1d901c6)) (q (w 0x7840ec832f1ac6 0x13408881d7047e 0x1db403884c28427 0x6fc69440718f92) (w 0xaa60ae807d0512 0x5f41f28a390e41 0x8fc10980710552 0x7840eb815d0726))) (q (q (w 0x13400d81c10222 0x4640ae407181c6 0x7140e887a3035e 0x6c02680710342) (w 0x72c0c9801b8382 0xd041968cfe809b 0x31469140718402 0x123c19340e384ae)) (q (w 0x38c0d187bb01de 0x38e00187bd070a 0x4dc3dd80f71055 0x7041db835f01c6) (w 0xda400187bd1b06 0x13400d87710e56 0x21413580ac81c7 0xb4416481370f76))))))) (q (q (q (q (q (q (w 0x1cac1b480e30542 0x1ef40388d830382 0x13400d87710006 0x38e5298bc4815b) (w 0x38c11881a31a45 0x4dc3dd80f7054e 0x1ef403880ad035a 0x1343d782010006)) (q (w 0x9ac6a78194809b 0x23241184071810a 0x21463481ad00e2 0x2b63f180f70316) (w 0xcfc37e804f0fb5 0xa846348231010e 0x2b41e481ad068e 0x11fc10080030fc6))) (q (q (w 0x1342f981c1070e 0x2b600d819303b6 0x33446d3882d1a51 0x6b4634818b0612) (w 0x4f428382cf1a92 0x136100804d015a 0x2b63a781df0ec9 0x38e0ed81e10f09)) (q (w 0x80438182f110b1 0xd0419689168223 0x21c08881df0e2e 0x6b4634818b0612) (w 0x80409e82cf1a92 0x38c05683890382 0x3492088c01b009a 0xcfc38b8abb14ca)))) (q (q (q (w 0xa8463482310316 0x4663f38201035a 0x243c67183eb0625 0x322c07b82a712ce) (w 0x21a4100811901fa 0x2b4088819303be 0x6c026838901c6 0x89c49f8a80809b)) (q (w 0x3bc11880870e2e 0xa8463483af01ee 0x21f40d6823f068e 0x89a088c2010fce) (w 0x21c55d8a81045e 0x3dc19e82310612 0x8fc1a382a118d2 0x77c090878f035a))) (q (q (w 0x60c0e082010222 0x38c0568389009a 0x2d441a141118036 0x2146348231005e) (w 0xbe143818d0312 0x1e3c19e87030352 0x4660c182010242 0x322c0d480f7005d)) (q (w 0x4640ef87e710fa 0x2b408881390266 0x704100838901c6 0xaa017c04d0036) (w 0x24c09c8243058e 0xae10083b10686 0x325a038c0f700e1 0x1c61188071063a))))) (q (q (q (q (w 0xac038831d0ff1 0x1f240e5878e8057 0xbc015831d00e3 0xae00d804d0382) (w 0xcf438182a71979 0x1e243b881390266 0x1e3c3a78001039e 0x1340c1801b0402)) (q (w 0x15e43b340938056 0x1da407b82a7015b 0x4e409980010e42 0x24c0ed8d830eda) (w 0xae02682010056 0x352463483090159 0x1db400081ad0ed2 0xac02681db1b06))) (q (q (w 0xf41848cec8127 0xcf43b8824918d2 0x8fc0e78789068e 0x1e3c3a78001035a) (w 0x6c10080930242 0x24e015804d0306 0x186405a89d7045d 0x154124822708fe)) (q (w 0x3dc19e8231009e 0x1e3c11f83470542 0x6c0e082010242 0xac017804d0306) (w 0xc7401740ad8126 0x32c404487da81c7 0x159c6348a690d9e 0x44623f87f9011e)))) (q (q (q (w 0x8c40c5833f10cd 0x4440d683b118d2 0x72c07187c90ff2 0xbc0158093015a) (w 0x1e3a015c1c1009a 0x19e2017c7ab03a6 0x445ec81b70a0e 0x232008c08f0272)) (q (w 0x804008841d078e 0x11fc04781390012 0xea40e081d300fe 0x64c00d802b018e) (w 0x2a1411f40118036 0x31c09c8011005e 0x4e40d6801b0056 0x4600d802b018e))) (q (q (w 0x1360d6813d0cf1 0x31a046c0c51a4d 0x74c00d83a9009a 0x23412b404d8056) (w 0x2804303408d807a 0x16a404682ed08fe 0x17d439488ad16be 0x31a41d88391070a)) (q (w 0x13433c813d0f2a 0xea406381d300fe 0x64c008801b0056 0xc741d440118036) (w 0x6c0158011005e 0x6e20a84fe8023 0x1c02015c1f31699 0x82c1f3404d8afa)))))) (q (q (q (q (q (w 0x2ac4580407f8bda 0x1fc1e9408d95aa 0x3840df407f87d2 0x166447385530936) (w 0x4842fa828d0e52 0xf4c1ed807f10ce 0x1fe1ec8ad907d2 0xf22049c50d174d)) (q (w 0x4cc51c40ad827a 0x38e26e8236818f 0xaf2088c58b116d 0x72c5bd4119837e) (w 0x4e62c58ae88267 0xf2081c4ed0205 0x5b401e417d85de 0x64e179803c82db))) (q (q (w 0xf20cac2e90079 0x1f401e41a384da 0x1ee03d803c80fb 0xf203cc0790079) (w 0x77401e407380e6 0x746121803c838b 0xf20e9c2450079 0x93401e41d7848e)) (q (w 0x7ce125803c83bb 0xf2105c21d0079 0x92401e42138446 0x88e138803c843b) (w 0xf2117c26f0079 0x96c12a403d84ee 0x8fe12d8256846f 0x11d210fc25b043d)))) (q (q (q (w 0xa5c15d42438b16 0x155a122c90d0782 0x1be2123c1bf042e 0x91c2fa8729050a) (w 0x9262c483d900fe 0x1bfc0568c690689 0x18e418b89a905ee 0x1be41bb86090e82)) (q (w 0x16643dd849d048e 0x155c10689d1055a 0xf6412488670bda 0x92408a858100fe) (w 0x92621084270836 0x27442ab82ad043d 0x3f42dd421f8bda 0x14441eb83d50972))) (q (q (w 0x1bfc1d58b5e8497 0x15c42b681f30b52 0x9241ea804d07b2 0x92c123404d8b12) (w 0x45438181cd0b02 0x108421384a517ce 0x17b42ab820d0836 0x68403f886707b2)) (q (w 0x9264338b970492 0x922125c1f30ae1 0x91c377404d809a 0x9360a281208493) (w 0xf6403f85830491 0x13469d42498b12 0x2ec12586fe809b 0x1bf42be870109da))))) (q (q (q (q (w 0x9341ea83d9009a 0x13433d40bb8b12 0x109c21080bb0e2e 0x54a026c24d0836) (w 0x7b40b38279019e 0x7fc567819300fa 0xddc305873f11de 0x1be446b87bb036a)) (q (w 0x484213841b0842 0x219c5d18717028a 0x2d2437e40bb809a 0x2e8c38b80bb097e) (w 0x219c00086f90e02 0x2d2438b40bb809a 0x1c0425f84c10dfa 0x13443386f90002))) (q (q (w 0xf6410f857a8243 0x403f87010176 0x6c205dc04d10ce 0x2ec0da415384a6) (w 0x136090804d10ce 0x1be205dc5790ddd 0x136026870313fa 0x48600085810e01)) (q (w 0x1fc09082470175 0x4380804d07b2 0x134124407f90ce 0x285434540bb80fe) (w 0x29da0b3cc2f0243 0x6d60c981b183ee 0x1a433b4085810a 0x8ba024c04907e2)))) (q (q (q (w 0x2ea10fc19303e6 0x18aa124c07b1b86 0x221a11cc7ad0472 0x211a125c88d0002) (w 0x654148424d8002 0x14140b4425382fa 0x2dc02580b282d3 0xd241c886148097)) (q (w 0x230c0f9844901fa 0x2de03a80ba8167 0x203c18c80250429 0x19b413e837105f6) (w 0x14a407580ba804b 0xd22075c3b51496 0x59210ac21d027e 0x5e4187425580fa))) (q (q (w 0x95e0f9874282f3 0x94a12dc19304f1 0x9ae3a1803d0616 0x1d0c21d8459184d) (w 0x12da136c001165a 0x922137c0f5038a 0x432e424983e6 0x293413bc87504e3)) (q (w 0x6bc13487a284fb 0x2e3c13a4269819e 0x2abc109828784f2 0x1d2c6e88129024e) (w 0x15e45018875125e 0x443b80fd02ae 0x49e13e84831086 0xd241a38a250079))))))))) (q (q (q (q (q (q (q (q (w 0x55e0e88290807b 0x1efa154c17d04f1 0x21dc1f8884302aa 0xaa2156c4830002) (w 0x9fc000825900ea 0xaee0be822284b3 0x1794063425984b2 0x17b42d187a30aa6)) (q (w 0x9c411a88751172 0x87438b82a902b6 0xab413e82590576 0xa440e9807e818f) (w 0x9a40c482050116 0x6a442185f30fce 0x9660e88d0482b7 0x56c134c39d0149))) (q (q (w 0x51424e887910a6 0x31c12c88311086 0x9d20adc7e7055a 0x6a4183807f00ea) (w 0x88a13ec15b0be6 0x9f40ad88430572 0x20c4634834884fb 0x1f9c063815b04fa)) (q (w 0x3482063c2ad024e 0xd24634815b8416 0x443b87e71062 0x5d404b807e84fb) (w 0x1fe0dc81bd02e6 0x139c03f83910149 0xe7c34988a3139a 0xbe431683170f46)))) (q (q (q (w 0x21e43f3885306ee 0xfc442185f3028a 0x684241800110ee 0x1fc10b8d2080ff) (w 0x49c000887702b6 0x1fe063820d055a 0x20c413e815b04b1 0x1f9c15680c700fe)) (q (w 0x1fe093800110ee 0x443b82131a41 0xfc40aa409780fe 0x296241800110ee) (w 0x1efc154825904e9 0x1ec42187e7014a 0x25c143809700fe 0x403f800900f6))) (q (q (w 0x2600088770b02 0x85c194407f86ce 0xe4452b87be812f 0xd1c1a180fd0252) (w 0x1fc43b81f30402 0x296212884280ff 0x1624004887d00fe 0x182a03fc00910fa)) (q (w 0x90c30340c786e2 0xe74481829909ea 0x1cc435c88531086 0x1ca4610853f115a) (w 0x20c42fa87271186 0x2a9c004887d00fe 0x2482004c00910fa 0x27ba013c029004e))))) (q (q (q (q (w 0xf413a402983e6 0xd0c1518222807b 0x49e03c825a80ff 0x9e20adc3a11ad1) (w 0x74c027829102da 0x6e60eb8cac809f 0x3c00a80190175 0x168c0be85cc801f)) (q (w 0x6610b8554802b 0x132027c04f0445 0xc34026c07500f6 0x87409f83848487) (w 0x9660048868827f 0x96e0ef80110ef5 0x126c1b480cf0065 0x239c1ed8037134a))) (q (q (w 0x9f603d80ba8067 0xf8c0ca804f04f2 0x6fc18381af06c2 0x89415a42a9842e) (w 0x82c2aa80370066 0x3a112c17d0b46 0x179c05842ad812a 0x6fc2aa855307b6)) (q (w 0x67215ac5990163 0x4c05d419d83ea 0x9e2006c017001a 0x174143401380c2) (w 0xda415a401784ea 0x15c41fe82d480bb 0x1e1215ac9150ade 0x92401e42b984b2)))) (q (q (q (w 0x14ec4bf81f30262 0x95e10082568493 0x1b9c14882050311 0xe9410b81bf0372) (w 0x5c215ec00d0a76 0x29c48642c7840a 0x105c34182510732 0x195419785af08ce)) (q (w 0x11b40ef85f50e62 0x1cc09d805e814f 0x63a02fc3fd03ba 0x27d20eec0f714f2) (w 0x31443a4251840a 0xb262bf858510ee 0xb4614283771a01 0x2602174cabd0a9d))) (q (q (w 0xdec5e042ed86ee 0x1b434642ef85be 0xbee10b822e85e7 0x7cc1358dc30099) (w 0xc3e098815c84d7 0x7a45e882ad0169 0xab423b800e855b 0xc3a156c19317a2)) (q (w 0xc3402680bb01e2 0x6aa078c215068a 0x1dc210ac58d1876 0x9c3104313827a) (w 0x47400386450936 0x97417c80c9008a 0x2ec41248cea800f 0x116212877d1052)))))) (q (q (q (q (q (w 0x2f8c2c18dbf0139 0x1ca439788ad11de 0x6ac02285f50efe 0x12740ac4045893a) (w 0x9e212ec045013b 0x233c10680611852 0x97407081df0d82 0x1cc431c86b905f2)) (q (w 0xa4212ec0450bea 0xcc1c88551187e 0x1c1b48599044a 0x1cac14687b718ee) (w 0x33ac29d81b91156 0x144c24e877d1762 0x239c39886390d4e 0x17d439388c30e52))) (q (q (w 0x1e006804504ba 0x239c112c0270935 0x1cc431c80e10e52 0x15f4114425d8bea) (w 0x9742c1832f0b5e 0x1e022800704bb 0xc5e3948c6b1a39 0x12740ac8be10f39)) (q (w 0x17d40038729115a 0x152c4404319808a 0x16bc6b28023129e 0x8941144023865e) (w 0x38436080230a7e 0x1c18b855b0632 0x1cc4394863911ce 0xcbc17c85f50b5e)))) (q (q (q (w 0xb542e44007808a 0xa4c18581568047 0xc4a022c3450692 0x4ac0b241578262) (w 0x7a4156422583ce 0xe8c49d80f08453 0x9aa078c1310722 0xafc4e3426b801a)) (q (w 0xe440228c12855b 0x13342aa4045801a 0xafe0be85a30416 0x31a4148830b0689) (w 0xac05d42d5801a 0xddc198402b90be 0xc2e109822e85f3 0x443b8b971a41))) (q (q (w 0xe2c20083008627 0xc5e00681f5097a 0xc663b681cf15fd 0x345a17cc2d905f1) (w 0x1f2404482f90096 0x11e41d1834f0632 0x1f2427381690302 0x12f40fa8377062e)) (q (w 0xd6413d883a8097 0x11cc23c8733091a 0x12f40fa804b0a56 0x3ae09880ea8097) (w 0xd220fcc1f904a9 0x31a416a825583a2 0x343db832f132e 0x119446e887085f3))))) (q (q (q (q (w 0x117c54e814e8633 0xc6e337829a829f 0xd1a18ec07b069d 0x25a45b64327843a) (w 0xdc41bf854e8653 0x1e3c4fe884c865b 0x12141ee81388663 0x22b424b849b0c0e)) (q (w 0xf8418d434191ce 0x239c0c3849b065a 0xca4327864d1282 0xf8411c431b81c2) (w 0x61c4a4895b0936 0x8e607086930d32 0x8c2148c00d0521 0x343a24231801a))) (q (q (w 0xd660068c688653 0x33721afc00d13e1 0x345344361801a 0xa56006829486cb) (w 0xa8a1b3c00d16cd 0x3418042a3801a 0xaa600682a88603 0x13a129c00d04a5)) (q (w 0x3403f404f801a 0x1fe38587aa801b 0xdae17b892d0c29 0x179449c82130aad) (w 0x2e645f780bb0bb6 0x12f4098850507f2 0x12e41dc891e8427 0xe0e095848f02e6)))) (q (q (q (w 0x223406781c31769 0x21c446d8dbe8387 0x2ad43218732870f 0xc3c1c1804c871b) (w 0x23dc30a81c309ce 0x1cdc39e80f11186 0x56430583871076 0x51424e81e706ee)) (q (w 0xcc4445884d00fe 0x213446b87c90b02 0x2ed2078c87d1116 0x4ac657815f0126) (w 0x1fc0fa84bd062e 0x188c02640938662 0x141c1c580930772 0x3c403f81f50256))) (q (q (w 0x25a461240938662 0x12f40af80cf06ee 0xd3c198807f03ea 0x73c3b6807d010a) (w 0x2134075883b021a 0x1fc19884bd03ea 0x3c404980eb8f92 0x272049c88b0b02)) (q (w 0x9ac41d884d028a 0x3c643e83310126 0x3c2086c12b0719 0x9ec426415f8b0e) (w 0x118c13184108387 0x15542e683eb07b6 0x5dc2d1889f0972 0x2ad43998365091a))))))) (q (q (q (q (q (q (w 0x16845cd41cf85b2 0xa520e7c2d9039e 0x171417885a91986 0x4342d0847d0b9a) (w 0x186c0e782d10722 0x1afc4af812b03ce 0x70c41d82850e8e 0x33c1bb86270eda)) (q (w 0x1fc43e884d13f6 0x57c44280930662 0x24dc43e40f181e2 0x3c642680f10f92) (w 0xc5c1c583f7195d 0x3ac049807f0662 0xb3411b40eb81e2 0x14141fc84610aea))) (q (q (w 0x32bc13985b307ee 0x12f442680eb0096 0x24c03f833101e2 0x13cc0e688a68097) (w 0xa6c13082388127 0xdfc1a040eb81c2 0x23ec4d386f307be 0x19bc19640f18a3e)) (q (w 0x3ae1b880eb0f26 0x181c21685991a1d 0x2524106873f07de 0x7411c80470da6) (w 0xcb407582610d12 0x147418d837106fe 0x212441e853f01c2 0x442383870f26)))) (q (q (q (w 0x15542db8646808f 0x5f42d1820b04f2 0x11a408840eb84fe 0x22c41b8837f0b5a) (w 0x2c44279809301e2 0xe1c07582f9039a 0x14fc023882901c2 0x210c0008847107a)) (q (w 0x932023c4a50efa 0x11e02580470c82 0x24e111819104f1 0x44238581008d) (w 0x2743c240478096 0xd6412a409d894a 0x1dec0ab80eb05aa 0x1e1446b8771013a))) (q (q (w 0x276252800113fa 0x404e89fd1a15 0x3c60ea8786813b 0x11c025809d13fa) (w 0x100c07d8162808f 0x190204ec12b044a 0x3ee0008847172e 0x27449b81590f69)) (q (w 0x17fc2ed85dd04da 0x12fc000849d009a 0x27607d8125028a 0x83c2cb85d305d9) (w 0x42c0887f06ee 0x27607d809d172e 0x11c04e8ba30625 0x32c40f840478096))))) (q (q (q (q (w 0x14ec0f9856e8097 0x3ee1d88254813b 0xd8204dc3b10135 0x2ea4439412583e6) (w 0x90c01e4159808e 0x342201ec1f3068e 0x31ec4fd407780ee 0x56447c89c107e6)) (q (w 0x21342b4804710e6 0x9a20acc84d06ee 0x514439888d10ca 0x20ec42680470662) (w 0x8bc1058d1282bf 0x8741a4835902fa 0xe7c3d5815d176a 0x5640aa88b90f92))) (q (q (w 0x222c1f88483109a 0x21cc198815f007a 0xcc40af8a7d008e 0x11c4398483109a) (w 0xd641588d1282c7 0x3342ed85e5068a 0xe7c3d58173176a 0x5640aa88b90f92)) (q (w 0xc3403a8483109a 0x48c01e888b07e2 0xcc40af8163009a 0x27ea026c04710e6) (w 0xa7c42640cd819e 0x132091c04710e6 0xbc40d8416399ce 0xabc1b28077010e)))) (q (q (q (w 0x159c1b240778252 0x1f240948cb1012a 0x5ce26e8caf118e 0xc7c15282a3033d) (w 0x17a42d180cd0b92 0x4a403f884d03ea 0x11cc20c815f0662 0x58c2d9815910fa)) (q (w 0x58c29d8af306be 0x56443e807f03ea 0x3360af83310252 0x5f61df89070c25) (w 0x6f402b84d313dd 0x28b42d4817d0722 0x161c442853b019a 0x4a4171816306ee))) (q (q (w 0x21cc3b687ef0f92 0x1fc426804703ea 0xcc40ac887d009a 0x2cbc308405782be) (w 0x221429d8a2d0b52 0xddc27385090b0e 0x1db43f787c902c6 0x134426804710e6)) (q (w 0x93a066c15910fa 0xefc50f8495072e 0x230c47b82931922 0x1cf4241835f0d72) (w 0x111c04d87410e6e 0x33402b8caf0c16 0xb8c3f787c90252 0x13444688650eda)))))) (q (q (q (q (q (w 0x11c0fa887306ee 0x56443e807f109a 0x58c2ad833102be 0x65c0d98566809b) (w 0x2241208bb50f9e 0x48c3e480771962 0xcc403f81f502be 0x56443e804d08fe)) (q (w 0x21cc026847f02e6 0x213402381f506ee 0x57c0ac887d00fe 0xd43c1404d8662) (w 0x1de278831880af 0x1fe4fe80471081 0x442389d70c81 0xdac46f4089809a))) (q (q (w 0x3f441485631186 0x158427680c10da2 0x211c24b8a17135a 0x38404486191086) (w 0x13400080470906 0x52a03fc9fd00fe 0x1acc32783c114a2 0xfe01f80ba8113)) (q (w 0x11c03f8ba900ad 0x181c22181108137 0x290c3a580c717c6 0x1c6c36e892f115a) (w 0x11c03f80570906 0x30427688908183 0x15c026824d07e2 0x2272060c04700fe)))) (q (q (q (w 0x13b44e089370236 0x35c04d82850dba 0x1fc02b89fb01ce 0xae204dc0c1008e) (w 0x11c03f809b0d02 0x2e8c3c48cbd009a 0x1fc04d82b90002 0x2fa023c04d008e)) (q (w 0x11c2fa872702de 0x1fe2be8046809b 0x104204dc589008d 0x30650781e508d6) (w 0x1a416040c78cd2 0x33612e804680d3 0x20c40238007105d 0x27541a040cd819a))) (q (q (w 0x18e4070829d1b7e 0x1cbc47788e70e62 0x11c2fa8729115a 0xe4456e87b881af) (w 0xbdc41e8b3d126e 0x216c42786cb03e6 0x1ca406b83cf07a2 0x11c2fa87310d72)) (q (w 0x39e2c1811081af 0x33406b828f1085 0x11c2c480470bea 0x18e406c879c819b) (w 0x35e02385f50e62 0x12040ba86af1645 0x79424c82910142 0x9c0dc82bf0152))))) (q (q (q (q (w 0x14ec1b4801d0042 0x384450804312be 0x31e401c87b7108a 0x160c012866501ae) (w 0x144c39488e70caa 0x2b04002863901b2 0x1c9c0c387310d4e 0x11c2fa828f108e)) (q (w 0xa3c4208c41019a 0x11c2fa8729115a 0x1ca41428828803b 0x74010c0470bea) (w 0x25642aa401d8b5e 0xafc10585a306d2 0x265c3db81251762 0xcbc02385f50e52))) (q (q (w 0x14ec110402781c2 0x87c05a8087056a 0x64c0fb80850362 0x184036875f08fe) (w 0xe61978a3b0286 0x5440d281a70c29 0x9c0d080391832 0x211c070870b0f3a)) (q (w 0x230c39886551082 0x33402385f50e4e 0x1094023401d803a 0x11c2c4801d004f) (w 0x19a403280c0803b 0x23c402484f916d2 0x288403481010c56 0x21e406e80d10912)))) (q (q (q (w 0x140878c07030e 0x1a9c02680d9017e 0x22b439886390caa 0x1b0c39388a30e52) (w 0x20a402385f50e5e 0x1a201cc5af003a 0x1954393810909f6 0x10e02385f50e62)) (q (w 0x1408080c716d1 0x1944788c41008e 0x1a433b804909f2 0x37406884891442) (w 0x2fc0878c07030e 0x18e432a86a701b2 0x228c39488ad0e62 0x17d439786c30e4e))) (q (q (w 0x8b42898043008e 0x16bc02180390a26 0xe600e849d008e 0x211c4218a3b1421) (w 0x80c43c4043865e 0x10c39340498b1a 0xe400e80470bea 0x127402385f3062a)) (q (w 0x760238589003a 0x7201cc98310a5 0x1df4023857d004e 0xba200ec047084a) (w 0x2ea021c1cb1aba 0x9ac6bf404d826e 0x11c698801d008e 0xf40968a1c80cb)))))))) (q (q (q (q (q (q (w 0x274014824908b6 0xe8c2e84029803a 0x1da467583010f86 0x4c425e821303f2) (w 0x194014887710da 0x2102014c01d008e 0x10945d8403d884a 0xf40234065808e)) (q (w 0x9427e8bec80d3 0x61c1d5889b0c26 0x1c9c3db86391186 0x17d400283290e62) (w 0x7402380271092 0x194052853f0042 0x86014804700d2 0x84023801f0be9))) (q (q (w 0x740018008803f 0x2102004c047003e 0x242fa8ba9051e 0x2400380470ab6) (w 0x2732010c0470ab6 0x13b41018c49089e 0x1446188a30012 0x11c2fa8727030e)) (q (w 0x2cc5c88828800b 0x843948727115a 0x17d42ad800909da 0x86023803d008e) (w 0x228c45f800b1139 0x534394872711ce 0x51406480470bea 0x82005c4ed003a)))) (q (q (q (w 0x11c2ad8009000e 0x2603f8008803b 0x86023801d0759 0x17d400280af0e4d) (w 0x11c27684831a6e 0xd72002c009003a 0x742be88870016 0x24002832f008e)) (q (w 0x11c00380058042 0x1c2be801e800f 0x16002849d008e 0x5e41a281d1076d) (w 0x1e186848f1b86 0x944002c09b0009 0x74c03982fa8013 0x78a005c005032a))) (q (q (w 0xaac2a9401d800a 0x302200fc3690b32 0x56c54f83c11ab6 0x195446186b70df6) (w 0x8603b864d0ca6 0x1b3a012c4310271 0x87411182750546 0xa60008c8e804f)) (q (w 0xf6395805d0c0d 0x179425c84e7115d 0x5c40c483690dce 0x64c1298d77040a) (w 0x1d40978279002e 0xaa410b82bd037e 0x1ec1434047800a 0xaf4023805d8176))))) (q (q (q (q (w 0x1410b81bf060e 0xa3400f872a808f 0x85c0df80470f1e 0xf200fc005003a) (w 0x3314086403d800a 0x234c1f185a10522 0x257c29d81af037e 0x3692023c005074a)) (q (w 0x26f43a38ab50066 0x16a42da80550c26 0x2ec1fe8c0d0ae2 0x222c29d80470436) (w 0x4ac16781e70b02 0x235c3f687c90f56 0x6fc2c4883b073a 0x11e002801f0a26))) (q (q (w 0x144c30d818516bd 0xcc64f860680ab 0x144568513037e 0x7c02380e48067) (w 0x13c40558612808f 0x357428d837906da 0xe7468c876f0782 0x1c9c46187310d72)) (q (w 0x1e22032c72f11de 0x1940f4857f0066 0x1dc435c8b9f0e9e 0x17d404087310e52) (w 0x11c3c7877b0f16 0x33aa00fc01f0b5e 0x238a019c005057a 0x33c07a80ed007e)))) (q (q (q (w 0x1624019403f800a 0x7e00f884d003e 0xaa427685df00b5 0xce2c48005003e) (w 0x7c01985df0ef5 0xcc0a9883a8067 0x2ea400f4033803e 0xf200fc0331052)) (q (w 0x17d439488e7115a 0xf600282170067 0x1a3c17240478b12 0x10405387ad00b7) (w 0x42c6a9851f09e2 0x9141e088d1052e 0xe7410a891b1562 0x1cc432a86b903be))) (q (q (w 0x1c9c461872911ce 0x1962fa872f11de 0x146c28f84e90049 0x2ac4386402595aa) (w 0x22b42e580b080d3 0x18fa036c00511ce 0x30ec50a812108da 0x1bcc3a3891b0b4e)) (q (w 0x2aa4278806d0d66 0xda41b7837b1492 0x85c0ef896d073a 0xa0c25b4077800a) (w 0x223403b884c80ff 0x1d34012860680ef 0xdec03186fb0e82 0x1fa04dc1df12da)))))) (q (q (q (q (w 0x26a03fc005037e 0x16bc03b888d0a7e 0x7e00f80471076 0x22b43038c510c15) (w 0x2c34034870f0c9e 0x1de6df851b1ab6 0x7e023801f1099 0x14a04ec5c304f1)) (q (w 0x1400f80f31752 0x20a45a48834814b 0x40798053014a 0x2ea029c005003e) (w 0x24c05c800b059e 0x7fc3a78193024e 0xda4305873f11de 0x235c3b8821700fe))) (q (q (w 0x1dec5d480570efa 0x1400f80010be6 0x7c00087890b02 0x844163400b80a6) (w 0xc408c4053800a 0x13c13c80bb01ee 0x6fc167805304a6 0x852027c005042e)) (q (w 0x32d404d8353118a 0x2961b4807e8137 0x158c1d083030ba9 0x229c069810306f6) (w 0x196c30789c11492 0x1424181df09da 0x296052896c814f 0x26c00281df042e)))) (q (q (w 0x64c3af409b8a7e 0x2e44d3809308de 0x22ac3db804f136a 0xda430587371186) (w 0x85c2ff84c500fe 0x7c0a28001037e 0x211c2c080050a26 0x2c00085af0136)) (w 0x9b803e 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2040039),(1,15100485719),(2,53),(3,532369531078839162398387101736),(4,1099002568590942395),(5,125906295988248),(6,6973693516461695598632),(7,14631420108),(8,100609676443681),(9,96768029425673),(10,1153047412648288296),(11,8486398590298805567528),(12,1062975419294580776),(13,105784551419031453856014366),(14,125908443381784),(15,136354811265121),(16,695754342413069666802706399264),(17,8707800048281029042310),(18,945892579507997238752467845152),(19,851280945893924904),(20,136901411913769),(21,48060594296453870786855057),(23,9150287705672744706081),(25,15369273465),(26,117658012811350),(27,1613965),(28,188031521448003),(30,15368921128),(31,1531307995945582670),(32,841883855432506189052977029140),(33,53174799168548895386733209854207582233),(34,122108259965006746925654056),(35,1876089),(36,210021754167383),(37,5030594721222182695367953410564216),(38,968374535333134468),(39,1031442522839425064),(40,119687567144357779625836561),(41,134152969289885),(42,14020642503084177367102),(43,117655797940248),(45,14905189913230779416592),(46,69519949981358469149671464),(47,8523364123394603802664),(49,1072088112953683557489525915673),(50,299610809131324935274343235609),(51,32039744268544210326855705),(52,58491711151697928533146874276741382169),(53,2398355975300804952081),(54,229263543861412),(56,9150296712871999447073),(57,79723788034088),(58,84121834545192),(59,871541827880913201395453394969),(60,79723788017704),(61,84121834528808),(62,84122371432488),(63,15369470116),(64,4464589500728956428319),(66,8301741978034516303912),(68,1030021427609017415204690141204),(69,12013690932),(70,520009944837184115237703559694435307847712),(73,8486322025807276703784),(75,1031424929914322984),(77,125906295988279),(78,1157555407369076776),(79,1121520016703037492),(82,1031414478983847968),(83,32040334685963854270611481),(86,824246153117728854),(89,15238051037009635106856),(91,689131016531509288),(92,12685009052),(93,9798992004),(94,10404368998033204142103),(97,391848903655497750),(98,127008962437172),(100,548888),(113,8302034751047588880529),(115,4464602999982429421612),(116,292766415063351318),(117,126459206541352),(118,84122639949876),(119,86321663205428),(120,136904499724312),(121,136903627317300),(123,86321663090740),(125,824254949747769384),(127,32040113185411285068800025),(130,391848905400360985),(136,4021840609816753848364),(137,1121499673590276148),(138,981897982155620454),(139,5838921759),(142,6288235297788053268561628361850898),(143,270233571774595084),(144,115456326744176431984869392),(147,90169685352488),(153,11806208971389683359769),(154,11437445230550092996630),(159,968374534258720808),(160,2150190453584585946951140925186069),(167,983009018435182895615164170244),(170,391858252256124959),(171,968374535332282392),(173,210013633650735),(179,7748821335065055745813200689758224),(180,9150598493086072537208),(181,103915459944500),(182,95118829191208),(184,1098981675118133300),(191,1040455773166035045),(192,8301958157964865118341),(196,1098976176620339252),(197,95118292983860),(198,1098981675118002228),(199,9002857882567748780084),(201,11879456808),(205,53330676285471),(206,8302007697010741805108),(209,97317853143080),(212,16712114228),(213,7181353014),(214,104465886789684),(215,86321931657268),(218,8301741978034784763944),(220,127008761045032),(221,47833118138393),(223,16443547700),(226,90718635196456),(227,7748142940900807074601850343243806),(228,1117016417008582684),(232,100617059360808),(235,127005338427432),(238,604181237028121879175312220212),(245,9445746397714998091933),(249,127005875298344),(253,125907236134964),(254,100615515480088),(255,193520556580881),(256,12282388532),(258,12550823988),(259,117658213859389),(260,136349643235352),(266,210013902258241),(267,125905154768936),(268,1031427681042202664),(269,125905155432500),(270,100616522227752),(273,96768164659240),(275,1121499673590530100),(276,8043496574799511093288),(277,9002835354123311939636),(278,963870383936372790),(280,103915527053364),(282,1121496923536261172),(283,819750800901324841),(285,1031444175261040773),(287,1035923583015108649),(291,1031448572635545640),(293,8053940326),(294,16710942784),(297,12483698728),(299,8523364136589279526952),(300,123159664861280),(301,5608247083309310836769),(303,17181909044),(307,77682302390743850795761800),(311,846760851511083048),(312,136904230871136),(314,91270472073256),(315,136904500314208),(316,96768030212136),(318,689131016531525672),(320,16846020794),(324,1098978924459884596),(325,2398292919408463626248),(326,991340),(328,12483674284),(332,1711543784623816749),(336,100617059221556),(339,1031422181135917108),(340,1031410636598706216),(342,4095636594410358448172),(345,15906668685),(348,123159664394264),(349,95118897217576),(350,127008961364008),(354,391848905735929887),(356,8264965570280584282153),(359,968361341596360756),(361,262472003120918834389696479263),(362,824254400864444566),(363,124807187431476),(368,1441187617906565137),(371,10330469445491778330632),(373,544988887064780825),(375,544971292059967520),(377,163422896224259110650868023305),(378,391843406902698009),(382,15090697696477651927065),(386,104465886666804),(387,1098968479300739124),(388,1031424931592904756),(389,8449401510561984847912),(392,3791548651998069488692495782028578905546489876),(394,136354543091776),(398,74961333605192469249458216),(400,968358592548855860),(401,1031422181739896884),(402,1117010362244972585),(403,824256598411108392),(404,1040455223410417817),(405,9445746397716004724881),(409,7969961801733610037300),(410,454916890826014737),(412,1031424930250530868),(414,5608481308422950846488),(415,6936691930377273630772),(421,136904500232278),(423,9150553418602596302968),(424,1117016414861115479),(426,15495544278082228994074),(428,105015642783903),(429,136354475016252),(433,1098981673708707892),(435,8523395679932774604932),(441,8301741982433502363700),(442,136903559790678),(448,8781713155606768435252),(450,100616455241780),(452,1008893188150665249),(466,127008962355252),(467,1117010367547162744),(468,1008892088639037473),(473,462801633230767016998313180601804164096020),(486,55531847393312),(497,9002853371271070253108),(499,13691822212),(514,47833118122004),(523,15053020595190753755202),(539,85836574302007384460206100),(545,210013231177775),(552,1261043631469543441),(554,45084540674077),(560,8781663611061588770958),(568,262472305868950137102397882384),(594,136904567431383),(603,103365100077108),(618,1099002568255168667),(619,1099002567986659483),(631,53332152672281),(645,8412152194057900466201),(657,8302003222551192674454),(670,15436906723),(712,1711561378957606989),(714,423386198091161625),(715,6778667068),(719,1639370194458083372),(727,1491011),(728,1648378493358686254),(751,544988887064780855),(756,127008962633926),(797,227055459901495),(804,3318039),(808,3449113),(810,3547417),(811,3186971),(813,53332152680468),(816,3547421),(826,16711950551),(830,3481897),(832,16711983329),(834,7248175124),(851,3547447),(854,9150553435095270719608),(860,3547457),(861,216060880781411),(866,3318111),(867,26297162157932335384018966),(874,210012559908895),(880,53332622712861),(883,1099004218327728277),(885,45084339052564),(917,991292),(918,77379554476576516559077533),(922,9150409303414520447096),(1010,3539004),(1014,53330676531229),(1017,125354929758238),(1019,436900845062430745),(1025,125356540370998),(1061,126459139006528),(1070,25637543998),(1085,35737819283485),(1092,22817841243),(1096,56631627595863),(1102,188022797295638),(1105,3383639),(1106,3383607),(1110,3416445),(1111,53332622671904),(1120,2398324448454548594696),(1121,3383679),(1128,8120573999),(1129,1099008066954502308),(1131,6510092319),(1137,1531282152656896006),(1139,3416405),(1143,3514721),(1147,3449173),(1150,35738154696735),(1153,210013029670967),(1158,544971293200875552),(1165,1441187618577842208),(1166,134702926586022),(1171,262470492037476332793191841836),(1197,1819512527466643500),(1199,127008962699471),(1206,35738154885152),(1207,15237402456538739040278),(1211,1396151622304153638),(1213,35738289143840),(1222,3449175),(1223,47834057941047),(1227,968356937307963422),(1230,1099008066954502340),(1234,3416124),(1235,53331683147808),(1239,1860040527677186103),(1242,85768416796697),(1251,4095636594410358423596),(1259,17181909221),(1261,391843406902665236),(1262,209463743324185),(1271,127008962560166),(1281,1540287703248683030),(1290,25635987503),(1302,1071983720075542734),(1313,27985068109),(1314,972869339471618183),(1316,53332622688288),(1317,972865490711134341),(1318,16711983320),(1326,127008760733831),(1327,27918188606),(1343,71939277558301698171330705),(1346,85772108734599),(1351,1035913683047817277),(1355,306262368525123592),(1363,125359358943328),(1364,53332421361696),(1366,1396149973036507155),(1369,2287643980713756401684),(1377,3137817),(1381,25501900859),(1384,210013029670971),(1385,1441255788969967648),(1387,175926223003680),(1389,1441187618846146591),(1391,210013231112254),(1392,35736275640349),(1403,3113149),(1404,136354743648297),(1409,22817759300),(1410,9150553435095270621214),(1412,1445738495661514760),(1413,25501900845),(1414,14942340134597927993410),(1416,53330340741151),(1419,25502195789),(1420,27985223757),(1421,3456759802610970293228846808983953707041439748),(1422,991299),(1426,495449840583925815),(1429,3579091736498884837398),(1432,262472003526792244406432153644),(1437,972865490711117959),(1455,8121073726),(1458,986407080079646870),(1465,35737819144221),(1468,1585320400517308441),(1483,136904567349401),(1489,16711950489),(1492,6510272567),(1493,136905574064343),(1496,15301812288),(1504,544971293066657824),(1512,7563957791726800871560),(1542,130857387704455),(1544,35737819152413),(1546,945817322658087977592191025183),(1551,3210048754887929675801),(1552,27985109069),(1555,126457663250599),(1559,208913987805229),(1564,186923755429908),(1565,210014103412791),(1569,208914457567291),(1578,855784545655709831),(1605,8264965591174996852832),(1606,1842008533156143110),(1611,9150409306713055330424),(1613,1116978479696379925),(1616,391858251920302105),(1620,1116971880478351369),(1621,9150301217023463555192),(1622,127008761045158),(1623,9150598491985956544632),(1625,136354877866085),(1647,15435866176),(1651,136354877866025),(1653,15436030016),(1655,1035953268821663768),(1656,1035953273653952553),(1658,127001042673703),(1659,9445746396065931976861),(1660,126458870366249),(1673,136354743648359),(1676,702645111263600673),(1688,15436906617),(1694,125354527105048),(1699,945892579249729309272317460512),(1707,14905446628856040898589),(1709,193520556679200),(1720,571996610428368013457378934919),(1721,15436906560),(1727,125358687854678),(1732,194065949990917),(1747,8191322758108935544991)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2675448 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x11bc04981930eb9 0xda402789a70172 0x131446b807f0f6a 0x40df82170bfe) (w 0x14289801f1052 0x2a4014801e8153 0x51404d882903be 0x356c034400b8016)) (q (w 0x1ad435b865111de 0x85c03f401f83be 0x140794029800a 0x26e002816a80d3) (w 0x622054c00502e1 0x140c540ab800a 0x2c600281ac815f 0x63a05fc0050319))) (q (q (w 0x1425b40c1800a 0x33600280ec818f 0x6a2045c0050115 0x140df40d1800a) (w 0x366002820081af 0x86a06ec0050409 0x1411340e1800a 0x3b6002822a81cb)) (q (w 0x8d2079c0050461 0x1408940f5800a 0x40e002825e8203 0xa9a084c0050541) (w 0x14167410d800a 0x466002850a8227 0xc2208dc0050609 0x141904123800a)))) (q (q (q (w 0x4a60028322824b 0xce2096c0050665 0x14144412f800a 0x4e6002833c8263) (w 0xd8a0a1c005067d 0x141b9414b800a 0x31600280c4829b 0xe120a9c0050701)) (q (w 0x141d24159800a 0x3be00280ee82bf 0x3da0b1c005035d 0x141f140f7800a) (w 0x27e002809e82d7 0x91a0b7c00503f5 0x1410b4171800a 0x5d600282d682e7))) (q (q (w 0x420bcc0050389 0x140b64011800a 0x5f6002830682db 0x8620c2c0050551) (w 0x1404b4187800a 0x626002826e812f 0x620c5c0050339 0x1409f4019800a)) (q (w 0x636002825a827f 0xaf20c7c0050591 0x140ee4191800a 0x160028256832b) (w 0xd6a0cbc57f0f1d 0x148a0cec2b9172e 0x12f452286e70bca 0x1d413a8059002e))))) (q (q (q (q (w 0x5cc06b817d00ba 0x7242028314802f 0x6745d18017003a 0x2a40558369019e) (w 0x1d413c825301ba 0x35c0c2817d00ba 0x5e0b9855b0016 0x1e1406b8bab0411)) (q (w 0x1e3a02cc0170016 0x1643c180030d02 0x160400580170f0a 0x2415b8290802f) (w 0x1684621800f138e 0x16a422981530b32 0x230c5af89030532 0x1ca439386b9115a))) (q (q (w 0x210c2fa839d0e62 0x14ec0af895f10fa 0x35c43b82b90002 0x21ea02cc0170016) (w 0x2e43d3809305b2 0x5cc0c2807f0322 0xd9c070823a80bb 0x12f4095850716ca)) (q (w 0x162402e407592be 0x16240c8405d802e 0x5c02e884700ff 0x2ec06584d680bb) (w 0x3cc06e81950332 0x27bc65683fd0522 0x24e0af853b01ae 0x2a605d834f1ae1)))) (q (q (q (w 0x5a439685c10a55 0x3840c088d30476 0x7d403a84bd01ae 0x32e252895f195e) (w 0x22c092848f09ad 0x7d40b180cb0152 0x1d43e48b730f56 0x12f4445884d0a76)) (q (w 0x115203ac0d7094a 0x6140b881c907b6 0x22e5d1853b0906 0x16cc04c83fb08c1) (w 0x13540cc40998a12 0x28b42da829101e6 0x57c29d80d7195e 0x6f407e86c68153))) (q (q (w 0x117411982370596 0x17a404c856f07d6 0xd4405485b30a12 0x14ec24181f502c6) (w 0x2e8c445808b073a 0x1aec4d7409980ea 0x13e42d882ad0e26 0x1cdc46186150c26)) (q (w 0x21ec30582db05be 0x22c04c81c906fa 0x15c241853f073a 0x2e8c00b888b00ea) (w 0x2e8c426805d00b2 0x1e3a02cc05900ba 0x1643c4800100fe 0xe244b64017802e)))))) (q (q (q (q (q (w 0x13e1b48145009e 0xda402783a912d9 0x2c42181450052 0x21f400088770b02) (w 0xa60058017008e 0x88c11983f1183d 0x5cc0298253073a 0x1604000887701ae)) (q (w 0x443b81050f46 0xa443488430016 0x5c005804710fa 0x2f432b87088053) (w 0x504460404f8b3e 0x2b6c1bd80d305e6 0x72c47e8ab30266 0x2bdc0364053873a))) (q (q (w 0x1b1400d4059915a 0xa64303895b0222 0x51c56980c08037 0x1cf447b88e3019e) (w 0x42c17b82ff0036 0x14c2af833b12ee 0x240c0ad86130b56 0x2c2d780d70a7e)) (q (w 0xcc02c869f111a 0x5cc01484a5093a 0x1643a3839d002e 0x164359401b82e6) (w 0x304200dc1730036 0x1763d58053805e 0x310c19b804f06a9 0x452027c2ff06de)))) (q (q (q (w 0x234c14885a10012 0x14ec0af895f0372 0xcc0b980d71116 0xa425281730036) (w 0x6e07b80ba8013 0xce4f7809307fa 0x22036c5890011 0x217460640758b02)) (q (w 0x52c03180bb0e9a 0x2941b4837b01c2 0x14ec1ce80d712da 0x297401b826680c7) (w 0x166405d899d02a6 0x51c17b86850252 0xe7406b833b12ee 0x99201bc1c10a76))) (q (q (w 0x19f4305820d077a 0x1a7c35188ad00b2 0x11fc1958233006e 0x141c089876d0066) (w 0x18c0e0807103b6 0x222c4af8caf00de 0x1b4446805d00ea 0xa40048145094a)) (q (w 0x13c5984009802e 0x1cdc3538c210532 0x1b744c6823d0d62 0x280c60f896f0dc6) (w 0x120c087839d07e2 0x165427a8117020a 0xc40eb830a8067 0x5ac1f382530522))))) (q (q (q (q (w 0x234c0b886e70b42 0xcc445853b02be 0x1a04446887300ba 0x16bc06b853f02e6) (w 0xa40048047028a 0x16cc53f4031802e 0x11fc071804b195e 0xfac445876d09ce)) (q (w 0x16041d3806b0b2a 0x131c02e8067021e 0xe740a2888d10e6 0x16a46108a5e8067) (w 0x2546468461082e 0x7ac67b811513b6 0x1da427384f508fe 0x1ac2ca87c30f4e))) (q (q (w 0x263c17a83eb07e6 0x21b4033810f022e 0x430c85810496 0x16bc1ce80310066) (w 0x5c0148009008e 0x2401e884c8013 0x5e2c48029094a 0x129400b80091099)) (q (w 0x1a0418a40178052 0xa400480170063 0x5e03c80848013 0x20c4252803d1075) (w 0x10a014c0090016 0xe8c0e5829915b6 0x22b439886550d72 0xa2019c5f50e52)))) (q (q (q (w 0x20c4252883b0b12 0x20ea014c0090016 0x20c4014822d0d02 0x2932004c00b0012) (w 0xdd4439400b898a 0x62c18e81608053 0xde25e816303ea 0xf62528b970f09)) (q (w 0x2ea021c0cd0175 0x5cc06b812f02fa 0x7f43c7404b8012 0x13e004813f0096) (w 0xa440ab83570161 0x13c01e80eb11ae 0x12c09c81830172 0x25c0c380c5027e))) (q (q (w 0x1bac09c403d8012 0x7424180270096 0x33c0c38173007a 0xb5201ec009012e) (w 0x4c0a8404f827a 0x2f0439882d90caa 0x61c1b481730bea 0x240088097019e)) (q (w 0x540274013807a 0x74446b861b0f92 0x3640c38173001a 0x2de4231887d0012) (w 0x21f43d589a50de6 0x3cc009803d06d2 0x3640b9800d03a2 0x6200ac009030e))))))) (q (q (q (q (q (q (w 0x3e401d802d013a 0xa441ab80b1026e 0x3cc00a810301d6 0x31406c800d03a2) (w 0x51404b818702e6 0x1db200ac009007a 0x49c1d18c150106 0xd1409e86ad0f92)) (q (w 0x5bc148834d06ae 0x23dc24d83db086e 0x1f9439e87470cc2 0xda43058059023e) (w 0x21940088097019e 0x3cc3d580c51116 0x3640b9800d03a2 0x542528009030e))) (q (q (w 0x196c43e400d8026 0x4404b80cf10e6 0x51400540158012 0xf4009800d002a) (w 0x4a407780ba8017 0x56004809701b2 0x9c00a86eb0391 0x61c0b988730906)) (q (w 0x2c0048097019e 0x2c3408013001a 0xd5c4cb80b08017 0x26d407582911622) (w 0xda4062832f1086 0x5405c804b0efa 0x2c0048187027e 0x1294675884c801b)))) (q (q (q (w 0x2c00480c5001a 0x1df44da865a801b 0x12c00a88411086 0x33c0c38173004e) (w 0x340058009012e 0x3400580308027 0xe8c582400b8026 0x2a006c391068a)) (q (w 0x31444580138b02 0xa3200ac0470012 0x23bc39388c3004a 0x6658e85f50e5e) (w 0x545cb88d70f09 0x2a140918358804b 0x8fc5cb80090ee2 0x2c409881590212))) (q (q (w 0x31406b802502ae 0x9600480150016 0x9406280ff19f1 0x24197849d0356) (w 0x235c42940278016 0x48c5424027804e 0xb60848359047e 0x4f407680b102b2)) (q (w 0x2400580c501ae 0xc42c087c28063 0x3140128145004e 0x5433a800b0012) (w 0x221c01f8788802b 0xfc41f688e7017e 0xb140aa874706d2 0x31406c80d70daa))))) (q (q (q (q (w 0x5400e84830022 0xcc43940258012 0x54004832f0356 0x54427800b004a) (w 0x21a2013c0250376 0x213c4eb861901fe 0x2c012832f0356 0x6ec01380150012)) (q (w 0xda405f4025804a 0xc944364027819e 0x2c0048015018a 0xd1c01680ec8063) (w 0x31406c80d70162 0x222016c0090016 0x43402c8369019e 0xb405680e10202))) (q (q (w 0x743de81450062 0x54004801101b2 0x65c3c4401d804a 0xc60058009018a) (w 0x13b432d8027115d 0x9e00480d901ae 0x58c019c6eb0f55 0xc39a8131019e)) (q (w 0x4406b802704b2 0x240978483002a 0x63a018c01d0062 0x4429f82ef0032) (w 0x21f200cc00b0012 0x64445888d014e 0xc400480c5065e 0x326c0194019803a)))) (q (q (q (w 0x640018ce68063 0x740058009018a 0x30c09487a28017 0x1efc01680fd1916) (w 0x186401382590572 0x5400880d913ae 0x74004800b004a 0x2c00988468017)) (q (w 0x8a2004c009018a 0x23c03981b702ee 0x35fa005c1e90276 0x245d840138012) (w 0x2a9a00cc84d002b 0x9643e801d8012 0x1fca013c1790155 0x68c0ae402d8012))) (q (q (w 0x33c06385c70382 0xc441b485a90a3e 0x2d7c2318adf0b32 0x15458586070e56) (w 0x239c39886a70c36 0x1cbc4778729115a 0x1c9c46182150102 0x4ac1ce85af0bea)) (q (w 0x230c10a8081005a 0x34f42fa85af0e4e 0x2440185890012 0x222458c81c6805b) (w 0xb400e403391ce 0x4640328802805b 0xb455380090b5e 0x5fc05d402d8012)))))) (q (q (q (q (q (w 0x1f240c481750226 0x29244b684f306d2 0x1e3c0b18587073a 0x2444285791116) (w 0x4ac089802a8077 0x235c0f087c90eda 0xae3c781630076 0x355c2e986490239)) (q (w 0xf141e0849505ba 0x35435c86a711ce 0x7fc19a86fb0de6 0x10a01dc1d907be) (w 0x7b413c815d02f2 0x1db40c9807d00be 0x13cc3e4812b0076 0xac3d581d91492))) (q (q (w 0x22342c385791116 0x1e3c442883b073a 0xae016887d0012 0x249c17e8ac31429) (w 0xa5c1e68ad7082e 0xe7400f83c1078a 0x2924278803b83be 0x77c554888d0b5e)) (q (w 0x24442883b073a 0x64016802b10fa 0x7f40028d308033 0xd62015c5890012) (w 0x44c1a280bb015e 0xb609f80d9027a 0x1cbc47780110a35 0x13cc3f9403d8bea)))) (q (q (q (w 0x10201ec009007a 0x33c28d851f09e2 0xf040b68369018e 0x4f41a2839106b2) (w 0x195447388ef007a 0x1cc4394872f0d72 0x36401581190bea 0x64008832f0356)) (q (w 0x7600a801d0012 0x1e3c44280051965 0xae0048af90012 0x44016819b0f91) (w 0x3606c800c807b 0x56c58680a300b5 0x1acc3a384330786 0xdf44d2811f134e))) (q (q (w 0xd640f982931116 0x1f2409e834502b2 0x326c00687f709e6 0x51408c803d0f56) (w 0x219443e80110056 0x3640d5801d109a 0x660048019065e 0x4e00c801310e5)) (q (w 0x6606780fd0261 0x3c200dc0ef0035 0x292200ec00900d2 0x2442281df073a) (w 0x29241ce8cde8057 0xf601580130002 0xac01e81df19bd 0xae009801d0002))))) (q (q (q (q (w 0x20cc01688d70f81 0x13201ec009108a 0x6c07a813102f2 0x20d201fc0d1027e) (w 0xac01ec03d0af2 0xae009803f0002 0x2ab40ad85d31635 0xa5c35388c31486)) (q (w 0x1bcc3788d89082e 0x246c56b83c10df6 0x7c010807705fa 0x211443f81df073a) (w 0xea00fc0091102 0x7c2bc8847110e 0x16bc01584e909e2 0x4c000801d007e))) (q (q (w 0x4c000803f007a 0x7e2bc8028803b 0x8600980090695 0xda408d801b017d) (w 0x34452488af0722 0xd64058402981b2 0x394080816d015a 0x7600e80208057)) (q (w 0x1e92010c00901e1 0x843f687a90076 0xe7452484e909e2 0x2419785af1a32) (w 0x7403480011ae6 0x1fb2010c0090026 0x1b840ab8b0d008a 0x1dbc3bd88d7079a)))) (q (q (q (w 0x6340d580c90f0e 0xa04613403b8012 0x17ac058815906ae 0x120409e802b1b4e) (w 0x235c37584e70f82 0x1e9406d80d90dc2 0x429e80d11066 0x15e43d3402b8012)) (q (w 0xdf42cb403d8dc2 0x1064ee860a807f 0xac2bc8a8f0f4e 0x846b980010076) (w 0x74009800100d2 0x81c02040218012 0xd443587830f42 0x4c2f9801d0042))) (q (q (w 0x9dc009401d8012 0x33ba00ec01d0012 0x4c00e81190002 0x8403480128043) (w 0x4c0008cf10012 0x1e0a010c009003a 0x742f980350232 0x24009802110d2)) (q (w 0x146a00ecba90027 0x20cc05980110de2 0x160c00484ed10fe 0x860048bb10afa) (w 0x9d2015c0091a25 0xd1c39a817900f6 0x364015888b03e6 0x4c010878f1076)))))))) (q (q (q (q (q (q (w 0x87462a4021803a 0x23bc6178d468057 0x1c9c39788ad1186 0x77c2bb85f50e52) (w 0x2427688291066 0xee1758012806b 0xd0c1ac816d0575 0x13bc42587b703e6)) (q (w 0x7401a80d90076 0xd600480130042 0x29c37880b31115 0x213441d81df0a36) (w 0x740108035111a 0x1e92010c01309da 0xd601e80090dc2 0x2441988911069))) (q (q (w 0x4401480348077 0xa600084ed0076 0xa442288910499 0x2caa014c00909da) (w 0x13b4241865b0032 0x7401480128033 0xbbc046401d8042 0x164439388c30886)) (q (w 0x1ca4456872f11de 0x39a010c4ed0bea 0xeec4198609185e 0x2b442c880210022) (w 0x23bc02484430c2a 0x1c9c39788ad1186 0x13b42ef85f50e52 0xa600480c90026)))) (q (q (q (w 0xa6014800915f1 0xd642285851099 0xa6004801d0052 0x230c01c80490041) (w 0x4c2fa87271146 0xd400481df15f2 0x76004801d0052 0x2ea401d80110031)) (q (w 0x344000801309da 0x22444234019803a 0x740008019108a 0x6004801309da) (w 0x443a8271004a 0x156c69840018012 0x21ac3c3809f110a 0x9f2009c0090002))) (q (q (w 0x58c0c5812d1676 0x1f045b987a503ea 0x2400084bd0652 0x2214009887f0b12) (w 0x44228787013e 0xeca009c00910d6 0xcec0a385d31486 0x2344161890d12ee)) (q (w 0x1cc435380010a26 0x114c1ce872911ce 0x1c9c4618c3b1206 0x2b2c4e340198bea) (w 0x220442b857d0032 0x1ae439488ad0532 0x240c229839d0e62 0x17d439388c31876))))) (q (q (q (q (w 0x2442280090026 0x6633a88848027 0x2443580010026 0x21fc2c480048027) (w 0x1e1c04f88850afa 0x21ac00988330002 0xa6409040058012 0x3f41c88451121a)) (q (w 0x22040f981590686 0x19542be887f01b2 0x1c9c4618729115a 0x17d439886b915ae) (w 0x4c4198011000a 0x2442285890012 0x24000886b0032 0x140018000800b))) (q (q (w 0x1630c81028007 0x2400188850002 0x59452580b68007 0x12f40f7812b025a) (w 0x662c180028027 0xdc3e48b730f55 0x7603480010026 0x20ec3d5801115c1)) (q (w 0x400980370f92 0x46000801d0cea 0x44009c5870005 0x4433a878e8023) (w 0x46000801900ae 0x27c4264015802a 0x4442080150efa 0x2c05d40118002)))) (q (q (q (w 0x5ec0cc400b802e 0x16cc0798291001e 0xacc04385c90b6a 0x64c23f81b517a2) (w 0x59a007c00903ee 0x193c32688ad1186 0x41c00182e70516 0x44c283800a802b)) (q (w 0x1a9c3a680328017 0x16bc00085130d3e 0x1c05d401d865e 0x1e09f801b0d5a) (w 0x3cc1e08b090211 0x5c0638ca906d2 0x3400d800702f2 0x1e000813f109a))) (q (q (w 0xb7458c82d30c75 0x1144145864f0c9a 0x2194446876d1952 0x2440114017820e) (w 0x3c05a82b3195e 0x7dc00a8061036a 0x5c050847f0326 0x15e4559888b019e)) (q (w 0x3a41d58001111a 0x25b41bd87c9020e 0x20ec001814500e2 0x6400185870012) (w 0x161c00340098022 0x440a280710012 0x1e00c8003109a 0x246c170814f00a1)))))) (q (q (q (q (w 0x76c35c865515ae 0x2c0c58b81c68013 0x2436c87410e9a 0x76c54b8aad01be) (w 0x1db4654839d003a 0xf7c016800b1076 0x213400381a10b0e 0xc00880010a26)) (q (w 0x1e00c8865111a 0x20ec3d5814500a5 0x24006897a8013 0x1eac426802f06fa) (w 0x640088145000e 0xc00f80010cea 0x50c05b40078032 0x260c48cab029a))) (q (q (w 0x222c07e81f3068d 0xd4406c8579113a 0x13ec36a8749131a 0x213400180010f92) (w 0xda42cb400b800e 0xfc3d540098012 0x2134241800b0012 0xc00080190f1e)) (q (w 0x33d43094009800e 0x2294461896f0676 0xcec2b286128017 0x3645288c312de) (w 0x3e2af855d183d 0x1d3459886a70269 0x2c5c0078c3b164a 0x14dc0068737185e)))) (q (q (q (w 0x120c001839d021e 0x1042006c0070b2a 0x524646847107e6 0xf7c17e8c3908a2) (w 0x1af43688b17082e 0x222c00587370c9a 0x165427c84f5001a 0x4289810f073a)) (q (w 0x64432888d0006 0x325a001c009000e 0x6c06380b102f2 0x2474013400b8056) (w 0x3cc07d81d1192e 0x364015800b0036 0x325c193801a8017 0x5b404d80af018e))) (q (q (w 0x20ec06c800b06b2 0x328401887c90006 0x2400c81450906 0x4c00c884d000e) (w 0x1000a 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3965 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  intro h28 h36 h42 h44 h46 h52 h58 h59 h62 h63 h64 h92 h96 h100 h106 h120 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2675448 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4020,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 (R u1 Z847 1) 21),(R Z1813 u100 100),(R (R (R Z3103 u92 92) u116 116) u123 123)⟩,⟨⟨(R Z191 u100 100),Z4142,(R Z191 u100 100),(R Z191 u100 100)⟩,(R u85 Z1061 85),Z2064,Z3517⟩,⟨Z515,(R u57 Z1251 57),Z2409,Z3773⟩,⟨(R Z670 u69 69),(R u62 Z1519 62),(R u52 (R u36 Z2657 36) 52),Z3927⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4043,(R u1 Z38 1),(R u1 Z38 1)⟩,Z924,(R u101 Z1894 101),Z3319⟩,⟨Z353,(R u85 Z1103 85),(R (R Z2191 u44 44) u59 59),Z3575⟩,⟨Z539,Z1334,Z2462,Z3840⟩,⟨Z724,(R u63 Z1562 63),(R u120 Z2791 120),Z3951⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4069 u96 96),(R u1 Z90 1),(R u1 Z90 1)⟩,Z959,(R u101 Z1938 101),Z3415⟩,⟨(R u65 Z434 65),(R u21 Z1140 21),Z2268,Z3654⟩,⟨Z560,Z1384,(R u52 Z2542 52),Z3879⟩,⟨Z777,(R (R Z1629 u28 28) u64 64),(R u120 Z2899 120),Z3973⟩⟩,⟨⟨⟨Z141,Z4093,Z141,Z141⟩,(R u52 Z1005 52),Z2009,Z3458⟩,⟨(R u42 Z475 42),Z1196,(R (R Z2378 u106 106) u126 126),Z3722⟩,⟨(R Z614 u92 92),(R u85 Z1488 85),(R u52 Z2604 52),Z3905⟩,⟨Z797,(R u42 (R u36 Z1727 36) 42),(R u121 Z2940 121),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4026,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 (R u65 Z873 65) 85),(R u36 Z1822 36),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z288,Z4149,Z288,Z288⟩,(R u85 Z1066 85),(R u57 Z2076 57),Z3525⟩,⟨Z519,(R u121 Z1271 121),Z2417,Z3810⟩,⟨Z683,(R (R Z1548 u96 96) u126 126),(R u52 (R u36 Z2667 36) 52),Z3933⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4050 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,Z929,(R u101 Z1901 101),Z3323⟩,⟨Z383,(R u85 Z1107 85),Z2198,Z3589⟩,⟨Z544,(R Z1338 u92 92),Z2478,Z3859⟩,⟨Z747,(R u63 Z1571 63),Z2806,Z3955⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4073 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,Z970,(R u37 Z1959 37),Z3428⟩,⟨(R u65 Z449 65),(R u85 Z1157 85),(R u37 Z2287 37),Z3665⟩,⟨Z576,(R (R Z1392 u92 92) u123 123),(R u52 Z2554 52),Z3883⟩,⟨Z782,Z1659,(R u120 (R Z2908 u116 116) 120),Z3978⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4124,(R u36 Z156 36),(R u36 Z156 36)⟩,Z1018,(R u36 Z2022 36),Z3473⟩,⟨Z480,(R u120 Z1215 120),(R u63 Z2385 63),Z3739⟩,⟨Z618,Z1500,Z2636,Z3911⟩,⟨Z805,(R (R Z1762 u100 100) u106 106),(R u121 Z2944 121),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4031,(R u65 Z25 65),(R u65 Z25 65)⟩,Z901,(R (R u36 Z1840 36) u44 44),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64)⟩,⟨Z333,(R u85 (R Z1075 u69 69) 85),(R u121 Z2109 121),Z3557⟩,⟨Z528,Z1282,(R Z2432 u127 127),Z3817⟩,⟨Z704,Z1553,(R u101 (R u85 Z2736 85) 101),Z3940⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4056,(R u65 Z65 65),(R u65 Z65 65)⟩,Z934,(R u37 Z1908 37),Z3328⟩,⟨Z402,(R u85 Z1111 85),(R Z2217 u123 123),Z3614⟩,⟨Z548,Z1352,Z2486,Z3864⟩,⟨Z763,Z1596,(R Z2829 u56 56),Z3963⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4084,(R u65 Z118 65),(R u65 Z118 65)⟩,Z981,(R u37 Z1970 37),Z3434⟩,⟨Z462,(R u85 Z1169 85),(R u101 Z2316 101),Z3707⟩,⟨(R (R Z591 u28 28) u44 44),(R u21 Z1452 21),(R Z2588 u116 116),Z3896⟩,⟨Z787,(R u37 (R u1 Z1678 1) 37),(R u57 Z2927 57),Z3984⟩⟩,⟨⟨⟨Z172,Z4128,Z172,Z172⟩,(R (R Z1037 u92 92) u116 116),(R Z2035 u56 56),Z3495⟩,⟨Z496,(R u120 Z1224 120),(R u63 Z2390 63),Z3758⟩,⟨(R Z643 u5 5),(R u62 Z1507 62),(R (R Z2644 u116 116) u123 123),Z3919⟩,⟨Z812,(R u36 Z1773 36),(R u121 Z2981 121),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4037,(R u65 Z32 65),(R u65 Z32 65)⟩,Z920,(R u101 Z1889 101),(R u120 Z3307 120)⟩,⟨Z344,(R u21 Z1080 21),(R (R (R u42 Z2141 42) u44 44) u58 58),Z3569⟩,⟨Z532,(R (R Z1311 u28 28) u58 58),(R (R Z2457 u44 44) u46 46),Z3825⟩,⟨Z720,Z1558,Z2753,Z3944⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4060,(R u65 Z69 65),(R u65 Z69 65)⟩,Z945,(R u101 Z1932 101),Z3339⟩,⟨(R u1 Z408 1),(R u21 Z1130 21),(R Z2222 u123 123),Z3619⟩,⟨Z555,(R (R Z1365 u28 28) u59 59),Z2511,Z3874⟩,⟨Z773,(R (R Z1604 u96 96) u127 127),(R u120 Z2887 120),Z3967⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4088,(R u65 Z128 65),(R u65 Z128 65)⟩,Z988,(R u101 Z1995 101),Z3443⟩,⟨Z471,Z1182,Z2325,Z3715⟩,⟨Z604,(R u85 Z1481 85),(R Z2593 u116 116),Z3900⟩,⟨Z793,(R u101 (R u65 Z1704 65) 101),(R u121 Z2932 121),(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z179,Z4135,Z179,Z179⟩,(R (R Z1041 u92 92) u116 116),(R u120 Z2051 120),Z3506⟩,⟨(R Z507 u106 106),(R u57 Z1239 57),(R u63 Z2399 63),Z3763⟩,⟨Z650,Z1514,(R u52 (R u36 Z2650 36) 52),Z3923⟩,⟨Z821,Z1809,(R (R Z3099 u116 116) u123 123),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4021,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 (R u1 Z849 1) 21),(R Z1814 u100 100),(R u121 Z3150 121)⟩,⟨⟨Z261,Z4143,Z261,Z261⟩,(R u85 Z1062 85),(R u57 (R u42 Z2067 42) 57),Z3519⟩,⟨Z516,Z1256,Z2412,Z3774⟩,⟨Z671,Z1521,(R u52 (R u36 Z2661 36) 52),Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4044,(R u1 Z39 1),(R u1 Z39 1)⟩,Z925,(R u101 Z1895 101),Z3320⟩,⟨Z369,(R u85 Z1104 85),(R (R Z2193 u44 44) u59 59),Z3577⟩,⟨Z541,(R Z1335 u92 92),Z2468,Z3841⟩,⟨Z727,(R u63 Z1563 63),(R u120 Z2792 120),Z3952⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4070 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,Z967,(R u101 Z1941 101),Z3420⟩,⟨(R u65 Z437 65),(R u21 Z1142 21),(R (R Z2270 u100 100) u106 106),Z3658⟩,⟨Z562,(R (R Z1389 u92 92) u123 123),(R u52 Z2545 52),Z3880⟩,⟨Z778,(R Z1630 u64 64),(R u120 Z2900 120),Z3974⟩⟩,⟨⟨⟨Z149,Z4094,Z149,Z149⟩,(R u52 Z1008 52),Z2011,Z3467⟩,⟨(R u42 Z477 42),Z1199,(R (R Z2380 u106 106) u126 126),Z3724⟩,⟨(R Z615 u92 92),(R u85 Z1490 85),Z2606,Z3908⟩,⟨Z799,(R u42 Z1732 42),(R u121 Z2941 121),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4027,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R u65 Z875 65) 85),(R u52 (R u36 Z1824 36) 52),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z291,Z4151,Z291,Z291⟩,(R u85 Z1068 85),(R u57 Z2080 57),Z3545⟩,⟨Z520,(R u121 Z1274 121),Z2421,Z3811⟩,⟨(R Z697 u46 46),(R (R Z1549 u96 96) u126 126),(R u37 (R u21 Z2710 21) 37),Z3934⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4051,(R u65 Z62 65),(R u65 Z62 65)⟩,Z930,(R u101 (R Z1904 u69 69) 101),Z3325⟩,⟨Z386,(R u85 Z1108 85),Z2201,Z3593⟩,⟨Z545,Z1339,Z2483,Z3860⟩,⟨Z748,(R u63 Z1572 63),(R u63 Z2823 63),Z3958⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,Z971,(R u37 Z1960 37),Z3430⟩,⟨(R u65 Z450 65),(R u85 Z1166 85),(R u37 Z2291 37),Z3668⟩,⟨(R (R Z588 u28 28) u44 44),(R Z1393 u123 123),(R u52 Z2557 52),Z3885⟩,⟨Z783,(R u37 (R u1 Z1666 1) 37),(R u120 (R Z2910 u116 116) 120),Z3981⟩⟩,⟨⟨⟨Z158,Z4125,Z158,Z158⟩,Z1021,(R u36 Z2024 36),Z3488⟩,⟨Z486,(R u120 Z1218 120),Z2386,Z3752⟩,⟨(R Z639 u5 5),Z1501,Z2639,Z3913⟩,⟨Z807,Z1765,(R (R u121 Z2945 121) u123 123),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4034,(R u65 Z26 65),(R u65 Z26 65)⟩,Z903,(R u37 Z1873 37),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨Z334,Z1076,(R Z2112 u106 106),Z3563⟩,⟨Z529,Z1288,Z2435,Z3820⟩,⟨Z708,Z1554,(R u101 (R u85 Z2742 85) 101),Z3941⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4057,(R u65 Z66 65),(R u65 Z66 65)⟩,Z936,(R u37 Z1909 37),Z3331⟩,⟨Z403,(R u85 Z1112 85),(R Z2219 u123 123),Z3615⟩,⟨Z550,Z1353,Z2487,Z3866⟩,⟨Z765,(R (R Z1601 u96 96) u127 127),(R u120 Z2838 120),Z3964⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4085,(R u65 Z125 65),(R u65 Z125 65)⟩,Z982,(R u37 Z1972 37),Z3437⟩,⟨(R u42 Z463 42),(R u85 Z1170 85),(R u101 Z2317 101),Z3708⟩,⟨Z595,(R u21 Z1458 21),(R Z2589 u116 116),Z3897⟩,⟨Z789,(R u101 (R u65 Z1692 65) 101),(R u57 Z2928 57),Z3985⟩⟩,⟨⟨⟨Z173,Z4130,Z173,Z173⟩,(R Z1038 u116 116),(R u120 Z2045 120),Z3498⟩,⟨Z497,(R u120 Z1227 120),(R u63 Z2392 63),Z3759⟩,⟨Z645,Z1511,(R (R Z2645 u116 116) u123 123),Z3920⟩,⟨Z814,(R u36 Z1774 36),Z3052,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4040,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z921,(R u101 Z1890 101),(R (R (R Z3313 u96 96) u126 126) u127 127)⟩,⟨Z346,(R u21 Z1081 21),(R (R (R (R u42 Z2143 42) u44 44) u46 46) u58 58),Z3570⟩,⟨Z533,(R (R Z1312 u28 28) u58 58),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3830⟩,⟨Z721,Z1559,(R u62 Z2770 62),Z3945⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4062,(R u65 Z70 65),(R u65 Z70 65)⟩,Z953,(R u101 Z1933 101),Z3341⟩,⟨(R u1 Z411 1),(R u21 Z1131 21),Z2255,Z3620⟩,⟨Z556,(R (R Z1366 u28 28) u59 59),(R u121 Z2516 121),Z3875⟩,⟨Z774,Z1609,(R u120 Z2889 120),Z3968⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4089,(R u65 Z129 65),(R u65 Z129 65)⟩,Z989,(R u101 Z1996 101),Z3445⟩,⟨(R u42 Z472 42),Z1187,Z2359,Z3716⟩,⟨Z606,(R u85 Z1482 85),Z2594,Z3901⟩,⟨Z794,Z1712,(R u121 Z2933 121),Z3990⟩⟩,⟨⟨⟨Z181,Z4136,Z181,Z181⟩,(R u21 Z1052 21),Z2052,Z3510⟩,⟨(R Z510 u106 106),(R u57 Z1242 57),(R u63 Z2401 63),Z3764⟩,⟨Z654,(R u62 Z1515 62),(R u52 Z2651 52),Z3924⟩,⟨Z830,Z1810,(R (R (R Z3100 u92 92) u116 116) u123 123),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4024,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 (R u65 Z862 65) 85),(R u36 Z1819 36),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z284,Z4145,Z284,Z284⟩,(R u85 Z1064 85),(R u57 (R u42 Z2070 42) 57),Z3521⟩,⟨Z517,(R u121 Z1265 121),Z2413,Z3776⟩,⟨Z674,Z1532,(R u52 Z2662 52),Z3931⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4045,(R u1 Z43 1),(R u1 Z43 1)⟩,Z926,(R u101 Z1896 101),Z3321⟩,⟨Z370,(R u85 Z1105 85),(R (R Z2194 u44 44) u59 59),Z3578⟩,⟨Z542,(R Z1336 u92 92),Z2472,Z3854⟩,⟨Z730,(R u63 Z1566 63),(R u120 Z2795 120),Z3953⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4071 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z968,Z1957,Z3424⟩,⟨(R u65 Z441 65),(R u21 Z1144 21),(R (R Z2271 u100 100) u106 106),Z3661⟩,⟨Z565,(R (R Z1390 u92 92) u123 123),Z2548,Z3881⟩,⟨Z780,(R (R Z1631 u28 28) u64 64),(R u120 (R Z2906 u116 116) 120),Z3975⟩⟩,⟨⟨⟨(R u36 Z150 36),Z4097,(R u36 Z150 36),(R u36 Z150 36)⟩,(R Z1010 u28 28),(R u36 Z2016 36),Z3470⟩,⟨(R u42 Z478 42),(R Z1205 u56 56),(R (R Z2381 u106 106) u126 126),Z3733⟩,⟨(R Z616 u92 92),(R u85 Z1493 85),Z2613,Z3909⟩,⟨Z801,Z1757,(R u121 Z2942 121),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4028,(R u65 Z22 65),(R u65 Z22 65)⟩,Z883,(R u52 (R u36 Z1830 36) 52),(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62)⟩,⟨⟨(R Z298 u69 69),Z4156,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1069 85),(R u121 Z2102 121),Z3546⟩,⟨Z521,(R u121 Z1277 121),Z2426,Z3813⟩,⟨Z698,(R (R Z1550 u96 96) u126 126),(R u37 (R u21 Z2716 21) 37),Z3935⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4052,(R u65 Z63 65),(R u65 Z63 65)⟩,Z931,Z1905,Z3326⟩,⟨Z400,(R u85 Z1109 85),Z2205,Z3598⟩,⟨Z546,(R Z1340 u92 92),Z2484,Z3861⟩,⟨Z757,(R u63 Z1573 63),(R u63 Z2824 63),Z3961⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4076 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,Z972,(R u37 Z1961 37),Z3432⟩,⟨Z455,(R u85 Z1167 85),(R (R Z2299 u46 46) u61 61),Z3670⟩,⟨(R (R Z589 u28 28) u44 44),Z1447,(R Z2566 u58 58),Z3886⟩,⟨Z784,(R u37 (R u1 Z1672 1) 37),(R u120 (R Z2911 u116 116) 120),Z3982⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4126,(R u36 Z159 36),(R u36 Z159 36)⟩,Z1027,Z2026,Z3489⟩,⟨Z488,Z1220,(R u63 Z2388 63),Z3755⟩,⟨(R Z640 u5 5),Z1503,(R (R Z2641 u116 116) u123 123),Z3915⟩,⟨Z808,(R u36 Z1770 36),(R u121 Z2974 121),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4035 u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,Z906,(R u37 Z1875 37),(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64)⟩,⟨Z335,(R u21 Z1077 21),(R (R (R (R u42 Z2138 42) u44 44) u46 46) u58 58),Z3564⟩,⟨Z530,Z1294,Z2444,Z3821⟩,⟨Z718,Z1556,(R u101 (R u85 Z2745 85) 101),Z3942⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,Z941,(R u37 Z1911 37),Z3333⟩,⟨Z404,Z1128,(R Z2220 u123 123),Z3616⟩,⟨Z551,(R (R Z1363 u28 28) u59 59),Z2488,Z3868⟩,⟨Z771,(R (R Z1602 u96 96) u127 127),(R u120 Z2839 120),Z3965⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4086,(R u65 Z126 65),(R u65 Z126 65)⟩,Z983,(R u101 Z1985 101),Z3439⟩,⟨(R u42 Z466 42),(R u85 Z1171 85),(R u101 Z2320 101),Z3710⟩,⟨Z598,(R Z1470 u61 61),(R Z2590 u116 116),Z3898⟩,⟨Z790,(R u101 (R u65 Z1698 65) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3986⟩⟩,⟨⟨⟨Z175,Z4133,Z175,Z175⟩,(R (R Z1039 u92 92) u116 116),Z2046,Z3500⟩,⟨Z499,(R Z1229 u96 96),(R u63 Z2394 63),Z3760⟩,⟨Z647,Z1512,(R Z2646 u123 123),Z3921⟩,⟨Z816,(R u36 Z1775 36),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z4008⟩⟩⟩,⟨⟨⟨⟨Z35,Z4041,Z35,Z35⟩,Z922,(R u101 Z1891 101),Z3317⟩,⟨(R Z349 u69 69),(R u21 Z1083 21),Z2170,Z3572⟩,⟨Z534,(R (R Z1314 u28 28) u58 58),(R (R Z2460 u44 44) u64 64),Z3833⟩,⟨Z722,(R u63 Z1560 63),(R u62 Z2771 62),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4065 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,Z954,(R u101 Z1936 101),Z3408⟩,⟨(R u1 Z417 1),(R u21 Z1132 21),Z2256,Z3652⟩,⟨Z557,(R Z1367 u59 59),Z2537,Z3876⟩,⟨Z775,Z1620,(R u120 Z2893 120),Z3971⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4090,(R u65 Z130 65),(R u65 Z130 65)⟩,Z990,(R u101 Z1997 101),Z3446⟩,⟨Z473,Z1190,Z2370,Z3718⟩,⟨(R Z612 u92 92),(R u85 Z1484 85),(R u52 Z2600 52),Z3902⟩,⟨Z795,(R u42 (R u36 Z1723 36) 42),(R u121 Z2934 121),Z3991⟩⟩,⟨⟨⟨Z184,Z4138,Z184,Z184⟩,(R u21 (R Z1059 u5 5) 21),(R u120 Z2053 120),Z3512⟩,⟨Z512,(R u57 Z1245 57),(R u63 Z2402 63),Z3767⟩,⟨Z656,(R u62 Z1516 62),(R u52 (R u36 Z2655 36) 52),(R Z3925 u96 96)⟩,⟨(R u21 (R u1 Z836 1) 21),Z1811,(R (R Z3101 u92 92) u123 123),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4025,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 (R u65 Z868 65) 85),(R u52 (R u36 Z1821 36) 52),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z287,Z4148,Z287,Z287⟩,(R u85 Z1065 85),(R u57 (R u42 Z2074 42) 57),Z3524⟩,⟨Z518,(R u121 Z1268 121),Z2415,Z3778⟩,⟨Z677,Z1543,(R u52 (R u36 Z2663 36) 52),Z3932⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4047,(R u1 Z44 1),(R u1 Z44 1)⟩,Z927,(R u101 Z1898 101),Z3322⟩,⟨Z372,(R u85 Z1106 85),(R (R Z2195 u44 44) u59 59),Z3579⟩,⟨Z543,(R Z1337 u92 92),Z2474,Z3858⟩,⟨Z731,(R u63 Z1569 63),(R Z2804 u126 126),Z3954⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4072 u96 96),(R u1 Z103 1),(R u1 Z103 1)⟩,Z969,Z1958,Z3427⟩,⟨(R u65 Z447 65),(R u85 Z1156 85),(R (R Z2273 u100 100) u106 106),Z3663⟩,⟨Z566,(R (R Z1391 u92 92) u123 123),(R u52 Z2553 52),Z3882⟩,⟨Z781,(R (R Z1632 u28 28) u64 64),(R u120 (R Z2907 u116 116) 120),Z3976⟩⟩,⟨⟨⟨Z155,Z4098,Z155,Z155⟩,Z1016,Z2020,Z3471⟩,⟨(R u42 Z479 42),Z1214,Z2382,Z3735⟩,⟨(R Z617 u92 92),Z1496,Z2632,Z3910⟩,⟨Z804,(R (R Z1760 u100 100) u106 106),(R u121 Z2943 121),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4029,(R u65 Z23 65),(R u65 Z23 65)⟩,Z898,(R u52 (R u36 Z1837 36) 52),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64)⟩,⟨⟨Z331,Z4157,Z331,Z331⟩,(R u85 Z1073 85),(R u121 Z2106 121),Z3550⟩,⟨Z522,(R u121 Z1280 121),(R Z2429 u127 127),Z3816⟩,⟨Z702,(R (R Z1552 u96 96) u126 126),(R u37 (R u21 Z2719 21) 37),Z3937⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4055,(R u65 Z64 65),(R u65 Z64 65)⟩,Z932,(R u37 Z1906 37),Z3327⟩,⟨Z401,(R u85 Z1110 85),Z2214,Z3613⟩,⟨Z547,Z1341,Z2485,Z3863⟩,⟨Z761,Z1591,(R u63 Z2826 63),Z3962⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4083,(R u65 Z117 65),(R u65 Z117 65)⟩,Z980,(R u37 Z1969 37),Z3433⟩,⟨Z459,(R u85 Z1168 85),(R u101 Z2311 101),Z3689⟩,⟨(R (R Z590 u28 28) u44 44),(R u21 Z1449 21),Z2586,Z3895⟩,⟨Z785,(R u37 (R u1 Z1677 1) 37),(R u57 Z2926 57),Z3983⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4127,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z1036 u92 92),(R u36 Z2029 36),Z3491⟩,⟨Z491,(R u120 Z1221 120),Z2389,Z3756⟩,⟨(R Z642 u5 5),(R u62 Z1504 62),(R (R Z2642 u116 116) u123 123),Z3918⟩,⟨Z810,(R u36 Z1771 36),(R u121 Z2976 121),Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4036,(R u65 Z31 65),(R u65 Z31 65)⟩,Z908,(R u37 (R Z1888 u5 5) 37),(R (R u63 (R Z3236 u59 59) 63) u64 64)⟩,⟨Z343,(R u21 Z1078 21),(R (R (R (R u42 Z2140 42) u44 44) u46 46) u58 58),Z3566⟩,⟨Z531,(R (R Z1310 u28 28) u58 58),(R (R (R Z2456 u44 44) u46 46) u64 64),Z3823⟩,⟨Z719,(R u63 Z1557 63),(R u101 (R u85 Z2746 85) 101),Z3943⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4059,(R u65 Z68 65),(R u65 Z68 65)⟩,Z944,(R u37 Z1912 37),Z3337⟩,⟨Z405,Z1129,(R Z2221 u123 123),Z3618⟩,⟨Z554,(R (R Z1364 u28 28) u59 59),(R u57 Z2490 57),Z3873⟩,⟨Z772,(R (R Z1603 u96 96) u127 127),(R Z2858 u127 127),(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4087,(R u65 Z127 65),(R u65 Z127 65)⟩,Z985,(R u101 Z1988 101),Z3441⟩,⟨(R u42 Z469 42),Z1180,(R u101 Z2322 101),Z3713⟩,⟨Z600,(R u85 Z1475 85),(R Z2591 u116 116),Z3899⟩,⟨Z791,(R u101 (R u65 Z1703 65) 101),(R u121 Z2931 121),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z178,Z4134,Z178,Z178⟩,(R (R Z1040 u92 92) u116 116),(R u120 Z2047 120),Z3505⟩,⟨Z502,Z1235,(R u63 Z2398 63),Z3762⟩,⟨Z648,(R u62 Z1513 62),(R u52 Z2649 52),Z3922⟩,⟨Z818,Z1808,Z3090,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4042,(R u1 Z37 1),(R u1 Z37 1)⟩,Z923,(R u101 Z1892 101),Z3318⟩,⟨(R Z352 u69 69),(R u21 Z1085 21),Z2188,Z3574⟩,⟨Z538,Z1319,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3835⟩,⟨Z723,Z1561,(R Z2776 u56 56),Z3948⟩⟩,⟨⟨⟨Z88,(R Z4066 u96 96),Z88,Z88⟩,Z956,(R u101 Z1937 101),Z3412⟩,⟨Z429,(R u21 Z1133 21),Z2259,Z3653⟩,⟨Z558,Z1378,Z2541,Z3878⟩,⟨Z776,(R (R Z1628 u28 28) u64 64),(R u120 Z2894 120),Z3972⟩⟩,⟨⟨⟨Z139,Z4092,Z139,Z139⟩,(R u52 Z996 52),(R u101 Z2000 101),Z3447⟩,⟨(R u42 Z474 42),Z1193,(R (R Z2376 u106 106) u126 126),Z3719⟩,⟨Z613,(R u85 Z1487 85),(R u52 Z2601 52),(R Z3903 u96 96)⟩,⟨Z796,(R u42 (R u36 Z1726 36) 42),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4141,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u85 Z1060 85),(R u120 Z2057 120),Z3515⟩,⟨Z513,(R u57 Z1248 57),Z2404,Z3769⟩,⟨(R Z669 u69 69),(R u62 Z1518 62),(R u52 Z2656 52),Z3926⟩,⟨(R u21 (R u1 Z842 1) 21),(R Z1812 u100 100),(R (R (R Z3102 u92 92) u116 116) u123 123),(R Z4019 u96 96)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
