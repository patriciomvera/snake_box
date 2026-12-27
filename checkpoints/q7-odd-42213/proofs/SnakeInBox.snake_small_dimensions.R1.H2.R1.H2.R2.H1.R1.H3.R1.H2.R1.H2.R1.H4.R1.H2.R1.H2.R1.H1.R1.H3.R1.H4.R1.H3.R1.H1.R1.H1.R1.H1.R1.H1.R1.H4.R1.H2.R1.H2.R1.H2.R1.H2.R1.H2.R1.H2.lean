import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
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
private def s2753263 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 51682885550102) (lf 3326211)) (node (lf 9887797121271134789636) (lf 12416622761) (lf 1827035) (lf 3244383)) (node (lf 5838659591) (lf 8412670172895966150788) (lf 136904835916005) (lf 98967321215016)) (node (lf 125905424130181) (lf 15906611405) (lf 1728691) (lf 136354877866086))) (node (node (lf 1089541) (lf 11745419407) (lf 2040025) (lf 3260709)) (node (lf 927837190414786694) (lf 483357) (lf 17248805073) (lf 92368640737296)) (node (lf 1270064576834273307) (lf 14027382981) (lf 1925347) (lf 125356405981236)) (node (lf 127005338443943) (lf 16040714439) (lf 17114833147) (lf 127005338443943))) (node (node (lf 7231862348606289805445) (lf 97318457376912) (lf 68725718556749) (lf 3277107)) (node (lf 10134659219) (lf 1564859) (lf 59930162520133) (lf 116558702215196)) (node (lf 855771900466610318) (lf 647245) (lf 1067481769849749676) (lf 1925187)) (node (lf 101716168335525) (lf 1728595) (lf 139105000063196) (lf 101716168335525))) (node (node (lf 13356032135) (lf 101716973625493) (lf 14832803997) (lf 3342663)) (node (lf 5704687637) (lf 1728707) (lf 1892455) (lf 1597603)) (node (lf 1466531) (lf 1794243) (lf 7382859856) (lf 139652204838996)) (node (lf 1417379) (lf 50583239802900) (lf 1153061709118423230) (lf 1417379)))) (node (node (node (lf 548883) (lf 1062946280693858444) (lf 972895731106496662) (lf 3178765)) (node (lf 95118293049477) (lf 136351858458792) (lf 17114587343) (lf 3342691)) (node (lf 14429642899) (lf 12027664488512300269574) (lf 15638257833) (lf 117659019165736)) (node (lf 6641602578041397330052) (lf 1695823) (lf 140754200363224) (lf 16644923512))) (node (node (lf 4630618117) (lf 1450033) (lf 8255168603) (lf 3227943)) (node (lf 7674566190327676371080) (lf 434205) (lf 1153043565163249872) (lf 116557896908816)) (node (lf 981886983818403986) (lf 15638077639) (lf 7315693645) (lf 136351522422836)) (node (lf 11745419399) (lf 8781650092566125265038) (lf 17114816699) (lf 11745419399))) (node (node (lf 4764803079) (lf 3557187603) (lf 12839352759550854397980) (lf 3309885)) (node (lf 14161240211) (lf 17114325167) (lf 59380406698052) (lf 10469859356)) (node (lf 999903581216882830) (lf 745551) (lf 7449927759) (lf 16644595832)) (node (lf 128105521160357) (lf 6107619411) (lf 69827243663423) (lf 128105521160357))) (node (node (lf 2751537159) (lf 99517749035156) (lf 139103053717709) (lf 3260747)) (node (lf 117110136283283) (lf 55531042021381) (lf 60480052543558) (lf 14362632278)) (node (lf 29139809902597) (lf 5436448837) (lf 1007715) (lf 15772336214)) (node (lf 1925295) (lf 121510330671253) (lf 17249067261) (lf 1925295)))) (node (node (node (lf 1335429) (lf 7449485359) (lf 14564384981) (lf 3277077)) (node (lf 918828891648401540) (lf 1007675) (lf 14967070935) (lf 3285391)) (node (lf 14429642887) (lf 13893165191) (lf 1117020816129425576) (lf 15771959336)) (node (lf 8412526040113556504708) (lf 6375989319) (lf 1153058409375531192) (lf 17047576702))) (node (node (lf 10000343173) (lf 3288703017) (lf 16846151899) (lf 3162411)) (node (lf 7674638256168252833928) (lf 1024029) (lf 1153043564894748832) (lf 138548129792016)) (node (lf 990879889489084564) (lf 14564335753) (lf 7315497005) (lf 14228676692)) (node (lf 1384489) (lf 1513254010252525584) (lf 8389615725) (lf 1384489))) (node (node (lf 4765048839) (lf 12550840499) (lf 14832853205) (lf 3178821)) (node (lf 3556941843) (lf 507952) (lf 130307497681061) (lf 139648446742556)) (node (lf 10805813393) (lf 12175328519692063703106) (lf 69826438291535) (lf 17047249022)) (node (lf 385069) (lf 14295916691) (lf 69827176546366) (lf 385069))) (node (node (lf 9740061023700435124228) (lf 12416508055) (lf 9298154428528259072156) (lf 3244369)) (node (lf 117110136283269) (lf 15369609413) (lf 131407277777095) (lf 1925155)) (node (lf 55528894275589) (lf 7315497029) (lf 811059) (lf 126459138850916)) (node (lf 1417261) (lf 990909030104334484) (lf 3162371) (lf 1417261)))) (node (node (node (lf 1597575) (lf 7449600047) (lf 16711885015) (lf 3195163)) (node (lf 13892722831) (lf 12550824091) (lf 17114587351) (lf 3342715)) (node (lf 1476558856) (lf 127008023109831) (lf 876643) (lf 12080144436)) (node (lf 10846892702916925472774) (lf 14966989007) (lf 8523833435) (lf 10846892702916925472774))) (node (node (lf 13221601413) (lf 3288670225) (lf 1810525) (lf 3309867)) (node (lf 1812127763) (lf 1564735) (lf 106993846205060452603936802) (lf 92369446043676)) (node (lf 10805797015) (lf 1044949476048404616) (lf 139104127590605) (lf 15302418532)) (node (lf 26391030841380) (lf 1712333) (lf 141304224653533) (lf 26391030841380))) (node (node (lf 13355786375) (lf 1482805) (lf 121510733455517) (lf 3162439)) (node (lf 3557007381) (lf 680003) (lf 1062977070778040484) (lf 12080930868)) (node (lf 417827) (lf 1925325) (lf 1144045712696983758) (lf 14227955796)) (node (lf 876591) (lf 8043744303020015894674) (lf 140204578824383) (lf 876591))) (node (node (lf 92918464454789) (lf 104465954128022) (lf 1576312102422495310) (lf 3277149)) (node (lf 954862087049461892) (lf 15369543813) (lf 1071984270166999206) (lf 16912449571)) (node (lf 99517413531813) (lf 15906513101) (lf 2056403) (lf 138553766936676)) (node (lf 7315234853) (lf 52232641372183) (lf 3252619) (lf 7315234853))))) (node (node (node (node (lf 155653) (lf 11611185293) (lf 122609976533143) (lf 3350935)) (node (lf 86321394720901) (lf 16711622837) (lf 14967038159) (lf 3318163)) (node (lf 1252047976952643590) (lf 1630279) (lf 15638257893) (lf 11274838056)) (node (lf 99517413499013) (lf 14832738445) (lf 137454121795762) (lf 138553901154406))) (node (node (lf 1409359877) (lf 16040452263) (lf 6376104027) (lf 3309861)) (node (lf 216182128902242312) (lf 1024059) (lf 17248805025) (lf 98965710602256)) (node (lf 10537361555) (lf 14564253893) (lf 2056427) (lf 126455917625396)) (node (lf 11342766215) (lf 13893165199) (lf 16980599003) (lf 11342766215))) (node (node (lf 1105927) (lf 97318323159184) (lf 51132995575837) (lf 3309875)) (node (lf 10403094675) (lf 17114325179) (lf 59930162520101) (lf 117658213859356)) (node (lf 999887088542466190) (lf 630851) (lf 1135037413930401964) (lf 1597547)) (node (lf 101716168335497) (lf 5839167571) (lf 140754468831452) (lf 101716168335497))) (node (node (lf 7305658333200028598407) (lf 101167217918116) (lf 16980353229) (lf 3162443)) (node (lf 83418980840616371454885892) (lf 1859779) (lf 61029808365639) (lf 14227767331)) (node (lf 1859747) (lf 1925339) (lf 7382859824) (lf 125358687682646)) (node (lf 1532077) (lf 46734747664404) (lf 1153061708313116862) (lf 1532077)))) (node (node (node (lf 9518817198302440767492) (lf 1433647) (lf 999917878962077846) (lf 3244301)) (node (lf 112710479093893) (lf 1531963) (lf 1827023) (lf 3178861)) (node (lf 1237127) (lf 12027736546106338197510) (lf 16712016101) (lf 125355600674856)) (node (lf 8412526040113757855906) (lf 5436465223) (lf 140754200363192) (lf 16912449643))) (node (node (lf 2483200005) (lf 3288719401) (lf 4501428942933745877018) (lf 3260711)) (node (lf 7674638247921714299016) (lf 1024053) (lf 999920078052524192) (lf 117657408552976)) (node (lf 1286173) (lf 15638143175) (lf 7315693613) (lf 138550545711156)) (node (lf 15503581351) (lf 1712209) (lf 16846119099) (lf 15503581351))) (node (node (lf 1543626759) (lf 3959840787) (lf 12839492372788973043740) (lf 3211583)) (node (lf 7748434236364146507923) (lf 2089151) (lf 59380406698020) (lf 15771861020)) (node (lf 10805813393) (lf 876623) (lf 7449927727) (lf 16912449603)) (node (lf 8560081976655523119240) (lf 5839151123) (lf 69827243532351) (lf 8560081976655523119240))) (node (node (lf 1140924421) (lf 101167217803412) (lf 121510330736797) (lf 3293515)) (node (lf 99516339626117) (lf 11953868503918561476612) (lf 60480052543526) (lf 15302156388)) (node (lf 55528894308389) (lf 6241787981) (lf 1007699) (lf 136353804124246)) (node (lf 1532067) (lf 990910679573217476) (lf 17249067257) (lf 1532067)))) (node (node (node (lf 1597573) (lf 4228243495) (lf 136903762043093) (lf 3211543)) (node (lf 1216014783430647814) (lf 4228341811) (lf 17114587355) (lf 3252619)) (node (lf 1543675913) (lf 15503909063) (lf 1925227) (lf 136350717116456)) (node (lf 1368103) (lf 7449731143) (lf 2056315) (lf 138555109113976))) (node (node (lf 11074084997) (lf 401453) (lf 14698569883) (lf 3195179)) (node (lf 1204243) (lf 8389042205) (lf 1153042465383121056) (lf 139647641436176)) (node (lf 990879889489084556) (lf 15638143113) (lf 68726792429645) (lf 14362001475)) (node (lf 26940786663461) (lf 1712335) (lf 8389501021) (lf 26940786663461))) (node (node (lf 9597689991) (lf 12148170899) (lf 16980353243) (lf 3227973)) (node (lf 5704425491) (lf 1597507) (lf 130307766132933) (lf 11274616867)) (node (lf 1335331) (lf 1695949) (lf 69826438291503) (lf 117661971955796)) (node (lf 483373) (lf 14698602707) (lf 69827176415294) (lf 483373))) (node (node (lf 92918464454791) (lf 12013854871) (lf 1826911) (lf 3293521)) (node (lf 810733704834072708) (lf 13758931077) (lf 131407277777063) (lf 1335403)) (node (lf 88253503491431971867082756) (lf 7315628109) (lf 679987) (lf 15301697636)) (node (lf 3288703013) (lf 990910679573102740) (lf 3187075) (lf 3288703013)))) (node (node (node (lf 1335443) (lf 11879702695) (lf 1777877) (lf 3244315)) (node (lf 11745222791) (lf 16845856923) (lf 17114587343) (lf 85771570872336)) (node (lf 180232) (lf 118211393151111) (lf 1007723) (lf 13087703092)) (node (lf 10847144907794593103878) (lf 16040730831) (lf 8523833403) (lf 10847144907794593103878))) (node (node (lf 11074183301) (lf 401425) (lf 68725718605909) (lf 3326251)) (node (lf 3422740499) (lf 8523341883) (lf 15504023779) (lf 98966515908636)) (node (lf 10805764239) (lf 1044953874094915720) (lf 139104127590573) (lf 15435874371)) (node (lf 22542538801160) (lf 14027432081) (lf 1153060609606910172) (lf 22542538801160))) (node (node (lf 11208351879) (lf 3557187621) (lf 139103053766813) (lf 3211591)) (node (lf 5704491029) (lf 811075) (lf 1044961022799544484) (lf 548899)) (node (lf 811043) (lf 1695939) (lf 1076488969238724782) (lf 15772319828)) (node (lf 876603) (lf 1744981) (lf 140203773386943) (lf 876603))) (node (node (lf 9731907717) (lf 101167016493206) (lf 1576329145188302926) (lf 3342685)) (node (lf 954862087519248516) (lf 125908377247941) (lf 1044962122311188646) (lf 16912769148)) (node (lf 95119098552453) (lf 14027432077) (lf 2056371) (lf 139653278580836)) (node (lf 892973) (lf 51682885648454) (lf 3260675) (lf 892973))))) (node (node (node (node (lf 155655) (lf 15906218149) (lf 999917878962176198) (lf 3211529)) (node (lf 95118293082253) (lf 16711622825) (lf 17114587351) (lf 3342687)) (node (lf 1237139) (lf 56630687948871) (lf 128108608659625) (lf 13087604776)) (node (lf 125906229502117) (lf 15906480269) (lf 2039929) (lf 139653412798566))) (node (node (lf 2483101701) (lf 16040583343) (lf 8255152219) (lf 3326245)) (node (lf 360314359609671688) (lf 8389091357) (lf 17248755873) (lf 9664225296)) (node (lf 12550643867) (lf 15637995717) (lf 1941613) (lf 12080472116)) (node (lf 15503532199) (lf 16040845519) (lf 16980598971) (lf 15503532199))) (node (node (lf 1543577607) (lf 1466419) (lf 68725718556701) (lf 3326259)) (node (lf 14161191059) (lf 17114325179) (lf 55531981545509) (lf 125354795368476)) (node (lf 999903581619568790) (lf 745549) (lf 1957999) (lf 1925315)) (node (lf 128105521160359) (lf 6107603027) (lf 2089087) (lf 128105521160359))) (node (node (lf 1122313) (lf 101167217918100) (lf 14832738461) (lf 3195211)) (node (lf 99516339626131) (lf 1613893) (lf 56631493189671) (lf 14228414548)) (node (lf 1351717) (lf 1053962173398220994) (lf 7382630448) (lf 126458199326806)) (node (lf 1433763) (lf 50583239688212) (lf 1148555359906676926) (lf 1433763)))) (node (node (node (lf 1106053) (lf 3288719399) (lf 999917328870719638) (lf 3293453)) (node (lf 112711552966797) (lf 516155) (lf 2089183) (lf 3309933)) (node (lf 14429642887) (lf 14430101703) (lf 15638241449) (lf 126455112319016)) (node (lf 8412490009117514285188) (lf 6376005711) (lf 140754200232120) (lf 16913358972))) (node (node (lf 4630683653) (lf 3288719401) (lf 14967087323) (lf 3309863)) (node (lf 7674638256168252850316) (lf 368669) (lf 1153043565163249824) (lf 125353990062096)) (node (lf 88521223397525) (lf 15637995657) (lf 8389501005) (lf 139650057355316)) (node (lf 15503515783) (lf 5436465169) (lf 9372081034554964132026) (lf 15503515783))) (node (node (lf 2617434119) (lf 11289668610479358230546) (lf 12839492372788972978204) (lf 3277119)) (node (lf 1220629) (lf 17114325167) (lf 55531914428452) (lf 136349911810076)) (node (lf 1319069) (lf 745539) (lf 8523735119) (lf 16913031292)) (node (lf 8560118005452542083208) (lf 14430150867) (lf 69826438225983) (lf 8560118005452542083208))) (node (node (lf 2751537157) (lf 12819308711) (lf 139103053717661) (lf 3342667)) (node (lf 117108525670533) (lf 11953940561512599404548) (lf 56631426072614) (lf 15435874339)) (node (lf 55528088969221) (lf 7315529805) (lf 1007667) (lf 138552827412566)) (node (lf 1925307) (lf 990910679573217428) (lf 17249050873) (lf 1925307)))) (node (node (node (lf 1204359) (lf 7449468967) (lf 1777879) (lf 3277079)) (node (lf 9731956871) (lf 3959840795) (lf 140202699579599) (lf 3187075)) (node (lf 1476558856) (lf 14430036103) (lf 893035) (lf 138549740404776)) (node (lf 56628003282983) (lf 7449862223) (lf 8523849851) (lf 139654620758136))) (node (node (lf 13221568645) (lf 3288670225) (lf 16846119067) (lf 3244331)) (node (lf 1543675923) (lf 8388976669) (lf 1859683) (lf 10469269532)) (node (lf 990878240020267148) (lf 1044953874766020804) (lf 68726792429613) (lf 14362894422)) (node (lf 22542605918217) (lf 14027448465) (lf 68727664902236) (lf 22542605918217))) (node (node (lf 10134560903) (lf 1532083) (lf 14832853149) (lf 3293509)) (node (lf 46732801122323) (lf 565315) (lf 128108474179749) (lf 11275624488)) (node (lf 303139) (lf 1679555) (lf 140203773452495) (lf 125358553464916)) (node (lf 876589) (lf 14430134419) (lf 69826371108926) (lf 876589))) (node (node (lf 9731907719) (lf 12819161239) (lf 69825364451415) (lf 3342673)) (node (lf 954848892909928580) (lf 15369674949) (lf 131407143297191) (lf 1925283)) (node (lf 88255274378863047984037892) (lf 14027432133) (lf 67076786634802) (lf 15772450916)) (node (lf 401453) (lf 1761367) (lf 3195139) (lf 401453)))) (node (node (node (lf 1597587) (lf 16040468655) (lf 16711885013) (lf 3178789)) (node (lf 13892706439) (lf 1126004372998078618) (lf 17248805085) (lf 9663963152)) (node (lf 163848) (lf 127008023044231) (lf 1941739) (lf 116560312827956)) (node (lf 11745435815) (lf 14027448463) (lf 8255135803) (lf 11745435815))) (node (node (lf 13221666949) (lf 97318524493969) (lf 51133398294557) (lf 3195187)) (node (lf 5570224147) (lf 8523341871) (lf 8634112179769926238370) (lf 10469531676)) (node (lf 12819112087) (lf 1044953874766020744) (lf 139104127393965) (lf 15436636262)) (node (lf 26391030841352) (lf 14027432081) (lf 140754468946156) (lf 26391030841352))) (node (node (lf 11208417415) (lf 3557072917) (lf 14832804045) (lf 3227975)) (node (lf 3556941829) (lf 1614019) (lf 1062975421309026468) (lf 1597475)) (node (lf 1351843) (lf 1794255) (lf 1144045712696787118) (lf 136353669906516)) (node (lf 10994736881380318609442) (lf 51132995510293) (lf 1153061709118554334) (lf 10994736881380318609442))) (node (node (lf 11342520453) (lf 104465954029718) (lf 14967070935) (lf 3162463)) (node (lf 1237015) (lf 125907840311429) (lf 1071984270166769830) (lf 17046683683)) (node (lf 99517145063557) (lf 14832738501) (lf 1859795) (lf 15435915366)) (node (lf 11879686309) (lf 51682885648406) (lf 3293443) (lf 11879686309))))) (node (node (node (node (lf 548871) (lf 15906218125) (lf 999917878962176150) (lf 3293449)) (node (lf 112710479126669) (lf 136901614280873) (lf 1827031) (lf 3162467)) (node (lf 14429642899) (lf 56630687883271) (lf 16712016103) (lf 116559507521576)) (node (lf 125906229436549) (lf 8707854109071898083468) (lf 141303956185273) (lf 16643981419))) (node (node (lf 4630585349) (lf 16040452239) (lf 6376087635) (lf 3211559)) (node (lf 6493974569610265067656) (lf 434221) (lf 17248690337) (lf 13087408144)) (node (lf 14698127515) (lf 13356277897) (lf 8389501029) (lf 15772057652)) (node (lf 127004935774343) (lf 16040714383) (lf 17114816731) (lf 127004935774343))) (node (node (lf 2617319431) (lf 3959857203) (lf 68725718491165) (lf 3277117)) (node (lf 14161207443) (lf 1564847) (lf 59930162274341) (lf 126454307012636)) (node (lf 999903581619536014) (lf 647235) (lf 8523735143) (lf 16643981379)) (node (lf 101716168319113) (lf 5704933395) (lf 69827243663455) (lf 101716168319113))) (node (node (lf 1140924423) (lf 828761849185206420) (lf 16980353181) (lf 3244363)) (node (lf 117108525670547) (lf 55531042086981) (lf 61029808136231) (lf 14362001443)) (node (lf 55528357437477) (lf 1679437) (lf 7248412720) (lf 14362173526)) (node (lf 1532079) (lf 117112149942421) (lf 141304359002361) (lf 1532079)))) (node (node (node (lf 1204357) (lf 4228259887) (lf 14564384981) (lf 3293455)) (node (lf 918820095555379332) (lf 483379) (lf 140202699612375) (lf 3342701)) (node (lf 1761431) (lf 15503843527) (lf 16712016041) (lf 11275165736)) (node (lf 8412526037914533249156) (lf 7449747535) (lf 136904768684216) (lf 17046683755))) (node (node (lf 4630814725) (lf 401455) (lf 16846135515) (lf 3326247)) (node (lf 7674638256168252850312) (lf 1024045) (lf 1153043565163184288) (lf 136349106503696)) (node (lf 121506840682645) (lf 15638143173) (lf 8389500973) (lf 14227767363)) (node (lf 8486285992611741450374) (lf 5436448785) (lf 2072701) (lf 8486285992611741450374))) (node (node (lf 4764917767) (lf 1482931) (lf 12839492372788570325020) (lf 3350935)) (node (lf 1946329107) (lf 516145) (lf 59380406452260) (lf 138548935098396)) (node (lf 1319057) (lf 876635) (lf 8523735087) (lf 17046683715)) (node (lf 8560118009301034107016) (lf 14698586323) (lf 69827176546398) (lf 8560118009301034107016))) (node (node (lf 2751602697) (lf 12819308695) (lf 139103053652125) (lf 3211601)) (node (lf 117110136348821) (lf 14295867589) (lf 60480052314150) (lf 15436374118)) (node (lf 55528894341157) (lf 6241755205) (lf 811091) (lf 139652339056726)) (node (lf 1053944579064430754) (lf 972894631594852500) (lf 141304291885304) (lf 1053944579064430754)))) (node (node (node (lf 1335431) (lf 4228243471) (lf 16711885015) (lf 3293463)) (node (lf 11745239183) (lf 16845889723) (lf 14967038159) (lf 3219847)) (node (lf 180244) (lf 15503777927) (lf 909419) (lf 139649252048936)) (node (lf 56627600613383) (lf 14027448519) (lf 8389615707) (lf 139654889193596))) (node (node (lf 11074117765) (lf 401449) (lf 9224371956933029675162) (lf 3260715)) (node (lf 3422724115) (lf 11658900732827557789724) (lf 6913040483) (lf 10940022812)) (node (lf 990879889489035404) (lf 972891882010476680) (lf 110016824868412175078228012) (lf 15301640259)) (node (lf 216195324652584968) (lf 14027448465) (lf 141304224768221) (lf 216195324652584968))) (node (node (lf 11208302727) (lf 1466515) (lf 139103053766869) (lf 3342661)) (node (lf 1946329093) (lf 581699) (lf 1062977070778040516) (lf 12080021539)) (node (lf 319523) (lf 1794253) (lf 140203773452463) (lf 126458065109076)) (node (lf 483375) (lf 14698569875) (lf 141304358887647) (lf 483375))) (node (node (lf 11342520455) (lf 104465954128038) (lf 69825364418639) (lf 3178845)) (node (lf 954862087519248530) (lf 14295801989) (lf 1071984270166999238) (lf 16644333688)) (node (lf 88255274414894044026257412) (lf 14832771277) (lf 2056419) (lf 136354743648356)) (node (lf 368677) (lf 52232641470535) (lf 3227907) (lf 368677)))) (node (node (node (lf 873787397950718084) (lf 12819226791) (lf 16711885013) (lf 3227941)) (node (lf 13892968591) (lf 483381) (lf 17248805081) (lf 10939924496)) (node (lf 1270046982634954770) (lf 8486466157489704943750) (lf 1958123) (lf 117659824472116)) (node (lf 96218610196615) (lf 14966972615) (lf 114248139091603012690067514) (lf 96218610196615))) (node (node (lf 13221798021) (lf 97318390276241) (lf 68725718605853) (lf 3227955)) (node (lf 3025491222364862709779) (lf 1432213954964701230) (lf 1876069) (lf 13087506460)) (node (lf 14966841499) (lf 1044953874766004360) (lf 1135037413930598572) (lf 876611)) (node (lf 26391030824968) (lf 1712273) (lf 140754468946140) (lf 26391030824968))) (node (node (lf 13355901063) (lf 29140413874196) (lf 16980353237) (lf 3293511)) (node (lf 5704425477) (lf 1630403) (lf 1062977070777794724) (lf 1335363)) (node (lf 1368227) (lf 1925327) (lf 7449976881) (lf 138552693194836)) (node (lf 1433773) (lf 50583239802948) (lf 1153061709118554302) (lf 1433773))) (node (node (lf 11342585993) (lf 104465551376534) (lf 17114587355) (lf 3211615)) (node (lf 5838659603) (lf 125908377182341) (lf 1071983720075411622) (lf 17046986878)) (node (lf 125906229469349) (lf 15906480325) (lf 1859763) (lf 15772467302)) (node (lf 11879686285) (lf 47834259308566) (lf 3318163) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9aa2cfc51b0b3d 0x9e23ccc0eb0306 0x5f4135479b849e 0x16542e9479d81d6) (w 0x1e861e183fc8f3f 0x1e8e2da856b07bd 0xce23d2c56b0ba5 0x125420247a78a12)) (q (w 0x1eae11380a08f53 0x17423d6c57f09f1 0x15e42ee47af8a8e 0x122c24083648f63) (w 0x1ed62bc83ec8f67 0xf823dbc5a10b75 0x71c13247b98786 0xc3420547bb84d2))) (q (q (w 0xbdc1f747bd8906 0x95409447bf81e2 0x1a4431547c184ae 0x1f0e25b84e88c57) (w 0x1f16394841f0e39 0x19922c8c50f0b21 0x16842df47c78d2e 0x1f2e165827c8f93)) (q (w 0x13ea3e6c2cb04f1 0x1f4618987cf834a 0x10223e9c31309f5 0x121c20347d58626) (w 0x1f662b585ce8faf 0x16f23edc2ef07d5 0x93c3e647dd8b42 0x1f8618a840a8fbf)))) (q (q (q (w 0x5e40bf877503dd 0x17a43e447e382ba 0x186634b86188fcb 0x163a3f3c2ef07e5) (w 0x17fc30b47e98a1e 0x185e10281ee8bff 0xd4431c86830cd5 0x68c13d47eb83ba)) (q (w 0x1fbe12982648fdb 0xc5400f47f181d2 0x774301863a8fe7 0x1fd615c82d08c77) (w 0x7a3fbc46d07d9 0x13f23a4c6f70e92 0x67413e47f9834a 0xb0e16181ee8ff7))) (q (q (w 0x1ff6134858107e1 0x10223f9c2df0fe5 0x57c0e647ff8b02 0x14942e1480182ba) (w 0x20161e183e29007 0x9ea403c4870815 0x15cc1f148098b02 0x18e631c81dc9017)) (q (w 0x51a406c45f0fc9 0x1e941fe480f8596 0x57c0b0827a9023 0x205612782649027) (w 0x136a2dbc5b70b05 0x16842ee481785ea 0x206e34985f69033 0x150a40ec00b0c6a))))) (q (q (q (q (w 0x207e26b84db040a 0xd44005881b0ccd 0x208634986669037 0x10da411c24f04cd) (w 0x135a412c12708b6 0xf41c348278a72 0x20ae0b584cc9053 0x32a300c6030c01)) (q (w 0x15bc264460384a6 0x9542c1482d87be 0x1fbe07287ee905f 0x7ba418c16b0371) (w 0x3ac40a483384aa 0x20de2ca85b4906b 0xb4241cc41f0b11 0x16a40f7483b846e))) (q (q (w 0x20fe07e811a907b 0x1aea420c5270b69 0x17dc005484381b6 0x4940a245f78bf2) (w 0x2116141872c8bf3 0x45a423c06f0235 0xdc42da484981fa 0x6ac41982789097)) (q (w 0x93c131484d82be 0x214614b8582909f 0x7720d0c1a103dd 0x14942da481d903a) (w 0x21560c2884e90a7 0x77242bc2ab0e01 0x15a426446358c6a 0x199e333835090b3)))) (q (q (q (w 0x169c2498127086d 0x2176032811c90b7 0x97a42fc2371061 0xec132480b9016) (w 0x218e070825e90c3 0x213a421c0e11085 0x49414e48658506 0x21a6141879a90cf)) (q (w 0x174a435c53b09b1 0x17c4005486d8ada 0x48c0a245f18be6 0x21be17283e28be7) (w 0x20f2438c2cb0bc9 0xac4368483d8a46 0x5540ac886290e7 0x21de15886c290eb))) (q (q (w 0x45a43cc12706c9 0x19441f487b819a 0x21f615486d0907f 0x136a43fc41f0b1d) (w 0x37408e488185fe 0x221609181309107 0x1b3a443c2ff07e5 0x95c2c148898552)) (q (w 0x48c065488b87a2 0xf4412b888d81ce 0x224615886ba911f 0x160a449c3cd080d) (w 0x19fa14cc29b0532 0x28214dc3510f8e 0x3f41ff40a18442 0x22562a785ce8f8f)))))) (q (q (q (q (q (w 0x162a44bc4210b11 0xe8c43c48998506 0xb7c3d98147028a 0x226e24384aa90f3) (w 0x158a44ec2ab0f2d 0xcc19f489f8a4a 0x97c2b884ca9143 0xffc2b784e89147)) (q (w 0x229e22287b8914b 0x25c05748a981b6 0x22b62a385ce9157 0x1632457c3bf0155) (w 0x218443248b1883a 0x11f42024861849e 0xf5420448b387a6 0x178245bc109116b))) (q (q (w 0xb9426e48b9891a 0x1084285858e9177 0x9440c68262917b 0x18413d48bf83c6) (w 0xe842ae48c180be 0x15442a987ea9187 0x231e25d84f8918b 0x232621085070b1d)) (q (w 0x202413c821f035d 0x151c27548cb8b02 0x233e2b484e8919b 0x118c468c3b90965) (w 0x23562ca85ce91a7 0x1ece38d87270f65 0x163a46bc4870961 0x6ac13b48d98a02)))) (q (q (q (w 0x23761e083fe91b7 0x133246fc40f1125 0x49409848e185ca 0x23962de878c91c7) (w 0x13ea473c5470ead 0x15fc13148e980b2 0x1806300800a91d7 0x51a476c4850815)) (q (w 0xb2416148ef812e 0x1e6c10f827a8587 0x16940f7821f849e 0x23c625b84ea8593) (w 0x101a479c3170679 0xae413e48f5890a 0x151c2b148f78326 0xae42a285e491f3))) (q (q (w 0x23f601b813691f7 0x170247fc4b709d9 0x16c05349018b26 0x17413b490380ae) (w 0x241e22f83ec920b 0x24263c182b10d8d 0xbb41a888210ca5 0x7bc16285e09043)) (q (w 0x80c0c6490b907a 0xe9c3d5490d806e 0x28602d80a08f57 0x16b2486c15d1219) (w 0x147c2ac45ad8a46 0xc7e16f831e8ab3 0x12f22adc51f0ab5 0xb841ec44bd85c6))))) (q (q (q (q (w 0xc0616e830087b3 0x6ba3dec4150f79 0x147c2ae41af82be 0x150628e85408abb) (w 0x14fa2a1c51d0a85 0x5740c6453f8a3a 0x6260ae8188831b 0x6420c7c15d031d)) (q (w 0x5740c5419182ba 0x230e28f88c28317 0x66229bc5150a6d 0x55c0cd419982ae) (w 0x9360ac824c8337 0xc22176c2d505d9 0xb5c185430985ae 0x5ce0aa81728617))) (q (q (w 0x12e2175c2d505d5 0x5540ba44b98a32 0x5de0aa817682eb 0x1fa2430c28310c1) (w 0x53443c490f850a 0x7ae0f588be90f3 0x2a45fc5171189 0x17d400545fd8bfa)) (q (w 0x2e2fd800a8beb 0x7722fdc63103b9 0x18dc0ee46318c66 0x18ce31f824c83bb) (w 0x93231bc6410499 0x190c126463d8c7a 0x936322824c8c7f 0xd42320c66306a1)))) (q (q (q (w 0x19a41a846438cca 0x198e33583508c8b 0x12e21a8c66d06a1 0x1a1c25c46658d12) (w 0x167e34c859e8973 0x19f232cc6950cb1 0x1a542fd46698d2a 0x190634a86408bf7)) (q (w 0x17d225cc6950971 0x1a5c31845f58d2e 0x18f634b863c8c63 0x187a321c6970c85) (w 0x1a4c314461f8d26 0x194e34986528c53 0x18ca32ec6930cb9 0x1a4431046338d26))) (q (q (w 0x2e348800a8c43 0x19120eec69103b9 0x1a0c30346458d22 0x1836341860c8c0f) (w 0x1952307c6830c1d 0x1a0c32f46558d06 0x19ae34186728cbf 0x198a2fec6830bf9)) (q (w 0x193c31246638d06 0x18be327862e8c4b 0x7a126c64f0499 0xd6c00f464f8e8a) (w 0xb86170801e86b7 0x7a16ec2dd003d 0x1d0c00f466d8dba 0xb4e169801e8ce7))))))) (q (q (q (q (q (q (w 0x7a16fc2df003d 0xd5400f42e385c6 0xd861b0801e86ab 0x7a33ec705003d) (w 0x1cc400f46838e72 0x1a263a6801e8d0f 0x7a348c751003d 0x1cf400f46938e6a)) (q (w 0x1a5e38d801e8d2b 0x7a34cc6a7003d 0x741b2401f8d7e 0x1a9e3708364803b) (w 0xd92009c01306c9 0x1bd435340198032 0x193e37a864e86cb 0x19b225ec1630979))) (q (q (w 0x1bcc339466d82a6 0xb4e36f82d28ce7 0x1992171c16305c5 0x56c25c466582b6) (w 0x19f636a867c8973 0x1a1a341c6eb0d05 0x1bec34446878dca 0x1a4637f86908d13)) (q (w 0x1a52349c6e90d25 0x1b6434b46958dde 0x1a6634f86988d2f 0x9f200fc6b7003d) (w 0x15c412f469f909a 0x1afe0b588a28d4f 0xb8236ec52509b9 0xfb41f983d105ee)))) (q (q (q (w 0xaac36746e188be 0x743a446f58552 0x1c163c480130032 0xfb438dc5790b7d) (w 0x15ec132473188be 0x1ce616182788e6b 0xb4239ec5470e45 0x5f413347438476)) (q (w 0x1d3615588908e8b 0x6fa3a8c1a509f1 0x2c23c4c23900de 0xec131484d8756) (w 0x7ae0f582511147 0x4da462c65105d5 0x15a42da490d921a 0xf1440d49118996))) (q (q (w 0x5942664913878e 0xf7c066856f04d6 0x8142a0491587ca 0x6540cb881c922f) (w 0x246e2d085e09233 0x247629285450ac5 0x59448fc1930371 0x9440f582649243)) (q (w 0x248e294835083d7 0x472492c0e50d0d 0x185408140d781ae 0x94443346158016) (w 0x145428b8562924f 0x55c0aa81b89253 0x12441e988249257 0x41c06548258b46))))) (q (q (q (q (w 0x394091825307aa 0x198c34685368197 0x24b606981168d1b 0x246a497c19b0371) (w 0x10e440149318932 0x24ce26285749007 0x9a249ac3810a81 0x1940df493782ca)) (q (w 0xadc0ee86469273 0x24ee27983388c8f 0xfb2308c00b0c21 0x11cc2e9493d8822) (w 0x25060878406927f 0x11b44a1c0ef07d9 0x251e1c085be928b 0x1f6a4a4c30d0f51))) (q (q (w 0x3c41f6494b88d2 0x253e2a384e8929b 0x20c0584951896e 0x4c00c869092a7) (w 0x1ec05849558f22 0xed405849578106 0x2566041807b0026 0x256e04a8085014d)) (q (w 0x257628a85170ac1 0x1b1a4afc3950ac1 0x151c2b049618626 0x2596088869092c7) (w 0x1322086c10d0fc1 0x1cdc3a589678a4e 0x16d24b4c2d505b6 0xac4366496b8a36)))) (q (q (q (w 0x83c10885d092db 0xb6416a83de841f 0x25c6127826892df 0x246a4b9c3130809) (w 0x146426549758596 0x25e6319863492ef 0x424344497b8526 0x14544b5497d8222)) (q (w 0x14cc173882c92d7 0xda442c85b492ff 0x184407145338a66 0x184602784ec81c7) (w 0x2166108820d11e1 0x260603680df0239 0x13a24c1c4b70995 0x195c1754985872a))) (q (q (w 0x18460268610930f 0x133a4c4c36905d5 0x16fa4c5c36f06e6 0x173a4c6c2690af6) (w 0x174a4c7c51b0a2e 0x13224c8c2bb0b36 0xc4c27b499386e6 0x265e25b8610932b)) (q (w 0x25da4ccc5250b75 0xfc16e49778a2a 0x267607486829337 0xf82015c02b0375) (w 0x1a0a4cfc0d3017a 0x2686009801d0032 0x268e0b6806d037d 0x26961e684110fa9)))))) (q (q (q (q (q (w 0x25c24d3c0f10d11 0xae42e9490d921a 0x266e0ae899a9353 0x101a4d5c10f04fd) (w 0xdb441649ad8b02 0x24c05149af86d2 0x145428c84c88127 0x26ce2cd85d09363)) (q (w 0xb7a4dac19304fd 0xdb43d149b7803a 0xabc40e47a386d2 0x8ac1188638903b) (w 0x26ee07789709373 0x7400980190d25 0x193415f49bd8ed2 0xf161e283de8c9b))) (q (q (w 0x25ca4dfc5a50b81 0x2aa4b9c411079a 0x102a09dc0b10276 0xc4c19e49c18606) (w 0x213c430818c9387 0x59c26749c58506 0x272600c899a938f 0x25563c8801d12a9)) (q (w 0x1f724e5c10f0f99 0x93c4e549cd8bce 0x27460c981bc939f 0x98a4e9c0cd1029) (w 0x13ea4eac16102ba 0x7a4ebc40d0afa 0x26da4ecc0ef01e2 0xb7a4dbc30d062a)))) (q (q (q (w 0xf343df49db81d2 0xeec179833e8f7f 0x276607489d893bb 0x12f24eec07b13b9) (w 0xd419a44bd8a42 0xc0419a49df867a 0x278607483ee8603 0x156a451c8a304c9)) (q (w 0x246c40c89e3844a 0x251e4a389cc93cb 0xcda4e6c2830b19 0x279e03d82f30776) (w 0x236a4f4c3d505c1 0x3bc13248db858e 0x27b61cd855c93d7 0x1cba4f7c2810e15))) (q (q (w 0x14418449f192de 0xba406f83e493e7 0x27de17a818c93eb 0x122c4fcc3b30961) (w 0x27f62a388d493f7 0x16324ffc5ed0b19 0xe7c18f458d8bd6 0x28062938562873f)) (q (w 0x23a2501c45f07e5 0x13d40d748e980ae 0x156a502c0610446 0x1752278c3a109e2) (w 0xbdc4fb4a078a8e 0x28261d5833893ef 0x282e2f8865105d9 0x2836082810b0cf9))))) (q (q (q (q (w 0xfca507c0e50cf9 0x284620f89f793ee 0x284e07880e90cf9 0x2416127890510d1) (w 0xcd250ac54d0b9d 0xfaa50bc4190626 0x10642c74a19879a 0xfaa50ec50b1437)) (q (w 0x27da50fc41b05ea 0x117c2e149f78836 0x105c08888069443 0x283a511c24f1182) (w 0x16542e84a0f81d6 0x108c21383e0944b 0x201408983fe884f 0x289e16a82d905ae))) (q (q (w 0xb64514c0e107c5 0x12ec2c14a2b85aa 0xfac01e83ec945b 0x28c61138146945f) (w 0x28ce07682f707e5 0x28d616d82d50991 0x12aa51bc14f0955 0xc3c27b4a39877e)) (q (w 0x4c1694a3b8aaa 0xbd41f74a3d803a 0xb6c16a882a947f 0x290e10281889483) (w 0x1702522c48d0bc5 0x277c1804a4788da 0x104e20984068603 0x246a3ebc4170fad)))) (q (q (q (w 0xdf41f74a498bce 0x8d41684a4b87da 0x293e2f58588949b 0x1622528c50b0b11) (w 0x11741f94a538a02 0x101402f840694ab 0x29661bf854094af 0x162218dc31b0815)) (q (w 0x16c42644a5b8832 0x297e0a684ac94bb 0x29861d584730951 0x1782531c48b0951) (w 0x252a532c5dd13c6 0x4a2533c3cd0822 0x43221ac5a5086a 0x7241344a69892e))) (q (q (w 0x69c27d41c984ca 0x295a535c3170976 0x121c3f04a6d8af2 0x121c20a810c8fc3) (w 0x29c61dc84aa94df 0x27c621c846113e1 0x36c539c06f0239 0x53c35e86a514eb)) (q (w 0xbd41f94a77829a 0x29ee1e883ec94f3 0x28f63a080191479 0x12aa53ec2070a85) (w 0x169c21b4a7f8916 0x15e42dd4a8188fe 0xde61ba837907d6 0x12aa2ddc0870265)))))))) (q (q (q (q (q (q (q (w 0x2a162328a83829a 0x512543c2370ac9 0xbd450c4a898572 0x2a2e1e984069433) (w 0x290e26d8a4309ad 0xb2c13f4a8d8afa 0xb6416b83fe951f 0x2a4e1d584ae9523)) (q (w 0x17242ba824504fd 0x2a5616d82d90572 0xfaa54bc2cb04ed 0x17a43db4a9988be) (w 0x69413d47b788be 0x2a7624285dc9537 0x253e16d82d7129d 0x62254fc6290335))) (q (q (w 0x106c3974aa18406 0x21c43a74aa39456 0x151423985930b8e 0x1b6c14789788b8f) (w 0xafa36dc0090e7e 0x66411882d1152a 0x18dc31e862b0c96 0x2400386db03a6)) (q (w 0x171c2ba82150326 0xb6416b84e909da 0xffc1fd80fd05b6 0x2a8c39982d905ae) (w 0x4dc04286a4800f 0x1af416889f1046a 0x201453b80cd01b6 0x1c0c0f7841b0e5e)))) (q (q (q (w 0xa0415c82c70582 0x1d0436f827b04fe 0x1c64127873305aa 0x7ba15fc0fd1546) (w 0x48c09282d30112 0x1af44f88131026e 0x201453b80cd01b6 0xb543a086df0e5e)) (q (w 0x6b4381841b0e66 0x1cec15f81a50356 0xb6416b83ff000e 0x5fc41140078e66) (w 0x105400342bf8502 0x171e1408814800f 0x1a1a31ec07b066d 0x1d6c00c8013003a))) (q (q (w 0xb1616289268c97 0x102c203831d13d1 0x87610e855c8d4b 0x1b6e0bf825104c5) (w 0xd42411c3c307fd 0x622438c3730846 0x8540cc4927807e 0x164210ac4e909da)) (q (w 0x12ec3e74591850a 0x26fe4df81ee92f3 0x27a61d983b90031 0x72a4f8c5790b81) (w 0x2a5603c817b047e 0x1f6a4bcc50512f1 0xe9c2ad47db88ba 0xe2c185455b844e))))) (q (q (q (q (w 0x24ae11b892a9547 0x1632552c42113fd 0x3c43a24aa78842 0x1fb608887ec8e8b) (w 0x45a3dfc4110f7d 0x12f44284aa981b6 0x54c0bc817f03de 0x87c06282630de2)) (q (w 0x93c13d81a50f36 0x228c336421f8502 0x93c13d81a3043e 0x87e06688490502) (w 0x21460ce82c704f9 0x231a10fc21f0b8d 0x24ac36948c78356 0x43c206421f843e))) (q (q (w 0x1f663ec83fc9557 0x55e0ad81571199 0x19b2466c58104cd 0x2ab60098019003a) (w 0x28fa557c18510d5 0x2652558c3cd0822 0x214c26c4ab38976 0x17942bc840c90a7)) (q (w 0x2ade20b858c956b 0x1bc424884971559 0x2ae623988ac955b 0x2aee10f82ab0dad) (w 0x2af60d3831709f5 0x21d610f88750dad 0x2afe1c282070a81 0x1b5c0aa815904bd)))) (q (q (q (w 0x17b441c4155843e 0x2b0e2bc83f09583 0x22aa562c48d0959 0xe6425948ab847a) (w 0xf0420d8906958f 0x1be443a86e31593 0x55c3764acb9576 0x150449586d312f2)) (q (w 0xc0c5238385040e 0x2b2c2ba83fb0b26 0x11b40a6813702b6 0x2aec37c88750dc6) (w 0x36435a8159019a 0x55e10f86d702aa 0x25c336810b028d 0x8ec163869d0106))) (q (q (w 0x291c168820703de 0x1bc40a985930b96 0x4c40928123026e 0x554066846d029a) (w 0x2b242ba415388e6 0x21d4371815b02a6 0x5640668abb0df2 0x1b5c0aa80d90d6a)) (q (w 0x51a0a9c157043e 0x106c2594155858e 0x21d440686e282af 0x54c37e8abb0df2) (w 0x56612a886682a7 0x299c0878aad11bd 0x2aec37c81530dce 0x54c43a86e282a7)))))) (q (q (q (q (q (w 0x56e25d87d082a7 0x87e23683cd1279 0x19b61e6840f120d 0x199234ec3bf12ad) (w 0xb6c25c466585b6 0x1ad61c28a7c8973 0x104a369c2831209 0x104450c4413879a)) (q (w 0xde61bb83788daf 0x56a371c51510e1 0x106c370415b8a0a 0x1b9e2d089468dc3) (w 0x90a346c5150d19 0x3ea120c24103be 0x1b9a007c0f7001e 0x11044bf40f78bce))) (q (q (w 0x90e1b589ae81f7 0x1e8a299c36b0a65 0xa0c51146e78882 0x1c4c03b87488ddb) (w 0x1be606088b48de3 0x272237ec4b71055 0xe142a047a3803a 0x1f4655f8136870b)) (q (w 0x6ea415c17104bd 0x282a433c19700d2 0x17a440c487182a6 0x162e142858a90eb) (w 0x168c22dc45b0b7d 0x241625e8582916b 0xffa495c37f0b85 0x268249ec3cb01fe)))) (q (q (q (w 0x3fc1fe49478eea 0x3fc182881a9343 0x206e0a987a107f6 0x26be321867f08f5) (w 0x276a4e4c74f0f1e 0xf4c20649db81e2 0xd4421d83de9417 0x54c30088711433)) (q (w 0x110442583de9447 0xf7c016881c9097 0x5da40ec15307c2 0x2b1c2564a7d83e6) (w 0x20662f38818955b 0x285255dc4670b81 0x103c54c4ac78ad6 0x2b2e07086be9593))) (q (q (w 0x18f2566c3131165 0x11d42e7463d85ee 0x53c0a14acf8b32 0x2b46330830a8287) (w 0x54c23a84770fd5 0xef41db801295a7 0x25d62f4897495ab 0x203e27b87ab101d)) (q (w 0x22fa56bc57d07e1 0x54c48c48bf82a6 0x17c60a985f09233 0x17d2005c1530015) (w 0x54c48945f582a6 0x18060a986009227 0x17f22fbc1530bed 0x54c31c45fd82a6))))) (q (q (q (q (w 0x18ee0a9863a8c73 0x17ea31ac1530c69 0x54c31845fb82a6 0x7760a981dc8c63) (w 0x1faa30ac1530c29 0x54c4bd47eb82a6 0x26e60a989b892f7 0x38a323c1530c8d)) (q (w 0x140c55940e382a6 0x2ace2fe863882a7 0x12ec0d2850509f1 0x15ec0ce827a95b3) (w 0x66256dc5c1137e 0x175256ec6350c52 0x105c4ff4adf88ee 0xf54084840695c3))) (q (q (w 0x24ae1be892a95c7 0x2b9607080d90d81 0x11220d0c15f0341 0x1582224c6410cee) (w 0x2b9e2a685cf071a 0x213a0eec1dd0c99 0x674419464d8502 0x20ce142827d04f2)) (q (w 0xcda574c2c30bc9 0x2bae17b83f30062 0x13fa3a2c2810e89 0x148c2de4aed834a) (w 0x3143274aef8a3a 0x148c45182650b06 0x1974185464f8a42 0x16543d74af18cce)))) (q (q (q (w 0x2bd6127858295e7 0x46257bc5471401 0x27042774af981c2 0x2bee28f8a449383) (w 0x2b3c1ef802d1041 0x1d0428983c30f72 0x10544de4afd8a8e 0x12c4257843915fa)) (q (w 0x14b41d58473071a 0x165447c85650b9e 0xd6457d87910a8e 0xd663ad836306be) (w 0x6f21afc52f0fd5 0x1804568436380de 0x147c290875095a3 0x2bf623084ae8ea3))) (q (q (w 0x2b222c7c4210b1d 0x20242034ac9879a 0x148428f8aec95ff 0x238647083f095db) (w 0x147c29184850bc9 0x2c0e24685e49603 0x132a582c24f04ed 0x2a72583c1f703f6)) (q (w 0x9f254ec51f0a46 0x92448c4b09821e 0x43c2054b0b848e 0x2c3e07e827e961b) (w 0x2c462cb843b0b69 0x291245cc2cb1171 0x2c22522c51f0572 0xaac4724b098572))))))) (q (q (q (q (q (q (w 0x191a472c51d0a46 0x152c3f54b138b66 0x2c5e07083e0962b 0x17b444c88e50e4d) (w 0x239615587269133 0x1e3447282830b1d 0xae457948999132 0x226428787109633)) (q (w 0x14ac29487ea9637 0x27fc57b878c963b 0x1e4458d82370efe 0x1dd444c85070b1a) (w 0x163644c850b0842 0x27fe15582830e4d 0x2bba58dc3c107c1 0x226644c858d0b0e))) (q (q (w 0x22643c689ff0b19 0x226621d83c48b1b 0x27fe0b38231037d 0x12dc4cb83f90429) (w 0x95c082888c95df 0x34c08c488d87a2 0xba42664b1f81fe 0xc1c47f4b2182da)) (q (w 0x11dc1a84b23832e 0x2c9e15d89b2964b 0x2ca629482430acd 0xfea44dc4151135) (w 0x2aea563c38b158e 0x1852595c51d0a46 0x4743dc8045133e 0x1d6c4c080db1552)))) (q (q (q (w 0x1704365843908be 0x1d0428e85231576 0x2cb615486ca9553 0x1d6a554caa90e21) (w 0x10e421d84b30836 0x16d41d585330fd6 0x144c293856715ce 0x45a597c5950e82)) (q (w 0x144c4bd80bb016e 0x15d41e0858292f7 0x199629085230cca 0xd6423983ab15f9) (w 0x19942a388ad0aca 0x5341278b2f12f6 0xaf439386cb0c76 0xa8c15582b10572))) (q (q (w 0x17bc2ca82af05a2 0x144c11b8aa90f1a 0xd662c687110b8a 0x28e22c6c06f0761) (w 0x2cac36546658836 0x2aa60fd868c92f7 0x2c0a57ec2370acd 0x2cae28f85230596)) (q (w 0x148c5814b2f8f22 0x2c0e3c882b90a3e 0x1c4411b82d106b2 0x165c21185b486b3) (w 0x3fc08086008e23 0x1dfc28487509663 0x1594599c5470ea3 0xc0c5764b3586b2))))) (q (q (q (q (w 0x22b4576c3fb0efe 0x2cde1ac85990792 0x2ce61b688f90ea1 0x1dfc2948ad90ee9) (w 0x7ec2a3854d0fd6 0x144c28f85670aca 0x25ea59dc3590e82 0x2ce43f54b3d855a)) (q (w 0x2cdc59d8ac7167a 0xaf41ac87410a26 0x17a45224b378576 0x2cde59b8791148b) (w 0x17543d2854715d9 0x1e3459b8b2f06b2 0x1c9c55d8b2c966f 0x148c5848281165b))) (q (q (w 0xdb429b4b398a3a 0x151c47c88f11677 0x2ce40c981a50efe 0x2cf431d868f166a) (w 0xaf43c683590a26 0xae458087910576 0x2cd659b876905a2 0x15a40808add09d5)) (q (w 0x1f662a388ad0fb2 0x6c428982bb0ea2 0x29143c8875186b2 0x1e943ec8aec948b) (w 0xd640d885131322 0x8cc1178a45165e 0xa043cd47a58f1a 0xd6459985d48fb3)))) (q (q (q (w 0x2a762f48a9c948b 0x2a743c882cf1489 0x2a760fa87ea948b 0x2cd43d28a450ed1) (w 0xabc3a847a58f1a 0x1d463d28b03057a 0x1d44522c79f165d 0xa0439347518f4a)) (q (w 0x1dfc0d28b090556 0x1e442ca8359115a 0x1d443b482b91602 0x29143d247518f4a) (w 0x1f8c26e47518ea2 0x36c4bd47a58eea 0x40401386008fc7 0x25ee08b811d01fe))) (q (q (w 0x11dc23a8a4586a2 0xdbc3a887410a26 0x1e442f48afa95db 0x2bb63c687e315da) (w 0x2cf4150822f15a5 0x191433c844d05a2 0x1d443a0851308ee 0x177257dc2b90f1a)) (q (w 0x147e28f85230bd2 0x1ee41b78afb15d9 0x1e4423a87e3100a 0x1d44239878d0a3e) (w 0x177620d84aa8a3f 0x147c3ad845f0b81 0x147e3c6851d0a46 0x193a3f1c22f0c71)))))) (q (q (q (q (q (w 0x2cb4140824f0fda 0x1e341ac851d0a46 0x1e9228fc51f0ed2 0x1c441e2852705ca) (w 0x14740f681e90846 0x147c3a883590a42 0x18940b984ce83d3 0xabc2da835107ba)) (q (w 0x1d04289859508ee 0x37c3a883590362 0x7a4597851f0a4e 0x33415f877501f6) (w 0x7b628f872706b2 0x199c59584770f21 0x3fc08080270bee 0x1ee408b811d0882))) (q (q (w 0x144c0f481ed100a 0x147c3b487510e82 0x171c1ac41e98e4e 0x144e1b5856683db) (w 0x7b407782b10d95 0x7a4393875b0a3e 0x16d41b5856083d3 0xaac28f41ed8a5a)) (q (w 0x2c643bf41e983d2 0x2cac54d87d90f22 0xd64140824f021e 0x15820f4c1e90a3e) (w 0x7a447243598a4e 0x43c46f41e98a3e 0xaf415d86388a3b 0x148646787ae8a3f)))) (q (q (q (w 0xd42291c3c31095 0x3b4443464f8726 0x1c9e0c984ee8d97 0x22b43a0c56909d5) (w 0x86427547518a8e 0x7ec2b3475b8426 0x1dd61c98a228ed3 0x2a8c18583930ac9)) (q (w 0x3fc08085f50cb6 0x1dfe1e187a107f6 0x149c2f78a930acd 0x190433b844d0b5e) (w 0x1dfc239842708ee 0x283c3398691046e 0x10e409580eb01ca 0xba41f0836f05aa))) (q (q (w 0x1e361e180cd07c6 0xba416a84e10efd 0x1e4611b83c307c6 0x1e9603481010231) (w 0x2a2416847d98c02 0x6f23f6c4730186 0xc2c402c04900a2 0x212c59888229097)) (q (w 0x221e32183510cb6 0xf8c1b782d508ee 0x109c49483c307c2 0xae421a814491cb) (w 0x229c3cb82d10b82 0x11cc3f688e50da2 0x10e427082370f22 0x3341f182e907c2))))) (q (q (q (q (w 0x11dc50a44358786 0x2cc42e083510b26 0x229c21e81170e2a 0x10d438787170d72) (w 0xf841b782d50872 0xf0c06683e305d2 0x1dfc2138886886b 0x24a42b18567071e)) (q (w 0xf8c1b782d5046e 0x15823c8c3c307c2 0xd4423b854d158e 0x1ae421e81171662) (w 0x14943c8870f0e2e 0x1614270878d086a 0xba41f0836f05aa 0x10d61e180cd07c6))) (q (q (w 0x131c15c89b50371 0xba411b879105a2 0x1dfa3c6c3c307c6 0xd4435084770476) (w 0x45c21e8b31029e 0x1e3438787170d72 0x93c2708435029a 0xba41f0836f05aa)) (q (w 0x10d61e180cd07c6 0x196c598884b07fd 0xe543c6c64306a2 0x1a2421385270ac6) (w 0x19cc11b87e50efe 0x10e407580e5141e 0xba41f0836f05aa 0x1e461e180cd07c6)))) (q (q (q (w 0x1fb61ca838d0ac9 0x1e363bf84270f1a 0xdbc16a82371252 0x221e1e183e107c6) (w 0x1ae43f288a70e29 0xba421a8791110e 0xf8421c83e309c2 0x221a21ac3c3019a)) (q (w 0x10d438587919302 0x1e3221ac0cd09c2 0xf841f1836f05aa 0x221a3c6c9290786) (w 0x221e1e183e305d2 0xae43a180950d41 0x9fc03182b91076 0x93c21a8317035a))) (q (q (w 0x2396156851e886b 0xf0c1fd82d70efd 0xffc330884a936b 0x285603481130c02) (w 0x24de1278937037d 0x1fb449b8a271429 0xf0c4d180d3136a 0x2b4a544c23709c2)) (q (w 0x15942b182430a56 0x24a415d82bd0b9a 0x48c1eb86028487 0x26433e8087003a) (w 0xefc4ab80af0162 0x53430086a10086 0x11d412183510e86 0x2ca438787030e2e))))))))) (q (q (q (q (q (q (q (q (w 0x90e0f489b50fda 0x1c542938711135d 0x1fb412185c510ea 0x1c0c59489b508e6) (w 0xb0414e42438e1e 0x7bc00e81230b56 0x25404b80990cfa 0xf5e0f486d5049e)) (q (w 0x255c0578085010e 0x1a841df81510162 0x90c549c23b0b57 0x138454480df01a6) (w 0x26d43f68a1495db 0x8dc06f80d3126e 0xf0c57687370e16 0x12344ba493789c2))) (q (q (w 0x1fb457883fe942b 0x26d400280ff084e 0xf841b782d50486 0x1c3c1e183e305d2) (w 0x6fa121c8871526 0x8dc3c6806d005e 0x24dc1f182430e16 0x221a121c4e10786)) (q (w 0x26d249bc4e11512 0x1814038823b0fda 0x110c30085f506a2 0x3fc0808027087a) (w 0x45c08e83e107c6 0x1c0c38786b901b6 0x36c3c844438786 0x90c22189370d8a)))) (q (q (q (w 0x16aa121c43509c2 0xae441d84430e86 0x13cc270824f04fe 0x246a21ac5030486) (w 0x7dc31c45ab8bd2 0x6fc2fe8213051a 0x44c08082d1037a 0x6e40fb81768f23)) (q (w 0x26d643883de926f 0x15942b1836d0dc6 0x1804311893709ce 0xffc3f683070bfa) (w 0x37c1e187910f42 0x2a2611b892901a6 0x2cc4300830707fd 0x1b9c29685669527))) (q (q (w 0xbb421183c48dcf 0x208a1e2c65706a2 0x65c18381bd008a 0x16c11081ae95db) (w 0x53454782cb028e 0x2c06147863e95f7 0xb9c1ef86e30991 0xffc1c884290cce)) (q (w 0x37c1e187910f42 0x2c042ba851b01a6 0xf0c54985fd0bee 0x12dc57680d301be) (w 0xb441468b128dc7 0x28d447f89ff032a 0xb5c39f896f144e 0x260a371c0db0dc6))))) (q (q (q (q (w 0xadc0b985750b62 0x2c1c31186491602 0x265c16885fd051a 0xa5421542b7896e) (w 0xb9c4c983de852b 0x76c31b85748b63 0xa8c31c46378a36 0x192606980df0bfa)) (q (w 0x264e32b82ed1431 0x2c0422684250ae9 0x286654985fd0cf6 0x145c4bb81b511e1) (w 0x113433b864115db 0x1e841ff84270722 0x96450c80ff163e 0xba41f0836f05aa))) (q (q (w 0x2c8c25b83c307c6 0x206c18289849433 0x2c042ba851b06a2 0xf0c54989858bfa) (w 0x1fac29a89829607 0x22fa29ac195036a 0x22fe47881b902ce 0x22fc0da89770a69)) (q (w 0x12dc2ca85750496 0x19fc57686428497 0xffc1c8824b08f6 0x2c0c07f8b1f0f42) (w 0x2c8c25b83c30876 0x3fc59889848497 0x92c50c843d022e 0xb5412c84b71646)))) (q (q (q (w 0xf8c17483e106de 0x123457d45358786 0x28661c988d4930b 0x191632286790899) (w 0xf8c17485350f19 0x25418f45358786 0x19e619c80af0746 0x113229ac2370a69)) (q (w 0xfec59884270cf6 0xf8c1b782d507fe 0x1132583c3c307c2 0x2a3c4614b098692) (w 0xce4057822709ea 0x90e12784350486 0x22fa21ac14f0965 0x11ec0ed8977036a))) (q (q (w 0x196433486410616 0x92c3c644f58722 0xb5427a8677089a 0xf8c17483e106de) (w 0x8dc03484270786 0x3fc0808b028497 0xdbc16a843d022e 0x13d61e183e107c6)) (q (w 0xc1456785270c89 0x19664a8854711f2 0xc0c0328a090acd 0x1c541ff81190a4e) (w 0x123457d897501fa 0x1ae428886590e2e 0x161427084b709ea 0xb5417284bf04b2)))))) (q (q (q (q (q (w 0x1c3c17483e106de 0x14d412783c307c6 0x464024830a8cb3 0x199c598865d07fe) (w 0x1dfc21387ed06a2 0xf841b782d50cb2 0x1c3c1e183e305d2 0x217433c46598a6a)) (q (w 0xfd42c284e10a22 0xefc11482e5097e 0x1a840a783c307c6 0x217412146698476) (w 0x1c342218957141a 0x1a841df814f0cd2 0x12fc32c82290476 0x14d41e183e305ca))) (q (q (w 0x96411b86e28487 0x20141ff44438486 0x212a29acb310c02 0xf0c3d083ff0722) (w 0x66c0ec87908cb3 0x4040de85f50c4e 0x14d433086590226 0x196606980df0786)) (q (w 0x18d231bc5190c6d 0x18dc32446698546 0x37c1e181010016 0x19e6115823101a6) (w 0x1962371c2370f21 0x90c2218659846e 0x2c31b87908887 0x37c1e181010cf2)))) (q (q (q (w 0xa34323467981a6 0x27fc0de82d10426 0xb6c513823712ce 0x964221873f05aa) (w 0x15d2221c24301b6 0x1c5c4c885990c7e 0x2c0c313898515de 0x3f408085f50bfa)) (q (w 0x12dc2d884e10e06 0x19a438a477f8786 0x18fc4ba81d303ae 0x10a423a85750e2e) (w 0xc1c1a885f70bfa 0x1e841ff8473060a 0x12dc54985b10efe 0x74e38787030786))) (q (q (w 0x4da0ebc4671219 0x19f4041801308ca 0x51404c8123024e 0x28c24686a1028e) (w 0x147c0d682170e2e 0xabc13f86390102 0x1c3c16882b9051a 0x85e0f486b9029a)) (q (w 0x7d4387822f0cd1 0x75c38a80fb042e 0x17dc2fe860b029a 0x12fc07e81130202) (w 0x74c3868703019a 0x34c06d86b9049e 0x110c12c824301be 0x19a6024811a8c17))))) (q (q (q (q (w 0x1e841ff839115a2 0x9641e181d30c16 0x1ae438180d301be 0x110c127824301b6) (w 0x15b414a863e83a7 0xa4e149863e8487 0x6ec0df820d0335 0x19dc1c88640852b)) (q (w 0xdbc213844d160e 0x110e1e183e107c6 0x196c1ff80050615 0xd443218b310fb2) (w 0xffc02881ba800b 0x21c2305c10100d2 0xb5c080867781fe 0x173a3bfc36f07f6))) (q (q (w 0x1e462e0878d8b26 0x20160178237037d 0x93c54748bf804e 0x22fc3bf490d8f2e) (w 0x1e841e183e107c6 0x6f40e8819a92eb 0x2a2414a8a7d02ee 0x17d42fe86270c46)) (q (w 0x25d406f8113052b 0x40407f81d304b2 0xf0c1fd82d70f42 0x3fc16a887092eb) (w 0x1e941b788bf13ff 0xf0c1f081d307c6 0x34c14a4a09822e 0x44c12c810101be)))) (q (q (q (w 0x4c214ac1d31412 0xee41d98a3d024e 0x11cc53b80070956 0xa544b786bd0872) (w 0x282406d80cd12ea 0x180453e860a852b 0x182a312c6250a6a 0x18dc310800b02ee)) (q (w 0xa3c2ba4a2783aa 0x147c2cd89b309c6 0x15d2147c2311372 0x24dc58085cb09ca) (w 0x2b44311828f05a2 0xa3e08d80690bfa 0x139623d83450789 0x289c1ff8391051d))) (q (q (w 0xf0c06f80d31522 0xffc1c88a2709ca 0x34c54886250d0a 0xa544ba83c301be) (w 0xa3e12c81d31412 0x55214ac36f10e1 0x49404381ef07ae 0x9a40988137030a)) (q (w 0xf5e013887082ab 0x3fc08084e5823a 0x1c0c0e987a10b37 0xf0c1f083e306de) (w 0x74c4384937851e 0xf841f1836f0e06 0xa3c08080ff0786 0x93c36a815492eb))))))) (q (q (q (q (q (q (w 0x9c08e415583d2 0xf0c1f189751413 0xe44013882092eb 0x25d4513c3ff0232) (w 0x1c0c0e98937084e 0xf841f1836f0e1e 0x289a49bc28f0786 0xf8c1b787a1084e)) (q (w 0x1c5a4bac3c307c2 0x13844c28a3d92c6 0xd041b4837115a2 0x195c127870305da) (w 0x2b4253bc3c307f6 0x11341a48425115a 0x1dd446a4a7d8e06 0x1c3c38183c314fa))) (q (q (w 0x8a434e867c8eeb 0x85c091880f0d3b 0x51438a84bb0a06 0x123450a8985035a) (w 0x1dd438b82cb151e 0x182412785fd0e16 0x1ae40a687030be2 0x1dd61e183fb0606)) (q (w 0x2b4438a8a151479 0xd04220836b06e6 0xf0c1fd87030eea 0x3341e18a7707be) (w 0x2423bac6b90cf6 0x4dc0c3818502aa 0x1c54233815584d2 0xd9c1b8847b106e)))) (q (q (q (w 0x5341278341068a 0xf74438880f88e6 0x1c0c34280cd0e16 0x1a740504a3d8d72) (w 0x51c0d682170246 0xb2c5478985028a 0x11341c484770e2e 0x19ec3878703078a)) (q (w 0x108c23986b9029a 0x85c1b38154842f 0x11cc51e83df0872 0x1c2c1e1814d0eea) (w 0x17f407e86b9019a 0x1c0c2f88609049e 0x1c0c08081131662 0x36c06980df03a6))) (q (q (w 0x185a089c28f126e 0x135c26d828b0356 0x12ec281824d09f6 0x10a425c870d0aea) (w 0xf144108651060e 0x1c0c1e182ed10e2 0xc0c38586d50e1e 0x9640f482e50722)) (q (w 0x28340c3897082ab 0x19a42fa4217901e 0xffc38182170cfe 0xffc3d0870b02aa) (w 0x3340e983dd0786 0x36c35c80d301be 0x5561478113126e 0x1c0c1a886690c01))))) (q (q (q (q (w 0x108c1ff83910e1e 0x641db83a8842f 0x19f40f785450136 0x48c09280910ac2) (w 0x5340988137024e 0xdcc4b88187030a 0x10e410b836706d6 0x1c2c36a815507be)) (q (w 0x34c06f80cd03a6 0x11cc49b80db0d72 0x44c1ff83030f42 0x44e0f4828f0786) (w 0x18fc56784e71061 0x5561a789911372 0x217a0e9c7cd0e59 0x74c12382a71232))) (q (q (w 0x12dc2ba824502aa 0xd241a7842515a2 0x55616b85fd089a 0x221a10bc5b31595) (w 0x10ec10b87251036 0xdbc08080fd02aa 0x1f6433d83e107c6 0x3fc1e183fb05ae)) (q (w 0x1e843bf812b0f42 0x9361e183e107c6 0xb5c5688aed06a1 0x26e447282d08517) (w 0x2854396428f9322 0xa3c154834f8e56 0x10f408e828b0696 0xf841b780fd02aa)))) (q (q (q (w 0x1f6433d81010bfa 0x1e8407f83fb05ae 0x1aea0aac3c307c6 0xf840aa88a7042e) (w 0x1e843bf824d0786 0x22fc1e183e107c6 0x1b8a0aac3c307c6 0x55407080df0e4a)) (q (w 0xb5c3d080ff0512 0x161408983c307f6 0x1425b84f482ab 0x1c941a7844308ee) (w 0xf841b782d5084e 0x110a002c3c307c6 0xb5456585150552 0x1600283c307c6))) (q (q (w 0x1e9439289ff144d 0x1e9433b424d85aa 0xf841f1836f05aa 0x9242ba428b8786) (w 0x25d41eb851b0a32 0x936126828b0232 0xb5421387a5000a 0xf0c1f083e306de)) (q (w 0xefc03d893a800b 0x2845028697035e 0x17940a3822300b6 0xb2c3e5857b04ae) (w 0xe2423b872d03a6 0x11cc07e8b3106a2 0x92c08c428b8e4a 0x1aec0a6828b07fe)))))) (q (q (q (q (q (w 0xb541728427042e 0xf0c1f083e306de 0x5541448005114e 0x932002c5850226) (w 0xdbc16a84270f4a 0x85e1e183e107c6 0x1c945988b25069d 0x44c00282168497)) (q (w 0x34c371400582aa 0x85e07087250e32 0x14d2126c475069d 0x1c64145c351046e) (w 0x1962126c24d0e4a 0xe4412685b1096e 0x34c1e1821707fe 0x19e210bc0e10e32))) (q (q (w 0x17f431f424d81c2 0x131c2ba860b051f 0x1c441ef82a30982 0xa2c1e184230852) (w 0x3ec12683ff0722 0x1c6406983c3042e 0x1b8a07dc0e10e4a 0xc2a10bc7250e32)) (q (w 0x198408d80691512 0xe4438c80fb0c4a 0x384069821707fe 0x148c1a840fb8786) (w 0x85e23a84770b2a 0x1408980fb02a9 0x37c40283e2800b 0x16002806d0786)))) (q (q (q (w 0x193a07dc0690235 0x147c2e985d5084a 0x936155871482ab 0x17f40aa428b942a) (w 0xba41538b3102ab 0xf1608080ff06de 0x1c0c145871709ca 0xf841f1836f0e1e)) (q (w 0xf0c1fd870101c2 0x44c3d0810101fe 0x2cc408b43d7800a 0x11dc14587168853) (w 0x1c0c174842906a2 0xf841f1836f0e1e 0x3841eb84270786 0x10f600281130e02))) (q (q (w 0xd4459880271105 0x25d4145871708ee 0xdbc3878703087a 0x109c1e183e107c6) (w 0x1438080e107ae 0x6cc47841138226 0xa2e1c983588367 0xf5e0a3855b0bc9)) (q (w 0x138c2ba44278596 0xd242128acf0616 0x12e611b8928887b 0x1faa0aac60102a9) (w 0x18d2263c305032a 0x23dc50344e7953e 0x7a416444f58ea2 0x14d60d684fa8593))))) (q (q (q (q (w 0x156e2c989a904f1 0xd42015c0230055 0x17542e983930b32 0x182604a80628b63) (w 0x173c14983930cc5 0x182e4c7856d10da 0x199a30bca150ef5 0x2c22312c4410876)) (q (w 0x16742ba464f8682 0xd4442c82430c6a 0x17f42fb860115a2 0xf8a005c00b0c6e) (w 0x26d2121c3e1052a 0x167a14ac3410c9e 0xa52148c4250522 0x144a14ac6010cf6))) (q (q (w 0x2a82212c64506e6 0x167626e8513806e 0x10963f684230849 0x7ba2cfc53b0311) (w 0x7a434f41ef83d2 0x19660f4881e8ca3 0xb0a333c1e910f1 0x7a448542c383d2)) (q (w 0x19e60f487388cef 0x62009c1e90025 0x7a400e401983d2 0x19fe0f48958803b) (w 0x27a234ec1e9136d 0x7a44df469f83d2 0x1ce60f48ad48dc7 0x20ca3bac1e90f45)))) (q (q (q (w 0x7a456d477f83d2 0x1f660f48ae88f47 0x24ba0d0c1e90341 0x4c34b41e983ee) (w 0x203e085827c900b 0xd62002c1b10009 0x1a221acc38d072a 0x1a7c009881f803a)) (q (w 0x2552419c3b90766 0x1a5243cc3b90766 0x221e009801d0032 0x34c1738a9306a1) (w 0x27d41f083df12de 0x142419a48a78786 0x239658b872c917f 0x1c444d7838d12bd))) (q (q (w 0x64402490b8a4e 0x5741334805803a 0xd1423d492982c2 0x7433e447b8682) (w 0x34c549492f8026 0x44a49bc3c30e46 0x6440f493b8502 0xa9c31c481f8026)) (q (w 0x3843954959853e 0x25d615886b892bf 0x9924c2c1050d05 0x93c3dc80cd1276) (w 0xb9c1ac89ae9353 0xd661e183df12de 0xe441ff810110e1 0xb44b780d3135e)))))))) (q (q (q (q (q (q (q (w 0xd643dc83c307be 0x11ee342847a90e3 0x1a161818979126e 0x1a141ff8b3108f5) (w 0xd6443882ab0e42 0xf0c1ef802d12de 0xd6608989a90f72 0xd641a2896f1215)) (q (w 0x25e449b899288f7 0x1a1639083c30606 0x1a141ff8b311325 0xd241a280e108f6) (w 0xb44b7811306b2 0x26a43dc83c307be 0x4143ce86888693 0xd6612787cd0216))) (q (q (w 0xf0c1f080db0d9e 0xd243cb80050e2a 0x2c5c395447b9276 0xd261e1834908f6) (w 0x16f223dc4b70999 0x119c3e446858a76 0x1ee442188718bd2 0x26a447289a90692)) (q (w 0x68c13b43498786 0x5fc2a082c306aa 0x19342e089d502f2 0x168412787ef106a) (w 0x133e29384ce906b 0xb4c4d783911045 0x42c07e81050f3a 0x44c22084230f9a)))) (q (q (q (w 0xb4e127893b0692 0x1f341c880fd1045 0x108c16986bd135e 0x1114220893b049e) (w 0x20d41ac42d38692 0x1e763f286ce86b3 0x36c08b80fd0f99 0x24ec12783590f3a)) (q (w 0xd2421c82d30226 0xd660a6884285a7 0x46a3cec423135d 0x1e741a4483580ce) (w 0x1e439c89528f3b 0x48c09380950d2e 0xb2c3518145028e 0xffc114823b01fa))) (q (q (w 0x5343ce83910fda 0x1c0438c84730786 0x111435d8441000a 0xb4c1a782d30692) (w 0x110a169c2ab00f3 0x1ce61f184439412 0x4c4042812503dd 0x28ac39c479d826e)) (q (w 0x1e41e182d301c2 0xb4c154807885a7 0xb4e50a871480f3 0x7ba39cc17f0c99) (w 0x2154160c2c70582 0x1f0c0c9877b04fa 0x3f454d878509de 0x1bfc1c8839507fe))))) (q (q (q (q (w 0x24ec4e48395849e 0x1c5c21183c30e5a 0x1e41a48441000a 0xdbc1f148e58556) (w 0x20541ca80cd0c8a 0xd2421183c30256 0x23943a780050e2e 0x1dea1a4c93b00f2)) (q (w 0x1e143138aef0e72 0x3fc0138a9b0bea 0x45c08e80fd0202 0xd2436880db07c6) (w 0x1c5c1e1824f1276 0xd2603c874f000a 0x1e43a788e50885 0xaa41e180e107c6))) (q (q (w 0x1e603c83490e5a 0x180426282910ae9 0xa461f1825f1056 0x26e0cf809b00c5) (w 0x1f7a0cfc1650995 0xd2603c87a101fa 0x1594297822f0c91 0xd441c583930ac2)) (q (w 0x13c16b80df1662 0xe563d083c307f6 0x19841a88aa30515 0x13c1748b311036) (w 0xf0c1fd82d70f42 0x288c2b485228517 0x8418288f109d6 0x179434b87230a8a)))) (q (q (q (w 0xb2c0c981a3034a 0x15ec12b848d0f96 0x3fc1a781d307f6 0x1c643d080fd0202) (w 0x44c03c83c30692 0xd262cb842a83a7 0x18d411786e70729 0x186c08f8349055e)) (q (w 0xb5c02780df0bee 0xf8406d82a307f6 0xd261e187a101fe 0xe541f1828b09c9) (w 0xd3c1a484410876 0xb5c027893b01fe 0xf0c0e987a107f6 0xbc12141d380f2))) (q (q (w 0xf8c1f0825f0522 0xa2e07081d2805f 0x2a3c0e281c30671 0xbc12288330f9a) (w 0x49c1f182e51456 0x53424682cb028a 0x28541e183030d9e 0xaac02780fd0226)) (q (w 0x1e8407f83c307f6 0xaa403c81d30516 0x6449741c383a6 0x12dc157800a83a7) (w 0x189448a82b705ce 0x37c15f85f70ef6 0x2a6c3c2874f019a 0x1c5c07e872d049e)))))) (q (q (q (q (q (w 0x10ec504881a8017 0x2c1f183e106de 0xc1407f81011152 0x24ec1278a9b0f0a) (w 0x1438b80fd0e5a 0x1d3c3d083c307f6 0x1e8a005c1c300f2 0x5940bc89830a4a)) (q (w 0x1bfc39c82630ef6 0x10e41278a9b0f0a 0x2c3cb89d307c2 0x1c5c1e1872d1276) (w 0x1e8407e81c3000a 0x152c2b2400b80f2 0x21643ad82d08517 0x17f415386390523))) (q (q (w 0xbc12385710486 0x40407f82ab01c2 0x70c005874f0f42 0xf8c50480790786) (w 0x91e00583c301c2 0xba456883890ab9 0x9fc3bd84fd058e 0x1e144bc81a50a12)) (q (w 0xf8c0178245048e 0xc0c00580e10556 0x3f408080ff07f6 0x1c5c03c83c30f42) (w 0x2e0e1874f000a 0x7ba017c24f1535 0x15fc3e7407991c6 0x91e59882168387)))) (q (q (q (w 0x7ba15bc1a3101d 0xba42144349853a 0x171c089439587ba 0x34c06f86008227) (w 0xe561ca8a268847 0x13042ba80b70c7d 0xf7441082a3106e 0x2de3318595005a)) (q (w 0x1ee41b7839506a1 0xb5c23b847507c6 0xe561e1800b07fe 0x11d43dc836f1489) (w 0x3341f182d508ee 0x44e089800b0786 0x2da214c54f0ba1 0x2de2ca85230786))) (q (q (w 0x110e32681790581 0xaf42e4819911e1 0xd4406f8b308983 0xb5c2ca85230876) (w 0xf0c1f183df07f6 0x23541c9800b0f42 0x14be00583c307f6 0x18961b9836b12c5)) (q (w 0x10f4327844d15a2 0x108c14786610cf6 0xb5c1e180df01b6 0xf7c1fd804f1322) (w 0x1e841e183e3016a 0x18fe089852f0016 0x192605a83dd1039 0x138c2ba80bb0c15))))) (q (q (q (q (w 0x19243dc843b15e2 0x235429182bd0726 0xb5c4c885950f3e 0x1e841e183fb009e) (w 0x130421543938016 0x138e49d89d28983 0x19ec21e82ad0899 0x180414781550cc2)) (q (w 0xfec02782d71322 0xdbc0aaca090786 0x1e841c984e30f72 0x3fc31f800b0226) (w 0x2892089c1130f42 0x12d42a285750526 0x142418187cf09fa 0x198c49b83ff034a))) (q (q (w 0x16542918217048e 0x11dc23a87190786 0x642123c0df01a6 0x72c4ab80b10406) (w 0x142403f83bf15b2 0x151439e86a3034a 0x10942b082290476 0x91c322837306d6)) (q (w 0xf7c42180db029a 0x1c0438c83c307c6 0x2c23b8475000a 0x230c56c42478226) (w 0x2dc4bd429392f2 0x11dc1238719042e 0x2de089800b08ea 0xb9c453866915e1)))) (q (q (q (w 0x1cf42b042178e32 0x20844bc836906e2 0xc0c1fc82170e42 0x1c0423a84770e32) (w 0x85e0058113000a 0x15842a28ad90e79 0xb9c1b483710e42 0xf7410b83ff0496)) (q (w 0x1c0438c83c3005a 0x91c0058475000a 0x92a10bc113016e 0x1ee41ca836f1412) (w 0x11d412380b7042e 0x2de08987190016 0x2b4421e86251035 0xa3c330867b0c9e))) (q (q (w 0x2d406f80db0846 0x1c641f183df0a5e 0xfec02789910226 0x2c05b87a10786) (w 0xf7407f8154816b 0x13041a8415586de 0x85e2fa862715a2 0x69428481c304fd)) (q (w 0xae410b83050e46 0xc0c07e82e70b62 0x17dc30d811f0846 0xf8406d804f005a) (w 0xfec1c9871902aa 0xf0c00280b50e02 0x26443d0811301fe 0x258a08fc00b016e))))))) (q (q (q (q (q (q (w 0xbb4568836906e2 0x108c32b811f052a 0x5541f0802d01b6 0x13c05a839301fe) (w 0xf0c05b87a107f6 0x2d608987190016 0x2de05a83c31451 0x44e16085f903dd)) (q (w 0x158a08fc2ab0169 0xaa405a41558a9e 0x11dc23a836f0c8a 0x47c05b82d50016) (w 0x230c1638a30823f 0x2c5a0e1c7cf09f2 0x47e05a83c3023e 0xb541e280ff09c9))) (q (q (w 0xfec027836f07ba 0x2dc05a87a10786 0x2c5a005c00b023e 0x2e05a800b0786) (w 0x97c05ac1f702e9 0x414017877c816f 0x840cc867309d6 0x76c31b828f0c56)) (q (w 0x1cfc28c851703b2 0x24b208fc7250e1e 0x25e43be417581fe 0x25dc18183070ee6) (w 0x4080817307fe 0x75431b811f0c42 0xae415b81750e1e 0x146c1e185750ba2)))) (q (q (q (w 0x1438785190a2e 0x47e00587251276 0x64c0d284eb0ef9 0x2a5c0b9c5190a2e) (w 0x47c3c780050e1e 0x2c392893b049e 0xae45878116823f 0x145c50a878f0ba2)) (q (w 0x1e2c0708173048a 0x14641e185750556 0x146c08f80050e1e 0x4143a440058016) (w 0x143c2c7400b8216 0x5d646184f8823f 0x1b320eac11f0e51 0x1ad402041db81b6))) (q (q (w 0x4042fe421789be 0xee41798336848f 0xa3e1b786448497 0x68c005844304f9) (w 0x205407280eb0e92 0x2a14ac0050dee 0xdce002824f1146 0xb0416487fb0691)) (q (w 0x193407a81790186 0x93c1ed83731146 0x1b3415887930dee 0x47c14a8815000a) (w 0xa5400281d4852b 0x143c2f6858a83ab 0xd2639c8776852b 0x75414282810e51))))) (q (q (q (q (w 0x20f416241d5800a 0x122c38242c583de 0xb9e173864486e7 0x233a1c9c07312b5) (w 0x14ec0f743958a8e 0x23ac43581ee878b 0x7340e7821b0db6 0x13641bf8542839f)) (q (w 0x20040e7421b89b6 0x83c0aa41cf82fe 0x2fe09080be87bb 0x7ba090c1f30ac5) (w 0x994135825102f2 0xe4e11f839284a3 0x721afc52d06bd 0x158a211c45508ca))) (q (q (w 0x12c221ec567071e 0x119c52f44c1829a 0x11fc244870489c7 0x114c231880488ff) (w 0x1e4c15581d489cb 0x8bc0aa452f800a 0xcfc1cb831e8b17 0x47c297458f8676)) (q (w 0x47a297c52f050a 0xbe426f45b1850a 0x2b722fcc50d0302 0x230416f460b857a) (w 0x188607088488c37 0x1896082810b0d11 0x18ae220843b0fd5 0x9fa262c4c507c5)))) (q (q (q (w 0x6941498637858e 0x18fe46187ce8527 0xf82322c50d14d5 0xb9e15483e305ce) (w 0x181430c80bf0be9 0xf0c17340bf80e2 0x754070852f0b5e 0x181623a84770e8e)) (q (w 0xa3e1f1828f07c1 0x45a30cc5fd0a3d 0x193e0ea864981c2 0x2cc433d82a90899) (w 0xf0c1f183e105d2 0xb3c2b2444d81c2 0xb9c1a0844c8cd3 0x14bc2d780e10c9e))) (q (q (w 0x174a173c3c303aa 0xba42fe82a70a3e 0x3fc07083c307c6 0x193c17385990202) (w 0x143419a42e783aa 0xdbc3a3859a889b 0xf0c07083e307c2 0x118c382459b8c92)) (q (w 0x14ec3ee45d388a6 0xb9c00286048c9f 0x1d1c2978a150f2a 0xaa436642e7800a) (w 0x18162d185be8a5f 0x75400282e70b35 0x166e0c984ea85cf 0x1b6e08083071149)))))) (q (q (q (q (q (w 0x13ea373c23315b9 0x3f427a47a3861e 0xe9448d47dd87fa 0x16fa2efc5a10bbe) (w 0x2604121478d8f1a 0x6bc060827a8fbf 0x206e28388969003 0x225a40ec42d1009)) (q (w 0x193c33b486b8a16 0x4d2166c91b059a 0x136a09ac1370272 0x136a2cfc4d70b3e) (w 0x13e2327c2f9030e 0x200c35f45578aae 0x5d427d467787c2 0x50424087c082eb))) (q (q (w 0xec0c74141828e 0x200e2b488ac8f83 0x90e51582490485 0x6860f781a10aad) (w 0x1c122abc2f1104d 0x4c409b8127011a 0x5660ac81ee811b 0x1b1233bc3c30ced)) (q (w 0x53425948278552 0x18b433583b0912f 0x234c2408946914f 0x10840a684e313f6) (w 0xaa436348a98cee 0x22a433b88269183 0x12040e9467781c2 0x138c4698aad104f)))) (q (q (q (w 0x22a62108467029a 0x298a467c5af05a5 0xaa435c48e38766 0x19de33b88a911cb) (w 0x3e2328c2c10ca1 0x4cc06181270cfe 0x52c29e8201040e 0x81e2bd855a8187)) (q (w 0x10962d784250f71 0x19da29ec5fd12b1 0x16941e2455b8bda 0x156e435855a878b) (w 0x170429d82c102b1 0xb444c0861882b3 0x166c13f4619846e 0x19de1b6868c8b37))) (q (q (w 0x16fa2adc5ed0ab5 0x29242ef80f7103a 0x8dc2d082d10572 0x19fe2ad87010e5a) (w 0xf0c3c6843907c1 0x12b446987b28f73 0x22a607f85fc903b 0xab408b80ff0c31)) (q (w 0x1c8c38c87250db6 0x138c35d87011036 0x1ee63dc84730842 0x20764fd84e51039) (w 0x1e3642184670f19 0x1e3423984e31085 0x108440d873d0f72 0x158a271c55b0cfe))))) (q (q (q (q (w 0x17b4271455b83f6 0x16fc1e285c289c7 0x19fe15c8a4c878b 0xa3a31bc1ab0c6d) (w 0x15923c6c47708ea 0x8bc4ac47b98b9a 0xf1623383c491a7 0xe1a485c5491629)) (q (w 0xbc423783bb010e 0x28543ca446f8a72 0x30c55d491589c6 0x19441038085026e) (w 0x119c21287a101fa 0x53c11b83db0256 0xa2453986af0a5e 0x1c4c3c387470dee))) (q (q (w 0x10962718729122a 0x1f742d783c30f19 0x1e1c1e182890552 0x10943c087290e8e) (w 0x166a212c91509c6 0x15fc25a8159058e 0x10922cdc4670aee 0x1096271872901c2)) (q (w 0xa74064843307b1 0x2b32064c255105e 0x123c505429d882a 0x1d1612787448867) (w 0x244a017c281005d 0xb5c568478d85b2 0x94649482508f43 0xd7a410c2d51041)))) (q (q (w 0x145458e435f8a2a 0x242e28b890a905f 0x2b1a263c2d7098d 0x17b44584913871a) (w 0x47e143811e9163 0x23221c9c14b0725 0x17b440d49158506 0x138c1418aa49037)) (q (w 0xb3624682cc9253 0x3d40ef80151001 0xa0c4308265138a 0x19dc2b24801849e) (w 0xa5614a89288cef 0x24a614a878705cd 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,8120885333),(3,1777731),(5,136349576364152),(7,116560313417877),(9,119860593524869),(12,119860593524871),(14,119860593524883),(15,702641815212294172),(21,22542538678277),(23,127005741097110),(60,66497340320450462621081748),(70,614084758006465190029912342648),(73,668511197038682439720064057350),(77,7305698876042572267655),(80,113260906021007),(90,1315106069458231300),(91,88255274419400942389723140),(95,8221861130383651454761248991906555273351387987972),(97,5132036479801236196543865438773393),(100,9224389968032534347963),(101,118209647976595),(107,1946222597),(113,207993875794555023565875363844),(123,140204713124045),(125,2751643655),(134,122060287959175),(137,67101803230257777208434838),(143,16711590057),(144,60480387653669),(154,990878239818940556),(157,7674638251220450508936),(160,7010568980314329366670),(161,999883789739106446),(169,130857387729111),(170,69826236514351),(171,1153042465181794464),(172,76473782494107422701142173),(173,127008962699433),(185,11342766187),(186,9371990951566763212966),(187,10773348927599370608644),(196,810742502202318980),(197,1026919682631073957),(198,1026915284316102788),(199,1026919682362613892),(200,1026919682631049348),(204,1324083581899038726),(205,1324114368627269638),(207,90716957876322),(208,631419546256495266526410383522),(215,1035923583082487942),(217,4058747622506346389541),(225,5152306513329557715088343727079574),(228,1049438230926401684),(231,76473118411300978417803400),(233,981897982156013608),(234,92914571714612),(235,76472970621166809125200020),(237,1116978477548609557),(238,4649056922773817245740),(244,88859811093664354990891014),(245,1026923531727184040),(246,68727664918605),(247,102266259734690),(259,1130504671607119966),(263,69827176046639),(266,10847149439983603220486),(267,623991905946860888497117528197),(269,9298203974172413362340),(270,139654017433777),(271,1139528917520195732),(288,11879645328),(289,247613700556247612757293187076),(291,14942254549157745410052),(293,972890232742543493),(294,138549739823144),(296,828761848916811924),(325,56630217932847),(327,2515281261345102890347479655743508),(328,56631627628591),(329,9371986446864402948246),(330,139104931733589),(332,124258908332187),(333,12950091770787864870978),(334,15503941847),(347,104465954054279),(351,125906229469332),(352,12819202210),(353,140200551743650),(354,9408654724793481052317),(356,76473819184912146277613718),(358,1153061709319807138),(361,140199007846440),(366,887298196832829572),(367,896305396087570564),(368,950348591616016516),(369,124804368744580),(371,1116985623434682453),(373,1459212463857246212),(374,1459221259950268420),(384,70126110225840185393381574),(388,1468220762757849094),(389,1468229558850871302),(397,8191327264457945694343),(399,1035945575865442438),(420,1116992224732577892),(423,98964503232564),(424,15053020595190753755202),(426,923326993851793540),(428,98966851723285),(429,932334193106534532),(431,37782953658532082238308398),(432,986377388634980484),(433,26391030841361),(434,119860593524899),(441,1117015317765783672),(444,9445872495206566863053),(450,130307430121613),(457,779215654804922503),(458,69827243597894),(463,1035950524204638342),(482,9445872502350774812829),(491,77078245408419437501218966),(492,981902380739747986),(494,69827176529967),(521,1121518367436087446),(529,121509860581523),(530,9334863241596990316629),(531,9408965503957450621078),(532,69827176153135),(537,1148538315932745878),(538,1153042465383121041),(542,7248404528),(545,105015508541602),(548,262471399174598936929398964252),(550,8449581677640985116841),(557,1153060609606770845),(567,1139536613564719249),(573,56631627382820),(575,1148554259388268664),(604,876585),(606,15436906723),(608,1153043564894748829),(610,3726688205987186515988),(611,17614360255194815450199064448174727207),(615,68726255288356),(625,9335173996571569872981),(626,1139532215585505332),(627,32040297616812779986280454),(632,131407277514926),(634,828744803331924062),(649,98967322140813),(654,14899929301),(655,1819524075560099884),(656,572017632728367166),(657,563017029469773901),(663,136349911810101),(665,68726255394893),(666,1044962122311188615),(667,13429788191944442740780),(670,32038969428721473016610820),(671,138554371768492),(672,130307430383788),(673,138554371571884),(683,1139538264443338957),(684,139654017630414),(685,7382368301),(686,139654017433774),(709,8523710511),(710,12396576851988689788937),(711,70126184012817578937352326),(712,140754200232105),(717,626466879257126835544709251175),(718,71335072983970160288530573),(719,626467786025566774630070681732),(725,140204712902846),(726,1144052860663316666),(728,2039977),(731,9482765988852080984242),(733,8117490718327281238161),(739,12148088980),(745,1139547059999326328),(750,999920077851197600),(751,1153061709319626942),(760,1751936540138848260),(761,8191210140627708854419),(762,1769950938648330244),(763,1787965337157812228),(764,129757741392005),(765,1751958533056086060),(766,1823994134176776196),(767,3318039),(768,1842008532686258180),(769,7748447747163028619411),(770,140754468700379),(771,3318025),(772,7305658333200229924999),(773,314468808837257363755238744070),(774,3318029),(775,3318031),(776,56631425687559),(778,3173137230899041058820),(779,139103522766948),(780,314468809648950131795544915974),(781,7342632901535245418628),(783,3252517),(784,10134134837),(786,138548599619708),(788,3252519),(789,2535563671855448907461402672087084),(791,3350823),(792,1769972931565568044),(793,1787960941393371154),(794,1783483730447679532),(795,127005539819670),(796,1819512527466643500),(797,1842030525603495980),(798,7969952820925654245509),(799,76775608134158308070506665),(800,14352044320389790793794),(801,14499618272979467206722),(802,127008962322567),(803,37480611379034499618013212),(804,5704687638),(805,981901280825409620),(806,12148088996),(807,1044961022799421573),(808,1040432680536391830),(809,3252549),(810,3318085),(812,9298203974172413624516),(814,3252551),(815,3318087),(817,14942340130748496445506),(818,999920077850804369),(819,918843738142515350),(820,7382630463),(821,3318097),(822,139102651064468),(825,80273342496875),(827,2515291170608368254910175734267948),(828,9408668237791386419350),(830,756685010740740136),(831,12818128913),(833,1026900988382969956),(834,1153060609606852781),(835,954843394345042004),(836,1134987379439861884),(838,307042076661112988414421516332),(840,1143994578694602878),(841,963850593599782998),(842,1035908187637710950),(843,810728206269186100),(844,657604719426961424),(846,8043748802220791185540),(847,14631444615),(850,69823657410009289765077124),(851,54429382639636),(858,16913375373),(863,486444288650321940),(869,8449599696438547423365),(873,136901949825159),(875,125908847091925),(877,60480052453383),(878,1031448572636463213),(880,1139527814585942150),(881,9335115471767049961634),(883,32038674262801896630968326),(886,136903627546759),(888,9150242661430939549736),(890,16912711733),(892,972895730300788883),(894,463926291520200745),(898,1117012568181407864),(904,68726725271643),(909,140754468700371),(915,91816603738182),(920,1153060607325020308),(922,138001058799764),(924,15369412777),(926,1035926878865449012),(928,67627347927078),(929,507921),(930,117110136447109),(932,1116972980930379896),(934,12080873597),(936,69825901346854),(941,56631426015279),(948,5369102381),(954,981897982156251301),(959,9187334327205899813014),(964,2751758353),(966,32039670540121858879045636),(968,9335115471763895337054),(972,828761848849604741),(973,104465954152598),(974,66497340275413366634348689),(975,69827377741886),(976,3763487110841554223108),(977,1044962122311262374),(978,47831507435527),(979,8523332619641111781512),(980,9408812373322977894598),(981,131401304367238),(982,1071984270166614182),(983,69827176489022),(984,1153061708313116883),(985,122609238179892),(986,1130524467246309524),(987,140204713017557),(988,572009384847597616),(989,815249400431542409),(990,14430101654),(991,118211795656837),(992,1026919682362613909),(993,60480052568134),(994,977380083239649332),(995,83018967040070),(996,140754603188444),(997,140200081932438),(998,140200082030742),(999,1044962122311188649),(1000,8744783632610385698964),(1001,1044962122311327910),(1002,1040450275608510614),(1003,136903627784342),(1004,9408965508355497230498),(1005,118761551708365),(1006,6788973832908948824146),(1007,247613700556306154054890962950),(1008,118761685434503),(1009,1819512527466668076),(1010,17114833116),(1011,990910679573176468),(1012,136903694680233),(1013,262470492037476332793191841836),(1014,6375989296),(1015,101167217746067),(1016,117110337872019),(1017,968383332164452484),(1018,1564720),(1019,9335025395928627650708),(1020,1071984270166769833),(1021,855785096015585430),(1022,8117526766917120196756),(1023,972895730301034646),(1024,75264118800221847940300956),(1025,69825901387870),(1026,981897982156111924),(1027,118761685827734),(1028,116010826121366),(1029,382843355278901268),(1030,17114833109),(1031,104465954029703),(1032,572008835561537558),(1033,12349366422),(1034,12349513876),(1035,1044961022799683748),(1036,1148557009912447198),(1037,16980582631),(1038,9445872495204351868980),(1039,1135026966690889852),(1040,32040223973969267557703684),(1041,47834460635158),(1042,139102919516317),(1043,1004415980292866088),(1044,71334740861516985945653381),(1045,454892702778163205),(1046,486444291267928132),(1047,32946955232168386186657838),(1048,454892702644117542),(1049,138553096544380),(1050,1476534279),(1051,69827377856604),(1052,140754200363221),(1053,507945),(1054,1148555905367113890),(1055,1237129),(1056,68727664844892),(1057,98966516178965),(1058,1144051206965936180),(1059,2751643665),(1060,1237012),(1061,12027736546106338050089),(1062,6493974569610130817105),(1063,12349513892),(1064,101166815191190),(1065,70126147164337935236415580),(1066,125906430894253),(1067,98967321813032),(1068,56631627227183),(1069,1148538865957093533),(1070,1122324),(1071,55528894308390),(1072,16711590021),(1073,46732801359908),(1074,16711590052),(1075,56627600588807),(1076,136901949825174),(1077,17181909221),(1078,69825297104947),(1079,108307600261140),(1080,17114833053),(1081,139648446742653),(1082,140204713033950),(1083,117658214178902),(1084,139652608172158),(1085,1220630),(1086,139648446742581),(1087,136904768659640),(1088,8560320698775009263749),(1089,3556835333),(1090,990879889489035411),(1091,1035947774888738918),(1092,138548935098421),(1093,137454121820307),(1094,14295474323),(1095,117108525678739),(1096,98966516506676),(1097,999917878962200726),(1098,69827176415279),(1099,1153042465383121053),(1100,68725584339012),(1101,120960709165216),(1102,139654889193525),(1103,15905701936),(1104,8560262142083107954821),(1105,101167217918085),(1106,495452589698629654),(1107,1328606425530335248),(1108,14942254549157745311748),(1109,7674633757517434462344),(1110,69827176489054),(1111,792713258540826760),(1112,139104932765880),(1113,120411020517574),(1114,140754468692125),(1115,118761685827731),(1116,17181958394),(1117,1062975421308764229),(1118,16711983288),(1119,8523368653935823323305),(1120,126454307012661),(1121,139654017376430),(1122,1747442840008957956),(1123,1071984270167023791),(1124,16711999672),(1125,69521019982594984262156422),(1126,950360688592978068),(1127,140204712460328),(1128,1153042465383096480),(1129,222108462784561),(1130,69827377872990),(1131,1153040266292756640),(1132,1121523316177961144),(1133,127005942497455),(1134,116004315774998),(1135,122060220833942),(1136,66498779337617297264885796),(1137,140752254075087),(1138,92369446150184),(1139,1035944471051493460),(1140,1044962122310688903),(1141,124806919266468),(1142,1148536666665304214),(1143,8191210148874247389329),(1144,60480052568102),(1145,8560329700476370092167),(1146,1148536666665402518),(1147,101165136601127),(1148,69826236964912),(1149,1148555358832025663),(1150,8117310574342186369157),(1151,56631627399206),(1152,139104060407931),(1153,6494006103054195196039),(1154,1126026365982359730),(1155,1139529467276443796),(1156,138553901416550),(1157,33551491928950896100589612),(1158,9297974255951700541564),(1159,16711876777),(1160,563009333827960868),(1161,69824827498575),(1162,16711999669),(1163,130307430383781),(1164,2150190453584585897409895756611588),(1165,1153061709319749822),(1166,16040960048),(1167,91812442480676),(1168,91820294275113),(1169,123314455468337336381194306),(1170,64079746868077093224218708),(1171,887308094182588581),(1172,1139503622511059029),(1173,140754468577477),(1176,1153061709319692478),(1177,4501460462632102674469),(1178,130307430523052),(1180,75319768064036),(1182,5839044627),(1183,122604070322238),(1184,122060287959250),(1185,8117540287063797440669),(1186,9335025395928627847325),(1187,1026940575633997924),(1188,1148536666665402575),(1189,1139529467276443853),(1190,8117540287063797440645),(1191,8523669571),(1192,69825901404230),(1194,1144034165945630846),(1196,222108462784558),(1198,876624),(1199,1135006070466060309),(1200,968383331761438748),(1202,9371914346387263750270),(1203,68726255534148),(1204,16913301571),(1205,8389484636),(1206,136349911851128),(1208,12148048020),(1209,127008492937429),(1210,92369446740008),(1211,7181475876),(1212,127008962560169),(1214,1135025313731870844),(1215,563005484933226573),(1216,5704589317),(1217,59380540940324),(1218,1026903737162039396),(1219,1837514832556367876),(1220,1459212464192790532),(1221,55531578957860),(1222,9445872497403442266260),(1223,8523702366),(1224,8523595835),(1226,1071984270166999255),(1227,56631627014151),(1228,1153060609606778989),(1229,108312969494662),(1230,68916630846242718391238756),(1231,50583239319571),(1232,51682885648403),(1233,55528558764037),(1234,127008023158934),(1235,76170185763930494244798588),(1237,118210252128422),(1238,999917878961922198),(1240,7181475908),(1241,69826370846779),(1244,1819512527466668073),(1245,117110136406173),(1246,981902380337037398),(1248,67103352950408152362049574),(1249,8560329700476840444040),(1250,1121521663688933544),(1251,486444289656987689),(1252,9371513495230343659596),(1253,140202162454706),(1254,140754200232117),(1255,140202162454709),(1256,91812442480648),(1259,70126220933327874010955926),(1260,959366236432547868),(1261,7859209291242790887558),(1262,1044953874564259973),(1263,1044953874766020741),(1264,7969952822025031950483),(1265,131407076245695),(1266,9445881522747927675086),(1267,972890232742617221),(1269,959367887847833757),(1270,139654017458350),(1271,1026922432013565992),(1272,139104060408019),(1273,1468220762757849127),(1275,8117526753722108256404),(1276,1153043564894740640),(1278,69827377815646),(1280,68726859538480),(1281,1139529467276329108),(1283,69825901346878),(1286,92369111253032),(1287,6678478045741919027240),(1288,75263749797764388233715860),(1289,7859128219301800099880),(1290,2089213),(1291,9187523510828929777860),(1292,572025878461669447),(1293,136904768676024),(1294,136904567349432),(1295,125908847075538),(1296,140754468831445),(1298,69827377872958),(1301,5704802357),(1302,1126026915805282482),(1303,990910679573217413),(1305,990910679572783237),(1306,7248584771),(1307,999920078052524177),(1308,999920078052130961),(1309,1148545463832297679),(1311,1031443076219551892),(1312,55529833930793),(1313,70126147164355531113824388),(1315,1139548160517644445),(1317,972894631594926228),(1319,140204444549336),(1320,140754200338648),(1321,1153058409308528856),(1322,972894631259308180),(1323,999917878962176135),(1324,130307430326444),(1325,140754200363223),(1326,563017580165218372),(1328,1153042465382195281),(1330,9445881521098660233422),(1331,139102651064525),(1332,118761685901447),(1334,1130525566757953671),(1335,1761415),(1336,999920078052499616),(1337,2751627281),(1338,46731995881489),(1340,1031445275444158612),(1341,990910679572709523),(1343,990910679237648544),(1344,1148538865957093530),(1345,999920078052524189),(1346,999917878492373149),(1347,7382630441),(1349,999919528296767638),(1350,70126147096801536703266948),(1351,140199679279254),(1354,8560068465856640852101),(1355,140200082030758),(1356,1139529467276443844),(1358,262470492037476332793191866414),(1363,17114800312),(1364,37480722248671019093557314),(1365,122060220809414),(1367,9335097462319832539309),(1368,125908511531156),(1369,262463237744553761983627837444),(1370,77077802650529023699435670),(1371,140204444410040),(1372,122604070322279),(1373,139105000063133),(1374,1044962122310951047),(1375,15906668685),(1376,139104932921557),(1377,1130524467044843668),(1378,1153061707105108128),(1380,139102651064516),(1383,69826371084375),(1385,2576128491667288936085707345477676),(1387,1022438075987951764),(1388,130857387729065),(1390,32038674249289998237229062),(1391,572017631654699070),(1392,139104932782264),(1393,122060287959187),(1394,116558701961237),(1395,69827176529999),(1397,8117540287063663362181),(1401,69827377815614),(1402,137454121795765),(1403,572025879065829424),(1404,46732801130504),(1406,7248412713),(1407,8191327264456402321558),(1410,104465954152614),(1413,2150190453584401461496005454520324),(1414,122060287959238),(1416,68726725238869),(1420,105011884302439),(1421,116004651442196),(1424,454917444138770437),(1425,463926292795170823),(1427,8523726907),(1432,1842020080779714564),(1437,13429788191944442781740)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2753263,get4 s2753263 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2753263 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10920e1c1a50385 0x15ec13f49299252 0xdce2408372925b 0xcf427e839d0ab9) (w 0xc5c0d380630136 0x18640e881e88137 0x7dc4c141e9846e 0x18b430c81e90a56)) (q (w 0x268c07f81010bfa 0x1e1c3898117046e 0xb9c14a87950e8e 0x3220f4c2950f0e) (w 0x2abc16081ef0b4a 0x140c12784bb0c6e 0xb9e07f87de83ef 0x44e16088ef0225))) (q (q (w 0x14ec557832f09b9 0x151c2cd8113030a 0x12ac37b81f70f02 0x119c1df846f06e6) (w 0x1b6c1e182e68227 0x2a173c1170a8e 0x12ec28181f70c9e 0xd2438982e70f02)) (q (w 0x1bdc3a383db07ea 0x7a43bb87951252 0xecc00941e9852a 0x28540f441f78772) (w 0xa56093814483d3 0x2052173c48913f1 0x7a4066832f8506 0x36c35c434989c6)))) (q (q (q (w 0x3340a681d6873b 0xd240ed842503d2 0x2c0a341d783d2 0x5341608373013e) (w 0x170c0c385390e0a 0x1ca40ef88b5131a 0x76c0708467078a 0xd2437b81e9019a)) (q (w 0x14e455d409f83ae 0x6a4089892d0122 0x53437b800b0582 0x48c092874903de) (w 0xfd40a68131026e 0x6140c384670dee 0x3341ed81db12e2 0x17a43ca81d703d2))) (q (q (w 0x2462128349013e 0x75204fc7410f5d 0x2460f4809101c2 0x242017c0fd005d) (w 0x114c3f24091800a 0x75e1d98a7e8227 0x16fa0edc10b0d21 0x11dc3d041e98aee)) (q (w 0x15fc12a81a08693 0x11be124825e884b 0x26e4244c51f05a1 0xfea271c29f054e) (w 0x268216bc2d705b2 0xa9c244459b8796 0x18b62fe861991a6 0x206c3c387470f2a))))) (q (q (q (q (w 0x11bc08e806900da 0x206c3bb46f782d6 0x22d640d875c8fbf 0x23be15488710d99) (w 0x1f7e3ef8a150ded 0x24a63898ac10e0d 0x1f7c3948ac10e39 0x1c4a3efc0911252)) (q (w 0x141c39449298a0e 0x1ddc47786f6925f 0x1f7c49789290a0e 0x66e023819a8def) (w 0xa9c10986310c4e 0x1f7e11b82d1053e 0x8142dc803b1421 0x205c41c84d70b3e))) (q (q (w 0x140425d88b505ea 0x280a2dcc6f70122 0x205c20d859f0076 0x167e25d850305ea) (w 0x1d7245ac3b70955 0x1bdc2dc80910b3e 0x39c1e887f68b73 0x182603a86088def)) (q (w 0x23be0d683170216 0x1822494c03b07e5 0xb42304c1ad062e 0x24de115892f857a) (w 0x17f450a89590ec2 0x10d249dc72f0eb2 0x1acc22f841b077e 0x223c0768690886b)))) (q (q (q (w 0x1acc36886090dc2 0xa2440982a90fca 0xec24a9c58508be 0x17f448989578686) (w 0x263c30c8afd0cd6 0x81e10385c10a4a 0x19ac2fe8957150d 0x12e4168851f0b9a)) (q (w 0xa9c1038477046e 0x24ec22f828912a6 0x1bc03685850122 0x47408080ff01fa) (w 0x147c46982d0840f 0x167c266870a91a7 0x17f401380250d4e 0xb4c0f8871711a6))) (q (q (w 0x1c0c38787070ca2 0x2442d7811d040e 0x3f4409810101fe 0x81e2dc85850512) (w 0x1b42fe851f1075 0xd3c32881f1023a 0x81c38087250e32 0x3f407f81011026)) (q (w 0x16e42c282890b5e 0x3b409b4207822e 0x20a432542d38106 0x48c061809901f2) (w 0x4cc09b80a9024e 0x2640a340c3810a 0x205a2cfc48b01f3 0x2ba2dcc4bb0a06)))))) (q (q (q (q (q (w 0xe6604c81470732 0x222c51780f307d9 0x72a2d1c5a3079e 0x18dc461421d843a) (w 0x7a42bd84f90f9e 0x13e20f4c1a50b7e 0xb04496465193da 0x1f4409b85c10112)) (q (w 0xe4561408981da 0x3b43e881370b82 0x220201cc45f029a 0x1b023e8c4bb0302) (w 0xb02409c45f08ce 0x30c343827f0036 0x1aa41df8609048a 0x84012806b04be))) (q (q (w 0x1d840a688d30bfa 0x204c39787590d82 0x15dc0e1482980ca 0x81409985c1027e) (w 0x8a40e581910406 0xa4c15c803905a2 0x4ce0a681a504fe 0x1f3c0b283a10439)) (q (w 0x9142bf87ad04be 0x1a9c266413f834a 0x234c2fe8025004e 0x1b1436486bd0da2) (w 0x69441482930266 0xa9c032813f1026 0x47407e80ff0202 0x4ce1548091022e)))) (q (q (q (w 0x2b4a09fc63f09f1 0x10a426684cb06e2 0x15b42b8825b10da 0x2b7c5678922843b) (w 0x17dc31a854f0b16 0xa7c10e882b1662 0x87608080ff054e 0xb0444783930d21)) (q (w 0x1bfc36886b30112 0x2c42bb86508113 0x72c10282030b82 0x4fa058c23f034a) (w 0x4fe0d2816303ca 0x7a2099ca150265 0x1a8a0f2ca1508be 0xe43a186970726))) (q (q (w 0x9fc14982b90582 0x223c50a86d9034a 0x1ecc1bf8a9883d3 0x16042e081c3093e) (w 0x117c0f4857b0afe 0x2c20e1c14d142a 0xb043a186a3029e 0x69413f86370572)) (q (w 0x4a2058ca150db2 0x128c25281490b46 0x230c16382270282 0x95412b87ad0f9e) (w 0x285422f81a50afe 0x70c08e80650162 0x1c7422f884903ca 0x2c610380910266))))) (q (q (q (q (w 0x20ac08b80ff048d 0xab43f182d08253 0x3f413f82b90542 0xab431c4133822e) (w 0x142410341418542 0x9c26640b18162 0x4742b8825b0387 0x79628f81290bfa)) (q (w 0x142408580770135 0x7a640987e48137 0x1b8c09285bb0a81 0x49611f823d03de) (w 0x192a103c0e71109 0xbbc1b9423d876e 0x179c2838838847f 0x95620d8730848f))) (q (q (w 0x1fda12dc41b14f1 0xb72149c46d0e36 0xbec1b28019003a 0x1a431642ff85fe) (w 0x6fa24fc0d101ba 0x127e11b849f04ba 0x128e20d809b0dc1 0x34406e81010c59)) (q (w 0x142409f84a2894b 0x1f3a09fc5c5019a 0x1b843fb83170afa 0x2c2251c41b0a12) (w 0x127c36a45bb827e 0x2022316c6df0de6 0x10c0d687a10f8e 0x1b8231bc3c109c2)))) (q (q (q (w 0x18da316c0cd0c5a 0xf3c31680190712 0x106c1f9890705de 0x204c06880dd019a) (w 0xa2404880b101b2 0x6b408588088c5b 0x18de20d86e1120e 0x1e22ddc5bb0c59)) (q (w 0x1aa41df80c31156 0x19430c85fd00ce 0x204c06880dd019a 0x53437287590e5e) (w 0x129408d80d90d82 0x2c404887590e5e 0x1e424f870680f3 0x2442dd872f0eb2))) (q (q (w 0x48c34340798162 0x20e09881370106 0x30e048813f0e39 0x3ea09fc0fd11ed) (w 0xa2431b40fb8202 0x1c7405880cd0186 0x1e603c86d90122 0x30e2f6841d0e61)) (q (w 0xf441e7836505bd 0xc3c18b82f705de 0x107c19e833f07da 0x57c170449f8a0e) (w 0x15f41e884fb11d2 0xfb41f98035064e 0xd6283841f093e 0x192a03cc81b00f1))))))) (q (q (q (q (q (q (w 0x14d4170432788b6 0xbdc2be83d10642 0x141c1f983ed006a 0x127e50a86d088b7) (w 0x18da252ca150dfd 0x9522ddc5e90dfe 0x952316c6d10bd2 0x1bfc25182890b76)) (q (w 0x128e03c80b1019a 0x128c2f4841b0525 0x36431680b1019a 0xa4e05880cd00f2) (w 0x24414981e90ec1 0x7a605880d900f2 0x1aba149c30311b9 0x107c22d44a38f12))) (q (q (w 0x1bfc06c86d108da 0x1e405880cd03d2 0x155424d881888b7 0x7a4123845a8b77) (w 0x16ec07b8326848f 0x1d8436085e70b42 0x36403c8091048e 0x1c72058c1e90162)) (q (w 0x1e43968091101a 0x11a440240f78162 0x52c3ce41e988ae 0x8ec30486a0848f) (w 0x8ec3504327846e 0x254054445b846e 0xdd41cd80188153 0x16ee29288ba86eb)))) (q (q (q (w 0x18b622b83cf07d5 0x160a055c0650155 0x5840b18365079e 0x18fe2bc83ea8c6f) (w 0x106c328c3b30951 0x106c1dc84a88d4f 0x134c2bc8a988d93 0x134e22f8a210b7e)) (q (w 0xbaa1b2c36505c1 0x2741d446df86e2 0x6ce0d98982813b 0x6ca371c19b0371) (w 0x26620d9c8f90a8e 0x15ac3ee46f38b26 0x18fc2df456b915a 0x23e459d85648c7f))) (q (q (w 0x1bcc47c471b8a8e 0x1b406b46f3915a 0x1e76036888281af 0x15262a483050f85) (w 0x74a3d0c52b138d 0x13721dac3bb076a 0x6b427e47b38afa 0x1f3e2a38ace8f8f)) (q (w 0x13a20e7c50d039d 0x70a3eec56f07ee 0x1ff20e1c88302e2 0x260c264816505ca) (w 0x1f8e25b85c10a4a 0x76a3fec50d102d 0xb0415b41db820a 0x20a600982e09033))))) (q (q (q (q (w 0x942441c2b71309 0xa040ce81a3133a 0x5fc07b48858e8a 0x15e447048bb8b72) (w 0x12dc4b887e302ca 0x1c2c4a887168fc7 0x237659384c691a7 0x2a1c1b689131551)) (q (w 0x151c11b8acf11f2 0x117c3f2878491c3 0x248e3a183b091ef 0x198c321851f0cde) (w 0x158c2b2852b0a52 0x75c17788269277 0xefc0a783350956 0xc0c567893b08b6))) (q (q (w 0x233c38b88d30a8e 0x1614288870b0a92 0x106c22f870f0e06 0x116c0a781d6904f) (w 0x149429c88f903a6 0x18b43f2871713e2 0x106c41382f5143e 0x16340df482788be)) (q (w 0x1a3432181f90cde 0x23e42b2836d1226 0x216a2c6c547159e 0x1a7c18f466f879e) (w 0x18b419f833b0766 0x1bf40df82e500ca 0x2372346c41b02d6 0x23c4567852b0a52)))) (q (q (q (w 0x1cb439e88f912a2 0x159242dc4b9046e 0x1bce2a386f314c2 0x16619f80590669) (w 0x1f943798a730869 0x117c39880cd046e 0x1d6c55947318836 0xb4407f82a1055a)) (q (w 0x33407786d1022e 0x1f8e25b874f0fc6 0x253c2a38acf1275 0x268c346885b0fc6) (w 0x117c1fa8b230a92 0x144439885e90972 0x1a3641382370b0a 0x1a3439b88e10ef5))) (q (q (w 0x209c2d787310bd2 0x106c17a863e8d1b 0x9fa398c68d08be 0x6a440447e38216) (w 0x1b2c0ac81db0d22 0xf442bc86ff093e 0x16364a7858c90b7 0x964154828910b5)) (q (w 0x122c04e48cf8b0a 0x6404ec5450622 0x149429c86910ac6 0x233c39689f101e2) (w 0x12e411b858d10f2 0x18b41e887310bd2 0x12fc17a8a1f04b6 0x209c22f841b0d1a)))))) (q (q (q (q (q (w 0x1f7c0df458d8b5e 0x1a3611b816b10be 0xcf415c805704fd 0x6418882d10216) (w 0x16041e782ef0d3e 0x1bbc4838a030dc2 0x22a40a047318836 0x1e943638117126e)) (q (w 0x1c8c39880cd01de 0x8dc47b89a30d1a 0x1c342c285110ee2 0x1a362c6877d0e76) (w 0xb84163810b04f1 0xa2436386cb02b2 0x1bbc2c282590552 0xf442c085790836))) (q (q (w 0x1634346845f143e 0x221c34f809c8e63 0x149429c82e10ac6 0x1cc439189f101e2) (w 0x96c31683d1046e 0x106c34682f5143e 0x163438686ef08be 0x189c12485f4813b)) (q (w 0x1d6c2e581990aea 0x172e11988f88b1b 0x2b3c1838add105e 0x151c4a8854911e2) (w 0x9422fac2bd0576 0x2aca346c7fb01d2 0x154c153899701fe 0x1cc62ea89911022)))) (q (q (q (w 0x21b439880dd1055 0xc1c2004731931e 0x34409447df8202 0x1d6c29e89590492) (w 0x1b82094c78f096e 0x23fc0238119019a 0x14f60218101060e 0x203429e81c30251)) (q (w 0x1eda094c4a5096e 0x70e3a78a350a4a 0xadc0ed868d0d21 0x203439682810e8a) (w 0x2740e182b90252 0xe4c1c280a68253 0x4943488073012a 0x117c01c8207148e))) (q (q (w 0x1d0c35981510dfe 0x24b2039c2a90da2 0x76c34881a30112 0x54422f8039040e) (w 0x1d0c03986d10d66 0x4a404e82a9101a 0x2260a88a3880e7 0x3a40bc88190d21)) (q (w 0xa043a285c70c9a 0x1cc40686ff0e5a 0x1632039c617013a 0x263c183817107ee) (w 0x17d44a888f112ee 0x2b72092c4b70a8e 0x146c153893b10b2 0x1ebc47889b3060e))))) (q (q (q (q (w 0x11dc23a854712a2 0x253c0d881250e62 0xadc0828672824b 0x5cc140874504fa) (w 0x6c415c85f50e4a 0x21643734129929e 0x26cc183851b1276 0x25443d78acf11e2)) (q (w 0x49409485470a92 0x23e2092c94f0362 0x291c2928129859e 0x1a0c0d1810b125a) (w 0x53422f8039040e 0x1cc09282a90d8a 0x1ab201cc2b9013a 0x281c3a184730cca))) (q (q (w 0xaa4362814d0072 0x1cc04e812508be 0x110c441827c8073 0x1c844f78745110a) (w 0x1cc09286eb0072 0x23e201cc09d0362 0x189c11986430a62 0x1ff2039c19915ba)) (q (w 0x5fc092ca1f0afa 0x21e40e3833e82e3 0x287c092862d10b6 0x203420d82f50a1a) (w 0x27401c82a908be 0x1a2c167871a824b 0x1ebc153829f0bf6 0xa7c03984eb0ad2)))) (q (q (q (w 0x19dc2c541738a8e 0x11320bfc1d1045e 0x25741d5841b05ea 0xc0c182817f02e6) (w 0x1b6c0d884bf114a 0x5ca0e1c547159e 0xc141fc817f131e 0x1ca0b9c547159e)) (q (w 0x1ebc23b81c7857a 0x13a42b485191006 0x70c14f817309de 0x253c2a386db159e) (w 0x12fc0d885af024a 0xd3a092c09d0072 0x5ce22f85af02e2 0x1d444c7899100e5))) (q (q (w 0x2b3c18283f902fe 0xaec0e340738a8e 0x146440187af08ee 0x1cc27784e90ad2) (w 0x1b6c567825b10f6 0x4940b9894f0a8e 0x117c25f81b10b5e 0x23dc01cc09d0072)) (q (w 0xf3c177801880e7 0x106c37087f71406 0x87407f81e4824b 0xa9c34a8043022e) (w 0x1bdc09280cd01da 0x1b1c0a6841b03ae 0x1bbc3be873b0552 0xe4039877108be)))))))) (q (q (q (q (q (q (q (w 0x5e440c869482e7 0x2144128864d01d2 0x1bbc07e87450502 0xffc1a483fc82ff) (w 0x1b8448380430782 0x46c0668023019e 0x492011c41b022e 0x1b1c077814d03ae)) (q (w 0x1c8c0bf841b0046 0x1bbc04e807302e6 0x62011c03908be 0x18b42be82e10aae) (w 0x287c0eb86cb0dee 0x53420d82f50a1a 0x1bbc04e82a90d8e 0x1ce01c802308be))) (q (q (w 0x8c03981710e45 0x8e01c845f013a 0x142455e403981ee 0x245c13440738afa) (w 0x203438b409d8b82 0x4960d68132819f 0x272099c37f0b81 0x280c2bc858105de)) (q (w 0x5c620d845f120e 0x10d20b9c1ad0fc5 0x1a420bfc45f0fca 0x93c0bf85e9024a) (w 0x47407f806f0bfa 0x12e43d2811701ae 0x3a401180cf093e 0x33e06680ef01e2)))) (q (q (q (w 0x283413f83270fe9 0x3c450981ad049e 0x2764304869a81af 0x3f407f85fd0282) (w 0x47408b806f00da 0x3343d280ef126e 0x5c406780d70972 0x18d2067c0390046)) (q (w 0x15d41508633126e 0x17044dd85930d7a 0x14940fc81651392 0x132426682d7101a) (w 0xd0c1a687030e6e 0x1cfc00482d505b6 0x117c067834705b2 0x2c12004c03904b2))) (q (q (w 0xbc08b40cf8502 0x33e0d280ce805f 0x1b840af87a30c6d 0x15e42be807305de) (w 0x106c28489071406 0x35c066802e81af 0x2601180390012 0xb8434f83170669)) (q (w 0x27dc50f862d01d2 0xe40c3845f0836 0x57426b88bb0a76 0x12ec2dc82f50a06) (w 0x272004c0230012 0x15e42c08a4706fe 0x1502011c94507e6 0x1214555402f9256))))) (q (q (q (q (w 0x275c2ed84fc8073 0x35e20b8a4e813b 0x1dcc25c815b0e1d 0x22fa092c7670efa) (w 0x25741d58313082a 0x1c3c4d882e50efa 0x49609287670972 0x198431784b90331)) (q (w 0x13a427580510612 0x146428b81d90696 0x11cc2ea4125824a 0x50613e8aff0572) (w 0x13da0b8c2370ac5 0xc4c391417f8a0e 0x122c45a41998816 0x71e2f489e48387))) (q (q (w 0x159a0e8c4530c09 0x58c2c141d98476 0x18413f41e582c2 0x1c74048871e83f3) (w 0x240488686843b 0xade18684048543 0xada16ac4830ca1 0xb8215bc483082a)) (q (w 0xadc0868ae313be 0x120c20a83b3061a 0x1ba404886e485af 0x26f4048864a85b3) (w 0x10142be84fe85b7 0xc9e22c866e860f 0xd0e088810905b9 0xd1e15782a315a5)))) (q (q (q (w 0x13da1a4c4850b55 0x101a1a5c4bb0a02 0xd362bc8593127e 0x14da067c443019d) (w 0x136a1a7c63b0d1e 0x17ac45c43858a02 0x57c0b184fa8727 0x1254247880487ef)) (q (w 0x1c7c004821c886b 0x22c457082d88887 0x16841e681e485b3 0xa6e14d847883cb) (w 0x1372226c48510e9 0x1194538448f8a72 0xe8c1d38ab4893f 0xf1c1f044a5828e))) (q (q (w 0x145e22e88d0899b 0xae40af81611355 0x38413486d88a33 0x146e0ae8161019a) (w 0x14c627589f309d1 0x1a4a29bc2ab0d2d 0x205c372809114b6 0x14f6036811c8a77)) (q (w 0x5c008801b0a75 0x14ee285816302ba 0x57415588650db1 0xbc31f45418df6) (w 0x14ec017c45f1442 0x15042f681e1083a 0x170c23386b68b1b 0x17b435f85250552)))))) (q (q (q (q (q (w 0x15042c686e50a36 0x4400d86830d2e 0xa1436a451b802e 0x14ec2a082d90a36) (w 0x105c4e685410bda 0x163437280910d26 0x4400d85410bda 0x1bcc37f42d9802e)) (q (w 0x3d4207845f03ca 0x1a4c0ae816104d2 0x4416c87490542 0x12a20f2c0170036) (w 0x74417f8487076e 0x103c22f8ac9005e 0x6c0f0826901ea 0x1a640ae801102c2))) (q (q (w 0xa8434981e50476 0x6c00b82d90e92 0xc6427d41e58022 0xbc0e884d305fe) (w 0x9a407a840f1592 0x5840f081e50dde 0x1a4c0b1815f02ba 0x4416c87490542)) (q (w 0x1a4a017c0170036 0xb643a482a10dae 0x117c00b801b0022 0x212428c834c82bf) (w 0x2b240af8a590b82 0x33407a840f08be 0x5740b081e104d2 0x17a437f82a10d26)))) (q (q (q (w 0x5c01782d90e92 0x12b2017c0110036 0xac400f40f588a2 0x6c008802f0df6) (w 0x146441d401f802e 0x440ae864d0cfa 0x9a2017c0170036 0x584002868701de)) (q (w 0x1d2401786e902ba 0x5c008801b05b2 0xbe29b801f803e 0xb643a482a10df6) (w 0x57600b801b0022 0xba0afc0470231 0xbe00b801b0022 0x53c35b84671135))) (q (q (w 0x1d0c34c82a9077e 0x7c34b815d0d26 0x1bec00b801b0022 0x5743498519005e) (w 0x4600d8011002e 0x101200bc3bf1135 0x14b42da401f882e 0x43c243840c805f)) (q (w 0x57600882e105be 0x34e06980df0bf9 0x15720b0c35f0b69 0x58e27d84f70446) (w 0x7a0f0c65d0a61 0x142c32c41e5890a 0xbfe23083ea85b3 0x1c1218cc3bf0d31))))) (q (q (q (q (w 0xa8416d8a99083a 0xb8416e82ab0d12 0xd541ad815d137a 0xfaa1a6c01106c2) (w 0x143432c43b78836 0xd3408f869689a7 0x24440b2864c823f 0x106c34345198a4e)) (q (w 0xd6c0ae89bd03aa 0xd34008836106aa 0x146426989468a37 0x1a1c28d83eb0872) (w 0x1d24150868903aa 0xb8416e82e3023e 0xd6c1b0815d137a 0xd3434b801106aa))) (q (q (w 0x1bc18c8336823f 0xfbc066811d00ca 0x19f417082df05ba 0x47c20d80050d0e) (w 0x5744de80050d0e 0x441b0835506b6 0x21042c98af483ab 0x75438282d90d06)) (q (w 0xd8417082dd05c6 0x1a5c008835506b6 0xfaa0eac5af069a 0x2a9c2d64319883e) (w 0xd3434b828303d6 0xb7417185af05b2 0x441aa8361023e 0x4417082e315ea)))) (q (q (q (w 0x1a1a08fc34d0d2e 0x47c3a48005076e 0xb8416e81d50872 0xd6c1b0815d137a) (w 0x273208fc01106aa 0x107c18c824f0b6e 0x1a2415082db0e0a 0xb8416e82e3023e)) (q (w 0xd6c1b0815d137a 0xd3434b801106aa 0xad41ee87ea823f 0x756223843f054a) (w 0x7ae1e4871107f5 0x2352150c47d14ad 0x4ca152c7ed0a9a 0x752099c57706fa))) (q (q (w 0x149c2ca883715ce 0xa4625b829083ab 0x7415ac013023d 0x2b12171c3b90d3e) (w 0x2a218cc4210bd6 0xc3c180434d80ea 0x3843b0430f8a0e 0x1fa21aac72d083e)) (q (w 0x1cb43b0841f050e 0x20ec38b42878f2a 0x218434886d30572 0x1cb414388450fe2) (w 0x63a143c7610f2a 0x287a1b0c03f09aa 0x63a1dbc2f5151a 0x11b444e43c985ea))))))) (q (q (q (q (q (q (w 0x28bc1e443fb90fa 0x1f041f943c987d6 0x24a21b0c3610a16 0xbd4546443f807e) (w 0x10fc0c783c906c2 0x107c3ca825907f6 0x41c4b243618f2a 0x68c44786908793)) (q (w 0x914154827b0da2 0xa14487835504be 0x76e0ed825902ca 0x1e5c368846d0269) (w 0xb043bf82ab0552 0x76c01b817b0076 0x1e5414383610dfe 0xf243de41358ec2))) (q (q (w 0xf343ed845112aa 0x2ac401d86d70822 0xe9420541db8ec2 0x114400942878742) (w 0xfba1aac43f08ba 0xf2401f803b8076 0xea1b0c3cd081e 0xfee207803b879a)) (q (w 0x255434884830635 0xfbc22e845101d2 0xf341fd818f07d6 0x1f84348431b881e) (w 0xfc0c7840f01d2 0x1d840ed83610636 0x11443de8774831f 0xc6c0c783ed1496)))) (q (q (q (w 0x1d841e68361081e 0x11ec3c2418f83b6 0x1dec1e681650faa 0xfe01f83c905ca) (w 0xfa113c2270ab9 0xfe3b081db0822 0x1dc34886f907dd 0xf3418985090676)) (q (w 0x1e5c29389828637 0xec18d87851592 0x63c01f877b02ca 0x1d84208876103b6) (w 0xfe1e889e08077 0x96a0c7c21303b9 0x63c16841db88c2 0x1c5c0b2878f0372))) (q (q (w 0xac436880ef0b8e 0xaac39682af0546 0xec3b780090f2e 0x27aa0c7c761026a) (w 0x1c5a18dc24f0502 0x1cb418d818f046e 0x1d8400487970556 0x21cc09a803b0ede)) (q (w 0xec3b780090f2e 0x2a2a01dc1350ec2 0x12ec1c2413588fa 0xc6e030833c831f) (w 0x29721b0c45907d9 0x11842ee43858ad2 0xf4407483ec87f7 0x111e03f86a2881f))))) (q (q (q (q (w 0x134e34e830d0025 0x58c1a9839b061d 0xbec52a417f82fe 0x13562a6862a85f7) (w 0x179c2ef81e90f91 0x12c228cc2cb0e56 0x24c2143c287027a 0x146410e851b8596)) (q (w 0x9fa28cc72b0bce 0x13a40c983030ffe 0x78431a453789d6 0x139419484a883c3) (w 0x121c08787bd0816 0x87420c85ed0b12 0x18fa10ec72b07b6 0x5342d1880505de))) (q (q (w 0x17b422f881d11c6 0x8743e2871d0e56 0x1022194c4bd0b0a 0x299c46f849109a6) (w 0x142c560453b879a 0x1c7439583290a83 0x43c29d4329843a 0x1b6419480790e3e)) (q (w 0x1c742c287c50e5a 0x1e628c872b043a 0x1a5a10ec00d01e5 0x12b2194c1110212) (w 0x5442594519890e 0x1f6c15b88048a77 0x58a2c6c421079a 0xc4c28384bb05ae)))) (q (q (q (w 0x16ae4ef86968b47 0x101408881090942 0x5fc2be85890faa 0xa74189858d0b46) (w 0x5fe21086d90a0e 0x43c205849f0ccd 0x1e4579814d0572 0x1e43a68723082e)) (q (w 0xbd425a84d68b1b 0x23e40f989828b47 0x254439141f38a56 0x1c822dbc3030626) (w 0x13c420245c790d6 0x13c62f085790b12 0x20121b1c23906c5 0x10d42034589824e))) (q (q (w 0x13961d984e48bb7 0xecc40284550e99 0x1396272872b06ee 0x17761d9829d1009) (w 0x1e22f3c7b10f51 0xe5c2f345f58e9a 0xc4c53243978736 0x18260878a8a8bcf)) (q (w 0xb6230bc095023d 0x107c51f82f50afa 0x1a8c29381d88c5b 0xeac50f83bf0e42) (w 0x151c29041d989ca 0x124424b880489cb 0x148601688208923 0x18be2a281530e79)))))) (q (q (q (q (q (w 0x160a083c107023d 0x20141e9843304e6 0x140c27d85550aae 0x110c18981530976) (w 0x16842d780790e52 0x1ca4087844284e7 0x110a219c5af00f2 0x16bc03c8729082a)) (q (w 0x18bc226872c8aaf 0x1e439484430a8a 0x25240f4462f8b5e 0x1ca422183cd0dae) (w 0x7a62ab85af00f2 0x15bc202830309d1 0x210c1f046338782 0xb5431983c50872))) (q (q (w 0x17a424289e3044a 0x155c36c844d0692 0x7a438e84430c5e 0x1e439482730e46) (w 0x88c27d41e98b5e 0x157418984bb0a06 0x14dc0cc42738ab2 0xae42b48487021e)) (q (w 0x26aa0ccc5d50b9e 0xae40c9810f135a 0x1c8c16ac4e509de 0x11cc58683030626) (w 0x18bc0f4872d0332 0x1e439484430aae 0x2c3422141998b5e 0x7a62d780790e52)))) (q (q (q (w 0x1e43948443082a 0x110c2db84730b5e 0x1e439481990e42 0x16dc22143c58b5e) (w 0x1e439481990e42 0x71414445378b5e 0x15f413c89ab02c6 0x7a420484970b02)) (q (w 0x14dc2ea810f0572 0x1ca422183c50b8a 0x110c20a85af00f2 0x7a62d780790e52) (w 0x9f456e81b10511 0x13a40f9819300a2 0x43c0f4872311e2 0x264415c82bd0ad2))) (q (q (w 0x110c39285d50b9e 0x1e439481990e42 0x201a0f4c3c50b5e 0x7a439e8313082a) (w 0x16bc03c87290886 0x1e43948443021e 0xae41a441e98b5e 0x7a4396844305a2)) (q (w 0xf162d780790e52 0x64c2af819f0395 0x1c8c25b84ed0f86 0x103419583030626) (w 0x66439084350bb6 0x1ca422181e90e5a 0x8a421985af00f2 0x1a8c11b870100fe))))) (q (q (q (q (w 0x175c4ca41998476 0x1e9c20681331256 0x71a099c3130a12 0xeec099819f890a) (w 0x10cc221819906a6 0x1e439481e90e5a 0x8dc380807f0b5e 0x4ce1e2823b0d46)) (q (w 0x1ca422184e1033d 0x7a439685af00f2 0xbcc170419986a6 0x1c8c18980730f4e) (w 0x1fc36c83bb0332 0x8ec35182370e02 0x110c09983d5078a 0x1ce2d780790e52))) (q (q (w 0xf4c03987bd1009 0x1ca421984430266 0xe1a039c5af00f2 0xf7a045c2f30116) (w 0x1022099c0df0f1a 0x42413d4199863a 0x39c1f841c784ae 0x1caa0f4c2f507a2)) (q (w 0x1174402432b80e6 0x12421e2c42d0906 0x101a1e2c3c50fce 0xf141e682f70652) (w 0x1f6a1e2c3cd07de 0x5410e43f1879a 0x45c07e8892802b 0xfc424883c5019a)))) (q (q (q (w 0x51404c8588843b 0x104410e4099828e 0x8762d38a64828b 0x26921e2c2250ab9) (w 0x2021f8c2f70686 0x20605280a3075e 0xe1a051c3bb0699 0x36436140a58b3a)) (q (w 0xc0c39389aa870f 0x43c203840b0b02 0x10ce01382ea8777 0x10d60eb8481103d) (w 0x112e22783450895 0x113e3a580090e5d 0x13e2248c3170a69 0x99413682c3078a))) (q (q (w 0x180a29bc24f0192 0x155e127826504e2 0x6ac463822504fd 0x13ec1d08536844b) (w 0x15e40f1801b0976 0x14de06283d507a2 0x9b6127826d04c9 0xf442bc84bb0191)) (q (w 0x14dc27c40c987aa 0x12ec06280c904da 0x160c41e81748193 0x6c25d824f0192) (w 0x86a136c1e303ce 0x155c060879b04c2 0xa642d2829704da 0x12ec0f180c90b06))))))))) (q (q (q (q (q (q (q (q (w 0x28ec2d640c9849e 0xac436041e386ba 0xc8c19084a88437 0x10c42d385ef02c6) (w 0x160c0f1801d085e 0xdfc1348865018a 0x61455784db09b2 0x93c25d81ab03de)) (q (w 0xf120f1c0c90036 0x31413f85830bb2 0x13ec1d0824f0182 0x30625d81e309f2) (w 0x892062c18504d1 0x30406281ef020a 0x6e127801b0192 0x1a4a060c4bb0921))) (q (q (w 0x6c06086870122 0xb7a064c4bb0c9e 0x12444cd41e38c9e 0xd5c2a1865909b2) (w 0x12ec41e858307b2 0x326064801b049e 0x136c01e849105b9 0x93c25d8185018a)) (q (w 0xd6c0b1426d8036 0x6c25d80c105be 0x12ec327826d0192 0x13ec02f81e28183) (w 0x12ec06081ab044a 0x306008801b049e 0x32626d888105b9 0x13dc0d682df030e)))) (q (q (q (w 0x4400d84bb09f2 0x61c08f41e38182 0xf9c26d40c98192 0xb0c2c18185018a) (w 0x89413f88c30bb2 0x3240d684fb00be 0x4400d824f0976 0x2692060c1e30182)) (q (w 0xc7429a41e3821e 0xf44cd8268844b 0x61c0ae403d85ba 0x93c1fb803d09b6) (w 0x12ec06082250036 0x123a00dc0c10626 0xf60c3801305fa 0x3060c382fd09b9))) (q (q (w 0x50a00dc5030035 0x47a0a1c1270902 0x1c22072c0e501d6 0x1c7a112c7070122) (w 0x9b638e8729000a 0xa5e3ae80910ed5 0x79e46181e70b59 0x68214cc5eb1399)) (q (w 0xf920d0c5770b52 0x117438241338266 0x14143e842dd88a2 0xbf6243851c85bf) (w 0x1b2218ec14f0b3d 0x106c3ed432188ba 0xa861e982a08647 0xbfa00bc14f002d))))) (q (q (q (q (w 0x12541cb42ff883a 0xdfe24d84a486b7 0x17721a7c515069d 0xd4c18743978772) (w 0xe86068846e861f 0x1482041c14b0105 0xf661ef83e112d6 0xb0a1f2c4350955)) (q (w 0x148c1ec43e78022 0x49c09182b487b3 0x27742c388d68247 0xfde1dc8419029e) (w 0x4da217c0910ea9 0x1654420443188ce 0x12ec28187d2886b 0x28e04380a288df))) (q (q (w 0x1d5a073c0e714f5 0x221a247c0910012 0xde40e884a58766 0x123c3c0841d0bda) (w 0x225c3b280910eae 0x1e0420e84670bda 0x1d940488757091e 0x119c0a6851886f3)) (q (w 0xde226dc4170bda 0x129425544f7890e 0xde4233814d104a 0x120c23e8886894b) (w 0x127a241c379094a 0x120c27b84a5829a 0x120c20a83788907 0x120e1c88a1886f3)))) (q (q (q (w 0x13de38a80090e0d 0x1456109821909dd 0x2a0207ac48101e9 0x207c54583d30272) (w 0x105c24284a906b6 0x4f42f041398bd6 0x105c20581e50af2 0x179a09ec4850bd6)) (q (w 0xd4c09e84850bd6 0x1040ef818a83cb 0x3c34485e309e2 0xe0c4e68ae304de) (w 0xc9419684a908ca 0x17ac43583211066 0x15e447a8ab706ae 0x79453680d70a1e))) (q (q (w 0x3e09e8417090a 0x115440f835b0981 0x35e24285eb082e 0x105c209813508e1) (w 0x169c269801e827b 0x2adc13785e10af2 0x35c09e84850bd6 0x12b200fc6fb090a)) (q (w 0x17ac20b801f0272 0xddc258401f890a 0x121400f800f095a 0x1c52007c4170bd6) (w 0xd0c204401f8b62 0x48e091813081af 0xd41f683cf1065 0xdf41804035883a)))))) (q (q (q (q (q (w 0x24e419f4131866a 0x5ac1e183e305ca 0x2c2c4184139846e 0xf8c174878b054e) (w 0x4e428387830786 0x108453986b1077e 0x218c00f82370e96 0x4e63b6801f02d6)) (q (w 0xb4c1f280a30d11 0xaa43678461111a 0x1ac40a783bf0842 0x4e43af801f14e6) (w 0xbfc5198a8c8273 0x6c417a86f508c2 0x10842858259003e 0xcc0c7831e827b))) (q (q (w 0xd4c1dc833f066a 0x62e006850b0842 0x1ec0c7ca730d61 0x62c16c84bb0b1e) (w 0x1084285801f001a 0x5c20c5c1390ef2 0x1d418f41e58a8e 0x2b419f83350746)) (q (w 0x29cc35883bf02a2 0x137c289818903fa 0x12ec3c181e50a4a 0x1e5c12c801f0362) (w 0x1de4210850b149e 0x62c521818b0272 0x142c12c801f0362 0xf0c43781390ef2)))) (q (q (q (w 0x1de409e875f0eda 0x1ac2056c6f50272 0x16c5398057115e 0x1a2410181fd04f6) (w 0x218442789c50c4a 0x93c0d888010fe2 0x1e414188bd1192 0x63a09cc0ad003e)) (q (w 0x80c0fe827b1206 0x27143f786250d12 0x4e40a68861109e 0x1e4141824f117a) (w 0x2b600f81b1015a 0x1bb408788cb0fad 0x6c437d82831192 0x14940b84139803e))) (q (q (w 0x7c40f82f109be 0x11f4304413d8a16 0x54c3c18547027a 0x1de428582d704e6) (w 0x108437d816502d6 0x4e4395800f0f2e 0xbc44504151803e 0x20cc40f813d0d12)) (q (w 0x43c243813515c6 0x1e5c2a38421062a 0x1bec28582d7001e 0x207c1788334827b) (w 0xb5c09e88b31066 0x4f621086fb0a16 0x6fc1fb806f0d61 0x2b8c57f881f0d12))))) (q (q (q (q (w 0x43c24381350f7a 0x1de4418819314de 0x4e43958421027a 0x2b40a8801f046e) (w 0x277c06b83348273 0xb5c0b188330afa 0x1bec2838313053a 0x1e0a007c00f0842)) (q (w 0x3e056800f0272 0x1bf2056c4611465 0x96c1f9877905ca 0x3643af86cf08c2) (w 0x334210872b12be 0x334197801f001e 0x118401a401f801e 0x257c06c875f0d9e))) (q (q (w 0x3c06689150e56 0x3c00f8782801f 0x49c22a8436801f 0xf3c2288a1e803f) (w 0x3c0028792806b 0x124c1bd881e81af 0xe640538147015e 0x2be127827a814f)) (q (w 0x3bc236841b0045 0x49e188833c8047 0x13e209ccb2703c1 0x140c25d85b91242) (w 0x1cc158872a827b 0x118451983b682a3 0xc5c3e341638836 0x1c8450085450e7a)))) (q (q (q (w 0x2234519869702c6 0x1c0411b86bb08c2 0x1cb4039872b121e 0x54420d8729149e) (w 0x58e24c897282a3 0x165c1c286411189 0x149c488884102da 0x19c410c892282db)) (q (w 0x212c32d865d0c62 0x112415782a303d6 0x28041c7816d0562 0x1c7c57e8533046e) (w 0x149c391871d02c6 0x58e38c87250656 0x12141cb84151505 0x16141ed826d0872))) (q (q (w 0x1944e8830682db 0xb9450083370a8a 0xc4c11b8527105a 0x9b42428397082a) (w 0x1aec0b6858507b6 0x1c8c0b1832b0562 0x1c740a6815682c7 0x55421c83ab0c56)) (q (w 0x2b9c35d843515fa 0x165415782a303aa 0x16140b1872d0bde 0x149c2d787190e4a) (w 0x5420aac2370656 0x1ca438e87230a0e 0x1354500415782aa 0x12ac3968473112a))))))) (q (q (q (q (q (q (w 0xcac38c87250632 0x58e2108439046e 0xa8c15783e306b2 0x132441685690ade) (w 0x5b619585270756 0x211a0b8c507142d 0x62e1d683511662 0xabc15181630869)) (q (w 0x108c18c872d0b2a 0x62c351807b0d2e 0xcd419f8317029a 0x5c438f8421061e) (w 0x1c940b682e505d2 0x141c1ed84bf0e32 0x14cc2938b110756 0xcac15886bb0656))) (q (q (w 0x1c8c0aa872902ae 0xcac29382370ace 0xb4415181dc82ab 0x152c0ca84ea82af) (w 0xcac392815682c7 0x55425b8163046e 0x5520abc32b055e 0x55c11b832b15ee)) (q (w 0x5b611b8a0082af 0x1c02099c62b0265 0x5c620e890f1076 0x62e38081570b8d) (w 0xba0c7c5eb0b22 0xa8c1a3854d0c56 0xabc21485d10f3e 0x10840c7872d0b2a)))) (q (q (q (w 0x1c6403c81710e3a 0x1eac1a5402f8e4a 0x127c0a380990cce 0x54204cc14d0842) (w 0xd7c2b141518b0a 0x1cf44fe847708ea 0x1e438c82bd0576 0x1c043918237005e)) (q (w 0x17ac43541718b62 0x1c840b8872d031f 0x5c62d8870102ae 0x128424e82f10149) (w 0x16d404c86670a4a 0xd2c27c862b04e2 0x1c6439285450a9a 0x1c8428084bb0922))) (q (q (w 0x1654157870102ae 0x18ac0b0409980f2 0x26456788d508ee 0x294c38c8725055e) (w 0x17d415d82bd0b2a 0x293c39681510e3a 0xae403c842111b2 0x55c39081710a02)) (q (w 0xbe01785b10e02 0xbc38f84170b21 0x266243858c80f3 0x1c7a03cc0790315) (w 0x17ac396802f0132 0xbc38f817f00f2 0x214a017c0790bd6 0x9fa03cc569096a))))) (q (q (q (q (w 0xd5454640998f5a 0x140c32c83530646 0x1c8425d85b905ea 0x106c270870102aa) (w 0x79c445869682a3 0xb7c4bc80350922 0x55628484bb15b2 0x1c740a8841b0135)) (q (w 0xbc39480f7000a 0x26c44686968137 0x75435d84611466 0x106c0a881550e42) (w 0x3dc39580050e3a 0x1ca439687190e4a 0xa6c46a409b805e 0x149c0f68ae71622))) (q (q (w 0x1fe439085950a8a 0xc4c0ad85090e56 0x1c7438c872500e6 0x1cb404d871f028a) (w 0x7f405586a282a3 0x144c49387890376 0x18aa055c70102ca 0x158c0f8828d045a)) (q (w 0xd4c29285430b6a 0x5562ca85af0712 0x55432c80ab09b1 0x1c6439285af144a) (w 0xd4c0a2871d0e02 0x15744f683a70656 0x12ec0c981ab09e6 0x26c38f81510a8a)))) (q (q (q (w 0x26c38f846f0e5a 0x1c7c39081530e42 0x22dc2d5409b8136 0x26a055c415072e) (w 0x26e0a8870102ae 0x2a3a04ec3130139 0x69404d8257020a 0x12442bf8a8e82a3)) (q (w 0x42c04d81a50a12 0xe3c099871c82a7 0xbdc0338219075e 0xa8c2b1856705ca) (w 0x33402082d10236 0x1cac38c8725022e 0x151404c413380e6 0x3f416885630572))) (q (q (w 0x17e439085270266 0x1a8c11481ff0402 0x5ec03e8a950396 0x7c40a881530d2e) (w 0x1cc3958509034a 0xc0c200871e8133 0x1f643fc84730806 0x109413f80fd0342)) (q (w 0x26416181a50a12 0x4ea099c09b0db2 0xeac0e586a3006e 0x158c2b082290476) (w 0x9b416f87210a4e 0xc4c0554037805e 0x1cac0998545006e 0x1424212827f00e6)))))) (q (q (q (q (q (w 0x1b6404c82c3034a 0xde03e800d0136 0xc0c38f88230e39 0x3f44bc815b05be) (w 0x694284842504fe 0x26c36c80990586 0x1a5c0638a2c8277 0x9fc0d086450276)) (q (w 0xb0c0d28509084a 0x31e04d86d90132 0x8a411d84470395 0x149c01b85630322) (w 0x4cc2a280c70e42 0x1cc3958509034a 0x55c38040378132 0x247426b4073806e))) (q (q (w 0x8dc28182f5027a 0xbc01b870104da 0x1ce03987210976 0x55c39085030155) (w 0x3401b87010626 0x1054352403780e6 0x1cc01b83290db2 0xde039809b0932)) (q (w 0x120c390862b00f1 0x70427788f109d6 0x9e40c98289038a 0xabc15c82bd04fe) (w 0x1c9439e8af3164e 0x9b408787230e32 0xcac01783db006e 0x5341eb40738b02)))) (q (q (q (w 0x1cc39682cb0932 0xf6c136810f0af2 0xdc19582b10d76 0x10542034073805e) (w 0x266087849900f3 0x1cb44fe847300f1 0x43c19580730132 0xdc39183db04da)) (q (w 0x7642574073805e 0x110c3958461029a 0xbc394871d028a 0x514221872b0e9a) (w 0x2ae401787290e3a 0x17bc39585950e46 0x1ca438e81450886 0x23c203cc5c5005e))) (q (q (w 0xfec3a6409995ba 0x26c0a6874c8137 0x110c395879f08e6 0x26e0a2802f0e52) (w 0x1e6039803700f1 0xb44106821109dd 0x11843a640ab8a2a 0x1e4396880d0e56)) (q (w 0xfaa063c0730e3a 0x1c8425b896705ca 0x1cac20d80c7143e 0x1c7403c872d101a) (w 0x1e601b872300e6 0x1442063c0cd10b9 0x2242099c33705ea 0xf440858697015a))))) (q (q (q (q (w 0xf34221872b0836 0x1c74017872900f2 0xa24465413b80e6 0x202209ec00d00fa) (w 0x1a5c03b80570512 0xdc01786d9027a 0x1cc38e807907a2 0x4cc19e413d8276)) (q (w 0x160436c82890c36 0x4f420d802f006e 0xf3c1e886970d3e 0xde039871d00f2) (w 0xae404d82cb0e59 0x1a7c01b81a304fe 0xf3c1e885810d2e 0x1cc38e813b00f2))) (q (q (w 0xdc056874c806f 0xf34221872b0836 0x1ca4039871d00f2 0x5341fd402f805e) (w 0xd7410e4037891a 0x1e607489a680e7 0x10ba015c02b01c5 0xaac017409b8012)) (q (w 0x4ce0a580a281c7 0x47a09dc3f10675 0xe54456413d8332 0x54639a802e828b) (w 0x54e3b680d70ebd 0x7a0aac25d036d 0x11743f3401f8902 0x18402b833682af)))) (q (q (q (w 0x41e088810680c3 0x56e3b780050ec1 0x58636180050d81 0x5c602b805504f9) (w 0x42445b813509a5 0x1ef400c417f882a 0x62e20a81110542 0x1d920abc41b02ad)) (q (w 0x26c3b14191891e 0x66615581528137 0x7420d0c4930529 0x81c08f41ab8bda) (w 0x39c08f41b785a6 0x119c2e141bb9466 0x716157863a8383 0x72e1558915005d))) (q (q (w 0x74636080910d85 0x72e0e5881b001d 0x47a09ec1070279 0x1a40df41d9911a) (w 0x47c0d6880883c3 0x96442b413d827a 0x119422a801283cb 0x1b04075892483cf)) (q (w 0x7f6233853a83d7 0xcec27e83750679 0x740ae82da83ff 0x118c22f80130032) (w 0x8061e7836082bb 0x1b0a103c8e911e5 0x6415a421d88da 0x7de0fb89de84db)))))))) (q (q (q (q (q (q (w 0x20a2139c4450b69 0xa561dc83b30d3e 0x1c52009c01306c9 0x1740ff429b92ea) (w 0x10fc46641ff80aa 0x9b2150c94d01e2 0xad6232842308aa 0x4a00ec01d04d9)) (q (w 0x11a400e40138032 0xb9c15a426d88ae 0xb0e21085eb0632 0x67c226835b050d) (w 0xdac4854287890a 0xa5216bc5630ace 0xd450f833f07a2 0x1a9c00e42d985ea))) (q (q (w 0x17b422f81ab0642 0x7434f812685b7 0x14ac0b78982824f 0xb7e527871682df) (w 0x9e413d82c7035d 0xb9e506867d04ae 0xba174c4570c09 0x126c07c42f79146)) (q (w 0xbfe002870681f3 0x15c42b784c510c5 0x484265430f81c2 0x1438441218a56) (w 0x6e00d802e862b 0x108420d82ff0e25 0x3be077802e85ff 0xc662d7829b0556)))) (q (q (q (w 0xcba132c265005d 0xaac38a802f0632 0x21a401743218e2a 0x52409681468647) (w 0x526129802e825b 0xb4415c86d301c5 0xc96430802e84a7 0x94e12982e70556)) (q (w 0x38e129828301c5 0x1d62129c7b905a1 0xba173c78b0012 0xaf41408add054e) (w 0x1f7c3a88a070ad6 0x3da194c9910362 0xca40c880cf819e 0x24437285af05ce))) (q (q (w 0x73a195c3f50012 0x31e14082bf018e 0x31c3aa81f30131 0x94204cc1b1057a) (w 0x1fc0a788ab10f6 0x243a186a9077e 0x13941fc82810122 0x2c9c2d782e70132)) (q (w 0x2443ab88e70db6 0x2fc08c40998012 0x56406687551056 0x1fc0a788ab048e) (w 0x1aa40e88813077e 0xaa41fc856d0b26 0x113c27287af0e86 0x6c404886e50b5e))))) (q (q (q (q (w 0x1b6c59384750012 0x1fe1fa85470fba 0x94c05fc36d11f1 0xaf41538ad3059e) (w 0x264593802f00fe 0x113c17385470656 0x1b9406787570b5e 0x19a203fc0090122)) (q (w 0xaf415d8ad306da 0x15ac19482888133 0x9642c281290132 0x172a04cc7590e5e) (w 0x96407b875703f6 0x4ac40980170ea6 0x2a1c05f84c6818f 0x13ac03f8707046e))) (q (q (w 0x13943d78b270ad2 0x31c07b875711ce 0x1d843a9875904b2 0x2141a680e480ff) (w 0x1b9416382c1048e 0x2fe0958813029e 0x20a067c3bd0479 0x50c00e408381ca)) (q (w 0x28c05f810b063a 0xbc0418095077e 0x20e0958813029e 0x239c567809900fd) (w 0x10543a980f70eae 0x17b43b0875d018e 0x204c0a784af0bd2 0xefc04182590256)))) (q (q (q (w 0xcac144856a80ff 0x3dc3ab84210eba 0x123424387610ea6 0x20c12c807f08e6) (w 0x239c04c8a0680ff 0x31c12c80f70eae 0xbc07284308107 0x21c239834d0106)) (q (w 0x4ac40981c3003a 0x1d842438753029e 0x7f42f6875d091a 0x28e403f8481019e) (w 0x4ac0a7881300fe 0x20e0c1802e80ff 0xba043c179005d 0x99c017409984c6))) (q (q (w 0x2fe3cc802e8147 0xba063c79b005d 0x9a401740cf8506 0x4a6135802e81ef) (w 0xba079c25901e5 0x3a401740eb81d6 0x3c6078802e81d3 0xba095c261005d)) (q (w 0x1eec017414382fa 0x5e6140802e82b3 0xba0bec24f005d 0x61c0174183830a) (w 0x61e12c8288830b 0xba0c4c2590311 0x205401741c3909e 0x7ee475802e839f)))))) (q (q (q (q (q (w 0xba065c0cb005d 0x27ac01741fd92e2 0x91e4ec802e847b 0xba127c6d3005d) (w 0x273c017425193de 0x98e507802e84c3 0xba133c855005d 0x276c01742698f7e)) (q (w 0xa06164802e84d7 0x210a141c90d005d 0xb14017428984b2 0xb1639c802e857f) (w 0x2c2163c64f005d 0x72401740b184b2 0xb264e6802e8393 0xba18ec40f005d))) (q (q (w 0x1fc4017403f807e 0xa6614c802e8653 0xba060c0c1005d 0xf401740c98192) (w 0x29612c80a4807b 0xba062c0c5005d 0x96400a40e581ca 0x2be057802e802b)) (q (w 0xba011c023005d 0x7ac017407980f2 0x966150802e83d7 0x202a017c943005d) (w 0x1d5a013c027004a 0x72150c75d0396 0x2a72195c45908d6 0x158c388828d041e)))) (q (q (q (w 0x7b446a8a2515ce 0x16841c9432f8b2a 0xa8404887648677 0xcf619d800e8543) (w 0x11342aa85d30fc9 0x17a420a82868687 0xd0c143434b8692 0x17a414b8349082a)) (q (w 0xcf43c985e904aa 0x1d431e874884ab 0x18b4230896c850f 0x55c12a85af04b6) (w 0xd0e4b68254867b 0xd362aa89830f01 0x49c27f81c90a21 0xd341d4805300b6))) (q (q (w 0x6407b831102ca 0x8042c0857d052a 0xaac18e83ed0376 0x106c008834308c2) (w 0x1ddc293815708fe 0xb2200cc255067a 0x49e2f580538556 0x6612a841b0032)) (q (w 0x14a0e4c3b305c5 0x954029c5eb0842 0xe3c29987ea85c7 0x149c0b68afd0432) (w 0x18ac4bf87ea863b 0xc7219ec5271622 0xa8c38987470f0e 0x149c00c875d1622))))) (q (q (q (w 0x95417182af0eee 0xb8c389823705a2 0x95620a89c28033 0x1041f786b50f65) (w 0xfc3a4818501e2 0x71615181c48083 0x155418382750bc9 0xc4c20285790816)) (q (w 0x1d2405686cc84eb 0x114c23184d2860f 0xd0e17e876c863b 0x24406b434d8ebe) (w 0xd460b086cc81af 0xaac154821d0ed9 0x1b0c0e0876c843b 0xa2a0e0c2a90556))) (q (q (w 0xacc3c9422d845a 0xf441e780128517 0x15c02a827e8027 0x17c0fc43398672) (w 0x7e6160833900bf 0x1dc02b818704f5 0xaac3c9433980aa 0x1d221abc46d06ab)) (q (w 0x7a456b80ed0672 0x3b62bf82f506ae 0xfac0dd85810671 0x196219cc2f506ae) (w 0x1bc40f4846b08da 0xcc10281890362 0xce4199881709ae 0x76c2f501da))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,1777731),(4,139102516093015),(5,136349576364152),(7,16913473660),(8,163),(9,117112150016204),(10,85771907293237),(11,14765711505),(12,1148543260580544632),(13,15504023604),(14,14631420108),(15,137453652033693),(17,1139536064345776180),(19,382835106726879237),(21,1703885830509474444964259659137030),(23,8117540287063797243956),(26,15369724117),(27,140202028433565),(28,140202162667718),(29,139649050722388),(30,76473007717344430653481012),(31,972894630654926900),(32,41875712471848383456894172899400679476),(41,17114800253),(44,1044953874766004359),(47,109414159106183),(48,972891881876021383),(57,1153061707776245979),(60,9298118361792853803060),(63,1139527264494559316),(64,663550369790238791518822400004),(65,95118829854772),(67,95119098552372),(68,999920078052106385),(69,8707854109071897763973),(70,614084758006465190029912342648),(72,16979255381),(73,668511197038682439720064057350),(76,101167016476724),(77,1139536064412590180),(78,77077581330132535361192086),(79,572017632728301606),(80,113260906021007),(81,828760198978109492),(82,4787215711312213236697871265628213),(83,42374254003334727237896956154400014460),(84,7674566190327542120583),(85,6912786479),(86,118761551274117),(87,101166211055668),(88,139103723774005),(90,1315106069458231300),(91,88255274419400942389723140),(95,828757449729155124),(96,8707894651364148551732),(97,139104932765844),(98,1031422182813761588),(99,104465953898548),(100,574473397570477062181033656372),(101,118208037281844),(103,16711622708),(105,1824004582758588422),(107,8322211925),(113,9187514468989017653288),(114,86321663098932),(115,990910679572783251),(116,117107988783156),(117,86321663090740),(118,74961850384245809294016565),(119,117108525670452),(120,117107988668468),(121,702643465285042229),(122,1153041915627348128),(123,97867541938228),(124,9408771827179080302737),(125,5838807047),(131,14429642884),(134,122060287959175),(137,17114833115),(143,9798992004),(144,60479918325805),(145,66498521056185268395212934),(146,876630),(147,140204444418173),(148,101166076821556),(149,101715899752500),(150,8191210138977971642510),(152,70126110248360382821957830),(153,112710479126663),(154,120411020517526),(156,2576138398512739617968683735171116),(157,574474001664461023261721116808),(158,69823436044559762387517572),(159,101159297933335),(160,65289927187895271509975150),(161,92919806599220),(162,69825901346886),(164,12013690932),(168,138001058529332),(169,138552828133500),(170,1955571067137864933384),(171,14295867540),(172,801733652337729588),(173,1144031967324389497),(174,139103053758670),(175,21441953300487),(176,963886878959804444),(177,56631425884201),(182,68726859538473),(183,56631627259949),(184,104465953792135),(185,127006345150599),(186,9371990951566763212966),(187,10773348927599370608644),(188,12416524340),(190,1466420),(191,118211191521427),(193,125905692565556),(194,125905155432500),(195,136351858360373),(197,14430077063),(198,1026915284316102788),(199,17114800357),(200,1139537163924217958),(204,138552828133429),(205,1324114368627269641),(207,1148557008637190350),(208,9408825870374608806038),(213,16980582619),(215,1035923583082487942),(217,572016533216993321),(219,8117526747124300128390),(221,990910679572783238),(224,1153051261340926005),(225,12349374516),(226,224858517356590),(227,118209849376915),(228,1786065),(229,2040039),(231,12349243444),(232,1139528367697264668),(233,981897982156013608),(234,4686036002956542230557),(235,120960776265888),(236,117108525547652),(237,125908376854676),(238,4649056922773817245740),(240,26391030824967),(241,15503909077),(242,92367365775400),(243,121509860581509),(244,1031445275242373267),(245,7822090597270244720668),(246,68727664918605),(247,102266259734690),(249,69825901404205),(251,1044954974814519429),(252,70125372265986550349971591),(253,124806919127092),(254,11007066164),(255,70126220915314025257164935),(256,986407079945412756),(259,8560329705974465691783),(263,69827176046639),(266,10847149439983603220486),(267,623991905946860888497117528197),(269,116558702551124),(270,995413179687944245),(271,1139528917520195732),(274,1139528367697362984),(275,139654017433743),(278,56630217924649),(286,959367887646335028),(287,1117015317430182008),(288,11879645328),(289,247613700556247612757293187076),(291,959348643239198748),(293,972890232742543493),(294,138549739823144),(295,136901949448244),(296,1026922426577354792),(297,69825364361264),(298,1044962121573073032),(300,8117540287062052216884),(301,125908847075476),(304,140202162454580),(305,6198813155830515793960),(306,101167016345652),(307,125906430828596),(308,118211795263540),(309,7859209280796557885492),(310,139103053717710),(313,563017030879059997),(314,9408879931166081867983),(320,76473819184907197804101684),(321,9297906693159586332724),(323,5030572436185560181224341767266424),(324,85767611654165),(325,1135043453592707101),(327,2515281261345102890347479655743508),(328,6913040431),(329,116011832107030),(330,981900731270578322),(331,1139547059529613432),(332,140204444418100),(333,138549740666920),(334,15503941847),(336,9335088446873300566118),(338,69827377618992),(346,14832746653),(347,14430126287),(351,9408623198495906701364),(352,12819202210),(353,140204443959453),(354,15369314356),(355,1044961022799028276),(356,140754200231988),(358,1153061709319807138),(361,8117526747124300128389),(362,67103352950395507978330182),(363,267426181756996974043675885612),(364,70126147137344930680422536),(365,139104932839637),(366,1117014217918627960),(367,9187523502579437781032),(368,950348591616016516),(369,140204443861112),(371,558512881428783188),(372,140754468692181),(373,1459212463857246212),(374,1459221259950268420),(379,101167016222772),(381,1031443076219510932),(382,1761493),(383,119308286615592),(384,70126110225840185393381574),(387,74961370768893845330395164),(388,1468220762757849094),(389,1468229558850871302),(391,55531981676597),(394,963862687354888232),(396,959359089606893608),(397,8560262142081161560199),(398,1139532216189640866),(399,1035945575865442438),(400,1135044009590587432),(401,136901949571124),(402,16711196724),(403,140202431127709),(404,117110337593396),(405,121510330744989),(407,4686036005156035575874),(413,17114833145),(414,2535563674273300546690661021499436),(417,138552760303702),(419,314474552821487180410968883246),(420,140204712845502),(421,140204712968407),(422,138546787303508),(423,37480722248663321169739820),(424,1117010369560412188),(426,138555109081141),(431,37782953658532082238308398),(433,2751774737),(441,136354408792184),(444,139103657238630),(447,9408807865323961450646),(451,963856087936049173),(462,756690505009790997),(463,1035950524204638342),(464,3557064723),(474,981899629007347752),(477,8191327264456804515943),(482,139654017433791),(484,1144032512986611838),(492,2535603288052584532427574646292558),(494,69827176529967),(499,17114325164),(531,9408965503957450621078),(537,1459212463857246217),(538,69827377799260),(542,7248404528),(549,1567320846287667228),(550,140204713033943),(551,558512880086581315),(557,11275468849),(573,56631627382820),(580,1819524075559977004),(591,999917878290677917),(593,1116971880478482468),(594,122060287877277),(604,876585),(606,15436906723),(614,50583239294995),(615,68726255288356),(617,981902929958592674),(618,21104030009140724628202379155176013868),(621,139104932782237),(625,1819524075560017961),(626,69825901150270),(627,32040297616812779986280454),(634,828744803331924062),(635,6198664521646495924264),(650,56629546967087),(651,1153040266158514336),(653,140754603188439),(655,1819524075560099884),(663,136349911810101),(664,12027772588649064611918),(670,2751627269),(671,138554371768492),(672,139104932896981),(676,56631627538511),(685,7382368301),(709,8523710511),(717,6308945939),(721,1062977070777933923),(728,2039977),(733,1031448570488528965),(741,69826236964909),(751,1153061709319626942),(760,1751936540138848260),(761,8191210140627708854419),(763,1787965337157812228),(765,1751958533056086060),(766,1823994134176776196),(767,3318039),(768,1842008532686258180),(770,140754468700379),(771,3318025),(773,314468808837257363755238744070),(774,3318029),(775,3318031),(776,56631425687559),(778,3173137230899041058820),(779,80274080784516),(780,222109872504885),(781,7342632901535245418628),(783,3252517),(784,10134134837),(786,138548599619708),(788,3252519),(789,2535563671855448907461402672087084),(792,1769972931565568044),(794,1783483730447679532),(796,1819512527466643500),(797,1842030525603495980),(803,37480611379034499618013212),(804,5704687638),(809,3252549),(810,3318085),(812,9298203974172413624516),(814,3252551),(815,3318087),(817,14942340130748496445506),(821,3318097),(822,139102651064468),(828,9408668237791386419350),(830,756685010740740136),(831,12818128913),(834,1153060609606852781),(863,486444288650321940),(875,125908847091925),(878,1031448572636463213),(879,1459226208289464324),(880,1139527814585942150),(881,88859811093664354722414601),(888,9150242661430939549736),(891,1139529467276009619),(894,463926291520200745),(928,67627347927078),(929,507921),(932,1116972980930379896),(936,69825901346854),(941,56631426015279),(948,5369102381),(964,2751758353),(968,9335115471763895337054),(974,3557105669),(975,69827377741886),(976,55529900974121),(986,1130524467246309524),(990,14430101654),(997,140200081932438),(998,140200082030742),(999,69825901322327),(1002,1040450275608510614),(1010,17114833116),(1017,968383332164452484),(1018,1564720),(1030,17114833109),(1031,104465954029703),(1033,139103052660764),(1035,1044961022799683748),(1040,32040223973969267557703684),(1042,139102919516317),(1047,32946955232168386186657838),(1048,454892702644117542),(1050,1476534279),(1051,69827377856604),(1052,140754200363221),(1053,507945),(1055,1237129),(1060,1237012),(1062,6493974569610130817105),(1073,46732801359908),(1075,56627600588807),(1077,17181909221),(1080,17114833053),(1082,140204713033950),(1083,117658214178902),(1085,1220630),(1087,136904768659640),(1092,138548935098421),(1093,137454121820307),(1094,14295474323),(1099,1153042465383121053),(1100,68725584339012),(1101,120960709165216),(1103,15905701936),(1107,1328606425530335248),(1110,69827176489054),(1112,139104932765880),(1115,118761685827731),(1120,126454307012661),(1130,69827377872990),(1133,127005942497455),(1136,38387970029220499305283625),(1137,140752254075087),(1138,92369446150184),(1142,1148536666665304214),(1143,15503335559),(1146,1148536666665402518),(1148,69826236964912),(1149,1148555358832025663),(1150,8117310574342186369157),(1151,56631627399206),(1152,139104060407931),(1154,1126026365982359730),(1156,138553901416550),(1164,2150190453584585897409895756611588),(1165,1153061709319749822),(1167,91812442480676),(1174,138001461330070),(1175,8523218991),(1177,4501460462632102674469),(1178,130307430523052),(1179,8523210793),(1182,5839044627),(1184,122060287959250),(1189,1139529467276443853),(1191,8523669571),(1192,69825901404230),(1196,222108462784558),(1200,968383331761438748),(1204,16913301571),(1206,136349911851128),(1209,127008492937429),(1210,92369446740008),(1211,7181475876),(1214,1135025313731870844),(1216,5704589317),(1217,59380540940324),(1219,1837514832556367876),(1220,1459212464192790532),(1221,55531578957860),(1224,8523595835),(1227,56631627014151),(1231,50583239319571),(1233,55528558764037),(1237,118210252128422),(1246,981902380337037398),(1248,67103352950408152362049574),(1253,140202162454706),(1267,972890232742617221),(1272,139104060408019),(1273,1468220762757849127),(1278,69827377815646),(1280,68726859538480),(1281,1139529467276329108),(1290,2089213),(1293,136904768676024),(1294,136904567349432),(1295,125908847075538),(1296,140754468831445),(1298,69827377872958),(1301,5704802357),(1306,7248584771),(1307,999920078052524177),(1311,1031443076219551892),(1312,55529833930793),(1320,140754200338648),(1332,118761685901447),(1335,1761415),(1337,2751627281),(1338,46731995881489),(1345,999920078052524189),(1346,999917878492373149),(1347,7382630441),(1355,140200082030758),(1356,1139529467276443844),(1363,17114800312),(1365,122060220809414),(1368,125908511531156),(1375,15906668685),(1385,2576128491667288936085707345477676),(1387,1022438075987951764),(1390,32038674249289998237229062),(1393,122060287959187),(1394,116558701961237),(1395,69827176529999),(1397,8117540287063663362181),(1401,69827377815614),(1404,46732801130504),(1406,7248412713),(1414,122060287959238),(1416,68726725238869),(1420,105011884302439),(1421,116004651442196),(1424,454917444138770437),(1427,8523726907)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2753263 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6fa0c4c4d103f9 0x8dc0c484df02ca 0x11b432c81590e26 0xbd40f4814908d6) (w 0xccc07680ef00ca 0xcc0fc87488293 0x15fc0c484df0306 0x44235846d0cb2)) (q (w 0xccc07680ef05ea 0x1bc20acc1490662 0xb1c03a81650946 0x56456b80c9102e) (w 0xbd400883330292 0xfca064c0ed01de 0x3b407780c908c2 0xac43c940c985ea))) (q (q (w 0x5f433f827e81db 0x1d402a80570d5e 0xc407986f1023e 0x1fd413f40318192) (w 0x3da02ac05500ae 0x15408f40578566 0x1abc11c80570066 0x14341968713050e)) (q (w 0x1e4c2c0857d0cb2 0xc417d8a03147e 0x106c06486cd05ea 0xa2a018c0350392) (w 0x32436683d11532 0x106c17a8031007e 0x9a4074811e8063 0xc4402040339562)))) (q (q (q (w 0x72419b845f05ba 0x106c01882f5006a 0x9642c0861a8083 0x10401f8337143e) (w 0x4420d80350392 0x3b201fc03105ea 0x1b3426e80130a72 0x3bc095826b0622)) (q (w 0x287c12d83370afa 0x10420d80350392 0xc417a8011007e 0x29429c8354807f) (w 0xc4415483068083 0x15f41e880410026 0x143419b803f143e 0xd40e4841b067e))) (q (q (w 0x1b32018c2f50062 0xc4230845f0516 0x1ec08f4031807e 0x15606b84f68083) (w 0x15e17e870912ea 0xb9426782f50e15 0xc640fe83f302ca 0x12aa02ac0550556)) (q (w 0x118402a407b8392 0x106c17e870900ae 0x15e04180f680ab 0x53401782950955) (w 0xaac100846101ce 0x107436a83190536 0xbe2d780550e26 0x72c25480730391))))) (q (q (q (q (w 0x20e0e484a880e7 0x1c4c01782db001d 0x2bac170402f80aa 0x544a5839f07a2) (w 0x1b54471814d03a6 0x12cc01782fd0396 0x154389841f0bda 0x33c17481c908be)) (q (w 0x1c4c45885ed0186 0x154389832100aa 0x2b74153817c802b 0x84c15c80511356) (w 0x26442ea81450326 0xbe2a3870f0ea2 0x1c1c06b80558e12 0x14456e40c9802a))) (q (q (w 0x3b6119855a80a3 0x7f2064c9fd0191 0x19f413180f3830a 0x121420a84a4828b) (w 0x32438b87e50536 0x62c57181448293 0xa6c24282ab082a 0x1c5c0a487e50e2a)) (q (w 0x63c38941458192 0x1c5c0a28709000a 0x32600a87070192 0x1c4a0a2c4870e11) (w 0x5438381cb062a 0x19f4178817e8293 0x7240fb8207066a 0x12ec36a829d082a)))) (q (q (q (w 0x5240acc3130a06 0x992064c0c90e1a 0x151c16a4149819a 0xae423983ba82ff) (w 0x3242a38af3082a 0x5fa0c1c1590e1a 0x15e420a84050606 0x27cc3a0417f8b82)) (q (w 0x18c42e884e50cb6 0x162c2e582cf071a 0x5fc29288f90ac2 0xfd4239870f164e) (w 0x8343a0417f8a8e 0x5fc0644189841e 0x60c38a81590e1a 0x159447d82d082ff))) (q (q (w 0x60e1d583b508b6 0xf629c80a50079 0x134c01e8a850535 0x60c17c857d061a) (w 0x1c5c2bc83d30daa 0xf6064847302fe 0xf4205883f066d 0x32423982f90306)) (q (w 0x5fc1e985790e2e 0xf408682e0807b 0x32423986d507aa 0x105406484731282) (w 0x543838315007b 0x1a8411d80e2814b 0x38e0e584210112 0x1c4c38380d708e6)))))) (q (q (q (q (q (w 0xf43848015014a 0xf4112829b0192 0x424206403d802a 0x3cc33e40a587aa) (w 0x2082064c1e515c6 0xf7c1f0836901be 0x72c456870c81e7 0xbfc28582df0b2a)) (q (w 0x1c1c06b80050e26 0xf0c1ec417f802a 0xf421c84bf01ae 0x11dc23a80d70b2a) (w 0xbfc28582df02fe 0x5438380050e26 0x1c3420a83ba82ff 0xae40bf870902b2))) (q (q (w 0x151c51288d508e6 0x5fc38481590e1a 0x74c42487bc8307 0x119c2318453073a) (w 0x5438381830e2a 0x60e0bf8709007a 0x43414d82630191 0xd2c38a8415090a)) (q (w 0x1c240ac81830e2e 0x119c12640c982fe 0x32447280c9007a 0xb0c0978018807b) (w 0x9d409885110b0a 0x119422a82b509a6 0x105401e80150daa 0x121420a8a83090a)))) (q (q (q (w 0x1c5429385668033 0xefc0e4845b0226 0xf438580190756 0x9d428883008033) (w 0xc341a9803d002a 0x119c21a87148193 0x43601e870b0872 0x1224331854d065d)) (q (w 0x1c2c29387030e1e 0x121c044845b007a 0x10d41578b110882 0x149c20a80150e0e) (w 0x6438b803d0e16 0x6438b810d0e2a 0x116c1d58252821b 0x53423980890956))) (q (q (w 0x4c60e4889a8113 0x22402a870d053a 0x10540868467029a 0x661fa80190e2e) (w 0xb0c2f5812f00e5 0x10e4071405585c6 0x15438b85950b6a 0xbfc002871308e6)) (q (w 0x35c01e870b0a4e 0x5438380190e12 0x1ce4fe80d680ab 0x15403981270e2d) (w 0x1c4c0e5870d01ae 0xbfc00a8707000a 0xa6a00cc0190e12 0x6400a87070122))))) (q (q (q (q (w 0x10d4029871680ab 0x1c1c01e870b088a 0x14e00c86b9002a 0x2c32039c0550289) (w 0x72403984a9063a 0x14c38a85ed0356 0x15438484190daa 0x151c1c8813880a7)) (q (w 0xbc0f9829112a2 0xf4385870f096e 0x1c32017c0550e12 0xbc07e83c10faa) (w 0x1c1c1ce811707c2 0x1c2420a8019002a 0x6414d403d80aa 0x1c241cd80c880e7))) (q (q (w 0x12a2029c05300aa 0x44c02981c902ba 0x1214039844d0bd2 0x1c2420a803d0e2e) (w 0x44c041403d80aa 0x14e20a84850bd2 0x102c07e839d022d 0x1054017870d0626)) (q (w 0x111438a80530e2e 0x6435c80150e0e 0x154384803d0872 0x5602a8709090e) (w 0x261a00cc45302b9 0x24d42df402f8c02 0x17f4271403d8b7a 0xaf456940558f3a)))) (q (q (q (w 0x2bcc4fe81ed164e 0x1ce2ca82af0a8e 0x1dba041c2c50029 0xe2044c7610122) (w 0x16c400a40398626 0x32633186188123 0x149435f886b0ec5 0x17b400a80e10382)) (q (w 0x150435f876281c7 0x1d4c06180cd002a 0x14940e040c381c6 0x30e2f680c301c7) (w 0x30c2f684210591 0x436082811e8187 0x1c6081800300e1 0x52061c5b10185))) (q (q (w 0xdb41a74113839a 0x20c40cd81be824f 0x1b8c0df412f82d6 0x10b41c089bc8273) (w 0x246c2ef85bd0b7e 0x106c05641458b42 0x1b0c0048160815b 0x57606b844e82b3)) (q (w 0x7aa0b0c0d705cd 0x644150417f848e 0x62e20d85168307 0x35a0c7c49504e9) (w 0x17a4166419b8562 0x6de0a581b68357 0x6220dfc01105b1 0x41c09e41898422))))))) (q (q (q (q (q (q (w 0x9e06f8026827b 0x5206fc17b0029 0x143c00a4087810e 0x706282801482f7) (w 0x520e6c50d0029 0xa1400a41d38a12 0x1de03b801483cb 0x520a1c1430029)) (q (w 0x67400a417982f2 0x69e0d38014833b 0x520d2c1a50029 0x1f400a41818302) (w 0x560d1801480fb 0x6320d1c1b1035d 0x6c4120418d8362 0x7a60d88510835f))) (q (q (w 0x1520c3c1b1030d 0x9412f41b181f6 0x90a0f5c0dd0232 0xdbc17641ed8ae6) (w 0x2741e241f987c6 0x25f4052827f074a 0x13ec2bf84fd023e 0xf12052c1530626)) (q (w 0x54c4d58aab092e 0x9bc06f811283fb 0x27603e809d07ce 0x9dc07e864902f1) (w 0x1d7c0fe809d04fe 0x13ec2be857f09fa 0x27605281530626 0x2964cb804715f1)))) (q (q (q (w 0x15a06fc015023d 0x17f202bc57b01d6 0x85a089c0d3099a 0x1d4a0c0c18105f2) (w 0x2540d141fd890e 0x2c40048182812b 0x268c017418387ea 0x1240278118805f)) (q (w 0xc5c0d384fc8093 0x74c189813a809f 0x11cc0c989c08277 0x43c2a384f50282) (w 0x95c06f4141819e 0xff206fc7cd0f96 0x2520d3c3ff0722 0x122c00e4095812e))) (q (q (w 0x11440e4409781ea 0x3d620d84b1095a 0x109a100c0870385 0x44405742058932) (w 0x802057c179002a 0x20c01e411182f2 0x98201ec5a10222 0x7d43b4420182f2)) (q (w 0x81e176889883eb 0x6861bf81a10039 0x2c6a106c5e90a35 0x119c15b84390512) (w 0x6820cfc19f00a6 0x534165810f093e 0xaac4448415090a 0x204c029419f833e))))) (q (q (q (q (w 0x67c15582a90ebe 0xaac50a815280a7 0x602029c053033f 0x14c1004181839a) (w 0x3f40a481168343 0x5e40be81110cf2 0x68400286e900a6 0x10ec2d982d68293)) (q (w 0xf62f4803c8343 0x67408f80bf057d 0x1f3413b805d020a 0x14c0be81790596) (w 0x1d7a02ec1490dca 0x14c02e803d0436 0x7fc170403d8292 0xe447681f707aa))) (q (q (w 0x67c20a829d0626 0xe6008803d03a6 0x14e03b807d023d 0x5e402ec1a5152d) (w 0xe601c803d02fa 0x158c2b082291099 0x1de0f4833e807b 0x51c49680950141)) (q (w 0x286087820506fe 0x28206ac0d50999 0x88c0d140a18596 0x17e02f85e504fe) (w 0x834444814d0141 0x5261558039090a 0x21d42a280e30ac5 0x67a071c5e9046e)))) (q (q (q (w 0x16043e641498292 0x12643108313081a 0x161401c81870292 0x123407181988293) (w 0x38e0a48039000a 0x2c420a4c43d0761 0x3da0ccc8990b76 0xe20cec0eb11fa)) (q (w 0x23b2050c4850142 0x28420a8313021e 0x23b42bc805e8143 0x45c07e848511ea) (w 0xd2436780db02fa 0x105411b82d10572 0xe407180a1029a 0x7742a583ba80bf))) (q (q (w 0xa8c15789090572 0xfd4092823705a2 0x17140a6805f0b5e 0xe420a80a1090a) (w 0x194125810680bf 0x102c00e80fd0236 0x17c189829d031e 0x188a02fc415090a)) (q (w 0x16cc03481770226 0x5b42b181bd0372 0xabc0ee82190426 0x512050c28d046e) (w 0x260405081530bd2 0x1ccc2e282d10572 0xe400282370ece 0x6202fc05f01c6)))))) (q (q (q (q (q (w 0xb4415c87e50bbe 0x17c3af82370bd2 0x28615580198072 0x31404280a902fd) (w 0x1bc3aa83ab0d52 0x6f40b68a8700ca 0x82c1098219057e 0xabc15181dd029a)) (q (w 0x8dc15886c105a2 0x643ac80110b8a 0x28402f817d0072 0xe617683e28033) (w 0x286a02fc2fd0031 0x20c2042c17b03ca 0x8dc14f816f1232 0x2a6155800e8143))) (q (q (w 0x121c0a6882500f5 0x38e2a784d480f7 0x72083c1350261 0x4d620a87bd026a) (w 0x7ba03ec07d0301 0x4437041458022 0x606008828082db 0xafa0c7c0110581)) (q (w 0x440d5419f8022 0x79600887f28357 0x72008c0110275 0x119c03d401f803e) (w 0x1ee1aa852f082a 0xeac5434085810a 0x10642f68a508277 0xde446041ef8152)))) (q (q (q (w 0xaa426d86c483ef 0x40c08c41ff80f6 0x1bf4050802d00da 0x18c430983a11482) (w 0x5bc4188195032e 0x7dc0ff816b053e 0x8dc1fa81250396 0x2a403d808503de)) (q (w 0x2540a3402d80f6 0x11dc456406d84e2 0x216182895080f7 0x2143c387470191) (w 0x1e5414b80310eee 0x28da042c02d0ed6 0x25635783bf06e6 0x13ac168816b0c15))) (q (q (w 0x5bc25b823b1306 0x6ec02180950a8e 0xaa4366846d0836 0x2141b38529053e) (w 0xa5c01887770f0e 0x1dac05887810f2a 0x1e043e78793005a 0x1dac3ca87930162)) (q (w 0x6da018c2ab005a 0x72401b408591de 0x28540184037864e 0x6940e084f88063) (w 0xc41aa40958976 0x28603585fc8063 0x232054c0ad03b1 0x5ec41c408d856a))))) (q (q (q (q (w 0x32600781d10bda 0x28840b585251305 0x10740648a510d8a 0xb400781d10bda) (w 0xaa401881cb0d8e 0x30c3b6402d8556 0x3262cc86628187 0x108430281c9112d)) (q (w 0x3c2f6802d08ce 0x43406f402d8062 0xb6155802c8063 0xc606f810b0061) (w 0x37e19a8059063d 0x1b0a086c1910f05 0x1aa20b7c6cf0012 0x1cba03fc6c100fe))) (q (q (w 0x144275417b9456 0x243cb405189d2 0x203a0adc3f502b6 0x17c3b24191835a) (w 0x17c3b641978f0a 0x62449741ad8f2e 0x6de03f834c8313 0x1e3a0ddc2fd15c9)) (q (w 0x1d3a0e0c76700be 0x159a0e8c73300be 0x1b1a0a4c34f0292 0x15d20ecc78306f2) (w 0x11408e41ef8986 0x7be0f7825e83ef 0x1d820fbc1f7022d 0x7fe3b786d1043e)))) (q (q (q (w 0x45c08e81f700e1 0xa740e4825480e3 0x25604a876303a6 0x112c1d7842b0cc5) (w 0x15d40f7830f0ace 0x2f405c85cd0b92 0x40c11d87430492 0x17fc30382a900e2)) (q (w 0x2540fb81170a9a 0xaa40ec811d00ca 0x69427e40958a8a 0x2a205cc1d30626) (w 0x80636186ab11de 0x32205cc0b90ea6 0x2dc29481ef075a 0x92405e85630aca))) (q (q (w 0x1c4081823b00d6 0x47408b85ff0c0e 0x802035c61f03ee 0x1aa064c1b712e6) (w 0x18e431a867b012a 0x202035c29f0c76 0x8ec033811b0096 0x18342fe80b90097)) (q (w 0x38415481d90c32 0x19e03580dd01a2 0x1754167889f0f21 0x3240db847308be) (w 0x17f40258545069a 0x151459386390c1a 0x38406e80d100ce 0x12e15481d900d6)))))))) (q (q (q (q (q (q (q (w 0x181c0ee874300e1 0xa7c033c6390bfe 0x21c4361406b8096 0x384038c1ff00be) (w 0x6b4154806b019a 0x24ba025c02d0096 0x354409406b845e 0x170401284390c2a)) (q (w 0x158c122852504be 0xae410c892d04fe 0x4740fb82d101fa 0x694154822f022e) (w 0x1c2012c02d035a 0x9406680e101b2 0x12c0358197035a 0xbf43ab4025805a))) (q (q (w 0x494012404b821a 0x14c008872e804b 0x1ccc18988b71456 0x1e012873b000e) (w 0xc5c027822700c5 0x5340eb862500a6 0x1184056888d0152 0x106c154816f034a)) (q (w 0x4340e981530b8a 0x5ba008c02d07ea 0x443cb82a9006e 0x1c1fa818302a6) (w 0x63c4d54007805a 0x1e15380068023 0x6da012c04d02a9 0x43c09a404d87ea)))) (q (q (q (w 0x22dc09e89e7009f 0x7dc2fb4063882a 0xd041a2828f078e 0x4bc09c814902d2) (w 0x18e431a866b0c52 0x494154823700d6 0x134035c29f14e6 0x5ec1fa82a914e6)) (q (w 0x9402a407185fa 0x13403782350236 0xaa403880e101a2 0x49400382fd02f6) (w 0x18c359402587ea 0x78c3b080e114e6 0x940cb8313030e 0xb402f80070b0a))) (q (q (w 0x1aa012c2a707ea 0x1aaa026c0e1054e 0x39c08f8a7311de 0x1b0c05684670836) (w 0x34402a40638552 0x39c08f804300c6 0x1b0c233841b015a 0x15639987670552)) (q (w 0x1c02a804d0ea5 0x9408680b10e66 0x214355404d805a 0xaa410e806f0d86) (w 0xb43b78019023a 0x2143c486aa80ab 0x15410e825d070e 0x2c4016876f0032))))) (q (q (q (q (w 0x940868007009a 0x19fc358404d805a 0x5bc05488ef0322 0x1c2c282a9030e) (w 0x940268153021a 0x5840924007805a 0x1360b08766804b 0x218a02ac0190111)) (q (w 0x18e07081ed016a 0x195408980bd03f1 0x18c30e86230be2 0x29447f406381c2) (w 0x27a035c0e10092 0x1c62a98195057a 0x14410a85510611 0x40c0f585710103))) (q (q (w 0x197c2ff80030002 0xa7c31886270c72 0x57c2764003824a 0x9242fe80490c22) (w 0x187400180b70ae2 0xa7c09286390bf6 0x197c0404003854e 0x20631886270c72)) (q (w 0x41a042c3f50005 0x25620a810f029a 0x334409866d0d82 0x23fa042c2a9010a) (w 0x265c0248119008e 0x49414f82a70102 0x132a023c4b707ea 0x97432a847b0dbe)))) (q (q (q (w 0x6ea024c4b712b2 0x2140238813012a 0x1a02023c0070552 0xe4429884790cba) (w 0x17542b4859909d2 0x2162a982bd0ba2 0x1ac040c2a70101 0xe14f8003096e)) (q (w 0x494042804701c2 0x6fa023c00707ea 0x20204ac41b039a 0x2543b184b7053e) (w 0x2b4029811f0086 0x1b0c409841b0dee 0xb402682a90ea6 0x7dc07f80a08103))) (q (q (w 0x20d204ac117023a 0x37406885fd0202 0xaa403f8959012a 0xb402680810012) (w 0x214001407f8312 0x1fc002800381c2 0x1c0168047009a 0x9c0228062808f)) (q (w 0x9e0708117023a 0x28ac39982fd0e5d 0x4c2022c02d02ba 0xbf4360814d104a) (w 0x522031c2a91026 0x151c47c856506da 0x18e4335807f846e 0x384539829f054e)))))) (q (q (q (q (q (w 0xb4038802500c6 0x1ac1d085fc8103 0x1ae0b584b71642 0xa7c15386390102) (w 0x94038804500c6 0x4fc1684063805a 0x1bc11a8115037a 0xa7c31c866b00fe)) (q (w 0xb40388025054e 0x96c0d8875280df 0x26c03780cd01a2 0x94154815908ce) (w 0x18e0168063008a 0x260c1b88237005d 0x5ac37e88670742 0x1fa017c04500c6))) (q (q (w 0x29cc31c866b00d6 0xbc070829f054e 0x11c0c38071004a 0xb400380450b0a) (w 0x17c17e8760804b 0x117c3f2876e805f 0xb401780550012 0xa9c1488066805f)) (q (w 0x35c0e08045004e 0xbc070802d053e 0x119c00b86b2804f 0x6404486d114e6) (w 0xf6c07082a9004e 0xb40038025005e 0x3d40c58096802f 0x960a685ef0836)))) (q (q (q (w 0x17142c282a90d9e 0x9e00b875f005a 0x35c3c5874b0005 0x43c54281348007) (w 0x222435883bf090e 0x54c20a800314e6 0x1c01383db01c2 0x185c0534003802e)) (q (w 0x8a435880210296 0x18e416887430bfa 0x6444682cb03ba 0x1d2c15486cf0f2e) (w 0x7dc153829f0f16 0x6b408b80ff01fa 0x7342d14021805a 0xb443bc85250eb6))) (q (q (w 0x152c11782910ac6 0x22340298021004f 0xaa436787970032 0xa7c31c4021805a) (w 0x1f408f80430bfa 0x1243c5874b0ef2 0x374066878b01ae 0x84153802701a2)) (q (w 0x6415486cf111a 0x5c00181ad0f2e 0x47a010c02d000e 0xcac00e82d30266) (w 0x1ac407e814b01f2 0x22341938a73022e 0x2562013c02d0032 0x9740dc402f8f16))))) (q (q (q (q (w 0x17f401781950456 0x3ec3ce802701a2 0x1e5c3a582cb1112 0xc0d680070042) (w 0x1b0a001c017005a 0x1d82003c6d100be 0xaac00140178032 0x1ed4009801e8007)) (q (w 0x118420d815703ae 0x127c09a4013829a 0x10540a6801f821e 0x86360875303fa) (w 0x8417e80250d85 0x962e285af0b0a 0x1b72013c5f3023d 0x64c141402d82ca))) (q (q (w 0x5940c281b90c4a 0xc041402f8006 0x18403c80f68087 0x5f407e8283005e) (w 0xcda017c00305ea 0x3340328a3f0526 0x238401781170236 0xd420d81c9046e)) (q (w 0x6c086804305ea 0x1d2c25f834307ea 0xfa407b402f8006 0x9b201ac0030b82) (w 0x1b5c019841114d2 0x158a019c003005e 0x152c25a81b9005a 0xb60ee81630426)))) (q (q (q (w 0x27c4022c52511f1 0x1dba023c237143e 0x6c08680470356 0x24021803308be) (w 0xc01f8003005e 0xc067887e8013 0xaa004c0090a16 0x3bc0ed402b8006)) (q (w 0xbf4361402f8006 0xce01780090562 0xa8c03982f50059 0xac416886bd0d8e) (w 0x6c15784b9046e 0xbc00180090086 0x35c06140098066 0xbe03a8040805b))) (q (q (w 0x28a019c0030131 0xc05f403f8006 0x11e00180c68083 0x3da024c00304c9) (w 0xc09440538006 0x17e00180ee80ab 0x3c2030c00301d1 0xc09540638006)) (q (w 0x1ae001817c80cf 0x612037c00302ed 0xc0e140718006 0x1e6001832280eb) (w 0xc9203ec003039d 0xc0fd407f8006 0x20e00180ca8103 0x191a042c00302a1))))))) (q (q (q (q (q (q (w 0xc11e40898006 0x25e001824e812b 0xbda04cc00304a1 0xc130409f8006) (w 0x28e00182668143 0x67a052c0030301 0xc16440a78006 0x2b600183288153)) (q (w 0x302058c0030531 0xc06240b58006 0x6e001801a816f 0x5fa011c0030045) (w 0xc06740b98006 0x2fe00180e4817b 0x50a060c00301d5 0xc0bc40c38006))) (q (q (w 0x21e0018086818b 0x502063c0030221 0xc05740c98006 0x15e0018056815f) (w 0x1e4a001c0030339 0xb414b40cb801e 0x5c3ae40cf82a6 0x1dac00c876e802f)) (q (w 0x16d43e7835e81a3 0xaf415d82af0c56 0x165403d823705a2 0x1b60a7806c80f7) (w 0x159447c80ed024d 0x8dc25f8937164e 0x5c06ac5470086 0x36600d80090eae)))) (q (q (q (w 0x36406ec0bd1439 0x86158802081b3 0x36606c800907ea 0x14e42be80b503c9) (w 0x13c203840b15c6 0x2d6243810f082a 0x38600d80d50f06 0x3841fa80b50359)) (q (w 0xd2434283e6816b 0x1e4c3ca85a10bd2 0xe205ac0e1016a 0x17f408983c70882) (w 0x4e44a784bf01a6 0x194c037823703c2 0x18d431c861f0c52 0xabc15189371302))) (q (q (w 0x3641fa8125097e 0x66407940398086 0xe2c2b784b502ca 0x14540b1822d0372) (w 0xa8c0ee81a1032a 0x744157823705a2 0x6c25f8039032e 0x2d41fa81250086)) (q (w 0x6c036403981b2 0xd8c357406d8086 0x9e40c9848700da 0xb4415c810f1356) (w 0xe4021806b046e 0x16c09680b68073 0x6c03581a3014e 0x304029405b8086))))) (q (q (q (q (w 0x37401c406d80e2 0x1be051818e8073 0x2400b80050f29 0x2f4037807880e3) (w 0x1b6035806c80df 0x14b41af8981040d 0x147c19782a50caa 0x35415782a3057a)) (q (w 0x1d9406882d10a8e 0x12fc3a981250e66 0x8dc01c801b0012 0x1cc06a40398086) (w 0x1d643978757002e 0x2601c801b0012 0x1e1c3a3807b01ad 0xe400480050f02))) (q (q (w 0x16a00dc0430036 0x1ac13f81470442 0x1b400540438596 0x1c4246814d0086) (w 0xe400480050036 0x2406b800512da 0x1fc08f40098072 0x1bc085801b820a)) (q (w 0x27c08f40098012 0x18c08f4039815a 0x2bc03e804380c2 0x30c01f405b818a) (w 0x5401c403f80c6 0x1ac063818f04fa 0x1040c74039818a 0x43c0418279023e)))) (q (q (q (w 0x10605780c500d6 0x8c40b3891f0021 0xf8a008c06b03e2 0x45c1e380bb1266) (w 0x6e403480d30bee 0x2cc0174061837a 0x2afc31c803d0bfa 0x15a42e081210a4a)) (q (w 0x322017c0090b26 0x54407403d8832 0x26c3bc4063818a 0x1b12036c0090eee) (w 0x264158806b012a 0x1c604a86cc80df 0xf2c49e81a70615 0x4a03dc0fb01fe))) (q (q (w 0x694482401380be 0xf5408481c7014a 0x2bc063809f023e 0x1f6004806b018a) (w 0x5b2010c2fd0041 0x105400f407f8086 0xe200fc14d090e 0x1c201cc03f0016)) (q (w 0x30c00540718562 0x18c05f8055008e 0x17dc015853c808f 0x18d4273866100f6) (w 0x632015c0fb0c76 0x4dc00180530406 0x17f2001c00900be 0x17e08080ff1302)))))) (q (q (q (q (q (w 0x46c08b806901a5 0x6940e9809c80c7 0x7cc593805080d3 0x1462a384b70522) (w 0x1de402880690f05 0x494057805b00fa 0xbcc03b405b8012 0x102c1dc811f0626)) (q (w 0x10540278a6f15c6 0x194004810f090e 0xae44d58193037a 0x1ac02d823705a2) (w 0xac402086c4809f 0x18ac012405b8012 0x75421a8ae70b16 0x25a4157805b0a4e))) (q (q (w 0x16542d781250546 0x1b12012c009009e 0x494010833d003e 0xa8c15882af054a) (w 0x16bc4b48937046e 0x860048025009e 0x96158801f0d99 0x2a2010c04f0042)) (q (w 0x13e20b800f0bda 0x102a01ec03d0041 0x43c00f82b112c2 0x105c027803d090e) (w 0x21ec024401f8042 0x694010c27b01fa 0x1d8c0288765007b 0x314035801f0ece)))) (q (q (q (w 0x197c298404f8012 0x15940f9838b0a3e 0x1d9c2a384b709d2 0x8dc00f876305a2) (w 0xba02dc009009e 0x53c21c80610b92 0x1aac081899f036a 0x4e408b811d03ee)) (q (w 0x17fc31380db14ea 0x147c31886350112 0x268c49b87670e66 0x5cc03f87530576) (w 0xb4415c805b0eca 0x1d8c03582370eda 0xbe004804f003e 0x4e421e8369114d))) (q (q (w 0x14ac3d081f50f12 0x24dc02d802f02ce 0x7c3b1804f046e 0xc3a9402f8012) (w 0x21dc21c80e3029a 0x1d9c399832f106e 0x149c15182af00d6 0xbc027801f0ec6)) (q (w 0x20bc0d940038012 0x1442a487cf164e 0x1b40b0815d0522 0xc1fa85470b0a) (w 0x1ac062803c803f 0xc1fa801f021a 0x195c4c487a0803f 0x166c2fb86010c6a))))) (q (q (q (q (w 0x1457e85630b9a 0xa3449b816102ba 0x8dc16880fb1346 0x161400183f500da) (w 0x166c2fe402f803e 0x14ac294851f15a6 0xa344d180fb005e 0x57449b823705a2)) (q (w 0xc1fa806d02c2 0x1d5200fc01f0b0a 0x7c001800500de 0xa4049402f8012) (w 0xec417584330002 0x183c3cf82cf0ace 0x18e41a386570cea 0x133c4bb898b038a))) (q (q (w 0xf7415782a3000a 0xc00f85270b2a 0x40b280748003 0x149c41b8a3515ce) (w 0x7c2ca80c5005e 0x12e4039802a8003 0xac4151893712d2 0xc0028001055e)) (q (w 0x6004801f0b5e 0xe200fc0130d99 0x35c3ae806b018a 0x37a014c0030002) (w 0x238c0e4801d05de 0x117c00183f505d2 0x151c09d401d8836 0x12ac11f80588057)))) (q (q (q (w 0xa40f4841b00fe 0x35c3ae80cb08be 0xbe00480030002 0x401487810056) (w 0x24b40d481448073 0x19c01a82090b4a 0x1ed42e0403580d6 0x106c03f845f006a)) (q (w 0xf611b8044806b 0xd415c89010ba1 0x164177808f007a 0xe40a784a7035e) (w 0x151c006841b0046 0x1e0400e807f0216 0x1d7401481e908be 0x4065800301ae))) (q (q (w 0xac3c0401d8012 0xc6a011c0290002 0x1abc33f827d02e2 0x74011802f029e) (w 0x106c01481e90216 0xc06b875d00fe 0x7600480010196 0x1fc00e87f502e5)) (q (w 0x35c3ae80cb00d6 0xa400082370006 0x740008070803b 0x11a011c0c500d6) (w 0xfd413983511632 0x1ddc00e85270b2a 0x4011875d018a 0x202011c0090006))))))))) (q (q (q (q (q (w 0x236c00581750186 0x1e040d281d304f6 0x1ac00085c50046 0xac400e4023818a) (w 0x8a00fc001003e 0x17c03140299076 0x1e1c15780290a3e 0x1d74011801d0e8e)) (q (w 0x60008003003e 0x25c00d40038122 0x416882b900f2 0x1b12000c003046e) (w 0x2144454003806e 0x8200dc043023e 0x12f401f801b002a 0x24062806b09c2))) (q (q (w 0xac40208006803b 0x143b7807d0f2e 0x400e80170032 0xf9c0438074800f) (w 0xfc00d801504ee 0x15200ac0c500d6 0x284068401b817e 0x12f43ca8015018a)) (q (w 0x24000800709c2 0x1e540628030803b 0x1b3200fc001000e 0x34061801b0336) (w 0x5400b80c5003e 0x138425e80070f2a 0x1e0048001003a 0x5343ca808d014d)))) (q (q (q (w 0x5400c400d8002 0x2400084bd0f0a 0x30c0668054802b 0x3143b783c9022e) (w 0x14a00dc00101fa 0x1408b803b019a 0x69413d80fd0036 0x1c00a80c500d6)) (q (w 0x21c019401b8002 0x69413b801b07ce 0x3140358007002a 0x1e5402e8780802b) (w 0x1c03580c5002a 0x14a003c0910002 0x1d6c0ee40158086 0x1dbc40681ac8037))) (q (q (w 0x5200ec2fd0002 0x6e4025816502e6 0xab40ee82130522 0xae4146803702de) (w 0x13400e815b05a2 0xbf4036806b046e 0x32a00ac001000e 0x540008795101a)) (q (w 0x3c05e88b0802b 0x4c368400f802a 0xa009c0010562 0x12e40ee82191402) (w 0xabc168828d0562 0x40038009046e 0x5a001c00f0026 0x400187610676))))) (q (q (q (q (w 0x25c05c8048801f 0xb4415c806b017a 0x8dc007875f0562 0x40038003002e) (w 0x1e12007c3db0007 0x77418183130156 0x43c24380110816 0x105411b82d1051a)) (q (w 0x1c000877b0f1e 0x1406880118012 0x400780030f2a 0x3c00c8024800b) (w 0x1400c8a150196 0x79c0914013801e 0x541c4833c802b 0x179200bc003055e))) (q (q (w 0x82c2aa80a700ae 0xa8c2468017002a 0xb44157801a802b 0x1c0008237096e) (w 0x2e0058026800f 0x1e040b980bf002a 0x1d1c3c382a3000e 0xb2c246877700d6)) (q (w 0x240078019029a 0x1e1518006802b 0x3404581df0a7d 0x1e040b980bf0016) (w 0xd4c1dc8465000e 0x1ac3bb8787002a 0x640a682cb091a 0xa5c067800f0012)))) (q (q (w 0x2e001800f0032 0x33c00582b106a1 0xc00280190026 0x2f44e54005801e) (w 0x2e008800500d6 0x400280b10ef5 0x1e3c00340098012 0x1084004800b005a)) (q (w 0x2c40018001000a 0x2a9a001c0050842 0x72c0018785017a 0x1000a) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4091 := (m.pairC 32 0 52 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h16 h28 h30 h32 h44 h52 h56 h58 h59 h64 h79 h91 h100 h112 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := (R u79 Z724 79)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2753263 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R Z272 u5 5),(R u91 Z1422 91),(R u112 (R u79 Z2412 79) 112),Z3753⟩,⟨(R u12 Z521 12),Z1763,Z2675,Z4017⟩,⟨Z925,(R u101 Z1939 101),(R u121 Z2944 121),Z4151⟩⟩,⟨⟨Z35,(R u85 Z1167 85),(R u112 (R u100 Z2266 100) 112),Z3493⟩,⟨(R Z349 u69 69),(R u32 (R u30 Z1503 30) 32),(R u112 Z2469 112),Z3900⟩,⟨(R (R Z642 u5 5) u15 15),(R u100 Z1845 100),(R u101 (R u85 Z2745 85) 101),Z4042⟩,⟨Z969,(R u101 Z1996 101),(R u121 Z3132 121),Z969⟩⟩,⟨⟨Z87,(R (R Z1233 u96 96) u120 120),Z2346,Z3559⟩,⟨(R u65 Z434 65),(R u91 (R u79 Z1591 79) 91),Z2547,Z3950⟩,⟨(R u79 Z771 79),(R u37 Z1873 37),(R Z2802 u120 120),Z4092⟩,⟨Z1017,Z2064,(R (R Z3209 u94 94) u122 122),Z1017⟩⟩,⟨⟨(R u65 Z130 65),Z1328,(R u112 Z2368 112),Z3651⟩,⟨(R u12 Z475 12),(R u101 (R u65 Z1703 65) 101),Z2594,Z3992⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1898 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184),Z4123⟩,⟨(R u85 Z1061 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R Z3260 u123 123),(R u85 Z1061 85)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R Z1128 u94 94),(R Z2220 u123 123),Z3372⟩,⟨Z290,(R (R Z1446 u76 76) u96 96),(R u112 Z2416 112),Z3774⟩,⟨(R u91 Z554 91),(R Z1787 u36 36),(R u100 Z2683 100),Z4024⟩,⟨Z930,Z1958,(R (R Z3099 u122 122) u123 123),Z4157⟩⟩,⟨⟨(R u1 Z42 1),Z1182,(R u37 Z2290 37),Z3501⟩,⟨Z401,(R u32 (R u30 Z1512 30) 32),(R u112 Z2482 112),Z3907⟩,⟨(R Z669 u69 69),(R u100 Z1850 100),(R u56 Z2765 56),Z4047⟩,⟨(R u91 Z979 91),Z2009,(R u121 Z3144 121),(R u91 Z979 91)⟩⟩,⟨⟨(R u1 Z92 1),(R u57 Z1245 57),(R Z2351 u48 48),Z3603⟩,⟨(R u65 Z450 65),(R u91 Z1597 91),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3955⟩,⟨(R u79 Z776 79),(R u37 Z1879 37),(R u56 Z2812 56),Z4098⟩,⟨Z1030,(R u57 Z2076 57),Z3226,Z1030⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1339 u94 94) u122 122),Z2372,Z3666⟩,⟨Z495,Z1732,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3998⟩,⟨Z897,(R u37 Z1906 37),(R u57 Z2923 57),Z4128⟩,⟨(R u85 Z1068 85),Z2161,(R u112 Z3293 112),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1133 21),(R u100 Z2251 100),Z3417⟩,⟨(R Z296 u69 69),(R u30 (R u21 Z1456 21) 30),(R u79 Z2421 79),Z3823⟩,⟨(R u91 Z558 91),(R u100 Z1798 100),(R Z2695 u120 120),Z4029⟩,⟨Z934,(R u37 Z1969 37),(R Z3104 u122 122),Z4161⟩⟩,⟨⟨(R u65 Z63 65),(R u32 Z1193 32),(R u101 Z2316 101),Z3517⟩,⟨Z405,(R u32 (R u30 Z1516 30) 32),(R u112 Z2486 112),Z3916⟩,⟨(R Z720 u94 94),(R u100 Z1862 100),(R u56 Z2769 56),Z4082⟩,⟨Z989,(R (R Z2033 u36 36) u48 48),(R u30 Z3167 30),Z989⟩⟩,⟨⟨(R u1 Z104 1),(R u121 Z1268 121),(R u112 Z2356 112),Z3632⟩,⟨(R u12 Z462 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2574,Z3960⟩,⟨(R u112 Z818 112),(R u37 (R Z1888 u5 5) 37),Z2823,Z4102⟩,⟨(R u21 Z1044 21),(R u121 Z2100 121),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩⟩,⟨⟨(R Z164 u36 36),(R u91 Z1375 91),Z2380,Z3691⟩,⟨Z505,(R u100 Z1750 100),Z2626,Z4006⟩,⟨Z903,(R u37 Z1911 37),(R u57 Z2927 57),Z4141⟩,⟨Z1076,(R Z2168 u122 122),Z3317,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1144 21),(R u100 Z2257 100),Z3443⟩,⟨(R u79 Z335 79),(R u85 Z1490 85),(R u79 Z2427 79),Z3872⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1808,(R u37 (R u21 Z2719 21) 37),Z4036⟩,⟨(R Z957 u27 27),(R u101 Z1986 101),(R u57 Z3117 57),(R Z957 u27 27)⟩⟩,⟨⟨(R u65 Z68 65),(R u56 Z1201 56),Z2329,Z3524⟩,⟨(R u1 Z417 1),Z1553,Z2511,Z3943⟩,⟨(R u79 Z751 79),(R u100 Z1867 100),Z2796,Z4088⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u112 (R u100 Z2048 100) 112),Z3198,(R (R (R Z1011 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z118 65),Z1288,Z2362,Z3642⟩,⟨(R u12 Z471 12),(R u37 (R u1 Z1677 1) 37),(R Z2589 u122 122),Z3984⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1892 101),(R Z2853 u120 120),Z4118⟩,⟨(R u21 Z1052 21),Z2112,Z3252,(R u21 Z1052 21)⟩⟩,⟨⟨Z179,(R (R u91 Z1390 91) u123 123),(R (R Z2404 u15 15) u48 48),Z3746⟩,⟨(R Z509 u76 76),(R u100 Z1754 100),(R Z2642 u123 123),Z4013⟩,⟨Z920,(R u101 Z1934 101),(R u121 Z2940 121),Z4146⟩,⟨(R u21 Z1083 21),Z2188,Z3322,(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1108 85),Z2214,Z3328⟩,⟨Z284,(R u91 Z1424 91),(R u112 Z2413 112),Z3756⟩,⟨(R (R Z538 u15 15) u27 27),Z1765,(R u100 Z2676 100),Z4020⟩,⟨Z926,(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4152⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1168 85),(R u37 Z2278 37),Z3495⟩,⟨(R (R Z374 u16 16) u136 136),(R u32 (R u30 Z1504 30) 32),(R u112 Z2471 112),Z3901⟩,⟨(R u79 Z645 79),(R u100 Z1846 100),(R u101 (R u85 Z2746 85) 101),Z4043⟩,⟨(R u91 Z970 91),(R u101 Z1997 101),(R u121 Z3137 121),(R u91 Z970 91)⟩⟩,⟨⟨Z88,(R (R Z1234 u96 96) u120 120),Z2347,Z3560⟩,⟨(R u65 Z437 65),(R u91 Z1592 91),Z2548,Z3951⟩,⟨(R u79 Z772 79),(R u37 Z1874 37),(R Z2803 u120 120),Z4093⟩,⟨Z1023,(R u57 Z2067 57),(R (R Z3210 u94 94) u122 122),Z1023⟩⟩,⟨⟨Z139,(R (R Z1336 u94 94) u122 122),(R u112 Z2369 112),Z3661⟩,⟨Z484,(R u101 (R u65 Z1704 65) 101),Z2606,Z3995⟩,⟨(R u85 (R u65 Z875 65) 85),(R u101 Z1901 101),(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184),Z4125⟩,⟨(R u85 Z1062 85),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3262 u123 123),(R u85 Z1062 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1129,(R Z2221 u123 123),Z3375⟩,⟨Z291,Z1447,(R u112 (R u79 Z2417 79) 112),Z3810⟩,⟨(R u91 (R u79 Z555 79) 91),(R Z1788 u36 36),(R u100 Z2687 100),Z4026⟩,⟨Z931,(R u37 Z1959 37),(R (R Z3100 u122 122) u123 123),Z4158⟩⟩,⟨⟨(R u1 Z43 1),(R u32 Z1187 32),(R Z2299 u173 173),Z3503⟩,⟨Z402,(R u32 (R u30 Z1513 30) 32),(R u112 Z2483 112),Z3908⟩,⟨Z671,(R u100 Z1852 100),(R u56 Z2766 56),Z4048⟩,⟨(R u91 Z980 91),Z2011,(R u121 Z3150 121),(R u91 Z980 91)⟩⟩,⟨⟨(R u1 Z99 1),(R u57 Z1254 57),(R Z2352 u48 48),Z3608⟩,⟨Z455,(R u91 (R u79 Z1598 79) 91),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3956⟩,⟨(R u79 Z805 79),(R u37 Z1880 37),(R u56 Z2813 56),Z4099⟩,⟨Z1038,(R u57 Z2080 57),Z3227,Z1038⟩⟩,⟨⟨(R u12 Z152 12),(R (R Z1340 u94 94) u122 122),Z2373,Z3668⟩,⟨Z502,(R Z1734 u36 36),(R (R (R Z2616 u52 52) u59 59) u179 179),Z4002⟩,⟨Z898,(R u37 Z1907 37),(R u57 Z2924 57),Z4130⟩,⟨(R u85 Z1069 85),(R Z2164 u122 122),(R u112 Z3296 112),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1140 21),Z2252,Z3424⟩,⟨(R (R Z326 u5 5) u15 15),(R u21 Z1458 21),(R u79 Z2424 79),Z3854⟩,⟨(R u12 Z567 12),(R u100 Z1799 100),Z2700,Z4031⟩,⟨Z936,(R u37 Z1970 37),Z3105,Z4165⟩⟩,⟨⟨(R u65 Z64 65),(R u56 (R u32 Z1197 32) 56),(R u101 Z2320 101),Z3519⟩,⟨Z406,(R u30 Z1519 30),(R u112 Z2487 112),Z3917⟩,⟨(R Z721 u94 94),(R u100 Z1864 100),Z2770,Z4083⟩,⟨Z990,(R u112 (R u100 Z2042 100) 112),(R u30 Z3178 30),Z990⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1271 121),(R u112 Z2358 112),Z3635⟩,⟨(R u12 Z463 12),Z1659,Z2579,Z3981⟩,⟨Z830,(R u101 Z1889 101),Z2824,Z4114⟩,⟨(R u21 Z1046 21),(R u121 Z2102 121),(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩⟩,⟨⟨Z173,(R u91 Z1381 91),Z2382,Z3694⟩,⟨(R Z506 u76 76),(R u100 Z1751 100),Z2627,Z4007⟩,⟨Z904,(R u37 Z1913 37),(R u57 Z2928 57),Z4142⟩,⟨(R u21 Z1077 21),(R Z2169 u122 122),Z3318,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u85 Z1156 85),(R u112 (R u100 Z2260 100) 112),Z3445⟩,⟨(R u79 Z343 79),(R u85 Z1493 85),(R u79 Z2428 79),Z3896⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1809,(R u37 (R u21 Z2720 21) 37),Z4037⟩,⟨(R Z962 u27 27),(R u101 Z1987 101),(R u57 Z3118 57),(R Z962 u27 27)⟩⟩,⟨⟨(R u65 Z69 65),(R u56 (R u32 Z1202 32) 56),Z2335,Z3525⟩,⟨(R u1 Z420 1),(R u32 Z1557 32),(R u121 Z2516 121),Z3944⟩,⟨(R u79 Z755 79),(R u100 Z1868 100),Z2797,Z4089⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u100 Z2050 100),(R Z3205 u122 122),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z126 65),(R u30 Z1293 30),Z2365,Z3644⟩,⟨(R u12 Z472 12),(R u37 (R u1 Z1678 1) 37),(R Z2591 u122 122),Z3989⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1894 101),(R Z2855 u120 120),Z4119⟩,⟨(R u21 Z1057 21),Z2117,Z3257,(R u21 Z1057 21)⟩⟩,⟨⟨(R u100 Z180 100),(R (R u91 Z1391 91) u123 123),(R (R Z2406 u15 15) u48 48),Z3749⟩,⟨(R Z511 u76 76),Z1755,(R Z2644 u123 123),Z4014⟩,⟨Z921,(R u101 Z1935 101),(R u121 Z2941 121),Z4147⟩,⟨(R u30 (R u21 Z1085 21) 30),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323,(R u30 (R u21 Z1085 21) 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1109 85),(R Z2217 u123 123),Z3352⟩,⟨Z287,(R u91 Z1429 91),(R u112 Z2414 112),Z3757⟩,⟨(R u91 (R u79 Z550 79) 91),Z1782,Z2677,Z4021⟩,⟨Z927,(R u101 Z1941 101),Z3052,Z4153⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1170 85),(R u37 Z2284 37),Z3496⟩,⟨(R (R Z378 u16 16) u136 136),(R u30 Z1510 30),(R u112 Z2480 112),Z3904⟩,⟨(R u79 Z647 79),(R u100 Z1847 100),Z2753,Z4044⟩,⟨(R u91 Z971 91),(R u101 Z1998 101),(R u121 Z3138 121),(R u91 Z971 91)⟩⟩,⟨⟨(R u1 Z90 1),Z1235,Z2348,Z3561⟩,⟨(R u65 Z441 65),(R u79 Z1595 79),Z2551,Z3953⟩,⟨(R u79 Z773 79),(R u37 Z1875 37),Z2806,Z4094⟩,⟨Z1024,(R u57 Z2070 57),Z3211,Z1024⟩⟩,⟨⟨Z141,(R (R Z1337 u94 94) u122 122),(R u112 Z2370 112),Z3663⟩,⟨Z491,Z1712,Z2610,Z3996⟩,⟨Z883,(R u101 (R Z1904 u69 69) 101),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184),Z4126⟩,⟨(R u85 Z1065 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R Z3263 u123 123),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u21 Z1130 21),(R Z2222 u123 123),Z3378⟩,⟨Z293,(R u30 (R u21 Z1449 21) 30),(R u112 (R u79 Z2418 79) 112),Z3816⟩,⟨(R u79 Z556 79),(R u100 Z1796 100),(R u100 Z2689 100),Z4027⟩,⟨Z932,(R u37 Z1960 37),(R (R Z3101 u122 122) u123 123),Z4159⟩⟩,⟨⟨(R u1 Z44 1),(R u56 Z1189 56),(R u101 Z2304 101),Z3505⟩,⟨Z403,(R u32 (R u30 Z1514 30) 32),(R u112 Z2484 112),Z3910⟩,⟨Z698,(R u100 Z1854 100),(R u56 Z2767 56),Z4049⟩,⟨(R u91 Z982 91),(R u56 Z2021 56),Z3155,(R u91 Z982 91)⟩⟩,⟨⟨(R u1 Z102 1),(R Z1256 u27 27),(R Z2353 u48 48),Z3610⟩,⟨Z459,(R u79 Z1599 79),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3958⟩,⟨(R u112 (R u79 Z807 79) 112),(R u37 Z1882 37),(R u56 Z2814 56),Z4100⟩,⟨Z1039,(R u121 Z2093 121),Z3231,Z1039⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1372 91),Z2374,Z3670⟩,⟨Z503,(R Z1735 u36 36),(R (R (R Z2618 u52 52) u59 59) u179 179),Z4003⟩,⟨Z899,(R u37 Z1908 37),(R u57 Z2925 57),Z4131⟩,⟨(R u85 Z1073 85),(R Z2166 u122 122),(R u112 Z3302 112),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1142 21),(R u112 (R u100 Z2254 100) 112),Z3427⟩,⟨(R u79 Z331 79),(R u21 Z1464 21),Z2425,Z3866⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R u100 Z1800 100),(R u37 (R u21 Z2710 21) 37),Z4032⟩,⟨Z943,(R u37 Z1972 37),(R u57 Z3106 57),Z4166⟩⟩,⟨⟨(R u65 Z65 65),(R u32 Z1199 32),(R u101 Z2322 101),Z3521⟩,⟨(R u1 Z408 1),(R u30 Z1520 30),Z2488,Z3941⟩,⟨(R Z722 u94 94),(R u100 Z1865 100),Z2771,Z4084⟩,⟨Z992,(R u100 Z2044 100),(R (R (R Z3179 u58 58) u64 64) u190 190),Z992⟩⟩,⟨⟨(R u65 Z116 65),(R u121 (R u91 Z1274 91) 121),(R u112 Z2359 112),Z3639⟩,⟨Z469,(R u37 (R u1 Z1666 1) 37),Z2583,Z3982⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1890 101),Z2849,Z4116⟩,⟨(R u21 Z1048 21),(R u121 Z2106 121),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1048 21)⟩⟩,⟨⟨(R u100 Z174 100),(R u91 Z1384 91),Z2394,Z3696⟩,⟨(R Z507 u76 76),(R u100 Z1752 100),Z2639,Z4008⟩,⟨Z906,(R u101 Z1932 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩,⟨(R u30 (R u21 Z1078 21) 30),Z2170,Z3319,(R u30 (R u21 Z1078 21) 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1159 85),(R u112 Z2261 112),Z3488⟩,⟨(R u79 Z344 79),(R Z1496 u94 94),(R u112 Z2464 112),Z3898⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1811,(R u101 (R u85 Z2736 85) 101),Z4039⟩,⟨(R u91 Z967 91),(R u101 Z1988 101),(R u57 Z3124 57),(R u91 Z967 91)⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2336,Z3555⟩,⟨(R u1 Z421 1),(R u32 Z1562 32),Z2537,Z3947⟩,⟨(R u79 Z756 79),(R u100 Z1869 100),Z2799,Z4090⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u112 Z2052 112),(R (R Z3206 u94 94) u122 122),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z128 65),(R u30 Z1305 30),(R u112 Z2366 112),Z3645⟩,⟨(R u12 Z473 12),(R u101 (R u65 Z1692 65) 101),(R Z2592 u122 122),Z3990⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1895 101),(R Z2856 u120 120),Z4121⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2135,(R Z3258 u123 123),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨(R u100 Z183 100),(R (R u91 Z1392 91) u123 123),(R u112 Z2409 112),Z3750⟩,⟨Z512,Z1757,(R Z2645 u123 123),Z4015⟩,⟨Z923,(R u101 Z1936 101),(R u121 Z2942 121),Z4148⟩,⟨(R u85 Z1103 85),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325,(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1112 85),(R Z2219 u123 123),Z3357⟩,⟨Z288,Z1435,(R u112 (R u79 Z2415 79) 112),Z3765⟩,⟨(R u79 Z551 79),Z1785,(R u100 Z2681 100),Z4023⟩,⟨Z929,Z1957,Z3096,Z4156⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1171 85),(R u37 Z2287 37),Z3500⟩,⟨Z400,(R u32 (R u30 Z1511 30) 32),(R u112 Z2481 112),Z3905⟩,⟨(R u79 Z648 79),(R u100 Z1848 100),(R u56 Z2764 56),Z4045⟩,⟨Z972,(R u101 Z2000 101),(R u121 Z3143 121),Z972⟩⟩,⟨⟨(R u1 Z91 1),(R u57 Z1242 57),Z2349,Z3602⟩,⟨(R u65 Z447 65),(R u91 (R u79 Z1596 79) 91),Z2560,Z3954⟩,⟨(R u79 Z775 79),(R u37 Z1878 37),(R u56 Z2811 56),Z4097⟩,⟨Z1029,(R u57 Z2074 57),Z3225,Z1029⟩⟩,⟨⟨(R u12 Z146 12),(R Z1338 u122 122),(R u112 Z2371 112),Z3665⟩,⟨Z492,Z1729,Z2613,Z3997⟩,⟨Z896,Z1905,(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184),Z4127⟩,⟨(R u85 Z1066 85),Z2152,Z3291,(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u21 Z1131 21),(R u112 Z2250 112),Z3388⟩,⟨(R Z295 u69 69),(R u30 (R u21 Z1452 21) 30),Z2420,Z3817⟩,⟨(R u91 (R u79 Z557 79) 91),(R u100 Z1797 100),(R u100 Z2693 100),Z4028⟩,⟨Z933,(R u37 Z1961 37),(R (R Z3102 u122 122) u123 123),Z4160⟩⟩,⟨⟨(R u1 Z45 1),(R u56 (R u32 Z1191 32) 56),(R u101 Z2310 101),Z3506⟩,⟨Z404,(R u32 (R u30 Z1515 30) 32),(R u112 Z2485 112),Z3915⟩,⟨Z710,(R u100 Z1858 100),(R u56 Z2768 56),Z4081⟩,⟨Z985,(R u56 Z2027 56),Z3158,Z985⟩⟩,⟨⟨(R u1 Z103 1),(R u121 (R u91 Z1265 91) 121),(R Z2355 u48 48),Z3613⟩,⟨(R u12 Z460 12),(R u32 (R u30 Z1608 30) 32),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3959⟩,⟨(R u112 (R u79 Z812 79) 112),(R u37 Z1885 37),(R u56 Z2815 56),Z4101⟩,⟨Z1041,(R u121 Z2096 121),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1041⟩⟩,⟨⟨(R u12 Z158 12),(R u91 Z1373 91),Z2375,Z3690⟩,⟨Z504,(R u100 Z1749 100),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4004⟩,⟨Z901,(R u37 Z1910 37),(R u57 Z2926 57),Z4132⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z2167 u122 122),(R (R Z3312 u96 96) u120 120),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1143 21),(R u112 Z2255 112),Z3428⟩,⟨(R u79 Z334 79),(R u85 Z1488 85),(R u79 Z2426 79),Z3868⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u100 Z1801 100),(R u37 (R u21 Z2716 21) 37),Z4033⟩,⟨Z946,(R u101 Z1985 101),(R u57 Z3111 57),Z4167⟩⟩,⟨⟨(R u65 Z67 65),(R u56 (R u32 Z1200 32) 56),Z2325,Z3522⟩,⟨(R u1 Z414 1),(R u30 Z1525 30),(R u57 Z2490 57),Z3942⟩,⟨(R Z723 u94 94),(R u100 Z1866 100),Z2778,Z4087⟩,⟨(R (R Z1010 u28 28) u148 148),(R u112 Z2046 112),Z3187,(R (R Z1010 u28 28) u148 148)⟩⟩,⟨⟨(R u65 Z117 65),(R u121 (R u91 Z1277 91) 121),Z2361,Z3641⟩,⟨(R u12 Z470 12),(R u37 (R u1 Z1672 1) 37),(R Z2588 u122 122),Z3983⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1891 101),Z2850,Z4117⟩,⟨(R u21 Z1050 21),(R u121 Z2109 121),Z3245,(R u21 Z1050 21)⟩⟩,⟨⟨(R u100 Z177 100),(R (R u91 Z1389 91) u123 123),Z2399,Z3742⟩,⟨(R Z508 u76 76),(R u100 Z1753 100),(R Z2641 u123 123),Z4012⟩,⟨Z908,(R u101 Z1933 101),(R u121 Z2939 121),Z4145⟩,⟨(R u30 (R u21 Z1081 21) 30),Z2181,Z3321,(R u30 (R u21 Z1081 21) 30)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1166 85),(R u100 Z2263 100),Z3491⟩,⟨(R u79 Z346 79),(R u32 (R u30 Z1501 30) 32),(R u112 Z2467 112),Z3899⟩,⟨(R (R Z639 u5 5) u15 15),Z1817,(R u101 (R u85 Z2742 85) 101),Z4040⟩,⟨Z968,(R u101 Z1995 101),Z3129,Z968⟩⟩,⟨⟨(R u65 Z71 65),Z1220,Z2339,Z3557⟩,⟨(R Z429 u137 137),(R (R Z1579 u15 15) u27 27),Z2541,Z3948⟩,⟨(R u79 Z766 79),(R u100 Z1870 100),(R Z2801 u120 120),Z4091⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u112 (R u100 Z2055 100) 112),(R (R Z3207 u94 94) u122 122),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u65 Z129 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u112 Z2367 112),Z3649⟩,⟨(R u12 Z474 12),(R u101 (R u65 Z1698 65) 101),(R Z2593 u122 122),Z3991⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1896 101),(R u56 Z2863 56),Z4122⟩,⟨(R u85 Z1060 85),(R (R (R Z2138 u44 44) u58 58) u170 170),(R Z3259 u123 123),(R u85 Z1060 85)⟩⟩,⟨⟨(R u100 Z186 100),(R (R u91 Z1393 91) u123 123),(R u112 Z2411 112),Z3752⟩,⟨(R u12 Z516 12),Z1758,(R Z2646 u123 123),Z4016⟩,⟨Z924,(R u101 Z1937 101),(R u121 Z2943 121),Z4149⟩,⟨(R u85 Z1105 85),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3326,(R u85 Z1105 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
