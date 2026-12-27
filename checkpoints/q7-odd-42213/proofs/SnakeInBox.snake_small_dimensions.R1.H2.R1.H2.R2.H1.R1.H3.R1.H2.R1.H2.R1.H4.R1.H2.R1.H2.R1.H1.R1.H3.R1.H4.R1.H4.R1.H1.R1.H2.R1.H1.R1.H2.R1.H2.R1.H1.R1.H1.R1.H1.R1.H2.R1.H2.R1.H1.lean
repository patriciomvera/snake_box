import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2744256 : Store4 := (node (node (node (node (node (lf 57349) (lf 62125695672361) (lf 6107603027) (lf 16846119099)) (node (lf 918828891648401540) (lf 12819325083) (lf 53332690034775) (lf 3162439)) (node (lf 103364630364300) (lf 125908377247941) (lf 131407277777095) (lf 125354795368476)) (node (lf 216195324652584968) (lf 1053962173398220994) (lf 62129856946225) (lf 16912924726))) (node (node (lf 303109) (lf 3557187603) (lf 14497259730) (lf 141304224686305)) (node (lf 1204243) (lf 139100905971885) (lf 123710025195735) (lf 3244381)) (node (lf 1466531) (lf 56630687948871) (lf 132506789388457) (lf 14228414548)) (node (lf 1342104577880981538) (lf 6376005711) (lf 958563) (lf 16913072200))) (node (node (lf 4765048839) (lf 103366442524850) (lf 9076798002144061571270) (lf 3244303)) (node (lf 5704687645) (lf 69823216705591) (lf 1153045214564909216) (lf 3309935)) (node (lf 125906229436549) (lf 8486466154191170060422) (lf 1639371844329504812) (lf 1335422)) (node (lf 15906250925) (lf 16040714383) (lf 2056419) (lf 14362329174))) (node (node (lf 79791760605864921497911300) (lf 9076653869361651925142) (lf 6376087635) (lf 3195179)) (node (lf 118209782145171) (lf 1859779) (lf 125909316706469) (lf 123154966773776)) (node (lf 100617059377319) (lf 119310502109321) (lf 69826572574799) (lf 116560312827956)) (node (lf 12819243183) (lf 123709085573321) (lf 8523800679) (lf 1925246)))) (node (node (node (lf 1106053) (lf 7583703081) (lf 14430150867) (lf 141304224653501)) (node (lf 9961593105863934074886) (lf 9224227824150620029082) (lf 69825498701911) (lf 3342663)) (node (lf 51678791516174) (lf 8412670172896167502018) (lf 9076870068535266394278) (lf 10470015004)) (node (lf 26391030824968) (lf 7315529805) (lf 62129789829168) (lf 14362894422))) (node (node (lf 13221568645) (lf 12282405043) (lf 1761367) (lf 3162371)) (node (lf 14161240211) (lf 1135011022429847708) (lf 1843297) (lf 3318163)) (node (lf 55528357437477) (lf 12027736550504854511622) (lf 1080992019110461608) (lf 15033720928)) (node (lf 1532079) (lf 7449731143) (lf 974899) (lf 125358553464916))) (node (node (lf 13356032135) (lf 1499191) (lf 9076798002144061472918) (lf 3293467)) (node (lf 188435) (lf 8523341871) (lf 6913040483) (lf 3219847)) (node (lf 8412526040113556504708) (lf 40136939708425) (lf 132507057823917) (lf 109962437656616)) (node (lf 12684992653) (lf 62127843434569) (lf 1859763) (lf 131956428636256))) (node (node (lf 110510650499205) (lf 101717107974313) (lf 14698569883) (lf 3326251)) (node (lf 188425) (lf 55531042054213) (lf 1062977070778040516) (lf 16912613392)) (node (lf 127005875314855) (lf 8560262138234951729288) (lf 13503521126143398363182) (lf 126455917625396)) (node (lf 16040452263) (lf 132505178595473) (lf 7986798647) (lf 16040452263)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 14430134419) (lf 139105000063164)) (node (lf 1187857) (lf 4094074925) (lf 8523620447) (lf 3260747)) (node (lf 15033704592) (lf 8412670172895966150788) (lf 9076870067985174806694) (lf 12080930868)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 132507192107185) (lf 2064579))) (node (node (lf 882795696314450053) (lf 12282388627) (lf 531476438915366934) (lf 3252619)) (node (lf 696339) (lf 8523341883) (lf 6510329936) (lf 3195245)) (node (lf 55528894341157) (lf 127008023060679) (lf 1941739) (lf 15436374118)) (node (lf 3288703013) (lf 4058707078566841466894) (lf 811091) (lf 16913170516))) (node (node (lf 2751537159) (lf 531458844581576726) (lf 123709622509769) (lf 3309861)) (node (lf 450583) (lf 4161241136) (lf 1876069) (lf 10939924496)) (node (lf 30239321546759) (lf 43985364631560) (lf 139104127590573) (lf 125355600674856)) (node (lf 1433647) (lf 62128917192781) (lf 958549) (lf 131956697071716))) (node (node (lf 900812294115631238) (lf 4228358203) (lf 53332555816989) (lf 3277117)) (node (lf 102265051635858) (lf 55531042021381) (lf 1062977070777794724) (lf 92369446043676)) (node (lf 127005875298439) (lf 745551) (lf 132507192058031) (lf 13087719478)) (node (lf 8781505959783715618958) (lf 123709085556881) (lf 16577650871) (lf 8781505959783715618958)))) (node (node (node (lf 1597587) (lf 1080961229026328744) (lf 6241820755) (lf 572024230805094462)) (node (lf 97317584773257) (lf 103916399665309) (lf 69825364418639) (lf 3211601)) (node (lf 417827) (lf 43435608825863) (lf 132506789404873) (lf 1597603)) (node (lf 385069) (lf 15906480269) (lf 9445818464107209818288) (lf 123158724870216))) (node (node (lf 2617319431) (lf 522450545680990244) (lf 135804653084887) (lf 3350935)) (node (lf 696349) (lf 516143) (lf 141302345441489) (lf 3162479)) (node (lf 99517145063557) (lf 127007486173319) (lf 1941613) (lf 16107462768)) (node (lf 7315234853) (lf 14966972615) (lf 2056439) (lf 126458199326806))) (node (node (lf 4899020805) (lf 105015777091735) (lf 123159866671304) (lf 3227943)) (node (lf 5838921751) (lf 491568) (lf 522476937181675556) (lf 13087408144)) (node (lf 56628540137479) (lf 128106595147973) (lf 1957999) (lf 11275321384)) (node (lf 4228243495) (lf 53331750363153) (lf 1040503) (lf 16913317990))) (node (node (lf 86321394720901) (lf 4228341811) (lf 51132995575837) (lf 3195205)) (node (lf 6241624093) (lf 125907840344261) (lf 531485236082262086) (lf 109961632350236)) (node (lf 26940786663461) (lf 1794253) (lf 1080995317913600174) (lf 123157516910646)) (node (lf 3288719377) (lf 132506252353681) (lf 8255135803) (lf 3288719377))))) (node (node (node (node (lf 286725) (lf 3288702993) (lf 5704933395) (lf 1135045110511911098)) (node (lf 918828892453707908) (lf 16845889723) (lf 69825498701915) (lf 3211591)) (node (lf 103364831715468) (lf 117111747289221) (lf 128108608413863) (lf 126454307012636)) (node (lf 26391030841380) (lf 1679437) (lf 62129856716849) (lf 12214845494))) (node (node (lf 565253) (lf 3959873587) (lf 118761551708356) (lf 17249042672)) (node (lf 188435) (lf 139100905971869) (lf 123710025162959) (lf 3277149)) (node (lf 1859747) (lf 56630687883271) (lf 128108474212521) (lf 14362001443)) (node (lf 1433773) (lf 7449747535) (lf 958547) (lf 13422805064))) (node (node (lf 11208302727) (lf 101167217918116) (lf 8191327264458147414166) (lf 3195157)) (node (lf 5704687621) (lf 8523341883) (lf 1153045214564843680) (lf 3342703)) (node (lf 6641602578041397330052) (lf 8486466157489704943750) (lf 1639370194458083372) (lf 98967321215016)) (node (lf 12684992677) (lf 8781650092566125265038) (lf 2056403) (lf 125359358771296))) (node (node (lf 110510650499207) (lf 9076626847213796245654) (lf 8255168603) (lf 3244331)) (node (lf 118209782145159) (lf 1613893) (lf 130307766132901) (lf 125353990062096)) (node (lf 96218610196615) (lf 8560262142083443769540) (lf 69826572574767) (lf 117659824472116)) (node (lf 16040468655) (lf 132505178595529) (lf 8523800663) (lf 16913399920)))) (node (node (node (lf 1204357) (lf 62125695639569) (lf 14698586323) (lf 140754468946156)) (node (lf 113809185431687) (lf 1548349) (lf 6510338135) (lf 3162443)) (node (lf 51681207468046) (lf 7822338331541218279556) (lf 8781695141208057757862) (lf 11274616867)) (node (lf 128105521160359) (lf 6241755205) (lf 62129789599792) (lf 15033983072))) (node (node (lf 11074117765) (lf 12550840499) (lf 52232641372183) (lf 3187075)) (node (lf 945853788618670227) (lf 1564735) (lf 53332690051153) (lf 3162467)) (node (lf 29139809902597) (lf 118211393167559) (lf 1049465172316979368) (lf 15301640227)) (node (lf 1532067) (lf 5302181903) (lf 1007715) (lf 126458065109076))) (node (node (lf 7305658333200028598407) (lf 34638307581975) (lf 9076798001593970114710) (lf 3326235)) (node (lf 3691175955) (lf 12819316910) (lf 1594330349893869602) (lf 3277179)) (node (lf 1368103) (lf 44535120453641) (lf 139104396091597) (lf 116559507521576)) (node (lf 15906349229) (lf 62128917192783) (lf 1728691) (lf 16913268832))) (node (node (lf 110512261111941) (lf 12416630952) (lf 16846119067) (lf 3309875)) (node (lf 180232) (lf 46734143692805) (lf 1062977070778040484) (lf 9664708624)) (node (lf 127004935774343) (lf 8560262142083443769480) (lf 13503584177088541343790) (lf 131953475846196)) (node (lf 12819226767) (lf 123709085556937) (lf 7986667575) (lf 12819226767)))) (node (node (node (lf 1335431) (lf 132503030849681) (lf 14698569875) (lf 140754468831420)) (node (lf 216182128902242312) (lf 4094074909) (lf 69825364451415) (lf 3293515)) (node (lf 1335331) (lf 1630279) (lf 132506789404901) (lf 12214255651)) (node (lf 8560081976655523119240) (lf 15906513101) (lf 9445818464107210014928) (lf 1597566))) (node (node (lf 1105927) (lf 1482805) (lf 531472590289027094) (lf 3260675)) (node (lf 5704687635) (lf 4228309039) (lf 6510313552) (lf 3244397)) (node (lf 88253503491431971867082756) (lf 118210990497927) (lf 1958123) (lf 1925155)) (node (lf 4094042157) (lf 14027448519) (lf 811059) (lf 14228111444))) (node (node (lf 4899020807) (lf 531454995955236886) (lf 123709622493385) (lf 3326245)) (node (lf 712727) (lf 507964) (lf 59930162520101) (lf 92368640737296)) (node (lf 56628540153895) (lf 43985364615176) (lf 130307497500845) (lf 126455112319016)) (node (lf 3288719399) (lf 53331750395921) (lf 958517) (lf 16913301604))) (node (node (lf 900812294115631236) (lf 4094124083) (lf 53332555767885) (lf 3326269)) (node (lf 119859250954395) (lf 11953868503918762827780) (lf 1892455) (lf 98966515908636)) (node (lf 6715398561535624495238) (lf 181425459019852) (lf 132507191861423) (lf 109963377180726)) (node (lf 1450033) (lf 132506252353737) (lf 2056315) (lf 1450033)))) (node (node (node (lf 873787397950718084) (lf 1466419) (lf 6241820741) (lf 572024230804963390)) (node (lf 7674638247921714299016) (lf 139100906021045) (lf 6376054863) (lf 3244369)) (node (lf 811043) (lf 56630687899719) (lf 132506789404841) (lf 13422362659)) (node (lf 368675) (lf 1062963875027648652) (lf 9445818464106941382832) (lf 125357748158536))) (node (node (lf 4764803079) (lf 103915996995749) (lf 119311441649815) (lf 3211529)) (node (lf 434181) (lf 8523341871) (lf 123709622460577) (lf 3211631)) (node (lf 125906229469349) (lf 127008023044231) (lf 62129722662989) (lf 2064419)) (node (lf 7315365933) (lf 16040714439) (lf 2023651) (lf 15772336214))) (node (node (lf 2751602697) (lf 101717107859607) (lf 1794139) (lf 3309863)) (node (lf 5838659591) (lf 1614019) (lf 522473088689405988) (lf 109960827043856)) (node (lf 88858040197222780681601030) (lf 128107668906183) (lf 69826572574823) (lf 100067638165556)) (node (lf 7449468967) (lf 62127843385361) (lf 974951) (lf 15436071014))) (node (node (lf 112709673787525) (lf 12819341499) (lf 12839366271999406604316) (lf 3227973)) (node (lf 414364153013288972) (lf 125908377215173) (lf 531485236082262054) (lf 116558702215196)) (node (lf 22542605918217) (lf 1695939) (lf 1076488969238724782) (lf 125356540198966)) (node (lf 7583703087) (lf 8855378520966094717072) (lf 1702429936633724986) (lf 7583703087))))) (node (node (node (node (lf 155655) (lf 7583703085) (lf 6107619411) (lf 141304224768189)) (node (lf 1171471) (lf 12550824091) (lf 6510338139) (lf 3227975)) (node (lf 6375858199) (lf 125907840311429) (lf 131407143297191) (lf 131951865233436)) (node (lf 22542538801160) (lf 5436448837) (lf 62129722499121) (lf 13423370312))) (node (node (lf 4630814725) (lf 3691405331) (lf 14295908548) (lf 17249042656)) (node (lf 10403111059) (lf 139100905906333) (lf 123160269373646) (lf 3293533)) (node (lf 1351717) (lf 12027664488512367419398) (lf 132506789159081) (lf 14362632278)) (node (lf 1532077) (lf 5436465167) (lf 1007735) (lf 117661971955796))) (node (node (lf 13355786375) (lf 103366241173668) (lf 9076798002144061571222) (lf 3277077)) (node (lf 10182981059645553131524) (lf 69823216672815) (lf 1153045214162190496) (lf 3252619)) (node (lf 8412490009117514285188) (lf 1646665) (lf 139104396091621) (lf 100066832859176)) (node (lf 11611185293) (lf 1712209) (lf 2056371) (lf 126458870415456))) (node (node (lf 110512261111943) (lf 9076653869361651826838) (lf 6376087579) (lf 3260715)) (node (lf 100065692762246) (lf 46734412161093) (lf 128108474179749) (lf 126453501706256)) (node (lf 127005338443943) (lf 7969930299079227113608) (lf 69826438291535) (lf 123157382692916)) (node (lf 12819226791) (lf 132506252353743) (lf 8523800631) (lf 16107159664)))) (node (node (node (lf 1335429) (lf 7583703057) (lf 14295916691) (lf 1153060609606910140)) (node (lf 113811198713999) (lf 4094124085) (lf 69825498701903) (lf 3195211)) (node (lf 123705863938193) (lf 8412634141899923931268) (lf 9076843046387410583718) (lf 11275624488)) (node (lf 101716705222821) (lf 7315497029) (lf 62129655382064) (lf 15436636262))) (node (node (lf 13221601413) (lf 12148170899) (lf 531476438915366982) (lf 3195139)) (node (lf 237587) (lf 4228341815) (lf 53332622934096) (lf 3309923)) (node (lf 55528894308389) (lf 127007486189767) (lf 1080992019110232232) (lf 15302156388)) (node (lf 1053944579064430754) (lf 7449862223) (lf 1007699) (lf 15772319828))) (node (node (lf 1122313) (lf 279253416822489110) (lf 123709622509781) (lf 3178789)) (node (lf 5838659603) (lf 4228358193) (lf 15504023779) (lf 3342715)) (node (lf 30239724216359) (lf 43985364631620) (lf 139104396091565) (lf 117659019165736)) (node (lf 15906218125) (lf 53331750395977) (lf 1126035161941164210) (lf 15033417824))) (node (node (lf 110512261177481) (lf 12416614568) (lf 1126021967331868826) (lf 3178813)) (node (lf 10404369013426366930962) (lf 55530236715013) (lf 1044961022799544484) (lf 10469269532)) (node (lf 127005875364007) (lf 8560262142083443753096) (lf 13503584176538181550126) (lf 16912908340)) (node (lf 16040583343) (lf 132505178579145) (lf 16577781975) (lf 16040583343)))) (node (node (node (lf 1597575) (lf 132503030833321) (lf 8043744303020015894674) (lf 69826438225983)) (node (lf 360314359609671688) (lf 4094009373) (lf 6376087639) (lf 3342667)) (node (lf 303139) (lf 47834058006599) (lf 128108608659657) (lf 12215148598)) (node (lf 8560118009301034123400) (lf 15906480325) (lf 9445818464107210014896) (lf 116561655005256))) (node (node (lf 1006706695) (lf 3557187621) (lf 531476438915268630) (lf 3293443)) (node (lf 237573) (lf 516151) (lf 141302345490649) (lf 3309933)) (node (lf 88255274414894044026257412) (lf 127007083520135) (lf 1925347) (lf 1925283)) (node (lf 7315267629) (lf 14966989007) (lf 679987) (lf 123159664394326))) (node (node (lf 40134925950983) (lf 531458844581478422) (lf 119311374647496) (lf 3162407)) (node (lf 3691175943) (lf 4161241136) (lf 59930162274341) (lf 98965710602256)) (node (lf 56627600613383) (lf 114912455614661) (lf 8855504637150434525356) (lf 131952670539816)) (node (lf 4228259887) (lf 62127843418129) (lf 7852564565) (lf 15301853284))) (node (node (lf 9887797121270329483268) (lf 4094124059) (lf 53332555767837) (lf 3350935)) (node (lf 119859250946194) (lf 11953940565911115702276) (lf 56631493189671) (lf 100066027552796)) (node (lf 8486285992611741450374) (lf 1695949) (lf 131407143362735) (lf 116560447045686)) (node (lf 3288719401) (lf 123709085524113) (lf 8523833435) (lf 3288719401)))) (node (node (node (lf 1089541) (lf 3691421747) (lf 522468140014780484) (lf 572024230268092478)) (node (lf 7674638256168252850312) (lf 139100906021021) (lf 8523604055) (lf 3293521)) (node (lf 1351843) (lf 47833655336967) (lf 128108608430249) (lf 13423108168)) (node (lf 483375) (lf 1695823) (lf 9445818463007429755056) (lf 126457259802696))) (node (node (lf 2617434119) (lf 103916265447589) (lf 135804250415255) (lf 3244301)) (node (lf 696325) (lf 1040447) (lf 1153045214564909264) (lf 3244399)) (node (lf 125905424130181) (lf 7896134315035445444742) (lf 62129722662957) (lf 2064547)) (node (lf 11879686309) (lf 13893165199) (lf 2023635) (lf 131955757547606))) (node (node (lf 4899086345) (lf 7010591510958326464662) (lf 6376104027) (lf 3326247)) (node (lf 5838921751) (lf 1630403) (lf 4280131069392286416932) (lf 116557896908816)) (node (lf 88859811084653856798556166) (lf 119311039013061) (lf 62129856897103) (lf 13087703092)) (node (lf 7449600047) (lf 101553901283135817486237712) (lf 974935) (lf 16108052592))) (node (node (lf 95118293082253) (lf 12685107355) (lf 12839352759550854397980) (lf 3293509)) (node (lf 103914654638235) (lf 117111478853765) (lf 531481387455791142) (lf 117658213859356)) (node (lf 26940786663433) (lf 1794255) (lf 1974385) (lf 126456051843126)) (node (lf 3288703017) (lf 1728595) (lf 16980599003) (lf 3288703017))))) (node (node (node (node (lf 1161947396767268868) (lf 3288670225) (lf 5839151123) (lf 139105067180221)) (node (lf 1140973575) (lf 16845856923) (lf 53332690001999) (lf 3293511)) (node (lf 34086605471758) (lf 125908377182341) (lf 9076870068535266394310) (lf 16912711708)) (node (lf 26391030841352) (lf 6241787981) (lf 62129789829200) (lf 14228676692))) (node (node (lf 11074084997) (lf 92484965266054652776169490) (lf 14497259716) (lf 17248944352)) (node (lf 14161207443) (lf 851282596235411612) (lf 122610177982670) (lf 3342685)) (node (lf 29140078370853) (lf 12027736546106405347334) (lf 1080992019110461640) (lf 15033172003)) (node (lf 1433763) (lf 6375989319) (lf 974931) (lf 123159530176596))) (node (node (lf 13355901063) (lf 103366442524836) (lf 9076770979996205891734) (lf 3277083)) (node (lf 1237015) (lf 8523341879) (lf 1859683) (lf 3187075)) (node (lf 8412526037914533249156) (lf 44535120453701) (lf 132507057823949) (lf 13087604776)) (node (lf 15906218149) (lf 53331750412361) (lf 1859795) (lf 15772418144))) (node (node (lf 92918464454789) (lf 9076653868811560468630) (lf 16846151899) (lf 3309867)) (node (lf 117657878806662) (lf 55530505183301) (lf 130307497435301) (lf 131951059927056)) (node (lf 100616656707719) (lf 8560226109437932765320) (lf 69826438291503) (lf 125356405981236)) (node (lf 11745419407) (lf 123709085573265) (lf 7986798679) (lf 2064510)))) (node (node (node (lf 1597573) (lf 97318524493969) (lf 14698602707) (lf 140754468946108)) (node (lf 113261375774854) (lf 4094124061) (lf 6510338127) (lf 3244363)) (node (lf 10805805200) (lf 8412670170696942895236) (lf 9076870068535266164902) (lf 12080021539)) (node (lf 128105521160357) (lf 7315628109) (lf 141303419363565) (lf 16107724912))) (node (node (lf 13221798021) (lf 12550856883) (lf 423386199232135190) (lf 3227907)) (node (lf 434195) (lf 516155) (lf 6510329948) (lf 3178861)) (node (lf 55528088969221) (lf 113812943986823) (lf 1080992018976014504) (lf 15435874339)) (node (lf 1417261) (lf 7449731087) (lf 1007667) (lf 131955623329876))) (node (node (lf 1140924423) (lf 531458844581576742) (lf 119311441764553) (lf 3227941)) (node (lf 188423) (lf 4161241136) (lf 8634112179769926238370) (lf 9663963152)) (node (lf 56628003282983) (lf 40136872591368) (lf 139104127590605) (lf 123156577386536)) (node (lf 8707709976289488437388) (lf 62127843418185) (lf 958565) (lf 126459138850916))) (node (node (lf 900812293645844612) (lf 1531963) (lf 53332555817045) (lf 3244349)) (node (lf 102814874558611) (lf 55531042086981) (lf 1062975421309026468) (lf 10940022812)) (node (lf 127005338427527) (lf 647245) (lf 132507192058063) (lf 12080627764)) (node (lf 16040452239) (lf 132506252353741) (lf 16577781943) (lf 16040452239)))) (node (node (node (lf 1335443) (lf 132503030800529) (lf 1744981) (lf 572024230805094494)) (node (lf 88520417992841) (lf 11658617006051033448476) (lf 8523604059) (lf 3178833)) (node (lf 319523) (lf 56630151028807) (lf 128108608659625) (lf 1597475)) (node (lf 8560118009301034107016) (lf 13758931085) (lf 8892402629997261095088) (lf 117661166649416))) (node (node (lf 1543577607) (lf 4094074917) (lf 122610110881991) (lf 3326211)) (node (lf 434205) (lf 8523341879) (lf 123710025179297) (lf 3342701)) (node (lf 125905692598437) (lf 127008023109831) (lf 2056427) (lf 16107044899)) (node (lf 4094009381) (lf 16040730831) (lf 4501537042519412064306) (lf 125358687682646))) (node (node (lf 2751537157) (lf 105015777091751) (lf 123159866687688) (lf 3211559)) (node (lf 5838659591) (lf 507952) (lf 522476937181675588) (lf 100065222246416)) (node (lf 56628540203047) (lf 119310502125765) (lf 9298240007368015970476) (lf 16912810024)) (node (lf 7449485359) (lf 62128917192777) (lf 7852564533) (lf 131956831289446))) (node (node (lf 9887797121271134789636) (lf 8254890043) (lf 53332555702301) (lf 3178821)) (node (lf 1286173) (lf 117111747322053) (lf 61029808136231) (lf 13087506460)) (node (lf 1384489) (lf 1679555) (lf 1080995317913796814) (lf 117659958689846)) (node (lf 62125695688745) (lf 132505178546321) (lf 8523833403) (lf 62125695688745)))) (node (node (node (lf 73733) (lf 3959857203) (lf 118761551708356) (lf 572022031244836926)) (node (lf 7674638256168252833928) (lf 103915996946589) (lf 8523604047) (lf 3342673)) (node (lf 1368227) (lf 56629748359175) (lf 132506789388489) (lf 14227767331)) (node (lf 483363) (lf 5436465223) (lf 1007733) (lf 131954818023496))) (node (node (lf 4764917767) (lf 846777897163571364) (lf 118211661586583) (lf 3293453)) (node (lf 696373) (lf 4228341815) (lf 1013431976446263456) (lf 3285391)) (node (lf 125906229502117) (lf 8486430125394151096454) (lf 62129722466349) (lf 1032227)) (node (lf 12685025453) (lf 16040845519) (lf 2023603) (lf 16913186902))) (node (node (lf 4899282953) (lf 9076653869361651925158) (lf 6241869907) (lf 3162411)) (node (lf 47832446984199) (lf 1728707) (lf 522476937181429796) (lf 117657408552976)) (node (lf 88859811120685952352403462) (lf 128107668906181) (lf 62129856897071) (lf 109963242962996)) (node (lf 11879702695) (lf 101553901350691461298487312) (lf 974903) (lf 2064619))) (node (node (lf 112710479126669) (lf 16845873339) (lf 1826911) (lf 3342661)) (node (lf 87971467575436) (lf 125907571875973) (lf 531485236082032678) (lf 123155772080156)) (node (lf 26940786647049) (lf 1794243) (lf 62129856946257) (lf 131953610063926)) (node (lf 26941055115281) (lf 5839167571) (lf 16980598971) (lf 26941055115281))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x10b23f4c2b505a5 0x16fc13247eb8636 0x8a4130425d84ba 0x1fb61ff843084cb) (w 0x186a3f7c5ad0839 0x10ba3f8c5a70b5a 0x122c217c4350b4e 0x1fce18d842e886b)) (q (w 0x1fd60288057000d 0x14223fbc1e904cd 0x18623fcc5bf0b92 0x22c04d47fb8ab6) (w 0x1082041c3810106 0x9f407a408b8816 0x9423fec0ff0206 0x200630d87ff8b5e))) (q (q (w 0x200e2d485b50861 0x182c402c5c30841 0x202610e8250900f 0x374219480b81ba) (w 0x203e1ff880d8bd6 0x110e22185bd0891 0x108a224c4a30656 0x34c21a481185fa)) (q (w 0x1db42a28766886b 0x132427c48138ed6 0x205e2d884da902b 0x111a40cc3310a19) (w 0x16b430b481b8662 0x107a40fc42d103b 0xadc30d482185ee 0x209617b84269047)))) (q (q (q (w 0x184a413c2ab05ad 0x176430d48298a8a 0x199c35486929057 0x98a416c1a106e6) (w 0x8b4120482f82ce 0xeac1d7881e9063 0xebe145860e8757 0x19a60d086390cd1)) (q (w 0x136a40fc4090841 0xa8c30748338b66 0x20de2ff81ac906b 0x6b241cc47f0961) (w 0x152c309483b837a 0x20fe15b82d6907b 0x21060b485ef0a1d 0x1092421c2a30481))) (q (q (w 0x136a422c2450b96 0x14e430948478992 0x212e2fa861a9093 0x682426c5fd08d9) (w 0x156c30f46678cce 0x15ee1dd857a909f 0x2146264855b09f1 0x98a429c7f10861)) (q (w 0x8a442148558be2 0xcdc196879690af 0x179415b824e90b3 0x217610682d890b7) (w 0x173242fc2fb09d9 0xaf416b48618c02 0x2196362862e90c7 0x6b2433c0070cc6))))) (q (q (q (q (w 0x1a3a434c29b0542 0x21961b9800710ca 0x1362435c21d0471 0x1224216486d8b56) (w 0x153c274486f8bc6 0x21ce145824090e3 0x179443ac21d049d 0xa7415281ac90ef)) (q (w 0x21ee09684da90f3 0x18da43ec4910961 0x8b405546378c72 0x10742d884d68c73) (w 0x220611785cc90ff 0x60a441c40f0c02 0x8bc0d64885825a 0x21de15b8876910f))) (q (q (w 0x12ca444c5fd0b99 0x17ac405488b87ae 0x223610482d69017 0xb62447c0d301d5) (w 0x31c075489183e6 0x2256047809c9127 0x1a44bc2e90839 0x3aa44cc6310c5e)) (q (w 0x103c430489b80b6 0x227e02f834e913b 0x22863af82e90ecd 0x165a451c6690d85) (w 0xba43b948a58a72 0xf142cb48a78ef6 0x5b444382609153 0x8a411f4887823e)))) (q (q (q (w 0x22b614185cc9157 0xd42457c1650359 0x682458c05f07ae 0xf5c1a6486790ce) (w 0x198e33181a09167 0x135a45ac5b3049d 0x1a3c1b948b78b56 0xa7c14c81ac8d1f)) (q (w 0x22ee174834c9173 0x221245ec5c50489 0x2e437c48858412 0x23060e18240917f) (w 0x1b4a461c07d039d 0x1fd2462c05f00ba 0x13aa317c6310c5e 0x34412a46318aa2))) (q (q (w 0x16bc30d47f58bca 0x18ac3148006918f 0x18ae16387f48c53 0x10ba3fac475095d) (w 0x35407548c9818e 0x17ac15a82549197 0x9542d4824c919b 0x15a415888a2849b)) (q (w 0x95630b861b03ba 0x228e21985b504a5 0xaa2467c30709d9 0x612468c1cb04fe) (w 0x1d62469c05f025a 0x173246ac74d0912 0x208a46bc40d0462 0xad443a48238bca)))))) (q (q (q (q (q (w 0xa1c14285cc91b3 0x236e10382d8850b 0x2376276839509d5 0x186a46fc4090845) (w 0x238e24e88e1857a 0x61a472c5b309b1 0x127421748e780be 0x16c427c48e98636)) (q (w 0x2e437a48eb8866 0x23be2ad861691db 0x23c60d181a50595 0x39e005800901cd) (w 0x237a479c27b0551 0x128422048df889a 0x104422348f5881e 0x1b6a47bc5f101c2))) (q (q (w 0x13ea47cc05f00b6 0x1b2433c48fb8992 0x98a47ec6990cf3 0x15e247fc0470092) (w 0x159c41649018776 0x16c427e49038aca 0x241e2668508920b 0x13e2484c55b09f5)) (q (w 0xc4c288490b8b56 0x1efc24e87e6921b 0x24461fe8432921f 0x244e264831b09f9) (w 0x185a48ac9050865 0xb8c26d49178ab2 0xc6c482842c9233 0x246e2a2860c920b)))) (q (q (q (w 0x24763d7855b0f55 0x10ca427c5d9109d 0x78441d491f8636 0x2486022850c9077) (w 0x1a491c5ed0a21 0x17b428646378c6e 0x1632492c4cd0a26 0x178c471492787b6)) (q (w 0x24a613d82ca91c7 0x97a495c1410485 0x794131492d83d2 0x992497c22904ca) (w 0x24bc49449318bde 0xcd41b5492984ca 0x230646082429267 0x1b9a49ac55b0b11))) (q (q (w 0x40a49bc209040e 0x132427e49398056 0x24f62f986109277 0x24a611489290481) (w 0xd3a489c5e71225 0xbe4274493f8636 0x133428349418a8e 0xac0e281449287)) (q (w 0x14dc30141c5823a 0x15de29985768c07 0xcfa1a1c2dd0685 0xb84267433f85ba) (w 0xcf616e833c899f 0x1052184c2db0611 0xb6c188441585be 0xc2e16d830a8623))))) (q (q (q (q (w 0xc3a186c2db0619 0x1144224430f85b6 0x5ce08f81728893 0xd020bac11f02e9) (w 0x14cc2bc434185ba 0x155629885548af3 0x5122abc5310aad 0x4740a14145823a)) (q (w 0x51e08e81468287 0x15ea0a4c11d0291 0x181c468457b8a66 0x20ee08e883a91a3) (w 0x56a299c5331201 0x45c0af415b822e 0x57608b815c82bf 0x4ca113c119044d))) (q (q (w 0x45409a4133822a 0x1fae2f387ea826b 0x21ea3fdc5e10ff5 0x34c474487b8bae) (w 0x233606e88cc91d3 0xeaa443c5ef110d 0x5404143ab8932 0x24062f3891e8107)) (q (w 0x1a31ac635000d 0x18cc003462d8c5a 0x18ce32f81a0800f 0x68232fc6610341) (w 0x19ac11341a18cca 0x19863458372844f 0xdca332c68d06e5 0x1a4c1b9466b8d22)))) (q (q (q (w 0xdce34a83728d17 0x132a346c6ad0995 0x1b2c2fd44cb8d56 0x17ee36685fa8d23) (w 0x1a0232ac6c70ca9 0x1b1c35c46818d8e 0x18ce36386328d27 0x132a330c6c70cc1)) (q (w 0x1b2432144cb8d8e 0x1a5636486b08c87 0x197a316c6c90c59 0x1b24332465f8d92) (w 0x193e362864e8ccb 0x19ea32cc6c50cb1 0x1b14342467b8d8a 0x1e35f80068d0b))) (q (q (w 0x19aa0d0c6bf0341 0x1aa431f466b8d7e 0x192635486488c7f 0x1a1a33ec6a90cf9) (w 0x1aa434e46878d52 0x1a9635486a48d3b 0x1a2a31ac6a90c69 0x19d4329468b8d52)) (q (w 0x192e33a864a8ca7 0x19ca32ec6750cb9 0xdec00d46738cea 0xb7e16f801a86f7) (w 0x6a16dc2db0035 0xb7400d46758e2e 0xb86170801a85bb 0x6a1bbc3770035))))))) (q (q (q (q (q (q (w 0x1d1c00d437f86fe 0x1aae3c2801a8d53 0x6a356c7870035 0x1e4c00d46b18f22) (w 0x1afe3c7801a8d73 0x6a362c7890035 0x1e3400d46c78ee2 0x1b2e3c5801a8d93)) (q (w 0x6a366c75d0035 0x1bdc00d46d98db2 0x6600c83808037 0xe0237bc7190701) (w 0x541c0400f801e 0xe0639a86f6802b 0x19d2267c123099d 0x48c17046758226))) (q (q (w 0x1a3608d868c85c3 0x1aa2265c11b0995 0x1c7435546a98e1a 0x1ab639086ac8d57) (w 0x1ae2358c73d0d61 0x1ce435f46b98e82 0x1b1639286c48d7f 0x1b22363c7150d8d)) (q (w 0x1ca436546c98e62 0x1b3638886cc8d97 0x6a368c6d10db1 0x221c12e401b8dde) (w 0xeae2f183aa84bb 0x202a041c0090105 0x4b426f46d9856a 0x1c5e41982388def)))) (q (q (q (w 0xbf416f4719825a 0x1cd62108427081a 0x94238cc5d70e31 0x14323a3c2b501ba) (w 0x1dc60b4875d8bde 0x1e162aa81cb0c1d 0x108421383950b86 0xaf41694787900e)) (q (w 0x1ea23c5c2930f13 0x20b23c6c5d10b9e 0x136426d81b5071a 0x101c18e88988f1f) (w 0x1da23c8c431085e 0xb5a3c9c76b0ab6 0x4e41214807841a 0x182a443c2291067))) (q (q (w 0x173c3e947858f0a 0x25161f284bc923f 0x251e2e785d30ecd 0x82e105805b0311) (w 0x252609685d70471 0xb624a5c2e30849 0x1004432494d8516 0xf5c1a9494f8806)) (q (w 0x254e1e884b292a3 0x20da4aac1c70aa9 0x706309860f0382 0x20de0a7815510cd) (w 0x255e10488630f65 0x12ba4acc0cb1131 0x344128495b8922 0x21b6436861892bb))))) (q (q (q (q (w 0xdca4afc4831095 0x161a4b0c3cb07a2 0x170c22349638a76 0x259e0a988fa92cb) (w 0x61a4b4c485095d 0x20024b5c0eb0496 0x25be163896d81a2 0xb624b8c20910c5)) (q (w 0x25d614589738412 0x25de08b81150305 0x150a4bcc0b90e11 0x9424bdc68b0d6a) (w 0x18da112c0cb044a 0x3ac05e80b1019e 0x144058863692fb 0x25a24bfc97d00ae))) (q (q (w 0x26064b0896988de 0x12ba4c1c46f0839 0x261e23789858906 0x16324c4c15f0305) (w 0x25fc4c0498b9092 0x9424c0c98b12ff 0x494122498b8b6a 0x25dc3138980931b)) (q (w 0x255e4ab857d0952 0x19c24c0c5ff0c1d 0x254a338c2970342 0x1c322495388e6) (w 0x26462278420931f 0x3aa4c2c4711309 0x4bc179499381a2 0x26562e784d709b2)))) (q (q (q (w 0xb624cbc2b505ad 0xbc1864999852a 0x17142278395048a 0x183c3098421084a) (w 0x15f425486270812 0x18bc331495792ae 0xb5c15682b312d6 0x2b44bb82d9052a)) (q (w 0x25ae0dd86708c5f 0x255e4ab88630f81 0x255a4cdc0ad0c69 0x16bc1274957929a) (w 0x17c1748352933b 0x3c00a86b8933f 0x1a404f49a18fc2 0x14e42c3409f80f2))) (q (q (w 0x2696161861a9347 0x3aa4d3c5f70922 0x26ae02889a9819e 0x45408d84d90e55) (w 0x3440bf80ea935b 0x26c605c86fc935f 0x25624abc20912ad 0x17c075495981aa)) (q (w 0xf5c4a583529367 0x26443cd49b580be 0x26de227881e9323 0x3aa4dcc0e30d71) (w 0x123c25849bb82fa 0x162c1d684b0937b 0x25fa4dfc96106e6 0x57a4bfc4b312ee)))))) (q (q (q (q (q (w 0x4a40c184d90992 0xa5c02881990a7a 0x26fc32e867312fa 0x254c119897f08de) (w 0x9c415a89770172 0x247c3e982d905ae 0x247e4ab82090f62 0x10244da89b70f41)) (q (w 0xbca48fc91f12ae 0x25f60c484df00ae 0x1efa4bfc2b905ad 0x186248fc957123e) (w 0x187a4abc1d503ae 0x18a24dac1d503ae 0x3ac0c28117007a 0x16c05e80b109aa))) (q (q (w 0x1a7420083dd083a 0x150435786b50cc2 0x12cc25783890742 0x18642ac859889ab) (w 0x1a5c4b48660937f 0x33c432469787ba 0x270e33286989383 0x91c122822904d5)) (q (w 0x3ac01e8184938b 0x270c1ee49c780a2 0x1a5e10386969393 0x272e33086af0a81) (w 0x225a4e6c1b50712 0x6d44e684d50802 0x135625984af0742 0x12bc1d082ef0d2d)))) (q (q (q (w 0x135443f82e90966 0x61226ac91f0b9e 0x6d44e5469780ae 0x74c4ce8956939f) (w 0x15a430b499d83aa 0x137a4e8c5ab0992 0xcc422049d38046 0x6d42a049d58bda)) (q (w 0xe8424289c893af 0x18dc33f49d9868a 0xb4a4edc02305e6 0x8a4122828b020a) (w 0x4940bf878301d6 0x27641c2838909be 0x5f412949d98b9e 0x4bc4e949dd81d6))) (q (q (w 0x32c06a862d13a7 0x26b44ca85b313ba 0x1a6433c869513ae 0x277e2ef85cf07ba) (w 0x135c2d980d113b9 0x177c4ef83850712 0xd141d085cf13b2 0x135448f8491040e)) (q (w 0x264a26ac4af0966 0x12144e5499380be 0xbb443249d9836a 0xa2c4e2812509be) (w 0x121408280cf05a6 0x3ac05189d9135a 0x5dc3d1805f079a 0x12441d085cf123e))))) (q (q (q (q (w 0x41625984af09aa 0x13f226ac5690c31 0x38435849d98b66 0x74c12649dd81c6) (w 0x9cc2db49e183aa 0x45c08a818493c7 0x23f647e83dc93cb 0x13f24c7c98f0189)) (q (w 0x74c47d49e7807e 0x132426c49e983ae 0x13e24f6c5cf13d7 0x18da1d6c3a7075a) (w 0x5fc09780eb0146 0x279e01e89e693df 0x135a4f8c38505e5 0x17c0c249f38992))) (q (q (w 0x18a44f7869693eb 0x1a3a34bc6af0d6e 0x26ac4f749f7878e 0xe2c1c784de93df) (w 0x2c4056847c93f3 0x19ac44c86a313f7 0x106c26b49fd8d1e 0x183a4cac5cf132a)) (q (w 0x273a4ffc2450b8a 0x1aec26a4a01871e 0x16ac41686650562 0x173c4fc84d913da) (w 0x19a435b44d58bb2 0x11c40624a0393ae 0x16ac30b40c588de 0x20b41e383a3132a)))) (q (q (q (w 0x19a4322867f018a 0xb4c1588a030342 0x3ac05189c50516 0x49408a817f025e) (w 0x7f40fa81770466 0x28162ec84b1070e 0x280c50082b112bd 0x27b42d58254940f)) (q (w 0x17642e78a0709b2 0x16ac50184d8940f 0xe8c30f86170562 0xe1c2ec85cf140e) (w 0x11d414b8788940f 0x1ad4339867d05e6 0x136c02f89d70d6e 0x46c0cf89e5135a))) (q (q (w 0xe1c5028a070006 0x247c11984910962 0x7f40fa81050b9e 0x15a426489948007) (w 0x17dc01f861906a2 0x27f435d867b0562 0x1764332868f105a 0xac42fb882a833f)) (q (w 0x12c45028a068ce7 0x11dc067898e932b 0x27024f2c0a308e6 0x28c22e8a0113a6) (w 0x280620d89da9383 0x135a502c45d13f9 0x1a8423e4a07871e 0x280417980ad0cf6)))))))) (q (q (q (q (q (q (q (w 0x270407546a18836 0x280619885069383 0x28262ed84c913cd 0x173c48f848f1381) (w 0x19924e0c17f020a 0xf7434c8643018a 0x282e20484248c87 0x1c32280c506e5)) (q (w 0x4bc11989ab13de 0x1e0bf80eb0146 0xabc16982750215 0x3164d588990cc6) (w 0x27042588007074a 0x4bc0fe81f5020a 0x27940bf80eb0146 0x8cc0bf812f01d6))) (q (q (w 0x27e45024007820a 0xbcc4eb84de8217 0x2c434c86790d2a 0x42c258864307ba) (w 0x17c2e789f9138e 0x27ea321c0eb00ae 0x275c35a86970d4a 0x190c1b886a109be)) (q (w 0x3ac02f805702fa 0x5f62e789f9138e 0x137c4f8846f0cc9 0x1a6433c869513ae) (w 0x57a321c9f907ba 0x1adc32b89d713da 0x61405186370c5a 0x42c32184b08c8b)))) (q (q (q (w 0x190e2ed893a8217 0x31233cc28b05a5 0x123c25883a50192 0x7f4322805f0216) (w 0x5f42e789f9138e 0x42e119820703ea 0x1324357865502bd 0x61426f84db13ae)) (q (w 0x27e408580570046 0x173c48f8007138e 0x263a003c1f5020a 0xab4169828f0836) (w 0x1adc4eb84df0cce 0x7f40fa86370c6a 0x227c4ef410b93f2 0xdc422e83290962))) (q (q (w 0x1ad434086a508fa 0x54c05a89d70d5e 0x2f4011818509be 0x5f4065810b00ae) (w 0x1c4d789c713f2 0x4142e7891f0466 0xe001873f040e 0x185a003c05f06a1)) (q (w 0x41624684b10746 0x12c2085c0a3131d 0xdcc24780c5074a 0xbc16d417d8c6e) (w 0xe96064817c86e3 0x20b2322c3d906a5 0xaf41c183c712be 0xd4c24885d90ce6))))) (q (q (q (q (w 0x1e6c3ea830d00be 0x282c227802f05c6 0x1cac1518421048a 0x2d40be46558812) (w 0x26420bec72b0146 0x1a0620480eb00be 0xd4432683c70cc1 0xfc4e3879b026a)) (q (w 0x5f44db800100a2 0x1c0423884770d02 0x8cc0fa81fd0caa 0x1a020bec77b0452) (w 0x271a0bec17d01a2 0x1cac1d24655931a 0x123c06243a5817a 0xfdc0e2809b010a))) (q (q (w 0x27f4058879b048a 0xe94075804d00be 0x7f437180bd0caa 0x7cc0bb820703ea) (w 0xa8c23784730e56 0x8a43e984750e02 0x10642db40858ef6 0x93c13b81530d1a)) (q (w 0x199c156822305a6 0x232a062c1fd03ea 0x177c06243a580a2 0x2f405883a50c6a) (w 0x5f43c687a9010a 0xc3e887d30e56 0x840c24085923e 0x12bc24887d4818b)))) (q (q (q (w 0x282a001c003010a 0x197433f408585c6 0x6220bec97d02be 0xa5a02bc12f00ae) (w 0x199c3368635015a 0x17c0be44198c66 0x60c0c489f913da 0x26ac20c81290376)) (q (w 0xb5c13889770b9e 0x206a0bec05705b2 0x23ea20cc409089e 0x25fc0be448f8bb6) (w 0x195616b82b50466 0x4a40dd841b09bd 0x9c44bb85cf0ce2 0xae423ac23308ea))) (q (q (w 0xc32a82d905ae 0x3ac01e810a8cab 0x282a340c977030e 0x4940c4468d85fa) (w 0x3d234bc9c50d2b 0x7140a281010016 0x1a96155861a8d43 0x1a5a1b8c11d06e1)) (q (w 0x1d407d46af82ee 0x18dc1b9863d08ca 0xf341e383d91132 0x12bc01e80a30252) (w 0x15c0c481870966 0x137a03ac05f01d6 0x226434d40fb824a 0x14402d83dd0162)))))) (q (q (q (q (q (w 0xe141c4887e88cb 0x11944a686ae8c7b 0x12bc1d0863d017a 0x173c48f89770966) (w 0x107401e894e88cb 0x18f41e380eb030e 0x45405e85cf06a6 0x1e3602f82e90312)) (q (w 0x23f249dc6bd0ad1 0x25aa47ec9f1070a 0x25dc0c184df03b2 0x18bc0af496b84e2) (w 0x76433184c90cb2 0xb5c4bb818309b6 0x49426f896b0376 0x1abc02d88fd138a))) (q (q (w 0xb6416b82af0516 0x15c2e781770466 0xc48f89ab0742 0x18be32a84af0966) (w 0x1abc340828b00e9 0x1954119862f00be 0x1d6001805712ee 0x94a317c5f70c31)) (q (w 0x1e34232468181a2 0x1d432a800308cb 0x195600c82dc80eb 0xc16b82bd0fa9) (w 0x2c4432400380ea 0x1d605e89691356 0x73a357c6c30ad1 0x1a3a0e7c07d0a9a)))) (q (q (q (w 0xf3403a478d8d0a 0xdca03ac99f078e 0x28c0858637130a 0x1324248825490cb) (w 0x15c26d81fd0b56 0xe7c1e68865025e 0xd3c1a985d9007e 0x1e9421382e30f82)) (q (w 0x115c02f80eb00ea 0x247c11984a90f2e 0xc3db85cf0e46 0x7d40fe866680eb) (w 0x7f40fa899490cb 0x4bc0cf80ea91fb 0x7d44e784d502fe 0xa8c4e2417f83fa))) (q (q (w 0x27e437e819f824a 0x12340bf44d588ee 0x5fe47e84ab08ba 0xb5c15b82bb02f9) (w 0x8cc3df84d502fe 0x105c2e7872302ee 0x135615d82d682fb 0x23f62b8816d0a11)) (q (w 0x247c3e0817d12b5 0x11d20bec0030f6e 0x5fc16c82d70576 0x27220bfc72308e6) (w 0x12cc31e82070742 0x261c0bf8465095e 0xd140be87a50f82 0x1edc2e7891f00ea))))) (q (q (q (q (w 0x177c4b340038006 0x3c00a86c480eb 0x15a20bec7bb0032 0x5fe30d861d0bc2) (w 0x17c419980e3088d 0x11d60a5818488cb 0x1aec15885f702fd 0x10720bfc665105a)) (q (w 0x169430e47bb8802 0x17fc308461d8c3e 0x247e176834e8c3f 0x61223ac12508e9) (w 0x10244ea496782a6 0xcc41b5496b889e 0x22624c8c51912fb 0x26564d580b1017a))) (q (q (w 0xc324d5c01506e1 0x120c34549af801e 0x120c34749c1891a 0x216428749c7891a) (w 0x10044c148598ade 0x273e15189fe9307 0x26863f080191341 0x12c24eac5e50c31)) (q (w 0x47411f49df87b2 0xc4c225423f8242 0x171c28649e5818e 0xccc32a49ef8896) (w 0x5435f46558656 0x20024fdc7dd0032 0x5ca400c2b70bca 0x2816286850703d2)))) (q (q (q (w 0xd8a267c535099d 0xd8a1b5c36b0052 0x38c22145358622 0xedc2bc4a0d8666) (w 0x191602e8644941f 0x28461a683a70961 0x284e3a882690ef5 0x3aa508c3c71421)) (q (w 0xa2c1224a1580a6 0x28664f082d6942f 0x34408b811904a5 0x28764f482d69437) (w 0x287e06882b504a1 0xca2510c3c71379 0x288e1a9834d00a6 0xc921d6c3ad0961))) (q (q (w 0x55c1274a258082 0x94a513c5e90566 0x198c31a895902b2 0xe7c27c4a298cce) (w 0xeb61d68a2b8746 0x2872516c1250485 0x80c16c4a1d8572 0x28c60dc8132945f)) (q (w 0x13ea514c5e91451 0x29407a4a338ab2 0x28de24584ae946b 0xb4a51cc2fb0289) (w 0x18843054a3b856e 0x28fe2a2860a947b 0x2482520c2e9069d 0x14e426b40438086))))))) (q (q (q (q (q (q (w 0x290e1eb84b09243 0x28e2522c4910fe9 0x17742184a3985fa 0x29262058424948f) (w 0x13aa525c4911485 0x12c2526c549027e 0x175444b4a4f8916 0x294626684ea912f)) (q (w 0x24b2529c3fd0861 0x1024223492d83da 0x28e651c842694ab 0x272a52bc5610c2d) (w 0x296e26d8a598372 0x1e4406680d70c6d 0xec252ec68f06e6 0xeae2b083150756))) (q (q (w 0x136a1d8c5e111dd 0x12443ac48ef85d2 0x298617d841e94bf 0x114c51c4a6388a6) (w 0x2996226881e9473 0xdc2533c3f30b39 0x10941238241045a 0xfcc22884bc94d3)) (q (w 0x29b617e842694d7 0x29be31083f90985 0x12fa538c32d0a0d 0x2802539c4a307c2) (w 0x81c4314a758bda 0x29e60e3814294ef 0x109240dc5ed1035 0xdac29a4a7b89ce)))) (q (q (q (w 0x299c1f984510a96 0x29f610e8a1e8a6b 0x29fe22283b9088d 0xb5a540c21d12b9) (w 0xb1c5404a83840e 0x11c2224a818bca 0x15142754a858882 0x2a2618584ec950f)) (q (w 0x3aa545c47f0979 0x113c4104a8d80ba 0x177c3ff4a8f8812 0x2a460a5824c8fff) (w 0x2a4e120818f0489 0x1d1a54ac28b0fd1 0xbec21347478bbe 0x2a662068420952f))) (q (q (w 0x13b254dc1cd0aad 0x12844264a9d899a 0x2a7e15b82d0909b 0x2a862f683310a1d) (w 0x2a8e10e82b704a1 0x162a552c1cb0aad 0xa8c4144aa78412 0x2aae2b985949553)) (q (w 0x1112556c2ab05a5 0x29e42744aaf881e 0xdb253cc5c709da 0x18844144ab187e6) (w 0x2ad62f882669567 0x129255bc16904c5 0x8a41214ab986f2 0x2af632c815e9577))))) (q (q (q (q (w 0x2aea55fc2690481 0x912560c2690276 0x1a41b24ac38546 0xdac1ca8310958b) (w 0x200c129431186c6 0x3c00c86ac958f 0x3fa3d6c7ad002a 0x78c2bc4ac980fe)) (q (w 0x59410881949597 0x2b3e2f7825e959b 0xdca568c3ff0865 0x1062569c38f08ba) (w 0x17bc44044198bda 0x2b5601781429103 0x13e427e81db02b5 0x2b66266877095af))) (q (q (w 0x187e0d688790c3d 0x213256dc40d0c71 0xfac00a484d881e 0x200c1284add87c2) (w 0x27ea401c0d90bd6 0x10c23eec7dd001e 0x27ee1ff85dd01a6 0x2b6256fc55309dd)) (q (w 0x1042194ad98a2e 0xc9a570c0df04a6 0xaf44294ae3873e 0x223a572c49d0bb2) (w 0xff42db4ae780be 0x2bae484872e95d3 0x147c28a8aed8e6e 0x27d2577c11b022e)))) (q (q (q (w 0x2bb2578c115022e 0x2bc438585170a42 0x46c08b8aef0e36 0x38c4174aed8bb2) (w 0x46c08a88ee905f 0x1c6c28e8aea95df 0x1bb44c2873e95d7 0xe3418b88431396)) (q (w 0x176c4d684db09fa 0x1cac38d872f0b9e 0x15f429085250a36 0x66c08d8115022e) (w 0x210e134873b0452 0x17645758a4b0e6d 0x1cfc39b811b022e 0xa2c3c448439086))) (q (q (w 0x1a741d683dc95d7 0x150428c86b50e5e 0x46c10484b10e6e 0x2bc438d89770336) (w 0x45408b818500b6 0x1ad649e86168337 0x1364244838d0335 0x1cac00185cf09b6)) (q (w 0x1c2c39f85d915da 0x66e08d81151086 0x14e43978a330b31 0x1c6c2e784d90a32) (w 0x45c5768af10e56 0x1cfc2ec811b022a 0x1c6c39b83f30c42 0x25dc57881f30412)))))) (q (q (q (q (q (w 0x210e0cd87270e76 0x1c8a49ec44d0845 0x244c171871f11be 0x1cbc2e784db15de) (w 0x149428d872b0e36 0x46c08a81170a42 0x1cfa0cdc19b0e4e 0x21cc1694a3395da)) (q (w 0x17bc0b4825f0556 0x9a411483450a4e 0x210c3858a330336 0x13ec2ad873e8a4f) (w 0x1c6c28e872f0bb6 0x45c0cd87370a4e 0x66e421870b0236 0x1cfc293c0d315c9))) (q (q (w 0x19d409c81909087 0x24bc12f80e103c2 0x9a4417819b02c2 0x19d20f0c2290be2) (w 0x9a441780e11066 0x210c39182290be2 0x21ce13488869067 0x2ac14088c10359)) (q (w 0x99443986750822 0x17c441781e11066 0x1ccc08988430e46 0x241a0f0c2690452) (w 0x151439d426582da 0x62417c72b0503 0xdc417c84111112 0x20ce2a284eb09d2)))) (q (q (q (w 0x26b240ec81d0861 0x173c41742818502 0x14e410487370502 0xa060f0870b12ee) (w 0x11440b888330c49 0x13344c8856f124a 0x13ea312c5f10662 0x1564312872f0bb6)) (q (w 0x1cdc1fb859d0b2e 0x46c39981170412 0x1c2c0cd822903e6 0x11441b6462583c2) (w 0x1c9c17183f5105f 0x1cac00185cf09b6 0x210c39182810c4a 0x2bc402d871b0d9e))) (q (q (w 0x45c4bb8185009a 0x1c2c0cd811b022a 0x6433a419b83c2 0x286a0f0c00f002a) (w 0x66e0cd87130bbe 0x2002140c13f0c61 0x2982312c0d10922 0x184233ac409089e)) (q (w 0x133450048338516 0x46c08b8908910f 0x14241dd833c920f 0x25de17d84249213) (w 0x14324c8c9090ee1 0x1c3a500c16b066a 0x155250dc19b017e 0x10920e6c399039a))))) (q (q (q (q (w 0xa2c11c4a338b86 0x2bb61c3847c95cb 0x1312577c489095d 0x1bb2579c3f308a6) (w 0x16b443746ed816e 0x992082c105073e 0x174c4d642658bde 0x7824d6c19b0e1e)) (q (w 0x176c48341e18e66 0x2bd62ef8874920f 0x78257bc0bf0e3d 0x16542ce85730722) (w 0x13a401781430422 0x17f4152887909d6 0x151451f88290b82 0x2be60cd87330226))) (q (q (w 0x174c08a811915c9 0x141a57dc19b0e1e 0x6b40f083370aea 0x2bec30985510a9e) (w 0x17f439f89070e5e 0x44c2dc85c10bfe 0x1cdc42187230e66 0x2b94307411395f2)) (q (w 0x174c08a81190226 0x1372089c19b0e1e 0x1c7c204842505c6 0x1c8c08d8115017e) (w 0x66c38785d31086 0x1cac57d86130a72 0xfbc2ce41138226 0x44c37644dd8a96)))) (q (q (q (w 0x1caa089c19b0e1e 0x2bc438584db0a2e 0x1084171844f0e36 0x2fc38f84091416) (w 0x210c391811b022a 0x44c0cd870f0ba6 0x1cdc483873e8227 0x1082089c1130e5e)) (q (w 0x14e44d646ed889a 0x8e414586131052 0x44c2e981150232 0x44e39d819b0e1e) (w 0x1c4c0f0833715b1 0x282c42d85fd0602 0x46408b85450c22 0x165a389c8430e46))) (q (q (w 0x17f42ac81e107d2 0x85c397861109f6 0x148438985450602 0x136c322872b0d9e) (w 0x176439d8a0b05c6 0xa2c08d81170e7e 0x1c9c08a81190472 0x1c2c05f871f089a)) (q (w 0x66c38785d315e2 0x113431388430e46 0x210c39180bf0e3e 0x44e089819b0e1e) (w 0x44c38d844f15ed 0x66c38788430e46 0x286c40f871e8227 0x44e08988430e46))))))))) (q (q (q (q (q (q (q (q (w 0x27e08683f5013d 0x29ca08ac3991535 0x146c566411788a2 0x46e0868ac88233) (w 0x1bda0cdc4530e69 0x16144e641e18bae 0x16162ea887e8733 0x267231ec5d50c79)) (q (w 0x179c47546cf8bca 0x1c2e2ee8ad08def 0xeaa387c5eb15c1 0x17ac56343ab8932) (w 0x1c6e2f1881c8e27 0x1ca29ac6210a69 0x143a038c0710012 0x2142039c50b0b76))) (q (q (w 0xe1c31e450b8bc2 0xeae1e483aa8a1f 0x18f6237847306e5 0x266a38fc4c910f5) (w 0x29ea391c113016a 0x183c30989ff0b86 0x644d547278546 0xd742cd85730e57)) (q (w 0x1554186818f031a 0x6b40178395028a 0x71c21084250482 0x17142ff85fd023a) (w 0x27fc30985370b86 0x40a0c6c2a3106a 0x736309818f839a 0x9c405189e710cd)))) (q (q (q (w 0x94c0c1823903aa 0x54c2f4821d10ea 0x6cc11c435d8226 0x54c10e835d0306) (w 0x15aa1aec185003e 0x44c35e86630a7a 0x55402881848e5f 0x1cd62fe88348e67)) (q (w 0x10ca39bc3950c25 0x179c18d8407019a 0x9c4139824e8e77 0x75445a84fa8e7f) (w 0xc6c27c481d83ae 0x184a428c4c91087 0x12f2433c54d0542 0x108243dc3f308a6))) (q (q (w 0x15b243fc42506ae 0x6c409a48b583b6 0x1c4e06c871291d7 0x1f02483c30d0849) (w 0x1e0a4cdc4910916 0x1dda4cec5d90bbe 0x214a4d5c5dd0bbe 0x37606e849d058e)) (q (w 0x136c26b81b90a81 0x162a2d1c5b10b46 0x295a429c1d303b6 0x25ea2d3c5ad0b4e) (w 0x26b62c3858b036a 0x20b24e6c229157d 0x136c26c838d0a7a 0xcc447a4a1b8226))))) (q (q (q (q (w 0xbf456248f58bda 0x17d4249861694af 0x34c24e871a94e7 0x34c24a84309537) (w 0x1ffe3ff8618957f 0x18dc562c689064d 0x2c4075803b017a 0x34c1ff880d0226)) (q (w 0xfc41f3800e958f 0x2b362e384249593 0x2b462588387095d 0x240a12ac11304a9) (w 0x44c41b49038226 0x1e3e089878e906f 0x18b2314c1130c51 0x44c4a7462d8226))) (q (q (w 0x18de0898636929f 0x18d244cc1131131 0x44c33346358226 0x19a608986688ccf) (w 0x18ca331c1130cc5 0x44c32f46338226 0x68608981a08cbf 0x5fa3c8c1130f21)) (q (w 0x44c416417f8226 0x21960898864905b 0x2652338c1130ce1 0x44c4fe49958226) (w 0x263e089898e93fb 0x276a085c1130215 0x44c50149db8226 0x256608989589407)))) (q (q (q (w 0x2972514c1131451 0xf1c41641138226 0x102417d893c94bb 0x16a62d488c6927b) (w 0x231e31a865b02b9 0x2bb4570c66b0d45 0x221e28a888695cb 0x1af2576c6350ccd)) (q (w 0xea418e85691132 0x20b2578c7eb10de 0x10c2101c9c90406 0x145c2844af781b6) (w 0x22a257cc4cd02d2 0x3d408048a983e6 0x165a015c00b0056 0x56a07ac1c7037a))) (q (q (w 0x162a080c6630cb2 0x543654afb87ae 0x1f1e3e38019001e 0x2bf62a583ed0b25) (w 0x111257fc63706e5 0x2c0620885f101c2 0x2c0e2ec85db0fb5 0x1cc457c11f115d)) (q (w 0x2c1e0678898960b 0x2c262e981310471 0x17b40b5833b0a19 0x121c240868e82d7) (w 0x2c362f1895e9617 0x2ada587c2e515fd 0x5a42884ab78bde 0x2c4e0a585109623)))))) (q (q (q (q (q (w 0xcf258ac5ef15f1 0x1242834b17808a 0x54c0c34b198a12 0x2c7624884ac9637) (w 0x1c4a54dc55b1535 0x177406e471382a6 0x2c7e189807281bb 0x2322562c6371589)) (q (w 0x17bc28882670626 0x2c860a588e69193 0x2b562758ad509d1 0x218a591c94f0839) (w 0x16a41274b2583e6 0x3644c5880c849f 0x2c261488b088b53 0x1092593c1f3107d))) (q (q (w 0x8a412f49199232 0x190c215824c9653 0x2cb601081329657 0x2cbe0db81bb09b1) (w 0x20b2598c02d0ff9 0x276442d4b3383ba 0x6224ecc5e102a6 0x37c48a412b8256)) (q (w 0x6dc16c40df8646 0x2cd63278662922b 0x2cac3894b378266 0x17c0c4471382a6) (w 0x17444984429657 0x2cee31086129673 0x20b259ec1250471 0x8dc16c455f8abe)))) (q (q (q (w 0x2b5c31a865a967f 0x14f429d882c9683 0x2d160578a289687 0x135a59ec21b1679) (w 0x2bfa518c4db1462 0x19fc17a4b47815e 0x7f40c44b498c6e 0x270c1ef4b4b8252)) (q (w 0x2d361e28a4e9387 0x2d3e09782f109b5 0x2d460aa83230c85 0xf341a9838b0965) (w 0x2d56575861096a7 0x1f7c3f085310a6e 0xb9c50384b28a63 0xac43174537879a))) (q (q (w 0xe7c2d3842c8fbf 0x123c0bc89ea8b4f 0x2d5e4ca86628fc3 0xd4a5acc9950d1d) (w 0xfd425f4b5b80be 0x2d7e334896096bb 0x54633181511131 0xb6234ac05f0d29)) (q (w 0x35c31b4b619066 0x158c3314b63819a 0x2d9e10282d096cb 0x161a419c83305a5) (w 0x11cc2594b69871e 0xec01c88a296d7 0x197c32b48a381b2 0xe841d3834c96db))))) (q (q (q (q (w 0x2db65b6815c96df 0x2dc615d82b10ccd 0x242e2ad890b0ff5 0x40a5b9c5f70ff5) (w 0x54c4664b758102 0x7d45688a5c919b 0x16ac27d4a5d83fa 0x2de62ad83b116ef)) (q (w 0x37a5bdc3a31059 0x77427d40df82b2 0x5e411c415983b2 0x2df610e82d110ea) (w 0xd725bfc1bb0b19 0x205a1aec12d0992 0x30c44c481785d2 0x1a2c09486668187))) (q (q (w 0xec02081869703 0x2dc25c2c3271707 0x2e2616c8b87852a 0x76413881b70ccd) (w 0xb640c381890c6a 0x2e2e07480d705ae 0x24560c189150269 0x2d8c31b83230865)) (q (w 0x2e3e22e87ba971b 0xc8c0c380370e15 0x9cc168403782aa 0x135a113c22704f2) (w 0x1a3c177841d15a6 0x1fb421983a708c6 0xffc2ee85d11716 0x89c2db80b1017a)))) (q (q (q (w 0x17445c686351132 0x2c405e83ff0bba 0x20d201bc4c9006e 0x281c20e42798c42) (w 0xea42b5446385de 0x27b40bc88fb0c86 0x27a435b86c313ae 0xdcc2498672940f)) (q (w 0x23ec2b286671723 0x281c4eb89ed02f2 0x17745c686350d6e 0x275e5a881f503fa) (w 0x11ea4e7c621139d 0x275a23dc66b0d46 0x132423180370412 0x8cc01bc3ff0ba2))) (q (q (w 0x10ca351c0b1017a 0x275e5b186371706 0x6740ec8297059d 0x3a45a5818702be) (w 0x10cc1d38326833b 0x10cc1d38b84859f 0x1a245c583ff0fda 0x2f41ff85dd13ae)) (q (w 0x6743f643278162 0xdcc337865708ba 0xc7418a88990c5a 0xba444b850f113e) (w 0x17744eb8327133e 0x2f405c823307fe 0x34c167419d8162 0x177431b868913f6))))))) (q (q (q (q (q (q (w 0xb3e05880bd07fe 0xb3c337c051111d 0x18dc34f83de859f 0x143c44f831d062a) (w 0x2f4167899f05d2 0x674103857d0162 0x143c22e89fc833b 0xffc4cf8897063a)) (q (w 0x612167c3a7017a 0x10438287e3033e 0xc9c562820900a2 0x34c21983a7059e) (w 0x2c405e83ff0bba 0x1a8c0ce80b913f6 0x2c405e8036833b 0xe7c237868e806f))) (q (q (w 0x12c42168ad1095e 0x12ca0cfc3ff0bba 0x121c585863d0a1e 0x35c5b18899033e) (w 0x14402f8ac4833f 0x1fb421980eb090e 0xdc1ff85dd033e 0x2c405e8233033a)) (q (w 0x6762938758806f 0x4a44f64037806e 0xacc15b872f0cc6 0x1c4c03a8899055a) (w 0xb3c562407596a2 0xe9405880bd074e 0xe9c05e80b100ea 0x3643f683ff101a)))) (q (q (q (w 0xde01b819d0bba 0x6140c481d302bd 0x10cc020818480eb 0x29ca0cfc0d700a2) (w 0x188455442cf8bba 0x1f543e687e5062b 0x11be0cc815e864f 0x67a243c209030d)) (q (w 0x194c4eb863711d6 0xb4c13a81068d3f 0x7d44328089055e 0x13d42fd85b68113) (w 0xb5c48a822704e2 0x16c55f808905b2 0x194434f89950c82 0x10cc0288ac50c6a))) (q (q (w 0x2c405e83ff0bba 0x223c02f82330ba2 0x17c0288ac5119a 0x2f401b849d111e) (w 0x34c21983a70162 0xde4fd83ff0bba 0x2260c288eb030d 0xb5a01bc0370339)) (q (w 0x1dba113c8651712 0xdc4fd80bf093a 0x14641f98362806f 0x13d628c836284eb) (w 0x16de2a2851f0b39 0x17ee190814f1059 0x1432320cabd0cc5 0x14e407d469f82e2))))) (q (q (q (q (w 0x31207dc61313fe 0x840c440c5803e 0x188407d46a3803e 0x1c243f283270546) (w 0x195c03a40fb8f9a 0xc9e2fb89a480eb 0x186a389c5630c39 0x198a397c5f704e2)) (q (w 0x198a0fbc20103ee 0xb4a100c2af0572 0x7f44cc47ed851e 0x36e06d8432919b) (w 0x23ae090811f04bd 0x24563b286210ed5 0x36a4cccb8705ad 0x19f432840db863a))) (q (q (w 0x275e2e084e8934b 0x281e266851309d1 0x1d9c3b488130ed6 0x6b629881ac9027) (w 0x972041c5310105 0x14c443c425d8a62 0x22e629888b890f3 0x21a241dc5311075)) (q (w 0x14c400748698a62 0x70629881c0801f 0x6200ac5310029 0x14c44d740198a62) (w 0x19562988654935f 0x187a539c53115b9 0x14c4564461f8a62 0x1cae298872a9553)))) (q (q (q (w 0x22ba564c5311609 0x6dc4c445318a62 0x26260bb8036915f 0x199a56ec00f0d99) (w 0xabc4324b058566 0x2e1600c86b09707 0xfac1f08a73001e 0x6400a86c8970f)) (q (w 0x2e341b94b89801e 0x2f420e80b105de 0x2b1c2ee85d107fe 0x1dba563c3ff112e) (w 0x5456e4b8b817e 0x2fc3b64add8032 0x2b1e24a8ac69727 0x2e5600780190d51))) (q (q (w 0xc24f3c9e715ad 0xec2194b9780f2 0x2c45b180eb0c6e 0xda5ccc5dd07fe) (w 0xe141b94b9b84d2 0x2e665cc8372973b 0x174420e80230936 0x2a725cfc49507fe)) (q (w 0x2a541224a9d8a2e 0x4ec29184ed0b92 0xbbc17287d30f42 0xb8c3ab8781173e) (w 0x26242e883ff083a 0x3c00a8b84973f 0xa341488666970b 0x1e0436c876c9743)))))) (q (q (q (q (q (w 0x12545cc4b9f973e 0x107405e82ef0936 0x1f6224ac5d107fe 0x1f4a5ccc14b0c86) (w 0x1d5c5cf84951582 0x2b1a24acb931312 0xffc3c1880d074e 0x57448087a2901b)) (q (w 0x18d415985230cb6 0x1c3c128825309da 0xa8c122821b0b92 0x1f5438480d90276) (w 0x2e405882e30f06 0xffc406841d0046 0x12544c485dd0ba2 0x215c3844037806e))) (q (q (w 0x125401b8b9b0172 0x48408e8242806f 0x1f403f855487ff 0x299a03ec1030c22) (w 0xdc5c544958a4a 0x3ac45189fc806f 0x4ec54e45c9817a 0x177423985c88e1f)) (q (w 0x203c1d380d908ba 0x2036157882c8b93 0x85610882150359 0x1f6a4c4c4c915ad) (w 0x215c3f34a9d95b2 0x2e2c3c189791736 0x1fa41118670958f 0x163410289e10e8e)))) (q (q (q (w 0x1dbc1c7838701f6 0x106c05c80bf08f6 0x172440780d9074e 0x1f9c01b845d0ba2) (w 0x5400d4037958e 0x183a07dc00f0032 0x14942cd441b90d2 0xdc4fd45c987e6)) (q (w 0x1d1e00a8b94806f 0xb5a407c229156d 0xda4f0c2b303f6 0x14e426c4037893a) (w 0x27ea55bc125093b 0x21a44554037806e 0x2b1e1758b0e93f7 0x2b5e05880bd0c6d))) (q (q (w 0x118a16acb2f05a9 0x14cc57c44638992 0x1e4a57cc5ef15b2 0x130a587c559162a) (w 0x16225c5c62107ca 0x15144eb4b938ac6 0x238a4ebca3f0a42 0x19643474b958bea)) (q (w 0xe1e1c3834c9737 0x1422484c9090a19 0x2e437f4b9f8a66 0x18c609b86309747) (w 0x6525d2c5710a11 0x13120b1c21102c6 0x28fa0cac62107f2 0x148427544c58c42))))) (q (q (q (q (w 0xde42534ba78a8a 0x18642ac85089753 0x2eb62d58a1a9757 0x2ebe2c683a30b11) (w 0x2e4a5d8c13d0615 0xc7457f4b9383f6 0x23fe47f82dc863b 0x8025d9c14b04a5)) (q (w 0xc8457f4bb59132 0x14cc3b84bb78646 0x2c161568b049773 0x11ea5ddc2bd109d) (w 0xc8c37b447b879e 0x2e9c39c432381ae 0x14e40f04ba7823a 0xcb42864bbd8c26))) (q (q (w 0x7160e288bc977f 0x210a45ec3cb13f9 0x15bc03948438bce 0x158c2b08bac9783) (w 0x2eb6193861d0c36 0x2f0e17f814109d9 0x16da5cfcb9f0a19 0xcb45e045b787e6)) (q (w 0x21c617c8870865b 0x29c25e0c54d0359 0x6f42754a718ade 0x17f430841bd95aa) (w 0x17fc47e81ac978b 0x144c5284bc78b82 0x2f2631a8ba094a3 0x25ea5e5c54f0c15)))) (q (q (q (w 0xe4c3c24bcd8712 0x276086809c979f 0xeba5e7cbcf0c15 0x18542c54bd18be6) (w 0x2f560fd8ba097a7 0x2af615c8abd0401 0x2af22afc55d0abd 0x22140c482910072)) (q (w 0x4b410482d905ae 0x2a42348414910b 0x2a611788810512 0x23d202ac055030d) (w 0x17b4443422f88a2 0x1056134880e8513 0x1372196c5190659 0x179455144698c42))) (q (q (w 0x203e0918ba689bb 0x23f22dbc6210b6d 0x146453848818bde 0x23d60da8a02910f) (w 0x214247ec405157d 0x17b44f748518bce 0x280e2ea8b4e93df 0x16a2482c5e71209)) (q (w 0x179412745a98bd6 0x37e2f580de849f 0x14d2538c5e116f1 0x55c40e45358b6e) (w 0x2a8e2ea84da903b 0x1ffa451c5eb1145 0x179c5c64abd8bb2 0xe861d085a68bcf)))))))) (q (q (q (q (q (q (q (w 0xd841af81630aa9 0x6b42108395061a 0x71c0a2823f0456 0x10942738a690012) (w 0x9042e286110b96 0x632004c2a3048e 0x17a440e41638e4e 0x8fe2f183a0831b)) (q (w 0x2f02123cbcd0b15 0x21e430786130bfe 0xd862b9859a86bf 0x99a1d0c2b71015) (w 0x16222aac5b90b8a 0xf8400745a78376 0x2e437745e987d6 0x17fc0e386a08e4f))) (q (q (w 0x207639a861313fe 0x1bc2534c00f0289 0x207441a4abf8172 0x714308481d8546) (w 0x1884151818f0206 0x228c075418f903a 0x20762f988e2838b 0xd561aa83910615)) (q (w 0x2b525a7c2bd0c39 0x70e2668a510386 0x260643489810359 0x15c408c8b171591) (w 0x170430741198352 0x2b560f68af89593 0x10b25bcc28d11e9 0x1a1c3458ae308be)))) (q (q (q (w 0x2b8c22f8af695c7 0x2bde1e5845f8d16 0x2e3617d8453084d 0x144c2a281c31565) (w 0x2f062b8859a974f 0xd2c089840510dd 0x2f5e2ee8059078e 0x2b125ecc28d10c9)) (q (w 0xea45994bdb8752 0x10bc38d84050fe2 0x12243398ad10862 0x5b40d64b338bba) (w 0x14e42bf86b497bb 0x2f7e0fa84d48d6b 0xb5a5f0c6210f99 0x2dc45eac2d317aa))) (q (q (w 0x1e603c810297c7 0x2f96266851510bd 0x2f9e2a7830109dd 0x2fa60dc81b10b19) (w 0x26425f5c3c70225 0x2dc24c8c1690bde 0x4f44674bed840a 0x2ee42844bef899a)) (q (w 0x5a42f78123034e 0x2b5656a8b149773 0xeec023819b0679 0x2ee65dc8ad9162a) (w 0xd7c10b83f91781 0xa543334bf18c42 0x2fb416c4bf3851e 0x170c51e4bed85a6))))) (q (q (q (q (w 0x2e82410c54b1042 0x2f8e5f18bed0332 0x12245f183cb15c5 0x2fde2d788e297eb) (w 0x2af42ac8b1f0b51 0x2a4606c8a9101b2 0xc321f3c3e70f59 0xe441d983fb1552)) (q (w 0x17042f98baa9553 0xedc2884b1f8b72 0xe445548531135e 0x10940e684c3054a) (w 0xa742e085c30bfa 0xe4626181cd179e 0x14241dd80150679 0x109429883010a1a))) (q (q (w 0x16e42e185ff0bfa 0x23224d7c517099a 0x17042e285f3122e 0x17cc2f186a50bc6) (w 0xefc1dc85108d4b 0x16e42e085fd094e 0x1e141ba8ba88773 0xa9414e85310772)) (q (w 0x26ba0e6c4b7039a 0x29ea14ec5c314c6 0x10c00a81930816 0x2be44c883bb03c6) (w 0x13342f78ad9162a 0x114c21043b98a2e 0x108420584a6896f 0xcb6229887b065a)))) (q (q (q (w 0x622253c10d14dd 0xb6a48bc05f167e 0xc041c080150032 0xb7c2124a6f860e) (w 0x2aa60b6835e94f7 0x2b442f18af717c5 0x2bbc2588a430912 0x47c5544aef8912)) (q (w 0xd44173831c9553 0x14c31a431d86a6 0x2cfe1868a3295ef 0x1c6c3c883a91275) (w 0x1dc249dc5e3085e 0x66c21083350b8e 0x2bc23b8c4530a3a 0x10141678b0d0576))) (q (q (w 0x12242f183c70226 0x1d6316807495e3 0x2f6a586c385069d 0x10bc38d805f00a2) (w 0x35c50a4ba981d6 0x10c40ee87f0942b 0x178e2f1893b0e36 0x12245a98af10961)) (q (w 0x266238dc0bb015e 0x219249dcbed0412 0x266616c82d30562 0xd1421481cd0721) (w 0x145c0e6c7870bde 0x1e1e08686ea8723 0xee430543918722 0x1334318829d1796)))))) (q (q (q (q (q (w 0x1e1c0e6429d82d2 0x10a402e8391053a 0x3ac02f8759068a 0x1fc59f41cd8f9a) (w 0x1e6081807900fa 0xb6416982050401 0x1e608680790516 0x99c0c98ba11679)) (q (w 0x2ee41dd8acb03a2 0x2b6458a8af915aa 0x22640b480790a2e 0x14c3ac86eb0c6a) (w 0x3ac026805f00ba 0x17bc1a284290ba6 0x149c38481cd0c4e 0x1e0c05780bb016e))) (q (q (w 0x149c3f280d30a4e 0x17c02988c680f3 0x202c12982b301d6 0x3642f580af0176) (w 0x1ecc03c84f3043a 0x1f5203cc527006e 0x1dc45c68759110a 0x13cc3c187410f46)) (q (w 0x149c03c87cd0a4e 0x1ecc29387e50db2 0x2fc203cc527006e 0x1743ac86eb0a36) (w 0x223c03ec74100be 0x149c05b80790e12 0xd7c0b7832c839b 0x7343a087a30336)))) (q (q (q (w 0x2dc21487090f9a 0x1ecc293807917c2 0x244203cc527006e 0x8745d941cd8626) (w 0x2b4401d88bc853b 0x23f451b80eb0962 0xcb6069848b086a 0x2b4401d839f13f9)) (q (w 0x23f451b80eb0962 0x10a44cd80d3086a 0x1e405d85dd0723 0xee6293876f00f3) (w 0x16342c5853f16c9 0x7de34781f7079e 0x2b44258898513ed 0x17ae2da82388a7f))) (q (q (w 0xb16162814d10e9 0x1b66104820d0da5 0xce428883c10095 0x1dc63c586f08097) (w 0x1c623c3c81d0c1d 0x23944a448858516 0x182c3e18539025a 0x252c38c48bd947e)) (q (w 0x1abe33486ae91cb 0x276a488cbf71291 0x102c20f49f78442 0x151428981c29597) (w 0x1bac1f485988387 0x7864a581e095ab 0x2bc61fe85b11231 0x1732022c0450105))))) (q (q (q (q (w 0x48409183810816 0x2cf657387a295f3 0x28fc4eb85fd14dd 0x23942e188bc967f) (w 0x170c29c81e0917b 0x2d96145860f0c26 0x127451e48bd917a 0x23944a485c30b66)) (q (w 0x107a24ecb65025a 0x12743ea48e58b86 0x12725d5c9470eb2 0xb8c44f45d78bae) (w 0x1f6c3d1831b084a 0x170c5318ba70eb2 0x114c59e4ba7947e 0x21ec3d14b3d8842))) (q (q (w 0x3ac218805f08fe 0x1d6459e83fd01a6 0xbb426d4b3d8bba 0x24fc3ed4bb3825e) (w 0xf942b985930a26 0x1e8c21282e314de 0x260402f85c314c6 0x219c3ac87410f46)) (q (w 0x170c53185fd0a8a 0x2aac0d6493f947e 0x17042ff8631042a 0x223a555c5210a8a) (w 0xc6c3ed4bb980ba 0x223c384842f00fa 0x1f623f80b701a6 0xa9c2538bb90dd5)))) (q (q (q (w 0x153403e846d04fa 0x17f42058a3d0c1e 0x21443ed42a78ede 0x11a42cc851b0ab2) (w 0x28f42ff821508db 0xa9c4d0854b07de 0x94a153c7d50f46 0x135c2d984c9118e)) (q (w 0x2b4451842505c6 0x177406c80eb016a 0x21cc4834bb98b9e 0x28f429c8bb90f06) (w 0x5dc1bc85fd0816 0x1f540b1870903a2 0x152c1f7846c920f 0x1f543d189071342))) (q (q (w 0x11b643389810422 0x11a4483c08b1341 0x84423684530a4a 0x1baa236c8671302) (w 0x223c384805d094e 0x1e8c3b7807d016e 0xf0c022834080fb 0x179c2308790808b)) (q (w 0x1b0c35e866516c6 0xbb4173856b0d76 0xc6c26b873b102a 0x1e8c3ed85cf0992) (w 0x166c29c851b0faa 0x74410885730b32 0xe742ee857d1302 0x1f43a0886707ca))))))) (q (q (q (q (q (q (w 0x70443c810e80fb 0x1d042e48211042e 0x1f4579887b077e 0xdd4046804480fb) (w 0x2aac59f404586fa 0x5bc19c85108383 0xf8425e416f8aea 0xd06402860e85cf)) (q (w 0x622230c09b0da5 0xb7a2e4c93711f2 0x219c4c045e78702 0xd760a9835c8f23) (w 0x18d24d0c38d05e5 0x8840118865033e 0x252438c85b5043e 0x1fc210fc5dd025a))) (q (q (w 0x24143f987eb0496 0x10a43a4875911aa 0x8862e9835d0e9e 0x1f6a1aec3b90f89) (w 0x22f43a745b58772 0x1d645b28948917b 0x76c3574a3d843a 0x1fc430e886f0752)) (q (w 0x122415b88770ce6 0x8741108b09147a 0x14e45a685928443 0x4b442889ed0ab2) (w 0x238a2c9c7590f46 0x1abe3a487eb0b5a 0x218c4af83ad0731 0x4b44f682bd149e)))) (q (q (q (w 0x177424484c90d5e 0xe66279852b0b26 0x14ae1cc82330b69 0x2aa43c486a5075d) (w 0x1d4c3a284890ee2 0x218c4af8a5c875f 0x164e24482bd149e 0x24442dacbd111c5)) (q (w 0x8841cc852b075e 0x8862e988bd0afa 0xe6624486730b25 0x1f0c3cd87510faa) (w 0x12ca110c5dd0442 0x14ae1e683af88ee 0x89e4c2868b044d 0x10142fa87eb04a9))) (q (q (w 0x1d0c1cc876e8b27 0x16c443746a58bba 0x6c426f84d9068e 0x20b45f982d911ea) (w 0x1a2c433898103a2 0x261429584b1078e 0x1d6446a86f10ce6 0x173c2be84290e1a)) (q (w 0xb4c5c182d88d5f 0x219c4c081d117e6 0x12bc1e384710d16 0x266c29587410962) (w 0x58c35784290e12 0x1a940b186af0732 0x89a1ccc2210bba 0x1be456884b1020a))))) (q (q (q (q (w 0x1e8c0b184890ce6 0x8841cc87490ebe 0xac43f643998bba 0x1abe29387cc8d4b) (w 0x2fcc16c43998732 0x1e4443281d10ee3 0x12c44c283c70d16 0x1224380867315a2)) (q (w 0x1d443b387d502c6 0xe643e1872d0f36 0x276c5de42218442 0x22121ccc03715a2) (w 0x67c051839913b6 0xdc5688af1148e 0x67e09685dd0b9e 0x8841a287590916))) (q (q (w 0x1c2405a83908733 0x17741cc876f02c6 0xe660bc848e8723 0x1e22247c5cf0fc1) (w 0xa5451745b58b6a 0x4123f0c9c9105a 0x2e5457241058bba 0xe462da83908fdb)) (q (w 0x261416c82071391 0x2b4408287ed0526 0x15f401b84af0962 0x16d62448751068a) (w 0x2b444c281050fc1 0x1f8624486730962 0x1c04396879103a2 0x1d9c2be834502c6)))) (q (q (q (w 0x8841c887d50b6a 0xe4643287708443 0x2d442dac0d71751 0xe4439180050002) (w 0xe643c743918ce6 0xb6416982b10c2a 0x2fca1ccc4c90b9e 0x2d441cc872d8e46)) (q (w 0xe661c884930932 0x1552110c2210d5d 0xaac3a280c70296 0x20ac41187f3120a) (w 0x1d6446a87530e92 0x17aa2aac5f30852 0x266c48287eb02f6 0x1f6c3d1831b069e))) (q (q (w 0x15543c485d30852 0x70c21282e305f6 0xa2c51f85c30466 0x81c56a417b9052) (w 0x29bc2b982d903e6 0x1dbc3a08791084a 0x17f42e185450eb2 0x1556414828b147e)) (q (w 0x5ec2aa881d147d 0x84c0d6417b8442 0x5ec57587cc8427 0x155440e891a8aab) (w 0x5ee110817b0f9a 0x88649a855b091d 0x8243e8821f0ed5 0x123e16c8759043f)))))) (q (q (q (q (q (w 0x8141e584711019 0x58c0ea87550de2 0x155410487e48aab 0xb4c25784b115a2) (w 0x5ec145848f05b2 0xb3c345448f8916 0x155616c8bed0b06 0x89c2f5c1630e09)) (q (w 0x4142aa8755043e 0x19cc16c84b115a2 0xa2c247821f8912 0xfc437448f82f6) (w 0x2dc44168ae3080a 0x5b40d681af1666 0x15643a987451192 0x185c1d888230556))) (q (q (w 0x17142f985ff0c36 0x4143078ac91726 0x12c45688a430d6a 0x19cc38685dd095e) (w 0x1d543ac88d50aab 0x1a2c5f946af8852 0x1dbc0b1870908e2 0x16243ea81dd033e)) (q (w 0x290c1e586130a72 0xb6425784b115a2 0x16220cfc20905ae 0x122c0cf46b583ba) (w 0x1daa0cfc6af0fca 0x78411385eb8bd6 0x261434541e18fa2 0x22ba113cad11276)))) (q (q (q (w 0x2fd457186710cb6 0x10144378431007e 0x290c1d8822715ca 0x186c41182cd03c2) (w 0x183c29c85c30be6 0x12c456881050c26 0xdc10f8bdf095e 0x122433985dd0d5e)) (q (w 0x67e0bd848f033e 0x183a0f0c1bf0431 0x290c3d182fb1466 0x23f457242198916) (w 0x177405a832c843f 0xb36472860e844f 0x1f920b7c16f0029 0x164c1ee432d82f6))) (q (q (w 0x2dc4082869d0d16 0x81c16984b115a2 0x12242ee82d903fa 0x2614082868a8763) (w 0x7f45b884b115a2 0xf7624482d905a6 0xcb43aa828b0761 0x814514432d82f6)) (q (w 0x2ec05782b3055a 0x874405875305b2 0x402156c7430772 0x7ec1028a710562) (w 0xb642ad82d30646 0x12243a182ad15de 0x8145af42ad92e6 0xb6433984b1130a))))) (q (q (q (q (w 0x58c43486f103a2 0x1c343ac8489055a 0xab6196828b12e6 0x5ec15687870fc9) (w 0xab410c819e8567 0x12242aa419f8566 0xab4159819f12e2 0xa2c4b9874e833f)) (q (w 0x8660cf817b0f92 0x1832156c19f0f99 0x24d41ae42b3903a 0x1f2410482ad0a72) (w 0x5ec0cf82330e9e 0x1400085b48647 0x24d45f986150e46 0xb5c5ef82d90b12))) (q (q (w 0x86415982090a72 0x1d3c0bd87c9055a 0xc8c3b24001833e 0x437f81630c26) (w 0x2c12000c219033e 0x5ee16c82d3040a 0x1774089c0b50225 0xaec4da82d6833f)) (q (w 0x12c4082819f0fc2 0x1d6446a898515a2 0x67e2ee84290afa 0x1d5210cc3d1075d) (w 0x1fb2156c19f044e 0xace25784b1020a 0x23543ac803715a2 0x11f2156c2ad0852)))) (q (q (q (w 0x27dc38c432395c2 0x1444fe432d9292 0x20521aecb6301d6 0x12c21d8c55d0642) (w 0xc8c51b4105820a 0xd741b9448f806e 0x1adc4f885a286bb 0x10b42178b630cfe)) (q (w 0x2d41ae839f078e 0x2b4425784b108e2 0x10a42be899b0bba 0x431382ad006e) (w 0x23f21aec48f0952 0x10d21aec35d0bba 0xd74258842d873e 0x5fa1aec48b15a2))) (q (q (w 0x41414a8bdf130a 0xab40bfc48907ba 0xab61ae87d50afa 0x1f5424480370565) (w 0x412156c35d055a 0x2b4415641058912 0xab61ae87d50912 0xab425486270001)) (q (w 0x185c0ee8568855b 0xd7631486768567 0x12062408471095d 0xa3c334897b0d69) (w 0x25841e582d7052a 0x2b44258820912e6 0x12240bf87a28913 0x44a0bfc48115a2)))))))))) (q (q (q (q (q (w 0x5fa089c79f078e 0x44c0cf80b517d6 0x177456884b10902 0xec5db8ac48227) (w 0x10d444780ad073e 0x2b4425880b50902 0xab42688113068a 0x87a089c2270916)) (q (w 0x2b440898037085a 0x122c25884af0bba 0x5fe00a82de8227 0x1a2c0bd89e117e5) (w 0x87e54e8782833f 0x5ea113cac10ee5 0x8640cf417b97e6 0x161c1c78322833f))) (q (q (w 0x2ec05786368433 0x12c41a5842e855b 0x27f21a5c52b1616 0x2b44217839f08e2) (w 0xeba216c4b1095e 0x1842168b0b07a6 0x2264316863b0696 0x12ca030c01f015a)) (q (w 0xbec1b342198432 0xc84572434b8a46 0x177405b88fd086a 0xdc25884af15a2) (w 0x184203898e8643 0x10c4217801f0076 0x17740bb80d301d6 0x44c1908061806e)))) (q (q (q (w 0x12c45eb871a8643 0xaec2b443af95a2 0x1b04572895f059e 0x2bbc1d7845f016e) (w 0xc843b487db020a 0xdc25884af15a2 0x41624583b90bba 0x44c082823300c1)) (q (w 0x494171884480c3 0x184429c89ed09ae 0x182082c4c90b9e 0x8445e040618916) (w 0x3c16f41138f22 0x2f9409d83b88643 0x1d2424e879a875f 0x294c25b43d38c42))) (q (q (w 0x34c2ee887b08fe 0x10b65378424880f 0x227a218c28b1475 0x81c09544358636) (w 0x1a6433d83df05ea 0xd441c286650d1e 0x1264249812b869e 0x42938be088bf)) (q (w 0x170c48c447180c2 0x173c4e28105024a 0x28ac09541058992 0x117c3f585b1080a) (w 0x2eac18d805f000e 0x177401b85d707a6 0x251c310857d00c2 0x4ac573875e8257))))) (w 0x1f3a095c471033a 0x4ac31087690bae 0x95c471033a 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,9445872499604613038167),(1,1026920227353051177),(3,43985364631593),(4,1139527816062607517),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(21,8043627195132965789829),(27,712789),(33,9076843046387410083975),(34,2654101775293129250961359343008973535396987025),(37,609136323133350497794323972231),(42,328789163828887559),(43,55528558764037),(48,139102515896407),(56,109962438246537),(57,1071984270166769830),(58,252556090025577527100190015492),(60,139103723774005),(62,42540427911503047814804624648606564439),(65,4422080338314117699579800034803847),(66,14430150725),(68,88255274414892394825711620),(69,14698610901),(78,68009751991577410062631048),(79,8301940153461960220805),(84,5071174397523272421231499501068471),(97,1787975784867184646),(98,2751774725),(109,531472590289051655),(110,8523538487),(111,56630687752199),(115,14362534021),(122,8892402627796626940069),(125,981897982155915292),(128,17531416839961858464342022),(130,76472417250376942592254053),(133,3099287206958534279172),(137,5192923329041046992427079574036642),(138,138554573168781),(139,1013428127551529120),(140,40047699464041621140919992578110488745),(141,1013422626637562001),(149,5132046386344455473066628928045143),(153,10773132750418941878276),(154,10773348927599370608644),(161,810742502202318980),(162,1026915284316102788),(163,1026919682362613892),(164,1026919682631049348),(168,143617668984422448746939432964),(172,531481387455733807),(173,10846928735012546469894),(174,10847144907794660253702),(175,10847144912193109417990),(177,1153060607123431581),(181,8560329705974398263431),(183,74357461319995124302078087),(185,819750800968704134),(186,1035923583082487942),(189,1819516375556014109),(190,981902380337037398),(191,65894242622850079749456004),(198,56628540219439),(199,76472970819332340091977885),(202,9335137992516784357521),(205,1013427027636928646),(206,11275001896),(207,4169401059305471795229),(208,220455974060076),(214,102266259734690),(222,71335183677961894102442152),(224,633901773933556344464419922082),(225,76473450461726243993059496),(226,47832446976007),(230,950368930701697046),(231,626470504595802700874704461969),(240,1080967826297438376),(251,980486898678163469707078221865),(256,26575626284),(257,2271852729299684337516471455719470),(261,62125158727697),(265,8892168410377017901201),(266,1085469776657326242),(268,279807697917609064880480567324),(271,8449500591402383097910),(272,4685981960860659916841),(274,64875347238931),(275,8449509605201593040950),(279,1040455223679312073),(287,572019280922157135),(291,279807698360375961944183930924),(294,34088551759894),(295,572008833883758630),(298,314473646569920896649327657004),(302,8523251547150365327510),(306,8781695141208258961583),(314,72846304040972138493558980),(316,9335178533710127866013),(320,9335097462319832539309),(322,1108009767241474203),(324,1071983720276877513),(334,752166012648333334),(339,23386847569632150088820496018313534306645389066327),(342,27447959558),(345,7423676388583081296061343298338879),(354,4686004449718382747689),(358,9445872495206566756540),(359,69826371084375),(362,4280099542543211298861),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(371,9445746397715736682697),(388,1026937276964864197),(389,954875284611965060),(390,1026932878649892996),(391,1026937276696404100),(392,586853704731496090487578239174),(394,9335137994716411764893),(398,2048746225472978488259036617703428),(400,65894242622850079749456006),(401,3431499767861163425820),(403,69826907979835),(406,250089278182088114108220383238),(414,963883583378350214),(415,1035941177416278150),(416,1153060607325020348),(417,1035945575865442438),(421,69218862422772157221511304),(426,954878033323925636),(430,178671847522308),(431,9445872508947844579485),(432,77380144830929271837294767),(437,8560262142083443769477),(440,108312969494662),(441,224306412503116),(443,923326993851793540),(445,932334193106534532),(447,986377388634980484),(448,119860593524899),(451,418877101442646084),(456,38387121438453562442326045),(460,38387195256955054672125981),(464,69824827285557),(466,3691323399),(469,572019280922140745),(470,531481387456012367),(471,76473081517828775259480151),(472,4353940564784974585935),(476,139103724535895),(494,4685909891718863724573),(499,68010121088617062100770900),(511,12349513891),(515,9445818456958840676439),(522,1040432131384615062),(524,1040449725718405270),(525,9445872513896116764834),(534,1031444175731179726),(535,51682885550102),(536,12684615735),(538,463918595274473513),(545,999917878962077846),(548,1013428127551529110),(560,515036255277526834930159779856),(561,4280108551393277263949),(562,7969961829224622252167),(564,9335137996365679403184),(566,2854839791214862071389220705274964415087624279),(567,10847144912193042309126),(568,9335137991966827282519),(570,91820294217736),(573,279803466529666459439290982428),(579,62125158744072),(586,77380144848953015792959657),(595,9335137992517186986129),(610,1139548160853319905),(613,213861857525859),(615,15436906723),(618,8523218991),(622,69822679785494),(634,72846304000435343800713412),(645,572019281996062790),(647,55531042119757),(659,1040471),(661,53331481927709),(664,1040433780048076967),(665,131957435981998),(666,5132046386948807711423298992128176),(667,4280099542545560346697),(671,14610393316863263711261),(683,1135039063399170220),(687,34156250045217882449068076),(699,131957436235982),(700,131957436039342),(701,131407076188334),(706,486444291267928132),(723,508967235126427693),(724,47833453936695),(731,9335137994716411928752),(740,1080973871395708964),(753,314470623664994976676645617668),(755,65894242622850078675615876),(756,1013429776953188485),(757,77380587588818580288208924),(765,2089311044680134223620899460161575),(769,138555311210682),(782,69826371108926),(783,9335115446478148223133),(786,8523620407),(788,213856219611140),(789,8523276326),(790,216055242866692),(791,572022031244574779),(792,9335097462319832473769),(793,213858904293420),(794,222652312633348),(795,224851335888900),(796,945855437886111891),(798,1837521980522930254),(799,3318029),(800,30829748465705265861550086),(801,56631627399206),(802,53331213451281),(804,3318043),(805,3350811),(807,3252517),(809,3350821),(810,65894390187793823386845316),(812,3252519),(814,3350823),(815,216057927548972),(816,213861052039244),(817,217707194990636),(818,216060075294796),(819,222105241501740),(820,224854020571180),(821,220458121805900),(823,5838807047),(824,2250764014361342476316),(825,8523595835),(826,125908511531209),(828,1548350),(830,3318085),(832,64874877435942),(834,3252551),(835,3318087),(837,222657145061452),(838,118211795820677),(839,217709342736460),(840,1801509128435875898),(841,3187055),(842,90714608631849),(843,6936791015609543761928),(847,74357498236005667501957255),(848,564566551308115938458780082333),(849,3221561349),(850,8523309085),(852,756685010740740136),(853,900800198816596040),(854,954843394345042004),(856,138548264091780),(860,80273342496894),(863,1080944183911415920),(866,963850593599782998),(867,819735405523927094),(868,1035908187637710950),(869,1008886589873487968),(870,810728206269186100),(871,69822679752751),(872,657604719426961424),(876,92368641335345),(886,123709488275666),(891,495452589698629654),(901,47834460635158),(903,1040457421158785193),(905,572019281391763503),(907,4280099526050402705444),(911,463926291520200745),(913,27179327494),(915,10940022869),(917,981897982156251301),(918,33538191892486),(919,572022030170824763),(921,56627600588807),(922,1153060607526084765),(923,1153060606586691772),(925,56630687899667),(927,531458295094239270),(931,981897982156013608),(942,8560329705973257527462),(962,9445872513900076630220),(964,1040444),(965,8523259933),(966,179776191578188),(968,9445872508948314439842),(969,8855473082259450224692),(982,981901280825409620),(989,522468140417458244),(995,1008926177124515936),(1006,1080983771162443888),(1007,69826908110907),(1012,491575),(1015,554006532015693892),(1018,53332622876701),(1019,74357756305751473871249558),(1020,1071984270166614182),(1021,572024230469492798),(1022,981872690234278028),(1023,4686004479955556556822),(1024,69825297047574),(1025,51682885484599),(1026,16846094549),(1027,7583809553),(1028,531458844581601302),(1031,1139536611148849264),(1032,972894631594893445),(1033,7231934386406568001588),(1034,531485236082286662),(1035,4280099535397795209252),(1036,74357498236005668642955430),(1037,8523368657784919367830),(1038,16845365335),(1039,14497276117),(1040,76473450434697501014073545),(1041,69827176415287),(1042,118761551667401),(1043,1564720),(1044,1153060609002873020),(1045,69827176415294),(1046,3320765255823988736044),(1047,70125999540869944015618184),(1048,103366442524819),(1049,139105000063038),(1050,1153060609606459549),(1051,31131979875570177766735876),(1052,14966071376),(1053,105015844151461),(1054,1153060609002676412),(1055,8523276336),(1056,8781695141206178586793),(1057,495452590436966473),(1059,522474188402360356),(1060,140754468438125),(1061,572022030171070526),(1062,1139534415481462938),(1063,572019281996005438),(1065,62127776063527),(1066,7932928714643804045462),(1067,1139511873076895901),(1068,609139345669368572183893950536),(1069,69822679760934),(1070,7583793169),(1071,8560320698775009566884),(1072,9076816018191502762162),(1073,1040432),(1074,222105241526313),(1075,1153060609002479789),(1076,1139514621721690274),(1077,522450545815232548),(1078,314472437570305301825064517668),(1079,572010484829143110),(1080,9335097462319832735945),(1081,100617462030469),(1082,531458844581601318),(1083,69822679785510),(1084,1139514621251829917),(1085,9445818456959444754633),(1086,8523620432),(1087,117112082866375),(1088,8892375605650314944687),(1089,9076816018191838306487),(1091,9076883578784056991945),(1092,9335160511064878760114),(1093,62128917282889),(1094,7583809577),(1095,712712),(1096,1450044),(1097,1237000),(1098,515045322516465976012119801990),(1099,454914145604223049),(1100,218254266122244),(1101,2751643665),(1102,9076816018191838306482),(1103,40136872591401),(1104,8412616116498780954676),(1105,47832446869511),(1106,8892402627796626964589),(1107,8412616117598292582454),(1108,8892402629997260054577),(1109,846777897297813668),(1110,9076816013242425368754),(1112,508960089106333737),(1113,508960089106333764),(1114,13503584176538181550119),(1115,554006533089566788),(1116,851279847053607069),(1117,454910296977907782),(1119,109961632456776),(1120,101167217918125),(1121,71333560125763489279221905),(1122,92368641007625),(1123,30829305680793252013326340),(1125,3691053063),(1126,3020234781),(1127,8560320698775009263749),(1128,138004615635100),(1129,454903698095939622),(1131,9224480046622218576019),(1132,64874877460518),(1133,4026867729),(1134,1044961022799618212),(1135,123709488275652),(1136,69827176611934),(1139,40135395975206),(1140,69825901289545),(1141,1107989974287311011),(1142,100066027806774),(1143,4280099542544755007524),(1144,1564845),(1145,1135012122142802076),(1146,4132561606655657517102),(1147,972895730301067411),(1148,109960826789897),(1149,531485236082286630),(1150,7919591511),(1151,609126650177158998776142250116),(1152,463918595878494230),(1153,38387490413869084560539692),(1155,972894631326482558),(1156,609136625549358436973267959942),(1157,4686004481607575584830),(1158,9076870067985174544455),(1159,16913186911),(1161,463926292795432998),(1162,9482765963555997745204),(1163,40135731576873),(1166,8855473099851636269140),(1167,454903699236519941),(1168,1067416890140016708),(1169,8781690634858913120422),(1170,8892371100950437871782),(1171,508966136420106257),(1172,1107986675685302422),(1173,1031425481885761669),(1174,9076874545743393079471),(1175,9076626847213997645974),(1176,8523251547150365401238),(1177,70126220906302428157116551),(1178,572019282331623472),(1179,131951059410985),(1180,846767450393649285),(1182,1031448024156119241),(1183,42540427911503350046259514012181971031),(1184,8892375604550803497161),(1185,9076870068535266418886),(1186,9445818456959444779215),(1187,15302295669),(1189,14295908421),(1190,1548336),(1191,3136320334185749331972),(1192,508960089106317320),(1193,62128917225549),(1194,1080994217999302821),(1195,572024230804594735),(1196,218256749289476),(1197,8523620444),(1198,64875347238962),(1199,572022030372397118),(1201,508967237811044429),(1202,9261373529272213880982),(1203,463901000940683272),(1204,6510305365),(1205,1040453574143418569),(1206,572022030170832951),(1207,69826907979831),(1208,8523751465),(1209,7583793193),(1210,12684501033),(1211,125908377288905),(1212,10470015061),(1213,4021840617514677665836),(1214,70126220906306276918108296),(1215,393263),(1217,522470889196527684),(1218,69825498669085),(1219,69825498669141),(1220,727944410211966414434402107398),(1221,531470389923471382),(1222,103366241173541),(1223,3099287206958198734852),(1224,574474002033391393988452622470),(1225,4899397673),(1226,26642915369),(1227,450608),(1228,222109872128041),(1229,14362091615),(1230,1491063),(1231,454910296977907753),(1232,11953981098307493601284),(1233,130299712094288),(1234,2662693),(1235,69826908004411),(1236,65543),(1237,14362787959),(1238,34156213138218936416452684),(1239,5132071145447509533574679418470569),(1240,117658213859413),(1241,4899282966),(1242,572022030170726447),(1243,14430150857),(1244,7932924193449842868350),(1245,26940786663446),(1246,6510215247),(1247,5192893616968061177324143782051902),(1248,1824027674583752780),(1249,33853465129440271045066768),(1250,103366241091748),(1251,1783495277937418316),(1252,33853243727977340482420752),(1253,4132561614353581309996),(1254,103366375415977),(1255,9335137992514435580061),(1256,7423676387373934065976584440496174),(1257,522476937181208581),(1258,572024230267830327),(1259,9445872508951535845545),(1260,572013782222954537),(1262,1135025315879510148),(1263,53332622778385),(1264,7583752239),(1265,36876591452319023630884923),(1266,9076798001593969074199),(1267,727944410211952903635519995927),(1268,531481387656945711),(1269,522476937315917860),(1270,59380540940324),(1271,70126220933327874010955926),(1273,522476937315917892),(1274,40134926188580),(1276,522473088353935396),(1277,76471347316702669704560802),(1279,1153060605445709988),(1280,74357498236005667703169159),(1281,454917444138770437),(1282,609136625549358428175966994566),(1283,1085497268072390852),(1284,56631627014151),(1285,14430150852),(1286,8191327264457543311495),(1287,131957436063918),(1288,53331616145476),(1289,8412548563055132721192),(1290,5839069191),(1291,99517749035069),(1292,34088551833622),(1293,2353039319001465177594693394219044),(1294,64878099079215),(1295,7919296562),(1296,6510207049),(1297,98531217821736868141146180),(1298,12027664488512367419431),(1299,56628540227631),(1300,255033179546539802133392408580),(1301,531481387455881295),(1302,101167217917989),(1304,722992045518114597826852093956),(1306,119859250946199),(1308,8301994210402390835365),(1309,8523317303),(1312,454910296508121096),(1313,62128917299273),(1314,69825498619933),(1316,14698586308),(1317,69826572460105),(1318,8892375604550803300525),(1320,1085497268072390820),(1322,9076770979996407218326),(1323,65289853509024612403519621),(1324,4132561614353581309989),(1325,2353036845539348962563239633846340),(1327,92365487071272),(1328,1031443076219551945),(1329,1031448024021876937),(1330,15101255893),(1331,77380144848956865694474416),(1332,68916815426303685291212965),(1333,9445818456959444771017),(1334,118761551634565),(1335,1031444175731146949),(1337,1013429776953188487),(1338,8781695141208057897161),(1339,8523161617),(1340,70126147096801536703266948),(1341,7859195769997474447492),(1342,7919296565),(1343,9076770979996205965462),(1344,8523276341),(1345,4161085457),(1346,9076798002144061571207),(1347,9335137996365948010660),(1348,574473397570472581674774593668),(1349,1153045214162190431),(1350,4899127313),(1351,118211795853513),(1352,8560329651539981877303),(1353,1049442079418499241),(1354,1548343),(1355,125908578640073),(1356,14497259667),(1357,69826572509271),(1359,69823015346224),(1360,8781695141207319584934),(1361,454917444138991652),(1362,1135039063399170237),(1363,62129789599785),(1366,1564732),(1367,9076798003793396162710),(1368,72846340934460285912645768),(1369,1139543212245655740),(1370,7932955736241568268438),(1371,1067443829181554786),(1372,123160269275341),(1373,101167352160420),(1374,572017629976780822),(1375,92369446412328),(1376,125906363785385),(1377,1139510223473770653),(1379,27203967239142594794635270),(1380,140754468757692),(1381,120411020501188),(1382,15235457220),(1383,8523251547150365376678),(1384,6510329933),(1385,1837528577726980174),(1387,27448221702),(1388,1040457421293019305),(1389,959366236768223379),(1390,981897982156111924),(1391,8449626711987856973988),(1395,5839069225),(1396,7785075503138941452338),(1397,1548415),(1398,2140029502323630850052),(1402,34088551882790),(1403,1823997982467497988),(1404,9224480039474923405475),(1405,508967237542551600),(1406,77380587593335931865243849),(1407,3320765255821304053764),(1408,999917878961954963),(1409,1884279),(1410,222105577119788),(1411,218254601764868),(1414,364833905914200072),(1415,594280436612474541299710418996),(1416,74357719596934552016576681),(1417,9076870067985174806567),(1418,1071983720276615337),(1419,963883583378350217),(1420,9076870068535266394247),(1421,463901001410486280),(1422,69825498677328),(1423,75868655510490963856244798),(1424,91814120259625),(1425,287229897544357175335179042820),(1426,1450111),(1427,11879309367),(1428,9076653869361651949734),(1429,40135395975204),(1430,1315079681447624741),(1431,522473088689348653),(1432,8043667713235424002181),(1434,161082346160172),(1435,17531343052985563626119172),(1436,8191327264457341083665),(1437,1139543212715417788),(1438,77380144799406820607115351),(1440,2393579378500255266307510307438596),(1441,34156176249234388490338350),(1442,255033179546553315131432206340),(1443,3320765255823652864004),(1444,30226244885681618611650564),(1445,55528357437448),(1447,8523726942),(1448,463926292795170823),(1449,53331481927688),(1450,139105000063103),(1451,382837857251065897),(1452,405370700942639145),(1453,43985364615209),(1454,8302034751047320469649),(1456,139105000063024),(1457,224855966539780),(1459,62126568210477),(1460,508967237274173517),(1461,53332018856013),(1462,30829748429675369062522886),(1463,52232104517700),(1464,222109872152620),(1465,572019281995743291),(1466,61662153550824910076641412),(1467,554007632735428646),(1468,33853944681724795916001326),(1469,33551012273072582468943916),(1470,35667591602512827207032873),(1471,508950742452011053),(1472,250091091644622525645348741157),(1474,138553096519884),(1475,1135030815786934473),(1476,1035947774888738918),(1477,9335137992517187395744),(1478,125909182619849),(1479,522469789684899908),(1480,15053115169133661093947),(1481,69826572550191),(1483,7231862353554427674757),(1484,1135033561142566982),(1485,162184005533772),(1486,1837518131426869317),(1487,74357793388417197140197542),(1488,222105442885678),(1489,123155772080213),(1490,74357830281905344559308966),(1491,42540427911503350046259513462426157143),(1494,2576158208576051681486326983016484),(1495,62129655373872),(1496,69218825511269061470003365),(1497,4280099542543949438981),(1498,283750966988161028),(1501,69826572509278),(1503,74357498236005668106084518),(1505,8560320698774204096645),(1506,139104060399804),(1507,5132071149981424160061995609325730),(1508,2250741493062791380996),(1510,4021840617514879008812),(1513,4685981953712290521136),(1514,222108932620341),(1516,1819487788119498793),(1518,8523233532201361793186),(1519,8523210793),(1521,222109872562229),(1522,1040457422299799716),(1523,9335083949870810767524),(1524,62127776047141),(1526,222109872562236),(1527,8560329707623531487365),(1529,222105442828317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2744256,get4 s2744256 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2744256 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac262881d174d 0x1d62095c4710c42 0xf4e3a9874911d2 0x28ac41b86371721) (w 0x2d444898b4b05da 0x117e1c285dd0992 0x3ac17a80d706b9 0xe1422f8701016a)) (q (w 0x17c39d8435000e 0x7441cc40d78636 0x1e6c38e86f90f22 0x227a06bc03701ae) (w 0x10ac5b1831d173a 0x3ac05184990926 0x17c05a81d10722 0x1e743e787030f22))) (q (q (w 0xf4c59e80d70e62 0x11c4095862102c6 0x131440e893e81af 0x11c4310812b01ae) (w 0x35e2388621080e 0x19fa095c4531041 0x142c3ac431d96c6 0xc6c57387550ea2)) (q (w 0x1f7c2fd435d81ae 0x142c27d82cf0723 0x156c110853d0a76 0x1e7c3cd87a30992) (w 0x35c2ee835d0e92 0x162c1c486648443 0x56c1028657126a 0xac415d82b70202)))) (q (q (q (w 0xb3c2d5803d0ff6 0x156c42186f709fe 0x17743aa87590756 0x945a4435d8636) (w 0x239c0c483cf02aa 0x1cec02f8435000e 0xdc3f282090636 0xd761ae88e909a2)) (q (w 0x8fc4bd81bb05b1 0xb3c49a8aa70712 0x1e8c11fc55b0412 0x13441ae87490f3e) (w 0x1f6a110c0d70442 0x886110835d8a4e 0x35c3aa8a9b0eb1 0x4164a681048733))) (q (q (w 0x600080d70c4d 0xda41f08a730685 0xb8c0268acb06da 0x114c096871f0312) (w 0x14f429d83908687 0x24d428588fb059e 0x8242ee876f0f26 0xe4629387e4859f)) (q (w 0x41416743ab81ae 0x88429484290686 0xeac104800101ae 0x8fc3ea40d78732) (w 0x2e341cc83ab01ae 0x61ae82210002 0xb4a06bc98b1201 0x1f423641058526))))) (q (q (q (q (w 0x81449a42218c42 0x18603087cc847f 0xa4e1f183ed001d 0x882167c52700c1) (w 0x4ac48343438e82 0x1f411982a708a6 0x8843b7407d8c42 0x4167874100fa)) (q (w 0x88602c891e80fb 0x5ea03ec52700f9 0x1cec5a0417b8e46 0x2ba421242a78636) (w 0x27cc0d082e30d22 0x286c5a18131046a 0x173c2ee88fd055e 0x13240ac83b10992))) (q (q (w 0x68603e87e50bba 0x23f41578a2d1435 0x9a411485cf0bba 0x1f943c1876f0762) (w 0x17740ac82b50342 0x56603e80010992 0x27a414682371435 0x173c47e82d705a6)) (q (w 0x1f942ee83b10992 0x2d720d0c15900fa 0x1bac3848235821a 0x1e8c403817b08a6) (w 0x35c23f81570fca 0x36406f8803049a 0xa2c4e640df8bba 0x37c3c1876f05a6)))) (q (q (q (w 0x403081590342 0x18629387d500fa 0x15f440781c10989 0x2e343d1407d8c42) (w 0x55e2d882a681bf 0x6640fd82471725 0x36415a80d682b3 0x14c02c815681af)) (q (w 0x35c069888f1202 0xb3c06f81770bba 0x2e34113875e81af 0x18429380d681bf) (w 0x629387db0002 0x2030c1c502f5 0xadc54840d78772 0x16f428e8a0082af))) (q (q (w 0x255412241a18b8e 0x5bc43441c18c22 0x188459e416f8336 0x2caa0e2c527059e) (w 0x253434b42278412 0x1f943d1820900be 0x149c0e280d70eb2 0xbdc0b781c0848f)) (q (w 0x170c2e585c70816 0x114c21084270b7a 0x1c344ba81c082df 0x170c2e582f70e72) (w 0x114c210842702de 0x91c06b8001038a 0x6a43c8416f859e 0xd0c0b741c18356)))))) (q (q (q (q (q (w 0x64a0e2c2cf01ae 0x1cc08c8b17047a 0x44c10a857107ca 0x704298851b0f22) (w 0x1c52089c62110ce 0x46600981231322 0x183c56485b90a11 0x4643c881130ae2)) (q (w 0x7140e0853102ae 0x10a428d862110ce 0x5bc06b82cf0002 0x18438441138fca) (w 0x5ec4c7406181b2 0x228c02c822513c2 0x1e8c2ee888f056a 0x35c11980370226))) (q (q (w 0x1b0c10285688227 0x195c32e8a9f0cbe 0x76c549815d0516 0x1264020821b0446) (w 0x16a41268251157a 0x44c0ab82b71002 0x427985dd01b2 0x44e0b7817701ae)) (q (w 0x1e0c13485ef1651 0x2ab4150829b0a62 0x27343c1415d8516 0x4089852702ba) (w 0x2be2089c16f01ae 0xbdc0cd811f177e 0x16f42e185c70342 0x114c28e8421084e)))) (q (q (q (w 0xb3c000816f0226 0x184427382448227 0x5be18384ee82bb 0x5ba0bdca150e45) (w 0x2b9c0ce416f8282 0x716104883e8343 0x6860d085270f45 0x10c3fc81e30325)) (q (w 0x1f920f1c531035a 0x145c151815700c2 0x5ec5f6406183a2 0x18437a877f0f06) (w 0x18614582a310d2 0x8b411581e305b5 0x1840ae417b8b7e 0x1f42148ac1135e))) (q (q (w 0x4ec387817b059e 0x145c5f7863101ae 0x408984cd0342 0x4640ab874080c3) (w 0x68428b842900c2 0x37a030c0010226 0xb3c3d1823302ae 0x44c0d080d70a2e)) (q (w 0xb3a030c0610002 0x13a41d785511472 0x1845f282fb0a2a 0x60008113099a) (w 0x1d12030c84b1759 0x64203ec759056e 0xba455140d784d2 0x1024226844081bf))))) (q (q (q (q (w 0x4662b789428227 0x5ca0a6c14d02a1 0x12628485070092 0x29413e80fd01e1) (w 0x1ef20a8c60f014b 0xde43c2415790ba 0x21340ab415d8bfa 0x17f4307828b01fa)) (q (w 0xfd408783f3006e 0x13020abc4c1097a 0x5ee25e83f5021e 0x184a0c8c0fd0c1d) (w 0x13040bd80fd1346 0x1b94375855b078a 0x12f41f983f50dce 0x55c36f884d045e))) (q (q (w 0x3f601b84bd07ea 0x3c42218011067d 0x296307827d014a 0x2132078c0bf0ec5) (w 0x55e2fe84c10322 0x20d40ab803701e1 0xfe42fe84c1021e 0x1e243e040f1897a)) (q (w 0x5ee01b89b0821f 0x2942f68151155d 0x4340bd884d014b 0xdf407e80f107f6) (w 0x130425e85fd06f2 0x17f41be80a481e3 0x2960ab884d0982 0x1e9407ec5270f65)))) (q (q (q (w 0x29607880a50116 0x183c145885d0db9 0xfd404587af0bfa 0x3c425e80a507e6) (w 0x3ac4f28350814b 0x1d8401b876281e3 0x401b86ac82a3 0x34009872502af)) (q (w 0xcac2204191802e 0x78e25182e68343 0x27ca116c3bb03e1 0x2ddc30c424785d2) (w 0xa9e2ec87c084fb 0x68625184510341 0x2834580836b05bd 0x11441f0832b0342))) (q (q (w 0x2f72167c4a30be2 0xb9e2668511023e 0x9d21a1c45103c5 0x1f745c482db0caa) (w 0x114400a8019001e 0x5f401b87ac86bb 0x11042e385108733 0x5419f43ab8bda)) (q (w 0x1284052433f8766 0x3960728442814b 0xebe2e885d30ec1 0x25921d8c0bf0f65) (w 0xfee30583d38b72 0x101e07180e105b5 0x184a215c01f01d5 0x29bc20f445f8c4e))))))) (q (q (q (q (q (q (w 0xe401d84fc88db 0x2aa238ca0901d6 0x2ae208823101c2 0x3ac111803915d9) (w 0x2864128824d0856 0x110201cc5df044a 0x1dd2240c2dd05be 0x150a244c777006e)) (q (w 0x258a245c6690d6e 0x43d3448f87a2 0x2d6c3a14493806e 0x12663b088a10ebe) (w 0x127608f81230a19 0x12de39285ed0662 0x13063b1800102a1 0x248a294c55b0d91))) (q (q (w 0x2942298c123023e 0x4c48445438a8a 0xe1a2aac123023e 0xadc55e43878716) (w 0x48c08e84ea8717 0x164e2a784ee8abb 0x30a2d1c20916f1 0xc7c44c40b38166)) (q (w 0x47428f885e8187 0x47446e45a98246 0x14e427741238246 0x16d630a87408b63) (w 0xe3c3a089c116e1 0x16d457d8587040a 0x16d64458a4307ae 0x1a2c5d082450e21)))) (q (q (q (w 0x16fe145811d0242 0x1d022e5c48d0e81 0xc4c2ac85310a52 0x11dc23983870432) (w 0x55c36285cb0b7e 0x117416b81fb0e7a 0x5c1698a431116 0x16d41eb8013001a)) (q (w 0xb06160862e8433 0x1b1410c89b70e39 0x4c00b800d02ae 0x1c9c56187108433) (w 0x11de08e8121017e 0x14a627d8a2509f1 0x86610c84770e41 0x1cf2179c67f05e5))) (q (q (w 0x11dc39e42198432 0xa2c3f486c68a63 0x5c08e8121048a 0x1aa22dac013001a) (w 0xffc2da826912e6 0x47409082450516 0xffe009800d002e 0x5c00681570e79)) (q (w 0x212426b45b58026 0x3ac0578af68b7f 0x2f8c55a80c70856 0x1aac1658a810d8e) (w 0x6ac0d3811f0242 0x1b343a085b50d8a 0x4c00b800d07fe 0x43408b88948243))))) (q (q (q (q (w 0x1b4438683f500da 0x201c0f982090dde 0x69c43182bd020a 0x16d436282190e52) (w 0x341ff86cd0e82 0x45e0908013002e 0xe2090c0bf0d59 0xadc16b820501a2)) (q (w 0x2c4210cc6b90357 0x213c30e86c90ab2 0x1aa408b82dd05c2 0x1ac21fac2d70412) (w 0x3ec354826910ae 0x2fc05c82090d9a 0x1f1c22686ad10c6 0xdfc23f84810922))) (q (q (w 0x1ae408b837706f6 0x3ee10c86c70be2 0x1ae407d82bd07e9 0x3ee10c86c70be2) (w 0x86605880bd0c69 0x5f40abc1570d61 0xdfc1bb837b01f6 0x128454243f5822e)) (q (w 0x1734235801887ff 0x2a92240c4cd066e 0x5bc4e284ed0a26 0x133456083070282) (w 0x8f446884ee8b6b 0x2b6c20682848b97 0x196c23781348baf 0x33431486350c9a)))) (q (q (q (w 0x3ac01e802101b2 0x82402f88e70312 0x11be057862c819b 0x17ee2ea88170839) (w 0x13a208cc3370231 0x19d43d9460b8a8e 0x18c652187e48c2b 0x18ee1dd83bf0885)) (q (w 0x259a32dc81f0f65 0x28457f465d80be 0x1641e383cd08b6 0xd3439586b900a6) (w 0xc4c19b833b069e 0xbc17185ed0896 0x1684435876e8cf7 0x15643ac84fb0276))) (q (q (w 0x7cc1258597030a 0xa2c16982d901d6 0x16e42f886110f06 0x1f941e283130896) (w 0x4944a88353069e 0x2c0c3ed84e705c6 0x11343e683010cf6 0x102430a87a30cb6)) (q (w 0x112a125c7e70f66 0x29bc046820f045a 0x52c5e2861f0b72 0x94c38486110556) (w 0x3a405b828b1012 0x10243a0821d10d6 0x116c5cd420f8ba6 0x13fc39581d102b6)))))) (q (q (q (q (q (w 0x165c2ac83bb0af6 0xf5c1e687e5042e 0xc4c1a683c5078e 0xb8c3c185f10896) (w 0x1dbc10787590fb6 0x14c3ac813b026e 0x4943f3824b00be 0xb8c32286eb09ce)) (q (w 0x1f34180867b1606 0x18543d1865b089a 0x8e2107c7b30812 0x86c11d876f0ba6) (w 0xf142ce86050b9a 0xb6431884b103e6 0x84a116c1250516 0xed4318859701ea))) (q (q (w 0x17fc2fe8a6f077e 0x10243a0822d0c22 0x11343e686150f46 0x11fc3d984e709c2) (w 0x83c3f3865b0872 0x18543d186450dd6 0x1ecc171844d0f9a 0x14c4d440f58cb6)) (q (w 0xf4075420f9132 0x3d4505421380a6 0x139450540f58f66 0x26ca07ac7b301ea) (w 0x1e8c07a822d818e 0x3844dc423b8c2a 0x92c53e87828497 0x1d6409d813d0ede)))) (q (q (q (w 0x8ee07a85db0476 0x1dbc28685df0539 0x31c09d8517043e 0x196c07a843b087a) (w 0x87e11d87db099a 0x31c10f89b30eb1 0x3d630a87a301ea 0x1f6a0a3c003028d)) (q (w 0x10a40a3421f908e 0x282a0a3c0f50eb2 0x51e3d98147005e 0x10240a386ed0f99) (w 0x16cc50f41478f66 0x1e0c4ce84db0477 0xb8c2e78741080e 0x231c05086b884a7))) (q (q (w 0x10ac10981d90676 0x344340895d0896 0x13243ed85ed094a 0x4942ef84db0b66) (w 0xb8c0bb85cf0812 0x173c10f429d805e 0x8c41658ab4843f 0x68c0d2833b0d72)) (q (w 0x105425281490896 0x1e0c2f8821f02d2 0xdd41bc8253053a 0x113c22687a3061a) (w 0x1f542048125103e 0x3d40a3802f05c6 0x20e407840f58f66 0x282a0a3c349068e))))) (q (q (q (q (w 0xb6207ac7b301ea 0x232a0a4c1bb036a 0x13343ae421f80a6 0xa76206842284a7) (w 0x1f041a4c0010fcd 0xbd207ac7b301ea 0x2ec450342f5870a 0xf2423d43858a86)) (q (w 0x10562508aae876b 0xb5a215c33104e9 0xcac00744398402 0x7bc047443b8caa) (w 0x10f6104874283df 0x11ee17189d71141 0x1cfc10281fb0ce1 0x2b72270c2d705a6))) (q (q (w 0x24842ca41e383c6 0x24d40d889ea89cf 0x1da22bdc5cf0a7a 0x142e18983310a16) (w 0xcc43af88a1113d 0x119c2e645958626 0x4662f681188b43 0x17c458814712a1)) (q (w 0x18164da882c828f 0x22620f7c3c103dd 0x27521e0c05900a6 0x26543a14615856e) (w 0x195610688628c63 0xb1e16385d912d9 0x1743af83f3105d 0x163c307465b809a)))) (q (q (q (w 0x12445a7458f8c22 0x245422880a48cf7 0x1dba340c4c10eca 0x19d4260469190c6) (w 0x6f42e08b608d2f 0x6f60f9851f0a8a 0x8542ff854516c1 0x6f638881f3037a)) (q (w 0x19ea34cc4910ec9 0x26d4101869d8746 0xd143398ad10962 0x17644c386910afa) (w 0x6f42db87650ede 0x1dbc24886970ec2 0x6f60de85b70eca 0x16de2ac82890f25))) (q (q (w 0x1dba348c6250eb5 0x16de0de84c10b6e 0x143234bc88d0e85 0xcc4266851503d2) (w 0x7a62bb85790bda 0x120c246838f1359 0x15de25984b10b0e 0x183c345828b17d9)) (q (w 0x124430b85f30bea 0x189c2bb83d10796 0x6f43b584d10eca 0x15de3b785d90b6e) (w 0x8140fd80b90ce1 0xaf43c488630c5e 0x15dc49e86af8ec2 0x1dac2db876f0bb2)))))))) (q (q (q (q (q (q (q (w 0x1aba0dec4c1037a 0x17642f884410812 0xadc3ff45778982 0x31c2ec85770eb6) (w 0x1a622bbc4c10886 0x11fc260857708a2 0x6f43b384c10a16 0x62e0c5826c8a17)) (q (w 0x2e02285c50b169d 0x1d8426b874305de 0x106450d8b430a3a 0x31c2d585f500e6) (w 0x200433988230296 0x158c2ac8767049e 0x142c3c983310ac2 0x15f43ad82b70982))) (q (q (w 0x1382127c1bd128e 0x1444241819f0296 0x112c22885c70eca 0x17b42b085590886) (w 0x130428587930662 0x15f42ec875b056e 0x1a5a0cfc24f08fe 0x9340a580730a3a)) (q (w 0x1d6c15b819f018e 0x142c3c983310ab2 0xeaa0cfc4c10afa 0x824228874302d2) (w 0x156424888630eca 0x15f428587930662 0x93e23f819f0982 0x14421d5c51d0879)))) (q (q (q (w 0x2b2412e8a750316 0x6bc16b828b0556 0x1a2c416858317da 0x189c4a984b1130e) (w 0x15842b185590eca 0x67c12786730bda 0x1e4c20c87610662 0x62e260857d0a16)) (q (w 0x171c53a83ab10c5 0x15640c58451088e 0x142c3c983310bda 0x2cda0c5c4c10afa) (w 0x18400e82050412 0x38c1fa82bd10c6 0x93c339818b01c2 0x17642858563033e))) (q (q (w 0x6f44a387670982 0x18943b7418b8ede 0x6be1ba8ab8833f 0x13043b2891514d5) (w 0x1d82127c18b0ed6 0x22e37987f50116 0x42604380ed0211 0x13f40ad89e7000a)) (q (w 0x140ff82d8800b 0x191c32c808b01ee 0x240c335868f165e 0xb1c1938ad10ace) (w 0x129422d8815075a 0xcac18989470952 0xcc43b484c90bb6 0x11fc36a81bd0ece))))) (q (q (q (q (w 0x184a002c4c1086e 0x10ec045c54b15d6 0x1c4400289150d02 0x1dbc260818b0ed6) (w 0x240c10182d4800b 0xc9c56884b112be 0x76c3b78491057a 0xd1440a83ad09fa)) (q (w 0x176c189818b128e 0x1d9c19887690992 0x1304002824f037a 0x56e318868e800b) (w 0x14e426c817910c5 0x251c3b784c909fa 0x176c18981bd0ece 0x1d0c26083310ed2))) (q (q (w 0x31c4dd886283ff 0x93e26085f1155e 0x93c21d807b0735 0xd6c1ac8b010d9a) (w 0x1d6c59281ff0b2e 0xccc388874313b2 0x132427e800507ee 0x62c3b585590ede)) (q (w 0xc4c0de8767102a 0x130419887690bb6 0x165c55b819280f7 0x1ec292821700da) (w 0x205427e85590296 0x13242ed8313128e 0x1d9c26083310ed2 0x1dac00283f7037a)))) (q (q (q (w 0x80c43e40058316 0x10ec22d886315a2 0x11fc33983450e22 0x13e42b28567000a) (w 0x6f43b384c90626 0x130419887690bb6 0x140d7818b0ede 0x22c3b740058952)) (q (w 0x1448a86810876 0x62c3b584c10e22 0x1dac48a808a800b 0x245434081e30316) (w 0x13043b284510316 0x78e248807b8ede 0x13045478a450ec1 0xcc56b41ff80f6))) (q (q (w 0x6644e88b2e849f 0x7e41014297852e 0x19b435d829705b2 0x19cc33086651392) (w 0x7e634e85d90962 0xe0c1a289870962 0x2a3c3b081ff03c6 0x6f44a387670982)) (q (w 0x7fe3b7807b0316 0x2c72101c5fd16a9 0x1d9c23982978a1e 0x7e2163c1bd00f6) (w 0xd1443e81e30fea 0x1ec22d818b0ece 0x7e616381bd128e 0x124415e88b71055)))))) (q (q (q (q (q (w 0x1d84227841f05c6 0x103c101853903f2 0x1d9c26081ff15ba 0x1ec3b781bd128e) (w 0x78e0f1876e83f3 0x2b5a0cfc19f00f5 0x272432580b10212 0x2b443fa89870c7a)) (q (w 0x1d8419384af0962 0x1104225844f018e 0x78c0cf875b0be2 0xd14260876f0bb2) (w 0x7e41ce807b000a 0x2cc41b341098316 0x2dd20cfc6cd00d6 0x165c2cd854d0c12))) (q (q (w 0x2c05580ef042a 0x14941278111033e 0x272434780910c62 0x1fd44c3863d0de6) (w 0xd14388844f0ec2 0xdf41ba84a9000a 0x62c3b583e3073a 0x12bc56884b1077e)) (q (w 0x11fc0fc84c10ede 0x261c347409180f6 0x29b429287610c62 0x23dc23286cd06d6) (w 0xe740028ad10122 0x11fc0c5876b07c6 0x7e426081090ede 0x1ec3b7869100f6)))) (q (q (q (w 0xb8c52d89f28123 0x93c366806b06ce 0x1a3c31884c906e6 0x251c3b78463130e) (w 0xff41f1839d000a 0x130420487610822 0x171c443876900f6 0x16f40fc818b0ed6)) (q (w 0x160de87670122 0xff4231839d02b5 0x1d8400285250ece 0x6f44a384c10812) (w 0x1dac2e388870ed2 0x2442de81f90316 0x10243b0876f130e 0x1603d84c10122))) (q (q (w 0x462048c0210269 0xacc30d41098a26 0x185c1d4834c8233 0x3aa0adc48d078e) (w 0xf1c256418b807e 0x145c0b5419f891a 0x2f4591416b899a 0xc9c4af8604837b)) (q (w 0xaf416b82d30366 0x2b441e384910bb2 0x98a0f1c87d0922 0x7e62f8823101c2) (w 0x7fe032832f0695 0x80e17d840d0849 0x1d7c10ac0050ed9 0x98e0db84de849f))))) (q (q (q (q (w 0x28ec159c1b305ad 0x1d7a163c2b70072 0x11343b2844f03c6 0x271c29f41e3903e) (w 0xcae1838a0a85ab 0xb4c16b81b30071 0xd2e15a80d10667 0xcca1acc1e30edd)) (q (w 0x43425f4333856a 0xea60f6857886b7 0xeae17e84070831 0x25404983d500ed) (w 0x11c45764077810e 0x21e2ed84c913d2 0xb601683970615 0x14ba049c0bb08dd))) (q (q (w 0x52c0398511099a 0xd3c2c18313030e 0x17c0bb834516b6 0x2562ee82a680e7) (w 0x7f406480cf1769 0x61e16982d901d6 0x1efa064c0c9160d 0x1a7a153c7b1006e)) (q (w 0x1ac219ac5ef066a 0x133419a8bc30406 0x13ac0e582448407 0x8a42668397827e) (w 0x21821eac515075b 0x22045c281ad0826 0x17bc39e8557110e 0x95c1d48508883f)))) (q (q (q (w 0x8a42f780a90482 0x8f413d825c886f 0x173420880a7086e 0x18e212ec2290bde) (w 0x10f6114824104b6 0x9fc14385790a12 0x17bc0d6825d0b86 0x1734053826684bb)) (q (w 0x5b4132860303da 0x151c276825d0352 0x107c1ba837905f2 0x80c11485ef0e7a) (w 0x133419a8bc30d62 0x99a101c3d50a2a 0x5b4132825d83da 0x250421b42878bde))) (q (q (w 0xeec13d8019067a 0x13342f7875d04ce 0x10342e180110452 0xf5620980a70822) (w 0x8a413d82570481 0x155c443801884af 0x13b427583950616 0x2a4498829b047a)) (q (w 0x69400584cd0bde 0x29c208840d0b86 0xf5428440a98826 0x13342f780a904ae) (w 0x644a0833c8153 0x99c1dd853301c2 0x1804008875d0a12 0x8a405485cd0506))))))) (q (q (q (q (q (q (w 0x10f40d485ef099a 0x2a42e6828504fe 0x2a611484cd0bde 0x13340b683970359) (w 0x95e05480170452 0x9ee43885fd0031 0x21fc3d8870b0f7d 0x29c19e85cd04f6)) (q (w 0x6b414380c701c2 0x142418983bb072e 0x5c05482570eba 0x8a426685ef0022) (w 0x21a45e3858e814f 0x11c19c82870af2 0x17bc0b8875d0a12 0x2a626682810452))) (q (q (w 0x2a435680370d89 0x21a412240a9814e 0x504073828704af 0x1ce2054c2290152) (w 0x2a408e81170a86 0x39e01b87b28153 0x1efc13dc5270fcd 0x1552054c0a90503)) (q (w 0xce608b87390b52 0x102c537860b0029 0x11c13382830b9a 0x6b41148505067a) (w 0xce42668881149a 0xe5e2b785ef0152 0x50435589f50d51 0xeee0b8814b024a)))) (q (q (q (w 0xf5627688cf05b5 0x5c41ea8ad90775 0x133405383970a1a 0xe5e2f780a90672) (w 0x5c416e814107a9 0x29c26685090a0e 0xeee2f780a90672 0x5041fac3f50d7d)) (q (w 0xa1c299441387aa 0x104c0b8875d008e 0xce40538229099a 0xa1e1dd85ef0152) (w 0xbec27485450405 0x2a41dd8287072e 0x9d425240a9899a 0x25ac209837f06f6))) (q (q (w 0xcc417d84b7089e 0x29c26683351786 0x27d2101c0a90852 0xb7435589250296) (w 0x49409d81410d52 0x2a405383d50826 0x1aa213ac203099a 0xc4c171889f01ae)) (q (w 0x1c7427685090b22 0x45c39c855d093a 0x9d4006811d023e 0x80c2f784cd014e) (w 0x17bc19d869e81af 0xa6c2b78556823f 0xc1412284eb001e 0x80e26682db06e2))))) (q (q (q (q (w 0x3ec35f85450d61 0x80c27684e90282 0x5b41d681ad113a 0x17bc2868507093a) (w 0x2a408f80a70452 0x181c2ab4203899a 0x6b42e6816d174a 0x914007889d081e)) (q (w 0x50427684eb060a 0x8a42f783ad05ba 0xcdc266811f014e 0x2a22053c0a90406) (w 0x29c006811d0246 0x47c06b82030662 0x1ce2053c4cd0152 0x17f43f140a9822e))) (q (q (w 0x10442e683370fba 0x144c054833b05ba 0x17bc2668229014e 0xa0c2a7860281af) (w 0x1fc079411786f2 0x4942e486390736 0x17f400c811709de 0x476208828301c2)) (q (w 0x474301837901ad 0x227c1718351078a 0x2ad42e6828300be 0x17bc16e80e10822) (w 0xc4c0548229099a 0x1d5419b833b0a06 0x1454289879f0a2e 0x144c3f140d7814e)))) (q (q (q (w 0x103c444411d814e 0x3c18285928247 0x50408e81230407 0x8a426685ef01ae) (w 0x50410140d7866e 0x20ac5c7868e8407 0xf2444f87590782 0x9d62e8834f069a)) (q (w 0x9d43a489710f45 0x272050c0a105c6 0x89c369409d87e2 0x89e462835107b6) (w 0x89c36d8a830e91 0x7ac079845f013a 0x8f441d81ad0c72 0x2842778125027e))) (q (q (w 0x1bc15585f30506 0x2ad42e683830a9e 0x7e407084110032 0x17bc091820301f6) (w 0x145c28a8229099a 0x140c18985130152 0x35c19b833b014e 0x49450b885c813b)) (q (w 0x28611487490416 0x2841ed88c506a1 0x7e449588fe8143 0x2ad408b85cc83d7) (w 0xc407d80e10822 0x62409284ef022a 0x23e4104889f05c6 0x1c405086db0da6)))))) (q (q (q (q (q (w 0x145c28a8229099a 0x144c281833b0626 0x180a038c5ef014e 0x104431c85cd01de) (w 0x8a426685ef01c2 0x25c04c81f081df 0xa2c45c8aad0ffa 0x5041828031048a)) (q (w 0x1c403f80ef05ba 0x140428980a90452 0xde419d80a70a06 0xc142e582448063) (w 0x10fc16e85cd0282 0x17bc12f826701c2 0x144c0548229099a 0xc419d80a70a06))) (q (q (w 0x912038c0d7013a 0x8a4271855311e6 0x35c04e8031014e 0xc14277409780e2) (w 0x3cc05540998282 0x3ec20885cd0506 0x13342f780970132 0xc41bc833b0452)) (q (w 0xc603880d7013a 0x2a411485ef03d5 0x1c605385030a26 0x61a04bc34d117d) (w 0x28436d86d3118a 0x23c415480ff021a 0xa2c12c844508b2 0x4341eb874e8133)))) (q (q (q (w 0x286462805f069a 0xd3a077c9730e91 0x28607f80ef0142 0x3fe07588c501dd) (w 0x23c04b83c50136 0x28415481a3037e 0xa2c04c8267018e 0x1734122846b08ce)) (q (w 0x103c171802d0052 0x50400784ef113a 0x8a426685ef003a 0x140c18985170a2a) (w 0x35c19b833b014e 0x1c604e803100e2 0x3ec20884810155 0xcec11485ef00e2))) (q (q (w 0x912038c03101ae 0xc403884e3154a 0x27405385130452 0x4d44d282f48063) (w 0x2cac0038025036e 0xaac104889f05a2 0x8a411980e1156a 0x116c10187b080e3)) (q (w 0xf3c1e486770cc2 0x134444f800705ea 0x1c416e801d099a 0x35c018874b0f2a) (w 0x1454268833b066e 0xc4c28980a90a2e 0x10ca00ec0a70a06 0x19fc3308b63080a))))) (q (q (q (q (w 0xbd41e783c90cee 0x227c5958007004a 0x1e9418985dd0412 0x1454268874b0f2a) (w 0xc600e80a70a2e 0x1c63a6889f0f2d 0xdc3a689710f81 0x29c018801d0a2e)) (q (w 0x1ebc01b87bc8063 0x29c289801d0062 0x145c5738754803b 0x29c28a85130f3e) (w 0xc605385130f7a 0x23e16882090ead 0x7c204bc2ab0002 0x11c19e83bd1122))) (q (q (w 0x1454114809704ce 0x17bc00e85010a2e 0xa2c01880a70a06 0x1b640e4809a812f) (w 0x235c13f82d9035a 0xecc2da82dd00de 0x11c19e8375077a 0x145411484cd04ce)) (q (w 0x740f0828b0062 0x21a428b85030bde 0x29c28980a9012e 0x11c155808e808f) (w 0x145c145809710d2 0xc405385130152 0x23e0008756808f 0x7405385170412)))) (q (q (q (w 0x139421240978062 0x10cc1fe8099848a 0x17741898229018e 0x11e053801d008e) (w 0x8a4023882704cd 0x25c2f780a70a06 0x15b40db8bec808f 0x194c2c4813503b6)) (q (w 0x19fc33e85390d26 0xf2417a84ef0cee 0x2cac0038125004a 0x1c410482e311ce) (w 0x1344023874d0f2e 0x145411984cd09e6 0x7420b83130a2e 0x1092003c031014e))) (q (q (w 0x2b6c24080258602 0x102419582dd01c2 0x17bc00e80070676 0x29c28980a90452) (w 0x762048024800f 0x3cc152855108bd 0x641df82e70c06 0x112c235844d003a)) (q (w 0x38456d85d711ee 0x173400380a70a26 0x17bc26682290812 0x9607d86be803b) (w 0x144455a83bf0751 0x17bc07181710896 0xcac00e80248063 0x8a426684090062))))))))) (q (q (q (q (q (q (q (q (w 0x7600380a70a26 0x9609f82a10489 0x6b4173816d04b9 0x144c05482290bde) (w 0x1b9a018c007014e 0x3ca023c75511b6 0xc409f8245053e 0x8a456d85d708d6)) (q (w 0x1c626685ef11ae 0xb9a023c0ff008d 0x25e13f81ad125a 0x2a411488311182) (w 0x235c00380a70a26 0x1e7a04ec4cd0bde 0x130c1e28aa716b6 0x2a641718457021a))) (q (q (w 0x180c3118467084a 0x28613f840d0552 0x35e2fe8be70031 0x15d406b80a10ead) (w 0x14442ac80a9035a 0x31c023800704b6 0x144c28b801d00e2 0x235c13f80a70a2a)) (q (w 0x27411e84cd0bde 0x724507809a8143 0x1bc05081a3037e 0x96c28881ef0016) (w 0x1c26685ef013a 0x1c406380470022 0x29c28a85130a2e 0x29c20682290132)))) (q (q (q (w 0x4414580988023 0x46053840d0452 0x1444301837d0af1 0x172c0b782db02e2) (w 0x4fc122829f0396 0x13342f781a3034a 0x29c28980a90452 0x1d5a037c011000e)) (q (w 0x31c07587a100be 0x29c28b85150062 0x1c413f809880e3 0x133411485cd014e) (w 0x8a42e6806f0bde 0x10b2037c5ef099a 0x9417381ad0aea 0x2a403785fd0bfe))) (q (q (w 0x173400380a70a26 0x1be2f784cd0452 0x1bc46080970481 0x8a426685ef0b9a) (w 0x1c05385130152 0x28d408d804680df 0xaa4552842708ae 0x5fa023c28b018e)) (q (w 0x13bc023820317ce 0x102c53780a9047a 0x1c629387be808f 0x91427180f50c22) (w 0x6b44968575008e 0x13342f782e70062 0x2a428b85150452 0x105c00380a70a26))))) (q (q (q (q (w 0x1bc2e18011003a 0x36c3918666808f 0x824077874d0de2 0x2b9c3cf409785b2) (w 0x1d3204cc7bd0eaa 0x26410480970bba 0xb4c16c82b90362 0x494122828b0532)) (q (w 0x43d0409784de 0x26e1048b2b0f2e 0x26404d808f0e99 0x145c28a8229012e) (w 0xff400e80a70a26 0x1e82037c04700de 0x23e3f18757019a 0x25e3a684870f79))) (q (q (w 0x1bc04cc13f15bd 0x1e8a037c4cd0602 0x1f043ac87e5019a 0x23e04787be8137) (w 0x56432c815f012d 0x1e5c3de81f700be 0x17d404780010e9a 0x25404d87df0c32)) (q (w 0x15e41ce809b057a 0x11a047c5590466 0x92404781a30352 0x145c28984f309a2) (w 0x1c26685110066 0x5c40538515003a 0xa6c023401d8bde 0x5bc2da82450aa2)))) (q (q (q (w 0x1bc00e83f50282 0x29c2898229099a 0x11ac30140118022 0x104405585cd050a) (w 0xdc11485ef0f7e 0x2c8455a401d899a 0x91414582d10556 0x99a023c2090452)) (q (w 0x12c037c5110752 0x60c1fa804d0296 0x17bc09281410312 0x29c2898229099a) (w 0xa7c018404b800e 0x914023817b0532 0x8a400e822d0096 0x14543d0811d0412))) (q (q (w 0x145c3ab401d814e 0x443d8801d014e 0x5b412d89fa803b 0x14442ba8256808f) (w 0xfd40a08203008e 0x13342f7812301c6 0x29c28980a90452 0x2632023c01d000e)) (q (w 0x1bf41048b2b0546 0xdc05c87bd0f2e 0x1e5457387a48097 0x1d32025c2290096) (w 0x12c3a5808f806e 0x144c28a80470097 0x7400880a70a2e 0x11c070804a808f)))))) (q (q (q (q (q (w 0x29c28b85130a2a 0x262023c01d0022 0xc400c82a10e6e 0x11642ff84b50946) (w 0x104447b85cd0896 0x44023804b0246 0x14542898517000e 0x1334114801d014e)) (q (w 0x5c403740318bde 0x12c091820307ea 0x145c0038011008e 0x7405385150a26) (w 0xc42f784cd0452 0x1844271824480df 0x2a4114857510d2 0x128c2f7844b0b86))) (q (q (w 0x74023804b00de 0x1c28a85130022 0x91204bc0a70a2e 0x5c443483f50282) (w 0x2a404b851102da 0x740538513000e 0xc42f784cd0452 0x14440b6841a8063)) (q (w 0x189c22c83d30c76 0x12c054806f0062 0x145c0038011008e 0x7405385150a26) (w 0x1612003c5ef099a 0xdc07e401185d2 0x864328401d8002 0x13dc3b4403180a6)))) (q (q (q (w 0x11e2be855900e6 0x16c2025c9950871 0xb42037c767024a 0xac42fc85d913c6) (w 0x1984319856d0802 0x4d432686930996 0x6dc0c340738ba2 0x1bc2c481db00e6)) (q (w 0x2cac4738769099a 0xb8c52087670412 0xf241a782eb05ca 0x1dba037c05f06a2) (w 0x14b42788539126a 0x1d9c171806f09e6 0x15f41a28a41069e 0x2cac092805f02ee))) (q (q (w 0x17b4023406f8412 0x163427b83470ed2 0x6e402540478b12 0x239c595806f008e) (w 0x11e20b81510412 0x218c10481fb166d 0x135c477853d0042 0xba41d785ab0bee)) (q (w 0x2432037c1e30ec2 0x22ec0b48073898e 0x16042c1874309ae 0x218c2ac82e90412) (w 0x15f403786190f26 0x78c3b085d9075e 0x17c4254807b0ebe 0x1be15e876d0982))))) (q (q (q (q (w 0xdbc1e4848b0b0d 0xf3c5b4841c80f7 0x2c3c03d882d05ca 0x82410281fb0e86) (w 0x16b42fb85f510c6 0x78c3b083af0afa 0x13043b6407b8ece 0x2662d480a8812f)) (q (w 0x10aa04dc40f07fd 0x1794160409d88a2 0x29e2ea82468143 0xd72054c5d508c5) (w 0x15141c240ab8702 0x35e17485fa819b 0x11206dc5e11215 0x17c0c340458346))) (q (q (w 0x14240ef804881df 0x3c1fa40498b2e 0x8bc17c80aa81e7 0x15f4279809d0212) (w 0x2ae01b87a8813b 0xf345b540fb8f6e 0x20fc102803881fb 0xa8c0814039856e)) (q (w 0x133428a881881ff 0x43d541038bda 0x207c3d54115806e 0x1df208bc1150f72) (w 0x3fc3b4411b8be2 0x1fe086807f017e 0x9cc50f89cd0ef9 0x1d4c05f87690ce2)))) (q (q (q (w 0x8240fd82050516 0x1f5c07b88630f12 0x129c3ed8b0301ff 0x1fc5c484a3023b) (w 0x47203fc0370f72 0xdc3dc807f0942 0x1eac226811680ff 0x43dc411780fe)) (q (w 0x1fe03f87ab022e 0x1f5a08ac1150f71 0x1b9441e81178caa 0x4763ed8aeb00fe) (w 0x1f5c10688630fb5 0x1e7419f8b38826b 0x2e242518343097a 0x1fc37280a5023a))) (q (q (w 0x188408b411d822a 0x4743ed807f0dca 0x1f5c145885c822f 0x1b941c983ef0c26) (w 0x47608b84b900fe 0xaec16c80bf0ce1 0x249c16b81490562 0x5663eb820d0fb6)) (q (w 0x3dc08e8b891716 0x11443ce844d0f56 0x1fc3728115022e 0x1e743108158823b) (w 0x57e05f876882b3 0x564261811d0e6a 0x454228844d0f56 0x3dc03f86e5022e))))))) (q (q (q (q (q (q (w 0x1eac18a815e823b 0x57e08a8117089a 0x2e241088a9306c1 0x20f42e2802b028a) (w 0x1cd40e0886713fe 0x1da43c882a3106a 0x56425d815f017e 0x1fc372844d0f56)) (q (w 0x45408b845101ee 0x1fc37281350e62 0x3fc145883c826b 0x2e243ed8b030f12) (w 0x4d408e84a30942 0x114422687ab02b2 0x1fc3728115022e 0x77427f407f81ee))) (q (q (w 0xbd41a740ff83b2 0x2d2c0a6411786a2 0x476128824d0446 0xcca09ac40b14c5) (w 0x2e1c1b5414d81b2 0x5663e58451045e 0xb1a0afc22910a9 0x173c4f9416d81a2)) (q (w 0x43453b86de82df 0x2e437e818f0f82 0xc3da81770f7e 0x5c626880bf0ec6) (w 0x19941e08b0d06a1 0x5ee2b586bb0d7a 0x1db400280470ebd 0x5fc1ac876082ff)))) (q (q (q (w 0x8020c3c76d0982 0x34c217418f932a 0x131c58981848347 0x12c2097cbb3025e) (w 0xee43b641a5878e 0x292c03787648353 0xaf403d861880df 0x1d9c58a85590bb2)) (q (w 0x8543af876b00de 0x1be3b781a90ec6 0x7cc1e288a509ad 0x1d7c4508863069a) (w 0x210426383130662 0x1d841d785ef0a12 0x134428d816903c6 0x24542d585be837f))) (q (q (w 0x19ec30c88a10516 0xaf43b680050f12 0x6fc2ac85d909a2 0x15f40f18761075e) (w 0x8c44568266837f 0x1b340d6841101c2 0x4f6388813d026e 0x4f40e4c5430ed9)) (q (w 0x1d9c266816b174a 0x5a4037851b037e 0x1dbc0d487630bde 0xd3c171881280df) (w 0x94c3af831300be 0x15f43a184f30206 0x23da081c7670a26 0x70c1b88ab308b2))))) (q (q (q (q (w 0x13cc00288130a86 0x1334289811f0afa 0x40c282876d0ece 0x5fc3a1410383c6) (w 0x78c3b0806f0ed6 0x40c3b781a90ec6 0x1bc3b781a90ec6 0x1d0c023876a8207)) (q (w 0x1d9c08182890ebe 0x6a43b181e30ec2 0x722023c06f0ede 0x14240a58185024a) (w 0x1d7c02f80470a26 0x1d9c26681030512 0x1d0c0d487630bde 0x62c194404780de))) (q (q (w 0xe7c4c1868f0d0a 0x117412a41038a1e 0x2dc4541413d8bea 0x4f609e868b1386) (w 0x4f400887bb1395 0xe7c28781031696 0x228424c805f113e 0x61c3b680050ebe)) (q (w 0x1bc3a1804709a2 0x1d8c0f18761075e 0x1dbc2ec84f30352 0x1a241cf8328808f) (w 0x3a456b834f06a6 0x14e4450816e80df 0x245455986130ece 0x40e254857d000a)))) (q (q (q (w 0x1dbc3c4828b0eda 0x2b5a0b5c0470ed2 0x1a3c1e080eb019e 0x3f44b480b106e6) (w 0x8543af80fd9442 0x5ae0b5817f8eca 0x19c403d8479112d 0x125c24f85ad105a)) (q (w 0x213c3fd862f0ebe 0x8140fd876d000a 0x1da42ed88630f12 0xaf420b81510ed6) (w 0x11c0b5876f0f26 0x1ee0f18096808f 0x11e3b780470ec2 0xb5c0e981d709fd))) (q (q (w 0x1d8207fc5db01fe 0xd64260415182fe 0x20a20a8c1510eda 0x4f40de416b8386) (w 0x4bc08e80d50746 0x17c15b82250ab2 0x4f43f78618823b 0x143c5a5811d073e)) (q (w 0x22842ca84991482 0x1db4310816b0ece 0x12a42ef87690bda 0x1d8c3ad82b70afa) (w 0x1d841d78151006e 0x17c1a2804700f6 0x280c048411d8e86 0x18cc331864d12b2)))))) (q (q (q (q (q (w 0x6c40fa85b30446 0x197458d885b049a 0xadc02f811d02a6 0x1d0c03d87610eb6) (w 0x1ee3b7824f008e 0x2460238b270eb5 0x1d843b686790205 0x1dbc15b809703c6)) (q (w 0x11c0a8875b0ed2 0xe2c06a806e812f 0xd4c32d86d480df 0x15642cd83c507f2) (w 0x11a4066830900de 0x78c3b0847b0122 0x7426086210ebe 0x11c0a8875b000a))) (q (q (w 0x1ec04b851b09e6 0x1dba002c76f0eda 0x1d6c002876b0356 0x6cc5bd4005808e) (w 0x257c1938ad10962 0xb5c3c4867b136a 0xafc5a2401d857a 0x1be05f87a4808f)) (q (w 0x13e203dc1710f49 0x177c4ae4091874e 0x3360658a28812f 0x462081cb5305a9) (w 0x29943df411d8bea 0x2d44ac89b2825f 0x12f2081c05f0206 0x4055413d8c42)))) (q (q (q (w 0x5461d583688157 0x1eba0b5c2370301 0x1ef20bfc001006e 0x2fc3d741818722) (w 0x38c07083f4830f 0x6a62298a6c8317 0xd8a0dec0e70f81 0x38c070840705ba)) (q (w 0x6416d8362837f 0x6fc20a843b002a 0x70e2f88451059e 0x38447b84150875) (w 0x520e4c5f108a2 0x1144071809b0892 0x124c3da409b8be2 0x2fc4db87aa8397))) (q (q (w 0x2ae05587b683c3 0x2d1a093c1270309 0x2e844cc41e38176 0xc00241eb97be) (w 0x1e841dc87968007 0x1d6109807483df 0x24ca0dfc1bf1035 0xba43a540438086)) (q (w 0x117419141f18e92 0x17a41b541f78962 0xf8453983208407 0x3c2f3421387d6) (w 0x3ce00a80f2842b 0x3ca03dc07b0f6d 0xfc41ad40f38032 0x85600a82148447))))) (q (q (q (q (w 0x2e7a112c28d16d9 0x13cc0a58b6d03a2 0x3ce1f580f2844f 0x298c1b6840d0425) (w 0x12109c2fb026a 0x6743a6422d8482 0x8f628c8aa0833b 0x462120c22f0405)) (q (w 0xf1c25586650d76 0x76248801c8233 0xe7419242478bb2 0x4f61f7813c849b) (w 0x93e2b189570b15 0xf9a128cbd305ad 0x90c002425387e2 0x91612280048487))) (q (q (w 0x1209cc1390009 0x8a4002425584d2 0x8ae11580048453 0x1212bc29b0009) (w 0x4fc002413b8276 0x5060a08004827f 0x50a12dc23304d9 0xa8c00241438466)) (q (w 0x97e42b800484bb 0x12133c8ab0009 0x24bc002426990d2 0x9ce439800484db) (w 0x1213ac9c50009 0x8cc53c427f9426 0xa1656080048507 0x12143cabb0009)))) (q (q (q (w 0xc54002429990ce 0xa7e39a80048537 0x120b1c1630009 0x273c002427984f2) (w 0x2600480048543 0x12151cbc30009 0x1e4400241c18382 0xae649480048553)) (q (w 0x12012c0250009 0x57c0024007800e 0x57e11981ee800b 0x20fc3678bf305a5) (w 0xf8407941ef856e 0x8ce228897c81e7 0xafe226840908d9 0x1082160c5a516ed))) (q (q (w 0x29ba163c40908a2 0x113446f8a7f082a 0x7a414442cf8812 0xb9e05f800685ab) (w 0xbe42a3851f09d1 0xbd60a9887685d7 0x21d2182c55b0f79 0x76e2ef81db03ba)) (q (w 0x7fa0eec2470f69 0x85414182df07c6 0x147c17d8099081a 0xf8c1f68b8483ff) (w 0x25da141c2fb1492 0xa0c2a284e90b8e 0x852141c51f05f6 0x1f2a10ac40d0816)))))))) (q (q (q (q (q (q (w 0x13c2184c44f0396 0xc2218ac549027e 0x1894184ca9708a6 0x113c0a687c08643) (w 0x7fa0a6c321152e 0x43c041ff8816 0x53454b844f0eee 0x3d443787be829b)) (q (w 0x151401383670626 0x13a417583fd03fe 0x105c566897710be 0x2a5c227851f05f6) (w 0xf72013c3090506 0x1efc3ab870701f2 0x20408887fd095e 0xd9c07a899b00c6))) (q (q (w 0x8542a282df065e 0x13a417582a3081a 0x25dc524828510be 0x114c04c8417159a) (w 0x147c18a83090506 0x113c0a6802705f6 0x29940ce4027952e 0x3e601d86368103)) (q (w 0x1d3c088c2470eb1 0x1b6443140818102 0x104080414d821a 0x16240dd82d08083) (w 0x2bac5594101840a 0x7fe123874f033b 0x1d645dd87550eae 0xa1615d87128507)))) (q (q (q (w 0xa8e04082e70e95 0x25bc3a242bb8ea6 0xa0c3ac85d90576 0xaee0d8886a8507) (w 0x1aa450282f90391 0x3cc101804306c6 0x1c341178451013a 0xcc42f68515099a)) (q (w 0x27452f874e813b 0x1244141409d8506 0x18ac3ac42038eb2 0x1d1a168c14b0e8a) (w 0x15442a781ad1106 0x1d5c2f684cd0e1a 0xcdc28482d104ca 0x9962f684cd0a0e))) (q (q (w 0xd3c1ed804d08c1 0x77c0f38755069a 0x2c643a481730092 0xb9c28383130a12) (w 0xb8c016802f06aa 0x27413284e909d6 0x133428380810e96 0x2fc3a5402d8bda)) (q (w 0x4043aa402f8102 0x35442d84c5044e 0x18541c585af0be6 0x1d6405084cd00fa) (w 0x80c3a785ed0e8a 0xbc003802d0ab2 0xe43a2402d8eae 0xa8c01685130eaa))))) (q (q (q (q (w 0x1c8c0f7402d8eb2 0xa8c0688744805f 0x1a0c511402d805a 0x1260dd87888073) (w 0xd3400f84030185 0xb941e7841d06a6 0x198c334848b15a6 0x2043a585d10092)) (q (w 0xf3c11f882c8093 0x125c2ad80490b0e 0xb43a984d10506 0x1d4a024c283093e) (w 0xb0203ec2c316e6 0x156c2f0824f10a6 0xf3c4bd8b92813b 0x12424f84970332))) (q (q (w 0x1344141802d00fa 0x1d4c03e8049013a 0xf341a64049805a 0xacc169407d85ca) (w 0x1240ff87548143 0x1a0c29440498eae 0x18bc30c865f0b56 0x74c16040c38bc2)) (q (w 0x29aa068c5e112ae 0x2f345c941738c42 0xaf408080c3013a 0x1d3c0b987550ab6) (w 0x1d5c2488497093e 0x10a4141847f09a2 0x1243a4802d0ea6 0x20455f874a805b)))) (q (q (q (w 0x23c01687588093 0x2022016c0810e96 0x14a204ec875007a 0x40634186bb0ad6) (w 0x128c3ac808b0e8d 0x1d3c0b986210942 0x942045c7570222 0x8d425f86d9078a)) (q (w 0x19c20a6c14d08fe 0x1e240508061046e 0x19cc1428173857a 0x1d3c22885d9029a) (w 0x22c3aa87590222 0x1d2c01687510baa 0x5ca045c0f70102 0xa1433985d90baa))) (q (q (w 0xb43a880810e96 0x2fc596411181ee 0x4420a6c5d509be 0x7c42ea87bb08ba) (w 0x1d2c01687510116 0x7ec43141738102 0x2cd40a641999686 0x29020ccc1991726)) (q (w 0x131c01885070626 0xc62ea84d7029a 0x15fc01cc6650071 0x1d4c2f680310a76) (w 0x1f7c15887fb0ab2 0x1d2c21481990bee 0x176401687510102 0x16341eb83b48063)))))) (q (q (q (w 0x53629e82050022 0x5340188b6f0221 0x14bc0f880f702e6 0x1d4404587490afa) (w 0xc6040874b005a 0x1d6207bc25d0c21 0xec31440318062 0x143c03e864d06a6)) (q (w 0x100c4e581330077 0x35c44b81bb0042 0x17544c18585033e 0x194c59684de80fb) (w 0x11cc2ea863d1396 0x16ac49086108223 0x6ec13141338be6 0x4cc0ad8110829b))) (q (q (w 0x17540a6828b1306 0x8dc06b407d80fa 0x272c2d5815a8223 0x11cc11b84df09b6) (w 0x260c0a6807d0222 0x464511407d8baa 0x29c26b86830b56 0x11cc2ea89cb0cca)) (w 0x223 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980287575),(1,1026874047126208553),(2,7932928714642998607924),(3,127008962437172),(4,1139527816062410804),(7,119860593524869),(8,486444291267928137),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(14,8523792481),(18,1139536611752910900),(19,132506520821961),(21,8043627195132965789829),(22,15369306152),(23,69822679588870),(24,968366289398407208),(27,712789),(28,252566972018359216770139103300),(29,5942996107077462499996670405787652),(32,21460573363691889757585447),(33,609136625549358438073316745351),(34,323987033116837066767744060425900089639057),(35,255034690703827833417900589060),(36,11275567144),(37,46732465766441),(42,328789163828887559),(43,55528558764037),(48,314472437570318808775186169892),(55,117661971955765),(56,16913186943),(57,9076870067981147463751),(58,2068986535140217422234470829850628),(59,5435965562736259444524163035881476),(60,139103723774005),(61,1026938377012428841),(62,344386859212024472893070482331175815192616),(63,1139537164662710374),(64,14295564328),(65,4422080338314117699579800034803847),(66,14430150725),(67,31133566358615309953417220),(68,88255274414892394825711620),(69,968384432078823464),(71,117659019157544),(72,4353927053985891213391),(73,26374217734),(74,1753207),(75,4161200178),(76,125908377215139),(77,8302003219252859297927),(78,531458844581601287),(79,8301940153461960220805),(80,507949),(82,9445872500154771898583),(83,486445391383535689),(84,463926292661289037),(85,139103523487844),(89,218258762801158),(97,2576138397605417973879515526840364),(98,2751774725),(100,26642407428),(102,255033179546539802133392449540),(104,572017632728195119),(107,454914145604149284),(109,572019281995808830),(110,8523538487),(111,454917444139032612),(114,67103352950434545473306758),(115,14228111447),(119,40136201281540),(120,74357129229057795260227592),(121,1080987620258488521),(122,11073994836),(123,1139548160517185588),(124,1842011281465352196),(125,125358688600164),(126,6510256201),(127,6912786479),(128,65134727669258640877529597032369029166),(129,4685909884021946785821),(130,4161183773),(132,1085494519158989007),(133,3099287206958534279172),(135,14362001468),(136,11601985142744039071658330767074093428119280582700),(137,9076811516241478590662),(138,139103657705574),(139,97926681115942210632744964),(140,172883715516374122037340606247952995418185),(141,1112515566226948150),(142,906210496505607186337577525326),(143,8560329705974398378119),(144,954843394345041973),(145,9335160511064878801074),(147,238715522014035976),(149,9335137992516583399625),(151,138553566339158),(153,9334899245654729334852),(154,1031448024424554697),(156,92919806599220),(157,125905424130100),(158,9335137992517187469517),(159,125905692565556),(160,125905155432500),(161,774711505958502453),(162,1026915284316102788),(163,74356870952069440016556073),(164,892973),(168,38552297649236088443385209427043041416),(171,80273342496855),(172,623991906020733453529196306528),(173,38387896309796549073379396),(174,1153060608935755995),(175,1040449175089119285),(177,1153060607123234868),(181,2250741494163846774792),(182,1040439),(183,59380540940356),(184,963825851366547497),(186,1035923583082487942),(189,2555860942179922658159066190561298),(190,981902380337037398),(191,139104327958615),(192,16107880560),(195,131955623329845),(197,1080982120351064196),(198,56628540219439),(199,46733472399401),(200,16980295843),(202,9335137992516784357521),(205,1013427027636928646),(206,1139543212245655679),(207,572010485164662857),(208,9076811512392852299977),(209,6308945990),(210,53332622827593),(212,123709353959557),(213,8523751479),(214,102266259734690),(215,15034212557),(222,14363033726),(223,38552297649236088332736271831444766852),(224,1153060609002528820),(225,4706076166052303528145285402607748),(226,69826572116009),(228,68010010372119423368839315),(229,139103255052384),(230,950368930701697046),(231,626470504595802700874704461969),(237,61026586763311),(238,123159664648278),(240,1035946125284917301),(241,405366852517535750),(244,8855513641600037798089),(245,222109872070697),(248,7822320299544079278120),(251,29319882598398821862572060),(252,968375087236694163),(256,26575626284),(261,62125158727697),(263,218257957208068),(265,574473397533597112873734389896),(266,117112150016204),(268,27179786246),(271,4899397639),(272,55530236723205),(273,8302034751047588880529),(274,252558206088528760762347610118),(276,12282388532),(277,12550823988),(278,103366442500148),(279,1040455223679312073),(281,70126220946838673564442760),(282,8302034751047320445073),(285,7919657015),(286,8892402627247341117606),(288,574474001996506921287833665669),(289,101167016476724),(290,103366039732276),(291,1040481),(293,968374535333118078),(294,12028209428465325760518),(296,572019281459019824),(297,8302016734450324480084),(298,101717107875892),(299,139100906020916),(301,12416516149),(302,139100905775156),(303,1139511873076699188),(307,846777897297674292),(308,1139514621251829812),(310,9076626847213594787892),(313,100616656429108),(314,103365368643636),(316,9335178533710127669300),(317,2064471),(318,4686004479958308077606),(319,8412548518521824772136),(320,2064598),(323,101167352021044),(324,1071983720276877513),(329,1085487370991116421),(331,4685927911617079189581),(332,1153060609002414132),(333,9335137994716411568180),(334,118761551593619),(335,1153060607525888052),(336,9335137992513294671924),(339,16913187028),(340,9445872508947844579380),(342,27447959558),(348,1107986675685048372),(349,4279914871318385139757),(351,8449622215536330580174),(352,67627347927078),(354,4686004449718382747689),(355,123709488275657),(358,9445872495206566756540),(359,9076829532289255514262),(362,8855477612803018834121),(365,887298196832829572),(366,896305396087570564),(367,950348591616016516),(368,124804368744580),(377,15052921508301967499268),(378,572013781216305193),(386,8855400995527280353366),(389,954875284611965060),(390,1026932878649892996),(391,1026937276696404100),(392,586853704731496090487578239174),(398,178676478173188),(401,3431499767861163425820),(405,125908511531141),(406,250089278182088114108220383238),(416,1153060607325020348),(417,1153045214095073481),(420,14295220311),(421,55),(431,9445872508947844579485),(437,8560262142083443769477),(440,108312969494662),(443,923326993851793540),(445,932334193106534532),(447,986377388634980484),(448,119860593524899),(451,51132458672198),(460,981902380739707084),(464,69824827285557),(466,3691323399),(469,69823399142073764716929186),(472,14228111413),(480,218257957208073),(506,131951194325124),(509,77380587570805837959577750),(515,7932987261437885997188),(524,1040449725718405270),(536,12684615735),(538,463918595274473513),(541,8043748802220925706402),(562,7969961829224622252167),(564,9335137996365679403184),(568,531481387657347079),(570,91820294217736),(571,16979877973),(580,117661972742198),(581,4021840609816753848364),(583,508967237811183693),(585,139103254085719),(586,77380144848953015792959657),(595,9335137992517186986129),(615,15436906723),(618,8523218991),(622,69822679785494),(627,5192893617573409530840947704479812),(634,72846304000435343800713412),(647,55531042119757),(659,1040471),(660,807172572984494191654445105224),(661,53331481927709),(664,1335381),(666,5132046386948807711423298992128176),(667,4280099542545560346697),(673,1139543212379906212),(687,34156250045217882449068076),(701,572019281996062765),(706,486444291267928132),(711,1139548160853401788),(720,9076816020391130185906),(721,32946032764346566479036457),(723,508967235126427693),(753,314470623664994976676645617668),(757,77380587588818580288208924),(778,69827176546359),(782,69826371108926),(783,9335115446478148223133),(786,8523620407),(788,213856219611140),(790,216055242866692),(794,222652312633348),(795,224851335888900),(799,3318029),(800,30829748465705265861550086),(801,56631627399206),(802,53331213451281),(804,3318043),(807,3252517),(817,217707194990636),(819,222105241501740),(820,224854020571180),(823,5838807047),(824,2250764014361342476316),(825,8523595835),(826,125908511531209),(828,1548350),(830,3318085),(835,3318087),(837,222657145061452),(838,118211795820677),(839,217709342736460),(842,90714608631849),(848,564566551308115938458780082333),(849,3221561349),(850,8523309085),(853,900800198816596040),(854,954843394345042004),(856,138548264091780),(860,80273342496894),(866,963850593599782998),(867,819735405523927094),(869,1008886589873487968),(871,69822679752751),(891,495452589698629654),(907,4280099526050402705444),(911,463926291520200745),(918,33538191892486),(919,572022030170824763),(921,56627600588807),(925,56630687899667),(964,1040444),(965,8523259933),(966,179776191578188),(995,1008926177124515936),(1007,69826908110907),(1012,491575),(1018,53332622876701),(1019,74357756305751473871249558),(1021,572024230469492798),(1026,16846094549),(1027,7583809553),(1032,972894631594893445),(1041,69827176415287),(1042,118761551667401),(1044,1153060609002873020),(1045,69827176415294),(1049,139105000063038),(1051,31131979875570177766735876),(1054,1153060609002676412),(1059,522474188402360356),(1068,609139345669368572183893950536),(1073,1040432),(1074,222105241526313),(1077,522450545815232548),(1078,314472437570305301825064517668),(1083,69822679785510),(1084,1139514621251829917),(1085,9445818456959444754633),(1086,8523620432),(1091,9076883578784056991945),(1093,62128917282889),(1097,1237000),(1099,454914145604223049),(1100,218254266122244),(1101,2751643665),(1103,40136872591401),(1107,8412616117598292582454),(1108,8892402629997260054577),(1112,508960089106333737),(1113,508960089106333764),(1114,13503584176538181550119),(1119,109961632456776),(1121,71333560125763489279221905),(1123,30829305680793252013326340),(1126,3020234781),(1129,454903698095939622),(1132,64874877460518),(1133,4026867729),(1136,69827176611934),(1139,40135395975206),(1140,69825901289545),(1141,1107989974287311011),(1142,100066027806774),(1146,4132561606655657517102),(1147,972895730301067411),(1150,7919591511),(1159,16913186911),(1163,40135731576873),(1166,8855473099851636269140),(1170,8892371100950437871782),(1178,572019282331623472),(1179,131951059410985),(1180,846767450393649285),(1186,9445818456959444779215),(1189,14295908421),(1191,3136320334185749331972),(1192,508960089106317320),(1193,62128917225549),(1196,218256749289476),(1197,8523620444),(1199,572022030372397118),(1204,6510305365),(1208,8523751465),(1209,7583793193),(1212,10470015061),(1215,393263),(1217,522470889196527684),(1218,69825498669085),(1220,727944410211966414434402107398),(1225,4899397673),(1226,26642915369),(1227,450608),(1230,1491063),(1231,454910296977907753),(1232,11953981098307493601284),(1235,69826908004411),(1237,14362787959),(1241,4899282966),(1243,14430150857),(1246,6510215247),(1247,5192893616968061177324143782051902),(1248,1824027674583752780),(1251,1783495277937418316),(1253,4132561614353581309996),(1257,522476937181208581),(1262,1135025315879510148),(1263,53332622778385),(1265,36876591452319023630884923),(1269,522476937315917860),(1270,59380540940324),(1271,70126220933327874010955926),(1276,522473088353935396),(1283,1085497268072390852),(1285,14430150852),(1288,53331616145476),(1294,64878099079215),(1296,6510207049),(1297,98531217821736868141146180),(1299,56628540227631),(1304,722992045518114597826852093956),(1312,454910296508121096),(1313,62128917299273),(1322,9076770979996407218326),(1323,65289853509024612403519621),(1324,4132561614353581309989),(1328,1031443076219551945),(1330,15101255893),(1331,77380144848956865694474416),(1332,68916815426303685291212965),(1335,1031444175731146949),(1341,7859195769997474447492),(1342,7919296565),(1344,8523276341),(1345,4161085457),(1347,9335137996365948010660),(1349,1153045214162190431),(1350,4899127313),(1354,1548343),(1356,14497259667),(1359,69823015346224),(1363,62129789599785),(1368,72846340934460285912645768),(1369,1139543212245655740),(1370,7932955736241568268438),(1379,27203967239142594794635270),(1380,140754468757692),(1383,8523251547150365376678),(1395,5839069225),(1397,1548415),(1402,34088551882790),(1405,508967237542551600),(1406,77380587593335931865243849),(1409,1884279),(1410,222105577119788),(1423,75868655510490963856244798),(1426,1450111),(1429,40135395975204),(1437,1139543212715417788),(1445,55528357437448),(1449,53331481927688),(1451,382837857251065897),(1452,405370700942639145),(1453,43985364615209),(1459,62126568210477),(1462,30829748429675369062522886),(1464,222109872152620),(1470,35667591602512827207032873),(1471,508950742452011053),(1478,125909182619849),(1483,7231862353554427674757),(1484,1135033561142566982),(1488,222105442885678),(1489,123155772080213),(1490,74357830281905344559308966),(1495,62129655373872),(1501,69826572509278),(1506,139104060399804),(1508,2250741493062791380996),(1514,222108932620341),(1516,1819487788119498793),(1519,8523210793),(1521,222109872562229),(1524,62127776047141),(1526,222109872562236),(1529,222105442828317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2744256 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xc642a080b30d65 0xf1c2d5834d09ae 0x11cc2ea811102b6 0x67c14b89ca8167) (w 0x1c5c09880b30b0a 0x17544c185d90852 0x2043a5802d0ea2 0x100c01d8a308167)) (q (w 0x225c26989cb0042 0x17544c18585033e 0x444099815a8043 0x862ea89830042) (w 0xe60ad81190071 0x135c00885ab08e6 0x17544c185d9014e 0x860dc80208023))) (q (q (w 0x35c4fc85ab0071 0x4401084db108e 0x260c03e80b304ba 0x7c421485d50bb2) (w 0x1d24018802d0ea2 0x1d643ab80810e96 0xe7c52040118116 0xa843ab402186a6)) (q (w 0x1d3c0188755024a 0x97430940398022 0x14e43ab803b8c42 0x1d2c2ea803909be) (w 0xb43a8808103e2 0x443a780310eaa 0x2043a580bf0116 0x124040874b011e)))) (q (q (q (w 0xdc00087b28023 0x3740de402d8f82 0xbe10f802e8063 0x58c00087c10dfa) (w 0x14e411d84d68073 0x173c3d282e90c26 0x208c1298a8a8093 0x183c3d985f30bfa)) (q (w 0xdc06c8a8d0dba 0xe407d84550092 0xe61a282491356 0x6f401881ab0f79) (w 0x1f02018c0390c42 0xc400087bd0356 0xc654a80390c42 0xc601885df14f9))) (q (q (w 0x7aa01cc63705e5 0x1fea024c0bb0c6a 0x8d203ec55b0582 0x7c07c408188a2) (w 0x18a2045c353069a 0x1f9a047c0cb01aa 0x13cc02240b3848e 0x15cc23f856910f6)) (q (w 0x5f44158619073a 0x152c2f985fd0d86 0xaa459d860f0cd2 0xa3c14a81f303ea) (w 0xaf4431878b0516 0x1c943e080950f12 0x1bf41fc86210afa 0x5bc4438114808b))))) (q (q (q (q (w 0x16e42fe82e302fa 0x2b2430782cd0a72 0x114c09584311676 0x18843db80310f2e) (w 0x20a206ac7770f82 0x1f0415b80d50cf2 0x43a06ac6210eee 0x4206bcab30516)) (q (w 0x15bc2cd851b00f6 0x18841f28b25082e 0x9dc4f1407b81ae 0x218c2388087129e) (w 0x13242e780b10f12 0xbbc29280110252 0x13640b7879705e2 0xe742e78539014e))) (q (q (w 0x1edc03d81150992 0x2a452c408781ae 0x13243cb80a701be 0x1a1c43288628153) (w 0xd1424a85290022 0x16b42fa85f70152 0x21c2cc89bf0ab2 0x2c9415e839d0afa)) (q (w 0x454264862107ca 0x21e06b87b700f6 0x17d429482ef0f19 0x14e430c80a702de) (w 0x21c2cd859d0ab2 0x2c9403d81150992 0x35c3db8621057a 0xd9203dc3e5073a)))) (q (q (q (w 0x65c00840878526 0x36609d80108153 0xea06ec3890915 0x70435040df8a9a) (w 0x8a412a822c81f3 0x9cc3c4824a81f7 0xb2c47541118516 0x4441364119834e)) (q (w 0x3ec12b811904d2 0x6f207dc2550be2 0x43c088c5270002 0x8b407d810f8516) (w 0x1e9207dc22904aa 0x11fc03d84a7008a 0x17cc2fe861b02fa 0x218c10386df0c1e))) (q (q (w 0x152c2a280030396 0x1f0415e80950022 0x740e540458c26 0x2543e080450c42) (w 0x1f3200ec10f0222 0x10a416380270006 0x1ee05a80ee808b 0x1c2414580450f46)) (q (w 0x2e43d9404584ba 0x443c48709008a 0x97414580fb003a 0x9d423a8ab4808b) (w 0x8a402f80eb018e 0x2b2409140958022 0x44645f8794821f 0x15342a5854514d1)))))) (q (q (q (q (q (w 0x17c4310810f1676 0x44208cc229003a 0x3e413a4095812a 0x43c532809501be) (w 0x11411485f10c42 0x18841a180fb003a 0x188441480fb003a 0x464122401d808a)) (q (w 0x8a407d8045003a 0x116310883c803b 0x2563bb80010911 0xe0206fc4770d59) (w 0x39407cc4a10946 0x396124844d0602 0xb1c07dc5310d59 0x2a1c358410f85b6))) (q (q (w 0x4461fa82e106e2 0x44c2f880e50d8d 0xc0407c889f0626 0x444290801105c6) (w 0x43c35583f505b6 0xd02072c2db01f6 0x1ae439e862115d6 0x43c072830f089a)) (q (w 0x1b12072c2db07ea 0x1ae2072c0e502ae 0x39607286cb048e 0x1ac406f81911416) (w 0x3960728a7b01bf 0x149400840f98242 0xfd412c801c81f7 0x3ca00ec6b101f2)))) (q (q (q (w 0x5c06f40f387e6 0x43e2f282c481bf 0x73a00bc0170391 0x177c04e4111854a) (w 0x44e1638534813b 0x34204cc0990425 0x167c09940d183ae 0x48626484708233)) (q (w 0x42098c5210021 0x148c00841338a2e 0x53628d80108277 0x420abc51d0021) (w 0x844008415b842e 0x1b6036801082e7 0x42033c0670021 0x4e4008406580ca))) (q (q (w 0x5f612a80108273 0x420b0c1610021 0x5a4008416582ca 0x4de09b801082d3) (w 0x42035c06b0021 0x64c008416782ce 0x5d60bb81748023 0x50a0a2c1770289)) (q (w 0x5dc135414382ee 0x5de0bb825a8323 0x1ae20c9c5d9137d 0x7412f416d82da) (w 0x91c05c86cb0036 0x17c416e86ad0896 0x3941bd837f0732 0x37c16f86b906ee))))) (q (q (q (q (w 0x3e40b686c70d62 0x6c23f88e08037 0xe642f885cd0be6 0xddc072837b06fe) (w 0x1b1c35c85d90452 0x37c16f82e102da 0x364276401b81f2 0x13a40e38142803b)) (q (w 0x19bc02440e589da 0x5a40a6801081f3 0x91c3e5414382b6 0x65e1f9823282db) (w 0x6c0fc80bf02f9 0x5620ccc2a70f62 0xa9c19881990166 0x112c1ab844482b3))) (q (q (w 0x102418184248333 0x10a403c8114833f 0x6e60008794834f 0x6a0ddc29116cd) (w 0x7a41db804306d6 0x17b41448515099a 0x15c01c40438662 0xa7436540399656)) (q (w 0x168421d40578d1a 0x1b2c52a84cf0462 0xbdc20383ab0332 0x11942f8872905fa) (w 0x19d43d341998812 0xcc40a841c7817e 0x66402b415182ae 0x15e20484650cea)))) (q (q (q (w 0x7e413081e502e9 0xa1a0bac23101c2 0x4c06f419981b2 0x5945d2400d801a) (w 0x6400d4013829a 0x2512007c00f002a 0x131c27340158946 0x5342b8801302e6)) (q (w 0x4c406c84f08033 0x5ce05f87b081bf 0x4de2a8813709d5 0x5f40b380e30009) (w 0x38e0d98b7e800b 0x1f640b3c07f0e05 0x6660be81988393 0xc20e7c54b001d))) (q (q (w 0x126c0bd403181ae 0x68c47e86f701fe 0x1cec18d85db01a6 0x8c00f895081ff) (w 0x5ee1e589bc803f 0x25a0d1c2ff172d 0x892023c21d008e 0x1fa40e9809d0142)) (q (w 0x177c46c82b5132e 0x74e1a58778812f 0xe1c29b855900e5 0x2f641694073891e) (w 0x55402a41d785ae 0x30606081c880ab 0x254c0bd896916b1 0x72649c824482f7))))))) (q (q (q (q (q (q (w 0x97409f85511185 0x50403481a283bf 0x7961a5877e8347 0x23c074864d0111) (w 0x8045ea408f818a 0x6c458240c5840a 0xc4c04288b283cf 0x7a6204818b0896)) (q (w 0x13620f5c1f70965 0x2c140eb41ef846e 0xe940fe80cb0c6a 0x75e05d89171366) (w 0x3bc064828d0cc5 0x2ec48b81f503fa 0x20dc32040ef9366 0x1a8c13881b703b2))) (q (q (w 0x25cc4738b2b05ae 0xcc427a41d98412 0x7de05f879483e3 0x7dc07e82470f65) (w 0x2df404e8bc883ff 0x43c2ef85d3056e 0xca40498682821f 0x1f0c53287a88407)) (q (w 0x1fe03f87c48423 0x4f40528015001d 0xc7c0f140158c42 0x128c15f413d862e) (w 0x340d641e38942 0x84e0068878835b 0x66a10bc00d04d1 0x3421d419b801a)))) (q (q (q (w 0x89e006861e844b 0xaa2118c00d06bd 0x342034235801a 0x8fe00683aa8477) (w 0x70a0dfc00d037d 0x340a841c3801a 0x2a41b88ab0801b 0x2a607d801b00d6)) (q (w 0x5622681e30029 0x29423482250225 0x902089c4510c42 0x1f7c02041518662) (w 0x90605f877483c7 0x13340b481330a11 0x1ac032801a849f 0x95654087cc84a7))) (q (q (w 0x11a12bc09d16d9 0x63457d4259803e 0x2fa412c418d83b6 0x6341eb85d310d6) (w 0x76c071804683b7 0x1f941eb801f031a 0x6cc2d3401f8c4a 0x25c00f8254808f)) (q (w 0x38e2f7824e803f 0x6364ef847f01e1 0x1cc007839d03d5 0xcac0cf87d502ba) (w 0x1f040ff841703d2 0xf5c2e987e700f2 0x11fc1a281690bde 0x222c05b87e51486))))) (q (q (q (q (w 0x1f943ed87830c4e 0xd42039c01f048e 0x1632029c31f00a6 0xe3c31a8899018a) (w 0x16451081eb015e 0x10242f880f1082e 0x222c1eb834503fe 0xb43f28a4308fe)) (q (w 0xf5c02980b70fce 0x1cc12387e50f06 0x83c331401f803e 0xa340fd80bb015e) (w 0xaf43c488630376 0x1663e487cd00a7 0xe9c191401f803e 0x2d4c05f80b708ba))) (q (q (w 0x22c402f8a431116 0xf1c08e4073803e 0x271c25784b108fa 0xab44ac86a70d86) (w 0x26cc10f8b53017e 0x2ec08185d900be 0x3c601f8202818b 0x282c171889f1422)) (q (w 0x5fc3de81871366 0x47600f80730fc6 0xb2427b81270cc5 0x17d44af89a70c2e) (w 0xc7c09e8899090a 0x2bc50582e3113e 0x176c02f80bb16a6 0x1f8c0bf87bd030e)))) (q (q (q (w 0x7c08e80730fca 0x2d6c1cf80f0803f 0x1e9c50582e3113e 0x124c02f80eb017e) (w 0x7c02c40738396 0x288c0458688803f 0x22e08a87d880b3 0x7a078c5ed0235)) (q (w 0x14c3d9411594ca 0x1f0208ac115017e 0x43a029c11500a6 0x13ea065c4dd0196) (w 0x1eca020c4f90082 0x43e3e080bf14ca 0x14c08ac1a704f5 0x10a41a481bc8237))) (q (q (w 0x14c08d88e9023b 0x3a418e811680a7 0x2fc53287ae81d3 0x604029801f0237) (w 0xf640c6401f80a6 0x49e123877880a7 0x29943dc413d9502 0xc601887be82bb)) (q (w 0x902060c0c10f55 0x4f4540877714ca 0x4f404b8782827b 0x4f612387c4812f) (w 0x14e43e184c703dd 0x163c308824f0a12 0x1e2415e828b163e 0x3c42ec85d3048e)))))) (q (q (q (q (q (w 0x4f40a681690492 0x77404b801f02da 0x1f643c5816681e3 0xa2c58f860e827b) (w 0x17643108789057a 0x5cc00f814d02d2 0x25c078813d14ca 0x642e3894a82cf)) (q (w 0x2fc3d282310026 0x2dc31087b70dfa 0x59c2f787bf01ae 0x7c2e980f1027a) (w 0x6bc4f74013812e 0xd3c125830d0626 0x1bac0a1804d0052 0x150c21282e30c8a))) (q (q (w 0x10243f387cd01ea 0x105c0b4814d068a 0x43c3ed83b10f82 0x4e00f80970026) (w 0x4a014ca810f01 0x4c0d387e70a4e 0x1f140ae80c08027 0xc4c4924097848e)) (q (w 0xb8c0c2889f0296 0x15142a18a07024a 0x2ec03a40c180be 0x4b405788d300be) (w 0x4c123807280eb 0x32e05d80ca80e7 0x1d425480bf0421 0x1eda078c0c10196)))) (q (q (q (w 0x3c406b803100ea 0x4c00f809700e6 0xf34191895a8063 0x227c5ad845b073e) (w 0xcac07282e314de 0x7c08484cd0a26 0x5cc20b80b70fb2 0x4c01887bf0f96)) (q (w 0x15f4062878080e7 0x1d204bc013003e 0x1cc3e980970492 0x1ce01880130f96) (w 0x1efc02f8893059d 0x25e3df85ed02e6 0x92404b80750fa5 0xc43ec80730052))) (q (q (w 0x75c03a40298026 0x1f6c00f80c10faa 0x1f0400980290fce 0x2ec2f140138052) (w 0x10a42be80d3121e 0x1f9c00981a7003e 0x14a009c013034e 0x48408b402980ba)) (q (w 0x19f431a83c1063e 0xc62ed86670cc6 0xc4029c0d109a9 0x2ec05f8789051a) (w 0xa443c4405d815e 0x176009805d00e7 0x1d610e8a270199 0x21ac16c81e705a5))))) (q (q (q (q (w 0x289c10f86351742 0xc204bc5d3043a 0xb6416981d5055e 0x1f542a28226818b) (w 0x56c08882e3108e 0x3d401486eb1416 0x174c2f884090e12 0xc40e887c10053)) (q (w 0x2fc062828d046e 0x2bc04b87830762 0x31605b87e70176 0x584195824b1569) (w 0x86c3e080290faa 0xaac0d8823913da 0xa440a480a105b2 0x2dc2e983b1018a))) (q (q (w 0x25c3c187e7017e 0x1f32014c0bb015e 0x7c02e8029021e 0x2543c040298026) (w 0x23a42be80fe80bb 0x3bc009801f0052 0x27040d2868a8027 0x6a00fc52b130a)) (q (w 0xaec54f4029823e 0x1dea04ac2910ba6 0x1dcc3be87770512 0x1b9414486e2812f) (w 0x1c0a062c6db0dbe 0x231a03fc7d900fe 0x3aa04ecaf5013a 0xd60648107006a)))) (q (q (q (w 0x1f043d189b70f65 0xadc12b88768193 0x8bc0798232819b 0x1edc3cd87c302ae) (w 0x1e6a068c09701c6 0x34406280e300da 0x29943cc4097812e 0xadc04e40c58f2a)) (q (w 0x8340278076813b 0xd424b80ec809f 0x8dc3318061006b 0x25c3c482bd051a) (w 0x18fc3248635009e 0x91c03f85d317c6 0x2bc04e85d9016e 0xd430e404f8176))) (q (q (w 0x17642ac87df057a 0x199c33186490c6a 0x2bc02785590fbe 0xd62ec80b70176) (w 0xd4027c0bf0191 0x1860fd897e806b 0x1f2201ac013006a 0xb5a03bc7bd0236)) (q (w 0xb4c14680cd0d9e 0x29940fb4097856e 0x2c7c2c7409d8f32 0x44c3bc8169047a) (w 0x1e2415e81f30516 0x3360a685d910c6 0x65c0b4806502b1 0x3343e58781058e)))))))) (q (q (q (q (q (q (q (w 0x19603b814d013a 0x11457e85710425 0x163c2cd409d8c42 0x218c3c481f30516) (w 0x216404e800f0bfa 0x5a42f783f30c42 0x1efc37e87770f6a 0x53404b80650f2e)) (q (w 0x2dc123807f00ee 0xec2007c0350026 0x3c0274035936e 0x1e72007c1150026) (w 0x1cc3d1406583c2 0x32203bc013001e 0x10a400980bf1502 0x25e039800e80ff))) (q (q (w 0x113c006806b0495 0x25c3c183b10832 0x4c032807700fe 0x19654087e6801b) (w 0x3c03c80730f81 0x34140800d0116 0x3406587a2801b 0x2a0401a400f8026)) (q (w 0x4c062400f801e 0xf40b54035882e 0x7dc1238034807b 0x8243d740358026) (w 0x11440868863032a 0x1ae37d87a70dba 0x122039cbdf16ad 0x81c46d80eb007a)))) (q (q (q (w 0x2fc057806b00b6 0xd44db80b7048e 0x4140354035801a 0x108a01ec2bd1506) (w 0xec4204844f047e 0xd43ed87a30f06 0x295a007c00f0026 0x226c43e86e9078a)) (q (w 0x113c06389dd0f96 0x1f9c1988419058e 0x1f640b980650f02 0x34009800f0f42) (w 0xcc0578048801f 0x114c0d48a990036 0x3412387b500de 0x22c03c801302be))) (q (q (w 0x1e43e0400d801e 0x36007808b001a 0x343f3800f00e2 0xb4c1468074801b) (w 0x13c15b84dd012a 0x6a007c4290176 0x113c40884651532 0x1e8c3c183b10812)) (q (w 0x34009800f048e 0xd600087c0801f 0x3e00782470059 0x159c0a782c904f9) (w 0x16ac04840498bb6 0xadc30a80c30c3a 0x1e640e387c2809f 0x127c14880c280cb))))) (q (q (q (q (w 0x2acc3d7891d1776 0x1ea415e87890516 0x10a4279806514ca 0x211c4d084d880cb) (w 0x174c5d082370cfa 0x19405d87890992 0x2fc009800d001e 0xc12032c00d00a6)) (q (w 0x2543d2804f01aa 0x13e2ed82490742 0x1ae229813b0131 0x1a0c10a824d1311) (w 0x24c21088250cae 0x6c019806b0f6e 0x114c54c81a904a6 0x13c2ed87970f4a))) (q (q (w 0x2fc02985270396 0x4c006800f00ca 0x13e06b87bc8067 0x119440881750035) (w 0x1de422784090be2 0x14e27987990f4e 0xf2032ca650f29 0xbd40298065058e)) (q (w 0x6e43cb403d817e 0x2e3407c87a480a7 0x14c0e580ab015e 0x168c01c403d807a) (w 0x2bc4f5838d065a 0xf4096871f0e66 0x5dc05f85d30092 0x4c006800f0066)))) (q (q (q (w 0x1f3416387b2801b 0x3405f802d0f46 0x1c2006c013001e 0x1ec43e587a1058e) (w 0x2fc00682470026 0x682006c00d0fce 0x17b416a80430822 0x3407b400f88a2)) (q (w 0x2cc09787ca8027 0xd2c0cc805c805b 0x3401684290067 0x3ac01180e88073) (w 0x8e02f84350636 0x13453081cd06c9 0x114c07980d301d6 0x8c3d082fb026a))) (q (q (w 0x174003808b0072 0xb421485dd0696 0x105c26880b30f96 0x58c37f4023801a) (w 0x9b2016c00d0c4e 0xe6006817d0476 0x85c01c81270f05 0x16ec2e083070c22)) (q (w 0x15140988a8701be 0xe600680d9002a 0x2fb201ec00d0331 0x1bd40fd801f17e6) (w 0x189c258816304a2 0x343bf84a907ae 0x10c53287788087 0xf43b980438f06)))))) (q (q (q (q (q (w 0x8c33a834b0072 0x1e8a019c00d0066 0x105c0328799048e 0x11c24540398cea) (w 0x2f7c4b9893507a2 0x176410487df154e 0x54c381404d8ab6 0x26cc0818009011e)) (q (w 0x134400682490322 0x3404789b280cb 0x134403287db02a6 0x2fcc5b882d280cb) (w 0x7e5ef801f119a 0xa2c12e807b0e11 0x3d43c18229048a 0x105c0608065048e))) (q (q (w 0x3401980390046 0x17c40a385ea80cb 0x1024021801f0c4e 0x1ae00686250952) (w 0x1ac3f2808512a1 0xe402f802300ca 0x2437f40658066 0x34124802f0322)) (q (w 0x2d6c4548b2a8013 0x29bc2b9812509ca 0x2f14113824505c6 0x942a2825d1416) (w 0x1a940184025801a 0x9437f80b5119a 0x17c20b80eb0146 0x5406087c50f9a)))) (q (q (q (w 0x243bc800d0452 0x3043e687c50092 0xcc01c8065002a 0x264c01c40098046) (w 0x299401640158066 0xc41478972804b 0x2d43e287c90146 0x1c53280eb17be)) (q (w 0x17c20b8043119a 0x19400a8025001a 0x2401180330072 0x2453287cc8013) (w 0x2014009400980ca 0xcc000801f0dfa 0x8c20b80530a8a 0x12a4004802708ae))) (q (q (w 0x8c00080090f82 0x1c026808a8027 0xcc00987bd09a2 0x3401180010012) (w 0x4c312805c8027 0x2401180350012 0xcc0e2804e8027 0x400480130f6a)) (q (w 0x8c00087c10046 0x1a5402940158012 0x105c12e8b8d048a 0x1540ec401f801a) (w 0x2e341048053015a 0x8a4045801f0dfa 0x82400a805d000e 0x2400987b5009e))))) (q (q (q (q (w 0x8c00084170066 0xb1c02b4001801a 0x17044194009889e 0x1e0a009c545150e) (w 0x68a00ac34b048e 0x1a400d401f801a 0x34121402380c6 0x9e006822c804b)) (q (w 0x8a2016c00d0489 0x34115402f801a 0xce006813e8063 0x97201ac00d0281) (w 0x341334039801a 0x126006825e8087 0x42a026c00d0ce1 0x340014053801a))) (q (q (w 0x156006827e8007 0xa6a02bc00d0531 0x3414f405d801a 0x1a6006816280cb) (w 0x9e2035c00d0111 0x34150406f801a 0x1d600681c080e3 0xae203bc00d0469)) (q (w 0x340034079801a 0x76006801c800f 0xea03dc00d01b1 0x3409c403b801a) (w 0x216006817c80ff 0x77a002c00d0009 0x340e44089801a 0x1dd402e88ec801b)))) (q (q (q (w 0xd2c3bc877f0002 0x22e1a58781002a 0x127c10281fb0185 0x156c5dd8863057a) (w 0xd14007877d011f 0x10a43c1808b0afa 0x3e1a580150ef2 0x156c06d81e300f9)) (q (w 0x6b409b8780802b 0xc4033801102ca 0x13ac1ca802d0616 0x1df42668133003a) (w 0x7ec14586d7002a 0x1e240f9820d040a 0x22c03d8863057a 0x3c1a58001133a))) (q (q (w 0x22a007c34b0f06 0x1e0a007c00f12e2 0x122400780118696 0xf4007c0010696) (w 0x1ecc12387a6802b 0x1ecc5758ab30002 0x7600087b10f5e 0x162c49a804701b9)) (q (w 0x13444b98bdf0fbe 0x3c0038b030412 0x743d9855b002a 0x3c00380010f56) (w 0x269c3fa804c803b 0xb9444f402d8922 0xf0c28f83130f32 0x1f1c1f4808d0b2e))))))) (q (q (q (q (q (q (w 0x1a3a018c0150706 0x6b401887c50aca 0x11fc24b8bc50112 0x1f7c33986ff0ab2) (w 0x1cc2a2826f051e 0xb43e486e1132a 0xa2c0f981fd02da 0xaf43c488631506)) (q (w 0x740038b0317be 0x1aa016c015001e 0x198c10c864f00a2 0x5426881fd10ca) (w 0x55410c4031803a 0x7400a88650062 0x92c0f687f68063 0xcc01a8597035a))) (q (q (w 0x1bac137801307ee 0x7f410380310402 0x5401781f303ea 0x147c2a2800f0be2) (w 0x2ad400f824a8027 0x60c02d814b0dd6 0xa540db87090312 0xb5c16c804b0556)) (q (w 0x1f6c01789950026 0x5400e8007017a 0x3f43d14013801e 0x743f287e70026) (w 0x70a009c02d0f9a 0x11fc3838223013e 0x1cc3748673051e 0x1e240508a8303e6)))) (q (q (q (w 0x5400782bd10c6 0xfcc28f8451003a 0x13dc563889e803f 0x19cc0358565092e) (w 0x18d403986510fbe 0x134415e80cf0142 0x2c0c02f80eb017a 0x5400780b1000e)) (q (w 0x7c3d0802d803a 0x7e00780070fb2 0x7a018c5f30325 0x204382401f833a) (w 0x1cc339828f08fe 0xb405089370f3e 0x1f5c15e88630f12 0x7400a800f000e))) (q (q (w 0x25e2003c013003e 0x743f287e700ba 0x52003c0070026 0x52009c00712e2) (w 0x340c5401f82f6 0x52c3758ab5021a 0x6dc38481830416 0xb64145802f052a)) (q (w 0x8242be82d70556 0x1f340c78015001e 0x82400e82d7003e 0x1e0098015000e) (w 0x772006c00101cd 0x41538527009e 0x343e0400f800e 0x544b88007001e))))) (q (q (q (q (w 0x60038001037a 0x92003c24703a5 0x38403c400d80fe 0x214002800d0036) (w 0x272a006c5f1005e 0xe9c5ad8389092e 0x88417689d30e5e 0x33c3968053009a)) (q (w 0x173c0758bdf0f12 0x3e2ec805f1696 0x1ed40048799001a 0x1c12387c30f4e) (w 0x25c400640098002 0x260ee8009000e 0x2e8c04280490f95 0xaf405080728027))) (q (q (w 0x190a00ec673002b 0x18dc0bc8689064a 0x132409084db133e 0x1f7c2b482ef0a1e) (w 0x127c24b86bd0d1e 0x218c0588995002a 0x2f42e885d912e2 0x1f0c00ac01d17be)) (q (w 0x2400382470026 0x1f4a003c5270002 0x44a004c0010156 0x1c02009c0fb164a) (w 0x7602a80490172 0x7e038802b0289 0x544188823b07f5 0xfcc19881f10a32)))) (q (q (q (w 0xae000862108a2 0x43bd801d0fa5 0xe4032801e803b 0x2e4380805700ea) (w 0x188453287a9003a 0x1f4c3db834b000e 0x2200ec0010fa2 0x183200ec01d0852)) (q (w 0x7e00386210062 0x1c16380130f61 0x8c17180868027 0x5c112816f0036) (w 0x7c02285390136 0x1e240f986dd0516 0xfcc15e88631506 0x294163802b0f56))) (q (q (w 0x4c00384510c42 0x1c16387750f62 0x6fc1898b988027 0x2c20888f703f2) (w 0x1e0404280050152 0x3ec1f984510226 0x4c00a8007164a 0x2e0068780800b)) (q (w 0x4e0178085004d 0x14e400c80a70ef9 0x1bc01d80770b72 0x229c3b980b90dea) (w 0x188453280130eea 0x1c3c4828b0016 0x14000801d0b9e 0x1e52005c01d0696)))))) (q (q (q (q (q (w 0x1c5328015001e 0x2c00e834b000a 0x23dc2e38028800b 0x14640a88331037e) (w 0x21b2005c3f308a2 0x10c29c8559024a 0x7cc1458a670b36 0x188415e88630f12)) (q (w 0x17642e7800707e6 0x1e9200bc08501f6 0x1c3108069002a 0x18c23380828033) (w 0x66c2a6887b0c1e 0xa2c36f801f0256 0x1e2454181f30f4a 0x188415e8863002a))) (q (q (w 0x1efc00c800707e6 0x5e3df8777002e 0x1ddc009caeb0025 0x3a00cc0050696) (w 0x5c3cb801902e2 0x16002834b003a 0x1eba007c01303ca 0x1c0078a65002a)) (q (w 0x149c00e80050f7a 0x140d5877a800b 0x23c002400f8002 0x201c36b4015868a) (w 0x3cc11982bd00da 0x543be822f02ae 0x10200ac005000e 0x13242bd87df00c2)))) (q (q (q (w 0x6600280178ab6 0x162003ca65000d 0x218c2b085830162 0x1bd401c81190c32) (w 0x229c15e80050172 0x1dcc00c80070eea 0x3c1a58781002a 0x144b880010bb2)) (q (w 0x142ec8016800f 0x144b88012801f 0xd2c3bb4007800e 0xa2c0134013800e) (w 0x5a456782ab05a6 0x1edc00787b9002b 0x2140178249000e 0x144b880010026))) (q (q (w 0x1e00880058a4e 0x1f02007c0050201 0x157c47a4011800a 0x6d41c682af0082) (w 0x27b426d82d305b2 0x9401381250516 0x173c50e801111fa 0x176c12480090992)) (q (w 0x1c0178085001a 0x5400287da8013 0x1c042802f0012 0x141a480028013) (w 0x1f02006c0010012 0x143d182c7023a 0x1ecc002800d0f9a 0x2b9c001400d800a))))) (q (q (q (w 0x4400287cc8023 0x460048001001a 0x245328ae70f81 0x4400687b3000a) (w 0xc3e6400d800a 0xdc00280090002 0x48c0e74003801a 0x3c1ce87e70076)) (q (w 0x17c401780b10c5a 0x1324267857d017a 0x2c0c3ed8a1d0242 0x1f5401b87a30016) (w 0x25e40008005001a 0x22d2005c00d000a 0x11c0c189eb175e 0x63c35e81290a7a))) (q (q (w 0x1410485d5132a 0x25cc16b800d0012 0x1f5400587e50412 0x2e0008009000a) (w 0x63c34d8a8307bd 0x2c401f889903b2 0x29045a580eb0042 0x267c02f82e90a1e)) (q (w 0x1c12480bd0016 0xdc3e080030952 0x1400680090faa 0x2) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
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
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2400 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 35 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h10 h12 h15 h16 h28 h32 h33 h44 h52 h53 h60 h62 h64 h76 h96 h110 h122 h127 h188
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u74 := (R u10 Z459 10)
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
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
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2744256 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1195,(R u57 Z2070 57),(R u121 Z3150 121)⟩,⟨(R Z296 u69 69),(R u85 Z1487 85),Z2383,Z3642⟩,⟨(R (R Z722 u74 74) u110 110),Z1755,Z2626,Z3953⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 (R Z1904 u69 69) 101),Z2863,(R Z4063 u62 62)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u57 Z1245 57),(R (R (R Z2166 u74 74) u110 110) u122 122),Z3304⟩,⟨Z406,Z1544,Z2409,Z3745⟩,⟨(R u85 (R u65 Z873 65) 85),Z1782,Z2686,Z3996⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),(R u37 Z1960 37),(R u57 Z2916 57),(R Z4112 u62 62)⟩⟩,⟨⟨(R u1 Z104 1),(R (R Z1337 u74 74) u122 122),Z2217,Z3385⟩,⟨(R u10 Z478 10),Z1566,(R Z2484 u110 110),Z3824⟩,⟨Z929,Z1815,(R (R Z2777 u53 53) u62 62),(R Z4016 u127 127)⟩,⟨(R u85 Z1106 85),(R u101 Z2000 101),(R u121 Z2939 121),(R Z4132 u127 127)⟩⟩,⟨⟨Z164,Z1390,(R u37 Z2287 37),Z3519⟩,⟨Z554,(R u101 (R u65 Z1704 65) 101),Z2577,Z3909⟩,⟨Z967,Z1859,Z2814,Z4039⟩,⟨(R u85 Z1157 85),Z2042,(R u57 Z3010 57),(R Z4161 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u32 Z1200 32),(R u121 Z2093 121),Z3199⟩,⟨(R Z323 u5 5),Z1496,Z2388,Z3651⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),Z1759,Z2642,(R Z3960 u127 127)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u37 Z1908 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4084⟩⟩,⟨⟨(R u65 Z65 65),(R u121 Z1265 121),Z2170,Z3317⟩,⟨(R u65 Z450 65),(R Z1550 u96 96),Z2435,Z3756⟩,⟨Z896,(R Z1791 u33 33),(R Z2695 u124 124),Z4000⟩,⟨(R u85 Z1066 85),(R u37 Z1970 37),(R u57 Z2922 57),Z4116⟩⟩,⟨⟨(R u65 Z130 65),Z1341,Z2221,Z3447⟩,⟨(R u15 (R u12 Z513 12) 15),(R u15 Z1573 15),(R u57 Z2490 57),Z3868⟩,⟨Z934,Z1822,Z2792,Z4022⟩,⟨(R u85 Z1110 85),Z2017,(R u121 Z2943 121),Z4137⟩⟩,⟨⟨Z180,Z1422,(R u101 Z2320 101),Z3525⟩,⟨(R u12 (R u10 Z567 10) 12),Z1726,(R Z2588 u122 122),(R Z3916 u62 62)⟩,⟨Z971,Z1868,(R Z2829 u53 53),Z4043⟩,⟨(R u85 Z1168 85),Z2047,(R u57 Z3014 57),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,(R u121 Z2106 121),(R (R Z3209 u110 110) u122 122)⟩,⟨Z353,(R u32 Z1511 32),(R u15 Z2392 15),Z3666⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z1763,Z2646,Z3984⟩,⟨Z1037,(R u101 Z1932 101),Z2889,(R Z4100 u62 62)⟩⟩,⟨⟨(R Z87 u74 74),(R u121 Z1277 121),(R (R Z2193 u44 44) u171 171),Z3322⟩,⟨(R u12 (R u10 Z463 10) 12),(R u32 Z1557 32),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3811⟩,⟨Z901,Z1799,(R u101 (R u85 Z2736 85) 101),Z4004⟩,⟨(R u21 Z1077 21),(R Z1983 u167 167),(R u57 Z2926 57),(R Z4122 u62 62)⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1364 u28 28) u155 155),Z2254,Z3495⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2541,Z3899⟩,⟨Z944,(R (R (R Z1843 u44 44) u52 52) u164 164),Z2797,Z4026⟩,⟨Z1129,Z2025,(R u60 (R u57 Z2949 57) 60),Z4144⟩⟩,⟨⟨(R Z192 u76 76),(R u21 Z1449 21),Z2333,Z3602⟩,⟨(R (R Z665 u69 69) u79 79),Z1732,(R Z2593 u122 122),Z3943⟩,⟨Z982,(R u37 Z1879 37),Z2839,Z4052⟩,⟨Z1180,Z2052,(R u121 Z3041 121),Z1180⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1230 u96 96),(R u10 Z2124 10),(R (R Z3233 u64 64) u191 191)⟩,⟨Z396,Z1532,Z2399,Z3690⟩,⟨(R u21 (R u1 Z847 1) 21),Z1772,Z2679,Z3992⟩,⟨(R u21 Z1044 21),(R u101 Z1941 101),Z2909,Z4105⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1310 u28 28) u154 154),Z2202,Z3328⟩,⟨(R u12 (R u10 Z472 10) 12),(R u32 (R u15 Z1561 15) 32),Z2478,Z3818⟩,⟨Z923,Z1810,Z2753,Z4010⟩,⟨(R u21 Z1083 21),(R u101 Z1995 101),(R u121 Z2935 121),Z4126⟩⟩,⟨⟨(R u12 Z156 12),Z1373,(R (R Z2275 u76 76) u124 124),Z3501⟩,⟨(R u12 Z522 12),(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2563 u52 52) u178 178),Z3905⟩,⟨Z956,Z1847,Z2806,(R Z4033 u127 127)⟩,⟨(R u21 Z1140 21),Z2029,(R u60 (R u57 Z3000 57) 60),(R Z4152 u62 62)⟩⟩,⟨⟨Z284,(R u21 Z1458 21),Z2347,Z3633⟩,⟨(R u10 Z690 10),Z1750,(R (R Z2615 u52 52) u179 179),Z3949⟩,⟨Z990,(R u101 Z1891 101),(R Z2856 u127 127),Z4056⟩,⟨(R u32 Z1190 32),Z2057,(R u57 Z3124 57),(R u32 Z1190 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u32 Z1196 32),(R u57 Z2074 57),(R Z3155 u127 127)⟩,⟨(R Z298 u69 69),(R u85 Z1488 85),Z2385,Z3644⟩,⟨(R (R Z723 u74 74) u110 110),Z1756,Z2630,Z3954⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z1905,Z2869,(R Z4064 u127 127)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u57 Z1248 57),(R (R Z2167 u74 74) u122 122),(R (R (R Z3312 u96 96) u124 124) u127 127)⟩,⟨(R u10 (R u1 Z408 1) 10),Z1545,Z2413,Z3746⟩,⟨(R u85 (R u65 Z875 65) 85),Z1785,Z2689,Z3997⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R u57 Z2917 57),(R Z4113 u127 127)⟩⟩,⟨⟨(R u65 Z117 65),(R (R Z1338 u74 74) u122 122),Z2218,Z3413⟩,⟨(R u10 Z479 10),(R u15 Z1569 15),(R Z2485 u110 110),Z3825⟩,⟨Z930,Z1817,(R (R Z2778 u53 53) u62 62),Z4017⟩,⟨(R u85 Z1107 85),Z2009,(R u121 Z2940 121),Z4133⟩⟩,⟨⟨Z174,Z1391,(R u37 Z2290 37),Z3521⟩,⟨Z558,Z1712,Z2580,Z3910⟩,⟨Z968,Z1865,Z2815,Z4040⟩,⟨(R u85 Z1159 85),Z2043,(R u57 Z3011 57),(R Z4163 u62 62)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1201,(R u121 Z2096 121),(R (R Z3205 u110 110) u122 122)⟩,⟨Z333,Z1500,(R u15 Z2389 15),Z3661⟩,⟨(R (R (R u15 Z748 15) u16 16) u143 143),Z1760,Z2643,Z3981⟩,⟨Z1024,(R u37 Z1910 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4086⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),Z2188,Z3318⟩,⟨(R Z455 u74 74),Z1553,Z2437,Z3765⟩,⟨Z897,Z1796,(R Z2697 u124 124),Z4001⟩,⟨(R u85 Z1069 85),(R u37 Z1971 37),(R u57 Z2923 57),Z4117⟩⟩,⟨⟨Z139,Z1358,Z2222,Z3449⟩,⟨(R u12 Z515 12),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z2511 u33 33) u53 53),Z3870⟩,⟨Z936,Z1825,Z2793,Z4023⟩,⟨(R u85 Z1111 85),Z2019,(R u121 Z2944 121),(R Z4139 u62 62)⟩⟩,⟨⟨Z183,(R (R (R Z1445 u76 76) u96 96) u124 124),(R u101 Z2322 101),Z3560⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1727,(R Z2589 u122 122),(R Z3917 u127 127)⟩,⟨Z972,Z1869,(R Z2830 u53 53),Z4046⟩,⟨(R u85 Z1169 85),Z2048,(R u57 Z3015 57),(R u85 Z1169 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1218,(R u121 Z2109 121),(R (R Z3210 u110 110) u122 122)⟩,⟨(R (R Z374 u16 16) u136 136),(R u32 Z1512 32),Z2394,Z3668⟩,⟨Z830,Z1765,Z2674,Z3985⟩,⟨Z1038,(R u101 Z1934 101),Z2906,(R Z4102 u127 127)⟩⟩,⟨⟨Z88,Z1288,(R (R Z2194 u44 44) u171 171),Z3323⟩,⟨(R u10 Z469 10),(R u32 Z1558 32),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3813⟩,⟨Z904,Z1800,(R u101 (R u85 Z2742 85) 101),Z4006⟩,⟨(R u21 Z1078 21),(R u101 Z1985 101),(R u57 Z2927 57),(R Z4123 u127 127)⟩⟩,⟨⟨(R u12 Z150 12),(R (R Z1365 u28 28) u155 155),Z2260,Z3496⟩,⟨(R u15 (R u12 Z519 12) 15),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2548,Z3900⟩,⟨Z945,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2798,Z4027⟩,⟨(R u21 Z1130 21),Z2026,(R u60 (R u57 Z2950 57) 60),(R Z4146 u62 62)⟩⟩,⟨⟨(R Z193 u76 76),(R u21 Z1452 21),Z2340,Z3604⟩,⟨(R (R Z668 u69 69) u79 79),(R Z1734 u33 33),Z2594,Z3944⟩,⟨Z983,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2842,Z4053⟩,⟨Z1182,Z2054,Z3105,Z1182⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1235,(R u10 Z2135 10),(R (R Z3234 u64 64) u191 191)⟩,⟨Z402,Z1533,(R u15 Z2400 15),Z3691⟩,⟨(R u21 (R u1 Z849 1) 21),Z1773,Z2680,Z3993⟩,⟨(R u21 Z1045 21),(R Z1957 u110 110),Z2910,Z4106⟩⟩,⟨⟨(R u1 Z92 1),Z1319,Z2205,Z3352⟩,⟨(R u12 (R u10 Z473 10) 12),(R u32 Z1562 32),Z2479,Z3820⟩,⟨Z924,Z1811,Z2765,(R Z4013 u62 62)⟩,⟨(R u21 Z1085 21),(R u101 Z1996 101),(R u121 Z2936 121),Z4128⟩⟩,⟨⟨(R u12 Z158 12),Z1375,Z2276,Z3505⟩,⟨(R u15 Z530 15),(R u101 (R u65 Z1692 65) 101),(R (R Z2565 u52 52) u178 178),Z3906⟩,⟨Z957,Z1852,Z2811,Z4034⟩,⟨(R u21 Z1142 21),Z2030,(R u60 (R u57 Z3001 57) 60),(R Z4153 u127 127)⟩⟩,⟨⟨Z286,(R u85 Z1475 85),(R Z2353 u62 62),Z3635⟩,⟨(R (R Z695 u16 16) u142 142),Z1752,(R (R Z2616 u52 52) u179 179),Z3950⟩,⟨Z992,(R u101 Z1894 101),(R Z2858 u127 127),Z4057⟩,⟨(R u32 Z1191 32),Z2060,(R (R Z3129 u53 53) u62 62),(R u32 Z1191 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u32 Z1197 32),(R u57 Z2076 57),Z3188⟩,⟨Z300,(R u85 Z1490 85),(R u15 Z2386 15),Z3645⟩,⟨(R u15 Z743 15),Z1757,Z2639,Z3957⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u37 Z1906 37),Z2875,Z4080⟩⟩,⟨⟨(R u1 Z45 1),(R u57 Z1251 57),(R (R (R Z2168 u74 74) u110 110) u122 122),(R (R (R Z3313 u96 96) u124 124) u127 127)⟩,⟨(R u65 Z443 65),Z1546,(R (R Z2432 u79 79) u127 127),Z3747⟩,⟨Z883,(R Z1787 u33 33),Z2692,Z3998⟩,⟨(R u85 Z1062 85),(R u37 Z1962 37),(R u57 Z2919 57),Z4114⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1339 u74 74) u122 122),Z2219,Z3417⟩,⟨(R u10 Z484 10),Z1571,(R Z2487 u110 110),Z3854⟩,⟨Z932,Z1818,Z2790,Z4018⟩,⟨(R u85 Z1108 85),Z2011,(R u121 Z2941 121),Z4134⟩⟩,⟨⟨Z177,Z1392,(R u37 Z2291 37),Z3522⟩,⟨(R (R Z559 u76 76) u79 79),Z1723,Z2583,Z3911⟩,⟨Z969,Z1866,Z2823,Z4041⟩,⟨(R u85 Z1166 85),Z2045,(R u57 Z3012 57),(R Z4164 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1202 32),(R u121 Z2100 121),(R Z3206 u122 122)⟩,⟨Z336,(R u32 Z1501 32),Z2390,Z3663⟩,⟨Z818,Z1761,Z2644,Z3982⟩,⟨Z1026,(R u37 Z1911 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4090⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),(R (R Z2191 u44 44) u171 171),Z3319⟩,⟨(R u12 (R u10 Z460 10) 12),(R u32 Z1554 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3773⟩,⟨Z898,Z1797,(R Z2698 u124 124),Z4002⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u37 Z1972 37),(R u57 Z2924 57),Z4119⟩⟩,⟨⟨Z141,(R (R Z1362 u28 28) u155 155),Z2250,Z3488⟩,⟨(R u12 Z516 12),(R u32 Z1608 32),(R u121 Z2516 121),Z3872⟩,⟨Z941,(R (R (R Z1839 u44 44) u52 52) u164 164),Z2794,Z4024⟩,⟨(R u85 Z1112 85),Z2022,(R (R u121 Z2945 121) u122 122),(R Z4140 u127 127)⟩⟩,⟨⟨Z186,(R (R (R Z1446 u76 76) u96 96) u124 124),(R Z2325 u110 110),Z3598⟩,⟨(R Z643 u5 5),Z1728,(R Z2591 u122 122),Z3941⟩,⟨Z980,Z1870,(R Z2832 u53 53),(R Z4048 u62 62)⟩,⟨(R u85 Z1170 85),Z2049,(R u121 Z3039 121),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1221,Z2112,Z3231⟩,⟨(R (R Z378 u16 16) u136 136),(R u32 Z1514 32),(R u15 Z2395 15),Z3670⟩,⟨(R u21 (R u1 Z836 1) 21),Z1770,Z2676,Z3986⟩,⟨Z1040,(R u101 Z1937 101),Z2907,Z4103⟩⟩,⟨⟨(R u1 Z89 1),(R u10 Z1296 10),(R (R Z2195 u44 44) u171 171),Z3325⟩,⟨(R u12 (R u10 Z470 10) 12),(R u32 (R u15 Z1559 15) 32),Z2467,Z3816⟩,⟨Z908,Z1801,(R u101 (R u85 Z2745 85) 101),Z4008⟩,⟨(R u21 Z1080 21),(R u101 Z1986 101),(R u57 Z2928 57),Z4124⟩⟩,⟨⟨Z151,(R (R Z1366 u28 28) u155 155),(R (R Z2273 u76 76) u124 124),Z3498⟩,⟨(R u12 Z520 12),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2560,Z3901⟩,⟨Z946,Z1845,Z2802,Z4030⟩,⟨(R u21 Z1131 21),Z2027,(R u57 Z2954 57),(R Z4147 u127 127)⟩⟩,⟨⟨(R Z270 u5 5),(R u21 Z1455 21),Z2342,Z3613⟩,⟨(R (R Z670 u69 69) u79 79),(R Z1737 u33 33),Z2610,Z3945⟩,⟨Z985,(R u101 Z1889 101),Z2851,Z4054⟩,⟨(R u32 Z1187 32),Z2055,(R u57 Z3117 57),(R u32 Z1187 32)⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1239 57),(R (R Z2138 u44 44) u170 170),(R (R Z3235 u64 64) u191 191)⟩,⟨Z404,Z1536,(R u15 Z2401 15),Z3694⟩,⟨(R u85 (R u65 Z862 65) 85),Z1774,Z2683,Z3994⟩,⟨(R u21 Z1050 21),Z1958,Z2911,Z4107⟩⟩,⟨⟨(R u1 Z102 1),Z1325,Z2206,Z3375⟩,⟨(R u12 (R u10 Z474 10) 12),(R u32 (R u15 Z1563 15) 32),(R Z2482 u110 110),Z3821⟩,⟨Z925,Z1813,Z2766,(R Z4014 u62 62)⟩,⟨(R u85 Z1103 85),(R u101 Z1997 101),(R u121 Z2937 121),Z4129⟩⟩,⟨⟨(R u12 Z159 12),Z1388,(R u37 Z2278 37),Z3506⟩,⟨(R u15 Z531 15),(R u101 (R u65 Z1698 65) 101),(R Z2566 u178 178),Z3907⟩,⟨Z959,Z1855,Z2812,Z4037⟩,⟨(R u21 Z1144 21),Z2034,(R u60 (R u57 Z3002 57) 60),Z4155⟩⟩,⟨⟨Z287,(R u85 Z1481 85),(R Z2354 u62 62),Z3639⟩,⟨Z700,Z1753,(R (R Z2618 u52 52) u179 179),Z3951⟩,⟨Z995,(R u101 Z1895 101),Z2859,Z4058⟩,⟨(R u32 Z1193 32),Z2064,(R u121 Z3137 121),(R u32 Z1193 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u32 Z1199 32),(R u57 Z2080 57),Z3193⟩,⟨(R u15 Z305 15),(R u85 Z1493 85),Z2387,Z3649⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),Z1758,Z2641,(R Z3959 u62 62)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u37 Z1907 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4082⟩⟩,⟨⟨(R u65 Z64 65),Z1256,(R (R (R Z2169 u74 74) u110 110) u122 122),(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨(R u65 Z447 65),(R Z1547 u96 96),(R (R Z2434 u79 79) u127 127),Z3749⟩,⟨Z894,(R Z1788 u33 33),(R Z2694 u124 124),Z3999⟩,⟨(R u85 Z1065 85),(R u37 Z1969 37),(R u57 Z2921 57),Z4115⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1340 u74 74) u122 122),Z2220,Z3446⟩,⟨Z512,(R u15 Z1572 15),Z2488,Z3866⟩,⟨Z933,Z1819,Z2791,Z4021⟩,⟨(R u85 Z1109 85),Z2016,(R u121 Z2942 121),Z4136⟩⟩,⟨⟨Z179,Z1393,(R u101 Z2316 101),Z3524⟩,⟨(R (R Z560 u76 76) u79 79),Z1724,Z2586,Z3914⟩,⟨Z970,Z1867,Z2824,Z4042⟩,⟨(R u85 Z1167 85),Z2046,(R u57 Z3013 57),(R (R Z4167 u62 62) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1214,(R u121 Z2102 121),(R (R Z3207 u110 110) u122 122)⟩,⟨(R (R Z352 u69 69) u79 79),(R u32 Z1503 32),(R u15 Z2391 15),Z3665⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1762,Z2645,Z3983⟩,⟨Z1030,(R u37 Z1913 37),Z2887,Z4096⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1274 121),(R (R Z2192 u44 44) u171 171),Z3321⟩,⟨(R u12 (R u10 Z462 10) 12),(R u32 (R u15 Z1556 15) 32),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3810⟩,⟨Z899,Z1798,(R Z2699 u124 124),Z4003⟩,⟨Z1076,(R u37 Z1974 37),(R u57 Z2925 57),Z4120⟩⟩,⟨⟨(R u12 Z146 12),(R (R Z1363 u28 28) u155 155),Z2251,Z3491⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2537,Z3898⟩,⟨Z943,(R (R (R Z1842 u44 44) u52 52) u164 164),Z2796,Z4025⟩,⟨Z1128,Z2023,(R u60 (R u57 Z2948 57) 60),Z4141⟩⟩,⟨⟨(R Z191 u76 76),Z1447,Z2330,Z3601⟩,⟨Z650,Z1729,(R Z2592 u122 122),Z3942⟩,⟨Z981,(R u37 Z1873 37),Z2838,(R Z4049 u127 127)⟩,⟨(R u85 Z1171 85),Z2051,(R u121 Z3040 121),(R u85 Z1171 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1227,Z2117,(R (R Z3232 u64 64) u191 191)⟩,⟨Z384,(R Z1525 u62 62),(R u15 Z2398 15),Z3689⟩,⟨(R u21 (R u1 Z842 1) 21),Z1771,Z2677,Z3990⟩,⟨Z1041,(R u101 Z1938 101),Z2908,Z4104⟩⟩,⟨⟨(R u1 Z90 1),(R u10 Z1305 10),Z2201,Z3327⟩,⟨(R u12 (R u10 Z471 10) 12),(R u32 Z1560 32),Z2468,Z3817⟩,⟨Z922,Z1808,(R u101 (R u85 Z2746 85) 101),Z4009⟩,⟨(R u21 Z1081 21),(R u101 Z1987 101),(R (R u57 Z2929 57) u185 185),Z4125⟩⟩,⟨⟨(R u12 Z155 12),Z1372,(R (R Z2274 u76 76) u124 124),Z3500⟩,⟨(R u12 Z521 12),(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R (R Z2562 u52 52) u178 178),Z3902⟩,⟨Z954,Z1846,Z2803,(R Z4032 u62 62)⟩,⟨(R u21 Z1133 21),Z2028,(R u57 Z2955 57),Z4150⟩⟩,⟨⟨(R Z272 u5 5),(R u21 Z1456 21),Z2344,Z3632⟩,⟨Z671,Z1749,Z2613,Z3948⟩,⟨Z989,(R u101 Z1890 101),(R Z2853 u127 127),Z4055⟩,⟨Z1189,Z2056,(R u57 Z3118 57),Z1189⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u57 Z1242 57),(R (R Z2164 u110 110) u122 122),(R (R Z3236 u64 64) u191 191)⟩,⟨Z405,Z1543,(R u15 Z2402 15),Z3696⟩,⟨(R u85 (R u65 Z868 65) 85),Z1775,Z2685,Z3995⟩,⟨(R u21 Z1053 21),(R u37 Z1959 37),(R u57 Z2915 57),Z4110⟩⟩,⟨⟨(R u1 Z103 1),(R Z1336 u122 122),Z2211,Z3378⟩,⟨(R u12 (R u10 Z475 10) 12),(R u15 Z1565 15),(R Z2483 u110 110),Z3823⟩,⟨Z927,Z1814,Z2769,(R Z4015 u127 127)⟩,⟨(R u85 Z1104 85),(R u101 Z1998 101),(R u121 Z2938 121),(R Z4131 u62 62)⟩⟩,⟨⟨(R u12 Z161 12),Z1389,(R u37 Z2281 37),Z3517⟩,⟨Z532,(R u101 (R u65 Z1703 65) 101),(R (R Z2567 u52 52) u178 178),Z3908⟩,⟨Z962,Z1858,Z2813,Z4038⟩,⟨(R u85 Z1156 85),Z2035,(R u60 (R u57 Z3003 57) 60),(R Z4159 u62 62)⟩⟩,⟨⟨Z288,(R u85 Z1482 85),Z2382,Z3641⟩,⟨(R (R Z719 u74 74) u110 110),Z1754,(R (R Z2619 u52 52) u179 179),Z3952⟩,⟨Z1001,(R u101 Z1898 101),Z2862,Z4061⟩,⟨Z1194,(R u57 Z2067 57),(R u121 Z3138 121),Z1194⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
