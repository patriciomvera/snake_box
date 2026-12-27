import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2756143 : Store4 := (node (node (node (node (node (lf 57349) (lf 12819226791) (lf 14430150867) (lf 139105000063164)) (node (lf 95118293082253) (lf 12550824091) (lf 14295867549) (lf 3293521)) (node (lf 180244) (lf 4362567728) (lf 1892455) (lf 11274838056)) (node (lf 15503532199) (lf 1679555) (lf 13503516619794991923246) (lf 139652204838996))) (node (node (lf 2483200005) (lf 12953460911) (lf 1761367) (lf 3195139)) (node (lf 1204243) (lf 33538661785629) (lf 69825364451415) (lf 9663963152)) (node (lf 6375858199) (lf 1614019) (lf 1908841) (lf 117659824472116)) (node (lf 128104984289445) (lf 15906513101) (lf 16040927409) (lf 126459138850916))) (node (node (lf 4764803079) (lf 12550840499) (lf 972895731106496662) (lf 3309861)) (node (lf 1946329093) (lf 139101174472877) (lf 1144037465621479630) (lf 10469269532)) (node (lf 55528357437477) (lf 954875284410613892) (lf 136904835915945) (lf 12885778496)) (node (lf 1532079) (lf 14027448519) (lf 2056403) (lf 17047576702))) (node (node (lf 2751537159) (lf 103366241058964) (lf 1794203) (lf 3309875)) (node (lf 810733704834072708) (lf 8523341871) (lf 1053968771944571074) (lf 11274616867)) (node (lf 125906229502117) (lf 1035945575395639430) (lf 68726792429645) (lf 1925187)) (node (lf 11611185293) (lf 12396644407632502292496) (lf 8523833435) (lf 11611185293)))) (node (node (node (lf 9518817198302440767492) (lf 16040452239) (lf 14430134419) (lf 69827176415294)) (node (lf 9961593105863934074886) (lf 35738222026805) (lf 1008926177527169180) (lf 3178861)) (node (lf 102814874558611) (lf 106115557105825) (lf 495453140528414758) (lf 123156577386536)) (node (lf 15503515783) (lf 1794255) (lf 16040911023) (lf 14362173526))) (node (node (lf 9463472261) (lf 106114751766673) (lf 51682885648406) (lf 3293443)) (node (lf 5570224147) (lf 95507501207548606221221916) (lf 6376054863) (lf 9664225296)) (node (lf 106113677893777) (lf 1613893) (lf 8121032807) (lf 12080472116)) (node (lf 1044928033423917192) (lf 1941709) (lf 1071986469257216176) (lf 138553766936676))) (node (node (lf 9597689991) (lf 12550824083) (lf 136903762043093) (lf 3309863)) (node (lf 5704425477) (lf 139100905971869) (lf 6510329936) (lf 10469531676)) (node (lf 55528894341157) (lf 6912860231) (lf 16712016041) (lf 139650862661696)) (node (lf 1417261) (lf 16040714439) (lf 1728691) (lf 1417261))) (node (node (lf 2751602697) (lf 12752142486) (lf 16980386011) (lf 3350935)) (node (lf 1237015) (lf 12953575599) (lf 486445941139456068) (lf 1597475)) (node (lf 1026919682631073957) (lf 5436399625) (lf 16980484325) (lf 16912449603)) (node (lf 15906218125) (lf 15101206733) (lf 16980598971) (lf 15906218125)))) (node (node (node (lf 1204359) (lf 35737416605737) (lf 5704925204) (lf 140203773386943)) (node (lf 360314359609655304) (lf 68723570860085) (lf 69825498701915) (lf 3211631)) (node (lf 1286173) (lf 869299194305052832) (lf 495452590436827174) (lf 15771959336)) (node (lf 57727112241161) (lf 1053962173398220994) (lf 140203773452495) (lf 139652339056726))) (node (node (lf 11074117765) (lf 12953460905) (lf 119311441748167) (lf 3293455)) (node (lf 10403111059) (lf 139101174472891) (lf 123710025195735) (lf 123154966773776)) (node (lf 105563922071696) (lf 5704818693) (lf 66527500738601) (lf 139650057355316)) (node (lf 483373) (lf 6376005711) (lf 1007715) (lf 136354877866086))) (node (node (lf 10134610055) (lf 32988906012692) (lf 136354006221012) (lf 3244331)) (node (lf 83418980840616371454885892) (lf 9298010295745849426076) (lf 123710025179297) (lf 123155772080156)) (node (lf 88255274414894044026257412) (lf 56630687948871) (lf 909419) (lf 14362894422)) (node (lf 7315267629) (lf 16040714383) (lf 2040040) (lf 7315267629))) (node (node (lf 92918464454791) (lf 1531963) (lf 16980336797) (lf 3227975)) (node (lf 712727) (lf 17114325167) (lf 125909316706469) (lf 15301640227)) (node (lf 1368103) (lf 57179302821896) (lf 16980484269) (lf 117661971955796)) (node (lf 4228259887) (lf 1008921229322190992) (lf 9372081034554964132026) (lf 4228259887)))) (node (node (node (lf 1089541) (lf 11215908654132681342992) (lf 14564368533) (lf 140203706269886)) (node (lf 7674638247921714299016) (lf 68723839311925) (lf 6510338135) (lf 3252619)) (node (lf 32987295154188) (lf 565315) (lf 1071984270166999206) (lf 105565196386356)) (node (lf 468400752277372936) (lf 7315497029) (lf 9372022478413690945710) (lf 15772418144))) (node (node (lf 13221798021) (lf 3959857203) (lf 118211661586583) (lf 3293461)) (node (lf 1220629) (lf 106115557138605) (lf 140202833862863) (lf 15771762704)) (node (lf 417827) (lf 97926681115943859833552900) (lf 136904835916005) (lf 117660629778496)) (node (lf 10994736881380318609442) (lf 5302181903) (lf 811059) (lf 16644923512))) (node (node (lf 13355901063) (lf 103366241173668) (lf 6376087635) (lf 3178801)) (node (lf 99516339626117) (lf 4362592303) (lf 1013431976446263456) (lf 15771861020)) (node (lf 99517145063557) (lf 118211393151111) (lf 1958123) (lf 15302418532)) (node (lf 11879686309) (lf 6510223437) (lf 2056315) (lf 11879686309))) (node (node (lf 9887797121270329483268) (lf 12819341499) (lf 16980385997) (lf 3293515)) (node (lf 117657878806662) (lf 35738289143856) (lf 1062977070778040484) (lf 16912449571)) (node (lf 10847144907794593103878) (lf 745549) (lf 9298226494919463764140) (lf 14227955796)) (node (lf 7449600047) (lf 5704933395) (lf 8389607484) (lf 7449600047))))) (node (node (node (node (lf 155655) (lf 11745419407) (lf 14698586323) (lf 2089087)) (node (lf 112710479126669) (lf 16845856923) (lf 16980287645) (lf 3277139)) (node (lf 1476558856) (lf 106115691421873) (lf 61029808365639) (lf 13087604776)) (node (lf 127004935774343) (lf 1794253) (lf 13503584176538449985582) (lf 123159664394326))) (node (node (lf 4630683653) (lf 11879702673) (lf 47834326425623) (lf 3227907)) (node (lf 1543675923) (lf 68723570810925) (lf 6376087639) (lf 92368640737296)) (node (lf 34086605471758) (lf 1630403) (lf 66527500755045) (lf 123157382692916)) (node (lf 792726454291169416) (lf 1679557) (lf 15638077617) (lf 15301697636))) (node (node (lf 2617434119) (lf 12148170899) (lf 999917878962077846) (lf 3326245)) (node (lf 3557007381) (lf 139101174472861) (lf 1843297) (lf 92369446043676)) (node (lf 29139809902597) (lf 1026932878448541828) (lf 16712016101) (lf 15772155968)) (node (lf 1925295) (lf 14966989007) (lf 2056371) (lf 138555109113976))) (node (node (lf 73735) (lf 12819259543) (lf 14967070931) (lf 3178813)) (node (lf 954848892909928580) (lf 11732696719620923932718) (lf 1876069) (lf 12080021539)) (node (lf 125905692565637) (lf 5436399685) (lf 68726792429613) (lf 1597547)) (node (lf 15906218149) (lf 15101206735) (lf 8523833403) (lf 15906218149)))) (node (node (node (lf 1106053) (lf 1450033) (lf 8043744303020015894674) (lf 69826371108926)) (node (lf 113811198713999) (lf 35738222026781) (lf 1135030266031079580) (lf 3244397)) (node (lf 119857237680274) (lf 869299194305052832) (lf 4058752127208773959718) (lf 125355600674856)) (node (lf 1035923583082487942) (lf 1925327) (lf 17114718415) (lf 15772336214))) (node (node (lf 10000343173) (lf 12953460909) (lf 47834259308566) (lf 3326211)) (node (lf 10134659219) (lf 95509714816837451367415836) (lf 8523604055) (lf 13087408144)) (node (lf 123705863938193) (lf 5704884293) (lf 66527500754985) (lf 15772057652)) (node (lf 1044931881915957384) (lf 1679501) (lf 130857723101360) (lf 139653278580836))) (node (node (lf 10134560903) (lf 1482805) (lf 136904298930391) (lf 3326247)) (node (lf 5704687637) (lf 139100905906333) (lf 794704) (lf 13087506460)) (node (lf 55528894275589) (lf 6912925767) (lf 1117020816129425576) (lf 14227767363)) (node (lf 3288703013) (lf 13893165199) (lf 137454121795762) (lf 3288703013))) (node (node (lf 139273) (lf 11946737814) (lf 15101288605) (lf 3227973)) (node (lf 188435) (lf 17114341567) (lf 486445941139456036) (lf 14227767331)) (node (lf 1026915284316102788) (lf 7047012361) (lf 15906676941) (lf 16913031292)) (node (lf 8707709976289488437388) (lf 123709085556881) (lf 17114816731) (lf 8707709976289488437388)))) (node (node (node (lf 1597575) (lf 26941055115281) (lf 46734747664404) (lf 140204511707358)) (node (lf 114909770817677) (lf 68723570860061) (lf 6510338139) (lf 3244399)) (node (lf 33537050976269) (lf 106115624206496) (lf 128108608413863) (lf 136350717116456)) (node (lf 26940786647049) (lf 1679437) (lf 140203773452463) (lf 125359358771296))) (node (node (lf 13221601413) (lf 11879653521) (lf 119311441748119) (lf 3178773)) (node (lf 12013723795) (lf 103916399665309) (lf 140202833862875) (lf 125353990062096)) (node (lf 123156108116112) (lf 6778560517) (lf 7047258153) (lf 12885450816)) (node (lf 483375) (lf 7449747535) (lf 1007699) (lf 138553901154406))) (node (node (lf 11208351879) (lf 29140413874196) (lf 136354476007638) (lf 3260715)) (node (lf 99516339626131) (lf 1564735) (lf 123710025113761) (lf 125354795368476)) (node (lf 99517413531813) (lf 56630687883271) (lf 876643) (lf 15033172035)) (node (lf 4094009381) (lf 8781650092566125265038) (lf 2040024) (lf 4094009381))) (node (node (lf 92918464454789) (lf 4228358203) (lf 15101239501) (lf 3162443)) (node (lf 5838659591) (lf 1144019871287689390) (lf 128108474179749) (lf 15435874339)) (node (lf 56628003282983) (lf 57179973926920) (lf 15906480301) (lf 123159530176596)) (node (lf 7449485359) (lf 1728595) (lf 2072701) (lf 7449485359)))) (node (node (node (lf 1409359877) (lf 106114751783081) (lf 119311307415701) (lf 1148555359906676926)) (node (lf 7674638256168252850316) (lf 35738221912093) (lf 69825498701903) (lf 3187075)) (node (lf 10537361549) (lf 581699) (lf 1044962122311188646) (lf 12080144436)) (node (lf 468400752277356552) (lf 7315496973) (lf 16040960233) (lf 136354475212896))) (node (node (lf 1105927) (lf 3557187603) (lf 122609976533143) (lf 3178789)) (node (lf 1946329107) (lf 106115557138589) (lf 140202699612375) (lf 136349106503696)) (node (lf 811043) (lf 125908377247941) (lf 128108608659625) (lf 123158187999296)) (node (lf 1433773) (lf 7449862223) (lf 679987) (lf 16912449643))) (node (node (lf 13356032135) (lf 103366241173652) (lf 6376087579) (lf 3211569)) (node (lf 117108525670533) (lf 69823350956079) (lf 1859683) (lf 136349911810076)) (node (lf 125906229469349) (lf 127008023044231) (lf 1925347) (lf 15435874371)) (node (lf 12685025453) (lf 5436448785) (lf 8523849851) (lf 12685025453))) (node (node (lf 86321394720901) (lf 16845873339) (lf 15101173917) (lf 3342667)) (node (lf 1543675913) (lf 4362584124) (lf 1044961022799544484) (lf 17046683683)) (node (lf 11745435815) (lf 647235) (lf 1957999) (lf 15772319828)) (node (lf 11879702695) (lf 6107619411) (lf 8389492796) (lf 11879702695))))) (node (node (node (node (lf 548871) (lf 16040452263) (lf 14295916691) (lf 69827176546398)) (node (lf 112711552966797) (lf 9224227824150620029082) (lf 16980222109) (lf 3318163)) (node (lf 180232) (lf 106115691421857) (lf 61029808136231) (lf 116559507521576)) (node (lf 11745419399) (lf 1925325) (lf 17114718439) (lf 125358687682646))) (node (node (lf 4630814725) (lf 106114751766697) (lf 52232641372183) (lf 3252619)) (node (lf 1812111379) (lf 68723570810909) (lf 8523604059) (lf 98965710602256)) (node (lf 51678791516174) (lf 1728707) (lf 7047274597) (lf 125356405981236)) (node (lf 1044931881915957412) (lf 15906480325) (lf 130857723298000) (lf 15772450916))) (node (node (lf 4764917767) (lf 1532083) (lf 999917328870719638) (lf 3211559)) (node (lf 5704491029) (lf 103915996946589) (lf 6510329936) (lf 98966515908636)) (node (lf 55528894308389) (lf 1630279) (lf 15638241449) (lf 136352327729216)) (node (lf 1925307) (lf 16040730831) (lf 1859795) (lf 139654620758136))) (node (node (lf 2751537157) (lf 12819161239) (lf 16846119067) (lf 3277117)) (node (lf 954862087519248530) (lf 12953575611) (lf 59930162520101) (lf 12885426211)) (node (lf 125906229436549) (lf 7047012421) (lf 13429720636300764741676) (lf 16643981379)) (node (lf 12684992653) (lf 123709085573265) (lf 17114833147) (lf 12684992653)))) (node (node (node (lf 1204357) (lf 35737416622121) (lf 1744981) (lf 140204578824415)) (node (lf 113261375774854) (lf 68723839311931) (lf 1826911) (lf 3309933)) (node (lf 119859250954395) (lf 106115624304816) (lf 468430992672604198) (lf 126455112319016)) (node (lf 1384489) (lf 1794243) (lf 17114718383) (lf 136353804124246))) (node (node (lf 11074084997) (lf 11879686289) (lf 51682885550102) (lf 3350935)) (node (lf 12013707411) (lf 106115557187765) (lf 8523604047) (lf 116557896908816)) (node (lf 123708011454621) (lf 6778626117) (lf 7047274537) (lf 136351522422836)) (node (lf 1044931881915941000) (lf 1695823) (lf 130857454665904) (lf 15435915366))) (node (node (lf 11208302727) (lf 33538661720085) (lf 136904298930389) (lf 3162411)) (node (lf 46732801187861) (lf 7084401006900703232156) (lf 15101321433) (lf 116558702215196)) (node (lf 88253503491431971867082756) (lf 5839052807) (lf 1925227) (lf 14228676692)) (node (lf 4094042157) (lf 16040845519) (lf 2039929) (lf 4094042157))) (node (node (lf 2751602697) (lf 12752044182) (lf 16980336853) (lf 3293509)) (node (lf 5838659603) (lf 140200686117039) (lf 468429893160960036) (lf 14362001443)) (node (lf 1026919682362613892) (lf 5436383241) (lf 15906676909) (lf 17046683715)) (node (lf 1433647) (lf 14027432081) (lf 17114816699) (lf 1433647)))) (node (node (node (lf 1597587) (lf 35737416572945) (lf 5704810516) (lf 140204511707326)) (node (lf 6493974569610265067656) (lf 35738221977645) (lf 53332690001999) (lf 3285391)) (node (lf 32987295203348) (lf 106115489988768) (lf 131407143297191) (lf 138549740404776)) (node (lf 468400752277372964) (lf 5436448837) (lf 131407143362735) (lf 126458870415456))) (node (node (lf 11074183301) (lf 12953460881) (lf 122610110881943) (lf 3227925)) (node (lf 14161207443) (lf 139100906021045) (lf 123710025162959) (lf 126453501706256)) (node (lf 303139) (lf 55531042086981) (lf 8121032745) (lf 13087801408)) (node (lf 876591) (lf 6375989319) (lf 1007667) (lf 139653412798566))) (node (node (lf 13355835527) (lf 32988905898004) (lf 136354476007636) (lf 3309867)) (node (lf 117108525670547) (lf 4362592315) (lf 15101272273) (lf 126454307012636)) (node (lf 95119098552453) (lf 98531217821735768159698950) (lf 1007723) (lf 15033983072)) (node (lf 7315234853) (lf 1712209) (lf 16712007896) (lf 7315234853))) (node (node (lf 92368171745412) (lf 4228341811) (lf 16980386005) (lf 3195211)) (node (lf 14429642899) (lf 1581121) (lf 130307497435301) (lf 1925155)) (node (lf 56627600613383) (lf 57179973910536) (lf 139104127590573) (lf 125358553464916)) (node (lf 4228243495) (lf 5839167571) (lf 8389607532) (lf 4228243495)))) (node (node (node (lf 2483101701) (lf 11879702697) (lf 14295802005) (lf 3162371)) (node (lf 7674638256168252850312) (lf 68723839311917) (lf 6510338127) (lf 3219847)) (node (lf 10805813397) (lf 680003) (lf 1071984270166769830) (lf 13087703092)) (node (lf 97318121824421) (lf 486432745389064204) (lf 16040960177) (lf 138553498501216))) (node (node (lf 1543577607) (lf 11289668610479358230546) (lf 999917878962176198) (lf 3195173)) (node (lf 3556941843) (lf 139101174472885) (lf 140202699579599) (lf 138548129792016)) (node (lf 1351717) (lf 125907840311429) (lf 16712016103) (lf 125357211287616)) (node (lf 1532077) (lf 7449731087) (lf 67076786634802) (lf 16913358972))) (node (node (lf 1122313) (lf 99517749035156) (lf 1827035) (lf 3244337)) (node (lf 117110136348821) (lf 8523358271) (lf 6913040483) (lf 138548935098396)) (node (lf 125905424130181) (lf 963883583311200390) (lf 2056427) (lf 15436636262)) (node (lf 15906250925) (lf 53331750395921) (lf 8389615707) (lf 15906250925))) (node (node (lf 95117487743109) (lf 12819325083) (lf 16980385949) (lf 3178833)) (node (lf 1476558856) (lf 35738289143856) (lf 1062975421309026468) (lf 98967321215016)) (node (lf 127005338443943) (lf 12175328519692063703106) (lf 69826438291535) (lf 136353669906516)) (node (lf 12819243183) (lf 5839151123) (lf 16980599021) (lf 12819243183))))) (node (node (node (node (lf 548883) (lf 16040583343) (lf 14698602707) (lf 69827176546366)) (node (lf 918828892453707908) (lf 1548349) (lf 1135030266031145164) (lf 3342687)) (node (lf 163848) (lf 106115691323553) (lf 495453140528414790) (lf 117659019165736)) (node (lf 15503581351) (lf 1695939) (lf 16040911055) (lf 126458199326806))) (node (node (lf 2508919334607006007301) (lf 11879686313) (lf 51682885648454) (lf 3260675)) (node (lf 3422724115) (lf 68723570745373) (lf 69825364418639) (lf 105562780467216)) (node (lf 51681207468054) (lf 1859779) (lf 57731273498665) (lf 126455917625396)) (node (lf 8560081976655523119240) (lf 13758931085) (lf 130857723297968) (lf 136354743648356))) (node (node (lf 4765048839) (lf 1466515) (lf 123709622509781) (lf 3227943)) (node (lf 3556941829) (lf 139100905971885) (lf 794718) (lf 105563585773596)) (node (lf 55528088969221) (lf 5839118407) (lf 136904835899561) (lf 138551351017536)) (node (lf 128655344124076) (lf 14966972615) (lf 1859763) (lf 139654889193596))) (node (node (lf 73733) (lf 12752142502) (lf 15101288661) (lf 3277119)) (node (lf 954862087519248516) (lf 140200686117051) (lf 59930162274341) (lf 548899)) (node (lf 810742502202318980) (lf 4765294601) (lf 13429788191944845393964) (lf 16644595832)) (node (lf 15906349229) (lf 14027448465) (lf 16980599003) (lf 15906349229)))) (node (node (node (lf 1597573) (lf 26941189333009) (lf 5704925252) (lf 140204578693311)) (node (lf 44533509398541) (lf 33539064504349) (lf 53332690034775) (lf 3342701)) (node (lf 119859250946194) (lf 106115624304800) (lf 495453140528185382) (lf 11275165736)) (node (lf 22542605918217) (lf 1925339) (lf 16040714415) (lf 138552827412566))) (node (node (lf 13221568645) (lf 106114751733905) (lf 122610110882003) (lf 3244301)) (node (lf 14161191059) (lf 106115557187741) (lf 105785658228184424664186958) (lf 117657408552976)) (node (lf 123708011454609) (lf 6778691653) (lf 8121032805) (lf 138550545711156)) (node (lf 368675) (lf 5436465223) (lf 129757943038128) (lf 15772467302))) (node (node (lf 13355786375) (lf 32988906012708) (lf 123159866687700) (lf 3195179)) (node (lf 46732801122309) (lf 9298023808194401632412) (lf 15101321377) (lf 117658213859356)) (node (lf 88255274378863047984037892) (lf 6912794631) (lf 893035) (lf 14362001475)) (node (lf 3288702989) (lf 14966972559) (lf 16712007896) (lf 3288702989))) (node (node (lf 335881) (lf 104465551376534) (lf 14698586269) (lf 3342661)) (node (lf 188423) (lf 17114325179) (lf 486445941139210276) (lf 15033172003)) (node (lf 1026919682631049348) (lf 57179973926980) (lf 16980484301) (lf 17047249022)) (node (lf 3288719399) (lf 15101206673) (lf 16846119099) (lf 3288719399)))) (node (node (node (lf 106662426886276) (lf 11215841098488869093392) (lf 119311307530389) (lf 140204511576254)) (node (lf 7674566190327676371080) (lf 35738221977629) (lf 69825498701911) (lf 3342703)) (node (lf 32987295203340) (lf 1597507) (lf 1071984270166999238) (lf 139649252048936)) (node (lf 468396903785332744) (lf 7315529805) (lf 140203773255855) (lf 15033262176))) (node (node (lf 13221666949) (lf 1466419) (lf 119311441649815) (lf 3277077)) (node (lf 7748434236364146507923) (lf 139100906021021) (lf 140202833862871) (lf 9664552976)) (node (lf 319523) (lf 55531042021381) (lf 15638257893) (lf 116561118134336)) (node (lf 876603) (lf 7449731143) (lf 811091) (lf 16643981419))) (node (node (lf 11208417415) (lf 99517816152213) (lf 1794139) (lf 3326251)) (node (lf 117110136283283) (lf 69823350956091) (lf 15101272225) (lf 10469859356)) (node (lf 125905692598437) (lf 127008023109831) (lf 1941739) (lf 15301640259)) (node (lf 7315365933) (lf 6510223439) (lf 16712007896) (lf 7315365933))) (node (node (lf 42333143965709) (lf 4228341787) (lf 15101239453) (lf 3244363)) (node (lf 14429642887) (lf 35738356260913) (lf 1062977070778040516) (lf 16643981347)) (node (lf 10846892702916925472774) (lf 647245) (lf 130307497500845) (lf 126458065109076)) (node (lf 7449468967) (lf 6107603027) (lf 68727664902204) (lf 7449468967)))) (node (node (node (lf 4630585349) (lf 106114751783057) (lf 972894631594852500) (lf 3187075)) (node (lf 7674638256168252833928) (lf 68723839311901) (lf 8523620447) (lf 85771570872336)) (node (lf 6936696433977169445004) (lf 811075) (lf 1071983720075411622) (lf 116560312827956)) (node (lf 128104447402149) (lf 1712333) (lf 16040927441) (lf 139653010145376))) (node (node (lf 2617319431) (lf 1482931) (lf 999917878962176150) (lf 3227941)) (node (lf 5704425491) (lf 106115557073053) (lf 1008928926708973774) (lf 139647641436176)) (node (lf 29140078370853) (lf 125908377182341) (lf 15638257833) (lf 126456722931776)) (node (lf 1925293) (lf 4058707078566841466894) (lf 2056419) (lf 17046683755))) (node (node (lf 1140924423) (lf 846776247694688404) (lf 2056411) (lf 3227955)) (node (lf 117110136283269) (lf 8523341883) (lf 15504023779) (lf 139648446742556)) (node (lf 99517413499013) (lf 1035941177349128326) (lf 1941613) (lf 876611)) (node (lf 12684992677) (lf 6510223377) (lf 8389615675) (lf 12684992677))) (node (node (lf 112709673787525) (lf 16845889723) (lf 16980287693) (lf 3244369)) (node (lf 1476558856) (lf 4362584112) (lf 1062977070777794724) (lf 105564391079976)) (node (lf 11342766215) (lf 1695949) (lf 69826438291503) (lf 138552693194836)) (node (lf 16040468655) (lf 102157552558725185994768402) (lf 16980484285) (lf 16040468655))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x4023e4c34b084d 0xb1413047cb8196 0x9a23e6c0d902be 0x176c30447cf847e) (w 0x1f4e1fa84288fa3 0x1f560ef81e1023d 0x1f5e2fa85b3081d 0xb9e17382ed038d)) (q (w 0x10b23ecc5b30c11 0x32c12847db8932 0x1f7e25e843c8fbb 0x184a3f0c5c70a31) (w 0xfd420847e38b82 0x1f9e2ed85f88fcb 0x1f6a3f4c0c304a1 0x15a439247db81e2))) (q (q (w 0x137428347eb8e5e 0x1fbe2db84ec8fdb 0x18123f8c56909ed 0x1fd621387f38b66) (w 0x1e4a3fbc5e50c01 0x54c0e347f98a46 0x89611281c68ff7 0x18023fec2310629)) (q (w 0x1a1433c47ff8b86 0x20060dc837d0caa 0x96a401c17f04d5 0x201e06b88058486) (w 0xee61dc83bd0fe9 0x195a1dec2310619 0x13b232bc1b90c5a 0x15c40e347f58b72)))) (q (q (q (w 0xbfa404c2ef05e2 0x8fc12d480b85a6 0x203e0ec81c6901b 0x14723b3c767002d) (w 0xb2412d48118302 0x20560bd826c9027 0x9aa40bc2ef038d 0x16ec20948198b92)) (q (w 0x195632a81b89037 0x10a240ec3c90b31 0x8fc409481f8fb2 0x208615285f89027) (w 0x172a411c55f0b51 0x16ec12848258bde 0x20a609e8194904f 0x184a415c2dd05fd))) (q (q (w 0x1a64311482d8bca 0x20c60048651105f 0xad615a82c7038d 0x19da419c2dd0fa1) (w 0x20be1be8009105e 0x13aa3fdc7fb04b9 0xa1c2fb48358b62 0x20e611f825c906f)) (q (w 0x109a289c5130ba1 0xcbc207483b892e 0xbf614382fc907b 0xade15b82cb038d) (w 0x132241fc14509d9 0x18b43154841893e 0x18b612180b68c57 0x210e20785b709d1))))) (q (q (q (q (w 0x17bc422c2450b95 0x13da424c407108f 0x2012425c40f0652 0x5140ca480581a6) (w 0x213e12281c6909b 0x1042428c0d91025 0xa642fc4853819a 0xc3a42bc5db10ab)) (q (w 0xf7c264485985ca 0x2176197873c90b7 0xe4242fc56b09ed 0x16b42d383c10ae6) (w 0x7742d248618646 0x11242e748638b5a 0x1694431857890cb 0x21a62f681c690cf))) (q (q (w 0x16b2435c2990601 0x3c4082486d8782 0x412438c06f10df 0x14cc0cb487381d2) (w 0x21de0a2806f10eb 0x132a43cc0c50d89 0x157c2fa487b87aa 0x1894311800890fb)) (q (w 0x18962dd84108c47 0x1cf443fc32f0829 0x8040fd830c9103 0x22161f885a49107) (w 0x41a312c62504a5 0xf542d2488780de 0x16b41d085789113 0x14cc1b8488b8b4e)))) (q (q (q (w 0x223e24f84c6911b 0x412448c32f06e1 0x101c412489380d2 0x2236037888c904b) (w 0x40244ac32f0e49 0xe642fa489781d2 0x226e1ea85a89133 0x22760c3884f04d1)) (q (w 0x96244fc0b90829 0x1bc0cc48a1847e 0x229613f85ca9147 0x61c0e3889d048a) (w 0x22a60be81c6914f 0x6e2455c2d30c0d 0x58445048319062 0x32c2da8250915b))) (q (q (w 0x1bf4457c8550532 0x19440dc48b18dfe 0x10442d985f48ca3 0x22d62d884e89167) (w 0xdf245bc06f06e1 0xab40e346778cee 0xb1415981c69173 0x22ee3a186c70567)) (q (w 0x15742e1827b0ff5 0x22f62d985f88ff7 0x17408348bf881e 0x230e2b484f89183) (w 0x94a462c39f0b49 0xd412d48c79036 0x1d601680749193 0x94a465c1df04b5)))))) (q (q (q (q (q (w 0x32c43c48cd8196 0x233e04081ea90f3 0x2346037806b0d45 0x1822469c3290825) (w 0x187400448d58b6a 0x32c083461d8c3e 0x235e05a85ca8c3f 0x1f6a46cc0f10201)) (q (w 0xbac30a48db868a 0x237e074842c91bb 0x2332434c55d10d1 0x131a466c1350272) (w 0x2e408048e1891a 0x1852472c0e911c7 0x19c08348e78bca 0x21d60a2887491d3))) (q (q (w 0x412475c33f09f5 0x125c26348ed80de 0x23c6063810691df 0x16c1aec32306b9) (w 0x23d62da85f891e7 0x2f408048f784a2 0x20862ed882091f3 0x172a47dc49f0fa1)) (q (w 0x1bfa47ec405048e 0x33412848ff8302 0x240e14c824e9203 0x172a482c401087d) (w 0x131a140c2830502 0xbbc30d42838932 0x3a421549078bda 0x242e10a83009213)))) (q (q (q (w 0x22e2486c2871019 0x77c16748b98572 0x2446200841e921f 0x1822489c29f0601) (w 0x245e255891585ba 0xe862d683a10b4d 0x10b2101c2030119 0x141a48cc34b0956)) (q (w 0x174248dc42b0b6e 0x112c2e9491d8a86 0x170c0ec8258923f 0xc4a490c1dd0c02) (w 0x11342e949238442 0x249e29e85d0924b 0x24a60dd81bd05e5 0x24ae006800b01f1))) (q (q (w 0x5b40b581df1019 0x12d421e492d9256 0xc4c09682d0925f 0x232646488a09263) (w 0x111c4884933847e 0x3d42048440926b 0xcbc3f78412926f 0x24ee07a87669273)) (q (w 0x185a49ec0e901fd 0x110249fc2eb096e 0x22e24a0c44509a2 0x71a4a1c2bd0f7a) (w 0x13f2157c2af057e 0x8ac0e349458652 0x25261158314928f 0x6f4120816b04b1))))) (q (q (q (q (w 0x16402d826a9297 0x2ac01a8766929b 0x253e11f825b1142 0x25462be857f1001) (w 0x175a4a9c5b70a19 0x137c28c49558a7a 0x25660b8850892af 0xc4c18a82e9055d)) (q (w 0x71c157885892b7 0x21664ad822b0442 0x25224aec2211171 0xf8c26c49498572) (w 0xf8c25a84d892bf 0x258e16987d092c3 0x25963c784ab0f8d 0x259e0b880e904d5))) (q (q (w 0x97412d8279121d 0xb941748946921f 0x10b24a3c30f062a 0xb940e349698696) (w 0x25b6175826692d7 0x24124b7c4d7087d 0x15ec28b4971888e 0x25d62b4860092e7)) (q (w 0x10aa4bbc4ab0fa1 0x7f440749798696 0x25ee027851a901f 0x96c1308241101d) (w 0x12ac3e9497d862a 0x2606173892292ff 0x184a4c1c5c704b1 0x171c12e49858b0a)))) (q (q (q (w 0x18ae3158008930f 0x146a4c4c4b70885 0x9aa4c5c4df0a6e 0xba445c498d8312) (w 0xbca4c7c3150626 0x16140c5499184f2 0x264e30a82670b1a 0x97240bc2f1102d)) (q (w 0x814133499582ca 0x17941788615040b 0x1f3c100826a932f 0x17a40e38999847e) (w 0x267626e85089337 0x26463e789991321 0x10fa465c8cb04b9 0xb4c136499f896e))) (q (q (w 0x268e13d85ca9343 0x1f3a4d2c2d304cd 0xfbc04f49a7902e 0x26ae26e850c9353) (w 0x176c48b49ad8696 0x8fc4c8825a935f 0x26ce17587ce9363 0x265e11f89970569)) (q (w 0x38a4dac8690c29 0x99a4dbc0110016 0xba449149b980ae 0x248e16082b1038e) (w 0x26ee16082b1038d 0xb424b9c34512e5 0x239a0e0c1bb0382 0x18520ffc9bb03fe))))))) (q (q (q (q (q (q (w 0x137c28b42d18b86 0x26fe2ed8606937b 0x186430b858d10d1 0x1ecc14f86d49383) (w 0x263c4ae89469387 0x263e2df84fc92bb 0x25f42e185570c01 0x25f615e830f04b6)) (q (w 0x5aa4e2c32f0f51 0x80a4e3c03103c2 0x15742f8405380a6 0x16662ac85988407) (w 0x13821afc32306bd 0xc9420544e1864e 0xd0619083408817 0xd821a1c3210685))) (q (q (w 0x155c2bc43618646 0x17c62ac881c8af3 0x15922b3c54f0acd 0x4dc0bb45658a9e) (w 0x5e609b817882ef 0xffa11ec1390479 0xc6419c43ff863a 0xd5618d83548673)) (q (w 0x160a0a6c1350299 0x15442c045838aa2 0x53e09a814e8b03 0x26b20a8c13502a1) (w 0x3c448c481d8a4a 0x248616389209233 0xee2430c1bf10c1 0x15444a843b9894e)))) (q (q (q (w 0x18a6314800892a3 0x22310c6210011 0x19340dc40098c4e 0x193632781b88c4f) (w 0x8f20dcc6530371 0x198411e464f8cbe 0x194e339837c847b 0xdf232fc67506f9)) (q (w 0x19ec1be46618cf2 0xffe34183fe86fb 0x194a313c69b0c4d 0x1a7431e46538d36) (w 0x188634e86208c7b 0x197a326c69d0c99 0x1a6431a465f8d3a 0x18fe34c863e8c6b))) (q (q (w 0x19aa323c6990c8d 0x1a64338466b8d32 0x193e34c864e8ce3 0x6e2004c6950011) (w 0x1a1431841b98d2a 0x18e634286388c63 0x1a02336c6850cd9 0x1a1431446738d0a)) (q (w 0x198634286608c53 0x192a321c6690c85 0xe1c00b464b8cd2 0xc961928016870f) (w 0x5a190c321002d 0x1d8c00b46698dd2 0xc5e18b80168ceb 0x5a191c323002d))))) (q (q (q (q (w 0xe0400b4327864e 0xe361c680168703 0x5a33cc703002d 0x1d3400b467b8eb2) (w 0x1a0e39a80168d03 0x5a342c76b002d 0x1d4400b46958ede 0x1a6e3ae80168d33)) (q (w 0x5a34ec755002d 0x1aac00b46e98e3a 0x5e36580168d57 0xe4200ac0150721) (w 0x4c1c8400f801e 0xe4644e826c8027 0x94a0ffc30303fd 0x1fd412746cb8b72))) (q (q (w 0x1b7238ec1450e07 0x20c239ac2970532 0x1d9a3a6c23b0472 0x1ee40078013002a) (w 0x1d560c0851a8ea3 0x17b446582cf04b5 0x205c13442cf8b86 0x1d7616e82fa8eb3)) (q (w 0xd2c3934763852e 0xff41a686228ed7 0xe723b7c429085a 0x1584196807707b6) (w 0xe7619787aa80ef 0x8fc1edc15904b9 0x26b629787aa913b 0x272614c829f0d89)))) (q (q (q (w 0x272e40c817f0649 0x1ea24e6c52f0e49 0xbbc40749cf8a5e 0x1f840d581a904ce) (w 0x27460c085850a7e 0x274e2c2853f0fc1 0x27562c281810a31 0xc4a4ebc54509be)) (q (w 0x7fe4dd81ff05da 0xc3c10f822912d5 0xba41894229862a 0x8a44dd821f12d7) (w 0x7fe0ff830e8453 0x9624ecc57b0c0d 0x71c4a58241006a 0xc54187892103fa))) (q (q (w 0xfdc417492192fa 0x31420a494b87f2 0x276e062810692fb 0x16dc130813d09d9) (w 0x277620a840f0172 0x9424efc0611295 0x11242e9481b9036 0x5cc0ba883093c3)) (q (w 0x278e2f286169063 0x1a02490c2bd1241 0x30408349e581a6 0x27a624984c693cf) (w 0x27ae09b81350329 0x41c208806513bd 0x124426349df818a 0x6544b3810093db)))))) (q (q (q (q (q (w 0x2fc075810093df 0x27ce25d875093e3 0x8fc05c813d04bd 0xaac0dc866493eb) (w 0x18de00486368557 0x96c09e80b913dd 0x18a2332c23f1142 0x5434149ef8176)) (q (w 0xdd24fbc00f0026 0x1a524fcc06f065e 0x27ee3e0800f0026 0x9a4fec2df0c11) (w 0x51c03280c9066e 0x27fe0778104804f 0x13ac3784a0180c2 0x1a52501c1350276))) (q (q (w 0x198c1544a0581ee 0x28262aa85f4940f 0xa4c505c5df0bf1 0x24ee07b893a941b) (w 0x283e0f881f30c0d 0x284618e8319081d 0x284e0f881f30c15 0x27a450ac0ef105d)) (q (w 0x286605c8106942f 0x65a50dc23f04bd 0x287603081050086 0x159a50fc9b30f8d) (w 0xe5c510c6530d12 0x20f2511c54f03a2 0x28445118a2587ee 0x288e26584c70762)))) (q (q (q (w 0x288c513c32f1085 0x28862a78a209447 0x864514c6270cb1 0x28b601184ee9457) (w 0x159a33ec6530cf9 0x2e4406456783a2 0x8c0834a2f820e 0x28ce05c88869463)) (q (w 0x28de15e8a35901a 0x28e618d83191119 0x138251dc55309d5 0x20b411f85cb0b0a) (w 0x288251ec4010bca 0x28fe51c81d10926 0x1cdc3a18a3d0e91 0x154c199882e947b))) (q (q (w 0x286c09e84eb09de 0x48407782fb050e 0x28fc5018a3d0926 0x41c08280b90146) (w 0x123403783d91472 0x288c51b849f0762 0x2702277c4cb098e 0x20be175830d0572)) (q (w 0x28de07b80f50d09 0x223419984931429 0x28c0748445068a 0x1bc1ec8107020a) (w 0x1da437c87bb0762 0x13bc3bf848d0802 0x13be51184cb098e 0x65a504c54f1411))))) (q (q (q (q (w 0x17ea50ac137026a 0x28f62b18a23839a 0x28fe2b083351085 0x6cc19782a9117d) (w 0x194c32c86630432 0x28f450489df13d2 0x28fc50884cb0762 0x198e0378a148553)) (q (w 0xa3450542a98552 0x28244f4880093bf 0x277c50884cb0762 0x28f4154820d0cc6) (w 0x2fc50b42a9947e 0x41c0828a15004e 0x28fc1548069011e 0x132c1d88a091422))) (q (q (w 0x28e4249865e804f 0x196c2ef85f50ac2 0x28f450482191456 0x188a047c4cb0762) (w 0x65c07580ef028e 0x86633b806f020a 0x1d6c2af85850b55 0xc7c3b6850b09d2)) (q (w 0x862154c31b0632 0xaa41d88a090926 0x17d210cc4cb07aa 0xaa62b08395116a) (w 0x23c0f981ef0431 0x198c26582a90416 0x28e42498800811f 0x132c15483b11412)))) (q (q (q (w 0x834331821993be 0x342047ca3d011e 0xf7c047450b8c6e 0x131c27784cb093e) (w 0x13be022850c811f 0x18de0f981ef1339 0x22d603280c9020d 0x141a50ac4dd09d5)) (q (w 0x28c250bc3b50776 0xaec36e4a3180ca 0xaf44064a3d857a 0x13be02184ee9483) (w 0x16b232ec6230cb9 0x13742744a438b0a 0x291e0378196948b 0x2282516c1471459))) (q (q (w 0x287e50f8a49857a 0xc32525c23f04d5 0x195c3474a4d85d6 0x18122b3c54f0ace) (w 0x1822527c5550aa2 0x1862528c2d70bc6 0x13742774a538b0a 0x295e037837294ab)) (q (w 0x126c26483b30c09 0x28ee2a78a3a94b3 0x296e2b181cd0bed 0xdca52ec2d705f5) (w 0x28c2854a5f87ae 0x298e01c832094c3 0x296a532c3df06e9 0xce241ac563106a)))))))) (q (q (q (q (q (q (q (w 0x1bc1ec83711462 0x1dd42008445068a 0x299e07488ec94b7 0x28c0a88a1d0c55) (w 0x190c08281071462 0xd14337806f06e2 0x92c533844514b6 0x1dd420087570de2)) (q (w 0x296e01081969463 0x1042518c2111461 0x2872534c0bf0152 0x1944314863f02a2) (w 0x20243004a1d8caa 0xbec2f2828713c6 0x1e9424f81210f56 0x28744ef87a9091a))) (q (q (w 0x1bc43d1824b14d2 0x83447688b50eae 0x132c2468a310422 0x127c3d54809898e) (w 0x54009867a943b 0x20bc50e4a31801e 0x17d250ec48d0e7a 0x7445114a698aca)) (q (w 0x82c50e84c69447 0x1322047c08f1012 0x161430d480987ae 0x51c032819a943b) (w 0x29b6037819a94d7 0x2982537c2d905fd 0x66408281070086 0x37c3424a7193d6)))) (q (q (q (w 0x29d624687d094e7 0x27d608389f50335 0x110a53bc1210201 0x4842634a79891a) (w 0x29ee03782ff020a 0x18bc22d8079022d 0xf7c311862b06fa 0x28c0a083d907ae)) (q (w 0x66426584c70086 0x4140838a6b0336 0x1d0c4fb407980de 0x116e2498676822f) (w 0x210a317c49f0f01 0x29e24fbc395072e 0x3a44d94a79868a 0x153c021894a94fb))) (q (q (w 0x4140cc8a11081e 0xdd44fb83d71086 0x66c09a81070192 0x160253fc06f065e) (w 0x1d0403c4a818d26 0x27d4538828714f6 0x27ac125806f1472 0x13a203cc08f14d6)) (q (w 0x181a538c54f0aa6 0x124c1be4a7b8bc6 0x287a542ca091507 0x4f43158a85093e) (w 0x66407480430146 0xf6408281070336 0xec403c806f1472 0x27ac53584cb098e))))) (q (q (q (q (w 0x162c4164079811e 0x287e2b887f693d7 0x23c53f4a39858e 0x15ec455407980f2) (w 0x3a40b8826e9157 0xc04143866494d7 0x23e03c873d011e 0x19961ca83970fad)) (q (w 0x159253eca7d11d9 0x1eaa542c6610d1a 0x160253eca7d111e 0x29f40474a878d2e) (w 0x994222407980f2 0x157c2d7408f8c36 0x1e629a807894fb 0x862544c5dd0bf1))) (q (q (w 0x14c4263820d0422 0x7d44148a1a9517 0xa74367821901ba 0xc0417f8913050e) (w 0xa3452e42199516 0x83410886549053 0x2a2e16d82fe94bb 0x2a362c481870a31)) (q (w 0x1ce426386ed0431 0x205c4f142198a62 0x2a3e3c78a390f16 0x1e14263848d0432) (w 0x9c547421980f2 0x92c10c877114fe 0x1e1429884c7091a 0x223c3c8402780f2)))) (q (q (q (w 0x9e03c80270433 0xaec53fc0dd1019 0x20bc11589c0951f 0x131c246882f85d6) (w 0x3c00986989523 0x862549c78b002a 0x9e03c80271522 0x200203cc2e90619)) (q (w 0x1bdc1ec849313be 0x84410687650f6e 0x86626583b1004e 0xa3414e8a6f1001) (w 0x1d943db86f70602 0xf6426583b10926 0x131c01382190996 0x186a10cc0270e8a))) (q (q (w 0x127c3e24a6f8b7e 0x28e440b8616952b 0x10042224a978bca 0x123454b8a949533) (w 0x9c10c87c30f72 0x2a5614582fa8433 0x103a54dc171032d 0x8642634a9d87ee)) (q (w 0x2a7e16e860a8433 0xc240c3854b0741 0x1d44306894f1172 0x3dc25d84bd1326) (w 0x26cc417895d12da 0x18363dc823f05d6 0x1832550c2e71381 0x8643e2878d031a)))))) (q (q (q (q (q (w 0xb9c4da4027804e 0xdc210cc22b0442 0x127c013460d8666 0x26d609e8a9a804f) (w 0x110a013c027098d 0xb4c1864a9b868a 0x2a9614382fa9547 0x2a9e20f83a30685)) (q (w 0x1802554c00d01ae 0xec42634aab8bd2 0x163407b818a955b 0x8fc30c87cf04ce) (w 0x2ac643987ce955f 0x41c05c8aa504b5 0x24cc0b54ab385a6 0x24a45528ab59142))) (q (q (w 0x8fc5598aae956f 0x2ace1698ab0955f 0x2abc5598ab71561 0x2abe0c685d10a7a) (w 0x28044f888b50c45 0x9c0378aae9403 0x205c4478748955f 0x1d0c08380b91196)) (q (w 0x1bc5578ab1047e 0x1f3c30785ca955f 0x14f4217843509c2 0x2ace11f85d10ba6) (w 0x24a64c889291569 0x172a4c8c8730f9e 0x174c2ae855b085e 0x24a2217c23f1566)))) (q (q (q (w 0x6342e98ab1086a 0x4c5314929885e 0xe8c00783429567 0x24a45574ab7883e) (w 0x1462494c06f004e 0x14f42c286130b7e 0x184c2df8516955f 0x14f455785850a26)) (q (w 0x2ae614f85f8955f 0x2aee24d84910cc1 0x2af624d84910ced 0x27ee3e0801513f5) (w 0x132a55fc1210209 0xc1451743dd87ba 0x27843bd895d1562 0x2b0e0378ab09583))) (q (q (w 0xaec15c86d9038d 0x2b0c17482e5145e 0x71a36cc06f13b6 0x2b02517c22b0442) (w 0x9c494806f0db2 0x24a651c82e68db3 0x38a560c5c304b9 0xd14222411d823a)) (q (w 0x22fa562c0e91587 0x2b264ee8ac7850e 0x2b2e06e80df002d 0x1ae2566c2350629) (w 0x35c1914acf846a 0x2b4e2ee85f495a3 0x1382565c0d71595 0x117c10144e18ab6))))) (q (q (q (q (w 0x2b5e07b844295ab 0x181256cc4090649 0x162c4334adb8bb6 0x2b762c6861490cf) (w 0x17e256fc5d1004d 0x2b8e14f8ae18bb2 0x20e4465892d0eb1 0x2b8c2e5492d847e)) (q (w 0x24b406e84170d9e 0x8fc3c787390f16 0x63426185d3089e 0x14f427080270db2) (w 0x2ad220bcadf004e 0x105c496ca39132e 0x105e36c878b031a 0x2b7e06e82b304b5))) (q (q (w 0x105c037818d1321 0x264620e825e882f 0x1e4455882d311f5 0x1b6420b806f1522) (w 0x174c20c844e9563 0x130c558878f1482 0x9e01384170db2 0x53220bc06b14c9)) (q (w 0x18c08244198c86 0x299614e83008db3 0xbfa558c0c50821 0x15842744ae38c6e) (w 0x28443a54ae5865a 0x2ba609e81a695cf 0x2bae1eb849d0991 0x1a32576ca170991)))) (q (q (q (w 0xcd43eb4aef8cda 0x28a410b4af18ac2 0xecc1d785069453 0x160a576caed15e7) (w 0xbc41334af58d22 0xb645714af782f6 0xc6c18c836e95c7 0x2bee1978ac895f3)) (q (w 0x2bea57ec17b04cd 0x12ec21e4aff8a5e 0x2c0e0ea814c9603 0x10524eac53f13a9) (w 0x1462582c3370192 0x17da289c5170a26 0xf241af4b078532 0xf1c21d835c9613))) (q (q (w 0x3a41364b0b80b2 0xf3c028808c961b 0x7fe17581fe879f 0x862491c923128d) (w 0x1344bd49478b0a 0xc342ce87f692f7 0x1676473858d1376 0xc3a587c8190881)) (q (w 0x1c32187c94905ce 0x232c0b54b118a52 0x254c3e44b1384ba 0x3a4136817112a7) (w 0x14a43e8896905a6 0x58427c4b158696 0x12642644b178ada 0x2c6e26f84f89633))))))) (q (q (q (q (q (q (w 0x1102102c2070409 0x34c33c4b1d8802 0x99c0b8881c963f 0x8fc4dc87ce9643) (w 0x3e402580989373 0x2c8e21a8133079e 0x25f2592c3d50b55 0xb444b64b27865e)) (q (w 0x2cae02b818a9653 0x144a596c17104d9 0x1742597c53909be 0x7545104b318a72) (w 0x3b4079862a9667 0x2cd633b837d0ede 0x19da1dcc3b9077d 0x81443443bf8c7e))) (q (q (w 0x81640b86190c2e 0xc3259bc32f09d9 0xb944074b398442 0x2cee0fd818a901f) (w 0x8a2407c80f1141 0xb144564229825e 0x2cfe06c8994967b 0x2c7a58ec0f71639)) (q (w 0x123c2634b1f81b2 0xa7451183009683 0xc7406584129447 0x176c2de4b438632) (w 0x2d1e0618100968b 0x13b25a4c58d0c31 0x56c1304b4b8a62 0xc7418d842a969b)))) (q (q (q (w 0x162c25c8618969f 0x54007831696a3 0x2d5629a837096a7 0x2d2a5abc3190636) (w 0x2d2e18f8319028a 0x18025abc06f16ad 0x15d42f282c18582 0x2d6e1f284d896b3)) (q (w 0x2d7621f83c70881 0x107a5afc449087d 0x12f45af4b618746 0x2d9611383a096c7) (w 0x141a5b3c21505fd 0x16421f4b698af6 0xd642214b6b887a 0x10042248b6a96db))) (q (q (w 0x2dc6242834096df 0x11025b9c44b0b9d 0x1ac0824b7580ae 0x1aa411985ac96ef) (w 0x141c1ea83df0af6 0xc7c18c831b06de 0x2dee2e08b6a96f3 0x2df61ad81831315)) (q (w 0x2d4a5bfc2310b5d 0x15a45554b538026 0x2d4e3b08b529557 0xdc25c0c1fd0b55) (w 0x2d125c1c3190636 0x175a5a2c31f063a 0x101c5b54b858a92 0xfb4041809e970f))))) (q (q (q (q (w 0x15145ab87008107 0x2e2e1e285a69713 0x28a63af86e71451 0x13fa5c6c48d0991) (w 0x163c2d34b8f827a 0x2e4e0c6854a9723 0x13a25cac35f0879 0x2e5e18f83190a46)) (q (w 0x10fa5ccc2d304dd 0x179449f4b9b880e 0x2e7e2b684fe973b 0x14325d0c1f70b05) (w 0xbac1364ba382e2 0x2e9e0c0826a974b 0x2ea6134823704a1 0x184a5d5c5430ba9))) (q (q (w 0x12e44f54bad896e 0x2ec62948506975f 0x10aa5d9c56d09f1 0xc7418d874f01e2) (w 0x2d4c2f788fc976b 0x55c19d8a63038e 0x17be3b084f909ee 0x15ac0e3884716a5)) (q (w 0xd6c2c485ef0ada 0x137c4c5851906ae 0x60429f84010ec2 0x13b41198ae88bdf) (w 0x2e0c02e806b0d52 0x6042f787570a5e 0x1c0418f83190a7e 0x157c2d545ef96ae)))) (q (q (q (w 0x2e245bc4847972e 0x15ec1ea88470eae 0x1aa42838af90466 0x1d6c2948b8300d6) (w 0x1d4c5ab87010bde 0x2ed418f831b088e 0x1aa60ad88388bdf 0xbea2f7c5ef15cd)) (q (w 0xf8c43348478532 0x54340486786fe 0x298e3bd8013001e 0x110c21f835b15b1) (w 0x89610d822495b3 0x1472574c3f50855 0x11342e74b538b0a 0x2e2601c816696f3))) (q (q (w 0x141c28681f702ed 0x2ed626f8754972f 0x68a5dbc81711cd 0x942014c0310052) (w 0x101c58040318e9a 0x1d3615185f8880f 0xfd4580c0f10851 0x2ed629d8bb49773)) (q (w 0x2eee09a81391205 0x1b8a5dec4970fa5 0xb7440f4bbb9776 0xfd44bc481f8956) (w 0x2ef60788bbc977f 0x19a25e0c18104cd 0x1bca5e1c25b0156 0x151c2a086f1103a)))))) (q (q (q (q (q (w 0x12c07b81ab0dda 0x198c3704541826e 0x15c0d08540978b 0x15061a5850c8343) (w 0x99c5e3c2d305f5 0x235a5e4c287047e 0x19a43fd88d789c2 0x2f2402b817b0302)) (q (w 0x299c37086a902b2 0x8fc472883904b6 0x2f2e29086629793 0x203c0d54bcd8ba2) (w 0x26e402580570342 0x96c12c80ab0cd2 0x68611f86f51266 0x22e4407c2e915f9))) (q (q (w 0x1b945e686e10342 0x68611f86f51792 0x1b92499c0f101fd 0x1bd414388b905f6) (w 0x6843e782d31332 0x67c51986e09793 0x2f3e14f82fa979b 0x9641358bcd0ba1)) (q (w 0x68411f8bc904b6 0x4ec09b85408343 0x198c2a286e08a83 0x2cdc3784bc98a42) (w 0x148409d81351792 0x2c7406f8668979b 0xf6a5e8caa9083e 0x1fec12d43db81be)))) (q (q (q (w 0x8fc07a80d71332 0x200e07b880297a7 0x172c1ed8bd30cd2 0x1bcc27085410dda) (w 0x198c1f986e10a7e 0x2f343758bc90b7a 0x8fc09d81390bb6 0x232c4d34bc98a42)) (q (w 0x200c33480f501ae 0x99a5e6c23f0dea 0x974465819f102e 0x9aa5e9c23f0dea) (w 0x35c334817f112e 0x1bec11f8bd30172 0x2f2c3704bd59792 0x2f563758bd517af))) (q (q (w 0x99c0c388691325 0x232c4ca88170a96 0x2c0d0823f0dea 0x1bac5ea80df17a6) (w 0x2cda4c9cbc90df6 0x9a25e9c13b026a 0x40417d80e905a6 0x1aa412c80b9050e)) (q (w 0x8fc5e986f102b6 0x14845e289930a42 0x2f0e4648bc297ab 0x1b045ecc0c50201) (w 0x3a44c982bb17b7 0x1bec5ea86e51366 0x25b402b8bc31792 0x2f5437289b3047e))))) (q (q (q (q (w 0x1bea4c9cbc90df6 0xf6c5e68a2113da 0x1bac1cc86ed0692 0x280c27685410a1a) (w 0x14fc37886f317a6 0x4ec09a81370a8a 0x148411f86e7035e 0xa1c3ae41af9326)) (q (w 0x6be0d78bd68dcf 0xd14200844717a1 0x143419486eb0dda 0x1bcc2768bd3103a) (w 0x4dc2a2853f0de2 0x1bbc290813b026a 0x6be5e586e1035e 0x56c0e384e11149))) (q (q (w 0x9624c9c6f502a6 0x6b2501c23f04f2 0x71c12c81db1182 0x1bd405789931406) (w 0x1f3c4cc80b9035e 0x230611f826b0302 0x280c0e381db1191 0x19a40ac802b035a)) (q (w 0x26643e7817f1182 0x6bc11f86f504d6 0x207a460c0b9112e 0x235c07c481f81e2) (w 0x9a413380570302 0xa1c3fd82fb05a6 0x108446086a9047e 0x2bdc460823f04b6)))) (q (q (q (w 0x1fee11f881f0df6 0x7f433481590349 0x5ec4cc826701ea 0x6be11f8803035e) (w 0x1bac13082b317b5 0x3d433483db02b2 0x8fc40186f501d2 0x23043fd86ed035e)) (q (w 0x235e460889c87b7 0x2dc13e88cb038d 0x1f3c46b86690812 0x1bb440181af07b6) (w 0x230411f86f50ff6 0x1bd445c825a835f 0x6bc37288c1047e 0x8fc0d786e5101e))) (q (q (w 0x9f62468428835f 0x1b821edc18712ad 0x68437b81af0a6a 0x1fce3f984288343) (w 0x6860d081af1789 0x1fda0d7c069020d 0x5433447fb8ade 0x1742334c00f0026)) (q (w 0x161447348c18a92 0x255e1cc836e91af 0x132a1d2c3a50681 0x260445c499387be) (w 0x65a187c30f1292 0x126442d49498a6a 0x1bd442c81290d42 0x1b042e9844d0dde))))))))) (q (q (q (q (q (q (q (q (w 0x1b8c09a82530186 0x2eea350c1390342 0x1a8437249818342 0x11bc33446a19302) (w 0xd72334c6f50902 0x14640d5858712f6 0x137c0c08bb50462 0x14d437986f10dc2)) (q (w 0x25ee29085290a5e 0x1bc42768329083d 0x1462501c13b026a 0x280c26f8bb50792) (w 0x14fc23b866908a6 0x150437086f30302 0xfcc210897b0cc6 0x2604372813b0b7a))) (q (q (w 0x94c06186c10172 0x4e437586a10dee 0x15060d086e3026a 0x185a334c1290621) (w 0x3c41758429091a 0x176c37d85b30bb2 0x15062a089810dca 0xc2a350c3451211)) (q (w 0x2334371430b8462 0x15062a089098342 0x1b024bdc2870619 0x16344dd4a038906) (w 0x94c0618a0295ef 0x242437581350272 0x1b8c2a086f91213 0x14cc5e945418342)))) (q (q (q (w 0x1b842e885430de2 0x2f2c43246f19182 0x230437086f10dd6 0x16622a0c5410dda) (w 0xf162d385af078a 0x1b8a376c0390681 0x1bc637c81a11212 0x11dc37546f99302)) (q (w 0x93c15286c1119a 0x1b8c3788139026a 0x14d433146c18342 0x1f42331c5410dee) (w 0x1b84118849f1546 0xa1c37c86e50cc6 0x1b043778135049e 0x4e437881a10dc6))) (q (q (w 0x1bcc29485088cc7 0x4dc30a857b0b0a 0x1bdc33186fb0276 0x25ec12741378a82) (w 0x68437181350272 0xbac09b85ed145e 0x1b9437a86630df6 0x15ec44d41358df2)) (q (w 0x4e62008b5e826f 0x267209dc5231355 0x148c52a41a18a46 0x198e2008b628a83) (w 0x2852167c5e5059d 0xe2c43346c18a46 0x1b8e29989f88dc3 0x2c8a372c1cb1069))))) (q (q (q (q (w 0x3407346eb89a2 0x101455440e581ca 0x1bbe0a98a4881cf 0x27ba378c4dd107d) (w 0x2aca379c1350182 0x14d458846f5802a 0x1be629186f08def 0x94a37dc6930b05)) (q (w 0xfd441e48358296 0x5d40308196907f 0x15c411685ae90cf 0x233623e86c69137) (w 0x150c42e889f1025 0x13842e5489f8ba2 0x120c44f87369213 0x227c59386c6913f))) (q (q (w 0x227e2a1873d0e6e 0x227c43789e10e71 0x17442a486ff00de 0x26061d186ec913f) (w 0x26ae1fe80ed0855 0x28a432e49ef8696 0xd0a32ec135042e 0x13ce5b0803909e6)) (q (w 0x13744fcc34b0a0d 0x28a63d28a309407 0x5da518c5e50b95 0x3b42144a55807e) (w 0x2aa629887169547 0x103a559c0df15a1 0x72c0a84ad19132 0x127c24c87909623)))) (q (q (q (w 0x3c00a86aa9647 0x11125afc6b90026 0x11641ff4b63896e 0x116614e85f887ff) (w 0x2eee025804f0885 0x2f0e07884ab0fe5 0x2f1607884a30851 0x4d425084a71001)) (q (w 0x2f2e297836e9793 0x25423eec2390fb9 0x4d44184951826a 0x187609a861c9063) (w 0x1882004c1350011 0x4d44a54621826a 0x18ae09a862a9297 0x18a2311c1350c45))) (q (q (w 0x4d432a4629826a 0x195e09a86568cab 0x189a328c1350ca1 0x4d43264627826a) (w 0x6e609a81b88c9b 0x20023b7c1350edd 0x4d452e4801826a 0x28ae09a8a2a94bb)) (q (w 0x2802155c1350555 0x4d42854a01826a 0x298609a8a608a17 0x2cd22b3c1350acd) (w 0x4d40184b35826a 0x4d631486548063 0x13bc314864902ed 0x2940934bcd8146)))))) (q (q (q (q (q (w 0x1f8413541278146 0x60429d851897a3 0x7642d44bd389be 0x191c0bb4bd583c6) (w 0x4c34e4bd78ca2 0x2f6e3cc8015001e 0x10fa5eec62b06f9 0x12225efc40901ea)) (q (w 0x239a5f0c6010bce 0xb40d24af795ee 0x30c3664be38356 0x110a5f3c0cb17cb) (w 0xc425f4cad906be 0x188a0eec1e703ba 0xd6c28d4beb81de 0x123c33b41838306))) (q (q (w 0x5ec4274bed892a 0x23da427c26d0eb2 0x205c30d4bef819a 0x240614b890097e3) (w 0x2c025f9c32b17b9 0x8c43884bf58956 0x2fe60a2862497ef 0x2fee2ab855d0c01)) (q (w 0xe1427b86ed09f1 0x147a376c55b0aae 0x14d45fb4bfd82e2 0x3006027835c97ff) (w 0x1e94601c5370a31 0x66c0cc814502e2 0x66a602c55b0ab2 0x1b46024c07828a)))) (q (q (q (w 0x8c4388823516be 0xe2c1c2820b17fe 0x301649387b9071e 0x2d7c388806d13e9) (w 0xe1410582350462 0x3014395838f0716 0x249c3dc8bff0606 0x156411a888493eb)) (q (w 0x22162ab838b070a 0x1e62602c52b17ed 0x25dc24f8a93088e 0xe145fd87bd0fa2) (w 0x221a604c38f0716 0x30243bd8c0b8196 0x8c438882eb0f82 0x2b3a604c30305a6))) (q (q (w 0x28d43884acf80d2 0x8c41818c090e56 0x136424f8bda946b 0xb4c3e8848d0b46) (w 0xe141c5838f060e 0x168e17587c1146a 0x15742d186010f79 0x2fea2d1c3030aae)) (q (w 0x14141b94a358606 0x1c441ea80690332 0x8d411885a516be 0xbac3e085db0c0e) (w 0xb4c2ab85590416 0x1ebc1c2838b071e 0x28d43de85a313ea 0x168e4fa87af180a))))) (q (q (q (q (w 0x6fc55a8c070e55 0x2d7c388806909c6 0xe3c10582350462 0x1a618183850716) (w 0x1ebc034852717ed 0x1134376406993ea 0x16942eb83f10607 0x1a43d282350a86)) (q (w 0xe142ac85a30f72 0x2212034c5570716 0xc0e2a185d70606 0x66c1ba813d1289) (w 0x9b22d1c55b0aae 0x1b40cc817110e6 0x2d7c38880690416 0xe141c7838b046a))) (q (q (w 0x1b618187b9180a 0x99a181c0cb0205 0x1b43d245d782e2 0x15642ae861480db) (w 0x1cac11f85d68ddb 0x175e0cd8199028a 0x2b3c38848858a4e 0x1c44034820b110a)) (q (w 0x2cac134406d80da 0x2cac133488584ce 0x172a4a2c23f0f9e 0x8fc2ad855d0802) (w 0x1b6118806c93eb 0x144c036853d0f5d 0x1b43d7855b0ab2 0x1ac11786b8946b)))) (q (q (q (w 0x2ffc52b83730e22 0x145a117ca350f72 0x156403687af0ab6 0x155c444822e946b) (w 0x8be51a83450ab2 0x2a1a444c5db0be9 0xd1446f4a358cae 0x2a1e28f88df84de)) (q (w 0x14dc514806f0bad 0x1ebc034820b0e22 0xe141c5838f00da 0x1a6118822f0a42) (w 0x1ef40e1894317f5 0x13e45c484f680db 0x8be40c843e8387 0x1a43a1820b05fd))) (q (q (w 0xe3e034874305ba 0x2e622ebc24d0829 0x8fc133494381d2 0x74c0eb84ea956b) (w 0x15642ae8bac959f 0x2d7e06588d89657 0x20c25c4c20b1055 0x26fa5ccc2390476)) (q (w 0x123448a4bad85ba 0x2fde14e8800922b 0x202a378c32f0de1 0x1a43a1880b8416) (w 0x254e1a5895280d3 0x1852034c0690dd9 0x1bb62ac855d05a6 0x1f625ffc48d1771))))))) (q (q (q (q (q (q (w 0x1f024d0c0e91342 0x2c32034c069071e 0x16c5ba438f85a6 0x2dd602d835e961b) (w 0xc02602c34b0f15 0x176c2fb4c09849a 0x155c2ac85a6981b 0x18a43244c0f80d2)) (q (w 0x295a609cb971823 0x16ac1a5871107aa 0x1a42ab85590a92 0x1b8a60acc0f0a42) (w 0x15242d5871107aa 0x30543c584490ef6 0x1a42ab85590ba6 0x305649387af181e))) (q (q (w 0x7140df89310619 0x150c3d241c580d2 0x13b2498cc0f182a 0x93a607c1470666) (w 0x1541af4c15828a 0x305e197841280ab 0x15762ac855d11b9 0x1ac5958c0506e5)) (q (w 0xe2c1c286b907e2 0x20dc450438587aa 0x139c395806d0bb6 0x5c40cb8875027a) (w 0x295c1ba83450a3e 0x14fc3d2871100de 0x15743e0855b0a6e 0xf542d385210e86)))) (q (q (q (w 0x1a42ab85590b56 0xf5442087988717 0x15642d5855d0f82 0x20de3a180690aae) (w 0x2804109868b14d1 0x1e942a287110b46 0x27d43bd832f0656 0xdcc1ba834b0f16)) (q (w 0x1f043b0806d0bb6 0xf542d385210aba 0x16ac1f786b900d6 0x1b603485570ab2) (w 0x71421e82d314e9 0x11d422384010f7a 0x15143d2832f0ef6 0x1a42ab85590b4e))) (q (q (w 0x107c01a8166838b 0x6fc223840109fa 0x1dea0dfc55b0aae 0x7142a581bf0c3e) (w 0xd141a583290f16 0x1b4395837306ea 0x20dc1f786b900d6 0x14841ea838b0f5e)) (q (w 0x155c2ac85a70b56 0x1d0c2ae87c100d2 0x125c58a406d9262 0x7160b881a0837f) (w 0x8ec08180a90b79 0xdd41998623017a 0x13b458184e88153 0x156e11c824e8717))))) (q (q (q (q (w 0x157624d857d0c09 0x168e315866f0671 0x1ac08285410151 0x1944326865b042e) (w 0x15344148301141e 0x17dc2b184dd0ec2 0x176c49887b90532 0x32c197881a8153)) (q (w 0x27d457d877a8e87 0x18c609472b8e56 0xd2c4f7837300ce 0x6343b0872b0f16) (w 0x1284213472b89ba 0x4d23c5c34b07f6 0x11c16d80210146 0x20a40828107053a))) (q (q (w 0xc0445182ff0336 0xfbc52b86b9042a 0x14d43b0854d07aa 0x1d8603789310f72) (w 0x29723dcc6270d11 0x8440cd48378c52 0x19f41f041418282 0x5d41a9813a8cfb)) (q (w 0x85437682fe91bb 0xfbc3b086b90f82 0x1a42ab85590b56 0x1e6626587988ec3) (w 0x15642d583d50ec2 0x1caa3b0c0690aae 0xfbc1c287c10152 0x14fc3d7852107aa)))) (q (q (q (w 0x1d8438885450f4a 0x156403485a70b56 0x16ac1ea87990aae 0x1b403485570ab2) (w 0xe161ec84ca8153 0xb6c12681130555 0x66c048827303a6 0x153418082ff020e)) (q (w 0xbf45fd4091842a 0x85404887c10dda 0x1ef41f786b900de 0x169c29087110152) (w 0x15642d5806d07aa 0xf543cc80690aae 0x1a42ab85590b56 0x18c310865a80db))) (q (q (w 0x1dea048c21700ce 0x1ac1ba832f08ea 0x1e641ea83ef0d72 0x14842a283d50f4a) (w 0x1ef403685a70b56 0x1a42ab85590152 0x1b616b8a7a80d3 0x18aa054c06f06e9)) (q (w 0x17da089c0ed01e6 0xd7217ec5df0522 0x2e9c1af454d80b2 0xb6c16b86548aaf) (w 0x1ae61fa8ad08ab3 0x2002376c2d312ed 0xfbc2d547118ac6 0x1d862d885088e57)))))) (q (q (q (q (q (w 0x1dee0fa81f90a11 0x10523ccc43b0a3d 0xcbc3f747a58662 0x24042dd88528f5f) (w 0x18ac1a9842a8f7b 0xcd420747c18226 0x24c613a82fa8fdf 0x109c4fac3b715b5)) (q (w 0x1844374a69894e 0x2b462b185f694eb 0x65c0cd81ef02f1 0x11ac23d811682f3) (w 0x292401a80e295f7 0xfd460b4b039482 0x10ac0238196962b 0x10aa595c0f300c2))) (q (q (w 0x2fee089862b069a 0x40a602c5df0bed 0xe542654c1980de 0x2c440cc4c1b881e) (w 0xd9c4374b11832e 0x306c1be4c1d8856 0x155458387409837 0xa5c12a4c1f8a9e)) (q (w 0x8f2611c1451843 0x11642b2423d8c52 0x309e24c8bb8984b 0x30a614a814904a9) (w 0x16f2568c29d15a1 0xa3460245038a06 0x266e034899a980b 0x71a615c1890a35)))) (q (q (q (w 0x1a413482e505d2 0x296e00d8a5a985b 0x30be00d80210335 0x30c62aa85530b79) (w 0x1942619c64502f1 0x178c4fe420f841e 0x30d60e8819a93fb 0x30de2f182730c11)) (q (w 0x30e629b85851379 0x205a5dbc069176d 0x84c107481780d2 0x1e4c23e86d2841f) (w 0x30f6466873a9877 0x19422adc2910ab5 0xc0261fc2d505b2 0x13f2620c2110536))) (q (q (w 0x16d42fa4c438bfe 0x311e17589e2988b 0x952624c8310a11 0xdca625c13f0542) (w 0xe642b24c4d807a 0x137c2c28c02989f 0x314617586169807 0x13da629c1d50335)) (q (w 0x15d40b34c558a6e 0x315626f8c5498af 0x71a173c06905cd 0x1a41c841c780d2) (w 0x229e03488a68723 0xada445c0691115 0x1a415942b780d2 0x22e603488b88567))))) (q (q (q (q (w 0x256a157c069055d 0x1a44ae495b80d2 0x26ee03489ba92bb 0x265a15ac0690569) (w 0x1a44d3499780d2 0x1d660348758934f 0x3a4e8c06913a1 0x1a4490400f80d2)) (q (w 0x4e03480129243 0x2a5a00ac0690029 0x1a410c4a9780d2 0x2ade0348ab68433) (w 0x2b7a550c0691541 0x1a42ce4adf80d2 0x28be0348a2e8b3b 0xc3a496c0691259))) (q (q (w 0x1a4494430f80d2 0x251e03489469253 0x7fa491c0691245 0x1a442c41ff80d2) (w 0x816034820490b3 0x892114c0690451 0x1a437a422580d2 0x2fc60348bf08deb)) (q (w 0x2bda454c0691151 0x1a44274af780d2 0x213e50487ba80d3 0x65a62cc1d70ac9) (w 0x3c3744b2d965a 0x7dc0fa89be98b7 0x281e3138a0698bb 0x104a62fc5b50bed)))) (q (q (q (w 0x4c34d4c61938a 0xaba631c00f002a 0xec41b74c658436 0xbac1894c67876a) (w 0x31ae02e80fe98d3 0x316e00a801318b5 0x2ece2a281571765 0x31b62a28157173d)) (q (w 0xef2637c8171381 0x19e2494c2bd1252 0x25aa638c00f002a 0x1ff415889bb044a) (w 0x31ce2778b9692d7 0x2fea63ac2990bf5 0x93a5fdc3f5017e 0xa5432a4c778b6a))) (q (q (w 0x2fec1be4c798512 0x31ee14f86c297f7 0xec421580fb06e5 0x8c5088bfb076a) (w 0xcac3f283f5081e 0x10ae25183f5081e 0x139c251cc770bf1 0x31f62c682b497f7)) (q (w 0x2e863f68ba10275 0x151463fc56909fd 0x320e26e84ec9903 0x21e2642c0cb0e49) (w 0x1c8c078810108fa 0xfd444a840e990f 0x12142388bda9913 0xbea645c6d10b16)))))))) (q (q (q (q (q (q (q (w 0x2e446c4c8d851a 0x2bf640b8afc991f 0x1c8a648c0c511b1 0x17c0824c938932) (w 0x87411381c6992b 0x32660788b46992f 0x228264dc2d91001 0x13745cb4c9d82b6)) (q (w 0x1f4e07487d2993f 0x12fa64fc645193d 0x32864f188e7079a 0x45a034c81700d1) (w 0x4c00b4ca388e2 0xdd2652c00f002a 0x91c3744ca787aa 0x82c0d14ca9974e))) (q (q (w 0x10ae2158bb89957 0x169a656c247174d 0x32be29f8585044e 0x71a638c01318e1) (w 0x14fc3aa4cb185ca 0x2e9a3aacba70b8e 0x32b434a4cb3847e 0x32d6520879c995b)) (q (w 0x169a658c2e91961 0xcc45f94cb78a8a 0x2fc064862a97e7 0x16060fc85809973) (w 0x19da65dc1d5049d 0x12ac3024cbd8c8e 0x60428487ac997f 0x33062a9855102e2)))) (q (q (q (w 0x2ed43d1832f09d1 0x15442a789f90f5a 0x21c4215870f0aa6 0x331609688589987) (w 0x8dc66186a104d5 0xfd42aa85bd1982 0x10ac438870f0aa6 0x1ff4632895a8857)) (q (w 0x319606286da8d43 0x1cb2661c94d0a35 0x76c40b4cc79182 0x1b7a664c2670346) (w 0x3143684ccb818a 0x1f4e3e989b0999b 0x26c2608cc1114a9 0x333e11f88cb185a))) (q (q (w 0x281a350c12d0d41 0x334e0fc8cd183ae 0x2ee266ac80f1171 0x176448b4bb98956) (w 0x335e0788978922f 0x1bb41334cd98f66 0x335611f8cd48ddb 0x1f22600cc010355)) (q (w 0xa0c3914cdb8932 0x337e2a385d099bb 0x22ae18688ab0b4d 0x16aa2c4c5890a31) (w 0x17fc10e858f8b1e 0x151427c4ce1856a 0xe8c1a04ce38ad2 0x13e401b83a499cb))))) (q (q (q (q (w 0x54c0e343a589f6 0x339e12d82610482 0x1d42674c3e319c1 0xe92675c4b30972) (w 0x174a4c1cb4d1306 0x1634445444f889e 0x316a445c2af057e 0x30025a6c46908f2)) (q (w 0x9143f083c9192e 0x30060c08ba70eaa 0x33b607980630205 0x1472677c345084d) (w 0x16441ae4cf18af6 0x33d6012881a99e7 0x175267bc94d0645 0x1ee42b245478a8e))) (q (q (w 0x1ee63118c3e8bab 0x2f7267cc0cb1629 0x33c267dc35306a2 0xa540a74cf1868a) (w 0x2e9a67ec25104a6 0x214c36d49d393a6 0x205c650485388fa 0x34062c481c699ff)) (q (w 0xc3200ec01d04a9 0x340e11885711962 0x328a682c3df06e5 0x150c3d04ca3890a) (w 0x2d641734d078a7a 0x8662d0821896b3 0x179430a83cd13c5 0x342627187ea8b43)))) (q (q (q (w 0x1c62685c4d71241 0x2ac135489f913e 0x1034261844e9a1b 0xc645f94d0f8842) (w 0x2fce68585d28633 0x344613388831109 0x1ed22cec2eb0b39 0x14e62e8853919ae)) (q (w 0x7fe62384d103fd 0x16743cf8bf30e61 0x2fcc0ff853897e7 0x108420685d3089e) (w 0x343c5dc88c107ea 0x2d7c44f41ff96be 0x15c417341ff83fe 0x8dc4d288d48a73))) (q (q (w 0x235c2b8881691ab 0x343e0ef816697e7 0x1d42689c5390fed 0x260427c4d1588ba) (w 0x15a429b898189ee 0x315c27d4d1789be 0x14e42d34c5789ee 0x14e64a3858511ae)) (q (w 0x346638485310f25 0x1462554caa90f55 0x14c437e45938b26 0x345c3854d1b8e4a) (w 0x339427b4d1d8dee 0x338c2b4815d19cb 0x2e44694d1f89be 0x2f841cf85ae91a7)))))) (q (q (q (q (q (w 0x14b43784d218ad2 0x349665882669a47 0x349e11f81810dde 0x2ee43e28bff188d) (w 0x1bbc6584bff83fe 0x273468f87269a53 0x14a468e8b5f0a42 0x2ffc21585350a5e)) (q (w 0x2aac5174d2b881a 0x260e0ad89829a5b 0xaf44c189290f55 0x14bc2908d1d1a56) (w 0x2ee45ff842b0a6a 0x161c08b4929881a 0xe8c4ba85a70bce 0x70c27b81df03b2))) (q (q (w 0x1cfc2b484df09f2 0x634298852b0e7a 0x347c39f45e78a42 0x148429785290e7a) (w 0x1d1421585e70dfe 0x179e494840d03fe 0x164a4c1c571195d 0x10aa2c9c1c71152)) (q (w 0x7fc3a288a98a5e 0x14a439f4bb99252 0x56c27c84df17ff 0x1cf42b485350dfe) (w 0x1d1421585211772 0x7fe2f381ff1252 0x179e3fb8571176d 0x24a62c2858713f5)))) (q (q (q (w 0x2ee62b881db0b4d 0x166e2b8859b176d 0xb2c657c58d176d 0x149c50a42cb856e) (w 0x162c68a8616942b 0x15c42b78bb7102e 0x94a68ac5e50fee 0x76427c4d1d8476)) (q (w 0x1bc43da4d1f8386 0x166c3fb46f18f56 0x1b4a695c5d10b37 0x1bc469582cb107e) (w 0x14f429087e5019a 0x1f2468346f18ba2 0x32c24b83f5182e 0x1bc664485d10de2))) (q (q (w 0x2362683ca8d038d 0x1bc46438cf9190a 0x25d42df89808de3 0x1bc24c0c5430ad2) (w 0x247438546f1923a 0x1bc4643c83f190b 0xe45b88d208de3 0x13dc27c8d1f03be)) (q (w 0x15a429b84df0386 0x1e6c1fa8cda8387 0x20fc3d381c30f62 0x214a0e1c6f1081a) (w 0x1bc439681c307ea 0x1bc629b8b1a8387 0x13f2166c2790599 0x5cc0cc41df83be))))) (q (q (q (q (w 0x252e18e894a90a7 0x2f122b3c1d10acd 0xc6c67d4b1b87f6 0x2f1629f8c0096e3) (w 0x280a402c2c91009 0xa945f74a038a4a 0x222e161888a97df 0x1532600c06b020d)) (q (w 0x2f4c5da8bc50792 0x345463e8bb68a9b 0x25cc3054c7d9472 0x7fc17a87d299b7) (w 0x1f4e05c84211646 0x3a43e9897f0f3d 0x7fc0e182f51362 0x24b23e9c8d90172))) (q (q (w 0x1f4c0e1897f923a 0x1f4c63e81c299f3 0x24ac0b547d399f2 0x8fc41c8ccf1196) (w 0x70c46c80b90842 0x33ee06286c299f3 0x70c4bf891d19f1 0x319423e87d28387)) (q (w 0x70e46081c311b2 0x31923e9c5250855 0x70c46c80b91026 0x70e0e18b5f0e5a) (w 0x33e6384852b0f29 0x345651c881711ad 0x347e29a852f0e15 0x145a690c5350e2d)))) (q (q (q (w 0x1aca677c48d19de 0x347c215489b9136 0x15a44254d2b8386 0xfd469586f709be) (w 0x212e0e1842b0a42 0xb742558cdb084d 0x34ae4d6842a99b7 0x260e46b8983102d)) (q (w 0x164e64b88610b25 0x17942c28cef1309 0x10ac29083f51a56 0xd942074c978386) (w 0x34ac4c2848d084e 0x10ac1fa8c970b7e 0x148c3da43658386 0x148c3934c978f56))) (q (q (w 0x1fe43ca4cef8e4a 0x22a645481c28ff3 0x22a4695c5290f41 0xd940e1842b1153) (w 0x9bc169860a86cb 0x146c28e85c70af6 0x20ec214834501d2 0x3a45d3483b892e)) (q (w 0x12ac66d84290b8e 0x212c215852107ea 0x2f120ffc1ff06ca 0x7fc4544bc581d2) (w 0x103a0ffc1c30856 0x137c27b832907ea 0x7fc21585210ad2 0x336e29487b49153))))))) (q (q (q (q (q (q (w 0xc04105887b0b5d 0x34c629487269a5f 0x70c21588a916be 0x14841fa883a9153) (w 0x34ce42581810856 0x34cc69ac52f0f25 0x34ce0e183650856 0x34cc3fc88ef06c9)) (q (w 0x26620e1c1c30856 0xad401b80e30156 0x320464e86a90592 0x212c20681c302b6) (w 0x14bc33d40e39152 0xd962978d2a8387 0x4c00a800f064d 0x16fc4ba8ce91903))) (q (q (w 0x56c671846908f2 0x212c45480e303fe 0x1bf4299872481c7 0x9540a5803083ff) (w 0x11fc638484b9852 0x249439148a988da 0x4a44ad4ce38e3e 0x34ae1448a5c99d3)) (q (w 0x34ce2f288e11309 0x34de234847914c5 0x34e6236847f0ea1 0x329269dc1fd038d) (w 0x3296241846d08fe 0x8dc080894305f5 0x159c275494384a2 0x250e14b89429a7b)))) (q (q (q (w 0x34fe26f815d11d5 0x15ec28e87e111bd 0x16cc3ec860505a6 0x1b3241dc4971076) (w 0x350623a88df88fa 0x350e145829b0ca9 0x52c41a83330fe9 0x20d600f84ec8feb)) (q (w 0x35160c0853f1075 0x99a6a3c23904a1 0x15ec169851f0b8e 0x10b43f987d9068a) (w 0x3543744d498852 0x9540e583009a97 0x541904d4d852a 0x353e19f833b0026))) (q (q (w 0x2d3a6a8c1811075 0xc742134d5381f6 0xedc5404d558636 0x1dbe21687f30ede) (w 0x1b42540c6211865 0x30c24180e31a82 0x355e1418c3391b2 0x35046acc2830ee5)) (q (w 0x236406180e31aae 0x356e1ca83709aaf 0x1c8a36cc0f30db1 0x38c38f84751a8a) (w 0x10a40fc87d89a8b 0x1bf23b7c76f0fe6 0x355c6a287d990e2 0x3026604819a8fe7))))) (q (q (q (q (w 0x29726a2c44d12a9 0x355e18082fb05ae 0x357624184750da1 0x2ebc259848514c5) (w 0x1b343b985e5130a 0x1fcc0718c330f02 0x1fce14188d90186 0x1c7a619c47f18b5)) (q (w 0x33743f980e308ea 0x11b461947f38fe6 0x357e0a284ea9867 0x2bda1c8ccb10721) (w 0xf0c2d54af785d6 0x358641685ff03b6 0x45c650858b102e 0x35961e3835c9ac7))) (q (q (w 0x109a6b1c46d1ac5 0x10846b14d678b6e 0x2eda6b1c47f0986 0x11b408b8d698b16) (w 0x11fc6b187f70ae2 0x35ae0a982589ac7 0x1cb24c8c99109f9 0x1ac35d4c7d98fa)) (q (w 0x344e57b8d129adb 0x32826b7c2451461 0x11b467f4ca188da 0x21c464c86c299ff) (w 0x30c0834d718906 0x33b667680309ae7 0x120c3918c990da1 0x35de1e685aa9aeb)))) (q (q (q (w 0xac44dd8a2f0b1d 0x162c6b08bb68563 0x358625989848b1f 0x28e42368d6917b5) (w 0x323c5204d6988fe 0x1e603c81c69af3 0x170c4c88d7b82c2 0x25d46968aab0b7e)) (q (w 0x1c5a6bec569057a 0x14cc6074d7f90e2 0x10b44b3881c981f 0x163c50f49678696) (w 0x11fc5ed4cff99fe 0x1fd46764d8188da 0x21ba676c2550292 0x2ac0704d8380d6))) (q (q (w 0x3616246842c81c3 0x1f240fb8a170df5 0x8c3118a03103a 0x305412a85bb014e) (w 0x35a439146fb850e 0x16746b1873a9ad3 0xf544318bb69ac7 0x1c245018b190af6)) (q (w 0x157c37d87f6976f 0x237437c8b4b0d82 0x2edc26e8603028a 0x226a37cc5010dee) (w 0x2c6442d881707aa 0x1e4c2108ca10932 0x1734280854b0df2 0xa5c24186d48df3)))))) (q (q (q (q (q (w 0x1fda37dc70d182a 0x100c2af8c630b1e 0x8dc2dc8a3109d6 0x1bdc38686fb028a) (w 0x1c2237dc47f09c2 0xa1c2f3489b9a66 0x297459586288bcf 0x16ec11c823b0046)) (q (w 0x28ec60a871d04aa 0xbe444d8531028a 0x12341698d550bce 0x1bec4c288d70b0a) (w 0x179e6b186f90bca 0x179c3c98d330f41 0xa0c6b445e78df2 0x246438b45e78bce))) (q (q (w 0x1fcc38646f990e2 0x179c37c824b10e2 0x1f240b889a08df3 0x1bee24b895312d2) (w 0x1c8c39d8a331969 0x1be42f982830e12 0x1f2610682fe8df3 0x179c2108b23098d)) (q (w 0xb5e16b8a949137 0x226c46ec81f0f3d 0x2bb22f3c5e70df2 0x157c36046f989ba) (w 0x108467f8d809137 0x1f2616d87c89343 0x2aac6968d7b1491 0x35f46ba4a95857a)))) (q (q (q (w 0x36025a5c2830bce 0x179c2b487f70b1e 0x88c0e34bb78506 0x2d2c373873a9943) (w 0x32d61418bb70f3e 0x1e7c65a891712e9 0xa0c5a5873b176e 0xc9c62145e78bce)) (q (w 0x4c0078d4f002a 0x199a48bc47f08da 0x3a413441b98372 0x1940894667846e) (w 0x279e03289e69697 0x1efa5dbc06511e1 0x16043024a4f949e 0x310e170860a8b03))) (q (q (w 0x1eb25e3cbc71029 0x1eb265ac7bf11ae 0x2bd267fc5511406 0x280c40e865f03ee) (w 0x7c19c4a0399fe 0x18aa57ac37306de 0xad267fc0c7017a 0x2bf611f82c715fa)) (q (w 0x20d6478814b1069 0xef2478cc470e81 0x25a2694c2bd1a52 0x355624c8d3381e2) (w 0x15a44ba82871a5d 0xf0c4164d2f8bca 0x25d448b8ce10b16 0x1cf248bc5e502b6))))) (q (q (q (q (w 0x30c4a14ce18a5e 0x18743af86269287 0x8ec079814f0c76 0x353412a81f10472) (w 0xc0417d82510202 0x41a6b1c2970186 0x30c6b1801d803a 0xd2c45b4d63852e)) (q (w 0x35a623a85e6916f 0x350a6bac1130cdd 0x18c6b94d7b8de6 0x33b414782a117ae) (w 0x1e5c3a9818d0186 0x13744fc881d03ee 0x120c3688d290e46 0x35a43fc87930e76))) (q (q (w 0x34a4398428f8506 0xa3e23a828e99db 0x1e7a694c29705f5 0x268640f82831342) (w 0x1832147c28f08ea 0x8c1b8460d80ce 0x2a8e1fe8aa29afb 0x304e1a589ef1825)) (q (w 0xd4e07983531235 0xb362c58bb90599 0x8c45bf8b8b1b01 0xa0c39d85450ad2) (w 0x2e2e24186d096ff 0x6345bf84e31ac6 0x245c3914bb98506 0x2dfc46e82831772)))) (q (q (q (w 0x35a414784750506 0x188437988e8851f 0x1e5246ec6450c92 0xa3e147828308ea) (w 0x1cec2f38d270fe5 0x1462147c283051e 0xa3a2f3c51711e6 0x18a2147c4751342)) (q (w 0x2ad2474c6f311d2 0x23a432a48f38302 0x26866b887d8922f 0x2ad610b86270cb1) (w 0x31f25bfc9250e25 0x259a5dcc24b051e 0x1e6a4b3c497047e 0x1c5a693c28f0506))) (q (q (w 0x1c24385896712fe 0x259e4d08d2710e2 0x30466780e90edd 0x1ed424b81070172) (w 0x1b543ca875b125a 0x2684386806f0906 0x21c4389492d92ce 0x24b4492828f12cf)) (q (w 0x1dba4bfc7f3125b 0x125c07888d90182 0x1d942808bb90f8a 0x25fc14784830db6) (w 0x249c147879b125a 0x35144964497925a 0xa3c4b38497892e 0x145c43081c6925b)))))))))) (q (q (q (q (q (q (w 0x16fc2f585ed151a 0xbac2c289470c2a 0x259e65a884e90c3 0x1eec58388ad0e51) (w 0x15542a785371a5e 0xb4c17d8287102e 0x275c29a870e92ff 0x1614416884e9343)) (q (w 0x275e3df84b70f5a 0x41405e80630c51 0x9825dcc75f0202 0x8fc0c081591992) (w 0x259c4bf8026996b 0x1d0438789d70f2e 0x1efc3d689b31966 0x357c3d14cc98f12))) (q (q (w 0x275c3cb896712fe 0x1eb42a9854f0e82 0x28ea4b3c7890f7e 0x218429b87a3028a) (w 0x259e3df87ad12ce 0x2cda4bfc9830f75 0x265251dc1450a66 0x3d407b867511c6)) (q (w 0x3324693c23f01d2 0x1c3a6a2c7890f46 0x3514394896713aa 0x1edc3d184df1342) (w 0x26863df87ad124e 0x1eb43df853f10c1 0x1d04583897e9a8b 0x153c4b3870f1a8a)))) (q (q (q (w 0x259e3d687bf0aaa 0x1eb4493852f0f6d 0x32d4387497f9342 0x2e43cb805d004e) (w 0x19d408089d7020a 0x332407480f501ee 0x138c4bf89670e52 0x1eb43df87891342)) (q (w 0x2f8c11388168f5b 0x64429082670e1e 0x414288850702e2 0x2ec20c8c5530aa2) (w 0x154c2a8843d068a 0x5c42884967896e 0x15441a28439045e 0x8f2117c4b70aa6))) (q (q (w 0x40408280cb0082 0x640c885bd13e2 0x262407480f70cea 0xfcc2008779045e) (w 0x15545ef89670b92 0x12dc3af8553036e 0x6de21988188323 0x414064806f1821)) (q (w 0x6dc22280e90202 0xd141a7817113e2 0x15440da85070a12 0x1de4294875f0aa6) (w 0x64625b8191088e 0x6de21a88f1109d 0x2ee4324806f14a9 0x32aa117c105036a))))) (q (q (q (q (w 0x205c38782ff02be 0x349c133802705a6 0x5c41178729047e 0x642a985510a12) (w 0x17407a80f70cea 0x6443cb80e9020a 0x1e243df87ad036e 0x26520afc7ad0a52)) (q (w 0xb1c3dd41b781be 0x58436b88a11572 0x26cc4d38741167a 0x256413644338aaa) (w 0x2c1c3a082eb0a52 0x15442aa854f0f76 0x16743a044398aa6 0x148469745118f7e))) (q (q (w 0x15d415b86009033 0x250c40b82f10dae 0x2064284817104da 0x1ca421c85e50a22) (w 0x1efc2a985510866 0x8bc075862091e3 0x68402381770c8a 0x1b040a581450fda)) (q (w 0x1d7c2a881b50a9e 0x714135414b8a46 0x52c39481a1847e 0x15440af88f10f46) (w 0x1efc3d681910f2e 0x15440d0414b8f12 0x33041a28b0e82bf 0x1b040a2870f0fda)))) (q (q (q (w 0x153c291815f0e52 0x5c4587415f8aa2 0x20642838509068a 0x10cc39484390a22) (w 0x154c2a8815f0f46 0x120c427415f8f7e 0x2d1c06586d70ef2 0x349c39441a18202)) (q (w 0x1fb20d0c0e90342 0x148c0828a7106ce 0x57c07481a10f46 0x15440c887970296) (w 0x52e3d687bf0f12 0x1c3c51d891d0f45 0x154c4f087791182 0x17444cb859a82bf))) (q (q (w 0x1edc0af8729109e 0x57e3df87890296 0x64620084470879 0x6863a082dd0c0d) (w 0x1b5c23a89db0ef1 0x8a435b806b198a 0x57c2a885550342 0x6d62c389bc8343)) (q (w 0xc320d0c1a1109d 0xd7c222419d833a 0x180c24f8a4e838b 0x15445d8422f8f2e) (w 0x68411744338aa6 0x209c208415f82be 0x10e65b887da845f 0x144657983b11acd)))))) (q (q (q (q (w 0x154e06682971035 0x155639b828f0e71 0x166e0828ac506e5 0xdf407580ef0c55) (w 0x1a94097896a8d6f 0x41c037806b0dfa 0x1d7e02d826e8daf 0x1eb638f80e30e41)) (q (w 0x300240cc4b318a1 0x1ac35648278186 0x23c64b58920909f 0x1c7c671828f0e59) (w 0x4bc5bb86ba9243 0x2566492828f01e2 0x248a4b3c2250619 0x2d1c490495992b2))) (q (q (w 0x4b436684c31af2 0x24864ac892301e2 0x1dc44accbdf1605 0x11f46858475099e) (w 0x23c64908a9511e2 0x1b3a4bfc4750ee1 0x268606189898906 0x1bc43a81ef0335)) (q (w 0x35cc6a04875828a 0x4b45f28106934f 0x1c1403789a6937b 0x41a478c8f10e3e) (w 0x11d447849a19342 0x25ac42789bc91e3 0x30b24d3c71f0452 0x8fc3778b0301ea)))) (q (w 0x1dc435089a70ddf 0x23c649088f108ea 0x9a405b82e50219 0x436123840901ea) (w 0x25045ba84b512dd 0x340c300492192d6 0x9ac18289210b82 0x24864b58ba704d2)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,1805979735667294212),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(14,32988905766917),(19,1026920227353051177),(20,792726454290980997),(24,2150098844208105591415719610859524),(41,13825794191),(42,126457663250575),(52,140199276650646),(54,69826370871355),(58,92370050818182),(59,563005483926134801),(60,869298094659207340),(65,7563957791726800871560),(71,631424986680919950936589779111),(72,163422896224259110650398244873),(84,57179973910569),(112,810733704968315012),(113,16979255381),(114,116560313417877),(115,1026939476591943827),(134,8043748796170591436947),(137,1842020080779714564),(139,981897982156210240),(142,954851641688998020),(147,51681207427091),(154,262463237744553761983627837444),(155,1062977067220328529),(156,1121518367436087446),(157,544992186539229222),(160,3837377666631099293704),(165,69277353599062),(166,10773132750418941878276),(167,10773348923201055662084),(168,10773348927599370608644),(175,876630),(187,1324083581899038726),(188,88859885123832280323784710),(193,8560329705974398263431),(200,1013431976379195590),(206,7121298999746523095205),(208,15100371030),(215,2751627281),(218,1044962122512588998),(219,1031441424804364421),(220,1436706559140151340),(223,4686036011203013910615),(224,1135011022027219100),(225,8412372896833290051689),(226,69521425950599287017750662),(227,12483674284),(238,1067459227310989472),(239,8707894651363545030829),(255,1026919682362122292),(257,1144052860663316666),(258,140202632167596),(263,14610298719827592028177),(268,140203370487985),(274,106115355779241),(276,139103321989265),(279,46733271146516),(286,19949416080169151068422148),(318,122601385639958),(320,124258908332187),(321,794711),(327,139102516093015),(340,563007134804615245),(341,307041168527758110209454997532),(343,106115557081245),(344,9335115465172194959549),(345,103915996954781),(346,139100905971886),(347,139100905914525),(352,1139548160517480621),(357,140204712632477),(358,5172640916716389715016800422756508),(359,9408969986663605567636),(360,140203706007731),(363,69823350923293),(371,140200686117036),(382,68726724976693),(385,46732801130504),(389,869299194304995488),(391,140200686035104),(395,80273342496835),(396,32039855016569794759639046),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(412,11953940565911115702276),(416,116561924366468),(417,125358017388676),(425,495453140528324615),(426,12027736550504854511622),(430,117661570228358),(431,126457663250566),(432,126458200121478),(434,126459139006569),(446,15053020595190753755202),(448,112709740839044),(450,794701),(451,113809252466820),(453,722988418740655753939327975428),(454,120406322233476),(455,11140587543),(456,127006546428054),(462,1144039658134085701),(464,130857454641328),(466,8560320698774942154901),(476,38387453479846891496267846),(478,106115624304809),(479,10810269458237556883522),(482,9372008966515296960686),(487,122607224676495),(493,1071984270167023791),(494,6510190609),(511,14757823148216879308818),(515,1148538315999994054),(517,981902380739747986),(523,57181114761233),(524,15089670863666976956420),(533,6980034645),(535,9408960999258379182261),(537,66527634972742),(540,262474421747429417079835607044),(551,136904231796948),(556,68727664549933),(557,119687567288493310613225538),(587,9335174022962869502039),(593,68723503702052),(624,15436906723),(631,468430992672219143),(633,70427898945374174525563028),(641,4501505510174121058354),(645,207993875794555023565875363844),(648,3837386685927398170694),(649,1121527164670107874),(668,1148557008771539137),(672,544992186538844167),(675,136904567357609),(678,127008962691241),(681,382843356084346909),(682,9335016377178527531072),(683,7600954872562059493510),(684,14905541226988472623148),(685,68723436593188),(686,572024229798355023),(690,1639370194458083372),(691,4575283464424686755886),(700,1135037413527748780),(704,110621398517228527652814911),(705,1648386740299874350),(708,1044962122311000230),(711,140204712779965),(713,5172603778516096750461322916217001),(716,1144045712428351662),(717,8191322758102626467848),(718,17114833089),(720,140204712779966),(721,247613398103503846055725809668),(746,32947139744644019507281964),(747,382843355815911461),(755,8781695141208057888974),(759,14563614787),(760,1144045712428294318),(774,57181383213061),(782,1751936540138848260),(783,5704687624),(784,1769950938648330244),(785,1787965337157812228),(786,46732801245204),(787,1751958533056086060),(788,1823994134176776196),(789,1842008532686258180),(790,7748447747163028619411),(791,1144030860094988372),(792,3318031),(794,3252501),(795,468430992873758767),(796,3318037),(798,3219749),(799,3252517),(801,3350821),(803,3252519),(805,3350823),(806,1769972931565568044),(807,1787960941393371154),(808,1783483730447679532),(809,14352044320389790793794),(810,1819512527466643500),(811,1842030525603495980),(814,1176501089039917271056484411686916),(815,14499618272979467206722),(816,14942340130748496445506),(817,9408960992110882447510),(818,68725181653069),(819,12751101975),(820,7121298999746992775313),(821,3252549),(822,3318085),(824,3252551),(825,3318097),(826,80273342496875),(827,14610298737421724516418),(828,756685010740740136),(829,1026900988382969956),(830,262472305868950137102397882384),(832,954843394345042004),(833,864771401797632064),(834,1134987379439861884),(842,1143994578694602878),(844,963850593599782998),(845,1035908187637710950),(846,1008886589873487968),(848,123708011520157),(852,125906229469332),(853,657604719426961424),(859,32039854985043497655132164),(860,563017029469773901),(864,544994935452770340),(869,54429382639636),(875,9335065917328143581204),(876,712711),(880,9408974512256620175567),(881,55531042111529),(882,563007134804353069),(883,12684615745),(884,810728206269186100),(885,37056632180424777868648959363538632844),(886,801732001660903511),(887,76472491145446226430075036),(888,129757876101284),(889,1823994134915096582),(890,981897982156251301),(891,126455112474729),(892,468430992874152015),(893,572014334193705047),(897,3837377668281373466660),(904,20771398479259925572409339057071931438),(910,3837377668281373466665),(917,1071986468787191953),(922,1134992872366907445),(929,55531041947701),(934,68727664451629),(936,1117012568181407864),(938,127006881947798),(940,140199679328406),(942,8523358268),(943,896320791397974151),(944,554003234286264358),(945,69823350874141),(947,1116972980930379896),(949,1035926876180766772),(951,38387158331941711203450884),(957,468430992672546863),(965,69825901322327),(972,71939609680768615469858967),(978,5704417285),(982,1139528367697461300),(983,468429892288667684),(988,262463238002884740209226858500),(990,46733606690845),(992,123616465476733269268643844),(996,69823350825001),(997,5704687638),(998,99517413433477),(999,12752167062),(1000,69827377741886),(1001,56631627538517),(1002,6383316631413488566420),(1003,68726725189700),(1004,98967321501748),(1005,6510272582),(1006,46733271195701),(1007,9408812373322977894598),(1008,1071984270166614182),(1009,140203706269907),(1010,5839167508),(1011,8523849788),(1012,32988906012701),(1013,1067452076055625780),(1014,495453140528439366),(1015,55531042127949),(1016,1139538264443338948),(1017,139103724535895),(1018,468429890140667909),(1019,140204713017532),(1020,8486529217774857560160),(1021,140204712763580),(1022,106115489931424),(1023,139104060145843),(1024,262470492037476332793191841836),(1025,118209446748295),(1026,139100368904339),(1027,117110606307475),(1028,6510329935),(1029,12819243073),(1030,12617949332),(1031,106114818891945),(1032,1071984270166769833),(1033,139100368904340),(1034,104465350074518),(1035,17114325164),(1036,1148555359034237121),(1037,382843355748802580),(1038,56631627538470),(1039,8523538497),(1040,69827377405981),(1041,1071984268623085677),(1042,1017933926738911410),(1043,3557007377),(1044,69827377504315),(1045,8523358256),(1046,140204713033950),(1047,140202632290485),(1048,2150190453584585897409895756611588),(1049,69827377741889),(1050,468429893160837125),(1051,2150098845719447346883892655210500),(1052,12148048020),(1053,8560329672983143260247),(1054,6778691666),(1055,6778708053),(1056,8523620432),(1057,486445941139349572),(1058,137454121795771),(1059,68723839320117),(1060,124259512541371),(1061,2150185501824687082370019671310342),(1062,3837377660034230853670),(1063,116557896908809),(1064,139100368904325),(1065,3837386664484639416328),(1066,68727664549941),(1067,69827377504309),(1068,12953321629),(1069,6510329873),(1070,1026926273861558336),(1071,1044961022799618244),(1072,140203303690433),(1073,130857454665901),(1074,136904768676053),(1075,468430988847120391),(1076,140204578291884),(1077,68723839246384),(1078,1071984268556165296),(1079,712712),(1080,712745),(1081,1237000),(1082,468429890140889129),(1083,55528894308390),(1084,98966516178965),(1085,1712225),(1086,15905824890),(1087,6778691604),(1088,1026926273861517332),(1089,106115489980583),(1090,1035932379846656168),(1091,335892),(1092,8523849836),(1093,77077581316609641717039261),(1094,55530035380265),(1095,1040481),(1096,468429892288561160),(1097,2751643665),(1098,1026919676791791668),(1099,1237012),(1100,68727664648261),(1101,1067419639053328420),(1102,99517144924293),(1103,1139547607807819828),(1104,12617949348),(1105,57177826205734),(1106,1017928977325973682),(1107,8523413691029863587990),(1108,1139527817538895912),(1109,71335183515811416527331450),(1110,125906699329709),(1111,68725181521973),(1112,7084360464604760547368),(1113,68726725189652),(1114,5704589317),(1115,468430991934390313),(1116,106115557138606),(1117,7084401004151520624668),(1118,8389287996),(1119,68725181546556),(1120,2039977),(1121,1139538264443338916),(1122,130857723297997),(1123,382843355278901268),(1124,103366241173637),(1125,99517749108884),(1126,1139534413668286492),(1127,71333560125763489279221905),(1128,11275468809),(1129,108311895253074),(1130,91267988701235),(1131,140204712976574),(1132,712724),(1133,13355458647),(1134,1328598175904317446),(1135,1139534415010627612),(1136,1826913),(1137,1220630),(1138,1237141),(1139,140204713033918),(1140,1823994134915072006),(1141,8560320698775009263749),(1142,335894),(1143,8523620439),(1144,139103321989204),(1145,127006345175209),(1146,8389099571),(1147,68723503702036),(1148,3556950035),(1149,69827377766462),(1150,137454121820307),(1151,1040437078246555688),(1152,382841706011574301),(1153,562985691106394148),(1154,999917878962200726),(1155,140203706269883),(1156,1126026365982359730),(1157,35738154770449),(1158,12147916861),(1159,76169411045732989051043988),(1160,972895731307806868),(1161,68723839205405),(1162,122604070322241),(1163,262463237744553761984366133254),(1164,8523669591),(1165,4058752127208035762198),(1166,2040037),(1167,16711950551),(1168,76472860093838499301892246),(1169,16980123808),(1170,16711950549),(1171,2040039),(1172,1076487319165960318),(1173,14362534021),(1174,1139536064345866327),(1175,8302007728900404797638),(1176,35738154917939),(1177,5838635016),(1178,1013428127954141332),(1179,118761685827731),(1180,468429892288282644),(1181,1117010915222388856),(1182,10133602312),(1183,1148555359034204353),(1185,91263827615773),(1186,1035932380047982760),(1187,140203236270257),(1188,544958097450631176),(1189,32039670540121858879045636),(1190,13356122247),(1191,9150431836805820104824),(1192,314470321470415540720478142508),(1193,468430992404308006),(1194,16711999704),(1195,490949539357368390),(1196,626464763231352861341750042780),(1197,106114684551325),(1198,12953493664),(1199,1013431976446255264),(1200,1013428677844263072),(1201,105011884302430),(1202,1144052858179518559),(1203,869299194305134761),(1204,56631157776406),(1205,139101174309024),(1206,140200686010534),(1207,8302034750498168643734),(1208,1013431976379195542),(1209,1044962122310475847),(1210,139105000005820),(1211,69827377684542),(1212,56630687973398),(1213,106115624206397),(1214,5704810525),(1215,1139534415144861780),(1216,1139547610292060348),(1217,140204712976553),(1218,140204511650014),(1219,124806717800596),(1220,1139528367763800092),(1221,127008962560166),(1222,127005539614855),(1223,1130533264211607716),(1224,584376917884760118676226982052),(1225,794641),(1226,1031423832416747653),(1227,140204712632501),(1228,12148138134),(1229,1139548706582134934),(1230,495453140528439334),(1231,9408852906269715611798),(1232,9335016388721050558472),(1233,1017928977191755954),(1234,11946737727),(1236,8301827554674377588872),(1237,5839044627),(1238,1144039658134380649),(1239,69827377684545),(1240,1144019870616305812),(1241,140200686035094),(1242,752191854459822088),(1243,116558702747783),(1244,12752167047),(1245,139101174472878),(1247,69827377872958),(1248,140202632265900),(1249,9298194926832661831741),(1250,1135032458745126981),(1251,125355601207437),(1252,810733703222796349),(1253,950352440175247492),(1254,1026919679208005684),(1255,1135032458745421929),(1256,140203236073608),(1257,1148544909915242646),(1258,140203236540585),(1260,131400163344446),(1261,5704491016),(1262,6936790980428728803396),(1263,8389140539),(1264,16711868629),(1265,140204712902846),(1266,64079746868077093224218708),(1267,2751700997),(1268,794715),(1269,140204712902863),(1270,8523620443),(1271,6912925715),(1272,696339),(1273,77078171589914098054824056),(1274,572025878461669447),(1275,468429892288651341),(1276,495453140528414807),(1277,1144034165945630846),(1278,8523595835),(1279,65543),(1280,218258762907689),(1281,4665266200863350616088533407465538),(1282,9371914346387263750270),(1283,262462633392378466706752110620),(1284,1024107),(1285,8389099579),(1286,8389091357),(1287,69827176046639),(1288,696387),(1289,69825296998447),(1290,486445391383175204),(1291,468430992672809039),(1292,1220616),(1293,103366241058964),(1294,1148555359436914878),(1295,140204712624301),(1296,37480722203628425615786028),(1297,8389140525),(1298,6778740821),(1299,59380608049237),(1300,1026940575633997924),(1301,32038895664264827462058000),(1302,3984965149810598518789),(1303,12953534641),(1304,1148557008368713906),(1305,1220649),(1306,33551602663459632861003820),(1307,1135025313731870844),(1308,140204712566957),(1310,869298644079050780),(1311,563007134804648013),(1312,139101174407316),(1313,1148545463832150192),(1314,486445941273698372),(1315,57177356419108),(1316,139101174407332),(1317,12148064406),(1318,140200686092464),(1319,17046528094),(1320,69825297129531),(1321,140203236507838),(1323,57179973926953),(1324,69827176439887),(1325,468396903785209861),(1326,14905446628855839596585),(1327,468427692862652424),(1328,207993875794555024665588318212),(1329,981901280825409620),(1330,68723839205421),(1331,1237033),(1332,572025877991931983),(1333,104465550336023),(1334,57177826205732),(1335,1148548762098712766),(1337,76170185763930494244798588),(1338,5838807047),(1339,6375858196),(1340,972895727079120967),(1341,69826370846779),(1342,127557308907629),(1343,117110606307485),(1344,2109623158496576760461501847879684),(1345,123314344747337198137344066),(1346,269902968788186869195566759980),(1347,589329282504707858800415850583),(1348,8389353532),(1349,69823350833199),(1350,127558852821167),(1351,117110941851805),(1352,140200686035041),(1353,981902380337037398),(1354,139103590424757),(1355,140204712902837),(1356,999917329072046230),(1357,999917878961684551),(1358,6107603012),(1359,69826371108929),(1360,140202632290476),(1361,6308945939),(1362,12684107838),(1363,8412688192243149996164),(1364,9371972902526926135401),(1365,139103590383803),(1366,6510223439),(1367,140204444541150),(1368,5704925213),(1369,959376134184804486),(1370,32038674262801896899411984),(1371,68916815471344631917691028),(1373,122408425186410819356295234),(1374,119688342092277903713206338),(1375,6375858184),(1376,138000857333908),(1377,999917328870326343),(1379,103912238129220),(1380,6678284361817662332996),(1381,959366236432547868),(1382,106115489857681),(1383,468429893160902701),(1384,563017030409134125),(1385,8389492827),(1386,139654890217658),(1387,999917878962077831),(1388,8523395679932774531204),(1389,69827377872990),(1390,140204511314095),(1391,959366238379032733),(1392,16845348924),(1393,468430992873889839),(1394,563007134804754509),(1395,1736771),(1396,47834460635158),(1397,794703),(1398,468430992672825423),(1399,2990405),(1400,68726255427661),(1401,468430992672694351),(1402,97926828761958442332684358),(1403,140204712665277),(1404,6979977283),(1405,1013423178742210624),(1406,1148557005885448361),(1407,815220260151795797),(1408,6308946002),(1409,9335007370533055725714),(1410,6778691589),(1411,563017030878896181),(1412,131407076188294),(1413,14966907031),(1414,972895731106242695),(1416,722988418703555085364703068164),(1417,8412530547011919970436),(1418,55531176370196),(1419,1044961022799421613),(1420,6510272592),(1421,745559),(1422,972895731307823239),(1423,6678478045741919027240),(1424,855781792648306775),(1425,139652338819167),(1426,130857722839121),(1427,6778691613),(1428,1148548759816749222),(1429,3837314625581896466439),(1430,7010438345131091591176),(1431,136905171460325),(1432,16711999717),(1433,37480722203628425615786021),(1434,262471701406067351385574752260),(1435,468429893161099300),(1436,106115624304815),(1437,1035925232349929606),(1439,1031423832416821381),(1440,6510305367),(1441,5704802357),(1442,69827377520690),(1443,3557007382),(1444,140202632265903),(1445,15089828501748629823497),(1446,1139534414608760884),(1447,5839020054),(1448,140202833731774),(1449,1148545463832068262),(1450,544974042382540808),(1451,8120721449),(1452,1148557008569901247),(1453,8302034751047723122833),(1454,972895731106570390),(1455,5839167541),(1456,972894631594926228),(1457,9408852905719624155286),(1458,1071984268421734569),(1459,35738288988177),(1460,1076417492459208774),(1461,999917878962176135),(1462,8191327264457945694343),(1463,1121518367436087431),(1464,262474421489161483201370275844),(1465,136904768757975),(1466,126457663250599),(1467,180241),(1468,136904768757973),(1469,1130525566757953671),(1470,1040457422433755271),(1471,1013427025421991976),(1472,1071986467646464175),(1473,6979870728),(1474,16711876777),(1475,999919528296767623),(1476,11879309377),(1477,1139533865322020892),(1478,14966071376),(1479,1062977070777794597),(1480,1062977069301235887),(1481,1117020816129425449),(1482,69521425955105635693084806),(1483,88859885128367218314510342),(1484,2150190453584401461496005454520324),(1485,999919528296767638),(1486,1148557008301646017),(1487,1044961020786090148),(1488,906210194384796718875747663942),(1489,752158319288533062),(1490,140200685912214),(1491,127005539770518),(1492,855766396599443476),(1493,16711983320),(1494,69827377872961),(1495,140204712927439),(1497,125909249401001),(1498,127008962560169),(1499,3557105669),(1501,999917878961578119),(1502,69825498636373),(1503,56630687997974),(1504,127006345150633),(1505,8523726935),(1506,127007955689495),(1507,788222853589246012),(1508,2576128491667288936085707345477676),(1509,544991085618315332),(1510,17282053276049279143041953820531924996),(1511,68723839320093),(1512,1071984270166507670),(1513,130857387729065),(1514,1071984268623061157),(1515,32038674249289998237229062),(1516,5704491030),(1517,1008926177124515936),(1518,262470492037476332790507159556),(1519,122060287959187),(1520,76473265962750964663812252),(1521,1044931881915957381),(1523,116558701961237),(1524,67103352950438941372235908),(1525,1787965337493454852),(1526,119687567288493311217205314),(1527,68725181423645),(1528,1148555359906676908),(1529,140204713025767),(1530,8523538514),(1531,20771337592410081520240230993746149422),(1532,454910295165706260),(1533,4612176966316739493941),(1534,1071983720075411495),(1535,1035933475532513344),(1536,163857),(1537,140203236565158),(1538,68726725025851),(1539,3837377660034230853640),(1540,31434469625427112065409032),(1541,5704687657),(1542,69827377856572),(1543,55531914207237),(1545,257522661627167861781487992836),(1546,454896551270432809),(1547,55531042127892),(1548,2751643668),(1549,1010191112170163812991679184962),(1550,47834259300374),(1551,105561505751093),(1552,292763115253374996),(1553,3726535066004918345748),(1554,110016861820448766920589377),(1555,6510272597),(1556,454899300049461268),(1557,1044962122311188615),(1558,106114818867350),(1559,468400752277233669),(1560,7181320242),(1561,1139527817538994228),(1562,4021858607171692167176),(1563,69825297096763),(1564,140203236565190),(1565,1139536056761974812),(1566,1139516265283977244),(1567,1783483730917580844),(1568,35737148137501),(1569,69826371108911),(1570,8389492787),(1571,140204712902849),(1572,149741855825782718108185127149784916967428),(1573,238715522013962260),(1574,468418346409451527),(1575,1639370194458026028),(1576,140204511576257),(1577,4021858608821228085256),(1578,129757876101316),(1579,626467786025566774630070681732),(1580,1639370194458083389),(1581,981897982156111924),(1582,69827377356839),(1583,68726724984883),(1584,9298185902040080334868),(1585,1035947774888738918),(1586,1116978477548609557),(1587,57180980633668),(1588,140200685994144),(1589,9194094612),(1590,125907236135081),(1591,17114579116),(1592,981897982156013608),(1593,88859885128367218314510359),(1594,68726725025845),(1595,67623992074276),(1596,14905446628856040955950),(1597,6198808639032118452264),(1598,1148557009844371508),(1599,1139538264443093156),(1600,124809201172684),(1601,468430992873914404),(1602,136900472766504),(1603,1121488672031154216),(1604,1026919676926140468),(1605,9408979019704268750876),(1606,68723839320123),(1607,1220695),(1608,5839167517),(1609,1008905278953545780),(1610,1476534279),(1611,9371981942711529709673),(1612,5838905373),(1613,2150158270771006118245676999983148),(1614,125906699329705),(1615,118478567708927282362253318),(1616,102266461061265),(1617,1139523968308584512),(1618,139102516789276),(1619,114905944981512),(1620,69822107671802179669229620),(1622,76775312702481815798055038),(1623,140204712517804),(1624,12953575596),(1625,127005741097110),(1627,1071986469055627433),(1628,1842018981268070406),(1629,490925348289396781),(1630,10884056434532395089986),(1631,69827176546391),(1633,8560329705971915210887),(1634,15101075613),(1635,98967388880948),(1637,1144000075715485717),(1638,1008892084881104917),(1639,139650124660884),(1640,269902967459890680502558244892),(1641,2251617368972795316747496375877660),(1642,106115557138601),(1643,6912925778),(1644,1135033558256771154),(1645,1144040757646008425),(1646,123157382619188),(1647,16711983273),(1648,1026926276277772352),(1650,8707908163813708038276),(1651,846776247426293908),(1652,106114684526737),(1653,9408956494009484279928),(1654,9372085506264391467060),(1655,8486529193585601749044),(1656,1044962118283944007),(1657,9408915964910768808070),(1658,3136216737647807332357),(1659,109413353537668),(1660,8486511172590022500448),(1661,756690505009790997),(1662,722987208486467894123423760388),(1663,1842008535035191302),(1664,8560329705972452130982),(1665,1139541010806177961),(1666,468427692258238472),(1667,1044962122311090348),(1668,1067479017848799284),(1669,76472970819352132979171496),(1670,97867676164243),(1671,851279296895164548),(1672,8486371573100698812584),(1673,140204712665279),(1674,140204712976565),(1675,139103724937428),(1676,8412724196295184293984),(1677,8412526037911579992116),(1678,29139474219027),(1679,125355600846953),(1680,1144006672785547369),(1681,463926292661051433),(1682,106114818867366),(1684,35738289086493),(1685,122105418783588687511167017),(1686,1139536612759666865),(1687,9408979015856313606209),(1688,1035926878462746676),(1689,6912983127),(1690,1026943868463816800),(1691,1139534415011627092),(1692,1139547059462455416),(1693,105015844151468),(1694,2515276312909971341079932716826660),(1695,8560329707623531487365),(1697,14905446628856040898589),(1699,32989308690452),(1700,8523143429417253658646),(1701,64381941429492603098791988),(1702,35737685041172),(1703,1031444175731146949),(1704,8560329674632410701911),(1705,47833252274185),(1706,6913007703),(1707,14905541226988472598569),(1708,123159530102868),(1709,468418896635412488),(1710,139102515888156),(1712,1148555359436939483),(1714,122609909424262),(1717,846776247694762153),(1718,136349106503689),(1719,1148557008368713915),(1721,3557007368),(1722,1463717712080592900),(1723,1062972121566273712),(1725,262463238002875734110222065670),(1726,468412845562855429),(1727,139649252048983),(1728,1139533865322922080),(1729,712721),(1730,122601385541654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2756143,get4 s2756143 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2756143 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24842e484cf12dd 0x98c4b345c992d6 0xa141124263848a 0x31ac0d14285861a) (w 0x32c4183826503c6 0x42c4b58601050a 0x98c07484690d42 0x55401481ea8217)) (q (w 0x135c2fe843d0646 0x32c413285c1099e 0x42c2f48225061a 0x3dc350887912d6) (w 0x172423486a1021a 0x1ac12886a48053 0x4361978a448217 0x99c11b810b01fd))) (q (q (w 0xa1c18289bb02f6 0x21e42e480e90052 0x25ac11486ef01ca 0xa6478840d0d42) (w 0x16aa072c7610c0d 0x300435740ff8792 0x1b3c062810b8452 0xa447880e30d42)) (q (w 0x32c52087208053 0x38c08580e30172 0x3194083410b91e2 0x8a64ed86d2844b) (w 0x2562131c8790829 0xa4478840d1a16 0x2fe444a42858216 0x8a2131c87904c6)))) (q (q (q (w 0x1c2a114c26300de 0xa1411486c3164e 0x42c01488f1096a 0x2c0c131410b88fa) (w 0x42c6388a29002a 0x1034234847908fa 0x41a085c02911e2 0x21e436b422991a2)) (q (w 0x23c40858a9508fa 0x18fc150814e84c7 0x16ec1fb867704a2 0x105420883310656) (w 0x1b0c38083ad0c4a 0x11e4131888718e2 0x21e423481a109c6 0xa40858a9508fa))) (q (q (w 0x298a014c8f101c6 0x316a085ca9301c6 0x12d45ad41a187d2 0x110423184c084c7) (w 0x10dc1b042858886 0x16441ab851686c3 0x3dc07a832088c7 0x30e46b286188b93)) (q (w 0x41400d81008bfb 0x1b5e1088a648037 0x1bbe51189df0ca1 0x300a478c4b713c5) (w 0x252a02dcc3900b6 0x1054208803d003e 0x1432490c101020e 0x1504082803f0082))))) (q (q (q (q (w 0x41453081069283 0x2504276833306da 0x16ba4acc52f09ba 0x10ac39c49678a7e) (w 0x25be1228a2e92d7 0x1c122b3c2d50acd 0x269e07888c111da 0x9524dec0ab01f1)) (q (w 0x5144ebc0c3054a 0x38c14787729477 0x29c645c8ce694ab 0x225437e81ff0151) (w 0x12ec62d4a958e3e 0xa3c3d64ab9897a 0x15a43784ac58e42 0x2c0e25b882c8de3))) (q (q (w 0xd26579834906dd 0x1042587c5e512e9 0x14a41b94b3d87f2 0x2ec61af819096b7) (w 0x18642e0858b0389 0xf041af4bb98c2e 0x22f645e841097cb 0x25c25fcc0cb17f1)) (q (w 0x12c45d84c11896e 0xbac30c4bb18712 0x28c611f8a3098d7 0x32ae05f80c90c51) (w 0x107a65ac447083d 0x22e412d4cc18892 0x6744504cc9847e 0x67611f8cd504ce)))) (q (q (q (w 0x172a671c06f0605 0x164c28b4ce7847e 0x14fc2df85eb0bda 0x17da2c9c9850b0a) (w 0x84e153821318a6 0x8fc4d9805712d9 0x17b605e862080af 0x3052629c4dd1282)) (q (w 0x1ebc2074d0b91ea 0x19c0318c128f5f 0x6d61ab81b49827 0x6ec0ec81e30789) (w 0x349e2a18864878b 0x128a279c4f3083d 0x120c3e38d418532 0x1f126a2cd730dbe))) (q (q (w 0x21c43c84d5f8ba6 0x359638b84491ac7 0x7641e289290b4d 0x35cc36f43c583c6) (w 0x359e0378d729253 0x357a10fc21f055d 0x33026afc7c51aca 0xd46604d658802)) (q (w 0x1f12660c4010072 0x357e3c08d5f1182 0x35a66168245038d 0x170c1e2819f04d5) (w 0x340c300847f08da 0xa9418687c71962 0x1c5a0cfc231050e 0x336c29a84df0306)))))) (q (q (q (q (q (w 0x11cc4fd43c58a42 0x1a52681c4b50962 0x14d41e2871702ba 0x71c13f826e878b) (w 0x2a3412388fd0302 0x221c38b4d7181ea 0x361e05c815b1af3 0x200c6bcc0b91af1)) (q (w 0x94c11b80350d2a 0x362609e80b90e62 0x221c38b81571859 0x35436f82970e92) (w 0x95411b8d890156 0x1e046c3873104a6 0x353a6c3c0b9027a 0x2b64220845d078e))) (q (q (w 0x6d46a74ad98802 0x2b6405985cb08be 0xe42008cdb078a 0xe42e4445f89e2) (w 0x1e046c38401083e 0xf241e684429b13 0xdbc53c84c48887 0x21c5dd809894f3)) (q (w 0x6ec111820917d2 0x1bd42cc846f08ba 0x29e41ea85a50886 0xca45b084170d7e) (w 0x357c279845f09ea 0x107c01c8d8915b2 0x110e3c08d870802 0x110c3cf8d0312e1)))) (q (q (q (w 0x2f72221c7811b12 0xf5c1ec84570142 0x1bd434a806300ce 0xd5c1ad837106de) (w 0x1db43df8445068a 0xdc222fc0390652 0x1e0420083291586 0x5dc22b8cbc89e7)) (q (w 0x17c428786f503da 0x8cc2d4857b0792 0xdbc1ea83d707b2 0x1db43df8445068a) (w 0x18c38b87b50652 0x1afc27a84f300de 0xcec22f8329082e 0x100422184470f3e))) (q (q (w 0xf542d744578f02 0x8cc536871688bf 0x117c26444f38416 0x1afc3cf813d09e6) (w 0xca420b84f5091a 0x1e0422384570f3e 0x55c6b844178886 0x336c1e285350e2e)) (q (w 0x1e046af84f1082e 0x1c5c0f18d70882f 0xf1429a84df18aa 0x203439843c599b6) (w 0x200222bc287054a 0x29b40f781cd070a 0x27fa22fc06f032e 0x13c633b862300c6))))) (q (q (q (q (w 0x1db43df84cb07b2 0x94c05e80c7075a 0x117c38b815b0e62 0x1b7c23789fb075a) (w 0x17ec2ee85df08ae 0x15a43e385f5188a 0x4f43b687bf0abe 0x1e7c20b8d87078a)) (q (w 0x1e046af8443088e 0x18c021810488af 0x1a5c3258b9708bf 0x143428381f70b06) (w 0x123450b8445068a 0x13d6200818d098e 0x11142d482070be1 0x131c265848d07aa))) (q (q (w 0x29b40b8820b04de 0x171c200813d032e 0x1ed427a871700de 0x115c27b84db18aa) (w 0x111c3cf8417078a 0x115e3c08d5f0886 0x15ec2468ac30a0d 0x136c3da85a5098e)) (q (w 0xea41cf84f718aa 0x105c1e2840108ae 0x357c22184470f3e 0x28c2d143c58f02) (w 0x219c1b881050046 0x1c5c1a2806f110e 0xf642468545088a 0x4f43b684cb098e)))) (q (q (q (w 0x111c3cf84e30802 0x1e041e285210886 0x110e037859a882f 0xf1429b84170f69) (w 0x281220bca67078b 0x1c5c0ae845781ea 0x3a1e2c3c5082e 0x1c5a20bc48108de)) (q (w 0x24ba27ac0e911da 0xd420f45a386ae 0x1bd621080268be3 0x28aa497cc830f69) (w 0x29b443a82911326 0x1bc3df8d450946 0x1f1c241892890eb 0x5a40e4806f10ea))) (q (q (w 0x1eac09e86f50e62 0x357c1e28aa90e2e 0x10042f841698f02 0x12d45b645f1888e) (w 0x119c06b89fb0d2a 0x17c40b6841f08e6 0x2a9a0b6c4470802 0x111c0b680391af2)) (q (w 0x100427a81690f3e 0x2a9a0b4c3c50f02 0x320a0b6c0390802 0x10fa27ac7b5192e) (w 0x10fe1bf83830982 0x11142f8c35b1959 0xe0c2e4892f0982 0x111c4d6834306fe))))))) (q (q (q (q (q (q (w 0x1eac200813d02da 0x2e9a0b6c0390652 0x11041ad8695015a 0x5b420d80390802) (w 0xca43d5813d09ea 0x1e046af83c502d2 0x5b627a87aa815b 0x2b601c85c90159)) (q (w 0x3541a1c8030d29 0x94c15282370dbe 0xd0a06ac0b904aa 0x35439880d704ae) (w 0x1e040b4813d006a 0x1e040568401083e 0x95422b819e81ab 0xd405c813d19da))) (q (q (w 0x2db20cfc78102d2 0x404246869501d2 0x308439884c701ce 0x1b7c4fd819f0e92) (w 0x2e401a848308fe 0x11d4236841f0f3e 0x100409e80d50f8e 0xd63c083c5015a)) (q (w 0x1f1a056c5f10ea9 0x250c14c86df0906 0x27ea06ac749049e 0x11bc28f81c70b2a) (w 0x1b7c2e382450902 0x1cc46588b4704ce 0x10dc22b815902aa 0x2b20cfc18101d2)))) (q (q (q (w 0x2b60cf839102aa 0x19145cb83630995 0x8fc398825318a6 0x2504199876d046e) (w 0x2e34222419f89ba 0x5c4286834506c6 0x634200819f04d6 0x26b43d5813d09ba)) (q (w 0x99c1b38ba2846f 0x554658819f020a 0x137411b80e908ae 0x4f405687b502da) (w 0x1eac223879f031a 0xdb426540ad935a 0xd8c24984c8833f 0x2f34311850d0cee))) (q (q (w 0x67c08381050146 0x2bb44a0832d0666 0x1ed40b684dd15c6 0x5b63d5876d0f7e) (w 0xd9c1b18b8d0b35 0x1afc2798966846f 0x1e7c1b983d507be 0x6340b6855f033e)) (q (w 0x2b43a48237027a 0x26b401a84470f3e 0x10046af83c502d2 0x115c659419f8f02) (w 0x67c276423782b2 0x1cc406a85b909d6 0x1d240b68181046e 0x1e7c0c6813d015a))))) (q (q (q (q (w 0x26b43d58035088e 0x1e046af83c502d2 0x75c0e88300806b 0x201c0bf8694815b) (w 0x1374609810481ab 0x32c447987b5192e 0x6340ad81530f56 0x1e446bf80e90eda)) (q (w 0x146a0b4cd5f006a 0x2cc34a416d89be 0x2ed465880591782 0x2c408f40b382ae) (w 0x14404a40b18156 0x4a405886950096 0x224c0ec81e10d7e 0x1b7c059871702ce))) (q (q (w 0x14639880e91932 0x10e204accb10615 0x4a43cf86bf07ba 0x1443da8095025a) (w 0x1b7c3df816f02ce 0x4f414787c713ae 0x19da028c7311636 0x1f6c31184c9075e)) (q (w 0x1afc02f8b2307ba 0x4b409481050f3e 0x1e4458d876d0f7e 0x2c4230810e80bf) (w 0x6f40f0805f0faa 0x275c36f80e900a2 0x4f43c8828f0f8e 0x225c06380bd0172)))) (q (q (q (w 0x128a028c92b0e62 0x1e4414787c7027a 0x5a402882870e62 0x14601a87811abe) (w 0x1e4466282830f3d 0x1f1c39889d70dbe 0x17e09e8791051e 0x35204acd7f0f21)) (q (w 0x32c440a826d1172 0x17c04a815302b2 0xd46af878100a2 0x333c0748c1c80a3) (w 0x323c2dd85b909da 0x4f44d687910e62 0x325410b405f89c6 0x1934314865b01e6))) (q (q (w 0xc0417d81f10caa 0x8e412a80c7012b 0x1efc02f82990476 0xa3c3e3813d0eda) (w 0x358a02fc7490f22 0x1f1c2b1805f006a 0xd43c88781051e 0x236202fcd5f00a2)) (q (w 0x7d432a8629014e 0x65403282ff04ea 0x1db43df8b2b0336 0x24c2053c5bb027a) (w 0x15943448627051a 0x1e0414787c70f7e 0x1443a480350f22 0x2a2058c05f1abe)))))) (q (q (q (q (q (w 0x8340588399072e 0x1d2401a8791014e 0x29e6af853500a2 0x14d4053821114d9) (w 0x357c0288749027a 0x56c6a08730814f 0x17c3d580a70e2e 0x1e0414787c7027a)) (q (w 0x1443a480350f22 0x29fc36f405f9abe 0x29e143829f0e62 0x16d402f85f7160e) (w 0x1e443c0828f0f8e 0x357c0288749006a 0x4f448180a680bf 0x1d2402f828f0f8e))) (q (q (w 0x357c01a879100a2 0x1443a483010f02 0x2c629a8a6c814f 0x240c39880dd1219) (w 0xa3c3e3813d00be 0xd43c880510e92 0x2d6a059c7811abe 0x13744ac8c130696)) (q (w 0x23cc3d589ad0f6a 0x1cc43b6871702b6 0x1f1c09e805f1206 0x1443a48781051e) (w 0x3566af80350f22 0x1bc0cb8a6b0209 0x1cc411f80d50a6a 0x1f1c09e805f1206)))) (q (q (q (w 0x1443a48781051e 0xb4c6af80350f22 0x444028874905f6 0x1b9404a40b38166) (w 0x56c47987ab192e 0xb4c3b687bf031a 0x297204ac7c705f6 0x25438b80610de6)) (q (w 0x277c46c801b0176 0x1db43df80f110de 0x2cc36f87c7053e 0x17c4818731014e) (w 0x1f1c09e80510e92 0x1e0401a8791051e 0xec440040359abe 0xe145a084c713be))) (q (q (w 0xe5419c40518996 0x2562588b9a80bf 0x28942ee8c250be9 0x1a2c1ec83d70cee) (w 0x2ce61f82fe814f 0x29e50080a70995 0x324a06ac6650995 0x27e42db842708e6)) (q (w 0x15142d7410f8af6 0x1dac087411f8ad6 0x10ac38f85850e4e 0xfa42d585af0a42) (w 0xf0c1cf8c5a821f 0x119c62d416988ba 0x766104808c833f 0x786492883f0e3d))))) (q (q (q (q (w 0x1c8c3f9876b0fb5 0x1cbc4f08721089a 0x173c2a484968413 0x2784390872f0412) (w 0x150c16689748413 0x120c61985a116b2 0x826104872f0bca 0x71a11bc06f13b5)) (q (w 0xe8455c4207840e 0x2ae44f58c5a84af 0x1b1213ac48508e2 0x1c7c13a82cd846e) (w 0x1bf439782090f5a 0x11c462d42099182 0xc2e09486a484eb 0xce648e88c1092d))) (q (q (w 0xd0e39784210f5a 0x1b144be891d1129 0xd8c4f0871e86c7 0x2a9a1b1c3430e42) (w 0x127c39840e181c2 0x157c26d84e88707 0xf1629e85a50a26 0x9d62c3848504e9)) (q (w 0x7fc44a8ca70789 0x1bc224871f0e4a 0x9d44aa88c10dfa 0x1cbc1a1872106c6) (w 0x1cbc1b18275165e 0xd8c161898083ff 0xd8c39784830e5e 0x88c5c88c5a84eb)))) (q (q (q (w 0x242c24286a508e2 0x26042a18287056e 0xd8c46086fd0892 0x1c6439783430e42) (w 0x88e5d58d0904ea 0x27b41be8cb9020d 0x22341eb83d9069e 0x1c7c44a806f152a)) (q (w 0x1c84394871b0892 0x1c9c10487310686 0x1c9446086fd03fe 0x6820ffc5d30446) (w 0x247c3d641a187c6 0x7fc391872f081a 0x824492871e8413 0x1c920ffc1ff0e46))) (q (q (w 0x247c390854303c2 0x15ec4fc41e18ba2 0x88e48c87268413 0x16bc2d681e7040d) (w 0x11cc0cf420784f2 0x9d62238961033f 0x26fc56d81211125 0x1a9437e80290e5e)) (q (w 0x169215bc275025e 0x176c15b857b10fa 0x119c0d084750e5e 0x189c3bd89be856f) (w 0x313c1cc868912a2 0x283415385b707ee 0x22f420885f5082a 0x1ca438d86c510f2)))))))) (q (q (q (q (q (q (q (w 0x82c42942c38bb6 0x9cc0eb8311140e 0xbd42fc85f5050e 0x176c39489bf05a6) (w 0xd0e37e806f0a56 0x169c5038271145d 0x17e42fa855f03ae 0x4b41a1857b0afe)) (q (w 0xbd439482c30222 0x138c37e852b0bb6 0x88c39082b70e3e 0xade0f0872d0e4e) (w 0xf8c1588d2d0b5d 0xadc39787eb169a 0xa1c2fc42b789c6 0x6ba161c72f0bb6))) (q (q (w 0x4bc09686a510f2 0xd8e2af810c8687 0xb4c4df857b0b4e 0xf1629583430622) (w 0x6842698b871761 0x21f42d7441b888e 0xf1438f82750836 0x1cbc2ed87250586)) (q (w 0xadc11187210052 0x78439687270dfa 0xc241228d10856f 0x91444242c3860e) (w 0x8841158a2f1962 0x13404c42b7856e 0x1bac136818b00a6 0x71c1e6859f03ca)))) (q (q (q (w 0x185c30a85d30ba2 0x22142e18245048e 0x33a4189830d0382 0xc1e1758927046a) (w 0x30b459084350e41 0x31bc30a85d30b86 0x1c9415782bf0b1a 0xbac4938727123a)) (q (w 0xc4c1868133078b 0x7fc2f9830705d6 0x106e1768adc879b 0x174439685490fb1) (w 0xc4220fc7210e5a 0x14f412b4439855e 0x95e2c28aaf128e 0x95c2e183c51a21))) (q (q (w 0x25bc18643c585d6 0x163415788850883 0x63417583c50c2a 0x95e396841f04ae) (w 0x337c2a4888b1499 0x1cb412b86fd0462 0xf16593872484af 0x1c7c12b86c519be)) (q (w 0xb32230c72d13c2 0x1c7c23086fd04ae 0x322212bc72d13c2 0x1c8438f872d123a) (w 0x8641e6425784ae 0x95c22685d11182 0x95e39685d30e5a 0x107a166c5d30e59))))) (q (q (q (q (w 0xb3639682cd0892 0x216212bc2570705 0x131436283df0616 0x1c7c66386fd046e) (w 0x1c8a12bc257059a 0x95e396825703c2 0x87e4ad821f1599 0xa042e584650405)) (q (w 0x2b6c4b984268407 0x218439882818956 0x38c397852107ea 0x346c295872709be) (w 0xb3612b818d0856 0x123425b84c70e45 0x1cc416687210617 0xe0e5008676859b))) (q (q (w 0x131c26583b10926 0x152a1e6c7290e36 0x77e2d783a303be 0x1c8c1a183e90622) (w 0x316c1c98573079a 0x18642df85eb0b16 0xbac1668c6f18a2 0x95c2e6818d0e62)) (q (w 0x8ac1668aa08687 0x31aa1a1c7310686 0x1cc41a18585059a 0x26fc0908ada859b) (w 0x8844dd8d2c8687 0x2de12480b68443 0x3152124c47318b5 0x32a21d1cd4f0ad6)))) (q (q (q (w 0x3d426f81831a7e 0x14840c18d3f0dd2 0x34c426f85350dfa 0x2e1c1af4183939a) (w 0xf440ec43cd880e 0x19c031862283b3 0x101e43d872287a3 0x107e61c805b06b9)) (q (w 0x11ac43c806b1265 0x101c1f786a50342 0x2dda230c71f0e42 0x11840d08b9b01d2) (w 0x101c26a83ef0d4a 0x119c0d0416982d2 0xcac20a416982d2 0x11863f187de880f))) (q (q (w 0x5a643d81690e45 0x119622484010879 0xe7c1c483c1090e 0x1ca443c8920890f) (w 0x130624f8a9e892f 0x19a2269c9f71081 0x12f441644f3846a 0x1fbc59944f58b16)) (q (w 0x6d2289cb37021a 0x160430441b58a6e 0x160602281048a7b 0x2b6a24dc49b1011) (w 0x1f9c13985f519a6 0x21a2cac5db0fa2 0x252c207408783ca 0x3d4135440f8192)))))) (q (q (q (q (q (w 0x8d4395459f848e 0x17c624988008b9f 0x15e206dc0db1a95 0x2ac19141e983d2) (w 0x11962328b6f0272 0x238439184b50491 0x223c391424988ba 0xcfc2e489708cd3)) (q (w 0x9262008249196a 0x2544400877b0c0d 0x92439284dd0ac2 0x1cbc2ed87290e36) (w 0x2784396818308ea 0x8c41618a2e8493 0x2b6c2bd82750b56 0x22242af8249094a))) (q (q (w 0x272414982a70e32 0x1b1423a872f0fce 0x10042d18727075a 0x5a423b846718b6) (w 0x9262008b610cd2 0x11cc3018401087d 0xb0e14f875c84eb 0x9d612488e504e9)) (q (w 0x2e408080e91209 0x316a21fc8e10492 0x25c2258c4b1096a 0x92405c810101d2) (w 0x9d421f87230962 0x92422386688493 0x9d60e682fe8493 0xbfc18082d917ed)))) (q (q (q (w 0x2784396443f93be 0x1a2638d8bea8cd3 0x137431b89410269 0xcc1d383408c6f) (w 0xe9e06385ec8067 0x34ea288c3af0a21 0x68c0edc27903b6 0x1474585826e8bdb)) (q (w 0x1a2e29f81810fc2 0x17a372c0c30d9d 0x7542738c4f15de 0x140450144e7804a) (w 0x3ac07787b88dd7 0xc0408282110de7 0x3ac5f546f585f6 0xb6416a86268e57))) (q (q (w 0x1da4147874a8f5b 0x8fc13c825a8f73 0x9e405a87ce84f3 0x2ac3e740b5815e) (w 0x172c13d827f101a 0x2ae11f84df016a 0x2d639b829f0d99 0x137c0c38b17038d)) (q (w 0x8fc68642798156 0x79c12f47d584f2 0x34043edc16109f2 0x137c05582790faa) (w 0xe944ca40ab847e 0x102c4d1427982ca 0x15b41c4825f038e 0x59427c835d074a))))) (q (q (q (q (w 0x15a4672440b8016 0x8fc26f827909be 0x1fae40f87468fab 0xf6c0c4840b0645) (w 0x8fc26f85190a2e 0x102e2c283db8156 0x137c0b083a50fb5 0x62466147db847e)) (q (w 0x32fa3f7c23f09be 0x1a6434a86850bb6 0xf6c2bd80ab0fde 0x137c13c840b0faa) (w 0x217c0094279847e 0x9fc2e584031a9e 0x14541ae805904de 0x2a3458b81c7047e))) (q (q (w 0x9fe2c3827909be 0x137c0b28325114d 0x23ac19043db8312 0x238c12d440b89f6) (w 0x172c13d83db01d2 0x6242058165064a 0x8fc055827f0a36 0x137c5468b17038e)) (q (w 0x594205427f84f2 0x146428b81890646 0x9fc13c80ab09be 0x17444a4876684f3) (w 0xc8c4c5817100de 0x4f40ad81650cf2 0x9fe26f80ab0816 0x30aa1edc06f16a9)))) (q (q (q (w 0x161c007440b86b6 0x291a28ac321067a 0x17443b386790a6a 0x145427d813d02ca) (w 0x61c3ed81c7104a 0x146c5da851702e2 0x102c13f80ab047e 0x341a28ac4df04f2)) (q (w 0x13ec19e800f104a 0x8fc3ed832302ca 0x137c205827f0156 0x14dc13c851506ae) (w 0x32c445c88ac8157 0x9fe07b898c84f3 0x8fc46587591361 0x1f5614f88bc8a2b))) (q (q (w 0x1f6e38280e30e0d 0x1c823f7cd4f09ed 0x1e3240ac71f0856 0x31c2412c77d01c6) (w 0x200241fc46708e6 0xbec2fd81f1072e 0x17ee51189df0602 0x98a420c27319a1)) (q (w 0x29d43114263825e 0x164e2c986fe90a7 0x290c4c281fd10d1 0x32ac1fc8c1683fb) (w 0x19c31d86410c3a 0x155c49b485980c6 0x10522abc80301ea 0x5dc287440f881e))))))) (q (q (q (q (q (q (w 0x16c45b4861a90bf 0x7442fb461b8bb2 0xdba17cc29d05f2 0x19841d985650666) (w 0xe5c4ab48758aa2 0x3134311487b9112 0xff440088750766 0x2b6c216842707f6)) (q (w 0x195c3288bc90d1e 0x7e456d44278caa 0x11cc3a848758fa2 0x11d469b488588ce) (w 0x229e23a8d809117 0x36a1b0c05906c1 0xae46b540db81ba 0x20662f58818915b))) (q (q (w 0x224213cc2e904f1 0x14b445b48918a5e 0x81e0ed82068a5b 0x121a230c4bd08c1) (w 0x153c42044878786 0x22de2a88a349083 0x34723d7c32f0f5d 0x16c2fe48e5817a)) (q (w 0x17f60378c1280b7 0x1bd2377ca090ddd 0x148c4a046f580de 0x17ee50485fa91d7) (w 0x1eca31bc5230c6d 0x32c39748f38a52 0x128c2af8b8e920b 0x242e14c832918ea)))) (q (q (q (w 0x30e2486ccb11781 0x54009800f0646 0x17ac6b0492993f6 0x24c629587b2925f) (w 0x56c35488d309fd 0xa1c2af8c0c91a7 0xdf2469cc9d11a6 0x3b4089823d1862)) (q (w 0x15ec5e1493381e6 0x21a40fd85189283 0x14bc51441fb8b7e 0x218c1f183e91252) (w 0x180c2908585125e 0xd0401781ac9253 0x31b40ab85af07d2 0x1bdc1b282270ada))) (q (q (w 0x34c21a0c5211252 0xc041438299193a 0x47c10582310e7e 0xd943d98c6307d2) (w 0x16c68f411f8dee 0x47a02dc5850d16 0x12e4259805b0a52 0x38c2108c6f102e)) (q (w 0x16e206842b0682 0x153208fc5290da9 0x14d438a49298842 0x14d405586fc9293) (w 0x137c290828092ab 0x10ac1fa80e31292 0x10ac4948d211252 0x128429e428180b6))))) (q (q (q (q (w 0x1f92250c69706fa 0x1e8c3ab84a11972 0x1ae41fa8a690a5e 0x26b407189cf0bb6) (w 0x128602d85010856 0x12841a68bc515d1 0xa0421584211a3e 0x33144d7873e8503)) (q (w 0x234c6988bef0daa 0xfd429083650dee 0x16c66d80e311e6 0x16e140842b0a52) (w 0x1e14140c0e30ee9 0x14f60e584ea8943 0x71600880f50389 0x1d1439b805b0e71))) (q (q (w 0x234e17583bc8d73 0x2daa3f4c2a50fd1 0x150c5b94929896e 0x38c147877692af) (w 0x256e1e8865092b3 0x2b6a4b3c3b513e9 0x9ba1d9c3b30762 0xa3c382496f81ee)) (q (w 0x7e428749738e2a 0x17c1b841f983ea 0x230438a405f86e6 0x26362998c0692fb) (w 0x2c51e80f90a29 0x314589825b001a 0x2c540ff823f0172 0x1e3c4be818d0f52)))) (q (q (q (w 0x2e226877f0896 0x7fc00580ab19b1 0x1dfc225878f07ea 0x3c45df400b889a) (w 0x112c3c787b3001b 0x3184598844d0efe 0x1dfc1fa800b0196 0x174c225844d0f1e)) (q (w 0x2c02d87c28017 0x112c263879c8897 0x4141b58ae8889b 0x123c60d842b0226) (w 0x1f94064844d092a 0x1e741fa87690f76 0x704441436b8896 0x11364958b128897))) (q (q (w 0x1982227c421089d 0xfe418c448f893a 0x1f9620a841107ee 0x19da441c5370f51) (w 0x148c522497d893a 0x98409e87ae9347 0x1c8405c85330576 0x1ce406286cf0196)) (q (w 0x8fc2268514935b 0x32e2226c4e3031a 0x19f40d78105008a 0x289437183af06fa) (w 0xcbc29983db147e 0xbd422649b180de 0x41c05c8bf90e42 0x113643f89ad00de)))))) (q (q (q (q (q (w 0x1c6c394868908b5 0x8c1c284cb0762 0x1004222834507b6 0x131c24688870146) (w 0x116e396871f01d2 0x112455c8a3316c1 0x924398845b0272 0x4e6074871f0802)) (q (w 0x116e0808b4b020d 0x1a262b18acf1819 0x26c04f804903b1 0x27261758a52935b) (w 0x185c2ec897b0bf1 0xf7c352823505d6 0x132c124873111c2 0x27ae4708c4692f7))) (q (q (w 0x25ec39782490e62 0xf446ad837292f7 0x160c34886930cbe 0x68443181fc8d27) (w 0x7f62c2892f0c32 0x30fa059ca010165 0x24cc21449f59402 0x10a62d985dd0bbe)) (q (w 0x1cb4438891f0e41 0x1b8c1d783828bbf 0x1ca44488af1144a 0x177e2ef806f0e36) (w 0x111c3988873133d 0x1c82499c2490802 0x267e037893310de 0xaa619682a906e9)))) (q (q (q (w 0x177e2ef899f0e3d 0x297a4fdc0f10859 0x13940bc49ff868e 0x10a432485bd15a6) (w 0x1ca4314823d166a 0x27fc1548d550e36 0x14cc03785df0e46 0x136c5fe8196847b)) (q (w 0x51e2998c0f028e 0x3b421284230479 0xd141a6814711da 0x3554393858500de) (w 0x1c8a076c5df0e46 0x1ca44fd8bed133e 0x223419688150e36 0x183442984210a66))) (q (q (w 0x51e299871b1356 0x1f6211ec22d1941 0x127440042a99182 0x2f7c1e38556865b) (w 0xf1e40186e9126e 0x108e2008465154d 0x1f24212ca010ca1 0x19a4053871e8853)) (q (w 0x1c6c3948b850dfa 0x1c640ff81e10e46 0x1c82232c5cd04ae 0x11945c286fd10e2) (w 0x155e1ea886288cb 0x412053c0a70df9 0x230405345bd87a2 0x784391871b0e52))))) (q (q (q (q (w 0x1c7c2e682570e32 0x119415487210892 0x159456940a783fe 0x17e20f0c68f06fa) (w 0x7fe2ed88891082 0x1f8212bc53514ad 0x1bb40c0853f1282 0x1f643f9872f0302)) (q (w 0x208c27442a98e62 0x20ac5e5820b07aa 0x2f8c21b83c688cb 0x119438c823117a2) (w 0x136c1a289cd112a 0x1c7c28c88110fc2 0x604053872d0492 0x1d521e3c4e30a7e))) (q (q (w 0x2f8c37480f706b6 0x14fc0c082310b3e 0x13045a6872288cb 0x161c16e89bf0e5e) (w 0x119438c83c70af6 0x91c452826e878f 0x1ba40e3840901ea 0x1cba260c15d02ae)) (q (w 0x15ec26086f1175a 0x137c5e98b7d0b12 0x119438c83c70e4a 0xaa439081810a7e) (w 0x3140ff43c78e62 0x2b6c16e8a7705c2 0x1c920ffc2490e3e 0x7fc4df44659a2e)))) (q (q (q (w 0x15ec12484650e5e 0x7fe39882a90e42 0x1cbc32183b303c1 0xcac19886f102a2) (w 0x95c1b8813d0396 0x5c41a281970332 0x1bc29b85190a2e 0x1c9426f81ff12aa)) (q (w 0x92438f871b0e52 0x1cb439882a90e42 0x7fe05383c70dfa 0x19dc338858106a9) (w 0x22344fb83af153a 0x14c444a8a9500de 0xf1c37e81ff09c6 0xaa439082490e3e))) (q (q (w 0x1cc4280871b0e52 0x274c0ffc0a70e5a 0x17408242a98302 0xaa44e8833181d2) (w 0x16dc1c542a983fe 0x41c60b806710b2 0x267c028872286ab 0x51c0a080ed0366)) (q (w 0x205438d872900de 0x1cb4562872f0a62 0x1f62028c721014e 0x2112076c7210552) (w 0x23b20a3c1c710d2 0x103449987230272 0x7fa09cc6fd00de 0x3b40ff830b14a6))))))))) (q (q (q (q (q (q (q (q (w 0x14dc028872481db 0x2d9c352405183fa 0x316c2b9810f045a 0x1c8449780510972) (w 0x1c7c09c872119ba 0xcb426340518dfa 0x43e4f489df01aa 0x1cbc2b881690b55)) (q (w 0x82c1068585021e 0x72438d872905fe 0xbac38c80510dfa 0xaa407682d3102e) (w 0x26c4392410f83fe 0x7f441685370e5e 0x1bf438d87290b0a 0x14402d8721096e))) (q (q (w 0x1cb440b82eb0e32 0xaa407682d3014e 0x146087872303fe 0x3b639784f51699) (w 0x13744ce88eb17ad 0x16fc5d9872519de 0x186430b86fd0af6 0x1ca416989f505b2)) (q (w 0x1c9c63781c90e36 0x43e053872d00a2 0x7aa09ccb050c6d 0x15b463681570066) (w 0x5a610686508067 0x1c9401986fd1402 0xbec10582870272 0x277c4f8810f05fe)))) (q (q (q (w 0x144393871b0e52 0x724053872d081a 0x125a019c0ed18de 0x11f41d68879080e) (w 0x157c65b40ed969a 0x1c9450088890dfa 0x283c2bd81390ca2 0x1cbc2ed89bf13be)) (q (w 0x1d744f881cd01da 0x1cc416e882b0416 0x1c9c38d87290066 0xce053872d00a2) (w 0x182c0e685e112a1 0x20ac3ae860913fa 0x1cc41c982dd0e36 0xcc24684b70962))) (q (q (w 0x32e2019c0510e4e 0xf44083810501de 0x3b64f8837d0cee 0xe144f4871b0e52) (w 0xcc391810f95d6 0x7cc3b085f48067 0x2b8c17f856503de 0x277c511880105b2)) (q (w 0x337209cc6610d1a 0x1cb4019872100b6 0x2bac0764033814e 0x1c82076c9e9070a) (w 0x924562872f135e 0xcc053872d0e3e 0x7f62fd84ca8367 0x13d461941ff853e))))) (q (q (q (q (w 0xf5c24981390e5e 0x1ca439084cb07b2 0x14a40d987310e36 0x1c8c053872d098e) (w 0x14439380330e3e 0x14439387231aaa 0x1dac0c887208553 0x7cc287430b868a)) (q (w 0x285c5d0432d83de 0x4e21e3c52909ba 0x159457a8ad30762 0x195c34b83c70d1e) (w 0x1bbc33589df1446 0x3c448d43c78a52 0xddc1bc8583095e 0x195c3438697078e))) (q (q (w 0x277c261871b0e52 0x29c39685291446 0x7e419682fe878f 0x1cb429483c703f3) (w 0x1c9c23a872f014e 0x6cc154848d0616 0xc2e02880330e3e 0xeb404480a50249)) (q (w 0xd7c5bb806307a2 0x288c37786550c62 0x40408289df03f2 0x3a423a83450e5e) (w 0x111c25b8929087a 0x1c6c39481831822 0xcc38f80510e4e 0xc2c15481b30e62)))) (q (q (q (w 0x1c9a092c0a70e5a 0x1c8418580511a66 0x6c5b84125824a 0xfcc66b4183885a) (w 0x100402887270e42 0xce019871f024a 0x5c45d281bf0e61 0x34c44b4895301d2)) (q (w 0x2b1439780510e4e 0x1c64053872d0842 0x1c7a092c4990066 0x494390897b021e) (w 0x34c2087c0330e32 0x496053872d00a2 0x1a2416f84271111 0x27e40fb8ae512ee))) (q (q (w 0x2ca20d9c81d09ba 0x5c40d9873105d6 0x13744fc881d0af6 0x1ca42a2876b0e4a) (w 0x1cbc02887270e36 0x43c39181250052 0x9f20d9c0330e32 0x79c2fb8aa10b66)) (q (w 0xa1c2d780f10abe 0x1cc440c8a4d0342 0x14411881b30446 0xcc38c80290e5e) (w 0x6863ec810f0e46 0x3143fe85cf0451 0x17d42ca82870abe 0x1ca456d857b0bf2)))))) (q (q (q (q (q (w 0x1c8c014872f0bb6 0x92438f80330e32 0x6ce08781a10e42 0x2a14332832b0151) (w 0x1ff437e854b09c6 0x17e42fa828703ae 0x1ca40d984ad094a 0x49402885db0e36)) (q (w 0x1c6439180290e5e 0x92438f80a70066 0x29e08781a10e42 0x4bc43c8c010d49) (w 0xcc38c80a7025a 0x92438f810f0e46 0x22aa053c1a10e42 0x17e42fa82870abe))) (q (q (w 0x176c02882b70462 0x43c39180290e5e 0x14605380330e32 0x1a845d983c50d89) (w 0xcc38c82cd0dfa 0x29c0cf871e814f 0x16fc30c8c6f0b16 0x1cc4175893f096e)) (q (w 0x1c8c0d0872100a2 0xce0198719021e 0x66a028c1f90c4d 0x104a00fc01f004a) (w 0xf2c02a40a79296 0x43e25c895e80ab 0xf8c30c81db0b55 0x11e454984b90b16)))) (q (q (q (w 0x17942b4897508d2 0x67e1878032824b 0x2a4a0d0c8b90065 0xca0d9c46908f2) (w 0x12e454941bf857a 0x11343b842238966 0x29c44038a728493 0x25944b4427d9172)) (q (w 0x22b4658826d01d2 0x1ecc210823f12da 0x22b448642a9851e 0x5fc13e42b7847e) (w 0xa3c15b82a902f6 0x22e4647880c84fb 0xade533826c8553 0x2e412e813d148d))) (q (q (w 0xba411f82b702e2 0xaa615487151292 0x236215bc0d714e5 0x247458942a98552) (w 0xadc210823f1256 0x6163e18999030a 0x9e43d9881d0f51 0x332415b89b90312)) (q (w 0x30620c2c171030a 0x61469288cb0172 0x8fc38a82a901e2 0xe449a879c830b) (w 0xadc0db825d004e 0x1e3c11f80f7146e 0x2c34223879c8073 0x333c13c82b7004e))))) (q (q (q (q (w 0xe43e789b304d6 0x8fc0c2878f0802 0x14dc58b40398e2a 0xa3c140418589be) (w 0x9ee13d81c68503 0x1f4430383bb1509 0xaf625e89f28553 0x1dfa166c2cf0065)) (q (w 0x2c4a167c78f06d6 0x15c49580f901ae 0x20ba07cc23f1366 0x282a185c91d085e) (w 0xa9447a430f8522 0x1274490435f8fd2 0xf1606584c701aa 0x35a21e3c4b718dd))) (q (q (w 0x32c43e7826d0896 0x109e2208d10880f 0x1b3c35780c5035d 0x1892220c7710e0e) (w 0x187c019444b8196 0x157c1948b8e88cb 0x1b3c02d86cc892f 0x2a4c02d8a62895f)) (q (w 0x13064ae80328963 0x136026804b04d9 0x13a63c3805b0eed 0x22f2287c82f0065) (w 0x2a3c019454b854a 0x16060ea82548acb 0xe22cac2a3181a 0xe63c782cf04fa)))) (q (q (q (w 0xc341de89471675 0x1e1a2efc96d04fb 0x29543c1462792b2 0x199614087848c93) (w 0x355a334c2890fb9 0x19c631487c918f2 0x1e72343c5b5160d 0x1a1c127468d8016)) (q (w 0xd5c23046a18532 0xa7432b44618b22 0x1a1e34382508d4b 0x1f6c3c28bf90ee1) (w 0x1cf45fc87368d8b 0x1bb65fc86d28dd3 0xca37ecbf90f51 0x30c36e4027804e))) (q (q (w 0x1c6e5fc87728e33 0x1e1238fc9a70ee1 0x11ac007472197f2 0x2fe43c0472388f6) (w 0x2fe43bf47258f56 0x117e22f8a808e4f 0x1ca62c383570a39 0x9a1dbc3b7116d)) (q (w 0x3644f2472d915e 0x79c2bc472f8d9a 0x1cc64ee80328af3 0xc923aac32f0e09) (w 0x31ec38a476b801e 0x1e123eec6ff0fb3 0x4c3b542498492 0x41405e83d08ed7))))))) (q (q (q (q (q (q (w 0x1fa623b86c68fc3 0x1ff61518cbb0bed 0x200e35188d11a09 0x2c8240ac8d10209) (w 0x82417586150b86 0x826493870d09ba 0xcc18380cb0451 0x1c1c4f0830b0e0a)) (q (w 0x1c2c290859d0412 0xaec01942098a86 0x82610485d08453 0x3b215dc0cb0829) (w 0xac2183c70f0e02 0x234443742b187ce 0x1c5c44787088617 0x167649282098412))) (q (q (w 0x1b0a40ec91f0411 0x20743838c91198a 0x8262ce87050412 0x16760b082b904b1) (w 0x184c2d585d910f9 0x1a8c15f84f2903b 0x131c1ef848d18de 0xca411c2eb0996)) (q (w 0x27ac38a835f1522 0xca411c8230d86 0xa0c38348419192 0x208e4118716908b) (w 0x214e03380c70205 0x20fa43ec48d13f5 0x208c38482eb16a2 0x20bc23248958e2e)))) (q (q (q (w 0x16c38384b700d6 0x1c5c10487130e0a 0x11964118709112a 0x7742df81df18e1) (w 0x24fc5a88a530622 0x2a84115881905d6 0x16c38384b707de 0x82438988950e0a)) (q (w 0x1c5c4118709025e 0x347a0eec4650d46 0x350a0efc6f7036a 0xc4617d82ff065a) (w 0x1c1a196c88f03b9 0x262232c7050856 0x286c0558075138e 0x7b401980db011a))) (q (q (w 0x82c14387d90532 0x288c21f85fb1002 0x1614416871513be 0x1c5c382835706b6) (w 0x223c07684930e0e 0xf5c1ec848d0506 0x200c26584c707aa 0x1bfc1a2870f0e02)) (q (w 0xf6409c40db865a 0x2bac06d870d0996 0xcb437f87010e1e 0x3b42418704887f) (w 0x278a2fdc7010e1e 0xe14330831105a6 0x10fc38a85fb0d86 0x36c386848d0926))))) (q (q (q (q (w 0x223c38b834515d6 0x1c04387832d0dfe 0x150c0f440db898e 0x8f42d685ab0132) (w 0x1c34493871283d3 0x37606e80328623 0x185221fc8d90e0d 0x1bfa2fdc58d1702)) (q (w 0x1c1410487d9915e 0x2c141df838a9007 0x1374575838b944a 0x1c3c38087550a4a) (w 0x1c1440189270e1a 0x1c544f08c850726 0x60e55181829007 0x2022411c1c91381))) (q (q (w 0x200c4224495892a 0x10fe05c843e9007 0x123422283f30821 0x26640c5894d098e) (w 0x2e4493823f1496 0x82438288b1087e 0x10fc2e9844901d2 0x10fe05c81010e2a)) (q (w 0x10d411f88cb18dd 0x82444787171162 0x82445885d30a2a 0x82621f87150e0a) (w 0xf361c484bb0799 0x108e2248bab0845 0x121c40a890703d1 0xf2c1e480e90986)))) (q (q (q (w 0x10043ef8423005e 0xf346388663097a 0x10fc10484491aca 0x1c5a017c9271006) (w 0xbe01781e9911e 0x2112104c2430065 0xa3c3bc402f805e 0x30c6a642438f76)) (q (w 0x2c1c0e58c768847 0x10d614a80ad0602 0xca162c2c50065 0x964019415382a6) (w 0x97612e803284b3 0xca21fc7cd0065 0x96c01944878f9e 0xab6156803284b7))) (q (q (w 0xca15cc2b90065 0x984019425f84be 0x36606c803284c3 0xca069c0d30065) (w 0x37c01940d781ae 0x5660ac803281bf 0xca11fc23f0065 0x56c01942418482)) (q (w 0x5860b0803282b7 0x59a0b2c1650065 0x92c0b741678496 0xb26164803282df) (w 0xca163c2c70065 0x228401946639026 0x1f3e45d80328f9b 0xca3efc8510065)))))) (q (q (q (q (q (w 0x20e401942b38566 0x204e4d980329007 0xca40ac8cb0065 0xad4019482f921e) (w 0x20e64cb8032856b 0xca422c94f0065 0x265401948519332 0x22864c38032912b)) (q (w 0xca0e0c24b0381 0x2904019489d913a 0x22ae5248032914b 0xca458ca970065) (w 0x203401948b99472 0x39e0738032901b 0xca217c42f0065 0x2b7c01948bb947a))) (q (q (w 0x232e56580329193 0xca468cb1f0065 0x18b401948f5967e 0x1aa635480328c5b) (w 0xca483caff0065 0x2514019490d9566 0x24864cd8032921f 0xca499cccf0065)) (q (w 0x92c43c493799aa 0x2506659803290f3 0x315a4a2cc9d0065 0x201401949498496) (w 0x252e68a8032900b 0xca4a6c9910065 0x92c3f948ad915a 0x253e57e80328fe7)))) (q (q (q (w 0xca4a9cce70065 0x92c687419d833a 0x201e403803292ab 0xca070c24b01c1) (w 0x28c4019405780ae 0x2ae055803292b3 0x241213cc2790065 0x1454019424b8496)) (q (w 0x241658b80328a2b 0xca0dbc1b70065 0x2b04019495d9496 0xe601c803292bf) (w 0xca15bc2b70065 0x3e4019472f8e5e 0x6160c2803281f3 0xca4b2cac90065))) (q (q (w 0x249c3bb40338b3a 0xa1c45e459d8efa 0x12bc3b880c512f7 0x261e01482cf025a) (w 0x25144c8c9070f09 0x1dc45f7812f0882 0xa4167812d095e 0x259c1b94441930e)) (q (w 0x33d412a49678766 0x33142574987819e 0xb3c22084c117de 0x17a220c7710052) (w 0x1b9447b49958a0a 0x23de3c786cf054a 0x1e124cbccc50052 0x14bc3c387070a9a))))) (q (q (q (q (w 0x2cb22a6c5290a6a 0x2ddc658813d01d2 0x221c05c881504ba 0x6724ccc06b047e) (w 0x266438388ad1962 0x8fc260812f0d5e 0x14720cec54d132e 0x16442df85c5011e)) (q (w 0x23e1ab84bd08c6 0x153628c83a11901 0x16462ce80e30f0d 0x1a922cec8a109f5) (w 0x12d444245c5851a 0x14f60e8853c8d4b 0x22862f584bb0c25 0x4c21b5c0e306d5))) (q (q (w 0x16ac26c823d0e46 0xd5c08b857307d2 0x6f42df851f086e 0xf1c4c2861904ca) (w 0x1a0c25b8585125e 0x9a0dec0f501ee 0x119c08b43578156 0x100422385a308e6)) (q (w 0x147e662879a886f 0x1e422d1c13f1869 0x26243c747238eba 0x66a456c299052e) (w 0x11f43c7419b80c2 0x265e14b82990d9e 0x266647381db0b4d 0x22fa4cdc6e71301)))) (q (q (q (w 0x1e0a485c2991216 0xef4213499d911e 0x26ec15788f6877b 0x1614487842711ef) (w 0x216c357442785d6 0x109c4708618921f 0x1e0a213c78305d6 0x6742138b4911c2)) (q (w 0x203a213c73905d6 0x24dc47b858d05a2 0x1ce4175842711a6 0xabc3728886884f) (w 0x1b96383858d0342 0x25b40b8887701f1 0xc3437286150b86 0x174410c878505d6))) (q (q (w 0x247446087070492 0x3e639c84270f1a 0x122c64085690fdd 0x109e23a86488433) (w 0x862245c8170c29 0x1daa10cc48308da 0x1d7a201c4050806 0xa64343440580b2)) (q (w 0x116c53a8cfe8d0f 0x63c5cc825288b7 0xd4c46e885e831f 0x1b961b5897286a7) (w 0x7442fb85b31601 0x7444ef865483a3 0xbec36c81f111d2 0x1c043878913053e)))))))) (q (q (q (q (q (q (w 0xc4a0e8c6e51546 0xb4c1858235025e 0x74437f81dd0fa2 0x1b0c37284c70e12) (w 0x77c1d18c7083a3 0x256a0efc6f71a3e 0x244c511810503e2 0x98c37f89df179e)) (q (w 0x1c3c5bb80bb0d46 0x111c23a87150e02 0x8d423b86c2846b 0x25c441f80e90202) (w 0x8d425a883e846b 0xd2c4f78352846b 0x15ec2c2870d0dee 0x123440f87170c32))) (q (q (w 0xbec16981f103a2 0x1c0436187dd1226 0x8d438386e5051e 0x245a0e8c4770dfe) (w 0x214c09a4263854e 0x98c36185650546 0xb7c1fe89fb069a 0x3c45fa84ab05c2)) (q (w 0x1b94380870f12ee 0x7440ee82350e0e 0x7440ee85db0bf2 0x4d611a87070dca) (w 0x74609a84c70e11 0x74211ac16104bd 0x74609a87090932 0x2f43868637029d)))) (q (q (q (w 0x240c1288a1d018e 0x18fc42a85b50bb2 0x1c3c2638651091a 0x7c416987170e02) (w 0x10d442382990602 0x98e0ee86ff0e12 0x77413189df0dfd 0xb8447d4263826a)) (q (w 0x98a185c37d0cae 0x1c3c185434d8fce 0x1c242ed8a590e02 0x27b41c282a3026a) (w 0x4d43848263069a 0xd3624f89fc8617 0xc2c09a870904c6 0x4d4196870884c7))) (q (q (w 0x7440ef87068617 0xf4c04588c883bf 0x12f41f3858b01b6 0x12042378c7103be) (w 0x98c11f81d10e0e 0x4d4384888f0e2e 0x4d4265870881b7 0x1c2406d86a307be)) (q (w 0x2ab40ff40db826a 0x1f742fc85dd0996 0xc2c37f80db0d86 0x17cc09a87090e02) (w 0x1c1c27a88a881b7 0x7a406d871503a2 0x1c4a06dc1350e12 0x2dfa09ac0db13c2))))) (q (q (q (q (w 0x247449641d181b6 0x36c389802f0e0e 0x36e0e88709026a 0x4d619583d906dd) (w 0x8ba0e8c27505f5 0x12b41be41df819a 0x7bc3b041e9894a 0x1f5436141ff941e)) (q (w 0x1dea131c0db0e0a 0x31542ea870d0dee 0xaa42af84e30e1e 0x16dc1fb83290656) (w 0xa9c1498411082a 0x1bfc0ee85db0bf2 0x1c0438788b304c6 0x247438986c309c6))) (q (q (w 0x1c1467d80db0e0a 0x6d4383426381b6 0x1f9213ac71300b6 0x33ec0808107007a) (w 0xeb406d87050e1e 0x1c5423c846918e2 0x59412f426384c6 0x36c13a87048527)) (q (w 0x9d623d846b18e2 0x1c5c2ec85970c25 0xa1c15987e70bf2 0xaa60b083c6854f) (w 0x2e4468803b0fc9 0xc2e06d87050e1e 0x1954196c57f137d 0x3d422243538ab2)))) (q (q (q (w 0x32ac3f243a38812 0xd4c1d186790076 0xaa438b85db08b2 0x1c3c153826102ca) (w 0x16c38384b50e02 0x9d4386830b13be 0xeb417a87d90e26 0x1c5423d846b18e2)) (q (w 0xee06d870508fa 0x191426d8c7316ed 0x25c32682030d46 0x46c51181f90552) (w 0x1d433c82090c5a 0xf2c153826102ca 0xd141b0843106b2 0x1c3c26b84d50076))) (q (q (w 0x1bdc02d8707096a 0x9d4386830b13be 0xeb417a87d90e26 0x1c5423d846b18e2) (w 0x98c06d870508fa 0x59415382608077 0x1c143ec8bdf0cf2 0x2b5a03ac2f501b6)) (q (w 0xc2c01d807506b2 0x1c4c02d8707096a 0x11ec2358c71075a 0x98c23e87150fb2) (w 0xee06d870505ea 0x1c1c06d8c870e09 0xee01d89570076 0xefa03ac30b1019)))))) (q (q (q (q (q (w 0x940a783f70656 0x32c2258411082a 0x1c043878075012f 0x17e40eb828709c6) (w 0x1c140ee88890bb6 0xeb401d86ff01b6 0x11ec235871518e2 0x4e201dc26308fa)) (q (w 0x1c2203ac493093a 0x36c382803b060e 0x31d45fd88be8077 0x7c4425411b8532) (w 0x31c209cc2fb0602 0x80e27a848508e2 0x319c4044263805e 0x840a6863b0ca6))) (q (q (w 0x2bc420a87af053a 0x80c38a811b117e 0x98c3898d1f153a 0x1c3c30181dd0dfe) (w 0xec38587550e02 0x106208dc0db0e0a 0x10541be8021049a 0x15842b187af153a)) (q (w 0x22243f3849b1a3e 0x1c3c38a802f0e26 0xec38587550e02 0x18720eec0db0e0a) (w 0x4d431d83750082 0xfe4510814d13ee 0x20f40eb80418042 0x2a74421849b0f5e)))) (q (q (q (w 0x1eba09ac5f3082a 0x4d609a82038bae 0x210c24d84d31441 0x2a7438087030292) (w 0x36c382803b0e16 0x1054020883c8293 0x17cc54e88430936 0x52451387af03aa)) (q (w 0x1d543808d1f026a 0x36c382803b0e16 0x46c38b81dd0be6 0x36c3aa84ec8083) (w 0xec385852509ba 0x10438989270e1a 0x77416487cc8083 0x46e09e811b0e2e))) (q (q (w 0x46c06d82bb0e09 0x1c2c06d87550082 0x149418840418076 0x46e01d870b1a3e) (w 0x4d61ba83af1121 0x1c220a4c8590299 0xe2a0a6c04108f6 0x158427280cb075a)) (q (w 0x1ebc20a871518e2 0x53423e846b144e 0x1d5438287010e1e 0x1c2401d870b01b6) (w 0x1c4a020c11b0082 0x36c382805b190e 0x119208dc0410e0e 0x1c2401787131a3e))))) (q (q (q (q (w 0xec02087db0236 0x33ec382402f81b6 0x1c1443f802f01b6 0xbe01d870b01b6) (w 0xd5201dcbef120d 0x1e32020c553018a 0x11c44840db833a 0x2edc338411b807e)) (q (w 0x7762f68266829b 0xecc2be84a70771 0x9d64a2802e84c7 0xa9e2638aeb0be1) (w 0x1e42086c5250219 0x146a071c78101c6 0x922154c51919e6 0xbc2e88543124a))) (q (q (w 0x1bc4d042bb9182 0x150c01386c5060f 0xc2e0c682bb0f06 0x17420a6c8670299) (w 0xe24244430b8616 0x2304017431186fe 0x1ce2185c30b06a7 0x4943c880290eba)) (q (w 0x27642d54355850e 0xf8c16e8b8906b3 0xd544ba81b30bb2 0x1ce409285690f22) (w 0x2e2439c41258052 0x161c31343558052 0xd8629085230b5a 0x16b429f8249005d)))) (q (q (q (w 0xf8c1aa840d0b0e 0xd841b14249824a 0x92431383e306aa 0x4943c2830b0f1a) (w 0x13743a7851286c7 0xd8c1ac85b30bc2 0xd8416e83ad0be6 0xa439c83e306aa)) (q (w 0xc2c3c682490c4e 0x1e42124c1250f0a 0x6b4017435581f2 0x8c6118802e835b) (w 0x121a0adc15b005d 0x170c12d43619962 0xe262a3802e86c7 0xba1c5c52b0855))) (q (q (w 0x15b42d543a38a92 0x6a60d4802e875f 0x161420f894710d9 0x27221dcc5371872) (w 0x4cc18943bf897a 0x16ac1f6830d057e 0x1e6413743cb8ae6 0x170c1e58147030e)) (w 0x251c30a85bf0b82 0x161445083bf17b6 0xee40a3c2eb1392 0x773))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(4,1805979735667294212),(5,138555177050236),(6,6912925781),(7,119860593524869),(9,119860593524871),(10,119860593524883),(11,702641815212294172),(13,180229),(14,32988905766917),(15,468412297619251205),(19,1026874047126208553),(20,16980385985),(23,1376296),(24,2150098844208105591415719610859524),(25,1031430429486719028),(26,139649050722388),(28,9298122889581065871412),(29,563016480653484061),(32,257522056684557140159210258461),(38,12751806599),(40,963149390935632318125123780652),(41,13825794191),(42,15436669071),(43,140200685658164),(45,123703179010133),(47,97926828761958441661038596),(52,140199276650646),(54,69826370871355),(58,2535563675180659079772623493152833),(59,563005483926134801),(60,869298094659207340),(65,7563957791726800871560),(67,918838238302544004),(71,1148545463832207567),(72,163422896224259110650398244873),(74,1013430327178879126),(75,262473514610288793596981510184),(83,262468980880201815603684622340),(84,57179973910569),(85,15504023604),(86,7315398701),(88,66523675041828),(89,32039670463553516509429801),(90,7822284264151601283133),(91,7748474768760792842387),(105,86321663205428),(106,68725986992205),(107,117107988783156),(108,86321663090740),(109,1117016417008885846),(110,117108525670452),(111,117107988668468),(112,564565947767651412423493058613),(113,1144053407936053374),(114,4685968447862754230310),(115,1026939476591665204),(118,58280626528322),(124,140202094542912),(127,1062963875161890992),(133,9335034403677772824780),(134,59380540940373),(135,1148541614534811808),(137,1842020080779714564),(139,981897982156210240),(141,544991085953605639),(142,954851641688998020),(143,1035913684323213340),(146,1139536614907363414),(147,51681207427091),(154,36573843421020161032355848),(155,1062977067220328529),(156,262473816140708872359621328902),(157,544992186539229222),(160,3837377666631099293704),(163,9408879932265526206560),(164,2048733839724691910670828726984708),(165,69277353599062),(166,21103644626026187005890030216103100434),(167,10773348923201055662084),(168,10773348927599370608644),(169,95119098552372),(172,92919806599220),(173,125905154768936),(175,876630),(176,125905692565556),(178,125905155432500),(179,774711505958502453),(180,119687567144357779625836585),(182,1044962122512515238),(183,1026915284114505781),(187,1324083581899038726),(188,88859885123832280323784710),(193,32040334672454706132516886),(194,127008962355252),(199,17614360195763416514307347751828004868),(200,1013431976379195590),(205,468400752277356551),(206,1013427576855535702),(207,140200685862964),(208,106115557081140),(212,1044926384022028328),(214,1044931881580167208),(215,2751627281),(217,1139534415145844822),(218,127008962699471),(219,1031441424602669108),(220,1436706559140151340),(222,77077544409622790244851776),(223,139101174472756),(224,1135011021691519029),(225,8412372896833290051689),(226,8486502191235264528531),(227,12483674284),(232,4362584109),(236,16040190086),(237,12819341489),(238,6973670993515756421256),(239,46733271146525),(240,1010196854899893407954611224620),(244,15053115179580162408514),(252,468430990793515055),(253,77078282337941882249027756),(254,37782510936674313209126972),(255,4685968447862754123823),(257,3837377677627759239221),(258,140202632167596),(259,127557309030589),(260,12013690932),(263,14610298719827592028177),(265,309521885895968766771362668552),(268,76473118411322970798145740),(271,106113610784913),(272,139103590424753),(273,9408852910117939150934),(274,1116978477548609544),(276,106115556941876),(279,46733271146516),(280,12953460776),(282,8449455560357066211380),(283,5704589341),(286,12483698833),(287,1466420),(288,12550823988),(289,558512881428783188),(292,76472860089342592832684117),(293,1134975281522974741),(299,66525822763049),(300,103366039732276),(301,103366039601204),(302,97867541938228),(303,846774597487591476),(304,103365100077108),(305,4686036001306335371334),(314,125906698272808),(316,125907034955828),(317,138001394286764),(318,9408708776786176303238),(319,127008022872199),(320,1139536058171293783),(321,794711),(322,76775054659769705311027350),(327,139102516093015),(329,8449455560355388366900),(339,32040113230447832239292460),(340,77077581330138584218648710),(341,307041168527758110209454997532),(342,106115557187636),(343,106115557081245),(344,9335115464621499588753),(345,103915527053364),(346,139100905914420),(347,9298118361792853803060),(348,106115557072948),(349,136904298905686),(350,9408956492909435781240),(352,1139548160517480621),(353,69827377504285),(354,103915459944500),(355,139100905906228),(356,139100905775156),(357,140204712632477),(358,9408969986661927780404),(359,138552828133500),(360,140203706007731),(363,69823350923293),(371,140200686117036),(380,563017027993190445),(382,68726724976693),(385,46732801130504),(387,9335016388721050558505),(389,139104932773974),(391,8389091381),(392,123159531085980),(395,80273342496835),(396,32039855016569794759639046),(400,108311694327940),(401,109411205955716),(402,116008275722372),(403,124804368744580),(406,572025879065509935),(408,1237129),(412,139104932765783),(416,9408852904067873054825),(417,69827377872919),(420,468430992672677956),(422,8523620411),(425,2039848),(426,117656200593472),(427,1040384846008320041),(428,8707800048278948495422),(430,117661570228358),(431,8389042205),(432,106114416033844),(433,138001326964788),(434,126459139006569),(437,8322211925),(446,15053020595190753755202),(448,112709740839044),(449,32039855016569795229794345),(450,794701),(451,113809252466820),(452,136904567357480),(453,544992185599828009),(454,120406322233476),(455,11140587543),(456,127006546428054),(462,1144039658134085701),(464,130857454641328),(465,16712015912),(466,8560320698774942154901),(467,1769950940997263366),(471,1071982619355644077),(473,69827377635407),(475,4095636590562067726380),(476,9408879935014909255776),(478,126456790761660),(482,563008234047840309),(483,140202833797292),(486,1148544363515281623),(487,122607224676495),(488,218257487446025),(493,66525151658025),(494,6510190609),(511,14757823148216879308818),(513,117112150016204),(514,109414159106183),(515,1135013220513448086),(517,1044962122311327879),(519,3911092592480805748742),(523,117111814070405),(525,140204511338671),(529,35737685041181),(530,32039670463549668084514857),(531,1139528367764086880),(532,314468809648950143341558071337),(533,6980034645),(535,9408960999258379182132),(537,66527634972742),(538,68723839246381),(539,8523409190181766955072),(540,7121298993149788815517),(543,95118292983860),(544,8301998720050741059670),(545,8191322758102626467881),(549,5704687652),(550,963825851366547497),(551,136904231780439),(555,1144032512986611838),(557,1842020080779960361),(559,2109623158496576773982197005746180),(560,1148544913069760719),(561,9408884439714182652111),(579,12751913012),(581,140204511707308),(583,122407650382626227061620802),(586,6510272591),(587,1044961014946766885),(592,1139536064413335652),(593,68723503702052),(599,8301998720048258031644),(600,68010121097625910757654649),(608,12953321524),(624,15436906723),(627,490938544308133925),(628,8486515701484524347494),(631,468430992672219143),(632,32039854985043497655091204),(633,869299194304897169),(634,140204712845519),(641,4501505510174121058354),(645,207993875794555023565875363844),(647,140202632290356),(648,468430991934496847),(650,105563183808564),(655,1116998820997038176),(662,56630687858729),(668,1148557008771539137),(670,468429893160804397),(672,544992186538844167),(677,562996686222499860),(678,71939646596772011642847398),(682,9335016377178527531072),(683,130857454379089),(684,14905541226988472623148),(685,68723436593188),(686,572024229798355023),(690,117110941655092),(691,37480722140570883134464046),(700,1135037413527748797),(704,490925348289355796),(705,1648386740299874350),(708,1044962122311000230),(711,140204712779965),(712,9335088446873300566118),(713,9408879931164470018088),(714,572025875709927444),(716,1144045712428351662),(717,8191322758102626467848),(718,8560320682279046381620),(719,14429765779),(720,140204712779966),(721,4021858611570007154696),(734,218257487478802),(738,15089999660526313381934),(740,118210721669252),(743,1071986468787331217),(746,32947139744644019507281964),(751,9408708776786176393350),(755,8781695141208057888974),(759,14563614787),(765,1148555359772344495),(766,3837386691975114670089),(774,57181383213061),(781,77077212210552893074104390),(782,1751936540138848260),(783,5704687624),(784,1769950938648330244),(785,1787965337157812228),(786,46732801245204),(787,1139537163924217958),(788,1823994134176776196),(789,1842008532686258180),(791,1144030860094988372),(792,3318031),(794,3252501),(795,20106723626711015559700079660293570564),(796,3318037),(798,3219749),(799,3252517),(801,3350821),(803,3252519),(804,1139533865389334624),(805,3350823),(806,1769972931565568044),(807,1787960941393371154),(808,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(814,1176501089039917271056484411686916),(815,14499618272979467206722),(816,14942340130748496445506),(817,139098758217780),(818,1139536064412590180),(819,12751101975),(820,46733606740021),(821,3252549),(822,3318085),(825,3318097),(826,80273342496875),(827,14610298737421724516418),(829,1026900988382969956),(830,262472305868950137102397882384),(832,954843394345042004),(833,864771401797632064),(834,1134987379439861884),(835,563009331411722260),(836,4686036001857030864941),(837,1071983719874019497),(838,138555176222816),(841,20937592543553154054227870507455594514),(842,1143994578694602878),(844,963850593599782998),(845,1035908187637710950),(846,1008886589873487968),(848,563009331411722276),(850,9150598493086072610936),(852,125905423990836),(853,657604719426961424),(859,32039854985043497655132164),(860,9150598488138068787264),(864,544994935452770340),(869,54429382639636),(875,68723839180841),(880,9408974512256620175567),(881,55531042111529),(883,12684615745),(884,8412670166289969750057),(885,311992023466418580665611681858),(886,8412417905886226620444),(887,217711691440174),(888,139103724937380),(889,32038969482774016138862596),(890,3911007016939986165764),(892,468430992874152015),(893,572014334193705047),(894,9298185902040080097321),(904,20771398479259925572409339057071931438),(908,1134992876326264853),(909,8265096163674661756969),(910,3837377668281373466665),(911,136903560691796),(912,8412679115216517505065),(913,1144031958868172860),(914,9371972926716181389353),(915,9298113844447115911209),(916,1044962121573064870),(917,218257487486980),(918,68913383840948738905874473),(919,7822090597270244720668),(920,6936444201607079952436),(922,1134992872366907445),(929,55531041947701),(934,68727664451629),(936,1117012568181407864),(940,140199679328406),(942,8523358268),(944,554003234286264358),(945,69823350874141),(947,1116972980930379896),(951,38387158331941711203450884),(965,69825901322327),(978,5704417285),(982,1751958533525987372),(983,57181383335972),(988,558512880086581315),(990,46733606690845),(992,123616465476733269268643844),(996,69823350825001),(997,5704687638),(998,12617809972),(999,7084401000295847854108),(1000,69827377741886),(1001,56631627538517),(1003,68726725189700),(1007,139098758094900),(1008,1787965339506753557),(1009,140203706269907),(1010,477428294980108294),(1011,8523849788),(1012,1013427027032145948),(1013,1135012667737473111),(1014,495453140528439366),(1015,71335183677961896652873934),(1016,1139538264443338948),(1017,139103723774005),(1018,468429890140667909),(1019,140204713017532),(1020,8486529217774857560160),(1021,140204712763580),(1022,563017027187785773),(1023,139104060145843),(1024,262470492037476332793191841836),(1025,11007066164),(1026,139098758209588),(1027,117110606028852),(1028,6510329935),(1029,12819243073),(1032,1071984270166769833),(1033,140200685781044),(1034,97868145918004),(1035,17114325164),(1036,140202833830081),(1037,382843355748802580),(1038,9408911456362936270973),(1039,8523538497),(1040,69827377405981),(1041,140202632265773),(1042,1139547059529613432),(1043,3557007377),(1044,69827377504315),(1045,8523358256),(1046,140204713033950),(1047,76169411045731338307141684),(1048,2150190453584585897409895756611588),(1049,69827377741889),(1050,468429893160837125),(1051,2150098845719447346883892655210500),(1052,140204712632372),(1053,8560329672983143260247),(1056,103366039478324),(1057,486445941139349572),(1058,9150431820312004722740),(1059,68723839320117),(1060,124259512541371),(1061,2150185501824687082370019671310342),(1062,3837377660034230853670),(1063,116557896908809),(1064,11745280052),(1065,3556950021),(1066,68727664549941),(1067,69827377504309),(1069,6510329873),(1070,1026926273861558336),(1072,140203303690433),(1073,130857454665901),(1074,136904768676053),(1075,468430988847120391),(1076,140204578291884),(1077,68723839246384),(1079,712712),(1080,712745),(1081,1237000),(1082,69827377741871),(1083,55528894308390),(1084,85767611654165),(1085,572025879132741702),(1086,14965989446),(1087,6778691604),(1088,1026926273861517332),(1089,1135035214705164388),(1090,1117016416941883512),(1091,335892),(1092,8523849836),(1093,139103322095700),(1094,55530035380265),(1095,1040481),(1096,544991085953859592),(1097,2751643665),(1098,1031422181135917108),(1099,1237012),(1100,68727664648261),(1101,1067419639053328420),(1102,92918665748532),(1103,1139547607807819828),(1104,140203706245335),(1105,57177826205734),(1106,139101174136884),(1107,139102516789344),(1109,139101174267956),(1110,7896165777551680577589),(1111,68725181521973),(1112,140204712902708),(1113,68726725189652),(1114,5704589317),(1115,4095636594410358423596),(1116,140204712501300),(1117,869298640253255708),(1118,68725181480980),(1119,68725181546556),(1121,1139538264443338916),(1122,130857723297997),(1123,382843355278901268),(1124,959364588843016244),(1125,959348643239198748),(1126,1139534413668286492),(1127,71333560125763489279221905),(1130,91267988701235),(1131,140204712976574),(1132,712724),(1133,13355458647),(1134,1328598175904317446),(1135,1139534415010627612),(1136,1826913),(1137,1220630),(1138,3557064723),(1139,140204713033918),(1141,544992186539458567),(1142,335894),(1143,8523620439),(1144,1148557008301646014),(1145,1135033558257049705),(1146,1031422181739896884),(1148,3556950035),(1149,69827377766462),(1150,137454121820307),(1151,1040437078246555688),(1152,382841706011574301),(1154,1044961022799355956),(1155,563016480653484084),(1156,1126026365982359730),(1157,8560320643241081315381),(1158,959376132037197876),(1159,963849491604815958),(1160,972895731307806868),(1161,68723839205405),(1162,122604070322241),(1164,8523669591),(1165,4058752127208035762198),(1166,2040037),(1167,16711950551),(1168,1139548705977974836),(1169,16980123808),(1170,16711950549),(1171,2040039),(1172,9408852906269715611783),(1173,14362534021),(1175,140203236532443),(1176,9298194909241751183401),(1177,139648044269620),(1178,1013428127954141332),(1180,468429892288282644),(1181,1117010915222388856),(1182,10133602312),(1183,1148555359034204353),(1184,127004935634996),(1185,91263827615773),(1186,125906699231284),(1187,140203236270257),(1188,626467786025566774629265080373),(1189,140204712976436),(1190,584376917884760118676025540660),(1191,1148557005885349940),(1192,314470321470415540720478142508),(1193,137454121795636),(1194,851272699623800885),(1195,136904567431383),(1196,1148557008368713780),(1198,11141300276),(1199,137999716352052),(1200,1013428677844263072),(1201,105011884302430),(1202,4612154448319676448820),(1203,572025879132758024),(1204,56631157776406),(1205,963875880353570880),(1206,140200686010534),(1207,968378385436033159),(1208,1013431976379195542),(1210,139105000005820),(1212,56630687973398),(1213,103912238129172),(1214,119687567288493311418531906),(1215,1139534415144861780),(1216,1139547610292060348),(1217,140204712976553),(1218,140204511650014),(1219,46733271146501),(1220,1139528367763800092),(1221,127008962560166),(1222,454892702644117512),(1223,1130533264211607716),(1224,68916667487513890293194804),(1225,794641),(1226,6571775565707734361445624574967812),(1227,8301998650772918083637),(1228,9408979019155319357629),(1229,9335174023512557871169),(1230,123159664648278),(1233,544994935452770372),(1234,11946737727),(1236,8301827554674377588872),(1238,8818480512723420586124),(1239,69827377684545),(1242,752191854459822088),(1243,116558702747783),(1245,139101174472878),(1246,117657878831238),(1247,69827377872958),(1248,140202632265900),(1249,9298194926832661831741),(1250,1135032458745126981),(1252,140203236507841),(1253,950352440175247492),(1255,1135032458745421929),(1258,140203236540585),(1259,68723033800733),(1261,5704491016),(1263,8389140539),(1264,16711868629),(1265,140204712902846),(1267,2751700997),(1268,794715),(1270,8523620443),(1271,6912925715),(1272,696339),(1274,32039670463553517516062761),(1275,468429892288651341),(1276,495453140528414807),(1277,6308945990),(1278,8523595835),(1280,218258762907689),(1286,8389091357),(1287,69827176046639),(1288,696387),(1289,69825296998447),(1290,486445391383175204),(1292,1220616),(1294,1148555359436914878),(1295,140204712624301),(1296,37480722203628425615786028),(1298,6778740821),(1302,3984965149810598518789),(1303,12953534641),(1305,1220649),(1307,1135025313731870844),(1309,563005482315620381),(1311,563007134804648013),(1313,1148545463832150192),(1319,17046528094),(1320,69825297129531),(1321,140203236507838),(1322,1139533859148005463),(1323,57179973926953),(1325,468396903785209861),(1326,14905446628855839596585),(1328,207993875794555024665588318212),(1330,68723839205421),(1331,1237033),(1333,104465550336023),(1334,57177826205732),(1335,1148548762098712766),(1338,5838807047),(1339,6375858196),(1341,69826370846779),(1342,127557308907629),(1345,123314344747337198137344066),(1346,269902968788186869195566759980),(1347,589329282504707858800415850583),(1348,8389353532),(1349,69823350833199),(1353,981902380337037398),(1356,999917329072046230),(1357,999917878961684551),(1358,6107603012),(1360,140202632290476),(1361,6308945939),(1362,12684107838),(1365,139103590383803),(1368,5704925213),(1370,32038674262801896899411984),(1371,68916815471344631917691028),(1373,122408425186410819356295234),(1374,119688342092277903713206338),(1375,6375858184),(1377,999917328870326343),(1379,103912238129220),(1382,106115489857681),(1384,563017030409134125),(1386,139654890217658),(1392,16845348924),(1393,468430992873889839),(1394,563007134804754509),(1395,1736771),(1396,47834460635158),(1397,794703),(1398,468430992672825423),(1400,68726255427661),(1401,468430992672694351),(1402,97926828761958442332684358),(1403,140204712665277),(1404,6979977283),(1405,1013423178742210624),(1409,1148557009174143191),(1410,6778691589),(1412,131407076188294),(1415,140204712960188),(1416,722988418703555085364703068164),(1420,6510272592),(1421,745559),(1422,972895731307823239),(1425,139652338819167),(1426,130857722839121),(1427,6778691613),(1433,37480722203628425615786021),(1434,262471701406067351385574752260),(1436,106115624304815),(1438,5704417299),(1440,6510305367),(1441,5704802357),(1442,69827377520690),(1443,3557007382),(1444,140202632265903),(1447,5839020054),(1448,140202833731774),(1449,1148545463832068262),(1451,8120721449),(1454,972895731106570390),(1455,5839167541),(1457,9408852905719624155286),(1458,1071984268421734569),(1459,35738288988177),(1465,136904768757975),(1466,126457663250599),(1467,180241),(1468,136904768757973),(1469,1130525566757953671),(1473,6979870728),(1477,1139533865322020892),(1481,1117020816129425449),(1482,69521425955105635693084806),(1483,88859885128367218314510342),(1486,1148557008301646017),(1487,1044961020786090148),(1488,906210194384796718875747663942),(1492,855766396599443476),(1493,16711983320),(1495,140204712927439),(1499,3557105669),(1500,77077507502623843809411206),(1502,69825498636373),(1505,8523726935),(1507,788222853589246012),(1511,68723839320093),(1514,1071984268623061157),(1515,32038674249289998237229062),(1516,5704491030),(1517,1008926177124515936),(1520,76473265962750964663812252),(1522,126457864577158),(1523,116558701961237),(1527,68725181423645),(1528,1148555359906676908),(1529,140204713025767),(1530,8523538514),(1532,55531041890345),(1535,1035933475532513344),(1536,163857),(1537,140203236565158),(1538,68726725025851),(1540,31434469625427112065409032),(1541,5704687657),(1542,69827377856572),(1543,55531914207237),(1544,1148541614467752086),(1546,454896551270432809),(1551,105561505751093),(1553,3726535066004918345748),(1555,6510272597),(1556,454899300049461268),(1558,106114818867350),(1559,468400752277233669),(1563,69825297096763),(1564,140203236565190),(1565,1139536056761974812),(1566,1139516265283977244),(1567,1783483730917580844),(1568,35737148137501),(1569,69826371108911),(1572,149741855825782718108185127149784916967428),(1573,238715522013962260),(1576,140204511576257),(1578,129757876101316),(1580,1639370194458083389),(1582,69827377356839),(1583,68726724984883),(1586,1116978477548609557),(1588,140200685994144),(1591,17114579116),(1593,88859885128367218314510359),(1594,68726725025845),(1596,14905446628856040955950),(1598,1148557009844371508),(1599,1139538264443093156),(1601,468430992873914404),(1605,9408979019704268750876),(1606,68723839320123),(1608,5839167517),(1611,9371981942711529709673),(1612,5838905373),(1613,2150158270771006118245676999983148),(1615,118478567708927282362253318),(1617,1139523968308584512),(1618,139102516789276),(1621,1824004582758588422),(1623,140204712517804),(1624,12953575596),(1632,1121514519010779269),(1634,15101075613),(1637,1144000075715485717),(1638,1008892084881104917),(1648,1026926276277772352),(1649,46732801286166),(1653,9408956494009484279928),(1656,1044962118283944007),(1659,109413353537668),(1660,8486511172590022500448),(1662,722987208486467894123423760388),(1663,1842008535035191302),(1666,468427692258238472),(1669,563005482785480745),(1673,140204712665279),(1676,8412724196295184293984),(1681,463926292661051433),(1682,106114818867366),(1683,136904567349461),(1684,35738289086493),(1685,122105418783588687511167017),(1687,9408979015856313606209),(1689,6912983127),(1690,1026943868463816800),(1692,1139547059462455416),(1694,2515276312909971341079932716826660),(1697,14905446628856040898589),(1699,32989308690452),(1700,8523143429417253658646),(1702,35737685041172),(1703,1031444175731146949),(1704,8560329674632410701911),(1705,47833252274185),(1706,6913007703),(1708,123159530102868),(1710,139102515888156),(1713,139652339056681),(1715,3557105693),(1718,136349106503689),(1719,1148557008368713915),(1721,3557007368),(1722,1463717712080592900),(1723,1062972121566273712),(1725,262463238002875734110222065670),(1726,468412845562855429),(1729,712721),(1730,122601385541654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2756143 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf0c2d585790619 0x294c324894706fe 0xee40a3858505d6 0x294c25f89270f36) (w 0x161417586150bd6 0x2d9440b437f828e 0x161425d868b17b6 0x1f321dcc53f011e)) (q (w 0xbec143829902a6 0xefe5f88a6f05a6 0x27542df85850772 0xdfc39d89830f3a) (w 0x16fc2c283be8773 0xdfc39d89830f3a 0xee43c1887d13aa 0x161429f8811068a))) (q (q (w 0x295c2ab88168773 0x27ec3c1843b04de 0x137c68c85c7005e 0x12341dc89270f36) (w 0xefe2c2851d068a 0xf0e30a880b0741 0xa1c12f80dd0ee5 0x1b4409e81d313ea)) (q (w 0x65417f8301109a 0xf2e3a987971226 0x23c25d83c317b5 0x16fc1bf873b0b0a) (w 0x29d44ef883687f3 0x2a8c07883cb0036 0xfe43c186490f3a 0x1e5c24683bf02e2)))) (q (q (q (w 0xdfc39d802f0ea6 0x1e4c1dc8d190b8e 0x2614493879b09be 0x80c38e43b98b7e) (w 0x15bc5ed4203865e 0xb062b882c0877f 0xc21e5c3bb116d 0xf417d842303e2)) (q (w 0xa5c08381010602 0xea454943f98186 0x31445e43a988ba 0x100c6b781c687fb) (w 0x235c2b7858d09c2 0xad40bd81dc8807 0x8fc44e88410056 0x22644d1402b82b2))) (q (q (w 0x2bc4e541dd8ac2 0x250449084e10b96 0x251411f825b1082 0x2e444b87cd02a6) (w 0x115a057c23f04b6 0xa1c015894f0eba 0xae05782b510a2 0x2be40f828f01c5)) (q (w 0xa1c4a780e38e46 0xcdc64144198056 0xa2c14d882b0c6e 0x189c36787710a46) (w 0x2f1c05080d3100e 0x21044de86991282 0x1f3409e823f04b6 0x57c20c89450cca))))) (q (q (q (q (w 0x26da14dc02b0e9e 0x223c324847d084e 0x106414d823f04b6 0x226c313429b8056) (w 0x40407489410c02 0x4f414d81c70bd2 0x96c05c87cd02a6 0x10644a28665047e)) (q (w 0x225c034429b8056 0x1f340a9829b0f22 0x106411f825b0172 0x96c05c88d90056) (w 0x42a015c23f0832 0x1fdc2d0845d0ade 0x2bc45c88171162 0x16841d44069851e))) (q (q (w 0x2be40b88b10fee 0x109c0d982490ee1 0x1e4444786490f22 0x92645c80ae8367) (w 0x38a034c0690366 0xa1c16382b5195e 0x30437a406980d2 0x10840af80e3910e)) (q (w 0xb2436f876d050e 0xac034802f0eba 0x32bc15a41b3850e 0xefa0d9c2c70366) (w 0x1fdc47884bb004e 0x13d440b89e3161e 0x98214dc4211172 0x221c07680b9006a)))) (q (q (q (w 0x9844da826e866f 0x221c08280b901d2 0xbc11f83bf80de 0x1a421080271a32) (w 0x33e41df4419805e 0xefe055802f047e 0xbc5ab888f066d 0x10840af8419077e)) (q (w 0x6cc01780690536 0x364149402b8056 0x6ce2a287f080d3 0xba149cd51005d) (w 0x100c3fb43378d52 0xb9c57b88e7161e 0x1a141c385e50582 0xa4447869c8583))) (q (q (w 0xb0634282c10d2a 0xe3414783390ea1 0xb9e3428381070e 0xce619283230889) (w 0x1a7408080e911c2 0xb9c34c868508ea 0x2af44588694877f 0xce4074810507a2)) (q (w 0x132c1ec84c7091a 0x11d434e83170cea 0x1a6424180170176 0xb9e34283bf05ce) (w 0x2c3c05e814d0d29 0x255429088870d36 0x25240178c55027a 0x19d40d9856909fa)))))) (q (q (q (q (q (w 0x5361908317064e 0x32920d9c0c31949 0x40401e8139052e 0x19d40a6867b020e) (w 0x6cc1608683062e 0x4e6342838705ce 0x1a0433a831701d9 0x3a43e5414d8272)) (q (w 0x42c192832316c6 0x1a041c38381071a 0x1a140a6869d0272 0x1d8c23e80168583) (w 0xa434182c10d2a 0x536342814d0d3a 0x1ee2160c0270d39 0xdac12142e786d6))) (q (q (w 0xce6465872e8487 0x1642111c4b70445 0xbb459c43bf8c4e 0x4a6094821e85db) (w 0x71210fc23f1a49 0x153c2ea41c58812 0x10662a78a848807 0x7fa10cc4750431)) (q (w 0x148c5d041ff83e6 0x4d62978134883f 0x23aa131c35104c5 0x9ec1b1435189ba) (w 0xba13dc5c3102a 0x5540174227844e 0x54e0a9802e82ab 0xba10dc21b005d)))) (q (q (q (w 0x14ec01743638a8a 0x109e29f802e8847 0xba119c233005d 0x1cc017421d843a) (w 0x1c6038802e80e7 0xba0acc159005d 0x5f4017417b82f6 0x6060c0802e82fb)) (q (w 0xba0abc157005d 0x5fc017415d82ba 0x6960d2802e82ff 0xba0d1c1a3005d) (w 0x69c01741ab8356 0x62e0c6818a805f 0x59a0b5c18d02d5 0x15443494167831a))) (q (q (w 0x5c05c8662831b 0x11140748bd90202 0xe3408583230d02 0xc941c08139070e) (w 0x176448a814d0d0a 0x256434a823f0b96 0x1a140a68325064e 0x229408e84c08217)) (q (w 0x4e4342810b0d06 0x9e4243410b829a 0x2d8c4198694823b 0xc8c08584c70d3a) (w 0x302c08e4139864a 0x111424681390d06 0x1a04192832314ce 0x131c5ed413986c6))))) (q (q (q (q (w 0x2e42228935091a 0xc84082888701d2 0xe341c083250646 0x4e41b1806f070e) (w 0x5365db86f48273 0x69e15185a31819 0x131a1c0c15b09f5 0x1a6c26583d900ea)) (q (w 0x19d444786951872 0xf660858323062e 0x1a741e388890d29 0x157c482810b07b2) (w 0x4e4193832109ee 0x65c0b8821e87b3 0xc9c27d813d120a 0x1a0c03781390642))) (q (q (w 0x78c0b343d987b2 0xc9c1ec84fb09ee 0x146a0b3c1390642 0x10c634d83d98302) (w 0x2fbc34e8cc5002d 0x222221dc10b111e 0x10ec34087ef0abe 0xe1c1c682dd0d06)) (q (w 0xc9c19081390702 0x1a0a22cc1670216 0x644340890b0876 0xc8409c83810646) (w 0x1a74246810b064e 0x42c22c88fb0fa2 0x8c40d5443b82ce 0x117607583d088b3)))) (q (q (q (w 0x31ba232c91d0ecd 0x1a0424687ef0ada 0x10ec34a83c5098e 0xe1c1c6810b0cea) (w 0xc9c19081390702 0x14a4218438782ce 0xc8c19383870a6a 0xc9c1ec43878272)) (q (w 0xf1c0ab8b9e871b 0x1a6c294843b0d2a 0x4e41918321071a 0x4e429a81668273) (w 0x4e623283870d3a 0x99a0b3c2eb0779 0xd8c1c042d185a2 0x22fc126887e8703))) (q (q (w 0x19ea1c3c32f0f5e 0xc8c28b438d8272 0xef634a83270b0a 0x19ec1e2c0cb10fd) (w 0x278434044318272 0xc5c35b443b8862 0x131c24984898cea 0x1224082449b8202)) (q (w 0x19dc06380bd07a2 0x126a244c675062e 0x131c24984890fea 0x14bc1c284cb07ae) (w 0xe361c6843b0ece 0x5a1dec4270779 0x5e23b810b06be 0x10c4340838d0d3a))))))) (q (q (q (q (q (q (w 0xe341418698871b 0x1bba00bc0170d3a 0x212c06380bd0c46 0x10c642381f10532) (w 0x1a041c68b5f0d31 0x21c41d14017802e 0x1d9a1c6c7670ba2 0x247c16043a386a6)) (q (w 0xe8c1c680170d32 0x121a160c76708ca 0x1a542ed860905a6 0x42c00b848d096e) (w 0xe341928444871b 0xe3608280e90646 0x20ac1d1ca0f1569 0x19d42ed882915a2))) (q (q (w 0xc9c1c0867b0216 0x40221dc0170642 0x3a434086551956 0xf1c5b181910392) (w 0x2b8c4ef83250646 0x10ec34a83bd0d36 0x18c0858675062e 0xe040e1867b00d6)) (q (w 0xb041908327002e 0xc96341838d00de 0x27c1d58229010d 0x5c192812f062a) (w 0x1aac11983ef00ba 0x21e1c6806f00d6 0xb74341812f0981 0x123425b86950fa2)))) (q (q (q (w 0x42c03586ab010e 0x7f2043c38d002e 0xc5626583b11512 0xa1c14f833904b5) (w 0x17e400b810b047e 0x42c19389530bb2 0xc963408401002e 0x10041938ae112a5)) (q (w 0xe3608580170d02 0xa1c11f82eb0bbd 0x1a744478695071a 0xc943418017010e) (w 0x70c1978964864b 0xc9c19083810cf6 0xc94160810b002e 0xc9605c897a8387))) (q (q (w 0x10840e18139004d 0x4e6043869d002e 0xf620e1c52f0581 0xc8e21383270646) (w 0x107c1fd87c10d2d 0xe364f7834b0dd6 0x19f41be811316ed 0x2bcc1c686fb0f16)) (q (w 0x2b9430685fd06e6 0x137433a83170696 0x42c0e183230d36 0x42e16081390d32) (w 0x1bc09c886f0d31 0xe02085c67b0216 0xc9c00b810b10e2 0x42e09c86990642))))) (q (q (q (q (w 0x8cc089c12b1351 0x109c017407b80f6 0xc5e11981c38302 0x5b64e7816d11e5) (w 0xc860e3824504d5 0x6260bf81891261 0xc841138157005d 0x16402783218b12)) (q (w 0x23cc0b6853509be 0xc82027c189139e 0x20ac3a3418989be 0x574017820b0462) (w 0x300c3e38189146e 0xe440ab81a4805f 0x167c09c415d8462 0x12344b8402d805a))) (q (q (w 0x1e74125877f0c16 0x1d1c16e888f020e 0xbc02e833102ba 0x14642bd83c906ba) (w 0x2ac60184df0f8e 0x273c479816d0a6a 0x150401f8302805f 0x2f5c144884a807f)) (q (w 0x4ec3f681f7007e 0x2374639403f9852 0x41c2dc823b00c6 0x1da43a381011202) (w 0x33143ce41398496 0x5763dd876901da 0x33f40e980510c75 0x1462dc86cb04a2)))) (q (q (q (w 0x18f4310823b19f9 0x19140288b9682db 0x1d1c334803f02da 0x41c033806302ba) (w 0x1b7412587bb0ed2 0xfe201fc2f50272 0x760618297003a 0x72017c04f005d)) (q (w 0x71a027c7690f76 0x1e32028c227043a 0x6044b641399a66 0x15ac19d84fe82bb) (w 0x8c41b185ae82db 0x26a0c4c3e90ad6 0xefa024c09f0092 0x27e21087f3051e))) (q (q (w 0x156c1288021029d 0x18f432682910472 0x5560aa81a2843b 0xc860bf80f704d9) (w 0x1cea191c4370e7d 0x42405b432786fe 0x4261f68098816f 0xb02198c33f1221)) (q (w 0x200a19dccf7163a 0x62a1aec0df1982 0x3d42cf82690402 0x5ec0e34201848e) (w 0x1d6440b824504da 0xeae42b873a8723 0xec60c084270355 0x1e52148c2911a8d)))))) (q (q (q (q (q (w 0x2ac3ca43bf8a52 0xfe6298852b0f26 0x69221dc5b10bed 0xcb2232c26703b6) (w 0x2f401842db85b6 0x51c3ca40038006 0x3fa0a3c79f0e76 0x35dc22240ff8782)) (q (w 0xf0607f83e7065b 0x2ea2244c571114e 0x124e17582870196 0x2f6a24dc2eb1751) (w 0x2d242f584bd0902 0x30c36882af0836 0xa1c24987730936 0x1f2c3b9449385d6))) (q (q (w 0xabc5a484bd082e 0x3dc34e8b470da2 0xbac24980e901ea 0x3a4476817a882f) (w 0xae440981a1043e 0x15c2ef4417882e 0x59a249c2eb047e 0x87a20bc37f082e)) (q (w 0x87e15c81a102f6 0x1e7445c88170055 0xad41cf85fa8057 0x126e2f2856f0ff6) (w 0x1dca015c02b0e75 0x228464587bd08da 0x1ef43b944a78c92 0x13d42538bdb08fe)))) (q (q (q (w 0x121436844bf8c92 0xac2538bdb097e 0x1e7432484f50e76 0x2f6c64588a08057) (w 0x129e36884f5090a 0xad408b858d1141 0x12fe57b84f50936 0x11b4269c1df0e6d)) (q (w 0x13d465186c7050e 0x135658784bf15ee 0x135408b847f09a5 0x13d465186c7050e) (w 0x134e58784bf15ee 0x11b426ac4550799 0x220226bc5010b9a 0x126c39b86c7019a))) (q (q (w 0x134c26b811708fe 0x2312272c4f51946 0x109c45081170ade 0x13d4272873f0b0a) (w 0x514066862489cb 0x261426b873e819b 0x1b1a26bc5e50976 0x126c39b80cd090a)) (q (w 0x139426b811708fe 0x135e26984f50e7a 0x43464183491665 0x1442a644e589ba) (w 0x1b1c066842711fe 0x235c2c282ef090a 0x1cf423f87370936 0x3362c288a109ea))))) (q (q (q (q (w 0x22ea190c2eb0641 0x13de6058493046e 0x96227ec1530349 0x2a842e182b902a6) (w 0x144e2c584bd0c26 0x2d1c06180e91751 0x16340bd82d08a2f 0x145e28b86dc85a3)) (q (w 0x1b7a0e0c1c105d9 0x147606182ed8906 0x149636f88270d7d 0x1622196c0ff0659) (w 0x21a0bec42702fa 0x11a40078013002a 0x16dc277447988f2 0x10443f28ce30a77))) (q (q (w 0xa439b453f812e 0x16ac5c980508a83 0x2c9c29f45458b4a 0x314294822f0542) (w 0x104429d87e48543 0x40e294806f0206 0x16ba07fc0ff0879 0x14ee1b1856d044e)) (q (w 0x14fe0dd87cf0f99 0x77e36e873503bd 0x27dc054814906e9 0x2c1454e81d509ca) (w 0x1ea44e287af1086 0x56c27f41498ed2 0x24a45ca41d586c6 0x40c04b4375896e)))) (q (q (q (w 0xf143638afb075a 0x32c11782a50546 0x4ea04bc7410e66 0xd24207811b069e) (w 0x217439e84dd147e 0xe32081c5290e82 0x2b9430683730a22 0x1374294834b0bfa)) (q (w 0x353c2b581d48237 0xe362238460854b 0x1614521886303f5 0x103e37e877e83f7) (w 0x15dc0b1833d131d 0x18641e4837482c7 0x12dc20084470322 0x540098016867b))) (q (q (w 0xf1436943c9801e 0x17ac1e444618d9a 0xf2625b8b510c2e 0x162c2d683af1725) (w 0x4b421c43af87c6 0x4c007810a8873 0xe841f1800f802a 0x24bc21382311486)) (q (w 0x15cc2d540138b0a 0x10145b1401587d2 0x2e4c0b1801701ee 0x170c1e385730b5e) (w 0x12dc49f81c50b82 0xbac5a8800f07d2 0x15ac5c940179032 0x28bc2c683a10b56)))))))) (q (q (q (q (q (q (q (w 0x124c156821f0342 0x716239800e82c7 0x79c0f289ad0a89 0x81c1728cb106c6) (w 0x4bc1f78acd0626 0x331436e88270d7a 0x119c0e242ad8462 0xf8e223896105cb)) (q (w 0xc343e681531961 0x68a202c231043e 0x332c4434493809a 0x151e0a987cc8a8b) (w 0x1dda2a4c15904b9 0x1dc22a6c75b01da 0x25722a7c74f01da 0x151a2a9c17f01ee))) (q (q (w 0x16e467e42c7858e 0x155e4b587368a8f 0x10f22b0c76901d9 0x18642e08b7b1612) (w 0x2a74272443d8c2e 0xc5618a84c68ac7 0x34ba057c839015d 0xcbc2b1457786c6)) (q (w 0x9841948ac68ac7 0x161e1b1815b0b3a 0x10ac0af8b4301d9 0x164624d800e8b13) (w 0x2ba2cbc4f5079a 0x158c33240af9172 0x1e1c3a78577070a 0x11542f985890b2e)))) (q (q (q (w 0x15322b1c42b0b9a 0x354215815f00ea 0x57c2b08a11098e 0x270203ac5630856) (w 0x14ec10384c7091a 0x2c3c27a800f073e 0x81e1e683650a42 0xdac10385290f0d)) (q (w 0xd94290890b11e6 0x7c413b8402840f 0xc0408a81cf0736 0x22cc08f811905f6) (w 0xa1c0bd80b90566 0x8fc13a8465066e 0xd940ad852f0a42 0x81c2cb811591e6))) (q (q (w 0x189a08cc5cd08aa 0x81c08c81150a52 0x1d62e6845500ea 0x2d63a580b50629) (w 0xa041c28b410dd5 0x4563018577092a 0x3c00e84850d99 0x1d2c3bc84f50b2e)) (q (w 0x2a6c6824119879a 0x2ddc035848d01d2 0x1be410e41cf90b6 0x7c410b865b0cbe) (w 0x211c43584351512 0x14f418042078532 0x2b8c153829d04ef 0xcdc4ef877509ba))))) (q (q (q (q (w 0x1d2c3bc85530672 0x73c1038529070a 0x1dfc1c280b50222 0x11543a587790232) (w 0x1d43bb85290b9a 0xdf42e281fc8233 0x1dfc0fc83851682 0x1dc41a58115092a)) (q (w 0x1d2c3bb85290232 0x45a03ac0750ef2 0x2a74272839309aa 0x13d4269885d0e7a) (w 0x155c39985cd0be6 0x1d439b873f0a52 0x22cc24b8414822b 0x161a08cc0cb0896))) (q (q (w 0x4640e7c275064a 0x4543a3810306c6 0x1d603a87370e7e 0xf143c983631215) (w 0x1c4208ac73b0056 0x13740868ae30692 0x1e4c1978af1144a 0x1e5c3a989df039e)) (q (w 0x165c3ce87730a52 0x10ac3c18455022a 0x1dcc3ca873b0a52 0x2d8a03ac5cd00ea) (w 0xd9c074841307e6 0x92c1a281070202 0x1b7201fc47d007e 0x11f436a4115809e)))) (q (q (q (w 0x6e60dc82e28233 0x41c08280ef1955 0x2e5a0e7c9f107a2 0xc6c0028207863e) (w 0x30fc32a8647039e 0x13bc18141cf85b2 0x53c31d861d00c6 0x94412a85b90476)) (q (w 0x2d0c4c380cb0e86 0x34a211dc3c70392 0x23c436a824b85a6 0x8ee11d87b308fa) (w 0x1d2140cbaf08f1 0xa04479423b8476 0x8ee11d82e380ea 0xb3c09287430cc9))) (q (q (w 0x8ee03a805b0476 0xa043d9803f0e69 0xfe171823b00ea 0x265a181c47b001d) (w 0x1d402d823b007e 0xb540e7403f915e 0xa1c13a8148839f 0x7243d981cf05f6)) (q (w 0x16c0af83c71162 0xfc03a82e3096e 0xb4c41181ce8293 0x57c25b81cf85f6) (w 0x2140f5423b80b6 0x54c2f5800f0ae6 0x12dc5a889c10c2e 0x1f32042c2d3058a)))))) (q (q (q (q (q (w 0xf1c0a9823b050e 0xbec04286d48477 0x21a042c22707fa 0x270c130843f01a6) (w 0x54c11d8085050e 0xfc03a8553078e 0xf1a042c1490be6 0x21603a80850682)) (q (w 0x1e240e7847b0445 0x2642043c05b0a52 0x12ba0a4c28704ea 0xb3c0a483fd010e) (w 0x214274805b015e 0x215201fc075007e 0xbec16986170bb2 0x2ddc10b40858532))) (q (q (w 0xb645dc865901d2 0xbec18082d30f5a 0xa7c19c8260810f 0x154c0a98087050e) (w 0x724140877f010a 0x12dc01f8779078e 0x7dc5eb408580ea 0x7e4254818c810f)) (q (w 0x3c44fd8b1b1236 0x5264f7834b0a52 0x1d2c3bb80850ee2 0x1ae201fc603007e) (w 0x40a042c5cd0502 0x14fc1fe828704ea 0x1cfc1e3809702a6 0x1cdc35c80850e8e)))) (q (q (q (w 0xfe2e68075007e 0x10840af8a1101d9 0x59c16882ae80eb 0xbac21e408585d6) (w 0xfc03a84168207 0x10e40c4846080eb 0xab45f782eb0792 0x2a840dd82310b9a)) (q (w 0xfc03a8b9d096e 0x73c287803e839f 0x1b3203ac075096e 0x2bdc157877f06be) (w 0xfc175816705a2 0x87c0b3407580ea 0x1d601f8075039f 0xfc17a8b5f01f1))) (q (q (w 0x35543b941f980ea 0x7e411dc7770ee2 0x62425841f980ea 0xbac40c877516a2) (w 0x1d2c2a0877f0236 0x7e422084e900b6 0x1d401f82f50c06 0x1d1a01fc03f080a)) (q (w 0x11c4007407589ae 0x1a1a0c4c4f5090a 0x1a820fcc2910806 0x30fc201863f029e) (w 0x7e4063843513be 0x87432d821707ba 0x10d418082fb03e2 0x2d439b41f98532))))) (q (q (q (q (w 0xab614f83fc816b 0x68a057c0af059d 0x1dfa171c26503b6 0x12ec00740b5816a) (w 0x9443338100862b 0x146c1ad81d8864b 0x1fda029c0530a32 0xce62c28bf31332)) (q (w 0x60428c83b90ac2 0x1084213858502be 0x300a1a0c03f115e 0xd6e01f834991fe) (w 0x13d406688a1022d 0x14bc1c385850e8e 0xfc1a0835b0e7a 0x169c1f383a8819b))) (q (q (w 0x216c35782330b5a 0xb3c3c1882d091a 0xfc213858506d6 0x1cf208bc0cd115e) (w 0x45c2ab852f0692 0x3a066c03f019a 0x16fc0fd846307d2 0x45e49784b7130a)) (q (w 0x122c11182270029 0x60428c85bf0c26 0x16c1a0c4270b0a 0xf62066c03f019a) (w 0xaa21a4c15d0b8e 0xbac136834900b2 0x1660ae85c70302 0x1614450808f001d)))) (q (q (q (w 0x17642468984811f 0x23c16785f5098a 0xe8429c83d50abe 0x109c1bf8a430b4e) (w 0x33401f82310b0a 0x33601f80cd0026 0x13ec2af83290fad 0xaa626f815b09f2)) (q (w 0x13d424d88a1001d 0x71c120825c8693 0x6140ad817d074a 0x1f32120c42709be) (w 0x154c1de815908ca 0x109c11f81810b3e 0xd6e066803f0c06 0x2ba154c4230551))) (q (q (w 0x2be1ad80cd06d6 0x33415482831321 0x2be057835b007e 0x1e0c21580ab1a69) (w 0x33401f835b015e 0x57611f815c815f 0x161421383a1011d 0x2ebc2c8408f8462)) (q (w 0x17341e186b88553 0x1b8400783e903f6 0x24bc08b82a90482 0x33401f8585084e) (w 0xfc0578013015e 0x2bac5448c9a815f 0x10d41c2884713be 0x7ee3bf80cd8532))))))) (q (q (q (q (q (q (w 0x1dcc3a587790672 0xfc0478737084e 0x3cc6c24241815e 0xbec169843114de) (w 0xd143bf886b0532 0x2d4c28c87f30eea 0x21840c087371806 0x109c2c2874b0ef2)) (q (w 0x2bc1208771007e 0x16fc1e184b08483 0x300c28c809f0dc2 0x24bc2c285010302) (w 0x1cdc21381170ee2 0x2bc01f82410026 0x205c02884fc815f 0x8fc0c0826705de))) (q (q (w 0xfc0578241884e 0xbfc69582fa807f 0x18a46a68c3f015f 0x3ac07780650c46) (w 0x8d21adc101020e 0x8dc36e4235858a 0x5842ba88ce858b 0x30bc3d243878592)) (q (w 0x18603086228737 0xd6c61f80bd1812 0xc0414a8bb705fe 0xe7e1c282a686b7) (w 0x27a41c28aeb0cc1 0x33c00f88c68743 0x14d401f401f8286 0xfc5a1835a819f)))) (q (q (q (w 0x50e1b5815f019e 0x28da1adca110165 0x1b7411f826f00d2 0x1e72034cb0f059e) (w 0x1a401387830536 0x31040e9819502e2 0x57c180828706b6 0x33c0a1803f06d6)) (q (w 0x1d407c406985a6 0x624369414386d6 0x9be27b874683a7 0x312c3c9818f1099) (w 0x129c587801f020e 0xac0a3879d15ee 0x32c53b8b43098e 0x33c301815f007e))) (q (q (w 0x7e034836b01f2 0x3e401384d304dd 0xa6a0c7c03f06d6 0xfc0c7879d097e) (w 0x1a400f836b01f2 0x131c4f4848e803f 0xa7432a8a1101aa 0xb64141815f0602)) (q (w 0x2ca034c01f05aa 0x1d4c059c301053a 0x7c01f80690f2e 0x3544f4897c80d3) (w 0xfc5088a01098e 0xa6e210818f82be 0x309c07c401f803e 0x1e0a00fc069003e))))) (q (q (q (q (w 0x1e54295842b082e 0x1a400f873b06fe 0x126c18a401f807e 0x100a034c9e309ea) (w 0x2b9c500435b8732 0xfc02d815f187e 0x8ac00b437f803e 0x17343a3850f002f)) (q (w 0x228a115c4b7007e 0x17e413981b903ea 0x185c2ec815f0c06 0x270430c85850456) (w 0x3e416988f1096e 0xfc00f837f00b6 0x7d625b89c08373 0x12143c288791851))) (q (q (w 0x12cc07c81250552 0x88e0e48c6f0446 0x3e41118a65059d 0x33c0dc81c903ea) (w 0x7e169801f00b6 0x9bc01f41b985fe 0x9be57b81668447 0x1d611188d700ea)) (q (w 0x6e403a829b0e75 0x88c14d84168447 0x1cea111c1b900ea 0xbac3a34273882e) (w 0x50e175814286ff 0x63a111c2230372 0xbfc139818f8856 0x3e2111c01f0446)))) (q (q (q (w 0x10ac00f822305fe 0x17e40eb85f4803f 0x18642c2822a83af 0xdfc25b89e303ea) (w 0x25c39f42238502 0x12dc30c8585012f 0x88c01f85cd002e 0x12dc30c858503ea)) (q (w 0x8ae5a88afa802f 0xe6c59e85b71891 0x1b1c5588a0d018a 0x57c399873f0456) (w 0x15ec0fa81c90446 0x3e425b86190b0a 0x7c0dc803f0856 0x3e425b80170a1e))) (q (q (w 0x7d600f842b0372 0x25e11182eb012d 0x45c29b82eb0dd1 0x14fa04bc03f012e) (w 0x25c08880b1027a 0x3e400f83c7007e 0x7e0fa81b90856 0xfc00f82370d8d)) (q (w 0x7e0fa82eb0372 0x7a058c94b059d 0xb541cf401f819e 0x2d0c108820d02be) (w 0x2be1d080ae819f 0xfc5a1842b02be 0x10ac01580cf0373 0x7d601f801f05ea)))))) (q (q (q (q (q (w 0x31d445f89df06b5 0x84410684e30532 0x2be5a180ae8457 0xfc00f822b03e9) (w 0x57c034856083eb 0xbd401581f50856 0x205c45c856080d3 0x10ac0af802b00d2)) (q (w 0x782034c1f505ea 0x195c06a84cb07ae 0x109206aca1113be 0x7d63a981e193be) (w 0x138c106821101aa 0x57c034801f007e 0x50c03a40698856 0x9cc034829b00eb))) (q (q (w 0x74c3d4406980d2 0x8e419a8d3c8287 0x51460a871d0b72 0x74c17b81b883a7) (w 0x7c01f820d0373 0xac01387bd0286 0xbd4034842b007e 0x8ae215872c83a7)) (q (w 0xcd6108820d03c1 0x8ac00f803f0ea6 0x10ac0af803f03a6 0xa6c139406980d2) (w 0x22c2034c06900ea 0x74e3de84c7091a 0x2c3c2508d230491 0xb3c0e986cf0596)))) (q (q (q (w 0x74e01f842b01f2 0x74c06a84e30e59 0x1e1c3c1820d0422 0x10ac0af806901f2) (w 0xfc29a801f007e 0xd242c682b480d3 0x33c05740d5961e 0x57c034801f0156)) (q (w 0x1aca057c03f0856 0x15bc2d583ed0406 0xfc27a88a1001e 0x33e2c2801f0416) (w 0x85406781b90f51 0xfc10680af00d2 0x10ac01f8027003e 0x80c3c240cf815e))) (q (q (w 0xfc05780cf0162 0x3e2057c42b00d2 0xaa03ac42b00ea 0x1d603a82f5015e) (w 0x1e5c0fa40af831e 0x1d400f8211041a 0x14043018147007e 0x10ac057878300d2)) (q (w 0xc0a034c03f0a6a 0xebc14081df08d6 0x7c01f820b0b9a 0x8d203ac069078e) (w 0xb1444380af8172 0xfc458823f0f52 0x1a425b83c700ea 0x45c581888280eb))))) (q (q (q (q (w 0x1d603480750b0a 0x1d43c28125059d 0x1eca03ac06900b6 0x29f2058c2811a46) (w 0xfbc271810d1726 0x2c445887b30d7a 0xfc10a820b0b9a 0x1a425b8075003e)) (q (w 0x78c05c895e8163 0x1c9c1f785ab110e 0x2c0c30c86bd102e 0x12dc0588585130a) (w 0xfc10a80690416 0x92203ac075003e 0x194417d8669050e 0x1d3c1678a0113ea))) (q (q (w 0x7c106821100ea 0x1a402d815f007e 0x16c11180f880eb 0x78203ac07500d2) (w 0x844106807516ae 0x7c02d815f007e 0x25c00b407580d2 0x276c57d86c6802f)) (q (w 0x17341e3850f075e 0x1bc25b801f0416 0x16c07c803f002e 0x272200bc06900ea) (w 0x2b0c1ed401f896e 0x16143f1803f037a 0x14dc00f885d096e 0x1a402d80f9022e)))) (q (q (q (w 0x1b3200bc01700ea 0x62445889e30496 0x30fc030810480d3 0xc9405e80618de6) (w 0xa645db8847086a 0x1a43bf874b0ef2 0x1bca03ac017007e 0x1943794097985e)) (q (w 0x25ba058c1070202 0x2840ca810b02e2 0x97c068815102ca 0x8fc1808287185e) (w 0x2bb2050c0b909c6 0x33e40084030876 0xbdc067837703f9 0x18cc31d80b10142))) (q (q (w 0x108401384e30f5a 0x1de416c89e905aa 0xbd405a81110e96 0x5c034877f0dae) (w 0x19439540a1807e 0x222032c1070202 0x49c0528123093a 0x6a044c0d10e56)) (q (w 0x219c0448a5b14d6 0x19405c825f027a 0x19443188639047e 0x32341068a5d050e) (w 0x28417f8b6705f6 0x4443a5877900ea 0x1dfc36b82f5016a 0x1d601f801700d2))))))))) (q (q (q (q (q (q (q (q (w 0x8fc32880af00c9 0x211c646820d004e 0x1d4169881705fe 0x1a43bf80b50dae) (w 0x1dcc17a874b0ef2 0xfc00b84210eee 0x8ec00b877311c2 0x8f45924065802e)) (q (w 0x2d9c2b886ad1632 0xb4c1778611102e 0x34a40c486cc80d3 0x20b416980690ee2) (w 0x1a62c2894b11ae 0x287203ac2d5054d 0xa6417d82d315c2 0x1dcc03280690efe))) (q (q (w 0x1941ab8017007e 0x19600b803f0ee6 0x238403280171ab1 0x222a032c0170ee6) (w 0x5c3bf8069975e 0xc030408980ca 0x21ac17d8bb7041a 0xfc00b874b0ef2)) (q (w 0x1941e381c90532 0x64c43540038112 0xfc14c886f0946 0xc00b87710112) (w 0xaa425988b08007 0x6bc04b88928113 0x3a04bc21516ce 0x8b4235847b075e)))) (q (q (q (w 0x18405d80b08143 0x2843668bcf13ce 0x1de42e680970d5a 0x2243bf86d70e96) (w 0x31bc01f80170006 0x2c6c0c1408980ca 0x1dc4258839301e2 0x123425c84b70966)) (q (w 0x5c3bc87770112 0xfbc40e408980ca 0x2d9c17f86ad0416 0x161401f861905a6) (w 0x19404480690efe 0x2f3c2854089802e 0x29d4551801b00c2 0x1dc436b80f111b2))) (q (q (w 0xc044848d096e 0x1d2c3bc80690efe 0x14d401f8065002e 0xe1435b4003807e) (w 0x6e4f488ed15d6 0x1d2c3bc8061976e 0x19601f80170ee6 0x1cdc0328a671025)) (q (w 0x19601f80170006 0x11ec044cbe7110d 0x2d4400783e902c6 0x1cdc2e682eb1032) (w 0x5c0018065007e 0x2a1c0c38868807f 0x12342df85c3002a 0x2d445298615001e))))) (q (q (q (q (w 0x24bc00f877105d6 0x19401f8585128e 0xe00b80030e6e 0xd141b488731531) (w 0x5e0358090802b 0x19c3148c790061 0x40408380ef01d6 0x11b4007401f9a9a)) (q (w 0xfe23f84f50063 0x166c53080151af9 0x10042068105020e 0x2d1c36e40658006) (w 0x82c02e81a28123 0x3a447c83d0812f 0xd1400a84450b36 0x47c15788ce8143))) (q (q (w 0x5b42c583f106be 0x15b40ab853b0b4e 0xfc479852106ca 0x2a840dd82310006) (w 0xc00a84ca814b 0x2c626d8506815f 0xca4283813706dd 0x55c27c84ff09b6)) (q (w 0x2bc63782270ada 0x1a4420f40af86c6 0x7c26583a7002a 0x2bc0a1835115c6) (w 0x10840af8603009e 0xc01f8aeb0ed2 0xafc0748090809f 0x2a8419081671772)))) (q (q (q (w 0x1ecc027874706fe 0x1d2027c003007e 0x85c1ee83df15f2 0x57c271821d0cb6) (w 0xc0417d81f10842 0x2f5a03ac4350532 0x1d6c3ab813b13be 0x332048c31b000a)) (q (w 0x1d4048842102be 0xc0417d81f1086a 0x13c210815f0532 0x6c420c82fc80eb) (w 0x2be2dc87fc8123 0x2ba05ac61b0a0e 0xd3c0bb85090ec2 0x160c0e48817016a))) (q (q (w 0x19dc3238603073e 0xe14575865f0d22 0x100405040af93d2 0x15ec05840a18006) (w 0x9145f885cb0163 0x13e205ac1c710d2 0x15b40ab85a90162 0x2bd41ea80b5044e)) (q (w 0x24405781ed0142 0x2bac4f486770cd6 0x10840af8401081a 0xe141b1800309c6) (w 0xbac15f830c8123 0x1b4c057c2311542 0x244050841f0e7a 0x1a4433b835f0c06)))))) (q (q (q (q (q (w 0x10840af8aeb0cbe 0x1b52048c9e9070a 0x40a050c73f015e 0x28404887330bde) (w 0x13e027807506be 0x2f437980170209 0x7c400f8435018e 0x1d614c886b05f6)) (q (w 0x1d4c3ce80918e76 0xc01f804f082e 0x41a027c42102be 0x70c275805d049a) (w 0xf542d48bd50abe 0x1ea43a382fb0996 0x28611384270f3a 0x19dc39587e10201))) (q (q (w 0x2b944f4883515d6 0xee442387330e7a 0x29bc5f882d30142 0x300c28c85bf09b6) (w 0x1614213808f0302 0x57c001803f009e 0x7e45ff404f8842 0x23cc1df852f014a)) (q (w 0x10840af8003007e 0xb4c42340a1809e 0x14640178ce114de 0x161404781811806) (w 0xfc02785210142 0x56451b402f8006 0x8fc15b851504ba 0x2434222404f8aa6)))) (q (q (q (w 0x1522050c4010a2a 0x28407a810b01be 0xbc287823f0aa6 0x109c08b402f8006) (w 0x29603980988143 0x14ec09880e100fa 0xbbc40b82eb00a2 0x15419e83e31822)) (q (w 0x11dc0c8892917ca 0x14622384010142 0x144289890d0599 0xdd42c5861308ee) (w 0x111c49481910142 0xbe0018401005e 0x2d5c210815f00c1 0x1e5c0a64055805e))) (q (q (w 0x105c39d82990ea6 0xfc02a879d005e 0x279c032403f8006 0x14d4037801b0002) (w 0x171202ac15f005e 0x297418082ff05b2 0x277c575837d0cc2 0x15203ec38513d2)) (q (w 0xfc0178b570842 0x29742738c0480ab 0xf6c45181970c72 0x54000804301a2) (w 0x110c08280650146 0x1b442b2873b110e 0x1d4c3cb8401081a 0x22c43ce806f07f2))))) (q (q (q (q (w 0x154017803f0006 0x19614f80e2802b 0x22c43ce87530f2e 0x5402a802f007e) (w 0x1cec4398812802b 0xbc01f806f002a 0x23b4017401580aa 0x540018c1101d2)) (q (w 0x3c23f8002802b 0xbe00a84bd0976 0x3c00184810229 0x5401784bd0976) (w 0xa1c1578516807f 0xdfc04782d102ce 0xfe017803f0e8e 0xbc027808f039d))) (q (q (w 0x105a017c003007e 0x5201fc015096e 0x1d4c048405591c2 0xbc00a84b700aa) (w 0xfa017c42102be 0x54246802f098e 0x9ec06f810a805f 0x183c24382d101ea)) (q (w 0x154c12084e112a6 0x12ec0078401054a 0xc0178015097a 0x30c24086d0805f) (w 0x12ec0078003110e 0x12dc02a802f097a 0x1204007403f802a 0x24403286d08123)))) (q (q (q (w 0x3a4409873b0056 0x12ec25e8003020a 0xbc03787530f2e 0xfc00a84b700aa) (w 0xfe0c08b52802b 0x13241eb836d014d 0x543df80ec80ab 0x293c02a40919686)) (q (w 0x19c0318091093e 0x540658385020e 0x1e0202ac0150c5e 0x1542634091911e) (w 0x29e0bd89ba80ab 0x2be4a88c431001 0xca409e836318fd 0x1d0c40d82550f4e))) (q (q (w 0x11d43ba40b18196 0x4410040b58f26 0xfac0074011924e 0x12dc02840cf87ca) (w 0x359c36d40518f8a 0x40e49d839081c3 0x29e13680a70619 0x32c42b883c11a71)) (q (w 0x4362008231014e 0x45e69c85ff0561 0xc34658826502a9 0x43449d8073022e) (w 0xfb45f0410d8462 0x15c418885990b56 0x45e65882e9060a 0x6ac1b1887f0f4d))))))) (q (q (q (q (q (q (w 0x26ec49d817b00e6 0x1df408b830d014e 0x248c1188133021a 0x234052410d84de) (w 0xaf425e82c107da 0xe445dc824703ca 0x1fc04c408d84d2 0x1fe15e83cf07da)) (q (w 0x162c0ec81090ea1 0x2a8430c85eb03ca 0x24ec039807f18a2 0xbac0e08133011a) (w 0x1f1463481670642 0x1e6c0868231111e 0xb2039c6db0186 0x248c0d2813300e2))) (q (q (w 0x109c11881810762 0x20843e1407180e6 0x23c3e2807100ff 0x3a038c6db00e6) (w 0x212039c48108de 0x223c3e24085811e 0x1e6c0388085011b 0xe145758a8280e3)) (q (w 0x19c075862b098e 0xf60808107007a 0x1b6c06187650f6e 0x223c3cd40858f36) (w 0x19dc09085bc811f 0xe1457589e9108e 0x29605e8099898e 0x1f140c480cd0f85)))) (q (q (q (w 0x1d143b287b7011e 0x1c603880850f36 0x23845a440cd910e 0x264c35d84f3055e) (w 0x1d1444787c505d6 0x2643e141098f36 0x4243b287b70906 0x1e6c04280cd017a)) (q (w 0xfdc1958418810b 0x26620884150bea 0x2143be8c0b00e1 0x26342ad820e80e3) (w 0x31c395814500de 0x1d14014807e810b 0x1d1466286db00e2 0x7642e7407f80e2))) (q (q (w 0x7940f380490136 0x4bc56683131962 0x24f45dc404987de 0x12dc050832105d6) (w 0x1246b6807f0f8a 0x1c466286db0186 0x3f203fc7450462 0x1a944b8409b8186)) (q (w 0x1fc037809b01d2 0x1d141f1812d0db6 0x152c3e1407f80e2 0x32c03887450052) (w 0x1b6a03fc07f0efa 0x1c43a2807f198a 0x26e457877c80ff 0x1c423a80b10ef9))))) (q (q (q (q (w 0x1b6c14b87e68143 0x26c038805100fe 0x1b6c14b80a10f86 0x11f4038405180fe) (w 0x26c23b80708143 0x144038c0a10f86 0x1fc03880e100fe 0x5cc0ff819880a3)) (q (w 0x1fe25a81c480e3 0x26e3e388af0f01 0x142050c35300a1 0x302c3ba40b193c2) (w 0x3345fc8090819b 0x2842a180b10123 0x247404840cd80a2 0x14405080cd10ca))) (q (q (w 0x33638d87928123 0x1dd46628a3b0d99 0x33142a586ec81c3 0xa400580e10196) (w 0x2e2a189e1019a 0x219448e8b730199 0x28402880910016 0x11dc4eb86c68017)) (q (w 0x1ba40a284750d1a 0x24439d89570e7a 0x2e05080510016 0x344c30b87fb0629) (w 0x38627a85e515ee 0x4a4356808511d9 0x32c5f3874b0eea 0x2474207815f110e)))) (q (q (q (w 0x28405880e10842 0x1cda005c0510016 0x1bc5d584490c3e 0x2144f086e8810b) (w 0x2e02880a10016 0x8ba042c8570d19 0xa1c4cd87810196 0x1dfa050cd271302)) (q (w 0x28404d88571816 0x357204dcd2706a6 0x14403780851ae6 0x244005805106a6) (w 0x11dc4eb86de8143 0x1eac23a81450d1a 0xd4c04d80a10f3e 0x286048800b00a2))) (q (q (w 0x2c63ba87bd1875 0x2fe446f80c31845 0xd4c04d80cd0162 0x2440508725010a) (w 0x2c02883530136 0x2465ae8ab6810b 0x22204dc74b03f5 0x2261a989e10312)) (q (w 0x224037861f0135 0xd4c4f0842102be 0x2e028800b010a 0x24741a9891f0199) (w 0x2e02889e10016 0x137c0c084230a31 0x126409c87b080a3 0x1f12042c00b0f1a)))))) (q (q (q (q (q (w 0x109c0c080591076 0x2c3c680850e8a 0x2c3c680f111da 0x2c64c878c80b3) (w 0x1d1402c851e810b 0x69202cc0850db6 0xa0c3c640898302 0x209204dc79b0016)) (q (w 0x2c3e1809b08ea 0x21604286da8143 0x1e32058c47708a1 0x1362066c00b10de) (w 0x215c05040b18162 0x33ac058405980b2 0x1f14042812b0106 0x1bc1f7823300b2))) (q (q (w 0x26c066805d1ada 0x168469c40598016 0x287c2c78d388107 0x1e3a041c083102e) (w 0xd4c02c40858616 0x2c8c094890e8137 0x3e4042835f0d9e 0x28602c800b0e72)) (q (w 0x1dc405089250f05 0x221a050c0590016 0x26c3c4874f014a 0x2c02c80850142) (w 0x150c6858784814b 0x284042829916f2 0x1dc405287830136 0x1e12042c00b00b2)))) (q (q (q (w 0x2c042891d078a 0x21c404d400b80b2 0x7dc286400b8016 0x2c3c2c7821880b3) (w 0x11c02f408588fe 0xd3c0318372808f 0x28602a800a8137 0x32c0618b8b0ee5)) (q (w 0x11c0cb40a5910e 0x1954126866d0c52 0x2d5c29a830f0bf2 0x189c3d940478016) (w 0x33601487388163 0x41c080845d0ca1 0x15043bf40e18522 0x3f60bd826681f3))) (q (q (w 0x1e02066c0cd0f1d 0x3e2084c0cb08ea 0x354c5c1410d88ea 0x47e6ba805e822f) (w 0x48636a88270d69 0x47a091cc5f04a1 0x27c400b40fb81f6 0x49e0ff801e823f)) (q (w 0x1e1a09bc5b30821 0x4e6005879500aa 0x2c3b980550ee1 0x1ed401787868287) (w 0x1e7c02a8790805f 0x1e520a3c00b0006 0x171c13f4155911e 0x11640d2802d0816))))) (q (q (q (q (w 0xb60c084270462 0xb40abc88f0e75 0x58c00e8ca482c7 0x55421381810e52) (w 0x1ccc4a18ca482c7 0x109c0c0872902c6 0x1e720aac155005a 0x5560aa8163911e)) (q (w 0x20ac6a681370745 0x1cec09bcc010cd2 0x50c02a802d0196 0x267400581550272) (w 0xa43b1873e80ab 0x45208cc7b30232 0xc8c23a811588ee 0x11e209cc119005a))) (q (q (w 0x109c0c081558e52 0x1d1c065813682db 0xb409c816d0efe 0x1b3a09bc0550232) (w 0x3343c7894308fa 0x15408c8181026e 0x1afc02e831680ab 0xd40d98c01020e)) (q (w 0x2c00a87290f8e 0x4de2068181084e 0x4dc3c783390f21 0x2c0178147084e) (w 0x1ed400a8786805f 0x1e440aa87c6826f 0x4dc21383410302 0x57c0058055005e)))) (q (q (q (w 0x1f1c00a878e805f 0x108414980b080ab 0x209c35e41398016 0x8c466286dd0092) (w 0x4e43ce87eb02ab 0x10840588427013e 0xfa09cc00b005e 0x2c421387c711b6)) (q (w 0xf0a01fc00b0842 0x179c00787470b7e 0x1e7449786e10026 0x1f1c2c28051007e) (w 0x27c05884270272 0xbe005802f0842 0x359c36a84830141 0x1e5201fc787005e))) (q (q (w 0x262a01fc03f0232 0x65c1ed8171068a 0x1bc462a813d0652 0x14603785350ad2) (w 0x117a04fc4830da5 0x1bc5ab8535176e 0x2c0a288e510ee 0x2c028809f0233)) (q (w 0xbc05280a11ace 0x144005409f807e 0x29408c8784814b 0x27e01f802f013e) (w 0x130c037861f0169 0x27c00580510232 0x1ca01fc02f007e 0x359c36e87b3036a)))))))) (q (q (q (q (q (q (w 0xfc3c7879d0142 0x4643d44073805e 0x1ce01f802f00e6 0xf8c0968719110d) (w 0x27e3c781150e8e 0x1bc04f861f0efd 0xfe017803f00e6 0x5402881190f55)) (q (w 0xbc01f8055026e 0xbc0a383070016 0x1ce005803f00aa 0x5402884750e49) (w 0x1c84034409f8016 0x1cc04f81250f22 0x2c01f813700aa 0x214c3b7403f805e))) (q (q (w 0xbc438803e80d3 0x1e0c01683aa805f 0xfe017888f0f2a 0x176c5078c5d0331) (w 0x11e2ed804680e7 0x32c06380bd0232 0x69c0af8073020e 0xbc01f853500de)) (q (w 0x67439c403f8016 0x124090409f8016 0x2861188cc5005a 0x20402984df02dd) (w 0x1ec0898317013a 0x1a9c1f782330256 0x23fc394805d00d6 0x2fbc3638107084e)))) (q (q (q (w 0x1cfc19187370196 0xfc017809f0142 0x11a01fc02f10ae 0x2f40638073034e) (w 0x1bc29a81070196 0xfc01781190016 0x12ac034403f82be 0xfc5fa831d01e2)) (q (w 0x1d2400a8738807f 0x21840168790808f 0xb60058047084e 0x543b687bf00c1) (w 0x14e005802d06aa 0x4b41f18c0b0f01 0x14c3cf8d670dbe 0x11c1aa8015005a))) (q (q (w 0xb6005803f026e 0x14e3c180150f3d 0x1a63c4874f00e9 0x1ce0e388491a9d) (w 0x543b687bf00e9 0x532034c00b00d2 0xa640348b57183e 0xbc005802d05ea)) (q (w 0xd4044402d807e 0x109c11887b516be 0x1e52034c7b50e92 0x1b5203dc3270506) (w 0xa0c03d873f198a 0xb401f8c9900d2 0xd1c1c98b348103 0x123425c842d001e))))) (q (q (q (q (w 0x4c3a087330b26 0xa0c03d8081125e 0x2c6c078885300d2 0x1972009c02d007e) (w 0xc0421a80bd05b2 0x2ddc03189df05f6 0x3c443788d910a6 0xb401780130532)) (q (w 0x29a009c02d10e2 0x3a4244802d9962 0x8c40888b470266 0xbe5c584011246) (w 0xc441358b750509 0xc142b881290ffe 0x1ac053802d0d62 0x32c080810701d2))) (q (q (w 0x248c01784550286 0x1e743c1873b0462 0x4c28085cd111e 0x552017c6030016) (w 0xa8201fc02f0052 0x2c23c8c3d075a 0x1d1c08687330986 0xbc0af809f007e)) (q (w 0xcb4007402f8026 0x7ac23f846d0126 0xb449183050ae2 0x40435f80e9014e) (w 0x100428e80351802 0x540148147081a 0x15402383550462 0x2ba016c00b005e)))) (q (q (q (w 0x157424f89e9070a 0x176c3a6402f8bb6 0xbe0af830f005e 0x14340b8849f11a9) (w 0xbc18d831f168a 0x4c016800b0a52 0x15fc17089be807f 0x1a42ca80e080d3)) (q (w 0x21ec1d983e080f7 0x1cac1a7809b16ee 0x195432886730c52 0x20600580690a52) (w 0x31c05e830f0e9a 0x57c01f875300f6 0xfe01685db0026 0x191c03d831b040d))) (q (q (w 0x1a4083865100c6 0x2c29482910b2a 0x3314366406982be 0x72407484068113) (w 0xc3c34f808116ee 0xf8c096812f0d92 0x31c06180bd0112 0x27c0af80690196)) (q (w 0x17cc009803f0986 0x1d0403d403f805a 0x11dc39d40698e66 0x30c01787370d8e) (w 0xfc39980690196 0xf2016c02d0026 0x2c00a87bf0eda 0x33140248524805f)))))) (q (q (q (q (w 0x11c118802f0f3e 0xbe0058355002a 0x13c201ec12d07c5 0x1e7c4f4838515d6) (w 0x2f43c086df007a 0xbc06580c70186 0xd5400a876d0f7e 0xb6005802d008e)) (q (w 0x20aa017c1ff1515 0x57c0058529024e 0x1d2a01fc013005a 0x2d0c034c76908ea) (w 0xfe447803f0ea6 0xf441a7835100bd 0x1ee328866d0c52 0x19b4314834f00bd))) (q (q (w 0x14a403d86548103 0x2c294802f00f7 0x32c0af875d0512 0x1d72017c0bd018e) (w 0xb401f802f052a 0x1a43a9402f8026 0xfc065888f005e 0x1422017c02d10ae)) (q (w 0x7bc0f986410a8e 0x3ac57182ff0c52 0x18c033801f0de6 0x2c2948101020e) (w 0x2c015879e803f 0x4c6a6801e8057 0x2c017814b005a 0x1d3c00a876c803f)))) (q (q (w 0x7c416a807a807f 0x1a6005830105f6 0x226005801505d9 0x51c0658069115a) (w 0x15406380bd0986 0x2c0a5803f003a 0x19941b1808480d3 0x72c36080890f22)) (w 0x1a414a80ad0602 0xfc00e84c3028e 0x7600580550296 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17114497145),(4,1805979735667294212),(5,983093),(6,6912925781),(7,14631420108),(8,136903627268137),(9,835637),(10,17114521721),(11,19949084011750379718066185),(13,477434891244740612),(14,2555890650323272158497835185405973),(15,387345855394676756),(19,1026874047126208553),(20,16980385985),(21,8265006105427889094709),(22,47283295395880),(23,69824760160296),(24,139102516789452),(25,1031430429486719028),(26,139649050722388),(28,9298122889581065871412),(29,563016480653484061),(30,1013428127954116765),(31,69277353427011),(32,257522056684557140159210258461),(35,864760405808562240),(36,123708011577489),(38,12751806599),(39,76170259695045615181791272),(40,1139537714686664745),(41,1008875593884500054),(42,1134976383652405334),(43,140200685658164),(44,4095645615356193062959),(45,123703179010133),(47,97926828761958441661038596),(48,477434891244838953),(50,4612163436276135305245),(54,69826370871355),(56,4685941425711475925000),(57,567044850234571724130826436780),(58,4612163436276135403560),(59,563005483926134801),(60,869298094659207340),(61,20106723626705877624966715837033627652),(62,4612163453318632841257),(63,1013432526336352469),(64,8214633412140627463025912738545668),(65,1148557009845133432),(67,33551602465282556351012870),(70,139654620708961),(71,136354475270264),(72,564566552341264233518515536020),(74,1013430327178879126),(75,747687701385641993),(76,309521885748574978510229438484),(84,57179973910569),(85,15504023604),(87,21103644623547587729727411729937678380),(88,1035945570361876582),(89,37782842955543044707188777),(91,7748474770410060284051),(102,1013427572224737344),(103,123709689569425),(105,86321663205428),(106,1148557008570081332),(107,117107988783156),(108,86321663090740),(109,1117016417008885846),(110,117108525670452),(111,117107988668468),(113,3911007016939986165789),(114,4685968447862754230310),(115,1026939476591665204),(118,58280626528322),(124,1013426472713093184),(125,2109618213084866745056321056448516),(126,104465551450152),(127,71334814684527579455152304),(129,77078171553861656569118760),(132,9372085523853691232277),(133,9798992004),(135,1148541614534811808),(139,57180443664405),(141,38085775548871432930517058),(142,125907034619956),(143,25692108857730273085030409),(145,563009331076177940),(146,1139536614907363414),(154,4464566976134622248968),(157,544992186539229222),(160,3837377666631099293704),(164,4649124498760406679617),(165,69277353599062),(167,10773348923201055662084),(168,10773348927599370608644),(169,95118829191208),(170,9298172429176966389800),(171,123158188253248),(172,90718635196456),(173,125905154768936),(174,1148544911524921384),(175,876630),(176,125905692565556),(177,138553498525820),(178,125905155432500),(179,140203169161404),(180,119687567144357779625836585),(181,1026915284114505769),(188,88859885123832280323784710),(189,11745419304),(190,127008761045032),(191,11208286248),(192,15503515688),(194,127008962355252),(197,1035923583015108649),(198,2555858464184223903071265800699922),(205,468400752277356551),(207,140200685862964),(208,106115557081140),(210,1044931881714614312),(212,1044926384022028328),(214,1044931881580167208),(218,127008962699471),(219,1031441424602669108),(223,139101174472756),(227,12483674284),(232,4362584109),(234,1062975419294580776),(235,8389607469),(237,12819341489),(238,4612235524109293625421),(244,15053115179580162408514),(255,572014334193311791),(258,140202632167596),(260,12013690932),(265,309521885895968766771362668552),(269,106114751782952),(271,106115556081704),(272,139103590424753),(274,1116978477548609544),(276,106115556941876),(280,12953460776),(283,5704589341),(287,1466420),(288,140203235115048),(289,68177841971287),(299,66525822763049),(300,103366039732276),(301,103366039601204),(302,97867541938228),(303,846774597487591476),(304,103365100077108),(305,572025879065714767),(314,125906698272808),(315,3837377684774383484973),(316,125907034955828),(318,9408708776786176303238),(321,794711),(327,139102516093015),(328,68723436593172),(341,307041168527758110209454997532),(342,68725181521949),(345,103915527053364),(346,139100905914420),(347,9298118361792853803060),(348,106115557072948),(349,136904298905686),(350,9408956492909435781240),(353,69827377504285),(355,139099831173160),(356,139100905775156),(358,9408969986661927780404),(359,138552828133500),(363,69823350923293),(365,572025879065534511),(369,7047507506656709771304),(370,15101239502),(371,68177841807427),(380,563017027993190445),(389,139104932773974),(396,32039855016569794759639046),(401,8302003224200056979520),(408,8449581681490282053765),(410,37782842955543044707196969),(411,125904013918248),(413,65289927318506257505091704),(417,69827377872919),(422,8523620411),(424,66527366520839),(425,2039848),(426,117656200593472),(428,8707800048278948495422),(430,1121514519010517044),(432,106114416033844),(433,15638241320),(434,126459139006569),(437,8322211925),(446,15053020595190753755202),(448,1031448572635545640),(449,32039855016569795229794345),(450,794701),(451,76473007492139706985095220),(452,136904567357480),(453,544992185599828009),(454,9408879932815282184399),(455,11140587543),(462,1144039658134085701),(465,314473646126955815360006520848),(467,1769950940997263366),(471,631424381922875744841203294249),(472,127005405282344),(475,4095636590562067726380),(483,140202833797292),(485,4095636603756207259692),(493,66525151658025),(497,123709488275616),(510,68725181480989),(511,14757823148216879308818),(524,32946918338680239438708780),(525,140204511338671),(532,314468809648950143341558071337),(533,6980034645),(535,9408960999258379182132),(537,66527634972742),(539,8523409190181766955072),(544,8301998720050741059670),(550,963825851366547497),(551,136904231780439),(555,1144032512986611838),(557,1842020080779960361),(562,8560140528398481260584),(579,12751913012),(585,7010555472814518886440),(592,1139536064413335652),(608,12953321524),(624,15436906723),(641,4501505510174121058354),(647,140202632290356),(648,468430991934496847),(650,105563183808564),(654,9372085517256621465621),(662,56630687858729),(674,1144000075715485737),(679,963886875604164694),(681,118206560108584),(682,9335016377178527531072),(684,14905541226988472623148),(690,117110941655092),(691,37480722140570883134464046),(700,1135037413527748797),(704,490925348289355796),(705,1648386740299874350),(711,140204712779965),(714,572025875709927444),(719,14429765779),(721,4021858611570007154696),(740,118210721669252),(774,57181383213061),(782,1751936540138848260),(785,1787965337157812228),(788,1823994134176776196),(789,1842008532686258180),(794,3252501),(799,3252517),(801,3350821),(803,3252519),(804,1139533865389334624),(805,3350823),(807,1787960941393371154),(808,1783483730447679532),(810,1819512527466643500),(811,1842030525603495980),(816,14942340130748496445506),(817,139098758217780),(818,1139536064412590180),(822,3318085),(827,14610298737421724516418),(836,4686036001857030864941),(838,138555176222816),(860,9150598488138068787264),(864,544994935452770340),(875,68723839180841),(881,55531042111529),(883,12684615745),(890,3911007016939986165764),(911,136903560691796),(917,218257487486980),(920,6936444201607079952436),(942,8523358268),(947,1116972980930379896),(965,69825901322327),(996,69823350825001),(998,12617809972),(1000,69827377741886),(1001,56631627538517),(1007,139098758094900),(1011,8523849788),(1012,1013427027032145948),(1020,8486529217774857560160),(1023,139104060145843),(1024,262470492037476332793191841836),(1026,139098758209588),(1027,117110606028852),(1028,6510329935),(1033,140200685781044),(1034,97868145918004),(1035,17114325164),(1039,8523538497),(1044,69827377504315),(1045,8523358256),(1047,76169411045731338307141684),(1048,2150190453584585897409895756611588),(1056,103366039478324),(1058,9150431820312004722740),(1063,116557896908809),(1064,11745280052),(1075,468430988847120391),(1079,712712),(1080,712745),(1082,69827377741871),(1083,55528894308390),(1090,1117016416941883512),(1091,335892),(1092,8523849836),(1094,55530035380265),(1095,1040481),(1096,544991085953859592),(1097,2751643665),(1098,1031422181135917108),(1099,1237012),(1100,68727664648261),(1103,1139547607807819828),(1106,139101174136884),(1109,139101174267956),(1114,5704589317),(1121,1139538264443338916),(1124,959364588843016244),(1126,1139534413668286492),(1137,1220630),(1142,335894),(1143,8523620439),(1145,1135033558257049705),(1146,1031422181739896884),(1150,137454121820307),(1155,563016480653484084),(1156,1126026365982359730),(1160,972895731307806868),(1161,68723839205405),(1164,8523669591),(1165,4058752127208035762198),(1166,2040037),(1167,16711950551),(1168,1139548705977974836),(1170,16711950549),(1171,2040039),(1173,14362534021),(1177,139648044269620),(1180,468429892288282644),(1181,1117010915222388856),(1190,584376917884760118676025540660),(1198,11141300276),(1201,105011884302430),(1202,4612154448319676448820),(1203,572025879132758024),(1204,56631157776406),(1206,140200686010534),(1208,1013431976379195542),(1210,139105000005820),(1212,56630687973398),(1215,1139534415144861780),(1220,1139528367763800092),(1223,1130533264211607716),(1226,6571775565707734361445624574967812),(1230,123159664648278),(1234,11946737727),(1239,69827377684545),(1247,69827377872958),(1250,1135032458745126981),(1263,8389140539),(1264,16711868629),(1267,2751700997),(1270,8523620443),(1271,6912925715),(1272,696339),(1274,32039670463553517516062761),(1275,468429892288651341),(1276,495453140528414807),(1277,6308945990),(1278,8523595835),(1280,218258762907689),(1286,8389091357),(1287,69827176046639),(1289,69825296998447),(1290,486445391383175204),(1292,1220616),(1296,37480722203628425615786028),(1298,6778740821),(1302,3984965149810598518789),(1305,1220649),(1307,1135025313731870844),(1311,563007134804648013),(1320,69825297129531),(1322,1139533859148005463),(1325,468396903785209861),(1328,207993875794555024665588318212),(1334,57177826205732),(1341,69826370846779),(1357,999917878961684551),(1362,12684107838),(1365,139103590383803),(1373,122408425186410819356295234),(1375,6375858184),(1384,563017030409134125),(1386,139654890217658),(1393,468430992873889839),(1396,47834460635158),(1400,68726255427661),(1415,140204712960188),(1416,722988418703555085364703068164),(1421,745559),(1427,6778691613),(1442,69827377520690),(1447,5839020054),(1451,8120721449),(1459,35738288988177),(1467,180241),(1473,6979870728),(1502,69825498636373),(1505,8523726935),(1511,68723839320093),(1515,32038674249289998237229062),(1516,5704491030),(1517,1008926177124515936),(1530,8523538514),(1543,55531914207237),(1558,106114818867350),(1563,69825297096763),(1565,1139536056761974812),(1568,35737148137501),(1580,1639370194458083389),(1583,68726724984883),(1586,1116978477548609557),(1591,17114579116),(1593,88859885128367218314510359),(1598,1148557009844371508),(1608,5839167517),(1611,9371981942711529709673),(1615,118478567708927282362253318),(1621,1824004582758588422),(1634,15101075613),(1638,1008892084881104917),(1656,1044962118283944007),(1663,1842008535035191302),(1683,136904567349461),(1697,14905446628856040898589),(1700,8523143429417253658646),(1706,6913007703),(1713,139652339056681),(1718,136349106503689),(1725,262463238002875734110222065670),(1729,712721)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2756143 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x25fc00580150211 0xbd402a801d0056 0x7c03a80cb0016 0xb4017814b007e) (w 0x1e7200ec00b0026 0x5543a3401f94aa 0x2c00f80f9051e 0x19b4031805e803f)) (q (w 0xae31d86410c3a 0x14344bc8043010d 0x94c2dc85bb13f2 0xd2c2198529029e) (w 0x10ac00f402d8016 0x143200fc00b0a52 0xa8c2dc89f9010e 0xdc4012825504a6))) (q (q (w 0x10cc294800100ce 0x9600582910696 0xb415185810245 0xa4408d80250056) (w 0x27bc294842b0696 0x52400f40258016 0x246400580251aaa 0xeec02c818c803f)) (q (w 0x25e448d85b707f6 0x27bc1a5852912d2 0xe9c64f40258016 0x31c01280f301f6) (w 0x10ac1a58919003e 0x160a00fc00b0a52 0x192c5eb86970b2a 0x1434639829103ee)))) (q (q (q (w 0xb9c5a7811713f2 0x7c1bd8005063e 0x14a400e834b0866 0x221c002c00b0026) (w 0x29ec1ff8502803b 0xd3c00482df13fa 0x7a2004c5e30472 0xe5407789fd19fe)) (q (w 0x1ec004825707b6 0x2f406380cb020a 0x2d5c0af806f00e2 0x202004c00b0a52) (w 0x14a4418865510ee 0x32c037800b16ae 0x181200fc0bd018e 0x17c2828607157e))) (q (q (w 0x33fc127866f0b6a 0x219c0cb8a15039a 0x2409f85a314da 0x1bc5ab80c70196) (w 0x152004c00b0a52 0xd5400a87810a3a 0x1e7a015c0cb0016 0x1b7c3c0803d00c2)) (q (w 0x2d5c1aa8047002a 0x240a580c30196 0x8340cc402d8016 0x2d5c294801f1062) (w 0x2f4063806f0016 0x7c14486f4803f 0x52c0638b57005a 0x93a00fc00b0012))))) (q (q (q (q (w 0x8440e6802b18be 0x7c09f85a314da 0x4c294801d0012 0x26002806f0016) (w 0xe543c5845b06f9 0x95c2888b570a5a 0x2c1a584330a52 0x740788024803b)) (q (w 0x14004800b16ae 0x202433040058026 0x261c289ed1576 0x3c2bc84b501fd) (w 0x3d41238c2c8017 0x4e23f8030801f 0x763c980290f51 0x1dca00fc0cd0f05))) (q (q (w 0xa43cf402581f2 0xae02a801f002a 0xb63d580150f09 0xbe36880290d8d) (w 0x1e22018c24302bd 0xa3c07c403d8486 0x7e324801f00b6 0x15fc0b982e101c9)) (q (w 0xac02340438a56 0x1b7c00a86ce8057 0x17e001878080b3 0x1863c180db0e71) (w 0x1e12031c4410e71 0x5ec17940678a5e 0x10242cf80b704d2 0x43c1724069848e)))) (q (q (q (w 0x5f4039838080eb 0x1426f8185036a 0xa0c447805480e7 0x23cc29a80728103) (w 0x221c05d807a80e7 0x13c0ff828b13ce 0x20ac3ae81d10f66 0x1b7403980ab05ba)) (q (w 0x10343c7805508ee 0x1e7417a87bb0ed2 0xe3a027c0050102 0xadc17d810102fe) (w 0x9d419b82870172 0x8c07d4073800a 0x14b4443834b020a 0x2c4479807300de))) (q (q (w 0x138c02784210156 0x13e0028769081a 0x8fc08e81b7146d 0x1402787470f1e) (w 0x1d1c210803880e7 0x13e0028073009e 0x1ce002841d04bd 0xad400285c910a1)) (q (w 0x7542e3833f00e6 0x56c2b483631186 0x402039c04f000a 0x2e40bd82fb071e) (w 0xcdc2aa8287056a 0x56c03988ab04ea 0x1ce002804f081a 0x31046a1855905f5)))))) (q (q (q (q (q (w 0x263e48b570012 0x16fc4a6816100f1 0x6fc55589750ffe 0x1e600285690442) (w 0xa1c16480e300b1 0x8fc44380b904be 0x1e44478035008e 0x13c147840d0062)) (q (w 0x140398b57002a 0x310416b807a8063 0x28c24186d113ce 0x1bc2068887020a) (w 0x1e5400a879f16ae 0xc3203cc47500a2 0x20611081bf04f2 0x1e5402180790e76))) (q (q (w 0x57c23a80510f3e 0xa3c00a80730062 0x2622018c005009e 0x1552004c28f0012) (w 0xf403980090102 0x14018804f081a 0x2c3c2c780128013 0xa3c01880090f22)) (q (w 0x4943c14009809e 0x13c14780310012 0xd74008833a8013 0x1f0c2248389047e) (w 0xcc2009c0050012 0x11d43cd403181be 0x4c06a808c807b 0x2401e80050012)))) (q (q (q (w 0x1f12009cd270026 0x4c3c688ef0106 0x1f0c01e80090f86 0x972004c91d0012) (w 0xc2009c20901ae 0xc8c39c4031800a 0x4e0028012807b 0x1fa021c4370e75)) (q (w 0x13e2238971012a 0x10641cb88990151 0x14d42ed888903ae 0x8c28283da80a3) (w 0x14d41a1801b14b6 0x14200dc8ed110e 0x1bc4b384c70922 0x76c02640738a6a))) (q (q (w 0x1360bf81a50352 0x1e64898097020d 0x42c026c3630099 0x9d411f81b70026) (w 0xd0a03fc00502b6 0x296c1ed81790a0a 0x34400080230042 0x194405186350c8e)) (q (w 0x1b5c3e48829020a 0x14037815f110e 0x11dc00d873a8003 0x2420680010e7e) (w 0x1594088815f0156 0x6e002807f16ae 0x2d5c0af807d00a5 0x6c0048565008e))))) (q (q (q (q (w 0x6e23b800500fe 0x57c032800100b1 0x3dc085402196ae 0xd8400781b70047) (w 0x1b3c36380658066 0x11a03ec005047e 0x23b403980e9023a 0x1ce0028b5709c6)) (q (w 0x13c01880f50045 0x19439d4023888e 0x8e002823f0046 0x1cac1098a0d0ca1) (w 0x4bc08289e70d5e 0x1ce403885db0982 0x8c3c383550f06 0x1bc055800900e6))) (q (q (w 0x8403e800516ae 0x24206815f0036 0x14d403f887100fe 0x1343b3400980fe) (w 0x56c13a8013036e 0x6e0028009047e 0x2e40db893b0a29 0x6c037823f020e)) (q (w 0x1400482f50f1a 0x30b40db893a8047 0x1e3401187450066 0x260028009047e) (w 0x247400488710035 0x17d462c85f88013 0x8e00282588037 0x121a018c00504b9)))) (q (q (q (w 0x1412d404d800a 0x19600282b8809f 0x982039c00504bd 0x1406e407d800a) (w 0x20600280d680ff 0x8fa041c00501bd 0x140a84085800a 0x2260028164810f)) (q (w 0x198a046c0050591 0x143e64093800a 0x26e00287de812f 0x68204ec0050565) (w 0x14409409f800a 0x29600284c08143 0x20ba053c0051029 0x1415a40ad800a))) (q (q (w 0x2d600288448163 0x225205bc00510a1 0x1439840bd800a 0x31e00282cc8187) (w 0x2292065c0050c9d 0x1445540cd800a 0x35e00280e681a3 0x10ba06dc0050555)) (q (w 0x1428740dd800a 0x3860028a6081bf 0x2322013c005004d 0x1442040e3800a) (w 0x39e00288f481cb 0x227a075c005120d 0x1449040f3800a 0x3fe0028b1081f7))))))) (q (q (q (q (q (q (w 0x31f2084c0051265 0x14402410d800a 0x44e0028806821f 0x9e202bc00500ad) (w 0x1428a4115800a 0x2ae00280aa822f 0xe208cc00512b9 0x1415b4039800a)) (q (w 0x34e00280d28237 0xca090c00512c9 0x140cf4033800a 0x49e00282288247) (w 0x56a06cc00501b1 0x1408e4129800a 0x4ae0028158823b 0x9d2096c00502a5))) (q (q (w 0x1419b4133800a 0x4e600282c6826f 0x87a09fc0050aa5 0x141ae4143800a) (w 0x35600280d4828b 0xe1a0a3c00502b9 0x141204149800a 0xa3414e83ca800b)) (q (w 0x5363f387d1137e 0x10a206cc0d90215 0x176c16e82f913be 0x1461bc8050829f) (w 0x190c315817501fd 0x6e347801a82a3 0x54e06480bf02a1 0x1df20aac68d0f85)))) (q (q (q (w 0x14c3cd405f80be 0x1e34001879082b3 0x11e023874482b7 0xfd40aecc650821) (w 0x5ec23241618f1a 0x6b20b2c3630162 0x82c083805d06c6 0x4cc14381290602)) (q (w 0x42a0b6c1370172 0x4dc04280e701a6 0x27c0bd81a4826f 0x1cdc1b1816f8462) (w 0x5b409981290012 0x50c0b2874682e7 0x5b40998129010a 0x4dc1fe86c682cb))) (q (q (w 0x4cc143813f0286 0x4de0b2817302da 0x1d140018bbd0e91 0x4dc39c81730012) (w 0x4cc1b1816f0e76 0x59648e816d0252 0xd8c1a9816f0d71 0x5b409981290012)) (q (w 0x1dca094c165026e 0x2406a8781111e 0x65c4ca806c8267 0x54409e807b0cde) (w 0x2ec03987c91882 0x1bc44380b90182 0x10840af808509c6 0x14ac06a87810e96))))) (q (q (q (q (w 0x1b3405587770252 0x1b9c004813308fa 0x243bf80d50f02 0x1cc48e877c80e7) (w 0xa7c00040738012 0x1ddc29584210fce 0x4a4039805f0156 0x1ce48e80090efa)) (q (w 0xf4c1a2832b07b5 0xe4c5ed83e70116 0x15f433b408b8252 0x5240e3808b0f2a) (w 0x15ec24684a508e2 0xa2c0368a510da2 0x1ac4500842904e2 0x8440b1888f0ea6))) (q (q (w 0x1d744158b670416 0x2ac210815f05ba 0x10a2045c12900e6 0x1d944158211069a) (w 0x1e6c210815f0252 0x3b2045c08b00e6 0x564039815f007e 0x1f12060c4210116)) (q (w 0x30406ac7c301aa 0xc641ed408b8116 0x3fc2be84a50a0a 0x10a4320806d14a2) (w 0xb7407781d10c52 0x14ac210815f09c6 0x2fc0378105116a 0x1ecc0398129110e)))) (q (q (q (w 0x1a7a036c0ab0ed2 0xa2c2348359019e 0x2d9c10586510bc6 0x20ac3ae8a0103a2) (w 0x1cc210815f05ba 0x1f245ab856908fa 0x1b6045806d0252 0x11f4060cc65110d)) (q (w 0x1b43e1812900e6 0x11f42a2406d8116 0x1084004800300aa 0x1b4094808b00e6) (w 0x221a036c06d01aa 0x532045c1291956 0x22c433819b05ee 0x194431f80870caa))) (q (q (w 0x17e445a842102be 0x20a436b85db09c6 0x21e09480730f92 0x1e00380cb1689) (w 0x1b5c3e48651010e 0x10840af81291052 0x14ac3ad8a00810f 0x1b5c3e48651010e)) (q (w 0x4a403988290156 0xbfa043c42102be 0x27d450089df02d2 0x57c039803f0dae) (w 0x1b404381290842 0x10840af8334807f 0xfc094806d0eca 0x57c09480b300e6)))))) (q (q (q (q (q (w 0x1d94039806d0842 0x1f1201fc91d007e 0x4a405587b50716 0x2672036c00900be) (w 0x24167881f024a 0x57c0a74073807e 0x207c3b840878252 0x22c3a780868117)) (q (w 0x1cc4d78009007e 0x1cc438815a80e7 0x2474094803f0012 0x42c51980bc807f) (w 0xcc007804d01ee 0x1cdc3b88073822a 0xfc09480850012 0x22e01f8156810f))) (q (q (w 0x1ce094808500e5 0x22c039854f0f05 0xba045c15f0012 0xfc094847d046e) (w 0x54c083402f8986 0x1bc4b380510036 0x176c094852b09c6 0x1ccc39f802f0e8e)) (q (w 0x18c01f80ab00e6 0x4a2017c03f0012 0x24ec0738c65110e 0x1d143c68115009a) (w 0x214043808b005e 0x21c4094402f807e 0x2f6402c402f805e 0xaf42b5898e80c7)))) (q (q (q (w 0x2ac0c580df0836 0x22408a82670252 0x3dc08580bd006e 0x214019800f023a) (w 0x42c07380630f8a 0x3c08e80e901ee 0x2140ad80470066 0x24017805f007e)) (q (w 0x2d4093815c8067 0xc3a2811d00ae 0x17c019806d07ea 0x247401f8009005e) (w 0x44c072810a8013 0x204041810a805f 0x20c09580308067 0x20407a8116806f))) (q (q (w 0x21409f80370216 0xe5c2528a20807f 0x28b461b83b50152 0x38406d860d0666) (w 0x1d740778d7b0002 0x4143e4888702be 0x6297806f0282 0x1e6c3c18753007e)) (q (w 0x2444787930ee6 0x1ce4013803e808f 0x2402387370e76 0x1f4450980da808f) (w 0x42a031c1cd14a2 0x2002036c10f0136 0x176c1468af1141e 0x12b4252806d0f3a))))) (q (q (q (q (w 0x20ac3ae81cd00c6 0x1d4c3c9811105ba 0x102031c009027e 0x1fe43ca813b06ce) (w 0x3a408c81710302 0x1b446668101020e 0x1d4c3c9815f00c6 0x74421440418012)) (q (w 0x1d4c031ca5105ba 0x19dc4fb86e280e7 0x20650084ad094a 0x1d4c3c9815f00e6) (w 0x11c44780410a6a 0x267404781570012 0x11e095807c8083 0x21409f8143005d))) (q (q (w 0x42c0418046805f 0x4ac007810a808f 0x11a007c13f025a 0xbc3b940478226) (w 0x422039c041111e 0x414041c0b901d2 0x1cc043c06f110e 0x34c06c40738c06)) (q (w 0x22401d86d08113 0x3c068807d0f3a 0x223c3c9813f0286 0xee00480730082) (w 0x1e72045c009004d 0x26e004879301d6 0x33409e80b91271 0x1e4c298809b01a2)))) (q (q (q (w 0x104039803b0116 0xee047899d0012 0x51419d404186a6 0x1ce22485cd010a) (w 0x2401d844901ae 0x23e01380408117 0x149c090409b8012 0x10401d89270f2a)) (q (w 0x2a60048793065e 0x2a43ce8a190125 0x104045877300de 0x3334443408b8136) (w 0x22c00880730ee6 0x4601d809b0082 0x24008808f0f05 0x5fc05880468023))) (q (q (w 0x23bc008403b82f6 0x1d1414787468083 0x22e053816a80e7 0x1ea201cc0390f85) (w 0x23e00487a70cca 0x3c448c8d490f29 0xdc085817f0956 0x21c404280410022)) (q (w 0x44210845301ae 0x246400840938012 0x10404989270f2a 0x2ba467889be8127) (w 0x99c13582d301d2 0x148429a87f90302 0x24c3b9836b0856 0x2402080850022)))))))) (q (q (q (q (q (q (q (w 0x249c00687948137 0x1dcc008809b0f36 0x47a008c0410126 0xb4c17f81d103fe) (w 0x40408380e904d2 0x4fc03686d3018a 0x1dd404283650eae 0x7439e878508ea)) (q (w 0x14043d480110986 0x31461d401d8012 0x1dd400e8041910e 0x1ea400884c308ea) (w 0x2f64369401d8012 0x4fc08c806d01d2 0x10400487a90302 0x11d43ba801d0f42))) (q (q (w 0x1ea43c280110986 0x247c3d3401d8012 0x443c2801d0083 0x2494250401d8012) (w 0x1ea400e8421011e 0xfa00ec0090022 0x1e143ba84770042 0x1caa010c00905ea)) (q (w 0x194404c81050192 0x26fc17c80170afa 0x1d5c16e882b13e2 0xb6c41485db0f46) (w 0x741b280110042 0x6a00bc0090a02 0x1bc32b896700a2 0xb6c1b280170dae)))) (q (q (q (w 0x176c3d187571052 0x5e0048501003a 0x1ac5bb8083020d 0x1cf4052812f0d66) (w 0x4430180170037 0xb0c36940178012 0x86004801108ee 0x2ddc17f82f90745)) (q (w 0x46413380e905a6 0x2142ed87a30302 0x7441480170f42 0x843ba814f0012) (w 0x2400e87a30eae 0x2400886030036 0x2400887850082 0x5c4d7801c802f))) (q (q (w 0x4bc6c186b28037 0x4400d873d014a 0x200200bc009002e 0xeec252814d03ba) (w 0x20ac4df87d1141e 0x176c568882905ba 0x204031401b802e 0x1dfc4e280c2803b)) (q (w 0x1d7414382f5007e 0x2422010c009002e 0x3d42cf80fb0302 0x4e4072810b0812) (w 0x1060048085027e 0x863ae82870042 0x57c5ab801d0001 0x5c2978021002e))))) (q (q (q (q (w 0x283c00386508003 0x2b4441589df0036 0x57c003c0170bb6 0x1fa439b40018002) (w 0x21c017803e8037 0x442618603004a 0x8601f8736803b 0x50c4278a1900f9)) (q (w 0x8c4017800f0092 0x2b52010c0110042 0x41c05d807b04e2 0x2142e58689181e) (w 0x100427084dd00e2 0x1cdc021803d0036 0x57c00884c30c06 0x240378b570be6))) (q (q (w 0x133c54d888c8037 0x2e407489110652 0x111c1f18887020a 0x7a44b1402580de) (w 0x3a403b862b009a 0x1ab44f380bb01de 0x4bc3668887020a 0x6c01280a5198a)) (q (w 0x740108b5700de 0x5c0af80010022 0x1d1c59388cc8037 0x1b7200ec011002e) (w 0x745938029198a 0x6c00b80010022 0x14bc00d801701d6 0x24e44bf4001802e)))) (q (q (q (w 0x25c027813d0172 0x443c786e7010a 0x2400b800100ce 0x6c3c480068037) (w 0xec2003c0010e72 0x41417f805d0416 0x99c169826b01d2 0x18200dc0850302)) (q (w 0x130c000800705ea 0x1d12000c5cd0022 0x319444b400781e6 0x2c4046877d016e) (w 0x55448f8041007e 0x7617a80110986 0x11d448f80c10ef9 0x74261815508fa))) (q (q (w 0xa4003401d8022 0x130c0008155003a 0xc2c3c640078022 0x442618155000e) (w 0x1a408540078002 0x4fc044893b003b 0x4ac552807c8043 0x1d1416e80890042)) (q (w 0x443018cc5027e 0x43b2814e8043 0x1df466287450042 0x57c003801108ee) (w 0x8943be40218002 0xc24233800a804b 0x35c19d80e508e6 0x35b40128401088e)))))) (q (q (q (q (q (w 0xb0c3a280a5025e 0x4404280210db6 0x2400385f30002 0x1e32003c011123e) (w 0x4400380010576 0x1ca003c81f0003 0x130c07c801f0072 0x2ba005c05b0842)) (q (w 0x42558b1b13fa 0x8618e8bf4803f 0x7a012c5511785 0x13740ee82630d12) (w 0x5c01280210bb6 0x21d41db401f8002 0x12ac5e189fb13fa 0x16dc34440218002))) (q (q (w 0x400f8bf50042 0x2c00b852f002e 0x2e0008011000e 0xa400fc81f0e89) (w 0x26bc00884c302aa 0x21ba010c0010016 0x1d1411880491ada 0x4008800b0042)) (q (w 0x2404580308043 0x4bc44986ba804b 0x44078801f014a 0x2e00580210002) (w 0x14b4000401f86a6 0x1b5200bc017065e 0x5c39f8cc51922 0x7c492871f000e)))) (q (q (q (w 0x1084008800b124e 0x50c02340018002 0x42c06388fc800f 0xec40b82668017) (w 0x21402a87910272 0x5fc08d40118002 0x5e042826b022e 0xbec18083990acd)) (q (w 0x4f414386c109da 0x40405c8031009e 0x44147801701d2 0x23c26e852315c6) (w 0x4604282f5007e 0x5e04282f101f9 0x1e2005c0330015 0x1fc01986df02fe))) (q (q (w 0x21401a80310172 0x2b200fc001081a 0x9ac13380e911c6 0x5c071800b02fe) (w 0xdc00885f3003e 0x21428084e105ea 0x5ec4d240118012 0x10414380b105f6)) (q (w 0x115c00e401f810a 0x76000813f0112 0x1f4328828704ed 0x7400c812b0c46) (w 0x16404489f113be 0x2b8c00f87c7055a 0x10ac3c8813f06a2 0x1db43d58c9709ba))))) (q (q (q (q (w 0x4402f80030f7e 0x24000850105ea 0x4b417180968023 0x9ac133804b102e) (w 0xdc071800b02fe 0x40a005c017010a 0x43e2812d0256 0x22404e807c8033)) (q (w 0x1b6c59387a6803b 0x56c09f8019003a 0x1f14005805f002e 0xbd428084e10022) (w 0x17a00bc0090002 0x443e2800b001a 0x5c17a850109c2 0xa006c0090002))) (q (q (w 0x427087b50016 0xbd4006801b0012 0x42c02582e28023 0x5e04280130046) (w 0x443e280050f61 0x161a98001001a 0x5fc10d82e90925 0x25c009810b013e)) (q (w 0x1d2402f8035006e 0x360008085000a 0x3c06880eb0f8d 0x1f14297842b06aa) (w 0x3400287490f56 0x5a006c0090002 0x99c1358817025a 0x3e04280370302)))) (q (q (q (w 0x13840058057000d 0x24006805f001e 0x50c0b340078002 0x10340018745028e) (w 0xd4c002800d000e 0x1e4388026800b 0x1e7c005c009000a 0x21c4029400d8002)) (q (w 0x240038001000a 0x21bc3c14007800a 0x1bc005879b13c2 0x9a003c007000a) (w 0x1dcc38f800b8842 0x14004800700be 0x25404840078002 0x358c0048401088e))) (q (q (w 0x41c05c810501d2 0x1e04000800500de 0x1ea007c001000e 0x1e1c26e8ae3181e) (w 0x41c08280a31706 0x1bc01681410296 0x400480050a6a 0x11dc5e786ce8023)) (q (w 0x4e00a861905a6 0x5e2c28075099e 0x161400b84cd0025 0x15400a89df0022) (w 0x4003800f08ea 0xeba008c00510e2 0x4c4442822d071a 0x249423b83c707c6))))))) (q (q (q (q (q (w 0x21c40024013800a 0x249400880130f1a 0x46003800f05ea 0x4e02f891f0e3d) (w 0x4600080070022 0x1bc00a886f06a9 0x9200ac001000a 0x37c01984b71256)) (q (w 0x543a280a100ae 0x4c0028085124a 0x40038011001e 0x40138158800f) (w 0x1a007c0050012 0x10ac0074011881a 0x1c3e287ab0a62 0x4e00480050002))) (q (q (w 0x27d433f8b6707c1 0x4d405f80450c46 0x27dc4488141020a 0x1b8c037832f110e) (w 0x14c400984c3116a 0x1db43d587490f8a 0x400380050f7e 0x4843e140138012)) (q (w 0x1e9c299832f021a 0x4400280070006 0x1a009c0130012 0x2c002401582c2) (w 0x247c3cf400b8012 0x2e00980010016 0x140428a33014d 0x2c00980dd18de)))) (q (q (q (w 0x11343c2400b8012 0x2400380050016 0x1a005c00510e2 0xbd400540138fa6) (w 0x1eac00187a6802f 0x6600080090022 0x1bc51281350705 0x9c0158a3f073a)) (q (w 0x1db43e285310856 0x1400380190f7e 0x1600b80090002 0x25b4175805704f9) (w 0x49c0058005010a 0x324400740198016 0x1400180190db6 0x2d2003c011000e))) (q (q (w 0x21425b820500ca 0x1c00180570142 0x3e008800b000a 0x140018cc50029) (w 0x44005800f000e 0x37a002c9270007 0x2c001800901ba 0x400b8355001a)) (q (w 0x1eac00987b4800f 0xc2278006801b 0x247c00140078022 0x341aa400f800e) (w 0x3c0048001000a 0x134406f4001802e 0x2c00085d30246 0x3000e))))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h12 h15 h16 h28 h36 h44 h58 h59 h64 h76 h81 h91 h92 h100 h110 h120 h122 h123 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
  have u56 := (R u120 Z2859 120)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2756143 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1166 85),(R u121 Z2093 121),(R (R Z3206 u122 122) u128 128)⟩,⟨Z287,(R u85 Z1490 85),(R u110 Z2373 110),Z3694⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z1632 u16 16) u28 28) u64 64) u160 160),Z2594,Z4020⟩,⟨(R u91 Z971 91),(R u101 Z1890 101),(R Z2829 u56 56),Z4123⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1217 120),Z2170,Z3319⟩,⟨Z406,Z1517,Z2394,Z3898⟩,⟨(R u15 Z743 15),(R u101 (R u65 Z1692 65) 101),Z2647,Z4040⟩,⟨Z1028,(R u101 Z1934 101),(R u120 Z2892 120),Z4141⟩⟩,⟨⟨(R u1 Z92 1),(R u121 Z1268 121),(R Z2220 u123 123),Z3495⟩,⟨(R u12 Z470 12),Z1541,(R Z2432 u79 79),Z3941⟩,⟨Z896,(R Z1760 u100 100),Z2682,Z4073⟩,⟨(R u85 Z1066 85),(R u101 Z1985 101),(R u121 Z2940 121),Z4161⟩⟩,⟨⟨(R u12 Z149 12),(R (R Z1340 u92 92) u122 122),(R u110 (R u101 Z2311 101) 110),Z3560⟩,⟨(R Z506 u76 76),(R u15 Z1573 15),(R Z2537 u81 81),Z3981⟩,⟨Z927,(R Z1815 u100 100),Z2770,Z4092⟩,⟨(R u85 Z1108 85),(R Z2035 u56 56),(R u57 Z3117 57),(R u85 Z1108 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1171 85),(R u121 Z2106 121),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z323 u5 5),Z1501,(R u110 Z2377 110),Z3810⟩,⟨Z650,Z1646,(R (R Z2616 u59 59) u179 179),Z4025⟩,⟨(R u91 Z982 91),(R u101 Z1895 101),(R u120 Z2839 120),Z4127⟩⟩,⟨⟨(R u65 Z62 65),Z1222,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u1 Z421 1),Z1521,(R u15 Z2400 15),Z3904⟩,⟨Z817,Z1712,(R u36 Z2655 36),Z4044⟩,⟨(R Z1039 u92 92),(R u110 (R u101 Z1939 101) 110),(R u120 Z2908 120),Z4146⟩⟩,⟨⟨(R u65 Z115 65),(R u121 Z1280 121),Z2252,Z3505⟩,⟨(R u12 Z474 12),Z1545,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3947⟩,⟨Z901,(R u36 Z1771 36),(R u120 Z2691 120),Z4078⟩,⟨Z1076,(R u101 Z1996 101),(R u121 Z2944 121),Z1076⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u110 Z2358 110),Z3613⟩,⟨Z512,(R u91 Z1584 91),(R (R Z2562 u58 58) u178 178),Z3990⟩,⟨(R Z931 u81 81),(R u36 Z1825 36),(R u120 Z2790 120),Z4099⟩,⟨(R u85 Z1112 85),(R u120 Z2051 120),(R u121 Z3138 121),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1193,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3257⟩,⟨(R (R Z379 u16 16) u136 136),Z1507,Z2385,Z3820⟩,⟨Z671,(R Z1656 u128 128),(R (R Z2620 u59 59) u179 179),Z4029⟩,⟨Z999,(R u101 (R Z1904 u69 69) 101),Z2849,Z4132⟩⟩,⟨⟨(R u65 Z67 65),(R u120 Z1226 120),Z2198,Z3388⟩,⟨(R u65 Z443 65),Z1530,Z2409,Z3909⟩,⟨(R (R Z824 u76 76) u79 79),(R u36 Z1727 36),Z2662,Z4049⟩,⟨(R u21 Z1046 21),(R u37 Z1960 37),(R u57 Z2923 57),Z4151⟩⟩,⟨⟨(R u65 Z125 65),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R Z2273 u76 76) u100 100),Z3521⟩,⟨Z484,Z1551,Z2468,Z3952⟩,⟨Z908,Z1782,(R u37 (R u21 Z2716 21) 37),Z4084⟩,⟨(R u21 Z1080 21),(R u101 Z2000 101),(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R u21 Z1080 21)⟩⟩,⟨⟨Z173,Z1447,(R u110 Z2365 110),Z3645⟩,⟨(R u15 (R u12 Z519 12) 15),(R u91 Z1597 91),Z2577,Z4001⟩,⟨Z936,(R (R (R u36 Z1842 36) u44 44) u164 164),(R u120 Z2794 120),Z4114⟩,⟨(R u21 Z1131 21),(R Z2059 u100 100),Z3155,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨Z35,(R Z1206 u56 56),(R u110 Z2156 110),(R (R Z3262 u123 123) u128 128)⟩,⟨Z402,Z1513,(R u15 Z2389 15),Z3854⟩,⟨(R (R (R Z697 u16 16) u46 46) u142 142),(R u37 (R u1 Z1666 1) 37),(R Z2642 u123 123),Z4035⟩,⟨(R (R Z1014 u28 28) u148 148),(R u37 Z1911 37),Z2858,Z4136⟩⟩,⟨⟨(R u65 Z71 65),(R u57 Z1242 57),Z2211,Z3418⟩,⟨Z459,Z1537,Z2416,Z3913⟩,⟨(R u21 (R u1 Z847 1) 21),Z1737,Z2675,Z4069⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1971 37),(R u57 Z2927 57),Z4157⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1336 u92 92) u122 122),(R u37 Z2287 37),Z3545⟩,⟨Z502,(R u15 Z1561 15),(R Z2486 u128 128),Z3956⟩,⟨Z923,Z1809,(R u101 (R u85 Z2742 85) 101),Z4088⟩,⟨(R u85 Z1103 85),(R u36 Z2022 36),Z3105,(R u85 Z1103 85)⟩⟩,⟨⟨(R Z270 u5 5),(R u85 Z1475 85),(R u110 Z2369 110),Z3668⟩,⟨(R (R Z560 u76 76) u79 79),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2589 u122 122),Z4013⟩,⟨(R Z962 u27 27),(R u37 Z1875 37),Z2804,Z4118⟩,⟨(R u21 Z1144 21),(R u57 Z2074 57),(R (R (R (R Z3181 u46 46) u58 58) u64 64) u190 190),(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1167 85),(R u121 Z2096 121),Z3211⟩,⟨Z288,(R u85 Z1493 85),(R u110 Z2374 110),Z3703⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1634,Z2606,Z4021⟩,⟨Z972,(R u101 Z1891 101),(R Z2830 u56 56),Z4124⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1218 120),Z2185,Z3321⟩,⟨(R u1 Z408 1),Z1518,(R u15 Z2395 15),Z3900⟩,⟨(R (R (R u15 Z745 15) u16 16) u143 143),(R u101 (R u65 Z1698 65) 101),Z2649,Z4041⟩,⟨(R Z1036 u92 92),(R u110 (R u101 Z1936 101) 110),(R u120 Z2904 120),Z4142⟩⟩,⟨⟨(R u1 Z102 1),(R u121 Z1271 121),(R Z2221 u123 123),Z3496⟩,⟨(R u12 Z471 12),Z1542,Z2435,Z3943⟩,⟨Z897,(R Z1761 u100 100),(R u120 Z2684 120),Z4074⟩,⟨(R u85 Z1068 85),(R u101 Z1986 101),(R u121 Z2941 121),Z4165⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u91 Z1379 91),(R u101 Z2313 101),Z3598⟩,⟨(R Z507 u76 76),(R Z1575 u27 27),Z2541,Z3983⟩,⟨Z928,(R u36 Z1819 36),Z2771,Z4093⟩,⟨(R u85 Z1109 85),(R u120 Z2045 120),(R u57 Z3118 57),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,Z2112,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z336,Z1503,(R u110 Z2379 110),Z3813⟩,⟨(R (R Z666 u69 69) u79 79),(R Z1653 u92 92),(R Z2617 u179 179),Z4026⟩,⟨(R Z985 u81 81),(R u101 Z1896 101),(R u120 Z2840 120),Z4128⟩⟩,⟨⟨(R u65 Z63 65),(R u120 Z1223 120),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u65 Z434 65),Z1525,(R u15 Z2401 15),Z3905⟩,⟨Z818,(R u36 Z1723 36),Z2656,Z4045⟩,⟨(R Z1040 u92 92),(R u110 (R u101 Z1940 101) 110),(R (R u120 Z2909 120) u128 128),Z4147⟩⟩,⟨⟨(R u65 Z116 65),Z1288,Z2255,Z3506⟩,⟨(R u12 Z475 12),Z1546,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3948⟩,⟨Z903,(R u36 Z1773 36),(R Z2697 u100 100),Z4081⟩,⟨(R u21 Z1077 21),(R u101 Z1997 101),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u21 Z1077 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u110 Z2359 110),Z3635⟩,⟨(R u15 (R u12 Z513 12) 15),(R u91 Z1586 91),(R (R Z2563 u58 58) u178 178),Z3995⟩,⟨(R Z932 u81 81),(R u36 Z1828 36),(R u120 Z2791 120),Z4100⟩,⟨Z1128,Z2052,(R u121 Z3143 121),Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1194,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z3258 u123 123) u128 128)⟩,⟨Z394,Z1510,(R u15 Z2386 15),Z3821⟩,⟨Z688,(R (R Z1657 u92 92) u128 128),Z2630,Z4031⟩,⟨Z1001,Z1905,Z2850,Z4133⟩⟩,⟨⟨(R u65 Z68 65),(R u120 Z1227 120),Z2200,Z3412⟩,⟨(R u65 Z446 65),Z1532,Z2411,Z3910⟩,⟨(R (R Z825 u76 76) u79 79),(R u36 Z1728 36),(R u36 Z2663 36),Z4065⟩,⟨(R u21 Z1050 21),(R u37 Z1961 37),(R u57 Z2924 57),Z4152⟩⟩,⟨⟨(R u65 Z126 65),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z2274 u76 76) u100 100),Z3522⟩,⟨Z491,Z1553,Z2470,Z3953⟩,⟨Z920,Z1785,(R u37 (R u21 Z2719 21) 37),Z4085⟩,⟨(R u21 Z1081 21),Z2009,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R u21 Z1081 21)⟩⟩,⟨⟨Z179,(R u21 Z1449 21),(R u110 Z2366 110),Z3661⟩,⟨(R u12 Z521 12),(R Z1603 u79 79),Z2583,Z4003⟩,⟨Z943,(R (R (R u36 Z1843 36) u44 44) u164 164),(R u120 Z2795 120),Z4115⟩,⟨(R u21 Z1133 21),Z2064,Z3158,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1213,Z2158,(R Z3263 u123 123)⟩,⟨Z403,Z1514,Z2390,Z3866⟩,⟨(R u110 Z706 110),(R u37 (R u1 Z1672 1) 37),(R Z2644 u123 123),Z4036⟩,⟨(R (R Z1015 u28 28) u148 148),(R u37 Z1915 37),(R u120 Z2886 120),Z4138⟩⟩,⟨⟨Z88,(R u57 Z1245 57),Z2214,Z3488⟩,⟨(R u12 Z460 12),Z1538,Z2420,Z3915⟩,⟨(R u21 (R u1 Z849 1) 21),Z1755,Z2677,Z4070⟩,⟨(R u85 Z1060 85),(R u37 Z1972 37),(R u57 Z2928 57),Z4158⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1337 u92 92) u122 122),(R u37 Z2291 37),Z3546⟩,⟨Z503,Z1562,Z2488,Z3958⟩,⟨Z924,Z1811,(R u101 (R u85 Z2745 85) 101),Z4089⟩,⟨(R u85 Z1104 85),(R u36 Z2024 36),(R u57 Z3106 57),(R u85 Z1104 85)⟩⟩,⟨⟨Z284,(R u85 Z1482 85),(R u110 Z2370 110),Z3670⟩,⟨(R u12 Z567 12),(R (R (R (R Z1629 u16 16) u28 28) u64 64) u160 160),(R Z2591 u122 122),Z4015⟩,⟨(R u91 Z967 91),(R u37 Z1878 37),Z2806,Z4119⟩,⟨(R u85 Z1156 85),(R u57 Z2076 57),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190),(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1168 85),(R u121 Z2100 121),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z293,Z1496,(R u110 Z2375 110),Z3756⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),Z1635,Z2613,Z4023⟩,⟨(R u91 Z979 91),(R u101 Z1892 101),(R u120 Z2837 120),Z4125⟩⟩,⟨⟨(R u1 Z45 1),Z1219,Z2188,Z3322⟩,⟨(R u1 Z411 1),Z1519,(R u15 Z2398 15),Z3901⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u101 (R u65 Z1703 65) 101),(R u36 Z2650 36),Z4042⟩,⟨(R Z1037 u92 92),(R u101 Z1937 101),(R (R u120 Z2906 120) u128 128),Z4143⟩⟩,⟨⟨(R u1 Z103 1),(R u121 (R u91 Z1274 91) 121),(R Z2222 u123 123),Z3500⟩,⟨(R u12 Z472 12),Z1543,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3944⟩,⟨Z898,Z1765,(R u120 Z2686 120),Z4076⟩,⟨(R u85 Z1073 85),(R u101 Z1987 101),(R u121 Z2942 121),Z4166⟩⟩,⟨⟨(R u12 Z155 12),(R u91 Z1384 91),(R u101 Z2322 101),Z3602⟩,⟨(R Z508 u76 76),(R u91 Z1580 91),Z2548,Z3987⟩,⟨Z929,(R u36 Z1821 36),(R Z2776 u56 56),Z4097⟩,⟨(R u85 Z1110 85),Z2046,(R u121 Z3132 121),(R u85 Z1110 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1187,Z2117,Z3251⟩,⟨(R (R Z352 u69 69) u79 79),Z1504,Z2382,Z3816⟩,⟨(R (R Z668 u69 69) u79 79),(R (R Z1654 u92 92) u128 128),(R (R Z2618 u59 59) u179 179),Z4027⟩,⟨Z989,(R u101 Z1898 101),(R u120 Z2841 120),Z4130⟩⟩,⟨⟨(R u65 Z64 65),(R u120 Z1224 120),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3328⟩,⟨(R u65 Z440 65),Z1527,(R u15 Z2402 15),Z3907⟩,⟨Z819,(R u36 Z1724 36),(R u36 Z2657 36),Z4047⟩,⟨(R Z1041 u92 92),Z1958,(R (R u120 Z2910 120) u128 128),Z4148⟩⟩,⟨⟨(R u65 Z117 65),Z1305,Z2261,Z3517⟩,⟨Z478,Z1547,(R u110 Z2462 110),Z3950⟩,⟨Z904,(R u36 Z1774 36),Z2700,Z4082⟩,⟨(R u21 Z1078 21),(R u101 Z1998 101),Z3052,(R u21 Z1078 21)⟩⟩,⟨⟨(R u36 Z160 36),(R (R (R u91 Z1392 91) u92 92) u123 123),(R u110 Z2361 110),Z3639⟩,⟨(R u12 Z516 12),Z1588,(R (R Z2565 u58 58) u178 178),Z3997⟩,⟨(R Z933 u81 81),(R u36 Z1831 36),(R u120 Z2792 120),Z4101⟩,⟨Z1129,(R u120 Z2053 120),(R u121 Z3144 121),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1199,(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R Z3259 u123 123) u128 128)⟩,⟨Z400,Z1511,Z2387,Z3823⟩,⟨(R (R (R Z694 u16 16) u46 46) u142 142),(R (R Z1658 u92 92) u128 128),Z2639,Z4032⟩,⟨(R (R Z1011 u28 28) u148 148),(R u37 Z1906 37),Z2851,Z4134⟩⟩,⟨⟨(R u65 Z69 65),(R u120 Z1228 120),Z2203,Z3415⟩,⟨(R u65 Z447 65),Z1533,Z2413,Z3911⟩,⟨(R u21 (R u1 Z836 1) 21),Z1729,(R u36 Z2667 36),Z4066⟩,⟨(R u21 Z1052 21),(R u37 Z1969 37),(R u57 Z2925 57),Z4153⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2275 u76 76) u100 100),Z3524⟩,⟨Z492,(R u15 Z1556 15),(R u110 Z2472 110),Z3954⟩,⟨Z921,Z1791,(R u37 (R u21 Z2720 21) 37),Z4086⟩,⟨(R u21 Z1083 21),Z2011,(R (R (R Z3102 u92 92) u122 122) u123 123),(R u21 Z1083 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u21 Z1458 21),(R u110 Z2367 110),Z3663⟩,⟨(R u91 Z554 91),Z1606,Z2586,Z4006⟩,⟨Z946,(R (R (R u36 Z1844 36) u44 44) u164 164),Z2797,Z4116⟩,⟨(R u21 Z1140 21),(R u57 Z2067 57),(R (R (R (R Z3179 u46 46) u58 58) u64 64) u190 190),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1215 120),(R u110 Z2161 110),Z3317⟩,⟨Z404,Z1515,(R u15 Z2391 15),Z3868⟩,⟨(R u110 Z710 110),(R u37 (R u1 Z1677 1) 37),(R Z2645 u123 123),Z4037⟩,⟨Z1016,(R (R Z1931 u46 46) u166 166),(R u120 Z2889 120),Z4139⟩⟩,⟨⟨(R u1 Z90 1),(R Z1256 u27 27),(R Z2217 u123 123),Z3489⟩,⟨(R u12 Z462 12),Z1539,Z2425,Z3916⟩,⟨Z883,Z1757,(R u120 Z2678 120),Z4071⟩,⟨(R u85 Z1062 85),(R u37 Z1974 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4159⟩⟩,⟨⟨Z141,(R (R Z1338 u92 92) u122 122),(R u110 (R u101 Z2304 101) 110),Z3547⟩,⟨Z504,(R u15 Z1563 15),(R u57 Z2490 57),Z3959⟩,⟨Z925,(R Z1813 u100 100),(R u101 (R u85 Z2746 85) 101),Z4090⟩,⟨(R u85 Z1106 85),Z2026,(R u57 Z3111 57),(R u85 Z1106 85)⟩⟩,⟨⟨Z285,(R u85 Z1487 85),(R u110 Z2371 110),Z3689⟩,⟨(R (R (R (R u12 Z586 12) u16 16) u28 28) u140 140),(R (R (R Z1630 u16 16) u64 64) u160 160),(R Z2592 u122 122),Z4017⟩,⟨Z969,(R u37 (R Z1888 u5 5) 37),Z2823,Z4121⟩,⟨(R u85 Z1157 85),(R u57 Z2080 57),(R u110 Z3192 110),(R u85 Z1157 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u85 Z1170 85),(R u121 Z2102 121),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),Z1500,(R u110 Z2376 110),Z3757⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),Z1640,(R (R Z2615 u59 59) u179 179),Z4024⟩,⟨(R u91 Z980 91),(R u101 Z1894 101),(R u120 Z2838 120),Z4126⟩⟩,⟨⟨(R Z61 u130 130),(R u120 Z1221 120),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u1 Z414 1),Z1520,Z2399,Z3903⟩,⟨(R (R (R u15 Z747 15) u16 16) u143 143),(R u101 (R u65 Z1704 65) 101),Z2651,Z4043⟩,⟨Z1038,(R u101 Z1938 101),(R (R u120 Z2907 120) u128 128),Z4145⟩⟩,⟨⟨(R u1 Z104 1),(R u121 (R u91 Z1277 91) 121),Z2250,Z3501⟩,⟨(R u12 Z473 12),Z1544,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3946⟩,⟨Z899,(R u36 Z1770 36),Z2688,Z4077⟩,⟨(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1995 101),(R u121 Z2943 121),Z4167⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R (R (R u91 Z1389 91) u92 92) u123 123),(R u110 Z2356 110),Z3610⟩,⟨(R Z511 u76 76),Z1583,Z2560,Z3989⟩,⟨(R Z930 u81 81),(R u36 Z1822 36),(R Z2777 u56 56),Z4098⟩,⟨(R u85 Z1111 85),(R u120 Z2047 120),(R u121 Z3137 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1188,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),Z3253⟩,⟨Z369,Z1506,Z2383,Z3817⟩,⟨(R (R Z670 u69 69) u79 79),(R (R Z1655 u92 92) u128 128),(R (R Z2619 u59 59) u179 179),Z4028⟩,⟨Z992,(R u101 Z1901 101),(R u120 Z2842 120),Z4131⟩⟩,⟨⟨(R u65 Z65 65),Z1225,Z2197,Z3375⟩,⟨(R u65 Z441 65),Z1529,Z2403,Z3908⟩,⟨Z823,(R u36 Z1726 36),(R u36 Z2661 36),Z4048⟩,⟨(R u21 Z1045 21),(R u37 Z1959 37),(R (R u120 Z2911 120) u128 128),Z4149⟩⟩,⟨⟨(R u65 Z118 65),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2271 u76 76) u100 100),Z3519⟩,⟨Z479,Z1550,(R u110 Z2465 110),Z3951⟩,⟨Z906,(R u36 Z1775 36),(R u37 (R u21 Z2710 21) 37),Z4083⟩,⟨(R u21 Z1079 21),(R u101 Z1999 101),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u21 Z1079 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R (R u91 Z1393 91) u123 123),(R u110 Z2362 110),Z3641⟩,⟨(R u15 (R u12 Z517 12) 15),(R u91 Z1592 91),(R (R Z2567 u58 58) u178 178),Z3999⟩,⟨(R Z934 u81 81),(R (R (R u36 Z1839 36) u44 44) u164 164),(R u120 Z2793 120),Z4102⟩,⟨(R u21 Z1130 21),(R u120 Z2057 120),(R u121 Z3150 121),(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z1205 u56 56),Z2147,(R (R Z3260 u123 123) u128 128)⟩,⟨Z401,Z1512,Z2388,Z3825⟩,⟨(R (R (R Z695 u16 16) u46 46) u142 142),Z1659,(R Z2641 u123 123),Z4033⟩,⟨(R (R Z1013 u28 28) u148 148),(R u37 Z1908 37),Z2852,Z4135⟩⟩,⟨⟨(R u65 Z70 65),Z1235,Z2205,Z3417⟩,⟨Z455,Z1536,Z2414,Z3912⟩,⟨(R u21 (R u1 Z842 1) 21),Z1732,(R u120 Z2674 120),Z4068⟩,⟨(R u21 Z1057 21),(R u37 Z1970 37),(R u57 Z2926 57),Z4156⟩⟩,⟨⟨(R u65 Z128 65),Z1322,Z2276,Z3525⟩,⟨Z495,Z1557,(R u110 Z2474 110),Z3955⟩,⟨Z922,Z1808,(R u101 (R u85 Z2736 85) 101),Z4087⟩,⟨(R u21 Z1085 21),(R u36 Z2016 36),(R (R (R Z3104 u92 92) u122 122) u128 128),(R u21 Z1085 21)⟩⟩,⟨⟨Z262,(R u21 Z1461 21),(R u110 Z2368 110),Z3665⟩,⟨(R u91 Z558 91),Z1608,(R Z2588 u122 122),Z4011⟩,⟨(R Z957 u27 27),(R u37 Z1873 37),Z2798,Z4117⟩,⟨(R u21 Z1142 21),(R u57 Z2070 57),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1216,(R Z2167 u122 122),Z3318⟩,⟨Z405,Z1516,(R u15 Z2392 15),Z3896⟩,⟨Z718,(R u37 (R u1 Z1678 1) 37),(R Z2646 u123 123),Z4039⟩,⟨Z1019,(R u110 (R u101 Z1933 101) 110),(R u120 Z2891 120),Z4140⟩⟩,⟨⟨(R u1 Z91 1),(R u121 (R u91 Z1265 91) 121),(R Z2219 u123 123),Z3491⟩,⟨(R u12 Z463 12),Z1540,(R Z2430 u79 79),Z3917⟩,⟨Z894,Z1758,(R u120 Z2680 120),Z4072⟩,⟨(R u85 Z1064 85),(R Z1983 u167 167),(R u121 Z2939 121),Z4160⟩⟩,⟨⟨(R u12 Z146 12),(R Z1339 u122 122),(R u110 (R u101 Z2310 101) 110),Z3557⟩,⟨Z505,(R u15 Z1569 15),(R u121 Z2516 121),Z3960⟩,⟨Z926,(R Z1814 u100 100),Z2753,Z4091⟩,⟨(R u85 Z1107 85),(R u36 Z2029 36),(R u57 Z3112 57),(R u85 Z1107 85)⟩⟩,⟨⟨Z286,(R u85 Z1488 85),(R u110 Z2372 110),Z3691⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R (R (R (R Z1631 u16 16) u28 28) u64 64) u160 160),(R Z2593 u122 122),Z4019⟩,⟨(R u91 Z970 91),(R u101 Z1889 101),Z2824,Z4122⟩,⟨(R u85 Z1159 85),Z2086,(R u110 Z3204 110),(R u85 Z1159 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
