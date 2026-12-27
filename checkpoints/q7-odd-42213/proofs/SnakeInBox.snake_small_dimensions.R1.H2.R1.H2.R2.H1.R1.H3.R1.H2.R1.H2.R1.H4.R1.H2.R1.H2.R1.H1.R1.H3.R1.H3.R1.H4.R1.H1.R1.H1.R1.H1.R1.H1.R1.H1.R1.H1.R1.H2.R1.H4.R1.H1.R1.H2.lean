import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2711031 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 11275567132) (lf 57349) (lf 57349)) (lf 12684992677) (lf 5436465169) (lf 1728691)) (node (node (lf 92918464454789) (lf 2031784) (lf 92918464454789) (lf 92918464454789)) (lf 12080971928) (lf 16846119067) (lf 3162371)) (node (node (lf 17044108140551) (lf 15772467302) (lf 17044108140551) (lf 17044108140551)) (lf 175926021685296) (lf 193520556818524) (lf 3375425)) (node (lf 123705863905425) (lf 1477224663142137864) (lf 1049465172316979368) (lf 3342703))) (node (node (node (lf 1409359877) (lf 1376286) (lf 1409359877) (lf 1409359877)) (lf 12819226791) (lf 941365585509941392) (lf 8523833435)) (node (node (lf 113809185431687) (lf 13423370312) (lf 113809185431687) (lf 113809185431687)) (lf 12550824091) (lf 123709890977949) (lf 3227913)) (node (lf 1253401) (lf 55530505183301) (lf 1153045214430625952) (lf 3408201)) (node (lf 99517413531813) (lf 1679555) (lf 68726792429645) (lf 3219847))) (node (node (node (lf 7231862348606289805445) (lf 12080930868) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483379) (lf 14765670548) (lf 141304224768221)) (node (node (lf 10403094675) (lf 17046683715) (lf 10403094675) (lf 10403094675)) (lf 68723570810925) (lf 53332690034775) (lf 3440925)) (node (lf 120407060603027) (lf 1630279) (lf 130307497435301) (lf 3424599)) (node (lf 127005338443943) (lf 14832738501) (lf 110621361574202983892762670) (lf 10939924496))) (node (node (node (lf 13355835527) (lf 2031651) (lf 13355835527) (lf 13355835527)) (lf 12148170917) (lf 1108003719927611542) (lf 141304358953199)) (node (node (lf 10182728842672787832836) (lf 138552827412566) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 1564735) (lf 105785658228184424664121374) (lf 3309867)) (node (lf 121508719730843) (lf 127007083520135) (lf 9076870068535266394278) (lf 3539297)) (node (lf 1417379) (lf 100949364644900102929432590) (lf 1007715) (lf 98966247473176)))) (node (node (node (node (lf 1106053) (lf 109961632350236) (lf 1106053) (lf 1106053)) (lf 15906218125) (lf 53331750395921) (lf 16712130775)) (node (node (lf 110512261111941) (lf 13087703092) (lf 110512261111941) (lf 110512261111941)) (lf 136351522816152) (lf 53332555816989) (lf 3252619)) (node (node (lf 47830433718279) (lf 2031723) (lf 47830433718279) (lf 47830433718279)) (lf 21475344432) (lf 141302345490653) (lf 3506497)) (node (lf 319523) (lf 128107132035271) (lf 876643) (lf 3457393))) (node (node (node (lf 2483200005) (lf 13422362654) (lf 2483200005) (lf 2483200005)) (lf 3288719377) (lf 5839151123) (lf 16980598971)) (node (node (lf 114910844559503) (lf 15033983072) (lf 114910844559503) (lf 114910844559503)) (lf 4094124061) (lf 15101305037) (lf 3178773)) (node (lf 1261021641035644936) (lf 97926681079912863791333380) (lf 15504023779) (lf 3539273)) (node (lf 125906229502117) (lf 1794255) (lf 139104127590573) (lf 3441021))) (node (node (node (lf 4764803079) (lf 13422362659) (lf 4764803079) (lf 4764803079)) (lf 12550824083) (lf 1761367) (lf 139104127525053)) (node (node (lf 12013723795) (lf 126457259802696) (lf 12013723795) (lf 12013723795)) (lf 103916399665309) (lf 69825498701911) (lf 3490079)) (node (lf 119859250946194) (lf 47833655336967) (lf 1062977070777794724) (lf 3178845)) (node (lf 1035923583082487970) (lf 14832738445) (lf 140203773255855) (lf 13087408144))) (node (node (node (lf 7305658333200028598407) (lf 17046683683) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 846776247694688404) (lf 6376104027) (lf 9445881521099733975230)) (node (node (lf 12147925139) (lf 15033262176) (lf 12147925139) (lf 12147925139)) (lf 516143) (lf 140202833862871) (lf 3391797)) (node (lf 121506572181645) (lf 7896134315035445444742) (lf 9076870067985174806694) (lf 3424613)) (node (lf 1532079) (lf 14027448463) (lf 811059) (lf 117657945423896)))) (node (node (node (node (lf 1204359) (lf 126454307012636) (lf 1204359) (lf 1204359)) (lf 4228259887) (lf 123709085573321) (lf 17249018103)) (node (node (lf 9887652997286160605188) (lf 125356405981236) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4228341787) (lf 68725987057693) (lf 3350935)) (node (node (lf 2080563207) (lf 17046683755) (lf 2080563207) (lf 2080563207)) (lf 581699) (lf 141302345490593) (lf 3293509)) (node (lf 1368227) (lf 936859236700815496) (lf 1925347) (lf 3359091))) (node (node (node (lf 11074084997) (lf 15435874334) (lf 11074084997) (lf 11074084997)) (lf 97318524493969) (lf 14698602707) (lf 9372081034554964132026)) (node (node (lf 7674638256168252850316) (lf 15436636262) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 68723570860061) (lf 123709890863261) (lf 3408153)) (node (lf 10805780631) (lf 112713432342661) (lf 1603340847750594628) (lf 3260747)) (node (lf 8412526037914533249156) (lf 6241787981) (lf 1135037413930401964) (lf 3359103))) (node (node (node (lf 4764917767) (lf 15033172003) (lf 4764917767) (lf 4764917767)) (lf 33538661834773) (lf 1540282755446358038) (lf 1139548160517701820)) (node (node (lf 1220629) (lf 138551887888456) (lf 1220629) (lf 1220629)) (lf 139100905971885) (lf 69825498701855) (lf 3309861)) (node (lf 51131384569883) (lf 98530627489893313900199942) (lf 1612349146651181126) (lf 3211615)) (node (lf 11879653541) (lf 5436465223) (lf 7449976881) (lf 16644177936))) (node (node (node (lf 40133852274697) (lf 1597608) (lf 40133852274697) (lf 40133852274697)) (lf 170428463464470) (lf 14967087323) (lf 141304359002361)) (node (node (lf 10537312389) (lf 139653010145376) (lf 10537312389) (lf 10537312389)) (lf 8523341871) (lf 1008928926708973774) (lf 3522869)) (node (lf 8117414157133615890572) (lf 44535120453701) (lf 136904835915977) (lf 3359079)) (node (lf 1053944579064430754) (lf 16040845519) (lf 2023651) (lf 10201423896)))) (node (node (node (node (lf 1597587) (lf 138548935098396) (lf 1597587) (lf 1597587)) (lf 3154436111) (lf 114912724066449) (lf 2056315)) (node (node (lf 918820095555379332) (lf 16644472884) (lf 918820095555379332) (lf 918820095555379332)) (lf 12685107355) (lf 12839492372788972978204) (lf 3547567)) (node (node (lf 118207768879239) (lf 139654889193596) (lf 118207768879239) (lf 118207768879239)) (lf 1630403) (lf 1153045214564942032) (lf 3260743)) (node (lf 55528894341157) (lf 1044949476249731208) (lf 7315693645) (lf 3539315))) (node (node (node (lf 13221601413) (lf 17046683678) (lf 13221601413) (lf 13221601413)) (lf 1466419) (lf 14832787605) (lf 1711436586065690684)) (node (node (lf 1543675923) (lf 2031683) (lf 1543675923) (lf 1543675923)) (lf 4094009373) (lf 16980353181) (lf 3522841)) (node (lf 1269787) (lf 15369609413) (lf 1603340847750348836) (lf 3457357)) (node (lf 6912598055) (lf 100344827939109294114897932) (lf 7449927727) (lf 3473791))) (node (node (node (lf 11208302727) (lf 15435874339) (lf 11208302727) (lf 11208302727)) (lf 1387141674136125460) (lf 135804653068439) (lf 1720444884832075838)) (node (node (lf 15944596496389) (lf 126458199326806) (lf 15944596496389) (lf 15944596496389)) (lf 1135011022429913260) (lf 69825364418639) (lf 3162411)) (node (lf 10478164998020038606868) (lf 127007486189767) (lf 128108608413863) (lf 3440993)) (node (lf 385069) (lf 7449731143) (lf 202317522370608) (lf 10200793112))) (node (node (node (lf 110510650499207) (lf 15302197348) (lf 110510650499207) (lf 110510650499207)) (lf 12148088985) (lf 14967070931) (lf 141304291885304)) (node (node (lf 1237015) (lf 16644866148) (lf 1237015) (lf 1237015)) (lf 8523341871) (lf 1144036915530088654) (lf 3473719)) (node (lf 10551960982613777367054) (lf 12101424440460528091144) (lf 136904835899561) (lf 3506535)) (node (lf 90673421238059478307602444) (lf 1712209) (lf 2056403) (lf 139648178307096))))) (node (node (node (node (node (lf 155655) (lf 98966515908636) (lf 155655) (lf 155655)) (lf 11611185293) (lf 53331750395977) (lf 1126035161941164210)) (node (node (lf 110510650499205) (lf 16912810108) (lf 110510650499205) (lf 110510650499205)) (lf 16644473000) (lf 9224371956933029675162) (lf 3187075)) (node (node (lf 2080579607) (lf 16644882534) (lf 2080579607) (lf 2080579607)) (lf 175926021685296) (lf 1585320401457348688) (lf 3408193)) (node (lf 88521156264080) (lf 114912455614661) (lf 1925227) (lf 3375473))) (node (node (node (lf 2483101701) (lf 12080021534) (lf 2483101701) (lf 2483101701)) (lf 16040452263) (lf 1008921229322190992) (lf 8523833403)) (node (node (lf 113811198713999) (lf 14362001475) (lf 113811198713999) (lf 113811198713999)) (lf 16845856923) (lf 16980353243) (lf 3293453)) (node (lf 13745439023113) (lf 42336097181701) (lf 1859683) (lf 3424585)) (node (lf 125905692598437) (lf 1794253) (lf 68726792429613) (lf 3375485))) (node (node (node (lf 1105927) (lf 548899) (lf 1105927) (lf 1105927)) (lf 417811) (lf 14094467220) (lf 141304224768189)) (node (node (lf 12013707411) (lf 17047249022) (lf 12013707411) (lf 12013707411)) (lf 68723570810909) (lf 69825498701915) (lf 3490077)) (node (lf 102265051635858) (lf 47834058006599) (lf 1062977070778040516) (lf 3473751)) (node (lf 127004935774343) (lf 15906480325) (lf 140203773452495) (lf 11275468816))) (node (node (node (lf 11208417415) (lf 2031779) (lf 11208417415) (lf 11208417415)) (lf 12148170901) (lf 1108007568553853078) (lf 141304358887647)) (node (node (lf 10182836931262867980292) (lf 139652339056726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 516155) (lf 123710025195735) (lf 3326251)) (node (lf 88521223348365) (lf 127008023109831) (lf 8781695141208057757862) (lf 3228003)) (node (lf 1532077) (lf 14027448519) (lf 1007699) (lf 10201096216)))) (node (node (node (node (lf 1204357) (lf 117658213859356) (lf 1204357) (lf 1204357)) (lf 8707709976289488437388) (lf 6510223433) (lf 17114783975)) (node (node (lf 110512261177481) (lf 109963242962996) (lf 110512261177481) (lf 110512261177481)) (lf 1531963) (lf 68725718605853) (lf 3260675)) (node (node (lf 5838675991) (lf 2031851) (lf 5838675991) (lf 5838675991)) (lf 21475328048) (lf 123710025212065) (lf 3522881)) (node (lf 417827) (lf 128107132035269) (lf 1007723) (lf 3482023))) (node (node (node (lf 4630683653) (lf 14362001438) (lf 4630683653) (lf 4630683653)) (lf 401455) (lf 1761491) (lf 17114816731)) (node (node (lf 6493974569610265067656) (lf 15301640259) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 8389107771) (lf 16980386013) (lf 3227925)) (node (lf 153933305790472) (lf 11953940561512599404548) (lf 8634112179769926238370) (lf 3162443)) (node (lf 125906229436549) (lf 1794243) (lf 130307497500845) (lf 3473789))) (node (node (node (lf 1543626759) (lf 13423108168) (lf 1543626759) (lf 1543626759)) (lf 837768498751226002) (lf 52232641470535) (lf 1153060609606910172)) (node (node (lf 12013756563) (lf 13422649416) (lf 12013756563) (lf 12013756563)) (lf 139100906021045) (lf 53332690001951) (lf 3522847)) (node (lf 1286173) (lf 56629748359175) (lf 1892455) (lf 3277149)) (node (lf 11342766245) (lf 15906480269) (lf 1144045712696983726) (lf 109960827043856))) (node (node (node (lf 1122313) (lf 17046986878) (lf 1122313) (lf 1122313)) (lf 4228177943) (lf 6241869907) (lf 9445881521099197104318)) (node (node (lf 10537345173) (lf 15772418144) (lf 10537345173) (lf 10537345173)) (lf 516127) (lf 140202833862863) (lf 3424565)) (node (lf 8117288054694580748428) (lf 8486430125394151096454) (lf 136904835916005) (lf 3457381)) (node (lf 1925295) (lf 14966972615) (lf 679987) (lf 123155503644696)))) (node (node (node (node (lf 1335431) (lf 10469859356) (lf 1335431) (lf 1335431)) (lf 3288719375) (lf 114912858284177) (lf 16712130793)) (node (node (lf 9887797121271134789636) (lf 126455917625396) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 8254873627) (lf 68725718491165) (lf 3416479)) (node (node (lf 5838725143) (lf 17047576702) (lf 5838725143) (lf 5838725143)) (lf 680003) (lf 141302345474257) (lf 3342661)) (node (lf 1466531) (lf 8560226109437932765320) (lf 2056427) (lf 3391859))) (node (node (node (lf 13221568645) (lf 1925150) (lf 13221568645) (lf 13221568645)) (lf 97318457409704) (lf 14430134419) (lf 2072701)) (node (node (lf 7674638256168252850312) (lf 876611) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 4094074925) (lf 139103322218653) (lf 3424537)) (node (lf 10268893321) (lf 15369576645) (lf 1603340847750594596) (lf 3293515)) (node (lf 8412526040113556504708) (lf 6241755205) (lf 1957999) (lf 3383707))) (node (node (node (lf 4765048839) (lf 15033720928) (lf 4765048839) (lf 4765048839)) (lf 29140480991253) (lf 1540278906820018198) (lf 1153060608667254972)) (node (node (lf 15944596496403) (lf 139651399532616) (lf 15944596496403) (lf 15944596496403)) (lf 139100905971869) (lf 69825364451415) (lf 3211559)) (node (lf 51129237020685) (lf 98531217785703672605851654) (lf 1612349146651181094) (lf 3318163)) (node (lf 11342749833) (lf 7449747535) (lf 7449747505) (lf 138548129792016))) (node (node (node (lf 9739988966106397196292) (lf 13423149128) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 170427658059798) (lf 14832853203) (lf 141304359002337)) (node (node (lf 12147990677) (lf 126459138850916) (lf 12147990677) (lf 12147990677)) (lf 8523341855) (lf 1144037465621479638) (lf 3359031)) (node (lf 52231030431771) (lf 40136939708425) (lf 136904835915945) (lf 3408231)) (node (lf 1417261) (lf 14966972559) (lf 2023635) (lf 15771828248)))) (node (node (node (node (lf 873787397950718084) (lf 139648446742556) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449468967) (lf 123709085556881) (lf 8523849851)) (node (node (lf 918828892453707908) (lf 138550545711156) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819325107) (lf 12839492374438441746460) (lf 3383707)) (node (lf 83573018345606) (lf 1728707) (lf 1013431976714698912) (lf 3293511)) (node (lf 55528894275589) (lf 745549) (lf 7315693613) (lf 3252619))) (node (node (node (lf 11074183301) (lf 1376291) (lf 11074183301) (lf 11074183301)) (lf 434227) (lf 14161584277) (lf 1711436586065559612)) (node (node (lf 1812111379) (lf 2031811) (lf 1812111379) (lf 1812111379)) (lf 8389107757) (lf 139103053652125) (lf 3277083)) (node (lf 32437673631771) (lf 13758931077) (lf 130307766132963) (lf 3359055)) (node (lf 6912532487) (lf 14027432133) (lf 8523735119) (lf 3506559))) (node (node (node (lf 13355786375) (lf 15436374118) (lf 13355786375) (lf 13355786375)) (lf 1387137825643986964) (lf 1108007568553951430) (lf 1720444884831944766)) (node (node (lf 29139004497941) (lf 14362173526) (lf 29139004497941) (lf 29139004497941)) (lf 1135011022429913244) (lf 69825364418591) (lf 3195179)) (node (lf 10478164998020038557708) (lf 113812943986823) (lf 127008828350631) (lf 3473761)) (node (lf 876591) (lf 5302181903) (lf 1657385143260282928) (lf 10200834072))) (node (node (node (lf 92919001325703) (lf 15436415078) (lf 92919001325703) (lf 92919001325703)) (lf 16711590057) (lf 16846151899) (lf 141304291885280)) (node (node (lf 17044108140563) (lf 138553766936676) (lf 17044108140563) (lf 17044108140563)) (lf 8523341855) (lf 1843297) (lf 3506487)) (node (lf 88521223381137) (lf 12101424440460528091144) (lf 128108474212521) (lf 3539303)) (node (lf 11879686309) (lf 53331750412361) (lf 2056371) (lf 10469228572))))) (node (node (node (node (node (lf 548871) (lf 10469531676) (lf 548871) (lf 548871)) (lf 15906218149) (lf 5436448841) (lf 17114800375)) (node (node (lf 92919001325701) (lf 17047027838) (lf 92919001325701) (lf 92919001325701)) (lf 16644472984) (lf 1810525) (lf 3195139)) (node (node (lf 47830836387863) (lf 138553901154406) (lf 47830836387863) (lf 47830836387863)) (lf 21475344444) (lf 193520556818512) (lf 3440961)) (node (lf 123156108116120) (lf 128106595147973) (lf 893035) (lf 3408241))) (node (node (node (lf 4630585349) (lf 548894) (lf 4630585349) (lf 4630585349)) (lf 16040583343) (lf 1728595) (lf 17114833147)) (node (node (lf 44533509398537) (lf 14362894422) (lf 44533509398537) (lf 44533509398537)) (lf 1548349) (lf 14832853149) (lf 3293455)) (node (lf 1261021641035644936) (lf 55530236715013) (lf 6913040483) (lf 3457353)) (node (lf 125906229469349) (lf 1925325) (lf 110016824868412175078228012) (lf 3391869))) (node (node (node (lf 1006706695) (lf 1335363) (lf 1006706695) (lf 1006706695)) (lf 12550840499) (lf 120960373522580) (lf 139105067180221)) (node (node (lf 14161191059) (lf 117661166649416) (lf 14161191059) (lf 14161191059)) (lf 68723570745373) (lf 53332690034719) (lf 3522845)) (node (lf 119857237680274) (lf 56630151028807) (lf 1062977070778040484) (lf 3490135)) (node (lf 127005338427527) (lf 13758931085) (lf 140203773452463) (lf 98965710602256))) (node (node (node (lf 13355901063) (lf 16912449571) (lf 13355901063) (lf 13355901063)) (lf 12685058197) (lf 9076798001593970114710) (lf 9445881521099734106334)) (node (node (lf 10268876947) (lf 125359358771296) (lf 10268876947) (lf 10268876947)) (lf 4228341791) (lf 140202833862875) (lf 3391789)) (node (lf 103914654638229) (lf 127007486173319) (lf 9076843046387410583718) (lf 3375461)) (node (lf 1925293) (lf 14966989007) (lf 1007667) (lf 13087473688)))) (node (node (node (node (lf 1335429) (lf 123155772080156) (lf 1335429) (lf 1335429)) (lf 1433647) (lf 5436416017) (lf 17114783959)) (node (node (lf 110512261243017) (lf 117659824472116) (lf 110512261243017) (lf 110512261243017)) (lf 4228358203) (lf 68725987057741) (lf 3293443)) (node (node (lf 2080563219) (lf 16912449643) (lf 2080563219) (lf 2080563219)) (lf 1597507) (lf 141302345490641) (lf 3547567)) (node (lf 811043) (lf 128106595131529) (lf 1941739) (lf 3506545))) (node (node (node (lf 4630814725) (lf 15033171998) (lf 4630814725) (lf 4630814725)) (lf 401453) (lf 1794259) (lf 17114816699)) (node (node (lf 7674566190327676371080) (lf 15302418532) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 33539064504349) (lf 15101304989) (lf 3277077)) (node (lf 153933305774088) (lf 13758963909) (lf 1876069) (lf 3195211)) (node (lf 6641602578041397330052) (lf 1053962173398220994) (lf 1135037413930598604) (lf 3506557))) (node (node (node (lf 2617368583) (lf 14362001443) (lf 2617368583) (lf 2617368583)) (lf 1482805) (lf 52232641470487) (lf 1153060609606910140)) (node (node (lf 14161240211) (lf 15772221512) (lf 14161240211) (lf 14161240211)) (lf 139100906021021) (lf 69825498701903) (lf 3178789)) (node (lf 15944730714125) (lf 56630687948871) (lf 56631493189671) (lf 3293533)) (node (lf 11879653543) (lf 8707854109071898083468) (lf 1076488969238724782) (lf 117657408552976))) (node (node (node (lf 40133852209159) (lf 12080971828) (lf 40133852209159) (lf 40133852209159)) (lf 1396149972701069334) (lf 8255152219) (lf 9445881518900173848766)) (node (node (lf 10268876933) (lf 16644833376) (lf 10268876933) (lf 10268876933)) (lf 1040447) (lf 140202699612375) (lf 3473717)) (node (lf 8117414157133615939724) (lf 8486466157489704943750) (lf 128108608659657) (lf 3506533)) (node (lf 1532067) (lf 16040714439) (lf 1666398938913718322) (lf 125354526933016)))) (node (node (node (node (lf 1597575) (lf 15771861020) (lf 1597575) (lf 1597575)) (lf 7449485359) (lf 123709085573265) (lf 17249018089)) (node (node (lf 86321394720901) (lf 12080472116) (lf 86321394720901) (lf 86321394720901)) (lf 12819341499) (lf 12839366271999406604316) (lf 3449251)) (node (node (lf 5838659591) (lf 16913465468) (lf 5838659591) (lf 5838659591)) (lf 811075) (lf 141302345474209) (lf 3211591)) (node (lf 1859747) (lf 1044945627757707400) (lf 1941613) (lf 3473779))) (node (node (node (lf 10000375941) (lf 2031646) (lf 10000375941) (lf 10000375941)) (lf 97318457376912) (lf 14698569875) (lf 68726792364093)) (node (node (lf 7674638256168252833928) (lf 1925187) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 4094074909) (lf 16980353229) (lf 3473689)) (node (lf 10805780629) (lf 13490495621) (lf 1603336999258325028) (lf 3342667)) (node (lf 1368103) (lf 7315497029) (lf 8523735143) (lf 3408255))) (node (node (node (lf 9597689991) (lf 15301640227) (lf 9597689991) (lf 9597689991)) (lf 33538661720085) (lf 1540282755446259734) (lf 2089087)) (node (node (lf 29138736029715) (lf 123159664394326) (lf 29138736029715) (lf 29138736029715)) (lf 139100905906333) (lf 52232909938719) (lf 3227943)) (node (lf 51131384569877) (lf 98531217821735768159698950) (lf 1612345298024710182) (lf 3375457)) (node (lf 15637749925) (lf 5436465167) (lf 7315529777) (lf 139647641436176))) (node (node (node (lf 9740205138888510980100) (lf 14362673238) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 170428463366166) (lf 16846135515) (lf 141304358969569)) (node (node (lf 12147925125) (lf 15301697636) (lf 12147925125) (lf 12147925125)) (lf 4228341791) (lf 1144037465621479630) (lf 3408183)) (node (lf 10551960982613777399830) (lf 44535120437257) (lf 128108608430249) (lf 3424615)) (node (lf 3288703013) (lf 16040714383) (lf 2023603) (lf 16644243480)))) (node (node (node (node (lf 1089541) (lf 286750) (lf 1089541) (lf 1089541)) (lf 7449600047) (lf 123709085524113) (lf 8389615707)) (node (node (lf 1171471) (lf 139650057355316) (lf 1171471) (lf 1171471)) (lf 12819325083) (lf 15101305051) (lf 3178761)) (node (lf 117657945956498) (lf 1859779) (lf 1153045214564941984) (lf 3342663)) (node (lf 10773348923200854310916) (lf 12175328519692063703106) (lf 8389501005) (lf 3449251))) (node (node (node (lf 13221666949) (lf 1376419) (lf 13221666949) (lf 13221666949)) (lf 3959857203) (lf 14832672917) (lf 1711436585126035516)) (node (node (lf 1812127763) (lf 16912449603) (lf 1812127763) (lf 1812127763)) (lf 8389107741) (lf 9298167940976811278492) (lf 3293467)) (node (lf 50029859676187) (lf 15369543813) (lf 130307766132933) (lf 3359063)) (node (lf 10847144907794593103878) (lf 14832771277) (lf 8523735087) (lf 3539327))) (node (node (node (lf 10134610055) (lf 1335403) (lf 10134610055) (lf 10134610055)) (lf 11363464594523139899412) (lf 999917328870719638) (lf 1720444884026638398)) (node (node (lf 29138736029701) (lf 15772336214) (lf 29138736029701) (lf 29138736029701)) (lf 1135011022429847708) (lf 69825364353055) (lf 3244331)) (node (lf 88521223397525) (lf 127008023060679) (lf 131407143297191) (lf 3490145)) (node (lf 10994736881380318609442) (lf 7449862223) (lf 202317522141232) (lf 10939990040))) (node (node (node (lf 110511187370119) (lf 1376363) (lf 110511187370119) (lf 110511187370119)) (lf 16711590041) (lf 14967070875) (lf 141304291852512)) (node (node (lf 1677910035) (lf 139653278580836) (lf 1677910035) (lf 1677910035)) (lf 12819316910) (lf 53332690051153) (lf 3522871)) (node (lf 123705863938201) (lf 1477220814650114056) (lf 136904835670185) (lf 3342701)) (node (lf 11879686285) (lf 5436465225) (lf 1859795) (lf 10469269532))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13087506460) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 15906349229) (lf 6510223437) (lf 16712130791)) (node (node (lf 110511187370117) (lf 12080144436) (lf 110511187370117) (lf 110511187370117)) (lf 16644374680) (lf 68725987057755) (lf 3227907)) (node (node (lf 1677910023) (lf 139653412798566) (lf 1677910023) (lf 1677910023)) (lf 175926021685296) (lf 193520556802128) (lf 3473729)) (node (lf 303139) (lf 110514274869385) (lf 909419) (lf 3441009))) (node (node (node (lf 2483134469) (lf 1597470) (lf 2483134469) (lf 2483134469)) (lf 1450033) (lf 6107619411) (lf 16980599003)) (node (node (lf 10035244958226898321416) (lf 15033172035) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 4094124085) (lf 139103053766813) (lf 3457297)) (node (lf 153933305790484) (lf 11953832472922519257092) (lf 106993846205060452603936802) (lf 3490121)) (node (lf 125905424130181) (lf 1695939) (lf 139104127590605) (lf 3416479))) (node (node (node (lf 2617319431) (lf 1597603) (lf 2617319431) (lf 2617319431)) (lf 12148170899) (lf 14765555860) (lf 141304224653533)) (node (node (lf 10403111059) (lf 123158724870216) (lf 10403111059) (lf 10403111059)) (lf 95509714816837451367415836) (lf 53332690001999) (lf 3359007)) (node (lf 119859250954395) (lf 56630687899719) (lf 1044961022799544484) (lf 3539287)) (node (lf 783718705347707014) (lf 15906611405) (lf 131407143362735) (lf 9664225296))) (node (node (node (lf 13356032135) (lf 16912769148) (lf 13356032135) (lf 13356032135)) (lf 12148056213) (lf 1794139) (lf 9445881521099734106302)) (node (node (lf 10537312403) (lf 126458870415456) (lf 10537312403) (lf 10537312403)) (lf 8523341883) (lf 123710025162959) (lf 3375413)) (node (lf 121506840682637) (lf 127008023044231) (lf 9076870068535266164902) (lf 3391845)) (node (lf 1433763) (lf 16040730831) (lf 811091) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 125354795368476) (lf 1597573) (lf 1597573)) (lf 3288719399) (lf 6510223377) (lf 16577781975)) (node (node (lf 6198790635083801870468) (lf 123157382692916) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 4094124083) (lf 53332555702301) (lf 3326211)) (node (node (lf 5838659603) (lf 16913358972) (lf 5838659603) (lf 5838659603)) (lf 565315) (lf 123710025113761) (lf 3227973)) (node (lf 1351843) (lf 1044949476249747652) (lf 1958123) (lf 3539313))) (node (node (node (lf 10000343173) (lf 15301640222) (lf 10000343173) (lf 10000343173)) (lf 401425) (lf 1728659) (lf 16846119099)) (node (node (lf 7674638247921714299016) (lf 15435874371) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 68723570860085) (lf 139103322218701) (lf 3375385)) (node (lf 10268893333) (lf 125907840344261) (lf 59930162274341) (lf 3244363)) (node (lf 8412490009117514285188) (lf 1679437) (lf 1067481769849749676) (lf 3539325))) (node (node (node (lf 2617434119) (lf 14362632278) (lf 2617434119) (lf 2617434119)) (lf 33538661834789) (lf 1540282755446358086) (lf 1153060609606779068)) (node (node (lf 7748434236364146507923) (lf 16644636744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 103915996946589) (lf 53332689936415) (lf 3227941)) (node (lf 51129237069845) (lf 56630687883271) (lf 61029808136231) (lf 3342685)) (node (lf 11342766217) (lf 1695823) (lf 1144045712696787118) (lf 123154966773776))) (node (node (node (lf 40133852209157) (lf 1376323) (lf 40133852209157) (lf 40133852209157)) (lf 170428463464486) (lf 8255135771) (lf 9408965512754617893054)) (node (node (lf 12147957909) (lf 138553498501216) (lf 12147957909) (lf 12147957909)) (lf 4228243487) (lf 140202699579599) (lf 3506485)) (node (lf 8117414155484147122316) (lf 1646665) (lf 128108608659625) (lf 3539301)) (node (lf 1925307) (lf 13893165199) (lf 2056439) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 16644276252) (lf 1335443) (lf 1335443)) (lf 4228243495) (lf 123709085556937) (lf 140754200477928)) (node (node (lf 112710479126669) (lf 15772057652) (lf 112710479126669) (lf 112710479126669)) (lf 12685107379) (lf 12839492374438441861148) (lf 3514795)) (node (node (lf 118207768879251) (lf 17047683198) (lf 118207768879251) (lf 118207768879251)) (lf 1614019) (lf 141302345375905) (lf 3227975)) (node (lf 1351717) (lf 1044949476249747592) (lf 8389501029) (lf 3506547))) (node (node (node (lf 11074117765) (lf 16912449566) (lf 11074117765) (lf 11074117765)) (lf 97318323159184) (lf 14832787653) (lf 1711436586065690716)) (node (node (lf 1204243) (lf 1597547) (lf 1204243) (lf 1204243)) (lf 8389107765) (lf 14832738461) (lf 3490073)) (node (lf 720660063086346376) (lf 125907571875973) (lf 13134568224772871192612) (lf 3391821)) (node (lf 3154436103) (lf 7315628109) (lf 7449927759) (lf 3441023))) (node (node (node (lf 10134560903) (lf 15302156388) (lf 10134560903) (lf 10134560903)) (lf 1387141674136125476) (lf 12617996332616565440534) (lf 1720444884832075870)) (node (node (lf 29139004465171) (lf 125358687682646) (lf 29139004465171) (lf 29139004465171)) (lf 851282596235411612) (lf 69825364451359) (lf 3309863)) (node (lf 10478020865789331144716) (lf 118211393167559) (lf 131407277777095) (lf 3408225)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 202317522370640) (lf 85772107743256))) (node (node (node (lf 92918464454791) (lf 15033761888) (lf 92918464454791) (lf 92918464454791)) (lf 1396149972701069334) (lf 14832853147) (lf 141304224751841)) (node (node (lf 6641530511650192507012) (lf 15772450916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8523341883) (lf 1144037465621446862) (lf 3424567)) (node (lf 10551960982613777399822) (lf 1477224663142154308) (lf 136904835899593) (lf 3457383)) (node (lf 7315234853) (lf 8781650092566125265038) (lf 2056419) (lf 138548666662936)))) (node (node (node (node (lf 872488965) (lf 1335326) (lf 872488965) (lf 872488965)) (lf 16040468655) (lf 1008921229322191048) (lf 8389615675)) (node (node (lf 9961593105863934074886) (lf 13422362691) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 16845889723) (lf 139103322218715) (lf 3211529)) (node (lf 117657945956486) (lf 1613893) (lf 1153045214564843680) (lf 3375433)) (node (lf 10773348927598900822020) (lf 1695949) (lf 8389500973) (lf 3187075))) (node (node (node (lf 13221798021) (lf 12080021539) (lf 13221798021) (lf 13221798021)) (lf 3557187603) (lf 14765670596) (lf 141304224768237)) (node (node (lf 10134659219) (lf 16913031292) (lf 10134659219) (lf 10134659219)) (lf 33538661785629) (lf 1826911) (lf 3391773)) (node (lf 10404369013426501148690) (lf 8412634141899923931268) (lf 128108474179749) (lf 3408215)) (node (lf 96218610196615) (lf 15906513101) (lf 69826438291535) (lf 83572547584016))) (node (node (node (lf 11208351879) (lf 1925283) (lf 11208351879) (lf 11208351879)) (lf 1387141674136010772) (lf 1108007568553951382) (lf 141304358985967)) (node (node (lf 29139004465157) (lf 16644751446) (lf 29139004465157) (lf 29139004465157)) (lf 1135011022027194524) (lf 105784551419033653416149022) (lf 3260715)) (node (lf 121506840682651) (lf 118210990497927) (lf 9076870068535266394310) (lf 3514795)) (node (lf 1433773) (lf 7449731087) (lf 202317387923504) (lf 11275534360))) (node (node (node (lf 110512261111943) (lf 1925288) (lf 110512261111943) (lf 110512261111943)) (lf 16711491737) (lf 14698569883) (lf 141304157634784)) (node (node (lf 47830433718291) (lf 15435915366) (lf 47830433718291) (lf 47830433718291)) (lf 4228358193) (lf 1585320401457348688) (lf 3277117)) (node (lf 123705863938193) (lf 1477224663142154248) (lf 1117020816129425576) (lf 3285391)) (node (lf 15906250925) (lf 6510223439) (lf 1859763) (lf 10940022812))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x113a48dc2eb0609 0x131c227491d868e 0x12e440b491f869a 0x248615282b50ca2) (w 0x248e359879d0eb1 0xbec492c61b0cb5 0x24a62f1865a924f 0x24ae03e80870035)) (q (w 0x1e143b3c7a70ecd 0x1a6c39e8454925b 0x24c6095892f8d5e 0x132c22a49338996) (w 0x1834277845a926b 0x24e63d9873c926f 0x1ecc379493b8e3e 0x9c449fc6af127b))) (q (q (w 0x249a4a0c23b024e 0x1e9c3d2494389a2 0x18dc4a3c757128b 0x19624a5c5011293) (w 0x284057494d8b6a 0x19924a7c3ad0136 0x50a4a8c5f30bf2 0x5220aec15d0182)) (q (w 0x24e435749538532 0x9c24abc45112ab 0x256e32d89598bca 0x1a5434b87b70df6) (w 0x11424aec7410e8a 0x39c00d495f8bd6 0x258621f8441007a 0x192c4b1c5f90881)))) (q (q (q (w 0x259e11d827092cb 0x189432549698226 0x25b6306845e92d7 0x117422f860f06d5) (w 0x25c63d987b092df 0x74c13449738f46 0x25de089845292eb 0x118a4bcc95d08a1)) (q (w 0xd5c22ec45d0be6 0xcd4221446389ce 0x1e124bec0f512f7 0x175c31b897f928a) (w 0x260e06d82589303 0x24d24c2c5eb056a 0x19c44b54935820a 0x26262f7864a930f))) (q (q (w 0x1afa4c5c5250aa1 0x26363ab86bf8f4e 0x1b024c7c0ef0881 0x1c0a360c6eb0f3a) (w 0x1e8439649918f4e 0x2656312864e9327 0x1ec44cbc7b30ea9 0x17b24cdc5051333)) (q (w 0x22023c8c69b0f22 0x9e613c899d84fa 0x1baa4cfc6710c2d 0x1e2c3a149a18f3a) (w 0x24f437349a38eee 0x269e1998394934b 0x1cf24d4c57b0a85 0x26b622789ab932e))))) (q (q (q (q (w 0x1c244d7c75f0eb9 0x1ba24d9c5051363 0x26de18089b59322 0x1eec4dcc9af0a05) (w 0x11bc149813e9377 0x1a4c374825a8527 0x26f61ae846088df 0x113c4dfc5e30cad)) (q (w 0x270e3d387569383 0x22624e2c32d087d 0x9e44e3c86d04fe 0x2726312864c84f3) (w 0x14624e5c2ed0cb5 0x1ecc38049cd8956 0x27463398994939f 0x1c024e9c7b30f45))) (q (q (w 0x9fc40049d5927a 0xcb422349d7902e 0x181430488e293b3 0x2776077886c93b7) (w 0x1dc44efc7b30f05 0x278e4ea830893c3 0x177a361c6970d85 0x1d5428249e5925a)) (q (w 0x1b843a9873293cf 0x6a4f4c1dd073a 0x3a400d49eb8186 0xf6c1ef89c093db) (w 0x27061af801a87bf 0x1b8a4f7c2a50c9d 0x1102371c1dd0d22 0x24a422749f18856)))) (q (q (q (w 0x27d6169864e93e7 0xeb24fbc4b90881 0xe5a4fcc4a5096e 0x1ba24fdc3950776) (w 0x22ec00d49fd8f4e 0x1d7c37748bb90c6 0x2806073844693ff 0x1ec2501c32d096e)) (q (w 0x281618489cf939e 0x193a4e0c3191381 0x1ecc3b84a078a22 0x282e13f88849413) (w 0x772506c6210cb5 0x12ac4e846e18dc2 0x21dc13f88ec941f 0x277e4ef87b09423))) (q (q (w 0x1962509c65d0bba 0x12cc4fa4a1593be 0x11c41e083ac942f 0x10d40a084829433) (w 0x286e4e7894c8283 0x6a50ec92908a1 0x56a413c81f104e 0xd644624a1f8922)) (q (w 0xbb413a4a2186c6 0x19bc34d88d30de6 0x36c12c829b0dce 0x288e11c888b0496) (w 0x9cc512c9d50609 0x88433788d305da 0xaf4511827b038e 0x234430182390192)))))) (q (q (q (q (q (w 0x129425184751012 0x110422183c1075a 0x3e446681b50322 0x1a6c37982729447) (w 0xad412c86e7144f 0x3d4404888b0476 0x34405f801b01e2 0x6444b780f91446)) (q (w 0x1ea24b7c42b036a 0x288e12c89a19342 0x36c24882c30c76 0x27e64fc89609453) (w 0x1bcc41482eb04dd 0x8ec12c86e70d36 0x1e743d44a2b8586 0x28be4d0863a945b))) (q (q (w 0x27b2515c1b51455 0x28ac44589ed81ea 0xf04468844301a2 0x202423883ad096a) (w 0x644466842b13f2 0x72c10581f09463 0x190c43981c1039a 0xf1451588d10c52)) (q (w 0x180c23d83ad0786 0x6c07480c31116 0x110421f80d1007a 0x25bc4fc88091462) (w 0x23341b4842b0c2e 0x19c0c886070632 0x7362ad855d0ab2 0x1244321c5970c79)))) (q (q (q (w 0xbb4471867111c2 0x1a5438187a9060a 0x96437486eb0d26 0x124431d48cd8476) (w 0x10b41e383ac92df 0x6b401d8443088e 0x150c2a381cb040a 0xad446688d70666)) (q (w 0x23740c8888d01b6 0x9a2466c6070c2e 0xef416e83990062 0x6c1968447096a) (w 0x1804216842f075a 0x28c623a86029457 0xcb400d83ad048e 0x28ac2218441066a))) (q (q (w 0x77c0f48a2b93da 0x52c466827b038e 0x233630388dd0322 0xcb4519c0f1088d) (w 0x10bc1d6801b096e 0x276251ac9f9085a 0x10b41d68a37896e 0xe641de84469473)) (q (w 0x10bc1d6892b065a 0x19bc33d492b885a 0xeb423884a308ea 0x24ac2218441065a) (w 0x39400d492b8632 0xc644958a3b81da 0x28f64da82589257 0x110251fc42b08bd))))) (q (q (q (q (w 0x28ec50cc4431432 0x246c4ea826c9477 0x24f43d1426d85d6 0x10ac51d845e9483) (w 0x18ec520826e9477 0x180a521c61b05da 0x45c220824b0c82 0x28ee2158a3b025e)) (q (w 0x29160e381e903d6 0xc12523c2ed04dd 0x28941374a498e02 0x1fb2526c2ed1497) (w 0x293e2ca85970a8a 0x1c0c528c91b0fb1 0x293c31e87a50d26 0x1fe433887f70922))) (q (q (w 0x1f8415a823b149a 0x27e413d81cb0fae 0x6d40c887f30fbe 0x26443d24a538856) (w 0x18f452ac3051323 0x29664d0825694af 0x296e30186410881 0x1bf422b86990e8d)) (q (w 0x6441ac892a94bb 0x24ae2ae855900ce 0x8bc0688a3d0615 0x297e1998546947b) (w 0xeb400d83c31465 0x12e4216842f0ca2 0x1fdc3eb862913f2 0x1fcc15282b7056a)))) (q (q (q (w 0x298634c87ae9467 0x28f42234a638c76 0xe6420c83bd0f7e 0x3cc51c4a3d865a) (w 0x77c0f48a2b13f2 0x73c51e4a2b838e 0x1f8411d82c30fbe 0x1fe415a8a4c9473)) (q (w 0x8ec51c87f70ce2 0x1fe251cc7e1036a 0x29962648a3d8cde 0x28ae0c8827b1455) (w 0x96251cca390c2d 0x1cf4375844f0bd6 0x1e8c3d4869b0d2a 0x124406884c90c76))) (q (q (w 0x1fdc22087f90586 0x186431384750c56 0xb845254a67885a 0xb0c52187f90cde) (w 0x110424284a30fee 0x8e43f087f31432 0x28f2534c42d0c06 0x28cc21f8471149a)) (q (w 0x6c12583350536 0x180c11c8a690186 0x28e41d6842d14ce 0x28d43eb8a2b0fc2) (w 0xc641ae83590fd2 0x6d40c886070682 0x156c2ae855900ce 0x29343fc429b8fe6))))))) (q (q (q (q (q (q (w 0xf44f54a338ce2 0x28cc25e843f0882 0x64427d86030472 0x29924f5c14b036a) (w 0x1cf4137844f05c2 0x65c5274a398de6 0x1b9c3d182570c7a 0x1fdc2488a390d36)) (q (w 0x109411d86171466 0x6d41a0831913d6 0x97a4f5c61700ce 0x151434981970dd2) (w 0xf4282833f0eae 0x34421f84c90816 0x296c31f86410ff2 0x185c15a87e70ce2))) (q (q (w 0x1f62519c5fb0bf2 0x17ac2278a398996 0x1a5439e86eb04b2 0x3443d187a90d36) (w 0x12f424884410c76 0x17e430c8a330fee 0xda41d483eb13d6 0x13ec1a083190892)) (q (w 0x1bae15a814b00ce 0x117c01e80bf0035 0x11d423d843f0882 0xd8c52949eb8856) (w 0x19c18c86eb0fd2 0x185c14d855b0aba 0x1bae3f085590c0e 0x1bac1cf8a5306d1)))) (q (q (q (w 0xa6c2ad80670632 0x1bae2ac86070c2e 0x1bcc13782eb0fb1 0xadc31d87a30d36) (w 0x1fdc30c81b50476 0x258424284b90fc2 0x19c0c883190bf2 0x27e2519c6eb0fae)) (q (w 0x64418c83690856 0xc7c1bb4a3d80ce 0x1edc3a289f2949f 0x1bdc37d86950d2e) (w 0x1a5617684c904de 0x1fdc17082b71495 0x1a543fc86710cde 0xd8c1f587e90476))) (q (q (w 0x1bac3eb8a33147a 0x15740da83410fc2 0x181c30b829b0fe6 0xaf4185429b8ab2) (w 0x1d063ce87408dd7 0x272c4f9c44f0f6e 0x132434a85e50bd6 0xa6c13d87de8d2b)) (q (w 0x28ce17983088537 0x1d64529c79d0e45 0x1bf4530863894cb 0x299e312866494c3) (w 0x1edc37bc79d0ded 0x29ae32d826f14d3 0x1a1a536c1130fb1 0x29be00386dd0f36))))) (q (q (q (q (w 0x150c2a382050b61 0xb2c16881f094e3 0x25264a484fe85a3 0x29ce34987a50c75) (w 0x141c53ac9470c75 0x14144cb86f294ef 0x9de17584cb04ee 0x95a4cbc33d14e1)) (q (w 0x17842994a798476 0x29f6264844e94f7 0xc2253fc5a70a85 0x8ec1374a8185da) (w 0xb3416a81f09507 0x2a164cc865a85ab 0x33a347c6910d1d 0x1d5c28040cf848e))) (q (q (w 0x2a1e49c87a28d23 0x1bec544c75f0e89 0x2a361768a829517 0x18ea547c6270c05) (w 0xbec5354a918c36 0x1ba2549c61b09a2 0x102c28249c39386 0x2a5e4a38506952b)) (q (w 0x140454cc9b10609 0x26b64d685009537 0x18ea4e1c9c304b1 0x26d41824a9d94aa) (w 0x141a550c259153f 0x29d42804aa38816 0x2a964d5850094eb 0x185a553ca8b08a9)))) (q (q (q (w 0x2aae2ac8aa98c0e 0xc2c556c9910c71 0xadc5264aaf856e 0x42c22a4ab18476) (w 0x2ad654582729567 0x2ade085823b08aa 0x167c31c4ab98992 0x24ce08289329577)) (q (w 0x18e2393c75f0e4d 0x132c41c4abd8ba2 0x1ae634c86b8957f 0x1a560c40f0a09) (w 0x49a343c6890d0e 0x1a6437e468981f2 0x7060e081f08dfb 0x772378c6990de1))) (q (q (w 0x102c1bb4a6f94de 0x1b7636e81dc9587 0x18da562c5e904dd 0x17842984ac78bc6) (w 0x1cbe397839c9593 0x2b2e16782c903e1 0x295a566c9910c79 0x23dc33782e10b2e)) (q (w 0x1e2c3c44a579226 0x177c567c75b0f13 0x29941bb4ad18a0e 0x23ec33888fc94cb) (w 0x1ba43d386b095a7 0x2b5e3b3872095ab 0x1c2c2ef86990f1d 0xbb44f18a468d33)))))) (q (q (q (q (q (w 0x1c963c5872495b3 0x32c1254adb8d6a 0x2b7e56d812c95bb 0x1ec452385e51395) (w 0x2b8634d87b18de6 0xc22571c5050eaa 0x1c43e14ae58e0a 0x2ba62d4854495cf)) (q (w 0x1a575c5e50cb5 0x1b9a340c6830d02 0x2ad422946839272 0x2bb6085823b156b) (w 0x1a4634984bf0d21 0x1aca549ca931055 0x2bbe38286b38f3a 0x2bce1848af1824e))) (q (q (w 0x2bd607c80d1024d 0x29f257bc2eb04e9 0x199a57cc4c9154a 0x1bc0964afb8c4a) (w 0x4aa57fc0dd15fb 0x13244154b0180d6 0x12142204b0389a2 0x1d54093850701a2)) (q (w 0x7bc1d64b058d5e 0x3242518b078496 0x110c52d84410782 0x128c583860294b7) (w 0xf421f8641096a 0x117c52d80bf0036 0x181c18c83630856 0x296e2ad80670322)))) (q (q (q (w 0x2c0a466c8cd1015 0x1412581c4bf14b6 0x2372583c40b14ca 0x174c2824b098d2a) (w 0x23341a086949617 0xd741ac8b09146a 0x6d40c883410632 0x23362ad855900ce)) (q (w 0x2024584c40b15c5 0xad4205888a961b 0x2b8c34d8701060a 0x2c0c58682ed0f62) (w 0x2c2446247b1836a 0x1ec425c89610856 0x19c0da81910632 0xd0434a88cd1606))) (q (q (w 0x1ec614d8aab036a 0x8ec20589c30a09 0x206c466c0db056a 0xd741b188d3147a) (w 0x6d41a08ab711c6 0x2afc47149c39226 0x22744e184bf14b6 0xa6c55587b10ce2)) (q (w 0x270e1ac8a2a8f63 0x19c4515c27b1109 0x181c18c89c294b7 0x270e2ad855900ce) (w 0x11041e084a30759 0xc641b4842b0886 0x21d42648ae2957f 0x21cc55f840b06c6))))) (q (q (q (q (w 0x27b40da887f1386 0x9ec18c819100ce 0x1ec655587b114b6 0x1a5c37d8af71041) (w 0x140234bc10b0e8a 0x17ac13947458eaa 0x1bcc55fc45314b7 0x102c582869b0d2e)) (q (w 0xfac442866f0bf2 0x21d41b4810b0d2a 0x1a5e43983410632 0x19bc11c8a4d1109) (w 0xaf41d684750c06 0x110422188010782 0xd8c21589f91432 0x19c0da81910632))) (q (q (w 0x1a5c43f855b0aba 0x21fc4e181c70442 0x15740da86071106 0x64403389ed0536) (w 0x1a5e3d8827b0632 0x114a4e1c33d0a8d 0x1cf455f4a198bd6 0x2bbc095473d8de6)) (q (w 0x42c39e4abf8616 0x298e531870a95c7 0x2c0e30d82ed1539 0x2a0a584c0dd0259) (w 0x12fc22f4b0d944a 0x2062587c50101f2 0x293448782b513f2 0x64418c823b1562)))) (q (q (q (w 0xd8c2158067036a 0x2ae447049f98f62 0xc6451a83689563 0x237451ac0670322) (w 0x8ec55c8a929623 0xa6c3d889f91562 0x18ea4fcc341036a 0x1e94549c2590bca)) (q (w 0x1d5c558c6930dd2 0xc12589c5071573 0x19bc34982e10e06 0x28a412c86190dd2) (w 0x1ba258ac0db056e 0xadc12c8b150d22 0x28f2348c49101b6 0x110a51aca3506ba))) (q (q (w 0x151400580e7067e 0x10ac30181cb0496 0x19c0c8831906d2 0x25842428a56947b) (w 0x72c21284bf0a8a 0xd745888aed156e 0x16342c981c7147a 0x28d40f581ef074a)) (q (w 0x64430383410632 0x15742ac8067036a 0x2c321d2c2b70ab6 0x102c5104a3d856e) (w 0x1a4c3ab850715c6 0x18ec3d187a50d36 0x12144b047a58682 0x19bc2fc86190f4a)))))))) (q (q (q (q (q (q (q (w 0x181c18c8a3d05c2 0x157403381b50322 0x19ec1f582b70536 0x1a5c3d884fb074a) (w 0x18ea1d2c29b13f2 0x1a6c3d18b0509fa 0x42c21285e30e7a 0x1e961a08aed156e)) (q (w 0x141407c84bf12d9 0x25862158755160a 0x1fea510c1030ff5 0x1bcc510827505d6) (w 0x202420589610d36 0x206c3d2880b06ba 0xadc14d89f9036a 0x2c3c13943a5874a))) (q (q (w 0x238c37987570856 0x1ba4576869b0d26 0x28a412c85e30dce 0xe9406d84910d22) (w 0x6d43038341056e 0xa6c11d89f90aba 0x1adc4ff8258874b 0x117c07c82728abb)) (q (w 0x233434d84bf0de6 0x28d4205881912c2 0xd741b1842b11a2 0xa6c11d81b50c0e) (w 0x20da348c7b1121e 0x1a444708ab70996 0x6d41a083a51232 0xe964fc87b10536)))) (q (q (q (w 0x1a4622a89ab0a09 0x20a2349cadb0255 0xcf4223469b820a 0x21d426488848de7) (w 0x1a4426588228f4b 0x2234445810b0816 0x1a5c14d8341074a 0x2336555835906c6)) (q (w 0x1c244b0c91b1045 0x102c283875d0ebe 0x200c44d8491057a 0x7341d28897146a) (w 0x185c34b87b10536 0x7363038559119a 0x22442cb82bd0c79 0x1ac1fc83990666))) (q (q (w 0x1abc3aa812b0a0e 0x200c3d984910f46 0x225c0858a350e7a 0x6d41d2888d1136) (w 0x1a5c3d8829b0682 0x7341ae88cd0c2e 0x2a4a0e6c5590c0e 0x28ea14dc7ad0dde)) (q (w 0x227434a888d06c6 0x225c0e3867103d2 0x185c13e827f1136 0xd043038191036a) (w 0x156c2ac80670632 0x9fc52243a5839a 0x181c0c883630c2e 0x156c2ac80670632))))) (q (q (q (q (w 0x1a5e1d2824d039a 0x73234ac69510e9 0xd040da869504fe 0x10bc4fb46958d2e) (w 0x1ec617588388ebb 0x102c41c811304ed 0x19c447188d30476 0x1a5430b83a5036a)) (q (w 0x9de2ac86070d2e 0x71c0f582211255 0x64413b861704fe 0x13ec2ac80670c0e) (w 0x9fc4414277839a 0x2a0a13bc277039a 0x2a7c12b43a585d6 0x1a5e2cb86368d2b))) (q (q (w 0x23362cf82c10c71 0x24ae11d82eb1495 0x26ac27f49f9856e 0xe744c9875093ff) (w 0xb6614c82d89327 0x27e40e6827f1041 0x73213bc277036a 0xb7a0e6c27704f2)) (q (w 0x239213bc2db03c6 0x18e42ca85970a8a 0xadc39e87b30f46 0x1fac46a888f0216) (w 0xb7e4d2825885b7 0x269618489d504e9 0xd8c2128aed11c5 0x206c2568a350882)))) (q (q (q (w 0x6d412c80d101b6 0x246415b89130682 0x2aac0e688f10cee 0xe9441c49f98476) (w 0x27e437487a70dea 0xf0c2a243a5836a 0x282c3fc49f98a8e 0x111a1d2c3a51443)) (q (w 0x12b440d4a3b863e 0x2916515889c947b 0x28d440643a5874a 0x28d60e688eb01b6) (w 0x110a525caf10615 0x19d45084a578856 0x2a4e0e68aab074a 0x95c2f1819705b5))) (q (q (w 0x223c15b823b15da 0x42c39e87b30dce 0x2a4c13d88d50fd6 0x156c2ac8341036a) (w 0x19d443b867111de 0xb6e0e68aab074a 0x19d42acc27b10ed 0x156e0e68aab074a)) (q (w 0x19d439ec91b1059 0x96437487a70e06 0x223c15b823b146a 0xd8c33888ef0ab6) (w 0x2aac1d2867505b6 0x28443f542db839a 0x19d40e682db0ab7 0x14ca16dcaab074a)))))) (q (q (q (q (q (w 0x28542ec43a58bd2 0x28562f385508dd3 0x10341bf4a3588a6 0x2a7e2da86569527) (w 0x4ee09d813d13d1 0x1592555c79d0f6d 0x2ade303856b0a52 0x1da256dc5c503e1)) (q (w 0x139c22d4a2d945a 0x10c4271845a95c7 0x2bc6219846095db 0x1dc2582c42b08c1) (w 0x165c2a9863913a6 0xfb42e747718a4a 0x2c362f3855493a7 0x1e1a4f6c31913d9))) (q (q (w 0x136c49347878f3a 0x2c4649685d8961f 0x148258ac5e10aa1 0x1da258bc4af082e) (w 0x2aac3ba47698f3a 0x2c663a1844e9557 0x5623bbc78b0eed 0x165c31c417382e6)) (q (w 0x2c762d986649637 0x1daa58fc3750a71 0x1e1c391476b8f16 0x1e1e58684528e47) (w 0x71a590c4ab0ca5 0x1592110c22100c6 0x3bc2214b2380b6 0x18dc4bf85de964b)))) (q (q (q (w 0x2ca61df8520964f 0x1172347c68f000d 0x13a422e4b2b89c6 0x2cbe4e7865c965b) (w 0x16d42ee872306fd 0x14942a94723881a 0x2cce1b083969663 0x115a59ac4e912d9)) (q (w 0x1c2a3ddc7bb1512 0x10342ef470b8e1a 0xd1c2928554966f 0x47c008811c9673) (w 0x47e555865c823b 0x11023bac79d0ee9 0x7fc2a2479d8956 0x165c56683069677))) (q (q (w 0x1b2e38686ca860f 0x281259ec70b0611 0x19b2502cb0f05e6 0x882335c66b0bde) (w 0x6440e442218322 0x92e0c9824a8393 0xdb2318c5930c61 0x163c2e6436d8632)) (q (w 0x172e2c785ca8b9b 0x14aa1b5c31906d5 0xc641b4452b863a 0xcfe18b833e86d3) (w 0x173a0e3c191038d 0x16342d645cf8b1e 0x16be2c685ae8b5b 0x6ba2d8c58d0b61))))) (q (q (q (q (w 0x63c0d641af831e 0x6c60c781b0835b 0x185a0d9c18f0365 0xa8456e466d8c12) (w 0x274e2c789d28543 0x6f22d2c5850b49 0xc3c19541bd8312 0xca618783288657)) (q (w 0xd521a8c31106a1 0xc441a943558622 0xc9e187832686a7 0x149a2e0c5870b81) (w 0x61c0ce45278b12 0x67e0c3819e833b 0xf7a56ec11315ed 0xeac4f543df89b2))) (q (q (w 0x253e00a894e93d7 0x1a346c68d000d 0x1a2c00346858d0a 0x1a2e36c81dc800f) (w 0x77236cc6db03b9 0x1b940fc41dd8dbe 0x1b6e395839c83f3 0xe7236fc72d0739)) (q (w 0x1ccc1ce46e58e62 0xe7639a839c8e57 0xee2396c7370771 0x1cec1f043b98e72) (w 0x149e3b1852687c3 0x17b2398c7930bd9 0x1e5c2f647338f32 0x17b63ca85ec8e6b)))) (q (q (q (w 0xf82363c7b30d8d 0x1e9c0fc43e18f66 0x1cb63d3872c83f3 0x1a9a398c7a70e61) (w 0x1e2c1dc46a78f16 0x1ade3af86b68773 0x1b12364c75f0d91 0x1e7c34546c58e1a)) (q (w 0x1b6e3cf86da8d17 0x1b62342c7a10d09 0x1e8436f46d98f42 0x1a863cd86a08dbf) (w 0x1b3a355c79b0d55 0x1e6c36a46cf8f36 0x1c363cd870e8dab 0x149a387c79b0e2d))) (q (q (w 0x1dfc38c45278f36 0x1e3bf80068e2f 0x1b920eec77f03b9 0x1d4c35146e58efe) (w 0x1a963a986a48d47 0x1c4235ec7530d79 0x1d4c38d47118ea6 0x1c6e3a9874c8e33)) (q (w 0x1caa346c7530d19 0xe9c00d472b8ea6 0xc6e18d801a874f 0x6a18bc3170035) (w 0xc3400d4737916e 0xc6618c801a861b 0x6a18ec31d0035 0xeac00d43a18742))))))) (q (q (q (q (q (q (w 0x1ce6438801a8757 0x6a39dc8ad0035 0x22fc00d474d9142 0x1d7e461801a8ea7) (w 0x6a3b1c8a50035 0x1f9400d477f9162 0x1e4e454801a8f17 0x6a3cac8890035)) (q (w 0x201c00d47978f92 0x6600c83ac8037 0xeb23ccc8470759 0x541d6400f801e) (w 0xeb642f8798802b 0xa82295c1950a55 0x217439b42a18326 0xc36422830c8e6f))) (q (q (w 0x149a18ec1950639 0x20f439c4527831a 0x1cee42b873a8e73 0x1d4a3a6c84b0e99) (w 0x21ac3af475390ce 0x1d8e42787628ebf 0x1e2a3bfc85b0efd 0x214c3c9478b8fba)) (q (w 0x1e5642087948f27 0x6a3cbc7c10f2d 0x17bc4f5401b8ffe 0x1e6e004894e8f33) (w 0xbac4b489d50601 0xad415b88188603 0x8fc11e8a6e8f3f 0x1e861998398847f)))) (q (q (q (w 0x3c00a80191175 0x44c13847a79216 0x1bf413847b385d6 0x523e4c7bd0f83) (w 0x193a3f2c4e509d6 0x211e2d78807840e 0x110422383c30bf2 0x25a242fc4ab12ca)) (q (w 0x3b439c487185f6 0x165c59b488981ca 0xd1c44948a1845e 0x89417e48a59116) (w 0x22a63128a670cd2 0x115421483490d0d 0x16d444948ad88a2 0x22de11d87b29163))) (q (q (w 0x22fe15b82bd1005 0x20a2423c8470c95 0xf0c42348c385d6 0x25ac312894f887e) (w 0xc7c29849eb8956 0xc0615a830094df 0xbac11d82df12d1 0x2cfe15a891a966f)) (q (w 0x193a5a0c1031069 0x3e42304b438972 0x2d1e2058380968b 0x1a1a5a4c6250cd1) (w 0x130c5064b4b81fa 0xffc203839c941b 0x2d3e2cc85d6969b 0x14025a8c5f908c1))))) (q (q (q (q (w 0x12fc3324b53898a 0x40c4ad4b558b66 0x90c1384b5785f6 0x1e9a5adc0fd16b3) (w 0x17ac1384b5d89da 0xb1c0ee86fe96bf 0x1bfe00386ac858f 0x19725b0c0f30881)) (q (w 0xc325b1c2fb09a2 0xe425b2c0e901ea 0xbec41a4b6786b6 0x2dae1e3864e96d3) (w 0x27125b6c357126d 0x3d44e04b6f896a 0x120c220845b0182 0x2dbc3d384a309da))) (q (q (w 0x1894215886316da 0x3d42204b718c1a 0x2dd6069868c96e7 0x14945bbc5b50aa1) (w 0x2dee2f2826e96f3 0x244c00780150ebd 0x2dfe2ca85d696fb 0x61c0c6853310a9)) (q (w 0x2d2e0838b4a9703 0x2e0e404835d1021 0x20d25c2c10304e1 0x1b2c0ba4b8789a2) (w 0x256e4b8895a9713 0x2e2e3b087550dfa 0x22f45c6c5970a61 0x2e3e18783151156)))) (q (q (q (w 0x16142c586391219 0x2e4e30d8b1a9723 0xcfa5cac0d10881 0x5c422283c50072) (w 0x10ac5b04b9781e6 0xac430f863a96c3 0x2e6619a83988563 0x116a5cdc0d10885)) (q (w 0x85432c4b9d8c1e 0x83c5bd8b9f8422 0xd7422d4b7b8422 0x1a3c3894ba18c1e) (w 0x2e8e187802b064e 0x20da2c4c5890a65 0x83c13a4ba58206 0x2b2431b4ba78422))) (q (q (w 0x1bfe37f80e29753 0x14602780510aa9 0x5e25d5c5250a61 0x34c24c409f813e) (w 0x1cbc37286870e96 0x9a42fd864e975b 0x162c2c38656975f 0xb9c311865a9763)) (q (w 0x84410981789767 0x2ed61ae855e8427 0x16225dbc42b0889 0xb9c18245898b0a) (w 0x2b2656486389773 0xc125ddc03f062d 0x26f25dec2ab05ca 0x3cc2224bbf8856)))))) (q (q (q (q (q (w 0x63c5dd4bc18856 0xd0425f845c9777 0x2f1631186589787 0x12f25e3c10304e5) (w 0x29a5e4c4430782 0x6418c40938126 0x2f2e387872e814f 0x1d8a5dcc2ab1771)) (q (w 0x237400c800f002a 0x1c044b8865a979b 0x40c37e8274979f 0xc125e8c76105d6) (w 0x10ac2324bd38e16 0x2f3e5e7830488cb 0x2f5635987050609 0xc22577caef0259))) (q (q (w 0x18a43284bd7965e 0x256e49e895a97b3 0x141a5edc6b90255 0x1c941c04bdd935e) (w 0x17e421f4bdf8d6a 0x2f8e25a87a697c3 0x2e825f2ca2d0a61 0xf0419f4ba18856)) (q (w 0x3a45f3c4410886 0x29545484be98016 0x116c032811a94ab 0x3c19f4beb88be) (w 0x110422183c117db 0x2fc637e877a97df 0x2a7624882bd1539 0x1caa5f9caad0609)))) (q (q (q (w 0x1cba5fac4cd0986 0x2df25fbc4cd0986 0x27c25bec9130032 0xd045a24bf9890a) (w 0x2fee3de865c968b 0x2ff637d86b70249 0x177a4e4c6711391 0xf8c20f4bff8b2e)) (q (w 0x102620485069803 0x1412601c4910a01 0x6a602c12d1246 0x14c2603c0f301ea) (w 0xd7c0534c098ece 0xbb454e40a786ae 0x25145d44c0b8c36 0x24f41384ba98ece))) (q (q (w 0xc142f28c0d8e02 0x40c15e8a9d181f 0x198c2b34c1185d6 0x25f2609c35d1742) (w 0xcc41cc4c158856 0x187431b43318832 0x2b36566830a982f 0x2b3260cc2bb0b3e)) (q (w 0x1e41cb4acd857a 0x301e0748c069837 0x71a4adc2ed12b5 0x30762b2855f0446) (w 0x1412572c6b315c9 0x118425f80f91716 0x20c1984c1f88b6 0xe5c4fd84228663))))) (q (q (q (q (w 0x308e2c8852a9843 0x30964ad87010611 0x3a42214c2785da 0xd7c1c283191853) (w 0x1732615cc150856 0x2dac4e44c2d844a 0x186c50d830896d7 0x30be23a86309437)) (q (w 0x195a618c4330635 0x195a4ccc5011332 0x25c0b84c338c36 0x13441798bd6986b) (w 0x267e302899e986f 0x173a61cc1031055 0x1b40954c3b87ce 0x10ac615845a987b))) (q (q (w 0x30fe17588349857 0x310619085a10a61 0x6f2621c2bb0615 0x9c2622c6dd0daa) (w 0xcfa623c10305d6 0x1b41aa4c498786 0xd42625c38106ee 0xbac0bc4c4d80a6)) (q (w 0x6e41374c4f8206 0x6ec139426f85d2 0x1b743468b4b18a3 0xddc44f4c538dc2) (w 0x141262ac311061e 0x13b422d4c57899e 0x2bde0818af698b3 0x157c16dc2db0ac1)))) (q (q (q (w 0x18e262dc6050caa 0xfb41b54c5d856e 0xc62630c55718bf 0x12a424e80bf001e) (w 0x318e032843f0886 0x6ba632c4cb1041 0x104428f4c678666 0x16d430d898098d3)) (q (w 0x31b639887b498d7 0x31be30285cd0ccd 0x1ed4638c9451635 0xf240b4809a98e7) (w 0x2b405981fd006a 0x165c30d86e8806b 0x5a62858a068137 0x211a0fec4ab088d))) (q (q (w 0x165c56443c98a7a 0x1ba663086648a17 0x2c8a391c3470e45 0x251c2814a0780b2) (w 0x31d624888829647 0x18f2285c2b70a15 0x2f9615b859717ca 0x14044d5c9ab08a1)) (q (w 0x186c53987b498ef 0x31ee20785de98f3 0x2b4263ec07d0635 0xdaa63fc22f081e) (w 0x3206230845f07d6 0x1542641c6090866 0x1972642c5b7068a 0x2b3c2834c878b6a))))))))) (q (q (q (q (q (q (q (q (w 0x14fc0d74c898bba 0x178c63b4c8b807e 0x2d542a84c8d94ea 0x319a647c347123a) (w 0x2a5c31e4c67866a 0x32462d48650952f 0x1582586cb0d1239 0x1412649c55f039a)) (q (w 0x14a42a14c958996 0x319c2234c978ad6 0x3d407487389933 0x2a1654285009937) (w 0x181c2b585291925 0xd0c1ef83e0993b 0xf7e4b889390b76 0x2e321f0c9a30aa1))) (q (q (w 0x268c2aa4b8d8a4a 0x327e1ae838e9347 0x10fa4efc9df0bad 0x10ac21f4ca1863e) (w 0x32963028b489947 0x1c8a653c333087d 0x282451a472380e2 0x5440ba4a359272)) (q (w 0x32ae55586589953 0x14ca549c0711525 0x109c63b4cad8a4a 0x32c624384c1195f) (w 0x167455189470c79 0x42c2294cb3891a 0x32de2948602996b 0x110265cc2ed1181)))) (q (q (q (w 0x5d265dc43f007a 0x13443de86cb05f6 0x15cc1b549439286 0x36c0934cbd8afa) (w 0x330613d886e997f 0x32e628e86751971 0x330e26d895d08ad 0x1104662c0c10619)) (q (w 0x331e23b847f1976 0x332626482ed12b9 0x332e18783111585 0x2af432c4ccd8e4a) (w 0x1c0c3da87a30606 0x8ec15b87310f22 0xbb430d83150626 0x2c3c26d87ba957b))) (q (q (w 0x1eee18983110226 0x111a662c0ed1989 0x2012667c0f1066a 0xc444bb4cd1856a) (w 0xd642af49778626 0x1d1a669c60b0b86 0x132c0898cd59712 0x5f40a24cd792ee)) (q (w 0x139c208851a99b3 0x2ed63078bb499b7 0x44c18983111985 0xc4466a84569987) (w 0x13ac3354cd58626 0x64007830c99bb 0x3386307846099bf 0x26f2671c2050359))))) (q (q (q (q (w 0xccc22149bd8c1e 0x9a4122814899cb 0x33a61ae839499cf 0x32d2675c4b90ca1) (w 0x2ddc4574ced9272 0x304078830c96ef 0x33c63e0874699df 0x193a679c6f104b1)) (q (w 0x19c425c895392a6 0x257267ac1450c4a 0xc440858a7d0992 0x12e40a24cf78626) (w 0x33dc451842b1976 0x33d446082ed061a 0x32ec2fc895299eb 0x254e18686770956))) (q (q (w 0x228c41282eb19ad 0x51407684b913e2 0x254c4538cf50fc6 0x22e4663830d0272) (w 0x33d620a851e92a7 0x49a67bc6f10edd 0xfac230495592aa 0x182422f4cf988be)) (q (w 0x25564aa845299f7 0x6267ec4ab114d 0x31c06688b519f2 0x3044f84cff8c12) (w 0x230267fccff096a 0xf1c45389c915f2 0xc4c1888485095e 0x19441e184449a03)))) (q (q (q (w 0x170c6114d019a02 0x180c30b86650a76 0x230430286711392 0xc444d68af9097e) (w 0x121406580cd0626 0x96436081588197 0x11040658cfc8a77 0x340400c80c1019a)) (q (w 0x30445a8cff1146 0x3343ce40cb819a 0xfac27a46c18182 0x330c451845f08c2) (w 0xbb436088c1104a 0x1b0646080c7019a 0x6457cc4b513e1 0x33f611d8b849987))) (q (q (w 0x25a267fc4b913e1 0x340622b87470dfa 0x32c2f786250d81 0x1b063388ca48197) (w 0x25da652c5711551 0x8ec3d986fb1512 0x20940a382d3110e 0xfac66149778532)) (q (w 0x228c304845f08c2 0x33406088b512ee 0x331c4a980cb018e 0x36c29d40cb9172) (w 0x110a29dc23b0586 0x11024a9c4410782 0x330444349779792 0x124409c853b1793)))))) (q (q (q (q (q (w 0x14ee40288a7117a 0x33144bb80cd0289 0x21ba29dc53b0fc6 0x331645c8cc384fe) (w 0x340e376876b0a69 0x1d5c321c9450c85 0x341e15b8d059546 0x5846838ce7110d)) (q (w 0x121419e88ab1776 0xcd444f88bd0882 0x32c29d8cef0886 0x229c18688b9198e) (w 0x32d466687429777 0x21ba673c3110626 0xfe41cc8d098afa 0xcd422384850a0e))) (q (q (w 0x4ac0358ce7113e 0x1d1c49c86b90eaa 0x10ac451810b196a 0x33bc18983111776) (w 0x14ec66287e3061a 0x229c66388b90196 0x342e1b189369777 0x228c686c4ef19f5)) (q (w 0x2954687ccd71182 0x31c09c82eb056e 0x34460668441090a 0x40c17589431a1d) (w 0x3444443827d0fc6 0x31c41289530032 0x14ec6778bbb019a 0x22e46638139116a)))) (q (q (q (w 0x31e45380cb117a 0x27ea066cc0d0609 0x19a229dc35d0ae2 0x272a4a1c2a3053a) (w 0x2af44434bbb8c36 0x1c941be4cc784fa 0xbac0898d0099df 0xc4427488251146)) (q (w 0x2eea680c4bf0626 0x3404460861b18da 0x8ec18a8313097e 0x253455585509a1f) (w 0x344618a83110b6a 0x335239aca890e69 0x2aa266ac2fb09b6 0x2cf43b74d138ad6))) (q (q (w 0x2af45e44b3d971e 0x22e40658d15917a 0xc4408584569a2f 0xbec67e4d198626) (w 0x1ccc37e88251a37 0x186c18a83130476 0x347e25484469a3b 0x348633a86050c2d)) (q (w 0x22e40638d171182 0x22bc2b58b8e9a47 0xb8433385b30aa2 0x1cc43bb82710c32) (w 0x1cfc3a186fd0ece 0xc5418983110e8e 0xc440858cb50c0a 0x186458e4d258626))))) (q (q (q (q (w 0xc4450487910aa2 0x21ba58ec3150626 0x2c743b28b8f0af2 0x349445184e90c0a) (w 0x1f8c33a88870476 0x201425689f09a4f 0x22ba694c0d101b6 0x348c43785731a4e)) (q (w 0x345c4608cc50196 0x1d92063c8b9018e 0x31a065cb8f19da 0x116a063c8b91982) (w 0x19422f4cc58856 0xf0c2d74ced88b6 0x348e17583089a2f 0x34ae304842b19d9))) (q (q (w 0x1bea58ecb1d1181 0xbac0ba8d2d8d92 0x2094697c103188e 0x221a698c4bf0476) (w 0x34c66988d3384f6 0x21bc698827f0fc5 0x1542698cd2b0272 0x23042da82ed023e)) (q (w 0xbb4688411f8ce2 0xc54188811e9a23 0x34c669880c6823f 0x157c0e283f10b9d) (w 0x10c400a4d358aca 0x27ec230845d07ca 0x1640318609072e 0x2cb469a845c9a6f)))) (q (q (q (w 0x18241b3856500c6 0x34e60318460965b 0x199433485c505f9 0x444a181490902) (w 0x250e33a8607018e 0x1d1c36582eb02e9 0x12fc412811308ae 0x34ee09c83130622)) (q (w 0x250e69888a31286 0x24b6298892d0bad 0x22ac44f85970816 0x16cc30b856b0ae2) (w 0xc3c360866b117a 0x21ba69ec607062a 0x32c3f14d3f8ae6 0x32e18983111986))) (q (q (w 0x339c44f8361134d 0x269e3038529140e 0x151c673c5ab0359 0x11fc00a83390a86) (w 0x9fc13e82a10c06 0x170c32f89a70fc6 0x22d40658529193a 0x34c445180c70012)) (q (w 0x19c44a188a70c0e 0x335c41240cb9a7e 0x4e40658d3d05c2 0x250c4538d311146) (w 0x227c6668b18934f 0x2c6618983110ae2 0x12fc58c80cb0c2d 0x228c4a188a7134e))))))) (q (q (q (q (q (q (w 0x1f8a065c6071a62 0x257408589439986 0xc4453e84c905da 0x30ec1cb49a78626) (w 0x229c33b8d149633 0x185a4d3c8c1134e 0x32c4d386071a7e 0x2e3a065cd311146)) (q (w 0x186c68849a78ed6 0x19d433b88c1117a 0x333625f85189987 0x7f42f9853d0c2d) (w 0x1c40954cd792ca 0x34561fc83769a23 0x4423b84ad0289 0xa746374d3d914e))) (q (q (w 0x52427c81e90546 0x1474290847d07ca 0x108428c429d8022 0x6041d483a308fa) (w 0x345428c42a399b2 0x32d43a187251a76 0x34f414e82a30fc6 0xc4c188836f1986)) (q (w 0x22bc4538011061e 0x30b4334429d9146 0x11f630282a38cca 0x120423e8cd51181) (w 0x146420b8411002a 0x229c09c88b51a76 0x2094089829d113e 0x1eec46044819146)))) (q (q (q (w 0x54208851f0fca 0x12cc258815f117a 0x22d42408477028a 0xa7444f88a70022) (w 0x22f20a2c8a3104a 0x19d433b88c10f76 0x229c4518825028a 0x1dec37e8a46828b)) (q (w 0x34c40a280c682bf 0x22dc44340c78196 0x1d1c37e886f04f6 0x209408984cb08ae) (w 0x228c065c3130622 0x962063c0c71a62 0x34412c41458476 0x7260e48068853b))) (q (q (w 0x27da240c42b16dd 0x30b621587bb81d6 0x11fe23f84770881 0xe52637c1d504d1) (w 0x1bf46234cd586c2 0x17bc2fc8cec99b3 0x5d469682709a2b 0x246c4ea87b29a63)) (q (w 0x34f615e83049a77 0x111a063c0c71171 0x10bc2204d418666 0x22d400a8cde9a87) (w 0x351610485b099bf 0x337a6a3c42f19c9 0x19aa6a4c4e309ce 0x2e726a5c3e507ce))))) (q (q (q (q (w 0x2e761b1842b09ce 0x21c60898a5d10e1 0xefc21f85f90c95 0x331c45e4a5d8776) (w 0x146433a86771182 0x2af445e4cc78952 0x353633a86771182 0x22f427c813515f1)) (q (w 0x35342908d0f1a02 0x331c254827d110e 0x2de2663c3a3073e 0x22bc45586f90eee) (w 0x20942b9857919fa 0x353418886090c2e 0x343e68088c105da 0x8ec68c810b19e1))) (q (q (w 0x228c687828099e3 0x340446082ed19e2 0x12fc45c87e3049a 0x331c257851919e3) (w 0x185a257c8b91a9a 0x181427488a31a4a 0x353411d8d1d1182 0x12a428c88bd1172)) (q (w 0x331c3f18d4d095e 0x8b462244af9172 0x1600288b31086 0x2f22421c2bb1575) (w 0x2c72257c8b9095e 0x8ec67888b396f2 0x15e444388af1156 0x21bc13f827b0ae6)))) (q (q (q (w 0x2aee50488b90622 0x18143038b771181 0x22e418a83111576 0xbb41384abb9412) (w 0x42c5bbc23b163b 0x9ec3f18887188b 0x2304451886f04fe 0x185c663c6050c12)) (q (w 0x2aee45c893d1576 0x331a680caa91171 0xc4c30d87330dfa 0x1542663c23b062a) (w 0x340445783150622 0x1f8c0858b1c9a1f 0x1bf44378d1984fe 0x228c11d8d0f0ef6))) (q (q (w 0x16d445c86170c12 0x22e45e48d01115e 0x340430288c09a03 0x343e45c8d018c2e) (w 0x349c31284ab108d 0x3304437827f0af2 0x22e468784af1182 0x9642598cd0895f)) (q (w 0x33c46948519171e 0x15e468c87e31146 0x2aec3b286e704fe 0x15443bd86fd1172) (w 0xc4468784af0b6a 0x2f24437823b062a 0x34fc45744af9172 0x12be45c8d0f095e)))))) (q (q (q (q (q (w 0x139446088711049 0x21c625f83130622 0x2f2255dc2070b61 0x12be45c84af1a9a) (w 0x221a668c43119d9 0x228c438c27b10e2 0x127c4234d0f9a92 0x11f44608abd117a)) (q (w 0x269c2f64d198752 0x15e468c86190c4e 0x221c11d86170ae6 0x343c18a831304f6) (w 0x34ca2f6c86f1172 0x22e42f689a79a9a 0x282445945ed90de 0x8ec038837b0e3e))) (q (q (w 0x9ec13f88870fc6 0x15e4455830f0622 0xdee30b8573115e 0x105444f87c7134e) (w 0x17b466f841107ca 0x21bc25783f91172 0x1de43938c548bdb 0xc441b788b38aa2)) (q (w 0x181446085b5062a 0x22f24d3c607115e 0x337c6638483093e 0x227c13d8411110e) (w 0x12bc1fc80c7134e 0x23042f985ef10de 0x331e45c85ed0c0a 0x331c1f2887119bd)))) (q (q (q (w 0x21bc2f686091146 0x221a2f6c4af1172 0x22e413d827f19e2 0x29761de8a5c90e3) (w 0xdea438c87110dd 0x22e4438886f134e 0x1f1c20b889f07f2 0xdee25785ed0836)) (q (w 0x330c4578c971679 0x145c2868cb9045e 0x106c3e3837b0cee 0x17b41de83bb077e) (w 0x229a1bdc8b9095e 0x12be392837b1996 0x12be2578d09113d 0x20941708cfd1791))) (q (q (w 0x154446085b315f6 0x1d9c5048b8f16f2 0x1f8c62a87210e3e 0xc54188860904fe) (w 0x227c20584af0df2 0x22ac1bd88a71a12 0x21bc2b988af0af2 0x2e3c3128c8e8a2f)) (q (w 0x1c7c30287671412 0x29f462a88c10e42 0x15e445785171146 0x227c205886f0ae6) (w 0xc4425787431a12 0xdec45383150626 0x1e242ed44af9a02 0x17b615b82568a2f))))) (q (q (q (q (w 0x102c48e893b18a9 0x229a3f1c313113e 0xc32065c37b0196 0x33b44f88cbb017e) (w 0x2a8c25f848508be 0x299421586090a0a 0x228c44f830f0622 0x21c61bd88a70196)) (q (w 0x10fc06884851625 0xadc215833319ca 0x32c451837b114e 0x13b466f493b90e2) (w 0x2d942a48ced078e 0x2db4672843f04ce 0x269e304842b0666 0x19ec4d3893b110d))) (q (q (w 0x18cc43880cb1146 0x334249dc4af06f6 0x39c66f830d09da 0x10fc65d8805065a) (w 0x2a5c242849113e2 0x19ec15b842b16da 0x24ec45585970c66 0xdec4538609095e)) (q (w 0x2f2443880cb1146 0x28fa438c8711a12 0x1e6427686030192 0xd7c66f852b061a) (w 0x2db41968333066a 0x22c2158399072e 0x22d442281210502 0x103c3e383f90c12)))) (q (q (q (w 0x32c4518d090cf6 0x229c438840b113e 0x3304257837b0c66 0x22c437452b9286) (w 0x3424295835d072e 0x103c20587c7113e 0xdec453887107f2 0x2fea295c0cb1146)) (q (w 0x9c428285d30dfa 0x12fc07c8b8b184e 0x8ec2158ba1137a 0xdec4538cc1110e) (w 0x12bc33888c105da 0x14ac45e80cb1146 0x1f1e21989bc8f33 0x182460e8d370ac9))) (q (q (w 0x47a438c57106ba 0x10ac22d811f897e 0x12bc3cc88af0c12 0x32c451852b117a) (w 0x128c08f84829277 0x24ec1ab8cdf0c4e 0x1e6445784810856 0x22f406588a3018e)) (q (w 0x22ca063c4af0a56 0x32e18a83110b6a 0x17941158005148d 0xbb432c8bc50bba) (w 0xc3c2e88530800b 0x32744558309062a 0x25c43c680050b66 0x1c9c38586fd0ece)))))))) (q (q (q (q (q (q (q (w 0x315439487210e3e 0x102c06588af05da 0x31c1bd88a7113e 0x14ac45e86711182) (w 0x266c32e4005895e 0x47e07589f0818f 0xe5a002c0051171 0xf941c8437b86b2)) (q (w 0x46422e807d095f 0x1e6626585008a57 0x328a453c36b08b5 0x10c422f48ab8666) (w 0x151c67185429167 0x12b44e8493b8bfa 0x269e0728d469287 0x25aa589c4ab087d))) (q (q (w 0xe8c27a4b3d8ce6 0xc44265844e96cb 0x80c0d64b8f8626 0x2f2615b83048407) (w 0x9ca041c0830721 0xd9c6184bfb92be 0x30c6307845d08be 0x157a62ac21f0b9d)) (q (w 0x11a41ce4c8f8c16 0x183c5df4cb9876e 0xbdc17c89e8977f 0x330e01f81ac9983) (w 0x2f624ccc61b1331 0x1e2a5ecc1f105aa 0x1fcc00780150032 0x10bc07480ce998f)))) (q (q (q (w 0x104420b80149997 0x42c4af827099bf 0x7c2671c939127a 0x193c3258207052a) (w 0x8fe11f825899e3 0x3166306843118b1 0x25be30d82c312dd 0x17f44e2c4a91389)) (q (w 0x1b74367819c9a03 0x95c0fb863c9a13 0x7de4a289fd0582 0x2872687c3d106a5) (w 0x20ea68cc2ed0992 0x62c2f64d1d84f6 0x9fc41d45ed830e 0x349e2ea85029a4b))) (q (q (w 0x34a624882bd14e9 0x2ba5eacbd5024d 0x11420b1c0b302c6 0x2f1c40e49bf937e) (w 0x34ce0858272978f 0x339269bc1a915d1 0x6245e34d3f8856 0x17f452f4bc78316)) (q (w 0x347668e88609a93 0x35361768a690cb1 0x34ce0c581891a65 0x15846a7c3ed06d1) (w 0x20fc4fe85ec9aa3 0x165c5c04d539a3a 0x20fa6aac57910aa 0x11122f6cd1d0bda))))) (q (q (q (q (w 0x1bd46994d578666 0x34944304d599aa6 0xe626accd590fb6 0xefc2a14d5b877e) (w 0xf2c10485ae9abb 0x3586259864e9abf 0x97c373893d1519 0x110443482a501a2)) (q (w 0x17bc2f986050c9e 0x62433b84ab0c2e 0x219468e883f030e 0x12e43fe4d639ab2) (w 0x95c15282b50c9e 0x291c6b2c6f513fa 0x6242f7860510d2 0x347441f81870316))) (q (q (w 0x359e30b8d5910ca 0x12e467585f90889 0x1ef468c4d698ffa 0x34cc08586fd1992) (w 0x28ee0688a3a9a67 0x359c3388d3310d1 0x358c4288d5910ca 0x291c23786f49a67)) (q (w 0x20fc0c3818b0312 0x34943ed446f9a3a 0xc7c6b44d259a66 0x34406d82a50b2a) (w 0x96c12b8b810a6a 0x1dec3b986f10ece 0x212442a88591672 0x6242be85790ae6)))) (q (q (q (w 0x20fc0c681870316 0x34946ac88651a3a 0x1f6e13f87da9673 0x148259cc83b1672) (w 0xec424c4b8187ca 0x2ce659c88609a4b 0x11ba5cdc31f1735 0x1ff425c89f101a2)) (q (w 0x354c4328a4d056a 0x62c0c48a8d0dea 0x2ce44268d1d107e 0x1c0c48d881c88df) (w 0x19c443282b71aa6 0x20fc336846f10d2 0x11be59c884d1a3a 0x17b62f68cf71aa9))) (q (q (w 0x35923fec67110ca 0x17b44328bc70c4a 0x11bc0c3818b0ffa 0x62e68e883f1076) (w 0x2c4c2428aa310a1 0x14d4432831f087e 0x1de43b389af1aaa 0x21a42da85530ee6)) (q (w 0x215442488590316 0x11bc2bc857d0ae6 0x6340c381891076 0x1f6c59c884d0856) (w 0x45c3e341879076 0x62e215879c8313 0x3b44bb418d81a2 0x61e0c3886088df)))))) (q (q (q (q (q (w 0x351218ac3150a4d 0x10ac67d45278796 0x1de63038c928bdb 0x32da3e3c42b1a19) (w 0x161465c47db8c0e 0x20760088c828ffb 0x27aa41dc62516d5 0x183c609483f8ce6)) (q (w 0x21361168c189093 0x8da1efc4d907bd 0x13da11ac23503be 0x159a11bc4f30752) (w 0x2fa2279c5630be2 0x19c441d44f7885e 0xf7e1fe83de8ac7 0x159e440808b0fa1))) (q (q (w 0x20ee440807f1175 0x2dd2428c0bf15e1 0x27d242ac18701b2 0x216625c80f312c6) (w 0x2186397870d064d 0x299a432c19b04b5 0xf0c32948698ce6 0x24f449c8bfa92c7)) (q (w 0x10a407f845293d7 0x340c12d49f5868e 0x2b16562855295e3 0x14fe01f853f067d) (w 0x149459cc3470aa1 0x2dd607f845096d7 0x2f1e08c81170ebd 0x2fa636f875109c1)))) (q (q (q (w 0x14c25fdc34708a5 0x304e2f383210b32 0x9ca60cc9ed0881 0x1702641c10f0486) (w 0x132c4714c938436 0x132441c4cb989a2 0x180a65cccb91056 0x205a330c6610cbe)) (q (w 0xbec50e4cf78922 0x340e0898cfb89b6 0x2b6a53dca7b1635 0x2b6e30585690b1e) (w 0x299a5c0cb810a39 0x86c2ee4d0d8ce2 0x266c54f4d1d841e 0x303660683029337))) (q (q (w 0x1172699c2ed0476 0x11726a2c06300ce 0x27a26a9c05700b6 0x14d429983b50b36) (w 0xd7457643b5830e 0xcd40414aed8c1e 0x188426986568107 0x41426a84509aab)) (q (w 0x356638e835289ab 0x4aa6b1c5fd0889 0xec42804d65820a 0x61c09d4d678a0a) (w 0x1a060c386808277 0x1a12003c187000d 0x61c3474685830e 0x1a1e0c386868d1f))))) (q (q (q (q (w 0x1b82346c1870d19 0x61c37146e1830e 0x1b760c386dc8dc7 0x1b62345c1870d15) (w 0x61c0ee46d9830e 0x22b60c388ac83bb 0xb1a4f4c18713d1 0x61c5d142c7830e)) (q (w 0x2eb60c38bac9747 0x2d2a37fc1870dfd 0x61c6294b4b830e 0x33060c38cc098a7) (w 0x342211fc187047d 0xfec4f44187830e 0x35a617983049a13 0xe526b5c0e70e71))) (q (q (w 0x2bac5504d6d866a 0x6f26b7c2f309a2 0x1d2a6b8c68d0dae 0x35ce69286e58dca) (w 0x5d40bb804b0d1d 0x349406f814f01ae 0xf4c1ce86db0e92 0x161c28085051ace)) (q (w 0x1c244d787010d8e 0x53e23884f48097 0x228a0bbc68d0dc1 0x26bc5c7850117f2) (w 0x1c04384804b1272 0x28346b780d1060a 0x1344179865d124a 0xf4e5e987bc8097)))) (q (q (q (w 0x1a72025c2f30096 0x1b4234ec0750d02 0x34325c7c19d0d1a 0x102c2ee4bf98c0a) (w 0x35be264865c9a4b 0x35d63028607120d 0x6400780150f25 0x1a3c1ce4d7791d6)) (q (w 0x258e1e089629af3 0xbc6bdc3bd0721 0x35f619689531976 0x35fe104820702e1) (w 0x12520e0c1910381 0x2e3a24ac6db0e92 0x1b6e12b82590052 0x2e3e0ef81e905ad))) (q (q (w 0x183c0e183670ac9 0x131c260872e9b03 0x36164ea891a9b07 0x111a6c3c2eb04e2) (w 0x11126c4c33501da 0x42c1384d8b81ea 0x164c3264d8d8476 0x19c2af464d8b1a)) (q (w 0x186c4a64d8f8ac2 0x26e2da809a9b23 0x229a6c9c5770a89 0x229e3048d2b0856) (w 0x2ce26cac59f13d1 0x18143334d978bd2 0x12ac4754d999226 0x36761a383769b37))))))) (q (q (q (q (q (q (w 0x20526acc68f1ab1 0x151240ac90f19d6 0x17ac65a4d9f832e 0x330c2a14da184e6) (w 0x16340f28cc38a8a 0x43c2284da38b22 0x1f0607c87c09b4b 0xf601e80c10631)) (q (w 0x306264810b184d 0x164c15b82b51029 0x2c4a40ac2a50b1a 0x10ac65d4c278856) (w 0xbac4194da78956 0x36ae17489e89b53 0x36b613d84b905ad 0x1b8a6d7c6750c2d))) (q (q (w 0x27a26d8c2a70566 0x7ac17e4db38576 0xd1c58641eb83de 0xd3c08a8786961b) (w 0x7ae0f586668f0f 0x36d62c785930c0a 0x34e26dbc0f3088d 0x28245864d3980ce)) (q (w 0x16e44f44b0d9272 0x16442c685449b73 0x237633688dc9b77 0x24042da865d0992) (w 0x366c2c785910ef2 0xa94182870112e2 0x164c2c6864b0c9a 0x243c6da891305da)))) (q (q (q (w 0x28965128d8c9b37 0x164c17082ed1b31 0x289446e4d998b1e 0xadc13f87f31b32) (w 0x21fc6cd827b112e 0x366613f887e91bb 0x33244af87c90cb9 0x366e264810b05da)) (q (w 0x9ec43f4db58b6a 0x205402588329b7b 0x36f444b86711226 0x205646e867711d6) (w 0x96413880b90db5 0x210c58d81bb0476 0x1bf430d82b7151a 0x1ed44a287bd0de2))) (q (q (w 0x2a32419c2ed1b22 0x16442c78561036a 0x36fe49c8bfa91d7 0x35449e826f18a5) (w 0x187c380819b0332 0x2fcc18286951542 0x225c15b823b1b52 0x22d42c185971b7a)) (q (w 0x316c4808815121e 0x36643f985910b1e 0x8ec6d486948b07 0x65c6de8897056e) (w 0x243c2c188f71b76 0x20cc4804583902a 0x1ebc37e88eb0fe7 0x36f444b82b71636))))) (q (q (q (q (w 0x244c30d8611116a 0x237440a890f0b06 0x72c2b087f291d7 0x36ec6de88971b46) (w 0x160c48988eb11ee 0x237440a890f0c22 0x160e45a85910b1e 0x164665d833f087d)) (q (w 0x2c6c2ec82ff1299 0x1ddc4a287830f72 0x16d42cb87731412 0x2b5c1bb47f38c36) (w 0x18744f448158a62 0x23ae1b885d691bb 0x23de2cd859913d1 0xc2a56bca350d5d))) (q (q (w 0x257c3e44aef95de 0x42c5dd895d0f93 0x27cc54f4d9985da 0x179c3ba8b3893e7) (w 0x16d454f89f30f6e 0x7ac48949f3868e 0x164c2c186150c26 0x7946d641eb8b1e)) (q (w 0x164c2c6864b03de 0x21fc2c186150c9a 0x2404419889683cb 0x160c45a857304f6) (w 0x7960f2890f03d6 0x21fa0f5c06106d5 0x35462941e583ca 0x160e2648ab283df)))) (q (q (q (w 0x163626685bf0cad 0x163e01480b902ed 0x134e26984d90e5d 0x146a2c9c2e71789) (w 0x11a431b45bf883a 0x121c5a646138c3a 0x1a3a326c5010a0a 0x18e232bc0ff0212)) (q (w 0x27a443fc61f055e 0x22d630d8a9e912f 0x240615d822d0605 0x42c02480471b41) (w 0x6f436c86d2921f 0xbc417386e09227 0x7960f2890a85cf 0x16d4178cb151299))) (q (q (w 0x2ace0da82749217 0x1eca58ac5e10aa5 0x3686265811312be 0x1a1a204c48d0811) (w 0x1aa40704da3822a 0x6ec3c340e18d02 0x85c10e85528d03 0x1aa620584fe843b)) (q (w 0x75a3c3c4850a0d 0xd3c2294da98366 0x18e26d6c6570d1e 0x66412f4dbb8c3e) (w 0xaac6dd4dbd8566 0x370e2de865c9b83 0x371617282ef0db9 0x80a6e3c62716f9)))))) (q (q (q (q (q (w 0x43c2294037806e 0x182c2e288688407 0x2d660878b5890d3 0xc126e4c5a90359) (w 0x7940f8415582aa 0x1e6e0f2879a83e3 0xb524cbc1e5132d 0x79456542d583ca)) (q (w 0x29c60f28a709597 0x3a168c1e505a1 0x79400a400f83ca 0x660f28018802b) (w 0x2fba3f2c1e50fc9 0x7945f64bef83ca 0x318e0f28c6297db 0x33c2053c1e5014d))) (q (q (w 0x7944384cf183ca 0x337e0f28cde90e3 0x7025ecc1e517b1 0x3c3ca41c183ca) (w 0x372e17486e083cb 0x33044f482f517d1 0xf2c6bf85ae85eb 0x643a943cb8ca2)) (q (w 0xf2e1e581709983 0x35fe20b841116f9 0x3c00c80150efd 0x373e2ba838e9b9b) (w 0x79600c801503c9 0x374600780190e71 0x95a6e9c2b70c79 0x546604dd58bca)))) (q (q (q (w 0x7d41814cc1801e 0x1b826ebc2570db6 0x20026ecc2a70566 0x375431d4ddb857a) (w 0x377e1a484529bbb 0x377a6f0c5b30cd5 0xb544ca4ddf822a 0x1b340ce4de38ce6)) (q (w 0x2bec1f884f08d9b 0x5400d4de59692 0x193a6f3c00f0032 0x4143fd4de985a2) (w 0x37b61df83929bd7 0x37be159819904ad 0x170464982e91505 0x324e00a8dd08b83))) (q (q (w 0x2d646e8c2170379 0x2fc3ca4df19906 0x37d62de86589be7 0xdda6fbc5e11299) (w 0x35442b24df98762 0x274c2b04d518ae6 0x10629380409bf7 0x2d1a6fec4cb1069)) (q (w 0x26526ffc0210056 0x19dc6b049958ce2 0x38060d18ae89ac3 0x380e20a841b0f4d) (w 0x49a4d1c9a31969 0x1ec45d4e058216 0x16a62d481f080f7 0x16c2183c22f060d))))) (q (q (q (q (w 0x38262a28e078786 0x1462705c31f0731 0xe8c1df8e0d89f2 0x383e423864b073e) (w 0x2722708c70b0f1d 0x2052709c5630b5e 0x176270ac40b0b2e 0x31b45e24e1783ea)) (q (w 0x2cc25e2c6230482 0xd343484c6d97e2 0x154a70cc4c707fe 0x36522dcc5b90372) (w 0x38441844d958b3a 0x38762658c769c37 0x1c41178ae50255 0x387e115830895cb))) (q (q (w 0x1e9a5efcbdf0255 0x5d2710c4e509d6 0x365c1384e238272 0x1d1c3a186fd0eee) (w 0xb842d98d9797f6 0x343630286c11a1a 0xdb2712c06d0251 0x389e1ca839907c6)) (q (w 0x2de2714c5b309e5 0xcdc2a44e2b868e 0x75a716c57b034e 0x35e259dc1a31676) (w 0x1bc46eb4e2f8692 0x1047164dd78e16 0x151a020c1a7066e 0x32ac59843378be2)))) (q (q (q (w 0x102c4ff891c9663 0x24742f083e093ff 0x141a1f0c9f3068e 0x1a1c6e24cab881e) (w 0x1c41178aee9c5b 0x38c636a8d8295df 0x35e26a8c6071aa1 0x321a719c34f069a)) (q (w 0xd047144e359556 0x38de11783089c53 0x96412d82b30339 0x103c4d98e369c73) (w 0x38ee116830a9367 0x372a63dc22f18f5 0x12cc6f14dcb85c6 0x38f61798c869bc7))) (q (q (w 0x1fba1f0c5b507c1 0x1abc0934e3f84fe 0x390e08281269c83 0x1412722c2d50c9d) (w 0x185a567c5d7159e 0x17a42a84e478ae2 0x199c1f88b489c93 0x353c60e46678c4a)) (q (w 0x353e2bb86169693 0x151a725c3ff1759 0x15926e4c5431b92 0x37ec2b24e4d80c6) (w 0x393e1ac84f29bf7 0x1d32728c1051069 0x394e00c800f002a 0x29fa72acad504bd)))))))))) (q (q (q (q (q (w 0x273c5754a7f865e 0x395e00481ac95d7 0x194259bcb371069 0x38a2253c627094e) (w 0x173457d4e29836a 0x192c59488468b9b 0x2c465888cac9653 0x192a2d4c6290b51)) (q (w 0x1fba72cc5a70976 0x396e2d985b5193a 0x208a72eca69190d 0x32744484e5f85d6) (w 0xefc4234e618b66 0x39960bf80b29cc7 0xb5432785a90ca5 0x173633385cc8b53))) (q (q (w 0x192a733c29505ad 0x18644f74e639cc6 0x39a61158dd893df 0x16a2735cce30d5d) (w 0x16dc6dc4e6d8966 0x106404b83cc9b73 0xf362d3832f0976 0x254225dcaeb1541)) (q (w 0x26dc12c4aeb8b86 0x2e8a4dbc23b05da 0x109c26a4ba38766 0x35661888d5889ab) (w 0x3652020c0890081 0x161447b4d958b0a 0x38ce1888e3291ef 0x37c26dcc5871b71)))) (q (q (q (w 0xbdc5e24df18006 0xed62c483b485ef 0x32922c4c1051c39 0x10546494bc58cee) (w 0x39be1ad83929c3b 0x383a738c4db1c79 0x39c2739c627093e 0x39d6176896914d2)) (q (w 0x1552048c0910771 0x13ac63443b997e2 0x12ee25d83049cef 0x42c4d185e91569) (w 0x15ac2e18c5a9347 0xa5417e4e798a52 0x2f5a73dcb8f0b9a 0x1e2437c4e7d8b7a))) (q (q (w 0x3a0658a894c9cff 0x24e4359890f0255 0x1c043828e83927a 0x2f662d78bd89d0b) (w 0x3a1e116822b0dc5 0x35c2744c3610631 0x3c18e4e8b8436 0x2dda746c0150032)) (q (w 0x255c0934e8f81f2 0xb9c73e86e092af 0x10a407f89569cfb 0xa9c1598e7c92af) (w 0x24be49781269cfb 0x36f412f819b047d 0x36f67348e7c847f 0x185a73ec2f31045))))) (q (q (q (q (w 0x189c4234e918cee 0x191c01d8c989d27 0x185c2a18dc9040a 0x324a64cc33314be) (w 0x1f626e4c4a3096a 0x39c3ae4e95992a 0x3a5e2428aa28ebb 0x1414491c923024d)) (q (w 0x3a6e26581051d33 0x270c74ec03b088d 0x201c4b54e9f867a 0x1a3c5a648078c4a) (w 0x2d0e5a187d69d43 0x39a61828e690611 0x390c4114ea385ce 0x14a42b68a5e9d4b))) (q (q (w 0x3aa608288229d4f 0x6ca755c1051041 0x128c5f14ead840a 0x1d842648a9497c7) (w 0x189c5b787a69d5f 0x10142eb4eb18bf2 0x3ace17984ba880b 0x31546d4c1df1b51)) (q (w 0x3ade11682e69d6b 0x3ae629481a71385 0x3aee15482b90dc1 0x3ade1828eb70615) (w 0x35541ce85990809 0xab415f86e0880b 0x109c609872e9aab 0xf7c75ec451115a)))) (q (q (q (w 0xcfa75fc9390992 0x9429a4ec18776 0x3adc0ec8dd88a6b 0x10a46b841d99d46) (w 0x27ac71489be9d47 0x39c3ca4e298b06 0x3b162b988349d87 0x20d4763c6071d21)) (q (w 0x3b267218ec59d8a 0x3b2e357893d16ed 0x27ac22882f91d45 0x42c002893919c6) (w 0x42c7658e049d47 0x24f43d98ec49d97 0x3b1611d8ec90d5e 0x141c1a483b306f1))) (w 0x27a436a8403037a 0xde626084c70dba 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,67),(3,1805979735667294212),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(26,66800826099900788803485832),(27,98967322140813),(30,7342691439533838475398),(32,9298190447976543060101),(37,572010483016966175),(40,1612345298024325127),(61,9150346253019401756804),(65,936859236700397701),(72,578524555094182224912445523076310490021892),(73,45199187730642313031055823870435065860),(77,4686036001307274756144),(79,47525377332660032134062992879561867270),(83,65894390187793823386845316),(96,572010484828864537),(99,4685968444013859700798),(101,900789751375331395),(102,34088887402518),(103,7748447747163028619411),(112,19948309149407446254534660),(142,14362542231),(143,120960708747417),(157,2150128559605231334346751075393563),(160,9224371956933029240979),(162,169328817643540),(167,1144037465621504206),(170,1441203012210237461),(174,102265387180181),(175,197370860421158),(177,62870636581021727692275848),(180,9335178524913900683425),(185,703178657696796512912113115156),(187,262463237744553761983627837444),(195,32040223829836485148057604),(196,1040449724912705683),(197,139103322169492),(198,139103322169365),(206,1315106069726666756),(207,1315106070263537668),(214,810742502202318980),(215,1026915284316102788),(216,1026919682362613892),(217,1026919682631049348),(222,1324114368627269638),(224,1040433780048076967),(227,95668787273862),(228,569512266319569475458969960583),(230,1121523314164293729),(236,1819630179841818677),(238,1806001728584532012),(242,981897982156111924),(245,1035941177416278159),(247,3456759802610970293228242346074146392454111236),(248,102266259734690),(251,15385147558008279416877),(252,126034501461787381667758092),(254,139103322013844),(257,1540278906820018195),(265,10551960975468025602070),(270,1612345298024652847),(272,105014636109975),(282,11879645328),(283,139653010940118),(287,6247244631740855176926266120110086),(293,102266662445202),(310,270243467983314966),(311,170431214927919),(315,138551150149788),(316,1253428),(329,1270082716897075218),(333,15790975927630359339028),(334,1387190602873348146),(336,12081062043),(337,77380661420849021262217422),(344,1711436584052023325),(355,307041168527758110209454997532),(360,1139514621721690274),(362,1139514621251829917),(364,1135011022027194523),(365,616568497283720817802066059390),(367,1400652473018236948),(371,1819524075560099884),(376,115465624213971494951764030),(378,17614218290707897049534109230584676396),(379,572017632392921147),(384,391842307860848669),(387,4612140932571448442897),(390,80273342496835),(394,218259904036963),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(403,1459208065542299652),(404,11953940561512800755716),(405,1459221259950268420),(408,1044947826981871749),(411,1112516666678870180),(415,1026932878649892996),(424,12027664488512367419398),(425,12027736546106405347334),(426,12027736550504854511622),(436,963883583378350214),(437,1035941177416278150),(438,1035945575865442438),(444,263427633051968277886807333453100234771091263915876360),(445,8560329696078257004680),(462,15053020595190753755202),(464,923326993851793540),(466,1603340847750209572),(467,932334193106534532),(469,986377388634980484),(470,119860593524899),(474,7220787912409933663549492291813412),(476,1400676115538296870),(484,633901773896644844117984641221),(485,626473226154834526316784754836),(486,9335083938325132976273),(489,25703202876),(495,1860056470931497033),(496,4685936917166730920009),(514,555404300916011506268322922775512043036738),(516,1585335794821341201),(558,122060220711062),(561,1013428127551529110),(562,1108007568553853078),(567,76170591758966837843533957),(574,77380661420850670529659086),(575,14698111124),(576,139102650998985),(586,262472305979671133941301526556),(595,1139540462795194525),(599,8228180212511533465736),(605,4685896367176086364180),(617,119688342092276803664707650),(618,1540281106178498585),(633,1071984270166769830),(635,125357748822163),(645,14021128846212858413109),(651,1914090322020401200),(659,16913375373),(661,64987400661665223802036359),(666,13134536697922050924549),(669,9187518998432538239112),(671,1049450876786745509),(684,136904231526496),(685,15033171992),(686,1265544484197122068),(689,1148557009912176828),(691,136352931848208),(705,12618144956902162350105),(708,3579082729299630088217),(710,14093884496543895789647),(711,2150098843603384418180325745795078),(712,1026941675414061256),(713,210015244632123),(722,13429788191944442740780),(724,77380587539282836839481501),(726,138554371768524),(727,130307430383788),(728,138554371571884),(732,196819494387759),(735,8302034753246343725201),(736,110628150043578852197384245),(741,139654017630382),(742,77380661434359820144066734),(743,139654017433774),(758,136904097587350),(777,1711436585126060123),(792,1144052860663316666),(801,1878069770868981820),(806,123323420671528301392281666),(811,15089828501747556081668),(816,9482775003198496850098),(819,9445881522749001294014),(821,1153061708313116862),(822,140754200363223),(832,1612476689999912967),(833,2810165),(834,1769950938648330244),(835,1787965337157812228),(836,153941761531924),(837,1751958533056086060),(838,1823994134176776196),(839,1842008532686258180),(840,3579091736498750930966),(841,180871340670984),(842,279256165802983460),(843,1711436586065633372),(844,176478864670768),(845,900767759061950487),(846,21763099804354644795244548),(848,3252489),(849,3318029),(850,3318031),(851,3481873),(852,1585320401457348681),(853,3252501),(857,3449113),(859,3514649),(860,3547417),(862,3318043),(863,3416349),(864,1148557009912316094),(865,3514653),(866,3547421),(867,3383583),(868,3514655),(869,3547423),(870,1747451633954234372),(871,3252517),(874,3252519),(876,1769972931565568044),(877,6247229765882061438279230744051718),(878,1783483730447679532),(879,14499618272979467206722),(880,1819512527466643500),(881,1842030525603495980),(882,12876304794493026664514),(884,5192928283521803745930055792517254),(885,175930249445405),(888,3547445),(889,125908846542981),(891,3449143),(894,3547447),(895,19949194611137382822494212),(901,3547457),(902,3252549),(903,3252551),(904,3318085),(907,3285319),(908,3318087),(909,3318109),(913,38387195193896963441631249),(914,3481929),(915,3514697),(917,14942340130748496445506),(918,126034501605920164077404172),(919,14610298737421724516418),(920,1878068121400131634),(921,1945622115810689074),(922,1544801748974714930),(923,80273342496875),(924,92368775725188),(925,1026900988382969956),(926,175936893616188),(928,3449175),(930,226505905651804),(934,900800198816596040),(937,1134987379439861884),(942,16979828883),(943,1143994578694602878),(945,963850593599782998),(947,3416421),(948,3449189),(949,3481957),(952,37783433363963737478234150),(954,3449191),(955,3481959),(956,9187550532977523703905),(959,1035908187637710950),(963,193528878342224),(964,3481969),(965,684627416702812184),(968,1860053722890649650),(969,1008886589873487968),(970,810728206269186100),(971,657604719426961424),(972,1585320401323089951),(973,4422080338314117699579800034803847),(974,139103322128532),(975,138548934582325),(976,1044961021591625864),(978,1144031964371361887),(979,136354073264332),(984,17046683711),(985,170430141186079),(989,139102315061401),(992,238054401359922),(995,1148554808607236246),(996,14131746243216962732054),(1005,9224493560170953719986),(1009,7379161553578062700611),(1010,1148541615004549255),(1017,1616862093603823717),(1022,15053034108739421585474),(1027,1153061709319733421),(1034,32644723813294625893433412),(1038,9187514494832574906515),(1043,80273342496798),(1049,572025879065542709),(1053,1117003218305491076),(1055,1148557008503054546),(1057,208915598884909),(1059,9445872513899271258316),(1060,77682892794679637919211686),(1062,8389361709),(1064,1108003719121903763),(1066,14942159953224739758086),(1068,140754468380829),(1071,1153060608130424980),(1072,262470492037476336092465086468),(1074,11363649242107861958661),(1076,9408979015306290380975),(1080,9187519004480523280552),(1087,1711436585125765173),(1092,92369245610118),(1099,517249969098023311461261407400700556984364),(1104,1657393389127671825),(1106,8486403092793753395252),(1107,9187514498681872695496),(1108,9445881522749001416890),(1109,125908847091913),(1110,983027757818548728225922727940),(1112,1035926878865449012),(1113,1108007568822427798),(1114,1720444885033345118),(1115,170430141210655),(1117,136349240836228),(1119,98966516506685),(1121,13422362687),(1126,1711436586065240109),(1134,2535605765745535260714062871642156),(1141,13577299093587768172613),(1147,32946955232168386186657838),(1152,175930249560109),(1157,14094924830806597222462),(1159,12618969110132251762695),(1161,32040297616812779986280454),(1165,21475328031),(1166,12618036868861838114889),(1167,12618036870511105556559),(1168,9335178537559155777589),(1169,194065480204308),(1170,1720444885033271358),(1171,1720444885033271327),(1172,1720444882952806462),(1173,32988905914399),(1174,4058770140507771895876),(1175,3468379737509561810964),(1176,3468379737509561810952),(1177,3579060201952221798408),(1178,12618009843414641926169),(1179,1148536116574019782),(1180,3383639),(1181,70126147096801536703266948),(1182,3383607),(1183,2547993),(1184,279252315633008660),(1185,1148557008301424797),(1186,3416445),(1187,3121505),(1188,37783433354953239219109968),(1189,4612235516962065334364),(1190,1720444884832018494),(1191,77380587633867778487451858),(1192,1153061708313116883),(1193,14094540948),(1194,3210102802479491235860),(1195,423386195406520339),(1196,170432557203478),(1197,227057674731542),(1198,1544804497485185046),(1199,1540282755446104086),(1200,175933940531252),(1201,1153060606586691772),(1202,1153060608667254932),(1203,170428463489046),(1204,1396163717401845791),(1205,1153061709319864540),(1206,1148539965200285846),(1207,14020097521897922011165),(1208,3383679),(1209,3137917),(1210,6936791021115222950025),(1211,9298167939327006572692),(1212,4685896380921458180118),(1213,115462211010693),(1214,115462211281029),(1215,3121521),(1216,4612235518062315143248),(1217,11363464594523139842073),(1218,1387154318519672857),(1219,1148557009912430812),(1220,1153060609405583580),(1221,1612349146651205702),(1222,2892061),(1223,120960373399705),(1224,3121473),(1225,12950091770787864870978),(1226,1148557009912299708),(1227,9298203974172413624453),(1228,4686036005155297280092),(1229,4686022490508124471376),(1230,12148080793),(1231,140204713124072),(1232,3121461),(1233,3800421137436423536665),(1234,34088081997846),(1235,125907571515539),(1236,8707894651363880632489),(1237,1589822351347433494),(1238,3579091739247999860806),(1239,3514721),(1240,2892097),(1241,53332622688273),(1242,2629941),(1243,571990141582049300),(1244,1932097572764876880),(1245,1724931989905834064),(1246,1040449725517078678),(1247,115465033918161135642271766),(1248,7933005284632488460420),(1249,1044961022799282309),(1250,123709152665801),(1251,12080848948),(1252,1148557009912430780),(1253,210015244730462),(1254,1153060607929073872),(1255,3137857),(1256,1148557008301686972),(1257,139654017376430),(1258,2629943),(1259,10470236188),(1260,120960038019220),(1261,136905774579798),(1262,92369245610036),(1263,210563859578960),(1264,3023207),(1265,20871364656),(1266,196270073970736),(1267,226505905651792),(1268,262470492037476332793191841836),(1269,1860038328989302806),(1270,896315842521899142),(1271,1153060607592718397),(1272,14765711508),(1273,4686022490507923087433),(1274,12618036865012607426579),(1275,139102315061396),(1276,1044961022799618212),(1277,1044947826982305928),(1278,3416373),(1279,31133418946815949248544841),(1280,120959433678995),(1281,112713432014995),(1282,572025877991653407),(1283,9076843046387410083975),(1284,3383655),(1285,139654688088190),(1286,1720444883154198590),(1287,140204712927420),(1288,15033639008),(1289,4685968442363652587568),(1290,1612349146651058246),(1291,9445872513899069612189),(1292,1540278906014556182),(1293,572025879065509936),(1294,115465033918152339079282710),(1295,85838345315539249942134796),(1296,139654687866904),(1297,1715904446934171668),(1298,391847256468660249),(1299,227052506890262),(1300,37783433305389451108917273),(1301,139654688317566),(1302,3121509),(1303,1391681012522254396),(1304,9076816019291618558130),(1305,175930383663135),(1306,15237506057473788264470),(1307,112713432014996),(1308,684600476050317336),(1309,14764515349),(1310,1144038015242321948),(1311,135254830145686),(1312,3121463),(1313,4686035995257209241638),(1314,139654687866932),(1315,170432825540646),(1316,27649359932),(1317,270242367599198228),(1318,69823015305254),(1319,1477288985042165830),(1320,175932061483032),(1321,3449161),(1322,572025878327312444),(1323,14430011540),(1324,1715904446934171684),(1325,170429872652310),(1326,140754468610253),(1327,1044961022799585444),(1328,1400688211777126460),(1329,1445724208050700348),(1330,1589814653826416708),(1331,9445881522749001547998),(1332,3137847),(1333,4686022485557972975654),(1334,83568722378775),(1335,1603389776487817314),(1336,9298203974172413624516),(1337,1878069772278267964),(1338,4612235510914550038588),(1339,4612235510914415722556),(1340,169328817643556),(1341,114861087508179586625536036),(1342,12618144956902162448454),(1343,9335097462319832735945),(1344,21475876912),(1345,170428463489062),(1346,4686022487209388245054),(1347,3121495),(1348,3514711),(1349,2810167),(1350,170432825565222),(1351,9335160511064878760114),(1352,1711437685778513980),(1353,1477220814649761809),(1354,193520556818505),(1355,4612172460519632535612),(1356,23689936956),(1357,436900847075967036),(1358,563017030140674077),(1359,1720444884832018526),(1360,279256165802983444),(1361,193520556802121),(1362,188572754493532),(1363,1400671166997774358),(1364,140754200363239),(1365,3137895),(1366,1445724208050831420),(1367,563017030878797872),(1368,15385147558008749203476),(1369,170435509993494),(1370,3210102802481169088534),(1371,1121523316177813670),(1372,13023964316573926596628),(1373,138554371571901),(1374,69827377520693),(1375,270242367599198216),(1376,193520556818449),(1377,1477234008990990404),(1378,13209264933140576059430),(1379,1711436585126035539),(1380,114861087508179586625601596),(1381,851279847053607069),(1382,563009333223620637),(1383,495455339148984400),(1384,486442092244631600),(1385,9482747975546707083364),(1386,2531609),(1387,10367565622014466637846),(1388,69822344200230),(1389,631419243840446821342454792354),(1390,170430141087775),(1391,180871340654600),(1392,227057674731558),(1393,9076811512392852299974),(1394,328796859336409105),(1395,756683907134595081),(1396,9335097462319832473764),(1397,9445881510652762808527),(1398,1040455223679312073),(1399,328795759824764945),(1400,30528992813381748808515604),(1401,279249566853939220),(1402,153941762547737),(1403,170426852696089),(1404,139102650998932),(1405,9445881522749001547966),(1406,1261048029516038149),(1407,1261048031395127301),(1408,153940822007830),(1409,69827377725500),(1410,135254360244374),(1411,436900845800964164),(1412,1261037034399662085),(1413,1585328098240086065),(1414,15237474527328594370598),(1415,1720444885033213983),(1416,4058770141607484588068),(1417,139103322128580),(1418,1612356293946564646),(1419,9445872500153832251552),(1420,76775608134141813517041800),(1421,1711436586065633340),(1422,170432825540630),(1423,107598382897330015296585737),(1424,1153060608667295932),(1425,1715924790651093072),(1426,115461875736729),(1427,4612235516961729675312),(1428,77380587633862830483800224),(1429,1013430327111630998),(1430,75264192600716641195188359),(1431,1445725306757038142),(1432,38387896273771052065603622),(1433,8560329696077853819015),(1434,1148541614467727510),(1435,1116940540370657300),(1436,13208364209366475923529),(1437,70126147164342885991891080),(1438,1148557009039925468),(1439,175925417467933),(1440,16643203095),(1441,77380587633840835350724632),(1442,1108003719926571031),(1443,1477234008990973960),(1444,4990064567963310287404148496597126),(1445,1787965337627713540),(1446,15053020599039849799746),(1447,1657385142790520909),(1448,1130538760830238870),(1449,1585320401323122719),(1450,9445881521099733065823),(1451,14094708658023879139353),(1452,170430141284371),(1453,170428463259667),(1454,9408956492909435797708),(1455,170429872848918),(1456,120960708944029),(1457,1720444884026662943),(1458,1144037465621381325),(1459,7674777890300112208007),(1460,16644038719),(1461,13208364209366677250121),(1462,1148536116574019785),(1463,139102315454665),(1464,9408979024651467956405),(1465,120960373399685),(1466,12617996332616565071891),(1467,170432825565206),(1468,1612358492500041798),(1469,1720545490481061935),(1470,1144034165945630846),(1471,202326045212752),(1472,1153045214430617760),(1473,7932996253789706584092),(1474,1396149972701011993),(1475,136347965464671),(1476,15975303740284385574934),(1477,1589840493758890006),(1478,1603350193733673028),(1479,103915929854108),(1480,208924121587772),(1481,1711437685778587708),(1482,14765670421),(1483,564567156582745544208336289949),(1484,1044949476249239685),(1485,14093426709),(1486,127008694264015),(1487,1720444884831576111),(1488,127008492937417),(1489,3431418694817707868166),(1490,138546786803735),(1491,170427591024662),(1492,15385147566807594008644),(1493,1603340847884836932),(1494,168797668150216573936684183442075429158916),(1495,77380587498732848476881044),(1496,210015244607582),(1497,210015244501051),(1498,8781695141208057897161),(1499,120960709066900),(1500,175930384293947),(1501,210015244755038),(1502,175930249535519),(1503,127008023060630),(1504,990910128676315293),(1505,118207567093831),(1506,1139547610426384585),(1507,9371914347487110922366),(1508,175930249560117),(1509,12064648055249806393410),(1510,981902380337037398),(1511,572024229194088508),(1512,194066352693273),(1513,29058646076),(1514,279256163923705876),(1515,572017632124321840),(1516,626466576767606675387157069981),(1517,238045945315336),(1518,235851754471504),(1519,2951807851951399550984),(1520,16846127300),(1521,139104865722574),(1522,4612140935871996657717),(1523,1026936177184374916),(1524,2555846082366163931527589801771038),(1525,9076798001593969737874),(1526,8412697195593711812805),(1527,8412697197792869286036),(1528,2941239),(1529,563017030878871612),(1530,122408425186410819356295234),(1531,119688342092277903713206338),(1532,1148557009912447198),(1533,12618036865013211799574),(1534,1400633229484130312),(1535,1657393389127729200),(1536,1008921229187940551),(1537,1585335794821480477),(1538,3579091732646768836616),(1539,99515802632220),(1540,1878060425020194884),(1541,69827377766429),(1542,279256165601640470),(1543,67624126349334),(1544,563003281815871513),(1545,1603336998251765833),(1546,118210990350469),(1547,1711436585126035547),(1548,8117513257767505510534),(1549,8560226109437932347527),(1550,74357498236005667501834374),(1551,609131486839735675078239191102),(1552,70125962606845551457730696),(1553,15436906723),(1554,572008833883701270),(1555,139103322169540),(1556,115461875736723),(1557,74357535088955371162083490),(1558,139102650605721),(1559,1144052860663341242),(1560,8523395679379461947524),(1561,1720444885033402462),(1562,66498484090639526938181777),(1563,572017632325533727),(1564,117653515739159),(1565,139654017458350),(1566,1261048029516054535),(1567,2031679),(1568,13134644785966536564809),(1569,175930249445421),(1570,1396185709312122905),(1571,170427658002457),(1572,1067478469435760772),(1573,6653437517734143567478510691319833),(1574,12027664488512367419431),(1575,1288081172555046926),(1576,1396172512689307655),(1577,421967749342159459622477478531062644752388),(1578,139654017433777),(1579,1585320400517718047),(1580,140202431144134),(1581,9408961004756541432034),(1582,1711436586065690677),(1583,1076486768202145926),(1584,1076488417469587590),(1585,68009825913684786888851607),(1586,92365487071319),(1587,905331838540906661),(1588,9445746397715132653728),(1589,4686036004056188289104),(1590,1400679964164792358),(1591,8597029514596345782420),(1592,1878069772278341692),(1593,1724947384947744828),(1594,1134999471584419869),(1595,3579091739247999860758),(1596,1724948484660625468),(1597,202317388062737),(1598,63778253305456582278062212),(1599,59380138213393),(1600,74357424376962982666748038),(1601,170430141087763),(1602,1612345298024783945),(1603,1720444883556876350),(1604,495449291499372592),(1605,1049447026616762533),(1606,37782510954696409709248534),(1607,9408911461862038323398),(1608,9335178527112722612397),(1609,119860593524904),(1610,1585320400987488287),(1611,1121526065091354820),(1612,5132066198220934963634022787743912),(1613,99517077823622),(1614,1121527164602982497),(1615,8560329699926614810820),(1616,14765670469),(1617,14765711556),(1618,140754200355017),(1619,125908847050953),(1620,708130115659372115451963482134),(1621,193520556802065),(1622,1603340847884836900),(1623,3579091739248268337174),(1624,563003285842878486),(1625,563003284903239740),(1626,1540278906820018201),(1627,9224480049372071608498),(1628,139652338819167),(1629,14765670533),(1630,9187528000683587739782),(1631,1261037034668236822),(1632,1135026966690889852),(1633,71335183677961894102401192),(1634,135254830145734),(1635,981897982155882520),(1636,1544804497686716438),(1637,99516138307731),(1638,1153045214430625887),(1639,120959769223301),(1640,1108007568822427783),(1641,9408884439714182586569),(1642,8560329692229227577479),(1643,633901773859715322775500120212),(1644,238047623110681),(1645,8302025743298712903840),(1646,9445881514501254799550),(1647,1013429776953188487),(1648,1040449725517054102),(1649,1860038328989499417),(1650,125908175888532),(1651,71637304344289428509073540),(1652,8560329699926145007752),(1653,1139548160517439645),(1654,1108007568553951367),(1655,1914069978505052168),(1656,77380587633858430155210914),(1657,1950091627557437460),(1658,9445746397715132317841),(1659,1116978477884252253),(1660,1108003719927685270),(1661,14094852773211485233174),(1662,1396149972902338585),(1663,139102650605716),(1664,124809670926537),(1665,1720563082667417631),(1666,4612140935322240884796),(1667,4612140935322240884789),(1668,17614238560735380151456110419145769004),(1669,1148544913002610895),(1670,5172640921854877449823637079662614),(1671,12027736547755672788998),(1672,1261048029516054545),(1673,140754200355045),(1674,138003609215111),(1675,130307430326444),(1676,14094852773212156780566),(1677,1396185707030241305),(1678,202315508604967),(1679,123708817047700),(1680,140204444549345),(1681,21475229727),(1682,1657385142522028080),(1683,12986998773583530655793),(1684,563017030140936221),(1685,136904097587335),(1686,2547999),(1687,423365854844108825),(1688,3468267136524163956758),(1689,571990141582049302),(1690,628947897455209185317934907527),(1691,9335097462319832539309),(1692,1108003719927357575),(1693,47832782749727),(1694,175930249560093),(1695,125908511432852),(1696,125908846977172),(1697,14765162643),(1698,122060220457095),(1699,125907571474579),(1700,1044961021792952484),(1701,1153061706366836926),(1702,170982581944430),(1703,1153058410315161801),(1704,616563963369094323334083297414),(1705,122060220211335),(1706,14905446626656480772125),(1707,1031445275041407124),(1708,30830486416546749686530052),(1709,8744801638765309755528),(1710,8560320698774741164228),(1711,15906668685),(1712,9335178538108174434461),(1713,124809335308436),(1714,1261055726500126728),(1715,193520556818509),(1716,175930383761439),(1717,756691059061342340),(1718,1044945627757215877),(1719,14093884489946423287870),(1720,30830043577577798159613956),(1721,2515281262251981717995589676318748),(1722,136905774579814),(1723,1008926177124515936),(1724,262470492037476332790507159556),(1725,8154384229017440518280),(1726,945868635180155013),(1727,9371959419221405409406),(1728,8560329705974398263431),(1729,119687567288493311217205314),(1730,20871348255),(1731,32988704530454),(1732,120959769190533),(1733,990907379897245829),(1734,1396163717401845785),(1735,9076870068535266394247),(1736,1720444885033345086),(1737,9187541524128665772196),(1738,37782953658532082238308398),(1739,33249260460539738929479702),(1740,572025878461734937),(1741,572017632325853209),(1742,12101528030949210136644),(1743,1062977070778040357),(1744,1540401503373287455),(1745,14647106643978392584196),(1746,1540282755446358035),(1747,139103322169477),(1748,4706083583113257596556229586518148),(1749,262470492037476332793527484460),(1750,8296352310013454361379438493581316),(1751,1148554810687815905),(1752,1842030525804879918),(1753,2535563670948496279326199804018734),(1754,572013784035155993),(1755,120959433875613),(1756,33551491928950896100589612),(1757,1711436585125773371),(1758,14905541226990418763829),(1759,15237474523479968129046),(1760,208915598770235),(1761,1720444882952634415),(1762,1783483730783207455),(1763,9372085538152712339582),(1764,139103053660328),(1765,222108462866476),(1766,1035947774888738918),(1767,8523332621290513662121),(1768,1324114369768120326),(1769,1711436585126035509),(1770,1387176309222187044),(1771,8782530966338594059775779054698502),(1772,1819512527668027438),(1773,92369446740029),(1774,114859316620739711664037924),(1775,1540278906820042759),(1776,1153061707239112815),(1777,9408979012004332454045),(1778,633902378470275643323539177662),(1779,981897982155915292),(1780,77380587633858429484122274),(1781,702609372504858647),(1782,71637415024765417651994760),(1783,1387164214124494893),(1784,1396277519539953683),(1785,6641507992001781465140),(1786,1720444884831682607),(1787,1720444883556917310),(1788,12101482989454908506180),(1789,76775866388575340004229286),(1790,136345952182359),(1791,1477234008990588933),(1792,9335097462319832473769),(1793,1117016417277452433),(1794,153937466564628),(1795,138554371514540),(1796,76170886956420411942076580),(1797,1044949476249239621),(1798,633902075205685974649395609806),(1799,633902076238838756264248049878),(1800,3023169),(1801,9408979025202096079020),(1802,37782658546666145734770756),(1803,1657385143259996197),(1804,463924093772226582),(1805,24763678768),(1806,8302016732800721682577),(1807,21475344431),(1808,1148554259522642124),(1809,10552235719785313460246),(1810,10330505457795518857223),(1811,70126184003803232857030790),(1812,562209947727347629821677702342326410747926),(1813,13208440770560342548553),(1814,262463237929012188374643032068),(1815,17614096576439607659686152916426702852),(1816,89162190343223924555874370),(1817,262474421489161483201370275844),(1818,1616862092127354942),(1819,21475344401),(1820,93098061459254595981312004),(1821,21475328045),(1822,1720444883556876319),(1823,1121522762394681368),(1824,226501073223700),(1825,1261055726500126740),(1826,77380587633858429014261917),(1827,1153058410315178185),(1828,1612349146650951731),(1829,1382790498151249048522658191463833430554361860),(1830,74357498236005667501695111),(1831,8781695141206782714022),(1832,136345280520215),(1833,981897982156275784),(1834,1265544484197007380),(1835,810742502202318983),(1836,9445872513899338244253),(1837,75264081564413394898657304),(1838,1400689310013571134),(1839,12080111668),(1840,75264155477481682472017972),(1841,9445872513899271258321),(1842,68009751991577410062631048),(1843,860291444757594268),(1844,1819630178432172085),(1845,1265563178176593945),(1846,77380587539285585618550941),(1847,70125372315538792245166215),(1848,1720444883556818975),(1849,77380624540861776785006806),(1850,572013783363788831),(1851,9445881507353221210272),(1852,1148554809681158351),(1853,633902378470275646620127625372),(1854,98964569841716),(1855,3023159),(1856,115465624213971494951698470),(1857,15534018544539980185607),(1858,1445703310819639303),(1859,224857241894961),(1860,8523301094991194112132),(1861,33551454927356013437829124),(1862,124809201172684),(1863,170434436784181),(1864,1139547611433074913),(1865,9445872501804106473676),(1866,12987192428367037726744),(1867,193528878342217),(1868,3579091732646768853012),(1869,3579060207449779937300),(1870,120959433744517),(1871,1044961022799741061),(1872,262472608100405034158728986628),(1873,1022576859608056048775128465412),(1874,10330987377042521268244),(1875,127008962584740),(1876,810695765172363287),(1877,92364815409175),(1878,1067478468093321348),(1879,1945624864522690633),(1880,1139548711078707401),(1881,4685896366076104794132),(1882,345766600184131144211914600390511276654724),(1883,1819630179841818684),(1884,1044962122512277637),(1885,1819512527667970077),(1886,484618917142421687413391636222121783508996),(1887,562205623375331263878885720824033587675140),(1888,1026935627428962436),(1889,6641535013599545688116),(1890,626467483646281153272432762900),(1891,1139547610493542625),(1893,572004984988835860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2711031,get4 s2711031 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2711031 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xacc12f81f50615 0x243c1bc88ac9d93 0x1b7436a81bd0002 0x2a521bcc10b000a) (w 0xde448886c1097e 0x42c139854b1d92 0xba417182e10476 0x8ec3d9882d1b1a)) (q (w 0x1c943848761050a 0x1ae44fe893d1272 0x1ac435786b50d6e 0xde67658ec51c0a) (w 0x3b2e11d87b31069 0x3b3670286af127a 0x170417f88f70bb5 0x131c12c8e39169a))) (q (q (w 0x14c65a8455084e 0x1b3c36a81bd0002 0x244437186dd0f02 0x2ddc11d8273000a) (w 0x363417482e30216 0x343c38b874a8b83 0x109c4c280530932 0x11542808d670a0a)) (q (w 0x170436084bf08a2 0x3b14766882d1d92 0x363413987b305c2 0x24e43c487090ec2) (w 0x1adc35c89fd127a 0x381435886af0d6a 0x8ec085854b0c66 0x25c4714437986f2)))) (q (q (q (w 0x1706264810b1272 0x196e37e87bd0cb5 0x289238bcd031069 0x267c44e474b85d6) (w 0x223c09386af0b82 0x226430385731d22 0x20b21bcc10b06f2 0x8ec357893d0f66)) (q (w 0xde61bc82808f03 0x343e3038e4710e5 0x1bf4714c7b30fb1 0xacc11689b69c73) (w 0x3b161bc87f49c8f 0x3a44766c5730501 0x1a0c53e4ecf8c0e 0x13cc6b8834110ca))) (q (q (w 0x2d6408a81b50436 0x142a58b77151a 0x1a0e2d982ed0476 0x29f615282b51685) (w 0x346408a810f0d19 0x1bec4fe8a8910ca 0x1b843f686830dea 0x188c2de8e5b1c8e)) (q (w 0x144e589290cba 0xbb4264823b0fe2 0x38e43de45bd8ae6 0x1f7c3f5823b0b7a) (w 0xde47628ecf0fc2 0x188e25c8e448b7b 0x964373893d1c51 0x18943f0823b14fa))))) (q (q (q (q (w 0x3b142de87f90ce2 0x36c40b437986f2 0x5400c83168b7b 0x1a0e19e8339075a) (w 0xe041bf83211c5d 0xc44189844e9253 0x1b41a489308623 0x2d0e0248d588627)) (q (w 0x20d2189c1090625 0x1ef437d8a8919f6 0x33ee0858b770dfa 0x226268cc10b1a31) (w 0x14c2c14cfb99f6 0x42c49c89eb1d46 0x13243a245838992 0x19dc689885e8e8b))) (q (q (w 0x10b41d683189ab3 0xd8419a832d085e 0xe5c1cc844106b2 0x64418d4e298ae2) (w 0x17f42178565140e 0x11042238033070e 0x38a630385711c52 0x2a243de8d031059)) (q (w 0x42c5bb86fb0dfa 0xde40688cfb1ab2 0x366c58580c09a07 0x29a450e40c18992) (w 0xbb45bb8cc91617 0x42c6818cc98992 0x10a46ff86fe9a07 0x221c34884510692)))) (q (q (q (w 0x1d6452987551272 0x366e264840b0a0a 0xcb43bc83e703c9 0x15c471485fd085a) (w 0x223c44589f7088e 0x26fa6ffc4b91ab2 0x221c44a8ebf1cc2 0x38be4b889390992)) (q (w 0x223c4018d9b1bfd 0x366e08580d11ab2 0x1d5c3aa87671c5d 0x37fe264840b0a0a) (w 0x15c42e087550181 0x366c06c8dff1116 0x3446ac888f0216 0x306681837919f6))) (q (q (w 0x2bec40f85c51bc5 0xa9451282e105d6 0x245c30589430ce6 0x36c060881711da) (w 0x350442f494386f2 0x20b267dc6730956 0x340e37e823b188e 0x32526cdc23b188d)) (q (w 0x20d408284cb1356 0x3444fb84250816 0x16f61bc89430b7a 0x114422984c71685) (w 0x1a7402489349357 0x1bec3578a890256 0xbac62389b319c6 0x42c11d88350996)))))) (q (q (q (q (q (w 0x35406e85bd1172 0x392a2dec94306f2 0x4ac2828d670092 0x250e49a84d50f32) (w 0x250a5a1c1050996 0x230465c8839020a 0x2a244d784491222 0x1bec3d949438d6e)) (q (w 0x23c411d88391286 0x356406e80c10c66 0x250e1bc80d10b7a 0x102c2828cd90ec1) (w 0x8ec3fd84cb1012 0x1d2c4164cd9901a 0xe7c1d184f09bc7 0x7040098d509bff))) (q (q (w 0x32742e282810c46 0xb344038ca50a52 0x189433884b90c9e 0x378c6ff88470383) (w 0x193c15282cd1152 0x19c46528cd90972 0x11246ac89430c4a 0x181c1bc80db01a2)) (q (w 0x12d40f242cd8b7a 0x250e16688988b7b 0x16f266cc5b3159d 0xa9448d45bd8946) (w 0x1c2c33886250c9e 0xdcc2cc872c9c5f 0x53409e89290e5e 0x39e434381751122)))) (q (q (q (w 0x79406980d905c2 0x128c25a88031bca 0x294c71784850972 0x1d843ab87590d96) (w 0x1a4428283490686 0x221c44a84490816 0x19c4652888b0c16 0x208c2658105113a)) (q (w 0x250c6ac888f0182 0x306166837901a2 0x3820a6c42708a1 0x10a46d240e1800a) (w 0x1cb606087f486e7 0x1fac3f08a6d1991 0xde4068872d1ab2 0x27a24a1c0c10ff2))) (q (q (w 0x37fc4544a6d891e 0x7040f488471b4b 0x182c31284b90c46 0x45445641c18ce2) (w 0xba411686dd0d0e 0x24e4182830b05c6 0x14143b087550e16 0x7043eb80df01ae)) (q (w 0x1f74002844914fa 0x1f8451c86250fe2 0x3446ac87eb0816 0x19c465287e706f2) (w 0x306060872d1286 0x33ca0e0c22f0f85 0x1ef438b43798476 0x275c15a83790e8e))))) (q (q (q (q (w 0x30406880eb122e 0x275c117830086f3 0x6040be87d1106a 0x4dc042807a8e2f) (w 0xde43ce842f0e2e 0x1ee44c80c10506 0x20d411d82b51b0d 0x21607c80eb102e)) (q (w 0x4de1dd83e70029 0x1bec26d8a8908a1 0x109448b8ecb106a 0x3e406080850f3a) (w 0x1ee476889900f6 0xc14380893d12d1 0xcfc5894085856a 0x383c52e85f90507))) (q (q (w 0x3b409a856b0a42 0x3a442558677178a 0x21da1bcc6071ab2 0x112403d837904fe) (w 0x10b421f407b8182 0x672396c4a30e2f 0x2b540a2419d804e 0x3440a248ad824e)) (q (w 0x15740934943854a 0x42c51cc0db12d3 0x257c12c4a7d8476 0x1ac435789fd1272) (w 0x33ce06d895f824e 0x8ec0898aa70f65 0x24f449c8da0954f 0x37fe21686029b43)))) (q (q (q (w 0x34be12180bb1a5d 0x38be0ef81e305f9 0x257a71cce671c25 0x30c1254e45856a) (w 0x10fa222c603088a 0x392e3258cbb1892 0x390272ace550259 0x17cc72549eb93d6)) (q (w 0x1a4c1bf4e418bde 0x8ec15a8a388d27 0x9cc2f383b89473 0x9e43ef43b9956a) (w 0x268c2f583b89cb7 0x211c1e184468773 0x22b24b5c62512d6 0x32ec14148ad8216))) (q (q (w 0x9040bb42838956 0xee608583b89347 0x398625580ef12d5 0x211a751c317087d) (w 0xd942b44dc79b8e 0x35e275fc5c7038a 0x2fec4fa8c85084e 0x28d41708de09d8b)) (q (w 0x3b2e20885189bc3 0x1462767c0bf01ed 0xb7c6c64ed1882e 0x36c3c0812685bf) (w 0x38bc71c47818216 0x1814333827d1da7 0x1e0413d888e9dab 0x1e0625c880d10ee))))))) (q (q (q (q (q (q (w 0xde409a86251651 0xa0a1bcc85f0956 0x17e45894b298bf2 0x2c843278c491daf) (w 0x3b6e13280f51db3 0x3b6a76ec1210501 0x29745944edf8956 0x3a42770c4ab1cc6)) (q (w 0x335c3ce4ee38bde 0x14f476b4cd78956 0x3b5e2558b210c9e 0x3b8a772c3ad0635) (w 0x3b5e255864f1dae 0x39ae1758e6b1c85 0x1732771cb6f108d 0x201c0b28e67171e))) (q (q (w 0x141a4e8c4ab13a2 0x136c4164ee7891e 0x25743e48a1c9dd3 0x1e623e4c2fb0226) (w 0x3bae6d08a1d8eaa 0x382776cda10ea9 0x178c1f04eef86e6 0x2f8432743e193e6)) (q (w 0x2f861ad839493e7 0x20823e4c4db0f91 0x8b46e54ef185d6 0x2082779c30b060a) (w 0x101c7734ef59b42 0x1b9637284989dcf 0x262a1e5c4b90795 0x244277bc5b7069a)))) (q (q (q (w 0x15b41cc4bb19762 0x3bee07584469df3 0x2d3277ec4cb1051 0x3bfe28285010912) (w 0x3bcc75d82e91c3d 0xd0c75e4f018e56 0x2342bd83989d7b 0x43c6d14f038666)) (q (w 0x368e0238686821f 0x3c162c285870bad 0xcaa783cebb1de5 0xcae1bf8377004a) (w 0x1a7c34284290405 0xddc1bf802500e6 0x1ce00283470d02 0x29fa101c41306f5))) (q (q (w 0x3764779437b8bfa 0x3b9c780469f8e56 0x3c260858cbe9e03 0x3c2e06e80d50d1d) (w 0x188e42086231005 0xe4a786c7190dad 0x15421c9c57b0666 0x14d2225c5e70896)) (q (w 0x297a29acb090336 0xb42984f0f8af6 0x8c01285389e23 0x3c4e06087ee8a73) (w 0x269c1998e890729 0x3a9c0c78eb9011a 0x541bd8b6e9d13 0x1cb41ca83e306da))))) (q (q (q (q (w 0xdee199808d1e06 0x208278ac00f0635 0x2cfe4368801167e 0xf8278bc68d1d75) (w 0x12fc1f04ee99dd2 0x3c6e076893a9e33 0x148275dc8551d75 0x398473185f313a2)) (q (w 0x1894339883f12d6 0x16c1c749d18956 0x2d7c5fd4e618732 0x398e15a830496bf) (w 0x1b74346810f18a1 0x255a087c2e31b96 0xd3c22a4f1d81aa 0x10a45ba4f1f8212))) (q (q (w 0x49c42a8f0696eb 0x28ee51d8baa9e43 0x2ce22dfc17f0b7d 0x16d450489711bee) (w 0x329c2fe8f0e9673 0xc8c037837c9bef 0x13845f487510d0a 0xbac213858707ba)) (q (w 0x32d40028a3508aa 0x2824085868116be 0xdf649c89f5068e 0x1a32340cebd08a9) (w 0x194257ec85515fa 0x18946e34b5f8786 0x2c5e58b8b81108e 0x2a6a6e3c54104d1)))) (q (q (q (w 0x221440082ed056a 0x1a5254dc8770f4a 0x112454d4ebd856a 0x39043dd848510da) (w 0x22044cf86170be6 0x1e941f088849e47 0x3c96224887710f6 0x3c8c440867110e6)) (q (w 0xad402588349e47 0x121425c8a9a9e4f 0x16047914a9b8892 0x3ca626483e09e47) (w 0x13e2791cf230501 0x14642fc8283073e 0x12ac7708e731c1e 0x383e33b88808507))) (q (q (w 0xa0e22489d10506 0x1fd433b8e410c2d 0x3c8c25585810506 0x160474842839dba) (w 0x1f7a4e8c6771c82 0xa0c739c88104fa 0x112c5f882709e47 0x16cc170844b8bd6)) (q (w 0x12fc5fc86c11a1a 0x3c94205810b0d22 0x2204791834710ee 0x1abc7904bf190f6) (w 0x2fc44394d0d8e02 0x3c8e76f885e97e3 0x2fc47078bf10506 0xc144f789ca8507)))))) (q (q (q (q (q (w 0x1d843aa870b12e2 0x1ae475749ef85da 0x27bc2824bf18256 0x383e7768c9493df) (w 0x23b4757c40b106a 0x3bd43aa4eed919e 0x369277ac4851546 0x3696423864f0596)) (q (w 0x112444286251dea 0x369277ac0c10c0e 0x3bd44394da58c4a 0x369277ac2831dda) (w 0x3bd43f588f10f02 0x3bb430384490182 0x38e46f247818506 0x211c4b583a301d6))) (q (q (w 0x181c13e8449100e 0x211e31282831dda 0x211c25c8ed51b91 0x1e063c088851dda) (w 0x21b42058a9b13dd 0xa0c77686551a1e 0x3462423c7810992 0x14143aa893912e2)) (q (w 0x13246878e730816 0x27be0858bf092d7 0x3bb43c0896b108d 0x22123c0c8770506) (w 0x27bc442484785da 0x1e942c189e692d7 0x25ac037840b110a 0x152c43984490fbe)))) (q (q (q (w 0x20822c1c6710506 0x221415a896b8096 0x1f0c17989b293cf 0x5ee400817b1042) (w 0x5ec1e582a512d5 0x200407587bb0bf2 0x21b444287a513ce 0x160c13e86710892)) (q (w 0x5ee776878110ee 0xf2e2d982ed17ad 0x356476f83790181 0x5ec14184490cee) (w 0xa0e4b185ae82f7 0xde641a87c9122d 0x95a0bdc17b1101 0x1b4c0cd86d9054e))) (q (q (w 0x160e6f781bd1ae2 0x15923c0c4851155 0x28fa4b5c35d0aea 0x102c78249e789d2) (w 0x2a6e15b8bf293df 0x2a6a5f8cc5d1129 0x102c4cd4d1985e6 0x35662b8855e9337)) (q (w 0x369624882c314e9 0x379613e827f10d9 0x1a1c397848b01c1 0x174462e4e39800a) (w 0x1bc44b887af0cb2 0x8ec12c89b70dce 0x14a46cf4e738c36 0x2c6c2ca88790d2a))))) (q (q (q (q (w 0x35c26cfc61b18ba 0x2ddc5468df5009e 0x1ebc3d186fd12e2 0x39cc06b80df1b3e) (w 0x221430d883310f6 0x220c40088770cea 0x1e7c30a827f000a 0x20b26cfcde50476)) (q (w 0x18546cf82eb1a42 0x111c78d843e9dab 0xbac76a88389dbf 0x21d26cfcd9f05da) (w 0xea445388210f66 0xccc220897708e2 0x15142a485fd0a52 0x18f40cb80d10b2a))) (q (q (w 0x27f44a2825704b2 0xc2c3808703127a 0x9fc11d84fb0f3e 0x27c43d9880a9dab) (w 0x2a8438080d1127a 0x12443fd82eb1236 0x61a3d9c23b090a 0x3af4550861f0052)) (q (w 0x200441082eb153a 0x3b54116822b10fa 0x8ec3cf827f0f66 0x18546f288830a5a) (w 0x1c0a76acd9f04fe 0x2cfc321c8790c86 0x9f476a88830f66 0x367c6f2827f0f3e)))) (q (q (q (w 0x2cfe2488d048f67 0x32b45b581991b71 0x1cfc3a187670eee 0x36ec2f1861d08a6) (w 0x31041a385970c72 0x29623a1c7a30eca 0x296616088cd0332 0xbe617c81b91661)) (q (w 0x15842af8067038d 0x2dae2f88a709663 0x50a2edce110bb5 0xa640ae4d0583da) (w 0x189c216879d0906 0x1474313864f093e 0x654301415d893e 0x246c41c449f8326))) (q (q (w 0x341600b8d049dab 0x116a776c4e302b9 0x31a277ac4e706ae 0x17f42b44c6989ce) (w 0xdaa782c60f08b6 0x33d278dc3e3002a 0x17bc5a84cf589ce 0x3c96004811a96a3)) (q (w 0x3cae26685bb0cb9 0x323a796c2c314f9 0x1b6a647c5c306c6 0x49a797c59f0b2e) (w 0xee2798c12b0042 0x1a3a799c1bb069e 0x24f43598b5b1e62 0x2b7279ac7010e0a)))))))) (q (q (q (q (q (q (q (w 0x1140238c4f1a5a 0x3cc409586ff008b 0x368473586af1a5e 0x141256ec10b0996) (w 0x1abc3aa812b014a 0x4aa052c10b19c6 0x2d6c13a8f311b46 0x10243b086fd0d72)) (q (w 0x1b8c05284c7073a 0xaec15582290dba 0x42c65883050612 0x10240238d78814b) (w 0x9d42638f310256 0x338c35989af16b6 0x1c043828709127a 0x2960858cb1014a))) (q (q (w 0x19f2114cdcb1819 0x102632986510c4a 0x181c294856b0abd 0x1a0c254843e981b) (w 0xc6418d845a9a5b 0x1b8c3be85a49af3 0x1df62038b4e8b4b 0x151a5a7c2b50095)) (q (w 0x18746ca4da38ad6 0x1244158863b1e6f 0x3cde30f8f368563 0x1d0a79ccdb90bad) (w 0x2d5422a47438a4a 0xb7a5aac939146a 0x26145fd42df8476 0x1ac435789fd1272)))) (q (q (q (w 0x15924c2c0db024e 0x183c1ae8191032a 0x13b40f24f3b909e 0x1c3c36e4f3d89de) (w 0x3d0613f87389e7f 0x3d0e009800d002e 0x1bf43bb87bd1d01 0xbac40f4e818df2)) (q (w 0x1894215849e9e8b 0x3d2642288329e8f 0x13c05c80291ae1 0x3d362b987389e97) (w 0x151c2a2899f1c0d 0x381e0ca818f03c2 0x17327a7c2b70605 0x23722e6c6050ce2))) (q (q (w 0x3d0c3ee48dd9b76 0x102c3484f4390c6 0xecc6fc4f51868e 0x165c2ea832a9bf3) (w 0x137e4c984de8657 0x14bc22384850c79 0x18347a3452f863e 0x3d1e1758aa09327)) (q (w 0x215c7a9c57714bd 0x210460382689eab 0x6540c789f8980f 0x349670d8d2493f3) (w 0x27e62a289f90b61 0x386e3b1899310d5 0x4c00b800d1175 0x386c265881e9eaf))))) (q (q (q (q (w 0x386e009800d002e 0x207e70d84d1103d 0x3400b8f4d0ac1 0x386e0ca81910026) (w 0x4c00680171e99 0x19744cf886a9eb3 0x181c70d85b31eb2 0x264e4c987629c37)) (q (w 0x189424f8425123a 0x1dfc643886b0c0a 0x1d5449c89711c36 0x3400b881f0a0a) (w 0x207e431840b0026 0x5c48ec27b0e71 0x210470dc013001a 0x1d843858bc91eb3))) (q (q (w 0x3d6e40f886710c6 0x2f24380893d1b19 0x3d7640f88671e86 0x1d8c2f68af513e1) (w 0x2f2438286b31eba 0x141425f848510c6 0x3d0c7ad8aa30816 0x5c006881f10ce)) (q (w 0x2474420481f8026 0x4c00b800d103e 0xbb4435481f90c6 0x207e7a2881e95eb) (w 0x6540c781e113f1 0x3d1607b844293f3 0x21744228bcb06a1 0x154c62685509eb7)))) (q (q (q (w 0x1b8c3898326989b 0x121c60b4713891a 0x3d762bb89f8982f 0x21927afce1b1ead) (w 0x14e43b786f10476 0xe94432453981ba 0xe960cd89fd0ece 0xe9435885391611)) (q (w 0x6540c78f5501ba 0x14e67ab881f1096 0x3d4e0ca818f1ea5 0x14e67ab85391eb1) (w 0x364e0ca818f1b25 0x219c7ae85970e75 0x212c009800d002e 0x216a7aacf57103e))) (q (q (w 0x14d408585251e76 0x1bbc3b586b7024e 0x37411d88650dda 0x364c39d87390afa) (w 0x14e42ca8f5f0f2a 0x212c009800d002e 0x3cea29acf57103e 0x75a29cc5710182)) (q (w 0x89c35c8b4b1602 0xba417187af0dba 0x2fcc31c8a59155e 0x21744228191031e) (w 0x22c3cb4a598476 0x5c113822f03ae 0x6440c78013001a 0x11c2a785829603)))))) (q (q (q (q (q (w 0x9cc229812b0bb2 0x24e44fe86b30f12 0x1c0c3828707127a 0x292c18580d50e02) (w 0x42c51282e91602 0x181424f842b109e 0x18642f1861b10d6 0x9ec3ca823b14b2)) (q (w 0x2174422883d0afa 0x1cec7aa88670a6a 0x207c4258f571eba 0x153e00b8013001a) (w 0xa9415b82bd180d 0x63c0c988670a9e 0x15f4580418f8026 0x3d5c40f884b107a))) (q (q (w 0x212c7af85388327 0x14e60908f57103e 0x21744228b431c85 0x1c1435987011272) (w 0x209c4c98709135e 0x18cc009800d002e 0x101c0298f5a8a9f 0x35bc2ee85510aa6)) (q (w 0x3cac4a685b50bc2 0x207c2a7886b141a 0x63c29c877f0a6a 0x1e2438089711412) (w 0x5c0c983090e0e 0x2bd20c9c013001a 0x14e40c982e10b9a 0x3d0c7ab81e7031e)))) (q (q (q (w 0x64e2568446831f 0x14d606880db0ffe 0x2adc2b08d2113a5 0x274a29cc6070ad6) (w 0x6442b085651b5e 0x214c30381e7032a 0x139c6624191831e 0x5c7a6819083cf)) (q (w 0x1ce20c8c013001a 0x153e009800d002e 0x5c0c88f490efd 0x1d0a2a9c013001a) (w 0x213c1a3810b16aa 0xadc422849f0856 0x1dfc30b857d0e9a 0x19d43028f430322))) (q (q (w 0x63c429855310d6 0x5c009800d107a 0x2eac18f8534893f 0x1ea4378876904b2) (w 0x127c30c8b1b0f5e 0x1dfc0c788530476 0xadc7a185970322 0x1e54009800d002e)) (q (w 0x3400b88671c36 0x15e439c449f8026 0x5c24f885713f2 0x3b5a24fc013001a) (w 0x19dc7918cd704ca 0x213c78c851c8a6b 0x381c336816510d6 0x335c76b857901ee))))) (q (q (q (q (w 0x6443bf8f430242 0x19dc009800d002e 0x127c1b785350956 0x3b620c8c18f10a6) (w 0x3b8407b852102ca 0xa022a9c4ab10be 0xdbc29a85530322 0x3d0c090800d002e)) (q (w 0x63c429849f0cee 0x2c8414189f28323 0x2c044db42838956 0x153c0b2857d162e) (w 0xa9413282d70f2a 0x3d4c42f80d10506 0x78425581911096 0x4c006801703da))) (q (q (w 0x63c429849f0cee 0x646117830a831f 0x2d820f0c60f12d5 0x11c09441ed895a) (w 0x340c788ba8507 0x116a006c013002e 0x15a43bf418f8c12 0xaec6e542d7836a)) (q (w 0x15f44cf449f9de6 0x153e338866c8a6b 0x46a2c1c08b0729 0xc5c2308443025e) (w 0x1834006831b0632 0x8ec15b80cc8bbb 0x321c2d982d68e9b 0xc6418e8bd715c2)))) (q (q (q (w 0xc243808971001a 0x12fc6bc42d785da 0x9c403689a28fff 0x1bdc0958f3116b6) (w 0x343ff481f8d66 0x15cc2af47ff8c12 0x197464385b30efe 0x21160068319063a)) (q (w 0x182423080f9103d 0x394c2be8582903f 0x1e5c42287b7103e 0xb5c117822d0456) (w 0x182417687390ffe 0xc5c1d5830d0e6e 0xc6c1d083a70632 0x22ec2ee875f001a))) (q (q (w 0x331c7a087a685af 0xeac1d383a105ae 0x32144f442d7801a 0x157c11185ce8b07) (w 0x1c3c62645dd8aca 0x1ffe274818e8f2f 0x29c240fc5711839 0x12b421f48458aee)) (q (w 0x217607f869c90af 0x123424384c713d1 0xb040cc8dd492d7 0x4144134993919a) (w 0x3418d8ea2904f 0xe5404584229347 0x15f445d4423871e 0xc6418b8423136f))))))) (q (q (q (q (q (q (w 0xe841d383ab1ca6 0xe52211c739001a 0x12b407b808d136e 0xc6418b84430846) (w 0x1ce41268e530636 0xeac1d083a71346 0x9ec3ca4423801a 0x207a211c8bb0846)) (q (w 0x108c39c481f8c0e 0x24e45048ec48847 0x26de2bc8a709347 0x1cc4656824f0c71) (w 0x38ac3b98767128a 0x93e29285970c36 0x25143c488eb0a15 0x2ad437a86f90ece))) (q (q (w 0x9fc3c5810b04e6 0x6d42af823b0b66 0x2f3418c8d510ae6 0xdbc1d583a705ae) (w 0x165c211891d0f2a 0xe8431989b70e76 0x142e18e800d062e 0x331a3a1cdbf0e85)) (q (w 0x1dfc3a1882704fe 0x2f3418686050a16 0x108c1d583a705ae 0xe8431989b70e76) (w 0xadc18e800d062e 0x142a3a1c91d0f2a 0x1d7c127877f0c0e 0x18cc4db873b0e86)))) (q (q (q (w 0xb5c5e68317063a 0x341d583a1074e 0x93e48e87950846 0x1112285c27f0181) (w 0x1d7c2e6862503d2 0x363462284b905c2 0x1d1c4c286fd1bce 0x9fc3c58cb50216)) (q (w 0x1e5418d8317063a 0x1d4c285877f068e 0x2f34211891d049e 0xeac1d083a705ae) (w 0x2c4c6bb4445801a 0x18143af8f290e87 0x1d4c285877f088a 0x2f3418d8317049e))) (q (q (w 0xeac1d083a705ae 0x93e48e8423001a 0x111613f88571e89 0x294c494806d1345) (w 0x1ea42db844d0f16 0x26044a480eb0f46 0x110c24284bd0c6e 0xc5c1868737087e)) (q (w 0x109c21485e30636 0x102c40a83250642 0xb5c5e683471aee 0x341d583a1074e) (w 0x108c2f387530b2e 0xc744db873b088a 0xc5c18d891d049e 0x175a186c00d0742))))) (q (q (q (q (w 0x42c20582731cfe 0x16cc222878b1aee 0x15cc0da855f04fe 0xc343bf86071aa2) (w 0x1d4c4db873b0b2e 0xc6c18c8317063a 0xe841d382d7179a 0x108c1b7800d0756)) (q (w 0x93e12785eb123a 0x12fc186c10b1ea1 0x19c413f847d0f16 0x1dfc794875f0c4a) (w 0x2f3448e824f0a16 0xeac1d083a705ae 0x93c3a18423001a 0xe841d383170756))) (q (q (w 0x93e39c800d0636 0x139c67643259176 0x11162718cec8847 0x37fa23ec5e308a5) (w 0x1ae479047378c56 0x19cc0ae473b8e16 0x1dfe6ae8a708e87 0x370c370478b871e)) (q (w 0xb1431c479585ce 0x2d7a40ac6e31b2a 0x110a413c5f70782 0x35434248eb81da) (w 0x2d646c686fe8d0b 0x36dc44e491d800a 0x64007824e9293 0x1484272841719be)))) (q (q (q (w 0x93e33a851d1702 0x14fe4a9853f0885 0x268e4fe89451bb9 0x141410882e312d5) (w 0x25ae18583050a0e 0x27e66f88e3106e5 0x185a52cccd710bd 0x17cc2fc83c30792)) (q (w 0xf26220844712ca 0x22724b2cafd1e0d 0x141a570c91704f6 0x100e2018af5891a) (w 0x6c2570cae11109 0x2bf62238d41007e 0x15dc199893b194d 0x6c657e803b0362))) (q (q (w 0x24ea57ec03f1d39 0xfa40554b018666 0x268c3ab40ab816a 0x2b5409543e99546) (w 0x339258bc10b14f2 0xadc34a4b019602 0x2d0e175823b0d2b 0x245a5afc4cb1ea1)) (q (w 0x14945784a0b9416 0x131c1fd8690980f 0x95c2f28b1a9abb 0x1dbc3b586f10f56) (w 0x110a6b7c597195a 0xfe215803f0076 0x374357869d1ac9 0x36844d9804301aa)))))) (q (q (q (q (q (w 0x1d74175875f1cd6 0x3044838b5f15fa 0x93446081050996 0x19dc47887f90972) (w 0x23f411d8c069b27 0xc7c4f880d11156 0xdda603c42b087e 0x1ae45298127168a)) (q (w 0x102c28287610eb2 0x27c40688c0711a6 0x2d16215843f063e 0x6cc1f881df0b9d) (w 0x15cc1b38ab709e6 0x34e425f8b45120e 0xfc3ae875f1a56 0x364c47189db0856))) (q (q (w 0x9340cb867711e2 0x19b201fc7f90972 0x17bc30b41b383aa 0xbac51282a50c9e) (w 0xfc0d988e303aa 0x221448b84b90ff2 0x246201fc8391416 0x20e40cb803f1686)) (q (w 0x6ce3818ed4807f 0xad412f81d593fa 0x206c3fc80db032e 0xfe5708a0b007e) (w 0x3c6a257c4af08b9 0x147428f849d0952 0x11c41f586829417 0x183c2158c3108c2)))) (q (q (q (w 0x157c1f8845a87d7 0x13c0954ae18c1e 0x393460e4b4380da 0x12dc252800e968b) (w 0x183c1b18ae2980f 0x30a62178c2895c7 0xb16162859f0c79 0x5c26c9c4ad1a81)) (q (w 0x298a0b5c16b05b2 0xb666c3891b0bca 0x19b42b9881d0aa5 0x369c14282810cee) (w 0x298e27188b2850b 0x23aa6d1c5291b45 0x3ac40d48eb866a 0x36de25284409b5f))) (q (q (w 0x151a6dfc0eb0881 0xccc2bb8ce50bfa 0x64e07581929b87 0x375621780e90881) (w 0x14a46ba82db1819 0x21c77c836c85b7 0x36c550436d8012 0xf7432c4ddd8476)) (q (w 0x13c4b88e391776 0x124c380802901ae 0xc1434a8aa1019a 0x186c11d8a4d1606) (w 0x37c615e82ed1bba 0x21b4117808b0f89 0x3044464dff8616 0xd5c0074e0786ba))))) (q (q (q (q (w 0xef40f240a7814e 0x227270dc47107ca 0x2124279822f0796 0x19b404581cf0f8a) (w 0xce468f43cb86ba 0x38c624e81e49a3f 0x31e645f8c791775 0x38e620d841503c9)) (q (w 0x17c44e283331089 0x4c42314e4d8be6 0xbcc52a4c6998d2 0x2bae33a8aea94ab) (w 0x295273fc6091989 0x303c5f94e9d857a 0x3a8e2cb88bf181f 0x186c5dd88bf18e5))) (q (q (w 0x3b163f98b7898e7 0x140a76ac5c309e5 0x15f430b4ed99716 0x384c15289609df3) (w 0x6e4790862303be 0xee479987010d5e 0x42c77c88a516aa 0x221c13c87e10502)) (q (w 0x19c43128605112a 0x188e296854b1136 0x142c783cca502f5 0x19c429686231126) (w 0x15e430b46239136 0x188c448860510da 0x21b2311c89b0ce2 0x226c338866d0af2)))) (q (q (q (w 0x226c6168ed29e33 0x12e47694f1b9e32 0x189414085351c96 0x3c64215889b0ce2) (w 0x12d472545359e36 0x199c27681e50902 0x10ac78c85350d82 0x226c33886250c0a)) (q (w 0x199e6718a1c8a6b 0x14d629a86231119 0x3092311ce110bb1 0x287607c82f309a2) (w 0x1b7c5fb8621153d 0x1b7236fc7150e1e 0x28745df470f8f2e 0x3045e2888d111e))) (q (q (w 0x222c29a889d1136 0xf6c09d82c68f2f 0x313c0ba8b790482 0x1dd4182877d170a) (w 0x1c043c186fd0d96 0x1ef43db822d0456 0x2d8c61b84d112b6 0xbb444a88870206)) (q (w 0x8140eb413b8b6a 0xeac25381c30b5e 0x27c427a80bf1d9e 0xe5470d83e5066a) (w 0x1e5c1e58397044e 0x224c7038ba1177e 0x1204420852d0276 0x256c3808305054a))))))))) (q (q (q (q (q (q (q (q (w 0xbb4411810309a2 0x9fc3f08535113a 0x226c3048e91111e 0x4ee445886d0afa) (w 0xccc39680a70729 0x1f1409d808b1122 0x13444ad87011c6e 0x1f8417688230206)) (q (w 0x1204748827f111e 0x227444d88410c12 0x222c436857d0a6a 0x4ec3e4888c8277) (w 0x4ee4118535113a 0x224c13c8db50fc1 0x227444d886d0a16 0x134441143ab8a6a))) (q (q (w 0x102c29a889d018e 0x227445883cb8276 0x227473e854b0a6a 0x18c08d44f58a6a) (w 0xd8c67c84f310a2 0x226c52b843f0b7a 0x3c02285c42b0c12 0x1c2c4b8875b141a)) (q (w 0xddc394871f0e4a 0x142c18f8c1f0682 0xbb41e585b30b76 0x225444381210856) (w 0x14d444e85730c12 0xeac44684f51126 0x1f84401813b0816 0x2e1441143cb84fe)))) (q (q (q (w 0x8ac163824109eb 0x1bf41848305045a 0x9fc3f088950e16 0x227417683cb0296) (w 0x32ec16b450b8a6a 0x1214215875d1a56 0x1d842828507097e 0x223444d83cb0a16)) (q (w 0x21b409d840b0756 0xf2e00480f68757 0x142e37e87751589 0x29642a980e71d9d) (w 0xa1633b8da7050a 0x223c13c889b06de 0x154e09d852d0756 0x12ac7708ccd07c1))) (q (q (w 0x22742968553111a 0x19dc09d836f0a6a 0x154e1d5888f1136 0x38e43e2822f0e45) (w 0xf8425f815d0a32 0x14d444e888d0956 0x1f8444d86770276 0x14d61d5888f04f2)) (q (w 0x16f630b85790501 0x154c44885350c12 0x223c13c889b0cee 0x5fc29045358756) (w 0x223468982848aa7 0x19dc29a88930182 0xdbc1d5888f04f2 0x38e209dc89b0276))))) (q (q (q (q (w 0xeae28e852109c6 0x128467a84b103c9 0x1baa1d5c17f0756 0x12c640188bf155a) (w 0x2eac401831f10ad 0x10ac38587670dd6 0x2284117878f0f0a 0x13d229ac13b0b2e)) (q (w 0x1794380893d1cbe 0x200c2cb84b10dd6 0x310446e8b1a8963 0x28243b38945190a) (w 0x14942cb87010e06 0x12c4116822b12c2 0x14d43e283ab117e 0x221c43685731126))) (q (q (w 0x4ec13c87e1112a 0x9e42de866d1122 0x10345ef44b18c12 0x271477a81e489eb) (w 0x222c57686090856 0x345463087fe8a6b 0x12c444545bd8bf2 0x1ef428587b68e3f)) (q (w 0x1b7c626450b8cb2 0x1e5e50489710dbf 0x180a46ecd2d03c9 0x2fc061845f08f6) (w 0x2586064860288f7 0x1104221847507d6 0x14a4307842b08f6 0x2836491850687d7)))) (q (q (q (w 0x11142208cbb1be5 0x2b8c46e849d14c6 0xdaa50ec60f0856 0x1a1a1b5cc5919a2) (w 0x3c3a54fc06f00da 0x254449b4aad834e 0x22442cb8b26958b 0x8bc39188931a26)) (q (w 0x38e420887c51116 0xef424283f903ca 0x186c13c87e10a26 0x1c8e24e88990276) (w 0x12740f284110e3d 0x22641de8723111a 0xc1c3e2471f8a26 0x12146a7841d1122))) (q (q (w 0x19a4170813b117e 0x1c7c44e860508ea 0x226425085131c36 0x2c9e24e888e8e47) (w 0x222c1708ea915c9 0x38e42088d4b0f8a 0x144c1de8b2703ca 0x1c7c44e82790fc2)) (q (w 0xf8c5624b27911e 0x31846904bf787ce 0x1c8c4454c1f86de 0x334462c8665183e) (w 0x22345fb81e508ea 0x1c7c44e8605164e 0xef470d888f0a26 0xbb432c44759132)))))) (q (q (q (q (q (w 0x121477588228e3f 0x247c4f4472388ea 0xccc2fe8844923f 0x300473f484599ca) (w 0xf8c73f4b27877a 0x1c8c593888c97ef 0x11d427d88991c36 0x3440b98304964f)) (q (w 0x129452b8803117e 0x26bc281813b090a 0x1ebc3d6870b0d8a 0x22420b9c899090a) (w 0x18f42ca85970a92 0x22fc6f28ecf0076 0x208c0b984a514ae 0x116c45983890706))) (q (q (w 0x2fdc0f28473164e 0x11d4391888d0c12 0x386c1de88990276 0x107a01dc3f9090a) (w 0xea401d84fb194e 0x229a0b9c42d0746 0x3a921c1c3a909c6 0x11d61bb87290d72)) (q (w 0xc7c0688383111a 0x9e43f087170882 0x222c2a583f91132 0x22440b9888f194e) (w 0x1c8e216803b0b2e 0x22342718e7f1131 0x329c3918341114a 0x165c4488173111e)))) (q (q (q (w 0x1c8e2a5842d0076 0xe2c6908c6b1139 0x348444e438b87f2 0x175c43685b50af2) (w 0x22941bb87270f1a 0x222c1c1833f111a 0x152c1d183f90716 0x1c5c18f842d1976)) (q (w 0x2f743b6438b8076 0x10fc448831f1756 0x22641c5888f02e6 0x10b401d83f90e46) (w 0x8b46e08db882e7 0x1e143d585df0bae 0x165c5d587670ed6 0x10fc199831f1122))) (q (q (w 0x221c447841f091a 0x119c1d4803b07f2 0x27921c5c42d0746 0x1f142cb8bab045e) (w 0xfe4653841d1122 0x229423a441f8076 0x107c4458383111a 0x9e43f0854b07f2)) (q (w 0x11040688717063e 0x22641c5803b085a 0x25c4178417382e6 0x2262178c5b51412) (w 0x5ce0b983838276 0x31421c5c40f0a05 0xec455441f80a2 0xccc053838e88eb))))) (q (q (q (q (w 0x134428247238902 0x1ca64ac871e8e4f 0x2d92043c08718f9 0x18cc1c1478d873e) (w 0xe0402483548707 0x15bc6c0435586ee 0xbec06343818a52 0x229e1b38ce09007)) (q (w 0x22624acc3331401 0x2c9e2308a018c12 0x1a325b2c42b06be 0xaec10986e11e62) (w 0xc141848bb916b6 0x1c0435786fd0d96 0xbec5dd895b0f7a 0xe0c44d8895110e))) (q (q (w 0x208c07c87e10086 0x280467684bf16ca 0x10fa109c42b1116 0x3cf419683910076) (w 0x28046768213113a 0x222c1af8b6500ae 0x46459342138856 0x222c215835f0426)) (q (w 0x280626289e88427 0x21b2593c9e10bad 0x12c45b2c88b1df2 0x1fcc4c54bb98c12) (w 0x15cc44988b11122 0x19b409d886d0af2 0x2d924c5ce7f0682 0x266e09d861b1336)))) (q (q (q (w 0x266c449857310d9 0x2ee4447898b097e 0x388a4c5c6090cda 0xa943de816d0d96) (w 0x2fcc5dd8c730206 0x208c21f82f3078a 0x138c284851103ca 0x186c4e387e1097e)) (q (w 0x22442cb842b15c6 0x18cc4c5867b143a 0xe820b6c13b0caa 0x32ec4f8833f017e) (w 0xf0471841e58856 0x34ac2f68c6303ca 0x2b8c1b7816d031e 0x10ac4208535143a))) (q (q (w 0x4ec319898b0cf6 0x3924138416d8caa 0x1ef43db86fd0eea 0xd0407c82ed0e3e) (w 0x186c215818f0bda 0x5b444988b10276 0xc7c3b38b8c83cb 0x237421f87b51122)) (q (w 0x138c2738509116a 0x5b444981e5097e 0x18cc32a842b0cf6 0xcfa0b6c98b0276) (w 0x79665d843f0f1a 0xc62458c0f11d85 0x39fc69585ed017e 0x1d544b889ca91bb))))))) (q (q (q (q (q (q (w 0x266e35b812c9317 0x120a1e5c0110795 0x226201ec43f007a 0x18ac151416d82da) (w 0x272e19e8bb68547 0x141410c83d513d1 0x24f43b08c4f15ee 0xaac35786b90d8e)) (q (w 0x3445ea81270576 0x226409d89f1090e 0x12fc2428895110e 0x13a44478f3d075e) (w 0xbac4e387e10206 0xf560b6889d1046 0xc2418582ef1b65 0x89453346c7977a))) (q (q (w 0x896312866919e2 0x10ac65d88dd13e1 0x12141ea8899143b 0x5fc28d43d59082) (w 0x2ede1fd8c5696cb 0x14c25dcccbd10d9 0x1c2c3b48dff1c16 0x165c31e87af0f52)) (q (w 0x2f761c1889b0a4a 0xccc767802f0731 0x2ee45ee88911a7e 0x10ac5b683d5117e) (w 0xe0c44d816d113a 0x19d42584383938e 0x2ee64a38aa28963 0x49c0688a4f14ad)))) (q (q (q (w 0x1d843ac86b914a6 0x271c3f08aa30816 0x12c444780f907aa 0x226473f85ed0682) (w 0x293e445816d113a 0x2b225eec61b1b49 0x3802564c767128a 0x2de25fbc5290ade)) (q (w 0x1fda555ce3d1556 0x368a60fc88304fe 0x73c0e98565070e 0xe1e30385290aee) (w 0x202a342c0dd0d09 0xc9a612c7e901b6 0x4047164025804a 0x404343432781f6))) (q (q (w 0xb94345410181f6 0xe6c24b4c4185de 0x10d451844978936 0x28c607482688937) (w 0x6a42a2820704d1 0x151c4e18316840f 0x31440d5832498a3 0x2a3e2188a8e8357)) (q (w 0x2f5a628c53f04d1 0x1cdc00a44db89b6 0x1a0c2a147378b86 0x10fc25283ca98e7) (w 0x368a63ec42d0886 0x14a43418c7319ce 0x3b41d34ccd8ad6 0x12a46494ce181ca))))) (q (q (q (q (w 0xdb40d64ce7893a 0xd4c7868dd086db 0xb6e2b582da86a7 0x1a1c071828304e9) (w 0x279a141c6ab1696 0x121c68446ab8c1a 0x279e6b385010a0a 0x33c61388dd104e5)) (q (w 0x1e9a67ac6730449 0x3ae2684c49d0952 0x152c16d4d2d8ade 0x1d0e272874285b7) (w 0x3b42458c0f31161 0x19dc66b4d4b8952 0x374633b8ed699af 0x35626f9c57b1d11))) (q (q (w 0x10c42224d598c0e 0x296633b8a58888b 0x20ca575c4eb15d5 0x16142d24833957a) (w 0x2af61b18ae08b4b 0xd4a562c4ef1589 0x1844720435380a6 0xdee6f9837a8c23)) (q (w 0x357229cc5290a71 0x42c4f54ae18686 0x35761d88d7293d7 0x13d2333c4cb0ccd) (w 0x39ec13b44f580e2 0xc46188868084ef 0xdc0b5820102e1 0x5ae2c28bf0806f)))) (q (q (q (w 0x200a0b8c00f0649 0x11a431d420189a2 0x13a467a46818c3a 0x2c3c4e78d689007) (w 0x14de2cb853697e3 0x260a67ac61b0d2d 0xa3413849838586 0xf1c538428d851e)) (q (w 0x35ce2948447051f 0x37ce20a841b1ca5 0x37fe30684e919d9 0x380617683d30e3d) (w 0xbd26a1c0e71a85 0x9cc22883d7042e 0x24f449c8cb51b1a 0xd4a17ac10b0476))) (q (q (w 0x42c65a8451098e 0x16962d285d686a7 0x3aca703ca9f0db9 0x20c43ce82a501a2) (w 0x1d0c23c864f120e 0x14746e684bf0c4e 0x216444984b31702 0x374223cc9030cee)) (q (w 0x10447708a5902ca 0x11e4287815d1b9a 0x11e6481867714ba 0x17bc19f8ef910f5) (w 0x35844f98dd112c6 0x11e429080f102ca 0x296448184b30cee 0x358c2a344799206)))))) (q (q (q (q (q (w 0x8ca287c1a7067a 0x136a3a1c1e303d2 0x346c41b44db85e6 0x2a2425f8b0a9ac3) (w 0x358408582ed0df6 0x2b2585c7f71136 0x9643e9879f02fe 0x2344092806b00e2)) (q (w 0x27141e283bb01a2 0x10ac254843f0882 0x1adc3648c4f013a 0x1bd437d810313fa) (w 0x139c6b088371982 0x27611d84bf09c6 0x146c1cb84a1014d 0x10740bf808b075e))) (q (q (w 0x137426b87d30d3e 0x28cc32e822f0456 0x24f437e87010f7a 0x219c45e890d188e) (w 0x63a250c2ed0476 0x24145da835d0bfa 0xa0425085b30b6a 0x128604e824d0242)) (q (w 0x128434fc57d1105 0xa02364c79f106e 0x20da45ecd210afa 0x1b246ee88190942) (w 0x2462250c69f05da 0x93409084a1117a 0x2fc19f8a568943 0x32f41cf811b0016)))) (q (q (q (w 0x181459a818f19da 0x34842bc812109d2 0x48412682810856 0x38bc16e418f8942) (w 0x17ec31684a184d2 0x27b4332866b0a7e 0x34ac61581ed18c2 0x1824433842b1cfe)) (q (w 0x348409d84e90cea 0x365a0c7cc1f031e 0x1ca2225c2ed0896 0x1dec3bb86fd0f72) (w 0x1f043de469f85da 0x178c212871f08c2 0x2a82364c2ed0bd6 0x1e7c06647298476))) (q (q (w 0x17b450e80f9095a 0x226c04e823b10ce 0x24641768c1f04f6 0x2a0204ec883031e) (w 0x2e54093418f845e 0x106c20a8cc1085a 0x1e7c256817f0a36 0x9ec44d823b019a)) (q (w 0x2744708c1f0216 0x1c040c787d31106 0x311437d86b7127a 0x9fc13d8b0b1136) (w 0x307c176809d11c2 0x1c43e947c19106 0x1adc28e8d6502fe 0x33f455386fb097e))))) (q (q (q (q (w 0x2064256883705d6 0x15cc4828347130a 0x19d477c861711a2 0x226c3e089190c0a) (w 0x238460f810b04f6 0x20da038c883013a 0x41441b409d85d6 0x226e2568cce8f83)) (q (w 0x22f6216849d194d 0x43a519c3691839 0x3ca4468410f84de 0x2d7c41b4b0b920a) (w 0x2e563e48836966b 0x30ae1978ded0a85 0x32f647780711229 0x2f0267ecbbf1011))) (q (q (w 0xd6c1cb4d618972 0xe745a68af49acb 0x193632684c70982 0x1baa0b6c16d1139) (w 0xb9c6fa4af5845e 0x25c44a28843102a 0xe7475b87010e06 0x124c15e861b0e56)) (q (w 0xd8460d48158916 0x306e2b88c9e9087 0x327e2cb8c171699 0x365e15582410199) (w 0x37364d78f350c99 0xc244d28709036e 0x1c220dbc10b0456 0xa0a6e6c10b1b9a)))) (q (q (q (w 0x1bf435c8b591e62 0x1b8c15e864d0ec2 0x365c48083050dba 0x221c09d81b70216) (w 0x3a0c6e641b7912a 0x22540db87010e0a 0x6de085813b110e 0x49a141c10b1d09)) (q (w 0x4001810b01c6 0x9c40298a188003 0x1abc49e893904ea 0xaf40ee86ad0002) (w 0x240418483050456 0x60858d970506 0x2274071c4ad049d 0x6f42a5894d114a))) (q (q (w 0x1f1436e817f0daa 0x8bc11588bf08a6 0xc2418285e50bd6 0x1c2413a82711202) (w 0x1adc49e893912e2 0x4ec6cb88950d5e 0x1d41a381bc83bb 0x8ac36e86a10daa)) (q (w 0x24f448e4453845e 0x365c22983090e02 0x77479881270256 0x6dc44788950002) (w 0x4ec15d82bd0216 0x24e450c827088a7 0x2a2c5ac46ad927a 0x1a1c03a81bd13ea)))))))) (q (q (q (q (q (q (w 0x8ac36e86a10daa 0x1ab43808309045e 0x4ac6cb888708a6 0x225400081dd1e62) (w 0xaec08581b7111e 0x10b471c40758276 0x12fc25684410a36 0x2a240bf868716ea)) (q (w 0x8ac37d87c50dba 0x1d44d28275045e 0x365c44388bf0576 0x77409380d11e62) (w 0x6dc44788950002 0xe7203ac10b0276 0x25142ce83d70d02 0x3cd45f98ce30d5a))) (q (q (w 0xc142f287010e06 0x22540008075019a 0x1d6085813b110e 0x14820dec33b088d) (w 0xe8c20d84f90cea 0x1d43f041dd873e 0x1a4a03ace5f04f2 0xeac3e2433b881a)) (q (w 0xeae50d8ea3045e 0x12c44498891113a 0x15cc2bc82eb0206 0x2234304813b0c2e) (w 0x114e13c87e100ea 0x227429a83ab1125 0x224469082eb0206 0x114c4458d4f0afa)))) (q (q (q (w 0x182413c87e10276 0x21b44118075111a 0xeac33a816c8757 0xe0a03ac075111a) (w 0xec1ae889306be 0x29c4598a1d094a 0x185c33d8f3d1082 0x4ec31986090afa)) (q (w 0x19ec79e8e7f00ea 0x4ec319857d0c2e 0x22aa1c1c0750c12 0xe640e98549078e) (w 0x15f41c1832f08ea 0x84c4588ea28707 0xdbc09d842b12a6 0xe0c448810305d6))) (q (q (w 0x84e13f87e11046 0x29c5cc81731125 0x84c2be884106ba 0x3cf433d41738112) (w 0x18cc2fe861708b6 0xeae30480750276 0x15f404481731ad9 0x116c79e85dc82e7)) (q (w 0x360416b8433157a 0x15f4304835d0756 0x5b679e816c8757 0x2274064862b0c05) (w 0x3b1416b84311166 0x39fc1a0835f014e 0xeac4498c2302da 0xe0c448821302e6))))) (q (q (q (q (w 0x5b6304813b1082 0x1ba20b9c4d11509 0xbcc0b942138c2a 0x10ac46e8be682e7) (w 0xeae0b68a4e8707 0x2d0c10c80bb02ed 0x5d448081271e62 0x40c57b8bbd189e)) (q (w 0x1ae4365882305d6 0x14043b0870b0dfa 0x9fc3f083ab097e 0xf5409d8887112a) (w 0x1d4447816d1116 0x352205dc9c70502 0xe620b6c43f0362 0x34403584470076))) (q (q (w 0x223408581270256 0x8b4621403b8176 0x1d8432681b18dc6 0xec35b86b90e12) (w 0x22540db82e305d2 0x2ec446813b110e 0x15f418f8075111e 0xbfc568421990da)) (q (w 0x2a8c3ab89450c7a 0xaec52543ab8816 0x111c4f480d1045a 0x36541d58485091a) (w 0x32c40db82e305d2 0x221c44a810b15c2 0x223403a888f0276 0x864445831f0176)))) (q (q (q (w 0x1cac15d80908433 0x251424f863d0d46 0x1d5c3ad870b0e76 0x36542058aa30ec2) (w 0x3cc468882e905c6 0x1bfa048c12b00da 0x244246849113f2 0x49c0958f3100da)) (q (w 0x22543a086b30dee 0x42c6588ae1110e 0x24603a888f0276 0x127c551848d0e55) (w 0x2421d5c7050eb2 0x32c41d58a531b3a 0x102c0db810b15c2 0x223c09d8887112a))) (q (q (w 0x86405d888d00ea 0x35c452d89aa8123 0x320a1eac6f70e82 0x2eac1ea842906a6) (w 0xec19988910b2e 0x4ac798857d121e 0x6dc085886d05d2 0x1d4447813b110e)) (q (w 0x222c10c80bb111a 0x1bdc35987410122 0xba40d8403b8ed2 0x1d6432681b705c6) (w 0x221c44a803b0e0a 0x223c05d888d0276 0xaf459f403b80ea 0x8141df836c80eb)))))) (q (q (q (q (q (w 0x368c64b8a710f16 0xec13c87e08123 0x1d5c2f18a728077 0x132c3cc89ad0177) (w 0x6c617683048277 0x6de26084271359 0x141a102c4fd0d25 0xa3c2a142198922)) (q (w 0xd4e1fd8504851f 0x11541b6cf311c65 0x4145ba836c87ab 0x1a2a1b6c4cb126a) (w 0x41c71243fb85d2 0x10ce2568b648863 0x2262151c3a90545 0xfbc0f5403b8076))) (q (q (w 0xfbe1d680a683d7 0xefc229c3e31799 0x127e1eb855088eb 0x314a258c0670729) (w 0x108c00a44f981fa 0xac4304445888a 0x14d65ca88e08057 0x182e305862b0cd1)) (q (w 0xa4086811101c1 0x8ec34a8aa1019a 0x2a64551468b85d6 0x1b562778b5c8d43) (w 0x1e746d380e50649 0x12a40de46e98856 0x1cee08c88a6837b 0xc923e2c4ed0545)))) (q (q (q (w 0x25ea3f0c0f101ce 0x178c542482381e2 0x2702420c4c918ee 0x50631584ed0282) (w 0x21b668d8a69124d 0x22ca443c0291ddd 0x2762445c60d09da 0x222c4bb488d8952)) (q (w 0x22462568d42911f 0x224e1ab84e707ed 0x79a44ac42b1389 0x38246d141e786ae) (w 0x22762b585291133 0x35cc64b41ad835a 0x15ac753833304ce 0xd9c5a288a6914b))) (q (q (w 0x173c0ef8cc29163 0x176e2ed830a921f 0x265c19e83c7192d 0xcf62b585291d3e) (w 0x3172493c6771dd9 0x19dc46a497b8bca 0x78c31849978182 0x1c447749ab8fb6)) (q (w 0x18bc23987da938f 0x18be552845488e7 0x30224eccbf503b1 0x316c18f87570a46) (w 0x12fc331843f0a0a 0x28665548a1d0856 0x1a220f2c1e51439 0x350c19246898d72))))) (q (q (q (q (w 0xc92527cccf1437 0x4cc52dc395066a 0x2efc1ae81890232 0xd8c56241338ae2) (w 0x17f45a241898b86 0xd8c2738ae308ba 0x1874260894a94e7 0x25ee4bd8258950b)) (q (w 0x1bfa54cc41b1925 0x3cc409385e31a52 0x2dd43b086b918ee 0x2a9628087551272) (w 0x1cba2aec55d0249 0x3540918a9f15c2 0x2b46347864c958b 0x118259fc0751001))) (q (q (w 0x251453d41cd839a 0x26f253dc5970ece 0x24cc41b4b458bfa 0x2d966038cba96bb) (w 0x207c11180591631 0x1f52111c529156e 0x12cc2a94aef95de 0x75c62a84f28aa7)) (q (w 0x27c442883250386 0xcd41f28b7d08e2 0x15c4674853b072e 0xd745d0803f0c0e) (w 0x254c2388b7c9633 0x13cc42883f10882 0x1fc04481cf0ebe 0x2e84215835d1632)))) (q (q (q (w 0x373a58cc6070ae2 0x28925cac32d077a 0x2e663fc87b18f62 0x238c0608919056e) (w 0x9ec01d827f1632 0x11c02680929633 0x8a46b885a10d46 0x9cc4c18dd30336)) (q (w 0x25144d181f70d4e 0x1c0c383893d13fa 0x289418582e90e02 0xadc085823b000a) (w 0x24e1238a30809b 0x362422380f50501 0x8a658c888483ef 0x89c47181cd03ad))) (q (w 0xc2c03580f90216 0x1adc381812d024e 0xadc0a286ef13fa 0x1fe413d803b007e) (w 0x736303857304fe 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37782842964548044066070535),(2,67),(3,1805979735667294212),(6,163),(7,119860593524869),(10,119860593524871),(12,119860593524883),(13,702641815212294172),(18,1459208065542299657),(21,262470492037476336092465086485),(26,66800826099900788803485832),(27,623988277361495025147052269716),(29,1474612),(30,5071152112789361013403091452731526),(31,17047003262),(32,9298190447976543060101),(34,3468379716069084962823),(37,572010483016966175),(38,170158797800469253135913132540048762355729),(40,1612345298024325127),(56,138555177050236),(57,7261949488229886841417076400390160),(58,563005485268672541),(61,9372085527155850346583),(65,936859236700397701),(66,391847255998717981),(67,7785431311701242953865),(72,23021427546559360630529753671169967646628379951257),(73,103366241058963),(77,4686036001307274756144),(78,16912449599),(79,47525377332660032134062992879561867270),(82,309517049934625056153189687313),(83,8043748802220925706402),(85,7637744768020833730696),(93,1589839394113216572),(96,1139537711398584407),(99,4685968444013859700798),(101,900789751375331395),(102,34088887402518),(103,7748447747163028619411),(112,1033125766064871882756),(113,9408960997607634895005),(128,14647012049144898576388),(135,51509735027125421816706388805197905924),(142,14362542231),(143,120960708747417),(153,1121523315238314137),(155,1076480171736342663),(157,37782510945686460534587423),(160,5172559208745083154613084496306308),(162,169328817643540),(166,1540282755714834454),(167,1144037465621504206),(170,1441203012210237461),(174,1153060607929073883),(175,197370860421158),(177,62870636581021727692275848),(180,9335178524913900683425),(181,1711466822836895851),(182,616564265711256713582966374568),(184,981897982155833478),(185,572024229395660831),(187,262463237744553761983627837444),(189,1139536063473451095),(195,32040223829836485148057604),(196,1153061707843297487),(197,139103322169492),(198,139103322169365),(199,21475876881),(200,21475328017),(201,123708212748441),(206,1315106069726666765),(207,1315106070263537668),(213,70126147164347283568476294),(214,623997043955529854551355359364),(215,1026915284316102788),(216,21475876924),(217,228715465261116),(219,436899747497435206),(222,123708816654469),(224,11275468849),(227,95668787273862),(228,569512266319569475458969960583),(230,5152348603290302883492909089038356),(234,169891593175100),(236,1819630179841818677),(238,616562149869711466244825415825),(240,8523413693780588830886),(242,5152348602384125257348516043882658),(243,1108009217821368521),(245,126457260597391),(246,123709488013469),(247,3456759802610970293228242346074146392454111236),(248,102266259734690),(251,990902432094814341),(252,126034501461787381667758092),(254,139103322013844),(256,572017632325795871),(257,8560329695528098078856),(258,240189083041002819740688891912),(259,70126147164347284642439316),(265,5172633494215527766799702256312454),(268,1585335794821365789),(270,1612345298024652847),(272,105014636109975),(273,5152348605708966458741217505624232),(274,77380661434359819607441570),(276,1144051210053558398),(282,11879645328),(283,139653010940118),(287,6247244631740855176926266120110086),(293,102266662445202),(295,9408960997608910299296),(310,270243467983314966),(311,170431214927919),(315,77380661402825823907905692),(316,1253428),(321,176477454934023),(322,626472923923402155503719448728),(326,170428396429334),(327,9298203974172413763780),(329,1270082716897075218),(333,15790975927630359339028),(334,1387190602873348146),(336,12081062043),(337,9445881518899636977883),(344,7707625167344263710334683779022877),(354,1711436584051908637),(355,307041168527758110209454997532),(358,76473081297118850762317849),(360,1139514621721690274),(362,1139514621251829917),(363,118207298977924),(364,563000534982975510),(365,1121527164602982526),(367,3210012724991264759828),(371,1819524075560099884),(376,1860056472005165118),(378,562164084371668669231604741025379803037721),(379,572017632392921147),(380,4686022494356817879087),(384,391842307860848669),(387,4612140932571448442897),(390,3800466180030908145689),(392,7221384601927126756510013545693188),(393,423386198627786759),(394,218259904036963),(395,887298196832829572),(396,896305396087570564),(397,950348591616016516),(398,124804368744580),(402,9798992004),(403,262463237929012188375112933380),(404,11953940561512800755716),(405,812186593374775197870089355313),(408,1044947826981871749),(411,1112516666678870180),(413,2693539900480882352136),(414,1135044010799046789),(415,1026932878649892996),(424,12027664488512367419398),(425,1585320401457242185),(426,812187196989031197201966637124),(436,963883583378350214),(437,631423777459952433327421112520),(438,56830176156968597781785874137180528665),(441,188022797295635),(444,17047683159),(445,76473118411317472434397337),(446,8377447348670311158114428469714969),(448,1040457422433755271),(449,75264044986225605880332420),(451,9187519006128850935945),(453,1585320401457348625),(457,8449545644995675234440),(462,15053020595190753755202),(464,923326993851793540),(466,15385071001762416197637),(467,932334193106534532),(469,8518921550583636216631395420225599),(470,119860593524899),(474,7220787912409933663549492291813412),(476,463918595072901145),(484,1153060609539670164),(485,810733705035423879),(486,9335083938325132976273),(489,25703202876),(490,465552803077886752121695516220810607116306),(495,1860056470931497033),(496,572013783833829449),(500,37782510945678763282047012),(501,69823915677937120580886660),(503,8043748803320638677191),(509,1751958533391728684),(513,1585335794821341257),(514,555404300916011506268322922775512043036738),(516,9335169523762027266236),(527,13209264929291949719559),(529,9076811512392852299911),(536,1261048029516038151),(537,1013431975908974737),(546,9076811512392852275335),(549,38387453520383686658826262),(553,8043744301370278731862),(558,122060220711062),(561,1013428127551529110),(562,1108007568553853078),(567,76170591758966837843533957),(569,75264155698218545339392178),(570,8744738593318865789014),(572,1139537164662710374),(573,74357276821027540949966995),(574,1540298698364862486),(575,14698111124),(576,139102650998985),(586,262472305979671133941301526556),(587,1567320846489067548),(589,9076816019291618295955),(591,13208364209366475989071),(592,623979512870722301912300093588),(595,1139540462795194525),(599,64987400661665223802011784),(600,8560194581489681236103),(605,4685896367176086364180),(617,119688342092276803664707650),(618,1540281106178498585),(621,572017631654445087),(623,2150173131189928875084353894891550),(633,1071984270166769830),(634,328800157871292433),(635,125357748822163),(636,421967749342159459622477478531062644793348),(645,4686022494356817559590),(647,8560320695473521459333),(651,1914090322020401200),(659,16913375373),(661,64987400661665223802036359),(663,114853413662641073013882917),(666,138552827437180),(667,13134644785966536491044),(668,9187519006130461589670),(669,9187518998432538239112),(671,1049454175321366676),(679,1148557009912398039),(681,9445872500154033217681),(684,136904231526496),(685,15033171992),(686,18135842874284977573494792),(689,1148557009912176828),(691,136352931848208),(705,487301963791058882442325576713708761366572),(708,3579082729299630088217),(710,14093884496543895789647),(711,2150098843603384418180325745795078),(712,1026941675414061256),(713,210015244632123),(722,7464233776522707238867563194990636),(724,77380587539282836839481501),(726,138554371768524),(727,130307430383788),(728,138554371571884),(732,196819494387759),(734,5172635970095348083144870864806088),(735,8302034753246343700625),(736,124830151204862002941583385),(741,139654017630382),(742,9408979025202230313134),(743,139654017433774),(749,495455338007855152),(750,76775866388575340004491462),(758,136904097587350),(773,9445881510652762874046),(776,9335174033409237024968),(777,1711436585126060123),(785,176478999117872),(791,3579091739247999762454),(792,1144052860663316666),(801,11843836608403938705468),(806,123323420671528301392224322),(811,15089828501747556081668),(813,1400689311288639550),(816,9482775003198496850098),(819,3579082729298287910937),(821,1153061708313116862),(822,140754200363223),(832,1711436584253612092),(833,125908712800453),(834,14499438108649850052614),(835,1787965337157812228),(836,238054401056788),(837,4611956263544168874008),(838,1823994134176776196),(839,1842008532686258180),(840,3579091736498750930966),(841,2951807853050911178760),(842,562984041838952484),(843,1711436586065633372),(844,176478864670768),(845,900767759061950487),(846,21763099804354644795244548),(847,197370860912662),(848,436899746289270844),(850,3318031),(852,1585320401457348681),(853,140202833797270),(854,1860034479557951510),(857,3449113),(859,3514649),(860,3547417),(862,3318043),(863,3416349),(864,1148557009912316094),(865,3514653),(866,3547421),(867,6490680590218210865775342847918111),(868,9076766467045158928467),(869,3547423),(870,1747451633954234372),(871,3252517),(874,1148554259388358860),(876,1769972931565568044),(877,6247229765882061438279230744051718),(878,1783483730447679532),(879,34897343597547565584624555564750278609618363547714),(880,1819512527466643500),(881,1842030525603495980),(882,307041169708493860410606764060),(884,1139534415212519558),(885,175930249445405),(888,3547445),(889,125908846542981),(891,3449143),(894,3547447),(895,19949194611137382822494212),(901,3547457),(902,3252549),(903,487302628465916385529830490323858858819628),(904,3318085),(905,20771337609745775394498664061647290372),(907,14765744324),(908,3318087),(909,3318109),(911,210015244730478),(913,626467786025530756280291500194),(914,3481929),(915,1585336894332993567),(916,34088887427092),(917,14942340130748496445506),(918,16980336836),(919,14610298737421724516418),(920,1878068121400131634),(921,1945622115810689074),(922,1544801748974714930),(923,631423777792034362898391646343),(924,92368775725188),(925,1040449725516685447),(926,175936893616188),(928,3449175),(929,12550807720),(930,1855552871975321687),(933,391846156487090201),(934,68723637919766),(937,1134987379439861884),(942,16979828883),(943,1143994578694602878),(945,963850593599782998),(947,3416421),(948,3449189),(949,3481957),(952,37783433363963737478234150),(954,3449191),(955,3481959),(956,9187550532977523703905),(958,1657385142790660173),(959,9298203974172413665476),(960,125908511432797),(963,193528878342224),(964,3481969),(965,76170886956420412210725060),(966,139653010940109),(968,1860053722890649650),(969,1008886589873487968),(970,122115601665565293843791916),(971,4605276765218004647972415901519345274388545602),(972,1585320401323089951),(973,4422080338314117699579800034803847),(974,139103322128532),(975,138548934582325),(976,1044961021591625864),(978,1144031964371361887),(979,136354073264332),(984,9371513490830283677721),(985,1157563659410702489),(989,139102315061401),(992,1134975281656963095),(994,9445881518899636953303),(995,1148554808607236246),(996,8523538463),(1005,9224493560170953719986),(1008,10537312390),(1009,7379161553578062700611),(1010,1148541615004549255),(1017,1616862093603823717),(1022,15053034108739421585474),(1023,9408960997608574828742),(1025,77078356160943125077614754),(1027,1153061709319733421),(1034,314474552821478168263240663069),(1038,9187514494832574906515),(1039,75264155684696749931561094),(1041,115462211084421),(1043,1139535514053419196),(1049,69827377815605),(1053,1117003218305491076),(1055,1148557008503054546),(1056,4685909894469454905366),(1057,8560329696077853892743),(1058,9298280535364602503316),(1059,17047027775),(1060,77682892794679637919211686),(1062,8389361709),(1064,1108003719121903763),(1066,14942159953224739758086),(1067,123709152592029),(1068,140754468380829),(1070,1764747918831550886079651322576900),(1071,1153060608130424980),(1072,262470492037476336092465086468),(1074,11363649242107861958661),(1076,9408979015306290380975),(1078,4686035996356250951705),(1080,9187519004480523280552),(1087,1711436585125765173),(1091,846779399837861169223054827526),(1092,92369245610118),(1093,140202431144086),(1094,123708817088660),(1095,631425590627289396237514752148),(1096,15100780691),(1097,71939388270291888180371598),(1098,123709488210121),(1099,517249969098023311461261407400700556984364),(1100,623997043992432376839687995556),(1101,123708548292741),(1102,9298280536465791615140),(1104,1657393389127671825),(1106,9298280536465791852725),(1107,1040449725516660871),(1108,9445881522749001416890),(1109,125908847091913),(1110,391846156487041044),(1112,609136625549358437523694878855),(1113,1108007568822427798),(1114,1720444885033345118),(1115,170430141210655),(1117,136349240836228),(1118,125909182669001),(1119,98966516506685),(1121,13422362687),(1126,1711436586065240109),(1134,9187478466033005797508),(1141,115462211051653),(1147,32946955232168386186657838),(1152,175930249560109),(1157,14094924830806597222462),(1159,5152323846001486377415899455324328),(1161,32040297616812779986280454),(1165,21475328031),(1166,767549120781034768296862334980),(1167,3813571725788089097428966604677465285943738412),(1168,9335178537559155777589),(1169,194065480204308),(1170,1720444885033271358),(1171,1139547610023682263),(1172,3657466509065925752195006043365936717879115780),(1173,32988905914399),(1174,4058770140507771895876),(1175,3468379737509561810964),(1176,3468379737509561810952),(1177,3579060201952221798408),(1178,12618009843414641926169),(1179,1148536116574019782),(1180,3383639),(1181,70126147096801536703266948),(1182,3383607),(1183,2547993),(1184,279252315633008660),(1185,169337475473461),(1186,3416445),(1187,3121505),(1188,9371936889125150375988),(1189,4612235516962065334364),(1190,1720444884832018494),(1191,77380587633867778487451858),(1192,1153061708313116883),(1193,14094540948),(1194,3210102802479491235860),(1195,423386195406520339),(1196,1031445274437066899),(1197,227057674731542),(1198,1544804497485185046),(1199,28412966764657727445843988),(1200,9224480046622016987283),(1201,1153060606586691772),(1202,53174799168551011043756972159742918662),(1203,170428463489046),(1204,2213848007114865426452),(1205,58492522495126516876928237622786490412),(1206,1148539965200285846),(1207,14020097521897922011165),(1208,3383679),(1209,3137917),(1210,6936791021115222950025),(1211,9298167939327006572692),(1212,4685896380921458180118),(1213,114859316620748507757060116),(1214,115462211281029),(1215,3121521),(1216,4612235518062315143248),(1217,11363757328498918924313),(1218,31133049917337438513209366),(1219,1148557009912430812),(1220,1153060609405583580),(1221,194072326127710),(1222,2892061),(1223,120960373399705),(1224,3121473),(1225,14020912673430744506413),(1226,1148557009912299708),(1227,636377653938295084474554318944),(1228,4686036005155297280092),(1229,235846922043400),(1230,12148080793),(1231,140204713124072),(1232,3121461),(1233,15385147558008749203492),(1234,34088081997846),(1235,125907571515539),(1236,8707894651363880632489),(1237,5152356036371479817558046453153965),(1238,3579091739247999860806),(1239,3514721),(1240,2892097),(1241,53332622688273),(1242,2629941),(1243,76171514145718918536790185),(1244,1932097572764876880),(1245,1724931989905834064),(1246,1040449725517078678),(1247,115465033918161135642271766),(1248,7933005284632488460420),(1249,1044961022799282309),(1250,123709152665801),(1251,138555176222816),(1252,1148557009912430780),(1253,1031445275376517253),(1254,1153060607929073872),(1255,3137857),(1256,626472923997202648096340246696),(1257,139654017376430),(1258,2629943),(1259,10470236188),(1260,792320012448562785433919438901),(1261,136905774579798),(1262,92369245610036),(1263,210563859578960),(1264,3023207),(1265,20871364656),(1266,196270073970736),(1267,58488567378209363114513462012817031212),(1268,262470492037476332793191841836),(1269,423386196278976532),(1270,896315842521899142),(1271,202317320953929),(1272,14765711508),(1273,1153060607593316540),(1274,12618036865012607426579),(1275,139102315061396),(1276,6937351639313526013236104986640403),(1277,1044947826982305928),(1278,3416373),(1279,31133418946815949248544841),(1280,17614238573113873849913672600012554271),(1281,112713432014995),(1282,572025877991653407),(1283,9076843046387410083975),(1284,3383655),(1285,77379738971042148947386528),(1286,3579082725447514112020),(1287,140204712927420),(1288,15033639008),(1289,4685968442363652587568),(1290,1612349146651058246),(1291,9445872513899069612189),(1292,347129391186817061083376523016740251902032),(1293,120956816244868),(1294,1121518367771648162),(1295,85838345315539249942134796),(1296,139654687866904),(1297,1715904446934171668),(1298,391847256468660249),(1299,227052506890262),(1300,37783433305389451108917273),(1301,139654688317566),(1302,3121509),(1303,1391681012522254396),(1305,4990047236500344315688311944708230),(1306,15237506057473788264470),(1307,112713432014996),(1308,29139004497942),(1309,13135072631779763200021),(1310,1144038015242321948),(1311,135254830145686),(1312,3121463),(1313,4686035995257209241638),(1314,139654687866932),(1315,170432825540646),(1316,27649359932),(1317,270242367599198228),(1318,69823015305254),(1319,120959769223302),(1320,175932061483032),(1321,3449161),(1322,572025878327296031),(1323,14430011540),(1324,139104932864148),(1325,8560194582587783577734),(1326,140754468610253),(1327,1044961022799585444),(1328,1400688211777126460),(1329,1108009218089869462),(1330,1589814653826416708),(1331,9445881522749001547998),(1332,3137847),(1333,4686022485557972975654),(1334,17614238568165740544017971682778382365),(1335,1603389776487817314),(1336,9298203974172413624516),(1337,74357498236005118887190696),(1338,4612235510914550038588),(1339,4612235510914415722556),(1340,169328817643556),(1341,1878069770868719652),(1342,391846156487073817),(1343,9335097462319832735945),(1344,21475876912),(1345,170428463489062),(1346,4612172460519632625751),(1347,3121495),(1348,3514711),(1349,2810167),(1350,170432825565222),(1351,9335160511064878801074),(1352,1711437685778513980),(1353,1477220814649761809),(1354,193520556818505),(1355,4612172460519632535612),(1356,8302016732800855900305),(1357,563017030878871605),(1358,563017030140674077),(1359,14647043593583743614985),(1360,279256165802983444),(1361,193520556802121),(1362,20771155060631400615686471342157381638),(1363,423386198426689567),(1364,140754200363239),(1365,4685936921015491280927),(1366,1031448572972048517),(1367,563017030878797872),(1368,15385147558008749203476),(1369,170435509993494),(1370,3210102802481169088534),(1371,1121523316177813670),(1372,13023964316573926596628),(1373,138554371571901),(1374,8560329705974398599375),(1375,270242367599198216),(1376,193520556818449),(1377,1477234008990990404),(1378,144295842289559089481199881114190740627465),(1379,1711436585126035539),(1380,15385147566807593812028),(1381,851279847053607069),(1382,563009333223620637),(1383,495455339148984400),(1384,7139717697535322614285582689419268),(1385,9482747975546707083364),(1386,2531609),(1387,10367565622014466637846),(1388,69822344200230),(1389,631419243840446821342454792354),(1390,29319661156389747737985049),(1391,180871340654600),(1392,436896997912944662),(1393,1040455223410835663),(1394,328796859336409105),(1395,756683907134595081),(1396,9335097462319832473764),(1397,9408961000907780808911),(1398,1040455223679312073),(1399,76772102775315870194540564),(1400,30528992813381748808515604),(1401,279249566853939220),(1402,175930249289745),(1403,170426852696089),(1404,139102650998932),(1405,9445881522749001547966),(1406,14765301893),(1407,1261048031395127301),(1408,70126147051756743531069572),(1409,69827377725500),(1410,135254360244374),(1411,436900845800964164),(1412,1261037034399662085),(1413,76170813038785297184989271),(1414,15237474527328594370598),(1415,1720444885033213983),(1416,4058770141607484588068),(1417,139103322128580),(1418,1612356293946564646),(1419,3210003713942578470920),(1421,1711436586065633340),(1422,170432825540630),(1423,107598382897330015296585737),(1424,1153060608667295932),(1425,1715924790651093072),(1426,115461875736729),(1427,197369720045648),(1428,9335183030162929844424),(1429,1013430327111630998),(1430,75264192600716641195188359),(1431,1445725306757038142),(1432,74357719601440902301991080),(1433,8560329696077853819015),(1434,76166901892176011747467286),(1435,1116940540370657300),(1436,15237582618667453587518),(1437,70126147164342885991891080),(1438,1148557009039925468),(1439,6198808639034534666313),(1440,16643203095),(1441,1261048030455603207),(1442,1040456322922389654),(1443,1477234008990973960),(1444,4990064567963310287404148496597126),(1445,1787965337627713540),(1446,15053020599039849799746),(1447,572010482547023901),(1448,138003139313814),(1449,1585320401323122719),(1450,8377269068686499480202566817071126),(1451,14094708658023879139353),(1452,170430141284371),(1453,170428463259667),(1454,76166901865148915283861512),(1455,3800466176181677580310),(1456,120960708944029),(1457,1720444884026662943),(1458,115462546628741),(1459,7674777890300112208007),(1460,16644038719),(1461,9298271529816292950212),(1462,1148536116574019785),(1463,139102315454665),(1464,9408979024651467956405),(1465,120960373399685),(1466,1540282755445891091),(1467,170432825565206),(1468,1612358492500041798),(1469,1720545490481061935),(1470,1144034165945630846),(1471,202326045212752),(1472,1153045214430617760),(1473,7932996253789706584092),(1474,1396149972701011993),(1475,136347965464671),(1476,15975303740284385574934),(1477,1589840493758890006),(1478,1603350193733673028),(1479,103915929854108),(1480,208924121587772),(1481,1711437685778587708),(1482,8523391170284894077097),(1483,564567156582745544208336289949),(1484,9371630605862884048949),(1485,14093426709),(1486,127008694264015),(1487,1720444884831576111),(1488,127008492937417),(1489,3431418694817707868166),(1490,138546786803735),(1491,170427591024662),(1492,15385147566807594008644),(1493,1603340847884836932),(1494,168797668150216573936684183442075429158916),(1495,77380587498732848476881044),(1496,210023767433310),(1497,210015244501051),(1498,8781695141208057897161),(1499,1585320400450560031),(1500,209463475404873),(1501,210015244755038),(1502,175930249535519),(1503,127008023060630),(1504,990910128676315293),(1505,118207567093831),(1506,1139547610426384585),(1507,9371914347487110922366),(1508,175930249560117),(1509,12064648055249806393410),(1510,981902380337037398),(1511,572024229194088508),(1512,194066352693273),(1513,29058646076),(1514,279256163923705876),(1515,572017632124321840),(1516,626466576767606675387157069981),(1517,238045945315336),(1518,4686035998008270037021),(1519,2951807851951399550984),(1520,8560221605838170685575),(1521,139104865722574),(1522,4612140935871996657717),(1523,1026936177184374916),(1524,2555846082366163931527589801771038),(1525,9076798001593969737874),(1526,8412697195593711812805),(1527,8412697197792869286036),(1528,572025877991751711),(1529,563017030878871612),(1531,1139537714687090857),(1532,1148557009912447198),(1533,12618036865013211799574),(1534,1400633229484130312),(1535,1657393389127729200),(1536,1008921229187940551),(1537,1585335794821480477),(1538,3579091732646768836616),(1539,121509860581509),(1541,69827377766429),(1542,1121527164602982598),(1543,563009331210453014),(1544,563003281815871513),(1545,1603336998251765833),(1546,118210990350469),(1547,1711436585126076507),(1548,8117513257767505510534),(1549,9187518998432739565764),(1550,74357498236005667501834374),(1551,138555176222744),(1552,70125962606845551457730696),(1553,15436906723),(1554,7895909108658213396501),(1555,139103322169540),(1556,13154820243),(1557,70126147164360480325681288),(1558,139102650605721),(1559,1144052860663341242),(1560,8523395679379461947524),(1561,1720444885033402462),(1562,66498484090639526938181777),(1563,572017632325533727),(1564,117653515739159),(1565,139654017458350),(1566,1261048029516054535),(1567,2031679),(1568,1751958533391613983),(1570,1396185709312122905),(1571,170427658002457),(1572,1067478469435760772),(1573,6653437517734143567478510691319833),(1574,886463599641378489965073776712),(1576,70427677525886399153586324),(1577,421967749342159459622477478531062644752388),(1578,139654017433777),(1579,1585320400517718047),(1580,140202431144134),(1581,9408961004756541432034),(1582,1711436586065690677),(1583,1076486768202145926),(1584,1076488417469587590),(1585,68009825913684786888851607),(1586,92365487071319),(1587,905331838540906661),(1588,9445746393866841956505),(1589,4686036004056188289104),(1590,1400679964164792358),(1591,8597029514596345782420),(1592,1878069772278341692),(1593,8707908163813708087502),(1594,1134999471584419869),(1595,3579091739247999860758),(1596,6641530497904686121052),(1597,202317388062737),(1598,986396082614501511),(1599,59380138213393),(1600,74357424376962982666748038),(1602,1612345298024783945),(1603,1720444883556876350),(1604,495449291499372592),(1605,1049447026616762533),(1606,37782510954696409709248534),(1607,9408884439714182652111),(1608,9335178527112722612397),(1609,119860593524904),(1610,1585320400987488287),(1611,1121526065091354820),(1612,5132066198220934963634022787743912),(1613,99517077823622),(1614,1121527164602982497),(1615,1010273924621897149609019056194),(1616,14765670469),(1617,14765711556),(1618,140754200355017),(1619,125908847050953),(1620,708130115659372115451963482134),(1621,193520556802065),(1622,1603340847884836900),(1623,3579091739248268337174),(1624,563003285842878486),(1625,563003284903239740),(1626,1540278906820018201),(1627,9224480049372071608498),(1628,139652338819167),(1629,14765670533),(1630,16912449632),(1631,1261037034668236822),(1632,1135026966690889852),(1634,135254830145734),(1635,981897982155882520),(1636,572010484828905494),(1637,99516138307731),(1638,5050891988826462662457761843183748),(1639,120959769223301),(1640,1108007568822427783),(1641,9408884439714182586569),(1642,8560329692229227577479),(1643,1139547610292166804),(1644,1076419691079778384),(1645,8302025743298712903840),(1646,9445881514501254799550),(1647,1013429776953188487),(1648,932334193576419462),(1649,1860038328989499417),(1650,125908175888532),(1651,123709890871464),(1652,8560329699926145007752),(1653,1139548160517439645),(1654,1108007568553951367),(1655,1914069978505052168),(1656,11438305440068817567750),(1657,28412966764657727714304022),(1658,1711437685778587740),(1659,1116978477884252253),(1660,1108003719927685270),(1661,1148557008301531284),(1662,8523364121745671389212),(1663,139102650605716),(1664,124809670926537),(1665,1950181790396620825),(1666,10940022939),(1667,4612140935322240884789),(1668,136354543149262),(1669,1148544913002610895),(1670,1020094631340550533447124434950),(1671,1153058409308029000),(1673,140754200355045),(1674,138003609215111),(1675,130307430326444),(1676,4686036011753104908319),(1677,1396185707030241305),(1678,202315508604967),(1679,125909182554260),(1680,140204444549345),(1681,21475229727),(1682,495449290224156720),(1683,12986998773583530655793),(1684,563017030140936221),(1685,136904097587335),(1686,127008962322565),(1687,423355409080950803),(1688,3468267136524163956758),(1689,571990141582049302),(1690,628947897455209185317934907527),(1691,9335097462319832539309),(1692,1108003719927357575),(1693,47832782749727),(1694,175930249560093),(1695,125908511432852),(1696,125908846977172),(1697,14765236371),(1698,122060220457095),(1699,125907571474579),(1701,1153045214564819145),(1702,170982581944430),(1703,1153058410315161801),(1704,616563963369094323334083297414),(1705,122060220211335),(1706,14905446626656480772125),(1707,1031445275041407124),(1708,9187550532427432140998),(1709,8744801638765309755528),(1710,307041169708493862060008423452),(1711,15906668685),(1712,1139528916379541661),(1713,124809335308436),(1714,8560226112736668483719),(1715,193520556818509),(1716,175930383761439),(1717,756691059061342340),(1719,4612149944718371233828),(1720,30830043577577798159613956),(1722,136905774579814),(1723,1008926177124515936),(1724,74357129229031411410845828),(1725,8154384229017440518280),(1726,945868635180155013),(1727,9371959419221405409406),(1729,119687567288493311217205314),(1730,20871348255),(1731,32988704530454),(1732,120959769190533),(1733,990907379897245829),(1734,1396163717401845785),(1735,9076870068535266394247),(1736,1720444885033345086),(1737,1031448023216136340),(1738,37782953658532082238308398),(1739,68723637968918),(1740,572025878461734937),(1741,170427859329049),(1743,9482761497892474789984),(1744,227055661408287),(1745,1121523316177797284),(1746,4612235510914549719069),(1747,139103322169477),(1748,4706083583113257596556229586518148),(1749,262470492037476332793527484460),(1750,8296352310013454361379438493581316),(1751,1143998427991883804),(1752,1842030525804879918),(1753,2535563670948496279326199804018734),(1754,572013784035155993),(1755,120410617389204),(1756,33551491928950896100589612),(1757,1711436585125773371),(1758,14905541226990418763829),(1759,120960373203097),(1760,208915598770235),(1761,1121522214786859156),(1762,1783483730783207455),(1763,71637304308265030409142420),(1764,139103053660328),(1765,222108462866476),(1768,1139547610292166844),(1769,1711436585126035509),(1770,14765432979),(1771,8782530966338594059775779054698502),(1772,1819512527668027438),(1773,92369446740029),(1774,279256165802811417),(1775,1540278906820042759),(1776,8377269068685465818510895134269462),(1777,8264573738418889465881),(1778,16711360564),(1779,981897982155915292),(1780,77380587633858429484122274),(1781,702609372504858647),(1783,1387164214124494893),(1784,572025879266762781),(1785,8302016732800453058632),(1786,1720444884831682607),(1787,1031445274437165220),(1788,1477231810236194886),(1789,76775866388575340004229286),(1790,136345952182359),(1791,1148541614467727495),(1792,69827176546364),(1793,1117016417277452433),(1794,153937466564628),(1795,2150116177182228783602249391816713),(1798,633902075205685974649395609806),(1799,53332153073695),(1801,9408979025202096079020),(1802,37782658546666145734770756),(1803,1657385143259996197),(1804,463924093772226582),(1806,8302016732800721682577),(1807,21475344431),(1808,1148554259522642124),(1811,70126184003803232857030790),(1812,9187519001181518635156),(1813,13208440770560342548553),(1815,1564845),(1817,262474421489161483201370275844),(1818,1616862092127354942),(1821,21475328045),(1822,1720444883556876319),(1823,1121522762394681368),(1825,1261055726500126740),(1826,28412966733119335914717204),(1827,69822545502228),(1830,9298280545261885071561),(1831,8781695141206782714022),(1832,136345280520215),(1834,2213847999418284015624),(1835,810742502202318983),(1836,9445872513899338244253),(1837,11274715160),(1838,1400689310013571134),(1840,1044949476249731207),(1841,175926021627933),(1842,68009751991577410062631048),(1843,860291444757594268),(1844,1819630178432172085),(1845,423386195809214484),(1846,77380587539285585618550941),(1847,70125372315538792245166215),(1848,1720444883556818975),(1849,4686035978764534849556),(1850,572013783363788831),(1851,9445881507353221210272),(1852,1148554809681158351),(1855,136904097587398),(1856,11474446831480069406758),(1859,224857241894961),(1861,33551454927356013437829124),(1862,124809201172684),(1863,170434436784181),(1864,1139547611433074913),(1865,9445872501804106473676),(1866,12987192428367037726744),(1867,193528878342217),(1868,3579091732646768853012),(1869,3579060207449779937300),(1870,572025878327058461),(1872,262472608100405034158728986628),(1875,127008962584740),(1877,92364815409175),(1878,1067478468093321348),(1879,136345952116809),(1880,1139548711078707401),(1881,4685896366076104794132),(1882,345766600184131144211914600390511276654724),(1885,262463237855234218180017823750),(1886,279252317310844957),(1887,9076838540037728886919),(1888,1026935627428962436),(1890,572025879065829446),(1891,1139547610493542625),(1892,1441321209106374676),(1893,9445746397716005118153),(1894,1121524415823511704),(1895,6641530511650326749316),(1898,9408884439712907444390),(1900,38386973864503723826855958),(1901,633901773084934054531067977877),(1902,12080971801),(1903,70126147137333933349601433),(1904,9445872501804441936072),(1905,77380587633862830148174025),(1906,65894242622850078675615876),(1907,193520556679197),(1908,8264713358805847171145),(1909,53332488675359),(1912,1376319),(1913,222122824515644),(1914,9076811512392852299977),(1915,1612345298226176079),(1916,1153058410314932393),(1917,120959433679001),(1918,900773258164101192),(1919,123323420585954960468361245),(1920,871606505633623526136498110493),(1921,1031438677367398553),(1922,8781690632659889864870),(1923,77380587629360880324771927),(1924,1261055727976554521),(1925,15089733919008555704326),(1927,1031448572972048548),(1928,13134568224772870938629),(1929,9334863232799689334808),(1930,65894242622850079749456006),(1931,262463237855234218179547938820),(1934,423386197285609491),(1935,12618036868861837647879),(1936,6491064351629503745803994167164934),(1938,83573018345605),(1939,1116962533086240797),(1940,572013784035156041),(1941,1720444883154100286),(1942,562997785734127641),(1943,6247291675880199660605970904662022),(1944,153933305790469),(1945,56630687506439),(1946,123624508162562816590659590),(1947,4612240021110173220910),(1948,7464194160325460987491691713216556),(1951,1472735356159115308),(1953,1335320),(1955,270245118056062996),(1957,30830043577577799434821653),(1959,1441220604396478512),(1960,3800466180030908145686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2711031 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bcc6ec8dcb1c3d 0x3b2407e86a38d1a 0x1c2c35c86f1024e 0x30143b0806f00da) (w 0x238c50e84bf0a0a 0x73448c82cd0816 0x9ec13f803b0ff2 0x14068843b110a)) (q (w 0x8a4469891110d6 0x30433d41cd91e2 0x27c4471827b1552 0x7362b9827f039a) (w 0x2afc5258cb31589 0xadc4888005044e 0xeaa353c10b1962 0x32c457080050dee))) (q (q (w 0x8ec08582b7019a 0x7360e688848757 0x2afa0a6c4c10299 0x96237bc10b054a) (w 0x3a4448c82b703aa 0x181c06888850ae6 0x28ac01d823b039a 0x238c13f8b9883ab)) (q (w 0x28ac01d82b713e2 0x7340ea8a591232 0x2b8c5f741cd910a 0x9fc08d41d5893a) (w 0x128c5f78cf9110a 0x2c30381d50cf6 0x8a421e8be70012 0x18f20eac1cd086e)))) (q (q (q (w 0x246415b85971446 0x9ec01d80c10476 0x288e0e6848504fe 0x28f2515c5971751) (w 0x28c648c867b057a 0x7544718a231109 0x2bc57741d591fa 0x9fc0e787f91462)) (q (w 0x173c55b83f5110a 0x77c0ff8c3b13a6 0x151432385270b62 0x754294856b05b6) (w 0xf0411488d3007e 0x15cc44241d5839a 0x7560ea82db9552 0x1cac5a58dcb0199))) (q (q (w 0x168c2d0861d0e5e 0x8ec0028dd30c76 0x36c3fc43c1856e 0x2214256827f1036) (w 0x2882293c6330cf6 0x246425c881b01b6 0x29140ea81cd0a4e 0x13f44b541cd85b6)) (q (w 0x1c243b089e70782 0x1ae40cd8199128a 0x4ac58b86b10d6e 0xb8c0da81d700d6) (w 0x1a9c6c6827305d2 0x8ec48c83ab056e 0x1d7a0eac03b0182 0x3940768bc7114e))))) (q (q (q (q (w 0x248c28043ab8856 0x34421588a701f2 0x142447884bf090a 0xeac3fc82db1946) (w 0x260a1e0c1cd14ae 0x140448c87610de2 0x206c11d8b7d096a 0x2fc073803b19f2)) (q (w 0x23c41e0875f09ee 0xe0c25f84710a12 0x368c114886b0c0e 0x121421582db007e) (w 0x295c1d587f91946 0xb0c55c43c1839a 0x23c425a89190a02 0x12fc238850916fa))) (q (q (w 0x12142158cf90bda 0x149c07c8a388a4f 0x3d401d80f11036 0x3441d587f90782) (w 0xb6c0e68ca314ae 0x64c6cf43ab8c0e 0xb6c33b84fb039a 0x9ec53e803a8783)) (q (w 0x19dc48c82bd110a 0xf043fc83ab11c6 0xadc3d8452785b6 0x149c40d84ad1292) (w 0x19dc48c83c10ff2 0xeac47182db039a 0x15cc13d81d485b7 0x368c47e8911000a)))) (q (q (q (w 0x2b84090803f039a 0x23c411488d30216 0x22141d588e305b6 0x27e449441cd9442) (w 0xc8449e89390e4a 0x4ac5ef86af0d6a 0x42c0028ae11962 0x49c49f8cf083ab)) (q (w 0x143958ac50dae 0x1b40858ae10476 0x7d4371864c8453 0x1c0412b8b910616) (w 0x24f44fe8945135e 0xb6e15b86f50df6 0x31741e0c7fd0c75 0x24e45c8847d0dc6))) (q (q (w 0x1abc0fa84c7128a 0x2c5c55f89310d62 0x35c402380530256 0xba417182db04e6) (w 0x42c00282b7144a 0xb6e06e80d50476 0x22c65a8c1311a1 0x1d9c49c818703ae)) (q (w 0x131c26087d30e56 0x1abc0cb81f5044e 0x24c40c88ef30d62 0xa0c0958b17157e) (w 0x6d46b8804700a6 0x37406a810b000a 0xb8c17482db121a 0x2d343c34047944a)))))) (q (q (q (q (q (w 0x2ad44688427149e 0x1b8c021804900da 0xc2c77981f50d1a 0x26bc38082570256) (w 0x1bec49e89fd0d6e 0x1402382730dea 0x35411d810b0ae6 0x36c40c890d01ba)) (q (w 0x934166854b05b6 0x289417182e90242 0x2744f18d8c808f 0x126090824d059a) (w 0x325426a83d11ab9 0x20dc77584cb154e 0x363437d8a89135e 0x14023804905fe))) (q (q (w 0x36c2a582db121a 0x11e090824d059a 0x48412682cd106d 0x42c09386af1b42) (w 0x27615b81448093 0x49c35889fd0092 0x365a023c10b008e 0xaf4350404985c6)) (q (w 0x9ec01d41878922 0x115216dc04703eb 0x294208ac1150692 0x149e16d82b70e16) (w 0x18f42f184fd089d 0xd043f685971636 0x22c1cc83970666 0x102c20787e70f7e)))) (q (q (q (w 0x4dc1cb45a187f2 0x1b5e1ca84f30d4f 0x293c1b0807f0386 0x1ebc2d08e948f63) (w 0xadc29387470ec2 0x149e2b9827b0076 0xc922d0c04b0fb1 0x1f4e67f875d01e2)) (q (w 0x9c42d98a6916c5 0xd9c07c84f30fb2 0x1f5c3e988a71a72 0xeac17685a1056a) (w 0x3043f4842b0a9e 0xeae01d823b0c0e 0x1f642d0c2b70d15 0x25dc07c888a8d17))) (q (q (w 0xbac55080d11b0e 0x10ac15b84fb0476 0x19ec34587d90296 0x307c27d87e90cda) (w 0xec2b9827f0756 0xeac60f852704f6 0xeae13f827b0ae6 0x25c42b085b30e3d)) (q (w 0x2a4452187a3036a 0x167426945278c36 0x2e4c31c8bbb062a 0x2f4c3d787bd0e66) (w 0x8ec002854b084a 0xc5615b82ed0c36 0x1bf43c8844d16ed 0x31e43d787a30a46))))) (q (q (q (q (w 0x12142568a910a4e 0x186c11d83150882 0xadc1768e7301a2 0x127466343158076) (w 0x10ac57189f112a6 0x39cc06883150fd2 0x271c0e682b705da 0x1fac30b86770cea)) (q (w 0x9ec3f8803b0756 0xc562b9860704fe 0x374a1d5c8cd112d 0xbb4739444d9342) (w 0x19745348b7689a7 0x116c23084bf01f2 0x1e462d9873385da 0x92631482490fb5))) (q (q (w 0x181c1ae879109e5 0x1e465168cf48c53 0xa0244bc1190649 0x12ac52c8d131db6) (w 0x1f7a491c677178a 0x170c66e4929862a 0x24fe18a8ef09263 0x29624a4c31510ed)) (q (w 0x3b84290496b826a 0x70418149d38956 0x2f144b589d293c7 0x30c24b5c6771a26) (w 0x5f401b4897912e 0x15ac68985451b3e 0x165424288790a52 0x186c62e863b1726)))) (q (q (q (w 0x271c13e803b056e 0x95c6fa8f4a806f 0x1bc44b88b77151a 0xdc3d787a30dfa) (w 0x8ec15b8e7301a2 0x152c30d827d0076 0x25244b589c7000a 0xde18a8929127e)) (q (w 0x163a4fcc5971535 0x95c12c822b009e 0xc0c4808a8304e2 0x1438586fd0de2) (w 0x2a62181c2b70476 0x14742908b8109ca 0x2284687458f8302 0x374c242858f0f86))) (q (q (w 0x187c181878f0f5e 0x21f443c859713f2 0x19d413e803b1a26 0x25ac4e38037039a) (w 0x24a44a48315127e 0x3944538316806f 0x27c46518cbb025e 0x9f4048412f8856)) (q (w 0x39e419985290ae2 0xc0e0f1824a8123 0x28cc13e85ab1cad 0x39e464b8da314e2) (w 0x163e30385290ad6 0xcf444b81171861 0xe8c66645ab8cc6 0x3e467c48978e6e))))))) (q (q (q (q (q (q (w 0x140c6638b8b1143 0x10ac24284a3096a 0x195426882fb03ca 0x1f7401b84fb0c0e) (w 0xa020f2c7d90856 0x10b46db47dd849a 0x2b242978a7a927f 0xea297c9450b2e)) (q (w 0xc0c39b49499996 0x25ae5038b328607 0x27e63038b4918b5 0xbac089874d1bc9) (w 0x5ce30d81729447 0x1d32077c0ef0075 0x34ec4104a2585d6 0x383a516c23b056e))) (q (q (w 0xc544104a318816 0x13cc07c8ab29487 0x3cbc6e94a4588c2 0x25144fe823b000a) (w 0x292e15b83050e06 0x444525849101c1 0x2a8434a80290172 0x1d3411d82b705d6)) (q (w 0xdc52182eb0076 0x2e618a87df04fa 0x84a070cb4510e1 0x44662c84ed19a2) (w 0x16aa34ac31510f1 0x15ac64e8d13133e 0x16ae7a180370d2a 0x6b419c80110605)))) (q (q (q (w 0x24419e858f13f2 0xc54303827d133e 0xdc64e856b0a52 0x235c5698f068123) (w 0xc542d5809111f6 0x331a048c6550172 0x7c42b1824508e6 0xa0469b82d11bd2)) (q (w 0x39e431286710b8a 0x1fdc294856b193a 0xdc18a80910fda 0x2082048c0b91e86) (w 0xc54439840b0402 0x16cc01b8091039a 0x80464e88788403 0x243a100c037062a))) (q (q (w 0xc0e2b5852904fa 0x19ea239cc991981 0x88c1f6847314fe 0x181c2948c9d1a26) (w 0x2e401b84fb062a 0x24a413e88790ae2 0x80618a80910402 0xe8c1998c9914e1)) (q (w 0x24a418a860704fa 0x1a542b585290402 0x7a412587da8447 0xea431385cf085a) (w 0x73405c827d0a6a 0xdc64e89290122 0x15ac1118a330022 0x8041d486950a52))))) (q (q (q (q (w 0x4ba111c607062a 0x2447a183030c8e 0xdc64e82010752 0x24a41118d13062a) (w 0x1a54689867b0d2a 0x24601b84fb0122 0x80618a80b91105 0x892111c1c515b5)) (q (w 0x2bc0e043038ce2 0x256c3808309044e 0x12fc1f283f305da 0x33e473f81cd01f2) (w 0x2fb401983631a16 0x2be45f380390946 0x181c2158a57025e 0x24429683151e86))) (q (q (w 0x1cec19240338402 0x10ac076803981ca 0x5ec43a40338066 0x24418a852d025f) (w 0x202a019c0330402 0x46c67c42018972 0x128c004800f08e7 0x13dc57c89f117ce)) (q (w 0x10ac303828104ca 0x2e43fb817b0fd2 0xcc18a80910a5a 0x1fa40f281cc8a6b) (w 0x244296817b0816 0xdc05c87f7062a 0x331a0f2c0330fce 0x19c42b181890222)))) (q (q (q (w 0x14d40f2854f0c4a 0xcc3fb817b0fd2 0x14b405c83150c0e 0x10641cc40338122) (w 0x541f387788223 0x293c2fe832d1c52 0x1eec77d80eb127e 0xcc2b880370972)) (q (w 0x2ecc3ca41e59252 0x1c0402789710d1a 0x3340cd819901ae 0x3af425d8305149a) (w 0x794400804f856a 0xbb418a800510fa 0x8ec6528671039a 0xcc494827d0076))) (q (q (w 0x73401b84c90122 0xde0198ca50ce2 0x24a401b813310e9 0xc544418033062a) (w 0x6408d40338172 0x2bb45398d01088a 0x181c438842b01c2 0xde2b880330242)) (q (w 0x494048c10b1871 0x16cc61987bd0d72 0xe5c035805909e6 0x110419280d106c2) (w 0x12fc284850d1baa 0x7044d240b992fa 0x796048813385da 0x6d402c8397083a)))))) (q (q (q (q (q (w 0x50c0f485cf09e6 0x1c7a18ac3610022 0x12ee30d86af12e2 0x110424180f30629) (w 0x542ee849d0bee 0xdc05c89c506c2 0x1c469081cd04f6 0x15c46528607178a)) (q (w 0x6205cc0330076 0x2e41928dd5093a 0x2e601d897d138a 0x1ed44a28cf510f1) (w 0xfdc05181c6862b 0xaf470040a389e6 0x186c18a871e8a6b 0x142405185b3062b))) (q (q (w 0xc940478dd5090a 0x329413d80330242 0x7345e288a500e2 0x15c420883971a42) (w 0x121418a40a386b2 0x205418a458f8b66 0x7c446d880b0516 0x264092820b0216)) (q (w 0x344133826501e6 0x171c25d858f0882 0x16411a84f30b66 0xe5c03580a31086) (w 0x2e41e7841106b2 0x144e2897d0b5a 0x2f1445280710066 0x15c469081cd001a)))) (q (q (q (w 0xde01d827b006e 0x25ac71480f50635 0x10bc2fe85710c0e 0x104466f8f148133) (w 0xd6400740a3882e 0x26418d881f0952 0x10b421780a312d6 0x181c00680370bfa)) (q (w 0xde2b8803b04f6 0x2664e38b5d11c1 0x2640e086430615 0x1ac0188269054a) (w 0x12d419883bd0732 0x6ac1a08359001e 0x9ec019831b103e 0x17f430084850ae2))) (q (q (w 0x10e4217842b085a 0xe52018c00d086e 0x3b9204cc361140e 0x26401840b9801e) (w 0x181c2b885fd086e 0x110c00689ec8063 0x8d600683188417 0xc6601981210239)) (q (w 0x8d400c84771996 0xd741b0820b065a 0x82e018897d06b2 0x140c4d285d316c5) (w 0x1bf45c581b50f7a 0xfc452281cd09e6 0x208400c82eb16da 0x2e8407c84bf08e2))))) (q (q (q (q (w 0x15c413d887501c2 0x30a419684850c0e 0xcc617688408637 0xc6221ccddb1105) (w 0x17043a243198892 0x24c0ef8c6688ef 0x25dc2798161038e 0x11dc0e686710b86)) (q (w 0xc64067847f0032 0x3a419685590636 0x9ec01980111852 0xc42428571194a) (w 0x3bac41040cf8416 0x9ec18cc48502c3 0x34e4424431b8076 0x329413d832510ea))) (q (q (w 0x11de4be86070ae2 0x11c427986a719d1 0x3845d08d3900ae 0x25f413d88750e72) (w 0xc418d85710c0e 0xec01b80cf0416 0xdc01d827b10ee 0x15c03186d68063)) (q (w 0x33e19a81f680c7 0x157a0fbc0051e01 0x111c2fe842d026e 0x19c463a41378882) (w 0x17043b081cd0a0e 0xcc70286af0d72 0x1ef43658ca88417 0x1c0432e85031236)))) (q (q (q (w 0x211c4ad85b31716 0x12fc41084f3039a 0x2e8469c847701f2 0x82c43a842b01c2) (w 0x4dc06880f31002 0x3754652827b07f2 0x82a18dc5710c0e 0x1f0c4008875081e)) (q (w 0x34407980e104f6 0x210c1cb8e2900ae 0x15c4652827b0636 0xc7440f40e18ab2) (w 0x9ec0678dd501c2 0x3841b0823481c3 0xdc0188dd5019e 0x2082018c03b04f6))) (q (q (w 0x21cc43a80379462 0x9ec5b9842b10ee 0x25e2067cdd5064a 0x21d442387a50216) (w 0xcc212842b10ee 0x792070c1cd04f6 0x34e402c805f015e 0x1d0c2e78569036a)) (q (w 0xe8c4b1863103d2 0xeec1e28603073e 0x10fc1318265067e 0xcc0e680e117ce) (w 0x15ac067800904f6 0x2cfc43c40598c0e 0x21dc105c88310e6 0x3cc19f85630637)))))))) (q (q (q (q (q (q (q (w 0x9ec5f3843f04ca 0x1642b580cf0012 0xb3c164822288ef 0x522111c0131596) (w 0x5bc1348c8b03c6 0x111c19f83c50446 0x5260048dd501e6 0x524097c12f0415)) (q (w 0x1804216842b0ab2 0x33c13d805908ee 0x198c3c640598ad6 0x328c2b48149867e) (w 0x181c2158e7f1a72 0x185402c420b8012 0x1854325831a80b3 0x10fc079833f0786))) (q (q (w 0x1642fb85fd17ce 0x33c004827b0ad6 0x4be13d812e80b3 0x2b846588dab0149) (w 0x21cc44187c30092 0x2bc085800510fa 0x9a40d781fb03e6 0x71402f8acb014b)) (q (w 0xf142b28a07075e 0x4dc30085fd067e 0x4bc0798be7088e 0xcc2ac887502f6) (w 0x33c004801304f6 0x13ca09bc0590c0e 0x39fc69c8ca30292 0x2430381370856)))) (q (q (q (w 0x4de02c8aa9019e 0x1f6c2a2863f0cf5 0x110413182670cc2 0x371a0a4c5291552) (w 0x368a0fdc6010876 0x1942111c44704ce 0x7c433d82cb03f6 0x10ec19c82070e6e)) (q (w 0x5242fc86010446 0x14a46068ab7038a 0x181c02c8aa9026e 0x88a02cc0cf0026) (w 0x171433d41378d06 0x158409780a51596 0x18400986071552 0xebc2fe806700b6))) (q (q (w 0x10ec00a83c50776 0x21d40bd80090c02 0xd94216813710ee 0x9ec02c80cf06ce) (w 0x13c44a840138066 0x4c2ab861501c2 0x1641b2842d06ce 0x4bc43b4013819e)) (q (w 0x4c22380f3014b 0xd9413d842d026e 0x4e067805906ce 0x1641b3827b0149) (w 0x4c22080f3019e 0x15ac0a48560814b 0x19c00980a50a52 0x4e30380cf00b2))))) (q (q (q (q (w 0x77c22082671139 0x19c3418539085a 0x375429481ab06ca 0x15ac7638223001a) (w 0x98c4d5889c80b3 0x202a052c44104ce 0x4ca067c61b0a6a 0x33e3cd80cf0216)) (q (w 0x8cc067817f03c9 0x294300843b040e 0xf9c2d981b50a36 0x2adc69a83a91d7e) (w 0x73402c85dd181a 0x281c7638d21138e 0x6ac1118339165a 0xcc30385290ad6))) (q (q (w 0x3413d84fb1baa 0x1c2c4f140598026 0xa9438f82ed0f7a 0x77c05781af04d2) (w 0x15846fd85b318aa 0x281c2ee806100ce 0x240e686070c2a 0xe7c1dd83c51c1a)) (q (w 0x24fc30085fd067e 0x3cc0f68be7088e 0x271c0e6861b00b2 0x9ec01981211246) (w 0x186004801309f6 0x2002033c36709e5 0xbb43de870b1a7a 0x21e2070cbbb014b)))) (q (q (q (w 0xaf4182870318e2 0x4be40082ed0c36 0x48449189c700b2 0x4c27d827b0066) (w 0xec0188061039a 0x4ce20d818280c3 0x25145f986811b29 0x124380870312b6)) (q (w 0xbb430d8005060a 0xf3c1528acb041a 0x9ec019810b025e 0x21d427d89c7001a) (w 0x9a405c81cd04f6 0x1804216842b037a 0xc945b980f515fa 0x248c02c8dd500c2))) (q (q (w 0x4c13d80330242 0x1642030c03b0062 0x164009839f15d6 0x4de2748382825f) (w 0x16409b827b10e9 0x4ca0a4c013001a 0x1c5c223801501e6 0x48428c851d1d82)) (q (w 0x4bc33a80590066 0x4ce0098dd5064a 0x246c0ee817f0871 0x338c57287010f86) (w 0x9ec439882105d6 0x42c0068059026e 0x1f9425f80330292 0x4cc0098dd5064a)))))) (q (q (q (q (q (w 0x9ec01981211246 0x6f45f641338026 0x2dcc07a842d088e 0x4c030812f0266) (w 0x4e01d803100b2 0x21e4423859717e5 0x18615e880a80b3 0x1fea02cc43900b1)) (q (w 0x162097c2bd161e 0x19d402cc1cd0c36 0x12ac25684fb138e 0x7a4617413384f6) (w 0x2d241238b310fb6 0x15ac2948607064a 0xcc11980ce8293 0x14a46c785b3140e))) (q (q (w 0x792067c6070ad6 0x6a42a28209015a 0x14e41fa81b5019e 0x52475f8d8f140e) (w 0x29c421b868315c6 0x4cc294856b067a 0x19d42898515039a 0x127413d80330c0e)) (q (w 0x12ac4e384ad0952 0xc540e640ad89f6 0x13ec4e385b30b86 0x2840c140cf9a26) (w 0x271a099c51f07ee 0x16668984fb00b2 0xa7c2fb8ebf05f9 0x1643f289310cca)))) (q (q (q (w 0x16624280cf0c0e 0x14fc14f85fb0941 0x181c57589310cca 0x3d413d80cf1552) (w 0x33e68984f7064a 0x294581812f00c1 0x271c13d80cf039a 0x3840e6406189f6)) (q (w 0x16403084bf09d6 0x12b4254827b090a 0x2b427d84ab138e 0x18600a817080b3) (w 0x13dc0308b9d00b1 0x12a424e80ad1a26 0x211c0e08af280b3 0x15c5f3803501a2))) (q (q (w 0xfcc0c2811b0012 0x342c73f80f907ca 0x184215836319f2 0x5ec25184b510ea) (w 0x48430384f70636 0xd613d803300b2 0x151421b8261196d 0x181c3208647192e)) (q (w 0x61a052c56b0a52 0x21cc44188011de2 0xd468980a510ee 0xc4009827b00b2) (w 0x39e434140358076 0x15ac6898a710cf6 0x58443b40a58a52 0x18421b8d0b10ea))))) (q (q (q (q (w 0x9ec052848509ee 0x12e425284b70cf6 0x162441040ad80b2 0x110c43a842510ee) (w 0x9ec01980ad14ae 0x2b6242805901e6 0x2b40c4831910e9 0x12dc05284f700c2)) (q (w 0x9ec02c84b9094a 0x25442fd8c50815b 0x2b443b40cf8cca 0xcc2056c05904f6) (w 0xcc43a88770216 0x33e47928be681c3 0x2b40e680e10856 0x12dc05284f700c2))) (q (q (w 0xd425c80f3094a 0x181c009848500b2 0xec13d80330242 0x6403040138062) (w 0xd63118a808063 0x9c202cc1030255 0xbb42f585e31a9a 0x2fcc1a183c080c3)) (q (w 0x17943568ce3128a 0x33438087031e6a 0x1415e8001060a 0x30f479040018216) (w 0x29600287030d62 0x19a056cadd1041 0x15cc3bc831d0386 0x386079803a80cf)))) (q (q (q (w 0x7da05cc0150171 0x1d8435b870910fa 0x122465740f38d72 0x302c405412f8982) (w 0x17140e6414991c2 0x16cc145859303e2 0x193c238803082c3 0x5c631286710ac6)) (q (w 0x34920c2c2b51bb9 0x312a0c3c20f0436 0x395c0e341898766 0xfb42e38ab70396) (w 0x32da0d4c013049a 0x2f320d7c42d0c4e 0x92c0d78c730b4e 0x6f62178248835f))) (q (q (w 0x2764795871d0311 0x1ef43718aa30a0a 0x8ac39289af0e02 0x24f437e82a70566) (w 0x293456c86f90df6 0x102c11d8005151a 0xa9c489418985da 0x37bc5a18305038b)) (q (w 0x24f44fe86b70e02 0x21920e3c6f50df6 0x72e0378b0915aa 0x2ddc5ad81071ae1) (w 0x72e06e81ca83bb 0x71e0c381c703b9 0x1e342798571067d 0x197469c83670b66))))))) (q (q (q (q (q (q (w 0x328c65d84bf062e 0x34303842b143a 0x3ab425341dd839a 0x22c3d881c303ae) (w 0x79625c8ccf149e 0x15cc0f281891189 0x236c11788750f9a 0x1bf411387bd03ba)) (q (w 0xbb45238ad9054a 0x152c33881cd149a 0x4c12682cd0476 0x13ec29680330242) (w 0x2aa20f2c4b90eba 0x93401981211d9a 0x7960f281f78026 0xbb455081870389))) (q (q (w 0x71646d88c51c8e 0x152c2238ca301a2 0x48412682cd0476 0x19c40e680130066) (w 0xd9c10541fb83ee 0x17e44fb80d1038a 0xcfc624882719d6 0x152c192804303f6)) (q (w 0x48412682cd0476 0x1d7427d80130066 0x7dc33881cd0972 0x21d20e2c52d03ca) (w 0x32ec2fe842b1aa2 0x4c12682cd0012 0x35c20fdc0330242 0x33455080fd01ba)))) (q (q (q (w 0x83411d800505da 0x71402182a505aa 0x4c2a581fb064a 0x12e43ae800d0066) (w 0x6d40fb8671039a 0x87c6d441c583ca 0xd841cb84f31876 0x333c140832500fe)) (q (w 0x7940da81c50ae2 0x4c12680330242 0x7dc33884b90eba 0x12d401841c58a5a) (w 0x2e2c39341e58946 0x40c26882fb03f7 0x612103c40b1042 0x622104c80b05da))) (q (q (w 0x8ec00281cb038e 0x1744537418985da 0x1d9456c83950a46 0x256c0da81cf176a) (w 0x18a414084bf0b66 0x15c45d0873301f2 0x6244048b8319fa 0x152c17681851026)) (q (w 0x824215823b0c0e 0x7140fb8671039a 0x4c090824d059a 0x1bf468d41898066) (w 0x77441681c58f7a 0x614406875d0972 0x19c44cb81cd05da 0x14b40c481f70cee))))) (q (q (q (q (w 0x4c12680330242 0x71e1f586828313 0xe046968ca30f26 0x15ac55e828103ca) (w 0x265c472842b0a52 0xcc09081f70cee 0x7760068013049a 0xcc17681850025)) (q (w 0x229c07c89408413 0x203c67f87d301a2 0xb3446b842b0412 0xcc0908013049a) (w 0x7dc33881cd05da 0x1cb46748bcc8413 0xccc53f83870352 0x4c12682cd1d4e))) (q (q (w 0x15ac29480330242 0x440d741a997ee 0x17742e7836903d2 0x6f43b141af8a52) (w 0x171c6fd81f10386 0x9341668607035e 0x3401981210026 0x34b45fb856b0a52)) (q (w 0x71c65141a98352 0x2af41c081e5064a 0xa0469681a90856 0x824294856b193a) (w 0x4840ee81f70ce2 0x34009824d0066 0xccc4db41898312 0x93414085290312)))) (q (q (q (w 0x6a601981210026 0x6a41978d5b192d 0xcc0908281070e 0x6a62b88013049a) (w 0x52408584c9125d 0x20b445f874a8293 0x93401989c711aa 0x9b20d7c1890026)) (q (w 0x11c470882b117e 0x30c49f8091035e 0x30740da866118b2 0x9346ac85650bba) (w 0x62401980130476 0x4465285710c0e 0x268431e41bd886a 0x71e45f85971306))) (q (q (w 0x93447088d71016 0x23940e3880c83bb 0x12140ee82db138e 0xa840618483127e) (w 0x316c32f86610cc6 0x93409082810cf6 0x62401980130476 0x39c49f41c7886a)) (q (w 0x6f41ae81c683ef 0x6465285710352 0x77416d81ae837b 0xcc009823b038f) (w 0x10fc41184850312 0x8d40078335085a 0x6f40d4835d06c2 0x484009824d0502)))))) (q (q (q (q (q (w 0x73c52d42098066 0xa0410485650386 0x9340198121037a 0x6f62b886070026) (w 0x32940de8cd30cf5 0xa020dec5710312 0xf942798397039e 0x4c126812107e2)) (q (w 0xd7422d85710066 0x34e431442098c0e 0x328c65d80bf062e 0x316423881cd13e2) (w 0x26f422d82091d1a 0x15c4009860706ba 0x8da105c5fd032a 0x12940e3420f8caa))) (q (q (w 0xcc009823b090a 0x14dc46b41c78312 0xb6c29b88e48447 0x96c376876b0446) (w 0x65c0e3844101a2 0x1a461080a903ae 0xa040e1807f072e 0x15c429185fd0476)) (q (w 0xc7c1b081a90416 0x3a34019812118fa 0x1a60de8013049a 0x20342cb844d1305) (w 0x2a60ee82db11ca 0xcc090811d00d1 0x2a2034c1bd0416 0x62401980130476)))) (q (q (q (w 0x11c248880a8153 0x7dc0d7c1af0152 0x71c21f8cbb062e 0x93401981210502) (w 0x65474680690026 0x6a40de820b0bfa 0x1f3415b830680d3 0x4c019804711ae)) (q (w 0x1f3c117804c838f 0x71c46a88e911ca 0x80c1f2866f05c2 0x170c27981cf072e) (w 0x2dc24282810cf6 0x4842a583a7149e 0x6240198013049a 0x15c430381950bee))) (q (q (w 0xd640d4820b194a 0x6f42fe882300d2 0x19ec0e18ed4809b 0xcc090804d0502) (w 0x32940c48013049a 0x13603483590ae2 0x6a410581af0501 0x6f402680330242)) (q (w 0xa02026c013049a 0x1344e388e1008e 0xcc09081bd0416 0x1360c48013049a) (w 0xd74034c04711c1 0xcc009843f172a 0x1341968189138e 0x2dc2158068816f))))) (q (q (q (q (w 0x6244e380130066 0x2de33181cc80d3 0xcc09080690501 0x306a034c013049a) (w 0x6561968ca3077a 0x6be0f081cf0a75 0x30c0a486610399 0x10bc4a980d101ce)) (q (w 0x2242b282350682 0x32940c48033039e 0x6bc19680990ef2 0x2663038571009a) (w 0xadc11785970bb5 0xfe420c80470f9a 0x6bc19680990732 0xcc00987790b66))) (q (q (w 0x266034804d0ae2 0x10fc24284b70151 0x6a4054c32d032a 0x30e2fe8069009a) (w 0x6bc04c804711ad 0x6a400980330186 0x35345bb4047809a 0x22c08840998c36)) (q (w 0x25144c989e88187 0x1c0c30e840113fa 0x8bc0c88aaf0bb6 0xadc47480050b2e) (w 0x316c0e641118026 0xba408882ed0b66 0x30c3e780cd0092 0x4c11d832d056e)))) (q (q (q (w 0x1a402683af0ae2 0x235408581a911ca 0x1340d78033008e 0x11c2fe80a8808f) (w 0xa04034804d0352 0xcc009824d0242 0x13cc75a85ce808f 0x70c03f83a9117a)) (q (w 0x226c52787b106c2 0x25145c9404d895a 0x223442286f5101e 0x39cc40580d1188a) (w 0x61415b824d009a 0x15c469081cd05da 0x4c0c4804700e2 0xcc09082810066))) (q (q (w 0xc2026c013049a 0x2bb40ca842b0412 0xc2023c04d008e 0xa4c514404d882e) (w 0x41c00f80070d76 0x287c0ac810301fa 0x1adc361812d024e 0x260c16184910dde)) (q (w 0x4c06d823b000a 0x1a0c5f640698066 0x2874631849d0952 0x11c3038cc5147e) (w 0x2a62158ae3001a 0x10fc19c8b93105d 0xc40e684a91a36 0x2b8c05484e309d2))))))))) (q (q (q (q (q (q (q (q (w 0x30e00980330856 0x1ebc06188db1be1 0x260c373893d0de2 0x4c16180330476) (w 0x7347668d208187 0x4c12681210186 0xb0c39e40c38066 0x271c4c189fd0e06)) (q (w 0xcc009823b0312 0x30e0c489c70186 0x34ac2f680c905ad 0x327468986610cc6) (w 0x10ac0c48529067a 0x4c5d28a388193 0x30c019818900d2 0x2f9c073806680d3))) (q (q (w 0x2d92033c42b008e 0x181c005800908e6 0x30e21580330242 0x19c68d80b71551) (w 0x1abc441893d0ae6 0x229c41b80f9024e 0xe0c06880e70ea6 0x11c433801317ce)) (q (w 0x30c21580330312 0x344c064867a80cf 0x206427d818900ce 0x12dc00c40678312) (w 0x2de19283eb1a86 0x379c63983c71945 0x2dc00d83eb0d06 0x10ac6968abd001a)))) (q (q (q (w 0x6e1c0856b0a52 0x4c12681210502 0x2a7a064c0690066 0x2082088c12b01aa) (w 0x341c2428a190ae6 0x102c00680130b2e 0xbac0e6882f1186 0x526033804705da)) (q (w 0x30c31e8597101d 0x25144f88be7090a 0x2f24550870301a2 0xadc064842b0292) (w 0x1a403380470476 0x21b40e640678026 0x2a425f84e90ff6 0x134a064c0130066))) (q (q (w 0x13a406881cd056e 0x32425680a913e2 0x2a60c489c70026 0x2f9c0688f471059) (w 0x203415b842b0186 0x271c023823b0152 0x2da054c0130312 0x10ac061801b1162)) (q (w 0x39e42b585290c0e 0x6e40688530152 0x350c1408381062d 0x149c24280c31946) (w 0x203415b801b039a 0x934090860710a6 0x6244e380330476 0x2a42b585290026))))) (q (q (q (q (w 0x3246968a1a8037 0xadc2938485165a 0x15ac69081cd0a52 0xa0430380130476) (w 0x19c4e380a90036 0x4c12680330242 0x20aa00dc0690312 0xcc0098091144a)) (q (w 0x6e00d818911c2 0x18e4033c9a10289 0x1abc0298a2680d3 0x41c036812b0d26) (w 0x177c10a86e08153 0x1e244c9887f0bae 0x1bd437c89fd128a 0x2a7c09540b78b2e))) (q (q (w 0x72c11481d48187 0x3260858cb10476 0x6c01982db10f9 0x2a8c51587568293) (w 0x3220cac48d0642 0x6c009854b0292 0x32601981950816 0x35c20a4c2b70025)) (q (w 0x1bf435c82731686 0x2e4403487af01aa 0x152c2c581db0292 0x42c0c4823b000a) (w 0x656019801b0026 0x1bd405b83751591 0x1a1434686d319e2 0x14095812700da)))) (q (q (q (w 0x6a611d81cb0b2e 0xc842f1861d05e9 0x251456489931636 0x1435886af13fa) (w 0x3540d441af8b2e 0x6a608581af024e 0x24f413982171225 0x3544a081270d5e)) (q (w 0xeaa001c23b0006 0x2a423e8c1307fa 0x184c6b883491bbe 0x36341398311042e) (w 0x1d9c4a2893d1272 0x42c00286b10d5e 0x2a611d81cb0b2e 0x1bd405b8767163d))) (q (q (w 0x1a1434686d319e2 0x4ac093806d04aa 0xb0415780030152 0x72c06481950352) (w 0x42c11d80050a96 0x165c00980330036 0x2a617680cc8007 0x8ec69081cd056e)) (q (w 0xcc00d810b0026 0xb6c00d40b78ae6 0x2dc0198047118e 0x11c00188730006) (w 0x93476e80328007 0xfb444b40c98026 0x92c0ef8ab71bf6 0x62400481ad03c6)))))) (q (q (q (q (q (w 0x2d240088013049a 0x6c22480470ad6 0x231a0d4c6070a52 0x11c43980b705b6) (w 0xca05bc0330036 0x2b120d6c01b05b6 0x4ac0938aa3091a 0x9cc37d86b7135e)) (q (w 0x21f464e81a9036a 0x1465881ad10f2 0xc08580130476 0x6a6019801b016e) (w 0x5140b082c10db1 0x1ac435789fd12e2 0x2cec3698685024e 0x15840218a0719e2))) (q (q (w 0x9cc0da82171aa2 0x14303854b1b1a 0x112402380130476 0x15cc019801b0216) (w 0x65c44c40478a52 0x52436d8a7903e6 0x4ac093806d01aa 0x1bd437d89fd0d6e)) (q (w 0x62411d8005008e 0x6c05b800d0216 0xc06485730066 0x1a2023c5290026) (w 0x162c0ca814901ba 0x52601980130b0a 0x8ec69080a90399 0xcc00d810b0026)))) (q (q (q (w 0x11c47282b70ae6 0x4c0d480c90292 0x2982001c0b70006 0x34cc62280990ba2) (w 0x4e30d810b056e 0xcc00d82db1105 0xe0c48003138e 0x217c4e98165141d)) (q (w 0x13ec461874d138e 0x230c16f401b8cea 0x6c40480db056a 0x1f9c13d810b0076) (w 0x34842be857904fe 0x19a42de866a8037 0xce27486750c0a 0x271c45482951c25))) (q (q (w 0x9fc3f381030e9a 0xb840fa8e2f1052 0x6c46284e90066 0x15e433a860509f6) (w 0x232200dcd210afa 0x6c46980031066 0x25cc5c9404783ea 0x38fa054c8b50133)) (q (w 0xbb445f88111bba 0x1c401d80031066 0x26d40c840b784f6 0x22c3fc87d51306) (w 0x6ca064c2bd011a 0xaf41cc831f1592 0x276c18088388293 0x14343ea8617045e))))) (q (q (q (q (w 0x8ec0648149083a 0x15f42cb827b0076 0x1e8445e8d7e8293 0x9ec01d823b0192) (w 0x2dc40d814911fa 0x1c4023857d0036 0x32604c8bba816f 0x1bc43b48a3b04b1)) (q (w 0x39920a4c7af0f52 0x75c3ea805f083a 0x58603f8227045e 0x17642ef83b11b71) (w 0x1bc414e852e8313 0x5840c4878f0f0a 0x317431e8dc10c3a 0x6642568a4f0292))) (q (q (w 0x3244838d6f032e 0x15f400280030b2e 0x37da064c2b70476 0x39346a78509007e) (w 0x1c40fa80c911fa 0x58605b801b097e 0x39cc47980d11b25 0x3240b0883305da)) (q (w 0x6c00181f5056e 0x2de05b8071097e 0x2324064c83303e9 0x6c05b88d30006) (w 0x9fc3f340b780e2 0x1bf468d882882c3 0xec176865d0f7a 0x16d413f827b0fce)))) (q (q (q (w 0x6c00188c911a6 0x329c7714189897e 0x31120d4c4ab032b 0x6a20d6c2ed1cba) (w 0x15f430b85ef0be6 0x2de05b86770312 0x62649e8701031d 0x37cc46287cb188a)) (q (w 0x12ac0ae8519143a 0xec02389c70cee 0x212c05b84fb04f6 0x11e0b0801b11a6) (w 0x32600180c91c7d 0x9fc6a58ecb198d 0x271c33b84ab02ba 0x11c05b84fb0192))) (q (q (w 0x5862928be48193 0x6c064827f0ff1 0x35fc24e87168193 0x6c023857d0732) (w 0xec430e84948353 0x1bac2ef8be518ba 0x75c13d82270076 0x1eac2aa8ef7036a)) (q (w 0x1dac3858a090f0a 0x2eac3b787650ece 0x27320d7c5250b2e 0xd040d789c70cee) (w 0x241c2be84fb072e 0xfc48888c10006 0x57633b815c835f 0x1c42cb89e51755))))))) (q (q (q (q (q (q (w 0x35fc3ea822f02ba 0xc48383f9083a 0x287424e80a68367 0xe5c0d788e3036b) (w 0xcb419988fd0366 0x15f405b81a9063e 0x6a600d886b008e 0x3e408585ed11c5)) (q (w 0x206c15a80db0aba 0x9ec01d823b1122 0x1ac044807f0ebe 0x11c06480b70352) (w 0x273c6c8401b8036 0x6d20d4c2f31ad2 0x10ac73f89c5001a 0x6ce15b8b02835f))) (q (q (w 0x6d611d82ed1541 0x329c1cc842f0145 0x23620dec333117a 0x9ec01d88330026) (w 0x6bc00d80c90006 0xc2009c0b7008e 0x57400dcd4b1d96 0x4c4e386770956)) (q (w 0x4e02380b709f6 0x11e0188cdf1ac9 0x26043d184070f2d 0x14942da85970d2e) (w 0x2c9c36f40b78c36 0x163405b848d09fa 0x165c30d8525116a 0x66458840b78b6a)))) (q (q (q (w 0x1b7a0d7c22d0b36 0x25c43c48f2b0efa 0x16d437386ed1412 0x31b454641c78a4a) (w 0x1ef47958c4c8397 0x22120e6c5b50ef6 0x38a0e7c8771a42 0x39dc67340e382fa)) (q (w 0x20820eac675049e 0x7540c081c10602 0x38e43b80e31002 0x1f146348d4b1925) (w 0xa04071887509d2 0x181443b8675049a 0x60617183fa81c7 0x9f471380091601))) (q (q (w 0x15dc0018443010e 0x333a0eac9a70666 0xf422041db8972 0x242a0eec6270946) (w 0x3c920f0c7bd0ef6 0x1a0c21f400b8016 0x282c73f41f399ce 0x18240f341f78006)) (q (w 0x8261d18e9283cf 0xc30284e50545 0x8560cd8af08417 0x2d8a104c4a30411) (w 0x1a0c65141c5838a 0xe2a114c1e50447 0xfb453342339716 0x8d630684ef126e))))) (q (q (q (q (w 0x3444ee8e050fbd 0x9261ab852a846f 0x93e2cd8e170a65 0x387212ac0f11ad5) (w 0xccc76f4261927e 0x35f4428873884c7 0x35ea136c42b12a6 0xcb4136843f00ae)) (q (w 0x2db43068c93160a 0xd42136cc590856 0x1b646e48715079e 0x21f467a824f1106) (w 0x15c64d427b890a 0xccc2bb8d3f072a 0x6e417b827b10f2 0x1bf413a80530a9a))) (q (q (w 0x1d943c1803b0f7a 0x1ccc3648c870f46 0x11241b782ed12b6 0x3e473f84bf0856) (w 0x22142da8609160a 0x2204001887b04da 0x32a469340538682 0x208443b853117ae)) (q (w 0x20042228525060a 0xc7c19688790d96 0x22ac3de8b611936 0x1d9401d89f1087e) (w 0x1ccc0298c870e02 0x16d44238b8b12b6 0x12fc07c826d110a 0x182473f887b160a)))) (q (q (q (w 0x10ac1a088810006 0x7b60f6803a80a7 0x18cc21c82b701c1 0x3440818bd484f7) (w 0x51213ec27b05d6 0x1f7c38189dd13fa 0xbac13d827d060a 0xc43d427d81a2)) (q (w 0xa0644286790b6a 0x27f40a2899d0075 0x1f7c17583050e06 0xa4e13e88208517) (w 0xa56441842b12a6 0x21d4601886f0159 0x24e45ba83d4815b 0x2b43b087550d72))) (q (q (w 0xebc0858cb110fa 0x319443a800310f6 0x396c14a88751106 0x18ec54f8204815b) (w 0x2b8422a847d0e5e 0xd1c1d7887d10de 0xb4677420593ea 0x3745848e550d6a)) (q (w 0xe743978657153e 0xadc1d7887d10de 0xadc0858204853b 0xc43d8a3710e6) (w 0x6de24381b6840b 0x195c150ca9f1611 0xd4a165c39d0e5e 0xb2c06142cf898e)))))) (q (q (q (q (q (w 0x1ae44d782cf0e5e 0x27d410287af0f5a 0x6dc1d7887d10de 0x21ec51b8873068e) (w 0x2b1409540c38006 0x3fc14e4205824e 0x1ae43aa82cf040a 0x6dc06187471272)) (q (w 0x21bc51b8873068e 0xc43d83af10fa 0x360c00f86868187 0x300c50f810901fe) (w 0x1d5c3618127025a 0x36c558829b0d62 0x84448f401f8922 0x2f2418585eb047a))) (q (q (w 0x1c2412c8ec9090e 0x1adc4fe8ab11272 0x81615b86b10d5e 0x3441028eab024d) (w 0x21bc00f88010186 0xebc001887b10fa 0xa2c41040c3856e 0x2082061c0c3056e)) (q (w 0x34a209dc2b70276 0x4ec719861d0982 0x21f424880d701be 0x385209dc00310f6) (w 0xce41a388790a4a 0x28dc2238873063e 0x34409d8801096e 0x30c001887b075e)))) (q (q (q (w 0xa5444180ad10ea 0x30e1498882815b 0x1ac4102848d1561 0x101c2ce8a968277) (w 0x222c4b08738847b 0x308c649835f0c56 0x34fc5b6833504da 0x13b41b5428b8856)) (q (w 0x102c53242938752 0x24dc1a088731546 0x12141498c930856 0x295c145831f13e2) (w 0xc05680c30c12 0x220c0b98820815b 0x221406189f1090a 0x91c01d40ad815a))) (q (q (w 0x5ce102812c8187 0x81630e848714e9 0x132c317834f1549 0x91c2488adc848f) (w 0x21bc13c87df0216 0x2084516800310f6 0xd1c5738692848f 0x2b412388748517)) (q (w 0x179455042479106 0x3b2214ac2b5153a 0x99c0eb429d81b6 0x6860d0803a8597) (w 0xea125c24d0495 0x93407b426984d2 0x3a6074803a81ef 0xea132c2650075))))) (q (q (q (q (w 0x99c01d40f581ea 0xb3e4ba803a84cf 0xea122c2450075 0x69401d42c98592) (w 0xa261268288834b 0xea169c2d30075 0x2c9401d42d5931e 0xb46168803a85af)) (q (w 0xea16dcb710075 0x2e5c01d42df9782 0xbde27b803a85eb 0xea17ecbaf0075) (w 0x285c01d43019936 0xc565b0803a860f 0xea18cc24d1275 0x306401d431b982a))) (q (q (w 0xcbe42c803a863b 0xea198c9ed0075 0x9345c7433d9b16 0x9de12682768687) (w 0x399a166c24d0599 0x93403d4349849a 0xd46637803a80f7 0x3021a9c24d1e25)) (q (w 0x93476740c1849a 0xd8e6ea803a86b3 0xa121b2cc290075 0x9340b54285849a) (w 0x6ae0d5803a82d7 0xf2a1b3c24d18f9 0x358401d4369849a 0x5b6126816c86d7)))) (q (q (q (w 0xea049c0930075 0x93413140cf819e 0xee165803a849b 0x3132131c1131449) (w 0x137a165c5250b6a 0x12dc018437587ba 0x2b7c5a34381894a 0xe1e25588d48707)) (q (w 0x2b621c5c61b1451 0x27621d4c1b90456 0x24b43c783210e16 0x1a82190c40b0bae) (w 0x166447b86e5054e 0x31c26684c30642 0xc8617681850816 0xeae117840d1425))) (q (q (w 0x154c28c87cd097e 0xc8425c88d51dc2 0x72c0c281b91016 0x228c46d852d0a4a) (w 0x238417685b506de 0xa940da41cb9066 0x238466b8dd101a2 0x72c46b88df1066)) (q (w 0x235446f867711aa 0xe0a190c83311c2 0x27a406e806f0646 0x25c45ad859318a6) (w 0x130c266823b127a 0xc8e2da840b018e 0x2a8c2eb8db10ff9 0x1c043aa8783060a)))))))) (q (q (q (q (w 0x31c11684cd0646 0xbb42da83a91a4a 0x1c2191c23b0816 0x33ec48a438394b2) (w 0x20c45d43838706 0x15ec44043af80f2 0x17f41e0ca710763 0xccc67288450797)) (q (w 0xf5644683830c66 0x23e429787031235 0x205c1ea8835057a 0x14bc38143dd8706) (w 0x16fc3e8819107cf 0xfae4468e21095a 0x16cc2e18b111205 0x15a41a8857e87e3))) (q (q (w 0xfdc02a805f008e 0x9a41ad819707e2 0x18042fe80a3002a 0x1104527893f0be6) (w 0xfac15282b706c6 0x12b42df87d1045e 0x2234710800d07ba 0xe0c1ea88f90b2e)) (q (w 0x18b4122860280bf 0x2842e481c886a3 0x51c4a483250266 0x10dc1c2838d06a2) (w 0x3b2c2568183066a 0x4ce27584110a3e 0x20c1c880790649 0x110c1b2895107da)))) (q (q (q (w 0x4743ee81830266 0x185c1b780130006 0x104428f81e70c0a 0xc42758ecb095a) (w 0x308c33a888d0416 0x17e1ea805f0006 0x9a2026c4110099 0x3392041c2450592)) (q (w 0x16c19881ab0bfa 0x4761b2838f0732 0x35e2099c60d08c9 0x369c3ce80bf19da) (w 0x1aac274860d0856 0x3c14110866e828f 0x117466985c30aea 0x183c22d85fd0bf2))) (q (q (w 0x1eac60b41c986ba 0x2eac496876b1b72 0x165c3708711004a 0x6646b740258a4a) (w 0x32ac34e41998582 0x26bc20f8bab1746 0x35437e8a090ed2 0x1ebc3d187a90f5a)) (w 0x35bc58d80690336 0xabc11d85250b2e 0x20b8c3e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,309517049565627122084521156633),(1,2040039),(2,67),(3,1805979735667294212),(5,10201784453),(6,163),(7,119860593524869),(9,136904298537032),(10,119860593524871),(12,119860593524883),(13,9445746397716005208265),(15,20771337609743962153329685008660799513),(18,11419163621356319813958045591215053341146392920073),(21,262470492037476336092465086485),(24,14631420108),(25,77078208528443739909718206),(26,69826371223600),(27,92365487005769),(28,8523364151432687296644),(29,70124191552762044386181172),(30,5071152112789361013403091452731526),(31,17047003262),(32,9298190447976543060101),(34,3468379716069084962823),(35,70125999554378543873982599),(36,8389091350),(37,572010483016966175),(38,123709689569481),(39,2576128493480935874886487408787485),(40,1612345298024325127),(41,118210990243911),(44,153933708468232),(47,1148541613527728276),(48,69826371018774),(49,70126220915305778919956615),(51,209460992057364),(52,4612235516959581970452),(56,138555177050236),(57,7261949488229886841417076400390160),(58,563005485268672541),(61,9372085527150213128245),(65,842263300809064500),(66,391847255998717981),(67,7785431311701242953865),(72,14361501719),(73,103365100068916),(76,1724948484660699196),(77,4686036001307274756144),(78,169333179719700),(79,47525377332660032134062992879561867270),(81,68010121084113462272213138),(82,125732196278453124106231830),(83,8043748802220925706402),(84,4686036001307275018300),(85,7637744768020833730696),(86,1135044009724805217),(91,63473212974266446849349680905828499522),(92,981900731069595794),(93,1589839394113216572),(96,1139537709519003701),(97,12013690932),(99,4685968444013859700798),(100,1121520013615366168),(101,900789751375331395),(102,34088887402518),(103,42540468488704678120736745594020855860),(112,10537312308),(113,77078208514919743733104693),(116,10000425012),(119,10268876852),(121,10367826827494520635421),(122,10000310324),(123,5756068780064155664437),(128,14647012049144898576388),(135,51509735027125421816706388805197905924),(136,983009018693486863787871092757),(138,1540282755446284295),(142,70126147083293487673917492),(143,120960708747417),(151,436899197472710678),(153,1148539965200187542),(155,631424684080543676603315798148),(157,46691668915620048241965111133765804052),(160,5172559208745083154613084496306308),(162,169328817643540),(163,1148557008301645986),(164,943376804840499220289987977266),(166,1540284404982276118),(167,1144037465621504206),(170,1441203012210237461),(174,1139547610023706843),(175,197370860421158),(176,4612149944720518840373),(177,62870636581021727692275848),(180,9335178524913900683425),(181,1711436586065682485),(182,616564265711256713582966276149),(184,9408979025201760682172),(185,170158797820741757707687475583432677031944),(187,262463237744553761983627837444),(189,1139536063473451095),(192,213862125658156),(194,34088417468441),(195,436889300190486567),(196,20871897105),(197,139103322169492),(198,139103322169365),(199,21475876881),(200,21475328017),(201,123708212748441),(202,9445872513898734305481),(204,563006585048571949),(206,1315106069726666765),(207,1315106070263537668),(208,95119098552372),(210,125905424130100),(212,572025879065493535),(213,70126147164336837134172212),(214,4685936917166730682393),(215,495452590638014509),(216,21475876924),(217,69827377725493),(218,69823015329812),(219,563003285842878534),(222,70126147159865127035224200),(224,11275468849),(226,4685968444011107835929),(227,51344007465686461248088283321121390654),(228,9408879931166014693577),(229,5192826735258837028242659882737689),(230,8762808124070330934534202817314878),(231,1121523861839396960),(234,616563358463404093862654976148),(236,1819630179841818677),(237,139101711081605),(238,76472749431397802812129414),(240,1945624864925204542),(242,16980353230),(243,1121520016703480009),(245,126457260597391),(246,123709487816756),(247,3456759802610970293228242346074146392454111236),(248,102266259734690),(249,8449622215535994978472),(250,16711491636),(251,77380439947316950916989088),(252,126034501461787381667758092),(253,38386973864497125548875798),(254,139103322013844),(256,1139532216121606172),(257,8560329695528098078856),(258,563003286044237884),(259,756674562896764953),(260,140754468765915),(261,20771276772421693679576538799604441097),(263,123160269340799),(265,5172633494215527766799702256312454),(266,30528992813381748808384517),(268,1585335794821365789),(270,1612345298024652847),(273,1031445275578392782),(274,77380661434359819607441570),(276,1139536614437609678),(281,38386973864503722618568721),(282,9445881522746920943823),(283,1261100264640405556),(286,563003285909905468),(287,6247244631740855176926266120110086),(291,138555176583265),(292,7933032307332046069895),(293,102266595065909),(294,70126147137336681323241525),(295,13578406980197492211757),(298,92369514045574),(304,68009789011172395167416465),(305,68725315641375),(306,12684795956),(307,11074183220),(308,846774597487591476),(310,1148536115969966248),(311,170431214927919),(315,77380661402825823907708981),(316,1253428),(317,92368976977981),(318,92368976977951),(320,1157564759123755119),(321,176477454934023),(322,626472923923402155503719219253),(324,136350717378613),(325,415991378329815035353508290582),(326,170428396429334),(327,9298203974172413763780),(329,9408947489558740263112),(330,4612122901679660310548),(333,15790975927630359339028),(334,11807303344999421419545),(336,983009018693486863787871059973),(337,9445881518899636977883),(344,7707625167344263710334683779022877),(354,1711436584051908637),(355,307041168527758110209454997532),(357,886463600268567790120465973320),(358,9335092916379678318617),(359,6936777505367129137204),(360,1139514621251829812),(361,139100905775156),(362,120960373170228),(363,115461875507252),(364,563000534982975510),(365,9408979024651467956276),(367,990910128676118580),(371,1819524075560099884),(376,1860056472005165118),(378,564567156582745544206926979124),(379,125357748543540),(380,4686022494356817879087),(382,77380587498732847335899188),(384,92368977051700),(385,77078356174465468966076578),(387,9445872513899069415476),(390,3800466180030908145689),(392,7221384601927126756510013545693188),(393,423386198627786759),(394,120960708747316),(395,887298196832829572),(396,70126147096801535897665589),(397,118210989957172),(398,8117513257766230212660),(400,529876724009377194165416665113),(401,314468810313172545982133870617),(402,9798992004),(403,262463237929012188375112933380),(404,11953940561512800755716),(405,812186593374775197870089355313),(407,140754468184116),(408,896305396288897076),(411,1112516666678870180),(413,2693539900480882352136),(414,990907379896852532),(415,1026932878649892996),(417,103915594154037),(420,860291444220592181),(424,9408947487359112798260),(425,9334737104521325355032),(426,812187196989031197201966637124),(428,5756068781163868618805),(433,14765154356),(434,13154541620),(435,986396080735313973),(436,702645114753835061),(437,1139528916379344948),(438,56830176156968597781785874137180528665),(441,188022797295635),(442,2251609938311388875172779078991902),(444,17047683159),(445,76473118411317472434397337),(446,8377447348670311158114428469714969),(448,14832746653),(451,1139532216121688150),(453,38388006895661207953580057),(457,8449545644995675234440),(462,15053020595190753755202),(464,923326993851793540),(466,15385071001762416197637),(467,932334193106534532),(468,69825900986415),(469,4685968442363182825489),(470,119860593524899),(471,74961075566974058556956809),(472,136355080085705),(474,7220787912409933663549492291813412),(476,463918595072901145),(480,76171477252230771117727940),(484,1153060609539670164),(485,76171477252222524780519620),(486,9335083938325132976273),(489,25703202876),(495,1860056470931497033),(496,572013783833829449),(499,1445736852635820092),(500,37782510945678763282047012),(503,8043748803320638677191),(513,1585335794821341257),(514,555404300916011506268322922775512043036738),(516,9335169523762027266236),(529,9076811512392852299911),(536,1261048029516038151),(537,1013431975908974737),(540,138549740666941),(546,9076811512392852275335),(549,38387453520383686658826262),(553,8043744301370278731862),(558,122060220711062),(561,1013428127551529110),(567,76170591758966837843533957),(570,8744738593318865789014),(572,1139537164662710374),(573,74357276821027540949966995),(576,139102650998985),(586,262472305979671133941301526556),(587,1567320846489067548),(589,9076816019291618295955),(591,13208364209366475989071),(599,64987400661665223802011784),(600,8560194581489681236103),(618,1540281106178498585),(621,572017631654445087),(633,1071984270166769830),(634,328800157871292433),(636,421967749342159459622477478531062644793348),(645,4686022494356817559590),(647,8560320695473521459333),(651,1914090322020401200),(663,1878082416863387708),(679,1148557009912398039),(685,15033171992),(689,1148557009912176828),(691,136352931848208),(705,487301963791058882442325576713708761366572),(708,3579082729299630088217),(713,210015244632123),(720,562979092560052248),(722,7464233776522707238867563194990636),(724,77380587539282836839481501),(727,130307430383788),(728,138554371571884),(732,196819494387759),(735,8302034753246343700625),(741,139654017630382),(742,9408979025202230313134),(749,495455338007855152),(758,136904097587350),(773,9445881510652762874046),(776,9335174033409237024968),(791,3579091739247999762454),(806,123323420671528301392224322),(811,15089828501747556081668),(813,1400689311288639550),(819,3579082729298287910937),(821,1153061708313116862),(822,140754200363223),(832,1711436584253612092),(833,125908712800453),(834,14499438108649850052614),(835,1787965337157812228),(836,238054401056788),(837,684615866394050584),(838,1823994134176776196),(839,1842008532686258180),(840,3579091736498750930966),(841,2951807853050911178760),(844,176478864670768),(845,900767759061950487),(846,21763099804354644795244548),(847,197370860912662),(848,436899746289270844),(849,792313664112072096308944486404),(850,3318031),(852,1585320401457348681),(853,140202833797270),(854,1860034479557951510),(857,3449113),(859,3514649),(860,3547417),(862,3318043),(863,3416349),(864,1148557009912316094),(866,3547421),(867,6490680590218210865775342847918111),(869,3547423),(870,1747451633954234372),(871,3252517),(874,1148554259388358860),(878,1783483730447679532),(880,1819512527466643500),(881,1842030525603495980),(882,307041169708493860410606764060),(884,1139534415212519558),(888,3547445),(889,125908846542981),(891,851228161550262280),(894,3547447),(895,19949194611137382822494212),(901,3547457),(902,3252549),(903,487302628465916385529830490323858858819628),(904,3318085),(905,20771337609745775394498664061647290372),(907,14765744324),(908,3318087),(909,3318109),(913,626467786025530756280291500194),(914,3481929),(915,1585336894332993567),(916,34088887427092),(917,14942340130748496445506),(918,16980336836),(919,14610298737421724516418),(920,1878068121400131634),(921,74356870952116171274305589),(922,1544801748974714930),(924,92368775725188),(925,1040449725516685447),(928,3449175),(933,391846156487090201),(934,68723637919766),(942,16979828883),(945,963850593599782998),(947,3416421),(948,3449189),(949,3481957),(952,37783433363963737478234150),(954,3449191),(955,3481959),(958,1657385142790660173),(959,9298203974172413665476),(960,125908511432797),(963,193528878342224),(964,3481969),(965,76170886956420412210725060),(966,139653010940109),(968,1607854894349066332),(972,1585320401323089951),(973,4422080338314117699579800034803847),(974,139103322128532),(975,138548934582325),(978,1144031964371361887),(979,136354073264332),(985,1157563659410702489),(992,1134975281656963095),(995,1148554808607236246),(996,8523538463),(1001,139102650605702),(1006,11275534389),(1008,10537312390),(1009,7379161553578062700611),(1017,1616862093603823717),(1023,9408960997608574828742),(1025,77078356160943125077614754),(1027,1153061709319733421),(1038,9187514494832574906515),(1041,115462211084421),(1049,69827377815605),(1053,1117003218305491076),(1055,1148557008503054546),(1058,9298280535364602503316),(1059,17047027775),(1062,8389361709),(1066,14942159953224739758086),(1067,123709152592029),(1070,1764747918831550886079651322576900),(1071,1153060608130424980),(1072,262470492037476336092465086468),(1074,11363649242107861958661),(1076,9408979015306290380975),(1087,1711436585125765173),(1091,846779399837861169223054827526),(1092,92369245610118),(1093,140202431144086),(1094,123708817088660),(1095,631425590627289396237514752148),(1096,15100780691),(1097,71939388270291888180371598),(1098,123709488210121),(1104,1108003719927685143),(1107,1040449725516660871),(1109,125908847091913),(1110,391846156487041044),(1113,1108007568822427798),(1114,1720444885033345118),(1115,170430141210655),(1117,136349240836228),(1118,125909182669001),(1126,1711436586065240109),(1134,9187478466033005797508),(1141,115462211051653),(1147,32946955232168386186657838),(1152,175930249560109),(1161,32040297616812779986280454),(1165,21475328031),(1166,767549120781034768296862334980),(1168,9335178537559155777589),(1170,1720444885033271358),(1171,1139547610023682263),(1173,32988905914399),(1175,3468379737509561810964),(1177,3579060201952221798408),(1178,12618009843414641926169),(1179,1148536116574019782),(1180,3383639),(1182,3383607),(1183,14698127508),(1184,279252315633008660),(1185,169337475473461),(1186,3416445),(1187,3121505),(1189,4612235516962065334364),(1190,1720444884832018494),(1191,77380587633867778487451858),(1193,14094540948),(1194,3210102802479491235860),(1195,423386195406520339),(1196,1031445274437066899),(1197,227057674731542),(1198,1544804497485185046),(1199,28412966764657727445843988),(1201,1153060606586691772),(1202,53174799168551011043756972159742918662),(1203,170428463489046),(1204,2213848007114865426452),(1206,1148539965200285846),(1207,14020097521897922011165),(1208,3383679),(1211,9298167939327006572692),(1213,114859316620748507757060116),(1215,3121521),(1217,11363757328498918924313),(1218,31133049917337438513209366),(1219,1148557009912430812),(1220,1153060609405583580),(1221,194072326127710),(1222,2892061),(1224,3121473),(1226,1148557009912299708),(1228,4686036005155297280092),(1229,235846922043400),(1231,140204713124072),(1232,3121461),(1233,15385147558008749203492),(1235,125907571515539),(1236,8707894651363880632489),(1238,3579091739247999860806),(1239,3514721),(1240,2892097),(1241,53332622688273),(1244,1932097572764876880),(1245,1724931989905834064),(1247,115465033918161135642271766),(1248,7933005284632488460420),(1249,1044961022799282309),(1250,123709152665801),(1251,138555176222816),(1252,1148557009912430780),(1253,1031445275376517253),(1256,626472923997202648096340246696),(1257,9445872501804441862304),(1258,2629943),(1259,10470236188),(1263,210563859578960),(1264,3023207),(1267,58488567378209363114513462012817031212),(1268,262470492037476332793191841836),(1269,423386196278976532),(1271,202317320953929),(1272,14765711508),(1273,1153060607593316540),(1274,12618036865012607426579),(1275,139102315061396),(1277,1044947826982305928),(1278,3416373),(1279,31133418946815949248544841),(1280,17614238573113873849913672600012554271),(1281,112713432014995),(1282,572025877991653407),(1284,3383655),(1286,3579082725447514112020),(1287,140204712927420),(1288,15033639008),(1289,4685968442363652587568),(1290,1612349146651058246),(1294,1121518367771648162),(1296,139654687866904),(1297,1121480428244099103),(1298,68723033759766),(1303,1391681012522254396),(1304,53332153016351),(1306,15237506057473788264470),(1307,112713432014996),(1308,29139004497942),(1310,1144038015242321948),(1311,135254830145686),(1312,3121463),(1316,27649359932),(1318,69823015305254),(1319,120959769223302),(1321,3449161),(1322,572025878327296031),(1323,14430011540),(1324,139104932864148),(1326,140754468610253),(1327,1044961022799585444),(1329,1108009218089869462),(1333,4686022485557972975654),(1334,17614238568165740544017971682778382365),(1336,9298203974172413624516),(1339,4612235510914415722556),(1340,169328817643556),(1342,391846156487073817),(1343,9335097462319832735945),(1344,21475876912),(1346,4612172460519632625751),(1347,3121495),(1348,3514711),(1349,2810167),(1350,170432825565222),(1351,9335160511064878801074),(1352,1711437685778513980),(1353,1477220814649761809),(1354,193520556818505),(1355,4612172460519632535612),(1358,563017030140674077),(1359,14647043593583743614985),(1360,279256165802983444),(1361,193520556802121),(1363,423386198426689567),(1365,4685936921015491280927),(1366,1031448572972048517),(1367,563017030878797872),(1368,15385147558008749203476),(1373,138554371571901),(1376,193520556818449),(1377,1477234008990990404),(1379,1711436585126035539),(1380,15385147566807593812028),(1382,563009333223620637),(1383,495455339148984400),(1384,7139717697535322614285582689419268),(1387,10367565622014466637846),(1392,436896997912944662),(1393,1040455223410835663),(1394,328796859336409105),(1395,756683907134595081),(1396,9335097462319832473764),(1398,1040455223679312073),(1401,279249566853939220),(1402,175930249289745),(1403,170426852696089),(1405,9445881522749001547966),(1407,1261048031395127301),(1409,69827377725500),(1410,135254360244374),(1411,436900845800964164),(1413,76170813038785297184989271),(1414,15237474527328594370598),(1415,1720444885033213983),(1417,139103322128580),(1418,1612356293946564646),(1422,170432825540630),(1424,1153060608667295932),(1425,1715924790651093072),(1428,9335183030162929844424),(1429,1013430327111630998),(1431,1445725306757038142),(1434,76166901892176011747467286),(1435,1116940540370657300),(1436,15237582618667453587518),(1438,1148557009039925468),(1440,16643203095),(1441,1261048030455603207),(1445,1787965337627713540),(1446,15053020599039849799746),(1447,572010482547023901),(1448,138003139313814),(1449,1585320401323122719),(1450,8377269068686499480202566817071126),(1451,14094708658023879139353),(1452,170430141284371),(1453,170428463259667),(1455,3800466176181677580310),(1459,7674777890300112208007),(1460,16644038719),(1461,9298271529816292950212),(1462,1148536116574019785),(1463,139102315454665),(1466,1540282755445891091),(1467,170432825565206),(1468,1612358492500041798),(1469,1720545490481061935),(1471,202326045212752),(1472,1153045214430617760),(1474,1396149972701011993),(1475,136347965464671),(1476,15975303740284385574934),(1478,1603350193733673028),(1481,1711437685778587708),(1485,14093426709),(1487,1720444884831576111),(1488,127008492937417),(1491,170427591024662),(1493,1603340847884836932),(1494,168797668150216573936684183442075429158916),(1496,210023767433310),(1499,1585320400450560031),(1500,209463475404873),(1501,210015244755038),(1502,175930249535519),(1503,127008023060630),(1505,118207567093831),(1508,175930249560117),(1509,12064648055249806393410),(1511,572024229194088508),(1512,194066352693273),(1514,279256163923705876),(1515,572017632124321840),(1516,626466576767606675387157069981),(1517,238045945315336),(1518,4686035998008270037021),(1519,2951807851951399550984),(1520,8560221605838170685575),(1521,139104865722574),(1524,2555846082366163931527589801771038),(1525,9076798001593969737874),(1527,8412697197792869286036),(1528,572025877991751711),(1529,563017030878871612),(1532,1148557009912447198),(1533,12618036865013211799574),(1534,1400633229484130312),(1535,1657393389127729200),(1536,1008921229187940551),(1537,1585335794821480477),(1538,3579091732646768836616),(1539,121509860581509),(1543,563009331210453014),(1544,563003281815871513),(1547,1711436585126076507),(1551,138555176222744),(1553,15436906723),(1554,7895909108658213396501),(1555,139103322169540),(1557,70126147164360480325681288),(1558,139102650605721),(1562,66498484090639526938181777),(1563,572017632325533727),(1567,2031679),(1568,1751958533391613983),(1571,170427658002457),(1572,1067478469435760772),(1577,421967749342159459622477478531062644752388),(1579,1585320400517718047),(1580,140202431144134),(1583,1076486768202145926),(1584,1076488417469587590),(1589,4686036004056188289104),(1593,8707908163813708087502),(1595,3579091739247999860758),(1597,202317388062737),(1599,59380138213393),(1600,74357424376962982666748038),(1602,1612345298024783945),(1603,1720444883556876350),(1604,495449291499372592),(1606,37782510954696409709248534),(1607,9408884439714182652111),(1608,9335178527112722612397),(1609,119860593524904),(1610,1585320400987488287),(1615,1010273924621897149609019056194),(1616,14765670469),(1617,14765711556),(1619,125908847050953),(1622,1603340847884836900),(1624,563003285842878486),(1625,563003284903239740),(1627,9224480049372071608498),(1628,139652338819167),(1629,14765670533),(1630,16912449632),(1631,1261037034668236822),(1634,135254830145734),(1636,572010484828905494),(1639,120959769223301),(1642,8560329692229227577479),(1644,1076419691079778384),(1645,8302025743298712903840),(1647,1013429776953188487),(1648,932334193576419462),(1650,125908175888532),(1651,123709890871464),(1653,1139548160517439645),(1654,1108007568553951367),(1657,28412966764657727714304022),(1658,1711437685778587740),(1659,1116978477884252253),(1660,1108003719927685270),(1663,139102650605716),(1665,1950181790396620825),(1666,10940022939),(1667,4612140935322240884789),(1668,136354543149262),(1669,1148544913002610895),(1670,1020094631340550533447124434950),(1674,138003609215111),(1675,130307430326444),(1676,4686036011753104908319),(1677,1396185707030241305),(1678,202315508604967),(1679,125909182554260),(1680,140204444549345),(1681,21475229727),(1687,423355409080950803),(1688,3468267136524163956758),(1692,1108003719927357575),(1695,125908511432852),(1696,125908846977172),(1697,14765236371),(1698,122060220457095),(1699,125907571474579),(1703,1153058410315161801),(1705,122060220211335),(1706,14905446626656480772125),(1707,1031445275041407124),(1710,307041169708493862060008423452),(1711,15906668685),(1713,124809335308436),(1715,193520556818509),(1716,175930383761439),(1719,4612149944718371233828),(1720,30830043577577798159613956),(1722,136905774579814),(1723,1008926177124515936),(1729,119687567288493311217205314),(1730,20871348255),(1731,32988704530454),(1732,120959769190533),(1735,9076870068535266394247),(1736,1720444885033345086),(1738,37782953658532082238308398),(1740,572025878461734937),(1741,170427859329049),(1744,227055661408287),(1746,4612235510914549719069),(1747,139103322169477),(1750,8296352310013454361379438493581316),(1751,1143998427991883804),(1752,1842030525804879918),(1753,2535563670948496279326199804018734),(1754,572013784035155993),(1756,33551491928950896100589612),(1757,1711436585125773371),(1758,14905541226990418763829),(1759,120960373203097),(1760,208915598770235),(1761,1121522214786859156),(1762,1783483730783207455),(1764,139103053660328),(1765,222108462866476),(1768,1139547610292166844),(1769,1711436585126035509),(1771,8782530966338594059775779054698502),(1772,1819512527668027438),(1776,8377269068685465818510895134269462),(1777,8264573738418889465881),(1778,16711360564),(1781,702609372504858647),(1783,1387164214124494893),(1784,572025879266762781),(1788,1477231810236194886),(1790,136345952182359),(1791,1148541614467727495),(1792,69827176546364),(1793,1117016417277452433),(1794,153937466564628),(1795,2150116177182228783602249391816713),(1804,463924093772226582),(1808,1148554259522642124),(1811,70126184003803232857030790),(1813,13208440770560342548553),(1815,1564845),(1817,262474421489161483201370275844),(1818,1616862092127354942),(1821,21475328045),(1822,1720444883556876319),(1825,1261055726500126740),(1826,28412966733119335914717204),(1831,8781695141206782714022),(1832,136345280520215),(1836,9445872513899338244253),(1840,1044949476249731207),(1841,175926021627933),(1844,1819630178432172085),(1845,423386195809214484),(1846,77380587539285585618550941),(1847,70125372315538792245166215),(1848,1720444883556818975),(1850,572013783363788831),(1855,136904097587398),(1856,11474446831480069406758),(1859,224857241894961),(1861,33551454927356013437829124),(1863,170434436784181),(1864,1139547611433074913),(1867,193528878342217),(1868,3579091732646768853012),(1869,3579060207449779937300),(1870,572025878327058461),(1872,262472608100405034158728986628),(1875,127008962584740),(1879,136345952116809),(1880,1139548711078707401),(1881,4685896366076104794132),(1885,262463237855234218180017823750),(1888,1026935627428962436),(1890,572025879065829446),(1892,1441321209106374676),(1900,38386973864503723826855958),(1904,9445872501804441936072),(1907,193520556679197),(1908,8264713358805847171145),(1913,222122824515644),(1914,9076811512392852299977),(1915,1612345298226176079),(1916,1153058410314932393),(1918,900773258164101192),(1919,123323420585954960468361245),(1920,871606505633623526136498110493),(1921,1031438677367398553),(1924,1261055727976554521),(1925,15089733919008555704326),(1927,1031448572972048548),(1928,13134568224772870938629),(1931,262463237855234218179547938820),(1934,423386197285609491),(1935,12618036868861837647879),(1939,1116962533086240797),(1940,572013784035156041),(1942,562997785734127641),(1944,153933305790469),(1945,56630687506439),(1946,123624508162562816590659590),(1947,4612240021110173220910),(1948,7464194160325460987491691713216556),(1951,1472735356159115308),(1953,1335320),(1959,1441220604396478512),(1960,3800466180030908145686)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2711031 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cbc110c48d0479 0x32c47998e190d0e 0x3540918d3f11be 0x22e448480d101ba) (w 0x22ac70288de8247 0x1adc3d7863b090a 0x48c0a286ef0de2 0xabc30f820b11f2)) (q (w 0x92091c8cf1172 0x18f437183b3193e 0x962cb81991756 0x16dc2a883d709fd) (w 0x18f42f08f3707fe 0x9447c87810c76 0x233c45c89090246 0x1ebc13981b90252))) (q (q (w 0x28243b586b7135e 0x1bb437786f1127a 0x9611d81450dce 0x36ec5b683810291) (w 0x16e405b8c53122e 0x14bc37a87730f6a 0x23e429285970332 0x36c40b842b1a7e)) (q (w 0x9406880dd01aa 0x237c11d88b91212 0x8cc2b34025919e 0x1df409e8bca816f) (w 0x1dd43c481750596 0x1ef43db87b90d96 0x15d44818c870b6a 0x242444080b7072e)))) (q (q (q (w 0x23e424288cf1172 0xf941e7810305f6 0x20d43c6814f014e 0x195423884bf10c6) (w 0x233c69f881709f6 0x9448140b791be 0x494035839106ba 0x1bbc35b88350206)) (q (w 0x233c11d82c31306 0x20ec1c8402591be 0x3a418d88bb06be 0x12041de8915004a) (w 0x10f406888df119e 0x3a45fe8d1a804b 0x40c035802f1076 0x245c41a83e50722))) (q (q (w 0x9436a87a7014e 0x233c43180d1087a 0x1b52012c47111be 0x9405b891712a6) (w 0x2de40b88df0856 0x48e23883bd0f4d 0x4f62488b2312dd 0xd5c2158123087d)) (q (w 0x10ac5b64123872a 0x5d607686f28293 0x612105c0d312ad 0x25144bd423385d6) (w 0x8cc41a424593fa 0x333c07383a0855f 0xadc0d489168583 0xb2648a88351206))))) (q (q (q (q (w 0x138c42d8a1d1205 0x2b8c481433595da 0xc21c1c42b03ce 0x10ac4e28383066a) (w 0x28fc05f811a866b 0x5c01e80188707 0xd6407b846308ba 0x225421585ef1976)) (q (w 0x298c1f78460802f 0xf677a84450236 0x34141d684e30905 0x17bc08d831708c6) (w 0x2cac00a411b807a 0x60a00ac35f08c6 0x19e428c851d083a 0x78c14c8d170ca2))) (q (q (w 0x1e6c0c141438286 0x224c2e581df043e 0x120c018804d19b6 0x116402b805d0286) (w 0x32ec21f811b002a 0xf42f786090c1a 0xcd42a588ab0856 0x5c459405d912a)) (q (w 0x2fc231801909c6 0x17444a801106c6 0xc5c08c80148023 0x36240728f43087e) (w 0x5e44a842b0242 0x20d43e881891a35 0x1fd422c85bf122e 0x18243068895002a)))) (q (q (q (w 0x22ec00b801103da 0x440738ccf0c12 0x44073803d002e 0x110444a842b002e) (w 0x1e445c640118856 0x240c47c8917122a 0x2fc69f8443063e 0x79c0a4846315c6)) (q (w 0x12ac242842b0032 0x5600884a9093a 0xb2c2c9824f1e7d 0x28244b887690f12) (w 0xbe43d187a90f56 0x186c2da852519ea 0xebc670808e802f 0xe442bd8d53005e))) (q (q (w 0x23e41998ce50f16 0x242448b8915002e 0x34215836f0892 0x17c44818149079e) (w 0x79c2738ae31dea 0x34018804d014e 0x127425584850856 0x4600a80110952)) (q (w 0xc145bb828d058d 0x56176870b0dfa 0xbb406685e51c01 0x17f453f8030802f) (w 0xe641ca843f07c6 0x219200cc33306ce 0x238c00c88d7038e 0x1d744cf84b90ec6)))))) (q (q (q (q (q (w 0xad406e88e11016 0x9fc3f482ff056e 0x236400e88a311b6 0x8ec00988d50006) (w 0x85200cc57d06de 0x110c46b831f0a4a 0xad440580e719ca 0x1fa43b180dd085e)) (q (w 0x7400c808d00fe 0x6611d800311b2 0x314c6e18def11ad 0x95c06880dd032e) (w 0x236c2da8593036a 0x3f452681b91146 0xc46c823b019a 0x27f43808971127a))) (q (q (w 0xf617683050e06 0xadc15a820111c1 0x1740338dd280bb 0x10fc242864711c2) (w 0x15242fe86170b2a 0xccc2bb8a5f066e 0xd9c1de845280bb 0x74c7138399072a)) (q (w 0x19e43a800304fe 0x23e068805d0666 0xe641ca84750a85 0x1c5c21f81d30bfa) (w 0x34402e808f02da 0x19c223405d8666 0x176199805d1b86 0x17602e81f510e9)))) (q (q (q (w 0x19e2bd81a50a91 0x2c52047c0991b21 0x26628585e502be 0xbb454685b51d01) (w 0x50e0c086cc8237 0x21d40afc27f11bd 0x6060758ce482db 0xe642bb8f031101)) (q (w 0x269c00680870666 0x6261de84bc8307 0x20d426589b90535 0x205c24881c78586) (w 0x9342bb891511da 0x344215816d07f2 0x60c05181891a82 0x28e00689a7085a))) (q (q (w 0x26a40d183bf0b61 0x60c2fe83331e1e 0x7560ea88808347 0x10ac00680a301d6) (w 0xf8c00740a38346 0xb0c2488ab0801f 0x77e2448a6c8347 0xe541df83e30171)) (q (w 0x17f4199857b1352 0x269c0068087085a 0x29fc00741e78306 0x3e2fe83950632) (w 0x3c100c5771101 0x60c04383330146 0x79c4d3842d001a 0x3c07781d4801f))))) (q (q (q (q (w 0x3e006842b03ce 0x12a466f8b670061 0x1f46538333117a 0x3c47589a7064a) (w 0x28e2098b66810f 0x6220c1c56d19a9 0x11741c881e508e2 0x1f408c835f0492)) (q (w 0xa8c419891683ab 0x9fc33f8903122a 0xef40c48b6b08e2 0xb5c2bd837b1e06) (w 0x21c0ea807d0306 0x329c47589a7064a 0x79e199800f0302 0x245448b8cb90279))) (q (q (w 0x353c15188ed102e 0x205c0e38914827b 0x34409e87b311da 0xc45b5847102da) (w 0xb5c1c483e303ca 0x1f40c1848519ca 0x269c192808703aa 0xfe4199818111d6)) (q (w 0x21e0078ca7077a 0x1f404382010729 0x3c47589a7064a 0xe62043c1e70666) (w 0x1f40f380870402 0x23ac19989a7064a 0xabc40b400f801e 0x10b405c407d8fea)))) (q (q (q (w 0x1fc7374087885e 0x1e6441a40b9874e 0x18f43d689af027b 0x60e2c488348303) (w 0x20d20e3cdfd11bd 0x39c6a341d58f92 0x1e603c80a281cf 0x28e49c8971137d)) (q (w 0x17f407388231075 0x12dc25c83c083cf 0xa220f3c1e70666 0x3c0f38a4f00fe) (w 0x19c55d82ce83cf 0x12e430088810666 0x3842238ce5146e 0x159a0f3c33303ce))) (q (q (w 0x1adc38482b50322 0x205c03580db025a 0x80600787f503ce 0x8bc41d86f70125) (w 0x22042b38089034a 0x804035800f0fea 0x2f8c1c589148403 0x11744b68357122e)) (q (w 0x10ac1b7823b004a 0xccc1b280bf11be 0x79c40b800f0fea 0x80446f8d3f1156) (w 0xc9405b8d52804b 0x34fc455802f004a 0x1fd41b7820111be 0x20ea012c1e7001e))))))) (q (q (q (q (q (q (w 0xf2c672402f805e 0xccc0178d1f03fa 0xa6a017c02511da 0x1fd406d806b1336) (w 0xb0c21f8485001e 0x205c2178b13122a 0xccc017836503ce 0xc92012c02511da)) (q (w 0xbe69f831b01d2 0x240c294856d051d 0x3d425888ba816f 0x7fc13480930076) (w 0xee1e385b11576 0x24c07a8be11175 0xec3248be304d2 0x6940338f0f0bfe))) (q (q (w 0xee01283330af6 0x19e26485b51331 0xec05fc00f050d 0x1c243b08f008077) (w 0x4bc0f3c6b70d72 0x22e40858e051c32 0x3a9c48187f51212 0x3440708267102e)) (q (w 0xec45588df001e 0x2fc0d28f0e83fb 0xec19981fd1ac6 0x6f42bd8286817f) (w 0x3401d80bf11da 0xe6201dc025001e 0x23b445e804d0762 0x62205fc0250666)))) (q (q (q (w 0xe0a0c4c39118b2 0x18341af83990246 0x9400783331a7e 0x8f400f41238af6) (w 0x237c0918188803f 0x22e41998881003e 0x94484800f0fea 0x245405f84fb0076)) (q (w 0x323200fc14b090a 0x1fd448a810b1bfa 0x52446f80bf001e 0x121400f88170702) (w 0x20d426a836c803f 0x15ec53885291206 0x1ae448483331102 0x4f43aa89390ec2))) (q (q (w 0x1fd405f814911be 0x178c0c14123801e 0x2514091859d0c6e 0x52446f813d0eae) (w 0xb0c40b8381096e 0x2fc00787f5003e 0x7e242803b122a 0x19c46f83570729)) (q (w 0xccc53885291206 0x121448a80bf004a 0x12dc1c0801f122e 0x19c2b682c880cf) (w 0x22d2033c01f0076 0x1e8c4b880b7170e 0x245c033881712de 0x2fc01d8333003e))))) (q (q (q (q (w 0x178c4d6401f922a 0xd0448a8dfd1296 0x3c4287888080cf 0x124440b8959064a) (w 0x30ac2ca836100ce 0x14a42b68a710a86 0x237c48a80250666 0x19e05f801f1156)) (q (w 0x24e45048a15089d 0x2de26385b7069a 0x1adc4d78f3115a1 0x3c402088808247) (w 0x7c4ac80431176 0x1a440108ea08083 0x132c0828933125e 0x167456385888043))) (q (q (w 0x3c7c0914183891a 0x33dc31741239512 0x240c48a834f0082 0x3c3fa810500ce) (w 0x237c05f88350996 0xe4a020c01f1156 0x37474d888107f2 0x10401086870682)) (q (w 0x48c3d681830e5e 0xec01289091172 0x41470c8cb10996 0x22ac46f8915106a) (w 0x3c3fa80bf003e 0xec78e80671206 0x20d4265800f0fea 0x7c45588df017e)))) (q (q (q (w 0x8606e892e803f 0xd041c983f91d31 0x2fc06e80250042 0x394400787f50076) (w 0x86440800f0fea 0x562020c6e31dfd 0x97a033c501131a 0x1afc4fe8157004e)) (q (w 0x2fc6fe802082af 0xd5c1ac84ae8043 0x34fc4558be30972 0xccc00e802111be) (w 0x7c01d8025001e 0xd5c1d88394803b 0x9419988ab17c6 0x1d8409e4021803e))) (q (q (w 0x205c06d81270d72 0x8446f84850972 0x1fd401d80bf003e 0x2ab405c4025801e) (w 0x2204199800d0af6 0x1f441fc83cd0062 0x7c05f8ac10a0a 0x35746b184670eaa)) (q (w 0x1e6464a8e1901a2 0x20d408284cb1c86 0xccc0a584b912b2 0x2fc31989091172) (w 0x237c00f82cd1206 0xec3aa86af0042 0x217205cc00f0fea 0x49c09681910212)))))) (q (q (q (q (q (w 0x2e440b80db056a 0x7401d88b906de 0x8446f800f0fea 0x28a05cc6af0e02) (w 0x3a6a051c4c90b6a 0x10942038d5701a2 0x24d45ba84511c66 0x940a688350996)) (q (w 0x240c05f801d1212 0x8446f801f059a 0x1fd401d80b91272 0x8446f8e51001e) (w 0x27a00ec00f0fea 0x115c365834d069e 0x39c44ae80610f7a 0x7e17581130b6a))) (q (q (w 0x158c7178d4f0b5d 0x181436086711392 0x1b84352801f110a 0xae4117822b10e6) (w 0x348c51882a50552 0x21f441084cb1236 0x7e440800310f6 0x8626b84dd0929)) (q (w 0x2002012c4b71869 0x18612a8301169e 0x102c04fc9bb1c79 0x134403089f1090a) (w 0x2084440800310f6 0xd6440e40b990e6 0x95418088890e72 0x10ac001879d1b4e)))) (q (q (q (w 0x8d411440bf9102 0xa4c2a78581027b 0x21dc05c88850ce2 0x18242158003017e) (w 0x353c10440b99102 0x20f41368671014e 0x10ac4408b6f0c12 0x2aac6728878817f)) (q (w 0x2fc44284d100c2 0x2e4008887700a6 0x2204215800310f6 0x1e46e440619042) (w 0x21e40e088ab0666 0x14c2da8aab186e 0x4405f8877110a 0x12fc410800310f6))) (q (q (w 0x2204304806119da 0x102c06340538856 0x14c179887300f3 0x12fc001887b0b6a) (w 0x10ac304806119da 0x7ca05cc8211102 0x2e443b89270846 0x18444086090856)) (q (w 0x46410387de8173 0x3a441a0887708c2 0x2e443c85811556 0x12fc410800310f6) (w 0x2204304806119da 0x2e602988730856 0x153c27782290b01 0x14c05c88850526))))) (q (q (q (q (w 0x10ac001806119da 0x33a029c8810c12 0x38bc3ee82dd04fa 0x12b4098829f1042) (w 0x28740fb8c610426 0x1ffc33a86ab0066 0x22140e78dff09d2 0x220c304842b107a)) (q (w 0x14c05688770022 0x295441040339102 0x10e424280331106 0x21dc41e8a1d095a) (w 0x1860298881015a 0x2fbc492827b07a5 0x208417984e303e6 0x10ac03084bf09ce))) (q (q (w 0x2b443b80111106 0xce440803300a6 0x15dc43983471525 0x1c142cb8a5310f2) (w 0x21ec0e08af5159a 0xcc43a88810006 0x105414540538f86 0x29740268c9310e6)) (q (w 0x19dc0ae851907f2 0x414440800310f6 0x186410803310ea 0x2b63e18ae70675) (w 0x20044c282eb0001 0x21cc1a380ad02fe 0x2204001887b10fa 0x220c0198875020a)))) (q (q (q (w 0x6a433a88848003 0x16fc20e84390a32 0x2b6441800310f6 0x181433a82a30035) (w 0x2b40e08a05110a 0xc03088830002 0x2084440803310ea 0x18617580848037)) (q (w 0x1f7c13c817d1002 0x208401988750036 0x10e420d82608037 0x136c18281c104f6) (w 0x2c3c3de870b05e6 0x2214441803310ea 0x147433b86750502 0x2084440801b0a36))) (q (q (w 0xcc51188748037 0x105402940859102 0x73c67384850a3e 0x2143ef867509f6) (w 0x21d421c8bf1110a 0x220425688010066 0x208400d84ab1106 0x413e805e80a7)) (q (w 0x2fc444280850fbe 0x14c441803310ea 0x6c25584ad0872 0x26c43cc40019042) (w 0xcc43a8821003e 0x20f43028225090a 0x443b82470ce2 0x184410401b9102)))))))) (q (q (q (q (q (q (q (w 0x1ef4385801e80a7 0x21d4001887b190e 0xcc3d28885048e 0x6c423800110ee) (w 0x39d4410401b9102 0x9e41e48671110a 0x12e4001887b01d6 0x21dc123801b1002)) (q (w 0x220401988750002 0x2163028302803f 0x21ec00f8db50fbd 0x221401988750006) (w 0x6c40084b9010a 0x22040008877048e 0x13408e4001907a 0x22146da81ad10ee))) (q (q (w 0x3c4cf872d0fbe 0x21ec41e85770666 0x12fc01988750006 0x2ba00dc8810002) (w 0x3a441f981c1071a 0x7fc64985b517ae 0x211c2f78d171abe 0x194c4f98963110a)) (q (w 0x1f74132899502d2 0x8240268521026a 0x21ec33b84ab14b2 0x220400084bf0006) (w 0xcc107401f8036 0x31fa026c01f0002 0x1a74242839d0b32 0x4ac79883c90d1e)))) (q (q (q (w 0x82c09780f3046e 0x20040858e191e66 0x21f46f2832f0fbe 0x12fc019887510de) (w 0x6c43c836f0002 0x7c43b800310f6 0x220402688850ce2 0x12e402988008037)) (q (w 0x173200fc03310ea 0xf2407583430692 0x1f7400f8995100e 0x13444286710036) (w 0x296200dc8810006 0x3d44497887701a2 0x425f8821020a 0x2204001887b068e))) (q (q (w 0xcc43a801b10e6 0x37444a18de4803f 0x78443b86f114b2 0x5ec44288471e52) (w 0x21d400d8873068e 0x2204001887b0066 0x37440758276809b 0x19c4302800314b2)) (q (w 0x14c01b887680a7 0x21cc440804d1bca 0xcc43a801b02f6 0x6c00f87de8037) (w 0x95c6f888868037 0x6ec3788741028a 0x249453587bd0f6e 0x21f444288470c36))))) (q (q (q (q (w 0x425f803310ea 0x220415b800310f6 0x7e11d801b1106 0x7c69080e30b01) (w 0x21dc00181211bca 0x7e440801b048e 0x425f8d991109 0x1f7c01bc03310ea)) (q (w 0x7e00d8883003e 0x324c13e888d0b01 0x348427584e51042 0x220c0008003003e) (w 0x220400d824710ee 0x6c01b8882803f 0x1bf45ac8dd6806f 0x2eec53587bd0376))) (q (q (w 0x379442382b70476 0x221430d80370fbe 0x2204001887b10de 0x425f803310ea) (w 0x7c296801b1106 0x1a0c13e84468067 0x13ac272882119ce 0x220c000801f0066)) (q (w 0x220400d824710ee 0x6e1fe85d68003 0x160a00fcd1d1629 0xde446f4033843a) (w 0x17e416a87f4806f 0x1360fa84ab0c9e 0x2f540218ba71e2d 0xcf406888bb15e6)))) (q (q (q (w 0xb418f82fd0126 0x17a42998531032e 0x17e40028b5b04e2 0xcbc40b89090c9e) (w 0x2e7c0368eba80a7 0x381409583051502 0x1bf435b87010f7a 0x42c00286fb127a)) (q (w 0x2dec75d40ad85da 0xc145408e051686 0x1d9438586b912e2 0xbb413a80050ede) (w 0xbb405680530216 0x242447c8917102e 0x193c30c832f0216 0x2c84507859511be))) (q (q (w 0x13602681f50956 0x2d642028f311d15 0x2ce4359878904ea 0x3cd449e897107be) (w 0x1c0438287070506 0x14e176810b000a 0x13433b8673006d 0xbb40298304809b)) (q (w 0x1fd448488f9122e 0x2b60fa883480a7 0x205a05cc1f50fe9 0x12fc43440bf83ea) (w 0xdf479889030622 0x24f449c8a530d66 0x42c27d87010e0a 0x20d2063c6551212)))))) (q (q (q (q (q (w 0x2943b380c71236 0x7d448488f900a6 0x34168820d0216 0xb4c15280bf0172) (w 0x7d446f404d809a 0x14e0af804d809a 0x3bc48b867310bd 0x13405687c903ea)) (q (w 0x42c497404d80a6 0x12fc1a38aa70fb2 0x20440858e4480a7 0x12fc029835308f2) (w 0x217c77080d10a32 0xdbc001867704fe 0x36c420240538956 0x1c043c187b9060a))) (q (q (w 0x2ce426c81b90eee 0xf8408d8e2b0b6a 0x245c03d82ed1206 0x2cda03dc909000a) (w 0x283c42f82a501a2 0x23e427d807b0ce6 0x2b63a5883480f7 0x1ea05cca0f054a)) (q (w 0x59413b405380a6 0x274c0e588e3141e 0x19dc46c861114b2 0x57c46f87e90006) (w 0xdbc255805311ae 0x258c594404d809a 0x14e25589f30c9e 0x5ec46f800313a1)))) (q (q (q (w 0x136026836f0956 0x42c2da844b07c1 0x2fe2da83aa80f7 0x404080771175) (w 0x279c5db8a00818f 0x38e0fa8000819f 0x19c43028ef90001 0x3ce175882a81df)) (q (w 0x3cc0b882a50199 0x8ec0b687e90122 0x13ac54a88d48237 0x3bc46284bf0236) (w 0x2444b386fb135e 0x46e0b687e901e6 0x2142428aa3070d 0x259c37d89af0236))) (q (q (w 0x3bc462884f0122 0x7d40b687e901e6 0x277c32c40918002 0x2a0400c8b4a81e7) (w 0x1c640e6870b002a 0xacc6ec85250dba 0xf446b82b5054e 0x8ec17683a900ba)) (q (w 0x236445188db0c66 0x2354462857d0006 0x38c0b687e90026 0x4e000809111c6) (w 0x1e200acdb11699 0x238c4158cb905e6 0x236447185b50026 0x4c19080910006))))) (q (q (q (q (w 0x1fa404888e301c6 0x4e00188d902da 0x22ea00cc1a50001 0x23e201ec1170232) (w 0x253c325405d803a 0x45e00188308123 0x18f2064c0c90001 0x1d5a08cc2c30922)) (q (w 0x774053411b8346 0x4761af842b0902 0x4c65f18eb10c9d 0x364209ac49114ed) (w 0x25c443f88cd0066 0x1e143c189451412 0x31ac2eb848d090e 0x102c30d85970a4a))) (q (q (w 0x196c4b340338b6a 0x23f45c6890682bb 0x13bc018415f9232 0x162c0b5416989da) (w 0x5c6306829282d7 0x11ea0bdc4ef0391 0x340d540c5818a 0x62600687228307)) (q (w 0x21820c8c60d1005 0xc3c01541a5861e 0x6a615b82448057 0x34620abc0df02ad) (w 0x121c54241ab8c36 0x61e10b8186835b 0xa120dec59d0655 0x4409b41c18022)))) (q (q (q (w 0x72613f8000826f 0x20d0c1a10001 0x15f400041cb8af2 0x73e2b78000839b) (w 0x20eec57b0001 0x8c400041f38aea 0x22e045800083eb 0x2046c08d0001)) (q (w 0x1dc00040818102 0x1fe03f800080ef 0x20dfc1bf0001 0x69c00041c38386) (w 0x2260448000834f 0x20e8c1d10001 0x75c00041d383a6 0x4ee15b813a8003))) (q (q (w 0x151a0ebc48716a5 0x8c12d41f78032 0x348a011c0dd0252 0x165c194412993aa) (w 0x1ebc3888dd30b3a 0x213455086f11b96 0x7f615b823b013a 0x8fc03680510249)) (q (w 0x2abc35887730422 0x179429281a917e6 0x6a028c2b704b2 0x30fc607401b8b6e) (w 0x2d402a80b0824b 0x2c634d87e680ab 0x333a100c49d0061 0x12940a04207980e))))))) (q (q (q (q (q (q (w 0x5060a4820718b2 0xc92104c2eb0e51 0x822105c08900fe 0x261c477882d056e) (w 0x344070843f0786 0x1f1c6bb8953096e 0x83e215800302e2 0x20b2078c0f111b9)) (q (w 0x38c10780f9144a 0x10ac09e420f91da 0xd840e184f2827b 0x14a40d389c28427) (w 0x2f0c1784215839e 0x2de210ec971190e 0x17b41a084bf1c6a 0x27c210fc609160a))) (q (q (w 0x2cc057816302ce 0x58e2158c80815f 0x2c12032c0650e65 0x239a02bc05700b6) (w 0x27d454f41679dd2 0x11044a98200844b 0x1a3473442018662 0x8c64f788ca8453)) (q (w 0x1b1c11bce870739 0x50e0148142847b 0x17e468a8c5f08b5 0x8fe30686690cd6) (w 0x13e2122c16b1219 0x28401842479d92 0x28602a80b3012e 0x28420d84150061)))) (q (q (q (w 0x2ce6428d948143 0x121c24686351e71 0x9361ff8c568493 0xc212ac625060d) (w 0x23462c817b13f6 0x363a046c35d03e6 0xf0c55d417b8b8a 0x9666dc85a484af)) (q (w 0x95212dc5a71679 0x100c06742558ce6 0x5a408e8cc4819f 0x476006860d0902) (w 0x8ec1378247024d 0x1dc0408324848f 0x2065de823c80ef 0x37fc6628ae30401))) (q (q (w 0x806006842b0c1a 0x5044e08a03014d 0x81e0068149040e 0xd620a3c00d028d) (w 0x2241de84410582 0x2efc1ca838f00c6 0x34196842b06ba 0x16ec03c406383e6)) (q (w 0x7243ec4089899a 0x9860e487e6847b 0x9840e6899f1441 0x1c2c3788ec884cf) (w 0x22e04587be84db 0x7ee268810303f5 0xbbc6208db11c75 0x9343b0870b1cd2))))) (q (q (q (q (w 0x1d243a7871b106a 0x18cc37284991212 0x9c645c89090296 0x24f406a87010451) (w 0x40c11d8b851282 0x2f7c036806f05d6 0x233c45c89090206 0x30b43fa8835023a)) (q (w 0x233c20582710766 0x20d2114c917023a 0x30b43fa82719b36 0x102c28287610dfa) (w 0x11a448b811d119e 0x2e1c03c42298452 0x2da448185b5119e 0xbb40fd883480f3))) (q (q (w 0x1c64529835484eb 0x12c3938dbd0eb2 0xecc41a840b09a2 0x52c22480890dca) (w 0x152c46788b91212 0x8a45b4863300f2 0x18844c585048097 0x233c205804b0986)) (q (w 0x12fc0ae404b8452 0x345417680f900f3 0x2444e0861916a2 0x740ed8a4f1a86) (w 0x12c044c00d0856 0x121411486550cfa 0x261c3c6404b89f6 0x91a0aec4fb0786)))) (q (q (q (w 0x1ae4378830905c6 0x1d84037870b0dfa 0x42828c05044e 0xfc3fc81cb0816) (w 0x234c46089071222 0xc0ae8169067e 0x287425f8cbb1946 0x10ac69c89f101a2)) (q (w 0x576006860900ae 0x8ec1138129188d 0x99c01f80011072 0x5741b7811d039a) (w 0x182402b842b1a72 0x57632a878c8253 0x30043df8227015d 0x1ccc05f8a1303d6))) (q (q (w 0x16d4205815d05da 0xc27d87ef0fce 0x182402b84bf0856 0x1d843448b04815f) (w 0x102c58385050682 0x16d40e28828817f 0xc05f815d9192 0x2bc18f84bf0c12)) (q (w 0x7a45ec41db985a 0xc4547824b03c6 0xd7c611839707ca 0x76c24088ab039a) (w 0x350c06880570252 0x287465189f10fa6 0x12c3048003185a 0x245a025c00d090a)))))) (q (q (q (q (q (w 0xc9c09340579e4e 0x1c2c35c826d1cc6 0x301441a876100de 0x22e448484bf0a0a) (w 0xa5c12541e381b6 0xf0c61184090c06 0xc943d386830e76 0xf4072888b19f2)) (q (w 0x110465d86250c1a 0x117a072c42b087e 0x3943fa835903c6 0x233c2058cbb0882) (w 0x13ec48b860d023a 0x205c793842b102e 0xe6215803883c7 0x78e025848503c5))) (q (q (w 0x3120f4c2b50369 0x22ac062c0311846 0x3dc0b18cf90902 0x724215835906d2) (w 0x182421589f11976 0x121402581e30006 0x205c6df87f48097 0x40c6c341e38856)) (q (w 0xadc11d883503d7 0x12c48a849103c6 0x4445ea41e3890a 0x3ec15081008223) (w 0x26bc5db872f0222 0x2f2438287090d66 0x1c340de40fb856e 0x8dc6e283450036)))) (q (q (q (w 0x294c3c4830b045a 0x1d843ac875b0e16 0x73c2a2410185ca 0x1f6405f88288223) (w 0x12fc15b86090412 0x344651831f143a 0x6f600689f101d6 0x3440de82090ff5)) (q (w 0x19ea0dec2b713e2 0x73430b832d02d2 0x12440de42298c12 0x121450e8ca30452) (w 0x307a0dec00d09f6 0x8a40de88d1017e 0x27c425f831f01a2 0x13ec2428a1d1946))) (q (q (w 0x141205fc00d0c12 0x102c15b80fb0202 0x365434c86c68203 0x133c17782e5046e) (w 0x3ee205810101f6 0xb8c116802903dd 0xc2c1378a79013a 0x1c2c37e86f11792)) (q (w 0x7aa014c23b056e 0x12c05f41018476 0x36bc3fc404b83c6 0x19c472c8168817f) (w 0x2440068625010a 0x6f621586250ce2 0x23920f1c47911cd 0x36f408041ef8382))))) (q (q (q (q (w 0x20b447888e90fd6 0x12fc30481cb1d22 0xb9c032821e848f 0x23c447485b5035e) (w 0x6f412381c103de 0x10ac50e89f10fc2 0x3400181e30c12 0x18cc24b871b023e)) (q (w 0x1960a5804b090a 0x12fc15b8eb31059 0x6be759882e823f 0x8a4107811f11e1) (w 0xadc0d7411f938e 0x3acc41841af897e 0x12fc15b81af0152 0x1dbc37880508153))) (q (q (w 0x2304469815f0b2e 0x241c47e80bf1222 0x138c27486830152 0x34408f801109ce) (w 0x287465189f1063e 0x344e3814b0006 0x146025848500ca 0xbb449e8e8f0439)) (q (w 0x22ac19680c480cb 0xd6407b816319f2 0x328c4f88cbb06d2 0x121430480030856) (w 0x82028c1c900a2 0xbcc0d58bcf076e 0xadc45c8909106a 0x36f406640218c36)))) (q (q (q (w 0x3e425f823b05da 0xc9438d88a719da 0x18cc6d3875d092e 0x23b4215814b1212) (w 0x2a6307804b00a2 0x39a205fc7e10881 0x240c03282ed0e02 0x125c48b871b0152)) (q (w 0x52c4848633028e 0x2a6028804b11da 0x2454025814b0041 0x2fa010c0510152) (w 0x10ac01089171bfe 0x14402588ed090a 0x28404a83248043 0x1dc04ac17f0156))) (q (q (w 0x2d404b80308143 0x1dc0bf8e030142 0x144010807c812f 0x205c0c681e88143) (w 0x14447680210153 0x24246f840ab8096 0x8440b80ab122a 0x340c840ab80a2)) (q (w 0x2f241f388f8816b 0x20d4076817505d6 0x2d448a86ab007a 0xad405080ab122e) (w 0x1444768021102e 0x3ca010c4850096 0xcc3f6404b8b6a 0x1f844e583248067))))))))) (q (q (q (q (q (q (q (q (w 0x2a7c5a5812a80a3 0x138c27382228143 0x2d626e89e88157 0x2fe74881cb0381) (w 0x32146dc801f13d1 0x187c2cf8a090f12 0x1d543ad85e10c3a 0x2a8c6598a77152e)) (q (w 0x22e448488cf0816 0x3162dc870e803f 0x464467859700b9 0x1bc43ab87af1546) (w 0xb0c06d81451562 0x3b61a0813280bb 0x2592079ca2f0289 0x41c07e870b0d72))) (q (q (w 0x1a84506876105d2 0x245a07bc40b1546 0x1fd406d811d03d2 0x3dc467805d122a) (w 0x242401082b501b6 0x1a8a02ec7f51172 0x4b421880fd00de 0x1c2c2058a0d04da)) (q (w 0x1be55187610d72 0x2a8c3b086fd04e1 0x3de01088ed119e 0x47448b867d0111) (w 0x18c48140898972 0x5043d780310052 0x165c48b8dd30292 0x22448a82b71606)))) (q (q (q (w 0x2424010801d11f2 0x3dc00687f51172 0x23b43fa805d102e 0xa4405e8e068063) (w 0xc2c506812d0422 0x36c182829d02b2 0x186c079405d856a 0x340f84063922e)) (q (w 0x2f600682d08113 0xc72053c00d014d 0x3473640f7801a 0x41e00685a881fb) (w 0x4da08fc00d11b9 0x34042412d801a 0x4ce00689c0810b 0x245a006c00d01e1))) (q (q (w 0x2dfc49040f1828e 0x1f44219830507f2 0x1943808783031e 0x183c17689030b6a) (w 0x245c3f08ced1a2a 0x10ac0a3818b0156 0x4de03e80310966 0x248430c80791a29)) (q (w 0x3443fa81b50206 0x20d417980310316 0x369c61387e11892 0x4dc03e80310316) (w 0x18a03cc03101e2 0x110406887e11bfe 0x12b421582b70042 0x1f403c89150062))))) (q (q (q (q (w 0x1e618f816080c7 0xc6018801100c5 0x18e048823503c9 0x58c0b8846f0079) (w 0x223a03ec60d0856 0x1f410a803d0072 0x1c040d840398856 0x361a01ec2b500ca)) (q (w 0x39441a81e51142 0x183415a80310856 0x23b479389170476 0x37c30f817680cb) (w 0x2a740dd8187021a 0xbac4958d870412 0x213441a823b056a 0x205c45c89090042))) (q (q (w 0x205c03289151206 0x792032c8ed119e 0xc421580e51a16 0x1c0c068852e80fb) (w 0xe448d820911f2 0x10ac48a873b106a 0xc4793891700fa 0x1944768817056a)) (q (w 0x246c4c88dd28073 0x47448a88350b2e 0x7447c803d122e 0xe448182b50042) (w 0x23402b4065902e 0x23b401c80650062 0x2a448a4039902e 0x20d202bc0391066)))) (q (q (q (w 0x19635580f91b0e 0x15c48b823b056a 0x15e48188170072 0x1cec37481b31229) (w 0x1f601880210856 0xad403e8065122d 0x205c01c80570476 0x15e268809e8073)) (q (w 0x48461685a11229 0x20d401c814b0062 0xe62688ed88063 0x33d2032c2c30269) (w 0x241c48288f31772 0x76c21f407d8006 0x12e43e980d1001a 0x174408842b13ee))) (q (q (w 0x102c35c88af0e16 0x2a8c3b086f10d8a 0x185a02ec00311fe 0x19ec03e808d8396) (w 0x1824001890700ba 0x3284561405d89f6 0x2c1467c834103ca 0x28343ac80f914a6)) (q (w 0x84215840b1546 0x12a03ec0310c12 0x16142c5891105da 0x206c02b87fa8123) (w 0x1f406880db19fe 0x84018805d0816 0x244065832280af 0x341c47e407d8816)))))) (q (q (q (q (q (w 0x19ec046807d1232 0x1824010805d00ae 0x3202bc4fb0062 0xc467f87d3015e) (w 0x3401e87d6801b 0x1fe401880030fde 0x234019400d80ae 0x1fe4006867b0fee)) (q (w 0x15c00287f10fde 0x13ec01886090006 0x18942158062801b 0x1824338808d0067) (w 0x15e0068031007b 0x24da02ec00500dd 0x1a0c031cac30682 0x1740688443063e))) (q (q (w 0x1d644a28a53048a 0x842158aa30eae 0xc4001800d02e2 0xc7c031406f80ae) (w 0x174068844317de 0x1d644a28a53048a 0x5c42158aa30eae 0xc4010806f0006)) (q (w 0xc1202ec057001a 0x1c2c55889a30286 0x213428387610eae 0x8243ec4063856e) (w 0x52c345406f856e 0x10ac03780d112ee 0x340b887f709f6 0x17402b80310006)))) (q (q (q (w 0x15e338813c801b 0x1f9c018800302b9 0x17600688d3001a 0x1f9c03ec1011051) (w 0x17401e88d1056e 0x782006c00d0062 0x16d439983411a06 0x3a4447388f105da)) (q (w 0x10ac30480030396 0x3e434f8b78807b 0xbb4399821f0682 0x1762da842b0c12) (w 0x70447288e711e2 0x2fa01ec003007a 0xf43f540918c12 0x15c019403d8122))) (q (q (w 0xc01e81710ce2 0x374a019c00d0062 0x1ebc1378c851e6e 0x1bc42f086f50ee6) (w 0x8ec04e80f31562 0x28f44f8403d856e 0x241c01e80d101b6 0x19ec00280030366)) (q (w 0x58202bc609011a 0x241c47e803d1736 0x10ac00180050366 0x364202bc9c700ae) (w 0x1e8c4b887d905e6 0x1fbc3fc82b71522 0x15e4e3800300ae 0x83c40680db0079))))) (q (q (q (q (w 0xc4001802111ce 0x2c096409f800a 0x1aac69081cb0153 0x15c4e38031013e) (w 0xc4010800d0066 0x8fc170874c813f 0x1aac274867501f2 0x271c001809f0fd6)) (q (w 0x84006803300ae 0x20cc46840338062 0x234c00188c90122 0x23405486aa80af) (w 0xcc46380570cea 0x3600680310c12 0xc2019c2fb0071 0x6c2006c00d0392))) (q (q (w 0x19ec3364039856a 0xf9473f4057839a 0x1cb40f28189014e 0x10ac5b783331156) (w 0x3e41fc80328123 0x1fc58283971062 0x208c3e9875d0266 0x73430480030856)) (q (w 0x241c17681851022 0xc400680030fde 0x71441740338042 0x16d402e80910fda) (w 0x27e0068031039a 0x206c3e984b90251 0xc43fc88390466 0x7ba019c033013e)))) (q (q (q (w 0x239c478805d0122 0x340e680030066 0xc400680570062 0x462019c00d0022) (w 0x10fa02bc9831342 0x81c1c08e7f0452 0x1e7c080883680bb 0x52445583810123)) (q (w 0x47a04fc1cd133e 0x140c2a484bf034e 0xc2c6e985d50b2a 0x1bc438187570f5e) (w 0x1e7c04f809d1562 0xccc45580d10702 0x7340a4899f1a7e 0x267c690805c813f))) (q (q (w 0x1762158149039a 0x2460e6899f0122 0x1744281849f11e5 0x374c5a685971b2a) (w 0xba43d7830b0dc6 0x162c2f0861d0c3e 0x1bc438187570ee6 0x27455880f31542)) (q (w 0x29e42680050476 0x295c40780791021 0x24405380d101b6 0x1743cf8003013e) (w 0x1fb2048c1cd133e 0x34469f8a5700f2 0x2443f787f700de 0x1be0e6899f0006))))))) (q (q (q (q (q (q (w 0x20343f582331059 0x348402e806f00f3 0x340198021039a 0x3601881c90062) (w 0x75446f4021806e 0xce00681c68063 0x2e3201bc491003d 0x1ac43b383a5034a)) (q (w 0x17670c8597024e 0xac091876d1755 0x38642cb805d01aa 0x1be5af883480bb) (w 0x4ac63d80d50d39 0x1bc43c281270046 0x2eac3b787670d72 0x24611d83b70766))) (q (q (w 0x11b423587350299 0x3ccc11d80910dca 0x2460858a390a4a 0x25a450682e90029) (w 0x2f6a00ac23b1282 0x31fc3b0809f8d3a 0xe745a685990a0e 0x5406e80d51e16)) (q (w 0xe74785895e802b 0x3944053c31315c2 0x242445c84871bfa 0xadc659800d11be) (w 0x2be29481108153 0x2a5c47c81970b2a 0x102c0548d0707d2 0x30448a82b7119e)))) (q (q (q (w 0x2a63fa800d11be 0xac56487030101 0xf6456740818b2e 0x165c04083ff0d22) (w 0x242445c895f106a 0x23e42cb81ad06de 0x237c48a82b7003a 0x12340e38e51001a)) (q (w 0x237c06089150fea 0x60448180a9001a 0x2a400e88f90b2e 0x240c0608915056e) (w 0x1ba040c00d11be 0x233c00688df1ca2 0x2a609d812680df 0x1a4c1ce806d1e16))) (q (q (w 0x2fe1a381b715c2 0xe7454f8f0b02e5 0xd1c0db84c71b06 0x32e15a8cf28183) (w 0x141465685d50615 0x1d54093825304a2 0x1c2c35c87670e62 0x5343a3873f1272)) (q (w 0x1494372846d08d6 0x8a065c0cb1c32 0x1d8471986b90de2 0x14042f584270852) (w 0x8e065862f18ee 0x3cc45ba8c7b0d39 0x1ae449c87890256 0x1d843aa875b069e))))) (q (q (q (q (w 0x16642038d670d22 0x242445c80330046 0x23e41b7800d11be 0x237c728806f003a) (w 0x123402e40cb801a 0x242445c8033191a 0x237c2cb81ad056e 0x12340154033801a)) (q (w 0x2a5c56481a9016e 0x19345a687570eaa 0x6b40cd80330cae 0x32c15b85971ade) (w 0x1bc1b7801d11f2 0x3446f89091172 0x2b2015c7f50102 0x237a019c915056e))) (q (q (w 0x3bca02ec00d0172 0x1be34687470e16 0x109c3408a8717f5 0x6a43908df88103) (w 0x1d442ce8685007a 0x42c04084e117d2 0xd1c79982b70e96 0x1fd402e8032807b)) (q (w 0x23b4010800d11be 0x25c3e8402b8056 0x1e8a019c227045e 0x251c354405d946a) (w 0x27fa040c49112de 0x25e20584ff0176 0x13e176823b009d 0x1244205807500c5)))) (q (q (q (w 0x4fc244815a80c7 0x55c367825f033a 0x1a3436e80df10ca 0x1af417482e3045a) (w 0xc141858373022a 0x1bc436289391de6 0x1d843ab87550e16 0x8ec15a840b0a0a)) (q (w 0x2b6030883480eb 0x237c05bceaf119d 0x357c0b740b9801a 0xa9409c84b90812) (w 0x334698891501d6 0xbac0898263102e 0xac41a84cb00c2 0x8ec00688df09f6))) (q (q (w 0x205a00ec0b9003a 0x2b600688df015a 0x147429083bb1c41 0x224449f80328173) (w 0x2e433989151e9e 0x22dc175893d0e02 0x64c0758021106a 0x5f400688df095a)) (q (w 0xac00e88ed015a 0x2e4c5208b1c803b 0xae2e18e4e8043 0x204440d8f291011) (w 0x3ca405880a28067 0x202c04088c48147 0x102c74d408191c6 0x2b606d80031062)))))) (q (q (q (q (q (w 0x2c641c81051ea1 0x2e6463816711e1 0x2f74483809711a5 0x20401982c30922) (w 0x25e00e8003001a 0x202c462840b00c9 0x238404084c90c36 0x25c585406591c6)) (q (w 0x19400e80030992 0x3cb448c4081801a 0x19401980810ff2 0x19600e8003001a) (w 0x4c79480ad06a5 0x4c019801d001a 0x20600e8003001a 0x1f9c05186af1e11))) (q (q (w 0x4c01980811192 0xce00e8003001a 0x241c4698cb90161 0x4c00180330ff2) (w 0x2b5a019c01d001a 0x2e2040cf090216 0xc00680130066 0x59a019c065003a)) (q (w 0x231c47888d50006 0xce00e800d0066 0xcc032c1c90039 0xc03088308067) (w 0x28245298072812f 0x1d543ac822f1272 0x121404085071912 0x102c5fc80850b66)))) (q (q (q (w 0x1fc403a4081868e 0x12fc7a881130216 0x1d600280970102 0x4a040c10b1309) (w 0xcc006801d00ea 0x1d5474b808480eb 0x18147a88b55097e 0x25e1a386250ce2)) (q (w 0xc40887d71bd6 0x1d400e800d0026 0x355453e40758066 0x9cc77381b90e56) (w 0x4bc70c893d0ec2 0x3c2408586af0d72 0x23243f388090476 0xc03a889f1196))) (q (q (w 0x72400e800d0026 0x28c43fd4075803a 0x2d543578cbe8147 0x189433886050216) (w 0x203400188e7068e 0x4c03a855b118e 0xce019801d001a 0x2384205811b0431)) (q (w 0x1d6006816d184a 0x2b63f78f2d1209 0x2043f880630fed 0x740328003015a) (w 0x202a031c03300ea 0x18e00680630146 0x9740ad8027000d 0x4fc37886c50d76))))) (q (q (q (q (w 0x187c07f8109020a 0x323403387610bca 0x3bf460182051b4a 0x231444f87e701b6) (w 0x19424882c3001a 0xcc03188d11012 0xc04088e6800f 0x156c46388d5101a)) (q (w 0x1e003801d001a 0x17f4713836919c9 0xccc2a4854303a6 0x16542cb88d70aee) (w 0x1fa4001823b00ae 0x3400988e102da 0x3c22013c007003a 0x2884488800503ce))) (q (q (w 0xce26084c70992 0x25c43b08bb10081 0x250435786b9042e 0x3c2415682bf13d6) (w 0x10606d8a7d0216 0x185c2f785f30329 0x106002804080af 0x241c007804f11e5)) (q (w 0xc00288ff06a6 0x2cbc01c400f803a 0x18441c85b505da 0x740198c1f001e) (w 0x9c00e80330082 0xad453e400f800e 0x7344cf8c1e8067 0x3c019801d0073)))) (q (q (q (w 0xe62007c027000e 0xce1fc840f0116 0x1ebc26382b10231 0x1d5c17486f10a06) (w 0xb0c0d18295013a 0x17f463940418922 0x111c1cf83a3078e 0x104068884519ca)) (q (w 0x73431983330066 0x35c08783048067 0x1ebc0fe870b0dfa 0x5846b78119005a) (w 0x8ec01987ed0b2e 0x72442687f10fde 0x1244161836f0006 0x1c796801d000a))) (q (q (w 0x18e2007c027001e 0x19346ca8dad0bc6 0x1d1c3b087af05d2 0x32c402480dd01aa) (w 0x1e7c05480290e9a 0x386440d80ef1032 0x204c402810b1b6a 0x1f5a013c0031022)) (q (w 0x74013801d0392 0x3c006880b000e 0x1c5088078800f 0x3e0b687e8800f) (w 0xad400682091055 0x36c15a88ad01b6 0xb60e487ee804f 0x3c00e80610479)))))))) (q (q (q (q (q (w 0x15a013c00d004e 0x267c40d4033839a 0x202c026807b0396 0x2022020c0031022) (w 0x275c3eb80410066 0x13ec4e384ab0cee 0x9c003801d001a 0xadc3a587fa800f)) (q (w 0x1044eb87d68083 0x9c003800d1016 0x4e00988e0800f 0x7645ba8aff0d19) (w 0x1d5438586b91272 0x132418985050ec2 0x336457d40278816 0x1d84385830505c2))) (q (q (w 0xa9425f85950a0a 0x19c44ca8085130e 0x102c0138d75120e 0x9e00188ff115e) (w 0x267c0858cc9120d 0xc01388c9039a 0x239c48284b9005a 0x1ec46340278006)) (q (w 0x2016c0271b6a 0x72c083804183ea 0x28c404b8838809f 0x4c013802d0216) (w 0x15e00e8007001a 0x234c4ca82a500f9 0x1c01684b900ae 0x15e006801d0026)))) (q (q (q (w 0x23c44ca82a51bc5 0x1c25c802d00ae 0xb6006801d0026 0x340098b35004d) (w 0xb44e388d1000e 0x3400987c1003a 0x10fa016c02d003a 0x15e19985470bfa)) (q (w 0x8e260839b0045 0x23f4030c091002a 0xfc0858e1900ae 0x140e6836f1222) (w 0x10c0e6899f1b6a 0x20b201fc4b9149e 0x267c01f88f11cea 0x740e6800d0026))) (q (q (w 0x10fc2fe877e807f 0x23ea02bc3330732 0x10c03f805700c2 0x140e6836f149e) (w 0x271c0858e19121a 0x386479980148087 0xfe473040158216 0x211406887e1141a)) (q (w 0x8c00a40618666 0x121425b806111f6 0x24344e3810b0086 0xdbc0e68005007e) (w 0x340098027005a 0x20e200ac01d000e 0x3d42011c4b9010a 0x3ca45188023097e))))) (q (q (q (w 0x54130801c805b 0x9ac4d98072807f 0x24e45048b0d14a6 0x141420587550eb2) (w 0x3ca45188023097e 0x1f62011c02d0816 0xe40e487f91cea 0x4c0138023007e)) (q (w 0x542ad801d000e 0x7400a8c1f001a 0x14c0b289d2802b 0x150403b804e8047) (w 0x148472c88570842 0x17bc2f989891702 0x3f40468165037e 0x12cc01980231ba2))) (w 0x29643f0875d0cee 0x1c00e801500e2 0x2b 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1044931881714614408),(1,2040039),(2,67),(3,1278005),(5,10201784453),(6,1761333),(7,14362001432),(8,15101255881),(9,136903559970902),(10,1015861),(11,69826370830358),(12,15369281588),(13,1657384043413102665),(14,2031669),(15,74960780076743077432885308),(16,4686036000205011566614),(18,7564011834922329342097),(20,130870832136740225329569817),(21,9408884439712907468966),(23,1031442525657808948),(24,16644751487),(26,69826371223600),(27,74960780076743077432623133),(29,136354811420724),(30,1405117106305249997200996117603322731111555097),(32,8560077471406493933704),(34,3468379716069084962823),(35,70125999554378543873982599),(36,8389091350),(37,4686022493257306079294),(38,1139536065151549513),(40,8449599695885033422982),(41,9445872501804441862332),(42,7674638256168252833927),(43,9298203974172010946696),(44,153933708468232),(46,14056914436756376961046),(47,1148541613527728276),(52,4612235516959581970452),(55,103669300038968640119291908),(59,9799082121),(63,13490004103),(65,842263300809064500),(67,14161658060),(68,12483674284),(71,4686036001307274756156),(73,103365100068916),(74,557138911773334887366260826248),(76,572017632728301606),(77,4686036001307274756144),(79,8782461641695028848262900621557764),(80,119996218102232281298124804),(82,125732196278453124106231830),(83,1182071540700742933386846134506686009466626070),(85,1031448024693047511),(87,129757876101284),(89,59485488382477503791283538533353472046),(90,21103644603739337658778825546034151455),(91,136352864411735),(94,139100905914420),(95,1393940871747516479142585094824071128361934870),(96,11419163621355655159412665086562149398967568449542),(97,12013690932),(98,59485184138905808780496886025861677100),(99,136349240926345),(100,136904297742360),(103,58488567378209362339718681320772435999),(112,10537312308),(113,2039860),(115,125907571548307),(116,10000425012),(118,1148539965199794247),(122,10000310324),(123,990907380098187316),(125,170158797820741758614381871826750654373913),(128,32988905857049),(139,16710942750),(142,140204712845513),(146,1116961434312867862),(152,9445872512798283079868),(163,140204712927447),(164,140202162643145),(167,1144037465621504206),(170,1441203012210237461),(180,140202699579596),(181,208915598762037),(189,77078097843478997297913991),(193,8560320698770512724020),(195,53331213279271),(197,139103322169492),(199,21475876881),(204,563006585048571949),(207,1315106070263537668),(208,11611185204),(223,11745419399),(225,15503515783),(228,2039961),(229,16712016101),(230,16712016073),(231,15638257893),(232,1450149),(234,16644038743),(235,1585335794821455903),(238,15638241481),(239,2150175606465101724096830399414301),(245,32988704530457),(246,123709487816756),(249,15638257865),(251,1044961022799544372),(252,126034501461787381667758092),(253,4685909887870707163161),(256,9408879932815751962676),(257,8560329695528098078856),(258,563003286044237884),(261,13490077833),(265,1071984270166794375),(266,15504023685),(270,15237978961275870044222),(272,68725986926652),(274,983027758150590121552694681609),(280,202323562160225),(283,32039854985043497655418929),(286,16710352920),(292,61147023362351554587746831534156890156),(294,193520556695583),(295,13578406980197492211757),(298,1148557008301170740),(299,138554371514557),(300,500916249230891888801879323561353275621420),(301,9408979014206778736845),(305,68725315641375),(306,12684795956),(308,846774597487591476),(314,1116962533086461977),(316,1253428),(321,176477454934023),(326,170428396429334),(354,1711436584051908637),(361,139100905775156),(364,563000534982975510),(365,9408979024651467956276),(367,990910128676118580),(378,564567156582745544206926979124),(379,125357748543540),(390,3800466180030908145689),(394,120960708747316),(397,118210989957172),(402,9798992004),(415,1026932878649892996),(424,9408947487359112798260),(437,1139528916379344948),(442,2251609938311388875172779078991902),(448,14832746653),(462,15053020595190753755202),(474,7220787912409933663549492291813412),(476,463918595072901145),(513,1585335794821341257),(546,9076811512392852275335),(589,9076816019291618295955),(633,1071984270166769830),(634,328800157871292433),(651,1914090322020401200),(691,136352931848208),(713,210015244632123),(720,562979092560052248),(728,138554371571884),(732,196819494387759),(749,495455338007855152),(773,9445881510652762874046),(819,3579082729298287910937),(833,125908712800453),(847,197370860912662),(848,436899746289270844),(853,140202833797270),(854,1860034479557951510),(857,3449113),(859,3514649),(860,3547417),(869,3547423),(878,1783483730447679532),(880,1819512527466643500),(894,3547447),(895,19949194611137382822494212),(905,20771337609745775394498664061647290372),(914,3481929),(917,14942340130748496445506),(933,391846156487090201),(947,3416421),(952,37783433363963737478234150),(963,193528878342224),(964,3481969),(996,8523538463),(1009,7379161553578062700611),(1017,1616862093603823717),(1049,69827377815605),(1055,1148557008503054546),(1066,14942159953224739758086),(1076,9408979015306290380975),(1094,123708817088660),(1096,15100780691),(1110,391846156487041044),(1117,136349240836228),(1147,32946955232168386186657838),(1152,175930249560109),(1161,32040297616812779986280454),(1165,21475328031),(1166,767549120781034768296862334980),(1182,3383607),(1183,14698127508),(1186,3416445),(1190,1720444884832018494),(1194,3210102802479491235860),(1197,227057674731542),(1208,3383679),(1211,9298167939327006572692),(1215,3121521),(1239,3514721),(1264,3023207),(1277,1044947826982305928),(1284,3383655),(1286,3579082725447514112020),(1287,140204712927420),(1316,27649359932),(1319,120959769223302),(1321,3449161),(1344,21475876912),(1349,2810167),(1358,563017030140674077),(1359,14647043593583743614985),(1361,193520556802121),(1365,4685936921015491280927),(1367,563017030878797872),(1384,7139717697535322614285582689419268),(1393,1040455223410835663),(1394,328796859336409105),(1396,9335097462319832473764),(1401,279249566853939220),(1403,170426852696089),(1409,69827377725500),(1410,135254360244374),(1440,16643203095),(1441,1261048030455603207),(1451,14094708658023879139353),(1453,170428463259667),(1476,15975303740284385574934),(1478,1603350193733673028),(1488,127008492937417),(1494,168797668150216573936684183442075429158916),(1499,1585320400450560031),(1511,572024229194088508),(1512,194066352693273),(1519,2951807851951399550984),(1525,9076798001593969737874),(1529,563017030878871612),(1535,1657393389127729200),(1543,563009331210453014),(1544,563003281815871513),(1547,1711436585126076507),(1553,15436906723),(1555,139103322169540),(1567,2031679),(1571,170427658002457),(1572,1067478469435760772),(1577,421967749342159459622477478531062644752388),(1602,1612345298024783945),(1603,1720444883556876350),(1607,9408884439714182652111),(1608,9335178527112722612397),(1625,563003284903239740),(1627,9224480049372071608498),(1630,16912449632),(1634,135254830145734),(1653,1139548160517439645),(1668,136354543149262),(1670,1020094631340550533447124434950),(1674,138003609215111),(1675,130307430326444),(1680,140204444549345),(1681,21475229727),(1687,423355409080950803),(1698,122060220457095),(1705,122060220211335),(1716,175930383761439),(1719,4612149944718371233828),(1720,30830043577577798159613956),(1730,20871348255),(1735,9076870068535266394247),(1736,1720444885033345086),(1744,227055661408287),(1747,139103322169477),(1753,2535563670948496279326199804018734),(1760,208915598770235),(1769,1711436585126035509),(1776,8377269068685465818510895134269462),(1777,8264573738418889465881),(1791,1148541614467727495),(1792,69827176546364),(1794,153937466564628),(1808,1148554259522642124),(1811,70126184003803232857030790),(1815,1564845),(1845,423386195809214484),(1870,572025878327058461),(1885,262463237855234218180017823750),(1888,1026935627428962436),(1890,572025879065829446),(1913,222122824515644),(1915,1612345298226176079),(1925,15089733919008555704326),(1928,13134568224772870938629),(1935,12618036868861837647879),(1944,153933305790469),(1945,56630687506439)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2711031 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0xe54713835b0701 0xccc073820b00ae 0x20aa011c1cd0006 0x131407d4027801a) (w 0x236446d88a3004e 0x2314659801d0006 0x9e00a82b7001a 0x9c10280fb1055)) (q (w 0x236c46c88c51966 0xadc00e80031146 0x3c2a013c00d002a 0xadc4568ef30506) (w 0x132c08b801c805b 0x4240604033804e 0x8c201cc0bf01fe 0xe201fc16b12fe))) (q (q (w 0x102c659803f104a 0x20a42658015056e 0xce01380330996 0x232405381051061) (w 0x7400188af11fe 0xcc1028221004e 0x2b4201cc015056e 0x1d8406e80d51e3e)) (q (w 0xadc01488ad0e8e 0x1f8c18688cb007f 0x5401380330072 0x2e342dc8712804f) (w 0x1ebc6e08dd30336 0x35bc0cc876f0ef6 0x235c01485250b2e 0xc00688db11b2)))) (q (q (q (w 0xa600282b7003a 0xe72019c2631061 0x884002872b005a 0xb626384c1056e) (w 0x8bc06e80d5013d 0x1a43d7810b0376 0x5ac47a8771155e 0xadc2c2858b0b0e)) (q (w 0xb401f4039800a 0x1401480330072 0x34013836f0046 0x18cc003801d0006) (w 0x278400d4027802a 0x354037401b9dee 0xa6456845501ba 0xadc0138de311a9))) (q (q (w 0x8f4013c015001a 0x1c0a585a1003a 0x20aa013c027002a 0x5415b800d0202) (w 0x20e40e58d20805b 0x1d2c08b8833105e 0x1740b54033856e 0x165c00d40398b0e)) (q (w 0x1427d8033007a 0x45c1a380391066 0xa408582b70e96 0x141a38f330072) (w 0xadc3a581170216 0xb415b874b1052 0x6e00a801d004e 0x3c0e482630fb1))))) (q (q (q (q (w 0x5400e800d0036 0x23cc0108906801f 0x6c41988388037 0x8ec016810b0e96) (w 0x73469082b70006 0x3c00686330046 0x5400e8007004e 0xdbc0648026800f)) (q (w 0x1e00e8007001e 0xdfa006cde10d59 0x9e2007c34b00da 0xb4c6754015800e) (w 0x1fc1ca401b800e 0xccc01781dd06be 0x3e410e401d800e 0x8e21e82688043))) (q (q (w 0x30c0498645196d 0x1c0118650804f 0x9e00380268047 0x2454014c00701c5) (w 0x5401487f4805b 0xce2058274805f 0x7401488cf005e 0x1f4403580408073)) (q (w 0x40c27a81bf17be 0xc7c29e88350112 0x20c00d80511922 0x233c25c80e106d6) (w 0x640498029003a 0x554551403d800e 0x1adc4d78701024e 0xbac62386fb127a)))) (q (q (q (w 0x8e441a803f8206 0xf440b801904d2 0x74467840b0c4a 0x962020c0070052) (w 0x123c24486b50f12 0x49c120822d0456 0xbac01f8af3141a 0x20d4021c40b0206)) (q (w 0xf440b804101a2 0x189420580050a5a 0xbc4818039122e 0x7401488cf005a) (w 0x32140078bac807b 0x123c2448a0914a6 0x17a406c87010e0a 0xfc021891b0d42))) (q (q (w 0x205c41a840b05d6 0x240c01e82a505a6 0x233c48480050a5a 0xb4014802f003a) (w 0x5ec45d400f800e 0xd4457480270112 0x14a40e780af042a 0xe448b860d001e)) (q (w 0xa400c802d0856 0x89c01a400f800e 0x642ca853d0002 0x84380401d800e) (w 0x8c1528305002e 0x183c48185b5003a 0x111468a82ed0bea 0x354c6a28339122e)))))) (q (q (q (q (q (w 0x51c07488bb0156 0x62c6d384ab184e 0x64014800f11da 0x3e003802d0856) (w 0xec05b40178062 0x76003800f11be 0xd1c799800d1a19 0x834434810b1206)) (q (w 0x96c05e88171c42 0x12ac507867304aa 0x5c48b801d11da 0xec46788b91212) (w 0x3c46f80150fea 0x1c0718007122a 0x3e00a87f4801b 0x73c05782570a8d))) (q (q (w 0x1c00c800d0c66 0x5e5a0800e802b 0x75c5db81b91b65 0x100c0028af71236) (w 0x24f43848761106a 0x7635786b70d72 0x233a010cd8515ed 0x3c476803b0066)) (q (w 0x9245514023800e 0x1bec15d8789135e 0x1462381eb0df2 0x90c41a80278816) (w 0x49c798806d0dfe 0xec46780050256 0x23b400780170092 0x740038903001a)))) (q (q (q (w 0x242448180170092 0x3c476803b119e 0x182a00bc007001a 0x1a0c0b485b11c5e) (w 0x2bc64781f70786 0x343198529039e 0x7a00ec0070032 0x240c00b8491057a)) (q (w 0x19fc0118917003a 0x23b401d800d0c66 0x342407b4017800e 0x183c5718d8f0abe) (w 0x16d44818529039e 0x10ac30d8e010b66 0x7b440b800d057a 0x121416c401d800e))) (q (q (w 0x331407c80f7106a 0x183427486ab1bfe 0x3415e801d122e 0x5c0f688170856) (w 0x292200bc00711be 0x2a2c112401d8d5a 0x3cc409386dd123a 0x7435782bb0256)) (q (w 0x42c02480050d5a 0x3461f801f868e 0xee40dc8f331212 0x233c00b800f068e) (w 0x8e00389030076 0x109c50480b30c71 0x255435785e30bce 0x42c02480051c0a))))) (q (q (q (q (w 0x7e2016c2bd068e 0x8b4162859f02a6 0x215436886e1033e 0x2944a2802d01b2) (w 0xee40dc8023057a 0x14b44818f33068e 0xec4678909000a 0x5c085800d0092)) (q (w 0x145a011c007001e 0x1ad4206822f0b66 0x16c09587d109e6 0x70c000806b00ee) (w 0x16c404981ff0306 0x540fb85950786 0x8c29481cf015e 0x233c00c800d0c66))) (q (q (w 0x5c007803b0216 0x1e1c16f4001800e 0x2f7c35c831f0ec2 0x3600381030256) (w 0x600380e30001 0x38200ac00704d1 0x1c0744017800e 0x8e00382648033)) (q (w 0x30a016c00701e9 0x1c1694031800e 0xd600382da8067 0xbda01cc00705e9) (w 0x1c37f403b800e 0x1060038314807b 0x7b2021c0070635 0x1c1b5404f800e)))) (q (q (q (w 0x15e003835080a3 0x80202dc0070341 0x8340444007800e 0x64016832480bb) (w 0x5e41ed80c48033 0x1ef437e86cb051a 0x14946438aab0d3e 0x23e448489030b6a)) (q (w 0x205a016c00105da 0x2454020861b153a 0x7cc1018131029e 0x233c2b3802d1742) (w 0x63c3e882ed0caa 0x246c1528a81045a 0x40c268895b0e02 0x102c0fd402d906a))) (q (q (w 0x3c1768835005a 0x23b446f86550cfa 0x3b041e28054805b 0x260008009067e) (w 0x23e2016c0290059 0x75401640558002 0x3aec702402d8052 0x7479986af0372)) (q (w 0x42c1a386ad0772 0x18625f8b56803b 0x2faa031c0110059 0xee000842b0076) (w 0x122c2d1821b0169 0x847008bcf0926 0xaf474e804917e6 0x8617d81030c36))))))) (q (q (q (q (q (q (w 0x2f3c249848b06e9 0xaf41768b031c02 0x242430d802d09f6 0x3452032c8171172) (w 0x14c00486510a22 0x369c61380191892 0xa94000818b0956 0x32f46918d69044e)) (q (w 0x63c3e8802d09f6 0x3c446294009906a 0x188412783b511ee 0x32144a685930bca) (w 0x25c43b3878916b6 0x1c0c383893d1412 0x2640dc80090e02 0x23e400285b50a4a))) (q (q (w 0x446782ed1212 0x26031800880a7 0x48401d80611069 0x1c0449e89710c1e) (w 0x18c02989030012 0x840324009805e 0x2424002802f102e 0x24027800111f2)) (q (w 0x237a004c029005a 0x237a009c0090026 0xdc45c640218012 0xaac1e88767018a) (w 0x23c025822d0f6a 0x3b143f9809b1b22 0xc46c85b50a4a 0x4c30d85970042)))) (q (q (q (w 0xbb400488db11ae 0xa441a87c90002 0xddc00580ec8007 0x141418f8c49097e) (w 0x1c944d780510036 0xfc37c86fb102e 0x18940908835188e 0x245c01a88cf0816)) (q (w 0x2611c80030002 0x10ac0a3860311da 0x1894007854b1846 0x245c46f860d122a) (w 0x552005c0010006 0x199c6d08e6b0e02 0xf2009c2eb0996 0x39ac3578d2f1e62))) (q (q (w 0x42c26580131b42 0x3ccc010c8350027 0xb6002800f0016 0x23b4507802300bd) (w 0x245c0078121005a 0x23b2011c003122a 0x134010cf330042 0x2c2248023119e)) (q (w 0x4002800f122a 0x3e1c080408017 0x11044bb80310935 0x303a011c019064a) (w 0x20d42cb80f905d6 0xaf4011835f160a 0x10ac0a4800f102e 0x183431980110086))))) (q (q (q (q (w 0x46001891711be 0x8e15582e30609 0x2c2a58c230021 0x1b72008c00100aa) (w 0x5454f805b00ba 0xa9415d82390486 0x340248c0f004e 0x5c205810305d6)) (q (w 0x165c2158057106a 0x2c002854b1846 0x245c46f860d1212 0xbc0088055119e) (w 0xda013c0010006 0x9c40b82bd0022 0x48401d40278016 0x13a4008860d005e))) (q (q (w 0x245c46f802711da 0x165c60740118006 0xb600b805e804f 0xaf441a82eb004d) (w 0xc48b802d102e 0x1401680208063 0x440178121122e 0xc447640218006)) (q (w 0x205c09088351822 0x42c00580550042 0x7a010c011005e 0xee40dc8f33003a) (w 0x2c00282eb068e 0x233c008802f1212 0x293a005c8350042 0x24fc446820b008e)))) (q (q (q (w 0x4600b8891095a 0x20d2007c149001d 0x5200ec8171822 0xcc68b805b0012) (w 0xbc31280510036 0x237c02788ed002e 0x260018001122e 0x8ac067891317a1)) (q (w 0xbac0118d231202 0x100c5db82368037 0x26bc6e08c1717fe 0x1c1c38489450f12) (w 0x34036801b0e06 0x245441a85970816 0x3c47688cf0012 0x23e44848005009e))) (q (q (w 0xbc46f800b122e 0x1d82004c0030002 0x3612684cf1712 0xc46f811d122d) (w 0x77c0a8800c801f 0x34c35c80a0801b 0x2a8c506876101b2 0xaa411586dd001a)) (q (w 0x102c48d8d230572 0x35c2006c2eb0206 0x3cc45a1818701a6 0x24f43598af7024e) (w 0x40c00687010e0a 0x140a388ed106a 0x2440b800b1212 0xbc48a800f119e)))))) (q (q (q (w 0x36001891711be 0x7447684e9000d 0x237c0178009001a 0xc0058903122e) (w 0x1abc0228058800f 0x20d426580131b42 0x160028007005e 0x8bc2cb82bd0bb5)) (q (w 0x107441f87d1122a 0xe5c2d9808707f2 0x1fc109802b13f6 0x205c00c81c306c2) (w 0x23e40f9801100be 0x23b40058903122e 0x40178121000a 0x74404a40038006))) (q (q (w 0x10b40438015018e 0x9401c8601085e 0x2b9415287d102fe 0xbc08588f9004e) (w 0xc467804d122a 0x12b400b80070892 0x30fc000800511da 0x205c15e81248013)) (q (w 0x165c017810b0012 0xc467804d122a 0x1447680070892 0x14800111f2) (w 0x0 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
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
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 35 0 (by decide))
  have Z3994 := (m.pairC 16 1 35 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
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
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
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
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h20 h27 h28 h32 h44 h52 h56 h58 h59 h64 h79 h92 h106 h108 h120 h122 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2711031 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3943 u20 20),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1107 85),(R u56 Z2021 56),(R u121 Z2944 121)⟩,⟨⟨Z179,(R (R Z4031 u20 20) u60 60),Z179,Z179⟩,(R (R u92 (R Z1441 u91 91) 92) u96 96),(R u101 Z2322 101),Z3317⟩,⟨⟨Z517,Z4149,Z517,Z517⟩,(R u32 (R (R Z1627 u16 16) u28 28) 32),(R (R (R Z2458 u16 16) u44 44) u64 64),Z3614⟩,⟨Z821,(R (R Z1844 u44 44) u52 52),(R Z2696 u120 120),Z3825⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3963 u20 20) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1166 85),(R Z2060 u120 120),(R u57 Z3117 57)⟩,⟨⟨Z333,Z4080,Z333,Z333⟩,(R u85 Z1490 85),Z2359,Z3353⟩,⟨Z565,Z1724,(R Z2487 u108 108),Z3653⟩,⟨Z920,(R u101 Z1890 101),Z2770,Z3868⟩⟩,⟨⟨⟨Z87,Z3984,Z87,Z87⟩,(R u57 (R u27 Z1248 27) 57),(R (R (R u106 Z2166 106) u108 108) u122 122),Z3187⟩,⟨⟨(R u65 Z437 65),Z4101,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1518,Z2383,Z3454⟩,⟨Z651,Z1765,Z2586,Z3719⟩,⟨Z969,(R u101 Z1936 101),Z2832,Z3899⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4011 u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u92 Z1316 92),(R Z2220 u108 108),Z3242⟩,⟨⟨(R Z481 u42 42),Z4131,(R Z481 u42 42),(R Z481 u42 42)⟩,Z1553,Z2406,Z3524⟩,⟨Z707,Z1801,Z2642,Z3764⟩,⟨(R u85 Z1061 85),Z1983,(R u57 Z2923 57),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3949,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1112 85),Z2026,(R u121 Z3028 121)⟩,⟨⟨Z183,Z4037,Z183,Z183⟩,(R (R u92 Z1446 92) u96 96),Z2333,Z3322⟩,⟨⟨Z521,(R Z4156 u60 60),Z521,Z521⟩,(R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64),Z2464,Z3618⟩,⟨(R u21 (R u1 Z842 1) 21),Z1850,(R u37 (R u21 Z2719 21) 37),Z3829⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3969 u79 79),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u32 Z1190 32),(R u57 Z2080 57),(R u121 Z3138 121)⟩,⟨⟨Z389,Z4086,Z389,Z389⟩,(R u32 Z1503 32),(R u106 Z2366 106),Z3412⟩,⟨(R (R Z589 u28 28) u44 44),Z1735,(R u121 Z2516 121),Z3660⟩,⟨Z927,(R u101 Z1895 101),Z2797,Z3876⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3993,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u121 Z1280 121),Z2170,Z3204⟩,⟨⟨(R u65 Z446 65),Z4107,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1532,Z2388,Z3465⟩,⟨(R (R Z670 u69 69) u79 79),Z1774,(R Z2593 u122 122),Z3742⟩,⟨(R Z984 u91 91),(R u101 Z1940 101),Z2852,Z3905⟩⟩,⟨⟨⟨Z139,Z4015,Z139,Z139⟩,(R Z1339 u122 122),(R u37 Z2278 37),Z3260⟩,⟨⟨(R u106 Z495 106),Z4135,(R u106 Z495 106),(R u106 Z495 106)⟩,(R u32 (R u27 Z1558 27) 32),Z2414,Z3564⟩,⟨Z715,Z1813,Z2646,Z3778⟩,⟨(R u85 Z1066 85),(R u101 Z1988 101),(R u57 Z2927 57),Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3954,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1131 21),Z2042,(R u92 Z3085 92)⟩,⟨⟨(R Z268 u5 5),Z4042,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u21 Z1461 21),Z2345,Z3328⟩,⟨⟨(R u27 Z529 27),Z4160,(R u27 Z529 27),(R u27 Z529 27)⟩,(R u37 (R u1 Z1672 1) 37),Z2471,Z3639⟩,⟨(R u85 (R u65 Z868 65) 85),(R Z1866 u108 108),(R u101 (R u85 Z2745 85) 101),Z3833⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3974 u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1214,(R u121 Z2102 121),Z3155⟩,⟨⟨Z403,Z4090,Z403,Z403⟩,Z1510,Z2370,Z3433⟩,⟨(R u92 Z597 92),Z1751,(R (R Z2562 u52 52) u58 58),Z3666⟩,⟨Z933,(R u37 Z1907 37),(R Z2803 u120 120),Z3880⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3999,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1294,(R (R Z2193 u44 44) u59 59),(R Z3209 u122 122)⟩,⟨⟨Z459,Z4112,Z459,Z459⟩,Z1544,Z2392,Z3495⟩,⟨Z681,Z1787,(R (R Z2615 u52 52) u59 59),Z3752⟩,⟨(R u92 Z1026 92),(R u37 Z1959 37),(R u56 Z2863 56),(R Z3915 u60 60)⟩⟩,⟨⟨⟨Z159,(R Z4021 u20 20),Z159,Z159⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),(R u101 Z2304 101),Z3291⟩,⟨⟨(R u106 Z503 106),Z4140,(R u106 Z503 106),(R u106 Z503 106)⟩,(R u32 Z1562 32),(R Z2430 u79 79),Z3570⟩,⟨Z723,Z1819,Z2681,Z3784⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1998 101),(R u121 Z2936 121),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3959,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1141 21),Z2050,Z3105⟩,⟨⟨(R Z295 u69 69),(R Z4047 u60 60),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1481 85),(R Z2354 u42 42),Z3339⟩,⟨⟨Z547,Z4167,Z547,Z547⟩,(R u101 (R u65 Z1698 65) 101),(R Z2482 u108 108),Z3647⟩,⟨Z901,(R Z1870 u108 108),(R u56 Z2765 56),Z3841⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3980 u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1235,(R u106 Z2150 106),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨(R u1 Z408 1),(R Z4097 u60 60),(R u1 Z408 1),(R u1 Z408 1)⟩,(R u32 Z1514 32),(R u106 Z2374 106),Z3439⟩,⟨Z618,(R u106 Z1755 106),(R (R Z2567 u52 52) u58 58),Z3675⟩,⟨(R u27 Z954 27),Z1931,(R u56 Z2813 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4003,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1311 u28 28) u58 58),Z2215,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z470,Z4126,Z470,Z470⟩,(R Z1548 u96 96),Z2399,Z3517⟩,⟨(R Z694 u16 16),Z1797,Z2630,Z3760⟩,⟨(R u21 Z1044 21),(R u37 Z1970 37),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3919 u79 79)⟩⟩,⟨⟨⟨Z174,(R Z4026 u20 20),Z174,Z174⟩,(R u92 Z1434 92),(R u101 Z2313 101),(R (R Z3312 u96 96) u120 120)⟩,⟨⟨Z512,(R Z4145 u60 60),Z512,Z512⟩,(R u27 Z1571 27),(R Z2434 u79 79),Z3577⟩,⟨(R Z749 u16 16),(R Z1840 u44 44),Z2688,Z3791⟩,⟨Z1102,Z2011,(R u121 Z2940 121),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3944,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1108 85),Z2022,(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z180,(R Z4032 u20 20),Z180,Z180⟩,(R (R u92 (R Z1442 u91 91) 92) u96 96),Z2325,Z3318⟩,⟨⟨(R u27 Z518 27),(R Z4151 u60 60),(R u27 Z518 27),(R u27 Z518 27)⟩,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R Z2459 u16 16) u64 64),Z3615⟩,⟨(R (R Z824 u79 79) u96 96),Z1845,Z2700,Z3826⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3964 u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1168 85),(R Z2061 u120 120),(R u57 Z3118 57)⟩,⟨⟨Z336,Z4083,Z336,Z336⟩,(R u85 Z1493 85),(R u106 Z2361 106),Z3378⟩,⟨Z567,Z1725,Z2488,Z3654⟩,⟨Z922,(R u101 Z1891 101),Z2771,Z3873⟩⟩,⟨⟨⟨Z88,Z3989,Z88,Z88⟩,(R u57 (R u27 Z1251 27) 57),(R (R (R u106 Z2167 106) u108 108) u122 122),Z3188⟩,⟨⟨(R u65 Z440 65),Z4102,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1519,Z2385,Z3456⟩,⟨(R (R Z665 u69 69) u79 79),Z1770,(R Z2588 u122 122),Z3721⟩,⟨Z972,(R u101 Z1937 101),Z2849,(R Z3900 u20 20)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4012 u60 60),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u92 Z1317 92),(R Z2221 u108 108),Z3245⟩,⟨⟨(R Z484 u42 42),Z4132,(R Z484 u42 42),(R Z484 u42 42)⟩,(R u32 (R u27 Z1554 27) 32),Z2409,Z3525⟩,⟨Z708,Z1808,Z2643,Z3769⟩,⟨(R u85 Z1062 85),(R u101 Z1985 101),(R u57 Z2924 57),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3951,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1128,(R u56 Z2028 56),(R u121 Z3036 121)⟩,⟨⟨Z186,Z4038,Z186,Z186⟩,Z1447,Z2339,Z3323⟩,⟨⟨(R u27 Z522 27),(R Z4157 u60 60),(R u27 Z522 27),(R u27 Z522 27)⟩,(R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64),Z2465,Z3619⟩,⟨(R u21 (R u1 Z847 1) 21),Z1856,(R u37 (R u21 Z2720 21) 37),Z3830⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3971 u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u56 (R u32 Z1191 32) 56),(R u121 (R u106 Z2093 106) 121),(R u121 Z3143 121)⟩,⟨⟨Z400,Z4087,Z400,Z400⟩,(R u32 Z1504 32),(R u106 Z2367 106),Z3415⟩,⟨(R (R (R Z590 u16 16) u28 28) u44 44),(R Z1737 u42 42),Z2537,Z3661⟩,⟨Z929,(R u101 Z1898 101),Z2798,Z3877⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3994,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1282 u91 91),Z2181,(R Z3205 u122 122)⟩,⟨⟨(R u65 Z449 65),Z4108,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1533,Z2389,Z3467⟩,⟨Z671,Z1775,Z2594,Z3746⟩,⟨(R u92 Z1017 92),(R u101 Z1941 101),(R Z2854 u120 120),Z3906⟩⟩,⟨⟨⟨Z141,Z4016,Z141,Z141⟩,(R u27 Z1358 27),(R u37 Z2281 37),Z3261⟩,⟨⟨(R u106 Z498 106),Z4136,(R u106 Z498 106),(R u106 Z498 106)⟩,(R u32 (R u27 Z1559 27) 32),Z2416,Z3566⟩,⟨Z719,Z1814,Z2675,Z3780⟩,⟨(R u85 Z1068 85),(R u101 Z1995 101),(R u57 Z2928 57),Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3955,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1132 21),Z2044,(R u92 Z3087 92)⟩,⟨⟨(R Z272 u5 5),Z4043,(R Z272 u5 5),(R Z272 u5 5)⟩,(R u21 Z1467 21),Z2349,Z3331⟩,⟨⟨(R u27 Z531 27),Z4161,(R u27 Z531 27),(R u27 Z531 27)⟩,(R u37 (R u1 Z1677 1) 37),Z2475,Z3641⟩,⟨(R u85 (R u65 Z873 65) 85),Z1867,(R u101 (R u85 Z2746 85) 101),Z3835⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1230 u96 96) u120 120),(R u121 Z2106 121),Z3158⟩,⟨⟨Z404,Z4091,Z404,Z404⟩,(R u32 Z1511 32),Z2371,Z3434⟩,⟨(R u92 Z599 92),(R u106 Z1752 106),(R (R Z2563 u52 52) u58 58),Z3668⟩,⟨Z934,(R u37 Z1910 37),Z2806,Z3881⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4000,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1296,(R (R Z2194 u44 44) u59 59),(R Z3210 u122 122)⟩,⟨⟨Z460,Z4113,Z460,Z460⟩,Z1545,Z2394,Z3500⟩,⟨Z689,Z1788,(R (R Z2616 u52 52) u59 59),Z3756⟩,⟨(R u92 Z1029 92),(R u37 Z1961 37),(R u56 Z2869 56),Z3916⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4022 u20 20),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),(R u101 Z2307 101),Z3293⟩,⟨⟨(R u106 Z504 106),Z4141,(R u106 Z504 106),(R u106 Z504 106)⟩,(R u32 Z1563 32),(R Z2431 u79 79),Z3572⟩,⟨Z740,Z1822,Z2682,Z3786⟩,⟨Z1076,(R u101 Z1999 101),(R u121 Z2937 121),Z3935⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3960,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1142 21),Z2052,(R u57 Z3106 57)⟩,⟨⟨(R Z298 u69 69),Z4048,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1484 85),(R Z2355 u42 42),Z3341⟩,⟨(R (R Z559 u79 79) u91 91),(R u101 (R u65 Z1703 65) 101),(R Z2483 u108 108),Z3649⟩,⟨Z903,(R u37 Z1875 37),(R u56 Z2766 56),Z3854⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3981 u20 20),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u57 (R u27 Z1239 27) 57),(R u106 Z2152 106),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u1 Z411 1),(R Z4098 u60 60),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u32 Z1515 32),Z2375,Z3446⟩,⟨Z621,(R u106 Z1756 106),Z2568,Z3680⟩,⟨(R u27 Z956 27),(R u101 Z1932 101),(R u56 Z2814 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4004,(R u65 Z118 65),(R u65 Z118 65)⟩,(R (R Z1312 u28 28) u58 58),(R Z2217 u108 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z471,Z4127,Z471,Z471⟩,(R Z1549 u96 96),Z2401,Z3519⟩,⟨(R Z697 u16 16),Z1798,Z2636,Z3761⟩,⟨(R u21 Z1052 21),(R u37 Z1971 37),(R (R u56 Z2883 56) u64 64),Z3920⟩⟩,⟨⟨⟨Z175,(R Z4027 u20 20),Z175,Z175⟩,(R u92 Z1435 92),(R u101 Z2316 101),(R (R Z3314 u96 96) u120 120)⟩,⟨⟨Z513,Z4146,Z513,Z513⟩,(R u27 Z1572 27),Z2435,Z3578⟩,⟨Z814,(R Z1841 u52 52),Z2689,Z3792⟩,⟨(R u85 Z1103 85),Z2016,(R u121 Z2941 121),(R Z3940 u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3947,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1109 85),(R u56 Z2023 56),(R u121 Z3026 121)⟩,⟨⟨Z181,(R Z4033 u20 20),Z181,Z181⟩,(R (R u92 (R Z1443 u91 91) 92) u96 96),Z2329,Z3319⟩,⟨⟨Z519,Z4152,Z519,Z519⟩,(R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64),Z3616⟩,⟨(R (R Z826 u79 79) u96 96),Z1847,(R u37 (R u21 Z2710 21) 37),Z3827⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3967 u79 79),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1170 85),Z2064,(R u121 Z3132 121)⟩,⟨⟨Z372,Z4084,Z372,Z372⟩,Z1500,(R u106 Z2362 106),Z3388⟩,⟨(R (R Z586 u16 16) u28 28),Z1728,(R u57 Z2490 57),Z3656⟩,⟨Z924,(R u101 Z1892 101),Z2778,Z3874⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3991,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u121 Z1268 121),(R (R u106 Z2168 106) u122 122),Z3193⟩,⟨⟨(R u65 Z441 65),Z4104,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1520,Z2386,Z3458⟩,⟨(R (R Z666 u69 69) u79 79),Z1771,(R Z2589 u122 122),Z3722⟩,⟨Z981,(R u101 Z1938 101),Z2850,Z3901⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4013,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u92 Z1326 92),Z2222,Z3258⟩,⟨⟨(R u106 Z489 106),Z4133,(R u106 Z489 106),(R u106 Z489 106)⟩,(R u32 Z1556 32),Z2411,Z3528⟩,⟨Z709,Z1810,Z2644,Z3775⟩,⟨(R u85 Z1064 85),(R u101 Z1986 101),(R u57 Z2925 57),Z3927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3952,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1129,(R u56 Z2030 56),(R u121 Z3037 121)⟩,⟨⟨Z187,Z4040,Z187,Z187⟩,(R u21 Z1449 21),Z2343,Z3325⟩,⟨⟨(R u27 Z524 27),Z4158,(R u27 Z524 27),(R u27 Z524 27)⟩,Z1659,Z2469,Z3620⟩,⟨(R u21 (R u1 Z849 1) 21),Z1860,(R u101 (R u85 Z2736 85) 101),Z3831⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3972 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u56 (R u32 Z1197 32) 56),(R u121 (R u106 Z2096 106) 121),(R u121 Z3144 121)⟩,⟨⟨Z401,Z4088,Z401,Z401⟩,Z1506,(R u106 Z2368 106),Z3417⟩,⟨(R (R (R Z591 u16 16) u28 28) u44 44),(R u106 Z1749 106),Z2541,Z3663⟩,⟨Z930,(R u101 (R Z1904 u69 69) 101),(R Z2800 u120 120),Z3878⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3997,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1288,Z2183,(R Z3206 u122 122)⟩,⟨⟨(R u65 Z450 65),Z4109,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1536,Z2390,Z3488⟩,⟨Z676,Z1782,Z2610,Z3747⟩,⟨(R u92 Z1020 92),Z1957,(R Z2855 u120 120),Z3908⟩⟩,⟨⟨⟨Z150,(R Z4017 u20 20),Z150,Z150⟩,(R (R u27 Z1362 27) u28 28),(R u37 Z2284 37),Z3262⟩,⟨⟨(R u106 Z500 106),(R Z4138 u60 60),(R u106 Z500 106),(R u106 Z500 106)⟩,(R u32 (R u27 Z1560 27) 32),Z2420,Z3568⟩,⟨Z721,Z1817,Z2676,Z3782⟩,⟨(R u85 Z1069 85),(R u101 Z1996 101),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3956,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1133 21),Z2046,(R u92 Z3096 92)⟩,⟨⟨Z284,Z4044,Z284,Z284⟩,(R u85 Z1475 85),(R Z2351 u42 42),Z3333⟩,⟨⟨(R u27 Z532 27),(R Z4165 u60 60),(R u27 Z532 27),(R u27 Z532 27)⟩,(R u37 (R u1 Z1678 1) 37),Z2477,Z3644⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1868 u108 108),Z2753,Z3839⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3978 u60 60) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1233 u96 96) u120 120),(R u121 Z2109 121),Z3178⟩,⟨⟨Z405,Z4092,Z405,Z405⟩,(R u32 Z1512 32),(R u106 Z2372 106),Z3436⟩,⟨(R u92 Z603 92),(R u106 Z1753 106),(R (R Z2565 u52 52) u58 58),Z3670⟩,⟨Z936,(R u37 Z1911 37),(R u56 Z2811 56),Z3882⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4001,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1305,(R (R Z2195 u44 44) u59 59),Z3211⟩,⟨⟨Z462,Z4124,Z462,Z462⟩,Z1546,Z2395,Z3501⟩,⟨Z690,Z1791,(R (R Z2618 u52 52) u59 59),Z3758⟩,⟨(R u92 Z1030 92),(R u37 Z1962 37),(R u56 Z2875 56),Z3917⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4024 u20 20),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),(R u101 Z2310 101),Z3296⟩,⟨⟨(R u106 Z505 106),Z4142,(R u106 Z505 106),(R u106 Z505 106)⟩,(R u27 Z1565 27),(R Z2432 u79 79),Z3574⟩,⟨(R Z747 u16 16),Z1831,Z2683,Z3787⟩,⟨(R u21 Z1077 21),(R u101 Z2000 101),(R u121 Z2938 121),(R Z3937 u60 60)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3961 u79 79),Z35,Z35⟩,(R u21 Z1144 21),Z2055,(R u57 Z3111 57)⟩,⟨⟨Z300,Z4049,Z300,Z300⟩,(R u85 Z1487 85),(R u106 Z2356 106),Z3351⟩,⟨(R (R Z561 u79 79) u91 91),(R u101 (R u65 Z1704 65) 101),(R Z2484 u108 108),Z3651⟩,⟨(R Z906 u20 20),(R u37 (R Z1888 u5 5) 37),(R u56 Z2767 56),Z3861⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u20 20),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u57 Z1242 57),(R u106 Z2161 106),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u1 Z417 1),Z4099,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u32 Z1516 32),Z2379,Z3447⟩,⟨Z622,(R u106 Z1758 106),Z2579,Z3716⟩,⟨(R Z959 u20 20),(R u101 Z1933 101),(R u56 Z2815 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4007,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1313 u58 58),(R Z2218 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z473,Z4128,Z473,Z473⟩,(R Z1550 u96 96),Z2402,Z3521⟩,⟨Z698,Z1799,Z2639,Z3762⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1972 37),(R (R u56 (R Z2884 u52 52) 56) u64 64),Z3921⟩⟩,⟨⟨⟨Z176,(R Z4028 u20 20),Z176,Z176⟩,(R u92 Z1436 92),(R u101 Z2317 101),(R (R Z3315 u96 96) u120 120)⟩,⟨⟨(R u27 Z515 27),Z4147,(R u27 Z515 27),(R u27 Z515 27)⟩,(R (R (R Z1600 u79 79) u91 91) u96 96),Z2437,Z3579⟩,⟨Z816,(R (R Z1842 u44 44) u52 52),Z2693,Z3817⟩,⟨(R u85 Z1105 85),(R u56 Z2017 56),(R u121 Z2942 121),Z3941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3948,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1111 85),(R u56 Z2025 56),(R u121 Z3027 121)⟩,⟨⟨Z182,Z4036,Z182,Z182⟩,(R (R u92 (R Z1445 u91 91) 92) u96 96),Z2332,Z3321⟩,⟨⟨(R u27 Z520 27),Z4153,(R u27 Z520 27),(R u27 Z520 27)⟩,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64),Z3617⟩,⟨(R u21 (R u1 Z836 1) 21),Z1848,(R u37 (R u21 Z2716 21) 37),Z3828⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3968 u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1182,(R u57 Z2076 57),(R u121 Z3137 121)⟩,⟨⟨(R Z374 u16 16),Z4085,(R Z374 u16 16),(R Z374 u16 16)⟩,(R u32 Z1501 32),Z2365,Z3395⟩,⟨(R (R (R Z588 u16 16) u28 28) u44 44),(R Z1734 u42 42),Z2511,Z3658⟩,⟨Z925,(R u101 Z1894 101),Z2796,Z3875⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3992,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u121 Z1271 121),(R (R (R u106 Z2169 106) u108 108) u122 122),Z3198⟩,⟨⟨(R u65 Z443 65),Z4105,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1525,Z2387,Z3460⟩,⟨(R (R Z668 u69 69) u79 79),Z1773,(R Z2591 u122 122),Z3724⟩,⟨(R Z983 u91 91),(R u101 Z1939 101),Z2851,Z3904⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4014,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u92 Z1328 92),Z2276,Z3259⟩,⟨⟨(R u106 Z492 106),Z4134,(R u106 Z492 106),(R u106 Z492 106)⟩,(R u32 Z1557 32),Z2413,Z3563⟩,⟨Z712,Z1811,Z2645,Z3776⟩,⟨(R u85 Z1065 85),(R u101 Z1987 101),(R u57 Z2926 57),Z3928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3953,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1130 21),(R u56 Z2031 56),(R u121 Z3039 121)⟩,⟨⟨Z188,Z4041,Z188,Z188⟩,(R u21 Z1452 21),Z2344,Z3327⟩,⟨⟨(R u27 Z528 27),Z4159,(R u27 Z528 27),(R u27 Z528 27)⟩,(R u37 (R u1 Z1666 1) 37),Z2470,Z3635⟩,⟨(R u85 (R u65 Z862 65) 85),(R Z1865 u108 108),(R u101 (R u85 Z2742 85) 101),Z3832⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3973 u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u56 (R u32 Z1202 32) 56),(R u121 (R u106 Z2100 106) 121),(R u121 Z3150 121)⟩,⟨⟨Z402,Z4089,Z402,Z402⟩,Z1507,Z2369,Z3432⟩,⟨(R u92 Z594 92),Z1750,Z2560,Z3665⟩,⟨Z932,Z1905,(R Z2802 u120 120),Z3879⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3998,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1293,(R (R Z2191 u44 44) u59 59),(R Z3207 u122 122)⟩,⟨⟨Z455,(R Z4111 u60 60),Z455,Z455⟩,Z1543,Z2391,Z3491⟩,⟨Z678,Z1785,Z2613,Z3749⟩,⟨(R u92 Z1023 92),Z1958,(R Z2856 u120 120),Z3909⟩⟩,⟨⟨⟨Z156,(R Z4020 u20 20),Z156,Z156⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),(R u37 Z2296 37),Z3263⟩,⟨⟨(R u106 Z501 106),Z4139,(R u106 Z501 106),(R u106 Z501 106)⟩,(R u32 Z1561 32),Z2425,Z3569⟩,⟨Z722,Z1818,Z2677,Z3783⟩,⟨(R u85 Z1073 85),(R u101 Z1997 101),(R u121 Z2935 121),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3958 u60 60),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1140 21),Z2048,(R (R Z3099 u108 108) u122 122)⟩,⟨⟨Z288,Z4045,Z288,Z288⟩,(R u85 Z1478 85),(R Z2352 u42 42),Z3337⟩,⟨⟨Z542,(R Z4166 u60 60),Z542,Z542⟩,(R u101 (R u65 Z1692 65) 101),Z2481,Z3645⟩,⟨Z883,(R Z1869 u108 108),(R u56 Z2764 56),Z3840⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3979 u79 79),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1234 u96 96) u120 120),(R u106 Z2148 106),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z406,Z4093,Z406,Z406⟩,(R u32 Z1513 32),(R u106 Z2373 106),Z3437⟩,⟨(R Z613 u108 108),Z1754,(R Z2566 u58 58),Z3672⟩,⟨(R u27 Z953 27),(R u37 Z1913 37),(R u56 Z2812 56),Z3883⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4002,(R u65 Z116 65),(R u65 Z116 65)⟩,(R (R Z1310 u28 28) u58 58),(R Z2196 u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z465,Z4125,Z465,Z465⟩,(R Z1547 u96 96),Z2398,Z3505⟩,⟨(R Z692 u16 16),Z1796,Z2626,Z3759⟩,⟨Z1038,(R u37 Z1969 37),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3918⟩⟩,⟨⟨⟨Z173,(R Z4025 u20 20),Z173,Z173⟩,(R (R u27 Z1367 27) u59 59),(R u101 Z2311 101),Z3302⟩,⟨⟨Z506,Z4143,Z506,Z506⟩,(R u27 Z1566 27),(R Z2433 u79 79),Z3575⟩,⟨(R Z748 u16 16),(R (R Z1839 u44 44) u52 52),Z2687,Z3789⟩,⟨(R u21 Z1083 21),Z2009,(R u121 Z2939 121),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3962 u79 79),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u85 Z1159 85),(R Z2058 u120 120),(R u57 Z3112 57)⟩,⟨⟨(R Z323 u5 5),Z4079,(R Z323 u5 5),(R Z323 u5 5)⟩,(R u85 Z1488 85),Z2358,Z3352⟩,⟨(R (R Z563 u79 79) u91 91),Z1712,(R Z2486 u108 108),Z3652⟩,⟨(R Z907 u20 20),(R u101 Z1889 101),(R u56 Z2768 56),Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3983,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u57 Z1245 57),(R (R (R u106 Z2164 106) u108 108) u122 122),Z3186⟩,⟨⟨(R u65 Z434 65),Z4100,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1517,Z2382,Z3452⟩,⟨(R Z644 u5 5),Z1761,Z2583,Z3718⟩,⟨Z968,(R u101 Z1934 101),Z2823,Z3895⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4008,(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1314 u28 28) u58 58),(R Z2219 u108 108),Z3239⟩,⟨⟨Z476,(R Z4130 u60 60),Z476,Z476⟩,(R Z1552 u96 96),Z2404,Z3522⟩,⟨Z701,Z1800,Z2641,Z3763⟩,⟨(R u85 Z1060 85),(R u37 Z1974 37),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3922 u20 20)⟩⟩,⟨⟨⟨Z177,(R Z4029 u20 20),Z177,Z177⟩,(R u92 Z1440 92),(R u101 Z2320 101),(R (R Z3316 u96 96) u120 120)⟩,⟨⟨Z516,Z4148,Z516,Z516⟩,(R u32 Z1608 32),(R (R Z2456 u44 44) u64 64),Z3602⟩,⟨Z818,(R (R Z1843 u44 44) u52 52),(R Z2695 u120 120),Z3823⟩,⟨(R u85 Z1106 85),(R u56 Z2019 56),(R u121 Z2943 121),Z3942⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
