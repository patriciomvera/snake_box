import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s2739435 : Store4 := (node (node (node (node (node (lf 57349) (lf 12148170899) (lf 15101321435) (lf 3211631)) (node (lf 918828892453707908) (lf 4228341815) (lf 68727060930637) (lf 918828892453707908)) (node (lf 12550627475) (lf 6241755205) (lf 17114816699) (lf 12550627475)) (node (lf 1384489) (lf 14430134419) (lf 3244331) (lf 1384489))) (node (node (lf 13221601413) (lf 1499191) (lf 6510338141) (lf 3391869)) (node (lf 936845489248239752) (lf 499761) (lf 69826572574767) (lf 936845489248239752)) (node (lf 12819030159) (lf 7449747535) (lf 1153060608667254972) (lf 12819030159)) (node (lf 1417261) (lf 122060220711062) (lf 3350935) (lf 1417261))) (node (node (lf 40133852274697) (lf 101717040758936) (lf 1603336999258325028) (lf 85772107743256)) (node (lf 10256632912558071889926) (lf 47834058006599) (lf 62129856946225) (lf 10256632912558071889926)) (node (lf 55528894308389) (lf 1712209) (lf 141304224686305) (lf 55528894308389)) (node (lf 7449468967) (lf 68725987057741) (lf 3260747) (lf 7449468967))) (node (node (lf 110512261243017) (lf 4094074909) (lf 15504023721) (lf 1966192)) (node (lf 7896026202252887867526) (lf 1035945575865442438) (lf 2056403) (lf 7896026202252887867526)) (node (lf 30239724216359) (lf 114912724066449) (lf 3178773) (lf 30239724216359)) (node (lf 62125695639569) (lf 15101304989) (lf 3277149) (lf 62125695639569)))) (node (node (node (lf 1204359) (lf 33538661834789) (lf 140202833862863) (lf 3408241)) (node (lf 13892722831) (lf 8523341871) (lf 13429788191944442740780) (lf 13892722831)) (node (lf 6241624093) (lf 14027432133) (lf 68726792364093) (lf 6241624093)) (node (lf 1333088032240467976) (lf 14765670596) (lf 3375413) (lf 1333088032240467976))) (node (node (lf 10134560903) (lf 105015777091735) (lf 1153045214564942032) (lf 3506557)) (node (lf 945853788618670227) (lf 55530236715013) (lf 13503584176538181550126) (lf 945853788618670227)) (node (lf 122058542629014) (lf 100949364644900102929432590) (lf 1720444884831944766) (lf 122058542629014)) (node (lf 11879686285) (lf 6241869907) (lf 3522881) (lf 11879686285))) (node (node (lf 92918464454791) (lf 12685107355) (lf 130307497435301) (lf 123155772080156)) (node (lf 10268893319) (lf 56630687883271) (lf 1657386792527724592) (lf 10268893319)) (node (lf 99517413531813) (lf 62128917192777) (lf 3162371) (lf 99517413531813)) (node (lf 16040452263) (lf 12839366271999406604316) (lf 3359055) (lf 16040452263))) (node (node (lf 7379454317793767399556) (lf 68723570810925) (lf 16175112393) (lf 7379454317793767399556)) (node (lf 1261021641035644936) (lf 1477224663142154248) (lf 1728691) (lf 1261021641035644936)) (node (lf 56628540203047) (lf 132506252353737) (lf 3490073) (lf 56628540203047)) (node (lf 132503030849681) (lf 16980353229) (lf 3514795) (lf 132503030849681)))) (node (node (node (lf 4630585349) (lf 1387137825643986964) (lf 14967070935) (lf 3506545)) (node (lf 927837190414786694) (lf 17114325179) (lf 139104127590573) (lf 927837190414786694)) (node (lf 120958896808090) (lf 14832738501) (lf 1711436585126035516) (lf 120958896808090)) (node (lf 12416524425) (lf 52232641372183) (lf 3359031) (lf 12416524425))) (node (node (lf 13355835527) (lf 855785096552431766) (lf 140752589668560) (lf 3408255)) (node (lf 29138736029701) (lf 125907840344261) (lf 140203907735727) (lf 29138736029701)) (node (lf 237585) (lf 14027448463) (lf 1153061709118554334) (lf 237585)) (node (lf 12684992653) (lf 14832853147) (lf 3375433) (lf 12684992653))) (node (node (lf 84122371432581) (lf 12550824091) (lf 1612349146651181094) (lf 1474612)) (node (lf 118207768879239) (lf 118210990497927) (lf 1007715) (lf 118207768879239)) (node (lf 125906229469349) (lf 123709085573321) (lf 3252619) (lf 125906229469349)) (node (lf 8781505959783715618958) (lf 15101305051) (lf 3408215) (lf 8781505959783715618958))) (node (node (lf 112709673787525) (lf 139100906021021) (lf 131956832239784) (lf 112709673787525)) (node (lf 101165338640520) (lf 181425459019852) (lf 8389615707) (lf 101165338640520)) (node (lf 127005338443943) (lf 8855378520966094717072) (lf 3227943) (lf 127005338443943)) (node (lf 1080961229026328744) (lf 1826911) (lf 3457381) (lf 1080961229026328744)))) (node (node (node (lf 9463472261) (lf 103366442524850) (lf 17114587351) (lf 3449251)) (node (lf 936828446616682632) (lf 17114325167) (lf 1135039063399170220) (lf 936828446616682632)) (node (lf 12819062935) (lf 14832738445) (lf 1153060609606910172) (lf 12819062935)) (node (lf 1433773) (lf 1540282755446259734) (lf 3506487) (lf 1433773))) (node (node (lf 7305658333200028598407) (lf 101717107875993) (lf 1876069) (lf 3539327)) (node (lf 47830433718279) (lf 13758931077) (lf 140203773255855) (lf 47830433718279)) (node (lf 794641) (lf 16040845519) (lf 1148555359906676926) (lf 794641)) (node (lf 1433647) (lf 9224371956933029675162) (lf 3490121) (lf 1433647))) (node (node (lf 110511187370117) (lf 4094124085) (lf 15503777959) (lf 1753174)) (node (lf 12282159239) (lf 127008023044231) (lf 811059) (lf 12282159239)) (node (lf 125905692565637) (lf 123709085573265) (lf 3416479) (lf 125905692565637)) (node (lf 62125695672361) (lf 14832853149) (lf 3539287) (lf 62125695672361))) (node (node (lf 95118293049477) (lf 139100905906333) (lf 1941613) (lf 95118293049477)) (node (lf 1270064574820999186) (lf 14631420108) (lf 17114833147) (lf 1270064574820999186)) (node (lf 127005875364007) (lf 1761491) (lf 3457321) (lf 127005875364007)) (node (lf 3959873587) (lf 69825364451415) (lf 3457383) (lf 3959873587))))) (node (node (node (node (lf 141838207991812) (lf 12550856883) (lf 123710025162959) (lf 3285391)) (node (lf 9731956871) (lf 8523341883) (lf 68727060930605) (lf 9731956871)) (node (lf 981886983818403986) (lf 7315497029) (lf 16846119099) (lf 981886983818403986)) (node (lf 26940786663461) (lf 14765670596) (lf 3309867) (lf 26940786663461))) (node (node (lf 13221798021) (lf 1396149973036711974) (lf 1585320401457348688) (lf 3416479)) (node (lf 1543675923) (lf 175926021685296) (lf 69826438291535) (lf 1543675923)) (node (lf 14966513807) (lf 5302181903) (lf 2089087) (lf 14966513807)) (node (lf 7315267629) (lf 999917328870719638) (lf 3375425) (lf 7315267629))) (node (node (lf 40134926016521) (lf 101716906541208) (lf 15906676933) (lf 123155503644696)) (node (lf 10268893331) (lf 56630687899719) (lf 1657386792662171728) (lf 10268893331)) (node (lf 55528894341157) (lf 62127843434569) (lf 141304291885296) (lf 55528894341157)) (node (lf 11879702695) (lf 68725987057693) (lf 3293515) (lf 11879702695))) (node (node (lf 7379454313395251101828) (lf 8389107765) (lf 16175128777) (lf 2064508)) (node (lf 1253401) (lf 1646665) (lf 2056371) (lf 1253401)) (node (lf 30239321546759) (lf 132506252353741) (lf 3211543) (lf 30239321546759)) (node (lf 7583703057) (lf 139103322218701) (lf 3318163) (lf 7583703057)))) (node (node (node (lf 9798992004) (lf 33538661720085) (lf 15101321423) (lf 3441009)) (node (lf 11745222791) (lf 69823216672815) (lf 139104396091597) (lf 11745222791)) (node (lf 103914386186381) (lf 14832771277) (lf 1711436586065690716) (lf 103914386186381)) (node (lf 1333091880732508168) (lf 1802436) (lf 3391797) (lf 1333091880732508168))) (node (node (lf 11208302727) (lf 855785096552530086) (lf 123709958095056) (lf 3539325)) (node (lf 29138736029715) (lf 1459208065542299652) (lf 140203907735783) (lf 29138736029715)) (node (lf 122058542629006) (lf 14027448519) (lf 1720444884026638398) (lf 122058542629006)) (node (lf 12684992677) (lf 104576584825608357357961242) (lf 3547567) (lf 12684992677))) (node (node (lf 110510650499207) (lf 16845873339) (lf 1062975421309026468) (lf 1277980)) (node (lf 12282175639) (lf 118211393167559) (lf 16175194289) (lf 12282175639)) (node (lf 95119098552453) (lf 53331750363153) (lf 3187075) (lf 95119098552453)) (node (lf 12819226767) (lf 12839492374438441861148) (lf 3457359) (lf 12819226767))) (node (node (lf 1155085) (lf 68723570810909) (lf 16175112361) (lf 1155085)) (node (lf 101165338640520) (lf 1477224663142137864) (lf 137454121795762) (lf 101165338640520)) (node (lf 56628540137479) (lf 123709085524113) (lf 3195163) (lf 56628540137479)) (node (lf 97318390276241) (lf 14832738461) (lf 3375461) (lf 97318390276241)))) (node (node (node (lf 2483200005) (lf 1387141674136010772) (lf 17114587355) (lf 3539313)) (node (lf 114908697059469) (lf 12819292335) (lf 130307497500845) (lf 114908697059469)) (node (lf 990895282651873420) (lf 15906480325) (lf 139105067180253) (lf 990895282651873420)) (node (lf 6789194545579406164104) (lf 1540282755446358086) (lf 3408183) (lf 6789194545579406164104))) (node (node (lf 11208417415) (lf 855784546461073558) (lf 140752589652176) (lf 3441023)) (node (lf 10182728842672787832836) (lf 15369576645) (lf 140203773452495) (lf 10182728842672787832836)) (node (lf 794653) (lf 14966972615) (lf 1153061709118554302) (lf 794653)) (node (lf 15906349229) (lf 14967070875) (lf 3408201) (lf 15906349229))) (node (node (lf 92918464454789) (lf 16845856923) (lf 1612345298024710182) (lf 1490998)) (node (lf 12282159251) (lf 127007083520135) (lf 1007699) (lf 12282159251)) (node (lf 125905424130181) (lf 132505178595529) (lf 3293443) (lf 125905424130181)) (node (lf 1450033) (lf 139103322218715) (lf 3424599) (lf 1450033))) (node (node (lf 95118293082253) (lf 103915996946589) (lf 126459139653800) (lf 95118293082253)) (node (lf 101165338640520) (lf 1695949) (lf 8389615675) (lf 101165338640520)) (node (lf 127005875314855) (lf 1728595) (lf 3375401) (lf 127005875314855)) (node (lf 3691421747) (lf 53332690034775) (lf 3359079) (lf 3691421747)))) (node (node (node (lf 11074084997) (lf 101167217918116) (lf 17114587343) (lf 3187075)) (node (lf 7674638247921714299016) (lf 1144019321196298414) (lf 1957999) (lf 7674638247921714299016)) (node (lf 14966546583) (lf 15906480269) (lf 1153060609606910140) (lf 14966546583)) (node (lf 1532077) (lf 122060220809414) (lf 3522871) (lf 1532077))) (node (node (lf 1122313) (lf 101716973658265) (lf 59930162274341) (lf 83572547584016)) (node (lf 47832447000599) (lf 15369543813) (lf 1080995317645164718) (lf 47832447000599)) (node (lf 1351717) (lf 14966972559) (lf 141304359002353) (lf 1351717)) (node (lf 3288719399) (lf 1810525) (lf 3162443) (lf 3288719399))) (node (node (lf 92919001391241) (lf 8389107771) (lf 1071983720075411622) (lf 1835104)) (node (lf 14429642887) (lf 963883583378350214) (lf 679987) (lf 14429642887)) (node (lf 125906229436549) (lf 132505178595473) (lf 3449251) (lf 125906229436549)) (node (lf 7583703085) (lf 139103053766813) (lf 3359067) (lf 7583703085))) (node (node (lf 112710479093893) (lf 1135011022429913260) (lf 68727060930661) (lf 112710479093893)) (node (lf 10537361555) (lf 1679437) (lf 16980599003) (lf 10537361555)) (node (lf 127005338427527) (lf 1794259) (lf 3506473) (lf 127005338427527)) (node (lf 3691405331) (lf 69825364418639) (lf 3506535) (lf 3691405331))))) (node (node (node (node (lf 1106053) (lf 12282388627) (lf 140202833862871) (lf 3342703)) (node (lf 113809185431687) (lf 4228309039) (lf 68726792429645) (lf 113809185431687)) (node (lf 1286173) (lf 7315628109) (lf 1144052860663316666) (lf 1286173)) (node (lf 10920688686960707141640) (lf 1802450) (lf 3326251) (lf 10920688686960707141640))) (node (node (lf 882795696314450053) (lf 1396149973036711958) (lf 141302345490641) (lf 3441021)) (node (lf 12013723795) (lf 1613893) (lf 69826438291503) (lf 12013723795)) (node (lf 104463940632718) (lf 7449862223) (lf 1720444884832075870) (lf 104463940632718)) (node (lf 7315234853) (lf 1794139) (lf 3408193) (lf 7315234853))) (node (node (lf 40134926082057) (lf 94905178124558541550665754) (lf 15906676901) (lf 1245208)) (node (lf 100615582834835) (lf 47833655336967) (lf 1657386792662171696) (lf 100615582834835)) (node (lf 55528894275589) (lf 62127843418185) (lf 141304291786976) (lf 55528894275589)) (node (lf 12819226791) (lf 68725718491165) (lf 3342667) (lf 12819226791))) (node (node (lf 7379454317793297612932) (lf 8389107757) (lf 16175128745) (lf 2080894)) (node (lf 1677910037) (lf 1477224663142154308) (lf 1859795) (lf 1677910037)) (node (lf 56628540153895) (lf 123709085556881) (lf 3375385) (lf 56628540153895)) (node (lf 91882494582086001678942224) (lf 123709890863261) (lf 3408225) (lf 91882494582086001678942224)))) (node (node (node (lf 1089541) (lf 1387141674136125476) (lf 17114603743) (lf 3457393)) (node (lf 13892706439) (lf 12819325111) (lf 139104396091565) (lf 13892706439)) (node (lf 103364630364300) (lf 15906513101) (lf 1711436586065690684) (lf 103364630364300)) (node (lf 1333091880732491784) (lf 1761367) (lf 3473717) (lf 1333091880732491784))) (node (node (lf 13355786375) (lf 855785096552530070) (lf 140752589668572) (lf 3359103)) (node (lf 29139004465171) (lf 1459221259950268420) (lf 132507192058031) (lf 29139004465171)) (node (lf 122058542596238) (lf 14966989007) (lf 141304358985919) (lf 122058542596238)) (node (lf 11611185293) (lf 14967087323) (lf 3227973) (lf 11611185293))) (node (node (lf 92919001325703) (lf 12819325083) (lf 1892455) (lf 139648446742556)) (node (lf 14429659287) (lf 127007486189767) (lf 17248952529) (lf 14429659287)) (node (lf 125905692598437) (lf 62127843385361) (lf 3195139) (lf 125905692598437)) (node (lf 16040583343) (lf 12839492372788972978204) (lf 3211601) (lf 16040583343))) (node (node (lf 86321394720901) (lf 103916399665309) (lf 15369576617) (lf 86321394720901)) (node (lf 10268885128) (lf 936859236700815496) (lf 2056315) (lf 10268885128)) (node (lf 10846928735012546469894) (lf 132506252353681) (lf 3326235) (lf 10846928735012546469894)) (node (lf 132503030833297) (lf 16980353181) (lf 3391845) (lf 132503030833297)))) (node (node (node (lf 4630683653) (lf 103916265447589) (lf 140202699579599) (lf 3391859)) (node (lf 114910844559503) (lf 140200551833775) (lf 139104127393965) (lf 114910844559503)) (node (lf 120958896808076) (lf 13758931085) (lf 139105067180221) (lf 120958896808076)) (node (lf 385069) (lf 1540282755446358038) (lf 3424567) (lf 385069))) (node (node (lf 13355901063) (lf 101717107974313) (lf 6913040483) (lf 3473791)) (node (lf 1237015) (lf 13490495621) (lf 140203773452463) (lf 1237015)) (node (lf 204817) (lf 16040714439) (lf 1153061709118423230) (lf 204817)) (node (lf 15906218125) (lf 14698569883) (lf 3424585) (lf 15906218125))) (node (node (lf 110510650499205) (lf 9224227824150620029082) (lf 1612349146650951718) (lf 131954818023496)) (node (lf 14429642899) (lf 127008023109831) (lf 1007667) (lf 14429642899)) (node (lf 99517413499013) (lf 114912858284177) (lf 3326211) (lf 99517413499013)) (node (lf 3288719401) (lf 123709890977949) (lf 3473751) (lf 3288719401))) (node (node (lf 112710479126669) (lf 139100905971885) (lf 131956832010408) (lf 112710479126669)) (node (lf 12349284488) (lf 1794253) (lf 8523833435) (lf 12349284488)) (node (lf 127004935774343) (lf 6107619411) (lf 3408169) (lf 127004935774343)) (node (lf 3959857203) (lf 53332690001999) (lf 3408231) (lf 3959857203)))) (node (node (node (lf 13221568645) (lf 103366241173668) (lf 9371954918371161194702) (lf 3219847)) (node (lf 936845489248256140) (lf 516157) (lf 69826572574823) (lf 936845489248256140)) (node (lf 12819062927) (lf 8707854109071898083468) (lf 1153060609606779068) (lf 12819062927)) (node (lf 1532079) (lf 122060220809366) (lf 3391803) (lf 1532079))) (node (node (lf 40133852209157) (lf 101717040857256) (lf 1603340847750594628) (lf 123154966773776)) (node (lf 47832446984211) (lf 1026932878649892996) (lf 1144046262788145326) (lf 47832446984211)) (node (lf 29140078370853) (lf 16040714383) (lf 141304359002337) (lf 29140078370853)) (node (lf 4228259887) (lf 68725987057755) (lf 3195211) (lf 4228259887))) (node (node (lf 110511187435657) (lf 68723570860085) (lf 16175128805) (lf 1867876)) (node (lf 14429905047) (lf 1035941177416278150) (lf 1666398938913718322) (lf 14429905047)) (node (lf 1026915284316102788) (lf 123709085556937) (lf 3514795) (lf 1026915284316102788)) (node (lf 3288670225) (lf 15101305037) (lf 3178845) (lf 3288670225))) (node (node (lf 112711552966797) (lf 1135011022429847708) (lf 62129722662989) (lf 112711552966797)) (node (lf 12550643867) (lf 5436448837) (lf 16980598971) (lf 12550643867)) (node (lf 127005875298439) (lf 1728659) (lf 3522857) (lf 127005875298439)) (node (lf 12282405043) (lf 123710025195735) (lf 3539303) (lf 12282405043))))) (node (node (node (node (lf 1204357) (lf 1482805) (lf 15101321431) (lf 3375473)) (node (lf 11745239183) (lf 8523341879) (lf 13429734148748914294828) (lf 11745239183)) (node (lf 6241361941) (lf 100344827939109294114897932) (lf 2072701) (lf 6241361941)) (node (lf 1333091880732508196) (lf 1720516) (lf 3211569) (lf 1333091880732508196))) (node (node (lf 1543626759) (lf 1396146124410372118) (lf 141302345474257) (lf 3473789)) (node (lf 14161240211) (lf 55530505183301) (lf 13503521126143398363182) (lf 14161240211)) (node (lf 122056126677134) (lf 7449731087) (lf 1720444884832075838) (lf 122056126677134)) (node (lf 12685025453) (lf 6376104027) (lf 3440961) (lf 12685025453))) (node (node (lf 84122371432583) (lf 12819341499) (lf 15369543845) (lf 98966515908636)) (node (lf 118207768879251) (lf 56630687948871) (lf 1657386792661942320) (lf 118207768879251)) (node (lf 10773348923201055662084) (lf 62128917192781) (lf 141304157569248) (lf 10773348923201055662084)) (node (lf 11745419407) (lf 12839492374438441861196) (lf 3490125) (lf 11745419407))) (node (node (lf 7379454317793767399558) (lf 8389107741) (lf 15503794345) (lf 7379454317793767399558)) (node (lf 1677893641) (lf 1477220814650114056) (lf 1859763) (lf 1677893641)) (node (lf 56627600613383) (lf 132505178579089) (lf 3408153) (lf 56627600613383)) (node (lf 97318524493969) (lf 139103322218653) (lf 3490145) (lf 97318524493969)))) (node (node (node (lf 1409359877) (lf 1387141674136125460) (lf 140202699612375) (lf 3482023)) (node (lf 13892968591) (lf 140200551866551) (lf 139104127590605) (lf 13892968591)) (node (lf 120956816408716) (lf 14027432077) (lf 1711436586065559612) (lf 120956816408716)) (node (lf 12416589993) (lf 52232641470535) (lf 3522869) (lf 12416589993))) (node (node (lf 11208351879) (lf 828762948696850582) (lf 1153045214564942032) (lf 3383707)) (node (lf 29139004497941) (lf 13758963909) (lf 140203907735759) (lf 29139004497941)) (node (lf 237593) (lf 16040730831) (lf 140204578824415) (lf 237593)) (node (lf 15906218149) (lf 16846135515) (lf 3342661) (lf 15906218149))) (node (node (lf 110511187370119) (lf 16845889723) (lf 1612349146651181126) (lf 1376296)) (node (lf 100615582834823) (lf 113812943986823) (lf 17248952497) (lf 100615582834823)) (node (lf 99517145063557) (lf 101553310987325458780586000) (lf 3227907) (lf 99517145063557)) (node (lf 16040452239) (lf 12839492374438441746460) (lf 3359063) (lf 16040452239))) (node (node (lf 95117487743109) (lf 139100906021045) (lf 16174882985) (lf 95117487743109)) (node (lf 12349284502) (lf 745549) (lf 8523849851) (lf 12349284502)) (node (lf 100617059377319) (lf 8855446076609906966728) (lf 3309861) (lf 100617059377319)) (node (lf 132503030800529) (lf 139103053652125) (lf 3424613) (lf 132503030800529)))) (node (node (node (lf 4630814725) (lf 846777897163571364) (lf 14967038159) (lf 3252619)) (node (lf 792713258540826760) (lf 17114325175) (lf 1080994217999302828) (lf 792713258540826760)) (node (lf 10403111055) (lf 15906611405) (lf 139104127525053) (lf 10403111055)) (node (lf 163831125229612) (lf 1540278906820018198) (lf 3473719) (lf 163831125229612))) (node (node (lf 13356032135) (lf 101717107974297) (lf 15504023779) (lf 3506559)) (node (lf 47830433718291) (lf 15369609413) (lf 131407143362735) (lf 47830433718291)) (node (lf 794649) (lf 13893165199) (lf 1153061708313116862) (lf 794649)) (node (lf 8707709976289488437388) (lf 16846119067) (lf 3457353) (lf 8707709976289488437388))) (node (node (lf 92919001325701) (lf 1548349) (lf 16040911015) (lf 1638472)) (node (lf 118209782145171) (lf 127007486173319) (lf 811091) (lf 118209782145171)) (node (lf 125906229502117) (lf 132506252353743) (lf 3350935) (lf 125906229502117)) (node (lf 7583703087) (lf 16980353243) (lf 3490135) (lf 7583703087))) (node (node (lf 112711552868493) (lf 139100905971869) (lf 131956697792680) (lf 112711552868493)) (node (lf 1269787) (lf 1794255) (lf 8523833403) (lf 1269787)) (node (lf 100617059360903) (lf 5839151123) (lf 3424553) (lf 100617059360903)) (node (lf 3557187603) (lf 69825498701911) (lf 3424615) (lf 3557187603)))) (node (node (node (lf 11074117765) (lf 103366442524836) (lf 1843297) (lf 3375485)) (node (lf 936845489248256136) (lf 516145) (lf 69826572574799) (lf 936845489248256136)) (node (lf 14966546575) (lf 1695823) (lf 1139548160517701820) (lf 14966546575)) (node (lf 12483674284) (lf 118211594469526) (lf 3522875) (lf 12483674284))) (node (node (lf 40134925950981) (lf 101717040857240) (lf 1603340847750594596) (lf 1179664)) (node (lf 47832446984199) (lf 1630279) (lf 1974385) (lf 47832446984199)) (node (lf 29139809902597) (lf 8781650092566125265038) (lf 141304358904033) (lf 29139809902597)) (node (lf 7449485359) (lf 68725718605853) (lf 3244363) (lf 7449485359))) (node (node (lf 110512261177481) (lf 4094074925) (lf 15504023753) (lf 1884262)) (node (lf 118209782145159) (lf 1035945575462789254) (lf 2056419) (lf 118209782145159)) (node (lf 1368103) (lf 132505178579145) (lf 3547567) (lf 1368103)) (node (lf 7583703081) (lf 16980386013) (lf 3195229) (lf 7583703081))) (node (node (lf 918828891648401540) (lf 1564735) (lf 62129722662957) (lf 918828891648401540)) (node (lf 14698127515) (lf 6241787981) (lf 17114816731) (lf 14698127515)) (node (lf 1035923583082487942) (lf 14698602707) (lf 3195179) (lf 1035923583082487942)) (node (lf 12550840499) (lf 140202833862875) (lf 3309933) (lf 12550840499))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x192a333c2c30725 0x98428f866987da 0x9cc10f466b84ae 0x7f4116466d82aa) (w 0x19c627785288cdf 0x17b2339c4d30a51 0x19d630485ed8c46 0x173a03fc31500fd)) (q (w 0x18bc2c845cf8c5e 0x19de31186208b23 0x19e628585e58bca 0xe1233dc49d0a4d) (w 0x1354112467d86f6 0x157431985990a52 0x19fe2e985d70ab6 0x13431f81dd0c9d))) (q (q (w 0x136c1ca4681808e 0x1a1627083848d07 0x13e428c46878a32 0x1a2e066839c8d13) (w 0x2a346c62f0c59 0xe82347c0c30192 0xe1a165c4030596 0x1822348c4e1056a)) (q (w 0x130c28586938cee 0x81410181028d2b 0x1a6631185a48d2f 0x147234dc61d0b79) (w 0x8ec327469d89f2 0x17e430785d48d3f 0x1a8e2c885888d43 0x179a352c2970459)))) (q (q (q (w 0x1a642c545e78bd2 0x1aa6203839c8d4f 0xe4c355c4d30a49 0x1abe15783828d5b) (w 0xe8234fc69f0ca1 0xa1c29442d185a2 0x1ace31785a28d63 0x3022b5c61d0ad5)) (q (w 0xabc1c540c18ac6 0x1ad61b484328ac7 0x170a35bc62f0c0d 0x65c17885830bc6) (w 0xc8c19386ac8d73 0x65c2ab85848647 0x16161bc8384864f 0x1102356c6730725))) (q (q (w 0x9dc28e46bb89b2 0x1a2e20c868a8d7b 0x162a35fc3ed0709 0x8e4329458b8c46) (w 0xfbc24585208d83 0x1b1613b82188d87 0x1b12363c16f0461 0xa3c0cf46c583fa)) (q (w 0x1ace359862c851f 0x1482364c4e90711 0x18bc2f946cb88f2 0x1b3e274822e8d9b) (w 0x10c22c1c583032d 0x1adc31646d1881a 0x1ade295862d898e 0x1892369c6730729))))) (q (q (q (q (w 0xfac2b146d58c32 0x1b661bc839c8daf 0x188236dc1330c81 0xecc20e46998d32) (w 0x4b409283330dbb 0xbc434d86008dbf 0x175c3564601894e 0x16642ad855d0c66)) (q (w 0xa1c1fb82230b2a 0x157630c85d28ab7 0x1ac42e9c3930c66 0xfdc2ad84d509b6) (w 0x1a6e30c85b48ab7 0x1652356c4f90a61 0x153a2cac6330c32 0x1b8600185810c2e))) (q (q (w 0x15da371c275033d 0x9bc37145778c32 0xf0433c84228dc7 0x1564310850e8cf3) (w 0x17962f2850e8ab3 0x10fa310c1f30419 0x7f410d46e589a2 0x1ba60f982228dcf)) (q (w 0x9c61388279033d 0x4b4093824d0535 0x15562ab85548537 0x67a2abc2010151) (w 0x86c10c828d0356 0x108a375c1fd0cde 0x17a42eb46ed8bce 0x61a377c5990baf)))) (q (q (q (w 0x80c0cf41878282 0x1bce14386e88de3 0x67a37ac4ef0a1d 0x1bbc11346f78a02) (w 0x1be6241850c8ddf 0x15ec2dcc5e90b71 0x1bf60c582e90df7 0x153e2a8854f0005)) (q (w 0xb9a2a8c0fd0251 0x1bc411646ff808a 0x7f410b422d82f2 0x15f62af857c842f) (w 0x163a2cdc55f0b35 0x1b840cb458f8abe 0x16062c081968dc3 0x10f2378c4d90445))) (q (q (w 0x16fc178470189a2 0x9cc136819e8b7f 0x1836307860c8e07 0x104c382c0ff0771) (w 0x157c309470789fe 0x8622afc5a90992 0x183c2db47098356 0x1c2e08f80968b6f)) (q (w 0x14a2386c06d0229 0x1524001470f89aa 0x183c2bc45498a96 0x15e637783968a97) (w 0x1bbe27f84130a71 0x9f2388c4db072d 0x14e2389c1b30496 0x3ec0884715852e)))))) (q (q (q (q (q (w 0x1c66039809c8e2f 0x27238dc4d50a1d 0xaec1c5471d83da 0xdf410284ea8e3f) (w 0x1c8e07d80a88e43 0x14e2392c37d040a 0x1d41b747278522 0x262394c097013e)) (q (w 0xc3c1b7472b80a2 0x15ca187c09f012e 0xdf435f472d8c5e 0x1cc607f81108e5f) (w 0x13aa399c0fb0249 0x1432128c25304a2 0x1caa129c48304d2 0x92413d473580da))) (q (q (w 0x1c9e28087268493 0x1b62351c6a3041d 0xa941c546d9880e 0x13441dd843d0e6f) (w 0x1cee1bc83868e73 0x84439ec4d9087d 0x62e022818a8e7f 0x1d061cb84d7089d)) (q (w 0x27a3a1c34d05d1 0x12742924745810e 0x18b631685248e8f 0x4523a4c6190c65) (w 0x12d40cf474b80e6 0x1b5636a85ee8e9b 0x40a3a7c4030735 0xdc117475186f6)))) (q (q (q (w 0x6b408a4037806a 0x1d5630c860a8ea7 0x13123abc607098d 0x134422747598cea) (w 0x1d761ae84328eb7 0x17da2f7c6190bdd 0xfc421847498e92 0x18b6277862c8ebf)) (q (w 0x10c22fcc60f0bf1 0x101c218476186ae 0xd5c20184308ec7 0xff41ea842c8ecb) (w 0x17ce39685f28ecf 0x116a396c47b0a19 0x183c2f84769857e 0x1dae00e83868be3))) (q (q (w 0x13242dac7550b69 0x1d56021834d05d6 0x8aa0e8c08703a1 0x3f412a476d82f2) (w 0x1dbe07e811084ab 0x1dc628586930991 0xa3b9c2a505d5 0x13bc3b845558aaa)) (q (w 0x1dd60be822e8ee3 0x4b222ac2c308a9 0x20c04f4777810e 0xa3e14a828e8ef3) (w 0x8aa3bdc15b0435 0x71411741c98392 0xba20e2c1fd0cde 0xd3424e84c70b6a))))) (q (q (q (q (w 0x1df621a84508cdf 0x1312384c7090435 0x16ac2d4477f893a 0x8c40e3812c8b53) (w 0xd3426447818526 0x1e161b680a08f07 0x114a3c3c01f0229 0x1baa3c4c2c3086a)) (q (w 0x22419f41c5838a 0x1e2e3a4852a8dd7 0xe122fbc6190bed 0x32c077461987be) (w 0x1e3e27785268f1b 0x1a960fe80cb0d49 0x1e4600f81ad02b9 0x1c4a03fc02100fd))) (q (q (w 0x8dc35245158a2a 0xc8e1fd83228d4b 0xa0f0c1e10ea9 0x153400145538aa6) (w 0x65e2bf81968007 0x9122a6c59d0489 0x16ec17842458b3e 0x16762de82f08aff)) (q (w 0xbc22cfc5c105e1 0x171417845bb8b86 0xc1e2e3830685e3 0xca22dec5c90651) (w 0x176c1d543298b96 0x137630a84dc8757 0xeaa2dec62f0b79 0x188c2a643ab8c5e)))) (q (q (q (w 0x137631184dc8a9b 0x15a2194c60f0651 0x17a418345698bd2 0x9162d58244860f) (w 0x177a2bfc61b0afd 0x187400145ab8c3a 0x65e30e81968007 0x15c22cec61d0b39)) (q (w 0x185c2d645718c2e 0x167e301859e8b5b 0x16ea2a9c5e30aa5 0x16842b645bb8bc6) (w 0x8b611682308adb 0x8322d0c1410e7d 0x2a2e0c1410d76 0xe141c5837d056a))) (q (q (w 0x7d437045c387be 0x83c09f85c583ee 0x6c0ae45c78426 0x17022e4c21b0e12) (w 0x2a2e0c58b0bda 0x8322e5c0cf018a 0x18942c785ef0e7a 0x50423d850d0c56)) (q (w 0x18e42cd82248bb7 0x125c0d9851c8bbf 0xe2c18984e10bc7 0x17a61ef8687070a) (w 0x180e0f1847b0f05 0x183e0fe814f0435 0x185613182670c8d 0x10a22f1c5e30a31))))))) (q (q (q (q (q (q (w 0x186e204861786ae 0xe1430ec37d0015 0x144439c872c8c47 0x11ec30485ed0cee) (w 0x17c421f46038c06 0x176c10684d10b1a 0x176c26a847b0282 0x18be1a482ea8bb7)) (q (w 0x14d20d7c1af092d 0x11f4261464789f2 0x1aee0ff82548d0f 0x12262dd85ff0911) (w 0xbe20fdc1fb0449 0xfa435746e1881e 0x105c20882f88d5f 0x12742274713873a))) (q (q (w 0x58c1134739886a 0x1b402a80a08e7b 0x12e025877880ab 0x1cfe0418073012d) (w 0x10f206dc0db05a1 0x13bc39642d188f6 0xc5401082bc8eab 0x2a3bcc1150712)) (q (w 0xbe2025c0550096 0x6fc293405587d6 0x7f412041bd837a 0x16ba3c1c21f043a) (w 0x1e4e15585af8aaa 0xa4c0e84795802a 0x1e5e14b864683a3 0xba23ccc3790711)))) (q (q (q (w 0x1c04286479b808a 0x14e425585468e03 0x13dc293479d8a6a 0x2241ad809c8f3f) (w 0x1a7629d869c8f43 0x14a2253c605094d 0x14e23d1c5a30d1a 0x57c0c447a589be)) (q (w 0x13f428f41898466 0x1ea627083828f4f 0xbe23d5c2a905cd 0x1b5421e47ad87d2) (w 0x1b5624282fd0a16 0xd4e1a9835f05f1 0xe141c383110579 0x2623d7c00706bf))) (q (q (w 0x17f23d8c08906b6 0xeec2c245fd8b36 0x1ed623d84c88f67 0x14ca3dbc4e30435) (w 0xb641cf47b989da 0x1ef60f4809c8f77 0x1efe2d185910449 0x14923e0c3810015)) (q (w 0x1d408a47c389de 0x122c1f486888f8b 0x7a4043809c8f8f 0x1f2e14c85328f93) (w 0x8623e6c2930ed9 0x20c04b47cf8e06 0x1e44274821c8fa3 0xa9c242843c8f23))))) (q (q (q (q (w 0xa140b48222890b 0x5ae0b582268fa7 0x1f5604f80190139 0xe6a3ebc30905f1) (w 0x98c28647d9881e 0x27c00c80808fb7 0x2d41184019813a 0x127427786948fbb)) (q (w 0x1f7e2a085188d2b 0x19ba3f0c3df0715 0x334354466f8586 0x13bc2ac86308d53) (w 0xf0c13586710ab3 0x1f8e02880f48787 0x3ca3f2c04f0015 0x1fa602387e78192))) (q (q (w 0x3d23f5c49d0a55 0x2823f6c0ef0052 0xdec1c447ef80e6 0x1fce02880ea8fe3) (w 0x16f20e4c1cd0391 0x173c24f82c10646 0x1a8422743238d1a 0xb423fac3990b7b)) (q (w 0x1a8422942d1886a 0x1fde15983828d43 0x1d023fcc0410cdd 0xba23a0c5cf0d9a) (w 0x1d2429347fb8b62 0x1ffe21a843e8ffb 0xe5a08dc11b021d 0x10dc27548018176)))) (q (q (q (w 0x176e13185da9007 0xed61d883b50709 0x20161fb82870cfd 0x10a2258c4b10a6d) (w 0xad41c5480786d2 0x202e047812c9013 0x1a2a406c4ab0a61 0x102429b468b86f2)) (q (w 0x14fc36844af895e 0x2046198812c901f 0x12cc22d48138862 0x205e1598386902b) (w 0x147a405c40b1015 0xd64218481987da 0xe74199839e9037 0xe141888386903b))) (q (q (w 0x207e27786b08623 0xe2a354c3790d51 0xf842c2482187ba 0x20961f083849047) (w 0x209e1cd80350739 0x10f621e86750985 0x207a33ac40b0851 0x101c06d482987ee)) (q (w 0x20ae1f0842e81b7 0x10a2416c2b30715 0xdf41c24429880a 0x20c60da8498905f) (w 0x10aa419c37d102d 0x138428c48358816 0x20de184830d0706 0x1be241cc0750225)))))) (q (q (q (q (q (w 0xf9421546f984ca 0x7cc14382249077 0x126241fc0bb107b 0xf4433e48418366) (w 0x210e1bf88268cfb 0x169a41bc30b106d 0x77c26345a78d36 0x156e0b2855a908b)) (q (w 0x211e1b380750141 0xe6a424c18108e5 0xdfc1ce439b85ba 0x147c23c84c89097) (w 0x213e14b8232909b 0x1a221c1c3df0705 0x1b9a344c3df0a7a 0x1aea373c23502a2))) (q (q (w 0x67c37b87030522 0x21460f681e90d77 0xe841ce82d90f81 0xf9403a810e8f83) (w 0x1bae1aa86ea90a7 0x1e9e0cf82710f4d 0x40a2abc37d0aad 0xd7417c424d849a)) (q (w 0x91c0cf435d86a2 0x147428c81b310ab 0x17162e2820e90af 0x3b21bfc37f0fb1) (w 0x93409347d98192 0x2166249844a849b 0x12ea42dc1a50a21 0x83225dc1cf067a)))) (q (q (q (w 0x19dc2c5826910b6 0xa1c1fb86d290b7 0x183e11a860e90bb 0x27a42fc3f10729) (w 0x1aac1ca486186da 0x218e274821a8d57 0x149a3c5c78b08a1 0x1b2a432c2870b2a)) (q (w 0x6d424b46cb84ae 0x79c3a248678636 0x21ae03080ec90d3 0xf32436c32d0865) (w 0x80c12a486f85fe 0x9561bc86188407 0x20c23a4c7490e8d 0x14fc30d48318636))) (q (q (w 0x1b5617f86d48c37 0x1a2191c3fb0645 0x1eba002c067000a 0xd0c191406786fa) (w 0x193c02f863e80d3 0xfb434286bc80bf 0x1af643381148647 0x16b415547af8a42)) (q (w 0x14f435642ab8b7e 0x21c61b5843290cf 0xb0c1bb80b7072d 0x1bc6378845090e7) (w 0x10d443ac2c3089d 0x21e605d80e890ef 0xe5a43dc0b70729 0x104c17c487d8586))))) (q (q (q (q (w 0x12d429c487f8836 0x220e372872c9103 0x116a34ac47b0d29 0x21b4216474d8e9a) (w 0x22161f3851e90db 0x221e1b183e5085d 0x6ee0dd81c1098d 0x130c26381a30911)) (q (w 0x1efe3df82a28383 0x2152444c28703e6 0x43c08881cb0362 0x14920e5c129024e) (w 0x1ae2292c4f507f2 0xa8a42ac3f907f6 0xbe2445c62b0b52 0x1e5a446c36506b2))) (q (q (w 0x167c2f047978a7a 0x1e2a2f0c86f0b3f 0x15ba3c5c435093a 0x5b20a3c1470aa6) (w 0x131a2b7c5810ae2 0x1554178486f8692 0x22460a08210911f 0x452449c4e30a31)) (q (w 0x1d4244ac1b50366 0x17741e440a7814e 0x4c0a343c98afe 0x3020a3c20d041e) (w 0x8d410b40038006 0xfd41f985be8183 0x177611b877a8aff 0x8923a8c28f0a71)))) (q (q (q (w 0x63244bc1f30176 0x13bc33d48998282 0x227624186b89137 0x184244fc4d910e9) (w 0xb0c17246ed8dda 0x228e23d84c49143 0x112a452c37709b9 0x2f41ca48a78576)) (q (w 0x22ae1f0842a9153 0x22b60fe82370435 0x8aa457c2890cf5 0x1a9c15148b183fa) (w 0x1f7613f87dc8d4f 0x1df2302c3270c09 0xe120c3c1870be6 0xfdc21145f389d2))) (q (q (w 0x11f435c48b38692 0x1a0c2ef48b588fe 0x2ec2efc81f0cfe 0x174c3a3467f850e) (w 0x135c2fb88748ba7 0x12743a385d30c66 0x50410645d38586 0x222e445872c8d07)) (q (w 0x226c45bc6b30545 0x22ee01882dc9173 0xdf410280d30e45 0x1e7e141879e917b) (w 0x10aa45fc04505d5 0x58c2a748c186d6 0x77c15148c38b02 0x2dc05c8554918b)))))))) (q (q (q (q (q (q (q (w 0x13cc12e850c816f 0x37436c48c78d72 0x1b66277874681bb 0x232614482830b05) (w 0x11423ecc0470fb1 0x2fc2a748cb89a2 0x15242b080b2919b 0x1ba40c1820c8167)) (q (w 0x16a42cd858f0546 0x152620687968307 0x158614b853f0a6d 0x84a374c4f30a19) (w 0x1b123cbc25f0286 0x96c37446c5846e 0x3c009818c8dd3 0x4f412f8212919f))) (q (q (w 0x68e0d1818c91a3 0x112a469c0830071 0x135428548d58a2e 0x4b419e85388a17) (w 0x219e25a886691af 0xa0fdc0bd03f5 0x77c26440038146 0x236e142858291b3)) (q (w 0x147c18d8895092d 0x74218dc1150d3a 0x7460bc81e9095a 0xc6e13b84f90635) (w 0x67a258c2990961 0x93409648dd8532 0x92126c0c9011a 0x98c28848df80da)))) (q (q (q (w 0x135626a820c91c3 0x160e12c825f0b05 0x110226ac4d50a1d 0x12ec09648e3886a) (w 0x239e14c853691cb 0x3d2440c2991101 0x79c04b48e980b6 0x43c08a811704e2)) (q (w 0x21c04b411780da 0x1cc07e819e91d7 0x23b613881150222 0xa36149828d033d) (w 0x72a477c8950a3d 0x50c10648f181f6 0x75c15148f384be 0x1dbe3b7819e91eb))) (q (q (w 0x139c11548f784e2 0x23c606188f091f3 0x34c47dc0d90015 0x23fe250852691fb) (w 0x83233dc4d10cf5 0x150430b4901834a 0xa342a8819e8c2f 0x6f60de82a29207)) (q (w 0xa4c146827111dd 0x23be26f84e70466 0x2a482c2ff05c9 0x12ec095490781a6) (w 0x242e03c810c9213 0xbe2350c6a11001 0x102c30b48018816 0x1cfe024873e8c2f))))) (q (q (q (q (w 0x1fee03482c10ff5 0x87a3adc49d0eb5 0x12440cf490d84ee 0x1f9e02687e6921f) (w 0x67a488c703043d 0x7ac39f49138372 0x2276240889c8e7f 0x24561ea83e505f1)) (q (w 0xc8626483210989 0x245e0c8818f013d 0xbe225cc4b90a71 0x24661ff84098812) (w 0x166c2fc889f0449 0x175643e85d90baa 0x1ce20dec2890379 0xb1c3fa487d8586))) (q (q (w 0x4d431f47f587f6 0x246e07d800a913f 0x1df2447c2c5111d 0xdc00547fd8ffa) (w 0x199c26885bc806f 0x1542268c5d30586 0xd5c17c45518522 0x199e14982328b7b)) (q (w 0x8ba48ec3630865 0x103421640c5818a 0x248607f810e923f 0x248e28f848f05f1) (w 0x27a2afc55f0545 0x16d426149258112 0x24a609a834e924f 0x24ae1e983e305f1)))) (q (q (q (w 0x236a496c2db08b5 0x78c33748db8502 0x134624e84d08cdf 0xb6a497c5d70725) (w 0x1b2c2d040318062 0x22c0cf45a18426 0x204e20588128d97 0x195a498c48d033d)) (q (w 0x7a43a2446388c6 0x24d602c87e49267 0x67a387c70f0421 0xf6c28f42038406) (w 0xa4446e43db89f6 0x156e161855a8523 0x1ffa46ec0cb01d9 0xa3411647598eb2))) (q (q (w 0x3ce06580f2845b 0x24de0b085530b05 0x80a487c4fd121d 0x80e28f8491051a) (w 0x148249cc5950fd5 0x243e138851d121e 0x1f52333c1790ccd 0x13b428c493b911a)) (q (w 0x1a424f87568a33 0x1bec31747578686 0x243a007c00f119e 0x239438a46fb87ce) (w 0xc7238ac2970196 0xac41f7836100ea 0x4f410642b1891e 0xa1c353820e86c3)))))) (q (q (q (q (q (w 0x11c00548e583e6 0x22c0e7892c921f 0x7f42ee408b811e 0x26004824c811f) (w 0x1fea045c1c70115 0x17cc10c41cf8686 0x22126c27707da 0x9c4101400985ee)) (q (w 0x191c43388568407 0x191e02288788bbb 0x147429084fd1261 0x1b447e47fb84e2) (w 0x21e6271823290cf 0x1fea400c4011001 0x1ddc48144b18962 0x17f42294777851a))) (q (q (w 0x106c25986ea88a7 0x12a630284a88dd7 0x1c3a302c0ff0251 0x15d42b9868d0b16) (w 0x4cc09b86408e1f 0x1a8426c85788c83 0x21fc47346a18176 0xa6425c48e78d76)) (q (w 0x14407644b98836 0x24f61ac842e9263 0xf8c49588010ec1 0x10b41b1880087c7) (w 0x10ba1f1c3e30866 0x75c19347619002 0xd4441a492b83b6 0x1ad61ef86b486a3)))) (q (q (q (w 0x20d61f681d10ff5 0x168249fc5410cb5 0x16860a0858b0bda 0x192c11681990ff5) (w 0x159c074812f016a 0x196c2a083df0b42 0x193c32e8045026e 0x191423182430ca2)) (q (w 0xdf439144638ca6 0x84c0a285c48acf 0x23fc42a45a18f2e 0x12c24a81f08b8b) (w 0x13a41be831d0f9a 0x200415786af00ea 0xf7c097842b0c96 0x196c09a863f06d6))) (q (q (w 0x118c09b824308ee 0x1712025c6530c8a 0xba4101834509da 0x1c3c11683910332) (w 0x3a412c829d016a 0x15a42dc88d10426 0x15cc2bd858b0d1a 0x77c022818d0aea)) (q (w 0x23dc27487cc83e3 0x8b447e82bb0712 0x12561ac842a88c7 0x112c15b880105f2) (w 0x118c248827907b6 0x152433281f10276 0x4d4097863f0c96 0x117c32b845d0cc2))))) (q (q (q (q (w 0x10dc09b865b07be 0x193c02582430ca6 0x67a025c6450ca2 0x22409641f182f2) (w 0x27a276c40b07b7 0x1526044812d065a 0x15ee24782b70895 0x196a1ebc3d70f59)) (q (w 0xd9440045c5826e 0x192a387c777122e 0xf7c3d74723825e 0x130a3cbc12f0c96) (w 0x1c3c36347ad868a 0x25a363c0870526 0x1b1c47e806d00a6 0x9c413c81e7010e))) (q (q (w 0x4d431f812f0c96 0x1c3e23284610f2e 0x160c07e80791225 0x342a98111022a) (w 0x1ddc2128916801b 0x1cfe39f8083045a 0x147c03c828d10f1 0x2a3cbc6bd022a)) (q (w 0x5cc39287970e7e 0x1c8c230854107be 0x1ea2392c1350c7e 0x1af408a851f0042) (w 0x23f4391873f87be 0x1c9623085410e4a 0x1c8c13882790d8d 0x1b1e39281350c7e)))) (q (q (q (w 0x14c09781170c95 0x4d431f86c711fa 0x1714329870f07be 0x14c08b404b8096) (w 0x160e2c185a0822f 0x11f41538345060d 0xbc423e87ac860f 0xc2415e45a18a4a)) (q (w 0x1abc27087de8d8f 0x10342ee448b8916 0x21322eec4f90a7a 0x83a150c2570542) (w 0x23e422d46af83ea 0x19cc15f849b04fe 0x1a341ca83990d56 0x1da41c946ab8b9e))) (q (q (w 0x14ae29586730936 0x1772025c04b0c89 0x20e424b467387be 0x79c0cf87a701fa) (w 0x1c5c005449783d6 0x1cfc24b819302ea 0x83c10882570276 0x118411f863f0c96)) (q (w 0x19920bac3df08ca 0x17141ef82118bba 0x162c0ba85c4847f 0x7cc110883d0b26) (w 0x4d4074803b025e 0x3a611f804b0176 0x15942c8883d047d 0x194402580bb01d2))))))) (q (q (q (q (q (q (w 0x117c448865c81d3 0x162c2b486470cae 0x193c0f985930b32 0xf7c41e821082eb) (w 0x171405d8175047f 0x191432880e90096 0x3a625b845a8097 0x196c23284610bd1)) (q (w 0x125e057864a82eb 0x118a2b2c2b705f1 0x194c37d819907be 0x24b2231c4970bd2) (w 0x8b430b84e701b2 0x12b40bc81990f9a 0xe3432987fb0d6a 0x90c231864b07be))) (q (q (w 0x5d432d804b015e 0xa9c4474175826e 0x1ea2153c2eb05d2 0x45403e8885057a) (w 0x9c447b873f0d7a 0x23f407f893a88c7 0x21c0f387770256 0xe2a24bc2930332)) (q (w 0x1094400809d062a 0x227c04381e7092e 0x2bc32583df08c6 0x12c329846708c2) (w 0x10960ba85230a8a 0x2340be80d90071 0x1594005800505ae 0x1c5c1c4807900e6)))) (q (q (q (w 0x23dc27084fb022a 0x2a002c20304e2 0x81406c83890576 0x143e6878109d2) (w 0x1f34231400588ee 0x1afc1c584e90aca 0xf7c002840b0802 0x1b3a002c0af0c96)) (q (w 0x170c30c817d01b2 0x10941218653000a 0x12c0ba85230a8a 0x194409b8175127e) (w 0x13ec1bd8704800b 0x15b407c407987da 0xbc412c84f70a9a 0x23cc0dc834510aa))) (q (q (w 0x198432e8463054e 0x195c2c5864b07da 0x7cc23083fb07f2 0x20f42cb85b70b26) (w 0xec32d82870176 0xfc403c888d10d2 0x4d431f865b11da 0x119c369864b07da)) (q (w 0x18e42cc85d7050e 0x217405d883d0b36 0x16642cd85d70c72 0x24da046c0bb107a) (w 0x82c073818502c6 0x77c2cb88890a96 0x234330864f107a 0x2ac05880af0176))))) (q (q (q (q (w 0x58e05d885c811b 0x1b0c27d85bd0ec1 0x50410682570a3a 0x1194327845d0cba) (w 0x18e40b1865b0a82 0x16642cd858b0bae 0x192c1f6883d0b26 0x2ec0f980af011a)) (q (w 0x16002804b0ca2 0x20f440285950da5 0x842046c3f7050e 0xdec2b2416387da) (w 0x1934339864882eb 0x6140b1865a830b 0x1602580af000a 0x12025c4b30ac9))) (q (q (w 0xe52002c651026e 0x22a2057c3f906ea 0x14322416386ee 0xc1bb8394800b) (w 0x5400740038166 0x5611c878c801f 0xbe4395833b0855 0xe2c15c8021111a)) (q (w 0x10aa0c2c38506f6 0x116c1a085650672 0xec01682eb08ee 0xb8c067817d01da) (w 0x23720dcc38b054a 0x18444224203803a 0x116c2dc834d0936 0x11c01681b90c7e)))) (q (q (q (w 0x2c32780ed02fa 0x80c00a84e50b96 0xe2c1c2837d06f6 0x1432d866107be) (w 0xbe419e8038802b 0x13c067817d08b6 0x195c2e182d3055e 0x18643f084e506f6)) (q (w 0x5632d8005002a 0x3b201cc0830131 0x5411e80050322 0x22220c8c00501de) (w 0x18340f1834d0542 0x6142cb86570c7e 0x194c005823f0b86 0x2d41ef86650cc2))) (q (q (w 0x1430c837d09c2 0x64400280150192 0x2fc39e40158ca2 0x5600a865a8193) (w 0x540c8c54107c5 0x6e639b85c0802b 0x196a101c327094d 0x1a9c3414015802a)) (q (w 0x984334851c840b 0x7dc3ca420b84ae 0x1b7409642118426 0x8fe0438549024a) (w 0x10631f80410cad 0x114a150c37b09d5 0x136c2bc822709ae 0xffc40642278d42)))))) (q (q (q (q (q (w 0xabe0b28788854f 0x59416180bb044d 0x5ec16b845a844f 0x89c32b42d3896e) (w 0xcf6351889685d7 0x19d21a6c4e10705 0x7a400c438386ae 0xdf43f240198332)) (q (w 0x1a3c404838501da 0x10961f683959012 0x2ca229c1e9033d 0x134c268446382c6) (w 0x1e4408a44978ba6 0x167c1e644a78ef2 0x1a0c10885c0879b 0xaa431742118282))) (q (q (w 0x21c00c403f807e 0x7a60f4823e8033 0x233211fc49d0a49 0x4415642a9817a) (w 0x1552256c2e905ca 0x2492058c0b10156 0x14ec25844d186aa 0x135c1c7844e8963)) (q (w 0x113e16186fe871f 0x1c1a245c3df0915 0x36411944d786f6 0x154c154816a89ef) (w 0x5ae14088db0b02 0xe6201ec03d0f55 0x21ea2a4c0b90592 0xb243a0437786ee)))) (q (q (q (w 0x19ec43a40b98172 0x152e24e86cd0d1a 0x147c0d7c1af0439 0x13de0be84f68aab) (w 0x15a60b982351161 0x872051c0a30165 0x56c45340b38892 0x15b6099864a8893)) (q (w 0x1a342f886e50d61 0x125a2bcc5890b1a 0x4dc322458187ee 0x1666191856c8b2b) (w 0x8922dbc6db0c85 0xe3e26d838f0bfa 0x21fa2e0c12f0c89 0x174e27c880d0f8e))) (q (q (w 0x3417c82d30015 0xfb43fd86c30e2e 0x98426f84fb0c96 0x1462006c2570416) (w 0x11e432586b107da 0x16242bc81330d1a 0x2fc05e800d041a 0xfdc32e81f3011a)) (q (w 0x192c41a863e801b 0x3432981330272 0x50423985d30cca 0x1664327865d0ca2) (w 0x23b2006c65b08ee 0x4cc32583ed03a2 0xaf205ec1390c7e 0x3ec1c4810f00ea))))) (q (q (q (q (w 0x144023800b06fa 0x4cc32583ed01d6 0x194c11e808d016a 0x1409c863f017a) (w 0x129a05ec473040e 0x19442b683ed04ee 0x11dc29d8665017a 0x190a006c65b001a)) (q (w 0x155205ec649025e 0x138427488190626 0xfb413b86bf0716 0x82e2e0864a83a3) (w 0x32169c5e90019 0x1c8a169c2d307c6 0x150423b4313849a 0x1432006c00d05a6))) (q (q (w 0x230a169c1f9113a 0x13043ed416182c2 0x163c346862b0a4e 0x7cc10788e50b12) (w 0x102c24a43e389de 0x102c408842a88e7 0xa2c0b487fc892b 0xf4e1e9842c8517)) (q (w 0x7c621b81f108b5 0xbe2253c4e508b5 0x100c40d44c18656 0x135e1ec84d68a33) (w 0x15560fe88fd0465 0x96e132825b10a9 0x15122bcc8db0f7d 0x1666290851f09f2)))) (q (q (q (w 0xc421b0c26906c1 0x118c00145c189d2 0xa1c277888a8007 0x174e1a3868688c7) (w 0xf22eec2570431 0xcf201ec5fb0b72 0x98c151433d83e6 0x17f61b2883a8b73)) (q (w 0xf22308c3011209 0xeec2884617860a 0x10ee152843b0716 0x1a7428f848f0d79) (w 0x21ac11e43ef87de 0xf743ae462f81de 0x226c3ee87408c8f 0xe2a324c68d093a))) (q (q (w 0xc2c216464d87c2 0x19ce1e8842c8cd3 0x224c290866704e1 0x19ee039810c8ceb) (w 0x225422581ab0ea5 0x1a7624e88748d0f 0x1a8622d817308ed 0xe5a004c40b0011)) (q (w 0xedc17c439789a6 0x1a8e21b82d509d6 0x11243c1845d1081 0x1a9e21b86e702b6) (w 0x145610a85150895 0xe24270837b1245 0x1ac6002821507ae 0x9462ab837d04a1))))))))) (q (q (q (q (q (q (q (q (w 0x7c425b85650d61 0x1ad627e84fb033e 0x146c25983df0a89 0x111c22286b10a3e) (w 0x2c0be845b08ba 0x56c21b86b50e42 0x544120821502ae 0x111e1468554888b)) (q (w 0x146e0ad800b02fa 0xf4a150c4ff0541 0x1c6c34143d38a7a 0x13522aac58b0cee) (w 0xe2a26ac58b0cee 0xcc404b40238046 0x104442543318142 0x16e60ef85b88823))) (q (q (w 0xe7c1d683330ac9 0x1d3a341c3790f82 0xf7448e46b185aa 0x43c12481148d6b) (w 0xab617e82ac8493 0x187217ec3d90709 0x1fb407a8385003a 0xe7a30ec3e10c9a)) (q (w 0xadc410439f818e 0x18542ac881e8d7b 0x166c2fb86f08ab3 0x1b0e0f187f88c2b) (w 0x18ca211c5e50845 0x179629386390c2a 0x132230ac0ff0255 0x3f408641d983b2)))) (q (q (q (w 0x1a0c05284ea821b 0xde41c28387075e 0xb72003c007086e 0x14e2052c37f1086) (w 0x1ec18e42dd9212 0xdfe023803880f7 0x282264c53b0f8d 0xf6438244cd899a)) (q (w 0x1a0e1ec89208a77 0x1e62367c0830139 0x73435646d38576 0x1ab627c853510ae) (w 0x1b6e2f686770e01 0x1b7623d84c30c12 0x16ea373c1cd0979 0x143c1fd88c9060a))) (q (q (w 0x14943e185270a1a 0x16242c7868d0c56 0x1c418e452589de 0xf84438431d8572) (w 0xf3c17783ca8b13 0xf3e0e682328797 0x124c247828f0a09 0xda127c2f5049e)) (q (w 0x7f40478237018a 0x8cc01a8906806f 0x7f40ad8157051a 0x124e22e8660818b) (w 0xaec35388d50715 0xb6c17980d30016 0x8ac1198215006a 0x117c0fe84370526))))) (q (q (q (q (w 0x241a378c459006e 0xd416d82f30d4e 0xdc22f81fd0466 0xb6e37886e308b2) (w 0x11415185a705cd 0x169e322864f0cae 0xa942d381df0c9d 0x67c0ab81b30896)) (q (w 0x1bc416d827f048e 0x118422f843704ae 0x124c22c8037057e 0x87422c80c4806f) (w 0x112a01bc1fd006e 0xc5c17c40c5818a 0x91e3698449075e 0x1a8c15b824f0189))) (q (q (w 0x2c06b85570466 0xb541bc84eb048e 0x10dc22c803705b2 0x1064282403783fa) (w 0xde415b838907d2 0x105c17c40c5876e 0x9441d183b7018a 0x13ac01b80d70aae)) (q (w 0x31621b81fd06f2 0x87428983171081 0x35e369815b0892 0x8cc19c852f0dcd) (w 0x37c0be83a308b6 0x35c062800a81bf 0x10dc1bc84eb01be 0x31601b845d03fa)))) (q (q (q (w 0x35e0ab82750439 0x67c0f88179079d 0x82a06fc03703fa 0x1c2410e823704e6) (w 0x7f412880df02ae 0x7240f84247886e 0x91a127c24b033e 0xbdc25e424781a6)) (q (w 0x13fc02542518a0a 0x2c0be845b04a2 0x9cc0d985150892 0x6640cd8157043a) (w 0xdc22e81fd086e 0x12dc17c404b848e 0x11140f8819f0af6 0x10dc27d84fd01ae))) (q (q (w 0x196411b803703fa 0x1a9c223419b818a 0x115c25a850505ea 0x6ce01b81f1033e) (w 0x6cc125851b0439 0x91c11b819b0096 0x12e21b81fd09d6 0x12c384824f0431)) (q (w 0xdc0fe843709d6 0x21041f5838a8097 0x15ec17c419b84fa 0x159410a844b0336) (w 0xfa428f419b86f6 0x8740ad88fa8367 0x67c0e484b70336 0x7f421b81f101be)))))) (q (q (q (q (q (w 0x12c123803708ba 0x87413687228097 0x91c32281fd0a36 0x55c42c40df8096) (w 0x12f414784f68337 0x11740fe817d08b6 0x12c0ce82f3006e 0x72621b82b70336)) (q (w 0x724005808f01bd 0x10dc15b819b048e 0xbe415086e681bf 0x1114371821c8337) (w 0x196401b81fd0626 0x20ac32540c5818a 0x150c09b812f0cb6 0xce4259832f018a))) (q (q (w 0x11740fe81cd0336 0x10dc0be845b01be 0x19140fe84f7006e 0x8dc0678774806f) (w 0x12a01bc1fd006e 0x1a9c10e849104de 0x2c047815b0892 0x7f421b80df006e)) (q (w 0xd6404d4037848e 0xb5c40a404b8112 0xf7417c408f82fa 0x1a6437a409b87a2) (w 0x31614382670546 0xf4a067c0fd0255 0xe041cf40df87fe 0x7261bd853a8337)))) (q (q (q (w 0xfba0e6c4a30fe9 0xbfc2f041f189f2 0x8462c58210842b 0x91e41888950491) (w 0x92e29f84ff054d 0x93e1ea8401085d 0xbe2128c357067d 0x6ac012426f81fe)) (q (w 0xc2c1848249022a 0xf9c13b81148357 0xa862028826851f 0xa9e20386690ec5) (w 0x10aa16bc36d0f79 0xb9a16cc3590806 0x1812156c2e9055a 0x100433942db8826))) (q (q (w 0xa1c1c785d485cf 0x16602c80ec85d3 0x2022156c5af0559 0xf541dc431387c2) (w 0xf443fb431781fe 0x22d4261432f86f6 0xd661f5810e8673 0xb720b5c7d302d5)) (q (w 0x14d216ec4ff01fe 0x20621c0c4ff0826 0x1b5c27084e9035e 0x6be1f68277070a) (w 0x201a1c7c369101d 0xfdc33f439f8a7e 0x173c38882248747 0xae41c543af8b22))))) (q (q (q (q (w 0xee60f68452876f 0x21ba1e7c0730e39 0x54c23a43d38936 0x120c0ec43d58896) (w 0xfa620688aa83b3 0x1f221f7c3371175 0x42e043812b0216 0x7121ffc4ab0ac1)) (q (w 0x16c11e4407846e 0x1cc220bc0ed01de 0x1054370441987b2 0x11163ad8746882b) (w 0x1eea1dbc3dd076d 0x100418b444781a2 0xe0098002862f 0xb2a229c3dd0ac5))) (q (q (w 0x183c32840d581aa 0x4a419d81248597 0x7de0fb88a48677 0xa601580290461) (w 0x51e10780ab028d 0x155222bc3650865 0x1db222cc1b90776 0x19dc4414295852a)) (q (w 0x45222dc47b0bda 0x1acc33844838e06 0x128e0ef88a28927 0x12de0f98263041d) (w 0x12f60768931121d 0xb1605f82c50731 0x108e1de84f10845 0x83410780bf0005)))) (q (q (q (w 0x166c2c7855d107a 0x20a41e186390c66 0x2fe12988c68007 0x83e14382850951) (w 0x121a0c1c1f30305 0x17fc0ca81d5040a 0xc1419285bb0c02 0x143440f8527074e)) (q (w 0x60c31586390dea 0x65613181f309de 0xbf20eac02b094d 0xb34375420586f6) (w 0x1b6c21d845a859b 0x65217ec67708f6 0x155c3284195850e 0xf0e37287da864b))) (q (q (w 0x4aa0bdc17b0e99 0x19ea21dc0870532 0x3ec21d86bb0e06 0x89447f82d2890f) (w 0x16942c8868d0cee 0xa1c27782a30b46 0x9cc136817a85a7 0x13a4059417b8e06)) (q (w 0xe1401188628167 0xb4e0ef82d284db 0x27c04c81a90101 0x1d9c28c82f88103) (w 0x1b41b841a988ae 0x2272137c26f021e 0x81c2ac4457893e 0x13bc432883c894f))))))) (q (q (q (q (q (q (w 0x17c431583c28953 0x98c106858d0b1e 0x9a4480850c8787 0xa1c49c883e84d3) (w 0x13ee1f0882e89d7 0x76c23f81430eb1 0x13f61f6880888ff 0x1942282c3b90fa9)) (q (w 0x106c46b42198432 0x145620d83da8a27 0x29617b840f0149 0x147a100c2010ca1) (w 0x138425e807f036a 0x23c435f864d022a 0x9cc328407f87be 0x5560aa865084e7))) (q (q (w 0x19420a4c1490ca1 0x19b4328421b8436 0x87610e8650881f 0x194210fc21f0ca1) (w 0x53c328423b8476 0x8d611a8650829f 0x194211bc2370ca1 0x7fc32841fd83fa)) (q (w 0x5460a8865083ff 0x19420abc1570ca1 0x81c121415b82b6 0x8f6103823c8487) (w 0x194213dc20704f5 0x9d4328427784ee 0x85e10b865084eb 0x19420e2c1c50ca1)))) (q (q (q (w 0x1a9432845198e06 0x147e37186508a37 0x1942293c77b0ca1 0x1e0c328452f8b92) (w 0x15563e786508a77 0x19422abc8510ca1 0x30432843238646 0x156636286508183)) (q (w 0x19422b0c6bb0ca1 0x2444328431b8636 0x15ee48686508ac7 0x1942126c24d0ca1) (w 0x81c00a458d91ce 0x15a62b48650802b 0x1942224c4490ca1 0x81c00245a78bba))) (q (q (w 0x7460e88650800b 0x9222d7c2070c5d 0xdc3284249840e 0x35e06b8650806f) (w 0x91a0d5c2070355 0xa3c3284247840e 0x17263db8650851f 0x19422eac8630ca1)) (q (w 0x22b432841af835e 0x101e20386508bbb 0x1942103c207082d 0x5ec3284417890e) (w 0x2ce059865082f7 0x1942136c26d0ca1 0xd9c05044838906 0xf661ec8054890f))))) (q (q (q (q (w 0x192a2f0c1310c7d 0x227a2f8c63f0262 0x114c48c83e11182 0x15822ffc6450416) (w 0x11da300c5190e96 0x35417c44778bfe 0x3562c283dd07a2 0xe1c15a80db0015)) (q (w 0xf2a06ac0d506f2 0x4f40d140db8212 0x17942fc88ca8213 0xa1c379849d0b2e) (w 0x59414385e4827b 0xad61be835e8347 0x12621e5c2010acd 0x8f407a44998a2e))) (q (q (w 0x112c0da80248a2f 0x1d4428b415982b2 0x24d42368516836b 0x32c09645179066) (w 0x198c13188b904fe 0x165e2b6865a8acf 0x77c2b385c307da 0x197c32786610cca)) (q (w 0x6d4416833708d2 0xccc00584e502b2 0xbb422f8335059e 0x20cc49a846d0566) (w 0x8720dac51709c2 0x6d40ad84490932 0xb3c005882d02b2 0xbb427284e905e6)))) (q (q (q (w 0xacc419893508d2 0xb8401a80ec82b3 0xbb422f837902b2 0x56641989350566) (w 0xdec0ac835d0b2d 0x6d609c863e82b7 0x1b5c17c865b06aa 0xdec0ac835d02b6)) (q (w 0x56e0da865a82b3 0xbe20acc159102d 0xac42a142b386f6 0x162423983e905f2) (w 0x18fc19783e106ba 0x4bc09a865b0c96 0x5643228469026e 0xb3e29f84ae8563))) (q (q (w 0xe2c18482b30709 0xbb60aa821c85c3 0x1f220abc1570439 0x1b43d0432f80ea) (w 0x1440d543338aae 0xfac3e241ab80ea 0x14943158252866b 0x10aa1f4c4ef0b1e)) (q (w 0x1312170c47305c2 0x97c0ed820d034a 0x150413b8520834b 0x836205893c83b7) (w 0x147212fc3fd05f1 0x8621fec3df0d0a 0x1c8a22fc23b0be6 0xf7c22f864503a2)))))) (q (q (q (q (q (w 0x82a1fec3fd0a82 0x2a1fec3fd04ee 0xf7c136882f0fce 0xce211dc3fd0476) (w 0x10ac31a83410f3e 0xfe40b485f90c0e 0x12742a583f107f6 0x197c24b813d10fa)) (q (w 0x14f43328015050e 0x107c0c886610bd2 0x8ec32c865d07be 0xb8c0068658827b) (w 0xba424b413d827a 0x1ab20b4c0bb093a 0x14f4344848f1232 0x172c203423b87be))) (q (q (w 0x23a2011c5dd0046 0x78c327863f0d82 0x8ec2f441e383be 0x16d4450423b8a7a) (w 0xfc42158341098e 0x5432f8497093a 0x107c110802303c6 0xe2c15281910cc2)) (q (w 0x9da011c66507be 0x3b403f804d047a 0x1fb434788010012 0x1c7c35e85650016) (w 0xe2c0118653027a 0x18641bd837d07be 0x8e0c8823b071a 0x2c38f81170019)))) (q (q (q (w 0xfb439787d9097a 0x45e478800a80ff 0x4e4325807f0c7d 0xb8c011865b0266) (w 0x4423e87928047 0x1ce2008c441087e 0x174006407f8e92 0x124005400d80b6)) (q (w 0x19620f1c64f00a6 0x195a011c0cd0046 0xdc2011c023084a 0x91211dc2f705ea) (w 0x125c32f424583ea 0x193a136c6590cca 0x80410d415182a2 0x31c068800a85d3))) (q (q (w 0x155c3f78560818f 0x138c10c42f59266 0x136026864e85ef 0x3020b2c1650df9) (w 0x20c48d40c18292 0x28a19cc12d0252 0x5bc28c40138026 0x28e11a81fd0456)) (q (w 0xff60e1852f012d 0x1582203c51b0c89 0x28c115816f0182 0x28e14b81fd046a) (w 0xb3c443838105f1 0x22aa060c40d0a7e 0xb74051847506ba 0x4dc32d840d0182))))) (q (q (q (q (w 0x4bc3258297080e 0xdc23b40a3880e 0xa5c20683ff0ad2 0x171401bc0a30196) (w 0xa542aa40c18c8a 0x28c0fe80c1046e 0x146c32080bc8183 0x2a01bc0370182)) (q (w 0x240c28c80fb05da 0x13dc333840d0252 0x28c01b81fd052e 0x15430040bd8416) (w 0x190c09c863b0a2a 0xcd417c40c185b6 0x4dc31e8515052b 0xb6c28c80c1026a))) (q (q (w 0x82c05e82970cce 0x146c051803703fa 0x28e11b878c806f 0xff2015c02b0071) (w 0x8ac2aa82cb010e 0x149c207806d051a 0x36406981fd0016 0x3060518644817b)) (q (w 0x2f60e280bd113e 0xa440080750071 0x20c1e7828d0eee 0x2f4105402986da) (w 0x28c10540398146 0xf9c24681da817b 0x71406b81d0838b 0x6ca06bc0bd03fa)))) (q (q (q (w 0x5dc17c8879091e 0x9dc20c88f71016 0x74414680d907ce 0x44400f891a82ef) (w 0xf9c13b828f0a76 0x1504191411182ee 0x8d405180d70222 0x1c3206bc0bd0072)) (q (w 0x44619c877704e6 0x1464386802b0015 0x44440080750f92 0x7f411984ed122a) (w 0x2454089402b86da 0x7b41e787a1023a 0xa4c146851900e6 0x23f4015411186da))) (q (q (w 0x2002015c1110e1a 0x42c04382d700ea 0x1412085c36d0a32 0x13b404488fd019e) (w 0xdb41f289151002 0x44c38b802a8227 0xae31f81110216 0x42e0958229024d)) (q (w 0xa4c146807d0905 0x4d401580bc80fb 0x70c119402b8182 0x120c08d811f013a) (w 0xbe403a885300fa 0x8340fe842f049e 0x35c2a180bd07c2 0x42a03ec02b006e)))))))) (q (q (q (q (q (q (q (w 0x2c07f84010106 0x1f41b2826f05f2 0xf8445e8589041a 0xe40158543017a) (w 0x4d431f803701ae 0x30409b865b0182 0xde29f84288057 0x169a01cc46f0c9d)) (q (w 0x1294145407d84c6 0x2f62508456813b 0x6f2060c26307c5 0x7cc2bc40d789de) (w 0x4460f5864e8217 0x193a089c14b0c9d 0x11ac327411b8292 0x47e230864e823b))) (q (q (w 0x193a095c4650c9d 0x7bc327414988ce 0x5de0f3864e8297 0x193a0c7c18f0c9d) (w 0x184327405b80b6 0x15e02b864e80c3 0x193a029c0530c9d 0x53c32740498092)) (q (w 0x6ce11c864e829f 0x193a0dec2350c9d 0x5c4327416f82de 0x5ce0b9864e82e3) (w 0x193a0a6c14d0c9d 0x64c327415382a6 0x5fe0c0817e8327 0x9020aec18102b9)))) (q (q (q (w 0x60423a41c58302 0x76e0c0847083a3 0x192031c18100c5 0x60412140658302) (w 0x6060c0823c83cf 0x39e07387730f51 0x7ae036814b0f09 0x20c1b2826f0015)) (q (w 0xf8404b804b0142 0x44402980a08097 0x52c243405380de 0x464139890a83df) (w 0x17ec22241198522 0x100c12f42298c6e 0x18fc02087428457 0x2d43a040418cae))) (q (q (w 0x59c00b82ac8467 0x15dc439818b031a 0x113c02282c30aba 0x17541c4418b8d36) (w 0x9fc273852a846b 0x1aac05a8231045e 0x5ce34685cf02e6 0x16fc2dd82a90215)) (q (w 0x143c28884f10902 0xadc1c5422f84c6 0xaec39d423987d6 0x1dac1ed8062847b) (w 0x8040a8821a80c7 0x2a120c69f00ce 0x4b407d80fd0d96 0xd1424442438252))))) (q (q (q (q (w 0x93e24e877f098e 0x14ca12ec25d0d5d 0x22ba12fc4cb099e 0x1e7c05b8327072e) (w 0x175c30386350b42 0x11fc2fd86cd0bf2 0xfec24e82c310fa 0x1243e840b7892e)) (q (w 0x2c08880730093 0x1522145c8bd0eee 0xa841cd428f87ee 0x1d9417c42a1880a) (w 0xd72153c2a705ce 0xab6218842d07a2 0x5340398111036d 0x13402b800a829b))) (q (q (w 0x9d408d821680af 0x24ac178411b837a 0x9d642382f8842f 0x27c03a808505f1) (w 0x1152042c88d0d9e 0x22417c415f82be 0x13cc0fc854c8597 0x161c2b5819701f2)) (q (w 0x145417c40f983ca 0x12440a6419785b6 0x6dc186836e829b 0x6de03980a10662) (w 0x79607a80c300ad 0x7e603981110141 0x8720e3c1c702fd 0x1ac417c42cf8f0e)))) (q (q (q (w 0x55a16bc4e109fe 0x14c4271815784e6 0x21e401781c684e7 0xbe065812d0e2a) (w 0x600088cf0b8d 0xd820e3c5b90055 0x142c11142db83e6 0x65e06581968447)) (q (w 0x9d6199805104e9 0x14da0c1c2630305 0xa7e13f829f07a6 0xc420f7c07503dd) (w 0xb2c04f42dd86f2 0xbb60a582cb908e 0xb2c186c35b05f1 0x90a188c14b108e))) (q (q (w 0x90e03680730522 0xd4c02f82ed0c7d 0xc9e45e800a85db 0xcce15286dd0cb9) (w 0x23b20a6c2790299 0x150415342798332 0x214036800a854f 0xbe2042c1e30662)) (q (w 0x223404280a100ea 0x16c0f7408583c6 0xbe412580a483df 0xdc30d836906c6) (w 0x2960bb88ea806f 0xbe2125c0c71039 0x165432d43358f42 0xbe21a9c2550673)))))) (q (q (q (q (q (w 0x17f416b8361862e 0xb642a184050542 0xf8409a863f0352 0xce4105835306f2) (w 0xa9c19c41a98c8a 0x12dc072883c8543 0x166c2c780dd0ca6 0xdc33286f50c56)) (q (w 0x191419c87b307c2 0x82c150866304c6 0xde19c80d50352 0xda06ac6ef0205) (w 0x1c4a06ec5970d52 0x2a072c379019a 0x67a081c7e90fe6 0x4360528271021a))) (q (q (w 0x9c40888113036d 0x6a603680a5021a 0xdbc0d5830b022d 0x44412181f90662) (w 0x161440e80548357 0x37402ac41106f2 0x207201bc037019a 0x214a066c00b01a2)) (q (w 0x21604282f901f6 0x1274366815f0c91 0x249c30840d18586 0x10f206ec30505fe) (w 0xf3410a83050602 0x2e40b6845082bf 0x15c405f861f0d9a 0xbfc21e40bf8b7e)))) (q (q (q (w 0x167c1e3416d8602 0x3741d383fb036f 0x195c2c082c3092e 0x5b210ac49d0cb2) (w 0xfdc0db416d860a 0x4cc0db4271874e 0x17320afc16d02be 0x4d41a780db0b56)) (q (w 0x75c0dd81370546 0x7d43be856f0512 0x16a426e85f70c1a 0x18c431986350592) (w 0xea411f807f0c72 0x9c4275815f09ea 0x127421a816d08fe 0x8a4269892e81b7))) (q (q (w 0x6de16383fb00fe 0x17b40fb80110319 0x18e431881670afa 0x50427a823f030e) (w 0x6dc06d815f03be 0xb8c158865d086a 0x1432f849d042a 0x191401b86590cc6)) (q (w 0x4bc1e440118cca 0x125c06e83a701b7 0x197c24e85810586 0x191401b86570cb2) (w 0x126c15f86a081bb 0x137c08f84c305ca 0x83444682b3062e 0x20fc45f863f0ca6))))) (q (q (q (q (w 0x166c34d860d026a 0x18ac31286270ec2 0xf1417f87db0c96 0x36c17d83050602) (w 0xeec1d383f70cb6 0x141c2a184ef0cc2 0xdc32b86590cca 0x36e09b80da82bf)) (q (w 0x185404a80930095 0x18fc13f888d03c6 0x1a6c09a8671117e 0x200445e87610d1a) (w 0x196c325861f0c4a 0xf041e282ff0fb6 0xeec17d83050602 0x19fc329865709de))) (q (q (w 0x212049c0370cb2 0x4d431f820d031e 0x19743aa861f02e6 0x141c2a18661023e) (w 0x216332867f0ca6 0x112c343801f0491 0x25600582470576 0x8c413f84930b71)) (q (w 0x10dc04a817d01b2 0x2140f385db0cba 0xefc32d864b117a 0x24c06d83a5077a) (w 0xeec0af867f0ca6 0x191401b865904c6 0x44283854301ba 0x2fa042c6610cca)))) (q (q (q (w 0x127421a823f02da 0x13bc01b86590cbe 0x1d5430f868d08f6 0x20fc06b81490cca) (w 0x187c2d4859b0d1a 0x19742ed87550c56 0x196433282630562 0x443228085006e)) (q (w 0x1e6c0a340858cc2 0xe641c9802709b6 0x195c16083430652 0x197415880370cb2) (w 0x157434d86f90e5a 0x18c431986350cee 0x127c1fd83e90f86 0x4413184ef010a))) (q (q (w 0x196433286610c8a 0x5141094011806e 0xa3c1bb80b10a9e 0x18e4319858f0aba) (w 0x1bb42e9402787ee 0x54c46f4085868e 0x22f40f188fd0576 0x24c0a687768127)) (q (w 0x18fc097864b0127 0x12743cf82170ff2 0xfec0b4865307e2 0x19843228657092e) (w 0x196433180050cbe 0x82a05fc665006e 0x1a6c02080938126 0xfc416180bf0c66))))))) (q (q (q (q (q (q (w 0x195c24b81690ca6 0x1432f86610c8a 0x199401b86590cc6 0x1ddc11985728083) (w 0x1dfc10581a10212 0x62c31f860b049e 0x127402281df0cde 0x194c1fd83f10586)) (q (w 0x191432b849702d2 0x196433180050cbe 0x19943308041006e 0xfc404940418cba) (w 0x18fc24b81690ca6 0x1432f86570d86 0xdc32c86450cc2 0x21140c5860a8127))) (q (q (w 0x1041a2809303be 0x197c32b849d0cba 0x19843328663000a 0x10601b86590c8a) (w 0x10443b803d016d 0x127432286570586 0x196433180050cbe 0xf63328661006e)) (q (w 0xfdc32d83df1181 0x2c42c1404187e2 0x18341a785490376 0x18d4013858f0aba) (w 0x1fac3c586390c66 0x232409a863f0082 0x16742dd82f10b9a 0x197423f82e30b7e)))) (q (q (q (w 0x1964332849d0562 0x1e41ae4027806e 0xfc41fb865b1156 0x1adc09b89288083) (w 0x98410b864b0082 0x9c2e688c904b2 0x11fc171859d0b76 0xac432e81b7093a)) (q (w 0x9e01b86590cca 0x10aa020c0410415 0x18fc1b580939002 0x21432d83df026a) (w 0x197417d86450082 0x127432280270562 0x1964002865f0cca 0x198c008803d006e))) (q (q (w 0xa2447a40278cc2 0x19aa01ec2110ade 0x11e41528599069a 0x192c3ff88e307da) (w 0xf412b82610412 0x1df426e82c903ea 0x197421a847f00fe 0x16a42f685f70562)) (q (w 0x18e431886330cae 0xdd411f849709d6 0x9c17784f507f2 0x198c002865f093a) (w 0x196433286610c8a 0x5c1554005806e 0x1a5416887ff0daa 0xac432e847b086a))))) (q (q (q (q (w 0x1b641fd82e309de 0x187c312868d0bde 0x1dc200bc0370cb2 0x39c12e8217113a) (w 0x20ac1a0888d0392 0x150c097864b07c2 0x189434d858f0a0e 0x187c034868d01ae)) (q (w 0x18fc32b81370cb6 0x1bd431585a9026a 0xdc32c82630cc2 0x1ac02540278cca) (w 0x1dc432e81d3060e 0x192c45e81e3023e 0x166c41f8653025e 0x18fc31481370cb6))) (q (q (w 0x98c37a862b026a 0x120433280370cb2 0x236432b8661068a 0x19840138481068a) (w 0x199437a86270c1a 0x10ca013c65704c6 0x102c446803d8136 0x141c2a180270802)) (q (w 0x4d431f81370cb6 0x9fc19d803c804f 0x223433880f7016a 0xfe41ba83ab015e) (w 0x4dc32d8027074a 0x173c283854309de 0x4d431f861f0d1a 0x196433282630dea)))) (q (q (q (w 0x20041564027806e 0x176c0a4403d8c8e 0x15ba020c2b10cba 0x115426c81e7034a) (w 0x1a74068879f0172 0x195c013865f093a 0x1834366858f0cc2 0x187c34680d70c4e)) (q (w 0x166c41f86530b52 0x98c00886f50c56 0x19643328645000a 0x8fc00b4027806e) (w 0x1a3401380410cbe 0x1413186f50c3e 0xdc32c86650022 0x223445540058cc2))) (q (q (w 0x196c20681350c7e 0x1654002820b09ae 0x23c17c40058c8a 0xf8421b86bd012a) (w 0x132443f84b08023 0x9e0f18310802f 0x1ad4400807905f1 0x82c2a083df0706)) (q (w 0x10619c80050cc6 0x106428181b104f5 0x3e2025c1c90d06 0x162c33b80ab04d2) (w 0x12a42c9833d037e 0x2ec41f82871112 0x1a6277826303e6 0x1445e804b004d)))))) (q (q (q (q (q (w 0x1ddc029828a804f 0x1a4013865280d7 0xdc25f865907f2 0x4141f880410a0e) (w 0x191409a863f0416 0x14fc4154027800a 0x9c332406986da 0x191409a863f00d2)) (q (w 0x82c1f88339000a 0x1e61138194804f 0x13bc37a86170a19 0x924433877680ff) (w 0xbe418e8064810b 0x225416580890106 0x12c04281ed0e32 0xdb41f8850707c2))) (q (q (w 0xce410581350c7e 0x10401380790ca6 0x191400284bf0cae 0xbe2013c0370cb2) (w 0x43c00e80ff00f6 0x1e1448a8065112a 0x7b438c80730112 0x12e034889e803b)) (q (w 0x191401386650416 0x9e1f88339000a 0x34c47e81e303d5 0x211c45e81e280cb) (w 0x52c032806b1002 0x194c09a863f06da 0xdc00286590cfe 0x82c01380410c8a)))) (q (q (q (w 0x103402540698672 0x191403486650097 0x1a61058339000a 0x5fa00ec36d0039) (w 0x8b41188801065e 0xa400e828d0eee 0xf84087406b86da 0x1b43e4819f01fa)) (q (w 0x1ac06c88fd003a 0x82c09a863f06da 0x1432c867f0ca6 0x10419c8645006e) (w 0x7603481e7004e 0x9e002804b0c89 0x82c00e86650672 0x12e2008776803b))) (q (q (w 0x1a61ef8541100d 0xfdc32d83691155 0x7410583f10cb2 0xe7a035c037000a) (w 0x19942ca865b07c2 0x141f8820b00d6 0x122c400406b803a 0x7e4025406980d2)) (q (w 0x19431f836905da 0xc9a025c63f00be 0x18fc014805f8626 0x19fc329804b03ce) (w 0x4d401b86590cca 0x196c020806b0c8a 0x1400e820b0b2a 0x1406c805e800b))))) (q (q (q (q (w 0x196c105867f0ca6 0xdc32c801d0b2a 0x1914020866500d6 0x196c013820a800b) (w 0x22aa002c0050b2a 0xfb400b401d9002 0x1b7c19b8030802f 0xa60448080804f)) (q (w 0xc644084df0115 0x106129869303b1 0x12b409f84d50b65 0xe442bf85ad0552) (w 0x17e1ec87c48097 0x2241aa87350d1d 0xcb4469811680cb 0x5c404f830f0656))) (q (q (w 0x21c02d81a902ee 0x110c449406b91da 0x3ec054800d0712 0x60408180eb06fa) (w 0x4cc32583ed00d6 0x4e432f80b50c7e 0x1432b8581011a 0x196433186650442)) (q (w 0x107c2a28661006e 0x1b5c34285e280d7 0xac4099864b07da 0x198c20f854500d6) (w 0xe2408e82bc80d7 0x294188806d06f6 0x18fc47681ef00b6 0x198c1f6806b0272)))) (q (q (q (w 0x1e600281330c96 0x6d4075845d0019 0x1e42ad81810cbe 0x1432b808d016a) (w 0x198c33282210cb2 0x192a006c06b006e 0x34035c133084a 0xa006c0050cc6)) (q (w 0x7cc143800d04c6 0x19941fb800501c6 0x3ca001c0370cb2 0x6cc09c863f00b6) (w 0xecc074841c801b 0x21c3bb88ef024a 0x23dc31f802702f2 0x19d444a8139051a))) (q (q (w 0x160432f854507da 0x196433086650196 0x71a013c657083e 0x19e203cc4ef0f46) (w 0x1e414186b9017a 0x10431684230942 0x77c1a4826309de 0x10401386628083)) (q (w 0x192c00681df0eae 0xfdc00286610266 0x195c00186530cca 0x243a006c0370cb2) (w 0x1ec41ec402780a2 0x7b442383348083 0x7a203cc6830492 0xfb4476407b8526)))))))))) (q (q (q (q (w 0x10602080788103 0x67c04180fd0249 0x1b4039800b051a 0x9c03d80810082) (w 0x4e431f80cb117a 0xdc0018653000a 0x4cc325800d083e 0x22f449a80ec801b)) (q (w 0x4cc32580798196 0xc329807b800a 0xae41b74003801a 0x1bc0898331004a) (w 0x282006c11100a6 0xadc199405380ee 0x135c1ec82f90712 0x90c086407789c2))) (q (q (w 0x16c1f6802304f2 0x1b4052819e810b 0x33c096868f001a 0xae4005400d80b6) (w 0xbe43ce88f10f52 0x20c04484bb07b2 0x151c29b84d7001a 0x4840d5400d810a)) (q (w 0x1cc0888049012e 0x1d408640498522 0xfb4042827910fe 0x3431f407380b6) (w 0xc099864b0272 0x16c0248005083e 0x192c09c863f00e6 0x1420f80030266)))) (q (q (w 0x9240d3870a801b 0x1d41f5805f021e 0x3443f841b0093 0x4e431f805b00e6) (w 0x4cc3258003000a 0xa640438732801b 0x18fc01180810206 0x3400181810272)) (q (w 0x17e00281330c96 0x26442783090d91 0x65c39480750386 0xa5c2898087004e) (w 0x18fc0118081117a 0xfb427c805f0272 0x192c20f8003000a 0x238266)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,6247715036563814300987818345046021),(1,17046446133),(2,1245237),(3,1040457422702567571),(4,1013423726082072711),(6,1080973868241690664),(7,34155733401252737667211269),(8,347129889809574759976494506593170278727733),(9,1365185175439756402694),(10,9372085527150213128245),(11,140204713058461),(12,8892267504412428304529),(14,123709018439837),(17,1139542660542636085),(19,84122438606985),(20,62871780490827328461537412),(21,1499188),(23,631421964071222995438592532521),(24,77077544396111442143993999),(27,1761333),(28,16174882856),(30,17181712585),(31,99136086627477144262221829),(32,76171218673510031496904757),(36,623989185015257056738989375541),(37,93545240256126569624326500560073812050189658918035479),(38,84121834545192),(41,7674768869355418689672),(42,14429692054),(43,84122438541352),(44,110511187476613),(45,84122371432488),(48,110511187370024),(49,4503214929396461412284692796850217),(50,7637857356362787512465),(51,15302459539),(52,139104395993289),(53,139101711048801),(59,5172635957096369769809178945781820),(60,110513200799897),(61,110513200308277),(62,101167016157245),(63,940872817863780186874505035804),(73,123709823779020),(77,15101305038),(78,4686022490508392587311),(81,12282175540),(83,116010960257179),(89,8744788131264694026292),(96,38388006967723750129573908),(98,4686035995256873680925),(99,118207768879236),(100,11437373169107428777991),(102,7933045821426577326212),(106,77077802506397889886118034),(107,14094753694022233456687),(111,140204712927451),(114,14430077081),(129,828746454143221905),(133,122103721638093511576616982),(140,9408699751442496397364),(141,1139511322648936488),(142,16175112232),(143,15504023592),(149,16175128616),(158,9335079445721493610551),(165,132503030603816),(167,90718635196456),(168,125905154768936),(169,125905155432488),(170,95118829854772),(171,1031422182813835316),(172,15369576601),(173,1835152),(174,1026915284114505769),(176,17531453724441157293981700),(177,1540282755446136851),(178,255039829302720546188015509512),(180,38387564200843729929953305),(181,6287802019076571733857219320627204),(183,100617059360808),(186,125908243038405),(187,97318524297256),(189,631419243840446822990715346996),(192,101717039816745),(193,15975443351874444894249),(194,1013430872706261125),(196,732917933985686871803571765256),(199,12416589864),(200,16980517089),(201,6789194543930004275240),(203,77076548127799228436258961),(205,118210788794515),(209,4686022494356817502249),(215,9335133490565417771060),(217,101717107744808),(220,15385575404921151725609),(222,101717106917416),(224,7464233777429770628539699872514124),(226,101717040627753),(227,11806740434632982380585),(229,999920074092658838),(230,4685936919365754150934),(231,4685981949314176983048),(232,131956832010281),(234,8781690626611434561671),(236,13577366650331427348521),(237,131956832239657),(240,4169450589554852831249),(241,80274080735272),(242,101165338648616),(248,1148557006959247517),(253,1396163717401862163),(254,12282388532),(255,12550823988),(256,12013690932),(257,33854018585804027250196524),(258,1794205),(259,819739254888472629),(261,1278104),(262,1153045214430617745),(263,33551454981412405790564396),(268,103366442500148),(269,101167016476724),(270,103366039732276),(271,103366442385460),(273,940928126220081600453214134310),(275,3800421132487614603289),(277,123710025162956),(279,517249969199400696251725309579028420984836),(282,990899682510405684),(283,101717107744820),(284,15369609373),(285,1080984321119551632),(286,15369691269),(288,900804047979053096),(289,9408839363030877872269),(290,130870721258093759498199066),(293,968389382498361476),(294,139100570230836),(296,72846562295392469364818062),(298,16980386007),(301,38388006886672702141603886),(303,1148555360107741361),(310,9371981935014075678793),(311,594277717488728213053628457093),(313,633902377916796758816055337012),(314,5172611201923062641459550108033076),(315,139100905775156),(326,12819292332),(328,17114325164),(330,981897981082181777),(333,9371945888628964769934),(335,911201249575334557431001325631),(343,108202661339699891323461673),(344,1876169),(345,14161658060),(346,125357748543620),(354,12617996332615961337863),(358,1148544912465666193),(359,8117414167029220417588),(361,2576175538829058658270327574175766),(365,11363757329598632009769),(366,1761485),(368,123709958094993),(371,17181712603),(372,101166076813364),(373,7379161548077886939161),(378,77077913267911181779140660),(379,138001327259700),(382,1878069771674361916),(390,1085487370991141009),(392,8892312514568165326888),(393,123708548292741),(397,9408979013656686862388),(400,1657386792527716400),(401,140754468184116),(402,84672462872628),(403,100615851131012),(424,123709823770825),(428,112710479200396),(430,123709689569481),(431,125358420066436),(432,9224385462233481183389),(447,936832844864520327),(455,140203907621065),(458,14765596825),(465,4686035998007800291353),(471,15237402456538739040278),(474,1794203),(475,15101173893),(476,132503634845841),(481,4612172462716038299684),(485,86321730314292),(490,594282553966873517552186196101),(491,16980353230),(492,14832746653),(503,126457260597391),(516,1148541615004664012),(522,140202699579596),(523,9408839363030676545588),(524,14698381469),(541,1148539962515472529),(547,1040449725516685447),(548,1062975421308510260),(553,15101173961),(556,15385147562956551528489),(557,15385147569556372815908),(561,38388006967745190941876272),(578,13134644785966536564809),(586,1013430876330508438),(593,13577366650333441073193),(595,47152793000966896681934901),(603,1387177408398270484),(604,140204511453359),(606,84122707050641),(608,119860794851527),(614,9482711918163660996744),(616,932355635596632200),(619,17114554525),(630,1013423728363749521),(635,1040435979809603719),(637,15100780691),(638,139101711081605),(642,8892267494514810273925),(649,1148555357826039958),(650,1148531717184864401),(652,103915527053364),(653,140200014716980),(655,139100905914420),(677,124826276857168573095288894),(680,1148539963320803478),(681,222652312633348),(682,828760199649271860),(683,9408924942419383951412),(684,1139511321576022068),(685,38387195238940657974698025),(687,4169450593402741030960),(688,1148513574035103796),(689,828757999954927668),(690,125908712800453),(694,1278049),(701,1139511871801630772),(702,3547433),(706,1802455),(709,3416373),(710,77380661366782732096741428),(711,3547445),(712,3383607),(715,1835164),(717,3547447),(724,3547457),(727,905323590928482357),(731,123155772538904),(732,11806479219254102499369),(733,222657145061452),(734,1085491219885859020),(736,1679539),(738,1835033),(740,138001058660404),(743,3383639),(746,116010826104884),(749,563012082606710825),(750,100616321048628),(751,38388006882169101574660118),(752,1179677),(755,3514721),(760,1278096),(767,140202833682584),(768,9408830365177941729332),(769,4612194980715517411345),(774,3481969),(780,16980386002),(782,123707407442073),(784,1387141674270367780),(785,14765047940),(806,15101100189),(823,38387564200843729929641992),(824,1720444885033271358),(827,3416445),(830,1843419),(831,4686035996358532849689),(832,84121834545201),(833,14698127500),(834,2056412),(837,17114521753),(838,3383679),(839,10268893316),(840,16845971589),(843,981885336094474395),(845,3449161),(847,101715093651496),(852,15101255833),(858,140753663434957),(862,15369773261),(863,16980263069),(867,1026935627428962436),(870,3383655),(872,140754602959056),(875,13758963869),(877,15385147566807593812028),(884,208915598770235),(887,140203706245310),(890,1711437685778513980),(891,140204578291884),(906,77078245453459833969107097),(911,15369732229),(913,1277977),(915,140203706269883),(917,7674534665130284777605),(918,14020088513050473963580),(919,16979828883),(925,1761476),(930,936845491261546632),(943,140752589553759),(944,1153045214430625996),(951,990895283792871581),(956,8412706204991721275549),(966,12349530265),(967,1720444885033402430),(974,77078319285472674971369662),(976,1085481321462112396),(978,1148548762098712766),(980,16846127300),(984,1085481319381696648),(986,13577366650332836921392),(988,1153061708312854651),(996,1085481871150817420),(997,1153061709118554287),(1002,936845489248256133),(1003,119860794867909),(1008,16980385988),(1009,101165338599557),(1012,101165338599559),(1014,12349284487),(1016,14765744324),(1024,15101321420),(1025,1126026915805282482),(1030,9445881521099398504670),(1031,140203907621072),(1033,1153045213558063254),(1036,1139548160517439645),(1041,15101255837),(1042,15101214877),(1044,14093884498192760496183),(1048,138554573168781),(1051,140754468610253),(1057,122060489285767),(1059,8892253978219175354504),(1060,126459139653673),(1069,15385147558008279416877),(1071,1540353673946349590),(1072,8892344050210917433480),(1078,140752589652175),(1079,13577312605487772540976),(1087,17114587340),(1088,1148555359436914863),(1094,123709689569425),(1100,10920927384338698674184),(1103,1179673),(1104,12101528030949210136644),(1109,123709957996701),(1113,106390158108042179981795401),(1115,210560637960240),(1118,12282208403),(1120,1013431976714641553),(1122,1441214007326769193),(1132,1657386792527724585),(1133,222105577119788),(1134,12282175624),(1136,1711436585126035509),(1144,999920074092650643),(1150,12282159236),(1164,140202833862860),(1167,140754602959068),(1176,84122707042437),(1177,1085481871150817416)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739435,get4 s2739435 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739435 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x216c1428001045d 0x15f42c781830cee 0x98c0ef86130c12 0x12c085400183e6) (w 0x23640ec84810b76 0xfcc1fa84210002 0x176c13181df0692 0x58c00785528003)) (q (w 0x32416d84b711b6 0x166c2c781830b9e 0x7cc0ef86130c0e 0x12dc0098620801f) (w 0xb142c8858b044a 0x16e42ec85a30b4a 0x4e0f982630306 0xadc1f587a90a65))) (q (q (w 0x4c13f829f10fe 0x4007886f0936 0x192c001800501c6 0x107c2a381df0266) (w 0x8c33185db0cba 0x198432b800d0ca6 0x1da000c0370cb2 0x145429b85350936)) (q (w 0x22f40138048801b 0x65c28a800d000a 0x4e431f82970196 0x198c2a382630002) (w 0x1433083490046 0x192c20f86570006 0x16c18840018266 0x192c001800509ae)))) (q (q (q (w 0x4e431f80010266 0xee43d083d8801b 0x90c081855111e2 0x1440368040801f) (w 0x5c09c863f000a 0xc099864b0002 0x21fc03a83588027 0x1a3c005800f01f6)) (q (w 0xc00287e90026 0x18fc00081330c96 0x3600681810272 0x1d41bf8013064d) (w 0xc14b819706ce 0x4099864b001a 0x600281390c7e 0x135c2d7806505f1))) (q (q (w 0x4cc31f864b0dae 0x400180050272 0xc03d80008007 0x20dc44683708003) (w 0xe1ef843310da 0x18fc253888d0ebd 0x198c0608131020e 0x192c33082e70006)) (q (w 0x36000865b050e 0x228426183030381 0x16c4303842b0682 0x152c1f883f907f6) (w 0x10e432f826d093a 0x141c1ef813d002a 0x198432b800d0a86 0x432d80370cb2))))) (q (q (q (q (w 0xe52006c665050e 0xf42a1800f87be 0x34000865b000a 0x22342f0400d8ca6) (w 0x196c17386d10027 0x13941ea40178002 0x54c01283871062 0x3b4347811f0576)) (q (w 0x8c02d85e08047 0x192c00b853d000a 0xf6000865b001a 0x83a020c40d05c1) (w 0x1314056828102d6 0x18340e984b70546 0x27c2d4859b0b1e 0xc7c044862b0c4e))) (q (q (w 0xeec04d842711c2 0x50c0a2805b0082 0x11ec09883c30c7e 0x98433081f30cba) (w 0x14f43318659000a 0x194c01b864b002e 0xf4000865b001a 0x196c46085e0802f)) (q (w 0x63c268403d8002 0x26c07a81310c7e 0x5c030840d007a 0x4006865b0c96) (w 0x21b43eb400d800a 0x3b200bc2e70866 0x1c7c02b803d8d1e 0x5c2a1813d0e5e)))) (q (q (q (w 0x19341f08653006e 0x14000865b001a 0x18fc301865c8083 0x15c44682630046) (w 0x14f4478842b0cc6 0x198426b891f081a 0x432d83e10cae 0x195c0068041000a)) (q (w 0x14189803c8047 0x8c03080010cb6 0x16f2006c005001a 0x14fc40786b505ce) (w 0x22404d842a8047 0x16c43082070246 0x4c431f836d0296 0x14000865b001a))) (q (q (w 0x1a0c2de842a807b 0xf841db80211002 0x13ec02b40218c9a 0x196c010868f01da) (w 0xf432580050002 0x3fc0e5400d801a 0x340d9878c807b 0x18c17c400d800a)) (q (w 0x3b409483b5014e 0x1260c0800c8083 0x12025c0270bc1 0x592024c04901de) (w 0x12c07a40578586 0x340c080490186 0x18743254049800a 0x432d80050092)))))) (q (q (q (q (q (w 0xbe2024c00d0302 0x74201ec801007a 0x40068659002a 0x5c1c5404b806e) (w 0x432d804b0a86 0x9fc2d481c68097 0x150c37a88130c56 0xeec04d83df0cc6)) (q (w 0x432d80490096 0x19843328261001a 0x12e02480050196 0x18fc33780150cbd) (w 0x22f400b80270a86 0x199433086570cb2 0x196c024864d07c2 0xec01b80050002))) (q (q (w 0x12c32580cb01da 0x1a5a00bc049000a 0x12e04184f70476 0x12c04883b51119) (w 0x4a4096842b092a 0x1404020404b8196 0x26c1ee80090a26 0xbc09680310096)) (q (w 0xdc065840d052e 0x196c0028017001a 0xa017c0490002 0x1c52001c53d01be) (w 0x13ec10289190022 0x198c2ed865d0472 0xbc1f080030d0a 0x432d8005002e)))) (q (q (q (w 0xe3308049001a 0x3404986bd1091 0x196c00185f106da 0x126c3c740118002) (w 0xb7c13f868d067e 0x102c27680890c3e 0xeec04d86f50012 0x198c13580cb0022)) (q (w 0x192c33280370322 0x12400185f106da 0x4600280010cb6 0x3b42e0803b0311) (w 0x15d4318852904fe 0xfc432e814108b2 0x13bc049842b08ba 0xc1b6826b0196))) (q (q (w 0x5433186650092 0x178401b8659001a 0x432d864b0022 0x9141014017800a) (w 0x1e3c0d080f701ae 0xa3409385a90d1a 0x224315861f04fe 0x1bd418f840b09da)) (q (w 0x32c00b83bb0136 0x198c13584ef0bc2 0x1994008844d002a 0x196c00280370cb2) (w 0xc25f80490002 0x6e42ba40118c96 0x8c00840159132 0x4600180010cb6))))) (q (q (q (q (w 0x200401e83570855 0x5432e80cb056e 0xf84326866304c6 0x77432b80430322) (w 0x196c0018011001a 0x600280490002 0x12406588bd0979 0x431f80050022)) (q (w 0x17c403c80488003 0x122001c0050002 0xc000805d11ba 0x7940774001800a) (w 0x1615a800a8007 0x1d12006c3630b79 0x20c005401182ee 0x1a141598360802b))) (q (q (w 0x5e1f0845306a2 0xbe3f081750c31 0xa6a018c4190529 0x90406640198032) (w 0x411e837902b2 0xb540cd800a806f 0x92c1eb403b888e 0x198c1bc8585047a)) (q (w 0x413b8818807b 0x10413b80b28083 0x15b2024c0090002 0x434f81510af6) (w 0x12c30c865a8097 0x40a8869f0baa 0x16e22e865e8097 0x12c0ac86570ab6)))) (q (q (q (w 0x194c2ac856c8097 0x15b2025c0010096 0x148c20f85450646 0x1dba025c0010096) (w 0x7c417c84910972 0x135c02083ed04ee 0x19942b6800109f2 0x188a025c6590096)) (q (w 0x1864342871f0092 0x196c1ef802f0fc2 0xbe331803d0096 0x13a425c81570ac1) (w 0x1afc274821c807b 0x102024c00104ee 0x82a025c3ed0d0a 0x544331802f0092))) (q (q (w 0x4015405f8002 0x714126820a80c3 0x17c017866300c2 0xeb4421402f8002) (w 0x8f417482f90016 0x54434f80370b0a 0x196432282dd0002 0x3ac0f1863e806f)) (q (w 0xa1c2ef80b50272 0xba4000869f07ee 0x40a8802f0d3e 0x3c201bc0370c8a) (w 0x2c02681930066 0x7fc13e82bb034e 0x86c30e82e9070e 0x141c34f821f0baa))))))) (q (q (q (q (q (q (w 0xce0008151005e 0xde01b865b0c8a 0x31c09980550c95 0x12740d1404d847a) (w 0x136026865880ab 0x2c003803b0ac9 0x8f439d8379088e 0x4c400c863e800f)) (q (w 0x192c26083ef0cc2 0x208c33e83a100aa 0x196c11580c70cbe 0x88416e823d000e) (w 0xbc0ac84ef0a46 0x1e02680370cb2 0x236200cc0010795 0xd2445988c50a12))) (q (q (w 0x156c32f845d0cc2 0x195c2d4860d0bce 0x20a431c86350c6e 0xee0178159050e) (w 0xb7c12880890bc1 0x7432588010012 0x13bc32f81a30936 0x19f417c8357071a)) (q (w 0x1af40ac802f08ba 0x21b200ec03b0cb6 0x4c218404d87c2 0x150c026864b1002) (w 0xbc2918507003a 0x196c35e867d05f2 0x191401b80070076 0x15941ec8388800f)))) (q (q (q (w 0x175426b85630972 0x19942b680010b92 0x544019869f0cb6 0xc32009c001000e) (w 0x2c02382f5108e 0x155c13a868f0032 0x1f2a00ec00109ae 0xf6428c87a9096a)) (q (w 0x426b80310aca 0x29c10088028067 0x1454093800b0a5a 0x12cc39380891262) (w 0x31c1ce40378002 0xde416e823d082a 0x77402b403b8cb2 0x15b2021c34b0086))) (q (q (w 0x1994021863f003a 0x196c32b805b0087 0x11340e8404782b2 0x9cc2c6404d82b2) (w 0xcc179841b0966 0x13432f81390c7e 0x11c2a381330c96 0x199401785070cb6)) (q (w 0x1a1401e40338002 0xf600083e1070a 0x1caa023c0230099 0xdc34784491062) (w 0x18fc44680890da2 0x11c32f84370262 0xbe401e864b0012 0x19f435e80231002))))) (q (q (q (q (w 0x4c332803b0066 0x4003802f0a0e 0x18040f18010800f 0x420683e1082e) (w 0x38401a817a8023 0x21c440812d05ee 0xf8420b86010532 0x1912009c001081a)) (q (w 0x22340084007800e 0xce09b80068023 0x1c8c00340358cb6 0xde32c80351046) (w 0x1994008c4d70021 0x18fc08f865f02d2 0x47433081350416 0xac401b865701c6))) (q (q (w 0x16a01ac035000e 0xd40038037044e 0x106201dc2b10cae 0x18fc169888d04ae) (w 0x150c09a83f90ec2 0x141c291867f039e 0x198402283e10176 0x1994009889e807b)) (q (w 0x38c11081c5007a 0xec113865f071a 0xbc019865b0d7a 0xdc113865f086e) (w 0xac432b8035000e 0x217a003c0070e46 0xac329402f86e6 0x2a003c001000e)))) (q (q (q (w 0x552015c7ed0fc6 0x410d40338002 0xde0008218806b 0x7f201dc0010439) (w 0x413b403d8002 0x11e0008518808b 0x147a026c0010a35 0x42aa40558002)) (q (w 0x16e000832480af 0xc6a02fc0010645 0x405140638002 0x1b600081ae80cb) (w 0x932039c0010bb9 0x411b40778002 0x1ee000869e80f3 0x6f2040c001029d))) (q (q (w 0x408d40858002 0x23600082348117 0xb3a047c0010231 0xbac32c40018002) (w 0xae015863e8123 0x67425a80d50875 0x191416e80e48127 0x25e09b80958cb2)) (q (w 0x1c02283ed0ef1 0x25e04b865a8133 0xda01ac0810069 0xa34118816f00aa) (w 0x156042803d0116 0x1912040c0070cb9 0x4e4015408b80f6 0x22c003803900ce)))))) (q (q (q (q (q (w 0xae09b86610c8a 0xf401a88fd00a9 0x156246815c806b 0x1c27e804b0092) (w 0x402a40498ada 0x138427480410076 0x1c02283ed0132 0x10633080490ada)) (q (w 0x198a022c0610ca5 0x12f2015c02b0082 0x18fc2ef80b50032 0x192c3228139050e) (w 0x194a020c3f70266 0x25c322804100ca 0x15b2015c1370056 0x12fc2a2866300be))) (q (q (w 0x102015c5230056 0x11401580970746 0x1ec001402b8cb6 0x1914354802a8007) (w 0x208c01540418cb2 0x196402080e30416 0xe00186448083 0x194c09e80690cad)) (q (w 0x96a024c007010a 0x187c2f5807f090a 0x73416183f9075e 0x41400b86570cfe) (w 0x107c21a809d0416 0x10405d80e30056 0x12e04084ef050e 0x12e025812b0cbd)))) (q (q (q (w 0x1041c680490cc6 0xc04286530056 0x4f401a86528093 0xac33180390cae) (w 0x1240258007071a 0xda01ac0410006 0xd4022403784ae 0xe62748778806b)) (q (w 0x401d81ad02b9 0xaa000c007022a 0x174268403b8322 0x31409881d30c7e) (w 0xe5417c864b0776 0xac33e8453002e 0x19c412b88b6808b 0x3b41f880010d02))) (q (q (w 0x1b1c005842b09d2 0xf8432688250d1e 0x1c01580670042 0x3b40c2868e8043) (w 0x18fc37a80270776 0x19c431881310cee 0x1f52013c2670056 0x774002863f0112)) (q (w 0x26c062800903a6 0x9c1f8842b0776 0x19c010864b001a 0x198c015867d008a) (w 0x191414380350076 0x19140328653000e 0x11c01c80568013 0x574046400d800e))))) (q (q (q (q (w 0x1f242828075057a 0x340cc819d010e 0xf8409a863f06da 0x7141058007002e) (w 0x2407180350056 0x627480008013 0x18400440218ef2 0x1b410540098cc2)) (q (w 0x12fc329813d0cae 0xac0048041071a 0x9e003800301c6 0xaf201ac0770415) (w 0x22341b287f104de 0x18fc1f8820d085e 0xf8400b81350cfe 0x10400484bf0056))) (q (q (w 0x194c2a1820b000e 0x9c33184bf0a46 0x9e00180e30012 0x191409e800f0cad) (w 0xac020838d0ca6 0x4412400f800e 0x95c133864b07c2 0x194c007866308c6)) (q (w 0x9c0ef802b0102 0x71401a40018012 0x3e00080e3004e 0x13a41f080170ef1) (w 0x95c13380370c96 0x198c32981c508c6 0x77c00080e3001e 0x240158081004e)))) (q (q (q (w 0x196a000c061000e 0x199409b820b0022 0x4d431f800101c6 0x433240038006) (w 0x209401788aa8013 0x13c00c800a801f 0x18fa008c05901da 0x19843228139003a)) (q (w 0x5e32d80090b2e 0x114c1ae84091155 0xe3c33040198cfa 0x4dc00480170cae) (w 0xe3c00440178cb6 0x1952013c661002e 0x9c00b80090046 0x9e0238030802f))) (q (q (w 0x141af802d03a9 0x1ea412f4005800e 0xdfc0418315013e 0xc54050402b86ce) (w 0x16c08083890772 0x1a3c015800b06fa 0x40402d402b86ce 0xdfc050800b0772)) (q (w 0xbe41b3802b0632 0x2e34784ab0dde 0xae0f6836700a5 0xec402d8015024d) (w 0xaf417c84130fe2 0x1a3c00582910056 0xd6c014400b800e 0x12ac002800b05e6)))))))) (q (q (q (q (q (w 0xae40388024800b 0xee403784cc8017 0x1bbc393880d0522 0x12ac17c841309fe) (w 0x2243938504802b 0x2c00a835b0836 0x2e255800500a2 0x24cc05086f704bd)) (q (w 0x1ec4148801506ce 0x1400d801f0066 0x1c01040058016 0x740ad400b8006) (w 0x1431f40158c8a 0x196402181390cbe 0xb8c345865b0ca6 0x542db80010006))) (q (q (w 0x1912002c009002e 0x17140048005009a 0x12cc25a8026800b 0x160028660802b) (w 0x1600280230011 0x198200bc2990f49 0x23c3ce4005800a 0xf64347841b0d22)) (q (w 0x12fc0ed40118022 0x7600380030037 0x742b680110729 0x195c322865b00d6) (w 0x6a008c009000a 0x140038003089a 0x4c4166863e8037 0x64325865f05f2)))) (q (q (q (w 0x2400d867d08a6 0x4dc008c0110cae 0x17fc33240198cb6 0x400c801101c6) (w 0xfb403140018cae 0x196c004856d000e 0x58411140118cc6 0xa7400581fb0776)) (q (w 0x66001825704ca 0x157c396827f0f71 0x4e431f80150032 0x1ba4157803f0cbe) (w 0x166c33b86cd0d36 0x184c30486070c16 0x194c325847b0f6a 0x25409980090cba))) (q (q (w 0x12fc2a382e303be 0x196c1a480110a0e 0x1c0018001000a 0x1f422d86088033) (w 0x1cc03c87b50276 0x6401e86450cba 0x40ef865b0692 0xc00380050022)) (q (w 0x4f432940118b8a 0x663318255000e 0xf8400980170019 0x2d4007400d881a) (w 0x18fc2e8888d097a 0xa9412b81e10db6 0x11ec1f0864d0016 0xc17180670cfa))))) (q (q (q (w 0x1bdc29c400b800e 0x126c0d0840d0126 0x9fc140820f0cbe 0xa8c15784a30642) (w 0xbf42d285f50c12 0x192c09882670c7e 0x191432980670016 0x254004808108f6)) (q (w 0xb8c00281df0032 0x1c00180110002 0x1e00a800c800b 0x2e32c88230e45) (w 0x4d432580070c7d 0x194c048865f025e 0x714005838d0012 0x4171800501c6))) (q (w 0x3080030022 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h16 h28 h32 h44 h52 h58 h59 h64 h74 h79 h96 h106 h108 h116 h122 h123 h124 h188
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4011 u60 60) u124 124)
  have u81 := (R (R Z4012 u60 60) u124 124)
  have u33 := (R (R Z4097 u60 60) u124 124)
  have u97 := (R (R Z4098 u60 60) u124 124)
  have u53 := (R (R Z4156 u60 60) u124 124)
  have u117 := (R (R Z4157 u60 60) u124 124)
  have good : Claims4 f s2739435 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u121 Z1271 121),(R u79 Z2412 79),Z3820⟩,⟨(R Z298 u69 69),(R u32 Z1554 32),Z2767,(R Z298 u69 69)⟩,⟨(R u79 Z656 79),(R u37 Z1910 37),(R u121 Z3144 121),(R u79 Z656 79)⟩,⟨Z989,(R u121 Z2106 121),Z3521,Z989⟩⟩,⟨⟨(R u65 Z68 65),Z1341,(R u16 Z2439 16),Z3874⟩,⟨(R Z405 u80 80),(R u32 (R u16 Z1620 16) 32),Z2815,(R Z405 u80 80)⟩,⟨(R u79 Z767 79),(R u37 Z1961 37),(R Z3210 u122 122),(R u79 Z767 79)⟩,⟨Z1076,(R (R Z2221 u108 108) u123 123),Z3613,Z1076⟩⟩,⟨⟨Z159,(R (R Z1445 u96 96) u124 124),(R (R Z2565 u52 52) u58 58),Z3918⟩,⟨(R Z533 u15 15),Z1770,Z2863,(R Z533 u15 15)⟩,⟨Z898,Z2011,Z3304,Z898⟩,⟨(R u21 Z1142 21),Z2343,Z3666,(R u21 Z1142 21)⟩⟩,⟨⟨Z187,(R u32 Z1512 32),(R u116 Z2677 116),(R (R Z4162 u60 60) u124 124)⟩,⟨Z562,(R Z1817 u97 97),(R u121 Z2940 121),Z562⟩,⟨Z941,Z2050,Z3412,Z941⟩,⟨Z1201,(R u106 Z2368 106),Z3746,Z1201⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1293,Z2416,Z3827⟩,⟨(R u79 Z335 79),(R u32 Z1562 32),(R Z2778 u53 53),(R u79 Z335 79)⟩,⟨(R u16 Z687 16),(R u101 Z1932 101),Z3178,(R u16 Z687 16)⟩,⟨(R (R Z1013 u28 28) u52 52),(R (R u106 (R Z2168 u74 74) 106) u122 122),Z3563,(R (R Z1013 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z116 65),Z1373,(R Z2482 u108 108),Z3878⟩,⟨(R Z455 u74 74),Z1728,(R Z2832 u53 53),(R Z455 u74 74)⟩,⟨(R (R u79 Z773 79) u80 80),Z1983,(R (R Z3234 u59 59) u64 64),(R (R u79 Z773 79) u80 80)⟩,⟨(R u85 Z1105 85),(R u37 Z2281 37),Z3619,(R u85 Z1105 85)⟩⟩,⟨⟨Z173,(R u85 Z1481 85),Z2586,Z3952⟩,⟨(R u79 Z543 79),Z1785,(R (R Z2885 u52 52) u64 64),(R u79 Z543 79)⟩,⟨Z920,Z2028,Z3317,Z920⟩,⟨(R u85 Z1168 85),(R Z2351 u42 42),Z3680,(R u85 Z1168 85)⟩⟩,⟨⟨Z193,Z1518,(R u116 Z2685 116),Z193⟩,⟨(R (R Z589 u28 28) u44 44),(R (R Z1843 u44 44) u52 52),(R u121 Z2944 121),(R (R Z589 u28 28) u44 44)⟩,⟨Z954,Z2054,Z3437,Z954⟩,⟨Z1218,(R u106 Z2372 106),Z3763,Z1218⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1312 u28 28) u58 58),(R u79 Z2421 79),Z3831⟩,⟨(R Z349 u69 69),(R u79 Z1595 79),Z2797,(R Z349 u69 69)⟩,⟨(R (R Z720 u74 74) u80 80),(R u101 Z1936 101),(R (R Z3184 u58 58) u64 64),(R (R Z720 u74 74) u80 80)⟩,⟨(R u116 Z1035 116),Z2188,Z3572,(R u116 Z1035 116)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1392 u123 123),(R (R Z2486 u80 80) u108 108),Z3882⟩,⟨Z473,Z1750,Z2841,Z473⟩,⟨(R u32 (R u16 Z791 16) 32),(R u101 Z1988 101),(R Z3258 u123 123),(R u32 (R u16 Z791 16) 32)⟩,⟨(R u85 Z1110 85),(R u101 Z2311 101),Z3652,(R u85 Z1110 85)⟩⟩,⟨⟨Z178,(R u85 Z1490 85),(R (R Z2616 u52 52) u59 59),(R (R Z4047 u60 60) u124 124)⟩,⟨Z547,Z1800,(R u57 Z2923 57),Z547⟩,⟨Z924,Z2042,Z3322,Z924⟩,⟨Z1180,(R u106 Z2356 106),Z3718,Z1180⟩⟩,⟨⟨Z286,Z1536,(R (R u116 Z2695 116) u124 124),Z286⟩,⟨(R (R Z615 u74 74) u108 108),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R u57 Z3111 57),(R (R Z615 u74 74) u108 108)⟩,⟨Z969,Z2060,Z3501,Z969⟩,⟨(R Z1230 u96 96),Z2382,Z3780,(R Z1230 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z1337 u74 74) u122 122),(R u79 Z2427 79),Z3861⟩,⟨(R Z401 u80 80),(R u79 Z1599 79),(R Z2803 u117 117),(R Z401 u80 80)⟩,⟨(R u79 Z762 79),(R u101 Z1940 101),(R Z3205 u122 122),(R u79 Z762 79)⟩,⟨(R u85 Z1060 85),(R (R Z2195 u44 44) u59 59),Z3578,(R u85 Z1060 85)⟩⟩,⟨⟨Z139,Z1428,Z2541,Z3886⟩,⟨Z521,(R u106 Z1756 106),Z2852,Z521⟩,⟨(R u32 (R u16 Z797 16) 32),(R u101 Z1998 101),(R Z3263 u123 123),(R u32 (R u16 Z797 16) 32)⟩,⟨Z1129,Z2325,Z3658,Z1129⟩⟩,⟨⟨Z182,(R u32 Z1501 32),(R u116 Z2630 116),(R (R Z4130 u60 60) u124 124)⟩,⟨(R u79 Z555 79),Z1811,(R u57 Z2927 57),(R u79 Z555 79)⟩,⟨Z928,Z2046,Z3331,Z928⟩,⟨Z1195,(R u106 Z2362 106),Z3724,Z1195⟩⟩,⟨⟨Z290,Z1546,Z2753,Z290⟩,⟨(R (R Z640 u5 5) u15 15),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u121 Z3132 121),(R (R Z640 u5 5) u15 15)⟩,⟨Z980,(R u121 (R u106 Z2093 106) 121),Z3512,Z980⟩,⟨(R u57 Z1248 57),Z2394,Z3789,(R u57 Z1248 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R u121 Z1274 121),Z2413,Z3823⟩,⟨(R u79 Z331 79),(R u32 Z1557 32),Z2768,(R u79 Z331 79)⟩,⟨(R Z669 u69 69),(R u37 Z1911 37),(R u121 Z3150 121),(R Z669 u69 69)⟩,⟨Z990,(R (R (R u106 Z2164 106) u108 108) u122 122),Z3524,Z990⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1363 u28 28) u59 59),(R (R Z2456 u44 44) u64 64),Z3875⟩,⟨(R u1 Z408 1),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z2823,(R u1 Z408 1)⟩,⟨(R u79 Z768 79),(R u37 Z1971 37),Z3211,(R u79 Z768 79)⟩,⟨(R u21 Z1080 21),(R Z2222 u123 123),Z3614,(R u21 Z1080 21)⟩⟩,⟨⟨Z160,(R (R Z1446 u96 96) u124 124),(R u116 Z2579 116),Z3931⟩,⟨(R u79 Z539 79),Z1773,(R (R Z2880 u52 52) u64 64),(R u79 Z539 79)⟩,⟨Z901,Z2017,(R (R Z3312 u96 96) u124 124),Z901⟩,⟨(R u85 Z1156 85),Z2345,Z3668,(R u85 Z1156 85)⟩⟩,⟨⟨Z190,(R u32 Z1513 32),(R u116 Z2679 116),(R (R Z4165 u60 60) u124 124)⟩,⟨Z565,Z1818,(R u121 Z2941 121),Z565⟩,⟨Z944,Z2051,Z3424,Z944⟩,⟨(R u32 Z1202 32),Z2369,Z3756,(R u32 Z1202 32)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1305,(R u79 Z2417 79),Z3828⟩,⟨(R u79 Z343 79),Z1571,Z2793,(R u79 Z343 79)⟩,⟨Z705,(R u101 Z1933 101),(R (R Z3179 u58 58) u64 64),Z705⟩,⟨(R (R Z1014 u28 28) u52 52),(R (R (R u106 (R Z2169 u74 74) 106) u108 108) u122 122),Z3564,(R (R Z1014 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1389 u123 123),(R (R Z2483 u80 80) u108 108),Z3879⟩,⟨Z462,(R (R Z1734 u33 33) u42 42),Z2837,Z462⟩,⟨(R (R u79 Z774 79) u80 80),(R u101 Z1985 101),(R (R Z3236 u59 59) u64 64),(R (R u79 Z774 79) u80 80)⟩,⟨(R u85 Z1107 85),Z2299,Z3620,(R u85 Z1107 85)⟩⟩,⟨⟨Z174,(R u85 Z1482 85),(R Z2592 u122 122),(R (R Z3958 u60 60) u124 124)⟩,⟨(R u79 Z544 79),Z1796,(R u116 Z2892 116),(R u79 Z544 79)⟩,⟨Z921,Z2029,Z3318,Z921⟩,⟨(R u85 Z1169 85),(R Z2352 u42 42),Z3684,(R u85 Z1169 85)⟩⟩,⟨⟨Z247,Z1519,(R u116 Z2686 116),Z247⟩,⟨(R (R Z612 u74 74) u80 80),(R (R Z1844 u44 44) u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R Z612 u74 74) u80 80)⟩,⟨Z956,Z2055,Z3443,Z956⟩,⟨Z1220,(R u106 Z2373 106),Z3775,Z1220⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1314 u28 28) u58 58),(R u79 Z2424 79),Z3832⟩,⟨Z383,(R u79 Z1596 79),Z2798,Z383⟩,⟨(R Z721 u80 80),(R u101 Z1937 101),Z3192,(R Z721 u80 80)⟩,⟨Z1036,(R (R Z2191 u44 44) u59 59),Z3574,Z1036⟩⟩,⟨⟨(R u65 Z128 65),(R Z1393 u123 123),(R (R Z2487 u80 80) u108 108),Z3883⟩,⟨(R Z481 u42 42),(R u106 Z1752 106),Z2849,(R Z481 u42 42)⟩,⟨(R u32 (R u16 Z793 16) 32),(R u101 Z1995 101),(R Z3259 u123 123),(R u32 (R u16 Z793 16) 32)⟩,⟨(R u85 Z1111 85),(R u101 Z2317 101),Z3653,(R u85 Z1111 85)⟩⟩,⟨⟨Z179,(R u85 Z1493 85),(R (R Z2618 u52 52) u59 59),(R (R Z4062 u60 60) u124 124)⟩,⟨(R u79 Z550 79),Z1801,(R u57 Z2924 57),(R u79 Z550 79)⟩,⟨Z925,Z2043,Z3325,Z925⟩,⟨Z1182,Z2358,Z3719,Z1182⟩⟩,⟨⟨Z287,Z1543,(R (R u116 Z2697 116) u124 124),Z287⟩,⟨(R (R Z616 u80 80) u108 108),(R u101 Z1889 101),(R u57 Z3112 57),(R (R Z616 u80 80) u108 108)⟩,⟨Z971,Z2064,Z3508,Z971⟩,⟨(R u57 Z1239 57),Z2383,Z3784,(R u57 Z1239 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1338 u74 74) u122 122),(R u79 Z2428 79),Z3866⟩,⟨Z402,(R Z1601 u96 96),Z2806,Z402⟩,⟨(R u79 Z763 79),(R u101 Z1941 101),(R Z3206 u122 122),(R u79 Z763 79)⟩,⟨(R u85 Z1062 85),(R (R Z2217 u108 108) u123 123),Z3579,(R u85 Z1062 85)⟩⟩,⟨⟨Z141,Z1434,Z2560,Z3895⟩,⟨Z522,(R u106 Z1758 106),(R Z2855 u117 117),Z522⟩,⟨Z883,(R u101 Z1999 101),Z3292,Z883⟩,⟨(R u21 Z1130 21),Z2329,Z3661,(R u21 Z1130 21)⟩⟩,⟨⟨Z184,(R u32 Z1504 32),(R Z2646 u123 123),(R (R Z4138 u60 60) u124 124)⟩,⟨(R u79 Z556 79),(R Z1813 u97 97),(R u57 Z2928 57),(R u79 Z556 79)⟩,⟨Z929,Z2047,Z3333,Z929⟩,⟨(R u32 Z1197 32),Z2365,Z3733,(R u32 Z1197 32)⟩⟩,⟨⟨Z291,(R Z1548 u96 96),Z2764,Z291⟩,⟨(R u79 Z645 79),Z1905,(R u121 Z3137 121),(R u79 Z645 79)⟩,⟨Z981,(R u121 (R u106 Z2096 106) 121),Z3514,Z981⟩,⟨(R u57 Z1251 57),Z2399,Z3791,(R u57 Z1251 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z1277 121),Z2414,Z3825⟩,⟨Z333,(R u32 Z1558 32),Z2770,Z333⟩,⟨Z671,(R u37 Z1913 37),(R Z3155 u117 117),Z671⟩,⟨(R Z1010 u28 28),(R (R (R u106 (R Z2166 u74 74) 106) u108 108) u122 122),Z3525,(R Z1010 u28 28)⟩⟩,⟨⟨(R Z87 u74 74),(R (R Z1364 u28 28) u59 59),Z2469,Z3876⟩,⟨(R u65 Z446 65),Z1712,Z2824,(R u65 Z446 65)⟩,⟨(R (R u79 Z771 79) u80 80),(R u37 Z1972 37),(R (R Z3232 u59 59) u64 64),(R (R u79 Z771 79) u80 80)⟩,⟨(R u21 Z1083 21),Z2276,Z3615,(R u21 Z1083 21)⟩⟩,⟨⟨Z161,Z1470,(R u116 Z2580 116),(R (R Z3937 u60 60) u124 124)⟩,⟨Z541,Z1774,(R (R Z2881 u52 52) u64 64),Z541⟩,⟨Z903,Z2023,(R (R Z3315 u96 96) u124 124),Z903⟩,⟨(R u85 Z1166 85),Z2349,Z3670,(R u85 Z1166 85)⟩⟩,⟨⟨Z191,(R u32 Z1515 32),(R u116 Z2680 116),(R (R Z4166 u60 60) u124 124)⟩,⟨(R u16 Z566 16),(R (R Z1839 u44 44) u52 52),(R u121 Z2942 121),(R u16 Z566 16)⟩,⟨Z945,Z2052,Z3432,Z945⟩,⟨Z1205,Z2370,Z3759,Z1205⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1310 u28 28) u58 58),(R u79 Z2418 79),Z3829⟩,⟨(R u79 Z344 79),(R u79 Z1591 79),Z2794,(R u79 Z344 79)⟩,⟨(R (R Z718 u74 74) u80 80),(R u101 Z1934 101),(R (R Z3180 u58 58) u64 64),(R (R Z718 u74 74) u80 80)⟩,⟨(R (R Z1015 u28 28) u52 52),Z2170,Z3568,(R (R Z1015 u28 28) u52 52)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1390 u123 123),(R (R Z2484 u80 80) u108 108),Z3880⟩,⟨Z465,(R (R Z1737 u33 33) u42 42),Z2839,Z465⟩,⟨(R (R u79 Z775 79) u80 80),(R u101 Z1986 101),Z3241,(R (R u79 Z775 79) u80 80)⟩,⟨(R u85 Z1108 85),(R u101 Z2304 101),Z3635,(R u85 Z1108 85)⟩⟩,⟨⟨Z175,(R u85 Z1487 85),Z2594,Z3960⟩,⟨(R u79 Z545 79),Z1797,(R u116 Z2902 116),(R u79 Z545 79)⟩,⟨Z922,Z2030,Z3319,Z922⟩,⟨(R u85 Z1170 85),(R Z2354 u42 42),Z3690,(R u85 Z1170 85)⟩⟩,⟨⟨Z284,Z1532,(R u116 Z2689 116),Z284⟩,⟨(R (R (R Z613 u74 74) u80 80) u108 108),(R Z1866 u108 108),Z3105,(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R Z957 u17 17),Z2057,Z3449,(R Z957 u17 17)⟩,⟨Z1224,(R u106 Z2374 106),Z3776,Z1224⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1325,Z2425,Z3835⟩,⟨Z389,Z1597,Z2799,Z389⟩,⟨(R (R Z723 u74 74) u80 80),(R u101 Z1938 101),Z3193,(R (R Z723 u74 74) u80 80)⟩,⟨(R u21 Z1044 21),(R (R Z2193 u44 44) u59 59),Z3575,(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1422,(R u57 Z2490 57),Z3884⟩,⟨Z512,(R u106 Z1753 106),Z2850,Z512⟩,⟨(R u32 (R u16 Z794 16) 32),(R u101 Z1996 101),(R Z3260 u123 123),(R u32 (R u16 Z794 16) 32)⟩,⟨(R u85 Z1112 85),(R u101 Z2320 101),Z3654,(R u85 Z1112 85)⟩⟩,⟨⟨Z180,Z1496,(R (R Z2619 u52 52) u59 59),Z4110⟩,⟨(R u79 Z551 79),Z1808,(R u57 Z2925 57),(R u79 Z551 79)⟩,⟨Z926,Z2044,Z3327,Z926⟩,⟨(R u32 Z1187 32),Z2359,Z3721,(R u32 Z1187 32)⟩⟩,⟨⟨Z288,Z1544,(R (R u116 Z2698 116) u124 124),Z288⟩,⟨(R (R (R Z617 u74 74) u80 80) u108 108),(R u101 Z1891 101),(R u57 Z3117 57),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨Z972,(R u57 Z2076 57),Z3509,Z972⟩,⟨(R u57 Z1242 57),Z2387,Z3786,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z1339 u74 74) u122 122),Z2429,Z3868⟩,⟨(R Z403 u80 80),(R u32 (R u16 Z1609 16) 32),Z2811,(R Z403 u80 80)⟩,⟨(R u79 Z764 79),Z1957,(R Z3207 u122 122),(R u79 Z764 79)⟩,⟨(R u85 Z1066 85),(R (R Z2219 u108 108) u123 123),Z3591,(R u85 Z1066 85)⟩⟩,⟨⟨Z156,(R (R Z1442 u96 96) u124 124),(R (R Z2562 u52 52) u58 58),Z3909⟩,⟨Z528,(R Z1761 u97 97),(R Z2856 u117 117),Z528⟩,⟨Z894,(R u101 Z2000 101),Z3293,Z894⟩,⟨(R u21 Z1131 21),Z2332,Z3663,(R u21 Z1131 21)⟩⟩,⟨⟨Z185,Z1507,(R u116 Z2674 116),(R (R Z4145 u60 60) u124 124)⟩,⟨(R u79 Z557 79),(R Z1814 u97 97),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u79 Z557 79)⟩,⟨(R Z932 u81 81),Z2048,Z3337,(R Z932 u81 81)⟩,⟨(R u32 Z1199 32),(R u106 Z2366 106),Z3742,(R u32 Z1199 32)⟩⟩,⟨⟨Z293,(R Z1550 u96 96),Z2765,Z293⟩,⟨(R u79 Z647 79),(R u37 Z1906 37),(R u121 Z3138 121),(R u79 Z647 79)⟩,⟨Z982,(R u121 (R u106 Z2100 106) 121),Z3515,Z982⟩,⟨(R u121 Z1265 121),Z2409,Z3792,(R u121 Z1265 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1288,(R u79 Z2415 79),Z3826⟩,⟨(R u79 Z334 79),(R u32 Z1560 32),(R Z2776 u53 53),(R u79 Z334 79)⟩,⟨(R u16 Z684 16),Z1931,Z3158,(R u16 Z684 16)⟩,⟨(R (R Z1011 u28 28) u52 52),(R (R (R u106 (R Z2167 u74 74) 106) u108 108) u122 122),Z3546,(R (R Z1011 u28 28) u52 52)⟩⟩,⟨⟨(R u1 Z99 1),(R (R Z1365 u28 28) u59 59),Z2475,Z3877⟩,⟨(R u65 Z450 65),Z1724,(R Z2829 u53 53),(R u65 Z450 65)⟩,⟨(R (R u79 Z772 79) u80 80),(R u37 Z1974 37),(R (R Z3233 u59 59) u64 64),(R (R u79 Z772 79) u80 80)⟩,⟨(R u85 Z1104 85),(R u37 Z2278 37),Z3616,(R u85 Z1104 85)⟩⟩,⟨⟨Z172,(R u85 Z1475 85),(R u116 Z2583 116),Z3944⟩,⟨Z542,Z1782,(R (R Z2884 u52 52) u64 64),Z542⟩,⟨(R Z906 u17 17),Z2025,(R (R Z3316 u96 96) u124 124),(R Z906 u17 17)⟩,⟨(R u85 Z1167 85),(R Z2350 u42 42),Z3677,(R u85 Z1167 85)⟩⟩,⟨⟨Z192,(R u32 Z1516 32),(R u116 Z2683 116),Z192⟩,⟨(R u16 Z576 16),(R (R Z1842 u44 44) u52 52),(R u121 Z2943 121),(R u16 Z576 16)⟩,⟨Z946,Z2053,Z3433,Z946⟩,⟨Z1214,Z2371,Z3762,Z1214⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1311 u28 28) u58 58),Z2420,Z3830⟩,⟨(R u79 Z346 79),Z1592,Z2796,(R u79 Z346 79)⟩,⟨(R (R Z719 u74 74) u80 80),(R u101 Z1935 101),(R (R Z3181 u58 58) u64 64),(R (R Z719 u74 74) u80 80)⟩,⟨(R u116 Z1033 116),Z2181,Z3570,(R u116 Z1033 116)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1391 u123 123),(R Z2485 u80 80),Z3881⟩,⟨Z471,(R u106 Z1749 106),Z2840,Z471⟩,⟨(R u32 (R u16 Z789 16) 32),(R u101 Z1987 101),Z3251,(R u32 (R u16 Z789 16) 32)⟩,⟨(R u85 Z1109 85),(R u101 Z2310 101),Z3641,(R u85 Z1109 85)⟩⟩,⟨⟨Z176,(R u85 Z1488 85),(R (R Z2615 u52 52) u59 59),(R (R Z4031 u60 60) u124 124)⟩,⟨Z546,Z1798,(R u116 Z2903 116),Z546⟩,⟨Z923,Z2033,Z3321,Z923⟩,⟨(R u85 Z1171 85),(R Z2355 u42 42),Z3716,(R u85 Z1171 85)⟩⟩,⟨⟨Z285,Z1533,(R u116 Z2692 116),Z285⟩,⟨(R (R (R Z614 u74 74) u80 80) u108 108),(R u37 Z1875 37),(R u57 Z3106 57),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨Z967,Z2058,Z3495,Z967⟩,⟨Z1227,Z2375,Z3778,Z1227⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1336 u122 122),(R u79 Z2426 79),Z3854⟩,⟨(R Z400 u80 80),(R u79 Z1598 79),(R Z2802 u117 117),(R Z400 u80 80)⟩,⟨(R u79 Z761 79),(R u101 Z1939 101),Z3204,(R u79 Z761 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R Z2194 u44 44) u59 59),Z3577,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z130 65),Z1423,(R u121 Z2516 121),Z3885⟩,⟨Z516,(R u106 Z1755 106),Z2851,Z516⟩,⟨(R u32 (R u16 Z796 16) 32),(R u101 Z1997 101),(R Z3262 u123 123),(R u32 (R u16 Z796 16) 32)⟩,⟨Z1128,(R u101 Z2322 101),Z3656,Z1128⟩⟩,⟨⟨Z181,Z1500,(R u116 Z2627 116),(R (R Z4111 u60 60) u124 124)⟩,⟨Z554,Z1810,(R u57 Z2926 57),Z554⟩,⟨Z927,Z2045,Z3328,Z927⟩,⟨(R u32 Z1191 32),(R u106 Z2361 106),Z3722,(R u32 Z1191 32)⟩⟩,⟨⟨Z289,Z1545,(R (R u116 Z2699 116) u124 124),Z289⟩,⟨Z618,(R u101 Z1895 101),(R u57 Z3118 57),Z618⟩,⟨Z979,(R u57 Z2080 57),Z3510,Z979⟩,⟨(R u57 Z1245 57),Z2388,Z3787,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z1340 u74 74) u122 122),Z2435,Z3873⟩,⟨(R Z404 u80 80),(R u32 (R u16 Z1614 16) 32),Z2814,(R Z404 u80 80)⟩,⟨(R u79 Z765 79),Z1958,(R Z3209 u122 122),(R u79 Z765 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R Z2220 u108 108) u123 123),Z3596,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨Z157,(R (R Z1443 u96 96) u124 124),(R (R Z2563 u52 52) u58 58),(R (R Z3915 u60 60) u124 124)⟩,⟨Z532,Z1765,Z2859,Z532⟩,⟨Z897,Z2009,Z3298,Z897⟩,⟨(R u21 Z1133 21),Z2339,Z3665,(R u21 Z1133 21)⟩⟩,⟨⟨Z186,(R u32 Z1511 32),(R u116 Z2676 116),(R (R Z4151 u60 60) u124 124)⟩,⟨Z558,(R Z1815 u97 97),(R u121 Z2939 121),Z558⟩,⟨Z936,Z2049,Z3339,Z936⟩,⟨(R u32 Z1200 32),(R u106 Z2367 106),Z3743,(R u32 Z1200 32)⟩⟩,⟨⟨(R Z296 u69 69),Z1553,Z2766,(R Z296 u69 69)⟩,⟨(R u79 Z648 79),(R u37 Z1907 37),(R u121 Z3143 121),(R u79 Z648 79)⟩,⟨(R Z985 u81 81),(R u121 Z2102 121),Z3519,(R Z985 u81 81)⟩,⟨(R u121 Z1268 121),Z2411,Z3816,(R u121 Z1268 121)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
