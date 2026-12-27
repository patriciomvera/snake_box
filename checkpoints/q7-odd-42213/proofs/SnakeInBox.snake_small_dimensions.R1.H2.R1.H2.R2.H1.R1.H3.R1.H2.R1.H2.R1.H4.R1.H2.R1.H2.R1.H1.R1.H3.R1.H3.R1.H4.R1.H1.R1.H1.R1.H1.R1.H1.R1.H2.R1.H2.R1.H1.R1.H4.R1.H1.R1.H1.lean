import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s2739457 : Store4 := (node (node (node (node (node (lf 57349) (lf 1499191) (lf 9445746397716005126304) (lf 3211601)) (node (lf 1543675923) (lf 55530236715013) (lf 68726792429645) (lf 136354877866086)) (node (lf 810742502202318980) (lf 7449747535) (lf 2056439) (lf 810742502202318980)) (node (lf 7449485359) (lf 14430036119) (lf 140203773386943) (lf 7449485359))) (node (node (lf 11074084997) (lf 9076653869361651925142) (lf 1044961022799544484) (lf 131951059927056)) (node (lf 47832446984199) (lf 47834057990151) (lf 1957999) (lf 47832446984199)) (node (lf 127004935774343) (lf 1712209) (lf 17114783927) (lf 127004935774343)) (node (lf 62125695688745) (lf 16846119067) (lf 1157564758855909600) (lf 62125695688745))) (node (node (lf 13355786375) (lf 16845889723) (lf 9076870068535266394278) (lf 109962437656616)) (node (lf 50579279872012) (lf 43985364631620) (lf 132507191861423) (lf 50579279872012)) (node (lf 101716168319113) (lf 114912858284177) (lf 17114816731) (lf 101716168319113)) (node (lf 797232803100295312) (lf 1135030266232520908) (lf 3326231) (lf 797232803100295312))) (node (node (lf 110512261111941) (lf 12819325111) (lf 132506789388457) (lf 117661166649416)) (node (lf 29139809902597) (lf 7315529805) (lf 141303419363565) (lf 29139809902597)) (node (lf 1417261) (lf 1810643) (lf 1153060609606910172) (lf 1417261)) (node (lf 3557179428) (lf 17114603743) (lf 3277119) (lf 3557179428)))) (node (node (node (lf 1204357) (lf 34088551858214) (lf 15436906723) (lf 3318163)) (node (lf 14161191059) (lf 15369576645) (lf 13429788191944442740780) (lf 139654620758136)) (node (lf 30239321546759) (lf 7449862223) (lf 2056419) (lf 30239321546759)) (node (lf 11879702695) (lf 1843415) (lf 9445881521099197104318) (lf 11879702695))) (node (node (lf 11074183301) (lf 101717107974313) (lf 61029808365607) (lf 1490998)) (node (lf 118209782145171) (lf 127007486189767) (lf 69826572574799) (lf 118209782145171)) (node (lf 819750800968704134) (lf 53331750395977) (lf 2039929) (lf 819750800968704134)) (node (lf 3288702993) (lf 6510321755) (lf 3195139) (lf 3288702993))) (node (node (lf 13355901063) (lf 139100905971885) (lf 9076870067985174806694) (lf 131952670539816)) (node (lf 999903581619568782) (lf 13490512069) (lf 140203773255855) (lf 999903581619568782)) (node (lf 6789194545579406164104) (lf 132506252353741) (lf 2072701) (lf 6789194545579406164104)) (node (lf 1466419) (lf 53332690001999) (lf 3227943) (lf 1466419))) (node (node (lf 9731956871) (lf 140200551833775) (lf 132506789159081) (lf 123159664394326)) (node (lf 55528894341157) (lf 3984911095072614285324) (lf 9445818464107210014896) (lf 55528894341157)) (node (lf 7315234829) (lf 1810581) (lf 1153060608667254972) (lf 7315234829)) (node (lf 101716973740197) (lf 14967038159) (lf 3342661) (lf 101716973740197)))) (node (node (node (lf 1409359877) (lf 279253416822489110) (lf 59380406698020) (lf 3211631)) (node (lf 1220629) (lf 1026932878649892996) (lf 139104396091597) (lf 1220629)) (node (lf 56628540137479) (lf 14966989007) (lf 1859763) (lf 56628540137479)) (node (lf 12819226791) (lf 2040033) (lf 141304359002353) (lf 12819226791))) (node (node (lf 1543577607) (lf 101717040857256) (lf 56631426072614) (lf 1867876)) (node (lf 118209782145159) (lf 118211393151111) (lf 13503521126143398363182) (lf 118209782145159)) (node (lf 26940786663433) (lf 53331750395921) (lf 8523849851) (lf 26940786663433)) (node (lf 62125695639569) (lf 8389402717) (lf 3293443) (lf 62125695639569))) (node (node (lf 40134925950983) (lf 4228341815) (lf 128108608659625) (lf 126455917625396)) (node (lf 270353) (lf 181425459019852) (lf 1974385) (lf 270353)) (node (lf 8560118009301034123400) (lf 8855378520966094717072) (lf 8389492828) (lf 8560118009301034123400)) (node (lf 3959873587) (lf 69825364418639) (lf 3195179) (lf 3959873587))) (node (node (lf 13892706439) (lf 507952) (lf 9150666052578913616040) (lf 138552827412566)) (node (lf 99517413531813) (lf 15906480325) (lf 9445818463007429755056) (lf 99517413531813)) (node (lf 12684992677) (lf 52232641470535) (lf 69827176546398) (lf 12684992677)) (node (lf 103916265447573) (lf 53332690051105) (lf 3342663) (lf 103916265447573)))) (node (node (node (lf 4630683653) (lf 105015642841255) (lf 128108474179749) (lf 3252619)) (node (lf 12147925125) (lf 56630687899719) (lf 139104127590573) (lf 12147925125)) (node (lf 100617059377319) (lf 13893165199) (lf 16712130791) (lf 100617059377319)) (node (lf 16040452239) (lf 4501428942933745877018) (lf 141304224751857) (lf 16040452239))) (node (node (lf 4764917767) (lf 549473243359494170) (lf 128108608413863) (lf 2064508)) (node (lf 2214813717) (lf 1035941177416278150) (lf 132507192058063) (lf 2214813717)) (node (lf 26391030824968) (lf 101553310987325458780586000) (lf 8523833403) (lf 26391030824968)) (node (lf 132503030849681) (lf 16980353243) (lf 3211529) (lf 132503030849681))) (node (node (lf 9740205138888510980100) (lf 8523341871) (lf 136904835915945) (lf 123157516910646)) (node (lf 15100813457) (lf 14631420108) (lf 62129789829200) (lf 15100813457)) (node (lf 1433773) (lf 1761491) (lf 139105067180221) (lf 1433773)) (node (lf 12148170899) (lf 140202833862875) (lf 3326251) (lf 12148170899))) (node (node (lf 7674638256168252850316) (lf 393248) (lf 62129722662957) (lf 131956428636256)) (node (lf 125906229469349) (lf 8707854109071898083468) (lf 811091) (lf 125906229469349)) (node (lf 15906349229) (lf 51682885648454) (lf 141304358985919) (lf 15906349229)) (node (lf 846777897163571348) (lf 53332488618016) (lf 3260747) (lf 846777897163571348))))) (node (node (node (node (lf 155655) (lf 34638307680295) (lf 1859683) (lf 3277149)) (node (lf 1812127763) (lf 1459208065542299652) (lf 68726792429613) (lf 139653412798566)) (node (lf 1026915284316102788) (lf 6375989319) (lf 2023651) (lf 1026915284316102788)) (node (lf 4228243495) (lf 118211661586583) (lf 9445881521099734106334) (lf 4228243495))) (node (node (lf 13221568645) (lf 9076626847213796245654) (lf 1062975421309026468) (lf 139647641436176)) (node (lf 1252030384766599174) (lf 56630687883271) (lf 69826572574823) (lf 1252030384766599174)) (node (lf 127005875364007) (lf 53331750412361) (lf 16577781975) (lf 127005875364007)) (node (lf 7583703087) (lf 9224371956933029675162) (lf 1157563659344281824) (lf 7583703087))) (node (node (lf 11208351879) (lf 12550824091) (lf 8781695141208057757862) (lf 117659019165736)) (node (lf 10805764239) (lf 40136872591368) (lf 140203773452495) (lf 10805764239)) (node (lf 128105521160357) (lf 132506252353743) (lf 17114816699) (lf 128105521160357)) (node (lf 1080961229026328744) (lf 1826911) (lf 3227941) (lf 1080961229026328744))) (node (node (lf 110512261177481) (lf 140200551866551) (lf 136904835899561) (lf 125357748158536)) (node (lf 55528894308389) (lf 6241755205) (lf 132507057856721) (lf 55528894308389)) (node (lf 3288703013) (lf 1728661) (lf 1153060609606910140) (lf 3288703013)) (node (lf 3557179412) (lf 140202699612375) (lf 3350935) (lf 3557179412)))) (node (node (node (lf 1204359) (lf 34088551858198) (lf 1876069) (lf 3178861)) (node (lf 14161207443) (lf 125907571875973) (lf 139104396091621) (lf 14161207443)) (node (lf 56628540153895) (lf 7449731087) (lf 2056403) (lf 56628540153895)) (node (lf 12819243183) (lf 1761481) (lf 9445881518900173848766) (lf 12819243183))) (node (node (lf 13221798021) (lf 136901614297269) (lf 61029808136231) (lf 1638472)) (node (lf 12282159239) (lf 113812943986823) (lf 69826572574767) (lf 12282159239)) (node (lf 1035923583082487942) (lf 62127843418185) (lf 17249018041) (lf 1035923583082487942)) (node (lf 7583703085) (lf 8389369947) (lf 3219847) (lf 7583703085))) (node (node (lf 13356032135) (lf 103916332548268) (lf 132506789404901) (lf 138549740404776)) (node (lf 999903581619536014) (lf 13490512009) (lf 1080995317645164718) (lf 999903581619536014)) (node (lf 8560118009301034123428) (lf 123709085556881) (lf 68727664902236) (lf 8560118009301034123428)) (node (lf 3691421747) (lf 69825498701911) (lf 3309863) (lf 3691421747))) (node (node (lf 11745239183) (lf 17114325175) (lf 8855486620552901755048) (lf 126458199326806)) (node (lf 55528894275589) (lf 14027432133) (lf 8892402629997261095088) (lf 55528894275589)) (node (lf 11879686309) (lf 1613973) (lf 2089087) (lf 11879686309)) (node (lf 103915996995749) (lf 17114587351) (lf 3162439) (lf 103915996995749)))) (node (node (node (lf 2483101701) (lf 105015777091751) (lf 55531914428452) (lf 3244399)) (node (lf 3556941843) (lf 1630279) (lf 139104396091565) (lf 3556941843)) (node (lf 10846928735012546469894) (lf 16040730831) (lf 1728691) (lf 10846928735012546469894)) (node (lf 11745419407) (lf 2040009) (lf 141304359002337) (lf 11745419407))) (node (node (lf 2617319431) (lf 136351858475188) (lf 60480052314150) (lf 1884262)) (node (lf 1269787) (lf 127007486173319) (lf 13503584177088541343790) (lf 1269787)) (node (lf 26391030841380) (lf 62128917192777) (lf 8389615707) (lf 26391030841380)) (node (lf 7583703057) (lf 8389369933) (lf 3326211) (lf 7583703057))) (node (node (lf 40134925950981) (lf 8523341883) (lf 136905372803303) (lf 131953475846196)) (node (lf 6509830161) (lf 1695949) (lf 62129856946257) (lf 6509830161)) (node (lf 8560118009301034107016) (lf 1728595) (lf 141304224768237) (lf 8560118009301034107016)) (node (lf 3691405331) (lf 12913153249393756520526) (lf 3244331) (lf 3691405331))) (node (node (lf 13892968591) (lf 507936) (lf 1941613) (lf 139652339056726)) (node (lf 95119098552453) (lf 13758931085) (lf 1007715) (lf 95119098552453)) (node (lf 11611185293) (lf 52232641470487) (lf 69827176546366) (lf 11611185293)) (node (lf 101716973625493) (lf 53332622934096) (lf 3162443) (lf 101716973625493)))) (node (node (node (lf 4630814725) (lf 105015642742935) (lf 130307497435301) (lf 3187075)) (node (lf 98966046916740) (lf 47833655336967) (lf 130307497500845) (lf 98966046916740)) (node (lf 127005338443943) (lf 16040845519) (lf 16712130743) (lf 127005338443943)) (node (lf 8781505959783715618958) (lf 14967087323) (lf 141304224686305) (lf 8781505959783715618958))) (node (node (lf 4765048839) (lf 12819341499) (lf 127008828350631) (lf 2080894)) (node (lf 6241394715) (lf 1035945575865442438) (lf 132507192058031) (lf 6241394715)) (node (lf 101716168335525) (lf 101553901283135817486237712) (lf 17114833147) (lf 101716168335525)) (node (lf 97318390276241) (lf 15101305037) (lf 3326217) (lf 97318390276241))) (node (node (lf 92918464454791) (lf 69823216705591) (lf 128108608430249) (lf 136351656640566)) (node (lf 1351717) (lf 1679437) (lf 62129789829168) (lf 1351717)) (node (lf 1532077) (lf 1794259) (lf 141304224653533) (lf 1532077)) (node (lf 12550856883) (lf 15101321435) (lf 3178801) (lf 12550856883))) (node (node (lf 7674638256168252850312) (lf 1613893) (lf 68727060930637) (lf 136354475212896)) (node (lf 125905424130181) (lf 1695823) (lf 811059) (lf 125905424130181)) (node (lf 1433647) (lf 51682885648406) (lf 141304358887615) (lf 1433647)) (node (lf 828761849185206420) (lf 15101304993) (lf 3293515) (lf 828761849185206420))))) (node (node (node (node (lf 141838207991812) (lf 30239992635415) (lf 6913040483) (lf 3211615)) (node (lf 3422740499) (lf 1459221259950268420) (lf 13429734148748914294828) (lf 136355548954736)) (node (lf 1368103) (lf 7449731143) (lf 2023635) (lf 1368103)) (node (lf 7449468967) (lf 122609976533143) (lf 9445881521099734106302) (lf 7449468967))) (node (node (lf 11074117765) (lf 9076653869361651826838) (lf 1062977070777794724) (lf 1376296)) (node (lf 1252047976952643590) (lf 12027736546106405347334) (lf 62129856897103) (lf 1252047976952643590)) (node (lf 127005338427527) (lf 62127843434569) (lf 16577781943) (lf 127005338427527)) (node (lf 3288703017) (lf 1810525) (lf 3162371) (lf 3288703017))) (node (node (lf 13355835527) (lf 16845856923) (lf 9076843046387410583718) (lf 123156577386536)) (node (lf 14966513807) (lf 43985364631560) (lf 140203773452463) (lf 14966513807)) (node (lf 128105521225897) (lf 123709085573265) (lf 16846119099) (lf 128105521225897)) (node (lf 1080961229026295952) (lf 53332690034775) (lf 3309861) (lf 1080961229026295952))) (node (node (lf 900812293645844612) (lf 17114325179) (lf 128108474212521) (lf 131954818023496)) (node (lf 55528088969221) (lf 7315497029) (lf 132507057856689) (lf 55528088969221)) (node (lf 7315267629) (lf 14161584277) (lf 1153060609606779068) (lf 7315267629)) (node (lf 29140413874196) (lf 17114587355) (lf 3227973) (lf 29140413874196)))) (node (node (node (lf 9798992004) (lf 30239925518358) (lf 59930162274341) (lf 3309933)) (node (lf 14161240211) (lf 15369609413) (lf 132507057823949) (lf 14161240211)) (node (lf 56627600613383) (lf 4058707078566841466894) (lf 2056371) (lf 56627600613383)) (node (lf 11879702671) (lf 2040023) (lf 9408965512754617893054) (lf 11879702671))) (node (node (lf 7231862348606289805445) (lf 136901614297257) (lf 60480052543558) (lf 1753174)) (node (lf 14429642887) (lf 127007083520135) (lf 69826438291535) (lf 14429642887)) (node (lf 1384489) (lf 44535388905489) (lf 1153058410315186360) (lf 1384489)) (node (lf 3288670225) (lf 68725987057741) (lf 3227907) (lf 3288670225))) (node (node (lf 1122313) (lf 138551150198956) (lf 136904835916005) (lf 139649252048936)) (node (lf 999903581216882830) (lf 8560226109437932765320) (lf 1144046262788145326) (lf 999903581216882830)) (node (lf 8560081976655523119240) (lf 132505178546321) (lf 8389607532) (lf 8560081976655523119240)) (node (lf 3959857203) (lf 69825498701903) (lf 3326247) (lf 3959857203))) (node (node (lf 13892722831) (lf 17114325167) (lf 9150634525732254580904) (lf 131955757547606)) (node (lf 10773132750418941878276) (lf 15906513101) (lf 9445818464107209818288) (lf 10773132750418941878276)) (node (lf 12685025453) (lf 120960373522580) (lf 69827243663455) (lf 12685025453)) (node (lf 103915996995733) (lf 17114587343) (lf 3211591) (lf 103915996995733)))) (node (node (node (lf 4630585349) (lf 105015777091735) (lf 59380406452260) (lf 3285391)) (node (lf 3556941829) (lf 47834058006599) (lf 132507057627309) (lf 3556941829)) (node (lf 10847144907794660253702) (lf 14966972615) (lf 1126035161941164210) (lf 10847144907794660253702)) (node (lf 16040452263) (lf 136354475983048) (lf 141304358969585) (lf 16040452263))) (node (node (lf 4764803079) (lf 136351858475176) (lf 131407277777095) (lf 1966192)) (node (lf 14698373275) (lf 127008023044231) (lf 13503584176538181550126) (lf 14698373275)) (node (lf 22542538801160) (lf 62127843385361) (lf 8389615675) (lf 22542538801160)) (node (lf 91882494582086001678942224) (lf 12839492374438441861196) (lf 3350935) (lf 91882494582086001678942224))) (node (node (lf 40134926016521) (lf 4228309039) (lf 132506789404873) (lf 139650057355316)) (node (lf 794657) (lf 1794253) (lf 62129856946225) (lf 794657)) (node (lf 483373) (lf 6107619411) (lf 141304224768189) (lf 483373)) (node (lf 12282405043) (lf 12913288357932669026382) (lf 3260715) (lf 12282405043))) (node (node (lf 44532435656713) (lf 4161142816) (lf 68727060930661) (lf 125359358771296)) (node (lf 125905692598437) (lf 15906611405) (lf 1007699) (lf 125905692598437)) (node (lf 15906218149) (lf 47834326425623) (lf 69827176415294) (lf 15906218149)) (node (lf 103915996881045) (lf 53332622934048) (lf 3195211) (lf 103915996881045)))) (node (node (node (lf 9463472261) (lf 7010591510958326464662) (lf 1062977070778040516) (lf 3219847)) (node (lf 1237015) (lf 56629748359175) (lf 1080994217999302828) (lf 1237015)) (node (lf 100616656707719) (lf 16040714383) (lf 17114783975) (lf 100616656707719)) (node (lf 1450033) (lf 14832853203) (lf 1157564759124410592) (lf 1450033))) (node (node (lf 10134560903) (lf 12685107355) (lf 131407143297191) (lf 98967321215016)) (node (lf 2214764557) (lf 1646665) (lf 140203907735759) (lf 2214764557)) (node (lf 92919941079177) (lf 101553901350691461298487312) (lf 16980599003) (lf 92919941079177)) (node (lf 132503030833321) (lf 16980386013) (lf 3211543) (lf 132503030833321))) (node (node (lf 110512261111943) (lf 69823216672815) (lf 136905372803301) (lf 138550679928886)) (node (lf 29140078370853) (lf 5436448837) (lf 62129789599792) (lf 29140078370853)) (node (lf 1532079) (lf 1728659) (lf 141304224653501) (lf 1532079)) (node (lf 12282388627) (lf 140202833862863) (lf 3244337) (lf 12282388627))) (node (node (lf 7674638256168252833928) (lf 55530505183301) (lf 68727060930605) (lf 139653010145376)) (node (lf 125906229502117) (lf 5436465223) (lf 679987) (lf 125906229502117)) (node (lf 3288719399) (lf 47834259308566) (lf 140204578824415) (lf 3288719399)) (node (lf 846776247694688404) (lf 17248821457) (lf 3342667) (lf 846776247694688404))))) (node (node (node (node (lf 1106053) (lf 34638307581975) (lf 15504023779) (lf 3293535)) (node (lf 10134659219) (lf 125907840344261) (lf 13429788193594314162220) (lf 138554572243056)) (node (lf 56628003282983) (lf 5302181903) (lf 2023603) (lf 56628003282983)) (node (lf 7449600047) (lf 9076798001593970114710) (lf 9445881521099733975230) (lf 7449600047))) (node (node (lf 13221601413) (lf 9076653868811560468630) (lf 1892455) (lf 1474612)) (node (lf 12282159251) (lf 12027736550504854511622) (lf 62129856897071) (lf 12282159251)) (node (lf 127005875298439) (lf 62128917192783) (lf 16577650871) (lf 127005875298439)) (node (lf 62125695672361) (lf 68725987057755) (lf 3187075) (lf 62125695672361))) (node (node (lf 11208417415) (lf 139100906021045) (lf 9076870068535266164902) (lf 125355600674856)) (node (lf 999887088542466190) (lf 43985364615176) (lf 131407143362735) (lf 999887088542466190)) (node (lf 128105521160329) (lf 132505178595473) (lf 1144052860663316666) (lf 128105521160329)) (node (lf 1080961228892078224) (lf 69825498701915) (lf 3211559) (lf 1080961228892078224))) (node (node (lf 112161729912964) (lf 12819292335) (lf 136905372803241) (lf 139651399532616)) (node (lf 29140078338053) (lf 7315628109) (lf 9445818464107210014928) (lf 29140078338053)) (node (lf 7315234853) (lf 1810629) (lf 1139548160517701820) (lf 7315234853)) (node (lf 3557064724) (lf 140202699579599) (lf 3293509) (lf 3557064724)))) (node (node (node (lf 1089541) (lf 34088551759894) (lf 59380406698052) (lf 3342701)) (node (lf 7748434236364146507923) (lf 15369543813) (lf 132507057823917) (lf 7748434236364146507923)) (node (lf 56628540203047) (lf 14027448519) (lf 1859795) (lf 56628540203047)) (node (lf 16040468655) (lf 1843401) (lf 141304359002361) (lf 16040468655))) (node (node (lf 1105927) (lf 136901614280873) (lf 60480052543526) (lf 1835104)) (node (lf 14429905047) (lf 127008023109831) (lf 69826438291503) (lf 14429905047)) (node (lf 26940786663461) (lf 62128917192781) (lf 2056315) (lf 26940786663461)) (node (lf 7583703081) (lf 6510321741) (lf 3252619) (lf 7583703081))) (node (node (lf 40133315338247) (lf 1564735) (lf 128108608659657) (lf 100067638165556)) (node (lf 1318945) (lf 647245) (lf 1144045712428351662) (lf 1318945)) (node (lf 8560118005452542083208) (lf 132506252353681) (lf 8389607516) (lf 8560118005452542083208)) (node (lf 3557187603) (lf 69825364451415) (lf 3162411) (lf 3557187603))) (node (node (lf 11745222791) (lf 4228259873) (lf 9150666052579047833768) (lf 136353804124246)) (node (lf 10773348923201055662084) (lf 14832738501) (lf 9445818464106941382832) (lf 10773348923201055662084)) (node (lf 15906250925) (lf 1761367) (lf 69826438225983) (lf 15906250925)) (node (lf 103916265447589) (lf 1843297) (lf 3293511) (lf 103916265447589)))) (node (node (node (lf 2483200005) (lf 101717107859607) (lf 130307766132901) (lf 3342703)) (node (lf 12147925139) (lf 56630151028807) (lf 139104127590605) (lf 12147925139)) (node (lf 10847144912193109417990) (lf 16040714439) (lf 17114800375) (lf 10847144912193109417990)) (node (lf 16040583343) (lf 6376104027) (lf 141304358904033) (lf 16040583343))) (node (node (lf 2617434119) (lf 136351858458792) (lf 131407277777063) (lf 2031736)) (node (lf 119859250946194) (lf 963883583378350214) (lf 140203907735783) (lf 119859250946194)) (node (lf 26391030841352) (lf 62128917192721) (lf 8523833435) (lf 26391030841352)) (node (lf 132503030849705) (lf 15101305051) (lf 3178761) (lf 132503030849705))) (node (node (lf 9740061023700435124228) (lf 8523341879) (lf 132506789404841) (lf 117659958689846)) (node (lf 6509830161) (lf 1794255) (lf 62129856716849) (lf 6509830161)) (node (lf 163831125229612) (lf 5839151123) (lf 139105067180253) (lf 163831125229612)) (node (lf 12550840499) (lf 12913288357382577635406) (lf 3309867) (lf 12550840499))) (node (node (lf 7674566190327676371080) (lf 4161142816) (lf 62129722662989) (lf 126458870415456)) (node (lf 99517145063557) (lf 15906480269) (lf 1007667) (lf 99517145063557)) (node (lf 12684992653) (lf 52232641372183) (lf 69826371108926) (lf 12684992653)) (node (lf 846777897163571364) (lf 53332622835744) (lf 3244363) (lf 846777897163571364)))) (node (node (node (lf 10000343173) (lf 9076653869361651925158) (lf 1062977070778040484) (lf 1179664)) (node (lf 47832446984211) (lf 56630687948871) (lf 1135039063399170220) (lf 47832446984211)) (node (lf 127005875314855) (lf 8781650092566125265038) (lf 17114783959) (lf 127005875314855)) (node (lf 3288719401) (lf 16846135515) (lf 1157564759124345056) (lf 3288719401))) (node (node (lf 11208302727) (lf 16845873339) (lf 9076870068535266394310) (lf 100066832859176)) (node (lf 6241394709) (lf 44535120453641) (lf 140203907735727) (lf 6241394709)) (node (lf 101716705222821) (lf 132505178595529) (lf 16980598971) (lf 101716705222821)) (node (lf 132503030833297) (lf 16980353229) (lf 3227927) (lf 132503030833297))) (node (node (lf 92918464454789) (lf 11732696719070832541742) (lf 132506789388489) (lf 139650191573046)) (node (lf 55528357437477) (lf 6241787981) (lf 62129655382064) (lf 55528357437477)) (node (lf 12483674284) (lf 14698602707) (lf 141304224522429) (lf 12483674284)) (node (lf 1482805) (lf 15101321423) (lf 3326257) (lf 1482805))) (node (node (lf 1204243) (lf 42336097181701) (lf 62129722466349) (lf 131956697071716)) (node (lf 125906229436549) (lf 6376005711) (lf 67076786634802) (lf 125906229436549)) (node (lf 4228259887) (lf 51682885550102) (lf 140204578824383) (lf 4228259887)) (node (lf 846777897163456660) (lf 17248821409) (lf 3178833) (lf 846777897163456660))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xde2345c29906f1 0x12346c29f0792 0x892347c09f0142 0x88210ec21d0a0e) (w 0x14c42ba422583aa 0x1a4e27a85748d23 0x110234ac29906fd 0x15ca34bc5070a22)) (q (w 0x3c424e46998946 0xd9417881fd01f2 0x13dc105469b8a26 0x1a7e27e837a8d3b) (w 0x1582350c1cb0415 0x5040fc46a38a76 0x76c05b46a583fa 0x163c35146a783ba))) (q (q (w 0x1aae28085608d53 0x18aa356c4050859 0x1ac631b86af8726 0x192c323848b0d45) (w 0x17d2359c6490c9a 0x14ec2b246b58c3a 0x14ec12485648d6f 0x9b40af46b98b26)) (q (w 0x1af6135821c8d77 0x18ec290826b0441 0x13d42b846bf8c52 0x158a361c3790d83) (w 0x95c2ba46c58a76 0x1b262c986b68d8f 0x15a2365c5bd0145 0x18242fd46cd8916)))) (q (q (q (w 0x1b3e0ab82d10bae 0x32368c4bf02bd 0xc2c36146d3812e 0x16d42ec4307860e) (w 0x1484110430b82ae 0x1b0e27d84128bb3 0x17022dfc6190b7d 0xf2c1fb45c18b6a)) (q (w 0x47c29284468dab 0x1b6608c821c8daf 0x14b2131c26302bd 0x15d236dc5170b1e) (w 0x144c11146dd8a6e 0x175c0ab46df8a0a 0x1b8625185768baf 0x78a371c5270445))) (q (q (w 0xec42a746e58396 0x1ba604c86d28dcf 0x9e2375c4750aa1 0x14c42a746ed819e) (w 0x189c11586288ddf 0x1bce12b82088de3 0x9e237ac0e303c1 0x108237bc1b301ae)) (q (w 0x151428a46f98512 0x1bf627b854e8df7 0xde237fc24f0411 0xccc1fb47018796) (w 0x354382c3cb0e07 0xb4435a86108e0f 0xb02385c4b10e13 0x13dc363470d84f6))))) (q (q (q (q (w 0x1c461e586f30e1f 0x674389c6ed0195 0x6bc389471589de 0x84c31287150c6a) (w 0x1c443148217045a 0x72c1044713820a 0x4a411786270e2b 0x93c10981910c52)) (q (w 0x1464389863b0b16 0x14ec2c14213820a 0x32c06783f68e27 0x84e29582128e2f) (w 0x16b2295c0550c3d 0x142e987198c32 0x10840ba849e8e37 0x151c28a471d883a))) (q (q (w 0x1c86124815e8e3f 0x7fc289855f06d9 0x1c44314455f83f6 0x4ca391c105023e) (w 0xa4080472581c6 0x107421084990e4f 0x1ba431387250c62 0x11cc26f47298c4a)) (q (w 0x157c313472b883a 0x4cc31880db01c6 0x91c390455f8e56 0x414394855e8e43) (w 0x167c21d84390096 0x6bc1f784d10ad6 0xccc391870d0c4a 0xc3c18a82130a5a)))) (q (q (q (w 0xe4c31582b70632 0x1464149804b087a 0x157e1c6862d0872 0x322391c2930581) (w 0xe641fa80b3019e 0x17d416883a706aa 0x96425886110b56 0xf2c3488571049e)) (q (w 0x1c642fb40b38a62 0x2ce19480b28e33 0x12c2391c62d0e46 0x14c4348857104b2) (w 0x88435380cc8e53 0x864130871e8d4f 0x27434786290d4e 0x2ce05986388d4f))) (q (q (w 0x1ca238fc0150589 0x1a9c2d485ab0c22 0xdfc31c856b06a6 0x1c8c059871f06f2) (w 0x18e431683cb0526 0x16ae1d683f28167 0xbec16b80b30c55 0x12c15b83150632)) (q (w 0x109c2af86350b32 0xc3c18a82130a5a 0xe3431682b70632 0x12c21e843b0726) (w 0x1632059c4390a32 0x18a435f826b0a1a 0x157e04e863b0d1e 0x77428a85790441)))))) (q (q (q (q (q (w 0x18a437f87168d1f 0x157c007800d0d1e 0xb442fb85af0b5a 0x18ec04e83730b56) (w 0x16ae1aa84fd06a6 0x4142c6824f0421 0xec41fc46a78c52 0x15e406580cf0d7f)) (q (w 0x13f41a9868f0d4e 0x15e405b80cc8d1f 0x84431440cd8a86 0x163428a824f0432) (w 0xd4c082868f019a 0x41410640cd89fa 0x866147871c8423 0x322bcc47509bd))) (q (q (w 0x18c410c868f814e 0x47c31281af0af2 0x16ac06682110c52 0x10e4025810509fa) (w 0x18ec316843b087a 0x33631a83330c72 0x1c7210cc1cb03c1 0x10ec21c82930e1a)) (q (w 0xb4221dc6350666 0xdf41e2855f0e32 0xb0413e828106f2 0x13cc208455f8666) (w 0x16ae0ea81fa8af3 0x18c2353c1af09bd 0x18d4066843b0abe 0x2cc31d858f0b2a)))) (q (q (q (w 0xc3c18a82130a5a 0xb4c16b82fb0632 0x18ac1c6862d056e 0x12c28c82930726) (w 0x1ea059c43d0872 0x125c20e40cd819e 0x10ee24b841e8427 0x16ca2afc0e30825)) (q (w 0x76404745b38b6a 0x9840b8815e811f 0x75411281fb03f2 0x1bfe0ed85148b6b) (w 0x1c5238bc1db02bd 0x125416c471984ae 0x1c7627784e9061e 0x1c7e277816f09cd))) (q (q (w 0x4da391c54302bd 0x11f42a64729835e 0x1cb626a854c8e57 0xfda397c1af04f1) (w 0x16b40024337866e 0xd7c37d45ad8b5e 0x16be185861686bf 0x1bee09187170441)) (q (w 0x145238bc1d503ed 0x57c37d81db0482 0x46c0af47318246 0x1cd612785728e67) (w 0x55a38dc71b02ad 0x13ec10445d38ba6 0x1ce6279840e8e6f 0x7e22fbc5f705a1))))) (q (q (q (q (w 0x84032473b8052 0x1cfe0b881f88e7b 0x8923a0c22b0e2d 0x126420f47438456) (w 0x1bcc27b85748e8b 0x169c2d280048e8f 0x169e04e837e8b4b 0x16123a4c3e50b19)) (q (w 0x94c2d7474b8a76 0x15c42ba81870962 0x1d3e14784208e9b 0x1d460bc823f0499) (w 0x4d23a9c26b0b19 0x6ec03e475581c6 0x1d6637e81e28eaf 0x169a3adc3cb07e5))) (q (q (w 0xe941fc475d8526 0x1d8627e87008ebf 0x14523b1c1c90441 0x16323b2c35d03ba) (w 0x90c28a476784ca 0x6b413c4243848a 0xb4435a8604848b 0x1d9a3b4c3d70d6b)) (q (w 0x13d41bc47678a86 0x1db61c8862e8ed7 0x8ac296476f8166 0x79427d84108ee3) (w 0x13bc17684e88ee7 0xdf427c842c8eeb 0x1de625185708eef 0x146422684070889)))) (q (q (q (w 0x1df6262815e8ef7 0x1cee0ea873b0e81 0x161a3bfc35b016d 0x1014217478187c2) (w 0x12402582228f07 0x1e1e18b84cc8f0b 0x1e2625684af0d9d 0x11023c5c4f90861)) (q (w 0x42c219478d880e 0x1e46279842c8f1f 0x15323c9c5310ae1 0x274111479588ea) (w 0x1e2c1be4797820a 0x1e6e1de85688f33 0x11123cec48b0ac5 0x128c3c9479f8082))) (q (q (w 0x1e8e28485848f43 0x11123d2c51103ed 0x16cc00247a78a3a 0x1ea6298854a8b67) (w 0x10ca3d5c055058d 0x9a413147ad8532 0x1ebe07f81fa84c7 0x16143d8c195043d)) (q (w 0x9a6290853b04d2 0x75411281910445 0x1ed629282248f67 0x87239fc73f03f5) (w 0x136a3dbc105049e 0x6b431047b98946 0xcd426f4621835e 0x1ef620284308f77))))))) (q (q (q (q (q (q (w 0x5ac0e147bf8532 0x16d63d985b48f83 0x1c823d9c06d063d 0x87a134c1d504d2) (w 0xcd430f4047808e 0x1234143841c8f87 0x1f1e203843e8f8b 0x1c8a3e4c5310ae5)) (q (w 0x1f2e2c58587097e 0x147425b87670d76 0x158428484228f9b 0x57c13285868f9f) (w 0x14042c547d18e46 0x5cc08145898b12 0x146c3a1458b804a 0x1dc628d87708e87))) (q (q (w 0x1cea3a8c5590ea1 0x149437d473b8456 0xc1e1e883068df7 0x12398c5250e61) (w 0x16a400245b18b62 0x16a62e78156800b 0x55a2e7c5d102ad 0x17cc16841578baa)) (q (w 0x17562fa82d08ba3 0xb422f9c5f905a1 0x17f416845f58bf6 0x17ae30d85ea85a3) (w 0x17422d4c61b0b51 0x187400245d18c36 0x173e30e85ce800b 0x170a2eac61d0ba9)))) (q (q (q (w 0x18642e445c38c32 0x179630c85e48b93 0x17ca0abc61502ad 0x18242f345f38c2a) (w 0x17be30485ee8bcf 0x16c22fcc6090c0d 0x18242fa45b18c12 0x17362f185cc8beb)) (q (w 0x177a2ddc5e30b75 0x1bec10e45df8bc6 0x17ee07187728bc7 0x17f607186c303c1) (w 0x181e0e781cd0e35 0x18260f381e301c2 0x47c30ac5250889 0x12341a484e68c33))) (q (q (w 0x18760bc85648c37 0x9340fc46fb893a 0x1dce28685430e7e 0x1b3a2ecc2630bb1) (w 0x1044209816505ca 0xd5c14d85ac8fa7 0x7ea3eac37b06fe 0x1f660ea87d781ee)) (q (w 0x1b7e36f811d0019 0xdb237dc6fb0ac1 0x13dc37a47db84f6 0x12842b947dd8f2a) (w 0x1f7e284852f0892 0xb1a3f0c02903ed 0x5d424e47e38666 0x41c086871a8fcb))))) (q (q (q (q (w 0x1fa629d85868fcf 0x1b723f5c4a109b5 0xcbc16846dd878e 0x14dc1cc47ed864e) (w 0x1fbe28685668733 0x12223f8c10b0f05 0x82a3f9c5f50c1a 0xf1c1fa47f583a6)) (q (w 0xf8e1f182d88fef 0x82a3fcc4a109b9 0x14fc2b247fb89fa 0x1fde1d487f68ffb) (w 0xa42179c2f300cd 0x10c23ffc2f10056 0xbd42b248018216 0x1014251842c9007))) (q (q (w 0x201e27b8208900b 0x1362084c1090419 0x14c43ca480988e6 0x20360e884fe9017) (w 0x10ba407c5350a9d 0x15ca408c4a7020e 0x8d2409c17f0302 0x20560ff81fd03aa)) (q (w 0x5942e8860b090d 0x5f44038812890f 0x17442ff460b82fe 0x1c4a19dc33b0ba3) (w 0x9ac3f445ff8b22 0x205e0ca8720900f 0x3240cc4fb0861 0x13aa40dc0b10152)))) (q (q (q (w 0xe4218481d88aa 0x20862028410903f 0x207a411c3090859 0x12dc277481f806e) (w 0x209e202840e904b 0x20a629380af044d 0x20ae0fe850d0ac9 0xa0a416c30b0c1d)) (q (w 0x14e42ba42838bce 0xb9c207482f84a6 0x20ce202881e9063 0x15c241ac35906d9) (w 0xf341fb88378602 0x20ee241854c9073 0x153241ec25304e5 0x5942a847398e72))) (q (q (w 0x21060938226907f 0x1052421c24f0ae9 0x184c258484581b6 0x211e29c85728c27) (w 0x1b12424c4bd0e25 0x1cd2425c2490926 0xabc18f47358942 0xfa403683470972)) (q (w 0x1ade2c886b6909b 0x213e2fa860d0909 0x175a428c6170961 0x1102429c19f034a) (w 0x212a42ac4bb0246 0x12042a8484b8b22 0x97e2f0825e90af 0xe1a2f0c5090b19)))))) (q (q (q (q (q (w 0x20bc367485986b2 0x1c3e387820a90b7 0x10c242ec3bf05b1 0x42c20287f1060a) (w 0x2186250857090bf 0x1a421e0c2d70781 0x1cec081486384ae 0x158a081c22b0e2e)) (q (w 0x1cee0af87210926 0xfd2432c3a507e9 0x142422048678762 0x114c2ca84b70b06) (w 0x160c284843e90d3 0x21a425b80b310d7 0x17d2434c59508a6 0x1bca1e3c3cd078e))) (q (q (w 0xc8c1fb486d89ee 0x21c62c786c490df 0x1c3a439c3c307ed 0x654094470f84ae) (w 0x7e243ac445087e 0x200c43847e18fc2 0x21de1cf85469007 0x10443c1812f09b5)) (q (w 0x12441df86a290f3 0x12fc136858490f7 0x8ac134810290fb 0x158c0ba87408207) (w 0x163c29d82690206 0x1ac3e041038456 0x21e2134c07d00ee 0xfda2b1c4050946)))) (q (q (q (w 0x1d0619182c10606 0xa4214bc2971045 0xc0c16047c185e2 0x95408782089047) (w 0x21fe088820c90f3 0x220618082fd0859 0x87a441c6110965 0x11cc2a848858232)) (q (w 0x222627a854e910f 0x145c21f876f0881 0xc541c282b68edf 0x28408a43858092) (w 0x223620d836c9117 0x1e403d801d00cd 0xaee18a82ba803b 0x1d2a18ac47509b5))) (q (q (w 0x166c2b0488f8a42 0x6cc23987ba9123 0x224e24585608f77 0x1e7a39cc4750e71) (w 0x11cc207479f807e 0x225e24c8566912b 0x107a3c5c78b0d15 0x14b244cc48f01fa)) (q (w 0x2cc220489b8a32 0x101c20f40b3887e 0x227e22e852c913b 0x101c20e48a18b2a) (w 0x65c3d848a3889a 0x2296055800c8f63 0x11c3a148a7814e 0x227a023c1d50a36))))) (q (q (q (q (w 0x101c05948a98b32 0x14b2455c519089a 0x15c2456c519089a 0xc1c18648af8952) (w 0xc362548295060f 0x1aae24586ab1151 0x9e2454c5170fd1 0x101c28a483f907e)) (q (w 0x1cb639685729163 0x32a459c4bf0b11 0xff403d48b58332 0x22e61a78400916f) (w 0xaa421f48bb8b36 0x22fe28e84c3117b 0x230628e84b70b05 0x12f4461c3dd0b11))) (q (q (w 0x231e0ba8100918b 0x1622464c3e10b11 0x21f2465c4bd07da 0x163c454487d8a76) (w 0x36c0ce814c9153 0x233e250842c919b 0x107a468c0ad070d 0x42c38c48d383de)) (q (w 0x235e1e5886291ab 0x2da158c2b1070d 0x7f246cc53f0742 0x1e9a0a1c1f90286) (w 0x1e9e15684070242 0x108246dc0d104f1 0x95c13848dd880e 0xf642a083a291bf)))) (q (q (q (w 0x72c12b820a91c3 0x6cc19a84dc91c7 0x239e0bc849e91cb 0x1c42474c1af09b9) (w 0x164443e47118216 0x23ae26084e890fb 0x9ca476c0d504f1 0x3e444e48ef81aa)) (q (w 0x1084463841c91e3 0x47c0a748f38a1e 0x23de135822691eb 0x1b3247cc24f04e1) (w 0x149c11348fb8b36 0x122c2c8856091fb 0x166429648ff8a76 0xef42c986a29203))) (q (q (w 0x241608f82229207 0x2122483c4531201 0x5cc080484987ba 0x1d4e290875282e7) (w 0x7e247bc52111ed 0x3e42d549098452 0x20438d490b8452 0x82443c820d04a2)) (q (w 0x243e0c784cc921b 0x244607c81d703ed 0x244e08d81b702a1 0x10fa48ac525043d) (w 0xe5c16849178a3a 0x149437f491985ce 0x96c12e86ce8dff 0x5c4015810084bb)))))))) (q (q (q (q (q (q (q (w 0x142420f802b883a 0x166424586cd0ac2 0x10c40c281129237 0x101c30c491d885a) (w 0x152c17182c0923f 0x1eca490c47b0656 0x25c04743418682 0x225c0af47b386ba)) (q (w 0x248e13382610e42 0x57a447c263111d 0x15942b081790476 0x5c2d98918924b) (w 0x7842a781e30a9a 0x181e30381e2924f 0x247a494c49b0845 0x424077491f88a2))) (q (q (w 0x174c2d885c30142 0x59c2a8492b8bae 0x66418e84ca925b 0x24b649681e0863b) (w 0x284106803b06f9 0x24c617e82a4925f 0x219a3ebc0990fad 0x7543eb486781aa)) (q (w 0x48c3c647d78452 0x24ce23984108f1b 0xdea49ac0cf04e5 0x3f43a246c18d82) (w 0x12dc28e874a926f 0x24ee17282c09273 0x24f625083c30b11 0x15c249fc5950a59)))) (q (q (q (w 0xada4a0c5310796 0xdb24a1c441062e 0x250c30c49458512 0x252625b876e928f) (w 0xdb24a5c3671145 0x13d4380494d8a16 0x1e3241cc83905fa 0x114c4a4478d8a4a)) (q (w 0x11e11580469293 0x1f6249cc5911271 0x147443447d98452 0x2ce28c80b290d3) (w 0x1aaa4a7c5191161 0x115c48946ab8b32 0x1dce29d87729227 0x1f7a401c53b1005))) (q (q (w 0xb4c1e047df8a02 0xc361e8830c8783 0x7160e28159038d 0x71e2218503088d) (w 0x200a221c5171141 0x117448d44478b1e 0xc36192830c9007 0x18aa2afc4050abd)) (q (w 0x38c10c452b8a56 0x246e07581e49143 0x22e24a8c5930e25 0x8b429648b98b2e) (w 0xbc42b449538a36 0x255e08587be92ab 0x201a4acc46712a5 0x1cdc21748078a42))))) (q (q (q (q (w 0x10b239bc18102fe 0x2576202895b8532 0xb044afc3530fb5 0x148428a496186f2) (w 0x9242b449638a76 0xcc08949658926 0x175430283d492cf 0x181614c837c87ab)) (q (w 0x13e413e8477081d 0x1ba4164836c92d3 0x27c0e9820c92d7 0x25be1e5869492db) (w 0x15e623a85790f29 0x1df628e877d0891 0x13724b8c58f0e25 0x22ba4b9c17d030a))) (q (q (w 0x75448448af89ea 0x14dc1e785709213 0x1a7634e85728a6f 0x1b3a2f8c5f10549) (w 0xb624bac3cf07a2 0x201a4bbc34b068a 0x12642b049798b26 0x143c1b6497b8df6)) (q (w 0xfdc16f83f48a1f 0x25fe1c6862c92fb 0x16644ac49818c6e 0x16c42e5811492b3) (w 0x261614e84309307 0x261e19d81a90d9d 0x18a431c851b1201 0x262e34b82229313)))) (q (q (q (w 0x101c08f84510881 0x263e031861e931b 0x5d60ba816b09d5 0x17122d2c5a50b6d) (w 0x264607785c58b62 0x254c29685170cbd 0x174c2e481129327 0x25c628b8970932b)) (q (w 0xb424cbc33309b9 0x94442949998b66 0xb624cdc27304f2 0xbbc4aa499d8772) (w 0x544010814a85df 0x18d43e1862a92ab 0x267e39981c68f87 0x2642046c08d0efd))) (q (q (w 0x1dfe0f081e3002e 0x26461e8829506f1 0x92a365c0050d95 0x97a4d0c15902ba) (w 0x3a40f0415782ae 0x268e114871684bf 0x26961e483c50bed 0x16324d3c1810961)) (q (w 0x149448249a984c6 0x26ae2988698920b 0x1102020c041056d 0x1e1422449ad8896) (w 0x234615a88d0935f 0x256a4d8c47d0d9d 0x14742c249b389f6 0x17c62d985f0936b)))))) (q (q (q (q (q (w 0x11243aec75d044d 0xa3c21149b78a4a 0x26ee04f837a9373 0x7f24dec25f1329) (w 0x163209fc1f9027e 0x75410f49bf87c2 0x270e1bb820e9383 0x61c36749c58f7a)) (q (w 0x2726349868a938f 0x272e0e681cf0fcd 0x206608588190de5 0x1e2a4e6c0e10271) (w 0x169402c478b8532 0xa8c05087988b4b 0x273e085878a8f33 0x23222e1c5c30ba5))) (q (q (w 0x270c3a349d1849e 0x270e08582571032 0x15324e9c4a70d9d 0x36c0f349d58a62) (w 0x276614c880493af 0x256a3d6c10b0f59 0x1d6a4edc68b09f2 0xa04209475b8666)) (q (w 0x11dc36740e581ca 0x6bc13849dd88f2 0x27860e681e093bf 0x15c24f1c09d06f5) (w 0xde24f2c3cd095a 0x279e14c8355079e 0x4e24f4c5b110a5 0xcf24f5c0df034a)))) (q (q (q (w 0xa8c3de45d18ba2 0x20c41fc49ed821a 0x211a418c32904fa 0x22bc1bc49ef84a6) (w 0x4bc41048af85fa 0xe5c2a549f18f06 0x14d42a649f38a66 0x27de127858893eb)) (q (w 0x174a4fcc40d03c1 0x8a411249fb8956 0x13740b284d8844b 0x14e40e6823893fb) (w 0x280612b827293ff 0x1362501c5cf0b8d 0x281623d854b05be 0x452411c2ff1045))) (q (q (w 0x94c2eb4a039406 0x4c2d64a0784b2 0x25b409981370142 0x282e2e681129413) (w 0x1de4506c4f3085d 0x3541fc4a0f8946 0x284e12886ce9423 0x1e6250ac0a10b59)) (q (w 0x61c21741118222 0x4bc0f047998306 0x285e0e582710e2a 0x286618482ff09b9) (w 0x16ca4bcc3e112f1 0x64c0954a1b8142 0x1e4a021c0cb0086 0x24c41bc412b860a))))) (q (q (q (q (w 0x28761f088b89263 0x287e13585970b11 0x4d2510c26b1271 0x6cc26f4a238076) (w 0x289e07181e6944b 0x18a2514c0e903cd 0x4bc3c14a2b92f2 0x28be1ec82d8945b)) (q (w 0x28c614f81070d9d 0x1ede50787b70dc1 0x882507c1270889 0x28ce280852f1086) (w 0x15a441584731089 0x4400b81389057 0x211606e81e68023 0x245a51ac1650271))) (q (q (w 0x245e22584b7080e 0x174a51bc521044d 0x10920d0c1a70342 0x152a51cc48b08be) (w 0x275c3e74a3b89ee 0x8ec36849d78916 0x5c428187cb0e26 0x122c22f8a39083a)) (q (w 0x288a51ec53b0f3a 0xc409a4a23806a 0x288e511837d006e 0xdf2012c02502e5) (w 0x12dc4da4173813e 0x101c25b89ac936b 0x14416149ad8a3a 0x142420e4a3f8536)))) (q (q (q (w 0x147426289509483 0x290e225841c92a3 0x4d23fac09f0fe9 0x25b42d9801b002a) (w 0x291e05f8272948b 0x1b2a521c4071485 0x14d44064a498102 0x292e055821c901b)) (q (w 0x18ea526c2550bad 0x27dc4e24a2b9456 0x27163f8810b0942 0x10924fbc1cb125d) (w 0x293e23080f5091e 0x22ca528c0310589 0x29563908a5384da 0x14340eb86d10b19))) (q (q (w 0x295e40f891c8da3 0x237252cc4f703c1 0x58c13848dd88a2 0x153a52dc1e10efe) (w 0xa6c1be4a5d94b2 0x298613687e894bf 0x162251ec5911479 0x28452f4a638942)) (q (w 0x164452a86b694bf 0x299607c88dc94ab 0x57a442c2631109 0x18e2533c1b7037a) (w 0x3e44d14a699456 0x99c130815e94d7 0x1e06286878094db 0xb1a537c7210ac9))))))) (q (q (q (q (q (q (w 0x6f42744a718642 0x2412539c457096e 0x144430c4a7583aa 0x45253bc45b120a) (w 0x29e64b687f50306 0x54253dc11d1495 0x1a3c36c4a7d94ce 0x1cfc3908a6d14f6)) (q (w 0x75431c87d91212 0xdf401882c28fb3 0x13cc34c49098536 0x247c3c3898c94ff) (w 0x76c53e498d8a4a 0x47c53b89050596 0x59c0f042cb88d2 0x15cc4d3827088d3))) (q (q (w 0x166c1a18400934f 0x29f6409827094ef 0x22d2540c4ab09b5 0x1864220878704ce) (w 0x11842458a40916b 0xb7c1604a419126 0x11644a184449507 0x2a163c384409287)) (q (w 0x6f4165804102a1 0x65c3c3831702be 0x87422c86970c32 0x146c11181db0a22) (w 0x2a1e00785b08597 0x1d1244dc4591135 0x12ec2204a8981ea 0x2a361ef8a769517)))) (q (q (q (w 0xb02547c3e505b1 0x166c4494a9185c2 0x122c230841e9527 0x1e943a2815e952b) (w 0x54c0c487211222 0x141c5304745829e 0x1e960ff81fb0e42 0x21c6223849d10e1)) (q (w 0x24462b984a10881 0x57a3a2c0f90e89 0x7e40ff81d701e2 0x26c623d89b094c3) (w 0x2a5e26f830109b5 0x1ee0a3814500f5 0x10920a2c4c90b19 0x2a3a0a3c48d050e))) (q (q (w 0x96453e44c987da 0x2a060d18a8094fb 0x25d436782a106f1 0x78c0e68a810c0e) (w 0x1fae3f584408543 0xada54cc4a1038d 0xc742c64a9b8986 0x47c4a1431d8196)) (q (w 0x2a7628184209287 0x241410e857b0d2d 0x1e140064a9f823e 0x2a8e22c8a9e9543) (w 0x1a2a416c82d0909 0x24c41f94aa58796 0x2a9e13382269263 0xb324a1c51b1285))))) (q (q (q (q (w 0x2692554c04d0526 0xa7c4cc4aab8b92 0xa4c54c49998546 0x1e9e23287a69533) (w 0x1122077c5c301dd 0x94452645c3856e 0x2a4c2848a94949b 0x76c545815e952b)) (q (w 0x149453682270a22 0xcde06b8336955b 0x2abe0af84c705b1 0x1ede1bd809d0f6d) (w 0x14ec2c2831b0fd1 0x2ace25c81c69563 0x108255ac4b909dd 0x1102145c28b01fe))) (q (q (w 0x2a142224ab7898a 0x127624e8566950b 0x29ca559c2a91565 0x1ccc55b4a738926) (w 0x84a55bc51d02be 0xcfc55a4213850e 0x2ae625c82d8956b 0x21542b4849302bd)) (q (w 0x2aee2b285090a7e 0x13a255ec26502bd 0x262a55fc49302da 0x12e445e498b8a4a) (w 0x2b060c484e8917b 0x2b0225fc4bf111d 0x41454c4ac1832a 0x15c412987889587)))) (q (q (q (w 0x99435d4ac58aea 0x2b1e29582c28d77 0x142429f885502bd 0x2276225889c9593) (w 0x70a565c4cb0e95 0x63603e8077031a 0x18220e1ca6d0bc5 0xe4524460984b2)) (q (w 0x2b3e17686fa959b 0x92a565cab11595 0x2ac45174ad18476 0x2ac65678560945f) (w 0x1e32553c123154d 0x12944e94acf898a 0x2b4e06e81e093a7 0x4da553c525154d))) (q (q (w 0x6642e14ad580a2 0xbca037c07300de 0x8a453a4073804e 0x51e22f81468333) (w 0x2122179c4551565 0x36450e45c38b26 0x215629288549093 0x26a245ec4551179)) (q (w 0x8b455149a98a42 0x1b4628386d0943b 0x1ba3ecc2290fb1 0x43c39b406f8326) (w 0x1cde2868a328327 0x22ba519c00314f1 0x146448348af85fe 0x1fa44a88924920f)))))) (q (q (q (q (q (w 0x29d6132873a92a3 0x234e24588d30f39 0x22d2076c5c501d9 0x89a2e2c11f0a4a) (w 0x159a45ac5010a1a 0xd040e04a798a12 0x7061548ab50e3e 0x2a8e25484a30be1)) (q (w 0x12d2559c3e114a9 0x62409444b58b5e 0xbce22a82f3156a 0x16be15681250ef5) (w 0x5161f6826d0289 0x101c22684c30edd 0x24940c584ee8edf 0x10cc01b86ca956b))) (q (q (w 0x68c1854ad78eee 0x1c845304ad98356 0x1d1c561857694c3 0x2b0e12b83cb0e02) (w 0x88256dc5011515 0x227256ec5030a22 0x98a015c4070056 0x29ce2c8893914e6)) (q (w 0x15da56fc0b50745 0x14442508227049e 0xa4c04e8445038e 0xf2c292870106f6) (w 0x2b8e04e890495c3 0x1c041bd80390d95 0x57a572c3cb1586 0x267a3fec7210ffa)))) (q (q (q (w 0x57425d89130082 0x267e28485649227 0x18c2573c5e71499 0x2ba63138625144e) (w 0x28a40f380eb0c0d 0x1a141c8867895d7 0x45e01981168cf3 0x200e245894b1005)) (q (w 0x112c245802b11f5 0x21761dc885c8057 0x22ac0d783330ff1 0x200c31786350ff3) (w 0x18941c983910c56 0x187a4a5cae90c6e 0x12ec27740d381a6 0x2bb61e5873695d3))) (q (q (w 0x187629d861d0d45 0x1c041aa85b30fd9 0xf2c1fb83270be2 0x194c2fd867e8be3) (w 0x194e12787628bf7 0xfda33fc27303c6 0xd543f647639072 0x1b02498c3f31262)) (q (w 0x2a8e1e5837f1546 0x15942b081790385 0x2274071863095df 0x124c2b3817103ce) (w 0x67c180885a95e3 0x93c13b86dd0aee 0x2bbc2d08af10bc6 0xfd41fb897d074a))))) (q (q (q (q (w 0x14a431d83cb15da 0x18722d0c84507de 0x230413183c310ca 0x18d242dc53b1272) (w 0x189442d88658e5e 0x216c2c8886490b7 0x35431285a110b7 0x1a4c18289c68b43)) (q (w 0xdec1bf86c106aa 0x271e1e5882f12fa 0x18944e3885b0c75 0x21142d0809d01aa) (w 0x14a43128627046e 0x216e091815e8b43 0x18a24e3c9970c55 0x19f22d0c94b0b42))) (q (q (w 0x17ea576c59b0b22 0x124c24c83210d4e 0x88c1e187310802 0x11cc285850d0e6e) (w 0x14943cd899f0aca 0x1b406545fb877a 0x113c37c40cb87be 0xa342114731880e)) (q (w 0x17ec31d4737892e 0x8dc1de86250d92 0x9ec48445fb8a52 0x18ac24c87cf0d96) (w 0x18c411d838f0496 0x36c07080e30442 0x79c0e484fd039e 0x189c31285fb03c6)))) (q (q (q (w 0x18bc1de86290a4a 0x252c29482370b42 0x23e411045fb813a 0x70c24c85670a1a) (w 0x9c2110c1af0a4a 0x194e0d781e30ca6 0x18942fd859b0c6a 0x18bc31485250c4e)) (q (w 0x252c29482370b42 0x33c33f45fb813a 0x1494313809d0bf6 0x252c29482370c52) (w 0xa6c3048a688bf7 0x18d40d7837d04e2 0x18c41c7802b0c56 0x78c0f384fd01c6))) (q (q (w 0x18bc42283bd0a92 0x17ec31286270b42 0x168622c89528057 0x47c1168a1d0595) (w 0x250c02486188597 0x243c0a645fb88b2 0x62e0c5815e8c13 0x251a33fc8cd03cd)) (q (w 0x13623cdc11f0a4a 0x6ac50348cd8656 0x101c07d874e921f 0x71c34b875c9287) (w 0x1a4c2b8824f0942 0x14941e58ae109ea 0x36c18b86088ebb 0x144434b81e50c32))))))))) (q (q (q (q (q (q (q (q (w 0x32304c11f0392 0x18243cf879b00c2 0x186292851103ba 0x85453680f311e9) (w 0x3ce05580a7001a 0x2ab41138735157d 0x243c13c42158a4a 0xcac174460984e6)) (q (w 0xe6239ac47704fa 0x23321ccc3cf06aa 0x233629b82d108ee 0x3ac48d82810d85) (w 0x181c25588cc8d87 0x79c0e780e90b66 0x25a42fb48f583c6 0xc341bd87d506aa))) (q (q (w 0xf844a8490f8796 0x251e29d851d0b26 0x252e18686c311e9 0x1844a8c0ab154d) (w 0x101c228898d0f36 0xdf427e81e280c3 0x184318894b0536 0xaf4314836f0ad6)) (q (w 0xe3c315498d8c6a 0x2636515898d15c3 0x28ae45d80d10c3d 0x26340f1869f0786) (w 0x17d24c6c3bd019e 0xdfc1be83cf12d2 0x184318894b0536 0xdbc15e830d0c12)))) (q (q (q (w 0x5324a5c6350ad6 0x6740d980db131e 0x18d408f827903ce 0x18a44a5862b08b6) (w 0x252e0158627131a 0x2a5414d8aeb0c61 0x96427e80db06fa 0xef413981e303ce)) (q (w 0x189c4c6894b15c2 0x252e2a48a690056 0x9f420683cf0541 0x13f401c890906f2) (w 0xc340f181e711ea 0xa863188a290d86 0xaf42b5836f00c2 0xac57086290c6a))) (q (q (w 0x13dc10a40618c4e 0x115c55d81e30392 0x47c29280610b36 0xef4313802b0c52) (w 0x76c1134061813a 0x1874125821584c6 0x18431d85930d92 0x14941de894b013a)) (q (w 0x1860158629023e 0x18ac318891b121d 0x116c228869f0c6a 0x47c3ae83cb08ae) (w 0x1b0e0e681e2881b 0x68c17388f58d9e 0x12844cb84d90356 0xf0c1e483c50ea6))))) (q (q (q (q (w 0xccc06a83f707f2 0x9e2487c53b0c5e 0x1bdc30f80630cfe 0x18a45398635023e) (w 0x1d94006467f88b6 0x149420389430f4e 0x35433f47a788b6 0x29cc31a890f0c56)) (q (w 0x18bc314840d0c76 0x18d4150862a881b 0x1d7422b845b08a2 0x7240f142a1823e) (w 0xa8431d811f11ee 0x184317840d013a 0xae31386290056 0x93c22485111229))) (q (q (w 0x1b0434982930942 0x186292837b06fe 0x9e2150c3bd128d 0xaa206c1e702c6) (w 0xdfa015c6270dca 0xee050820d0076 0x9b4261885d1249 0x14ec1e188a912e2)) (q (w 0x25dc1a8467f8b1e 0x1f7c1b682eb061e 0xbae1de850b0a7a 0x1404284852f1221) (w 0x1e6c02485c486a3 0x17162288407123e 0x1114220831705b1 0x14f41b68733051a)))) (q (q (q (w 0x101c280850b0a7e 0x21844db490f88a2 0x210c284850d0a5e 0xcac26e48438a5e) (w 0x244606c88ba90c3 0xb62030c09d00c1 0x47c3ae491b851a 0x18624a5c457128f)) (q (w 0xb1413d82930a1e 0x257c1614969858e 0x1f54182861292bf 0x251a309c37f0d82) (w 0x48c421494788b6 0xdec0c386929087 0x24aa309c6130d82 0x254a4bbc0e301ba))) (q (q (w 0x2252165c4590596 0x72c4bb489584f6 0x2636082891492ef 0x28a61b782bd0729) (w 0x130c48d4a6987de 0x2a561f6897094e7 0x15944bd823d0495 0xb6429e835b0746)) (q (w 0xef4200834b068a 0xa6c4af83788697 0x17dc2d987d50062 0xf6c16c82db05a2) (w 0x1da1edc3c307be 0x88203bc0270046 0x17143128237114e 0x15541b680770522)))))) (q (q (q (q (q (w 0x18d415e83bd0a16 0x1b4317834505a6 0x1de03b82908443 0x1e6c1be807b15c5) (w 0xdb4287851306a6 0x16cc017829b00ee 0x1714318873505a2 0x1de15e863506de)) (q (w 0x2dc239823d0acd 0x32c06484db014e 0x6bc138824f0ade 0x1b411080770c4a) (w 0xdbc16982d7068a 0xe641ed834b017a 0x25404980bf0172 0xef431a8627061a))) (q (q (w 0x187c01580910c76 0x1ee31780cf01a2 0x9c011875702bd 0x171403b829100d6) (w 0x17da011c2bd06de 0x9c42d6856f10c2 0x8c31281af147e 0xdb405a83fd04f6)) (q (w 0xb6429e835b0746 0x18ec1de83db0c6a 0x15bc4ee84da804f 0x88612c825304de) (w 0x6ac0d189ff0bad 0x2422148c0b904e2 0x59c14281e109fa 0x15bc503822109b6)))) (q (q (q (w 0x16cc2f2829104de 0xb6c16885f50bee 0xd2c05e807b004e 0x2fc05c839907b6) (w 0x189c18680950126 0x24431d83bd0c6a 0x33c068861f0056 0x3742e940278c5e)) (q (w 0x27434f87d503c2 0x9c412782590196 0x1b403b8625035e 0x1b631a863b068a) (w 0x174c195847f05d1 0x9c42d682590bee 0x8c31281af147e 0xdb405a83fd04f6))) (q (q (w 0xb6429e835b0746 0xef41ed863500da 0x97c14240238c76 0xc41bc82c309fa) (w 0x281c2f287d50536 0x17d42fb85b30522 0x20bc01182db05a2 0x34430f834b004e)) (q (w 0xe641ed80bd019e 0x25404980bf0172 0xef431a8627061a 0xac048863b0c5e) (w 0x6bc0d189828047 0x238c46f87190142 0x24c21380230c52 0x18ec31a8627012a))))) (q (q (q (q (w 0x135c4b040238056 0x171431840278ade 0x9c29b88cd07b6 0x189430f830b01b2) (w 0x6ac0d1829b04a6 0x16c413981af0366 0xdbc04a809304f2 0x182418682bd0122)) (q (w 0xef4011863b0c6a 0x9e317802b0c4e 0x18ec0138a010c51 0x8e3178ae10046) (w 0x25a2013c0cf1455 0x115c2d8804f809e 0x6b40d486250bae 0x22ec200861f0642))) (q (q (w 0x13a036c59b077a 0x1b3c22b85b1065a 0x6b40d486250bae 0x94c03680d90c3e) (w 0x9c139827904b2 0xde2027c3bd07b6 0xf3c1aa8613159a 0x258427a883680db)) (q (w 0x13c1e882951322 0x254049806d077a 0xac04884270402 0x452027c4d10c4e) (w 0x9c40f0860b025e 0x95c0e580050b8e 0x27c036c0950e32 0x13c31488e30142)))) (q (q (q (w 0x2b84313802b084e 0x8e317863b0046 0x137c26e847f13f5 0x13e2fb81a10656) (w 0x18c203bca491545 0x1ee06d80e30e62 0x288c05ac4fd03c1 0x251c312807700f6)) (q (w 0x254100862b0c6a 0x18ec0118a690126 0x26ea03bc02b0c4e 0x2fc49840b986ae) (w 0x142d985f10bda 0x72c01d80b9012a 0xf2c21380770c52 0x18ec011863514d2))) (q (q (w 0x2b9203bc02b0c4e 0x115404a8093016a 0x252c312862b00f6 0x2d6313802b14d2) (w 0xec05c842700d9 0x2d431481cb0796 0x18ec015802300ee 0x2a6438040238c4e)) (q (w 0x1bcc3498577020a 0x1d6a036c2570796 0xccc1e583f7017e 0x18ec1c8862f0c6a) (w 0x23b203bc0230056 0x72c03640b5835e 0x1dc358406d8c52 0x4d203bc0230a52))))))) (q (q (q (q (q (q (w 0x184c08286cb00a2 0x8041e584270eba 0x18c407180950126 0x189c4ac86251006) (w 0x18ec01583910c5e 0x14a4358845309a2 0x114c036802300ee 0xe44317862700ee)) (q (w 0xa84011c63b0046 0xa0a03bca2900db 0x104c20885d705ca 0x36c0f084fb039a) (w 0x6740bf81ab029a 0x25406a827904e6 0x18c437b861f00c6 0x14ec22d87a7023e))) (q (q (w 0xa9205ec62b0c6a 0x17ac1bd837d0792 0x16942db83570102 0x4cc09c803300b2) (w 0x1ec37b81af0022 0x18ac05e80338c4a 0xac213863500ee 0x8c036862f0c4e)) (q (w 0x1b3a02cc0231442 0xf140bf8251075e 0x9cc1fc81630792 0x3540f0870304f2) (w 0x1de31783330396 0x6740d9898f02a5 0x3540f0827901b6 0xcc31a862708b6)))) (q (q (q (w 0x109c11980770c56 0x72c036862f0056 0x18d431380590c52 0x24e412788ee8057) (w 0x8c036862f0056 0x19fc06a83f68057 0x18bc31a80338666 0x8c1c9862b0722)) (q (w 0x268449240598056 0x3541fa83a50aca 0x163c29d80591272 0xac1c8862f0cfe) (w 0xacc48d40238046 0x14f41a887df08e2 0xd543ea804e8057 0x284084404f86f6))) (q (q (w 0x1b6553815e80b3 0x289c2fe80910fb5 0x1ee185885080ef 0x1b205ec48b1139) (w 0x159424c850d0a7e 0x24f43c5406d8ad2 0x42627c83788197 0x456311834709d9)) (q (w 0x54e2598a450c2d 0x57c0d0c2651195 0x132452a8a5310ba 0x14520d4c87b1096) (w 0x5b4276423386b6 0xa0e188826f8926 0x22a4148c8cb151d 0x21f443d853b124a))))) (q (q (q (q (w 0x12f454a429b8a2e 0xa6c1dc82a185b2 0x9b4492429b90f6 0x4143df42a58a76) (w 0xd9c20e42e5843e 0x246a174c48b0d56 0xc464498a410a7a 0xd9c48d853d1125)) (q (w 0x122c45588a30972 0x83427e8604865b 0xa6c31d43458216 0xe6600387c08697) (w 0x22421edc96514d9 0x1bd428584fb1266 0x1de07183bd00ee 0xf7e1b6809113ad))) (q (q (w 0xd0c53b831b09d9 0x223c141871288e3 0x2302141c4bd0a42 0x11b455a45a587b2) (w 0x12f41c7851d0b12 0xd0c1de85c307ba 0xef447f863a88db 0x170e1f68a528b6f)) (q (w 0x17161de8ab30c75 0x18a425fc4bf0ff9 0x17ae1de89650c76 0xf641b687ff0f49) (w 0x11b41c782d906b6 0x240c43d853b077a 0x259425f446d846a 0x2a9c34144bf877a)))) (q (q (q (w 0x1e5c3df45ed813a 0xc422f8c29906fe 0x23ac0af460b90ba 0x142429f8a8914ce) (w 0x18aa309c4610916 0x57a33fc63312ba 0xf64470823d14a6 0x1b2430e82d906b6)) (q (w 0x1aae1de863b10f6 0xf7438cc2a50b11 0x1cd61de863b097a 0x159411e84930495) (w 0x14f41ad83a31122 0x184c188423d877a 0xe8e49e87768623 0x131c09282b30891))) (q (q (w 0x2b442658588824b 0x14ac09c46139342 0x25943fe46218c42 0xaa4038831e8eaf) (w 0x170c55e407185e6 0x288c2d842a99196 0x7340e7801910a6 0x1bd42fe81e709fa)) (q (w 0x294c53a42f381c6 0x68416c431f8b12 0x295452983b90e76 0x21ec29d86510992) (w 0x14ec264831e8343 0x14a41b78394863f 0x1a2c10386928993 0x26f2328c78b0d2a)))))) (q (q (q (q (q (w 0xbcc13c473b89fa 0x6e400e42f381aa 0x17d44cd475d82b2 0x25f419183a90f2f) (w 0x1e6e06a83f707ea 0xca43d2c3af07f1 0x1e9e0cf82768653 0x1fdc2fa885304f1)) (q (w 0x25f43e0c3f71072 0x173c02989ea8fab 0x6142588611000a 0x1a4c2bb87471322) (w 0x1c3c12b80b90142 0x2532258c82f12ae 0x1c3e51385610122 0x201a3ffc8a10c49))) (q (q (w 0xa4643d826b0522 0xbcc401c64d0c7e 0x170c53a42f38ffe 0x18f22e1c53b1196) (w 0x103a0d4c64d0352 0x42c3f8885f02a6 0x24e40d0840513da 0x23bc268824f04aa)) (q (w 0x6a431d86a308e6 0x23044e281a082a7 0xfd231ec53b0786 0xe9431e87ff81aa) (w 0x188c19887968c7b 0x1ef425082930682 0xbec06a810b0fe2 0x1c2198c3c50786)))) (q (q (q (w 0xf0c19886831572 0x35419f83f507f2 0xee41df863d05b2 0x8040d48153074a) (w 0xa0c547880680e3 0x128418f41538c9e 0x684410812f0f06 0x9cc13c824f1272)) (q (w 0x15940a986a308e6 0x4be06a887b0a76 0x201c32785c305b1 0xee406a83f50786) (w 0x4be43d812f074a 0xbf435685ed06fd 0x91419d41538602 0x25f41d481530343))) (q (q (w 0x54e06a83f707ea 0x27c4341845515d1 0x6b42438623069a 0x18442598279033a) (w 0x6a60bd84d10baa 0x1014341845510a9 0xb74170840f0806 0xf140d483af07f2)) (q (w 0xaf426881530792 0x3540d0415381aa 0xb74170840e8343 0x7020d0c4050342) (w 0x68434184551572 0xf0c1e483c50642 0xefc1fa83f905b2 0x54c3ab83a50772))))) (q (q (q (q (w 0x197c32a81d501aa 0xbcc0388803025e 0x132415e84d10a92 0xf2c41787d480e3) (w 0x18c403880d50c4a 0x15bc51687d280e3 0x101413c827304a6 0x1c6038862e825f)) (q (w 0x13b20a9c2590f4d 0xfdc13c8321033a 0x6a61a3861e8343 0x35c0d4826f0495) (w 0xf2c2b884a10342 0x77c1ef891b0c76 0x14bc285848b11fe 0x1b34449853d0a7e))) (q (q (w 0x1f3c0fa836c8353 0x6740d681148383 0x70448d84c104f2 0x1acc32a875701aa) (w 0x122c20584d10a92 0x224c29e850b11fe 0x3540d041158d9a 0x14bc24585710942)) (q (w 0x6a408a83cb1126 0xb6425e863a822b 0xfe40ce832109da 0xee424580d504f2) (w 0x68608a83a5077e 0xe940d083cb0ffd 0x57a038c071022a 0x1c431741158372)))) (q (q (q (w 0x68629b85f480e3 0x6a63bc84f50d15 0x18d20dcc1271229 0x1cbc312407180e2) (w 0x2b4a038c0710497 0x354038426f8396 0xbce0c3815680e3 0x18ba18fc0b50c49)) (q (w 0x93c3ef407180e2 0xcee12b89de8663 0x20143db83750d81 0x6ac52643418946) (w 0x17d41a3c27904e6 0xca41e483c506eb 0xcbc3d2440f8e06 0x1326250895c88ab))) (q (q (w 0xea2f6c0b91435 0x2e42d985ed0d3e 0xcbc1d783f28077 0xebe41787c0865f) (w 0xeba2f6c06b0eb9 0x9e21d7c0d50796 0x101c2374623834a 0x11cc06d8423084a)) (q (w 0x1eac26f813904f6 0x6c615e81b100aa 0xa6427c8a5706fd 0xea41fa446f8d16) (w 0xebc31d463d878a 0x25f431a85910c4a 0x18ea1d7c3ef00e2 0xebc31a83cb0b22)))))))) (q (q (q (q (q (q (q (w 0x35412583ef00e2 0x11e412e85748497 0x4c209841509e6 0xb4401d82810fc6) (w 0xcbc186875b0752 0x97604a86e48077 0xd542e489e50bed 0xcbe345846f09ea)) (q (w 0x9e4139817f130d 0x6ac18543a98fee 0x105604f8a14875f 0x83412a82511405) (w 0x614441446f8d42 0x6164ae87bf0baa 0xa12327c32906e9 0x195616282c1002a))) (q (q (w 0xb144188aab12cd 0x25743df8405094e 0x2692341c3330532 0xb0417186550bca) (w 0xd5c0b946a387f2 0x5402b85b9000a 0xa6408882c1058a 0x5ce22a8374802b)) (q (w 0x9440b181110e35 0x784319809304aa 0x9e412e86e504e6 0x77c01181cb01aa) (w 0x29542e18a8e84bb 0x5ca2dcc59110f6 0x18d419381738c7a 0xfdc1fa83a50b72)))) (q (q (q (w 0x26722dcc25d0c4e 0x164443d8a550b86 0x170c0b986348b87 0x189c2dc83c30792) (w 0x18d20b9c0d504ba 0x115c31586310076 0x18cc561845b08a2 0x1a4c2bb83790856)) (q (w 0x18ec1e582570e8e 0x1fa201dc1730496 0xa0c56882d907ca 0x164443d86b70c3a) (w 0x266456b41738a42 0x7340f18093012a 0x135c0d581a30bae 0xc9c31e82790bea))) (q (q (w 0x119414482cc84bb 0x5cc12e86348507 0x8c319803b0c52 0xe941fb897d03be) (w 0xea41fb417387ea 0x976417876312fa 0x97430484a30341 0x5cc31d8763065e)) (q (w 0x77c011863312fa 0x5ce01d824b025a 0x1b7a0d0c4650e89 0x1d944b1835313c6) (w 0x148429d824b0812 0x1c8212ec03b0c52 0x7541148249110a 0x98c48a43278a42))))) (q (q (q (q (w 0x268c12e80f1023e 0x1f5c114832714d6 0xec31481d50496 0xcbe4be832e84bb) (w 0x1b6408e86d314c1 0xea63eb8229043a 0x8a41d48a7b0d1d 0x261c13a43a98fae)) (q (w 0x1a3425783f712fa 0x93c36e86930aee 0x4b4417832f0752 0x18ec01d86290496) (w 0x9d60b9862704ba 0x18d413a894b0c65 0x18ec01d86290496 0x9d60b9862704ba))) (q (q (w 0x18c0d083410c61 0x6a431583370c3e 0x47c03041a18452 0x9d40d086330332) (w 0x189c114825d0c76 0xec314824b02e6 0xa6434186a280c3 0xdc421641738666)) (q (w 0x282c48c41a189f2 0x9761fc84d912e6 0x44c0d1818304ed 0x68e12e87ed0b9a) (w 0xa2419088090839 0x18c4201828308ca 0xa8c0d18783085e 0xf141e4812d0526)))) (q (q (q (w 0x10cc01b81a284bb 0x18c0d0825d06fa 0x1bdc30f81730c56 0x92c09680230c66) (w 0x1d4c25083c50792 0x201c2c886350a76 0x18ec01d86290786 0x1b4a0b9c0610796)) (q (w 0x8a43eb87d914f6 0xf2c31d826b02e6 0x18a4125854900c2 0x256a01dc0d50076) (w 0x29b453d40618942 0x686011863282e7 0x174c0a684150421 0x75c34d85148347))) (q (q (w 0x14ec28e8ab7048e 0x1d5c0db8ae88423 0x2b7409d82268497 0x18c212ec5110a06) (w 0x18c203bc62500ee 0x18a413ac63312ae 0x189a151c62b0c4a 0x270c576407780ee)) (q (w 0x19dc03886450cb2 0xa8c1c780718076 0x10041a482d8865f 0x6741e18471066f) (w 0x9cc06788df0d8e 0x14f4297859b04ae 0x18a41de848b1122 0x1c6038832f0b6e)))))) (q (q (q (q (q (w 0x1a2c34a83570d95 0x78407086ca865f 0x13e41ab881f0683 0xdc6345869509fa) (w 0xcf414281ad1399 0x17542fb86010bca 0xf3c16182c505ba 0xec31742dd87a2)) (q (w 0x14aa03bc077067b 0xb7448d8a7701b2 0xdc41ef82990786 0xec313862b0c66) (w 0x142c205859b09a2 0x18941de8a930a7a 0x1c410080770b6e 0x9c0974077867a))) (q (q (w 0x39419783c3079e 0x27b433f817b095a 0x18c42f58757080a 0xef4100862b0c66) (w 0xcf403880770b36 0x62427640e58c4a 0x1d5c53688b50982 0x246c1a18965114e)) (q (w 0x142c29e81c1051e 0x39424588fb1526 0x166c1de807100ee 0x1c619e838f067a) (w 0x274203bc0d90801 0x11cc26d82710942 0x3960d7863b1206 0xf0c19086ed0801)))) (q (q (q (w 0x39425181a911d2 0xef43128635035e 0x4be19e80710c56 0x18ea0e0c9d90c61) (w 0x70419e812f0b26 0x28c20e0c0710c6a 0x2014217853713de 0x128c2b1847908ee)) (q (w 0x19943318667080a 0x164c03881c10c82 0x17520e0c33d025e 0x171c3dc84dd05c2) (w 0x95c4ca81130356 0xdc34c825304b2 0x1ddc219853709e6 0x193418684a312b6))) (q (q (w 0x30216ec2990c92 0x28c1da80810106 0x1fcc2e0860302d2 0xb8408682d10be6) (w 0x1ddc219853711d2 0x6bc18684a30f72 0xb7431d89c30c6a 0x164c01d85490532)) (q (w 0x1d409c40838816 0x18040b3833904f2 0xb8445785d50fe6 0x6bc29b87b911d2) (w 0x190433286670946 0x164c0e0840b0106 0x1c401d8549025e 0x164c0724071867a))))) (q (q (q (q (w 0x1c6038863280eb 0xcf2041c0ab044d 0x1c603880a3871e 0x3064ae856f0d29) (w 0x27242b6837309fd 0x1812072c40512ba 0x814072412f8ff6 0x1a720b4c7bf025e)) (q (w 0x105443f41c186ee 0x94452685d30b62 0x20141bb86e0840b 0x20140e086e085bb) (w 0xddc21641c18946 0x1cd4355432f89e6 0x39457043398b36 0x72c19c825711c6))) (q (q (w 0x5a457040e58c62 0x39431385c504ae 0xb4c30940e58c62 0x1b2430e83e10df6) (w 0x5a61de853b0b26 0x18ec12b82dd11c5 0x18d431881df02d2 0xe3c250867e82d3)) (q (w 0x18ec2c983e10e32 0xb7631883bd04ae 0x9c40b1801b01d9 0x240c2398821104e) (w 0x6c0e0863a8037 0x18d40b482dd0fea 0x4b4088863101ca 0x189a00dc33d00e2)))) (q (q (q (w 0xea4419868b0e76 0x93c12980c10ade 0x12bc3df8629025a 0x3962cd823c8183) (w 0x24d42cd8a8d066d 0x3961de81df01ca 0x2572076c3db0751 0xf0c07240c18182)) (q (w 0xe3c31580c11392 0x166c1de80ed0c4e 0x1c419c86310c52 0x2682060c01b067a) (w 0x18741318acb064e 0x18ec2c985210d92 0xcf41de80710c52 0x19fa00dc0c10036))) (q (q (w 0x18c431a84a3071e 0x6e19e80c10036 0x2bb433e88cb0c15 0xef41888a928183) (w 0x12f455f8ad081cb 0x19f430580c10d8a 0x11842458aed01ca 0x6ac26d40c183be)) (q (w 0x1c6404984a10efe 0x11cc372863507c2 0xef420589030b26 0x161a076c1110396) (w 0x125c3148521145e 0x5a629d89030b26 0x3b40b482630c51 0xcf431d89030932))))))) (q (q (q (q (q (q (w 0x1c400d80c1025a 0x81c219403b8076 0x13cc4ad40c18eee 0x3962cd80e481db) (w 0x238c34c832f0dc1 0x1ee20b4c4a304ae 0x171c0d585d508fe 0x10cc01b8113132a)) (q (w 0x14dc14c830d0eee 0x1a6412c82530946 0xe3c315895b09e6 0x39431a84a302d2) (w 0x6c038812d067a 0x29fc4ad403b8076 0x1f0a089c4a304ae 0x128426c832100ee))) (q (q (w 0xaf413683e10b12 0x1ae423987fd0c6a 0xef431d89030b26 0x18d408980778c4e) (w 0x9240b9800c8227 0x1f5c5358229012e 0x18ac08986291216 0xcf40728627071e)) (q (w 0x18cc00d80710076 0x82a01dc0230037 0x7f2038c6f31116 0x9a089c5670fca) (w 0x18c431584b10786 0x95c13984d10c4a 0x804236863b004f 0xcf42cd83bd0a52)))) (q (q (q (w 0x166c2f541698076 0x22542874173867a 0x2b2442a88910806 0x10020e0c525077a) (w 0x89c0cd80c50186 0x17b430f40c3849e 0x30c13980cf01a2 0x166c24884e309ca)) (q (w 0x9ec4888ac68187 0x11241b683c30526 0xef4284850b1086 0x18ac09184bb0a4a) (w 0x3140618890818b 0x259431286310382 0x48c25d81d50a4a 0xef42cd87570036))) (q (q (w 0x5cc314803b067a 0xcf2062c03b02d2 0xcf41de80270b8a 0x7c43c240278076) (w 0x7542928abb038e 0x5a63ab84bb024e 0x6e43c283311121 0x75429281f10186)) (q (w 0x5a43ab84bb024e 0x49416c40c38b36 0x15a44cf853d0922 0x343ab80c30aca) (w 0x2a9a061c5250b36 0x30c3144125914e 0x25c04c802702e6 0xec1de801b018a))))) (q (q (q (q (w 0xcec03b4027867a 0x189431580c38c6a 0xec013833d03be 0x1d603a863a818b) (w 0x3c02783cf0441 0x27405580a7001a 0x9c413c8aa704a6 0x5a60d781d50e42)) (q (w 0x1594415850b0fb5 0xc3400d816902e7 0x4e402682688373 0x205406d858b0c42) (w 0x6e41fe83ff02d2 0x18d40d78075061a 0x1894318862b0c52 0xec1de801b0a52))) (q (q (w 0x3160628027067a 0x1d631280750c69 0x2ac0b4c8f9044d 0x18a429281d5024e) (w 0x18d400681af0676 0x25c04c80750c4a 0xec00d8027018a 0x49c0414027867a)) (q (w 0xcf41c780268107 0x3160ae8756804f 0x5320dcc0ab0331 0x71c489804103de) (w 0x92c53384bb0686 0x1ccc22b85650eae 0x166c1de8965018a 0x142454587fc8383)))) (q (q (q (w 0x1ccc22b81c10a02 0x166c1de8965018a 0xec19e801b06de 0x1dc31540c5804e) (w 0x31401d833d03be 0x158417b807880ef 0x1e20e0c6fb1562 0x142c175836d00e6)) (q (w 0x33c30f806b0382 0x9cc399819d0366 0x924123872111be 0x18c431a83bd02e6) (w 0x16c30f417384ae 0x237c0ce81b30292 0xdd20e0c1f503e2 0xb6406382db019e))) (q (q (w 0x11415983c3079e 0x1f7c46c86c70092 0x7042b2852f0a7a 0x25c04c800d0242) (w 0xef400d825702e6 0x18d4315830d004e 0x1dc062803b067a 0x1f6404b88a4808b)) (q (w 0x11431481990fae 0x9c01d801b0a92 0xd74039836c808b 0x17c1fe800d00f2) (w 0x5340f7815080bf 0x22dc02d805e80e7 0x6cc067861f00d6 0x1c8446f8273033a)))))) (q (q (q (q (q (w 0x17e12b83bd0492 0x1a9417682f700f9 0xd4434b81130ace 0x1c612b807080f3) (w 0xeba063ca0100ed 0x2a0446684db108e 0x1e434b813e8227 0x159c23981130942)) (q (w 0x2a1c2e5407986a2 0x82c038800d0142 0x1fd421381c903b2 0x11cc540839904ae) (w 0x6c289836d0fde 0x4b401d833d077a 0x187a038c077004e 0xd4403c85670f76))) (q (q (w 0xef400d80710286 0x18d402f830d0c62 0x11412b862b018a 0xcf401d802700ee) (w 0x7f2038c0c7019e 0x1bcc53081c90276 0x17c03881050236 0xec19e801b0c6a)) (q (w 0x1dc02280c5004e 0x6741fe80cc80bf 0x187c02d806911be 0x2640068a0101a2) (w 0xec19e805f012e 0x1160228077004e 0xec2a487d90c51 0x3202fc045004e)))) (q (q (q (w 0x25c04c86290372 0xec00d804500be 0x14944e04027804e 0x9a022c11f0452) (w 0x159a013c33d071e 0x17e2868513111a 0x1a62b3841b03f9 0x17e40a805f03f1)) (q (w 0x248c01585530845 0x2b0456d402b849e 0x101c549844b0916 0x1de19d863480e3) (w 0xec0ef80c30c49 0x166c0384079867a 0x9c00d872100f2 0x1e619e803b077a))) (q (q (w 0x14a4100823500be 0x9c19e803b077a 0xf0c04680c880bf 0x3c147804f06da) (w 0x27405380ab001a 0x93c129806f154e 0x75413c8271019e 0x18a40d7830d0a4a)) (q (w 0x101c1b7863500ea 0xef4038803b0c4a 0x17c00d8027067a 0x13e01d8721048e) (w 0x492037c0ff1371 0x32038c63f03aa 0x7543b2808d92a2 0x9c20386290a4a))))) (q (q (q (w 0x1554037801b0076 0x101c390804f0aba 0x17c00d80270076 0x1d94420800c809f) (w 0x57c29f8261114e 0x18fc038852503aa 0x1c600d8027080e 0x171c002807f0119)) (q (w 0x18a4213817b022e 0x11cc20b87ea80ff 0x1fc0af853f0ace 0x4cc0298051020a) (w 0x6bc29281d50272 0x6c20386350c52 0x1c406d83bd11f6 0xec01380fd01fe))) (q (q (w 0x17c027881500a7 0x13e19e803b0a52 0x23ec03a80770c49 0xcf401383bd00f2) (w 0x48c3d889ae80bf 0x1c84314800d0a4a 0x9c20381ed03e2 0xec04c80970036)) (q (w 0x1b4015822680e3 0x14940ea81270156 0x14a43148053001a 0x1d404c8097080e) (w 0x13c02f807111f6 0x9c1de801b0076 0x15c62b067a 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,216055242866692),(8,26391030702085),(10,31133049948873632766033936),(13,139103656943703),(14,62871669684270893737582734),(17,139103724535895),(18,98967322140813),(19,139103522725975),(21,1139520668162793559),(25,77078356174457215312994377),(29,139100301500503),(32,963883583378350217),(33,69521425837986203972141206),(34,1040435979809628329),(35,1121500773102297223),(44,391843407506776071),(48,1076416942367760457),(52,5132068668962635935038549425275028),(55,1062975421308903557),(57,70124671222156655263531144),(61,33854018585804027250196524),(65,9076838520244908998791),(71,7748447747163028619411),(81,139101710786647),(89,9187550532977523703905),(90,7584096297),(92,51682885427219),(94,1139543212379906212),(96,4058747614811174461495),(101,633902376145377837557194760230),(105,9664471073),(114,1139543212245655721),(118,554003234219024457),(119,30225285519868054475153412),(121,70126220793698691430146184),(129,77078356174455570743861416),(132,54432134520902),(136,56630687752199),(138,1085469776657350801),(149,572025878461669447),(151,3800421132488084480022),(162,1148555360443424943),(163,1085493418036633764),(169,69822142816288),(171,4648863265240792809516),(180,9076622340864584368176),(186,8892402627796626940069),(194,2555860939762476901350322098241609),(197,105015844151468),(198,594274089346039146732810502280),(201,56628540219439),(208,139100301344855),(209,2587126029899132687973755186663384374950854660),(212,4685981958111276752969),(216,5030631862141673035567899817091089),(225,1040432681274671254),(226,131953274978448),(227,1071984270166769830),(258,2089303609785568735818189971275780),(264,347130055963089089278365805808703210094761),(265,9335097462319832735945),(266,77078097640790622163222678),(268,3691421732),(270,855785096552431766),(274,9076653868811761819798),(281,1126035161941237938),(289,1108009767241474203),(290,2751725585),(302,8375677594009993519254),(303,55528894382125),(305,140200551833772),(311,30240126902313),(314,8486529142455089422377),(321,8449545644995675234440),(325,8560320698774204096645),(328,1153061709319905463),(331,463924644064911433),(333,1153061709319971057),(336,9408979025202968740044),(337,8486529204584812183639),(338,1153061709319733439),(340,1153061708514320556),(344,74357129229057803783684231),(349,1035950524204638342),(357,9187518997881305768086),(360,224306412503116),(370,4989943235330579381096770515427401),(372,76473745654669071571763384),(375,1153060606586691772),(377,4649079440771954163756),(387,38387453479846891496267846),(389,224854020571180),(390,572019280922140745),(394,563012083211083824),(398,5172633493308612027649046307143830),(399,11275214945),(404,53331481927712),(406,77380587629366378084737121),(414,139103254290519),(416,16322454144871829971550214),(418,3800421132487614603286),(419,222108932562976),(421,1153060609539842174),(431,9076816018191838306482),(450,122608969900183),(465,633902376145341804362129260566),(480,138553499295951),(483,1824027674583752780),(490,4649011904371877331020),(497,1148540514956067020),(518,29140078297108),(519,4169401057655868809248),(541,9335097462319832735908),(545,1148554810352246968),(547,1148557009912176828),(554,62128917159968),(564,59926940893229),(567,252556392699817353217094893574),(579,37480832969667857997201457),(590,626473226597592430477972045996),(602,38085258954455229361668140),(607,77380661434357071029395637),(612,1076416942569087049),(647,124809335308436),(661,109960826789897),(687,463926291520200745),(700,68727060865060),(708,1153061708313116862),(720,1153058409308151977),(722,77380661420846272550281435),(723,83019436843078),(724,213858904293420),(725,828762948898160788),(726,218254266122244),(727,9187519006128850985095),(728,222652312633348),(729,224851335888900),(730,9076626847213997441172),(733,3350793),(735,3252503),(740,3252519),(742,3350823),(743,216057927548972),(744,33853465129440271045066768),(745,217707194990636),(747,222105241501740),(748,9408668240540568223894),(751,3350833),(752,9408947493957323702462),(753,8523251547150365327510),(754,3252549),(755,3318085),(759,3318087),(760,4989928379747691696418005302566985),(762,222657145061452),(763,217709342736460),(764,3318111),(765,616563963369094323335022846103),(766,55529901039657),(767,9408979023553701462238),(770,463918595878494230),(771,1955562061586669551620),(772,222109872562208),(778,8560329705973257527462),(780,8560329705973257527465),(781,77380144857964065217847501),(784,1080973871395708964),(785,3020234784),(807,34155733477830426154688544),(808,4685936917166730846263),(809,609122116668293301240171143188),(810,11953940563712092479558),(828,131949449314400),(837,463922444504809545),(839,100615448477828),(840,69827377741886),(842,463922444504735766),(843,1071984270166614182),(847,51682885394454),(848,34088551882774),(851,62129655382057),(852,1148557009912430812),(854,60480052568134),(855,2039880),(856,983112),(858,192970331111500),(861,17114325164),(862,1148519072331514006),(863,68725986951200),(865,3959857172),(869,243207025469734916),(871,3320765255823988736044),(872,77077913330979720920457388),(874,572010484829126688),(875,8781695141206178586793),(877,1148557009912398008),(878,69825498669118),(881,7932928714643804045462),(882,3691421716),(883,8389607521),(884,12147925126),(885,68727060865116),(887,8523849820),(888,136901613240372),(889,69822679760934),(890,55528894382121),(891,7584096273),(892,1044961022799585444),(894,8389361715),(895,9224412492627606724791),(896,572010484829143110),(897,508960090515644448),(898,4685981954812271992864),(899,572019281593294921),(900,201766424133708),(901,33854018585810625662386222),(902,108307264643142),(903,633901773380059428511499591721),(904,4685936918815998140457),(905,9445881522749001547998),(906,34088551882790),(907,846777897297813668),(910,633898146676441616215547707565),(911,9445818464106941382829),(912,139100905971886),(913,140204578291884),(914,454892702644117542),(915,810742502202318997),(916,62125158744072),(917,68727664943149),(918,4686036011753440526385),(919,7583637536),(920,127008962584740),(921,1040433780048076967),(923,1139536614974398628),(924,68727060865092),(926,900812295524917382),(927,828761849185280148),(928,436892599463739424),(929,1121500773102297238),(932,9408965512754617868478),(933,9445881522749001547966),(934,38387896282777701094899756),(935,1044961022799282309),(936,16846266557),(938,454892702174330888),(940,68725651185684),(943,121502545084448),(944,572010484829044787),(946,1126035161940942995),(947,1148553160883421371),(948,4649007398023202455628),(949,67626274054214),(950,2039904),(951,1148554809681158351),(952,1153058409375260853),(953,1148555906038276244),(954,9445818464106941358256),(955,495452589698629654),(957,1121523316177813670),(958,77077544414117043620905126),(959,30225101070441715888963590),(960,9445881518899301171379),(963,1144046262788087982),(964,38387490413869084560539692),(965,463922444504735782),(966,8781695141208258961583),(967,495452588557656105),(968,67627347927110),(969,69827377872990),(970,68727664943205),(972,56631426015279),(973,436900845800841257),(974,9445872513900143747260),(975,9076843046387410083975),(976,572025879736934494),(977,9445881518900173889726),(980,69827377856604),(982,4058747614811375722537),(983,8449437547608159715461),(984,9076874545743393079471),(985,99516138307731),(986,8523251547150365401238),(990,56631627399206),(991,463926292795432998),(994,8892375604550803497161),(995,9076870068535266418886),(996,69827377872958),(997,77380661402831873436532908),(998,9445881516150925017260),(1000,9445881518899099713708),(1006,563012082606710825),(1008,846777897163571333),(1009,508960089106317320),(1011,31131979875570177766735876),(1018,47832917008403),(1019,69825498669088),(1020,75264155698159163523276841),(1024,463924642386993193),(1028,130299712094288),(1029,69827377897573),(1030,563003834994483255),(1031,8389361723),(1032,508963389318750249),(1033,69827176046639),(1034,9150431836806961201300),(1035,1139542110049312935),(1036,572013782222954537),(1037,118209782145156),(1038,72846562344937013135351984),(1040,59380540940324),(1041,52232104517700),(1042,77380661380308928101482672),(1043,59380540940356),(1044,968378385771675814),(1046,33853944789819433645621292),(1050,120960709066900),(1053,68727664844845),(1054,8523309088),(1055,68725651120160),(1058,29140078370836),(1060,1148550411231920273),(1061,1148557009375109293),(1062,1085494518219399313),(1063,33853944789827131569438764),(1066,8892375605650314944687),(1067,68726255485005),(1068,1108007568553853078),(1069,1040433780786299047),(1070,16980353230),(1073,69827377741879),(1074,16106463264),(1075,8389402718),(1076,9408961006405741690977),(1077,633902378211985201893505482950),(1078,69827243204646),(1079,436900846203641888),(1080,77078356174462170833584300),(1081,122602056712224),(1082,609136625549358428175966994566),(1083,1144052860663341242),(1084,56628540227631),(1085,1153061709319905485),(1088,56631426162767),(1091,15905824860),(1092,8389361747),(1099,9335178527112722612397),(1100,8892375604550803300525),(1101,1153058409308160169),(1102,1085497268072390820),(1103,9445854497302611009720),(1104,55529028624425),(1105,1121526065091354820),(1106,100615448576132),(1107,12282159236),(1109,1121527164602982497),(1110,1153058409308528824),(1112,9224480049372071608498),(1113,9445881516150320775343),(1114,1130507972356915350),(1116,77077913344508114605703313),(1118,9076883578784056991945),(1119,9408884439714182586569),(1120,9445881521099398504670),(1121,9445881514501254799550),(1122,9445881516150522241214),(1123,1067452079008948356),(1124,1153061708313141438),(1125,1153061708514320574),(1127,131398552535110),(1128,9076838537839242788999),(1129,5192923331761462132468469508546741),(1130,572013781216305193),(1131,572025878663061559),(1133,393233),(1134,1040457421158686884),(1135,8523276336),(1138,62129789542417),(1139,1135039063399170237),(1140,62129789599785),(1143,794686),(1144,8707908164913420738729),(1145,70126147096801536703266948),(1146,27203708975707366946603028),(1147,1148518522240155798),(1150,7932955736241568268438),(1151,1148557009375502556),(1152,9335174032860353724600),(1154,8523224525002509721750),(1155,1139547611097522360),(1157,1031424932129874068),(1158,255032272667680624427061526532),(1159,626473528497010444405973524628),(1162,8523251547150365376678),(1163,1148550411634647238),(1164,1837528577726980174),(1165,125908712800453),(1166,88859848212345678522023942),(1167,1040457421293019305),(1168,4612235519709502054470),(1170,9445872513898734149806),(1171,309521885564075998830773026822),(1172,8449626711987856973988),(1173,16617114660564635238629881849370001412),(1174,563000534513369133),(1175,391858251249369095),(1179,9335097462319832539309),(1181,490936345016475718),(1183,9408961009155191931064),(1184,572025879535558743),(1185,1044962122512277637),(1186,1031445275041407124),(1188,1148554810352263394),(1190,138003474841748),(1191,9224493560170953719986),(1193,1153058409375260841),(1194,8560118009301034123397),(1195,3800484190580187258921),(1197,495452590436966473),(1198,495452590638293065),(1200,66496380738436621734060102),(1205,8117513258868225253510),(1206,47832447107091),(1207,4685936918815998287894),(1208,1148557009912447198),(1209,62127776063527),(1210,38386900045993434027507756),(1211,1764713253186938012756388855562244),(1212,140204712927415),(1215,2039894),(1216,983126),(1217,30829305680793252013326340),(1218,463924642588180487),(1220,9187564043773250863158),(1221,71939646596753318401589398),(1222,8523251547150365376551),(1225,77380439978821254500040758),(1227,508967237542551600),(1229,222105040134176),(1230,139103053660364),(1235,110621398517234025747824702),(1236,9408965508355497320620),(1237,572025879736934462),(1238,1148550411634647206),(1240,37783101318059662709833774),(1241,495452589698654259),(1242,9445881521099398504638),(1243,4827785482278566801817606686490711),(1244,1062975421308764293),(1247,9408965512754617917630),(1249,572013783363805225),(1251,900782055263838256),(1252,4685936917166730846270),(1253,31131795439656287464644612),(1255,3800452665382795665449),(1257,34156250045217882449068076),(1258,8523849836),(1260,4685981958111746515017),(1261,495452590168531017),(1263,7583809577),(1264,3959857188),(1266,572024229798355023),(1267,572013783632502857),(1268,2140043011473245519876),(1271,8523726907),(1273,68726725271643),(1274,8389492795),(1275,391858251249393671),(1276,490947889351532594),(1278,62129789599789),(1280,8523276320),(1281,30829748429675369062522886),(1282,563017031214809165),(1283,222109872152620),(1284,119989097577945141587787799),(1286,67627347927078),(1287,74357498236005667501957255),(1288,6510313552),(1289,27203708975712865108738092),(1291,34088551882793),(1292,62128782958640),(1294,77682892871240829436764310),(1295,9408924975959052632247),(1298,62129655382033),(1299,55528894308372),(1305,10847144930335655264275),(1306,490917101146767368),(1307,9408695262138332397718),(1308,9335137994714801275044),(1309,68726725247027),(1310,77078356138427326098120900),(1311,391853304319385607),(1313,1085497268072390852),(1315,6241632277),(1316,243207025671061508),(1317,855785096552431751),(1318,222105577119788),(1319,1085493417432424617),(1320,360328107061862407),(1321,1153061708514443439),(1322,9408979020803647176885),(1324,8254824484),(1325,30225433125349140077887494),(1326,68725651185700),(1327,391858252457369607),(1328,9334881263145949929620),(1329,1153061707239112815),(1330,1040457421158785193),(1331,132503634845865),(1333,1031427681043259561),(1334,12819292332),(1335,9445872513898734067886),(1336,114903864606728),(1337,9408915964911775596741),(1340,1139540463332327612),(1342,8523825199),(1345,418877101442646084),(1346,628947897750361596845895303334),(1348,9335097462319832473769),(1349,74357830281905344559308966),(1352,490934695480574020),(1355,62129655373872),(1357,77077839584549018143350918),(1358,1112516666678870180),(1359,636378257774015576790543966358),(1360,74356280539203979342659716),(1362,4685936918815998361673),(1364,8560226109437797523465),(1366,72846340961463739788607638),(1367,8818584118607547416748),(1378,38387896242240906133602348),(1383,9408884439714383716527),(1385,29140413947945),(1386,328789163828887559),(1388,224857711657009),(1391,9224371956933029675195),(1392,1843272),(1395,178674867822636)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2739457,get4 s2739457 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2739457 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x532027c04d14e1 0x57c3cf8697031e 0x13c00e40538e66 0x187c0ce806b00e6) (w 0x9cc06780d104e2 0x299413d863b04ae 0x114454482470e66 0x763908629080e)) (q (w 0x7640eb80530019 0x74034404f8a0e 0x1cdc1de890b121e 0xcf4072841f0422) (w 0xec07c8a65009e 0xac22889431512 0x14e00d8027080e 0x156400e85250a29))) (q (q (w 0x2a2407c804f083e 0x53200ec40708a2 0x3440ce861f00b6 0x18ec12b827304e2) (w 0x18a4090845101f2 0xd94006801d14d6 0x3941088053012e 0x1cdc5328a891286)) (q (w 0x114420380f9083e 0x9c19e802b0076 0x6e051862b0036 0xbec13c8355090d) (w 0x18aa00ec0d5154a 0x6a2013c62504ea 0xa4432d402b8796 0x18da01dc29b0036)))) (q (q (q (w 0x2d431a404f8036 0x9c01d862500a7 0x16a42ed40278c5e 0x7416c403b836a) (w 0x9f438783b9077e 0x2084209847304f6 0x18c431d840501c6 0x189431984d10a92)) (q (w 0x18ec0158634803b 0x7600e863300bf 0x18ba034c9d90cf1 0x17a00ec027003a) (w 0x9e31b858f0b32 0x17e319801d0036 0x163c2cc80690cf9 0x17c33b86750cf6))) (q (q (w 0x189c315801b003a 0x17e1c88636803b 0x7600e80698036 0x18a40ea851b0be1) (w 0xd2c1e587110de2 0x1894027862f0c62 0xa8a035c01d03be 0x13c235801d0ee2)) (q (w 0x9c317401d80d6 0x18ac319801b003a 0xf2c3cd401d80d2 0x8c48381df0de2) (w 0x18bc00e86250c56 0x13c2cc834b009e 0x18d4019863a804f 0x74013804f0c56))))) (q (q (q (q (w 0x1c1c31a401d8c5e 0x18bc013801d0c56 0x7600d86370722 0x2844c180eb03c1) (w 0x72c38a87f50416 0xce1e58650804f 0x65421e83170995 0x162428588b5070e)) (q (w 0x264a034c5210b0e 0x1ae22c822d143a 0x1eba036c1af09b5 0x12e43e340718132) (w 0x1d62cc832c80e7 0x1532009c0130265 0xeac2fb407788e6 0xbfc08440798b5a))) (q (q (w 0xec4375407f9102 0x10fc0258128811b 0x12c11340a38882 0x101c42d8448816b) (w 0xf3425485768187 0x245c02589ac818b 0x31e19a81b08097 0x336185860f0911)) (q (w 0x262a072c44d0841 0x56409185e3032e 0x13dc03b842481d7 0x1de0f381e301b6) (w 0x32e14c80cb0865 0x4261aa839706f1 0xf4a089c2e31505 0x6bc18a41178d6a)))) (q (q (q (w 0x4ee06a8a00824b 0x4fe29d85910f39 0x1b3a08bc4ad022d 0x17740da41438606) (w 0x5ee14e85ac82e7 0x14c412b872d11bd 0x10fc0ca84cc8333 0x3a452c4195888a)) (q (w 0x27cc1bc41a98e56 0x13d41be41b186aa 0x14541d082d88373 0x239a0e0c407055e) (w 0x1bc40a84210896 0x101c485828f01fe 0x7bc3a8842283db 0x1ecc1ae82428423))) (q (q (w 0x8ce2a082328443 0x91211ec6fd0de9 0xabc03940d781ae 0x9160d7899680e7) (w 0x1174125c48d0839 0x24742e6891884c3 0x9d60b2827884d3 0x392148c4070c29)) (q (w 0x165c41240e5880e 0xace1d88a108547 0x262a16ec4a11191 0x3ae1c080eb0f0e) (w 0x2ca04dc0070135 0x137a175c5170f46 0x148c03941a7834e 0xbb62468a4280e7)))))) (q (q (q (q (q (w 0xada188c19d09d5 0x290a18ac9170096 0x179432a4327891e 0xf9c28f85fe865b) (w 0x112c039432f897a 0x15c418282c080e7 0x21ea182c3cd0646 0xd415343238b22)) (q (w 0x88a01ac2c1058e 0xa9e29381dd0152 0xa0e02e82ab0505 0x20d204dc00b0135) (w 0x65c389428f851e 0xaae29d8587124a 0x2b415842c78b22 0xac60cb84cc815b))) (q (q (w 0x62a03fc2fd00fd 0x2b4a0c5c23b02da 0x18d211dc72b09ee 0x13ba063c625018e) (w 0x4141878137033a 0x26b425b8597056e 0xcc622589170096 0x290c19bc47313a9)) (q (w 0x2b7a161c2c304f6 0x1e4c0af891b0786 0x12ec25c848f06ce 0x108428085050942) (w 0x36c22281c7113a 0x6b409b8139020a 0xcc431d82c30526 0x31c29584070896)))) (q (q (q (w 0x18e4312861f0c62 0xe2431686370036 0x31e1c8838f0c56 0x4e629282ad141d) (w 0x7540fc8217011d 0x71e0cb8226811f 0xb0e29281230f1a 0x2a416c87c5056d)) (q (w 0x110411383170f0e 0x9042a2800b0c2a 0x7541ae85150e46 0x56c0ae8525080e) (w 0xcc404b808e8663 0xd7428a8243047e 0x23e0ea84070a4a 0x5e4121c09703f9))) (q (q (w 0x48c0af80fd083e 0xcc604781d5080e 0x15fc20f848f0561 0x88c28a815f03e6) (w 0x21c04482c3044e 0x185418b808f03aa 0x149420383310882 0x107c0bc81fc8113)) (q (w 0x14f416c41f381fa 0x21dc4b542138426 0x22c15b85150426 0x57c56782c30152) (w 0x110418b808903e6 0x2c04783310c2a 0x2260ea84070a4a 0xd6c48d824b05b1))))) (q (q (q (q (w 0x12411382410a2a 0x57c0ea843d056e 0x149420388551132 0x1d3c006408b8972) (w 0x84e07f800c811f 0x92e093808f811e 0x101c044808b088a 0x92c220408b8a4a)) (q (w 0x92e2928089080e 0x3f40f983650841 0x1e1c2bf82630a2a 0x185402482c3044e) (w 0x754203808f024e 0x7ce12585250112 0x22c09c828b0019 0x224203824b03e6))) (q (q (w 0x101c044808e8117 0x149415a8a0e8113 0x226203808b0112 0x126c24b82630a8d) (w 0x1a3a045c2d50482 0x3f453682270092 0x18d209cc1d501fe 0xe520f9c0890896)) (q (w 0x29c05b80c901b2 0xb5c18c819b038a 0x89c1c28049056e 0x113c0ea815d04ce) (w 0x149421a8451089a 0x2de044844b0872 0xadc16981ed0d1d 0x87c11381f10092)))) (q (q (q (w 0x1494226844f03aa 0x22405b87210872 0x3260d78624816f 0x114405b824f04e2) (w 0x32205bc1f30112 0x3260f9808908a2 0xdb41fd80670319 0x3f439e83950c42)) (q (w 0x7f40f680db0832 0x1ba41a982d3061e 0x274024837d056e 0x6c149844d03aa) (w 0x114422580b70c4a 0x7540b48089089e 0x32429280890872 0x18b4044844d0c6e))) (q (q (w 0x2de09c842280cf 0x1bc1cf82f505b1 0x22c05b40c9851e 0x1ecc47e81c1051a) (w 0x1454064800d0152 0xad415783590dd2 0x101c292843900ce 0x151a033c08903aa)) (q (w 0xa341b683bf07d6 0xb62045c3a106b2 0xe1c1d0808b07d2 0x19c05487b30442) (w 0x101c0ea83590a2a 0xbd4473408b8a4a 0x3fc03781fd0aae 0x15f415840a9851e))))))) (q (q (q (q (q (q (w 0xe1c22488fd0636 0x2de29280b1024e 0x22a054c0990151 0x2dc054800d012e) (w 0x101c29283590a2a 0x19c044844b03aa 0x3f412481fc8117 0x30c09181c68153)) (q (w 0x19c0ea852502be 0xffc03e80c6816f 0xfb42c485a307fa 0x108c48d826b0986) (w 0x5e40b6817700ca 0x3f405481fd0a8e 0x1ecc11083a1016e 0x112c22781d50816))) (q (q (w 0x240448451089a 0x14943b280970016 0x1ec40614009880e 0x22032c23f02be) (w 0x150c3be4009814e 0x151c16b84cc80fb 0x31c2a08a72818f 0x1bc00681270892)) (q (w 0x3f40fe81790422 0x101c292815902b6 0x19c044844b03aa 0x7b445240c78012) (w 0x2405b854705aa 0x149420381d50a2a 0x2292064c089089a 0x7f411380d981fe)))) (q (q (q (w 0x1f4064823f0482 0x75428a800900ce 0x7f203ec525080e 0x49c061823f0426) (w 0x224063807d086e 0x75428a800900ce 0xdb203ec525080e 0x131c48d82d9077e)) (q (w 0x14fc05480c302be 0x1454033807d0a7a 0x1f6292840703aa 0x1f439f806503f1) (w 0x75420385250a2a 0x1cdc16c406580ce 0x1f61ad81ef049a 0x131c03e80d903f9))) (q (q (w 0x30c05b815f0f62 0x19c0ea84070a4a 0x20a032c0650012 0x1ca431a407d8a4a) (w 0x149411381050c4a 0x3fc17b802d009a 0x1f4006806f08a2 0x101c225800903aa)) (q (w 0x24a2016c089051a 0x98c03e408381fa 0x49c22480a9899a 0x22422581d50a4a) (w 0x1940ae82d300ce 0x30e203828d0106 0x1284312806d0c69 0x29b401682170892))))) (q (q (q (q (w 0x3403787af08e6 0x11440ea85250186 0x2403380890896 0xb6203828d0106) (w 0x1b60ea815d0151 0x112403680ab016d 0xb404c800d024e 0x19c044844b0a4a)) (q (w 0xa3404182d30012 0x8cc16c402d880e 0x93c03e406d8986 0x18ec00d86390f92) (w 0x22422686370c5a 0x112403684a10116 0x7540168067024e 0x192033c525080e))) (q (q (w 0x7b40fe8499048e 0x3404c80ff00de 0x754203802d00ce 0x260048089089a) (w 0xff447b826b0f01 0x872016c3bb05f2 0xd641c38581046e 0x113c3bd802d072a)) (q (w 0x49c2928449088a 0x242038423004a 0x2ac16c891b123e 0x76c03e4025801a) (w 0x9424d815f04c6 0x101c2928449098a 0x9600682d9024e 0x57a016c91b0839)))) (q (q (q (w 0x237456780f5042a 0x1af2032c52508a2 0x2448d8065046e 0x941c881270092) (w 0x231c4514065801a 0xe54165891b01ca 0xab415a800900ca 0x9600680250092)) (q (w 0x89c10e81d5046d 0xc241cb870a80cb 0x15d42b9818109aa 0x14c42a682e704e2) (w 0x6b446d40678dde 0x1be144832680db 0x15440bf82e10d9d 0x20fc407827904e6))) (q (q (w 0x269c173870880fb 0xe5c29886ef0a9a 0x1a4418485310a9e 0x13f452f40838f92) (w 0x13cc467858c8113 0x9fc548408b8a5e 0x175c08985b10f52 0x1532054c4af0f12)) (q (w 0x82205bc27102ca 0xdcc0e8880d0852 0x1fd409783cf0152 0x30e08882990d22) (w 0x2e434583550151 0x444061825b0ade 0xa0416040a98532 0x17d41868301090a)))))) (q (q (q (q (q (w 0x1ea4170893a8187 0x29442d640c78226 0xd5c36780c30602 0x1e4c1bf837906aa) (w 0xc2c2e989750c1e 0x61c3c940c38bae 0x164425f40c98d22 0x4be14382ec81b3)) (q (w 0x4e62cb85410b49 0x56629082630f95 0x142439181890881 0xe5c2a7415b8a3a) (w 0xc0c095415d8a66 0x5a605f86ee8257 0x5b618082ff0f25 0x5de0c181870865))) (q (q (w 0xbaa0bcc8790409 0x161a0c4c595096e 0x16ca0c6c54107ca 0x354207419b81c2) (w 0x25144b58726835b 0x7160ea86e28383 0x3220e3c48313a9 0x6fc08a40c98796)) (q (w 0x6fe27d8800822b 0x8040358381123d 0x1842c2406b8ad6 0x2752030c5090806) (w 0x1c8c37f41db84ea 0x14ec2d141ed82be 0x7ce03f82d083e3 0x1f61d8807d07f1)))) (q (q (q (w 0x9dc0be81810865 0x11f40d341f982ee 0x1f606a807c834f 0x12dc203844b0145) (w 0x21b42b940a38a3a 0x8e2102c2570216 0x84629c81d104b6 0x84e203844b1131)) (q (w 0x287a02cc08900b1 0x6c3304089896e 0x85e1f383e2842b 0x1a1a110c7730c4d) (w 0xf410e42338036 0x59c0f34239807e 0xe944a2416793aa 0x90600d866a847f))) (q (q (w 0x12844bf89410c75 0x101c4a4844d0166 0x1fe432142478c72 0x1ac412286248497) (w 0x2cc25085290c6a 0x2ce123844d080e 0x2cc123c5fb0595 0x2ce1c68393080e)) (q (w 0x247c123806b01d5 0x1134203822d023e 0x1ac125866080d7 0x2405980230cda) (w 0x1d43148393071a 0x167a035c6290166 0x153203ac6690046 0xe744a740b389ee))))) (q (q (q (q (w 0x1ac3b640eb8a8a 0x18641c0824680d7 0x15ec10f82478a22 0x47c1168519153e) (w 0x872125c45912a6 0x8b428c821f048e 0x1982123c459023e 0x1d4011866d132e)) (q (w 0x5ac24e40758b3e 0x1d453081f706d2 0x62c1c8819d0b3e 0xb4c2508953045a) (w 0x186428885090562 0x92c12381970f0e 0xe3422c806b0726 0x54401e868e80eb))) (q (q (w 0x241408f807512aa 0x65c3c386190a22 0x11641c9824b048e 0x8c3164075845a) (w 0x1cfc1c8859f02a3 0x3cc5368aa1003e 0x91c1c08953014e 0x146422c822d0726)) (q (w 0x1b5c4c5869704d6 0x47c1c9824700ea 0x7e3148459045a 0x78a03ac3c70c11) (w 0x8c32140b38166 0x3cc046864a81e7 0x191c31a838d03be 0x3ce00f806b00a6)))) (q (q (q (w 0xe4c31587050c75 0xaca0b5c97f01aa 0x23433181978666 0x5ac08186390726) (w 0x7c03580f30c4e 0xe4431786350c52 0x3ce2d08628803f 0x7c229877102a1)) (q (w 0x40e1c686390c52 0x1ac31883b10479 0x1dc431380f30c4a 0x40c00f84530c52) (w 0xa54061406b8eda 0x166431c40f38e9a 0x54600f806b0207 0x25fc0b5c3cb10cd))) (q (q (w 0x165431d81510eda 0x90a00fc01f00d6 0x299c3ba406b83b2 0xf941f6826505b2) (w 0x165425b88690312 0x15420a8c4590c6a 0xd1a0c4c3ad08f6 0xf140c485f501aa)) (q (w 0x18c0d141898792 0x954128819d0356 0x1c0c13982790c56 0x78c0f0801701b6) (w 0x1bdc30f80d50396 0x18ec0a884590312 0x2343184063803e 0x18e2b580628313)))))))) (q (q (q (q (q (q (q (w 0x1544318847311e1 0x189c22c83b1011a 0x235c00f406380c6 0xe3431680630c76) (w 0x2361c8862f00c7 0x163c06a86d50c75 0x18b4199808d0c72 0x226c1c9862b071a)) (q (w 0x18e2046c3910c5e 0x1654480863b02d6 0x226c28c808d0c6a 0x18bc22c838d0c5a) (w 0x5f4013408d8722 0x54446b863a804f 0x14c43734151803e 0x13440a8897e8347))) (q (q (w 0x18e4011898082a3 0x546117852902a2 0x18e2011c02312fd 0x54431a802300c6) (w 0x16c2011c76d045e 0x97c52680a1002e 0x8344b681e103c6 0x232031c1cb0e2a)) (q (w 0x95425a40238046 0x130c461408d84ae 0x5460d789c68143 0x6ae3b68023063d) (w 0x18ec43483c310cd 0x18d400f876d11ae 0x285a0d5c1ab0c5a 0xe340d541f784ae)))) (q (q (q (w 0x75c07582d88357 0x1c84537815f088e 0x1b6c2628231126e 0x22ac3b7853b0b1e) (w 0x18c431c8407089a 0x1db4011801f0402 0xd9c07240eb8356 0x8c41b0894f03d2)) (q (w 0x7c01188ad0402 0x914164862a83d3 0x7bc40b80e50ef6 0x234c31a81e90aca) (w 0x101c0d586390c4a 0x1db445584a1089a 0x7c10088ad0462 0x14fc55741e98046))) (q (q (w 0x1db445581e90a7a 0x8044568231126e 0x6ac31c8023003e 0xbba0f4c407089a) (w 0x125c21d88a303de 0x804456823103d2 0x6ac31c8023003e 0xb20f4c44d080e)) (q (w 0x101c16982d5092e 0x7be0d58639089a 0xd6c45881eb0acd 0x5420f5c53d0772) (w 0x128401186250512 0x166431a876d1156 0x8360d5863903d2 0x18ac2d7835b0381))))) (q (q (q (q (w 0xb5c2668195048a 0x18d422684070a32 0x128401186250b32 0x156c072876d1156) (w 0x834451849903d2 0x542072c1ab0c72 0x2a1443a803f059a 0xb6426383170626)) (q (w 0x18d40f7820d01ca 0x22ac25081e90b32 0x18c431c8407089a 0x1db410085190c4a) (w 0x7c07581ab0046 0x3962c782aa803f 0x14a431c801d1301 0x7c20581ab0046))) (q (q (w 0x11a42a6401d8726 0x8e1178626803f 0x3ae23a847b0ca9 0x16b43bf84810bed) (w 0x14cc0498095125e 0x153c372855109ea 0x1daa0a8c1cb125a 0x6560a8854f05fa)) (q (w 0x281a0d5c7e10c4d 0xec43ac41db83b6 0x7be3a1862683d3 0x23d20ecc1d90c4d) (w 0x9cc13c817f081a 0x83627e801e82ff 0x632117c5951195 0x204c26e424384d6)))) (q (q (q (w 0x58c52c42458956 0x91e13a82790a9a 0x189a125c3a51091 0x7ec31340f181e2) (w 0x8ae115862683f7 0x189a0fec1fd0c4d 0x25c31341ff83fe 0x26604c8626812f)) (q (w 0x189a07bc0f70c4d 0x75431342298452 0x75e0eb862683ab 0x189a07cc0f90c4d) (w 0x3fc31340fd81fa 0x8de0ef823681ff 0x402118c1df0461 0x7d4313410183be))) (q (q (w 0x926124862683eb 0x189a126c7170c4d 0x1c84313425b8b6a 0x996425862684bf) (w 0x23ca023c0470c4d 0x242c313426783be 0x9fe2d5862684eb 0x189a156c6e90c4d)) (q (w 0x1ed43134225844a 0xace36886268563 0x189a15aca550c4d 0xa2c31342b794d6) (w 0x36606c86268517 0x682022c0450c4d 0x29bc31341a183be 0x2600486268587)))))) (q (q (q (q (q (w 0x26a047c08f0c4d 0x1c4313409b83be 0x7160e2862680e3 0x189a035c06b0c4d) (w 0x7ac31341df8426 0x16340f8858883d7 0xec40a841f18a3a 0xf240ca83f282a3)) (q (w 0x18d20a8c3b102a2 0x21620cac6310e72 0x1bbc31c42138a3e 0x1a441d581168593) (w 0x1bba08bc6ef0f92 0x82208bc1170766 0x5944ea41bf837e 0x6fa104c0dd0266))) (q (q (w 0x298c3c741bf8216 0x28d2165c1bf049e 0x117c20e42d381ba 0x1212143c287091a) (w 0x3e421242d585ce 0x25fc33742d788ca 0x1d2c0c584e885d7 0x14d423a80ee85db)) (q (w 0x3be2a7892d0aa2 0x83c01c81d30149 0x16fc08581bf0de6 0xe612b85d300f6) (w 0x27844fa80e305a9 0x2044303407b82aa 0x78c06e80e109f6 0xcfc14141d383ce)))) (q (q (q (w 0xd7416c8267001a 0xfe2133c45f0512 0xec431c40d381a6 0x34e190834d01a6) (w 0xe2c069801b0c59 0x2974048823e81a7 0x1de1448077047f 0xb6211fc23f03cd)) (q (w 0x34c317428386b6 0x13843a440d3871e 0xf411342d5831a 0x2d201fc2cd007e) (w 0x3f421240498092 0xe3c31740b5891e 0x11cc1d887a881fb 0xbbe245863901fa))) (q (q (w 0xb5a17ac01b0c71 0xbbc21280db0432 0x10c216bc45f0512 0xbde08581351552) (w 0x18e217cc6430cd6 0xb5c17c801b11ae 0x290c212840301b6 0x117c14482ef083a)) (q (w 0xb5e07e80d30716 0x34c31282f70c65 0x18e2177c28908be 0x100c20e84730a9a) (w 0x117c14482ef09e6 0x27d42e742ef8036 0x64c0b184b30c22 0xa7c166804d026e))))) (q (q (q (q (w 0x42c400842f0526 0x134431286330c72 0x1be4212840308e6 0x117c14482ef01b6) (w 0x13600d82d701a6 0x14bc1cd82b30a29 0x28ec2a582d903c2 0xa0c0e08191074a)) (q (w 0x245c051851d135a 0x18ec23988bf0096 0x290c037863901b6 0x1342038731025e) (w 0x80416b845f0512 0xc6c4ce404d8036 0x28f42c888ff09ce 0x117c144848b0646))) (q (q (w 0x28e28185e080df 0x134097c38b0c59 0x36c10c80f8809b 0x12f41f680a28327) (w 0x142416a82d90147 0x2a740a386f9084a 0x117c33986bb0326 0x13452782d70716)) (q (w 0x293c35d41938512 0x28e0518289009a 0x109405182d505b1 0x1424281845f028e) (w 0xa240268a4f0d76 0x51e0a886388147 0x3f405180f9025a 0x28e0c9801b009a)))) (q (q (q (w 0x28e05182d70c75 0x3e20a8c35b04cd 0x6c05186f9028e 0x117c026812d0326) (w 0x221c212404d81fa 0x117c144823f01b6 0x6c31c8361074a 0x133a051c38b0c5a)) (q (w 0x13431441478782 0x139c0c78146809b 0xe943d4847309e2 0x51e2ce863b0c72) (w 0x10bc09984a10621 0x229c5368065020a 0x3fc32185030806 0x6c120841d01b6))) (q (q (w 0x9d40a3848b1472 0xe4c1c5804d0012 0x2d41b480d3071e 0x196144845f0146) (w 0x213a051c3a50aa1 0x20fc17f82e1078a 0xe9406a83f907ea 0x18b431c84d10146)) (q (w 0x1bc07e838b0816 0x18e2032c0d300ca 0x1bc04880fd03d2 0x12401f406f81a6) (w 0x1263b081e4807f 0x872051c62d0526 0xb340a0813d14da 0x24406980870146))))))) (q (q (q (q (q (q (w 0x1bc31d80db0716 0x1074247810101fa 0x13437c80290512 0x1be4014800d08be) (w 0x1dc338408788be 0x17416682930092 0x122c2478101010e 0x107406d80290c76)) (q (w 0x34c22f82890df2 0x1bc1b1809101fa 0x97408040498716 0x1284127809d02ea) (w 0xf2c2b885750d3e 0x117c0f284f7025e 0x124048804d01a6 0x1bc31d802901b6))) (q (q (w 0x2440f4402981fa 0xa240148a390c72 0x29b401f402981fa 0x27543384049801a) (w 0xc5c4d4863b0e02 0x8416682930576 0x122c24788bd000e 0xd4c141815108e6)) (q (w 0x107414385050a16 0xa428789450df2 0x34c1c5845f0512 0x1e026806501fa) (w 0xa2c282835d0091 0x194069850f128a 0x754144845f016a 0x29e2010c04d000e)))) (q (q (q (w 0x122c51c841d03ea 0x1c032845f0512 0xcdc31d40298042 0x1262818521083a) (w 0x29b4024803f0559 0xa2422f80b501a6 0x134003802103aa 0x1ac2003c0290c72)) (q (w 0x1e0038021857a 0x15442a784d30f21 0xfe0ed82728053 0x3ca024c5971189) (w 0xbfc433404d8a62 0x153c29983f900fa 0x145c072405d8762 0x1be0b1821880cb))) (q (q (w 0x128c12289731419 0x20b418489ee80ef 0x5f4506407d909e 0xdc35040879026) (w 0x281c47740378e2a 0xe44027862c8147 0xc040846e81a7 0xd5c30240038396)) (q (w 0x25d2072c179040e 0x1e8450289ef04b2 0x14c439584a31356 0x24405863081ff) (w 0x40631d80ff0c66 0x25d41c7804d0c55 0xec41d982530c5e 0x109c37789d50106))))) (q (q (q (q (w 0x14c400486311076 0x3f2026c53114fa 0x4be31c82c90762 0x177c16281310369) (w 0x1f448c85d10f7a 0xa640b28ac507a2 0x17dc2e8832c80fb 0x12b41e883068263)) (q (w 0x20ec503413d82da 0x34403e813104e2 0xec409e85f5007e 0x1bbc4ea8a7d0212) (w 0x4bc3158299018e 0x18e402686330a62 0x6c31d86390202 0x45c0da8a27007f))) (q (q (w 0xfc42ef80d1148e 0x9c41738919109e 0x1bbc1cb827313aa 0x1f2425780b7095a) (w 0x14c42b5824f0d22 0x19a026c24f0106 0x93c02687c90946 0x1f615b8624809b)) (q (w 0x136026826b0c75 0x3840e987e71309 0x79c27d81cd039e 0x95c033410183c6) (w 0x5061c18a36825f 0x51e2208a9b0889 0x54625088090d51 0x18920b2c3351449)))) (q (q (q (w 0xecc1ea40f981f2 0x53e0a7862482db 0x5b2013c0270e29 0x13e41aa8889052e) (w 0xe3c31586050d2a 0x274057862d0c5e 0x25e431c86330ad6 0x89a0b6c0d50c5e)) (q (w 0x9ac0b682250086 0x148406781d507c2 0x492021c0d50c5e 0x37c13889f505e6) (w 0x18d423a81af0af2 0x15ac10086310c72 0x25e41f080890012 0x10c13580450c4a))) (q (q (w 0x11606a862e8087 0xfc31640438086 0xfe02280430712 0xfc31b83910089) (w 0x10e00d8656807f 0x21a044c5210485 0x740f840878302 0x51e28e814682db)) (q (w 0xbb20bac53114f9 0xa7c09e41798b22 0x5f60708976827b 0x18920c0c4670c49) (w 0x6f4312418f8376 0x3c607886248327 0x18920dac4630c49 0x114431241bb88c2)))))) (q (q (q (q (q (w 0x7062328624837b 0x18920e9c4570c49 0x6dc31241db845a 0x16e02d8624836f) (w 0x189207bc0f70c49 0x46431241e58452 0x46e08d86248233 0x1892090c1210c49)) (q (w 0x3d4312411f823e 0x3ee07d862481eb 0x189208ec11d0c49 0x52c31240238046) (w 0x5260a486248297 0x4a20a6c14d0c49 0x4b411a4129825a 0x7c6096846a83d3))) (q (q (w 0x8c20fac12d046d 0xb4c4ea412d825a 0x8a607c8420844b 0x27a2094c1910251) (w 0x6ec114419180a2 0x8c628b893e845b 0x5b211ac0f50299 0x57a11bc26d098a)) (q (w 0x1c920dbc193036e 0x10920c8c7550322 0x26c211fc48d051a 0x9064ea86ef0756) (w 0x90e1db83bb05b1 0x6f420380fb0e9d 0x91616f83d481f7 0x296a12ec0f904fd)))) (q (q (q (w 0x9c43fa8879004e 0x9540e58a17006e 0xde4dc800c804f 0xb42133c10f0e29) (w 0x26c423d89e10336 0x28fc2f282848337 0x11ec0cd85f70002 0x80c072400188ea)) (q (w 0x47c0de829081cb 0x80e01f872e8337 0x52a118c1810461 0x50a13ac21f0316) (w 0x15cc35687930f32 0x50e29884050f12 0x3a624180e90821 0x112c03981eb0059))) (q (q (w 0x148c24580bd080e 0x84e15c821283d7 0xa6416583c3139d 0x74c08d8a8a84ff) (w 0x123c0c984f08237 0x112c30d41938376 0xa8c38f815a850f 0x1eb4315415b896e)) (q (w 0x1254276428b8c66 0x3d420f428d8692 0x3c412642978932 0xa8e07b81fa853f) (w 0x14841f5826b0639 0x47405881c48567 0x92414f40b183ca 0x2bc034424983ca))))) (q (q (q (q (w 0xb42034c3eb04d6 0xc0c356429f95b2 0x27f417380cd0d9e 0x9542c684a109b2) (w 0xe5c1e1824f04a2 0x61c2528a12819b 0x594472827108fa 0x2e403c41878366)) (q (w 0x61c00a807f07aa 0x5c07781090226 0x3ac23e8ae68173 0x302075c33502ca) (w 0x97a060c24f05ba 0x206c10f81ab0232 0x79412485d904c6 0x522077c51f03aa))) (q (q (w 0x50208cc21b0316 0xa5c13181ed0a26 0x6f41488acf080e 0x29c1134141823e) (w 0x61e28e886a8293 0x6ae2e48a330b59 0x27d427a89f71405 0x11d40d4879500c6)) (q (w 0x61c0db871c80c7 0x14741f087670f9a 0x165c09c81d3096e 0x6a617888e6830f) (w 0x18a20dbc5a300d1 0x75c1af42038406 0x1544122837a83af 0x13d429986a7152e)))) (q (q (q (w 0x86e0d7872b08fa 0x2822009c013026d 0x12c0944207840e 0xa1c16c404b935a) (w 0x4a625b85970272 0x152431980cd04e5 0xccc1fc87030a76 0x18a431a80450a3e)) (q (w 0x11419986be819b 0x33631a80cd0c72 0x18aa113c5e70ca9 0x3361c5862f019a) (w 0x18d4048845502fd 0x16ec48c882682ff 0x3c14780570c62 0xa4c14e83871036))) (q (q (w 0x20d413d87e30582 0x1c0c1cb835902fe 0x18d419983f9074a 0x20d404d8212801f) (w 0xbec3a0827b015e 0x147c1fc83a5001e 0x1bdc31583330c66 0xaca007c0ef0c6a)) (q (w 0x14ec00780cf015e 0x33429485a307d6 0xe2c31780cd00d2 0xcbc4ce82c6801f) (w 0xa8a02bc51f0646 0x1a640d81d503ca 0xd1a007c389001d 0x1143a080350bde))))))))) (q (q (q (q (q (q (q (q (w 0x1b94048883504f6 0x26e317833306de 0x26c1d2804507f1 0x18ac31a86290666) (w 0x3c1c584270c5e 0x17606a805c8137 0x208a04dc3890135 0x23dc3b481c913f2)) (q (w 0x5b425084d9015e 0xfe44778397049e 0x18c402284550e06 0x47c2b586390282) (w 0x18ac31a833306de 0x26c317800f0716 0x14a42a481b6819b 0x26e1c4809b019a))) (q (q (w 0x9ec1cb88230ed1 0x20d438183f908aa 0xccc46882ad008a 0x2174317862b0c6a) (w 0xd6428f856b06de 0x33604d800f0716 0x33431c805d0c5d 0xab407881fc819b)) (q (w 0x8dc05686bb04be 0x112428485830b46 0x82c10781c9020a 0x5b41c3824f013a) (w 0x18a406684c3055e 0x3c1ac851f0a52 0x26403440ad8136 0x2c415381c5001a)))) (q (q (q (w 0x2b2034c11f03ca 0x3c04d80690712 0x15e02b8638801f 0x3e317800f00ba) (w 0x27d2034c05d0c71 0x3a04dc155109e 0x15c31780530712 0xfac1c4862f00ba)) (q (w 0x14e1c5862a801f 0x277a02bc3c70e05 0x4d2056c8e905e6 0xc12028c051021a) (w 0x38442785e7050a 0x1ec4f086f50c1a 0x14c40aa81cd13ea 0x85a066c3a7075a))) (q (q (w 0x38628f82c70646 0x32077c1bd083d 0x2174070413581f6 0x21c09b40e1865e) (w 0xe3431b4087820e 0x3be20380ee820f 0x101c08f81bd0881 0x55608f8aac8283)) (q (w 0x1b9a0b6c3a51171 0x66a0bfc6cf0a6a 0xac31541b78526 0x18ec00e86330c6a) (w 0x18bc31b81070c5a 0xccc3af8064838b 0x18dc31a833310e6 0x18bc31580d5038a))))) (q (q (q (q (w 0xccc35f863880cb 0x18ac032863501aa 0x1532010c0210c5e 0x17c010406589ea) (w 0x17e472861e8043 0x71628d81db0a59 0x25c415584bd1339 0x9820edc3230a2e)) (q (w 0x98a0fec2d91236 0x82e02484bd0e3e 0x18dc109c01d0c65 0x227c28182e8842f) (w 0x7140198628846f 0x18dc01081810c76 0xce08382eb042e 0x40e01081030c6d))) (q (q (w 0xcc081816b0c75 0x18a2019c10705d6 0x25bc1754103838a 0x4343c541c5820e) (w 0xf2c38083570682 0x41c17582990e22 0x18cc14c8761038a 0xbac0198637003a)) (q (w 0xa6a019c63b020e 0x43631b80210b2a 0x123c190870d0849 0x3d614c819301ea) (w 0x5fe1d8885702fd 0x18c40bf825504cd 0x40c086863901ea 0x60408382eb0426)))) (q (q (q (w 0x18dc01080330b2a 0xf2452987d102c2 0xbac28b83c3078a 0x840198595020e) (w 0x43431c88670c6e 0x110c31841038066 0x18dc1008957025a 0x43608382eb0042)) (q (w 0x224117806103f9 0x165408382eb04d6 0x18a401086370a2e 0x2241504061821a) (w 0x18a401083230b2a 0x612096c637021a 0xbac26883c50792 0x219c010856b020e))) (q (q (w 0x22411782d905b6 0x18dc010859504d6 0x184318810d0c52 0x40c019812d0c72) (w 0x1c3184021842e 0x8435840078c56 0xce26488c88043 0x8631b80210ed9)) (q (w 0xd202bc32900ad 0x1d41e685ef05c6 0x1c0c30483f90796 0x18bc31a80d50666) (w 0x35402b40358c76 0x1dc4fe89ef0bae 0x18ec19980350946 0xe5201ac6350c5e)))))) (q (q (q (q (q (w 0xaf42948035001e 0xd541ea40358042 0xa641d1869480af 0x1d614a865480c3) (w 0xdea03bc3890069 0x8d2044c35502ba 0x941ad81ed031e 0x2b3c26180410016)) (q (w 0x6f40a0819b028e 0x47c28e840701f6 0x960938a4a8017 0x1e2436781770f91) (w 0x4f44f380c702ce 0x18b2020c6c30532 0x6dc061407780ee 0x1cac314863108f6))) (q (q (w 0x202c4ea817504a6 0x18cc0338531025e 0x1dc0d086390c6a 0x584001892a8187) (w 0x11cc17889f5093e 0x101c0de80ef0842 0x36c00b80630c62 0x72c3728219004e)) (q (w 0x68431c86330c6a 0x2c250805e8007 0x147431a82bd0282 0x136c192829e8017) (w 0x12844df402789b2 0x27d42978533004e 0x65423a879504fa 0x18a4026800b0c62)))) (q (q (q (w 0x30c31d851d0006 0x1dc1b781a10c72 0x18d401080350c66 0x18d407f82f48007) (w 0x2e03b80210006 0x1b9443c80b90431 0xd41f781cb0222 0xc31a82f50532)) (q (w 0x17e00580770042 0x1b0c0f189d31365 0x640188a4880c7 0x129441182c50eee) (w 0xc614c83d5064a 0xc44ed84d312c1 0x42403180910063 0x1534490854f074a))) (q (q (w 0x14841f0808b0e56 0xfbc02f8629009a 0x18d417a8299006a 0x18ec03b80210006) (w 0x94c12040038016 0x5f2005c30d04b2 0x1b9412882550126 0x36c01b405f8432)) (q (w 0x194c0f38473014e 0x15c1bf40378166 0x2b5415f8a4906fa 0xc941958183026e) (w 0x277c11d80ad02ae 0x203a02bc1af0022 0x9401b8057017e 0x18ec28e805f0c52))))) (q (q (q (q (w 0x93c31884070016 0x7d443289df0fba 0xc31a83ef0a52 0x1dc0d086390c66) (w 0x1da005c021006a 0x1a2a012c02105ea 0x129427984f9124e 0x42c145880112da)) (q (w 0xc15e81cb00b2 0xa6431a8025084e 0x201bc00b00ee 0x27543bb81770102) (w 0x279c02084a31356 0xc2000c299061a 0x153404883a50212 0x1cac49081010a9e))) (q (q (w 0xd41f783e10116 0x18ec290804d0532 0x2c01280770002 0x18a401086350006) (w 0x3c32f4001806e 0x33440740038cae 0x96021865c8017 0x1fdc1e3886f0be9)) (q (w 0x20a2018c0d50652 0xc405140358392 0x18ec1c4862f0063 0xde010862d001e) (w 0x552021c06f11bd 0x10c31481d3015e 0x18cc000803702c2 0x84316800f0c76)))) (q (q (q (w 0x14c44ba80f280af 0x2ac053813480b3 0x5840e381550c62 0x18a412982e700b2) (w 0x19c37789d502ea 0x18cc0e984d1025e 0x15c0d086390002 0x1740c3862e80bf)) (q (w 0x68431c86330002 0x15e02f863b00ae 0x3a202fc3890c5d 0x5ec2184063880a) (w 0x20a44f281050bee 0x7840e484f709f6 0x1fdc049809502c6 0x35420682790652))) (q (q (w 0xe24317816114da 0x15c01b80430c52 0x18b4010800f0c76 0x256c184868a8087) (w 0x44c27984f500f2 0x27c496801f01ce 0xa640e581110432 0x16b4068817280cf)) (q (w 0x3943fa827304e2 0x1b9410c8017121a 0x5e0e5811110f2 0x1042fa8a07148d) (w 0x4f406389e70dde 0x17417a406f8532 0x1e6010804300ef 0x276c16c84a10c35))))))) (q (q (q (q (q (q (w 0x3d40ac83c307b2 0x1612040c5970376 0x1efc2508105116a 0x274040863112ba) (w 0x18bc2cb804900c2 0x1bc31d852100f2 0x134400b8629009a 0x15c02182f50002)) (q (w 0x83438040178042 0x5a402040618a62 0x19c0dc801e8083 0x20ea033c2990396) (w 0x204345863109ea 0x1340ac80490786 0x18ec2cb80670c52 0x91c03c862f0082))) (q (q (w 0x10c17a801702c2 0x5e000802100ae 0x228406d80bd0c61 0x10600b80010432) (w 0x5c41dc853d112d 0x101c22580bd005a 0x4140c8402d8926 0x7340e780190446)) (q (w 0x1bd42fe81e70392 0x70c016863101c6 0x187c314884d015e 0x148c00080d70082) (w 0x8400b852903ea 0x18e431683890c5e 0x93c08280348033 0x18a4138813303c2)))) (q (q (q (w 0x3c31d88d5034a 0xdc06e80210c5a 0x6600c8633002e 0x724082804d1051) (w 0x9bc56982090c52 0x3c31d80370032 0x6601080170c5a 0x5d412982e700b1)) (q (w 0xb604189d50dde 0xd600c80770041 0xd0c050820b0095 0xde2cb83150896) (w 0x244026894d1369 0x79c314827b074a 0x38c45085fd047a 0x18bc2cb80370c62))) (q (q (w 0xdbc00082bd006a 0x8400b82f50c66 0x7244c640358032 0x7c12786290412) (w 0x14c404181f7005a 0x18cc0fa80350c76 0xbd400084d10a52 0x7e01080170032)) (q (w 0x2e064800b0bad 0x26c02a80870d9d 0x50a01ac0c70262 0x2c01a80e313c2) (w 0x279c09e80c70bea 0x6c40f9400b8532 0x17a414c882d0caa 0x1fc11340358616))))) (q (q (q (q (w 0x42403d884f0c1a 0xa6440789f50226 0x18402a81308083 0x31c0058063044a) (w 0x2e14c89e7027a 0x10e0cf817704e1 0x185c2a784b301d9 0xd418582cf0226)) (q (w 0x2e00582990082 0x1efc37a82811395 0x1812005c00b0abe 0x13f40e780110d96) (w 0x9bc56981a500a2 0x10c00580dd108a 0x6417a801f0532 0x8400084d1002e))) (q (q (w 0x2e31680530003 0x47c02681dd0291 0x457040118a4a 0x8400580770c5e) (w 0xf740ad88c08003 0x2e2cb81290686 0x1200bc6230061 0xe42de81a50026)) (q (w 0xa740e88085014a 0x206425786f3041e 0x95c10284ad0216 0x95c06a8276800b) (w 0xe5c50c83d68027 0x266c38183f90bf2 0x854199801301aa 0x4e00d866d035e)))) (q (q (q (w 0x246c0af800103ad 0x77c039811b045a 0x660008523080e 0x18ec1c4813b0c5d) (w 0x7e00d862d001e 0x31436e80450c9d 0x18ec12b86350c5e 0xe2400d862d001e)) (q (w 0x18e2010c01b0c5a 0xab412e401f803e 0x18a4018c1e50162 0x18e400d862d003e) (w 0x4018401f8002 0x70454e82748063 0x7940ea80f90512 0x7aa01ac00100fa))) (q (q (w 0x1431940398002 0x18ec00d84d10072 0x5a002c021001e 0x18a4007863b007e) (w 0x14c31c8001000a 0x6c316805f003e 0xdbc4c080058c72 0x860028636803f)) (q (w 0x8da01cc36b0169 0x40da80230b32 0x18d401586ae8083 0x1b6c317863b0082) (w 0x18cc01181b50722 0x1bc2020c001003a 0xe4411b862f0e22 0x74319859908ba)))))) (q (q (q (q (q (w 0x1ac2021c0010082 0x18d400e86330056 0x18bc31680050086 0x7c31c80210722) (w 0x5e418d885c8057 0x117409f88ff03b6 0x10e2c785170916 0x12841d282a50b09)) (q (w 0x1ac4199899707f2 0x3540218635035e 0x18ec28b858f0a76 0x14020862f0056) (w 0x841c8801f0c5a 0x7e0d180058c72 0x1400c81170c65 0x66431a40198c5a))) (q (q (w 0x1412b801f0032 0x18cc19b80ee8033 0x1f2405b80a9003f 0x3e4298840b000e) (w 0x860008257000a 0x8431a89ab003d 0x7e07c800504ae 0x17a00cc0010032)) (q (w 0x8631680050346 0x1426889c30105 0x18d2010c02104ae 0x8612b802113be) (w 0x6a421040198032 0x142a481bd01de 0x12015c00101f2 0x57a020c62f00ba)))) (q (q (q (w 0xb64141872315be 0xaa41f088b30486 0x2c31980f50d76 0x3e40dd8597047e) (w 0x4007862d15c2 0x6cc07582708017 0xde426980648087 0xa41d583d513b6)) (q (w 0x10c00a832b064a 0x3c31683ef0532 0x53200ac6350c76 0x23c30f812100b6) (w 0x127c035816502de 0xac114847305e2 0x18cc20381bd01de 0x15240058635002a))) (q (q (w 0x1431d8ae101f2 0x18dc00c80410002 0x165c13f86328017 0xa615e862d006e) (w 0x94439582070ba5 0x6fc25384f3035e 0xa641a2828b1002 0x3c31682bd084e)) (q (w 0x11ec2f380748057 0x23a43538a4d011a 0x1caa01bc251034e 0x10e2fb85d30a66) (w 0x81c10d80890d9d 0xdc19583250086 0x6bc4ef825504a2 0x3c316802b07de))))) (q (q (q (q (w 0xa431a86370c76 0x3c005804115c2 0x1420586370c76 0x25c0fd400b8032) (w 0x18a200cc00103b2 0x47401a40298062 0x79412e862b055a 0xab2015c0010c52)) (q (w 0x974026821d023a 0x4002862903ca 0xc24134854c8063 0x1ddc0dc84f91112) (w 0x1a5414c8605005e 0x97404e8633055a 0x18a4018800903ca 0xa4316802b000a))) (q (q (w 0xe2402040298002 0x2c314402b8c5a 0x41018028805f 0x1e20580070c6a) (w 0x279c063883d0d9d 0xc614c81f9027a 0x414065859710c9 0x188c018863b146e)) (q (w 0x402681d5007e 0xc600080090c66 0x1b42a783b30261 0xc241aa80010406) (w 0x1a5430287770372 0x18cc14c8031013a 0x2402083ef000e 0xa4002840b005e)))) (q (q (q (w 0x1e000802b0016 0x52c0a7818b0471 0x26000811d03ca 0x7a003c0070c6d) (w 0x65c31a400b8002 0x2c31d8231003f 0x14314862b0c5e 0xe4401183930056)) (q (w 0x2e0108001000e 0x8bc0c6891b0169 0x23bc1e1824f0f96 0x145c22e859510ce) (w 0xe44317800b0c76 0x7c0008007000a 0x141c886b10c5e 0x1631480070a52))) (q (q (w 0x1f400c80090019 0x8ac0ea807101f2 0x1c0da8001000e 0x96c01c8a6c8013) (w 0x146c22e88a703de 0x1c11581d500e2 0x7ba005c001000a 0x9dc12780470d1e)) (q (w 0x18d40d78001007e 0x2c11581d500e2 0x40028009000e 0x1e00081fa800b) (w 0x262004c00103fd 0x40ea400b8002 0x7e000824c8033 0x1bc2010c00104b5)))))))) (q (q (q (q (q (q (w 0x412f40298002 0xbe00082208057 0xac2018c00104c9 0x415a40358002) (w 0xe600080d8806f 0xab2020c0010585 0x401140438002 0x11600080f68047)) (q (w 0x79201fc001007d 0x407840478002 0x600080b08097 0x146317813b0c51) (w 0x11c00080430041 0x5c31540018a4e 0x2bc000803f0716 0x2c02280068003))) (q (q (w 0x18b40008050800f 0x13c31c40018c5e 0x40b580010017 0x11c08e8a4a802f) (w 0x1ac44e486328043 0x14a400e83cb04ae 0x2622022c0170002 0x11431a80230302)) (q (w 0x5ac0004045802e 0xb9412789c8809f 0x116027804480a3 0x18a400c851b00a1) (w 0x18c431987110052 0x41e583930c56 0x1400b801d008a 0x96012865a802f)))) (q (q (q (w 0x22022c2330d09 0x6c35840098096 0x35438180010c72 0x13c00080170796) (w 0x1431840018c5e 0x13e1c4862c802f 0xe4400040518002 0x15605d821080a7)) (q (w 0xecc13980830286 0x1a441e780b70dde 0x11c3148257002e 0x15e02882f50a62) (w 0x218c139805512e9 0x1560ba83b304ae 0x340a180110c65 0x134003883d0042))) (q (q (w 0x1543148019007e 0x20ec37783b30756 0x5c02b82f50a62 0x142008c63700a2) (w 0x2074315402185ea 0x1e4c319802d0942 0x50c239819d069e 0x275413c861f12ea)) (q (w 0x1bbc03683b30756 0x7a401f8153107a 0x84298883b0002 0xb600b80510022) (w 0x14431489c3025d 0x4ac2d3803480ab 0x25d40a182d10c66 0xc2c37783b30756))))) (q (q (q (q (w 0xfc0268153107a 0x14c441d802d00aa 0x14400b80110042 0x18d400083910c6e) (w 0x18dc00b80211016 0x3c31d400180a6 0x38434440118c5a 0x8600082eb0d0a)) (q (w 0x18dc008c0010021 0xda005c00b005b 0xaa442e82d907ca 0xc619185910062) (w 0x203a01ac0111301 0x34401d861f02da 0x9cc1388161019e 0x165c2c480c10d76))) (q (q (w 0x18ec00a83e109a2 0x1efc4ad810f0942 0x18bc1c7862b0532 0xd4005840500ba) (w 0x18dc3148001002e 0x18e400d80108017 0x340178764802b 0x87c08e800d8086)) (q (w 0x1c026863b0a42 0xbe0008019008e 0x2c2138409002a 0x14840064035800a) (w 0x12c08c801e801b 0x88c10f803d04c6 0x64003800d023a 0xd43448521008e)))) (q (q (q (w 0x421384090016 0x431d4007800a 0x18e402e80fc8017 0xde2006c0110036) (w 0x6ac2fb82950612 0x13d42998a5f004e 0x1e5413e828113ea 0x61c31a819508ea)) (q (w 0x18bc31986310c56 0x18e4006800700ba 0x1400580110036 0xba006c6370c52) (w 0x245200fc0050812 0x5400f811f009a 0x5600680470032 0x1a0408f826b1229))) (q (q (w 0x6402380150d12 0x1e0008007001a 0x8c118800910e1 0x21740a84009800a) (w 0x145c13681450b0a 0x22006c58f0a76 0x34015804106d2 0x14ec2c7862f0666)) (q (w 0x18ac11886350722 0x2600380230726 0x18bc00481890c71 0x8c00582310c6a) (w 0x1c1c88005000e 0x6c1c58672800f 0x1a400083930d12 0x26000867d0cce)))))) (q (q (q (q (w 0x361b7800f0041 0x11200ac0310cd9 0x18e400680150062 0x18bc02e86af0012) (w 0xc4034400995c2 0x42006c00b0c5e 0x18d200ac62f00ee 0x92c30f400d801a)) (q (w 0x2304297806d0a9e 0x18a44ab863307c2 0x165c00d86390c62 0x6e0028007009e) (w 0x18dc00e89570c65 0x13c00d86310c52 0x1c00680090016 0x14ac09b401b800a))) (q (q (w 0x57c146819d022a 0xf0c4db81050246 0x162416c85090a86 0x6425b8139136a) (w 0x6600380490b2e 0x4400c80330c65 0x18e43188637009a 0x2c2cb80390722)) (q (w 0x3400482bd0036 0x1ac2004c635000a 0x1cbc004400d802a 0x32008c007007e) (w 0x37c046400d95c2 0x4a00ac57904e2 0x18e431b8007001e 0xc32d400f89a2)))) (q (q (q (w 0x1a000c001001e 0x6b4012400392ae 0x18bc005800106de 0x600682bd0012) (w 0xa431880030c65 0x2c1c686db05d6 0x400e852903e2 0xaf400484d10c72)) (q (w 0x440038005001a 0x340cb862e8003 0x34a000c0090002 0x52001c6390712) (w 0x11d454b89f512ae 0x1c0018125035e 0x2401680170c52 0xe0088001001a))) (w 0x183910001 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2024 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h28 h30 h32 h44 h52 h58 h59 h64 h76 h78 h79 h96 h106 h108 h122 h188
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u14 := (R (R (R Z3918 u12 12) u76 76) u78 78)
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u53 := (R (R Z3934 u12 12) u76 76)
  have u117 := (R (R Z3935 u12 12) u76 76)
  have u211 := (R u212 Z3335 212)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2739457 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1341,Z2485,Z3690⟩,⟨(R u1 Z408 1),Z1728,Z2770,Z4151⟩,⟨(R Z930 u81 81),(R u37 Z1961 37),(R u121 Z2935 121),(R Z930 u81 81)⟩,⟨(R u21 Z1133 21),(R u108 Z2205 108),Z3257,(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1390,(R Z2591 u122 122),Z3914⟩,⟨Z532,Z1783,Z2806,Z532⟩,⟨Z972,Z2011,(R u121 Z3038 121),Z972⟩,⟨Z1189,(R u101 Z2322 101),(R Z3315 u96 96),Z1189⟩⟩,⟨⟨(R u65 Z118 65),(R u85 Z1488 85),Z2642,Z4022⟩,⟨(R (R (R u14 Z696 14) u30 30) u142 142),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2842,(R (R (R u14 Z696 14) u30 30) u142 142)⟩,⟨Z1029,Z2044,(R u121 Z3143 121),Z1029⟩,⟨(R Z1229 u96 96),(R Z2379 u78 78),Z3430,(R Z1229 u96 96)⟩⟩,⟨⟨Z183,(R u79 Z1591 79),Z2686,Z4104⟩,⟨Z897,(R u37 Z1908 37),Z2887,Z897⟩,⟨Z1076,(R u108 (R u106 Z2144 106) 108),(R Z3205 u122 122),Z1076⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u79 Z2418 79),Z3610,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3756⟩,⟨(R u65 Z441 65),(R u106 Z1752 106),(R Z2778 u53 53),Z4166⟩,⟨Z944,(R u37 Z1972 37),(R u121 Z2939 121),Z944⟩,⟨(R u85 Z1156 85),(R u108 (R u106 Z2250 106) 108),Z3261,(R u85 Z1156 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1422,Z2607,(R (R Z3924 u12 12) u76 76)⟩,⟨Z554,Z1797,Z2814,Z554⟩,⟨(R Z983 u81 81),Z2022,Z3052,(R Z983 u81 81)⟩,⟨(R u32 Z1196 32),(R u14 Z2333 14),Z3319,(R u32 Z1196 32)⟩⟩,⟨⟨(R u65 Z129 65),Z1544,Z2646,Z4030⟩,⟨(R u79 Z774 79),(R u108 Z1846 108),Z2852,(R u79 Z774 79)⟩,⟨Z1036,Z2051,Z3158,Z1036⟩,⟨Z1235,Z2387,Z3501,Z1235⟩⟩,⟨⟨(R u79 Z331 79),Z1597,Z2692,Z4124⟩,⟨Z901,(R Z1931 u166 166),Z2907,Z901⟩,⟨(R u21 Z1086 21),(R u108 (R u106 Z2156 106) 108),(R Z3210 u122 122),(R u21 Z1086 21)⟩,⟨Z1316,(R u79 Z2426 79),Z3641,Z1316⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1367 u59 59) u155 155),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3820⟩,⟨Z459,(R Z1761 u97 97),Z2793,Z459⟩,⟨Z956,(R u101 Z1986 101),(R u121 Z2943 121),Z956⟩,⟨(R u85 Z1166 85),(R u108 (R u106 Z2261 106) 108),Z3292,(R u85 Z1166 85)⟩⟩,⟨⟨(R u1 Z90 1),(R (R Z1441 u76 76) u96 96),(R (R (R Z2618 u52 52) u59 59) u179 179),(R (R Z3932 u12 12) u76 76)⟩,⟨Z558,Z1809,(R Z2829 u53 53),Z558⟩,⟨Z995,Z2026,(R u57 Z3106 57),Z995⟩,⟨Z1201,(R u14 Z2345 14),Z3325,Z1201⟩⟩,⟨⟨Z151,(R u32 Z1554 32),Z2677,Z4043⟩,⟨(R u32 (R u14 Z791 14) 32),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2859,(R u32 (R u14 Z791 14) 32)⟩,⟨Z1040,Z2060,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z1040⟩,⟨(R u57 Z1248 57),Z2399,Z3519,(R u57 Z1248 57)⟩⟩,⟨⟨(R u79 Z344 79),(R (R (R u32 (R (R Z1628 u28 28) u30 30) 32) u64 64) u160 160),Z2699,Z4131⟩,⟨Z920,(R u101 Z1937 101),Z2911,Z920⟩,⟨(R u85 Z1107 85),Z2181,(R (R (R Z3232 u59 59) u64 64) u191 191),(R u85 Z1107 85)⟩,⟨Z1326,Z2439,Z3651,Z1326⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1378,Z2583,Z3854⟩,⟨(R u106 Z505 106),Z1773,Z2797,(R u106 Z505 106)⟩,⟨Z967,(R u101 Z1997 101),(R u121 Z3027 121),Z967⟩,⟨(R u85 Z1171 85),(R Z2299 u173 173),Z3301,(R u85 Z1171 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1470 u30 30) u157 157),Z2630,(R (R Z3938 u12 12) u76 76)⟩,⟨(R u14 Z672 14),(R Z1814 u97 97),Z2838,(R u14 Z672 14)⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z2033,(R u57 Z3118 57),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1218,(R u106 Z2361 106),Z3352,Z1218⟩⟩,⟨⟨(R Z163 u12 12),(R u32 Z1562 32),Z2682,Z4056⟩,⟨(R u79 Z812 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R (R (R Z2880 u52 52) u64 64) u184 184),(R u79 Z812 79)⟩,⟨(R u85 Z1060 85),(R u121 (R u106 Z2093 106) 121),Z3193,(R u85 Z1060 85)⟩,⟨(R u121 Z1271 121),Z2411,Z3525,(R u121 Z1271 121)⟩⟩,⟨⟨Z403,(R (R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64) u160 160),Z2766,Z4137⟩,⟨Z924,Z1957,(R u57 Z2926 57),Z924⟩,⟨(R u85 Z1111 85),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3241,(R u85 Z1111 85)⟩,⟨(R Z1337 u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3666,(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1352,Z2488,Z3746⟩,⟨(R u1 Z417 1),(R (R Z1734 u33 33) u42 42),Z2771,Z4153⟩,⟨(R Z932 u81 81),(R u37 Z1969 37),(R u121 Z2936 121),(R Z932 u81 81)⟩,⟨(R u21 Z1140 21),Z2211,Z3258,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z65 65),Z1391,(R Z2592 u122 122),Z3917⟩,⟨(R (R Z533 u12 12) u15 15),Z1785,Z2811,(R (R Z533 u12 12) u15 15)⟩,⟨Z980,Z2016,(R u121 Z3039 121),Z980⟩,⟨(R u32 Z1191 32),Z2325,(R Z3316 u96 96),(R u32 Z1191 32)⟩⟩,⟨⟨(R u65 Z126 65),(R u85 Z1490 85),Z2643,Z4024⟩,⟨(R u79 Z755 79),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2849,(R u79 Z755 79)⟩,⟨Z1030,Z2045,(R u121 Z3144 121),Z1030⟩,⟨(R Z1230 u96 96),Z2382,Z3491,(R Z1230 u96 96)⟩⟩,⟨⟨Z186,Z1592,Z2688,Z4106⟩,⟨Z898,(R u37 Z1910 37),Z2897,Z898⟩,⟨(R u21 Z1077 21),(R u108 (R u106 Z2147 106) 108),(R Z3206 u122 122),(R u21 Z1077 21)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2420,Z3613,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2541,Z3810⟩,⟨(R u65 Z447 65),Z1754,Z2790,(R u65 Z447 65)⟩,⟨Z945,(R u37 Z1974 37),(R u121 Z2940 121),Z945⟩,⟨(R u85 Z1157 85),(R u108 (R u106 Z2251 106) 108),Z3262,(R u85 Z1157 85)⟩⟩,⟨⟨(R u65 Z71 65),Z1424,Z2613,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u79 Z555 79),Z1798,Z2815,(R u79 Z555 79)⟩,⟨(R Z985 u81 81),Z2023,(R u108 Z3097 108),(R Z985 u81 81)⟩,⟨(R u32 Z1197 32),(R u14 Z2339 14),Z3320,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1547 u78 78) u96 96),Z2674,Z4032⟩,⟨(R u79 Z775 79),(R u108 Z1853 108),(R Z2855 u117 117),(R u79 Z775 79)⟩,⟨Z1037,Z2052,(R (R (R Z3179 u58 58) u64 64) u190 190),Z1037⟩,⟨(R u57 Z1239 57),Z2388,Z3505,(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z334 79),(R u79 Z1598 79),Z2696,Z4126⟩,⟨Z903,(R u101 Z1932 101),Z2908,Z903⟩,⟨(R u85 Z1103 85),(R u108 (R u106 Z2158 106) 108),Z3211,(R u85 Z1103 85)⟩,⟨Z1319,(R u79 Z2427 79),Z3642,Z1319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1372,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3821⟩,⟨(R u14 Z465 14),Z1765,Z2794,(R u14 Z465 14)⟩,⟨(R Z957 u17 17),(R u101 Z1987 101),(R u121 Z2944 121),(R Z957 u17 17)⟩,⟨(R u85 Z1167 85),(R u108 (R u106 Z2263 106) 108),Z3293,(R u85 Z1167 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1443 u76 76) u96 96),(R (R (R Z2619 u52 52) u59 59) u179 179),(R (R Z3933 u12 12) u76 76)⟩,⟨Z618,Z1810,(R Z2830 u53 53),Z618⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),Z2028,(R u57 Z3111 57),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u32 Z1202 32),(R u14 Z2349 14),Z3327,(R u32 Z1202 32)⟩⟩,⟨⟨Z157,(R u32 Z1557 32),Z2678,Z4046⟩,⟨(R u14 Z792 14),(R u101 Z1889 101),Z2862,(R u14 Z792 14)⟩,⟨Z1041,Z2064,Z3186,Z1041⟩,⟨(R u57 Z1251 57),(R Z2404 u15 15),Z3521,(R u57 Z1251 57)⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R u32 (R (R Z1629 u28 28) u30 30) 32) u64 64) u160 160),Z2753,Z4132⟩,⟨Z921,(R u101 Z1938 101),(R u57 Z2923 57),Z921⟩,⟨(R u85 Z1108 85),Z2183,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u85 Z1108 85)⟩,⟨Z1328,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3661,Z1328⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1384,Z2586,Z3866⟩,⟨(R (R Z506 u76 76) u78 78),Z1774,Z2798,(R (R Z506 u76 76) u78 78)⟩,⟨Z969,(R u101 Z1998 101),(R u121 Z3029 121),Z969⟩,⟨Z1180,(R u101 Z2304 101),Z3304,Z1180⟩⟩,⟨⟨(R u1 Z104 1),(R u85 Z1475 85),Z2636,(R (R Z3939 u12 12) u76 76)⟩,⟨(R u14 Z675 14),(R Z1817 u97 97),Z2839,(R u14 Z675 14)⟩,⟨Z1017,Z2034,(R u121 Z3132 121),Z1017⟩,⟨Z1220,(R u106 Z2366 106),Z3359,Z1220⟩⟩,⟨⟨Z173,Z1566,Z2683,Z4062⟩,⟨Z883,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z883⟩,⟨(R u85 Z1062 85),(R u121 (R u106 Z2096 106) 121),Z3198,(R u85 Z1062 85)⟩,⟨(R u121 Z1274 121),(R u79 Z2412 79),Z3545,(R u121 Z1274 121)⟩⟩,⟨⟨Z404,Z1712,Z2767,Z4138⟩,⟨Z925,Z1958,(R u57 Z2927 57),Z925⟩,⟨Z1129,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246,Z1129⟩,⟨(R Z1338 u122 122),(R u108 Z2474 108),Z3668,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1355,(R u57 Z2490 57),Z3752⟩,⟨(R u1 Z420 1),(R (R Z1737 u33 33) u42 42),(R Z2776 u53 53),Z4162⟩,⟨Z936,(R u37 Z1970 37),(R u121 Z2937 121),Z936⟩,⟨(R u21 Z1142 21),Z2214,Z3259,(R u21 Z1142 21)⟩⟩,⟨⟨(R u65 Z67 65),Z1392,(R Z2593 u122 122),(R (R Z3922 u12 12) u76 76)⟩,⟨(R (R Z534 u12 12) u15 15),(R Z1788 u33 33),Z2812,(R (R Z534 u12 12) u15 15)⟩,⟨Z981,Z2017,(R u121 Z3040 121),Z981⟩,⟨(R u32 Z1193 32),Z2329,Z3317,(R u32 Z1193 32)⟩⟩,⟨⟨(R u65 Z127 65),(R u85 Z1493 85),Z2644,Z4025⟩,⟨(R u79 Z768 79),(R (R (R Z1843 u44 44) u52 52) u164 164),Z2850,(R u79 Z768 79)⟩,⟨Z1033,Z2046,(R u121 Z3150 121),Z1033⟩,⟨(R Z1233 u96 96),Z2383,Z3495,(R Z1233 u96 96)⟩⟩,⟨⟨(R Z191 u76 76),(R u79 Z1595 79),Z2689,Z4110⟩,⟨Z899,(R u37 Z1911 37),Z2898,Z899⟩,⟨(R u21 Z1080 21),(R u106 Z2152 106),(R Z3207 u122 122),(R u21 Z1080 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R u79 Z2424 79),Z3635,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2560,Z3816⟩,⟨(R u65 Z450 65),(R u106 Z1755 106),Z2791,(R u65 Z450 65)⟩,⟨Z946,(R Z1983 u167 167),(R u121 Z2941 121),Z946⟩,⟨(R u85 Z1158 85),(R u108 (R u106 Z2252 106) 108),Z3263,(R u85 Z1158 85)⟩⟩,⟨⟨Z87,Z1429,(R (R (R Z2615 u52 52) u59 59) u179 179),(R (R Z3930 u12 12) u76 76)⟩,⟨(R u79 Z556 79),Z1801,Z2823,(R u79 Z556 79)⟩,⟨Z989,Z2024,(R Z3100 u122 122),Z989⟩,⟨(R u32 Z1199 32),Z2343,Z3321,(R u32 Z1199 32)⟩⟩,⟨⟨Z141,(R (R Z1550 u78 78) u96 96),Z2675,Z4033⟩,⟨(R u79 Z776 79),Z1867,(R Z2856 u117 117),(R u79 Z776 79)⟩,⟨Z1038,Z2056,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190),Z1038⟩,⟨(R u57 Z1242 57),Z2390,Z3506,(R u57 Z1242 57)⟩⟩,⟨⟨(R u79 Z335 79),(R u79 Z1599 79),Z2697,Z4129⟩,⟨(R Z904 u17 17),(R u101 Z1934 101),Z2909,(R Z904 u17 17)⟩,⟨(R u85 Z1104 85),(R (R u106 Z2168 106) u122 122),Z3225,(R u85 Z1104 85)⟩,⟨Z1320,(R u79 Z2428 79),Z3644,Z1320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1373,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3823⟩,⟨(R u14 Z476 14),Z1770,Z2795,(R u14 Z476 14)⟩,⟨(R Z959 u17 17),(R u101 Z1995 101),(R (R u121 Z2945 121) u122 122),(R Z959 u17 17)⟩,⟨(R u85 Z1168 85),(R u108 (R Z2274 u76 76) 108),Z3295,(R u85 Z1168 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1445 u76 76) u96 96),Z2626,(R (R Z3936 u12 12) u76 76)⟩,⟨(R u79 Z660 79),Z1811,(R Z2832 u53 53),(R u79 Z660 79)⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z2030,(R u57 Z3112 57),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1205,(R Z2350 u42 42),Z3328,Z1205⟩⟩,⟨⟨Z160,(R u32 Z1558 32),Z2679,Z4049⟩,⟨(R u32 (R u14 Z793 14) 32),(R u101 Z1891 101),Z2863,(R u32 (R u14 Z793 14) 32)⟩,⟨(R u21 Z1046 21),(R u57 Z2076 57),Z3188,(R u21 Z1046 21)⟩,⟨(R u121 Z1265 121),(R Z2406 u15 15),Z3522,(R u121 Z1265 121)⟩⟩,⟨⟨Z371,(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),Z2764,Z4133⟩,⟨Z922,(R u101 Z1939 101),(R u57 Z2924 57),Z922⟩,⟨(R u85 Z1109 85),Z2185,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u85 Z1109 85)⟩,⟨Z1331,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3663,Z1331⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z1388,(R Z2588 u122 122),Z3868⟩,⟨Z512,Z1775,(R Z2802 u117 117),Z512⟩,⟨Z970,(R u101 Z2000 101),(R u121 Z3036 121),Z970⟩,⟨Z1182,(R u101 Z2307 101),(R Z3313 u96 96),Z1182⟩⟩,⟨⟨(R u65 Z116 65),(R u85 Z1481 85),Z2639,Z4017⟩,⟨(R u14 Z682 14),Z1818,Z2840,(R u14 Z682 14)⟩,⟨Z1018,Z2035,(R u121 Z3137 121),Z1018⟩,⟨Z1221,(R u106 Z2367 106),Z3424,Z1221⟩⟩,⟨⟨Z177,Z1571,Z2684,Z4063⟩,⟨Z894,(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z894⟩,⟨(R u85 Z1066 85),(R u121 (R u106 Z2100 106) 121),Z3199,(R u85 Z1066 85)⟩,⟨(R u121 Z1277 121),Z2416,Z3547,(R u121 Z1277 121)⟩⟩,⟨⟨Z405,Z1724,Z2768,Z4140⟩,⟨Z927,(R u37 Z1959 37),(R u57 Z2928 57),Z927⟩,⟨(R u21 Z1130 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3251,(R u21 Z1130 21)⟩,⟨(R Z1339 u122 122),(R u108 Z2478 108),Z3670,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1358,(R u121 Z2516 121),Z3755⟩,⟨(R u65 Z434 65),Z1750,(R Z2777 u53 53),Z4163⟩,⟨Z943,(R u37 Z1971 37),(R u121 Z2938 121),Z943⟩,⟨(R u21 Z1144 21),Z2222,Z3260,(R u21 Z1144 21)⟩⟩,⟨⟨(R u65 Z68 65),Z1393,Z2594,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u79 Z550 79),(R Z1791 u33 33),Z2813,(R u79 Z550 79)⟩,⟨Z982,Z2019,(R u121 Z3041 121),Z982⟩,⟨Z1195,Z2332,Z3318,Z1195⟩⟩,⟨⟨(R u65 Z128 65),Z1533,Z2645,Z4026⟩,⟨(R u79 Z772 79),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2851,(R u79 Z772 79)⟩,⟨Z1035,Z2047,(R Z3155 u117 117),Z1035⟩,⟨(R Z1234 u96 96),Z2385,Z3500,(R Z1234 u96 96)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u79 Z1596 79),Z2691,Z4113⟩,⟨Z900,(R u37 Z1913 37),Z2906,Z900⟩,⟨(R u21 Z1083 21),(R u108 (R u106 Z2154 106) 108),(R Z3209 u122 122),(R u21 Z1083 21)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2425,Z3639,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3817⟩,⟨Z455,(R u106 Z1758 106),Z2792,Z455⟩,⟨Z954,(R u101 Z1985 101),(R u121 Z2942 121),Z954⟩,⟨(R u85 Z1159 85),(R u108 (R u106 Z2260 106) 108),Z3291,(R u85 Z1159 85)⟩⟩,⟨⟨Z88,Z1435,(R (R (R Z2616 u52 52) u59 59) u179 179),(R (R Z3931 u12 12) u76 76)⟩,⟨(R u79 Z557 79),Z1808,Z2824,(R u79 Z557 79)⟩,⟨Z990,Z2025,Z3105,Z990⟩,⟨(R u32 Z1200 32),(R u14 Z2344 14),Z3322,(R u32 Z1200 32)⟩⟩,⟨⟨Z148,Z1553,Z2676,Z4034⟩,⟨Z777,(R u37 Z1873 37),(R Z2858 u117 117),Z777⟩,⟨Z1039,Z2057,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190),Z1039⟩,⟨(R u57 Z1245 57),Z2394,Z3517,(R u57 Z1245 57)⟩⟩,⟨⟨(R u79 Z343 79),(R u32 Z1614 32),Z2698,Z4130⟩,⟨(R Z906 u17 17),(R u101 Z1936 101),Z2910,(R Z906 u17 17)⟩,⟨(R u85 Z1106 85),Z2170,Z3231,(R u85 Z1106 85)⟩,⟨Z1325,Z2435,Z3649,Z1325⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1375,Z2580,Z3825⟩,⟨(R u106 Z495 106),Z1771,Z2796,(R u106 Z495 106)⟩,⟨(R Z962 u17 17),(R u101 Z1996 101),(R u121 Z3026 121),(R Z962 u17 17)⟩,⟨(R u85 Z1170 85),(R u37 Z2278 37),Z3298,(R u85 Z1170 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1446 u76 76) u96 96),Z2627,(R (R Z3937 u12 12) u76 76)⟩,⟨(R (R Z669 u69 69) u78 78),(R Z1813 u97 97),Z2837,(R (R Z669 u69 69) u78 78)⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z2031,(R u57 Z3117 57),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1215,(R u106 Z2356 106),Z3351,Z1215⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1560 32),Z2680,Z4055⟩,⟨(R u32 Z797 32),(R u101 Z1895 101),Z2869,(R u32 Z797 32)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u57 Z2080 57),Z3192,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R u121 Z1268 121),(R Z2408 u15 15),Z3524,(R u121 Z1268 121)⟩⟩,⟨⟨Z401,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2765,Z4134⟩,⟨Z923,(R u101 Z1941 101),(R u57 Z2925 57),Z923⟩,⟨(R u85 Z1110 85),Z2188,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u85 Z1110 85)⟩,⟨(R Z1336 u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3665,(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1389,(R Z2589 u122 122),(R (R Z3895 u12 12) u76 76)⟩,⟨Z528,Z1782,(R Z2803 u117 117),Z528⟩,⟨Z971,Z2009,(R u121 Z3037 121),Z971⟩,⟨(R u32 Z1187 32),(R u101 Z2310 101),(R Z3314 u96 96),(R u32 Z1187 32)⟩⟩,⟨⟨(R u65 Z117 65),(R u85 Z1482 85),Z2641,Z4018⟩,⟨(R u14 Z684 14),Z1825,Z2841,(R u14 Z684 14)⟩,⟨Z1026,Z2043,(R u121 Z3138 121),Z1026⟩,⟨Z1224,(R u106 Z2372 106),Z3425,Z1224⟩⟩,⟨⟨Z179,(R Z1579 u15 15),Z2685,Z4064⟩,⟨Z896,(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z896⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u121 Z2102 121),Z3200,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩,⟨Z1288,(R u79 Z2417 79),Z3551,Z1288⟩⟩,⟨⟨Z406,Z1725,Z2769,Z4144⟩,⟨Z929,(R u37 Z1960 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z929⟩,⟨(R u21 Z1131 21),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3252,(R u21 Z1131 21)⟩,⟨(R Z1340 u122 122),(R u108 Z2480 108),Z3689,(R Z1340 u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
