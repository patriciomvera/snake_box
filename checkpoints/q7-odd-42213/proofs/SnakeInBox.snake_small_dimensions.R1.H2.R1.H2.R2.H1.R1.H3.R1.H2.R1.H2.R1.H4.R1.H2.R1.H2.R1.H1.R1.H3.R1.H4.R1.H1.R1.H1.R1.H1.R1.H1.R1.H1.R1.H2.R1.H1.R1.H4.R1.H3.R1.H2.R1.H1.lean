import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s2646367 : Store4 := (node (node (node (node (node (lf 57349) (lf 1396149973036711974) (lf 3178789) (lf 57349)) (node (lf 14161191059) (lf 125907840311429) (lf 3539303) (lf 14161191059)) (node (lf 855771900466610318) (lf 14027432081) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 385069) (lf 57731139051561) (lf 385069) (lf 385069))) (node (node (lf 1543577607) (lf 12416639145) (lf 3506485) (lf 1543577607)) (node (lf 1237015) (lf 118210990497927) (lf 3539325) (lf 1237015)) (node (lf 55528894308389) (lf 972895731106496662) (lf 55528894308389) (lf 55528894308389)) (node (lf 3288719399) (lf 16040960177) (lf 3288719399) (lf 3288719399))) (node (node (lf 40133852209157) (lf 1548349) (lf 3227973) (lf 40133852209157)) (node (lf 14429642899) (lf 119310502125705) (lf 1376296) (lf 14429642899)) (node (lf 1368103) (lf 6376054863) (lf 1368103) (lf 1368103)) (node (lf 11215841098488869093392) (lf 16846110906) (lf 11215841098488869093392) (lf 11215841098488869093392))) (node (node (lf 6198790635083801870468) (lf 4228341815) (lf 3359063) (lf 6198790635083801870468)) (node (lf 7969714099905612644488) (lf 7449747535) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 127005875298439) (lf 129757741858980) (lf 127005875298439) (lf 127005875298439)) (node (lf 12550824083) (lf 3416479) (lf 12550824083) (lf 12550824083)))) (node (node (node (lf 1204359) (lf 101717107957927) (lf 3408169) (lf 1204359)) (node (lf 1220629) (lf 47834058006599) (lf 3285391) (lf 1220629)) (node (lf 999903581619536014) (lf 14430134419) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 1532079) (lf 15906676941) (lf 1532079) (lf 1532079))) (node (node (lf 4764917767) (lf 12416622745) (lf 3506487) (lf 4764917767)) (node (lf 47830433718279) (lf 127007486173319) (lf 3441023) (lf 47830433718279)) (node (lf 10773348927599370608644) (lf 14564384921) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 11879702695) (lf 130857723101360) (lf 11879702695) (lf 11879702695))) (node (node (lf 84122371432583) (lf 4094074925) (lf 3293511) (lf 84122371432583)) (node (lf 14429905047) (lf 972891882211803272) (lf 1474612) (lf 14429905047)) (node (lf 56628540153895) (lf 778321) (lf 56628540153895) (lf 56628540153895)) (node (lf 11879653521) (lf 25636487230) (lf 11879653521) (lf 11879653521))) (node (node (lf 13758472325) (lf 105015844192430) (lf 3318163) (lf 13758472325)) (node (lf 1269907) (lf 14027448519) (lf 1269907) (lf 1269907)) (node (lf 26940786663433) (lf 13208364209916567371846) (lf 26940786663433) (lf 26940786663433)) (node (lf 1387141674136125460) (lf 3178773) (lf 1387141674136125460) (lf 1387141674136125460)))) (node (node (node (lf 2483200005) (lf 105015642742935) (lf 3522857) (lf 2483200005)) (node (lf 1243022085866012676) (lf 56630687948871) (lf 3252619) (lf 1243022085866012676)) (node (lf 270353) (lf 1540282755446358086) (lf 270353) (lf 270353)) (node (lf 7315267629) (lf 1957999) (lf 7315267629) (lf 7315267629))) (node (node (lf 11208417415) (lf 12819341499) (lf 3350935) (lf 11208417415)) (node (lf 10256777044238822162438) (lf 1646665) (lf 1179664) (lf 10256777044238822162438)) (node (lf 99517145063557) (lf 16846151899) (lf 99517145063557) (lf 99517145063557)) (node (lf 16040452263) (lf 2056403) (lf 16040452263) (lf 16040452263))) (node (node (lf 84122371432581) (lf 12685107381) (lf 3539273) (lf 84122371432581)) (node (lf 10330320810210796666888) (lf 1794255) (lf 1638472) (lf 10330320810210796666888)) (node (lf 10847144912193109417990) (lf 15504023779) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 3557187603) (lf 3187075) (lf 3557187603) (lf 3557187603))) (node (node (lf 7674566190327676371080) (lf 175926021586976) (lf 3490145) (lf 7674566190327676371080)) (node (lf 846764701211852940) (lf 13893165199) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 10920940892388331929608) (lf 131407143297191) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 101716973625493) (lf 3326231) (lf 101716973625493) (lf 101716973625493)))) (node (node (node (lf 13221601413) (lf 855785096552431766) (lf 3326251) (lf 13221601413)) (node (lf 10268876933) (lf 12027736550504854511622) (lf 3375485) (lf 10268876933)) (node (lf 1351717) (lf 119311441649815) (lf 1351717) (lf 1351717)) (node (lf 12684992677) (lf 16040911055) (lf 12684992677) (lf 12684992677))) (node (node (lf 13745036271623) (lf 16845889723) (lf 3473729) (lf 13745036271623)) (node (lf 12282175639) (lf 12101532530700077023240) (lf 100065759117336) (lf 12282175639)) (node (lf 125906229502117) (lf 1826911) (lf 125906229502117) (lf 125906229502117)) (node (lf 3288719377) (lf 137454121795762) (lf 3288719377) (lf 3288719377))) (node (node (lf 110512261111941) (lf 516155) (lf 3260747) (lf 110512261111941)) (node (lf 101715631349911) (lf 13758931085) (lf 1867876) (lf 101715631349911)) (node (lf 100616656707719) (lf 13134568226422340206628) (lf 100616656707719) (lf 100616656707719)) (node (lf 12550840499) (lf 3260675) (lf 12550840499) (lf 12550840499))) (node (node (lf 1543675923) (lf 178127595151364) (lf 3391845) (lf 1543675923)) (node (lf 103364428988556) (lf 1513254010252492816) (lf 103364428988556) (lf 103364428988556)) (node (lf 828759099802173604) (lf 130857387475110) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 846776247694688404) (lf 3473689) (lf 846776247694688404) (lf 846776247694688404))))) (node (node (node (node (lf 141838207991812) (lf 1396149973036711958) (lf 3211559) (lf 141838207991812)) (node (lf 14161207443) (lf 112163609419908) (lf 3309933) (lf 14161207443)) (node (lf 999887088542466190) (lf 14027399313) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 163831125229612) (lf 1941613) (lf 163831125229612) (lf 163831125229612))) (node (node (lf 2617319431) (lf 12416639129) (lf 3522869) (lf 2617319431)) (node (lf 30238247673875) (lf 127007083520135) (lf 3359103) (lf 30238247673875)) (node (lf 55528088969221) (lf 999917878962077846) (lf 55528088969221) (lf 55528088969221)) (node (lf 4228259887) (lf 1958097) (lf 4228259887) (lf 4228259887))) (node (node (lf 22541666230281) (lf 4094124085) (lf 3293509) (lf 22541666230281)) (node (lf 118209782145171) (lf 972891882211819716) (lf 117659019165736) (lf 118209782145171)) (node (lf 30239724216359) (lf 14967070935) (lf 30239724216359) (lf 30239724216359)) (node (lf 11879702697) (lf 892989) (lf 11879702697) (lf 11879702697))) (node (node (lf 9731940485) (lf 4228309039) (lf 3424599) (lf 9731940485)) (node (lf 7969822190145161576596) (lf 6375989319) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 819750800968704134) (lf 125909249589412) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 837769598330101906) (lf 3449251) (lf 837769598330101906) (lf 837769598330101906)))) (node (node (node (lf 9798992004) (lf 105015777091751) (lf 3424553) (lf 9798992004)) (node (lf 29138736029715) (lf 56630687899719) (lf 3309935) (lf 29138736029715)) (node (lf 999903581216882830) (lf 14698569875) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 12483674284) (lf 15906676909) (lf 12483674284) (lf 12483674284))) (node (node (lf 10134560903) (lf 12416524441) (lf 3522871) (lf 10134560903)) (node (lf 47832447000599) (lf 127008023044231) (lf 3506559) (lf 47832447000599)) (node (lf 99517413531813) (lf 14564270233) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819243183) (lf 811091) (lf 12819243183) (lf 12819243183))) (node (node (lf 110510650499207) (lf 499765) (lf 3375433) (lf 110510650499207)) (node (lf 118209782145159) (lf 2703438) (lf 117659824472116) (lf 118209782145159)) (node (lf 56627600613383) (lf 778273) (lf 56627600613383) (lf 56627600613383)) (node (lf 1466419) (lf 25636356158) (lf 1466419) (lf 1466419))) (node (node (lf 13758734477) (lf 4228358193) (lf 3375457) (lf 13758734477)) (node (lf 1532059) (lf 14966989007) (lf 1532059) (lf 1532059)) (node (lf 10920688686960707141640) (lf 13208364209916567371814) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 1387137825643986964) (lf 3277077) (lf 1387137825643986964) (lf 1387137825643986964)))) (node (node (node (lf 4630683653) (lf 855785096552530086) (lf 3195179) (lf 4630683653)) (node (lf 10268876947) (lf 47834057990151) (lf 3449251) (lf 10268876947)) (node (lf 1319065) (lf 1540282755446358038) (lf 1319065) (lf 1319065)) (node (lf 4094009381) (lf 7449927759) (lf 4094009381) (lf 4094009381))) (node (node (lf 13355901063) (lf 16845873339) (lf 3375425) (lf 13355901063)) (node (lf 10268893331) (lf 12101532530700077023300) (lf 125353990062096) (lf 10268893331)) (node (lf 125906229469349) (lf 14967070875) (lf 125906229469349) (lf 125906229469349)) (node (lf 16040583343) (lf 1859795) (lf 16040583343) (lf 16040583343))) (node (node (lf 110510650499205) (lf 12685058221) (lf 3162443) (lf 110510650499205)) (node (lf 1261025489527685140) (lf 14631420108) (lf 125357748158536) (lf 1261025489527685140)) (node (lf 100617059377319) (lf 1876069) (lf 100617059377319) (lf 100617059377319)) (node (lf 3959873587) (lf 3195139) (lf 3959873587) (lf 3959873587))) (node (node (lf 7674638256168252850316) (lf 175925887369248) (lf 3514795) (lf 7674638256168252850316)) (node (lf 87971266199692) (lf 1712209) (lf 87971266199692) (lf 87971266199692)) (node (lf 10920940892388331913224) (lf 130857387704518) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 846777897163571364) (lf 3375385) (lf 846777897163571364) (lf 846777897163571364)))) (node (node (node (lf 11074183301) (lf 855784546461073558) (lf 3211569) (lf 11074183301)) (node (lf 12147957909) (lf 118211393167559) (lf 3391869) (lf 12147957909)) (node (lf 29140078370853) (lf 122609976533143) (lf 29140078370853) (lf 29140078370853)) (node (lf 11611185293) (lf 16040911023) (lf 11611185293) (lf 11611185293))) (node (node (lf 22541666164743) (lf 12550824091) (lf 3506497) (lf 22541666164743)) (node (lf 14429659287) (lf 12101532530700077006856) (lf 1245208) (lf 14429659287)) (node (lf 125906229436549) (lf 6376054863) (lf 125906229436549) (lf 125906229436549)) (node (lf 3288703017) (lf 1777849) (lf 3288703017) (lf 3288703017))) (node (node (lf 92919001391241) (lf 4228309039) (lf 3293515) (lf 92919001391241)) (node (lf 119307817394327) (lf 1062963875027648652) (lf 1884262) (lf 119307817394327)) (node (lf 127005875314855) (lf 13134550210374361710628) (lf 127005875314855) (lf 127005875314855)) (node (lf 12148170899) (lf 3293443) (lf 12148170899) (lf 12148170899))) (node (node (lf 1812127763) (lf 125907840344261) (lf 3539301) (lf 1812127763)) (node (lf 103364831641740) (lf 14027448521) (lf 103364831641740) (lf 103364831641740)) (node (lf 828755251310133384) (lf 57731273498697) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 846777897163456660) (lf 3490073) (lf 846777897163456660) (lf 846777897163456660))))) (node (node (node (node (lf 1106053) (lf 1396146124410372118) (lf 3309863) (lf 1106053)) (node (lf 14161240211) (lf 125358017388676) (lf 3342701) (lf 14161240211)) (node (lf 999903581619568790) (lf 5839151123) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1433773) (lf 7315693613) (lf 1433773) (lf 1433773))) (node (node (lf 4764803079) (lf 101716973658265) (lf 3359031) (lf 4764803079)) (node (lf 47830433718291) (lf 127008023109831) (lf 3383707) (lf 47830433718291)) (node (lf 55528894341157) (lf 999917328870719638) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449468967) (lf 1958065) (lf 7449468967) (lf 7449468967))) (node (node (lf 40133852274697) (lf 499771) (lf 3342661) (lf 40133852274697)) (node (lf 12282159239) (lf 972888033719779464) (lf 125355600674856) (lf 12282159239)) (node (lf 56628003282983) (lf 14967038159) (lf 56628003282983) (lf 56628003282983)) (node (lf 11879702673) (lf 25502253116) (lf 11879702673) (lf 11879702673))) (node (node (lf 11611021453) (lf 12819325111) (lf 3490135) (lf 11611021453)) (node (lf 7969822190145161576584) (lf 7449731143) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1384489) (lf 129757741613220) (lf 1384489) (lf 1384489)) (node (lf 1482805) (lf 3547567) (lf 1482805) (lf 1482805)))) (node (node (node (lf 1089541) (lf 101717107859607) (lf 3457321) (lf 1089541)) (node (lf 29138736029701) (lf 47833655336967) (lf 3342703) (lf 29138736029701)) (node (lf 1318945) (lf 119861130453138) (lf 1318945) (lf 1318945)) (node (lf 1417261) (lf 15906480301) (lf 1417261) (lf 1417261))) (node (node (lf 11208302727) (lf 833265998702641304) (lf 3359035) (lf 11208302727)) (node (lf 47832446984211) (lf 963883583378350214) (lf 3539327) (lf 47832446984211)) (node (lf 95119098552453) (lf 119311374549144) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226791) (lf 679987) (lf 12819226791) (lf 12819226791))) (node (node (lf 92919001325703) (lf 499757) (lf 3424585) (lf 92919001325703)) (node (lf 1253401) (lf 1695949) (lf 109963377180726) (lf 1253401)) (node (lf 56628540203047) (lf 193520355377184) (lf 56628540203047) (lf 56628540203047)) (node (lf 3691421747) (lf 210014103650366) (lf 3691421747) (lf 3691421747))) (node (node (lf 9731956871) (lf 175926021685296) (lf 3408225) (lf 9731956871)) (node (lf 1794203) (lf 14966972615) (lf 1794203) (lf 1794203)) (node (lf 10920940892388331929636) (lf 13208337187768711561254) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1387141674136010772) (lf 3326229) (lf 1387141674136010772) (lf 1387141674136010772)))) (node (node (node (lf 11074084997) (lf 855785096552530070) (lf 3244331) (lf 11074084997)) (node (lf 99516071190675) (lf 56630687883271) (lf 3187075) (lf 99516071190675)) (node (lf 1319057) (lf 1540282755446259734) (lf 1319057) (lf 1319057)) (node (lf 7315365933) (lf 7449927727) (lf 7315365933) (lf 7315365933))) (node (node (lf 13356032135) (lf 12819325107) (lf 3408193) (lf 13356032135)) (node (lf 118207768879251) (lf 12101424440460528091144) (lf 92369177608216) (lf 118207768879251)) (node (lf 125905424130181) (lf 14698569883) (lf 125905424130181) (lf 125905424130181)) (node (lf 1450033) (lf 1859763) (lf 1450033) (lf 1450033))) (node (node (lf 92919001325701) (lf 1564735) (lf 3195211) (lf 92919001325701)) (node (lf 1261025489527685128) (lf 14027432133) (lf 126457259802696) (lf 1261025489527685128)) (node (lf 96218610196615) (lf 59930430971941) (lf 96218610196615) (lf 96218610196615)) (node (lf 3691405331) (lf 3227907) (lf 3691405331) (lf 3691405331))) (node (node (lf 7674638256168252850312) (lf 55530236715013) (lf 3539297) (lf 7674638256168252850312)) (node (lf 103364831690900) (lf 5436465225) (lf 103364831690900) (lf 103364831690900)) (node (lf 101716168335497) (lf 130857387704486) (lf 101716168335497) (lf 101716168335497)) (node (lf 846777897163571348) (lf 3408153) (lf 846777897163571348) (lf 846777897163571348)))) (node (node (node (lf 13221666949) (lf 12416639157) (lf 3375413) (lf 13221666949)) (node (lf 99516071190661) (lf 127007486189767) (lf 3416479) (lf 99516071190661)) (node (lf 55528357437477) (lf 999917878962176198) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906349229) (lf 131407143362735) (lf 15906349229) (lf 15906349229))) (node (node (lf 40133852209159) (lf 16845856923) (lf 3522881) (lf 40133852209159)) (node (lf 100615582834823) (lf 114912455614661) (lf 98967321215016) (lf 100615582834823)) (node (lf 810742502202318980) (lf 778327) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 3288702993) (lf 1769656) (lf 3288702993) (lf 3288702993))) (node (node (lf 110511187435657) (lf 516151) (lf 3342667) (lf 110511187435657)) (node (lf 119307817394325) (lf 5436465223) (lf 125358687682646) (lf 119307817394325)) (node (lf 127004935774343) (lf 13134568226422339960868) (lf 127004935774343) (lf 127004935774343)) (node (lf 12550856883) (lf 3326211) (lf 12550856883) (lf 12550856883))) (node (node (lf 10134659219) (lf 112713432342661) (lf 3359079) (lf 10134659219)) (node (lf 14966595739) (lf 14027432137) (lf 14966595739) (lf 14966595739)) (node (lf 828759099802173576) (lf 57731273498665) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1499191) (lf 3522841) (lf 1499191) (lf 1499191))))) (node (node (node (node (lf 1204357) (lf 1396149973036613654) (lf 3375401) (lf 1204357)) (node (lf 7748434236364146507923) (lf 1630279) (lf 3211631) (lf 7748434236364146507923)) (node (lf 999903581619568782) (lf 14698602707) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1532077) (lf 200118431940652) (lf 1532077) (lf 1532077))) (node (node (lf 2617434119) (lf 12416622761) (lf 3424567) (lf 2617434119)) (node (lf 30238247673863) (lf 118211393151111) (lf 3408255) (lf 30238247673863)) (node (lf 55528894275589) (lf 14564384969) (lf 55528894275589) (lf 55528894275589)) (node (lf 7449600047) (lf 1941713) (lf 7449600047) (lf 7449600047))) (node (node (lf 40134926082057) (lf 4094124085) (lf 3227975) (lf 40134926082057)) (node (lf 14429642887) (lf 972891882211819656) (lf 100067638165556) (lf 14429642887)) (node (lf 30239321546759) (lf 122610177982670) (lf 30239321546759) (lf 30239321546759)) (node (lf 11879686313) (lf 25636487262) (lf 11879686313) (lf 11879686313))) (node (node (lf 13758505101) (lf 12819292335) (lf 3539287) (lf 13758505101)) (node (lf 18924920850) (lf 7449862223) (lf 18924920850) (lf 18924920850)) (node (lf 26940786663461) (lf 1892455) (lf 26940786663461) (lf 26940786663461)) (node (lf 1387141674136125476) (lf 3383707) (lf 1387141674136125476) (lf 1387141674136125476)))) (node (node (node (lf 1409359877) (lf 105015642841255) (lf 3506473) (lf 1409359877)) (node (lf 1243006692703223812) (lf 56629748359175) (lf 3482023) (lf 1243006692703223812)) (node (lf 270361) (lf 1761367) (lf 270361) (lf 270361)) (node (lf 3288703013) (lf 130307430383788) (lf 3288703013) (lf 3288703013))) (node (node (lf 13355786375) (lf 11584834534455804051482) (lf 3391803) (lf 13355786375)) (node (lf 47832446984199) (lf 1035941177416278150) (lf 92368640737296) (lf 47832446984199)) (node (lf 125905692598437) (lf 14967070931) (lf 125905692598437) (lf 125905692598437)) (node (lf 11745419407) (lf 2056419) (lf 11745419407) (lf 11745419407))) (node (node (lf 110512261111943) (lf 4094074925) (lf 3490121) (lf 110512261111943)) (node (lf 13745439023113) (lf 1794253) (lf 1490998) (lf 13745439023113)) (node (lf 10847144907794660253702) (lf 6913040483) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 3959857203) (lf 3162371) (lf 3959857203) (lf 3959857203))) (node (node (lf 1187857) (lf 175926021685280) (lf 3440993) (lf 1187857)) (node (lf 14698111123) (lf 16040714439) (lf 14698111123) (lf 14698111123)) (node (lf 10920940888539839889416) (lf 127008828350631) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 103916265447589) (lf 3277079) (lf 103916265447589) (lf 103916265447589)))) (node (node (node (lf 13221568645) (lf 828762948696850582) (lf 3309867) (lf 13221568645)) (node (lf 12147925139) (lf 12027736546106405347334) (lf 3219847) (lf 12147925139)) (node (lf 10805780625) (lf 119311441748167) (lf 10805780625) (lf 10805780625)) (node (lf 11879686309) (lf 1648378493358686254) (lf 11879686309) (lf 11879686309))) (node (node (lf 1122313) (lf 12819325083) (lf 3440961) (lf 1122313)) (node (lf 10268893319) (lf 12101532526851584983048) (lf 98966247473176) (lf 10268893319)) (node (lf 99517413499013) (lf 1126021967331868826) (lf 99517413499013) (lf 99517413499013)) (node (lf 3288719401) (lf 1728691) (lf 3288719401) (lf 3288719401))) (node (node (lf 110511187370117) (lf 4228341815) (lf 3244363) (lf 110511187370117)) (node (lf 1261025489527668744) (lf 15906480325) (lf 1753174) (lf 1261025489527668744)) (node (lf 127005338443943) (lf 59930162274341) (lf 127005338443943) (lf 127005338443943)) (node (lf 12282405043) (lf 3252619) (lf 12282405043) (lf 12282405043))) (node (node (lf 7674638256168252833928) (lf 178125716103172) (lf 3375461) (lf 7674638256168252833928)) (node (lf 103364831690892) (lf 5436416017) (lf 103364831690892) (lf 103364831690892)) (node (lf 101716168319113) (lf 127008761233574) (lf 101716168319113) (lf 101716168319113)) (node (lf 828761849185206420) (lf 3424537) (lf 828761849185206420) (lf 828761849185206420)))) (node (node (node (lf 13221798021) (lf 101717107875993) (lf 3391797) (lf 13221798021)) (node (lf 12147925125) (lf 127008023060679) (lf 3506557) (lf 12147925125)) (node (lf 29139809902597) (lf 999917878962176150) (lf 29139809902597) (lf 29139809902597)) (node (lf 1433647) (lf 1958125) (lf 1433647) (lf 1433647))) (node (node (lf 22541666164741) (lf 9224227824150620029082) (lf 3547567) (lf 22541666164741)) (node (lf 12282159251) (lf 110514274869385) (lf 109962437656616) (lf 12282159251)) (node (lf 1026915284316102788) (lf 778319) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 3288670225) (lf 16846119099) (lf 3288670225) (lf 3288670225))) (node (node (lf 110512261243017) (lf 516143) (lf 3178833) (lf 110512261243017)) (node (lf 6789122479188201341064) (lf 6376005711) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 127005875364007) (lf 129757741859012) (lf 127005875364007) (lf 127005875364007)) (node (lf 12282388627) (lf 3350935) (lf 12282388627) (lf 12282388627))) (node (node (lf 10403094675) (lf 125907571875973) (lf 3424615) (lf 10403094675)) (node (lf 14966546575) (lf 114912724066449) (lf 14966546575) (lf 14966546575)) (node (lf 828759099802157192) (lf 57731273269289) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 34638307581975) (lf 3326235) (lf 34638307581975) (lf 34638307581975))))))
set_option maxRecDepth 65536 in
private def p2646367 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc4226fc28b0621 0x11ba270c2910676 0x852271c3f70926 0x4c40fd44e583ae) (w 0x127423c44e7813e 0xf9c230831488f3 0x1182274c0d507e6 0x129421244eb894a)) (q (w 0x126a277c3f309db 0xb6407c44f1893a 0xec01f800289e7 0x13de1da837489eb) (w 0x13e61f184a90795 0xeb418944fb88c6 0x25404e800a89fb 0x13fe25284a2813b))) (q (q (w 0x2dc00545018932 0xcac26845038166 0x127421a45058976 0x115624b84548a0f) (w 0x128c284c4a508d5 0x1182286c34d0a17 0x11cc23845098a12 0x143e283841e88e3)) (q (w 0x11b2288c29f0641 0x8ac25e4513893a 0xa8419144bd8452 0x145e12e83ca8a2b) (w 0x10ca28cc4a50865 0x44c081451b89da 0x105c234845a8207 0x85a28ec1830596)))) (q (q (q (w 0x76c0fa451f82b2 0x60c1ef84188a43 0x148e0ac82188833 0xb1a292c09b0991) (w 0xfc2293c2c505aa 0x65c0c543f187be 0x14a624e841e832f 0xde2295c2a10641)) (q (w 0x1464251452d82b6 0xede1db83208a33 0x60a297c4a508f9 0x146c1374417882e) (w 0xe3e1c783a88a37 0x1362298c3830751 0x14041e2453386c2 0x14d611484c88a03))) (q (q (w 0x87425c45378976 0x8a426344b7896e 0x133a25bc4b70446 0x80225cc4bb0446) (w 0x146c10044c784ba 0x141c24d451b84ba 0x102c24984368a0f 0xbb419983468a73)) (q (w 0xee2080c1090202 0x11542434333877e 0xef222ac3970596 0x13e4213453b845a) (w 0xcf429ec20109f3 0x124c231453f84ba 0x145c18884a908c7 0x14fe19e853f075a))))) (q (q (q (q (w 0x11bc226c4930899 0x109a2a0c34d0572 0xf52213c4a90926 0x150e00184150922) (w 0xb2a2a2c3c10771 0x8f41e0445788ae 0x151e0ed83b9010e 0x7da2a4c1cd03cd)) (q (w 0xcf4188454b83ae 0x153e0e682008a9b 0x21a1eec3df07b9 0x6640c543df83b6) (w 0x13940fb81f504ca 0x25c005455183ae 0x15560ee83b88aa7 0x10a4232c47308c9))) (q (q (w 0x2c04b85208853 0x4840b644e789ce 0x14860ee818a82db 0x107a2abc25d0a79) (w 0xe241af45138a26 0x156e287826e8ab3 0x141c1e2455d83d2 0x158612582730abf)) (q (w 0x734087824b0a35 0xc5421482048ac7 0x81619e80ab039a 0x10a62078473089d) (w 0x484299444f8572 0x107c2b2c1e70232 0x9cc1c1843507c2 0xff22b3c24b0ac2)))) (q (q (q (w 0xd0c18f43fd87ca 0xe04227816e8ad3 0xf5c1ea8002889f 0x7c16a82828ad7) (w 0xcca16ac3610752 0x62c169856d860e 0xd7a2b7c38b0712 0x106424642d585aa)) (q (w 0x15ce17985308ae3 0xc243849707a5 0xf24053833f072e 0x852243c2070a2e) (w 0x15ba2bac15f0a42 0xe2c0af8575041e 0x15e60eb81f28aef 0x7742bdc2390771))) (q (q (w 0x15f60af818b0aea 0x10aa208c3e50821 0x76c005442b87ca 0x16060ab818a8aff) (w 0x60a1f2c3e50845 0x4e42bc44238a86 0x152e10e854a8a87 0x62a2c1c047056d)) (q (w 0x15fa2c2c25304a2 0x15fe0fd81f50262 0xfd219bc0ed066d 0x102220fc41f093a) (w 0x6c0fa458788f2 0x162e0cc81f48b13 0xf9c2c6c4a30a2d 0x43c1a6846b0b1f)))))) (q (q (q (q (q (w 0x164e10e85788b23 0x1160238045095d 0x3522cac21d09c9 0x1fc2a344ef89de) (w 0x34005830901de 0x6bc0d684870216 0x28426381d5033e 0x1fe12e8141040e)) (q (w 0x3be1e883cf0005 0x154a085c22709cd 0x16142c981f50036 0x103200dc1d7043a) (w 0x28418a419f891e 0x6e0af801a879f 0xb4a1e8c0a701a9 0x124c1fb440d81da))) (q (q (w 0xe5c12c8570890f 0x123e1e383cb034e 0xe3a227c121089d 0x7ec0ed800b0276) (w 0x11c06a44c783ea 0x55c2c2810a89cf 0x163419c807e8217 0x103203fc4250946)) (q (w 0x45407d80f500ce 0x22412081bf0962 0x10cc06b826f04e2 0x11c03f83e707e6) (w 0x135c14f82a509a2 0xd9c143853f04ba 0x12ec087836f0282 0x133c08584c102c6)))) (q (q (q (w 0x14ca00dc0350036 0x23406b407f8232 0xc27a83f701eb 0xf5c23783d507c6) (w 0x60c1708415069a 0x97c2b381bb091e 0xd9c1e583c704b2 0x6d42b9410b821e)) (q (w 0x1264139834d078a 0x42a1eac43308d6 0xc541d683050152 0xf9c23084a30622) (w 0x43c125833d07aa 0x814267815b0982 0xdbc1b88141050e 0x42e00d84c90976))) (q (q (w 0xb54179844f09b1 0x81626882870752 0xb56090838102dd 0x13642bb82090add) (w 0x102406a80a105aa 0xf1424d83e107ea 0x92c02381410706 0x1fc0b5420982be)) (q (w 0x10dc1f1840b05aa 0x82410281b504e6 0x43c1258563099e 0xdbc1b88141008e) (w 0xa9400d84c90976 0x42c26b829f09a2 0x56c2b184ce80ff 0x504264807f0982))))) (q (q (q (q (w 0xd3200dc01b0976 0xd1a03fc3150a12 0xf02085c2ed0662 0x5ae1d8857d030e) (w 0xef2102c30d0771 0x7342ab42098656 0xf5625284068753 0x8121ebc55b03cd)) (q (w 0x40c08080e9041e 0xbb4178816b0226 0xca419582ad05a2 0xdbc01a8223077a) (w 0xea426741018036 0x146a080c1010282 0x6b41258109021a 0x12e40b181cd035e))) (q (q (w 0xca41de82230456 0x40419c833d09ae 0x6c06680350282 0x40e0f185448203) (w 0x78c07683c10409 0x6b405d80b3020e 0x3640b18189035e 0x3660f282230456)) (q (w 0x42611e823b0771 0x42408382350af5 0x2e4059830d0206 0x36c15682d105e2) (w 0x3641de83290656 0x79400d836f006a 0x6240b140d98202 0xee41de81e30456)))) (q (q (q (w 0xcbc19580b90166 0xbb40858347055a 0x40406c80350636 0x3660f2801b06de) (w 0xef206dc03701bd 0xca426481018452 0x41e06c801b0207 0x12dc114853f0995)) (q (w 0x6c06682870282 0x1322085c10701b2 0x14fc26740d981b2 0xa1c2c2814102be) (w 0x5ae06c810709ae 0x58c09b81a9098d 0x7d40ed81d70016 0xba40b5857f03f6))) (q (q (w 0x40419582ad059a 0x36400d809d020e 0x6e01a83710216 0x85204ec2d706c1) (w 0x12a206cc2230172 0xd441bb41078926 0x75c2c485928217 0x30c1848320826f)) (q (w 0xcc01a821682d7 0xe4c1ca851c806b 0x6be1d5836c8353 0x11fa102c35106e9) (w 0xf5423e4107820e 0x8ee0af8212846b 0x65a075c0eb047d 0xbc1bb41978356))))))) (q (q (q (q (q (q (w 0x8f61da81f68357 0x85a178c3dd0005 0x4ec0fb431b82c2 0xdbe0d88212865f) (w 0x75c27281ad042d 0xdc61a7836a835b 0x7da1d4c2a3058d 0x95410c43d58b16)) (q (w 0x8cc1dc43dd8282 0xf8e21f843c87c3 0xf9e145834f06d9 0x84a0d6c1ad0aa1) (w 0x124c23f43f78062 0xe2413d835e8817 0x10561a88372881b 0x4da212c5010795))) (q (q (w 0xdec1f34137843a 0x10f611083bc87cf 0xa1edc3db0005 0xf6400143d387a6) (w 0x60e20981828007 0x8ba1ecc42d045d 0x114c165422f885e 0x10b622c82ca8827)) (q (w 0xb2a217c45b0595 0x12941ec42cb88ba 0x8be24e822e87b3 0x104a1fdc47307f5) (w 0x125c1e94413892a 0x60e24b818287a7 0x111a21fc4910881 0x122400144418922)))) (q (q (q (w 0x10b6244842c8007 0x1122221c4690885 0x11a41ed444788d2 0x10be234842e87b7) (w 0xfb21ffc43107fd 0x15d410c43ed8862 0x7440e784228863 0xf5400a813e8893)) (q (w 0x56c1bb413f83ee 0x12b4215820287ab 0xc14146856a889f 0x108a229c313062a) (w 0x15aa0a2c1450296 0x1ec07344238146 0x5a60b4820680f7 0x7fe06a81ff02e1))) (q (q (w 0x76c18480c1010d 0x7fa22cc09701d2 0xfba0ffc41107fa 0xbc21f7c0b10006) (w 0x80a22dc03f0076 0x106417881d30146 0x48c08e81470286 0x80a22ec17302e2)) (q (w 0x118605181d583aa 0x116e230845b08b9 0x29c001c00307d5 0x5cc23080110122) (w 0x10ac0ff80d701aa 0x116a0ffc41107fa 0x1da22dc42b0822 0x108a031c06300a6))))) (q (q (q (q (w 0x5a406a4423814e 0x1176063851482d3 0x14aa234c4ff07e5 0x104c22f446f818e) (w 0xfc416542f985f2 0xe001809087e3 0x9da014c02906d9 0xc22280d7008e)) (q (w 0x9c014427785e2 0xdb612c83ca8053 0xf1a014c34f0051 0x104e19f834d05c2) (w 0x2a222c25904dd 0xec1e8445f803e 0x11ce008816e87a3 0xa6223ec3fb01a5))) (q (q (w 0x120c1c34299888e 0x12341cb4447885e 0x1116122844488ff 0x12260db81bb082d) (w 0x12361cd815f06e9 0xf2a248c3e30889 0x1256219849389fe 0x125e138853902e1)) (q (w 0x121c06a80a301cd 0x9bc219843707b2 0x39e122825703a6 0x1144073848908b5) (w 0x10bc16582bb07fe 0x11c12e833f0692 0xaee24a826e81cf 0x9ba1b6c36d0a39)))) (q (q (q (w 0xf321ecc487086e 0x14641e6445189fe 0xf6c244445b84e2 0xd6c2c3816e8937) (w 0x81a24ec34f0292 0xff41e844a389de 0x12de02384d0894b 0x111413884610935)) (q (w 0xf2c25683e30856 0x1164005449b84ba 0xdf426a81610973 0x15e409b811902de) (w 0x67c21b826f0482 0x50406b83f9090e 0x6b410b82550112 0x8740eb80c90b2a))) (q (q (w 0xde209bc4d3099a 0x9042c944c78736 0x10dc0b7826f0232 0x35c1fc8487033e) (w 0x13641c081ad0112 0x85c0a0859504aa 0x4dc06481d7043a 0x9da09bc4b7099e)) (q (w 0x13b41fd846107a2 0x9ba13bc407081e 0xcfc21743f98abe 0x126c25284ac8997) (w 0x122426584a58796 0x5bc1ab83f9048a 0xe0413a827702e2 0xe04073427784ba)))))) (q (q (q (q (q (w 0xf4414c82b681cf 0xff40ff844d0912 0x12b425482f503a6 0x39c1e585910a7a) (w 0x7fe12e838104ee 0xbc41e4842708c1 0xcfc24582cb072e 0x97413a849b0996)) (q (w 0x9bc1e1835c8533 0x129c09183e308f2 0x39c1e5849b095a 0x7fc0a181470532) (w 0x12920a1c25d0702 0x9dc24e80e70246 0x9741c081430292 0x50e19f845681cf))) (q (q (w 0x79426880e709b1 0xd32073c137096e 0xdda09bc0d709c6 0x39a0a3c3250766) (w 0xa6c16940e7821e 0x10cc276820283ff 0xbfc13e82c884ef 0xbfe28382728533)) (q (w 0xd7614d83450639 0xb1629382850589 0xe5e1818053058d 0xddc1b981b102c5) (w 0x2c1cb84b082c7 0x7142c280f08363 0xb4c08a806301da 0x9f400e80190606)))) (q (q (q (w 0x12c418180530592 0x11640d8829b0016 0x14e029829880c7 0x149a031c32700c5) (w 0xd1425882d30096 0x31c2378323060e 0x39c03183270542 0x18603082c48097)) (q (w 0x18e16380170585 0x133a076c2850585 0x10cc13841b1843a 0xc7419c825d0b1e) (w 0x5241be8496838b 0xb4a142c4db04ba 0x6fc0e28299860e 0x18403182fb05fa))) (q (q (w 0x1860378165019a 0x10c0df828509b1 0xecc01683770087 0x184002846f058a) (w 0x18414f804280c3 0x39c02581b1064e 0x12e0a484968087 0xef2030c4ff0791)) (q (w 0x10e07383270086 0x10a037c3090015 0xd32021c4d7021e 0x39e17a82b305c6) (w 0x6c617082dd06d1 0x6e1b9801b06e9 0x6aa0e2c24b0789 0xe241b241ab805a))))) (q (q (q (q (w 0xc7c17682ae850b 0x38a14dc3090642 0x6bc26f40e38176 0xe2c09c8360835f) (w 0xabe1a883608543 0xdba159c35106bd 0x58408542c58366 0x75c1fb859485c3)) (q (w 0xbb61a8801a85c7 0xc0e05280a905e1 0xdbe22b82cb08a6 0xb0e193829f0585) (w 0xf221cbc3270779 0x94c2a14107820e 0xcbe04f832e84a7 0x10821e1c3510771))) (q (q (w 0x97427d43d188fa 0xa741b943f7867a 0x89409981fa853b 0x18e03180ec8843) (w 0x37a076c22903e9 0x5f2213c11700b6 0x9dc13741c98392 0x114e0df827084ef)) (q (w 0xc8a230c29f0a4d 0xa62153c0c7054e 0x149c190832305d6 0xb40188327058e) (w 0xc860a4853e8533 0xd8a23ec33d0a2d 0x974101448b86a2 0x58c14c8376892f)))) (q (q (q (w 0x14341e64299853e 0xa661a882988937 0xef224ec3070ad1 0xc1c18f44a58446) (w 0x13361cf835e896f 0x129226ac15b042d 0xe7c1b044e38656 0x13d61c5836089df)) (q (w 0x1ba280c24b04dd 0x1be191831f0556 0x141e04980990015 0x97428d834b0a79) (w 0x55c0e1817c8697 0x145600f813c8a13 0x34a224c44903d1 0x32c28f43d987b2))) (q (q (w 0x8160af82048a37 0xa0a28fc13b0505 0xcf41e3452785ae 0x131e0ab84c68a57) (w 0xdd4299c2ef0559 0x154096817e8a7b 0x9ae13581e6825b 0x1182171c21d05c5)) (q (w 0x2414d4461864e 0x3de16c80f68537 0x5ba29fc12703d5 0xda20a5c14b0076) (w 0x29418945438516 0x4a60c781288627 0xd2e0e6824b0695 0x5f22a2c2f50a39)))))))) (q (q (q (q (q (q (q (w 0x12ea2a3c04d02b2 0x53a2a8c4d70652 0x1472202c3db080a 0xb2a0dec2f9037a) (w 0x3f407d455785e2 0x4840f540f981f2 0x5f400a817881f7 0x3f62c08378802b)) (q (w 0x86410a81530a41 0xbc15645218442 0x115c22082968ab7 0x110620c847e852f) (w 0xf3e10d8287079d 0x11fe1b0851506bd 0xd6228ac09901bd 0x9b20c9c193032a))) (q (q (w 0x7440a241958a1e 0x93428e4145839e 0xa2c0d74359848a 0x24c0598426835f) (w 0x109e02381728167 0x6be275852f035d 0xfdc27e844f0799 0xfde19e80ab04ba)) (q (w 0x102c26f83ab0a85 0xcf429584a908c6 0x137e1d684de8a1f 0x145c27d84fd089d) (w 0x97427dc0ab089f 0x150e09081e68a5f 0x5ca025c25d0095 0x79a2afc2730a72)))) (q (q (q (w 0x74c1004563839e 0xcfc1c983c68403 0x4740dd81728acf 0x14060878500823b) (w 0x105a2b4c1830805 0x14522b7c25f04b2 0x59c2a7451580aa 0x444229416784da)) (q (w 0xc4417283c688a7 0x25c04342e58682 0xd061c283c4810f 0x5bc0b981a102a1) (w 0x15ce12e83c88ae3 0x4a60b7812902e1 0x5be124812503d9 0xdda0b8c24d0681))) (q (q (w 0x3c239434182c2 0x3c008817288e7 0x15c62018570801f 0x15d608d824903d9) (w 0x752123c2470ac5 0x96c20b41d5815a 0x4be09784f484b7 0x158e1218249082d)) (q (w 0x3522bbc1330915 0x2f429140398072 0x70c0e3818a817b 0x99c132818a8a47) (w 0x92409281e684cb 0x13541da83d4824b 0x774291817c84cf 0x56c13384d50582))))) (q (q (q (q (w 0x15e605c81ac8583 0xef229ec53d06ed 0x70c00a457b865a 0x15fe2ad817c8afb) (w 0xbbc0c581c70582 0x13dc1ea83bd0366 0x85c0ee83b50432 0x161e1cd83748583)) (q (w 0x7ea2c4c52706c1 0x149a2c5c09b0b0a 0x149e1b18361003a 0x7ec0ec812b0315) (w 0xd920fdc58503ea 0x161a1b2c38904f6 0x15fa2c0c18b0b02 0x77427b82ef0a46))) (q (q (w 0x99e0ad84d504ce 0x14f2160c15b0581 0x994290453d82b6 0x41e08383708aff) (w 0x14f21b8c3a50029 0x14f611082c1018a 0xa4614a82910aad 0x96a14ac1cd092d)) (q (w 0x161c0c5425784ae 0xb0611082c084b7 0x6a299c53302c5 0x4ec1b145578722) (w 0xc41bb458784fe 0x9fc09a848a8063 0x163620f81ec826b 0x6a214ec3990539)))) (q (q (q (w 0x16461e583c704b2 0x62a190c28b0641 0x994218448d891a 0xee01d80d48863) (w 0x4de0878047026d 0xc322c9c11b03cd 0x8fc042c085066a 0x2f211fc1dd0aaa)) (q (w 0x87c2a340bd843e 0xd601a82e0843f 0x3c2070c05101c1 0x156c07e40e981d2) (w 0x3c60c4839b0a12 0x74405283d103d5 0x626209848e81fb 0x5bc0f681270891))) (q (q (w 0x8e011815082df 0xde427f8391078d 0x1fc1a6828708d6 0x13dc1e74151867a) (w 0xf1c12a839106f2 0x13fc275833d0796 0x9ca1e7c15b066b 0x63e12481ed031e)) (q (w 0x13a21e8c0330431 0xdba146c03d051a 0x15c21b7c33d05ea 0x2a401d43d387a6) (w 0xa36054828c8077 0xcf412e84f90529 0x9bc12c8488852b 0xfa4047444984e6)))))) (q (q (q (q (q (w 0x1b403843e981de 0x13de11583bc80e3 0x7a20cac1950a85 0xfcc29484eb09fa) (w 0xc4227cc0d307ea 0x107407d43118756 0xeae1d6854c81f7 0x11dc1f284eb0a86)) (q (w 0x8d416a447b88f6 0x163406b44fd87ce 0x48c13a835a8a8f 0x97c0db82708247) (w 0xd6e02480de84eb 0x23a2aac4ff0825 0x118c2a6408f83a2 0x153620982dd0952))) (q (q (w 0xbc2008c01107d1 0xf6a1f4c08d0116 0xa2c2c1455b81ea 0xbec17e82d28ae3) (w 0xc16182831285f7 0xc4e275812306dd 0x96401182490ad1 0x9c40b9816d04e6)) (q (w 0xf8c13a84110242 0x15bc0e783d68047 0xdb20b9c1bb0912 0xa241f184ff04ea) (w 0xd342a0847508d6 0x79a124c33d0702 0x100c09381830486 0x2bc092814f080a)))) (q (q (q (w 0xf942a781d50406 0xdda092c1cd0856 0xe6420a4127853e 0x6c416f8310829f) (w 0x154419e84928363 0x53408341d5819a 0x8406b410784c6 0x80e0d98268829b)) (q (w 0x90e1b0819b08fd 0x32c131c0c30015 0x6ec126855e84d3 0x93c2c94271821e) (w 0x6e60dc82f8849f 0x10441f2826b02d9 0x13241f381210902 0x86427281cb0282))) (q (q (w 0x2e4111825501b2 0x1494111857881b3 0x584283416d83ca 0x1302135c223042e) (w 0x1544160833501f6 0x132406683bd0652 0x9ac0e5808902da 0x3ee111850702c2)) (q (w 0x46419a841d03d5 0x138c1de85270aa2 0x141c0b080fb09b2 0x5b42648223019a) (w 0x9ac1da81cb0112 0x3a400540fb8172 0x10c4032804900a2 0x43408880df0962))))) (q (q (q (q (w 0x66415784d880a3 0xdc028838305aa 0x13c406f826f038a 0x129c08983e30822) (w 0x9540a083cb095a 0x141407d8215042e 0x13040668551067a 0x1294194832b04ce)) (q (w 0x5b4264824b0862 0xf942b240518446 0xe441cf852b095a 0x1440e583b50036) (w 0x15440b684c90496 0xcac13384c1019a 0x2e425283290446 0x150c23184de80a3))) (q (q (w 0x124c1e5841d0952 0x3640b684c90496 0x19602884db06fe 0x93c0c8800f011d) (w 0x120c1f683870aea 0x10740e2842f0596 0x124a007c499080e 0xe4c00781af07ba)) (q (w 0x88c06680650a1e 0xdfc05c816d0992 0x3e19e805109b6 0x77c0e3812d0015) (w 0x88c05e82150a42 0x5400540518172 0x83c291821f00cb 0x11aa047c1df03ba)))) (q (q (q (w 0x14412a834d03aa 0x45c03b40bd894a 0x12c402d817f0336 0x2f206cc2f305ee) (w 0x3c26080d9067a 0x2cc25840bd8446 0x145400540b38222 0x2f2059c10d0166)) (q (w 0x5642bf80b3038e 0x2e4028808f042e 0x3e00784c10446 0x33400785050949) (w 0x3c2a884a4801f 0x48c0a2400f819a 0x107423b811d0a86 0x1461bd834f080e))) (q (q (w 0xd3c028847b0625 0xa2c023837b0a82 0x1324125810f067a 0x11c27480a10b2a) (w 0x43c145833d09b2 0x132427e800f0976 0x13a405084d90b2a 0xa2c023833d021e)) (q (w 0xcb425d843d0982 0x146007830f0562 0x15c400985010005 0x10cc1f9844b01ae) (w 0x2a402882550926 0x11c08784e9014a 0xcb419e843d0982 0x13641bd830f0562))))))) (q (q (q (q (q (q (w 0xe00784bb0516 0x10bc25681730045 0x9c412482f5091e 0x7f402383810242) (w 0x12ec19e810f0496 0x8741de4013801e 0x10f426080130992 0x3c18782b1065a)) (q (w 0x992001c4d90006 0x130a009c015038e 0x95428040158086 0x73412582768047) (w 0x22c09080fc80a3 0x2ce11383bc811f 0x13a205cc39f0565 0x53a05ec33b0512))) (q (q (w 0x92c1eb40d9854a 0xcec17a807e81d3 0xf401380d481f7 0xc60188162804f) (w 0x106c05480390381 0x68c20b818307b6 0x40201cc27304de 0xe9c16440d58652)) (q (w 0x15e02b82c881fb 0x50414383b70435 0x13da08ec36b06d2 0x30400541238652) (w 0x31e03780c7025b 0x13ea042c0850211 0xe241594145867a 0x10401e856a82db)))) (q (q (q (w 0xca405d84b6807b 0x646270851c8307 0x1a613e806905b5 0x85a024c04900e1) (w 0x114a038c1df0186 0xb64141419984ba 0xafc24540198032 0xd440ba817706ee)) (q (w 0x66e16e81b082ef 0x3c416682e9071d 0x722078c1c3098e 0xd020d7c05b0456) (w 0xc2c19941b18546 0x7d410683de8383 0x6cc10d41c983ae 0xab20d9c15f040a))) (q (q (w 0xbbc0eac2d3081a 0xc24004835106ee 0x82c0fa41eb8616 0xb4a105c1d70462) (w 0xb5c141820d853a 0x13940f7836306c2 0xec40038351047e 0x1e18580830612)) (q (w 0x1c10581eb06e9 0x752003c3510102 0xdd410d82ef0186 0x8e41df800906ee) (w 0xd440eb80070772 0xd8416b820c8103 0x13940f8852706c6 0x8e404081c900fa))))) (q (q (q (q (w 0xee40848233077e 0x1e0eb8351000e 0xd440af82a10315 0x7c427a4081800e) (w 0x1f40d982170316 0xd44040800703ae 0xd840ce81f880fb 0x1f412d80838272)) (q (w 0x75c1a880070102 0x62c18683e0800f 0x149c1c582d103f2 0x4ec2c38361055a) (w 0x8140b0800b000a 0x75c1a8837506e6 0x6c4005407d800e 0x20c1b1801d0a4e))) (q (q (w 0x1c0eb83510272 0xb3c14184cc803b 0x86c11c83b9061a 0x6c40b083770066) (w 0x1f400381d706a2 0x740c580070016 0x20409d84ee8103 0xab2040c07d06a2)) (q (w 0xddc019800b0b0e 0x2040af839d0366 0x1f400381d706a2 0x1f615583408067) (w 0x2c140839905a5 0x740c5856d099a 0x75c1bb837302be 0xd44019807d000e)))) (q (q (q (w 0xb4c2b6848c8103 0x2c09d83630502 0x1f400381d7003a 0xcc04082a506a2) (w 0x7629c8426800f 0xd1a019c1dd032d 0x1612040c2cd059e 0x149c210837502ae)) (q (w 0xd6a041c3510266 0x15141a640c3816e 0xf2c0d383c682bf 0x60e1a18182832f) (w 0x6f207dc28901f5 0x9ec0b6419d8372 0x15dc099858882db 0xe840bf41a786a2))) (q (q (w 0x69c0418361002e 0x8941a885770266 0x1ac1c682da8107 0xb4c154814e80d7) (w 0xada0a7c3510ab2 0xf8c0b341a784f2 0x11d42aa41678856 0xaba0d8c3f307fa)) (q (w 0x30a0d9c2ed073e 0x75c10b40c3822e 0x6f619e81968373 0x6620e4c33d0a5d) (w 0xdb20ccc4ad07c6 0x13fc13a817105ca 0x11ac1f184f109d6 0x12b20eac47508da)))))) (q (q (q (q (q (w 0x7ae1b6851d0922 0x81619e854d0699 0x9340dd82ff02e1 0x83628c82748417) (w 0x83e13a85190379 0x10cc21d84710aa9 0x6660cc847c8437 0x7ac17a82890a81)) (q (w 0x26604c80e0843f 0x8ba070c3510541 0x9ba111c1d304c2 0x59c2a442258222) (w 0x108c0a1416787ca 0x118c1d581e6845f 0x14ac25684a907ca 0x9d42b18448847f))) (q (q (w 0x5841e882e08493 0x77c074845f04aa 0x46400384c90396 0x1404030843282c3) (w 0x2c05f821504aa 0xd8400f8161006a 0xe441cf83bb06be 0x132408783510036)) (q (w 0x7041694035800e 0x3e00784ba80c3 0xb742234035806a 0x13c423883c5069a) (w 0xcf411f84a70956 0xcc41e041618a56 0x77c18483c3063e 0x135c03e826908be)))) (q (q (q (w 0x63425d810f02c2 0x11fc08c801f030e 0x12941cf835f06c2 0xd4c1258035087a) (w 0x6c1c880070992 0xb4a003c4cf06a2 0xc6429e401f8502 0x84c10c83b507aa)) (q (w 0xd621e815b0442 0x1062001c00309a1 0x16140fa4161849a 0xcf4107821e8383) (w 0x87e02184c88397 0x812001c00309ad 0xe040e541d583aa 0x144c0af41cb8416))) (q (q (w 0xaec12f825902de 0x86c28042058496 0xbc41ed82cb0ade 0xa34102808d0116) (w 0x1152102c10f067a 0x13fc238852b0826 0x6040b88499093e 0x155422a4205840a)) (q (w 0x126427f852b037a 0x8120dec49f08e2 0x132c0af4205821e 0x9c41248275049b) (w 0x91c127c047021e 0xff4294843b08ea 0x96e1c083f507f6 0xe0416a802707a5))))) (q (q (q (q (w 0x129c0c44261808e 0xa4c1ed418988da 0x7b420b851d011a 0x83c0c48529048e) (w 0x92c087808f0416 0x23e2648121067a 0x150c22083ad03a9 0x82c0c48529048e)) (q (w 0x83c090808f047e 0xcf4264824b021e 0x92428c852a811f 0x756107842f08aa) (w 0x4dc03c855b0491 0xbd405e821b0362 0x1324087828d03aa 0xde203cc047067a))) (q (q (w 0x19205ec399054a 0x1c400d807d074a 0x14b2032c4cf0442 0x146c18c800b06e2) (w 0x1941da843d09aa 0x9f4161406580e2 0xfd4204826080e3 0x10e412741378242)) (q (w 0x984207819f08e2 0x4dc294824704b6 0x4842a3808b011a 0x92c023810f0702) (w 0xd9c02184c909b2 0x133c00784c1000e 0x4c005413789a2 0xb0405f80c5006a)))) (q (q (q (w 0x194267815b0442 0x4dc267822102b6 0x19610284c48027 0xf3c01a84330045) (w 0x194011c013099e 0x794003836700f2 0xd6267800f0026 0x12fa032c00f099d)) (q (w 0x134c0328023011e 0x1c1b381e5006a 0x8742bd40238026 0x26c2bc4035899e) (w 0x874009830f006a 0x4e01184c9099e 0xc6c011c09f0aa5 0x133c10e81d7035a))) (q (q (w 0x8ec01181c0806b 0x1e60eb821d05c6 0x4012809101a1 0xb74216829707d6) (w 0xfcc2318305062a 0xf2c19a81510952 0x43c03c82550422 0x28426b800f067a)) (q (w 0x79410e8397006a 0x4c15884cf06ce 0x9624a85008003 0xec01c4035867a) (w 0xe6046808b07b6 0x35c27c802102dd 0x7ac10d81b10072 0xd412f82590ade))))))))) (q (q (q (q (q (q (q (w 0x6f40b881890a52 0x3c26c833d021e 0x2a010c24b09ae 0x1f416983a300e2) (w 0xc8c1d983450036 0x5ac0648511093a 0xd9c0108327053e 0x132400984cf000e)) (q (w 0x13cc28f40018002 0x16141af8361010a 0xa841cd839f0316 0xe8c163400786a2) (w 0x7f40858163005a 0x492009c3510002 0x12ea010c26d0342 0x48c26b40358456))) (q (q (w 0x89425840398976 0x50425681af07c6 0x974125834b08fa 0xe625d80010072) (w 0x7ec0c2839b01e1 0x154418780350a4a 0x12ec05985050562 0x12ec04180390992)) (q (w 0x132405985050562 0x6541c340358072 0x11542418181036e 0x145c1e482e7085e) (w 0x64c28e4039878a 0x128425680388077 0xe612581cd02ce 0x122038c2e708a9)))) (q (q (q (w 0xe9403b4049822e 0xd44176853300ba 0x136401a800103fa 0x17625d8049022e) (w 0x90a03bc25d0071 0xd441958101073e 0x1b41d2807480f3 0xbb403c85330356)) (q (w 0xd400081fd06a2 0x12ec02e84d9022e 0xbb414180b880bb 0x41406e80ec80db) (w 0x2141e182390466 0x2041cd818b03b2 0xd409e8101061a 0x1d616782ed06a2))) (q (q (w 0x78c18683c10785 0x7f403a81870272 0xb3c05b80090002 0x1e404e848a80f3) (w 0x40fe853300da 0xbb41a884bb006a 0x1e60d583a880db 0x107403ec4ff08f9)) (q (w 0x92c0d9811903ce 0xcac08084c9039a 0x1b625d800100da 0x14cc195827f00ad) (w 0xd44176806d000a 0x12ec01a800103fa 0x13140cc84b280af 0x401a805d00ae))))) (q (q (q (q (w 0x13641d182ec80af 0x1d4141405780ae 0x3841cf82b306c2 0x82429980050012) (w 0xd4417680350452 0x14281800103fa 0x7f411482090a66 0xd4400080350976)) (q (w 0x1602b84dd05da 0x1324000836700ed 0xd402b84c3000a 0x130c1b38038800b) (w 0x2004c001006a 0x14cc00d405784ba 0x17601a800103fa 0x2426485510201))) (q (q (w 0x36a004c4bb00ae 0x134429281cb0226 0xcf422780a10982 0xd40f282290412) (w 0x400480050976 0x1f4219406d80ae 0x1b4264824b04de 0x1b6000800900ae)) (q (w 0xe425683e30041 0xd9c125847d0696 0x15c00480050002 0x4fc1da805c8043) (w 0x149425880df0186 0x13241148209006a 0x8419e844f0142 0x2425d800100ae)))) (q (q (q (w 0x444086800506a6 0x35425d400580da 0x24c0794009800a 0x124039800b01fe) (w 0x264180806700de 0xca40c180bb05a6 0x50425a84af017a 0x141b3834b0072)) (q (w 0x6d41378111021a 0x24264824b04da 0x16000803500ae 0xf2c1e481a500e1) (w 0xd2c002843309fe 0x41b380090992 0x724000400580ae 0x1840c54009800a))) (q (q (w 0xbbc070816d0736 0x7f4005816303b6 0x861a885870002 0xbb401082a30025) (w 0x1400484c30086 0x1302009c4c90166 0xc3c00280218086 0x2cc00081fd0532)) (q (w 0xde2009c4c90026 0x7c24540358556 0x72400a40398276 0xc3c01040158992) (w 0x13240598005002a 0x4ec06340158002 0xce4176839f055e 0x1bc05081688087)))))) (q (q (q (q (q (w 0x12b421583fd01f2 0x97408783cd08b6 0x7c40f784c10032 0xe7c15982af0276) (w 0xef402182ed0722 0x6600080b3000a 0xe7c15781f1000d 0x5400c83bd05da)) (q (w 0xf1a003c4c90026 0x45402280d708d2 0x13cc19c810d0112 0xe44084832501ee) (w 0x364169814f0b0a 0x3840c581d90ada 0xc4176839b0992 0x14066832d0556))) (q (q (w 0x40fe82b1000e 0xec4075401386a2 0x62c0ec85850026 0xbb41cd84c901c2) (w 0x2c08480868027 0x4c0b183170632 0x62c0ec856d0072 0x3841a8800103fa)) (q (w 0x33419680d90992 0xe6c1588007000a 0x14264802105da 0x12e419640138012) (w 0x131c284857d005e 0xac400380cd02ae 0x4c00284c9044e 0x2c0ae8034802b)))) (q (q (q (w 0xfcc19c84508033 0xdc01580d7028e 0x2c0ae82ab02fa 0x641c883a50057) (w 0x22404f8097065a 0x1c066801503f6 0x43c26482270562 0x4c000825d000a)) (q (w 0x25c00c832c8027 0x132400280cd013e 0x116400c4015800e 0x5411e8131065a) (w 0x1c00280cd0036 0xcb200ac4c9044e 0x22404f80970056 0xe441cd83a503f6))) (q (q (w 0xac400380cd002a 0x1324113801304aa 0x1200ac005021e 0x13cc2ac4019821e) (w 0xae183832c8037 0x22408a804501ad 0xb4c2ac801b01ee 0x3341a883c30056)) (q (w 0x6400282b1000e 0x8c426481d9002a 0x8400982370472 0x80c2b984ad07fa) (w 0x1426483910732 0x4c00a800103fa 0x6417680208033 0x51400a80050992))))) (q (q (q (q (w 0x14000801304aa 0x2600484d68027 0x1c00984d1064e 0x4e19384d6800f) (w 0x107c29f401589a2 0x66046804101ea 0x8b40bb80fd0565 0x1c0f2800103fa)) (q (w 0x6e1de8005019a 0x8615e83a30829 0x2c2c081e100c1 0x4bc00d802100f2) (w 0x5b414e822d026a 0x3340fe8351077a 0x14000800703ca 0x41fb84d68037))) (q (q (w 0x18a010c557000a 0x82015c3730746 0xae00d802b053e 0xbac017c34305a5) (w 0x2414f831d00c6 0x6e01583b30036 0x84093817508c1 0x4b2010c3bd0036)) (q (w 0x11842888059009e 0x8400d83b30012 0x79406681fd0a76 0x4c0028001000e) (w 0x2600280010392 0xd8408c825d07ad 0x400381cd073e 0x92c002810f06a2)))) (q (q (q (w 0x81a009c2ed000e 0x115c1788423004e 0xfe41ab80e70596 0x3a400484d10032) (w 0x43c125855d0116 0x10cc2768001039a 0x11c421b8487089a 0x1c00285010876)) (q (w 0x241aa83f88013 0x43c00081cd01d2 0x15c003824b000a 0x1322000c01309b2) (w 0x30418f4005844e 0x97402840078612 0x73412e855c8013 0x73c0d181908027))) (q (q (w 0x63c2808273075a 0x14a4275843b03d2 0x92c1fa83f307f6 0x16542644019821e) (w 0x860ed84c88037 0x1322013c12b0991 0x7dc264402b83e6 0xd60fa84c88063)) (q (w 0x132201bc21d0991 0x27c264403983f2 0x11604a84c88087 0x1322024c1310991) (w 0x764264405183ae 0x16612884c880af 0x132202ec1330991 0x79409e40618276))))))) (q (q (q (q (q (q (w 0x19e0d684c880c7 0x1322036c5850991 0x8f4264406f8a96 0x1ce22c84c880e3) (w 0x132203ac2e30991 0xcbc264407784a6 0x1f62c584c880f3 0x1322040c5870991)) (q (w 0x8c26440838372 0x21600084da8047 0xe602b80590071 0x582038c07106c5) (w 0x159c2234087848a 0x10a40d34089878a 0x110c1ed828f0296 0x72047c04706fe))) (q (q (w 0x22c047824902e6 0x11c1bf8547011a 0x13fc2788088803b 0x712044c433086a) (w 0x11c4126408f870e 0x1064242808f093e 0x22413a8249088a 0x92c087801d0236)) (q (w 0x2260a4834a803b 0xfbc01482350295 0x151c27380f50116 0x3ba014c12104b6) (w 0xa12047c0a3014e 0x151a00fc2d3003e 0x130201fc08d007e 0x174260409182fe)))) (q (q (q (w 0x114010803080bb 0xc602684c08043 0xca400080b50535 0x1360bd84c0808b) (w 0x41a049c345054d 0x8ac2604095872a 0x2660e384c0812f 0x1302013c0270981)) (q (w 0x70c260409b8442 0x16e02d84c0813b 0x130202fc05f0981 0x13c260405580aa) (w 0x12602484c0809f 0x130204fc1530981 0x56426040a382aa 0x1600284c0814f))) (q (q (w 0x1302059c1790981 0x59403140b582fa 0x26404e818a80c7 0x2de04d83bc8133) (w 0x86410b80330169 0x2d604f818a8067 0x6ec24482570401 0x13c019804c8173)) (q (w 0xe541e44033814e 0x9c048404d84be 0x2cc051802d0316 0xb602a800a804f) (w 0x32c04140318062 0x242027c09b014e 0xe404e8027005a 0x12f4010852500fa))))) (q (q (q (q (w 0x15c015402180ba 0x33c20081288057 0x18a016c473011e 0x77405a403980d2) (w 0x15610a8219031a 0x15e08980bb01c9 0xc604b80450062 0x11604b805b00ad)) (q (w 0xcfc17a83930935 0x2c4243814c80b7 0x9bc1ec81d1086e 0x18e02d83f10aba) (w 0x12c425d85510089 0x1161878111021e 0x24012808d045d 0x43c125825d0026))) (q (q (w 0x1644285815e8027 0x77404f818b031a 0x96412f82150432 0x15ba03ec02504aa) (w 0x9e202ac25500aa 0xa3c15c82b506f6 0x10dc01e856b089a 0x18c280808d0116)) (q (w 0x132c0a1843f00aa 0x26c064807d0692 0x92c1878013099e 0x12ec2a88030807b) (w 0x2142688045007a 0x2dc2674031861e 0x15a01ec3270026 0xf425d809700be)))) (q (q (q (w 0x72018c031064e 0xdfc02380130052 0x92c187808509a2 0x47200ec10f0062) (w 0x16440d484a90816 0xa61be834f0416 0xd941c4806b0071 0xbf401484d904f6)) (q (w 0x94169825504b2 0x3240878339068a 0x1582014c013099e 0x1a42588383037e) (w 0x2c0ff805305f6 0xa422e80070646 0x4c26780c9093a 0x43c00e8327010a))) (q (q (w 0x22426740078062 0xc40038085001e 0xbd42868566800f 0xb2c1f484f8801f) (w 0x34a009c28d01f6 0x6407a401d8032 0x4c18183e90082 0xcf4007828d0596)) (q (w 0x72009c24b021e 0x47c01f4019821e 0x133c19680b6803b 0x3e19f800e8053) (w 0x22018c00709ad 0x43c01884cf0156 0x1c158857a8013 0xe6004809b019a)))))) (q (q (q (q (q (w 0x12ac13985670339 0xc54233846507c6 0x234045829100fe 0x9412c824b0032) (w 0x340054019867a 0x15410a83db03be 0x28405280a90066 0x9412a80290032)) (q (w 0x7f40668007067a 0xe404280310136 0x922004c10f0012 0xc0c16583db0436) (w 0x6400e80a50152 0x136a006c10f0496 0x4e01880010026 0x4009800d09b5))) (q (q (w 0x1522004c0310012 0x10740e681e90022 0xa5424980ad015e 0x135c19e824b04ba) (w 0x2403280070012 0x136c1908064800f 0x66c1a640018002 0xef2004c51d0676)) (q (w 0x9ba006c007000a 0x13fc21d804d06b2 0x3e00783f307f6 0x13b42c784cb0171) (w 0x128c06b802d080e 0x5241bf804b001e 0x1c12e810f008e 0x14dc28283bc801f)))) (q (q (q (w 0xba008c0070562 0x204005845d0126 0x82009c007081a 0x40c26b84d10002) (w 0x6625d8011000e 0x18400f8343066d 0xecc237835d0016 0x1c0398013075e)) (q (w 0x1c02c802a8027 0x10c00b8070803b 0x26401380910016 0x1c02e8073003a) (w 0x135c00a8012802f 0x6426782b10392 0x3400b832c8027 0x3c00380cd000a))) (q (q (w 0x4c1a9808509a2 0x38a006c4cf0032 0x1c01a400f8652 0x5e00380508027) (w 0x6a00cc00700b1 0x1c033401b800e 0x7e003806c803b 0x87a010c00700dd)) (q (w 0x1c03a4025800e 0xa60038076804f 0x40a015c00700f1 0x1c011402d800e) (w 0xbe00380368047 0x1492018c0070a69 0x1c0024035800e 0xde0038048800b))))) (q (q (q (q (w 0x125a003c007009d 0x91411183ff00f6 0xe628e82cb03a6 0xbc00d802904c9) (w 0xac005401b801a 0x5c00d80c5017e 0x12ea005c00d005e 0x2c26c400d805a)) (q (w 0x11e4122803a8037 0x16c25382bb012a 0x145c12e834f06f6 0x43c00d8085002a) (w 0x360068005077a 0x8400e803704c5 0x1e00280070046 0x36003800d099d))) (q (q (w 0x10d41c284ed0071 0x21c13783f90866 0x9741bd80950596 0x21426c8045002a) (w 0xef4006833f0016 0x135c00384cf000a 0x3601284ba800f 0x5600580070062)) (q (w 0x3e01a8113001d 0x54007800d000d 0x822003c4d70016 0xffc03d400d800a) (w 0xc5416582450446 0xa2c0b883930352 0x21426c837b0a1e 0x118c25d800d09a2)))) (q (q (q (w 0x145c25384a909e2 0x36003800b067a 0x3600681c9000d 0x109404c82c50a61) (w 0x5c1208019003e 0x8c0628032801f 0xd34179800f0026 0xcf41e584ab08e2)) (q (w 0x3e00b8005000e 0x8c04f801f0025 0x3c12a80270426 0x133c0018017000a) (w 0x1c032830f021e 0x65a001c00d0016 0x11140044005841a 0xf8c231840b08e2))) (q (w 0x164425684a90956 0x82c002808506fa 0x1c19e810f0036 0x4400084d0800b) (w 0x18007000a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2646367 : (runProg 5 (evenMask 217) (s2646367,get4 s2646367 0) p2646367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3950 := (m.pairC 13 0 41 0 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  intro h15 h28 h44 h46 h48 h58 h59 h62 h64 h79 h106 h116 h120 h122 h123 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u45 := (R u62 (R u48 (R u46 Z2332 46) 48) 62)
  have u42 := (R u62 (R u48 (R u46 Z2341 46) 48) 62)
  have u38 := (R u62 (R u48 (R u46 Z2343 46) 48) 62)
  have u14 := (R u62 (R u48 (R u46 Z2345 46) 48) 62)
  have u112 := (R u48 Z2435 48)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have u78 := (R (R (R Z3950 u14 14) u42 42) u106 106)
  have u17 := (R (R Z3995 u42 42) u106 106)
  have u81 := (R (R Z3996 u42 42) u106 106)
  have u33 := (R (R Z4081 u42 42) u106 106)
  have u97 := (R (R Z4082 u42 42) u106 106)
  have u53 := (R (R Z4118 u42 42) u106 106)
  have u117 := (R (R Z4119 u42 42) u106 106)
  have u124 := (R (R (R Z4121 u42 42) u60 60) u106 106)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u32 := (R (R (R Z4068 u42 42) u96 96) u106 106)
  have u63 := (R (R (R Z4123 u42 42) u106 106) u127 127)
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have good : Claims4 f s2646367 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1363 u28 28) u59 59),Z3488,(R u1 Z3 1)⟩,⟨(R u65 Z441 65),Z1757,Z3792,(R u65 Z441 65)⟩,⟨(R u79 Z771 79),(R u120 Z2053 120),(R u79 Z771 79),(R u79 Z771 79)⟩,⟨(R u21 Z1044 21),Z2663,(R u21 Z1044 21),(R u21 Z1044 21)⟩⟩,⟨⟨(R u1 Z90 1),(R u124 Z1429 124),Z3569,(R u1 Z90 1)⟩,⟨Z512,Z1800,Z3879,Z512⟩,⟨Z898,(R Z2220 u123 123),Z898,Z898⟩,⟨(R u21 Z1130 21),(R u120 Z2889 120),(R u21 Z1130 21),(R u21 Z1130 21)⟩⟩,⟨⟨Z156,Z1500,Z3635,Z156⟩,⟨(R u79 Z551 79),Z1853,(R (R Z4023 u42 42) u106 106),(R u79 Z551 79)⟩,⟨Z936,(R u63 Z2399 63),Z936,Z936⟩,⟨(R Z1205 u56 56),(R (R (R Z3155 u117 117) u126 126) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩⟩,⟨⟨Z188,(R u63 Z1566 63),Z3716,Z188⟩,⟨Z613,(R u37 Z1961 37),Z613,Z613⟩,⟨Z982,(R (R Z2589 u116 116) u122 122),Z982,Z982⟩,⟨(R u121 Z1280 121),Z3331,(R u121 Z1280 121),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1369,Z3509,(R u65 Z25 65)⟩,⟨Z459,Z1770,Z3823,Z459⟩,⟨(R u79 Z775 79),(R u121 Z2106 121),(R u79 Z775 79),(R u79 Z775 79)⟩,⟨(R u85 Z1066 85),(R u120 Z2791 120),(R u85 Z1066 85),(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u124 Z1436 124),Z3578,(R u1 Z103 1)⟩,⟨Z521,Z1810,Z3883,Z521⟩,⟨(R Z908 u17 17),(R u124 Z2259 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u85 Z1156 85),(R u120 (R Z2908 u116 116) 120),(R u85 Z1156 85),(R u85 Z1156 85)⟩⟩,⟨⟨Z172,(R u32 Z1511 32),Z3649,Z172⟩,⟨(R u79 Z557 79),(R Z1870 u116 116),(R (R Z4039 u42 42) u106 106),(R u79 Z557 79)⟩,⟨Z945,(R u48 (R u46 Z2437 46) 48),Z945,Z945⟩,⟨(R u120 Z1227 120),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R u120 Z1227 120),(R u120 Z1227 120)⟩⟩,⟨⟨(R u78 Z291 78),(R (R Z1601 u96 96) u127 127),Z3756,(R u78 Z291 78)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1985 101),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z995,(R Z2615 u59 59),Z995,Z995⟩,⟨(R (R Z1311 u28 28) u58 58),Z3412,(R (R Z1311 u28 28) u58 58),(R (R Z1311 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1384,Z3515,(R u1 Z43 1)⟩,⟨(R (R Z484 u14 14) u42 42),Z1782,Z3854,(R (R Z484 u14 14) u42 42)⟩,⟨(R u48 (R u32 Z797 32) 48),(R (R Z2191 u44 44) u59 59),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u21 Z1080 21),Z2806,(R u21 Z1080 21),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u85 Z1475 85),Z3613,(R u65 Z128 65)⟩,⟨(R Z538 u15 15),Z1818,(R (R Z3907 u42 42) u106 106),(R Z538 u15 15)⟩,⟨Z923,(R u101 Z2316 101),Z923,Z923⟩,⟨(R u85 Z1168 85),(R u121 Z2940 121),(R u85 Z1168 85),(R u85 Z1168 85)⟩⟩,⟨⟨Z178,(R u78 Z1532 78),Z3660,Z178⟩,⟨(R Z587 u44 44),(R u101 Z1895 101),(R (R Z4103 u42 42) u106 106),(R Z587 u44 44)⟩,⟨(R Z962 u17 17),(R u121 Z2516 121),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u57 Z1245 57),Z3318,(R u57 Z1245 57),(R u57 Z1245 57)⟩⟩,⟨⟨Z401,(R (R u32 (R Z1631 u28 28) 32) u64 64),Z3762,Z401⟩,⟨(R u78 Z718 78),(R u101 Z1997 101),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R Z1014 u28 28),Z2639,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1328,Z3430,Z1328,Z1328⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z1392 u123 123),Z3525,(R u65 Z68 65)⟩,⟨(R u78 Z496 78),(R Z1791 u33 33),Z3873,(R u78 Z496 78)⟩,⟨Z883,Z2205,Z883,Z883⟩,⟨(R u85 Z1107 85),(R u120 Z2838 120),(R u85 Z1107 85),(R u85 Z1107 85)⟩⟩,⟨⟨Z146,(R u85 Z1488 85),Z3617,Z146⟩,⟨(R u79 Z544 79),(R Z1843 u44 44),Z3924,(R u79 Z544 79)⟩,⟨Z927,Z2382,Z927,Z927⟩,⟨(R u32 Z1190 32),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u32 Z1190 32),(R u32 Z1190 32)⟩⟩,⟨⟨Z183,(R u63 (R u32 Z1557 32) 63),Z3666,Z183⟩,⟨Z597,(R u101 Z1938 101),(R (R Z4116 u42 42) u106 106),Z597⟩,⟨Z970,(R Z2563 u58 58),Z970,Z970⟩,⟨(R u121 Z1268 121),Z3323,(R u121 Z1268 121),(R u121 Z1268 121)⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R Z1737 u33 33) u38 38) u42 42),Z3776,(R u1 Z408 1)⟩,⟨(R (R u78 Z722 78) u110 110),(R (R Z2034 u38 38) u56 56),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R Z1037 u116 116),(R (R Z2645 u116 116) u123 123),(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1339 u122 122),Z3436,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R Z1364 u28 28) u59 59),Z3500,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨(R u65 Z447 65),(R (R Z1760 u97 97) u106 106),Z3816,(R u65 Z447 65)⟩,⟨(R u79 Z772 79),(R u120 Z2056 120),(R u79 Z772 79),(R u79 Z772 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),Z2753,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u1 Z91 1),(R u124 Z1430 124),Z3570,(R u1 Z91 1)⟩,⟨Z515,Z1801,Z3880,Z515⟩,⟨Z899,(R Z2221 u123 123),Z899,Z899⟩,⟨(R u21 Z1131 21),(R u128 (R u120 Z2893 120) 128),(R u21 Z1131 21),(R u21 Z1131 21)⟩⟩,⟨⟨Z158,(R u32 Z1501 32),Z3639,Z158⟩,⟨Z554,(R Z1865 u116 116),Z4024,Z554⟩,⟨Z941,(R u79 Z2421 79),Z941,Z941⟩,⟨(R u120 Z1215 120),(R u62 (R u46 Z3178 46) 62),(R u120 Z1215 120),(R u120 Z1215 120)⟩⟩,⟨⟨(R u78 Z284 78),(R u63 Z1571 63),Z3719,(R u78 Z284 78)⟩,⟨Z614,(R u37 Z1969 37),Z614,Z614⟩,⟨(R Z983 u81 81),(R (R Z2591 u116 116) u122 122),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1282 u81 81),Z3333,(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1372,Z3510,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z462,Z1773,Z3824,Z462⟩,⟨(R u79 Z776 79),(R u121 Z2109 121),(R u79 Z776 79),(R u79 Z776 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u120 Z2792 120),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R u124 Z1440 124),Z3579,(R u65 Z116 65)⟩,⟨Z522,Z1811,Z3885,Z522⟩,⟨Z920,(R u124 Z2269 124),Z920,Z920⟩,⟨(R u85 Z1157 85),(R u57 Z2926 57),(R u85 Z1157 85),(R u85 Z1157 85)⟩⟩,⟨⟨Z174,(R u62 (R u32 Z1513 32) 62),Z3652,Z174⟩,⟨Z558,(R (R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u45 45) u53 53),Z4040,Z558⟩,⟨Z946,(R u48 (R u46 Z2439 46) 48),Z946,Z946⟩,⟨Z1235,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),Z1235,Z1235⟩⟩,⟨⟨(R u78 Z293 78),(R u32 Z1608 32),Z3758,(R u78 Z293 78)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1986 101),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1010 u28 28),(R Z2616 u59 59),(R Z1010 u28 28),(R Z1010 u28 28)⟩,⟨(R (R Z1312 u28 28) u58 58),Z3417,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1389 u123 123),Z3519,(R u1 Z44 1)⟩,⟨(R u78 Z486 78),Z1783,Z3861,(R u78 Z486 78)⟩,⟨(R u79 (R u78 Z804 78) 79),(R (R Z2193 u44 44) u59 59),(R u79 (R u78 Z804 78) 79),(R u79 (R u78 Z804 78) 79)⟩,⟨(R u21 Z1081 21),(R u63 Z2823 63),(R u21 Z1081 21),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u85 Z1482 85),Z3614,(R u65 Z129 65)⟩,⟨(R u79 Z539 79),(R Z1839 u44 44),Z3910,(R u79 Z539 79)⟩,⟨Z924,(R u101 Z2317 101),Z924,Z924⟩,⟨(R u85 Z1170 85),(R u121 Z2942 121),(R u85 Z1170 85),(R u85 Z1170 85)⟩⟩,⟨⟨Z180,(R u78 Z1543 78),Z3661,Z180⟩,⟨(R (R Z588 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z4106,(R (R Z588 u28 28) u44 44)⟩,⟨Z967,Z2541,Z967,Z967⟩,⟨(R u57 Z1248 57),Z3319,(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨Z403,(R (R u32 (R Z1632 u28 28) 32) u64 64),Z3763,Z403⟩,⟨(R (R u78 Z719 78) u110 110),Z2011,(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R Z1015 u28 28),(R (R Z2641 u116 116) u123 123),(R Z1015 u28 28),(R Z1015 u28 28)⟩,⟨(R Z1336 u122 122),Z3432,(R Z1336 u122 122),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z1393 u123 123),Z3546,(R u65 Z69 65)⟩,⟨(R u78 Z497 78),Z1796,Z3874,(R u78 Z497 78)⟩,⟨Z894,Z2214,Z894,Z894⟩,⟨(R u85 Z1108 85),(R u120 Z2839 120),(R u85 Z1108 85),(R u85 Z1108 85)⟩⟩,⟨⟨Z149,(R u85 Z1490 85),Z3618,Z149⟩,⟨(R u79 Z545 79),(R Z1844 u44 44),(R (R Z3929 u42 42) u106 106),(R u79 Z545 79)⟩,⟨Z929,(R u48 Z2387 48),Z929,Z929⟩,⟨(R u32 Z1193 32),(R u128 (R u124 Z3097 124) 128),(R u32 Z1193 32),(R u32 Z1193 32)⟩⟩,⟨⟨Z184,(R u32 Z1558 32),Z3668,Z184⟩,⟨Z598,(R Z1957 u110 110),(R (R Z4117 u42 42) u106 106),Z598⟩,⟨Z971,(R Z2565 u58 58),Z971,Z971⟩,⟨(R u121 Z1271 121),Z3325,(R u121 Z1271 121),(R u121 Z1271 121)⟩⟩,⟨⟨(R u1 Z417 1),Z1750,Z3783,(R u1 Z417 1)⟩,⟨(R (R u78 Z723 78) u110 110),(R u120 Z2043 120),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R Z1039 u116 116),Z2650,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1340 u122 122),Z3437,(R Z1340 u122 122),(R Z1340 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z1365 u28 28) u59 59),Z3505,(R u65 Z19 65)⟩,⟨(R u65 Z450 65),(R (R Z1763 u97 97) u106 106),Z3817,(R u65 Z450 65)⟩,⟨(R u79 Z773 79),(R u57 Z2080 57),(R u79 Z773 79),(R u79 Z773 79)⟩,⟨(R u85 Z1060 85),(R u62 Z2771 62),(R u85 Z1060 85),(R u85 Z1060 85)⟩⟩,⟨⟨(R u1 Z92 1),Z1434,Z3572,(R u1 Z92 1)⟩,⟨Z516,Z1808,Z3881,Z516⟩,⟨Z901,(R Z2222 u123 123),Z901,Z901⟩,⟨(R u21 Z1142 21),(R u128 (R u120 Z2894 120) 128),(R u21 Z1142 21),(R u21 Z1142 21)⟩⟩,⟨⟨Z159,(R u62 (R u32 Z1504 32) 62),Z3641,Z159⟩,⟨(R u79 Z555 79),(R Z1868 u116 116),Z4026,(R u79 Z555 79)⟩,⟨Z943,(R u79 Z2426 79),Z943,Z943⟩,⟨(R u120 Z1218 120),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u120 Z1218 120),(R u120 Z1218 120)⟩⟩,⟨⟨(R u78 Z287 78),(R u79 Z1591 79),Z3722,(R u78 Z287 78)⟩,⟨Z616,(R u37 Z1970 37),Z616,Z616⟩,⟨Z989,(R (R Z2593 u116 116) u122 122),Z989,Z989⟩,⟨Z1288,Z3339,Z1288,Z1288⟩⟩⟩,⟨⟨⟨Z35,Z1375,Z3512,Z35⟩,⟨Z473,Z1774,Z3825,Z473⟩,⟨Z777,(R (R Z2112 u97 97) u106 106),Z777,Z777⟩,⟨Z1076,(R u120 Z2795 120),Z1076,Z1076⟩⟩,⟨⟨(R u65 Z117 65),(R Z1441 u96 96),Z3589,(R u65 Z117 65)⟩,⟨Z528,(R Z1813 u97 97),Z3886,Z528⟩,⟨Z921,(R (R Z2271 u106 106) u112 112),Z921,Z921⟩,⟨(R u85 Z1166 85),(R u57 Z2928 57),(R u85 Z1166 85),(R u85 Z1166 85)⟩⟩,⟨⟨Z175,(R u62 (R u32 Z1515 32) 62),Z3654,Z175⟩,⟨Z565,(R u101 Z1889 101),Z4053,Z565⟩,⟨Z954,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z954,Z954⟩,⟨(R u57 Z1239 57),(R (R u63 (R Z3236 u59 59) 63) u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩⟩,⟨⟨(R u79 Z331 79),(R (R u32 (R Z1628 u28 28) 32) u64 64),Z3759,(R u79 Z331 79)⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 Z1995 101),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨(R Z1011 u28 28),(R Z2618 u59 59),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨(R (R Z1314 u28 28) u58 58),Z3420,(R (R Z1314 u28 28) u58 58),(R (R Z1314 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z1390 u123 123),Z3521,(R u65 Z64 65)⟩,⟨Z488,Z1785,Z3866,Z488⟩,⟨(R u79 (R u78 Z805 78) 79),(R (R Z2195 u44 44) u59 59),(R u79 (R u78 Z805 78) 79),(R u79 (R u78 Z805 78) 79)⟩,⟨(R u21 Z1085 21),(R u63 Z2824 63),(R u21 Z1085 21),(R u21 Z1085 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u85 Z1484 85),Z3615,(R u65 Z130 65)⟩,⟨Z542,(R Z1840 u44 44),Z3922,Z542⟩,⟨Z925,(R u101 Z2320 101),Z925,Z925⟩,⟨Z1182,(R u121 Z2943 121),Z1182,Z1182⟩⟩,⟨⟨Z181,Z1553,Z3663,Z181⟩,⟨(R (R Z590 u28 28) u44 44),(R u101 Z1932 101),Z4107,(R (R Z590 u28 28) u44 44)⟩,⟨Z968,Z2554,Z968,Z968⟩,⟨(R u57 Z1251 57),Z3321,(R u57 Z1251 57),(R u57 Z1251 57)⟩⟩,⟨⟨Z404,Z1728,Z3764,Z404⟩,⟨(R (R u78 Z720 78) u110 110),(R u48 Z2016 48),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨Z1023,(R (R Z2642 u116 116) u123 123),Z1023,Z1023⟩,⟨(R Z1337 u122 122),Z3433,(R Z1337 u122 122),(R Z1337 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u124 Z1424 124),Z3563,(R u65 Z70 65)⟩,⟨Z499,Z1797,Z3875,Z499⟩,⟨Z896,(R Z2217 u123 123),Z896,Z896⟩,⟨(R u85 Z1111 85),Z2851,(R u85 Z1111 85),(R u85 Z1111 85)⟩⟩,⟨⟨Z150,(R u85 Z1493 85),Z3619,Z150⟩,⟨Z546,Z1845,Z4017,Z546⟩,⟨(R Z930 u81 81),(R u63 (R u48 Z2388 48) 63),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u32 Z1196 32),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u32 Z1196 32),(R u32 Z1196 32)⟩⟩,⟨⟨Z185,(R u63 (R u32 Z1560 32) 63),Z3670,Z185⟩,⟨Z604,(R u37 Z1959 37),Z4125,Z604⟩,⟨Z972,(R Z2567 u58 58),Z972,Z972⟩,⟨(R u121 Z1274 121),Z3327,(R u121 Z1274 121),(R u121 Z1274 121)⟩⟩,⟨⟨(R u65 Z434 65),Z1751,Z3784,(R u65 Z434 65)⟩,⟨(R u79 Z754 79),(R u120 Z2049 120),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1040 u116 116),Z2651,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1341,Z3439,Z1341,Z1341⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z1366 u28 28) u59 59),Z3508,(R u65 Z21 65)⟩,⟨Z455,Z1765,Z3820,Z455⟩,⟨(R u79 Z774 79),(R u121 Z2102 121),(R u79 Z774 79),(R u79 Z774 79)⟩,⟨(R u85 Z1062 85),(R (R (R Z2776 u38 38) u53 53) u56 56),(R u85 Z1062 85),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u124 Z1435 124),Z3575,(R u1 Z102 1)⟩,⟨Z520,Z1809,Z3882,Z520⟩,⟨Z903,(R u124 Z2257 124),Z903,Z903⟩,⟨(R u21 Z1144 21),(R u128 (R u120 Z2899 120) 128),(R u21 Z1144 21),(R u21 Z1144 21)⟩⟩,⟨⟨Z161,(R u62 Z1507 62),Z3645,Z161⟩,⟨(R u79 Z556 79),(R Z1869 u116 116),Z4034,(R u79 Z556 79)⟩,⟨Z944,(R (R Z2429 u112 112) u127 127),Z944,Z944⟩,⟨(R u120 Z1221 120),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R u120 Z1221 120),(R u120 Z1221 120)⟩⟩,⟨⟨(R u78 Z288 78),(R u79 Z1596 79),Z3724,(R u78 Z288 78)⟩,⟨(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),(R u37 Z1972 37),(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45),(R (R (R (R Z640 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z990,Z2594,Z990,Z990⟩,⟨(R (R Z1310 u28 28) u58 58),Z3341,(R (R Z1310 u28 28) u58 58),(R (R Z1310 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1378,Z3514,(R u1 Z37 1)⟩,⟨(R (R Z481 u14 14) u42 42),Z1775,Z3830,(R (R Z481 u14 14) u42 42)⟩,⟨(R u48 (R u32 Z796 32) 48),Z2170,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u21 Z1077 21),(R (R Z2804 u117 117) u126 126),(R u21 Z1077 21),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1470 u61 61),Z3591,(R u65 Z118 65)⟩,⟨Z532,(R Z1814 u97 97),Z3900,Z532⟩,⟨Z922,(R u101 Z2313 101),Z922,Z922⟩,⟨(R u85 Z1167 85),(R u121 Z2939 121),(R u85 Z1167 85),(R u85 Z1167 85)⟩⟩,⟨⟨Z177,(R u62 Z1518 62),Z3658,Z177⟩,⟨Z567,(R u101 Z1891 101),(R (R Z4054 u42 42) u106 106),Z567⟩,⟨(R Z959 u17 17),(R u57 Z2490 57),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R u57 Z1242 57),Z3317,(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨Z353,(R (R u32 (R Z1629 u28 28) 32) u64 64),Z3760,Z353⟩,⟨(R u79 Z657 79),(R u101 Z1996 101),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1013 u28 28),Z2636,(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨Z1325,Z3427,Z1325,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z1391 u123 123),Z3524,(R u65 Z65 65)⟩,⟨(R u78 Z491 78),(R Z1788 u33 33),Z3868,(R u78 Z491 78)⟩,⟨(R u79 Z808 79),Z2198,(R u79 Z808 79),(R u79 Z808 79)⟩,⟨(R u85 Z1103 85),(R (R Z2829 u53 53) u56 56),(R u85 Z1103 85),(R u85 Z1103 85)⟩⟩,⟨⟨Z141,(R u85 Z1487 85),Z3616,Z141⟩,⟨(R u79 Z543 79),(R Z1842 u44 44),Z3923,(R u79 Z543 79)⟩,⟨Z926,(R Z2325 u110 110),Z926,Z926⟩,⟨(R u32 Z1187 32),(R u121 Z2944 121),(R u32 Z1187 32),(R u32 Z1187 32)⟩⟩,⟨⟨Z182,(R u32 Z1554 32),Z3665,Z182⟩,⟨(R (R Z591 u28 28) u44 44),(R u101 Z1937 101),(R (R Z4114 u42 42) u106 106),(R (R Z591 u28 28) u44 44)⟩,⟨Z969,Z2560,Z969,Z969⟩,⟨(R u121 Z1265 121),Z3322,(R u121 Z1265 121),(R u121 Z1265 121)⟩⟩,⟨⟨Z405,(R (R (R Z1734 u33 33) u38 38) u42 42),Z3775,Z405⟩,⟨(R (R u78 Z721 78) u110 110),(R u48 Z2029 48),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1029,(R (R Z2644 u116 116) u123 123),Z1029,Z1029⟩,⟨(R Z1338 u122 122),Z3434,(R Z1338 u122 122),(R Z1338 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z1428,Z3564,(R u65 Z71 65)⟩,⟨(R u78 Z502 78),Z1799,Z3878,(R u78 Z502 78)⟩,⟨Z897,(R Z2219 u123 123),Z897,Z897⟩,⟨Z1129,(R u128 (R u120 Z2887 120) 128),Z1129,Z1129⟩⟩,⟨⟨Z155,Z1496,Z3620,Z155⟩,⟨(R u79 Z550 79),Z1848,Z4022,(R u79 Z550 79)⟩,⟨(R Z932 u81 81),(R u63 (R u48 Z2390 48) 63),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u32 Z1199 32),(R u121 Z3150 121),(R u32 Z1199 32),(R u32 Z1199 32)⟩⟩,⟨⟨Z187,(R u63 (R u32 Z1562 32) 63),Z3689,Z187⟩,⟨Z612,(R u37 Z1960 37),Z612,Z612⟩,⟨Z980,(R (R Z2588 u116 116) u122 122),Z980,Z980⟩,⟨(R u121 Z1277 121),Z3328,(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩,⟨⟨(R u65 Z437 65),Z1754,Z3787,(R u65 Z437 65)⟩,⟨(R u79 Z765 79),Z2050,(R u79 Z765 79),(R u79 Z765 79)⟩,⟨(R Z1041 u116 116),Z2657,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1358,Z3449,Z1358,Z1358⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2646367 ok2646367)
