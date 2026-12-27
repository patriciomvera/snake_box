import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1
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
private def s2547524 : Store4 := (node (node (node (node (node (lf 57349) (lf 1499191) (lf 495453140528414758) (lf 57349)) (node (lf 3556941829) (lf 35738221944865) (lf 2023651) (lf 3556941829)) (node (lf 15101075617) (lf 6375989319) (lf 3178761) (lf 15101075617)) (node (lf 1532079) (lf 53332555817045) (lf 98965710602256) (lf 1532079))) (node (node (lf 11074117765) (lf 8254890043) (lf 136904835916005) (lf 11074117765)) (node (lf 1252047976952643590) (lf 55531042021381) (lf 17114783927) (lf 1252047976952643590)) (node (lf 125905692598437) (lf 1712333) (lf 3227943) (lf 125905692598437)) (node (lf 7449485359) (lf 69825364451415) (lf 1474612) (lf 7449485359))) (node (node (lf 13355901063) (lf 4094074925) (lf 15906676941) (lf 13355901063)) (node (lf 10805747849) (lf 15503909063) (lf 2089087) (lf 10805747849)) (node (lf 10846928735012546469894) (lf 50583239802948) (lf 3342661) (lf 10846928735012546469894)) (node (lf 35737416605713) (lf 14967038159) (lf 123159530176596) (lf 35737416605713))) (node (node (lf 26940249612297) (lf 140200686117051) (lf 1144045712428351662) (lf 26940249612297)) (node (lf 6241624085) (lf 181425459019852) (lf 141304358772929) (lf 6241624085)) (node (lf 468400752277372964) (lf 1108007568553951382) (lf 3309923) (lf 468400752277372964)) (node (lf 11289668611578937106450) (lf 194620404039779) (lf 139653278580836) (lf 11289668611578937106450)))) (node (node (node (lf 1106053) (lf 34088551858214) (lf 9076870068535266394310) (lf 1106053)) (node (lf 12147925139) (lf 292768064666468384) (lf 2056403) (lf 12147925139)) (node (lf 1351717) (lf 14027448519) (lf 3227927) (lf 1351717)) (node (lf 7315267629) (lf 6510321749) (lf 1179664) (lf 7315267629))) (node (node (lf 1105927) (lf 8254873627) (lf 1908967) (lf 1105927)) (node (lf 1237127) (lf 15369609413) (lf 2039929) (lf 1237127)) (node (lf 125906229502117) (lf 15101206673) (lf 3195179) (lf 125906229502117)) (node (lf 7449468943) (lf 123710025195735) (lf 123157516910646) (lf 7449468943))) (node (node (lf 22541129293829) (lf 103916332548268) (lf 1957999) (lf 22541129293829)) (node (lf 10067542152) (lf 118211393151111) (lf 69827176546366) (lf 10067542152)) (node (lf 96218610196615) (lf 121510330671253) (lf 3293511) (lf 96218610196615)) (node (lf 11879702697) (lf 53332622934096) (lf 139652204838996) (lf 11879702697))) (node (node (lf 3422724115) (lf 140200686117039) (lf 1153052362330144944) (lf 3422724115)) (node (lf 999887088542466190) (lf 5436448837) (lf 1157564758855778496) (lf 999887088542466190)) (node (lf 92919941079177) (lf 1794139) (lf 3342701) (lf 92919941079177)) (node (lf 12550856883) (lf 486445941139456036) (lf 2080894) (lf 12550856883)))) (node (node (node (lf 4630585349) (lf 855784546461073558) (lf 9076870068535266164902) (lf 4630585349)) (node (lf 14295408773) (lf 869299194305052832) (lf 1728691) (lf 14295408773)) (node (lf 55528894308389) (lf 53331750412305) (lf 3277083) (lf 55528894308389)) (node (lf 15906250925) (lf 123160135155916) (lf 105564391079976) (lf 15906250925))) (node (node (lf 4764917767) (lf 16845889723) (lf 1908965) (lf 4764917767)) (node (lf 14429642887) (lf 15369543813) (lf 17181909224) (lf 14429642887)) (node (lf 1368103) (lf 5839151123) (lf 3178801) (lf 1368103)) (node (lf 11745419407) (lf 140202833862871) (lf 139650191573046) (lf 11745419407))) (node (node (lf 9731907717) (lf 35738356211759) (lf 1648386740299874350) (lf 9731907717)) (node (lf 14698111123) (lf 114362498449544) (lf 9445881521099734106302) (lf 14698111123)) (node (lf 127004935774343) (lf 120960574849172) (lf 3244363) (lf 127004935774343)) (node (lf 12953460909) (lf 53332488618016) (lf 1753174) (lf 12953460909))) (node (node (lf 10403094675) (lf 17114325179) (lf 1153051262549885104) (lf 10403094675)) (node (lf 4362346513) (lf 5167947789) (lf 3219847) (lf 4362346513)) (node (lf 1044928033423917192) (lf 8255168603) (lf 3342703) (lf 1044928033423917192)) (node (lf 32988906012692) (lf 1062977070778040484) (lf 32988906012692) (lf 32988906012692)))) (node (node (node (lf 4630814725) (lf 1107989974220062870) (lf 57731273498665) (lf 4630814725)) (node (lf 1237015) (lf 1153027620231053472) (lf 16712130775) (lf 1237015)) (node (lf 10773348923201055662084) (lf 15101206735) (lf 3309861) (lf 10773348923201055662084)) (node (lf 15906349229) (lf 69825498701915) (lf 100067638165556) (lf 15906349229))) (node (node (lf 13355786375) (lf 4094124085) (lf 2040041) (lf 13355786375)) (node (lf 14429642887) (lf 56630687883271) (lf 1702429936633724986) (lf 14429642887)) (node (lf 56628540153895) (lf 14698602707) (lf 3350935) (lf 56628540153895)) (node (lf 35737416622121) (lf 17114603743) (lf 125357211287616) (lf 35737416622121))) (node (node (lf 1187977) (lf 69823216672815) (lf 17114718415) (lf 1187977)) (node (lf 4093911061) (lf 127557309071496) (lf 9408965512754617893054) (lf 4093911061)) (node (lf 1035923583082487942) (lf 51682885648406) (lf 3178833) (lf 1035923583082487942)) (node (lf 3959857203) (lf 9445746397716005126304) (lf 1835104) (lf 3959857203))) (node (node (lf 1220629) (lf 17114325167) (lf 811059) (lf 1220629)) (node (lf 1297089473536073744) (lf 14832738501) (lf 3293443) (lf 1297089473536073744)) (node (lf 483373) (lf 14832853203) (lf 3219847) (lf 483373)) (node (lf 103366241173652) (lf 61029808365639) (lf 103366241173652) (lf 103366241173652))))) (node (node (node (node (lf 155653) (lf 34638307680279) (lf 468430992672604198) (lf 155653)) (node (lf 5704425477) (lf 292768064666468384) (lf 2023635) (lf 5704425477)) (node (lf 12953329809) (lf 7449731143) (lf 3326217) (lf 12953329809)) (node (lf 12483674284) (lf 6510321755) (lf 100065222246416) (lf 12483674284))) (node (node (lf 11074183301) (lf 4228341811) (lf 15638257893) (lf 11074183301)) (node (lf 1237139) (lf 1459212463857246212) (lf 16577781975) (lf 1237139)) (node (lf 99517145063557) (lf 15101206733) (lf 3309863) (lf 99517145063557)) (node (lf 4228243495) (lf 69825364418639) (lf 105565330604086) (lf 4228243495))) (node (node (lf 13356032135) (lf 106115557187765) (lf 15906676909) (lf 13356032135)) (node (lf 87970997764232) (lf 14430036103) (lf 69827243663423) (lf 87970997764232)) (node (lf 10847144907794660253702) (lf 50583239802900) (lf 3162439) (lf 10847144907794660253702)) (node (lf 35737416572945) (lf 17114587351) (lf 125358553464916) (lf 35737416572945))) (node (node (lf 2951695242168969052172) (lf 106115691372719) (lf 17248936173) (lf 2951695242168969052172)) (node (lf 270233571573268492) (lf 1695949) (lf 17249018081) (lf 270233571573268492)) (node (lf 468396903785332744) (lf 1108003719927611542) (lf 3342691) (lf 468396903785332744)) (node (lf 12282405043) (lf 15504023779) (lf 1884262) (lf 12282405043)))) (node (node (node (lf 1204359) (lf 34088551858198) (lf 9076870068535266394278) (lf 1204359)) (node (lf 14295408787) (lf 35738289045536) (lf 2056371) (lf 14295408787)) (node (lf 29140078370853) (lf 14966972615) (lf 3277079) (lf 29140078370853)) (node (lf 4094009381) (lf 6241820749) (lf 139647641436176) (lf 4094009381))) (node (node (lf 1543577607) (lf 4501284810151336230938) (lf 15638257833) (lf 1543577607)) (node (lf 1499287) (lf 13758931077) (lf 140754200477928) (lf 1499287)) (node (lf 125906229436549) (lf 1728595) (lf 3244331) (lf 125906229436549)) (node (lf 11879702695) (lf 140202833862875) (lf 125356540198966) (lf 11879702695))) (node (node (lf 1188959098322862084) (lf 1564735) (lf 69826438291535) (lf 1188959098322862084)) (node (lf 10738647176) (lf 127008023044231) (lf 69827176415294) (lf 10738647176)) (node (lf 127005338443943) (lf 120960574963908) (lf 3342663) (lf 127005338443943)) (node (lf 12953460911) (lf 436900847076114464) (lf 123159664394326) (lf 12953460911))) (node (node (lf 3422740499) (lf 17114341567) (lf 1071986469257216176) (lf 3422740499)) (node (lf 999903581619568790) (lf 6241787981) (lf 3162371) (lf 999903581619568790)) (node (lf 97318121808009) (lf 6376104027) (lf 3211631) (lf 97318121808009)) (node (lf 12282388627) (lf 468429893160960036) (lf 12282388627) (lf 12282388627)))) (node (node (node (lf 4630618117) (lf 1107989974220161190) (lf 9076870067985174806694) (lf 4630618117)) (node (lf 14295670933) (lf 1153027620231151792) (lf 1126035161941164210) (lf 14295670933)) (node (lf 55528088969221) (lf 53331750395921) (lf 3211553) (lf 55528088969221)) (node (lf 12684992677) (lf 121510666338508) (lf 123156577386536) (lf 12684992677))) (node (node (lf 4765048839) (lf 1548349) (lf 15638241449) (lf 4765048839)) (node (lf 14429905047) (lf 1026937276964839556) (lf 2056315) (lf 14429905047)) (node (lf 30239724216359) (lf 14430150867) (lf 3227955) (lf 30239724216359)) (node (lf 16040452263) (lf 15101321431) (lf 116561118134336) (lf 16040452263))) (node (node (lf 11342520453) (lf 69823350956087) (lf 17114718439) (lf 11342520453)) (node (lf 2214813717) (lf 1044949476048404616) (lf 9445881521099733975230) (lf 2214813717)) (node (lf 127005875364007) (lf 1761367) (lf 3260747) (lf 127005875364007)) (node (lf 12953460905) (lf 1153045214564942032) (lf 139652339056726) (lf 12953460905))) (node (node (lf 14161191059) (lf 12819292335) (lf 1007715) (lf 14161191059)) (node (lf 6509830161) (lf 14027432133) (lf 3227907) (lf 6509830161)) (node (lf 1044931881915957384) (lf 8255135771) (lf 3252619) (lf 1044931881915957384)) (node (lf 29140413874196) (lf 1044961022799544484) (lf 29140413874196) (lf 29140413874196)))) (node (node (node (lf 10000343173) (lf 9076653868811560468630) (lf 66527500754985) (lf 10000343173)) (node (lf 47832446984211) (lf 1153027620096835744) (lf 16712130743) (lf 47832446984211)) (node (lf 10773348927599370608644) (lf 1712335) (lf 3326245) (lf 10773348927599370608644)) (node (lf 1433647) (lf 53332690001999) (lf 105565196386356) (lf 1433647))) (node (node (lf 11208351879) (lf 35738221977645) (lf 16712016041) (lf 11208351879)) (node (lf 14429905047) (lf 1468229558850871302) (lf 17114816731) (lf 14429905047)) (node (lf 56627600613383) (lf 14430134419) (lf 3178821) (lf 56627600613383)) (node (lf 26941189333009) (lf 140202699612375) (lf 126456722931776) (lf 26941189333009))) (node (node (lf 1384585) (lf 11732696719070832541742) (lf 17114718383) (lf 1384585)) (node (lf 6241394709) (lf 647245) (lf 17249067257) (lf 6241394709)) (node (lf 1035927981531652230) (lf 47834259308566) (lf 3342673) (lf 1035927981531652230)) (node (lf 3557187603) (lf 1153045214564843680) (lf 139653010145376) (lf 3557187603))) (node (node (lf 3556941843) (lf 1581121) (lf 679987) (lf 3556941843)) (node (lf 1319057) (lf 8707854109071898083468) (lf 3318163) (lf 1319057)) (node (lf 483375) (lf 14832853147) (lf 3309947) (lf 483375)) (node (lf 99517749035156) (lf 56631493189671) (lf 99517749035156) (lf 99517749035156))))) (node (node (node (node (lf 155655) (lf 30239992635415) (lf 495453140528185382) (lf 155655)) (node (lf 5704687637) (lf 35738289143856) (lf 2023603) (lf 5704687637)) (node (lf 15100813457) (lf 5302181903) (lf 3244303) (lf 15100813457)) (node (lf 3288703013) (lf 6241869909) (lf 105562780467216) (lf 3288703013))) (node (node (lf 13221666949) (lf 4228341787) (lf 128108608659625) (lf 13221666949)) (node (lf 12282159251) (lf 1459221259950268420) (lf 16577781943) (lf 12282159251)) (node (lf 125906229469349) (lf 1843409) (lf 3326247) (lf 125906229469349)) (node (lf 7449468967) (lf 12913288357932669026382) (lf 116560447045686) (lf 7449468967))) (node (node (lf 1122313) (lf 106115557138605) (lf 15906480301) (lf 1122313)) (node (lf 87970997764232) (lf 15503777927) (lf 69827243532351) (lf 87970997764232)) (node (lf 10847144912193109417990) (lf 46734747664404) (lf 3211591) (lf 10847144912193109417990)) (node (lf 11215908654132681342992) (lf 17114587343) (lf 126458065109076) (lf 11215908654132681342992))) (node (node (lf 1204243) (lf 12953575607) (lf 16040730801) (lf 1204243)) (node (lf 414364153214615564) (lf 1794255) (lf 17249018049) (lf 414364153214615564)) (node (lf 468400752277372936) (lf 1108007568553853078) (lf 3178861) (lf 468400752277372936)) (node (lf 12550840499) (lf 1876069) (lf 139653412798566) (lf 12550840499)))) (node (node (node (lf 9798992004) (lf 30239925518358) (lf 8781695141208057757862) (lf 9798992004)) (node (lf 117110136283283) (lf 35738154827808) (lf 1859795) (lf 117110136283283)) (node (lf 55528357437477) (lf 16040714383) (lf 3293463) (lf 55528357437477)) (node (lf 7315365933) (lf 123709890978005) (lf 98967321215016) (lf 7315365933))) (node (node (lf 4764803079) (lf 12819341499) (lf 16712016103) (lf 4764803079)) (node (lf 1761431) (lf 15369674949) (lf 140754200477928) (lf 1761431)) (node (lf 810742502202318980) (lf 5839167571) (lf 3309867) (lf 810742502202318980)) (node (lf 12819243183) (lf 15101321435) (lf 126456051843126) (lf 12819243183))) (node (node (lf 11342520455) (lf 35738356244535) (lf 69826438291503) (lf 11342520455)) (node (lf 10738630792) (lf 1035945575865442438) (lf 69826371108926) (lf 10738630792)) (node (lf 100616656707719) (lf 120960574963860) (lf 3162443) (lf 100616656707719)) (node (lf 106114751766697) (lf 53332622934048) (lf 125358687682646) (lf 106114751766697))) (node (node (lf 3025491222364862709779) (lf 12819325111) (lf 1153052362329948336) (lf 3025491222364862709779)) (node (lf 999903581619536014) (lf 6241755205) (lf 3187075) (lf 999903581619536014)) (node (lf 128104447385737) (lf 8255152219) (lf 3285391) (lf 128104447385737)) (node (lf 1482805) (lf 486445941139210276) (lf 1482805) (lf 1482805)))) (node (node (node (lf 2483200005) (lf 1107989974220161174) (lf 1908841) (lf 2483200005)) (node (lf 117110136283269) (lf 1153027620231151776) (lf 17114800375) (lf 117110136283269)) (node (lf 55528894341157) (lf 1513262256791076940) (lf 3178789) (lf 55528894341157)) (node (lf 11611185293) (lf 1826911) (lf 1376296) (lf 11611185293))) (node (node (lf 10134560903) (lf 35738222026805) (lf 16712016101) (lf 10134560903)) (node (lf 14429642899) (lf 1630279) (lf 8523833435) (lf 14429642899)) (node (lf 56628003282983) (lf 14698586323) (lf 3309875) (lf 56628003282983)) (node (lf 16040452239) (lf 140202833862863) (lf 117660629778496) (lf 16040452239))) (node (node (lf 1122437) (lf 69823350956079) (lf 16040911055) (lf 1122437)) (node (lf 1812111373) (lf 127556637982856) (lf 9445881521099197104318) (lf 1812111373)) (node (lf 127005875298439) (lf 52232641372183) (lf 3293515) (lf 127005875298439)) (node (lf 1466419) (lf 1013431976714698912) (lf 125359358771296) (lf 1466419))) (node (node (lf 14161207443) (lf 140200551833775) (lf 1007699) (lf 14161207443)) (node (lf 6510092321) (lf 14832771277) (lf 3252619) (lf 6510092321)) (node (lf 1044931881915941000) (lf 4501428942933745877018) (lf 3162491) (lf 1044931881915941000)) (node (lf 32988905898004) (lf 1062977070777794724) (lf 32988905898004) (lf 32988905898004)))) (node (node (node (lf 11074084997) (lf 4228358203) (lf 66527500738601) (lf 11074084997)) (node (lf 47832446984199) (lf 1613893) (lf 17114783975) (lf 47832446984199)) (node (lf 99517413531813) (lf 15101206735) (lf 3162407) (lf 99517413531813)) (node (lf 3288719399) (lf 69825498701911) (lf 123157382692916) (lf 3288719399))) (node (node (lf 13355835527) (lf 4362575925) (lf 1908905) (lf 13355835527)) (node (lf 118209782145159) (lf 14430101703) (lf 17114816699) (lf 118209782145159)) (node (lf 56628540203047) (lf 1744981) (lf 3227973) (lf 56628540203047)) (node (lf 35737416605737) (lf 14967070935) (lf 1572928) (lf 35737416605737))) (node (node (lf 1216014783430647814) (lf 106115691405495) (lf 140203773452495) (lf 1216014783430647814)) (node (lf 6241624097) (lf 745549) (lf 17249067233) (lf 6241624097)) (node (lf 1384489) (lf 1108007568553951430) (lf 3211615) (lf 1384489)) (node (lf 3959873587) (lf 1859683) (lf 126459138850916) (lf 3959873587))) (node (node (lf 5704425491) (lf 35738356260913) (lf 67076786634802) (lf 5704425491)) (node (lf 1581217) (lf 5436465223) (lf 3326211) (lf 1581217)) (node (lf 163831125229612) (lf 14698569883) (lf 3342715) (lf 163831125229612)) (node (lf 846776247694688404) (lf 61029808136231) (lf 846776247694688404) (lf 846776247694688404))))) (node (node (node (node (lf 141838207991812) (lf 34638307581975) (lf 128108608413863) (lf 141838207991812)) (node (lf 46732801122309) (lf 35738289143840) (lf 2056419) (lf 46732801122309)) (node (lf 15101075617) (lf 7449862223) (lf 3211543) (lf 15101075617)) (node (lf 4094042157) (lf 53332555767885) (lf 116557896908816) (lf 4094042157))) (node (node (lf 13221798021) (lf 8254906427) (lf 16712016103) (lf 13221798021)) (node (lf 14429642899) (lf 14295867589) (lf 16577650871) (lf 14429642899)) (node (lf 125905424130181) (lf 1712273) (lf 3162411) (lf 125905424130181)) (node (lf 7449600047) (lf 12913288357382577635406) (lf 117659958689846) (lf 7449600047))) (node (node (lf 22541129293831) (lf 105565801365676) (lf 130307430383788) (lf 22541129293831)) (node (lf 10738647188) (lf 127008023109831) (lf 69827176546398) (lf 10738647188)) (node (lf 100617059377319) (lf 50583239688212) (lf 3227975) (lf 100617059377319)) (node (lf 106114751783081) (lf 1843297) (lf 1736788) (lf 106114751783081))) (node (node (lf 1543675923) (lf 12953575599) (lf 1153052362330144976) (lf 1543675923)) (node (lf 855771900466610318) (lf 14631420108) (lf 17248821441) (lf 855771900466610318)) (node (lf 468400752277356552) (lf 9076798001593970114710) (lf 3309933) (lf 468400752277356552)) (node (lf 12148170899) (lf 55531981545509) (lf 2031736) (lf 12148170899)))) (node (node (node (lf 1409359877) (lf 34088551759894) (lf 9076843046387410583718) (lf 1409359877)) (node (lf 12147925125) (lf 106115557105825) (lf 1859763) (lf 12147925125)) (node (lf 29139809902597) (lf 1712209) (lf 3326231) (lf 29139809902597)) (node (lf 11879686309) (lf 123709890928845) (lf 100066832859176) (lf 11879686309))) (node (node (lf 2617434119) (lf 16845873339) (lf 16712016101) (lf 2617434119)) (node (lf 12282159239) (lf 14295801989) (lf 16712122600) (lf 12282159239)) (node (lf 1026915284316102788) (lf 6107603027) (lf 3326251) (lf 1026915284316102788)) (node (lf 12819226791) (lf 123710025162959) (lf 1490998) (lf 12819226791))) (node (node (lf 1122439) (lf 69823350956091) (lf 1648378493358686254) (lf 1122439)) (node (lf 1270064576834265106) (lf 127557309087940) (lf 9445881521099734106334) (lf 1270064576834265106)) (node (lf 127005875314855) (lf 117112082825364) (lf 3195211) (lf 127005875314855)) (node (lf 11879686313) (lf 53332622835744) (lf 126458199326806) (lf 11879686313))) (node (node (lf 10134659219) (lf 140200551866551) (lf 1153052362061512880) (lf 10134659219)) (node (lf 1318945) (lf 7315497029) (lf 3195139) (lf 1318945)) (node (lf 792726454291169416) (lf 6376087635) (lf 3309935) (lf 792726454291169416)) (node (lf 32988906012708) (lf 1062977070778040516) (lf 32988906012708) (lf 32988906012708)))) (node (node (node (lf 4630683653) (lf 1107986125593821334) (lf 66527500755045) (lf 4630683653)) (node (lf 954862087049461892) (lf 9445602264933595480224) (lf 16712130791) (lf 954862087049461892)) (node (lf 55528894275589) (lf 1513254010252525584) (lf 3195173) (lf 55528894275589)) (node (lf 15906218149) (lf 53332690034775) (lf 139649252048936) (lf 15906218149))) (node (node (lf 11208302727) (lf 4362575931) (lf 15638241449) (lf 11208302727)) (node (lf 118209782145171) (lf 56630687948871) (lf 8523833403) (lf 118209782145171)) (node (lf 30239321546759) (lf 14295916691) (lf 3162431) (lf 30239321546759)) (node (lf 1450033) (lf 15101321423) (lf 123158187999296) (lf 1450033))) (node (node (lf 11342585993) (lf 69823216705591) (lf 16040911023) (lf 11342585993)) (node (lf 6241624091) (lf 127557309087880) (lf 9445881518900173848766) (lf 6241624091)) (node (lf 819750800968704134) (lf 51682885648454) (lf 3342667) (lf 819750800968704134)) (node (lf 3691421747) (lf 1153045214564941984) (lf 126458870415456) (lf 3691421747))) (node (node (lf 7748434236364146507923) (lf 17114325175) (lf 1007667) (lf 7748434236364146507923)) (node (lf 53330676293649) (lf 15906513101) (lf 3260675) (lf 53330676293649)) (node (lf 385069) (lf 14967087323) (lf 3187075) (lf 385069)) (node (lf 103366241173668) (lf 1892455) (lf 103366241173668) (lf 103366241173668)))) (node (node (node (lf 13221568645) (lf 4094124083) (lf 15638257893) (lf 13221568645)) (node (lf 1252030384766599174) (lf 55531042086981) (lf 17114783959) (lf 1252030384766599174)) (node (lf 95119098552453) (lf 15101206733) (lf 3211559) (lf 95119098552453)) (node (lf 4228259887) (lf 69825498701903) (lf 126455917625396) (lf 4228259887))) (node (node (lf 11208417415) (lf 4362575917) (lf 200118431744044) (lf 11208417415)) (node (lf 10805764233) (lf 15503843527) (lf 16846119099) (lf 10805764233)) (node (lf 56628540137479) (lf 51132995510293) (lf 3293509) (lf 56628540137479)) (node (lf 26941055115281) (lf 17114587355) (lf 139650862661696) (lf 26941055115281))) (node (node (lf 927837190414786694) (lf 12953575611) (lf 140203773452463) (lf 927837190414786694)) (node (lf 6241296397) (lf 745551) (lf 17249067201) (lf 6241296397)) (node (lf 26940786663461) (lf 999917328870719638) (lf 3318163) (lf 26940786663461)) (node (lf 3691405331) (lf 6913040483) (lf 1867876) (lf 3691405331))) (node (node (lf 46732801122323) (lf 35738356162593) (lf 2056439) (lf 46732801122323)) (node (lf 1843361) (lf 7449747535) (lf 3350935) (lf 1843361)) (node (lf 1433773) (lf 1810525) (lf 92368640737296) (lf 1433773)) (node (lf 103366241058964) (lf 495453140528414790) (lf 103366241058964) (lf 103366241058964))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17ae15b839b06ad 0x84610884850431 0xd6210cc1e30429 0x9a40c145ed865a) (w 0x11d4265426184c2 0x100c23c820c84d3 0x96409982088bdf 0x1454295811902fa)) (q (w 0x13ac27984ed09ea 0x6d402f45f1800e 0x1214247840a836b 0x120c24484ce890b) (w 0x17d623b820a8be7 0x82a2fbc47b06b1 0xcb41a145f983ae 0x17f624f83608bf7))) (q (q (w 0x2a400645ff815a 0x120c1b246018146 0xebc15e835f86be 0x120e157834e86cb) (w 0x4042de4603812a 0x3fc06546058bb2 0x97c13381828c0f 0x99e07e80ca84bf)) (q (w 0xd5a1ffc3df07fd 0x15e42a74609865a 0xf4e19283d28c17 0x852306c0ff0189) (w 0xfba307c4a104ee 0x8a40674611886e 0xb041b140cf86e6 0xdce1d983608453)))) (q (q (q (w 0xd7a309c2a70695 0x141c04f46158586 0x186621c84b08c2f 0x7ca0e6c1cd0305) (w 0x126c257461b83ae 0x13ee27d850c8c3b 0xb84296855f0aa9 0xb0c006450d82fa)) (q (w 0x3f413582988c3f 0x5f427f852e8c43 0x188e25082148a5f 0x17fa312c47907d5) (w 0x15cc28445ff8786 0x189e0f181f88a13 0xbce16a82f305ad 0x60a287c4ff0a1d))) (q (q (w 0x7ac0064629831e 0x18b60a382108c57 0xd12137c26f0305 0xea430a462f865a) (w 0x18ce1d9835e8c63 0x5f2038c07101cd 0xee41ed40e78a5a 0x18ac10b452d81fe)) (q (w 0x18ae0a784a5058a 0xa6231ac1cf02e9 0x65c234463783a6 0x5ca31cc43d02ea) (w 0x7c231dc43d03a6 0x18fe0eb863d847a 0x312320c1d703e1 0x164065464380b2))))) (q (q (q (q (w 0x191e12982088c8b 0xb62324c2ad07e5 0xa9e153864b8642 0x822326c47b03e1) (w 0xe741ab464f8496 0xb84305856a8ca3 0x12ae26d84aa8ca7 0x13ca32ac23d0519)) (q (w 0x195e003852b0ae6 0x185a32cc01902c5 0x13c600384ef09e2 0x154230bc1d703dd) (w 0xcb4328465b8ae6 0x197e07b83d08cbb 0x13f2330c1d70411 0x4440b044fd89fe))) (q (q (w 0x198e0f4818289ff 0xd0a332c2530cc1 0x19a61c48667810a 0x646237819108cd) (w 0x60a233c467088e 0xef41b0466b897a 0x13d427980068cdb 0x13d623d834289e7)) (q (w 0x6be0d781ab0525 0x111a149c4f503e5 0x111e234846f05ee 0x54c27ac6630429) (w 0x19c60a581828cdf 0x5f232bc65702f9 0x11e4104452b8a56 0x15462a882e08ce7)))) (q (q (q (w 0x7e233ac2430305 0x11dc26541938326 0x13b427580068cef 0x13b61c4834289d7) (w 0xf3233cc3890bf5 0x9dc26c467b8712 0x12ec1df84d88cfb 0x19fe196835a877f)) (q (w 0x1362340c1d503e1 0x21433c468384e2 0x1a1e05580c28d0b 0x101e24b8407095d) (w 0xd82344c08503e1 0x70c146468b8666 0xb84305855c8d1b 0x12f434143a7874e))) (q (q (w 0x17e0d8805e897b 0xf32305c05b0199 0x91433a468381ea 0x1a3e18483d48ceb) (w 0x1a460f9847907d1 0x12b2349c439095d 0x72c14c442f885e 0x1a560e8829a895b)) (q (w 0x112e225844d0a19 0x12c234bc32505b1 0x10b42574427884e 0x33400e81fa885b) (w 0x91434a4699811e 0x1a6e18e83da8d2b 0x1a76065801b018d 0x1a7e00d801d03fd)))))) (q (q (q (q (q (w 0x12b20d6c1ad0c51 0x114c267462984c2 0x1a8e24781fa8d43 0x103a27ec4fd000d) (w 0x1a961f1841f0946 0x91a137c27504dd 0xf7c20042478302 0x1aa625282188d4f)) (q (w 0x17f20c9c19303f5 0x6ac10845fd8762 0x1ab61ef84028d57 0x7ec1a782ad025d) (w 0xc9421482d68d5f 0x40412f82988d63 0x12b613184ac84bf 0x6060bf81810491))) (q (q (w 0xa62124c3e30811 0xd3a355c2630d56 0x99410846b3803e 0x1ade16286b08d6b) (w 0x135c269845b0cd5 0xb8432d853c8d73 0x2ac307453d854a 0x9c4269465b83c6)) (q (w 0x135a138c66b0306 0x6d223fc4d508fe 0xec02f41b5861a 0xc36271861880bf) (w 0x19ba26ac1cf0c71 0x13e400344d7894a 0x13be277800689c7 0x5f2003c4f7000d)))) (q (q (q (w 0x14a40be44f78a4e 0x13e629981e082fb 0xb820f0c53503c1 0x153c17045278a9a) (w 0x14ce2a982e08a53 0xb8229ac55505c1 0x158c1f042e18aae 0xf862b083e08a9b)) (q (w 0x12e22a7c57d0971 0x15d425c45538af6 0x14de2bb85368973 0x150a28ec5770a39) (w 0x15dc27b45438aee 0x149e2bb852689ef 0x145a25cc5770971 0x15e427745178af2))) (q (q (w 0x5f62bc817c89df 0x1482294c5790a51 0x15cc2a345218ae6 0x13e62b984f88a8f) (w 0x14ca003c56d000d 0x157c29f45338ada 0x15262af85488a7f 0x14d2271c55f09c5)) (q (w 0x14e428d45358abe 0x149629c85248a37 0x842281c5390a05 0x44434844d789ae) (w 0x44431281ee8a73 0x155e02786b68aab 0x43c0ed81d90cad 0xb622afc1f503e2))))) (q (q (q (q (w 0xc942b0c431055a 0x64c00e812e8ac7 0xac416c401d83f6 0x32097c431064a) (w 0x103a2b6c0af014a 0x15d60a78573894a 0xd122bbc26f0c45 0x10f416b4579810a)) (q (w 0xbbc286457b864a 0xbbe1f483eb0312 0xfae215845308d1 0x7ea234c0af0019) (w 0x18660f1857d8246 0x102c221814b0cd5 0x127422983eb09a2 0x1a9a1f5c43307c6))) (q (q (w 0x77c10546258272 0x19be1c083408c73 0x1a461c083990799 0x83235bc14502c1) (w 0xdfc1a146bb826e 0x185605c86148d7b 0x321e0c3c106bd 0x10fa35fc0b50172)) (q (w 0x15960c485270aca 0x7160e284f70a61 0x15621f6c01707d9 0x10fa293c3170a4e) (w 0x13f42a045318312 0x100a151c0170546 0x67c104455988f2 0x1b0e01884028d83)))) (q (q (q (w 0x1b160d0819d0d4d 0x1b1e23f84530bc5 0x1b0a364c3df07d1 0x114c23746c3805e) (w 0xfb608983ec8d97 0x14be298852f0ad1 0x93c366c4b70995 0x16f426f85e88d9f)) (q (w 0x1b4e16084088da3 0x1b0a36ac4530852 0x9c00646d787be 0x1b661998228804f) (w 0xe4236dc4b70991 0x113a36ec34f05f2 0x6f407346df8ae2 0x95414546e18372))) (q (q (w 0x115c0a9840a8dc7 0x1b9e24384d88dcb 0x79c04681930d5d 0x2f41b1408d8c06) (w 0xa1a05ec4a70586 0x4c40b14193846e 0x1ba619783408d5f 0x1bae26f82610d71)) (q (w 0xfa2357c1090d5d 0xc8417346ed8312 0x9e435c46ef8636 0xe7c1cc85348d73) (w 0x1bc622484cc8733 0x183a337c32f0cdd 0x72c0c146f38176 0xb041af41cb83a2))))))) (q (q (q (q (q (q (w 0xbcc15982d48deb 0x10240d981568def 0x7c16741b3881e 0xacc167401f85ae) (w 0x1be619d800c8567 0x82237dc4950955 0x83209ec251027a 0xeec1ae46fd827e)) (q (w 0x1b5624f86d486bb 0x12c621c84e50961 0x1a6a272c0f50cf5 0x13c006469b876e) (w 0x32c380c0890dff 0x23c0664703818e 0x2b41b9470580aa 0x1c1e059836086e7))) (q (q (w 0x32384c0a90195 0x98414a470b8146 0xd406642618d2a 0x2b4063470d818e) (w 0x13ac29d82a48e1f 0x6d60da84d88e23 0x6c60d884a502b1 0x6d2389c3030575)) (q (w 0x4a41f841b58916 0x101c20547158886 0xf8c1f844078812 0x10be26d842e8e2f) (w 0x10ba26dc33306c5 0xf8c203442f892a 0xd2a203c4970842 0xc941ed4421855a)))) (q (q (q (w 0xdac1b783428e33 0x1c6e1f1849286df 0x139238ec1390419 0xca41ec471f873a) (w 0x4be02a812e8e43 0x1022391c32507a9 0x127422e8725857e 0x1a8624e86a08e4f)) (q (w 0x17fa394c0f5050d 0x75c23e45ff8666 0x1a3e1d7868e8e57 0x11fa369c4a30da5) (w 0x14b21dac459076a 0x21431e445989ba 0x31a396c1d70a5b 0x128c1b1472f81fa))) (q (q (w 0x1cce0cb812c8e63 0x137c39ac1d30c41 0x1ce607e80cc8e6f 0x8a239dc05b0191) (w 0xab41a742298946 0xace00f82b28e7b 0xd8a39fc2530509 0x31a185c3610616)) (q (w 0x3ec3214741820e 0x1bee21c86fa8e87 0x15e07d80570185 0xd3a3a2c253050d) (w 0xd3217cc34d05f2 0x70c14546dd8dba 0x2e4164835e8e8f 0xb2601f83628173))))) (q (q (q (q (w 0xbca1b1c32305cd 0xdec1a647498586 0xc3c1e4437d86fa 0x1d3616282d48e97) (w 0x1c223a7c0790c7d 0xaa41684709809e 0xec438c4751863e 0x24c15683508ea7)) (q (w 0x5c40e4815a8eab 0x18c4173475782ea 0xb0c3a8863186ca 0x3123a8c04f0162) (w 0xcdc39e475980f2 0xede1db83d48eb7 0x1d7625182c10821 0x8a23afc2530415))) (q (q (w 0x126434947618676 0x7602d801c8933 0x19b2344c1d70d11 0x92c10d466d8672) (w 0x1d9619c83608ec7 0x12341f9873307dd 0x1d6e045875a8e67 0x2bc3b3c04f0195)) (q (w 0x19f6250867c8ed3 0x85a3b5c1310805 0x3fc063476d829e 0x1a2e253868a8edf) (w 0x3223b8c05b0195 0x89c142401d803a 0x6560ca812c8ee7 0xa1a3bac44307e1)))) (q (q (q (w 0x17dc1064227844e 0x224047800c8bef 0xd8416586f88eef 0x7da1b0c4a306be) (w 0x7320fbc12503ca 0x7240b941c7838e 0x1294109414b8296 0x84e24e8408839b)) (q (w 0x104236cc4a30db1 0x143237cc453093a 0x13f23bcc25704b2 0xd8a3bdc07f010e) (w 0x2ac108477d8632 0xd7202fc05f0eff 0x184a1aec49f0672 0xcc1ad4613871e))) (q (q (w 0xaea3c0c09d041a 0xe742f6478385fa 0x126e24d86928f0b 0x85a04ac0950af9) (w 0xb04352457d8176 0x1a961f186d48d27 0xd9a21dc43b0955 0x1e1e26c84ab8912)) (q (w 0x3fc056869d06c1 0x1e26056822886c3 0x3f43c5c0450195 0x23619b808c8f1b) (w 0xcde26f8453088d 0x19d20fbc24303ed 0x98613086950c52 0x2be057804d0185)))))) (q (q (q (q (q (w 0x30a216c4970859 0xc3c1e7444780b6 0x18a60538760892f 0xf6a3b0c079018d) (w 0x1ab23c7c1050652 0x105c36b46ad882e 0x52e215814a8f23 0x982364c4170d91)) (q (w 0x1064312426189be 0x103424084108c4b 0xb5401286f6881b 0x106c20e85dc8823) (w 0x1e4e088861a8def 0x1e561c0838705c1 0x87403386c30cad 0x5840f981ef033e))) (q (q (w 0x4e40eb8661041a 0x5840c381ee8d87 0x1b0e09c81d70d86 0x75c361800f03e5) (w 0xf7c09c841902c6 0x45c0f944198222 0x1b0e26e8720822f 0x822390c0ff0199)) (q (w 0x100210fc21d043e 0xec43c746738ce6 0x16bc32d85e88f1f 0x5340b847978b42) (w 0x2404b4799809a 0x15741d2400b8016 0x77c106479b8a52 0x61408d479d8136)))) (q (q (q (w 0x180e24886028f3f 0x117c26c47a1812a 0x5260a4816e89b3 0x5ae147816b0199) (w 0x24c0b5805b02e5 0x71c0a4818282d7 0x90c0f3800d009a 0x24c0ff81fb048a)) (q (w 0x5a439c41498f42 0x18ea0b4c1490126 0x7e40f3800d009a 0x7ee0b487a10126) (w 0x7ec0b5816d0e71 0x526049814902d2 0x5a624f83b106cd 0x82c104802f0141))) (q (q (w 0xd401c835e8143 0x12d41d084c68073 0x5b62fa84c882d7 0xf520fdc54b0575) (w 0xe8c286428f8d7a 0xbac1e644c98742 0x5340b942eb879e 0x70428645f5809a)) (q (w 0x7061e782eb0a4e 0x65e0cb818f08d5 0x1332175c4eb0a01 0x13f417045018746) (w 0xa3412686e08a4f 0x4440f946bd850e 0x1e8617a82d08e73 0x7ba345c0b30d15))))) (q (q (q (q (w 0xe5c2a84115822a 0x68422747a38736 0x15dc0a386628343 0x12943b6444f8422) (w 0xabc04883508cc7 0x1e9620f840a8edb 0x1e9e2a885470575 0x5923d4c1390411)) (q (w 0x2c43b347ab8272 0x1ea60eb87a88ecf 0x13423d6c09d0a4d 0x13f40fd44d1893a) (w 0xd6604d835883f7 0x31a3d7c0a3018d 0x2cc06547b18116 0x1ed607a828a8f67))) (q (q (w 0x181a3dbc6770411 0xa323dcc05b0156 0xd5410747bb81ea 0x62c0c683e88f7b) (w 0x4e42ac8646831b 0xccc25383728c8f 0x1efe087816686e7 0x822175c2eb0095)) (q (w 0x1d622acc1390ab2 0x2b41af47598132 0x1f0e03f84f08f83 0x94c32387bd0f6d) (w 0x10c16446478272 0x1ef608881ee8593 0xa623e2c39d0791 0x1e4427147c784ca)))) (q (q (q (w 0x4340de81668f23 0x4ec15c86ac8f93 0x14ac09b84f28f97 0x95412780e68f9b) (w 0x194e32981a0849f 0x157e0fa810b0abd 0xb823e7c0db050d 0x138431047d18606)) (q (w 0x1f4e02d857a8c43 0x10023eac1c30ca9 0x3d41e8440188e6 0x5bc215815a8faf) (w 0x274279416f82ea 0x19840af81ee8fb3 0x142a3edc1d7050a 0x1d1a003c0a1000e))) (q (q (w 0x11ec33440a181ee 0xf4074450b8a5a 0x3a604384f2807b 0xaec016803302c9) (w 0xa3411f824e8fbb 0x3c08981668fbf 0xa2c06c82848227 0x1f8615c835a81b3)) (q (w 0xb84152836b0dd1 0xc0c22846e98a82 0x1b240af86a70d5a 0x1b142b485710a62) (w 0x1b0e1dc86c28fc7 0x93c1d181a10db5 0x149a3f2c52b0343 0x7823f3c1390f3a)))))))) (q (q (q (q (q (q (q (w 0x6740a241e18446 0x58a111c16302ce 0x5dc0a247e98066 0x88c3cf811b02ca) (w 0x62c12d82828fd7 0x1e7c08d817902ee 0x1ad635a85ae84b7 0x7ea3f6c2e907a1)) (q (w 0x94c323820f026e 0x1fbe196835b0602 0x4e43d5879f02c5 0x1fc627181fb0a32) (w 0x1e7e0b1879f02c9 0x83a3f9c0110e21 0xe94129816d07fa 0xc0427781fb0aba))) (q (q (w 0x1f7e3ef828a8feb 0x7d23fbc6cf0dc2 0x13323fcc111047a 0xadc28647fb87fa) (w 0x13341b687d08ffb 0x1f46271824f0996 0x12c14287c9049d 0x1b843fb80f101ba)) (q (w 0x1b3c17085350a06 0x1ffe3b4800c81bb 0x26c2d180ff0e0a 0x92c280480180ca) (w 0xc0c2d184a50432 0xcb41ab82b70b76 0x43437681609007 0x12dc103825901ce)))) (q (q (q (w 0x200c263850108e6 0x138c27e82e10606 0xc404c85b71002 0x1bb6150832d06ae) (w 0x1ffe07f869d0ffd 0x16ba401c10d02c1 0x1aa42eb47ff8ffe 0x13c403287ff0b52)) (q (w 0xadc280824b04a6 0x26437680dd0606 0xcb41ab803105da 0xe142d082a10bda) (w 0x19619683450686 0x1144364815f0d4d 0x196c2ed40dd8aca 0xc9416745658b52))) (q (q (w 0xee439146c98852 0x1c8e2f486ed81fe 0xcb4032834306fe 0x1b242f240658bb2) (w 0x41c38287028fff 0x17b404c85d90e07 0x11f2032c0650b42 0xdb40b582bb07f2)) (q (w 0x3c4025480585be 0x14f415b87f70fd6 0x150c28d8503100a 0x14ec2a0853f0a3a) (w 0xbb438882a500d6 0x1c423fbc3570062 0xc4176859b1002 0x1c4404d87f69003))))) (q (q (q (q (w 0x1fde1ab803105da 0x1fdc400c8010b6d 0x1fde19683570bda 0x92c25287fb0b75) (w 0x4c40f18211042e 0x108c378840c8ff7 0x168c10381390b76 0x2642cd85b90ff6)) (q (w 0x4c41968357056a 0x51440287fc8de3 0x5f428f852b09f2 0x191c38984cc828b) (w 0x1b842a4814504a6 0x67437886cf037a 0x4400c816702c6 0xc417687f70006))) (q (q (w 0x5162f6832d06ae 0xfec3cf80450c0d 0xadc29e836d08fa 0xa942a0851b065a) (w 0x5ec35b417d85da 0x70c07884b904b6 0xf8416f804b08fa 0xcb40be82bb0fd6)) (q (w 0x26c29f806b0132 0x147429b80310e22 0x140c28d853b0a86 0x159417682a50a82) (w 0xbb4388809b0b42 0x27a025c8010062 0x27a0bdc5510a12 0x88c291817d89f6)))) (q (q (q (w 0xc41c2817b056e 0x11f42a483e082f7 0x96e16f836d0576 0x1be216fc6ed0ffd) (w 0x17542ed85d70846 0x4c40bd813905be 0xc008801902c6 0xa741bf85ed0096)) (q (w 0xcb41ab82b505da 0x46c0b0404b828a 0x4e432c8710828b 0x12c1a2417b8fe6) (w 0x12e032832d0686 0x11f428d83fb0f3d 0xa94035836d0a82 0xc417687110a7a))) (q (q (w 0x19d435585ae85bf 0x176408384e70536 0x640b381b70b42 0x17b404c82df0537) (w 0xb7e1968357056e 0xdb423e83f902d5 0x443f9853d00d6 0xc417682b705be)) (q (w 0x5ae2f6832d06ae 0x150428e851b0fd5 0x26414d82a50a76 0x5ac3c6803105da) (w 0x17b419683570132 0x1e9c181850082d7 0x58c103820504b6 0x5ec3f987110032)))))) (q (q (q (q (q (w 0x5ac17680310136 0x5ae2f6832d06ae 0x5ee28c853f0549 0x176412dc6210bd1) (w 0x640b381b70537 0x1e5c04d87f30e22 0xd5c01882ed02d6 0xd1402585ed065a)) (q (w 0x12e032832d0686 0x1432032c4fd0fa1 0x14aa0b5c2b7026a 0x15bc06e42df9006) (w 0x3760dc85350f4e 0xdb62a982210ee5 0x824239815f07d1 0x9fc14081dd0456))) (q (q (w 0x88423e415f8dc2 0x8141f380e7050a 0x5940b38133040e 0x57e3e4843f02be) (w 0x14f42878003013d 0x8861c082ed0f2a 0xcb41a183890095 0xe141c585268097)) (q (w 0x20c278422b8106 0x3c00a816684ff 0x1334181822a8503 0xd5c018806704a6) (w 0x1b821fcc5ed065a 0xc4033828102fa 0x1b3c1fc817d89e2 0xc402580670b7a)))) (q (q (q (w 0x11ce2f6832d06ae 0xee426e83d70b6d 0xdfc2db85bf01fe 0xc4033827e8773) (w 0x9fe2f6832d06ae 0x17642c480ff0d85 0x43415b854c87af 0x58423e822b0a56)) (q (w 0x94410182070aa6 0x36c1968283049a 0x13cc27e838501c2 0xc4033808309c6) (w 0x70c1eb85e88407 0x11cc1dc827f0406 0xd5c2f6837f0096 0x1d042ec4203865a))) (q (q (w 0x1e42f682030132 0x13c2141c1ed0096 0x11ce1ab83d78062 0x1b3c12986e101b1) (w 0x17b4196847289f7 0x11cc27d85bc88e7 0xa0c1a0801709c6 0xc40f6804b00ce)) (q (w 0xa0e2f6832d06ae 0x1d020ddc1bb0a55 0xa0c2ec85ed0132 0xa0e0f6804b00f2) (w 0x13ee085823b03e9 0x7d40b3827d0ced 0x9f6008801903e6 0x192280c0870f85))))) (q (q (q (q (w 0xd1427d82ed04fa 0x19c018817c80cb 0x5c0fd417d8d9e 0xfe426683410606) (w 0x19c0be82530c8e 0xc4141804b0b36 0x5f62f6832d06ae 0x9f6085818703e9)) (q (w 0x132c18184b505c1 0x44438843f9899a 0xc404d861b096b 0xd1417685ed06ae) (w 0x186c087832d0686 0x142603182ea8a07 0x42c2f8450d82ce 0x1d8228ec11103ae))) (q (q (w 0x12c2ce817d020e 0x5f62f680990506 0x11cc0ed852d0b79 0x1942de4283821e) (w 0xc414181f303b6 0xcb41a185ed06ae 0x4c43c5816480cb 0x9941488211036e)) (q (w 0x8cc13d85af0c0a 0x17b404c81db03e2 0xe140b5406580ca 0x9f429585210446) (w 0x59c0ec816b833a 0x43c00881f302c6 0xbb42f683570062 0x6761968343068a)))) (q (q (q (w 0x14040ce806508e5 0x17b419683570062 0x194042850280cb 0xba418b406582fa) (w 0xd041e480f305fa 0x13f41c4867b0ab6 0x19c19683570062 0xc0c329417d8bda)) (q (w 0x81c09c8387099a 0xa040b183410cde 0x5f40078017002a 0xd5c2f6804b04fe) (w 0x132a007c065065a 0x3a0bec4b7043a 0x3e032832d0cd2 0x107c22983e30425))) (q (q (w 0xbb408784b480cb 0x14e40c6843e833b 0xbb427e85690e22 0xd5c0188343068a) (w 0x11e40fa85ed065a 0x5ac0b3427d83e6 0x76413e801102c6 0xd14176819d03e6)) (q (w 0xcb41ab80310686 0xf8423e416b8bda 0x14ec29f82b70972 0xe1411c82a50a7a) (w 0x76c0f981f10222 0xd14176816b0006 0x12c19683570686 0x128410d416b801e))))))) (q (q (q (q (q (q (w 0x6ee0df81ba833b 0x86e2db86c90b75 0x13c20b2c50902c9 0x9fc0b5427d80ce) (w 0xd14176871082d7 0x43c30d427f8686 0x1e4c13f4281810e 0x26c0428281065a)) (q (w 0x3bc0614283813a 0xd0438882e902ca 0x1741158139008a 0xd5c04c81fb0fe2) (w 0x13cc2828079065a 0x1762f6809d0136 0x30e04c87430b11 0x18a148c0790bda))) (q (q (w 0x12a031c0df01b6 0x5ac2f682830eb2 0x11443124317808a 0x10fe27e857103f6) (w 0x512228c1fb0d8a 0x7ec02e813902ee 0xd5c38882db05e2 0x26c2718519065a)) (q (w 0x153a02ec5ed013a 0x81408d847d02f2 0xadc0b2850d07c2 0x36c11582fd060a) (w 0x1741a080df070a 0x146427e832d06ae 0x17b404e809b09c6 0xd0416d871080bb)))) (q (q (q (w 0x70c17582030fe2 0x17404e809b04f6 0xcb41ab82830096 0x37e007816b0bda) (w 0x87c104822501c9 0xbac03081bb03ba 0xbc40fd87f10272 0x13cc19f871105b6)) (q (w 0xd0412d83b880c3 0x6dc06f85d900c2 0x12c04e809b00ba 0x17b419683570506) (w 0xdd202ec16b001e 0x8240b2847701aa 0x10fc18a81a70352 0x189409c84fd0ab6))) (q (q (w 0x1f9c18b80ef03f6 0x26c04e81fb0f56 0xd5c141804b067e 0x3c0b585ed065a) (w 0xb7a030c05d053e 0x3641038251049a 0x354397821a81ab 0x26414e8061056e)) (q (w 0x1742798079056a 0xcb41ab82830096 0x5ac2f6809b013a 0xc14031829080c3) (w 0x1841a0822b05fa 0xcb41ab82830096 0x5ac2f6809b013a 0xa1c069815e80c3))))) (q (q (q (q (w 0x1b84175824d046e 0x13f42b484e30386 0x176412d821a80c7 0xa7c22882b700c6) (w 0x12c02e82b5053a 0xcb41ab800f0506 0x5ac2f6809b013a 0xee202ec061036e)) (q (w 0x38406d86bd0536 0x1840db805d0682 0x3c141804b09c6 0x17b404d809d065a) (w 0xa0c025808302d6 0x1efa02ec16b0bda 0x172030c7110fe6 0xe2402e40638d0a))) (q (q (w 0xc400b827c81a7 0xf2c07982ea81b7 0x1c4416d82e90fe2 0xd5c00b803101b6) (w 0xcb42f680670682 0x34c031804b00ba 0x152c3c183c881b7 0xd04150803109fa)) (q (w 0x12c033835701a6 0xcb402e80db00c6 0x19d40ff40df8bda 0x66c08485bd0b42) (w 0x1f8c09c843f02c2 0x3c1eb80df0bd6 0xa7c02e868300f2 0x34c1a082a109fa)))) (q (q (q (w 0xcb41ab803101b6 0x18c02585ed00ce 0xdfc37685d8801f 0x1760ec86e08097) (w 0x12e196804b0685 0x114c0ce803b02b1 0x134c23f848b08b6 0x1740f940638942)) (q (w 0xc000810f00c2 0x12c1cd85350a7a 0xd141a182ed06de 0x3b2025c5e9065a) (w 0x186055827700c6 0x12e00780850095 0x58a031c02d0fd1 0x18c1ad802f0056))) (q (q (w 0x12c04287f880c7 0x14b402e82848097 0xbb429a824f047a 0x2141a1834509f6) (w 0x12c00783a10746 0x3f4030404b865a 0xe542f485bd0b5e 0x17c076405d8da2)) (q (w 0x9940558329063a 0x176430284e707b2 0xd0c1bf85bd0b5e 0xcb402e839d010a) (w 0x12e007804b072a 0x1b2010c0210329 0x35c13f805d8136 0x75c0f887810502)))))) (q (q (q (q (q (w 0x1342030c32d0686 0x214030406d88a6 0x21430d40618096 0x12c030811101a7) (w 0xf8c22987a48097 0x4e42024061893a 0x70c07887de81b7 0xff412786da81bf)) (q (w 0x58c1ad81bd0dc2 0x4404f822302ce 0x14f429180030032 0xcb429a85290a0e) (w 0x1e5c176800f0746 0xd14007836f0096 0x1e7a001c32d0686 0xd6c015802f02f6))) (q (q (w 0x14f4072c0010602 0xec0d840018002 0x2ac07686b50432 0x16bc2de860504ca) (w 0x400183950b42 0xd141b7834305da 0x19e4196800f0096 0xee055876e8007)) (q (w 0x1e408dc5af0bb2 0x1e5a001c003028b 0x12c0078003073a 0x57e262847c8007) (w 0x18e20b2c41f07dd 0x684370416b8136 0x640088167037a 0x14d4170856f09fa)))) (q (q (q (w 0x5aa0bbc3a30002 0xd6a0afc1df02be 0x440b182bb040a 0x57c23e84fd0032) (w 0x5e61d1832d07c2 0x13f400c801102c5 0x1c8c2ec417b8f3a 0x6fc07c80e2832b)) (q (w 0x440098167030e 0x5dc27e84c90032 0x5e40af84b7019e 0x5ec099813907c2) (w 0xb8428985450a22 0xe8c29a85290a66 0xdfc1768001032a 0xcb41a1834506de))) (q (q (w 0x4e403085e28023 0xb43cf40138262 0xd6a067c137005b 0x13bc04e8137005a) (w 0x4e415d402d8a2e 0x14ec067817b0a86 0xb7437482a50a36 0x11e4327847e819f)) (q (w 0x4e406d84030892 0x94c0b587ee81c7 0x6e40de87e481f3 0x27427984e301b2) (w 0x5c016856b01f2 0x191c129816b065a 0x38607087ce81b3 0xcb412980d90682))))) (q (q (q (q (w 0x4c403040d98022 0x157406783a480c3 0x1e720afc32d005a 0x17a42ef815f00c2) (w 0x1e7406787f480c3 0x1842f181390572 0x107c1f9406186aa 0x81437081610212)) (q (w 0x15341f1847d03ba 0x38a067c5df0bc6 0xe941b880cf09ba 0xb427e84e30aba) (w 0x1841ad8067013a 0x17a42ec8395065a 0x4400b829d01b2 0xb6007804b0006))) (q (q (w 0x114c06784b3099d 0x13f4271849d09ba 0xd6c06d80670bc6 0xb6c180830701ca) (w 0xcb414e8017005a 0x17a42ec8011072a 0x3c025800301b2 0x1861bf8194805b)) (q (w 0xcb406c802d0682 0xb6007804b0006 0xb82067c3e302c9 0x5c27e80f50fda) (w 0x36e07e826081b3 0x12c2d085bd0bd2 0x3960ae800f073a 0x31a0afc2bb06b5)))) (q (q (q (w 0x596382870d0e16 0x57402585a10c0a 0x420b3c0e500f2 0x3c196800309da) (w 0xe0b3815d0096 0x362008c25101cd 0xd04174807d0002 0x3d41c483d10686)) (q (w 0xe5c1cd804b065a 0xc0ae802d001e 0xe00985de8003 0x1404d87e702bd) (w 0x1f740cf80e68027 0xd6c0ee820f021a 0x1e0409b80630f96 0x151c00984f3013a))) (q (q (w 0xe6c1cb87a30a6a 0x2a4382800c8027 0x3f42ec87030146 0x57402585a101ca) (w 0xdb423e402d8b7a 0x1a406e87a707be 0x14d413e80d906b6 0x154c11b822680d3)) (q (w 0x13e40f0819281bb 0xf9c07a80dd08fa 0x14d4034800500c6 0xd04150829f0f46) (w 0x4025832d0686 0x3c1cb839d0736 0x161c4802d02ba 0xd04150829f0025))))))))) (q (q (q (q (q (q (q (q (w 0x14000800f065a 0xcb4150801280d3 0xe1c0028001001e 0x14c41f640dd80d2) (w 0x3741a280130226 0x1a41c385350ace 0xcb41cd8397000a 0x1e5a002c001001e)) (q (w 0xd0a009c15d0096 0x12e002832d028a 0x37c2c480590c0d 0x1764055838b0a6a) (w 0x12c1b580050b5e 0xb4009800f0746 0xa7c002879a8027 0xc04000832d0682))) (q (q (w 0x1df422c404b801e 0x17642f4804b06d2 0x70c06a404b800a 0x26c04e80c309e6) (w 0x1e4150804b06b6 0x419683430682 0x140308013005a 0xa7c3d680f8800b)) (q (w 0xe8c1d080010542 0x14129816b001e 0xd12000c013005a 0x94c000834101c2) (w 0xcb40168013000a 0x4042858c8003 0x3e0eb8780800b 0x17ec06d87370009)))) (q (q (q (w 0x1a5412f40058b7a 0x182a009c4e703a6 0xd0c000859700f2 0xcb400285bf01fa) (w 0x16c21e8696800b 0x10cc0908774805b 0x18613b844e8097 0x9dc307848b09a5)) (q (w 0x3b2034c4a10156 0x9dc3078057036a 0x2be25080af0156 0xd6c033809d01b1) (w 0x16c21e82d3056a 0xa7419685950b5e 0xe6c000830f0cb6 0xcb41a085fb072e))) (q (q (w 0x1682033c0050fae 0x17a400280670a16 0x19e0778446800b 0x1654061c0ff0c15) (w 0x30c2ec40d58002 0x1e400280010b2a 0xfec0a140058bf6 0x36e04285a081b3)) (q (w 0x136206ec05b0c0d 0x1206fc49d04f2 0x13430340e18712 0x2642ca80e5801a) (w 0x224000830106b6 0x176419680d5011e 0x141b5838b0f36 0xdac3cd40d581c2))))) (q (q (q (q (w 0x35606a85a081db 0x3e60e481cf0305 0x462086c0e10bb1 0x138403441138a2a) (w 0x183c03c8680828b 0x432057c0ab015e 0x5142de415f81fe 0x43608683950b5e)) (q (w 0x16ba0a2c0010b29 0x43411e8145015e 0x2be06a839502be 0x46206cc0d908f9) (w 0x153c28a847d07ce 0x90402e84fd09d6 0xd1400c823901ae 0x75c042861b03e2))) (q (q (w 0xcb406a80af001e 0x176002836b0002 0x2be139826d0305 0x141c580e101d9) (w 0x26406e85da800b 0xcb4002830106b6 0x38402e80010b2e 0x17604c85ec800b)) (q (w 0x17ec03c80670799 0x190c079857e80cf 0x1e42c883cd01fa 0x2641c4832d0686) (w 0x35600280010bda 0xe242f6809900cd 0x35600280d500cf 0x160206bc44907fd)))) (q (q (q (w 0x38616980f7064e 0x35600284e501a9 0x1652076c0990e75 0xa74016410d8e76) (w 0xc9421e846e8233 0x59e23485ae82bf 0x43600080990219 0x434044808f01c9)) (q (w 0x39600080990b2a 0x17b2086c1190689 0x1406a85d901ca 0x3542ec40058b42) (w 0x39611d811481ab 0x198a002c0850009 0x1743b8411583d6 0x1654196810c80bb))) (q (q (w 0x1600280d50002 0x4a06ac25d0305 0x10ac2ba410d820e 0x3620bbc663091e) (w 0x82c10684c504b2 0x4e00985d881b3 0x7dc21b81c702e9 0x4342ec4179824a)) (q (w 0x4360a28005073a 0x141ce80c30b6d 0x5ee05487708187 0x30c044808f001a) (w 0x51408685b701fe 0x30e2d08005073a 0x4a06ac26301a9 0x51406180fd00ce)))))) (q (q (q (q (q (w 0x3fc03385b68027 0x17400980c3028a 0x4e2d080c3028a 0x164c02ec0ff02c9) (w 0x19e0008005073a 0x32061c0ff0ed1 0x19c044808f0e12 0x141ce859301fe)) (q (w 0x149436f40678002 0x694019810d8286 0xd6c0b6820f07fa 0x1412983a3065a) (w 0x1c7c00940338002 0x6940864143800a 0x13343db830307fa 0xd5c018800104a6))) (q (q (w 0x43600285ed065a 0x22404780c30019 0x164c086858f00ba 0x4c00080670286) (w 0x141ce811a80bb 0x544212817080cf 0x2ac06e85d88187 0x3407f817a8237)) (q (w 0x224047811b0b52 0x174002839d00ce 0x26439d805c80cf 0x50e03380130066) (w 0x5c42eb83dd0ed5 0x49421b80c307e6 0x3402686070baa 0xb8427e82a1053a)))) (q (q (q (w 0x23c2fd834505da 0x2740a180790112 0xcc0b5809906aa 0xe841d1806704a6) (w 0x14009832d073a 0x634144406780ba 0x1334226844b0382 0x50435340c387be)) (q (w 0x11f406182550986 0x27c110806b07be 0x16a2035c38105da 0x17b404c811b01ba) (w 0x4c033805d0e3e 0x4c033810d000a 0x43dc858c80bb 0x141ce859d0b32))) (q (q (w 0x1cec2c6406780ba 0x27e03c80990002 0x19c19685ed068a 0x27c2f640c380ba) (w 0x10f4070806a813f 0x149402d80310d9e 0x1f4c2ce87950a1e 0x5dc2cf82b7053a)) (q (w 0x17ec2f68099056a 0x16641968357013e 0x19c06180010b1a 0x19e002801300ba) (w 0x111c03c8325051d 0xcc2ce809901fe 0x19c0868395073a 0xcb4009805d0b1a))))) (q (q (q (q (w 0x15e2009c0050002 0x1760098033865a 0x1ee4002839d0bb1 0x19c08c85a880cf) (w 0x1654002839d00ba 0xad43e9405d8002 0x17602e832d06ae 0x1762033c62b02ed)) (q (w 0x174009832d0cd2 0xaea02ec0010b2a 0x13142a4847d07f6 0x364106820b0a46) (w 0x149a035c3a306aa 0xd140f982ed0032 0x14ac12c83f8813f 0x640c584fd09e6))) (q (q (w 0x21404f40c382fa 0xe8c035835b0136 0x3c0eb80010742 0x1740098005065a) (w 0x7c417680c28003 0x2140eb834503e6 0x430485ed0136 0x4c002832d001e)) (q (w 0x4c196866700ba 0xc7c15582d08003 0x4e22b840a800b 0x3202ec4950875) (w 0xf2035c053009a 0x1ae4138403d8082 0x110415483f4813f 0x3660eb875e8187)))) (q (q (q (w 0xb5416c83090599 0x386224840c81bb 0x1f1a086c1ab02b5 0xc84238411981fa) (w 0x4660e981188237 0x382092c13f0cad 0x93400840e1856a 0x4e00981828023)) (q (w 0x1f8209fc10f0a39 0x4ac1f94141813a 0xfc20741438562 0x59622f840a828b) (w 0x5ae06a80a509ad 0x5920b6c0fd0959 0x59624e81830ce2 0x1c920bbc3ad05cd))) (q (q (w 0x94c3d4417b88aa 0x38609880e082fb 0x32a0c3c41f0e2d 0x4fc0f7418b8156) (w 0x31401183f2831b 0x30a0c9c0550562 0x13743c740c38862 0x66e25286e4832b)) (q (w 0x14ba0bdc42902f5 0x106c3d541898312 0x6861d98360833b 0x19443db80e10999) (w 0xc641db40e1873a 0x69e1748710834b 0x6a6240848f0429 0x6c62f084170bc9))))))) (q (q (q (q (q (q (w 0x5920dac05b0c69 0x9bc0e6848f03d2 0x6e43714165829e 0xf8c21186488377) (w 0x6260c483e8837f 0x70611c824101cd 0x3861ce826901c1 0x19820e3c33106b1)) (q (w 0x4520eec2590266 0x27435d4115814a 0x7860a7877e83bf 0x70403d808109c5) (w 0x7de0eb87bc8383 0xa8a08bc081022d 0x1c720edc1f503b6 0x16c31d41fb83ae))) (q (q (w 0x81611e85a28407 0x632103c3ab0d41 0x75c0ef81c704ae 0x77c366813e831b) (w 0x75c0e3818d03de 0x9ac07e8296827f 0x5560aa81cc831b 0x4443de81db0aa9)) (q (w 0x8fc0de828c839b 0x1db4399834a837b 0xe5c1c183cc83b7 0x86e04d87d88433) (w 0x1bf20f0c27703c1 0x4429584e30436 0x7043de421b849a 0x2cc114421f8e72)))) (q (q (q (w 0x1a8424386d48443 0xd74377422389ba 0x3de07b868c844b 0x115412442278466) (w 0x92600f800c8457 0x65a127c64d0685 0x5fc171832108c2 0x95609987cc832f)) (q (w 0x9661d6838d07a9 0x17642e385630bbd 0x1024021815684b7 0x3c43ea40438816) (w 0x41c1d9871884bb 0x11741638212820f 0xd3c1bc83908427 0xafc115425f86a2))) (q (q (w 0xb24124422b8946 0x92616084a30c52 0x1832130c463084d 0x21c003426d80f2) (w 0x3a2138c1d700fe 0x2b431940e980fe 0x9e6048834e84e7 0x6ca13dc09303f1)) (q (w 0xf8c2b94145828a 0x9fe1d4876484fb 0x1b2a13cc2af04f1 0xe64073428189ba) (w 0x111408d41bb8376 0xb8c17283908237 0xa1616687a08507 0xd9a144c441019d))))) (q (q (q (q (w 0x1c1a147c0bb094e 0xb043e04291894e 0x33e22180ce8537 0x1bfa150c0ad0e85) (w 0x1e427642a380aa 0x129c05d8764854b 0x8ae20f822a8177 0x1cc215bc49f0dd5)) (q (w 0x2dc10b42b98596 0x1aca05bc4a703d6 0x94c05042bb8122 0xb2607e84468143) (w 0xfd2165c0ad04cd 0x5da13ec27d0d5e 0xf8c38a42dd834a 0x8b40fc42df8846))) (q (q (w 0x1d435441f983c6 0x1aa2039c07303f2 0x8bc118862700de 0xf8c25280730926) (w 0x1c540c1407383c6 0x1d603983e302a6 0x1d40f1806f042d 0x6640fe406f894a)) (q (w 0x1bc009812907e2 0xf8c252807300ea 0x3540aa401383c6 0x50c00982df001a) (w 0xbea009c3e303c6 0x7a40d640218042 0x1ce15680ce80df 0x18b203ac0ff04b1)))) (q (q (q (w 0x105c2ef40cf84c6 0xc9414040d58bc6 0x19fc03c80ec8253 0xb415a829d0c5e) (w 0x8406140ed8fa6 0xb741ea40218882 0xa7401985a082a7 0x8407f81528067)) (q (w 0xcc06d834306fe 0x860768325065a 0x3404480ff0f5d 0xaa414440338aae) (w 0xf8c0a1803281b7 0x860108001082a 0xce26e84bb040d 0xa74020826d0c5d))) (q (q (w 0x16c3e9802d059a 0x106c2f1402d86a6 0x401685950083 0xe4a0a9c2e50042) (w 0xb407f81a505c6 0x106c2ca8153067a 0x8600080210bc6 0xb62ef841d0b29)) (q (w 0x86010800101da 0x121c33581ab0815 0x5fc12340ed893a 0x556360816082a7) (w 0x60a078c0f10e8d 0x7a40d4862d0096 0x36c173404b842a 0x3ec06641998976)))))) (q (q (q (q (q (w 0x9ea0d4c08f034b 0xf0c14d41ab8c06 0x6ac2e380010ba2 0x5842f481390bc6) (w 0x70c14682330142 0x1c842ec81a90b12 0xb40848595011e 0x332050c5a10256)) (q (w 0x168404780a101de 0x3dc0d285888143 0x165405081ff0466 0x1622050c08f03da) (w 0x284028869f044e 0x842f340518b2a 0x1c7c2ec40a1861a 0x5862f4812b8142))) (q (q (w 0x424069c0d30b41 0x74c02d817502f2 0x178c06a841b0b2a 0x6962f38001082a) (w 0x72c09f82430b41 0x165414a82990466 0x38412580fd0c6e 0x179c1ce8001082a)) (q (w 0x16bc0d280a10bb2 0x4c33485a081c3 0xb420d85e30027 0x16f407081190b2a) (w 0x420a832d02c2 0x2842ec85e70bd2 0x1054196801281c3 0x28407084e90bb2)))) (q (q (q (w 0xb42ca841b0bc6 0x69a009c5e70002 0x13b41a087c50106 0x17b40e380310712) (w 0x107400985af0cba 0xe74000832d0b2a 0x2842ec85e70bd2 0x26415282c88027)) (q (w 0x17a41ce832d0bda 0x176407084e90026 0x19e42ec40138142 0x182018c0790142) (w 0x59c3cc85f5031e 0xf82070c201001a 0xd0414f872b027a 0x1e54170854f0a56))) (q (q (w 0x8d411d84f309c6 0x185c03f80870ef6 0x168400781d70c36 0x3e40ba8109023a) (w 0xe541cb84bd0306 0x17642608415065a 0x4c229849d0142 0x402d80d50296)) (q (w 0x13942ec400f8bce 0x14f203fc5bd0142 0x197c041808785d2 0x16241c484ed0682) (w 0xcb404c805780ae 0x3c1f283970062 0x1fc05085d90736 0xcb402b40838b7a))))) (q (q (q (q (w 0x3c1f283970062 0x2842ec807f0736 0x1943ab40578b7a 0x18040548053024e) (w 0x20c33f82b500ae 0x80403f839b001e 0x16f40098001082a 0x3e05085d90bce)) (q (w 0x78413b804b01a9 0x6d2025c4a10156 0x45406a4057882a 0x15c08f812101c2) (w 0x12c2d74057882a 0x4c2f38001001e 0x74c0938174801f 0x29406a806b01c2))) (q (q (w 0x105402b806102ca 0x56c0c081ae8097 0x80c0bc84df007e 0x12e02580d500b6) (w 0x74c26f826b07d5 0x4009800f0096 0x135419b40578bce 0x74c26f845300b6)) (q (w 0x420a804b00ae 0xb2400780130bce 0x10a007c031001e 0xe540cc80df0cfa) (w 0x19439382b506ae 0x178c24e845307c6 0x3c2ca802d0836 0x179c00084150026)))) (q (q (q (w 0x4e258800f865a 0x86a018c4b10b79 0x95c2f84043827a 0x75c3d4842f0bd2) (w 0x43c08885df0216 0x75c0a0871d0136 0x16842ca800f065a 0x9840c3404b81a6)) (q (w 0x42408885df080e 0x168402585e301a6 0x3a025c595001e 0xa8a02bc5e3085a) (w 0x7600e80c903ce 0x3402784390821 0x7419e808f0112 0x17dc3048099056a))) (q (q (w 0x165409c804b001e 0x1c04063401d80ae 0x16f202bc0fd04ce 0x50c2f480570256) (w 0x10d42578481092a 0x26400e804b001e 0x1e1421785e88097 0x2842ec801d0096)) (q (w 0x1bec2f4401d801e 0x2842ec801d073a 0x18742d7401d801e 0x760078439003a) (w 0x12e30c80a502cd 0x3c00e805d02c1 0x16ba009c0130b7a 0x3e40b7401d8096)))))))) (q (q (q (q (q (q (q (w 0x2540ff81e502a6 0x180405480530246 0x171c00e82010292 0xb3200ec73b0026) (w 0x124434c404b8852 0x33402bc6010576 0x70430d405d818e 0xa3c0a240658c2e)) (q (w 0xce425183bd06ce 0xcd4011873c80d7 0xc6c16282e7001a 0x1d6c15182d905aa) (w 0x171c06d82ad037e 0x106c2f180238026 0x1fe20a802d0b2a 0x7a425f83350e35))) (q (q (w 0x66c0bd818305ce 0x36c03983e3094a 0xaa419082d280e7 0x6cc01b806b05ce) (w 0x8ac34982c10107 0x174420a83e30946 0x106c2f1802d00fe 0xc8416740958b2a)) (q (w 0xce4110409b8552 0x8ac04a809b05ce 0x178c03f85d10582 0x165420a802d0836) (w 0x1ae1f1806a805b 0x1104169804504f9 0x1ac17382a90642 0x5ec2e3800f0ba2)))) (q (q (q (w 0x12a42ca84a500e6 0x20a007c3e3005a 0xf8c349822b0946 0x8c2e8400f801e) (w 0x8a007c00f0047 0x31a007c00f0582 0x24c07f872100ae 0x24c02e40238bb2)) (q (w 0x1cec04682a280af 0x97a02ec0930192 0xabc2168283050a 0x2a401183c70eda) (w 0x24c0568601017e 0x1442f3406b80ae 0x17442d7801d00d6 0x24c30080ad0156))) (q (q (w 0x15c07e85bd0046 0x1194369401d80ba 0x10f43ab801f02ea 0x7c1608756803f) (w 0x1afc09186a3087a 0x174439d80b30162 0x16c00e85c70026 0xb5c1c4874a803f)) (q (w 0x16c2bd843d0bb2 0x34161835f072a 0x174404786bf0112 0x7c00e85c70026) (w 0x4c3b385d0803f 0x1742011c01d0b8e 0x8c3bb80130e1e 0x17f2011c01d0b8e))))) (q (q (q (q (w 0x179a028c0a70676 0x171c00985d10932 0x1f43884057803a 0x19bc2f780490056) (w 0x4e40ce82b506de 0x178c1af8797074e 0x10c400783950376 0x8fc18983110cf6)) (q (w 0x70c14683d1046e 0x3ec2ec85890712 0x7b41f280ff015a 0x3bc2ca80130ba2) (w 0xb400e85c70046 0x3e02b801f0b7a 0x1e5c2f181390d59 0xd7c0dd82b50582))) (q (q (w 0xf4410e83950626 0x3c40de867b01ee 0x2b407d85890712 0x7b407780130ba2) (w 0x742e380230b2a 0x177c02b801f0b7a 0x3fc2ec400f801e 0x8c07e8023001e)) (q (w 0x762738106801f 0x13da00fc1030c89 0xbfc3bc402384a2 0x190413484c70482) (w 0xd1c23a832f05d2 0xe241e480850cd2 0xb609981548057 0x1744024c0130b8d)))) (q (q (q (w 0x8340d1812480af 0x46a02ec1d70bf2 0x12c002406b83a2 0xb8c00480550d2e) (w 0x5da002c01d0556 0x139c08083db0d36 0x16002804b864a 0xd601b80350421)) (q (w 0xde2e780210b89 0x57c035806108c1 0x74c21e8067019e 0x562030c2e309ce) (w 0x84400681d102d6 0x139c3b4816d0532 0x15b4080826500c2 0x1682002c0050096))) (q (q (w 0x6c006400f801e 0x12e18685d88037 0x4404e801509c5 0x1e740f781f101ca) (w 0x1860eb8661041a 0x82c104802f04e1 0x77c10f406783ae 0x1ae08881d7005a)) (q (w 0x8a039c0ad0781 0xabc06e4023849a 0xf601e82cc80fb 0x1d72039c2bd00e5) (w 0xab40ed407f8852 0x22621481288107 0x1b62046c3c3013d 0x9142d0408f8162)))))) (q (q (q (q (q (w 0x2560f680968127 0x168204bc1ed0259 0x7b4005409b8eaa 0x20e0f680828017) (w 0x18c204ec3330c25 0x1db4045800d0162 0x276199834d013a 0xe3417380b506c9)) (q (w 0x6a04fc09d071e 0x6e1a482d10072 0xccc00d84830019 0x2741d780b9057a) (w 0xe3c1738325013e 0xfba00dc09d071a 0xe615484410862 0x1582011c0230225))) (q (q (w 0x20a04ec75b0546 0xc6c17340838862 0xcd404e809f85ea 0xc2417340838106) (w 0x10dc30882d505ee 0xa8c19a848d055a 0x20e041809d0eb6 0x274041809f0135)) (q (w 0x108c3a64083866a 0x27637f82d88137 0x96c1e880ef0079 0xb541bb837b0586) (w 0xf9402782e70136 0xbd4187837f067a 0x10c404e831b0842 0xab4041875b04f2)))) (q (q (q (w 0x1d6c0418279001a 0xf1424086e6807b 0x26e0ea86228107 0x185a04ec4dd0769) (w 0x214127409f830a 0x198401785f88143 0x23624f808c805f 0x1652053c1750b29)) (q (w 0x3f438440a983a6 0x1360268594816b 0x16aa05cc7350b29 0x5c42ca40bf807a) (w 0x34e314800c819f 0x165206dc4a70ec5 0x73c2ca40dd887a 0x38608f859481bf))) (q (q (w 0x1652078c42b0b29 0x16c2ca40f98392 0x14e029859480b7 0x165207dc1470b29) (w 0x53c2ca410182a2 0x41e0a685948207 0x55a084c1730b29 0x5740ac410b82ba)) (q (w 0x25e0ae8096821f 0xb52054c0a90211 0xf42d9411380b6 0x30405341158b72) (w 0x73423d80628183 0x129c2be406383de 0x46e083800c8233 0x1024209810b01e1))))) (q (q (q (q (w 0x42e3508453090e 0x3e606f80f90305 0xb5a004c00900f9 0x1ec203ec05b01ba) (w 0xd4006411d814a 0x9d408740358316 0x18a40f580b70c46 0x15402d804f001a)) (q (w 0x103205bc0b30192 0x1da087c2c50202 0x9e41be800d0146 0x102c242848d0dba) (w 0x1de229810f093a 0x25a051c4df0171 0x7a407c4097832e 0x192a05cc1190212))) (q (q (w 0x33a07cc2a90862 0x422053c0a7021a 0x1be108821700de 0x7a410880fb0305) (w 0x186a086c57704de 0x33a00bc019002e 0x66083804d00de 0x13fc0b180470389)) (q (w 0x8e4032807b04aa 0x44439c802d0482 0xb60eb811703ee 0x44404283890525) (w 0x1961dd80ba808f 0x13406e81070151 0x374229810e8153 0x33e01e80d48177)))) (q (q (q (w 0x19ca06ac05b0595 0x70c0ce41078272 0x46611e80a0821f 0x47e09787510019) (w 0xaac1c98065014d 0xb0c30f8697004e 0xc9406e807d00b6 0x644076402780a2)) (q (w 0x29e229828100cb 0x112404c85f302d1 0x38c083820f056a 0x5a2076c3b10272) (w 0x12740858413007e 0x1a8424384530be6 0x1114236403f8762 0xfc16382e70646))) (q (q (w 0x134029800c807f 0x1bc070811a809b 0x1be125809a80a7 0x172034c3c300d1) (w 0x93400880230f22 0x168c28585a88023 0x14c0f586f28137 0x43406e80df0182)) (q (w 0x26c05987b3016e 0x16f2029c05b093e 0xf4a029c0530e5a 0x9e1d884dd004e) (w 0x1bc394405380a6 0x2dc03c823d0c7a 0x8f42d9406f8166 0x1ec0c280108137))))))) (q (q (q (q (q (q (w 0x5407a86550e52 0x169404d86410c2e 0x17142e085b300de 0x3c02b802700a6) (w 0x9e15a80d68023 0x862029c0010ba1 0x28c008406f81ea 0x44c15880d28023)) (q (w 0x1a4c08082c101e2 0x3c411282488137 0x1234160845300fe 0x4602b80110daa) (w 0x121c053821306c5 0xcc26e83b10d42 0xad425584d280ff 0x7ec071824b0132))) (q (q (w 0xd2051c49f0f52 0x10742ef40358d3a 0x1eec2ec40a78022 0x178a05bc00f047a) (w 0x4420d80a70d4a 0x1b4403485ae8183 0x4c05b85d100d3 0xe417340b78982)) (q (w 0x3c39680b681af 0x16f40e8818c81c3 0x1b443448233011a 0x23600985d10982) (w 0x2de00780b701c2 0x134c2d784890521 0x92c26e849f0762 0x192070c057016e)))) (q (q (q (w 0x114c03680890852 0x16f2032c32509ba 0x3a036c5af000a 0x114c1d885e30146) (w 0x4426e83b108fe 0x2dc070824b00ae 0x121c25d80d68113 0xec403f84d30dee)) (q (w 0x27426e8011093e 0x19401b407f882a 0x224008841b00fe 0x176201bc24b016e) (w 0x1a2032c0370f6a 0x19603280698982 0x198403387390005 0x44000800f03ae))) (q (q (w 0x1e1a001c065006e 0x83c22482b50132 0x127c09c81070ab2 0x9ac2dd40658d8e) (w 0x400185d080cf 0x3bc26e87528007 0x15c01b80030516 0x226001806d00ff)) (q (w 0x42e883b100c9 0x88a032c4dd0022 0x3b403280670762 0x174401b80890022) (w 0xc26e800100fe 0xde35280a68007 0x4e06080130ba1 0x14408f40038006))))) (q (q (q (q (w 0x76414f818880a3 0x4443de855508f2 0x1764285800e80cb 0x4e009805300d2) (w 0x177a029c72d001d 0x4a033c5e30832 0x234009405380a6 0x15a009c053001e)) (q (w 0x1440094037806e 0x192028c0570bbe 0x4400781b9047a 0x4a028c0510006) (w 0xdc2f1405380da 0x4402980510836 0x70c0ca8588806f 0x15c00980030022))) (q (q (w 0x24c302829680a3 0x6dc07680a30496 0xadc26e83c70006 0x1442e883b10b7a) (w 0x4400980370042 0x114c019803e80a7 0x14a019c17f09ba 0xadc01985e30836)) (q (w 0x1442e883b10b7a 0x6dc00880370402 0x171c00980210006 0x4608880628007) (w 0x32001c5ff0005 0x16c15340138122 0xe242e4402181ba 0x75406d86768067)))) (q (q (q (w 0xfe05784f4806f 0x132028c66d05cd 0x20400340538116 0x1d12003c1d700f6) (w 0x11aa031c0f5047a 0xfc230844501be 0x37402d80b901f6 0xfe2538073015a)) (q (w 0x3e40618055012d 0x18c2f440658862 0x12c24d85af0062 0x4a018c5e70df6) (w 0x12e06680138116 0x6606480190025 0x3fc01d80530315 0x136052804c8077))) (q (q (w 0x31c02f80710069 0x7ca01ac0ab04ca 0x177a02fc1ef0382 0xf42ee4069807a) (w 0x1ec021872880db 0x1fe03185ac80e3 0x2062d380030b61 0x2262f480030ba1)) (q (w 0x22e2df80030b69 0x2362e580030bb5 0x24611d809f0e7d 0x24e2f080030b99) (w 0x20e393845d0105 0xc2ed801b0b91 0x4d420084c68037 0x1c31e4097889a)))))) (q (q (q (q (q (w 0x1e129802f03ae 0x17642f181a10ba1 0xafc03a82e6805f 0x16c19286b10042) (w 0x12401740758bb2 0x14c065402f80ea 0xbc2f14049818e 0x44c15780d2805f)) (q (w 0x14e07882c1011e 0x42407781b70ca9 0x16c2d781030316 0x18c017407581e2) (w 0xb9a047c07507ee 0x19841258083077e 0x1d41e380770262 0x114c010849d01e2))) (q (q (w 0xfdc01780bb0026 0x1da029c0530ba6 0x18f403080790262 0x3c40eb83c7047a) (w 0xfdc01785e900d2 0xbe047805300ea 0x16c025c0b50095 0xbe01785bd01fa)) (q (w 0x15a025c0fd0095 0xce43c44053805e 0x16c17982b30dde 0x14c07882c10136) (w 0x1cc028402f805e 0xb041798051815a 0x18601785e280a7 0x8f431e811700e1)))) (q (q (q (w 0x1c62de81d701ca 0x45c03d80430bf1 0x8f406386410132 0x39403885d901fe) (w 0x1842de80690e9e 0x174402d804b03ae 0x62c02680488087 0xee01d85d88093)) (q (w 0x62026c0130191 0x37402d80090ada 0xbc2d785e90942 0x1dbc2ec40198086) (w 0x1d3c06c80710132 0x12c2d780690b7a 0x64017805b0bc6 0x242b6804c8087))) (q (q (w 0x2602d80dd0152 0x8403e802708cd 0xf3c274830f01ba 0x130425483c7073a) (w 0xbc06785e30032 0x1240778069007a 0x10c01d80430062 0x174401780430012)) (q (w 0x1b5c271400980ae 0x614073805d0046 0x1ca403d828d049a 0x17940eb813d01ea) (w 0x8f430b8641002a 0x20401780030116 0x6c018800906a6 0x560188009067a))))) (w 0xd4c00a80070b79 0xac5af0012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,66527433515093),(1,17114521721),(2,15101075639),(3,572004436038574133),(4,14361731112),(5,116558232870965),(7,52),(8,257522056758416179545309093929),(9,14295408774),(10,7859177766591262007336),(11,37936842579973),(14,15101255873),(15,12953239697),(21,4685909895568832258101),(22,3837377666082014666793),(23,15502581800),(24,983093),(25,1144030862041161821),(26,927847638392635536),(27,64986515060297305875529779),(28,15369781453),(30,1876181),(31,76775276016191141840347176),(32,126451958226985),(35,454916894383054889),(40,16510542028),(41,1108013067185873032),(43,1753300),(47,238718271128633350),(49,572010483352526901),(50,9371981943266586566697),(51,1035953262312202281),(52,1744996),(53,3837377678726398386217),(54,126458132217956),(55,53332421566529),(57,1761487),(63,69519949814697242101555253),(64,819724409534857270),(67,3689754183243829649412),(68,8456708182),(69,864760405808562240),(70,1008875593884500054),(72,571992890495377453),(73,1026889992394014806),(74,954845044417790005),(75,4685941425714630090793),(80,50583239622709),(94,118211594346631),(95,117110202990646),(105,127008022511748),(106,14429986856),(116,1787975784867209222),(123,436884902009708561),(135,36573806365385931802943496),(138,105559827841088),(140,50583239663669),(142,117110270591123),(190,4685936901221664596009),(197,12282232968),(201,8560320698771452379269),(208,15503990999),(216,9371981942711529709673),(238,571987392802971689),(258,864791188107345973),(276,127008023134358),(295,414377898989232148),(302,35737685008401),(313,15101255878),(319,1108009218089869462),(328,122060220809399),(336,14429618321),(337,1196169),(348,1040449725516660871),(375,2109620692289712716710386317246500),(377,127557107761288),(380,117112082899092),(389,1108003719927685270),(433,123709689569486),(441,123709488275639),(587,114905475432480),(621,1108003720128938134),(630,53332018872340),(645,53332018733109),(661,217707194990636),(687,2213848004916915896326),(778,14899929223),(788,15503909011),(799,35737819324436),(800,32989040254996),(810,35737685065760),(818,571992890495377446),(820,53332018872373),(822,135254628819094),(829,53332622876704),(835,100616052572296),(837,122060220833975),(839,8302025743298712887456),(840,572010485097603104),(841,127008962699430),(854,544992186539229222),(876,127008023158934),(890,127008492937366),(891,1035953266741813289),(918,46733606707253),(929,10067542161),(932,1044953324808372359),(948,12282232967),(969,454893802491289620),(980,463904850171043881),(990,454896551270432809),(1002,292763115588943889),(1005,2398355985748178935849),(1020,454899300049428500)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2547524,get4 s2547524 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2547524 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (w 0x16bc0048353000d 0x1cb404540198b7a 0xc00c85c90102 0x241a980150062) (w 0xf439685c8802b 0x64040808b0362 0xc1a9802f002a 0x2200ac0310012)) (q (w 0xfa00ac01501aa 0xc01780510642 0x2400a84a70062 0x81401681148013) (w 0x2fa00ac009047a 0x5432081f50222 0x5603c8009067a 0x662d280630b65))) (q (q (w 0xe7c2d18017010d 0x142c34883d1068e 0x6402383890cf6 0x1e406580ef002a) (w 0x22a00ac0090192 0xd4c00a80810c7e 0x2b401880c900f2 0x8f407b8582802b)) (q (w 0x1642de800900c6 0x43c2c54017802a 0x5c2f280810116 0x154027800d0c52) (w 0xd4c00a804500b2 0x5601880090006 0x170429580e90f25 0x1a4c36c82350baa)))) (q (q (q (w 0x4c409b85d70fb6 0x7740be8253015a 0x2342db80910cca 0x241a980150b52) (w 0x3dc2c440158062 0x2f400982a1047a 0x5e00a83330012 0x4c409d803700bd)) (q (w 0x16ec08886ad012e 0xc400486d9022a 0xad43458395067a 0x5405984a709b6) (w 0x1f542c34017802e 0x1d0c07a850b0012 0x1942e140198166 0xc28580090ff2))) (q (q (w 0x14400c80790062 0x6e00b8015094e 0x9416880f5092d 0xa8c1ca8019012a) (w 0x6c31482c10dea 0x6600b80150166 0x19ec19583950521 0x1614079808509da)) (q (w 0x19200dc0b30e86 0x11c19585b90452 0x14400d807909da 0x129c00180190b66) (w 0xc400480150166 0x28200bc5d9002e 0x93a00cc5c90066 0xb9a00dc5c90066))))) (q (q (q (q (w 0x129c199830b05f2 0x176c11e80190166 0xd4c045866d0006 0x129c05980170062) (w 0x67c2af4015802a 0x4c0148287051a 0x6c11e80790012 0x5403c80f5047a)) (q (w 0xd4c00b808b0bb6 0xf52009c0310006 0xecc139868f06c6 0x5e12e8008802b) (w 0x1e1a980070b5d 0x541bf81190b8d 0x1c253837304fe 0x22400980ff015a))) (q (q (w 0x1e2de803106a6 0x107419982b900d9 0x2c400480310836 0x2c402780c90016) (w 0x2402080308017 0x175c03f85e48027 0x34a00ac0310006 0x6e00a801980aa)) (q (w 0x105400a84a300a5 0x6c00480310836 0x2c00480310836 0x2c0d080128017) (w 0x13c3a4400b800e 0x19437b4013882a 0xbca00ac0090062 0x4c00a80190582)))) (q (q (q (w 0x1054018800300a2 0x2e0058007094e 0xf8c251803900a1 0x106c00585b90b76) (w 0x240188007083a 0x2e0338008800f 0x185407580d10019 0xb9c24083bd0326)) (q (w 0x194218824b00a2 0x242f1800b0f52 0x3f405680310006 0xe2d78073000e) (w 0x1754049802b0b85 0x1b641a980090f26 0x1e401886f5072a 0x108c00380fd018a))) (q (q (w 0x18a405682a305e6 0x2e25180510582 0x2c2d486690b49 0xc11486d90656) (w 0xe003801d015a 0x1cc001801f0069 0xe00380ad01fa 0x242e8806b00d1)) (q (w 0xc02b80030b5e 0x2e00185d0800f 0x62c3b480550019 0xbba006c0fd023a) (w 0x1ef416d847903b2 0x1a40dc81110022 0x1bc11e80f50caa 0xc400580090002)))))) (q (q (w 0x1c00685bc8023 0x1a1a006c5d90022 0x162403c810500b2 0x16f403480170ff2) (w 0x3400380050012 0xc400580010b8e 0x420e80688003 0x15a000c0090062)) (w 0x780010006 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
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
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h44 h58 h59 h62 h64 h76 h79 h81 h92 h100 h108 h120 h122 h126 h188
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u78 := (R u14 Z671 14)
  have u21 := Z1042
  have u85 := Z1043
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4013 u62 62) u126 126)
  have u33 := (R (R Z4099 u62 62) u126 126)
  have u97 := (R (R Z4100 u62 62) u126 126)
  have u53 := (R (R Z4158 u62 62) u126 126)
  have u117 := (R (R Z4159 u62 62) u126 126)
  have u211 := (R u212 Z3335 212)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2547524 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1341,(R (R Z2616 u59 59) u179 179),(R u1 Z3 1)⟩,⟨(R u14 Z476 14),Z1620,(R u121 Z2936 121),(R u14 Z476 14)⟩,⟨(R u79 Z813 79),(R u37 Z1969 37),Z3351,(R u79 Z813 79)⟩,⟨(R u85 Z1066 85),Z2330,Z3901,(R u85 Z1066 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u21 Z1456 21),Z2675,(R u65 Z67 65)⟩,⟨(R (R Z534 u12 12) u15 15),Z1732,(R u121 Z3038 121),(R (R Z534 u12 12) u15 15)⟩,⟨Z922,(R u120 (R u100 Z2049 100) 120),Z3501,Z922⟩,⟨(R u21 Z1133 21),Z2394,(R (R Z4048 u62 62) u126 126),(R u21 Z1133 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u14 Z1517 14),(R u120 Z2791 120),(R u65 Z129 65)⟩,⟨(R u76 Z602 76),(R u100 Z1799 100),Z3211,(R u76 Z602 76)⟩,⟨(R Z957 u17 17),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3641,(R Z957 u17 17)⟩,⟨Z1196,(R u79 Z2426 79),Z4115,Z1196⟩⟩,⟨⟨Z370,Z1583,(R Z2858 u117 117),Z370⟩,⟨(R u14 Z690 14),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3300,(R u14 Z690 14)⟩,⟨(R (R Z1011 u28 28) u148 148),(R Z2219 u108 108),Z3773,(R (R Z1011 u28 28) u148 148)⟩,⟨(R Z1256 u17 17),(R (R (R Z2511 u17 17) u33 33) u53 53),Z4147,(R Z1256 u17 17)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2641,(R u65 Z19 65)⟩,⟨(R u76 Z488 76),(R (R Z1630 u64 64) u160 160),(R u121 Z2940 121),(R u76 Z488 76)⟩,⟨Z883,(R u101 Z1985 101),Z3425,Z883⟩,⟨(R u21 Z1080 21),(R u14 Z2342 14),(R (R Z3916 u62 62) u126 126),(R u21 Z1080 21)⟩⟩,⟨⟨Z88,(R u21 Z1467 21),(R u120 (R u100 Z2679 100) 120),Z88⟩,⟨(R u79 (R u76 Z543 76) 79),(R u100 Z1750 100),Z3052,(R u79 (R u76 Z543 76) 79)⟩,⟨Z927,(R u120 Z2057 120),Z3519,Z927⟩,⟨(R u21 Z1145 21),Z2409,Z4056,(R u21 Z1145 21)⟩⟩,⟨⟨Z153,(R (R Z1551 u78 78) u126 126),Z2806,Z153⟩,⟨(R (R (R u76 Z615 76) u92 92) u108 108),Z1809,(R (R (R Z3233 u59 59) u64 64) u191 191),(R (R (R u76 Z615 76) u92 92) u108 108)⟩,⟨Z968,Z2161,Z3649,Z968⟩,⟨(R u120 Z1215 120),(R (R (R Z2456 u44 44) u64 64) u176 176),Z4123,(R u120 Z1215 120)⟩⟩,⟨⟨(R u1 Z414 1),Z1588,(R u120 Z2907 120),(R u1 Z414 1)⟩,⟨(R u79 Z772 79),(R u37 Z1906 37),(R Z3313 u126 126),(R u79 Z772 79)⟩,⟨Z1018,Z2276,Z3817,Z1018⟩,⟨(R u121 Z1274 121),(R (R Z2563 u58 58) u178 178),(R (R Z4167 u62 62) u126 126),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1388 u92 92),Z2645,(R u1 Z39 1)⟩,⟨(R u76 Z500 76),(R Z1653 u92 92),(R u121 Z2944 121),(R u76 Z500 76)⟩,⟨Z898,Z2020,Z3446,Z898⟩,⟨(R u85 Z1106 85),(R (R Z2379 u78 78) u126 126),Z4019,(R u85 Z1106 85)⟩⟩,⟨⟨(R u1 Z103 1),(R u85 Z1488 85),(R u120 (R u100 Z2685 100) 120),(R u1 Z103 1)⟩,⟨(R u76 Z547 76),(R u100 Z1754 100),(R (R (R Z3104 u92 92) u108 108) u122 122),(R u76 Z547 76)⟩,⟨Z936,(R u57 Z2080 57),Z3545,Z936⟩,⟨(R u85 Z1167 85),Z2414,Z4064,(R u85 Z1167 85)⟩⟩,⟨⟨(R u76 Z178 76),Z1558,(R (R Z2830 u53 53) u56 56),(R u76 Z178 76)⟩,⟨(R u79 Z657 79),(R (R u100 Z1866 100) u108 108),Z3259,(R u79 Z657 79)⟩,⟨Z972,(R (R Z2169 u108 108) u122 122),Z3665,Z972⟩,⟨(R u120 Z1223 120),(R (R (R Z2461 u44 44) u64 64) u176 176),(R (R Z4131 u62 62) u126 126),(R u120 Z1223 120)⟩⟩,⟨⟨(R u65 Z437 65),(R u79 Z1595 79),(R u120 Z2911 120),(R u65 Z437 65)⟩,⟨(R u14 Z791 14),(R u37 Z1912 37),Z3320,(R u14 Z791 14)⟩,⟨(R Z1039 u92 92),(R u37 Z2290 37),Z3825,(R Z1039 u92 92)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2589 u122 122),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1392 u92 92),Z2651,(R u1 Z45 1)⟩,⟨Z512,(R Z1657 u92 92),(R u121 Z3028 121),Z512⟩,⟨(R Z906 u17 17),(R u100 Z2042 100),Z3495,(R Z906 u17 17)⟩,⟨(R u85 Z1111 85),Z2385,Z4034,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z118 65),(R u14 Z1506 14),(R u120 (R u100 Z2690 100) 120),(R u65 Z118 65)⟩,⟨(R u79 Z556 79),Z1785,(R (R Z3129 u53 53) u62 62),(R u79 Z556 79)⟩,⟨Z945,(R u121 Z2102 121),Z3613,Z945⟩,⟨Z1187,(R u79 Z2418 79),Z4071,Z1187⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z1571,(R u120 Z2840 120),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u14 Z683 14),(R (R u100 Z1870 100) u108 108),Z3263,(R u14 Z683 14)⟩,⟨(R Z985 u81 81),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3689,(R Z985 u81 81)⟩,⟨(R u57 Z1242 57),Z2485,(R (R Z4139 u62 62) u126 126),(R u57 Z1242 57)⟩⟩,⟨⟨Z459,(R u79 Z1599 79),(R u57 Z2927 57),Z459⟩,⟨(R (R Z802 u12 12) u15 15),(R u101 Z1936 101),Z3325,(R (R Z802 u12 12) u15 15)⟩,⟨(R u21 Z1046 21),(R u101 Z2307 101),Z3868,(R u21 Z1046 21)⟩,⟨(R (R Z1337 u92 92) u122 122),Z2606,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1353,(R (R Z2618 u59 59) u179 179),(R u1 Z5 1)⟩,⟨(R u14 Z477 14),(R (R Z1627 u28 28) u160 160),(R u121 Z2937 121),(R u14 Z477 14)⟩,⟨(R u76 Z820 76),(R u37 Z1970 37),Z3359,(R u76 Z820 76)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),(R u14 Z2333 14),Z3902,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z69 65),(R u21 Z1458 21),(R u100 Z2676 100),(R u65 Z69 65)⟩,⟨(R u79 (R u76 Z539 76) 79),(R (R Z1734 u33 33) u36 36),(R u121 Z3039 121),(R u79 (R u76 Z539 76) 79)⟩,⟨Z923,(R u120 Z2051 120),Z3505,Z923⟩,⟨(R u21 Z1140 21),Z2399,Z4050,(R u21 Z1140 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1527,(R u120 Z2792 120),(R u65 Z130 65)⟩,⟨(R (R u76 Z612 76) u92 92),(R u100 Z1800 100),Z3226,(R (R u76 Z612 76) u92 92)⟩,⟨(R Z959 u17 17),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3642,(R Z959 u17 17)⟩,⟨Z1199,(R u79 Z2427 79),Z4116,Z1199⟩⟩,⟨⟨(R Z377 u136 136),Z1584,(R u120 Z2887 120),(R Z377 u136 136)⟩,⟨(R (R u14 Z692 14) u142 142),(R u101 Z1889 101),(R u120 Z3307 120),(R (R u14 Z692 14) u142 142)⟩,⟨(R (R Z1013 u28 28) u148 148),(R Z2220 u108 108),Z3774,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u121 Z1265 121),(R u121 Z2516 121),(R (R Z4152 u62 62) u126 126),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z1364 u28 28) u59 59) u155 155),Z2642,(R u65 Z25 65)⟩,⟨(R u76 Z489 76),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2941 121),(R u76 Z489 76)⟩,⟨Z894,(R u101 Z1995 101),Z3427,Z894⟩,⟨(R u21 Z1081 21),(R u14 Z2347 14),Z3917,(R u21 Z1081 21)⟩⟩,⟨⟨(R u1 Z90 1),(R Z1470 u157 157),(R u120 Z2680 120),(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u100 Z1751 100),(R (R Z3099 u108 108) u122 122),(R u79 (R u76 Z544 76) 79)⟩,⟨Z929,Z2064,Z3521,Z929⟩,⟨(R u85 Z1156 85),Z2411,Z4057,(R u85 Z1156 85)⟩⟩,⟨⟨(R (R Z163 u12 12) u36 36),Z1553,Z2823,(R (R Z163 u12 12) u36 36)⟩,⟨(R (R (R u76 Z616 76) u92 92) u108 108),Z1811,(R (R (R Z3234 u59 59) u64 64) u191 191),(R (R (R u76 Z616 76) u92 92) u108 108)⟩,⟨Z969,(R (R Z2164 u108 108) u122 122),Z3651,Z969⟩,⟨(R u120 Z1217 120),(R (R Z2457 u44 44) u176 176),Z4124,(R u120 Z1217 120)⟩⟩,⟨⟨(R u1 Z420 1),(R u79 Z1589 79),(R u120 Z2908 120),(R u1 Z420 1)⟩,⟨(R u79 Z773 79),(R u37 Z1907 37),Z3317,(R u79 Z773 79)⟩,⟨Z1027,(R u37 Z2278 37),Z3820,Z1027⟩,⟨(R u121 Z1277 121),(R (R Z2565 u58 58) u178 178),(R u121 Z1277 121),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1389 u92 92),Z2646,(R u1 Z42 1)⟩,⟨(R u76 Z501 76),(R Z1654 u92 92),(R (R u121 Z2945 121) u122 122),(R u76 Z501 76)⟩,⟨Z899,Z2026,Z3470,Z899⟩,⟨(R u85 Z1107 85),(R (R Z2380 u78 78) u126 126),Z4025,(R u85 Z1107 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1500,(R u120 Z2686 120),(R u1 Z104 1)⟩,⟨(R u76 Z548 76),(R Z1763 u97 97),Z3105,(R u76 Z548 76)⟩,⟨Z941,(R u121 Z2093 121),Z3557,Z941⟩,⟨(R u85 Z1168 85),(R u79 Z2415 79),Z4068,(R u85 Z1168 85)⟩⟩,⟨⟨(R u76 Z181 76),Z1560,(R u120 Z2837 120),(R u76 Z181 76)⟩,⟨(R u14 Z672 14),(R u100 Z1867 100),Z3260,(R u14 Z672 14)⟩,⟨Z980,Z2170,Z3666,Z980⟩,⟨(R u120 Z1226 120),(R Z2482 u108 108),Z4132,(R u120 Z1226 120)⟩⟩,⟨⟨(R u65 Z441 65),(R u79 Z1596 79),(R u57 Z2923 57),(R u65 Z441 65)⟩,⟨(R u14 Z792 14),(R u101 Z1932 101),Z3321,(R u14 Z792 14)⟩,⟨(R Z1040 u92 92),(R u37 Z2296 37),Z3854,(R Z1040 u92 92)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2591 u122 122),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1393,Z2656,(R u65 Z63 65)⟩,⟨Z528,(R Z1658 u92 92),(R u121 Z3029 121),Z528⟩,⟨(R Z908 u17 17),(R u120 (R u100 Z2043 100) 120),Z3496,(R Z908 u17 17)⟩,⟨Z1129,Z2387,Z4035,Z1129⟩⟩,⟨⟨(R u65 Z126 65),Z1511,(R u120 Z2691 120),(R u65 Z126 65)⟩,⟨(R u79 Z557 79),(R (R Z1788 u33 33) u36 36),(R u121 Z3143 121),(R u79 Z557 79)⟩,⟨Z946,(R u121 Z2106 121),Z3632,Z946⟩,⟨Z1188,Z2420,Z4072,Z1188⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R Z1579 u15 15),(R u120 Z2841 120),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u14 Z684 14),(R u37 Z1873 37),(R u120 Z3295 120),(R u14 Z684 14)⟩,⟨(R Z988 u81 81),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3696,(R Z988 u81 81)⟩,⟨(R u57 Z1245 57),(R Z2486 u108 108),Z4140,(R u57 Z1245 57)⟩⟩,⟨⟨(R u14 Z465 14),Z1606,(R u57 Z2928 57),(R u14 Z465 14)⟩,⟨(R u79 (R u76 Z808 76) 79),Z1957,Z3326,(R u79 (R u76 Z808 76) 79)⟩,⟨(R u21 Z1050 21),(R u101 Z2311 101),Z3871,(R u21 Z1050 21)⟩,⟨(R (R Z1338 u92 92) u122 122),Z2610,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1355,(R (R Z2619 u59 59) u179 179),(R u1 Z9 1)⟩,⟨(R u14 Z478 14),(R (R (R Z1628 u28 28) u64 64) u160 160),(R u121 Z2938 121),(R u14 Z478 14)⟩,⟨(R u76 Z821 76),(R u37 Z1971 37),Z3385,(R u76 Z821 76)⟩,⟨(R u21 Z1077 21),(R u14 Z2336 14),Z3903,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z70 65),(R u21 Z1461 21),Z2677,(R u65 Z70 65)⟩,⟨(R u76 Z541 76),(R (R Z1735 u33 33) u36 36),(R u121 Z3040 121),(R u76 Z541 76)⟩,⟨Z924,(R u120 (R u100 Z2054 100) 120),Z3506,Z924⟩,⟨(R u21 Z1142 21),(R Z2406 u15 15),Z4054,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1537,(R u120 Z2795 120),Z141⟩,⟨(R (R u76 Z613 76) u108 108),(R u100 Z1801 100),Z3227,(R (R u76 Z613 76) u108 108)⟩,⟨(R Z962 u17 17),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3644,(R Z962 u17 17)⟩,⟨(R Z1206 u56 56),(R u79 Z2428 79),Z4117,(R Z1206 u56 56)⟩⟩,⟨⟨Z406,(R u79 Z1585 79),(R u120 Z2895 120),Z406⟩,⟨(R (R u14 Z695 14) u142 142),(R u101 Z1895 101),(R u120 Z3308 120),(R (R u14 Z695 14) u142 142)⟩,⟨(R (R Z1014 u28 28) u148 148),(R Z2221 u108 108),Z3810,(R (R Z1014 u28 28) u148 148)⟩,⟨(R u121 Z1268 121),Z2541,Z4153,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2643,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z495,(R (R (R Z1632 u28 28) u64 64) u160 160),(R u121 Z2942 121),Z495⟩,⟨Z896,(R u101 Z2000 101),Z3428,Z896⟩,⟨(R u21 Z1085 21),Z2356,Z4017,(R u21 Z1085 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u85 Z1475 85),(R u100 Z2681 100),(R u1 Z92 1)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u100 Z1752 100),(R (R Z3100 u92 92) u122 122),(R u79 (R u76 Z545 76) 79)⟩,⟨(R Z930 u81 81),(R u57 Z2067 57),Z3524,(R Z930 u81 81)⟩,⟨(R u85 Z1157 85),(R u79 Z2412 79),Z4058,(R u85 Z1157 85)⟩⟩,⟨⟨(R u76 Z175 76),Z1554,Z2824,(R u76 Z175 76)⟩,⟨(R (R (R u76 Z617 76) u92 92) u108 108),(R Z1817 u97 97),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R (R u76 Z617 76) u92 92) u108 108)⟩,⟨Z970,(R (R Z2166 u108 108) u122 122),Z3661,Z970⟩,⟨Z1219,(R (R (R Z2458 u44 44) u64 64) u176 176),Z4125,Z1219⟩⟩,⟨⟨(R Z429 u137 137),(R u79 Z1591 79),(R u120 Z2909 120),(R Z429 u137 137)⟩,⟨(R u79 Z775 79),(R u37 Z1910 37),Z3318,(R u79 Z775 79)⟩,⟨Z1031,(R u37 Z2284 37),Z3823,Z1031⟩,⟨Z1288,(R (R Z2567 u58 58) u178 178),Z1288,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1390 u92 92),Z2647,(R u1 Z43 1)⟩,⟨Z505,(R Z1655 u92 92),(R u121 Z3026 121),Z505⟩,⟨Z901,(R (R Z2032 u36 36) u56 56),Z3488,Z901⟩,⟨(R u85 Z1108 85),Z2382,(R (R Z4032 u62 62) u126 126),(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1501,(R u100 Z2687 100),(R u65 Z116 65)⟩,⟨(R u79 Z551 79),Z1765,(R u57 Z3117 57),(R u79 Z551 79)⟩,⟨Z943,(R u121 Z2096 121),Z3560,Z943⟩,⟨(R u85 Z1171 85),Z2416,Z4069,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z1562,(R u120 Z2838 120),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u14 Z676 14),(R (R u100 Z1868 100) u108 108),Z3261,(R u14 Z676 14)⟩,⟨Z982,Z2188,Z3668,Z982⟩,⟨Z1235,(R Z2483 u108 108),Z4133,Z1235⟩⟩,⟨⟨(R u65 Z447 65),Z1597,(R u57 Z2924 57),(R u65 Z447 65)⟩,⟨(R u14 Z793 14),(R u101 Z1933 101),Z3322,(R u14 Z793 14)⟩,⟨(R Z1041 u92 92),(R Z2299 u173 173),Z3865,(R Z1041 u92 92)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),(R Z2593 u122 122),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1449 21),Z2662,(R u65 Z64 65)⟩,⟨Z532,Z1712,(R u121 Z3036 121),Z532⟩,⟨Z920,(R u120 Z2045 120),Z3498,Z920⟩,⟨(R u21 Z1130 21),Z2388,Z4041,(R u21 Z1130 21)⟩⟩,⟨⟨(R u65 Z127 65),(R u14 Z1512 14),(R u120 (R u100 Z2692 100) 120),(R u65 Z127 65)⟩,⟨Z558,(R u100 Z1796 100),(R u121 Z3144 121),Z558⟩,⟨Z954,Z2117,Z3635,Z954⟩,⟨Z1193,(R u79 Z2421 79),(R (R Z4077 u62 62) u126 126),Z1193⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z1580,Z2849,(R (R Z326 u5 5) u15 15)⟩,⟨(R u14 Z687 14),(R u37 Z1875 37),(R u120 Z3298 120),(R u14 Z687 14)⟩,⟨Z989,(R Z2217 u108 108),Z3752,Z989⟩,⟨(R u57 Z1248 57),Z2488,Z4141,(R u57 Z1248 57)⟩⟩,⟨⟨(R u14 Z466 14),Z1608,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),(R u14 Z466 14)⟩,⟨(R u79 (R u76 Z809 76) 79),(R u37 Z1959 37),Z3327,(R u79 (R u76 Z809 76) 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2320 101),Z3872,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1339 u122 122),Z2613,(R Z1339 u122 122),(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1358,Z2630,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z479,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u121 Z2939 121),Z479⟩,⟨(R u76 Z822 76),(R u37 Z1972 37),Z3424,(R u76 Z822 76)⟩,⟨(R u21 Z1078 21),Z2340,Z3907,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z71 65),(R u21 Z1462 21),(R u120 Z2678 120),(R u65 Z71 65)⟩,⟨(R u76 Z542 76),(R u100 Z1749 100),(R u121 Z3041 121),(R u76 Z542 76)⟩,⟨Z925,(R u120 (R u100 Z2056 100) 120),Z3517,Z925⟩,⟨(R u21 Z1144 21),(R Z2408 u15 15),Z4055,(R u21 Z1144 21)⟩⟩,⟨⟨Z147,(R (R Z1550 u78 78) u126 126),(R (R Z2804 u117 117) u126 126),Z147⟩,⟨(R (R (R u76 Z614 76) u92 92) u108 108),Z1808,(R (R (R Z3232 u59 59) u64 64) u191 191),(R (R (R u76 Z614 76) u92 92) u108 108)⟩,⟨Z967,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3645,Z967⟩,⟨Z1213,Z2435,(R (R Z4122 u62 62) u126 126),Z1213⟩⟩,⟨⟨(R u1 Z408 1),(R u79 Z1587 79),(R u120 Z2906 120),(R u1 Z408 1)⟩,⟨(R u79 Z771 79),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),(R u120 Z3310 120),(R u79 Z771 79)⟩,⟨(R (R Z1015 u28 28) u148 148),Z2222,Z3816,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u121 Z1271 121),Z2551,(R (R Z4165 u62 62) u126 126),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z1366 u28 28) u59 59) u155 155),Z2644,(R u1 Z37 1)⟩,⟨(R u76 Z499 76),Z1646,(R u121 Z2943 121),(R u76 Z499 76)⟩,⟨Z897,Z2011,Z3430,Z897⟩,⟨(R u85 Z1103 85),Z2366,Z4018,(R u85 Z1103 85)⟩⟩,⟨⟨(R u1 Z102 1),(R u85 Z1482 85),(R u120 Z2684 120),(R u1 Z102 1)⟩,⟨(R u76 Z546 76),(R u100 Z1753 100),(R (R (R Z3102 u92 92) u108 108) u122 122),(R u76 Z546 76)⟩,⟨(R Z932 u81 81),(R u57 Z2070 57),Z3525,(R Z932 u81 81)⟩,⟨(R u85 Z1166 85),Z2413,(R (R Z4063 u62 62) u126 126),(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),Z1557,(R (R Z2829 u53 53) u56 56),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z644 u5 5) u15 15),(R (R u100 Z1865 100) u108 108),Z3258,(R (R Z644 u5 5) u15 15)⟩,⟨Z971,(R (R Z2167 u108 108) u122 122),Z3663,Z971⟩,⟨(R u120 Z1221 120),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4126,(R u120 Z1221 120)⟩⟩,⟨⟨(R u65 Z434 65),Z1592,(R u120 Z2910 120),(R u65 Z434 65)⟩,⟨Z777,(R u37 Z1911 37),Z3319,Z777⟩,⟨(R Z1036 u92 92),(R u37 Z2287 37),Z3824,(R Z1036 u92 92)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R Z2588 u122 122),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1391 u92 92),Z2649,(R u1 Z44 1)⟩,⟨(R Z510 u78 78),Z1656,(R u121 Z3027 121),(R Z510 u78 78)⟩,⟨Z903,(R (R Z2034 u36 36) u56 56),Z3489,Z903⟩,⟨(R u85 Z1109 85),Z2383,Z4033,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z117 65),(R u14 Z1503 14),(R u100 Z2689 100),(R u65 Z117 65)⟩,⟨Z554,Z1782,(R u57 Z3118 57),Z554⟩,⟨Z944,(R u121 Z2100 121),Z3606,Z944⟩,⟨Z1182,(R u79 Z2417 79),Z4070,Z1182⟩⟩,⟨⟨(R u76 Z184 76),Z1566,(R u120 Z2839 120),(R u76 Z184 76)⟩,⟨(R u14 Z681 14),(R (R u100 Z1869 100) u108 108),Z3262,(R u14 Z681 14)⟩,⟨(R Z983 u81 81),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3670,(R Z983 u81 81)⟩,⟨(R u57 Z1239 57),(R Z2484 u108 108),Z4134,(R u57 Z1239 57)⟩⟩,⟨⟨Z455,(R u79 Z1598 79),(R u57 Z2925 57),Z455⟩,⟨Z797,(R u101 Z1934 101),Z3323,Z797⟩,⟨(R u21 Z1044 21),(R u101 Z2304 101),Z3866,(R u21 Z1044 21)⟩,⟨(R (R Z1336 u92 92) u122 122),Z2594,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u21 Z1452 21),(R u120 Z2674 120),(R u65 Z65 65)⟩,⟨(R (R Z533 u12 12) u15 15),Z1729,(R u121 Z3037 121),(R (R Z533 u12 12) u15 15)⟩,⟨Z921,(R u100 Z2048 100),Z3500,Z921⟩,⟨(R u21 Z1131 21),Z2390,Z4043,(R u21 Z1131 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u14 Z1514 14),(R (R (R Z2777 u53 53) u56 56) u62 62),(R u65 Z128 65)⟩,⟨(R u76 Z596 76),(R u100 Z1797 100),(R u121 Z3150 121),(R u76 Z596 76)⟩,⟨Z956,Z2135,Z3639,Z956⟩,⟨Z1194,(R u79 Z2424 79),Z4078,Z1194⟩⟩,⟨⟨(R Z349 u69 69),(R u79 Z1582 79),Z2850,(R Z349 u69 69)⟩,⟨(R u14 Z689 14),(R u37 Z1879 37),(R u120 Z3299 120),(R u14 Z689 14)⟩,⟨Z990,(R Z2218 u108 108),Z3756,Z990⟩,⟨(R u57 Z1251 57),(R u57 Z2490 57),(R (R Z4146 u62 62) u126 126),(R u57 Z1251 57)⟩⟩,⟨⟨Z469,Z1614,(R u121 Z2935 121),Z469⟩,⟨(R u79 (R u76 Z810 76) 79),(R u37 Z1961 37),Z3328,(R u79 (R u76 Z810 76) 79)⟩,⟨(R u85 Z1060 85),Z2329,Z3900,(R u85 Z1060 85)⟩,⟨(R (R Z1340 u92 92) u122 122),(R (R Z2615 u59 59) u179 179),(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
