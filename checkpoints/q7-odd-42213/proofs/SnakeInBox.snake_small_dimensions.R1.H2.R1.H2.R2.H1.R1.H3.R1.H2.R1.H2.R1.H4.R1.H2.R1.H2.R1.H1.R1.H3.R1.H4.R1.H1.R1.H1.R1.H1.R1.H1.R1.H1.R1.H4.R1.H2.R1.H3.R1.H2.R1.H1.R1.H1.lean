import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2755963 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1032227) (lf 155653) (lf 155653)) (lf 88255274414894044026257412) (lf 56630687948871) (lf 16712016041)) (node (node (lf 10268778629) (lf 14362173526) (lf 10268778629) (lf 10268778629)) (lf 1925295) (lf 1695823) (lf 137454121795762)) (node (lf 86321931657363) (lf 1482931) (lf 423386199232135190) (lf 3211559)) (node (lf 119859250946194) (lf 103915996946589) (lf 14967062742) (lf 3342703))) (node (node (node (lf 4630585349) (lf 13087703092) (lf 4630585349) (lf 4630585349)) (lf 10846892702916925472774) (lf 15637995717) (lf 16980484325)) (node (node (lf 918828891648401540) (lf 16643981419) (lf 918828891648401540) (lf 918828891648401540)) (lf 15906218149) (lf 16040845519) (lf 141304224768189)) (node (lf 6641530511650192507012) (lf 99517749035156) (lf 136903762026649) (lf 3277107)) (node (lf 8117414157133615890572) (lf 1581121) (lf 55531981545509) (lf 15771762704))) (node (node (node (lf 1543577607) (lf 12885778496) (lf 1543577607) (lf 1543577607)) (lf 26940786663433) (lf 1044953874766020744) (lf 16040911023)) (node (lf 7674638256168252850312) (lf 11745419407) (lf 5704933395) (lf 17249050817)) (node (lf 14429642899) (lf 8254906427) (lf 9224371956933029675162) (lf 3227975)) (node (lf 532513) (lf 141300197728417) (lf 61029942616135) (lf 15771828248))) (node (node (node (lf 1122313) (lf 16643981379) (lf 1122313) (lf 1122313)) (lf 1044931881915957384) (lf 1925339) (lf 1153052362329948336)) (node (lf 29138736029715) (lf 106114751783081) (lf 46734747664404) (lf 3195149)) (node (lf 119307817394327) (lf 33538661785629) (lf 995415378645057692) (lf 3244381)) (node (lf 105563922038928) (lf 1859779) (lf 66527500738601) (lf 136349911810076)))) (node (node (node (node (lf 286739) (lf 13087604776) (lf 286739) (lf 286739)) (lf 99517145063557) (lf 14430101703) (lf 893035)) (node (node (lf 11342585993) (lf 14362329174) (lf 11342585993) (lf 11342585993)) (lf 3288703013) (lf 5436465167) (lf 17181909208)) (node (lf 117108525670547) (lf 1466515) (lf 999917878962176150) (lf 3162411)) (node (lf 51131384602653) (lf 9298023808194401632412) (lf 6376103969) (lf 3277179))) (node (node (node (lf 4630814725) (lf 126455917625396) (lf 4630814725) (lf 4630814725)) (lf 127005338443943) (lf 15638143175) (lf 16980484269)) (node (node (lf 95667176464518) (lf 1032299) (lf 95667176464518) (lf 95667176464518)) (lf 3288719399) (lf 5436465169) (lf 139104127525053)) (node (lf 1677910035) (lf 12819161239) (lf 6376104027) (lf 3244349)) (node (lf 423372451980984334) (lf 35738221944865) (lf 486445941139456036) (lf 85772107743256))) (node (node (node (lf 2617434119) (lf 12885934144) (lf 2617434119) (lf 2617434119)) (lf 468396903785332744) (lf 745549) (lf 17248936173)) (node (lf 5570207763) (lf 16040452239) (lf 14430150867) (lf 3187075)) (node (lf 18143619768341) (lf 12685107379) (lf 51133398294557) (lf 3195211)) (node (lf 2214830097) (lf 1153027620231151776) (lf 468430992672604198) (lf 10469269532))) (node (node (node (lf 22541666164741) (lf 1032259) (lf 22541666164741) (lf 22541666164741)) (lf 483373) (lf 6241787981) (lf 1007699)) (node (lf 29139004497941) (lf 106114751766697) (lf 990910679573217476) (lf 3178773)) (node (lf 972865490711134356) (lf 106115557187765) (lf 8523604059) (lf 3318163)) (node (lf 811043) (lf 55531042021381) (lf 16712016103) (lf 12080021539)))) (node (node (node (node (lf 1597573) (lf 126455112319016) (lf 1597573) (lf 1597573)) (lf 125906229436549) (lf 14430036103) (lf 1941739)) (node (node (lf 24740957921293) (lf 136354743648356) (lf 24740957921293) (lf 24740957921293)) (lf 7315234853) (lf 7449862223) (lf 8523833435)) (node (lf 117108525703317) (lf 32988906012708) (lf 14564384981) (lf 3309867)) (node (lf 3394471143134332092428) (lf 4362592303) (lf 6308888608) (lf 85771570872336))) (node (node (node (lf 10000375941) (lf 16912908340) (lf 10000375941) (lf 10000375941)) (lf 11745419399) (lf 14027366537) (lf 9298226494919463764140)) (node (node (lf 1187857) (lf 2064510) (lf 1187857) (lf 1187857)) (lf 4228243495) (lf 14027448465) (lf 1139548160517701820)) (node (lf 47830433718279) (lf 12752044182) (lf 4501428942933745877018) (lf 3350935)) (node (lf 2214830097) (lf 35738289045536) (lf 128108474179749) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 14362894422) (lf 11208302727) (lf 11208302727)) (lf 92919941079177) (lf 1695949) (lf 17248919785)) (node (lf 10403094675) (lf 26941189333009) (lf 14430134419) (lf 3260675)) (node (lf 144128933447761928) (lf 16845889723) (lf 12839352759550854397980) (lf 3342667)) (node (lf 4362346521) (lf 1597507) (lf 1071984270166999206) (lf 10469531676))) (node (node (node (lf 84122371432583) (lf 126458065109076) (lf 84122371432583) (lf 84122371432583)) (lf 876591) (lf 7315628109) (lf 679987)) (node (lf 46732801155093) (lf 12953460905) (lf 990910679573102740) (lf 3326229)) (node (lf 1269787) (lf 139100906021045) (lf 778327) (lf 3195245)) (node (lf 29139809902597) (lf 15369609413) (lf 136904835915945) (lf 14227767331)))) (node (node (node (node (lf 106662426886276) (lf 16912810024) (lf 106662426886276) (lf 106662426886276)) (lf 1026919682631049348) (lf 127008023044231) (lf 1941613)) (node (node (lf 95117487743109) (lf 15772467302) (lf 95117487743109) (lf 95117487743109)) (lf 12685025453) (lf 16040730831) (lf 16980599003)) (node (lf 99516339626117) (lf 32988905898004) (lf 14564384921) (lf 3244337)) (node (lf 121508719763613) (lf 8523341871) (lf 106993846205060452603936802) (lf 9664225296))) (node (node (node (lf 13221666949) (lf 116561118134336) (lf 13221666949) (lf 13221666949)) (lf 1035923583082487942) (lf 1044953874766020804) (lf 69826438094895)) (node (lf 2951695242168969035784) (lf 7449468943) (lf 1712273) (lf 69827176415294)) (node (lf 118207768879251) (lf 4094124083) (lf 14832853147) (lf 3260741)) (node (lf 4362346521) (lf 106115691323553) (lf 1044961022799544484) (lf 117657945423896))) (node (node (node (lf 11208417415) (lf 15436636262) (lf 11208417415) (lf 11208417415)) (lf 792726454291169416) (lf 1695939) (lf 17248690353)) (node (lf 14161207443) (lf 35737416605713) (lf 51132995624981) (lf 3178761)) (node (lf 17593863929864) (lf 35738222026781) (lf 139103053717709) (lf 3293521)) (node (lf 106113677893777) (lf 811075) (lf 1908841) (lf 125354795368476))) (node (node (node (lf 11342520455) (lf 16913170516) (lf 11342520455) (lf 11342520455)) (lf 1433773) (lf 15906513101) (lf 2056371)) (node (lf 46732801122309) (lf 1466419) (lf 51682885648454) (lf 3178789)) (node (lf 120407060603027) (lf 139101174472885) (lf 69825364451415) (lf 3211631)) (node (lf 55528357404677) (lf 125908377247941) (lf 15638241449) (lf 876579))))) (node (node (node (node (node (lf 286725) (lf 98967321215016) (lf 286725) (lf 286725)) (lf 99517413531813) (lf 56630687883271) (lf 1908905)) (node (node (lf 11342520453) (lf 15772336214) (lf 11342520453) (lf 11342520453)) (lf 1925307) (lf 5436465223) (lf 2039929)) (node (lf 99516071190675) (lf 12550840499) (lf 122610110881991) (lf 3227943)) (node (lf 1286173) (lf 139100905971885) (lf 14967062734) (lf 3252619))) (node (node (node (lf 1409392645) (lf 116560312827956) (lf 1409392645) (lf 1409392645)) (lf 10847144907794593103878) (lf 13356277897) (lf 15906676941)) (node (node (lf 1171471) (lf 16644923512) (lf 1171471) (lf 1171471)) (lf 15906349229) (lf 16040714383) (lf 139105067180253)) (node (lf 7822122132367603810436) (lf 846776247694688404) (lf 16711884953) (lf 3309875)) (node (lf 4228128791) (lf 35738356260913) (lf 57731139018789) (lf 136349106503696))) (node (node (node (lf 2617319431) (lf 15772155968) (lf 2617319431) (lf 2617319431)) (lf 26940786647049) (lf 1044953874766004360) (lf 16040714415)) (node (lf 7674638256168252833928) (lf 16040452263) (lf 6107619411) (lf 17249018049)) (node (lf 14429642887) (lf 3959840795) (lf 1810525) (lf 3293511)) (node (lf 18143888220177) (lf 141300197630113) (lf 61029808136231) (lf 136349643374616))) (node (node (node (lf 13745036271623) (lf 16644595832) (lf 13745036271623) (lf 13745036271623)) (lf 1044931881915941000) (lf 1053962173398220994) (lf 1153052362061512880)) (node (lf 46730922074131) (lf 11879702697) (lf 50583239688212) (lf 3326221)) (node (lf 88520954912905) (lf 11658630518499585720364) (lf 1135028616763637916) (lf 3277149)) (node (lf 303139) (lf 1613893) (lf 15638257893) (lf 16912711708)))) (node (node (node (node (lf 9518817198302440767492) (lf 116559507521576) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125906229469349) (lf 15503843527) (lf 909419)) (node (node (lf 11342651529) (lf 126459138850916) (lf 11342651529) (lf 11342651529)) (lf 4094042157) (lf 6375989319) (lf 16712007896)) (node (lf 117110136283283) (lf 1482805) (lf 972895731106496662) (lf 3195179)) (node (lf 51129237020685) (lf 1564735) (lf 6308986960) (lf 3309947))) (node (node (node (lf 10000343173) (lf 12080472116) (lf 10000343173) (lf 10000343173)) (lf 11342766215) (lf 14564253833) (lf 15906480301)) (node (node (lf 113259362508934) (lf 1925246) (lf 113259362508934) (lf 113259362508934)) (lf 4228259887) (lf 5436448785) (lf 1153060609606910172)) (node (lf 47830433718291) (lf 12752142502) (lf 6241869907) (lf 3277117)) (node (lf 423372451980951566) (lf 35738289143856) (lf 468429893160960036) (lf 10200834072))) (node (node (node (lf 4764917767) (lf 14227767363) (lf 4764917767) (lf 4764917767)) (lf 468400752277372936) (lf 745551) (lf 16040960177)) (node (lf 3422740499) (lf 8781505959783715618958) (lf 14698586323) (lf 3195139)) (node (lf 13745439023113) (lf 12685107355) (lf 6241820749) (lf 3244363)) (node (lf 4362346525) (lf 9445602264933595480224) (lf 128108608413863) (lf 92369446043676))) (node (node (node (lf 22541666230281) (lf 1597566) (lf 22541666230281) (lf 22541666230281)) (lf 876589) (lf 7315529805) (lf 1007667)) (node (lf 46731190542357) (lf 11879686313) (lf 990910679573217428) (lf 3195157)) (node (lf 972861642219094152) (lf 106115557187741) (lf 778331) (lf 3162467)) (node (lf 1351717) (lf 11953868503918561476612) (lf 1908967) (lf 12885426211)))) (node (node (node (node (lf 1204359) (lf 11275165736) (lf 1204359) (lf 1204359)) (lf 810742502202318980) (lf 15503777927) (lf 1958123)) (node (node (lf 9887797121270329483268) (lf 16913301604) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 7315365933) (lf 6375989263) (lf 8523833403)) (node (lf 99516071190661) (lf 32988906012692) (lf 136903762043093) (lf 3326251)) (node (lf 121506840682651) (lf 69823350956079) (lf 6174670880) (lf 9663963152))) (node (node (node (lf 11074117765) (lf 12080627764) (lf 11074117765) (lf 11074117765)) (lf 15503581351) (lf 15638143173) (lf 1957999)) (node (lf 44533509398543) (lf 3154436111) (lf 14027448465) (lf 1153060608667254972)) (node (lf 5838659603) (lf 104465551376534) (lf 14967087323) (lf 3178821)) (node (lf 4362346525) (lf 35738154827808) (lf 130307497435301) (lf 10201096216))) (node (node (node (lf 13355786375) (lf 15301640259) (lf 13355786375) (lf 13355786375)) (lf 128104447402149) (lf 1679555) (lf 17248919761)) (node (lf 12013707411) (lf 35737416622097) (lf 14698569875) (lf 3293443)) (node (lf 17593863946260) (lf 9224227824150620029082) (lf 139103053766869) (lf 3178833)) (node (lf 4362346513) (lf 565315) (lf 1044962122311188646) (lf 13087506460))) (node (node (node (lf 9731907719) (lf 14227955796) (lf 9731907719) (lf 9731907719)) (lf 483363) (lf 6241755149) (lf 67076786634802)) (node (lf 29139004465157) (lf 11879653521) (lf 1761367) (lf 3244315)) (node (lf 6107144219) (lf 139100906021021) (lf 8523604047) (lf 3309933)) (node (lf 55528894308389) (lf 15369674949) (lf 15638257833) (lf 14362001443)))) (node (node (node (node (lf 1089541) (lf 11275321384) (lf 1089541) (lf 1089541)) (lf 1368103) (lf 8486466157489704943750) (lf 1639370194860933196)) (node (node (lf 112709673787525) (lf 136354877866086) (lf 112709673787525) (lf 112709673787525)) (lf 15906250925) (lf 14966972615) (lf 16980598971)) (node (lf 117108525670533) (lf 103915996881045) (lf 136903762043033) (lf 3326257)) (node (lf 8117288054694580748428) (lf 12953575611) (lf 15504023779) (lf 13087408144))) (node (node (node (lf 13221798021) (lf 117660629778496) (lf 13221798021) (lf 13221798021)) (lf 1384489) (lf 972891882010476680) (lf 13503516619794991923246)) (node (lf 6493974569610265067656) (lf 11879702695) (lf 1728595) (lf 69826371108926)) (node (lf 10268893319) (lf 4094124059) (lf 14967070931) (lf 3293509)) (node (lf 270361) (lf 141300197744817) (lf 1062975421309026468) (lf 125354526933016))) (node (node (node (lf 13355901063) (lf 1925187) (lf 13355901063) (lf 13355901063)) (lf 1044931881915957412) (lf 1794255) (lf 1153052362330144976)) (node (lf 7748434236364146507923) (lf 35737416572945) (lf 51132995510293) (lf 3211529)) (node (lf 88520954929301) (lf 35738221977645) (lf 121510330736797) (lf 3342673)) (node (lf 106113677861009) (lf 1614019) (lf 66527500755045) (lf 126454307012636))) (node (node (node (lf 84122371432581) (lf 14228111444) (lf 84122371432581) (lf 84122371432581)) (lf 1532077) (lf 14832738501) (lf 1859795)) (node (lf 83417800140907063963435012) (lf 3959857203) (lf 51682885648406) (lf 3227941)) (node (lf 120409073885339) (lf 106115557073053) (lf 6376087639) (lf 3244399)) (node (lf 55528894275589) (lf 125908377182341) (lf 16712016101) (lf 1925155))))) (node (node (node (node (node (lf 155655) (lf 105564391079976) (lf 155655) (lf 155655)) (lf 95119098552453) (lf 12027664488512300269574) (lf 16712016041)) (node (node (lf 92919001391241) (lf 136353804124246) (lf 92919001391241) (lf 92919001391241)) (lf 128655344124076) (lf 6376005711) (lf 140754200363224)) (node (lf 117108257235091) (lf 12148170899) (lf 122610110881943) (lf 3309863)) (node (lf 33537319477269) (lf 139100905971869) (lf 14967029966) (lf 3187075))) (node (node (node (lf 2483200005) (lf 117659824472116) (lf 2483200005) (lf 2483200005)) (lf 11745435815) (lf 15638077639) (lf 15906676909)) (node (node (lf 1140973575) (lf 2064491) (lf 1140973575) (lf 1140973575)) (lf 8707709976289488437388) (lf 8781650092566125265038) (lf 139105067180221)) (node (lf 7822230220957683957892) (lf 103366241058964) (lf 1117012018962530456) (lf 3178813)) (node (lf 6375858199) (lf 35738356260897) (lf 59930162274341) (lf 16912613392))) (node (node (node (lf 4764803079) (lf 136352327729216) (lf 4764803079) (lf 4764803079)) (lf 57727649128457) (lf 647245) (lf 131407143362735)) (node (lf 1543675923) (lf 12819226767) (lf 5839151123) (lf 141304157634752)) (node (lf 963853893275631750) (lf 8254873627) (lf 6241869909) (lf 3342663)) (node (lf 35736342732825) (lf 869299194305052832) (lf 495453140528414790) (lf 16912678936))) (node (node (node (lf 22541666164743) (lf 2064451) (lf 22541666164743) (lf 22541666164743)) (lf 385069) (lf 1679437) (lf 1153051262549885104)) (node (lf 46732801122323) (lf 12953460911) (lf 121510599237781) (lf 3211535)) (node (lf 720660063086346376) (lf 11658630518499585654812) (lf 1826911) (lf 3293533)) (node (lf 319523) (lf 55531042086981) (lf 15638257893) (lf 10470015004)))) (node (node (node (node (lf 1106053) (lf 117659019165736) (lf 1106053) (lf 1106053)) (lf 125905424130181) (lf 13893165191) (lf 876643)) (node (node (lf 6198790635083801870468) (lf 15301697636) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7315267629) (lf 7449731143) (lf 140754200363224)) (node (lf 86321931657349) (lf 33538661834789) (lf 999917878962077846) (lf 3244331)) (node (lf 51131384569877) (lf 4362592315) (lf 51683221176352) (lf 3342715))) (node (node (node (lf 11074084997) (lf 15772057652) (lf 11074084997) (lf 11074084997)) (lf 15503532199) (lf 15637995657) (lf 139104127590605)) (node (node (lf 113261375783055) (lf 16913465464) (lf 113261375783055) (lf 113261375783055)) (lf 3288719375) (lf 1513254010252525584) (lf 1153060609606910140)) (node (lf 1677910023) (lf 12752142486) (lf 8255152219) (lf 3309885)) (node (lf 1318945) (lf 35738289143840) (lf 486445941139210276) (lf 92369177608216))) (node (node (node (lf 4765048839) (lf 14228676692) (lf 4765048839) (lf 4765048839)) (lf 468400752277356552) (lf 876623) (lf 17248936113)) (node (lf 5570224147) (lf 1450033) (lf 14295916691) (lf 3227907)) (node (lf 18143619768329) (lf 16845873339) (lf 6241820701) (lf 3260747)) (node (lf 35736342700049) (lf 1153027620231053472) (lf 131407143526599) (lf 98966515908636))) (node (node (node (lf 9739988966106397196292) (lf 117661971955796) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 385059) (lf 6241755205) (lf 811091)) (node (lf 29138736029701) (lf 12953460909) (lf 972894631594852500) (lf 3227925)) (node (lf 972865490711134344) (lf 139101174472891) (lf 6376054863) (lf 3309923)) (node (lf 29140078370853) (lf 11953940561512599404548) (lf 15638257833) (lf 548899)))) (node (node (node (node (lf 1597575) (lf 15771959336) (lf 1597575) (lf 1597575)) (lf 1026915284316102788) (lf 127008023109831) (lf 1925347)) (node (node (lf 9887797121271134789636) (lf 15301853284) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 3984766962290204639244) (lf 14027448519) (lf 8255135803)) (node (lf 117108257235077) (lf 29140413874196) (lf 119311441764505) (lf 3178801)) (node (lf 121506840682645) (lf 8523358271) (lf 1859683) (lf 98965710602256))) (node (node (node (lf 13221601413) (lf 12885450816) (lf 13221601413) (lf 13221601413)) (lf 127005338427527) (lf 14564237449) (lf 69826438291535)) (node (lf 2951623176328392572936) (lf 7449468967) (lf 1712333) (lf 69827176546398)) (node (lf 5838659591) (lf 1531963) (lf 14832853203) (lf 3195205)) (node (lf 270365) (lf 106115691421873) (lf 1062977070778040516) (lf 13087473688))) (node (node (node (lf 10134610055) (lf 15302418532) (lf 10134610055) (lf 10134610055)) (lf 97318121808009) (lf 1794253) (lf 17248919729)) (node (lf 14161191059) (lf 35737416605737) (lf 1744981) (lf 3326211)) (node (lf 13745371906056) (lf 1548349) (lf 121510733455517) (lf 3211601)) (node (lf 88521223381137) (lf 581699) (lf 1071984270166769830) (lf 116558702215196))) (node (node (node (lf 92919001325703) (lf 15772319828) (lf 92919001325703) (lf 92919001325703)) (lf 876603) (lf 14027432133) (lf 2056419)) (node (lf 46731190509573) (lf 12953460881) (lf 52232641470535) (lf 3277083)) (node (lf 10404369013426366930962) (lf 106115557138605) (lf 778319) (lf 3342701)) (node (lf 55528088969221) (lf 14295801989) (lf 16712016101) (lf 15301640227)))) (node (node (node (node (lf 1409359877) (lf 105565196386356) (lf 1409359877) (lf 1409359877)) (lf 56628003282983) (lf 14027382981) (lf 1639370194860736556)) (node (node (lf 112710479126669) (lf 16913317990) (lf 112710479126669) (lf 112710479126669)) (lf 12684992677) (lf 16040714439) (lf 16846119099)) (node (lf 117110136348821) (lf 103366241173668) (lf 16711885013) (lf 3195187)) (node (lf 8117414157133615939732) (lf 12953575599) (lf 1053968771944571074) (lf 117657408552976))) (node (node (node (lf 7231862348606289805445) (lf 125357211287616) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 26940786663461) (lf 1044949476048404616) (lf 13503584176538449985582)) (node (lf 7674566190327676371080) (lf 12819243183) (lf 5839167571) (lf 17249050873)) (node (lf 118207768879239) (lf 8254890043) (lf 16846151899) (lf 3342661)) (node (lf 4362346513) (lf 141300197744801) (lf 1062977070777794724) (lf 126454038577176))) (node (node (node (lf 13356032135) (lf 1597547) (lf 13356032135) (lf 13356032135)) (lf 8560081976655523119240) (lf 1925327) (lf 1153052362330144944)) (node (lf 1220629) (lf 11215841098488869093392) (lf 50583239802948) (lf 3293449)) (node (lf 119307280507029) (lf 35738221977629) (lf 139103053717661) (lf 3162451)) (node (lf 88521156264080) (lf 1630403) (lf 57731273498665) (lf 10469859356))) (node (node (node (lf 9731907717) (lf 125358687682646) (lf 9731907717) (lf 9731907717)) (lf 1925293) (lf 15906480325) (lf 1859763)) (node (lf 83418980732527781374738436) (lf 3557187603) (lf 47834259308566) (lf 3309861)) (node (lf 119857237680274) (lf 139101174472877) (lf 69825364418639) (lf 3285391)) (node (lf 88253503491431971867082756) (lf 8412670172895966150788) (lf 15638241449) (lf 16643981347))))) (node (node (node (node (node (lf 286727) (lf 11274838056) (lf 286727) (lf 286727)) (lf 125905692598437) (lf 12027736546106338197510) (lf 1925227)) (node (node (lf 10268844169) (lf 16913186902) (lf 10268844169) (lf 10268844169)) (lf 1417261) (lf 7449747535) (lf 17181909224)) (node (lf 99516339626131) (lf 1532083) (lf 999917878962176198) (lf 3326247)) (node (lf 51129505521685) (lf 139100905906333) (lf 6376104017) (lf 3219847))) (node (node (node (lf 4630683653) (lf 125356405981236) (lf 4630683653) (lf 4630683653)) (lf 96218610196615) (lf 14027382921) (lf 16980484301)) (node (node (lf 9961593105863934074886) (lf 2064619) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1433647) (lf 1712209) (lf 141304224653501)) (node (lf 1237015) (lf 12819259559) (lf 1794139) (lf 3195197)) (node (lf 423355958903881742) (lf 35738356162593) (lf 486445941139456068) (lf 9664708624))) (node (node (node (lf 2617368583) (lf 16913006656) (lf 2617368583) (lf 2617368583)) (lf 468400752277372964) (lf 630851) (lf 1076488969238724782)) (node (lf 3422724115) (lf 16040583343) (lf 102157552558725185994768402) (lf 3162371)) (node (lf 1253401) (lf 12819341499) (lf 6241869853) (lf 3162443)) (node (lf 2214830105) (lf 1153027620231151792) (lf 495453140528414758) (lf 10201579544))) (node (node (node (lf 13745036271621) (lf 2064579) (lf 13745036271621) (lf 13745036271621)) (lf 368675) (lf 5436448837) (lf 1007715)) (node (lf 15944596496389) (lf 11879702673) (lf 121510330671253) (lf 3293455)) (node (lf 7969714099905612644488) (lf 11658617006051033448476) (lf 6376087639) (lf 3342685)) (node (lf 417827) (lf 46734412128261) (lf 128108608659625) (lf 11274616867)))) (node (node (node (node (lf 1204357) (lf 125355600674856) (lf 1204357) (lf 1204357)) (lf 125906229502117) (lf 15503909063) (lf 1007723)) (node (node (lf 1155085) (lf 15772450916) (lf 1155085) (lf 1155085)) (lf 4094009381) (lf 5302181903) (lf 2056315)) (node (lf 99516339658901) (lf 29140480991253) (lf 999917328870719638) (lf 3260715)) (node (lf 3394471143134332141580) (lf 69823350956091) (lf 6308986912) (lf 83572547584016))) (node (node (node (lf 13221568645) (lf 136351522422836) (lf 13221568645) (lf 13221568645)) (lf 127004935774343) (lf 14564335813) (lf 139104127590573)) (node (node (lf 113261375774854) (lf 16644030584) (lf 113261375774854) (lf 113261375774854)) (lf 7449485359) (lf 1712335) (lf 1153060609606779068)) (node (lf 5838675991) (lf 11946737814) (lf 6241869851) (lf 3326269)) (node (lf 2214830105) (lf 292768064666468384) (lf 130307497681061) (lf 98966247473176))) (node (node (node (lf 10134560903) (lf 14362001475) (lf 10134560903) (lf 10134560903)) (lf 97318121824421) (lf 12175328519692063703106) (lf 16040730801)) (node (lf 10134659219) (lf 35737416622121) (lf 14698602707) (lf 3252619)) (node (lf 18143619751945) (lf 12819325083) (lf 6241755165) (lf 3293515)) (node (lf 2214797329) (lf 1153027620096835744) (lf 1071984270166999238) (lf 105563585773596))) (node (node (node (lf 9740061023700435124228) (lf 125358553464916) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 483375) (lf 7315497029) (lf 811059)) (node (lf 46730922074117) (lf 11879686289) (lf 990909030104334484) (lf 3277077)) (node (lf 972865490711117960) (lf 103916399665309) (lf 8523604055) (lf 3178861)) (node (lf 55528357437477) (lf 14295867589) (lf 16712016103) (lf 1597475)))) (node (node (node (node (lf 1597587) (lf 136350717116456) (lf 1597587) (lf 1597587)) (lf 1026919682362613892) (lf 127007486173319) (lf 2056427)) (node (node (lf 86321394720901) (lf 15435915366) (lf 86321394720901) (lf 86321394720901)) (lf 11879686309) (lf 14966989007) (lf 13946306040904549089338)) (node (lf 117110136316053) (lf 270245118056103956) (lf 16711885015) (lf 3211569)) (node (lf 121506840682637) (lf 8523341883) (lf 6913040483) (lf 105562780467216))) (node (node (node (lf 11074183301) (lf 13087801408) (lf 11074183301) (lf 11074183301)) (lf 15503515783) (lf 15638143185) (lf 69826438291503)) (node (lf 2951695242168969052168) (lf 7449600047) (lf 14027432081) (lf 69827176546366)) (node (lf 10268893331) (lf 4228358203) (lf 16846135515) (lf 3227973)) (node (lf 2214797329) (lf 106115691421857) (lf 1062977070778040484) (lf 116558433779736))) (node (node (node (lf 11208351879) (lf 15435874371) (lf 11208351879) (lf 11208351879)) (lf 128104447385737) (lf 1925325) (lf 15906513073)) (node (lf 10403111059) (lf 26941055115281) (lf 51132995625029) (lf 3350935)) (node (lf 17593863946248) (lf 35738222026805) (lf 139103053766813) (lf 3244369)) (node (lf 106113677893785) (lf 680003) (lf 1071983720075411622) (lf 117658213859356))) (node (node (node (lf 10268778631) (lf 136353669906516) (lf 10268778631) (lf 10268778631)) (lf 10994736881380318609442) (lf 14832771277) (lf 2056403)) (node (lf 46732801187861) (lf 7084346957107568115856) (lf 52232641372183) (lf 3326235)) (node (lf 102814874558611) (lf 106115557138589) (lf 1040479) (lf 3162479)) (node (lf 55528894341157) (lf 15369543813) (lf 1908965) (lf 15435874339)))) (node (node (node (node (lf 2483101701) (lf 12080144436) (lf 2483101701) (lf 2483101701)) (lf 56627600613383) (lf 14564253893) (lf 13429720636300764741676)) (node (node (lf 918820095555379332) (lf 15436071014) (lf 918820095555379332) (lf 918820095555379332)) (lf 11611185293) (lf 13893165199) (lf 141304224768237)) (node (lf 117110136283269) (lf 103366241173652) (lf 14564368537) (lf 3227955)) (node (lf 8117414155484147122316) (lf 105565935583406) (lf 1876069) (lf 125353990062096))) (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 22542605918217) (lf 1044953874094915720) (lf 16040911055)) (node (lf 7674638247921714299016) (lf 12819226791) (lf 6107603027) (lf 141304224751809)) (node (lf 14429659287) (lf 4228341811) (lf 14967070875) (lf 3211591)) (node (lf 270353) (lf 106115557105825) (lf 1892455) (lf 10201423896))) (node (node (node (lf 7305658333200028598407) (lf 1925315) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1044928033423917192) (lf 1794243) (lf 1071986469257216176)) (node (lf 15944596496403) (lf 11215908654132681342992) (lf 50583239802900) (lf 3326217)) (node (lf 88520954929289) (lf 35738221912093) (lf 139103053652125) (lf 3178845)) (node (lf 105563922071696) (lf 1728707) (lf 66527500754985) (lf 15771861020))) (node (node (node (lf 92919001325701) (lf 126458199326806) (lf 92919001325701) (lf 92919001325701)) (lf 1532079) (lf 8707854109071898083468) (lf 1728691)) (node (lf 83418980840616371454885892) (lf 11289668610479358230546) (lf 51682885550102) (lf 3162407)) (node (lf 119859250954395) (lf 139101174472861) (lf 8523604055) (lf 3309935)) (node (lf 88255274378863047984037892) (lf 1630279) (lf 2040041) (lf 2064419))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13e234bc60f0d2d 0x1f82459c4010ada 0xd541ae86b10aba 0x22de0788152916b) (w 0xc9245cc3010659 0x13ea45dc1190412 0x19a435c48bd897a 0x23062f9843c917f)) (q (w 0xc4a461c57109fd 0xddc18f48c581e2 0x23261618332918f 0x602465c67d0ba1) (w 0x66e0cd81a10696 0x13aa466c67109f5 0x12f426f48cf8cee 0x234e1fa84ec91a3))) (q (q (w 0x4bc46148d5823e 0x20c431088269187 0x21e4310886e91af 0x236e2cb85c491b3) (w 0x2376422851d1071 0x237e291851f10ed 0x237c3e1851d0f6d 0x238e08b84ea91c3)) (q (w 0x1a32472c4bd09f1 0x17f441e48e78bfe 0x18842da48e9900a 0x23b628f883891d7) (w 0x142a477c5fd0b69 0x19a435a48f1881e 0x23d61f784e891e7 0x80c105888f0509)))) (q (q (q (w 0x23e6208850c91ef 0xa1247dc2030509 0xfbc27848fd85d2 0x240617883ce91ff) (w 0x240e40581171005 0x2416417811710ed 0x21ea483c6210d65 0x1d3a484c833022e)) (q (w 0x9dc22787110ed2 0x2436115832e9217 0x42c487c305063d 0x244e302868a9223) (w 0x6248ac2f1078d 0xe2c19649178822 0x246e1bc86ae9233 0x1c4a48ec3550d5d))) (q (q (w 0x13aa389c2770dae 0x8ac198491f8992 0x248e184832c9243 0x16aa492c22b00bd) (w 0xe1435749278cde 0x24ae34d82849253 0xc7a496c55d09d5 0x11d4220492f8602)) (q (w 0xa5c1424931887e 0x218e43180189267 0x24d62af86270d65 0x24de28c85231109) (w 0x6249cc56f0b21 0xe1418f493b8612 0xcc249fc11d127b 0xf7448b4941844a))))) (q (q (q (q (w 0x250e1788262922f 0x13824a2c6190d65 0x1a4435c4947897a 0x252e33f832e9293) (w 0x19724a6c6990a81 0x19c4270494f8c42 0x1c46388827692a3 0x254e2f9822f04c1)) (q (w 0xcba4aac49d0c8d 0x24ee11684131276 0x5e626981790a81 0x1506174820304c5) (w 0x255e31482eb0cc9 0x5ba4acc8bf09f5 0x24f24adc1d7021e 0x4dc00c493d8602))) (q (q (w 0xbc4130495d8276 0x25724b0c60312bf 0xdfc1e7495d90d6 0x14dc340496383ae) (w 0x23fe2ad88fe92cb 0x110a4b3c08702cd 0x5b24b4c4a700c2 0x4340b7496b810e)) (q (w 0x25be1f985b892db 0x1a2a4b8c4b50885 0x19c418949738a3a 0x25de2b884f892eb) (w 0xec24bcc1c10b1d 0x25f60e0897b872a 0x1c344bfc7830d99 0xe0c14249818016)))) (q (q (q (w 0x25fc3a5498386e2 0x1f124bfc44f0016 0x23ec19049858d7a 0x261e3c1874a91f7) (w 0x13e24c4c3010641 0x263625e898b8ade 0xa12316c62d0b69 0x16aa4c7c373070e)) (q (w 0x15dc2c8499183e6 0x1b5636b86d49327 0x169a36bc30501b5 0x243a4cac4dd0cda) (w 0x1a3c35c490f820e 0x7cc12349978716 0x266e18382849333 0x1a024cec1191279))) (q (q (w 0x3dc26f499f8d32 0xffc4c549a18a9a 0x7ac18a49a3897a 0x269e1cd83c8934b) (w 0x26162e589850d0d 0x55a4d4c1d10b1d 0xeca4d5c1bb025e 0x3ac3e649ad859a)) (q (w 0x26c62538592935f 0x1b3636786cd0015 0xf1a367c67109bd 0xc524d9c2bf0576) (w 0x6ec0ac46cf8d9e 0x198c23c8630936b 0x15dc2c746318cba 0x26e60358156936f)))))) (q (q (q (q (q (w 0x54a4ddc7130f01 0x266c19649bd824e 0x374271499b8466 0x2706180831c937f) (w 0xc1c4e1c3510d01 0x271611982851336 0xa124e3c3011059 0x260413b49c98452)) (q (w 0x272e10789c09303 0x169a386c70d04ed 0x1d2c22749cd8cce 0x273e1b482848e97) (w 0xdbe1c0836f0509 0x23ea1c0c8430f9e 0x23ee30b8679069a 0x5624e8c6bd1161))) (q (q (w 0x18842db49d380c2 0x275e01b831e93ab 0xc524ecc29d063d 0x3c44d749db81e2) (w 0x18be31785b6935f 0x1a1a4eec3e309c1 0x71c3e749df8d7a 0x19ac35c49e183a2)) (q (w 0x1b24363800a93c7 0x1b262a688d08d8f 0x230a4f2c12f02a5 0x103c443898507fe) (w 0x279e2a6858e930b 0x13fa4f4c1bb13c9 0x79c4ed49eb824e 0x15942c749ed83c6)))) (q (q (q (w 0xd4e183835293df 0x26124f8c0dd02a5 0x26162e586870d7a 0x26ea4f9c1ad13c9) (w 0x1ae415b863b071e 0xfec2dc49bb8d6a 0x27de2b7858e93eb 0x262a4fcc0ed02b1)) (q (w 0xbe419649fb8ce2 0x27fe1fd84f093fb 0xeb2500c1f30631 0x15bc40d4a03834a) (w 0xc243404a05901a 0x8b44024a07899a 0x282e0d685909413 0x2f2364c0f70d91))) (q (q (w 0x1af443c40bd80f6 0x283e291868a941b 0xc4a2e5c5cb130a 0x6d42c7498581ee) (w 0x284e0d6858e9423 0x25e250ac4c90a11 0x25c05e4a178ae2 0x286609384fc817b)) (q (w 0x273a50dc2db0765 0xa741c449cf86ea 0x287e2b8858e943b 0x1ae2510c4c909d9) (w 0x28962bf8a23872a 0x289e18a866f0b51 0x1a2a514c2c1015d 0x17d43434a2b8bfe))))) (q (q (q (q (w 0x19e414b831c945b 0xf32517c29b0d5a 0x9ec1cf4a3185ca 0x340a24a3384f2) (w 0x275c4e04a35801e 0x142a51bc30113af 0x28ee0a08a3989a2 0x273a51ec14110c5)) (q (w 0xa1251fc379114e 0xa121b5c36b06f6 0x1e1c39a437b85da 0x1a2a520c7550e6b) (w 0x85418e4a438bf6 0xcba522c27b0606 0x218a523c05b00ba 0xc7c4e080cf006e))) (q (q (w 0x18dc4854a498602 0x166c2e84a4b8c6a 0x293e2f7868a949b 0xcb4528c2bf0471) (w 0x2942529c67f1296 0x142c197832d148e 0xb41904a51827e 0xdaa52ac11302de)) (q (w 0x295e1e683cf073a 0xb94142836b134d 0x273a4d3ca5705da 0x4ec11c4a5985ca) (w 0x296e195832d0576 0xcba52ec08112d9 0x5a252fc21b024e 0x2872530c16d0056)))) (q (q (q (w 0x2876190831f068e 0xdea531c679063d 0xf241e7839b073a 0x2996119832a86f7) (w 0x16aa533c3e308fd 0x18cc2e74a6987c6 0x29b631086ac94d7 0x174a499c2bd1265)) (q (w 0xc0c4994a6f80a6 0x29c61e7831f064a 0x22f2539c11709d9 0x19f418e4a758afe) (w 0x29ce2648a7294ef 0x198236ac6d50015 0x29e617283cd058e 0x29ee2cd85e30ba5))) (q (q (w 0x49c09f8a751105 0x29fe11b832e94fb 0xf3c1e6839d139d 0x2a0e1a3839e9503) (w 0xc82542c27f0711 0xb0c1954a878422 0x22e415f832e9513 0x1a6c1428a8b8602)) (q (w 0x2a3e2cb85c6951b 0x2a0e45c8a8b1505 0xcaa4ecc9d90641 0x165c2e44a918716) (w 0x2a5634786b09527 0x2a0e1808a83063d 0x85254bc2db0f45 0xc842768a9987e6))))))) (q (q (q (q (q (q (w 0x2a7606a86809537 0x28c254fc0590655 0xdf41b68285073a 0xdf41b682849463) (w 0x29ae1ff8a6a9543 0x13b2551c59b0b9d 0x261c39b4aa5805e 0xdea4c3c3ed089e)) (q (w 0x16ea52cca8114b2 0x1ab2540c6ab0cea 0xc7c53886790c22 0x852538c3790792) (w 0x28a2553c033053e 0x184c3234a2980ae 0x106e1ee841a8c8f 0xff22cec3e10b39))) (q (q (w 0x184c4aa43fd87b6 0x29ce28a8a7292ab 0x186a463c10f118d 0x182430f461b8c12) (w 0x1876304861c8c3f 0x88a110c1e50441 0x79c17f422383ca 0x131e1eb84c685ff)) (q (w 0x10121f6c3d307d9 0xf54203440587aa 0x7f60f181fc880f 0xfaa31ec60b0c79) (w 0x182c31d43eb87a6 0x166630685988c77 0x8020ffc1e303fd 0x1e44a9420183c6)))) (q (q (q (w 0x2f60ea80bc92a7 0x24ea517c383145d 0x182c525493b87ba 0x1b4e369800a9497) (w 0x2a365c6cb0015 0x1c2413b400b8da2 0x1c2638582768da3 0xbfa13bc70f04ed)) (q (w 0x1c8417f470b8e3e 0x1c7638e82fe8e1f 0x113a17fc72305fd 0x1d24227471f8e8e) (w 0x1c8e3a6844e8e43 0x113a3a3c74f089d 0x1d74263444f8ea2 0x1d263b68598898f))) (q (q (w 0x1a5a2ccc76b0b31 0x1e3434b474d8f12 0x1a5e3c586968e9f 0x1dda37fc7850dfd) (w 0x1e1436847518f0a 0x1c7e3c2871e8da3 0x1662263c785098d 0x1e1c37045998f0a)) (q (w 0x1bae3c386ea8dc3 0x1dc2393c7870e4d 0x1e1c365475d8f0e 0x1c263c387088d97) (w 0x1c8238ec7870e39 0x1e0c37647218f0e 0x1bee3c186fa8ddb 0x1cda381c7830e05))))) (q (q (q (q (w 0x1e0c3a047378f06 0x1c2e3c1870a8e83 0x2a39cc77d0e71 0x1df413b400b8efa) (w 0x1c8e3be872284ef 0x1b9a36ec7690db9 0x1da439d46e78ed2 0x1d0e3b487428e77)) (q (w 0x1d923acc7690eb1 0x1da436947658ed2 0x1d1e3b487468da7 0x1c1a37bc7310ded) (w 0x1cc436f47078e62 0x1bc639886f08dbf 0x1b8a397c7310e5d 0x1cc438d46e38e62))) (q (q (w 0x1cc642f80188e37 0x6222cc4590031 0xf6c00c43df87be 0x1da63f7801887b7) (w 0x623b5c85d0031 0xf7400c43d187a2 0xf861f0801887bb 0x62229c4530031)) (q (w 0x202400c445f88be 0x1dc642a80188edb 0x623bbc84d0031 0x219c00c477d906e) (w 0x1e1643580188f07 0x623c3c8510031 0x1ed400c478990b2 0x1e3641080188f17)))) (q (q (q (w 0x623cdc79b0031 0x5c23140198fa6 0x460088462802f 0x1d2200ac01508c5) (w 0x7a42cc446383d2 0x1d264cd83308b33 0x1df23dac1f3144d 0x16b23e9c13b026e)) (q (w 0x249c18847ef83e6 0xbec4c0480983e6 0xc4c0f8882185fa 0xfcc22148378632) (w 0xb410a484d8bee 0x218a428c32113b2 0x228c0088015002e 0x4ec09b83da90ab))) (q (q (w 0x4ec09b886290b3 0x217e11685d290bb 0x862433ca1d0655 0x17cc4a9825f052e) (w 0xe541d6486b845e 0x266e1ae83b2924f 0x242a513c35d124d 0x16ac304828d08de)) (q (w 0xf7421f4aa98b52 0x2aae09b813b10b2 0xc04556c2090641 0x252c11583de955f) (w 0x238c26683da9563 0x4dc3b64ab389e2 0x4dc3c64ab58276 0x8b42e84ab78276)))))) (q (q (q (q (q (w 0xf361ce83cc9573 0xc7255dc3e309dd 0x29165228303006e 0xf2451782bd050a) (w 0x682517ca71079e 0x25fa55ec325154e 0x16aa55fc4c1097e 0x25441894ac183d6)) (q (w 0x1abc14d892a9587 0x87c4c0492b8d66 0xde45174981843a 0xdc1508214945f) (w 0x1abc33c831d063e 0x291418f4ac58d66 0xe2c1e24a458606 0x25262b48948958f))) (q (q (w 0x163a564c0e702b1 0x78c1234acb8ad6 0x151426e4acd83ca 0x2b462b4858e959f) (w 0x297c0a94ad38a8a 0x7643d34a5f848e 0x15145654ad58fca 0x2b5e09481529597)) (q (w 0x150c2c74ad981c6 0x2b760f5832295b7 0x2b861808adf81ba 0xf6442984e10b56) (w 0x1aba571c3d707a6 0x9dc3954ae58d36 0x2c3774ae786ce 0x2b462a38ad095d3)))) (q (q (q (w 0x2bae208810b07b5 0x169c2d481f507d5 0x7ac06e8a5e95db 0x297e18089c1063e) (w 0x474577c51109d5 0x2bce08f877c95e3 0x2bd6085811f07a1 0x215257bc40d0875)) (q (w 0x4742754af988f6 0x156447a4afb8aba 0x2bf606f86d291eb 0x4400a80170ef9) (w 0x4400a878495ff 0x150c26f4b019156 0x1ae2582c6b11607 0x4b40ab4397872e))) (q (q (w 0x16a43fa4b0780ca 0x1e12584c1e303d2 0x2bc43e74b0b8286 0x1a41f54b0d8992) (w 0x28f2587c24d0b5a 0xabc35b4a3d8286 0xf4c26e4b118556 0xabc35d4b1387ae)) (q (w 0x1243634b158556 0x16940ab824903ca 0x137403580ef01c6 0x1d6425f84ad09be) (w 0x18743b787730e3e 0x164c2c7846b090a 0xa340dd86091626 0x9ac13882de8b4b))))) (q (q (q (q (w 0x2c5c565871e962f 0x12b43a9875b0e36 0x4b44bf4b198742 0x56406e893c9637) (w 0x12141f28b1900d6 0x2c7606e81589633 0xc040f582430646 0x9c43068aa9163f)) (q (w 0x2c863aa872104ea 0x124124830115b9 0x374071844f0daa 0xb6c0ac81571082) (w 0x2b7659084ad00d6 0x922591c3010645 0x2c9603281570092 0xe1458c8acb15b9))) (q (q (w 0xfa41f28b091626 0x163c24285a5132a 0x2c8258cc1bb0b26 0x1f92590c3791596) (w 0x1ac0ac80eb0aee 0x2c862428b21095a 0x1f7404980eb0321 0x1d54370872104d6)) (q (w 0x3ac3e74093895a 0x1b8603582db02b2 0x2c4c56e83550125 0x2c645908acb0dc2) (w 0x6ec2c9858f090a 0xfa41f28b091626 0x22c2049c5a5132a 0x1b862c785a58aee)))) (q (q (q (w 0x1c5a049c0930376 0x2b7616f861d0eba 0x187258cc28d08d6 0x922590c71f0ede) (w 0x18245904b2780d2 0x1ad2594c28d1643 0x199c2cb8b2b8c76 0x9a41448aa9165b)) (q (w 0x1c8438b877905be 0xb7c3688714965f 0x2cce01385ac9663 0x2cd6256871f0ea5) (w 0x1cd439083d915d9 0x2c5a59bc4ad0eaa 0x12b459b875b0e36 0x2c5e20785068e37))) (q (q (w 0x1c6a59cc28d0c39 0x1d543ae8b390ad6 0x1c6e1d08485095a 0x119c2358b1f0b59) (w 0x1cf238dc3790e36 0xf4c01383eb0daa 0x56406e892e963f 0x163c1bc871b00d6)) (q (w 0x1834576471b8b26 0x1cd43ae8b39166e 0x142259bc4ad0eaa 0x2cda59dc4c90a22) (w 0x20e259bc4850ad6 0xc8c59d83551406 0x55c18080dd024e 0x16b40f5824302b2)))))))) (q (q (q (q (q (q (q (w 0x159459b846708d6 0x2cde01381589407 0x55c41c81271675 0x1c6c501806b05b6) (w 0x163c2b285930126 0x18342d4471b8376 0xcfc385870c9407 0x184c16189828e17)) (q (w 0x2cfe31d86b6967b 0x2d060a181410f05 0x13242888b3b11aa 0x1c6c43c85651687) (w 0x24e04981bb0b1e 0x1c6e0f281e30491 0x3fa520ca410959 0x6ec2c74ae995d2))) (q (q (w 0x2d1e02585c8968b 0x2d2615782a9151d 0x2d2e03480ef02b1 0x2afa5a6c5970b51) (w 0x2c4c26f84e307ca 0x2d4651f8324969f 0x122e24584910b89 0x1b52248c069166d)) (q (w 0x7d40ac8157018a 0xddc3f14b378486 0xde44974b5386f2 0x1260248b4696ab) (w 0x2c225a3c46707d5 0x169a5abc26d1632 0x7d45994b598b2e 0x1b1c59b8b269667)))) (q (q (q (w 0xc8a593c76f0eea 0x2d4442388431306 0x4a43654b378602 0x2d6e583815716a3) (w 0x21045aec3791381 0x37459b4b5f914a 0x2d744584b3782b2 0x2d8e24480a696c3)) (q (w 0x112622584490959 0x2c825b2c301065d 0x2aa42d4826908e2 0x11b423885ac96cf) (w 0x38c06f855096d3 0x1c8c366876316d7 0x1b0441a4b6d8e96 0x3242634b6f90ca))) (q (q (w 0x2b72064c4d90a56 0x165c31d44c7851a 0x1ad438584870ce6 0x3143a880c90d72) (w 0x55c0ac87150d26 0x90c5af82df1662 0x2c5418581eb0512 0x151439a8b468193)) (q (w 0x121c31d8b2f0ef2 0x199c30684910d6a 0x3245a685a90b5a 0x11a458a8b1916ae) (w 0x132457740c98b22 0x49c5458b3689b3 0x2d9a38ac06b02ae 0xe2c4a486b90cce))))) (q (q (q (q (w 0x7ac124821b0666 0x55c38d81270e2a 0x1644064806b0952 0xc042bb8b150376) (w 0x1c565b780c98126 0x169a04ac18b0129 0x1aba0c5caed09b6 0xde43a8c3230cf2)) (q (w 0x169c1bc894495bb 0xf4c1ec8865106a 0x24c2a187150192 0x1c562388b288193) (w 0x1c841c78779167d 0x2d34333860d1216 0x1dd2576cb690b52 0x182459c8b2f8e26))) (q (q (w 0x183c30586b4966f 0x15142a380fe967f 0x62c33386b481ff 0x1cf407f890b090e) (w 0x2cdc13b87130dde 0x2c8c1aa83ad071e 0x55c0ac80dd018a 0x7ac0f1824303ea)) (q (w 0x11a416a82cf0616 0x1bbe59f81d10b22 0x2cdc38a838f1291 0x2d3433389ba96af) (w 0x2d5e59f8b570b52 0xe3c3338b370b51 0x2d5c24386bb0d6a 0xd9c4934b5788d2)))) (q (q (q (w 0x1cbc39d83eb0a9a 0x16ac59c87750ee6 0xc0f482731612 0x164423486ef16ae) (w 0x744049830b0aee 0x2d7e06482d5059e 0x1adc31d85970315 0x1de439b838f0d26)) (q (w 0x2dc6390874b1216 0x1ae25b9c4d910f1 0x2d5a5bac38f0d26 0x2dd2377c5910dde) (w 0x111c2d38b370aee 0x2d7c3f683d307b2 0x32606482cf05aa 0x124c37180950169))) (q (q (w 0x2ce459484c70eea 0x212204ac52908e2 0x4b457446e38d82 0x2d5e062854b0a9e) (w 0x3145ab85751635 0x90c0fa815702b2 0x14a42c488a90616 0x1c545998b1a96bf)) (q (w 0x2d258dc0c50a52 0x25604a84c70046 0x25205ac4db163d 0x124c05a85ad051a) (w 0x55c0ac80c51636 0x2b5c36a409596d2 0x124e294844f16da 0x2545bbc0690aea)))))) (q (q (q (q (q (w 0x162459285871152 0x92204acb5f16d2 0x2da404a82a916ee 0x16244548b5f164a) (w 0x22c204ac80110d2 0x2c3441c45898dc6 0x2d7e5a98324961b 0x6aa5bbcb611091)) (q (w 0x169a0d5c2ab055a 0x7ac5bb4b7988e2 0x2c345a9892e96f7 0x150c2a2854716fb) (w 0x152c2a78b7c96ff 0x19406e8b7f16da 0x150c0ab815300d2 0x1cdc3b0855096fb))) (q (q (w 0x136c05a83eb01be 0x6ac26385ac8ec3 0x1ac222844b0ec2 0x54c5be806900ca) (w 0xf3a0d5c8a902ae 0x131e5868b5315aa 0x2b562a185450a8e 0x113c2a5854f098d)) (q (w 0x1a403586d515aa 0x4a42a188a90492 0x12e405f44c7960e 0x924030806b0f4e) (w 0xb3426384811452 0x16240938b650436 0x8ec0d58b77154e 0x3240dd809516f6)))) (q (q (q (w 0x32440088690126 0x169c58380b4812b 0x31458d87150c1a 0x2d6294815702b2) (w 0x173a0d5c4b90cbd 0x165c02444c7881e 0x24c2ba80b48e2b 0x2d604a81d10486)) (q (w 0x2ce4390860d0315 0x1bac39a875d01fe 0x13ba07fc4ad0eaa 0xc2c07f418b8992) (w 0x56406281f505b6 0x1bae0e8824302ae 0xe341d6833b0351 0xcee58386cd0e1a))) (q (q (w 0x1644375844d0912 0xb541678093016a 0x55c0ac80c503ea 0x2d5c04a81d10486) (w 0x90c0fa815702b2 0x2540e880930616 0x124c3068b66816b 0x16b2249cb690a52)) (q (w 0x1cd43ae83eb1672 0x3fc25680e30eaa 0x2da459284930b22 0x3fe0ab806902a6) (w 0x1dcc593876516d5 0x112c3b085ad1672 0x54c034824101fe 0x3fe5b48b2502ae))))) (q (q (q (q (w 0x2d1c30685450e41 0x1d7459c85ad0b52 0x2da425687550e6a 0x10f2249c4930b22) (w 0x1e9c2f5840f0972 0x4a419d46eb913e 0x11342ba85910912 0x3fc59282d50926)) (q (w 0xc2c0e882db059e 0x1dbc37f822281ff 0x16ac59c8597089b 0x1a424882490b5a) (w 0x2d45928b6901fe 0x25416781d10126 0x24e064880110d2 0x15cc2c884870d69))) (q (q (w 0x2d63048a02812b 0x212c3e884c915e1 0x3fe24485908193 0x1b5422785750676) (w 0xec1ed448983a2 0x122609484888923 0x13ac208810b0ee1 0x1324288850b11aa)) (q (w 0x3745774493824e 0x124e24984c902a6 0x18a410a47358a86 0x1b0401b87618d66) (w 0x562501cb5d16aa 0x2b560328b2515be 0x214c3fa888d0911 0x15d419d44899696)))) (q (q (q (w 0x12e455380bf0146 0x3745b680e30646 0x12240ab815300c2 0xb543cf8b4b15aa) (w 0xb3411d82db059e 0x152c42987f5111a 0x15343ec83850a8a 0x1d82051c3011126)) (q (w 0x20f45ae86c1133a 0xe142a1823b0146 0x21bc449854d0fb2 0x28e04981bb0e6a) (w 0xcee2c785771129 0x4400b80150ee1 0x28c0dd833a8913 0x1c1c39e40938126))) (q (q (w 0x932051cb0f0446 0x2b5a39ac1f500d2 0x1c94369836701be 0x28a3b0c6d10e22) (w 0xa4c1238b69169a 0x2b34583876103de 0x1cd41d983b1066e 0xf8c28884e88147)) (q (w 0x183443985a70992 0x2d0c43c47618c12 0x132428888f095af 0x2bbe1c883b095bf) (w 0x169c1af8b2f0c39 0xf4c1ec84470192 0xc2c3b08aef0146 0xec419b8acd0a86))))))) (q (q (q (q (q (q (w 0x2d4438040c98766 0x136c0a98b250446 0xa4c12385ad169a 0xcdc5668ae703de) (w 0x19ca223c54d0e6a 0x2b5436381530196 0xc0439284db09ae 0x9ac30683670b4e)) (q (w 0xc2c22386090c1e 0x1cd419b8355159a 0x17ac21e44478a9a 0x111a3b0c4b909af) (w 0xec41aa8ae30722 0x32604980c90766 0x13ac2748aeb0a15 0x20e4264851111aa))) (q (q (w 0x20e41fa818a95ab 0x50c0a08b550efa 0x2bcc41c418b96e6 0x2bae08f878295c7) (w 0x22e409389f10315 0x504571818a93e3 0x62e2a18ad50286 0x27c41ce8a3f14bd)) (q (w 0x32404985430316 0x17141cc82228317 0x121c24186670d76 0x1b2c3a58701012a) (w 0x264c2c38ad90d9a 0x152c59181eb048e 0x21043f588350a8a 0x211c2a687cf070a)))) (q (q (q (w 0xcca2c3c06500d2 0x17141c5883f046e 0x121c24186670d76 0x15dc3a58591012a) (w 0x1df409381290d9a 0x37408c810702a6 0x152c03480650b0e 0x21043f588350a8a)) (q (w 0x15343e788490602 0x564570824c8b0f 0x1f3c1c2858713e3 0x161e2a68093108e) (w 0x24c2c38b5314bd 0x3260c5854d0192 0x8540cf800f0301 0x18a434d8699154e))) (q (q (w 0x1b04359892915ba 0x132408e84ee8303 0x161e1c586b88317 0x2bfa064c1bb0191) (w 0x7ac2d64ad59086 0x38c366875695bb 0x1940358b4f095a 0x11ac4ca4ae19626)) (q (w 0x1c9c1b3499588ce 0x9ac42087550766 0x1ac57084ad04ea 0x1f3c1c2884695c3) (w 0x2b844f883550766 0x12b2570cb4b0616 0x1d5e03586cd0eae 0x137c0ac84c100ca))))) (q (q (q (q (w 0x12144ca8ae101d6 0x2d2c58985930b1e 0x119c5204ae1959a 0x1c0c1114a41968e) (w 0xac4386859715c7 0x2b3412380b50b56 0x7ac2d682930762 0x1ac06e8a411646)) (q (w 0xd540d289f102a6 0x1cd41d983b1071a 0x15dc4248b07090a 0x3242c785930126) (w 0x1d544348720834b 0x169a4f8c06b095a 0x1ada578c6090c1a 0x2d7456b4af38d26))) (q (q (w 0x27c423585ad03d6 0x27c60358a4115e2 0x27c412681eb16c1 0x159439a85770ad6) (w 0x6942c9858f090a 0x158a0d2c0c90126 0x2d522b5c4ed08f6 0x290645889f1963a)) (q (w 0x694064809315c1 0x2c1c56c875695af 0x12142bb8b4b1482 0x2c4c2c9858f132a) (w 0x6940648093159a 0xf72064c1bb15ae 0xe5444a41a5802e 0x20f40e887578762)))) (q (q (q (w 0x18ea520c0c90126 0xde452f4ad78f02 0x32452081bb1126 0x129c22040938126) (w 0x16443728b628193 0xe545838b5b0352 0x2a9c0cf81710aee 0x1f6444983851646)) (q (w 0x2d2c0ac80dd01d6 0x91416d82cf112a 0x21bc42987f50476 0x1d5c2f0883d0926) (w 0x5c604985e1107a 0x5c42a185e10675 0x8d414241718126 0x1a6c31487710ba6))) (q (q (w 0x1acc08c81070cea 0x1f6436081811252 0x223c2a6889316a6 0x8ec249886f0676) (w 0x150c19d4181881e 0x222c2ec81710302 0x6ec04985e10bbe 0xb3c16a87108127)) (q (w 0xb3c2f086ee82e3 0x2dc40ac418185aa 0x17845948aed0486 0x2c8a11ac2d5059e) (w 0x7ac121c11d070a 0x9162a78b690fae 0x60429485730469 0xec41c980a28303)))))) (q (q (q (q (q (w 0xc2c44382450302 0x20ec440884f0fe6 0x1742051c4d50bc2 0x26da11ac6410466) (w 0x24c43e88890146 0xec41c984468147 0x1fcc2a581810766 0x6062f08881109e)) (q (w 0x265416d84851669 0x604570858f0b26 0x28c436888915a6 0x178441d8881109e) (w 0x24ba051c09310fa 0x1e1a0c0c377023a 0x220c00b8011002a 0xcee1ce83c6848b))) (q (q (w 0x18a434d828505ca 0x220c2a186b30d5e 0x221c4db86c106f2 0x6ec04980a31112) (w 0x28e2bb88ae8127 0x2a6a223ca3d0a11 0x2354182810b13b2 0x10440a1850a8927)) (q (w 0x14fc2048af88dcb 0x36c51d84eb09da 0x1b9443181410216 0x132446a8301088e) (w 0x1bbe1ac83ac888f 0x111a3abcb751215 0x2cd42c844478a22 0x297e1ca86ba9483)))) (q (q (q (w 0x1ac254dc591090e 0xb543ab4ae18d36 0x15142a5897b059e 0x163c43088a10ffa) (w 0x15dc22388771536 0x24c4228885115e 0x2bb620a85d69537 0x28a4f8c9f11159)) (q (w 0x1b0445640a38126 0x14442648b1695f3 0x2c3631986b495ff 0x174c2e782c30509) (w 0x1abc31486750d36 0x192c3564b0f8d66 0x7644f387e0962f 0x2be443b88a314b2))) (q (q (w 0x27c4223806b0f46 0x17ac2078440888f 0x12bc25a885493e3 0x2a6c05184469637) (w 0x24e0dd8093110a 0x1ab2051cadb0d65 0x121c59a44478d36 0x2c8e242858e9537)) (q (w 0x1b32592c6410ba9 0x2c1e5838ad91696 0x1d2a593c0150921 0x2b3a597c5730ad2) (w 0x5c58044bf897e 0xb941424acf9156 0x6540914b0185da 0x2d4617a83ce9687))))) (q (q (q (q (w 0x6925abc2f50f41 0x14320d2c4090822 0xff421f4b5b881e 0x12e42204b619262) (w 0x18542ce4b6380e6 0x110401784388b3b 0x2dae1fe843896cf 0x28aa5b8c10b09d9)) (q (w 0x2dce0498a2b8a2e 0x2dde20881430a19 0x25ca5bdcb73110d 0x17fc0494b7d8bfe) (w 0x2dee0498b7b13be 0x2bba5bfc5ff0d0d 0x2d241d84aef85a6 0x2c4e589884a9703))) (q (q (w 0x164a245c48b0b21 0x18412e4b239646 0x121c24185c49707 0x2e02245c48b170b) (w 0xb641d94b818722 0x2e26112832a970f 0x138a0fec29103f9 0x17425c5c3e901de)) (q (w 0x1a222e5c5cf0b96 0x14744734b8d8a36 0x2e460e589e6971f 0x5ba5c9c10f063d) (w 0x1aaa5cac0810226 0x2e6634c8b978c42 0x29ba1bdca3106f5 0x188c3324a3180a2)))) (q (q (q (w 0xcbc028816a94df 0x2e7635e86889737 0xcc25cfc13f0a11 0x18a43594ba18462) (w 0xdee360837a9747 0x1a225d2c07b02dd 0x252c28546898d7e 0x1dc1ef46bf827e)) (q (w 0x2ea6182876c974f 0x5ba5d5c6c11009 0x2a625d6c169009e 0x129c21e4a9987ea) (w 0x1b1c39983ec975f 0x2ece4ec82149763 0x16da5dac4cb09dd 0x1a1a5dbc625041e))) (q (q (w 0x15c42c84bb98bd2 0x16da5dec1c11777 0xb1c5444bbf8b36 0x2f06264850a9513) (w 0x2a7e1808a9f1171 0x8e25e1c6bd1459 0xa445904bc580b2 0x2f262d38bc78b56)) (q (w 0x25ca5e5c4c909d1 0x145c3454bcd8bf6 0x293a2fdc5fb179f 0xb941e34a4f8a2e) (w 0x27041cd893297a3 0x2f5608c8a8697a7 0x13825ebc1431781 0x2f661e983d701e2))))))))) (q (q (q (q (q (q (q (q (w 0x13aa5edc59b0d01 0x12425eec4e90072 0x2f7e192831f060a 0x71c5f0c0e902a5) (w 0x2f965ef84ee97c7 0x3ac5f3c54d09c5 0x2fae2b78b9097d3 0x2fb608d83f509e1)) (q (w 0x16aa5f7c40b0b9d 0x82c1924bf18bc2 0xf5c1ea898a97e7 0x5c00883d097eb) (w 0xf4c0f98bf097ef 0xa841094bf187b2 0x2fee1bf86b297f3 0x2c4a5fec08b02d5))) (q (q (w 0x212c0eb87d10a9a 0x300627e884e97ff 0x13b2601c37f0d5d 0x15743584c0587e6) (w 0x2dae5b38b6a980f 0x302604c37d0d59 0x126c28540c183b2 0x11ec2764c0b8a12)) (q (w 0x15ac2754c0d89d6 0x303e16d83b08ad7 0x244a608c3f30b69 0x3741894c138a46) (w 0x132428888f4982b 0x3066088892c982f 0x110a60dc4c90a2a 0x19dc3574c1d895e)))) (q (q (q (w 0x284e2a18a12983f 0xeb2610c0dd1809 0xbc43324c238372 0x309e06e8946984b) (w 0x30a608b83f309e1 0x40c18284d101b5 0x13342754c2b8272 0x2fde00a8bf6985b)) (q (w 0x2fda223c621088d 0x13346024bf790b6 0x30c60458440985f 0xf42619c40f0ba9) (w 0x13444784c35820a 0x30d608a8c34986f 0x197261cc08b10a1 0x1ca261dc6650932))) (q (q (w 0x166c2da46ed8dda 0x25a42c9472987e6 0xfcc21c496982b2 0x30f620484af0bee) (w 0xeb261fc1eb0b79 0x125c21d4c418396 0x310e09e850d00ee 0x30a2622c07708b1)) (q (w 0x7041d64c298a3e 0x45c28a891e988f 0x2f2e1f98bca923f 0x2fdc51d8c45087d) (w 0x212a622c85b034a 0x4145f3c7d117ce 0xc2406d80dd0202 0x1424372853f07a2))))) (q (q (q (q (w 0x4fc1e98c45099e 0x31261c58332988b 0x29424b8c9711889 0xf4418484d111e2) (w 0x4fc4b8808b00ee 0x2946267850892e3 0x374086811517cd 0xf4c4b8808102d6)) (q (w 0x7543cc4971827e 0x2f9e33d85b48f33 0x19ec2dc8bf90b69 0xf5c1ea897697f3) (w 0x25c4622c84f12ef 0x312e116825e92e3 0x5b2617c105185d 0x313e09d8c4d80ee))) (q (q (w 0x25c25cdc13b1735 0x4fc60049718bee 0xf5c1ea8c01824e 0x314e2f1885698a3) (w 0x16f262ac1d30765 0x14646224c578c4a 0x17224b8c97118b3 0x14545104c5b8436)) (q (w 0x13a262ec977109e 0x30d4029816d1426 0x1424285856518ba 0x213c09f85150992) (w 0x2fc44034c5d92ee 0x5ac49e881f0116 0x153406e88650fa2 0xf4c1eb8b1309c2)))) (q (q (q (w 0x2c4e28c884b027e 0x214c4bb884f18ba 0x2e74432497192e2 0x25c44308c5d8a36) (w 0xcba4b8c977109e 0x45c1904977845a 0x12442118a3a98bf 0x318609f8b9b02d6)) (q (w 0x318e02880530d7d 0xc4a632c4550b05 0x6cc5134c6785f2 0x31a608b8b54944f) (w 0x303424d855317ed 0x1324284850b09d6 0x30d224dc8650a2a 0x1324285849b0822))) (q (q (w 0x21a45fa884f0a2a 0x2fde2908b9c8937 0x277a24dcc510935 0x31746224c0d8bd2) (w 0x31762918a42986b 0x3182635c5430d61 0x213c28c88f10cfe 0xf54270898b01ba)) (q (w 0x212c4b883d307ae 0x5aa630c8690936 0x103c211884f184e 0x212c4b883d3083e) (w 0x2164630441f8936 0x2fd44274c2792e2 0x18bc4e2886909a2 0xf44432859b10b6)))))) (q (q (q (q (q (w 0x166c20f85d3046e 0xfdc613897110b2 0x10d40b2441f92e2 0x1e624b8c97102d2) (w 0x15341d887d105b6 0x6b45ff838b106a 0x37410d89710662 0x314427084dd0b92)) (q (w 0xf4c1eb83d50bbe 0x218424d884b07b2 0x31640b54799986a 0x30043cc88070116) (w 0xf5c1ea84e101ba 0x215c24d884b07a6 0x82c081832092e3 0x107e20f8970938b))) (q (q (w 0x1e6462949718bf2 0x107e20f8971100e 0x30d4430849b1625 0x107e622841f10a6) (w 0xeaa24dcc3902d5 0x144462247998682 0x2c4e105898892e3 0x2f6440f893d10c9)) (q (w 0x138407587d101ba 0x107c3d983d707a6 0x10ea3e8c9711096 0x11f41fe497180fa) (w 0x1dda5ffc43916ce 0x21d400a8011002e 0x40c08987769803 0x82c181831c984f)))) (q (q (q (w 0x30e6200898c986b 0x98247ec2e111f9 0x13f2622c22905c6 0x139c1fe4c51897a) (w 0xec10944e78072 0x31661c287ce98a7 0x17142e482b50441 0xdfc36086b298c3)) (q (w 0xa144c78ae098db 0x39407c86d495c3 0x5400b878a98df 0xa12638c7c10022) (w 0x1abc35582a3068e 0x2086410831298e7 0x31d6045851f02dd 0x13ea63bc1bf0b21))) (q (q (w 0x31ee25e8c79825e 0x1ab263ec08702c9 0x101a63fc67506fe 0x15c445e4c818906) (w 0x32163a386969907 0x6a2643c6bd0ffd 0x25ec1ca81750166 0x75434b86f50f26)) (q (w 0x11a43e487470e46 0x163c4f38acb0906 0x12f433984f9177a 0x9cc0f4800903ce) (w 0x32262b887f90fda 0x322e2bf839512b1 0x2dcc28b89130fcd 0x4bc53a49138fe6))))) (q (q (q (q (w 0x2df4646c7f116e7 0x244e6468bcd1226 0x2f3618f80cf0ed1 0x2a1a646c60504c1) (w 0x4dc3b48c8f8226 0x2a72648c3010276 0x19542de4a9d86a2 0x244e48988009927)) (q (w 0xeb264ac1b902a5 0x244c3f94c978716 0x244e2ff868b0a2e 0x283a64cc39d1711) (w 0x244e48987ab0bfe 0x2ab2507c13f0a15 0x50c4864aad823e 0x32760d981529937))) (q (q (w 0x1eaa5e6c9d71799 0x49c06e815b02a6 0x1d7436d4c9f835a 0x16ac237806d0c3a) (w 0xb6c2fb87f51612 0xc0f28acd0492 0x99c0f481e3000e 0x1e2ec86030fce)) (q (w 0x22e41c58577117d 0x1da42a6813b09be 0x37408181130f92 0x1c3f58b55118e) (w 0x1e3d587ff0602 0x72c3aec355124d 0x45c3e487eb063e 0x1c3f8893f18d2)))) (q (q (q (w 0x20043d587ff0602 0x1d6424584ac800f 0x18742f587730fee 0x99c0f481d10b22) (w 0x78c0f2824900d6 0x2c6450547598bb2 0x1ffc13687fb06f6 0x150c54a426d8fd6)) (q (w 0x11bc3ac826c927f 0x16ac2d4856f00d6 0x1fd40498acd0492 0x1f9c00388010bee) (w 0x7a40f181e50c06 0x2aba003c5d91226 0x4dc3b440938226 0x1d66049826d8276))) (q (q (w 0x80c142839b1505 0x22e454587fb1312 0x44c3b44a0b8eb2 0x8ac5058a958206) (w 0x1d661808759065e 0x82c142859d1385 0xc72505c7fb0406 0x274a58cc301068e)) (q (w 0xa643f58263038a 0x2c64142831d139e 0x35408387c91416 0x1d643d580070ff6) (w 0x8b445c8a8b01ba 0x275a4e9c301065e 0x98c58c82850532 0x274c3b482090056))))))) (q (q (q (q (q (q (w 0xcbc54588b90456 0x274e00383010ff6 0x282e104802b04bd 0x1fac58ccc8b1001) (w 0x97c130831b17a6 0x1da40a1804f0fe6 0x1c3fd83291416 0x1faa194c0cf024e)) (q (w 0x1f241318c9d05e2 0x1da410481190056 0x33c194832b00b2 0x1c18089d3024e) (w 0xca606e87590f56 0x322a4e9c2bd04b5 0x2f4e4008a0b825e 0x96a650c7590f56))) (q (q (w 0x50415e87690412 0x1c1128a8b0656 0x1f22651c3011936 0xc941b7815301d6) (w 0x6e455682090fe2 0x1fec09381410ed2 0xc0464d87590f56 0xca465087f31946)) (q (w 0x32961948aae8eb3 0x36c1a789d90509 0x22e4652876909a2 0x1fcc64d8ca30eb2) (w 0xca418087fb1942 0x1fec4e7831e8eb3 0x1d643f583290602 0xc043ac87eb1932)))) (q (q (q (w 0x1d665aa87fe8653 0x2a9a650c1c1124d 0x2fc32f843d0b66 0x1841ff87930972) (w 0x2b3412485c905b6 0x1f9c0f481e303ca 0x20042bf89589947 0x147c46a49598716)) (q (w 0x329445e87f0994b 0x49c09f87f304da 0x4fc3f985711516 0x13ea652c7ab1516) (w 0x329425d88010afe 0x1eac09f87f3024e 0x2a1c5bd4ca59516 0x1fcc0a181410ed2))) (q (q (w 0xca43f383011516 0x8cc5264ca5994a 0x2a2465187ea949b 0x1f9c56682cd000e) (w 0x1d6418083210652 0x25641954ca38582 0x8cc65187f692b3 0x2a2c093830112b2)) (q (w 0x29343fa4959994a 0x25642ef85e10fee 0x244c3fe83011512 0x256619487e7000e) (w 0x1eac526c1b9124d 0x20045e6811306aa 0xe7402d87690fd6 0x2a2c19585d5019e))))) (q (q (q (q (w 0x1c18082331512 0x6ac3c94ca392b2 0x2b3458482db0c32 0x177c1ce82bd0fd6) (w 0x2ec3c941ab8b3e 0x1f240a981c3193e 0x46401587ab193f 0x8c43b481130062)) (q (w 0x6ac19582c10576 0x328c3fb80dd000e 0xca43f389130ffa 0x33c09383011512) (w 0x327a0d5c9591516 0x1da401881190056 0x37416082bb0462 0x1eac4ac80cf024e))) (q (q (w 0x2a2c0d587f51922 0xe7464a87ea8583 0x32443d582c10656 0x2a2c09381ab0fea) (w 0x6ae4ac80dd0602 0x29ea160c6190b51 0x17843fa8959881e 0x13444cf80169923)) (q (w 0x16dc2da849107e2 0x18fc3ff899f8c42 0x324420782370b9e 0x17843fa859b0ff6) (w 0x1372648c5df0fee 0x1a6c25e8c9598d6 0xf8c1f982850fe2 0x18842db85b5041e)))) (q (q (q (w 0x32443f987ff1306 0x1c0d583010ff6 0x1fdc2f087f50b36 0x1ff419487e70bbe) (w 0x15dc5084c919226 0x1f244008c9f8a9a 0x328e08b810f0fe2 0x1fac1d68355063d)) (q (w 0x1faa652c1ad03b6 0x32943c982db0eb2 0x22e41c58ca302ca 0x9240308acd0602) (w 0x1f9c64881e303ca 0x273c49747598652 0x2a543f98b190fd6 0x1d64093813b027e))) (q (q (w 0x54a3acc1ab0ff6 0x1ffc5aa80dd0376 0x2a5609387590f56 0x1faa479c8f309f5) (w 0x1d643d58a9517a6 0x1ad449f858e952b 0x1b142b781d11306 0x18cc33281ab0ff6)) (q (w 0x1e4c25c865f1002 0x78c0f2824900d6 0x1eac3f58acd059a 0xca43f387591922) (w 0x22e249fc913000e 0x200435c8b198716 0x328e56d86b097a7 0x19a427d87ff029a)))))) (q (q (q (q (q (w 0x20042b78bd30d1e 0x1fec54a893f139e 0x9243ac87ab0356 0x1f9c64881e303ca) (w 0x18843ff414d8652 0x53449fc6191612 0x324449f414d9922 0x22e40a18bcc927f)) (q (w 0x1b1254ac2850736 0x18fc53d8237133e 0x1fda4cfc40f0b36 0x197c319899f0b8e) (w 0x1fec0f284b90cca 0x2a524cfc2cd03d2 0x267c4e789c1041e 0x1c48983010ff6))) (q (q (w 0x24fc5bd8c910356 0x1ac3c9814d0fe6 0x2b3412487590f56 0xca43f381e303ca) (w 0x1ac0ac40079922 0x6ae631816c829b 0x3012194c20f0c5d 0x131a3acc4c90a22)) (q (w 0x128400a47938b36 0x24fe1148b249227 0x30d2249c4cd0925 0x70c0ac499f86d2) (w 0x273e1f984ee8387 0x1fa253dc1bb143d 0x251254ac00713da 0x49c641494586aa)))) (q (q (q (w 0x2c260458acd82ca 0x5a2592c08b02c9 0x2042da826d086a 0x1fd43fb86210b36) (w 0x9242ec85e10bbe 0x2b340f181e500c2 0x1ff43ff8b090fce 0x1faa0f2ca950f56)) (q (w 0x9b60d681d71912 0x1fa40f181e70629 0x79406e8acd800e 0x1eac4d087c904da) (w 0x1c3f484bd152a 0xfb439c872a83cb 0x2dfc0f2426d86ca 0x7963ff81e50d7a))) (q (q (w 0x3f2584c67709dd 0x2400183650dda 0x2002376c27304ce 0x1bb40c6818513ee) (w 0x1a44339418583ca 0x7a60f481e70986 0x25e4376c4690aa1 0x20042b781e9177a)) (q (w 0xd7407e86f10ece 0x79c5668311030a 0x7940f180090006 0x26a2001c0070fd2) (w 0x15bc5a240098ade 0x6ec2c840fd8006 0x1cb43b286ed030b 0x794139826706ca))))) (q (q (q (q (w 0x1c3f480e90ade 0x120c334898a84cf 0x1d7c38f8095812a 0x7442c886ed08d2) (w 0x3a40f4831104ce 0x78c0f3856f159a 0x1fa40f287f90fda 0xe07e8003000e)) (q (w 0x200207ec4a70b21 0x7441d940038006 0x27b45c687aa83cb 0x1c3f480030fe6) (w 0x24b43e441e9990e 0xc543ff835d01ba 0x1fa40f181e70622 0x1fc428984c9000e))) (q (q (w 0x7a600187f303d2 0xc3f985170d19 0x17fc0f487eb0d86 0x99e09f816883d3) (w 0x9ce1fb8081087d 0x244a378c139186d 0x23c42868931099e 0x1bc43b4813d1462)) (q (w 0x166c20785cf04e6 0x9ce00187f30ff6 0x1da6001813f0fe5 0x197433284990c8d) (w 0x178413987f48fd7 0x1fc2139c1e90ffa 0x146447847ed93da 0x1fee56d89068ff3)))) (q (q (q (w 0x1eaa400c37f1269 0x1fcc28c85110fda 0x1fb600387e90006 0x2ff2489c13f1815) (w 0x1ffa498c7ed0ed2 0x1fc43e484c9125a 0x1f263d58a9501d2 0xc3f980dd1262)) (q (w 0x2b3400387e90fda 0x177c13987f68fff 0x1fb40f487fd0bb2 0x5aa139c7ff0fce) (w 0x1c6c03087ed0ed2 0x1ffc3f3831501ba 0x78c00387e903ce 0x79c18a80dd0f92))) (q (q (w 0x1fb400187f303c6 0x3082003c0070fd2 0x2a543f88acd0992 0x178413987f50f56) (w 0x1fb43ff87e7000e 0xc3f981e90ffa 0x1e20f87b28007 0x16620f1c3d908c5)) (q (w 0x11ec27341e787b2 0x9ce5ec800683d3 0x2f2a1ecc117184d 0x147c617441f8a22) (w 0x139e28c86f088c7 0x2a4a2ccc6c11001 0x176c38a46f18bb6 0x1c6e2f68c448e2b)))))))) (q (q (q (q (q (q (q (w 0x24fa3b4c5111879 0x176c5a647ab8bda 0x6f60de8aee8f67 0x2aca3e4c00d10d5) (w 0x73460747e7822e 0x1fb60e389e68fd3 0x16062c0845b0b09 0x1f222c2c3051389)) (q (w 0x11a44ca47c980f2 0x10fc01c8b608fe3 0x177c2f0888a8fe7 0x1fde0678a388feb) (w 0x113a3fec20316b9 0x26423ffc5450a96 0x39c57e48018b2e 0x5c593486b8006))) (q (q (w 0xe1453189289263 0x200249fc55d023a 0x19412449918bb6 0xc5d84995843e) (w 0x18a417786649353 0x27b631f85ca938b 0x28c634c85571251 0x1aca51cc59d0d01)) (q (w 0x1af45bf447d88fa 0x131409584fc952b 0x2b3630086869567 0x1222577c1130fa5) (w 0xe0c3594489911e 0x4ac27d4afd8c52 0x1d4115825e964f 0x4f409c87849763)))) (q (q (q (w 0x2f362f0881a9797 0x496009800d0249 0x13e4095840112fd 0x3ea4bfc003117a) (w 0x3ee00186c70dd2 0x2e92100c2890401 0x40c0b446e98226 0x2ecc62f4ba58272)) (q (w 0xc045564bb3822e 0xf6c2b184ee97a7 0x22225ecc45308be 0x163c610c5770ae2) (w 0x30be1138258984f 0x30de1df825502dd 0x30dc61ec08b04c1 0x18c261bc1170a3e))) (q (q (w 0xa12318c2850586 0x118403a88fd185e 0x19fc182856b17b2 0xdd41bc836906ee) (w 0x2f4c08b83250642 0xf7c5ec4c2f8a3e 0x15ac230863097b3 0xda41e08bd9099a)) (q (w 0x80c1058bd306f2 0x5bc4ad8253049e 0x30bc128816b00b2 0x45c497851f022e) (w 0xf6c03a896080b3 0xc7c33f830509da 0x16428f8bd3022e 0x30dc12b896084a3))))) (q (q (q (q (w 0x166617805904a2 0x9460da81bf0f21 0x16ac2d382910c39 0x5c3cd42538cda) (w 0x95e3d080150022 0x25c2148c1cd170d 0x15e435a43c187ea 0x15ec27d456b8d22)) (q (w 0x1d14203457b825e 0x25c617d88c48c63 0x163a5c3c67b09dd 0x26ea234c59108d2) (w 0xc52549bb8006 0x20de00188369497 0x2aa24c0c0031301 0xc3634aa98006))) (q (q (w 0x2e001800a8d8f 0x2afa365c0030d95 0xc36a4abf8006 0x1b3600186cc8dab) (w 0x1c42369c0030da5 0xc38947118006 0x1c36001870c8e27 0x1c22368c0030da1)) (q (w 0xc13b47098006 0x2d3e0018b4e84ef 0x242a3abc0030ead 0xc385490b8006) (w 0x5c600181708e17 0x2b9a598c0031661 0xc5834ae78006 0x2db60018b6c960f)))) (q (q (q (w 0x2c7a574c00315d1 0xc59b4b1f8006 0x20860018820966f 0x2212001c00318dd) (w 0x1ee25ecc7c30a2a 0x14865ec85130a42 0x1d45ecc22b04c1 0x30de5198218985f)) (q (w 0x292a622c6bd1599 0x4344314c6f83ee 0x49c27d4c878202 0x324639187629913) (w 0x14cc2c14ca58dda 0x1e4e2f28792994f 0x32a659a82d91215 0x6a2655c59108d2))) (q (q (w 0x4d427d40a7814e 0x32be465832e995b 0x32c643e81f31019 0xa7c32f84a3017d) (w 0x894197429f8c52 0x32ce3588ae10cf2 0x1a6c19782250509 0x18846594cb58cf2)) (q (w 0xa8414b865e996f 0x1b6636386d89973 0x15f435d4cbb80de 0x2d3c2968c84997b) (w 0x15142c74c858ce6 0x15bc35d4cbf8ace 0x1d36339874d1983 0x31c2661c6d5089d)))))) (q (q (q (q (q (w 0xf2a662c55f0aae 0x5042844cc783b2 0x1ac43e24cc989a2 0x11ec23e4ccb8a86) (w 0x1acc34c856088f7 0x7cc18a447d8d5a 0x984041878a999b 0x96a667c5f312a6)) (q (w 0x1aaa668c261005a 0x27242ea4cd38cf2 0x19fc09f832c99ab 0x285609f8a1499af) (w 0x1b3266cc1b913c9 0x14644b34cdb825a 0x3ee06280fa92cf 0x33762b685670e95))) (q (q (w 0x13c24c2c35d1309 0xfd408a8cdf8a3e 0x13c4015843a99c3 0x47c2774ce387ea) (w 0x31e62bf8c7899cb 0x185430985e90b95 0x178417888148bd3 0x184430b86ac99cf)) (q (w 0x150c35988a699d3 0x17946084ceb8c22 0x229a676c6150c22 0xeec1da8cef99d2) (w 0x1d2c3a08406876b 0x33c609f832e8777 0x5ba0d5c13d0355 0x1cc2679c16d019e)))) (q (q (q (w 0x2d5a67ac1370276 0x18446084b5780d6 0x15342c94c118c2a 0x33de43a87df0392) (w 0x33ac67cc1cf0b25 0x33dc4ad837718e2 0x129c608842f0862 0x16d42db865b18a6)) (q (w 0x1854308861304fa 0x118422e82f504ae 0x6dc0ab425788ae 0x95e2fb8256836f) (w 0x95c217c6c1114d 0x256e078815484af 0x1cc2675c5770b15 0x33de679816d027a))) (q (q (w 0x8e212bc257111d 0x16fc140833118c6 0xf0c1df8cee99f7 0x4fc1da8cfb02da) (w 0x2d5c12643bf8a32 0x2dec41681f30787 0x167c16683bf18e2 0x118412288150bba)) (q (w 0xefe12b845708ba 0xcb2677c13f02d9 0x229a5e2c32b178a 0xc0452d4cfb96ba) (w 0xf0a52dc5bf076a 0x205412b85dd059a 0xf0c0f58cfa8787 0x11742308a5b18e2))))) (q (q (q (q (w 0x131458f43c388ae 0x22f446684fb062a 0x87c19881270afe 0x1ecc23782470436) (w 0x17741da82cd1322 0x95c0f983bf1156 0x95e1e1882d102a 0x228c1dfc6c316fd)) (q (w 0x4540b7425784ae 0x185c26486808787 0x95a52dc3010c2a 0x271c195425785e2) (w 0x92c126821b03e6 0x95c2f48898938f 0x18c636a86308bd3 0x27aa56bc71315ad))) (q (q (w 0x175c4f5c33307fe 0x95c2f5889899f7 0x229c60387de99fb 0x276c0f585b699ff) (w 0x22e4196882d05f2 0x33b443a8c51024e 0xffc26388830c22 0x314630a86130b9e)) (q (w 0x12246738b57138d 0xed4166881518a2 0x228c12b889919fa 0x11742308c710bd2) (w 0x16d2244c2f108ae 0x9f42f4c5b718a6 0x174213ec6150c22 0x95c44c86130c2a)))) (q (q (q (w 0x7cc2db888e938f 0x271c10d824703d6 0xbc440a8611059a 0x9f444749c78c2a) (w 0xc2c17889c719ce 0x95c44c85cb1146 0x22aa13ec6130c2a 0x5924e3c4ff0afe)) (q (w 0x33d44914b57821a 0x33f413e49238e62 0x31462a1859284fb 0x33f42e783ff138d) (w 0x22e4093813f1106 0x22641da86150c26 0x9f4416848904ae 0x229c2b086b084af))) (q (q (w 0x184423084570c2e 0x4e4082816a84fb 0xe406883dc876b 0x43408083dc81a3) (w 0x25ea22bc1d502ce 0xc045d944898372 0x2ece1aa8c06938f 0xa0444788f70b6d)) (q (w 0xa0e30a86110506 0x23de30a86131571 0x13ba55cc94b0a11 0xd7467f4a6994d2) (w 0x339e308861706aa 0x1b5267ec1271891 0x6e41d84cff8266 0xa3c14985a89a03))))))) (q (q (q (q (q (q (w 0x176c608888e9a07 0xd401c819a9a0b 0x341e15b890a806b 0x25f2684c0f119b1) (w 0xd6c3894d0b859a 0x21c2204d0d86ae 0xbec17e89809a1f 0x288e2b28a229a23)) (q (w 0x210a689c6d50e89 0x343a12bc2571a16 0x7c41264d0f8a32 0x1b6636c806c9a2b) (w 0xcc268bc1d10b21 0x95c4554d19827e 0x346e07884de84af 0x229a68ecca11155))) (q (q (w 0x7ac18c49df93be 0x1cc40388cf69a3f 0x1ba60ed8ba50dd2 0x1f7a4efc5ff13bd) (w 0x12f426e4cf786ee 0x348e0788ac29a43 0xc42692c11102d1 0x14344414d2783e6)) (q (w 0x164409385650ade 0x1e8403581cf02ae 0x109421b84b9102a 0x1984253865d0c06) (w 0x22ac12b86110c26 0x10de01b8212884b 0x169a212c4250f81 0x1ad20fec5ab03fa)))) (q (q (q (w 0x1092694c5730c6a 0x932212c843085e 0xc62695c1ef05aa 0xfa42d54d2d81e2) (w 0x32c3664d2f83ea 0x3c44ed874b02a6 0x216c3038b4b15a6 0x21d467389269a63)) (q (w 0x1ecc4ca846f1a62 0x2dec41681f31322 0x22642cb848b1416 0x197c2fb85eb111e) (w 0x205412b86110c26 0x228c21281d11156 0x2db24c8c7c113be 0x564023802308e6))) (q (q (w 0x1ac05b80b90496 0x1e84294857305b6 0x129c25c85930b22 0x205442d86071322) (w 0x1f0421281d11156 0x131c49c8882808f 0x177c32f8899094e 0x184430980470bb2)) (q (w 0x22ac40a82570c2a 0x277c451842503a2 0x1c5414140478f82 0x3c4077882d16da) (w 0x277c451885b0c0e 0x37426c88750a96 0x22642a1815702b2 0x2de3098615098e))))) (q (q (q (q (w 0xfb459d84e110e9 0x3340938c610b2e 0x1d043668153080a 0x2cbc5b687030e6e) (w 0x1594294885b0c0e 0x2e62b788830ae6 0x21d46088b59111d 0x2e42a5846d08e2)) (q (w 0x226405b806700c6 0x15cc2b78883098e 0x164c2c887a10a52 0x180c32f84a70972) (w 0x95c30a86110c26 0x2e60e888ab0476 0x2afc001898709c1 0x21d4416854b0ffe))) (q (q (w 0x22642ed8d050506 0x131c3d0806700c6 0x185430384b9016e 0x197c4ef88a310b6) (w 0x184430982570bb2 0x14a42b9856f1106 0x197c25385930b22 0x22ac0e880b90bb2)) (q (w 0x11c12b86110c26 0x2bca023c7c1084a 0x33b444740b7871e 0x109626286cc8173) (w 0x11ce09581310da9 0x14a630a86110b75 0x1d061c9838f0e21 0x14a41ae8a01111d)))) (q (q (q (w 0x43401b80390fbe 0x682294c04701ba 0x123422747c18142 0x27fe08d89fe9323) (w 0x29f467a8aad10e9 0x9f2500c301008e 0x11c1bc8c69118e 0x74c3d04a7d8602)) (q (w 0x2ab625384b90b22 0x122c4a482cf1955 0x181c1ca897d0382 0x223c2cb8b7510b6) (w 0x197c2f588990bee 0x184c12b856f155a 0x2afe45588150c22 0x210c53eca7d114d))) (q (q (w 0x122c6554abf957e 0x7044a48667162a 0x181c1ca8a2512fa 0x22642b78b7510b6) (w 0x22ac1808a0112ee 0x43c5924a01957e 0x28fc13e81d715e7 0x16443a88bd024e)) (q (w 0xa0455f8a011086 0x9f6455856f008e 0x242a140c6670b8d 0x2c542348a01890e) (w 0x2ef435d894906b6 0xe54650897d0382 0x15bc42d860716ea 0x9f613e882d1156)))))) (q (q (q (q (q (w 0x1644253842f0cc1 0x1f7c0da8590957f 0x1b043308963094e 0x95c3088613114e) (w 0x210c455856f008e 0x1fc5ab427d84fa 0xac415b85c696af 0x33b649e88a69823)) (q (w 0x210a67ac11502d5 0x7544b34d1d9a3a 0x1464210850a9a63 0x7cc44785bb0b6e) (w 0x1854308831103d6 0xbe413e8883008e 0x335c45c832d105a 0x9f44418047027e))) (q (q (w 0x33dc1e24d33902a 0x2afc12b81ad0392 0x2afe12b86110c26 0x1f7c67bc1b513cd) (w 0xf1428a837710ea 0x2afc3d081db0dd2 0xe2c69946e984ae 0x220c1c586e8957f)) (q (w 0x1ba668e804704fa 0x163c3ef854d10e9 0x5ac0d681d70a2a 0x1fc18980dd02ca) (w 0xcb411582f91246 0x220c1c5813f0662 0x34740238abf04fa 0x2ff2374c6e9105a)))) (q (q (q (w 0x29f468e49238a32 0x75c4f387de94fb 0x5a255fc047035a 0x34de0238d358a32) (w 0x34dc1db83bd19d1 0x229c4f1831301ba 0x9f44418d331156 0x29f441686e91a3a)) (q (w 0x9f44418047027e 0x5b455f88748dd3 0x11c28c808b1676 0x220c230845d0b06) (w 0x4fc68e86e904fa 0x1ba613e8883008e 0x279c3ef810f19d9 0x11c52d88750382))) (q (q (w 0x74c4b387a094b7 0x220a4b3c047035a 0x296e416827d14b6 0x184430b84bb1609) (w 0x11c28c86e494fb 0x14a4080873114fa 0x205443a804701ba 0x185c4b38ca28a53)) (q (w 0xd5413e88830c22 0x220c29486e9114e 0x1f7c453835504fa 0x296c3748ce706ba) (w 0x9f44418047027e 0xbe44d245299086 0x95c1158c9b04b2 0x404398804700ea))))) (q (q (q (q (w 0x220c02380dd021a 0x210c1ae87df04fa 0x6f4254890a8c2f 0x7542a287a1114f) (w 0x59c2c7859108d2 0x181c28c808b12ce 0x862303c04710b6 0x185c303485b8bf2)) (q (w 0xd5c1ad827d1106 0x339c43a835d0fbe 0x14a44218a5b0dd2 0x9f44418047027e) (w 0x2afc21783ce8a53 0x14a4374835504ae 0x181e253843a8a53 0x118422e85831429))) (q (q (w 0x14a443a80470a2a 0x349213ec27d1106 0x15dc455445d83ae 0x74c607427d84fa) (w 0x261433889a088c3 0x220c2b88aac8a53 0x177c44c865f098e 0x18543088613102a)) (q (w 0x228c13e85d904ae 0x248c441461593be 0x1cc43ef85710202 0x8340e985290b22) (w 0x129c25c82630f42 0xa0c32f882d0116 0x30bc44c85db111e 0x95c308861311ee)))) (q (q (q (w 0x228c13e85d9008e 0x1972141c61513be 0x95c3088613085e 0xa0c421827d0bb2) (w 0x49c2b884fa84af 0x220a141c4bd04ae 0x11c12b8283027e 0x22642f080b8808f)) (q (w 0x228c02388751a0a 0x2e613e85d913be 0x226405c88f71029 0x228c02388751a0a) (w 0x11e13e85d913be 0x2e61d9835f0e81 0x13e412bc04b01f5 0x9f600384bd117a))) (q (q (w 0xa0e00e81f50499 0x13f2217cd131901 0x14a623986d50806 0x261c39d87411979) (w 0xeaa308c3d307da 0xce617f833f0672 0x13721a1c3430a61 0x19ca298c3e516f2)) (q (w 0x9d630782750e1e 0x2a3c378848d0c79 0x1e0459c87b3047a 0x19ca309cb490eea) (w 0x7bc52546158a5a 0x10fa30bca8f048e 0x6e98a4a 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,15089819494550180372486),(3,548888),(4,572007736049934361),(5,1805979735667294212),(8,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,702641815212294172),(26,66498963746517840032841861),(35,235),(36,468430992672219143),(44,959372835650085017),(73,99517144965253),(74,572004986868326432),(81,9445872506200004476960),(83,5476483349289677751891024563798022),(90,58830852235300),(91,69826370871355),(92,1000293939048362538834831081501),(94,7674552683927042113669),(96,62871263855893024783581320),(100,1044953874094424145),(104,896324638145159302),(125,163423802254450953630540414980),(126,14026522656),(127,51682348367887),(146,954862087519248519),(166,184665178586120209),(184,14905446628855839596585),(188,9224371956933029240979),(192,117110941851805),(194,6308888601),(197,8117535783463230546077),(205,66498963579883003948712076),(210,8634058129426028748932),(213,972895727750684807),(219,13745371881480),(222,4362461201),(225,130618134431408136),(241,222108194734179),(242,35738154827801),(243,213861857525859),(244,125359158239381),(254,722988418740655753939327975428),(255,10773348923201055662084),(256,10773348927599706152964),(272,1324083581899038726),(273,1324114368627269638),(282,127558852821167),(289,1139527815861141661),(290,981902380337037398),(296,10470162465),(297,13429698115552707969092),(299,175807434773135138068101242884),(307,972895727750684820),(310,2028429148107470266541763941597188),(313,5704802357),(314,14757877198009343049746),(315,1806001728584532012),(318,232759024658408804971605827588),(320,554003234286264358),(321,3837377657284981858309),(328,292766964148019217),(335,5132024096773881398442093855252616),(352,1067410293070250020),(383,1819486138784964626),(404,9335097462319832539309),(412,14905261974123822055442),(413,1153027620096835759),(417,36875705900513246224801843),(425,1126004373065261210),(437,1053948428361777309),(439,1053946228801650845),(445,139103925969056),(448,7084401004151520624668),(459,69827176415291),(474,7969961830870668173448),(477,262474119257666047147430658054),(479,2040001),(480,7969952820925654245509),(481,7969952794534355206277),(486,1153027619291521184),(488,80273342496835),(492,815235655193903188),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(501,1459212463857246212),(502,1459221259950268420),(510,1026937276964839556),(514,1468220762757849094),(515,1468229558850871302),(525,1035945575865442438),(527,125908847091925),(530,14647106653327127003140),(535,30830597092504843537399812),(539,810742502202318997),(547,1153060608197230779),(548,184724061036560),(550,1643869942170574854),(551,15053020595190753755202),(553,112709740839044),(555,534850246823776878918754173062),(556,113809252466820),(558,7969952812676565639318),(559,120406322233476),(560,35738288988177),(561,125908376821907),(564,6308864032),(569,15089828501747556081668),(573,1153060606586691772),(574,77380587570803638198042780),(580,69823350833177),(581,468430992672677920),(584,108312969494662),(585,972894629648466067),(589,68916741526723104842367124),(607,6107603012),(611,1071984270166999255),(619,1040445876421034120),(620,120960709206164),(627,127008022667411),(656,977398225181523992),(660,1012666085185398941849200246788),(664,3837377684775725842509),(672,8560158544446727987336),(693,69826371084375),(701,50033618206745),(704,1827030),(706,1031423831812808851),(707,105011884277854),(708,17248010304),(716,139101979811997),(718,15436906723),(722,2064479),(741,1121527164670107874),(756,71335183677961894102401192),(765,16711983319),(771,972886384317628497),(776,172881721430961815231621886025296653942788),(777,8275535115753624878835909282635817),(778,441403896880578610),(779,172880724449120223613434894247043149406246),(781,200118431940684),(782,200118431744044),(783,1639370194458083372),(790,9335097462319832735940),(791,9335097462319832473764),(792,30830486412040401280090116),(797,1648378493358686254),(798,1648386740299874350),(803,131407076245678),(836,139104932790465),(843,1819523526945357882),(863,972895730300928153),(867,1751936540138848260),(868,47834460495901),(869,1769950938648330244),(870,1787965337157812228),(871,414377898519330836),(872,1751958533056086060),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(876,19948161548430509430849540),(878,3318025),(879,3350793),(880,16912187424),(881,141304223744064),(882,118761685926023),(883,3318031),(884,614088385079247600375594942600),(885,7932982731997319053328),(886,12839352759550854438940),(887,292768064599228445),(888,544992186539229222),(891,3350811),(893,3252517),(895,3186983),(897,3252519),(899,3350823),(900,1769972931565568044),(901,32038858743756181790359570),(902,1783483730447679532),(904,1819512527466643500),(905,1842030525603495980),(906,544992186538844167),(909,127005338443912),(910,1769946542883889170),(911,14352044320389790793794),(912,14499618272979467206722),(913,14794766178158820032578),(915,3219773),(916,1062977070912282837),(919,3350845),(922,3837377657284981891077),(923,3252549),(924,3285317),(925,3318085),(928,14905541226988472623148),(929,3318087),(931,14942340130748496445506),(932,1053969319149797526),(933,14610298737421724516418),(934,8113236217891314339589312540524594),(935,1837537925454839866),(936,77380587498732848476881044),(939,21103644601263457654040081686669410348),(940,125908511531156),(942,103912372183072),(944,1040440378728259720),(946,3318109),(948,125908511531215),(949,80273342496875),(950,756685010740740136),(952,1026900988382969956),(955,954843394345042004),(958,864771401797632064),(961,138548264091780),(962,80273342496894),(963,963850593599782998),(964,1035908187637710950),(965,684627416702812184),(966,810728206269186100),(969,130857387729111),(972,553978492321488944),(973,657604719426961424),(981,127006881996969),(985,544994935452770340),(986,3984965149811403989012),(992,4462635249165255850931743397904516),(996,1040456870329131143),(1000,1777731),(1001,864775251229179968),(1011,66498890031610683836121220),(1012,292768063391211537),(1013,9445795942810135167150),(1014,51682750996505),(1015,3984965149812410720297),(1016,468429892288651341),(1017,70126110225840184721842312),(1018,1035953266741813289),(1019,972895730300788883),(1020,1040449725516685462),(1021,9445872502351713779744),(1022,1139516820744937641),(1023,15053020596840490975298),(1024,3837386693623106936873),(1028,3837377668281373466665),(1040,2150098844208105591415719610859524),(1051,2150098844208105591415721020260358),(1062,1031443076219535496),(1064,8412530547011919970441),(1066,1117012568181407864),(1068,108312164229252),(1069,8596993480850920480900),(1070,1116976830361927800),(1071,1044962122311188649),(1073,1116972980930379896),(1075,76169411000695342704590996),(1077,14942159953224739758086),(1107,2150158271677700482956648545353745),(1113,56630687973455),(1114,5132068674705623946038599567777845),(1115,382835107532316694),(1116,12752167062),(1117,846776247090651269),(1118,51682885672982),(1119,69825297276990),(1120,8523332619641111781512),(1121,5839044633),(1122,382838957232504857),(1123,869294245831483545),(1124,1076464776492998806),(1125,1071984270166614182),(1126,51682885394454),(1127,1130524467246309524),(1128,50583374045204),(1129,972894631594459269),(1130,972894631594729605),(1131,130304208306228),(1132,130306355789908),(1133,495453140528439366),(1134,977386680309416000),(1135,119307280253012),(1136,119305065365528),(1137,8117540287063797440665),(1138,51682885673030),(1139,17181909208),(1140,1049444273005002792),(1141,1139538264443338948),(1142,977386682524008512),(1143,1062975421309026473),(1144,1040450275608510614),(1145,572017632124526614),(1146,1139529467276443853),(1148,999917878961684615),(1149,9261116804849248575636),(1150,1053948428160475305),(1151,972894631258988692),(1152,1153027620096778400),(1153,6198795141428650868776),(1154,9150274193224595308596),(1155,1153060608197492924),(1156,689132665060360244),(1157,262470492037476332793191841836),(1158,97867877499015),(1159,103366241001619),(1160,117110606307475),(1161,972895731106570393),(1162,1153027620231151785),(1163,118210855846020),(1164,11946606655),(1165,9445872513898734166197),(1166,1153060609606778941),(1167,990910129817165977),(1168,104464947265671),(1169,968366838886088852),(1170,7305671843998910709895),(1171,69823350931488),(1172,9445872513898734067869),(1173,77380587561800835915980974),(1174,9335025395928627650708),(1175,12617949332),(1176,8634058124478226407589),(1177,1053947328648847525),(1178,1153060606586618013),(1179,119307280253014),(1180,69824827490336),(1181,1040440926672175236),(1182,139100368904340),(1183,1153060607123431581),(1184,104465350074518),(1185,1044941227764777096),(1186,1153060607592603709),(1187,47834460618772),(1188,8523571262),(1189,14161330326),(1190,9335052421375286984858),(1191,9445872507302470000816),(1192,46733808001044),(1193,127005405552775),(1194,131407076188334),(1195,9445872504002324045993),(1196,127008962699430),(1197,382835107062530056),(1198,84122774044798),(1199,1044941227764793480),(1200,106114214838408),(1201,9445872482559699689625),(1202,1017935026519163058),(1204,70125667413844441306439700),(1205,972865490711134353),(1206,7969714102104837128325),(1207,1044961022799683748),(1208,382838957635182617),(1209,16712007893),(1210,45633759518740),(1211,127005539770518),(1212,6308986945),(1213,69823350833184),(1214,8523358256),(1215,1182079707477549035912689670677829907248103428),(1216,2150190453584585897409895756611588),(1217,1139539361270243502),(1218,382841706011574301),(1219,262473514794756239832709087236),(1220,12148048020),(1221,69824827506758),(1222,69824827531334),(1223,1139539361270186141),(1224,123314529255307582965866562),(1225,8523481120),(1226,3837386660635610390535),(1227,138001528119390),(1228,3837377660034230853670),(1229,292763116058705949),(1230,139100368904325),(1231,1031430430090764457),(1232,46734747541533),(1233,109409930502229),(1235,1153050160420618397),(1236,30225949706249592599789572),(1237,5838675976),(1238,97311141625888),(1239,810733700538114069),(1240,14026506272),(1241,1153027620096827559),(1242,1677885448),(1243,8523579424),(1244,184665178586136593),(1245,314473646127153998484904353836),(1246,83015275585556),(1247,81919790981188),(1248,12617949348),(1249,1017928977325973682),(1250,9445872504002324045969),(1251,8412674663849263308932),(1252,8634116660276118233255),(1253,125906699329709),(1254,554002134774620228),(1255,1031445275242807444),(1256,17249017982),(1257,8560149533948669903012),(1258,1139538264443338916),(1259,103366241173637),(1260,99517749108884),(1261,382835108740366361),(1262,108307600261140),(1264,105563585519641),(1265,69825297104947),(1266,47830903496724),(1267,51682751021085),(1268,5838675988),(1269,7342659923133277651031),(1270,1121523866068074703),(1271,14966030368),(1272,1040450275608494216),(1273,88516524711956),(1274,8560320698775009263749),(1275,69825163092000),(1276,238708374114467845),(1277,69824827408435),(1278,12751913011),(1279,8449599696438547423365),(1280,2251609936497483573855380341899308),(1281,76472970796820940367241384),(1282,117659019239464),(1283,137454121820307),(1284,1040437078246555688),(1285,69824827367449),(1286,141303956013140),(1287,972895731106496665),(1288,6308986909),(1289,14832377950),(1290,999917878962200729),(1291,6174728257),(1292,83018967040070),(1293,292766963879641105),(1294,76169411045732989051043988),(1295,6174728224),(1296,972895731307806868),(1297,122604070322241),(1298,69827176357953),(1299,69823350874141),(1300,13825794191),(1301,2040023),(1302,17181909221),(1303,633901773306308479369782558880),(1304,1153060607526084765),(1305,12886466733),(1306,117657945956485),(1307,12617949317),(1308,1126026365982359730),(1309,118761685827731),(1310,1117010915222388856),(1311,106115557138606),(1312,262471701406026817888745422864),(1313,16711983320),(1314,1026924081684324520),(1315,13356122247),(1316,9150431836805820104824),(1317,314470321470415540720478142508),(1318,69823350931481),(1319,16711999703),(1320,999919528296767638),(1321,1035943924047462534),(1322,7969808689242353901701),(1323,9445786914166779674781),(1324,1153050160420790432),(1326,972865490979594373),(1327,69826371108929),(1328,972865490711134341),(1329,138001327235220),(1330,127006345150639),(1331,8707854109071897624645),(1332,544758000333760900843413717028),(1333,1044962122310475847),(1334,1153060609606852796),(1335,9445777926760882086064),(1336,9445872482560035258516),(1337,968391031027835033),(1338,69824827531286),(1339,124807187701924),(1340,9445795929613512597664),(1341,6174728217),(1343,127005539614855),(1344,77380587570812985120686244),(1345,105565264199828),(1346,9298023808193663434908),(1347,1031423832416747653),(1348,16040476847),(1349,12148138134),(1350,9335183033458511675542),(1351,495453140528439334),(1352,11946737727),(1353,468430992873930790),(1354,2072825),(1355,9150233644881339097129),(1356,959375034069352613),(1357,33551602609418087808122896),(1358,8338788611661828890771),(1359,12752167047),(1360,1139539361538744494),(1361,1071984270167023814),(1362,7969952822021810364549),(1363,125355601207437),(1364,17282012711237326575327518455906025508),(1365,8560262111843518054532),(1367,99517144924293),(1368,950352440175247492),(1369,47833453633555),(1370,756688860172288040),(1371,810732055700734004),(1372,999917878961815702),(1373,990909030103941189),(1374,564567155771003225575670390932),(1376,743151119899574340),(1377,382843355748802580),(1378,77380587534779238151790760),(1379,869298093987987519),(1380,144131132672245765),(1381,6107602976),(1382,17181909161),(1383,119860593524862),(1384,69825095532573),(1385,69825095966752),(1386,981897982156210240),(1387,33551602663459632861003820),(1388,46731391868947),(1389,14831829024),(1390,743153319124181060),(1391,127008023158934),(1392,76473266007791356970631325),(1393,1787985130246430726),(1394,1153060607593251003),(1395,32038784983802034472189980),(1396,207993875794555023565875363844),(1397,9298118379386046660742),(1398,8781690634858913194150),(1399,7084364959959796064320),(1400,58830852235332),(1401,6678482550991350866070),(1402,959366236432547907),(1403,7969930302377627287687),(1404,141303888748664),(1405,9335025395928627847325),(1406,1153060607593193645),(1407,127008492937429),(1408,128655813984433),(1409,121501739794452),(1411,14647097636780345917465),(1412,1130524467044843668),(1413,968356942811529342),(1414,131400163344478),(1415,633901773306326514661630460092),(1416,69827176046639),(1417,125906229469332),(1418,69825296998447),(1419,9445872513900009193649),(1420,12147933247),(1421,136354073288824),(1422,81915763957768),(1423,3099395315889445421062),(1424,4021795574921199894572),(1425,6174662688),(1426,761196308224721044),(1427,423386199231766547),(1428,4021795574921199894577),(1429,110621398517228527652814894),(1430,110621398422651286210592814),(1431,14610393321811133169730),(1432,32038895664264827462058000),(1433,3984965149810598518789),(1434,32039854998555396720312336),(1435,4021732513529488326700),(1436,200118431744049),(1437,122060220833942),(1438,1139542110049312935),(1439,8523702366),(1440,138552894742660),(1441,66800973678358627643179140),(1442,6308986905),(1443,1459212464192790532),(1444,468430992873758767),(1445,382828510462550021),(1446,486445941273698340),(1447,262473817100029646078455365636),(1448,1153027620096704657),(1449,106115557138460),(1450,139101174407316),(1451,6235720159176139391109),(1452,486445941273698372),(1453,1040453574210543766),(1454,139101174407332),(1455,869294244891885596),(1456,70126110225840184721735812),(1457,1044953874094497927),(1458,12148064406),(1459,1044953874766020741),(1460,468429892825489444),(1461,70126110225840185393381574),(1462,17614157431096058850378155918396276740),(1463,17247526976),(1464,7969952822025031950483),(1465,69824827531289),(1466,69825297129531),(1467,122060287959175),(1469,1026920226614485017),(1470,2040021),(1471,2097401),(1472,3837386693622905561120),(1473,8560081976655523119113),(1474,468430992672694351),(1475,1022438075987951764),(1476,104465551450281),(1477,454914145603756037),(1478,140754200223897),(1479,17181909205),(1480,51682751291421),(1481,846776247694631065),(1482,972877036053012613),(1483,1153060609606852828),(1484,1153060608197492955),(1485,972875386315767943),(1486,16980582616),(1487,999917878962176153),(1488,104465349918855),(1489,1153060607593250989),(1490,7969961813278951940243),(1491,950343643813716100),(1492,6678527591384127406120),(1493,1157564203729944616),(1494,972865490711117959),(1495,1044943978355556433),(1496,1044928033289609351),(1497,9335178530960543293501),(1498,990912328840544404),(1499,1044961022799421613),(1500,17181909223),(1501,5839126560),(1502,5839126593),(1503,1062977070912282788),(1504,972895731307823254),(1505,16980582629),(1506,1035932379846656168),(1507,2211040168855196347782115659120706),(1508,257522057164271571865268944962),(1509,968358042658701438),(1510,756674014751826021),(1511,16712007895),(1512,1153027620231151791),(1513,117110136447109),(1514,1031423832416821381),(1515,972895731307823239),(1516,1044931881915711623),(1517,1126026915805282482),(1518,990910679573217413),(1519,887312492832915590),(1520,238708374383042582),(1521,29139004497942),(1522,66498779337639292866560134),(1523,1062977070777917636),(1524,46733807820825),(1525,572004987136647197),(1526,990910679572783237),(1527,1071984270166999247),(1528,544991084745760809),(1529,1031427680908943508),(1530,8523538499),(1531,139104932765849),(1532,70126147096801536703266948),(1533,9445872506202152771741),(1534,972870438513459348),(1535,71637415128356456358346950),(1536,981901280825409620),(1537,9445872513898734166173),(1538,1031443076219551892),(1539,9335178530960543547549),(1540,9445872513899807908013),(1541,972895731106570390),(1542,16980582631),(1544,468430992672546863),(1545,16711491737),(1546,81917643235378),(1547,139102651064525),(1548,9335025395928627650713),(1549,1139528917520195737),(1550,1044953874698895496),(1551,1153060607593439420),(1552,1753183),(1553,35738289143833),(1554,9445795942808658911401),(1555,14362050592),(1556,1031445275242569881),(1557,968373436022988947),(1558,990910679572709523),(1559,1044931881915850887),(1560,8560262142083242205337),(1561,1071984270166909094),(1562,1031427681311695017),(1563,8412580093755452072068),(1564,572013783364051023),(1565,1153051262549876912),(1566,1044931881915957401),(1567,1062977070777794597),(1568,35738289143837),(1569,65289927291495658212761735),(1570,16980582569),(1571,4362584124),(1572,97867676172351),(1573,1044962118485704840),(1574,972865490711134343),(1575,118757994471559),(1576,14831714336),(1577,887308094182588581),(1578,35738154827793),(1579,1044961020786090148),(1580,9334917296341484306460),(1581,752158319288533062),(1582,16711983257),(1583,959366238378950809),(1584,88859885128367218314510342),(1585,972895727280791687),(1586,14966964429),(1587,98410317651988),(1588,1139527816666587289),(1589,1139548160517439581),(1590,1139540462862344349),(1591,21103746035597721608254844369900052517),(1592,981897982155882520),(1593,77380587633866128682901678),(1594,959359640101134484),(1595,6308888593),(1596,69824827506713),(1597,51682885672985),(1598,720660063086346385),(1599,9445872506202622533789),(1600,1468229559052197894),(1601,5839167510),(1602,94294077202159563629329497809289752055072775804600324),(1603,9150292209824074612856),(1604,83019436843090),(1605,69824827367446),(1606,1121493075581255816),(1607,1031423832416788613),(1608,12876304794493026664514),(1609,9482671414907495653540),(1610,76473782525615021933346884),(1611,105007723020320),(1612,106114818891945),(1613,118209446748295),(1614,292749920375586836),(1615,8523522077),(1616,8523358268),(1618,2150165702038314504837535380291612),(1619,14967087310),(1620,17614096561584327188230061121174118446),(1621,17614177713505662133109212935650394144),(1622,51682885648391),(1623,1071984270166507670),(1624,8412679160296561352741),(1625,5132034008152693178367945173344406),(1626,9335183033457907671190),(1627,5132029054881378762328559108464790),(1628,1071984268623061157),(1629,19948751844240868136501252),(1630,572017631654699070),(1631,50033618231328),(1632,69826371051582),(1633,262470492037476332790507159556),(1634,9335047910074916995096),(1635,77378373754336014173970577),(1636,122060287959187),(1637,9224434989731129565208),(1638,454892702778335252),(1639,69821960097858387293913112),(1640,1044931881915957381),(1641,1153060608667254963),(1642,589330189420618157237992784041),(1643,118211661512857),(1644,47833118089236),(1645,14647012045846229434372),(1646,14610298740171107565634),(1647,990909029164458132),(1648,120960574496901),(1649,8117540287063663362181),(1650,8117526774614708363397),(1653,8523579472),(1655,972895727750684808),(1656,118209446723737),(1657,972865490711109768),(1658,7969952790685863182469),(1659,6308929565),(1660,50582903791633),(1661,589329282504707858800415850583),(1662,97867675459607),(1663,15089828501747421724676),(1664,35738289045529),(1665,468429893160902701),(1667,2251609936497372893390938420232236),(1668,391859901187923993),(1669,11879309377),(1670,15089914069593136472110),(1671,8560257638483614703761),(1672,2150190453584401461496005454520324),(1674,3837161484502867968005),(1675,51682415747097),(1676,118210252030105),(1677,414377900465627161),(1679,90713736257556),(1680,50583374045252),(1681,382843355748802585),(1683,454896551270432809),(1684,69827176489039),(1685,3837377666631099293704),(1686,382838957232390169),(1687,3837377684775725506565),(1688,7932807100959311429777),(1690,968361891083763860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755963,get4 s2755963 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755963 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9d2387cc8109f1 0x15143a542758c1a 0x13e4234858f0906 0x206a398c4bd0b22) (w 0xde462c47a19416 0x19ac1a182fe8fbf 0x93415482228687 0x11cc3ff48158492)) (q (w 0x1360268248905b 0x1ad2421c57118f5 0x26a243ac6b10d1e 0x119c2c9488387a6) (w 0x1f92447c7ff09ba 0x92a44cc907070a 0x224a100c2490402 0x844d448a396aa))) (q (q (w 0x223e447844e9157 0x2e60b880b90761 0x1caa47bc35d0631 0x187213bc36504ee) (w 0xbfa395c3190526 0x7dc18c42ff8da6 0x14b44c8496786b6 0x26463a086b90d76)) (q (w 0x7bc12349a58da6 0x1c144c881710446 0x184c19c470596ea 0x19cc06586d30daa) (w 0xd9c1d543398b2e 0x88c13782650562 0x205403682db048e 0x1c9c38386df0b42)))) (q (q (q (w 0x32c39f87450ce6 0x1c19c8631080e 0x8f454743398096 0xeae594863d0f66) (w 0x2af2203c0770f05 0x26a2393c10f06ee 0x43c49e49918266 0x269252dc7cf13bf)) (q (w 0x194421c49a58daa 0x150c66589290ca6 0x1f142a687a9070a 0x5c42e186169253) (w 0x1ad424687470776 0x1c5ba89290d1e 0x1f1c3d8854507fe 0x135434187af0a4a))) (q (q (w 0x13e4025884309e6 0x211a53ec8bd097a 0xe9c65e4a5b94b6 0x242c241848d0b22) (w 0x242a556cb75059e 0x1c3255fc401043a 0x32f41c98ae395c6 0x92c55f83bb091a)) (q (w 0x296c5ba8d2b155a 0x22f425e84f90096 0x2ab2582c54d0a8a 0x31540364aad85aa) (w 0x1ffc55f86df1a06 0x1c2cb84010c2e 0x1b7438246178a8a 0x74c1c9806d0dbe))))) (q (q (q (q (w 0x120c2468591197a 0x2dd455686170776 0x12f427c804b14b6 0x2c142a68545117a) (w 0x19f4199406d800e 0x17ac65e85d30716 0x2afc1dd8829091a 0x49c695824b0436)) (q (w 0x13e402583ff08da 0x1d843ca46dd96ea 0x20a4241859103a6 0x1b7403086170776) (w 0x1b440e8b75155a 0xffc23683e3000e 0x22f425e84f90096 0xeaa036c3e90a8a))) (q (q (w 0xb3c3a383bb0efe 0x185e4ef87e48757 0xeac36ec4831779 0xcf43cc46df800e) (w 0x1c3a383390d2e 0x296c36f83398dba 0x12f427c846d0096 0xfa42a68545117a)) (q (w 0x135c414469780da 0x1e5445980870972 0xce41ff82db0756 0x29f40368697103a) (w 0xf8c421800707d2 0x12f427c804b08da 0x1b62a68545117a 0x1c19ccaad12f9)))) (q (q (q (w 0x1f1c3d8854508da 0xce21d5c4bd09f2 0x12f427c846d0a8a 0x296c40e4339800e) (w 0xeac2a6833909af 0x93416d84ac8673 0x1d4c0108029177a 0x11b4003871f130e)) (q (w 0x212436e83ab8a8a 0x13e4421806d0672 0x12341dd406d897a 0x2d4c2cf8a028673) (w 0x15342a187af0f8a 0x12c67f87fe8d2f 0x123458c8cbc8dbf 0x12f427c81270dbe))) (q (q (w 0x1d2414d88748e0b 0x20a465e838b078a 0x49c36f88b3091a 0x75c2a184bd09f2) (w 0x20c42a687cd06fe 0x1c34b8705008e 0x1c9a14dc8bd1086 0x1f1c41987e503ae)) (q (w 0x210c2cf83e90536 0xa6e036854d0a86 0x1c27c804b1321 0x12342e183ba878b) (w 0x86c198838b0d76 0xf1401080290492 0x13e40258007024e 0x1f9418088c6878b)))))) (q (q (q (q (q (w 0xf143e388330a9a 0x22f4421806d0536 0x1b62a2846d097a 0x20ac45289df0fb9) (w 0x13842a6806d0f7e 0x1b642184bd09be 0x1ffa14dca5b0f61 0x11c54643c58daa)) (q (w 0x1b7e11b85d28d2f 0xf2635789970791 0x1c1634785870659 0xcb41cd839d0509) (w 0x1b041e44727808e 0x1d4430c8adc8793 0x9412647518d66 0x18343394761803a))) (q (q (w 0x185c3e347998c1e 0x26460938b648fbb 0xc62168c2d10e19 0x278a4cbc1ed06b6) (w 0xc5418c824d0746 0x11b44d280210052 0xc624d2c4e1132e 0xe5a501c1ed0516)) (q (w 0x2c5438643978d26 0x1a442274a5b9406 0x29f635d86b9091a 0x9343378d031155) (w 0x1c340f683150632 0xe5c52d8a7d0732 0x1b3426f84e108da 0x12f427c804b0daa)))) (q (q (q (w 0x1ed252dc007117a 0x26a4395c1f30e56 0x1dd426f84e108da 0x12f427c804b0daa) (w 0xdea546c007117a 0xbf4546437b808e 0x13840f983e9062a 0x15241b24a8d897a)) (q (w 0x1c0c3928815157e 0xaa4501870d0da2 0xc64124824d05f6 0x12c0f88021062a) (w 0x138423688bd09f2 0x20722a4c4bd09be 0x2d543d7429b8536 0x2afc38188148da3))) (q (q (w 0x1642556c2490e1a 0x2cd435d8abf8346 0x2afa56ec8b30b86 0x1c8455fca7d0906) (w 0x2b7440a87010e0e 0x152c1cb8aad05ae 0x92426e84bf162a 0x7401380250ec2)) (q (w 0x2cfc0038cf704fa 0x22f425e84f90096 0x120c23384ac8ec3 0x210c3b0806c95bb) (w 0x2c1645989868ec3 0x1a4e34983370d71 0x152c2a28b3f0775 0x1234308826c9633))))) (q (q (q (q (w 0xc4c58286931632 0x7c40f68a5b05fa 0x22f427c804b000e 0x152c2a284e11342) (w 0x2cfc25e84df151a 0x26942a48a5a84db 0x137c136831505fa 0x13e40258b3f000e)) (q (w 0x1ffa136c8bd097a 0x152659f854b157e 0x18460d1846714f9 0x152426e858f0b16) (w 0x2cfc003826d0006 0x22f425e84f90096 0x26a2136c8430ec2 0x11b400381f103e6))) (q (q (w 0x1b6412647618096 0x1b4c3868171037a 0x269602580070d9a 0x1b9c225852f014d) (w 0xb6c1d183a9155a 0x92412682a902e2 0xc6417d89a50042 0x1c4cb8761062a)) (q (w 0xb42053c04b08da 0x17dc2de42d185ae 0x1b6412443a38c42 0x1b3438682d10552) (w 0x1b6440a43a9800e 0xe341c8870c8a5f 0xac415981a88dcf 0xab415581a88567)))) (q (q (q (w 0x91a156c2b3048e 0xace00389810752 0xeca1d4c61b0529 0x6a23b0c2d506be) (w 0x1b6415b82b90362 0x18c44c0824b151e 0x1b34386844b02e6 0x11b44d441b1800e)) (q (w 0x1d3215cc4df09c2 0x1ce41ab83a503ce 0xfb418985910e66 0xbf44598483091a) (w 0x13e405383ab0002 0x152c2a288bd097a 0x3452053c8a909b6 0x78a0f3c9a91156))) (q (q (w 0xcf43cc8673160a 0x1cec0f6872f06ca 0xfb418983150e7a 0x2ab2000c00105fa) (w 0x92417d82a91152 0x79c0f88a03062a 0x29c00089a91156 0x12c4d0800709b6)) (q (w 0x151445e84bd09f2 0x70439840018a96 0x31407c80a78d9a 0x12f427c804b000e) (w 0x138445e88a903cf 0x88a19ec4bd0002 0xc3c0ba8247055a 0xd040d442ad85f6))))))) (q (q (q (q (q (q (w 0xab4339874f068a 0xc3c137874c855b 0x1b64125824d0446 0x2c15681a3037e) (w 0x1b2c38086cd0de6 0x123c0f18007018a 0x31436988b3091a 0xab600384f90096)) (q (w 0xbec18782d10a5d 0x1c36587010d9a 0x6a40df82de85a3 0xd141a0826904de) (w 0x1c6416886730e9e 0x31436981e30d9a 0x22cc24782ad000e 0xc19e88a90ffe))) (q (q (w 0x151400084e101f2 0x13e402589a1000e 0x20f2000c8bd097a 0x119c2c541e386f6) (w 0x31407c89a904d3 0x1c00084df09ba 0x22f425e84f90096 0x20ca000c84304da)) (q (w 0x94124821b1322 0x210c45e827d003a 0x4036854d04da 0x6d4233858c84df) (w 0x9c06280071352 0x13e4013827d0096 0x210c25e88bd09ba 0x6137800100da)))) (q (q (q (w 0x137427c802704ad 0x95e00384bd117a 0xbf436a87750e55 0x138418a854b07d2) (w 0x9be0f9800709be 0x12f427c804b014d 0x269a053c007117a 0x11c3e387e503ae)) (q (w 0x268413685891092 0x9bc07c80e5014e 0x2d427c88bd0096 0x425e884303e6) (w 0x12c2268b38814f 0x2ccc12485970552 0x7401282831a5e 0x210c2a5854d04fa))) (q (q (w 0x22f4053806d0002 0x63a137c4bd09f2 0x1a540d880911a06 0x184c1a181730ce6) (w 0x320422784ad0b2e 0x9d40da858d0906 0x1d6c3a2800b0da6 0x9b4003804b0daa)) (q (w 0x13741f4827d07ca 0x12f427c800104de 0x1b445e80c51086 0x33dc12b4001814e) (w 0xd5468f8a808017 0x132036c621120e 0x13609a84fd008a 0x29e0f683610631))))) (q (q (q (q (w 0x4dc0b9c13b0f05 0x6c633a85b4831f 0x9b62cd85e30b69 0x1d22137c0470509) (w 0x11c4c74275808e 0xa0e023836e84fb 0x295a142c04706d5 0x11c52c42ad808e)) (q (w 0xb7e023893285a3 0x260a187c0471541 0x11c008433d808e 0xd060238a2e8023) (w 0x521a1c0471255 0x11c00b4015808e 0xd160238b0e802f 0x269a1b5c0471601))) (q (q (w 0x11c0d2436f808e 0xeae0238c72834b 0x2b82226c04711f9 0x11c498448f808e) (w 0x16360238cb28a5f 0x2722309c04719a9 0x11c65a4695808e 0x11e0238cb68db3)) (q (w 0x611d85710001 0x1e0a380c0110f19 0x543c44719802e 0x1eb2398c011002e) (w 0xc92399c0011086 0xe0606e80eb0702 0x23423a4c2e10509 0x54380474d81ba)))) (q (q (q (w 0x81c62b4701802e 0x11341e6474f8bf2 0xf36480836d061e 0xf2024c04918c1) (w 0x11427e403d812e 0x1e6623981570daa 0x1c62459c6030879 0x1c4238cc011002a)) (q (w 0x16f247ec35706b6 0x16aa495c5f90c42 0x6bc0a949318b2e 0x260e1f484e09267) (w 0x263e179860304c1 0x9ba490c13b1241 0x9744c8c2e305d6 0x4bc5f149a58c06))) (q (q (w 0xc4c1ab8c84934f 0xfa42cb86cd05fa 0x4bc49949a989c2 0x280e10589c09393) (w 0xc94517c2030e4d 0x296609388bc94af 0x5642c880610c0d 0xfa44bf883e8c0f)) (q (w 0x23a625e88e90be6 0x137c2c781cb04ad 0x2c4684257897a 0xffc04588b28017) (w 0x2c9252dc4a707c6 0x234406e858f035a 0x2a362ab8ad494fb 0x29f645e812714f9)))))) (q (q (q (q (q (w 0x12b2547ca5b0b15 0xc23384830eb6 0x162c26e825703a6 0x12c003858f11a2) (w 0x95e45e84bd09f2 0x2a863e589df1005 0x4400b80150031 0x2afe09787ae955b)) (q (w 0x1e2a570c12f0f89 0x2c063d481070232 0xae2582c3011219 0xc3c1e34b0f8052) (w 0x2ce602782589633 0x9ba5bcc30912ed 0x31ec3e34c0f8736 0x15340054c558ae2))) (q (q (w 0x1f92005c8330fba 0x2c4584c578a9a 0x2e62a81470ae2 0x12f40eb89a10fc9) (w 0xdec4584c599092 0x3154424800b18b2 0x31662f6885e8017 0x1f92639c9770cfa)) (q (w 0x31ee06e80eb127a 0x95a642c30112ed 0x31540a3800b0ae2 0x328c26d85aa9947) (w 0x7ac642889f0b2e 0x24c190889512ba 0x315406e83011626 0x328e46880011036)))) (q (q (q (w 0x31542a686171161 0x51c0f346179946 0x185c41988bd18aa 0x2ef20f3c5710016) (w 0x22545d7c5fd175e 0x21a4200874b1352 0x11b41f1804b07fe 0x12f426f854509c2)) (q (w 0x31cc44f808b03ce 0x12f427c83ff18aa 0x185c41988bd024e 0x440d85710016) (w 0x200c5aa88188017 0x2ea20f3c0dd0002 0x594463808100ee 0x1f2c093810f03ae))) (q (q (w 0x1ccc2b7854d117a 0x79c00084bd09be 0x2a0f3c0011006 0x79c40246178afe) (w 0x1f120f3c00b0002 0x113a463c7b10da2 0x2b4c23484730906 0x15bc0a480ef0b22)) (q (w 0x374463814987aa 0x2c4c5856f117a 0x4bc46349a9897a 0xb060f582c0918f) (w 0x2d743fe858d0b2e 0x1f143d487bd0f76 0x4bc5a98a03190a 0x1df25d4c8bd024e))))) (q (q (q (q (w 0x2674083843f00f2 0x1ec442387cf11d2 0x231c1f180011752 0x135434184f30a4a) (w 0x262c02583ff07aa 0x1384236856f117a 0x137c2a685450a86 0x79c00584bd1352)) (q (w 0x2c2b788bd157e 0x1e2662c8788918f 0x246a4d4cb550fc5 0x982531c37914c6) (w 0x11341314abf9322 0x267e105899f0bfa 0x75c53e854d1351 0x6411589609353))) (q (q (w 0x2ea60eb8a7d0a9a 0x2ea2607c39d181d 0x26a4081811302c6 0x26a630b88c703ce) (w 0x2d4c57983c90fc5 0x22f42a1854d024e 0x185c4d4800b14fa 0x29f21e4c1e7118e)) (q (w 0x51c14d89a98a9a 0x185c46381e70792 0x75c4d487cc8793 0x216c13049a9903a) (w 0xdec40e485b84b2 0x20c40f388c71352 0x20620f3c3c90c2e 0x1ccc0008beb1542)))) (q (q (q (w 0x1b521e4c00b03ce 0x1e22463c0e301de 0x24f43ed478987c2 0x24f43ec49a9913a) (w 0x82c1d14aa19126 0x1b5422783e50f76 0x962579c3e3004e 0x18ea12cc33d057a)) (q (w 0x2fcc55042b7856e 0x2cc5d4c3af06aa 0x12b433381a90b56 0x1d54512839502ea) (w 0x120c3ff87210dee 0x136c0d680250b22 0x152c2a28b2501f6 0x2dd40628beb04ae))) (q (q (w 0x13e402583d5024e 0x79c30b88bd097a 0x95e1e481470016 0x32ac1d7cd03075d) (w 0x165c35d86371496 0x18dc6558ba897e7 0xeec1ca86bb17e6 0x2c940d685910906)) (q (w 0x13842368beb0a8a 0x49c5ba825711a2 0x12f427c804b07aa 0x2c0f38617117a) (w 0x194c45942578792 0xb1419e83ab0d62 0xc0449089250e0a 0x2fac3f180190116)))))))) (q (q (q (q (q (q (q (w 0x2344270854307c6 0x37408781030226 0x22f409383c904ae 0x12f430b84f907fe) (w 0x1ef212bc00b03ce 0x165c29842c5990a 0x1ea449e87c48757 0x138406e8beb0292)) (q (w 0x12f430b84f9117a 0x14c612b800b03ce 0xb14348840115e5 0x2c5058a250f8a) (w 0x49c1e480c507aa 0x22f425e84f90096 0x185c298825703ce 0xc043828928858b))) (q (q (w 0x13e41ff88bd024e 0x1a0c2798525097a 0xb144688a0b09aa 0x185c12b853107c6) (w 0x11a12bc00b03ce 0x209c143829506aa 0x2fcc30d8a4b0166 0x1e541ca86bb0352)) (q (w 0x94011877302ea 0x3ec3a386f703aa 0x15143ff85910f9a 0x6b461c8beb0a96) (w 0x22c63981651052 0x4401881f028e 0x12c1ff812716ea 0x138406280dd09f2)))) (q (q (q (w 0x2c26e8543117a 0x79c30b8831097a 0x282c3d7402384ae 0x79c12b8023004b) (w 0x136c53e40238016 0x33fa023c0011006 0x10043ff804b07d2 0x49c1ff8c731052)) (q (w 0x11c468881f117a 0x440184bd09f2 0x11e12b86170046 0x22c0238baf104d) (w 0x12f427c83e307fe 0x95c000880303ce 0x79c01286170046 0x2afa011c2570016))) (q (q (w 0x31cc4bb842b060e 0x1522023c603045a 0x39407c804b0daa 0x9cc45e84e109f2) (w 0x185c011800b097a 0x17e431081b08167 0x86412d40fb972e 0x24ec63941e799a2)) (q (w 0xb1652586ba84af 0xd6c65043c98e82 0x11b41e987470792 0x14c63488a248793) (w 0x16421e4c4010791 0x1aec3358313074a 0xeec241848d0d6a 0xf4c5ba85310792))))) (q (q (q (q (w 0xf26025846d09b6 0x1e5a2a4c1d706f5 0x164421e84b9037e 0xffc1f18a5b0c06) (w 0x4043c1461b8116 0x2c941bd80370fc6 0x10f42538591035a 0xbc43018263185e)) (q (w 0xffc1f1861b0116 0xf2409384bd1342 0x2c25e88bd09f2 0x186e05986170046) (w 0x22f425e83c909f1 0x73c04487969167 0x1ec447486070dd2 0xf8c34184f309aa))) (q (q (w 0x13e402583ff07a6 0x3f2374c8bd097a 0xdec3108bff035a 0x1f143d48c6d0c06) (w 0x15343748543025e 0x12f427c83ff0a8a 0x149400588b3117a 0x186c26a868309e6)) (q (w 0x185c05984db08da 0x2b7226dc0010046 0x1d6c2c7858b037e 0x137427c804b0006) (w 0x1c30b88bd11a2 0x12f401184db1a36 0xc4c14781fe89b7 0xf242a4880483ff)))) (q (q (q (w 0x1ccc00580b31032 0x1f2c30b88bd09f2 0x136c01184bd1342 0xc30840b38002) (w 0x137426f858f0b16 0x201c011800b0166 0x22f425e84f90096 0x2e30b800109b6)) (q (w 0x225a011c36b0795 0x182c10d822d0b8e 0x22f4093832f0c1a 0x15c4000800b1026) (w 0x12f4307867305f2 0xab2000c00b0c1a 0x2e0eb89010e92 0x1f0a059c30110cd))) (q (q (w 0x20c21e4c7e101d6 0x291c2e943cb988a 0x18361f1843c89b7 0x22b2307cc7b0f8d) (w 0x2fac3f04611927a 0x186e52c8a828c2f 0x13e21e5c3cb105d 0x52625e88bd0292)) (q (w 0xf7a374c93d1161 0x1cce2ce868101b2 0x186a3a4cb551159 0x1d6e180831f06ee) (w 0xc044ec87271505 0x22ce2bf8cf690cf 0x28fa474c3771091 0x430849259932)))))) (q (q (q (q (q (w 0x24a62b78a588c23 0x18440878b730f85 0x430b46118002 0x96618d82589277) (w 0x218a308c6111275 0x28d4091490d921a 0x1844457493b819e 0x63c54546118002)) (q (w 0x2e4c4c482830412 0x2966180810f13be 0xcac15e8b390289 0x296e1808283044a) (w 0xe7c55883e11385 0x8ac43381070232 0x24a445c8a8b065e 0x296a53ec3a10602))) (q (q (w 0x98252dc1070636 0x181421e86870cb2 0x18162cb85ab07c6 0x98432cc64d0ba9) (w 0x181444f85f10d0e 0x8ac523804f112a 0x270450181eb028a 0x41c18084f314b6)) (q (w 0xcbc11587848c0b 0x1ba408381190c0a 0x18441808a5914fa 0x29663478a248dd3) (w 0x1a2c130842b0ba9 0x8b447d873294b7 0x2fac00c4733844a 0x1f8a47dc1130206)))) (q (q (q (w 0x1a5c3404a7d97d6 0x48c101859d01aa 0xcf451b89c11406 0x8ac43388fb14fa) (w 0x24a46428a8b065e 0x23ee374830109aa 0x167434086a11599 0x17c452d46a18602)) (q (w 0x1e1454480d90d42 0x2cc1a3833d05be 0xc0418f8b130656 0x2c4c39989890412) (w 0x26241048301063e 0xd1c16f8c8c8167 0x2cc54f822b009e 0x2ce1808989063e))) (q (q (w 0x51406781130f09 0x44c51a42df819e 0xe8416f80b28d43 0x13cc30886e911f6) (w 0x3409d812285bf 0x2cc16f8733819e 0x1ba430883a109aa 0xcf450e42df91f6)) (q (w 0xe845194611863e 0x22e4545834704de 0x9bc54e878494b7 0x270450182030b3a) (w 0x8ac3088a5b146e 0x321445c8a8b065e 0xe8437488fb05be 0x29d445742df8602))))) (q (q (q (q (w 0x295a374c001024e 0x80c60748fb8602 0x23ec083890c94af 0x21141bb88bb0dd2) (w 0x1d6a374c3010002 0xc0418f88e90afe 0x43c49486048eb7 0x270452b877c8c0b)) (q (w 0x2a2c19782830456 0x41c08c86051172 0xb7c18086e90eb6 0x1ccc35088628507) (w 0x1d2427984d5019e 0x2502302c001108a 0x1a861ba8a3f181e 0x1a863508a2f1381))) (q (q (w 0xc0400088450c0a 0x49c53a80b28c0b 0x2cc577893a8167 0x2ce30284f309aa) (w 0x276451f8c0f1711 0x2492374c301063e 0x1a243c147498602 0x1d2451b812302ba)) (q (w 0x2cc37480cf0e66 0x211a059c60509aa 0x270c137415d867a 0x1df4101859d01aa) (w 0x57451b89c11406 0x2a2c45c8c850c22 0x1a84180832f0456 0xc0416f82830166)))) (q (q (q (w 0x17c4023868a8167 0x405983ca82bb 0x81e103862e8167 0x1742141c089131d) (w 0x89c13042df8c82 0x17e42db422785c6 0x18bc13743cb8c42 0x14061ff85008be3)) (q (w 0x18162f984130fe5 0xcf461a8a770be1 0x17f412f82630576 0x1e0a2f8c20b0116) (w 0x16aa308c07f00ea 0x10ac3d5462f87ca 0x80c137442b8e36 0x1a2618f83250606))) (q (q (w 0x8bc4a984130cb1 0x152c4c1897e8cb3 0x74425e8cbf0ade 0x1f341bf881c8d43) (w 0x10042be84f88dd3 0x1cce545833c8afb 0x1d2631183f10b79 0x13e21e5c59b0795)) (q (w 0x1fce21f875b87fe 0x10fc22184950835 0xfdc649826291d3 0x23ee2fc8083041a) (w 0x17f410683f70b79 0x24960148ac2921b 0xf72494c0011159 0x304c494493b948e))))))) (q (q (q (q (q (q (w 0x2cc07889bc92ff 0x260e4bf87c503a2 0x3c40a981310d41 0x22742c781d10166) (w 0x2194458815d0ade 0x25fc3e281d11126 0x24a462e89831252 0x57468487c482bb)) (q (w 0x127c21d415d8166 0x16862d084e0893f 0x24a4361815d108d 0x1a86387858a82bb) (w 0x1992387c9a10fc1 0x12f468d497f896a 0x24a40ae8acc9307 0x100c2008cc282bb))) (q (q (w 0x270e36088449253 0x218c4908c371761 0x2c945ab8a2f8202 0x171c3178a4a946f) (w 0x86451983310436 0x18be2cb859f03d6 0x171c2c7854b1495 0x2184317825f0436)) (q (w 0x180c2b7808b0002 0x163a2e3c5971292 0x171c00d86d50ffe 0x12f4023889b0afa) (w 0xd5c1ca81c10ade 0x29d40938133026a 0xe844308ca106b6 0x11e00080b30616)))) (q (q (q (w 0x11c0b5810d145d 0x22c1858a75024e 0x2cc5f587e10b3e 0x270c1d086030002) (w 0x2172023c15d0002 0x18322e3c00111f6 0x150c2ab84dd1636 0x163433a82068c1b)) (q (w 0x32841aa8adb0d62 0x18842b785fd0382 0x13822c6cbeb0fc2 0x18be18a82b90052) (w 0x1b04448858d1089 0x57402388910b8e 0x43e188af0002 0x137c1f4882c808f))) (q (q (w 0xec22c6c4bd09c2 0xffc30345c785a6 0x2cc68480468c0f 0x11e000815d1386) (w 0x9ba2f9c5f31895 0x23ee359882d8c52 0x167c1858603146d 0x22bc5f587e10742)) (q (w 0xe7a517c0010166 0x1a6c36c832d04f2 0x163c2a186af0cf2 0x28bc0d68ca106aa) (w 0x11c000815d115e 0x1c3a1cfc3a1024e 0x4517c4bd0016 0x15c4641839f108a))))) (q (q (q (q (w 0x43e180470166 0x32841aa87fa873f 0x2244023815d0382 0x22bc0008571073e) (w 0x28bc422439f8002 0x405987c3073e 0x2cc684839f808e 0xb7e16f826e8ff7)) (q (w 0x28be5618b0f0631 0xf3251bc01f0631 0x11c0ae89f393e6 0x2114059839f01e2) (w 0x9da023c0010ff6 0x57619b80b3851e 0x18a419bcc0f078d 0x3dc3f2439f85e2))) (q (q (w 0x295e2af8a8c948f 0x1fba52dc52311cd 0x1a1253bc6b30c32 0x26e253ec5ef0a46) (w 0x3c44f449b9839e 0x2a760e7814c951b 0xc6254fc0cf065d 0x26cc5e24ab186aa)) (q (w 0x29c41b4abf8656 0x20de0758932814f 0x24ce18c89450f69 0x10f24a2c63f0ba9) (w 0x1a643574acd87fa 0x2bbe29187ac95bb 0xdac579c63f0cc5 0x1a6434d88551636)))) (q (q (q (w 0x2c6c31f865a961f 0x2c3c6044b3990aa 0x16d42db83f118a6 0x2c3e2f2859b0c42) (w 0x1f0c25e85490e1d 0x1c3e54a80010a93 0x56c197823710c5 0x2d5418081130206)) (q (w 0x11c387882f0682 0x2a54000889b0f86 0xc2c587415b8b3e 0x226c0ad8891008e) (w 0x29c2387ca950002 0x11f2538c1d7021e 0x29c431085b507e2 0x1794387882f06f2))) (q (q (w 0x22442cd87c309aa 0x454a889b02b6 0x1c3e15d85d482b7 0x15220adc6c102b5) (w 0x1d345aa4549952a 0x29c43f0854d0e9b 0x8442dc4b0f8f86 0x1b0458745b987ee)) (q (w 0x2c3e54a8549105e 0x197434c863f0a5d 0x314c1be82ed14da 0x18842db85b507e2) (w 0x1eb42f087bb0b36 0x129c4ab4b898bb2 0xc241958c0f1272 0xdec0d6822d199e)))))) (q (q (q (q (q (w 0x1ef45c485d905e2 0x1f1c0ad8b0f0616 0x1a8400187449727 0x1aba350c4bd09be) (w 0xeec24686b50d1e 0x1a842a1854b0a8a 0x15bc4c588bd0096 0x30ec2974745897a)) (q (w 0x16d434c836b07e2 0x19044a7452f8b6e 0x1f2c2f0830f0fb2 0x1d124a7c37f0bb2) (w 0x26844a74745800e 0x12f43a2836d06d6 0x30f23a2cb0f02b6 0x2ebe1788ba9845a))) (q (q (w 0x1d125f9c44d04c1 0x2e4c0ad85d9175e 0x111c33a852e8e8b 0x1f6a297c62114da) (w 0x14bc1bf8bff9342 0x30262ec88110fea 0x1d14604800b17fd 0x2e4c587815b097a)) (q (w 0x2f365e688948e8b 0x22525ffc5d90a5e 0x19042f0865d0c42 0x17641b5830f1036) (w 0x2eba604cbff06da 0x2ebe44f8c090bb2 0x2c3c0ad8b930e8a 0x2e4e2f087ba8e8b)))) (q (q (q (w 0x304e41385e11005 0x6b461ac54313ed 0x304c1a08ac5186f 0x2c3c0ad85d90a5e) (w 0x190432e4c398e8a 0xc3c3108c3d86d6 0x30e41b683791826 0x1d14587815b0bb2)) (q (w 0xbc45d487ae9873 0x15345808a6298a7 0x6b44a989f70a86 0x314c5d482f11202) (w 0xbc43a2815b0bb2 0x82c1e549019872 0x1ebc0458bf28797 0xdf41b683790d2a))) (q (q (w 0x56c2ec8c391202 0x22cc3ed49018e8a 0x24043de882914e2 0x302444f47458e8a) (w 0x1d145d787c69203 0x9d20adcb0f02b6 0x10ba3a2cc0f026e 0x162c06280f50096)) (q (w 0x12f426f898b117a 0x2fca07ac54d0ade 0x1b040ad442f8d2a 0x1784297888c82b7) (w 0x8b44b04a638bb2 0x1efc53188130116 0x2a544508001112e 0x10ba531c6c102b6))))) (q (q (q (q (w 0x1b0461e442f8116 0x204c2f0888d0c42 0xdf41b6830f085e 0x176444b87bf14c6) (w 0x2a540ad88a10002 0x2b142a1874c82b7 0x11c217c549105e 0x10ba2a4c52f1142)) (q (w 0x228402385490bee 0x17742978890885f 0x1b243f045498bb2 0x303a3a6c2f112c6) (w 0xf1c3a6882f0a82 0x205c3e1808b05e2 0x56c21785d90a92 0x1eea217c6c1152a))) (q (q (w 0x14bc40745418a5e 0x11f423b86648a93 0x1f623a6c621120e 0x6b42bf874d13ce) (w 0x13541788963079e 0x2252531c0010bb2 0x135417889630e9a 0x17642a0854914c6)) (q (w 0x177c2ed86c10002 0x10be0ad842f0002 0x19722a0c6c90f51 0x18842a4cbf30586) (w 0x1f64226808b061e 0x1b241bf836d0f96 0x1764217837f0a82 0x2c3c00085db0bbe)))) (q (q (q (w 0x11342a4454182b6 0x200c46b808b061e 0xde41b685410f5e 0x176c2ef85d9085e) (w 0x1b040ad8b0f0002 0xcaa217cb7302b7 0x8b43fe8541981e 0x10bc45745498602)) (q (w 0x17dc297442f952a 0x1ff63fe8c0e8a5f 0xbf415c48d7878e 0xce435a4a6384e6) (w 0x19ac4c583e70a8a 0x251c31782b909be 0x239215cc4bd04e6 0x19e438243e787aa))) (q (q (w 0x8ec5b98bfe8e0b 0xdac4a748e58002 0x253e1bf836d0fb6 0xf9c00085df01e9) (w 0x23944a789010ade 0x2396000823b0bbe 0x235c41980f113e5 0x239440d48d785e2)) (q (w 0x24060ad842f16e6 0x24040ad8b7311ad 0x79e11281e691af 0x12f440189a10f95) (w 0xf8c58180fa9203 0x26bc4a7c4bd128e 0x113400085d903ce 0xdb41be830f1202))))))))) (q (q (q (q (q (q (q (q (w 0x235c472837906fe 0xae20adc15b085e 0x18bc33586b50b82 0x13e459f81310256) (w 0x9cc00084bd117a 0x56e360815a8573 0x2b521b6c44706d5 0x29b432e86990c7e)) (q (w 0x16d414e829708f6 0x18842cd85b70bd2 0x17842ef883d107e 0x67a217c5d90476) (w 0x6fc3e7858f0a86 0xcac2bf834f1342 0x8641838033006e 0x263c17589910f2e))) (q (q (w 0x20fc1168c4b04c2 0x176425e859f0bb6 0xce045881d0002 0x19943a684af14ad) (w 0x111c31089071322 0x176426a8033107a 0x421787b1100a 0x67e0ad8a95108a)) (q (w 0x22f417c8cfd13c5 0x15bc4a385a313b6 0x2114226c0f10002 0x251223dca9502b6) (w 0x282423d45a38816 0x10bc40e85db107e 0x56c54a88450002 0x253c41e447b833e)))) (q (q (q (w 0x4217880508f6 0x67c0788a95108a 0xcaa0cfc15b103a 0x9844c88349068e) (w 0x17643d8808b1412 0x20fc0cf842f100a 0x2a5442280010bb6 0x2824226434982b6)) (q (w 0x176c41f8349089b 0x2114000842f103a 0x216a1a4c15b152a 0x9f41c382e3044a) (w 0x18be4d087ce88f7 0x12f4310890d08f6 0xd2441e819f103a 0x10bc40287b10116))) (q (q (w 0x56c54a88450002 0x67c078894e833f 0x201440e8349107a 0x2a544228001085e) (w 0x67e0ad884902b6 0x23021a4c3f10c59 0x1754327834303d2 0x1df4209822f12a6)) (q (w 0x1c6c34481130206 0x8be40287b10116 0x198c114824f0701 0x2b54257863f0b46) (w 0x3ac3e78a31126a 0x93e2578af28453 0x2b5425a86270cc9 0x1a6434d8991049e))))) (q (q (q (q (w 0x1abc2a188d08703 0xe042cf822f0452 0x178440285db107e 0x2114000819f0bb2) (w 0x1f7a114c15b152a 0x20d4114822f81ea 0x211400085db033e 0x56c424815b152a)) (q (w 0x1904257865a8453 0x111c34c826f15aa 0x1c3a1c0c62114da 0x190432d865d083a) (w 0x16d41f88381067a 0x177c41f859b0652 0x26921c0c6210bb2 0x19743328b3d0862))) (q (q (w 0x29b419e837105c6 0x82c49585b70cea 0x20f43108381100a 0x211400085d90452) (w 0x67e0cf8a9502b6 0x9bc34a86450ba1 0x8a634c869b15aa 0xe0640285f10f61)) (q (w 0x178440280330f61 0x1132019c8450002 0x42ed883f0bc2 0x1c6c13e862e885f) (w 0x10bc3d880330116 0x176c4028589107e 0x211400084bd0bc2 0x56c40e819f152a)))) (q (q (q (w 0x12c19c88748067 0x262c45e85430a96 0xf8c1c384dd097e 0x166c3e785b50bd2) (w 0x8ec2ef883f01ea 0x17644208835097a 0x188454a88450002 0x15bc0ad8033107a)) (q (w 0x184a07ac19f0b12 0x1904171865f083a 0x1ac43e7827d06e6 0x8a469085430a9a) (w 0x81c2da83e307e2 0x211400085d90b36 0x201441e8621152a 0x2a3c26e422982b6))) (q (q (w 0x262c2e088750a86 0x56c4228001097a 0x67c2c4856f152a 0x19d410386d88673) (w 0x20f43108338840f 0x3d4114883f100a 0xae2114c15b0066 0x1b243e742b981e2)) (q (w 0x1ec4045822908f6 0x2a54422890d0572 0xcc41e8621103a 0x20140cf85890ade) (w 0x1df2019c15b01ea 0xc7c1978103046e 0x251a07ac3010fa6 0x3d20a4c56f0292)))))) (q (q (q (q (q (w 0x5243d887d30e66 0x166c2da85b907c6 0x20f42c4883f0c42 0x176442085e10bbe) (w 0x2a540ad88450002 0x1df207ac033033e 0x1a2408981030cb2 0x20143d8808b0e36)) (q (w 0x1df403c86048293 0x24bc64289d7019e 0x5240a385250602 0x20142ec84f309aa) (w 0x441e85db107e 0x20f42ed822f108a 0x2a544228001106a 0x67c2c480f50066))) (q (q (w 0x27844f3414982b6 0xe044e083850fbe 0x201401981490416 0x16242b7815b01ea) (w 0x33145724033833e 0x3d6320863f04de 0x1ab4662867513d9 0x102c1a241498d66)) (q (w 0x56e34c86a310aa 0x67e35985571671 0x25e2114ca7d0f8d 0x19d4357822f8a86) (w 0x1ea42b780f50b96 0x3d653e803317d6 0x1ea407a86290291 0x3d60198a7d17d6)))) (q (q (q (w 0x1a6c0a4c5570d5d 0x190431f826f10aa 0x21c30642b9926a 0x168c20582bb05ee) (w 0x155c58d88550cc6 0x18a415c815b0d5e 0x24d40cf89350742 0xcc25e8beb0fc2)) (q (w 0x22ba07ac0f50f86 0x9ba07ac0f50452 0x19d434d85cb0c82 0x2b6c357415b8c52) (w 0x28c01981d102b6 0x28e019856f03a2 0xcc0518d09105d 0x20cc2a189828147))) (q (q (w 0x346a0adc15b0d5e 0x56c35988330a86 0x3d405188af097a 0x1a6c11a88fa8147) (w 0x28a07ac6af0cea 0x7cc69640a38bd6 0x67e66c803282b7 0xcc5dc8ca1115d)) (q (w 0xec2051c0a306aa 0xfa436981710e82 0xd5c098812b09c2 0x56c0e8815306b6) (w 0x218445084bd01e2 0x1924320848e8453 0x116404b80a88573 0x215411b840b094a))))) (q (q (q (q (w 0xd3c0bb817b0666 0x218a04bc26f060e 0x2154209801b02f2 0x1c442d185d50da6) (w 0x189c04b82a70466 0x2184450869f0ca6 0x19d411a40978d7a 0x682054c6b1091e)) (q (w 0x1e8a04bc19d012e 0x321c04b81d508c2 0x1604183832f046e 0x1af4457839509e6) (w 0x2a4657823304de 0x4d409985430572 0xd6c1ab89f7024e 0x1f8465081c114ea))) (q (q (w 0x22bc11487c317d6 0x25e35e80331122 0x1b4c054c17112f9 0x328453a8357026a) (w 0x1ac20bcc0e501f2 0x7044fb854314b2 0x22bc04b86290066 0x1af441786bd0bd6)) (q (w 0xd5465040978146 0x1af44578097033b 0x2fba04bc0330146 0xaec32e40a38c7e) (w 0x8a62ee8b4c8343 0x22ba0d0c2c30341 0xbf418a42b9952a 0xd6c1ab82b30577)))) (q (q (q (w 0x165c0f985ab07d2 0x5c44cc42b38bba 0x4c409589810da6 0x56c0a9835b06ae) (w 0x7cc2d583e903a2 0xaca0adc5dd0b2e 0xcc25e898b0096 0x22f4019815b1942)) (q (w 0x228401981790ade 0x224441782b910c2 0x25e04b8a951136 0xa5c2db415b9786) (w 0x155c35842b38bd2 0x27742da42b98d32 0x188411786b10cea 0x15bc25e819d0bee))) (q (q (w 0x22840bc8033115e 0x20bc01988af10c2 0x2bba04bc09702b6 0x17fc35e8685151a) (w 0x25e04b88171006 0x19d434d823504dd 0x5e61aa880882b7 0x28ba117c5e3177d)) (q (w 0x7340ac42f78256 0x1940ab41cd80d6 0xd1617d890a8673 0x28521a7c68f1239) (w 0xc0464743738a2a 0xfa62fb87488703 0x200220ec5eb0b45 0x14541da442f8bba))))))) (q (q (q (q (q (q (w 0x28e2f580a2876b 0x15ea218c28d166d 0xf5431844478986 0x12961ea88aa889b) (w 0x261a2bdc1c11271 0xf541dd43d387a6 0x16061ea89288777 0x26621cfc6c1073d)) (q (w 0xbbc14f45a38bba 0xbbe59f89ba853f 0x89a2e5c385121d 0x9bc27584350866) (w 0x3415082150606 0x19fc27785b317ca 0x157418f86790d62 0x89e1c2811d064a))) (q (q (w 0xa7a181c0450949 0x2fac3ed429f8966 0x1acc34d882c894b 0x174613e85b38d5e) (w 0x181625786430cc5 0x176442f89a3115d 0x2a540cf87c28c1b 0x184e33a86b0833f)) (q (w 0x1734657462d8a86 0x17641168c730c1a 0x1734162889a8b9b 0x1fec4308a75024e) (w 0xd6c65f83951142 0x163c2a58ca106ae 0x20bc457857f0382 0xb1604b8a950066)))) (q (q (q (w 0x150c1f181b10d61 0x17362fb88ea8363 0x22bc16289df0c2d 0x67e0cf8033152a) (w 0xc52306c0770881 0x29ac35d461783e2 0x72c0e887a88c5f 0xcc1d0861a8c63)) (q (w 0x25c06e84f31842 0x18421e4097833e 0x59a322c1570c37 0x291c419407b80f6) (w 0x196662280968c9f 0x1a563de80eb0fb5 0x67c06e893d0791 0x89413043c98cb2))) (q (q (w 0x24bc1b8833d1322 0x3741e4808b0d3f 0x25c02385d9033e 0x11e16286591142) (w 0x204204bc33d0d11 0x67e3fa880f0bb6 0x12f44a381b109bd 0x6c602380010bb2)) (q (w 0x15bc4c581d10c0d 0x1f2c2f087d8858b 0x1eb21e4c00117d6 0x227a162c2c51726) (w 0x262a303c81b0bbe 0xeea32cc4bd0dba 0x12c350854b0a8a 0x1964350c4bd09f6))))) (q (q (q (q (w 0x196625e856f1316 0x2b3c15c864f128d 0x16d41f180a30692 0x42ec85e9053a) (w 0x1884117859b008e 0x21d424682ee8c9f 0xcc25e856f1316 0x2b3a351c6b10d1e)) (q (w 0x325236cc6990146 0x170452f46dd8c42 0x425e856f1316 0x8dc1ed82c48e1f) (w 0x2674292832f01ba 0x277c2e58301127a 0xf5409386591826 0x15bc4c58b3f09f6))) (q (q (w 0x12f426a84f30792 0x40cf85bf0d06 0x1eea162c0470066 0xb145e643c99416) (w 0x1b72162c0470002 0xf8c194833d02b6 0x166c11a86210b6a 0x193e32782c48653)) (q (w 0xe1436e83490db1 0x193c26e854d0fca 0x12f42cd85b507c6 0x188402380010bb2) (w 0x119c441464f858a 0x432786068cb3 0xa74351464f808e 0x150c11785bf050e)))) (q (q (q (w 0x166c2da83e309ba 0x42ec82c50c42 0x1376023864f097a 0x166c26e83290bd1) (w 0x42ec82c50c42 0x20a2194c4bd008e 0x424685c10d42 0x19f419644dd87aa)) (q (w 0xf8c14e86dc8d47 0x1a8c2da85b70bd2 0x1aec1c586210e0a 0x262c16285d909ba) (w 0x15bc27d8127167e 0x12f432780010652 0xc6c0d846d9808e 0x18841d1886701ba))) (q (q (w 0x15bc27d8127058a 0x1cce36c84bd0c9e 0xe144d485df0f95 0xf8c4a386dd01ba) (w 0x2fac16287050e66 0xca42b784fb024e 0x12f4019864f0002 0x17a2162c6d9008e)) (q (w 0xca62cd822f053a 0xe542bf862f09f1 0x13e424186a08c5f 0x21a44198c21177a) (w 0xcc25e84f31152 0x176c44f464f8b7e 0x176c41446a1912a 0x120c1dd46d9904e)))))) (q (q (q (q (q (w 0x2b2c27c8cad08d2 0x225c2b881c1177a 0xeee00084bd0bb6 0x11c000864f0d41) (w 0xccc1c586ba8dbb 0x174c2ea867d0c66 0x262c27d83ff024e 0x49c4bb47338ade)) (q (w 0x15fc31784fb0cfa 0xb1400085d9097a 0x15fe02380330dba 0x15fc1dd870f1115) (w 0xeee02380330dba 0x42ec84bd0c5d 0x95e42c82568aff 0x166c019857f0c9d))) (q (q (w 0xbda2bfc0470776 0x5640a983550082 0x12f407881d10362 0x6c601982730b3e) (w 0x81c2a1847b0d61 0x49c2c7890d0116 0x1f943e388bd0382 0x176401984f31842)) (q (w 0xeec31080470002 0x150c50b4207858a 0x1b240d8820685ef 0x19920d8c3bb0c42) (w 0x6c441942079362 0xe5426e86ba8363 0x12f42b7898b167e 0x13e21ddc0470066)))) (q (q (q (w 0x15fc1dd447b8b82 0x24c4ae41b18362 0x1f1c30781528127 0xa0c3d381d30126) (w 0x1a84642822d024e 0x1eec2ed87bc8777 0xcc1dd800089bb 0xeee0d882c5008e)) (q (w 0x42ec84bd0e65 0xeec162822d008e 0x22c38d80968aff 0xc0c241858c8b83) (w 0x5644c58b3f0b22 0x54c2c7812b0a96 0xf9c25e81d1128e 0x176c3ec43038ade))) (q (q (w 0xc0c26e89df094a 0x11c000803317d6 0x3ac2ed8aa08067 0x22c06e84dd0d2a) (w 0xcc06e893d0d3e 0xeec0d882c50bb2 0xce02380010afe 0xe409180cf1515)) (q (w 0x280c5898385067a 0xcc2f8820b1256 0xce0d882c509aa 0xe619e8ae504dd) (w 0x5400b801107c1 0x48e33a86ae808f 0xe411289d30655 0x82c2de86a70d52))))) (q (q (q (q (w 0x6c650183830602 0x54a162c1f31265 0x4c40a943038256 0xc640fd88208777) (w 0x14ac27c43e792ce 0x12963a187471902 0x1294295813109f5 0x10c11144a58e8e)) (q (w 0x424266892c8447 0x16362b787c68aff 0x1ea43c7837f16a1 0x17c60d681b5037e) (w 0xab2307c55d17f5 0xdc27841d983b2 0x193e1fd89f5055b 0x1c1234ac5eb01e9))) (q (q (w 0xd5c0b846a98ade 0xc4c1c589fc8d93 0xbe419946dd875a 0x1d0e246844c8e37) (w 0xc6411781f30f75 0x18a43588355053a 0xb3c24387568e93 0xe2c1d889490d76)) (q (w 0x11a42a1874904ea 0x15bc354858f0b22 0x265c3df80070f8e 0x1ec40e087ad0f62) (w 0x22fc2468d068d53 0x13ec27f88f30986 0x1f1c2b78b7508d2 0x49c0e087bf000e)))) (q (q (q (w 0x1ebc3d889970d52 0x8cc38d46a98f5a 0xdf41878313181e 0x1b0434a471b86aa) (w 0x1c6c2c6858f0a86 0x1ea23a4c7af0d52 0x1c6c34a855d036a 0x1d2436080330f6e)) (q (w 0x27a435487af024e 0x18cc2f285ce8d53 0x1eec2cd87c711e6 0x23341ff831503e6) (w 0x1eb42c686a909fe 0x1ed2354c9e90f5e 0x336441c47498bc2 0x17944b7474d8066))) (q (q (w 0x48427547578b36 0x1a642658a0717ba 0x154c2ac88548feb 0xaf615e826e8ff7) (w 0x19dc34c88f510a9 0x1ab4150825a9003 0xcc433c83b9181e 0xee61e6822d12ee)) (q (w 0x20b6178839f0cc9 0x15742a985591559 0x219e34a841d10b7 0x150c2ae80090fc9) (w 0x8b41ae88669107 0x3d40e88c349117 0x33f41d648ab9066 0x219c460c1c5193a)))))))) (q (q (q (q (q (q (w 0x22ac445831305f2 0x27842c74867845a 0x3d42b785430aba 0x3d63a688671092) (w 0xecc0ac82cd1705 0x21244ba87328e9b 0x3d41aa8cd9103a 0x150c53d40f5845a)) (q (w 0x1d3668f874c90cf 0x222e1ae8c671181 0x22ae2cd820d13e9 0x18cc2ea88cb13d5) (w 0x19a445f86b50716 0x1b8c334c56f0e66 0x1aa407a8cd9045a 0xf841ee885e81eb))) (q (q (w 0xd641af87108dc7 0xc640fb88208e67 0x1aa42f680f49183 0x49c38d83b881eb) (w 0x1b041e681ad02a6 0xee433488328773 0x1aa407a85ed045a 0xee601085aa81eb)) (q (w 0x1c6e11685ed0cd1 0x1f1a465c2fb0625 0x3d607a86a90e36 0xe2c2eb867d0655) (w 0x23cc45f83ff0c66 0x218a354c4fb09fe 0xa241d948d18212 0x25ca46bc35b0632)))) (q (q (q (w 0x2c3467d45ef8bde 0x161c33a86790d1e 0x49c35445878d1e 0x5c1ed48e58466) (w 0xfe61fd83f9002a 0x19a21fdc2330ba1 0xf5c27c48eb845a 0x11422648fb87aa)) (q (w 0x52c27f88f3091a 0x26ac2b780e101da 0x1d0a480c0f50b7e 0x55c27f88f300ca) (w 0xce609883388e87 0x23cc24684c31669 0x15bc27f89b909f6 0x2404505881c891b))) (q (q (w 0x71c0978742921b 0x1c6c40180df01ce 0x161a3a1c5bf0ae2 0xdfc2ae86af07f6) (w 0x1b042b887430f9a 0xcc4808823121a 0xe3c0b8458781ea 0x13ba3a1c3b3075a)) (q (w 0x120c5b643ef87de 0x55c2c88469008a 0x6ec461844714f6 0x22a44348c21025e) (w 0x3b42c3890189e6 0x156438040f581ea 0x161c07a8832921b 0x24362a9890c8b0f))))) (q (q (q (q (w 0x15e62bc84c309f5 0x7ac0f987570f75 0x15641278c70921f 0x91c34a82cd0aa6) (w 0x17ac3608b89061e 0x1a563d787ad121e 0x118435d89491535 0x7041ca8bbd08d2)) (q (w 0x86c11986950f62 0x1c6c3d685eb0cd2 0xcc3db87bf000e 0x1f1c2b785870f86) (w 0x2de22c3cc0d0b0e 0x49c6454695826e 0x175c251805e921f 0x289c3e54417882e))) (q (q (w 0x247660782748947 0xdf418788e504e9 0x41427548e5876e 0xc3c1db8ba09253) (w 0xa5604882949257 0xfcc2fb8be71809 0xbf458f49338c42 0x132c27449358632)) (q (w 0x7cc3d949398aa6 0x253e0458960928b 0xca631085e30651 0x254e30184af1059) (w 0x19824aec66d09f1 0x29a24bbc7a70966 0xc724bcc4bb0cda 0x147c47149818406)))) (q (q (q (w 0x261e2ae8c029307 0x2e5c07d869907f1 0x13bc06e806c931f 0x268e250866080db) (w 0x10de2dd843709dd 0x85214ac2d70529 0xde41808b5d13ae 0x269606e89e48b77)) (q (w 0x2aec3a841af835e 0x1d4648d867706f2 0x31b22d9c30f0b65 0x12bc220491b873e) (w 0x23d628f88f49353 0xc3a4d5c0cf0241 0x191c33049b1844a 0xe657e80389377))) (q (q (w 0x9c0b8804d0da5 0xc6433882fb05fa 0x7cc05a8d271012 0x76c1bd40278bc2) (w 0xd74013899a93a7 0x219c3e340278396 0x20cc2dd8c6915fa 0x284c1a049e99092)) (q (w 0x1eb23a8c1170ea2 0x16ec6348afd10ce 0x153c2c945bb900a 0x27ae16783b090cf) (w 0x2e656887470171 0x2e24f6c0e708e5 0x2e9a4f9c591012a 0x27d62758167099a)))))) (q (q (q (q (q (w 0x24ac52989290ed9 0x33841e38ab511ca 0xe74172851f06f6 0x1b523b6c8050b66) (w 0x23962278b3500ce 0x3a40ac83030776 0x15bc2c8846915a2 0xe5c2238c6e8777)) (q (w 0x186434787b30d6a 0xeec3e5860f130e 0x67c40885970916 0x150c3b685870f5a) (w 0x204c40384690b1e 0x201440d88030ade 0x27f60d6837a8edb 0x16ee2dd88050eda))) (q (q (w 0x163c58f854314ed 0x5e23b6c03308d2 0x134062876d163e 0xb1406e897909f6) (w 0xcc234858f0a86 0x27f4062c1f30bc2 0x8a2162c84902f3 0x15c4162476d8c32)) (q (w 0x27d2162c5bb13d2 0x5e24f4c51f19c2 0x33843e941798ade 0x1ec42ae811113d2) (w 0x6b40da81bb0f9e 0x15bc062817913eb 0x18640f7829482f3 0xd543558ad11216)))) (q (q (q (w 0xf1c38287cd0952 0xb941ce81d70f2a 0x16cc1bd89d3054e 0x1d446708ab7072e) (w 0x150c2c88469167e 0x4bc24642958b1e 0x15bc59f87af0d57 0x1d441bc8ac48ea3)) (q (w 0x16442348bf5052a 0x15bc2f0858f0a86 0x1d464f68a9c852b 0x16ec0bc89fd0529) (w 0x271e67089c6852b 0x150c4e386ab0f61 0x2fd423485910b1e 0x5e440e856f167e))) (q (q (w 0xa544fa82950b76 0x1dbc1d44179858a 0x1c7c0f682d70122 0x12a41aa8ad11216) (w 0x1e7c1e387d9072e 0x22341bd89d303ae 0x2462c8846910a6 0xe7404886ab0f75)) (q (w 0x150c2d982a705ca 0x223423485910b1e 0x78a048c56f10a6 0x20f44078091035a) (w 0x27943dd4091912a 0x78e4518c6901ba 0x209c0f181ad0681 0x2460bc883d0122))))) (q (q (q (w 0x15c4062c1c10189 0x18320bcc0911036 0x39c48041e38a3e 0x1f944e387c719b2) (w 0x20cc50b893f0a86 0x1cca0bcc09102f2 0xb6c23083b31822 0xa560e58747166a)) (q (w 0xa54233846b0b4d 0xd3a162c5e10b2e 0x128c6508a250aba 0xa42062c56f018a) (w 0xa4659a890b06be 0xa9c3d68341812a 0x11a42a18039138e 0x72c56885910b1e))) (q (q (w 0x2fd4401893f0f96 0xd3e2b78b75167e 0x32921d4c0691a55 0x25405c84a38a62) (w 0xcc2c8858f08d2 0x15bc5ba8b3f17ea 0x5e40e080c5069e 0xb6c59a40b98122)) (w 0x128c1ae8ad10766 0x163c2c88469012a 0x203c429888d0066 0x62c56f0382)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,66527433515093),(1,15089819494550180372486),(3,548888),(4,572007736049934361),(5,1153027618821611673),(8,119860593524869),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(17,9445602264933595562144),(18,6641512483503626264628),(19,299612018094038038050802835485),(25,16979255381),(26,66498963746517840032841861),(28,1153060607593193646),(30,59243416400319521383055493),(35,124809201172684),(36,88859885128367218314510359),(38,3837314625581896466439),(44,959372835650085017),(54,633901773121805020832730742837),(61,65287897906426778783719557),(72,633901773084879982742934839360),(73,815244451555500158),(74,572004986868326432),(75,1139510223205376148),(81,15503999183),(83,2150098844208105591414070947512326),(84,14905541226988472582185),(89,32038895677780574146437148),(90,58830852235300),(91,69826370871355),(92,633901773084879982742934954071),(94,7674552683927042113669),(96,62871263855893024783581320),(98,626466574848798473862420897845),(100,1044953874094424145),(104,896324638145159302),(122,76473081297118850762317849),(125,9445872502353862099113),(126,14026522656),(127,51682348367887),(145,1153060608063275196),(146,954862087519248519),(164,9445872513898667016349),(166,184665178586120209),(173,1139548710005170348),(174,32038895686789422668619804),(184,14905446628855839596585),(185,1134991228871524484),(192,117110941851805),(194,6308888601),(197,8117535783463230546077),(199,138548733993092),(205,66498963579883003948712076),(206,12684615745),(207,1035953269896061033),(208,1153051262549614759),(210,981902929958592644),(213,972895727750684807),(215,81919454978073),(216,9335097462317819273385),(219,13745371881480),(222,4362461201),(225,130618134431408136),(230,292756517445337105),(236,1153027619291373713),(241,8560248631284359962759),(242,35738154827801),(243,70126110063690805383889065),(244,125359158239381),(254,722988418740655753939327975428),(255,722987208043732520057752944644),(256,722988418703555085364703068164),(259,9445795942806510600224),(272,1324083581899038726),(273,1324114368627269641),(275,139102516584605),(276,486445391383175204),(279,129757876101284),(282,127558852821167),(289,1139527815861141661),(290,981902380337037398),(295,1153049063459512496),(296,10470162465),(297,13429698115552707969092),(299,1040439827160572036),(300,626455393059973521956687487112),(307,972895727750684820),(308,51683221151813),(310,129757876101316),(311,12483674284),(313,5704802357),(314,127006345101462),(315,32038895677780574146494492),(318,139100905914525),(320,554003234286264358),(321,11342758033),(322,106115557081245),(328,144294679032498808325980660704658176843801),(330,1182081070102560481627834256875148588374892573),(333,864726316317114392),(335,76473118312215738227761288),(342,8117540287062857785477),(345,71335183677961894102442152),(347,1648378493358686271),(348,1139540462795194525),(349,29139474219027),(350,105015844151468),(352,1067443828376248418),(354,164714279950016646719466651108777593741341),(360,140750441848992),(367,8560329705972452130982),(375,38387896237737305700835372),(379,14831771713),(383,19949416080169151068422148),(385,391830761445163027),(391,139101174472878),(404,9335092958717722132648),(411,1153027620096835756),(412,391835709717291015),(413,1153027620096835759),(414,139100905971886),(416,11601851308325673125323622291117678155440834453529),(417,9445872497403912134830),(418,2150158270771006118239079124811820),(420,1139538264443338957),(425,1126004373065261210),(437,12953534641),(438,9445872502352050094257),(439,140750441676957),(441,122060220833945),(445,16980123808),(448,125906229338245),(459,8523595835),(463,1139541010806177961),(465,139103590449316),(468,31435797845041965414162437),(469,3837386693624248025165),(471,257522057164158973076612423712),(474,968391028141875336),(476,3837377684772436910085),(477,2576128489249105210419977379880985),(479,2040001),(480,7969952820925654245509),(481,7969952794534355206277),(482,262471398990104467993576652804),(484,8412399914580615815233),(485,1139537714687156393),(486,1153060605781156000),(488,80273342496835),(489,32040223973969267557703684),(492,815235655193903188),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(499,2150185501824687082370019671310342),(500,15369609380),(501,1459212463857246212),(502,1459221259950268420),(503,990909030104408212),(508,1031444175731146949),(509,9445872503453373489309),(510,1026937276964839556),(514,1468220762757849094),(515,1134991228535906436),(523,69823804943402543954854023),(525,1035945575865442438),(526,15503843494),(527,125908847091925),(530,14647106653327127003140),(533,127008157065385),(535,463926291520200745),(536,490934144717955118),(539,39216871107069651019518920144064970920),(547,6107619353),(548,184724061036560),(550,3763487110841554223108),(551,15053020595190753755202),(553,112709740839044),(555,534850246823776878918754173062),(556,113809252466820),(558,7969952812676565639318),(559,120406322233476),(560,35738288988177),(561,125908376821907),(564,6308864032),(569,15089828501747556081668),(573,4095650118955552137298),(574,77380587570803638198042780),(580,69823350833177),(581,468430992672677920),(582,2576128489249215935927563340423190),(583,9335115471767049961629),(584,108312969494662),(585,972894629648466067),(589,68916741526723104842367124),(591,7969930302377627345032),(593,172881056553260409671582217383524205862940),(594,551275048751903001356574278560723528859673),(607,6107603012),(611,1071984270166999255),(619,864775245390053404),(620,120960709206164),(621,8560329705971915210887),(622,8486529178192438960152),(627,127008022667411),(640,896268008732377110),(656,977398225181523992),(660,1012666085185398941849200246788),(663,1153060608197271740),(664,69825095983169),(672,106114818867366),(676,1139537712271237289),(693,69826371084375),(700,69825095983126),(701,69824827490369),(702,572013783364026447),(703,1139529467276009619),(704,262474421489161483201370275844),(706,1031423831812808851),(707,1139537711398584407),(708,17248010304),(710,83569259765784),(716,139101979811997),(718,15436906723),(720,3726688205987186515988),(721,3800484171886811750438),(722,2064479),(729,1153060607593291950),(732,1044961022799421573),(736,9335092932328100667540),(739,292768063793922065),(741,139100368904339),(742,139103590695108),(744,1153060607593136285),(756,71335183677961894102401192),(759,16711999701),(760,9445872482558088060952),(761,127004935749768),(765,16711983319),(770,1153049061848645807),(771,1035920281728655465),(775,9445872506201683009693),(776,1135000025098764425),(777,1139540463332327612),(778,441403896880578610),(779,238718270792957957),(781,1044949476048404489),(782,200118431744044),(783,1639370194458083372),(790,1139540463332065373),(791,70126220951293886559043649),(792,85772108046369),(797,1648378493358686254),(798,1648386740299874350),(802,70125372275003635812999190),(803,131407076245678),(807,70126147164368727669645445),(812,3689713644246086500356),(820,1044962118284075095),(836,846776247426293908),(841,69825297096763),(842,127004935659667),(843,1139548706582134934),(847,9335097435927727997064),(848,1035953267077488745),(849,15235268758),(852,8523143429417253658646),(863,972895730300928153),(867,1751936540138848260),(868,122105418783588687511167017),(869,1769950938648330244),(870,1787965337157812228),(871,414377898519330836),(872,9334921779597931872280),(873,1823994134176776196),(874,1842008532686258180),(875,7748447747163028619411),(876,8486529193585601749044),(878,5534315989077550432276),(879,1044962122311188615),(880,16912187424),(881,8560329674633686073476),(882,118761685926023),(883,1783483730917580844),(884,9334903780586948034588),(885,7932982731997319053328),(886,12839352759550854438940),(887,292768064599228445),(888,544992186539229222),(891,3350811),(893,3252517),(895,3186983),(896,981897982156111924),(897,3252519),(898,137998776655966),(899,3350823),(900,1769972931565568044),(901,32038858743756181790359570),(902,1783483730447679532),(903,4686017986907825938497),(904,1819512527466643500),(905,1842030525603495980),(906,544992186538844167),(908,138553096519884),(909,127004935446615),(910,1769946542883889170),(911,14352044320389790793794),(912,14499618272979467206722),(913,14794766178158820032578),(915,106114818867350),(916,1062977070912282837),(917,110016086962603933848379412),(919,3350845),(920,1035947774888738918),(922,3837377657284981891077),(923,3252549),(924,3285317),(925,3318085),(928,14905541226988472623148),(929,122106193731489567527477280),(930,1040437628338643091),(931,14942340130748496445506),(932,4464598510126361813012),(933,14610298737421724516418),(934,4705937501953285857870488042414100),(935,125907236135081),(936,1012661248707172564311012990993),(939,127008962683044),(940,125908511531156),(941,109407715909714),(942,103912372183072),(944,292758717542432797),(946,3318109),(948,125908511531215),(949,80273342496875),(950,1067409743313969188),(952,1026900988382969956),(955,954843394345042004),(958,864771401797632064),(961,138548264091780),(962,80273342496894),(963,963850593599782998),(964,7305671841799350550630),(965,684627416702812184),(966,810728206269186100),(969,130857387729111),(972,1012661249297580966309670305796),(973,657604719426961424),(976,756652570516455449),(981,127006881996969),(985,544994935452770340),(986,3984965149811403989012),(992,4462635249165255850931743397904516),(996,1040456870329131143),(1000,1777731),(1001,864775251229179968),(1006,1139510219982995480),(1007,1139514621720789020),(1011,66498890031610683836121220),(1012,292768063391211537),(1013,9445795942810135167150),(1014,51682750996505),(1015,3984965149812410720297),(1016,468429892288651341),(1017,70125667413868634723508306),(1018,5132009245120630334746427953217688),(1019,972895730300788883),(1020,1040449725516685462),(1021,9335169515514951745656),(1022,1139516821416091817),(1023,15053020596840490975298),(1024,76473819473161766634635384),(1028,3837377668281373466665),(1034,88859885123832280323784710),(1040,2150098844208105591415719610859524),(1046,77380587552787039927107753),(1051,46731190542358),(1057,5839167513),(1062,1031443076219535496),(1064,8412530547011919970441),(1066,1117012568181407864),(1068,108312164229252),(1069,1139532216055480348),(1070,1116976830361927800),(1071,1044962122311188649),(1073,1116972980930379896),(1075,43985632755741),(1077,14942159953224739758086),(1082,76473265944723366846775390),(1089,76472712510820428670009369),(1093,6124611795586354716692),(1095,1010191111911886876312072634400),(1100,77380587539282837308948508),(1107,2150158271677700482956648545353745),(1109,8560329707623531487365),(1113,69824827531293),(1114,5132068674705623946038599567777845),(1115,382835107532316694),(1116,12752167062),(1117,846776247090651269),(1118,51682885672982),(1119,69825297276990),(1120,2150185501824502583400235148558340),(1121,5839044633),(1122,382838957232504857),(1123,15089819494548301324294),(1124,1076464776492998806),(1125,32989308690452),(1126,51682885394454),(1127,1130524467246309524),(1128,74961259836229473207877752),(1129,972894631594459269),(1130,972894631594729605),(1131,292763115857379348),(1132,130306355789908),(1133,495453140528439366),(1134,977386680309416000),(1135,119307280253012),(1136,119305065365528),(1137,8117540287063797440665),(1138,17614096561584327188230039128256880646),(1139,17181909208),(1140,70126184012817578937352326),(1141,1044962118485401687),(1142,977386682524008512),(1143,1062975421309026473),(1144,1040450275608510614),(1145,572017632124526614),(1146,1139527817807634585),(1147,292763115253374996),(1148,999917878961684615),(1149,6308945987),(1150,14905446628856040955950),(1151,972894631258988692),(1153,6198795141428650868776),(1154,9150274193224595308596),(1155,1153060608197492924),(1156,689132665060360244),(1157,262470492037476332793191841836),(1158,9335047913926496256052),(1159,83021651435585),(1160,117110606307475),(1161,972895731106570393),(1162,1153027620231151785),(1163,118210855846020),(1164,11946606655),(1165,9335043399330544558237),(1166,127006546428054),(1167,990910129817165977),(1168,104464947290247),(1169,968366838886088852),(1170,3136216737647807332357),(1171,69823350931488),(1172,8117540287063797211283),(1173,9334921799939770204295),(1174,9335025395928627650708),(1175,12617949332),(1176,468430992873914404),(1177,1139536614303375508),(1178,207996898736437491427413622790),(1179,119307280253014),(1180,1139531116745236676),(1181,109413353537668),(1182,139100368904340),(1183,1153060607123431581),(1184,104465350074518),(1185,1044941227764777096),(1186,4464598511229094764585),(1187,47834460618772),(1188,8523571262),(1189,14161330326),(1190,9335052421375286984858),(1191,106114214838425),(1192,46733808001044),(1193,9445872490257422188713),(1194,131407076188334),(1195,9445872504002324045993),(1196,127008962699430),(1197,382835107062530056),(1198,54432134520902),(1199,1044941227764793480),(1200,106114214838408),(1201,9445872482559699689625),(1202,1017935026519163058),(1203,454899300049461268),(1204,70125667413844441306439700),(1205,972865490711134353),(1206,7969714102104837128325),(1207,1044961022799683748),(1208,382838957635182617),(1209,16712007893),(1210,45633759518740),(1211,77380034168478676252868624),(1212,66498779058369931111981092),(1213,69823350833184),(1214,8523358256),(1215,1153051262549860528),(1216,846776247694762153),(1217,990909030104211609),(1218,382841706011574301),(1219,9445872513898264404125),(1220,12148048020),(1221,69824827506758),(1222,69824827531334),(1223,77380587539282839457087657),(1224,12483698857),(1225,8523481120),(1226,3837386660635610390535),(1227,292763115857453076),(1228,3837377660034230853670),(1229,292763116058705949),(1230,139100368904325),(1231,1031430429688012936),(1232,46734747541533),(1233,9445795937860856701104),(1234,81919455002649),(1235,47832312815641),(1236,1044953874698911880),(1237,6641530511650326749316),(1238,97311141625888),(1239,810733700538114069),(1240,1139516821281775783),(1241,1153027620096827559),(1242,1677885448),(1243,8523579424),(1244,22541666271249),(1245,77379960354481335419928750),(1246,83015275585556),(1247,81919790981188),(1248,12617949348),(1249,1157564209099112512),(1250,9445872504002324045969),(1251,8412706206639713484953),(1252,47830702170132),(1253,125906699329709),(1254,554002134774620228),(1255,1031445275242807444),(1256,17249017982),(1257,139101174177937),(1258,1139538264443338916),(1259,103366241173637),(1260,99517749108884),(1261,382835108740366361),(1262,108307600261140),(1263,139100368904345),(1264,105563585519641),(1265,69825297104947),(1266,47830903496724),(1267,51682751021085),(1268,8117526747124031733908),(1269,292768063793995808),(1271,14966030368),(1272,1040450275608494216),(1273,172881056573542816856828787699309382729757),(1275,69825163092000),(1276,238708374114467845),(1277,69824827408435),(1278,16980123681),(1279,8449599696438547423365),(1280,2251609936497483573855380341899308),(1281,125906699329705),(1282,117659019239464),(1285,69824827367449),(1286,141303956013140),(1287,972895731106496665),(1288,6308986909),(1291,6174728257),(1292,83018967040070),(1293,292766963879641105),(1294,76169411045732989051043988),(1295,6174728224),(1296,972895731307806868),(1297,122604070322241),(1298,69827176357953),(1299,69823350874141),(1300,13825794191),(1301,2040023),(1302,17181909221),(1304,1153060607526084765),(1305,12886466733),(1306,117657945956485),(1307,270245116042616837),(1308,1126026365982359730),(1309,118761685827731),(1310,1117010915222388856),(1311,106115557138606),(1312,262471701406026817888745422864),(1313,16711983320),(1314,1026924081684324520),(1316,9150431836805820104824),(1317,314470321470415540720478142508),(1318,69823350931481),(1319,16711999703),(1320,999919528296767638),(1321,1035943924047462534),(1322,7969808689242353901701),(1324,137997232824385),(1325,17181909145),(1326,972865490979594373),(1327,69826371108929),(1328,972865490711134341),(1329,247613700556247612757293187076),(1330,127006345150639),(1331,8707854109071897624645),(1334,1153060609606852796),(1335,9445777926760882086064),(1337,968391031027835033),(1340,9445795929613512597664),(1341,6174728217),(1343,127005539614855),(1344,77380587570812985120686244),(1345,105565264199828),(1346,9298023808193663434908),(1347,1031423832416747653),(1348,16040476847),(1349,12148138134),(1352,11946737727),(1353,468430992873930790),(1354,2072825),(1355,9150233644881339097129),(1356,959375034069352613),(1358,22541666254865),(1359,97867676164243),(1361,1071984270167023814),(1362,7969952822021810364549),(1363,125355601207437),(1364,17282012711237326575327518455906025508),(1365,8560262111843518054532),(1366,981897982155915292),(1367,99517144924293),(1368,103907405889556),(1369,47833453633555),(1372,999917878961815702),(1374,564567155771003225575670390932),(1375,77379738826909367880007848),(1376,743151119899574340),(1377,382843355748802580),(1378,77380587534779238151790760),(1379,869298093987987519),(1380,144131132672245765),(1381,6107602976),(1382,574473094822490829554969542788),(1383,119860593524862),(1384,69825095532573),(1385,69825095966752),(1386,981897982156210240),(1387,33551602663459632861003820),(1388,46731391868947),(1389,14831829024),(1390,1153060607593504956),(1391,127008023158934),(1392,138548666359831),(1393,32040297616812779986280454),(1395,32038784983802034472189980),(1396,207993875794555023565875363844),(1397,9298118379386046660742),(1398,8781690634858913194150),(1400,58830852235332),(1402,959366236432547907),(1403,7969930302377627287687),(1404,141303888748664),(1405,9335025395928627847325),(1407,127008492937429),(1410,99517144940679),(1411,14647097636780345917465),(1412,1130524467044843668),(1413,968356942811529342),(1416,69827176046639),(1417,125906229469332),(1418,69825296998447),(1419,9445872513900009193649),(1420,9445872482560639369390),(1421,136354073288824),(1422,81915763957768),(1423,3099395315889445421062),(1424,4021795574921199894572),(1425,6174662688),(1426,761196308224721044),(1427,423386199231766547),(1428,4021795574921199894577),(1429,110621398517228527652814894),(1430,110621398422651286210592814),(1431,14610393321811133169730),(1432,32038895664264827462058000),(1433,3984965149810598518789),(1434,32039854998555396720312336),(1437,122060220833942),(1439,8523702366),(1440,138552894742660),(1441,66800973678358627643179140),(1442,6308986905),(1443,1459212464192790532),(1444,468430992873758767),(1445,382828510462550021),(1447,262473817100029646078455365636),(1449,106115557138460),(1450,139101174407316),(1451,6235720159176139391109),(1452,486445941273698372),(1453,1040453574210543766),(1454,139101174407332),(1455,869294244891885596),(1456,70126110225840184721735812),(1457,1044953874094497927),(1458,12148064406),(1459,1044953874766020741),(1460,468429892825489444),(1461,70126110225840185393381574),(1462,17614157431096058850378155918396276740),(1463,17247526976),(1464,7969952822025031950483),(1465,69824827531289),(1466,69825297129531),(1467,122060287959175),(1469,1026920226614485017),(1470,2040021),(1471,2097401),(1472,3837386693622905561120),(1474,468430992672694351),(1475,1022438075987951764),(1477,454914145603756037),(1478,140754200223897),(1479,17181909205),(1480,51682751291421),(1482,972877036053012613),(1483,1153060609606852828),(1484,1153060608197492955),(1485,972875386315767943),(1486,16980582616),(1487,999917878962176153),(1489,1153060607593250989),(1490,7969961813278951940243),(1491,950343643813716100),(1493,1157564203729944616),(1494,972865490711117959),(1496,1044928033289609351),(1497,9335178530960543293501),(1498,990912328840544404),(1499,1044961022799421613),(1500,17181909223),(1501,5839126560),(1502,5839126593),(1504,972895731307823254),(1506,1035932379846656168),(1507,2211040168855196347782115659120706),(1508,257522057164271571865268944962),(1509,968358042658701438),(1510,1026913082473914473),(1511,16712007895),(1512,1153027620231151791),(1513,117110136447109),(1514,1031423832416821381),(1515,972895731307823239),(1516,1044931881915711623),(1517,1126026915805282482),(1518,990910679573217413),(1519,887312492832915590),(1520,238708374383042582),(1521,29139004497942),(1524,46733807820825),(1526,990910679572783237),(1528,544991084745760809),(1531,139104932765849),(1532,70126147096801536703266948),(1534,972870438513459348),(1536,981901280825409620),(1538,1031443076219551892),(1539,9335178530960543547549),(1541,972895731106570390),(1543,12953575596),(1545,8412526037911579992116),(1546,81917643235378),(1547,139102651064525),(1548,9335025395928627650713),(1549,1139528917520195737),(1550,1044953874698895496),(1551,1153060607593439420),(1552,1753183),(1553,35738289143833),(1554,9445795942808658911401),(1555,14362050592),(1556,1031445275242569881),(1557,968373436022988947),(1558,990910679572709523),(1559,1044931881915850887),(1560,8560262142083242205337),(1561,1071984270166909094),(1562,121504558407712),(1563,121506840436823),(1565,1153051262549876912),(1567,1062977070777794597),(1568,35738289143837),(1569,65289927291495658212761735),(1570,16980582569),(1571,4362584124),(1572,97867676172351),(1574,972865490711134343),(1575,118757994471559),(1576,14831714336),(1578,83571340140629),(1579,85770363445333),(1581,752158319288533062),(1583,959366238378950809),(1584,88859885128367218314510342),(1585,972895727280791687),(1586,14966964429),(1587,98410317651988),(1588,1139527816666587289),(1589,1139548160517439581),(1590,1139540462862344349),(1591,21103746035597721608254844369900052517),(1592,981897982155882520),(1593,127006881947798),(1594,959359640101134484),(1595,6308888593),(1596,69824827506713),(1598,720660063086346385),(1599,9445872506202622533789),(1602,127005741097110),(1603,9150292209824074612856),(1604,83019436843090),(1608,12876304794493026664514),(1611,105007723020320),(1612,106114818891945),(1613,118209446748295),(1615,8523522077),(1616,8523358268),(1618,2150165702038314504837535380291612),(1619,14967087310),(1620,17614096561584327188230061121174118446),(1623,1071984270166507670),(1624,8412679160296561352741),(1628,1071984268623061157),(1629,19948751844240868136501252),(1632,69826371051582),(1635,77378373754336014173970577),(1636,122060287959187),(1638,454892702778335252),(1641,1153060608667254963),(1643,118211661512857),(1644,47833118089236),(1645,14647012045846229434372),(1646,14610298740171107565634),(1647,990909029164458132),(1648,120960574496901),(1649,8117540287063663362181),(1650,8117526774614708363397),(1653,8523579472),(1655,972895727750684808),(1656,118209446723737),(1657,972865490711109768),(1658,7969952790685863182469),(1659,6308929565),(1660,50582903791633),(1664,35738289045529),(1665,468429893160902701),(1668,391859901187923993),(1669,11879309377),(1670,15089914069593136472110),(1671,8560257638483614703761),(1672,2150190453584401461496005454520324),(1675,51682415747097),(1676,118210252030105),(1681,382843355748802585),(1683,454896551270432809),(1684,69827176489039),(1685,3837377666631099293704),(1688,7932807100959311429777),(1690,968361891083763860)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755963 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16442348ad10681 0xf220bcc56f16ea 0x2b6c0628827138e 0x2e40e088950ade) (w 0xfd467240918122 0x3162f5824e8173 0x10da127c39313d5 0x19dc1be837907e6)) (q (w 0xd065cb89070cea 0xd04424434f8c42 0x150c50f43418c42 0x6d43f243c98682) (w 0xd061e483410aba 0x2e5c33b83f300d9 0x198425983f880db 0x1e5c08b82e709de))) (q (q (w 0xb9e4f081c90f62 0x164425385f70cb5 0x24fc01c87df05ce 0x18cc036834f103a) (w 0x19dc34786990d6a 0x15bc3108b97120e 0x29e418742e78682 0xdb4330434f835a)) (q (w 0x29b434786b50c66 0xd3e2b78621069e 0xd3c1e4c1b50f9d 0x163c2c584a70aba) (w 0xd042b782e70a86 0xdf41bc85e885cf 0x18845cb89070cea 0xb9e17380908683)))) (q (q (q (w 0xd3e540831b09dd 0xecc16682db12ed 0x72c1a783f90c86 0x206c41980391132) (w 0x2e5c34c86770c42 0x19821a7c90706aa 0x29645cb40fd81fa 0xb9c17b806d069e)) (q (w 0x68c466406d8122 0x1e3a048cd2713c6 0x1ba20d1c7a90392 0x21c22142e78fbe) (w 0x12ec64442f78a3e 0xfcc28f84e8869f 0x12ce11b832a886f 0x1b22ddc51f1809))) (q (q (w 0x1d7418f460d9756 0x1aae40189030602 0xeb43a082d91669 0x1d1c355835d0766) (w 0x2b442348591012a 0x201c019881b0ade 0xb6630681cb1026 0x5e41c98b151a01)) (q (w 0x13cc40d8a0502f3 0x1aae0e58813100e 0x183416c86e98f5a 0x164404a84a285b3) (w 0xcc23484a38b1e 0x281440d8813100e 0xb6430681c109e6 0x20240798b4685b3))))) (q (q (q (q (w 0x271c40e40f38e56 0xb642f0803301e6 0x1d1c3b9858f0a86 0x164404a874b0e6e) (w 0x11a45b7884115a2 0x1b0441e85890ade 0x199c59540f380da 0x7bc1498d030f66)) (q (w 0x634395836304ca 0x1dcc3bf80f30d26 0x164404a87470e5a 0x2dbc56884690b1e) (w 0x17842c4856f1082 0x1b4360883d05b2 0x202414d40f3836a 0xcc47684f107c6))) (q (q (w 0x4442ae8147107a 0x194460343638f9e 0x30643be867703c6 0xd544768ce10afe) (w 0x130c4c583ff06c6 0x16442538095194a 0x2dbc01984690b1e 0x17842c4856f1082)) (q (w 0x1f3c2ae883d05b2 0xd8e03686c101e6 0x2da4395cc910aa1 0x13ec09389e88e5b) (w 0x6b426b81f312f2 0x1f3c2ae811106c6 0x17842c4856f01e6 0x1b4360883d05b2)))) (q (q (q (w 0x12343a88b3481e7 0x11a42c88095089e 0xd8e2b781c715a2 0x164404a84470e55) (w 0x15bc01984690b1e 0x210407987b106c6 0x1b0416c8b6f0b12 0x3cc3d881bb00da)) (q (w 0x27a2079c06d0d82 0xd3e28f84eb069e 0x61e0c481870631 0x7cc69389351011) (w 0x55c0328b6c8313 0x2b22246c47302a6 0x1a44fc473380d2 0x1d7620088da8ea3))) (q (q (w 0x16223b9c0950b21 0x104c0f1479f8ade 0x147c67085eb0fce 0x151c2a182c5113e) (w 0x72c2c884a70b1e 0x51c00380271066 0x12ec4c142c59152 0x20cc162848309f2)) (q (w 0x16440a38007004e 0x9e0e5858f0a86 0x2cfc162cb7513e5 0x9c3efc1cb08d2) (w 0xb640798147000e 0xcc3958a16804f 0x51c00387e781e6 0x2ecc1d94899804e)))))) (q (q (q (q (q (w 0x1e9c0f182db0ca2 0x6b40ea83df0cee 0xd3c670857f1832 0x4445de84a70a3e) (w 0x13e41ff87e50aba 0x1c1c11148a38986 0x7bc6958781048e 0xbfa480c2ef0c76)) (q (w 0x19cc12380cb03ea 0x24448085970b86 0x13e402583a7074a 0x228a048c39309f6) (w 0x3cc03688990a62 0x22a2065c02705b2 0x70423441f5967e 0x199c2cb82ee85ff))) (q (q (w 0x2da423685a703de 0xbfc06542ef88e2 0xd3a065c1f501e6 0x2ef425487a703aa) (w 0xd3e3f2855d0222 0x9c1a781c10ee5 0x3082013c0f30196 0x113a013c02709e6)) (q (w 0x2d1c12940cb891a 0x13fc239873d0eea 0x1ccc065848309f2 0x16440fa87c70a8e) (w 0x23ec3ef84690b1e 0x12b21d2c1cb0bc2 0x1d4c23985931372 0x32e38f844f0196)))) (q (q (q (w 0xcc2798c210749 0xe96079802705b2 0xe9e0fa88fb0fce 0x14b40138a250f8d) (w 0x111c1d380f30b1e 0x2442b5448d874e 0x1f1c5ba86911292 0xe9c261848d03a2)) (q (w 0x9c16c85e101e6 0x230c3e3409191f6 0x9c2c880950906 0xe1455e40958122) (w 0x1d721d3c55d023a 0xe9c2c387bd0c6a 0x6b40e887c70f52 0x17840798091012a))) (q (q (w 0x2461d2802705b2 0x1ebc23584670fdd 0x1ea417783a70b16 0x11a40d681d10f8e) (w 0x17840798091088a 0x2461d2802705b2 0x1cd40ac8b291665 0x2562f080cb00d2)) (q (w 0x7ac0f982431065 0x11ac23385ac8197 0x254065872d0b26 0x21a445487e503a2) (w 0x15bc2b685670f8e 0x178407980330122 0x9e1d2802705b2 0x2460e5856f0589))))) (q (q (q (q (w 0x214c44680f305b2 0x128a04ac027112a 0x214c44680f30066 0x9c04a88950ade) (w 0xa4204ac0f30382 0xb6c1d8838f0726 0x15bc5688591166a 0x15bc3b940cb83a2)) (q (w 0x15bc0e584688487 0x15bc17f80948523 0x9e01380f3112a 0x2566708bf909d1) (w 0xcc47683f30bee 0x30a403686c1004e 0x15bc2c78543004e 0x3292079c06d0b12))) (q (q (w 0x3cc3d88363088e 0x15bc3b9858f0b22 0x1b045b785891082 0x3ce306806d0066) (w 0xbda15bc2b70d69 0x14a422642c587e6 0x54c0ab80df00ca 0xb66399847309fa)) (q (w 0x44427842ef889e 0x3cc3cf846885ef 0x1b0403640f380da 0x1f3c0c38a1085ff) (w 0x7ac08b8111103a 0x23b41f983a31266 0xcc2c4856f0d82 0x1b6079802700da)))) (q (q (q (w 0xfcc28f855d05ed 0x1ec217bc7e5030f 0x3cc03682ff0376 0x3ce10e863c80db) (w 0xbfe2b385470b1d 0x10dc61485f717f1 0xfcc2c7854319c2 0x37447b890886c7)) (q (w 0xfcc1d1893303d6 0xcc1b1856f0a3e 0xbda1d2c06d004e 0x9c1d283630ade) (w 0x227c245829485ef 0x16d404885950b36 0x18842fb86e903ea 0x164423488fb07e6))) (q (q (w 0x1b417f82f7004e 0xbbc2128cdc8123 0x3ca14ac7330ada 0x1b542e285c90f02) (w 0x1912177c4c509ea 0x17221d2c3ff09ee 0x1e041d285c501e6 0x164c25382ef05b2)) (q (w 0x227c4ca82950a9e 0x7ac39985950b36 0x21a43e388a90b6a 0x18842fb83a30dd2) (w 0xfcc2b6856f05fe 0x1b417b80270122 0x1b43d087ac8123 0x122c034881481e7))))))) (q (q (q (q (q (q (w 0x19b4098847303d6 0x13e427f83f30746 0x1dcc24186ff0f8e 0x1bb4395875f0ece) (w 0x23ec23485910066 0xc643d7429583ea 0x3741aa831b02b2 0x19d45c380610d62)) (q (w 0xe8c2da843d03d6 0x13e41ff83f30bee 0x150c31082950986 0x3cc2c884a70b1e) (w 0x3ce04882f7004e 0x4741aa83191065 0x19d45c38c0701ba 0x17dc1d185b503d6))) (q (q (w 0x18843f2855d07e6 0x9c04880f30ade 0x337a048c06d0382 0x72c1b140f387e6) (w 0xa5603680270f96 0x1f6a16cc363004d 0x177c16c81cb0e52 0x2442ec806d052a)) (q (w 0x3ca14ac0270c42 0x61c14a40f38222 0x1aac3e54187804e 0xa560c3806d0f5a) (w 0x225c14882430195 0x181c42b87bd0fb6 0x17641f985b50b36 0x1b414a86310bbe)))) (q (q (q (w 0x9c31081870122 0x4741c3821280db 0x19d45c38c070236 0x15741f983a30b6a) (w 0x1764013862100da 0x1ca4303406d8122 0x1b42b785d90c42 0x253a013c0270122)) (q (w 0x163c2a185b3044a 0xbc44b189d304a2 0x1aea036c0270d82 0x2c7c2d340918732) (w 0x4cc09a866d07ce 0x32a424184ff09f2 0xe3421888951152 0x16440a380070066))) (q (q (w 0x266c15582ff08d2 0x1b4424835d075a 0x2bc40fd8b468197 0x165c245871f016a) (w 0x1bb43af87630e72 0x2d2421887b2816b 0xe2c1d683b1061a 0x49c17c82fb065a)) (q (w 0x130c29684fb0ce6 0x1c0198597016a 0x1644234858f028e 0x7d41a78ca4816b) (w 0x16440a380070066 0x2124065858f08d2 0x31cc44f413380da 0x13ec27c812707fe))))) (q (q (q (q (w 0x225405a81330986 0x32c0368849004e 0x2d603688490382 0xc04049851f0935) (w 0x9c05a8833022e 0x16ac2618c6e8127 0xf8c2cb84f911b6 0x1104221883f07fe)) (q (w 0x23b404586030e36 0x11a40a38007107a 0x1caa05ac591094e 0x2d451383951292) (w 0x2cfc0a38007072e 0x2d6234858f0ee6 0x180c065c1170d3d 0x32a2099c81d0116))) (q (q (w 0xe544be8949162a 0x4cc09acb3f072e 0x1dcc2c88469016a 0x51c00380270066) (w 0x1df2049c09300da 0x31d46278cf3022a 0x6b40e088ed0116 0x1b401380330126)) (q (w 0x13c442c816a80db 0x2d63608c248127 0x147c04585fd0885 0x61e253813387e6) (w 0x2ab2148c5430b16 0x4cc25b89390962 0xa563c883f30a3e 0x9c03681870b21)))) (q (q (q (w 0x6fc0798294830f 0x1b40c381b50522 0x31444c7406d804e 0x2d432e84a70932) (w 0x18842fc86c105e2 0x3ce28f8bfc816b 0x61e27483e31791 0x44462781b50031)) (q (w 0x22c63a8cf3022a 0x2b52148c1ad0a3e 0x15c403642958ab2 0xb6633d834880db) (w 0xbbe07680e10da9 0x13fc241854716d9 0xbde2c8858f08d2 0xbdc66e84ab10cd))) (q (q (w 0x1b3436586db00de 0x79a037c01d01be 0xbc430185b312ae 0x150c05ac0b50d82) (w 0x79e2c8858f094e 0x9c3d8858d0616 0x13c4b042f780da 0x42c3c5822b0662)) (q (w 0x1ebc36887fd17a6 0xc3603680270f62 0x1ec418689fd05ed 0xfcc21e42f780da) (w 0x1c09a430d8bfa 0x1f1c3b984690b22 0x163a09ac2f700da 0x15c409a434f8a9e)))))) (q (q (q (q (q (w 0x329209ac2f70382 0x269c22388c30802 0x7d42c8858f08d2 0xbde09a803311f6) (w 0xbdc40e81e7004d 0x9c05a883e83cf 0x163c2a18591094e 0x2d60f3806d0b0e)) (q (w 0x11403784c515d1 0x54c27d84ff003a 0xee2037c8fb02ae 0x20ca0f3c9f903f6) (w 0x4d405a82f71416 0x15ac1c9863a83f7 0xeec3bf8ca51292 0x20a444f8243094a))) (q (q (w 0x163c23481fb112e 0xcc05a88fb0b22 0x15c40368587026a 0x1ff4360891480db) (w 0x39c0a840b586f2 0x13fc130858100c2 0x39e27d84c50c06 0xdc419e8991044a)) (q (w 0x19543584151825e 0xb8c4c883430d36 0x42c3be822b01ce 0x2b440978151125e) (w 0x4d405a88490f9e 0x9c036822717a6 0x39e2c7854308d2 0x9c07380b51081)))) (q (q (q (w 0x250419e40e780da 0x5461aa8c230716 0x9841158a030ee1 0x186432886550f66) (w 0x56435786b100c2 0x42c0f582030d2e 0x54449789c101ba 0x1bc2a1812717a6)) (q (w 0xcc07381f50b1e 0xc2c09a80270476 0x17f44b740e780da 0x39e2b880e682a3) (w 0x21220fdc0b5107d 0x7ec11685490d52 0x9c0738135025e 0x5e444f41fb80da))) (q (q (w 0x1bc0938c850fb6 0xc2c11d803303ea 0x89c073813503f6 0x13cc610802700da) (w 0x215c50c8c8480df 0x39c03783d507ae 0x4d40dd802700da 0x198c319856a80db)) (q (w 0x11a41dd84a70e56 0x1dcc0fa85910b1e 0x1334494406f8ade 0x11e423a85b481cf) (w 0x5e608b85c0826b 0x7ee41f85db1079 0x106c00a82d911e9 0x4cc49c843f092a))))) (q (q (q (q (w 0xb661f9851f0116 0xe7c4a986470cb9 0xbc43608225061e 0x17640fd808b12c2) (w 0x13cc16c802700da 0xbde03685d9004e 0x6b42b788fb00dd 0x1b041bd86d90d42)) (q (w 0x7ec26e80b505e2 0x1b42ec80270066 0x26c4297406f85ee 0xd0e3608c0f0656) (w 0xd8e261847b0ad5 0x163c23483bb0e55 0xd8c0dd856f0ee6 0x20743d888490ade))) (q (q (w 0xd0c41a8841107e 0x1d3c0d885b50cfa 0xbdc037862107e6 0x1b42ec80270066) (w 0x338449c829480df 0x17cc3e4877d0922 0x22c0bc841d129e 0x5e611686950a3e)) (q (w 0x161c05a88eb1091 0x1bc03685d902f2 0x95c2c34179804e 0x166c45583cb0b6a) (w 0x1bc0bc81b18c42 0x1be03685d9004e 0x30bc5d882eb0431 0x24c221810507b6)))) (q (q (q (w 0x16442a184a719c2 0x1764350856f0b1e 0x1b4148808b0a3e 0x9c04580cb004e) (w 0xf7a065c06d0bb2 0x3a444541798022 0x137450586a084af 0x32e037806d0196)) (q (w 0x1f1c41980e911ed 0xa4451380248523 0x3743a6429183d6 0x301c5c3822506aa) (w 0x1f940e8855d091e 0xa5633a87c71066 0x2e1c35880dd1561 0x220c3d442f78cea))) (q (q (w 0xa5401282f70aba 0xe8c2da81eb0522 0x13cc1f982d90e9e 0x1884037806d0bb2) (w 0x96a012c0270196 0xdc419e8991044a 0x32c012820b1406 0x9603685d9004e)) (q (w 0x338463a855d03bd 0x1f2414186e3022a 0x1b42ec85870d2a 0x94116806f0742) (w 0x193458b40cb804e 0x98434f825902b6 0x16c0278a330baa 0xc041958c850dc6)))))))) (q (q (q (q (q (q (q (w 0x108c2764259845a 0x1a7c04b842b0f56 0x2f4c12c84cd0216 0xe8403685d90196) (w 0x6c4013802500de 0x1b42ec8027004a 0x9e51b8158804b 0x1b622180530871)) (q (w 0x42037c0e10605 0x13fa04bc4af096a 0x2c9a065c1310806 0xe6c1a941b1898a) (w 0xa466818ae684b3 0x22ba14ac6bd1385 0x4fc3fc42d9872a 0xd4e2ae84d88687))) (q (q (w 0x33d21b1c51b0d15 0x47c54343718102 0xe962ef85c4870f 0x2e721d3c1d31435) (w 0x18fc55143b98a36 0x22a42bb81f48777 0xf2e4ba84de83eb 0x114425a86471971)) (q (w 0x12144ae43d584f2 0x9441d43d7970a 0x17419943e79072 0x10061be8ba280bb) (w 0x100e41180331049 0xc3a20ecc670655 0x3002211c3b71282 0xff2212c2450066)))) (q (q (q (w 0x160a215c4410bee 0x1136286850b0a76 0x1fdc59d85330349 0x50c0a083da88cf) (w 0x55c00e815288d7 0x5640208b4e803b 0x158a239cb8b02a6 0x11d627884ed0a6a)) (q (w 0xe2223dc0870f29 0x1142e4434b8696 0xe2638a81570086 0x36a242c2d31669) (w 0x123626883090282 0x123e1ee83df0a0d 0x126638987750c3d 0x126e0a3868311c1))) (q (q (w 0x8cc13a82c7195d 0x2e7443c44a384f2 0xc1c1b5449b8936 0x12ae1c68430894b) (w 0x309a256ca3f0d11 0x9420144b78a86 0xa3412344c5904a 0x8ba146c1ef0452)) (q (w 0x130426f422f8c42 0x296a072c0e509bb 0x1cf41f544f58d86 0x38c07786d289ef) (w 0x13f608a84ec89f7 0x14a608181130f0d 0x1e1a296c13b1609 0xc7a298c1370276))))) (q (q (q (q (w 0x1fc3c34535822e 0x3c44f2453b80ea 0x165c2ee848a8a93 0x162601988b08a9f) (w 0x1faa1ddc4150775 0xa5e13c82970542 0x21ec2c6cb7d115d 0xab601d82ac8b2b)) (q (w 0x110a2d6c6c31459 0xc1c13745c1812e 0x156445845c58e4e 0x1b943c280cf08ce) (w 0xdc20f85110992 0x2c2a233c87b0eb2 0x155400845598282 0x2f8c3e345f38ab6))) (q (q (w 0x157427687e50a2a 0x49c26488331162 0x1f1a303c0370076 0x13cc539860d96f6) (w 0x181c28882ac8c3f 0x181e40d803b0c3e 0x181c5e5860d042d 0x227a303c81b09e6)) (q (w 0x29cc1f188f11262 0x85c5bd87c70a2a 0x225426484f303d6 0x119c3038bcd1036) (w 0x2882303c87b0b2a 0x181c28880370076 0x14cc284460790f6 0x227c35089308c1b)))) (q (q (q (w 0x225426481eb11e2 0x144401d846b07c6 0x187e43d859508ce 0x49c06e860d09e1) (w 0x2b3c0e7815702b2 0x132421c84af096a 0x9e44aa8cb88c1b 0x18ec5b882188c77)) (q (w 0x1e14306840f084e 0x22403c87c70f4e 0x1324030802d0116 0x24e4458460d8c06) (w 0x110c20484b5159e 0x187c301860d087e 0x144443d84670c0e 0x166c2e9446790f6))) (q (q (w 0x18362668b708c0f 0x222430fc0251161 0x119e2ca887b08ce 0x13f22caca4506d5) (w 0x155427544fd87ea 0x18f628b8b9c8c77 0xa2614582890631 0x191601b80d307b9)) (q (w 0x25fa344c6e70761 0x116c2b146958c56 0x11ec3d7469f88a2 0x4223dc1d303a2) (w 0x1c020d2c1a50812 0x1aa6299849708ee 0x2f2355c40b1351 0x2f604084b1093e)))))) (q (q (q (q (q (w 0x20c426a863d0805 0x127e35e8b8e8807 0x100e20188231062 0x2f5a365c00d0241) (w 0x12941e346d18832 0x1b6e0e78794894b 0x29ba371c1bf0b25 0xc3c1b646e9896a)) (q (w 0x14f4340436d85ca 0x34e06780d30a12 0x10e229ec62304d9 0x1aa657f840f0d52) (w 0x1f340e48c51083d 0x12d43ca87010aaa 0x107c3b484a70972 0x1bb60e781588393))) (q (q (w 0x18404487af0f2a 0x3740e484430266 0x177c40183f30eb2 0xfcc20f86a91052) (w 0x6dc3ca41338bb2 0x18404580890f5e 0x1324478812713e2 0x12e463b8794836f)) (q (w 0x2bfc2b281b7094e 0x144409986d91826 0x54610681508267 0x1e520dbc519173d) (w 0x150c25384b90dc6 0x836312826c8393 0x11a42438543030d 0x1f340da85910b1e)))) (q (q (q (w 0x145460d84c90266 0x20c42628827103e 0x6d62368268830f 0x14ba134c9931065) (w 0x11ca136c6c1061e 0x20ac2a689e70ae6 0x4cc41189af104e 0x1eac13e87cd038a)) (q (w 0x131436c840f1826 0x33aa354c403105e 0x22c22084a70a9a 0x1f3435487af0a32) (w 0x4cc41185d904fa 0x13142078c130f56 0x100c41786d91066 0x1e540df89928267))) (q (q (w 0x22c22084a70972 0x103c60985d90a32 0x20bc36c8833098a 0x129c4c946a98806) (w 0x1ac432486ae8dc7 0x19ec26386770c93 0x1c4e0e889b68dff 0x8b433a86490ba9)) (q (w 0x1764389854310be 0x1ebc099840f1826 0x1b6441984c50d52 0x20b2099c403105e) (w 0x207436087ab061e 0x103c2ec8c130266 0x100c41786d9098a 0x12e436d86e28267))))) (q (q (q (q (w 0x20cc35487af0266 0x7245cc87008267 0x9b437486650c0a 0x1764360836d0393) (w 0x9a2302c1330c42 0x129c25c879503a6 0x297a134c605103a 0x181440e86a98aee)) (q (w 0x9a432f86331066 0x9a62ec81330c42 0xacc2ef859b1051 0x20ca159c5d91006) (w 0x1e540e986d992f6 0x9a416682b305e6 0x4cc3108605103a 0x1b62099c403105e))) (q (q (w 0x1b041b641d38382 0x107c3b4890c84d3 0xace201882f098a 0x74e40e82cd03a5) (w 0x121c354436d84d2 0x164458a8ca90c0b 0x20ac40f8b7508d2 0x7044198ad30db2)) (q (w 0x20cc2bb82b31046 0x207436081c88567 0x18842fb836d0566 0x6162bb81848393) (w 0x3192159c081174d 0x2c1c401436d88a2 0x1b663d781bb103e 0x13a40d280d11299)))) (q (q (q (w 0x104441184c9182e 0x1364201882f098a 0x163c41185430a22 0x61c3fa40d193ce) (w 0x20bc3e689e71046 0x20a42cb859d0806 0x69a0c3c527104e 0x14052c0a502ea)) (q (w 0x162e482210092 0x186463683b31039 0x140f782d70b52 0x1bd438181870306) (w 0x292c391874b1a06 0x122c1cb84690c6e 0x160c293853311b6 0x4cc415881f037e))) (q (q (w 0x20a42cb840907fe 0x1e540e48827081e 0x20bc26285030aca 0xeba002c8330806) (w 0x16444a48a4b1952 0x15dc1ca839708d2 0x122c2e482b51066 0x4cc415881f11b6)) (q (w 0x103c414859707fe 0x13140df81c9104e 0x61e3ca8403105e 0x18cc10d8c0f0595) (w 0xdac13788db0b92 0x2534359817b0c52 0x16640d284cf0aae 0xffc099818305ce))))))) (q (q (q (q (q (q (w 0x209c20788290b2e 0x1420880ab0392 0x100c41784c50812 0x5ee0c3881d0d82) (w 0x6fc419857701a1 0x100c41784c5000a 0x160bd87cd0f2a 0x274c068c6d90e95)) (q (w 0x24e4293882307ca 0x10a42108b59034a 0x198c30c86270c06 0x207c36082f50cc2) (w 0x18d400284b91056 0x209c46d86331066 0x20a409983ff0392 0x100c41784c5081e))) (q (q (w 0x16a411e897c82f7 0x20cc2cb85c90c32 0x4cc1ff81c9104e 0x200c262840f1052) (w 0x100c417817b103a 0x12241208156830f 0x6dc09387af0382 0x20bc26284cf14a2)) (q (w 0x2b4c59a41a78806 0x30c2a181ad0b26 0x305c04d882308fe 0x1e340d381a508ca) (w 0x10a421684211992 0x200c68581870cbe 0x2c4208882b103e 0x165c2e480050972)))) (q (q (q (w 0x236c31988330c6a 0x4cc1ff81c9104e 0x20bc262840f1052 0x26e0bd881d0806) (w 0x22432f82c104b9 0x86c04d860305e6 0x4cc46d85c90c66 0x103c414859707fe)) (q (w 0x209c201882f098a 0x26e00284b90392 0xbcc3018ac104b9 0x86c549417b8112) (w 0x110c1f1859702f6 0x209c09986030112 0x103c41483ff0392 0x26c28180050972))) (q (q (w 0x5ee201882f098a 0x61e00282f503a5 0x25f42348ca91325 0x207c0d285270382) (w 0x26c2b28b751056 0x20741d286350c6e 0xffc0bd88030d82 0x20a40e488270b2e)) (q (w 0x100c41784c5081e 0x69e04d836d1066 0x7bc29383971495 0x2d642d481a5036a) (w 0x18cc33086190c4e 0xffc099881f11b6 0x131420788290b2e 0x7244138403105e))))) (q (q (q (q (w 0x26c2b280050972 0x69c0c3817b1006 0x153c52040059066 0x11ec061409b95a6) (w 0x343c3d740c3835a 0xe9c1d9879503a2 0x200c26284b5000a 0x169a0bdc403105e)) (q (w 0x1e54218809d14ce 0x199c14883a702f6 0x18cc35d86b50726 0x1194413882b0cbe) (w 0x2dd44018627096a 0x4cc5c887cd0abe 0x131460b88230392 0x30a0bdc403105e))) (q (q (w 0x207c3ca809b013a 0xa4204ec4651056 0x2741d384610726 0x5ec2f588290b2e) (w 0x2dd45c887cd1a16 0x208c25a88271056 0x72409984c5182e 0x15dc201882f1006)) (q (w 0x15dc5c8409d9066 0x131460b88230187 0x13820bdc403105e 0x231c21e83e304a6) (w 0x340a0c3c03f00f2 0x69e1b38265165a 0x69c1d982d31951 0x1c8459a87250ef2)))) (q (q (q (w 0x18142c88b750e3e 0x7445698591034f 0x1194415881f0f5e 0x6d428c8c30836b) (w 0x274301817b0aee 0x131425a8c171046 0x20bc0e488270266 0x27641980050806)) (q (w 0x5ee34c819d0d61 0x209c2a587f119d5 0x69a0cec1c90266 0x7444c985771722) (w 0x209c415881f0f5e 0x6740e481330a4e 0x208c06187cc833b 0x1c04419890d0aae))) (q (q (w 0x146450740c3813a 0x13142678005033a 0x1ae20cec403105e 0xf8c2bb8395139a) (w 0x674411851109d2 0x133c061817b0c32 0x4cc262809d0e02 0x20bc41981c9104e)) (q (w 0x26e404d409d8806 0x180c2f588031052 0x129c6718b671046 0x163c2c884690a86) (w 0x50c3d7878d0376 0x28ec2268127027e 0x209c262882b103e 0x20bc41981c9000a)))))) (q (q (q (q (q (w 0xbd4663409b8806 0x1d2c25487950187 0x18a41cf8c0f0db2 0x150c3e682e718da) (w 0x164423489e715a6 0x208c3d781bb0b1e 0x207c04d85110a32 0x207436084c51056)) (q (w 0x100c4178833013a 0x20ca04dc8330aee 0x294463409d8aee 0xf8c12984e101c6) (w 0x1b643018083087a 0x1c7c3a586f70ede 0x279c56987ff166a 0xe5c2c7859108d2))) (q (q (w 0x50c0dd88230f1a 0x1ebc28881270282 0x2740db85070a1e 0x1314415881f1066) (w 0x20bc0e488270266 0x12bc24080050806 0x108c48d409d8136 0xd421e40a583c2)) (q (w 0x1f0201ac78d0106 0x197c33186290d4e 0x3c24681771322 0xff421e8061163a) (w 0x61c0528035001e 0x2c43b786d90c06 0x1f3459a871f0e96 0x208c4f38ad30ffe)))) (q (q (q (w 0x20ac40f85110a0a 0x116c2288005104e 0x51c25084af0902 0x163c2a184690b22) (w 0x20cc0dd81c90266 0x20bc2b2809b098a 0x2b4c3a5400f8806 0x338c30188230db2)) (q (w 0x28ec372878d16ce 0x163c2348543001e 0x20ac40f81470376 0x15942578481000a) (w 0x26c262809d1066 0x244a007c403105e 0x131400787af0a32 0x3e04d8403105e))) (q (q (w 0xf8c01acbc716b1 0x61c3c68083087a 0x207c38f844f0ede 0x112204ec5971056) (w 0xcfc063871d0eaa 0x19cc2c584df039e 0x15142b4894915a6 0x27436c40a58d22)) (q (w 0x20cc1d580a50e96 0x14099882b103e 0x134425d84af0902 0x20bc26284c91046) (w 0x28c41485970806 0x209c007809b0cf6 0x34204ec7af0392 0xeac240882b103e))))) (q (q (q (q (w 0x27430188270976 0x131426488230266 0x19ec05188290392 0x100c417800f0136) (w 0x165c25d87af014a 0x28c4148833104e 0x208c0e4809b0cf6 0x20bc262800f0992)) (q (w 0x12fc01a409d8806 0x1464159843b07c6 0x20a42cb83ab013a 0x134426480a31046) (w 0x12bc00784bb0cf6 0x209c002809b0902 0x131440f81330392 0xeea002c403105e))) (q (q (w 0xadc35c400f8bc6 0xc240a0832e806b 0x1e4206830c8137 0x29608a8aa4813b) (w 0x150c058c5771689 0x4e00986ca818f 0x13aa002c0051061 0x11ac56f40d18a42)) (q (w 0x120c1eb413387ea 0x4ec09b877682ef 0xd1c14c82bc82f7 0x1ee407487d6830f) (w 0xfaa0d3c825033b 0x19b402441b58042 0x336a024c4ff09f2 0x9442541c98252)))) (q (q (q (w 0x104c36f41d390ca 0x886269896483df 0x8f62f2859b176d 0x9061808347063d) (w 0x35412080d91171 0x24bc06788b881b3 0x364340834d06a2 0x9ba067c3010b36)) (q (w 0x33c2cd8233176e 0x3641808a9e81b3 0x16dc15183228483 0x36412082df041e) (w 0x33e180859b019e 0x16d206cc59b03dd 0x16e406c862107b6 0x211a06cc0cf0b36))) (q (q (w 0x303c25942419416 0x16e4067823d0f06 0x136a11ec59b0602 0x1e0c180859b046e) (w 0x166c2dc80d9019e 0x94e20c86de81b3 0x272a06cc5e301b1 0x29fa12ecc0f147e)) (q (w 0x50c53f42918276 0x202c019880c8533 0xad61fc85b48547 0xade43b80331109) (w 0x13b427485550025 0x147c1b842bd8996 0x8361f9820c8583 0x1b320e1c0e90385))))))))) (q (q (q (q (q (q (q (q (w 0x14c2169c7330672 0xdd44c042df827e 0x9761ce825c85cf 0x16ca179c6c10a5d) (w 0x182424c433f8d82 0xd363058ad6868f 0xa321a0c6c10681 0x38415d428d8bba)) (q (w 0xd46360882c8577 0x9c665482710909 0x224a1b3c5db0711 0x20c21b8c89d0bb6) (w 0x14f21c4c7c501e2 0x26e43e343a587e2 0xebe1f1861a8757 0xeee44985e11031))) (q (q (w 0x283a1ebc2791509 0x1a1a1f5c3dd07be 0xcc43743f98d86 0x10660848c2c8807) (w 0x1086019802510e1 0x55c211c1cf0f49 0x253c3e280610112 0x10a6198812712c2)) (q (w 0x1fca216c51916b5 0x842a586cd19ba 0x137c095813100c2 0x251c1f1815302b2) (w 0x176425e8865114a 0x13cc26a81470a4a 0x2db2095c8ad0002 0x163c02584830a8a)))) (q (q (q (w 0x13e42348591117a 0x3bc25e8865114a 0x223c25e87988263 0x38c098856d0ace) (w 0x2194452812b01de 0x23aa071c1bb097a 0x4ae45680010bb2 0x4ac1dd859b0c5d)) (q (w 0x22c400085d9097a 0x1c3c456412b915a 0x4ae458812b113a 0x2e0058cf70fc5) (w 0x1f8c098c1d706dd 0x227411e88311342 0x2c40c83bb0bbe 0x176425e812b108e))) (q (q (w 0x15bc07187c50002 0x3302005c8ad1162 0x173c319864d158e 0x1f8c1ff81d7050a) (w 0x8d441889a1131a 0x1f142ec84bd047a 0x2c36288b101c6 0x20642ef889d0b36)) (q (w 0x4ae45680010776 0x8f63f188b31161 0x4043088bd90f05 0x22f40938b57164a) (w 0x4ac178823d03ae 0x22c42b7800b0d8a 0x1f1445680010bb2 0x40c3c1400b81c6))))) (q (q (q (q (w 0x4ae29680e38226 0x211a11ec081080d 0x2dfc0054285877e 0x1a2c2918ae086df) (w 0x15bc45e800b0bfe 0xdbe005836f13a2 0x63a224ca5d02e5 0x27641a5444f955e)) (q (w 0x133418286d71222 0x287449087828697 0x113c1a58301155e 0x21e402c836f10f2) (w 0x144198434b86de 0x11ac231878288d7 0x214418f8387076e 0x5a40b5836f10f2))) (q (q (w 0xc14052840688d7 0x21e40b5846b0cfe 0xdbc43c851f06de 0x2b6c47143058696) (w 0x15c40d685350cfe 0xdbc43c830502c2 0x124c46a8172880f 0x11ae1b788790696)) (q (w 0x110c02d85eb0835 0x13c422884770876 0x19fc1908a9908ea 0x13cc203837508d6) (w 0xd2c182816102be 0x2952182c36f10f2 0x1e0a052c0a50cfe 0x147c2498b95175a)))) (q (q (q (w 0xd2c1b78879060a 0x5bc052818e860b 0x36410940a582d2 0xeec106875700fa) (w 0x5be40c85df113a 0x273c2aa89a70fc5 0x3644188213006e 0x102c44387190996)) (q (w 0x5bc221843d0a22 0x1d5c1f9820d074a 0x177c44e83bb0bb2 0x3020b7c8190972) (w 0x28a4354884705ea 0x10f41f18be90fc6 0x3c4ac840f0972 0x3063c986331162))) (q (q (w 0x1e0c06783891369 0x304030807300fa 0x5bc43c800b110e 0x22742ec86830f8a) (w 0x2e1dd88190bbe 0x21e2060c40f1a1d 0x304443836f058a 0xeec2ec84b90016)) (q (w 0x2e40c85df113a 0xc1c34e84cb17b5 0x8d4051826f0e32 0x3061d2820d0b36) (w 0x177c44e836f10f2 0x33e2ec83bb1032 0x10e401685190119 0xfc425a83e9087a)))))) (q (q (q (q (q (w 0x1f141c48a9c811b 0x23438c84cf0686 0x30443c81ef01b2 0x33c443840f001e) (w 0x22742cd800b0f4a 0x20642ec83bb0bbe 0x23608b80a48017 0x3102052c39508c1)) (q (w 0x25c21d40c18716 0x3cc249823c819f 0x2fa079c11702d6 0x211c0578477135a) (w 0xc140ef83d708ea 0x2a9c15681990d3e 0x221c62f849106aa 0x4dc09d838113ae))) (q (q (w 0x113c0c7813f0602 0x3cc0af81ad022e 0x248a046c51f011a 0xdbc443813f0256) (w 0x2e42057c08d10f2 0x14fc0bf40bf8b4a 0x146462640f38a12 0xdbc443812b827a)) (q (w 0x34d20b7c08d10f2 0x221c0b780e3027e 0x38e046887906de 0x1e940ea80bf0fc5) (w 0x6b4458897b05b6 0x23443c80e31032 0x1b82057c0af108e 0x2bc0eb87e30a9a)))) (q (q (q (w 0x23443c80e3035a 0x2be2ae818a811b 0xdec05fc1ad184d 0x5be116895e81c7) (w 0x1a220c5c1db12d5 0x2a245e2418f960e 0x104404384568333 0x2fe4016896e841b)) (q (w 0xb3c386423d8cf6 0x1ee086807a855b 0x4bc0d8801d0b01 0x762b881bb1186) (w 0xb1625c80890619 0x6da011c6c10045 0x308467b41b799ae 0xde41348594860b))) (q (q (w 0x2fc1e7430d85e2 0x2fe3608379061a 0x2fa1a5c9071589 0xde4360834b0a86) (w 0x1644f3886c817f 0x1f5c0d68c21017e 0x1b041868963079e 0xb7c45c40bf86f2)) (q (w 0xa2c50043bb8702 0x25241cb84690b22 0xec449386a9162a 0x121ebc3950382) (w 0x2c244c343e9947e 0x102e1bc8004880f 0x28fc256891115d5 0xb9c6078428889f))))) (q (q (q (q (w 0x113a173c0250602 0x9417382250456 0x28fc0d7892e85cf 0x2343e281810fc6) (w 0x24c42378b1e835f 0x10a644987b3132a 0x13ba22bc3010a81 0xe1c3c184cd186a)) (q (w 0x53c54c88b10852 0x37c19081eb0492 0x6043f184d501ba 0x8c410d808d0f8a) (w 0xc04532889d08ae 0x20640058279073a 0x42c575400b835e 0x1f1400589c8835f))) (q (q (w 0x2e0c087e3011a 0x2c45686c3171d 0x2d041c38b7a8017 0x221c180808d0f8a) (w 0x22e412e8b7a8303 0x1f1440c800b0302 0x153443c400b811a 0xe1e01284028303)) (q (w 0x317a201c133087d 0xdbc43c44298602 0xc341e74457910e 0x46c469446b86f2) (w 0x11ee1f1842e88eb 0x115a23fc2891661 0x103421c44838a2e 0x124e5918472890b)))) (q (q (q (w 0x126608181391245 0x30fa252c4a5157d 0xb4400244ad87c6 0xdac31589ba85a3) (w 0x11441cd8c0f073a 0x2d41bc834a897b 0xb9c005434b8d82 0x21e2173c88708ae)) (q (w 0x326422784bf93ce 0x113e17383011936 0x71c227800b097d 0x2f545a088b88017) (w 0x2d7a227c30104ba 0x2d0408385c50406 0x326c64c88bb0f06 0x2d4c2278b7b1032))) (q (q (w 0x13cc2d2800b0fc6 0x2e002830105ce 0x2c083c08d0f89 0x17ac25e400b800a) (w 0x191a227c4b50d2a 0x10ec2f5807308b2 0x24ec25c8661138a 0x31a448884e503ba)) (q (w 0x854314844f08fa 0xf1c19d819503d2 0xc341a589d705e6 0xde45ae8b5508d6) (w 0xc0400586c1016a 0x28d4197400b800a 0x13b411c851f0a22 0x85c01b803b001a))))))) (q (q (q (q (q (q (w 0x13b40b0832e816b 0x264018823903ba 0x1ee2018c00d07ea 0x49c04cc1a702a6) (w 0x8e422c832f0136 0x50c04c41958cf2 0x2cec6134099824e 0x191c25081950132)) (q (w 0x27c0ed84b90cc2 0x17ac05a82a50062 0xdac607844f073a 0x6b433c86770736) (w 0x9141b981dc8063 0x199425784b90b06 0xe74136837b0062 0x150c1cd836b089e))) (q (q (w 0x157401286ad0d32 0x1b0460786290d66 0x160c25789a28063 0x206c1d587a68133) (w 0x8e419781270d6e 0x4433080c50c66 0xa9410b800d012e 0xdec4b181d9032e)) (q (w 0x1a3c34c803108fa 0x9b41c586ad0cf2 0xe6c1b5844f073a 0x1b0460786290d66) (w 0x772018c00b0616 0x22c21385d318fe 0x1fac25c816f045a 0xc430183cd06a2)))) (q (q (q (w 0x1b04607836b0c52 0xe74187839d0736 0x27e48a84a48063 0x1caa05ac6c10062) (w 0x108443f416f88d2 0x1f5c2a6886c832b 0x2dac1ff84ff01c6 0x33843598c210cae)) (q (w 0x57c55584550a72 0x5f4093813f02c2 0xdac3a2827504b2 0xdec0eb83c705da) (w 0x38e2f586c105e6 0x1acc091864b0b9d 0x7740a28193081e 0xc1c12c80d70966))) (q (q (w 0xbd4176836b04ea 0x17ac360837b078e 0x6b410340d781c6 0xdac01186290a86) (w 0x35c34d815b067e 0x1b0401880b50bd6 0x15425c80aa8047 0x19f416586630666)) (q (w 0x8d43208233018a 0x69c3a440558bd6 0x2ae185880d10fa 0x1eb43dd89450f79) (w 0x1b045e88022816b 0x10405340238062 0x71c0748be102b2 0x214c446880f0fb2))))) (q (q (q (q (w 0x11bc4ca8b1e818b 0x3c407485a90fb6 0x202418c866f05fa 0x230206bc1f31a4e) (w 0x71c074836703ce 0x201c40887cb0b2e 0x67c06280d71026 0xc3c153837f06aa)) (q (w 0x186420780aa818b 0x8cc2c3865d0baa 0x51c06285eb0c82 0xb941bf86c10616) (w 0x1b0402a40ab861e 0x32c4114405585ca 0xa8a062c80d10fa 0x941c387b303e6))) (q (q (w 0x5aa062c195018a 0x69422f8081182a 0x1a9434082f90612 0x142c2ce83550c4e) (w 0x334a06bc519027e 0x26604c832d0a66 0x335c09f892b01ae 0x2d41bd80c5036e)) (q (w 0xc3c02a82e50d82 0x6dc09f8098816b 0x91a04cc2e50d82 0x3dc0c48431043e) (w 0x349c18c846f05f6 0x1ea43de81f31012 0x3160cf87ad0f76 0x349a06bc38710f9)))) (q (q (q (w 0x222440686b50cd6 0xcc479887a81c7 0x35c09380e3004a 0x3f431982c30662) (w 0xdec04c81ad1842 0x15405a8619018a 0xd5401886c10156 0xc3c17282a706fe)) (q (w 0x66202ac00b0046 0xca42f4865d0cfa 0xc2c02a85f70c42 0xdf401886c10016) (w 0xc6011830f05ca 0x8944a7828303b9 0xdfc1878031079a 0x6d2011c6c10046))) (q (q (w 0xc63d9893108de 0x1d0a02ac35712e1 0x1b4c04cc24f11fa 0x2d624d87b68157) (w 0x3163ea80330fad 0x12071c39d14c9 0x10542ea40fd96f6 0x17bc22b41458c7e)) (q (w 0x5865dc86bd149e 0x5f6264851309d1 0x20ea0c9c4cb0c75 0x5e20cbc8390066) (w 0x14742414179802a 0x71c2a684928333 0x69e31c86ba833f 0x2fb20dac3f511d1)))))) (q (q (q (q (q (w 0xddc00241b78aba 0x83c1ba831c83b3 0x81e08888fe83cf 0x206210bc9d70009) (w 0x8ce1df88170046 0x310a11ac5eb1865 0x16844ed42598812 0x9b6078866f0cda)) (q (w 0x25213ac57707ad 0x1204ac51f07e6 0x43c002411d823a 0x235c1a28312821f) (w 0xa0e1d683b30556 0xa8e452802510e5 0x235a152c6c10801 0x54a153c1c501d2))) (q (q (w 0x80c00242c393c2 0xb2e18e80048407 0x12172c3210009 0xc7c00242ed9172) (w 0xbf61b4800485eb 0x12186c3750009 0xc8c0024117822e 0xc761928004861f)) (q (w 0x12090c30b0241 0x40c00241198232 0x42e08580048207 0x12089c1130009) (w 0x824002411f823e 0xc0618080048413 0x12105c20b0009 0x844002420f841e)))) (q (q (q (w 0x84e18582128423 0x1210cc30b0431 0xe14002431b8636 0xc861c18004863f) (w 0x12191c93d0009 0x267400243259382 0xd1653980048653 0x121a8c9d90009)) (q (w 0x2924002433d867a 0xdae545800486d3 0x121bacafb0009 0x2d74002437796aa) (w 0xdf6497800486f3 0x121c1c8d50009 0x2f7c00243859852 0xeae6158004873b))) (q (q (w 0x121e6caf50009 0xf6400243d797aa 0x10061858bf887b3 0x1220acb130009) (w 0x247c00244219312 0x11562c28004889f 0x12235ca310009 0x2e94002405980b2)) (q (w 0x120e49f800488fb 0x12092c30b0249 0x1f7400243818702 0x128634b80048937) (w 0x12259c9df0009 0x267c00244bd96ca 0x13165018004897f 0x12113c2270009))))) (q (q (q (q (w 0x16e400244cf8b96 0x3d618580f489a7 0x161a01cc0390009 0xc2c4d544db8616) (w 0x13fe306800489db 0x12281c9110009 0x97400240d981b2 0xe26185838884bb)) (q (w 0xaf2282ca830009 0xc2c00942bd8616 0x23604680048027 0x8f2057c0af0009) (w 0xeec002423d8616 0x10a621480048777 0x12083c1070009 0x14a400240bf817e))) (q (q (w 0xb9e17380048a0f 0x1205cc0b90009 0xd2c00241af835e 0x126624c80048697) (w 0x252002c1e70009 0x19c44ed40958616 0x8400f81e789c2 0x21dc0b08870803f)) (q (w 0x3e449283188043 0xc2e076861681f3 0x86010803310fd 0x23420bfc53902fd) (w 0x6340e6450997da 0x1b3443583028a27 0xe3c3a0870d0672 0x31043b0824f0e66)))) (q (q (q (w 0x37c18145258396 0x37c43082d281bf 0x1b34234874a81bf 0xdbe019836e8607) (w 0x16d2293c5770fd9 0xfc61f886230bee 0x18741b2872f0ee9 0xa86150821286cb)) (q (w 0x14a62fe820b0b79 0x221a296c11706f9 0x14b641d852d0816 0x2e72297c5f70b81) (w 0x14c64438885126e 0x1e72299c38105bd 0x2ee16682db0176 0x14b4623838b0775))) (q (q (w 0xeec1aa837c8777 0xc143eb43bb822e 0xeec436837d021e 0x43c3eb430586aa) (w 0x6ce0d681b302ca 0x6cc1d6838b05d9 0xdf622a853b060a 0xdf409d85070841)) (q (w 0x75463e437d8416 0x14cc1d3879d021e 0x1086182837d101a 0x1e74038850718f9) (w 0xdf44068533074e 0x6cc64b4071860a 0x2ea02bc0570662 0x15341d98191011e)))))))) (q (q (q (q (q (q (w 0x37428380570396 0x14cc436807102ca 0xeec182837d101a 0xeb202bc4210fae) (w 0x15c0d680719232 0x15e18285330602 0x14c402b800b1075 0x23e08885ba80af)) (q (w 0x118c159851f1099 0x2562fb80948177 0x59623b84af02f1 0x25423184cb0176) (w 0x11e424a8178812b 0xfcc2fe88ef087e 0xacc265867b0a3e 0x25604a80bb08c6))) (q (q (w 0x2ec04a81650709 0x2bda04ac4630996 0x1dc1ee40bb8962 0x164a0b2c4430872) (w 0x129c2a1808f04a2 0x17dc0b284b9086e 0x147c04a846309fa 0x188415a408f87e6)) (q (w 0x1e4204ac563008e 0x1f120b2c7a919f2 0x164a0c8c7a50386 0x23c0c841a38346) (w 0x2542a9816500c2 0x129c23b84b9095e 0x23c1f9843f0872 0x2f6a0b2c5430bee)))) (q (q (q (w 0x132c29b8c050c8a 0x106c3ab83a50ac6 0x59427980250d3e 0x1da442d87e28323) (w 0x305c49c80948367 0x70e3b485f707e6 0x1f14159c1c712d1 0x1d6406e81b30386)) (q (w 0x150c2fb808f07e6 0x1f5c15987b88367 0xfcc0c881b3033a 0x6462a185f7011e) (w 0x20c015823d1809 0x95410941b387e6 0x70c52188ac847b 0x64445641c38322))) (q (q (w 0x32e411e865e84ab 0x2c6c01b849d11d2 0x24cc31087fb01ea 0x17dc1f982551272) (w 0x221404787c302ca 0x22b207ac1c30322 0x6441f980f50746 0x188435e865a81eb)) (q (w 0x106c213849d0d3e 0x70c07a816111d2 0x3d62fb83f302ca 0x24cc33d83f10ac5) (w 0x3d400982bd180a 0x482009c08f07e6 0x13c433d84cd0c9e 0x23c1f9801309d2))))) (q (q (q (q (w 0x307400a40138bee 0x10041ef83f100f2 0x27fc20c867b0996 0x4c2fb83f309d2) (w 0xf7c257809c81eb 0xfcc26681790802 0x12bc242409d8bee 0x73c4b44165802a)) (q (w 0x1e2c21c84b90f36 0x301406e810907ba 0x5942a1808f013a 0x4c07a855b0aaa) (w 0x14ba0c8c3f30bee 0x3d42aa81910366 0x4e2fb83f30026 0x5e40b284d308b1))) (q (q (w 0x23fc60281930cf6 0x4c27f85f7023a 0x25427440f587e6 0x17dc229845907be) (w 0x3d41f9801309fe 0x59425a806c812b 0x134c33d838282cb 0xfcc0b280948323)) (q (w 0x2562fb80130322 0x17dc0c8867d1275 0x5961f9801309fe 0x129c0d1825102b1) (w 0x6ce54e87a28327 0x59421f80610325 0x301406e80f5011e 0x12e426584e90a86)))) (q (q (q (w 0x64404a845f00da 0xfcc2fb801309fe 0x6b41e789e082cb 0x195c32981a30b26) (w 0x5944b785b50636 0x150c03684a70972 0x132c22f8c0509d2 0x13fc07a8191012a)) (q (w 0x17dc04783f30026 0x6ec0df878e8027 0x256047859300db 0x1b625c808f00d9) (w 0x206207acbbb0f71 0x3743d2814d829a 0x3d42a184cb139e 0x129c25c809500da))) (q (q (w 0x3d604780130a22 0x11c4b782a10b69 0x17dc1f980f5012e 0x1c62023c4af096a) (w 0x41a04bc4af096a 0x2ed406e87a5029a 0x150c0368047012e 0x12e425383f3012a)) (q (w 0x73c58e89ce808f 0x1e7433d806b0aa6 0x16d43dc880d048a 0xfcc0238621004a) (w 0x4c28885f7011e 0x11e25784b50972 0x1e72036c4230f89 0x1b401287b9039e)))))) (q (q (q (q (q (w 0x16d40f582f680db 0xfcc31083a30a52 0x15c444340958bee 0x164c2c88543012a) (w 0x12e40368047094e 0x11e04780130a22 0x1b626684cb02f1 0x10f4028804f0665)) (q (w 0x14602d805c809f 0x16e312820f0b79 0x221a02ec4cb0139 0x24423409594f6) (w 0x144404a4097910e 0xfcc1d187c50a86 0x1f1204ac013011e 0x119c063809d811e))) (q (q (w 0x23da07ac4d5012a 0x8c1f387d7033a 0x135407a80250aba 0x7ac0098511011e) (w 0x25c3e24095812a 0x9d204bc8b10a86 0xf9c23380f59102 0x1f4404b83a3004a)) (q (w 0x144404784d50016 0x2561f980950026 0x1e6a027c051009d 0xc52028c78b0dda) (w 0x25e44383ff13f6 0x18412881590f89 0x42404b843d058a 0x144406e8047011e)))) (q (q (q (w 0x119c31081eb0026 0x16d4312821309aa 0x17dc4b7803707e6 0xb140308050829b) (w 0x23c0a683dd087a 0x189410980dd008e 0x25bc01b83f30b6a 0x25c21e40518bee)) (q (w 0x1894109805100f2 0x7ac01b84670c42 0xfcc26a896f0b6a 0x144406e80470bee) (w 0xbdc44340378026 0xfcc0f580130a22 0x14601b85af012a 0x23341c581270d45))) (q (q (w 0x19ac028856f0d72 0x7ac01b80dd062a 0x272028c4d508ce 0x25e1f980510746) (w 0x71c56880cb0605 0x22c444e87e30ade 0x106c5598481114a 0x46c21e888707fe)) (q (w 0x6e006801b0056 0x90c23488e50b21 0x6c40e38ad102b2 0x22fc63c411b8ade) (w 0x4241f0804f0716 0x15bc065811b0fc6 0x221c45288b1113a 0x25c00d867d01ba))))) (w 0x166c02883a30fa2 0x14442fb83f3006e 0xdc0470026 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,66527433515093),(1,15089819494550180372486),(2,1031430429486719028),(3,548888),(4,572007736049934361),(5,12953002036),(7,127008962699471),(8,119860593524869),(9,15369699541),(10,119860593524871),(11,119860593524883),(12,702641815212294172),(13,1031441422656413749),(14,3911173663871906447385),(15,3136185197056112009221),(16,9335088446873300566118),(17,16980123769),(18,139102516093015),(19,2213847997219260760069),(24,802221719300356454291347898377),(25,16979255381),(26,13503588686185123004494),(28,1153060607593136180),(30,59243416400319521383055493),(35,125908377280633),(36,88859885128365020432351272),(38,3837314625581896466439),(42,382841706414252057),(43,1031441972680376372),(44,959372834844647476),(45,1044961020786090036),(46,8449568168491772575797),(54,117112150016204),(55,391842306787057683),(56,801723201406599200),(61,65287897924442826694860933),(70,16912687156),(71,15369674905),(72,69826371108911),(73,66498890031595290337804420),(74,125908914184313),(76,122106193731489567057715232),(77,14429765779),(78,138553834774552),(79,1153047961397608636),(81,15503999183),(82,69823350775825),(83,2150098844208105591414070947512326),(84,14905541226988472582185),(85,21103644531931258745191346492688875524),(87,9335020892328060756020),(88,8523579417),(89,32038895677780574146437148),(90,136903425425432),(91,69826370871355),(92,990909030103818292),(93,7969925792727263412359),(94,65289632094028340084744325),(95,9335016377730430844980),(96,105007723020317),(97,9445602264933595324561),(98,1139528367697264668),(99,14832099353),(100,1044953874094424145),(101,463922444504342535),(103,8043753302521682133125),(104,66498779337617298539855896),(105,68312389455026564260602003),(107,1139536064412590180),(108,15504023604),(111,982999349021018458678746128409),(113,127006546477231),(114,50583239565331),(115,990910679572750483),(121,65289927304999857340768406),(122,963840145017552961),(124,46733271146501),(125,9445872502353862099113),(126,1026867997530464281),(127,51682348367887),(129,84122639949876),(131,16911859736),(133,117107988783156),(135,86321931657268),(137,84122639835188),(139,117108257234996),(140,86321663090740),(142,117108525670452),(143,117107988668468),(144,5756068780064155664437),(145,1153060608063275196),(146,954848892909838389),(149,118208238657671),(152,140750441652377),(153,127008023158981),(154,1044961022799651021),(162,1044962121573064870),(164,9445872513898667016349),(168,1031448573777354885),(173,1139548710005170348),(174,32038895686789422668619804),(176,2040039),(183,2150168178825308814748739784933404),(184,14905446628855839596585),(185,1134991228871524484),(187,468430991934496847),(188,981900731069595794),(189,954847243776589908),(190,1121517267924459716),(191,121508518396059),(192,138552692940829),(194,8523481113),(195,12819341489),(196,257522056647699677509469937670),(197,972883632652992657),(199,2150145887743429896153079233118233),(202,1139537163924217958),(203,1139528367697559616),(204,16913473753),(205,66498963579883003948712076),(207,3911164653919979905044),(208,1153051262549614759),(210,119861197504711),(211,572008835024666671),(213,972895727750684807),(215,1135024214086041652),(216,51682885181459),(217,9150233644879728287764),(218,574473699433001616000639090821),(219,1139529467276009605),(222,4362461201),(228,1787965337627713540),(230,292756517445337105),(233,66526292639811),(236,106115556941876),(241,8560248631284359962759),(242,35738154827801),(243,3136252766444759228436),(244,125359158239381),(247,127558852821127),(250,107),(253,8486529200182671515712),(254,722988418740655753939327975428),(255,722987208043732520057752944644),(256,722988418703555085364703068164),(257,95119098552372),(259,972894631258988697),(260,92919806599220),(261,125905424130100),(262,65289927255444318319722641),(263,125905692565556),(264,125905155432500),(265,774711505958502453),(267,103366039478324),(268,1026915284114505781),(272,1017935026518900883),(273,1324114368627269641),(275,139102516387892),(276,486445391383175204),(279,139103724937380),(281,12953387048),(282,130857387614374),(288,1135012667737169945),(289,69824827482144),(295,571992889958408224),(296,10470162465),(297,1044962122311327879),(299,747633275828412441),(300,7969961827575019020423),(302,125907034955828),(307,972895727750684820),(308,139103590424753),(310,454917993894682649),(311,12483674284),(312,2150158271677774314969489882955825),(313,5704802357),(314,69826102444097),(315,32038895677780574146494492),(318,139100905914525),(320,554003234286264358),(321,17614096554156082120668584334258864148),(322,16913473600),(324,29140346839060),(326,463926289976598566),(328,127005539639431),(330,141304223694912),(331,1153049063392125093),(332,127008022872199),(333,864726316317114392),(335,76473118312215738227761288),(337,66527634841684),(338,139102986444973),(339,292763115857354777),(342,119687567144357779625836585),(347,1139547059529613432),(348,1139540462795194525),(349,29139474259987),(352,117108257243269),(353,864776892040003604),(357,103366039732276),(360,140750441676852),(361,982950687764323439362969903122),(364,136347495440447),(367,84122774044758),(370,97867541938228),(371,1135024766794539060),(374,12751913012),(375,15089733919008555704326),(377,139103590424764),(378,103366039601204),(382,106115557187636),(383,50033617797149),(384,1466420),(389,238718270792998917),(390,106115557072948),(391,846774597487591476),(397,103914923008052),(398,103365100077108),(399,139100905775156),(400,139100905906228),(401,139098758217780),(402,12617809972),(404,139098758094900),(411,1153027620096835756),(412,391835709717291015),(413,1153027620096835759),(414,139100905914420),(415,139102986444974),(416,9335097462319429984424),(417,127008023134361),(418,968391031027605556),(419,4021840609816753848364),(420,1139538264443338957),(421,139102986444852),(422,4095636594410358423596),(423,51682214150173),(424,97868145918004),(425,1139528917520195732),(433,136904768675993),(434,32946032777861764011622428),(435,36573806527539157284364295),(436,9150431820312004722740),(437,11745280052),(438,1827021),(439,712789),(440,1135033565236371561),(441,122060220833945),(442,9335025395928627650612),(443,139101174136884),(444,139101174267956),(445,16980123808),(448,125904350126132),(451,1139536058171293783),(452,1134990674685763605),(459,8523595835),(462,887312490618208308),(463,1139541010806177961),(465,139103590449316),(466,15504023757),(467,35738154770449),(468,31435797845041965414162437),(469,968358592548855860),(471,1044949476047364105),(474,968391028141875336),(476,139104932782233),(479,2040001),(480,7969952820925654245509),(481,7969952794534355206277),(482,262471398990104467993576652804),(484,105563585773601),(485,414377898989232148),(486,959348643239321652),(488,80273342496835),(489,32040223973969267557703684),(490,1044961571145883813),(491,1031422181739896884),(492,689132665597231156),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(499,9335016377178527531072),(500,106115557081140),(501,7969961797884849471620),(502,1459221259950268420),(503,990909030104408212),(504,15369781453),(508,16712007873),(509,9445872503453373489309),(510,1026937276964839556),(513,70126220906306277253628040),(514,1468220762757849094),(515,633901772789732092961577214100),(517,139101174472756),(522,125905423990836),(523,69823804943402543954854023),(526,855775192692465684),(527,125908847091925),(530,9335034403677772824780),(532,117108995465268),(533,534854177714488231954710855812),(534,1040453574142926998),(535,463926291520200745),(536,490934144717955118),(547,6107619353),(548,76170296349823742843740306),(550,972895730838061206),(551,990910129816936500),(553,112709740839044),(555,16913187028),(556,113809252466820),(558,7969952812676565639318),(559,120406322233476),(560,35738288988177),(563,11073994836),(564,6308864032),(565,1153060607525888052),(569,262473817100029646079260827668),(570,972894631594532997),(573,887265758219247657),(574,7969961801733610037300),(575,262462633281675482617090310160),(577,1153060607123234868),(580,69823350833177),(581,468430992672677920),(582,118207835963539),(583,8191327264453851922564),(584,108312969494662),(585,32040260876468459569094676),(588,968366838886064180),(589,1139479978447175704),(591,16980582613),(592,1139548705977974836),(593,127558852403350),(594,9445768899769209946280),(597,4021732517378718572590),(598,1062977070776754213),(601,139098758258740),(603,14832812064),(606,11141300276),(607,1031430428882436148),(610,125906699231284),(611,1071984270166999255),(615,139098758209588),(617,1044961022799028276),(619,864775245390053404),(620,120960709206164),(621,1139537709519003701),(622,50583239294995),(627,127008022667411),(630,5756068781163868618805),(634,16711688345),(635,1837514832556367876),(637,14942245541958624911366),(638,972894631594500229),(640,896268008732377110),(641,117110606028852),(642,105563183808564),(644,614084758375580213839393767544),(649,28109923657511829757960209),(656,977398225181523992),(658,2576128489248662484062457617948697),(659,69824692854809),(664,117658012811350),(672,106114818867366),(676,391859900382445593),(684,118207634505854),(693,69826371084375),(700,69825095983126),(701,69824827490369),(702,572013783364026447),(703,1139529467276009619),(708,8456429653),(710,14295220344),(716,139101979811997),(718,15436906723),(721,3800484171886811750438),(722,2064479),(726,16711983297),(738,106114550431894),(739,292768063793922065),(742,139103590695108),(744,1153060607593136285),(760,9445872482558088060952),(761,995412629462950021),(765,16711983319),(771,1044962122512515238),(775,9445872506201683009693),(777,1139540463332327612),(778,441403896880578610),(782,200118431744044),(783,117106445066327),(790,1139540463332065373),(792,85772108046369),(798,16980582615),(802,896314743211597958),(804,1139548160719028412),(812,3689713644246086500356),(820,1044962118284075095),(841,69825297096763),(848,1035953267077488745),(852,8523726913),(853,1044962121640173704),(863,972895730300928153),(867,1751936540138848260),(868,122105418783588687511167017),(870,1787965337157812228),(871,414377898519330836),(872,1040450275608535175),(873,1823994134176776196),(874,1842008532686258180),(878,5534315989077550432276),(880,16912187424),(882,118761685926023),(883,1783483730917580844),(885,7932982731997319053328),(887,292768064599228445),(888,544992186539229222),(893,3252517),(895,76473118420327971163889852),(897,3252519),(898,137998776655966),(899,3350823),(900,1769972931565568044),(901,32038858743756181790359570),(902,1783483730447679532),(904,1819512527466643500),(906,544992186538844167),(911,14352044320389790793794),(912,14499618272979467206722),(915,106114818867350),(920,1035947774888738918),(922,3837377657284981891077),(923,3252549),(925,3318085),(928,14905541226988472623148),(931,14942340130748496445506),(932,4464598510126361813012),(933,14610298737421724516418),(936,238713322386694149),(941,109407715909714),(944,292758717542432797),(946,3318109),(949,80273342496875),(950,1067409743313969188),(952,1026900988382969956),(955,954843394345042004),(958,864771401797632064),(961,138548264091780),(962,80273342496894),(963,963850593599782998),(964,7305671841799350550630),(965,684627416702812184),(969,130857387729111),(985,544994935452770340),(986,3984965149811403989012),(1000,1777731),(1001,864775251229179968),(1012,292768063391211537),(1013,9445795942810135167150),(1014,51682750996505),(1021,9335169515514951745656),(1023,15053020596840490975298),(1024,76473819473161766634635384),(1040,2150098844208105591415719610859524),(1051,46731190542358),(1057,5839167513),(1066,1117012568181407864),(1070,1116976830361927800),(1073,1116972980930379896),(1082,76473265944723366846775390),(1107,2150158271677700482956648545353745),(1114,5132068674705623946038599567777845),(1115,382835107532316694),(1119,69825297276990),(1120,2150185501824502583400235148558340),(1122,382838957232504857),(1124,1076464776492998806),(1125,32989308690452),(1127,1130524467246309524),(1131,292763115857379348),(1132,130306355789908),(1134,977386680309416000),(1135,119307280253012),(1136,119305065365528),(1139,17181909208),(1141,1044962118485401687),(1148,999917878961684615),(1150,14905446628856040955950),(1154,9150274193224595308596),(1155,1153060608197492924),(1157,262470492037476332793191841836),(1159,83021651435585),(1163,118210855846020),(1164,11946606655),(1166,127006546428054),(1171,69823350931488),(1173,9334921799939770204295),(1174,9335025395928627650708),(1176,468430992873914404),(1179,119307280253014),(1180,1139531116745236676),(1181,109413353537668),(1185,1044941227764777096),(1188,8523571262),(1189,14161330326),(1192,46733808001044),(1197,382835107062530056),(1203,454899300049461268),(1206,7969714102104837128325),(1207,1044961022799683748),(1208,382838957635182617),(1209,16712007893),(1214,8523358256),(1218,382841706011574301),(1219,9445872513898264404125),(1221,69824827506758),(1226,3837386660635610390535),(1227,292763115857453076),(1228,3837377660034230853670),(1229,292763116058705949),(1234,81919455002649),(1235,47832312815641),(1241,1153027620096827559),(1243,8523579424),(1244,22541666271249),(1246,83015275585556),(1247,81919790981188),(1250,9445872504002324045969),(1255,1031445275242807444),(1256,17249017982),(1257,139101174177937),(1258,1139538264443338916),(1261,382835108740366361),(1262,108307600261140),(1265,69825297104947),(1267,51682751021085),(1271,14966030368),(1275,69825163092000),(1285,69824827367449),(1286,141303956013140),(1296,972895731307806868),(1297,122604070322241),(1299,69823350874141),(1301,2040023),(1306,117657945956485),(1308,1126026365982359730),(1309,118761685827731),(1310,1117010915222388856),(1317,314470321470415540720478142508),(1318,69823350931481),(1320,999919528296767638),(1321,1035943924047462534),(1328,972865490711134341),(1329,247613700556247612757293187076),(1352,11946737727),(1354,2072825),(1355,9150233644881339097129),(1358,22541666254865),(1364,17282012711237326575327518455906025508),(1365,8560262111843518054532),(1372,999917878961815702),(1377,382843355748802580),(1381,6107602976),(1382,574473094822490829554969542788),(1385,69825095966752),(1388,46731391868947),(1389,14831829024),(1390,1153060607593504956),(1391,127008023158934),(1393,32040297616812779986280454),(1395,32038784983802034472189980),(1398,8781690634858913194150),(1403,7969930302377627287687),(1404,141303888748664),(1407,127008492937429),(1411,14647097636780345917465),(1412,1130524467044843668),(1416,69827176046639),(1418,69825296998447),(1420,9445872482560639369390),(1421,136354073288824),(1423,3099395315889445421062),(1424,4021795574921199894572),(1431,14610393321811133169730),(1432,32038895664264827462058000),(1434,32039854998555396720312336),(1440,138552894742660),(1441,66800973678358627643179140),(1445,382828510462550021),(1452,486445941273698372),(1456,70126110225840184721735812),(1457,1044953874094497927),(1465,69824827531289),(1466,69825297129531),(1467,122060287959175),(1470,2040021),(1471,2097401),(1472,3837386693622905561120),(1475,1022438075987951764),(1478,140754200223897),(1480,51682751291421),(1483,1153060609606852828),(1485,972875386315767943),(1498,990912328840544404),(1504,972895731307823254),(1511,16712007895),(1518,990910679573217413),(1520,238708374383042582),(1521,29139004497942),(1524,46733807820825),(1526,990910679572783237),(1528,544991084745760809),(1531,139104932765849),(1539,9335178530960543547549),(1541,972895731106570390),(1543,12953575596),(1547,139102651064525),(1548,9335025395928627650713),(1549,1139528917520195737),(1551,1153060607593439420),(1552,1753183),(1563,121506840436823),(1565,1153051262549876912),(1570,16980582569),(1572,97867676172351),(1575,118757994471559),(1578,83571340140629),(1579,85770363445333),(1581,752158319288533062),(1584,88859885128367218314510342),(1585,972895727280791687),(1589,1139548160517439581),(1590,1139540462862344349),(1592,981897982155882520),(1603,9150292209824074612856),(1615,8523522077),(1616,8523358268),(1619,14967087310),(1629,19948751844240868136501252),(1638,454892702778335252),(1644,47833118089236),(1648,120960574496901),(1655,972895727750684808),(1656,118209446723737),(1657,972865490711109768),(1659,6308929565),(1664,35738289045529),(1665,468429893160902701),(1668,391859901187923993),(1670,15089914069593136472110),(1672,2150190453584401461496005454520324),(1675,51682415747097),(1676,118210252030105),(1681,382843355748802585),(1683,454896551270432809),(1684,69827176489039),(1688,7932807100959311429777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2755963 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xffc233898b110d 0x174310802d087a 0x25bc2da83f10976 0x135400d8b87139e) (w 0x4c28885f707e6 0x149200dc095008e 0x1e943f180378a26 0x221c4528819108e)) (q (w 0x66c128858f0f8a 0x308403980a103c2 0x10343e8843d08ce 0x1334036862107be) (w 0x25bc2da83f109a6 0x2e1c4e78bb5082a 0x254023808f09aa 0x2c1f985f700b6))) (q (q (w 0x11e00985110036 0x221c4238a0b1161 0x4c288808f0f8a 0x184a027c01b0016) (w 0x18841d185b50636 0x6c04a85f707e6 0x221200dc04f008e 0xc6c35840478ae2)) (q (w 0x27dc457404f939e 0x1462ae87e1038e 0x19d433d804f0a86 0x22b431083a30b6a) (w 0x135447085f707e6 0x144428e801b110a 0x144470404f8026 0x147400d888509aa)))) (q (q (q (w 0x22b42a180130a22 0x146009851d0036 0x273c5c383f100d9 0x294a02dc05107e6) (w 0x1740068151146a 0x2e1c02d83f10146 0x23c1f989a5139e 0x7440288511110a)) (q (w 0x2374027851d11c2 0x13e009801b09aa 0x22b41a086c101f5 0x13c1f985f700a2) (w 0x4e009851d0036 0x7200dc0730175 0x344418a401d888e 0x15dc1cb404f847e))) (q (q (w 0x201c409827480a3 0x16e40d8233100a 0xc7a02ec3571195 0x21d43358355118a) (w 0x7ac0f340738d6a 0x3c42da85b707c6 0x25e07b83ca812b 0x28658882a90501)) (q (w 0x13da05dc9bf061d 0x24dc47c40fb8daa 0x2aa084c13d09e6 0x17c42c740ab8ea2) (w 0xae0158a208237 0x15dc15285430235 0x1f1460786c10f8e 0x53600382748237))))) (q (q (q (q (w 0x131402d41518f7e 0x6060c087e282cb 0xce43d80331111 0x15820c8c9950155) (w 0x16a0c9c45108b6 0x2fc443419b988a 0xbf40bf83aa817f 0x113c1ce83db03b2)) (q (w 0x2f020cec117068a 0x45c09e816b00a6 0x4fc0b540538a2a 0x70e3618b8c8347) (w 0x9620e7c26300b5 0x16c41fe41d98856 0x3424b82590882 0x78603b813d0a1a))) (q (q (w 0x105c2eb82c90159 0xbc402d405f80be 0x79e105805a815b 0xbb2105cc0f05d9) (w 0x245c5b0423384ba 0x180c4a184bf0412 0x16424c85190116 0x4fc1194059817e)) (q (w 0x4ac23e8862847b 0x8f405f423f8a32 0x67211ec00b1122 0x2040d1405380a6) (w 0x4fc1b5419d8a32 0x44c0ce80be8347 0x6761bb808c8227 0x4f449b89170a15)))) (q (q (q (w 0x19fc165424590c6 0x2fc18e8103048a 0x78422642458016 0x24dc084891706da) (w 0x14c0818863027a 0x14e0058113017e 0x42609c813d10c5 0x424029893702d5)) (q (w 0x2c0898245017e 0x134407983aa80a7 0x8fc03b81d710c6 0x85413d8053126e) (w 0x2fc0898109048a 0x2c02c823d0b3e 0x14c186820a80a7 0x2c05f81130212))) (q (q (w 0x232029c0bf0386 0x14c279800b056e 0x14e27a819d022e 0xa4202cc07500b5) (w 0x180402d40758602 0x4f448b8bc0811b 0x3ce1da80bf87d6 0x340a084c25f00b5)) (q (w 0x2cc13b83150cde 0x44e32082348167 0x45e3fd88010d5d 0xe7c60780e30949) (w 0x932071c2a5067e 0x1c0c0f989990446 0x208209cc70d068e 0x1041d682a70556)))))) (q (q (q (q (q (w 0xd740ac81530766 0x329c56e419d81d2 0x14541f541c38b06 0x82e475805a83c3) (w 0x101a111c41500b5 0x31c277423d8aba 0x51c1ef83db0242 0xd2c272848e847f)) (q (w 0x116411f858306ee 0x943c3878508be 0x26f4287423f8f06 0x8f42c180dd0376) (w 0xf6c0128787047e 0x117c22c83df07ba 0x215211ec7830d82 0x117c22c823d077e))) (q (q (w 0x7843c3423d88a6 0x31c427a8863004a 0x114c22f8459047a 0x2fdc42a423d8f06) (w 0x11640f08787004a 0x7863c1845308be 0x8fe274855d0241 0x1164012849f10a9)) (q (w 0x9163c1845308be 0xb0c09389ef0a19 0x288427480dd0a86 0x7843c581d107ba) (w 0x2bc11e877d07be 0x9143c3878307b6 0x2be12287870a22 0x2bc288823f1441)))) (q (q (q (w 0xf6c0f082450f0e 0x124a057c3df0f06 0x17343b8876b0376 0x1ddc07883e107b6) (w 0xfaa0f0c783015e 0x117c05784250a32 0x8f63c1845908a6 0xa0a11fc60300b5)) (q (w 0x2e042a5874711fa 0x7440f08ad30916 0x3c41e8876b0bb6 0xf6c2e6877104da) (w 0x1ddc11e878b07c2 0x2bc212863d10c6 0x1e0c22c845308be 0x11c4218813883c3))) (q (q (w 0x178412780b70926 0x16c31981d10e92 0x1cc43c485eb098e 0x8c3be896703c2) (w 0x17343b883dd0ed6 0x1ddc07883e107b6 0x18f4431823d0f16 0x114c22f80af084a)) (q (w 0x2de3c2878308b2 0xa8a09cc36f03a5 0x5c0bc41d386de 0x860ca802082f3) (w 0x1ea0f0c05309ad 0x147c27e407b83aa 0x9561808540848b 0x832069c0d501a5))))) (q (q (q (q (w 0xabc05040d58a32 0x83614983648143 0xd9a00fc0ef003d 0xba402d40ef8b2e) (w 0x97e175805a84b3 0x16a102c20500b5 0xb8402d42038406 0x9b62fc805a84c7)) (q (w 0x16a141c5e700b5 0xb8c02d42a18bda 0x216042805a8547 0x16a044c08900b5) (w 0x1fc02d408b8116 0x1e603c805a80ff 0x16a104c20900b5 0x8b402d4225844a))) (q (q (w 0x20e041805a845b 0x16a115c22b00b5 0x98402d425b84b6 0x8e611d823880b7) (w 0x84a10ac23b0429 0x74406f42138476 0x3ae075819e81bf 0x54c00c80dd0645)) (q (w 0x1ddc2878127106e 0x116422f842507ba 0x8f43c58453015e 0x2dc0e0878307be) (w 0xc04340868f1446 0x2dc1ef83e10f0a 0xb445a1834a8033 0x643be86c106ee)))) (q (q (q (w 0x2dc0578783047a 0x2be11685d28033 0x25ca05bc0ad00b5 0x19c4026419f811a) (w 0x2aa026c3110312 0x25cc22b423b8672 0xcba11ec5ff09e6 0xa8c12f826f060e)) (q (w 0xa9e03c826180b6 0xb4154c09b0031 0xaa603f82a88567 0xfb215ac67114c5) (w 0xb0e27082bd88da 0x4241958205181d 0x1c54021895a840b 0xd74013819c858b))) (q (q (w 0x1b4a013c1c501d2 0x5220cec4fb09ba 0x9ba0a4c69906fe 0x241a0e2c25f0546) (w 0x8ac35f425f852a 0x5ac64384110593 0xb2e0458519027e 0x6d6006851f0369)) (q (w 0xb46045823f0881 0x144449686e50a11 0x5a2170c4c90aba 0x4ec00c42e3820a) (w 0xb8a174ccf302da 0x943db42e3826e 0x9401042eb8f8a 0x62010c4f309b6))))))) (q (q (q (q (q (q (w 0x99c53081ab0202 0x99e09f81d70357 0x3ee2f0873501f5 0x116022804b02a9) (w 0x8e2025c5f317d9 0x82421442f196ee 0x5a404281de85ef 0x103c201408582d6)) (q (w 0x2f7427642fd8542 0xc16046868a8607 0x360068c6301e5 0x812079c22d016d) (w 0x98c10c826f060e 0x8b402d810904b2 0x8b44a542058542 0x71212cc13f0686))) (q (q (w 0x716678805b060e 0xba2164c9170591 0xbc01542e98786 0xbe11682a88057) (w 0x26c19682bf0471 0x62154c3090282 0x16a09dc13b026e 0x266215fc22d0542)) (q (w 0xa0c30343078bc2 0x8ac1534283845a 0xcac0c3825a854f 0xc462cd85cc830f) (w 0xc341f4822504a9 0x21e4009889284ab 0x10c417d8ccc861b 0x5400880188637)))) (q (q (q (w 0x1fc00c4011802e 0x5e184801580b2 0x141202cc2030649 0x12f2081c1370206) (w 0x162101c22b0286 0x14ac30a40598642 0x43416480188643 0x7c0e442c98202)) (q (w 0x32ec0de870c8647 0x7c56c812d0392 0x3c446b805504e6 0x156078815902a6) (w 0x318201ec3f70079 0x3be2cb80ef080a 0x16dc1f1867d0175 0x72c17f40bb8b7a))) (q (q (w 0x7260c0858e837b 0x72192c1bb0f89 0x20c3c2401d88d2 0x1b241d6434180f2) (w 0x7040c743458762 0xc5425684e2831f 0x235c3738344868f 0x4b403486cd0da6)) (q (w 0x6ec0a981590252 0x166c2f283488253 0x84403e803c825b 0x1f61f684e0807b) (w 0x3fe2ba80ff0351 0x245a026c1f30099 0x22c160850b076a 0x6a628884c9027e))))) (q (q (q (q (w 0xf2208ac1150031 0x315c43d43458382 0x40408687848693 0xd9e439827486cb) (w 0x30e360837f0185 0x9d21b5c69312e1 0x212c1b3437783ea 0xbe462489e286cf)) (q (w 0xe0e154878486fb 0xe1652580911215 0x1c9a1cbc55f0021 0x57418a439d827e) (w 0x2345e7415d8626 0xe7c16587c2873f 0xed601483d28757 0x1aea0d3c573034d))) (q (q (w 0xed21ddc5730c6a 0xed6561831912ce 0xed216cc39f05b1 0x15143ff890b1a1a) (w 0x25f21dac05d0a96 0x1c5c68b84a905ba 0x15cc1d6835b0e12 0x22bc43088a1076a)) (q (w 0xeac07882d900ba 0x25f216ec39f0382 0x15142bb8d1704e2 0x22bc43088a10a96) (w 0x69c1d580f100ba 0xe7c45782d905ba 0x190c09a801080bb 0x4d6332865d0cea)))) (q (q (q (w 0x21da0d3c2af0699 0x1761cf805d05c2 0x9c63f08a27115d 0x34a02ec39f00ba) (w 0x305c20f80110b3a 0x132427681211816 0x48602e88ac81a7 0xd6c1ab8a4b0d51)) (q (w 0x151443282af9942 0x152c15742d98a96 0x1a3443c89d10a8a 0x219444e8517033e) (w 0x1740908161011a 0x15443b280a880bb 0x1aec0d3897c8153 0x1aa2090c395088a))) (q (q (w 0x2a4225897d034e 0x32841ad83570242 0x135445088af0aee 0x25240b740a980ba) (w 0x15dc0e883950776 0x135443088a1115e 0xc0c56f40a98152 0x13240a384d90a22)) (q (w 0x11ec27441218306 0x226c00985111122 0x150c26480a90242 0x188404a40a980ba) (w 0x562090c59b0bc6 0x74445f84e1075e 0x420d3c39501e2 0xb7631083a50572)))))) (q (q (q (q (q (w 0x1fa43d184b9034d 0x22bc2f5840f072a 0x21dc45785771136 0x22ba0d3c05d0152) (w 0x152c2a28861055e 0x69c0548877055f 0x22b460d82708153 0x69e05487c310ee)) (q (w 0x32841aa86ff0685 0x22b42a188af0bd6 0x2a644d80a90f86 0x2a605482af034d) (w 0x22720d3c51b0355 0x58605481610c7a 0x168a0d3c13f034d 0x13e5a58159009e))) (q (q (w 0x13c16784310f69 0x74418c835b06ae 0x5f2027c5dd03e6 0xc320bec87908f6) (w 0x18f40be41ab8c7a 0x2a402e85430356 0x18f416c417d82c2 0x27440cc86848357)) (q (w 0x18f444985f50356 0x6ae4a88ccc8333 0x22941c4804f0f89 0x152c0cc863d10ca) (w 0x1e920ccc3b9009f 0x22c40d381d5014a 0x602027c04f0332 0x5f426a804f0c7a)))) (q (q (q (w 0x13e02e80a902c2 0xa14027829511cd 0x4d202ec517009e 0x97a054cb970c42) (w 0x4d62a1884506fe 0x8a444d83fb15d9 0xcfc2cc88550c86 0x18641bf81230292)) (q (w 0x22440f988910c1e 0x13c4228543026a 0x2f7409980d28247 0x34e28884d909d2) (w 0x17426485430246 0x34e26480d28247 0x48e02782950245 0x38a09ac2630675))) (q (q (w 0x261c33c860f06fe 0xa5402788450a86 0x1a6405440e3809e 0xcfc0568b9704da) (w 0xd5420e40a9852a 0x3a46078135044a 0x1f0c09180e30fc2 0x150c19f82a5052a)) (q (w 0x38e027805d108a 0xa941bf80ad066d 0x303c06181b28247 0x150c14a82a50246) (w 0x15343f087c301e2 0x17442280e310ee 0x17602e88ad009e 0x3445ee8105017d))))) (q (q (q (q (w 0x13cc43b84c90a42 0x2fe02e81470a86 0x2fc2a681310fc1 0x211402e88ad052a) (w 0xee442340bf809e 0x17405f84f5009e 0x188461d87fa809f 0xa5405680a904da)) (q (w 0x303c58c405d8742 0x22405b89c5044a 0x774056823f0972 0x13c4db408986f6) (w 0x2fe45780a98376 0xfd422d8409019d 0x1f0a061c04b0106 0x24644f140bf817e))) (q (q (w 0x2be414b40d185f2 0x73c09f82250b8a 0x22c11f80ad00b6 0x218a071c845017e) (w 0x146400682c10552 0x68468c400d827e 0x188417987eb076e 0xdec36085f704d2)) (q (w 0xe7417c83168247 0x64c653413184f2 0x171411c82a516ee 0x4c609f85190262) (w 0x2ae420483b70385 0x4fc28c86bf1a32 0x8e40928b9a8293 0xd5404f89b3064e)))) (q (q (q (w 0x22440f981490262 0x1464360837b0246 0x3443b87e101ee 0x22b405f884501c6) (w 0x19ec051400d84e2 0x146409f8343089a 0x2fc006809f881e 0x5a40808014801b)) (q (w 0x99c42240e382da 0x3de05f8519001a 0x1464257840905a1 0x3416580be8247) (w 0xf8c21788908263 0x1024220843b0bee 0x113405f8519095e 0x2943d1808701aa))) (q (q (w 0x146400688af027e 0x3dc44d8131017e 0x92a006c0bf013e 0x142a052c21d0142) (w 0x2a442440bf81aa 0x1b82054c00d077e 0x13c054863d03a2 0x3431e87c5001a)) (q (w 0x13c2ff8362809f 0xd04102400d801a 0x157409a85d0809f 0xa54044829506fe) (w 0x3442288ad056e 0x2a626d88ac8113 0x22b42ae876d18d9 0x22440f989a70fc2)))))))) (q (q (q (q (q (q (q (w 0x226c2a488770026 0x22143e181bb108a 0x22140548089001a 0x340234089801a) (w 0x1c343a085c6808f 0x19e03386cd0da6 0x22143e18cd90111 0x18c03340a9801a)) (q (w 0x7cc2ee819080c7 0x32ea033c1d101c2 0xd6c1ab80630196 0x19c0978ca102ae) (w 0x228443084db1136 0x224407080ed008e 0x2a407888770026 0x7440068885115e))) (q (q (w 0x11e45680890f86 0x104c11b867d00bd 0x217408288630522 0x17e28f8ce10126) (w 0xafc0da82970431 0xa54045823f039e 0x211402e8047015a 0x33a02ec00d056e)) (q (w 0xfd425d84cb0a02 0x2bda031c51f048a 0x1abc08b81e9095e 0x1c1408280191256) (w 0x4c031885d02d6 0xadc442837b0a3e 0xcc2031c047001a 0x5fc13f839b0472)))) (q (q (q (w 0xc2426680db09d6 0x1dc0b1815f10c6 0xadc28f80630102 0x11c1bd81d7001a) (w 0x17c35587fa80c7 0xa9202fc5eb0a3e 0x133406d827b02fe 0x57c431891d0612)) (q (w 0x17c040807702c6 0xdec4e981d700c6 0xadc02388850ade 0xa5402e88af001a) (w 0x218a02ec845115a 0x303c198823101ce 0x94425b82a5067e 0x237c160818b08ba))) (q (q (w 0x11c456836f056e 0x21140068885024e 0x5c130405d80ba 0x5e150822d065e) (w 0x78a02fc1050229 0x22d420686530ca2 0x19dc03683df183e 0x30642bf81b7040e)) (q (w 0xd5443b88df0aba 0x32841b788ad0fc2 0x11c0068885144e 0x17a023c8af00ba) (w 0x224a02ec16b054e 0x1ee2031c7c5011e 0x2a5444340678a62 0x2260b7858e80db))))) (q (q (q (q (w 0x24e04180790031 0x2a6006806d008d 0x32e023808d0d0d 0x1af4006819f08ad) (w 0x21ea065c0470196 0x127c02340db833e 0x3860548047047a 0x2a4070836f1071)) (q (w 0x2aa073c047077e 0xce4037884b10e6 0x39c0e880e106de 0x2122037c0a90196) (w 0x2ae0378047077e 0x1bc43d849f1161 0x2ac0548d09008e 0x11c07080b480df))) (q (q (w 0x1bc033836f00de 0x65444e400d801a 0x1f8c01287d6808f 0x1be139884a80cf) (w 0xacc129867d0531 0xa8405680b704b6 0x15fc00c40a9845a 0x13cc10580468157)) (q (w 0x2cbc01a40b5801a 0x2a444440358ef6 0xd6c52640cb9092 0x39e144827681c3) (w 0x1c9a076c1510f8d 0x24207bc1410612 0x1040ac40918aee 0x4560748be1020b)))) (q (q (q (w 0x13a082c10502a5 0x13e11688890136 0x45e44e8023107d 0x8c41d412f801a) (w 0x150c06e84d88263 0x6ec0588153026b 0x340988adf024e 0x2a441c4149825e)) (q (w 0x526097814910da 0x52444380a9108d 0xa432c40a9825e 0x454367859301ca) (w 0x71c075854d17d2 0xc8c386402981e2 0x6ec028815302b2 0x7c1e240e581e2))) (q (q (w 0x2440ac81050c72 0x3940dd80b115b2 0x227a054c0a901e2 0x163a054c0a90196) (w 0x155c1cb40cb826a 0x9d405440e58c92 0x1f9413e80e481d7 0x51408982350cea)) (q (w 0x103c11680af04ae 0x22c4444889f0542 0x2a60fa80a901d6 0x9cc04982fd1095) (w 0x1f44427840f1476 0x9d409740e590ae 0x32e065815281d7 0x2bfc09385650376)))))) (q (q (q (q (q (w 0x8c41c411395be 0x4d6011800c822b 0x32a054c0e50151 0x2b7c57f81270aca) (w 0x396141886e8197 0x13cc02382a10169 0x8405ac8b1001a 0x1f6a010c00d0152)) (q (w 0x3c4074887106a6 0xd6c0f240a981ba 0x22740548289025e 0x55403082fc8153) (w 0x4be56f81270a22 0x4bc06e81331441 0x149c072412f8a22 0x3961b0831903ee))) (q (q (w 0xdf4319815d0d75 0x54c093822d0baa 0x9ac13281bb0aee 0x2a420780e50542) (w 0x394078811481cb 0x2a409780e1001a 0x20c2ac40e58042 0x20e56f851105fa)) (q (w 0x20c43d80f111ad 0xa0c02788490372 0x2a4279840f01ca 0x1aa4423404f8042) (w 0x175433e86330a82 0xa84207822d015e 0xa1c054804f1162 0x4c4006404f8042)))) (q (q (q (w 0x222426d80e10107 0x13c023802109b6 0x2d44434021801a 0x3aa010c04f0042) (w 0x1c32027c1f510ae 0x11a459a84870122 0x6142bb8acb160e 0x3c454e81bb00a2)) (q (w 0x1bc0fa81351072 0x74406540918226 0x3e00782dc8153 0x244054806f06ed) (w 0x2122048c04f0042 0x2be00680a98046 0x15640158939019d 0x103c56f85110266))) (q (q (w 0x3c0d588948057 0x17ac1f184a304fa 0x18401387e50dd6 0x7440a98159024e) (w 0x3c40e6886903ea 0x2bc44f802b10f6 0x20f2007c0210122 0xa4c3a480918046)) (q (w 0x45407881210632 0x2be0f6800d0226 0x2bc1ad82d503c9 0x13e0078021009e) (w 0xac43d80f1132d 0x13c44f80231092 0x3e010800f001a 0x6143d284a70781))))) (q (q (q (q (w 0x14440938b411372 0xae458840f15be 0x1d2c0ba839901fd 0x2b2c23486f30e1a) (w 0xc9456c8b0700a2 0x229443285270b4a 0x227401588791162 0x1ad2027c00f0042)) (q (w 0x224c3c986330b4a 0xc6433582930e92 0x22c402781ed062a 0x34015887901e2) (w 0x3e0078021113a 0x3c02384db0261 0x213c07a402b801a 0x11c26d802b009f))) (q (q (w 0x2222015c00d001e 0x3c023802b09b6 0xaac23f402b801a 0x333418382fb13c6) (w 0x4c33488930436 0x115c4528a9d0bd6 0x2be443856f001a 0x163c23487670aa1)) (q (w 0x52c0a782ef0af2 0x7cc2f0824900ca 0x4c33488930436 0x15bc05780e90bd6) (w 0x115c43280470042 0x34007888706de 0x6c411d40218056 0x82057c56f03a2)))) (q (q (q (w 0x3c01588871416 0x34a007c02b1162 0x3240c24021818e 0x15fc0618093122e) (w 0x2a4288823f0042 0xd54635402b801a 0x19d40788313068e 0xd5407c40b5812a)) (q (w 0x150c2a283d30d62 0x34a427084df08da 0x19d405a866b0ce2 0x340488621012a) (w 0x1cfc07740c381e2 0x152c3ff87210e0e 0x7d4569848b08e6 0x3406180c78b2e))) (q (q (w 0x18b2064c0f103ea 0xc4c1a3809506aa 0x176c0fd82b50c42 0x56400f80410192) (w 0x3c409a81bb116e 0x1bc2df8115047e 0x2a4006800f0056 0x452015c083001a)) (q (w 0x34015836f004a 0x28417d8b308057 0x3ec6818a9d199a 0x8a42378189163e) (w 0x10bc2cb89950576 0x4c0488bf103e6 0xac0fa84d50bbe 0x34054800d001e))))))) (q (q (q (q (q (q (w 0x30c2fb8090812b 0xbec1064091801a 0x33343da831907ca 0xa404881f3085e) (w 0x177c0fa811501e2 0x3c0158095001a 0x2aa014c00d0152 0x1f443728021036e)) (q (w 0xa40fa84c904ea 0xae03782748043 0x8601481f50042 0x144423a86e50155) (w 0x15443d406f8992 0x21a401387e500de 0xa40e881f50042 0x1be427827480ab))) (q (q (w 0xa4015800d004a 0x2202015c1f500aa 0x94444409183a6 0xac019800d012b) (w 0xaec0c8402b80aa 0x254202ac00d0bbe 0x21b41f180b501e2 0x4c1d185f70c42)) (q (w 0x1540f581f301ae 0x340fa81d1015e 0x2a409c884e8153 0xa4007800d0042) (w 0x1b941c140218056 0x2a6264851108ea 0x2a443d80f10251 0x16fc45480270fca)))) (q (q (q (w 0x9c04a8032804f 0xac0108869001a 0x276a010c00f0052 0x9e07882b503fe) (w 0x674014c0cd0585 0x1be437e86c70e76 0x1bc2013c0f1004e 0x340788045058a)) (q (w 0x93417d80e68057 0x7c418580f9014a 0x3407885df00d2 0x348c39d82bc808b) (w 0x3c413b87110796 0x265415a89da80d3 0x25600680f10bbe 0x56400f8041004d))) (q (q (w 0x98200fc0f102a6 0x18411f83ff18b6 0x71c09381590a16 0x342013c0e917c6) (w 0x150c1908bed1682 0x122c2d280b10112 0x165c01387e3064a 0x16fc00983711126)) (q (w 0x3400788a510ca 0x8443c85110992 0x2c7c050831a804f 0xaec114846f01f6) (w 0x224c0f9842f132a 0x219401385df0026 0x8443c800d001e 0x2294192801c804f))))) (q (q (q (q (w 0x8401388870ade 0x176c063401d801e 0x2dcc0788325003e 0x219400e800d001e) (w 0xa0435a401f8042 0x1a2013c637043a 0x2302020c09503da 0x9c020802b0166)) (q (w 0x149c02285a506d6 0x3c443288a50bbe 0x7cc0144027801a 0x41439d819d0da6) (w 0x22dc5a5809900aa 0x3c400f802703a2 0x2294432800f003a 0x3e01088b10042))) (q (q (w 0x762b681770b21 0x3b200fc0230f61 0x3c3e2801f001e 0x8fc105400f801a) (w 0x861b782ea803f 0x38c16f807f12d9 0x540844027801e 0x8b400b8467026e)) (q (w 0x532014c2a1001e 0x106007802b828e 0xbc0b5404583ea 0x1354014402f827e) (w 0x1b4402f802e8053 0x114014402f8a2a 0x7e00f802880ab 0xb7a014c02f1075)))) (q (q (q (w 0xa8400b80b700fe 0x3c02a801f0052 0x9d40cb4017845a 0x1624444401f83ea) (w 0xbe00b802990f6 0xbc00f801708ad 0x5c0078147000e 0x3c04580f2802f)) (q (w 0x75c013401f8542 0x7c00b4027801e 0x17200bc00f04b2 0x22c28f81b51556) (w 0x7e00b800f047e 0x21ea017c8810081 0x244020801f06de 0x3400f8457032e))) (q (q (w 0x154011845680ab 0x222202ac00d003e 0x115a017c055005e 0x7c02a802f0106) (w 0x1c13a87ce803f 0x20e2017c00f028e 0x15dc0178a2713ce 0x33bc0d681a903ea)) (q (w 0x7c00785190116 0x22c164816a805f 0xbc02ac13f0a32 0x1b72017c01f001e) (w 0x33bc0b581ad01ba 0x17600f800f027e 0x15600f8055001d 0x5443d851500b9)))))) (q (q (q (q (q (w 0x3c17c8309130a 0xcb200ac35d003e 0x1f941ae80150182 0x4fc017884900aa) (w 0x3a00ac01f001e 0xef414b402f8a32 0x89432285c5065a 0x48c0e281cf089a)) (q (w 0x5ac67780ad047e 0x5ac092813f0116 0x4fc00b808b0352 0x7c2798027001e) (w 0x5600f802f002a 0x14fc670848d122d 0x5e1b98583194e 0x302c5e086e500be))) (q (q (w 0x3c09f801f8992 0x113424b81d8804f 0xc18a402f86da 0x91c10d821f06fa) (w 0x20fc1c282d703da 0x11a425487ff013e 0x6fc56985910b1e 0x3c09f8147000e)) (q (w 0x54028857703ea 0xfac4ee801a8007 0x374080844d0976 0x34c406a80bf00f6) (w 0x33dc3e780030f2e 0x20e4007813f0aee 0x5a001c027008a 0x4fc2648bc11816)))) (q (q (q (w 0x11a44534017801e 0x3c0a380070b22 0x11940d2401b8382 0x15d42868a510e8e) (w 0x23f4565801b0aca 0xecc1c8838d06b6 0x34c43d382db0762 0x51c003801710f6)) (q (w 0x7d4007813f002a 0xd2404b401b8382 0x1f941ae801710f6 0xbc5bb40178036) (w 0x404086891700ee 0x3c09f83650222 0xe44053401b802e 0x1c02f803f075a))) (q (q (w 0x7d40078015028e 0xf2a013c35d01ba 0xd74013887b0692 0x5c06e801b0fca) (w 0x146400188490382 0x1dc0074003801e 0x227c44b8274802f 0x110424b844c8037)) (q (w 0x1764208850d004f 0x5e00b800f027a 0x3c0a380070035 0x20400c84e70037) (w 0x5400685df001e 0x342ef801a805f 0x9c216401b802a 0x5c017801b081e))))) (q (q (q (q (w 0x3c09f85d9001e 0x5e00785190006 0x177c41f809f001d 0x5c00680150006) (w 0x5e2d281c88007 0x6e09f8519003d 0x8c00b401f801e 0x14640c5826704a2)) (q (w 0x7c007813f0006 0x22040154003801a 0x340228130802f 0xc4448003110e) (w 0x9e04780d6803f 0x5e00780170065 0xae1fa80bd0095 0x7c01281470139))) (q (q (w 0xc2017c00f001a 0x10c3868ae30e6e 0x9341ad83570562 0xb6c1d384611332) (w 0x3400f88a50002 0x5ca018c01503e6 0x21c0b381370056 0x1e940ea81110a3e)) (q (w 0x3c01788930062 0x7c012800300ce 0xb8c224402b801a 0x211c0eb851f02d2) (w 0x3400f80250222 0x62015c02b001e 0xb8c1748c4f0102 0xc033402f8a3e)))) (q (q (q (w 0x2aa2015c02b001a 0x349c222866f05f6 0x18c16781f3009a 0x6f41ae81cb1336) (w 0x40078147000e 0x7c0158025002a 0x2c843da4031801a 0x12a40268361031a)) (q (w 0x163c2c884690a8e 0x6b40ed87a50ae2 0x1c4238063005e 0x54000800f028e) (w 0x3400f802b004a 0x10443d402b8062 0x7c000802b10e6 0x45443c402f801a))) (q (q (w 0x4015802f0063 0x3a00fc01f001a 0x7c2f08003004e 0x17840318015001a) (w 0x51c00a800d003e 0x5c0cb400f801e 0xc006800f0046 0x1a6411086b0802f)) (q (w 0x1244212829d0612 0x8bc05183f70426 0x17841b788d90622 0x7bc0078457025a) (w 0x177c00180470b36 0x7c2ec800d002a 0x3c0018457002e 0x5c06b8456802f))))))))) (q (q (q (q (q (q (q (w 0xc00f85e1001e 0x301a001c00d002a 0xc3a006c003063e 0x47418f83750cfe) (w 0x102c1e3400f8006 0xc08d86c104d2 0x1574467800c802b 0x37c17f874a802f)) (q (w 0x7e0e888611142 0x5e001811d002d 0x8e00180570f71 0x9e0018c6b0175) (w 0xd5418f86310759 0x18844ea8675004e 0xc01e40278006 0xbe1b7806c8057))) (q (q (w 0xbb201ec00305c9 0xc17a403f8006 0x10e001831c8083 0x42a022c0030239) (w 0xc08f404b8006 0x1560018300809b 0x84202bc003041d 0xc205405d8006)) (q (w 0x18e001831e80bf 0xca2033c0031209 0xc1a840698006 0x1ee001833c80ef) (w 0xde203fc00306d1 0xc38540818006 0x21e0018ae68107 0x85a047c00301f9)))) (q (q (q (w 0xc1e640918006 0x25e00183d6812b 0x120a04cc00308d5 0xc1c0409d8006) (w 0x286001849a813f 0x12ca052c0030941 0xc10040a78006 0x2ae00184bc8153)) (q (w 0x782057c0030535 0xc26740b38006 0xe60018038816b 0x97205bc0030a05) (w 0xc28240bb8006 0x2fe00181fc817b 0x10a2060c00301b1 0xc08340c38006))) (q (q (w 0x32600182e6818f 0x2e2005c0030015 0xc0d740b98006 0x336001834a8197) (w 0xf62067c003044d 0xc00240d18006 0x34e001810e800b 0x79a06ac0030231)) (q (w 0xc02940d98006 0x386001823280a7 0x82203ac00300e9 0xc0d140e38006) (w 0x39e001816481cb 0x40a074c0030445 0xc02c40eb8006 0x3b6001830e80b3))))) (q (q (q (q (w 0x952077c0030405 0xc17b40f18006 0x115c01782b68007 0x894136818681e7) (w 0x15406380f580f6 0x1c207cc0e701b2 0xd5402a8153024e 0x70407480dd01ce)) (q (w 0x3d4423407181f2 0x39c06c805501e2 0xd9c43d407180e2 0x1c1bb40d98026) (w 0x4ac5b181de81cf 0x3ac28c80191276 0x17dc02a809f014e 0x1445c8808681d3))) (q (q (w 0x122416a80518aee 0x36412781f5124e 0x1f2043c0710382 0x674369854b0982) (w 0x2a203ec73b09f6 0x1c3403e86fb00ca 0x1c42cf82d502e2 0x1f2032c0d903ea)) (q (w 0x167c0b88065043e 0x19606c81f500e2 0x1f1a03ec08701cd 0x2322043c3a101d2) (w 0x197c1378559058e 0x9c25c805700ba 0x19437387a7066a 0xb3416782d505b6)))) (q (q (q (w 0x3640fa807100aa 0x9e2fb81470c42 0xccc2ac80d50055 0x91c035821b0f4e) (w 0xd7c14787e5049a 0x34041d9818f0716 0x7d402a8b07004e 0x2d2c44f85df10d2)) (q (w 0x70403880d90182 0x22bc03e88b1010e 0xab41d8402780fa 0x9e2fd80268057) (w 0xdbc439827510f5 0x9c01180070026 0x15e505886c8047 0x1f443d88431111))) (q (q (w 0x8e01180270026 0x4c41c80530f6d 0xd144f340278046 0x2f42bb80d30166) (w 0x8c029809f0fa6 0x540634027804e 0x5601180270f62 0x8c42480530f8d)) (q (w 0x20443c4015802a 0xfc0a1801900ba 0x21b405d800501ee 0x8c02a80131072) (w 0x1d2c31a8072804f 0x11a42a18b070f9e 0x6ec569862113ce 0x20d442385770162)))))) (q (q (q (q (q (w 0x30441f80710046 0x1760fa800b0046 0x25c02f8181136d 0xfc0a18a3d00fe) (w 0x211444280bb0376 0x8c02a801300ba 0xc2013c027002a 0x45a018c0230026)) (q (w 0x30401880010bbe 0x21da018c02300e2 0x13cc009803101e6 0x20dc3f24027804e) (w 0x49c0a18019012e 0x212400280f701c2 0x5401180551112 0xdbc009802710f6))) (q (q (w 0x16009802710f6 0x8c0028a95108d 0x62002c0050b5a 0x13aa009c0b70122) (w 0x26dc0778543012a 0xddc00387d1011e 0x5600281c10992 0x7d400a884b04e9)) (q (w 0x134071803c802b 0x7d400a806e8047 0x12c0a080bc802b 0x15407780230032) (w 0x9c04787b0804f 0x5441c883b0036 0xbc40554015800a 0x6e0728519085a)))) (q (q (q (w 0x293458a828b00a1 0x7d40a6857712fa 0x1a400c4031802a 0x60c057403f816a) (w 0x12c64f87ce8097 0x3bc01f88468097 0xfc29387ce807f 0x54018804b011e)) (q (w 0x13c41d4015800a 0x38c0214015802a 0x3bc07880128063 0x134018401380aa) (w 0x2b32018c0b70032 0x69400880e3095e 0x8fc2cc8099039e 0x2d404980ad0d82))) (q (q (w 0x2c00a403f800a 0xfa025c8ad0087 0x540218885019e 0x1fb443b403f8096) (w 0x14c3e185770026 0xfc00a88850fc2 0x10c3e1808f0086 0x4e002801500a6)) (q (w 0x56009806d073e 0x4a01fc08d07f1 0x23c3dc40439456 0x10c00a86830a62) (w 0x1872009c0050026 0x2fc4988b5903f2 0x1241ff843d07c6 0x129c37d87030ede))))) (q (q (q (q (w 0x8fc045874b0e3e 0x740de84690b22 0x7d42b785db0b2e 0x29c06283870382) (w 0x5600284f3004a 0xcbc01e80e302f5 0x11c03a822d01a2 0xf9c0128055002a)) (q (w 0xdbc00384f30042 0x237c0424007818e 0x19c05380030276 0xdbc00387c310ee) (w 0x902001c013018e 0x15c41c4007804a 0x1e1b784f3000e 0x1ac403c865500b5))) (q (q (w 0x8fc03d80390062 0x1e43538030802b 0xb1c02d865f0cc6 0xcc411f80150546) (w 0x16405284f3056e 0x8ac03d8030802b 0x150c00a401d844a 0x7442bd89f7094e)) (q (w 0x13cc15b801d108a 0x4c422890f0026 0x4c0018007115a 0x115a003c19f0007) (w 0x4c27980070336 0x18a410a40038006 0x140db8017001e 0x85456d8ce0800f)))) (q (q (q (w 0x1540e080c300ee 0x9442287c300ce 0xdbc001856f018e 0x20a007c0050026) (w 0xc8427c85c3051a 0x15bc26189490ad6 0xb4c3a540158b2e 0x744234836f0112)) (q (w 0xd341d486cc802f 0x1a442b58015006a 0x90c0048469002e 0x93c19c81b116ea) (w 0x224c45288650bc2 0x140e8856f115a 0xa7c54b83b08013 0x340088b09086a))) (q (q (w 0x18c31483d50572 0x10f200ac0070aba 0x2ed425d8b1b0eb6 0x85401d802d0172) (w 0x1574012856f002a 0x7442df8395000a 0x5602a806301da 0x19442198b090019)) (q (w 0x2742ae8007002a 0x561aa8524800f 0x10d401b829f0f45 0x2c24467858f0022) (w 0x18a41ea86b10d32 0x22842b7801503a2 0x7a00bc02510c2 0x2e425d857d069e))))))) (q (q (q (q (q (w 0x7442b78017042a 0x5e00280250b7e 0x7e5848433119d 0x7c35886510d5d) (w 0x860e88760803f 0x228400a801f002d 0x74456d802510c2 0xe3c38640178ade)) (q (w 0x5c076401f8726 0x218400387e1002a 0x1e02a80251142 0x74429283590055) (w 0x37c010801f0042 0x218400380450fc2 0x5e2003c0251142 0x2e1c5da86270146))) (q (q (w 0x56c01d80b9001a 0x3b42ae85eb042a 0x56002805500c6 0x19dc05183ef0021) (w 0x18a415c800d0cea 0x36031855d002a 0x744377824f0e19 0x37c010801f0042)) (q (w 0x3444d40119142 0x443f08045000e 0x4c0048013004a 0x21140128846800f) (w 0xc009800f000e 0xc1b388388007 0x2df4001c01306de 0xbc5068b7e800f)))) (q (q (q (w 0x1c001801309e6 0x1e06488ac8007 0x1c1bd8c370199 0xefc009800309e6) (w 0x35c44940038006 0x28e2003c0051122 0x50404d80a5045a 0x164048801909a2)) (q (w 0x26002805501de 0xafa006c22500f5 0x55c1d88061059a 0xe2c19781270382) (w 0x3e02a822d0656 0x2aa008c0030f8d 0x15400e802305be 0x240068cf08027))) (q (q (w 0x15400880130052 0xca006c003018e 0x31c00684f3004a 0xc444400d8006) (w 0x2f411580ca8023 0x12aa009c055065e 0x16ac1d683b308de 0x1040f583550f66)) (q (w 0x49c0a980dd007a 0x2e0400880250026 0x70400385970bb6 0x1541d08027001a) (w 0xeb41128a90800f 0x154004835500f6 0x444488b10382 0x16fc003887b0d42))))) (q (q (q (w 0xc45780050006 0x3c001889e800f 0xc4578007001a 0x262918304800f) (w 0x3600180db000d 0xe7c0048c551111 0x1e0018007001a 0x1c424800b115d)) (q (w 0x1c42440098006 0xfc00440078006 0x119c0614007800e 0x2600187c710f6) (w 0x1c001861f011d 0xc004858d000a 0x23a004c00310f6 0x22c2006c007000a))) (q (q (w 0x6c2b28b910142 0x2400187c7027e 0x2224424800d000e 0x22bc44a85e10002) (w 0x1400380030012 0x3152002ca2b0003 0x22242ff868b0a46 0xc0048001000a)) (w 0xc457800b0003 0x1077e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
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
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1045 := (m.upC 20 0 [21, 16] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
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
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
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
  intro h15 h28 h44 h48 h58 h59 h62 h64 h81 h91 h92 h100 h112 h120 h122 h123 h127 h188
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u79 := (R u15 Z724 15)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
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
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755963 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4015 u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,Z908,Z1782,(R u120 Z2691 120)⟩,⟨⟨(R u100 Z182 100),Z4127,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u85 Z1068 85),Z1958,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z486,(R u121 (R u91 Z1265 91) 121),(R (R Z2196 u59 59) u171 171),Z3500⟩,⟨(R (R Z670 u69 69) u79 79),Z1543,(R (R (R Z2431 u79 79) u112 112) u127 127),Z3825⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4037,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z957 u27 27),(R u100 Z1847 100),(R u120 Z2790 120)⟩,⟨⟨(R Z296 u69 69),Z4156,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1109 85),(R u101 Z1998 101),Z3188⟩,⟨Z506,(R (R Z1338 u92 92) u122 122),Z2265,Z3559⟩,⟨Z723,Z1606,Z2551,Z3913⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4073,(R u1 Z90 1),(R u1 Z90 1)⟩,Z995,(R u100 Z1869 100),(R u120 Z2839 120)⟩,⟨Z404,(R u85 Z1167 85),(R u57 Z2074 57),(R u120 Z3305 120)⟩,⟨(R u91 Z554 91),(R u21 Z1462 21),Z2325,Z3645⟩,⟨(R u48 (R u15 Z787 15) 48),Z1648,Z2600,Z3935⟩⟩,⟨⟨⟨Z141,Z4097,Z141,Z141⟩,(R Z1040 u92 92),(R u101 Z1901 101),(R u120 Z2909 120)⟩,⟨Z462,Z1213,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3373⟩,⟨Z598,Z1517,(R Z2377 u112 112),Z3745⟩,⟨(R (R Z828 u79 79) u112 112),(R u101 (R u65 Z1704 65) 101),Z2662,Z3958⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4021,(R u1 Z15 1),(R u1 Z15 1)⟩,Z923,(R u100 Z1796 100),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u100 Z186 100),(R Z4132 u127 127),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1077 21),(R u37 Z1962 37),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨Z492,(R u121 (R u91 Z1277 91) 121),(R Z2219 u123 123),Z3517⟩,⟨Z687,Z1550,(R u48 Z2439 48),Z3870⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4043,(R u1 Z45 1),(R u1 Z45 1)⟩,Z969,(R u100 Z1852 100),(R u120 Z2794 120)⟩,⟨⟨(R (R Z347 u69 69) u79 79),(R Z4160 u127 127),(R (R Z347 u69 69) u79 79),(R (R Z347 u69 69) u79 79)⟩,(R u21 Z1130 21),(R u48 Z2020 48),Z3204⟩,⟨(R u15 Z513 15),(R u91 Z1384 91),(R u37 Z2278 37),Z3601⟩,⟨(R (R u15 Z748 15) u143 143),Z1620,(R (R Z2563 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4078 u127 127),(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1013 u28 28) u148 148),(R u37 Z1875 37),(R u120 Z2887 120)⟩,⟨(R u1 Z415 1),(R u85 Z1171 85),(R u121 Z2093 121),Z3318⟩,⟨Z566,(R u85 Z1478 85),Z2336,Z3663⟩,⟨(R u48 Z792 48),(R Z1655 u92 92),(R (R Z2618 u59 59) u179 179),Z3941⟩⟩,⟨⟨⟨Z155,(R Z4101 u127 127),Z155,Z155⟩,(R u21 Z1046 21),(R u37 Z1907 37),(R u57 Z2924 57)⟩,⟨Z471,Z1219,(R Z2164 u122 122),Z3412⟩,⟨(R Z614 u92 92),Z1527,(R u48 Z2385 48),Z3756⟩,⟨(R u21 (R u1 Z849 1) 21),Z1732,(R u120 Z2678 120),Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4027,(R u65 Z23 65),(R u65 Z23 65)⟩,Z929,(R u100 Z1800 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z261,Z4145,Z261,Z261⟩,(R u21 Z1083 21),(R u37 Z1972 37),(R u57 Z3117 57)⟩,⟨Z498,(R (R (R Z1310 u28 28) u58 58) u154 154),(R u100 Z2251 100),Z3524⟩,⟨(R Z697 u142 142),(R u15 Z1561 15),(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3896⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4048 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z979 91),(R u100 Z1857 100),Z2804⟩,⟨⟨Z353,(R (R Z4167 u62 62) u127 127),Z353,Z353⟩,(R u21 Z1140 21),(R u100 Z2044 100),(R Z3209 u122 122)⟩,⟨Z521,(R (R (R u91 Z1392 91) u92 92) u123 123),(R Z2299 u173 173),Z3613⟩,⟨(R u15 Z779 15),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2583,Z3925⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4084,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1018,(R u101 Z1889 101),(R u120 Z2896 120)⟩,⟨(R u65 Z437 65),Z1188,(R u121 Z2106 121),Z3323⟩,⟨(R (R Z587 u44 44) u140 140),(R u85 Z1488 85),(R Z2354 u62 62),Z3670⟩,⟨(R u48 Z796 48),Z1659,(R Z2642 u123 123),Z3947⟩⟩,⟨⟨⟨Z172,Z4117,Z172,Z172⟩,(R u21 Z1052 21),(R u37 Z1913 37),(R u57 Z2928 57)⟩,⟨Z475,(R u120 Z1226 120),(R Z2169 u122 122),Z3420⟩,⟨Z618,Z1533,(R u48 (R u15 Z2389 15) 48),Z3811⟩,⟨Z897,(R u100 Z1750 100),Z2682,Z3995⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),(R Z4032 u62 62),(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,(R Z934 u81 81),Z1811,Z2753⟩,⟨⟨Z285,Z4149,Z285,Z285⟩,(R u85 Z1104 85),(R u101 Z1987 101),(R u121 Z3137 121)⟩,⟨Z502,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u100 Z2258 100),Z3547⟩,⟨Z713,(R u15 Z1573 15),Z2511,Z3904⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4068,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z985 u81 81),(R u100 Z1865 100),Z2826⟩,⟨(R Z379 u136 136),(R u21 Z1145 21),(R u120 (R u100 Z2056 100) 120),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z542,(R u21 Z1452 21),(R u101 Z2311 101),Z3637⟩,⟨(R u15 Z783 15),Z1640,(R Z2591 u122 122),Z3930⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4090,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1036 u92 92),(R u101 Z1894 101),(R u120 Z2905 120)⟩,⟨(R u65 Z447 65),Z1196,Z2124,Z3351⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1503,Z2372,Z3694⟩,⟨Z817,(R u37 (R u1 Z1678 1) 37),Z2647,Z3953⟩⟩,⟨⟨⟨(R u100 Z177 100),(R Z4122 u62 62),(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1060 85),(R u101 Z1934 101),(R u121 Z2941 121)⟩,⟨Z479,Z1235,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3488⟩,⟨Z651,Z1539,Z2394,Z3820⟩,⟨Z902,Z1755,(R u120 Z2686 120),Z4005⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4017,(R u1 Z6 1),(R u1 Z6 1)⟩,Z920,Z1785,(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R u100 Z183 100),Z4128,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u85 Z1073 85),(R u37 Z1959 37),Z3052⟩,⟨Z488,(R u121 Z1268 121),Z2201,Z3501⟩,⟨Z671,Z1544,(R (R (R Z2432 u79 79) u112 112) u127 127),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4039,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z962 u27 27),(R u100 Z1848 100),(R u120 Z2791 120)⟩,⟨⟨Z300,Z4157,Z300,Z300⟩,(R u85 Z1111 85),(R u101 Z2000 101),Z3192⟩,⟨Z507,(R Z1339 u122 122),(R u100 Z2269 100),Z3560⟩,⟨(R u15 Z730 15),Z1608,Z2557,Z3915⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1001,(R u100 Z1870 100),(R u120 Z2842 120)⟩,⟨Z405,(R u85 Z1168 85),(R u57 Z2076 57),(R u120 Z3308 120)⟩,⟨(R u91 Z558 91),(R u21 Z1464 21),Z2329,Z3649⟩,⟨Z788,Z1652,Z2613,Z3937⟩⟩,⟨⟨⟨Z146,Z4098,Z146,Z146⟩,(R Z1041 u92 92),(R u101 (R Z1904 u69 69) 101),(R u120 Z2910 120)⟩,⟨Z463,(R u120 Z1215 120),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3380⟩,⟨Z602,(R Z1522 u62 62),(R Z2379 u112 112),Z3746⟩,⟨(R u21 (R u1 Z836 1) 21),Z1712,(R u120 Z2674 120),(R Z3959 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4023,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z924,(R u100 Z1797 100),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u100 Z187 100),Z4141,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1078 21),(R u37 Z1969 37),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨Z495,Z1288,(R Z2220 u123 123),Z3519⟩,⟨Z689,Z1553,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3871⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4044,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z970 91),(R u100 Z1853 100),(R u120 Z2795 120)⟩,⟨⟨(R (R Z348 u69 69) u79 79),(R Z4161 u127 127),(R (R Z348 u69 69) u79 79),(R (R Z348 u69 69) u79 79)⟩,(R u21 Z1131 21),(R u48 Z2026 48),(R Z3205 u122 122)⟩,⟨Z516,(R (R (R u91 Z1389 91) u92 92) u123 123),(R u37 Z2281 37),Z3602⟩,⟨(R (R u15 Z749 15) u143 143),(R (R (R Z1628 u28 28) u64 64) u160 160),(R (R Z2565 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4081,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1014 u28 28) u148 148),(R u37 Z1879 37),(R u120 Z2889 120)⟩,⟨(R u1 Z420 1),Z1180,(R u121 Z2096 121),Z3319⟩,⟨Z567,(R u85 Z1481 85),(R u48 Z2340 48),Z3665⟩,⟨(R u48 Z793 48),Z1656,Z2630,Z3943⟩⟩,⟨⟨⟨Z158,(R Z4102 u127 127),Z158,Z158⟩,(R u21 Z1048 21),(R u37 Z1908 37),(R u57 Z2925 57)⟩,⟨Z472,(R u120 Z1221 120),(R Z2166 u122 122),Z3413⟩,⟨(R Z615 u92 92),Z1529,(R u48 (R u15 Z2386 15) 48),Z3765⟩,⟨Z883,(R Z1734 u36 36),(R u120 (R u100 Z2679 100) 120),Z3987⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4028,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z930 u81 81),(R u100 Z1801 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z270 u5 5),(R Z4146 u62 62),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u21 Z1085 21),(R u37 Z1973 37),(R u57 Z3118 57)⟩,⟨Z499,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2252,Z3525⟩,⟨Z701,Z1562,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3898⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4049 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u91 Z980 91),(R u100 Z1858 100),Z2806⟩,⟨Z363,(R u21 Z1141 21),(R u120 Z2047 120),(R Z3210 u122 122)⟩,⟨(R u15 Z525 15),(R (R u91 Z1393 91) u123 123),(R u101 Z2304 101),Z3632⟩,⟨(R u15 Z780 15),(R (R (R Z1632 u28 28) u64 64) u160 160),Z2586,Z3926⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4087,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1019,(R u101 Z1890 101),(R u120 Z2899 120)⟩,⟨(R u65 Z440 65),Z1190,(R u121 Z2109 121),Z3325⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),Z1496,Z2361,Z3689⟩,⟨(R u48 Z797 48),(R u37 (R u1 Z1666 1) 37),(R Z2644 u123 123),Z3948⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4118,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u21 Z1053 21),(R u37 Z1914 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z476,(R u120 Z1227 120),Z2170,Z3445⟩,⟨(R u15 Z622 15),Z1536,(R u48 Z2390 48),Z3816⟩,⟨Z898,(R u100 Z1752 100),(R u100 Z2683 100),Z3997⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4033 u127 127),Z35,Z35⟩,Z936,Z1817,(R (R Z2774 u56 56) u62 62)⟩,⟨⟨Z286,Z4151,Z286,Z286⟩,(R u85 Z1106 85),(R u101 Z1995 101),(R u121 Z3138 121)⟩,⟨Z503,Z1331,Z2259,Z3551⟩,⟨Z719,(R u91 Z1580 91),(R u121 Z2516 121),Z3905⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4069,(R u65 Z71 65),(R u65 Z71 65)⟩,Z989,(R u100 Z1866 100),(R Z2829 u56 56)⟩,⟨Z400,(R u85 Z1156 85),Z2064,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z546 91),(R u21 Z1455 21),(R u101 Z2313 101),Z3639⟩,⟨(R u48 (R u15 Z784 15) 48),Z1641,(R Z2592 u122 122),Z3932⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4092,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1037 u92 92),(R u101 Z1895 101),(R u120 Z2906 120)⟩,⟨Z455,Z1199,Z2135,Z3352⟩,⟨Z592,Z1511,Z2373,Z3696⟩,⟨Z820,(R u101 (R u65 Z1692 65) 101),Z2649,Z3954⟩⟩,⟨⟨⟨Z178,(R Z4123 u127 127),Z178,Z178⟩,(R u85 Z1062 85),(R u101 Z1936 101),(R u121 Z2942 121)⟩,⟨Z480,(R u57 Z1242 57),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3491⟩,⟨Z654,Z1540,(R u15 Z2395 15),Z3821⟩,⟨Z903,Z1758,(R u100 Z2687 100),Z4006⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4019,(R u1 Z9 1),(R u1 Z9 1)⟩,Z921,(R Z1787 u36 36),(R u100 Z2693 100)⟩,⟨⟨Z184,Z4130,Z184,Z184⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u37 Z1960 37),(R (R Z3099 u122 122) u123 123)⟩,⟨Z489,(R u121 Z1271 121),Z2203,Z3505⟩,⟨Z683,Z1545,(R (R (R Z2433 u79 79) u112 112) u127 127),Z3866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u91 Z967 91),(R u100 Z1850 100),(R u120 Z2792 120)⟩,⟨⟨(R u15 Z305 15),(R Z4158 u62 62),(R u15 Z305 15),(R u15 Z305 15)⟩,Z1128,Z2009,Z3193⟩,⟨Z510,(R (R Z1340 u92 92) u122 122),(R Z2272 u112 112),Z3598⟩,⟨(R u15 Z743 15),Z1609,Z2560,(R Z3916 u62 62)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4076,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1008,(R u37 Z1873 37),Z2851⟩,⟨(R u1 Z408 1),(R u85 Z1169 85),(R u57 Z2080 57),(R (R Z3313 u112 112) u127 127)⟩,⟨(R Z560 u79 79),(R u21 Z1467 21),(R u48 Z2330 48),Z3651⟩,⟨Z789,(R Z1653 u92 92),(R (R Z2615 u59 59) u179 179),(R Z3938 u62 62)⟩⟩,⟨⟨⟨Z149,(R Z4099 u62 62),Z149,Z149⟩,(R u21 Z1044 21),Z1905,(R u120 Z2911 120)⟩,⟨Z469,(R u120 Z1217 120),Z2156,Z3384⟩,⟨(R Z612 u92 92),(R Z1524 u62 62),Z2382,Z3747⟩,⟨(R u21 (R u1 Z842 1) 21),Z1729,(R u100 Z2676 100),(R Z3960 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4024,(R u65 Z19 65),(R u65 Z19 65)⟩,Z925,(R u100 Z1798 100),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨Z188,Z4142,Z188,Z188⟩,(R u21 Z1080 21),(R u37 Z1970 37),(R (R Z3104 u92 92) u122 122)⟩,⟨Z496,Z1293,(R Z2221 u123 123),Z3521⟩,⟨Z690,(R u15 Z1556 15),(R (R u48 (R Z2457 u44 44) 48) u176 176),Z3872⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4045,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u91 Z971 91),(R u100 Z1854 100),Z2796⟩,⟨⟨(R (R Z350 u69 69) u79 79),(R Z4165 u62 62),(R (R Z350 u69 69) u79 79),(R (R Z350 u69 69) u79 79)⟩,(R u21 Z1132 21),(R (R Z2034 u36 36) u56 56),(R Z3206 u122 122)⟩,⟨(R u15 Z517 15),(R (R (R u91 Z1390 91) u92 92) u123 123),(R u37 Z2284 37),Z3603⟩,⟨Z777,(R (R (R Z1629 u28 28) u64 64) u160 160),(R (R Z2567 u58 58) u178 178),Z3922⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4082,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R Z1015 u28 28) u148 148),(R u37 Z1880 37),(R u120 Z2894 120)⟩,⟨(R u1 Z421 1),Z1182,(R u121 Z2100 121),Z3321⟩,⟨Z570,(R u85 Z1482 85),(R u48 Z2342 48),Z3666⟩,⟨Z794,(R Z1657 u92 92),Z2632,Z3944⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4114,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u21 Z1049 21),(R u37 Z1910 37),(R u57 Z2926 57)⟩,⟨Z473,(R u120 Z1223 120),(R Z2167 u122 122),Z3415⟩,⟨(R Z616 u92 92),Z1530,(R u48 Z2387 48),Z3773⟩,⟨Z894,(R Z1735 u36 36),(R u120 Z2680 120),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4029,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z932 u81 81),Z1808,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R Z272 u5 5),(R Z4147 u127 127),(R Z272 u5 5),(R Z272 u5 5)⟩,(R Z1102 u150 150),(R u101 Z1985 101),(R u57 Z3124 57)⟩,⟨Z500,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2253,Z3545⟩,⟨Z710,(R u15 Z1563 15),Z2488,Z3901⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4065,(R u65 Z68 65),(R u65 Z68 65)⟩,Z981,(R u100 Z1859 100),Z2823⟩,⟨(R Z375 u136 136),(R u21 Z1142 21),(R u120 (R u100 Z2049 100) 120),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u15 Z530 15),Z1447,(R u101 Z2307 101),Z3633⟩,⟨(R u48 (R u15 Z781 15) 48),Z1634,(R Z2588 u122 122),Z3927⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4088,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1027,(R u101 Z1891 101),(R u120 Z2900 120)⟩,⟨(R u65 Z441 65),Z1193,Z2117,Z3327⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z1500,Z2362,Z3690⟩,⟨Z814,(R u37 (R u1 Z1672 1) 37),(R Z2645 u123 123),Z3950⟩⟩,⟨⟨⟨Z175,Z4119,Z175,Z175⟩,(R u21 Z1057 21),(R u101 Z1932 101),(R u121 Z2939 121)⟩,⟨Z477,(R u120 Z1228 120),Z2181,Z3446⟩,⟨(R Z643 u5 5),Z1537,(R u48 (R u15 Z2391 15) 48),Z3817⟩,⟨Z899,(R u100 Z1753 100),(R u120 Z2684 120),Z4001⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4035,(R u1 Z37 1),(R u1 Z37 1)⟩,Z943,(R u100 Z1845 100),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z288,(R Z4152 u62 62),Z288,Z288⟩,(R u85 Z1107 85),(R u101 Z1996 101),(R u121 Z3150 121)⟩,⟨Z504,(R (R Z1336 u92 92) u122 122),(R u100 Z2263 100),Z3555⟩,⟨Z720,(R u91 Z1584 91),(R Z2537 u81 81),Z3908⟩⟩,⟨⟨⟨Z87,Z4071,Z87,Z87⟩,Z990,(R u100 Z1867 100),(R Z2830 u56 56)⟩,⟨Z401,(R u85 Z1157 85),(R u57 Z2067 57),(R u120 Z3301 120)⟩,⟨Z547,(R u21 Z1456 21),(R u101 Z2316 101),Z3641⟩,⟨(R u15 Z785 15),Z1642,(R Z2593 u122 122),Z3933⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4093,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1038,(R u101 Z1896 101),(R u120 Z2907 120)⟩,⟨Z459,(R Z1205 u56 56),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3357⟩,⟨Z595,Z1512,Z2374,Z3697⟩,⟨(R (R Z825 u79 79) u112 112),(R u101 (R u65 Z1698 65) 101),Z2651,Z3955⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4125,(R u100 Z180 100),(R u100 Z180 100)⟩,(R u85 Z1064 85),(R u101 Z1937 101),(R u121 Z2943 121)⟩,⟨Z481,(R u57 Z1245 57),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3495⟩,⟨(R (R Z666 u69 69) u79 79),Z1541,Z2399,Z3823⟩,⟨Z904,Z1763,(R u100 Z2689 100),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4020,(R u1 Z10 1),(R u1 Z10 1)⟩,Z922,(R Z1788 u36 36),Z2700⟩,⟨⟨(R u100 Z185 100),(R Z4131 u62 62),(R u100 Z185 100),(R u100 Z185 100)⟩,Z1076,(R u37 Z1961 37),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨Z491,(R u121 (R u91 Z1274 91) 121),(R Z2217 u123 123),Z3506⟩,⟨Z684,Z1546,(R u48 Z2437 48),Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4042,(R u1 Z44 1),(R u1 Z44 1)⟩,Z968,(R u100 Z1851 100),(R u120 Z2793 120)⟩,⟨⟨(R Z323 u5 5),(R Z4159 u62 62),(R Z323 u5 5),(R Z323 u5 5)⟩,Z1129,Z2011,Z3199⟩,⟨Z512,(R u91 Z1378 91),Z2276,Z3599⟩,⟨(R (R u15 Z746 15) u143 143),Z1614,(R (R Z2562 u58 58) u178 178),(R Z3917 u127 127)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4077 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1011 u28 28) u148 148),(R u37 Z1874 37),(R Z2858 u127 127)⟩,⟨(R u1 Z414 1),(R u85 Z1170 85),Z2086,Z3317⟩,⟨Z565,(R u85 Z1475 85),(R u48 Z2333 48),Z3661⟩,⟨(R u48 Z790 48),(R Z1654 u92 92),(R (R Z2616 u59 59) u179 179),(R Z3939 u127 127)⟩⟩,⟨⟨⟨Z152,(R Z4100 u62 62),Z152,Z152⟩,(R u21 Z1045 21),(R u37 Z1906 37),(R u57 Z2923 57)⟩,⟨Z470,(R u120 Z1218 120),Z2161,Z3388⟩,⟨Z613,(R Z1525 u62 62),(R u48 Z2383 48),Z3749⟩,⟨(R u21 (R u1 Z847 1) 21),Z1730,Z2677,Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4026,(R u65 Z21 65),(R u65 Z21 65)⟩,Z927,(R u100 Z1799 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨Z247,Z4143,Z247,Z247⟩,(R u21 Z1081 21),(R u37 Z1971 37),Z3105⟩,⟨Z497,Z1296,(R Z2222 u123 123),Z3522⟩,⟨(R Z695 u142 142),Z1557,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3895⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4047,(R u65 Z65 65),(R u65 Z65 65)⟩,Z972,(R u100 Z1855 100),Z2797⟩,⟨⟨(R (R Z352 u69 69) u79 79),(R Z4166 u127 127),(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u21 Z1133 21),(R u120 (R u100 Z2043 100) 120),(R Z3207 u122 122)⟩,⟨(R u15 Z519 15),(R (R (R u91 Z1391 91) u92 92) u123 123),(R u37 Z2285 37),Z3604⟩,⟨(R u15 Z778 15),(R (R Z1630 u64 64) u160 160),Z2574,Z3923⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1016,(R u37 (R Z1888 u5 5) 37),(R u120 Z2895 120)⟩,⟨(R u65 Z434 65),Z1187,(R u121 Z2102 121),Z3322⟩,⟨Z576,(R u85 Z1487 85),(R u48 Z2344 48),Z3668⟩,⟨(R u48 Z795 48),(R Z1658 u92 92),(R Z2641 u123 123),Z3946⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4116,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u21 Z1050 21),(R u37 Z1911 37),(R u57 Z2927 57)⟩,⟨Z474,(R u120 Z1224 120),(R Z2168 u122 122),Z3417⟩,⟨(R Z617 u92 92),Z1532,(R u48 Z2388 48),Z3810⟩,⟨Z896,(R u100 Z1749 100),(R u100 Z2681 100),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4031,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z933 u81 81),Z1810,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z284,Z4148,Z284,Z284⟩,(R u85 Z1103 85),(R u101 Z1986 101),(R Z3129 u62 62)⟩,⟨Z501,(R (R Z1313 u58 58) u154 154),(R u100 Z2257 100),Z3546⟩,⟨Z712,(R u15 Z1569 15),(R u57 Z2490 57),Z3903⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4066,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u91 Z982 91),(R u100 Z1861 100),Z2824⟩,⟨(R Z378 u136 136),(R u21 Z1144 21),(R u100 Z2050 100),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u91 Z541 91),(R u21 Z1449 21),(R u101 Z2310 101),Z3635⟩,⟨(R u15 Z782 15),Z1635,(R Z2589 u122 122),Z3929⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4089,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1031,(R u101 Z1892 101),(R u120 Z2901 120)⟩,⟨(R u65 Z443 65),Z1194,Z2122,Z3328⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1501,Z2365,Z3691⟩,⟨Z815,(R u37 (R u1 Z1677 1) 37),(R Z2646 u123 123),Z3951⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4121,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1933 101),(R u121 Z2940 121)⟩,⟨Z478,Z1229,Z2188,Z3449⟩,⟨Z650,Z1538,(R u48 (R u15 Z2392 15) 48),Z3818⟩,⟨Z901,(R u100 Z1754 100),(R u120 (R u100 Z2685 100) 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4036,(R u1 Z38 1),(R u1 Z38 1)⟩,Z946,(R u100 Z1846 100),(R Z2778 u62 62)⟩,⟨⟨(R Z295 u69 69),(R Z4153 u127 127),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u85 Z1108 85),(R u101 Z1997 101),Z3186⟩,⟨Z505,(R (R Z1337 u92 92) u122 122),(R u100 Z2264 100),Z3557⟩,⟨Z722,(R (R Z1603 u79 79) u127 127),Z2541,Z3910⟩⟩,⟨⟨⟨Z88,Z4072,Z88,Z88⟩,Z992,(R u100 Z1868 100),(R u120 Z2838 120)⟩,⟨Z402,(R u85 Z1166 85),(R u57 Z2070 57),Z3303⟩,⟨(R u91 Z548 91),(R u21 Z1458 21),(R u101 Z2317 101),Z3644⟩,⟨(R u48 (R u15 Z786 15) 48),Z1646,Z2594,Z3934⟩⟩,⟨⟨⟨Z139,Z4094,Z139,Z139⟩,(R Z1039 u92 92),(R u101 Z1898 101),(R u120 Z2908 120)⟩,⟨Z460,(R Z1206 u56 56),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3359⟩,⟨Z596,Z1514,Z2375,Z3742⟩,⟨(R (R Z827 u79 79) u112 112),(R u101 (R u65 Z1703 65) 101),Z2656,Z3956⟩⟩,⟨⟨⟨Z181,Z4126,Z181,Z181⟩,(R u85 Z1066 85),Z1957,(R u121 Z2944 121)⟩,⟨Z484,(R Z1256 u27 27),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3498⟩,⟨(R (R Z668 u69 69) u79 79),Z1542,(R u15 Z2401 15),Z3824⟩,⟨Z906,Z1765,(R u120 (R u100 Z2690 100) 120),(R Z4013 u62 62)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
