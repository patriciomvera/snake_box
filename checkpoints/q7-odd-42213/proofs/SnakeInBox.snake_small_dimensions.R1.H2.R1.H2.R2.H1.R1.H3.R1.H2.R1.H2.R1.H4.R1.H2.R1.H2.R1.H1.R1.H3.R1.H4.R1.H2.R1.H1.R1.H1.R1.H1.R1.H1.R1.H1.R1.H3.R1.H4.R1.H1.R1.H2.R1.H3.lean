import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1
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
private def s2696165 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15771959336) (lf 286725) (lf 286725)) (lf 10994736881380318609442) (lf 663631) (lf 14020088513050138345532)) (node (node (lf 11611021453) (lf 126459138850916) (lf 11611021453) (lf 11611021453)) (lf 3557187603) (lf 8255152219) (lf 3424553)) (node (lf 118208171532435) (lf 11658900734477227950124) (lf 1062977070778040516) (lf 3375461)) (node (lf 15100813457) (lf 14295801989) (lf 1957999) (lf 13087473688))) (node (node (node (lf 1409359877) (lf 13087801408) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 12396716465226540220432) (lf 17249050849)) (node (lf 7674638256168252833928) (lf 101716973740197) (lf 15101305051) (lf 3277119)) (node (lf 1261025489527668744) (lf 1564735) (lf 1071984270166769830) (lf 3441009)) (node (lf 55528088969221) (lf 15503777927) (lf 1657386792662171728) (lf 1597598))) (node (node (node (lf 4764803079) (lf 15301640259) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 5839167571) (lf 3416479)) (node (lf 46730922074117) (lf 104465551376534) (lf 794715) (lf 3342663)) (node (lf 14832607373) (lf 11806208975238779502624) (lf 16175145129) (lf 3506557)) (node (lf 1368103) (lf 127557309071496) (lf 811059) (lf 548899))) (node (node (node (lf 9739988966106397196292) (lf 15772319828) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 35737416572945) (lf 1531274456545656852) (lf 3375385)) (node (lf 14295408773) (lf 12416524441) (lf 1153045214430625952) (lf 3539285)) (node (lf 53330676293649) (lf 581699) (lf 68727060930637) (lf 116557896908816)) (node (lf 1333091880732508196) (lf 6241787981) (lf 2056315) (lf 1335403)))) (node (node (node (node (lf 9518817198302440767492) (lf 12080144436) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1925293) (lf 909391) (lf 141304224768189)) (node (node (lf 96216999387271) (lf 138553766936676) (lf 96216999387271) (lf 96216999387271)) (lf 1532083) (lf 1126020867820241050) (lf 3195179)) (node (lf 14429708439) (lf 139100906021045) (lf 1892455) (lf 3539301)) (node (lf 319523) (lf 125908377182341) (lf 7584211023) (lf 125354526933016))) (node (node (node (lf 4630683653) (lf 125357211287616) (lf 4630683653) (lf 4630683653)) (lf 15906349229) (lf 123709085573265) (lf 17248952513)) (node (lf 10134659219) (lf 846777897163571348) (lf 123709890928845) (lf 3440961)) (node (lf 828750302635278472) (lf 12953575611) (lf 128108608659625) (lf 3539313)) (node (lf 88255274378863047984037892) (lf 127008023044231) (lf 1657386792527724592) (lf 15302115428))) (node (node (node (lf 10134560903) (lf 1925187) (lf 10134560903) (lf 10134560903)) (lf 1450033) (lf 14430150867) (lf 3547567)) (node (lf 10268876947) (lf 1515701) (lf 745559) (lf 3260747)) (node (lf 990895282853200012) (lf 1441187618913386528) (lf 893035) (lf 3408255)) (node (lf 10846892702916925472774) (lf 1695949) (lf 2056403) (lf 14227767331))) (node (node (node (lf 11342520455) (lf 125358687682646) (lf 11342520455) (lf 11342520455)) (lf 106114751783081) (lf 117112082825364) (lf 3490073)) (node (lf 47830433718279) (lf 16845889723) (lf 6913040483) (lf 3277149)) (node (lf 12953329823) (lf 1630403) (lf 110016382146554406048989228) (lf 126453501706256)) (node (lf 1333091880732491784) (lf 7315628109) (lf 1007675) (lf 16912449571)))) (node (node (node (node (lf 1597573) (lf 123157382692916) (lf 1597573) (lf 1597573)) (lf 1532067) (lf 13893165199) (lf 1153060609606910140)) (node (node (lf 927837190414786694) (lf 138553901154406) (lf 927837190414786694) (lf 927837190414786694)) (lf 33538661834789) (lf 53332555767885) (lf 3522861)) (node (lf 18143619768341) (lf 139101174472885) (lf 1612345298024710182) (lf 3457383)) (node (lf 1368227) (lf 56630687883271) (lf 132507192058063) (lf 131951596797976))) (node (node (node (lf 13221568645) (lf 131954281152576) (lf 13221568645) (lf 13221568645)) (lf 7449485359) (lf 14027432081) (lf 3187075)) (node (lf 14161207443) (lf 12416606375) (lf 15101305037) (lf 3547567)) (node (lf 12550660251) (lf 106115691307167) (lf 15638257833) (lf 3449251)) (node (lf 125905424130181) (lf 15638077639) (lf 9445818464107210014928) (lf 16107421808))) (node (node (node (lf 11208417415) (lf 16107724912) (lf 11208417415) (lf 11208417415)) (lf 35737416622097) (lf 14430134419) (lf 3178765)) (node (lf 14295408787) (lf 1515689) (lf 6510321745) (lf 3211601)) (node (lf 855771900802187414) (lf 141300197695665) (lf 1941739) (lf 10604380176)) (node (lf 15503532199) (lf 1695939) (lf 1728691) (lf 15033172003))) (node (node (node (lf 11342520453) (lf 131955757547606) (lf 11342520453) (lf 11342520453)) (lf 106114751766673) (lf 118211661586583) (lf 3277089)) (node (lf 118207768879251) (lf 1548349) (lf 59930162274341) (lf 3318163)) (node (lf 123705863954585) (lf 55531042086981) (lf 132507057823949) (lf 138548129792016)) (node (lf 8560118009301034123428) (lf 15906513101) (lf 1135045110511911098) (lf 11274838056)))) (node (node (node (node (lf 1335443) (lf 15772057652) (lf 1335443) (lf 1335443)) (lf 7315267629) (lf 62128917192783) (lf 1007679)) (node (node (lf 6493974569610265067656) (lf 16913358972) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 1387141674136125460) (lf 12839366271999406669900) (lf 3473717)) (node (lf 10330320810210796666888) (lf 139100905971885) (lf 131407143297191) (lf 3342701)) (node (lf 29140078370853) (lf 15503843527) (lf 1080995317913600174) (lf 11275583528))) (node (node (node (lf 13221798021) (lf 14362001475) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 16174948497) (lf 3260675)) (node (lf 29138736029715) (lf 104465954128038) (lf 16980353237) (lf 3342661)) (node (lf 14832328853) (lf 1581121) (lf 1908965) (lf 3391869)) (node (lf 125906229436549) (lf 114362498449544) (lf 1007715) (lf 12080021539))) (node (node (node (lf 1122313) (lf 123159530176596) (lf 1122313) (lf 1122313)) (lf 26941055115281) (lf 51132995510293) (lf 3522835)) (node (lf 14295441557) (lf 12416622761) (lf 141302345474257) (lf 3391829)) (node (lf 1318945) (lf 9445602264933327044768) (lf 1941613) (lf 98965710602256)) (node (lf 1384489) (lf 1925339) (lf 17181769912) (lf 15435874339))) (node (node (node (lf 6198790635083801870468) (lf 15033262176) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8855301943827497320616) (lf 14430027926) (lf 3227943)) (node (lf 10268893319) (lf 35738221977645) (lf 1603340847750348836) (lf 3473761)) (node (lf 10805780625) (lf 14295867589) (lf 139104127393965) (lf 92369177608216)) (node (lf 8560118009301034107016) (lf 15906480269) (lf 68726792364093) (lf 123156577386536))))) (node (node (node (node (node (lf 548869) (lf 131952670539816) (lf 548869) (lf 548869)) (lf 1433773) (lf 7449747535) (lf 14020088513050138345532)) (node (node (lf 13758505101) (lf 15301697636) (lf 13758505101) (lf 13758505101)) (lf 1482931) (lf 14832853203) (lf 3457321)) (node (lf 14429642899) (lf 106115557187765) (lf 1062977070778040484) (lf 3391845)) (node (lf 15101075617) (lf 15369543813) (lf 7584211047) (lf 116558433779736))) (node (node (node (lf 2483101701) (lf 116561118134336) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 15101206735) (lf 17249050817)) (node (lf 1204243) (lf 103916265447589) (lf 139103053766869) (lf 3350935)) (node (lf 720660063086346376) (lf 4362592315) (lf 132506789404901) (lf 3457393)) (node (lf 29140078338053) (lf 127008023109831) (lf 1657386792662171696) (lf 14228373588))) (node (node (node (lf 2617434119) (lf 15302418532) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 6107603027) (lf 3449251)) (node (lf 46732801155093) (lf 12953526453) (lf 6510272591) (lf 3162443)) (node (lf 846764701211852940) (lf 1441187619047702576) (lf 16175145129) (lf 3539325)) (node (lf 25841275035655) (lf 745549) (lf 679987) (lf 1597475))) (node (node (node (lf 92918464454791) (lf 131955623329876) (lf 92918464454791) (lf 92918464454791)) (lf 62126769446953) (lf 121510330785989) (lf 3408153)) (node (lf 14295670933) (lf 12819341499) (lf 140752589553824) (lf 3359063)) (node (lf 1297089473536073744) (lf 680003) (lf 68727060930605) (lf 117657408552976)) (node (lf 10920688686960707141640) (lf 7315529805) (lf 1024123) (lf 1925283)))) (node (node (node (node (lf 1106053) (lf 13087703092) (lf 1106053) (lf 1106053)) (lf 1433763) (lf 14027448519) (lf 141304224653533)) (node (node (lf 96217938927759) (lf 15435915366) (lf 96217938927759) (lf 96217938927759)) (lf 1466515) (lf 1810525) (lf 3244331)) (node (lf 14429642887) (lf 16980091067) (lf 1612349146651181126) (lf 3359079)) (node (lf 417827) (lf 8412670172895966150788) (lf 7584210991) (lf 126454038577176))) (node (node (node (lf 4630814725) (lf 126456722931776) (lf 4630814725) (lf 4630814725)) (lf 15906218125) (lf 132505178595473) (lf 17248821441)) (node (lf 10403094675) (lf 828761849185206420) (lf 139103322218709) (lf 3473729)) (node (lf 828750302635262088) (lf 106115691405471) (lf 16175145191) (lf 3359091)) (node (lf 99517413531813) (lf 8486466157489704943750) (lf 141303419363565) (lf 15436333158))) (node (node (node (lf 11208302727) (lf 1597547) (lf 11208302727) (lf 11208302727)) (lf 35737416622121) (lf 14698586323) (lf 3383707)) (node (lf 99516071190675) (lf 12953526441) (lf 712783) (lf 3293515)) (node (lf 990895282853150860) (lf 141300197744829) (lf 909419) (lf 3441023)) (node (lf 10847144907794593103878) (lf 1679555) (lf 2056371) (lf 14228414548))) (node (node (node (lf 84122371432581) (lf 126458199326806) (lf 84122371432581) (lf 84122371432581)) (lf 106114751783057) (lf 120960574849172) (lf 3522841)) (node (lf 1252047976952643590) (lf 12550824091) (lf 15504023779) (lf 3293533)) (node (lf 15100813471) (lf 1728707) (lf 110016824881924623630434348) (lf 9664552976)) (node (lf 128104447402149) (lf 6241755149) (lf 16980599003) (lf 16912769148)))) (node (node (node (node (lf 1204359) (lf 125356405981236) (lf 1204359) (lf 1204359)) (lf 1053944579064430754) (lf 16040714383) (lf 1153060609606779068)) (node (node (lf 44532435656713) (lf 16107044971) (lf 44532435656713) (lf 44532435656713)) (lf 33538661834773) (lf 68725987057749) (lf 3375413)) (node (lf 13745439023113) (lf 12953559213) (lf 1612349146650951718) (lf 3539303)) (node (lf 1466531) (lf 12027664488512300269574) (lf 132507192058031) (lf 138548666662936))) (node (node (node (lf 11074117765) (lf 138551351017536) (lf 11074117765) (lf 11074117765)) (lf 4228243495) (lf 123709085556881) (lf 3195139)) (node (lf 14161240211) (lf 12416606359) (lf 16980386013) (lf 3178821)) (node (lf 14698143899) (lf 12819325087) (lf 15638257833) (lf 3187075)) (node (lf 99517413499013) (lf 14027382921) (lf 8892402629997261095088) (lf 16912728188))) (node (node (node (lf 13355901063) (lf 16912449603) (lf 13355901063) (lf 13355901063)) (lf 62126769446959) (lf 14698569875) (lf 3293453)) (node (lf 117110136283283) (lf 1515673) (lf 6510321697) (lf 3293521)) (node (lf 855771900802187406) (lf 7121298999747529801888) (lf 1958123) (lf 9663963152)) (node (lf 15503581351) (lf 1794255) (lf 137454121795762) (lf 15033720928))) (node (node (node (lf 10268844169) (lf 138552827412566) (lf 10268844169) (lf 10268844169)) (lf 132503030833297) (lf 14430126278) (lf 3326241)) (node (lf 87421443301511) (lf 35738222026805) (lf 1603340847750594628) (lf 3375457)) (node (lf 106113677910161) (lf 55531042021381) (lf 132507057823917) (lf 10604445720)) (node (lf 8560081976655523119240) (lf 14832738501) (lf 2072701) (lf 13087604776)))) (node (node (node (node (lf 1597587) (lf 131953475846196) (lf 1597587) (lf 1597587)) (lf 7315365933) (lf 62128917192781) (lf 909375)) (node (node (lf 7674566190327676371080) (lf 138554572243056) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1387137825643986964) (lf 12839492374438441861196) (lf 3506485)) (node (lf 1261025489527685140) (lf 16980091061) (lf 1071984270166999238) (lf 3285391)) (node (lf 55528357437477) (lf 13893165191) (lf 1076488969238724782) (lf 12080889908))) (node (node (node (lf 1105927) (lf 14362894422) (lf 1105927) (lf 1105927)) (lf 12819243183) (lf 132506252353681) (lf 3293443)) (node (lf 46730922074131) (lf 104465954128022) (lf 16980353229) (lf 3211591)) (node (lf 12684845197) (lf 35738356260913) (lf 15638241449) (lf 3416479)) (node (lf 6641602578041397330052) (lf 1044949476048404616) (lf 1007699) (lf 12080930868))) (node (node (node (lf 22541666164743) (lf 125358553464916) (lf 22541666164743) (lf 22541666164743)) (lf 62125695672361) (lf 1531274456545771588) (lf 3178773)) (node (lf 99516071190661) (lf 12416622745) (lf 140752589652176) (lf 3424597)) (node (lf 35736342700049) (lf 9445602263833815416992) (lf 68727060930661) (lf 105562780467216)) (node (lf 26940786663461) (lf 1053962173398220994) (lf 2097336) (lf 15436374118))) (node (node (node (lf 1207006482650996740) (lf 15772418144) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 8855301943827497320592) (lf 1794139) (lf 3309863)) (node (lf 118207768879239) (lf 68723839311925) (lf 130307766132933) (lf 3490145)) (node (lf 12953329817) (lf 15369609413) (lf 8855504637150434525356) (lf 98966247473176)) (node (lf 385069) (lf 8707854109071898083468) (lf 1711436586065690716) (lf 125355600674856))))) (node (node (node (node (node (lf 548871) (lf 138549740404776) (lf 548871) (lf 548871)) (lf 1417379) (lf 647239) (lf 1711436585126035516)) (node (node (lf 13758472325) (lf 15772450916) (lf 13758472325) (lf 13758472325)) (lf 12550840499) (lf 16846135515) (lf 3522857)) (node (lf 10671546503) (lf 12953559227) (lf 1044961022799544484) (lf 3424613)) (node (lf 1335331) (lf 125908377247941) (lf 62129856897103) (lf 117657945423896))) (node (node (node (lf 4630585349) (lf 117660629778496) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 16174948559) (lf 141304224555201)) (node (lf 5570224147) (lf 101716973625493) (lf 14832853205) (lf 3375425)) (node (lf 828750302635278484) (lf 4362592303) (lf 15638257893) (lf 3482023)) (node (lf 55528894341157) (lf 118211393151111) (lf 13577312605488510795824) (lf 14362591318))) (node (node (node (lf 4764917767) (lf 15435874371) (lf 4764917767) (lf 4764917767)) (lf 16040583343) (lf 5704933395) (lf 3482023)) (node (lf 46732801122309) (lf 12416622761) (lf 794711) (lf 3195211)) (node (lf 990879889287708812) (lf 1441187619047702560) (lf 1908905) (lf 3359103)) (node (lf 56628003282983) (lf 745551) (lf 1666398938913718322) (lf 1335363))) (node (node (node (lf 9731907719) (lf 138552693194836) (lf 9731907719) (lf 9731907719)) (lf 62125695639569) (lf 120960574963908) (lf 3424537)) (node (lf 1237015) (lf 12685107355) (lf 1153045214430625952) (lf 3408215)) (node (lf 10805829785) (lf 811075) (lf 68726792429645) (lf 123154966773776)) (node (lf 1333088032240467976) (lf 6241755205) (lf 8389615707) (lf 16107044899)))) (node (node (node (node (lf 1204357) (lf 116560312827956) (lf 1204357) (lf 1204357)) (lf 1532079) (lf 16040730831) (lf 141304224653501)) (node (node (lf 113810124972175) (lf 15772467302) (lf 113810124972175) (lf 113810124972175)) (lf 12550824083) (lf 53332555817045) (lf 3309867)) (node (lf 7895918115861830975622) (lf 106115557138605) (lf 1612349146651181094) (lf 3408231)) (node (lf 811043) (lf 1630279) (lf 7449927759) (lf 10201423896))) (node (node (node (lf 10000343173) (lf 12885778496) (lf 10000343173) (lf 10000343173)) (lf 3288719399) (lf 15101206733) (lf 1157563658807279808)) (node (lf 14161191059) (lf 846776247694688404) (lf 15101305045) (lf 3506497)) (node (lf 155037179789339) (lf 12953575599) (lf 16175145191) (lf 3391859)) (node (lf 99517145063557) (lf 14027382981) (lf 141303419363537) (lf 1294443))) (node (node (node (lf 13355786375) (lf 1925315) (lf 13355786375) (lf 13355786375)) (lf 26941189333009) (lf 14295916691) (lf 3178761)) (node (lf 117108257235091) (lf 12953526425) (lf 1576312652178309198) (lf 3342667)) (node (lf 87421577519247) (lf 141300197744825) (lf 876643) (lf 3473791)) (node (lf 11745435815) (lf 1794253) (lf 1859795) (lf 14362001443))) (node (node (node (lf 9731907717) (lf 14362173526) (lf 9731907717) (lf 9731907717)) (lf 106114751766697) (lf 1761367) (lf 3195163)) (node (lf 87421443301523) (lf 16845856923) (lf 8634112179769926238370) (lf 3342685)) (node (lf 88521357598865) (lf 1859779) (lf 110016824868412175078228012) (lf 15771762704)) (node (lf 128104447402121) (lf 14027432133) (lf 16980598971) (lf 98967321215016)))) (node (node (node (node (lf 1335431) (lf 126455917625396) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 1071971074416623758) (lf 1139548160517701820)) (node (node (lf 82209907429036952849055752) (lf 16108052592) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 33538661720085) (lf 68725987057741) (lf 3391797)) (node (lf 18143619768329) (lf 16980123837) (lf 128108608413863) (lf 3178861)) (node (lf 1859747) (lf 12027736546106338197510) (lf 131407143362735) (lf 1294371))) (node (node (node (lf 11074183301) (lf 14227767363) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 16175079633) (lf 3227907)) (node (lf 7748434236364146507923) (lf 12819308711) (lf 139103053717709) (lf 3227973)) (node (lf 14698111123) (lf 12819226783) (lf 16175145189) (lf 3219847)) (node (lf 125906229502117) (lf 15637995657) (lf 9445818464106941382832) (lf 11274616867))) (node (node (node (lf 13356032135) (lf 16913031292) (lf 13356032135) (lf 13356032135)) (lf 62125695688721) (lf 8043744303020015894674) (lf 3522833)) (node (lf 10268876933) (lf 106115288703129) (lf 53332555735073) (lf 3342673)) (node (lf 855771900802154638) (lf 9445602264933595545776) (lf 1925347) (lf 10939924496)) (node (lf 15503515783) (lf 1925327) (lf 17248886969) (lf 15301640227))) (node (node (node (lf 11342585993) (lf 125359358771296) (lf 11342585993) (lf 11342585993)) (lf 106114751733905) (lf 14430126230) (lf 3309861)) (node (lf 10671562903) (lf 68723839311931) (lf 1603340847750594596) (lf 3408225)) (node (lf 123705863954577) (lf 11953868503918561476612) (lf 139104127590605) (lf 10200834072)) (node (lf 8560118005452542083208) (lf 15906480325) (lf 68727732019293) (lf 116559507521576)))) (node (node (node (node (lf 873787397950718084) (lf 138550545711156) (lf 873787397950718084) (lf 873787397950718084)) (lf 90673421238059478307602444) (lf 62128917192721) (lf 210014909087806)) (node (lf 7674638256168252850316) (lf 11363464594523139899412) (lf 123709890978005) (lf 3522869)) (node (lf 1261021641035644936) (lf 16980091053) (lf 1071984270166999206) (lf 3375473)) (node (lf 29139809902597) (lf 15503909063) (lf 1974385) (lf 12886196288))) (node (node (node (lf 1543577607) (lf 15033172035) (lf 1543577607) (lf 1543577607)) (lf 16040468655) (lf 8855446076609906966672) (lf 3326211)) (node (lf 46732801122323) (lf 101167016493206) (lf 9298167940976811344076) (lf 3227975)) (node (lf 12684894357) (lf 35738356260897) (lf 15638241449) (lf 3441021)) (node (lf 8412490009117514285188) (lf 127556637982856) (lf 1007667) (lf 12885426211))) (node (node (node (lf 22541666164741) (lf 126458065109076) (lf 22541666164741) (lf 22541666164741)) (lf 35737416605713) (lf 1531274456545771540) (lf 3211543)) (node (lf 117108257235077) (lf 12953526441) (lf 123709823778976) (lf 3473749)) (node (lf 53328528744465) (lf 1597507) (lf 62129722662989) (lf 9664225296)) (node (lf 26940786663433) (lf 1679437) (lf 1900728) (lf 876579))) (node (node (node (lf 1207006484530044932) (lf 131956428636256) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 1466419) (lf 761947) (lf 3375401)) (node (lf 14429659287) (lf 68723839311917) (lf 130307766132901) (lf 3514795)) (node (lf 15100813465) (lf 13758931077) (lf 9298240007368015970476) (lf 105563317338136)) (node (lf 483375) (lf 1695823) (lf 1711436586065690684) (lf 126455112319016))))) (node (node (node (node (node (lf 548883) (lf 105565196386356) (lf 548883) (lf 548883)) (lf 1532077) (lf 7449731143) (lf 141304224768237)) (node (node (lf 87420906365063) (lf 131956697071716) (lf 87420906365063) (lf 87420906365063)) (lf 12148170899) (lf 14698569883) (lf 3162411)) (node (lf 118208171532423) (lf 12685107381) (lf 1062977070777794724) (lf 3457381)) (node (lf 303139) (lf 125907840311429) (lf 62129856897071) (lf 123155503644696))) (node (node (node (lf 2483200005) (lf 123158187999296) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 14027448465) (lf 17248952545)) (node (lf 82814444134824463330082835) (lf 846777897163571364) (lf 16980353243) (lf 3408193)) (node (lf 828746454143238280) (lf 1432179870104240174) (lf 15638257893) (lf 3506545)) (node (lf 55528894275589) (lf 127007486173319) (lf 1657386792661942320) (lf 15033679968))) (node (node (node (lf 4765048839) (lf 15436636262) (lf 4765048839) (lf 4765048839)) (lf 16040452239) (lf 5839151123) (lf 3514795)) (node (lf 10182981044251920580612) (lf 12416622745) (lf 794703) (lf 3244363)) (node (lf 990895282853200020) (lf 1441187619047604256) (lf 1925227) (lf 3383707)) (node (lf 56627600613383) (lf 12175328519692063703106) (lf 2056419) (lf 1597603))) (node (node (node (lf 10268778631) (lf 123159664394326) (lf 10268778631) (lf 10268778631)) (lf 62126769446929) (lf 120960574963860) (lf 3473689)) (node (lf 47830433718291) (lf 16845873339) (lf 1859683) (lf 3178845)) (node (lf 10805829777) (lf 1614019) (lf 68726792429613) (lf 125353990062096)) (node (lf 1333091880732508168) (lf 7315497029) (lf 8389615675) (lf 16107462768)))) (node (node (node (node (lf 1335429) (lf 117659824472116) (lf 1335429) (lf 1335429)) (lf 1925295) (lf 16040714439) (lf 1153060609606910172)) (node (node (lf 113810124955783) (lf 131956831289446) (lf 113810124955783) (lf 113810124955783)) (lf 1482805) (lf 68725718605909) (lf 3326251)) (node (lf 1253401) (lf 12953559221) (lf 13208364209366475784230) (lf 3424615)) (node (lf 1351843) (lf 56630687948871) (lf 7449927727) (lf 15771828248))) (node (node (node (lf 11074084997) (lf 15772155968) (lf 11074084997) (lf 11074084997)) (lf 4228259887) (lf 16174948557) (lf 3162371)) (node (lf 12013723795) (lf 846777897163456660) (lf 139103322218701) (lf 3522881)) (node (lf 10671579283) (lf 12953575583) (lf 1908967) (lf 3252619)) (node (lf 125906229469349) (lf 13356277897) (lf 141303419347153) (lf 1925278))) (node (node (node (lf 11208351879) (lf 16107044931) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 14698602707) (lf 3227913)) (node (lf 12147925139) (lf 1581241) (lf 1843297) (lf 3178833)) (node (lf 720663361889681550) (lf 141300197728433) (lf 1007723) (lf 83572547584016)) (node (lf 11342766215) (lf 1925325) (lf 1859763) (lf 14362632278))) (node (node (node (lf 10268778629) (lf 15772336214) (lf 10268778629) (lf 10268778629)) (lf 97318390276241) (lf 1540278906820018198) (lf 3326235)) (node (lf 10268893331) (lf 9224227824150620029082) (lf 1876069) (lf 3211615)) (node (lf 106113677910169) (lf 1613893) (lf 139104396091621) (lf 131951059927056)) (node (lf 101716168319113) (lf 14832771277) (lf 16846119099) (lf 105564391079976)))) (node (node (node (node (lf 1597575) (lf 12080472116) (lf 1597575) (lf 1597575)) (lf 3288703013) (lf 1712209) (lf 1153060608667254972)) (node (node (lf 97317584773257) (lf 16912449643) (lf 97317584773257) (lf 97317584773257)) (lf 1387141674136125476) (lf 68725718556749) (lf 3424565)) (node (lf 18143619751945) (lf 12685058221) (lf 127008828350631) (lf 3309933)) (node (lf 1351717) (lf 14430101703) (lf 1080995317913796814) (lf 1335454))) (node (node (node (lf 13221666949) (lf 14228676692) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 15101206673) (lf 3252619)) (node (lf 1220629) (lf 12416508055) (lf 14832804045) (lf 3293509)) (node (lf 102815008776339) (lf 864796144299262110) (lf 16175145189) (lf 3375485)) (node (lf 125905692565637) (lf 127557309087940) (lf 9445818463007429755056) (lf 11275624488))) (node (node (node (lf 7305658333200028598407) (lf 117661971955796) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 35737416605737) (lf 1744981) (lf 3391763)) (node (lf 12147957909) (lf 12953526453) (lf 1585320401323032608) (lf 3375445)) (node (lf 855771350710796430) (lf 9445602264933595545760) (lf 2056427) (lf 92368640737296)) (node (lf 8486285992611741450374) (lf 1794243) (lf 2097384) (lf 15302156388))) (node (node (node (lf 11342651529) (lf 126458870415456) (lf 11342651529) (lf 11342651529)) (lf 7084346957107568115856) (lf 118211594469526) (lf 3211559)) (node (lf 118208171548823) (lf 68723570860085) (lf 1603336999258325028) (lf 3440993)) (node (lf 123708011454623) (lf 11953940561512599404548) (lf 139104127590573) (lf 10939990040)) (node (lf 8560118009301034123400) (lf 15906611405) (lf 68727732019261) (lf 117659019165736)))) (node (node (node (node (lf 1089541) (lf 12885450816) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 12396644407632502292496) (lf 17249050865)) (node (lf 7674638256168252850312) (lf 1387141674136010772) (lf 139103322218715) (lf 3326269)) (node (lf 1261025489527685128) (lf 9298023808194401697964) (lf 1044962122311188646) (lf 3408241)) (node (lf 55528894308389) (lf 14430036103) (lf 62129856946225) (lf 1294403))) (node (node (node (lf 2617319431) (lf 15033983072) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 1728595) (lf 3350935)) (node (lf 29138736029701) (lf 104465954029718) (lf 6510305367) (lf 3293511)) (node (lf 14832279693) (lf 35738356162593) (lf 1974505) (lf 3473789)) (node (lf 8412526037914533249156) (lf 127557309087880) (lf 811091) (lf 12886237248))) (node (node (node (lf 22541666230281) (lf 14227955796) (lf 22541666230281) (lf 22541666230281)) (lf 62126769446957) (lf 1531270608053633044) (lf 3277079)) (node (lf 12147925125) (lf 12953526425) (lf 140752589652128) (lf 3490133)) (node (lf 53330676293657) (lf 565315) (lf 62129722662957) (lf 13087408144)) (node (lf 10920688686960707141640) (lf 5436448837) (lf 17181769912) (lf 1925155))) (node (node (node (lf 9731940485) (lf 138553498501216) (lf 9731940485) (lf 9731940485)) (lf 3959857203) (lf 6241869907) (lf 3408169)) (node (lf 10671546515) (lf 68723570810925) (lf 128108474179749) (lf 3539297)) (node (lf 12953329809) (lf 15369674949) (lf 9298226494919463764140) (lf 10201096216)) (node (lf 876591) (lf 5436465223) (lf 1711436586065559612) (lf 11275165736))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bda44ec4b90c29 0xaba37bc6650e62 0x6ce06f81b3062e 0x116a44fc2830575) (w 0x1c0a450c5fb0b76 0x229638f88a38e76 0xaa2453c0c30531 0x1b8a16ac30f05aa)) (q (w 0x1cec39c46e38e8e 0x16c02e80089153 0x24612380909157 0x1872456c5cf0a39) (w 0x1b8c33048af8b06 0xdc068801c9163 0x119a459c46508ce 0x22de30788b58b92))) (q (q (w 0x1d1245cc44108b9 0x22f639b88bb8e8e 0x11a245fc39708f1 0x22a438f48c18702) (w 0x23162d085fb1187 0x231e3118621104d 0x231c43f862b1065 0x232e0b881289193)) (q (w 0xcae19583310425 0x142a198c16f0251 0x1cec35348cd89d2 0x1b1639a86c4919f) (w 0x1cae325872b0b89 0x177a468c7310d2d 0x1cec36c48d38a8a 0x235e1ce851e91ab)))) (q (q (q (w 0x1a5237dc6fd0df5 0x1a5414d48d9919e 0xe7423b48db8c82 0x237e39886da91bb) (w 0x1b7c323869b0535 0x190437a84d691c3 0xde423248e38db2 0x239e353834891cb)) (q (w 0x1a92474c39f08f1 0x1cd433648eb8e8e 0x23b635283468cdb 0x1874477c7450c96) (w 0x23ce3a3873691e3 0x23d635488d1053d 0x11aa47bc53f0bbd 0x10d427248f986f2))) (q (q (w 0x23f6190834691f7 0x1c2c47fc7470e39 0x240e2a285dc9203 0xf1c34686f10d95) (w 0xa1c15449058402 0x80431f868e920f 0x24262e084f68d1f 0x23f2485c5ed0425)) (q (w 0x5943cc48fd8d52 0x35c06c880c921b 0x244625c8466921f 0x244e25284b707b5) (w 0x24561de83ed077d 0x1a5248bc21f0425 0x1bf434d49198e76 0x238422f491b8dbe))))) (q (q (q (q (w 0x1c1c39286dc923b 0x11da48fc4f708be 0x3442354921873e 0xaa2491c379096e) (w 0x1d12492c2830636 0x23641a448eb91d6 0x238e4718460924f 0x11da494c6fd0dbd)) (q (w 0x5943d3492b8ba2 0x156430b492d82fa 0x24c63a3870a925f 0x174415e49338e02) (w 0x24de25383da926b 0x80249cc5c308bd 0x23fc3a2468d8d1a 0x103c2cd47458c3a))) (q (q (w 0x114c09a848891ff 0x192c385850a826b 0x24ee27485830c97 0x72477c8ef115d) (w 0xaf23d0c7970f42 0x1cf249ec1910326 0x244c45948d191a2 0x244e398873c9167)) (q (w 0x24fe14f88d10bfd 0x67c1318927053d 0x250624285d2924f 0x12dc1bc80e108d5) (w 0x112c22683db003a 0x12dc47c48b39166 0x25162f185fe9287 0x251e12481590691)))) (q (q (q (w 0x1dea4a4c5e30bf9 0x1ce24a5c2d30592 0x25361a288cf919e 0x1aa24a7c0d50255) (w 0x14124a8c6810e62 0x17bc2e9495386fe 0x22ce1cc88b292ab 0x18d24abc19703c1)) (q (w 0x2434589598e5e 0x1414113857c92b7 0xc64109495d8a02 0x1a06398868092bf) (w 0xc244af49618e42 0x244ac86c692bf 0xe244ae4959878e 0x259639786c692c7))) (q (q (w 0x12224b3c2830555 0x14024b4c133094e 0x15d4281496b8aea 0xc2c18e821292db) (w 0x24de25d89368617 0x742bc803707f5 0x4c405583db0426 0xc2c0a581490266)) (q (w 0x17ac09a40ab926e 0x20c03f83db003a 0x25be0b389370156 0x18f24b8c19f09ed) (w 0xa1c05a463d8c7e 0x116c2df84f2850f 0x18fe32086d90e06 0xaa419982230425)))))) (q (q (q (q (q (w 0x1c0e141889f0556 0x174a4b9c0cf0039 0xcbc3b949758512 0x25e6084877292ef) (w 0x1e124bdc06d0781 0x241a4bec39d098a 0x33c4924907819e 0x26060cf81e092ff)) (q (w 0x24924c1c2890425 0x178c2fd498581be 0x26262f585d2930f 0x17b41ed85790425) (w 0xc2c30b86130bd6 0x67c27c4937926e 0x16d411085b09317 0x17f24c6c5b10afe))) (q (q (w 0xbec1a4898f919e 0x264e2b185fc9323 0x19aa4cac1670eb9 0x156c4c8466b8c92) (w 0xc4c195499784c6 0x26660b4835b06b2 0x11844cdc8df0e79 0x14142ac836f0bf6)) (q (w 0x16ec22e499d8a06 0x1cf436f85ff133f 0x1a5c34d86430c8e 0x18dc31a80088c8f) (w 0x190c36d845c8d2f 0x17fc14c873d0b86 0xb3c2ef46db8c8e 0x26862e1845c8dbf)))) (q (q (q (w 0x268e34a86d90536 0x47a4d2c13102a1 0x113c4aa49a780be 0x30c17d86da92ab) (w 0x26ae1f385fa9353 0xaea4b9c03512e5 0x260e0c881d31306 0x1a124d6c283054d)) (q (w 0x26be0f386858c92 0x167c1a983210c39 0x192434e49b18492 0x256e4ad82008c93) (w 0x259a4d9c1b51359 0x30c4d149678592 0x65c1b78504936b 0x30c36c89b508c2))) (q (q (w 0x16f43238298936b 0x26a417d80c30c8f 0x26de3f787ed1353 0x1172345c68b0401) (w 0x13ca4dcc5fb1336 0x1b1c1e349bb8b72 0xc0e1818212937b 0xc1e18b83070425)) (q (w 0x1c8a4dfc8cf0c09 0x270637c87238e4a 0x198a4e1c4d70b52 0x26024e2c6950e76) (w 0x228c33f49c784c6 0x272e01a82a89393 0xa6a4e6c2230551 0x1fc0a549cf8186))))) (q (q (q (q (w 0x274e16489ac93a3 0x227a4eac6a9068d 0x15dc28149d78592 0x276e46a866293b3) (w 0x18bc00449dd88be 0x25cc154462f8c62 0xa0c164830713a6 0x1c94341463183a6)) (q (w 0xf024efc66712e7 0x22c423749e18872 0xe7426288729163 0x2796167883293c7) (w 0x276e22e89db0235 0x279e0c3818b139d 0x14544f4c2cf0bb9 0x131424989a9104a))) (q (q (w 0x18c24f5c97d073a 0x21bc02a819106d2 0x278c26289eb101e 0x5a43d24631873a) (w 0x27ae262882493c7 0x27b63188623073a 0x26d44d1819f10d1 0x25bc3b149a38186)) (q (w 0x135c02f84170f4a 0x190433186f50242 0x74c3fb83991346 0x1540c8836903a2) (w 0x30c0af85170a2a 0xf6a4b7c4c510de 0x52421889a38266 0x2ae18581670156)))) (q (q (q (w 0x1aa40a4c7310cc9 0x1e924f7c11b136b 0x28c00e807f0156 0x131c1e340a390de) (w 0x22ac31a86370d8e 0xda402f87630146 0x28e41c87cd10da 0x84c099828905dd)) (q (w 0x25b44ec860707b6 0x65c43487a50a06 0xd1c0ef89c70642 0x190c32286a90d06) (w 0x28c09086650cce 0x1fdc18582630732 0x21bc43881d103a6 0x122c248848d098a))) (q (q (w 0x6441b480c312de 0x145c28a80550382 0x203a051c15f0c3e 0x261400e40ab898a) (w 0x6441b482c912fe 0x27b405180ab00aa 0x28e4be839d0c62 0x24dc28bc4c510dd)) (q (w 0xe640c8836903a6 0x28e1ce86310146 0xa6a303c2cf1049 0x1402318c121138a) (w 0x131442b463586f6 0x28e051839d0c6f 0x190e05b848b08cd 0x6441b4886f1165))))))) (q (q (q (q (q (q (w 0x28c262839d00aa 0x191616485dc8147 0x482332c3890a09 0x4bc0a34683817e) (w 0x1b1e2de85fe828f 0x190434a87390532 0x1a56139809c8c83 0x1fda39cc38908d5)) (q (w 0xa2c2e948ab898a 0x4bc05a48b3889a 0x178c30040b581a2 0x24de087894a8c03) (w 0x1e724b6c1650f65 0x1d1c33e496f82ca 0x25f60b281248e8f 0x17724f6c55b0bf5))) (q (q (w 0x28c28a89f185a6 0x27ce22484748147 0x174a4fac0f50f45 0x17f2175c2ed05d6) (w 0x1bba176c56305fe 0xc7a362c3c70d8a 0x39423742e585ca 0x1bbe1308348863f)) (q (w 0x17724fbc6e508dd 0x1d044f649f985b6 0xc0e186830293f7 0xc1618283130425) (w 0x268a186c2c90bb1 0xda40aa81510822 0x14141fa85028627 0x27f61b7846a9347)))) (q (q (q (w 0x7824cdc99b08b5 0xbc1e049ff8d0a 0x27be4f783489403 0xccc07f813702ad) (w 0xb4c07a82ba826f 0x280e2e084f482af 0x1a743828a058536 0x1d0c39e86b10e62)) (q (w 0x170422c829a8d3b 0x1c042fd84f509f2 0x156c0cf87370d26 0x37c10f81bc940f) (w 0xc3c15482a706b6 0x1d142d14a098306 0x6400a810c8e8b 0x11bc2df850a9417))) (q (q (w 0x172c10f82a6941b 0x1d2a2e5c2210c22 0x18ac2ed4a0f8e62 0x80c10383369423) (w 0x1494275851e9427 0x244e4898704942b 0x272c4e94a178bfa 0x11ca50cc2831397)) (q (w 0x114423b4a1b889e 0x16e42fd4a1d8206 0x17f4479870a943f 0x23ce274855b0a1a) (w 0xa9a510c5390bb9 0x288e1038285037a 0xaf2512c73b0e19 0x1662513c05300aa))))) (q (q (q (q (w 0x163c4824a29881e 0x2404285458d8b1a 0x13ac28e458f8b46 0x28b629785dc9457) (w 0x1c3c2d187310e41 0x28be11f81d68e43 0x28c62e889350576 0x156c390c7210a19)) (q (w 0x28d602581289467 0xaf415d8a27145d 0x23ca517c0fd08ee 0x28ca479c5e30b06) (w 0xaaa519c4e90b06 0x28de06d812b005e 0x142a51cc8a50b45 0xcb41824a3b8b06))) (q (q (w 0x168a51ec35906b6 0x16e42854a3f8b06 0x1c1639887049483 0x66c301891309e9) (w 0x14fc44a46038ace 0x283e507870e9487 0x1b62388c7250e21 0x3f449e46d9944a)) (q (w 0x12c42724a25945e 0x291625084de945f 0x218a385c7470e15 0x1bc4a747478a7e) (w 0x291e2ad85fc929f 0x492383c7250e0d 0x1772392c129005a 0x74c15c4a498a4a)))) (q (q (q (w 0x293619482129497 0xaba098c13105dd 0xefa157c02d005e 0x160c42e4a4f80f2) (w 0x11044354a5190c6 0x160c2864a5390ba 0x245e11d891694ab 0x16a252bc04d0a3d)) (q (w 0x2252cc5fb1186 0x178c52c463d8c7a 0xbc4190835694b7 0x297e0ea82bc94bb) (w 0x27a530c0f50f65 0x22c0aa4a63886e 0x299e171833694cb 0xae2534c1b90555))) (q (q (w 0x8fc15e4a6b8486 0x84c536c283113e 0x29c6274850c94df 0x299e44f8a6d14cd) (w 0x1dba4e6c9cd0555 0x1aba539c26304c2 0xc8415c46af8d62 0xafc120815494eb)) (q (w 0x87c13c4a77866a 0x29b43818a6694f3 0x1e42381c2830552 0x105253dc74f04ca) (w 0x99444d4415811a 0x13c04c4a7d8ee2 0x2b42e94a7f8096 0x2a0e02882b89503)))))) (q (q (q (q (q (w 0x18d2387c7310e1d 0x13ac28d46358ae2 0x1d6c13288308e63 0x2a1e07a8124950b) (w 0x2a26237838d0771 0xddc1e389650d69 0x2a2e2ad856112cb 0x2a3601982250379)) (q (w 0x2a32048c4130121 0x155c2f84a8d831e 0x166e2a9859a8be3 0xeaa2cbc5530b2d) (w 0xdb427643ab86d2 0x11561b5845489db 0x75a1c5c3670715 0x154c2cc41d78322))) (q (q (w 0x15ee2a8857a8b33 0x15fa2bec5510af9 0x63c0de457f8aa2 0x6ee0c781ba837b) (w 0x23fa0dfc18f037d 0x63c48b48ff8aa6 0x28a62a98a28922f 0xb52547c62711ed)) (q (w 0x15242b642d581ae 0x15ae2a4856a8adb 0x7222b4c5490ad1 0x6240e541c98312) (w 0xdde1af83768397 0xe521c9c3610725 0xd7c1ba439586c2 0x6a60c381a886eb)))) (q (q (q (w 0x284250cc2c91431 0xb444814a9185ae 0xc6618c85ca9527 0x288a189c16b0625) (w 0x152454545cb8422 0x16362a5858c9447 0x2231dc63b0011 0x18e400446338c66)) (q (w 0x18e632b80a68013 0x802053c659014d 0x1a2410046578d0e 0x876348821c8403) (w 0xf1a32cc6c3078d 0x1b2c1e346878d92 0xf1e36683c68d13 0x18e22e2c72d0b89))) (q (q (w 0x1cec2e246398e76 0x19a637e86688b8b 0x29a32ac6b10ca9 0x1ac410e40a78d62) (w 0x195e3998656843b 0x18ca32cc7330cb1 0x1cd410046338e6a 0x193e397864e8403)) (q (w 0x1ad233cc72f0cf1 0x1cbc35e46918e5e 0x2638d80088d63 0x194a343c71b0d0d) (w 0x1bc435b46538de2 0x1ade37886be8d6b 0x1baa35ec6f10da5 0x1bc431d46bf8de2))))) (q (q (q (q (w 0x1a2637886888c77 0x1a7a337c6a30cdd 0x1a8c339469f8d46 0x1a8e426801c8ce7) (w 0x721e8c3d10039 0xd9c00e436b86d6 0x1b0e3e1801c86cf 0x72364c84b0039)) (q (w 0xda400e435d86ba 0xdb61b6801c86d3 0x721e5c3cb0039 0x1fcc00e43d787ae) (w 0x1b36421801c8d97 0x72369c8370039 0x215400e46eb9042 0x1bf6428801c8de3))) (q (q (w 0x7238dc83b0039 0x1e0400e472d908e 0x1cce41f801c8e5f 0x7239ac80b0039) (w 0x6c1ed401d8ebe 0x1cee3e383da8037 0xf6a008c01107b5 0x1f8c39d4017802e)) (q (w 0x1a8e3f186a287b7 0x1b0a276c19509d9 0x1f8436446c3830a 0xd763e2835c8d93) (w 0x1b2a1b6c19506d9 0x1f5c36646cb8f6e 0x1b4e3e586d28d9b 0x1bc2375c7bf0dd5)))) (q (q (q (w 0x1f9c37e46f18fd6 0x1c6e3e7871a8dfb 0x1cba396c7db0e59 0x1f4c399472f8eee) (w 0x1cd63dd87348e67 0xafa00ec7550039 0xd7c511473b9306 0x1d7e0cf8a048eab)) (q (w 0x1e0607c80ef0dd5 0x1f0e0cf8909052d 0x1f1e140827f12b5 0x1f6e14f8299033a) (w 0xaac4e6802f0379 0x246445187c28fe7 0x1a9c45184f48f87 0x156c4cb83490b72))) (q (q (w 0x1904353480b833e 0x1c1450182969043 0x17f43a1873d0c92 0x147a41bc19f0ab6) (w 0x8a4309483b83a2 0xfd42e4883f8af6 0x12ac45b846708d6 0x206c2c188149087)) (q (w 0x6b60d682aa908f 0x1cd241fc83f0c1d 0x1472425c0f901de 0x25842d4484d83a2) (w 0x99402f841d03d2 0x215638384f490a3 0xa5c2dc89098d32 0x25862ad819f106e)))))))) (q (q (q (q (q (q (q (w 0xd5c13582711499 0xbec405498386b6 0x16f44b0480b84c6 0xd41534837906e) (w 0xdd22e5c5cb050a 0x13cc32c81a10d66 0x124c24a841909ea 0x18142d485b90bca)) (q (w 0x228c4548723148e 0x156c1a486a70d56 0x287c27a496184c6 0x25624cbc8a31152) (w 0x15ea4acc4450886 0x57c4b04a03844e 0x28141878824940b 0x21b441c831b10e6))) (q (q (w 0x24e414c4a1f85e2 0x242a49cc91911aa 0x242e30b86130442 0x256a323c6470db5) (w 0x78236dc1c5038e 0x172c154495b8382 0x9ac1094285850a 0x106c1e3427184e2)) (q (w 0x15742d045cb8832 0x29362e484769447 0x168a545c2630691 0x78254ac5490a96) (w 0x25a254bc189030e 0x1ca24b4c5eb089e 0x2432f4a998cd6 0x1c5c2b6400981d6)))) (q (q (q (w 0xcbc15d465f8d12 0xb0c54ec1091537 0x123422d4a9f8506 0x2a8e245892e9543) (w 0xab2552c2c31359 0x4840f480b7032e 0x119a553c6810292 0x2aae25c8aa981c6)) (q (w 0x11d2556c21f0379 0x12d44724aaf8212 0x2ac62748a3a896b 0x1baa2d2ca990b49) (w 0x2ace00880170036 0x2ad603f806d0141 0x2ade04380810131 0x135a55cc2c30575))) (q (q (w 0x13d43ea4abb8836 0x1e7255ec187031a 0x41c4744abf8212 0x214c2ad84f29583) (w 0x2b0e1af83651082 0x225a562c49309ad 0x2b1e2a4854f0bfa 0x265a564c5e3148d)) (q (w 0x17ea565c55b0926 0x41c4904acd8a9e 0x2b3e2f385fe9243 0x18724c3c55b130d) (w 0x116a568c22f0462 0x2492569c36306be 0x42423b4ad58586 0x108432c86ce95af))))) (q (q (q (q (w 0x2b6e1ce847295b3 0x1ae256ec2190ad5 0xd7c01483750c7a 0xa0c16182a886eb) (w 0x2b7e2a684f48d73 0x18fa566c5491599 0x2b3a570c56506e2 0x1142884acf85ea)) (q (w 0x8c41168a70808b 0x17406081208463 0x11841b8895895c7 0x142a569cad308ba) (w 0x6f2204c4050812 0x10c0224ae5806a 0x2b9e27484f2808b 0x2ba616183111359))) (q (q (w 0xf0e1e283c30841 0xf161f283e909f1 0x1c6203ec3eb00f9 0xfae2a48add0d1e) (w 0x146a210c3e909e5 0x152456f4add873a 0x2bae191834495bf 0x2ae24ddc9bb0bf9)) (q (w 0xe41b34ab98506 0x2ec052845c95db 0x6c00b86cc814b 0x1740f44aef8022) (w 0x112446e4af18342 0x2bd6334811a95e7 0x48457bc9df03d1 0x2bb60c78aec95f3)))) (q (q (q (w 0x2aca57dc1090581 0xe3423c4ab3905e 0x2bfe18786b895fb 0xb022f4c5e90c39) (w 0x6c1b44b018382 0xf7c1f188a09607 0x2c1635889bc9143 0x1a32575c2f515d5)) (q (w 0x1472583c24b04ae 0x21ca584c59303a6 0x5c38d4b0b8972 0x2c36437801b0022) (w 0x1ae618780e30d71 0xd56161832f06a9 0x2ba41aa831915c9 0x1e9418882c315aa))) (q (q (w 0x2b3c4678aea8623 0xe7c08584768633 0x2b3e4da812086ab 0xefa56ac44915b5) (w 0x27256dc52d073a 0xb9c1424ae580fe 0x25344a242858be2 0x84419b82b8929b)) (q (w 0x6f2574c1910416 0x2bae16489ad1432 0x79a587cacf068d 0x284c57541c38386) (w 0xd12533c9d714ce 0x1304344498f931e 0x13044de4b11898e 0x235422f4b13898e)))))) (q (q (q (q (q (w 0x110e2218aa0962b 0x47a550c44908cd 0x3940f389df93be 0xa0c15c889f0382) (w 0x64c0c782a6962f 0x124c2ad863e9633 0xe5c1cf8b029637 0x6c00b86fc9607)) (q (w 0xdf41e04b1d912a 0xd22590c431163f 0x233c1a449bf937e 0x2c961cb84729647) (w 0xef2593c065077d 0x275248ac9150716 0x1b459049d58292 0x19421c83be9643))) (q (q (w 0x13b62aa84ec9653 0x2cae1df8031076d 0x11a2596c38b076d 0x1a044ab40d381a6) (w 0x11cc4c2836a92af 0x14fc267862d143a 0x42c1418ae90bba 0x2862597c1d914ce)) (q (w 0x11c41b485d30c12 0x299c0858b2f0206 0x14bc27681d915d2 0x14fc267862d0506) (w 0x15423c44718bba 0x29b415e81d70c13 0x76414184710212 0x11c616485dd0a5e)))) (q (q (q (w 0x176a477c5e311dd 0x11c62388ae98592 0x168a242c4850be1 0x2cbe27a8a7103b6) (w 0x42c23c4b318e46 0xdaa59ac39f1667 0xc3c50c4b3788a2 0x11d408187a11673)) (q (w 0xae259dcb35153e 0xa0c0c88b190696 0x114459c836a967b 0xb5c2ed8b3d1676) (w 0x292a238c471166a 0xc1c1544a4b866a 0x18b42ed4b3981c6 0x133c3228b3b8a7e))) (q (q (w 0x2cec2ee4b3d8592 0xae4028871a9677 0xa0c5338a130152 0x21c04c4b3f8592) (w 0x2cfc4bf81670e36 0x274c154821f151a 0x21c450f8aeb1432 0x21a40ec830d0c3e)) (q (w 0x16459e82c90506 0x2cfe238805f0ec6 0xd1c538870f0d51 0x275c15e83210382) (w 0x2862387c2c90506 0x41407f871b143e 0x98c2c187a50e1e 0x14fc297887110d6))))) (q (q (q (q (w 0x11c4412815f10d2 0x2a9c47e8b168e1f 0x187c4388a1f04c6 0x2cf4387830d167e) (w 0xa0c412815f10d2 0xc32387c4710592 0x23f638786290a7e 0x215a50fc2d70bb9)) (q (w 0x2cba35cc4930d72 0x14bc43584e90b06 0x1cfc49887050e46 0x287c2fd87370e7a) (w 0x23f4438855b0bc6 0x11c438786b910d2 0x21cc31183108d73 0x11c438781d90d72))) (q (q (w 0x1ae620685988623 0xd1a387c0e30559 0x11c1c942318462 0xddc35a871691fb) (w 0x100426b47178ad2 0x100c1ff850a943f 0x2c5e12e8348954f 0x1182597c1cd0571)) (q (w 0x17f259ec3730182 0xba42f84b3f85f6 0x2d0e1bf81bc9683 0x14fc5a2c6290bbd) (w 0x2d2621184e2968f 0x176a2e2c5c50e91 0x4fc04d4b4b8c42 0x156c2f18744827f)))) (q (q (q (w 0x2d3603386ca8e8b 0x1b2a5a7c39d1439 0x12ac2354b518096 0x2d5607e812496a7) (w 0x49a52bc04b14ad 0x75a5abc2bd0096 0x146602a82430a32 0x176a035c06b0255)) (q (w 0x187c2ed4b598c46 0x3f449a847696b7 0x1c945a8812896bb 0x2d7e033836a96a3) (w 0x2d86133841d1385 0x27062d389c109ad 0xdda5a1c3811685 0x6f2359c62f0d66))) (q (q (w 0x18520dec2ab139a 0x3543654b638aee 0x28c28e4b658192 0xcd40ab4b678a36) (w 0x2dae275850296d3 0x14025b6c5350bb1 0x2625b7c52509d6 0x29aa5b8c08b0472)) (q (w 0x4143654a6b848a 0x112423b4b7381fe 0x2d0e5a1846a96eb 0x275a5bbc1d51429) (w 0x75a541c2831506 0x13ac5b34b7980a2 0x9c41ad4b7b8a4a 0xe741db4b7d82fe))))))) (q (q (q (q (q (q (w 0x2e06224846496ff 0x5ce0b9827106a5 0x283637189311419 0x185c2f6822714dd) (w 0x75a537c9ad0c26 0x12ac30b4b838472 0x16de21a85b6970b 0x26ca507ca0f0c39)) (q (w 0x37c53449b3862e 0x2e260858b74970f 0x2cce1418a271665 0x138a5c5c4e909e9) (w 0x13ac2e94b8d886a 0x2bd657a869a971f 0x137a5c8c2fb106d 0xdc2334b938c56))) (q (q (w 0x5f426f403788ca 0x2e5e21a84da972b 0x2e66070838108d5 0x2b725cdc3990a35) (w 0x1bc0914add89d6 0xd941af8970973b 0x2e861bf8468973f 0xef25d1c2270375)) (q (w 0x2cac5964ba5873a 0x2e9e1708902965b 0x138a4ffc9ff0e11 0x19243844ba98852) (w 0x1cac34982989757 0x2ebe29785d6975b 0x11a25d8c67f03d1 0x25121f9c46707e6)))) (q (q (q (w 0x18ac2ef4bb38e86 0x14ac2eb4bb585be 0x2ee63578708976f 0x1c025ddc5250bad) (w 0x19c094493b9276 0x2efe2248354977b 0x175a2fbc5f709e5 0x15bc2814bc18c4e)) (q (w 0x2f1602884769787 0x229627988a50b41 0x117a5e3c16b09bd 0x2f261af83630186) (w 0xd961b283611475 0x22dc5a984fb0bad 0x28ee21283c0916f 0x11aa5a9c42d09b9))) (q (q (w 0x11342334bcb86fe 0x23a607d88e8979b 0x2e825e7c22b0af9 0x13ac2824bd1889a) (w 0x11942e4860e97a7 0xee21f6c3ed07e2 0xbf44c94bd580de 0x12c40b584dc9327)) (q (w 0x1226250848897af 0xa5a5ecc2630b4d 0x114446e4bdb85f6 0x2f7e06b812497bb) (w 0x11925f0c0d91541 0xdfc1db4be38972 0x2f9e1bf8b8097cb 0x49a5f4c44f08e9))))) (q (q (q (q (w 0x2e8c280412781aa 0x2fae2e68ba38a0a 0x2ef2066c0cd17a1 0x3e45ab4bd181f2) (w 0x2fb60be812496af 0x49a5f7c53913e1 0x11dc02a835d076a 0xaec2e8828b0bba)) (q (w 0x75a093c0fd057e 0x8fc2978ba7166a 0x20e416981270bba 0x24ec5cf4127898a) (w 0x14fc42287f1109e 0x1774404852f174e 0xd8409382bd0506 0x2fbc42082d301fa))) (q (q (w 0x2022093c4c51072 0xbec07a817117be 0x1c1c39f8a470f3e 0x213c40f85e31586) (w 0x21042ed86270c56 0x20f45a5885317de 0xaea093c2d3024e 0x12ac23243b58ba2)) (q (w 0x12c0268b5c9277 0x2d7629f85dc9587 0x72a5efc0770251 0x8940dd4bf18cf2) (w 0x2fd61b2884e97e7 0x5c008801b0da5 0xea459b4bf790c2 0xeaa59bc47908ea)))) (q (q (q (w 0xedc1e0840f009a 0xfa423e83c697f3 0x2ff601c81ba97f7 0x20ea5ffc2d111a5) (w 0x109c20a483b89d6 0x109e0b08750882b 0x1cba600c15f0ee5 0x1e3c00880170036)) (q (w 0x108c21680169807 0x22540088b1c980b 0x301e25b84a5163b 0x20ea3e3c7c70531) (w 0x12a4472483b8a52 0x2f6a604c5cd11cb 0x1e525edc1870316 0xb4c4be4c0b81ea))) (q (q (w 0x2a5a4bec0b70f2a 0x2546131834712a2 0x1f924becc0b12f9 0x240c3da4c0b91e6) (w 0xb2426287cd08e2 0x1b0a238c2c91442 0x303650c82a90152 0x1e52607c3350f29)) (q (w 0xaa405486c3020a 0x304650c82c90506 0x6143ef8c0f12be 0x13b41748a809827) (w 0x73c0e882130d86 0xa0c3ef81850356 0x18842598a6e8357 0x257c60984710fa2)))))) (q (q (q (q (q (w 0xb240c287df181e 0x84c199879492bf 0x2a44c286c294df 0xb244af89d71506) (w 0x1f424afc2c9124a 0x37c361447188e2 0x2a060548795020a 0x302e0c486271815)) (q (w 0x1fa46058a210fa9 0xa0c15482f112be 0x28b43ec4c0b8592 0xb242ed82c91816) (w 0x1ed450287e49817 0x14e42a2853f0faa 0x1f442ee87dd0f82 0x2a0415482f11816))) (q (q (w 0x257c3f482c90506 0x281418787bc940b 0xb241418051181a 0x1f443158a089503) (w 0x1b0c08587cd098a 0xaa415380a9036a 0xca418182131432 0x76454082b9065a)) (q (w 0xb2414187df030a 0x2cba504ca050f7a 0x1ed46088303065a 0x61450287bd1412) (w 0xc0e16482830fbe 0x29b43ef8185060d 0x1f92502c3030592 0x29fa4a8c53f12a2)))) (q (q (q (w 0x84c48b86c3044a 0x1e543a98333019e 0x1f7c0c2815902b6 0x7ac4a887b49413) (w 0x6ae0d781aa83d7 0x254602f8261161d 0xb24536818514dd 0x6d418189d70fbe)) (q (w 0xb241418a05054e 0xd1c5dc8abc830b 0x29be3ea82630ab6 0x29bc3f2862708e1) (w 0x28240f585d9030a 0x1ed4190895f0fd2 0x286415382bd0356 0x29b41418a050552))) (q (q (w 0x61618189d70592 0x6143de832f0f29 0x13d20c2c30313ae 0xc840ab41ab8ab6) (w 0x1c443a6861d0f2a 0x6340c485830a1a 0x2af2181c5e303d7 0x98c2ad8a971392)) (q (w 0x14c429287b50faa 0x11c418187d888e3 0x176c3de86270fca 0xb2414189f91522) (w 0x257c3f481850eea 0x7ac29f87e48607 0x178c0c287750506 0x17743ec895f0fd2))))) (q (q (q (q (w 0xb5431641eb8592 0x7ac322852b0bb6 0x257c0c287750606 0x11da0c2c2830592) (w 0x74c51541eb81fa 0xdfc27b87d485ab 0x11043e483c106de 0xd4a181c18d030e)) (q (w 0x17c090447182fe 0x257e1318a968f2b 0x1b0a4e4c5d10555 0x281600880170036) (w 0x254a504c4491741 0x62452a4a2b8b9a 0x124c45c4a55831a 0x1f542ad8abc9173))) (q (q (w 0x2af42ad87e494df 0x14ec2a08a818faa 0x6145ed87b8961f 0x14fc29c8a80965f) (w 0x2812540c8a30bba 0x1f7e3ef84b7094a 0x2cbc3de82cf1501 0x14fc1814a059232)) (q (w 0x1643a987e50872 0x2a5c0f2826104c6 0x1c1c33f81870312 0x6340c5872b0d32) (w 0x1ee45ed85e30d26 0xb443da8a05030a 0xf02181c2cf0f7a 0xfc4280475387e2)))) (q (q (q (w 0x295652a87d89503 0x1772597c30316b9 0x14bc52a43038606 0x1c3459787e50606) (w 0xb4c2ed4303940a 0x2cbe16885dc940b 0x15ea497c2f1125d 0x2aea5dcc3f90456)) (q (w 0xb3c5ac4abb8922 0x303618187e91817 0x1dd24afc95f0fc9 0x19fc48c89e7140a) (w 0x14fc3f28263152e 0x1ef45ff87b50bae 0x2ffe0c287b9181a 0x279c14d897d0ee9))) (q (q (w 0x6143dc81870316 0x279e26287d092fb 0x2ffc18187e90c42 0x30361698b4a97ff) (w 0x1fa4607c6210bad 0x2dc4fe4c118606 0x279e60889e693fb 0x279a46dc8db0cfd)) (q (w 0x2dc46d4c118a72 0x6243f28843138e 0x1ee43ea81870316 0x1f44310853f030a) (w 0xc0c3f48c11098a 0x236e4f38bff0f92 0x1ef24f3c54513cd 0x1ed446d8bff9816))))))))) (q (q (q (q (q (q (q (q (w 0xc0e18187e913ce 0x236e1f483e10b51 0x11722bdc2210af5 0x251c27249e79236) (w 0x14fc2eb49478b6e 0xbec2498bb29823 0x25f43f487d10c92 0x1ee4608861f0c4e)) (q (w 0xd543614bb3830a 0x122c550803701a2 0x2f6c3248743128a 0x112430f87e905f6) (w 0xc0c3e68bb30f92 0x1b0e60881850f72 0xb3c3618b450f79 0x1b0e29f86c30f7a))) (q (q (w 0x1f7a5a2c0b708d1 0xa6c05b8467164a 0x1f3422481870316 0x62e0c287b90606) (w 0x1b0c3f2826317fd 0xef41ce8a548fbf 0x1fa4537853906fe 0x2a5c0f280590fbe)) (q (w 0x1b0c3f281870312 0x1a4c49883030f9a 0x62c34c870712e6 0x1f7e59787b48317) (w 0xdbc5f14a558316 0x228c58784f70fd2 0x1f642c1850d0e1a 0x295429d85310faa)))) (q (q (q (w 0x61c0c4818b0f6a 0x112436187e5031a 0x257a0c5c3030f9a 0xc0e34c89730d86) (w 0x25223e6c4930c8d 0x1f7a3eac55b05f6 0xc0c3da85450606 0x1f7e16e89028607)) (q (w 0x2c4a4a4c3030f7a 0x30c23083770d22 0x15842ee82df0eea 0x178c24985fb0ab6) (w 0x188c31587e90fa2 0x1f943ee87c10002 0x1ee40c587c90d86 0x1d0c34d8929030a))) (q (q (w 0x175c18187bd0c92 0x1f642cf850c8003 0x78429c852f157a 0x1f940c681870312) (w 0x25cc34989310d86 0x25243da86990e0e 0x25f43e440018002 0x2f72000c0010316)) (q (w 0x10dc55a418581e2 0x49e093877e830f 0x2a0a0c4c3f9179d 0x2f24093418b8592) (w 0xc0e1f783ec831b 0x2b821f6c54917f5 0x152432f459f892e 0x1a460ad89508cbf))))) (q (q (q (q (w 0x2282361c2c914cd 0xb245994775892e 0x123424883c68eff 0x1ee627489708f6b) (w 0x7923dec1a70535 0x1aca3e0c1c700b6 0xb442ec46b38002 0x1f4648d829e8f93)) (q (w 0x184424582f108ba 0x15043e447d98c1e 0xa6c5d584f68f93 0x1f9629d81f08fbb) (w 0x7223f4c88515dd 0x26ac22d48a1807e 0x246e45488d5092e 0x1d7a035c0db00d5))) (q (q (w 0x56c58b49499146 0x1826028860892a3 0x126024804d08f1 0xe524afc39d1435) (w 0x132c48249718d82 0xd0a4bec0010992 0x229a52ac7430d5e 0x10a400848a784fe)) (q (w 0x187c2eb4a678866 0x1636000858c94df 0x1b6a3edc0010fb5 0x431746db8002) (w 0x18ce00086328c5f 0x18f24acc00112b1 0x434b463d8002 0x18ee000863a8d2f)))) (q (q (q (w 0x1a3a346c0010d19 0x4345468f8002 0x195e00086568d17 0x2b4a100c0010401) (w 0x40044a838002 0x241600089048013 0xdd254bc001160d 0x41f543758002)) (q (w 0x600087c687d7 0x2b723e3c53b165d 0x18ec3464abd8a4e 0x2b6412e890495a7) (w 0x2b761698a2c84bb 0x13ac0e885290a39 0xe7415b852095c3 0x67c3fb4aef95e6))) (q (q (w 0x2bbc5164b0790d2 0x87c2d94aef8a5e 0x18bc3264b0f844e 0x6a431d86748c9b) (w 0x1a2c33c81c88353 0x4400b87328ceb 0xf1a58bc87b0036 0x40c23a4b338c7a)) (q (w 0x67c14d4bab88a2 0x8ac114814a9767 0x196437384989793 0xa6401381a8979f) (w 0xfc426e41a9852e 0x3742354bdb87ee 0xb41dc40dd8702 0x1eba5eec38108d6)))))) (q (q (q (q (q (w 0x14bc2ef4be3865e 0x2ffe259861697f7 0x304e2a885570c21 0x22ba60ac19f03d1) (w 0x306645d8c178bc6 0x15542a8837f0a01 0x30762c187449837 0x140260fc1090f5d)) (q (w 0x70415c4c218a6e 0x28844424c238506 0x2bf4289435186a2 0x309e2b18904984b) (w 0x177a614c2cf0bb5 0xd441678c2b8a72 0x75c15c4351910a 0x30be05c8374985b))) (q (q (w 0xa7a618c0fd0251 0x188c6094c33833e 0x156c5a38894986b 0x30de1788c351132) (w 0x2de615c8b790575 0x13d461b829704fa 0x83c33f89191146 0xb3c274850917c6)) (q (w 0x30de1a88801033e 0x7840e08c1f057d 0x2f8c124819f186e 0xf64586880106a2) (w 0x307e16783cf07aa 0x22624ffc9ff09e9 0x18a431188951466 0x2062611cc230bb6)))) (q (q (q (w 0x2f8c1248c23183e 0x30b21a8c2cf06a2 0x2c5a5f1c18b0506 0xf541e7862b098a) (w 0xf562ed83cf87b2 0xd421ecc3151869 0xb2c1a8c2cf07aa 0x1b7a165c3511206)) (q (w 0xb2c44683518a5e 0x14bc5b3887b0c56 0xb2c44685550aa6 0xf5631e89708597) (w 0x168a4b8c89d1131 0x15544264c1f8ab6 0x2ff4280484d8aa6 0x15441048bfd8a06))) (q (q (w 0x14451a4c238aaa 0x14b42998278946b 0x14ce165820f0412 0x21ec313843b0b61) (w 0x15542a8855316ce 0x83c104827704f2 0x3241b442778596 0x30b60bc812301aa)) (q (w 0x11d213bc53304ed 0x14cc4264935926a 0xbec4b8427784ee 0x14ce2a8855705e2) (w 0x213617982f90d1d 0xcda46cc8d90685 0x1cc1df433781ea 0x9fc14086da92e3))))) (q (q (q (q (w 0xa5c57881e1186b 0x1aa42b389190d02 0x67c1a489910d4e 0x22140af85e305f6) (w 0x187c611887b1132 0x92442485470c4e 0x200413b888d105e 0x83c165820904f2)) (q (w 0x124c4d442779032 0x1e3c13b85d6986f 0x2cbc2ee82d30592 0x21c082805684ef) (w 0x1934030405780ca 0x30e60af83468c9b 0x30ee2f2848f0bf5 0x82413c859d1485))) (q (q (w 0x151413b82cb041e 0x1b6c0f0420984ee 0x9e602a8bc484ef 0xd22165c5871209) (w 0x15442814bc5852a 0x1c2c5384c3d8aaa 0x183a61fc9810e17 0x131443d4c418966)) (q (w 0xc42621c5d70c42 0xb641508801187a 0x27c43c7862110f6 0x310c43784490ba6) (w 0x175c2ee85550aae 0x249c1c08b448543 0xb4445988010d46 0x225460d8921110a)))) (q (q (q (w 0x27c43c7815f0c3e 0x155c621886f0892 0x14cc3d785dd0aaa 0xa8440c89e9105e) (w 0xa862eb862110f6 0x2c442e5855d1385 0x1a34347848b0982 0xbcc17c81c50c2a)) (q (w 0x22144938c3f05e2 0x200461180c304c6 0x218416482d11032 0x1e3c0af85dd0542) (w 0x2d9c446858313e2 0x188430f887b112a 0x15442a385530aae 0x20bc2eb88490aaa))) (q (q (w 0x4244f942a193d2 0x1ebc262886f0a67 0x191440c8c3710c2 0x27c43c7882f1132) (w 0x308a2a3c9e90542 0x154e442864505a2 0x20022aac2631839 0x206417d883705a2)) (q (w 0x17744f4882f0c8a 0x189c44a82a11132 0x154c2eb854710f6 0x151e29782a18bba) (w 0x2cc22a9ca430541 0x1cf439f89310e0a 0x2182351c4e90e6e 0x17ec245849317c2))))))) (q (q (q (q (q (q (w 0x21bc2a288010d46 0x156c2f182a1079e 0x223431488950b06 0x21861908c169093) (w 0x1db40bf88bb06a6 0xbc45c588510e02 0x1a8c40c8a47033e 0xf3c2a288010622)) (q (w 0x156c2c188490f1e 0x176c31488950bc6 0xa841048547111a 0x8261ec889909de) (w 0x21ea1e7c5451001 0x2182104c2091422 0x306438043d99176 0x14e444245db9716))) (q (q (w 0x82615082090edb 0x11d423c80551461 0xcec4574055926a 0x1c743a68a470b46) (w 0x1c3449887111152 0xcee2f185830ab6 0xa82424c0d908d1 0x42449a43cf879e)) (q (w 0x20643d78c3f0382 0x214623688850622 0x11d2430cbe31031 0x3dc560886f9462) (w 0x160c428878f0f5e 0x98c0ec87e30a2e 0x154c104882f079e 0xa84297888d0a72)))) (q (q (q (w 0x157c2ae89048a2f 0x15442ab8c408f5f 0x2d2c43d455190f6 0xc8443045578a2e) (w 0x155c44c8c1d1016 0x98c0ec820f111a 0xf3c104882f0aa6 0x155e5678348841f)) (q (w 0x291a3f1c33b1561 0x160c60e86a3067a 0x98c2a3888d041e 0x156c1e78209105e) (w 0x22642f18553110a 0x14e428b887b1696 0x67c14b42098542 0xf3e1678208841f))) (q (q (w 0x30ba28bc2d10411 0x206449387c30186 0x168c023855d0592 0x13a42c18ab10a1a) (w 0x24c4391852f111a 0xd2435286a70d56 0x304c178878f02be 0x98c15082090baa)) (q (w 0xf3c41785171002 0x8242ea85510aa6 0x151e150876d0542 0x8245c882c91031) (w 0x22641e7882f0aa6 0xf3e28b88010a8e 0x145e60b88eb0685 0xb4c15083cf0ed9))))) (q (q (q (q (w 0x67c0d542098412 0x70453841ab89d2 0xf3e13f82968543 0x14422a3c2810011) (w 0x3fc05a45518db6 0x13da05ac44d0516 0xf1a27bc1a106e6 0xc8c2f445538996)) (q (w 0x10042c485a68edb 0x200621b84dc8f1f 0x17962f2847d0bf5 0x202e07380e90c79) (w 0x17f240cc05d0d2d 0x20be48285e705ee 0x214617e825f0685 0x1ba634386e90935))) (q (q (w 0xc8c346486187ca 0x2904457487b864a 0x2236220891a910b 0x144a39cc0e10e71) (w 0x16e428645138382 0x8cc11b850c912b 0x226613e8b00846f 0x4724f4c0c50d2d)) (q (w 0x79a508c05b01d2 0x290e1ca8041008e 0x11ba580c63b10f5 0x2cc6405863d0722) (w 0x10861b8842108b5 0x1e62240c4810e55 0x159c2fe4b4582d6 0x7a411681ca97c3)))) (q (q (q (w 0x17c0f44be383ca 0x306e02381e49827 0x1aca2f3c5e70bf9 0x60c3d346b386be) (w 0x1b6c4e34c2382d2 0x30f659f882c985f 0x154a620c5490a9e 0x69414f45538992)) (q (w 0xbf45f04c4385f2 0x14b421a83b697c3 0x32c03386f0988b 0x312617a85e6988f) (w 0x147a5f8cbf10d15 0x6441094c4b83aa 0xaec15e8329065a 0x9c0f443298412))) (q (q (w 0xb1c3c940218042 0xcb633b8be2804f 0xffe1ff84070b41 0xa7a203c24d0d15) (w 0x15aa626c19905f2 0x67c3af829f0436 0x313e19783568ad7 0x1a2a628c2cd0249)) (q (w 0x26f212dc25b049e 0x101a629c497091e 0x12cc43a425984b2 0xbe41798276880f) (w 0x8b432681e484ef 0x49c34b868b04b2 0xf3e17b83ce84b3 0x49c36d825903c1)))))) (q (q (q (q (q (w 0x19362de85fa84b3 0x79260dc0411835 0x306c2378043007a 0x236e46d86e88087) (w 0x236a019c03317e5 0x1caa46dc78f08fa 0x64415c4bf38522 0x9fc12c4c1b8326)) (q (w 0xf1423e849a84b3 0x3156291850088fb 0x31522bbc5770375 0x8241094c5589d6) (w 0xcae104832a8427 0x1cea4b1c20912c5 0x8244cc473b8412 0xc2e104830a9333))) (q (q (w 0x2572183c209060d 0x824182495d8412 0xc4e1048312860b 0x28f24c6c2091319) (w 0x82448b4a3d8412 0x1c0e1048702922f 0x260a008c2090021 0x82448549838412)) (q (w 0x9c610482709217 0x6a00bc209002d 0x82459c401b8412 0x2c0e1048b029673) (w 0x2df20b9c20902e5 0x8246024b7d8412 0x8261048a66980b 0x16a2533c0110e69)))) (q (q (q (w 0x8cc5f84c5784c6 0x316600d86f097e3 0x10b42118c050022 0x6c00b872c98b7) (w 0x5c5334c5d8022 0x1c8c2d14a678036 0x4400d86ca98bf 0x318e1f8860e98c3)) (q (w 0x31963b980c30f35 0x11ba302c2fb0c09 0x16f414b4c678082 0x14a62948bd298d3) (w 0x2f4e008801718b1 0x316617982f90d19 0x31ae3c380c31021 0xaaa634cc690bfd))) (q (q (w 0x206a636c193031e 0x1e22637c7910186 0x5e43a84c718186 0x156c27c4c7382ca) (w 0x64450582bc89f3 0x32406a87329417 0x25be0bd896e98eb 0x31de19a83330425)) (q (w 0x31e606780df0e5d 0x2cca630c01718c1 0x161c2d34c7b86e6 0x3fc082873298fb) (w 0x2ec060863c98ff 0x320e2c5861c9903 0x321641d8a2915c1 0x269663b89a50425))))) (q (q (q (q (w 0x168a643cad10685 0x3145694c898b16 0x5c40924ad3817a 0x28a428e4c8b81ea) (w 0x323e07a879a991b 0xa0c4e683290e05 0x1f2631387c88653 0x1772648c54503e1)) (q (w 0x230c52345318a62 0x164e2c9851c9187 0x2ada649c43b09c9 0x5943d4406380c6) (w 0x325660c8736956f 0x322264bc6af0e51 0x4b40534ad195a2 0x326610b85a2814f))) (q (q (w 0x18a2e2c5c50bd1 0x1584613406384de 0x309e067873284df 0x6a64dc0ed0e69) (w 0x47a64ec4a10962 0x5ac3cd49d593aa 0x2f1e2598bc6993f 0x32862b8837b0a0d)) (q (w 0x328e24f84af14cd 0x4643c325190d 0x192414f8c43034e 0x24e435387490dc2) (w 0x94c6444ca588be 0xf0420583aa994f 0x2fcc36b4ca9877a 0x2d825f9c45f123e)))) (q (q (q (w 0x289c1b44b6182c2 0x3fc08286f09957 0x125c2478904995b 0x32c629d85dc995f) (w 0x32ce0ae841d09ad 0xb022abc2670aad 0x2b3c1a24cb5866a 0xd061908340996f)) (q (w 0x7c60c7819103e1 0x2cce1c8838f1665 0x2b846428245057d 0x10742d34cb983a2) (w 0x31ea65ec71d1977 0x2fcc6524c7b86e2 0xa0463d85c10b7a 0x1b94633811c97e7))) (q (q (w 0x1172633c0e90cc6 0x235463dc45f10c2 0xa242c98212994b 0x164e63b82c10b9e) (w 0x276c33188611629 0xb4429848618236 0x63436c83648a63 0x2acc0ac8b48962b)) (q (w 0x122c257849f13b6 0xd5c11d890a997f 0x2386470845c9217 0x1df2485c90b1479) (w 0x231a660cc0b140a 0x33066608cc3898a 0x1e524d3c15d134d 0x170448f4cc582ba)))))))) (q (q (q (q (q (q (q (w 0x7a433c825a998f 0x2bdc08e4be397c6 0x1924383875e95ef 0x175a664c6e10dba) (w 0x33364148ccb8a72 0x10b441f85eb1565 0x13bc65f84db0846 0x1b6a65fc4410186)) (q (w 0x1cac2af8a7104fe 0x13a436b8cc91262 0xa7c497875e999f 0x32fc4058552925f) (w 0x14fc48f837106e6 0x2ebc41585d709d2 0x207c3f78441033e 0x231c5498cc10186))) (q (q (w 0x333460584c5104e 0x231e60584c5118e 0x302c4638ae9100d 0x302c41648c79986) (w 0x5dc26f48c7918e 0x33060988212997f 0x1ef606289e70f79 0x313a4f3c24702a9)) (q (w 0x331c3de4c4f82de 0x14123dec0c506e6 0x14122bbc5010aee 0x14a20dcc3830372) (w 0x1d7a294c3830362 0x2354451845d1546 0x8f416a475f9232 0x330e646851e9547)))) (q (q (q (w 0x330616081d31981 0xac445689e70425 0xd40df48ad8512 0x33361978c1a93cf) (w 0x25aa4e2c9c5053d 0xe6458b496b86f6 0x330663b8cc099a3 0x2e6a669c61f175d)) (q (w 0x1c642b54b9b8b22 0xa0432487071662 0x117447086e10dba 0x13a448f837106e6) (w 0x15ae0618441033e 0x2e2a537c53f14dd 0x1f6434c85590e0e 0x11f23ecc19f053e))) (q (q (w 0xa042b58b310dda 0xdcc5d686e30e0e 0x1784349869906be 0x13a43ec829f123e) (w 0xbc42f98441033e 0x2a5c4ff447d8186 0xbcc140863b0db6 0x192414f8c4d139e)) (q (w 0x185c2ac8b8b0e12 0xdcc2f9856b0916 0x1b9402184e9123e 0x231c3af867f033e) (w 0x87c281456b8882 0x9fc2a846ed97fa 0x31dc0aa45518502 0x335e62687da99ab))))) (q (q (q (q (w 0x333a5b5c52316d5 0x23842c185bd0502 0x21e443b819f0f7a 0x131443e8875107a) (w 0x1e423dec44108ba 0x28146354ccf940a 0x2ebc3de8cd9898a 0x168a3deca6f0916)) (q (w 0x160c3af8cdb8e3e 0x131443e887704c6 0x231c22086170ab2 0x21e413188da99bb) (w 0x63422e84c510fa 0x1a6434d87231252 0x67c66e82f1053e 0x63646385f30882))) (q (q (w 0x2ebc0c684c510e9 0x63666c87bd14de 0x107a3dec16b09c9 0x17c2c4867b0d7a) (w 0x168c0e5845d07c2 0x322462b89c703d2 0x19fc38f8c671992 0x110430b875f0ab2)) (q (w 0x19ee0cf88c704c6 0x1c8c49488db08b9 0xbc414f86990d36 0x98c2f984410cf6) (w 0x15aa33dc19f118e 0x213c4478ccf08fa 0x211433d447d9126 0x156466d456b9116)))) (q (q (q (w 0x2cca33dc6170ebe 0xa0455884c915be 0x1a645d689310e0e 0x1f6414f85e10d26) (w 0xdcc1b8867b05e2 0x13a42c1891f06be 0x231c131819f0882 0x1af65ca878a8cf7)) (q (w 0x133c23e867b0ad6 0x2f1c3d4447d8966 0x29bc5d7847d0ad7 0x12cc35e447d831a) (w 0x1af651c8b8a8cf7 0x21ec2f0827f0b89 0x15642af860f0db6 0x71c31d86bd0a92))) (q (q (w 0x98c2748583187e 0x15ac093819f199e 0x11042598baf0cf6 0x2f406288c714de) (w 0x6360c6847d0186 0x13143fc8bc70f31 0x31dc39d418d831a 0x11f463b88ac88fb)) (q (w 0x324396447d9982 0xb4c092872517a2 0x1eac0b280f50ad7 0x3d409445c58f16) (w 0x56c57c467b85a6 0x319c5f9473b80be 0x110422e88e111aa 0xf123afc4c90996)))))) (q (q (q (q (q (w 0x236c374871f1146 0x17cc26584c90ebe 0x98c43c883d118e 0xf1643e819f118e) (w 0x962374c63b18b1 0x19f4349829b0502 0x22ec3b6897c84b3 0x71c0e2855f04b2)) (q (w 0x30fc35e837306e2 0x21dc2748583123e 0x67c1e2878715ba 0x21d441e887904c6) (w 0x231c22084c510fa 0x9660c68a6f0c42 0x5941e2c2d3150d 0x10a3ecc7b10ebf))) (q (q (w 0xf12021c67f0dca 0x131463587a7125a 0x63412c80b70c42 0x1fe423688aa84b3) (w 0x6343108259078b 0xd1c5718b00831b 0x96633586af04c6 0x11f2456cccb0319)) (q (w 0x178414d819713b2 0x77a23ec4eb0b7a 0x31640e0863b033a 0x18742c0858b0a3a) (w 0x394073811508fa 0x77e27582f104c6 0xf543368281014d 0x4741ca805d0d76)))) (q (q (q (w 0xbcc28481df08de 0xd1c32486850cd6 0x197a053c2630d5e 0x160c5ec85a307c6) (w 0x1c8c63380a710ee 0x1b7446a86e31176 0x31ec0b386e10dae 0x13bc2f9844105f2)) (q (w 0x98c43c87d3107a 0x231c34887650f4e 0xd0c65286a6814f 0x20f42f98441014e) (w 0x29e463826310f2 0x1b8407480e704b1 0xbe419e8c7b10c2 0x77e46385f30882))) (q (q (w 0x23543248c6719ad 0xc940ef8c7b0dc2 0x11045f78787014e 0x231c43c883d0be6) (w 0x1fe426584c90a72 0x29e31084c510fa 0x29c2628bef18d5 0x29bc0c688ad0c42)) (q (w 0x63602d811e814f 0x77e4088bc70f35 0x9665a48ca309bd 0x77e05384c503bd) (w 0x5b6039816d0cf5 0x77c31084c51021 0x9fc48240a7814e 0x183c1f8883e83bf))))) (q (q (q (q (w 0xfc60e98cb487c7 0x2ff223ec4c918f5 0x94c62c466d842a 0xb2e2c282ca90c3) (w 0x12ec218808307f5 0x9da2bac57506f6 0x3544e84277852a 0x22b646c829e852b)) (q (w 0xbbc059848708a9 0x3282059c28912ea 0x189c5c642ef8a6e 0x14b62968b9a890f) (w 0xfaa470c36312b1 0xd841ea42198432 0xfae0c98a0a87ab 0x9ba4acc35f12c9))) (q (q (w 0x15243d7426f8a92 0xd861b08b328f5f 0x1c0a165c54b0595 0x2a5446d470398da) (w 0x86010827691b7 0x2eba031c16700c5 0x14bc18642778c42 0xaf40ea8c2692cb)) (q (w 0xc6c50c82a918fe 0xa0c4b286210f4e 0x259605384c50592 0x7824bacb4b10ed) (w 0xaf40cb81c10e16 0x261418d8c7f135a 0x21d413185830506 0x2d6c5a5887d0f4e)))) (q (q (q (w 0xb2426289750592 0x31dc4eb470b918e 0xb244c289b318fe 0x185a463c7a70fa6) (w 0xc6c25989ad09fa 0x1c2c4638621061a 0x29c4b284c50592 0xb245a583c489fb)) (q (w 0x256a053c0a709fa 0x2a4c05343c58d0a 0x13f60b287b0814f 0x3d45e88c750249) (w 0xd6a30bc7a7125a 0x14422bdc6110af6 0x21ec1a3436186c2 0x31dc53289a48c23))) (q (q (w 0x231e0ce829a8e17 0x259602f815b13a9 0x25d61c185390779 0x22ba214c42909c1) (w 0x94c34744e1912a 0x108c26e489584be 0x249663c8924934b 0x326a4e8c2451909)) (q (w 0xc2c30a49d581e6 0x18c60cf86308617 0x67c48c88a3125d 0x39c57a829a925f) (w 0x69c0004a0b8502 0x2522000cc43053e 0x9dc43e41a79232 0x1a9c2ae81a69293))))))) (q (q (q (q (q (q (w 0x13242658347078e 0x20f431d863d10f6 0x249c17c826310f2 0x2be402d805d04ee) (w 0x28e6131819f1416 0x336a532c27710e9 0x18e43a44a87834e 0x187409684470502)) (q (w 0xf1c2f0866f0c7a 0x2a1c2ac855d0c2a 0xe5422389f6825b 0x1ebc35b863b034e) (w 0xcf4096858b18b2 0x4b613182f105e6 0xc9430d87af150d 0x4b219ec2630646))) (q (q (w 0x4b602d811500ba 0xa6c3d785bd1905 0x19f448c81a71176 0xbcc09681e90cfe) (w 0x1324265833d115a 0x216443c883d0972 0x98c28480a704ee 0x2162096ca39033e)) (q (w 0x4b4532433d84ee 0x303c43a412d9292 0x111e60787f8872b 0x111c0968c0f1021) (w 0x4b62978cd3098a 0x80433b803f0395 0x13146078786807f 0xbe4119803e8397)))) (q (q (q (w 0x17ac41f403f85e6 0x4b429781ca888f 0x182c01a8b42825b 0x175c2808577044e) (w 0xcf40e5c37f12a6 0x131430dc52509d6 0x2442096c12d014e 0x15a31cc0d1089a)) (q (w 0x2eba02bc1d50742 0x4b42f984c51192 0xb3c3118bfa825b 0x19de01a846a8cdf) (w 0xd1a332c3890cca 0x20fe43d834510c2 0x218603f80e10295 0x4cc0a682090135))) (q (q (w 0x8260468154829b 0x21ea096c5310259 0x274457048ad84be 0x1fc0b5814c9293) (w 0x274662c8000829b 0x22b61a288ad0691 0x31621f5cccd07d5 0x20fe41f88ad03f6)) (q (w 0x9fc14c49f78c76 0x51e06881469473 0xd22532cc8d1429 0x2b8617c829f042e) (w 0x2fc08b805b13ed 0x4444fb4af58172 0x44605c80bf01d2 0x242a4fbc87b1871))))) (q (q (q (q (w 0x18cc1964b018306 0x636074818c865b 0x2c02319c1770f35 0x210a312c3150c4a) (w 0x7a2580c6211776 0xec1ea4b33978a 0x10fc1c0846f0e66 0x132c488863908d6)) (q (w 0x2e458084b90a12 0xf5637180b7017e 0x14940f4819f10e9 0x186c60a83949687) (w 0x1aa434083959686 0x4b405381130222 0x1fe41318879107a 0x19f457a83948223))) (q (q (w 0x98c08883d50d4a 0x21e443e88270ff2 0x2dc0538b01107a 0x4466698531025a) (w 0x113422583db06d1 0xe641d0838106f2 0x14bc1df83c108ce 0x295c0c8836a8227)) (q (w 0xebc2e6844d0a3e 0x44c233846b0062 0x131408841138a5e 0x29c19e41118cde) (w 0x12cc312433d898a 0x446088833c872b 0x299a19eccd31601 0x112c1bc8b67081a)))) (q (q (q (w 0x11ac29781130b9a 0x12e419e88111222 0xcf605b80a7101a 0x11341d68c4b06d5) (w 0x119c08983810b9a 0x4b21bcc52f08d6 0x2a5a088c111067a 0xcf61a483450646)) (q (w 0x2cca1eac2330dd1 0x31a30dc6af0d0a 0x31e093862f0cb6 0xde2312c2810c75) (w 0x29c3c187770972 0x4b6088812d016e 0xde613182670ead 0xa7a04dc0870135))) (q (q (w 0x2602317c7c313fa 0x83a32dc20f1132 0x112c232466f91b2 0x19ac4d346e98946) (w 0x23664e281209133 0xefa488c36f1315 0x172449d49a7884a 0x22de25588b6938b)) (q (w 0x2e1430984fb1389 0xf6c1b544fb8956 0x13ee27d8c0e938b 0x99452bc05f1761) (w 0xd1a57ac92f033e 0x11345af4b018496 0x2cce06e84670246 0x11ac07980ed06cd)))))) (q (q (q (q (q (w 0x2c0206ec0dd1666 0x2dc14f40ed864a 0x2c0658c87ba81e7 0x1a0a58cc05d1015) (w 0x754290468380ba 0xb1e16387029667 0x14f629e837f0775 0xeda5a1c01106d5)) (q (w 0xb02026c3c1009a 0x10bc0084b8d820a 0x2fc31d4b9b884a 0x2f160c088009763) (w 0x283607483911419 0xab25f9c2651825 0x2e3230ac6151406 0xfd430a4a0383aa))) (q (q (w 0x11ac2e485d1113a 0x12e4071831b1556 0x1f0e3e188e68c2b 0x22761648a210621) (w 0x2b7c383873f167d 0x239e2a78549033e 0x5c008801b0d91 0x2e3661e88169557)) (q (w 0x1ffa1dac3b508e9 0x224c54a82630a8a 0xb4c07e83b497f7 0x222c507850e9827) (w 0x11e41c689f10a2a 0x3f42a6854b0a9e 0x24d460983210382 0x1872287c0fd05a6)))) (q (q (q (w 0x4243d6451591d6 0x283e43688bf11d7 0x222a398c5910e61 0x23ac23c4c138a16) (w 0x152c1ce8c1291d7 0x1cdc498838d0a9a 0x153c2a485fb1827 0x315e0c18b92987b)) (q (w 0xbc450c82fb102d 0x319c6098ac698cf 0x30f42458c57105a 0x18ac6144ac7912e) (w 0x2b1e56388ea987b 0xb241678c131719 0x42c3048479126a 0x153c2a48ac70d92))) (q (q (w 0x182643688971756 0x12be24f84af1555 0x17242278c631555 0x2aac1d884729557) (w 0x12bc31084db0bae 0x12be4368a0f0c12 0xc843d681090575 0x18262a5854f0c3a)) (q (w 0x1e3444e8a930ffd 0xb3c54d489d90f2 0x9c41d88ab4941f 0x9e42ee84770d92) (w 0xafc2e8828b0512 0x424167832f141e 0x57c3d6876b105a 0x9c63f0815902ba))))) (q (q (q (q (w 0x124c2e8803710bd 0x1d342fd86090916 0x152438687111152 0x225c304c8cd0a9e) (w 0x182254dc54b16b2 0x24045fd46098a96 0x2d6c44985dd1562 0x2a6c4168609112e)) (q (w 0x222c1c68a211106 0x24cc56f4609873a 0x24ce2a5819f119a 0x278254dc2630b1d) (w 0x2644130876b00da 0x175c449861f112e 0x220c29c83831536 0xb3c3ff882d1266))) (q (q (w 0x153c2a4860905a2 0xe34138854d0a96 0x1b22138c39d1116 0x9c61cf82711756) (w 0x23aa2a5c0c30235 0x21e444e881704e2 0x21b4287878d095e 0x12be297851a84e3)) (q (w 0x31a287c559167d 0x31e093869718a6 0x153643f86271135 0x140a24ec49d09b9) (w 0x784286819709ce 0x15a22a7c9730e22 0x59433d460987ce 0x332c1f1478d80ee)))) (q (q (q (w 0xadc28e43e3886a 0x136c2f583e2913b 0x6542e943e3893e 0x56c3a8449f8326) (w 0x2034053880e8bd7 0x24ce4518ae691d7 0x2786281822517f9 0xdaa484c9091765)) (q (w 0x2cd45d58aab9656 0x2b1e2118397164a 0x31741b38b031889 0x5c00d8011163a) (w 0x2c340538bf695bf 0x2d662e6847295cf 0x29343074b5b8a0a 0x42c08183668c1f))) (q (q (w 0xbf417a897c971b 0x2a5654a889297ef 0x46c090803d1505 0x149428d4bfb967a) (w 0x1cc3ac4c1389d6 0xf401288e0988b 0x46c090846108ba 0x1060208510807b)) (q (w 0x946128825315b1 0x11ca470c5d108e5 0x15b256cc36906d6 0x288a2b6c68f0e32) (w 0x189c5744a238836 0x1f2c4fa832898a7 0x243e147890f05a6 0x27c2631c5250a09)))))))))) (q (q (q (q (q (q (w 0x215a633c59d0e8e 0x303442c84c500aa 0x2b7416987cb10ca 0x281202ac7a30f1a) (w 0x319c19c87cb8c5a 0x12c3694c758be6 0xcc41458725057e 0xb4c507816f065e)) (q (w 0x28d4369416f8f46 0xb415d82bf0516 0x322c46581710642 0x21741698c750a2e) (w 0x1e343fa826315ba 0xbec63388630f46 0x203402a816f1046 0x98c28b4055921e))) (q (q (w 0x1564fa805482df 0x2cba198c0a90219 0x18a461445418a82 0x232e0ad86ee8f1b) (w 0x65c2de850f0a0d 0x143e17d829f0532 0xe740c881950a3d 0x189c5db490f8f9e)) (q (w 0x306c19b893c93eb 0x1ddc108820b05a6 0xcde2928a648423 0x11922b7c56f16d5) (w 0xfa45e74a65895a 0x133636284cc965f 0x2412362c4b116a5 0x2f44f44b53880a)))) (q (q (q (w 0x63c29b895293d3 0xb7c5a34b6b832a 0x2ede07a87a0968f 0x3c00c832f0f41) (w 0x2edc15f4c67802a 0x3c00c82cd18ce 0x8443bb8191002a 0xbc417d8b00859b)) (q (w 0x6540c789a28eef 0x1e5a4d1c5030afa 0xc840c8819315f6 0x2ede08487a09603) (w 0x6540c782051345 0x1c3e38787ba9347 0x1f843e28b050725 0x143447e850a8727))) (q (q (w 0x268e29c89a291fb 0x7d40f8807504f5 0x7d62dc885483e3 0x6440c7820503e1) (w 0x98c57c41f18416 0x4b4487420582be 0x2edc1f5427b8a5e 0x3c00c82cf127a)) (q (w 0x1eea1f5c10f002a 0x63c17882fb13a6 0x151416881f090ab 0x1f1442a89610f6e) (w 0x1b343f586eb0fc2 0x3c00c859d1346 0x1d400e41f1802a 0x64124826703e6))))) (q (q (q (q (w 0x6440c78015001e 0x1bac0af81f083e7 0x54007801907d6 0x1edc2a281f283e3) (w 0x191413d41f384c6 0xe4a13dc10f0a5e 0x142c286841b008e 0x160c2dc84c50b4e)) (q (w 0x1cb426084c7115e 0x22ec49881f104f6 0x30e435587230d4a 0x3c00c86eb03e6) (w 0x1f3a0f8c3eb002a 0xb340f88b01098a 0x268c3118cca83e3 0x18ac16e88d283e7))) (q (q (w 0x1c041ec8c1a84f7 0x1fac13d86cb0356 0x177c297872d1696 0x7c43e9862b059e) (w 0xe4e00a800f0032 0x1f4c1c98a910f75 0x3c00c86cd03e2 0x7ce2ce81f3002a)) (q (w 0x6540c8859d1985 0x168a0cac52f0416 0x156c2c185e31186 0x98c64887b68727) (w 0xb243bb83930492 0x7cc3758191031e 0x3c00c81950e5a 0x17a21ecc7eb002a)))) (q (q (q (w 0x306c33a88bb0642 0x97c023873705a2 0xe4c4668a47045a 0xcec2c185e311e6) (w 0xbec0ca872d0fc2 0x7cc3758b910f6e 0x1cd400a800f0032 0x3c00c87eb07b2)) (q (w 0xbec3874195802a 0x7ce0c7819305e2 0x16740ca89a30fad 0x4f609e84de832b) (w 0x1f4c3108bc70f2d 0xd220cac19503e2 0x1e520f8c26702b6 0x424385422d82b6))) (q (q (w 0xfae07b847887b3 0x1e82387c5610bf5 0x2b623bbc36915ae 0x30431d4795832a) (w 0x90c2cc47c58176 0x20623f0c51f0a36 0xa0413f825b00b6 0x67c5d9898103ca)) (q (w 0x26f435888fc83cb 0xbc462787a084b7 0x18ac29c86cd106e 0x28843f44819976a) (w 0xf5c40c86eb1722 0x20660ca83cb07a2 0x1fa442ac53912b9 0x206416f86eb1722)))))) (q (q (w 0xd9c1eb836d0b3a 0x17cc0ca83cb07a2 0xdb42ce88549033 0x230e0ca83cb06ce) (w 0x2fcc27284370039 0x332422e867f0916 0x1b4c22080c3034e 0x2acc0c1862b14ca)) (q (w 0x1b342ad819f1722 0x17cc40c872f1186 0x1e54586836b06ce 0x6541eb83cb07a2) (w 0x1bc449d8ae69033 0x1e541b583671032 0x6541eb83cb07a2 0x1033)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,51177428023221085793878941840464576518),(4,3173137230899041058820),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,402911936794586907784554544737503779397650),(19,1135008823070654488),(25,98967322140813),(27,120960574963845),(30,56497869158019043824780075127055523860),(31,262474118335261281219997130761),(32,13208332681416278089735),(33,15348082927576656674823),(34,1612345298024325127),(36,14429528199),(38,127557309071495),(42,14228332628),(43,127004264505479),(49,779215654939140231),(53,6789217058628868120709),(62,1207015830378881028),(72,131401304367238),(77,62870046294216368882516103),(81,127006949040225),(82,12544200348019135275027),(83,16979255381),(85,117659824562228),(89,75566202618122521378521275),(90,14295490707),(99,2535563671855190409825249164050436),(102,125908376821907),(105,959382182505652371),(110,66498779121451116113633428),(118,1441187618040913952),(121,1387190602873348132),(136,9335092931777203462169),(137,1040452474497532052),(147,548888),(150,1139537711398584407),(152,9224227824150620029087),(154,137453719216275),(155,102815008710798),(158,1153045214430470293),(159,66800826099900788803485832),(163,8117526762517664358547),(164,3449113),(166,68007944116079295816859781),(171,104465551319193),(182,10671562897),(183,37783101291024319976538153),(185,477902286077402023408285507729),(194,127008022667411),(195,1013406683920212101),(196,138554573168781),(197,12752167047),(198,10330568516987066195975),(202,1335409),(211,15385071001762416369684),(212,51177306242105847302383458256748167174),(213,107599010140683813456879657),(214,6789217068525546537093),(217,101167217877125),(220,1044961022799421573),(221,810742502202318980),(222,68915560935102388437680260),(223,1026919682362613892),(225,10920688690259443122183),(228,1324083581899038726),(229,76473118411324070309560488),(235,1035923583082487942),(239,2150158270771006118239079124811820),(242,419277059774614987902954369941925930410004),(245,118211594469529),(248,11806425149670160539665),(249,959356339216719933),(250,1914097468846153764),(256,1769972931565568044),(258,279803767727882993844539785224),(260,7637807818416556523665),(263,11363649245956354228265),(264,12886237208),(265,102266259734690),(268,37480832969660160073408558),(270,130870204740245898366582796),(278,10330469437794794242065),(280,886461785994385625646570528800),(283,1612345298024652847),(296,2150158271677774314969489882882095),(300,9445872500152154193972),(301,59485184138905808780514904822820470850),(302,152464114477142015958780054190553332850734),(311,309519165997544756919495245870),(312,876630),(315,16980435169),(316,118211594215559),(317,15101075625),(322,76171587928187214358814888),(323,7748447747163028619411),(330,8117414157133347430533),(336,1612380483202375781),(343,846777897163235461),(355,864790644526334100),(357,279808000370424893023302664236),(358,1335320),(362,1071984270167023791),(370,9298023808193998979227),(373,124258908332187),(374,14020088513050473570349),(375,132506520756388),(385,1153060607123661005),(386,106115557081250),(387,103915996954786),(389,9335178530961013194914),(390,17181769909),(392,8412530502476195242009),(393,8301953676907440758934),(396,563000535318749216),(399,1540314091527749702),(404,828761848111349908),(405,869299742987010207),(406,6003845802397697481859374094794756),(408,7895918115861831000198),(411,8855477612803756769446),(413,13245325257006199382081),(414,122113314174702019414401056),(416,11806776430441095626784),(424,17181761729),(426,14430126215),(430,80273342496835),(432,59485103001838242485684987619474292740),(434,196820165517379),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(442,3099395315889445421062),(443,1459221259950268420),(444,756683909819277361),(453,1026937276964839556),(457,4612194981816908087344),(458,1139534413736378530),(469,1035945575865442438),(474,118210252177558),(481,1513271053555212304),(482,1950150451093905444),(483,15053020595190753755202),(485,923326993851793540),(487,1387177408666705956),(488,932334193106534532),(490,17613609744135224265723279428187897860),(491,986377388634980484),(492,7932874659902195490961),(493,119860593524899),(497,140754468741339),(501,118210788843673),(502,1837528577592639554),(504,1040429382202810518),(505,117112082899092),(511,1657386792527716423),(515,1139536064882180192),(516,196819494387791),(522,1071970524056510609),(528,107606942186589563183054925),(531,711647912471830561),(532,9445746396615620690065),(545,1531277205727518788),(547,77380587588826833874542796),(554,981902380739747986),(568,7121298999747529801873),(574,56494705102122083163832058778881638420),(576,15237452008780970213426),(578,138555311235258),(579,16175079584),(580,1126023616599310490),(590,1013430326977495200),(591,16778936483),(599,130857387704518),(602,139102516822221),(614,32040076400021076062076994),(624,115465624150921100168511526),(630,15436906723),(635,13134536697925339521029),(636,13134644792563807584292),(637,9445872502354197782716),(638,131952201113712),(647,7708078290577981584557795260669972),(649,1612380483202375750),(650,176479804440638),(651,37783101291024319976538160),(652,131404995559591),(660,127008962322565),(662,132506655146191),(664,1892521),(665,14430150815),(670,8449568166842102784136),(672,1974441),(675,25994340330651076257693700),(677,10330559516384881221654),(678,1157563651021733984),(679,8620608459376649271554172371935270),(680,487301963791058876397327453678848872620036),(681,1837526927922528322),(682,37783101291044111387181097),(683,279794096136818097629750763528),(692,13429734148748914294828),(693,1035915885494321254),(694,307042076882518952194490089516),(695,1139543212379906212),(698,139103590523025),(699,626467786025566774630070681732),(701,42540427933789595410040237834620043424),(702,1135039063399170220),(703,1135037413527748780),(710,33551491928950896100589612),(711,34156213174254881468891184),(713,596757225156261413453569450134),(715,131957436235982),(716,131957436039342),(717,131407076245678),(719,1878069770868924493),(722,10367579136663048814640),(731,9445818463007429894320),(738,15435874328),(741,123314603042287727034376258),(749,37783101313563211451580452),(754,208915598770267),(755,1711436585125773371),(756,210014103388219),(757,711647910324084761),(760,138555311210682),(763,107599010185718710017753149),(768,1711436585126035516),(769,309521885785527021148983107625),(770,14020088505352482988085),(771,117660160016448),(772,13429734148748914237484),(775,77380587570808036982833302),(776,122113314174702018609119264),(778,1139542662422634677),(779,123157651595360),(781,1072075721021279122924192833544),(786,14942159966420623998980),(791,8458527442285725207711897794977828),(792,250079908047615781915729231880),(793,1013416031111356468),(794,1085495068914893005),(795,117661972045908),(796,16980287635),(797,1823994134176776196),(798,1842008532686258180),(799,15385071001765033975876),(800,15385147558008749203476),(801,117112081981461),(802,1900725),(803,4612100396326377136148),(804,3547445),(805,1860047126156558406),(806,1711436585126035507),(807,3252489),(809,3318029),(810,3547409),(811,1751958533056086060),(812,14352044320389790793794),(813,6247715075857482345512043612078121),(815,307042076661112988414421516332),(818,8560320698775479427205),(820,3514649),(821,3547417),(822,71335183677961894102368301),(823,250083535267882063511752671273),(825,3350817),(826,32038674249289998237229062),(827,990909029164556421),(828,3252519),(829,87971601784968),(832,3449129),(833,10330415394599735599109),(834,3547433),(835,14794766178158820032578),(836,14942340130748496445506),(837,1783483730447679532),(838,1819512527466643500),(839,1842030525603495980),(840,2398355975300804935697),(842,72845455256526777146785932),(843,1787965337157812228),(846,14056905428455328612372),(847,3350845),(849,115154353777909426801123369),(855,3547457),(856,3252551),(857,3689691126247949647876),(858,3318085),(859,3318087),(860,131957436063918),(862,34156213174254881670037540),(863,3318109),(865,8412580088257088569494),(866,15101173920),(867,1711436584052031539),(868,80273342496875),(869,756685010740740136),(870,1026900988382969956),(873,954843394345042004),(876,2941269),(877,2150190453584585897409895756611588),(879,17181769921),(881,3383639),(884,139102919499972),(885,864771401797632064),(886,71335183677961894102442152),(887,11806208974137992675345),(888,1134987379439861884),(891,2892057),(893,3514721),(894,1080944183911415920),(897,864792295672823956),(898,3449189),(899,3481957),(901,6346409632467321536657),(903,14020088513050473889869),(904,3481959),(907,33853944789819434383802372),(909,963850593599782998),(912,34156213174254881468710950),(913,3481969),(914,828750302635278469),(917,1860053722890649650),(918,1035908187637710950),(919,684627416702812184),(920,8892375605650516467910),(921,1008886589873487968),(922,810728206269186100),(924,125908847075461),(925,19646815640836177815306257),(930,4612194985665198800944),(931,128107332632660),(937,1067480668794552456),(938,37783101318059662709923844),(943,10671562900),(950,210014103412795),(954,14021056788617746849869),(955,7933045796687095840900),(959,14429888647),(960,864775251229179968),(966,1974465),(967,202317723459632),(970,968354193227153521),(976,86871217586308),(983,279807395833728110513388732462),(986,123314344747336099095494722),(988,13134545706772720951337),(990,1153045214430625951),(992,10920936384940078211079),(993,250084442072927238925756735520),(994,14942245541958624911366),(995,1876137),(996,16175079593),(997,1135039062526656665),(998,4612122914324513988628),(1000,1535760461839237140),(1002,14020088508101866037301),(1004,131951664201840),(1005,51177427936563469212387987541813526534),(1006,30528992813381748808515604),(1007,1581225),(1008,8855482117502896029894),(1009,4612194981816908169281),(1010,8449437544858776813732),(1012,1026940575633997924),(1017,68915560935102388437680265),(1024,123709823385745),(1029,15089828501747556081668),(1036,68007464406147339685109801),(1040,11843372695856515293204),(1047,517249969098023311461261407400700556984364),(1051,4612194980714644938793),(1053,127008962560169),(1055,122113314206249757130006560),(1057,77380587588826834210037908),(1059,1080990366486618164),(1060,117112082825369),(1061,810732055700734004),(1062,15089914069593136472110),(1064,11806479219254303899693),(1066,9298240002969432588484),(1072,8117526762517664243845),(1079,69521167556547573938569350),(1085,1819512527936544812),(1090,115465624150921100168577086),(1094,15385147574503235821645),(1098,15089945617330784911409),(1100,15975317239537992908817),(1102,8781695141208057651351),(1103,104465954152598),(1104,1324083581899038729),(1105,3416421),(1106,34156213174253781957345348),(1107,11363577188362718978073),(1108,3416445),(1109,117659019255848),(1110,122113314206249757130063904),(1111,1720442135448969278),(1112,1265559329550417942),(1113,137454121820307),(1114,138003474981012),(1115,9445872502354197782676),(1116,12544348973408069525524),(1117,3383679),(1118,3137917),(1119,14430101654),(1120,117112082432133),(1122,37783433377478385121067088),(1123,11363433067675876753413),(1124,141295566454848),(1125,11806208974137992618001),(1126,1612349146651205702),(1127,3121473),(1128,3121461),(1130,3416405),(1131,1044962122311327910),(1132,18135842811238431282331656),(1133,111225750706035704734433328),(1134,127008023134358),(1135,3449173),(1136,14430027955),(1137,29319845709414273399390228),(1138,123709354033357),(1139,4612167959117216260137),(1140,14429659271),(1141,1139528367697461300),(1142,1855518784765689888),(1143,37783101291024319976439840),(1144,4501500985682430394400),(1145,4612194981816908087334),(1146,1445688469291827220),(1147,17181843640),(1148,120960574922900),(1149,1153054010859290784),(1150,108210888628097960200814670),(1151,131407076188334),(1152,3023207),(1153,1507497),(1154,262470492037476332793191841836),(1155,103366442524819),(1156,267425577478387965482737369108),(1157,633901772789642016570379354272),(1158,92369782513704),(1160,13134969048988199067689),(1161,3121509),(1162,8560316187477793636484),(1163,105015844151461),(1164,3416373),(1165,15385147574503101579341),(1166,25692699239112873404039188),(1167,30528992889958886600376340),(1168,118211594150023),(1169,14295867539),(1170,9334881263144473247768),(1171,279804976653788186213557207060),(1172,3514709),(1173,118210789007510),(1174,10805780576),(1175,1032519373351505834276999733268),(1176,3383655),(1177,1878060425154437188),(1178,118209849376918),(1179,12416393268),(1180,15384967400829514850324),(1182,12349366422),(1183,37783433282875301464145940),(1184,1017935026519163058),(1185,14295867540),(1186,208915598639164),(1187,53174312725013603862994049607857086524),(1188,1080990919531421865),(1189,12415565848),(1190,4612100385331395133472),(1191,101165808427141),(1192,11806208974138261053457),(1193,1044961022799683748),(1194,1017933926738911410),(1195,1896106156053831718),(1196,32040223973969267557703684),(1197,1333157302144147492),(1198,76171182117838041390874820),(1199,15503941847),(1201,623994323909329235074650570885),(1202,19647332181198187853430801),(1203,12148048020),(1204,139102919516319),(1205,1139538264443338957),(1206,138549270880380),(1207,10805780544),(1208,1044949476048052369),(1209,3481897),(1210,125907370049669),(1211,106115691118616),(1212,118207701770264),(1213,1044949475913769093),(1214,32039744295566358048260140),(1215,139100570427539),(1216,10920927384338698674214),(1217,77378373745326614956474513),(1218,139100570427525),(1219,1711436585461653596),(1220,1139534965237235890),(1221,13134568224770857803817),(1222,633901471333153050184327495884),(1223,37783433354935644885319712),(1224,37783433354935644281241632),(1225,14020088513050473668653),(1226,88521356894224),(1227,15385147566807594008612),(1228,9445602261634255175839),(1229,1715922041267961924),(1230,4706086072895540145821421006397460),(1231,1531291499445788692),(1232,1531274456545517588),(1234,123709823770784),(1235,1085495067438268552),(1236,4612100396326712680473),(1237,14020088513049064480837),(1238,103366442524836),(1239,1950085029682266120),(1240,7748358370276404903083675552161841),(1241,125906430894253),(1242,2629913),(1243,475423382946137693177195593753),(1244,37783433354950489835978772),(1245,114861087508179586625601596),(1246,14610298737421724516418),(1247,37782916774043986845630496),(1248,34156213124709237045723168),(1249,34156139337732942207516704),(1250,65894242622850078675615876),(1251,89464680070542517336350758),(1252,950360688592978068),(1253,846777897163571333),(1254,828761849185280148),(1255,11363577184513824161817),(1256,67132261031769992436841700808414363654),(1257,12617949348),(1258,6641544022998964535348),(1259,12752167062),(1260,9335097462319832473764),(1261,27808430166941764950343700),(1262,1265558230038773780),(1263,1337586683192983560),(1264,71335183677961894102368397),(1265,117660697501782),(1266,138550881255488),(1267,1026919682362613909),(1268,14647097636781151133702),(1269,117660629868608),(1270,14020088513050473963612),(1271,19647258394216945212899348),(1272,1900697),(1273,14430150806),(1274,16175128801),(1275,1000352269719303060980098236441),(1276,15570739353),(1277,15790975944126590918748),(1278,120960573808661),(1279,32644723813277031559643172),(1280,1044949475913932933),(1281,1040435979473903751),(1282,2097305),(1283,1020100375804530819952653279273),(1284,125908511531156),(1285,26296092093637178211598355),(1286,15237506057473787895815),(1287,106114818760854),(1288,10330568516986596392967),(1289,105565935476894),(1290,127008962560166),(1291,1607853794636169276),(1292,12617949317),(1293,14698602694),(1294,14430027923),(1295,1585320401323024416),(1296,1876152),(1297,13577312605488041173069),(1298,69521167673649961417113753),(1299,109413756452999),(1300,131957435981998),(1301,1044961021927252132),(1302,1892536),(1303,1153045213625295008),(1304,69521019982594984262156422),(1305,4612194981816907989030),(1306,828754151395762311),(1307,6789217068524942598277),(1308,1387141674538803220),(1309,1085495067438252168),(1310,9445602261634255175840),(1311,1657386792527913008),(1312,1612356293946564678),(1313,98538375230493961503506473),(1314,140752589643936),(1315,14020088513050473963580),(1316,15504023736),(1317,1040432680939151519),(1318,138003139313814),(1319,574467049676703749769207529604),(1320,1080990368634101844),(1321,1035945576267300947),(1322,1715907196317302832),(1323,15347907264650865221649),(1324,37783433377477284535599152),(1325,4612194984565083340848),(1326,9445602261633180622909),(1327,1040432680938946695),(1328,138548733993084),(1329,8301827554674377605256),(1330,123709354033348),(1331,981897982156111924),(1332,8449437547608159715461),(1333,131403989008559),(1334,101167217893526),(1335,2072817),(1336,1612349146651205670),(1337,1080943079768596521),(1338,101167016493119),(1339,828758549442322582),(1340,8855301943827497287845),(1341,8855121781692070961176),(1342,9298239956233342033961),(1343,6494006103054195196039),(1344,8560320698774741164228),(1345,6896281739058667973788143892611076),(1346,8855301925678172479529),(1347,279807698323486957053413761044),(1348,103370832305365757205299222),(1349,11806425149670160670752),(1350,125355601207437),(1351,16175079608),(1352,15101075637),(1353,169),(1354,202326246514736),(1355,14905446628855839596585),(1356,3023129),(1357,279807698323495988993156718633),(1358,968380035106226335),(1359,118210453479583),(1360,120960709206164),(1361,1044962122512343215),(1362,106115490029732),(1363,1612345298024800335),(1364,120960574963893),(1365,70125483000505182580785286),(1366,1026918033095172228),(1367,14430126239),(1368,1612350795918647366),(1369,981897982156210240),(1370,936845490254913669),(1371,125355131347044),(1372,106115624247446),(1373,12987016787981436035104),(1374,130857387729111),(1375,118210386124864),(1376,14429708423),(1377,968375085223190663),(1378,12987070831176964505632),(1379,1044958823038181538),(1380,1711436585461653564),(1381,126035128889805808591347748),(1382,208915598762076),(1383,1445673074249859080),(1384,14094969864054763257903),(1385,2150145887743171664255145149112326),(1386,15503909077),(1388,968362990125498500),(1389,1085494518219407496),(1390,1892505),(1391,557138912068617926374031491174),(1392,96725429056282854917668884),(1393,10330559509787811454981),(1394,7674638256168252850309),(1395,9335034403677772824780),(1396,2097333),(1397,1026924081281597608),(1398,108312969494662),(1399,130857387614421),(1400,10920927381589449711621),(1401,127008023158934),(1402,42540427859474804971991535024592814097),(1403,14508622630532926236950536),(1404,14508622630536774728974344),(1405,968378385436033183),(1406,14429634631),(1407,12953493652),(1408,14429741119),(1409,8043748802220791185540),(1411,8412679160296561352741),(1412,1085495069049110703),(1413,995413179688255574),(1414,981902380337037398),(1415,8892402627796626940069),(1416,1824016129711505474),(1417,1783483733065171010),(1418,508963388446498869),(1419,1008926177124515936),(1420,123615875086324775648419849),(1421,126035128889805808591347780),(1422,1080983771162443888),(1423,1044949476517675141),(1424,127557107327109),(1425,1715907196182986784),(1426,14430126287),(1427,1044949476047986823),(1428,1085495066833854599),(1429,127557309087877),(1430,8560316187478465282246),(1431,269902968640626434002379194434),(1432,8296352310013454361379438493581316),(1433,1071984270166769799),(1434,1761415),(1435,1040449722295435396),(1436,7859141737249454276770),(1437,138553499058360),(1438,12544240884268098854917),(1439,14020088513050138124341),(1440,138555311210687),(1441,65894242622850079749456006),(1442,123706333732904),(1443,16174817433),(1444,140752589545632),(1446,6198795139782940852264),(1447,15503909011),(1448,455612715503376936270291943464),(1449,262470491963666838500216782892),(1450,968375085693083796),(1451,828760198239912071),(1452,15235473606),(1453,8560320692726688940196),(1454,1974456),(1455,7785255666367503343748),(1456,4169450602750603173905),(1457,9335178527112722612397),(1458,756688860038086696),(1459,1071984270166999137),(1460,97868280225945),(1461,132506520821923),(1462,140753663467704),(1463,129757876101316),(1464,52896666541324006669254792),(1465,756692158707171368),(1466,118211795796118),(1467,127008962560135),(1468,8486358059002610696360),(1469,130857387728993),(1470,77378373745327715944513681),(1471,1044962121573073092),(1472,120960709206212),(1473,1035925232349929606),(1474,9445872506202488479932),(1475,1031425481885761669),(1476,118211795796103),(1477,1603340847884836900),(1478,968382232652865668),(1479,1126026915805282482),(1480,4612194980714980483113),(1481,123709823656096),(1482,140752589652121),(1483,140753663434972),(1484,14765695109),(1485,132505782591621),(1486,720660063086346373),(1487,1603336997177827369),(1488,125908377288852),(1489,70126147164355531113824388),(1490,1044962121572974728),(1491,1384601),(1492,1153045213557817489),(1493,1761427),(1494,36875853429412795251048468),(1495,2097383),(1496,122406174444903459155230726),(1497,11363649242107862130708),(1500,131957302001805),(1501,17181761765),(1502,828750302635278471),(1503,14430150791),(1504,16175136993),(1505,9335137996365948010660),(1506,15101296785),(1508,1067474069577007252),(1509,125908847075476),(1510,120960574455955),(1511,262472305979671137239970709570),(1512,101165808427143),(1513,1135026966690889852),(1514,936857587298803845),(1515,123709018448031),(1516,13577312605486631624745),(1517,130307229065376),(1518,990909029970133125),(1519,828755250907390102),(1520,14020088513049668362285),(1521,6003873049170070558240544252821510),(1522,1044961021927227590),(1523,125908847091925),(1524,14698602646),(1525,70126147096801536703266948),(1526,1013411081497002132),(1527,1876121),(1528,32040297639337375192899590),(1529,10920981420936351916049),(1530,196828688343107),(1531,309517049565640635083299201070),(1532,8818588628804915822788),(1533,56497869158021764166160151371535556628),(1534,71335183677961894102401192),(1535,1153060608667295932),(1536,711652310518341665),(1537,981897982155882520),(1538,123709689569415),(1539,1080985420899663984),(1540,124809670992077),(1541,2072769),(1542,16980385945),(1543,16980443361),(1544,2097393),(1545,130857387729094),(1546,10920927384338698674184),(1547,1720443784716410942),(1548,1860055373164896318),(1549,12752191651),(1550,4612194981816908103728),(1551,13577366650333441073200),(1552,1085497267938148548),(1553,12953329760),(1554,13208837113166678515750),(1555,8264956578477043122272),(1556,2097345),(1557,17181745336),(1558,60150036960040899428024454),(1559,27039040427022260400586103174857123343236390338564),(1560,968375085693083784),(1561,11363649245956354154516),(1562,2150190453584401461496005454520324),(1563,4612122914324849532953),(1565,1711436585126027349),(1566,1843393),(1567,33249260523574189116170278),(1568,1711473419906539573),(1569,11363649248705133256724),(1570,810732054760554512),(1571,76169005046208986663125116),(1572,1711436585125814331),(1573,1044962122311188615),(1574,11363487112520941248532),(1576,869282699281612948),(1577,16175079605),(1578,1085497268072390852),(1579,15101296833),(1580,14905446628856040955950),(1581,1135030815786934396),(1582,1035947774888738918),(1583,1914091971422289968),(1584,981897982156013608),(1585,1040457423172173988),(1586,810734804546527253),(1588,114859316620739711664037924),(1589,8264952076524132671509),(1590,101167217795220),(1591,8855247886883912065045),(1592,8412399899736201928725),(1593,10805780496),(1595,105014904504479),(1596,815235105438089240),(1598,13577312601638340788271),(1599,1008893737839919200),(1600,15089819494548301324294),(1601,1720442135448633391),(1603,14094753691269427855407),(1607,98966315393076),(1609,9445818456959310102673),(1610,1715940185089040446),(1611,3023169),(1612,13577312605488510509093),(1614,123709890871443),(1615,123707139039284),(1617,9335065932723052249140),(1619,1657386792527601711),(1620,8560325195776425787526),(1621,7342632901535245418628),(1622,1134994527406293116),(1623,2535563671855448907461402672087084),(1624,15369437353),(1625,12987016787981905371153),(1627,19647332235236435579535368),(1628,8855477612800938156182),(1629,13577312605487772336145),(1630,15200626083974212878353),(1631,1153045214430503071),(1634,10330613552982870097937),(1635,30528513261094473547677716),(1636,12581165902558564524052),(1637,2097381),(1640,8523404688230803103840),(1641,16980517095),(1642,6346409632467321536654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2696165,get4 s2696165 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2696165 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11744dc81f50db9 0x107413285a883eb 0x5ec0958073003a 0x2dc0618c0305be) (w 0x2b2c559871f03ea 0x1b342ad819f1722 0x110437888550926 0xdb42ce86d315ce)) (q (w 0x2c5c3ca8b0d06ce 0xf5c1e583d11032 0x16e4484412b832a 0x67c34e89ed0c9a) (w 0x17cc42a86cd0ab6 0x2dc1e5836d0b3a 0xdac232848b08d2 0x7d6095819506ce))) (q (q (w 0x11940fa84b90de1 0x6541b583670256 0xdac1b384648257 0x1d421e41f5832a) (w 0x151440cc3b7077a 0xf441b483670b3a 0x4ac36581950796 0x2b3a0fac1f5095a)) (q (w 0x30c17d81f102b6 0x9ec397801d0dd6 0x206402c807700ea 0x2b9c3788545077a) (w 0x4ac36581f50da6 0x1e541b483670b3a 0x6541e583d107ae 0xa0c14285d28257)))) (q (q (q (w 0xdb42ce88550592 0xf2c1eb836b06ce 0x2a4c0958735032a 0x38c23441f58be6) (w 0xd9c0fa86f115ce 0xf441eb879506d6 0x4ac39a81950796 0x8341748b788257)) (q (w 0x9ee2dd846e83eb 0x8c2142ca8112b9 0x26a118c4e9046e 0x233c545479580ca) (w 0x2cb2461c6011033 0x83a467c52f0732 0x83e48c88a90d8e 0x31a2363c1610ddd))) (q (q (w 0x1022377c9191152 0x67c50548d389d2 0x22dc421490f8172 0x22de4ef81e89087) (w 0x1cc249dc49509ad 0x13fc0df47318746 0xdfc0df44ff8072 0x11aa4b0c465006e)) (q (w 0x13fe27f853913ce 0x2faa33bc0390ced 0x258427f89a386fe 0x2db20dfc677037e) (w 0xc1227fc2cf0c52 0x268c5d0426b84d6 0x25862de8a468cef 0x1c1c324873f052e))))) (q (q (q (q (w 0x268e2ad8b8b0e12 0xa7a4efc44908d1 0x103c23c49e78c86 0x12dc2528010948f) (w 0x2b3e27487dc9503 0x290a069c44d01a5 0x52a521c46f0f1e 0x2b3a0a2c14505ca)) (q (w 0x13ac63142e5833e 0x2b5e2528466959f 0x14122fbc5b90bed 0xdfc29c8ba10b9a) (w 0x2d2e25684dc960b 0x3b45dacb110d19 0x2f1e0788476976f 0x1dea5f2c53917c9))) (q (q (w 0x300e0b0815f188a 0x2c0e58183970021 0x103402880b11555 0x28543f08a4708e6) (w 0x1461ce8b7b09d6 0x1f841e4840d119d 0x297460e440d895e 0x32542fe44af8726)) (q (w 0xd6c1ac82f10642 0x178c2ad84af0492 0xd6e07b879a86b3 0x1c92257c0d51739) (w 0x233e647893702fa 0x1cd252ec62b06b1 0x5f45f680c917a2 0x233c425810f1296)))) (q (q (q (w 0x233e0648bec9097 0x11e4457838d1481 0xd1c35289311176 0x1ac63588b129483) (w 0x204c2b685390cd9 0x1ac447e84e709d2 0x168c20d84190ab2 0x1aac498872317b2)) (q (w 0x29c40b88090d4a 0x29bc40d826303b2 0x25ac581466d903a 0x204c29c847917d2) (w 0x20743dd84e709d2 0xe3449582c09557 0x24ae286850b0382 0x168c20d821b176d))) (q (q (w 0x24ac498871d17b2 0xc8440b88091556 0x98c1a48a410646 0x20744758a6f1036) (w 0x290419183250cda 0x206c1318815108e 0x23ac3cd8a6f0212 0x103210dc81d08ae)) (q (w 0xe7446e80510b9a 0x1eec084821b0a5e 0x207422b88eb14de 0x102412d40518f36) (w 0x2a4c3f6421b9576 0x1dea028c05104b7 0x5640af8c030cf6 0x201a028c79b00a2)))))) (q (q (q (q (q (w 0x14640e80511816 0x11e465183b109b5 0x175c3cd8109117e 0x23ac02888110c42) (w 0x962028c81d08ae 0x96640e862102d6 0x14440689f30155 0x14408480aa80a3)) (q (w 0x1463cd82591022 0x1e6a12cc5330f35 0x40456c43b18212 0x2be2083cb37020e) (w 0x299a0d0c1a10182 0x102622488e5164a 0x1f82336cb590819 0xe7429784eb158e))) (q (q (w 0x257c1ce84090cda 0x10262ce87bb0a5e 0x28c40db85d50a05 0x17341d28c7715b2) (w 0x11d423c831314ce 0x4245eb84e308f6 0x105c40984cd1756 0x307c3c785590ac2)) (q (w 0x1d3439185a30b4e 0x133c40b88090f76 0x1674423846d00a2 0x1e6c0b587ed04c6) (w 0x11e43628312836f 0xe960b583210212 0x1441d281b7182d 0x1e6a0dbc79b102a)))) (q (q (q (w 0x1a8c4f6848b197e 0x178c31588130ab6 0x205429f881b108e 0xe9629c87ed00a2) (w 0x14ec409863306b1 0x14fc40d83a505ba 0x1b7c3158051102a 0x4241da43a58c56)) (q (w 0x283a1dac79b065e 0xdbc4ef447b8212 0x2ac16783b4899b 0x18ce35888fc876b) (w 0x4cc533466d9262 0xd4631583508cf7 0xe961da8811074a 0x9ae51e826b1305))) (q (q (w 0x299a1dac57118a9 0x204425083ef0846 0x1b7e1d88be88d63 0x1ac2475c44908e5) (w 0x173442a4983898a 0x12f2518cba106fe 0xfbc1e9840b11d6 0x299c0848be8897b)) (q (w 0x133c4c1880f097a 0xfbc02885f30d62 0x22ec44243ef8f36 0x299a358c5831262) (w 0x22163dd8b03134e 0x11e24c1c02912b1 0xe3428549a79606 0x10fe21f85bf08e6))))) (q (q (q (q (w 0x13ac29382430a3d 0x90e2cb8599073a 0x86a037c06f16bd 0x291c20a421b8982) (w 0xdf404283fa882b 0xfee2f98050810b 0xf62291c5230e61 0xea423b43d982ce)) (q (w 0xa2c08182bc8b2f 0x1a41cd853c8e63 0x24ce499871e8a7b 0xda2480c9010b41) (w 0x23ac5df89f30152 0xec61d8847493e7 0x5540a8808d0cf5 0xdc4f98aa09483))) (q (q (w 0x22a44dd49f38892 0x168438f89bb9146 0x9142cc4aab8ab6 0x160c49985a295b3) (w 0xe045c68af29267 0x21ec1f4868895e7 0x18742fe85ff0996 0x192445d87430992)) (q (w 0x1e525afc5e30d26 0x144c57d44318862 0x11d423c85d1071a 0xf9435945138212) (w 0x1f72359c45f08ba 0x1f7622f85c30b7e 0x250257dc3a11895 0x2b6428e494188a6)))) (q (q (q (w 0xa0c05982a9056a 0xaa415b828696f7 0x91416042878506 0x2dea122c1d305aa) (w 0x103c171801b0c6a 0xa0c275851f0582 0x2b4228844d0b92 0xaa216ac4530162)) (q (w 0xb8e14182e3056a 0xfd42be852d0035 0xa8c5bdc5050a06 0x13ac059889f0612) (w 0x114422685c9040e 0x1472058c4530162 0x2b405882e305aa 0x18d400d40ad89d6))) (q (q (w 0x147c28e840f1452 0xa0c05685d30bde 0x2dea058c20d09d6 0xa1c054889f054a) (w 0xb9c2f782e90162 0x2b42e982eb0bda 0x2b614184eb040e 0x140c11480cf0559)) (q (w 0x13ac0e98213036a 0x2c605680190506 0xa94281857315b1 0x91416082bd0426) (w 0x2b400c82830152 0x2c428e851f081e 0x8a415640b389d6 0x29aa0dac1b50a06))))))) (q (q (q (q (q (q (w 0x2cc0da82130592 0x6405680b10a3a 0x2bea056c28309d6 0x15bc3f340b189d6) (w 0x1fac059c18f032a 0x7540dc8368836b 0x13ac28e851b0322 0x16ac1864191815a)) (q (w 0xd9c3f0850103a7 0x13ac058836907a2 0x13ac0dc8191015a 0x1f9c0e98502815b) (w 0x644056818f032a 0x2dac3f340ad89d6 0x4ac37e40b1832a 0x74e1d48c4a8323))) (q (q (w 0x26220cac1950fcd 0x149c0564229889e 0x20c4465876e815b 0xf4c2cc42459006) (w 0x4243d842878be2 0xa9606f81908547 0xa92156c1090f31 0x29c3c242a5819e)) (q (w 0x29c3fb42c18f06 0x29cc54242d58fea 0xb9e21783c085c7 0xa52174c7d108bd) (w 0x5d4104417982f2 0xa5631084fa8413 0x2f1a175c6211085 0x15242b6430988a2)))) (q (q (q (w 0x7d614481f48753 0x1c2a194cc6d0651 0x13ac19b440f82ce 0xf6e1ed8ade866f) (w 0x2592229c2610e75 0x2e450544fb84c2 0x7fe0ff82508a3f 0x9720d0c05d0341)) (q (w 0x30c40e41ff83fe 0x2bc15c42518f26 0x7444a48afb06d2 0x654275883b1972) (w 0x514111814a815f 0x2f240a241d18066 0x2b344c141458312 0x3192111c45b08ba))) (q (q (w 0xdec1da425d82d6 0x152625087bc876b 0x88a2b6c2fd12a1 0x440c84223911a) (w 0xda41b581ea8adf 0x2c842ea84e283d7 0x240a31ac42d02ea 0x29c42d46fd85b2)) (q (w 0x189c649470b90d2 0x165435c83b68e77 0x16562978b670732 0x149c3dec3830a09) (w 0x13ac29388d68fa3 0x10c604184308a4f 0x2f323f3c4a11729 0x14d45e0483b81a2))))) (q (q (q (q (w 0xf8c2118c5c9087 0x29c42e86210606 0x5ac3d5430390d6 0x12cc310830309ca) (w 0x227e08484788607 0x25a426e8c5d0816 0xc0c25987ab02d6 0x1eac0b586c48607)) (q (w 0xf9438743038606 0x235e29f8bc08817 0x2012481c1090f65 0x2e3423b49499526) (w 0x2006256880092a3 0x316a4b2c1710f65 0x1ecc0b884e30fce 0x2f4439286f08fcf))) (q (q (w 0x1c94623498385a6 0x260a4c4c129024a 0xaf4505c28b02fa 0x233c4c14a6b85a6) (w 0xb4c131834702b2 0x7044e389730d56 0x2fbc444894914d6 0x133c3f3854d1192)) (q (w 0xc8450582ba8fcf 0x1f9e53082d30fce 0x14416d89651311 0x316a16dca610fce) (w 0x1f9e08984670896 0x259641988c91851 0x226a4c1c2c90e05 0x2626267854d1822)))) (q (q (q (w 0x24c45d984f70aa1 0x19fc33e89191146 0xe7444884e903d2 0x15464298897071a) (w 0x1172505ccc71239 0x1a1446a872911b6 0xf0402c81e90cfe 0x67c2208a0b06de)) (q (w 0x122c26e48db84c6 0x10dc46a845d14c3 0x16408a8a8894d7 0x29ac33f86e503d2) (w 0x1104505836f02b2 0x114c3b8843704c6 0xb6c3c98989033e 0x1a9c41f41159292))) (q (q (w 0x30fa535c989112e 0x310c4e88c350b0e 0xa0431d8a6b1232 0x11045058373112e) (w 0x10dc46d852f1122 0x214c26784530ee2 0x98c08a8af900b6 0xb6c3c9819f1312)) (q (w 0x246453548db9292 0x236c487863b139e 0x98c08a8af900b6 0x1e4c505837310a6) (w 0x26240cf844105b6 0x21cc26789651292 0x1ecc0ba8800822b 0xb6c3c984530ee2)))))) (q (q (q (q (q (w 0x25242678965033e 0x2faa08ac11510ca 0xdfc2568a651732 0xa3c4a481d911b7) (w 0x2b3c1d549cf8a72 0x10b41e083b7005e 0x274600585390792 0x8b42ac8c5f0ccd)) (q (w 0x1b401787710a0e 0x13ac4488ca90b06 0x167400589d110aa 0x2624267896504c6) (w 0x45444485391292 0x11f242ac2db0f26 0x2a6c38f838f11aa 0x98c42988970b46))) (q (q (w 0xeaa1c7c5830882 0xf041db841100ca 0x1dc421b8181013a 0xcc0dd821f08a6) (w 0xe3c2ac8507032e 0x76427384eb1122 0x259414789891292 0x1e4c4398539099e)) (q (w 0x22244e7886505b6 0x21545d18855022a 0x14e4147894903b2 0x1bc21c7c1151112) (w 0x2040a78795025e 0x12845e9840f011a 0x5d4656843709ba 0x19ac11687b30ee2)))) (q (q (q (w 0xe0c1bd845f0dc2 0x25943f5838f06de 0x21cc2208949099e 0x273c43282db0f26) (w 0xa8208ac1151112 0x39435282bd1262 0x61a0a7c9ef0692 0xae465687711706)) (q (w 0x31dc536815b0316 0xbc418b8307029e 0x98c14181d90fd6 0x22442c187b302d6) (w 0x26242678965145a 0x1e4c1648a211112 0x454028894905b6 0x29fc2298770829f))) (q (q (w 0x65c112821f057a 0x2bac4838cad0de2 0x5ac0a78a19135a 0xa0c4b28a210f66) (w 0x133c08a80510592 0xb6c3c9894903b2 0x1ecc084886e822b 0x1fac1648a2d0efe)) (q (w 0x2a6a0a7c94903b2 0x61e1c684e70ab2 0xdec1db85050a0e 0x26244a48c5b17a6) (w 0x240c5f442258a72 0x2af44488583044a 0x222429c8ac70486 0x16743f58197033e))))) (q (q (q (q (w 0x25244c4814f103a 0x1bc41bd8a008543 0x2eac62d8bd3044a 0xe7c3d9810917d2) (w 0x14e456389890b06 0xdec1db42258fd6 0x89450d8c5b17a6 0x8963f58539158e)) (q (w 0x154431a805f0ee1 0x11e449a8bd30de2 0x21945f488bf1756 0x7042998ac10212) (w 0x1af461f855f0f66 0x1e4c2c182251112 0x98c0a7881d05b6 0x45415089491312))) (q (q (w 0x2cac4a883b6844b 0x2b1c3f08c5b0b9a 0x1fac297839d12be 0x2592150c9890b3a) (w 0xa8444884cf044a 0xe41dc4115822a 0xb2414189670fe6 0x2f72112cb2b0a72)) (q (w 0xb6c1288865095a 0x25240ec8225022a 0x22da112c115016e 0xb6c3c98949032e) (w 0xc5e2568b988543 0x45416d825110ca 0x25940ad82a0871f 0x29f402f838f12ce)))) (q (q (q (w 0x133c11284370ee2 0x2dc2ce82db0f26 0x8964c48949022a 0xb241418a210379) (w 0x89465687b28543 0x45c1a0422581ca 0x19240f480210cb6 0x1ee438486af0d0a)) (q (w 0x98c444836f033e 0x12b44b28bcb08d6 0x207412880b910ca 0x1e4c2678853112e) (w 0x252408a80b705b6 0x2a444c140219312 0x45405b82250042 0x8961648a2c822f))) (q (q (w 0x94443284ad0fcd 0x45405b82db044a 0x12b441d86f08683 0xe3c010886500a6) (w 0x45c08a82db04a2 0xae2010c3411122 0x233463b8713078a 0x53c2c18889021a)) (q (w 0x289c0cb800d04c6 0xa844b287031442 0xb241418967139a 0x45c1c680211522) (w 0x45405b83411122 0x25240ec82db1312 0x6b2010c4cf0fd6 0x2c0a029c283058a)))))))) (q (q (q (q (q (q (q (w 0x4cc244410d8d8a 0x45e1458156822b 0x32e06d80cb0de1 0x36e01084c510fd) (w 0x2d72099c9f10f25 0xe744b8414f8592 0x6b607d8bbc82af 0x21ca150c2830579)) (q (w 0x43c01380db035a 0x32c0138b54858b 0x36c439810f058a 0x5ac3d2402792da) (w 0x46c58c81208197 0xe9418c8806858b 0xbf42b389be85b7 0x57c076431984ae))) (q (q (w 0x70a1a0c3a5100e 0x10045fd8c8100b6 0x1a040a486fb158a 0x1a9c35486ad11aa) (w 0x205c347824b0682 0x57c16d83191012 0x207424983a5100e 0x17c1e141c387f6)) (q (w 0x110c30484f103d2 0x10043ba83c70bca 0x235438c86d5158a 0x1aa434086a71152) (w 0x24ea125c6ad0df6 0x130c25f83c70b96 0xe3e12c880c8683 0x8ae11583f90afd)))) (q (q (q (w 0x1abc02b81f10eb1 0x2b241c98743102a 0x2cca02bc3fb103a 0xeae2c088470742) (w 0x12641ee867b02a1 0x22a435f89870992 0x1d1438f832110f6 0x15c17e83ab183e)) (q (w 0x269408288db1026 0x2d40b58b990e6a 0x115c2678817095a 0x189c40d82630f36) (w 0x207454987ed0bae 0x203c425877b07f6 0x15e1d2880704b2 0x22a448d8be112f9))) (q (q (w 0x1d1438f83250646 0x54622085e3183e 0xbd41918a550bcd 0x14bc4ad851c84b3) (w 0x13d460f84e70b02 0x1a143828723102a 0x1d0c39e873f0726 0x156c4c9819b05fa)) (q (w 0x14bc02b43ab8bc6 0x2eba1dcc80d102a 0x17cc2ce83c38c5a 0x14419c88150772) (w 0xf161d08b268773 0x204422f825d14c1 0x13cc58d863f0b7e 0x1442ad88d5082e))))) (q (q (q (q (w 0x14bc5bf425d9146 0x327c530898687f3 0xdbc1fc80ab1022 0x144454841704ba) (w 0x56c2b6861084bb 0x1a2432c86cf083e 0x205c249848f092e 0x307c20186a71012)) (q (w 0xee43bd825d0e3e 0xfee1318051102a 0x117452180e90f89 0x1a3422088df0d82) (w 0x329c407873d0d1e 0x10241d58259130e 0x1442ad8809102e 0x100640a83b904c6))) (q (q (w 0x2d9c201c39d16b1 0xfec20088110156 0x1b9438f8c1f0b02 0x1443bd825d0cfe) (w 0x20541dc852f04c6 0x24a413d89fa84bb 0x110458d845b0dca 0x203c1c6836f01ca)) (q (w 0x55c1df83c1185a 0x10743ac8c45078a 0x97442588110926 0x14bc02887bb082e) (w 0x27520abc8150772 0x48c3cd83ef02f2 0x300c3ac80b70782 0x270c5b0845d02b2)))) (q (q (q (w 0xdbc2d4871f11aa 0x18042dd82f10bee 0x212c408849314b2 0x1c7c45488a30a5e) (w 0x1442ad82630b52 0x9760af8ac482f3 0x1442ad826314b5 0xefe2658cae84f7)) (q (w 0xbf420480ed101e 0x202440b834905ea 0x10dc53043ef84c6 0xfbc0ac815b0eb2) (w 0x1dec12e881104f6 0x1c9c35786fb02f2 0xee40ab85a90e52 0x2054028855b04c6))) (q (q (w 0x55c1d2880682af 0x161c0e2850c82af 0x1014205868882f3 0x3074351887b0bca) (w 0x178c1d58ab1108e 0x156c2ce8809102e 0x98c02881570a12 0x1442ad89330676)) (q (w 0xe3a0abc26302ae 0x55c403427b8926 0x14e44098157874a 0x149402b43ab9036) (w 0x98c4778813102a 0x201c54987ed02ae 0x1d621dcc051074a 0x201c1dc815b1002)))))) (q (q (q (q (q (w 0x5641dc43ef874a 0x71410043b987de 0x107c2ac86d10a9e 0x223439185a70b46) (w 0xbd417e87490e9a 0x145c60b84cb02b6 0x205c40a884711de 0x201c131859d099e)) (q (w 0x55c4098539074a 0xee440680510bc6 0x15f21f7c84b0ef6 0xcdc1018bfd17b6) (w 0xdec52043fb89d6 0x17c0cb8759159e 0xadc15a81e703c2 0x17cc34083fb0382))) (q (q (w 0x764425877b00a2 0x1e6c0b58a210a72 0x1624657870e83c3 0x320c30e82f517ee) (w 0x1cf43a588510686 0xfba15ac5e30d52 0x55c409859d03c2 0xee44068263056a)) (q (w 0xe94403884b0ef6 0x78640b880900a2 0x290418980911825 0x2460b586c502aa) (w 0x17f20f0c1e104b5 0x1c7c454888d17ee 0x132c264826f0b46 0x14e402b880d0bc6)))) (q (q (q (w 0x205c1928323108e 0x784028859d1012 0x204c1d2880704c6 0x15e54987ed02ae) (w 0x5ac1fd82b70121 0xc842ce85f315f6 0x1e6c52484eb00a2 0x55c40980570a4a)) (q (w 0x15e0f08a930fda 0x299a048c16b145d 0x5ac2a480911692 0x78631384350f36) (w 0x203a02bc0571036 0xe944038057036e 0x102454981e11036 0x15c40781e11036))) (q (q (w 0x6de31685d680af 0x15c408827b00a1 0x96e0ab881a83c3 0x1ce1cf80731859) (w 0x9ee087894b1441 0x2c0c39a842f163d 0x2fa4228806f073e 0xd6c3dd847508f2)) (q (w 0x204c0ab881b0a7e 0x9ee54987ed04f6 0xdf415ac6df1109 0xebc1cf8bab0e6a) (w 0xe0c5d587348627 0xc4c40d81571026 0x55e54987ed073e 0xdf4409888504b5))))) (q (q (q (q (w 0x113c5c683830062 0x1eec0ab847308f2 0x6da018ca930fda 0x1442f983a500ae) (w 0x10bc50082ee82af 0x14142e683b0836f 0x96c01782b484b7 0x2eac59a8735036e)) (q (w 0x22620dbc1570062 0x1d645f486ff01ca 0x10bc21c8b0304ba 0x1eec1e083bd082e) (w 0x55c1c780310fda 0x2a4c1d2880700a2 0x9ec3bd80571022 0x167c3568bb68063))) (q (q (w 0x205c08f86630cd2 0x7840af83191012 0xe944038051071e 0x2eda08fc0571022) (w 0xf743ac82610496 0x11441b58b0300da 0x39423a847917d2 0xc402c8049023e)) (q (w 0x6dc40981c30632 0x55c2ce838f05b6 0x14440488170f76 0x57c54987ed03c2) (w 0x15c408827b0ef6 0xeaa018c3a5100e 0x2a4c3f680310a7e 0xc602b88110156)))) (q (q (q (w 0x12623281bf1455 0x17345f5802f12a5 0x95c5918be080a3 0x18b45dd405785fa) (w 0x47e04086948157 0x1b320abc3e51355 0x50409841b7820a 0x1b342f78135051a)) (q (w 0x22c04387e90426 0x20c04087d7011a 0x4bc0db408380fe 0x59c041815302aa) (w 0x1f5c0408c7700fe 0x4be0b384308107 0xc209ac5970321 0x3240c84141861e))) (q (q (w 0x2f445a38c510e4a 0x6420dbc2df02f6 0x2d1c0db80ef129e 0x5ee16f817b17a2) (w 0x1e341418a0f0f61 0x21c408582a4836f 0x21f40db8aff098a 0x21ca0dbc78d1522)) (q (w 0x6dc01841bf81b6 0x70e54e87b0836f 0x301c01b81470321 0x51e2248b251242) (w 0x7862498b3d1505 0x78443181470f61 0x28b444784c70f82 0x24a434c89731126))))))) (q (q (q (q (q (q (w 0x2884443819f0d36 0x131443841479006 0x226c167814703c3 0x30f443e8c290c46) (w 0x51e0db817b0f22 0x26409d81530f61 0x20ec0c880650112 0x122c24988631732)) (q (w 0xc141a7834b0bfe 0x178c0ca814705e2 0x188c44d86490e86 0x200c662876f1852) (w 0x5ec3c88c3d10fa 0xdd2044c69b0cd2 0x67c3dc87c102ae 0x250c4478a31110e))) (q (q (w 0x30c05c8863145a 0x64209dc89b016e 0x2220a3c0e101a2 0x25cc38387430276) (w 0x226c2f186990c92 0x30a416788030c46 0x2260db817b0f22 0x17c45cc883b07ad)) (q (w 0x277a09dc1f5090a 0x6440abc0e10702 0x11241aa813b1166 0x28b451084ed032a) (w 0x7d607088c08277 0x188c431813b03c1 0x30f443e8c29059e 0x2ecc13e81c28277)))) (q (q (q (w 0x7840618a21110e 0x200c16780890276 0x5ec61e887d0f22 0x1f32044c7df036e) (w 0x1a742fd413b8186 0x2263c68088836f 0x1e3404481690f61 0x70e4d28b1c8113)) (q (w 0x11aa125c3e70e2d 0x96e24585f91222 0xeda12ec4a911f1 0x287c5fd427b8736) (w 0x6142288a24851b 0x2f7c39281910516 0xa820c2c0fd035a 0x40c0c842a58586))) (q (q (w 0x146452742b58216 0xda41db42c383aa 0x42e0858103171a 0x5c00d8367076d) (w 0x2b1c0858be91606 0x28745f48b0285b7 0x9c3c942df8206 0xbbe63f87a6804f)) (q (w 0xcf2187c2f3114d 0xd9a189c0ed18b2 0x13ac57d81bf169e 0x140c01c81b50a4a) (w 0x2d9c5dd85ab0a02 0x1e920dac52509d6 0x1e0a04cc09902ce 0x41c3c2405580aa))))) (q (q (q (q (w 0xe40c78773098a 0x215a083c4eb0a06 0x114423a431986fe 0xc640e98b8d15da) (w 0xe40838c37098a 0x16ac2808503031e 0xc40da89f11776 0x14942758b67015a)) (q (w 0xe241fb8b6e820f 0x1494275866512c6 0xa6405c81a8836b 0x22cc0da81908353) (w 0x133c05541b589d6 0x2ff2055c1070672 0x30dc43141078afa 0x178c4c843199136))) (q (q (w 0xc6618c8790867b 0x10f455182470131 0xf041de8a290b2a 0x2ac4b58b67099e) (w 0x2662928ba509d6 0x98c20e85a50459 0xcc0178098848f 0x2ac09683830fa2)) (q (w 0x27204cc0ad09d6 0xfa432f434382ce 0x107412384c111c6 0xcc10f83430ec6) (w 0x4dc109821513b2 0x166435c83fd0826 0x30c3d280ff07e2 0xb0442b883902be)))) (q (q (q (w 0x160427584ef05aa 0xc409680b30be6 0xdbc5a7828b015a 0x2b404c85770322) (w 0x149457d80ab16ce 0x14a4057403389d6 0xce292803305a2 0x149c12182b7148d)) (q (w 0xcc43880999442 0x13ac5b380ad025a 0xce5f780ab0a4a 0x2b401987c70395) (w 0x334c055852509d6 0x11445c740338156 0x13ac0e98aed0516 0xadc23b40ab8a4a))) (q (q (w 0x149c1ce844f015f 0xed455989eb1442 0x13ac5b384ff0b22 0xf0a059c0330a4a) (w 0x2b4087812d099e 0x4dc4f8877c826f 0x2645b341378a4a 0x2cc09b882509d6)) (q (w 0x2922019c0330a4a 0xce0198099859e 0x89c0dd802f1749 0x149456780ad16de) (w 0x4de31083e28167 0x8a45148203020d 0xadc50a83a30022 0x14942758a490566)))))) (q (q (q (q (q (w 0x292444e82b5015a 0x149427582b5070e 0x28a452641cb8166 0x140c5fe80ab0406) (w 0x2ae056852509d6 0x28a210fcbe9162d 0x188408387e10406 0x291c05583f5043e)) (q (w 0x2cc0e58abd1776 0xcc056852509d6 0xb0c0c0809c8157 0x174c22a800d013b) (w 0xac41e98413036a 0x166435c828716ee 0x81c1108a29066e 0x18840c481070406))) (q (q (w 0x14944f88a4909d6 0x18b2006cbbb015a 0x32059c867025a 0x104c04e400d87ea) (w 0x80c19b85990d72 0x140c5fe89e10072 0x13ac059800d0dda 0x26429289f11776)) (q (w 0x16f459f400d815a 0x140c14c8559013b 0x24a40cb86490e82 0x110422f82e90dc2) (w 0x2572083c2fb0186 0xbc29284eb0ea6 0x2b45b782270376 0x18844334189959e)))) (q (q (q (w 0x32c26e41b5825a 0xeb458683691282 0x13ac1bd83830732 0x1e8a065c189032a) (w 0x5ac3ce8773020e 0xda400d894109ba 0xdec1c18399075a 0x65429284eb06fe)) (q (w 0x84065836f0062 0x146c0ea82b10166 0x6d40c4800d0a3a 0x13ac4f88bbb1492) (w 0x3604c80ad0a4a 0x219a059c02110fd 0x2ac00640cb814e 0x120c5c7400d8066))) (q (q (w 0x2e3459b40ab8bde 0x15cc28085030072 0x2c5a0c4c4eb0a4a 0x84c2b8828912aa) (w 0x2b4291818917fa 0x1f4c27585251612 0x103c3b2418993ea 0x1d0c15b86af1196)) (q (w 0x15642d58b3f0a3a 0x1fe43e984eb17fa 0x2b4018882705f6 0x119c5af80f2836b) (w 0x5c28e844b0b02 0x1ccc0ea8b77074e 0x41c42c83851076 0x140c1b781970072))))) (q (q (q (q (w 0x6d410a85730a02 0x21e441e8bbb1492 0x62443387a70bc6 0x209c17d84eb0f0e) (w 0x14944f88cd30166 0x27d405680310132 0x9f423185d28073 0x65c083829710b2)) (q (w 0x1214280850306de 0x1d0c32482070ae6 0x2cc17d848b128a 0x146c0558cd081e7) (w 0x84c2b885ab0512 0x219c01c80f317fa 0x1e1c3e988270312 0x334c4f88bbb13ea))) (q (q (w 0x13ac04c800d1612 0xcc05680310a4a 0x2c4441f400d8f8e 0x69c05b825a8067) (w 0xe60cf88a3132e 0x2665cc883b0255 0x27b2055c43309c9 0x156c24985e30d3a)) (q (w 0x874578807a815b 0x66c3a1815b0d0a 0x194417e899300ae 0x16242c58659120a) (w 0x98c2f1815104b2 0x36c24784970ab6 0xb3c3be407b814e 0x2b743bc40f385a6)))) (q (q (q (w 0x28b2083c5311722 0x233a083c1071296 0x5464a786eb0f02 0x28b20c4c6c30061) (w 0x1e22083c10701e6 0x41e006810715ba 0x1d0404ec09d0531 0xbec37089290c92)) (q (w 0x10dc53089a88337 0x7c43ab81b58302 0xbec3ea87430d5e 0x10dc1e241cb9722) (w 0x1d5c2978099043b 0x2b243a186af03e2 0x2e440e587f5095a 0x269400b41cb85f6))) (q (q (w 0x30243d4816b022a 0x26457d85c70b9a 0x4aa10fc4ad0a5e 0xe741e28b2b143a) (w 0x155a110c52f086e 0x1d9a114c15b00be 0x30c17d8229036a 0x72c3fd821f10b6)) (q (w 0x6d41a88828836b 0x1645088be28397 0x30c3ee836f0782 0x10dc1108825033e) (w 0x14bc1a8882d0eb6 0x69c331867f17e6 0x30c284819f1992 0x8861a887ee843f))))))))) (q (q (q (q (q (q (q (q (w 0x156c0da82f7043e 0x41c00685310396 0x87c41b8220843f 0x3429881cb036a) (w 0x14bc10e421f820e 0x2fcc3ad88610256 0x20dc17880390cfe 0x20ec0e5819f0ab6)) (q (w 0x6d410f8823095a 0x8760068531020e 0x228c0d389fd1315 0x6043ad8bf30cfe) (w 0x6d441184ad043a 0x72c0cf821f0ab6 0xd440068531020e 0x72c61e87ee8397))) (q (q (w 0x41c298800d036a 0x41c1128030820f 0x24bc33f8c14820f 0x41c13b8020836b) (w 0x1dbc2458bc4820f 0x19a4494822d08ba 0x1e44637829f0d36 0x221c0cf844115ba)) (q (w 0xd4441882fb10c6 0x72e13b80210062 0x10b446e8b2b0215 0x2b1c20683db0b9a) (w 0x72c438839d12be 0x200c0ca85090a5e 0x5d424e81c28217 0x24643538245086e)))) (q (q (q (w 0x239423380b7053e 0x2bec18b81908387 0x12b40e185cd089a 0x14bc56e87910f62) (w 0x70e61e883105f6 0x72e0cf89190c5d 0x8760e5848b041d 0x84085819f0385)) (q (w 0x221c018880304ee 0x6440828a5e8217 0x292c1838a19120e 0xb2414181950f62) (w 0x14c400681070216 0x42e0448830820f 0x18e401b82b50269 0x11da09ac4490972))) (q (q (w 0xe7420685cd0546 0xc6409688710a5e 0xb3c41882d30062 0x87e2e68afa8387) (w 0x21c4110c1110785 0xb3c3c881c315aa 0x21f41128a2d05a6 0x1e4a0e1c107001a)) (q (w 0x3cc3c28b91025a 0x8843fb42298f12 0xb4c08385310ef2 0x119a121c2c9059e) (w 0x215c25c8099043e 0xb4c5c8822110e6 0x30c05b852f059e 0xd0210fc2c90062))))) (q (q (q (q (w 0x52437d818d0c7a 0xbec54586a90d5a 0x220c43481111112 0x2fc0af82d3043e) (w 0x87e16480310172 0x20e45c8811110a5 0x6fa122c0311082 0x44616482d30222)) (q (w 0x52437d82c50681 0x220c54586a90d5a 0xc40888b9105f6 0xb4c164824502be) (w 0x24642a38bb28223 0x2fc44e342478d4e 0xa0414d869912e6 0x46c12383470012))) (q (q (w 0xbe4179827104c6 0x16c02e815f124e 0xa041ea4009840a 0x1ab45d981e5068e) (w 0x199c334891912e6 0x17449382630cc6 0x9c4102800900b6 0x444583886902be)) (q (w 0x342848245043e 0xb4c0e181070a62 0x2612182c90062 0x41c00482210c0d) (w 0x8a416482cf05a6 0xb4c0e1800d0486 0x7a2004c2c90062 0x2a2c1a389c7007e)))) (q (q (q (w 0x98c0cf86a70cfe 0x44625c8aa0807f 0x796297839d0819 0x4d4004800d0806) (w 0x30c05640098012 0x20a44118833033e 0x2408383c2815b 0x24940184009859e)) (q (w 0x87e188803083d3 0x1e92004c0091459 0xc8c337422182ca 0x21ca114c27f05e6) (w 0x2b22121c8251722 0x173446e42458e7e 0x1e9c09a810903ca 0xb4c164812d10ce))) (q (q (w 0xc44138b9110fe 0x1fe451682c9059e 0x41c0e1800910ea 0x1cca004c00d0a62) (w 0x1d9459484391656 0xa7c48c86a71196 0xe740598a1d05f6 0x67c29580c314de)) (q (w 0x4b656e8786820f 0x16b41fc4107820e 0x21642eb8af315de 0x1f4c004852b020e) (w 0x1bba083c00d10ea 0xd24353891913ce 0x1e1c2a6815b05f6 0x27c46088a6f0896)))))) (q (q (q (q (q (w 0x23d446541358b3a 0xb4c30b41c38186 0x70c123c78703cb 0x216405380db05f6) (w 0x1d9458b8261026a 0x14ac2128439085e 0x16cc28c8592826b 0x28463f822b0102)) (q (w 0x2860b387d3156a 0x284139831f081d 0x1f4c00683bb071a 0x2429580a70882) (w 0x474073832c8143 0x28443d380a100b2 0xdcc37189730cd2 0x1a4c34c869b06de))) (q (q (w 0x70c14f82e90eca 0x110417d812d0186 0x142442c80a701b6 0x219c09a81d9107a) (w 0x3443a819f020e 0xe044bd40a18012 0x44a096c3c50e66 0x1bbc14f848b016e)) (q (w 0x1d9446586a71232 0xbec3d380b5025a 0x304453787870a9a 0x167409a80a113e2) (w 0x21d40cf80090a56 0x2860838867001a 0x24050878d104d 0x28429887f88143)))) (q (q (q (w 0xc1c52587a68143 0xa0c3e982ef1432 0x41e05080310592 0x1c0c52f80df184d) (w 0x18a408382830592 0x14ac0508031061a 0x27d400440a18012 0x15644a340a18142)) (q (w 0x1d0c4a28b3f0916 0x10d448c86490d4e 0x2ba083c2fb0bc6 0x1ed2051c0a10146) (w 0x117407684c70d1e 0x246446a86ad189a 0x170c13f86630cd2 0x57c06186310242))) (q (q (w 0xc4c3128bb2815f 0xfe2089c6ad0d36 0x2acc2d686eb06fa 0x113c5b381d30a5a) (w 0x18a4050852b0b9a 0xe7450e8009175e 0x17740518520825b 0xd543758b2b0b5a)) (q (w 0x14ac1ce8a1d025a 0x28e0048baf0c52 0x28c41284c50141 0x28e0048baf0c52) (w 0x2e642e6852d1501 0x30dc10f412d83ea 0x74e4f88784826b 0x6fc31b8c37098a))))) (q (q (q (q (w 0x30dc44f8772837f 0x28c56e839d0142 0x2b6c21c87708457 0x2014057805900be) (w 0x8ac44488530266 0x187c050852b001a 0x11b41388009175e 0x28c11280311526)) (q (w 0x3444f87a2801b 0x28429581bf073a 0x28c0048baf0c3e 0x232a006c2250062) (w 0x14843b185810a2a 0x280c19083a11652 0x1c6c0ea8afb0b9e 0xbec3d280b5025a))) (q (q (w 0x21cc0e987f70bc6 0xc40518baf0c3e 0x14ac2ee82d1044a 0x13140068ad50012) (w 0x22e406d40098142 0x384095400d814e 0x20ba050c1110c72 0x244c4c340a385da)) (q (w 0x4b61e78ad2815f 0x6da065c0cb10b1 0x2b5a099c19f0ab6 0x35c01841bf8896) (w 0x108c6028b4281af 0x444e241d3885a 0x896080879883ab 0x1284115c0170add)))) (q (q (q (w 0x8aa12dc4b1193a 0x604055422b8036 0x29145d4822a8157 0x27b2139c1810156) (w 0x9de24b83711336 0x752143c3070061 0x12ec11541d5802e 0x30dc42b4297894e)) (q (w 0xac631381068547 0x32ca159c42d0455 0xc215bccc50dee 0x22f456442c185b2) (w 0xa6422c86008587 0xb6648c88a91376 0x32bc16583ff1199 0x18046248c3b092e))) (q (q (w 0xf8416542ef8ab6 0x16da165c5a30b52 0x23fc11e82030afe 0x8f621a8b2d131a) (w 0x168c35b821710f5 0x1c8c47e8c171716 0x1cfc55388bb0e0a 0x261c46287370e7a)) (q (w 0x156c2c1833b09d2 0x12b441d42178bc6 0x22a44b082d8860f 0x40423a42d98ab6) (w 0x106c336410188a2 0x156c4f688c50e6e 0xc362f184e90b06 0x18ca188c47b0f65))))))) (q (q (q (q (q (q (w 0xc3424a84d11202 0x160c2ad84e9098e 0x157c0d286bc863f 0x2c0c20a425f84be) (w 0x32a40058676865b 0x24234806f13f2 0x1be066837f0a72 0xaec15e833503ad)) (q (w 0x3365b986cb0516 0xc219bc0f70f31 0x96c26f42d785ae 0x18ac0bb8b490f1a) (w 0xd061e6844682ef 0x1fea0bbc1770f31 0x1ffc3f8830d1442 0x131c24980090ffa))) (q (q (w 0x1fe43c68803098a 0x1fea186c2cf02ee 0x2a8445543439996 0x22ac58188ea8697) (w 0x1fe43db84b7094a 0xd460bb830d0fea 0xd6e0bb88ab0ff1 0x1b2c1ad84491241)) (q (w 0x20ec3fc834b01c2 0xc343fa817706a2 0x1bfc10d41778f32 0x160c330866b1262) (w 0x5dc6058804861b 0xd2e251834082ef 0xfaa1a8c9cb0061 0x2b04365435b872e)))) (q (q (q (w 0xb7e49182de86eb 0x13d21becac10f31 0x1ff21c2c55f1932 0xfac3cc43878012) (w 0x38e07180308713 0x1e621c7c7ef05f6 0xb4c5ae43978a66 0x1fd461b87790733)) (q (w 0x20140bb87ef072e 0xe6c0a780308737 0x18b418f8342829f 0x243fe87ff0fe2) (w 0x200c23684cf02ee 0x191a0a7c805029e 0x53c455434385f6 0xe6e4eb8030829f))) (q (q (w 0x1edc1cecbe9134d 0x2d5a1d0c7990212 0x77c14c43a385a6 0xd141a4822f15c2) (w 0x45c5a882be83bf 0x45e0b882d301ea 0x1fdc2b18b5f0351 0x9e417d899111e6)) (q (w 0xc413e85d10382 0x4140c582bb057e 0x178c3ff87f10076 0x6a647783210b06) (w 0xbc4117ca190061 0x1fec2ad8393067a 0x1de40d480cd1442 0x1e644778321022e))))) (q (q (q (q (w 0x1e3c1f640cd8ffa 0x1a3c4548723128a 0xd242b186a70d56 0xb2401882fb1322) (w 0x178c3ff87f1019a 0x1ff447783250646 0x6a61538030819b 0xc213cc2ab0061)) (q (w 0xaa401841b38366 0xa9e164803084fb 0xc206fc0df0061 0xa0c01840cf819e) (w 0x6be0d780308507 0xc20ddc28f0375 0x274c01842a98636 0xb2614789b68557))) (q (q (w 0xc218dc9850061 0xabc01843a592ce 0xe9e4e68030855f 0xc21d5ca6d0061) (w 0x29a401843ad946e 0xec655c8030875f 0xc21dacaa50061 0x2a7c01843b995d6)) (q (w 0xf0e59c80308777 0xc20c5c18b0061 0x26cc01843c58efe 0xf4e5c38030879b) (w 0xc21eac28f17d5 0xca4018406b80d6 0xf6e1478c6a8653 0xc21eec28f18c9)))) (q (q (q (w 0xa3c63743e398f2 0xfb6483803087d7 0xc21f7caff0061 0x6e401843f192fe) (w 0xfde57480308373 0xc21fccc530061 0x6f401843fb8c2a 0x34e0698030837b)) (q (w 0x9420e8c28f03a1 0x1bf40184251851e 0x516147814487fb 0x122150c2a10061) (w 0xa3c0284049851e 0xffe4e4803080a3 0xc2029c0530061 0x9c01844018c8a))) (q (q (w 0xb1e1638030804f 0xc2147c28f0ced 0x2aa401842a5854a 0x100e004885c8063) (w 0x4a406480670e35 0x23f2033c94f024a 0x28a204c4e90b06 0x3fc38d440b95a2)) (q (w 0x10463d2840d820a 0x104e25284b70455 0x181a20ac0bf118d 0x1abc019441f8672) (w 0x28d40f681d6885b 0x2a2a0f6c129057a 0x108c15944319042 0xa6446882ee8567)))))) (q (q (q (q (q (w 0x1c344d181a50b7a 0xbbe17d82d90e3e 0x19e408c88a10081 0x229c000868b008a) (w 0xbbc59f87430c92 0x30c2ad834904a6 0x1a9c4d181a509d2 0xbec16c870d0cc6)) (q (w 0xbfc0d289a28003 0x2464454809c8083 0x27600c82de808b 0xd5429983170f41) (w 0x36a04ec09d0892 0x15c461040a7814e 0xbec585411986f6 0x10e45fc8b0e85b3))) (q (q (w 0x2a2c46588710ec6 0x6ec14f89190d4e 0x144216fc7f7032e 0x2f9414f838d03b6) (w 0x1d0c2d783490c92 0x181443886a70e1a 0x182c43984310c82 0x254c28384e70ab2)) (q (w 0xdfc29c800910d6 0x76e42b82d90916 0x2dc0ed803505bd 0xb642eb87f70012) (w 0x215c29c837f0092 0x2c0178ca8806b 0x2401a828f160a 0x2e42b837f0a72)))) (q (q (q (w 0x1af40e2855d1769 0x160c01acc3f04be 0x20e443682630452 0xfa42b44049960e) (w 0x76e17d85ff167e 0xa3e29b8b9b0781 0xbc417d8bff10e5 0xc8464a8b3e85b3)) (q (w 0x70415e82bf0506 0x160c2f1833b14e2 0xb0c60b42df8ab6 0x1e9407a80668587) (w 0x2e82033c2d30442 0x364037422181b2 0x1be5d384490162 0x882177c24f18f9))) (q (q (w 0x25c2da406f80de 0x1445d0409789c6 0xb61bf8071005a 0x4640348a3b002d) (w 0x173422583d506d6 0x2c423287391076 0x14f2028c53706fe 0x7541ea836b084a)) (q (w 0x14dc1bf80b1089a 0x5c212827a80d3 0x1e40f788f68233 0x254c28084390b5e) (w 0xda41b683bd076e 0x2c40348ba101a2 0x12dc252811900de 0x1a61bf853700a2))))) (q (q (q (q (w 0x1294034802d051d 0xb629b837f00a2 0x75408c81b907a1 0x250c5d081bf0b9a) (w 0x34c29b80b101c6 0x752016c37f005a 0x10c2028c44d0896 0x197c2d4406985f6)) (q (w 0x34615a83b080df 0x1e640b584351695 0x105c0ba84dc81a7 0x2f141bc41198eae) (w 0x178c0bb87ef1322 0x13245e741b9895a 0x1fc43ff81b90ac2 0x1fdc26584cf08ae))) (q (q (w 0x1d0c17641d5872e 0x7be2f1864916be 0xc940dc84c904dd 0x75414c894d04fe) (w 0x1ff42c181ef0996 0x1fbc1cb87f70012 0x6e63ff87f102ee 0xdbc2818aab0ff5)) (q (w 0x11ac0a281d10b9a 0x16742f9817708ce 0x1d5a0a2c417095a 0x2dc0dc815b178a) (w 0x5dc3f78401028a 0x137400487fd0b06 0x27c43bc84ad02d6 0x6e629c87fa828b)))) (q (q (q (w 0x1c8c0f881190b41 0x1de43a1873f0d5e 0xc9413781170bfa 0x187426484cb0642) (w 0x5dc3f787f10eda 0x160c2f183970fee 0x45e25680090ffa 0x1d244548ac90371)) (q (w 0x2e5a08bc145022e 0x34c40141198c4e 0x74c26e40d3822e 0x12b441d816b0062) (w 0x34c1c782fb037e 0x34e0bb87ef0f6e 0x45e08c82b309b5 0x18842558137826e))) (q (q (w 0x34e3cc80d30042 0x34c3fc83971155 0x11e023867481a7 0x169a0a2c1770fdd) (w 0x1aec47e41b984a6 0x17a430e82010b72 0x7461568474837f 0xbc5ad41d38b9a)) (q (w 0x7561c1853912ea 0x1414581802f0ea5 0xdac1c1850103aa 0x744228844f06fa) (w 0x7463db853903a6 0x1d5c133815b0199 0x242438bc51006 0x1de4066c1770fde)))))))) (q (q (q (q (q (q (w 0x5ac3fa80a717de 0x34c16a814f0ff2 0x7460e887f70f32 0x53c16a84bb0741) (w 0x10fa0e9c1d101a6 0x22a411141d58b06 0x886053844111aa 0x26e43bc80c30801)) (q (w 0x1db4192826f17de 0x1fc41108749115e 0x11040e8848b09de 0x29c2f181770fde) (w 0x132400487fd0b06 0x34c3fa85390996 0x88442188028443 0x303a110c1d30ff2))) (q (q (w 0x128463042238a72 0x74c3fc81d10962 0x8941ba879884f7 0x23841e982210fee) (w 0x128413d8b03117e 0x7443db82a70962 0x74c3fc82210fee 0x20140bb82c8844b)) (q (w 0x122c06987f50966 0x1de40e987f903a2 0xe0c5ea4225844a 0x108c45f80f10d96) (w 0x12c4250827b1606 0x8843fb822511d2 0x1edc0e881d30ff2 0x318407e88be81e3)))) (q (q (q (w 0x13720e8c4b10942 0xcdc09183890766 0xdf40e8817d16ca 0xc245a689148247) (w 0x28120e8c0f101a6 0x184a0e9c14f0c1a 0x6b40e88a4d0baa 0x2d9406a839f01f6)) (q (w 0x3c45dc81d30296 0x48c3fc814f14de 0x1b2c2ea81ac81ab 0x32f207dc30903a2) (w 0x2ac43ab83791262 0x1fe43db838d00e6 0x160c07887fb0246 0x1cc07d860e80e7))) (q (q (w 0x3543cc80f7095e 0x5dc3f780090ffa 0x1fe40a78a6f1006 0x53a039c90d0246) (w 0xa5c0a740d594de 0x48c3fc879906b6 0x48c3fc80d500e6 0x1284086889e80e7)) (q (w 0x1edc3cc816b09ba 0x35606a87f9086a 0x22b41c2876d0601 0x1abc38e874d0d3e) (w 0x1c4406185cb1622 0xa3426b87131262 0x160c2608abb0436 0x228c46a84e9061a))))) (q (q (q (q (w 0x288c1c2890481f7 0x8c43b684c1098e 0x1abc49888bb0e46 0x1ffc37f86f30df2) (w 0x3c43fd84e90fe2 0x6e4482410d8b06 0xe143b684c709a2 0x24c4388871d0e9a)) (q (w 0x130455d821b01f6 0x1fc43ff88a3021a 0x1fec27480d30fea 0x86a07dc58301e2) (w 0x160c07d86f50e1a 0x53c3fe85f309d2 0x1fec3f887ff0012 0x354401846d01e2))) (q (q (w 0x1cc3bc80d30fea 0x57c0a240fb828a 0x3ee039877901f6 0x1cc3bc8b450199) (w 0x1ce40280fb0ff2 0x1cc2458217070d 0x3c43fd87ff100a 0x1fbc06a880308da)) (q (w 0x2d1426f407382ee 0x1fe403984b30c42 0x14fc11e407381f6 0x3c406980090c4e) (w 0x35425884da81ab 0x34c31382d5086a 0x122c06640d580e6 0xf1c0b58c811372)))) (q (q (q (w 0x132c13b87990722 0x1ffc2f187e30992 0x243fe84410fe2 0x200c2ad81770fde) (w 0x29c07887fb01aa 0x34c3fa80730fee 0xb4c07a82de819b 0x200c06687790f32)) (q (w 0x5dc3fe87ef01aa 0x29c07887fb0012 0x34c3fa80730fee 0x3340a787f8819b) (w 0x1ce069807305aa 0xc4a066cc9717b1 0x1382069c6830c76 0x3562c189311176))) (q (q (w 0x11a078c2cf1441 0x11e286850b04a6 0x1e443a78a7b1975 0x69c210821881f7) (w 0x99412688d51146 0x198c2e085c304fe 0x30c662863115f2 0x57402f821f033e)) (q (w 0x43642b85f30e16 0x48e05f805d11b1 0x19ac34287c101a5 0x29c41bb41458d5e) (w 0x1ad4248891d0b1a 0x1114191825703ba 0xc4c2608281014a 0x48c06983450692)))))) (q (q (q (q (w 0x1a4c49888d900b6 0x46c48c86a71252 0x57c14f869b0cd2 0x48e3c68824814b) (w 0x52e20f86231855 0x5fc5be85ed0af5 0x12ec0a5810d0ec6 0x29bc03387850972)) (q (w 0x219c18a862300e6 0x43620f87cf072a 0xc5408689e31215 0x43620f86230f9e) (w 0x10746628a990b4d 0xd611480348297 0x21ac4348049043d 0x29bc43880730012))) (q (q (w 0x43441280670f0a 0x2f6421687288093 0x57c24884d1029f 0x52401e41778b06) (w 0xcc35386a911aa 0x270420d84190067 0x1265108048807b 0xce0af80c30065)) (q (w 0x97c0e284c11209 0x2c4348229187e 0x270420d84190066 0x1cc131883910da) (w 0x2094033878502be 0x29bc4388583021a 0x21a2019c00910d6 0xf9445187b90016)))) (q (w 0x13445ec814f0e3e 0x20e4436803302ee 0x19c3c2815f00e6 0x21c42c1810d104a) (w 0xa9c004886b14de 0x332c434400b8092 0x21ac2c18a870067 0x498012))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1393950400152372492960359319968799113720627225),(4,231),(5,1139528364743991382),(6,1531277205459083284),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,657604719426961424),(16,16913277052),(19,138546787024920),(22,16175112405),(24,120960574963764),(25,140751850471510),(26,1260141845572785702853210227296463651527270436),(27,120960574963845),(28,1032506372676074090985997901865),(30,10323081998931263374205262501300069435892744527892),(31,8437762201608271202782193664729120),(32,4612194981816908029997),(33,15348082927576656674823),(34,126035128867268016761905172),(35,487303127007551872439725161050508020252712),(36,5192826731027781059460056836546580),(38,127557309071495),(40,117112150016204),(41,92918665748532),(42,14227767320),(43,37783433323410446352719904),(49,779215654939140231),(51,14362550358),(52,309519165370242854677112946708),(53,6789122479187865673780),(55,500916249433715984838396036813523138248748),(57,1376296),(61,18777495625971922452900379875065798681),(62,1207015830378881028),(65,1026908135946821732),(66,1062970472298815621),(68,1581168),(72,1153045213625295007),(75,633898146676441620064442130569),(76,120960574341233),(77,62870046294216368882516103),(78,15101255893),(80,1139528917520007281),(81,4237311749177297981555786200275051154778791982),(82,1182079707975908070284487773820257349153267732),(83,8322211925),(85,1153045214430601361),(86,41875306781559091843070366139881431065),(87,1607853794032132188),(88,15369674915),(89,16912449632),(90,14295490707),(99,2535563671855190409825249164050436),(101,1139533865390080096),(102,11843318662557933772841),(103,10000425012),(104,8855405535416093278260),(105,435607954788752551007933974169184330989574),(106,1860048775423705126),(107,10268876852),(109,16912449623),(110,66498779121451116113633428),(111,10000310324),(113,14295408692),(118,1441187618040913952),(120,1876161),(121,12415664152),(125,911196410071675537309932265496),(128,14429708435),(131,765124324423195948499841065013),(133,16107044928),(134,1139528366422294614),(136,139102651064468),(137,582581026488277597285617794656410508771332),(138,1126023616599310495),(139,140752589652186),(140,16175079644),(143,8892267487368991350926),(145,132505513148480),(147,548888),(149,80273342496881),(150,419248647384176214040378803629365930401798),(151,112710613344391),(152,9224227824150620029087),(153,309521886228262389716424663060),(154,564538440425052069116923682841),(155,140754468741340),(157,4612122914324513988633),(158,1153045214430470293),(159,66800826099900788803485832),(160,12953559092),(162,589386673867261185762188627655140204290066),(163,131955690741894),(165,279807697917419890052939546641),(166,68007944116079295816859781),(167,153825908883381830614716773283077590163488),(168,68009161731797498180190272),(171,14430150789),(182,10671562897),(183,37783101291024319976538153),(185,477902286077402023408285507729),(187,153825244208536713275166265248577285857305),(188,13208377720165357707305),(189,1581209),(194,1080982120418246809),(195,586852192503846489082196140073),(196,8412580081109591834676),(197,12751790132),(198,10330568516987066195975),(200,131951194325124),(202,1966243),(205,12581242467601325924372),(208,30528513107957241534947333),(211,15385071001762416369684),(212,846777896962129972),(213,107599010140683813456879657),(215,125905424130100),(217,101166680678452),(218,5192923322689352590774260505673736),(219,309521886043794948979329105940),(221,774711505958502453),(222,68915560921586090655121460),(223,63477898173746689206588640032519995436),(225,210469453936931386624741416977),(228,1324083581899038726),(229,126038634221539773659914281),(234,1612406871682768979),(235,1035923583082487942),(237,7708216907519667890909367100678188),(239,3568538477255042852988783921808678113652244500),(240,131955757547617),(242,15033639008),(244,9334881247200346013720),(245,7932829618957179732100),(246,576949578330818604807574724758),(247,51343966918200530299349478621498015797),(248,11806425149670160539665),(249,959356339216719933),(250,14295908485),(255,18611342099260499994968268333807779889),(256,1769972931565568044),(258,279803767727882993844539785224),(260,8301967182756440096913),(263,126035128835757662777286697),(264,12886237208),(265,102266259734690),(267,309519165886922851918522531905),(270,126038375570805974517588009),(271,8412152194057900466201),(273,16980418785),(276,3726535069304258691113),(277,131956026753228),(278,10330469437794794242065),(279,12617556020),(283,1612345298024652847),(286,5192920853160968417173928217837772),(289,623986464415239727803475075113),(290,1909594969065955388),(291,15033171992),(293,4132561619850535206916),(296,9297843628468399939605),(300,563009331411771440),(301,131956496638158),(302,123709353992340),(303,34156213151735781605679149),(309,9445602261633315635345),(311,309519165997544756919495245870),(312,876630),(313,1153053461103476881),(316,828760198978109492),(318,846777896961998900),(321,1466420),(322,76171182117838041390915780),(323,103915527094324),(330,1139536614907355324),(331,139104328851662),(336,101166211055668),(337,529902414494705247877689942041),(338,106114013380660),(339,1515572),(340,16980090932),(341,12617809972),(343,846777894210412596),(344,93398411940832448747151413),(345,131956496613585),(346,131955824976004),(347,34155733486817281222803473),(352,12416524340),(353,4612194981816908103740),(354,1012719580152844817852717539348),(355,864775251162202164),(357,61146779985817524549330004855967055916),(358,1335320),(363,12953526324),(364,633896635039470614642577350709),(365,70125999540869944216666244),(367,55616122288507137643290689),(369,1080969473349263401),(370,31133566403653505653219348),(371,1085495067304034440),(372,25692699239116721896062996),(373,1139542662221308052),(375,13577312601638340780073),(385,139103657795686),(386,106115557081250),(387,15101239443),(389,9335178530961013194914),(391,11363577191111498047513),(392,1135025316550819964),(395,15101239429),(396,623994323171112632275012427829),(397,139100570034228),(399,309519165886922851918858076226),(404,101165137297460),(405,869299742987010207),(406,539806844529100956085009957009),(408,7895918115861831000198),(413,13245325257006199382081),(414,4612172442924828983328),(416,9445872508401713119451),(417,4612100396326712680468),(421,9445872508401713111253),(424,846777896961876020),(426,14430126215),(428,633883637574033570398586331237),(430,80273342496835),(432,59485103001838242485684987619474292740),(434,196820165517379),(435,887298196832829572),(436,896305396087570564),(437,950348591616016516),(438,124804368744580),(453,1026937276964839556),(457,4612194981816908087344),(460,1974425),(461,12751913012),(462,118211191521430),(465,97866803740807),(466,11007066164),(467,828760199582089268),(468,37480722248663321169739820),(469,101166815035444),(470,6789203547829985910836),(471,8449437545956878884916),(474,106115489890356),(476,1026924080677584948),(477,118210453299252),(479,2535563671855522725962894901887020),(481,7859141735599918301236),(482,14429511732),(483,15053020595190753755202),(485,923326993851793540),(486,125906430828596),(487,1387177408666705956),(488,932334193106534532),(491,986377388634980484),(492,968368488757584017),(493,8264825944947502260245),(494,711652309712936981),(497,684629065969598488),(501,8855121764102300934165),(502,103366442246196),(503,12953223220),(504,139100570148916),(505,117112082899092),(507,2097204),(508,16175079476),(509,1139542662422634548),(510,1384500),(511,950360687451996212),(512,1900596),(513,14227914836),(515,1139536064882180192),(516,108210888641608759284252750),(517,34897589233779443760299203435465136777009732010037),(518,963857741566214230),(519,774708207021113489),(520,117657878691926),(521,131956228137166),(522,11363433067675876794373),(527,117660697698390),(531,711647912471830561),(532,9445746396615620690065),(543,1612406871481442387),(553,2398261396959851085841),(568,7121298999747529801873),(573,118210453455007),(576,15237452008780970213426),(590,1013430326977495200),(591,16778936483),(602,139102516822221),(606,9298167940976609992911),(614,118211795386437),(630,15436906723),(635,13134536697925339521029),(636,13134644792563807584292),(637,2398355975300804952081),(638,131952201113712),(647,7708078290577981584557795260669972),(649,13208837135160199463015),(651,37783101291024319976538160),(655,3209972179399069605907),(665,14430150815),(672,1974441),(677,10330559516384881221654),(681,1837526927922528322),(682,37783101291044111387181097),(692,13429734148748914294828),(693,1035915885494321254),(698,139103590523025),(710,33551491928950896100589612),(711,34156213174254881468891184),(717,131407076245678),(738,15435874328),(741,123314603042287727034376258),(749,37783101313563211451580452),(757,711647910324084761),(769,309521885785527021148983107625),(781,1072075721021279122924192833544),(796,16980287635),(797,1823994134176776196),(798,1842008532686258180),(800,15385147558008749203476),(801,117112081981461),(803,4612100396326377136148),(804,3547445),(805,1860047126156558406),(806,1711436585126035507),(807,3252489),(809,3318029),(810,3547409),(811,1751958533056086060),(812,14352044320389790793794),(820,3514649),(821,3547417),(825,3350817),(828,3252519),(834,3547433),(835,14794766178158820032578),(836,14942340130748496445506),(837,1783483730447679532),(838,1819512527466643500),(839,1842030525603495980),(840,2398355975300804935697),(843,1787965337157812228),(846,14056905428455328612372),(849,115154353777909426801123369),(855,3547457),(856,1860048775423770686),(857,841829452995864751357164568580),(862,34156213174254881670037540),(866,15101173920),(867,11806353092076122742801),(868,80273342496875),(870,1026900988382969956),(873,954843394345042004),(876,2941269),(877,2150190453584585897409895756611588),(884,139102919499972),(885,864771401797632064),(888,1134987379439861884),(893,3514721),(898,3449189),(899,3481957),(909,963850593599782998),(912,34156213174254881468710950),(913,3481969),(914,828750302635278469),(917,1860053722890649650),(918,1035908187637710950),(919,684627416702812184),(920,118209849376915),(921,1008886589873487968),(925,1085491220019675281),(931,128107332632660),(938,37783101318059662709923844),(943,10671562900),(955,7933045796687095840900),(966,1974465),(976,86871217586308),(983,279807395833728110513388732462),(986,123314344747336099095494722),(988,13134545706772720951337),(990,1044961022799282309),(992,10920936384940078211079),(993,250084442072927238925756735520),(994,14942245541958624911366),(996,16175079593),(997,1135039062526656665),(1004,131951664201840),(1005,51177427936563469212387987541813526534),(1009,4612194981816908169281),(1010,8449437544858776813732),(1029,15089828501747556081668),(1036,14056927926662725967904),(1051,4612194980714644938793),(1053,14765695123),(1055,122113314206249757130006560),(1060,117112082825369),(1062,15089914069593136472110),(1085,1819512527936544812),(1094,15385147574503235821645),(1098,15089945617330784911409),(1105,3416421),(1106,34156213174253781957345348),(1108,3416445),(1112,1265559329550417942),(1114,138003474981012),(1117,3383679),(1119,14430101654),(1121,309519165960660268824102510624),(1124,141295566454848),(1125,11806208974137992618001),(1126,1612349146651205702),(1127,1013411081497002131),(1129,196819494412367),(1130,3416405),(1131,1974497),(1135,3449173),(1137,29319845709414273399390228),(1139,4612167959117216260137),(1141,14430150854),(1142,1855518784765689888),(1143,37783101291024319976439840),(1144,4501500985682430394400),(1145,4612194981816908087334),(1149,1153054010859290784),(1154,262470492037476332793191841836),(1156,267425577478387965482737369108),(1159,30528586917451534510006291),(1163,105015844151461),(1164,3416373),(1167,30528992889958886600376340),(1168,118211594150023),(1169,14295867539),(1171,279804976653788186213557207060),(1172,3514709),(1173,108206793811227406198693986),(1174,10805780576),(1176,3383655),(1178,118209849376918),(1179,12416393268),(1180,15384967400829514850324),(1182,12349366422),(1183,37783433282875301464145940),(1184,1017935026518900883),(1186,208915598639164),(1189,12415565848),(1190,4612100385331395133472),(1191,101165808427141),(1195,1896106156053831718),(1196,32040223973969267557703684),(1204,139102919516319),(1205,1139538264443338957),(1206,138549270880380),(1207,10805780544),(1209,3481897),(1211,106115691118616),(1212,118207701770264),(1213,1044949475913769093),(1214,32039744295566358048260140),(1216,10920927384338698674214),(1219,1711436585461653596),(1223,37783433354935644885319712),(1224,37783433354935644281241632),(1225,14020088513050473668653),(1226,88521356894224),(1228,9445602261634255175839),(1230,4706086072895540145821421006397460),(1231,1531291499445788692),(1232,1531274456545517588),(1234,123709823770784),(1236,4612100396326712680473),(1239,1950085029682266120),(1240,7748358370276404903083675552161841),(1242,2629913),(1244,37783433354950489835978772),(1246,14610298737421724516418),(1251,89464680070542517336350758),(1261,27808430166941764950343700),(1262,1265558230038773780),(1263,118211795779732),(1266,138550881255488),(1268,14647097636781151133702),(1272,1900697),(1273,120960709206178),(1275,1000352269719303060980098236441),(1279,32644723813277031559643172),(1282,2097305),(1283,1020100375804530819952653279273),(1284,125908511531156),(1285,30528513261094473681895444),(1286,15237506057473787895815),(1288,10330568516986596392967),(1289,105565935476894),(1291,1607853794636169276),(1293,14698602694),(1294,14430027923),(1296,1876152),(1304,9298240002968560173204),(1305,4612194981816907989030),(1308,1387141674538803220),(1310,9445602261634255175840),(1311,1657386792527913008),(1320,1080990368634101844),(1321,1035945576267300947),(1323,15347907264650865221649),(1326,557131355138339993354840629349),(1329,8301827554674377605256),(1330,123709354033348),(1335,2072817),(1336,1612349146651205670),(1337,1080943079768596521),(1338,101167016493119),(1339,828758549442322582),(1340,8855301943827497287845),(1343,6494006103054195196039),(1344,121510330744965),(1347,279807698323486957053413761044),(1349,11806425149670160670752),(1350,125355601207437),(1351,16175079608),(1353,169),(1354,202326246514736),(1355,14905446628855839596585),(1357,279807698323495988993156718633),(1360,120960709206164),(1363,1612345298024800335),(1366,1026918033095172228),(1367,14430126239),(1370,936845490254913669),(1371,125355131347044),(1373,12987016787981436035104),(1375,118210386124864),(1376,14429708423),(1377,968375085223190663),(1379,1044958823038181538),(1380,1711436585461653564),(1381,126035128889805808591347748),(1392,96725429056282854917668884),(1393,10330559509787811454981),(1394,7674638256168252850309),(1395,9335034403677772824780),(1398,108312969494662),(1402,42540427859474804971991535024592814097),(1403,14508622630532926236950536),(1406,14429634631),(1408,14429741119),(1409,981902929958592674),(1416,1824016129711505474),(1417,1783483733065171010),(1418,508963388446498869),(1424,127557107327109),(1429,127557309087877),(1431,269902968640626434002379194434),(1432,8296352310013454361379438493581316),(1434,1761415),(1437,138553499058360),(1440,138555311210687),(1444,140752589545632),(1449,262470491963666838500216782892),(1453,8560320692726688940196),(1454,1974456),(1457,9335178527112722612397),(1460,97868280225945),(1462,140753663467704),(1464,52896666541324006669254792),(1466,118211795796118),(1468,8486358059002610696360),(1472,120960709206212),(1474,9445872506202488479932),(1476,118211795796103),(1477,1603340847884836900),(1478,968382232652865668),(1480,4612194980714980483113),(1481,123709823656096),(1484,14765695109),(1485,132505782591621),(1487,1603336997177827369),(1493,1761427),(1494,36875853429412795251048468),(1496,122406174444903459155230726),(1497,11363649242107862130708),(1505,9335137996365948010660),(1506,15101296785),(1511,262472305979671137239970709570),(1512,101165808427143),(1516,13577312605486631624745),(1523,125908847091925),(1524,14698602646),(1526,1013411081497002132),(1527,1876121),(1529,10920981420936351916049),(1530,196828688343107),(1532,8818588628804915822788),(1536,711652310518341665),(1541,2072769),(1542,16980385945),(1543,16980443361),(1544,2097393),(1547,1720443784716410942),(1548,1860055373164896318),(1549,12752191651),(1550,4612194981816908103728),(1551,13577366650333441073200),(1553,12953329760),(1554,13208837113166678515750),(1556,2097345),(1559,27039040427022260400586103174857123343236390338564),(1560,968375085693083784),(1561,11363649245956354154516),(1562,2150190453584401461496005454520324),(1563,4612122914324849532953),(1566,1843393),(1567,33249260523574189116170278),(1568,1711473419906539573),(1569,11363649248705133256724),(1574,11363487112520941248532),(1579,15101296833),(1580,14905446628856040955950),(1592,8412399899736201928725),(1593,10805780496),(1595,105014904504479),(1599,1008893737839919200),(1603,14094753691269427855407),(1611,3023169),(1621,7342632901535245418628),(1623,2535563671855448907461402672087084),(1624,15369437353),(1625,12987016787981905371153),(1627,19647332235236435579535368),(1629,13577312605487772336145),(1634,10330613552982870097937),(1636,12581165902558564524052),(1637,2097381),(1642,6346409632467321536654)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2696165 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e1406189270065 0x1564024403380ce 0x98c061803305b2 0x4344128a6f10e2) (w 0x188403980670f0a 0x2a2a019c00b10ce 0xa541788a3f192e 0x21c4131800910d6)) (q (w 0x1cc086882514de 0x2a1a024c00b10ce 0x21ac02488690b06 0x209443882630012) (w 0xbac05b8073021a 0x219c537803310ae 0x4f45c240498016 0xbac25580490ab2))) (q (q (w 0x1884537803310ae 0xfda019c00b10ce 0xcc00588670c42 0x2c11188668067) (w 0xd04055822a8093 0x1d8c25984290092 0x1884019815902b6 0x19c3c2800b10ce)) (q (w 0x2e537810d104a 0xcc2019c1af0fc9 0x62c1cd819101fe 0x2e549800a8093) (w 0x1e8a055c1f900e5 0x32c4039410d8926 0x17fc321829c8293 0x2a4c41b8072835b)))) (q (q (q (w 0xc8c12b868e835f 0x3b442683450692 0x6e6004886a81db 0x306c15c81cd050d) (w 0x1e9a0e8c2d10506 0x24dc5f641d39802 0xeb40c841dd81ae 0x3bc49b828307f2)) (q (w 0x7760ac81dd01f2 0x1e8403584270f4d 0x56407a80f901de 0xb1a035c1dd126e) (w 0x1ae035833901ae 0x1fc157814d0285 0x536025809a8287 0x7763a7815f0ec9))) (q (q (w 0x5860ad81610f0d 0x1ccc155891714fd 0x37c06782870102 0xaf41d58c770666) (w 0xa0c3e9839b0652 0x29fc55682aa83f3 0xa1c1e6808100c6 0xeac63b80df07c6)) (q (w 0x8441cd8329057a 0xce414181f902be 0x5840ee81d302b2 0x2dc415c406380d6) (w 0x1fc63b8287005e 0x1fe1d3827d04f2 0xa0c10883e30e5e 0x31fc06f807e8103))))) (q (q (q (q (w 0x3fc040815f0fa6 0x5840ee8063020a 0x56419c828303a6 0x10dc572406380d6) (w 0x642040c08b00ff 0x41411c8081151e 0xa0c19a82b901fe 0x22e06f81428103)) (q (w 0x174c5738b4116f1 0xf441b680090f92 0xf5c0c8836b0796 0xa0c1e182870116) (w 0x22e07f81050212 0x2040458a8f0329 0x2a4c51083b88103 0xfb43d0818b1426))) (q (q (w 0x18c040822f0672 0xcc3d4408b82b2 0x1eac3e487b10586 0x2a3c3d840338012) (w 0x8ec019807302de 0x243d58321047e 0x2a451081bc8067 0x90403f82830f42)) (q (w 0x62c15c81d10472 0xa1c15480210066 0x1e5c141808b05e2 0xce0ac80630102) (w 0x28cc03fca8f0f21 0x1cc15c82610382 0xebc0298c770f12 0x7a439783a70042)))) (q (q (q (w 0x1dcc08280ff07c6 0x8443a780090f16 0x18c03583390506 0x2a3c3b740538066) (w 0xae40e088f30103 0x1d9c0108c7705e2 0xebc18d81b306a2 0x743b4800f01be)) (q (w 0x17ac08280ff0012 0xa0c019805302b6 0xb7c040403380c6 0x1d9c1e28763014e) (w 0x33c1e68761003a 0x24f463b80df01c6 0x241cd83290ed2 0xcc031815b0bd6))) (q (q (w 0x29c2ad807e80a7 0xf14274878513fe 0xf340cb82610f12 0x73c63b82ab00e6) (w 0x1dcc0e0828700aa 0xaf41d580e307c6 0x241cd83290f16 0xa0c02982110e9e)) (q (w 0xcc031806b0672 0x73c53c8a6280a7 0xce40c8804b009e 0xaac06780df02b2) (w 0x2a340a6404b850e 0x1f245b681d70312 0xaac025843b0c4e 0x24f415e83ab050e)))))) (q (q (q (q (q (w 0xce414180090652 0x14c019806302b2 0x2c41b34033854e 0x14e46b81908097) (w 0x14fc105859b0b61 0x18e1b380090322 0x131409a83fd00e5 0x18c30f86f1186e)) (q (w 0x4ac04482cd0f7e 0x1b4c029873306ce 0xfd41e48191085e 0x15040c840638716) (w 0xa045d88a9680d7 0x7cc0d687c3053e 0x1efc3e083cf02be 0x1e3434286490e7e))) (q (q (w 0x1ee40cf87090e0e 0x6440358073043e 0x1ccc1b7835d0d92 0x2439686cd00a6) (w 0x18c224849f0bc2 0x1faa031c3670e36 0xd9c0c8806314de 0xd9a031c367059a)) (q (w 0x4ac044406b859a 0x243c0a2870880ff 0x1cb4200819f0f72 0x1efc0af80090a7e) (w 0xd74364819100fe 0x1ac366836706de 0x18e03180530e66 0x18c035ca9300e5)))) (q (q (q (w 0x30c153827880c7 0x64c166899d016e 0x1b4c24985e306ce 0x2f0c37880530e66) (w 0x6441b68aed00c6 0x20402580628103 0x12e03181910a6a 0x18e3788a6f0321)) (q (w 0xaca040c54300e5 0x424206408b886a 0x2c60b081dc8153 0x29a09ac4ad1789) (w 0x5fc1354143911a 0x5360168a30828b 0x1120b0c0090ad5 0x178c643404585f6))) (q (q (w 0x25e21d809682ff 0x1ca01cc0390439 0x9b4039418985c2 0x65613480728327) (w 0x1ca0d6c27500e5 0x151403941b38a76 0x73e1688072837b 0x1ca0e8c2dd00e5)) (q (w 0x1dc039407580ea 0x7360e6807280ef 0x1ca0d8c1b100e5 0xb04039407180e2) (w 0x1ce0fb807283a7 0x6ea0ebc1d903ad 0x76403c41bb83b2 0x76629b819080f3))))) (q (q (q (q (w 0x140466585af076d 0xda40c8804b06da 0x89c0dd41d983b2 0xef20ddc5010a0a) (w 0x12c1b480770102 0x7760c8810f059a 0x1104021812d0019 0x180c32488df02fe)) (q (w 0x1cf435387490e36 0x7ac0cf84e90e86 0xbec3668945041e 0xdb4364835d0376) (w 0x178c0ee817b0dd6 0x212436984930e5a 0x24166804b06d6 0x177c3138733021e))) (q (q (w 0x1004031819105a6 0x1cca006c1910a7e 0x14fc3758c370562 0x644031812b0112) (w 0x1baa096c00d0e5e 0xa7c17d817f8112 0x18c095819f025a 0x4b6006872f0186)) (q (w 0x1b340eec5350375 0xdb40258191025a 0x4ac61b817e825b 0x5fe006872f00c6) (w 0x1ccc31381cf0bbd 0x644096808102fe 0x253458087768103 0x1bac0af82fb00c6)))) (q (q (q (w 0x122c03185d70c52 0x12c53287331702 0x1cbc04086d30892 0x64429f8191001a) (w 0x5fe0e68304825b 0x6420e6c07f0dd5 0x34a0f4c1cf16ba 0x8743538663031a)) (q (w 0x774366819f0a3e 0x644364835d03d2 0x4b438d836d0096 0xbec006872f02be) (w 0x18c0298733039a 0x34e0e78a8e80a7 0x1fc3758c370e66 0x14c369819100c6))) (q (q (w 0x25a03fc00d0e5e 0x189c21a83c117f2 0x30dc2298733003a 0x67c044853f0dd6) (w 0x2403f81dd0d9a 0x4b402986d30186 0x12c0c880630256 0x76006872f06da)) (q (w 0xf045fc809700f1 0x14fc547843503a6 0x2400e800d0096 0x14e23681910c4e) (w 0x14e02984c50e65 0x76429a818f0a09 0x12e1b6804b0322 0x12c10f88d70e65))))))) (q (q (q (q (q (q (w 0x1cbc0c8805303d2 0x222a006c01d001a 0x29bc419401d8012 0x1ed2025c10b0112) (w 0x2422029c4d7098e 0x332422e85c30b7e 0x5ec4154063833e 0x3203cc0090f16)) (q (w 0x156c01c407f8192 0x494561807e8073 0x1fe39280fd0252 0x25e05c82810535) (w 0x1f4c1c08b8d08e9 0x2a045cc40c98892 0x30c5048858824b 0xe8c0064129816e))) (q (q (w 0x2095c5d1089a 0x7442ee40019722 0x754395418f837a 0x70461241cd9262) (w 0x74e2c18931126a 0x7561bd853705cd 0x320eccafd0d61 0x23b20eeccab1712)) (q (w 0x4241cd81d30642 0x17720f4c2a70066 0xad41ce41eb837a 0x1a920f9c37b0706) (w 0x17340dd41d983b2 0x18e4070800c83ef 0x8fc0eb40e18222 0xa2c08187310576)))) (q (q (q (w 0x141c0c38b5a8207 0x332a088c5390a0a 0x3bc00641878c5a 0x160c0f740ef81f2) (w 0x307c11a898081f3 0xbdc51c41ef849e 0x82e202846e83f3 0xd82107c7070489)) (q (w 0x17d45d68281186a 0x2e2c22e8567091e 0x1a6c49887071252 0xdc41b986930d32) (w 0x13a40cf891f053e 0x2842108c0a70882 0x86607483911162 0x21c04681250019))) (q (q (w 0xdfc0fb8464810f 0x8dc5a941258a72 0x13a42c6861d119a 0x69427a41f78bc6) (w 0xbfc2b38a170ace 0x86e6058822834b 0x6c00b80110019 0x5e245830a8023)) (q (w 0x120200dc895078d 0x5ac3a8422188fe 0x302c3c941818302 0x89e1338cba844b) (w 0x1ca115c1ad08e1 0x6b403a822b02fe 0x2eac040407383a2 0x75a03ac06d00ca))))) (q (q (q (q (w 0x194006404f809e 0x3c00a800c8103 0x6c4055400f8032 0x335200ac0710366) (w 0x424215808d023e 0x1ed200cc00f02ce 0x131c269807181da 0x47e07e89788157)) (q (w 0x2b82015c02b12b1 0x77a0bfc6af0c92 0x198c33489190d5a 0xa7c621802a835b) (w 0x1762015c9191272 0xa2415d41df8366 0x8ae0078c770426 0x216a118c00f13e5))) (q (q (w 0x218c3168b911996 0xcf211ac5f30672 0x2143b0855904c2 0x345818b211736) (w 0x14fc560810108f2 0x1e8c0848be9046a 0x124c267815f0462 0x216007848b00d6)) (q (w 0x124c042823100a9 0x313403740858916 0x1a9c35589190e46 0x1a14617406f84c6) (w 0x1f0c38482f905e6 0x2f62080c2630f72 0x1aac03787230b0a 0x1fe169807e80df)))) (q (q (q (w 0x112411ac3550141 0x1eaa11bc009111e 0x2dc061878b0ebe 0x1bec02942398012) (w 0x25c31e81130b96 0x684102891900b6 0x57c131819f007e 0x2c0c2e6896a80a7)) (q (w 0x220429c847908ea 0x2114445810900a6 0x3c0048969091a 0x59407b816080a7) (w 0x8e43d580530f16 0x1ac44782370806 0x29bc00480851122 0x14e00480851122))) (q (q (w 0x8a412f86db187d 0x4202dc58304c6 0x3c4b48575065a 0x89c30d872881ef) (w 0x216c07b876100be 0x57c05f80b900b6 0x160c3d180550212 0x218c131883510be)) (q (w 0x219405cc0b71542 0x1ac24580b71542 0x51a05fc053010a 0x44e2248aa106aa) (w 0x122c089416190ca 0x7145888c588227 0x249c5438c3f07d2 0x67403e41a184c6)))))) (q (q (q (q (q (w 0x20fc5f980950ca6 0x1abc342865502fe 0x17c20e82270e52 0x68442d80f70ec2) (w 0x1e8c02a810902be 0x20d44318a5104c6 0x122c0b0811310be 0x21403580bf0012)) (q (w 0x1f2c128407d80a6 0x169a04ac4cf0672 0x27a426a89bd0b0a 0x271c54a81c70202) (w 0x1c2445186850e3e 0x2f4248848d0f72 0x30c0938459018a 0x3f403f40bf84c6))) (q (q (w 0x1ea4080c16500ff 0x10740a7416198e2 0x47c07b80b10e9e 0x30c09384cf07ba) (w 0x5845f7846d04e2 0x25424880bf0b06 0x3b446987b4812b 0x1fc357893102b2)) (q (w 0x11643dc87090e02 0x224c0618791024e 0x2fc5f78886817f 0x25606180950f22) (w 0x2c441b1835f123d 0x97c61f81c50d1a 0x160c0cf84e90452 0x28143c940bf84c6)))) (q (q (q (w 0xce4429862d02ee 0x3b62368271099e 0x1d3c20e806f0155 0x1e243b9810901ee) (w 0x3b42468491017e 0x254236827102ee 0x1fc5f78ab680df 0x11b413880bf00de)) (q (w 0x1aca037c491012a 0x140038bf50db2 0x2fc03783630006 0x254248846d04e2) (w 0x71426389048007 0x2a5a002c58d187e 0xbe417980051622 0x1fa002c19f014a))) (q (q (w 0x1be3c8800789fa 0x254248848d000a 0x2960018893109e 0x19a435684c700e1) (w 0x3dc3b7407182be 0x1ec403880bf998a 0x1ec4084884f1126 0x226c052888700de)) (q (w 0x1ac03e80950006 0x2192001c053010a 0x122c537800f13e6 0x42038c0850006) (w 0x1dc402c801903aa 0x2aa02cccc50242 0x2fa402c86690d5a 0x225c42987b30212))))) (q (q (q (q (w 0x1e4c0af888904a2 0x170c505405994de 0x1e4a03ec19f05ca 0x214c44b8251000a) (w 0x1244246805914de 0x29bc4b6807e80b3 0x14c001807100b2 0x21da001c06b010a)) (q (w 0x2443d140538606 0x2fa404584dc80b3 0x1e8c038c16b0212 0xc245823110b2) (w 0xc742e48b62810b 0x3c08483d908ea 0x65c22987650f4e 0x2cd400683830222))) (q (q (w 0x160c3c3848b1756 0x21d4004805310fa 0x126a048ca6f07b6 0x2ecc37386930442) (w 0xdcc0e28c350cae 0x8a412f8c3f07ca 0x160c04884e900fa 0x21e400480530be6)) (q (w 0x21f413183db107a 0x1fa048c06b14de 0x2140488095925a 0x6d444340918006) (w 0xfac3c8805f0446 0x18841398a730ede 0x2ae3108136814b 0x232a048c48b0122)))) (q (q (q (w 0x2eac00640ed936a 0x640088b21025e 0x3b6076822c8033 0x14fc0848be90031) (w 0x3b43b287a70033 0x1e1c1ed80b305f6 0x2400981028223 0x21f4088806a8027)) (q (w 0x167419c81868207 0x4460598b9110ea 0x42416f81df10e9 0x2cc19c862d039e) (w 0x1e9c2ce800910ee 0x21404881030222 0x4043d341038006 0x462080c0030206))) (q (q (w 0x2f143b741038916 0x2e443c881c30223 0x143a08cc2fb033e 0x4b448c88a90706) (w 0xd245d58b350d4e 0x2f1429c8a730bd6 0x1c417d87730186 0x4dc08c87a8826f)) (q (w 0x2cc245810300e2 0x40404280030122 0x40c0be807e8207 0x6c43de41038202) (w 0xcfc00041198366 0x1e7c3d482c30726 0x73c0a4877305f6 0x1c43d587b104e2)))))))) (q (q (q (q (q (q (q (w 0x6069800908da 0x5f40c480771861 0x2cc08081030002 0xc24580850122) (w 0xe0838c328003 0x167400085f30095 0x1124490879c80ef 0x20ec0968089010b)) (q (w 0x16742458449006e 0xdc3c68822806f 0x124c41940378002 0xdc0448091904e) (w 0xde2ce800100ee 0x21203bc0911045 0x21600080e11816 0x20c43ad82e30295))) (q (q (w 0x17242bc80168123 0x11e423a82031606 0x3c4b4810907b2 0x160c06180910f3a) (w 0x20ac3be806b1062 0x302c41188270012 0x5e0008037010a 0x424589f300ed)) (q (w 0xdc0894077801e 0x226c2498862810b 0x40608687b281c3 0xafc53b804f02a9) (w 0x404197810902d2 0x13e0c78009059e 0xbdc49888bb03ed 0x21d441b8041140e)))) (q (q (q (w 0x20f443c82cf1442 0x123c2f1800910ee 0x2cc43e818f092e 0x1dc042804f10b2) (w 0x315a00bc037002e 0x2bd201bc0170916 0x88c41188290186 0x2324139875b013a)) (q (w 0x20c43be84cf0166 0x1564273858e809f 0xe3401785070a0a 0xbe1c18b2b0782) (w 0x139c38e838d0c95 0x22c14285a71436 0x14e41c1802f082e 0xdc038879c80ef))) (q (q (w 0x5e24580170002 0x400b896f00fd 0x20fc55d8b108003 0x19a433586ad0dfe) (w 0x2c440ff89f6802f 0x135c26084c707be 0x1bfc570830f08c2 0x19ac48c88d50d5a)) (q (w 0x30c0af86630cd2 0x23544d08bb2806f 0x1054125407f9232 0x117423085fb0b86) (w 0x30c48c88d51152 0x21606188d5133e 0x40645f8be90021 0xcaa081c00f0425))))) (q (q (q (q (w 0x3c4cc4107801e 0x44e0078304821b 0xdaa09bc00f1479 0x3c5814149801e) (w 0x53e00781728297 0x3720aac00f081d 0x3c56340dd801e 0x5ce0078b8c82c3)) (q (w 0xb6a0a2c00f0289 0x3c0f94177801e 0x1ce007807282ff 0x24fa007c00f03b9) (w 0x1c74113418f8bc6 0xd5a0d0c58303a6 0x4340b48193020e 0x6c6144814e820f))) (q (q (w 0x30c0af82630079 0xcbc0d8847a807b 0xbec40c89448363 0x7641a341b382be) (w 0x217c18f885a836b 0x75618f87888387 0x13a44c381cd0e6d 0x20d40e141cd8bc6)) (q (w 0x1ba40a588ea8387 0x76622484b506fe 0x77622489210141 0x104c0a384bd0099) (w 0x13e4266885c809b 0x6dc38280b70186 0x67c4c3855b0e7a 0x224451085e31102)))) (q (q (q (w 0x1e44158c0b059e 0x302c41441b78012 0x8d408541df9112 0x7d409641f38892) (w 0xb3c1aa81ff8026 0x7ce22481f31066 0x2443ce8abf01ed 0x208a048cccb0c46)) (q (w 0x279431180910186 0x6fa048ca211996 0x5e44958321098e 0x1c343a4855f157e) (w 0x9c4411807f00c6 0x6fe274858308da 0xc442e88aaf0f65 0x77c0db81bf1816))) (q (q (w 0x30c10d8864837f 0x160c0f98091037e 0x132048c10b036e 0x2f9c1bf8a090a72) (w 0x7fa026c5f3099e 0x178c0998829059e 0x52a0dfc44906aa 0x2dd40a5c28b1282)) (q (w 0xfcc1c081730322 0x6fc05b89df1542 0x2402684ed06aa 0x18b2026c4490216) (w 0x133c5108ccb059e 0x6c43b341738be6 0x4cc15b87a905e2 0x70c16780c30276)))))) (q (q (q (q (q (w 0x11b42f18173015a 0x1342f9810b036e 0x28840ea404d8122 0x1df460582cf0f26) (w 0x1342368271024e 0x20aa026c10b036e 0x2443b8091987a 0x209c259804e815b)) (q (w 0x13405988c91852 0x5ce0618132809f 0x274078885d1102 0x64600488771056) (w 0x1dc171843712f5 0x11d203bc5390706 0x4041bd81bb0b9a 0xb3c4138077056a))) (q (q (w 0x160c2f98a210a72 0x2dc4ef41b18216 0x32604e81bf0192 0x4ce0998c3d10e9) (w 0x216c0dbc18314b9 0xb3c09980c310b2 0x5cc41441338bc6 0x6c406481331046)) (q (w 0x13c2f1810b0322 0x2bc0d5404d809a 0x1df407882250f12 0x4085804d0f16) (w 0x1eaa026c06b0012 0x1da42a580e501ee 0x57c06182b7002e 0x24422878b10ba)))) (q (q (q (w 0x160c4988512802f 0x168c20d83a8809f 0x1a4c38e8ae117b2 0xc8c192804f0d4a) (w 0x160c13188f10642 0x2bc30c81b4815f 0x2be13187a30212 0xf62c18b150079)) (q (w 0x42405c88bf052d 0x57c01e87a3015e 0x3dc05840af8be6 0x1c7407b80fa8163) (w 0x2c40da8321009e 0x160c0578773023e 0x332c31681d9002e 0x133c236827109de))) (q (q (w 0x1fa00bc2630672 0x224411b885d0186 0x22040d9815f007e 0x11b413880090f16) (w 0x1ea40ee8888807f 0x14cc3d940af90b6 0x11241aa80a10163 0x28441a8b108143)) (q (w 0x30fc2ae81c50d1a 0x67c11486bd04be 0x160c0d9803d015e 0x67c01a403d84c6) (w 0x160c01e81270f12 0x9c41318017007e 0xdc05f401788da 0x764431884f0212))))) (q (q (q (q (w 0x76443183eb0f62 0x11b41388ccb0c5a 0x5c3c88339099e 0xf629987b0806b) (w 0x1f41f384c10009 0xf443183eb00c6 0x223c4278035110e 0x2400080170f22)) (q (w 0x134236806b04e2 0x24c421f845c800b 0x2f6438f871d11aa 0x2eac096802f082e) (w 0x4a442c8583166a 0x2431081d910ee 0x5e29c8ccb04c6 0x243d5825b00e1))) (q (q (w 0x105c3628176806b 0xd42c18bd900ee 0x1abc3918a8b02b2 0x5844a287430e7e) (w 0x5c059862d05f6 0x5e19c8ccb0a72 0xd643a84070155 0x1c7c2048aa717b1)) (q (w 0xf627485830e1a 0xa402e80eb15ed 0x25c5cf87b900b6 0x1aec01e89191146) (w 0x7140e382010cba 0x67c114825f187e 0x240298583006a 0x5c131846d04e2)))) (q (q (q (w 0x4035804d000a 0x1cdc190804e8053 0x22044a2816f0f52 0xa40598b9105f6) (w 0x1ac0048001002e 0x52200bc04d000a 0x1dcc23a8ac108a2 0xce41118077056a)) (q (w 0xa6004878b0b06 0x1aec4f4807f0079 0x7140e382010d16 0x1e24114825f187e) (w 0x160c04e87830052 0x5c093878b0f0e 0x9c4004800104c6 0x14236806b009a))) (q (q (w 0x10dc03a83c0802f 0x1a9c465876f02fe 0x88c05982fb0c82 0x21f404e88630a72) (w 0x218c25980a48053 0xbec0c74035813a 0x221c0cf80350166 0x27443183eb0052)) (q (w 0x400b879110fa 0x16002806b009a 0x156c14982910d39 0x20a40e68987035e) (w 0x7aa00bc10b00f2 0xb8c65d40298312 0x5b43ce40358eb6 0x209c0e9871d006a))))))) (q (q (q (q (q (q (w 0x3f40858583181a 0xa4087807905a6 0x5c419402982f6 0x5ec0878bef0052) (w 0x6140b287aa802f 0x31ca014c00905a6 0xb4c0c280fd0342 0x1404a80170052)) (q (w 0x1600280070002 0x1e42e8c371121 0x287441d89230295 0x13b41aa81f5001a) (w 0x5e004802d0892 0x198c00c8cc50eb5 0x30c27780850053 0x12c09d82ff0112))) (q (q (w 0x1fc01440358b3a 0x30c3ce80351052 0x403580171046 0x5e002859d0112) (w 0x22400b88d7104d 0x1e8a00bc0050b3a 0x2ec2014c7b3186e 0x192449f87c1012e)) (q (w 0x1d0c0cf887b0d0a 0x1ea43cf87ab00ae 0x57c2f1894d128a 0x9c429980b105f6) (w 0x29bc004846d005a 0xdc662403580d6 0x219412880190ee2 0x9c4035859d10a6)))) (q (q (q (w 0xde01a8a6f08da 0x1abc46580190ec1 0x30dc17d89450e86 0xa401a806b006e) (w 0x1e9a014ca6f006a 0x216201ac09d0a66 0x2cc01a88d71352 0x29bc00080170052)) (q (w 0x643a74017800a 0x1abc3b9806b0d8e 0x178c17d85ff0e86 0x2243be8a6f0f26) (w 0x235c3c340198b3a 0x1400080170032 0x102a000c0050732 0x199c45488bb0e46))) (q (q (w 0x162f186630cc2 0x24c450681c90a19 0x26f433c80a30e6e 0x1c741198c18802f) (w 0x7ec12a82cb0e42 0x160c2f1801703fa 0x305a00bc48f092e 0x192445d81f9064e)) (q (w 0x178c05187430e6e 0x229200cc6870d42 0x26ba014c3e507c2 0xb2c0b1872900be) (w 0x7ec12781c5058a 0xf1c00c800503fa 0x2fca002c6870ce2 0x117c0b18959033a))))) (q (q (q (q (w 0x25cc3348929058a 0x110406186990d36 0x663438671078e 0xa7c140819d0d2d) (w 0x142fc80190532 0x11040618219098a 0x6624b848f137a 0xac0d186e51661)) (q (w 0x6c140851710f6 0x3e41878299053e 0x1a2422080c305f6 0x24c0b1401b878e) (w 0x7ba01ac2c503ce 0x256201bc67f0e3e 0x1b9408e80250416 0x66c022845f0cc6))) (q (q (w 0x123c24b84410186 0xd4a01ec0a71352 0x17f201fc1690226 0x1162f18945165e) (w 0x32dc331802b10f5 0x6b2015c0c30242 0x94174404b85f6 0x12c08d880b0046)) (q (w 0x110406182fb0056 0x26a424b83c70d12 0x41c0ca81128047 0x4c40814025821a) (w 0x1e240bd88288057 0x13603387848097 0x25f2027c4cb04dd 0x98c4c885630ac2)))) (q (q (q (w 0x5bc19283230bc6 0x2e005887280a7 0x40058c0b01b5 0x176262800a80b7) (w 0x16e02d8001104e 0x49202ec00100b9 0x13243d7405f9732 0x132c61f86bd038a)) (q (w 0x21d42c1819f0452 0x2c41e826300be 0x12e4000800910ee 0x16c035805d0166) (w 0x119c5cc812a80b7 0x17442c406381b2 0x400580a700b6 0x16c02e887c80b7))) (q (q (w 0x12cc09e829480b7 0xd2c08b405d8c42 0xbac31084b300ba 0x1e8a02ec05b0042) (w 0xd0404584e502d6 0x2c053805d1996 0x8431084b30002 0x64c115405b80b6)) (q (w 0xcbc0b48a77007e 0x176082800c807f 0x21a2038c41f1441 0x20e402d8071063e) (w 0x4004886b10da 0x2dc0af806880e3 0x17c24584b7029a 0x1c4412824310d2)))))) (q (q (q (q (q (w 0x1c602d85f30002 0x1d615c810503ad 0x25c32684150c75 0x192439f87c10d1a) (w 0x1c1c17b867f006e 0x20dc01c80410e12 0xde2ad819f0356 0xe603584c500e1)) (q (w 0x332c047834d02a5 0x5340a381391442 0x10602f8413096e 0x156c01b8029179d) (w 0x308c020887509d2 0x160c26484cb0f4e 0x21e441e84570be6 0x21d2014c00910ee))) (q (q (w 0x17cc4138b91030e 0xa402d806b0072 0x16c000803910ce 0x40f0402980d6) (w 0x132014c02910fa 0x41238037898a 0x242014c0290073 0x5ec3b940418012)) (q (w 0x4d43ad40718f3a 0x6ac384868517e6 0x10461e8829033e 0x12b4035805f00b6) (w 0x56c02940418052 0x20c04d405385f6 0x14c3b3843700ca 0x210444187a902d6)))) (q (q (q (w 0x2e4443488811722 0x4035805f0082 0x12b404c805b0012 0x18c3be40418052) (w 0x10401484ad187a 0x17c031878880ef 0x1dc17d81af00d6 0xa4256805b0082)) (q (w 0x4bc24e80108083 0x1dbc0c089a5086e 0x42c25688cb0f62 0x18e1838317001a) (w 0x3640be80dd0f61 0x72c35380630f22 0xbec035805f110e 0xa425680410216))) (q (q (w 0xa8c433402980b6 0x1e00388768083 0x17ec054801f0ea9 0x131c26088a9007e) (w 0x107465988e30dea 0xcbc039876302ba 0x6f424985e30f4a 0xa442b80c300b6)) (q (w 0x8aa02fc001083e 0x81c106828900ea 0xbc43d2832f029e 0x17c15b813b0ec6) (w 0x20940618493083e 0x24000886710ae 0x131402fc02900b6 0xd3c0c9802a80c7))))) (q (q (q (q (w 0x542e385cf032a 0x560e880250232 0x21d42ad84e9002d 0x132c01f8c7f002a) (w 0x1d940e88879107a 0x21dc3d3832f00e6 0xfa00bc1bd0012 0x156c43a801518fe)) (q (w 0x1e9c19780171372 0x110408783db0bc6 0x156c00c401583a2 0x162478497000a) (w 0xf1c00bc6730069 0x25f426485a7038a 0x1a1445d87231362 0x158417882f70cd6))) (q (q (w 0x1b8436b86dd0ac6 0x1422e89b90c8e 0x178c2c18c230996 0xf6c00a82cf0882) (w 0x20f443c8859104e 0x43c02f806310ee 0x56014805b0012 0xe200cc001006d)) (q (w 0x13140204015802a 0x16c00a80290002 0x125c265801a804b 0x216400dc9a9091e) (w 0x1c012883d10f2 0x17cc00480010082 0x1e02d80150052 0xe200acbef1101)))) (q (q (q (w 0x960858007800e 0xc641a180b70fb1 0x21f443180e1004a 0xa402d85f3000e) (w 0x2e4c5a4825a800f 0xa441181830c56 0xd644344025800e 0x60c20f862b01e2)) (q (w 0x24000886b104a 0x295a015c00700b6 0x1da42ad819f034e 0x4dc0a288810492) (w 0x60c31582cf01e2 0xbba01ac0091056 0x1c8c0e2824f002e 0x9bc1e3866b0d0a))) (q (q (w 0x158437086dd0992 0x191c4dc845d05ee 0x11042f184cb000a 0x30f440f882d0186) (w 0x133c02d80c3006a 0xac003806b004a 0x3cc0db8078800b 0x5f45e88150802f)) (q (w 0x288402580170efa 0x1c02d800501e6 0x105c06681f0800b 0x160c5e284dd0ec6) (w 0x5e17d87a502d6 0x56c05482090ec5 0x96c26c8069005e 0x1e942eb80170916))))))))) (q (q (q (q (q (q (q (w 0x145c06185390642 0x21ac42b88690b06 0x2e4413182fb0002 0x1402d800700d6) (w 0x1da200bc0090052 0x30c24580ed178a 0xa4004885d1352 0x14035800705f6)) (q (w 0x3fc02e402580b6 0xbc5e2825b0412 0x14c29c8761086e 0x217c41a885b0f46) (w 0x145c19085831722 0x1d72015c2fb04c6 0x2f143b5402f978a 0x122c076802f0036))) (q (q (w 0x9401589a90186 0x1ac17d8029002e 0x5e003800500b6 0x2e4400480150f15) (w 0x3e4626897c802b 0x98c28b8323064a 0xe4454d856105f6 0xa6462685c10fb6)) (q (w 0x98c28b83250b06 0x10a00dc2fb01f2 0x31c0cc89931152 0x178c09384cb077e) (w 0x145c19183250882 0x31405e82fb04c6 0x13240278a3e804b 0x6a015c73f0e46)))) (q (q (q (w 0xac4a28c41004a 0x5428b83250646 0x98c17d833900aa 0x1ac00b804d024e) (w 0xa402d8001000a 0x1ac0768110800b 0xbec06186470916 0x1401488630216)) (q (w 0x233a00ac05b000e 0x2f444a7800d01de 0x543c8817d05a6 0x48a002c007000a) (w 0x21a2003c0050002 0x442b8005005a 0x2ad4040809e802b 0x92421c808702ce))) (q (q (w 0x1a9c36383490ec6 0x1e9400a80b5043a 0xbec0358857000a 0x1c000800b02be) (w 0x10ec0ba84e2802b 0x1a9c46587630f4a 0x175c29a8869043a 0x1ac003800b05f6)) (q (w 0x215c00a88670c4e 0x10200ac001000a 0x2c002800701a6 0x5e00a84570002) (w 0x14fc665800310d1 0x1c17d80410c4e 0x5422b80c3002e 0x600280010016))))) (q (q (q (q (w 0x304431384c510ed 0xe00080050012 0x304431384c5104d 0x4002859d0112) (w 0x565378004800f 0x21d200bc4c50001 0x2e2a00dc02d11ae 0x1c141e781f70aca)) (q (w 0x1cf432489311176 0x132c02287430e6e 0x6940cf82fb0992 0x422b85e309d2) (w 0x1400d806b000e 0x5c00a80b30006 0xa646b883c804b 0x6c01488e70049))) (q (q (w 0x1c00b80150166 0x8f200ac06b000a 0x189c6658c0f00b2 0x243a38859086a) (w 0x5c00a80050b3a 0x6e0b5873a802b 0x192410a874303b5 0x67463f829f02aa)) (q (w 0x15a200fc2fb003e 0x202c174803d0332 0x1c541e3844112b2 0x191c24784970cb2) (w 0x7c05380c305f6 0x3b42ce87a70eca 0x125c32c87150422 0x191c24785e30996)))) (q (q (q (w 0x7e05380c305f6 0x56400f862711f5 0x122c00b80050046 0x30c17d8647091e) (w 0x1c00184cb00d6 0xe0008015014e 0x21e43d6801b0ed5 0x1d744ca873a8037)) (q (w 0x6c001883d0f3e 0x1407686470916 0xbec061801700d6 0x1c0008015014e) (w 0x91a001c0190003 0x14000800311ae 0x3d45b481ec8003 0xe169800902e2))) (q (q (w 0x22d402881150021 0x5ac256825d134a 0x4243628100800b 0x12b4018400782d6) (w 0x10441cd40118002 0x2443588ef0642 0x29d200ac0010066 0x1b400640178382)) (q (w 0x40a0401980ca 0x7e00081a88037 0xb5a011c00104f9 0x407140258002) (w 0xae00082828053 0xaaa016c0010551 0x41cd402f8002 0xd6000894a8063)))))) (q (q (q (q (q (w 0xe9201bc0010635 0x411740398002 0xfe00083b4807b 0x62a020c001043d) (w 0x419440438002 0x13600083ee808b 0xfc2027c00107d9 0x41fb40518002)) (q (w 0x15600083fa80a7 0xffa02cc0010541 0x4013405b8002 0x17600082a4804f) (w 0xeea02fc001019d 0x415340638002 0x1a600080d680cb 0x342036c00101bd))) (q (q (w 0x402440738002 0xce00080328093 0x32000c00103d1 0x65c017406d80da) (w 0xbc4011407585e2 0x1945104077816e 0x14401b800c80f3 0x17e02f806c80a3)) (q (w 0x3e0158157001d 0x1ba036c0651675 0x1ac0368a6f0082 0x3f4022406d80f2) (w 0x1b6044806c808b 0x21f4037c06516b9 0x112036c06d00fb 0x193c030404580d2)))) (q (q (q (w 0x2c4c0f184f7044e 0x35433e87010e3a 0xc8435e81c10aba 0xec021819700b2) (w 0xdc028801f056a 0x1e0c18f8027005a 0x160c0158013001e 0x1e243c5826309d2)) (q (w 0x9c401a80450efa 0x16740358009024e 0x1ac020807900da 0x18c3d4401f80f2) (w 0x1eca013c079003e 0x704538870d1596 0xfc15a819700ba 0x18c2c1859d007a))) (q (q (w 0x4c00787a30036 0x302c012802700c6 0x9e035806d003e 0x7c01380630f55) (w 0x43d3401f8012 0x21dc036806b04c6 0x176a013c009003e 0x1cc0cb802d8642)) (q (w 0x2b24178803d007e 0x302c059855b0d46 0x21dc2c18027104e 0x1b42ce801f10ea) (w 0x7e03c806b0012 0x1ac03380410f09 0x7e03c801f10ce 0x7a013c59d00a9))))) (q (q (q (q (w 0x29bc43f4035898a 0x9c01a887d006a 0x9e03c803510fe 0x305a01bc03500f9) (w 0x24c445d8a71002e 0x2443b8583004e 0x194015803710ea 0x2e2a00bc079006a)) (q (w 0x1cdc3808ac900ea 0x156c0048877002e 0xd443a8027006e 0xc842aa401780f2) (w 0x1942eb82b9037a 0xcec53881c10056 0x11b406588270c5a 0x21dc2c1859d014e))) (q (q (w 0x7c00b88590012 0x1e401b803510ea 0xf41978048802f 0x5c00d87a7009a) (w 0xd40f280370b3a 0x1200bc01f08da 0x1bc44340058052 0x1bc3d8401b80f2)) (q (w 0x1bc0038870803f 0x154a00fc01f002e 0x3a4353863d0286 0x13ec1a380c10176) (w 0x29c2f182610d22 0xdcc4ee8ae2804f 0x3a407387c50c76 0x6343e240358882)))) (q (q (q (w 0x32bc0a189db0cc6 0x21ec01a84cb12fa 0x15c22083250646 0x6c00f80a70bc6) (w 0x5c00287b08037 0xc3d8400580de 0x1bc015801713e2 0x8c00c813e806b)) (q (w 0x253404682f1009e 0x10dc5e2848b04b6 0x1ac00d80270ede 0x1940158893109e) (w 0x1ec400b816b0066 0x7c0028863014e 0x42c03780350f22 0x1884029400580de))) (q (q (w 0x1ea200cc0170042 0x98c00488810002 0x6e03c800500d6 0x5e42028caf0f45) (w 0xcec1b28001042e 0x156c12c84e90fc6 0xcc002805704c6 0x4c007801b0bc6)) (q (w 0x64138806b00ca 0x400387aa8003 0x2c000c0170012 0xbd417e8046800f) (w 0xae4190898f183a 0x13a419d8a710382 0x178c2ad81b90b06 0x21a400281cf000e))))))) (q (q (q (q (w 0xcc015800110da 0xbc401e400b80f2 0x1c0dc80150726 0x4434800b04c6) (w 0x20a2000c079000a 0x32003c079187a 0x2b2459a82f1007a 0x4c05685830d46)) (q (w 0x1c2ad84cf00ca 0x1ac00280170002 0x6dc00c40078032 0x940dc800510d2) (w 0x1c00b8001104a 0x83c27c400180f2 0xdbc011819705e2 0x4423585d100b6))) (q (q (w 0x5c00284ad0052 0x5c00189f0800f 0x2da43d440038056 0x7040eb8a330f12) (w 0x23bc19080430572 0x98c03280090056 0xcc00c806b000a 0x2e00485c500f2)) (q (w 0x17c35489570071 0x3401e82f11516 0x70451987a901fe 0xc8401880430572) (w 0x98c032802b11de 0xcc00c806b000a 0x194003400d80f2 0x64004800d1102)))) (q (q (q (w 0x1dc4dc400780f2 0x2174529807b1186 0x2114440855b000e 0xcc005800d003a) (w 0x24015800108da 0x1400c85e300ca 0x122003c07900d6 0xf4011877d12ee)) (q (w 0x2b2403882f10006 0x1674025855b0d46 0x194015800108da 0x160c003806b0032) (w 0x5a001c079000a 0xb4024400b987a 0xbc01e8023032e 0x43c3518ac905e2))) (q (w 0x11b42ce85830006 0x1ac032802b0002 0x1c00588290ab6 0x20ac03c8019000a) (w 0x480070016 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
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
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4007 := (m.pairC 16 1 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h14 h15 h28 h44 h47 h52 h58 h59 h63 h64 h78 h91 h100 h108 h122 h124 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u111 := (R u47 Z2382 47)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u91 Z3029 91) 121) 124)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2696165 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4029,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u47 (R u37 Z1960 37) 47),(R Z3182 u64 64)⟩,⟨⟨(R u78 Z287 78),Z4141,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u57 Z1245 57),(R u37 Z2284 37),Z3510⟩,⟨Z551,(R Z1525 u14 14),(R Z2588 u122 122),Z3775⟩,⟨(R u78 Z818 78),(R u100 Z1753 100),Z2806,Z3927⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4066,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R Z2034 u36 36),(R u124 Z3302 124)⟩,⟨Z405,Z1316,(R u78 Z2359 78),Z3610⟩,⟨(R (R Z591 u28 28) u44 44),Z1553,(R Z2645 u123 123),Z3828⟩,⟨Z899,(R u100 Z1801 100),(R (R Z2880 u52 52) u64 64),(R Z3968 u15 15)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4087,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),(R u57 Z2067 57),Z3331⟩,⟨Z474,(R (R u91 Z1393 91) u123 123),(R u63 (R u47 Z2385 47) 63),Z3651⟩,⟨(R u78 Z717 78),(R Z1627 u28 28),(R u124 Z2691 124),Z3878⟩,⟨Z936,(R (R u100 Z1870 100) u108 108),(R u57 Z2927 57),Z3989⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4119,(R Z163 u36 36),(R Z163 u36 36)⟩,Z1199,(R (R Z2143 u44 44) u58 58),Z3432⟩,⟨(R u78 Z503 78),(R u124 Z1440 124),(R Z2485 u111 111),Z3715⟩,⟨Z797,(R u37 (R u1 Z1672 1) 37),Z2767,Z3907⟩,⟨(R (R Z1011 u28 28) u52 52),(R u37 Z1907 37),Z3105,Z4007⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4036,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1064 85),(R u47 (R u37 Z1972 37) 47),Z3188⟩,⟨⟨Z332,Z4146,Z332,Z332⟩,(R u121 (R u91 Z1274 91) 121),(R Z2325 u111 111),Z3519⟩,⟨(R u91 Z557 91),Z1533,Z2594,Z3783⟩,⟨(R u21 (R u1 Z842 1) 21),Z1758,(R u63 Z2814 63),Z3932⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4071,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1111 85),Z2046,(R u124 Z3308 124)⟩,⟨(R u65 Z434 65),(R Z1337 u122 122),Z2366,Z3616⟩,⟨(R Z616 u108 108),(R u91 Z1580 91),Z2677,Z3832⟩,⟨Z906,Z1811,(R (R Z2885 u52 52) u64 64),(R Z3973 u15 15)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4092,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1182,(R u121 Z2093 121),Z3339⟩,⟨(R u78 Z486 78),(R u124 (R u91 Z1424 91) 124),(R u63 (R u47 Z2394 47) 63),Z3666⟩,⟨(R u78 Z721 78),(R (R Z1632 u28 28) u64 64),(R u37 (R u21 Z2710 21) 37),Z3882⟩,⟨(R Z957 u27 27),(R u101 Z1889 101),(R u121 Z2940 121),Z3995⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4125,(R u100 Z177 100),(R u100 Z177 100)⟩,Z1213,(R (R Z2167 u108 108) u122 122),Z3437⟩,⟨Z521,(R u85 Z1488 85),(R u57 Z2490 57),Z3746⟩,⟨(R u78 Z806 78),(R u101 (R u65 Z1698 65) 101),Z2776,Z3911⟩,⟨(R (R Z1015 u28 28) u52 52),(R u37 Z1913 37),(R u63 (R u57 Z3118 57) 63),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4041,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1069 85),(R u101 Z1997 101),(R Z3206 u122 122)⟩,⟨⟨(R Z349 u69 69),Z4152,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1293,Z2340,Z3534⟩,⟨Z566,Z1539,(R (R Z2618 u52 52) u59 59),Z3789⟩,⟨(R u85 (R u65 Z868 65) 85),Z1785,Z2838,Z3936⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4075,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1133 21),(R u100 Z2050 100),Z3318⟩,⟨(R u65 Z447 65),(R u91 Z1369 91),(R u78 Z2370 78),Z3620⟩,⟨(R u78 Z647 78),Z1587,(R u124 Z2682 124),Z3861⟩,⟨Z925,(R u100 Z1850 100),Z2906,(R Z3977 u15 15)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4096,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1190,(R u121 Z2106 121),Z3372⟩,⟨(R u78 Z492 78),(R u124 (R u91 Z1429 91) 124),(R u47 Z2437 47),Z3690⟩,⟨(R Z773 u111 111),Z1650,(R u101 (R u85 Z2736 85) 101),(R Z3897 u15 15)⟩,⟨(R u91 Z971 91),(R u101 Z1894 101),(R u121 Z2944 121),Z3999⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4129,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1222,Z2211,Z3472⟩,⟨Z542,Z1500,Z2560,Z3756⟩,⟨Z810,Z1729,Z2791,Z3916⟩,⟨Z1037,(R u101 Z1934 101),(R Z3155 u127 127),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4045,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1080 21),Z2019,(R u63 (R u47 Z3227 47) 63)⟩,⟨⟨Z400,Z4159,Z400,Z400⟩,(R (R Z1311 u28 28) u58 58),(R Z2351 u14 14),Z3568⟩,⟨(R Z586 u28 28),Z1544,Z2639,Z3817⟩,⟨Z894,(R u100 Z1797 100),(R Z2856 u127 127),(R Z3963 u15 15)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4083,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R u100 Z2056 100),Z3323⟩,⟨Z462,(R (R u91 Z1389 91) u123 123),(R u78 Z2374 78),Z3641⟩,⟨(R u78 Z704 78),Z1606,(R u124 (R u100 Z2687 100) 124),Z3874⟩,⟨Z929,(R (R u100 Z1866 100) u108 108),(R u57 Z2923 57),Z3983⟩⟩,⟨⟨⟨Z141,Z4115,Z141,Z141⟩,Z1194,Z2135,Z3410⟩,⟨(R u78 Z498 78),(R u124 Z1435 124),Z2475,Z3708⟩,⟨Z777,Z1657,Z2753,Z3901⟩,⟨Z989,(R u101 Z1901 101),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4003⟩⟩,⟨⟨⟨Z188,Z4135,Z188,Z188⟩,Z1230,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3501⟩,⟨(R u91 Z546 91),Z1511,(R (R Z2567 u52 52) u58 58),Z3761⟩,⟨(R u78 Z814 78),(R u100 Z1749 100),Z2799,Z3922⟩,⟨Z1041,(R u101 Z1941 101),Z3178,Z4025⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4030,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1060 85),(R u37 Z1961 37),(R Z3183 u58 58)⟩,⟨⟨(R u78 Z288 78),Z4142,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u121 (R u91 Z1265 91) 121),(R u101 Z2307 101),Z3512⟩,⟨(R u91 Z554 91),Z1527,(R Z2589 u122 122),Z3776⟩,⟨(R u78 Z819 78),(R u100 Z1754 100),(R u63 Z2811 63),Z3929⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4068,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),(R u100 Z2042 100),(R u124 Z3303 124)⟩,⟨Z406,Z1325,Z2361,Z3613⟩,⟨(R Z613 u108 108),(R u63 Z1557 63),Z2674,Z3829⟩,⟨Z900,Z1808,(R (R Z2881 u52 52) u64 64),(R Z3970 u15 15)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4088,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),(R u57 Z2070 57),Z3333⟩,⟨Z475,(R u91 Z1421 91),(R u47 Z2387 47),Z3661⟩,⟨(R u78 Z718 78),(R (R Z1628 u28 28) u64 64),(R u100 Z2692 100),Z3879⟩,⟨Z942,(R u37 Z1875 37),(R u57 Z2928 57),Z3990⟩⟩,⟨⟨⟨Z173,Z4120,Z173,Z173⟩,Z1200,Z2148,Z3433⟩,⟨(R u78 Z504 78),(R u85 Z1475 85),(R (R Z2486 u108 108) u111 111),Z3716⟩,⟨(R (R Z801 u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),Z2768,Z3908⟩,⟨(R Z1012 u52 52),(R u37 Z1908 37),(R u63 (R u57 Z3106 57) 63),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4037,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1065 85),(R u101 Z1985 101),Z3198⟩,⟨⟨Z334,Z4148,Z334,Z334⟩,(R u121 (R u91 Z1277 91) 121),Z2329,Z3521⟩,⟨(R u91 Z558 91),(R u78 Z1536 78),(R (R Z2615 u52 52) u59 59),Z3784⟩,⟨(R u21 (R u1 Z847 1) 21),Z1763,(R u63 Z2815 63),Z3933⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4072,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1112 85),Z2047,(R u124 Z3309 124)⟩,⟨(R u65 Z437 65),(R Z1338 u122 122),Z2367,Z3617⟩,⟨(R Z617 u108 108),Z1582,(R u124 Z2678 124),Z3833⟩,⟨Z920,Z1817,Z2887,(R Z3974 u15 15)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1187,(R u121 Z2096 121),Z3341⟩,⟨Z488,(R u91 Z1425 91),(R u63 (R u47 Z2399 47) 63),Z3668⟩,⟨(R u78 Z723 78),Z1636,(R u37 (R u21 Z2716 21) 37),Z3883⟩,⟨(R Z962 u27 27),(R u101 Z1890 101),(R u121 Z2941 121),Z3996⟩⟩,⟨⟨⟨Z178,Z4126,Z178,Z178⟩,Z1216,(R (R Z2169 u108 108) u122 122),Z3439⟩,⟨(R (R Z538 u15 15) u27 27),(R u85 Z1490 85),(R u121 Z2516 121),Z3747⟩,⟨(R u78 Z807 78),(R u101 (R u65 Z1703 65) 101),Z2777,Z3912⟩,⟨Z1019,(R u37 Z1914 37),(R u121 Z3137 121),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z2000 101),(R Z3207 u122 122)⟩,⟨⟨Z371,Z4154,Z371,Z371⟩,Z1294,Z2341,Z3563⟩,⟨Z567,(R u78 Z1540 78),(R (R Z2619 u52 52) u59 59),Z3792⟩,⟨(R u85 (R u65 Z873 65) 85),(R Z1787 u36 36),Z2839,Z3938⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4077,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1140 21),Z2052,Z3319⟩,⟨(R u65 Z450 65),(R u91 Z1370 91),(R u78 Z2371 78),Z3632⟩,⟨(R u78 Z648 78),(R u91 Z1591 91),(R u100 Z2683 100),Z3866⟩,⟨Z926,(R u100 Z1851 100),Z2908,(R Z3979 u15 15)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1191,(R u121 Z2109 121),Z3378⟩,⟨Z495,(R u124 (R u91 Z1430 91) 124),(R u47 Z2439 47),Z3694⟩,⟨(R Z774 u111 111),Z1653,(R u101 (R u85 Z2742 85) 101),Z3898⟩,⟨(R u91 Z980 91),(R u101 Z1895 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z4000⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4131,(R u100 Z185 100),(R u100 Z185 100)⟩,Z1224,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3475⟩,⟨Z543,Z1501,(R (R Z2562 u52 52) u58 58),Z3758⟩,⟨Z811,Z1732,Z2792,(R Z3919 u15 15)⟩,⟨Z1038,(R u101 Z1936 101),Z3158,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4046,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1085 21),Z2025,(R u63 (R u47 Z3231 47) 63)⟩,⟨⟨Z401,Z4163,Z401,Z401⟩,(R (R Z1312 u28 28) u58 58),(R Z2353 u14 14),Z3569⟩,⟨(R (R Z588 u28 28) u44 44),(R u78 Z1545 78),(R Z2641 u123 123),Z3823⟩,⟨Z896,(R u100 Z1798 100),(R Z2858 u127 127),(R Z3964 u15 15)⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,(R u85 Z1157 85),Z2057,Z3325⟩,⟨Z463,(R (R u91 Z1390 91) u123 123),(R u78 Z2375 78),Z3644⟩,⟨(R u78 Z705 78),Z1608,(R u124 Z2688 124),Z3875⟩,⟨Z930,(R u100 Z1867 100),(R u57 Z2924 57),Z3984⟩⟩,⟨⟨⟨Z149,Z4116,Z149,Z149⟩,Z1195,(R (R Z2138 u44 44) u58 58),Z3412⟩,⟨Z499,(R u124 Z1436 124),(R (R Z2482 u108 108) u111 111),Z3710⟩,⟨Z794,Z1658,Z2764,Z3903⟩,⟨Z990,(R u101 (R Z1904 u69 69) 101),(R u124 (R (R (R Z3101 u108 108) u122 122) u123 123) 124),Z4004⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),Z4136,(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,Z1232,Z2276,Z3505⟩,⟨Z547,Z1513,Z2579,Z3762⟩,⟨(R u78 Z815 78),(R u100 Z1750 100),Z2802,Z3923⟩,⟨(R u21 Z1044 21),Z1957,(R (R Z3179 u58 58) u64 64),Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4032,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1061 85),(R u47 (R u37 Z1969 37) 47),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u78 Z291 78),Z4143,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u121 Z1268 121),(R u101 Z2310 101),Z3515⟩,⟨(R u91 Z555 91),(R u78 Z1529 78),(R Z2591 u122 122),Z3778⟩,⟨Z830,Z1755,Z2812,Z3930⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4069,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),(R u100 Z2043 100),Z3306⟩,⟨(R u1 Z421 1),Z1328,(R u78 Z2362 78),Z3614⟩,⟨(R Z614 u108 108),(R u63 Z1562 63),(R u124 Z2675 124),Z3830⟩,⟨Z901,Z1809,(R Z2882 u52 52),(R Z3971 u15 15)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4089,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1170 85),(R u57 Z2074 57),Z3335⟩,⟨Z479,(R u91 Z1422 91),(R u63 (R u47 Z2388 47) 63),Z3663⟩,⟨(R u78 Z719 78),(R (R Z1629 u28 28) u64 64),(R u124 (R u100 Z2693 100) 124),Z3880⟩,⟨Z943,(R u37 Z1879 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3991⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4122,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1201,(R (R Z2164 u108 108) u122 122),Z3434⟩,⟨Z512,(R u85 Z1481 85),(R Z2487 u108 108),Z3718⟩,⟨(R u78 Z804 78),(R u37 (R u1 Z1678 1) 37),Z2770,Z3909⟩,⟨(R (R Z1013 u28 28) u52 52),(R u37 Z1910 37),(R u57 Z3111 57),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4039,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1066 85),(R u101 Z1987 101),Z3199⟩,⟨⟨Z335,Z4149,Z335,Z335⟩,(R u121 Z1280 121),Z2330,Z3524⟩,⟨Z560,Z1537,(R (R Z2616 u52 52) u59 59),Z3786⟩,⟨(R u21 (R u1 Z849 1) 21),Z1765,(R u63 Z2823 63),Z3934⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4073,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u21 Z1130 21),(R u100 Z2048 100),(R Z3314 u127 127)⟩,⟨(R u65 Z441 65),(R Z1339 u122 122),(R u78 Z2368 78),Z3618⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u91 Z1584 91),(R u100 Z2679 100),Z3835⟩,⟨Z923,(R u100 Z1845 100),Z2893,(R Z3975 u15 15)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4094,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1188,(R u121 Z2100 121),Z3351⟩,⟨Z489,(R u91 Z1426 91),(R u47 (R Z2404 u15 15) 47),Z3670⟩,⟨Z761,Z1639,(R u37 (R u21 Z2719 21) 37),Z3884⟩,⟨(R u91 Z967 91),(R u101 Z1891 101),(R u121 Z2942 121),Z3997⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4127,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1219,Z2170,Z3443⟩,⟨Z539,(R u85 Z1493 85),Z2537,Z3749⟩,⟨Z808,(R u101 (R u65 Z1704 65) 101),Z2778,Z3913⟩,⟨Z1025,(R u101 Z1932 101),(R u121 Z3138 121),Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4043,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,(R Z2009 u111 111),(R Z3209 u122 122)⟩,⟨⟨Z379,Z4155,Z379,Z379⟩,Z1305,Z2343,Z3564⟩,⟨Z570,(R u78 Z1542 78),Z2630,Z3810⟩,⟨(R u85 (R u65 Z875 65) 85),(R Z1788 u36 36),Z2851,(R Z3961 u15 15)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4081,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),(R u100 Z2054 100),Z3321⟩,⟨Z455,(R u91 Z1372 91),Z2372,Z3635⟩,⟨(R u78 Z651 78),(R u91 Z1596 91),(R u124 Z2684 124),Z3868⟩,⟨Z927,(R u100 Z1854 100),Z2910,Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4100,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1192,Z2112,Z3399⟩,⟨(R u78 Z496 78),Z1432,Z2450,Z3696⟩,⟨(R Z775 u111 111),Z1654,(R u101 (R u85 Z2745 85) 101),Z3899⟩,⟨(R u91 Z982 91),(R u101 Z1896 101),(R u124 Z3096 124),Z4001⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4133,(R u100 Z186 100),(R u100 Z186 100)⟩,Z1225,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3495⟩,⟨(R u91 Z544 91),Z1504,(R (R Z2563 u52 52) u58 58),Z3759⟩,⟨Z812,(R Z1734 u36 36),Z2796,Z3920⟩,⟨Z1039,(R u101 Z1937 101),Z3166,Z4023⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4048,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1102,Z2031,(R (R u63 (R Z3233 u59 59) 63) u64 64)⟩,⟨Z403,(R Z1313 u58 58),Z2356,Z3570⟩,⟨(R (R Z589 u28 28) u44 44),(R u78 Z1546 78),(R Z2642 u123 123),Z3826⟩,⟨Z897,(R u100 Z1799 100),Z2859,(R Z3966 u15 15)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4085,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u85 Z1159 85),Z2061,Z3327⟩,⟨Z469,(R (R u91 Z1391 91) u123 123),Z2376,Z3645⟩,⟨(R u78 Z709 78),Z1609,(R u100 Z2689 100),Z3876⟩,⟨Z932,(R (R u100 Z1868 100) u108 108),(R u57 Z2925 57),Z3987⟩⟩,⟨⟨⟨Z155,Z4117,Z155,Z155⟩,Z1196,(R (R Z2140 u44 44) u58 58),Z3424⟩,⟨Z500,(R u124 Z1438 124),(R (R Z2483 u108 108) u111 111),Z3712⟩,⟨Z795,Z1659,Z2765,Z3904⟩,⟨Z995,Z1905,(R u124 (R (R (R Z3102 u108 108) u122 122) u123 123) 124),Z4005⟩⟩,⟨⟨⟨(R (R Z272 u5 5) u14 14),Z4137,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1235,(R u47 (R u37 Z2278 37) 47),Z3508⟩,⟨(R u91 Z548 91),Z1515,Z2580,Z3763⟩,⟨(R u78 Z816 78),(R u100 Z1751 100),Z2803,Z3925⟩,⟨(R u21 Z1050 21),Z1958,(R (R Z3180 u58 58) u64 64),Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4035,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1062 85),(R u37 Z1970 37),Z3186⟩,⟨⟨Z331,Z4144,Z331,Z331⟩,(R u121 Z1271 121),(R u101 Z2320 101),Z3517⟩,⟨Z556,(R u78 Z1532 78),(R Z2593 u122 122),Z3780⟩,⟨(R u21 (R u1 Z836 1) 21),Z1757,Z2813,Z3931⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),(R u100 Z2044 100),(R u124 Z3307 124)⟩,⟨Z429,(R Z1336 u122 122),(R u78 Z2365 78),Z3615⟩,⟨(R Z615 u108 108),(R (R Z1574 u15 15) u27 27),(R u100 Z2676 100),Z3831⟩,⟨Z903,Z1810,(R (R Z2884 u52 52) u64 64),(R Z3972 u15 15)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4090,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1171 85),(R u57 Z2080 57),Z3337⟩,⟨(R Z481 u14 14),(R u91 Z1423 91),(R u63 (R u47 Z2390 47) 63),Z3665⟩,⟨(R u78 Z720 78),(R (R Z1631 u28 28) u64 64),Z2700,Z3881⟩,⟨Z946,(R u37 (R Z1888 u5 5) 37),(R u121 Z2939 121),Z3992⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4124,(R u100 Z176 100),(R u100 Z176 100)⟩,Z1202,(R (R Z2166 u108 108) u122 122),Z3436⟩,⟨Z516,(R u85 Z1482 85),Z2488,Z3742⟩,⟨(R u78 Z805 78),(R u101 (R u65 Z1692 65) 101),Z2771,Z3910⟩,⟨(R (R Z1014 u28 28) u52 52),(R u37 Z1911 37),(R u57 Z3112 57),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4040,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1068 85),(R u101 Z1996 101),(R Z3205 u122 122)⟩,⟨⟨Z344,Z4150,Z344,Z344⟩,Z1288,Z2335,Z3525⟩,⟨Z565,(R u78 Z1538 78),(R Z2617 u52 52),Z3787⟩,⟨(R u85 (R u65 Z862 65) 85),Z1782,(R u63 Z2824 63),Z3935⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4074,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u21 Z1131 21),(R u100 Z2049 100),Z3317⟩,⟨(R u65 Z446 65),(R Z1340 u122 122),Z2369,Z3619⟩,⟨(R u78 Z645 78),(R u91 Z1585 91),(R u124 (R u100 Z2681 100) 124),Z3854⟩,⟨Z924,(R u100 Z1848 100),Z2899,(R Z3976 u15 15)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4095,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,(R u121 Z2102 121),Z3353⟩,⟨(R u78 Z491 78),(R u124 (R u91 Z1427 91) 124),Z2435,Z3689⟩,⟨(R Z772 u111 111),Z1647,(R u37 (R u21 Z2720 21) 37),Z3895⟩,⟨(R u91 Z970 91),(R u101 Z1892 101),(R u121 Z2943 121),Z3998⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4128,(R u100 Z182 100),(R u100 Z182 100)⟩,Z1220,(R (R Z2194 u44 44) u59 59),Z3449⟩,⟨(R u91 Z541 91),Z1496,Z2541,Z3752⟩,⟨Z809,Z1712,Z2790,Z3914⟩,⟨Z1029,(R u101 Z1933 101),(R u121 Z3150 121),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4044,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1077 21),Z2011,(R Z3210 u122 122)⟩,⟨⟨Z396,Z4158,Z396,Z396⟩,(R (R Z1310 u28 28) u58 58),Z2346,Z3566⟩,⟨Z576,(R u78 Z1543 78),Z2636,Z3816⟩,⟨Z883,(R u100 Z1796 100),(R Z2853 u127 127),(R Z3962 u15 15)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4082,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R u100 Z2055 100),Z3322⟩,⟨Z459,(R u91 Z1375 91),(R u78 Z2373 78),Z3639⟩,⟨Z656,(R Z1603 u127 127),(R u100 Z2685 100),Z3873⟩,⟨Z928,(R (R u100 Z1865 100) u108 108),Z2911,Z3982⟩⟩,⟨⟨⟨Z139,Z4114,Z139,Z139⟩,Z1193,Z2117,Z3403⟩,⟨(R u78 Z497 78),(R u124 Z1433 124),(R (R Z2461 u44 44) u64 64),Z3707⟩,⟨(R Z776 u111 111),Z1655,(R u101 (R u85 Z2746 85) 101),Z3900⟩,⟨Z985,(R u101 Z1898 101),(R u124 (R (R (R Z3099 u108 108) u122 122) u123 123) 124),Z4002⟩⟩,⟨⟨⟨(R u100 Z187 100),Z4134,(R u100 Z187 100),(R u100 Z187 100)⟩,Z1229,(R (R Z2220 u108 108) u123 123),Z3500⟩,⟨Z545,Z1507,(R (R Z2565 u52 52) u58 58),Z3760⟩,⟨Z813,(R Z1735 u36 36),Z2797,Z3921⟩,⟨Z1040,(R u101 Z1939 101),Z3167,Z4024⟩⟩⟩,⟨⟨⟨⟨Z35,Z4065,Z35,Z35⟩,(R u85 Z1103 85),(R Z2033 u36 36),(R u124 Z3301 124)⟩,⟨Z404,(R (R Z1314 u28 28) u58 58),Z2358,Z3604⟩,⟨(R (R Z590 u28 28) u44 44),Z1548,(R Z2644 u123 123),Z3827⟩,⟨Z898,(R u100 Z1800 100),Z2863,(R Z3967 u15 15)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4086,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),Z2064,Z3328⟩,⟨Z473,(R (R u91 Z1392 91) u123 123),(R u47 Z2383 47),Z3649⟩,⟨(R u78 Z715 78),Z1614,(R u124 (R u100 Z2690 100) 124),Z3877⟩,⟨Z933,(R (R u100 Z1869 100) u108 108),(R u57 Z2926 57),Z3988⟩⟩,⟨⟨⟨Z158,Z4118,Z158,Z158⟩,Z1197,(R (R Z2141 u44 44) u58 58),Z3427⟩,⟨(R u78 Z502 78),(R u124 Z1439 124),(R (R Z2484 u108 108) u111 111),Z3713⟩,⟨Z796,(R u37 (R u1 Z1666 1) 37),Z2766,Z3905⟩,⟨(R Z1010 u28 28),(R u37 Z1906 37),(R u124 (R (R Z3104 u108 108) u122 122) 124),Z4006⟩⟩,⟨⟨⟨(R u78 Z284 78),Z4139,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u57 Z1242 57),(R u37 Z2281 37),Z3509⟩,⟨(R u91 Z550 91),Z1518,Z2583,Z3764⟩,⟨(R u78 Z817 78),(R u100 Z1752 100),Z2804,Z3926⟩,⟨(R u21 Z1052 21),(R u37 Z1959 37),(R (R Z3181 u58 58) u64 64),Z4028⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
