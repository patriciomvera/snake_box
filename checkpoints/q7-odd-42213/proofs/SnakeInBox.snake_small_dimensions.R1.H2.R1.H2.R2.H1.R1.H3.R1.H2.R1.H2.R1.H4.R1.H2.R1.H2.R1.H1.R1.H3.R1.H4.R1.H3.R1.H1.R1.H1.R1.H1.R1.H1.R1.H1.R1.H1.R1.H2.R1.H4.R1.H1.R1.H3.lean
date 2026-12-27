import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2751765 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (lf 125906229502117) (lf 127008023060679) (lf 59380406452260)) (node (node (lf 40134926016521) (lf 548894) (lf 40134926016521) (lf 40134926016521)) (lf 7315365933) (lf 5436465223) (lf 16980484301)) (node (node (lf 29139004497941) (lf 12080472116) (lf 29139004497941) (lf 29139004497941)) (lf 103916265447589) (lf 14295802005) (lf 16846119099)) (node (node (lf 101715094446217) (lf 136354743648356) (lf 101715094446217) (lf 101715094446217)) (lf 1564735) (lf 16980385997) (lf 3195173))) (node (node (node (lf 1597587) (lf 117657408552976) (lf 1597587) (lf 1597587)) (lf 15503581351) (lf 43985364631560) (lf 60480052314150)) (node (node (lf 92919001391241) (lf 12080930868) (lf 92919001391241) (lf 92919001391241)) (lf 3154436111) (lf 16040714383) (lf 16040714415)) (node (node (lf 86321931657349) (lf 15436636262) (lf 86321931657349) (lf 86321931657349)) (lf 104465954128022) (lf 999917878962176198) (lf 141304358985919)) (node (node (lf 119859250954395) (lf 17047715966) (lf 119859250954395) (lf 119859250954395)) (lf 507952) (lf 53332690001999) (lf 3178801))) (node (node (node (lf 11074183301) (lf 116558433779736) (lf 11074183301) (lf 11074183301)) (lf 97318121808009) (lf 745549) (lf 128108608659625)) (node (node (lf 113811198713999) (lf 15436374118) (lf 113811198713999) (lf 113811198713999)) (lf 3288719377) (lf 114912724066449) (lf 1153051262549885104)) (node (node (lf 17044108140551) (lf 13422649416) (lf 17044108140551) (lf 17044108140551)) (lf 4228358203) (lf 136904298930389) (lf 141304224751841)) (node (lf 123705863938201) (lf 55530236715013) (lf 123710025195735) (lf 3211591))) (node (node (node (lf 11208351879) (lf 13087506460) (lf 11208351879) (lf 11208351879)) (lf 1433773) (lf 1053962173398220994) (lf 136904835670185)) (node (node (lf 3422740499) (lf 123156577386536) (lf 3422740499) (lf 3422740499)) (lf 11289668610479358230546) (lf 14698586323) (lf 141303956054201)) (node (node (lf 13745371906056) (lf 126458199326806) (lf 13745371906056) (lf 13745371906056)) (lf 4094124061) (lf 549490837693284378) (lf 3293449)) (node (lf 55528357437477) (lf 8412634141899923931268) (lf 15101272273) (lf 3195219)))) (node (node (node (node (lf 286727) (lf 3342715) (lf 286727) (lf 286727)) (lf 8412526037914533249156) (lf 118211393151111) (lf 1062977070778040484)) (node (node (lf 84122371432583) (lf 14362001438) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 6375989319) (lf 139104127590573)) (node (node (lf 46732801155093) (lf 139650057355316) (lf 46732801155093) (lf 46732801155093)) (lf 846777897163571348) (lf 51682885648454) (lf 17249050813)) (node (node (lf 7969714099905612644488) (lf 15772467302) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 8523341871) (lf 14295867549) (lf 3326245))) (node (node (node (lf 2483101701) (lf 136349106503696) (lf 2483101701) (lf 2483101701)) (lf 26940786663461) (lf 114912455614601) (lf 131407277777063)) (node (node (lf 6198790635083801870468) (lf 1597603) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11879702695) (lf 53331750412305) (lf 16040960233)) (node (node (lf 117108257235077) (lf 1925315) (lf 117108257235077) (lf 117108257235077)) (lf 12416622761) (lf 999917328870719638) (lf 1153061709118554334)) (node (lf 15944663597068) (lf 581699) (lf 53332689936415) (lf 3277107))) (node (node (node (lf 1105927) (lf 126454038577176) (lf 1105927) (lf 1105927)) (lf 8560118009301034123428) (lf 876623) (lf 136904835915977)) (node (node (lf 360314359609655304) (lf 1925283) (lf 360314359609655304) (lf 360314359609655304)) (lf 11215841098488869093392) (lf 15101206729) (lf 811091)) (node (node (lf 10256524826167014998022) (lf 139651399532616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 4228341811) (lf 136903762026649) (lf 3162371)) (node (lf 123156108116112) (lf 97926681079912863791333380) (lf 140202833862863) (lf 3342663))) (node (node (node (lf 13356032135) (lf 123155772080156) (lf 13356032135) (lf 13356032135)) (lf 1532079) (lf 5436448781) (lf 909419)) (node (node (lf 14161191059) (lf 15771959336) (lf 14161191059) (lf 14161191059)) (lf 1532083) (lf 14698569875) (lf 136904768684216)) (node (node (lf 1677901832) (lf 16913186902) (lf 1677901832) (lf 1677901832)) (lf 4094009373) (lf 14967070931) (lf 3178773)) (node (lf 55528894341157) (lf 47834058006599) (lf 9445746397715736690848) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 9663963152) (lf 1106053) (lf 1106053)) (lf 56627600613383) (lf 8486466157489704943750) (lf 1892455)) (node (node (lf 110511187370119) (lf 876574) (lf 110511187370119) (lf 110511187370119)) (lf 12684992653) (lf 14966989007) (lf 69826438291503)) (node (node (lf 83418980732527781374738436) (lf 14228676692) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819308723) (lf 122610110882003) (lf 69827243663423)) (node (node (lf 7969822190145161560200) (lf 16643981419) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 17114325179) (lf 1135030266031145116) (lf 3309863))) (node (node (node (lf 4630814725) (lf 10200793112) (lf 4630814725) (lf 4630814725)) (lf 22542538801160) (lf 8560262142083443769540) (lf 1071984270166999238)) (node (node (lf 95117487743109) (lf 14228414548) (lf 95117487743109) (lf 95117487743109)) (lf 12819226791) (lf 12396644407632502292496) (lf 17248919785)) (node (node (lf 117110136348821) (lf 2064579) (lf 117110136348821) (lf 117110136348821)) (lf 16711622825) (lf 119311441764505) (lf 1148555359906676926)) (node (lf 52228882915351) (lf 1630403) (lf 69825364451359) (lf 3277117))) (node (node (node (lf 4764803079) (lf 16912678936) (lf 4764803079) (lf 4764803079)) (lf 8560118009301034107016) (lf 1679555) (lf 15638241481)) (node (node (lf 7674638247921714299016) (lf 17046683683) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 1728595) (lf 2056419)) (node (node (lf 10268893319) (lf 126458065109076) (lf 10268893319) (lf 10268893319)) (lf 16845873339) (lf 136903761928345) (lf 3252619)) (node (lf 417827) (lf 112713432342661) (lf 1144037465621479630) (lf 3293515))) (node (node (node (lf 40133852209159) (lf 15771861020) (lf 40133852209159) (lf 40133852209159)) (lf 1053944579064430754) (lf 14027432133) (lf 1958123)) (node (node (lf 7748434236364146507923) (lf 12080144436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33538661834773) (lf 5704925252) (lf 8523833403)) (node (node (lf 88520954929289) (lf 15033262176) (lf 88520954929289) (lf 88520954929289)) (lf 139100906021045) (lf 16980386011) (lf 3211543)) (node (lf 88255274414894044026257412) (lf 56629748359175) (lf 15504023779) (lf 3195245)))) (node (node (node (node (lf 1204359) (lf 9664225296) (lf 1204359) (lf 1204359)) (lf 11342766215) (lf 44535120453641) (lf 61029808136231)) (node (node (lf 110510650499205) (lf 17046683678) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 16040714439) (lf 16040911055)) (node (node (lf 117108257235091) (lf 15033983072) (lf 117108257235091) (lf 117108257235091)) (lf 12416508055) (lf 122610110881943) (lf 69827176546366)) (node (node (lf 10404369013426501148690) (lf 17046683755) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 4161241136) (lf 1826911) (lf 3244331))) (node (node (node (lf 13221568645) (lf 98966247473176) (lf 13221568645) (lf 13221568645)) (lf 92919941079177) (lf 8560262142083443769480) (lf 1071983720075411622)) (node (node (lf 25840603766799) (lf 15033720928) (lf 25840603766799) (lf 25840603766799)) (lf 16040583343) (lf 123709085573265) (lf 1153052362330144944)) (node (node (lf 7822230220957683957892) (lf 117661166649416) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 136901614280857) (lf 136903762043081) (lf 17249067257)) (node (lf 423372451913875478) (lf 46734412161093) (lf 69825364353055) (lf 3195205))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (lf 876589) (lf 1794255) (lf 128108474212521)) (node (node (lf 1204243) (lf 13087604776) (lf 1204243) (lf 1204243)) (lf 797232803100295312) (lf 6107619411) (lf 1859763)) (node (node (lf 14429642887) (lf 16913170516) (lf 14429642887) (lf 14429642887)) (lf 16845856923) (lf 9150593986187708924056) (lf 3326211)) (node (lf 1466531) (lf 125908377247941) (lf 6510329936) (lf 3244369))) (node (node (node (lf 40133852209157) (lf 286750) (lf 40133852209157) (lf 40133852209157)) (lf 3288702989) (lf 15906480325) (lf 1639370194860736556)) (node (node (lf 46730922074131) (lf 117659824472116) (lf 46730922074131) (lf 46730922074131)) (lf 32988906012692) (lf 14564368595) (lf 16980599003)) (node (node (lf 119307280507017) (lf 139653010145376) (lf 119307280507017) (lf 119307280507017)) (lf 139100905971869) (lf 16980336797) (lf 3244315)) (node (lf 99517145063557) (lf 98531217785703672605851654) (lf 59930162274341) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3187075) (lf 155653) (lf 155653)) (lf 125906229436549) (lf 118210990497927) (lf 128108474179749)) (node (node (lf 40134926082057) (lf 1597470) (lf 40134926082057) (lf 40134926082057)) (lf 3984766962290204639244) (lf 6376005711) (lf 16980484269)) (node (node (lf 46731190542357) (lf 15772057652) (lf 46731190542357) (lf 46731190542357)) (lf 101716973625493) (lf 972894631594852500) (lf 9372081034554964132026)) (node (node (lf 119307280490633) (lf 16913301604) (lf 119307280490633) (lf 119307280490633)) (lf 4228341791) (lf 15101173917) (lf 3227941))) (node (node (node (lf 873787397950718084) (lf 123154966773776) (lf 873787397950718084) (lf 873787397950718084)) (lf 15503515783) (lf 43985364615176) (lf 495452590436827174)) (node (node (lf 110511187435657) (lf 548899) (lf 110511187435657) (lf 110511187435657)) (lf 7449468967) (lf 8781650092566125265038) (lf 140203773452495)) (node (node (lf 99516339658901) (lf 876611) (lf 99516339658901) (lf 99516339658901)) (lf 101167016493206) (lf 999917878962176150) (lf 141304358756543)) (node (lf 1286173) (lf 491568) (lf 69825498701911) (lf 3211569))) (node (node (node (lf 13221666949) (lf 117657945423896) (lf 13221666949) (lf 13221666949)) (lf 128104984289445) (lf 876621) (lf 16712016103)) (node (node (lf 113261375774854) (lf 876579) (lf 113261375774854) (lf 113261375774854)) (lf 3288703017) (lf 15101206733) (lf 1007715)) (node (node (lf 47830836387863) (lf 15772221512) (lf 47830836387863) (lf 47830836387863)) (lf 4094124083) (lf 123709622493337) (lf 17249050849)) (node (lf 123705863938193) (lf 55531042086981) (lf 140202833862875) (lf 3227975))) (node (node (node (lf 13355835527) (lf 109961632350236) (lf 13355835527) (lf 13355835527)) (lf 1417379) (lf 1679437) (lf 9150634525732254580904)) (node (node (lf 5570224147) (lf 125355600674856) (lf 5570224147) (lf 5570224147)) (lf 1482931) (lf 14295916691) (lf 140754200363224)) (node (node (lf 13745371906056) (lf 14362173526) (lf 13745371906056) (lf 13745371906056)) (lf 33539064504349) (lf 1827035) (lf 3195149)) (node (lf 29139809902597) (lf 8412670170696942895236) (lf 17248821457) (lf 3162463)))) (node (node (node (node (lf 548871) (lf 83572547584016) (lf 548871) (lf 548871)) (lf 8412526040113556504708) (lf 127008023044231) (lf 1044961022799544484)) (node (node (lf 92918464454791) (lf 15033171998) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 7449731143) (lf 9298226494919463764140)) (node (node (lf 46732801187861) (lf 13422362691) (lf 46732801187861) (lf 46732801187861)) (lf 828761849185206420) (lf 51682885648406) (lf 16980484285)) (node (node (lf 7969822190145161576596) (lf 136354877866086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8523341855) (lf 16980287645) (lf 3211559))) (node (node (node (lf 4630585349) (lf 16912613392) (lf 4630585349) (lf 4630585349)) (lf 26940786663433) (lf 119310502125705) (lf 128108608413863)) (node (node (lf 7379454313395251101828) (lf 13422362659) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12819243183) (lf 53331750395977) (lf 17248936173)) (node (node (lf 117110136316053) (lf 16643981379) (lf 117110136316053) (lf 117110136316053)) (lf 12416622745) (lf 123709622509781) (lf 1153061709118554302)) (node (lf 32987295154188) (lf 680003) (lf 69825498701855) (lf 3309875))) (node (node (node (lf 1006706695) (lf 10201423896) (lf 1006706695) (lf 1006706695)) (lf 8560081976655523119240) (lf 876635) (lf 136904835915945)) (node (node (lf 88520417992841) (lf 16644333688) (lf 88520417992841) (lf 88520417992841)) (lf 97318524493969) (lf 123709085524113) (lf 811059)) (node (node (lf 10256777031044682629126) (lf 117661971955796) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 8254906427) (lf 136904298930377) (lf 3187075)) (node (lf 1335331) (lf 97926681115943859833552900) (lf 140202699612375) (lf 3162443))) (node (node (node (lf 1122313) (lf 125354795368476) (lf 1122313) (lf 1122313)) (lf 1925295) (lf 7315497029) (lf 876643)) (node (node (lf 12013723795) (lf 136350717116456) (lf 12013723795) (lf 12013723795)) (lf 1466515) (lf 8043744303020015894674) (lf 1153058409375531192)) (node (node (lf 1677885448) (lf 139652339056726) (lf 1677885448) (lf 1677885448)) (lf 33538661785629) (lf 16846151899) (lf 3227925)) (node (lf 55528894275589) (lf 56630151028807) (lf 1859683) (lf 3342687)))) (node (node (node (node (lf 1204357) (lf 10939924496) (lf 1204357) (lf 1204357)) (lf 10846892702916925472774) (lf 1646665) (lf 61029808365639)) (node (node (lf 110512261111943) (lf 1925150) (lf 110512261111943) (lf 110512261111943)) (lf 15906349229) (lf 16040730831) (lf 13503516619794991923246)) (node (node (lf 83418980840616371454885892) (lf 14362001475) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 12416606375) (lf 119311441748167) (lf 69827243532351)) (node (node (lf 50029859676187) (lf 16644923512) (lf 50029859676187) (lf 50029859676187)) (lf 17114325167) (lf 1135030266031079580) (lf 3326247))) (node (node (node (lf 9463472261) (lf 10200834072) (lf 9463472261) (lf 9463472261)) (lf 26391030841352) (lf 7969930299079227113608) (lf 1071984270166999206)) (node (node (lf 95118293082253) (lf 14362001443) (lf 95118293082253) (lf 95118293082253)) (lf 11745419407) (lf 123709085573321) (lf 15906513073)) (node (node (lf 117110136283269) (lf 17046683715) (lf 117110136283269) (lf 117110136283269)) (lf 16711622809) (lf 123709622509769) (lf 141304359002361)) (node (lf 52231030431767) (lf 1728707) (lf 69825364418639) (lf 3211583))) (node (node (node (lf 2617368583) (lf 139648178307096) (lf 2617368583) (lf 2617368583)) (lf 385069) (lf 1794253) (lf 15638241449)) (node (node (lf 7674638256168252850316) (lf 17046986878) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686313) (lf 5839167571) (lf 2056403)) (node (node (lf 118207768879239) (lf 14227955796) (lf 118207768879239) (lf 118207768879239)) (lf 12819325083) (lf 9150593986187843240136) (lf 3260675)) (node (lf 811043) (lf 125908377215173) (lf 1843297) (lf 3342667))) (node (node (node (lf 40134925950983) (lf 136349911810076) (lf 40134925950983) (lf 40134925950983)) (lf 1417261) (lf 1712333) (lf 1925347)) (node (node (lf 1220629) (lf 13087703092) (lf 1220629) (lf 1220629)) (lf 29140480991253) (lf 5704925204) (lf 8255135803)) (node (node (lf 101715631349911) (lf 15772418144) (lf 101715631349911) (lf 101715631349911)) (lf 139100906021021) (lf 15101288605) (lf 3277079)) (node (lf 99517413531813) (lf 56630687948871) (lf 8634112179769926238370) (lf 3309933)))) (node (node (node (node (lf 1335431) (lf 13087408144) (lf 1335431) (lf 1335431)) (lf 15503532199) (lf 44535120437257) (lf 60480052543558)) (node (node (lf 92919001325701) (lf 11274616867) (lf 92919001325701) (lf 92919001325701)) (lf 3288719375) (lf 13893165199) (lf 16040911023)) (node (node (lf 99516339626131) (lf 15301640259) (lf 99516339626131) (lf 99516339626131)) (lf 12819259559) (lf 119311441649815) (lf 69827176415294)) (node (node (lf 102814874558611) (lf 17047576702) (lf 102814874558611) (lf 102814874558611)) (lf 4161241136) (lf 53332690034775) (lf 3260715))) (node (node (node (lf 10000375941) (lf 10201096216) (lf 10000375941) (lf 10000375941)) (lf 128104447402149) (lf 8560262142083443753096) (lf 15638257893)) (node (node (lf 25840603750407) (lf 15301640227) (lf 25840603750407) (lf 25840603750407)) (lf 16040452239) (lf 14027448465) (lf 1071986469257216176)) (node (node (lf 1237015) (lf 123158724870216) (lf 1237015) (lf 1237015)) (lf 136901614182553) (lf 119311441666201) (lf 141304358969569)) (node (lf 423372451913875470) (lf 55530505183301) (lf 105784551419033653416149022) (lf 3227973))) (node (node (node (lf 10134560903) (lf 92369446043676) (lf 10134560903) (lf 10134560903)) (lf 876591) (lf 1925327) (lf 16712016073)) (node (node (lf 1543675923) (lf 109962437656616) (lf 1543675923) (lf 1543675923)) (lf 1466419) (lf 5839151123) (lf 1728691)) (node (node (lf 963853893275631750) (lf 139652204838996) (lf 963853893275631750) (lf 963853893275631750)) (lf 9224227824150620029082) (lf 6376087635) (lf 3350935)) (node (lf 1859747) (lf 125907840311429) (lf 794704) (lf 3260753))) (node (node (node (lf 40134925950981) (lf 1335326) (lf 40134925950981) (lf 40134925950981)) (lf 7315267629) (lf 13758931085) (lf 16980484325)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 29140413874196) (lf 14564368581) (lf 16980598971)) (node (node (lf 88520954912905) (lf 126459138850916) (lf 88520954912905) (lf 88520954912905)) (lf 139100905906333) (lf 15101239501) (lf 3277083)) (node (lf 125906229469349) (lf 118211393167559) (lf 59380406698052) (lf 3285391))))) (node (node (node (node (node (lf 286725) (lf 3219847) (lf 286725) (lf 286725)) (lf 6641602578041397330052) (lf 127007083520135) (lf 130307497435301)) (node (node (lf 79791760533807327459983364) (lf 13422362654) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686309) (lf 7449747535) (lf 15906480301)) (node (node (lf 29138736029701) (lf 136351522422836) (lf 29138736029701) (lf 29138736029701)) (lf 103915996881045) (lf 1761367) (lf 141304224768189)) (node (node (lf 119307817394313) (lf 139653278580836) (lf 119307817394313) (lf 119307817394313)) (lf 8523341883) (lf 16980385949) (lf 3260709))) (node (node (node (lf 1089541) (lf 125353990062096) (lf 1089541) (lf 1089541)) (lf 8486285992611741450374) (lf 119310502125765) (lf 128108608643271)) (node (node (lf 110512261177481) (lf 1597475) (lf 110512261177481) (lf 110512261177481)) (lf 4228243471) (lf 1712209) (lf 131407143362735)) (node (node (lf 117108525703317) (lf 1925187) (lf 117108525703317) (lf 117108525703317)) (lf 104465954029718) (lf 972895731106496662) (lf 140204578693311)) (node (lf 33537051025429) (lf 1597507) (lf 53332690001951) (lf 3195187))) (node (node (node (lf 13221798021) (lf 123155503644696) (lf 13221798021) (lf 13221798021)) (lf 128105521160329) (lf 647235) (lf 15638257865)) (node (node (lf 1187857) (lf 1925155) (lf 1187857) (lf 1187857)) (lf 3288702993) (lf 123709085556881) (lf 1007699)) (node (node (lf 47830433718279) (lf 136352864600136) (lf 47830433718279) (lf 47830433718279)) (lf 4094124059) (lf 136903762026697) (lf 17249018081)) (node (lf 123705863905425) (lf 55531042021381) (lf 123710025162959) (lf 3260743))) (node (node (node (lf 11208417415) (lf 116558702215196) (lf 11208417415) (lf 11208417415)) (lf 1532077) (lf 5436448837) (lf 1925227)) (node (node (lf 10134659219) (lf 126455112319016) (lf 10134659219) (lf 10134659219)) (lf 12550840499) (lf 14698602707) (lf 140754200363192)) (node (node (lf 1677901844) (lf 15772336214) (lf 1677901844) (lf 1677901844)) (lf 4094074925) (lf 1794259) (lf 3326221)) (node (lf 55528894308389) (lf 8412670172895966150788) (lf 15101206689) (lf 3211615)))) (node (node (node (node (lf 548883) (lf 85771570872336) (lf 548883) (lf 548883)) (lf 1368103) (lf 7896134315035445444742) (lf 1062975421309026468)) (node (node (lf 110510650499207) (lf 15301640222) (lf 110510650499207) (lf 110510650499207)) (lf 11611185293) (lf 7449862223) (lf 1957999)) (node (node (lf 46732801122309) (lf 13423370312) (lf 46732801122309) (lf 46732801122309)) (lf 846776247694688404) (lf 47834259308566) (lf 1153060609606910140)) (node (node (lf 7969822186296669536392) (lf 16913317990) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 69823216705567) (lf 16980222109) (lf 3227943))) (node (node (node (lf 2483200005) (lf 139647641436176) (lf 2483200005) (lf 2483200005)) (lf 26940786647049) (lf 119311039013061) (lf 127008828350631)) (node (node (lf 9887797121270329483268) (lf 13423108168) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11879702671) (lf 53331750363153) (lf 17248936145)) (node (node (lf 99516339626117) (lf 16644595832) (lf 99516339626117) (lf 99516339626117)) (lf 16711622837) (lf 119311441764553) (lf 1153061709118423230)) (node (lf 12684894365) (lf 811075) (lf 69825364451415) (lf 3178813))) (node (node (node (lf 1543577607) (lf 15771828248) (lf 1543577607) (lf 1543577607)) (lf 8560118005452542083208) (lf 12175328519692063703106) (lf 128108608430249)) (node (node (lf 6493974569610265067656) (lf 2064419) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702697) (lf 14027399313) (lf 679987)) (node (node (lf 10268893331) (lf 123159530176596) (lf 10268893331) (lf 10268893331)) (lf 12819341499) (lf 123709622395033) (lf 3195139)) (node (lf 303139) (lf 117111747322053) (lf 140202699579599) (lf 3195211))) (node (node (node (lf 13745036271623) (lf 126454307012636) (lf 13745036271623) (lf 13745036271623)) (lf 1532067) (lf 5167947789) (lf 1007723)) (node (node (lf 14161207443) (lf 16912810024) (lf 14161207443) (lf 14161207443)) (lf 12550824083) (lf 1744981) (lf 2056315)) (node (node (lf 84122774184073) (lf 125359358771296) (lf 84122774184073) (lf 84122774184073)) (lf 11658617006051033448476) (lf 14698569883) (lf 3277077)) (node (lf 88253503491431971867082756) (lf 56630687899719) (lf 6913040483) (lf 3342691)))) (node (node (node (node (lf 1335429) (lf 92368640737296) (lf 1335429) (lf 1335429)) (lf 10847144907794593103878) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 84122371432581) (lf 16643981342) (lf 84122371432581) (lf 84122371432581)) (lf 8707709976289488437388) (lf 14027448463) (lf 13503584176538449985582)) (node (node (lf 86321931657363) (lf 14362894422) (lf 86321931657363) (lf 86321931657363)) (lf 12819308711) (lf 119311441748119) (lf 69826438225983)) (node (node (lf 10404224882845128286226) (lf 2064491) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 139650796044462) (lf 1135026967093543068) (lf 3162411))) (node (node (node (lf 10000343173) (lf 10939990040) (lf 10000343173) (lf 10000343173)) (lf 26391030824968) (lf 8560226109437932765320) (lf 1044962122311188646)) (node (node (lf 95118293049477) (lf 14362632278) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 14027448521) (lf 17248690353)) (node (node (lf 6641530511650192507012) (lf 17047249022) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 101716973658265) (lf 136904298930391) (lf 17249067261)) (node (lf 279240221072211982) (lf 1859779) (lf 52232641437727) (lf 3350935))) (node (node (node (lf 2617434119) (lf 10469228572) (lf 2617434119) (lf 2617434119)) (lf 368675) (lf 1925325) (lf 136904835899593)) (node (node (lf 7674638256168252850312) (lf 98967321215016) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 11879686289) (lf 6107603027) (lf 2056371)) (node (node (lf 14429659287) (lf 15772319828) (lf 14429659287) (lf 14429659287)) (lf 16845889723) (lf 8265118743802991411352) (lf 3293443)) (node (lf 1351843) (lf 117111478853765) (lf 6510329936) (lf 3178833))) (node (node (node (lf 13745036271621) (lf 16912711708) (lf 13745036271621) (lf 13745036271621)) (lf 3288703013) (lf 15906513101) (lf 2056427)) (node (node (lf 15944596496403) (lf 109963242962996) (lf 15944596496403) (lf 15944596496403)) (lf 33538661720085) (lf 46734747664404) (lf 13946306040904549089338)) (node (node (lf 119307817394327) (lf 136354475212896) (lf 119307817394327) (lf 119307817394327)) (lf 103915996946589) (lf 16980336853) (lf 3293463)) (node (lf 95119098552453) (lf 56630687883271) (lf 1876069) (lf 3342701)))) (node (node (node (node (lf 1597575) (lf 109960827043856) (lf 1597575) (lf 1597575)) (lf 127004935774343) (lf 43985364631620) (lf 60480052543526)) (node (node (lf 110511187370117) (lf 11275624488) (lf 110511187370117) (lf 110511187370117)) (lf 7449485359) (lf 16040845519) (lf 17114718415)) (node (node (lf 117108525670547) (lf 15302418532) (lf 117108525670547) (lf 117108525670547)) (lf 12819161239) (lf 122609976631447) (lf 69826371108926)) (node (node (lf 120407060603027) (lf 16913465464) (lf 120407060603027) (lf 120407060603027)) (lf 507964) (lf 69825498701915) (lf 3309867))) (node (node (node (lf 11074117765) (lf 13087473688) (lf 11074117765) (lf 11074117765)) (lf 128105521160359) (lf 647245) (lf 136904835916005)) (node (node (lf 9961593105863934074886) (lf 15302156388) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 1450033) (lf 123709085556937) (lf 1153052362329948336)) (node (node (lf 17044108140563) (lf 125357748158536) (lf 17044108140563) (lf 17044108140563)) (lf 1116994424494424216) (lf 136903762043033) (lf 17249067233)) (node (lf 423372451913842702) (lf 55531042054213) (lf 105785658228184424664121374) (lf 3293509))) (node (node (node (lf 11208302727) (lf 98966515908636) (lf 11208302727) (lf 11208302727)) (lf 876603) (lf 1794243) (lf 16712016041)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (lf 3959857203) (lf 102157552558725185994768402) (lf 137454121795762)) (node (node (lf 1253401) (lf 123159664394326) (lf 1253401) (lf 1253401)) (lf 1548349) (lf 8255168603) (lf 3178761)) (node (lf 1351717) (lf 125908377182341) (lf 15101321433) (lf 3293521))) (node (node (node (lf 22541666230281) (lf 11274616862) (lf 22541666230281) (lf 22541666230281)) (lf 4094009381) (lf 1941709) (lf 15906676941)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 32988905898004) (lf 14564368533) (lf 17114816731)) (node (node (lf 101715631349909) (lf 15301697636) (lf 101715631349909) (lf 101715631349909)) (lf 851282596235411612) (lf 16980386005) (lf 3293467)) (node (lf 125905424130181) (lf 127007486189767) (lf 59380406698020) (lf 3309935))))) (node (node (node (node (node (lf 155655) (lf 3309947) (lf 155655) (lf 155655)) (lf 8412490009117514285188) (lf 127008023109831) (lf 1062977070778040516)) (node (node (lf 79791760605864921497911300) (lf 14227767326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 12685025453) (lf 5436465167) (lf 139104127590605)) (node (node (lf 46730922074117) (lf 16912908340) (lf 46730922074117) (lf 46730922074117)) (lf 846777897163571364) (lf 52232641372183) (lf 16980598973)) (node (node (lf 6789122479188201341064) (lf 15435915366) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 4228243487) (lf 16980287693) (lf 3309861))) (node (node (node (lf 1409359877) (lf 15771762704) (lf 1409359877) (lf 1409359877)) (lf 1384489) (lf 119311039013063) (lf 131407277777095)) (node (node (lf 110512261243017) (lf 1335363) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 53331750412361) (lf 9372022478413690945710)) (node (node (lf 99516071190661) (lf 1597547) (lf 99516071190661) (lf 99516071190661)) (lf 104465551376534) (lf 999917878962077846) (lf 140203773386943)) (node (lf 33537050976269) (lf 565315) (lf 69825498701903) (lf 3227955))) (node (node (node (lf 7231862348606289805445) (lf 125354526933016) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6789194545579406164104) (lf 745551) (lf 15638257833)) (node (node (lf 360314359609671688) (lf 1335403) (lf 360314359609671688) (lf 360314359609671688)) (lf 3288670225) (lf 14027432081) (lf 1007667)) (node (node (lf 47830836371463) (lf 16913072200) (lf 47830836371463) (lf 47830836371463)) (lf 8254890043) (lf 119311307448473) (lf 1157564759124410592)) (node (lf 88521156264080) (lf 97926090784102505085681668) (lf 140202833862871) (lf 3293511))) (node (node (node (lf 13355901063) (lf 117658213859356) (lf 13355901063) (lf 13355901063)) (lf 1433763) (lf 7315529805) (lf 893035)) (node (node (lf 12013707411) (lf 11275165736) (lf 12013707411) (lf 12013707411)) (lf 12148170899) (lf 14430134419) (lf 140754200232120)) (node (node (lf 13745371906056) (lf 136353804124246) (lf 13745371906056) (lf 13745371906056)) (lf 4094074909) (lf 2056411) (lf 3244303)) (node (lf 55528088969221) (lf 1630279) (lf 17248821409) (lf 3244383)))) (node (node (node (node (lf 9518817198302440767492) (lf 9663922192) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 56628003282983) (lf 8486430125394151096454) (lf 1062977070777794724)) (node (node (lf 92919001325703) (lf 15435874334) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 14027448519) (lf 69826438291535)) (node (node (lf 83417800140907063963435012) (lf 14227767363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 846777897163456660) (lf 51682885550102) (lf 2089087)) (node (node (lf 7969822190145161576584) (lf 139653412798566) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 11732696719070832476190) (lf 1008926177527169180) (lf 3260711))) (node (node (node (lf 4630683653) (lf 85772107743256) (lf 4630683653) (lf 4630683653)) (lf 26391030841380) (lf 119310502109321) (lf 131407143297191)) (node (node (lf 86321394720901) (lf 14227767331) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 12396576851988690042896) (lf 17248936113)) (node (node (lf 117108525670533) (lf 2064451) (lf 117108525670533) (lf 117108525670533)) (lf 12416524441) (lf 136903762043093) (lf 1153061708313116862)) (node (lf 34636696870935) (lf 1614019) (lf 52232909938719) (lf 3195197))) (node (node (node (lf 2617319431) (lf 136349643374616) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 1695949) (lf 16712016101)) (node (node (lf 7674566190327676371080) (lf 2064547) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879702673) (lf 15101206673) (lf 67076786634802)) (node (node (lf 118207768879251) (lf 125358553464916) (lf 118207768879251) (lf 118207768879251)) (lf 12685107355) (lf 136904298930329) (lf 3227907)) (node (lf 319523) (lf 125907840344261) (lf 1008928926708973774) (lf 3244363))) (node (node (node (lf 22541666164743) (lf 10469859356) (lf 22541666164743) (lf 22541666164743)) (lf 1925307) (lf 486432745389064204) (lf 1941739)) (node (node (lf 14161240211) (lf 139649252048936) (lf 14161240211) (lf 14161240211)) (lf 1482805) (lf 46734814781461) (lf 8523833435)) (node (node (lf 119307280507029) (lf 126458870415456) (lf 119307280507029) (lf 119307280507029)) (lf 103916399665309) (lf 15101288661) (lf 3162391)) (node (lf 88255274378863047984037892) (lf 47833655336967) (lf 106993846205060452603936802) (lf 3178861)))) (node (node (node (node (lf 1597573) (lf 98965710602256) (lf 1597573) (lf 1597573)) (lf 11745435815) (lf 40136939708425) (lf 56631493189671)) (node (node (lf 92918464454789) (lf 2064414) (lf 92918464454789) (lf 92918464454789)) (lf 3288719399) (lf 14966972615) (lf 17114718439)) (node (node (lf 99516071190675) (lf 15033172035) (lf 99516071190675) (lf 99516071190675)) (lf 12819308695) (lf 122610110881991) (lf 69827176546398)) (node (node (lf 10404369013426366930962) (lf 2064619) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 4228358193) (lf 1135030265628426396) (lf 3195179))) (node (node (node (lf 11074084997) (lf 92369177608216) (lf 11074084997) (lf 11074084997)) (lf 97318121824421) (lf 8560262138234951729288) (lf 1071984270166769830)) (node (node (lf 918828892453707908) (lf 15033172003) (lf 918828892453707908) (lf 918828892453707908)) (lf 12819226767) (lf 15101206735) (lf 1153052362330144976)) (node (node (lf 7822122132367603810436) (lf 116561655005256) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 136901614280873) (lf 123709622509721) (lf 141304359002337)) (node (lf 423355409148067854) (lf 1613893) (lf 69825364418591) (lf 3178821))) (node (node (node (lf 4764917767) (lf 10469269532) (lf 4764917767) (lf 4764917767)) (lf 483373) (lf 1695939) (lf 136904835899561)) (node (node (lf 7674638256168252833928) (lf 11274838056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879653521) (lf 5704933395) (lf 1859795)) (node (node (lf 14429642899) (lf 136353669906516) (lf 14429642899) (lf 14429642899)) (lf 12550824091) (lf 9150593986187843240088) (lf 3318163)) (node (lf 1368227) (lf 125907571875973) (lf 794718) (lf 3211601))) (node (node (node (lf 22541666164741) (lf 139648446742556) (lf 22541666164741) (lf 22541666164741)) (lf 4094042157) (lf 1679557) (lf 1941613)) (node (node (lf 29138736029715) (lf 116560312827956) (lf 29138736029715) (lf 29138736029715)) (lf 32988906012708) (lf 5704810516) (lf 17114833147)) (node (node (lf 101715094462601) (lf 16913268832) (lf 101715094462601) (lf 101715094462601)) (lf 139100905971885) (lf 14698586269) (lf 3326231)) (node (lf 125905692598437) (lf 98530627489893313900199942) (lf 55531981545509) (lf 3211631)))) (node (node (node (node (lf 1335443) (lf 116557896908816) (lf 1335443) (lf 1335443)) (lf 11745419399) (lf 40136872591368) (lf 56631426072614)) (node (node (lf 110512261111941) (lf 12080021539) (lf 110512261111941) (lf 110512261111941)) (lf 4228243495) (lf 14966972559) (lf 17114718383)) (node (node (lf 117110136283283) (lf 15435874371) (lf 117110136283283) (lf 117110136283283)) (lf 104465954128038) (lf 118211661586583) (lf 141304358985967)) (node (node (lf 119857237680274) (lf 139654620758136) (lf 119857237680274) (lf 119857237680274)) (lf 4161241136) (lf 53332690034719) (lf 3326251))) (node (node (node (lf 13221601413) (lf 109961363914776) (lf 13221601413) (lf 13221601413)) (lf 101716705222821) (lf 630851) (lf 128108608659657)) (node (node (lf 113809185431687) (lf 15435874339) (lf 113809185431687) (lf 113809185431687)) (lf 3288719401) (lf 14027432137) (lf 1153052362061512880)) (node (node (lf 47830433718291) (lf 126457259802696) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 123709622493385) (lf 17249050873)) (node (lf 88521223381137) (lf 46734143692805) (lf 105785658223678075989245982) (lf 3342661))) (node (node (node (lf 13355786375) (lf 10469531676) (lf 13355786375) (lf 13355786375)) (lf 10994736881380318609442) (lf 1925339) (lf 15638012073)) (node (node (lf 1812127763) (lf 117659019165736) (lf 1812127763) (lf 1812127763)) (lf 3557187603) (lf 14430150867) (lf 2039929)) (node (node (lf 13745439023113) (lf 125358687682646) (lf 13745439023113) (lf 13745439023113)) (lf 4094124085) (lf 6376087579) (lf 3211529)) (node (lf 29140078370853) (lf 7822338331541218279556) (lf 15101321377) (lf 3342673))) (node (node (node (lf 40133852274697) (lf 12080021534) (lf 40133852274697) (lf 40133852274697)) (lf 7315234853) (lf 1695823) (lf 15906676909)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 103915996995749) (lf 119311307415701) (lf 17114816699)) (node (node (lf 119307817394325) (lf 15772450916) (lf 119307817394325) (lf 119307817394325)) (lf 1135011022429847708) (lf 15101239453) (lf 3178789)) (node (lf 99517413499013) (lf 113812943986823) (lf 55531914428452) (lf 3342703))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x142237ac66d0de9 0x14742e749a387da 0x147636d8569064e 0xc824d2c10902c9) (w 0x134c28549a785c6 0x26ae362871a9353 0xbe24d6c5a50a1d 0x173429049af8212)) (q (w 0x26ce1f6850e9363 0x18ca4dac2b5064d 0x1b4c39449b78db2 0x26ee366850a9373) (w 0x149a4dec4d309e5 0x140a4dfc5c507f6 0x270e09989c187aa 0x50c4d649c58da6))) (q (q (w 0x1e3e3fd878e935b 0x271e483867b11f9 0x27264ac867b129d 0x24da4e5c5ed0c35) (w 0x255a4e6c5490aa2 0x27364e689450a8e 0x213c41f85451081 0x153c49d49cd939a)) (q (w 0x15344a249cf8aa2 0x21124e7c9cf12ea 0x273c427883f0a96 0x274e269850893a3) (w 0x25324eac8050f99 0x24da4ebc93b0a8e 0x275e4eb854d0a86 0x25724ecc7330dc5)))) (q (q (q (w 0x24e24edc93b0a76 0x276e4ed85370a9a 0x181a4eec6c90bfd 0x100429249df8cf6) (w 0x278e362871693c3 0x27964a4854d12f1 0x9c24f3c6f70e19 0x7540f981fb12fe)) (q (w 0x27ae201852693d3 0x1dc40a449ed8b8e 0x27be32d86ea8ee3 0x24124f8c1f304e1) (w 0x1ba24f9c8f50aa2 0x1d5c3ba49f58cc2 0x2424095895a8eaf 0x1e743f487d08eeb))) (q (q (w 0x9c24fbc25f089a 0x27ee33889f98d3e 0xc224fec2190645 0x280608f89ff85ce) (w 0x8a501c11f0045 0x7cc1874a058806 0x97c3ad879e940f 0x282610c83248f3f)) (q (w 0x9c2505c6cb0bfd 0x28361c883930d06 0x1182507c3810741 0x2352508c5770b12) (w 0x216a509c32b065e 0x11c421c4a15865e 0x1d6c3bb4a17886e 0x286614282708eef))))) (q (q (q (q (w 0x24b6465892d0045 0x8a50dc32f11cd 0x86c31b4a1d85d6 0x28861bc8308943f) (w 0x9c2511c2170649 0x1ccc3724a258722 0x28161d88a04944f 0x13d2514c1c11115)) (q (w 0x17044f54a2b89a6 0x28b6377871a93d7 0xc8a517c67b0d6d 0x15e42304a318db6) (w 0x28d636684f49467 0x1a9a3cec79d04bd 0x11e435b4a378932 0x101450e83229473))) (q (q (w 0x26ac2854a1d8436 0x21ec44180229477 0x22240a9814f1107 0x75c0ec8322947b) (w 0x28861718a20947f 0x24d40a8814d0045 0x290e1b382f89483 0x280a522c1e505f9)) (q (w 0x28c0c44a038266 0x292615e83a2948f 0x292e252806b0875 0x2936199832d1071) (w 0x642527c3331081 0x1ce44ad4a518242 0x29561e9860a94a7 0x10ea52bc7010db9)))) (q (q (q (w 0x296e1e68a59897e 0x1b8c52ec73f10a1 0x1ba2530c54514bf 0x1b3417c4a63865a) (w 0x29863158a6094cb 0x1b8a533c5a30a11 0x16944184a698e7e 0x297e3158a5e94d7)) (q (w 0x1fda536c5a30bad 0x29be349844d13aa 0x1b8a508c3b11421 0xe2c1d04a718e72) (w 0x20c253ac83114e7 0xaf453a4a778716 0xc543974a758d7e 0x1ca253aca7510a6))) (q (q (w 0x1b8453a4a798dee 0x29ee040880a94eb 0x1e6453ec8010e9d 0xddc1384a7f801e) (w 0x2a0e0f2822e9503 0xc24540c3711501 0x3c53e87ce950b 0xd543814a7d889a)) (q (w 0x2a1e17586dd0642 0x125c53a8a5d0dc9 0x14bc1d8840d091e 0x1a43178a6114be) (w 0x27c41854a5f8c56 0x298640087ce93e3 0xc2a53ac6c30bf9 0x134c5334a8985c6)))))) (q (q (q (q (q (w 0x2a362d588309517 0x1822547c35d073d 0x1bec36e4a918d0e 0xdec1384a9385da) (w 0x1634519437386e6 0xace15980c29467 0x176254ac1e50bfd 0x1d6c3ac4a978b56)) (q (w 0x1d6e17380f08eb3 0x17ea54cc0f309ed 0x1b7254dc4f10d92 0x2a7e3808a9d85d2) (w 0x9c24ffc11b13fd 0x4b45104aa185d2 0x2a9637c86dc9547 0x299a553c10b09e5))) (q (q (w 0x297c42084d307ce 0x18ac52686e49553 0x28cc4174aab94ba 0x28ce426836710a2) (w 0x11d423086f910a1 0x292442686bf0d72 0x101c5558a330c5e 0x1b9418986dd0762)) (q (w 0x18ac52e86e30a26 0x214c3168aa91086 0x16644e988429467 0x1bdc37187290a2e) (w 0x2974519885107ce 0x18bc3158a5f1082 0x28ce28b86e293a7 0x1ada52ec10909e5)))) (q (q (q (w 0x1cba52fc6bf0512 0x1b9418a8a339466 0x2aae29786e29553 0x2ab635b8a5f0d15) (w 0x5a2557c6ff04e1 0x2ace0418ab18286 0x2ad60418ab11131 0x5a255bc0830841)) (q (w 0xef42784ab98276 0x2af6081885c9577 0x3a55fc4a50bb5 0x13da3a7c7510e9e) (w 0x1b342794751877a 0x5aa561c2fb1583 0x20c20f4ac58106 0x2b261968908958f))) (q (q (w 0x175c565c5ab10fd 0x2b3e03e8168959b 0x1184568c4e514ad 0x19bc33f867d04e2) (w 0x23d41de88fc95a7 0x2b5e3cf87fe95ab 0x59256cc6770d75 0xaf41d04adb8276)) (q (w 0x2b7e25286ba95bb 0x75c1108aa10641 0x2b8418d8ad295c3 0x19bc33f81d70442) (w 0x114c22a8a868637 0x1824022802307be 0xc1a18dc31b0c0e 0xd5436e4a8785c6))))) (q (q (q (q (w 0x29fe53f825e95a7 0x2a22571c201150d 0x1e6412f4ae5865a 0x1f3e3e7844c8f33) (w 0xdbe1ba836f04e1 0x19d436a835113e1 0x2b9e1de8ac693e3 0x2ba639c873f1341)) (q (w 0xaa413886fb1539 0x2bae0eb86bf14be 0x1b8c28985db094a 0x2ba455489a11336) (w 0x2bb6035816a9553 0x18b4317862b1551 0x2bbe33d86089553 0x218a578ca3505f5))) (q (q (w 0x1041844af38206 0x2bde145830895eb 0x2af257cc10905f5 0x2cc14a4abd8212) (w 0x2bf61968a8695f7 0x2bfe041807f1029 0x13d2580c32d134d 0x11cc5754b03876e)) (q (w 0x19d4582c6f908c2 0xec437083130dba 0x2c1e39f86e48dc3 0x18bc31585230dc2) (w 0x29a2370c4070c5a 0x146c3704b098a26 0x18ac5848a690a2e 0x1b8608184f68a2f)))) (q (q (q (w 0x3a584c6c70e35 0x8c23a4c74b0e92 0x16ac44b474b8106 0x2c36084816a9617) (w 0x2c3e041832d120e 0x260a18dc1d70635 0x146c289831b15ce 0x86c4768b0f0dd2)) (q (w 0x18ac03483e70762 0x1c3c20384ed0c5a 0x145c20089471552 0x3b436e431b93a6) (w 0xf9c4d688968a2f 0xc6c4b489d31553 0x2c3e09d850e95cf 0x21fa588c9ad10fd))) (q (q (w 0x19d45574b138b4a 0x7340e88af8955f 0x2c5e2cc85d6962b 0x59258cc9ad1131) (w 0x1cfc5734b1b81e6 0x2c7e37b872a963b 0x1182590c35d0745 0x19bc3408aeb0aca)) (q (w 0x18b431783b10d6e 0x1b8c2aa83fd084e 0xc6c3158ae7163a 0x143218dc5d309da) (w 0x15142064ae789a6 0x2b5a58ec3b11296 0x1c6c1538693070a 0x13e45754ad78e2e))))))) (q (q (q (q (q (q (w 0x2bac2688a6689f3 0x13e624784f895d7 0xec42aa840d08b6 0x2c8e03485050ba6) (w 0x109c4aa8aeb12b5 0x18b41f38b230a8a 0xc5458f86e30636 0x2bae317862b0dca)) (q (w 0x2c8e20085451295 0x101c2898b050db9 0x174c1d889550aaa 0xc4c316862f0c56) (w 0x2c744b284f88627 0x2bac59183130a5e 0xc6c316862f00d2 0xc4e31586e50dc6))) (q (q (w 0x2a1227cc1e50461 0x1ba2289c1d705c6 0x1cfc1894a858a8a 0x2bae1ee860a8627) (w 0x80c3458a490d75 0xd4436e84e30046 0x113c22d848f04e2 0x14bc2a2835d081a)) (q (w 0x2b9437483090516 0x280c110832d05c6 0x18ac03481d70762 0x2564189862d0c5e) (w 0x5aa501c3130636 0xc6c4ac4b05820a 0x1664291431b8626 0x2c8e2d28896963b)))) (q (q (q (w 0x2212592c08302d1 0xb6c1904b278286 0x2cae16a80d29653 0x2cb60418ab1112d) (w 0x274c1fe8b2f928e 0xc4c4b4821b11da 0xf4c52289829663 0x1f441584cd0876)) (q (w 0xd9c2a2816b00d6 0x284420688750202 0x18ac03483b11662 0x23b44cb89d30636) (w 0x5aa598c3130436 0x20c43a8b338202 0x100420389471422 0xc4c4cb88ed1662))) (q (q (w 0xc6e4e9821b0636 0x13e24e9c2bd0d75 0xbac36e4a118106 0xc6c4834b3189c6) (w 0x1ba2189c3131406 0xc4c199862b0a7a 0x280e04a80ce8637 0xc6c4b48a8b15d1)) (q (w 0x256218dc73f07ce 0x1b9418d8a8b8e7e 0xc6e18983330c56 0x29ca59ac5490dd1) (w 0x2cd418d4b37858e 0xc4e189862b0666 0x1c6a18dc10b05f1 0x137c2914b398716))))) (q (q (q (q (w 0x2cf61998b349677 0xd5e1ac83570db9 0x16fc22689d50fc9 0x2756053819086b3) (w 0xe8a59fc13b0a19 0xccc3744b41858e 0x1ba25a2c53d1687 0x5745264b478672)) (q (w 0x2d2e145837e9693 0x1b925a6c0ed09d5 0x152c3714b4f8666 0x10342138a5e96a3) (w 0x1cbc55784970dc6 0x88418a8a330e56 0x18ac03483b103ae 0x28ce31586e50c5e))) (q (q (w 0xbf25a9c32d0dc9 0x2c344ad4b5583ba 0x152c47789490106 0x2d4c48486e30a82) (w 0x28cc42989790436 0x28ce189862b169e 0x28cc189874512f1 0x182c23c8608969f)) (q (w 0x2d660a1888a96af 0x28ce5198739169d 0x2ce25a7c4df0a05 0x11d435c4b398b6e) (w 0x14bc37444758d7e 0x101c1fe855496b7 0x24a45a686dc96bb 0x117e33a845f0ce6)))) (q (q (q (w 0x24a600f801b02b5 0x2d361f685b70a1d 0x2d7e28686c90c35 0xc1a5b0c5350dcd) (w 0xa2438686d5050a 0x14cc26484328513 0x2d962a086e696c7 0x2d9e32187450dc9)) (q (w 0x2da613082650729 0x2dae009801102b5 0x2bf25b6c34d06fd 0x148257ac2e315ea) (w 0x14925b7c4e50b82 0x2dce0ab8b7189ce 0x2dd61de89dd09e9 0x2dde041807d1039))) (q (q (w 0x18325bcc143110d 0x20143dc4b7b876e 0xc1a5bec7d70f73 0x2dfe13282e5040e) (w 0x2e0603380690645 0x2e0e347869113ed 0x18ca5c2c6c90c3d 0x19243744b878be2)) (q (w 0xc8415882249713 0x63a5c5c6db1462 0xdc1854b8d80ba 0x17a25c7c1270322) (w 0x55451f4b91896e 0x12dc2e285e89727 0x2e5e32d8936972b 0x18e25ccc09d14a1)))))) (q (q (q (q (q (w 0x225a5cdc68d07ce 0x2e764b489a10b6e 0x2e7e292862b0645 0x2e86106813b0645) (w 0xc2c184834d1695 0x2e8e110831e9697 0x187a5d2c4d10a19 0x14ac59d4ba787ce)) (q (w 0x2eae33d870c9753 0x28625d6c3ed0a19 0x4ac2814a198556 0x2ec62db89a8975f) (w 0x3a5d9c4df175d 0x171c29347598eb2 0x17c431d8634976b 0x2ee61118322976f))) (q (q (w 0xe525ddc4d31759 0x1a5c1124bbd869a 0x2efe395831f0d3e 0xdfa512c3931449) (w 0x80c1854bc184d2 0x2f1615a831e9787 0x2f1e37b83930e56 0xb8c4d382b10645)) (q (w 0x2f2e37d82711793 0x2ef25e6c5ed0c39 0xc2a5dec9a71792 0x171c2914af795ee) (w 0x2f461a886dc979f 0xc7a5e9c5e70321 0x28944d34bd58702 0x2f662f6861e97af)))) (q (q (q (w 0x2ef41844bdb87da 0x2f1c5404bdd85c6 0x2abc3954bdf85c6 0x140c1e9820697c3) (w 0x3a436e4be38616 0x64008813697cb 0x2fa6032831e97cf 0x2fae33e83cf0c0d)) (q (w 0x140a5f6c5f10c61 0x152c4f74bef8072 0x1cb434f8aae93df 0x29843dd4bf18e5e) (w 0x260a3ddc3c9089a 0x81a530c947077a 0xaca5f9c03d051a 0x7545f942b380c2))) (q (q (w 0x1c0e33a870297e7 0x1042353c6710d4d 0xec420744118762 0x17ce1da85f2881f) (w 0x13aa206c3b10819 0xebc1f244eb8766 0xf7e1d783de87cb 0xf8a1f0c3af07c1)) (q (w 0x14cc4df43e3875e 0x8960eb8224937f 0x81a345c66f0d15 0x754102420783aa) (w 0x8260ea8208840b 0x28da105c1d50415 0x14c45d94a378ce2 0x28660ea8a189767))))) (q (q (q (q (w 0x19e24f7c74513dd 0x73c10946798cce 0x8560e782148427 0x1372170c1d105c1) (w 0xe9c1e544dd8756 0xf261d383c88797 0xfe21fbc3a907ed 0x7340f643f98752)) (q (w 0x1a56334869483db 0x1a4a1e3c3a7078d 0x19ac2f746938cd2 0x7be0e681ee8bdf) (w 0x27b20f8c1cd03e1 0x234c52049ed8a66 0x2bd61968af49483 0xa225a6c1431699))) (q (q (w 0x9b45bf428986ee 0x28761d88a1c96ff 0x3a5c1c6691705 0x1d3400747558eaa) (w 0x3e3a9800e8e9b 0x97a3a9c79504bd 0x1e6c12f47958f2e 0x1e5e3d382e084bf)) (q (w 0xb823cdc7a905c1 0x1eac17047a58f4a 0x1e9e3e5844c85c3 0x11323d4c7cd0899) (w 0x1f4c22647ab8fa2 0x13763f084dc889b 0x1bd22f7c7ed0bdd 0x201c37a47cb9012)))) (q (q (q (w 0x1dbe401876e8deb 0x1d4a3e6c8030fc5 0x200c3d347539006 0x1d8e40287628f4f) (w 0x1eba3c0c8050f01 0x20143f847af900a 0x1d36402874c8fa3 0x1e923cac8050f29)) (q (w 0x20143d447a5900a 0x137640284dc8f53 0x1e0a3b5c8010ed5 0x20043c647839002) (w 0x1f0e40087c28f1b 0x1e123cbc8010f2d 0x1fec3e247858ff6 0x1f4e3fd87da8f8b))) (q (q (w 0x97a007c7fb001d 0x1fa43b0425f8ff6 0x1df63f4877c8ec3 0x1f1a3dec7e90f79) (w 0x1fa43ee47c78fd2 0x1d563f487548fb7 0x1e223d5c7e90f55 0x1ed43c947898f6a)) (q (w 0x1d963da87648f27 0x8a22bc4570045 0xebc01143b38766 0x1ed64528022875f) (w 0x8a3eec9270045 0xec401143a5874a 0xed61da80228763 0x8a228c4510045)))))))) (q (q (q (q (q (q (q (w 0x2364011445d88ba 0x1f8e48e80228fc3 0x8a3f4c90d0045 0x24c401147ed9222) (w 0x1fee49a80228fe3 0x8a400c9150045 0x20f401148039242 0x201e48c8022900b)) (q (w 0x8a404c8f30045 0x2184011481b9036 0x8601084608047 0x118241ec8a908c1) (w 0x742304017802e 0x1186464883c803b 0x1ed22f9c1db0be5 0x231c3ee47b58396))) (q (q (w 0xe9645383a48fbb 0x17ba1dac1db0769 0x22743f045ef83a6 0x1f8e45e87e28fc3) (w 0x1fb23f4c8ad0fd1 0x233c3f847ed9162 0x1fee46987fa8fe3 0x200a400c8b51001)) (q (w 0x20d440248039182 0x201e45c8806900b 0x206a404c8a11011 0x216401148139026) (w 0x206e57083248047 0xbda41ec6cb05f5 0x21d2430c1e51416 0xb7453f48a586ce)))) (q (q (q (w 0xbe40f188a985be 0xf4c21d48c985fa 0x23ce26488d98ca2 0xc2c57b8037040d) (w 0x74010892c921b 0x10ea488c993002e 0x245632884c907ae 0x24660a8814d075d)) (q (w 0x24760a8814d1259 0xc7a490c21b0c69 0xdfc18449279696 0x24c636a86ff15ee) (w 0x7ec49ac2e70615 0x282e51283209327 0xe8a570c38b0739 0x197c21c4bf586ce))) (q (q (w 0xd9c5704bf78992 0x9ec23589f697f3 0x2fee2fe85ff0cce 0x2ff647a83ed11fd) (w 0x143c26d83ef0e9d 0x16bc3d54bff8a16 0xef44a44c018b6a 0xec421b4c03930a)) (q (w 0x24660a681511232 0xb8c602c1f90615 0x28c410c83b2980f 0x302e10d86329813) (w 0x14b42814c0d8d2e 0x30460208306981f 0x29f25bfcb7f05ca 0x5aa609c4d709aa))))) (q (q (q (q (w 0x7742ff4c158206 0x13c407986c9061e 0x1bc6094c1789ee 0x306e51a82f89833) (w 0x29fa60ec52f0dcd 0x1cb253fc20f0422 0x2dfc1844c1f8dee 0x29d438c4c2185ca)) (q (w 0x28b62ce8a2c94eb 0x1492388c7110d9d 0x3fc0b54c238da6 0x309e2cf85d6984b) (w 0x30a634685990e51 0x8ba615c7150bb1 0x1dca616c1cf039a 0x30c60a58c2f801e))) (q (q (w 0x1dc60c4c3380aa 0x3066081816b09e6 0x1b3a61ac59d0bad 0x4f40b24c378bee) (w 0x7741864c3981f2 0x30f61718c3b81e6 0x1ec261fc5ab1129 0x1db212fc36d04be)) (q (w 0x3fc619476d801e 0x5ac0b4823301ea 0x17f40f383c69867 0x1141f04c418bf6) (w 0x31162cc871a9887 0x10ca623c28104bd 0x3d43aa4c4987fe 0x20c1de84229897)))) (q (q (q (w 0x5c00e87fa989b 0x26406b4c4f9336 0xe3438d4c51815e 0x1bc0a0816898a7) (w 0x74c2fe88ba98ab 0x5643fd4c57839a 0xa6414e871898b3 0xeac1d384f098b7)) (q (w 0xa6414e871c98bb 0x73c02a874898bf 0x3e42fc81690462 0x13cc278807d020e) (w 0x1e9c3ed84d5095e 0x120c33c87ef0fe6 0x31742ed85d708ce 0x104c13d8c618cce))) (q (q (w 0x31960a08a7c98c7 0x8b418680f302d5 0x19ac5fd82e303ba 0x1f5c3d4825d04b6) (w 0x31a616384ae98cf 0xb8c1864c6b98ce 0x5a402a823098db 0x1f7c6344c6f80de)) (q (w 0x31b40ee8c6f0eb2 0x135427980f301f2 0x104c62e837918d6 0x2a6c1e283c318ae) (w 0x176c2eb848318c6 0x2b408181aa98d3 0x1d8c3d4825910de 0x31ac1ae84af0fae)))))) (q (q (q (q (q (w 0x21523b1c2c718ba 0x1d8c2258c271832 0x176c2eb848318d2 0xf0c62b841318ba) (w 0x31a66318a9b078a 0x1f5c3d48c27112d 0x175c24182c7095e 0xf0c63489950bb6)) (q (w 0x31742098c631536 0x1e9c3f7867898c7 0x199c13d846718d3 0x318426a8aba98e3) (w 0x120c62e827b18e2 0x2212630c5db0bae 0x12bc1bc8c67184e 0xf0c60c8863058e))) (q (q (w 0x315c2ed85d70906 0x2a6c1de894118ba 0x318454d8a6118c2 0x199c6344c1998c6) (w 0x1802631c27b18c3 0x1e9c3ea4c67805e 0x31023eac4af0f4f 0x1f5c3dc87a9075a)) (q (w 0x10042904c69895e 0x31d613d867898e7 0xbc1e387590f7d 0x19ac6204c77874e) (w 0x1ee43e88c7518d2 0x148a634c4af0fae 0x221c63cc4df0a5a 0x180411681690276)))) (q (q (q (w 0x104c634846508ce 0x16642d5859d058e 0x1cd453c4c7b8906 0x31fe447869718fb) (w 0x31d462085ed1132 0x1f5c2cf87b90fa2 0x120c2cc84af18d2 0x6cc1ce47b98826)) (q (w 0x31e41ae88871883 0xb8c079813b061a 0x774116816b02d2 0x1ee423284670c02) (w 0xbc0b547b98b32 0x31ec16387b89903 0x1ee62eb85db1832 0x31ee1d483a7158d))) (q (q (w 0x52c33587770899 0x2a023bbcc6f0bfa 0x27dc33289870442 0xe141938bcd03ae) (w 0xafc1ce83810e2a 0x8a4636835d05c6 0x315c3bb81dd04ea 0x31c407980db0276)) (q (w 0x12ac63d816b02d2 0x16ac24188850106 0x19ac2fe47778b3a 0x1b7434b85f29907) (w 0x1bdc39a8a7905c6 0x24dc4a1894909be 0x15c2fc8ac6990b 0x167c3b7814b18de))))) (q (q (q (q (w 0x9ec33c8c610fde 0x5a40b580db18f6 0x1cd460f45f98106 0x321e44883588edf) (w 0x180433583c114f9 0xd7463681dd0bfa 0x321c0d98141073a 0x52c1e08c2e990f)) (q (w 0x36c63d8c6f0c02 0x30be041816902d6 0x32261a487970f31 0x75c33882b51501) (w 0x15c61b8ac6856b 0xd741ce8c891862 0x30bc0ee81e718da 0x112c2cf855b0aba))) (q (q (w 0x315c15f82c3190e 0x5a407980db0bf2 0x20c2558c7b02d6 0x120c2cc82ef190a) (w 0x175c60c87b90eee 0x55c3f847778bb6 0x31e44e187b982b2 0xd6261bc4df0a5a)) (q (w 0x3224367435998ca 0x17dc636835d073a 0x156c2ae8c2f03ba 0x2b1c1e083590b3e) (w 0x36c09d852907ce 0x5ac0b485f901e6 0x30dc4a380830956 0x23344ca848305de)))) (q (q (q (w 0xb0c15f84df125e 0x1ddc4ac8b0b0b32 0xd6660c85db0bae 0x17e638c868d0d79) (w 0x1dde0e781cd0461 0x44a585cb7d095d 0x15c30f41138eda 0x2df6037814a8edb)) (q (w 0x306614e82971799 0x30be03b810702d5 0x304a61bc5ed0bf9 0x317427984f70786) (w 0x3216246861a98cb 0x1dc6404c878912 0x1db602a876c9903 0x1afa644c465078d))) (q (q (w 0x17b42fd4c8b8d2e 0x323e0cb81ba991b 0x12ba633c1e718cd 0x1fd2648c4470882) (w 0x324e3338c750f3e 0x325633686690e2d 0x325e1c286f10e35 0x18c264cc4cd0d75)) (q (w 0x1a5c3228c9b8802 0x327e2f6876c993b 0x191420084cd0869 0x32864a4898f105a) (w 0x328e31885eb0bf9 0x320a652c35d0739 0xe141ce4c838cce 0x32a606d8112994f))))))) (q (q (q (q (q (q (w 0xeba243c4870bb1 0xa6c6474cab808a 0x323e25684228537 0x1bc6378c3b02d5) (w 0x107c64083ca9877 0x24f41f380830956 0x253c26f8c790a52 0x24f429689c2995b)) (q (w 0x55c0b487e30106 0x32be26f813b02b2 0x36c0f88c6f0eb1 0x1e240b4816b1902) (w 0xf9c3df8083083e 0x31e42948cad127a 0x246c45d82ef195e 0x31be161894f09be))) (q (q (w 0x320607c80e309e5 0xd7460f8a0d0e19 0x26141ce86f70e6a 0x25fc45e85ab0366) (w 0x40c4354a0d8b32 0x1bc61d816b06f2 0x32044c18a0d1862 0xb8c617891b1176)) (q (w 0x10d402283e4941b 0x187c4bd86450802 0xde4278830d0d92 0xfdc4c1846308ca) (w 0x21ac3ec87c9095e 0x40c49e874f0eb2 0x1bc11580f301f2 0x5a40b2806b0106)))) (q (q (q (w 0x246c45d82e3141a 0x13b424184a5058e 0x176c2cc8c6f185e 0x743f14a0d8bae) (w 0x283261dc0170042 0x1dc11a435986b2 0x14b44f04a0d83ce 0x1546544c6f89be)) (q (w 0x30b4119816902d6 0x32be09987f0995b 0x8d2658c6970c6d 0x32aa61ec16b187a) (w 0x16642934cab83aa 0x175c0d98c329967 0xe840b48c2d18f6 0x1d3c3ec4c338106))) (q (q (w 0x1f463284af01f2 0x2a6a65acc5d00de 0xdb265bc46508ce 0x9643eb83a30f5e) (w 0x1f465a84af04ba 0x1ebc5908c3c8f5f 0x12ba3d7cc2f05de 0x1bc03e874f0fb2)) (q (w 0x40c279816b09ae 0x175c2418cb70f5e 0x30b46178c5d0bb6 0x2c861f38cb28f5f) (w 0x13c433380551825 0x2a6c0b4823318ba 0x41c2118cb7094e 0xef411a81cd02d6))))) (q (q (q (q (w 0x1fe43494cb38106 0x32e61c383a0996b 0x2c2e64484651615 0x320c300829f188d) (w 0x311e1a08c2d045e 0x16fc221838904bd 0x1f343e98c91095e 0x7841b687ad0f62)) (q (w 0xd042418c2d188e 0x17b43c6821486db 0x320c2ff829f0f32 0x16fe1d08c2d045e) (w 0x2b425787650fbd 0x10fc25740ad88d2 0x6643bd87d3001e 0x2b40d480df0abe))) (q (q (w 0x77463680f302ca 0x2c2c1b683690b7e 0xd0461e806f00fa 0xbbc1d183a106ba) (w 0x175c2418a0d185a 0xa042df40ad8bb6 0x2c2c63681dd0c02 0x30f40b2807d01e6)) (q (w 0xe841c1835d0366 0x31542418a0d0746 0x175c2ed8359015a 0x31ec6198cac81bf) (w 0x283417780df0106 0x19ac2fd40df86b2 0x1bc438c41998cce 0x157e2c5885486db)))) (q (q (q (w 0x1eba2dfc69d14f1 0x1a0c4f347659966 0x1d923d6c3770ef7 0x9c206fc0df06b2) (w 0x841d847af9842 0x16643b789828f63 0xd641d083810bae 0xe2c44647cd81be)) (q (w 0xd641d087cd130a 0x30e453e40df81be 0xd666178c2718aa 0xa523e6c7ff0d25) (w 0x1f3a14ac0b30d06 0xc7429447d38f86 0x19dc3604a7d8e62 0xd6402b8c309617))) (q (q (w 0xef425384ab083e 0x5ac06d8c2f189a 0x18ca1acc08302d2 0xb0c3ce4c3d8d2e) (w 0xde46364c47857e 0x32461c483a09913 0x32b634d82210c65 0x22d44b28a25183d)) (q (w 0x25a439a87ad0e6a 0x32ce06f85d70b32 0x1a4a65dc7350f59 0x1ff41c2836d193e) (w 0x27dc06d80ff0e9e 0x5a40b587cf0f56 0xb0c15f80830956 0x1c2c38486c0997b)))))) (q (q (q (q (q (w 0x2584079864518da 0x77411685ed02d6 0x31a423286010bf6 0xb1c6388cbd1272) (w 0x258c48988b3057a 0x16742ed84a50906 0x162c43384ed0bae 0x30cc056460192d2)) (q (w 0x13b42c588670c02 0x2b64b485d70b56 0x32dc3b1837918d5 0x252c61783590eca) (w 0x25ac2ce8969015a 0x175c2ed84831966 0x257c4b189131166 0x7440040ad81be))) (q (q (w 0xd664b28021002e 0x18c2300c4a70bb1 0x100434b85290dae 0x30fc2eb470b8c8a) (w 0x1d9604184228ec7 0xc74619c6d10e61 0x1a5c658870b0c62 0x2bdc5f1470b8802)) (q (w 0x2f8e4e182e7023e 0x30fe20181590a49 0x1cd43d68a250e59 0x137c2944c698dee) (w 0x31c61b0839c98d7 0x27da659c20d0461 0x13542784cbd992e 0x1ebe54087ae997f)))) (q (q (q (w 0x1c720d4c4690351 0xf0420f44698716 0x330e2f685fe9983 0x1c2a659c1dd1965) (w 0x1a5c23a470b8c8a 0x137c6394cc58c8a 0x100421c4c738a5a 0x2442664c645198f)) (q (w 0xf82665c4b5097e 0x47c666c50308ee 0x1bec3864ccf8026 0x334e24185d699a3) (w 0x268266acca50611 0x2a1a66bc8970b56 0x33665518379040e 0x2ef45bfcb7f0729))) (q (q (w 0x2ef65808bc917ba 0xcb45438af5040d 0x2a04341870c99b7 0x30bc3a74cdd84e2) (w 0x175a62acc551872 0x1c9436e4cdf8b56 0x144428c85f31602 0x1ce45a986e70c86)) (q (w 0x1b7228cc32d05c6 0x1b9c33a86730a22 0xcb417187390a32 0x146600e8caa8a23) (w 0x140c23b801707c1 0x2e9e5d385288e4b 0x33862d3859d0f55 0x338e2d3859d0f9d))))) (q (q (q (q (w 0x2212672c68d1799 0xafc1194ce78b56 0x33ae25585da99d3 0x313e4cd8021189d) (w 0x279a676c7391555 0x1ca44cd4cef8e66 0x7541834cf18cea 0x19c46784cf383b2)) (q (w 0x33d636a830a99e3 0x4ec67bc3e70a51 0x14a436b863499f3 0xfec20187b099f7) (w 0x33f608f83b08f63 0x149a67fc4df1385 0xf9421b4d018802 0x2a942304a17942e))) (q (q (w 0x340e1da83b103b2 0x341604684cd0871 0x10c22f9c6730be5 0x10c201cc4390072) (w 0x47c2814d0787ca 0x304660883089a13 0x1c0a685c47d19dd 0x5642934d0d8ace)) (q (w 0x139c1d94d0f8806 0x344e34e8aac9a23 0x34561968bdf19b5 0x345e098836f0611) (w 0x2bf268cc65b1509 0x2f7c68a870d051e 0x345619687330dee 0x1762647c07f191d)))) (q (q (q (w 0x238a68dc41d0912 0x129c68d4d1d8652 0x347e03881689a37 0xe8265cc2c11971) (w 0xfac6424d219832 0x348e62e890e990b 0x3496016878303d9 0x1072693c1dd0495)) (q (w 0x321c2ec4d2987d6 0x34ae02c83f6990f 0x186a669ccd30bb5 0x321c242c4850902) (w 0xe9c1d685fa990f 0x34be3fb86949a5b 0xc7a698c1dd0615 0x242a699c2170726))) (q (q (w 0x34d61d483a7083a 0xc7a69bc5a90bb1 0x172c2904d39842e 0x34f626884f29a77) (w 0x303269fc27f03d9 0x41c27b4c0d8c8e 0x1a3430e4d41878a 0x18c451986329a87)) (q (w 0x12642074a338e1e 0x3b427546278c4e 0x351e29e86e69a8b 0x16462cb84530b21) (w 0x17622cbc3d3040d 0xcc05b4d49895a 0xc92019c0d301aa 0x48c18440d38276))))))))) (q (q (q (q (q (q (q (q (w 0x353625985e89a97 0x1b9a6a7c7410dcd 0x10045b94d518e76 0x27409381909aa7) (w 0x355e27586dc9aab 0x107a6acc54f1a9d 0x17c2074d5b877a 0x148c29285c51abb)) (q (w 0x35862a78d509abf 0x358e191805d0319 0x6426b2c1550a45 0x1cfc3734d67812a) (w 0x35ae51885249ad3 0x2441d94d6d82aa 0x35c62d285d69adf 0x35ce2918497081d))) (q (q (w 0xf222cbc3d50b2d 0x81a6bac7490f6e 0x268a6bbc30b15ee 0x8043044b85970a) (w 0x190c3724d798cfe 0x18c418986329af7 0x35fe2d285d89afb 0x1b926c0c5f10c11)) (q (w 0x361639c8d838c9e 0x181a6c3c4d31345 0x2f126c4c63d0be2 0x137c2924bc58572) (w 0xb8c5f48b009b17 0x363639f8d8297d3 0x1b926c7c0650449 0x9fc6304d918c7a)))) (q (q (q (w 0x365632a8a849b27 0x365e32a85390dd1 0x1cbc3968bc5155d 0x14e45c44d99944a) (w 0x366e1de85fe9713 0x13243604d9d8bda 0x36860798af69b3f 0x1c32571c37515c5)) (q (w 0x4b45e14da39502 0x369e0ac8d8a9b4b 0x14cc6d4c4c90bd1 0x156e2ad84f29b57) (w 0xea4515815f0a19 0x13d2515c3a70756 0xe9c1d58dad8212 0x36c62f886dc9b5f))) (q (q (w 0x103a60ac0831829 0x40c0b24db38be2 0x36de16383a09b6b 0xc3c18482e71955) (w 0x36ee08081649b73 0x36f61d383a9083d 0x246a6dfc61b123d 0xe9c33b867b0bf6)) (q (w 0xff43184dc1875a 0x371634b87289b87 0x371e1d583a914cd 0x37261d583a90a19) (w 0xe926e5c5c90e5d 0x2a526e6c021002e 0x8126e7c3ad074e 0x29c0c64dd1851e))))) (q (q (q (q (w 0x37561e985029ba7 0x1a04683c0391a0d 0x375e6cf84c90a66 0x14926ecc33b13e9) (w 0x148a6edc523092e 0x196c5384ddd8a5e 0xc6e1b3831a9bbf 0x1742622cc450a45)) (q (w 0x307a6f0c525092e 0x11dc2814de38e66 0x37762e68ddc9bcb 0x1b8a6f3c6430dc5) (w 0x19c2914de98c7a 0x10242934deb8a42 0x137c2978dea8813 0x37be2c683de9bdb))) (q (q (w 0x37c629a87450dc5 0x14926f9c3df0c15 0xb5c35f4df580ca 0x1294256868d1032) (w 0xe9c1d4841d0c36 0x15446ec4df7875a 0x1b6c38483089bb3 0x37e62a3812b175e)) (q (w 0x10ea607c4df181d 0x1a743974dfb896a 0x12f41e784329bfb 0xb9c27380f09bff) (w 0x72700c14f022e 0x37324f5c9bf13d6 0x19ec6684dcd803a 0x37364928dcc99a3)))) (q (q (q (w 0x1022701c2ab0d79 0x381e2e28e0582a6 0x27aa48ac09d1229 0x2440a984031bfe) (w 0x37fe2718dd493d7 0x18da704c09d0865 0xb1c1cc4e0b8802 0x383e2728dea9c1b)) (q (w 0x2782708c5a51101 0x29c4864e1389ce 0x1bdc1bc8baa9c2b 0x386625a86be9c2f) (w 0x194446b8c7b1215 0x292c2ed4e1b8ca6 0xf4c2184a4b82d6 0x38761fd84b50ca2))) (q (q (w 0x149a70fc1dd0c1d 0x89c3314e21962e 0x388e1c0839c8cc7 0x149c04884910865) (w 0x1a7435f4e2582a6 0x38a620785209c4f 0x1664715c4e50a45 0x38be2b185229c5b)) (q (w 0x181a718c6d70c0d 0x1b5c6e8c60b1ba2 0x38d6264843a9c67 0x142271bc57d125d) (w 0x38461d583a91c22 0x37fa71cc3670739 0x2440c74e3b8232 0x358e0a88d629c7b)))))) (q (q (q (q (q (w 0x4ec0aa850d1225 0x1a5271fc3ab0752 0x1ccc3734e418546 0x39162a486e69c87) (w 0x2d3a723c7390dc9 0x2c5c2914e498a62 0x392e0aa853109be 0x39362a787450dcd)) (q (w 0x243a727c2c70469 0x86c1914e518afa 0x3956095830a9ca7 0x35b272bcbd717b9) (w 0x174202ec05d00be 0x197459a4e5988a6 0x4ac57b8e569cb7 0x397e2c5885e9cbb))) (q (q (w 0x36fa730c88117f2 0xe04398868d0d46 0xd9c2eb839d0b32 0x15d42c58dcd10be) (w 0xeb41d486f70b0e 0x36fe4978e37122e 0x24bc6df8e611265 0xb8c1958e5c9b7f)) (q (w 0x24944538dbf11e2 0x190c5834dbf9c7e 0x36fe6df8d229c6f 0x2b7271fc0a7031d) (w 0x38540c64e5d8702 0x398623b83e49c2b 0x16fa731c5c70e51 0xd2c1cd45bf8b92)))) (q (q (q (w 0x13a40ce80f09ccb 0x399e1a5839c833b 0x1432734c3290611 0xea448988810286) (w 0x39ae6df883b0756 0x9c46e687011661 0x181c0fb83d91956 0x39b649288a70c12)) (q (w 0x19f41388a9f1b99 0x102c34d8e6d0cfe 0x17c45db8633080e 0x191c26f8925114e) (w 0xb5c69348a78436 0x1ac03f88190bfe 0x86c453891b1b7a 0x235c1d683a70c8e))) (q (q (w 0x229e6df883b18f6 0x17fc54fc27f0cf1 0x10fc1d683a71a5a 0x1aec6e08746887f) (w 0x10fc48d8e1b1bee 0x1f443ff86950e1e 0x1294109878b0f26 0x34d416b868d0546)) (q (w 0x1fc40c861b0c3e 0x235c453891f1b7a 0x14b448b890b18f6 0x2c22283a90a56) (w 0x36fc41d86df075a 0x7ec544443f9cd6 0x10fc69144458652 0x20661bc830c887f))))) (q (q (q (q (w 0x17fc0ee8c89125d 0x36fc63d883a914f 0x322628d832298f7 0x344a691c0990865) (w 0x344e39e844f096e 0x7400b80210fd9 0x49c3f64d2792aa 0x102c6884d2d822e)) (q (w 0x2d12688c5270a46 0x14041f24d358c9e 0x15043714dbd8086 0x373602282049b83) (w 0x186c30f82a30425 0x386e2f889209bef 0x39b607e810d0eb1 0x5c00e80211009))) (q (q (w 0x12f400e4e6f909a 0x289458f4e718966 0x10401a82469ce7 0x22a645482f89ceb) (w 0x2bda69dc4e51a75 0x14dc2934e77824e 0x190470d4e7982aa 0x24417387b49c37)) (q (w 0xce40c88d55121a 0x168c4d44e7b8aa2 0x39fe39f88cc9cfb 0x28ee2db838b1475) (w 0x226a740c74516c1 0x22cc06f853913ea 0x39f40a1887881bf 0x37c68c89f5915e)))) (q (q (q (w 0x1d2c44d40df865a 0x2c1c0e681cf0cba 0x365406f4d19865a 0x346445589f5065a) (w 0x2ce443c40df919a 0x1ed24fac50b0d8a 0x2a0457a830901ca 0x2c045f4831f042e)) (q (w 0xcb417188c50396 0x27d62d189f49b2b 0x22fa741ce75180d 0x22ec742c8ab17b6) (w 0x22cc32b86610c96 0x73c02d8159049e 0x19843258e849d0f 0x27d445b4e85839e))) (q (q (w 0xcb474286e50e82 0x264c45988bb13eb 0x3a1c3da815701ca 0x3a0e09d832d1d06) (w 0x5343da81271785 0x3632742c2e302a2 0x37c0564e87865a 0x22bc5d888b281bf)) (q (w 0x1d046a7854116c2 0x12b473d88aa96c3 0xf406888110392 0x49c2528ae5121a) (w 0x5440a687b50bb2 0x22dc2d580df1066 0x226c7438cd916c2 0x4ec43c88d11d06))))))) (q (q (q (q (q (q (w 0xac415b82ab0726 0xcb417182611792 0xe544fa8c20807b 0x564459813b1176) (w 0xb8c18480e50f6a 0xf45408af5065a 0xade38781cb118a 0xc1c51281f31a29)) (q (w 0x72c462803d1502 0x2f924fac32d05c6 0x1ed42f98b6186aa 0x7cc10c821b04e2) (w 0x2dfc17188c50396 0xc1c46882b70646 0xf4540830915ea 0xcb417181cb118a))) (q (q (w 0xf61968d8d13ea 0x152c41980df116d 0x3454468889b0aa2 0x365446281cb1d0e) (w 0xcb439f86e7007a 0x37c68c88aa81bf 0x5545ed88b2856f 0xadc41949f5839e)) (q (w 0x37c45589f5056f 0x2c042898221117e 0x3a1c45d82e3063e 0x37e196803d118a) (w 0x1b9c06f816f056d 0xcb401e8b010e7e 0x37e0418776807b 0x145a15bc3ed0c3d)))) (q (q (q (w 0x197412845138be6 0x3cc5624517806a 0xf601e88cc93eb 0xada5bfcda109e5) (w 0x393215bc1d3039e 0x16ac43c4be5865a 0x34660aa852499b3 0x22ac06f86531135)) (q (w 0x4cc3da4d4f8ca2 0x365666785031b4e 0x27f26d0c1331809 0x2bdc5eb49fd82b2) (w 0x27f43da8157023e 0xca417188c50396 0x33fe2968cfe9c9b 0x39ee0e981cd1b35))) (q (q (w 0xe7409d83810641 0x30d44684e8382ca 0xfac6d08e4d18c2 0x187c457846b1166) (w 0x39ec62b85ff056e 0x191c45d88ab117e 0x7340e786530cbe 0xb8c451825503a6)) (q (w 0x2a645ee4e4d8652 0x22ac45f861f082e 0x74c3288e850c76 0x73c118870f0656) (w 0x3a26726889b039a 0x21433c87d10ebd 0x315c2ff8e7b08d6 0xb1c744875f9176))))) (q (q (q (q (w 0x140e78c2d0462 0x9540e981cd0012 0x1f464198e4d1136 0xe74744c38b10f1) (w 0x22bc095830906ba 0x20cc19582e30fa2 0x1eb45d587ae8fa3 0x72c39a8bdf178e)) (q (w 0x234437b82e3118a 0x2334419832b0fa2 0x350c45f47af9c9a 0x1cd432287ad1ce6) (w 0x72c0e780df1156 0x226c46681d3118a 0x12ba3d6c7af1c9a 0x1fcc45f87db190e))) (q (q (w 0x74c2ec86790c8a 0x1f406f88ab04aa 0x11ac0e681cf0462 0x2b42ff85fd0b46) (w 0x1eb44688d4f1176 0x734726889b0f5e 0x350c35e47ad83a6 0x191433b87af917e)) (q (w 0x37c45d88ab0bfa 0x74c0e681cf1a9e 0x24002875e8fa3 0x1612a81d3039a) (w 0x1433d863b0f5d 0x133c3e8857d115e 0x8c415e82c71022 0x7340e78743185a)))) (q (q (q (w 0x1eb445b88cd03a6 0x137c2958d94800b 0xedc45788b307ce 0x17fc73d8bdb0c3e) (w 0x191c45d88ab117e 0x7340e786530cbe 0x226c3d688b703a6 0x49c6034005800a)) (q (w 0x5343da40098652 0x2a2212ac00902a2 0x7cc72b475f8652 0x95446281cb0ebe) (w 0x49c3da475f8652 0x8643af87ad822e 0xca417182550646 0x9c42f98ad284ab))) (q (q (w 0x23140e581f303f6 0xb8c1a683068ebf 0x2bb412847af8652 0x1ebc1388307050e) (w 0x23140e580e90ebe 0x3cc12a8833000a 0xc8c10d89a71792 0x30423afc32905c6)) (q (w 0x9443d78271050e 0x1d7c3da81f9006a 0xc8c5e489a70432 0x1417188c50396) (w 0x9544198adb0652 0x50c51d475f81e6 0x86c289815a8f5f 0xe04190831f00ca)))))) (q (q (q (q (q (w 0x72c1ae89f1073a 0x1d7c222832905c6 0xb8c18482550a0a 0x2344699875f0652) (w 0xca417188790f5e 0x922289c2551066 0x55c15587b503f2 0x1410b8bc9063e)) (q (w 0x1f46171832913fa 0xdbc0b2810310ad 0x36840fc88af061e 0x72c09d81570f6a) (w 0x27f412a8833118a 0x22cc3e882e30652 0x301a12ac75f0a26 0x9c23edc3290ebe))) (q (q (w 0x139c078835315ee 0x9544d387db0f6a 0x144c45989fd0fa2 0xca417188c50396) (w 0x151c4e141cb8ebe 0x144e1108b8684ab 0x22aa3afc35d15c1 0x19dc2fe47d19932)) (q (w 0x2e1e33d88cc8fb7 0x1aec33b8c371176 0xb1c3468811099a 0x73c616861d057a) (w 0x8264cc1d3039a 0x32ac1e784e7154a 0x34ce33d86090c0e 0x35626781c501a9)))) (q (q (q (w 0x135420b84650fa9 0x22dc27984f70bb6 0x122c163881101aa 0x22bc45f861f0c3a) (w 0x1eb4095822300c2 0x230c45181d301e6 0x8c40358c2d057a 0x72c44d81cd039e)) (q (w 0x335419582e30646 0xcac17189a70702 0xadc34687d080c3 0x3560e981cf0c3a) (w 0x1cf42528d7f116d 0x22fc34b86b90d76 0x28ec40888d101aa 0x17f433b82bd058e))) (q (q (w 0x55445d88791166 0xcac030813b1d0a 0x30b400281d3039a 0x142a030c1cb1136) (w 0x29b445b40d593c6 0x133435d869711a2 0x73c118807d1022 0x22fc61682bd039a)) (q (w 0x20cc06f88ab1932 0x140e5889b00c2 0xadc3a188cc856f 0xaf400284cd0d82) (w 0x204406f88ab185a 0x8c4030883300fa 0x72c44d81cd039e 0x19dc5c38c56856f))))) (q (q (q (q (w 0x327215bc2b70f5b 0x34cc3a347d18be2 0x1a645db85330446 0x10042f88cc9193a) (w 0x228c30e88be9147 0x133436086bb0d1a 0xaf40e988c5039e 0xf6002803d05c6)) (q (w 0xedc26585330875 0x22ec05685ff116e 0xadc45987ad007a 0x37c03e88ab1022) (w 0x8c403580611066 0x74c0e681cf185a 0x160e5889b000a 0xf9c2008bd9117d))) (q (q (w 0x177c0c5403d839e 0x37e03e816a80c3 0x1ed20e5c68113cd 0xade00b801d0042) (w 0x1eb626f852d1ba9 0x351a451c697163d 0x166439748c38672 0x11e41ef49e38d1a)) (q (w 0x30b629a8d50970f 0x391239dc73b0dc9 0x138c5f14c578672 0x18cc24c840c97c7) (w 0x54404781869933 0x34ce34e8e1899ab 0x2cfa6a1c5451bbd 0x190c59a4b3f87ce)))) (q (q (q (w 0x28ce34b8a32966b 0x1cea6a7c3310dd1 0x227a6bfc65d0662 0x22aa6cac005162a) (w 0x215a6d0c8bb1cf6 0x227c2c284f30216 0x15344ea4e19800a 0x134c70c88cc93ab)) (q (w 0x61c05385529c33 0x35c443c45538316 0x7340e882fa90f3 0x22da726c005113e) (w 0x356243cce1910f2 0x161442b4d598666 0x7340e882fb0216 0x215a70cc005113e))) (q (q (w 0x3a161b38e578b16 0x3622745c35d05ed 0x3a1444f4d8989f6 0x29c0c44e8d800a) (w 0x21e474688ae9d1f 0x7340e882f7119a 0x1b3a43cc005113e 0x190c5194e8d8dde)) (q (w 0x125c10d840e9467 0x193c32d8da09d23 0x2c54419853d0dc6 0x1444f88791166) (w 0x3a144664da19cfe 0x227c0e681d105ee 0x36866d088af000a 0x22cc73d803d1155)))))))) (q (q (q (q (q (q (q (w 0x231415b403d90f2 0x23160a78e12856f 0x22ca709c2311135 0x22ba73fc87902aa) (w 0x1a9a70cc57d1c32 0x3a1635c86c10926 0x62c035832f1c25 0x393407981cf0312)) (q (w 0x139c58e4e13839a 0x26c45587b51a92 0xcbc0c6805d014e 0xe8440882c71136) (w 0x22dc42b8e13037e 0x3cc17b8e1906ce 0x227c0e681d11c9a 0x2c7643c88b3000a))) (q (q (w 0xadc3408e8b13cd 0x7340e885cd0b96 0x1444f88791166 0x386674488d09c27) (w 0x3862709cb1d1c26 0x384c58e83810ede 0x1141ef4b1d9cfe 0x1824303858d1c27)) (q (w 0xbdc1ae8bab0da2 0x19ec726810b10ae 0x22bc4558e7b1176 0x74458e85310a76) (w 0x227c43c88b3039a 0x2c544574b1d800a 0x3866002889f0b16 0x1b02744cb1d1066)))) (q (q (q (w 0x3932749c6810986 0x20cc74488570202 0x2c76002889f163a 0x2eaa744c53b13c1) (w 0x22bc01e88bb1d16 0x148c29386d309be 0x22cc0e681d102aa 0xf6002889f10f2)) (q (w 0x18ec3698ba7117d 0x39ec1ae88bb1756 0x7440e7815505ee 0x1444f81d3039a) (w 0x22bc29d88ab163a 0xf443c88b30a62 0x71426785e8807b 0x40472b88ae83a7))) (q (q (w 0x7340e882fb162a 0x1444f803d1066 0x22ae4668b17007b 0xada45dc69f163d) (w 0x22dc2e285c10b02 0x22cc466803d1156 0x1cd4466403d90f2 0x22ae3468ade856f)) (q (w 0x2c54457852b0e8d 0x22cc002889f007a 0x215c70c8da110f2 0x7340e882fb0202) (w 0xf415b8005113e 0x22dc66c85d6856f 0xf429b873511a2 0x21e445982b71066))))) (q (q (q (q (w 0x3a44191403d919a 0x139c5b982eb0a46 0x174053809b0f6a 0x22cc73f832f031a) (w 0x233215bc03d10f2 0x40445788570b16 0xadc3dac8331b2a 0x3934002889f01e6)) (q (w 0x70c2658c50856f 0x215c0df88108387 0x39fc0c48367058e 0xbdc0e7822f007a) (w 0xbec079877700d6 0x227c0e882b71136 0xbec3da81cd000a 0x1444f81cd03a2))) (q (q (w 0xf66df883a800b 0x36f20e6c3ad0bdd 0xcb45f441cf88ee 0xade6d7803c83a3) (w 0x34b22f7c7351145 0x151c71d47778256 0x204629d88c48f6b 0x301a419c53f11e5)) (q (w 0x137c6ee483b8652 0x21e6515803c90af 0x396a44dc54d1229 0x1cd470b489f865e) (w 0x22be2968e1c9147 0x24c2459c32f19a9 0x7c5f148b78dee 0x231629d89ea917f)))) (q (q (q (w 0x2ef222dc45b1a25 0x1d0c6eb48cd865a 0x23ce2718cce91a3 0x245621b8043142d) (w 0x3022498c0e516e1 0x27ae5b98525147e 0x312a50bc5ed1529 0x1462515c00501fe)) (q (w 0x29ec41f45198042 0x134c55d4a7b96ee 0x844037823095bf 0x2c760028d74962b) (w 0x1b925b8c73714f1 0x19745834b778662 0x2ef62f986dc974f 0x384a5f1c32d0dcd))) (q (q (w 0x301e3048be988ee 0x312e26d813f0a19 0x19745bb4c5187da 0x11430183e0999f) (w 0x33561f6861a8c07 0x25fc61d4cd98bda 0x344e37b86dc9877 0x16fc2b885811875)) (q (w 0x35d602a86209a5b 0x84a6cac6c909e5 0xcd46a54da1809e 0x36be09f850a9a97) (w 0x36f60a9814f0ff5 0x36fe00c80110271 0x375e3d487e50b79 0x14a267ec13319f9)))))) (q (q (q (q (q (w 0x1da40874ddd89ca 0x7c270bc0050e92 0x49c6b34e1984ea 0x53c08b818a9acf) (w 0x16ac2d2896a9c3b 0x22242d188989c77 0x1c7c36e4e3b9c76 0x17fc54f85fa8e3f)) (q (w 0x1ccc53c4a9f8d92 0x395e2e385289c9b 0x23ca72dc2e31cd1 0x149a4c9c11f1326) (w 0x149a734c06500d2 0x2dba73dc05b00be 0xf546914b6f8802 0x50c2d7850a9a47))) (q (q (w 0x3a2e3e483f89cff 0x2b5a4d7c2dd135d 0x145c14ad7800a 0x232600288c89707) (w 0x2fea53fc00514fd 0x143a44bfb800a 0x3e002800e8e93 0x304a3a6c0050e99)) (q (w 0x143ac4c13800a 0x1d3e002874e8eb3 0x1e723aac0050ea9 0x143cf479d800a) (w 0x1e6600287988f3f 0x1e523a9c0050ea5 0x145ff4795800a 0x31960028c6497ff)))) (q (q (q (w 0x32f2618c0051861 0x144fb4cbd800a 0x311e0028c4693ef 0x315212fc00504bd) (w 0x140894c55800a 0x32a60028ca88227 0x324a63bc00518ed 0x144544c93800a)) (q (w 0x160028e6c9153 0x39b615e84a50d81 0x259a748c6571a9d 0x210a74ac84f0a62) (w 0x3a5674a852f0a92 0x3a5e4a5853d1081 0x214274cc73f199d 0x158c2e84e9b865e))) (q (q (w 0x3a7e3aa879c9d3b 0x1db43aa87910425 0x3a5474b4ea181b6 0x26dc1914e958dbe) (w 0x3a8e0f282f69d2f 0x17c410d86410c65 0x257c0f288de9d4b 0x251c256882a9d4f)) (q (w 0xa3c14286ba9d53 0x3ab63a4875c9d57 0x1de414d4eaf810e 0xa6e3aa874f0f3a) (w 0x3ac63cc878d0425 0x3ace33085391a9d 0x8400b801d100d 0x12fc35b4eb592e6))))) (q (q (q (q (w 0x1d642264eb78d02 0x16342bc8e6e9d73 0x139c0ab85229d77 0x1c3437c858e9d7b) (w 0x3afe0f282fa8df3 0x3b0612780370491 0x3b0e084810110c9 0x622762c32b1791)) (q (w 0x2cea763c1531cf6 0x103c2934b3b82aa 0xfa42844ec99a22 0x140e64ecb8b66) (w 0x1dc2766c3ed07de 0x50c0b247718e9a 0x984134837c9d9f 0x3b461948a8686fb))) (q (q (w 0x87610e840b0c69 0x385a769c53b148d 0x166c3e74e1781b6 0xa743494ed58b42) (w 0x282c10b8aa09daf 0xcac5e14aa1864a 0x28943984ed9824e 0x3b761dc8eb89db7)) (q (w 0x3b7e33786750e19 0x11543038e130c11 0x103222ac6730cde 0x18ec3194e1380be) (w 0x1f3c3e183f89dc3 0x3b960aa83229dc7 0x3b9e0c780e50321 0x59a5bdc1dd16f5)))) (q (q (q (w 0x363c1904ee98212 0x1a41124d8f863e 0x3bb609481909dd7 0x19cc33a84df0db9) (w 0x3a2e3ac8e8a9ddf 0x2c3e19383e7161d 0x265c778c58b10e1 0x19c43398c0a9de7)) (q (w 0x18246e686069817 0x1960328b8c9deb 0x224a5c6c38b1125 0x1ebc4494ef795c2) (w 0x3bee0aa818e9df3 0xec277eca731125 0x6fc0c48121022a 0x25fc4f486089dff))) (q (q (w 0x19cc337826f04d6 0x9be15e8efc84d7 0x3bca4f4ca310a45 0xbd427b4ef386ce) (w 0xca4171831e9dfb 0x9f414085fc9e03 0x19c433a8e629e07 0xd7c1b2879e9cc7)) (q (w 0x3c1e4d589a29e0b 0x29fa784c0a30871 0x338a785c2dd05be 0xe541934f0d8e9e) (w 0x3c2629d8f089e1f 0x84406d802d1861 0x8cc11a816902d6 0xef450b4f118106))))))) (q (q (q (q (q (q (w 0xe0409d83269e27 0x2e161f68b849e2b 0xe8a756cead0109 0x1cd44cb4f1784fa) (w 0x7b43c187989e33 0x19d41c0872a9e37 0x20c11a4f1d8ce2 0x14946ae81889e3f)) (q (w 0x34e1c080d29abb 0x1ca26fac0691be9 0x3c643954f218e7a 0x266c33886751cba) (w 0x1a4207426f84de 0x3c8e0ee82f69cbb 0x21c2792c2f50745 0x4ac1844f278b0a))) (q (q (w 0x3cae3aa87909e53 0x13d2031c063081d 0x8345e64f2d877a 0x17fc69f85fa9e5f) (w 0x3cc607b8eb89a7f 0x3cce2d3868f0e2d 0x3cd63ac87bf0795 0x306a605c6471815)) (q (w 0x142279bc109077a 0x3ce61f684d90b5a 0x8d279dc2df1861 0x12c279ec1e10586) (w 0xf142ff47a78f4e 0xfd45ec41e783ce 0x3843a74f3f8422 0x42457c87cf02ca)))) (q (q (q (w 0x24943328c2f186a 0x25547798ef681c3 0x30dc58a846b01c2 0x2b448181e5142e) (w 0x26242f68c871df2 0x1aec328864512fe 0x23a4137866f0ce2 0x25cc4a187351336)) (q (w 0x2afc42689970e86 0x3864cb874312e6 0x175c58a84ab1e19 0xde463681dd0bb6) (w 0x424081890310e2 0x266c4928665185e 0x5ac06d80f30e6a 0x23a4070808302d2))) (q (q (w 0x21344cb874312e6 0xe741b08ef090e3 0x311c7884ef7870a 0x249433285ab19c2) (w 0x21c44aa8ef70bae 0x33ac39a899b14da 0x25cc42680e111d2 0x13e2438c9970e86)) (q (w 0x319c481874f00aa 0x168c6718c61015a 0x2494332859d0b4e 0x3bde4bf80db0106) (w 0x1eac65e8c471921 0x17642538ad70dde 0x25fc79e8ef7192e 0x199443889890c76))))) (q (q (q (q (w 0x5a439a899b124a 0x23a40418ceb02d6 0x1d0c4b9884d01c2 0xbc7864871932e) (w 0x2adc21185d900ae 0x33ac43886bb094a 0x20c0b4816b01b6 0x1d0c4cd897301c2)) (q (w 0x19bc33286710e6a 0x265c426826f124a 0x69c12f40e191d2 0xd0413e838905ea) (w 0xe840b582350192 0x32616386650746 0x266c78e8a8f1dbd 0x209c53d82c70192))) (q (q (w 0x23a44cb84c9099e 0x19c407086bd094a 0x326426826f0cde 0x3240d3c5db12e5) (w 0x19c407086bd094a 0x1aea064c26f0cde 0x19c44a1865f157e 0x17fa070c26f0cde)) (q (w 0x1d3c1e08871805a 0x5a40b58c9f01b6 0x13d2474c5ed124a 0x199460983bd01f2) (w 0x33dc6fb4a8f924a 0x3bc256bc78d0276 0x137c56b816501ea 0x1c43a78a8f12aa)))) (q (q (q (w 0x199467188e900f2 0x25942cc85ed124a 0x3bbc4b246658b46 0x19942eb48e985b6) (w 0x265c2f68c8719d6 0x168c47482f68ccb 0x240c0ee85d91de6 0x9ac22a8609094a)) (q (w 0x19c44bf86530d76 0x9ae13786730cde 0x1e4038874d0f45 0x302c4c444558592) (w 0x384209826b0cca 0x25cc39a899b044e 0x2552070c9970e86 0x1fc21183bd0afa))) (q (q (w 0x69c25284cf104e 0x194c252894312fe 0x38435c86bd0cbe 0x19bc33889970192) (w 0xdb2064c84d04de 0x83418f40e1870a 0x4fc0a28758834f 0x9be39b8f1c84d7)) (q (w 0x1ca2332c329134d 0x19be33886750e6e 0x1e72339cf23048d 0x3b7a33ac389070a) (w 0x265c5c68743194a 0x77c33a482792e6 0xb1c040839b046a 0x19c42ee8b70909b)))))) (q (q (q (q (q (w 0x1822eec99b132e 0xcac171866f08be 0x13cc079857d0192 0x14142be895509a6) (w 0x266c4b985dd132e 0xd9c7934061904e 0x240c4cb826f073a 0x184413899b12e6)) (q (w 0x259439e8e6280c3 0x25cc413899b00c2 0x3261638bf480c3 0x1872137c6c30c39) (w 0x374a22fc29f054e 0x175c03045dd8a76 0x19c625284328cdf 0x2772413c53b1c7d))) (q (q (w 0x240e55d88e9877a 0x16ac4cd8f1919e1 0x224c030866f0b32 0xc6c3668aa680c3) (w 0x224e086874e8cdf 0x2496037814502cd 0x1444a1c0590465 0xda433a495587f2)) (q (w 0x15c70b49658746 0x134c4d4850912e7 0x1cdc60f497f807a 0xd0413e879c9313) (w 0x8cc11a8755053e 0x57c0a283a10746 0x8bc78b81f0932f 0x1d641fa850c9337)))) (q (q (q (w 0xf2465f49dd84d6 0x2b9a547c7bf089a 0x8441fa8233009a 0xd241a1839a95af) (w 0xf0c2784ae785c2 0x12242ae87cf171b 0x134c4cb89a90a1a 0x1b3c33680f9020e)) (q (w 0x134c3aa874f15ce 0x17b456b80f9020e 0xe8c1a0825e95af 0x2f6479e820f0742) (w 0x2b5c1d4892310f2 0x31a44bb48798206 0x1e6c3674ad792f2 0x26123cdc66d04ba))) (q (q (w 0x302e4b689831a5a 0x2f345ec848b0d29 0x1ffc63a8c370452 0x325a65ecc190fea) (w 0x1a3c3ce844d0b5a 0x30dc1148bcd0cd2 0x1d543fa8cbd18ea 0x3cfc15f82c313ba)) (q (w 0x3e40838c5d18eb 0x155a65ec4d3171a 0x155e21b84350992 0x21f256bc8b915ad) (w 0x21e44de4cf19d9e 0x32f64de8cbd05de 0x1d64286806f1285 0x12241fc494384d6))))) (q (q (q (q (w 0x12244aa4cf78a1a 0x385e26989a90a1a 0x1e2c10a825b132d 0x57c0a282330e9a) (w 0x134c4a187c91c2e 0x220270bc0f9020e 0x385a71fcdc90286 0x385e2698e3f1576)) (q (w 0x398e44b858510a9 0x26a40a18edf9116 0x3b5c1b64eef8206 0x2b5a76bc6750b66) (w 0x1e6256bc0611cc6 0x19ac3cd4ed79dae 0x33dc0a18ad68f37 0x3bbc2cc879b1dae))) (q (q (w 0x1d5400787c90ffe 0xbbc26987590e9e 0xb0c07c81070206 0x1bc0b44ad7857e) (w 0x2b5c76bc14519ef 0x1f7c2584ad79c2e 0x2b1c1f783e90eb2 0x2b5c62683bd196e)) (q (w 0x385c16380f9020e 0x1f7e4de8cbd18ba 0x384443c8b8d18e9 0x21e607c810709a6) (w 0x3b5456bccb70bb5 0x1d3c007879b0bae 0x3a2a63ac4d3028a 0x5a42d0806f0106)))) (q (q (q (w 0x134c63a89a90a1a 0xeb4453885e997b 0x1f7c43c8cbd074e 0x41c08180f305de) (w 0x21f23efc9bd01f2 0x1614476485f8286 0x40c42d88e110f3 0x1132453c7df137a)) (q (w 0x166c65ec759171a 0x26a428680510b42 0x239c4538c7502d2 0x41c07c87df11ae) (w 0x1f7e17784d3137a 0x8521a4c34905c1 0x229e1188235052e 0x143463ac0590461))) (q (q (w 0x852708c14500de 0x38640f8823304a6 0xe3c1cc4e17914e 0x7c412b825304fa) (w 0x1614445438f9c32 0x3b7a778c8551ddf 0x50c4de81030bae 0x120c2264edf9352)) (q (w 0x3c58e879b156e 0x141c09f83a704d6 0xdb430a86ce9de7 0xe14378839d0686) (w 0x265c70c8c470462 0xb1c25846158b7a 0x16b455b838f046a 0x3bcc76a8b1d088e)))))))))) (q (q (q (q (w 0x1ecc3a785070286 0x1e1c007879b0fae 0xbbc0a2874d0eaa 0x1f940a18614871f) (w 0x1e1c70b800f0f36 0x57c3a6878b0eaa 0x11942ed82ef028a 0x13c41c7843d0882)) (q (w 0x41c76f87df09a6 0x22044de815f01f2 0x3864708438f8286 0x10f63c489430eb2) (w 0x1e1400781f11c21 0x1b3a0f8c2590f36 0xe7430984478686 0x311c33a86f106da))) (q (q (w 0x185c36746138586 0xe844cd8ae70e26 0x1d5474587870c26 0x6d230ac16900de) (w 0x2f41c1839d068a 0x385a05ec2bf188e 0x1d343aa878b0f0e 0x20c1f683ef0f67)) (q (w 0x11062de8441151e 0x16b422683b90c29 0x7c421e850d0912 0x134c08380f91b92) (w 0x143424481f10882 0x3e46e4843d0fd6 0xe3c76f84d3020e 0x13c417787df137a)))) (q (q (q (w 0x11941e441f189a6 0x7c40b485db0106 0xe3c6e4843d0f7e 0x1f7c4de810701f2) (w 0x7c626984f105de 0x1b3a220c6510aad 0x2b9c1a086170f96 0x2f41d183a11336)) (q (w 0x31543b3807d1cfe 0x1efc27883c90886 0x3a2c3aa8787087a 0x41c269850d00de) (w 0x20c1778dc901f2 0x1f7c0f885b71562 0xe3c2868489137a 0x8ca05ecedf09a6))) (q (q (w 0x217a0f8c2311c32 0x110446d438f817a 0x21f4558806b082e 0x141427686df076e) (w 0xf9c3ef88e302ba 0x2f4269838f0a1a 0x176a05ec4d309e2 0x1134278838f88ca)) (w 0x883 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,99517144965253),(7,1805979735667294212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(25,515044718053547161499015979150),(28,8560262142083443769477),(30,548888),(46,7969961814927749488775),(48,235),(49,1035941177416278159),(50,7969822193993922060423),(86,8412530502476195242009),(94,6678478025946548576281),(100,29139809837073),(105,101166210342935),(106,572017632124526614),(111,22541666254865),(112,8523726907),(137,207993875794555023565875363844),(204,7181475908),(206,8080475631340185878675),(211,104465954127911),(212,364833902961049620),(225,8301940153461960220805),(229,1153061709319610556),(230,224307217989731),(231,15302434965),(232,136901949825159),(233,9445746397715736240273),(243,454917444138770437),(246,10773132750418941878276),(247,10773348923201055662084),(248,88255274414892394825711620),(258,810742502202318980),(259,1026915284316102788),(260,1026919682362613892),(261,1026919682631049348),(265,1324083581899038726),(266,1324114368627269638),(270,8560329705974398263431),(274,1035923583082487942),(298,7859258841835083341957),(303,32038784983802034472189980),(309,15089828501747556081668),(311,67627347927078),(324,9445872477612233072813),(330,76471494859125663271723153),(333,9683496604854182252543147880195918343189731262468),(345,13825794191),(346,1139542110049312935),(347,5704802357),(368,1819486138784964626),(393,1121523314164293729),(397,46732801359901),(420,1819488887564034066),(427,124258908332187),(428,981902380337037398),(438,69826370846779),(439,8633927506343123763357),(441,9335106447525364908189),(446,103915929854108),(455,6510190661),(466,80273342496835),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(483,11953868503918762827780),(484,11953940561512800755716),(485,11953940565911115702276),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,1026937276964839556),(507,12027664488512367419398),(508,12027736546106405347334),(516,8191327264457945694343),(518,963883583378350214),(519,1035941177416278150),(520,1035945575865442438),(542,67958809740890541419412225864440627204),(543,14563614787),(544,1010191112170163812991679184962),(546,125906229469332),(547,549493036112388155),(550,15053020595190753755202),(552,923326993851793540),(554,12130544221903226470881691335905116169),(555,932334193106534532),(557,9408974512256620175567),(558,986377388634980484),(559,56631426015279),(560,119860593524899),(564,69826371108895),(570,1153052362061488304),(578,56631426162767),(579,53332622827535),(622,14499546213186808733714),(629,981902380739747986),(636,454892702174330888),(648,9408960999258379182261),(649,1071984270167023791),(651,75262421465556245397282949),(652,8634058124478226407589),(654,8265145763751085457574),(681,41210611658986026705938331489403060372),(685,52232909922324),(687,139102515347484),(712,138553499222172),(715,7859218307238809895077),(735,1153061709319774415),(750,64987179224159199817810068),(759,140204712976574),(761,15436906723),(764,77379960255384546129690686),(768,53332622827593),(769,1049450876786745509),(777,1000293939048533686067575267369),(787,1076488417469587590),(817,9150634525732254580777),(818,104465752727702),(823,5704687645),(824,7969898772232433369169),(825,455615133428830154069354389554),(826,1819524075560099884),(828,200118431744044),(837,1135037413527748780),(841,1648378493358686254),(842,1648386740299874350),(851,1144045712428351662),(880,46733807820825),(890,1819523526945357882),(892,633901773380077451713015414940),(897,1144052860663316666),(901,1148544913472413897),(904,4685972948162437439538),(911,9482775003198496850098),(914,4746648413806832134428326526255252),(925,1148554809748234424),(932,1751936540138848260),(933,328785315336847385),(934,1769950938648330244),(935,1787965337157812228),(936,55531042054164),(937,1751958533056086060),(938,1823994134176776196),(939,3318039),(940,1842008532686258180),(941,7748447747163028619411),(943,12684615711),(944,3318025),(945,136347965653089),(946,360328106927792153),(949,3252501),(950,56631425687559),(951,140204712902846),(952,19948382936384840604368900),(954,9371635122109512581172),(955,815235655193903188),(957,1153061709319471277),(958,3318043),(960,3219749),(961,3252517),(962,3285285),(964,3350821),(966,3252519),(967,3285287),(969,3350823),(970,1769972931565568044),(971,1787960941393371154),(972,1783483730447679532),(973,1801498680323637266),(974,1819512527466643500),(975,1842030525603495980),(978,1769946542883889170),(979,262472305868950137102397882384),(980,14499618272979467206722),(981,14942340130748496445506),(982,1031442526463664276),(983,69824827088921),(984,579421832775745762476176982148),(985,2069053387529522128980127495798788),(986,1031441426146336915),(988,138552894742660),(989,2150183033198643116711202311913476),(990,3318085),(993,3252551),(994,3285319),(995,3318087),(998,1837529677708247086),(999,14610298737421724516418),(1000,1148544913942175945),(1001,12064648055249806393410),(1002,262470492148165809933201719312),(1005,130298906689572),(1006,80273342496875),(1008,756685010740740136),(1009,1026900988382969956),(1012,900800198816596040),(1014,954843394345042004),(1016,138548264091780),(1021,1143994578694602878),(1024,963850593599782998),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1028,810728206269186100),(1032,1040449724912705683),(1033,657604719426961424),(1036,9334867750697129189524),(1037,8634116662475946819734),(1043,64987179224159200287596694),(1049,1031448024021803144),(1053,99517144924293),(1054,54429382639636),(1062,1000293939048398565982918221841),(1067,9408960992110882447510),(1072,454900949786730537),(1080,454917442997755909),(1084,123706333700136),(1089,80273342496798),(1097,119989023840511190087385094),(1101,1031448023216103557),(1103,136903493230745),(1105,1148557008569802909),(1106,138548934582325),(1107,10847144905045612494854),(1108,2150098844208105591415719610859524),(1109,1062977067220328529),(1111,1031442526463713481),(1113,761196308224704647),(1115,9408969982265559056532),(1117,1153061709319487663),(1119,65289853477490068022427795),(1121,1153058408234393753),(1122,70730610069669692843434119),(1124,2150098844208105591415721020260358),(1126,9372067511108141121686),(1128,5132024102819174754963721633185968),(1132,8449581680390435315848),(1140,454910297179234340),(1145,8412688192242479177875),(1153,55531042054180),(1158,68915560935102388437680265),(1160,1117012568181407864),(1162,574473094970082794893888102536),(1164,574469467638996422422275620996),(1166,1116976830361927800),(1168,1044962122311188649),(1170,391835709247488007),(1171,76169115852790163351765140),(1172,117658684162199),(1174,1116972980930379896),(1176,972895730300788883),(1178,828761848245551251),(1194,98531217785703672605704233),(1202,14905541226988338282525),(1209,175807434773135138068101242884),(1215,232759024658408804971605827588),(1220,1148557008301703358),(1225,65289853472986468395065491),(1233,463922444504809545),(1234,46732801155094),(1235,104465954152598),(1236,51682885672982),(1237,69825297276990),(1238,436896997308620825),(1239,382838957635182617),(1240,9408812373322977894598),(1241,463922444504735766),(1242,1076464776492998806),(1243,1071984270166614182),(1244,1153061708313116883),(1245,51682885394454),(1246,5839167508),(1247,1013428127551529110),(1248,7969952822025367224453),(1249,7969952822025367494789),(1250,9261238419633185661061),(1251,130304208306228),(1252,130306355789908),(1253,60480052568134),(1254,977347095474798616),(1255,977365239832772680),(1256,977347096280104984),(1257,1071986469257216049),(1258,68009493773195773224362132),(1259,977365238222061640),(1260,1148557009912398040),(1261,977365238222078024),(1262,1012666085185398941849200246788),(1263,1139538264443338948),(1264,8523368657784919367830),(1265,1153061705090981983),(1266,9371923354684687646792),(1267,1153061709319864508),(1268,8191327264456402321558),(1269,65289927250955563173068932),(1270,9408852905719019782279),(1271,136904298799288),(1272,621503028255454755554388623508),(1273,8006697660043565269044),(1274,81918515552281),(1275,262470492037476332793191841836),(1276,9408915966558156980386),(1277,1148549309102653602),(1278,968375086901174407),(1279,846777897163399315),(1280,959370087072440467),(1281,62870046267194771252543621),(1282,7933005284632488460420),(1283,6936804533563641110676),(1284,855785095612776583),(1285,77077654905419305472770198),(1286,454889953395154949),(1287,1564720),(1288,3726571094801937383449),(1289,101715093651496),(1290,833251703238492188),(1291,463926291520200745),(1292,1053947328648847525),(1293,101715094102056),(1294,571989054014914218706867503236),(1295,1071984270166769833),(1296,1139511872942481556),(1297,855785096015585430),(1298,1148546560659128482),(1299,1148557009912398008),(1300,725165861937872926),(1301,14942159953224739758086),(1302,69825498669118),(1303,9445872507302470000848),(1304,116010826121366),(1305,140204444541154),(1306,46733808001044),(1307,1144045712428294318),(1308,9445804950007913750725),(1309,69824827088918),(1310,689133764974657566),(1311,12349366422),(1312,1143998428126150782),(1313,29140413816852),(1314,454896551270359060),(1315,65289410570967669760229521),(1316,1450044),(1317,70125667436419618410012692),(1318,136901613223960),(1319,1121512867863625752),(1320,65288783381671362859958405),(1321,1157562007659987028),(1322,8560320698775009566884),(1323,1017933926403367090),(1324,8560262140434176311432),(1325,8560262144832491298952),(1326,46734747541529),(1327,1153052362061512877),(1328,1135032463845400645),(1329,136904768684213),(1330,45633759518740),(1331,572010484829143110),(1332,139104932921560),(1333,684600476050317336),(1334,8523620439),(1335,274854729019115366590001463342),(1336,140204444549336),(1337,8523218975),(1338,4685968450061643268132),(1339,83571407052824),(1340,1153061709319880926),(1341,900803498021822473),(1342,631424986680919950936589779111),(1343,2150190453584585897409895756611588),(1344,9335106447525834768546),(1345,454892702644117542),(1346,1121523864859910328),(1347,103366442524836),(1348,101167217803412),(1349,141303956013140),(1350,684616968859017240),(1352,9335097462319832735908),(1353,1139534964633067667),(1354,454917442998018089),(1355,69825498578975),(1356,9999917124),(1357,59380406591556),(1358,137454121795771),(1359,1639365795270721604),(1360,631420149206582900915682164886),(1361,1139511872942481541),(1362,1139534965237235890),(1363,46734747541533),(1364,1135016514014601241),(1365,1153058409375523029),(1366,633901471222454571343560704204),(1367,1148555905367113890),(1368,47830836387848),(1369,391853302507364377),(1370,9371513490831155994649),(1371,360328107062009881),(1372,10133643272),(1373,55531042127945),(1374,810733700538114069),(1375,1712225),(1376,5704671252),(1377,46732801245204),(1378,40134926082068),(1379,328801260268757017),(1380,1144051206965936180),(1381,810717758425391156),(1382,98964570120244),(1383,22541666271249),(1384,1017933926738911410),(1385,1017928977325973682),(1386,8412616116498780954676),(1387,55531847458893),(1388,1071984268623085677),(1389,10133643284),(1390,1450046),(1391,55531176370249),(1392,8523317279),(1393,1031425481885720733),(1394,136901345706132),(1396,17249017982),(1397,8560320698775009263749),(1398,9194119188),(1399,1139538264443338916),(1400,382843355278901268),(1401,7379400237759766667285),(1402,136901815607429),(1403,828761849185280148),(1404,382835108740366361),(1405,71333560125763489279221905),(1406,136901815607460),(1407,756683907134595081),(1408,136901949825174),(1409,108307600261140),(1410,29138735923205),(1411,139104932921528),(1412,69825297104947),(1413,1153049061915754605),(1414,46732801155080),(1415,7342659923133277651031),(1416,6641264763532747374617),(1417,810701265616691252),(1418,463893304023654407),(1419,1826913),(1420,9371513496329653895193),(1421,9999425558),(1422,247610980104290664207699984388),(1423,1153061709319880894),(1424,972895727079120967),(1425,138544975437911),(1426,40134926082070),(1427,900767759061950487),(1428,104465953898547),(1429,7674624745369370738828),(1430,1134954939752456217),(1431,1135017063098949657),(1432,137454121820307),(1433,29139004497928),(1434,1121523315103957145),(1435,69821740081169),(1436,69827176357919),(1437,999917878962200729),(1438,136904768659609),(1439,109411541114962),(1440,4026867729),(1441,136904768684185),(1442,136904768675993),(1443,1121523865061073049),(1444,136901614051380),(1445,76169374120719644240347284),(1446,4685936913317500280857),(1447,972895731307806868),(1448,1153058409375604937),(1449,140754200363189),(1450,90713736257556),(1451,1044961022799618212),(1452,1008859098927800343),(1453,1121523864994226360),(1454,69823731201487537983512728),(1455,495452589698629654),(1456,8338788611661828890771),(1457,8302003217603390636168),(1458,1153058408905744568),(1459,136904701649080),(1460,17047216301),(1461,117657945956485),(1462,1135012122142802076),(1463,8523409192380991725769),(1464,1148557009174143198),(1465,118761685827731),(1466,454910296507842580),(1467,140754200363177),(1468,954810955395702807),(1469,1062975421307985957),(1470,688320655260561283149612597257),(1471,6789217068525814456402),(1472,109413756452999),(1473,314470321470415540720478142508),(1474,463922444504735782),(1475,1067469673342738564),(1476,1121523315238314168),(1477,69521019982594984262156422),(1478,55531042127949),(1479,65288783476258500376731781),(1480,9445746397715736682656),(1481,118209849352345),(1482,9445746394417134690464),(1483,1121524414547656776),(1484,65289410679057909577621637),(1485,1040455769877504071),(1486,139654889914463),(1487,576949881743031782161312530582),(1488,101167015452695),(1489,1040435979876712623),(1490,116004315774998),(1491,139104932528297),(1492,1013431976379195542),(1493,1153060609606852796),(1494,463918595878494230),(1495,7969952822025031950489),(1496,572004987136368662),(1497,968391031027835033),(1498,9408852906269715513494),(1499,127008962560166),(1500,1040432680938946695),(1501,463918596079820822),(1502,1126026365982359730),(1503,5192928283519737489893227177984134),(1504,1135011021691650204),(1505,8449437547608159715461),(1506,131403989008559),(1507,9445881522744840306863),(1508,101167217893526),(1509,626473528607488225424522363030),(1510,60480052568102),(1511,9408852906269715611798),(1512,1017928977191755954),(1513,77681785917951778623750280),(1514,101167016493119),(1515,77077654905420954740211862),(1516,56631627399206),(1517,463926292795432998),(1518,1144015472569794708),(1519,633902378470221580884275273890),(1520,77380661366775035649687714),(1521,140754200232117),(1522,136904298635417),(1523,954848893111279751),(1524,116561655931045),(1525,1044961022799618249),(1526,1071984270167023814),(1527,7969952822021810364549),(1528,9445881505702812680354),(1529,125355601207437),(1530,3557163037),(1531,8302007721203017785480),(1532,69822545387549),(1533,2048766033420227578026672261546020),(1534,8486403092793753395252),(1535,119989355976491107170304004),(1536,122407650373614628820762655),(1537,9371972920119111884869),(1538,6789217068525546537093),(1539,71335183677961896250114245),(1540,63777626147688221615734916),(1541,1153046857388949600),(1542,140203236540585),(1543,968391031363502228),(1544,846777897163571333),(1545,262468981064678267941168398340),(1546,382846103252607001),(1547,6936804533558808584260),(1548,56631627227183),(1549,382843355748802580),(1550,1153058408234655928),(1551,1153061709319749822),(1552,8412562077158187901096),(1553,1130522268155822230),(1554,15944596389893),(1555,6510305311),(1556,1153061709117513823),(1557,572018182081609791),(1558,1148554809278390456),(1559,46731995848709),(1560,25994340227052891329839108),(1561,1148548762098712766),(1562,8523620443),(1563,59380540940324),(1564,46731324760083),(1565,1026940575633997924),(1566,1148545463832297638),(1567,972895731106521223),(1568,52230829105175),(1569,1026932878649893029),(1570,65289927304980064185040958),(1571,1819512527466668073),(1572,65289669037080275546341511),(1573,47833453633555),(1574,3726625152843020312601),(1575,1144034165945630846),(1576,463918595274121235),(1577,572024229194063903),(1578,14647097636780345909273),(1579,1153058408100176025),(1580,9371914346387263750270),(1581,69827176046639),(1582,696387),(1583,69825296998447),(1584,4021795574921199894572),(1585,4021795574921199894577),(1586,32040260844939413081341956),(1587,486444287844851717),(1588,9408979016955356160162),(1589,999917329072046230),(1590,103366241058964),(1591,1040449725718405270),(1592,4161232925),(1593,1040453574143418569),(1594,319778115947659271),(1595,25390246441303524251942918),(1596,999917329072070806),(1597,4899495977),(1598,140204713033950),(1599,1148557008099393566),(1600,46730922090515),(1601,7181475876),(1602,463924644064911433),(1603,56631426293839),(1604,8006855311323586511014),(1605,9445881511203122577584),(1606,59380540940356),(1607,436889300592959505),(1608,8523218991),(1609,4021732513529488326700),(1610,8523702366),(1611,8523595835),(1612,574474002033391393989526339718),(1613,8781695141208057897161),(1614,1148544913740849353),(1615,56631627014151),(1616,628938526951513701686440427536),(1617,71939646596761009949286436),(1618,1548350),(1619,8523317307),(1620,207993875794555024665588318212),(1621,108312969494662),(1622,127558852821167),(1623,9298118379386046660742),(1624,1148545463832068262),(1625,91820294217736),(1626,1783486482179801134),(1627,55531042119757),(1628,3154370577),(1629,140204712566957),(1630,17614319690375003905340867717292408836),(1631,6107603012),(1632,454903699236519941),(1633,56631627382820),(1634,9445881510651621875888),(1635,70126220906306276918108296),(1636,8523368657784785150088),(1637,1117012568382709880),(1638,68916741670855888258367620),(1639,17181909161),(1640,1153060608197230779),(1641,794703),(1642,495452590436966473),(1643,139654888955999),(1644,495452590638293065),(1645,9187505472788638302376),(1646,633901773896631307477961785506),(1647,8523620383),(1648,122408425186410819356295234),(1649,119688342092277903713206338),(1650,131398552559654),(1651,900789750972801096),(1652,25841275027464),(1653,6510190665),(1654,1148554809748152533),(1655,1148557009912430780),(1656,756652568838610964),(1657,103366442524835),(1658,1130504673687797908),(1659,22541666271239),(1660,999917328869679127),(1661,70126220933327874010955926),(1662,7859209291242790887558),(1663,968391031363379333),(1664,8523395679932774949014),(1665,626461136084909589234153734276),(1666,8560262138234951311495),(1667,574473094970082798742581878982),(1668,7969952822025031950483),(1669,1148557009912176828),(1670,139654890217658),(1671,999917878962102407),(1672,69823657410009289765077124),(1673,1148557008368713906),(1674,631425893781167081870488567970),(1675,579420320474669516182225436829),(1676,972895731106496665),(1677,53331616145476),(1678,1026922432013565992),(1679,40133852315655),(1680,56631627333679),(1681,65289853509024612403519621),(1682,14646949005897947717653),(1683,981901280825409620),(1684,463914747386470468),(1685,12027664488512367419431),(1686,9445881522747793481828),(1687,1765480330611507246),(1688,828761849185075237),(1689,9445881511201511907504),(1690,136904567349401),(1691,53331683303455),(1692,855785096216961193),(1693,1148538315999994054),(1694,14160666644),(1695,88255311515560969450618884),(1696,55531041660933),(1697,140204444393673),(1698,981902380739747991),(1699,1153058408234418329),(1700,53332622778385),(1701,6936791021115223023769),(1702,77379554490087314904653984),(1703,136904768684201),(1704,1148554809278398648),(1705,1040450275608436883),(1706,65289410679069454651039877),(1707,75566202636138020875944082),(1708,139104932864153),(1709,454910296508121096),(1710,38219686411668413205998678092641648788),(1711,569520428118590078569229238409),(1712,1148554809278136473),(1713,7969822200040766210183),(1714,999917878962176153),(1715,65288783476248604302254213),(1716,139104932790456),(1717,7969961822626411495574),(1718,7969961822626411495577),(1719,63778253305456582278062212),(1720,6510272543),(1721,569517707998579934010404946054),(1722,495452588557393927),(1723,68915560935102388437680260),(1724,1044961022799421613),(1725,140754200355000),(1726,9187550532977523703905),(1727,140204444491945),(1728,1062977070912282788),(1729,140754200338616),(1730,140204444524728),(1731,463922444504834121),(1732,9187541525228378857685),(1733,972895731307823254),(1734,139104932896952),(1735,8486358059002610696360),(1736,1153058409308528824),(1737,4021795574921199894565),(1738,6644473876),(1739,1121522215726686392),(1740,633902377769191260138602070178),(1741,454917444139032612),(1742,463926292661215268),(1743,9445795942809799827632),(1744,1324083581899038729),(1745,633901773896640341065495593122),(1746,8449437547608159789189),(1747,972895731307823239),(1748,9445746397715736633504),(1749,9445746397715669524640),(1750,382851052867067929),(1751,423386199231766547),(1752,1126026915805282482),(1753,8449631216137508806790),(1754,46731190542358),(1755,4161085457),(1756,7268863942938726662278),(1757,29139004497942),(1758,9371914347487110922366),(1759,954862087519248519),(1760,1153058409375604949),(1761,8781695141208057831625),(1762,1153061709118496990),(1763,69825498636355),(1765,9445881514501254799550),(1766,887308094182588581),(1767,55529833930793),(1768,70126147164355531113824388),(1769,65289410679062857111486612),(1770,8449581680390569533588),(1771,2555846082366163931527589801771038),(1772,136902687924377),(1773,972895731106570390),(1774,999919528229519510),(1775,140204444418249),(1776,628941248031101359237451366550),(1777,1148557009912316094),(1778,972894631594926228),(1779,140754200355032),(1780,1153058409308528856),(1781,999917878962176135),(1782,1121518367436087431),(1783,9335007374382420172932),(1784,136904768757975),(1785,574473397570472581674774593668),(1786,972895731106242695),(1787,10847149439983603220486),(1788,636377652609994393283309510809),(1789,8560262141533687939208),(1790,1153061707239252158),(1791,8449581680389965119635),(1792,968373436022988947),(1793,9445804952206936891567),(1794,8191327264457945718919),(1795,8302007728900203028615),(1796,65289669010057028514816133),(1797,8781695141207319584934),(1798,34088887328785),(1799,999919528296767623),(1801,963883583378350217),(1802,4624924240484863793642370216673428),(1803,5963751411287831749918539980521476),(1804,10773348927599706152964),(1805,127008962560169),(1806,65289927187903518518485139),(1807,1062977070777794597),(1808,972895730300797025),(1809,1564732),(1810,534855084371945943980223701127),(1811,9445881511201579065520),(1812,569519521424225367597751271558),(1813,999919528296767638),(1814,986407080079573087),(1815,986407080080064662),(1816,1062977070777917636),(1817,70126147096801536703266948),(1818,8560302678878136598664),(1819,139104932913336),(1820,4161183773),(1821,139652338819167),(1822,65289410679057909309161607),(1823,5839020057),(1824,1648386740299874343),(1825,1148557009912266936),(1826,1153058408100200601),(1827,140204444549304),(1828,968391031027605652),(1829,118211795427425),(1830,1148557009912447198),(1831,22542404427784),(1832,139103321096259),(1833,1040432680939102358),(1834,7859141737249454194841),(1835,9408852905719624155286),(1836,1144037465621381325),(1837,103366241099924),(1838,1035941177416278183),(1839,139102515650588),(1840,125358554259588),(1841,15099740188),(1842,67623992123440),(1843,8254881851),(1844,999917878961823879),(1845,1753155),(1846,1153051262548844593),(1847,981897982155882520),(1848,8634089656273023344775),(1849,77380661434355422365843618),(1850,6789194545579406041221),(1851,6789217068525815013509),(1852,1013431976379072665),(1853,999917878961578119),(1854,572010484829167638),(1855,409875400349704217),(1856,136904298913976),(1857,828760191997779988),(1858,77380624464302782478155950),(1859,139104932896949),(1860,8523364151435908554902),(1861,252563344724350999821138575364),(1862,572011034853392434),(1863,65289410611503914898604180),(1864,136904567357609),(1865,9445872504003465158832),(1866,1121515609998917656),(1867,8781695141205238923414),(1868,16980582569),(1869,138550881624088),(1870,139653010940110),(1871,262463237744553761983627837444),(1872,2089330845372795292462036887445508),(1873,454896551270432809),(1874,130857387729065),(1875,8412679160296561352741),(1876,1135017066924613713),(1877,1071984268623061157),(1878,178283313818643190094904737796),(1879,178283314408939000453610389508),(1880,32038674249289998237229062),(1881,136903627710633),(1882,1008926177124515936),(1883,9445872507302469804233),(1884,262470492037476332790507159556),(1885,1139523965959733272),(1886,122060287959187),(1887,454892702778335252),(1888,8560118009301034123397),(1889,954848886466486293),(1890,99517547618454),(1891,67103352950413652806238343),(1892,4503229787095005882048728666259588),(1893,572004986935435337),(1894,2028486098790218399601680219283477),(1895,47830836387860),(1896,103366241099940),(1897,64987179116064012466552977),(1898,119687567288493311217205314),(1899,47831507476487),(1900,1031423832416788613),(1901,77078245444454833737531554),(1902,17614096571487847391846150224063021060),(1904,1071983720276967590),(1905,2150187984958800258232302042628102),(1906,968375086901149849),(1907,7969822190145161552008),(1908,382835107062530056),(1909,1035937327380496551),(1910,65289853400915678338285701),(1911,139098757791774),(1912,139094663610396),(1914,71335183677961894102401192),(1917,7969961814928219381896),(1918,382843355815911461),(1919,4381493223491685054086858595696774),(1920,104465752727718),(1921,55531914371117),(1922,1842030525804879918),(1923,4685936917166730846270),(1924,70125630574459423940616337),(1925,2150190453584401461496005454520324),(1927,9371783756843356307606),(1929,3800484189480675614761),(1930,97867675459607),(1933,262460819671553603842240454660),(1935,328789163828871193),(1936,1148555359906701534),(1938,29140279664661),(1940,7859159753297432559769),(1941,1328598175166021636),(1942,454910297112125460),(1943,91816603738213),(1944,17614096554156082120614521895129235460),(1945,572024229798355023),(1946,247613398103503846055725809668),(1947,3726625148993857298457),(1948,572013783632502857),(1949,212945635988693620552458354692),(1950,55528357437448),(1951,463926292795170823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2751765,get4 s2751765 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2751765 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbf22abc9650741 0x18560f285bd86ce 0x21fa3b3c0211011 0x50c43f47cb9d9e) (w 0xb863aa82e08fbf 0x241c55e858511f5 0x1f964de80bd0212 0x1d9e00b801d0ecd)) (q (w 0x11343a7826b19ed 0x41c2cd85a11daa 0x175c48089bd01f2 0x1fae2698b8d11e2) (w 0x3e43f5843d0881 0x23c448089bd020e 0x175c2cd85a109a6 0x26f221ec7e5017a))) (q (q (w 0x10f621e84418212 0x7a61b281e905f9 0x23543f2c10919e1 0x2f3205ec0bd087a) (w 0x318c34a8c370452 0x191426484308fd7 0x250e623839890bf 0x1b024b2c0910fe1)) (q (w 0x28824cbc67b0ca2 0xc8a4cdc1230656 0xfa475c4a8f8656 0xcac18443e9877e) (w 0x3b8c3fe87ea95cf 0x21da3f5c2bf0f56 0xd1c73247fd9336 0x266c42a4c638dea)))) (q (q (q (w 0x2f2e0308bca99e3 0x214267bc2230c69 0xb8c5474dc98656 0x399617183229c23) (w 0x3b7e336866b0d9d 0x203a779c6451961 0x1ff44294ef7838a 0x3be63c588a68ffb)) (q (w 0x3c360ef836505f9 0x1132629c6f118a5 0x1c7438d848b0dde 0xfa47668e8c9e23) (w 0x3f426983bd0772 0xbc1de87b29e2f 0x132432884308f67 0xfb44534f198a9a))) (q (q (w 0xbc2784f1d882e 0x1bc41a0871a9e47 0x18ec34b8bec8683 0x311c1c3839a9e4f) (w 0x3ab411a4f418f32 0x1e2c6238cb91e3a 0x1d3c3a687550f32 0x3d0e02b803d0ee2)) (q (w 0x3d027a2c67b0c19 0x3d0601e87550e9e 0x25b47a3c58510d5 0x17c41b9886c9e93) (w 0x19ec5d5860d03b6 0x16144314f4b80c2 0x19443074f4d9276 0xa0c7a04f4f8cf6))))) (q (q (q (q (w 0x1d5416e82f1188e 0xe1c3cc4283807a 0x3ab41194f418706 0x1e640dd80b90542) (w 0x3d041cc8361034a 0x1eca05cc03d0e9e 0x852150c3ed082e 0x311c117839b070e)) (q (w 0xe723d9c2dd05e2 0x1d3c0ef82f51e82 0x1b3c17883a29d5b 0x250a178c22f0c2e) (w 0x1b3c1f48f410de6 0x77c17982f51dbe 0x134c76683b91e3a 0x1d343c587550e9e))) (q (q (w 0x36c7564617821a 0xd7c7a146f3807a 0xa0c17b894386ca 0x110c235846d0de6) (w 0x4343b88617163a 0xa0e02b803d01b6 0xb743d98c4705e1 0x320c4a182f70d8e)) (q (w 0x134c278828303ca 0x1d343c587550ee2 0xf406d8057021a 0x134c28489bd017a) (w 0xa8427842839352 0x311a178c03d09a6 0x1d3c05c8f4118e2 0xe8a05cc03d0eaa)))) (q (q (q (w 0x2e430bc2c306d2 0x25fc3b8800f0f36 0x142402b80db007a 0xbc479189a909a6) (w 0x15c4de80db017a 0xa0c4d484d30a12 0x142401789728173 0xf426989a909e2)) (q (w 0xbc616e8c468507 0x1bce4b8858510dd 0xbdc7a681dd1e9d 0x311c22682dd0772) (w 0x51c1cc87590eaa 0xedc07e810d0366 0x16bc2da810b0de6 0xee41f783e88f67))) (q (q (w 0x29e41a689f887d3 0x3d3c0ea828b17e2 0x250e03086f71756 0x16bc3d983e90a19) (w 0x42c37980fd09a6 0x1a7c30d8f4a8f67 0x183435e85eb0d1a 0x108415e81dd094a)) (q (w 0x15402682330462 0x1bdc01e85070ee2 0xbcc78e45078cf6 0x15743a686cf0f16) (w 0x14341f48ecd07de 0x250c7a687b30a0e 0xf42698bab06ba 0x1bdc07e810d0b32)))))) (q (q (q (q (q (w 0x3d2408586f3076e 0x261a179c10b0e6a 0x2eb41f383e91e4e 0x250c44285070a1a) (w 0x166401e84d30e6a 0x16942cd888d076e 0x42c26984f105e6 0x12179c0fd021a)) (q (w 0xfa4226850d028e 0x141e07e84d30772 0x141a3d9c54d1b51 0x13c4283c5b50b5e) (w 0x7043d98947112e 0x26542cc84d30e7a 0x25da4b9c10b10ea 0x25ce42889731646))) (q (q (w 0x2e44de803d05e6 0x38ec4bc42f3817a 0x268443b858512ff 0x14144de810b05e6) (w 0x14463a42f38172 0x140a3850d13f3 0x134c2da85af089a 0x79401e83c31de2)) (q (w 0x320c26984f10216 0x3cfc63f4c7583ca 0x13c41e18ed50e9e 0x794641859909a6) (w 0x43401e8c750b4a 0x1341184c7581fa 0x26f463a89729d5b 0x25ce05e803d0172)))) (q (q (q (w 0x27e428680551d59 0x16842cd8cbd13f3 0x268443b858512f2 0x42c08680fd12e6) (w 0xbcc0f28c83137a 0x2e405e803d09a6 0xbd442684b085e7 0xfa403989f90842)) (q (w 0x1ea43dd80050fae 0x434269844d0f56 0x19d41ce43e981fa 0x21363d98f4c8faf) (w 0x70442a49738e86 0xee4418888b12e6 0x13c4085803d07d2 0x13cc2db85991122))) (q (q (w 0x2e42d185ad0b66 0x2e7426980bd05e6 0xbcc05c870f0a0a 0x43407e8cbc87d3) (w 0x7944de8c8313f2 0xbcc2d685b307d2 0x2e405e803d09a6 0x7640eb831e85e7)) (q (w 0x77c1b582fc87d3 0x25ce16f875886d7 0x31d62f886971dc1 0x12242da81490a19) (w 0x14007844d0ee6 0x3f4086803d09a6 0x2eb420b8e16801f 0x16dc44841498a1a))))) (q (q (q (q (w 0x32f663489988ee7 0x385e39a874312f1 0x155a756c74311f5 0x1d0c4454557858e) (w 0xf243de87869d9b 0x13402a842103e2 0x424484830a1a 0x7c402a850c8793)) (q (w 0x1eec3c383ef00e6 0xf2600083c90f56 0xfbe0a681510fe1 0x2f0c57b81d517ae) (w 0x26846e482e31512 0x18448388511306 0x16042df87669dc3 0x23ec48487370ae2))) (q (q (w 0xf2475c476780c2 0x32f2778c5af0b6a 0x52265ec061118e 0x52606d87870f22) (w 0x3bc460083c90f76 0x30062d785b5005e 0x302c63489431159 0x1ada605c73500c2)) (q (w 0x132478c8c4f0932 0x15c433d87430ca2 0x214c4c289791292 0x300423183b91816) (w 0x166401e84d3197a 0x1d9c1db80f31dc2 0x134c0798ee109e2 0x1a742308c689803)))) (q (q (q (w 0x1432605c06114f2 0xf426987710542 0x160460542a1805e 0x3b8443f87351116) (w 0x15c44454c0b81e6 0x3cc77088991816 0xa82600c5991802 0xee41e487ab0292)) (q (w 0x52601e84d3005e 0x3004150c5b710fd 0xf40a487ba8793 0x7744fc4c0b805e) (w 0x3741708a891dc3 0x9744258edf0656 0x181a778c0f3007a 0x184c11a4f198da2))) (q (q (w 0x155c286808507f2 0x1d543b8875d0f82 0x7744fc87490e9a 0xcac42a830b01f6) (w 0x16cc2db80f3007a 0x2162698ef105c6 0x181c35086d11b45 0x19ec32884c90d6e)) (q (w 0x20d4423883f1cde 0xedc2c28571010a 0x3bc460584630292 0x16b42d984d3005e) (w 0x16dc44580610b6e 0x13c2042c5b71d9a 0x3004042814989a6 0x30042db88970792))))))) (q (q (q (q (q (q (w 0x26f417980b9017a 0x3bc41c78c0a810b 0x166c2d085a509a6 0x2c4c26984f1005e) (w 0x2e405e89bd010a 0x18ec303408585e6 0x155e34482048793 0xf22309c0fb10a9)) (q (w 0x23fc4e383c98be2 0x184138475d91fa 0x206e030881a84e3 0xdba1b9c06106e5) (w 0x184556436f80c2 0x28660308a18955b 0x2a02512c0611449 0x1845ef4a8180c2))) (q (q (w 0x2f5e0308bd697bf 0x5a505c0611415 0x18400e401780c2 0x860308020803b) (w 0x3372600c06118d1 0x1843924c0b80c2 0x31a60308d168e4b 0x1ec266ec0611a29)) (q (w 0x1846cc47b180c2 0x231603088c49a2b 0x39c268bc0611ce5 0x18428c4d9980c2) (w 0x368e0308eda8a33 0x1132030c0611541 0xbc01e8759071e 0xf406d87709543)))) (q (q (q (w 0x6960d281b49ce3 0xe8a0dac0171011 0x89c0424e738586 0x143414c8954810b) (w 0x2ec79f8147034a 0x375c4fb87c30e9e 0x17b445340bb8f9e 0x4013802d03ce)) (q (w 0x2f146d141a5821e 0x1dac3c681a4914f 0x17b463186ce834b 0x143406e87eb1dc6) (w 0xf43d58e711542 0x1bd41b08e668fd7 0x1e5c1a48c708deb 0x43c2fb86f50d9e))) (q (q (w 0x1dac3f5800713f2 0xf141e18ed50f56 0x134c2798abb09e2 0x21421e803d05e6) (w 0x166c2d185a10b4a 0x1fc2087c2270172 0x21d406c81c11732 0x15344838dc9034a)) (q (w 0xf9c42f41a590a2 0x3cfc0a3898d0a1a 0x358c0d280fb0eb2 0xb8c2a687cf089a) (w 0x37244a385b50b5e 0x241c428889712ee 0x10f401e82f30172 0x13cc0798abb021e))))) (q (q (q (q (w 0x13c41e183c5076e 0x69604284d3044e 0xc2418581d517bd 0x226439b82e30656) (w 0x214a1a4c88b1062 0x2a022fbc8351802 0xc2437acda3178a 0xb8c19586f715ee)) (q (w 0x34523b5c8b912f2 0xcac57b830b03aa 0x2e42cc873705c6 0x89c26984f301e6) (w 0xc2c770874e8f2f 0x1ff4171832b01f6 0x1f3c2fb876b0f2e 0xf41a485b50b5e))) (q (q (w 0x43c05c8599087a 0xf0c1e284f301e6 0x214269822709e2 0xd8405d4349834a) (w 0xb1c07d839906d2 0x7140e0881710ba 0x307c1c084c90bd2 0x1cdc2da85af0a9a)) (q (w 0x20e4484887f11ea 0xbcc0d2834911f6 0x2e42cc843d007a 0xf1455d84f3021e) (w 0x134c11384f10786 0x16dc41840bb810a 0x89c21e80b90176 0x27e4309874e821f)))) (q (q (q (w 0x266c195830b03ba 0x1f3c2db83c505c6 0x16b427883c30b66 0x2ec3878b9d007a) (w 0x21426984f301e6 0x1414113843d0172 0x2ec2db887f021e 0x21611382f30172)) (q (w 0x5c05dc0210fe1 0x43e25e84b31b32 0x5c010801d1005 0x2e42cc8cbc834b) (w 0x265411382f31202 0x2e40428773010a 0x2f441b4085844e 0x277422640b9810a))) (q (q (w 0x13c462e80f90786 0xbce2698d4109e6 0x32c21a4c20d19c9 0x214a1ccc21b0c8e) (w 0x12f6484843d94ba 0x17de053865f1c69 0x29c5fb8b3f0319 0x1ac0b146138a9a)) (q (w 0x8400e81b482c7 0x1dce33f8608836b 0xc2a3cbc65303ee 0x1f823f5c1d903aa) (w 0x396a3fec0170042 0xca405c495597be 0x318e3b68df69543 0x1432672c0af008d)))))) (q (q (q (q (q (w 0x5a46ccc75900a2 0x399e26980f904d6 0x1132550c32b1541 0x31742ed8e6708ca) (w 0x26f426984f1005e 0x50c6cc8ab09ccf 0x20726ccc4d301f2 0x7405d481d8142)) (q (w 0x153474740bb802e 0x3b3613a83a29d1f 0x3b561af83650f39 0x36666eb8d990899) (w 0x23ea6ebc73d1a29 0x366276dc8450212 0xf0c44b85b50b5e 0x134c27984f11a82))) (q (q (w 0x375a2d7c92f1646 0x7e4023830f0522 0x6340a687f1002a 0x29c2a682e31ac6) (w 0x366607989bc8523 0x23b41db8a610522 0x2632148caa1010a 0x2fda6ebc20d17b2)) (q (w 0x13c25fbc54d014e 0x17d42d788510522 0x25dc4d0859909a6 0x366422242919646) (w 0x21447682911306 0x225c28389468523 0x3a6c43a81c113aa 0x3cc084810b10a2)))) (q (q (q (w 0xa4448384f309e2 0x2c8c476892f12ee 0x2a02148c08509a6 0x166c73345af8d3e) (w 0x2eb44a44b238b42 0x396c57b86f49ccf 0x20d437b89bd01e6 0x2a8417180b910a6)) (q (w 0x75439b8d148deb 0xc2c57b886910ee 0x13cc07981031442 0xb8c55086f51646) (w 0x1bd6148859909a6 0x229a2fbc54d0bed 0x2a0471d88a78dee 0x3cc1848af70fd6))) (q (q (w 0xb8c2cc8505137a 0x2dfc68a4e9b9542 0x227447788e10e6e 0x2a84171808509a6) (w 0x1fac39b895496ff 0x2dfc5508d990ed6 0x300c4f28e148ed7 0x11144c284f11576)) (q (w 0x27961718aa109a6 0x243b58a411b32 0x166437a8e9b16fe 0x1cd44a146f58522) (w 0x20bc08588388ed7 0x4244234943957a 0xf0c4464b7f91fa 0x3a6e51488549c2b))))) (q (q (q (q (w 0xee4446876b1109 0x35d2770c3b70786 0xfd453c850d0d1a 0x3b840078c7f0e6a) (w 0x166c2d2859910fe 0x2c8c26984f1137a 0x21540df880e801f 0x250c2c28eda9647)) (q (w 0x197c6cf4c7f937a 0x216c30988629aeb 0x93a309c1c1142a 0xb4c4b7896d1e5e) (w 0x1a5c053876b0cbe 0x22e449d832f144a 0x3a6c283861311c2 0x307c0ae803d09a6))) (q (q (w 0x166439a8a790d1a 0x184e1db810b01e6 0x1a742c685791d69 0x141c4264ee190d2) (w 0x42c3098ee11cc6 0x29e43b384f309e2 0xf404284d30e6a 0x1bd40078c7f02ba)) (q (w 0x2262007c5990522 0x7044ea89490a0e 0x42c43b8e3b12f2 0xcbc27984f101e6) (w 0x23bc49984bd1212 0x134c28286f5001e 0x229c540400f810a 0xb8c72d87eb15ee)))) (q (q (q (w 0x12f6767888a8523 0xdbc283ca251a71 0xc8a309ce5b06ea 0x281a37ac1d71252) (w 0x1d9e1c98a2506de 0x225a426c219151d 0x15340c649d59d9e 0x2c4c47d4a07814e)) (q (w 0xf9c70d8bfc951f 0x28260a88a089627 0x31fe08a8121100d 0x34e616682d304e1) (w 0x3b42771c1431b75 0x3c2eb4ef183f6 0x19c603586709e3b 0x1ca27a1c10d1ce1))) (q (q (w 0x104424b8f4b8932 0x2c7c24e85ce9e9b 0x289403045cf983e 0x3d4634689ca80c3) (w 0x1c3436082af1501 0x3d4e34084bf1d6e 0x8a332c7670cc9 0x1d9e00b8021003a)) (q (w 0x21525accb591089 0x4ec14181430cca 0x2e44de80f31352 0x40c4aa88508507) (w 0x26f407980b90506 0xe7e60c839e8ccb 0x1994081873710a1 0x4ec5ac8a3f0506)))))))) (q (q (q (q (q (q (q (w 0x3c7400789a9137a 0x19965ac89a88507 0x255644b814310a1 0xa0c41c87df1351) (w 0x1f7c41c4283801e 0x3c14189a91542 0x1f7e171884c8507 0x28fc1718af717ad)) (q (w 0x36640428a130276 0x2d6600782831352 0x14227aac3b70bed 0x1a2430685f117fa) (w 0x13c41db8ad503ee 0x241c04288d509a6 0x21446a88a100c2 0x2ff46cc8a0697fb))) (q (q (w 0x235450989a90276 0xa0c5ac88fb010a 0x1fc2141c00f1e3a 0xaf41234b598432) (w 0x3c74007866497fb 0x24ec32f8d328ccb 0x25b42bc8abb1d6a 0x1cd45d582d30b1a)) (q (w 0x134c085886906f6 0x4ec45c80610dee 0x13cc04288e1065e 0x19944d484d312ee) (w 0x199600782831e3a 0x2142699c05b048d 0xbbc08489430b0a 0x134c27982830cca)))) (q (q (q (w 0x3d5e1758e529e3b 0xe8c1ce82c51e81 0x7042a68a469eb3 0x205642d88db102a) (w 0x291e0e081c51019 0x3d6e476858510b5 0x218c1f6839910d9 0xf9c0e08a15140e)) (q (w 0x32e476a8f588733 0x21b27acc82b142b 0x8c1f682eb1ca6 0x2847ac858510c6) (w 0xcbc45981870136 0x39c47ad83991d1e 0x42c079813b010a 0x15c086874f0eaa))) (q (q (w 0xe660ae803d01fa 0x191c34b82d30d71 0x134c1cc85089d1f 0x199478e800f1352) (w 0x743fe42838506 0x134c14184f28733 0x40c51088768507 0x50c44c466581e6)) (q (w 0xa0c00788531352 0x3c761718e528ffb 0x3cc00785d713c9 0x21447780091482) (w 0x27964de82830ffa 0x1fea7acc13b1351 0xfb404d898f1eae 0x7044a488b3030e))))) (q (q (q (q (w 0x175c1978979140e 0x23bc079810b10ee 0x26a409d87fd010a 0xa0c4f289090a12) (w 0x2482007c00f09a6 0x1934141ce530db2 0x3e00789bc8ffb 0x24823edc1dd0fb5)) (q (w 0x93a459c8030c9a 0xefc76e49e59a72 0x3d6e570887c9dbb 0x284c171830906ba) (w 0x3c04280b91b32 0x3e408387589ebb 0xed445987e89ebf 0x2634510886c9167))) (q (q (w 0x28844354f619e3a 0x288442a4f639306 0x16dc41888970206 0x3d964de8aa1001e) (w 0x3d3a7b3c4451119 0x11341e1884703f6 0xbc76e8759107e 0x36647b24f69876e)) (q (w 0x3d9e1de8f669ecb 0x22cc0a68f1d111d 0x12419a83e707ea 0x222c50388849167) (w 0x20ec459850d0276 0x33c45ce48b3866a 0x3c2db870f0a0a 0x16dc7b34b9d9eca)))) (q (q (q (w 0x134c00784f11eba 0x1d6470a844c99e3 0xf426984451166 0x2e7407d8cf102ba) (w 0x168c26984f1005e 0x3c2d985ad0b6e 0x220a07dcf5d1eca 0x2214503814d02a2)) (q (w 0x3d9c19a883b1116 0x168c26980fb09ea 0x3d747b2800f0b6e 0x2a04155824681f7) (w 0x23c50482191167 0x223444181fb1de2 0x45c19a889710f6 0x3cc27a83bd024e))) (q (q (w 0x17dc4424b9d89a6 0x13d41db8b9d1116 0x168c26980fb01e6 0x3d947ae800f0b6e) (w 0x24f4503896c81f7 0x1dc41df84f0973b 0x36c28480570752 0x3ec0ae84d31352)) (q (w 0x1bbc76e84f099e3 0x15c1d48cf11672 0x3b2c4d480db0a12 0x26f407d800f09a6) (w 0xea4791877099e3 0x574269850900ae 0x2e7270ac9a901b6 0x21c25cec335088a)))))) (q (q (q (q (q (w 0x2e342268759005e 0x1bbc38e848b173a 0x385459c838b0d86 0x15c1d4813b1eba) (w 0x36c67884d30a12 0x175c00780fb1352 0x21c66cc89bd01f6 0x2e764248aa11e39)) (q (w 0xfcc2f68e8d05e5 0x134c2228f611ec6 0x15c09d8e710206 0xfcc7b442f381e6) (w 0x2ce44288b9d0dde 0x2e761d4800f0f5e 0x2e740178aa105e5 0x134c284813b00ae))) (q (q (w 0xb8400789a901b6 0x325c7ae80db005e 0x134c28480570752 0x524438800f1352) (w 0x3a07dc9bd01f6 0x21fa150c0fb0542 0x21c641c82f38f5e 0x23ea589cb1315a9)) (q (w 0x3cc5038b9d8bae 0x26a409d808511aa 0x14245898a13137a 0x3ec04288d509a6) (w 0x3c43882a10292 0xba44f240fb81f6 0x86c3fe8e530856 0x42c73141498cbe)))) (q (q (q (w 0x3c2db80fb137a 0x3c2db85a31116 0xa0e32382828543 0x1ff2438c67b1e31) (w 0xa3c13847fd943a 0x1b1c0d7856093cb 0x3b2c78b8edd1e22 0x1407e84f10772)) (q (w 0x134c279850900ae 0x61c50a881c835f 0x1d540d788630382 0x142402b8f430e9e) (w 0x3c4d4813b140e 0xcbc52e803d0542 0x43408580fd01e6 0x207607d84d309e6))) (q (q (w 0x28763a787551429 0x6fc51480571046 0x4342a988690a12 0x4ec07980fd0216) (w 0x13b44d489bd0bae 0x297401e86df0a0a 0xcbc40e84d301f6 0x196421a45538542)) (q (w 0xf0c26580a516fe 0xe2c50a8f111016 0xf9c1db803d05de 0x2942eb8844814b) (w 0x1d3c3aa81af107e 0x142402b80051e86 0x26f407e810d09e2 0xf4150800f1352))))) (q (q (q (q (w 0x154c26980fb14ba 0x6bc50a8814800b 0x4347a1874f0eaa 0x13cc07980fd0216) (w 0x235c05e80fb001e 0x142402b813b0172 0x21400289a909a6 0x9f40f7400f8542)) (q (w 0x2e617d82f9014b 0x1400785d711c1 0x261a002c2a1010a 0xf9c1fa897d1c36) (w 0x261a007c50d1906 0x19a4106821b0c3a 0xef42fd40bd8cd6 0x33544c38e1b12fa))) (q (q (w 0x239c33586690cce 0xfe207dc085000a 0x1e3c3e282130c3a 0x1e6c06e89bc835f) (w 0x14341f380fb035e 0x1b3c05e83230276 0x96c224866d09a6 0x214473866b0cd2)) (q (w 0x144808aa105c6 0x7b409d800e835f 0x1e6c05e87850646 0x134c0d780070002) (w 0xb8c04288e704b2 0x1e00289011542 0x26a409d80bd0645 0x3e042800511ce)))) (q (q (q (w 0x22420d7cecf1121 0x42c37982598b4a 0xa860028007132a 0xb6c07d8b3f0645) (w 0x134c33686cf017a 0x1404288e70cd6 0x17dc0d7884a817b 0x9644b883b711ce)) (q (w 0x134c04282a109ea 0x3c00280bd1282 0x134c33686cf05b6 0x6ba007c0050cd6) (w 0x3c50d884b0212 0x160038085000a 0x232a003c2e3124d 0x3e0ea88a115ca))) (q (q (w 0x1ba2042cc990c69 0x223a05ec6610a96 0x4ec4428bbb16ce 0x225443f8bdd017a) (w 0x40c42740fb8e1e 0x16dc07d41af90e6 0x168c445800501e6 0x184c4cf40fb8b6e)) (q (w 0x2d9c4c7425985c6 0x4ec1c989491776 0xdbc10b8bc9063e 0xb8c12c8309017a) (w 0x35fc48240bd800a 0x195c39d42a1800a 0x2f4150890887f3 0x25fa05ec005001e))))))) (q (q (q (q (q (q (w 0xdbc10b831f0726 0x2f454782e30612 0x2f6002800f0a0a 0xc7c12382871449) (w 0xb8c602891c8543 0x262c1068bda8997 0x281c78e8323128a 0x144c081af0996)) (q (w 0x132e079844505c6 0x1cec36e80ed0ff5 0x86c11d83510be6 0x1c1bf8b0103a2) (w 0x2bdc18484451696 0x8ee57281f905c6 0x3564148866510a5 0x8ee07984cb0476))) (q (q (w 0x25d4265c5a51129 0x21dc08188528aa7 0x3cc5ee8a410bef 0x184c39c8d148c27) (w 0x154c5728af703f2 0x3cc00282e30476 0x3584482423b8b32 0x24245478943000a)) (q (w 0x3c07d80bd0476 0x247205ec00501e6 0x40c42a40098012 0x40c42240fb9062) (w 0x3d645ee423b90d2 0x1c3c05e80f30aa7 0x199674c8906817b 0x1405e873b920a)))) (q (q (q (w 0xc7c1c989a0817b 0x2884184836f042e 0x2bdc030478585c6 0x6bc48e8bd68f1f) (w 0xb8c57b883b133e 0x3b41d9479b81e6 0x86c3e2c5f30dba 0x2f5c51281d1063e)) (q (w 0x2bdc0fc8613116e 0x11143c2879b15ca 0x184e079800505c6 0x1cea3cdcf2b1b41) (w 0x1974374473b800a 0x2f4309873a902b 0x2f600280f3001e 0x26a2309c5a31eb1))) (q (q (w 0x34c46ce481d8286 0x26041718a07128a 0x2478e898b088a 0x16dc40e4927800a) (w 0x249c40ec84f112a 0x249e0028a6d12ea 0x2512459c3051165 0x17b46ce85ff1eaa)) (q (w 0x3bc4768898103ba 0x282410c899d1166 0x3c74496898b011e 0x232c0048127022e) (w 0x20740028a6d12ea 0xc1a40ec005124e 0xe4c512836f03e6 0x4b44968219063e))))) (q (q (q (q (w 0x232c17182590236 0x966002881d133e 0xb8c3c780050011 0x24b2004c0051196) (w 0x49c08b891d109a 0x2617180050012 0x1b7414885691a89 0x141427685f3133a)) (q (w 0xa46002844505c6 0x28940f981630541 0x4ec148821b063e 0x1e3c00288cb05c6) (w 0x396c00288cb05c6 0x2dac09b4163916e 0xa4628284ed01ca 0x144658a811339))) (q (q (w 0x1845e481f3060e 0x2442781630522 0x232c40e899f04b2 0x2617180bd000a) (w 0xdbc0fc83ef1791 0x266c6a5800f15ca 0x56a05ec2e30246 0x85c18f82ab1a66)) (q (w 0x225a0b1c2e306de 0x2409d8bb11d32 0x30241da8ad284b3 0x2f7408d812d072a) (w 0x2f2419181d70432 0xb8c38782591602 0x3c3c242918012 0xc140b14785800a)))) (q (q (q (w 0x1ad412741638236 0xedc330843516ee 0x17b46ce85ff1292 0x93c35786368d6b) (w 0x1ad44c7864b16ee 0x2e0402d8a25130a 0x7cc0ad81d10432 0x58c57e8ef103ba)) (q (w 0x24a408d82e30a0a 0x7cc5eb41638a0a 0x8641b787fb15fa 0x58c5e4832303ae) (w 0xa443c2811b025a 0x241718005017a 0x2d74215840c817b 0x1ba412786370e82))) (q (q (w 0x86c4f887c482c7 0x356405d4291842e 0x114422b8a6d1d6a 0xdbe093811708ba) (w 0x25dc35ac745199d 0x2f2c36e474194da 0x4dc0f985f301d2 0x2a0457a8afd1de2)) (q (w 0x8645ee836f0e82 0x3c745e4832303ae 0xb8c276870f04b2 0x1b7212cc0bd0012) (w 0x54445b83b50766 0xdbe1718a41029a 0x2524382866116a5 0x263c2f98d9d0dba)))))) (q (q (q (q (q (w 0x2dda382c98505c6 0x3b4382864b02c6 0x2a0450c87fb178a 0xc7c003834d144a) (w 0xc24222850509da 0xdbc0ee82e315ee 0x11141488ae503f2 0x2b940fc82e30612)) (q (w 0x263c6ce8948800f 0x2614127864b0cc2 0x16c1a68a251432 0x77400381d10432) (w 0x1114572830915ee 0x1e1718005001e 0x49c0b682a10ff5 0x56c18280e505c6))) (q (q (w 0x7cc512416381ca 0x58c57a8afd0ff6 0x58e07282e3063e 0x2a043f8812716d5) (w 0x1c0b1821701ca 0x141400480bd04b2 0xecc68987f082c7 0x58c57a87fb076a)) (q (w 0x96400380e505c6 0x4da0b1c009017a 0x5b6072801102a2 0x4dc1bf816f1c85) (w 0x5413688d319e6 0x3940b6816304c6 0x2f400484ed000e 0x2a045a5400784b2)))) (q (q (q (w 0x10bc2aa41638612 0xfe430786e904a2 0x50c5d642638cae 0x21444c68897128e) (w 0x1b743908b530cc2 0x3a45b482630be6 0x134c28284ed022e 0x2d64191426385c6)) (q (w 0xa1c14982630a2e 0xc141a68a8104e2 0xc8c0eb81631e3a 0x98e1718b011792) (w 0x1841388b610ff5 0x2bf477881f30be6 0x8640b1826315ea 0x2c045e4832303ae))) (q (q (w 0x2f412c80071e3a 0x1e39d82e30012 0x524004ce13049d 0xae424c827105a6) (w 0x192c4db89210dd2 0xc8c17486d9064a 0x58e32586e4817b 0x1c19883291209)) (q (w 0x1a6c3194007800a 0x98e6b8889484b3 0xa4633d86530c11 0x1baa150c47707bd) (w 0x1fc2182c65d0e8a 0x3cb21b7c09b011e 0x10c5c343f989a6 0x9c2217c60b0c12))))) (q (q (q (q (w 0xc2418782e503e6 0x145e6b88896888b 0x1a6e2b985830041 0x2252382c0050995) (w 0xf3c30747218286 0x1724488473b8cfa 0x163a3c2c5c30e83 0x13ca3c7c47d0ac6)) (q (w 0x16040da47c5957a 0x34e4004481d8ae2 0xa0c17489b70932 0x2672004c21b1ca6) (w 0x123c2084283800a 0xa0a426c4370876 0x86c05e48b38e8a 0x7f41eb860e817b))) (q (q (w 0x388c19049278cb2 0x25fe0188c1a9253 0xec24d4cae1112d 0x37644a34a079702) (w 0x26342d184d31346 0x14144d08613017a 0xcec46788b312ee 0x184e14187390506)) (q (w 0x2144003810913a9 0x195c37446138c26 0x28563a78f409167 0x333a390c7211349) (w 0x2dda309c2830c26 0xcc40b146578cae 0x7540eb824882c7 0x2484215824e9437)))) (q (q (q (w 0x268c4c5442b8436 0xb4416582709453 0xb0616083a08597 0x1c085858510e5) (w 0x1e00289750c26 0x29062b885811221 0x26f2547caa710e5 0x16145474007800e)) (q (w 0x14550c4d3151f 0x1c140034aa792ea 0x1c142eb80068e0b 0x1c1651285ce800f) (w 0xa417e4af58af2 0x2f619880bc95fb 0x21da589c2e90729 0x15443714b3f8216))) (q (q (w 0x193c4bd4b598c92 0x7942fe4b5d8c86 0x355a5bbc5ed16c3 0x307a5c3c01f03b2) (w 0x2eee37b872b093a 0x2d42602cadf11f9 0xe9c76e4c1b8c92 0xdae1b588c89933)) (q (w 0x18da32ac65516a1 0x154446d48c98d32 0xa2c1024b51906e 0x335634c86be999f) (w 0x24b2678c5631221 0x155c3054d158446 0x80c30545578c0e 0x1e3c4f34d3187ae))))))))) (q (q (q (q (q (q (q (q (w 0x1be423986c08f1f 0x1ac21946f98cf6 0x265e26489969a67 0x8400b801d0fd1) (w 0x23261fe88c89a8b 0x33526a5c6831d1d 0x1a043604cd5896a 0x2a3c4ba4d57897e)) (q (w 0x134c4e886e3120a 0x1a641fe8ca2951f 0x163433b85791222 0x2a3e5368a8e87fb) (w 0x33bc34b86831a2d 0x2d6441a88531947 0xff43a0858e9aff 0x1a5c4f385631d6e))) (q (q (w 0x267c0f286f71b8a 0x13b45478d7f120a 0x29b476d84bc87fb 0x1d060ae8c1b097b) (w 0x1c863a087211209 0x1d0634b8699189d 0x228448486971a2d 0x35fe3418441151f)) (q (w 0x35fc6778a5d1211 0x29744824d7f89a6 0x134c1fe87211afe 0x1c8622088f487fb) (w 0x1b943908333107d 0xff61fe8721928a 0x35fe32186451289 0x25b45368ca31309)))) (q (q (q (w 0xff44c088bd1836 0x42417e43fd9afe 0x2a3e5478ca383ca 0x134c547837b0f89) (w 0x306c5ac84bd06ba 0xc542138ef2897b 0x1a5c2f78d1714be 0x2a3e5368852884f)) (q (w 0x12f44e88835084e 0x35fc5ac86e50dc6 0x1a0c14386b8884f 0x232c34b8d17097b) (w 0x367657088949b33 0x109c6cc8dd9933e 0x2232213c35d1afe 0x36665bf88471d9e))) (q (q (w 0xff4213898116b2 0x267a1fecd7f0e42 0x1c8639a842794da 0x1cfc5acc74312ea) (w 0x384e6238a729aff 0x39f41af81470eaa 0x385607e810d15c2 0x35fc1fe4e1b912a)) (q (w 0x35fe34c8dc287fb 0x13aa21ec4d30879 0xc4451286dd003e 0x1cfc37b85790b9e) (w 0x1b726e1ccef0d06 0x158c2b28de30622 0x1bdc6e18d0b0b1e 0x13b43728333087a))))) (q (q (q (q (w 0x174c39f85f30a0a 0x33bc33b8b76887b 0x196c49e893f1292 0x25242a5897896ef) (w 0x1b8c52e89d09cc7 0xff45bb843d09a6 0x158c6f1443d8e7e 0x1a0c6e18a250b1e)) (q (w 0x29c46778d0b0a96 0x23d4484865b144e 0x1414276843d1142 0x27421fec3fd0be6) (w 0x1cfc3718a6d0882 0x26f470a8884887b 0x20fa220c90b1282 0x110449d8d5914ba))) (q (q (w 0xff4269843d0cb6 0x152c53688fa887b 0x23d432d873f0dc6 0x2bd21fec3fd087a) (w 0x250c429883506f6 0x134c28284f30212 0x110634f8d16887b 0x1b9419985d30879)) (q (w 0xdec220443d8e7e 0x42c522444186e6 0x24f44a4844110c6 0x1cfc21e865b115a) (w 0x34b44b6443d86ba 0x398c4e88109148a 0x328c49e49d18e7e 0x1b8c199865b107e)))) (q (q (q (w 0x1cfc21e89d10dce 0x20c221ec3fd06ba 0x2b8439f86e50666 0x22124e8c35d1946) (w 0xd7457089d10cb6 0xccc5bf84f293a3 0x274449e865b0dca 0xff421e873f09a6)) (q (w 0x134c22087c4887b 0x29b448447c59142 0x152c47d87c513a3 0x1cfc37286e3149a) (w 0xff421e88f50cb6 0x1a74678872c87fb 0x1a0c3408d17144a 0x1cd437b88cb13ce))) (q (q (w 0x1f163548d16887b 0xbf2522c3fd0879 0xd7422088730216 0x26040f288cb148a) (w 0x267c39a83fd120a 0xb7c17d4a4587fa 0x264470d89bc94bb 0x24145228aa71256)) (q (w 0xa1436043fd87fa 0x3bd4304842d1323 0xdca216c64f0c0e 0x1b4435b8bab0d42) (w 0x20d475d842d096a 0x26f40848943107e 0x1b8c6c6867b0666 0x29161fe864f0e7e)))))) (q (q (q (q (q (w 0x1f2c55e844113a1 0x10b447d86d11756 0x228447a88390caa 0x193c3718a4513e6) (w 0x27ce1fe867b0e7e 0x332c77a89910c11 0x19ec38685790da2 0xa1430449918ca2)) (q (w 0x11046ec4a459dea 0x42c439899106ba 0x251448288cb137a 0x27cc5ac83fd13e6) (w 0x1b8c3f28b5087fb 0x235446d865b0e7e 0x15521fec3fd11d6 0x1f9637286e30666))) (q (q (w 0x263a3e2c6830f89 0x361a4c8c9851e26 0x1f1472688c10b32 0x1f943218cef0d52) (w 0x1414209873f0ba6 0x2b7c43549f389da 0x11042bc8b86954f 0x264437b89f3154e)) (q (w 0x190c2f989bd0216 0x104c39f85d30fca 0x2d724c8c4ed0a0a 0x168c2698f2d1346) (w 0x261c70a888e93e7 0x134c4d18109007a 0x26444f985a30c86 0x104c39f85d30fca)))) (q (q (q (w 0x13e24c8c4ed0a0a 0x264460249f3841a 0x32b4138499187fa 0x25b46ac8d98954f) (w 0x26464c883fd15be 0x2eac3688c070c0d 0x2af6327867b0e7e 0x161457ac94309e5)) (q (w 0x134c28287e50666 0x13b439f864f0dca 0xff44c8841316a3 0x2d661de8dac9323) (w 0x264456f8b5111c5 0x1be24c8c3fd0826 0x291414580451bde 0x17c477a86070c12))) (q (q (w 0x268a145c67b0c76 0x262c4ba84d30996 0x104c56f89810516 0x1c841fe899109da) (w 0x2414550899112ea 0x18ec6c0428b9322 0x132e19986e687fb 0x2212373c4a90bb1)) (q (w 0x15c73846f995c2 0x1cc10882328e43 0x264659c888a9303 0xd6c077856d09d5) (w 0x2dba077c2e9153a 0x172c6ee456d8a66 0x2a862988b3a953b 0x282256fc2e31db1))))) (q (q (q (q (w 0xca478e4a09865e 0x1cee328873a9677 0x16fa464c6451191 0x1d0c74945bf8e6e) (w 0x265e3a1899696a3 0x304a5aec6451afd 0x9ec6494b6f8756 0x2dfe26c8e7e96ef)) (q (w 0x1dc258ec3a71639 0xea47454771807a 0x1bd60ec86f4970f 0x1102222ccf30889) (w 0x1ac43e244418e6a 0x1eee1d387ba8d63 0x10aa3e2c261114d 0x265c468442b8c9a))) (q (q (w 0x263238008914f 0x1f12468c37913fd 0x196c58347c584ce 0x1bd2602c32d13ff) (w 0x3e0078a3f02de 0x2f7c512868919dd 0x2f1c6c7800f19ba 0xcb417787331c86)) (q (w 0x35c443e400f85c6 0x1bae2a886ea8deb 0x18c2603c32d1ad1 0x1a8435f4c13891e) (w 0x1fc0b54c93896a 0x332e36a83269947 0x20a2678c65113bd 0x20a60e2835d1c1a)))) (q (q (q (w 0xc8c60881171a29 0x262c7628a8117ba 0x232c28589a30276 0x2f2a685c32b05c6) (w 0xb8c5d583070402 0x181c10182a09a2b 0x19ec31d85f107fa 0x10f42d78d169a5b)) (q (w 0x10f665d87351196 0xc1c4f38c2113c9 0x16be1958bc717be 0x23ac6088829171d) (w 0x16ba414c32b05c6 0x301414545af85c6 0xa2c2aa8c0693cb 0x2796276850513ca))) (q (q (w 0x3cc2828e3b0aa5 0x2ec444545538666 0x2f7409d855312f2 0xccc4de80f30516) (w 0x109c4ba455393ca 0x40c42c44278aa6 0x1fac2d74553906a 0x361419c873301e6)) (q (w 0xa2c4de89e50672 0x10f414549e5884e 0x1cba213c9e5084e 0x1ae42c782ab0ac6) (w 0x228c33d86511ea6 0x1bdc5d58a810d3e 0x2540c446b98e6a 0x3c31e8b5293cb))))))) (q (q (q (q (q (q (w 0x2dac103400f8e66 0xb8c5728bdd15ee 0x26f40798505065a 0x2bcc41f4bb18516) (w 0x2f1e00b820695e7 0x301641b810310b5 0x2ec62138d591761 0x2ec65d88e870515)) (q (w 0x16146ac855319b9 0x14141458bb1001e 0x23d2007c427137a 0x109a5d8c8630216) (w 0x16bc1454c078b0a 0x26f460381af1196 0x16dc68545af801e 0x174c26989cf112a))) (q (q (w 0x301c0d7828b084e 0x3c2d7899f137a 0x2bdc4148206939f 0xe2c19582e30616) (w 0xa2c21380f3112a 0x267c4de8c07035e 0x1d0c4e7800f0b5e 0x16140d745af884e)) (q (w 0x6be0078427137a 0x1a7435e82ab0e5d 0x290454085c9096e 0x20a633d88cb13ce) (w 0xcac1578a811a29 0x226c26486b7123a 0x232c4a28651132e 0x34b4514491d8cf6)))) (q (q (q (w 0x267c2db891d0826 0x109c26984ed1052 0x3c44a81af0b5e 0x3e21387430516) (w 0x3a0d7c73f1bcd 0x2a04222428b9d32 0xa2c003800e884f 0x32ec51285ee800f)) (q (w 0x1a0c25e870c801f 0x1cd42f78697144a 0x1a7c35b428b8dee 0x1ae45d584c91502) (w 0x12f633d86f70e6a 0xc82003c005000d 0x352c51245af8db2 0x303235cc7350bde))) (q (q (w 0x1c7235cc6b903b6 0x1b6434683270702 0xf9c09d86350c6e 0x20a62d18a670a16) (w 0x234a48ecd7110a9 0x26f60eb81db187a 0x7401080170769 0x28a62a286e2939f)) (q (w 0x29061ce8f1502c9 0x2dda533c3671b39 0x10642ec4c0786be 0x308604188d4981b) (w 0x59261ec7431b81 0x7ac4544cdd827e 0x218a685c1e905fa 0x13c10a4d158b16))))) (q (q (q (q (w 0x1cfc33d842c842b 0xe62216c5f1035e 0x2262696c5750b0e 0x15d42c3874114f2) (w 0x29b42eb8599110e 0x1c4434741800e 0xe8c11682fc9a97 0x1d0676787409aff)) (q (w 0x6c42c858b0fd9 0x352a42cc01f002a 0xd7c6234d4b9d9e 0x19d439a88989b03) (w 0x35fc76a82bf0742 0x21fc4488f0d0eaa 0x59403b813f1102 0x3b3c3a0892502d6))) (q (q (w 0x1d061c08b28827f 0x21f2492c39d05f2 0x371209fcecf027e 0x20ba594c6f7162e) (w 0x1cd45944d858b16 0x4fe09f8a8f1653 0x162c43483671afd 0x50c00388870afa)) (q (w 0x2a3e0a1887d02d6 0x2a3a6bfc73512f1 0x5940a1887f027e 0x14342448b86951f) (w 0x143636682df1376 0x26ee2b885811a4d 0x2e1e2f8863f14a9 0x1c6c3c57d1081)))) (q (q (q (w 0x2a3c09f88451b1f 0x15d42c38910827f 0x36661558270951f 0x162c2ba85870ecd) (w 0x21a453688769b3b 0x1ae41b38dad8b16 0x27464e888fa9b87 0x290617c82db1481)) (q (w 0x1ae410d89d11b86 0x2ddc2fe49d19a96 0x29061b38a409a97 0x2c3a4e8c9d1027d) (w 0xe043468637136e 0x20a436289ab0e2e 0x161443248298b46 0x24826e1c57d161f))) (q (q (w 0x370a6ecc3b50762 0x1f2c10d80071482 0x1e723e5c9d1027e 0x214a4e8c36106d2) (w 0x1f2c6c74ddd8d72 0x86c32388289b1f 0x37be16e82f89053 0x363c42288291bb9)) (q (w 0xc7a09fc7cb027e 0x1a341c086390db2 0x143c06a89ab07ce 0x3b3417e47cb8a16) (w 0x19245424d8f86ca 0x36161b38d848c93 0x15f46eec7af1115 0x385679282349c1b)))))) (q (q (q (q (q (w 0x118400e8021075d 0x225270dc3dd07b2 0x221a731c0831562 0x1c7068e7d8f5e) (w 0x174c3878dac9c1b 0x39f4706813f0202 0xeac2844dad800e 0x122c65a43ab8752)) (q (w 0x32d628780d517fe 0x107a706c74d1df1 0x51468f4e7f88ca 0x347e6d682f2828b) (w 0x35428582a71355 0x28ec44540d5996a 0x32d62c588688a17 0x221a6d6ca3b110d))) (q (q (w 0xe146234e879566 0x21a2745c3a3073a 0x404746c58b0afa 0x16346934e8f827e) (w 0x37142df85c31d27 0x256c432894d0dee 0x347c0038e171d1e 0x2e92747c13f0202)) (q (w 0x35c444c4ba587ce 0x24762c5891c9d6f 0x3a3e747813f0202 0x5a41a2804b0535) (w 0x2dfc139839d0742 0x28940a181b9037a 0x37141c08599110e 0x256c37b87350bde)))) (q (q (q (w 0x3a3c48789531162 0x4140808d1f000e 0x6d20dcc13f01ee 0x15f447b41bd8b0e) (w 0x347e0dc80070537 0x21fc68f8d7111f5 0x15d40de41b98372 0x35439085089a3f)) (q (w 0x1c8601e85ad09b2 0xf43a487690221 0x44401682f68223 0x2c2406d81471b0a) (w 0x21045fc838b1476 0x20c42db8839000e 0xb60dc8853027e 0x44600381b91b0d))) (q (q (w 0x4444228b290059 0x2e6c284402d8372 0xcbc0a68f568223 0x51e09d850a827f) (w 0x6e64348bf91115 0x4464d581110e39 0x5243fe809d031d 0x3ae2004c32f0012)) (q (w 0xeec3908ecb13f2 0xbf436682df005e 0xf40f28ea310c2 0x27e43b8850c8293) (w 0xbf436682df005e 0x79475188610292 0x142e470897112da 0x18ec5228c130d75))))) (q (q (q (q (w 0x1a6428585f10cf6 0x21a475a836717f2 0x242c585750b0e 0x22e40ae86110a0a) (w 0x1f32285c02d028e 0x142462f848b0f3e 0x16dc539871d1356 0xd7c1b28e9b0716)) (q (w 0x2b84445472186ce 0x184428587210ed3 0x15f44bc8971005a 0x142c2be88fa8a17) (w 0x1c8609d8dac8a17 0x1dc600383671b85 0x27e40a48e710a19 0x1b3417e802f1672))) (q (q (w 0x3a8c0f288610d8e 0x1144cb83de8293 0xff43038a450b02 0x27244a785f10c76) (w 0x2446e87710292 0x57430885050e42 0x25344588953005a 0x1c285895b11ee)) (q (w 0x221c5fc88648013 0xb400481c10293 0x142c4a6895b11ee 0x38c46ea4009800e) (w 0x142e33d83d30ca2 0x143617e82df18ed 0x173a350c6a1189d 0x10f448245cf8aea)))) (q (q (q (w 0x1c862a484ca887b 0x1af23b8c5750e09 0x1f362488683050e 0x28a23fec69d1c99) (w 0x2acc4a44b098cb6 0x3622594c89910a6 0x1dc20d7c1af0cf6 0x1f3453c47719172)) (q (w 0x37123e6c69d1a2e 0x2e845ed4b9b8b86 0x1dea5d0c3ed0a1e 0x1dc645c87710f9a) (w 0x1dc2609c4b50871 0x15d475a89790a0a 0x161c75a4c5f8b0e 0x1e343fc4d878aea))) (q (q (w 0x278e4f18b5e9b13 0x30da6d6c0e50269 0x11841d94e318cee 0xeec7818c609ce3) (w 0x79450b8ea3186e 0xb5c1274e8f8bda 0x3b2e23583c69d73 0xbc62389f90ea9)) (q (w 0xbf436682dd05be 0x7946418ea310c2 0x15d45dd8c3a93f3 0x30ee47e8cbb144a) (w 0x1b3426c868f1d1d 0x3a3a766c9a319b2 0x16b62d6844d12e6 0x25ce1b389f917e9)))))))) (q (q (q (q (q (q (q (w 0x26124fcc58b10ed 0xafc1d04e8f94da 0x3b6671d85d69da3 0x21141ae812b15cd) (w 0x2b9e17187af15c2 0x222a727c0811c9d 0xe146384ae795ce 0x373c4b9891c98e3)) (q (w 0x32ec382491d8dea 0x15d46b8887f10f6 0x29b448e8eb70a0a 0xe0428285ce8e0b) (w 0x21aa48ec367073a 0x30ec382891d0b16 0x3a3c38288bd0b0e 0x1dc46c347058e0a))) (q (q (w 0x23ea3b8c7050a0a 0x191466a491d95ce 0x33561c48ed09877 0x162c43489731239) (w 0x25e44b688e1122e 0x313a382c7050ee2 0x1a7444c47718e5a 0x166425286bd0ee2)) (q (w 0x175c2ed82bd0702 0xd746b883a3073a 0x161c2ba867b0e0e 0x1c1c4f388988e0f) (w 0x1c145368d710cf6 0x361c45c87cc8e0f 0x1c1c382867b13ce 0x247616782708ee3)))) (q (q (q (w 0x1da24b9c6ed1321 0x1c1c3b8897906ba 0x1da44b98baa8ed3 0x1c14383877112f2) (w 0x151c051843a8e0b 0x1da667988a08e0f 0x21123b8c5471ba9 0x143443049739bba)) (q (w 0x9aa286c1e51d46 0x1dc612499180ee 0x2c1603b8b04984b 0x38ea747cc951331) (w 0x174c38285050e6a 0xbc417b4eb78bae 0x3b4615f89d085e3 0x226276dc335084d))) (q (q (w 0x388c51145cf8b9e 0x226439a85ce9447 0x374e2a38dd28b9f 0x3b763348cd9130d) (w 0x21fc43d812b1db5 0x1ea41518d2e9db7 0x336676e8cd917b6 0xd742ed8e6d0745)) (q (w 0x1bdc39a8d2f9756 0xb8c3e24e6d8cf6 0x89c509887f1db6 0x3b6e1c08e388f8b) (w 0x174c28285cf0abe 0x157e2eb85a50b46 0x16942cc8eb70f8a 0x14142eb8e3b0bae))))) (q (q (q (q (w 0x41407b87588b9f 0x19641e984348f8b 0xddc2838a809dbb 0x175a283c2e30652) (w 0x24222e7c5cf14d6 0x157c43f42f385e6 0xfa22afc5d70b4a 0xd74283839d0702)) (q (w 0x2b6c5054a6b8652 0x2a1c67980f303e6 0xca41718a6b1cb6 0x38ec2e78eb70abe) (w 0x34ba2afc5050bae 0x29022e7c6f70cf6 0x2bf40b54a418202 0x2bf61f68ac694d7))) (q (q (w 0x3b341e085b30b59 0x3cfc4b889171276 0x285c0f28c3708d6 0x14341b38cb48b5b) (w 0x30dc23585ad0826 0x1c0f28a171e7e 0x1b144d145ad8abe 0x222c2d9cb390b6e)) (q (w 0x1c1470b893b19e7 0x275c4224d2f8abe 0xbf407981010a16 0x7742c5886906ce) (w 0x34bc20983d31e9e 0x1c47d85ad12da 0x157c3828e1711c2 0x37e457b85968b5b)))) (q (q (q (w 0xb8c195812b1caa 0x1c144b98e168b2f 0x16b469785970abe 0x15f42af896f0e0a) (w 0x20c558888a8b2f 0x25ce51589d08b5b 0x34be21d805f0861 0x6e272dc77510a5)) (q (w 0x361a0dcc55f0b16 0xb3449d865f1926 0x22e419a812b084e 0x157c0dc88fb19e6) (w 0x37ea0dcc55f18be 0x29c0c68d870a02 0x33cc49d89d70cbe 0x385c0a3832f000e))) (q (q (w 0x165c422855f0372 0x4cc40241478abe 0x51e2be81468373 0x109e2af8e1718bd) (w 0x5a280c0f719b9 0x109a2cbc4b5097e 0x51c2be855f1bba 0x317e03c8cc0828f)) (q (w 0x25ba649c4db1b5d 0x51e0a3855f0afa 0x18c431980690819 0x33ce781825e9983) (w 0x1c162af8d7f0e09 0x157c382870f0011 0x1c142af8ae7028e 0xb6c04d86728013)))))) (q (q (q (q (q (w 0x282418f82bd100e 0x4fc71c838117ea 0x241b3832f0436 0x157c47d8147005a) (w 0x109a004c55f196a 0x15f4004855f15ce 0x51e1c4839a8013 0x3c02213ce3f0079)) (q (w 0x1d4c3d0455f8436 0x136428446738592 0x1e866f28c428e0b 0x2b9e43183670df1) (w 0x1482621c1551d11 0x26526bfc5c70a66 0x26526d7c63b1cda 0x171c4c3869716e2))) (q (q (w 0x162c4a94ddd9332 0x36ec084886f132a 0x3c4ca4dfb82ca 0x385e4cc8987118e) (w 0x25c46d78b6112f9 0x261c33586671bba 0x18da5b0c9631332 0x366a393ccfb0e4e)) (q (w 0x5944254cfb83ca 0x36be079813b02aa 0x212c3ee8b1b1785 0x4ec0aa815702b2) (w 0x1ae44ca4ddd85c6 0x261c4cc8b6111ce 0x1ae470b89008d73 0x2d860f28c828d73)))) (q (q (q (w 0x186a641ce5d0649 0xf9c70bc66b0cd2 0x3a262e385211c7f 0x147c4f4820d0c45) (w 0x171c335866907ce 0x42402882e08a3f 0x1b3c61c816502d2 0x5643ee80251c2e)) (q (w 0x224428f8bb50276 0x3a2426884df12a6 0x19ac12e866d1d7a 0x28c228fc5c71246) (w 0x20c3cd45158a2a 0x4ec0b28169020e 0x224461c85150a52 0x18741f383f1041a))) (q (q (w 0x19ac334825b0c36 0x14cc4a989411246 0x147e2e3851f0a56 0x239c1d081ff17f9) (w 0xc7c0568381144a 0x37ec48082e31bba 0x19a4463861d041a 0x55c0ac87dd0cd6)) (q (w 0x25c409d816900d6 0x258c4cc86b90a3e 0x2a1c1bb899483ff 0x188e4638bd70402) (w 0x1c8c34483730e19 0x14a4512839310de 0x83428a83251482 0x1bdc30d861d07ce))))) (q (q (q (q (w 0x231c3118901132a 0xdce4cc866b0cd2 0x1e2c6fd813d0e99 0x2f3402c82131122) (w 0x30dc0f581e51396 0x248c334825b0cce 0xb8c797832283d7 0xdcc4be81eb1202)) (q (w 0x258c35c866903fe 0xf9c1068d6a83d7 0x19ac334861b0c3a 0x37ec6ee890083ff) (w 0x20ec47343738276 0x5643ee80ad1b5e 0x31da28ac96302ae 0x6644e58051082e))) (q (q (w 0x59408480f702d2 0xdcc4be85151202 0x25c40f581ff0276 0x258c33484430a3e) (w 0x33ba0ccc6b91332 0x2d4c5ef81eb8d62 0xdce0848ac483ff 0x250429c865b13b1)) (q (w 0x25f228ac99506e6 0x2aac327851f96c2 0x240439c851512a6 0x1456198832d11ce) (w 0x1cd46468bab12f9 0x1bdc33385db082a 0xd7433586690c36 0x188e35c8999132a)))) (q (q (q (w 0xe04333cb170edd 0x26644ca8623073a 0x4143d286ce8c47 0x36c7af874d09ba) (w 0x9743368acf01be 0x112e491866b0896 0x17642cc8cbd0679 0x84c113844b095e)) (q (w 0x1f243e187930fb2 0x187402c83f70f82 0x110c12d84490c36 0x14544ca866b0cd2) (w 0x66435c89631332 0x1f7212dc6231096 0x38ac2c0801d002e 0x239a221c5c71d7a))) (q (q (w 0x24041708329185e 0x265212ec92304ba 0x30e412e8a410de6 0x395c26886cf1122) (w 0x18741f383f1041a 0x19b429989410c36 0x2ea44a9866b0cd2 0x110a170c9710b8e)) (q (w 0x2ed42e38b710932 0xb8471f8bb48887 0x14ac29042e192e2 0x14412e444989be) (w 0x42407c81690c36 0x148426881650d9e 0x4ec33586690cda 0x171c71f844912a6))))))) (q (w 0xca404188e684bb 0x594084890102d2 0x254c12e85331282 0x4ec2e38e3f0892) (w 0x66412d897105c2 0x1ae44cc89631096 0x333 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,8120885333),(3,16979255381),(4,16980287575),(7,1148557008704020642),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(22,1139537711398584407),(25,515044718053547161499015979150),(28,8560262142083443769477),(30,548888),(46,7969961814927749488775),(48,9408668234492650209430),(49,1035941177416278159),(50,7969822193993922060423),(66,70126220951341722898841734),(82,10773348932546904498180),(86,8412530502476195242009),(92,88255274419400942389723140),(93,138553096519884),(94,9187518997880366186646),(100,29139809837073),(105,101166210342935),(106,314467601055266502029913276420),(111,22541666254865),(112,8523726907),(119,75566202618122521378521275),(125,702645110458007573),(135,1135030815786934473),(136,69823804758733514997424190),(137,207993875794555023565875363844),(159,127004935659667),(162,47833654960135),(163,69823015288879),(164,954848891433025589),(177,140754200354985),(182,954848893044170887),(204,83571340304470),(206,8080475631340185878675),(210,1035947774888738918),(211,104465954127911),(212,364833902961049620),(215,1139547610426417365),(218,981897982156111924),(220,64381978300462753186365464),(222,9335034403127614144564),(225,8301940153461960220805),(229,1153061709319610556),(230,224307217989731),(231,15302434965),(232,136901949825159),(233,9445746397715736240273),(243,454917444138770437),(244,55528894341140),(245,9408979025202431623330),(246,10773132750418941878276),(247,10773348923201055662084),(248,88255274414892394825711620),(255,77380661434361466324426914),(258,810742502202318980),(259,1026915284316102788),(260,1026919682362613892),(261,1026919682631049348),(265,1324083581899038726),(266,1324114368627269641),(270,8560329705974398263431),(274,1035923583082487942),(285,8264843990133075779605),(298,7859258841835083341957),(300,1044962122311000230),(303,32038784983802034472189980),(305,136347495702615),(309,15089828501747556081668),(311,67627347927078),(312,102266259734690),(321,138555108810837),(324,9445872477612233072813),(325,1148557008771539106),(328,1139536614974103716),(330,76471494859125663271723153),(333,1139534412863143988),(336,116561655931012),(345,13825794191),(346,1139542110049312935),(347,5704802357),(352,4161134609),(357,837766848812695697),(376,122105418761066291059302436),(377,1144013267237503001),(386,1121520016770400425),(393,1121523314164293729),(397,46732801359901),(416,69825297096763),(420,131402847543397),(427,124258908332187),(428,981902380337037398),(437,2150098844208105591414070947512326),(438,69826370846779),(439,1135000025098764425),(441,382846104058011673),(446,103915929854108),(455,6510190661),(460,981897982156013608),(463,463926291117604911),(466,80273342496835),(469,6308945987),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(483,11953868503918762827780),(484,129757876101316),(485,11953940565911115702276),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,1026937276964839556),(500,12752191651),(503,138548733993092),(507,12027664488512367419398),(508,454911396825079828),(510,129757876101284),(516,8191327264457945694343),(518,963883583378350214),(519,1035941177416278150),(520,1035945575865442438),(531,712771),(533,69823804988457783964074153),(534,76473745609631424151191720),(535,70126147164364328548991125),(542,1148557009844371508),(543,14563614787),(544,1148557005885292701),(545,77078356066362584764432491),(546,6936804533563708219540),(547,549493036112388155),(548,1013431976379195590),(550,15053020595190753755202),(552,923326993851793540),(554,12130544221903226470881691335905116169),(555,932334193106534532),(557,9408974512256620175567),(558,986377388634980484),(559,56631426015279),(560,119860593524899),(564,69826371108895),(570,1153052362061488304),(578,56631426162767),(579,53332622827535),(606,631425893153955256571476222114),(613,140754200232089),(629,981902380739747986),(636,454892702174330888),(640,47832312782867),(643,9408978992213592973474),(645,9335083944373252595860),(646,250089278182088114108220383238),(648,9408960999258379182261),(649,1071984270167023791),(651,16912228439),(652,981897982156251301),(654,8265145763751085457574),(655,125351506649129),(681,734172511369601045),(683,626467786025566774630070681732),(685,52232909922324),(687,127006345175209),(694,1040455223679312073),(712,138553499222172),(715,119860794826885),(726,8264573738419761782809),(727,124807321944214),(729,572013783363952671),(734,29139474292756),(735,140204712927439),(743,9445881522748061950049),(750,64987179224159199817810068),(759,140204712976574),(761,15436906723),(763,9371648634557662142485),(764,77379960255384546129690686),(768,53332622827593),(769,1049450876786745509),(777,138549807210581),(778,454892702174257172),(779,3020234781),(787,1076488417469587590),(804,1121523315104096440),(810,1153058409174278345),(811,140754200338601),(817,9150634525732254580777),(818,136901278638132),(819,140204712640609),(823,5704687645),(824,7969898772232432918537),(825,32038674262801896899411984),(826,1819524075560099884),(828,200118431744044),(837,1135037413527748780),(841,1648378493358686254),(842,1648386740299874350),(845,123708883837075),(848,9372022469615852839038),(851,1144045712428351662),(858,16711950505),(880,46733807820825),(883,53332622827537),(885,9445854489603344892057),(890,92365487005736),(892,109959686193212),(897,1144052860663316666),(898,51683154124870),(899,70125556787483128968192145),(901,1148544913472413897),(904,4685972948162437439538),(911,9482775003198496850098),(912,140754200207513),(914,564566552341255224669725327508),(915,631419546256445733528854118550),(925,125907840344228),(928,101165136601139),(932,1751936540138848260),(933,328785315336847385),(934,1769950938648330244),(935,1787965337157812228),(936,55531042054164),(937,1751958533056086060),(938,1823994134176776196),(939,3318039),(940,1842008532686258180),(941,7748447747163028619411),(942,882804489857040436),(943,12684615711),(944,3318025),(945,136347965653089),(946,360328106927792153),(947,981897982155915292),(948,103366442377268),(949,9408979014206577254596),(950,56631425687559),(951,140204712902846),(952,8449568167941815607444),(953,1044961022799356068),(954,9371635122109512581172),(955,815235655193903188),(957,1153061709319471277),(958,3318043),(960,3219749),(961,3252517),(962,9408956494009484279928),(964,3350821),(966,3252519),(967,633902378470176563581578346652),(969,3350823),(970,1769972931565568044),(971,125909249401001),(972,1783483730447679532),(974,1819512527466643500),(975,1842030525603495980),(976,564565947767651436615836147860),(979,262472305868950137102397882384),(980,14499618272979467206722),(981,14942340130748496445506),(982,1031442526463664276),(983,69824827088921),(984,65894390187793823386845316),(985,9445746397714729664665),(986,1031441426146336915),(988,138552894742660),(989,262473514794756239832910438404),(990,3318085),(993,3252551),(994,15089733919008555704326),(995,3318087),(997,69822255232231323395088406),(998,9445881522746383900834),(999,14610298737421724516418),(1000,1148544913942175945),(1001,12064648055249806393410),(1002,262470492148165809933201719312),(1003,1819524075560075308),(1005,130303201681506),(1006,80273342496875),(1007,815244451555491975),(1008,756685010740740136),(1009,1026900988382969956),(1010,77380439978843247753199816),(1012,900800198816596040),(1013,101167217795220),(1014,954843394345042004),(1016,138548264091780),(1021,1143994578694602878),(1022,1148557009912316111),(1024,963850593599782998),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1028,810728206269186100),(1032,1040449724912705683),(1033,657604719426961424),(1034,136903694680233),(1036,9334867750697129189524),(1037,1040435979876663446),(1038,1139534414608760884),(1043,64987179224159200287596694),(1044,1040424431178752087),(1049,1031448024021803144),(1053,99517144924293),(1054,54429382639636),(1062,574473699433001609407595872390),(1067,9408960992110882447510),(1068,139099160346652),(1071,8523409190730717511876),(1072,454900949786730537),(1080,1139548710005153988),(1084,123706333700136),(1089,80273342496798),(1097,119989023840511190087385094),(1101,1031448023216103557),(1103,136903493230745),(1105,1148557008569802909),(1106,138548934582325),(1107,626467785877943291241995747504),(1108,2150098844208105591415719610859524),(1109,1062977067220328529),(1111,1031442526463713481),(1113,1121522215793655977),(1115,9408969982265559056532),(1117,1153061709319487663),(1119,65289853477490068022427795),(1121,1153058408234393753),(1122,8449622213886123122823),(1124,127007486189734),(1126,9372067511108141121686),(1128,1139511872942481555),(1132,8449581680390435315848),(1140,454910297179234340),(1145,8412688192242479177875),(1153,55531042054180),(1158,68915560935102388437680265),(1160,1117012568181407864),(1162,574473094970082794893888102536),(1164,574469467638996422422275620996),(1166,837766849014022289),(1168,1044962122311188649),(1170,828744798835220500),(1171,1062975419631083653),(1172,101167016362044),(1174,1116972980930379896),(1176,972895730300788883),(1178,828761848245551251),(1185,810733705034899477),(1194,138548666359831),(1202,9298064320797154025604),(1209,262463237855234218180017823750),(1215,3136216737647807332357),(1216,463910897015136263),(1220,1148557008301703358),(1224,123615875086324775648419849),(1225,65289853472986468395065491),(1227,1139536614907257008),(1229,139100368904345),(1233,463922444504809545),(1234,46732801155094),(1235,104465954152598),(1236,16912474172),(1237,69825297276990),(1238,436896997308620825),(1239,382838957635182617),(1240,9408812373322977894598),(1241,463922444504735766),(1242,1076464776492998806),(1243,1071984270166614182),(1244,1153061708313116883),(1245,1139534415011627092),(1246,127558852305022),(1247,1013428127551529110),(1248,7969952822025367224453),(1249,7969952822025367494789),(1250,9261238419633185661061),(1251,130304208306228),(1252,130306355789908),(1253,60480052568134),(1254,977347095474798616),(1255,124809201172684),(1256,1819512527667970077),(1257,1071986469257216049),(1258,138544303775764),(1259,977365238222061640),(1261,977365238222078024),(1262,1012666085185398941849200246788),(1263,1139538264443338948),(1264,8523368657784919367830),(1265,633902376145341804362129260566),(1266,65287897906426778783719557),(1267,1153061709319864508),(1269,65289927250955563173068932),(1270,9408852905719019782279),(1271,136904298799288),(1272,621503028255454755554388623508),(1273,752156666665181192),(1274,81918515552281),(1275,262470492037476332793191841836),(1276,1144053407868239900),(1277,1148549309102653602),(1278,968375086901174407),(1279,139104932667576),(1280,959370087072440467),(1281,62870046267194771252543621),(1282,7933005284632488460420),(1283,7342632901535245418628),(1284,104464947290247),(1285,9408668237791386419350),(1286,454889953395154949),(1287,1564720),(1288,3726571094801937383449),(1289,101715093651496),(1290,262463237929012188374643032068),(1291,463926291520200745),(1292,105015844151461),(1293,1044936280432255139),(1294,262463237560018752958403493892),(1295,1071984270166769833),(1296,1139511872942481556),(1297,828758550046228540),(1298,140200551743650),(1299,1148557009912398008),(1300,1153058409375506633),(1301,14942159953224739758086),(1302,69825498669118),(1303,9445872507302470000848),(1304,116010826121366),(1305,140204444541154),(1306,46733808001044),(1307,1144045712428294318),(1308,9445804950007913750725),(1309,69824827088918),(1310,689133764974657566),(1311,12349366422),(1312,91263022112793),(1313,29140413816852),(1314,71335183677961894102442152),(1315,1013398437112283152),(1316,1450044),(1317,70125667436419618410012692),(1318,136901613223960),(1319,1121512867863625752),(1320,65288783381671362859958405),(1321,1157562007659987028),(1322,8560320698775009566884),(1323,1017933926403367090),(1324,8560262140434176311432),(1325,8560262144832491298952),(1326,29139474219027),(1327,1153052362061512877),(1328,1135032463845400645),(1329,136904768684213),(1330,45633759518740),(1331,1116962534629744669),(1332,139104932921560),(1333,270245116378251269),(1334,8523620439),(1335,274854729019115366590001463342),(1336,140204444549336),(1337,8523218975),(1338,4685968450061643268132),(1339,83571407052824),(1340,1153061709319880926),(1341,900803498021822473),(1342,631424986680919950936589779111),(1343,2150190453584585897409895756611588),(1344,1139514621721690274),(1345,454892702644117542),(1346,1121523864859910328),(1347,103366442524836),(1348,101167217803412),(1349,141303956013140),(1350,684616968859017240),(1351,1139547059462455416),(1352,9335097462319832735908),(1353,1139534964633067667),(1354,454917442998018089),(1355,69825498578975),(1356,9999917124),(1357,59380406591556),(1358,1148538315932745878),(1359,1639365795270721604),(1360,122060220833945),(1361,1139511872942481541),(1362,1139534965237235890),(1363,8560329705972452130978),(1364,1135016514014601241),(1365,1153058409375523029),(1366,77380550686333686760734924),(1367,1148555905367113890),(1368,47830836387848),(1369,391853302507364377),(1370,9371513490831155994649),(1371,360328107062009881),(1372,10133643272),(1373,55531042127945),(1374,9335174023512558469308),(1375,1712225),(1376,5704671252),(1377,46732801245204),(1378,40134926082068),(1379,328801260268757017),(1380,1144051206965936180),(1381,810717758425391156),(1382,98964570120244),(1383,22541666271249),(1384,1017933926738911410),(1385,1017928977325973682),(1386,8412616116498780954676),(1387,55531847458893),(1388,1071984268623085677),(1389,10133643284),(1390,1450046),(1391,125906229338245),(1392,8523317279),(1393,1031425481885720733),(1394,136901345706132),(1395,900805695904481333),(1396,17249017982),(1397,8560320698775009263749),(1398,9194119188),(1399,1139538264443338916),(1400,382843355278901268),(1401,7379400274594278998037),(1402,810733705034899538),(1403,828761849185280148),(1404,382835108740366361),(1405,71333560125763489279221905),(1406,3800421132488487018521),(1407,756683907134595081),(1408,136901949825174),(1409,108307600261140),(1410,29139809804293),(1411,139104932921528),(1412,140754200207561),(1413,1153049061915754605),(1414,46732801155080),(1415,1139534415010627612),(1416,6641264763532747374617),(1417,139650795987118),(1418,463893304023654407),(1419,1826913),(1420,9371513496329653895193),(1421,9999425558),(1422,30225949719762040749342724),(1423,1153061709319880894),(1424,972895727079120967),(1425,725163654659670032),(1426,40134926082070),(1427,900767759061950487),(1428,9371846792941266460713),(1429,7674624745369370738828),(1430,1134954939752456217),(1431,1135017063098949657),(1432,137454121820307),(1433,29139004497928),(1434,1121523315103957145),(1435,69821740081169),(1436,69827176357919),(1437,127005741097110),(1438,136904768659609),(1439,9371648620261259255829),(1440,4026867729),(1441,136904768684185),(1442,136904768675993),(1443,1121523865061073049),(1444,136901614051380),(1445,76169374120719644240347284),(1446,4685936913317500280857),(1447,972895731307806868),(1448,1139538264174731440),(1449,140754200363189),(1450,90713736257556),(1451,1044961022799618212),(1452,3726625153942532038681),(1453,1121523864994226360),(1454,127008761307337),(1455,495452589698629654),(1456,58830650515497),(1457,8302003217603390636168),(1458,1153058408905744568),(1459,136904701649080),(1460,17047216301),(1461,117657945956485),(1462,1135012122142802076),(1463,32039670540121858879045636),(1464,1148557009174143198),(1465,118761685827731),(1466,454910296507842580),(1467,490934144717955118),(1468,954810955395702807),(1469,1062975421307985957),(1470,688320655260561283149612597257),(1471,50033617788953),(1472,109413756452999),(1473,314470321470415540720478142508),(1474,463922444504735782),(1475,1040457422299799716),(1476,1121523315238314168),(1477,69521019982594984262156422),(1478,55531042127949),(1479,65288783476258500376731781),(1480,9445746397715736682656),(1481,118209849352345),(1482,9445746394417134690464),(1483,1121524414547656776),(1484,65289410679057909577621637),(1485,9445881521098727366875),(1486,123157382676532),(1487,576949881743031782161312530582),(1488,55617155207089475902169161),(1489,1040435979876712623),(1490,116011832107030),(1491,139104932528297),(1492,1013431976379195542),(1493,1153060609606852796),(1494,463918595878494230),(1495,7969952822025031950489),(1496,7379508363184359145493),(1497,968391031027835033),(1498,9408852906269715513494),(1499,127008962560166),(1500,1040432680938946695),(1501,1153061709319626942),(1502,1126026365982359730),(1503,5192928283519737489893227177984134),(1504,1135011021691650204),(1505,8449437547608159715461),(1506,131403989008559),(1507,68916815426303685291212965),(1508,101167217893526),(1509,76473819184912146277613718),(1510,60480052568102),(1511,9408852906269715611798),(1512,1017928977191755954),(1513,77681785917951778623750280),(1514,101167016493119),(1515,9408668239440653861014),(1516,56631627399206),(1517,463926292795432998),(1518,1144015472569794708),(1519,77380661434328480975593634),(1520,77380661366775035649687714),(1521,140754200232117),(1522,136904298635417),(1523,954848893111279751),(1524,116561655931045),(1525,1044961022799618249),(1526,1071984270167023814),(1527,7969952822021810364549),(1528,9445881505702812680354),(1529,125355601207437),(1530,3557163037),(1531,1013420430365892761),(1532,69822545387549),(1533,2048766033420227578026672261546020),(1535,119989355976491107170304004),(1536,1148557008100040866),(1537,9371972920119111884869),(1538,6198808653876867432469),(1539,4021732515179024228398),(1540,63777626147688221615734916),(1541,77380587633839737786450082),(1542,436900845800972297),(1543,968391031363502228),(1544,846777897163571333),(1545,8560262141533687955592),(1546,382846103252607001),(1547,6936804533558808584260),(1548,56631627227183),(1549,1153058409308496073),(1550,1153058408234655928),(1551,1153061709319749822),(1552,6641584511408501104649),(1553,1130522268155822230),(1554,22541934731269),(1555,6510305311),(1556,1153061709117513823),(1557,572018182081609791),(1558,1148554809278390456),(1559,46731995848709),(1560,25994340227052891329839108),(1561,1148548762098712766),(1562,8523620443),(1563,59380540940324),(1564,46731324760083),(1565,1153048512093036720),(1566,1139547610493493461),(1567,972895731106521223),(1568,52230829105175),(1569,1040449725517078681),(1570,65289927304980064185040958),(1571,1819512527466668073),(1572,65289669037080275546341511),(1573,47833453633555),(1574,3726625152843020312601),(1575,1144034165945630846),(1576,463918595274121235),(1577,69825297080351),(1578,14647097636780345909273),(1579,1153058408100176025),(1580,9371914346387263750270),(1581,69827176046639),(1582,696387),(1583,454903699236659205),(1584,4021795574921199894572),(1585,10847149439983603220503),(1586,32040260844939413081341956),(1587,486444287844851717),(1588,64382089111547529435299997),(1589,999917329072046230),(1590,103366241058964),(1591,1040449725718405270),(1592,8523309085),(1593,1040453574143418569),(1594,140203236565158),(1596,999917329072070806),(1597,4899495977),(1598,140204713033950),(1599,8264848494286016135264),(1600,46730922090515),(1601,69520835587228885514125462),(1602,463924644064911433),(1603,56631426293839),(1604,8006855311323586511014),(1605,9445881511203122577584),(1606,59380540940356),(1607,436889300592959505),(1608,8523218991),(1609,51682885181459),(1610,8523702366),(1611,8523595835),(1612,262470492295739760873408970758),(1613,8781695141208057897161),(1614,1148544913740849353),(1615,56631627014151),(1616,628938526951513701686440427536),(1617,40133852299281),(1618,1548350),(1619,8523317307),(1620,207993875794555024665588318212),(1621,108312969494662),(1622,127558852821167),(1623,9298118379386046660742),(1624,1148545463832068262),(1625,91820294217736),(1626,1139533865322020892),(1627,55531042119757),(1628,3154370577),(1629,140204712566957),(1631,6107603012),(1632,71939646596776410226475208),(1633,56631627382820),(1634,9445881510651621875888),(1635,70126220906306276918108296),(1636,8523368657784785150088),(1637,138001461330070),(1638,68916741670855888258367620),(1639,851279296895164548),(1640,1153060608197230779),(1641,794703),(1642,8523210793),(1643,139654888955999),(1644,38217860717472568246997265673957744706),(1645,9187505472788638302376),(1646,47830433693715),(1647,8523620383),(1648,122408425186410819356295234),(1649,119688342092277903713206338),(1650,59243416400319521383055493),(1651,900789750972801096),(1652,25841275027464),(1653,6510190665),(1654,1148554809748152533),(1656,1139536614974365892),(1657,262473817321282477578944626716),(1658,1130504673687797908),(1659,1044962122311188615),(1660,999917328869679127),(1661,3726683702386955296809),(1662,7859209291242790887558),(1663,968391031363379333),(1664,8523395679932774949014),(1665,626461136084909589234153734276),(1666,8560262138234951311495),(1667,574473094970082798742581878982),(1668,7969952822025031950483),(1669,262473816140686350512724017158),(1670,139654890217658),(1671,999917878962102407),(1672,69823657410009289765077124),(1673,1148557008368713906),(1674,1139527817135456284),(1675,9445881522748464136354),(1676,972895731106496665),(1677,53331616145476),(1678,1026922432013565992),(1679,1139527817538994228),(1680,56631627333679),(1681,65289853509024612403519621),(1682,14646949005897947717653),(1683,981901280825409620),(1684,463914747386470468),(1685,12027664488512367419431),(1686,1139527817538895912),(1687,8560262142083443753095),(1688,8560320698774204096645),(1689,7969930299079227113481),(1690,136904567349401),(1691,53331683303455),(1692,102266461036706),(1693,1148538315999994054),(1694,14160666644),(1695,88255311515560969450618884),(1696,55531041660933),(1697,140204444393673),(1698,981897982156275784),(1699,1153058408234418329),(1700,53332622778385),(1701,30528992849413294539522084),(1702,77379554490087314904653984),(1703,136904768684201),(1704,1148554809278398648),(1705,1040450275608436883),(1706,65289410679069454651039877),(1707,9445872504002122948784),(1708,139104932864153),(1709,454910296508121096),(1710,38219686411668413205998678092641648788),(1711,569520428118590078569229238409),(1712,1148554809278136473),(1713,7969822200040766210183),(1714,999917878962176153),(1715,65288783476248604302254213),(1716,139104932790456),(1718,7969961822626411495577),(1719,63778253305456582278062212),(1720,6510272543),(1721,569517707998579934010404946054),(1722,9445795938959898312873),(1723,68915560935102388437680260),(1724,1044961022799421613),(1725,140754200355000),(1726,9187550532977523703905),(1727,9408852905719624179910),(1728,14905446626656480796713),(1729,140754200338616),(1730,9335011851584640819224),(1731,1139533865322922080),(1732,3006759),(1733,972895731307823254),(1734,139104932896952),(1735,3557138452),(1736,1153058409308528824),(1737,4021795574921199894565),(1738,6644473876),(1739,1121522215726686392),(1740,860289795288826018),(1741,454917444139032612),(1742,139102516789276),(1743,9445795942809799827632),(1744,1324083581899038729),(1745,9408965508355497230498),(1746,8449437547608159789189),(1747,972895731307823239),(1748,9445746397715736633504),(1749,9445746397715669524640),(1750,6641530511650326749316),(1752,1126026915805282482),(1753,8449631216137508806790),(1754,46731190542358),(1755,4161085457),(1756,7268863942938726662278),(1757,29139004497942),(1758,9371914347487110922366),(1759,954862087519248519),(1760,1153058409375604949),(1761,139103321096220),(1762,1153061709118496990),(1763,69825498636355),(1764,138550881722392),(1765,9445881514501254799550),(1766,887308094182588581),(1767,55529833930793),(1768,70126147164355531113824388),(1769,64382716314351885230456980),(1770,8449581680390569533588),(1771,1135033561142566982),(1772,70126220694607953212260484),(1773,972895731106570390),(1775,140204444418249),(1776,628941248031101359237451366550),(1777,1148557009912316094),(1778,972894631594926228),(1779,140754200355032),(1780,1153058409308528856),(1781,999917878962176135),(1782,1121518367436087431),(1783,32989308690452),(1784,136904768757975),(1785,574473397570472581674774593668),(1786,972895731106242695),(1787,10847149439983603220486),(1788,636377652609994393283309510809),(1790,1153061707239252158),(1791,8449581680389965119635),(1792,968373436022988947),(1793,9445804952206936891567),(1794,8191327264457945718919),(1795,8302007728900203028615),(1796,65289669010057028514816133),(1797,8781695141207319584934),(1798,252559716803036370987714134020),(1799,999919528296767623),(1800,99516943638678),(1801,14905541226988002680863),(1802,238717171281338376),(1803,7181492294),(1804,10773348927599706152964),(1805,1031444175731146949),(1806,65289927187903518518485139),(1807,1062977070777794597),(1808,972895730300797025),(1809,1564732),(1810,534855084371945943980223701127),(1811,9445881511201579065520),(1812,569519521424225367597751271558),(1813,999919528296767638),(1814,986407080079573087),(1815,986407080080064662),(1816,130299040931876),(1817,70126147096801536703266948),(1818,8560302678878136598664),(1819,139104932913336),(1820,4161183773),(1821,139652338819167),(1822,65289410679057909309161607),(1824,1648386740299874343),(1825,1148557009912266936),(1826,1153058408100200601),(1827,140204444549304),(1828,968391031027605652),(1829,118211795427425),(1830,1148557009912447198),(1831,40134926172177),(1832,139103321096259),(1833,1040432680939102358),(1834,7859141737249454194841),(1835,9408852905719624155286),(1836,1144037465621381325),(1837,9371617095063800545304),(1838,1035941177416278183),(1839,139102515650588),(1840,125358554259588),(1841,9150125540348877152281),(1842,101167217819798),(1843,76774168810668620151144470),(1844,999917878961823879),(1845,1753155),(1846,1148557008771522657),(1847,981897982155882520),(1848,65894242622850078675615876),(1849,4026900521),(1850,6789194545579406041221),(1851,6789217068525815013509),(1852,1013431976379072665),(1853,999917878961578119),(1854,954832945830068249),(1855,364833905914200072),(1856,136904298913976),(1857,828760191997779988),(1858,77380624464302782478155950),(1859,7821811346604818767897),(1861,1819524075560075305),(1862,139102515888156),(1863,17046528094),(1864,136904567357609),(1865,9335034402577858142292),(1866,1121515609998917656),(1867,8781695141205238923414),(1868,16980582569),(1869,725163659088871452),(1870,139653010940110),(1871,262463237744553761983627837444),(1872,2089330845372795292462036887445508),(1873,454896551270432809),(1874,130857387729065),(1875,8412679160296561352741),(1876,1135017066924613713),(1877,1071984268623061157),(1878,1157564204535513140),(1879,178283314408939000453610389508),(1880,32038674249289998237229062),(1881,136903627710633),(1882,1008926177124515936),(1884,8560118005452541927560),(1885,1139523965959733272),(1886,122060287959187),(1887,454892702778335252),(1888,8560118009301034123397),(1889,954848886466486293),(1890,99517547618454),(1891,67103352950413652806238343),(1892,4503229787095005882048728666259588),(1893,11953981098307493601284),(1895,47830836387860),(1896,14905446626656212295709),(1897,64987179116064012466552977),(1898,1819512527668027438),(1899,47831507476487),(1900,17047404641),(1901,12818227229),(1902,69218862422772157221511304),(1903,7181320242),(1904,9408979019704268750876),(1905,391842306719981593),(1906,968375086901149849),(1907,7969822190145161552008),(1908,382835107062530056),(1909,1035937327380496551),(1910,65289853400915678338285701),(1911,139098757791774),(1912,125906699329705),(1913,1148544912062988454),(1915,1013398437112299536),(1917,7969961814928219381896),(1918,382843355815911461),(1919,4381493223491685054086858595696774),(1921,55531914371117),(1922,1842030525804879918),(1923,4685936917166730846270),(1924,70125630574459423940616337),(1925,2150190453584401461496005454520324),(1926,29140078370836),(1927,9371783756843356307606),(1929,3800484189480675614761),(1933,262460819671553603842240454660),(1935,328789163828871193),(1936,1148555359906701534),(1939,140203236565190),(1940,7859159753297432559769),(1942,454910297112125460),(1944,17614096554156082120614521895129235460),(1945,572024229798355023),(1946,247613398103503846055725809668),(1947,3726625148993857298457),(1948,572013783632502857),(1949,212945635988693620552458354692),(1950,55528357437448),(1952,1783483730783207455),(1954,1139536614974324900),(1955,1139536065150615580),(1956,1139536056761974812),(1957,9445881521098123239623),(1958,77380661420840224095264902),(1959,1139536613296603300),(1960,131398552559686),(1965,92367500050472),(1967,15089819494548301324294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2751765 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x28941ce835d0ef5 0x1cd4463876f0702 0x390a12dc999162e 0x14dc221425d8a7a) (w 0x5544cc825b12e2 0x6664b18199132a 0x19b438c838b1121 0x139c6af425b8cd2)) (q (w 0x66612d819885c3 0xeba221c69917d9 0x16ac234444b8072 0x12be53284f288d3) (w 0x3aaa26ec6691395 0x98422784bf0d4e 0x225c4528ae08a2b 0x19ae3a289768c47))) (q (q (w 0x18740ee85eb0c11 0x554193466d845e 0x260c41989468d63 0x142235cc97712b2) (w 0x1bce24284830d92 0x10323cdc5a5110d 0xc8c34c851b1702 0x323228dc6330c6a)) (q (w 0x2b844b547a5877a 0x21be03f8b0c9097 0x231e0b48cf90841 0xbe402680791e75) (w 0x1b72491c16502d6 0x23e24a0c1d903b6 0x1fb24ecc8f7000e 0x22d44f4c009000e)))) (q (q (q (w 0x299600f80150036 0x17ca5c0c3fb0a41 0x9bc38c46258c4a 0x17142998b8097db) (w 0x3af401c83b29703 0x12cc1fd8b811a1e 0x236a5fec5c50a66 0x29ee0b58aff14f6)) (q (w 0x2bfe29985c51a99 0x6941d787b110bd 0x14cc00e8021002e 0xd640038d26834b) (w 0x32f636b852098ef 0x1742677cadb137d 0x15a629385250ad2 0x24c463c85630f61))) (q (q (w 0x1a8c20386309263 0x5640ab83ae99f3 0x5a401381649a9b 0xc8c1558b129ad7) (w 0x171c4c44b13864a 0x5ac0268c649313 0x164a632cd4102ca 0x31126d7c5030aca)) (q (w 0x3792622c6d30dda 0xac5b74ddd8db6 0x5ac27b84f3009a 0x14430f4dfb82ca) (w 0x327c0b48e3f809e 0xbac0ab80f09c87 0xecc2904e8989ce 0x1c643fd4eb78762))))) (q (q (q (q (w 0x256a766c68d0d2e 0x16945d04ef58b66 0x3be64a782e30666 0x254477c8be51299) (w 0x1c8c69a88cc9df3 0x351c3bb8e690432 0xb8c0aa83231602 0x28945ee47238666)) (q (w 0x554580872315ee 0x574458894b1d2a 0x2f8a391c2e30666 0x3be45cb48cd8e72) (w 0x1fb456f87230c86 0x23345ee814d110e 0x2d1c17183331ac6 0x168c5c28b96919b))) (q (q (w 0x834111895114a6 0x48c3bb816d0646 0xccc5f18b47119a 0x1c8c5f2894d05c6) (w 0x28940b78af682db 0x5be171831f0646 0x1ddc57b8a2517c1 0xb8c11182210c52)) (q (w 0x18a43278ef88c53 0x221c0b787390fca 0x14145f283331162 0x57436f89cd0e46) (w 0x1c8a0b7c16d0aa2 0x57436f89cd0b66 0x25440b6816f12b6 0x38dc4ac416d910e)))) (q (q (q (w 0x5b6199816d02df 0x88440d82b91d2d 0x2b84443455184c2 0x5be199816e8c53) (w 0x7ae513844103d5 0x2dda391c7390995 0xb6c17b47e58706 0x206e0f283671742)) (q (w 0x206c43281eb1de9 0x25446c6894f1162 0x273446e8e9502de 0x1b7c1998d6902ba) (w 0x256474c816d11ee 0x253474a879b110e 0x5744ac8d591ad2 0x1d14265416d8666))) (q (q (w 0x30a4287416f8a9e 0x3940ad41eb96be 0x206e32e8d4e8f37 0x210440d8e8711b9) (w 0x141420985d30aaa 0x3a1c420481b82da 0x1ad44a648cd82da 0x1ad646688dd1036)) (q (w 0x253240dc5350609 0x3b62466c0070012 0xc5c6bd4a278e72 0x5a461088f494a7) (w 0x294c18f832d149a 0x58c18980eb0276 0x2352075c545144e 0x23dc56a88f50eca)))))) (q (q (q (q (q (w 0x33ec3648f2c944f 0x75c0ed863494a7 0x2dde45a84011603 0x2e162e685cb0369) (w 0x14ec2188df50895 0x2762225c4011022 0x37425d0c8f90012 0x2a843f64be18c9e)) (q (w 0x1c7436185991b36 0x18cc34689bd1d9a 0x75c3588381076a 0x15cc23049bd83b2) (w 0x1bae32d86ea9843 0x30a62e389b91afd 0x27a267dc7390dd5 0x233c00d8015003e))) (q (q (w 0xff26a3c8b51a6b 0x7944de43fd8cf6 0x26f600d8015003e 0x353e450832b1725) (w 0xff43f187e1137a 0x7c0ea89e91002 0x2e4a4dec01b002a 0x137c4a04b93865e)) (q (w 0x1fa45c989bc9ab3 0x5446789e91002 0x1ac24dec01b003e 0x35fe0eb81d90702) (w 0x2302610c5831841 0x6c04249bd937a 0x233a042c1db03ae 0x1bdc6ac4dd193d2)))) (q (q (q (w 0x1ac2743c8cf1beb 0x75c0ec870f072a 0x3b366a3826d04ce 0x22e25b8c5c716e1) (w 0x3bd64678b710bae 0x3bd42cc8c7d119d 0x546a38ecd0ff6 0x220a6a3c01f0036)) (q (w 0x166438e8ecd8716 0x39e400d8015003e 0x1c742d5887a9deb 0x189c4698ef51172) (w 0x6c6a3868d137a 0x23046a386971afe 0x26f66e888b48c4f 0x6c00a801f0c4e))) (q (q (w 0x351e1c5887a8c4f 0x27a46e8c64516ed 0x6c00a801f119e 0x3952313c6271182) (w 0x3be64508ef58656 0x340a694c4851a51 0x6c00a801f07f6 0xd9c6bf839c9a07)) (q (w 0x1fb4467858b0046 0x6c00f80151002 0x3c063288a549aff 0x7643f68d7f1df1) (w 0x6c00a801f03aa 0x20046a788349aff 0x6c00f80151a6a 0xf3c343860c9a9f))))) (q (q (q (q (w 0x1182343c1db03aa 0x1a1c1fd8d0309ca 0x3be62e683949a07 0x149429384e508c2) (w 0x9b413386871a06 0xfec77c85268d0f 0x301a681c26d04ce 0xe841ce8c37057e)) (q (w 0x1f84231838103ca 0x233c34387e31726 0x1ac40aa853b0c4e 0x5440081d903ae) (w 0xe52343c01b003e 0x1a1c2308e2b0b96 0x9b4133853b1a06 0x5540ec81d70d62))) (q (q (w 0x6c00f80151002 0x1bdc39a8baa8d0f 0xe741ae88cf1a07 0xe041368267072a) (w 0x76c0ea8f449df3 0x75c77c86b09e23 0x1fa478988bd03b2 0x1f846bf86270d0e)) (q (w 0x6c00a88011726 0x3f44494627803e 0x34d43138d4e8d0f 0xfc43a74627906a) (w 0x224e26b84f2906b 0x22f60ed81d51e01 0x103a5c9c40f0891 0x7545ab4d35891e)))) (q (q (q (w 0x4245294b5783b6 0x154c40c88a09a9f 0x7540ec80f30212 0x34ac30d455382ba) (w 0x1efc1e348198c3a 0x34ae2e38ba8878f 0x2e4e22c85c11725 0x344a6bfc04f02cd)) (q (w 0x16ac75a4d1385c6 0x14a475b8a3d0a6e 0x114422b83b108ba 0x1d5251ec5050766) (w 0x140a77cc0f9020e 0x15046a84f018a5e 0x3c562e08dea9aa3 0x140a1cdca770735))) (q (q (w 0x5443ef4a778252 0x5340a888008fbf 0xc6c0858a349e2f 0x3c7607b874c9e33) (w 0xe7e2f6845f073d 0x2fec11682751e35 0xe7c1d1839d0696 0x362f68003001a)) (q (w 0xd2e2f6845f1a41 0x341a38f0304be 0x3743678edf0aba 0x17b40b4816501ee) (w 0x37943018502801b 0x26821cfc30f01bb 0x23a4278445f800e 0x1ba432d839e8abb))))))) (q (q (q (q (q (q (w 0x152419c8f290db6 0x263c32d8e66873f 0x13444b58b350dd2 0x6342818bb30276) (w 0xce46bb890d008a 0xbfe1cf82ff0a92 0xbfc2a4864f0dd1 0x256c3ba889f0672)) (q (w 0xcdc40a42ff9212 0xe7e32e8eb88673 0x252442983ed1631 0x25ac2a089790a8a) (w 0x1fea2a4c95b0a5e 0x93c31b805b01d6 0xcdc13882cb178a 0x2f4325854112f2))) (q (q (w 0x242410d82e30a5e 0x22c1cf40bd91a6 0xd34222811f0ff6 0x352441680bd04d2) (w 0x86c19b85451292 0x14bc71d89090abe 0x15244c7854112f2 0x256c0fc81f30672)) (q (w 0x22e4cf82ff1212 0x25ac44c8ab311dd 0x214c2a2852f1292 0x3ae2038442817b) (w 0x984142828f1d09 0x2b43278b5a850b 0x196c59442cb92d6 0x23bc42982cb0dd2)))) (q (q (q (w 0xbfc0458ac9017a 0xb2e4ad899f1212 0x370219bc74517c5 0xcdc4bc43398e8a) (w 0xbfc04580bd0596 0x22e4ad899f1212 0x2d5205ec64f1b81 0x21dc08082cb86ce)) (q (w 0x162c4d042ff90a6 0x21da17fc2ff066f 0x20c5998337866e 0x110e1e98e32873f) (w 0x111606b84950199 0x391224ac67d0c0d 0x110c6ea454995d2 0x152619985488887))) (q (q (w 0x157e094803717a5 0xbfe4cf854905fd 0x137c02280411e01 0x256c17f808a8a93) (w 0x17042bd8c4e8117 0x161c4d042ff8b8a 0x30fc3fd80e51262 0x10429684df11a6)) (q (w 0x2522301c95b0f5a 0x23bc301864b958a 0x3af240ac0f303f6 0x313c09a8b73092e) (w 0x13f42c385750b16 0x214c40a80411342 0x16f443b44fd92b6 0x3cc27e8775024a))))) (q (q (q (q (w 0x2a8227ec1dd12b6 0x256a3bac95b05fe 0x1dd63ba89791c96 0x14942b184971c35) (w 0x176a40ac4df1a22 0x234c6a6489f894e 0x137c281804511d3 0x23ba486c95b09fa)) (q (w 0x107c35d808305ae 0x166429383e70932 0x386c2ed85d7094a 0xedc647882d0aea) (w 0x2b263a386b69263 0x2c6624c849d0a4d 0x2c8620e8b210ba9 0x3b2405b8e7b01a1))) (q (q (w 0x158c13082cf0576 0x2c6428c86a70aee 0x24c459084a51592 0x1b7c2e98c8f105a) (w 0x37943ba88531292 0x180c06e8605076e 0x11448688150116 0x256c27e84df0a06)) (q (w 0xbfc5d4408b91a6 0x256c486808b12f2 0x22c27d895a8117 0x37633d89a0816f) (w 0x156038805502d1 0x1a543ff87931bee 0xf9c30f861b0546 0x175c2cc8c850a52)))) (q (q (q (w 0x28da167c4df044e 0x129429486bb0572 0xc9c2eb85db0b32 0x8c478f820d057a) (w 0x20c36c84df03ba 0xf244c782cf11de 0x2dc06e86070bd6 0x256c045852b12f2)) (q (w 0x1dd442986031292 0xbc06d8f34816f 0x2b1458a841f02d2 0x14a447783e70106) (w 0x175c25585990ca6 0x137c0ee89330bb6 0x214c30189490bea 0x22c29589790eea))) (q (q (w 0x231a045c95b016e 0x22c4c740dd8106 0x2c92045c0b70c76 0x252404580b78276) (w 0xb3e3ba88530c06 0x7f417fc15718b1 0x22e04582cf11de 0xb3e2c48577002d)) (q (w 0x11427ec0410a05 0x15ec2b780168c07 0x14ac30182fe8eeb 0x36ec429460389be) (w 0x162c28188770a62 0x4ec26f89091342 0x214a3c9c041008a 0x14145d98815815a)))))) (q (q (q (q (q (w 0x23bc0228793118f 0x8223c9c60312f2 0x25e43c98dbd102a 0x180e47785050c06) (w 0x27843c9ccc3131d 0x14c45d98ccd076e 0xbbc0568e5b10a6 0x137c28281dd0412)) (q (w 0x22c30188ef130a 0x114724481592b6 0x1145a7490d8082 0xe7c4a449318082) (w 0x243442989310a5a 0x205402288c71212 0xe7e4ad808b11de 0x13f629584df09f9))) (q (q (w 0x313c3fd85c50811 0x140c2bd856f023e 0x14ac26f84fd0412 0x234c68887928413) (w 0x17042bd851889fb 0x26140ee84fd0b8a 0x82402283b70a56 0x22c301839f12f2)) (q (w 0xcd42ee420992b6 0x158c6398792873f 0x7743c944fd930a 0x8e431b4603930a) (w 0x1934248849d0872 0x1ec428c860318e6 0x234c3d083cd09fa 0x1141db84df03ba)))) (q (q (q (w 0x1fec1758f0e89fb 0x14a413082650816 0x86c59d85d10416 0x113c22988e90f26) (w 0x13f4296852b07c2 0xedc4c284df03ba 0x86c7874453808a 0x39c105826104ca)) (q (w 0x149420587fb19fa 0x13fc02284df11a6 0x26140ee879308a6 0x256c0458209076e) (w 0x13fe3c9898489fb 0x36f44298b1b08a5 0x256c02284fd0276 0x38ba229c2090116))) (q (q (w 0x12fc62781690276 0x13f626f8431096a 0x14661308a371d55 0x10a428c8d090415) (w 0x214c3fd84fd0802 0x1ac01b80a70126 0x2682214c65f09be 0xfec25f8c4f0aea)) (q (w 0x197c21484370876 0x256c045820908a6 0x1fec09d84088853 0x175c47981650b32) (w 0x313c2de89091cb6 0x1042c5858710ee 0x15d4281897901e6 0x137c0ee89a10afa))))) (q (q (q (q (w 0x256c04584530852 0xcde52083368813 0x1762214c41b0bb5 0x187c3e784150b3e) (w 0x36c6188ea10e9e 0xf04214816b02d2 0xd2c6438e430776 0x26644c784ff0bda)) (q (w 0x2cea1ddc9851266 0x242220ac1f905fe 0xeec10d8415066e 0x214c113850503ba) (w 0x25e429689490a62 0x22c10484090a56 0x9ec1d1408b92b6 0x138c68442098502))) (q (q (w 0xcde00489a08503 0x22e4ad808b12d6 0x38aa1ddc4650795 0x14f45a344098b82) (w 0x114e200885e882b 0x29a227ec3d514ed 0x11b458e44ff8c9e 0x13dc640806f0106)) (q (w 0x594612816b0356 0x196c53441ab8206 0x39c1d8446d8a72 0x19ac26540418082) (w 0x322a073c54f0ba6 0x250c0b545198e7a 0x16f67a083a08a9f 0x164a301c16b1071)))) (q (q (q (w 0x5a3c9c44f08b2 0x6223d0c7b107f6 0xaec06147b18242 0x54c0a788088577) (w 0x1ccc3278aaa902b 0x189429248c7920e 0x1bdc18883170dba 0x241c3998c1d1556)) (q (w 0xc4646384df0a5e 0x378c5dd85cb0379 0x6f648387330622 0x6f447c8009120d) (w 0x2e143fe81b4837b 0x972188c58d0af2 0x217460a8839149a 0x23dc236831111ea))) (q (q (w 0x235448381bd13b2 0x15e40da41bd8cca 0x13b423689d884bb 0x2c22188c8f5120e) (w 0x23d448386258e7e 0x29a2188c31111ee 0x2b2c2ec46658cba 0x231e00881348ffb)) (q (w 0x2422469cdad1999 0x9720dec1bd159a 0x2e5440e425d8b1a 0x12dc26181b491d3) (w 0x241c2c2854e91e7 0x5bc41c83110106 0x23ec14d81bd11f6 0x199214dc907037a)))))))) (q (q (q (q (q (q (q (w 0x6f447d89070a6a 0x30f2188c29b11aa 0x235418889d90cba 0x6f447d89070536) (w 0xa6e32786e2837b 0x377a188c40b1b4d 0xbb4078454f8a72 0xbb62b586dc81e3)) (q (w 0x103a2b5c67d0791 0xaea332cd3b1c1e 0x1c43a742bb8942 0x1447b490d80f2) (w 0x24c629b854311f2 0x23a24eccabf11f5 0x2e842f185e10bca 0x14ec6b245e193b2))) (q (q (w 0x17862f089068bc7 0x32624ecc3b909ed 0x26e44d84a4d87d6 0x123e249848f14ef) (w 0x29ca249c67f0791 0x250c6fd4ac9857a 0x23ea58dc9011072 0x39b44844b1d8ae2)) (q (w 0x1e845fb81c69643 0x10d2594c5811142 0x90411f843b1912 0x12fc39d83cf046e) (w 0x8fe5398b20846f 0x22843d08c130369 0x10d611f887e8483 0x202408a84090391)))) (q (q (q (w 0x27f441385dd0482 0x1944174832f046e 0x228469c82d70a76 0x2e844938815014e) (w 0x283c19342378cf6 0xf9c30f820d0483 0x209e5d0853b0a4a 0x21fc44d823f11f5)) (q (w 0x2e843288827102a 0x1b5c2f585f111fe 0x19ec11b8a450db2 0x19b211bc2bd0ca2) (w 0xe044848715034e 0x19ec1d08e6d0bae 0x23ec5c0881c834f 0x235415e8ba1034e))) (q (q (w 0x23fc36b86d9067a 0x19ec3288a450be2 0x10d20d3c1bd046e 0x16145944237857a) (w 0x3ab458e853311d2 0xb5c11b8ba111f6 0x2e720d3c651034e 0x206211bc1a7132e)) (q (w 0x2b2c11b423f8d1a 0x265c47d8e6d1212 0x35ba0d3c651034e 0x113c72c4237813a) (w 0x19b640e88fa886b 0x2e841fd85d31d39 0x2e841fd866d0e1e 0x24242e38b9c902b))))) (q (q (q (q (w 0x20565d08599102a 0x1a3463e8cdf1211 0x100447f83e71396 0x205433681a711fa) (w 0x205643f8ba107f6 0x1af2413c58111f5 0x274415e87c7047e 0x2d8a11fcae114e6)) (q (w 0x323425183b70196 0x36dc33b86a9102e 0x335443f838b047e 0x191446a88ff0bda) (w 0x1614683885d0cbe 0x6d423f85c50afa 0x104c2828901104e 0x2c7440a81a711fa))) (q (q (w 0x14cc75688e90992 0x19b2065cba111f6 0x23ec06589090b7e 0x8dc4a186028197) (w 0x139c23b843300d6 0x228469d8521036a 0x23dc2f08ba1102a 0x1645b7423f9a3e)) (q (w 0x350464389cb179a 0x20e42ed8cb715ea 0x347c47b823f0a76 0x31f434680cb1202) (w 0x371447f85ed1742 0x69c47e87350dee 0x32a0d3c25d1212 0x69e0d385990bae)))) (q (q (q (w 0x32a11fcacb0195 0x1ff20d3c1a7159a 0x1a7463e425d996e 0x180c11f89088c07) (w 0x2c5c06585d7034e 0x173463e40cb8196 0x2e346c941a78d3a 0x3aa11fcd9b0f4a)) (q (w 0xe243cf40eb8c76 0x122c38e87170de2 0x169c25387f5083a 0x24044788c610cf2) (w 0x9fc12e80cb11ea 0x23d465f8d9b0bf6 0x122c20e425d8196 0x122e2d384a70e2e))) (q (q (w 0x2b5412e86c91575 0x97606588f511fa 0x5d629481750a41 0x1574301ccbf1b25) (w 0x176c24184ab1536 0x23dc56a855d8bae 0x23c440e88fb1a3e 0x1c5e47e80cb11ea)) (q (w 0x29323fac5a70c01 0x13dc30f84d709aa 0x8723fecd9509e6 0x17a210ec5f10c82) (w 0x102c29248158bc2 0xbac0ab8322902f 0x24c1ff8edc904f 0x23a60948bee90bb)))))) (q (q (q (q (q (w 0x241a493c57d120d 0x241a507c8f50196 0x55426f8ddb1a3e 0x2b3447d4a458a62) (w 0x644634a4d924e 0x17042e281b4918f 0x2b2e2538d36836b 0x31ba4fdc9fb1b45)) (q (w 0x3a7a566c3d51a9a 0x2bd62f68c191c86 0x1bca58ec1051e39 0x5343f646f38902) (w 0xa1c6cc4b2182a2 0x2ca61238287869a 0x2cd6421810110cd 0x28525a3c61119b1))) (q (q (w 0xb0c50ac13d0282 0x2d561ce83a302d2 0x2d8e09e81410e9d 0x35e2202c40519ed) (w 0x295a5c2c63f0be2 0x32b405d827109d2 0x1d6a52bc8cf16ba 0x2ea617183090632)) (q (w 0x1fc4171867d14ad 0x18fc2f884051a62 0xae4193463f970a 0x103252bc2210a26) (w 0x12645c2c02117d6 0x139c00c85f10c6a 0xc541844bc589d2 0x8218ac2e3069a)))) (q (q (q (w 0x11e41ef834d96ba 0x269c180860b0c12 0x1b4c00985f101de 0x13a407684e709c6) (w 0xc545e2863281db 0x3b62f880e901da 0xc9c24c81571709 0x1c0400c86350c66)) (q (w 0xb8c07686dd06aa 0x11e41a640ef8be2 0xc0c217860b0c12 0x2ea408f80e5134e) (w 0xd44380835501de 0x17c407686dd06ae 0x35e413840ed85c6 0x3b400f85f10442))) (q (q (w 0x9c4181877281df 0xb8c0728a570646 0x17c407780ed003e 0x1824149830c81cb) (w 0x96413843018402 0x3b407780e50602 0x39617185f1003e 0x80c698842f1785)) (q (w 0x9c42758bd081db 0x10bc33f8459061a 0x80c6988609081a 0xa8430340ef8022) (w 0xa862f884050cf6 0xa843f680071001 0x2a04186431581ca 0x34c45b5842f14ae))))) (q (q (q (q (w 0xb8c2f883150406 0x7541fe43158656 0x19ec1d78606869b 0xd3418a80ed0542) (w 0x3b607282e30be2 0xa864ad8005133d 0x233a18ac7af112d 0x3bc1d84357869a)) (q (w 0x18c428981d70446 0x39417185f10c66 0x10bc20283ae81df 0x804180860b0086) (w 0x10e07282e30be2 0xd5436e856509d5 0x88c31a8067064e 0x1fc407282e30be2))) (q (q (w 0x10c13880ed01ca 0x1b742b2801681db 0xf6c18683510d32 0x80c698860b085e) (w 0xb8c2f8827101da 0x1032076c04301de 0x18d403383b11a62 0x3b411086a514ae)) (q (w 0x3bc07282e30be2 0x22f404240ed86ae 0x386c24a801c810b 0xc9c1aa86dd09c2) (w 0xb8c317840d00ce 0x17c46568d7904e2 0x19e34c80ed010a 0x3be3058aeb075d)))) (q (q (q (w 0xc06101867b0fe1 0x19c31a822301de 0x3b404285f101ca 0x88c0778cab0c0e) (w 0x3942f880670c6a 0x3ba033c0ed010a 0x18c411183b10406 0x21407285f10c66)) (q (w 0x19ec31f408581da 0x21403383d30c0e 0x1742033c5f101da 0x117422b8f2710be) (w 0xf4c5bb852d18e6 0x17c42028d310802 0x216033850501ca 0x2edc402820d0e95))) (q (q (w 0x1f841d887e91766 0x7740fd82031956 0x17c403380e501de 0x31d46864085810a) (w 0x2140eb826d069a 0xb8c03384df0dba 0x102c67b40858be2 0xf6c34c801681db)) (q (w 0xc0430340ef875e 0x9c456880ef0c16 0x18c458082210086 0x21407282e30c6a) (w 0x3be2f8806701da 0xf6c00b8ad1154d 0x10c1d882030c16 0x3b404280e505c6))))))) (q (q (q (q (q (q (w 0x19c07784070be2 0x7545ab8df28087 0x3bc2008043002a 0x17c403380ed010a) (w 0x19e2728aa48087 0x21610183db0c19 0xc32021c63b0085 0x2f72072c20106ee)) (q (w 0x3be1718af71416 0x88642080071085 0x88e46e800711bd 0x2412180ce1b0c0d) (w 0x1447c434d9262 0x259a1aac8f7120a 0x231a1edc957000e 0x103627085030aee))) (q (q (w 0x2862217c3bd1535 0x1b5c281449585d2 0x1ab405480351afa 0x19142188437099a) (w 0x47c0dc40a98a8a 0x124e1e984928373 0x1d3a274c0091cf9 0xff2275cc251dae)) (q (w 0x140e33d83c917d2 0x5400f8e871379 0x194430445138036 0x76c0ea85658cf6) (w 0x154c69e894083b7 0x22c446786f70c17 0x22c2289c6270a26 0x27a44008df50c16)))) (q (q (q (w 0x6c00a801f0dee 0x2f6472089ca8c17 0x3be426b8f2c8c5f 0x1e43bf87870e92) (w 0x15ec488463180e2 0x15f44dd463f8ade 0x1ab62be8d868d4b 0x1023a5c1551e2d)) (q (w 0x4ac0dc404183aa 0x1dce39a877a8373 0x114a3bdc4e51e29 0x173424744538a66) (w 0x5be0b7834c891f 0x7fa1a6c7350f99 0x150c2af41ff8e66 0x1cce2e68a768abf))) (q (q (w 0x69225ec6510979 0x75c22541a588c2 0x3be3f580ee8897 0x29721d5c3ab17fd) (w 0x166451e47cd81ee 0x217e6ed8d5c8fd7 0x29ea482c08316a9 0xab4061493182ba)) (q (w 0x1462067c0d7019e 0x42448342ad8992 0xf3c2b549bb90a2 0x1cf437e8b9a8ad7) (w 0x676175819c937b 0x289250cca2517e1 0x28e45564a3d8a26 0x2abc15486329473))))) (q (q (q (q (w 0xf3c0d242a98da2 0x184422980eb0ada 0x114e1308bc0834b 0x295e1d883b31a31) (w 0x257c52ec007129d 0x29ee13a85fc94ef 0x23d2552c1551415 0x171c6f54aa797ca)) (q (w 0x2c063278df095a3 0x2584003800912a1 0x1e5e3cb827096ab 0x1e5a5bbc159064d) (w 0x23723cbc6d905d2 0x18825c2c8ed0012 0x107a153c29f054e 0x25a21ddc4210776))) (q (q (w 0x14dc5cdc959000a 0x123c2f44ba98a86 0x2f0e56289469783 0x25625e2c8a50739) (w 0x184e4b488ed0c26 0x23b430985410609 0x23b419888ed1036 0x184e1998d60860b)) (q (w 0x225a3d8c09d0f61 0x11dc683481b94e6 0x134455d4bd18862 0x440ad80ee97a7) (w 0x3cc0adcd770026 0xfe40de82e3065a 0xc144a382271306 0x256429a896901ce)))) (q (q (q (w 0x25545d643f98a82 0x6f41fc8043131a 0x25a426980e7128e 0xfe62a089590a6a) (w 0x21440848bc30609 0x15044ac83f901ce 0x6f43358be287f3 0xc144a385d31a9e)) (q (w 0x260c1fc80e710a2 0x14d62bf887489a7 0x19ac5f189070202 0xfe407388510ba6) (w 0x2142269c4d312b2 0x251c18280e7158a 0x19ac14d40e789a6 0x39e2e983f901ce))) (q (q (w 0x152c2e9866b0dc5 0xe72073c0e70cb6 0x263214dc3a104ee 0x38745cd43059366) (w 0x29c0b8836f1326 0x5544b443f99752 0x34024c9c00509a7 0x10ac28d4b9b8a76)) (q (w 0x39c141442b8436 0x49c08b87f08507 0x13ca3efc7df0a37 0x2744b24ba981e6) (w 0xa0c28b897692cb 0x21444dd81648507 0x20ec1f74be585de 0xd3c229827097d3)))))) (q (q (q (q (q (w 0xb9c3ad8a0115ee 0x28243f842e789c6 0xb9c171883b1696 0x256419a8be9119e) (w 0x1914208434f8506 0x23a436d8b8e8eb7 0x28261f7818a91d3 0x2fae04a80890fe1)) (q (w 0xba438084e11b61 0x32b45ae82710176 0x15ac24985f1119e 0x15b408780388927) (w 0x1fc201cc9770a66 0x3722087c153029e 0x157c5df456d82ba 0xfbc0a88b4b1caa))) (q (q (w 0x22dc46780ef05c6 0xcac4bb857f0256 0x6444748a088abf 0x25dc2a187018256) (w 0x2cdc4154a098656 0x157c4d08a09038a 0x157e44b897711da 0x2b844d08f4b1361)) (q (w 0x233c2f3845313e2 0xd741a789690b8a 0x62c1fc819093e3 0x17147028db913e2) (w 0xd3c4b48bb309be 0x15fc19588970abe 0x15bc4ce857b0176 0x4ac4bb80e70a86)))) (q (q (q (w 0x5746e487008323 0x374c45f896487f3 0x5746e4812b031a 0x28040d682e68abf) (w 0x335c75485d885cf 0x2bdc1738a0b17d6 0x157c6e482e3031a 0x644095815d119e)) (q (w 0x292406842e787f2 0x114c6d780c308e6 0x2fcc0d687930392 0x304472a8cab06ba) (w 0xb8c0a6815115be 0x174c0958be907de 0xb9c0b881730322 0xd744d442e787f2))) (q (q (w 0x26842b682e31e52 0x2e8c2d2830487f3 0x282c51288970276 0x6444678c6907f2) (w 0x14c44b48547128e 0x15b41718af705ce 0xeac3cc43058256 0xe1c16185a5004a)) (q (w 0xe8c44b813b07de 0x23b419f8a0b073a 0xc141a7837f07f2 0xb8c7948af706ba) (w 0x14c44a389690ada 0x4ac0c882e70a8e 0x26320c8c8cf132a 0x1fc40248bb90ffa))))) (q (q (q (q (w 0x3bc73b80f3022e 0x8344678aa5132a 0xa0c4b481550646 0xb9e171819112b2) (w 0xb8c0938117140d 0x39a46648b8a860b 0x20ac2cc80a31aca 0x176c2528db70bae)) (q (w 0x14ec0aa88cf11da 0x5543ef85dc869f 0x6444ac828312d2 0xe041738947069e) (w 0x55417183210646 0x6444ac828312d2 0xb9c66f89a085cf 0xdfe66b85d6869f))) (q (q (w 0xa0c4b48155073d 0x27aa1cfc19112b2 0x14ec08b87f10806 0x25a4093810f066a) (w 0xe7c0c889590506 0xd3e19a834e873f 0xcd40c6893506dd 0xeae0c889591326)) (q (w 0x25dc1a7c34f112d 0x25a41d583ef8a6e 0xeae0c889590506 0x14dc0c68239104d) (w 0x43c3f8834f12ee 0xa0c4b483ab03f2 0x8e60c88959066a 0x54c04783ef0319)))) (q (q (q (w 0x256414189690472 0x105211cc3350322 0x256414189690cba 0x8e611c899d0322) (w 0xa0c4b48d3d15a1 0x49c08b87f101e6 0x6444ac823902fe 0x2dba1a7c34f12ee)) (q (w 0xee41df89ab0b72 0x26841c584f709e6 0x1240798995069e 0x6444ac839f128e) (w 0x49c08b87f1112e 0xb9c4bb434f8472 0x43c1a7818f0a6e 0x45c1b78335024e))) (q (q (w 0x256414189690472 0x135c64c43ab8322 0x13dc3fa83bf89aa 0x25dc1d589a11752) (w 0x1241a7818f0a6e 0x45c087836f0fe2 0x251c11c80f3024e 0x25a44ca8335073e)) (q (w 0x43e0c889590506 0x8e627b83bf09e5 0x61c5f58ea90bb5 0x26543fa823901e6) (w 0x54c02480191342 0x25644a3828312d2 0x1740c743358322 0x54c19a89770a6e))))))))) (q (q (q (q (q (q (q (q (w 0x6444ac828312d2 0x54c29d8e3c80bb 0xa0c4b4805d066b 0x5746e4819112b2) (w 0xd3e31d898280bb 0x146c6e4815517b9 0xa0c4b4815d00ba 0xb9a02ec19112b2)) (q (w 0x25dc173c15d1b92 0x139c5e7436f80ba 0x6221cfc537029e 0x259429b89ed0a36) (w 0x25a402e836f073e 0x5540c889590506 0x6444ac828312d2 0x256414184d28757))) (q (q (w 0x2c6479043bf8322 0xefc5e786d30b8e 0x25a402e836f0a6e 0xfbe0c889590506) (w 0x2ac6ad80851305 0x624763806b17d6 0xeac4a3839f021e 0x2ed41f38bcf0dae)) (q (w 0x10241f780bb08fa 0x14dc02e85c7077e 0x6444ac828312d2 0x2f3c2688ba906de) (w 0x25a429b805d077e 0xdbc0c889590506 0x2ae3a8898280bb 0x20ac0e2837f12ed)))) (q (q (q (w 0x225c4d08a73058e 0x17447682e706df 0xc1407742e7821e 0xdbc1df8bb51b92) (w 0x233c17389770a6e 0x2564141896902ba 0x43c02e88ed0322 0x43e2c2886680bb)) (q (w 0x25744b48ac50206 0x17d46a788f9015a 0x5944c8816a8323 0x20e41f68b1085cf) (w 0x243473f842086df 0x1a543fb87f90f52 0xefe5d089068757 0x3d021f7cc550b79))) (q (q (w 0xb5448e43f998aa 0x100c0518efe882b 0x38cc01b8a5489a7 0x193c53840378dae) (w 0x146e625811289af 0x11d61c08add08e9 0x18022afc59b0e09 0x2cc595456d8b42)) (q (w 0x166e07089f68167 0xaf42528ad90bf5 0x2b5443f8a73083a 0x17ac1f3840111ea) (w 0x293447b8633143e 0x16862fa86470436 0x21fc48384690cd9 0x11a62d0868d0d32))))) (q (q (q (q (w 0x55c1758ad3064d 0x7dc404827109ce 0x241a2d0c8a103fa 0x87412c85a107fa) (w 0x191c23488fd0be2 0x242417988f90436 0x23f40658502843b 0x9664848a4d120e)) (q (w 0x3cf42178cbf18c1 0x20c5638481196e 0x32c47a8ad5144e 0x235412c85f5120e) (w 0x23c452688f7043a 0x171473c421d9212 0x2074179c40704b3 0x241c10e88391742))) (q (q (w 0x29bc2cd446991f6 0xedc6e68d1b04e6 0x33ac61a875d07fa 0x1844478890119aa) (w 0x17d406588f5044e 0x11a448488f704ba 0x29141df4469920e 0x87441c84690b37)) (q (w 0x9742a8879688d3 0x23dc48488a10c8e 0x2e840aa8e53148a 0x235410e88391426) (w 0x63212ec90708d2 0x102c404809b1cea 0x284c0aa8d6d1626 0x11a446a821b027e)))) (q (q (q (w 0x20e412e88fb02de 0x1c9a09fc3bf043a 0x1b2469f416f8802 0x5ac79680790c62) (w 0x4fc2f78906843b 0x1a0c2f086bc84bb 0xaf434b89070e6a 0x9741c08a3d0742)) (q (w 0x69c40e413f827e 0x8f4775425d920e 0x1b6c52f86b10642 0x10242918a3711e6) (w 0x4fc0aa85371cf2 0x276458d423d84c2 0x20742c2847f1286 0x98648380cb11ea))) (q (q (w 0x8f612e8b69047a 0x8f611e8743120d 0x18341be824305b1 0x271c5d586bd0c0e) (w 0x13c455d83b715aa 0x74c0e0881d1632 0x32c75688f5102a 0x1b4c26886d7120e)) (q (w 0x14dc204852311e6 0x98411e85d302aa 0x9dc3778b828197 0x2b8438d8c530e3a) (w 0x74e1c588f114e6 0x8f61f38f511471 0x6d4484846303a5 0x23fc06585990b8e)))))) (q (q (q (q (q (w 0x5047af40cb827e 0x1f3c486816b02d2 0x2e720dacc39089a 0x32945d541d38196) (w 0x1cd43b787170702 0x242448386f7034e 0x23ec0e985990b56 0x13b40de83550196)) (q (w 0x33ac56581b48197 0x4844f241b5984e 0x32e065887e837b 0x74e0658a4d11ed) (w 0x32c41c859b11ed 0x241c0d38d1e8487 0x23dc0e9890911f2 0x574507836f0196))) (q (q (w 0x4fc47f88fb0486 0xa5c14e8620827f 0x23da0e9c2a70742 0x32e09f80cb124e) (w 0x1d4a09fc1430a1d 0xc411a424383a6 0x32f464d40318056 0x7b631881ec84bb)) (q (w 0x18a130cb6f09e9 0x1d2c4d340638936 0x1d0c517427795be 0xb662e48b90854f) (w 0x12dc39782870d79 0x16041ac85c90d3a 0x22d433d8bab0ae2 0x17bc4b043558dee)))) (q (q (q (w 0x15c42c0835886df 0x170c2e4835886fb 0x102e0c8894a877f 0x972234c11f195d) (w 0x297212ec4010a66 0xd4413845518012 0x10fe21f892a86a3 0x205a2cdcacd086d)) (q (w 0x22dc06545a182a6 0x5e40b888e88b7b 0x5e61718ef482e3 0x17764b4828312b1) (w 0x38aa097c12f1381 0xffc21845e18b96 0x5ac33885da87ff 0x120e24185da8c63))) (q (q (w 0x2d3a336ccd318c9 0x171c50c46719b72 0xfec2e284a28d63 0x1c16002895a8e03) (w 0xedc70f471792d6 0x219c00288648e4f 0xd640028d268ebb 0x35341d884308fbf)) (q (w 0x10c23fec15902ae 0x1e8400e8021075e 0x14cc5fe87fd0812 0x2dcc20487a09013) (w 0x7240ac53302ae 0x14cc0ac877b137e 0x205e60580ca8ef7 0x14a240ec05d10a1))))) (q (q (q (q (w 0x23344ae48398f42 0x22862a8895e90ff 0x140a45bc1051e61 0x26ba0d7c1af085a) (w 0x3b54745442d86be 0x23363aa88bf99aa 0x514562810501ee 0x2564297896911ab)) (q (w 0x23a64ca892f06e6 0x251c24985390bb9 0x23b4199885111d2 0x32c0b18d911bd2) (w 0x28cc4d0863d0086 0x14e46a948f18be2 0x124c20285dd075e 0x10161ab863d0be2))) (q (q (w 0x21d44ac85770601 0x1a640418b3306e6 0x18240228405128e 0x35f447886ab0c0e) (w 0x10c065863d0be2 0x14f42ee440591da 0x10aa249cb43167a 0xcc4748842b8f2e)) (q (w 0x1abc2498851080a 0x32b46be835711e2 0x10aa1abc5f10c7a 0xcc432b86af1436) (w 0x10162f8863d195a 0x2142215c16d1081 0x3a640d744938926 0x3a421abc04306ae)))) (q (q (q (w 0xc642924405880a 0x195e07389768c7b 0x2cca0d7c043035d 0x6bc32b46ab8106) (w 0x101475241af86ae 0x1ad449b41af835e 0x1a8c203873286af 0x2da45b68cda880b)) (q (w 0x1c43346b583a2 0x353c49c479790ca 0x88c4af82211296 0x218c6a7886a91e3) (w 0x23d66a7898291e7 0x222247bc0ad0195 0x11b432b48f995c2 0x211247dcd4f1276))) (q (q (w 0x23ee32188fb168a 0x14bc534866b1555 0x6bc4b688fb129a 0x1c14148fb8c86) (w 0x253400486568507 0x23ee47d895d0506 0x23ec4708e990cad 0x2d4c71b866a91f7)) (q (w 0x190c47d80cb065a 0xd5e1ab894a8cd7 0x257c49c8d4f1085 0x160c2b9801691f7) (w 0x25246a7885291fb 0x23c247fc8ef130a 0x306c07380cb005a 0x6bc19983311be2))))))) (q (q (q (q (q (q (w 0x190c3a28b531b82 0x2212073c66b16ce 0x18f2335c87d1a9e 0x2562189c0e70626) (w 0x260c47684931a9e 0x23fc66f866a8c7b 0x19ae6a7889d0516 0x19ae335837311c5)) (q (w 0x2a52480ccdf1061 0x241e1de80cb0bd6 0x1a645298ebb1285 0x20dc42389071afa) (w 0xccc0b180e70cd6 0x190c5a980cb1af6 0x15e4749466b835e 0x18a61ae8628920f))) (q (q (w 0x1a6420389f30c6d 0x20c5998865120e 0x19ac215894f11ba 0x58c6f3852f0c7a) (w 0x6bc3218b530196 0x19ae67385d68c7b 0x24dc456828b11fe 0xccc0b18de70a5e)) (q (w 0x190c5a980cb1af6 0x1be247fc0e7035e 0x23fc4a346f986ba 0xb449c463d8c7a) (w 0xd7447c48ff928e 0x24262c5886691f3 0x210c48ec0831666 0x2d4c065802d11be)))) (q (q (q (w 0x35ec19981630c86 0x23a647480ca924f 0x23b42498b2d12d1 0x18f42aa88ff124e) (w 0x190c5a980e70ba6 0x35ec1998de702c6 0x252c084866c82c7 0xb4110819912be)) (q (w 0x58c58485390bba 0x2d4c06580e7035e 0x35ec1998de70c86 0x13e402a8e0c82c7) (w 0x1eac45f44f98106 0x1a6420386368aab 0xb8c098815a8c7b 0x1abc76083b082b7))) (q (q (w 0x190c6be892101da 0xcc4413816301ce 0x1abe3218b4481db 0x3dc0828dcf09f1) (w 0x13e604181e502d6 0xb3c666811d0fe1 0x137c18983110c7a 0x21d44ac8b5b0a5e)) (q (w 0x20c0658b331a9e 0x6bc4c18643015a 0x251c4b486af10a2 0xc4e07381630e7e) (w 0x376440d82bd1d81 0x3b441386d913fa 0xc4c47683310436 0x1cfc32188cf12d2))))) (q (q (q (q (w 0x39c41480ed82c6 0x4ec01280d48627 0x1ad423480ef1aee 0x6bc30882e302b6) (w 0x2cf449785a30e72 0x14142ee831301ce 0x1cfc4a3864301da 0x23b437488e902c6)) (q (w 0x251c32184930626 0x3832012c1630e7e 0x7943e68ac5020a 0x514012832d0196) (w 0x124c18988ed0106 0x18444c1892f128e 0x58c39f8643035e 0x19242ee402581da))) (q (q (w 0x58c39f832d1712 0x133441540d5804a 0x2c34035807d1992 0x1cfc321849311da) (w 0x94759853902c6 0x17744ac80d50196 0x2a206ac1630e7e 0x10041888dd1159a)) (q (w 0x2cf40b180e70a0a 0x190c54283310a8a 0x58c39f89688153 0x29b401280d50152) (w 0x1ff44f0402581ce 0x58c0128ae88153 0x35622f896a804b 0x6240de80890765)))) (q (q (q (w 0x3b61678ccc81cf 0x372a0adc0071111 0x2444341638d46 0x32a167c007035f) (w 0x305c06543118ce2 0x236c1de88dc8627 0x124e1b089f688bf 0x190e47e869b0761)) (q (w 0x238a324c0171ce1 0x257a056c96d015a 0x1744294440b8816 0x192600e86488ce3) (w 0x1abe2ee8539128d 0x1ad62a2852f1271 0x1ad449b85391295 0x1abc2a289468d6b))) (q (q (w 0x17a40e085948d5f 0x21323fec459089e 0x315c065481b87aa 0x26c424c8a789053) (w 0x3044065484d8b9a 0x1b841c78dfa91d3 0x20dc473885b180a 0x1b863228e0a871f)) (q (w 0x2e1247ec3fb1c49 0x19141564921800a 0x4c609880ca855b 0x2e54493c5810731) (w 0x1a7c701872a9257 0x25965f180ca926b 0x1992091c1230195 0x254a22cc4590b96)))))) (q (q (q (q (q (w 0x363a332c9950012 0xc0c12749918202 0xdd406543038496 0x7ce0f980ca86eb) (w 0x32a183c3070195 0x269c065430b8616 0xc2618480ca9327 0x32a196c32d0195)) (q (w 0xc34065412b8256 0xc3e18780ca861b 0x32a09ac2ef0269 0xbbc09c412d825a) (w 0x46e08d80ca8273 0x32a08bc1170195 0x49c065411f823e 0x4ce09980ca824f))) (q (q (w 0x32a0fcc1f90195 0xcac06543298652 0xb8e17180ca8657 0x32a172c2e50195) (w 0x7ec065437186e2 0x80610080ca83f7 0x32a101c2030195 0xbbc19e49a7938a)) (q (w 0x8161778204867b 0x32a105c2ef0415 0xddc065437986f2 0x26a651080ca86ef) (w 0x32a4d5ca870195 0x2b9406549af9546 0x27065a980ca9363 0x32a4e2cbaf0195)))) (q (q (q (w 0xa2406549c79766 0x276657b80ca8513 0x32a4f0cb4b0195 0x2f7406549e59502) (w 0x27b65ef80ca93d7 0x32a4f8cbd70195 0x2e3c06549f39792 0x20ee41d80ca9413)) (q (w 0x32a507cc010195 0x31b40654a1b9976 0x144628880ca943f 0x32a4e1c9c30195) (w 0x31a406542b5856a 0x7460e880ca9443 0x32a513cd1d0195 0x2b8c0654a2f9aaa))) (q (q (w 0x28de6fc80ca9467 0x32a51cce010195 0x230c0654a459b4a 0x1dde3bb80ca9187) (w 0x38ca451c8a30195 0x33fc0654a4985de 0x95612a80ca949b 0x32a52aca890195)) (q (w 0x359c0654a5d9c3a 0x29e61778dcc94e3 0x36fa540ccfd0195 0x3b140654a8785de) (w 0x2a5656f80ca9513 0x32a551cbcb0195 0x3844065499b9336 0x250e1778942954b))))) (q (q (q (q (w 0x32a555cb3b0195 0xbbc2ab4abb9de2 0x234646880ca8aaf 0x32a569c2ef1761) (w 0x3c0654ad59a62 0x12f625e80ca801f 0x32a283c5070195 0xbbc5f041ff83fe)) (q (w 0xb6177802c95b3 0x333a56ecf290195 0xa040654adf85de 0x280650080ca8503) (w 0x32a469c2ef11a5 0xbbc4dd4ae39a26 0x3be07780ca9377 0x32a042c0850195))) (q (q (w 0xbbc20640e581ca 0x6e60dc80ca881b 0x32a463c2ef118d 0x399406540438086) (w 0x17602e80ca95cb 0xda57bccf50195 0xc14065403785de 0x9de13b80ca860b)) (q (w 0x32a0bcc1790195 0x20740654a6394c6 0x5c60b880ca903b 0x110a234c4690195) (w 0xbbc47f444385de 0x2b605680ca85df 0x2be2065c3030195 0xac01484f50d9a)))) (q (q (q (w 0xcbc3a581868053 0x4344bf82fc8057 0x23fe0908ce48607 0x2eaa4bfc6190775) (w 0x252a438c64f10e2 0x11c43074af98b16 0x18da238c67d0d82 0x1a8c36886d714fa)) (q (w 0x18de20385cd19f2 0x331a0adc15b110d 0x171c6d546a38a66 0x264e195899294fb) (w 0x1eac1ce86170ce9 0x1d3c5158cdc9623 0xe1433a87991dae 0xe7430b8cd5184a))) (q (q (w 0x189c52b88049627 0x205600f88149637 0x15ec05d84df1701 0x1e82595c57d0ade) (w 0x29ea59bc5710b02 0x172c394427b84f6 0x10c47b46fd8dfa 0x29c60e28a7094f7)) (q (w 0xc2a59dc5c71781 0x1d744394b4381e6 0x19f43288606968b 0x24244b44607879e) (w 0x7ec307467d86ce 0x165c21d46598cb2 0x16144b44b4b8ca2 0x2e9a5a9c36710ce)))))))) (q (q (q (q (q (q (q (w 0xcee4b489670676 0x257c49c8f131d29 0x5746c689ff1ad2 0x2584199833b11be) (w 0xcce4b48967004a 0x240c3a881dd1685 0x257c414894b05c6 0x2d2437589391b1a)) (q (w 0x25a44b3873f0666 0xe741c082768667 0xcee171830884ef 0x3b644ae87431755) (w 0x26ac10089f11546 0xcec09389690e96 0x257219dc35d116a 0xcec13b46eb99be))) (q (q (w 0xcee5b78b5884ef 0x23623b8c1250ee1 0x1ed445e82370a8e 0x11cc25a86489053) (w 0x20a63da84e11052 0x10ec21880910761 0x15d42ed86b8916b 0x104c2fa8091003a)) (q (w 0x12d423984a509da 0x1ed427e8651116a 0xf4c2a38829117a 0x164c05385568d73) (w 0xec422e83b5086e 0x22d423984c90d72 0x27143b884fd0ca2 0x22f43da85471052)))) (q (q (q (w 0x19ec18044fd87a6 0x2112180c593139e 0x13f42abc5db02d6 0x3cc26484a500d6) (w 0x12d418084e11baa 0x10dc21884730992 0x36c235cc65107a6 0x13842b38dd50082)) (q (w 0x10445c3856b0b26 0x1ae428280090f26 0x15d418040418ba6 0x22bc32885870823) (w 0x159c52588508acf 0x13f41e987ad01e6 0x210a3b8c5d30ca2 0x1043b88b351496))) (q (q (w 0x10632884fd07a6 0x25dc3b8c57d10fd 0x3cc57647b58082 0x20cc45e83b11bfe) (w 0x375235cc6b90f6a 0xf4c04f8035006e 0xdc35c8850806f 0x13f43b887b51066)) (q (w 0x25da35cc0410ca2 0x10435c8b2b0ace 0x159e3a28b088083 0x24c30388330b25) (w 0x375428584430dae 0x10400888c7081a 0x10632884fd07a6 0x29241d984b510b9))))) (q (q (q (q (w 0xf4c45e84e30c92 0x12d41ff440d8ca2 0x292c40343ff803a 0x3754079811d100a) (w 0xffc2bf84fd081a 0x194402085890aee 0xdc5a5411d87a6 0xf4c0208577023a)) (q (w 0x2b5422b40378ca2 0x15dc36b864907fe 0x22f409885891baa 0xf4c01b82810ca2) (w 0x10c426483008083 0x22f41d8845108ae 0xf4c01b82810ca2 0x12fc69740418082))) (q (q (w 0x1b5c4e1411d87fe 0x474020430195aa 0x194401b830107a6 0x4762ed88448083) (w 0x176c41180df11c1 0x15bc27e84a5023a 0x34bc2668dd501e6 0x22f4328830108ba)) (q (w 0x13841e980370502 0x1acc065411d8082 0x17c034811d0cb2 0x22f4180845d1a5e) (w 0x1042708dd50502 0x1a61e98651006e 0x10dc03584a50aad 0x3cc2b784fd00d2)))) (q (q (q (w 0x117469784e11baa 0xa0445e83010082 0xde1e98651006e 0x25da020c58b0821) (w 0x14b455f806990fe 0x1a2065c0370a7e 0x47601b853f0a5a 0x1cd435b849d0081)) (q (w 0xf4c33d85870ed6 0xc0601b853f0ca2 0x225a1ffca6d12d1 0xffc4d0440d99be) (w 0x104634689d287ff 0x22c218ccdf1111 0x13b41ff8f4f0012 0xf4c01b811d0a5a))) (q (q (w 0xffc180889687ff 0xc044b48d710196 0x14b408e83ff0196 0x28943954037806e) (w 0xb9c76b87c48197 0x7fe19681fe823b 0x23b2173c1551a55 0x1443ac43018afa)) (q (w 0x10de100830c87ff 0x23bc221ccdf10f9 0x87e10f8b76893b 0x237c271c1a71a59) (w 0x238424e88ed1242 0x2fe419643018602 0x35a443e858b10b6 0xc0618088eb0a5e)))))) (q (q (q (q (q (w 0x23b418084e311dd 0x23b400488de8603 0x16475843018602 0x138e1af8dee893b) (w 0x12ba285c5371ac9 0x2b0418d45578216 0x316c14b826e8b27 0xe84208871884df)) (q (w 0x2374241838e8823 0x1b2471f438f8602 0x1eec5b184f102d2 0x1f3c6fd81071ebe) (w 0xa0c46f4483889a 0xc0446e8b010c0f 0x237c71189888c93 0x196618088dd000a))) (q (q (w 0x23b432c8f5b11dd 0x8e232cc64911d6 0x30140b2816b009a 0xc0446e88e7106e) (w 0x16042b8839908fe 0x23a2359c8db11da 0x2cec3f086db02e6 0x1cdc1cf884d1632)) (q (w 0x171429b8e0516e2 0x1b4c24c81748d6f 0xaf45d5867b0d7a 0x17142f2887d14e6) (w 0x237c2c085710732 0x24ac18088dd000a 0x1446f85370ae2 0x1d0c477830111ba)))) (q (q (q (w 0xd741b386b30d6e 0x16042b883990cb2 0x23ac00288df11da 0xc0446e885b0c92) (w 0x80c186417590f2 0x139c0ab85288c93 0x19ec49a89e48cb3 0x176c25287351756)) (q (w 0x1bdc0ba88e1113a 0x19bc46e46b391da 0x69c1cc46b78602 0x216c35cc5790b1a) (w 0x237c47686b30d6e 0x1ace18088dd0506 0x238235bc6870471 0x23bc0ba876b8886))) (q (q (w 0x41c3dd41758d66 0x1ace27884f308ca 0x214306810b0595 0x163c3f0847d08ee) (w 0x17846878ebd0dae 0x237429d81551aca 0x1644111885b02ea 0x164c42d40858602)) (q (w 0x12f418088dd180a 0x22742eb8599010a 0x164422188ef02ea 0x23b2042c3010ba6) (w 0x23bc04282238d72 0x2a6418640858886 0x21437a88de8597 0xc0414188dc810b))))) (q (q (q (q (w 0x301467783988887 0x23b42c285810ae2 0x110c46f830111ba 0x20dc0ba808511c2) (w 0x1f841eb8e088b23 0xe6425989bf029e 0x22742c08571166e 0x23842c888c50a66)) (q (w 0x5d422188df010a 0x12fc225408591da 0x32742e686d7139e 0x14ec3858d3b1de6) (w 0x20620bac6450802 0x1f043fb83998d2a 0x12a465c8c270f52 0x23942f685db196e))) (q (q (w 0x239c66f88ef02ea 0x238c18088dd11ae 0x112e2098505010a 0x32dc2428c270fa9) (w 0x237446b88e70bb6 0x238c47285ed0602 0x5d44774485810a 0x104c2258cdf090a)) (q (w 0x88c477417590fa 0x2382111c87d19be 0x88e47682230b0a 0x112e3d0869d0e65) (w 0xe741d182991a15 0x12a677e8902890b 0x14a2259c5711255 0x356a18cc6390632)))) (q (q (q (w 0x181a25fc4230902 0x88e18088dd0446 0x26fc4768571124d 0x20dc60281650276) (w 0x237c111830111ba 0x26fc49345918886 0x55422188df0ae2 0x23b42c8844311be)) (q (w 0x23b42e38a0e8b23 0x216c44e88ef1e32 0x117c22188df0446 0xc0446e808511c6) (w 0x40c10e46078b22 0x5cc622870c843b 0xd7421783130cee 0x12cc43e838b15c2))) (q (q (w 0x3c6410e88370a6e 0x236c22f860711da 0x21447188d70b22 0x88c42d830111ba) (w 0x15720b9c44311be 0x238c46b88db08be 0x21618088dd010a 0x237c2eb8175071d)) (q (w 0x238404282230886 0x1d0c476408582e6 0x23b20b9c76b010a 0x2140b988ef0e6a) (w 0x5ce2c08c4e810b 0x1c3436985df0a41 0x3b0c4a1884082eb 0x7640ea830c8447))))))) (q (q (q (q (q (w 0x5400d8457026e 0x2bcc4984137803e 0x1646ad4301907e 0x1d641e3438f809e) (w 0x110e58288cc878f 0x97222fcb29063d 0x2aec042425d8c8a 0x19142668eaa8967)) (q (w 0x107401383fe8abb 0x6d444b40278846 0x256c003896a87ff 0x1824368870c800f) (w 0x164633d864f0e7e 0x23c455e835d095d 0x1b8c4a5854b0212 0xccc42189c1187a))) (q (q (w 0x152e74c873f0dbe 0x196c49c857d0815 0x3a64042854b0c9e 0x152e36f83331086) (w 0x23c22efc0571861 0x196c47b8939123a 0x89c2a5895d0c9e 0x152e36f83331086)) (q (w 0xccc421858b0815 0x252a205c5f50dbe 0xccc42181091612 0x3192303c9390dbe) (w 0x258c2bc835908fe 0x1b8c35a86070b1a 0x219c205873f0a96 0x1b7c199884306ce)))) (q (q (q (w 0x21c41428a788817 0x1cfc0128d030b22 0xa14205895e850b 0xa16113854b06ba) (w 0x2be459a440b85fa 0x2c5422145918212 0xccc2c888428c0f 0x102e20585918dbe)) (q (w 0x183c27d84af1295 0x102c0ee8ea70cf6 0x1cfc37182850b22 0x152c4e0854b044e) (w 0x3a6404242858e7e 0x21a142c2850817 0xaa043c14b0006 0x1d7c4b5402b8142))) (q (q (w 0x13ee444874306aa 0x17e22a5c32b04ed 0x12dc444838b1592 0x13ec5d5837d0dda) (w 0x1d0c1aa867b12d6 0x1af433b842e86ab 0x2b2461d86991272 0xd544af8743096e)) (q (w 0x2dbc1a3844689f7 0x2b845398e4315ea 0x17b448989631872 0x161424f8032888f) (w 0x111c42181c50f66 0x2146db81e11042 0x24e41e283c30cbe 0x1a0c3d285fd191a))))) (w 0xe2c23f844f0cee 0x17b43a184b71592 0xd544af84fb16aa 0x67)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,8120885333),(3,1144053407936053374),(4,16980287575),(6,2089338281779071533653793546878995),(7,1148557008703864884),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(18,2040039),(19,123615616863447787264712722),(20,3136185197056112009221),(21,51083019525953786267861078),(22,1139537709519003701),(24,37936372719621),(25,42041642874722098206952683269304000543),(27,15369674953),(28,623991906020733453529196306528),(30,548888),(32,76473118411322970798145740),(33,15504023604),(42,40134791864327),(46,16912687156),(48,9408668234492650209430),(49,126457260597391),(50,7969822193993922060423),(51,1139534965237276850),(52,15034138720),(66,1376296),(67,46196027622608639522112334557918339078),(69,139649050722388),(82,10773348932546904498180),(84,4706091021635264689054720682377348),(85,1135032456127782932),(86,68917036616038603588796441),(89,7674624745370176069774),(91,83018027180057),(92,88255274419400942389723140),(93,138553096519884),(94,1153058409174278357),(100,29139809837073),(101,9445881521099196694690),(103,62871743399174749788635270),(105,101166210342935),(106,139652339056725),(110,67103316034363521415585817),(111,22541666254865),(112,8523726907),(114,9335083923479846879284),(115,35893435875760034625076810092987433105),(117,127008962699471),(118,564565947767651439914572292244),(119,101165137297460),(120,7748474768760792842387),(125,702645110458007573),(135,1139534415144861724),(136,69823804758733514997424190),(137,207993875794555023565875363844),(139,84122639949876),(141,86321663205428),(142,15089828501749435277337),(143,117107988783156),(145,86321931657268),(147,84122639835188),(149,117108257234996),(150,86321663090740),(151,7969952822025367298181),(152,117108525670452),(153,117107988668468),(154,5756068780064155664437),(155,64080706238388212627341364),(156,7822122130718134927413),(159,423386198426509337),(162,47833654960135),(163,69823015288879),(164,954848891433025589),(173,139102583947294),(177,9445881510652964102334),(182,136903425990740),(183,631419546256445735178121560214),(184,64382088985431893978685492),(185,9372085523859866501246),(186,5192923327529631395941616193077409),(188,117108995465268),(200,64681257979041852273532953),(204,876630),(206,986374640124461203),(210,1040457423105220809),(211,140204712845519),(212,364833902961049620),(213,3689731653698337349657),(215,139094060072990),(218,32040113270984077713072153),(220,959348643239198744),(222,65287897924442826694860933),(225,8301940153461960220805),(229,1153061709319610556),(230,224307217989731),(231,15302434965),(232,136901949448244),(233,6912786479),(237,139103590490275),(243,454917444138770437),(244,55528894341140),(245,77380661420770396583018518),(246,137488200764293678839769704129879313817604),(247,10773348923201055662084),(248,88255274414892394825711620),(249,95119098552372),(252,92919806599220),(253,125905424130100),(255,1148557009911824436),(256,125905692565556),(257,125905155432500),(258,774711505958502453),(259,1026915284316102788),(260,892973),(261,1026915284114505781),(265,1324083581899038726),(266,1324114368627269641),(270,2048733841840902489892577561780249),(271,968378385436106887),(272,1139528367697231896),(273,954848893110493205),(274,1035923583082487942),(283,7785431311701242953865),(284,3911092592480604028934),(285,8264843990133075779605),(286,5192920850440737649993286297641061),(287,2089338282686061077824832543465538),(288,97867676172336),(289,14352044327536079355948),(298,7859258841833204129844),(300,1013428127551504537),(301,1040491),(302,8781690634309627207881),(303,32038784983802034472189980),(304,262468980880201815603684622340),(305,136347495702615),(309,15089828501747556081668),(311,572017632728195119),(312,102266259734690),(315,8449572657244570042420),(317,55531914272813),(320,972894630654926900),(321,712789),(322,139104932773974),(323,105016045478050),(324,9445872477611964604468),(325,1148557008771539106),(328,1139536614974103716),(330,76471494859125663271723153),(333,507949),(336,1144050659022061655),(339,9335124485567065891024),(340,631425288912419899384035377314),(342,1148544913673625776),(345,13825794191),(346,1139542110049198132),(347,5704802357),(349,16040190086),(352,4161134609),(357,6936777502614121644084),(359,16979255326),(364,9445881507353825239200),(368,569520428118590073068315631753),(369,1466420),(370,12550823988),(371,1148541614467752089),(374,1017936126030790834),(375,8523359642335434047541),(376,122105418761066291059302436),(377,1040455223410811033),(383,1144032512986611838),(384,60452489789385339562532936),(385,46733271146501),(386,7342632892738548441140),(387,846777896962129972),(388,846777896961998900),(389,828760198978109492),(390,846774597487591476),(391,846777896022474804),(392,534855084593248318369779728436),(393,6936804489577269592116),(394,138546988638233),(396,589329282504851994332410462393),(397,46732801359901),(404,12416524340),(405,12416393268),(406,16711622708),(409,117658012811350),(410,7933005276386017091719),(411,139652271947863),(412,136904768757973),(413,17614319677993487670919285338238140420),(414,1116994423688986677),(416,69825297096763),(420,131402847543397),(421,6913040431),(422,1148557007093473442),(423,138554103357540),(424,1130507421997170850),(426,1139536614907363414),(427,1121513969188143188),(428,981902380337037398),(437,2150098844208105591414070947512326),(438,69826370846779),(439,9408979005958091751510),(440,139100906020916),(441,382846104058011673),(442,103915459944500),(443,139100905906228),(444,139100905775156),(446,1139534415145844822),(447,17047715937),(455,454910296507867143),(460,7424169089927089231643979087937582),(461,684616966375604248),(463,1148541614467260563),(466,80273342496835),(469,171520758116752772064172798264754435203090),(471,887298196832829572),(472,896305396087570564),(473,950348591616016516),(474,124804368744580),(477,97926681115942210632744964),(479,9408852910117939150934),(483,207996898847158495410928009220),(484,129757876101316),(485,11953940565911115702276),(493,1139547059529613432),(495,954875284611965060),(496,1026932878649892996),(497,1026937276696404100),(498,1026937276964839556),(500,12752191651),(503,262468980437353843852358967321),(507,12027664488512367419398),(508,262468980437421397846769524761),(510,139103724937380),(511,76166237782361162430038041),(514,9445881510652360188111),(516,1013430327178879126),(517,16980582440),(518,16912474209),(519,1035941177416278150),(520,8707908152262191431742),(522,102266460979345),(531,712771),(532,53331213459465),(533,136903425425432),(534,46733204037657),(535,59380406591561),(536,117656267792470),(538,139653010940109),(539,8449455560357066211380),(542,1148557009844371508),(543,16644776003),(544,1148557005885292701),(545,314468808947915308549084954630),(546,7637744768020833730696),(548,1013431976379195590),(549,5192928273849290303295560460345506),(550,15053020595190753755202),(552,923326993851793540),(553,138551150108828),(554,12130544221903226470881691335905116169),(555,932334193106534532),(556,9408875425917187055816),(557,9408974512256620175567),(558,986377388634980484),(559,467996952005378106702003716232),(560,119860593524899),(564,1135024214086041652),(566,139104932782281),(568,9445777926760680521892),(570,1153052362061488319),(577,144296839413387454565124582110704982810649),(578,32040260759361126771359750),(579,53332622827535),(581,4686022487208381456452),(583,9445881502405955821775),(585,2150158270771006118243476835762205),(586,105015374389413),(590,32039153918680209994088487),(596,3726625148994394234933),(599,46733271146516),(601,125906698272808),(606,77078356084374783311233076),(607,3726625152293264719880),(613,140754200232089),(617,4381532849361518494536726897410193),(619,140204444524760),(622,58830785126470),(625,3959857172),(628,1139480530552258585),(629,119989097627480888392753170),(636,3763590694734844469273),(637,5132021626031995955047044362182687),(638,125908377215129),(639,139104932896984),(640,47832312782867),(641,1139537714687410376),(643,9408978992212787609652),(645,1013431976379170969),(646,250089278182088114108220383238),(648,9408960999258379182132),(649,2089123),(650,76775349870719781553152165),(651,16912228439),(652,9408884439714115485872),(653,14457058349899221552708891417581240324),(654,8265145763751085457574),(655,125351506649129),(666,138553566339100),(676,1121514519010779269),(677,1031441972680376372),(679,140204444410057),(680,139103522553943),(681,1139500321626857493),(682,314468809833471633322032930857),(683,46733271146525),(685,52232909922324),(686,8781690621112198930577),(687,53332421566534),(690,1139536614974365860),(691,136904298897609),(692,76775054659769705311027350),(693,127008962617545),(694,53332153065545),(713,46732801187860),(715,119860794826885),(717,4706091021635264702561671072465032),(720,8523368657784918974599),(726,8264573738419761782809),(727,124807321944214),(729,572013783363952671),(734,9408969982263881269300),(735,140204712927439),(743,9445881522748061950049),(750,16913187028),(751,25994524856627063637032964),(752,1148538315999994006),(753,999917328870744217),(759,140204712976574),(761,15436906723),(763,9371648634557662142485),(764,77379960255384546129690686),(768,53332622827593),(769,32946364882313732575215653),(771,2576128494084365708467333092286482),(773,140204712419353),(777,140204444491929),(778,454892702174257172),(779,3020234781),(785,138548935122997),(786,139104932765897),(787,1335320),(788,116560917160020),(791,13503584172140067930182),(792,65289410742128091542528020),(795,1148545463832207567),(798,1044962121573064870),(799,1117016416941883512),(801,8301962684104816435334),(804,8449455560355388366900),(805,9371846778641910538260),(810,1153058409174278345),(811,16913473632),(812,122060220711059),(817,9150634525732254580777),(818,7181361236),(819,140204712640609),(821,109959686398024),(822,3911164660520807768084),(823,5704687645),(824,628941247846620404402334777494),(825,32038674262801896899411984),(826,1819524075560099884),(828,200118431744044),(830,963887424017506357),(835,14647097636781151133702),(837,1135037413527748780),(841,1648378493358686254),(842,1648386740299874350),(845,123708883837075),(848,9372022469615852839038),(849,70126220946838673564442760),(850,139103322095700),(851,1144045712428351662),(853,328791912607883289),(854,139102516789344),(855,138555176984648),(856,9445881507353757843618),(857,2150183033198901398154780416213017),(859,982956430863109539381197053958),(880,1071983719337238694),(883,53332622827537),(885,1008923972798693407),(889,56630687965263),(892,109963847393352),(894,1153061708313092311),(896,71939388270291888180371598),(897,1144052860663316666),(898,1144030862041358423),(899,70125556787483128968192145),(904,4685972948162437439538),(907,1144031967324389497),(911,9482775003198496850098),(912,140754200207513),(913,140204444418201),(914,564566552341255224669725327508),(915,1062977070776754213),(925,125907840344228),(928,101165136601139),(932,1751936540138848260),(933,84122774044758),(934,1769950938648330244),(935,1787965337157812228),(936,55531042054164),(937,1751958533056086060),(938,1823994134176776196),(939,3318039),(940,1842008532686258180),(941,8597146621932096512134),(942,963886878959804444),(944,3318025),(945,136347965653089),(946,360328106927792153),(947,981897982155915292),(948,103366442377268),(950,56631425687559),(951,140204712902846),(952,139102583955552),(953,140204712624301),(954,123709354000517),(955,689132665597231156),(957,1013428127350202503),(958,3318043),(960,3219749),(961,3252517),(962,9408956494009484279928),(964,3350821),(966,3252519),(967,633902378470176563581578346652),(969,138553499181212),(970,1769972931565568044),(971,1139528367697264668),(972,1783483730447679532),(973,963853893275656326),(974,1819512527466643500),(975,1842030525603495980),(976,8043748802220925706402),(978,486445391383535689),(979,262472305868950137102397882384),(981,14942340130748496445506),(982,1031442526463664276),(983,69824827088921),(984,65289410570969868984828037),(988,138552894742660),(990,3318085),(993,3252551),(994,15089733919008555704326),(995,3318087),(997,69822255232231323395088406),(998,29139474259987),(999,14610298737421724516418),(1000,1148544913942175945),(1001,12064648055249806393410),(1003,1819524075560075308),(1005,130303201681506),(1006,80273342496875),(1007,8043744303019680432249),(1009,1026900988382969956),(1010,4021732516278267396127),(1012,900800198816596040),(1013,532363184033769196465056374879),(1014,954843394345042004),(1016,138548264091780),(1018,69825498570825),(1021,1143994578694602878),(1022,5192920848324896140774745310879897),(1024,963850593599782998),(1025,1035908187637710950),(1026,684627416702812184),(1027,1008886589873487968),(1028,574472188238806583025547362436),(1032,1040449724912705683),(1033,657604719426961424),(1034,1013428127350202515),(1035,77380587633839737316589620),(1036,98531513046213137300832328),(1037,4706088545755149238312969694134405),(1038,16911859736),(1043,118209849376915),(1050,119989687954832939647385604),(1052,549711271832923659125763883158),(1053,92918665748532),(1054,54429382639636),(1061,1144031958868131871),(1067,9408960992110882447510),(1068,139099160346652),(1071,4665489063924366819391797042790548),(1072,454900949786730537),(1079,382846104057880593),(1087,139103255052384),(1089,80273342496798),(1097,5704417299),(1101,1031448023216103557),(1103,6510207049),(1104,139103523487844),(1105,1148557008569606196),(1106,138548934582325),(1107,626467785877943291241995747504),(1108,2150098844208105591415719610859524),(1109,1062977067220328529),(1113,1121522215793655977),(1115,2150158270771006118239077379776518),(1117,1153061709319487663),(1119,1819524075560017961),(1121,1153058408234164276),(1122,8449622213886123122823),(1124,127007486189734),(1128,1139511871331786804),(1129,37887379407770423859072113561675268149),(1130,314468809722768645383208116249),(1140,846777896961876020),(1145,564561109960881122918252380185),(1146,76170738733865353620037657),(1147,8412152194057900466201),(1148,117660428787798),(1149,564565342824865011926733070377),(1150,65289927291497307480203399),(1151,59243416400322270162124933),(1152,83571407331352),(1153,55531042054180),(1154,262465353659949041510424715268),(1155,1139527267782991956),(1156,1139528367763800092),(1158,14647043593583743614985),(1160,1117012568181407864),(1162,574473094970082794893888102536),(1164,574469467638996422422275620996),(1166,626462345268452126863758008345),(1169,212947752088533837111462404116),(1170,828744798835220500),(1172,101167016362044),(1174,1116972980930379896),(1178,9445881521099062771887),(1184,16778936483),(1185,702645110458195989),(1194,138548666359831),(1202,140754200231988),(1209,262463237855234218180017823750),(1215,6571775565405392154013883672100868),(1216,463910897015136263),(1220,1148557008301646014),(1224,29140078272537),(1225,104463873523764),(1227,1139536614907257008),(1229,139098758258740),(1233,463922444504809545),(1234,46732801155094),(1235,9261238419633185267764),(1236,1139511871331794996),(1237,103366442385460),(1238,436896997308620825),(1239,1139511871331672116),(1240,136900204724276),(1241,463922444504735766),(1242,1076464776492998806),(1243,1071984270166614182),(1244,1153061708313116883),(1245,1134990674685763605),(1246,140203236532443),(1247,1013428127551529110),(1248,140754200363060),(1251,968391031027605556),(1252,130306355789908),(1253,60480052568134),(1254,977347095474798616),(1256,1819512527667970077),(1258,138544303775764),(1259,977365238222061640),(1260,828760199582089268),(1261,977365238222078024),(1262,1012666085185398941849200246788),(1263,1139538264443338948),(1264,76169374120717993496444980),(1265,633902376145341804362129260566),(1266,1139514621251829812),(1267,1153061709319864508),(1268,1139490979067232343),(1269,1144015470489403444),(1270,77380661434328480975437876),(1271,136904298799288),(1272,9408668234492180348980),(1273,101166815035444),(1274,81918515552281),(1275,262470492037476332793191841836),(1276,1144053407868239900),(1277,9408965499556988289186),(1278,968375086901174407),(1280,959370087072161844),(1281,62870046267194771252543621),(1282,7933005284632488460420),(1283,7342632901535245418628),(1284,65288783462737805420044340),(1285,9408668237791386419350),(1286,454889953395154949),(1287,1148557008099885108),(1288,3726571094801937383449),(1289,101715093651496),(1290,262463237929012188375112933380),(1291,463926291520200745),(1292,1153061707238965410),(1293,140204712501300),(1294,262463237560018752958403493892),(1295,103365100077108),(1296,64382089098034530724585524),(1297,828758550046228540),(1298,140200551743650),(1299,1026922426577354792),(1300,1153058409375506633),(1301,14942159953224739758086),(1302,69825498669118),(1303,65289410679057909309022260),(1304,116010826121366),(1305,1031425481348718644),(1306,46733808001044),(1307,636377652609994393283309281332),(1308,968358592548855860),(1309,69824827088918),(1310,17114325164),(1311,12349366422),(1312,91263022112793),(1313,29140413816852),(1314,8449437545957482864692),(1315,1013398437112283152),(1318,968391031362986036),(1319,1121512867863625752),(1320,65288783381671362859958405),(1321,3726625148993387438100),(1322,101166076821556),(1323,65289927088808932613865604),(1324,8560262140434176311432),(1325,8560262144832491298952),(1326,65289927187891973176582196),(1327,1153052362061512877),(1328,1135032463845400645),(1329,136904768684084),(1330,16980295843),(1331,1116962534629744669),(1332,139104932921560),(1333,270245116378251269),(1334,8523620439),(1335,274854729019115366590001463342),(1336,68010047175509187411091508),(1337,8523218975),(1338,4685968450061643268132),(1339,1139536064413335652),(1341,8522832658500157775897),(1342,9445881507353758081184),(1343,2150190453584585897409895756611588),(1344,7859209280796557885492),(1345,454892702644117542),(1346,1121523864859910328),(1347,954848892909838389),(1348,96217536315444),(1349,141303956013140),(1350,684616968859017240),(1351,1139547059462455416),(1352,9335097462319832735908),(1353,1139534964633067667),(1354,125904350126132),(1355,69825498578975),(1357,59380406591556),(1358,1148538315932745878),(1359,1639365795270721604),(1360,122060220833945),(1361,76473819184907197804101684),(1362,91269733990452),(1363,9187491968584946090036),(1364,1135016514014601241),(1365,127004935634996),(1366,77380550686333686760734924),(1367,1148555905367113890),(1368,47830836387848),(1369,391853302507364377),(1370,9371513490831155994649),(1371,360328107062009881),(1372,10133643272),(1373,125906699231284),(1374,9335174023512558469308),(1377,46732801245204),(1378,40134926082068),(1379,328801260268757017),(1380,11879309343),(1381,53331616145439),(1382,8523364153085176357026),(1383,22541666271249),(1384,9408852906269715611783),(1385,7379400237759766896661),(1387,55531847458893),(1388,75264081897717704300724277),(1389,10133643284),(1390,7859159753297231028276),(1391,851272699623800885),(1392,8523317279),(1393,1148557008368713780),(1394,101166211055668),(1395,900805695904481333),(1396,17249017982),(1397,8560320698775009263749),(1398,9194119188),(1399,1139538264443338916),(1400,382843355278901268),(1401,7379400274594278998037),(1402,17614360282423148789742580149585592324),(1403,1130504672546816052),(1405,71333560125763489279221905),(1406,3800421132488487018521),(1407,9445746393866841956512),(1408,136904567431383),(1409,108307600261140),(1410,29139809804293),(1411,139104932921528),(1412,140754200207561),(1413,1153049061915754605),(1414,46732801155080),(1415,1139534415010627612),(1416,2576128490155799620174094239342621),(1417,314468809722737116886476234777),(1418,463893304023654407),(1419,1826913),(1421,7969961794035753451544),(1422,14499438108649850052614),(1423,1153061709319880894),(1424,954847243776589908),(1425,725163654659670032),(1426,40134926082070),(1427,900767759061950487),(1429,123709488275657),(1430,1134954939752456217),(1431,1135017063098949657),(1432,137454121820307),(1433,29139004497928),(1435,9335065929424181977250),(1436,69827176357919),(1438,136904768659609),(1439,9371648620261259255829),(1440,4026867729),(1442,1117010369560412188),(1443,2555838656236901012812690897838146),(1444,136901614051380),(1445,69219046926241691201503365),(1446,4685936913317500280857),(1447,972895731307806868),(1448,1139538264174731440),(1449,1013427569674395701),(1450,139103657705574),(1451,127558718431395),(1453,1121523864994226360),(1455,495452589698629654),(1456,58830650515497),(1457,14647012049144898576388),(1458,1153058408905744568),(1460,17047216301),(1461,117657945956485),(1464,1148557009174143191),(1465,118761685827731),(1466,454910296507842580),(1468,954810955395702807),(1469,1062975421307985957),(1470,688320655260561283149612597257),(1471,50033617788953),(1472,1013428127752904905),(1478,55531042127949),(1481,69521536649080877033783430),(1482,9445746394417134690464),(1483,1121524414547656776),(1484,65289410679057909577621637),(1485,8523395679382079217814),(1487,576949881743031782161312530582),(1490,116011832107030),(1493,1153060609606852796),(1494,463918595878494230),(1499,127008962560166),(1501,1153061709319626942),(1502,1126026365982359730),(1505,1135017060011810836),(1506,138548934590517),(1507,68916815426303685291212965),(1510,60480052568102),(1511,9408852906269715611798),(1512,70126110225840185393356998),(1513,116005255422025),(1514,101167016493119),(1516,56631627399206),(1517,463926292795432998),(1522,1134990674685763606),(1523,954848893111279751),(1525,1134991228535971977),(1526,572017632728301606),(1528,9445881505702812680354),(1529,125355601207437),(1530,3557163037),(1532,69822545387549),(1533,2048766033420227578026672261546020),(1534,8560302678328783478946),(1537,9371972920119111884869),(1539,4021732515179024228398),(1540,63777626147688221615734916),(1542,436900845800972297),(1543,968391031363502228),(1546,382846103252607001),(1548,56631627227183),(1550,1153058408234655928),(1551,1153061709319749822),(1552,123708883886237),(1553,1130522268155822230),(1554,22541934731269),(1555,6510305311),(1556,77380661366794279854874822),(1557,572018182081609791),(1558,1148554809278390456),(1559,46731995848709),(1560,25994340227052891329839108),(1561,1148548762098712766),(1562,8523620443),(1563,59380540940324),(1564,46731324760083),(1567,972895731106521223),(1568,52230829105175),(1569,1040449725517078681),(1570,9261238420729274294334),(1571,1819512527466668073),(1572,65289669037080275546341511),(1574,3726625152843020312601),(1575,1144034165945630846),(1576,463918595274121235),(1578,14647097636780345909273),(1581,69827176046639),(1582,696387),(1583,454903699236659205),(1584,4021795574921199894572),(1585,10847149439983603220503),(1587,486444287844851717),(1589,999917329072046230),(1591,1040449725718405270),(1592,8523309085),(1593,1040453574143418569),(1594,140203236565158),(1595,9335034403677772824780),(1596,999917329072070806),(1597,4899495977),(1599,8264848494286016135264),(1600,46730922090515),(1601,69520835587228885514125462),(1603,56631426293839),(1606,59380540940356),(1608,8523218991),(1609,51682885181459),(1610,8523702366),(1611,8523595835),(1612,262470492295739760873408970758),(1614,1148544913740849353),(1615,56631627014151),(1616,628938526951513701686440427536),(1617,40133852299281),(1618,1548350),(1619,8523317307),(1620,207993875794555024665588318212),(1621,108312969494662),(1624,1148545463832068262),(1625,91820294217736),(1626,1139533865322020892),(1627,55531042119757),(1628,3154370577),(1630,1022439175701061830),(1631,6107603012),(1632,71939646596776410226475208),(1633,56631627382820),(1634,9445881510651621875888),(1637,138001461330070),(1640,1153060608197230779),(1642,8523210793),(1647,8523620383),(1648,122408425186410819356295234),(1649,119688342092277903713206338),(1650,59243416400319521383055493),(1652,25841275027464),(1653,6510190665),(1654,1148554809748152533),(1655,8302003220902125445140),(1656,1139536614974365892),(1657,262473817321282477578944626716),(1660,9408884439714182652111),(1661,1148554807667523737),(1665,140204712960188),(1666,8560262138234951311495),(1669,262473816140686350512724017158),(1671,999917878962102407),(1672,69823657410009289765077124),(1674,1139527817135456284),(1675,9445881522748464136354),(1681,65289853509024612403519621),(1682,14646949005897947717653),(1684,463924642991120452),(1685,1148541614467752086),(1689,7969930299079227113481),(1690,1035942826683719814),(1696,55531041660933),(1697,140204444393673),(1698,981897982156275784),(1699,10939785279),(1700,53332622778385),(1701,30528992849413294539522084),(1702,968382232652865668),(1703,3726625148993387438105),(1704,1148554809278374072),(1707,9445872504002122948784),(1708,137453383622819),(1709,454910296508121096),(1711,569520428118590078569229238409),(1713,7969822200040766210183),(1714,999917878962176153),(1717,1677901829),(1718,7969961822626411495577),(1720,6510272543),(1721,569517707998579934010404946054),(1722,9445795938959898312873),(1727,175654130839355399),(1728,14905446626656480796713),(1729,140754200338616),(1730,9335011851584640819224),(1732,3006759),(1733,972895731307823254),(1734,139104932896952),(1735,3557138452),(1737,4021795574921199894565),(1738,6644473876),(1739,1121522215726686392),(1741,454917444139032612),(1742,139102516789276),(1743,9445795942809799827632),(1744,1324083581899038729),(1745,9408965508355497230498),(1747,972895731307823239),(1748,9445746397715736633504),(1753,8449631216137508806790),(1754,46731190542358),(1755,4161085457),(1757,29139004497942),(1758,9371914347487110922366),(1761,139103321096220),(1762,1153061709118496990),(1763,69825498636355),(1768,127007083225174),(1770,8449581680390569533588),(1771,1135033561142566982),(1773,972895731106570390),(1774,972894631259168916),(1775,140204444418249),(1776,628941248031101359237451366550),(1782,1121518367436087431),(1784,136904768757975),(1786,1148557007630540963),(1787,10847149439983603220486),(1789,3911092592480805396500),(1790,1153061707239252158),(1795,8302007728900203028615),(1801,14905541226988002680863),(1802,238717171281338376),(1803,7181492294),(1804,10773348927599706152964),(1808,972895730300797025),(1811,9445881511201579065520),(1812,569519521424225367597751271558),(1813,999919528296767638),(1814,986407080079573087),(1816,130299040931876),(1818,8560302678878136598664),(1820,4161183773),(1825,463926293533237255),(1827,140204444549304),(1830,1148557009912447198),(1831,40134926172177),(1832,139103321096259),(1835,9408852905719624155286),(1838,1035941177416278183),(1839,139102515650588),(1840,125358554259588),(1841,9150125540348877152281),(1845,1753155),(1847,981897982155882520),(1849,4026900521),(1852,1013431976379072665),(1856,136904298913976),(1857,828760191997779988),(1860,118207835963539),(1862,139102515888156),(1863,17046528094),(1867,8781695141205238923414),(1869,725163659088871452),(1870,139653010940110),(1873,454896551270432809),(1877,1071984268623061157),(1879,178283314408939000453610389508),(1880,32038674249289998237229062),(1882,1008926177124515936),(1883,67103352950414751847989380),(1885,1139523965959733272),(1886,122060287959187),(1887,454892702778335252),(1889,954848886466486293),(1893,11953981098307493601284),(1894,657599221734563903),(1895,47830836387860),(1896,14905446626656212295709),(1897,64987179116064012466552977),(1898,1819512527668027438),(1899,47831507476487),(1901,12818227229),(1904,9408979019704268750876),(1905,391842306719981593),(1906,968375086901149849),(1907,7969822190145161552008),(1908,382835107062530056),(1910,65289853400915678338285701),(1911,139098757791774),(1915,1013398437112299536),(1916,14942245541958624911366),(1917,7969961814928219381896),(1919,4381493223491685054086858595696774),(1922,1842030525804879918),(1923,4685936917166730846270),(1924,70125630574459423940616337),(1925,2150190453584401461496005454520324),(1926,29140078370836),(1928,139103590449315),(1929,3800484189480675614761),(1932,46733808017437),(1935,328789163828871193),(1942,454910297112125460),(1945,572024229798355023),(1947,3726625148993857298457),(1948,572013783632502857),(1950,55528357437448),(1952,1783483730783207455),(1955,1139536065150615580),(1956,1139536056761974812),(1958,77380661420840224095264902),(1959,1139536613296603300),(1960,131398552559686),(1967,15089819494548301324294)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2751765 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17b4489823f1271 0x2143e38e1283c3 0x7842098d751032 0x1a3436286ef0de2) (w 0x258c01986bd0bf2 0x12dc564838b08fe 0x13ec5aa85ed0e86 0x1f4a019c35512be)) (q (w 0x323437788190786 0x1a3433b87190f4a 0x17b401986bf0d82 0xe2c56484fb16aa) (w 0x257c3a1891312c6 0xce25b847f06aa 0x252a0f0c5bf06f9 0xdf444480330ee2))) (q (q (w 0x7862e981e112d6 0x21211fc5970865 0x19441f2425184a2 0x7ee0fd8084888f) (w 0x2a2227dc6db0611 0x54c496459182aa 0xb941ad414f829e 0x17c27d852485cb)) (q (w 0xc2202fc153031a 0x22cc042435b8daa 0x23e047808489f7 0x21231cc67f0d79) (w 0x100465e424d849a 0x11d439546b5993a 0x1ae639a897688eb 0x18dc2e58eb508ea)))) (q (q (q (w 0x18de03486d10d2e 0x1b4431b86b91b89 0xef425488608c6f 0x27c2371c0850953) (w 0x1e8237ac1550656 0x3ad2385c5870aea 0xb0c3cf472b8d02 0x3c141ce83a3070a)) (q (w 0x85411a473399aa 0x22a23afc1e51506 0x1341ce89910532 0xd9c0b581650746) (w 0x11f41ac476b8202 0x161c1ac447d8ac6 0x85c22f43598ac6 0x20ec474803513ca))) (q (q (w 0x117e0fc832905c6 0x24e23d4c32d1aa1 0x1b0c67941918322 0x221a3d9cc970e36) (w 0x1eee07d87b58afa 0xdc6188893110d 0x594442806f00ee 0x23dc4408ac502d6)) (q (w 0x221c01b88848f83 0xc341bc80fb164a 0xb3c0ae88f70406 0x16143dd47d381e6) (w 0x220c3e9888b0f77 0xb8c09d815902ae 0x214167888902ba 0x1acc26888388fa7))))) (q (q (q (q (w 0x3d7c22684ab110a 0x221c2cc859d0b4e 0x16342c585d70bb6 0x222443d88811122) (w 0x22640ee8b15059e 0xde44518579143e 0x222c2fa80f3010a 0x2dea3eac15d0f76)) (q (w 0x1db458a8ac70bd6 0x22145928c3107e2 0x309407a8887006e 0x223c3ea885501f6) (w 0x222c47b8a7b0cf6 0x22040ae87d30f76 0x1f0207dc085059e 0x320461847bb859e))) (q (q (w 0x5940b5806f00ee 0x15f41678881110e 0x21407d87bb1116 0x2a4c13840fb912e) (w 0x26ac55d81f30be6 0x139c4f98aab13ca 0x27f422f888302ae 0xb3c44480fb0652)) (q (w 0x3ee171889710f6 0x17cc36e80e91811 0x23a43b48aab1546 0x7cc55d82e30612) (w 0x3cc56d83291356 0x3a617183290612 0x117c2838ae105fd 0x144c1ca42cf86ba)))) (q (q (q (w 0x27ca133c26707d2 0xdc413389e5059e 0x288a074c32901d2 0x2400342cf8652) (w 0x117e42583e98f5e 0x3a4532835d0a0e 0x2bd41e28cc28a0f 0x252c1b0836914e6)) (q (w 0x46c5008b5510ce 0x200455582cf01b2 0xc24474815d0f36 0xca44d581dd05c6) (w 0x6642838abb1142 0x2f9a06cc0e91226 0x337c43f85850ee2 0x364171830902ba))) (q (q (w 0x36607485070652 0x2aac3868e3116a9 0x59443f813b0e86 0x36413886fb19be) (w 0x26ac0f981dd14ca 0xb8c194830901e6 0x3a42838abb1142 0x25ac56d806081b3)) (q (w 0x26ac0f98a6501b2 0xb8c194830901e6 0x3cc76780e90a0e 0xb8c19485070612) (w 0x158c3408c7680c3 0x1cd450789e71776 0x241f48a1b147a 0x2eec23e40d994ca)))))) (q (q (q (q (q (w 0x28f439a8a0f13ce 0xcc4a540e994ca 0x21fc4b5877106fa 0x3a2019c96b19be) (w 0x364019811b9436 0x28f439a88ba8067 0xddc4f2845f01b3 0xce532803306ba)) (q (w 0xb3e2648651054d 0x2cac01b88f712f1 0x3fc482437d8a0a 0xdf44a483c5958a) (w 0x24cc1ae85050332 0x5ca1bec37910ee 0x23dc4bc8571137e 0x17d40d541738a0a))) (q (q (w 0x192c0b2813b02e6 0x21dc1be895b0206 0x184019808515c2 0x25020b9c37906ba) (w 0x262415a89e50a3a 0x1cd43b78b1f01b2 0x5cc0d386f7147a 0x1caa06cc03306ee)) (q (w 0x279c4c485cb11ee 0x28f439a876f1a06 0x5ce2828a1b034e 0x6d4079808b143d) (w 0xc9a0d5c949158a 0x3cc09d8a1f1966 0xad60418ac502d2 0x9c21bec08505c6)))) (q (q (q (w 0x97c112855d067e 0x25cc05f84a10182 0x8c4035806f01a2 0x77425d8085041a) (w 0x31842d887b2817f 0x330c58a846b12e6 0x2fc464896f186e 0x3cc50f81dd17e6)) (q (w 0xaf41c589171172 0xb1c41182bf0586 0x2fe23f808514e6 0x3841fb8bd90d25) (w 0x1d643fc87990f92 0x1dc115813d16c6 0xb0c0b5816500de 0x2fc115ca73057e))) (q (q (w 0x2b448b819908fe 0x141404288f71276 0x16e42d887ce815b 0x253462a8799192e) (w 0x2b475a84630b0e 0x29cc16182bf06fa 0x23dc4bc891715c2 0xcc0b985050332)) (q (w 0x1bc420840ad810a 0x208c62a84cd0f32 0x29cc16182c7057e 0x245c01b8651129a) (w 0xad449d40bf8716 0x2141718979017e 0x242a05fc5050332 0x337c0d542b598f6))))) (q (q (q (q (w 0x1aea0d5c085056a 0x13342c682710d42 0xaf4623882d067e 0x834118822f00fa) (w 0x2c5417f8ef9064e 0x39450f81dd0406 0x57417180f30bee 0x19ec2828199010a)) (q (w 0x263c499865103b6 0xfa601b895b0086 0x83464383f70c3d 0x13cc19387c90d92) (w 0x594037813b0eb2 0x30bc61c83e902d6 0xb8c499898f12b6 0x10c0d580370826))) (q (q (w 0x14140cc808502e6 0x19ec05f8cdf0066 0x2140198173015a 0x6c40d48dfa815b) (w 0x17dc6da85d70b52 0x337c4ad88770bb6 0x23dc0d580370af2 0x5cc282819902ba)) (q (w 0x1e6205fc0850066 0xd844a681ab98aa 0x245c2bc88690aea 0x2b8453982c3057e) (w 0x66405680bf12f2 0xcc06c81730a0a 0x2b607d8061010a 0x8aa05fcaf3126d)))) (q (q (q (w 0x252449e8d4508fe 0xc62115c2b5158a 0xc662e28699080e 0xaf46a284c90bf1) (w 0x313c1c58a7306fa 0x5cc3a185710b02 0x2f1a1f4c0850066 0x104634186810cf6)) (q (w 0x1c341f4c6ed07d1 0x1d0c2b8841108bf 0x8ac1be80be8823 0x5742828199010a) (w 0x9c410f8456817f 0x3a2405f80e50406 0x1b4c37d81a11702 0xb8c2b8870d0b0a))) (q (q (w 0x3962278a1f03aa 0x15c42be8585017d 0x21401980d902e6 0x30438040bf80c2) (w 0x71c35482e5102e 0x16145e8819f026e 0xfec5b981750da6 0x2fc57f85331702)) (q (w 0x1d0c2b8857d02ba 0x12dc227803301b2 0xe2c20a85f8817f 0x2b144a489370602) (w 0x1b4c37680f31702 0x33445d5813701ca 0x12dc05f85850cf6 0x5cc2be874302ba))))))) (q (q (q (q (q (q (w 0x184042803301b2 0x19ec1f48baa817f 0x1d0c22f40e58e86 0x13242998d32826f) (w 0x35140b583e50762 0x74010801708c2 0x2b1407281370d02 0x2fc208830d01e6)) (q (w 0x3642b8857d010a 0xce17180610066 0x221a030c12d0c91 0x3664a680bf99be) (w 0x2c7a072c58b120d 0x30c15d83930e6a 0x30e3a585290ba2 0x1fa209bc65313bd))) (q (q (w 0x27a4400853b0dc6 0xd7438641758fc6 0x20040ba8a56833f 0x14c452b417593d2) (w 0x20040ba87ed043f 0x1714230417593d2 0x16043f8422b8b82 0x1fc215dcb2b07ca)) (q (w 0xaee1d782bb03b6 0x1fc2172c10915b5 0xc0665583b515de 0x8ac56383e70891) (w 0x194c04283b707b2 0x1fa41d783010c4e 0x13543d3422b8576 0x233c2a98ca309ea)))) (q (q (q (w 0x118c3b2841f0902 0x20c11587ed07be 0xc0432980850c4e 0xebc1db83a50fba) (w 0x8ae15d87e90ba6 0x8ac1f1857b07c1 0x243f8422b8576 0xc0611588010577)) (q (w 0x193c5ab865507bd 0x1fb400288cb0e8a 0xebc11588010602 0x3182115c3011cc2) (w 0x323413f85ed190e 0x37444018cbf1986 0xf8c1d783b7074a 0x201c1f284630fc6))) (q (q (w 0x1fb2180c7ed0456 0x1d4a180c3010506 0x31843f7859d192e 0x119c2ed437d8cf2) (w 0x9fc1a58c8706fa 0x200c2f68c8d1986 0x1f8c1db83a50fba 0x20041808df50ff6)) (q (w 0xebc467822b100e 0x28b462d8a6e87b3 0x118c6a383a10e32 0x1fa41f086ed0916) (w 0xf643088dd11ab2 0x1fec1db83a50fba 0x201c40083011bea 0xaec1d788cf0456))))) (q (q (q (q (w 0x193c4e043018602 0x2142a98ac487b3 0x76c14886270fd2 0xc0465583b5119e) (w 0x21ea0edc7ed075e 0x29946fa87fb19be 0x201c1d781db119e 0x2ccc42c41db8456)) (q (w 0x201c47b84ed0106 0x3c4431385050afa 0xcf4133422b83b6 0x23dc11588ad08da) (w 0x9b4282857d100e 0x3c44042862702ba 0x24400422b83b6 0x189a115c22b04cf))) (q (q (w 0x189c2a987e9158a 0x15c42c0846084db 0x201a148c62719de 0x200413682910cda) (w 0x8ac3f682830aa6 0x3c443f187dd010a 0x8ae31387f103b6 0x1ac12582bd0481)) (q (w 0x9060b2816b0276 0x3cc2a98c0f1161 0x7540ec865f0482 0x17e2120c1db03ae) (w 0x17ec26782d70cee 0x328c36286c91026 0x1fb42a983bd1e5a 0x1fa42be87431a8e)))) (q (q (q (w 0x1f8c120860b0ff6 0xdf2136c1db1e22 0x10a42fd42918412 0xd2c6438ceb0522) (w 0x92c32388030bda 0x5ac409806b05ae 0x201c0eb81d51946 0x1fec3ee87e904da)) (q (w 0xe9411582410c16 0x1fc40ed8f110fc6 0xca418541d78c4e 0x3cc2a988590202) (w 0x8ac0ea81d903ae 0x1fc453287f10c4e 0x1fc4133821f03ab 0x4d62c5813483af))) (q (q (w 0x3cc0b2813b1c41 0x75c40283b1169e 0x76c2be880703aa 0x76615d88010fe2) (w 0x87e1d983b10a51 0x20140b2813b162e 0x15f440381d503ae 0x8ae15d88010fe2)) (q (w 0x24346718a0f0ff5 0x166410f813b02d2 0x1f742ed84ab0bae 0x1fa42be8807074a) (w 0x201407a81d90a5a 0x20042c5802303ae 0x7543f8822b0576 0x3dc30387fa83b3)))))) (q (q (q (q (q (w 0x2b7c56288031a06 0x183404283c903ba 0xed43ee81370cf6 0x367210fc1db074a) (w 0xd9c6ce422b8202 0x5ac0b2804d090a 0xe943ee821f0fc6 0x75c40281d90456)) (q (w 0x87e3f881d508ae 0x35142968135169d 0xaec40081d9043e 0x115c3f881db03ae) (w 0x4d60ea845108ba 0x4241d881db0c61 0x201c0ea81350fda 0x11746a288050b0a))) (q (q (w 0x1fc40ea845708a2 0x1324576843283af 0x76c1d881d70b1e 0x351440287ed0212) (w 0x115c228845d026a 0x1f7433641d783aa 0xed40ed8cf10fc6 0x1fc409a87ed0212)) (q (w 0x20140eb8533100e 0x117409a8c771a8a 0x1fc40ea845708a2 0x31dc29d8a5683af) (w 0x115c228845d026a 0x2120ecc7f103aa 0x7640eb421f8cbe 0x117422884571a8a)))) (q (q (q (w 0xb943f641d783aa 0xecc1d88525026a 0x11443f8845d18ee 0x5742ac81d508ae) (w 0x174c0eb8413026a 0x30c05941d98dbe 0x204c3f585d5094a 0x19bc72780231646)) (q (w 0x81468187fb19be 0x183404281dd15be 0x76c1da81370cf6 0xa0c63b83b30762) (w 0x1fc40eb81350fda 0x11740ec8e6f0ba6 0x2ce0ea845708a2 0x76473781750fe1))) (q (q (w 0x75422b845108ba 0x6fc01540c38166 0x3f401384ad1026 0x1fcc54f84f501e6) (w 0x2b2c675844d0f56 0x3c6465f80231106 0x2cc3f183bd0186 0x1fb414183a50fba)) (q (w 0x76473781d7026a 0x75422b845108ba 0x14dc4d28804804f 0x171c72b8eb70276) (w 0x117463b83b30762 0x1fb40ea845708a2 0x1fc40138807026a 0xd9c5fc89228057))))) (q (q (q (q (w 0x2cc2c280228167 0x1fec14183a50212 0x1fb401388070056 0xae3f881d7026a) (w 0xac737853714ad 0x4d463b8027100e 0x115c22887f108ba 0x14f452b402783aa)) (q (w 0x4d463b80271222 0x115c22887f108ba 0x353c205402b83aa 0x1fc422e80271222) (w 0x75c0ea845708a2 0xac40281350fda 0x30e09b8ad88057 0x2444061802b0fc5))) (q (q (w 0x11740ed83b5004e 0x75422b84510fe2 0xc5c0198882804f 0x1992015c7f1004e) (w 0x7c0ea40338506 0x30e2e383be803f 0x5c209bc1bf0379 0x14ec47e417182ee)) (q (w 0x5de610864282eb 0x12f20dec09511fd 0x2cac5c941d5806e 0x7661bd829483af) (w 0x1ac20edc32b0609 0xf5c5a542418e7a 0x9b659588a684cf 0x102148c53b09a5)))) (q (q (q (w 0xa7413740418afa 0x39e0df80e684df 0x390a014c1070051 0x28fc50541078bda) (w 0xd441ad429585c6 0x21215dc6d513b2 0xb4404242e58cba 0xb4e169808485a3)) (q (w 0x2120fac1f50109 0x198404241f383e6 0xc1632980848603 0x2121a8c6410109) (w 0x1934042435b8c8e 0xcc6198808486f7 0x21216bc2d70109 0x28404242cd859a))) (q (q (w 0x29e05380848143 0x21204dc09b0109 0x24c0424097812e 0x7e60fc80848127) (w 0x212197c32f0109 0x91404243298652 0x85e10b8084848b 0x21210dc21b0109)) (q (w 0x7f404241f783ee 0x27e04f808483fb 0x21210cc2190109 0x91c04242498492) (w 0x93e1278084848f 0x892042c24b0109 0x89c1034225844e 0x8161138204840f)))))))) (q (q (q (q (q (q (q (w 0x19b2113c2270679 0x19a41d5424b8206 0x31dc29b8b1a867b 0x7c228845708ba) (w 0xdf63f8815d026a 0xed40aa8ae30ce1 0x31dc1d983b1004e 0x114409a845708ba)) (q (w 0xdf61be87f1003e 0x8c079802b1351 0x337c6da8165100e 0x1fb429488830276) (w 0x115c22e8c770762 0xdf44028451026a 0xecc1da8ae30ff6 0x8e01387f1003e))) (q (q (w 0x8c2cc8ecd0e35 0x1fec17186dd0dda 0x7c1d983b515c6 0x942011c7f1004e) (w 0x189a013c17b02fa 0xcac56e402b82ba 0x3b5c221413585c6 0x5f63a28b6482f7)) (q (w 0x1ffa1becc5b0ce5 0x2d1c31784d913ba 0x28a21d2cc5107da 0xeae28285dd0e72) (w 0xeac4a383ed1359 0x2d344c643ab8cae 0x1f3430343af804a 0xdc4c181e50763)))) (q (q (q (w 0x1abc5428a630662 0xeac4d083af128e 0x14142ee8995125e 0x251c32d8025131a) (w 0x86c1ad80848757 0x25da1d7c2d7010b 0x1ebc4b443b5881a 0x209c01143bf912e)) (q (w 0x1a8a1efc32f0136 0x26841da83e38992 0x2bb42ee86e10d2e 0x8c41383291376) (w 0x1b5c621885112b2 0xf962ee84010c6a 0x28f418b81f50499 0xca20b7c09f02de))) (q (q (w 0xc9c18f813b134a 0x1b644ac837f02de 0x18d436b8c4310a2 0xf9401c85dd0802) (w 0x3ba201cc5dd0802 0x3b920b7cc9f009e 0xd7c68543e5865e 0x272c151816f1d62)) (q (w 0x1dfa1f4c1e917b2 0xbe405c827d0486 0x2e2121c6cb107a 0x10463c0874d05be) (w 0x10443c582431bed 0x1e4038842d07d2 0x26ec4ca892f02d6 0x29ac3b5424382ba))))) (q (q (q (q (w 0x8a1f4c10106ce 0x26541f444118432 0x224c3aa4415925e 0x148a228cef90853) (w 0x3afa212c529084a 0x9c222bc4f30d9a 0xc9222ec2d3059a 0x35b2155c2170556)) (q (w 0x151c40d445f8432 0x87c21c44618022 0xb946f8447d814e 0x7400b80228903) (w 0x1efc1dd40178042 0x63c0a880228043 0x2c9c41f44859dce 0x214400488408917))) (q (q (w 0x14140168b548943 0xe0436c8110897b 0x1f2c09d83250646 0x2449b41118436) (w 0x8640ac832489a7 0x362c6ed8c828a0f 0x2fe4434451389be 0x3c7c50683c68a3b)) (q (w 0x14402b8166878f 0x293414088068aa7 0xbac17687a08503 0x10944038d8b0be6) (w 0xf541e68d4d159a 0xbb626f8c3f1172 0x209c19083930449 0x244011881105d6)))) (q (q (q (w 0x5540c6809d014e 0x3c60cd80f0879b 0x3cc08487ad1299 0x109668782248337) (w 0xc7a289c1550a25 0x358c4f08453044a 0x4ac19582e3026a 0xacc23d80d08ac7)) (q (w 0x87c16b824f0876 0x355a23dc4c1089e 0x11ec0e444c1843e 0x170616b82508b1f) (w 0x2baa2e8cd731b15 0x10042cd45d583fa 0xbb4140437b86f6 0xbb628a82048503))) (q (q (w 0x554621821b1461 0xba422e4515865e 0x166e19783e5049e 0x117a303c10b0c29) (w 0x194452c460b940a 0xf744e343cf879e 0x1836776848487bb 0xc3a24bc4971cb9)) (q (w 0x8a313c12703f2 0x26c2318ca071b4e 0x1ba22a4c1330a92 0xdc14043018602) (w 0xc02140c4df187e 0x37846f643018662 0x18d62ba84df02b2 0xf7a2e8c4df0ba1)))))) (q (q (q (q (q (w 0xcac4f546418436 0xc8415882248c87 0xac61758157104e 0xc941918495049d) (w 0x191e10b8270892b 0x282c51282e9064a 0x193616982508c93 0x1a2329c1fb14a9)) (q (w 0xd6c12746558a0a 0x31044d1465d8436 0xb94583465f975a 0x199624a824c8cc3) (w 0x391a334c2190126 0xa1c124467185ca 0x25c2e04673863e 0xc062a283008b83))) (q (q (w 0x25dc50d8a3d0159 0x27942398934815b 0x72e37b86810396 0x286c05686f51089) (w 0x2b64bb887f1172 0x3b8433785751299 0x2532239c87f0dfa 0x11cc75a85870cde)) (q (w 0x21a22a2c87f034e 0x11cc75a85450b1a 0x25dc43f81a7015a 0x3ad477086fc815b) (w 0x21fc43481a70b1a 0x69c356447392ee 0x253433784728a8b 0x11ce4bb887f0a8a)))) (q (q (q (w 0x5600a801b003d 0x1e946618d291b25 0x103c54e401b8bda 0x172c27285e302aa) (w 0x103e47b881c803f 0x123e34e848f0d7d 0x3af2124c1f30491 0xf7c0118b73092e)) (q (w 0x616047809b030a 0xf7e2c08571002d 0x9762e2869904b9 0xc1433f82d30d81) (w 0x21d44528556892f 0x1d940f684228a8b 0x32fc13f801b196e 0x29844818a9b1a82))) (q (q (w 0x7b64a3892f1306 0x38a213fc4b70ff9 0x8a211c5c715a2 0x16522f1c89b118a) (w 0x281471a83d1003e 0x87c23e80a70806 0x7041cf84c90a66 0x1e8434e8c2887a3)) (q (w 0x542c185730176 0x21d42c180ba8b2b 0x26ec085853704fe 0x256452985dd12b2) (w 0x9fe29584048177 0x1a5c28c8a5f0551 0x10165f289588553 0x14664ac88f510a1))))) (q (q (q (q (w 0x112439784990845 0x12662e384df0a56 0x1a7435f86390cc5 0x1a1435e4639896e) (w 0x15ec00b46798986 0x14ac5ca86858ade 0x192e2fb864a8d33 0x5a350c53f1b51)) (q (w 0x15ec35085c90b86 0x23c04d80228b87 0x111415980cc811f 0xb44128824f051a) (w 0x7d420840cd8142 0xbac047428d892a 0x38e43a08a428567 0x10460f989aa85a3))) (q (q (w 0x554544829513ca 0x45c07744459426 0x7e41854495829a 0x24e40da894a8b93) (w 0x56457246a19226 0x10420acc3290432 0x2e21bbc32906ee 0xffc40e44118d96)) (q (w 0x1112351c92f128e 0x32fc00d44458056 0xe040cf839c8d53 0x55432486830cce) (w 0x1cd437b802b065e 0x366c6438602833f 0x257c2f687a5077a 0x1e5c67584411a06)))) (q (q (q (w 0xac0cf89611272 0x19bc002815d007a 0x32fc00d89828c07 0x11c12883b7060a) (w 0x8c09080b503ea 0xc8428382eb011e 0x1924169815d007a 0x6e015832f02aa)) (q (w 0x260c0df83050199 0x27dc65c8c191056 0x225c1af8c271596 0x6c1c0839d0742) (w 0x57401e898d10ea 0x19241398ceb0cde 0x1774015832f02aa 0x140cc8603128e))) (q (q (w 0x11e4f680e88037 0xac39a8a1b088a 0x1400d805d1426 0x1cd418285ce8037) (w 0x2d61de86a88057 0x163442a81b5105d 0x3a62c68862819b 0x69c22c8017019a)) (q (w 0x3360028199056e 0x33442186a11111 0x156433780050332 0x5a066c01b0dbe) (w 0x1cd40d384590396 0xca402341f5802a 0x11e50d80150e6a 0xac67580b51141))))))) (q (q (q (q (q (q (w 0x7d44b089391226 0x1436f8559019a 0xffc42840b58036 0x6c4ca8947056e) (w 0x664351401b816a 0x6e05a801b000a 0x2d600d819f12b1 0x18bc64f8d890425)) (q (w 0x15b40e9855117b6 0x7ac1f6870f0056 0x1cd437b894b07da 0x33ac2af8b46819b) (w 0x1c3c015856d0aa2 0x3344ac419f87da 0x6c49b8951016a 0xfa42c68864816b))) (q (q (w 0x254c0d381f5002e 0x15644ac8459121e 0x6c05a88410dbe 0x252c0cf8958816b) (w 0x24dc4878951016a 0x1cd4239401b8036 0x111402e40b592ee 0x336002895d016a)) (q (w 0x156405a81f512ed 0x2534002895d019a 0x2f1200dc6df0036 0x63c19081c10702) (w 0x142c19781550db6 0xe7c04785370b8e 0x67e1978efa819b 0x4ec27a84d11cad)))) (q (q (q (w 0xf9c0b58165082e 0x161442882431376 0x214420a887483eb 0x11162c2886c8487) (w 0x3be213bca1304ed 0x24340b581690282 0xeb46fb44739872 0x1e3423983a90016)) (q (w 0x2e1c38f410f3a 0x55428586db1251 0x20ba239c5c7065e 0x26241c085851c72) (w 0x1db4774455190a2 0x7bc3bf874900e2 0xbe417e86cb05be 0x11cc2a881091e6e))) (q (q (w 0x90413982b70606 0x3b6c43642fd802a 0xbf44c685851312 0x11ce2df83de85fb) (w 0x251a17ec2fd0035 0xbf600d82fd08e6 0xbf42a8c1e10bb9 0x33217ec01b000a)) (q (w 0x69c1ef40cd8ee6 0x26340fa88a48ab3 0x6c12080cd0ab2 0x33617e835d002a) (w 0x251a0fac583002d 0x2d4c00d8559019a 0x33600d800505fa 0x7b2005c3830015))))) (q (q (q (q (w 0x2c1ce835d0966 0x20744c68947112e 0x6641208a0f04e6 0x6c00a85c7000a) (w 0x12dc713400b819a 0xc140fd8471002e 0x142a841ed8e7a 0x1402385dc85fb)) (q (w 0x2e066800b008f 0x2564066c5bf0d49 0x1bdc5bc81ea88e3 0x74c2da833c83d7) (w 0x50c09f8b7f16be 0x11c209fcc5107da 0x5a005c01b0016 0x69c00dc5790b1a))) (q (q (w 0x484305802283a7 0x14ec19783cd022a 0x4542c787a0896f 0x9c0fb828d122a) (w 0x19242f0821f05a6 0xcbc0aa819f079a 0x2c29d80a7002a 0x21440d38eba804f)) (q (w 0x3abc65c8798851b 0x157e61c814116c6 0x157c02688931861 0x26940b58d8f0052) (w 0xa342c7c109085a 0x16d615b85050332 0x10b42afc0290abd 0x59442a816b1b1e)))) (q (q (q (w 0x6642da8943105e 0x104c33782b70a0a 0x5a013c0270016 0xadc2af45b58af2) (w 0x5940848d8f085a 0x7c3d0455f82d6 0x11f423b840307f6 0x54264821f1c6a)) (q (w 0x2c01380a70a66 0x11cc2ca8242803f 0x9c00f84778e7a 0x1ff41e8401f8016) (w 0x11cc29984c90bd2 0xb42013c5c70e7a 0x12dc1e6886501e6 0x14ec00a832f02aa))) (q (q (w 0x21940e98958879b 0x21044a9890f07d2 0x7e00f800b079a 0x93c58f834912bd) (w 0xaf41c087350056 0xcbc1d1839d0bba 0x93e0538005043e 0x3c143e387ff0731)) (q (w 0x17b41a58c871daa 0x1774681895f0693 0x104c387824f06ba 0x25744b189610016) (w 0xd2c685424f800a 0x134015895f0692 0x4244d2816b0bba 0x25844b1824f1086)))))) (q (q (q (q (q (w 0x104c387800512ba 0x257a015c2b70016 0xd7414185dd1a06 0xae00f802a849f) (w 0x29c1978b990909 0xaa1ccc54d0382 0x1922015c01f05fa 0xf5c67242fd9642)) (q (w 0x25346b88886879b 0xac00f83d19296 0x2eec26087de87af 0x38e41d18381057a) (w 0x15c41cc8b4506ce 0x1a2a242c6df0e6e 0x94414784790c0a 0x38d45fa82bd0d82))) (q (q (w 0x2d14264821f0e7a 0x153436f832f0732 0x7c0058485014e 0x2874757447987ae) (w 0x3b3c5588d6b01ee 0x7ac44383f50286 0x104c39b890f12a6 0x2c4a8894b12b2)) (q (w 0x7c01584791082 0xfdc6fb401f87ae 0x19a015c5ed020e 0x17cc0f5c01705c6) (w 0x69c39a81d50396 0x29143dc8a0a83ab 0xf5e17180151466 0x2fec7a08d250cd9)))) (q (q (q (w 0xe741d1838304f6 0x17b4643834b184e 0x19b4277831287eb 0x33cc1a183470d9e) (w 0x17b41a583f506ba 0x24bc0d183d71306 0xd0e40e80fb0652 0x16a40d881a90905)) (q (w 0x92c2eb8db50bb6 0x309c1a188750206 0x25dc497881d01f6 0x2c209801503aa) (w 0x6a60028199003e 0xa540d8c1f30c99 0x5ac0b2806b0276 0x7544c6424b8652))) (q (q (w 0x7c00581a91182 0xb2a023c01f008e 0x183c30483b70db2 0x7c0ea800a8353) (w 0x17040e34295802a 0x116c5e88a0702ee 0x7cc24b84c9043e 0xb8c12083291d7a)) (q (w 0x132439e8a7d02b2 0x14cc00a85c7004e 0x9e005801f052a 0x160c2b9844b002d) (w 0x5de39e8533002a 0x13cc09d84d1179d 0xa5643a810302ca 0x3d42013c027008d))))) (q (q (q (q (w 0x8f421c42cb87ce 0x132439e81e11c6a 0x29c13b895f043e 0x177211ec0050a9a) (w 0x40c12542778b0a 0x210c10f8277168a 0x11c0138961047a 0x7c00586df000a)) (q (w 0xaf40358250804f 0xd7407983a302d6 0xca40fd84b30ca6 0x22c40ea8958808f) (w 0x756013800b003e 0x44c26d800d1925 0x41c0a18ecf1ad6 0x7cc0fc82fc801b))) (q (q (w 0x91a089ca131162 0x11f211ec31d050e 0x132439e854d1e9a 0xb343bb82bb07a2) (w 0x44c324825102a2 0x7c0538a130362 0x87c0ea80271162 0x87c02341138016)) (q (w 0x35ac1f9851a808f 0x68c4438143001a 0x253c4a58107121e 0x221c13d8f40801b) (w 0x25cc3a783a3073a 0x3443280f501fe 0x17b412581070696 0x44c4208047129e)))) (q (q (q (w 0x243c4a881d5043e 0x2c00f802712a6 0x362e580168017 0x1cd437e8475002d) (w 0xf9200fc6f7034e 0xd6c34b821b136e 0x7c42840278016 0x2c1ad8697004e)) (q (w 0x24bc1ff8946803f 0x86c31986370516 0x14141ad86970332 0x7e0058015003e) (w 0x7c34b821b0dc1 0x117432e401f8016 0xc7c0a68391011e 0x86c4db832f1d2e))) (q (q (w 0xa2a013c69706b6 0x2c00a85dd06b6 0x130c00b401f803e 0x371436882a919f2) (w 0x11e4de873d0b8e 0x32c06182d30cf1 0x86c31986d10e52 0x30e39e835b0d2e)) (q (w 0x54005801f000a 0x72c37e8016803f 0x2562065c1a70e6a 0x2c1ad80150516) (w 0x1174124401f803e 0x86c18f8391144a 0x44e1ad82e30652 0x6c61d08d810739))))))))) (q (q (q (q (q (q (q (q (w 0x75617d872709ed 0x30c2124c0fd1125 0x1a1c454424b8eda 0x363c7a081b084ef) (w 0x50403b874f0eaa 0x1de0b2816b027a 0x21d213dc375086d 0x1a2457d4287982a)) (q (w 0xf32154c3790402 0x1d3a15dc2030132 0x3d0407b8e1500de 0xd9458283a100ee) (w 0x2b2c3d542cd8746 0x251a17dcc2719d6 0x175a17ec86303a6 0x1ad44c641b38366))) (q (q (w 0x14c0db85990ede 0x2bc2029c75514fe 0xc60f1810d0062 0xf41c081b300a5) (w 0x2632029c2830332 0x1dbc35a86950c42 0x12c0db85990b52 0x14c119804d00a2)) (q (w 0xe0438782fd0a76 0x309c0cb879f0ffe 0xc43aa877d17ea 0xe1c3ce82fb0492) (w 0xa0c0cc803d0706 0xd243af4031803e 0xe8c17d8031049e 0x1e7401e870f016a)))) (q (q (q (w 0x3d043c68383070e 0xc600f82830332 0x283a025c36f0bb9 0x175c0564051802a) (w 0x207439a80510b32 0x2114333885080a7 0xc61c080530062 0xc402983650745)) (q (w 0x7c15b82cc8063 0xfba029c2830332 0x1843dc41b398ba 0x177443a82e3064e) (w 0x5cc4bb40619a06 0x83403088f712ba 0x6cc30b827d045e 0xa0c0cc83a306ba))) (q (q (w 0xe040188053003e 0x225c0e988548063 0x2fd40b9c88900a7 0x1e3a0d9c0310506) (w 0x1cd402883a306ba 0xa0c0b9881d0346 0xd746818896836f 0x7c14188f70746)) (q (w 0xc40d981b71116 0xe1c13b8f408063 0x6de0aa89928367 0x2a0c11a829f0429) (w 0x72c006421583ca 0x3639a876f034e 0x2144127c3f9112d 0x1cb449786d30a16))))) (q (q (q (q (w 0x7c39e89890b8e 0xc400281990702 0x9de01880050aa2 0x154439e85c717e1) (w 0xc4002827704e6 0xc61d080150702 0x2b213bc0731931 0x32c20740ad8d72)) (q (w 0x1f442818946853f 0x5400785dc859b 0xc761cf85e2801f 0xd0e1c182fb0f39) (w 0x55429d8eff0871 0xa3432880a3099a 0xd0c62a804905fa 0x20ac0b98f410366))) (q (q (w 0xe5c181866710ea 0xafc1638199002a 0x6ce33782b70586 0x6640d882fb02e5) (w 0x7c33782b7000a 0x5541488f0885fb 0x5ac62a8b7c8607 0xc0c42889bb080a)) (q (w 0x1e641248651099a 0xbf41af8757128e 0x21d4415839d0362 0x2b433781b30cce) (w 0xb1c0028199002a 0xc415f82c3056e 0xbec0d84343803e 0xc0c1464347856e)))) (q (q (q (w 0x251c62a8651099a 0x340c3cc88751056 0xd1c1ce835d06be 0xd0c337838100a6) (w 0x66400a82b7015a 0xb0c15f82c7000a 0xffa029c01f0062 0xb0c127428d925e)) (q (w 0x6ea127c81d125e 0x1aca0ddc5a9090e 0x1a5430e85db0d92 0xd14030820d0376) (w 0x31543fc879906c2 0xd742fa870f184e 0xa34127839d112e 0x344c6892f103a))) (q (q (w 0xafc0028199002a 0x2b402980310586 0x19440d4400d803e 0x286c100835d0d46) (w 0xe04512839d0cfe 0x66400a80ad001a 0x21aa006c053000a 0x352a029c98303a6)) (q (w 0x218436582dd0786 0x1eaa030c1e51d46 0x309c0cb81bb15ae 0x9240b981978efa) (w 0xd7c1cb82b70cde 0x7c15f80611daa 0x14c00281990062 0x72c0f541738cde)))))) (q (q (q (q (q (w 0x23dc40e8735034e 0x7c00a80ad02e6 0x3600685f3000a 0x19bc2eb8599141d) (w 0x3c4c1a44173802a 0x29dc08d82bf00c2 0x5cc43384411a06 0xc400a870f0bba)) (q (w 0x25844ae801f000a 0x360028199001a 0x340c065869f13c9 0xbf41c081b28197) (w 0x3401882cd0086 0x177208dc01f000a 0x5431d811b0516 0x12a4412411b801a))) (q (q (w 0x331435e80e9098e 0x69c37e80170d02 0xc415e801f0e6a 0x65c44b40e98d2e) (w 0xd7c1cb82b70492 0x3a44c180611daa 0x46c00682c70cde 0x7c15f80050332)) (q (w 0x7c00a829f0062 0x46c002800d0d2e 0x7642ae893881d3 0x28940b987970952) (w 0x1774007882112be 0xb1c08d80e90096 0xc415e801f002a 0x1400686970c22)))) (q (q (q (w 0x15cc0fa400d815a 0x1b7c31c84730a8a 0xc400f873d057a 0x3e00a800d0482) (w 0x34007831d08ed 0x14c76d8988801f 0x3e006800f1306 0xa1c56280f304f5)) (q (w 0x133c3608651128e 0x260c415881d0cfe 0xaf400a8a0f05c6 0x7c163800d0e7a) (w 0x54120800f0062 0xd3a007c00d0b8e 0x3c34b804716e2 0x1772007c00d002a))) (q (q (w 0x14007895f06aa 0x3c4c4a3400f801a 0x156443a898d02ee 0x12e15f806106ce) (w 0x104c3d286631615 0x14cc14a40618bea 0x133c030894702ee 0x283c4c6882b103a)) (q (w 0xaf400a86df0096 0xc400f82c70e7a 0x12e00685c7001e 0xa3c18c80f315ed) (w 0x214435e8017158a 0x142c05d84cf0cf2 0x251c368882b144a 0x37145b8872f1372))))) (q (q (q (q (w 0x12c34b89bd055a 0x1cf415e80150b8e 0xc400f82c7001a 0x340028551001e) (w 0x1dbc76d8864801b 0x256400a81d3141e 0x344a68b17001a 0x3c00683d0801f)) (q (w 0x3c0068470801f 0x1c2402f8310801b 0x31aa007c5310256 0x7e1f384191572) (w 0x144a018c07f08a9 0x22a2025c531065e 0x4f403c87551daa 0x363c0b2816b0282))) (q (q (w 0x1862ba801680bf 0x214203fc587034e 0x94205dc8751b76 0x16243d040e983fa) (w 0x1ee208dc0150aee 0x27ec6198ccb0baa 0x1fc134869f042e 0x176a0b9c015060a)) (q (w 0x345508851003e 0x1c7c2f5861a82ef 0x9c439882e90d1a 0x28f450c8173155e) (w 0x5ce00a800d09be 0xedc30d88ab0839 0x7dc304860f0bd6 0x5dc0b982d30cfe)))) (q (q (q (w 0x5ce006807f060a 0x2c7400f87f70c5d 0x41c1a5805f0bb6 0x1c3c20a817300a6) (w 0x2b2c49785050332 0x34550807f10a2 0x1fc4c68897128e 0x3403f8977001a)) (q (w 0x4ec08d80ba80a7 0x2ee2968c790a42 0x2a8403f84df00a6 0xbd40b54053801a) (w 0x19dc04285fd00d6 0x176c25286bb1d56 0x25dc4288983073a 0x368c1c082d306b6))) (q (q (w 0x18cc36885eb1866 0x1a5c1ad821b18ea 0x34550807f00a6 0x7e43dc4053802a) (w 0xb8c23480ef0616 0x14a2042c1590652 0x5426f80ef1502 0x8c09985c88237)) (q (w 0xca40ac811b02ae 0x14e006805305c6 0x11e00a835b008d 0x234c058809701a1) (w 0x2a8422e8497038e 0x1a646958391144a 0x34d4031873d0932 0x11c2bf844915a2))))))) (q (q (q (q (q (q (w 0x542958b2b09be 0xf8401f80d0812f 0x71c0f6848f048a 0xb9c22e85bd169e) (w 0x15fc04b86ff1502 0x34d4227869d0e52 0x11c21181d700c6 0x14ac56884490d32)) (q (w 0x137c029873d1656 0x2b1201fc015001a 0x1e62023c0831c2a 0x225c4828b6306be) (w 0x2c1402382bf0586 0xad42828199164a 0x2a8401f894710a2 0x2ec006807f001a))) (q (q (w 0x3403f84df1542 0x260470c8b14808f 0x1edc3df87490f12 0x36c563802f0796) (w 0x3742558169003e 0x29ec2fa898d158a 0x207449788f70106 0x137c276850500fe)) (q (w 0x251a00fc03f001a 0x54023801f141e 0xdc385840e803f 0x141400f852d0a42) (w 0x11c01f800d09be 0x1444bb401f802a 0x214200fc01f008e 0x34ac09d803f164a)))) (q (q (q (w 0x7c0068aa10afa 0x7c595857d128e 0x4a4011401f801a 0x12c10d8324807f) (w 0x32023c32f02aa 0x17342e580170b0e 0x4946ee404b803e 0x39741ce83e5114a)) (q (w 0x11c01385250702 0x3426f853102aa 0x7c2e685cb002e 0x11e00a84130096) (w 0x3402385890485 0x12c2e685cb002e 0x161c00b4047803e 0x11c025808480a3))) (q (q (w 0x2c5c00f4047801a 0x7e00f85c7015a 0x12e10f80a714b5 0x21da029c21b1961) (w 0x1fea031c95b0cde 0x1f3203fc1150242 0xcec3c1890d014a 0x1c401485a719c6)) (q (w 0x129c20d8260812f 0x6d444c40a58bb2 0x166c413808e815b 0x61a058c35b0436) (w 0x1adc024807f065e 0x22644cc859f0f9e 0xb5c06b80af1b7a 0x129c41680a1037e))))) (q (q (q (q (w 0x7c2ed84a5095a 0x256c42985d719d6 0x2b0a057c03d003e 0x2ee3a88d8f03de) (w 0x3461978155030d 0x28440740d79646 0x68c05d80f301ae 0x43c184ad0b56)) (q (w 0x169c6758ce30d6e 0x2a3412d803d0bb6 0xc1410540d7815e 0x2fc06b85d681bb) (w 0x266405640af815e 0x25a056c2b7003e 0x14142d589230332 0x4240b58ceb056e))) (q (q (w 0x25c74780a4812f 0x1e403880ad012f 0x7c0848ceb02d6 0x7c05f895a814b) (w 0x2522052c0af014a 0x294056c01f0cd6 0x2be00f8062814b 0x2c8c07980a101a1)) (q (w 0x19bc05d882f101a 0x16743d587870b56 0x33ac67186b70002 0x176c256803d0b4e) (w 0x14140cc80a5015e 0x227c11c40af8bae 0x1c467580971332 0x2bc761816b00f2)))) (q (q (q (w 0x256a04bc0a5003e 0x29404b801f0292 0x218c5698592812f 0x25e0528097126e) (w 0x156c24482a513ed 0xbd41af83650842 0x12b46a48ceb018e 0x2d046db8e4f0102)) (q (w 0x3b541d14081858e 0xbec1c38383188e 0x14140cc8899068e 0xac43fd40a5803e) (w 0x25c15a80a4815f 0x16742558554814b 0x107413b84208177 0x337c040880e818f))) (q (q (w 0x14140cc82b5014a 0x7740de4081812e 0x12402c83b30462 0x13c41db8c99082e) (w 0xf9c294865909a2 0x16642ce80bb018e 0x1fd42eb801502aa 0x25c15a80810492)) (q (w 0x16605285050332 0x1a3c1f586c30c35 0x84411840819e66 0xdcc41840bb80e6) (w 0x25c052805919be 0x337c42a4059815a 0x164031866f014b 0xba43234059803e)))))) (q (q (q (q (q (w 0x18e190832504e6 0x52a056c1551061 0x5405840c78eda 0x35e1648a728163) (w 0x267a08dc38b111d 0x15430f412994ce 0xb941988b5a8293 0x5de198867082e7)) (q (w 0x541c080630ce9 0x65e2b585b480c7 0x223a0d1c1bf1da5 0x15422141b397f2) (w 0x6ee2c5884080ab 0x6f629e873f0995 0x132a0ebca351d7d 0x15f44a741d98a7a))) (q (q (w 0x16144b741eb92da 0x9400c82b083db 0x7be562893a8033 0x7d625c84c5002d) (w 0x7de1f583f1116d 0x7f62c48577002d 0x2672122c1a7151d 0x1d8c4cf424f83a6)) (q (w 0x21cc122812884b7 0x4242c94129933a 0x9862e68dfc848b 0x14cc4df8409002d) (w 0x9c600a827084d3 0x27b2139c01513c9 0x5448c4277802a 0xa1e00a83b284f7)))) (q (q (q (w 0x2882146c015102d 0x543d04295802a 0xa9600a8d10853f 0x2a8a156c0151a2d) (w 0x5422042cd802a 0xb5e00a834c85a7 0x7fa173c01517f9 0x5411b41ff802a)) (q (w 0xbee00a8a56846f 0x2b3217ec0151431 0x545034303802a 0xa4600a82908623) (w 0x39a0edc01503b5 0x5405440e7802a 0xc6600a88088153 0x2cda120c0150481))) (q (q (w 0x54502431d802a 0x9e00a80268677 0xa2a0e5c0150395 0x54318428b802a) (w 0x8f600a823c8687 0x19ca1a2c01506f5 0x540614347802a 0x44e00a81128187)) (q (w 0x38d200ac0150195 0x8c04f82511956 0xa7c13640cb843e 0x2f42128c57116a2) (w 0xb9c353426d863a 0x19440d282a7055e 0xa9e26481a5932e 0x255a173c119011d))))) (q (q (q (q (w 0x4a643981290cde 0xbb2058c32f0161 0x19441e7873b013a 0x62c08a808e813b) (w 0x139c07342ed831e 0x93c09440e790be 0x11f2127c97504b6 0xc7629d84b507f6)) (q (w 0x26721a4c5371c0d 0x4a6094824f0b0a 0x8ce107826f0465 0x21b2127c33109f5) (w 0xa4429241b38366 0x25b46a7894c869b 0x1460d38050869f 0x3074130831710ad))) (q (q (w 0x102c1bf42618e72 0xcc43308656862f 0x24044224317862e 0x29a41bf436f90a6) (w 0x29a432b864f0a5e 0x221a1bac64f0a5e 0x2b840b5837b8212 0xe4655e835d0106)) (q (w 0xe444ad8109095d 0xdd418b8abd06ba 0xdce1b989588723 0xc5e1ba83170722) (w 0x25244a386f91579 0x2c041b78375062e 0x256408480aa862f 0xc5c0b9840b128e)))) (q (q (q (w 0x240424088448157 0x2b9a055c0ab10a6 0x162c2e8813b164a 0x174c05580250c6a) (w 0x5ce20681290a5e 0x21dc07680b71bb5 0x20c5628b3301e6 0x137c29781731292)) (q (w 0x2de09480ab062e 0x2ac5628109017d 0x115a076c129016e 0x3b449e89370212) (w 0x2dc09480ab062e 0x256c6a7898481db 0x2dc07681739292 0x2de09480ab062e))) (q (q (w 0x20c32b8b331d19 0x15f432b40ed8252 0x4a405580ed1276 0x9147a440ed816e) (w 0x40430a436f929e 0xd3c1b78d4f161e 0x23ca1a7c0ab062e 0x24dc49e85850c0e)) (q (w 0x2ac18b834f1276 0x4a405b80ed0cae 0x2fe405685d0816f 0x940dd882f0c6a) (w 0x14bc27680b710a6 0x1c92076c5d30252 0x3b442841bb9bb6 0x15f442840ed816e)))))))) (q (q (q (q (q (q (w 0x3b605b80ed108a 0xd3e1118615105d 0x211c0768f131081 0x2ac05b8849107e) (w 0x2ae0948025062e 0x98439280f31785 0x135c22c82e500a2 0x9426f852f19da)) (q (w 0x3b65628936816f 0x74c1ae8223095e 0x9860bb80b7157a 0x251a18bcb0d12b1) (w 0x5dc05b826106e6 0x3b412288f284c3 0x5dc05b81d30446 0x3b609480ab04c2))) (q (q (w 0x9840768519128d 0x4a405580b702ee 0x11640288850816f 0x12ba028c0250a5e) (w 0x2af475d835d0446 0x21440288841034e 0x3b4789884681db 0x20fc012884902ee)) (q (w 0x2ac05b80511082 0x11b41bf40518252 0x4a4028846d0cae 0x4a402885391bbe) (w 0x2ae0de837e80a3 0x2ae05581bd0cad 0x144055873903b1 0xd4431940518252)))) (q (q (q (w 0x2b12055c5f10436 0x3ce4255844d0f8a 0x15b42d181450bb2 0x3b62be83da816f) (w 0x1d543cc86750581 0x1b603680750e9e 0x1992088c32f0221 0xd6c10d83230566)) (q (w 0x46401f4129865e 0x1cd45dd8a8e807f 0x14413189668233 0x634334803e83a7) (w 0x1dcc16b8a8e8447 0x1c1a08cc119147a 0xf5469187930eb6 0x23a122c4cd0a8e))) (q (q (w 0x126c5014261829a 0xa0c4b34263819e 0x15f44ce42b380a2 0x255a0e9c1d312ea) (w 0x5b20e9c1d30566 0x13f44c1416d8e42 0xccc42142b390a2 0x714050860c8583)) (q (w 0xa1614289688143 0x27e04f80930045 0xa12199c143111d 0x1b921a8c1d300a2) (w 0x1a74030436f8662 0xdba1b9c5871c9a 0x3c1a172c1d305ca 0x4143aa813b00c6))))) (q (q (q (q (w 0x143c2d1814501ee 0xc044a383ed13aa 0x265449785dd0b46 0x940288657131a) (w 0xcc41a882e50e7e 0x74c1728ae903a6 0x18c1998b2480c7 0x5160e9802506a2)) (q (w 0x2632172c0490045 0x940a2893f0c4a 0x325405b430183a6 0x18a05bc5a31b8e) (w 0x2bf2199c35111aa 0xdbe0318351074e 0x13744be87450179 0x2dc1b7833312e2))) (q (q (w 0xd440e9806307da 0xd9c58940b78602 0x74c3128d14817b 0xd4403180bd016e) (w 0x2f41d58896817b 0x2f61a880b703a6 0xd442d18dc7192a 0x193c19c893a8603)) (q (w 0x159c4b64333806e 0x245a199c333127a 0x2f219cc90b0ace 0xc04199833916c2) (w 0x2de0e98063016e 0x140448789530885 0x18c05b82831dae 0x9ac01040b786a2)))) (q (q (q (w 0x20c5928b050043 0xd44031814507da 0x3cf47858ea2817b 0x84408287551daa) (w 0x137456287cd041e 0x20c05e81e517b6 0xd440a283ed00c6 0x18c1a88ab31102)) (q (w 0x2f6151861e80c7 0x18e1a8828300c5 0x256c4a486251341 0x2de0e980b700c6) (w 0x36ec431858b128d 0x18c0ae8b090916 0x74c05b873906a2 0x39434e82ac80c7))) (q (q (w 0x3b8c43282d30ee6 0x2dc39c8351110e 0x18c2ee806303a6 0x18e1a8828300a2) (w 0x940d9858b1319 0x16cc41840b783a6 0x2dc02880630582 0x51639f816c81cb)) (q (w 0x16cc44b41b383a6 0x14403182c104d7 0x10ac05b80e50366 0x5b205bc06303a6) (w 0x74c031885315d2 0x74c0bb80b7816e 0x18c0b6884881cb 0x74c05b8739004a)))))) (q (q (q (q (q (w 0x340c16b80408367 0x193c42880418b0e 0x1422151c06303a6 0x36142cc8ea30d9a) (w 0x14416083ed06e6 0x18c151884703a6 0x1ce40b6806310a2 0x6cc07281d3016e)) (q (w 0x2de03181d30856 0x39641f8037108d 0x18c41f862510a1 0x2dc0a2816d83a6) (w 0x196c59e414583a6 0x74c0b68145128e 0x18c0e9842b016e 0x14403182c10506))) (q (q (w 0x14402c895a80a3 0x40465a894c80c7 0x2ca05bcac50212 0x2d544c640b38202) (w 0x21d40048866828b 0xfb44f189b282db 0x74e15b890e8367 0x5ac03880791151)) (q (w 0x186c24e861c8547 0xb0610b831e855b 0x424169c57d12b5 0x141419b87168603) (w 0x860af80208667 0x17a0afcc390061 0x1b14279433984de 0xdbe00284a086a3)))) (q (q (q (w 0x1444a680971295 0x2634059844486e7 0x263c02389608167 0x25e402c896a808f) (w 0xdd6028800d12b6 0x25bc1bfccdf111d 0x5a42ef841e8723 0x18f45208d9c873f)) (q (w 0xed41c8835b0436 0x363c1a8837c8757 0x10b4445835194e6 0xdcc04b81091946) (w 0xeae02884130756 0xeac1d9c43112b9 0xed648f80b28757 0x15f4121c57f0485))) (q (q (w 0xf3e31e83de879b 0x225a1e8c35b0436 0x424437842d06a2 0xed41e683d112b2) (w 0x290408743518756 0xed410d835112d2 0x1ac1d743518756 0x8ac651816b105a)) (q (w 0x7c31e89a10116 0x13b410d835b00a2 0x25a4145896a8457 0x11c1ba835b0456) (w 0x2582023c41300a2 0x2682115c98f003e 0x30c10d896b079e 0xd44023822b06b6))))) (q (q (w 0x25a2023c19900a2 0xc52061c9a1003e 0x14a18ac047097a 0x5141ad89a11552) (w 0x1b4423a40538a0a 0x26f422d8cc1002e 0x2ac02989770e7a 0xd6c18a89a10d2e)) (w 0x11c28284bd028a 0x478826 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(2,8120885333),(3,1144053407936053374),(4,16980287575),(5,1148544363044741160),(6,17114497145),(7,77682818931132251730288692),(10,1148557008570081332),(11,14631420108),(12,1121514517064474665),(13,16980230301),(14,119860593524871),(15,17114521721),(16,16617114724942958185617746470040150020),(17,9798992004),(18,2040039),(19,140203235942440),(20,382835107062423557),(21,6612793470667110846540488921907225),(22,1139537709519003701),(24,1480779323962796200058800211902473),(25,876631),(27,15369674953),(28,623991906020719942728166719528),(30,548888),(31,117108257235078),(32,1148557008771522773),(33,15504023604),(35,5608269605705426993177),(37,7969952819276588195880),(40,983093),(42,2576128485017422061357614483316754),(44,64987585124560023428177973),(46,16912687156),(47,262465353659917519061812191252),(48,139102516789452),(49,76774722600353728322871349),(50,7969822193993922060423),(51,1139534965237276850),(52,15034138720),(54,2576128482901506688585639926046729),(59,32038969428718725110112276),(63,9371653138708589232254),(64,572013784035090505),(66,1135025317891964968),(67,46196027622608639522112334557918339078),(69,139649050722388),(71,84122438541352),(73,110510113611816),(75,64987585124560023427915816),(77,84121834528808),(78,5152301560964568652334852999651369),(79,110510717607976),(80,68010047306130619572035624),(82,85770430586908),(83,110511187370024),(84,574474001664461021613125083268),(86,118207633670168),(87,628943061124529708528982540329),(88,127008022667304),(89,4665511320244720914536790005030937),(90,140202765713461),(91,76472822664356017138376729),(92,88255274419400942389723140),(93,463910896545333255),(94,499956190064197679),(95,116556756164692),(97,138546921807958),(99,84024144933895956305469458),(100,29139809837073),(101,557138307089100190409538191400),(102,140204712927316),(103,62871743399174749788635270),(104,7932820611758059225128),(105,101166210342935),(106,139652339056725),(107,91883047970896314303242256),(108,123159530430548),(110,8596957448203126874152),(111,22541666254865),(112,8523726907),(114,959350290225102872),(115,38219686411665389194155528105957163153),(116,70126146975193348694908968),(117,127008962699471),(118,1139547060267827320),(119,101165137297460),(120,7748474770410060284051),(125,3489906713),(131,56631627030535),(135,1139534415144861724),(136,8523084882622097842216),(137,140203235115048),(139,84122639949876),(140,1148557009845133432),(141,126452360855615),(142,15089828501749435277337),(143,117107988783156),(145,86321931657268),(147,84122639835188),(148,127003861893160),(149,117108257234996),(150,86321663090740),(151,7969952822025367298181),(152,117108525670452),(153,117107988668468),(154,117110606078004),(155,7969700589106730508421),(156,7822122130718134927413),(159,38084963738993307355963417),(162,15436791910),(163,69823015288879),(164,3800470672084522180615),(167,9150553418602596302968),(172,118206560108584),(173,139102583947294),(175,14124528234538693945803008816093274121),(177,9445881510652964102334),(182,117662039638044),(183,31133566480214698580189191),(184,7859002109165579575348),(185,628942456551011489962826997785),(186,7933032307332046069895),(187,17114800168),(188,117108995465268),(189,314468809722737113038185504786),(190,136904298897592),(194,69521167628601319081713704),(200,64684910501922991736430617),(203,9335092958718863155357),(204,876630),(205,567044245771607813137906212885),(206,986374640124461203),(207,7969961801733609947176),(209,64987179102553213584441489),(210,76776124629478273783038153),(211,140204712845519),(212,71335183677941002307018804),(213,2150145887743171632728848044646425),(215,139094060072990),(216,1819512527735136297),(217,77380661150554418940813334),(218,32040113270984077713072153),(219,118210251923508),(220,959348643239198744),(221,4624929196779636600983682626535572),(222,139104932782233),(225,8301940153461960220805),(229,1153061709319610420),(230,224307217989731),(231,15302434965),(232,136901949448244),(233,14227628085),(234,71335183677884370008817684),(235,3726625146244608368660),(236,140754200223897),(237,109411675840564),(240,139103322161238),(243,454917444138770437),(244,55528894341140),(245,1139536056761974868),(246,1139537160098857056),(247,8265042117726663024660),(248,88255274414892394825711620),(249,95118829191208),(250,123709689569425),(251,17614360255191490793514664174337335317),(252,90718635196456),(253,125905154768936),(254,14295875741),(255,140204713123892),(256,125905692565556),(257,125905155432500),(258,774709854475821097),(259,1026915284114505769),(260,892973),(261,1026915284114505781),(265,1324083581899038726),(266,88859811332364481627291689),(267,11745419304),(268,11208286248),(269,15503515688),(270,2048733841840902489892577561780249),(271,15638011944),(272,1139528367697231896),(273,4706053882526875136977607656013864),(274,1035923583015108649),(275,1116994422614433833),(277,1035897191648772182),(281,572013780679335944),(283,950370032562618505),(284,3911092592480604028934),(285,8264843990133075779605),(286,57733181584610906826932264),(287,65894427067769522454855813),(288,140202833797292),(289,1135030815450923061),(290,41875225656878787500975886538978148485),(291,6789194543930004275240),(292,5704687635),(293,255045269948506129791667290116),(294,8560118003803140194344),(295,136904567357480),(296,9335097460120071250096),(298,7859258841833204129844),(300,1013428127551504537),(301,139654620708961),(302,1040455223410811081),(303,32038784983802034472189980),(304,84122774085672),(305,4219233946057861170901081140543621),(307,8449590689238487203973),(308,1013428127350202518),(309,1134976931998654537),(310,5132024102819174759468971266277577),(311,69825900978223),(312,12483674284),(313,139100905914420),(315,9445881522745175900212),(317,70125667436395982534803588),(319,77380661335269082463379663),(320,67707815860250107672526900),(321,712789),(322,16711860310),(323,116008275722372),(324,9445872477611964604468),(325,140204712984807),(326,9445872513896452309044),(328,64987179291706597158600849),(330,7859141735599918260276),(333,507949),(335,981902929958609095),(336,1144050659022061655),(337,2150116177182302602104842408370196),(338,8523395679932774531204),(339,9372085526059359592649),(340,76473007492139706985095220),(341,828759649960509480),(342,272378848977474111987511558184),(344,8486470648991214256169),(345,1135024217575424024),(346,13422321705),(347,5704802357),(349,69218419471201666581176372),(352,855785096216961064),(357,131404995027045),(358,9335183005970116821044),(359,1139541562978214089),(360,828744798365261844),(361,1144053408673546324),(363,140204712779965),(364,9445881507353825239200),(368,569520428118590073068315631753),(369,1466420),(370,9798975495),(371,959350843269783592),(374,65288783381671362860073000),(375,8523359642335434047541),(376,122105418761066291059302436),(377,1040455223410811033),(381,7969961797884849471620),(382,140754602934444),(383,1144032512986611838),(384,76776124611409438574845973),(385,1040449725718405317),(386,15638241320),(387,846777896962129972),(388,846777896961998900),(389,828760198978109492),(390,846774597487591476),(391,846777896022474804),(392,896317492863058052),(393,6936804489577269592116),(395,1135023657886883848),(396,70125999540869944216985732),(397,46732801359901),(398,968387732828266536),(404,12415565864),(405,12416393268),(406,16711622708),(407,12416393256),(408,16711622696),(409,139646433435735),(410,7933005276386017091719),(411,139652271947863),(412,21103644623541239983618114552271675412),(413,968384434159108228),(414,20937592503931214152042877117538705426),(416,69825297096763),(417,65289927318509558187573380),(418,69823436044575708728590376),(419,70124671235668553455927336),(420,1013428127551135879),(421,6913040431),(422,534855084482626385879606935697),(423,64078824508329015894155288),(426,1139536614907363414),(427,1121513969188143188),(428,9335056921675976786006),(429,15638257704),(437,2150098844208105591414070947512326),(438,69826370846779),(439,83571004596248),(440,139100906020916),(441,67707668218673696745103400),(442,8265096218102500868149),(443,139099831173160),(444,139100905775156),(445,954792260074151957),(446,314473646126955815360006520848),(447,126452360855649),(455,454910296507867143),(456,126458870620262),(460,1013420427614298152),(461,684616966375604248),(463,1744467985713953360767758438039556),(466,20937430271891786070546450687444852740),(472,314468810313032923396891246617),(473,123159664648278),(477,97926681115942210632744964),(479,138552827437081),(482,262465353659949041510424748057),(483,137488034671648866407864261814329586892806),(484,129757876101316),(485,11953940565911115702276),(492,140754200338484),(493,1139547059529613432),(494,8449577176787116400692),(495,16980385998),(497,8560329705424642711688),(498,968371787560853544),(500,477417847941996569),(503,262468980437353843852358967321),(507,12027664488512367419398),(508,262468980437421397846769524761),(510,139103724937380),(516,1013430327178879126),(518,16912474209),(520,88255274626568174516207620),(530,569519521424225362647801192489),(531,712771),(532,14942245541958289244164),(533,136903425425432),(534,46733204037657),(535,59380406591561),(536,117656267792470),(538,139653010940109),(542,1148557009844371508),(543,16644776003),(545,314468808947915308549084954630),(547,8597137613633330126980),(550,15053020595190753755202),(552,14942245541958624788484),(553,138551150108828),(557,9408974512256620175567),(559,65289927250955562099204136),(560,574473699359210129510244614277),(564,1135024214086041652),(573,65289558329584886253420584),(574,7969930299079226761256),(585,2150158270771006118243476835762205),(586,101165338615860),(592,83568722870296),(599,46733271146516),(601,125906698272808),(606,1139494275454263349),(607,3726625152293264719880),(617,1139520662726672456),(625,3959857172),(628,1139480530552258585),(629,119989097627480888392753170),(636,3763590694734844469273),(638,125908377215129),(639,139104932896984),(641,1139537714687410376),(643,968378385838432296),(646,250089278182088114108220383238),(648,9408960999258379182132),(650,1040449724912705576),(651,16912228439),(654,8264843976389180170271),(655,125351506649129),(666,138553566339100),(676,1121514519010517044),(677,1031441972680376372),(679,140204444410057),(681,39034340671495),(683,46733271146525),(687,262468980658737288535316045844),(689,623991301004412292062035476521),(690,1139536614974365860),(692,76775054659769705311027350),(711,262469283369893120797105782809),(712,118209245290548),(715,119860794826885),(720,8523368657784918974599),(726,8264573738419761782809),(727,124807321944214),(729,572013783363952671),(734,9408969982263881269300),(737,9445881507353623863456),(750,16913187028),(759,140204712976574),(761,15436906723),(763,9371648634557662142485),(764,77379960255384546129690686),(768,53332622827593),(774,7969952807728964640904),(777,140204444491929),(778,454892702174257172),(779,3020234781),(785,138548935122997),(787,6936804518167793008680),(788,116560917160020),(796,42540468493654020131023578260699455529),(798,1044962121573064870),(799,1117016416941883512),(800,8523364120095532040232),(801,1143998428059172916),(805,628933992004022678523167973401),(809,1031425479670136872),(810,15033172055),(814,1040432680804614184),(815,3800421137436625043487),(816,139104932528168),(818,8560118003802200670248),(821,109959686398024),(823,5704687645),(826,1819524075560099884),(830,963887424017506357),(834,15101239502),(841,1648378493358686254),(844,1153045214095122592),(845,123708883837075),(853,328791912607883289),(883,53332622827537),(885,1008923972798693407),(889,56630687965263),(897,1144052860663316666),(898,1144030862041358423),(904,4685972948162437439538),(913,140204444418201),(921,1842042073696870441),(933,84122774044758),(935,1787965337157812228),(936,55531042054164),(937,1751958533056086060),(938,1823994134176776196),(939,3318039),(940,1842008532686258180),(942,963886878959804444),(944,3318025),(946,360328106927792153),(947,981897982155915292),(950,56631425687559),(952,139102583955552),(954,123709354000517),(957,1013428127350202503),(961,3252517),(962,9408956494009484279928),(964,3350821),(966,3252519),(970,1769972931565568044),(972,1783483730447679532),(974,1819512527466643500),(980,1148554809278373940),(981,14942340130748496445506),(983,69824827088921),(984,65289410570969868984828037),(986,139103321096222),(988,138552894742660),(990,3318085),(993,3252551),(995,3318087),(998,29139474259987),(999,14610298737421724516418),(1003,1819524075560075308),(1005,130303201681506),(1010,4021732516278267396127),(1027,1008886589873487968),(1032,1040449724912705683),(1034,1013428127350202515),(1036,98531513046213137300832328),(1038,16911859736),(1043,118209849376915),(1050,119989687954832939647385604),(1087,139103255052384),(1104,139103523487844),(1106,138548934582325),(1119,1819524075560017961),(1121,1153058408234164276),(1124,127007486189734),(1128,1139511871331786804),(1140,846777896961876020),(1147,8412152194057900466201),(1148,117660428787798),(1149,564565342824865011926733070377),(1152,83571407331352),(1154,262465353659949041510424715268),(1156,1139528367763800092),(1158,14647043593583743614985),(1166,626462345268452126863758008345),(1170,828744798835220500),(1172,101167016362044),(1194,138548666359831),(1202,140754200231988),(1209,262463237855234218180017823750),(1215,6571775565405392154013883672100868),(1224,29140078272537),(1227,1139536614907257008),(1229,139098758258740),(1235,9261238419633185267764),(1237,103366442385460),(1238,436896997308620825),(1239,1139511871331672116),(1241,463922444504735766),(1242,1076464776492998806),(1248,140754200363060),(1252,130306355789908),(1254,977347095474798616),(1256,1819512527667970077),(1259,977365238222061640),(1260,828760199582089268),(1261,977365238222078024),(1264,76169374120717993496444980),(1269,1144015470489403444),(1271,136904298799288),(1273,101166815035444),(1274,81918515552281),(1275,262470492037476332793191841836),(1276,1144053407868239900),(1280,959370087072161844),(1281,62870046267194771252543621),(1284,65288783462737805420044340),(1288,3726571094801937383449),(1290,262463237929012188375112933380),(1291,463926291520200745),(1299,1026922426577354792),(1301,14942159953224739758086),(1303,65289410679057909309022260),(1306,46733808001044),(1307,636377652609994393283309281332),(1308,968358592548855860),(1309,69824827088918),(1310,17114325164),(1312,91263022112793),(1313,29140413816852),(1315,1013398437112283152),(1319,1121512867863625752),(1320,65288783381671362859958405),(1321,3726625148993387438100),(1326,65289927187891973176582196),(1328,1135032463845400645),(1334,8523620439),(1336,68010047175509187411091508),(1337,8523218975),(1338,4685968450061643268132),(1343,2150190453584585897409895756611588),(1347,954848892909838389),(1349,141303956013140),(1352,9335097462319832735908),(1354,125904350126132),(1355,69825498578975),(1360,122060220833945),(1362,91269733990452),(1363,9187491968584946090036),(1366,77380550686333686760734924),(1368,47830836387848),(1369,391853302507364377),(1370,9371513490831155994649),(1371,360328107062009881),(1377,46732801245204),(1378,40134926082068),(1379,328801260268757017),(1380,11879309343),(1383,22541666271249),(1389,10133643284),(1392,8523317279),(1394,101166211055668),(1396,17249017982),(1402,17614360282423148789742580149585592324),(1406,3800421132488487018521),(1409,108307600261140),(1410,29139809804293),(1414,46732801155080),(1416,2576128490155799620174094239342621),(1418,463893304023654407),(1419,1826913),(1421,7969961794035753451544),(1422,14499438108649850052614),(1424,954847243776589908),(1425,725163654659670032),(1426,40134926082070),(1429,123709488275657),(1430,1134954939752456217),(1431,1135017063098949657),(1432,137454121820307),(1436,69827176357919),(1439,9371648620261259255829),(1440,4026867729),(1444,136901614051380),(1446,4685936913317500280857),(1447,972895731307806868),(1450,139103657705574),(1455,495452589698629654),(1460,17047216301),(1461,117657945956485),(1465,118761685827731),(1466,454910296507842580),(1472,1013428127752904905),(1478,55531042127949),(1483,1121524414547656776),(1485,8523395679382079217814),(1487,576949881743031782161312530582),(1490,116011832107030),(1493,1153060609606852796),(1494,463918595878494230),(1499,127008962560166),(1501,1153061709319626942),(1502,1126026365982359730),(1510,60480052568102),(1512,70126110225840185393356998),(1513,116005255422025),(1514,101167016493119),(1516,56631627399206),(1525,1134991228535971977),(1526,572017632728301606),(1530,3557163037),(1532,69822545387549),(1537,9371972920119111884869),(1539,4021732515179024228398),(1542,436900845800972297),(1550,1153058408234655928),(1551,1153061709319749822),(1553,1130522268155822230),(1554,22541934731269),(1555,6510305311),(1557,572018182081609791),(1558,1148554809278390456),(1559,46731995848709),(1560,25994340227052891329839108),(1562,8523620443),(1563,59380540940324),(1564,46731324760083),(1567,972895731106521223),(1570,9261238420729274294334),(1571,1819512527466668073),(1572,65289669037080275546341511),(1574,3726625152843020312601),(1576,463918595274121235),(1578,14647097636780345909273),(1583,454903699236659205),(1584,4021795574921199894572),(1585,10847149439983603220503),(1587,486444287844851717),(1591,1040449725718405270),(1592,8523309085),(1593,1040453574143418569),(1599,8264848494286016135264),(1603,56631426293839),(1606,59380540940356),(1608,8523218991),(1609,51682885181459),(1611,8523595835),(1612,262470492295739760873408970758),(1615,56631627014151),(1616,628938526951513701686440427536),(1617,40133852299281),(1618,1548350),(1619,8523317307),(1620,207993875794555024665588318212),(1627,55531042119757),(1633,56631627382820),(1640,1153060608197230779),(1642,8523210793),(1647,8523620383),(1648,122408425186410819356295234),(1652,25841275027464),(1653,6510190665),(1655,8302003220902125445140),(1661,1148554807667523737),(1665,140204712960188),(1666,8560262138234951311495),(1671,999917878962102407),(1681,65289853509024612403519621),(1697,140204444393673),(1709,454910296508121096),(1711,569520428118590078569229238409),(1714,999917878962176153),(1720,6510272543),(1727,175654130839355399),(1729,140754200338616),(1734,139104932896952),(1735,3557138452),(1738,6644473876),(1739,1121522215726686392),(1741,454917444139032612),(1743,9445795942809799827632),(1744,1324083581899038729),(1753,8449631216137508806790),(1754,46731190542358),(1755,4161085457),(1757,29139004497942),(1761,139103321096220),(1770,8449581680390569533588),(1771,1135033561142566982),(1773,972895731106570390),(1775,140204444418249),(1787,10847149439983603220486),(1803,7181492294),(1813,999919528296767638),(1814,986407080079573087),(1820,4161183773),(1832,139103321096259),(1839,139102515650588),(1841,9150125540348877152281),(1845,1753155),(1849,4026900521),(1852,1013431976379072665),(1856,136904298913976),(1857,828760191997779988),(1860,118207835963539),(1869,725163659088871452),(1870,139653010940110),(1880,32038674249289998237229062),(1882,1008926177124515936),(1886,122060287959187),(1887,454892702778335252),(1893,11953981098307493601284),(1895,47830836387860),(1896,14905446626656212295709),(1897,64987179116064012466552977),(1898,1819512527668027438),(1899,47831507476487),(1911,139098757791774),(1915,1013398437112299536),(1923,4685936917166730846270),(1926,29140078370836),(1935,328789163828871193),(1948,572013783632502857),(1950,55528357437448),(1952,1783483730783207455),(1955,1139536065150615580),(1956,1139536056761974812),(1958,77380661420840224095264902),(1959,1139536613296603300)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2751765 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ef407b83cb073d 0x2b145828ceb00a7 0xad42768cdf117e 0x17d44c380830826) (w 0x14402c89508157 0x7943e68054862b 0xc54055897b1422 0x261c0238413056a)) (q (w 0x2cc4b7405592c2 0x11c20982b500aa 0x8341f38bb680ab 0x7741db8231158e) (w 0x20c33d83fd0792 0x33ac27c80528157 0x337c45f8ac5160a 0x20c20982b509da))) (q (q (w 0x253a029c0ab0a3e 0x104c029805909f2 0x11c05b80510156 0x13e44af405380aa) (w 0x15402380530156 0x20c58681ea80a7 0x14c05584f90ba6 0x2562029c04700aa)) (q (w 0x7f202ac05100b2 0x1aac43a898d01d6 0x14c4b4897700aa 0x260a02ac413008e) (w 0x14c023805509f2 0x20c121831680ab 0x14e023805300aa 0x7c05584f91309)))) (q (q (q (w 0x11c02980c30456 0x11c1ba891d00a2 0x14402980c30826 0x2ac2be817280ab) (w 0x2ce0288413003e 0xd544b588fb0199 0x8ac06180550166 0x11c209805100a6)) (q (w 0x14c25e8b2c80a7 0x7c44c4047808e 0x7c4bc40539112 0x30340b4405592ba) (w 0x2ce0a189ad0b4a 0x17b45e687110741 0x1e0c3d180b90592 0x2de3cc87951d62))) (q (q (w 0x2da066c26f1921 0x30c41af82df01c6 0x328c0cc8cdf0546 0x1e40388d8f02ca) (w 0x325a05bc0cd02d6 0x137c2918eb10b32 0xadc489890f0c3e 0x2dc1d483ad087e)) (q (w 0x363c09d8071019a 0x66436f816502d6 0x10443b640b780a2 0x59c0a58001193e) (w 0x222a0a1c783121a 0x7ae44b81738f6a 0xc16f80b90ea2 0x1e643ab87830286))))) (q (q (q (q (w 0x7aa0a1c0470f3a 0x1c6436281eb89e6 0x11c05b86910712 0x138c05b81990286) (w 0xce45394143808e 0xbe436681ea8487 0x25741aa88a083d7 0x50c1b281ea8547)) (q (w 0x11c05b81990486 0x7ae728892e8287 0x2dc0a18917056e 0x1ef41e540b7808e) (w 0x19d4675839f15ea 0xe8c1ce8031070a 0x33407b81050212 0xeea0a1c19919be))) (q (q (w 0x1d5448683f1020e 0x3b54121c7990f7a 0x4240cc814306be 0x50e06680f7020a) (w 0x37dc30e84191855 0x1c458e878b0426 0x84c12581688427 0xe8c13a82f70d96)) (q (w 0x337c0a183650536 0x50e06680f7020a 0xdcc0a18e5f125d 0x40408484130ba6) (w 0x1d541f883ba8287 0xc457a82138f7a 0xe8c1c483850cea 0x3dc0828109073a)))) (q (q (q (w 0x90e121879c8063 0x664018835f019a 0xc607b81050212 0x1c54237856103ed) (w 0x65430e84170832 0x1de40b48da11bee 0x2c743a78c310f16 0x65607b8101020a)) (q (w 0x1b340ca83f10291 0x9e417b86c70d96 0xa6c1d1820904ea 0x2b8412982570332) (w 0x11c05b803106ca 0xc40f589168063 0x11c05b81090286 0x2de02980508063))) (q (q (w 0xa743c384110c39 0xd2c1d08755052e 0x2dc02f8a15027a 0x5940b5807100f2) (w 0x1c605a897880bf 0xc40238d8f00bd 0x258c00f899880bf 0x144018805f00f3)) (q (w 0x244c00f893280bf 0xa641c18242816b 0x27e205bc3a3073a 0x19f409ec051003e) (w 0xdd40298109016e 0x41407b84130ba6 0x1e405a83e90186 0xc1402040b780a2)))))) (q (q (q (q (q (w 0x30dc09e896b1142 0xd9410483a304ea 0x104c2e98375016e 0x30c03c80b507d2) (w 0x7c180404180a2 0x15f44a540b780a2 0x10403880b7027b 0x17c08480510186)) (q (w 0x1440238031016a 0x1060d788968063 0x17e0288b4d000a 0x144002813f0081) (w 0x2f419e404180be 0x2d7c36484d9091a 0x31441f689b3175a 0xc4213804080bf))) (q (q (w 0x1065628031808e 0x29fc3ce8a110425 0x4240418413056a 0x329a038c0f7020a) (w 0xb0c78f40b786be 0x2dc03880bd83be 0x2de04182330332 0xad40388a7f19d1)) (q (w 0x3dc08280830826 0xd7c482805280e3 0x41420982b500e2 0x2f402880b700f2) (w 0x10601880470082 0x119479c811d0899 0x1bcc20982b515fa 0x1c61f68e17156e)))) (q (q (q (w 0x2b1408283a50041 0x1bcc232807100be 0xfb457e8005156e 0x11c01882b50082) (w 0x1eaa018c41300a2 0x33ac61a8ce10c02 0x7c48088528083 0x17e0288031008f)) (q (w 0x1c63378585105d 0x18205bc8350c3d 0x1c442040618b0e 0xc402f88450afa) (w 0xdbc018884310a2 0x21b2018c0510062 0xbe202fc98d03da 0x5aa038c2dd06c6))) (q (q (w 0x21c05ec165009a 0x257a043c16502d6 0x1b9a07bc985003e 0x47676a89f719c2) (w 0x30c209fcb1718e5 0x59405e80290492 0x4fc443810902d6 0x337c1bf8889110a)) (q (w 0x4242af88848053 0x251c49d857d126e 0xf8c5b9809e827f 0x10041ad888b0a66) (w 0x86c31e801a8287 0x29cc15e825110d2 0xe20a1c35b0286 0x2cac1f1821b0126))))) (q (q (q (q (w 0xfa409f814312ee 0x16144ae403986b6 0x17c01c896910ce 0xa601883e90052) (w 0x290431e801b10ed 0x8ac1ad801f0436 0x19f41ce401b80a2 0x25ac00685ef0702)) (q (w 0x30c028822b0036 0x6e0cc80510052 0xadc04f8345121d 0x242c489840116e6) (w 0x14436f891f087e 0x7f200dc0310036 0xfa40b6821b1192 0x12f40a282ef0bba))) (q (q (w 0x6c2828033084e 0x2b6c637401b8062 0x3cc1818b4e8053 0x17a014c52d0052) (w 0x66448f83e906fe 0x16449b40398a0a 0xc42be893a8127 0x110a04fc0310cd6)) (q (w 0x4244428c39017a 0xc4485809f126e 0x27e28281990036 0xe8436787130bad) (w 0x38c75f822d039a 0x13422182df0f9a 0x38e399816502d6 0x38a075c0eb032d)))) (q (q (q (w 0x14140cc8cdf06f6 0x27c00d802903a6 0x370c4a640e38072 0x21a412e83de827f) (w 0x52666a81aa8287 0x138c09f81431dde 0x74c282819907d2 0x42409f41438052)) (q (w 0x74c1f480e30286 0x6c01c809f0052 0x4fa01cc5050332 0x3da04fc38b1c72) (w 0x32841db80eb03ae 0x5ac03583e910ee 0x42406f80b50332 0x8ac4a4802912b6))) (q (q (w 0xe40288505003e 0x39ca014c01b0062 0xa6014801b06ca 0x2a5c41584a51a45) (w 0x1ee44bb8897159e 0x31bc595852d0276 0x14428280c30802 0x3c340a488968073)) (q (w 0x256408480df885a 0x26544c680c30072 0x14140148947125e 0xa600d80510062) (w 0x244c4b183e9021d 0x514016843112ba 0x1dc02940398052 0x25ac322828a80ef))))))) (q (q (q (q (q (q (w 0x5141778039005a 0x5ea016c0310052 0xbc201cc5a31926 0x1e440d88215072e) (w 0x260c0f287cd0eaa 0x6c76b8b05006e 0x24bc018814505de 0xb44b485dd132a)) (q (w 0x376c030401b8052 0x14b426f8dbb0276 0xb608481d48053 0x662049c09300a1) (w 0x321c01540e38066 0x1d416f80b90bda 0x1e0c3c680870296 0x1e643b087570f8e))) (q (q (w 0x5940b580bd0f3a 0x292015c4e31b1e 0x2961f480878b16 0x242c014c029010d) (w 0x29601880e3014a 0x1414066837b0055 0x6c07180a519be 0x163c4ad402b8062)) (q (w 0x2d41f488770b16 0x141400f80e30056 0x10c2015c0510062 0x337c0ad40a58012) (w 0x29601580a5017b 0x5b2019c03312c5 0xcc066c3e90b16 0x1e006800681d7)))) (q (q (q (w 0x1c004891301d5 0xae028802b014a 0xe042d785651119 0x5ac09d822d0742) (w 0xdec0f281dd02ca 0x337c1d880870126 0x1b7c113803107d2 0x144015801b01c6)) (q (w 0xad401481d2810f 0x28d2014c02b010e 0x252c1db802d0212 0xdc7a786510cf6) (w 0x24e40ee81e51142 0x39ac07180390762 0xac00d80310052 0x4bc61f80ae8053))) (q (q (w 0x1da016c4df0a5a 0x21dc016895b0212 0x7c03c894907d2 0xb602886110a0a) (w 0xb401980cd000d 0x109c05a402d80a2 0xac1138029005a 0x6c01880510dbe)) (q (w 0x154c0b78bd88053 0xe245f6402b8212 0x582016c691041e 0xdf43ab806d018e) (w 0x1b1c36582df0cea 0x2fe40388bf5073a 0x4041b389911486 0x1d406b40398332))))) (q (q (q (q (w 0xc0b2816b0296 0x1a3c1fb40018002 0x2001c2ad1bee 0x1e543d1879d0eae) (w 0x187a000c19909c6 0x1d542a9876d1afe 0x405c86cb05be 0x6643ce87530efe)) (q (w 0xa000cd8f09c6 0x1e543c5879d0f8e 0x1b628280008007 0x370c49d819b12d9) (w 0x1b6282803900da 0x154c0b3804f17b1 0x138c0f48003193e 0x13e2f685050332))) (q (q (w 0x1ef46618ecb0bf9 0x1c62f68ed505ea 0x4140388ae102e5 0x14140cc806d009e) (w 0x13e018801b0052 0x20642dd87c30fcd 0x1b0c377861b0912 0xe2438c871d14e6)) (q (w 0xa036c69104de 0x42f6802b03d2 0x13c0848001885a 0xa4282819900da) (w 0x370a027c01b0062 0xe6274887f0072 0x6084806d0001 0x13c0198039000a)))) (q (q (q (w 0xc400d802900a2 0x244c595890e8073 0x109c48582b7122e 0x4bc1588022809f) (w 0x14b426f8c3f10d2 0x184449d894d07d2 0x1c62be893680db 0x2cac03ac09f110d)) (q (w 0x13c071806d00e2 0x1de67783de80db 0x3c340a4888b110a 0x38c0368109085a) (w 0x1f343aa406d809e 0x7942f681e70056 0x21e26989388057 0x228443f84e906a9))) (q (q (w 0x301c1e3409380da 0x1f3461b846b0a1a 0x24c0f28a17162a 0xa8a049c02d009e) (w 0x10b4786879d0056 0x1b404980050212 0xe4113802d01c6 0x6c014804f0dbe)) (q (w 0x256a015c03100a2 0x7c4a489791656 0xe43b880068073 0x16144bc403980a2) (w 0x1e41f4800d10ee 0xac01c84ed0506 0x1440188029009e 0xefa015c40d0053)))))) (q (q (q (q (q (w 0x25644bb89471656 0xe6014802b0062 0xa0c4ca892f0001 0xac01c810901be) (w 0x265449780310036 0x145c06140018052 0x6e02880290002 0x6c4bb83e90a69)) (q (w 0x26840068995125e 0x602880290002 0x6e49c801f1291 0xa643b801f10cd) (w 0x221a015c00d12b5 0xe6c42940399656 0xd9c0008051003e 0x94415e8585105e))) (q (q (w 0x2144018883f043e 0x337c429404f8002 0x13c4228051003e 0x442188310002) (w 0x1b6000836e809f 0xd3a027c04f00a2 0x20fc595804f0b0a 0x211a027c0010062)) (q (w 0x1324428804f034a 0x7c0188001107e 0xc6000884500a2 0x144018836f1085) (w 0x402880470002 0x14403680011086 0x1a40f089688003 0xc405880008063)))) (q (q (q (w 0x46c71c805e809f 0x13e02780510456 0xbb43a5809b14a1 0x82a02fc001065e) (w 0xaac0c382470242 0xba41758395011e 0xcbc192832316d2 0x28ec44b406d8002)) (q (w 0x2400081290276 0x2b2432e4079809e 0x4a4590809b110e 0x40028079065e) (w 0x93203cc051009e 0x4a4045814d011e 0x4197821b004e 0x1403c802786b6))) (q (q (w 0x63a03cc051009e 0x24e000818b05ce 0x13c28280790289 0x554320818c80f3) (w 0x137c2d0803f065e 0x26e00084310a62 0x26c013c4ed004d 0x44204dc61100f2)) (q (w 0x1e400080270b46 0x256a013c09b0c22 0x144013800d01aa 0x2f401385dc8137) (w 0x9c30880790136 0x26c28a80968137 0x1443088079004e 0x98404940278002))))) (q (q (q (q (w 0x145a03cc0010c1a 0x318c0d940938012 0x1b247a0873d0f1a 0x38e432f82c50702) (w 0x70443a88a517ea 0x28403c882b112e 0xfb404980690a86 0x38c4d08947065e)) (q (w 0x240138001028a 0x118413d822280f3 0x87c19780a70a8e 0x1e6013800100f2) (w 0xe0460f8bbb06b1 0x162c4338367073a 0x25ac4b480938e6a 0x514135807980f2))) (q (q (w 0x2ab204dc0270012 0x87c025847d0596 0x168c2ec8747094a 0x1e438786df0ba6) (w 0xacc27e8027028a 0x26c4a3854702ba 0x12e00080510012 0x12c03483990c45)) (q (w 0x1e4000809b128e 0x10c403c404b8012 0x12e02580310096 0x9c025800b0e09) (w 0x177405e807980a2 0x16cc0ad409b8096 0x9c0a28079126e 0x27e02585dd0506)))) (q (q (q (w 0xe643ae8bf902b5 0x177404d887f013e 0x1e4000804b00a2 0x2c05e896a80f3) (w 0x9c02585dd00f2 0x2e03c803100a2 0x175c23d8e2d053d 0x7c18e81c90ad2)) (q (w 0x67c0aa832f00a2 0x2c000853b014e 0xcec22f404b8ba6 0x57408a81211636) (w 0xcbc29d80a7031a 0x1604134407982aa 0x55443488750137 0x400580790096))) (q (q (w 0xb4474d409f97f2 0x3cc03c804b013e 0x14ec053819f031a 0x2c0008155065e) (w 0x2a846ed8e9c8097 0x174c04b853109be 0x40aa8051003e 0x2da406e40978016)) (q (w 0x86428382470cca 0x48463f82bd013f 0x6140e0818d14e6 0x9c00f850500be) (w 0x40aa832f00a2 0x28602580970016 0x864332830500d9 0x14400f80d118fe)))))))) (q (q (q (q (q (q (q (w 0x2c0008155065e 0x7c008809e80db 0x40aa832f00a2 0x85c1ca409f8016) (w 0x139c41380f10642 0xc1407440a585d6 0x366c17a8750814f 0x201c053896d0bda)) (q (w 0xe7415e809f014a 0xcbc036817f14e6 0x14144ed804f02aa 0x14dc1c58531129a) (w 0x28402580970002 0x13e028800b003e 0x7c04781830149 0x40aa832f00a2))) (q (q (w 0x13e050804f0016 0x2eac6ed8bd310d5 0x15f43a1876710ca 0x31141ae88a50b02) (w 0xe2c5fc8863073a 0x400581550812 0x9c170808e80db 0x9e005800102aa)) (q (w 0x25c027806d0a39 0x13c28e85370096 0x12c04b800b0002 0x1b629b888a809f) (w 0xcbc0c680f31249 0x27e005800102aa 0x13c02580971115 0x3a6c1b3809e8143)))) (q (q (q (w 0x40508027033e 0x13c02580970016 0x12c04b804f00da 0x17a013c00b0002) (w 0x25c02a85370382 0x1414000805100f2 0x14c404f404b8016 0xbac18d808f12b6)) (q (w 0x2c00f800105b6 0xd9c494836700a2 0x1414013804b0052 0x40aa832f00a2) (w 0x3a74550400b8016 0x137c6ed8051003e 0x10e2013c00102aa 0x15a42488175088e))) (q (q (w 0x343c201804b886a 0x14400f80110122 0x472008c00102aa 0x19bc591404f86ca) (w 0x17e0628cdf110e 0x1b60008b171ac9 0x99c0278b8d1119 0x30d46db8b41070a)) (q (w 0xf466f8887101e 0x2c66a800102ba 0x8dc143818900be 0x1b426884e509ce) (w 0x66400081550022 0x221a008c0270a0a 0x5d41db8cdf09ea 0xbec292856909a2))))) (q (q (q (q (w 0x408a81210676 0x13e0798051003e 0x337c443866f10a9 0x40aa8011009e) (w 0x16405f4011804e 0x1440138011009f 0x253458181748023 0x49463f856909a2)) (q (w 0x68c148834d01e6 0xe2c28e8db71046 0x40aa801f1116 0x16600880510016) (w 0x2dcc0ce8407002d 0x22415282fb086a 0x14400f818901ce 0x40df8155026e))) (q (q (w 0x8e423f801c80bf 0x1244bb85790b1a 0x3cc0928c7f129a 0x14746db882300be) (w 0x664000888b0716 0x16449d800b0a0a 0xafc0a340118022 0x162c06140598016)) (q (w 0xa7a02fc0510a0a 0x149c71587ab08c6 0x309c2eb85990b52 0xe841d183871daa) (w 0x18c0d1882d058e 0x2c0ae803d00be 0x14c0cc800102aa 0x14400f89790a0a)))) (q (q (q (w 0x9c2ab895a80bf 0x141402f802906ce 0x343a013c051003e 0x18c19d80910096) (w 0x1fc09281150242 0x7c4bc800102aa 0xdaa025c02700a2 0xfc024839d070e)) (q (w 0x4005815d007a 0xd9c07985050332 0x18e257895a80bf 0x12c014836700be) (w 0x1414029802701e6 0xdaa013c051003e 0x1241ce83a30532 0x2c0ae803d007e))) (q (q (w 0x3cc28281990002 0x44013404b86ce 0x14ec02783748023 0x4428280010a62) (w 0x8a405b402780a2 0x2b0c1248d9503c6 0x1e644bb850312de 0x57401e8cd514e6)) (q (w 0x428283750332 0x294c4b68f0d09c6 0x9c4ed800b129a 0x400885310a76) (w 0x140c4b6404f8a0a 0x2ec118896f071e 0x1d5417a897700e6 0x57401e88bf15c2)))))) (q (q (q (q (q (w 0x2c28283750332 0x253408680fd0002 0x14144ed853b009e 0x40088531004e) (w 0x2ef2008c0271116 0x2c0008703013a 0xbac27380f10b0a 0x2443d88b1b1022)) (q (w 0x102400f815d04d2 0x1440e085370312 0x9e008800102aa 0x39c5f582f30d35) (w 0x225c1c58db71056 0x14dc0aa81890016 0x9c2c280010382 0x161406140278022))) (q (q (w 0x9c00880510a0a 0x10242c1801c804f 0x41a4853702a6 0x45409080230022) (w 0x2a00ec001004e 0x7431140279682 0x18b43158a90809f 0x994193886b040a)) (q (w 0x6841a98d5b002e 0x3a241f385c51abe 0x2dcc75e82eb09ce 0x25404488630046) (w 0x624769886500d6 0x554204800b0afa 0x2a1a029c0010a6e 0x36cc36e405f8afa)))) (q (q (q (w 0x3af417584e70b8a 0x127c73c406d96e6 0xec50180cf04c6 0x294c435806d0272) (w 0x218c02f803f10ca 0x10240fa8c450136 0x14c079853702aa 0xe2c6db8a47101a)) (q (w 0xee0058bf90002 0x2da443582051521 0x2e7c3168a53002e 0x209c43285c50642) (w 0x3af415882eb09ce 0x8c431803f16e6 0x60401a80a30112 0x1024028801f0016))) (q (q (w 0x3cc000853702aa 0x291c40680530076 0x2c5fc838b1b6e 0x44000801d009e) (w 0xee064800a806b 0x3a2403686fb0341 0x3b4c04a8023007f 0xdac44680490312)) (q (w 0x15f4443810b0c2a 0x1024005815d007a 0xd9c000853702aa 0x12bc443405390aa) (w 0x203c02980f30afa 0xd9c02c803b1dee 0x664027803510aa 0x7400080110a0a))))) (q (q (q (q (w 0x7c59f82d2806b 0xfc07b404f80a2 0x22404a8a530046 0x3b4c0c4895b0036) (w 0x7c282800b0afa 0x14dc0aa840900a2 0x2e00081c5009e 0x20b4005804b00c5)) (q (w 0xd9c061804f004e 0x7c28280350052 0x2e00e801100a2 0x2c4448009112d) (w 0x7600580308023 0x1a44a58cdf0021 0x24c4b540278016 0x2c4a58969004e))) (q (q (w 0xd65fc8010804f 0x9c00ec5d30039 0x1a405e8006804f 0x25a401384ed00a2) (w 0x35c400ec01d0016 0x4600580690022 0x9e005816d0afe 0xfe39e82d90d09)) (q (w 0x71401f80350665 0x9c004803b1056 0x7400080110a86 0x2f4034400180a2) (w 0x2564006895b0016 0x14400e80050002 0x3403a895a8017 0x14400e80050002)))) (q (q (q (w 0x44ac800b0ba6 0x6028801d000a 0x190a005c9d11621 0x4ac00f801182aa) (w 0x2d24007401d8002 0x376a007c0011186 0x18400e800f029e 0x17429884df07ba)) (q (w 0x242a5400f8002 0x3e000800f00ba 0x214400eccdf01f5 0x145c00080c3001e) (w 0x2b1407a8242804f 0x2141378361184a 0x29cc570829b131a 0x251c44b80430716))) (q (q (w 0x30c2bf8b2b10ea 0x24bc42884ed12d2 0x9c4bb800f132a 0x86406940358002) (w 0x3cc234839d02ca 0xca4259865306ba 0xee000800f10a2 0xfb40b4802f0041)) (q (w 0x860418afd158a 0x10ca017c00f12a9 0x3cc0358dd5174a 0x1324017816502d2) (w 0x844a383d30a7e 0x141402181450076 0x17d40138977006a 0x24bc007885109da))))))) (q (q (q (q (q (q (w 0x6e432940218002 0x3c421832902b2 0x9e00080210012 0x85c1ce80d302c9) (w 0x194c1ae827301e6 0x8401383290966 0x17d407240278002 0x2400e801a805f)) (q (w 0xdc27680711276 0x4010800f005e 0xd60078046805f 0x3c01a857d1089) (w 0x407d80358042 0x185c4e887d6808f 0x335420982b50082 0x400e80348097))) (q (q (w 0xde41e28028803b 0x2b14079830d06ba 0x7404582e3008e 0x8400484ed01c6) (w 0xd420982b5003e 0x760008027005e 0x309430b8c710485 0x5a406d858b10d2)) (q (w 0xad404184ed158a 0x25bc00f89790826 0x25bc016857d0156 0x6642be80ab12f2) (w 0x9c0178035003a 0x760108009003e 0x9c004804b1211 0x8427680870066)))) (q (q (q (w 0x182013c01d006e 0x9c4b58d0305ae 0x9e0108009003a 0x74013835512b9) (w 0xd0a00ec0210012 0xb8c19685490032 0x744ce852f049e 0x15f44ba40198002)) (q (w 0x6400a825a8043 0x740108001003a 0x14bc27f40278032 0x267a00cc019004e) (w 0x644b38a6d0232 0x2674010801d133a 0xdc597401d803a 0x214400c82850076))) (q (q (w 0x3342007c01d001e 0xf6200cc00106e2 0x74010c0010e7e 0x152c421400f801e) (w 0x4ac008401d8002 0x2cac14040118002 0x6a2013c0010a5a 0xb633d8ca50002)) (q (w 0x33ac61a8cd50015 0xbe040800b8082 0x49c08b82e50471 0xaea019c00101e6) (w 0xa0c14240358002 0x23404c8022806f 0x10600083068077 0xc22023c0010615))))) (q (q (q (q (w 0x4186404b8002 0x146000830e809f 0x45a029c0010261 0x408f40598002) (w 0x17e000812680bb 0xb8a030c0010265 0x410040638002 0x1b6000820280d7)) (q (w 0xde2038c001134d 0x44d540738002 0x1e600089ae80eb 0xa2203fc0011381) (w 0x44ec40818002 0x21e00089e0810b 0x9da044c00104e5 0x44f9408f8002))) (q (q (w 0x24e0008a088123 0x16f204ac0010625 0x414640978002 0x276000825e8133) (w 0x32a204fc0010a21 0x447b40a18002 0x29e0008294814b 0x289a055c00103a1)) (q (w 0x451740af8002 0x2de00088e88163 0x28e205cc001146d 0x412a40bd8002) (w 0x31e0008a5c818b 0xb32064c0011529 0x44cd40cd8002 0x34600081f0819f)))) (q (q (q (w 0x27aa069c0011549 0x421e40d58002 0x36e00088d081af 0x259206ec00103fd) (w 0x450040df8002 0x39e00080ee81cb 0x2a9a021c0010085 0x457240e98002)) (q (w 0x3be00081da81d7 0x2072078c00102f1 0x40b840f78002 0x406000846881fb) (w 0xcb2082c0010655 0x409141098002 0x436000812a8217 0x29c2087c0010259))) (q (q (w 0x40fd41118002 0x3ee00080fa822b 0x1ea208bc00103f1 0x419441198002) (w 0x47600081f28237 0x164208fc0010439 0x40e541218002 0x49600084b28247)) (q (w 0x4d2093c0010ca5 0x431341298002 0x4b600084948257 0x158a097c00106ed) (w 0x40ac41318002 0x5600080148267 0x44a09ac0010551 0x40db41138002)))))) (q (q (q (q (q (w 0x20415782708003 0x1d0c00c82cf132e 0x1d6410880d08103 0x3a44a241378f12) (w 0x64c2b040e9907e 0x4e637785b109aa 0x4fe2ee803707b5 0x25d2015c02b12ad)) (q (w 0x344b5414380aa 0x34429414592ce 0xc141a34147909e 0x18c07b8089042e) (w 0x456092811b022a 0x4941ae80631d05 0x45408d812701e6 0x5406c895a822b))) (q (q (w 0x308c04c40d9801e 0x4b429b81210622 0x18c06481050e96 0x663a180190a0a) (w 0x1efc118897f01c1 0x185c09b81dd0486 0x3fc07a804f19aa 0x24dc0418ac501e6)) (q (w 0x1c341ef86d31702 0x14140cc80630bea 0x45400a895b121e 0x21943a1804312a2) (w 0x36400c88410b0a 0x17d44e48629001e 0x3c4ac801512b6 0x133418884388133)))) (q (q (q (w 0x4b44ed86510146 0x211441180c9020a 0x18c1c58cdf1b6e 0x28e20981150a0a) (w 0xc4419a8d050391 0x33c096853b0046 0x194403180c9020a 0x28c07b883101b3)) (q (w 0x8c403d84288147 0x77410689d10092 0x3ac434802301e6 0x1d2c096804b00ea) (w 0xd740648105019e 0x337c57088451276 0x3354282819900c6 0x12601e81150132))) (q (q (w 0x222c442802f10a9 0x4542828199019e 0xf405180491062 0xbe021839101ee) (w 0x2b1a024ccdf12ed 0x19441f3893b0772 0x12ec06086bb0946 0x1ee08a84631d6a)) (q (w 0x1ec4b7868f0f9d 0x16c42bc813504e2 0x325c434868d0b32 0x19ec19f836101c2) (w 0x245c4118c550292 0xaf4161804919be 0xe2c5708a731b6e 0x26402185050332))))) (q (q (q (q (w 0x1bc0684049822a 0x311c3cc84510f06 0x66408a85f50586 0x1142037c0990a0a) (w 0x454623806f0422 0x1be04c85050332 0x30c402781dd0175 0xbc02480fa80f7)) (q (w 0x176c2538032805f 0x1d2c06c80e70036 0x6640a380c9020a 0x26400785050286) (w 0xbfc15c89b48067 0x1ac03686bb04e2 0x20b419f802d099a 0xb0c163806f1e82))) (q (q (w 0x45403182bd057e 0x19ec04c85050332 0x43c01a402d8ca2 0x834416832705fe) (w 0xa411a822f00fa 0xfbc1c0836904fa 0x315401683a10746 0x8ac05a819900c6)) (q (w 0x340218c2f0a0a 0x226408a8099001e 0x1ea014c00f001a 0x6d403980f301f2) (w 0x6c3258ac5164a 0xcc0ae8c2f0052 0x34061822b016a 0x4540218063001e)))) (q (q (q (w 0xbc0a180990332 0x544cf40298a0a 0xbc0148015933a 0x160c0e183188053) (w 0x524415836110ea 0x2b8414d8db7057a 0x14140cc838b14e6 0x26408a80f7125e)) (q (w 0x3dc264865101f6 0x186464c8ac6805b 0x325c068868f0b62 0x1d540a4878701c2) (w 0x17d41c581410536 0x5a461785050332 0x45456280f90106 0xb44a380fb0132))) (q (q (w 0x10c49780f7131a 0xbe37685f8805b 0xd744058bab099e 0x29cc5708db7057a) (w 0x45433d87430716 0x2032019c0191062 0xd842b885f903ea 0x36dc15e87990de2)) (q (w 0x29cc5708c550536 0x26428281990716 0xcc33d87430b0a 0x1c3c1538cd5056a) (w 0xb401980fb022a 0x192c0a3402d8052 0x30c2c28019054e 0x264282800f001a))))))))) (q (q (q (q (q (q (q (w 0x5401681150052 0x42c0734015805a 0x8407b4019820a 0x12a014c0150043) (w 0x251c570835d13ea 0x18c6c18d8d15d2 0xa400a81091b2e 0x5601480fb022a)) (q (w 0x3c1418cdf0055 0xa600a8069003a 0x10aa016c00f0541 0x7400780290506) (w 0x3c1c49b4029802a 0x4141c585b70102 0xa0c5aa82210056 0x74021800f0bba))) (q (q (w 0x760108029002a 0x17743d783550dd5 0x7600e8015001e 0x862ee8007027d) (w 0x514016800d027d 0x54007801d0056 0x3c5458d82803b 0x5401b801d0212)) (q (w 0x54444401d803a 0x744434015803a 0x3e00a8283001e 0xdb200ac4530449) (w 0x44480401d871a 0x2dc01140298e1e 0x337c07d402d81ca 0xa605f80290067)))) (q (q (q (w 0xd602e80610045 0x10e0308117008d 0x39a014c0290861 0x10c011805d02ae) (w 0x126031811b0266 0x1d9423385b118c1 0xf0463383410912 0x25cc050809d18be)) (q (w 0x2b140cc8ae10282 0x20c79e816919aa 0x24ec024888b00bb 0x245c0088027108a) (w 0xa44b6894d12ba 0x2c42008c00f0e1e 0x9c2013ccb70926 0x2f40288353023a))) (q (q (w 0xa6095802300b2 0xa6014808901ed 0x4cc48080010242 0x33c41840598236) (w 0x64418406981ee 0x3aa00cccdf015a 0x48429d8b9b084a 0x9c2ed406b820a)) (q (w 0x1ac423882f0c2e 0x642eb85990b4e 0x335401e8cdf015a 0x1a200cc00f186a) (w 0x2da4103402799be 0x39c044805f00ea 0x3c08280010242 0x20bc005883e80bf))))) (q (q (q (q (w 0x175c2d380f700be 0x337c0568019004e 0xcc387803d00b2 0xa2005c0110332) (w 0x48400081050266 0x17c07b4019908a 0x6642281550032 0x9e06d80790045)) (q (w 0xa6099811b12ee 0xd840018417023d 0xd2c14d85ed17b2 0x86c1c0896f073a) (w 0x1340758321041a 0x8ec0b2816b0276 0x18c08d802910d2 0x57448b896d0332))) (q (q (w 0xa6c0a44003801e 0x325c44580298716 0xce3878019122e 0x8a43e483f717b1) (w 0x41c2ff8c4d0eb2 0x1a4c1e18cb70bda 0x16c43fc87cf003a 0x30e462a80290b72)) (q (w 0x7666a8c2f14e6 0x25b40cc80331116 0x2c00c8003122e 0xecc00780110e1e) (w 0x18408b80508007 0x352005c0e50046 0x29b4001401182aa 0xce3d780fa8033)))) (q (q (q (w 0x85c10c80890015 0x214103400b8236 0x1661b7884e809b 0x17e00788a11305) (w 0xe00180190ca9 0x14cc264821f04d9 0xf7a00cc00f0afa 0x41400880ef04b2)) (q (w 0x942008c0030e1e 0x3c7a340619592 0xa664b802880d3 0xc034810300ed) (w 0x57a034c00f12be 0xe8414d80fb04de 0x5ac09d83210702 0x9c435810302ca))) (q (q (w 0x24f448d80af0266 0x15f44a7806300d2 0xc4af8011108e 0x3d22036c00f1306) (w 0x1b4037cac50206 0x15f44a78069127a 0xc2e98011108e 0x1a6007898312be)) (q (w 0x1324200864517a1 0x21aa036c00f0a66 0x3ac013813b1b6a 0x260c057821b0266) (w 0x1b449e806f001e 0x15f44a7806912f6 0x4442380030ba6 0x9e007898312be)))))) (q (q (q (q (q (w 0x17a034c1091d01 0x3da013c0270a0a 0x1ce001806f8afa 0x3cc40a8b75107d) (w 0x2dc02581dd0046 0x18c420858100ea 0x2b84056809080ef 0xc03b835d0112)) (q (w 0x9c008811b0266 0x196032802280ef 0xc3a1802f0e19 0x20fc0368848805f) (w 0x27dc1e1842f191a 0xf42b8801708fe 0xd8401786771082 0x133c2c0882f0272))) (q (q (w 0xaf4161835d0b0a 0x36dc5398ae11016 0x335442080030716 0x66403b80111062) (w 0xc2e980f70062 0xba008c073004e 0x18401c40318cee 0xc5958959043e)) (q (w 0xec1db823e8073 0x205414f8c8d0046 0xbc2c086770ef6 0x2b8415e881f06ba) (w 0x13241c58a731b6e 0x15c4595806d12a2 0xe407d80030a66 0xbe0018b2b12b2)))) (q (q (q (w 0x209c05483e71bad 0x32c00984e716e6 0x14cc128811b0266 0x225a009c21f0992) (w 0x4c15e8a730032 0x7401440138006 0x24bc01885fa8033 0xd7400c83a7075a)) (q (w 0xe2c5398ae1057a 0xbc00980fb003b 0x4e0cc80030992 0x1244ac8a610129) (w 0x9c570835d0236 0x86c5de4029801e 0x139c0ab8827019a 0x4cc09780b70046))) (q (q (w 0xbe00780630236 0xa6570835d0052 0x3ea018c2170111 0x9c00880130052) (w 0x251c00c805c8053 0x9c0cc8011125e 0x6402e89368073 0xc01c857d056a)) (q (w 0x9c00880130332 0x4e00880fb0052 0x19dc34681dd14e9 0xd746cf86bf00ea) (w 0xe2c5398ae1057a 0x87c00184c90e86 0x4f200cc8890236 0xc2648963003a))))) (q (q (q (q (w 0x25a400c888912d2 0x3cc5ba813c8033 0x18c03a804b03ba 0xc4b488f90236) (w 0x4c00880191272 0x174444401d804e 0x6449c801d0322 0x4c48980270022)) (q (w 0x4e00480f68023 0x1d0c38687db00e9 0x177437686c306ba 0x4c4438b3915c2) (w 0x9c00180050a0a 0x3b407b40198022 0x7600885050006 0x62013c7af1129))) (q (q (w 0xcc008836f020a 0x7600e80198022 0xa6007804d008d 0x7400c80270021) (w 0x27bc14183568033 0x1414001810902fa 0xb2001c0110032 0x94055831f002a)) (q (w 0x214a008c10900c6 0x560018843003e 0x48c00b806300cd 0x34a00cc735034e) (w 0x18c00580430e96 0xc41f2401d8236 0x740158021005e 0xc07b8063002a)))) (q (q (q (w 0x14140048006803b 0x1e00180f7003a 0x7601180971661 0x4bc0058a3d063d) (w 0x46c03180c312d6 0x864080400b8006 0x46c031832301ce 0xe8c23587e48043)) (q (w 0xd7461b85ff073a 0x3cc023804b03ba 0x8409d816501f6 0x17b41a5800b0012) (w 0x46c024800700be 0xe4c160400980c6 0x72005c11b00c6 0x85c5ea401d806a))) (q (q (w 0xbc1ae8089073a 0x25ac4d0811b00c6 0x24015800d000a 0x8f403a40098006) (w 0xc7c02d8a3d023a 0x29c00e82190646 0x2c08d80630086 0x2674044802e803b)) (q (w 0x267c00e800b028a 0xc30885f30012 0x740158283001e 0x18442f98009133e) (w 0x32004c00f0006 0xc2f9898f003a 0xd74028400b801e 0x5941ce811701e6))))))) (q (q (q (q (q (q (w 0x4ec08d896b05fe 0xd74027401d8006 0x5941ce808b01e6 0xe0409d801d000a) (w 0x18c10d8323063e 0x24003800b0236 0x16c01a40078006 0x4740208047047a)) (q (w 0xc7c003800d147a 0x24005821b0646 0x262a003c11b00c6 0x24003899f0226) (w 0x27bc4bc40078006 0x19844d040098006 0x5dc00180070662 0x312431f4007800e))) (q (q (w 0x3c2005c53f0bca 0x214c4ad801d8116 0x293c67d40218006 0xc0158841126e) (w 0x9e00a884e8047 0x3d32016c723107d 0x10ec31582450172 0x6b42cb823f0392)) (q (w 0x314058807109c2 0x28f449c831f0a8e 0x1140a8815501fa 0x3c40738029010a) (w 0x18c08681050252 0x8c0098027000e 0x196c01640138042 0x1b7c08489cd0dd2)))) (q (q (q (w 0x214a009c0210026 0xfa00ec003003a 0x179c0b140278382 0x1dd40498a3d0262) (w 0x41401480850ee2 0x9c086801f00c6 0x4c00e85d313ae 0x1914098401f800e)) (q (w 0x15ec00b857d08b6 0x15bc013801f01d2 0x7400985d313ae 0x210a00bc00f000e) (w 0x2cac29f8ddf00b2 0x4c00e8017107e 0x4c011895a8027 0xcdc05240138006))) (q (q (w 0x4c00780070006 0x76199896a802f 0x7e00189491656 0x7c4cf81090011) (w 0xc4a4801712f2 0x2946b880fa8013 0x5e00780070026 0xc00b865500a9)) (q (w 0x7e06b899c802f 0x39a011c0091a86 0x9e029802916d6 0x9a011c0170045) (w 0x9e003810900c6 0x5c4a280dd128d 0x30a00bc0090046 0x3b441d040238006))))) (q (q (q (q (w 0x28ac2758f41073a 0x3ec30b8ecf01ea 0x3b5c21380e310ea 0x15f40098023000e) (w 0x13a011c0170afe 0x1a7435e828f0526 0x1e1417e863f05aa 0x1cf408c80630af6)) (q (w 0x3c0e740298992 0xa401a808d0016 0x170c2bf81c70046 0x464009815d0e7a) (w 0x251a004c0170012 0x2600b80090afa 0x256c5cb873900fd 0x2600180090056))) (q (q (w 0x3c44298ab50149 0x25e400780070006 0x2e00180090116 0x4a407b8735011d) (w 0x128400a4013820a 0x37407b40158026 0x2c00a8013109e 0x1c2d680548027)) (q (w 0x2cc07d40158006 0x4c0048015014a 0x29200ac007001e 0x5e00780071cc6) (w 0x21c0798ac5000d 0x5c08480270022 0x294282806302ba 0x35a008c00f000e)))) (q (q (q (w 0x2ac44ae401781ba 0x222c39c8109183a 0x5c041801112ea 0x240098015000e) (w 0x1414052400b8016 0xac4a6842b06ae 0x3c00484130016 0x2102005c003000e)) (q (w 0x1bc001802b0c26 0x6ea008c00b0042 0x3c26f852b0812 0x3cc0b4813b003a) (w 0x1c041841302d6 0x150406f40138006 0x256c009899f0e8a 0xc008800b0012))) (q (q (w 0x2c2be80c28027 0x2acc07d40158006 0x240088015000e 0xb5413f8638802b) (w 0x90434c81c70c7e 0x1c08c873d0afe 0x1c08c8e62802f 0x46400a801712ce)) (q (w 0x24008815d0826 0x30b2008c00b0026 0xac1ab80158212 0x2420980130022) (w 0x50a004c0030016 0x1c0078003014a 0x4627680088017 0x214c0aa8b1700d5)))))) (q (q (q (q (w 0x252009c0070006 0x41409080f70112 0x50c42980131806 0x261400281450016) (w 0xc0088009133e 0x31c032400b801e 0x36dc41681c50222 0x55400080eb0702)) (q (w 0x140a28537020a 0x1c001800b133e 0x2682000c0090022 0x30a009c0030b0a) (w 0x17dc0b2813b0136 0xc002801b0026 0x36dc25840138012 0x30c43a783f90fb2))) (q (q (w 0x5a425f80f900ae 0x2b1465b8d5b1e7a 0x4c6268083077a 0x174c0008147185e) (w 0x267c00281450016 0x1c4cc8933130a 0x3c00180110012 0x44006801e8003)) (q (w 0x6f44d040018002 0xc28280a510a6 0x25e2002c00f000e 0x4001800500d2) (w 0x214405281ee8007 0x18c084808501e6 0x27c17e800f000e 0x1ce42a7801903b2)))) (q (w 0x141400080250be6 0xc00a800f0006 0x2400080370002 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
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
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 19 0 (by decide))
  have Z3964 := (m.pairC 14 0 25 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 35 0 (by decide))
  have Z3970 := (m.pairC 14 0 41 0 (by decide))
  have Z3971 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 50 0 (by decide))
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
  have Z3979 := (m.pairC 14 0 61 0 (by decide))
  have Z3980 := (m.pairC 14 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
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
  have Z4005 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h91 h110 h120 h122 h123 h188
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u46 := (R u110 Z2329 110)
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
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2751765 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,Z927,Z1799,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z160,(R Z3967 u79 79),Z160,Z160⟩,(R u21 Z1085 21),(R u37 Z1959 37),(R u120 Z2793 120)⟩,⟨⟨Z471,Z4044,Z471,Z471⟩,Z1325,(R u110 Z2161 110),(R u121 Z3150 121)⟩,⟨⟨Z605,Z4145,Z605,Z605⟩,Z1553,(R u110 Z2369 110),Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3908,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u91 Z980 91),(R (R (R Z1843 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z184,Z3984,Z184,Z184⟩,(R u21 Z1141 21),(R u101 Z2000 101),(R u120 Z2842 120)⟩,⟨⟨Z496,Z4090,Z496,Z496⟩,(R (R u91 Z1390 91) u123 123),(R Z2217 u123 123),Z3241⟩,⟨⟨(R (R Z668 u69 69) u79 79),(R Z4167 u62 62),(R (R Z668 u69 69) u79 79),(R (R Z668 u69 69) u79 79)⟩,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),Z2387,Z3545⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3929,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1027,(R u37 Z1875 37),Z2677⟩,⟨⟨Z336,Z4004,Z336,Z336⟩,(R u32 Z1190 32),Z2050,(R u120 Z2911 120)⟩,⟨⟨Z517,Z4108,Z517,Z517⟩,(R u21 Z1449 21),Z2261,Z3302⟩,⟨Z816,Z1728,Z2409,Z3644⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3948,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1060 85),(R u101 (R Z1904 u69 69) 101),Z2693⟩,⟨⟨(R u1 Z420 1),Z4025,(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1256 u27 27),(R u121 Z2096 121),Z3097⟩,⟨⟨(R (R (R Z586 u16 16) u28 28) u140 140),Z4126,(R (R (R Z586 u16 16) u28 28) u140 140),(R (R (R Z586 u16 16) u28 28) u140 140)⟩,(R u32 Z1503 32),(R (R Z2299 u46 46) u173 173),Z3357⟩,⟨Z896,Z1761,(R u110 Z2472 110),Z3699⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3872,(R u1 Z10 1),(R u1 Z10 1)⟩,Z933,Z1809,(R Z2589 u122 122)⟩,⟨⟨Z172,(R Z3971 u79 79),Z172,Z172⟩,(R u85 Z1106 85),(R u37 Z1969 37),Z2797⟩,⟨⟨Z475,Z4049,Z475,Z475⟩,(R Z1337 u122 122),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u110 Z3200 110)⟩,⟨⟨Z613,Z4149,Z613,Z613⟩,(R u32 Z1562 32),(R u110 Z2373 110),Z3496⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3915,(R u1 Z38 1),(R u1 Z38 1)⟩,Z990,Z1851,Z2627⟩,⟨⟨Z188,Z3992,Z188,Z188⟩,(R u85 Z1156 85),Z2020,(R u120 Z2886 120)⟩,⟨⟨Z500,Z4094,Z500,Z500⟩,(R u91 Z1422 91),(R Z2222 u123 123),(R Z3258 u123 123)⟩,⟨(R (R (R Z693 u16 16) u46 46) u142 142),(R u37 (R u1 Z1672 1) 37),Z2391,Z3559⟩⟩,⟨⟨⟨Z88,Z3933,Z88,Z88⟩,Z1037,(R u37 Z1880 37),Z2681⟩,⟨⟨(R (R Z379 u16 16) u136 136),Z4008,(R (R Z379 u16 16) u136 136),(R (R Z379 u16 16) u136 136)⟩,(R Z1205 u56 56),(R u120 Z2054 120),(R u57 Z2926 57)⟩,⟨⟨(R Z533 u27 27),Z4113,(R Z533 u27 27),(R Z533 u27 27)⟩,(R u21 Z1458 21),Z2265,Z3317⟩,⟨(R (R Z827 u79 79) u96 96),Z1735,Z2416,Z3651⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3952,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1066 85),(R u37 Z1909 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u65 Z441 65),Z4029,(R u65 Z441 65),(R u65 Z441 65)⟩,(R u121 (R u91 Z1274 91) 121),(R u121 Z2109 121),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R Z4131 u62 62),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z590 u16 16) u28 28) u44 44) u140 140)⟩,(R u32 Z1514 32),(R u101 Z2313 101),Z3412⟩,⟨Z901,Z1770,Z2486,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3898,(R u65 Z19 65),(R u65 Z19 65)⟩,Z946,Z1817,Z2594⟩,⟨⟨Z176,(R Z3975 u79 79),Z176,Z176⟩,(R u85 Z1110 85),(R u101 Z1986 101),Z2824⟩,⟨⟨Z481,Z4082,Z481,Z481⟩,(R u91 Z1368 91),Z2197,Z3226⟩,⟨⟨Z617,Z4156,Z617,Z617⟩,(R u91 Z1592 91),(R u110 Z2378 110),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3919 u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1013 u28 28) u52 52) u148 148),Z1865,(R Z2641 u123 123)⟩,⟨⟨Z285,Z3996,Z285,Z285⟩,(R u85 Z1166 85),(R Z2035 u56 56),(R u120 Z2896 120)⟩,⟨⟨Z504,(R Z4100 u62 62),Z504,Z504⟩,(R u91 Z1429 91),Z2253,(R Z3263 u123 123)⟩,⟨Z737,(R u101 (R u65 Z1698 65) 101),Z2398,Z3602⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z3938 u62 62),(R u1 Z92 1),(R u1 Z92 1)⟩,Z1041,(R u101 Z1890 101),(R u120 Z2685 120)⟩,⟨⟨Z402,Z4015,Z402,Z402⟩,Z1220,Z2064,(R u121 Z2939 121)⟩,⟨⟨(R u91 Z546 91),Z4117,(R u91 Z546 91),(R u91 Z546 91)⟩,(R u85 Z1482 85),Z2269,Z3322⟩,⟨(R u21 (R u1 Z847 1) 21),Z1751,(R Z2432 u79 79),Z3668⟩⟩,⟨⟨⟨Z150,Z3956,Z150,Z150⟩,(R u85 (R Z1075 u69 69) 85),(R u101 Z1932 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z455,Z4036,Z455,Z455⟩,Z1294,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R u57 Z3118 57)⟩,⟨⟨Z596,Z4135,Z596,Z596⟩,Z1533,(R u110 Z2358 110),Z3424⟩,⟨Z908,Z1775,(R u121 Z2516 121),Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3904,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u91 Z970 91),Z1825,Z2613⟩,⟨⟨Z180,(R Z3980 u79 79),Z180,Z180⟩,(R u21 Z1131 21),(R u101 Z1996 101),(R u120 Z2838 120)⟩,⟨⟨Z489,Z4086,Z489,Z489⟩,(R u91 Z1375 91),Z2203,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z644 u5 5),Z4160,(R Z644 u5 5),(R Z644 u5 5)⟩,(R (R u32 (R (R Z1627 u16 16) u28 28) 32) u160 160),Z2382,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3923,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1018,Z1869,(R Z2646 u123 123)⟩,⟨⟨Z308,Z4000,Z308,Z308⟩,(R u85 Z1170 85),Z2046,(R u120 Z2907 120)⟩,⟨⟨Z510,Z4104,Z510,Z510⟩,Z1436,Z2257,(R u120 Z3295 120)⟩,⟨(R (R Z747 u16 16) u143 143),Z1723,Z2402,Z3633⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3942,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u21 Z1048 21),(R u101 Z1895 101),Z2689⟩,⟨⟨Z406,Z4021,Z406,Z406⟩,(R Z1229 u96 96),(R u57 Z2076 57),(R u121 Z2943 121)⟩,⟨⟨(R u91 Z558 91),(R Z4122 u62 62),(R u91 Z558 91),(R u91 Z558 91)⟩,(R u85 Z1493 85),Z2275,Z3327⟩,⟨(R u85 (R u65 Z873 65) 85),Z1755,(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3691⟩⟩,⟨⟨⟨Z156,(R Z3961 u79 79),Z156,Z156⟩,(R u21 Z1079 21),(R u101 Z1937 101),(R (R Z2777 u56 56) u62 62)⟩,⟨⟨Z463,Z4040,Z463,Z463⟩,(R (R (R Z1311 u28 28) u58 58) u154 154),(R u110 Z2144 110),(R u121 Z3137 121)⟩,⟨⟨Z600,Z4140,Z600,Z600⟩,Z1545,(R u110 Z2365 110),Z3445⟩,⟨Z923,Z1788,Z2560,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3866,(R u1 Z5 1),(R u1 Z5 1)⟩,Z929,Z1800,Z2583⟩,⟨⟨Z161,(R Z3968 u79 79),Z161,Z161⟩,(R Z1102 u150 150),(R u37 Z1960 37),(R u120 Z2794 120)⟩,⟨⟨Z472,Z4045,Z472,Z472⟩,Z1328,(R Z2167 u122 122),Z3155⟩,⟨⟨Z606,(R Z4146 u62 62),Z606,Z606⟩,(R u32 Z1556 32),(R u110 Z2370 110),Z3491⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3909,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u91 Z982 91),(R (R (R Z1844 u44 44) u52 52) u164 164),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z185,Z3989,Z185,Z185⟩,(R u21 Z1142 21),Z2009,Z2849⟩,⟨⟨Z497,Z4091,Z497,Z497⟩,(R (R u91 Z1391 91) u123 123),(R Z2219 u123 123),Z3247⟩,⟨Z671,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),Z2388,Z3546⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3930,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1028,(R u37 Z1876 37),(R u120 Z2678 120)⟩,⟨⟨(R (R Z352 u69 69) u79 79),Z4005,(R (R Z352 u69 69) u79 79),(R (R Z352 u69 69) u79 79)⟩,(R u32 Z1193 32),(R u120 Z2051 120),(R u57 Z2923 57)⟩,⟨⟨Z519,Z4109,Z519,Z519⟩,(R u21 Z1452 21),Z2262,(R u120 Z3304 120)⟩,⟨Z818,Z1729,Z2411,Z3645⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3949,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1061 85),Z1905,Z2697⟩,⟨⟨(R u1 Z421 1),Z4026,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u121 (R u91 Z1265 91) 121),(R u121 Z2100 121),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R (R (R Z587 u16 16) u44 44) u140 140),Z4127,(R (R (R Z587 u16 16) u44 44) u140 140),(R (R (R Z587 u16 16) u44 44) u140 140)⟩,Z1506,(R u110 (R u101 Z2304 101) 110),Z3373⟩,⟨Z897,Z1762,(R u110 Z2475 110),Z3750⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3895,(R u1 Z11 1),(R u1 Z11 1)⟩,Z934,Z1811,(R Z2591 u122 122)⟩,⟨⟨Z173,(R Z3972 u79 79),Z173,Z173⟩,(R u85 Z1107 85),(R u37 Z1970 37),Z2804⟩,⟨⟨Z478,Z4079,Z478,Z478⟩,(R Z1338 u122 122),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u110 Z3204 110)⟩,⟨⟨Z614,Z4151,Z614,Z614⟩,(R u32 Z1563 32),(R u110 Z2374 110),Z3500⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3916 u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,Z995,Z1853,Z2630⟩,⟨⟨Z190,Z3993,Z190,Z190⟩,(R u85 Z1157 85),Z2022,(R u120 Z2887 120)⟩,⟨⟨Z501,Z4097,Z501,Z501⟩,(R u91 Z1423 91),Z2250,(R Z3259 u123 123)⟩,⟨(R (R (R Z697 u16 16) u46 46) u142 142),(R u37 (R u1 Z1677 1) 37),Z2392,Z3560⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3934,(R u1 Z89 1),(R u1 Z89 1)⟩,Z1038,(R u37 Z1885 37),Z2682⟩,⟨⟨Z384,Z4012,Z384,Z384⟩,Z1214,Z2055,(R u57 Z2927 57)⟩,⟨⟨(R Z538 u27 27),Z4114,(R Z538 u27 27),(R Z538 u27 27)⟩,(R u21 Z1462 21),Z2266,Z3318⟩,⟨Z830,Z1737,Z2420,Z3661⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u85 Z1068 85),(R u37 Z1911 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u65 Z446 65),Z4031,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u121 (R u91 Z1277 91) 121),Z2112,(R Z3104 u122 122)⟩,⟨⟨(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),Z4132,(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z591 u16 16) u28 28) u44 44) u140 140)⟩,Z1517,(R u101 Z2316 101),Z3415⟩,⟨Z903,Z1771,Z2488,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3899,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z957 u27 27),Z1818,Z2606⟩,⟨⟨Z177,(R Z3976 u79 79),Z177,Z177⟩,(R u85 Z1111 85),(R u101 Z1987 101),(R Z2829 u56 56)⟩,⟨⟨Z484,Z4083,Z484,Z484⟩,(R u91 Z1369 91),Z2198,Z3227⟩,⟨⟨Z622,Z4157,Z622,Z622⟩,(R u91 Z1597 91),(R u110 Z2379 110),Z3506⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3920,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R (R Z1014 u28 28) u52 52) u148 148),Z1866,(R Z2642 u123 123)⟩,⟨⟨Z287,Z3997,Z287,Z287⟩,(R u85 Z1167 85),Z2042,(R u120 Z2901 120)⟩,⟨⟨Z505,Z4101,Z505,Z505⟩,(R u91 Z1430 91),Z2254,Z3291⟩,⟨Z743,(R u101 (R u65 Z1703 65) 101),Z2399,Z3608⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3939,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u21 Z1044 21),(R u101 Z1891 101),(R u120 Z2686 120)⟩,⟨⟨Z403,Z4016,Z403,Z403⟩,(R u120 Z1221 120),(R u57 Z2067 57),(R u121 Z2940 121)⟩,⟨⟨Z547,Z4118,Z547,Z547⟩,(R u85 Z1487 85),Z2270,Z3323⟩,⟨(R u21 (R u1 Z849 1) 21),Z1752,Z2435,Z3670⟩⟩,⟨⟨⟨Z151,Z3958,Z151,Z151⟩,Z1076,(R u110 (R u101 Z1933 101) 110),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z459,Z4037,Z459,Z459⟩,Z1296,(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),(R u57 Z3124 57)⟩,⟨⟨Z597,Z4136,Z597,Z597⟩,Z1536,(R u110 Z2359 110),Z3427⟩,⟨Z920,Z1782,Z2537,Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3905,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u91 Z971 91),Z1831,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z181,Z3981,Z181,Z181⟩,(R u21 Z1132 21),(R u101 Z1997 101),(R u120 Z2839 120)⟩,⟨⟨Z491,Z4087,Z491,Z491⟩,(R u91 Z1378 91),Z2205,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨⟨Z650,Z4161,Z650,Z650⟩,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2383,Z3522⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3926,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1019,Z1870,(R u120 Z2674 120)⟩,⟨⟨Z317,Z4001,Z317,Z317⟩,(R u85 Z1171 85),(R u120 Z2047 120),(R u120 Z2908 120)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1440,Z2258,Z3296⟩,⟨(R (R Z748 u16 16) u143 143),Z1724,Z2404,Z3635⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3943,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u21 Z1052 21),(R u101 Z1896 101),(R u120 Z2690 120)⟩,⟨⟨(R u1 Z408 1),Z4022,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1235,(R u57 Z2080 57),(R u121 Z2944 121)⟩,⟨⟨(R Z560 u79 79),Z4123,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1496,(R u37 Z2287 37),Z3328⟩,⟨(R u85 (R u65 Z875 65) 85),Z1757,(R (R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64) u176 176),Z3692⟩⟩,⟨⟨⟨Z157,(R Z3962 u79 79),Z157,Z157⟩,(R u21 Z1080 21),(R u101 Z1938 101),(R u120 Z2790 120)⟩,⟨⟨Z466,Z4041,Z466,Z466⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u110 Z2154 110),(R u121 Z3138 121)⟩,⟨⟨Z602,Z4141,Z602,Z602⟩,Z1546,(R u110 Z2366 110),Z3446⟩,⟨Z924,Z1796,(R (R (R Z2562 u52 52) u58 58) u178 178),Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3868,(R u1 Z6 1),(R u1 Z6 1)⟩,Z930,Z1801,Z2586⟩,⟨⟨Z163,(R Z3969 u79 79),Z163,Z163⟩,(R u85 Z1103 85),(R u37 Z1961 37),(R u120 Z2795 120)⟩,⟨⟨Z473,Z4047,Z473,Z473⟩,Z1331,Z2170,Z3188⟩,⟨⟨Z609,Z4147,Z609,Z609⟩,(R u32 Z1557 32),(R u110 Z2371 110),Z3493⟩⟩,⟨⟨⟨Z35,Z3910,Z35,Z35⟩,Z985,Z1846,Z2623⟩,⟨⟨Z186,Z3990,Z186,Z186⟩,(R u21 Z1143 21),Z2011,Z2851⟩,⟨⟨Z498,Z4092,Z498,Z498⟩,(R (R u91 Z1392 91) u123 123),(R Z2220 u123 123),Z3253⟩,⟨Z677,Z1659,Z2389,Z3555⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3931,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1035,(R u37 Z1878 37),(R u120 Z2679 120)⟩,⟨⟨Z353,Z4006,Z353,Z353⟩,(R u32 Z1196 32),Z2052,(R u57 Z2924 57)⟩,⟨⟨Z521,Z4111,Z521,Z521⟩,(R u21 Z1455 21),Z2263,(R u120 Z3307 120)⟩,⟨Z821,Z1732,Z2413,Z3647⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3950,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u85 Z1062 85),(R u37 Z1906 37),Z2700⟩,⟨⟨(R u65 Z434 65),Z4027,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u121 Z1268 121),(R u121 Z2102 121),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),Z4128,(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140),(R (R (R (R Z588 u16 16) u28 28) u44 44) u140 140)⟩,(R u32 Z1511 32),(R u110 (R u101 Z2307 101) 110),Z3380⟩,⟨Z898,Z1763,(R u110 Z2476 110),Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3896,(R u1 Z16 1),(R u1 Z16 1)⟩,Z936,Z1813,(R Z2592 u122 122)⟩,⟨⟨Z174,(R Z3973 u79 79),Z174,Z174⟩,(R u85 Z1108 85),(R u37 Z1972 37),Z2806⟩,⟨⟨Z479,Z4080,Z479,Z479⟩,(R Z1339 u122 122),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3206 u122 122)⟩,⟨⟨Z615,(R Z4152 u62 62),Z615,Z615⟩,Z1569,(R u110 Z2375 110),Z3501⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3917,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1001,Z1855,Z2636⟩,⟨⟨(R Z270 u5 5),Z3994,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u85 Z1158 85),Z2029,(R u120 Z2893 120)⟩,⟨⟨Z502,Z4098,Z502,Z502⟩,(R u91 Z1424 91),Z2251,(R Z3260 u123 123)⟩,⟨(R u110 Z713 110),(R u37 (R u1 Z1678 1) 37),Z2394,Z3598⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3935,(R u1 Z90 1),(R u1 Z90 1)⟩,Z1039,(R u37 (R Z1888 u5 5) 37),Z2683⟩,⟨⟨Z400,(R Z4013 u62 62),Z400,Z400⟩,(R u120 Z1215 120),(R u120 Z2056 120),(R u57 Z2928 57)⟩,⟨⟨(R u91 Z541 91),Z4115,(R u91 Z541 91),(R u91 Z541 91)⟩,(R u85 Z1475 85),Z2267,Z3319⟩,⟨(R u21 (R u1 Z836 1) 21),Z1749,Z2425,Z3663⟩⟩,⟨⟨⟨Z146,Z3954,Z146,Z146⟩,(R u85 Z1069 85),(R u37 Z1912 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u65 Z447 65),(R Z4032 u62 62),(R u65 Z447 65),(R u65 Z447 65)⟩,(R u121 Z1280 121),Z2117,Z3105⟩,⟨⟨Z593,Z4133,Z593,Z593⟩,(R Z1525 u62 62),(R u101 Z2320 101),Z3417⟩,⟨Z904,Z1773,(R u57 Z2490 57),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3900,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z962 u27 27),Z1819,Z2607⟩,⟨⟨Z178,(R Z3978 u79 79),Z178,Z178⟩,Z1128,(R u101 Z1988 101),(R Z2830 u56 56)⟩,⟨⟨Z486,Z4084,Z486,Z486⟩,(R u91 Z1372 91),Z2200,Z3231⟩,⟨⟨(R Z639 u5 5),(R Z4158 u62 62),(R Z639 u5 5),(R Z639 u5 5)⟩,(R (R Z1603 u79 79) u96 96),(R u110 Z2380 110),Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3921,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R (R Z1015 u28 28) u52 52) u148 148),Z1867,(R Z2644 u123 123)⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,(R u85 Z1168 85),(R u120 Z2043 120),(R u120 Z2905 120)⟩,⟨⟨Z506,Z4102,Z506,Z506⟩,Z1434,Z2255,(R u120 Z3292 120)⟩,⟨(R (R Z745 u16 16) u143 143),(R u101 (R u65 Z1704 65) 101),Z2400,Z3613⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z3940 u79 79),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 Z1045 21),(R u101 Z1892 101),Z2687⟩,⟨⟨Z404,Z4017,Z404,Z404⟩,(R u120 Z1224 120),(R u57 Z2070 57),(R u121 Z2941 121)⟩,⟨⟨(R u91 Z548 91),Z4119,(R u91 Z548 91),(R u91 Z548 91)⟩,(R u85 Z1488 85),Z2271,Z3325⟩,⟨(R u85 (R u65 Z862 65) 85),Z1753,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3689⟩⟩,⟨⟨⟨Z152,(R Z3959 u62 62),Z152,Z152⟩,(R u21 Z1077 21),(R u101 Z1934 101),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z460,Z4038,Z460,Z460⟩,Z1305,(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3129 u62 62)⟩,⟨⟨Z598,Z4138,Z598,Z598⟩,Z1543,(R u110 Z2361 110),Z3428⟩,⟨Z921,Z1785,Z2541,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3906,(R u65 Z27 65),(R u65 Z27 65)⟩,Z972,(R (R (R Z1839 u44 44) u52 52) u164 164),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z182,Z3982,Z182,Z182⟩,(R u21 Z1133 21),(R u101 Z1998 101),(R u120 Z2840 120)⟩,⟨⟨Z492,Z4088,Z492,Z492⟩,(R u91 Z1384 91),Z2209,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨⟨Z651,(R Z4165 u62 62),Z651,Z651⟩,(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2385,Z3524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3927,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1024,(R u37 Z1873 37),Z2675⟩,⟨⟨(R Z323 u5 5),Z4002,(R Z323 u5 5),(R Z323 u5 5)⟩,Z1182,Z2048,(R u120 Z2909 120)⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,(R Z1446 u96 96),Z2259,(R u120 Z3298 120)⟩,⟨(R (R Z749 u16 16) u143 143),Z1726,Z2406,Z3639⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3944,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u21 Z1057 21),(R u101 Z1898 101),(R u120 Z2691 120)⟩,⟨⟨(R u1 Z414 1),Z4023,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u57 Z1242 57),Z2086,(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,Z1500,(R u37 Z2290 37),Z3351⟩,⟨Z883,Z1758,(R u110 Z2462 110),Z3694⟩⟩,⟨⟨⟨Z158,(R Z3963 u79 79),Z158,Z158⟩,(R u21 Z1081 21),(R u110 (R u101 Z1939 101) 110),(R u120 Z2791 120)⟩,⟨⟨Z469,Z4042,Z469,Z469⟩,(R (R (R Z1314 u28 28) u58 58) u154 154),(R u110 Z2156 110),(R u121 Z3143 121)⟩,⟨⟨Z603,Z4142,Z603,Z603⟩,(R Z1547 u96 96),(R u110 Z2367 110),Z3447⟩,⟨Z925,Z1797,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3871,(R u1 Z9 1),(R u1 Z9 1)⟩,Z932,Z1808,(R Z2588 u122 122)⟩,⟨⟨Z164,(R Z3970 u79 79),Z164,Z164⟩,(R u85 Z1104 85),(R u37 Z1962 37),Z2796⟩,⟨⟨Z474,(R Z4048 u62 62),Z474,Z474⟩,(R Z1336 u122 122),Z2188,(R u110 Z3194 110)⟩,⟨⟨Z612,Z4148,Z612,Z612⟩,(R u32 Z1561 32),(R u110 Z2372 110),Z3495⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3913,(R u1 Z37 1),(R u1 Z37 1)⟩,Z989,Z1849,Z2626⟩,⟨⟨Z187,Z3991,Z187,Z187⟩,(R u21 Z1144 21),Z2016,Z2858⟩,⟨⟨Z499,Z4093,Z499,Z499⟩,(R (R u91 Z1393 91) u123 123),(R Z2221 u123 123),Z3257⟩,⟨Z688,(R u37 (R u1 Z1666 1) 37),Z2390,Z3557⟩⟩,⟨⟨⟨Z87,Z3932,Z87,Z87⟩,Z1036,(R u37 Z1879 37),(R u120 Z2680 120)⟩,⟨⟨(R (R Z378 u16 16) u136 136),Z4007,(R (R Z378 u16 16) u136 136),(R (R Z378 u16 16) u136 136)⟩,(R u32 Z1199 32),(R u120 Z2053 120),(R u57 Z2925 57)⟩,⟨⟨Z530,(R Z4112 u62 62),Z530,Z530⟩,(R u21 Z1456 21),Z2264,(R Z3313 u96 96)⟩,⟨(R (R Z824 u79 79) u96 96),Z1734,Z2414,Z3649⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3951,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u85 Z1065 85),(R u37 Z1908 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u65 Z440 65),Z4028,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u121 Z1271 121),(R u121 Z2106 121),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R (R (R Z589 u28 28) u44 44) u140 140),Z4130,(R (R (R Z589 u28 28) u44 44) u140 140),(R (R (R Z589 u28 28) u44 44) u140 140)⟩,(R u32 Z1512 32),(R u110 (R u101 Z2310 101) 110),Z3385⟩,⟨Z899,Z1765,(R u110 Z2477 110),Z3753⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3897 u79 79),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z943,Z1814,(R Z2593 u122 122)⟩,⟨⟨Z175,(R Z3974 u79 79),Z175,Z175⟩,(R u85 Z1109 85),(R u101 Z1985 101),Z2823⟩,⟨⟨Z480,Z4081,Z480,Z480⟩,(R Z1340 u122 122),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3211⟩,⟨⟨Z616,Z4153,Z616,Z616⟩,(R Z1579 u27 27),(R u110 Z2377 110),Z3503⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3918,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1011 u28 28) u52 52) u148 148),Z1859,Z2639⟩,⟨⟨Z284,Z3995,Z284,Z284⟩,(R u85 Z1159 85),(R Z2034 u56 56),(R u120 Z2894 120)⟩,⟨⟨Z503,(R Z4099 u62 62),Z503,Z503⟩,(R u91 Z1428 91),Z2252,(R Z3262 u123 123)⟩,⟨Z736,(R u101 (R u65 Z1692 65) 101),Z2395,Z3599⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3937,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1040,(R u101 Z1889 101),(R u120 Z2684 120)⟩,⟨⟨Z401,(R Z4014 u62 62),Z401,Z401⟩,(R u120 Z1218 120),(R u120 Z2057 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z542,Z4116,Z542,Z542⟩,(R u85 Z1481 85),Z2268,Z3321⟩,⟨(R u21 (R u1 Z842 1) 21),Z1750,(R Z2430 u79 79),Z3665⟩⟩,⟨⟨⟨Z149,Z3955,Z149,Z149⟩,(R u85 Z1073 85),(R (R Z1931 u46 46) u166 166),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u65 Z450 65),Z4033,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1288,Z2126,(R u57 Z3117 57)⟩,⟨⟨Z595,Z4134,Z595,Z595⟩,Z1532,(R u110 Z2356 110),Z3422⟩,⟨Z906,Z1774,Z2511,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3901,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u91 Z967 91),Z1822,Z2610⟩,⟨⟨Z179,(R (R Z3979 u62 62) u79 79),Z179,Z179⟩,(R u21 Z1130 21),(R u101 Z1995 101),(R u120 Z2837 120)⟩,⟨⟨Z488,Z4085,Z488,Z488⟩,(R u91 Z1373 91),Z2201,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨⟨(R Z643 u5 5),(R Z4159 u62 62),(R Z643 u5 5),(R Z643 u5 5)⟩,(R u32 Z1608 32),(R u110 Z2381 110),Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3922,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1016,Z1868,(R Z2645 u123 123)⟩,⟨⟨(R Z298 u69 69),Z3999,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u85 Z1169 85),(R u120 Z2045 120),(R u120 Z2906 120)⟩,⟨⟨Z507,Z4103,Z507,Z507⟩,Z1435,Z2256,Z3293⟩,⟨(R (R Z746 u16 16) u143 143),Z1712,Z2401,Z3632⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3941,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u21 Z1046 21),(R u101 Z1894 101),Z2688⟩,⟨⟨Z405,Z4020,Z405,Z405⟩,(R u120 Z1227 120),(R u57 Z2074 57),(R u121 Z2942 121)⟩,⟨⟨(R u91 Z554 91),Z4121,(R u91 Z554 91),(R u91 Z554 91)⟩,(R u85 Z1490 85),Z2272,Z3326⟩,⟨(R u85 (R u65 Z868 65) 85),Z1754,(R (R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64) u176 176),Z3690⟩⟩,⟨⟨⟨Z155,Z3960,Z155,Z155⟩,(R u21 Z1078 21),(R u110 (R u101 Z1936 101) 110),Z2753⟩,⟨⟨Z462,Z4039,Z462,Z462⟩,(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R u121 Z3132 121)⟩,⟨⟨Z599,(R Z4139 u62 62),Z599,Z599⟩,Z1544,(R u110 Z2362 110),Z3430⟩,⟨Z922,Z1787,Z2551,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3907,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u91 Z979 91),(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z183,Z3983,Z183,Z183⟩,(R u21 Z1140 21),(R u101 Z1999 101),(R u120 Z2841 120)⟩,⟨⟨Z495,Z4089,Z495,Z495⟩,(R (R u91 Z1389 91) u123 123),Z2211,Z3239⟩,⟨⟨(R (R Z666 u69 69) u79 79),Z4166,(R (R Z666 u69 69) u79 79),(R (R Z666 u69 69) u79 79)⟩,(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2386,Z3525⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3928,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1026,(R u37 Z1874 37),Z2676⟩,⟨⟨Z333,Z4003,Z333,Z333⟩,(R u32 Z1187 32),(R u120 Z2049 120),(R u120 Z2910 120)⟩,⟨⟨Z516,Z4107,Z516,Z516⟩,Z1447,Z2260,(R u120 Z3301 120)⟩,⟨Z814,Z1727,Z2408,Z3641⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3947,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u21 (R Z1059 u5 5) 21),(R u101 Z1901 101),(R u120 Z2692 120)⟩,⟨⟨(R u1 Z417 1),Z4024,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u57 Z1245 57),(R u121 Z2093 121),Z3052⟩,⟨⟨Z567,Z4125,Z567,Z567⟩,(R u32 Z1501 32),(R u37 Z2291 37),Z3352⟩,⟨Z894,Z1760,(R u110 Z2465 110),Z3696⟩⟩,⟨⟨⟨Z159,(R Z3964 u79 79),Z159,Z159⟩,(R u21 Z1083 21),Z1958,(R u120 Z2792 120)⟩,⟨⟨Z470,Z4043,Z470,Z470⟩,Z1319,Z2158,(R u121 Z3144 121)⟩,⟨⟨Z604,Z4143,Z604,Z604⟩,(R Z1550 u96 96),(R u110 Z2368 110),Z3488⟩,⟨Z926,Z1798,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3825⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
