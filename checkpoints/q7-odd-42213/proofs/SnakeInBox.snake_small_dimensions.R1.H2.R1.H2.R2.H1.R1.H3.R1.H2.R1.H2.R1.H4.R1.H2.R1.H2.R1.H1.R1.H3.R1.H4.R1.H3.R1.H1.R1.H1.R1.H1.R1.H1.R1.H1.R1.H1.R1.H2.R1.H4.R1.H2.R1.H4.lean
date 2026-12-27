import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2733141 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13423370312) (lf 57349) (lf 57349)) (lf 7315267629) (lf 16040714439) (lf 1153052362330144976)) (node (lf 92918464454789) (lf 101716973625493) (lf 999917878962176150) (lf 1148555359906676926)) (node (lf 14429642887) (lf 17114325179) (lf 123710025195735) (lf 3293511)) (node (lf 125906229436549) (lf 114912455614661) (lf 15638257893) (lf 139648446742556))) (node (node (node (lf 1597587) (lf 17047249022) (lf 1597587) (lf 1597587)) (lf 3288719375) (lf 14027448465) (lf 1859795)) (node (lf 113809185431687) (lf 104465954029718) (lf 6376104027) (lf 3178761)) (node (lf 414364153013288980) (lf 1728707) (lf 6510329936) (lf 3293533)) (node (lf 15503581351) (lf 745549) (lf 16712016073) (lf 11274616867))) (node (node (node (lf 13221666949) (lf 125359358771296) (lf 13221666949) (lf 13221666949)) (lf 3288719377) (lf 1794259) (lf 1007675)) (node (lf 10134659219) (lf 16845889723) (lf 6510321741) (lf 3309861)) (node (lf 123705863938193) (lf 1630279) (lf 8634112179769926238370) (lf 3252619)) (node (lf 101716705222823) (lf 1679437) (lf 7315693613) (lf 15435874339))) (node (node (node (lf 11208417415) (lf 17046683755) (lf 11208417415) (lf 11208417415)) (lf 3959840787) (lf 120960373522580) (lf 69827176546398)) (node (lf 10537312403) (lf 4094074925) (lf 53332690034719) (lf 3162419)) (node (lf 55528894308389) (lf 127007083520135) (lf 1892455) (lf 139647641436176)) (node (lf 483375) (lf 8707854109071898083468) (lf 140203773452495) (lf 126455112319016)))) (node (node (node (node (lf 286727) (lf 15033983072) (lf 286727) (lf 286727)) (lf 11879686309) (lf 8781650092566125265038) (lf 1153052362061512880)) (node (lf 756683911430455428) (lf 846776247694688404) (lf 15101272279) (lf 17249018081)) (node (lf 1476558856) (lf 4161241136) (lf 140202833862863) (lf 3244363)) (node (lf 8412526040113556504708) (lf 119311039013063) (lf 16712016103) (lf 12080021534))) (node (node (node (lf 2483101701) (lf 126457259802696) (lf 2483101701) (lf 2483101701)) (lf 7449600047) (lf 123709085556881) (lf 2039929)) (node (lf 26939175854089) (lf 16711622825) (lf 6376087579) (lf 3178773)) (node (lf 103914386186381) (lf 55530236715013) (lf 141302345490641) (lf 3318163)) (node (lf 26940786663461) (lf 745539) (lf 9150634525732254580904) (lf 548899))) (node (node (node (lf 1543577607) (lf 136354475212896) (lf 1543577607) (lf 1543577607)) (lf 11215841098488869093392) (lf 14698569875) (lf 17114816699)) (node (lf 10403111059) (lf 1548349) (lf 12839366271999406604316) (lf 3309863)) (node (lf 303139) (lf 47833655336967) (lf 59380406698052) (lf 9663922192)) (node (lf 97318121808009) (lf 5436448781) (lf 15906480301) (lf 1335403))) (node (node (lf 1140924423) (lf 12148170899) (lf 47834326425623) (lf 141304358985967)) (node (lf 12147990677) (lf 103916332548252) (lf 69825498701903) (lf 3211583)) (node (lf 88253503491431971867082756) (lf 7896134315035445444742) (lf 60480052543526) (lf 92369446043676)) (node (lf 1433773) (lf 7449747535) (lf 17248936173) (lf 12080144436)))) (node (node (node (node (lf 1106053) (lf 15436636262) (lf 1106053) (lf 1106053)) (lf 11611185293) (lf 53331750395977) (lf 1007667)) (node (lf 86321394720901) (lf 12819308711) (lf 136904298930391) (lf 3195139)) (node (lf 32437673631771) (lf 491568) (lf 1144037465621479638) (lf 3178833)) (node (lf 10846892702916925472774) (lf 119311039013001) (lf 136904835915945) (lf 14362001438))) (node (node (node (lf 4630814725) (lf 139651399532616) (lf 4630814725) (lf 4630814725)) (lf 11745419407) (lf 14027399313) (lf 140754200363224)) (node (lf 7674638256168252850316) (lf 4228358203) (lf 16846151899) (lf 3326229)) (node (lf 8117414155484147122316) (lf 125907840344261) (lf 8302034753247350751392) (lf 3309933)) (node (lf 26391030841380) (lf 1794253) (lf 876643) (lf 13422362659))) (node (node (node (lf 4764917767) (lf 136354743648356) (lf 4764917767) (lf 4764917767)) (lf 97318390276241) (lf 14161584277) (lf 8255283261)) (node (lf 1220629) (lf 4094124085) (lf 15101305037) (lf 3244331)) (node (lf 1351843) (lf 98530627489893313900199942) (lf 130307497681061) (lf 98965710602256)) (node (lf 8560118009301034123428) (lf 14027432133) (lf 69826438291503) (lf 17046986878))) (node (node (lf 4899020805) (lf 29140480991253) (lf 47834259308566) (lf 141304358756543)) (node (lf 2080563219) (lf 4228341791) (lf 52232909938719) (lf 3195205)) (node (lf 95119098552453) (lf 44535120453701) (lf 128108608413863) (lf 109961632350236)) (node (lf 1532079) (lf 5302181903) (lf 16040927441) (lf 123157382692916)))) (node (node (node (node (lf 1204359) (lf 1925315) (lf 1204359) (lf 1204359)) (lf 8707709976289488437388) (lf 12396644407632502292496) (lf 67076786634802)) (node (lf 918820095555379332) (lf 12819161239) (lf 16711885001) (lf 3293443)) (node (lf 120409073885339) (lf 680003) (lf 53332690051153) (lf 3293521)) (node (lf 11342766215) (lf 8560262138234951729288) (lf 15638241449) (lf 876574))) (node (node (node (lf 13221568645) (lf 14362173526) (lf 13221568645) (lf 13221568645)) (lf 16040452239) (lf 6107619411) (lf 1153058409375531192)) (node (lf 1543675923) (lf 8254906427) (lf 1810525) (lf 3293467)) (node (lf 423355409148067854) (lf 15369609413) (lf 9445746396616225063072) (lf 3244399)) (node (lf 97318121824421) (lf 1925327) (lf 1925347) (lf 15033172003))) (node (node (node (lf 11208302727) (lf 136354877866086) (lf 11208302727) (lf 11208302727)) (lf 797232803100295312) (lf 14832672917) (lf 8188166204)) (node (lf 3557007381) (lf 499765) (lf 1008927827197264028) (lf 3178801)) (node (lf 1351717) (lf 127007486189767) (lf 1062977070778040484) (lf 117657408552976)) (node (lf 8560118009301034107016) (lf 14832738501) (lf 16040911055) (lf 109962437656616))) (node (node (lf 79791760605864921497911300) (lf 29140413874196) (lf 122610110881943) (lf 1153061709118554334)) (node (lf 5838659591) (lf 8523341855) (lf 69825364418591) (lf 3342661)) (node (lf 125905424130181) (lf 43985364631620) (lf 1071984270166999206) (lf 126454307012636)) (node (lf 1053944579064430754) (lf 14027448519) (lf 15906513073) (lf 15772057652))))) (node (node (node (node (node (lf 155653) (lf 14362001475) (lf 155653) (lf 155653)) (lf 4094009381) (lf 13893165199) (lf 1153052362330144944)) (node (lf 110510650499205) (lf 846777897163571364) (lf 972895731106496662) (lf 17249067257)) (node (lf 117657878806662) (lf 17114325167) (lf 140202833862875) (lf 3342663)) (node (lf 6641602578041397330052) (lf 119310502125765) (lf 136904835916005) (lf 286750))) (node (node (node (lf 873787397950718084) (lf 117661166649416) (lf 873787397950718084) (lf 873787397950718084)) (lf 7449485359) (lf 123709085556937) (lf 1859763)) (node (lf 113811198713999) (lf 104465551376534) (lf 6241869907) (lf 3227913)) (node (lf 414364153013239820) (lf 1859779) (lf 6510313552) (lf 3342685)) (node (lf 15503515783) (lf 647235) (lf 16712016041) (lf 11275624488))) (node (node (node (lf 13221798021) (lf 126458870415456) (lf 13221798021) (lf 13221798021)) (lf 3288703017) (lf 1728659) (lf 8523833435)) (node (lf 10403094675) (lf 12550824091) (lf 53332555702301) (lf 3326245)) (node (lf 10805805200) (lf 47834058006599) (lf 1876069) (lf 3187075)) (node (lf 97318121824393) (lf 5436448837) (lf 13429720636300764741676) (lf 15436374118))) (node (node (node (lf 13355901063) (lf 17047576702) (lf 13355901063) (lf 13355901063)) (lf 11289668610479358230546) (lf 120960776175764) (lf 69827176546366)) (node (lf 12147925139) (lf 4094074909) (lf 53332690001999) (lf 3227955)) (node (lf 55528088969221) (lf 127008023109831) (lf 56631493189671) (lf 10469228572)) (node (lf 876591) (lf 1695823) (lf 140203773452463) (lf 11275165736)))) (node (node (node (node (lf 548871) (lf 15301640259) (lf 548871) (lf 548871)) (lf 12685025453) (lf 1712209) (lf 1153051262549885104)) (node (lf 900799099506311300) (lf 846777897163456660) (lf 14564384969) (lf 141304291852512)) (node (lf 180232) (lf 507964) (lf 140202699612375) (lf 3260747)) (node (lf 1368103) (lf 128107132035271) (lf 15638257865) (lf 548894))) (node (node (node (lf 4630585349) (lf 13422649416) (lf 4630585349) (lf 4630585349)) (lf 11879702695) (lf 14027432081) (lf 141303956185305)) (node (lf 97317584773261) (lf 136901614280873) (lf 14967087323) (lf 3227925)) (node (lf 88521223348365) (lf 11953832472922519257092) (lf 123709890896033) (lf 3342687)) (node (lf 22542605918217) (lf 12175328519692063703106) (lf 1925227) (lf 1597475))) (node (node (node (lf 2617319431) (lf 139653010145376) (lf 2617319431) (lf 2617319431)) (lf 97318524493969) (lf 14832836819) (lf 16846119099)) (node (lf 12013723795) (lf 4094124085) (lf 15101305051) (lf 3326247)) (node (lf 319523) (lf 56629748359175) (lf 59380406698020) (lf 9663963152)) (node (lf 101716705222793) (lf 6241755205) (lf 1067481769849749676) (lf 1925283))) (node (node (lf 2751537159) (lf 1532083) (lf 52232641372183) (lf 141304358985951)) (node (lf 12147925125) (lf 103916332482716) (lf 53332689936415) (lf 3277119)) (node (lf 88255274378863047984037892) (lf 8486430125394151096454) (lf 56631426072614) (lf 98966515908636)) (node (lf 1417379) (lf 5436465167) (lf 16040960209) (lf 13087703092)))) (node (node (node (node (lf 1204357) (lf 876611) (lf 1204357) (lf 1204357)) (lf 15906218149) (lf 53331750395921) (lf 811091)) (node (lf 95117487743109) (lf 12819308695) (lf 136903762043081) (lf 3227907)) (node (lf 50029859676187) (lf 1597507) (lf 1144037465621479630) (lf 3211601)) (node (lf 10847144907794593103878) (lf 8560262142083443769540) (lf 128108608430249) (lf 15033171998))) (node (node (node (lf 9463472261) (lf 123159664394326) (lf 9463472261) (lf 9463472261)) (lf 16040452263) (lf 15101206673) (lf 140754200363192)) (node (lf 7674638256168252850312) (lf 4094124059) (lf 14698569883) (lf 3227927)) (node (lf 8117414157133615890572) (lf 15369576645) (lf 9445746397716005191840) (lf 3342701)) (node (lf 22542538801160) (lf 1925325) (lf 1007723) (lf 13423108168))) (node (node (node (lf 4765048839) (lf 139653278580836) (lf 4765048839) (lf 4765048839)) (lf 11879686313) (lf 14832836805) (lf 8255152189)) (node (lf 1946329107) (lf 4094124061) (lf 15101304989) (lf 3260715)) (node (lf 1368227) (lf 98531217785703672605851654) (lf 128108474179749) (lf 9664225296)) (node (lf 8560081976655523119240) (lf 14832771277) (lf 13503516619794991923246) (lf 98967321215016))) (node (node (lf 2751602697) (lf 33538661720085) (lf 51682885550102) (lf 140204578824415)) (node (lf 5838659603) (lf 8523341883) (lf 69825364451359) (lf 3227973)) (node (lf 125905692598437) (lf 40136939708425) (lf 127008828350631) (lf 117658213859356)) (node (lf 1925295) (lf 7449862223) (lf 17248936145) (lf 125356405981236)))) (node (node (node (node (lf 1335431) (lf 16643981379) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 14027448521) (lf 2056419)) (node (lf 918828892453707908) (lf 104465954128038) (lf 136904298930377) (lf 3318163)) (node (lf 119859250946194) (lf 811075) (lf 53332622934096) (lf 3162451)) (node (lf 15503532199) (lf 8560262142083443769480) (lf 136904835899593) (lf 1925150))) (node (node (node (lf 11074117765) (lf 15772336214) (lf 11074117765) (lf 11074117765)) (lf 8781505959783715618958) (lf 5839151123) (lf 2056315)) (node (lf 1812111379) (lf 12819341499) (lf 6510321755) (lf 3178789)) (node (lf 423372451913875478) (lf 13758931077) (lf 1859683) (lf 3285391)) (node (lf 101716168335525) (lf 1794243) (lf 2056427) (lf 15033720928))) (node (node (node (lf 13355786375) (lf 139653412798566) (lf 13355786375) (lf 13355786375)) (lf 1466419) (lf 120960776290500) (lf 8188035132)) (node (lf 3556941829) (lf 4094009373) (lf 1826911) (lf 3211569)) (node (lf 29140078370853) (lf 113812943986823) (lf 1044961022799544484) (lf 123154966773776)) (node (lf 385069) (lf 15906480325) (lf 16040911023) (lf 117659019165736))) (node (node (lf 92918464454791) (lf 32988905898004) (lf 119311441649815) (lf 1153061709118554302)) (node (lf 47830836371475) (lf 69823216705567) (lf 105785658228184424664186958) (lf 3162439)) (node (lf 99517413499013) (lf 40136872591368) (lf 1044962122311188646) (lf 10469859356)) (node (lf 1417261) (lf 14966989007) (lf 17248886993) (lf 136351522422836))))) (node (node (node (node (node (lf 286725) (lf 14362894422) (lf 286725) (lf 286725)) (lf 7315234853) (lf 16040845519) (lf 1071986469257216176)) (node (lf 110512261111941) (lf 846777897163571348) (lf 999917878962077846) (lf 141304358969569)) (node (lf 1543675913) (lf 139650796044462) (lf 123710025162959) (lf 3162443)) (node (lf 8412490009117514285188) (lf 128106595147973) (lf 128108608659657) (lf 1335326))) (node (node (node (lf 1089541) (lf 123158724870216) (lf 1089541) (lf 1089541)) (lf 4228243495) (lf 14027432137) (lf 1728691)) (node (lf 113261375774854) (lf 12416622761) (lf 8255152219) (lf 3293455)) (node (lf 88521223397525) (lf 1613893) (lf 123710025212121) (lf 3162463)) (node (lf 8486285992611741450374) (lf 745551) (lf 15638012073) (lf 12080021539))) (node (node (node (lf 1105927) (lf 15033262176) (lf 1105927) (lf 1105927)) (lf 3288702993) (lf 14698602707) (lf 8523833403)) (node (lf 12013707411) (lf 16845856923) (lf 6510321693) (lf 3211559)) (node (lf 15033704604) (lf 56630151028807) (lf 59930162520101) (lf 3219847)) (node (lf 128104984289447) (lf 6241787981) (lf 15906676941) (lf 876579))) (node (node (node (lf 13356032135) (lf 139654620758136) (lf 13356032135) (lf 13356032135)) (lf 1482931) (lf 1761367) (lf 69827176415294)) (node (lf 99516339626117) (lf 103916399665309) (lf 69825498701911) (lf 3277107)) (node (lf 55528894341157) (lf 118211393151111) (lf 61029808136231) (lf 10469269532)) (node (lf 876603) (lf 5436465223) (lf 140203773255855) (lf 15771959336)))) (node (node (node (node (lf 548883) (lf 15302418532) (lf 548883) (lf 548883)) (lf 15906250925) (lf 53331750412361) (lf 1007715)) (node (lf 900812293645844612) (lf 12416606375) (lf 16711885015) (lf 3162371)) (node (lf 163848) (lf 4161241136) (lf 140202699579599) (lf 3293515)) (node (lf 56628003282983) (lf 119310502125705) (lf 15638257833) (lf 1597470))) (node (node (node (lf 2483200005) (lf 15772221512) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 15101206729) (lf 141303956185273)) (node (lf 6493974569610265067656) (lf 136351858458792) (lf 16846135515) (lf 3277077)) (node (lf 121508719763613) (lf 11953940561512599404548) (lf 141302345441489) (lf 3178861)) (node (lf 26940786663433) (lf 1695949) (lf 893035) (lf 1335363))) (node (node (node (lf 4764803079) (lf 15301697636) (lf 4764803079) (lf 4764803079)) (lf 11879702697) (lf 14564352197) (lf 1144052309766652090)) (node (lf 14161207443) (lf 4094124061) (lf 123709890977949) (lf 3162411)) (node (lf 417827) (lf 56630687948871) (lf 55531914428452) (lf 10939924496)) (node (lf 128105521160329) (lf 7315497029) (lf 1957999) (lf 16644333688))) (node (node (lf 4899020807) (lf 1466515) (lf 51682885648454) (lf 141304358985919)) (node (lf 810733704834072708) (lf 103915929829532) (lf 69825498701855) (lf 3350935)) (node (lf 88255274414894044026257412) (lf 8486466157489704943750) (lf 60480052314150) (lf 10469531676)) (node (lf 1532077) (lf 6375989319) (lf 16040960177) (lf 109963242962996)))) (node (node (node (node (lf 1335429) (lf 1925187) (lf 1335429) (lf 1335429)) (lf 12684992653) (lf 53331750363153) (lf 811059)) (node (lf 95118293082253) (lf 12416508055) (lf 15101272265) (lf 3252619)) (node (lf 10404369013426366930962) (lf 565315) (lf 1144037465621446862) (lf 3244369)) (node (lf 11745435815) (lf 7969930299079227113608) (lf 16712016101) (lf 15301640222))) (node (node (node (lf 10000343173) (lf 125358687682646) (lf 10000343173) (lf 10000343173)) (lf 12819226767) (lf 8265082710607389065360) (lf 140754200232120)) (node (lf 7674638256168252833928) (lf 8254890043) (lf 16846119067) (lf 3277079)) (node (lf 52231030431767) (lf 13490495621) (lf 9445746397716005126304) (lf 3162479)) (node (lf 26391030841352) (lf 1695939) (lf 1941739) (lf 14362001443))) (node (node (node (lf 9597689991) (lf 15435915366) (lf 9597689991) (lf 9597689991)) (lf 11879686289) (lf 14832836757) (lf 7315628093)) (node (lf 3556941843) (lf 4094074925) (lf 123709890863261) (lf 3309867)) (node (lf 1466531) (lf 98531217821735768159698950) (lf 130307497435301) (lf 13087408144)) (node (lf 8560118005452542083208) (lf 15906513101) (lf 13503584176538449985582) (lf 11274838056))) (node (node (lf 4899086345) (lf 32988906012708) (lf 122610110882003) (lf 140204578693311)) (node (lf 2080563207) (lf 4228243487) (lf 69825364418639) (lf 3260741)) (node (lf 99517145063557) (lf 44535120453641) (lf 131407143297191) (lf 123155772080156)) (node (lf 1532067) (lf 7449731087) (lf 17248936113) (lf 126455917625396)))) (node (node (node (node (lf 1597575) (lf 16644595832) (lf 1597575) (lf 1597575)) (lf 3288719399) (lf 15101206735) (lf 2056403)) (node (lf 9961593105863934074886) (lf 104465954128022) (lf 1117015867454570696) (lf 3326211)) (node (lf 1286173) (lf 1614019) (lf 6510329948) (lf 3277139)) (node (lf 127004935774343) (lf 8560262142083443753096) (lf 136904835899561) (lf 16643981342))) (node (node (node (lf 13221601413) (lf 136353804124246) (lf 13221601413) (lf 13221601413)) (lf 1450033) (lf 12470404365078690807826) (lf 1040507)) (node (lf 3422724115) (lf 16845873339) (lf 53332555816989) (lf 3195173)) (node (lf 423372451913875470) (lf 15369543813) (lf 6913040483) (lf 3309935)) (node (lf 92919941079177) (lf 1925339) (lf 1941613) (lf 15301640227))) (node (node (node (lf 11208351879) (lf 16643981419) (lf 11208351879) (lf 11208351879)) (lf 3959857203) (lf 120960776290452) (lf 7248511036)) (node (lf 10182836931262867980292) (lf 499757) (lf 53332690034775) (lf 3244337)) (node (lf 55528357437477) (lf 127008023060679) (lf 1062975421309026468) (lf 15771762704)) (node (lf 483373) (lf 13758931085) (lf 17114718415) (lf 123156577386536))) (node (node (lf 110510650499207) (lf 99517816152213) (lf 122609976533143) (lf 1153061709118423230)) (node (lf 10256777031044682629126) (lf 69823216607263) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 125906229502117) (lf 43985364631560) (lf 1071984270166769830) (lf 15771861020)) (node (lf 3288703013) (lf 16040730831) (lf 17248886961) (lf 139650057355316))))) (node (node (node (node (node (lf 155655) (lf 15033172035) (lf 155655) (lf 155655)) (lf 7315365933) (lf 16040714383) (lf 1153052362329948336)) (node (lf 110512261177481) (lf 828761849185206420) (lf 999917328870719638) (lf 17249067233)) (node (lf 180244) (lf 4228358193) (lf 140202833862871) (lf 3195211)) (node (lf 8412526037914533249156) (lf 110514274869385) (lf 128108608659625) (lf 11274616862))) (node (node (node (lf 1409359877) (lf 125357748158536) (lf 1409359877) (lf 1409359877)) (lf 7449468967) (lf 15101206733) (lf 137454121795762)) (node (lf 1187857) (lf 16711622837) (lf 8255168603) (lf 3326223)) (node (lf 103914654638235) (lf 55530505183301) (lf 123710025212065) (lf 3211615)) (node (lf 1384489) (lf 876623) (lf 136904835670185) (lf 12080930868))) (node (node (node (lf 1006706695) (lf 15772418144) (lf 1006706695) (lf 1006706695)) (lf 3288670225) (lf 14430134419) (lf 17114816731)) (node (lf 14161191059) (lf 9224227824150620029082) (lf 6241755165) (lf 3227943)) (node (lf 1335331) (lf 56630687899719) (lf 59930162274341) (lf 85771570872336)) (node (lf 128105521160359) (lf 7315529805) (lf 15906676909) (lf 1925155))) (node (node (lf 1122313) (lf 12550840499) (lf 52232641470535) (lf 69826371108926)) (node (lf 10537312389) (lf 103915996946589) (lf 53332690001951) (lf 3309875)) (node (lf 55528894275589) (lf 127008023044231) (lf 60480052543558) (lf 10940022812)) (node (lf 10994736881380318609442) (lf 6376005711) (lf 9372022478413690945710) (lf 139649252048936)))) (node (node (node (node (lf 9518817198302440767492) (lf 15435874371) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12684992677) (lf 53331750412305) (lf 1007699)) (node (lf 1155085) (lf 12416606359) (lf 123709622509769) (lf 3187075)) (node (lf 1269787) (lf 507952) (lf 1008928926708973774) (lf 3342667)) (node (lf 56627600613383) (lf 128107668971721) (lf 136904835915977) (lf 13422362654))) (node (node (node (lf 4630683653) (lf 136352864600136) (lf 4630683653) (lf 4630683653)) (lf 12819226791) (lf 123709085524113) (lf 141303956054201)) (node (lf 7674638247921714299016) (lf 1531963) (lf 14832853147) (lf 3293461)) (node (lf 8117414157133615939732) (lf 13758963909) (lf 9445746397716005191888) (lf 3244397)) (node (lf 26940786647049) (lf 1679555) (lf 909419) (lf 1597603))) (node (node (node (lf 2617434119) (lf 15772450916) (lf 2617434119) (lf 2617434119)) (lf 11879702673) (lf 14564352149) (lf 8255283293)) (node (lf 7748434236364146507923) (lf 499771) (lf 14832853149) (lf 3195179)) (node (lf 811043) (lf 56630687883271) (lf 59380406452260) (lf 92368640737296)) (node (lf 6789194545579406164104) (lf 7315628109) (lf 69826438291535) (lf 17046683683))) (node (node (lf 2751537157) (lf 1482805) (lf 51682885648406) (lf 141304358887615)) (node (lf 1237015) (lf 1564735) (lf 69825364451415) (lf 3178821)) (node (lf 99517413531813) (lf 1646665) (lf 131407277777095) (lf 13087506460)) (node (lf 1925293) (lf 7449731143) (lf 17248936169) (lf 117659824472116)))) (node (node (node (node (lf 1597573) (lf 1597547) (lf 1597573) (lf 1597573)) (lf 15906349229) (lf 12396576851988690042896) (lf 679987)) (node (lf 112710479126669) (lf 12013854871) (lf 16711950553) (lf 3260675)) (node (lf 120407060603027) (lf 581699) (lf 1843297) (lf 3260753)) (node (lf 127005338443943) (lf 8560226109437932765320) (lf 15638241481) (lf 15435874334))) (node (node (node (lf 11074084997) (lf 126458199326806) (lf 11074084997) (lf 11074084997)) (lf 16040583343) (lf 1728595) (lf 136904768684216)) (node (lf 1204243) (lf 4228341811) (lf 9224371956933029675162) (lf 3293463)) (node (lf 279240221072211982) (lf 125907571875973) (lf 9445746397715736690848) (lf 3211631)) (node (lf 26391030824968) (lf 1794255) (lf 1958123) (lf 14362632278))) (node (node (node (lf 10134560903) (lf 15772467302) (lf 10134560903) (lf 10134560903)) (lf 11879653521) (lf 14564237461) (lf 8188166236)) (node (lf 1946329093) (lf 4094074909) (lf 14832738461) (lf 3326251)) (node (lf 1859747) (lf 118211393167559) (lf 1062977070778040516) (lf 109960827043856)) (node (lf 8560118009301034123400) (lf 14027432077) (lf 17114718439) (lf 13087604776))) (node (node (lf 4899282953) (lf 32988906012692) (lf 122610110881991) (lf 140203773386943)) (node (lf 5838725143) (lf 8523341871) (lf 52232641437727) (lf 3293509)) (node (lf 125906229469349) (lf 44535120437257) (lf 1071984270166999238) (lf 125354795368476)) (node (lf 1925307) (lf 4058707078566841466894) (lf 17248919761) (lf 12080472116)))) (node (node (node (node (lf 1335443) (lf 17046683715) (lf 1335443) (lf 1335443)) (lf 4228259887) (lf 123709085573265) (lf 2056371)) (node (lf 96216999387271) (lf 101167016493206) (lf 1794139) (lf 3350935)) (node (lf 270231922305826828) (lf 1630403) (lf 53332622934096) (lf 3178845)) (node (lf 11745419399) (lf 647245) (lf 128108474212521) (lf 17046683678))) (node (node (node (lf 11074183301) (lf 139652339056726) (lf 11074183301) (lf 11074183301)) (lf 3288719401) (lf 1761491) (lf 1007707)) (node (lf 5570224147) (lf 12819325083) (lf 6241869853) (lf 3227941)) (node (lf 423372451913842702) (lf 8412634141899923931268) (lf 15504023779) (lf 3342703)) (node (lf 128104447402149) (lf 1053962173398220994) (lf 7315693645) (lf 15302156388))) (node (node (node (lf 13355835527) (lf 16644923512) (lf 13355835527) (lf 13355835527)) (lf 3557187603) (lf 118761350267028) (lf 2089087)) (node (lf 99516339626131) (lf 499741) (lf 69825498701915) (lf 3326257)) (node (lf 29139809902597) (lf 118210990497927) (lf 1062977070777794724) (lf 136349106503696)) (node (lf 385059) (lf 15906611405) (lf 17114718383) (lf 125355600674856))) (node (node (lf 110512261111943) (lf 103916265447573) (lf 999917878962176198) (lf 1153061708313116862)) (node (lf 14429642899) (lf 11732696719070832476190) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 125905692565637) (lf 43985364615176) (lf 1071983720075411622) (lf 136349911810076)) (node (lf 4094042157) (lf 14966972615) (lf 17248690353) (lf 13422362691))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2a433c34708d9 0x396072817b05ce 0x1992434c2650539 0x183c332486b8c7a) (w 0x21be273847290db 0x11ca438c50d08fd 0x130428e4873868e 0x1ac037800e90eb)) (q (w 0x21e6311857890ef 0x42a43dc61d0cf1 0x185c237487d80ea 0x104070802290ff) (w 0x1172440c45b08ba 0x18f432d48838c3a 0x14141ab8484910b 0x222619a845e910f))) (q (q (w 0x3dc437488b81d6 0x223e29e8566911b 0x1fec448c4990fd9 0x22563a287069127) (w 0x198244bc35d0905 0x226e23688998c1e 0x7e244ec32f08b5 0x5440b78177109e)) (q (w 0x18e62d08638913f 0x118a450c16f03f1 0x1a6c35b48a3865e 0x1b54394870c8d37) (w 0x7e235bc1e70756 0xa7a452c5b70bbe 0x9a414248a78332 0x38c01148a981c6)))) (q (q (q (w 0xfc41fa889a9157 0xfd61af802287e3 0x1b5a44dc16f0515 0x117236bc1e70d3e) (w 0x18542a648ad887e 0x1ace3a086b2915f 0x22c626784d7077d 0x7e2459c2650509)) (q (w 0x207401148b58412 0x38423147cd8f9a 0x148240ec32f09ae 0x66c2be48b789ca) (w 0x22ee18081f89173 0x19921fac31f07e9 0x189414f48bd8c86 0x1b5636a81e6917f))) (q (q (w 0x1802460c4010bcd 0xf641df48c387b6 0x45c25b48c58956 0x1e3401141178892) (w 0xa54240478d8f0a 0x196a463c637087e 0x2202464c4c505c6 0x58413d48b19162)) (q (w 0xb8c15487d91197 0x22ae07588aa919b 0x209c06888cd0fda 0xf7c1ec855708be) (w 0x1dc431b84ab077e 0x54c416843f1162 0xce44668826919f 0x1fb431384b1077e))))) (q (q (q (q (w 0x10401180e3018a 0x233c22e845b01a2 0x18dc46388b10ee2 0xc7c4168369087e) (w 0x15cc2b8806502a6 0x66c46587da918f 0x11041ef83be919b 0x60c01f845f08c6)) (q (w 0x155c2ad81bb0426 0xb5c46688350666 0x20ec0a987ef01b2 0x12b431348cd8c6e) (w 0xcbc0738462919f 0x110c1df802309ae 0x228a468c8b10882 0x8f418848d389ae))) (q (q (w 0x102c033839c91ab 0x236625c865a91af 0x231622f88c508b9 0x221246dc63b0cb5) (w 0xccc2ad48dd85b2 0x2386325862691bf 0x238e19784250739 0x11b2472c6110cb5)) (q (w 0x30401148e789ca 0x116c22e84810082 0x23a621f84ad0962 0x196a475c4e50a39) (w 0x1cda476c4b905b2 0x174c477c3ab112a 0x23ce0ac81b091e3 0xc7c1b4843f1161)))) (q (q (q (w 0xc42458c06502a6 0x1a0c31848f585be 0x23e617c830e91ef 0x1a4a47dc2910cfd) (w 0x3c36888fd8e82 0x240625c846091ff 0x196247ec8fd0e11 0x228414349038b7a)) (q (w 0x24163a087089143 0x152a47ec8fd0755 0x99414349078c1a 0x242e16482849213) (w 0x1482486c1610a99 0x1a7c34e490f89da 0x1a7e13480ce8d3b 0x189a488c5bd0cad))) (q (q (w 0x2456325891384d6 0x195a48bc26b03f1 0xe2430449198c7a 0x246e23b86308713) (w 0x180248ec2d904ed 0x23ea48fc609041a 0x18cc24c836907fe 0x23ee032831f0c62)) (q (w 0x18cc148891b0cfd 0x123431848fb91f6 0x15d42b888fa9237 0x180448f85ca91f7) (w 0x248e32481f89243 0x1fbc492c2d90621 0xfe4304823d054e 0x19418f849906d2)))))) (q (q (q (q (q (w 0x249e2b886310aea 0xe241b483f90c11 0x3dc0854929863e 0xfe446a86089257) (w 0xe22496c5750ae2 0xb64496836911aa 0x19418f86291126 0x24aa1c4c5750ae2)) (q (w 0x24be3c4892d80ee 0x8f430449318fa6 0xda41fc8931124a 0xc7c153838906de) (w 0x15d4318892700ca 0x24ac3cf43898ae2 0x24a2499c077124f 0x15d403283890382))) (q (q (w 0x15c448d85710c62 0xe2603b837c8383 0x18ca494c0ef0215 0x148a0e0c5710382) (w 0x1a4c00749358816 0x12d406746938d2a 0x1a5603b810c896b 0x1ff249bc07706f5)) (q (w 0x13b43c44939854e 0x42a49ec51d1277 0x1114470493f80e6 0x250e36b873e9283) (w 0x102c4a2c5bd0c09 0x25260778106928f 0xc3a4a5c3cd0cad 0x1dc3b8494d847a)))) (q (q (q (w 0x245c14e494f8ed2 0xa0a4a8c1530342 0x1dc0da495384ca 0x255e160862692ab) (w 0x54c0fc895104d6 0x65c0fc49518342 0x23fe47f81e692b3 0x24224adc17d12a5)) (q (w 0x18ec32b495d854e 0x258634187fc92bf 0x1a02368c6d103cd 0x18342a4496385de) (w 0x1c2638483aa92cb 0x259e17382e503f1 0x1e024b4c68310c5 0xaf4450496b8d06))) (q (q (w 0x432450c5bb0c3e 0xfc142496d80ce 0x25c601b808c92df 0x2ba4b9c20f0509) (w 0xa9c4a94975814a 0x1dc03a874e92ef 0x25ee153886892f3 0x1a36347868d001d)) (q (w 0x189a347c0770365 0x3bc239497d819a 0x2606446878892ff 0x248a4c1c4e70f11) (w 0x136c28e49238b76 0x261e16f830a930b 0x1e7a4c4c2df0cb5 0xbe43c4498b911a))))) (q (q (q (q (w 0x344083498d861e 0x20fa4c8c0ef131f 0xb2418849939316 0x265e24c8368932b) (w 0x8a42e982f31285 0x4324a1c6610cca 0x5840d9499980e2 0x2676033810a9337)) (q (w 0x18da4cfc88d0f0d 0xcf42ad49a18932 0x172c46a86049347 0x189c22180230302) (w 0xee41fc81f9057a 0x12641648369075a 0x18dc142820f091a 0x684153826512ba))) (q (q (w 0x1940a9831f1156 0x22ae2b985750ae2 0x43246ac2d90cb1 0xb6448149a581b6) (w 0x258a4d4c63d134f 0x126446849ab8c76 0x1940a9831f06d2 0x26b6472827691a3)) (q (w 0x189c4d7c25b04ed 0x24724d8c4410c8e 0x1234458491d81b2 0x42a458c8d106ba) (w 0x35408349b380ee 0x26de07b878e936b 0x118a464c63d1191 0x36408649b9867a)))) (q (q (q (w 0x131434a87689377 0x22c446280d10a3a 0x120431384db0b76 0x231c31b8295051a) (w 0xd741b1848d087e 0x66c2b98571063e 0xcbc46c845a918b 0x1dda463c63b0c3a)) (q (w 0x116c06883331196 0x231c1df84ad08ba 0x23441b487690932 0x16ec16c8065063e) (w 0x24ac3b148c78c3a 0x1dcc3b8876900ee 0x1940a9831f1102 0x19b4326488191da))) (q (q (w 0x16ec4a8829d03da 0x2524468c61f0c3a 0x18742b988810c5e 0x231c1ac83b70c76) (w 0x1d8a440c19b118a 0x2ac09748ed8262 0xaf412c894f0262 0x181432681ed058a)) (q (w 0x12e42de810b0d06 0x18ec2dd865b0cb2 0x1172055c2d901de 0x2ac468862f11b2) (w 0xfe41ac888101a2 0x187431d88c7076e 0x66c2b985750ae2 0x2ae46282d90342))))))) (q (q (q (q (q (q (w 0x1182097c4ed10d5 0x240c302488181a2 0x18f416c8311047a 0x15d41fc83631326) (w 0x266a463c3410ae2 0x1a0c46348d180ee 0x1f6c27287e6918f 0x110c136862691b3)) (q (w 0x1fbc49887ec9207 0xd641b188ab118e 0x265a0e0c1c10336 0x231e18f86311236) (w 0x70418f88c506d1 0x13944b048c580ca 0x22c43b584c50a3a 0x231c45587ef0ff2))) (q (q (w 0x23141ae80650382 0x23f443b494f8ae2 0x236443087cf103e 0xe7419783bf1362) (w 0x12a41e4840b09c6 0x148c28e806701e6 0x43408381210246 0x36426288cd1192)) (q (w 0xd744558573063e 0x18dc0e082d90552 0x253c2b888c50932 0x10dc473896a8243) (w 0x48405587730c4e 0xd742b983411162 0x1940e088c7051a 0x15c446284990c6e)))) (q (q (q (w 0x239c4b440ab929e 0x16ec41d8627086e 0x231c2b983410156 0xa341ae80650382) (w 0x15c446284990c6e 0x48616c82748157 0x1202091c2f90cc9 0xb0c31341c1887e)) (q (w 0x18f409142c3858a 0xf26273846c858b 0x13fc1d588950e4d 0x192418086808953) (w 0x21de12383108ae7 0xbb244ac20f05d5 0x18ca174c2e903da 0x56413d42ed854e))) (q (q (w 0x22c624b86309157 0x2ac2b888fb1096 0x2ac344884a8ae3 0xc9423148c58ae2) (w 0x15c434188c4918f 0x231621f845e8ae3 0x152a091c4f90245 0x180a464c2790c2a)) (q (w 0x18da1eac60907aa 0x6c08148cd891a 0x184c2b348d9803e 0x124431a48fb88e2) (w 0x253e217839491fb 0x44608881130d6d 0xc12089c4970c69 0x15ea4a8c1e903da))))) (q (q (q (q (w 0x40a4b0c5830a7e 0x22ca4b4c0130022 0x23640c38185041e 0xaec17548b392d2) (w 0x264e282847e92d7 0x25be132896f12ed 0x120a4cbc4891189 0x1f324d8c0ff088e)) (q (w 0x1cc3ab49bd81fe 0x1d14378475780ee 0xa0a4dfc7130de3 0x27060f68267030a) (w 0x270e0318065053d 0x27162e785d10d6d 0x15e24e3c6130ad5 0x8bc0d249c98a7e))) (q (q (w 0x22fe31288bf053a 0x20b24e5c4230a71 0x107429b49cd8b42 0x10742828536939f) (w 0x274e177886a93a3 0xa1c14282bb1129 0x275624481c0912b 0x22d24ebc34708e1)) (q (w 0x16c2bd48b5845a 0x276e30d867a93b3 0x15ea34ec69d001d 0xa7a4eec53f0b02) (w 0xaec18249df8346 0x177c2eb81a493c3 0x22ea4f1c67b0536 0x7c417548bb8606)))) (q (q (q (w 0x279e0c0828693cb 0xa7a119c2330535 0x27a61328869045e 0x27824f5c53d0ad1) (w 0xa1a4f0c86913d2 0x141c240497392e6 0x27be45d886893db 0xd1c4f8c53d0ad5)) (q (w 0x27d631e812293e7 0x27de13289e10509 0x27e6216858b0735 0xa6a4fdc0c70c4d) (w 0xcc42ab49fd80c2 0x187c33d49ff8b8a 0x280e29f85769403 0x27e2502c63d0cc5))) (q (q (w 0xb7c43b49f986c2 0x19f42ef8922940f 0xb7c3bc4a098cfe 0x283616f87709417) (w 0x24161d589050de5 0x21aa507c61b0ab9 0x8440c24a1189f2 0x1932509c1510076)) (q (w 0x16dc2f3464d8b76 0xdb618f836c8bcf 0x15021b5c31f06d5 0xc7c1b445418646) (w 0xcfe18e833e86d3 0x692443c48f110d 0x16d42e541a582a6 0x6160a881848b97)))))) (q (q (q (q (q (w 0x61a0c1c1510305 0x5440c4418782a2 0x23062db88c08313 0x170a45ac1511169) (w 0x52c0c845c38b5a 0x64e0a581928323 0x10f2131c14d04c5 0xc54196443d8632)) (q (w 0xd4618b8350865b 0xd4a1aac31706a9 0x5240b44353862e 0x17562d785d482d3) (w 0x174a195c3150655 0x5240b545d38b5e 0x5b60a4816c82d7 0x27024b7c2a712dd))) (q (q (w 0x13d41f849c183ea 0x23a61dd88e887e3 0x271250ac4c50a39 0x1a6400749c58b5e) (w 0x1a46348800e8d33 0x79a007c697001d 0x1b3c0f346978d9a 0x79e36981e68d9b)) (q (w 0x98a367c6e304c5 0x1b9c13146d38dca 0x98e37082628dc7 0xeaa370c7050755) (w 0x1c2c1d546e58e0e 0x1c1638683aa8dcf 0x10f21d5c70f0755 0x1c6c21e47078e3a)))) (q (q (q (w 0x1bee3a186fa887b 0x1cd2385c7430e49 0x1d0c34b470d8e86 0x98e3a182628d2f) (w 0x10f2370c7430dc1 0x1d1435e443d8e86 0x1a463a286908d7b 0x1b92366c7450d99)) (q (w 0x1d0435146e58e8a 0x1aae3a086aa8d47 0x1b1a35fc7410d7d 0x1d0437946c78e82) (w 0x1bfe3a086fe8de7 0x1bd2367c7410d9d 0x1cec38b46f58e76 0x3e39d800e8e1f))) (q (q (w 0x1b9a0f3c73b03cd 0x1ca435246e78e76 0x1abe39486ae8d4b 0x1bda35cc7290d71) (w 0x1ca438046f78e52 0x1c5e39487188e03 0x1a6238cc7290e41 0x1ca438246998e52)) (q (w 0x1a9e37686a68e0b 0x1b2a361c6ed0d85 0x1bb435846cb8dda 0x1b7e37686de8d63) (w 0x8a376c8190045 0xc8401143b5876a 0xc7618e80228643 0x8a38dc7ab0045))))) (q (q (q (q (w 0xc4c011471d902e 0xc7e18f80228627 0x8a191c3230045 0xeec01143af875e) (w 0x1c863eb80228777 0x8a392c80d0045 0x208401147299002 0x1cee40280228e6b)) (q (w 0x8a3a0c8110045 0x1fac01147439012 0x1d563aa80228e8b 0xefa011c76f0045) (w 0x1ebc1df40218042 0x5e00b83be8edf 0x1dba00ec01d077d 0x1f2c37643bf8f96))) (q (q (w 0x15060ab85408ddb 0x1c7238dc1470e35 0x1eb4189471d8f92 0xc8e0ab83228627) (w 0x1c92390c7a30e41 0x1ecc39447258f7e 0x1cd63e887348e53 0x1d0239dc7b70e75)) (q (w 0x1eec3a147418f86 0x1d163d387448e87 0x8a3a6c74d0ea9 0x58446440238ece) (w 0x1dbe0b0854e8eab 0x1eae0b088af04e9 0x1ebe12f825d11fd 0x1f0e13d827702be)))) (q (q (q (w 0x10b42cb83330739 0x7401087cc8f97 0x15ea3ebc85f002e 0xbac14247eb8336) (w 0x200630f864912e6 0xc2a402c8bb0539 0x203616b880985f2 0x16b410083cd0d6d)) (q (w 0x1fd2408c54b0a9a 0x1a4a40bc7ed068e 0x11bc239843b0692 0x13dc27887049033) (w 0x23260ba82869043 0xb7c3b54a1784ca 0x10742974a1985b2 0xc0445a4a1b8a12))) (q (q (w 0x21e40eb81d50536 0x22d60cd85d70b1a 0x15e250ec3250a91 0x28862eb8a1f8336) (w 0x1472511c5990a7e 0xc942304a258972 0x28a601f8282944f 0xcaa4e0c9c104ce)) (q (w 0x183432b4a2b8dde 0x123431a4a2d8a96 0x6340c788fe945f 0x99c4e0828491ff) (w 0x22f626f88bc9463 0x1472519c0d70219 0x5240d84a3589c2 0x3c35a4a378296)))))))) (q (q (q (q (q (q (q (w 0x28400e46b581fa 0x28e626f851c8143 0xa2251dc50b0fad 0x28f613280d102b2) (w 0x1ab251fc4ed0f39 0x12f451c400f801e 0x152c0b1832a9473 0x10c19f4a418a92)) (q (w 0x38c07583129487 0x291e1ad8394948b 0x21c2524c0e908b9 0x3ac22e4a4b86ae) (w 0x293e0698698949b 0x218c00b801d0e69 0x24404180b494a3 0x24617d86648107))) (q (q (w 0x294e03580f50215 0x1ef252ac54b10a5 0x295e0a4814f0a96 0x240252cc15912a5) (w 0x40439a490181a2 0x16b42d9865894b7 0x297e068845c94bb 0x11841ee803d067d)) (q (w 0x195a530c0e90266 0x122c22e4a638b66 0x12a2533c0e914cb 0x29a6442865b0c7e) (w 0x153c535c06f0655 0x190432d4a6d836e 0x26f2169c2d314df 0x88c33149bd8202)))) (q (q (q (w 0x88c3334a71843e 0x3440864a73843e 0x29de132828894eb 0x1ac085804f0365) (w 0x29ee34b86d894f3 0x105c388c6e10e21 0x1b9418d8a4094fb 0x1bc620b87130de2)) (q (w 0x1be2520c35d08fd 0xc54017832b0d3a 0x10fc245848094ff 0x2a0e017810c9503) (w 0x2a1618b8315126d 0x1b42543c5b10a95 0x198a544c2b70d9e 0x18542b54a8b8ba6))) (q (q (w 0x2a3e36f83aa951b 0x298a548c1630365 0x17343034a638b5a 0x8f4183868b0cc6) (w 0x6ca549c63d0cbe 0x2a4a54ac14b0292 0x18f444286570b7a 0x2a4e291840b0a2e)) (q (w 0x170454bc1ff0cb9 0x2a6e1678a6e9533 0x195a54ec00101f9 0x2a7e2df83c312ca) (w 0x196c16f8a9d01b9 0x1adc05c863f09c2 0x1dc542810d0216 0x1abc34d8717082e))))) (q (q (q (q (w 0x2a7c1f38a630daa 0x105a54eca9b0a46 0x153403b832b137e 0x140a4814f152a) (w 0x2a64137823f153a 0x26fe2918a9f07ce 0x26fa007c00f01b9 0x15aa4dfc51d048e)) (q (w 0x8744f54aa180a2 0x14f42a54aa38446 0x2a9e1f98566954b 0x1bc5414aa987da) (w 0x2a860278aa09507 0x2aae0b1802f0a99 0x182236ec6930db9 0x14f42a44aad8bae))) (q (q (w 0xf2c1e7854e955f 0xbcc39b8a8a9563 0x18342d886b70dca 0x2a2e558854b154a) (w 0x2ace2d985af0cc1 0x2ad617986450cc9 0x88610f8221027d 0x175c2c5835d0aed)) (q (w 0x2ae629e8aa0956f 0x4f255dc43f08c1 0x1b44178830b0566 0xe5a159ca530d26) (w 0xb241854a538862 0x198255fc2ef157b 0x2b06274852107d2 0x1962543c5ad150d)))) (q (q (q (w 0x1862561c5c103fe 0x1b840f285b104c6 0x2e406e86a9087a 0x6bc0b1810b021a) (w 0x98e179830a83cb 0x2a1c54586b70caa 0x13041378ac103ca 0x2b0c53884c50976)) (q (w 0x10fc53341e58c7a 0x2a143b687ff14cf 0x10fc0748a269517 0x53c3b2854d144f) (w 0x151c1bf4ac58292 0x193c2a28618958f 0x25964b286588c9f 0x1482564c40d06f9))) (q (q (w 0x259a27fc4ff082e 0xadc3274acb8342 0x1a5c167830b12ca 0x130419584ff074e) (w 0x12e42628ac50976 0xc9455d43a78e16 0x1c3c1d3893709ff 0x3d4028843d0dea)) (q (w 0x37400786a90d5a 0x42c08680d10172 0x6bc0b18247047e 0x79425d826f03fa) (w 0x12e42628a8b158a 0xe9e05c800e83cb 0x13ac15983eb0a41 0x10f634e86b50756)))))) (q (q (q (q (q (w 0x2922356c0430639 0x299c3b146f5887e 0x10f4078870b8f1e 0x2b1454584bb0982) (w 0x29e454384b9098a 0x1a6c17880fc887b 0xc2c36286c90d9a 0x153c29e86550326)) (q (w 0x1bc54181b30a9a 0x10f234dca870006 0x9bc34d83a70d2a 0x12e42628ac51516) (w 0x1314385443d94f2 0xbc4185469b8972 0xfac09c470f859e 0x1c3c35b84eb0a42))) (q (q (w 0x3c05d869b159b 0x42c083807700de 0x12ec260826f087a 0x12e42628ac51516) (w 0x8fc1218a79150e 0xdfa0f2c9bf03ca 0x241c561443d882a 0x19bc289469b8b82)) (q (w 0x181413282a3090e 0xf6c0c585a90c16 0x6cc2b083ad0762 0x940168355067e) (w 0x3bc02883a70dfe 0xd04085810d0e12 0xdfc1bd840b081a 0x122c192882700ee)))) (q (q (q (w 0x10fc074845d1576 0x130425d84c50eee 0x8f40d3826f0a2e 0x79440587bd109a) (w 0x38c392466f8972 0x120c445845d06be 0x209a4dfc43f0916 0x41c03b80d114ca)) (q (w 0xcb2532c43f0216 0x1dc208837b1506 0x2a0424388270682 0x122c4454ac3887e) (w 0x42c3928077104e 0x10fc077810101fe 0x5b453c869c958b 0x42c0868a830172))) (q (q (w 0x1be403b837b0d86 0x121c56188270682 0x1ef41378ac51502 0x6ca53cc43f1016) (w 0x90c53c4ac3805a 0x29e628e852309b6 0x29e254bc201152d 0xbfa0f2c1e50cde)) (q (w 0xaca337c4e9026a 0x58c56082ff01e2 0x148420683eb14da 0x1b3437786e90cde) (w 0xac451b86b70d2e 0x1a02159c311061e 0x1dc385466f8bae 0xacc17a8225036a))))) (q (q (q (q (w 0x2b0417f42b3861e 0x1adc3668acd0dd2 0x29b417a870a94db 0x1bc035800f0176) (w 0xacc085810700ee 0xc3c1588a3704de 0x1522159c31105ba 0xacc2d8877b144e)) (q (w 0x12ec26286550ca6 0xace18884b90982 0x1c2e0b1806f036d 0x12e42628a8b0565) (w 0x10fc24588968567 0xace0f282b2912f 0x6da536c5d70af9 0x118251ec10d147a))) (q (q (w 0x1ab253cc43f01d2 0x136c24246ad82a2 0x1b5a562c0ef1517 0x2a2a566c3ab0b82) (w 0x18ec3404a8b8682 0x2b4639c85d2959f 0x29da569ca810f1d 0x2b4c077810701a2)) (q (w 0x1b3411281b102b2 0xc3c54d82c905ba 0x147426d8a370622 0x105c38981e514c6) (w 0x148c28e83e7153e 0xc3a389c0730566 0x170454e8ad385ea 0x1cc38984e10de2)))) (q (q (q (w 0xf9c0f28a3704de 0x148c54f8a630a3a 0x1acc07e46f18566 0xc3c54d82250da2) (w 0x6d40278a63146e 0x1c4e085810d0172 0x5743898135061d 0x1c4e28e810b036e)) (q (w 0x79438980770de1 0x1b1c0c942b38566 0x16b42d885488de3 0x117c1ec84d895ab) (w 0x2b662eb857e95af 0x26fe53280ef137d 0x74532c021063d 0x135c4458a4b08fe))) (q (q (w 0x1ddc21f848b099e 0x136c42787bf11ea 0x209c4df84b90a3a 0xc441648a3d00ee) (w 0x1e524dfc2b303ca 0xc3c4df885305f2 0x170a0f2c2b303ca 0x174a159c7050e62)) (q (w 0xf1c35b49bf8e7e 0x62c5488690947b 0x175c1aa857f0dfa 0x196a548c3410ac2) (w 0xb241d584bd0c7e 0x58c53b83a70d3a 0x20dc29e854d02b2 0x1441f284111522))))))) (q (q (q (q (q (q (w 0xc94310837b06fe 0x1ed4137846308ba 0x2e406888391006 0x1a7451c83aa9523) (w 0x2a4a51cc0b9074e 0x183429e89430a32 0x58c385854d0486 0x1441f284111472)) (q (w 0xc9441f837b06fe 0x43406884631522 0x208c24e80770216 0x200c3da826f0a2e) (w 0x28e60f288351072 0x188429d8a1d08c1 0x19641678696943b 0x152c195860d0dde))) (q (q (w 0x8fc03781af0a9e 0x2b2c53b4a918486 0x62c54881b302b2 0x18142de8a1d0af2) (w 0x1edc41d858b0bae 0x3a41b788390f6a 0x1d64218823d0ee6 0x58c2a64a91848e)) (q (w 0x2a8405c83a714fe 0x2b2e29e810b021a 0x27ac19583ef1209 0x6bc0d6854d13e2) (w 0x20dc29e8acb00de 0x200c3da826f1522 0x15e2482c36f1072 0x2b2e2c58a918bae)))) (q (q (q (w 0x2a940d888370316 0x195453b8a1d02b2 0x3a448283110592 0x131426084bb0ee6) (w 0x8fc1218a9c920b 0x29da50ec51d048e 0x2a74074822511e6 0xb2416e80730ee6)) (q (w 0xc44187871311ea 0x241428e8713943a 0x98a479c7b504de 0x90c36a4905859e) (w 0xbdc35b4a1d847e 0xc4454ec30f05ba 0x2b043828905143a 0x1ed431e84c10976))) (q (q (w 0xc3a56dc8391006 0x2a4c54e4add85ee 0x1ed44428a9b153e 0x148c1f388391006) (w 0x79441a851d09be 0x176c0d085789527 0x20fc56d8a92953b 0x28e40f2883511e6)) (q (w 0x1ed4137871291e7 0x20d447984b90a3a 0x7439d41e583ca 0x1c4e41d8021002e) (w 0x46c00c808d12e9 0x25d6206852091e7 0x1ada51cc0b901b9 0x2b6e17a8a939536))))) (q (q (q (q (w 0x15da56fc6eb05fd 0xd742eb84870c42 0x28fc28e4ae18b16 0x2b8e03b837e947f) (w 0xa64572c61b0d01 0x175c5368ae10aee 0x26f4240429986ba 0xd7c080848295c3)) (q (w 0x1094197839495cf 0x120c28580570fae 0xd7c21f8a4b08fe 0x2bae21f848695d3) (w 0x1ada576c18b0365 0xbe43334ab5956a 0x2bc6194837a95df 0xa62579c53d0a99))) (q (q (w 0x10fc52042998b16 0x17343304a418916 0x162c1ae839a95eb 0x2be62c488cc95ef) (w 0xaf44b74afb854e 0x3fc474831f0c9a 0x120423f86270202 0x28bc21f848d0d06)) (q (w 0x2bec2a082a704ca 0x23a603b882d0f66 0x12c432682bd1461 0x1a0c2c485410c4e) (w 0x23a4517843f119a 0x69c4168265054e 0xf6419f48e980ee 0x1472518c45d08be)))) (q (q (q (w 0x23a40f24afb87ce 0x177c08081a491d3 0x99433f88690536 0xa9c494886895fb) (w 0x34455e828495ff 0xc12580c2ef021a 0x27a44fb89e11382 0x6124e0c92912f6)) (q (w 0x2c0e153895312de 0x2c0a582c5db0af9 0x2bfc1778951157a 0x2c1e0d38683157b) (w 0x2af41328b0115f9 0x69c58382ed0b12 0x2af60f288e9054e 0x18d257ec4ed0a39))) (q (q (w 0x19d43134b018d06 0x11d423c854112f6 0x1a0c17686350b12 0x2c0a584c2a704ca) (w 0x189a4f0c9e112a2 0x18d42dd85b908ea 0xa9c13286831612 0x2bfc23c89e088eb)) (q (w 0xa9c0d38b070c6a 0x74356447588ea 0xf6400b833e93c3 0x2af257fc45d08be) (w 0x11d647481e508ea 0x175c33c861b0af1 0x15da474c5890d06 0x175c05586790c36)))))) (q (q (q (q (q (w 0x23a6341858911d2 0x1c124c4c4c51311 0x6d255ec4e909be 0x27ac1aa4b07847e) (w 0x218c0108a509613 0x10fc246845c94a3 0x246e341891a9617 0xa7a586c63d1311)) (q (w 0x104c2914b0f9252 0x16ec33c88628827 0x5540a882829623 0x2c462db8b109627) (w 0x3bc58ac341090d 0x121c310857a962f 0x3a407580229633 0xd5c1af8a649637))) (q (q (w 0x2c7615381e494cb 0x222a58fc0e3063d 0x18fc32b4b21887e 0x2c6e0718b1a9647) (w 0x1502592c4db0a41 0xe41c94b278b72 0x38c22f4b298736 0x28a651482849657)) (q (w 0x124c58e85a10c6d 0xc7a23ac47503ca 0x10fc1af83851656 0x15c1ca4b1d9642) (w 0xd7c0808484965b 0x2cc62238320965f 0x2482599c63d0cc1 0x1a0c1764b358bba)))) (q (q (q (w 0xb7c46d4b3783ca 0x22cc40248db898a 0xa9c132895d12e6 0x1dcc46d86269167) (w 0x20ec45980e9089e 0xa9c31a82650f6e 0x79423a8683034e 0x2cdc0f28589164e)) (q (w 0x3a44b382849167 0x1dc0d389c091b7 0xa9c23a88b31046 0x16844d0447583ca) (w 0x79415384751167 0x284c312828883cb 0x189c334860488eb 0x14ec2de820907a2))) (q (q (w 0x15342a78185067e 0x19a619281590086 0xfb44e0ca8f0491 0xdfc1bc852100ea) (w 0x16f42e086050816 0x259410d85df047a 0x29dc16489670622 0x29e407483250cd2)) (q (w 0x1f943ea87d90ed2 0x99415287a30fc6 0x12ec26084c50972 0x1d421e4669887e) (w 0xde41f68520887b 0x2cde15287de951f 0x2cda37ac6f50ed1 0x177c56746698cd2))))) (q (q (q (q (w 0xb9c4b3865b1176 0x175c3f04b398592 0x874111860513d6 0x1adc17a830f047a) (w 0x1f543d087e309c2 0x16f42e087871677 0x2ce453b8159145a 0x2a6c3f287a301d2)) (q (w 0x16f459d4b3d89b6 0xb7c54c8a690cba 0x2a6c3ea87e311ea 0x2cee291840b0a3a) (w 0x104459d8b3d0ed1 0x148c28e840b081a 0x2cee0f282a50fb2 0xeac19486c302d1))) (q (q (w 0x183431f82030a92 0x2cf632b8a2d0cba 0x145c34586691675 0x2a3a334c1e5166e) (w 0x87c1244a8f881a 0x170432a83110616 0x5641648a769677 0x1b7c59d854f12ca)) (q (w 0xc9421e8a8f0756 0x12ec3b480e914f2 0x1f8c25c84c50982 0xec44794b3f8faa) (w 0xcfc0f481ed075a 0x29e40988043030a 0x42a479ca1301d2 0xca41bb810d1472)))) (q (q (q (w 0x2dc05087209473 0x1c403680af0d3a 0x1f543d087e500ce 0xdec07a83548143) (w 0x248c0bd80a10216 0x28e42a6853b0c4e 0x1adc35886fd0436 0x1e1c27083ab0dca)) (q (w 0x284c47984d7099e 0x10fc0748a7702b2 0x1e843f187a304de 0x1d3c208840d0faa) (w 0x4740f287d9082a 0x23ce036810a8143 0x1e8c1328b390141 0x170426d8a9b0fca))) (q (q (w 0x1034208826f167a 0x1f6459f851d0a46 0x2860f287e30faa 0xc2c270821f0d6d) (w 0x1da447a82df14d2 0x104459e85c10142 0x2a6c291851d081a 0x1f642d48561167e)) (q (w 0xa943f187a10faa 0x17ec2fe81e504de 0x2cdc28b868b0cd2 0x90456940a183ca) (w 0x29f42548a930bf7 0xb74188466987ce 0x1e1a5a1ca991683 0x147454f866909c2))))))))) (q (q (q (q (q (q (q (q (w 0xdbc32f8b430a46 0x2d163ea87a10fc6 0x2cdc28b868b054a 0x1bd259bc0a103ca) (w 0x12e426282a50916 0x2860f280a1166e 0x2a9a37acaa3061d 0x16fc2a44aa7868a)) (q (w 0x2b3459e4b37864e 0x95c3a44acd94c6 0x13843c74b478c0a 0x251612b89449693) (w 0x1aac59d8a390a91 0x131437287090db6 0x2d2e20a84bb0982 0x2d3656a8a270ef5))) (q (q (w 0xdec16e807102d1 0x28e41a089650a9e 0x1aac35f85771676 0x1b94384853b0db6) (w 0x12ec26084c51696 0x25142a44b4f882a 0x2d3c18a831b0ea6 0x251620a840b0bae)) (q (w 0x74a5a7ca790ef1 0x1b41aa4b5182b2 0xd141bc4b5386f2 0x2d4e5a9837e868b) (w 0xd42554caa90a41 0x1bdc3984b5580a6 0x2bee57d852296af 0x159a53dca7b0491)))) (q (q (q (w 0x2aa45acc3e907ca 0x2b3410d88da9553 0x1474208840d09c2 0x9bc59f870f0a46) (w 0x1f543d087e50f46 0x2d6e25c8a66967f 0x1e1c59f87d9168a 0x28428b868b04ca)) (q (w 0x2b3259fc1e50fbe 0x87c31f85bf081a 0xb4c32d865d0a46 0x131416f88f50616) (w 0x18fc2df8668959b 0x2a6432d865d0a46 0x1314566851d11ea 0x1f7c59f876905be))) (q (q (w 0x9bc3f187a10faa 0x145c345865f03ca 0xc3c3a58ada9533 0x16f4302823d04ae) (w 0x22d2566ca63167a 0x205418a837b00ce 0x102c20a8acd062e 0x13842eb858d153e)) (q (w 0x1ec43ff8668916b 0x298c32f84e1116a 0xc6c2a448b5953e 0x16f459e8acd862a) (w 0x298c2058415168e 0x2d243344adb953e 0x22d456d87b10ffe 0x298c32f858d0bae))))) (q (q (q (q (w 0x99446d48b5953e 0x87458989eb10ae 0xc2c18782c90446 0x298c549821b05ea) (w 0x2b6e2ea89ea9527 0x2a4c0a581df0f82 0x2a4e53187050e7a 0xc6c2a68b3914b1)) (q (w 0x29663d68815062a 0x2a7c5a184e11525 0x3a41424a938a3a 0x2a4c53482c904ca) (w 0x147426d88b514b2 0x9bc5a18a63153e 0x148c1f3865f03ca 0x1cdc2ea4a698a3a))) (q (q (w 0x3444a489ee9527 0x2cf64a9828502de 0x99428e84db1672 0x2cfe42787bf1673) (w 0x16344a24a6994d2 0x3a44858964928b 0x1b7c51c8b3b04ca 0x47413783ab0d62)) (q (w 0x1b7e20a84bb0982 0x9940748159050d 0x242e18a831b0a9a 0x28e60ca83030535) (w 0x20b459dc26511b6 0x103436f4b458f66 0x289c5a946df9216 0xc945a94b478ac2)))) (q (q (q (w 0xbd437a4b49969e 0x159c1a58190969f 0x14f45a785d513d6 0x1cf437e8b471692) (w 0x1c1437284a90d96 0x4745a6865f0756 0x289c54746fd9216 0x2d1436f85210dfa)) (q (w 0x12e408e81e5169a 0x1ffa36fc4bb0982 0x1bf618b831506f2 0x2cea36fc6df14d1) (w 0x1b7e36f87bf109e 0x1efe05980330161 0xf6c19f80e50b95 0x16342eb860481cb))) (q (q (w 0x19a627086689217 0x1e6a534c1470f0a 0x29a459c87c70cd2 0x298c28e84db14b2) (w 0xdbc32f8b43153e 0xb7412283108cd3 0x2cfc334852294b3 0x29a627585208cd3)) (q (w 0x2cf2334cb5b0cd1 0x19a436f4b3984ca 0x20044c888688cd3 0x10fc31346df8cda) (w 0x2c9c59ec6df1677 0x2d0c28e83e7116a 0x148c13281e504de 0x2cfe2de865c916b)))))) (q (q (q (q (q (w 0x2a5c10f863f1479 0x2a6c32d865d0a46 0xb7c57d83110616 0x21343de880b0eee) (w 0x14f43bc48b5916a 0x1dec2068b4b128a 0x258a3bcc4c50eda 0xb242a0830b0bae)) (q (w 0x99436f8b390c4e 0x10fc3bc852109b6 0x1dc43b3877d0eee 0x79413788b5098a) (w 0x1a2c0508a990cd2 0x66c53645418a2e 0x2cf236fc5a506ba 0x1b7e36f8b2704ca))) (q (q (w 0x15023b3c50b08fd 0x28454c86690dbe 0x5a2050c5170d16 0x162c2bb4541840a) (w 0x163451046698bae 0x15dc2b885788dbf 0x10041b545718cbe 0x11f41b4456f8ade)) (q (w 0x19323bcc06307fe 0x612336c66d0582 0x126431c48b58666 0x251620a85208c73) (w 0x2c405980330135 0x288634286348067 0x11b251ec3ff06d9 0x1644ec4a9989b6)))) (q (q (q (w 0x2bee273851c93b3 0x120c24083ff06d5 0x22d259ec4471673 0x25cc0c248b5866a) (w 0x11042304b43850e 0x271e4e38866968b 0xbbc07782a10316 0x2d1e1a3886b10e6)) (q (w 0x2d262e3817d0ab1 0x15e25a5c5890c65 0x14825a6c5770156 0x14fc2ac4b4f89ce) (w 0x1a0c2ca863296a7 0x160c29f855696b7 0x8ce11b823296bb 0x118a5afc43f0905))) (q (q (w 0x68c4b048b5916a 0x9944fe897a92c3 0x160c29f8b4c93fb 0x3cc07c869c96c3) (w 0x2d8e38483ab1032 0xa721f8c3f107ed 0xc9422d43f792fe 0x2d9e21f845a96cb)) (q (w 0x19fc33e82331245 0xccc22d4b699176 0x125445a4b6b892a 0x2db624488ac916b) (w 0x256a5b7c42d0c15 0x4045af4b7185ce 0x12ec26e851c96e7 0xb7454b831096eb))))) (q (q (q (q (w 0x2dde2168536952f 0x18625bcc53f0c4d 0x10422e4b7b8c7a 0x91c1874b7d88b6) (w 0x2e062d0856e96ff 0xdea5c1c0d9020d 0x118a5c2c315062e 0x14d25c3c0e7066a)) (q (w 0xd642bb4b898866 0x2e362eb86789717 0x2e3e18c831711cd 0x11c25c8c2d90615) (w 0x19fa5c9c319062e 0xc4a5cac5dd0a12 0x24325cbc021002e 0x60a5ccc31b062a))) (q (q (w 0xccc22f4b9b8426 0x2e7e199855e973b 0x120a5d0c41f0a6d 0x12025d1c48107fe) (w 0x168447b4ba5891a 0x11741ec845e974f 0x2b5e56b845c87b3 0x159a5d4c50d1749)) (q (w 0x16243184bab8b9a 0x2ebe2c18630975b 0x2ec623f80630901 0x2ec25d9c3650909) (w 0x74a5dac43f091a 0x18c25dbc06704ae 0x155a5dcc4910d12 0x95c3044bbb8666)))) (q (q (q (w 0x102c20a85cd0ea6 0xc5418b83790ace 0x1b641244bbd8636 0x2f0620d839c977f) (w 0x12be25984af08b9 0x2ec2259c5dd0cfd 0xccc2314bc38c3a 0x2f1e283852e978b)) (q (w 0x2e5a5e4c44308b9 0x2e725cbc815003a 0xc645bd4bcb8886 0x11145d84b7b8636) (w 0x2f3e16c865c979b 0x2d25e8c4e70f15 0x1ffa5e9c42b012e 0x165c3ea8bd5950a))) (q (q (w 0x1ea453d4bd78b32 0x235c2914a7b9026 0xccc1c948d7821a 0x2f6e0d385a897b3) (w 0x2e425eec2ef0615 0x17743044bdf85de 0x2f8e1b5847e97c3 0x12025b3c33316cd)) (q (w 0x2e6c2ab4be5888a 0xe725cdc6210ab6 0x12e45e74be7885a 0xc5c5e8846c97d3) (w 0x66c0ea4bd18632 0x2fb611385d497d7 0x1eaa5f7c6830c65 0x66c14f4bf185b2))))))) (q (q (q (q (q (q (w 0xc6418b83c897e7 0xbbc11e83088793 0x2fde1e8860497eb 0x19e25fcc2ef1299) (w 0x8440c14bfb8a0e 0x2ffe38b86c897fb 0x11c2600c2a50509 0xc5c401878b01ee)) (q (w 0x192c4814c038632 0xce435681f9172e 0x1eb42ac855702e6 0x24545cb4c05902a) (w 0x30142e385c503f2 0x15e41b183670bb6 0x20543d6853f13ba 0x1eb60cd858d087e))) (q (q (w 0x1d4c2a6825716a1 0x202c5c2806700ea 0xc542c6819b0f5a 0x1eb654287d50636) (w 0x2b342de868b0c0d 0x1a2c5de49158c52 0x197c48a880b17ae 0x644365873f0baa)) (q (w 0x95c2e682270816 0x1d4c2b3856b0dfa 0x1eb44078b8500ea 0x201c3ff8a850faa) (w 0xe8c18b84890916 0x300c314831b0016 0xa940bb89088dfb 0xeb420e8b348ea7)))) (q (q (q (w 0xd9c59847ad8d0e 0x75a484c4850902 0xeaa48ac197049a 0x60a566c3cf0942) (w 0x155c1078b318086 0x15ac1138190966b 0x14fc3f54b518ace 0xa9c0748286972f)) (q (w 0x1ebc13b4bbd84ca 0x1d9e22287668f5f 0x22725cbc587172d 0x1a0c3e7489d89a2) (w 0x5240a6812097af 0x1a2447e47a58f4a 0x34407789f69807 0x1e82602c10d0216))) (q (q (w 0x5240a585a30d1e 0x1dc1538c04980f 0x13942374c058cbe 0x3945fb833e9813) (w 0x30143d08753049a 0x10c24c87b1180e 0x147425c846108ba 0x236c0748bbd0466)) (q (w 0xa9c13287c7028e 0x28543b240e589ca 0x1394604843701ca 0x3bc4e9897a81cb) (w 0x794072c4e501ca 0x2c9c16089fa97ef 0x6640cd81f90e36 0x9943e3814702de))))) (q (q (q (q (w 0x2a5603b8a9493f7 0x15aa602c5910f42 0x30143e08c07868e 0x23f424d87b50f62) (w 0x52c34482ed0c6a 0xfda24dc2a7029e 0x1f3c45d8b6909b6 0x28bc3da80e5068e)) (q (w 0x1ee44b987c7028e 0x264415382650936 0xfdc2c487c087ef 0xfde17685a10f62) (w 0xa9c1328bdd0535 0x2c9c4be48fd8592 0x66c38d88a112fb 0x5d447e8061032a))) (q (q (w 0x51c54a87a10ea6 0xa9c4c8895d050a 0x3945eb48fd84ca 0x168431b84930f6a) (w 0x1ee41fb88fd0f62 0x25ea072c2a70936 0x1a521fbc0e5157e 0x16843d8449b81a2)) (q (w 0x126e0df87a10936 0x1ee247ec17713f5 0x27ee205852d121e 0x2ce059812b015d) (w 0x16402e89fb129a 0x2dfc3a580df0e36 0x1e8424d86370c66 0x25bc141829f11fa)))) (q (q (q (w 0xbbc13283f7050a 0x51c3c189ef0f9e 0x25ec3e382a713d2 0x261c3b2405d81ca) (w 0xa0c177817d00ba 0x25ec153826507ee 0x2fdc3e7405d81ca 0x17434486830f72)) (q (w 0x23f43d0849b0c66 0xa144b78283053e 0xa9c4f4826507ee 0x301a02ec0e512f6) (w 0x1e8206fc14f0296 0x165c3d88a950b32 0x1b8421c835081cb 0x1f042b4856b0b9e))) (q (q (w 0xcac377858b0df6 0x1ef452b854d0b7e 0x5340a580e50c32 0x53c0a48009000a) (w 0xdbc31e87c50f52 0x126e07588c887ef 0x38c4f488a10509 0x1ea6152826501fe)) (q (w 0x1c6c3e2c101114d 0x1ed4313849b0f52 0x16343e08b2701be 0x2a5421b87a1054a) (w 0xfdc3d880e50c32 0x53c0a3814d0c7a 0x22ec14d40df84ca 0x51c1438973037e)))))) (q (q (q (q (q (w 0x39615282650f8e 0x1c6c0cc8949053d 0xa9407280d101c6 0x6fe06f87cf04ca) (w 0xd34377870d0ba9 0x16fc4f889eb0656 0x1ef452b87c10a9a 0x2a543d885970b16)) (q (w 0x53c0a480050296 0x2c744d8400583be 0x2b9c38d43f78916 0x10fc3d8848b07ee) (w 0x1e8400287b5152a 0x6fe06f8147037e 0x1e821fbc48b1641 0x37c3e780e5000a))) (q (q (w 0x6fc07583f70f6a 0x1454a87b0800b 0x6fc07580e50f42 0x255a002c0df0f9e) (w 0x5bc0bb81f9164e 0xa0a06fc7c7028e 0x39615282650576 0xa0c105896d03b1)) (q (w 0x31c06f80e503f2 0x34400287c7028e 0xa7c0cd886913d2 0x28a206fc2a504ca) (w 0x76407281f90416 0x37c38d8175006a 0xa7c4f488690332 0x1413287c7028e)))) (q (q (q (w 0xd40ea40df854a 0x252406f40e582ea 0x25f408140df81a2 0xa7414d80610336) (w 0xb24450830b05de 0x1d4c1528265028e 0x994142846501be 0x1f3c51c80df054a)) (q (w 0xa94132878313ea 0x1c6c0ba81d080c3 0x27a414d80ff045a 0xa943e28005032a) (w 0x126c38d41bf84ca 0x99415287c501fe 0x285a141c0610f6a 0x7e224dc2a501be))) (q (q (w 0x111c06782bf12e6 0xa0c434849b0e36 0x1843da87c5037e 0xa9413287c7028e) (w 0x136c237406181be 0x6fe0d089c881bf 0x18143de85bd0a95 0x1d2c2ed8431037e)) (q (w 0x2a5411e82470f62 0x1f040a78149146e 0xd4437f87388507 0x15ac2b483ef0baa) (w 0x240a5865f152a 0x1843d081df029e 0x123c34540098f82 0x2a9419987bc83bf))))) (q (q (q (q (w 0x10c430283970b7a 0x19c1a085cd0e96 0x15ac2b4823d048e 0x5240a58a370366) (w 0x2a543d882bf829e 0xa0c03087a1000a 0xa0e03087a1000a 0x126e2ab84b91221)) (q (w 0x13943dc833316d6 0x18f430c8661086e 0x5342e685d70f9e 0x11ba386c53f029e) (w 0x15343de471b9132 0x12541ce83250666 0x182a3c1c14f0292 0x18142eb87a98d16))) (q (q (w 0x6cc039874b0862 0x28dc11e81490296 0x2a543d882bf0f82 0x17400280610f42) (w 0x19c00284310f06 0x1cc3a58a950f62 0x1e840a4814b0366 0x248c345489980c2)) (q (w 0x51c21b87830c4e 0x136c2b987ce8f07 0x1e0c30c846d0c7a 0x1c3430485770682) (w 0x295c2e3853f03f2 0x16f415f87c10862 0x1f1c0a3814d1132 0xa0c0028265029e)))) (q (q (q (w 0x1ec40338a37047a 0x6cc039874b152a 0x1e840a4814b00ba 0x14fc55b414780c2) (w 0x1ec431e87cf0012 0x1ed403087a1152a 0x262de8a57028e 0x12e416f8a670ec9)) (q (w 0x16f400486570cb2 0x1843d08a950f62 0x77a004c1470f6a 0x53629f8af7156e) (w 0x17340a685690f81 0x52c218860b0c0a 0x1402e823d029e 0x10bc247839c80bb))) (q (q (w 0x7942a687b9064a 0x1ed4004805d0f7a 0x1cc3d8874b028e 0x28dc0d98067152a) (w 0x140a781490296 0x432002c0610f42 0x122c5ce400980e6 0x188446f405d887e)) (q (w 0x51e205852080c3 0x1c1a0a4c3cd06f1 0x1244510414b8dce 0x18f42728660829b) (w 0x65e0cb8b04829f 0x77e2bc840106d1 0x1182002c0050f49 0x12645d342838666)))))))) (q (q (q (q (q (q (q (w 0x10be2eb8570857f 0x11822b8c2a90c6d 0x34446345738c3a 0x10b424a85388dcf) (w 0xf9430788e68e0f 0x1a0c5a5470d9582 0x10be2c4842e8e97 0x27f23b2c4b90a45)) (q (w 0x10fc5d24783854e 0x1e962458b668f43 0x286a3d8c4950f95 0x10fc5d447b58d0e) (w 0x1ef62c689148f73 0x65a3e0c5ad1599 0x6459e41978b1a 0x1eb61dc87ac8f8f))) (q (q (w 0x1a6a3e5c48b15d1 0xedc28a469b83fa 0xf1454f45118a22 0x1f3e29e890c8a2b) (w 0x226600280d7149d 0x9e2450c02113c1 0x1ac0d948a782ce 0x1a1c5c448c7831e)) (q (w 0x23f615486329193 0x11c231ac2a70c69 0xd1c486c43b01e6 0x255e2d188fc922b) (w 0x141248a7b0db9 0x10c2a9833e8dbb 0x25ee1a3856692df 0x1254297497d8a7a)))) (q (q (q (w 0x12c0c849c9885a 0x42c05c8a7e93c3 0x11ba4f4c005021a 0x1c9c27e49fb81e6) (w 0xc941bc47278dca 0x3ac58f49fd88c6 0x286e1c1845c942f 0x5b251bca1708c2)) (q (w 0x139c41f4a3983fa 0x13943cf4a4f89da 0x1d1a527ca4f0f22 0x9946004747898a) (w 0x15c02d848494af 0x190c2778660952b 0x3dc278846e8c87 0x2a7e381835289e3))) (q (q (w 0x1427784f50d6d 0x2b363108460957f 0x4424a1c0051285 0x144e24111800a) (w 0x1f0e00287c2938b 0x204247fc00511fd 0x143464811800a 0x1a4600286908d1b)) (q (w 0x1a4a34ec0050d39 0x1434c4693800a 0x1b5600286d48d33 0x1b4236bc0050dad) (w 0x1434b46d1800a 0x1b3600286cc8d2f 0x20620f3c00503cd 0x1435a4819800a))))) (q (q (q (q (w 0x2ad60028ab48d6b 0x2a2235bc0050d6d 0x1450e4a89800a 0x3e002800e943b) (w 0x29fa1d3c005074d 0x145b14a7f800a 0x1600287ae95d3 0x1c823d7c40d0d6d)) (q (w 0x16742b84af781c2 0x2c7634c86d4960b 0x2a8434c86c90321 0x2ec09d4b1f8172) (w 0x91435b413b8172 0x58413a4b2194fa 0x66c2c38578967b 0x5843ed4b638a7e))) (q (q (w 0x46c0984b67906a 0x84c10486048237 0x1e434686a096d3 0x1b4436381908d43) (w 0x5c00e87429713 0xeaa5d2c8470042 0x3fc2404ba98d3a 0x58413c4bd7888e)) (q (w 0x18fc2df86b697ef 0x300632d865d0c82 0x15f44acc15312b1 0x1b8438f84c8980b) (w 0x24241b584848e3f 0x5fe0bf855e980f 0xbfa604c0f7020d 0x79c34986eb01ea)))) (q (q (q (w 0xa944a946eb8da2 0x138c26e87089817 0x303e11185d2981b 0xa7448bc195122d) (w 0x2012608c2a90542 0x1a0248bc2a1122e 0x3ac2304c139176 0x305e07b846e982b)) (q (w 0x62c2bf4c1989f2 0x16d42c28bba9837 0x16c1b44c1d8b72 0x308634b86ee983f) (w 0x6da611c5810af1 0x1942bb4c2582c2 0x309e2dc85b70af2 0xa1431380c70dd9))) (q (q (w 0x31e2dc85bb1452 0x30a638486ff06a5 0x2eee2dc85b51775 0x30ae5da843f17c5) (w 0x9942dc85bb1675 0x30b64aa87e49677 0x16dc2bc818b0336 0x7943fc4c2f8b72)) (q (w 0x2a7e34e8a9e9863 0x25fe151834112fd 0x16e450f4c338afe 0x2cc42ab4a1f8b6e) (w 0x16d40f78b318ab2 0xbe43cd4c358b72 0x30e621b8626986f 0x30e261dc8090f35)))))) (q (q (q (q (q (w 0x1e6a61cc5b90b76 0x1a1c4318c3d93ea 0x16dc2da84330c02 0x30fe0f981ef04b2) (w 0x20ec1ae8c2f1059 0x20ea617c23d187e 0x16e42bb4c3d987a 0x30be6178c3f8b6e)) (q (w 0xd74620c9551059 0x3116273879a9887 0x311e3fc82651871 0x218c624c8f90f35) (w 0x311a626c23d1897 0x307442781b102c2 0x1194622836908da 0x62c61383410772))) (q (q (w 0x30762db85b90af2 0x62c60e8c431075 0x30bc4238c3f0af2 0x1f9411e85b90b6e) (w 0x309e11e88f4983b 0x8f40f28c250ff1 0x141c6254c2f909e 0x31245884c3f847a)) (q (w 0x1dc6178847187e 0x20b42fe87e5047a 0x119460e85810b16 0x30fe495879a985f) (w 0x162c41687e500ee 0x307660e8c2f1076 0x3072617c4d30a69 0x227c2ac4c438b1a)))) (q (q (q (w 0x16d40fb81f3109e 0x310c50f41f78b72 0x8f4624489f983a 0x310e11e8924983b) (w 0xa6a623c1750dd9 0x2fd4624c2a504ca 0x20b25facc430ff2 0x113c4eb84510732)) (q (w 0x189c0e480ef1386 0x254c14f80c71872 0x16ec152826514ae 0x20ec44f88570b72) (w 0x7260168168818f 0x1fe45fa82c9018d 0x81c2a540c79886 0x311c0ea42038406))) (q (q (w 0x3fc15282650f8a 0x1fe41528265053e 0x2c3a063c0c71886 0x31c03381cb04ca) (w 0x2fea063cc430ff2 0x23fa4a9c5b70b76 0x1fe2587c25d04be 0x30944274bf59886)) (q (w 0xa9c3fc8c3500ee 0x10c441687e5047a 0x16d42db862f0c02 0x2fee0f981ef04b2) (w 0x21aa61ac2d904f5 0x1e6a621c4db186e 0xc1415141238246 0x312e16e86b6988f))))) (q (q (q (q (w 0x313e13282d90ff1 0xbbc628c0ef0545 0xc3c0858c4f18a7 0x1f9411e80770622) (w 0x1a1c3004c4f818e 0x31562da85b70866 0x213a4e3c347138d 0x29f45dd8b590a7a)) (q (w 0x148428e88750976 0x227c42b88150b56 0x1a0426d8c57905a 0x16dc2dd8c4f17f2) (w 0x218c62a8847014e 0x7bc0638259183a 0x2fe433d40c783e6 0x1b42627c5b70b76))) (q (q (w 0x31a62ac1690d7e 0xbbc33d40c78bfa 0x313a62cc5b70b76 0x1dc0db40c7818e) (w 0x31e0638c4c98b7 0x31360d2806516e5 0x1fe462ec2650c4d 0x16ec21f831105b2)) (q (w 0x271a62fc23d0b72 0x215c063818b188a 0x1a1c33c49c7913e 0x15ac309846d09b6) (w 0x31c0c585b70b76 0x211c44f8857068e 0x20b462f883b138e 0x15ac3068122938f)))) (q (q (q (w 0x218c063818b068e 0x227c42b882d138e 0xdac621847e8247 0x313421f83b90332) (w 0x7cc44f80c70912 0x48c41d89c710c6 0x310e34586008247 0x16dc0e28257086a)) (q (w 0x31c2da83b90766 0x30b44e381230c52 0x31c0c5823d105a 0x7162458c4c8247) (w 0x2fe433d85fd18ad 0x271e2db85bb188a 0x211a616c687189d 0x30744318c2d138e))) (q (q (w 0x7bc12c80a706de 0x31c09181c51076 0x1cfa091c1f3113e 0x302c3fc41c58dae) (w 0x8f418882c905b2 0x31c09181b98372 0x7be032836a8247 0xc420dcc1b9018d)) (q (w 0x2684620425984e6 0x31c2fe818b047a 0x6e43f2812310be 0x17f41538bf48bfb) (w 0x18c22fec12310be 0x217c0dc863317f6 0x31322fec5fd0246 0x27cc41d49c7891a))))))) (q (q (q (q (q (q (w 0x16544e6884f138e 0x6e40c588570bfa 0x217c44f80c703e6 0x16dc30180c78246) (w 0x18f432c41238b6a 0x48e34181228373 0x1b220f9c2d91875 0x51a2fecb510d32)) (q (w 0x211c41d860509ca 0x16d42db8497119a 0x48c31b8863018e 0x12ec4e24147854e) (w 0x227e0f987f890bf 0x48e0918863028e 0x51e41680e913f9 0x271e09185a30fc9))) (q (q (w 0x16dc2dd850f0cf1 0x143e28b83bd0772 0x102c28788b710c5 0x31c2da85b70c0e) (w 0x44c423450f9076 0x1532287ca2f0a1e 0x1a4c4fec1630652 0x147425d8bf58e12)) (q (w 0x42c43a80f901e6 0x173c40a85ab00ee 0x1a0c43184e5029e 0x14f42878689108e) (w 0x1654427858910ae 0x271e09189c7139a 0xef41dc85131855 0x1624344862b0b42)))) (q (q (q (w 0x20ec28786830246 0x2c9458843bd938e 0x31c2da86070816 0x48c2db83bd0c5a) (w 0x254c61f883a8a1f 0x273403b850f108e 0x18b443185a30fca 0x227a287c123077a)) (q (w 0x181c20588b703ca 0x16d41de862d0b6e 0x168c3f28595018e 0x1fe2287c50f0246) (w 0x1d7412382a7124a 0x1f9428788470866 0x16d42db85a30c0e 0x48c1de862d018e))) (q (q (w 0xef602f836a8247 0x254c1be83471075 0xecc3ae843500ea 0xece416840b0772) (w 0x13941dcc4851075 0x42c29080ef09b6 0x10c43f2875d00e6 0x180c2d2838b071e)) (q (w 0x16d42db86070816 0x13945a3438b818e 0x10d60c589ea871f 0x97c08480bf0c31) (w 0xdfc194869301aa 0x15342a08548817f 0x18ae12e82748a1f 0x227e27485cf0cc1))))) (q (q (q (q (w 0x16ec16c89630615 0x28441d48b78b6e 0x12740a340a18246 0x150c0508465068e) (w 0x13143be836f03ee 0x136c25c88b70ff2 0x148c28b868b0a42 0xbc1d340a18246)) (q (w 0x4341bf834b028f 0x1f9403b83890216 0x136c26288b70142 0x181420585210a46) (w 0x31c40a85b50b6e 0x28609185170d16 0x136c36d89450491 0x300425d88b70dca))) (q (q (w 0x14f434d8b371552 0x16ac0d38599109e 0xc44185821f102a 0xbc43cd41f785b2) (w 0x197c40a85ab0dd6 0x1a7437c832c916f 0x43405c88b692a7 0x1dc12189a50216)) (q (w 0xc2c10f81f70fca 0x1fe20fbc2d90622 0x30e443348b79676 0x22dc41d8265188a) (w 0x1a2c05081f70ff2 0x287a050c1230a2e 0xd041c441f78b1a 0x16dc30285770816)))) (q (q (q (w 0x258e06385b90b6a 0x9d4121825d0dd5 0x584188830b043a 0x16ac16c89a51336) (w 0x43408580b9102a 0x30fc0f246eb80ee 0x213c37589c78ff2 0x1f9403b89630b02)) (q (w 0x197c050885703ee 0x28609185170d16 0xdf41a083470771 0xee650f885683ef) (w 0x1d408580ef03ee 0x14a429684330eba 0x16d42db86050816 0x2ae405f41f7818e))) (q (q (w 0x1b6c12480750216 0xc4453886d10d9a 0x14f440a85ab120a 0x18f416c86590b82) (w 0x14a634d8b1c817f 0xdf4038806d0bf9 0x20ec296c347122a 0x14f40d38815116e)) (q (w 0x10645ff8b508dd7 0x2cdc03a806d06ea 0x2c7a4b1c53d16b2 0x25f41bd85d10652) (w 0x22dc41d834713e6 0x20544b1810b021a 0x11b245bc84f0a7a 0x258e1a3843909de)))))) (q (q (q (q (q (w 0x213c0f988b70dd5 0x7dc2c6859910ae 0x211c3438863034e 0xb405c8b1c83e7) (w 0x43416e805305ee 0xc3c0db89050216 0x1d74123831112aa 0x16ac20584330712)) (q (w 0x1cb20fbc077102a 0x170c53888b78d2e 0x196418883cf0402 0x241431e85ab110a) (w 0x28142b2837a939b 0x6dc47f8307005e 0x1fe453b81590366 0x273416482d905ba))) (q (q (w 0x42c08680b901a2 0x1dc40a85ab120a 0x15842d485430fca 0x7dc302812306de) (w 0x31c42388630fca 0x28724e6c5b50b6e 0x2694188804f0d32 0x20542d582d91336)) (q (w 0x1dc086810b0172 0xb7c50e8310943f 0xca4592c00f0d32 0x16ac1c4837f00a2) (w 0x2d1e05c8077102a 0x1c040c58a1d12a9 0x16dc23283550afe 0xd0442b85b90b56)))) (q (q (q (w 0x57412181b686ab 0x250c235883a82bb 0x16ac02883e506aa 0x20ec07c8b2486ab) (w 0x24dc1928329132e 0x34450f8b4706aa 0x2414085810d0172 0x57431e88150b56)) (q (w 0x181442b8581109e 0x16d42db80c703ee 0x1c4420c435580ee 0x1f944e683548833) (w 0x211c343886303e6 0x2f7c3fc40a18142 0x16dc2dd8a670d02 0x2ae42358b5083e7))) (q (q (w 0x3542a043558a7a 0xcac34e854d0a92 0x42c083802700d2 0x1bcc0f9883b06aa) (w 0xeac38486c10d92 0x213c29e8aa90e0a 0x131426d877d1776 0x148425c84bb0982)) (q (w 0x20b440a85ab0a46 0x211c345875d0772 0x1814205842d0862 0x16d42db81a70b4a) (w 0xd564168123018e 0x20ec1dccb4f0f35 0x131426d877d03e6 0x20b429185210972))))) (w 0x2ae44f487ce83e7 0x150642789c70216 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,2150098844208105591415719610859524),(4,2751627281),(7,19949194611137382822494212),(11,1053962173398220933),(14,1053962173398220935),(16,1053962173398220947),(17,702641815212294172),(25,515044718053547161499015979150),(46,125908511432852),(48,1044961021792952484),(65,62871559003799854209179781),(72,572024229194063903),(80,17248903241),(85,1121523314164293729),(89,62870636581021727692275848),(95,581870205659385680410781851688),(99,1925297),(111,122601385639958),(114,70124486754712069675851909),(136,2150128559605231334346751075393563),(137,140754200305848),(139,9224371956933029240979),(141,544759510679549845812714553484),(144,3557179428),(145,2040043),(151,69825498431519),(157,423372451913834515),(163,20856405592772658254225414),(164,490936345016475718),(165,262470492332655769768214151186),(166,1148554809278390456),(167,69826371133527),(174,55528357437448),(180,10773132750418941878276),(181,10773348923201055662084),(182,10773348927599370608644),(191,8707908163811694452869),(193,810742502202318980),(194,1026915284316102788),(195,1026919682362613892),(196,1026919682631049348),(200,1324083581899038726),(201,1324114368627269638),(203,127006881996969),(210,1035923583082487942),(220,8523710524),(223,1071984270167023791),(224,122060287959190),(226,1652879341253935148),(228,10773132750418941878293),(239,574474002033391393989526339718),(242,1026920227353051177),(243,1806001728584532012),(247,1035941177416278183),(249,1148547104105955400),(251,8670983139467136147497),(257,55531914371117),(272,423365306162077718),(281,131403989008559),(300,29140279664661),(305,8523317307),(321,1031445275041407124),(332,1148544913472413897),(345,269902968788186869195566759980),(351,17114800329),(353,124258908332187),(354,8523595807),(361,6174498845),(372,12685050012),(374,140754200363189),(393,80273342496835),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(405,1459208065542299652),(406,1459221259950268420),(415,1026932878649892996),(418,463914747386470468),(424,12027664488512367419398),(425,12027736546106405347334),(426,141303016136776),(436,963883583378350214),(437,1035941177416278150),(438,1035945575865442438),(452,43985364631593),(453,1153050710713032801),(455,6788973832909150150729),(467,19949194611138482535448580),(469,15053020595190753755202),(471,923326993851793540),(473,77380661353274683872641127),(474,932334193106534532),(476,129199126536272),(477,986377388634980484),(478,1035941177416278159),(479,119860593524899),(484,53332152967199),(490,1153052362061488304),(492,118761350340756),(504,38387453479846891496267846),(506,7933005284632488460420),(507,118210990350469),(521,53332488593425),(524,262472305868950137102397882384),(535,140204444541154),(538,91816603738213),(542,53331213451281),(570,68916557090809215412502669),(589,8560320698775546396794),(596,2555846082063747991168796903096350),(599,120411020026004),(601,1153061707239252158),(602,75868175800576053846638739),(632,50033618206751),(639,120960708673605),(647,88255311515560969450618884),(648,139653010940118),(650,6778658893),(660,2150185501824428778409541666652164),(662,31133455808772301266632744),(672,581900731036312933199843237896),(695,1076488417469587590),(696,136904768684201),(697,138003474841748),(737,1639370194458083372),(741,130307430383788),(745,1648378493358686254),(746,1648386740299874350),(755,1144045712428351662),(765,3154370577),(766,255045269358210324930184134660),(789,32989308690468),(794,140754200232117),(796,140754200109240),(801,69826371084375),(806,139654822838458),(807,4021845122763840700453),(820,1148544913740734662),(822,141304090280127),(823,1148555359436914878),(838,1751936540138848260),(839,40134926188580),(840,1769950938648330244),(841,1787965337157812228),(842,4899282964),(843,1751958533056086060),(844,1823994134176776196),(845,6778396717),(846,1842008532686258180),(847,7748447747163028619411),(848,178283314408939000453610389508),(849,3252489),(850,3318031),(851,3350799),(853,3252501),(854,108312969494662),(855,3318037),(856,3350805),(857,3252503),(858,25994340227052891329839108),(859,262470492037476332793191841836),(860,3318043),(862,3219749),(863,3252517),(865,3350821),(867,3252519),(869,3350823),(870,1769972931565568044),(871,1787960941393371154),(872,1783483730447679532),(873,1801471740275482642),(874,1819512527466643500),(875,1842030525603495980),(878,1176501089039917271056484411686916),(879,140203236540585),(880,14352044320389790793794),(881,1819486138784964626),(882,14499618272979467206722),(883,120960775135253),(885,71030627365782670168105012),(886,129202415255684),(888,1787985130246430726),(889,3252549),(890,56631627333679),(891,3318085),(893,3187015),(894,14563614787),(895,3252551),(896,3318087),(898,14942340130748496445506),(899,1153045214430568608),(900,14610298737421724516418),(901,55528558764037),(902,572010484829134927),(903,483359),(905,981902380337037398),(907,3318097),(908,3318109),(909,572017632124526614),(910,80273342496875),(911,262472305979671133941301526556),(912,756685010740740136),(914,1026900988382969956),(915,2555846082366163931527589801771038),(916,900800198816596040),(922,1143994578694602878),(925,963850593599782998),(928,1035908187637710950),(929,1008886589873487968),(930,810728206269186100),(931,702640713217318928),(933,140204444541112),(934,657604719426961424),(937,125906229469332),(938,486444288650321940),(939,109960826789897),(946,14831853648),(947,1148538315999994054),(951,486444289657053225),(956,122608969900183),(961,136901949825159),(966,80273342496798),(976,136904097587350),(978,125908847091913),(980,76775940193566582973792432),(981,454900949786730537),(982,1148545463630962895),(983,17614238560735380151456110419145769004),(984,125909182521480),(986,1148541614803321039),(988,1148554808607236246),(990,1040432680737775752),(991,7674638256168252850309),(992,15053034108739421585474),(993,2150098844208105591415721020260358),(994,968375086901174407),(995,8486475169636828758163),(997,9408956488510449180792),(998,1116972980930379896),(999,463926291520200745),(1003,1117012568181407864),(1013,1044962122311188649),(1024,9408969982265559056532),(1026,77077654905419305472770198),(1028,8523317279),(1030,69822545387549),(1032,2048766033420227578026672261546020),(1035,8486403092793753395252),(1036,119989355976491107170304004),(1038,972890232944042131),(1040,122407650373614628820762655),(1071,2576140873485902440565880637571116),(1075,463922444504809545),(1076,104465954152598),(1077,8523595838),(1078,69825297276990),(1079,436896997308620822),(1080,9408812373322977894598),(1081,463922444504735766),(1082,6510329933),(1083,4026867729),(1084,1071984270166614182),(1085,1153061708313116883),(1086,4899127313),(1087,51682885394454),(1088,120960373522453),(1089,138003475005588),(1090,8523579452),(1091,1013428127551529110),(1092,972892981723037829),(1093,972892981723308165),(1094,53332152991775),(1095,60480052568134),(1096,1121515616307052596),(1097,977380083239551028),(1098,7047484998006233858196),(1099,127008023060630),(1100,1823994134915096582),(1101,6936804533563641110676),(1102,1013428677508702409),(1103,572024229798355023),(1104,8634058124478226407589),(1105,990910679036272788),(1106,1148549309102653602),(1107,454892702778163205),(1108,103366442524819),(1109,90713736257556),(1110,120960776331412),(1111,55529901023268),(1112,140754200363233),(1113,16711753912),(1114,68010194826033417657032852),(1115,1643872141999194156),(1116,1071984270166769833),(1117,1148546560659128482),(1118,69825498669118),(1119,69521019982594984262156422),(1120,1144045712428294318),(1121,9445804950007913750725),(1122,118761685811348),(1123,56627600588807),(1124,9408852909568585629841),(1125,454896551270359060),(1126,136904768676024),(1127,1017935026519163058),(1128,454903698095939622),(1129,972890232944042132),(1130,8188166197),(1131,70125667436419618410561556),(1132,14362632343),(1133,70728949664524332602507421),(1134,8523579445),(1135,1044961022799585444),(1136,1017933926403367090),(1137,1044953874564718728),(1138,6174507059),(1139,572010484829143110),(1140,1148554809681100897),(1141,69825498677335),(1142,66497856748212035271245852),(1143,13540387581146570522690),(1144,274854729019115366590001463342),(1145,4899127303),(1146,393245),(1147,140204444549336),(1148,8523218975),(1149,495452589698629654),(1150,140754200363177),(1151,2150190453584585897409895756611588),(1152,115461875015701),(1153,16779067539),(1154,1040443),(1155,67627213692964),(1156,69823657410009289765077124),(1157,9408902454111483855017),(1158,5839044627),(1159,69825498578975),(1160,15905800284),(1161,137454121795771),(1162,56630687899667),(1163,631420149206582900915682164886),(1164,8523710556),(1165,140204444549335),(1166,3557179421),(1167,1153052362061512877),(1168,77380034159485224383807692),(1169,1148555905367113890),(1170,434224),(1171,139646433157128),(1172,1237000),(1173,5838725128),(1174,47833655091231),(1175,810695766581870633),(1176,810740297742491700),(1177,1143983580423725097),(1178,14026547292),(1179,40136872591401),(1180,1144051206965936180),(1181,810717758425391156),(1182,810717758425366580),(1183,2751643665),(1184,1017933926738911410),(1185,38387896255756103330676780),(1186,53332622778385),(1187,1071984266475053137),(1188,1237012),(1189,67076383940677),(1190,1450046),(1191,68010047252095123510665352),(1192,17047216301),(1193,30225949706249592599789572),(1194,40135395975206),(1195,17181909161),(1196,8634116660276118233255),(1197,1031427681110368429),(1198,136901345706132),(1199,16845209692),(1200,1121523316177813639),(1201,572013783632502857),(1202,59380406452284),(1203,8633927506343123763357),(1204,14362534021),(1205,105016045437084),(1206,1122324),(1207,1049450876786745509),(1208,900812295524917382),(1209,828761849185280148),(1210,53332622827593),(1211,136901815607460),(1212,92368641007625),(1213,495452590436966473),(1214,495452590638293065),(1215,7342659923133277651031),(1216,810701265079681076),(1217,810701265616691252),(1218,14966071388),(1219,507933),(1220,8188076061),(1221,1143983581094928454),(1222,98964569751600),(1223,1220630),(1224,1237141),(1225,8302007728900404797638),(1226,1548336),(1227,123709488136340),(1228,4899110917),(1229,454892702174330888),(1230,1122326),(1231,756658069551235112),(1232,136904768561336),(1233,1044961022799282309),(1234,3556835333),(1235,15905800245),(1236,15905841205),(1237,1148548761762357311),(1238,50581561843732),(1239,98410317651988),(1240,118761685827731),(1241,4899282966),(1242,3556950035),(1243,109957001838615),(1244,1031445275443626117),(1245,3557007368),(1246,1117010915222388856),(1247,1837529677708247086),(1248,17614096554156082120596519043035627536),(1249,109413756452999),(1250,314470321470415540720478142508),(1252,1153045214564942025),(1253,77379554481080115515695264),(1255,9445746397715736682656),(1256,9445746394417134690464),(1257,12818833502),(1258,123709958054038),(1259,463918595878494230),(1260,1044962122310688903),(1261,1153061708313157822),(1262,127008962560166),(1263,1040432680938946695),(1264,1324083581899038729),(1265,5192928283519737489893227177984134),(1266,103915594285212),(1267,8449437547608159715461),(1268,342313158729334790),(1269,60480052568102),(1270,9408852906269715611798),(1271,77077654905420954740211862),(1272,56631627399206),(1273,463926292795432998),(1274,8523538463),(1275,1144015472569794708),(1276,8523409190730717003911),(1277,51682885648403),(1278,454917443333464069),(1279,1044961022799618249),(1280,1153061708312854707),(1281,1071984270167023814),(1282,8523726910),(1283,2751701009),(1284,9445881505702812680354),(1285,126454307012669),(1286,109961632350269),(1287,1130533264211607716),(1288,69824827342879),(1289,125355601207437),(1290,6510329885),(1291,896315842521899142),(1292,12080873533),(1293,8117513258868225384596),(1294,1819512527466668073),(1296,1148554809278398648),(1297,140203236565161),(1298,14831853662),(1299,990910127669485637),(1300,846777897163571333),(1301,1747438441694011396),(1302,59380406648868),(1303,140754200223928),(1304,8412688190593211465860),(1305,1946222597),(1306,53332488708127),(1307,66498668616648501276983430),(1308,10773348927599706152964),(1309,77078171589914098054824056),(1310,1035950524204638342),(1311,1116962534630105180),(1312,127008492937417),(1313,1026932878649893029),(1314,99515802632259),(1315,65289669037080275546341511),(1316,990910679371653277),(1317,9408812373322977894601),(1318,990910679371653253),(1319,139652338819167),(1320,1144034165945630846),(1321,8560194582591139094664),(1322,9371972879435973804068),(1323,103366241099924),(1324,368657),(1325,9371914346387263750270),(1326,876604),(1327,120960776290325),(1328,564567156582745544208336289949),(1329,876636),(1330,579421832775745762476176982148),(1331,990910129011859613),(1332,53331683303455),(1333,11953832472922519052297),(1334,1148545463832068262),(1335,6174507067),(1336,69827176046639),(1337,69825296998447),(1338,1220616),(1339,103366241058964),(1340,990910128676315293),(1341,20251647521559262446026768),(1342,262470492148165809933201719312),(1343,2804229396311583113222),(1344,122060220735638),(1345,4630847493),(1346,4899495977),(1347,7181475876),(1348,32038858743756181790359570),(1349,972895727079120967),(1350,56629546868774),(1351,53331616145476),(1352,1148545463832297638),(1353,1765480330611507246),(1354,999917878961578119),(1355,753709),(1356,122601385640006),(1357,753723),(1358,127558852821167),(1359,252563344724350999821138575364),(1360,56631425687559),(1361,56631627227183),(1362,59380540940324),(1363,463924644064911433),(1364,56631426293839),(1365,454917441185816581),(1366,9445881511203122577584),(1367,59380540940356),(1368,55531578957860),(1369,8523702366),(1370,2576128491365168170659189658861612),(1371,1148544913740849353),(1372,56631627014151),(1373,120960709066900),(1374,122408425186410819356295234),(1375,2576128491667288936085707345477676),(1376,69827176439887),(1377,184668476852469765),(1378,972895730300346391),(1379,4021845115616411033608),(1380,436892599463755784),(1381,1148544913740734630),(1382,124809335308436),(1383,1148548761762906235),(1384,1783486482179801134),(1385,3221610527),(1386,7181475908),(1387,8265123248501995831444),(1388,1148544913740710054),(1389,110621361538171436483854374),(1390,8523218991),(1391,14757962747159198941214),(1392,74961592143371466978656376),(1393,43985364615209),(1394,1148548762098712766),(1395,972895731106521223),(1396,2150168177918503742550628840783876),(1397,122060220711062),(1398,91811972677640),(1399,69826371108895),(1400,454903699236519941),(1401,56631627382820),(1402,131400163344478),(1403,6198813155830516449320),(1404,136904701567160),(1405,53332488675359),(1406,69825498677279),(1407,579424855201029311635171901588),(1408,140204444418232),(1409,9187505472788638302376),(1410,136904567357609),(1411,25841275027464),(1412,807170154800736996879535226886),(1413,136903963369620),(1414,8523620381),(1415,2150190453584401461496005454520324),(1416,140753260757118),(1417,103366442524835),(1418,999917328870326343),(1419,999917328869679127),(1420,70126220933327874010955926),(1421,99515802632220),(1422,262463237744553761983627837444),(1423,2089330845372795292462036887445508),(1424,17614096561584327188257083268694155310),(1425,7248511067),(1427,15436906723),(1428,8560262142083443769477),(1429,972892981387763859),(1430,65289669010057028514799751),(1431,999917878962102407),(1432,71335183677961894102401192),(1433,8523726942),(1434,584377824689863841435209760933),(1435,55531914502217),(1436,69521204589670402100478086),(1437,15772344501),(1438,454896551270432809),(1439,15905554492),(1440,393261),(1441,68915560935102388437680260),(1442,120960977502356),(1444,1044961022799421613),(1445,140754200355000),(1446,9187550532977523703905),(1447,53332153073695),(1448,10847149439983603220486),(1449,1062977070912282788),(1450,12027664488512367419431),(1451,2990405),(1452,56631426162767),(1453,140204444524728),(1454,1121526065091354820),(1455,118761685827734),(1456,1121527164602982497),(1457,130857387729065),(1458,120960776290373),(1459,8412679160296561352741),(1460,1071984268623061157),(1461,1031448024491638985),(1462,123709823836308),(1463,9445795942809799827632),(1464,1031425481885720733),(1465,118761685827719),(1466,6510305367),(1467,9445746397715736633504),(1468,1126026915805282482),(1469,8523374642),(1470,120960776290437),(1471,4161085457),(1472,1121527714492768390),(1473,3557007382),(1474,4899495944),(1475,990910678767476869),(1476,32038674249289998237229062),(1477,8781695141208057831625),(1478,1153061709118496990),(1479,69825498636355),(1480,507957),(1481,5839020054),(1482,1153061707440578750),(1483,127008962560169),(1484,55529833930793),(1485,70126147096801536703266948),(1486,1031443076018151572),(1487,1062977070777835684),(1488,77379554490087314904318097),(1489,972895731106570390),(1490,1008926177124515936),(1491,140204444418249),(1492,262470492037476332790507159556),(1493,131398552535110),(1494,140754200355032),(1495,1153058409308528856),(1496,999917878962176135),(1497,8191327264457945694343),(1498,136904097587335),(1499,8560050449808729710601),(1500,136904768757975),(1502,136901345706141),(1503,14314894102872073764880),(1504,8560262141533687939208),(1505,1130525566757953671),(1506,1031445275444060308),(1507,77380661308244735987212496),(1508,120960775782547),(1509,1031443075413737619),(1510,999919528296767623),(1511,7248511029),(1512,6510272579),(1513,7563957791726800871560),(1514,13422321705),(1515,122060287959187),(1516,8560320693277115883718),(1517,9150634525732254580777),(1518,1564732),(1519,1564725),(1520,9445881511201579065520),(1521,569519521424225367597751271558),(1522,999919528296767638),(1523,8560302678878136598664),(1524,14831943733),(1525,8560329682881567031432),(1526,1648386740299874343),(1527,140204444549304),(1528,55529901039657),(1529,1040432680939102358),(1530,144296507065823687013159030495050421387270),(1531,454892702778335252),(1532,1564849),(1534,810740302977540228),(1537,136904298913976),(1538,589330189420618157237992784041),(1539,4503229787095005882048728666259588),(1540,5838725140),(1541,103366241099940),(1542,119687567288493311217205314),(1543,1648378493358686257),(1544,75264266203015660738723990),(1545,77078245444454833737531554),(1546,990907379897245829),(1547,51682885648415),(1548,69824827506719),(1549,1071983720075411495),(1551,963883583378350217),(1552,1463728156904374316),(1553,1071983720276967590),(1554,454892702644117512),(1555,1450013),(1556,2150187984958800258232302042628102),(1559,9445746397715199426717),(1560,8670996588690615468073),(1561,589329282504707858800415850583),(1562,3557064724),(1563,15771623487),(1566,15772336255),(1569,76775940202575981788790992),(1571,9371783756843356307606),(1572,104465752727718),(1573,262470492037476332793393266734),(1576,104465551376407),(1577,97867675459607),(1578,262460819671553603842240454660),(1580,140754603040831),(1581,40135395975204),(1582,137454121795765)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2733141,get4 s2733141 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2733141 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x196c26e82d91861 0x29f431f84bb0a3a 0x1454554854100e6 0x18142cb884f0a7a) (w 0x16ac2db81f30816 0x20b406388150b6a 0x20ec20583b88a83 0x215c2c58ab70c0a)) (q (w 0x16dc28b868b0a82 0x48c06385b90b6a 0x48e1aa87e5105a 0x1a6447f8a1d0369) (w 0x2e455588150b56 0x42c086815d1572 0x20c37643b98a7a 0x1df45eb8b2f0282))) (q (q (w 0x30dc435898709b6 0x1cc3ae80c7091e 0x215c3f289050772 0xd3c4f84083987a) (w 0x20c42343b9831e 0x218c2cb858b109e 0x211c21686870c0a 0x28441683550246)) (q (w 0x20e06385b50b6e 0x211c0f9838b10c5 0x181c205882d085a 0x28606385b50b6e) (w 0x218c1238c59061d 0x181c21981f70eba 0x28406385b50b6e 0x13041f687088247)))) (q (q (q (w 0x211c29185210976 0x2e401786930246 0xdfc085810d00a2 0x16ac050838900ee) (w 0x16dc303840b102a 0x1baa050c0c70b6a 0x10cc1d98863017e 0x215c2d2882d0816)) (q (w 0x1f942cc884f0b1a 0x31c30186070142 0x20ea091c5b50b6e 0x2fc27287f91676) (w 0x148426d8b110a42 0x215c4278123108e 0x16942c68599105a 0x181c20580a10fca))) (q (q (w 0x16d42db80830c06 0xf2c2914083818e 0x1b6a050c41106fe 0x924038806d0d22) (w 0x31e0c5829a817f 0x48e31f84a10cad 0x7ce07980f90d39 0x7de32082d10cb1)) (q (w 0xd5617b82f30da9 0x15a21c5c0e71371 0xfa435b43b38c1a 0x104e26084128a83) (w 0x15fe11282290ad1 0x16ae2fd840f0d6d 0x4222dac40b0729 0x6d22dbc06b01f2))))) (q (q (q (q (w 0x16e61a9804d00a6 0x7cc34e834f08e1 0x17ee36986188b77 0x27ac4f883ef0ba9) (w 0x1b4e15b830a8c07 0x2cca252c4a50c31 0xadc30c46eb87de 0x11c41f685b88ddb)) (q (w 0x1c46035810a8b73 0x1c44349475d81f2 0x1df607b87868e23 0x1f9c3cdc9f50f0d) (w 0x1fe62e086588fcb 0x64a40ac92b0f0d 0x20b60d981b7043a 0x1ac23880530365))) (q (q (w 0x190432c405381f2 0x6cc51c81b49077 0x1a74026810a908f 0x16b42d988d4909f) (w 0x218e16b827a90af 0x30243c449b982c2 0x273607b8788938f 0x1b8a4f5c92b0f11)) (q (w 0x59413d46e38d32 0xb743fc4a1f85aa 0x28e621683928ff3 0xb3c41d4aab8b16) (w 0x2c4637886d0956f 0x2b0a592c1a30af5 0xb40db4ac3804e 0x99414f4b2f804e)))) (q (q (q (w 0x16cc2d886189677 0x2eee2c58a6c968f 0x9ea5fdc6c51059 0x2425ffc15b05aa) (w 0x8040db40918c8a 0x191415886649803 0x16042eb8a028563 0x18ae168862a8c8b)) (q (w 0x307617882f50da1 0x30ae12182db0621 0xd1c1d586cb0325 0x293c4254c2d8686) (w 0xee01d8bfc9863 0x2ff60aa81530535 0x15b261bc5d70cf5 0xf342e14c39831a))) (q (q (w 0x14fc2eb8c229877 0x215442688611847 0x30fe2c08556987b 0x31063fe8c230fe9) (w 0x30fa622c18b1845 0x20c0fc4c3f8a7e 0x259e041896683f3 0x22ea490c0831241)) (q (w 0x20c4f748bb8106 0x2016041880493df 0x7200bc083002d 0x20c010401d8106) (w 0x2bfe0418afe8043 0x299246dc08311b5 0x20c4504a658106 0x30460418c109143)))))) (q (q (q (q (q (w 0x3012609c0831825 0x20c4ac4c058106 0x20e041891692b3 0xc4248bc0170e89) (w 0x8945024c4d8486 0x2a241854c4f844e 0x8400e874098af 0x16345364c59802e)) (q (w 0x8400e891698bf 0x31862e38558922f 0xa1a631c59902e6 0x157a632c15502a2) (w 0xe8427e4c678b8e 0x8439044fd873e 0x2a845a84c69802e 0x31b6308827498d7))) (q (q (w 0xc4227bc4f70f11 0xb5436a4c6f83fa 0xb7c3b44c718596 0x31d6636865a98e7) (w 0x7400b80210f19 0x31e62d28b6e98ef 0xc2a11ac2350d01 0x30243c94c7b859e)) (q (w 0x22ec4b3889a98fb 0x260c3f8489b8606 0x31fe034810a9307 0x3206126825303f1) (w 0x2e0a641c5a503a6 0x5dc6054b8381ee 0x321629e8b509817 0x16d2643cb9710b5)))) (q (q (q (w 0x16d6086852100ce 0x20a644c6c51909 0x7401140839176 0x2102645c0170042) (w 0xc32646c7f10ea6 0x8f40e7430d9546 0x31a600e8c68991f 0x2fca648c0f70f3d)) (q (w 0x188c3f54c9384ca 0x325e2c98c9597e6 0x174a64ccc8103ad 0x27d43c445d38452) (w 0xe341358c989937 0x16940cd8c9717e6 0x198c6078308992f 0x326620e8534981f))) (q (q (w 0x325264eca710611 0x1b1c3844c958b1a 0xf161e28378993f 0x22ea0efc1df0af5) (w 0x328614d81cf0416 0x18da651c4e70f39 0x13e43ce4ca58b46 0x4461a68110994f)) (q (w 0x75a4abc68912ad 0x94c64b8ca9983e 0x18dc11b840103f2 0xa842c888790fd6) (w 0x325e14f826b0c46 0x18ca655c1fb0d6d 0x176c2bc4cad8b22 0x32c616f8780995f))))) (q (q (q (q (w 0x7e2659c2f710d5 0xa14145826702de 0x24aa65bc967196b 0x23dc3fe4cb980ea) (w 0x1714198855e9977 0x140c28487d6997b 0x3306033892a997f 0x32a2138c2710a99)) (q (w 0x9ac43c84011902 0x2fce0cd8bf3192a 0x325a640c2f71939 0x27d43c74c958336) (w 0x32764fa8792992f 0x270c18f4ca99096 0x3316025856a9987 0x307245bc8b70b85))) (q (q (w 0x109c29c4cc78d26 0x332e212860a9993 0x32b22cec59d11f9 0x54c0e848fd8552) (w 0xe340eb4cad82a2 0x2ea21c6c19b0fd6 0x7e2666c34f069a 0x9ea125c2510496)) (q (w 0x10541be4ccf8052 0x32561548c9499a3 0x2d32182c26b0609 0xfe429a4af595ea) (w 0x5842a54cd387fe 0x335e2ec857c99ab 0xcde19b81810ab5 0x61a2f1c5e30af1)))) (q (q (q (w 0x743944cd9807e 0x335a66dc021002e 0x25642f14cd786b2 0x20243ce45e383f2) (w 0x12da66ec86512b3 0x17645c54cdf8232 0x338612f82789717 0x82659882090ab1)) (q (w 0x2d4a671c2af1439 0x18ec57a4b538b02 0x139c3c34af58c36 0x339e604879e99cb) (w 0xd52674c40f0a41 0x20243c74ceb8e0a 0xbd43788c1c99db 0x33be0ad82748de3))) (q (q (w 0x32f2649c2a51925 0x162c66b4cbd8b2e 0x2e2e2c58b8a99af 0x2a7a278c43909e1) (w 0x319465b4a9f862e 0x32d65898cb4996f 0x226a614c3171851 0x164c1c6489b854a)) (q (w 0x333618b8ccc871b 0x30b25f9c58d17e5 0x2acc4a14c2d8692 0x30b618b8c2c9287) (w 0xe5a678c9c312c1 0x1d40864cf386b6 0x33de30f82a299eb 0xa724cec99d072d))))))) (q (q (q (q (q (q (w 0x2cd45a94cf98c46 0xbbc3334b358a7e 0x15f431185cd0546 0x11bc1a080ef0af6) (w 0x1f425a9c4e511ce 0x2a460a981571522 0x176c3de8c1f1809 0x5c1914c0583e2)) (q (w 0x178a60fc01d0042 0x18c267dc62304d6 0xb5c4ac4cfd8932 0x33fe1f28a7c92b3) (w 0x1f4a680c3750a41 0x1a544174d0380ee 0x341e07981069a0b 0x287c13d81670009))) (q (q (w 0x342607c846e943f 0x118a616c4dd1859 0xcf44d18d0b807e 0x343e1658a1c9a1b) (w 0x237a0afc15f1059 0x2b7a2c2c53f0b0a 0x8b40fc4adf83ce 0x15f443c897e9a23)) (q (w 0x21b433082ef0b9a 0x25fe2728b530c1e 0x1fae191831f0fd5 0x1b52094c1290159) (w 0x22ba166c2cd05b6 0xb6e0b388a70652 0x1532453c3d1067d 0x16344bf48af8056)))) (q (q (q (w 0x97413b4b538336 0x345607087449a27 0x9ea68bc0e10f99 0x2682637c2d518de) (w 0x12545e24d198b1e 0x96612c81b6978b 0xefc00e80210639 0x1e7268dc33d0672)) (q (w 0x347e03b8d1d9256 0x34865c281051725 0x1c6c40c83ef15a1 0x1a445fd43ef88e6) (w 0x2b461e1837a9033 0x21b25fdc0f911e5 0xfbc38d846f0452 0x11041df831e87df))) (q (q (w 0xd8419a832f0886 0xe6c1ce845d06b2 0xc821acc58f0932 0x110c2bd89d902a6) (w 0x118c01c83870c42 0x163c24c835908ba 0x163e192893686b3 0xc4418582f31439)) (q (w 0x21b608b80208e37 0x11ba4ecca4f0a41 0x34962778d238872 0x118a406c80d0f0d) (w 0x1b9c13d4d2781a2 0x26fa373c1610f56 0x20243c949bf8dae 0x9ec12f8a7e9a53))))) (q (q (q (q (w 0x2cd62c08b3494ff 0x34ae3af8075105d 0x55c1df84410c4d 0x168467e4d2d82aa) (w 0x1e7c496883099fb 0x1dbe192876e9a5f 0x339a698c5031719 0x30243c64ce781a2)) (q (w 0x34d606080ec9a67 0x75a69bc3bf0641 0x14c34c4d3984ae 0x97412f802f143a) (w 0x2cf43d5827b0c2e 0x148a69dc161150e 0xc3a261c4110986 0x14f45544d3d847e))) (q (q (w 0x34f617b8d3c9a7f 0xca6a0c32f1749 0x181a019c0b1042a 0x93c0fc4d43847a) (w 0x2c4e58987a69a8b 0x351e12d80ef0539 0x11d653084750265 0x58459e8a7f0f55)) (q (w 0x29fe03781f294c3 0x2692519c06f1465 0x1c342904d4980de 0x1734302470d89ca) (w 0x35365cd845a9a97 0x11ca2e9c5d30cc1 0x219c1a3861318d6 0x137425e851c9a9f)))) (q (q (q (w 0xd04235899c897b 0x199e17e8666933b 0x35462d7897d10a9 0x27cc37282271525) (w 0xcb2549cd5112fa 0x35461be83790056 0x321e1a08347190d 0x354e06d80d50d39)) (q (w 0x35562cf8333072d 0x22be4d28167115d 0x1ff26abc9a50d31 0x38c39a4d599936) (w 0x35762cf88de9ab7 0x1a5a431c0d910c5 0x5ac35d868d1026 0x87c12e825f01f2))) (q (q (w 0x9dc0838c6f04f6 0xb5c06c83110616 0x333e667810c9abf 0x357e16b80d91abe) (w 0x1e4a6b0c347126d 0x359603b8d639256 0x42c19681f30df1 0x22641664d679466)) (q (w 0xe7402d8392859b 0x341e06a8d069ad3 0x35ae20d8425002d 0x2bc246cc8d90545) (w 0xbc1bd4af180e2 0x3e41a784729adb 0x27ee21d89fa9adf 0x17f61a389150bf9)))))) (q (q (q (q (q (w 0x35c607c834f11f5 0x1c418c86130bf9 0x3dc49589d700da 0x1a4444c89989ae7) (w 0x8ea6bac6c50d92 0x266434c4d77847a 0x66c62449999132 0x60419e855c9893)) (q (w 0x92434b86d89af3 0x35f621c846c9af7 0x290a6bfc9450ebd 0x123c23f4a4387b2) (w 0x12e43d24d818a0e 0x31140d94d8394c6 0x20ac0ac807703ca 0x299c07487e314ee))) (q (q (w 0x12e43fb877b1892 0x298c46a82c905be 0x20e42d985ad14ba 0x1fda622c85510c2) (w 0x308c14888d512b6 0x1f2445d85b30b5a 0x256e177830b0592 0x2dc2513ca2715a9)) (q (w 0x289c4268c3d0522 0xb7c3fb84b90ef6 0x297445d88d514c6 0x16b42eb86870cfe) (w 0x141c42a85b30f92 0xa940e84a2790c2 0x361e0a085349b0b 0x5d41528ca10515)))) (q (q (q (w 0x792145c2650336 0x289c4228c4512b6 0x218442a8c930fc6 0x33544264ca19072) (w 0x289c4228c4512b6 0x218442a85b10b5a 0x19dc2be495b9072 0x263c4f34b199632)) (q (w 0x3bc07f81010e3a 0xa5461e4c4584ca 0x20e44268ca1188a 0x1f8c0cd8c3c99ab) (w 0x215466a87f712b6 0x79414587e292b7 0x42c068884500ce 0x40438e8107144e))) (q (q (w 0x1fdc65080ef01fe 0x1f244ad854310ae 0xa2e42a88611072 0x159a4adc161150d) (w 0xd04513c5b10b5e 0x122421f850708fe 0xc3c0bd8c8e950f 0x79417788bb0fc6)) (q (w 0x1fdc1328c450536 0x1f242b4818b10ae 0x40438e85b10b5e 0x3bc085806701fe) (w 0x21841458a87108a 0x3ac4f34c3d9072 0x2dc44c4877a93cf 0x26262d987c913de))))) (q (q (q (q (w 0x21844c488570fed 0x99421a829e9313 0x262442688570fee 0x2a1c42285af187a) (w 0x10d641c88610516 0xc9453c88d50fed 0x26262d985ad15aa 0x1dc45d8c510215)) (q (w 0x3a414487e302fa 0x215c3fb8265054a 0x360c41585690316 0xb243bd8989109a) (w 0x298c32c84b9098a 0x16bc2d987c90b5a 0x20e443084350b62 0x141c4ea44358516))) (q (q (w 0x10fc244847e8b63 0x10d454388448f93 0xa2e14588611072 0x16cc33182f90f31) (w 0x422145c28b0b5e 0x1764501443581de 0x262617c8b908b67 0x223a4f7c4ed15dd)) (q (w 0x13ac28f4a038b5e 0xf9c309846c8a3f 0x270c1b44a8796b2 0x15ec14f85d908f6) (w 0x10cc0a14ad58af2 0x42c58b837c95df 0x3c407a869c962f 0x1941514b718756)))) (q (q (q (w 0x31161ab847e987b 0x1dc4cd821d036d 0x8445984c8f82c2 0x123c6224ca18ab2) (w 0x14145d04c458a0a 0x17841b185769743 0x40407f831c99ab 0x42c01381069b07)) (q (w 0x2d061218b40804f 0x362616e82cf157d 0x362e54b8a9b0da1 0x363619985971339) (w 0x363e21882550169 0xa8414f822d0609 0x19140328c22860b 0x3646268845a9847))) (q (q (w 0xf62677c2e119dd 0x21d467f4d938c4a 0x139c278888d169e 0x365625d83aa99ff) (w 0x2b0427288eb10ea 0x1b3437482ff0c7a 0x1342b54d978dae 0x12e55c810b0096)) (q (w 0x2db255cc24114f9 0x3fc0674b6d81d2 0x11fa6ccc44704da 0x1e326cdc31f0642) (w 0x1a245d64d9d9012 0x18c45c0847e9b3f 0x29e40114b818922 0x4326d0c4b9098a)))))))) (q (q (q (q (q (q (q (w 0xca41bb810b074e 0x368e29e804b0a9a 0x242e2c6890b0f51 0x28526d2c5830ab5) (w 0x168c2b84da789ce 0xaa42c88bea9b53 0x18444d3855e97d7 0xb6413d827702b2)) (q (w 0x172e2e58604934f 0x1a0c25c8a4f0a39 0x2d2e1498b4a9b57 0xa9c0858d030fd9) (w 0x32c0778b4b0536 0x11846d588fd0156 0x4c2008b61067e 0x12640318369075a))) (q (q (w 0x15ea065c0cd0182 0xd74066c15302ae 0x142c48b4b4b8f6e 0x6c0ef4d038a1a) (w 0xf120efc15702a6 0xf3c38f43c58796 0x36b617c878c9b57 0x1e12696c6471a59)) (q (w 0x162c5a54daf85f2 0x118c25c865c9b63 0x55c0a885589b67 0xc942a38db29b6b) (w 0xd165ac83449b67 0xefa6dbc59711bd 0x36da6dcc50b0a1a 0x1f220abc15702a2)))) (q (q (q (w 0xfe41b54db786d6 0x272e26889ca9b77 0x36f63d38b1b0511 0x34b61db83b11a59) (w 0x2d562b48b550acd 0xbaa591c4bb1645 0x7ac589828701d2 0x1e9c0fa815102aa)) (q (w 0xb6416f8dbc83d7 0x54400d81550592 0x2c4e6d7830a83eb 0x36be28084cb0a65) (w 0x36de1db85011b6d 0x34225b6c4d316d9 0x132434c843909de 0x1c6406d80d901aa))) (q (q (w 0x334e66983688e33 0x342626884cb077d 0x116a6dec48d08bd 0x2c6c2304dbf89a6) (w 0x116a6e0c4b9098a 0x125c5104dc38932 0xb8c06c89ac9443 0x371625c84d30046)) (q (w 0x4326e3c92b0f19 0x1a426e4c10b028e 0x15fc186469181aa 0x7f462a430d8a7a) (w 0xc2c15c8811035e 0xc006830d0622 0x6ac56d42b98a7a 0x18f439f86bb02d2))))) (q (q (q (q (w 0xad400186d70d2e 0x14f42bf86f48007 0xc328854a82d3 0x129c15c820302d2) (w 0x35405e8619168e 0xe29e810b020e 0xad61ec896f08bd 0x338215cc8e51679)) (q (w 0x1ada253c0d502c2 0xaac652457f82d2 0x1bd62d18d388ca3 0x17f6038806d0bf9) (w 0x126441883471315 0x123441f84971096 0x15c065873492df 0x92c11981d70afa))) (q (q (w 0x125c42582ab03f2 0x9942468c950b22 0x8ce3e887fd0336 0x38c39a807b0de9) (w 0x8cc0f882bb196a 0x126441889450ec2 0x1ff4624819b0556 0x125c425848d149e)) (q (w 0x5bc328896f10b6 0x1ee43287fd02ea 0x8ce20884c10a45 0x20fc3cf892d0fcd) (w 0x194624c848d1062 0x23322d9c3630b65 0x1bd641f81e50b2a 0x1bd431b85a11a5d)))) (q (q (q (w 0x1ec49c86510fce 0x18d237ac8650ffa 0x1a2445846358d12 0x1bd431a884a9273) (w 0x21943fe807b0ca2 0x18d62ca88b080f7 0x1bd60218553030d 0x22aa4b7c333030d)) (q (w 0x31d2455c0d905ae 0x12e40ac898b85b2 0x262e25c898a95b7 0x25be22d8b7d12dd) (w 0x1bd42cd8cd908c5 0x31560218d0a8deb 0x1bd464ac3331735 0x1bd662a818712de))) (q (q (w 0x11444dd811b0f01 0x117208dc4430882 0x353408d896f94ea 0x84441880770b2a) (w 0x60c37a81ed041e 0x9bc56d8c55030e 0x155a08dc8650fce 0x194408d4adb8b8a)) (q (w 0x32545ce411b90ca 0x325627184728ca3 0x36f2652c43f1b79 0x32d621f8043007e) (w 0x223266cc5a71341 0x30444b48189190e 0x2e441778c1d03f6 0x23cc06a80db0d26)))))) (q (q (q (q (q (w 0x20fc41880f7020e 0x168c15488cd19b2 0x9bc40f88610fa2 0x255c42548f38f3e) (w 0x1ec08d886511e6 0x46e25c8c7480f7 0x22742658c4514a1 0x2942479c48b087e)) (q (w 0x14142808d1b1b22 0x2b140834c11887e 0xb8c3c045b58b6a 0x9ec573873501c2) (w 0x2b16068848b087e 0x38c39a835f0b69 0x23cc4258ac50ffa 0x1e94199848b02b2))) (q (q (w 0x16d602e803f01a2 0x16d4479c6951061 0x2b1606881770fce 0x1ff413d82d90ff9) (w 0x2b140ac80d1190f 0x12ac1ff8d1a958b 0x336621f89090906 0x10c685c7d11b05)) (q (w 0x34be562843f08be 0x121620084050909 0x2a2e1bc8a8b0a35 0x301c04d8a95015d) (w 0x12ac0f4824f0472 0x121445085e7099e 0x1d84545840b1886 0x20c43148517087a)))) (q (q (q (w 0x12e42aa832507b2 0x336403d85b5056a 0x117c22e80431a5e 0x26e3e88ac5087e) (w 0x26c4258c1113a9 0x2dc5d4409b9a5e 0x1c42068411093e 0xde4450873500da)) (q (w 0xd041b1836706f6 0xc9440f8861090e 0x2c541bd424f8086 0x10fc2da8831064a) (w 0x64424f8c9e856b 0x23042b688a10436 0x95c30285cd0802 0xde4205840d0822))) (q (q (w 0x207c43084870682 0x1b43f3885b064a 0x1d842aa82b500ee 0xce41278325087a) (w 0x20c404d84891096 0x1f9a127c43f0b6a 0xad611e825718b6 0xad4290840b0f51)) (q (w 0x136c3b0884b02b2 0xc9421e85550c52 0x16d4418824f1096 0x93e04d848900f6) (w 0x8740ff80a10d6d 0xad603b81b318b6 0x1f9c0bb8bcf0ff9 0x133c52883e3056a))))) (q (q (q (q (w 0x18fc32082df0f02 0x21842de86570cba 0x12e44188159103e 0x212c1278ac51576) (w 0xad62da809b0912 0x1216036804f0215 0x175439f86cb16a2 0xd042b58567044e)) (q (w 0x147426d8aa7090e 0x127e25c843f034e 0x121c30282371181 0x147429184db0816) (w 0x316c0c5823d0546 0x12e421f81590366 0x127c3f380770c46 0x155c29d8c3f10b6))) (q (q (w 0x212c1278abb056a 0x20c4562809b0912 0x2c542b342b58b6a 0x310c28e85cd09b6) (w 0x155c61f853b10b6 0x18a415a83df07a6 0x2b1455d84b9087e 0x26c244884b049e)) (q (w 0x2e44a9424f80f6 0x231c1bd810b005e 0x1f9c1a080770d2a 0x104426d8599090e) (w 0x56440f85230a3a 0x16d44188543087e 0x12e404d84891096 0x2b1412785531576)))) (q (q (q (w 0xad603b8b168137 0x93c2c0809b10b5 0x93e07789b28137 0xf7e2da88310136) (w 0x5e424fc0ff14b5 0x26e04d83df0fce 0xf7e26b84cf002d 0x117a2a9c9b31061)) (q (w 0x16d60218555807e 0x127a2f3c3631325 0x16d621f84890b6a 0x1ea60ac898b0ff9) (w 0x154a460c46503c9 0x23043d48c550916 0x16d442587e701de 0x1ea60f281868aa7))) (q (q (w 0x11942da884b0aa6 0x2bcc42d45538fce 0x1f9c23287a88b6b 0x262c55d47a98136) (w 0x10c01f88c10ffa 0x26c3f381590f52 0x122421f85548f53 0x1cd42828bb28aab)) (q (w 0x134426580e314a2 0x15540c3845b08be 0x16d22aac489087e 0x23ca460c7d11212) (w 0x141428088a1113a 0x10fc0ac80d11182 0xc9424487e710a6 0x1ea442585550086))))))) (q (q (q (q (q (q (w 0x2282460c09b0aa6 0xf6451884cb110e 0x155402188c108ba 0x154c3d4884b0912) (w 0x16d22a9c09b087e 0x155642984ab1482 0x1ea642981590b69 0x10141cd81bd0af9)) (q (w 0x1ea4520859307f6 0x11742aa8a651142 0x5643e88a43065e 0x6f60218325087e) (w 0xd9c39a826d188d 0x62424381e903da 0x16d40cd8c930a26 0xcfc1d683b11a16))) (q (q (w 0x5640de848b0912 0x10c1928853087e 0x7b40cd8c46837b 0x285c062818903d2) (w 0x1f4424183670e6a 0x6f422b8043087e 0xc9442981590b6a 0x214a1fdc09b0aa6)) (q (w 0x263c0de44058b6a 0x154c04d83fb01de 0xfee0688c34837b 0xa0413e87c50e69) (w 0xfc1fd87fd01c6 0x10fc22f855302b2 0x1344664427d837a 0x2d4436587c087f7)))) (q (q (q (w 0xddc1b985230a42 0x138429045559552 0x1a4c2b5870906e2 0x42c05c86b5163e) (w 0xc9c1948555021a 0x5a45528aa90096 0x218442d84050a7a 0x1182194c853103e)) (q (w 0x3bc64987fd1316 0xdc6086810b01a2 0x3bc0828c93190d 0x56423281a70652) (w 0x26c2a9848b1062 0x155613e84891096 0x12e42aa8881020d 0xca41b883770a46))) (q (q (w 0x212c0ac8465034e 0x9f424588310912 0x10fc04d8553037a 0x5d424f8c92837b) (w 0x18540de854c86e3 0xca41b887fd0242 0x20c40d3846502b2 0x9f4244884b0916)) (q (w 0x26e04d855310a6 0x6f610382010621 0x2caa103cc3113f5 0x110c22f427d8886) (w 0xe4c03f8a170e6a 0x1f4424a842d17ce 0x236c65843298b4a 0x1f4411e824d0622))))) (q (q (q (q (w 0x182c20589d886e3 0xca4425868b06e2 0x1ff415286290b4a 0x1e7c1b9892a8653) (w 0x20c44fb80ef08e2 0x96c2a683250652 0x339c15286170c2a 0x1ff40ba883f0ffa)) (q (w 0x31fc124437182b2 0x1b3434c86db01f2 0xc44185821f0daa 0x97413d80db06e7) (w 0x1f9c1b882d904be 0x20fc0ac881f10c2 0x34ec62d8a6086e3 0xadc610437785b2))) (q (q (w 0xc24385832b044a 0x1a322a9cc5b0362 0xcac377869704c2 0x207c4308a8304c3) (w 0x56404d883f00a6 0x3cc08545558c2e 0x155403b8c570b6b 0x15344308553047e)) (q (w 0x185c02983770c2a 0x207c0ac809b107e 0x1bdc03b8a6a8aa7 0x16e22aaca1d1b92) (w 0x63407989fb0df6 0xcac13086e30dde 0x155462d81b10e16 0xddc2a982cf05be)))) (q (q (q (w 0x16fc1b8854d00a6 0x56440f88610b82 0x185403d809b107e 0xbfa130c5bd0c2e) (w 0x1a6437480bd1812 0xadc11286d50d9a 0x6dc0d8806f061e 0x56440f886100a6)) (q (w 0xb3c36943718c2e 0x21842e1872d0d2e 0x2674238437784c2 0x10c42cb80f313f6) (w 0xb6441886cf0666 0x2a6c32d8ae30da2 0xddc1e783cd078e 0xdc4123823f0ec2))) (q (q (w 0x184404d883f10c2 0x6f413088530c2e 0xbfc410887e86ef 0x1b3434c86e901f2) (w 0xc44185821f0daa 0x31d406d83cf037a 0xb6412f825d04f6 0xddc3f381770ffa)) (q (w 0x207c430826110a6 0x98604d883f02b2 0x1b3c07980bd020d 0x1f9c1b8823f0da2) (w 0x1ff43c080e914ae 0xb2416e82cf05be 0x1844130865911aa 0x98604d883f10c2)))))) (q (q (q (q (q (w 0x186437885631119 0x89442584371b2e 0x1ac18788b50506 0x316c0db81b11062) (w 0xb7440f886102fa 0x3a452b87e7059e 0x1ff416482df0f02 0x1a5a1b8c1590242)) (q (w 0xcac18786ef044a 0x2ac462d81b10a9e 0x12e41b888530e16 0xb3c16e88610cae) (w 0x1e040748a570fce 0x4843fe82c905be 0x26c41f815904c2 0x212c2698bc486e3))) (q (q (w 0x1b3437482ff15f6 0x6c4418830f044a 0x1f9c0ac886118b6 0xdc4306865314aa) (w 0xb7c3c080e914ae 0x1ff416482dd059e 0x20fc0ac82610242 0x295a17fc3110136)) (q (w 0x81a1b8cce7132a 0x1b546c786990282 0x1ac03982250ec2 0x1c2c0db81b100ce) (w 0x21840be821110a6 0x316c418883f103e 0x22d20dbc1590fce 0x2bec6cb420789a6)))) (q (q (q (w 0xc4442582cf0caa 0x207c4308207037a 0x20c418781b1044a 0xdc40ac87e718b6) (w 0xc4416781b686ef 0xdc41878377037a 0x3a441f88f50f02 0x1ff417f88f50f02)) (q (w 0x26c0ac82610242 0x14741f38416836f 0x50409942ff8a46 0x16fc17f884b09a6) (w 0x3a40be821110a6 0xf1c17f41338ec2 0x4cc103884b0a46 0x3582099c0e906de))) (q (q (w 0x6cc24281931b92 0x1b14099883100ee 0x8fc50e86cd0e2e 0x195452b87e7048e) (w 0x207c43082c9059e 0x4843fe80e9023a 0x26c41f815904c2 0x14b2099c1b70402)) (q (w 0x214c42d853d1b46 0x207c3f381771892 0x56413081210ffa 0x64e418809b107e) (w 0x42c103c18b18a1 0x20c40c980770366 0x98409087fd04ca 0x13c43cf419382b2))))) (q (q (q (q (w 0x214c00185bf1852 0x10ec2388d8d07da 0x3244083800f13f6 0x10c4493806b00de) (w 0x207c43082470ec2 0x6dc0ac82610242 0xc2c177819306de 0x47404d883f0266)) (q (w 0x101419283288007 0x1f9c0bb81751892 0xc2c17781930006 0x98409087fd04ca) (w 0x47403d809b02b2 0x14c2001c1330b7a 0x136c2698141092a 0x33fc4fd84311096))) (q (q (w 0x1dc037800f1062 0x1e7c4958c0900d6 0x21843f382470ec2 0x5641308121103e) (w 0x4740db809b107e 0x216c03387bc80f7 0x236c3cf8aa51256 0x1ec0bb82a510a6)) (q (w 0x1ff413287d10006 0x20fc0ac82610242 0x1a6c1b940038136 0x21840d3817710a6) (w 0x226450e407b903e 0x1ec3f3806b0267 0x1c3c604802701a6 0x207c43080f71256)))) (q (q (q (w 0xc3c0879f05be 0x98409087fd036e 0xe04d883f02b2 0x285454d83e70d6d) (w 0x131429184c3097a 0x1ee1e1832c80d7 0x369204dc50117c9 0x133c22e41938a7e)) (q (w 0x110c071845c836f 0xfc062831e84c3 0xca63438aac818b 0x11745be8d350135) (w 0xdc622284cb0912 0x19fa1bbc2930cfd 0x2f0c4f682931702 0x141c24886850c3a))) (q (q (w 0xa4c3d04405829a 0x1a140a684050cfa 0x1724665414d8a0e 0xf842688982880b) (w 0x155c2cc85f10076 0x14ec2e2846d0aba 0x25f44bd87f30c26 0x1664305403b8b9a)) (q (w 0x223c3f944178b8a 0x31e420b8445902e 0x1fd421386070b9a 0x16a468d803a882f) (w 0xec41d687ed102e 0xee31485d70fea 0x17342d085950889 0x181c2eb87f50c16))))))))) (q (q (q (q (q (q (q (q (w 0xc340884445884e 0x28642b38c2b023e 0x4ac3c4853d0ed6 0x118c3f9808f01a2) (w 0xcbc383859707c2 0x1f4c01d84d1092a 0x1fa422287fb082e 0x182c2e683c10fee)) (q (w 0x109c30385d70fea 0xeb41db84d88077 0x4462cd8bd8811f 0x47e5328357002d) (w 0x4ae214841f122d 0x221211cc2390149 0x2dfc3a8430d9432 0x105e40b898086af))) (q (q (w 0x3b2214c93b0a41 0x34d451844458022 0x10742138916897b 0x40407f87448987) (w 0x14e4280812a8a5b 0x135448b454d8a66 0x5042a684cd1742 0x1f4c2d18bb889ab)) (q (w 0x13543a8898d048e 0x1f1a26ac14d0ffa 0x2df46cf80ed1a6a 0x221425c843f1616) (w 0x5343fe84d51432 0x13561b38b72829b 0x2e9a2a6c9db1699 0x4d4599454f8926)))) (q (q (q (w 0x12c43134553940a 0x158e2e28c3e8aab 0xdaa2cdca730d6d 0x121a2d4c767179a) (w 0x16e61bd83411252 0x17c626d82c50f11 0x1a4a11cc4070471 0x24d2203c07100da)) (q (w 0x3572329c7f10972 0x308c1b4468582f2 0x21ec43846d38c8a 0x194c26584c28dd3) (w 0xff41fc86e88ca7 0x123421f847e87fb 0x1bee2e38c3e8de3 0x121a383cd031719))) (q (q (w 0x27c214bc625052e 0x16042d947178316 0x174e2e986648b67 0x10f2396c4c30a5d) (w 0x1d402287e91b92 0x24445e859a8f53 0xbe4187830b03fe 0x1fdc3f4859b89da)) (q (w 0x243c20684ed10ea 0x9b407f829e8f7b 0x1fc1ad8d548f8b 0x122c21f8ae68f8f) (w 0x16c5b948218fda 0x220627086b690e3 0x1fc2443c0e71a29 0x30418f48b5927a))))) (q (q (q (q (w 0x23063788bb50f42 0x245a479c4b91279 0x23cc3f8490f89a2 0xc32493c8ad11e7) (w 0xc3649384b909a6 0xcd425b80c90775 0x1172493c43f023e 0x23ca186c43f061a)) (q (w 0xac462548f389a2 0x18f43328b330452 0x19640de83548563 0x147425d87050562) (w 0x1fa424084db0cca 0x18f41e0843f0fee 0x1fc431e8ac10fe2 0x1ef63de87888563))) (q (q (w 0x3b400c85f1180d 0x4741d687a70082 0x23cc186845b06de 0x22741584041887e) (w 0x1043f6493b887e 0x17c429840419276 0x33d43a8812b0282 0xec415888f301a2)) (q (w 0x1043b588871042 0x1061868991061a 0xc3444387bd1041 0xac600c84448257) (w 0x34408380ef0381 0x136c50a41c1861a 0x4ae095876b0382 0x7062808505122d)))) (q (q (q (w 0x34408380ef13a9 0x4ac3f881c1061a 0x66c0e940418082 0x10a43f8412b8b1a) (w 0x1e220e0c0410912 0x704208840d0b36 0x122c3f687f70fd2 0x10602084890fe2)) (q (w 0x11720e0c0f50f11 0xdbc2458821110e 0xcf455d430d887e 0xcbc44384628853) (w 0x11163f688210916 0x12e422284c50ed5 0x1ff428387f11a06 0xaa4041459b8082))) (q (q (w 0x1dc05987d304a2 0x1e9c67a810d0ea2 0x2dcc02f805b01a2 0x116c4438d8307a2) (w 0x1e9c2468b7d1616 0x166c21f84b91a06 0x141c3f884c50ed6 0x1ada041c0410ffa)) (q (w 0x2ce5578169037a 0x8f450e890b0fa5 0xbd462545f18fee 0x1ef6387830f0622) (w 0xf6c536847708b5 0x102c2f8819b0b1a 0x1c143de8a1d0fa6 0x166c26d8521081a)))))) (q (q (q (q (q (w 0x1fdc25d87e90782 0x10fc25c8d030e1e 0x1ff428387f10f12 0x15fa041c0830082) (w 0x17141f044778d36 0x1fd423b87f31a36 0x1d4404b87bd0106 0x14844a2840b081a)) (q (w 0x131425d876b0e1e 0x143426d87f70fd2 0x1fc41e087890a16 0x1043fe8d030a0e) (w 0x2c2a041c59b0972 0x10fc2468b7d1182 0x1224343872c87c3 0x20c25c80410ffa))) (q (q (w 0x25c02f80ae8aff 0x1d4412b84870856 0x33d43e980ef00ce 0x221c34a8107021a) (w 0x13143b5844501a2 0x10fc1d8857f0fe2 0x1f4a04bc4b90106 0x17c49b80af04ae)) (q (w 0x121a215c34100b6 0x10fc215859b8202 0x10ae041843d0ea2 0x2dc2dcc4070b71) (w 0x2a3c384842b0e8a 0xc9419d83dd07a2 0x1dac22280971576 0x15fc3f884c50976)))) (q (q (q (w 0xf0421f87f70fd2 0x25e25c80830762 0x1ef2215c1410a61 0x1e24554870f08ee) (w 0x1fa41b387f50a7a 0x166c25d84c10fee 0x29a2222c083087e 0x8e411a4477881a)) (q (w 0x95c0578403014a 0x24dc1bc87d30816 0x2cc3fa42358682 0x1fa43c4870f0256) (w 0x26cc3e982570fee 0x8d424380b381de 0x10f454780390ea2 0xc9419f8043007a))) (q (q (w 0x1043fe843f1576 0x20c18687ed012e 0x12ec26085430972 0x4ae3f88445110e) (w 0x10f43a883e30165 0x2bc12587d28167 0x121c1a08403126e 0xe43a884210166)) (q (w 0xcfc021803d087a 0x192455d8917064a 0x1ff421f812b0c8e 0xc343f680970082) (w 0x150c3d384b90106 0x111444384bb0982 0x16e438440b38fe2 0x1d1419280b7151e))))) (q (q (q (q (w 0x1fa444384291576 0xc343f6843f0fee 0xde2095c4b90106 0x2b4205812509fe) (w 0x229460940ad815e 0x25412a80ac824b 0x191c25b8119024a 0xd9402d805f122e)) (q (w 0x1d4408084870682 0x2cc3f9812b0f52 0x10fc3f884c10976 0xc343f6811d012e) (w 0x1043fe84b90106 0x1c1c6db405f8f4e 0x15fc3438bb10c8e 0x1ff421f805f0912))) (q (q (w 0x20c18680970082 0x13143f8405f8972 0xdc204ac05f0ed6 0x1c22056c09500be) (w 0x131c25f80d3080e 0x245c1f181070216 0x25c3fb87e9015a 0x27b4077805f0ed6)) (q (w 0x122421f80410ffa 0x349c083405f812a 0x47c3238927015b 0x1e9c25c805f0fda) (w 0x20c5d887c9012e 0x1043fe89ed01de 0x17e04a8489087e 0x196c18585cd1355)))) (q (q (q (w 0xc343f98a19111e 0x17c02087fd0f4a 0x243a041ca410fea 0x18b41bb40958996) (w 0x10465d40978ade 0x25c58040b3891a 0x1bc45da87a10166 0x1043fe87fb091a)) (q (w 0x1fa40e08692812f 0xcd46c188968167 0x2a8c0258b1c8233 0x36c348412b8a7a) (w 0x8d61f28a868383 0x82e15d820b1a21 0xa942c880e512b9 0xa8a072c1750336))) (q (q (w 0x21e42be82398ef2 0x1dca125c58d0336 0x2d5c03d42bb81b2 0xc410285471876) (w 0xd962b08a92861b 0x30141d683f90b95 0x188c46d824d032e 0x34642d188cd169a)) (q (w 0xac19543718556 0x11b43098c6a86ef 0x3d466343f988e6 0x42c121844581e2) (w 0x1a4a25bc30b0622 0x1a5a27fc0f101ea 0x2c92298c2f505e2 0x1124467456f86c2))))))) (q (q (q (q (q (q (w 0x112622488e08aff 0x99414282950d3d 0x6fc11b82a28b23 0x27fc1b442378342) (w 0xa8c20080ff0042 0x192c00c857b0af2 0x99422186270582 0x38c2c8459b8a7e)) (q (w 0x189c16182bd0b36 0xb0e132853f0886 0x14fc0d08b4903f1 0x31822c8c2c3003e) (w 0x8dc14f81f90502 0xb0c00f82650182 0xa2211bc53f0b22 0x166e0be8559042e))) (q (q (w 0x212c2dccc9d1065 0x166c65781f88b97 0x7c1618591046e 0x1d0a11bc2650a7e) (w 0x55c0ef42c3829e 0x346c56d801c8b23 0xa8c16086270882 0x9942ba836900c6)) (q (w 0x14fc54e8b4903f2 0x1c82160c5d90b22 0x5640c087290d1e 0xc721b4c1a30316) (w 0xda22bac55b1346 0x15ec0d18575172e 0x164429f82370582 0xc7c0c085748583)))) (q (q (q (w 0x14fc2bc85770346 0xb0a1b4c591046e 0x155c2f58393092a 0x1614001831f0e76) (w 0x175c2b783370666 0x16441b485cd0582 0x144a160c2370a7e 0xeec1da86451556)) (q (w 0xccc5a5848b1482 0x14fc2b7833706ba 0xb0e1608465046e 0x1ca44ee818b0d1d) (w 0x5dc0c08721063e 0x14fc11b857502b2 0x361439043698586 0x17b41a08325126e))) (q (q (w 0x3343d9855b0af2 0x540a881531b6a 0xb0c29f823706d2 0x8de1b38b24819b) (w 0x160429f82c1019a 0xb0611f8ade819b 0x27da161c10113bd 0xda61328973100a)) (q (w 0xac22b7cd1b0aad 0x18946c9845b09ae 0x116c26782b08aeb 0x1ada2cdc44108be) (w 0x99415645f18246 0x23c2316c2a30542 0x198c11183f30942 0xf3c52e83090cca))))) (q (q (q (q (w 0xb64442863d11aa 0x132c2688c688613 0x2d34310845e8ccb 0x10c42f98089006a) (w 0x12642c583930732 0x17ce19986fa8113 0x197410f83c70d6d 0x2a5c54d83110616)) (q (w 0x1a463ae86928d1f 0xf3c477469f9466 0x18f44428659181e 0xfcc31e865b0942) (w 0x178a378ca0510d6 0x11822f1c61b0c92 0x1bee3fe8c151ab6 0x2f72396c1f50615))) (q (q (w 0x2fb4447476b83ea 0x10cc6c3477993e2 0x1ece0a088c88f53 0xca45c6822d1245) (w 0x148425d87ae845b 0x22ea3d7c8750a3a 0x7943c348058f0a 0x3a41448a5702fa)) (q (w 0x261c18587630592 0xbbc232880504ca 0xe9c6168af0900b 0x6cc3ca80a10f5e) (w 0x1a5411f875d1366 0x1e1c0ac817d00ee 0x22ec132889b0512 0xb7c16e876301d2)))) (q (q (q (w 0xc3c18582c9059e 0x1e643c288050f22 0x1e3c3c482ef0f16 0xb7411986b6900b) (w 0xc3c27484df0446 0x21ac5028c7b0616 0x1e2c3cc88050f3e 0x15b2274c78f05de)) (q (w 0x2eac34041918322 0x522402c63b0c1a 0x5261e28919078e 0x208626584d10fad) (w 0x221a062c1510189 0x125444e488781d2 0x44624c81109137 0x1bd21fec50d07f9))) (q (q (w 0x143437446f58932 0x22762d789be8dd3 0xda2452c3431929 0x354670436998ca) (w 0x78e0f18ab89183 0x17f223ac0e908e9 0x78c59045fd80ee 0x23265318d8a83c7)) (q (w 0x359a25bc077096d 0x298c34748cf862a 0x238621683288d1f 0x34c22b1c3310ac5) (w 0x2822477c6870c8e 0x1dac45d48f39176 0x1b8c5a383aa9217 0x243e07c80f303e6)))))) (q (q (q (q (q (w 0x32da461c8c31241 0x15e20cbc197054a 0x8ae30d89230456 0x196a0f4c1e913c9) (w 0x152a490c63f0942 0x141c5d8492783fa 0x132c2688cda9277 0x254e0708bc8927b)) (q (w 0x1b424bec5951771 0xfb43754983880e 0xfa41f38b328dd7 0x262e63181f887d3) (w 0x262a4c6c1010545 0x15b24c5c62304d6 0xdea112c2250452 0x2ee203dc37d00f6))) (q (q (w 0x297c08342298b42 0x4408183689323 0x2e1a009cb430026 0x132c5b5410389a6) (w 0xe3456a49938882 0x175c2a6438d8336 0x133c141454d8d06 0x197416785f0932b)) (q (w 0x6cc121823f061a 0x24dc03b89550142 0x121c54083410fda 0x148c28e84db07ce) (w 0x1fdc0c5843f00be 0x138438445f18fd2 0x17c415080b309d2 0x69c15687e90fee)))) (q (q (q (w 0x1dc050852307ce 0x121c1a08937005e 0x1fb434a80b9087e 0x17c28e84db1502) (w 0x153c3f640a181de 0x340c1ec80d10d2a 0x1ff405087a1091a 0x286077843f0082)) (q (w 0x2ce0838a7f0219 0x1fb43fd8893174d 0x1de40b481c489d3 0x34402e87f3038b) (w 0x1fd40778341020e 0xf9c520848108fe 0x2a5c54d851d09b6 0x10fc020848b0a46))) (q (q (w 0x1fee3f687f700be 0x80e2e082030371 0xaca4d1c4e51965 0x1cf6382873d0ef2) (w 0xdf24c0c3471301 0x1ce4372840715a2 0x8b239cc5d50e6e 0x23bc33f84c3123e)) (q (w 0x8b634387a70bae 0x28aa4d5c6871391 0x243c23749bf8dc2 0x243e307863f0c82) (w 0x27b24e4c9eb0fdd 0x10fc24487fd1252 0x1dc4e489d98082 0xc9c28a837e9393))))) (q (q (q (q (w 0x276e4e6847286ff 0x20b24f2c3431591 0x1b2430c8b230a8a 0x1a643718ae9121e) (w 0xdfc4c087e90fee 0x1dc4e487f113ca 0x14ec60d81b28a8b 0x1512364c9fd02c6)) (q (w 0x26cc079846b08d2 0x1dc1a083490d92 0x1fc44c087f50bae 0x27243f8446b9392) (w 0x1fa43fb89db181a 0x2bc43488937064e 0x118a193c7e9121a 0x9546a245458676))) (q (q (w 0x1b8e4ab89308d23 0x168434488910c61 0x532318c6e30fda 0x18c43f786890922) (w 0x53631887ef0452 0x1472114c05f116a 0x136c0a687f100be 0x8a611487fc8923)) (q (w 0x18a404b4631974e 0x118a04bc6310922 0x1bd4030449194ea 0xdc46f40619b86) (w 0x21aa318c6211736 0x12ec560870506aa 0x21d43f487f711d6 0x1fc431e87f909ca)))) (q (q (q (w 0x133c48b46e3829a 0x25c37187ee8deb 0x1ff449784e89123 0x36a43e987ef1122) (w 0x1ada274c0970c52 0x139429084111682 0x182448c8e70872 0x22443f68333144a)) (q (w 0xbcc69e87e90fee 0x2d843fa889f10d6 0x1fbc2728b330b9a 0x165447b87fd0c7a) (w 0x36a43e984e90fe6 0x22460a687f1012e 0x444199865300c1 0x2d844488341102e))) (q (q (w 0x1ff42728b330b9a 0x13a43f9859511ee 0x1fbc0a687f11b52 0x165447b4061812e) (w 0x44664d87ee812f 0x53a274c40b123d 0x1ff42c48b4d0b9a 0x5343f887ef085e)) (q (w 0x1482329c42f0452 0x153426d88bb09d2 0x1a0c274c8e90bae 0x1fc43d386e30ffa) (w 0x1fbc2c487f3029a 0xbbc4a683d48dc7 0x1a0c2eb854d0e0e 0x8a42c4814d0fe2)))))))) (q (q (q (q (q (q (q (w 0x194c29f86e30c36 0x153626e8d7c8453 0x25d2329c4070215 0x105c3f846e389c6) (w 0x1a020a6c229029a 0x12343f742299246 0x224a0a6c061029a 0x1840a6862906de)) (q (w 0x5360de81b880c3 0x1fba20bca190615 0x1c1e3fe8d590082 0x12e457d84d30fe1) (w 0xdca098c7ef0262 0x84410781311432 0x69c3f487f703a6 0x42c03381fb0b26))) (q (q (w 0x22463f780270e1e 0x1d4460e80690d25 0x224411e8251061e 0x3243c4810b004e) (w 0x1fdc07780ff0182 0x2dc0fd819b0fd2 0x2a402386a080d3 0x344098810f026e)) (q (w 0x9c0838211041e 0x19c11e81d3082e 0x1fbc4e6810b061e 0x164c1b781a70fd2) (w 0xd7458c404785de 0x1a41518789008e 0x66c38380b704da 0xd845dd40478b26)))) (q (q (q (w 0x320a034c19b0e0e 0x1a43a28171010a 0x66c3d381ed008e 0xd0423987ee808f) (w 0x304c45c84db08fa 0x33ec15180ef0bc6 0x11c45d819b0b26 0x1c1c2eb87070f4e)) (q (w 0x15244a38378808f 0x2b3426b86f480d3 0x94c0348325110e 0x1fb4177890b082e) (w 0x1a02034c53b0fe6 0xd8c03480a98496 0x163430d834106ce 0x1c1c36f85d718be))) (q (q (w 0x197c62080470336 0x1a62b0819b0e0e 0x3a087ca230e0d 0x1e244958c0900da) (w 0x2a43f482ef130e 0x186c1a0890d15e2 0x1fcc36f85d718be 0x1fb403487ef021e)) (q (w 0x11e383819b008e 0x1ac2da800f0d29 0x1b240f089c90fe2 0x5741a0846b0692) (w 0x1fa43fb8077064e 0x3a034c7ef0bae 0x1d74083806b804e 0x136c3f889fb142a))))) (q (q (q (q (w 0x278c34089cd0d0e 0x15dc0d1861b0c46 0x175c3f487a71776 0x1a43f6858b055a) (w 0x1f4c38380610fde 0x3c4e340a9808e 0x2ada087c7ef0fd2 0x287421886050b7a)) (q (w 0x281c47a8751047a 0x1fa43fb8699021e 0x1a43f6858b0bae 0x43e02387d30e0e) (w 0x1d140d9826d018d 0x43c012806f02c6 0xd041b0890d0eba 0xab403487ed0152))) (q (q (w 0x1843f787d30e0e 0x2a6434040a9808e 0x244a063c61d086e 0x1fb2087c1f91246) (w 0x171c2f98c3f0b1e 0x6fc1a080c7021e 0x1e9c2eb85810c8a 0x1fbc29f87d30e0e)) (q (w 0x2a605487f3008e 0x27643f880a11365 0x109459440a180ee 0x162c245835d1a06) (w 0x1f4c05087ed0532 0x43e05480470e0e 0x16c43f885f10c59 0x184054810f0a5a)))) (q (q (q (w 0x18602387d30e0e 0x261414c80a10fd9 0x252050c7d300be 0x1f24244852f06c6) (w 0x23bc28386870986 0x1fca050c0a10fe2 0x162c2c087ed00d2 0x9541ab4069845a)) (q (w 0x142448b85c90076 0x1fbc477868700d2 0x4f407d81148077 0x1ae453e83eb027e) (w 0x21d436a87af0976 0x1c3c28e8b4f142a 0x139c1878247047e 0x2843f7803b0fe2))) (q (q (w 0x1f4c0fd87e90fee 0x184177890b0f12 0x195a01dc707008e 0x170c10e82230766) (w 0x1adc17a8169061e 0x1c14398870f152e 0x1060208110808f 0x1aa030c34110dd)) (q (w 0x30241a789fb142a 0x1a644684e701ee 0x1fa403487fb0fdd 0x1a3c291406b8fea) (w 0x2a626282df0143 0x1fc401d806b0f11 0x17c4c087ee80d7 0x138402340fb8a3a)))))) (q (q (q (q (q (w 0x148c208840d0f12 0x1fa43fb87ef00be 0x1fd43f8806b01f6 0x1fc403589810076) (w 0x35ca035c03b0fea 0x1c9c38f87090d3e 0x1fdc27b89150942 0x1ac28b80410fd2)) (q (w 0x17c3f78347078a 0x1fba07dc03b0fea 0x43e1a088170f92 0x44610e82230ad9) (w 0x45629e8aa70ef1 0x48c1f380470e4d 0x45439985c31aa2 0x2a6c54b86d70e7e))) (q (q (w 0x23ea08ac8c90de6 0xe842ea84fb01ee 0x1cfc08a84fd073e 0x1fa43fb86d70e56) (w 0x45654b8a9b0a2e 0x4461128111061d 0x43c07d87f5022a 0x10403584db06de)) (q (w 0x1a1c33e40fb8076 0x196c31d830b05de 0x26ac25c84d31432 0x3ec08ac7ed021f) (w 0x1043fe806b09b6 0x311404a808281f7 0x20e244847f0682 0x25604e80bb0271)))) (q (q (q (w 0x21f4036840707c6 0x1a9404187ed06d6 0x44454b88c90daa 0xd04083810b0e1e) (w 0x24ec23f80ef0f12 0x17c2d884890a0e 0xec3fa87e90fee 0x3ec03580410ffa)) (q (w 0x1fd44e6887280bf 0x1043fe81150076 0x17c3f780fb00d6 0x4460138ccc8107) (w 0x3dc27883c108e6 0x140c2848789122e 0x17c3f789fb0106 0x1ff401d87f50fee))) (q (q (w 0x17e07d806b0082 0x43a035c70f1711 0x1ff44e6846f09b6 0x10fc3f784370082) (w 0x27344eb404180be 0x1fbc21b80410fda 0x17c21f803b0fea 0x1e243f480688083)) (q (w 0x10fc3f780410fe2 0xee01d87f500be 0x130428d83c70cad 0x3dc4fd81108083) (w 0x11ca02fc4e7111a 0x134c215406981ee 0x3ee20183bc8107 0x1502087ca4f10d5))))) (q (q (q (q (w 0x24443a852103fe 0x20244f78a73117a 0x273a048c2f9061e 0x142464c41118a12) (w 0x48e1e5894a822b 0x4c628185090e25 0x36ba09ccac3001d 0xaf40fc413d8912)) (q (w 0x6fe37e881a827f 0xe620f0c50d1475 0x13442a241ff8232 0x846400803a841f) (w 0x822116c0e71111 0x45c1fa42098bda 0x118a08bc6470a16 0x92e25c86550ede))) (q (q (w 0xe4a128c4d11145 0x1314472429986b6 0x2a7a193c91d05c6 0x21d41f2804d00be) (w 0x139c5ba888d0a42 0x33a202fc0270216 0x23ca1a4c3ab181a 0xb8c0dc43578a0e)) (q (w 0xef62cb8b6e8743 0xf2e02c80570541 0x3fc4d8809b023d 0x125412843eb891e) (w 0x100e21d8ccc84a3 0x27e0cf809f0475 0xb840dc820504f5 0x2b9c58d845c833f)))) (q (q (q (w 0xa0a11dc43f0916 0xf341bb44178972 0x217a1bbcaa515e6 0x31c438d43cd8982) (w 0x11ae34c842b9a7a 0x2fec34a80db01aa 0x32b44c5838c8943 0x2a74154859d0bea)) (q (w 0x482261c53f0b06 0x564066803b04b6 0x285422988ec89ef 0x3fc06080c9149e) (w 0x3245ef829c8193 0x262427b8cf1063a 0x2cd465080430006 0x17a431785570ab2))) (q (q (w 0x14fc5a684c3085e 0x114e066803b0b06 0x115c22684b51205 0xf444c480c91142) (w 0x2cd465080030d5a 0x176421785590c16 0x33426182090076 0x3262c1853f169a)) (q (w 0xc72104c4490041 0x17140fc8209067a 0x176454e80c90b8e 0x3262c1853f169a) (w 0x25840318bdd0545 0xec16c80c90346 0x2352064c453019a 0x64c2de80030c7a))))))) (q (q (q (q (w 0x14fc21780c916ba 0x1e42064c0cd0076 0x8dc0a781939312 0x155c2ac86ad0006) (w 0x9b413581f90b8e 0x2a7421785cd0192 0xec2c1853f169a 0x12342c840c9819a)) (q (w 0x25ba064c5830192 0x1dc4dd8773099e 0xccc2b788230882 0x12c432642098fb6) (w 0x111c5bc84810893 0x8dc6c186ad04da 0x7b4001814f0412 0x156459881510086))) (q (q (w 0x2c145d785e90aae 0xec21785d90192 0x14fc5a685cd019a 0x111c5bc40c98b06) (w 0x14fc11b86ad04da 0x130c58242098b06 0x111e30888d4846f 0x10bc24b848d0b95)) (q (w 0x111c13a444d8a7e 0x1124484445385b2 0x156402182091b06 0x160c0f685c70aae) (w 0x2e920f6c53f085e 0x7e42e2826b1282 0x3342d981ed1662 0x1eec29f8583153a)))) (q (w 0x212c2dc844d1b3e 0x14fc217844d1b3e 0x8dc5b140c98192 0x27d43ca40c98192) (w 0x1d54068824a83db 0x1ba2104c161145a 0x11bc5e106c6 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,17047003262),(2,2150098844208105591415719610859524),(4,2751627281),(7,19949194611137382822494212),(9,68916667753259259831582868),(11,119860593524869),(14,119860593524871),(16,119860593524883),(17,702641815212294172),(19,180229),(25,515044718533180521813973803150),(29,1474612),(32,67076719624269),(35,262474421562961971394938159135),(37,56631627628551),(41,391858250309730311),(46,125908511432852),(47,32040113279990724863115282),(48,896269657999400982),(52,51682885550111),(53,32038231518422830862819334),(61,11953940559863398596612),(65,8302034751047790207121),(68,5213195832100925984014299057668193),(71,123160135065756),(72,4685950429615350104095),(74,44863351597376203886765453753796657158),(75,140204444524760),(77,1013430327178879126),(79,8781505959783715446919),(80,3579082730948629381180),(84,436898647113220125),(85,1121523314164293729),(86,120960776175638),(89,1842020080779862036),(95,1480779323962796200058799742124041),(98,896314743211597958),(99,9408911450314413629510),(100,16711999717),(101,5050891985199537598106398221934644),(102,15504023733),(111,122601385639958),(114,1121523312956350597),(125,126457260597391),(129,1013428676904329349),(135,1144031961619898430),(136,9445881507353825239200),(137,140754200305848),(138,9445881507354093674656),(139,5172559208745083154613084496306308),(140,1040449724913066146),(141,121500061835300),(143,8043748802220925706402),(144,3557179428),(145,8187912261),(146,9408965499556988289186),(148,467994533489602041545992814728),(149,2150190464162982029997873553358852),(151,69825498431519),(152,9408852910117939150934),(153,262463237744567271133980827654),(156,163423802734129352690551111686),(157,423372451913834515),(158,1153045214363574432),(159,1130507421997170850),(163,20856405592772658254225414),(164,69824156344390),(165,262470492332655769768214151186),(166,8523317293),(167,69826371133527),(171,15369576611),(174,55528357437448),(175,88859811116179601865359365),(180,6913040431),(181,10773348923201055662084),(182,10773348927599370608644),(191,8707908163811694452869),(193,810742502202318980),(194,1026915284316102788),(195,1026919682362613892),(196,1026919682631049348),(200,88860106489280708055728134),(201,117656267702325),(203,8523287574297177202836),(207,69822545502228),(210,1035923583082487942),(219,986407079744086164),(220,8523710524),(222,892973),(223,16644776003),(224,1769950940997263366),(226,311992930234619802579892650028),(228,10773132750418941878293),(239,1044962121505898659),(240,9408956492909435781240),(241,2150158271677774314972788484948017),(242,1026920227353051177),(243,1806001728584532012),(244,12685009052),(245,12349366324),(246,125352849211479),(247,1035941177416278183),(249,1842020080779714564),(250,1335357),(251,7248240693),(252,102266259734690),(255,574474001664461016664651350152),(257,69825767161901),(259,104465550336023),(260,7969479884131713589289),(261,105016045478050),(263,1013428677172691077),(264,9408969982263881269300),(272,423365306162077718),(274,56629546967087),(276,77077802650515278193328290),(277,631425288912419899384035377314),(278,972892981723111557),(281,6510190665),(282,56630687965263),(283,9445881510652360188111),(284,8228148686214093226150),(285,990910129011859484),(295,10134036521),(296,123708817088660),(300,238717171281338376),(304,120960776052883),(305,8523317307),(312,3726683693039764267029),(318,118760410620051),(321,1031445275041407124),(325,876630),(331,999917328065257639),(332,70125667467950870096281735),(344,98966516703367),(345,269902968788186869195566759980),(346,8191322758101015797801),(348,454914143926263849),(349,963856087936049173),(351,17114800329),(352,311992928758686605954488016926),(353,1040449723772059783),(354,8523595807),(358,32038969464750270773895174),(361,6174498845),(365,454903698095767557),(372,12685050012),(374,140754200363189),(383,12396648917279309365264),(386,1144015472301490326),(388,572013232198762549),(390,59928820097061),(393,80273342496835),(398,887298196832829572),(399,896305396087570564),(400,950348591616016516),(401,124804368744580),(403,6509994013),(404,9408884439714115485872),(405,1459208065542299652),(406,1459221259950268420),(411,8560320698774204096645),(415,1026932878649892996),(418,463924642991120452),(420,8276203598841108847657971733774353),(424,12027664488512367419398),(425,12027736546106405347334),(426,1819524075560099884),(427,9445881507353757843618),(428,9187519001181518635156),(434,2555838656236901012812690897838146),(436,101167217688724),(437,1035941177416278150),(438,1035945575865442438),(440,41377049154288389241751681801756319841),(441,2150150839503402615269437940580356),(443,11953954086055577944073),(447,55530505183240),(452,43985364631593),(453,1031445275443699845),(454,574474002033404895990906224809),(455,6788973832909150150729),(464,69826236555293),(467,19949194611138482535448580),(469,15053020595190753755202),(471,923326993851793540),(473,67627347927078),(474,932334193106534532),(476,463926292795170823),(477,986377388634980484),(478,9445795941160532385968),(479,119860593524899),(482,51132458672198),(484,53332152967199),(485,104465953792135),(486,314470321470447075263718572076),(490,1153052362061488304),(492,118761350340756),(495,121509860581509),(496,1121518367771648162),(500,8523489359),(501,8302003219252859125907),(503,314467601055266502029913276420),(504,38387453479846891496267846),(506,7933005284632488460420),(507,118210990350469),(508,10847149437785721061416),(509,1153045214162165920),(510,9445881502405955821775),(513,262474421489161487049996951556),(514,9445777913566272553133),(515,1787969188669833225),(521,6510190609),(523,1031439776878854237),(524,262472305868950137102397882384),(532,1031445275376517253),(533,1819524075560017961),(535,140204444541154),(538,10133602312),(542,53331213451281),(546,32038969473756370651242500),(547,7248191539),(553,7248191524),(565,314468808947915308548615094276),(570,564567156213756615689453699229),(571,53331616145439),(578,4899266567),(584,120960776175624),(589,8560320698775546396794),(591,1144032512986611838),(592,38387305874361406907129897),(594,441403896880578610),(595,55528894308371),(596,2555846082063747991168796903096350),(599,120411020026004),(601,1153061707239252158),(603,32039227741692998231252996),(606,564565947656925925179437277316),(618,127008090284167),(628,77380661416337725120069729),(632,6107619359),(639,1787965338030366724),(647,88255311515560969450618884),(648,139653010940118),(650,6778658893),(655,436899746759172127),(660,2150185501824428778409541666652164),(664,1751958533391613983),(674,990910679035838597),(678,53332421566534),(679,140204444410057),(681,69826370592791),(682,1017936126030790834),(689,127008962617545),(695,8707908163813708087502),(696,136904768684201),(697,138003474841748),(698,7969916785530357833863),(703,1017935026518900883),(706,127008962584740),(717,986407078804750471),(724,631418941461512557183219908808),(725,17614238560735380151424580822768017425),(728,140202833797270),(731,47831507435527),(732,123159664648288),(733,123616465476733269268643844),(737,1639370194458083372),(745,13503588686185123004494),(746,1648386740299874350),(755,8523409190731657134287),(765,120897083408414749952999442),(766,3800470679781305237513),(769,13503584172140067668006),(789,3959857188),(792,574473397017020715468198314121),(794,140754200338657),(796,140754200109240),(801,69826371084375),(802,140203236565190),(806,139654822838458),(807,4021845122763840700453),(808,574473397201488147408395337860),(809,1787969188669866002),(818,1013431426019033128),(819,572017632124198943),(820,1148544913740734662),(822,141304090280127),(823,1148555359436914878),(834,1031448572972048517),(838,1751936540138848260),(839,3394606278064476799036),(840,102266460979345),(841,1787965337157812228),(842,4899282964),(843,1751958533056086060),(844,1823994134176776196),(845,6778396717),(846,1842008532686258180),(847,14647106643979600633874),(849,3252489),(850,3318031),(851,3350799),(853,3252501),(854,108312969494662),(855,3318037),(856,3350805),(857,3252503),(858,25994340227052891329839108),(859,262470492037476332793191841836),(862,3219749),(863,3252517),(865,3350821),(867,3252519),(869,3350823),(870,1769972931565568044),(871,1787960941393371154),(872,1783483730447679532),(873,9408879935014238273736),(874,1819512527466643500),(875,1842030525603495980),(878,1176501089039917271056484411686916),(880,14352044320389790793794),(881,53332153065545),(882,14499618272979467206722),(883,8117540225481078906921),(885,8523472967),(886,549493036112404539),(888,4685950432362250092604),(889,3252549),(891,3318085),(893,76774907058785067677499444),(894,14563614787),(895,3252551),(896,3318087),(898,14942340130748496445506),(900,14610298737421724516418),(901,55528558764037),(902,69825498636367),(903,483359),(904,14647012054642255347716),(907,91816133959750),(908,8214690355266556165292224770646037),(909,1819524075560075305),(910,80273342496875),(912,756685010740740136),(914,1026900988382969956),(916,900800198816596040),(918,1335358),(922,1143994578694602878),(924,20937592543548922371114843538178031634),(925,963850593599782998),(926,20937551978733644519432122254462828588),(928,1035908187637710950),(929,1008886589873487968),(931,702640713217318928),(933,140204444541112),(934,657604719426961424),(937,125906229469332),(939,109960826789897),(942,5838807047),(946,14831853648),(947,1148538315999994054),(949,1564835),(956,13503584172140067930182),(958,92364815532055),(961,136901949825159),(966,80273342496798),(973,92367500271656),(976,136904097587350),(978,125908847091913),(980,9445746397716004708497),(981,454900949786730537),(982,1148545463630962895),(983,262472608247942957954071117868),(984,125909182521480),(985,9408852909568585605265),(986,1148541614803321039),(988,1148554808607236246),(990,32039854985043497655336991),(991,7674638256168252850309),(992,15053034108739421585474),(993,2150098844208105591415721020260358),(994,118209849376915),(995,8449545648294411444359),(996,123709958054086),(997,9408956488510449180792),(998,1116972980930379896),(999,463926291520200745),(1003,1117012568181407864),(1010,139649251729448),(1013,70126220694607953212260484),(1020,8188108845),(1026,9408839381171007447110),(1028,8523317279),(1030,756674559943704605),(1032,2048766033420227578026672261546020),(1034,92364815532040),(1036,252559716803036370987714134020),(1038,972890232944042131),(1040,1117016417478754424),(1046,10847144905045612494854),(1053,7248248891),(1059,88255274414892394825711620),(1063,15089756444153316786180),(1067,876597),(1073,3557064733),(1075,463922444504809545),(1076,104465954152598),(1077,8523595838),(1078,75566055071188231870718099),(1080,118761685328007),(1081,463922444504735766),(1082,6510329933),(1083,4026867729),(1084,1071984270166614182),(1085,1153061708313116883),(1086,4899127313),(1087,51682885394454),(1088,17614238573113873849913672600012554271),(1089,138003475005588),(1090,8523579452),(1091,86321663098932),(1093,972892981723308165),(1094,53332152991775),(1095,60480052568134),(1098,7047484998006233858196),(1099,127008023060630),(1100,1823994134915096582),(1101,123709152665801),(1102,4095636594410358423596),(1103,572024229798355023),(1106,436896997912944662),(1107,1026935627428962436),(1108,103366442524819),(1109,11073396765),(1110,120960776331412),(1111,55531914305541),(1112,140754200363233),(1113,16711753912),(1115,32947139744644019507281964),(1116,1071984270166769833),(1117,140200551743650),(1119,69521019982594984262156422),(1120,3557064723),(1121,9445804950009255952581),(1122,118761685811348),(1123,56627600588807),(1124,26575863854),(1125,454896551270359060),(1126,136904768676024),(1127,30226355566146062412652552),(1128,454903698095939622),(1129,972890232944042132),(1130,8188166197),(1131,70125667436419618410561556),(1132,963874785808662691),(1133,6789217068525882196125),(1134,8523579445),(1135,1044961022799585444),(1136,9408884439714115428528),(1137,1044953874564718728),(1139,572010484829143110),(1141,69825498677335),(1143,140203236532443),(1144,274854729019115366590001463342),(1145,1153061707238965410),(1146,393245),(1148,8523218975),(1149,495452589698629654),(1150,140754200354985),(1151,2150190453584585897409895756611588),(1152,115461875015701),(1153,16779067539),(1154,1040443),(1155,67627213692964),(1157,17114325164),(1158,5839044627),(1160,15905800284),(1162,56630687899667),(1164,8523710556),(1165,140204444549335),(1167,1153052362061512877),(1168,6376087612),(1169,1148555905367113890),(1170,434224),(1171,486444291670286381),(1172,1237000),(1173,5838725128),(1174,47833655091231),(1177,1143983580423725097),(1178,14026547292),(1179,40136872591401),(1180,16712007905),(1181,9408852906269715611783),(1182,1013431426019295304),(1183,2751643665),(1185,4686022489958167199788),(1186,53332622778385),(1188,1237012),(1191,68010047252095123510665352),(1192,17047216301),(1193,120960775856275),(1194,40135395975206),(1196,1116962534629744669),(1197,58830650515497),(1198,136901345706132),(1199,16845209692),(1201,572013783632502857),(1202,59380406452284),(1203,851279847053607069),(1204,14362534021),(1205,105016045437084),(1206,1122324),(1208,900812295524917382),(1209,828761849185280148),(1211,136901815607460),(1212,92368641007625),(1213,495452590436966473),(1214,136904567431383),(1215,8560329672983143260247),(1217,262465353659940037060821401609),(1219,507933),(1220,8523259935),(1222,968378385436033159),(1223,1220630),(1224,120960776290326),(1225,125909182669001),(1226,8449595189539579863188),(1227,123709488136340),(1228,14942191498763364876294),(1229,454892702174330888),(1230,70125372288514438923477063),(1231,756658069551235112),(1232,136904768561336),(1233,69825498636335),(1234,3556835333),(1235,1044961020785106964),(1236,15905841205),(1237,1148541614937571529),(1238,50581561843732),(1239,98410317651988),(1240,118761685827731),(1241,4899282966),(1242,3556950035),(1243,109957001838615),(1244,454892702174257172),(1245,3557007368),(1246,1117010915222388856),(1247,262470492037476336092465086468),(1248,17614096554156082120596519043035627536),(1249,109413756452999),(1250,314470321470415540720478142508),(1253,9445746394416463552672),(1256,9445746394417134690464),(1257,12818833502),(1258,123709958054038),(1259,463918595878494230),(1262,127008962560166),(1263,1040432680938946695),(1264,1324083581899038729),(1267,1031425481885761669),(1268,342313158729334790),(1270,9408852906269715611798),(1272,56631627399206),(1273,463926292795432998),(1274,8523538463),(1275,1144015472569794708),(1276,8523409190730717003911),(1277,6308945939),(1278,454917443333464069),(1280,1153061708312854707),(1281,58830785126470),(1282,8523726910),(1283,2751701009),(1285,126454307012669),(1286,109961632350269),(1287,1130533264211607716),(1288,69824827342879),(1289,125355601207437),(1290,6510329885),(1291,896315842521899142),(1293,8117513258868225384596),(1294,1819512527466668073),(1295,262473816140686350512724017158),(1296,140204444491960),(1299,7181492294),(1300,846777897163571333),(1303,140754200223928),(1304,8412688190593211465860),(1305,2751700997),(1306,53332488708127),(1307,66498668616648501276983430),(1308,8560302678878136615108),(1310,1035950524204638342),(1311,1116962534630105180),(1312,127008492937417),(1314,99515802632259),(1315,65289669037080275546341511),(1316,990910679371653277),(1317,9408812373322977894601),(1318,990910679371653253),(1319,139652338819167),(1320,1144034165945630846),(1321,8560194582591139094664),(1323,103366241099924),(1324,368657),(1326,876604),(1327,120960776290325),(1328,30528181174660752589791238),(1329,876636),(1331,990910129011859613),(1334,1148545463832068262),(1335,6174507067),(1336,69827176046639),(1338,1220616),(1339,103366241058964),(1340,990910128676315293),(1341,20251647521559262446026768),(1342,262470492148165809933201719312),(1344,122060220735638),(1346,4899495977),(1348,32038858743756181790359570),(1350,56629546868774),(1351,53331616145476),(1352,127558852305022),(1355,753709),(1357,753723),(1360,56631425687559),(1362,59380540940324),(1364,56631426293839),(1365,8523409190730717511876),(1367,59380540940356),(1369,8523702366),(1370,2576128491365168170659189658861612),(1371,884795),(1373,120960709066900),(1374,122408425186410819356295234),(1375,2576128491667288936085707345477676),(1376,69827176439887),(1377,22542538678277),(1379,4021845115616411033608),(1381,1148544913740734630),(1382,124809335308436),(1383,1148548761762906235),(1385,3221610527),(1387,8265123248501995831444),(1388,1148544913740710054),(1390,8523218991),(1391,38085074311363110877102110),(1392,74961592143371466978656376),(1394,1148548762098712766),(1395,972895731106521223),(1396,2150168177918503742550628840783876),(1397,122060220711062),(1398,91811972677640),(1399,123709085196444),(1400,55530236723205),(1401,56631627382820),(1402,75869282704328803736100958),(1403,6198813155830516449320),(1404,136904701567160),(1405,53332488675359),(1406,69825498677279),(1407,68916815471342982381764756),(1409,9187505472788638302376),(1411,25841275027464),(1412,807170154800736996879535226886),(1413,136903963369620),(1414,8523620381),(1415,2150190453584401461496005454520324),(1416,32040297616812779986280454),(1417,10939785276),(1419,8191322758101015797768),(1421,99515802632220),(1427,15436906723),(1430,65289669010057028514799751),(1431,26391030702085),(1433,8523726942),(1435,55531914502217),(1436,69521204589670402100478086),(1437,101167217819798),(1438,454896551270432809),(1439,15905554492),(1440,368681),(1442,120960977502356),(1443,7181320242),(1444,1044961022799421613),(1448,10847149439983603220486),(1449,1040424431178752087),(1450,98531513046213137300832328),(1452,56631426162767),(1453,140204444524728),(1455,118761685827734),(1458,120960776290373),(1459,8412679160296561352741),(1460,1071984268623061157),(1462,123709488013469),(1463,9445795942809799827632),(1464,262470492037476332791379714052),(1465,118761685827719),(1466,6510305367),(1467,9445746397715736633504),(1468,1126026915805282482),(1469,8523374642),(1470,120960776290437),(1471,4161085457),(1473,47832312832029),(1474,4899495944),(1475,990910678767476869),(1476,32038674249289998237229062),(1477,127008761307337),(1478,1153061709118496990),(1479,69825498636355),(1480,507957),(1481,5839020054),(1482,1153061707440578750),(1484,55529833930793),(1485,70126147096801536703266948),(1486,1031443076018151572),(1487,1062977070777835684),(1489,972895731106570390),(1490,1008926177124515936),(1491,140204444418249),(1492,262470492037476332790507159556),(1494,140754200355032),(1496,999917878962176135),(1499,8560050449808729710601),(1500,136904768757975),(1501,1148544912062988454),(1502,136901345706141),(1503,14314894102872073764880),(1504,8560262141533687939208),(1506,1031448024491565204),(1507,77380661308244735987212496),(1509,1031443075413737619),(1511,7248511029),(1512,6510272579),(1513,7563957791726800871560),(1514,13422321705),(1515,122060287959187),(1517,9150634525732254580777),(1519,1564725),(1520,9445881511201579065520),(1521,569519521424225367597751271558),(1523,8560302678878136598664),(1524,14831943733),(1525,1121523312151003272),(1527,140204444549304),(1528,55529901039657),(1529,69823362190029474413953174),(1530,144296507065823687013159030495050421387270),(1531,454892702778335252),(1532,1564849),(1533,5839069191),(1534,12752191651),(1535,29140078370836),(1536,490917101146767368),(1537,136904298913976),(1540,5838725140),(1541,125906699329705),(1542,119687567288493311217205314),(1545,9408965508355497230498),(1546,990907379897245829),(1547,51682885648415),(1548,69824827506719),(1550,1783483730783207455),(1551,124809201172684),(1554,454892702644117512),(1555,1450013),(1556,262474119257666047147497807878),(1557,3020234781),(1559,9445746397715199426717),(1561,589329282504707858800415850583),(1563,1153061709118496958),(1564,495452588557590569),(1566,896320791397974151),(1570,1013428127752904905),(1572,127006345175209),(1574,4026900521),(1575,8523210791),(1576,104465551376407),(1577,97867675459607),(1580,1035947774888738918),(1581,40135395975204),(1582,137454121795765),(1587,1044961020786090148),(1588,981897982156013608),(1589,10847149439983603220503),(1590,67623992074276),(1591,3557138452),(1592,1819512527668027438),(1593,92369446215720),(1594,50581561843748),(1595,119860593524766),(1597,507963),(1598,123151745474580),(1600,69827176136751),(1602,10847149441632870662150),(1604,14462711280079942778886),(1605,981897982155915292),(1606,8264902534729476866100),(1607,454903698095988777),(1609,127005741097110),(1611,109959686316104),(1614,123153825923159),(1617,1116958684795887703),(1618,136903627669652),(1619,1116962534630088791),(1620,139653009899607),(1621,428359293447726618612752400430),(1626,136903627415685),(1628,47833655009297),(1630,125907840344228),(1631,9408956494009484279928),(1632,9194627103),(1633,7342632901535245418628),(1634,463924642386616327),(1638,262474421489161483201370275844),(1639,32988905766917),(1640,436889300727111688),(1641,633893310308999296356407574662),(1642,9408884439714182652111),(1643,127007486189734),(1646,139654620708924),(1647,75566055071195379099197597),(1649,1819557060908818473),(1650,756658070088245288),(1653,314468809833471633322033012780),(1654,109959686193212),(1655,29140413947945),(1657,70125372315538792245166215),(1658,4899110929),(1659,138001461330070),(1660,124807321944214),(1662,17181909193),(1664,436900845800972297),(1666,1117002666804060180),(1667,5838905363),(1668,123709890871459),(1670,8560320698775479451781),(1671,14905446626656480796713),(1673,32989308690452),(1675,9150292207624044707960),(1676,136904701452472),(1677,125908712800453),(1678,136347495620616),(1679,1116958684124618793),(1680,47833655304213),(1681,51683154124822),(1682,69825095983126),(1684,123153825923132),(1685,1117002668415320073),(1686,17114554531),(1689,657599221734236180),(1690,810733704968315012),(1691,65894242622850078675615876),(1694,8523210793),(1695,56631627620431),(1696,8265123243003834048608),(1697,1153052362329948209),(1699,104465953087511),(1700,3557105669),(1701,1062977069368344687),(1703,10847149437785721085992),(1704,11953940563712092479558),(1705,1842008535035191302),(1707,14942159966418409422854),(1711,450407795049955357),(1712,463918595274473513),(1713,123151745474568),(1714,1008859098928193577),(1716,8560262142083443753095),(1717,119860794826885),(1718,328801257114370053),(1719,56631157776391),(1720,60480052453383),(1722,10883907802547263520774),(1723,8781505959233355628593),(1724,1062975421308903557),(1725,32038674262801896899411984),(1727,9150233644883486949449),(1728,9408852905719624179910),(1729,968382232652865668),(1732,314468810017979606455774847022),(1738,123314344747336098625716290),(1740,118207835963539),(1741,67103352950414751847989380),(1742,657599221734563900),(1744,532373460936253588940776022109),(1747,53332152672285),(1749,269902968640626434001976442908),(1750,657599221734563903),(1752,127007083225174),(1753,7969660028117345337381),(1754,129757943210147),(1755,8486515704233505390726),(1756,1148540514956050595),(1757,1035942826683719814),(1759,1013428677508628637),(1760,7748515315999771992157),(1762,8302030208960289603637),(1763,657599221734236168)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2733141 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9da125c2dd0dad 0x25ac5814447888e 0xae2224c78312a2 0xb64226c6e70972) (w 0x101c45287088963 0xd6225ac0d5020a 0x147429084b90816 0x130e0f2803a86b3)) (q (w 0x324420848d0961 0x2b342178ca889ef 0x9ec25c832501a2 0xb640b08c750f56) (w 0x32427b88331082 0x16e41548af8885f 0x1f74154874b1096 0x17d41c6442f885e))) (q (q (w 0x330a1c6c19b0af2 0x82c45c8a570182 0x324c62482650bea 0x3fc4fa883289ef) (w 0x13dc0eb80570646 0x3946498793071a 0x18dc13287bb0336 0xbb4153874b1096)) (q (w 0x26cc41244fb8b12 0x1f742c480ef1342 0x10bc01d82a709f6 0x3ac071874289f7) (w 0x994153836913be 0x10be217803b09f6 0x24e227dc79b0fb5 0x287a217c42f0b12)))) (q (q (q (w 0x13f616c830b05ee 0x35434c83551721 0x1fe45fd84fd01b6 0xdc62ed837089fb) (w 0x1dc4cd84851031 0x43406a80db0a37 0x2d9c67e882300ee 0x15843ed88351006)) (q (w 0xbb401d88fd0192 0x14b65d6848d0b12 0x22722a0c2d90571 0x53c3fc862b1582) (w 0xec31e8d3d02c2 0x152467e88268a93 0xbb429680c90ac2 0x10aa2acc589085e))) (q (q (w 0x42c34a80b91aae 0x15245fd880b109a 0x15642a4c0770076 0x33f427e87d88ab3) (w 0x3243f187d50fbe 0xec296863d11fa 0x15842ac858905da 0x1624176842f0192)) (q (w 0x269428d452d8a5a 0x129c67e883100ee 0x1f9c429881f02c2 0xec47e80c90ac2) (w 0x13a4296858905da 0x10bc2c4852d1522 0x13a61ef8b7c894f 0x4e13280e90025))))) (q (q (q (q (w 0x15c416183230719 0x129c2c4826501ca 0xb0e154819b0f8a 0xec1c6c9890f1d) (w 0x162441188cd054e 0x36c5cc851a8a5b 0x1dc0b0810d01aa 0xec4c487950a37)) (q (w 0x10bc064856103ca 0x15664c4878683cb 0x79446682a70076 0x130a0f2c52d0b12) (w 0x79441a87db0a36 0x14b421780c90ac2 0x32c0cb889483cb 0x75c02b87eb01c6))) (q (q (w 0xb0c31b87b709ee 0x9940728c491926 0x129c21785890076 0x1e42065c19b0552) (w 0xaa40658989119a 0x2d4c065c1e50b12 0x13f43ef40e5885e 0x3943ea863d0fc6)) (q (w 0x9bc06485610a92 0x26243c7842f0196 0x236c0b7837081cb 0x10bc0648013177a) (w 0x1624153826503be 0x119450a8771032f 0xec065842f09ca 0x277c58d41df81ca)))) (q (q (q (w 0x250a0f2c26506d2 0x1fe40f280ef114a 0x18f427285610eee 0xa9c0ef8197142a) (w 0x119427280e50076 0x32e21780c90196 0x39606582a71a31 0x13546d881190111)) (q (w 0x129c217846506ba 0x16244d082a90932 0x3940c9803a832f 0x25fa0cbc0cb032e) (w 0x10bc0cb85890346 0x65c2c4897e8347 0x8640fc41df885e 0x30c1748099058e))) (q (q (w 0x12bc067409981c2 0x17fc2fb80210132 0x266221841b0862 0x10bc0cb84e506b1) (w 0xe6c0338a750196 0x61c18e8af50132 0xa340448335065e 0x6840558291052a)) (q (w 0x3240d181df02a6 0xaa424c80e5094e 0x139406585891342 0x1f9a044c197085e) (w 0xa9c01d85710962 0x32442985890c6e 0x26604484a70d06 0x115c22a844f0df5)))))) (q (q (q (q (q (w 0x9bc009895d0892 0xc0d3862f0192 0x129c3418089091a 0x18ac56f40138132) (w 0x2e44188892b047e 0xec16c81611682 0x20c441f80770026 0x214c4308499091a)) (q (w 0x1a0c04480990192 0x25a40454013894e 0x2fac5f9825700ae 0xc24c848d03a2) (w 0x26431785891522 0x22400987e70336 0x348a009c4a70d06 0x179c57f408989ba))) (q (q (w 0x123422d408b8996 0x13a45184099887e 0x5c1ef85448157 0x32656186988187) (w 0x2352065c441036d 0x5c69b40cf920e 0x65e16f877281cb 0x1dca072c01d01c9)) (q (w 0x1c44d241a3961a 0x77e155803a836f 0x33420f2c6910f7d 0x1932146c74f12f2) (w 0x346c22d42ab857a 0xb0e31d8910857b 0x26d2163cdc10075 0xeac384869d09fe)))) (q (q (q (w 0x3dc02f42e989d6 0x31a21acc9fb00bf 0x122c26b84cf1496 0x28a401d4371887e) (w 0x1c406d8108885f 0x14e428486648893 0x226436a444f8a6e 0x1e1c26d806888af)) (q (w 0x31a42818532894f 0xfec227841d0cca 0x2462768090889f 0x13fc08382210129) (w 0x256038806d080e 0x1b453c82e90075 0xde41be8af1064a 0xf1425c85191aa2))) (q (q (w 0x42c01784fe8443 0x88404a837b021a 0x1c243de86a70dde 0x2561e283ab0dc2) (w 0x1f8c3ea84770976 0x8861a0828d014e 0x1e1a0a6c14d06a9 0x13143b442218442)) (q (w 0x267c3ed42218442 0x2bda110c3410442 0x284c05742e981ce 0x29453b80cd12e2) (w 0xb6410d803b110e 0x1adc11e82c918e6 0x2a6c54b87bd0d1e 0x13843ed836306ce))))) (q (q (q (q (w 0x1034208878715f6 0x884291851d0816 0xd043f187d5051a 0x104402340a586de) (w 0x2a43b480950a46 0xa3405380a50fc2 0xd0444687db08ee 0x1384052c7d50fc6)) (q (w 0x147425d80a48437 0xd62052c7870436 0x352c447421b89ce 0x8861a083850702) (w 0xea146c58b11c1 0x3a401d435996da 0xd8e63982d901d3 0x1f6a1b3c2d91359))) (q (q (w 0x142c2d443819812 0x9a401d4385876e 0x41c25a810a84d3 0x12be25d851c878b) (w 0x14bc28383810f0d 0x2bbc22743818d0e 0x20343f386870702 0x12d63b480d90cca)) (q (w 0x31b226ac0d918dd 0x6f418888d503fa 0xb7c64544e985aa 0x74c14081d689ef) (w 0xb9e173803a89fb 0xea0bdc17b0075 0xa1c01d416f82de 0x1466434803a850f)))) (q (q (q (w 0xea142c2850075 0xa2401d42a7854e 0x3b613780ec8513 0xea071c0e30075) (w 0x3ac01d427f84fe 0xa06140803a81d7 0xea0bac1750075 0x99401d42a5854a)) (q (w 0x99e133803a84cb 0xea172c2e50075 0x5f401d417782ee 0x6060c0803a82fb) (w 0x60a156c26f0559 0x9bc0c3418384de 0x6261378188830f 0xea296c9770075))) (q (q (w 0x257401d453392ce 0xbb6176803a8a6f 0xea29cc9730075 0x27dc01d4545912a) (w 0x15b653c803a8a93 0xea2b8ca770075 0x236c01d45839116 0x163e58d803a8b13)) (q (w 0xea2c8c7830075 0x291401d459d94ce 0x16ce526803a8b53 0xea2dac26f1735) (w 0x1d4c01d43f787ee 0x176651b803a8b97 0xea2edca170075 0x302c01d45e1982a))))))) (q (q (q (q (q (q (w 0xcde19b803a8bc7 0xea23ac4750075 0x368401d45ed9af2 0x17ce1378d348be3) (w 0xea130c2610075 0x9f401d45ff98ba 0x18b6454803a84fb 0x15d225ec26f0979)) (q (w 0xda401d457584de 0x18be5a4803a86d3 0xac22cdc26f0b35 0x279c01d42b184de) (w 0x336066803a8d1f 0x18c2350cb3b0075 0x8ec01d463184de 0x9be13786508477))) (q (q (w 0xea328ca490075 0xf442af403b89fa 0x307a27ec5c50c16 0xa221eac57907aa) (w 0x145435b46a78592 0x99c17282888d73 0x122421f82bc84cf 0x92e167824a857b)) (q (w 0x8b621f848b0459 0x1eca172cb871a2d 0x292a266c503099a 0x26aa364c43f0916) (w 0x20243ca46df8a0e 0x1bd63bb82df0dd3 0x11f40e581c30609 0x17341ce83930c0a)))) (q (q (q (w 0x1e1c330832f0b4a 0xbe42de844d18ee 0x136c16c886b0372 0x311424787950c7a) (w 0x20242808507087e 0xbbc38b82a28387 0x70c429885b0616 0xd041ae842305b2)) (q (w 0x3fc1f5826d0a0e 0x7c1308bd71362 0x2df20e1c7a5091e 0x366a0e5c43f091e) (w 0x21ac40484db03ea 0x1e3436f873505f2 0x123c21f8ae70396 0x2cb45af41c38386))) (q (q (w 0x134400f83ea8397 0x10fc62242618386 0x18f427b865a860b 0x5c18f8d8114a2) (w 0x984182801d1a12 0x12e426584d109a6 0x36aa0e1c43f0386 0x98644281b91242)) (q (w 0x19e2182c201124d 0x130a1f5c6470a16 0x56c6004423819a 0x17142cb855688fb) (w 0x84c0c143318662 0x181625c89ac891f 0x2354330c3cf0b85 0x1eba36fc2d90cb6))))) (q (q (q (q (w 0x1ccc36f46fb957a 0x1c1e56086b68dbf 0x1c4e2cf81770abd 0x1c5e2cb8d6b0739) (w 0x18ac0fb81610cc1 0xf4c26c466183ba 0x2e74068896c8e3f 0xf4c21684d90882)) (q (w 0x165c19983990726 0x2e740628b7887a7 0x158c26c8441095a 0x1194047836d0b0a) (w 0x269a062c51707a6 0x12b606885970666 0xaec46b456380ba 0x165c19980c50ac6))) (q (q (w 0x22ac2c240c58972 0xf4c3ba808f06da 0x18c45ce42bb818a 0xd61998085006a) (w 0x2f2c2b1c0d1134d 0xaec3d88035063e 0xf4c2cb833302ae 0x13644558cbc8577)) (q (w 0xd42f98a810956 0x70c3ba805d0b2e 0x2a021e9c0c50576 0x212a2c2c05d0182) (w 0x17ac2fb83eb0742 0xeec01f855f0b7a 0xe7438f84ab0b0a 0x1740e1877507a6)))) (q (q (q (w 0xccc0ab80c50576 0x364302403f8b2e 0x1a2467e405d85c6 0xcc43d884d8818b) (w 0x2e74137862100fe 0xfc00882b10b36 0x3b201fc5970666 0x118c31084431a1a)) (q (w 0x165c199803f08b6 0x1fc5e0801c807f 0x11042da83210662 0x116c1c589530c42) (w 0xfc2cb833302ae 0xc8420d87c684df 0x55c22180e50b6a 0xa62158c5970666))) (q (q (w 0x1d0a14cc01d0836 0x2e7406880e111ae 0xa6426984b90562 0xfc13784d7099e) (w 0x1c5a15dc3330b2e 0x9bc26782bb006a 0xd62cb8333007e 0x39414c83370769)) (q (w 0x234c5ce80cb0c42 0x9f42cb815701d2 0x136201fc333006a 0xc841c9845b085a) (w 0x165c0ab831f075e 0xfc199803504fa 0xa642128d68807f 0xcdc310858284df)))))) (q (q (q (q (q (w 0xccc137803e8533 0xfe2cb80350532 0x148c3ad80090fb9 0x2e7406889930816) (w 0xeec6b484310972 0x9f40ab85970532 0x1104199803508b6 0x17e401d426f807e)) (q (w 0x16c032826f0e26 0x55c14c83bb1ad2 0xfc2208b9d04fa 0xd61998597006a) (w 0x34401a896d0731 0x165c01f8441173a 0x3a44ca40358666 0x16e2b18282807f))) (q (q (w 0x12e42cb83330882 0x155a137c40b0a46 0x35ac60f88df091e 0x10942cb833304de) (w 0xc84163426f8836 0x10946b5801d0042 0x243b442998836 0x3440748747098a)) (q (w 0x12e41378299168a 0x102c19981570a46 0x34420b426f8862 0x165c16c89a718ea) (w 0xaee0ac82998666 0x16a171c26f02ee 0x17e40ec82a50eca 0x102c2cb82e30abe)))) (q (q (q (w 0xd4199826f0722 0x110c22080e480b7 0xa0c267877484df 0x269c171c0d101b2) (w 0xe862cb83330717 0x106c137805b174a 0xf4e01a8495084a 0x1c4c2fc82a503b1)) (q (w 0x165c19983d302ee 0x1dd21c8c0350722 0x2e94503803f807e 0x16c3ee84310eb6) (w 0x1254212841b04de 0x165c199838b006a 0x106c137805b174a 0xe4401a8495084a))) (q (q (w 0xd424a83a080b7 0x194613803a8717 0x38c3a1807f072e 0x165c19982830bc2) (w 0x197201dc035092a 0xec25c84550d4e 0x1c4c2de803500b6 0x5dc46f86230666)) (q (w 0xe2c01f85970716 0x323201dc035092a 0xd424a854301d2 0x19603f8cf2807f) (w 0xa0c2f080e3076a 0x32f45d2803f011e 0x165c199815702ee 0xec01a849500b6))))) (q (q (q (q (w 0x150c6af8774807f 0xd424a848b1066 0x3841da408f834e 0x1940ab808f01ce) (w 0x196199859700b6 0x16f40328be90505 0xccc65e855f174a 0x125401f803b0b2e)) (q (w 0xa6401f403b806a 0x5da01dc03b02b2 0x237c19886850562 0x165c01d86210882) (w 0x3bc15688be8077 0xe5c5c5834108e2 0x18c419880e50022 0x188422184410b6a))) (q (q (w 0x165c1998157086e 0x122c419805b0932 0xee01a84950076 0x3024419403f8576) (w 0x122c01d82e30f26 0xa8a01dc035092a 0x1661cb805900ae 0x165c19989a90abd)) (q (w 0x33041cb4065807e 0x22ec34083ff0f26 0x2e94032884b0bba 0x157c30d85c70076) (w 0x55c01f8cbd11be 0x20cc02d85970666 0xee01a84950916 0x122c41980671ac5)))) (q (q (q (w 0x30f201fc035092a 0x186c24d406380c6 0x201406386810bb2 0x18c1b68a3d0bba) (w 0x210c01f83970682 0x55c06682651176 0x20cc02d85970666 0xec01a84950916)) (q (w 0x171c0be855e807f 0x165c01d803f00cb 0x122c2dc403b8666 0xd424a803b1096) (w 0xfe22082b08077 0xb640ac8b3f0abd 0x12e42cb83330532 0x2cca047c0350896))) (q (q (w 0x16f430085cd149e 0x1972063c4b91232 0x15c42de80e58592 0x12e406380030abe) (w 0x2443c840c78d16 0x126424580c68533 0x115401d805b092a 0xccc2cb808f006a)) (q (w 0x63437f88c8818f 0x2b942e6856916aa 0xb0c2ff42ad8a76 0xf9c26d82ad0aae) (w 0x1f6c41b85230a3a 0x257c2ff42ad819a 0x23c01a844b0972 0x3942b842b18b7a)))))))) (q (q (q (q (q (q (q (w 0x23c22a82b10aa2 0x3962de80350972 0x147426d899d1009 0x136c57242b19416) (w 0x133c60f85dd0a3a 0x197432b82b109ae 0x267439e42b18972 0x2a5c55483c709ba)) (q (w 0x298c3cb85230a3a 0x12e429d865f15f6 0xab407285570562 0x19445d844b0972) (w 0x3340ab83330b2e 0x6fc22a85cb0916 0x31c01d808f06de 0x23e01a849900b6))) (q (q (w 0x1b5a02cc06300b1 0xb841d583cd1872 0x24640dc84bb0982 0x20e441b87db03ee) (w 0x304c00181bf11ce 0xe5c1a08a3d0802 0xf8c5c58011006e 0xfc0bc85bd0b8e)) (q (w 0xcc430e843704de 0x2b3414188df0aae 0x165c1998157095a 0x16c01a84990916) (w 0x281201bc08f0076 0x144402a84090b9a 0xbbc45d83970006 0x9bc190805906b6)))) (q (q (q (w 0x237c19883370886 0x12540ab8acd0506 0x165c032808f00b6 0x122c01b82650666) (w 0x43c001403f806a 0x1462063c2ef1176 0x55c14080c71292 0x122c199859700ca)) (q (w 0xdc01d803f01a2 0x28543c040c7806a 0xbbc45d8a4f10d6 0x31c46f832300b2) (w 0xfc07480e301d6 0xec01b806504ca 0x165c199815700b6 0x19ea01ac0350916))) (q (q (w 0x328c41e40379176 0xfe16c84468077 0x166059875d1aa5 0x16e6b88d750321) (w 0x1e1a032c14d0615 0x80432c860f182e 0x3963878786818f 0x87c4cc80c70daa)) (q (w 0x23d416f830b17f6 0x1f644fd87d50fc6 0x10fc4c840c78ed2 0x43e33280ef0912) (w 0x83c07580e70969 0x31a408080ff0e42 0x260a0a6c4890a0a 0x23d454b810b043e))))) (q (q (q (q (w 0x117425c8a9b130e 0x1f643ea87e301a6 0x122421f80d10386 0x20c43e874e82f3) (w 0x41c20e81790ed2 0x12240e187d901de 0x2642087c14d021e 0x10fc077810f0996)) (q (w 0x5364ea810f8912 0x43c2d882c50fcd 0x43e0a6878709b6 0x107c04185090fc9) (w 0xdca0a6c10f0fb6 0x1f543f18c73152e 0x1f9a0bcc76905a6 0x27d425c81918f6a))) (q (q (w 0x302406b80d302f2 0x43c3ed814d0ed2 0x1a1c5ca40d38f0e 0x131c25f8cea829b) (w 0xbbc0a687e7110a 0x31cc47a830b048a 0x1da41f187d50fc6 0x642069c0d30e9e)) (q (w 0x1f6c06984d30f36 0x43c27d40d3821e 0xd1c5b2837882f3 0x31a413788ef0fc2) (w 0x34c332840b084e 0x43c3ed81790fce 0x50465c874e8323 0x136c063820f8f0e)))) (q (q (q (w 0x1f6c3ec81910a5e 0x113c0698665021e 0x6460bc87e70d0e 0x31a412880d10701) (w 0x64421689ab0a06 0x34c33281790fce 0xd1c48a805a81a7 0x19fc2e685d70fc2)) (q (w 0x136c3cd87e70d0e 0xc2c177821f018e 0x1f543b48c7311ea 0x1f6c06984950fb2) (w 0x2f4c634405b821e 0x19c4bc84cd0282 0x8f43f2814d102a 0x1f6c06984950fb2))) (q (q (w 0xc44177805b021e 0x129c47940c78616 0x45436987e1068e 0x11d40be87a30d0e) (w 0x16c26987d9041e 0xb240698571092a 0x1f6c06382d906c6 0x43c3ed87e5021e)) (q (w 0x27ec02f878680b7 0x1f743f184e30dc6 0x9c427405f80b6 0x12ec1d5877d08e6) (w 0x1f8c4fd851d10ea 0x17c02d87dd0faa 0x31e0be828880bf 0x16c3ee8ce500bd)))))) (q (q (q (q (q (w 0x34e207824880bf 0x43e02d83270fb9 0x196c3e0847715bd 0x1b5c3d782d911aa) (w 0x4ac0b54115843e 0x19bc06d80d50fc2 0x184431d812104ee 0x1b4426d86bf022a)) (q (w 0x1f9c3ea87e30f5e 0xb64188821f05de 0x4563ee84e91722 0x2e7405b812b0fbd) (w 0x3bc1748721004e 0x8b45408bb10fc2 0x10fc3ea87e31482 0x5e602f87db0916))) (q (q (w 0x148443a80d303c5 0x1f640bc84db095e 0x39434b81150db2 0x2e44188821f09d2) (w 0x1f8c16c810f0ed2 0x34e02d87dd0faa 0x12ec10089050e0d 0x235464083110982)) (q (w 0x39631e82d9110a 0x34a087c4df095d 0xc9421e40d38ab2 0x1f742ce856d0fb2) (w 0x45602f87db00b6 0x1f6408080a5090d 0xb9c45d866e82f3 0x1ab42148571164e)))) (q (q (q (w 0x21b42ff81790776 0xedc1d886470a16 0x10fc02d87dd0f46 0x17c3ed856d01d2) (w 0x179414a8d7682f3 0x121c18888bb0146 0x29416482e70a66 0x10c6348571050e)) (q (w 0x1f7421f87a30676 0x1f6413280e900b6 0x64602f87db0ada 0x1e8c0c88d83090d) (w 0x17c3ed856d087e 0x1f6402d87dd014a 0x88c07a8b088323 0x1bfc36b810b043a))) (q (q (w 0xeac3ef83750d36 0x12ec04a87bd0e12 0x147443a85211a36 0x11dc0c884db0a1a) (w 0x1f6c2b681790e1e 0x2443f380d300be 0x1f5402d87dd0f0e 0x25605387d90fc6)) (q (w 0x15c4149817b0451 0x28c39085330b12 0x121c20480ff0202 0x143421085dd014a) (w 0x25426b84cf18d2 0x1f6c074843f0f46 0x1f9c069826500be 0x16c3ee87870122))))) (q (q (q (q (w 0x2563ec87e30faa 0x45402d87650fb9 0x1f6404a874f082a 0x25602d87dd01a6) (w 0x1f9c04a83710b39 0x1f543f187870122 0x1f74069805f0fb6 0xf9c50a405f80b6)) (q (w 0x196c31f85230152 0x1da46398095898a 0x16c3ee87d500be 0x17e1658d1280b7) (w 0x2812052c4070219 0xeca053c5d105ee 0x11a069ca71043a 0x3162023c4e109d6))) (q (q (w 0x11aa08ac7d70026 0x13d41f841799a92 0xd520bdc3e90b9e 0x178c02d41918ff2) (w 0x1ebc23b888083c7 0x876037810c841f 0x2b72114c8c702f1 0xeac032824b14e2)) (q (w 0x18f4209810f0e0a 0x7660ec805a80cb 0xa120bbc17700b5 0x171c303422d8c3e) (w 0x7560ea805a848b 0x2272067c161019d 0x87c002428387e6 0xc44024830b09aa)))) (q (q (q (w 0x36416b810d020e 0x40e24a81028093 0x2aba14ac2a71441 0x982091c5bf0246) (w 0x21ac2e885cf1b12 0x2ff2130c63d0cc6 0x35c25b42ad8ed6 0x2443c740d78d2a)) (q (w 0x140428283be8563 0x16f40fa81b88577 0xb0e39a831d1b6a 0x346c171c76b0299) (w 0xb0e161831d1a5a 0xaec49b83410f91 0x166402d83250672 0x70c394831d0586))) (q (q (w 0xb0e3438bc68577 0x1cd418e81f51625 0x122419f84d10586 0xaee0e182bb114e) (w 0x54c0aa876b11b1 0x130a15dc2bb063a 0x2edc1bd42e98f9e 0xd043a6893700b6)) (q (w 0xc94191857b087a 0x1d0c18e81530d5a 0x2fc426143318576 0x1ca4198858d00b6) (w 0x1d0c39283251b62 0x12ba199c31d0576 0x1b6c37283379242 0x5a40fa83110492))))))) (q (q (q (q (q (q (w 0x1ca41a2843d0673 0x14f418e83130e3a 0x2abc2df8af3040a 0x1d0419282bb0e86) (w 0x36e423f43638e4a 0x8f403282210fa2 0x7d455483110672 0x16fc1b1832f0916)) (q (w 0xba455782050b7a 0xccc3a0853d15e6 0xc7419283130e3a 0x10fc39282bb0e86) (w 0x43c55a42218e76 0x18f4272810f9582 0x1c7410d878485d3 0xaec3a1836f0442))) (q (q (w 0x314c4d94333863a 0x1ca40a981550e5a 0xcce18e83330673 0xd8e0a9815518a1) (w 0x1ca429e834506c9 0x74c2c685a50e82 0xd8c044810b00ce 0x80410f85bf05d2)) (q (w 0xc444b282ef047a 0xc4c38e81f50e5a 0xc740a986ad064a 0x88415d87430e4a) (w 0xcc2110c33300b6 0xc740ab87290b02 0x7d418e42e98442 0x101c550810a8663)))) (q (q (q (w 0x12ec1d587090d3a 0x183432e83450982 0x35406d83310cb2 0x1ca417487410b7a) (w 0xaec3a1822102ae 0xc7438e8313064a 0x28742e5805a8663 0x18341a287050622)) (q (w 0x20ec32c84c10976 0xcc414482c90cba 0x1d0406881550b7a 0x8840ab872905d2) (w 0x1ab418e82bb0e86 0x55638e8313064a 0x88418e81570671 0x5546da859900b6))) (q (q (w 0x74a0aac31d0442 0x16c2cc825712da 0x10f43a681530d2a 0x55c39486ad064a) (w 0xaec3a18221063a 0x169402d415582aa 0x886261874282af 0x30a098c5070261)) (q (w 0x12544e540c381ce 0xba60e18db68577 0x79218ec68706ad 0x16b445b41e5802a) (w 0xcce0aa85f08663 0xaca19cc5af11e1 0xc544df42b38b5a 0x34e11180d2868b))))) (q (q (q (q (w 0x5ea111c63d1901 0x70c045417b869a 0x12e29e804a8117 0x8b2104c2090899) (w 0x4fe30f8539027e 0x16a116c5a300b5 0x5c402d425384a6 0x5be0b7805a82e3)) (q (w 0x16a1a6c5a700b5 0x161c02d43578b32 0xde62cf805a86e3 0x16a1c0c58d00b5) (w 0xaa402d438b8b26 0x95e12b805a8553 0x16a126c24d00b5 0x20402d4087810e))) (q (q (w 0x1fe03f805a8103 0x16a0bac17500b5 0x73402d42a5854a 0x71e0e3805a839b) (w 0x16a0cac19500b5 0x66c02d419d833a 0x5ce0b9805a8337 0x16a042c08500b5)) (q (w 0x66402d41bb8376 0x77e0ef805a8333 0x16a0e8c1d100b5 0x75c02d41cf839e) (w 0x16e0e9805a83af 0x6120d2c1a70349 0x69c0c14185834e 0x61e0d381868307)))) (q (q (q (w 0x1ce2046c1a70119 0xb1439a41a78b5e 0x12e428e8ba483a7 0x121c55d899709b6) (w 0x42c34a80ef01a2 0xebc190831f02aa 0xd5c03b83b50776 0x6e2162c5970e52)) (q (w 0x28d21c8c2e108fa 0x5dc2ad43978976 0x1044023851c8743 0x1cd432287410a46) (w 0xc7c189871d15fa 0x13da023c3330f1a 0xc7439a81b906b2 0xeec1d780470e86))) (q (q (w 0x155c2de862f076a 0x11e162832302aa 0x155c2ad82130305 0x55419180470307) (w 0xc7c3e44047858a 0x21ac3a184db0763 0x4be3c68dad025e 0x43408380f1080d)) (q (w 0x12ec384846101a2 0x11dc28e88750972 0xc840aa83130e3a 0x2b3c46a43b38f1a) (w 0x171c48588f30bd2 0xecc26d856f0b7a 0xed41dd812f0e6a 0xc8c0aa82c50742)))))) (q (q (q (q (q (w 0x5cc63343b3808e 0x5540978735063a 0xecc3a18047058a 0x11c01a8728808f) (w 0x4be0cd857a808f 0x5ce0aa8a751189 0x21e0ab808714a5 0x122c1cc806702e5)) (q (w 0xc7c0aa872902ae 0xb161ab855a82e7 0x1f3411681bb0c65 0x55416388ea8767) (w 0x2921dbc1510642 0x173c230870901a2 0x23ac0a784b90982 0xd1c2a683b71182))) (q (q (w 0x1d0c39a89a10e52 0x1cec1d986890d06 0x1c7418981bb119a 0x454190815902aa) (w 0x5441d783b50776 0x1ae2052c7cd045a 0x1c94334874102d2 0x117c230849d011e)) (q (w 0x138c26e80a90b1e 0x2a6c54b851d0a46 0xc7c191871d0626 0x11940aa8321058e) (w 0x83c56f408f8e86 0x87c63a862b0982 0x6240fd830b0622 0x56416c871d0626)))) (q (q (q (w 0x127408d845a8153 0x55439480a9008e 0xb643a1832102b2 0x97456f40a982a2) (w 0xc44185821b0482 0x21c39d874d0242 0x6240c381fb02e6 0x1c74054836f006a)) (q (w 0x54418f815902aa 0x21e16c865f0e86 0x9ea054ca010535 0xfa08acc751202) (w 0x15742de8bcf1202 0x1e3208ac11502b2 0xd5c1d0411b95fa 0x61e46e873482e7))) (q (q (w 0x156a0c4c5950305 0xc7c2bb415182a2 0x1cd419185d71522 0x61e48d81868377) (w 0x55404c84b9045a 0x26425c81868483 0x1a54394418782aa 0x34412081870b42)) (q (w 0x14a20c3c155194a 0x323c612862b009e 0x90603b816111a2 0x16040d988ff0e81) (w 0x60c17082d104e6 0x3541208725022a 0xc4c03b86951366 0x10fc19181550e3a))))) (q (q (q (q (w 0x1c5417f41839a92 0xcac4f486f300e6 0x29043a087cf118e 0x16fc32a851d09b6) (w 0x1c94226820902c2 0x60c39480350916 0xe040dd41839a92 0x3542608ba88413)) (q (w 0x2aa44578a1f0142 0x8243a0853d0096 0xc44185821f066e 0x1cd404382c50e4a) (w 0x145c16c818301ca 0xc8c0aa871d0626 0x36fc25e4183830e 0x12240e1843f13da))) (q (q (w 0x61c6ce8734830f 0x10fc1918155022a 0x60e16c81830e86 0x3b4011805d08c5) (w 0x344699405d82aa 0x55402e84d308c6 0x1cea02ec1830e76 0x2ba2076c1831a66)) (q (w 0x1a43098343166e 0x1d343d484db08de 0xc4c07b84f110fa 0x61e0c1873b0e3a) (w 0x219c0a989dd0e81 0x55408a84370642 0xb6424a87290646 0x54e02e81830e76)))) (q (q (q (w 0x54c39281870f19 0x1ca4669853509b6 0x36401180db092a 0x54e02e818301da) (w 0x5043a68cb90f19 0x7dc563862a830f 0x296443b872506e6 0x9bc3a6811500ea)) (q (w 0x102c20e84270866 0xc8c0aa871d0626 0x35406d84950e52 0x60c39d82d901da) (w 0x984184426f80ba 0x22140dc83cf06aa 0xd5c2ab426185b2 0x814100872518b6))) (q (q (w 0xf3c38c82610ff2 0x18f444281b90b7a 0x9bc0a986870e6a 0x36401182d9030e) (w 0x55438e831301da 0x125439485170646 0x37140c1873b00ba 0x298430b80528047)) (q (w 0x2c3c090405384ea 0x5846a48b4113e6 0x174459872880bb 0x1c7418981890e4a) (w 0x60c39d832302aa 0xfe2076c0130e82 0x148420683ab0d96 0x1cd427288eb0982))))))))) (q (q (q (q (q (q (q (q (w 0x1ca41a3854d17de 0xc4c076822d1342 0x1d0401187430e3a 0xaa40c1873b0026) (w 0x1ca424c844c81db 0x3b40c4872500ba 0x1c7418980130e82 0x60c39d832302aa)) (q (w 0x1984464405d85b2 0x35434c8693143a 0x1d746a487330f86 0xd22076c2d900b2) (w 0x1b6c46482490982 0x3540e086930d3a 0xb6419b8a1f01b6 0x1d02090cb91043e))) (q (q (w 0x1c94090804b0412 0x13a410f80ed058a 0x249439a80871722 0x1c74189805d01ca) (w 0x8c3a1832302aa 0x44a011c1830e76 0x24b43c6405d8d12 0x8b415386390e52)) (q (w 0x292043c02305da 0xa6c0f8852d034a 0x189c336864d0556 0x1a0c0f583210776) (w 0xc8c13282a7010e 0x21e01187cd0026 0x1d0c39a83330235 0x8b40ef8bb917de)))) (q (q (q (w 0x1f34043873b0046 0x11c2ca8150814b 0x1cec3e6832302aa 0x300c1104113810e) (w 0x1cec01187cd054e 0x21e08980a5010e 0x136c28381d30f19 0x42c07789d5014b)) (q (w 0x46e5388d7a8227 0x8c15282ad0761 0x296052811300ee 0x29605281c30e51) (w 0x11c14284c30549 0xb2416f81f50b1e 0x2943a1826508ca 0x17fc31d865b0046))) (q (q (w 0x10fc01183330646 0xc7a023c0a50e86 0xc8c152812f03d6 0x1cfa052c3810046) (w 0xd943bc84390b76 0x21f2089c915068e 0x258c20c83ab03e6 0xdf45ac8113071e)) (q (w 0x2cdc57885fd054a 0x8c38e8313068e 0x1cec05287410a7a 0xd142874121808e) (w 0x724014810c825f 0xddc4f441518046 0x4bc000815115e6 0x1c1437086c10dde))))) (q (q (q (q (w 0x484011871d0626 0x18f4091853d0406 0x1cec052874102f6 0x27ec544412f808e) (w 0x13bc30c85d110d6 0x80c09784390c86 0x14f4011871d0c7a 0x11c39d80a50e82)) (q (w 0x4be24a8a38814b 0xa940f5831f011e 0x1ca40ab80a50e6a 0x18a401181550242) (w 0x296023873b010e 0x4863d6836d025d 0x2b7c21b86410dd9 0xc440508305058e))) (q (q (w 0x34fc0fa872d066e 0x4843a1808f0436 0x1c74189836f02d2 0x1cec314802302aa) (w 0x1d0429e8087008e 0x48639287350376 0x27f41c48b590225 0x4843948347166e)) (q (w 0xc4c0dd87410a7a 0x1c9405280470e76 0x11c6e3873a8243 0x2943948077025f) (w 0xd1457941518e4a 0xc4405081af0982 0x7d4044810b004e 0x23c69f876b06c6)))) (q (q (q (w 0x8c38e83130e86 0x21c023873b0c52 0xb8c1b64089814a 0x4ba047c047063e) (w 0x10b4047839500ce 0x162c3a08089092a 0x1cd4090815106de 0x17ea044c72502aa)) (q (w 0x1c1455f843913f6 0x18f429e817b0246 0x1242047c1e70daa 0x2f9c18f80671a12) (w 0x162c0aa84951556 0x139438685d28243 0x1d045c581210e86 0x1fe436b873f011e))) (q (q (w 0xc4c3948d3d120a 0x1cec01183230e3a 0x23e31e80a5008e 0x1fe458880c90da9) (w 0x42c0798d3d120a 0x1c74189875d0d2a 0x1dc31e80470e76 0x3262b080a5011e)) (q (w 0x24540bd896317e9 0x3243a0853d0772 0x224047807706fe 0x11c39d871d0626) (w 0x42a044c725014a 0x233c3ae8695028e 0x35841be83c300ee 0xc4c0668741068e)))))) (q (q (q (q (q (w 0xd439480770a86 0xc8c011808902e6 0x11e023873b02aa 0x8a2044c495129d) (w 0x9e2047c1611182 0x29606d81090052 0x3260cd838100b5 0x36416b8ccf0091)) (q (w 0x240c0cc80468093 0x4861548cf90542 0x4be24383830901 0x51e129824d03f1) (w 0x11820a8c2d919b9 0x54e21f833b01ce 0x2c20aac6f900f5 0x5aa02ac0b500aa))) (q (q (w 0x9743158277005a 0x2c635e86cd05a2 0x2d607380e1008d 0x20620b9c2f90611) (w 0x42412f8b0f009e 0x1dc0b08bf705b6 0x144084418391a2 0x3042314051809a)) (q (w 0x2145d287430956 0xe64212841b00fe 0x1d9c5d240c18726 0xfdc13e8742830f) (w 0x9b42aa811e8313 0x4bc3a18b5f164e 0xcd41978d830232 0x46621f8ae70f76)))) (q (q (q (w 0x2e92097c3df170d 0x6be07488d30196 0x4bc3b384cf022d 0x6742be41178d92) (w 0x95c0ec419d86c2 0xe2c1ae81fe8377 0x116c38f83948393 0x10fc3b38ba5065e)) (q (w 0x2c9c2bf41d38d92 0xd41348ad706ba 0xd7c2ec83f50bb6 0x10fc3dd858303a6) (w 0x11fc6a080c083a7 0x1b2421f876716be 0xe1c0c340c182ae 0x2d7a0c3c6c9065e))) (q (q (w 0x61c0c4835f00ae 0x12c4420405783a6 0x74e19e88c4830f 0x21a08cc1190311) (w 0x14da0c4ccc316e6 0x18da0efc0eb196a 0xd408c41e7869a 0x79a08cc43f15ce)) (q (w 0x10fc59c41e78552 0xa7411781a483d7 0x7c613680ff0f8a 0x1e4a0fac19503f1) (w 0xe040eb417382e6 0xfb423741d78336 0x1bcc19641ff88e2 0x80e54682748403))))) (q (q (q (q (w 0x2fba102c60d0cb1 0x3540024209845a 0x12640f34007800e 0x17040b2854a83cf) (w 0x8861b58aea82cb 0x6760ab85d70339 0x8a62ee83fd0c11 0x2a20b7c16f03a1)) (q (w 0x181a054c5df032a 0x8662e4821907ae 0x18043038bdb028d 0x171c129860a845f) (w 0x5dc2af424d86ae 0x24ec5f1426186ae 0x8d4089426f8a0e 0x17f459b8af106fa))) (q (q (w 0x982139c53d068e 0x8da130cd1b0b8a 0x247c11542378912 0xa162eb83290457) (w 0x1f2433f840104dd 0xaae283843f0912 0x1774304824517b5 0x140c29a4245883a)) (q (w 0x5c02342ad8996 0x107400bc021003a 0x109c2e48606803b 0x4f41fd80168043) (w 0x2dda09ec48913a2 0x140c00b42c5892a 0xaec1628509058f 0x226c30e867a8577)))) (q (q (q (w 0x53433f8503002e 0x83410981d8858b 0xb6e0ba8286841b 0xa940cc81010d41) (w 0x1c3c17a820e85c7 0xbfe5c884e905db 0x1292182caa90d6d 0x34fc05843138946)) (q (w 0x87c12486db0dca 0x2e4449284e9066e 0x103428f431f85b2 0x5ac36186de8643) (w 0x5c20e8be08647 0x1a1c1ab817709fa 0xcae1138b888653 0x41c01480f500f1))) (q (q (w 0x80a014c10d04f6 0x42c0b589e1009a 0x36c34c84ff0256 0x1afc363802901aa) (w 0xbc460e86d50d46 0xcc401f4029843e 0x5ac229404d80be 0x1c3c60e83310d7e)) (q (w 0xc8c315407989d2 0x36c03c8adf0c82 0x1b6c1248413009a 0xc44185821f0162) (w 0x2d4203cc2d909d2 0x2c629e804b06a2 0x41a050c4c10141 0x5a101c2771a8e))))))) (q (q (q (q (q (q (w 0x186c1428cd5084e 0x23bc3438507171a 0x4c412980208493 0x15e430d8679006e) (w 0x1a1c1c085d70336 0x22ec0a3816e850b 0xa940cd829b0602 0x3a0b7c38104ca)) (q (w 0x343c185432393f6 0x1a646378c1d061e 0x3c407a806f0d26 0x5a196c107021a) (w 0xcce30e86470bce 0x8aa063c2e7018d 0x175c61b828d0b16 0x29ba115c42d0d0e))) (q (q (w 0x171c1de42d185a2 0x11143888c1c85cf 0x41c03784448677 0x62c4c64343821a) (w 0x60405b81b1008e 0x2cbc14480dd02da 0x150c13283110592 0x81455440b781a2)) (q (w 0x2820b6c6b70662 0x2dc183816d073e 0x14c435486bb0686 0xbc423284c30a86) (w 0x13fa050c2f5072e 0x2de086810700de 0x2ec09b84eb0139 0x27606e84ff0276)))) (q (q (q (w 0x2745618207004d 0x3441448159118e 0xcea04ec265016e 0xd0c05bcd4901aa) (w 0x2865a082ef0142 0x83a05dc23f01d9 0x58402940ed85e2 0x24fc597844480a7)) (q (w 0x4de1238b7f0012 0xc4405dc4e90175 0x11dc1198b708277 0x1ada0b6c3971366) (w 0x24a4575420587c6 0x2fa103c34106ea 0x31c4002407580ea 0x3d407880710d32))) (q (q (w 0x2fe6378107021a 0x252078c58f06d1 0x1c03a409585be 0x10345478b170056) (w 0xe9c1038d6c800f 0x10fc085810d162e 0x5400d80468057 0x19c0e74015803e)) (q (w 0x207408f401b847a 0x122c097811707ea 0x2b5a00fc0150d92 0x7c2ec82690afe) (w 0x11fc59383f50bb6 0x47e01a83f71762 0xa2c32f854300f1 0x251418f412f88ca))))) (q (q (q (q (w 0x3b400387970952 0x87c21f865f08ca 0xcdc27483110616 0x27c2003c23305b2) (w 0x1e2c407880b00d6 0x1a035c3170016 0xc12003c4650516 0xa4387853d0826)) (q (w 0x1c414878f104e 0x13a419b812f00d6 0xb64188830b043e 0x7da003c4650516) (w 0x42a014c1dd0566 0x36c06a844500ea 0xc2c10f80bf09d2 0x1e4c035c2d9124a))) (q (q (w 0x1c41280bf900e 0x2b2003c4650516 0x2b620585230972 0x2b440380490ee9) (w 0x7c19a8085073a 0x11fc5eb80ef0046 0x55c2458a811762 0x1194145843f000e)) (q (w 0x15e45ef8ae4800f 0x1c2eb83810336 0x9ac0f782a2800f 0x5460981250bba) (w 0x33dc0ca89228047 0xb6a011c0150046 0x3fc083804701a2 0xa9413280ad81de)))) (q (q (q (w 0x176c243412585c6 0x2b400a843f06d2 0x1c13282a505c6 0x541c08248800f) (w 0x24c04080ae815b 0x51c1268143097a 0x4f42d883011176 0x36ec07d86870556)) (q (w 0x1ed426987c91276 0x70c21f80ad04de 0x2ba040c0150912 0x8a40e6833f007a) (w 0x84446281430652 0x20432485db028e 0x17743da867909a6 0xba407d8dbb075a))) (q (q (w 0x1f2409e80ad04de 0x1a1c0e184891276 0x1e00a843f000e 0x24dc38482410401) (w 0x8cc19b80d5081a 0x1a546a482b5040e 0x1c21f82d91366 0x1c5ea84650516)) (q (w 0xc2c050878e807b 0x24e232828b1052 0xc2c1968243016d 0xb643c780ad8622) (w 0x2f54232828b007a 0x12c43bb403d800e 0x11fc05bc01f064e 0x10fc01e848b006a)))))) (q (q (q (q (q (w 0x352425b403d800e 0x201c4228793025f 0x73601e800705b2 0x20942458035030d) (w 0x1c01e81cd030f 0x37435886f8807b 0x2e4103800100f6 0x1a5415a89b30056)) (q (w 0x47a0e6c43f012a 0x5421f848b1482 0xc3c17a824a823f 0xeac3828a1d0622) (w 0x8cc1cb870f08ee 0x150c03b81cc83bb 0x2f5400384650986 0x73601e811f000e))) (q (q (w 0x1b4435286af0139 0xb24187823f143a 0x1c3c09b80930142 0x2d043ff80950516) (w 0x1e3c23284231052 0x1dc407480c71216 0x130c3ff8265012a 0x47c0e6800708ca)) (q (w 0xc3455b4093807a 0x25540d986af143a 0x402780dd126e 0x42c01580b9040e) (w 0x211421f8695056a 0x1c01e8077100e 0xc340d9402b8126 0x2b7c49b804f1076)))) (q (q (q (w 0x8fc05c82070d6a 0xad40858a3301ae 0x261c47a8c2b0d2a 0x211421f865f05be) (w 0x11940038077100e 0x462015c02b0126 0x24c01588250916 0x26cc003402b807a)) (q (w 0xf601585b101de 0x10fc2f3893d16f9 0x452049c1c30912 0x209c177833d15ca) (w 0x9bc20084b10616 0x1f2400382d90126 0x24ec2d880ff008e 0x70c01e8489087e))) (q (q (w 0x2f6c3d640938056 0x16cc0e9893d0116 0x11c01e80930bb6 0x122449d87c901fe) (w 0x1c01581c30b62 0x1e00a843f0c52 0x29ea015cd1b1575 0xc4438784e905ea)) (q (w 0xf616c82ff0616 0x12bc10f840d1381 0xc2c18884e90a42 0x5c1e0878b05b2) (w 0x1194145850d0a16 0x22e00384db128a 0x5c1e089450079 0x143428584db0116))))) (q (q (q (q (w 0x2fc232828b000e 0x119414580070a0e 0x4fc0758046807b 0x19ac28c80a901fe) (w 0x5bc59385ff0cea 0x10fc13082a505c6 0x1c286850b002e 0x1e5201ec015007a)) (q (w 0x2f5442b816d0482 0x3546a489b306de 0x12e434a80d10056 0x142c26d803d0a3a) (w 0x130a045c0070a1a 0x22c06884b90056 0x136c23286950a3a 0xf4003850b0a1a))) (q (q (w 0xac12088408117 0x36406a877509ae 0x1a540858d4901a2 0x2114286850b002e) (w 0x22c01e8077100e 0x2c42049c0070a0e 0x210411f869b15e6 0xc945978ac3005a)) (q (w 0x135c2b6800f0056 0x201c4228017023a 0xb7c06b409d81a2 0x3d4387809d0eea) (w 0x143434a810b0172 0x1e4c40388450a16 0x141c045803d00ee 0x2efa01ec093000e)))) (q (q (q (w 0xc4418582f50a62 0xb6438784e90b56 0x28543b8408b872e 0x136c04585208127) (w 0x143428580170782 0x20ac3ff80070f1e 0x66c536408b807a 0x19c0ab839c813b)) (q (w 0x102c23180d1021a 0x136c28e85210972 0x142c00b832f0916 0x22e04580070a1a) (w 0x1ffc050c2d90159 0x2a601e878f1056 0x41c07780b70905 0x12e43d2846301a2))) (q (q (w 0x122c26d843f0a3a 0x5c04580a9065e 0x22e003850d0a16 0xb8c092809501e1) (w 0xf404587ff054a 0x12e42b680928153 0x130c68d84db0a3a 0xf404584650152)) (q (w 0x24e003850d0a16 0x1c7c1fa81cb008d 0xf6422d827d01d2 0x24c24583f7065e) (w 0x5c283843f0116 0x54003850d0a16 0x19c4dd87748117 0x55c06088e3003e)))))))) (q (q (q (q (q (q (w 0xf404588250916 0x143428580170a0e 0xf40c34093800e 0x24c00385070116) (w 0x24c0d780568127 0xf404588250916 0x1e00385070a1a 0xf64e286670d6d)) (q (w 0xa840fd826b03e9 0x76c01e4057853a 0x22e6bf882e807b 0xc043388677045d) (w 0x71c4614093802a 0xa7415186730cd6 0x1c22054c26d1206 0x9dc06a869308ee))) (q (q (w 0x664151825b036e 0x24c0548087008a 0xac1ed83d1164e 0xb6440d885d1576) (w 0x143428581e1105e 0x6644d782a28057 0x3440708bdf010e 0x78423c81530056)) (q (w 0x32aa015c79d05b2 0x2bac110802307c6 0xa5c2fa81ce810f 0x189c33e8681051e) (w 0x59410287d68127 0x21c23d80930c8e 0x2c9c01c80430a7a 0x10a40a98abb10a2)))) (q (q (q (w 0x206c42e801101ce 0x3b2008c859087e 0x26f4575802303f6 0xbbc17a82f10022) (w 0x21743ce802b1722 0x1dfc25d84c11036 0x4625c84c5105e 0xf741e880af0115)) (q (w 0x18c1358575028e 0x2d7c0f580fb10e2 0x78428680c3137a 0x8e00a838509b6) (w 0xbbc0118b7d15c1 0x10fc3bf80111722 0x4625c84c510ca 0x45c17288d30fad))) (q (q (w 0x10fc24587cb1496 0x8e45724023802a 0x66c536857910f2 0x175c1c08b9105de) (w 0x12e443280230022 0x1e72008c4c50efe 0x46008802b9312 0x219400f89bd16bd)) (q (w 0x2e1c3ce848b1012 0xaa4466401f8916 0x822043c22d0087 0x21c008408b8552) (w 0xbbc02b83548023 0xbb45c84057802a 0x217416c8c4d0127 0x7c417879d1036))))) (q (q (q (q (w 0x209a00fc2d90efe 0xe142868d1b0f9e 0x262434a88291062 0x2a6192848d0026) (w 0x34405486950f1d 0x541f080991616 0x4426284c1003e 0x2b9c02340a98972)) (q (w 0x10fc4c4878101c2 0x1e5c3e78794815b 0x1e94192854f015a 0x10fc04c8b0b16fa) (w 0x7c05484930026 0x12e400884c50982 0x7e06c8d048023 0x1ba204cc2d91a51))) (q (q (w 0x26616c809912fa 0x2a642580971081 0x2a44be850710a5 0x344465848d0132) (w 0x5416c83e11616 0x26600884b9010e 0x66009801903e1 0x2e32054c0990055)) (q (w 0x1a1c13784270666 0x219428387b50586 0x70c21f84b90152 0x4404c88490912) (w 0x5c47783848023 0xb0c3da842d084e 0x140428282bc8133 0x135c26780168153)))) (q (q (q (w 0x45c26b8016815b 0x5424580230d92 0x2be0088a3e8047 0x194a05bc01106cd) (w 0xe5c5c88709026a 0x2fe28e82330642 0x2dc06a80c18f3a 0x212440d885d0022)) (q (w 0x238c0f040b7905e 0x43407780671502 0x122c4ac8865020e 0x2192061c15701b2) (w 0x30c3bf8023015e 0x1dfa057c849016e 0x54205bc849064e 0x2bc68280238046))) (q (q (w 0x30441740af816e 0x8c40d885d0022 0x212405b80af01aa 0x2be28684b28047) (w 0x14ca05bc01503f1 0x542c440c1802a 0x3b600a85d88187 0x23ca078c0150415)) (q (w 0x543484115802a 0x47e00a831c822f 0x62201bc015006d 0x540e44125802a) (w 0x4de00a8146826b 0x8aa09fc0150509 0x444424015802a 0x2020a3c77f05ae)))))) (q (q (q (q (w 0x8c0a388650a0e 0x26444288648103 0x8c008848909a6 0x206040814785b2) (w 0x51c040801f0efd 0x20600888dc803f 0x7a0a3c9b910a1 0x6d200fc0230386)) (q (w 0x5a011c18d01a6 0x141405480d389a2 0x2bc14987b88153 0x10a057c683145e) (w 0x133c28940438b2a 0x2c2c3c087a11746 0x26cc06880d901de 0x25f416c88dd135a))) (q (q (w 0x20c20a9c48d087e 0x10e0218153071a 0x1e04055824f1745 0x1dc34a89bb01a2) (w 0x10fc24680811062 0x4400f80870086 0x2065d18afe8087 0x34434a8541104d)) (q (w 0xe1411680af15fe 0x10fc246891b012e 0x7c02180110026 0x237415c88528087) (w 0x440f3803505b2 0x124c5d3801f0086 0x432008c01f0086 0x30341d584071aa6)))) (q (q (w 0x7e1a3854d09c6 0x15e201dc0110075 0x10e29f819b06e2 0x25e0088c091079) (w 0x21641a3888d0f39 0x2124008882f107a 0x66c0308a6c8157 0x1e7407b89f510ca)) (w 0x4441e80ab0702 0x619092 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,17047003262),(2,2150098844208105591415719610859524),(3,17114521721),(4,2751627281),(7,19949194611137382822494212),(8,14429388853),(9,2040039),(10,1148544913673625790),(11,14631420108),(12,1121514517064474665),(13,6789149506826500636681),(14,123709689569484),(15,144296839352552605758951533958533679824902),(16,9445804946159421489325),(17,572013780679335944),(19,180229),(20,30226466255621553893367861),(21,136347965653045),(25,515044718533180521813973803150),(26,1876169),(27,1153061709118554284),(29,1116958684795887669),(30,172881056756101838681926956891649461313567),(31,7248191508),(32,67076719624269),(33,130857387728936),(35,9798992004),(36,58278545891357),(37,6913040391),(38,3689691117453735985172),(40,4764893191),(41,30528587021051370249035817),(42,7674638256168252833927),(43,122108296858506441968312360),(44,1842020080779960361),(45,8560081975006121230376),(46,16711950520),(47,3959857172),(48,9150593976835684868136),(49,109414159106183),(50,4685950429614276362257),(52,51682885550111),(53,3911038542686663802911),(58,180759194819677270514990202889),(60,4649056943117399662632),(61,11953940559863398596612),(63,110510113611816),(64,564566552341264231868577005716),(65,8302034751047790207121),(66,110510113595432),(67,16711868456),(68,8301940165559205372040),(69,17114800168),(70,900795251014271017),(71,38387305946434394107846697),(72,572015433302425631),(73,262472607583860171300191698975),(74,6510100509),(75,1116958681842573332),(76,1148541614803321047),(77,1013430327178879126),(78,1148545463832068136),(79,8781505959783715446919),(80,477417847942094879),(82,29140413759493),(83,8523669551),(84,1031448024693031127),(86,14832746653),(88,807225765462293804509337026600),(89,1842020080779862036),(90,10537312390),(91,12483674284),(93,3911101593081447063593),(95,262472608174155981658897244178),(96,103915527053364),(97,828760199649271860),(98,16711950537),(99,8449410521610939695156),(100,1040428281952796712),(101,120411020042388),(102,15504023604),(103,59380406329385),(105,123709890969806),(107,32039227741692998231253021),(111,122601385639958),(113,10000425012),(114,572015433302425653),(116,10537312308),(117,10000310324),(118,8117513258868224868404),(120,12819341489),(125,126457260597391),(129,123708548292741),(135,2576168109073461088146499926605868),(136,9445881507353825239200),(137,2555838656236790291814752281182212),(138,140754602934444),(139,12483698833),(140,8265114240752380805172),(141,314473646126955815360006520848),(143,140202833797292),(144,9224493537625663111208),(145,67077122334797),(146,65289927187901868311347320),(148,467994533489602041545992814728),(149,2150190464162982029997873553358852),(151,32039227741692999036641311),(152,1148541615004549206),(153,262463237744567271133980827654),(154,8523368657784314855464),(155,12483698728),(156,163423802734129352690551111686),(157,3911101593081916858409),(158,140752589611168),(159,1148544913672683560),(163,74961813071865715481616404),(164,69824156344390),(165,262470492332655769768214151186),(166,140202833731774),(167,69826371133527),(168,139654620708917),(170,15052993564246603268100),(171,15638011944),(174,55528357437448),(175,88859811116179601865359365),(180,6913040431),(181,10773348923201055662084),(184,95118829854760),(185,8264713358256091185205),(186,90718635196456),(187,125905154768936),(188,38387305779774817938063366),(189,69825901289551),(190,125905692565556),(191,8707908163811694452869),(192,125905155432500),(193,262473816398967789142287917076),(194,1026915284114505769),(200,14905541235787317420095),(201,117656267702325),(202,11745419304),(203,117658213859389),(204,11208286248),(205,15503515688),(206,1148544912062472232),(207,69822545502228),(209,963856090687873110),(210,1035923583015108649),(211,2555858459952540790044296523137042),(219,4899381253),(220,8523710524),(221,8560118002702353498152),(222,892973),(223,16644776003),(224,1769950940997263366),(225,15101255881),(226,311992930234619802579892650028),(232,8560118009300832780328),(233,1031443076353261701),(234,8560118003803140194344),(235,1040432680804614184),(236,8560118009300698333224),(238,3911146632926883815455),(239,136903627153460),(241,125906698272808),(242,7674683292164526555269),(243,16711753768),(244,12685009052),(246,125352849211479),(249,1842020080779714564),(251,7248240693),(255,47834259382294),(257,855785088297115668),(262,8744801627218558124072),(264,9408969982263881269300),(268,77380034028856642444304548),(269,477434892654280735),(270,2751627269),(272,69521425950597087591841926),(273,8523317295),(274,56629546967087),(278,16712015912),(281,6510190665),(282,56630687965263),(283,9445881510652964167887),(285,990910129010802716),(290,42540468493654020131023578260699455529),(293,224857241919534),(294,1153047412648288296),(295,10134036521),(296,123708817088660),(297,11879686184),(299,11879456808),(300,238717171281338376),(305,8523317307),(306,1466420),(307,842263300809064500),(308,12013690932),(312,3726683693039764267029),(313,4649043432867602440258),(319,103916265185332),(320,101715899752500),(321,4095636603756207259692),(323,828760198978109492),(324,846774597487591476),(325,876630),(326,1148544913673625776),(330,140204444491828),(332,7895778478980990681154),(338,12415565864),(339,16711622708),(340,16711622696),(342,9445881507354026573984),(344,7379269644917123121218),(348,454914143926263849),(349,1153061707440529568),(351,17114800329),(352,311992928758686605954488016926),(354,9445881514501254750398),(355,1148541615004565708),(358,32038969464750270773895174),(360,6174498869),(361,6174498845),(369,118206560108584),(371,9445764413762506719405),(388,572013232198762549),(393,53882311630898),(401,232759023957432530170441416708),(403,6509994013),(405,33551602465282556351012870),(408,4021840609816753848364),(412,33551455035463848864268334),(425,12027736546106405347334),(426,1819524075560099884),(427,15638241320),(428,123709487816756),(435,6174449684),(436,101165137297460),(438,1035945575865442438),(441,2150150839503402615269437940580356),(443,11953954086055577944073),(444,128108474212392),(448,15638257704),(452,43985364631593),(456,571986292754423816),(467,19949194611138482535448580),(469,15053020595190753755202),(482,2150175605558739445823429243478038),(484,53332152967199),(485,104465953792135),(490,633897239760711472759994450086),(503,314467601055266502029913276420),(509,1153045214162165920),(513,262474421489161487049996951556),(514,9445777913566272553133),(515,1787969188669833225),(532,1031445275376517253),(533,1819524075560017961),(535,846777896961876020),(538,10133602312),(548,40135731363845),(550,972833048876195881),(555,262463237744553761984366157830),(578,4899266567),(591,1144032512986611838),(592,38387305874361406907129897),(599,6510329947),(600,118754034229289),(603,32039227741692998231252996),(609,1026874047126208553),(628,434221),(650,6778658893),(653,459422692228374569),(667,136900204724276),(668,828760199582089268),(674,7047484996355489955892),(676,1144015470489403444),(678,53332421566534),(681,69826370592791),(697,138003474841748),(712,136901949448244),(724,81922609406004),(731,47831507435527),(733,123616465476733269268643844),(737,1639370194458083372),(745,13503588686185123004494),(746,1648386740299874350),(758,1062975421308510260),(769,13503584172140067668006),(789,3959857188),(790,103366442246196),(794,140754200338657),(796,140754200109240),(807,4021845122763840700453),(808,990910679371456564),(838,1751936540138848260),(839,1031425481684066356),(841,1787965337157812228),(842,4899282964),(844,1823994134176776196),(847,14647106643979600633874),(853,3252501),(857,3252503),(858,25994340227052891329839108),(859,262470492037476332793191841836),(867,3252519),(869,3350823),(870,1769972931565568044),(871,1787960941393371154),(872,1783483730447679532),(874,1819512527466643500),(875,1842030525603495980),(878,1176501089039917271056484411686916),(881,53332153065545),(883,8117540225481078906921),(885,8523472967),(888,4685950432362250092604),(890,125354795589732),(891,3318085),(893,67294743415103637411759245028133027884),(894,14563614787),(896,3318087),(898,14942340130748496445506),(901,55528558764037),(903,483359),(908,8214690355266556165292224770646037),(909,1819524075560075305),(939,109960826789897),(942,5838807047),(982,1148545463630962895),(985,9408852909568585605265),(986,1148541614803321039),(993,2150098844208105591415721020260358),(998,1116972980930379896),(1003,1117012568181407864),(1020,8188108845),(1028,8523317279),(1032,2048766033420227578026672261546020),(1040,1117016417478754424),(1046,10847144905045612494854),(1059,88255274414892394825711620),(1067,876597),(1073,3557064733),(1077,8523595838),(1081,463922444504735766),(1082,6510329933),(1083,4026867729),(1085,1153061708313116883),(1086,4899127313),(1087,51682885394454),(1089,138003475005588),(1090,8523579452),(1094,53332152991775),(1099,127008023060630),(1100,1823994134915096582),(1103,572024229798355023),(1110,120960776331412),(1112,140754200363233),(1120,3557064723),(1126,136904768676024),(1128,454903698095939622),(1130,8188166197),(1137,1044953874564718728),(1141,69825498677335),(1143,140203236532443),(1146,393245),(1148,8523218975),(1149,495452589698629654),(1151,2150190453584585897409895756611588),(1153,16779067539),(1154,1040443),(1157,17114325164),(1158,5839044627),(1162,56630687899667),(1170,434224),(1173,5838725128),(1174,47833655091231),(1177,1143983580423725097),(1178,14026547292),(1179,40136872591401),(1180,16712007905),(1183,2751643665),(1197,58830650515497),(1201,572013783632502857),(1204,14362534021),(1206,1122324),(1213,495452590436966473),(1219,507933),(1220,8523259935),(1223,1220630),(1233,69825498636335),(1237,1148541614937571529),(1240,118761685827731),(1241,4899282966),(1243,109957001838615),(1245,3557007368),(1246,1117010915222388856),(1249,109413756452999),(1250,314470321470415540720478142508),(1257,12818833502),(1258,123709958054038),(1259,463918595878494230),(1273,463926292795432998),(1274,8523538463),(1276,8523409190730717003911),(1277,6308945939),(1278,454917443333464069),(1281,58830785126470),(1282,8523726910),(1286,109961632350269),(1287,1130533264211607716),(1288,69824827342879),(1293,8117513258868225384596),(1294,1819512527466668073),(1295,262473816140686350512724017158),(1299,7181492294),(1303,140754200223928),(1305,2751700997),(1315,65289669037080275546341511),(1319,139652338819167),(1326,876604),(1327,120960776290325),(1336,69827176046639),(1342,262470492148165809933201719312),(1346,4899495977),(1348,32038858743756181790359570),(1357,753723),(1362,59380540940324),(1364,56631426293839),(1369,8523702366),(1371,884795),(1375,2576128491667288936085707345477676),(1376,69827176439887),(1377,22542538678277),(1381,1148544913740734630),(1382,124809335308436),(1385,3221610527),(1388,1148544913740710054),(1391,38085074311363110877102110),(1394,1148548762098712766),(1396,2150168177918503742550628840783876),(1398,91811972677640),(1400,55530236723205),(1401,56631627382820),(1405,53332488675359),(1406,69825498677279),(1411,25841275027464),(1415,2150190453584401461496005454520324),(1416,32040297616812779986280454),(1427,15436906723),(1431,26391030702085),(1438,454896551270432809),(1440,368681),(1443,7181320242),(1448,10847149439983603220486),(1453,140204444524728),(1460,1071984268623061157),(1463,9445795942809799827632),(1466,6510305367),(1469,8523374642),(1471,4161085457),(1473,47832312832029),(1474,4899495944),(1476,32038674249289998237229062),(1479,69825498636355),(1480,507957),(1481,5839020054),(1484,55529833930793),(1487,1062977070777835684),(1501,1148544912062988454),(1506,1031448024491565204),(1512,6510272579),(1513,7563957791726800871560),(1514,13422321705),(1523,8560302678878136598664),(1532,1564849),(1533,5839069191),(1535,29140078370836),(1540,5838725140),(1548,69824827506719),(1556,262474119257666047147497807878),(1559,9445746397715199426717),(1561,589329282504707858800415850583),(1563,1153061709118496958),(1575,8523210791),(1581,40135395975204),(1589,10847149439983603220503),(1591,3557138452),(1592,1819512527668027438),(1597,507963),(1598,123151745474580),(1602,10847149441632870662150),(1604,14462711280079942778886),(1611,109959686316104),(1614,123153825923159),(1619,1116962534630088791),(1631,9408956494009484279928),(1634,463924642386616327),(1638,262474421489161483201370275844),(1643,127007486189734),(1647,75566055071195379099197597),(1649,1819557060908818473),(1654,109959686193212),(1655,29140413947945),(1658,4899110929),(1662,17181909193),(1664,436900845800972297),(1667,5838905363),(1678,136347495620616),(1679,1116958684124618793),(1680,47833655304213),(1682,69825095983126),(1684,123153825923132),(1685,1117002668415320073),(1694,8523210793),(1697,1153052362329948209),(1700,3557105669),(1703,10847149437785721085992),(1705,1842008535035191302),(1711,450407795049955357),(1712,463918595274473513),(1714,1008859098928193577),(1716,8560262142083443753095),(1719,56631157776391),(1738,123314344747336098625716290),(1740,118207835963539),(1747,53332152672285),(1749,269902968640626434001976442908),(1753,7969660028117345337381),(1757,1035942826683719814)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2733141 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x10441d58d530d29 0x13945fd852112c6 0x347c41e40ab8dc6 0x1860308011105e) (w 0x36404bc0970f39 0x36ac32c40af8efe 0x20f20a9c63d110a 0x30ba0b2c0111a3a)) (q (w 0x2bc0a08bd3197e 0x95c01588650d0e 0x19c69580770866 0xae417806102ca) (w 0x1860088ca71079 0x16c32382910cf9 0x1eb4109820d0fae 0x94c1268b6f080a))) (q (q (w 0x1a1c08a842d02ae 0x95417381468283 0x19c0a080730ebe 0x36401581151376) (w 0x219419388490d0e 0x1ce26d877f00c2 0x21240a0c4d31355 0x1cc03088650076)) (q (w 0x2b3201dc02b09b6 0x2eec2bc86211436 0x1860ab85d70336 0x27442c88751999) (w 0x11cc257885d0682 0x54406a80db02ae 0x3dc01580970076 0x1ce008883d0f3a)))) (q (q (q (w 0xeac29083e51119 0x1cc28e84c100b2 0x217440d84af0f3a 0xee01d8011107a) (w 0x21241288cbf0281 0x25c06881510076 0x1e72015c02b015e 0x27d43cb403b9b4e)) (q (w 0x21403f804680e7 0x25e07b879680ff 0x20fa04ec0110325 0xac008809d0116) (w 0x130404987908117 0x208c5a088031072 0x27441f868319fa 0x24e008802b0116))) (q (q (w 0x35404980bf0f21 0x1a0c67e88230d2a 0x20e4401809d107e 0x24e008802b0116) (w 0x22c42ca844d1069 0x1a2404582d9092e 0x4401580931066 0x24e15486328117)) (q (w 0xeaa00fc233003d 0x24a04ecd530dc6 0x482049c02b045a 0xa7434c861f004a) (w 0x3bc079802580ae 0x2fec26082ef078a 0x13944758b91095e 0x4c40788551086))))) (q (q (q (q (w 0x139443940578552 0x5c401c81d8815f 0x4842308137016e 0x187c312826b032a) (w 0x2bc077829d0542 0x12e4177820301a2 0xaa411688eb1722 0x24c344805705b2)) (q (w 0x1a2464e808b0056 0xe6015808b0126 0x15e00981e71051 0x36c06a8ccd08e5) (w 0x23ac26084af020e 0x2fe41580af89ca 0x3bc07980f90049 0x79c41587ff017e))) (q (q (w 0xac01c80570552 0x960458b9105de 0xe401281e71049 0x9601580930d12) (w 0x944258011149d 0xac04986830d12 0x79c418834708e6 0x1a0c009802510b6)) (q (w 0x46045802b0126 0x33d403381bb0ec1 0x130404e8003021a 0x3cc07c801f0a3a) (w 0x20c41a3854d0022 0x212c42d886103ce 0x1a241548025103e 0x4c11680930d06)))) (q (q (q (w 0x214a008c08b0056 0x209a00fc831006a 0x7c3418b5b0c72 0xe604b89b2804b) (w 0xac009808b0022 0xac009807280af 0x2acc05540738116 0x5e2049c4e5171e)) (q (w 0x1f0a04bc0f301f2 0x1284008409d8446 0xc546b040ab8116 0x18d205fc0110116) (w 0x2114501884d0d12 0xd1c04980bf0156 0x1cc045802b0022 0x4404b80ae8127))) (q (q (w 0x2e3c559808b00e6 0x209204bc08b09ca 0x2ae01a85951272 0x2ac41380c51081) (w 0x2ac04780108157 0xac04b80730126 0x1ffc062880680e7 0x23c4ad8072811f)) (q (w 0x4404980970156 0x7cc0aa40738056 0x1dc4d98d49011f 0x22c0088057068e) (w 0x5745878b3c8127 0x63c06d869918e2 0x280c34a88c1031a 0x1dc049816113e6)))))) (q (q (q (q (q (w 0x22c02b83470022 0x44045892d0f16 0x24e26986e680af 0x20a204bc2270ad5) (w 0x2be009885b057e 0x20c400f84990961 0xac03980570022 0x1304666888c803f)) (q (w 0x341c28e8d4916ea 0x33f4415878f09ce 0x1cc02b80af0022 0xac00f86830116) (w 0x212c0628830803f 0x2e0c0498770815f 0x209424b82d90f1e 0x2ac057868319fa))) (q (q (w 0x1cc02b80110116 0xdb2008c01f0056 0xa6a00fc3931ad2 0x57c349402b832a) (w 0x41404740578d8e 0x3cc02b872e80e7 0x4240c183cf0b86 0x16dc1b38bff007e)) (q (w 0x894502403f80ee 0x5240cf89c50d6e 0x17c1a3817b12c6 0x22e4b680c880af) (w 0x20da047c8030531 0xfba049c85b000e 0x52c32740af8892 0x31614580e4817f)))) (q (q (q (w 0x31606289890f15 0x316062880702e5 0x18f45388c4f0369 0xa8c20384348193) (w 0x9dc368825b04be 0xbbc1798a5f033e 0x12240cd878b0612 0x20241118797087e)) (q (w 0xa2c16c88850972 0x287c028837a820b 0xcc412f8547080e 0x67c13b827b0da2) (w 0x18f446a83cf0446 0x1e42028c2d9110a 0x31416c8809020a 0xbcc28d8330818b))) (q (q (w 0x23541848885079e 0x1dc1c880c905b2 0x18f41b780c517aa 0x3dc27c80ae818b) (w 0x16bc0a78844815f 0x306418c80ae8193 0x215c0728792815f 0x4265c78806820b)) (q (w 0xd52082c0af020a 0x14438c812189d2 0xf3c42b830905e6 0x18f446a82d9110a) (w 0x2bc08285170f16 0x1c3cf40af818a 0x1c42540c58f22 0x200c03541059066))))) (q (q (q (q (w 0x218403541479072 0x3140a38007103e 0x3120a3c01100d7 0x215c0978011015e) (w 0xdbc16c814717aa 0x3404085412f815e 0x51e07b888d09ce 0x2ba403a846706f5)) (q (w 0x3546908db30c9e 0x7dc16881b701a2 0x2b7c12e805f0c56 0x13a41198079043e) (w 0x2e441888b750dc6 0x12743c9885705b2 0x2bc008836f0c52 0x1e7a0a4c12f08ca))) (q (q (w 0x94c01b40af815e 0x15e43d6861b07aa 0x1a1c477819b0086 0x1e5c1c080af0bae) (w 0xbd436e40378292 0xc2c18884e901aa 0x112443e806d0e1e 0xdc07b892b1812)) (q (w 0x96201bc12f05b2 0x215c01f88570176 0x4bc01b8bd500ee 0x2fc014403786de) (w 0x18ac0fb82d10976 0x109c00e402984ba 0xd2c025807a803b 0x1b4437b8699080e)))) (q (q (q (w 0x1a641a5807a807f 0x1d409580438dee 0xc4417b82f306aa 0xfc36a404b8616) (w 0x1d616580a7007f 0xc5c00586c71909 0x67c02886d10662 0x6e41e780a700be)) (q (w 0xfa028c2d9110a 0x35406d80a7120a 0xdc14584e900a2 0x9742748b8880a3) (w 0x2c18d8b7b0ad6 0xa2c0538051062e 0x1c4304051806e 0x1c40f40af9072))) (q (q (w 0x14403540bb9006 0x289c02b40518022 0x1d40254057868e 0x185c03989d68097) (w 0xc440fe8275154a 0x245402582d5037a 0x15c1a38a2701b6 0x1bdc036807a8097)) (q (w 0x15e35d86c10d1a 0x15ac4eb804f0655 0x9e430a861712f6 0x13e1a38a2702d6) (w 0x18544bd832b0ad5 0xc413d827905c2 0x289c000807106f6 0x13a018c05f068e))))))) (q (q (q (q (q (q (w 0x9cc018805718de 0x12c48a834700be 0xfcc04b81a68063 0x275c47d86130872) (w 0x13e48a834710e6 0x3e403981c11911 0x12c01880db009e 0x67c2ea4031868e)) (q (w 0x89c3658b890e7e 0x25ec2b58c6b00be 0x2c18d8b931a42 0xd1c51380310746) (w 0x1a54018c03700a2 0x1b5446880428097 0x1dc1b78bd511fe 0x98a021c0d501b6))) (q (q (w 0x90c62d40518596 0x144021806b82b6 0x8e03b80230516 0x2f5402188ff160d) (w 0x35406d807706de 0xb2c25b80c48087 0x36c1b78bd50086 0x1ac0088023015e)) (q (w 0x8e01880370096 0xf0c4b180590755 0x8d41b78bd51ac2 0x10e1a38a270712) (w 0x1a5406d811300e5 0x8d41e18043009e 0x8c1a38d610712 0xdbc01b803117aa)))) (q (q (q (w 0xc630a82708047 0xde42980071069 0xd744d8807f0269 0x203c0df87ff1006) (w 0x182021c0110c52 0x335c0ce80ad016a 0x21424f404b8336 0x13e44b848b026a)) (q (w 0x14629e8aa90161 0x215c0728b8f0085 0x1c41840438046 0x1c3b940599046) (w 0x1c027406b8f02 0x13c025883e809f 0x8c049805900d6 0x13e0218011064e))) (q (q (w 0x1863cb80610f3d 0xb4406884b90f1e 0x87c10d8adf00be 0x2e4442b831109d2) (w 0x8c021804f05b2 0x13e1bc8b9e8087 0x215c4c4878b01c9 0x14f4554802880db)) (q (w 0x5642de804f006e 0x18ac0fb80d50982 0x4405d805f05a2 0x1b1402880788053) (w 0xa436a86cd0e02 0x13a410f806d00b2 0xb645c888570622 0xa600880430046))))) (q (q (q (q (w 0x145c5c780c901c9 0x1462608d94809f 0x1c627182350a41 0x42a03ac87f0149) (w 0x16ec0f98613198a 0x12ec0288ccd1aa6 0x1c406a80db0982 0xc6c30c407190ae)) (q (w 0xb4432080710632 0x87c56f825d00be 0x215c18884e90436 0xa402782d91722) (w 0xd4a014c0230086 0x10e4692846d01f2 0x642021c3a509de 0x1e2c3ca83090e32))) (q (q (w 0xf3c4fa863d10ae 0x2f1416c88850372 0x34416c88850972 0x1e64fa878f00e3) (w 0x1c0c39180430991 0x1e402f8c6f0dae 0x6e41e7822310ae 0x22a021c2d9110a)) (q (w 0x218c11e880f02b2 0x10c06c88f50092 0x207a021c857193a 0x203c3ff8079851a) (w 0x24942748373047a 0x36c42b82d90e1e 0x134c030407b81aa 0x1ec3c780618ec6)))) (q (q (q (w 0x1e5a03dc0d101b2 0x38403f804713f2 0x1254030876301ce 0x8f403c880e80c3) (w 0x1e3c03088f50092 0x18642b807b1812 0x212c024804b0ee9 0x1844218825100e)) (q (w 0x8c01488570086 0x14f401883128087 0xb643c5879502a6 0x2f14231832510ae) (w 0xc606884b9092a 0xb64442817b13ea 0x484435404b81b2 0x1ffc0a9871909de))) (q (q (w 0x5ec42b80d90096 0xb6444281b9079e 0x13bc6b780048097 0x2c5a840058752) (w 0x1b1400286b7199a 0xcc430a825f02ce 0x31bc13b827b0d9a 0x5ec053885700be)) (q (w 0xb6444281b9079e 0x140258792800b 0x2e4c1b9400593ea 0xb6438780f709d2) (w 0x2e06a80db10ae 0x1e7c0a087b5058d 0x12e128849509a6 0x2c3c780618ec6)))))) (q (q (q (q (q (w 0x337a03cc0d101b2 0x5c09b84db0c96 0xd041ad805b08da 0x2f9c1cd819908a2) (w 0x10b403f804711c6 0x125408180e102ae 0x16e3c780610ec6 0x357c18b83a30389)) (q (w 0x185c0ac805b0092 0x31bc13b827b0972 0x1e402f8c0906ce 0x1e4a02dc85705b2) (w 0x10c002805b0016 0x16c63e80230052 0xa40118043000a 0x1e3c0e18790800b))) (q (q (w 0x14005c0231312 0x16e26580d28087 0xb6401480431a51 0x26ac3d6805a8087) (w 0x4c202dc157006a 0x16c09f801f065e 0x55c21680350f5a 0x70c41f84950386)) (q (w 0x140218059020a 0x1600880230052 0xb64404806d0f25 0xb6404e400b8016) (w 0xa6637804c803f 0xa4038817b0061 0x23541118049079e 0x18f425882d9110a)))) (q (q (q (w 0x202a014c4950a2e 0xa4018cb99006a 0xd3c2e9402990ae 0x1b5c37586990e7e) (w 0x2acc0348cef0daa 0x21fc21d82fb05fa 0x306450884f900ea 0x18f4018802901ee)) (q (w 0x16dc637801e8053 0xc638c842a803f 0xa43ff882b003d 0x23541e780308087) (w 0xc631e82d9110a 0x1ffc41585170086 0x8c002800b0052 0x7e064801e8053))) (q (q (w 0x32400f804f0061 0x1400580290212 0xc4427482c08017 0x58431582d91722) (w 0x440578035006e 0x28200fc01100b2 0x7c00880bb015e 0x2e00580050046)) (q (w 0x33c15c83cf00a5 0x202c09d401185b2 0x8c008803505b2 0x4642b800b000a) (w 0x20ac3ff82d90275 0x2c00280230022 0x2e07f8046800b 0x1e7c3c78acb0f2d))))) (q (q (q (q (w 0xfec15680168023 0x1ca00fc6870222 0x1a541a3810b005e 0x74a011c0771ac2) (w 0x38c143402981d6 0xd643c8403184d2 0xa600280288087 0x208a018c0050061)) (q (w 0x143b8882506b2 0x1d8c00280428093 0x275404d80a88087 0x1409c404d8912) (w 0x14e21b80de809f 0x12ec3658d4f0671 0x1b8c4d180c900a2 0x13940a780410a3a))) (q (q (w 0xf2a02dc63d0a2e 0xa940e881d501e2 0x43202fc0050332 0x1415288f50036) (w 0x1861ab805e8037 0xa943478031008e 0x140bb81e304ca 0x164158804880d3)) (q (w 0xa2c08e80350ffe 0x20b42b285528093 0xb456180fd126e 0x1b1c06e8001005e) (w 0x1b4405c86ab0d66 0x2d0469e89050216 0x1403b828b0d2a 0x124034811d0003)))) (q (q (q (w 0x4140ee80c4805b 0x1240168a850516 0x62c027406d80d2 0x1e4448582a301ea) (w 0x2e40368359107e 0xb434a810b01de 0x3a413280c7023a 0x1a40248077150a)) (q (w 0x2834676402d800a 0x462024c03500b2 0x1b6002848b0386 0x211a035c00100d5) (w 0x1ad4242834b00ae 0xb7c06b8a330f2e 0x1a5408580b900d6 0xdbc5ea80770516))) (q (q (w 0x4040234057800a 0x1224026802901fe 0xb402b8048809b 0x1403480cd0a86) (w 0x12610d878e805b 0x15e01680351056 0x136c60480270645 0x1a1c08a878f136e)) (q (w 0x1ffc4128c971062 0x994063811d006a 0x15c002875d01d2 0x115a02bc02d00d2) (w 0x1e3c035cc090e1e 0x1dc441588f5047e 0x2d043ae80350ffe 0x15e016805700d2)))))))) (q (q (q (q (q (q (q (w 0x2a1449680230f2d 0x3342a1802d00ae 0x1f32011c00500d2 0x78c018868f00c2) (w 0x8c1328177054a 0xf4125402d800a 0x130425d8051059e 0xf62768afd1012)) (q (w 0x227c40d885d0f3a 0x212406688590c7a 0x20f40028023009a 0x28c0f240578046) (w 0x10a4056812d0842 0x4a2030c00501d2 0xa8c6cc8231024e 0x1844de87cd011a))) (q (q (w 0x21dc3af8117013e 0xa2405b82c90bbe 0x242c01a802d04ce 0x8c0748265018e) (w 0x2bb41514061800a 0x5640c08071937a 0x20bc016807700c2 0x994063890b006a)) (q (w 0x186002802301d2 0xabc34a81330621 0x152022c04505d6 0x11412a8215126a) (w 0x1d7c3bf881b10ba 0x93c151404590ee 0x15600282651216 0x3ec6dd83ad0065)))) (q (q (q (w 0x147426d84870442 0x2b942f7867c8067 0x5fc2f68479141e 0x26f41498029067a) (w 0x1542e382550066 0x3340f48045034a 0x131443b875f087e 0xb4417877f05be)) (q (w 0x1840a280351092 0xa240028023009a 0x1dc08680d104ca 0x8c01a882f005a) (w 0x242c0384029800a 0xa40ac817d0302 0x20bc016807704ca 0xa60028023006a))) (q (q (w 0x34434789bd06d1 0x15c432810d0052 0x20bc016807704ca 0x140118035107a) (w 0xa468f802c8053 0x8e0118035105e 0xa600284d30ca1 0x1c141d5824b0e35)) (q (w 0x227c2a682330ba2 0xb631e8347029e 0x78c018805f008d 0xa9c132868f02ee) (w 0x1e42018c0050046 0x227c1458803007a 0xce41f88370c7a 0xcc2a18c970049))))) (q (q (q (q (w 0xd45ad8595119a 0x140118013054e 0x2e3c559802c804b 0x94496879f09ca) (w 0x165446680310066 0x8c00982a716b6 0xe44144025800a 0xd40098033004a)) (q (w 0xc415388cd16b6 0x9600280230b2a 0x2ac4668d651065 0xa9c2a1859500ba) (w 0x1401280690046 0x9600282868047 0x3a2016c0050511 0x140714031800a))) (q (q (w 0xd6002827e8067 0xa0201cc00501d5 0x14132403d800a 0x13600280c0808b) (w 0x14e202ac0050a6d 0x142a24057800a 0x17e002821080bb 0x2a22030c0050d9d)) (q (w 0x140074069800a 0x1c600283a6801f 0x30a039c0050985 0x142c84075800a) (w 0x1ee002842e80f3 0x3b203fc0050b51 0x142a44085800a 0x23600283588117)))) (q (q (q (w 0xda2049c0050c59 0x1411d4097800a 0x27e00282a6813b 0xa52050c00502e9) (w 0x1415240a3800a 0x2a600282e2814b 0xa0a002c00503bd 0x21ac50282cf05ba)) (q (w 0x1845bd40ab8de2 0x7a40d2400d801a 0xbdc37d83548163 0x2b04032811b061e) (w 0x18f411989050ff2 0x24c03d8046817f 0x1e3c25c809c80f7 0x1e5405f8095110a))) (q (q (w 0x2a403d82c90122 0xa2c0228073014a 0x1fc22e40918046 0x1cc57e80a90972) (w 0x10fc048878b0dfa 0xe4023407f8046 0x28401240918066 0xcc04b40398072)) (q (w 0x2a401c89bd008e 0x11403f8073014a 0x1fe145808f0046 0x11c01980ff012d) (w 0x11405280a90072 0x3d416680008067 0x34f434a828b1012 0xcc3c980770216)))))) (q (q (q (q (q (w 0x20cc403806d104a 0x284005400180fe 0x2a405a80550116 0x2e000865f0552) (w 0x65414d8a4f13a5 0x114154865f00ea 0x2005c0010016 0x2e00581a3010e)) (q (w 0x2c00080871065 0x6400281248017 0x18a42468045013e 0x20ca000c00b0002) (w 0x8c005800100e6 0x19425d8a7c8003 0x2b04475852100b6 0x139402081090192))) (q (q (w 0x43a002c63d0002 0x18f402089a31682 0x408480c909ca 0x15c0c24005800a) (w 0x40028c9c8017 0x186421c88108003 0x1a6403081630e16 0x7fc03b8352800b)) (q (w 0x3cc21d890d0216 0x23437a40198eba 0x8c41a80230002 0x1ada020c02303da) (w 0xfcc27980ab0246 0x23e4502886b14e2 0x18f43fc890505f2 0x15e3c880558082)))) (q (q (q (w 0x154538800d0da1 0x18f43fc88f90e1e 0x70c000400d8082 0x221425c88ac80ab) (w 0x10c34a82df01a2 0x34000878f0912 0x601980550516 0x441c880300ad)) (q (w 0x19c11e81d68003 0xa7c077810b061e 0x360cd829b05de 0x1862019c045014a) (w 0x1b4421c89fb00c2 0x29c0bd86b7157e 0x24143cb853d0246 0x27d43c587990066))) (q (q (w 0x104000863d0ff2 0xc6460c878a8067 0x2afc4fd80048087 0x10429e812302f6) (w 0x1b5436880010c7a 0x43434f804e800b 0x64588869300de 0x1b5c3688703000a)) (q (w 0x43ae80430f32 0x1a4c027821c800b 0x1b4458887030032 0x1200cc75d0dae) (w 0x18f43fc8d3d120a 0xcc000804113ea 0x8c00580248003 0xa6c058807a800b))))) (q (q (q (q (w 0x27c022801300f2 0x4e00086028017 0x94406587b5002d 0x11c02f89028067) (w 0x114181802a8083 0x244020402b814a 0x1e040cc801a8083 0x9406880310122)) (q (w 0x405280450006 0x3bc4c7805c8037 0x1040cc829f0536 0x6c015802580ea) (w 0x1142b08b270072 0x9200dc023014a 0xac05280450072 0x335c0568084804b))) (q (q (w 0x9442d402b9776 0x340118001164e 0x3605280450036 0x6e01480530105) (w 0x12542958a471041 0x1cc10d879e804b 0x8c006800110c2 0x24fc00d87608073)) (q (w 0x1254018804b01ee 0x40e1883f085a 0x1ac3cf401b801a 0x1e044c388f5043e) (w 0x21845a0875d0036 0x20c40e1883f103e 0xe4425800d0002 0x2cbc038401b8002)))) (q (q (q (w 0x34004893f048e 0xe615f88488013 0x302401389fb001d 0x1d7407b804189ce) (w 0xbc5794043801a 0x6b40d488ff021a 0xa8c177830f18f6 0x3bc5a080450316)) (q (w 0x8c006807301e6 0x4c059873e805f 0x1d740b4802f009e 0x10c3ca879901e6) (w 0xbe011800d00e6 0x2eec31083610055 0x4600087970022 0x1a640d88ce3016d))) (q (q (w 0xb4037815916d2 0x684027804d021a 0x175c2c580110316 0x1d24218802f0f2e) (w 0x1d7402287990012 0x6c08e80430062 0x8c006807301e6 0x4628a85228013)) (q (w 0x190436b86b700a2 0x2d0429e81690c32 0x42015c00d168e 0x2d1c0158c290982) (w 0x2f448681ff0f2a 0x41c013800f0876 0x1d74021800916ea 0x34011811d00e6))))))) (q (q (q (q (q (q (w 0x8c006807317a2 0x460b480128013 0x3400881ab06ed 0x2402187628027) (w 0x8c0068073012a 0x23d41608986804f 0x1db45a084c505a6 0x2401388130792)) (q (w 0x8c006800100e6 0x1cdc37c80128013 0x4e0b486cd0dae 0x4c00c823f15a5) (w 0x345a0892b0e1e 0x211408e87930027 0x240828841100e 0x1e4a013c0230002))) (q (q (w 0x1dd447a823f00d6 0x4145a0875d004e 0x40048845100e 0x1d740204009801a) (w 0x3dc00d82bf1036 0x1e74011800d00e6 0x9e00d82bf023a 0xafc013803b0efd)) (q (w 0x8c006801b00e6 0x144b48096804f 0x2401340058062 0x2600d80090072) (w 0x2094415804900b1 0x12013c0010012 0x16006809f008a 0x1dc42628afb0f1d)))) (q (q (q (w 0x20bc0398465000a 0x340048825004e 0x134c01940098046 0x10d2013c4950062) (w 0x63c0d682a31132 0x20dc39b80110316 0x90c50e80150d9a 0xc4417782f505e2)) (q (w 0xa2c05d8045130e 0x4011800d106a 0x460cb87730f22 0x1db43bb877b0025) (w 0x2e4c03540158046 0xb7c47a8a5d047e 0x2d043ae80f7002a 0x100c2b34015801a))) (q (q (w 0x14f40918619097e 0x190415b82d30b9a 0xa3456f82c50f2e 0xc2c11e823f05de) (w 0x1e6416f88f51466 0x2d0400a87630f2a 0x9c34381c30022 0x4006801b0012)) (q (w 0x85c01640118046 0x9542ee86070426 0x32fc4d581151042 0x1a1c051804504a2) (w 0x32fc4d5402b885a 0x862018c32f08b2 0xf465f8677022e 0x26ac180890b006a))))) (q (q (q (q (w 0x22401280631386 0xac048807d0062 0xaec01381430022 0x6c05180450d0e) (w 0x47400940118012 0x20bc02c878f002a 0x209c41587ff0146 0x8c00d80090022)) (q (w 0x24cc03940098002 0x212c011800d0002 0x2b62008c0010012 0x62c3cb853b0682) (w 0x13c01789fd15e2 0x51c3ae8795001e 0x2e41b78bd500e6 0x2434a80770216))) (q (q (w 0x412007c023001a 0x4e000800d1aca 0x440098095001d 0x34004836f17aa) (w 0x3468f8072801f 0x1a5400640138046 0x14005805d01a2 0x11940228013013e)) (q (w 0x16011800d00e6 0x27c517892b1065 0x1442487930d06 0x24007800d00ee) (w 0x1d5c0da40058022 0x2dc010823d022e 0x136c619818b0342 0x19fc00b861b0c92)))) (q (q (q (w 0x1142eb88ef186e 0x2e006814d0d0e 0x10fc244809b0101 0x11a449b400f8046) (w 0x62c0d9864f0a8e 0x2b7c55b8a9b0546 0x1a4007883f125a 0x3bc05c82ef047e)) (q (w 0x42c0ae830b0622 0x434068802d0592 0x214c430807706de 0x8c000800d008a) (w 0x400280090006 0x5a44fe803e8007 0x2e45c288370a7a 0x574057810d0216))) (q (q (w 0x340048077006e 0x1dca007c0010046 0x21ec1778029130e 0x181a008c0070cfe) (w 0x118c1ed8c3717f2 0x4429381311106 0x742eb8687003e 0x134c3d9401191de)) (q (w 0x261c5bf87730eb2 0x1c343867f05de 0x350c0da4013801a 0xa8c2b9818b07b6) (w 0x342eb8045186e 0xc3c11e8020802b 0x149400a82ef1216 0x7400880130262)))))) (q (q (q (w 0x1c3c00785d711de 0x43406880070d0e 0x2403b810b01de 0x31400680050006) (w 0x9cc3ca40078002 0x2e1401180010f2e 0x6006892d00ee 0x31ec187823f0031)) (q (w 0x1e641778b41130e 0x24b400085610016 0x1dc1b78b85000e 0x3400280030012) (w 0x95411b82448003 0x26409e81431042 0x1a1c046811f0912 0x347a003c00d0146))) (q (w 0x1c41e800d0146 0x241b780a30002 0x50006 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H4 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1069 := (m.upC 20 1 [16, 28] (by decide))
  have Z1073 := (m.upC 20 1 [28, 52] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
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
  have Z3975 := (m.pairC 14 0 52 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 1 (by decide))
  have Z3978 := (m.pairC 14 0 59 0 (by decide))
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
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 52 1 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h12 h16 h28 h32 h44 h52 h56 h58 h59 h62 h64 h79 h91 h106 h120 h122 h123 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u96 := (R u32 Z1606 32)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2733141 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4080,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u21 Z1080 21),(R u101 Z1996 101),(R u120 Z2906 120)⟩,⟨Z179,Z1328,(R Z2219 u123 123),(R Z3263 u123 123)⟩,⟨(R u91 Z558 91),(R u91 Z1592 91),Z2409,Z3649⟩,⟨Z929,Z1845,(R u120 Z2674 120),Z3960⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4102,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1132 21),(R u120 Z2047 120),(R u121 Z2942 121)⟩,⟨Z333,(R (R u91 Z1392 91) u123 123),(R u37 Z2278 37),Z3351⟩,⟨(R (R Z694 u16 16) u142 142),(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z2460 u16 16) u44 44) u64 64) u176 176),Z3747⟩,⟨(R u91 Z980 91),(R u37 Z1875 37),(R u120 Z2690 120),Z3981⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4133,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u32 Z1190 32),(R u121 (R u106 Z2096 106) 121),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u65 Z434 65),(R u85 Z1488 85),(R u62 Z2343 62),Z3495⟩,⟨Z818,Z1765,Z2537,Z3854⟩,⟨Z1020,Z1905,(R u62 Z2771 62),Z4003⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u57 Z1254 57),(R (R u106 Z2168 106) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z492 106),(R u62 Z1518 62),Z2386,Z3553⟩,⟨Z898,Z1801,Z2594,Z3917⟩,⟨(R u21 Z1050 21),Z1957,Z2849,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4086,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u85 Z1103 85),Z2009,(R u120 Z2910 120)⟩,⟨(R Z188 u76 76),(R Z1339 u122 122),(R u106 Z2250 106),(R u120 Z3307 120)⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),Z2416,Z3665⟩,⟨Z934,Z1849,(R u120 Z2678 120),(R Z3964 u79 79)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4107,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u21 Z1144 21),Z2052,Z3052⟩,⟨Z359,(R u91 Z1429 91),(R u37 Z2291 37),Z3412⟩,⟨Z705,Z1728,Z2469,Z3756⟩,⟨Z990,(R u37 Z1882 37),Z2697,Z3989⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4138,(R u1 Z90 1),(R u1 Z90 1)⟩,(R Z1205 u56 56),(R u121 Z2109 121),(R u121 Z3144 121)⟩,⟨(R u65 Z443 65),Z1500,(R Z2351 u42 42),Z3505⟩,⟨(R u21 (R u1 Z836 1) 21),Z1774,(R (R (R Z2562 u52 52) u58 58) u178 178),(R Z3897 u79 79)⟩,⟨Z1027,(R u37 Z1909 37),(R u120 Z2795 120),Z4007⟩⟩,⟨⟨(R u12 Z146 12),(R u121 Z1271 121),Z2185,Z3239⟩,⟨(R u106 Z504 106),(R (R Z1549 u96 96) u126 126),Z2390,Z3608⟩,⟨Z904,Z1813,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3943⟩,⟨(R u85 Z1060 85),(R u37 Z1961 37),(R u120 Z2887 120),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4090,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1108 85),Z2022,(R u57 Z2925 57)⟩,⟨Z284,(R u91 Z1372 91),Z2255,Z3319⟩,⟨Z621,(R (R (R u32 (R (R Z1632 u16 16) u28 28) 32) u64 64) u160 160),(R Z2431 u79 79),Z3689⟩,⟨(R Z957 u27 27),Z1862,Z2682,(R Z3971 u79 79)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4113,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1167 85),(R u120 Z2056 120),(R (R Z3099 u122 122) u123 123)⟩,⟨Z403,(R u21 Z1449 21),(R u101 Z2316 101),Z3420⟩,⟨Z722,Z1750,Z2483,Z3816⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1891 101),(R u37 (R u21 Z2719 21) 37),Z3993⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4145,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1220,(R u106 Z2152 106),(R u62 Z3167 62)⟩,⟨Z459,(R u62 Z1507 62),(R u106 Z2366 106),Z3521⟩,⟨(R u85 (R u65 Z862 65) 85),Z1787,Z2574,Z3901⟩,⟨Z1037,(R u101 Z1932 101),Z2824,Z4016⟩⟩,⟨⟨(R u12 Z156 12),Z1296,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3247⟩,⟨(R u12 Z513 12),(R u32 Z1556 32),Z2395,Z3633⟩,⟨Z921,Z1819,Z2630,Z3949⟩,⟨(R u85 Z1066 85),(R u37 Z1971 37),(R u120 Z2891 120),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4094,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1128,(R Z2035 u56 56),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R Z295 u69 69),(R u91 Z1384 91),(R u106 Z2263 106),Z3325⟩,⟨Z654,(R u37 (R u1 Z1677 1) 37),Z2437,Z3694⟩,⟨(R u91 Z970 91),Z1868,(R u120 Z2686 120),(R Z3975 u79 79)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4127,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1171 85),(R u57 Z2076 57),(R Z3104 u122 122)⟩,⟨(R u1 Z408 1),(R u21 Z1462 21),Z2329,Z3447⟩,⟨(R (R Z746 u16 16) u143 143),(R u106 Z1755 106),Z2487,Z3821⟩,⟨Z1016,(R u101 Z1896 101),(R u101 (R u85 Z2745 85) 101),Z3999⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4151,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z1229 u96 96),(R u106 Z2161 106),(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u12 Z471 12),(R u62 (R u32 Z1513 32) 62),(R Z2379 u126 126),Z3545⟩,⟨Z883,Z1797,(R Z2589 u122 122),Z3908⟩,⟨Z1041,(R u101 Z1936 101),(R u120 Z2838 120),Z4022⟩⟩,⟨⟨Z164,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2203,(R Z3258 u123 123)⟩,⟨(R u12 Z521 12),(R u32 Z1563 32),Z2401,Z3641⟩,⟨Z925,(R (R (R Z1839 u44 44) u52 52) u164 164),(R Z2642 u123 123),Z3954⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u101 Z1985 101),(R u120 Z2901 120),Z4045⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4083,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u21 Z1081 21),(R u101 Z1997 101),(R u120 Z2907 120)⟩,⟨Z180,(R Z1336 u122 122),(R Z2220 u123 123),(R u120 Z3295 120)⟩,⟨(R (R Z560 u76 76) u79 79),(R u91 Z1597 91),Z2411,Z3651⟩,⟨Z930,Z1846,Z2675,(R Z3961 u79 79)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4104,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1133 21),Z2048,(R u121 Z2943 121)⟩,⟨Z336,(R (R u91 Z1393 91) u123 123),(R u37 Z2281 37),Z3353⟩,⟨(R (R Z697 u16 16) u142 142),(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z2461 u16 16) u44 44) u64 64) u176 176),Z3749⟩,⟨(R u91 Z982 91),(R u37 Z1878 37),(R u120 Z2691 120),Z3982⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4134,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u32 Z1193 32),(R u121 (R u106 Z2100 106) 121),(R u57 Z3117 57)⟩,⟨(R u65 Z437 65),(R u85 Z1490 85),Z2344,Z3496⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z1770,Z2541,Z3866⟩,⟨Z1021,(R u37 Z1906 37),(R Z2776 u56 56),Z4004⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4161,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1256 u27 27),(R (R u106 Z2169 106) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z495 106),(R u62 Z1519 62),Z2387,Z3557⟩,⟨Z899,Z1808,Z2610,(R Z3940 u79 79)⟩,⟨(R u21 Z1052 21),Z1958,Z2850,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4087,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u85 Z1104 85),Z2011,(R u120 Z2911 120)⟩,⟨(R Z189 u76 76),(R Z1340 u122 122),(R u106 Z2251 106),(R (R Z3313 u96 96) u126 126)⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R (R Z1629 u16 16) u28 28) 32) u64 64) u160 160),Z2420,Z3666⟩,⟨Z936,Z1850,(R u120 Z2679 120),(R Z3967 u79 79)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4108,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1156 85),(R u120 Z2053 120),Z3095⟩,⟨Z393,Z1435,(R u101 Z2304 101),Z3415⟩,⟨Z708,(R Z1734 u42 42),Z2476,Z3757⟩,⟨Z992,(R u37 (R Z1888 u5 5) 37),Z2700,Z3990⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4140,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1214,(R u106 Z2144 106),(R u121 Z3150 121)⟩,⟨(R u65 Z446 65),(R u32 Z1501 32),(R u106 Z2356 106),Z3506⟩,⟨(R u21 (R u1 Z842 1) 21),Z1775,(R (R (R Z2563 u52 52) u58 58) u178 178),Z3898⟩,⟨Z1032,(R u37 Z1910 37),(R Z2804 u126 126),Z4008⟩⟩,⟨⟨(R u12 Z149 12),(R u121 (R u91 Z1274 91) 121),Z2188,Z3240⟩,⟨(R u106 Z505 106),(R (R Z1550 u96 96) u126 126),Z2391,Z3610⟩,⟨Z906,Z1814,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3944⟩,⟨(R u85 Z1061 85),(R u37 Z1962 37),(R u120 Z2888 120),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4091,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 Z1109 85),Z2026,(R u57 Z2926 57)⟩,⟨Z285,(R u91 Z1373 91),Z2257,Z3321⟩,⟨Z622,Z1659,(R Z2432 u79 79),Z3690⟩,⟨(R Z962 u27 27),Z1865,Z2683,(R Z3972 u79 79)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4124,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1168 85),(R u120 Z2057 120),(R (R Z3100 u122 122) u123 123)⟩,⟨Z404,(R u21 Z1455 21),(R u101 Z2320 101),Z3425⟩,⟨Z723,(R u106 Z1752 106),Z2484,Z3817⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1892 101),(R u37 (R u21 Z2720 21) 37),Z3994⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4147,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u120 Z1221 120),(R u106 Z2154 106),(R u62 Z3168 62)⟩,⟨(R u12 Z460 12),(R u62 Z1510 62),(R u106 Z2368 106),Z3522⟩,⟨(R u85 (R u65 Z868 65) 85),Z1788,Z2583,Z3904⟩,⟨Z1038,(R u101 Z1933 101),(R Z2829 u56 56),Z4017⟩⟩,⟨⟨(R u12 Z158 12),Z1305,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3251⟩,⟨(R u12 Z516 12),(R u32 Z1557 32),Z2398,Z3635⟩,⟨Z922,Z1822,Z2636,Z3951⟩,⟨(R u85 Z1068 85),(R u37 Z1972 37),(R u120 Z2893 120),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4097,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u120 Z2043 120),(R u121 Z2939 121)⟩,⟨(R Z298 u69 69),(R (R u91 Z1389 91) u123 123),Z2266,Z3326⟩,⟨(R (R Z670 u69 69) u79 79),(R u37 (R u1 Z1678 1) 37),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3697⟩,⟨(R u91 Z971 91),Z1869,Z2687,(R Z3976 u79 79)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4128,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1180,(R u57 Z2080 57),Z3105⟩,⟨(R u1 Z411 1),(R u85 Z1475 85),(R u62 Z2332 62),Z3488⟩,⟨(R (R Z747 u16 16) u143 143),(R u106 Z1756 106),Z2488,Z3823⟩,⟨Z1017,(R u101 Z1898 101),(R u101 (R u85 Z2746 85) 101),Z4000⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4153,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1235,(R (R u106 Z2164 106) u122 122),(R (R (R u62 (R Z3181 u58 58) 62) u64 64) u190 190)⟩,⟨(R u12 Z473 12),(R u32 Z1514 32),Z2382,Z3546⟩,⟨Z894,Z1798,(R Z2591 u122 122),Z3909⟩,⟨(R u21 Z1044 21),(R u101 Z1937 101),(R u120 Z2839 120),Z4024⟩⟩,⟨⟨Z173,(R (R (R Z1314 u28 28) u58 58) u154 154),Z2205,(R Z3259 u123 123)⟩,⟨Z525,Z1569,Z2403,Z3642⟩,⟨Z926,(R (R (R Z1842 u44 44) u52 52) u164 164),(R Z2644 u123 123),Z3955⟩,⟨Z1076,(R u101 Z1986 101),(R u120 Z2902 120),Z4047⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4084,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u21 Z1083 21),(R u101 Z1998 101),(R u120 Z2908 120)⟩,⟨Z183,(R Z1337 u122 122),(R Z2221 u123 123),Z3296⟩,⟨(R u12 Z567 12),(R (R Z1603 u79 79) u96 96),Z2413,Z3661⟩,⟨Z932,Z1847,Z2676,(R Z3962 u79 79)⟩⟩,⟨⟨⟨Z35,Z4105,Z35,Z35⟩,(R u21 Z1140 21),(R u120 Z2049 120),(R u121 Z2944 121)⟩,⟨(R (R Z352 u69 69) u79 79),(R u91 Z1422 91),(R u37 Z2284 37),Z3388⟩,⟨Z698,Z1712,Z2462,Z3750⟩,⟨Z985,(R u37 Z1879 37),(R u120 Z2692 120),Z3983⟩⟩,⟨⟨⟨Z88,Z4135,Z88,Z88⟩,(R u32 Z1196 32),(R u121 Z2102 121),(R u57 Z3118 57)⟩,⟨(R u65 Z440 65),(R u85 Z1493 85),(R u62 Z2345 62),Z3500⟩,⟨(R (R (R Z826 u76 76) u79 79) u96 96),Z1771,Z2548,Z3868⟩,⟨Z1022,(R u37 Z1907 37),(R u120 Z2791 120),Z4005⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4166,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u121 (R u91 Z1265 91) 121),Z2170,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z502,Z1532,Z2388,Z3559⟩,⟨Z901,Z1809,Z2613,Z3941⟩,⟨(R u21 Z1057 21),(R u37 Z1959 37),Z2852,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4088,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u85 Z1106 85),Z2016,(R u57 Z2923 57)⟩,⟨(R Z191 u76 76),(R u91 Z1369 91),(R u106 Z2252 106),Z3317⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R (R (R u32 (R Z1630 u16 16) 32) u64 64) u160 160),Z2425,Z3668⟩,⟨Z943,Z1853,(R u120 Z2680 120),(R Z3968 u79 79)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4109,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1157 85),(R u120 Z2054 120),Z3096⟩,⟨Z400,(R (R Z1446 u76 76) u96 96),(R u101 Z2310 101),Z3417⟩,⟨Z713,(R Z1737 u42 42),Z2478,Z3810⟩,⟨Z995,(R u101 Z1889 101),(R u37 (R u21 Z2710 21) 37),Z3991⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u120 Z1215 120),(R u106 Z2145 106),(R Z3155 u126 126)⟩,⟨(R u65 Z447 65),(R u32 Z1503 32),Z2359,Z3517⟩,⟨(R u21 (R u1 Z847 1) 21),Z1782,(R (R (R Z2565 u52 52) u58 58) u178 178),Z3899⟩,⟨Z1035,(R u37 Z1911 37),Z2806,Z4012⟩⟩,⟨⟨(R u12 Z150 12),(R u121 (R u91 Z1277 91) 121),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3241⟩,⟨(R Z506 u76 76),(R (R Z1552 u96 96) u126 126),Z2392,Z3613⟩,⟨Z908,Z1817,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3947⟩,⟨(R u85 Z1062 85),(R u37 Z1969 37),(R u120 Z2889 120),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u85 Z1110 85),Z2029,(R u57 Z2927 57)⟩,⟨Z287,(R u91 Z1375 91),(R u106 Z2260 106),Z3322⟩,⟨(R Z643 u5 5),(R u37 (R u1 Z1666 1) 37),(R Z2433 u79 79),Z3691⟩,⟨(R u91 Z967 91),Z1866,(R u120 Z2684 120),(R Z3973 u79 79)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4125,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1169 85),Z2059,(R (R Z3101 u122 122) u123 123)⟩,⟨Z405,(R u21 Z1456 21),(R u101 Z2322 101),Z3427⟩,⟨Z743,(R u106 Z1753 106),Z2485,Z3818⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1894 101),(R u101 (R u85 Z2736 85) 101),Z3997⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4148,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u120 Z1224 120),(R u106 Z2156 106),(R u62 Z3178 62)⟩,⟨(R u12 Z462 12),(R u32 Z1511 32),Z2370,Z3524⟩,⟨(R u85 (R u65 Z873 65) 85),Z1791,Z2586,Z3905⟩,⟨Z1039,(R u101 Z1934 101),(R Z2830 u56 56),Z4020⟩⟩,⟨⟨(R u12 Z159 12),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2197,Z3253⟩,⟨(R u12 Z517 12),(R u32 Z1561 32),Z2399,Z3637⟩,⟨Z923,Z1825,Z2639,Z3952⟩,⟨(R u85 Z1069 85),(R u37 Z1974 37),(R u120 Z2894 120),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4098,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1130 21),(R u120 Z2045 120),(R u121 Z2940 121)⟩,⟨(R Z323 u5 5),(R (R u91 Z1390 91) u123 123),(R Z2274 u76 76),Z3327⟩,⟨Z671,(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z2458 u16 16) u44 44) u64 64) u176 176),Z3703⟩,⟨Z972,Z1870,Z2688,(R Z3978 u79 79)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4130,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1182,(R Z2086 u42 42),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u1 Z414 1),(R u85 Z1482 85),Z2333,Z3489⟩,⟨(R (R Z748 u16 16) u143 143),(R u106 Z1758 106),(R u57 Z2490 57),Z3824⟩,⟨Z1018,(R u101 Z1901 101),Z2753,Z4001⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4156,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1242 57),(R (R u106 Z2166 106) u122 122),(R (R (R u62 (R Z3184 u58 58) 62) u64 64) u190 190)⟩,⟨(R Z484 u42 42),(R u62 (R u32 Z1515 32) 62),Z2383,Z3547⟩,⟨Z896,Z1799,(R Z2592 u122 122),Z3913⟩,⟨(R u21 Z1046 21),(R u101 Z1938 101),(R u120 Z2840 120),Z4025⟩⟩,⟨⟨Z174,Z1322,Z2214,(R Z3260 u123 123)⟩,⟨(R Z538 u27 27),Z1573,Z2406,Z3644⟩,⟨Z927,(R (R (R Z1843 u44 44) u52 52) u164 164),(R Z2645 u123 123),Z3956⟩,⟨(R u21 Z1077 21),(R u101 Z1987 101),(R u120 Z2903 120),Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4085,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u21 Z1085 21),(R u101 Z2000 101),(R u120 Z2909 120)⟩,⟨Z186,(R Z1338 u122 122),(R Z2222 u123 123),(R u120 Z3298 120)⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),(R u32 Z1608 32),Z2414,Z3663⟩,⟨Z933,Z1848,Z2677,(R Z3963 u79 79)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4106,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u21 Z1142 21),(R u120 Z2051 120),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z353,(R u91 Z1424 91),(R u37 Z2290 37),Z3390⟩,⟨Z700,Z1724,Z2465,Z3752⟩,⟨Z989,(R u37 Z1880 37),Z2693,Z3984⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4136,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u32 Z1199 32),(R u121 Z2106 121),(R u121 Z3143 121)⟩,⟨(R u65 Z441 65),Z1496,(R u62 Z2349 62),Z3501⟩,⟨Z830,Z1773,Z2560,Z3896⟩,⟨Z1024,(R u37 Z1908 37),(R u120 Z2792 120),Z4006⟩⟩,⟨⟨Z141,(R u121 Z1268 121),Z2181,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u106 Z503 106),Z1543,Z2389,Z3560⟩,⟨Z903,Z1811,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3942⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u37 Z1960 37),Z2858,Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1107 85),Z2020,(R u57 Z2924 57)⟩,⟨Z247,(R u91 Z1370 91),Z2254,Z3318⟩,⟨Z618,(R (R (R u32 (R (R Z1631 u16 16) u28 28) 32) u64 64) u160 160),(R Z2430 u79 79),Z3670⟩,⟨Z946,Z1861,Z2681,(R Z3969 u79 79)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4111,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1166 85),Z2055,Z3097⟩,⟨Z402,Z1447,(R u101 Z2311 101),Z3418⟩,⟨Z720,(R u106 Z1749 106),Z2482,Z3813⟩,⟨Z1001,(R u101 Z1890 101),(R u37 (R u21 Z2716 21) 37),Z3992⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4143,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u120 Z1218 120),(R u106 Z2147 106),(R u62 Z3166 62)⟩,⟨Z455,(R u62 (R u32 Z1504 32) 62),(R u106 Z2362 106),Z3519⟩,⟨(R u21 (R u1 Z849 1) 21),Z1785,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3900⟩,⟨Z1036,(R u37 Z1913 37),Z2823,Z4015⟩⟩,⟨⟨(R u12 Z155 12),Z1288,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3246⟩,⟨Z512,Z1553,Z2394,Z3632⟩,⟨Z920,Z1818,Z2626,Z3948⟩,⟨(R u85 Z1064 85),(R u37 Z1970 37),(R u120 Z2890 120),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4093,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u85 Z1111 85),(R Z2034 u56 56),(R u57 Z2928 57)⟩,⟨Z288,(R u91 Z1381 91),(R u106 Z2261 106),Z3323⟩,⟨Z651,(R u37 (R u1 Z1672 1) 37),Z2435,Z3692⟩,⟨Z969,Z1867,(R u120 Z2685 120),(R Z3974 u79 79)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4126,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1170 85),Z2064,(R (R Z3102 u122 122) u123 123)⟩,⟨Z406,(R u21 Z1458 21),Z2325,Z3428⟩,⟨(R (R Z745 u16 16) u143 143),Z1754,Z2486,Z3820⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1895 101),(R u101 (R u85 Z2742 85) 101),Z3998⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4149,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u120 Z1227 120),(R u106 Z2158 106),(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190)⟩,⟨(R u12 Z470 12),(R u32 Z1512 32),(R u106 Z2373 106),Z3525⟩,⟨(R u85 (R u65 Z875 65) 85),Z1796,(R Z2588 u122 122),Z3906⟩,⟨Z1040,(R u101 Z1935 101),(R u120 Z2837 120),Z4021⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1311 u28 28) u58 58) u154 154),Z2201,Z3257⟩,⟨(R u12 Z519 12),(R u32 Z1562 32),Z2400,Z3639⟩,⟨Z924,Z1831,(R Z2641 u123 123),Z3953⟩,⟨(R u85 Z1073 85),(R Z1983 u167 167),(R u120 Z2899 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4101,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1131 21),Z2046,(R u121 Z2941 121)⟩,⟨Z332,(R (R u91 Z1391 91) u123 123),Z2276,Z3328⟩,⟨(R (R Z692 u16 16) u142 142),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2459 u16 16) u64 64) u176 176),Z3742⟩,⟨(R u91 Z979 91),(R u37 Z1873 37),Z2689,(R Z3980 u79 79)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4132,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u32 Z1187 32),(R u121 (R u106 Z2093 106) 121),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u1 Z421 1),(R u85 Z1487 85),(R u62 Z2339 62),Z3491⟩,⟨(R (R Z749 u16 16) u143 143),Z1761,(R u121 Z2516 121),Z3825⟩,⟨Z1019,(R u101 (R Z1904 u69 69) 101),(R u62 Z2770 62),Z4002⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4157,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1245 57),(R (R u106 Z2167 106) u122 122),Z3211⟩,⟨Z491,(R u62 (R u32 Z1516 32) 62),Z2385,Z3551⟩,⟨Z897,Z1800,(R Z2593 u122 122),Z3915⟩,⟨(R u21 Z1049 21),(R u101 Z1939 101),(R u120 Z2841 120),Z4026⟩⟩,⟨⟨Z177,Z1326,(R Z2217 u123 123),(R Z3262 u123 123)⟩,⟨(R u91 Z554 91),(R Z1579 u27 27),Z2408,Z3645⟩,⟨Z928,(R (R (R Z1844 u44 44) u52 52) u164 164),(R Z2646 u123 123),Z3958⟩,⟨(R u21 Z1078 21),(R u101 Z1995 101),(R u120 Z2905 120),Z4079⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
