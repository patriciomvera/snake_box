import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1245208) (lf 57349) (lf 57349)) (lf 92919941079177) (lf 125908377247941) (lf 1941613)) (node (node (lf 84122371432581) (lf 117661166649416) (lf 84122371432581) (lf 84122371432581)) (lf 62126769446959) (lf 13758931085) (lf 8892402629997261095088)) (node (lf 10256777027746147745798) (lf 30239992635415) (lf 1744981) (lf 3252619)) (node (lf 15101075617) (lf 1135012671898730668) (lf 53332622835744) (lf 3260741))) (node (node (node (lf 11074084997) (lf 1572928) (lf 11074084997) (lf 11074084997)) (lf 1532077) (lf 118211393167559) (lf 132507057627309)) (node (node (lf 112711552868493) (lf 138552827412566) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 16040714383) (lf 1728691)) (node (lf 14429905047) (lf 101717107974313) (lf 119311441649815) (lf 3293463)) (node (lf 99517413531813) (lf 12819325111) (lf 59930162520101) (lf 3178845))) (node (node (node (lf 11208302727) (lf 125355600674856) (lf 11208302727) (lf 11208302727)) (lf 11611185293) (lf 40136939708425) (lf 16175194343)) (node (lf 7674638256168252850312) (lf 1466419) (lf 123709085573321) (lf 68727664902204)) (node (lf 7969714099905612644488) (lf 4094124083) (lf 123709622395033) (lf 3211559)) (node (lf 56628003282983) (lf 106115691421873) (lf 61029808365639) (lf 3178861))) (node (node (node (lf 22541666164741) (lf 116560447045686) (lf 22541666164741) (lf 22541666164741)) (lf 4058562945784431820814) (lf 745551) (lf 62129789829200)) (node (lf 99516071190661) (lf 33538661834789) (lf 8855446076609906966728) (lf 16779165886)) (node (lf 104464343318670) (lf 68723570860085) (lf 6510256205) (lf 3309875)) (node (lf 127005875364007) (lf 55530505183301) (lf 1071983720075411622) (lf 3309947)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (lf 128104447385737) (lf 954875284611965060) (lf 68727060930637)) (node (node (lf 110511187370117) (lf 131954818023496) (lf 110511187370117) (lf 110511187370117)) (lf 62125695672361) (lf 5436465223) (lf 1007715)) (node (lf 118207768879251) (lf 30239925518358) (lf 118761551708356) (lf 3326211)) (node (lf 123708011454609) (lf 11732417495893935570990) (lf 123709555343520) (lf 3227975))) (node (node (node (lf 11074183301) (lf 1835104) (lf 11074183301) (lf 11074183301)) (lf 3288703013) (lf 118210990497927) (lf 139104127393965)) (node (node (lf 13892722831) (lf 138553498501216) (lf 13892722831) (lf 13892722831)) (lf 106114751766697) (lf 62127843434569) (lf 8389615675)) (node (lf 2147688470) (lf 101717107875993) (lf 972895731106496662) (lf 3326235)) (node (lf 125906229469349) (lf 12819292335) (lf 59380406698020) (lf 3293533))) (node (node (node (lf 13355835527) (lf 100067638165556) (lf 13355835527) (lf 13355835527)) (lf 15906218125) (lf 43985364631560) (lf 16175194287)) (node (lf 369322658980085779) (lf 3959873587) (lf 123709085573265) (lf 1153060609606910140)) (node (lf 7969822190145161560200) (lf 8254906427) (lf 1008925627905540248) (lf 3326247)) (node (lf 56628540203047) (lf 106115557105825) (lf 60480052543526) (lf 3309933))) (node (node (node (lf 40133852274697) (lf 126456051843126) (lf 40133852274697) (lf 40133852274697)) (lf 16040468655) (lf 1794255) (lf 62129655382064)) (node (lf 810731505810817156) (lf 4026966052) (lf 5839167571) (lf 17248952545)) (node (lf 35736342700049) (lf 68723570810925) (lf 1567305452923551820) (lf 3277117)) (node (lf 1035927981531652230) (lf 55530236715013) (lf 132506789404873) (lf 92368640737296)))) (node (node (node (node (lf 1089541) (lf 123155503644696) (lf 1089541) (lf 1089541)) (lf 8560118005452542083208) (lf 56630151028807) (lf 13429734148748914294828)) (node (node (lf 110512261177481) (lf 125358553464916) (lf 110512261177481) (lf 110512261177481)) (lf 62126769446953) (lf 7449731143) (lf 811059)) (node (lf 100615582834823) (lf 100617327796375) (lf 118761551593620) (lf 3227913)) (node (lf 29139809902597) (lf 1432179320012849198) (lf 1153045214162190496) (lf 3195211))) (node (node (node (lf 1105927) (lf 2064508) (lf 1105927) (lf 1105927)) (lf 7315234853) (lf 127008023044231) (lf 1957999)) (node (node (lf 927837190414786694) (lf 131956831289446) (lf 927837190414786694) (lf 927837190414786694)) (lf 132504104607917) (lf 62127843418185) (lf 16980598971)) (node (lf 119307280507017) (lf 106115288604825) (lf 119311441764553) (lf 3293473)) (node (lf 125905692565637) (lf 35738356260913) (lf 128108474179749) (lf 3244383))) (node (node (node (lf 7305658333200028598407) (lf 117659824472116) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4228259887) (lf 8560262142083443769540) (lf 131407143362735)) (node (lf 12013723795) (lf 12282405043) (lf 114912724066449) (lf 17249034479)) (node (lf 14698111123) (lf 16845873339) (lf 1007707) (lf 3260715)) (node (lf 10847144912192706764806) (lf 7121298999747529801888) (lf 131407277777095) (lf 3260783))) (node (node (node (lf 79791760533807327459983364) (lf 116561118134336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 12819226767) (lf 663629) (lf 132507192074417)) (node (lf 30238247673875) (lf 846777897163571364) (lf 5839151123) (lf 141304224686273)) (node (lf 1297071879269580816) (lf 106115557187765) (lf 53332690001999) (lf 3211583)) (node (lf 26940786663433) (lf 11953868503918762827780) (lf 132506789388457) (lf 109960827043856)))) (node (node (node (node (lf 4630814725) (lf 138548666662936) (lf 4630814725) (lf 4630814725)) (lf 483373) (lf 56630687948871) (lf 132507057823949)) (node (node (lf 1207006484530069517) (lf 123159664394326) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 91882494582086001678942224) (lf 14027448519) (lf 2056403)) (node (lf 14429642899) (lf 828762948696850582) (lf 51682885648454) (lf 3195149)) (node (lf 55528894275589) (lf 12953575607) (lf 15504023779) (lf 3342667))) (node (node (node (lf 2617434119) (lf 109962437656616) (lf 2617434119) (lf 2617434119)) (lf 12685025453) (lf 1035945575462789254) (lf 61029808201775)) (node (lf 6493974569610265067656) (lf 132503030800529) (lf 62127843385361) (lf 2072701)) (node (lf 119307817394313) (lf 864792845495894168) (lf 119311441666201) (lf 3227941)) (node (lf 1026919682631049348) (lf 35738289143856) (lf 1044961022799544484) (lf 3162467))) (node (node (node (lf 40133852209159) (lf 131953475846196) (lf 40133852209159) (lf 40133852209159)) (lf 3154436111) (lf 8560262142083443769480) (lf 62129856946257)) (node (lf 7748434236364146507923) (lf 12282388627) (lf 132506252353737) (lf 17181917422)) (node (lf 12819112087) (lf 9224227824150620029082) (lf 137453652033690) (lf 3211569)) (node (lf 127005338443943) (lf 9445602264933327044768) (lf 1071984270166999238) (lf 3252619))) (node (node (node (lf 110510650499207) (lf 126456722931776) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 14027432133) (lf 141303419314385)) (node (lf 47832447000599) (lf 846777897163456660) (lf 14698602707) (lf 3162371)) (node (lf 12953329817) (lf 139101174472885) (lf 6510338129) (lf 3350935)) (node (lf 26391030841352) (lf 125907840344261) (lf 1080992019110461608) (lf 125353990062096))))) (node (node (node (node (node (lf 155653) (lf 92369177608216) (lf 155653) (lf 155653)) (lf 128104447402149) (lf 117111747289221) (lf 68727060930661)) (node (node (lf 92918464454789) (lf 123158724870216) (lf 92918464454789) (lf 92918464454789)) (lf 62125695688721) (lf 15906480269) (lf 9445818464107209818288)) (node (lf 10256777044238822162438) (lf 34638307581975) (lf 5704925252) (lf 3260675)) (node (lf 106113677861009) (lf 1564735) (lf 141302345441489) (lf 3293509))) (node (node (node (lf 13221568645) (lf 1638472) (lf 13221568645) (lf 13221568645)) (lf 1532079) (lf 127007486189767) (lf 139104127590605)) (node (node (lf 112161729912964) (lf 125359358771296) (lf 112161729912964) (lf 112161729912964)) (lf 106114751783057) (lf 1071971074416623758) (lf 137454121795762)) (node (lf 118209782145159) (lf 101717107974297) (lf 118211661586583) (lf 3326231)) (node (lf 95119098552453) (lf 12819325111) (lf 55531981545509) (lf 3195229))) (node (node (node (lf 13355786375) (lf 126455112319016) (lf 13355786375) (lf 13355786375)) (lf 15906218149) (lf 44535120453641) (lf 132507192058063)) (node (lf 7674638256168252833928) (lf 3691421747) (lf 132505178595529) (lf 139105067180221)) (node (lf 7969822190145161576596) (lf 8254890043) (lf 1008925627905638600) (lf 3227943)) (node (lf 30239321546759) (lf 141300197744829) (lf 56631493189671) (lf 3195245))) (node (node (node (lf 40133852209157) (lf 117659958689846) (lf 40133852209157) (lf 40133852209157)) (lf 11879702695) (lf 181425459019852) (lf 62129789829168)) (node (lf 117108257235077) (lf 32988906012708) (lf 8855446076609906933904) (lf 17249050865)) (node (lf 104464343285902) (lf 35738221977645) (lf 8389402709) (lf 3178813)) (node (lf 127005875298439) (lf 42336097181701) (lf 132506789404901) (lf 3342715)))) (node (node (node (node (lf 1204357) (lf 109961363914776) (lf 1204357) (lf 1204357)) (lf 6789194545579406164104) (lf 1026932878649892996) (lf 68727060930605)) (node (node (lf 110512261111941) (lf 138551887888456) (lf 110512261111941) (lf 110512261111941)) (lf 35737416605713) (lf 6376005711) (lf 1007699)) (node (lf 10268893319) (lf 34088551759894) (lf 118761551708308) (lf 3350935)) (node (lf 1351717) (lf 1432179870104240182) (lf 140752589619360) (lf 3293511))) (node (node (node (lf 13221666949) (lf 1867876) (lf 13221666949) (lf 13221666949)) (lf 4094042157) (lf 127007083520135) (lf 1080994217999302828)) (node (node (lf 11745222791) (lf 126459138850916) (lf 11745222791) (lf 11745222791)) (lf 97318390276241) (lf 62128917192783) (lf 1702428837122097210)) (node (lf 1677901832) (lf 106115288703145) (lf 118761685827734) (lf 3178785)) (node (lf 125905424130181) (lf 1564855) (lf 55531914428452) (lf 3342685))) (node (node (node (lf 11208417415) (lf 105565196386356) (lf 11208417415) (lf 11208417415)) (lf 8707709976289488437388) (lf 43985364615176) (lf 132507191861423)) (node (lf 10134659219) (lf 3691405331) (lf 132505178595473) (lf 140754468946108)) (node (lf 155037179535378) (lf 4501284810151336230938) (lf 1008925627771322520) (lf 3162411)) (node (lf 56628540137479) (lf 141300197728433) (lf 56631426072614) (lf 3342701))) (node (node (node (lf 40134926016521) (lf 131953610063926) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 14631420108) (lf 141303419363565)) (node (lf 954846693886673028) (lf 103916265447603) (lf 6107603027) (lf 17248952513)) (node (lf 53328528744465) (lf 11658630518499585720364) (lf 1567320846489043020) (lf 3309885)) (node (lf 1384489) (lf 55531042086981) (lf 132506789404841) (lf 98965710602256)))) (node (node (node (node (lf 2483101701) (lf 125354526933016) (lf 2483101701) (lf 2483101701)) (lf 8560118009301034123400) (lf 56630687899719) (lf 13429788193594314162220)) (node (node (lf 110512261243017) (lf 126458065109076) (lf 110512261243017) (lf 110512261243017)) (lf 62125695639569) (lf 7449862223) (lf 679987)) (node (lf 118207768879239) (lf 105015642742935) (lf 1761367) (lf 3293449)) (node (lf 55528894308389) (lf 106115691405495) (lf 1859683) (lf 3244363))) (node (node (node (lf 1543577607) (lf 98967321215016) (lf 1543577607) (lf 1543577607)) (lf 4094009357) (lf 1035945575865450695) (lf 62129856897103)) (node (node (lf 1187857) (lf 138553901154406) (lf 1187857) (lf 1187857)) (lf 132503030833297) (lf 62128917192781) (lf 2056411)) (node (lf 88520954912905) (lf 864792845495992488) (lf 119311441764505) (lf 3326241)) (node (lf 125906229436549) (lf 35738356260897) (lf 130307497435301) (lf 3277151))) (node (node (node (lf 1122313) (lf 123157382692916) (lf 1122313) (lf 1122313)) (lf 3288719375) (lf 7969930299079227113608) (lf 16040714415)) (node (lf 14161207443) (lf 12550840499) (lf 132506252353741) (lf 17249034431)) (node (lf 14698373275) (lf 12819325083) (lf 8255168603) (lf 3309867)) (node (lf 10847144912193109417990) (lf 9445602264933595545776) (lf 131407277777063) (lf 3285391))) (node (node (node (lf 79791760605864921497911300) (lf 117660629778496) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 16040583343) (lf 630853) (lf 141303419363537)) (node (lf 47830433718291) (lf 846777897163571348) (lf 14430150867) (lf 141304224555201)) (node (lf 1297089471455625232) (lf 139101174472891) (lf 1576312652513886286) (lf 3277119)) (node (lf 26940786647049) (lf 11953940561512800755716) (lf 128108474212521) (lf 116557896908816)))) (node (node (node (node (lf 306264566675865605) (lf 1376296) (lf 306264566675865605) (lf 306264566675865605)) (lf 483375) (lf 56630687883271) (lf 132507057823917)) (node (node (lf 1207006484530044932) (lf 125358687682646) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 91882494649641645491191824) (lf 16040730831) (lf 2056371)) (node (lf 118209782145171) (lf 855785096552431766) (lf 51682885648406) (lf 3211543)) (node (lf 10773132750418941878276) (lf 12953575607) (lf 15436906723) (lf 3178833))) (node (node (node (lf 4764917767) (lf 116559507521576) (lf 4764917767) (lf 4764917767)) (lf 11879686285) (lf 1035945575865442438) (lf 1648379043718676558)) (node (lf 7674566190327676371080) (lf 132504104607889) (lf 62128917192721) (lf 8389615725)) (node (lf 119309428072601) (lf 864792845361676440) (lf 123709622493385) (lf 3309861)) (node (lf 1368103) (lf 35738289143840) (lf 1062975421309026468) (lf 3228003))) (node (node (node (lf 40134925950983) (lf 138550545711156) (lf 40134925950983) (lf 40134925950983)) (lf 7449468967) (lf 8560262142083443753096) (lf 62129856946225)) (node (lf 99516071190675) (lf 12550824083) (lf 123709085524113) (lf 140754267521214)) (node (lf 855771900466610318) (lf 1548349) (lf 6510305365) (lf 3244337)) (node (lf 100616656707719) (lf 9445602263833815416992) (lf 1071984270166999206) (lf 3187075))) (node (node (node (lf 92919001325703) (lf 131954281152576) (lf 92919001325703) (lf 92919001325703)) (lf 35737416622121) (lf 15906513101) (lf 141303419314353)) (node (lf 47832446984211) (lf 1499191) (lf 14430134419) (lf 3187075)) (node (lf 15100813465) (lf 139101174472877) (lf 6510338081) (lf 3178821)) (node (lf 26391030824968) (lf 125908377215173) (lf 1049465172316979368) (lf 126453501706256))))) (node (node (node (node (node (lf 155655) (lf 98966247473176) (lf 155655) (lf 155655)) (lf 101716705222823) (lf 125907840311429) (lf 62129722662989)) (node (node (lf 110510650499205) (lf 125357748158536) (lf 110510650499205) (lf 110510650499205)) (lf 35737416605737) (lf 1062963875027648652) (lf 9445818464106941382832)) (node (lf 10268893331) (lf 34088551858214) (lf 119311307530389) (lf 3293443)) (node (lf 123705863905425) (lf 35738356244535) (lf 141302345441441) (lf 3342661))) (node (node (node (lf 11074117765) (lf 1736788) (lf 11074117765) (lf 11074117765)) (lf 12483674284) (lf 113812943986823) (lf 139104127590573)) (node (node (lf 9731956871) (lf 126458870415456) (lf 9731956871) (lf 9731956871)) (lf 132504104607919) (lf 1712209) (lf 2056315)) (node (lf 1253401) (lf 106115288719529) (lf 118761685926086) (lf 3244315)) (node (lf 125905692598437) (lf 1564859) (lf 59930162274341) (lf 3244381))) (node (node (node (lf 10134610055) (lf 131952670539816) (lf 10134610055) (lf 10134610055)) (lf 12684992653) (lf 43985364631620) (lf 132507192058031)) (node (lf 1812127763) (lf 3959857203) (lf 114912858284177) (lf 141304224653501)) (node (lf 7969822186296669536392) (lf 4228341811) (lf 1008925627905638552) (lf 3260711)) (node (lf 56628540153895) (lf 141300197744817) (lf 61029808136231) (lf 3244397))) (node (node (node (lf 40134925950981) (lf 123157516910646) (lf 40134925950981) (lf 40134925950981)) (lf 12819243183) (lf 1695949) (lf 508967238280806448)) (node (lf 117110136316053) (lf 4026966066) (lf 8855446076609772716176) (lf 17249050849)) (node (lf 104463940632718) (lf 68723839311925) (lf 8389402701) (lf 3195197)) (node (lf 819750800968704134) (lf 55531042054213) (lf 128108608659657) (lf 83572547584016)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (lf 8560118009301034123428) (lf 1630279) (lf 68726792429645)) (node (node (lf 92919001391241) (lf 117661971955796) (lf 92919001391241) (lf 92919001391241)) (lf 62126769446957) (lf 7449747535) (lf 1007667)) (node (lf 12282175639) (lf 105015777091751) (lf 972894631594852500) (lf 3178761)) (node (lf 29140078370853) (lf 1432179870104240174) (lf 140752589553824) (lf 3342663))) (node (node (node (lf 13221798021) (lf 1884262) (lf 13221798021) (lf 13221798021)) (lf 7315267629) (lf 127008023109831) (lf 1135039063399170220)) (node (node (lf 13892706439) (lf 131956697071716) (lf 13892706439) (lf 13892706439)) (lf 132503030833321) (lf 53331750412305) (lf 2072827)) (node (lf 17593863946248) (lf 106115288703129) (lf 118211594469526) (lf 3211553)) (node (lf 99517413499013) (lf 1564847) (lf 59380406452260) (lf 3162463))) (node (node (node (lf 13355901063) (lf 109963242962996) (lf 13355901063) (lf 13355901063)) (lf 1433647) (lf 114912455614661) (lf 16040911055)) (node (lf 10403094675) (lf 3959840787) (lf 123709085556937) (lf 139105000063164)) (node (lf 155037179789339) (lf 12819341499) (lf 778331) (lf 3195179)) (node (lf 10846928735012546469894) (lf 141300197728417) (lf 60480052314150) (lf 3211631))) (node (node (node (lf 40134926082057) (lf 138550679928886) (lf 40134926082057) (lf 40134926082057)) (lf 11745419407) (lf 1679437) (lf 132507192107217)) (node (lf 954862087049461892) (lf 103916265447589) (lf 5704933395) (lf 17248821441)) (node (lf 53330676293657) (lf 11658900736126696767532) (lf 1567320846086340684) (lf 3326269)) (node (lf 26940786663461) (lf 55531042021381) (lf 128108608430249) (lf 100065222246416)))) (node (node (node (node (lf 4630585349) (lf 126454038577176) (lf 4630585349) (lf 4630585349)) (lf 8560118009301034107016) (lf 47833655336967) (lf 13429788191944442740780)) (node (node (lf 7379454313395251101828) (lf 131955623329876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 62126769446929) (lf 6375989263) (lf 67076786634802)) (node (lf 118209782161559) (lf 855785096552530086) (lf 47834326425623) (lf 3326217)) (node (lf 55528088969221) (lf 12953575611) (lf 6913040483) (lf 3260747))) (node (node (node (lf 2617319431) (lf 100066832859176) (lf 2617319431) (lf 2617319431)) (lf 7315365933) (lf 963883583378350214) (lf 62129856897071)) (node (node (lf 26940249612297) (lf 138554572243056) (lf 26940249612297) (lf 26940249612297)) (lf 106114751733905) (lf 62128917192777) (lf 2056379)) (node (lf 101715631349909) (lf 864792845495992472) (lf 123709622509769) (lf 3178789)) (node (lf 810742502202318980) (lf 35738356162593) (lf 1062977070778040516) (lf 3293535))) (node (node (node (lf 40133315338247) (lf 125356405981236) (lf 40133315338247) (lf 40133315338247)) (lf 7449485359) (lf 8560226109437932765320) (lf 1080995317645164718)) (node (lf 12013756563) (lf 12148170899) (lf 123709085556881) (lf 17248936127)) (node (lf 119859250946194) (lf 12550824091) (lf 14698569883) (lf 3326251)) (node (lf 100617059377319) (lf 9445602264933595545760) (lf 128108608413863) (lf 3309935))) (node (node (node (lf 84122371432583) (lf 123158187999296) (lf 84122371432583) (lf 84122371432583)) (lf 16040452239) (lf 7315497029) (lf 141303419347153)) (node (lf 30238247673863) (lf 828761849185206420) (lf 14698586323) (lf 141303419248833)) (node (lf 1297089473536073744) (lf 139100906021045) (lf 1576312102422495310) (lf 3309887)) (node (lf 26391030841380) (lf 11953940565911115702276) (lf 132506789159081) (lf 117657408552976)))) (node (node (node (node (lf 9463472261) (lf 1474612) (lf 9463472261) (lf 9463472261)) (lf 163831125229612) (lf 12027736546106405347334) (lf 139104396091597)) (node (node (lf 95117487743109) (lf 126458199326806) (lf 95117487743109) (lf 95117487743109)) (lf 106114751783081) (lf 16040714439) (lf 1859795)) (node (lf 12282159239) (lf 855784546461073558) (lf 47834259308566) (lf 3227927)) (node (lf 10773348923201055662084) (lf 12953575599) (lf 1876069) (lf 3211601))) (node (node (node (lf 4765048839) (lf 117659019165736) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 1646665) (lf 1648379043718479918)) (node (lf 7674638247921714299016) (lf 8855301943827497320616) (lf 101553901283135817486237712) (lf 8389615677)) (node (lf 119309428007049) (lf 1531963) (lf 123709622493337) (lf 3326245)) (node (lf 30239724216359) (lf 35738289045536) (lf 1062977070777794724) (lf 3309923))) (node (node (node (lf 13745036271621) (lf 105565330604086) (lf 13745036271621) (lf 13745036271621)) (lf 4228243471) (lf 647245) (lf 62129856716849)) (node (lf 117108257235091) (lf 837769598330101906) (lf 132505178546321) (lf 17181917374)) (node (lf 87971266216078) (lf 35738222026805) (lf 8389402715) (lf 3326257)) (node (lf 127005875314855) (lf 1613893) (lf 1044962122311188646) (lf 3219847))) (node (node (node (lf 110511187370119) (lf 138551351017536) (lf 110511187370119) (lf 110511187370119)) (lf 26941189333009) (lf 14027432077) (lf 9445818464107210014928)) (node (lf 47832446984199) (lf 34638307680295) (lf 14698569875) (lf 3195139)) (node (lf 12953329809) (lf 139100905971885) (lf 53332689952801) (lf 3195205)) (node (lf 97318121824421) (lf 117111478853765) (lf 1080992019110232232) (lf 131951059927056))))) (node (node (node (node (node (lf 141838207991812) (lf 100065759117336) (lf 141838207991812) (lf 141838207991812)) (lf 97318121808009) (lf 125908377182341) (lf 62129722662957)) (node (node (lf 92919001325701) (lf 126457259802696) (lf 92919001325701) (lf 92919001325701)) (lf 26941055115281) (lf 1695823) (lf 9445818463007429755056)) (node (lf 100615582834835) (lf 34088551858198) (lf 117112149942421) (lf 3318163)) (node (lf 123708011454617) (lf 35738356211759) (lf 140752589619408) (lf 3211591))) (node (node (node (lf 13221601413) (lf 1753174) (lf 13221601413) (lf 13221601413)) (lf 1417261) (lf 127008023060679) (lf 130307497500845)) (node (node (lf 11745239183) (lf 131956428636256) (lf 11745239183) (lf 11745239183)) (lf 132503030849681) (lf 53331750412361) (lf 8389615707)) (node (lf 18143619768329) (lf 106115288719513) (lf 118761685926038) (lf 3277083)) (node (lf 99517145063557) (lf 12819292335) (lf 59380406698052) (lf 3277149))) (node (node (node (lf 11208351879) (lf 138549740404776) (lf 11208351879) (lf 11208351879)) (lf 15906349229) (lf 40136872591368) (lf 16175194319)) (node (lf 3422740499) (lf 3557187603) (lf 132506252353743) (lf 140754468946156)) (node (lf 7969822190145161576584) (lf 4228341787) (lf 977398781112287384) (lf 3309863)) (node (lf 56627600613383) (lf 141300197744801) (lf 60480052543558) (lf 3260781))) (node (node (node (lf 22541666230281) (lf 125356540198966) (lf 22541666230281) (lf 22541666230281)) (lf 11879702671) (lf 1794253) (lf 62129789599792)) (node (lf 117110136283269) (lf 3557179428) (lf 1728595) (lf 17249050817)) (node (lf 1318945) (lf 68723839311917) (lf 8389304397) (lf 3244349)) (node (lf 1035923583082487942) (lf 46734143692805) (lf 128108608659625) (lf 1179664)))) (node (node (node (node (lf 9798992004) (lf 117657945423896) (lf 9798992004) (lf 9798992004)) (lf 8560081976655523119240) (lf 47834058006599) (lf 68726792429613)) (node (node (lf 110511187435657) (lf 123159530176596) (lf 110511187435657) (lf 110511187435657)) (lf 35737416572945) (lf 6375989319) (lf 811091)) (node (lf 14429659287) (lf 105015777091735) (lf 117112082825364) (lf 3211529)) (node (lf 55528357437477) (lf 1432179870104207406) (lf 1153045214162190496) (lf 3162443))) (node (node (node (lf 7231862348606289805445) (lf 1966192) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 4094009381) (lf 118211393151111) (lf 1135037413527748780)) (node (node (lf 13892968591) (lf 138553766936676) (lf 13892968591) (lf 13892968591)) (lf 106114751766673) (lf 53331750395977) (lf 16980599003)) (node (lf 2147688456) (lf 101716973658265) (lf 123709622509781) (lf 3244321)) (node (lf 125906229502117) (lf 1581121) (lf 125909316706469) (lf 3211615))) (node (node (node (lf 13356032135) (lf 116560312827956) (lf 13356032135) (lf 13356032135)) (lf 3288719399) (lf 119310502125765) (lf 16040911023)) (node (lf 14161191059) (lf 11289668611578937106450) (lf 132505178579145) (lf 140754468831420)) (node (lf 12550627475) (lf 12685107355) (lf 745555) (lf 3244331)) (node (lf 10847144907794660253702) (lf 141300197630113) (lf 128108608643271) (lf 3244399))) (node (node (node (lf 79790579942186610048679940) (lf 109964048269376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 5436448837) (lf 141303419363561)) (node (lf 1237015) (lf 103915996881045) (lf 6107619411) (lf 141304224686305)) (node (lf 53330676293649) (lf 11658900734477227950124) (lf 53332690034775) (lf 3162431)) (node (lf 22542605918217) (lf 11953940565911115726917) (lf 132506789388489) (lf 105562780467216)))) (node (node (node (node (lf 4630618117) (lf 131951596797976) (lf 4630618117) (lf 4630618117)) (lf 385069) (lf 56629748359175) (lf 139104396091621)) (node (node (lf 7379454317793297612932) (lf 138552693194836) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 91880723694654925561987088) (lf 4058707078566841466894) (lf 2056419)) (node (lf 12282159251) (lf 855785096552530070) (lf 52232641372183) (lf 3178765)) (node (lf 55528894341157) (lf 106115691372719) (lf 194620404039779) (lf 3293515))) (node (node (node (lf 4764803079) (lf 105564391079976) (lf 4764803079) (lf 4764803079)) (lf 11879686309) (lf 1035941177416278150) (lf 62129856700463)) (node (lf 2951695233922430500872) (lf 132504104607913) (lf 53331750363153) (lf 16846119099)) (node (lf 119307280490633) (lf 833265998702641304) (lf 123709622509721) (lf 3195173)) (node (lf 1026915284316102788) (lf 35738221944865) (lf 1062977070778040484) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 126455917625396) (lf 22541666164743) (lf 22541666164743)) (lf 4228243495) (lf 8560262138234951729288) (lf 1974385)) (node (lf 14161240211) (lf 12550856883) (lf 132505178579089) (lf 16846282943)) (node (lf 10805797015) (lf 16845856923) (lf 16846119067) (lf 3178801)) (node (lf 96218610196615) (lf 9445602264933595480224) (lf 131407143297191) (lf 3342703))) (node (node (node (lf 92918464454791) (lf 125357211287616) (lf 92918464454791) (lf 92918464454791)) (lf 8781505959783715618958) (lf 893005) (lf 132507057660081)) (node (lf 47830433718279) (lf 846776247694688404) (lf 14295916691) (lf 1157563658807279808)) (node (lf 10805780625) (lf 106115557138605) (lf 1843297) (lf 3326271)) (node (lf 22542538801160) (lf 117111747322053) (lf 1080992019110461640) (lf 123154966773776)))) (node (node (node (node (lf 10000343173) (lf 1490998) (lf 10000343173) (lf 10000343173)) (lf 1433773) (lf 12027736550504451858438) (lf 139104396091565)) (node (node (lf 112709673787525) (lf 131955757547606) (lf 112709673787525) (lf 112709673787525)) (lf 97318524493969) (lf 13893165199) (lf 1859763)) (node (lf 14429642887) (lf 106115288719541) (lf 51682885550102) (lf 3277079)) (node (lf 10773348927599370608644) (lf 1581247) (lf 59930162520133) (lf 3260753))) (node (node (node (lf 10134560903) (lf 123156577386536) (lf 10134560903) (lf 10134560903)) (lf 12684992677) (lf 44535120453701) (lf 1648378493358686254)) (node (lf 7674638256168252850316) (lf 8855234388183685070992) (lf 101553901350691461298487312) (lf 8389500989)) (node (lf 6789122479188201341064) (lf 4228358203) (lf 119311307448473) (lf 3162407)) (node (lf 25841275035655) (lf 35738154827808) (lf 1892455) (lf 3342691))) (node (node (node (lf 40133315338245) (lf 109963377180726) (lf 40133315338245) (lf 40133315338245)) (lf 7449600047) (lf 745549) (lf 62129722499121)) (node (lf 117110136283283) (lf 1482805) (lf 132506252353681) (lf 17181819070)) (node (lf 104464343318678) (lf 68723839311931) (lf 8389353557) (lf 3227955)) (node (lf 127004935774343) (lf 46734412161093) (lf 1071984270166769830) (lf 3277179))) (node (node (node (lf 110512261111943) (lf 116561655005256) (lf 110512261111943) (lf 110512261111943)) (lf 62125695688745) (lf 15906480325) (lf 9445818464107210014896)) (node (lf 10256632912558071889926) (lf 34638307680279) (lf 981902380739747986) (lf 3227907)) (node (lf 15100813457) (lf 864795044787683500) (lf 6510223393) (lf 3227973)) (node (lf 101716168335525) (lf 125907571875973) (lf 1080992018976014504) (lf 138548129792016))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x146245bc4130a31 0xc5a45cc4190ae2 0x13a428d48bb85a2 0xe541ce8224917b) (w 0x23063768590917f 0xc22461c2c305c9 0x147a462c5cb0d22 0x1a7c2ed48c78826)) (q (w 0x232e07c81289193 0x146a466c6990db1 0x1a6428548cf8d26 0xb0c18348d18d8e) (w 0x235635686c691a7 0x3a46bc10f0a4d 0x236e08288d98216 0x143246ec4210a55))) (q (q (w 0x55246fc0e707fa 0x1d12470c2d905ae 0x185c42a47458fa6 0x21f2471c85910b6) (w 0x51a472c8a90302 0xcb441b48e782f6 0x5e40a348e9865e 0x23b62ca85c691d7)) (q (w 0x1b2a477c33111d5 0x142a478c6ad0dce 0x185c46a48f381ca 0x21f443d887711eb) (w 0x23e63ee879091ef 0x1b2a3e3c7d30f8d 0xde447848fb8d5a 0x23fe376858a91fb)))) (q (q (q (w 0xdf436549018302 0x892481c6e50d5a 0x14fc4474905875a 0x14f443f49079106) (w 0x2262483c9070a82 0x2202484c8830a72 0x242648485370a82 0x5ec41f88ef10e9)) (q (w 0xeac18d48ef828e 0x56e1d5815a9217 0x21da486c3ab062d 0x243e41b886f0be6) (w 0x2446437853f10e1 0x2172489c5f30b69 0x20d248ac8370652 0x245648a83270662))) (q (q (w 0x201c40183251011 0x109c2ee4917922a 0x246e486885c9233 0xb9a48ec4270a51) (w 0xfdc284491f8586 0x21bc2a088749243 0x249635686c89247 0x23ea493c4290a55)) (q (w 0x23ac41049298dca 0x24b60d082249257 0x24be40e80e51049 0x206a498c2a90449) (w 0x4c48f49338662 0x97412c8304926b 0x24de1fb851084bb 0xef249cc4d90b21))))) (q (q (q (q (w 0x1504414493b8706 0x1804366493d9046 0x250630b86ce927f 0x20ca383c7070e41) (w 0x1c86474884b0662 0x23a642c80e51129 0x118c3a987b70f2d 0x19241124943843a)) (q (w 0x251e1b9837b128b 0x252606f82d505e5 0x1b2a4a5c429001d 0xe7c1ec494d86f2) (w 0x1c2c3aa494f82f2 0x13cc2854755843a 0x254e0ed831a92a3 0x13a428149558732))) (q (q (w 0x25661cf816292af 0x1c724adc6910b55 0xca4424471d8fb2 0xc8c41a495d9066) (w 0x207a4aec95d065e 0x258640d895f8652 0x258e22b847908b1 0x892391c70b0e45)) (q (w 0x18743674965846e 0x25a616c800e92cf 0xc5a4b5c3a30449 0x61c425496d8732) (w 0x16542d5496f90a6 0x25ce30086ce92e3 0x15624bac6a10631 0x5e409f49778d5e)))) (q (q (q (w 0x25ee349850292f3 0x163a3a9c7530439 0x77c109497d82f6 0x25a418c497f8bda) (w 0x25624c0c1dd0856 0x41c00749598302 0x23c0a049838222 0x261e0b383be930b)) (q (w 0x16e24c4c295077d 0x1adc351498b87f6 0x118c47c87cc8d6f 0x263e35686d8931b) (w 0x1bfa4c8c06b0fc9 0x1c3a789938fb2 0x16e4121862c932b 0xdf411249978b6a))) (q (q (w 0xbd4350850e9333 0x26661ba89989337 0x118c00389930f25 0x267634d86e09327) (w 0x16a24cfc7d90f25 0x188c2da49a18d12 0x269631185b69347 0xb6e16d86b10d45)) (q (w 0x1c224d3c2c30609 0xb5406c47098e16 0x1c2e34785a681b3 0xbcc1d0823f0449) (w 0xe8616888bb05ea 0x7d24d4c2d70d45 0xb5c11249ab8326 0x26be2748518935b)))))) (q (q (q (q (q (w 0x16aa4d8c6af0d45 0xf9443749b38326 0x188423549b590ee 0x26de342867f0932) (w 0x26e6342823d0cf9 0x792317c67d0c5e 0x892102c263040a 0xd941df49bb8d6a)) (q (w 0x26fe30586c0937b 0x7e24e0c279077d 0x1bfc00349c38522 0x129434246ff8e02) (w 0x221430188888e03 0x271e033812c938b 0x111a35bc4f90d6d 0xf9442a49c980da))) (q (q (w 0x1d543eb49cb909a 0x273e0778128939b 0x274643383e510bd 0x208a4e9c2790779) (w 0x275e40d89d580da 0x27660f089ad062d 0x8924edc2d105e1 0x12d422449dd83b2)) (q (w 0x8724f0c06d13bf 0x12d42224995932a 0x1d3e3a7821c93c7 0x169a4f2c6910609) (w 0x1e4c23149e78d12 0x27a61b882248f27 0x8924f5c3e50889 0x189c2db49ed8556)))) (q (q (q (w 0x27c614889aa93df 0xbca4f9c97b05cd 0x35416e49f5847e 0x12d425d87f081ab) (w 0x1b403487e893ef 0x27e631285b68fd3 0x1a4fdc16d1041 0x1b8237cc6fb0df2)) (q (w 0x3d409646fb8d66 0x27fe35686da93fb 0xc22500c3830615 0x14c0964a038586) (w 0x281e3498308940b 0x101c2dc4a098a3a 0x2836349851c9417 0x283e12383510701))) (q (q (w 0x7da508c3ab0dc1 0x3bc2934a138326 0x285e1608316942b 0x1a8a509c06d1425) (w 0x1b8250cc4f705b2 0x77441b4a1b874a 0x13cc2934a1d90ba 0xd5c1aa86a2943f)) (q (w 0x182c1b486c086af 0x118c47c87ae9443 0x1ad450d48f98aea 0x288e13680b09437) (w 0xefa512c0930291 0x4140aa4a27851e 0xddc4f4416182c2 0x28a60b3858c93d3))))) (q (q (q (q (w 0x28ae17386910b51 0x28b6342847b0cfd 0x171a517c06d03f1 0x28ce28e8a318d1e) (w 0xf641ea82a313d1 0xf6c15788be946b 0x12e42244a3787aa 0x28ee05380c09473)) (q (w 0xafa51ec64f0449 0xf641ea82690472 0x290627c8524947f 0x290e1ed823705f1) (w 0x1fc2522c39b0db9 0x1722523c06d00ce 0x1f743be4a498b2a 0x246e077891a8efb))) (q (q (w 0x88416981b705e1 0x13402783189497 0x293e34785ca949b 0xf62528c5990bb5) (w 0x13342c84a53854a 0xf6c15888be94ab 0x272c2814a5787aa 0x180c3604a5989d2)) (q (w 0x297620685e094b7 0x7c0a14a5f8c62 0x12e42254a61828e 0x299613183d894c7) (w 0x299e1bb89e9117e 0x22fc15180a704ed 0x28dc1bb89e914ce 0xe5c158822494cf)))) (q (q (q (w 0x29a61ea83db0726 0x172a535c1e10629 0x171a536c5950826 0x293c28e4a6f8c62) (w 0x29ce20685ca94e3 0x287a53ac39b0629 0x8417c4a778a5e 0x1bb45224a79803e)) (q (w 0x104c527851894f7 0xc4c02581e494fb 0x185c3644a7f84d6 0x2a0e209851c9503) (w 0x17724b2c26512c9 0x3942864a858086 0x2a261e58a3a950f 0xbd2545c69f05e1))) (q (q (w 0x13cc5434a8d8d3e 0x2a4624180a2951f 0x112a384c709000d 0xa944f44a9380d6) (w 0x2a5e25c8668952b 0x29961cb8a650629 0x27a254cc1e30631 0x2a6e1ed83d9072e)) (q (w 0x25aa54ec4130b99 0x6cc17a496b8752 0x2a861378314953f 0x2a8e35683a90db6) (w 0xb4445d826b0631 0x27d64fa82f4954b 0x1ff2553c6310dc1 0x1a8a554c291051e))))))) (q (q (q (q (q (q (w 0x25ac45d4aab86a2 0x2abe2ca85ca955b 0x22ea1d0caa50741 0x2a42514ab18736) (w 0xb4455189989567 0x2ad61fd81b69547 0x2ade02080470171 0x2ae60c088bf07b1)) (q (w 0x2aee006800901d5 0x26ea55ec4b90fc9 0xdcc1124abf84d2 0x9a44ff4ac186f6) (w 0x16642ec4ac39582 0x2b1e011850c958b 0x26ea564c3990635 0x2b2e36f86dd0c92))) (q (q (w 0x267e231899f0efd 0x4344864acd87e6 0x24145654acf85a2 0x2b4e3208a1b15a3) (w 0x2a6e54d8a9514d1 0x2b561bb82b107b5 0x1b1c56bc6970b75 0x8941d286dc95b3)) (q (w 0xf944574adb9376 0x11c5114add9116 0x237629a88dc9447 0x283a06ac35501a9) (w 0xc7c55843558d86 0x2ac61918ace941f 0x2552547c533151d 0x47c4934955823a)))) (q (q (q (w 0x25fe03f897e959f 0x28da48dc0f91235 0xf2c5614adf82fa 0x299e0be8a669587) (w 0x1a382c705000d 0x1c0c00346fd8dfa 0x1c0e3a5821c800f 0x8723a5c74d0439)) (q (w 0x1d7c167421d8ea2 0xb3e3b082ce8e9b 0x118a3a8c78f08c5 0x1e54231475f8f22) (w 0x1e3e3cb84628ec3 0x165a231c79908c5 0x1efc2cb47918f76 0x1e5e3de85968f2b))) (q (q (w 0x1aaa2cbc7b90b2d 0x1f8c35547998fbe 0x1aae3f086aa8f73 0x1cfa3b7c7db0edd) (w 0x1f6c3d6473f8fb6 0x1c0e3ed87028f5b 0x165a3a8c7db0ea1 0x1f7438c45978fb6)) (q (w 0x1cde3ee87368e33 0x1e8a3b2c7dd0ec9 0x1f743e147a38fba 0x1bf63ee86fc8f77) (w 0x1d7a3a5c7dd0e95 0x1f64388475f8fba 0x1ce63ec87388e23 0x1dfa3a1c7d90e85))))) (q (q (q (q (w 0x1f643c4477f8fb2 0x1d363ec874c8f13 0x1f423c8c7d90f21 0x1f4c3c047bd8fa6) (w 0x1e7e3e9879e8f03 0x872003c7d3000d 0x1f4c3b0421d8fa6 0x1c4e3db87128ec3)) (q (w 0x1e0a398c7b70e61 0x1edc3c547838f6e 0x1ea63db87a88f17 0x1c123dac7b70f69) (w 0x1edc3c747058f6e 0x1dde3bc87768f1f 0x1ca239ec7790e79 0x1de43a447298ef2))) (q (q (w 0x1c563bc87148e93 0x1cca3b6c7790ed9 0x1de43ae47338ef2 0x1de619289548ebb) (w 0x2b0a3dbc9d90635 0x1a4417343c18782 0x1f0e0c98a2a8f7f 0x26523e8c3651061)) (q (w 0x6443e9c2c7058a 0x6da3ecc2e905ca 0x1f6e17a89f50042 0x17bc26c83ff08b5) (w 0x1f7e0ee85dc8fbb 0x19f630c84d30cf9 0x18ac3f0c2470d95 0x144423f86990c57)))) (q (q (q (w 0x6e23f1c8d10a16 0x17b44bf8211046e 0xe04179495583be 0x25fe34d86b513ea) (w 0x3a4ecc96b062d 0x2b0e06e8a2b81c6 0x2b8614a8603152d 0x16ac11684751285)) (q (w 0x104c42b4ae38b52 0x190433f4ae5909a 0x105437f4ae78bd6 0x2ba628d851f09e2) (w 0x2072575c1a705e9 0x76c0074aed86ca 0x1b1a578c97515df 0x131c2c3462b8c56))) (q (q (w 0x2bd627b800e95e7 0x7742ed4af791e6 0x2be62f885990c82 0x2afe36f8239157d) (w 0xe7c1ec83d50dba 0x2bf60c982e295f7 0x2b041e0839d07b1 0x2bfe1cb83d88783)) (q (w 0xf52580c3dd0a1d 0x1a3457e43c18782 0x12940614afd94b6 0x99413880b89607) (w 0x2c1e01482f0960b 0xfc2525ca4b05a6 0x13ac4c94b098ef6 0x12d42254b0b89da)))))) (q (q (q (q (q (w 0x2c3e4bd82e4961b 0x2c460e081c71329 0x198a589c6ad0db9 0x24944ff86010c62) (w 0xa412181b6962b 0x1b2c34d82f105e6 0x1d8c1b74b178d9e 0x292c1794b198e06)) (q (w 0xa8c1124a4b85a6 0x3c437f42a3855e 0x12ac25984629637 0x2c7e181812a963b) (w 0x1982062c0c50295 0x7c41854b218c0a 0x7145244b238256 0x1c38f8102964b))) (q (q (w 0x2ca649f8668964f 0x2cae3a587710721 0x2cb6096830303f1 0xefa597c2c91329) (w 0x1f5431f4b318522 0x1e3c3e486149667 0x2cde0788128966b 0x3c459cc2cb060d)) (q (w 0xc7c090896c9677 0x167c34a4b3d85a2 0x2d060de874e967f 0xe2e1c5821b071d) (w 0x2c521c7c5a30d29 0xc7c4ed4b15873e 0x2c563738b149687 0x2ca25a2c693060d)))) (q (q (q (w 0x198a5a3c6ad0afe 0xe0c3568aa7127e 0x2d241de88209693 0x7ea58acb15168e) (w 0x1ac43654b4780a6 0x2d2e052800e9693 0x47c5a6c119001d 0x37c5a580c0969f)) (q (w 0x2d461cf8b129697 0x47c0074b538dce 0x6541f84b558a4e 0x15b25abc5a70b52) (w 0x102a5acc7510f42 0x4842934b5b805a 0x7142e54b5d8a62 0x2d861cf86de96bf))) (q (q (w 0x19a25b1c4210a49 0x12d422581fb0b4a 0xefc4104b6580da 0x2c541bc89fb06b6) (w 0x2d9e213882c962b 0x2da603683e50895 0x2c4a5b5c1c30611 0x18043304b6d8dce)) (q (w 0x2dc61cf83d696df 0x27ec5b9cb3d103d 0x2dde249866096eb 0xa445bccb531041) (w 0xde44104b15962a 0x2c6e07a8b1a96f7 0xbfc0954b7d8612 0x2df60fb819516fa))))) (q (q (q (q (w 0x208a5bfc06d025d 0x273c2934b6796ce 0x109c2924b8189e6 0x2e062988b809707) (w 0x21b25c2c6030b4d 0x158c4184b878ac6 0x2c545c5c8251713 0x1d3c5be8304971b)) (q (w 0x1aa42d481f303da 0x4ba5bec68d0d12 0x1dca5c7c30503e2 0x2e4e1c68b91843a) (w 0x124c2c04b95867e 0x2e5e58e84630cce 0x1a24353899f16ad 0x109c47688b2933f))) (q (q (w 0x28545914b99881a 0x105c4164b2389e6 0x1a5c2ec84630e12 0x1b84206849107d2) (w 0x275c1cf89e10896 0x2c8c29885ff1046 0x195c0f58b951676 0x296c318855d0aca)) (q (w 0x15fc5ba866116fa 0xa4413f82890c06 0x18fa4ebc9fb1062 0x1dec3e68b570b2a) (w 0x198424987510ebe 0x180c13f85010b02 0x14c42924b2396fe 0x2d5c2ca882316ce)))) (q (q (q (w 0x13cc28087510ef6 0x159459184ab0c06 0x275c5bf88310aba 0x275e5c68b151056) (w 0x7ec2d6806107e1 0x97c1de836a9647 0x2c8c0c7863f0436 0x1dec3e68b570b2a)) (q (w 0x2e5c3a8875f0eda 0x267c52d855d0afe 0x19a433184ab0966 0x1a524cfc60316ca) (w 0x1c1439d4b578592 0x20c44cf882a96cb 0x2c545c6850113ae 0x17224cfc82705be))) (q (q (w 0x24924ebc6350382 0x22fc5894b158dce 0x2df63788b150c3e 0xbe417b82d10671) (w 0x4b401c81f6971b 0x1d7c3ce4b9780ae 0x2e761d58b129737 0x2e8640f8b9f8dc6)) (q (w 0x2e8e3a887c10c25 0x7da5d2c3e51045 0x8b45d14ba780c2 0x2eae0c581f69753) (w 0x1d5a5d6c6eb16e1 0x2ec614d8baf8e06 0x11aa5d9c22d0c25 0xc7c1794bb58842)))))))) (q (q (q (q (q (q (q (w 0x19c0974bb785a2 0x13cc29885269773 0x2ef60f9812e9777 0x19045dfc6e3131d) (w 0x2f0e43588691783 0x2f1609681f10611 0x21aa5e3c061025d 0x1b8c5894b7d96fa)) (q (w 0x2f2e13789989793 0xe6c1e983771595 0x3a5e6c6eb063e 0xc2a5e7c1230236) (w 0xc125e8c251049e 0x1d3434a4bd384a2 0x2f560be8bac8e9b 0x2f5e4128bbb1045))) (q (q (w 0x172a5e1cbc310d9 0x93c5244bd98076 0x3d45e24bdb84aa 0x2ec43ac82c90dfa) (w 0x16542d44bc58536 0x2f7e24985c697bb 0x1b41f84be1891e 0x2f8e3848785025e)) (q (w 0x2f625f2c3791061 0x2e7442e4bd98072 0x2dc25f4c87d17cf 0x2dc60b389fb17ca) (w 0xc125f5c46f07e1 0x19043424bed8706 0x2fc62ca85a697df 0x1f0437c8bbd174d)))) (q (q (q (w 0xc7c1bc89da974f 0x118422f84bc97e7 0x21741bc8b7c88bf 0xe6c1e94b7d90da) (w 0x11cc23b85ac97eb 0x2fe6090831c97ef 0x2fee07a80f10df9 0x2ff618481f10255)) (q (w 0x21ea5ffc16d1779 0x23e2600c6e30dce 0x2fec1844c038a9a 0x2ec414d82c90eb2) (w 0x22d4375887c97f7 0x9e45b88c019802 0x2cf45f44b71933e 0x169a5becc0116fa))) (q (q (w 0x190436f4c0588ee 0x22d4604c8b3180f 0x1b7c3188b249817 0xe3410c8bc4981b) (w 0x16a4348830504a2 0x1c5d387731766 0x4bc030806703e2 0x2e5c5fb812901e2)) (q (w 0x267c5b88bbd16fa 0x2df6371882e96e3 0x19042f484dd0d01 0x22d43ff88b31116) (w 0x2f1621385d8974f 0x143a605c3ab1815 0x2ffc5b84c0f89e6 0x300e5fb8c0297ff))))) (q (q (q (q (w 0x16b45f5855b0ebd 0x1e743be87bb1766 0x74a5f5cbf7097a 0x2fac2c04c1197ba) (w 0x164c2d44beb9806 0x17a421386010bb2 0x22cc4458ba70c82 0x2e9e13c8b7d116a)) (q (w 0xe0c601c35b0775 0x302c3568b130d96 0x123c5578bc3174e 0x27fc5e5831c9827) (w 0x1b2c1ad83bb0706 0xb445d38c0b0d5a 0x16042448aaf1786 0x1b40f88beb1826))) (q (q (w 0xa3c09480ef025e 0x267c5ff8bc702da 0x2e3a5d3cb7102da 0x16a43488753070a) (w 0x1c2438287cb1766 0x2f1c5fb828504f6 0x2ef45cb812901e2 0x2dc40b6899f174e)) (q (w 0x2e3e036844896e3 0xa6c1f8860f0b59 0x1b025d3c7570ef6 0x112a5dec60f0456) (w 0x125c360841f0b4a 0x1da43c6846306d6 0x3d400387090d1a 0x2f445ed8b3b060a)))) (q (q (q (w 0x86c128825504a6 0x15fc2bd8b7517f6 0x15742b282df02d6 0x6540f681f30452) (w 0xdae4f386c084a7 0x4ba20fc4a70891 0x4ba129c1f304a6 0x94e0f9825302da)) (q (w 0x2f5a24bc02d001d 0x5b45bf80ef0ac6 0x279e5b8816d0252 0x2e9a5b9cb731041) (w 0x1b40f8869117a6 0x2f8c37c812f0b56 0x112a5bacbc701e2 0x2ee45ba4ba7896e))) (q (q (w 0x158c2b28b970252 0x183c4d08bbc96eb 0x6c1f48bd6977b 0x1d6438c86fd0132) (w 0x3d40fb824f0536 0x266077812701e2 0x2f445d882c917f9 0x2dd40b58bbd0132)) (q (w 0x159412989e716e6 0x20ac4cf8b710ac6 0x94e06f800e8133 0x2caa14dc05713f9) (w 0x1c661df83bd067e 0x1b7437086410ded 0x7e40368bd693cf 0xef4077871904ae)))))) (q (q (q (q (q (w 0x1c661df83670252 0x30425b8c3dd181d 0x63c11a81f5172e 0x1dc43b9874b0e8a) (w 0xefc19f8b188e8b 0x1d243c24b73877a 0x2dfc5ee8b2303a6 0x8d40fa8bf7172e)) (q (w 0x2dce1df8b73031e 0x2dd60ca806103f5 0x117e2a6845f0b01 0x117423885750b01) (w 0x1e7c3d4845f0ada 0x1d8c3b4876b0f5a 0x1b4033845f86de 0xb7c10b825703f2))) (q (q (w 0x2dcc1df83bd067e 0xc2238cc2df0e32 0xb2c078879f83de 0x1d4c3bd87051646) (w 0xd9c0368b750e06 0x4a23d6c5650d7e 0x2c8e0c781f50606 0x1b403387ad08be)) (q (w 0x1c6414d8b2d070e 0xefc1de833f05be 0xcfc3a2839088bf 0x1d162f484548e33) (w 0x1ffc4598b9909ba 0x1b2a3d6c8b51116 0xf743d686ad16fa 0x19c37c84ed0a06)))) (q (q (q (w 0x1d8c029806d00ae 0x95c1b7812f1492 0xb7c38c821704be 0xefc1de833f06b6) (w 0x26422f856316ea 0x2c8c1b74719933e 0x2cdc14d80070ed2 0x2dd422f85630e32)) (q (w 0xb7c1df83bd067e 0x3a04cc099133e 0x2e04412429b81ce 0x117e097806d1046) (w 0x1c665f288f11061 0x1eb62b187699042 0x142a04cc09908be 0xaec27988df1696))) (q (q (w 0x1f9c412853109ba 0x1b422fc82f1046 0x94c2854b2380a6 0x14c4042807909e6) (w 0x117c41187e7104a 0x4ac077852c810b 0x103441284f304a7 0x27ec59180850892)) (q (w 0x267c0b3816b0afe 0x1c644fd40858132 0x21604c80850ac6 0x249204cc647131d) (w 0x267e1be845f8c3e 0x20aa591c6e311f5 0xa143a94085810a 0x2144134b2d84f6))))) (q (q (q (q (w 0x2d2e371899e810b 0xe6c5e682b11595 0xe5c1e94b738dd6 0x1a5c3704b97863e) (w 0x2ec64b586dc9733 0x2f0e35686e3133e 0x2b2a5e6c4f30a59 0x111a5ebc6eb117e)) (q (w 0x7140fb4be387d2 0x2c9424885ca97d7 0x2e0a5fdc1c50b2a 0x142a5c1c53109e6) (w 0x1ac43644bfd81be 0x263c1398ada97ff 0x30464cf8c0b9626 0x8944cc861f0d91))) (q (q (w 0x30561ee84469827 0x176260bc1bf03f1 0x2b2a60cc6d90d2e 0x29cc2964c1b875a) (w 0x15d62a6857494e7 0x19a260ec1211219 0x12743704c1f8c06 0x28d413989e89843)) (q (w 0x5f451acadf14ce 0xac4152822494cf 0x308e25b858095bf 0x14b2612c69b05e9) (w 0x1772613c0ef081a 0x1fca614c52d0d3a 0x13cc46f4c2b94ce 0x30be1b383be985b)))) (q (q (q (w 0xa6a618c4270a55 0x9bc0f2429b81be 0x1142619c5dd0bb2 0x143261ac4590046) (w 0x2c1c1794c3781be 0x30e61398654960f 0x3a61dcb13131e 0xb4460e4c3d89f6)) (q (w 0x18be323862e987f 0x1b6a620c61d11a9 0x29aa621c649075a 0x1a45d343a7874e) (w 0x11142478580974f 0x2f6c1de4c45894e 0xf8430685a6988f 0xab415082249893))) (q (q (w 0x313623f840a9897 0x83a5f0cbe10b01 0x7241824c4f80a6 0x72c1844c51870e) (w 0x1d3c3828b1b18a7 0x12242e34c558ea6 0x2f865f08c57891a 0x18f262cc2c10d29)) (q (w 0x7405f4c5b8f9a 0xa2c1df4c5d8182 0x317e0ea83148517 0x10da630c3650d81) (w 0x31962e88c63893a 0x319e38187c10c21 0x1c7e003871f01fd 0x57c0ae82710161))))))) (q (q (q (q (q (q (w 0x31a603e800e84e3 0x31ae04480e10291 0x1bb445f83771485 0x31b630b86c69487) (w 0xdaa1e0c39b0781 0x31c61f28c6f8c06 0x235a639c3e5088d 0x1045424c758a6e)) (q (w 0x31de08a8526950b 0xf0263cc0ef0a35 0x1b9c4ff43c18dce 0x31f625a858098f7) (w 0x19a263fc0810291 0x42c0a34c818976 0x321603a81771907 0x321e31984110b8d))) (q (q (w 0xafa644c105001d 0x22fc1ea4c8b84d2 0x1112647cad5191b 0x324e1ee8c918826) (w 0x32560a1803f0291 0xfca55ac3fd1569 0x6da64bc6f90ef6 0x326e17a8c9993ea)) (q (w 0x143a64ec6250d99 0x2c40b14c9f89ea 0x328e3188a1a9943 0x329630d81af0b6d) (w 0x2a82653c5990b6d 0x4740074aa184e6 0x32ae27985289953 0x79a55acab50a21)))) (q (q (q (w 0x9e43314cad8096 0x8c45d14caf8c62 0x3cc07b87089963 0x1e4c2318ae91967) (w 0x5f415183d0996b 0x32e60aa8164996f 0x32ee29d83fb0a11 0x298a55ac53b1569)) (q (w 0x2ad417a4a6380d2 0x32f626c8686956b 0x24e251cc0691471 0x3e428e4cbf8a6a) (w 0x330e2cc86a29983 0x142a57ec36515f9 0x125a662c5090056 0x331e17c82f305aa))) (q (q (w 0x143a664c16d0251 0xb0c34a4ccb998e 0x333e32486de999b 0x334636f827502c5) (w 0x161a669c53d11e5 0x163266ac4d90a6a 0x108c2ec4cd789be 0x1b6266dc64d19b3)) (q (w 0xd0c5ab4cdd8c82 0x13cc29988d699bf 0x338e263846a99c3 0x6d2672c6470dbd) (w 0x5e40a14ce78486 0x33ae0bc814899d3 0x1b22676c3fb0a19 0x33be31286ad06f6))))) (q (q (q (q (w 0x4fa4c2c1771309 0x1492678c177011a 0xa3c1de4cf3885a 0x33de0bf858e99eb) (w 0x33e6292804d0a4d 0x14b267dc3651185 0x1a40964cfd823e 0x1b6461c86dc99ff)) (q (w 0x1ec19882129873 0x13cc29889209a03 0x3416217852c9a07 0x33e2683c8bf07a1) (w 0x61c2c54d098d32 0x1442686c6f31a17 0x2ffa687c0e507f6 0x2243ee4bff8c2e))) (q (q (w 0x249e08989268fbb 0x33b2688c2490c59 0x16642dc4d1389ee 0x2536379894c9a2b) (w 0x156268bc0530281 0x126c36f4d198d66 0x142434c86c69a37 0x26fa68ec47908f6)) (q (w 0x12e433349bf86ce 0x91c3164d1f852a 0x348e27c8cf89a43 0xb8a692c2910ccd) (w 0x13ec48e4d2786ca 0x1f6e04987da923b 0x3042694c4c30d09 0x192c33f4c118dc6)))) (q (q (q (w 0x34b60f585fa9a57 0x343a697c4370a49 0x14cc4a84d0f8a7e 0x13e4293495181ca) (w 0x16e467385b49a63 0x3746894ce78d3a 0x34ce03e81469a27 0x18043344d358222)) (q (w 0x34e61d5831c9a6f 0x1b1a69dc6ef1281 0x34f635686170dc6 0x235269fc25b0c79) (w 0x77418c4d418dca 0x351607282f49a87 0xbd26a3c2c105c9 0x36c17a4d4985a2))) (q (q (w 0x24c0a34d4b8352 0x5126a7c5411a9b 0x18c44ff47db8fb6 0x354e1a483b89aa3) (w 0x6d26aac74303a5 0x6a46a442418482 0x6042c64d578642 0x356e4ce8d389ab3)) (q (w 0x172c2e381bb0c62 0x357e1b283ba9abb 0x1ba423284c70c5d 0x358646783088c5f) (w 0x358e06d80e1001d 0x14ac29384311879 0x6a416982f0987b 0x24c614e89309acb)))))) (q (q (q (q (q (w 0x118a6b3c4e90a39 0x177a6b4c4770a9a 0xb40da4d6b8c82 0x172c12d81cc9adb) (w 0x16643ef4d6f8b8e 0x2ace2628ab29ae3 0x11246b9c1270b01 0x35de0c08bac9aeb)) (q (w 0x2bee376818115f5 0x36627b80df01b1 0x35e60c983650c29 0x5524bbc4f912ed) (w 0x13342354d7b86a6 0x25ac4ff4d7d8982 0x3e446783069aff 0x91c1a682249b03))) (q (q (w 0xc6a6c1c6cb0d8e 0x741054d85821a 0x1f4c172401d804a 0x361e6bd815c8fa7) (w 0x3626049853f0291 0xb0c16380190e3d 0x83a6c5c2e505d2 0x363604181a30556)) (q (w 0x363e08a85370a55 0x35c26c8c6270b75 0x2dac0ce4d718bce 0x1d3c382873901fa) (w 0x128432a4d938ea6 0xf428e427584ea 0x10726cac0fd0612 0x1e3c3554d978912)))) (q (q (q (w 0x2bae0738aea9b33 0x2942616c5311859 0x1a8417a4a5183c2 0x36760d789f89b37) (w 0x367e279853119d9 0x27fa6d0c3831625 0xd6c3664da38c82 0x19a46d2c3bf0c02)) (q (w 0xa5425d816f1b4f 0x36ae31886de9b53 0x14b26d6c47f0811 0x36c63708daf8d32) (w 0x1b026d9c377117d 0x5e46834db58c22 0x27a445f8a529a0f 0x18f2529cc8f15aa))) (q (q (w 0x18c43304c8f931a 0x36e61fd850e9b6f 0x16d2694c6471a51 0xb5c18a4dbb88f6) (w 0x24e62a089389b7b 0x28924b9c35b12e5 0x24c2a14a258a82 0x27826dfc143027e)) (q (w 0x1a642874dc18826 0x37160bd858a9b87 0x15b26e3c29f1475 0x14ec2c84dc988e2) (w 0x5b41df4dcb89b2 0x2476084891c9b9b 0x137e0c284df0b1d 0x2b3a241c4831a21))))) (q (q (q (q (w 0x1b9c6774d118a6a 0x368e3718da299df 0x2472689c53f1a25 0xaec5ea491d8a72) (w 0x1f762a087dc97ab 0x25fa6a5c32f1a95 0x14e4493497f8d5a 0x23de60088f6924f)) (q (w 0x255254dc31f1535 0x1bac52949558012 0x35e61178d7894a7 0x2ad25dec2291779) (w 0x11942714ab593ea 0xb546a544e389ca 0x2ff627b8bfc89cb 0x247a4aac07f12a9))) (q (q (w 0x15842314d4b8326 0x26ca6e8c55b1b9f 0x26444054dd38b2a 0x48442e4991948e) (w 0x37560cc82e6948f 0x335a6ebc6e5131d 0x7141844cd78dd2 0x1c0631887009bb3)) (q (w 0x376e27880f30a39 0x13642a34ddd8826 0x27b26efc58b0b1a 0x3594108821504c6) (w 0xd0418249ed8352 0x27942e44de1867e 0x378e12a825113cb 0x171a6f2c07b001d)))) (q (q (q (w 0x37a62ca8de78826 0x146422284e71601 0x37ae07c812a9603 0x161a6f6c6ad0d45) (w 0x137a6f7c4d90a76 0xd40e644df8a6e 0x2064558886c9be3 0x3cc28d4df390b6)) (q (w 0x1ec0ed82109beb 0x3cc20c89929bef 0x15ca6fcc8bd0a32 0x169a6fdc75f0f5e) (w 0x1a3c1f08dfd8c0a 0x143c227850a9bff 0x13e4296444f8536 0x380e2af84629c03))) (q (q (w 0xb2c1844e058e12 0x96c31f4e0781f6 0x382e1978dbe9c13 0x103c4d7848b0891) (w 0x3836114819e935f 0x50a63fc0e118fd 0x3582707c10901b6 0x32646a24d6181f2)) (q (w 0x61c0a44c9981ca 0x24c41ec4e118a7a 0x24c4137820a9c27 0x22fc169899d13d2) (w 0x69c17c837715d6 0x267619680e5010e 0x1ec4bc4e1591b6 0xcb407284e5001e))))))))) (q (q (q (q (q (q (q (q (w 0x27a270bce15133a 0x4fc1e4820b03ae 0xbd416a800f00f6 0x38664ce832d01ca) (w 0x385419680e512f1 0x386e205850e92f3 0x1a8a70ec64f0bbd 0x180c5ee46d18da2)) (q (w 0x20ac5f2882f105a 0x119421a86eb1c3a 0x13dc45f83d91c36 0x824100807b001e) (w 0x27a449889790272 0x385470b8e190316 0xcb4072837706e2 0x25e6299853f133a))) (q (q (w 0x341a70ac64f0dc1 0x25e417c81a1053a 0x4fa683c32d01ca 0x341c1124e178216) (w 0xbe40d082f305a6 0x25e60728979065a 0x296a683c1d70415 0x340400749a19342)) (q (w 0x81c0a44d01933a 0x2ff468042078792 0x3941968979040e 0x24c46838224840f) (w 0xdc416a800f00f6 0x39417c82f506ee 0x33aa680c99d065a 0x25e419680e50402)))) (q (q (q (w 0x5e464a42019a02 0x39417982d5001e 0x26764bc899d065a 0x2674103820919d5) (w 0x3944bc8d010402 0x28f42f04201865a 0x12ec25b8888840f 0xe64192831a92f3)) (q (w 0x93c12d8666933b 0x33ae1cf86dc947b 0x1984333822d1669 0x341e0b4828a9a03) (w 0x3866025804f0a55 0x386e01f80430a55 0x16a423a86071285 0x109c5204e1d8b56))) (q (q (w 0x38863c6841c9c3f 0x11aa711c2c505c9 0x2e72264c4d50992 0x1a7428744d58dca) (w 0x389e23885809c4b 0x38a63828747039d 0x38ae40c832910d9 0x38b66e487610f4d)) (q (w 0x176a717c4170b95 0x38c62cc81dd0bce 0x38ce44584b70ffd 0x184a71ac0cd0ab1) (w 0x16546e985a908ea 0x8dc3404dd38326 0x1be43864e378486 0x67271cc0730e1b))))) (q (q (q (q (w 0x1d0c0e64b6596ca 0x12d433341cd8e9e 0x1a542a88d989c77 0x1e663cc86949b33) (w 0xeec1df83851659 0x129c20784449c7b 0x390634885c89c7f 0x149a721c1c50612)) (q (w 0xb9a722c4fb0236 0x251c63d4e478326 0x205c55e880a928f 0x35c2aa8154957b) (w 0x45419383169c93 0x45450f4e4b8d42 0x1d443d08568943f 0x30f421b852a8ad3))) (q (q (w 0x393e1968c6a9c9b 0xb8a728c3e50a05 0xc844ed4e53832e 0x15c42b787929cab) (w 0x27640ea89ac9caf 0xc8c54f49ad8636 0x25ac3704e5981c2 0x39761ef89929cb7)) (q (w 0x38c72fc53f0a21 0xc845754e6187fa 0x398e073850e95d7 0xc1a732c1bb14b9) (w 0x176a733c2c301f2 0x1b46f54e698bc6 0x1e4c3c4841c9cd7 0x33f62188cfc9cdb)))) (q (q (q (w 0xc62737c1c514d9 0x7141824e71822a 0x39d60e281f89ce7 0xc5a739c2c31ce5) (w 0x7e2656c315195a 0x38c7084e7780ce 0x32063018c809cf3 0x388273dc3611185)) (q (w 0x1a4c6604e218e12 0x39fe07c8e7d8612 0x35b62db8d6d0b69 0x1a52740c4f10d29) (w 0x3ec28d4e838f22 0x42406e81449d0b 0x3a2608a81469d0f 0x3a2e01580cd001d))) (q (q (w 0x326616883231931 0x3302746c71f0a39 0x3312747c0f9168a 0x8bc3a54e9189e6) (w 0xd8c7294e938e82 0x36161948d849ca7 0xc2a74ac2d10629 0x16a274bcaaf0a2e)) (q (w 0x4fa74cc22f046a 0x48418d4e9b821e 0xd741b187549d3b 0xb141638b109d3f) (w 0x3a8e090852a9d43 0x1c2752c19103f5 0x3f4538470d8e1a 0x5b41de4a718836)))))) (q (q (q (q (q (w 0x3aa639c874e9d4f 0x14aa755c1150635 0x7141854ead821e 0x3ac603681fa9d5f) (w 0x250a759c04f086d 0x64c5ee4eb58c6a 0x147a75cc6031d6f 0x35d625a84131aea)) (q (w 0x3aee6b787050e8d 0x250a75ec18b05d1 0x30f275fc6070c0a 0x3b060bd810f14c2) (w 0x2c6a761c049086d 0xa40da4ec580c6 0x3b2616282e29d8f 0x2c9a765c3e5161d))) (q (q (w 0xa140fd4ecd858e 0x2e6c25f4ecf831e 0x3b46079812a9737 0x3b4e0ca83ed0b55) (w 0x3b560e3841b155d 0x3b5e25784730895 0x4a276cc3e11809 0x1bf43ac4edb9636)) (q (w 0x3b7614c806300b2 0x5d276fc5350b11 0x388a770c4630e66 0x1b40954ee386c2) (w 0x3b9e036844a9dcb 0x1bfa774c4db0b11 0xee2775c74f0386 0x3e445e4eed8522)))) (q (q (q (w 0x3bc62ae8b1c9ddf 0xd843604ef38b02 0xc8445d4ef58d52 0x3be611589429def) (w 0x3bee1b3828d0771 0x199c77ec22d0cc1 0x3c06388874e9dff 0x15aa6afc16d1abd)) (q (w 0x11123b0c7610f4e 0x11cc3b04f0387c2 0xdc01a8e7c9e0b 0xd1c0a64f0781f2) (w 0x2cec16580c9068f 0x3c2623187290e12 0x19a2785c74b0e81 0x123c2224f0d88e2))) (q (q (w 0x3c461ee8f0f8916 0x29da789c6030cc1 0x3c2c0e74f158242 0x3c5e51181629e17) (w 0x230a78cc4b91479 0x6ec2e64f1b86b6 0x3c7e376894e9e3b 0x3c86381876306d9)) (q (w 0x199a791c06b0891 0x3f437f4f2584be 0x3ca60e58a709e4f 0x3cae12b825f0b91) (w 0x38ba796c0e30289 0x14c60a4e2f838e 0x3cc60c5820a9e5f 0x64c1f287bf1365))))) (q (q (q (q (w 0x3cce11a86689367 0x199a67ac16f19e9 0x365c20e8f358922 0x3cc07b86fd0f0e) (w 0x3cde27488bd0a32 0x3ce602b80f70255 0x107401b803d03f1 0x1e1c659851d1e77)) (q (w 0x3cd279ec75f08c6 0x122c3334f3f8912 0x153479e8f418926 0x3d162a68dfa9e87) (w 0x140c2398f431e6d 0x135440c4f3789d2 0x3cec3c3875f0abe 0x3cdc23985191e7e))) (q (q (w 0x3cfe274850307da 0x3cfc2a68f411bf5 0x11cc1488f371022 0x3cfe274850307da) (w 0x3cd27a1c01903f5 0x1c243c68f3b1b2e 0x13a445e85190076 0x20ac2df8f3e9e6b)) (q (w 0x3cfe417843d1036 0x219c1488b751e6d 0x10f479f8835100e 0x3cd25bac82f0b7e) (w 0x1c2279ac8bd01f6 0x1b945894f3f81fa 0x1c2420d851c9e8f 0x18243344f499966)))) (q (q (q (w 0xd141a083b89e97 0xfac6024f4d859e 0x3d4669c881e9e9f 0x292455784910c79) (w 0x1f5c5d98bdd03da 0x3d245d9cbdb0f96 0x3d4e2a8869497b7 0x1c143d58f4d0ad6)) (q (w 0x123c3b04f559e92 0x3cc45e851d0a9a 0xfb423982df1eaa 0x3b542ca84e90a06) (w 0x37e420c8bde9eab 0x2f7e2748f4908c6 0x3d5e28e848f1bf5 0x157c5ef80f3117a))) (q (q (w 0x3d6676a859509d2 0x140c1f684731eaa 0x2ea45ee4f5589d2 0x14740f9854d091e) (w 0x2f6c0798ed1117a 0x13a428183ed08e6 0x1aec166869497b7 0x7cc2478bdd15c6)) (q (w 0x3cc76888bd0a3a 0x3b545ed855f17be 0x140c1f684730b2a 0x20b2166c27b09d2) (w 0xb344164ae39eaa 0x15aa571cae30522 0x1464659854d0f56 0x13a428184730a3a))))))) (q (q (q (q (q (q (w 0x115426c854497b7 0x10345ed4f5588ae 0x49428985011eaa 0x17a4274850307ba) (w 0x3d76230856a9eb7 0x1eac5ed8f5f9e76 0x14c0958cb30f1a 0x13a428184731eb6)) (q (w 0x1af41dc4f5b8b7e 0x3d340e9869504ae 0x168c37e87050e82 0x4ac0fc81fb01ee) (w 0x3d861f684e91da2 0x168c3a9825703e9 0xcfc35e83670d2a 0x1c141de83bf1e9a))) (q (q (w 0x103428e80f3024e 0x3d8402980571eaa 0x144c28085e91eb6 0xfb41f283dd024a) (w 0x3d6e2df84e90a06 0x3d7e3c687ab1ebd 0x22f42a6848f1e79 0x11cc5ed8f5f1966)) (q (w 0x7d27afc4e90a06 0x1af40dd86950b46 0x1c141df8d391e9a 0x22f47b1c0f3024e) (w 0x13a428183ed091e 0x14727b2c05710d6 0x15c79e8f651ec6 0xb447af8f610abe)))) (q (q (q (w 0xb7c7ad8f3710d6 0x140c1f683e508e6 0x10727adc5bf09d2 0x1eac7afc56b08c2) (w 0x4ac07b8cb30f1a 0x144c2068f5500a6 0xf742808bdb024a 0x140c1f683e508e6)) (q (w 0x3d862f485bf09d2 0x1aa40fb85a50d81 0x1c143a0875303a6 0x4bc07b83b70dfa) (w 0xa141f68ed10256 0xd1434a4f6384f6 0xd7c36083bb0b3e 0x49c38287530d52))) (q (q (w 0x3d54206851d01e6 0x3d847b1805300ae 0x49428985010bd2 0x13a428183ed07ba) (w 0x2dd413d82850b7e 0x16740928ae31eb6 0x13a45d2850295c7 0x85c1c84ae395c6)) (q (w 0x3a9c1df833f06de 0x365c28c4b7582da 0x2dd41668e570b02 0x1bfc2b183e508e6) (w 0x1bf43b88cb30f1a 0x3dc07987050ed6 0x140c1f6816d0252 0x22e46e84b7589d2))))) (q (q (q (q (w 0x32cc5ba82911e6e 0xfb41f2816d0252 0x1d425bac4e90a06 0x3d6479e4ba5891e) (w 0x11cc5d287a10ad6 0x13a428183ed07ca 0x3cde247854d16ea 0x3cdc14882cd1cd9)) (q (w 0x4ac2a6848f00ae 0x2b8c07788bd0a3a 0xf9423982df16ea 0xb3640d84e90a06) (w 0x19041d586e90dbd 0x368a5bac86d15c7 0x156c3c94f378756 0x160428c8e270912))) (q (q (w 0x381c4c94f3d89d2 0x3c1c7368f55838a 0x153423983e507da 0x330424785031bd6) (w 0x3d6607c88bd09d2 0x2082166c2cd1036 0x21ea7adc81f141e 0x1ab459186cd16de)) (q (w 0x3d8e5bd88f11ec3 0x3d9643a84d510b9 0xb347ad4f6791fa 0x74a7b4c8bd01de) (w 0x3dae0fb81fb049e 0x19c247857b1dc1 0x3cc768851d0252 0x3da4166854d17be)))) (q (q (q (w 0x16547a78ed31daa 0x2e943d04bdf89d2 0x11cc2a6856b17b6 0x37425d2c4e90a06) (w 0x15ec2b881291966 0x1c2402b812a97b7 0x1420e4ed19966 0x32cc76887870a3a)) (q (w 0x3d6a770c4630ebe 0x13a4247851d01de 0x11cc1f283ed1dc2 0x3b8627485030a9a) (w 0x3b827b6c03d03ed 0x3d641668f6917be 0x1bcc58b42cd9036 0x3c1c7844bdf86f2))) (q (q (w 0x37ac2a6847307da 0x13a4660848f0a06 0x15aa770c0f9117a 0x8641674f098f42) (w 0x15447b58695033e 0x103c65a87410e76 0x1bf4382879500da 0x3cc07c8cb3192e)) (q (w 0xb3e239851901ee 0x7dc2f281bb0bb9 0xf9c00a801910de 0x103443c8599059e) (w 0x3d6643b84e90a32 0x640fb81bb1a71 0x3d642098c97002a 0x3bc16f885d05a2)))))) (q (q (q (q (q (w 0x22f407b80f301f2 0x13a428184730a32 0x207c1688f509eb3 0x640fb81bb1ed3) (w 0x3dbe2098c97002a 0x1d1c3d1878b1ebd 0x2f1c7b5816d0e82 0xb3c1f380150032)) (q (w 0x146416f86b91ede 0x3cc07c80ef09d2 0x36d27afc47301ee 0x250c3e08f6f8d52) (w 0x34e27b8c55f0ea2 0x3dc47b9c86d05a2 0x6ec0e08291050a 0x2f1c0fb81fb076e))) (q (q (w 0x106464b80150032 0x1b027bac4730826 0x11842b58f778d52 0x1e2c308841d0e96) (w 0xa4414287a30f76 0xedc12787410e8e 0x7dc7b581fb02da 0xf9c00a8019178e)) (q (w 0x3d647af8f75059e 0x146416f850308e6 0x3cc07c80ef09d2 0x74a7acc8bd01ee) (w 0x38340cf81f9042e 0xb347ac4f5f9ed6 0xb3c2098c969eb3 0x11cc28c80f701e6)))) (q (q (q (w 0x3dd61d78f5a859f 0x3dd27bcc7491ed5 0x3d6445e80f901de 0x2e3c24584629eb3) (w 0x145c0798cb3192e 0x1d447b88f089ef7 0x6ec0778f689ee3 0x5400c81f701f2)) (q (w 0x153479c84731ef6 0x3d6427482cd0a06 0x1b40308acc9ed3 0x3da428e812b091e) (w 0x13a4281854d08e6 0x3dba166cf59059a 0x6cc0074f5986be 0x3dbe35586949ed3))) (q (q (w 0x1c143a0873b1ebd 0x36dc3704f7d8dfa 0x7dc70681f89b6f 0x3dfe12f838c9c1b) (w 0x325a166c2cd1035 0x2b327c0c0150882 0x4ac24780150882 0x540974f838a3a)) (q (w 0x140c5ed857b1f0b 0x15347c14bdb89d2 0x13a42818473117a 0xb1474c836c9f0f) (w 0x3e26425819305d2 0x64c17483631ba5 0xd8c58889f09ba7 0x64c17482c51ba6))))) (q (q (q (q (w 0x27c4486884893e3 0x165434a82c11f12 0x15ac23085511c42 0xba24f8c7050ed6) (w 0x1f0c0c98dd38d7e 0x216c26a88529f13 0x3bc4f84f8b9092 0x1eac07b847301f2)) (q (w 0x3cc28c8ed10f96 0x13a428183e5117a 0x3e267c4881c93e3 0x135441449f193e2) (w 0x380c40f88311f1b 0x3b444f88c97081e 0x22f407b80f301f2 0x13a428184730a32))) (q (q (w 0x380e485885c93e3 0x214c3f58cd710b1 0x5a414883b705d2 0x7ec0b381bb1c06) (w 0x5400c8bc703ee 0x3bc274850313e2 0xb3419d88bd01f2 0xb141b649f1824a)) (q (w 0x64c17382e9046a 0x1dac1d7881d0f86 0x22f407b80f30e0a 0x7e412c80b69c07) (w 0x1a54162875304fa 0x15ac04d81750aa2 0x10fc3cb8f6b031a 0x3e0464b812f0826)))) (q (q (q (w 0xebc07c8e03059e 0x1cb465987ab0e0a 0x1be438b86fd0e82 0x22f407b851901e6) (w 0x26e274850308e6 0x3e2464b840f1969 0x140c239809b0abe 0x146445e80f701e6)) (q (w 0xc7419b409b89d2 0xb041ad839f07a2 0x9e440e82e705d2 0x640fb81fb0376) (w 0x1845e3850302ce 0x22f407789f10136 0x26e09282cd09d2 0x96679c8f7b1f05))) (q (q (w 0xb3404d8f891749 0x11cc2a68258859f 0x26c16784e90a06 0xb3e166881c84b3) (w 0x124c3a085c71ed5 0x7ec12789430e96 0xb14115871783ee 0xb3c17382e90d22)) (q (w 0x11cc00c851703f6 0x140c2a68deb0256 0x26c12c800100c2 0x35cc7b5409b89d2) (w 0x37443a08df90912 0xfb40c98cb30dfa 0x22f407b80f301f2 0x15842ad85030a32)))))))) (q (q (q (q (q (q (q (w 0x103c231425989d2 0x3dc0798cb3192e 0x8ac1278f20859f 0xba40fb81fb058a) (w 0x5b4167801905ce 0x158c12c8f81025e 0x2074281855b0ac2 0x22f428c80f301ee)) (q (w 0x26c1668bdb09d2 0xd8c0cb82e88137 0xb3604d881a84b3 0x2eca167c3231175) (w 0x1c143848f4d0522 0x27c62ca8695018e 0x95c5d9c36f0771 0x7d40e9821b042e))) (q (q (w 0x168c7b58071051e 0x1a543b287490e2a 0x107406387870f1a 0x86e01d89f11c42) (w 0x2eca3b2c4730a32 0xb2459681f5031e 0x16540e2869505fe 0x3ec3828e210ed6)) (q (w 0x146401d88210eca 0x13a423085510abe 0xf941f688bd059a 0x1d9626a880685ff) (w 0x20023b5c6e91bbd 0x135442f4787859a 0x2f740f68a4893e3 0x2ea61488ba90c7a)))) (q (q (q (w 0x140a5d9cab110c9 0x380e2748d739e0a 0x217419189031559 0xc8c5564e2190fa) (w 0x17a426c84509da3 0x21ac43485411e0b 0x3d364818ed113a2 0x240c768ced1103d)) (q (w 0x34947a64f7b81de 0xb347108df307ba 0x13a428c840d01de 0x3712710c59d117a) (w 0x24e2491c9230dca 0x11ec4be4f4d82f6 0x1b1c2a08f4d0c56 0x263a7c1c6e50d5a))) (q (q (w 0x3e0c44388890c82 0x1be47844f838dca 0xec2398e2101f6 0x1064248848907da) (w 0x140c17f87871c06 0x38862748519117a 0x1b8c5918c431331 0x22a43568d25114e)) (q (w 0x12242488e2110ea 0x140c17f85191c06 0x349442c4e0389d2 0x106442b8f051c43) (w 0x3c2620684890922 0x118c38480fb1f15 0x272c42585411e12 0x11cc1ee8e0310a6))))) (q (q (q (q (w 0x167445e85190076 0x13a428182ff07da 0x97c5244e038f0e 0x2cb41dc83910382) (w 0x1a5441086a90d7a 0x1e3c3bb8709018e 0xec2ca841908c6 0x3d363748f4c9e13)) (q (w 0x20bc2a08f051059 0x12242488d251046 0x13a478488211cda 0xec206847307ba) (w 0x208a782c3e507da 0x3c4c784c82f1e9a 0x1c2423184890922 0xec2398f0501f6))) (q (q (w 0xfb445e84e90a32 0x380c41482ff07ca 0xbfe27485030f0e 0x23fa701c8fd1151) (w 0x3c164148187127a 0xf9416682ff1002 0x3d7a17fc4e90a06 0x1d443c987350e86)) (q (w 0x1a541808e0c9f13 0x1cd43a48f5e9f1f 0x3e2a7afc5970f2a 0x325c07d8df31ef6) (w 0x3e2c5d984730076 0xec2398c9701f6 0x1a542a88f889ef7 0x3df67be80c71ebe)))) (q (q (q (w 0x1e5439d85511f1d 0x1c2438284631f13 0x11042098f7d01f6 0x11cc2748f7b081e) (w 0x248c43e4f7b8076 0xc8c18c492390ea 0x23d27c8c81f1f1f 0x216c42a88590dca)) (q (w 0x1a541608f909f27 0x1c7407f4f918aa2 0x3e4c429471d8f26 0x170c7bc87949f27) (w 0x1c1c07f4f9583ee 0x10647b587471f2f 0x13a47ca8f910e3a 0x7dc0dd803b01de))) (q (q (w 0x1a543c587968e3b 0x1d1e2308551083a 0x2aa42a084db12f9 0x1b947c18c6d1112) (w 0x3d3445a4aa98522 0x1ab45544f839116 0x35aa554c2911f06 0x22944538f838bca)) (q (w 0x2aa47c8c8a31106 0xa447c9871d038a 0x7ec0fb81bb1246 0xc1f380150032) (w 0x103423988bd1ef6 0x212a38ec4e90a32 0x67c0fa49239eb6 0xee41c8821704ae)))))) (q (q (q (q (q (w 0x1a5435486bd165a 0x1e0c3b785970e7a 0x1064063877b0f0a 0x11cc5668c9707e6) (w 0xd7c7b84aa98076 0x3dda7adc55f1286 0x3d643a54f7186be 0x3dac3a08f598f76)) (q (w 0xa141488f5b0832 0x640fd81f7049e 0x3df27adc473002a 0x2aa420784410826) (w 0x3bc27489231eb6 0x248e2af803b08e6 0x71464b801903ed 0x264a554cf810826))) (q (q (w 0x3e427bdc3e7081e 0x6ec4108d251e12 0x64244849103ee 0x2aa47bd8c971cda) (w 0x157c49180fb1f02 0x103428184730e3a 0x22f427485190076 0x1c7616682ff1002)) (q (w 0x3dec38487051f11 0x2aa47c084e907ce 0x248e239803b01f6 0x3e2a784c3271591) (w 0x3c7a7b3cdf31ece 0x2072701ce03065a 0x36cc1ec4f1f9eea 0x16642ee4db387b6)))) (q (q (q (w 0x3c127c4c5e51eeb 0x14640778f1f1246 0x200438e88bd09d2 0xbfc2748503059a) (w 0x10640e0894285ff 0x35566aa874e8e3b 0x1e3c73687d51751 0x2d2c7684ba984f6)) (q (w 0x3b44558886a9da3 0x3c161488ed19be6 0x86c35583431aa5 0x3494768421b8f1e) (w 0x3c1410d84890922 0x3d826a9c0ef1042 0x16a2768c87d16f6 0xd2c182868903da))) (q (q (w 0x2cb41da83b70592 0x3c161a1869483db 0xc042d187530772 0x7e40fd81bd0606) (w 0x7b6767861303da 0x3cf4692816f0e1a 0x122424880c51da2 0x1c143e58dd10e4a)) (q (w 0x354c07d87090dfe 0x13a428c803b08e6 0xfb42b1855b117a 0x1d1442b4d5387ca) (w 0x216445c808f09ba 0xa3c1488ba90fd6 0x3cdc42c408f881a 0x122424888571a4a))))) (q (q (q (q (w 0x216c424821b1172 0x1c479a81ec8437 0x1c3c45c80c502de 0x1f2c6e887251e7a) (w 0x1c2437f86fd0e0a 0x272c047821b01f6 0xf943c38d531096 0xf74166859d07da)) (q (w 0x13a428c803b08e6 0x23e2b1855b117a 0x2b34391800301fd 0x248c7be40c59ba2) (w 0x22dc1f3840f0882 0x7b601d847309d2 0x3162ad84730189 0x207a10dc0151e85))) (q (q (w 0x23d441547239562 0x3e2445847258dc6 0x22ca3a2c8ad1112 0x1c94457888b1f06) (w 0x7dc69281bb0e8a 0x39b400c84890922 0x3ec5548f81192e 0xec20684730e46)) (q (w 0x16d2392c5630ab6 0x34942cc85e511c6 0x22e4244849110ae 0xc554474590aa) (w 0x1d145668e6d018a 0x20044108725109a 0xf74166808f03da 0x13a428c803b08e6)))) (q (q (q (w 0x23e2b1855b117a 0x20720f6c32712d9 0x23c2b187258e32 0x23e274850305fe) (w 0x89217fc1e30bb9 0x2cb23a2c393072e 0x1d402848e39f2e 0xb447c74923814a)) (q (w 0x3daa554c801103e 0x12443304ba98e82 0x15044454d538912 0x3cde01d871e9e6b) (w 0xba27a1c27d0e9d 0xba27b0c18d06c6 0x1eda7bec18d0456 0x17bc2284f8392d6))) (q (q (w 0x184a7c4c54109b2 0x64c3e182e9046a 0x11042098f6a9f23 0x110479a81469f2b) (w 0x9e40dd81f900a6 0xc9c1cc83d10636 0xebc40c886d11ca 0x3e5e05280509e6b)) (q (w 0x1c747ccc7431ed5 0x2b3238ec1f70e9e 0x229a7cdc8b9116e 0x185c4174f9d9252) (w 0x3e7e1ee882b15b2 0x9fc0fc825b0cc9 0x178c3208ac48ccb 0x219c26a88a2958b))))))) (q (q (q (q (q (q (w 0x3e8e269846a9f43 0x64438f4fa5898e 0x238c0fd4fa78076 0xb9c1628f37002a) (w 0x21f2471c03b1f4e 0x3e7c436881903da 0xb143a786651802 0x157c34a86150582)) (q (w 0x3dec21f87970aa2 0x3e0464b87cb0826 0x63438486ff0e0a 0x13a40c581910326) (w 0x1afc1b64f3788e6 0x3e5464b87c31d32 0x1bfc37e87670e82 0x146401d850308e6))) (q (q (w 0x1a4417488bd09d2 0xdb274cc2e7058a 0x1c0c38e87630abe 0x7dc0fd8f7d049e) (w 0xba41628e99002a 0x3bc4718f3705ce 0x146401d850308e6 0x229a3b1c8bd09d2)) (q (w 0x10fc3348f9f0dca 0x17043318f9c9d33 0x180430b8e990e8e 0x164c1ee8fa10b76) (w 0x3a6627485510d2a 0x7e451e8b751169 0x104c220843f1166 0x22d46bc8662887f)))) (q (q (q (w 0x17043c18f890f92 0x10fc3a383f31116 0x3a644548819115e 0xf7427485510d2a) (w 0x64c0c5840d08e6 0x10fe13d836506b6 0x1d443c0840f07e5 0x11cc2b587a10f4e)) (q (w 0x1dfc20983f28883 0x10fc34a874f0f22 0xd741b284410aa2 0x6340c9847309d2) (w 0x104c3c78796887f 0x10642cb4747881e 0x1d1c1f98acd0ef6 0x11cc22086bd0d2a))) (q (q (w 0x35e64788f6496eb 0x35e44548f3510f9 0xd6c2748b750abe 0x1d1c3c78f6e9af3) (w 0x10fc6bc4e99881e 0xb1c17382e50326 0x140c07787630006 0x22f427485190076)) (q (w 0x50a21fc2cd011e 0x9fc3a74763864e 0x11dc30a4d798512 0x159c2af87929e6b) (w 0xa1e1438f429e6f 0x3d0e30b85ef0b79 0xa1c127870d03ed 0x3b22143c6ff0e9e))))) (q (q (q (q (w 0x11747ae4ec986c2 0x2c4414381f49ebb 0x3e262e286609edf 0x104c231874903a5) (w 0x3c7c4104f95881e 0x3dec3cb8f529e3f 0x247c281819308e6 0x3d4e20984e90586)) (q (w 0x325a5a0cb4103e9 0x1ee27cec50308e6 0x23c23dcc5510686 0x3e9e40c8f9f9582) (w 0x3e727d4c191123d 0x1c142748d4b1ea6 0x3d4e07e80fb1f52 0x3eae4568ad31155))) (q (q (w 0xd2618283490d29 0x22f428c8f53011d 0xb9221fc4e9087e 0x3dec1638e991e0a) (w 0x140c3a3c4e90e8e 0x3a66274855b0ac2 0x13a445e85190076 0x165c3cc4f058ac6)) (q (w 0xb943bd878106ba 0xc16388b907e6 0x146401d88e3018a 0x15842ad88bd09d2) (w 0x13a428c88bd1ea6 0x3e0475247819e0a 0x3e6c3cb4799992e 0x1db41b683430d2a)))) (q (q (q (w 0xb9c3c28783031a 0xc16383f305ca 0xb14127871c8687 0x3ea47be82e703ee) (w 0x325c7c087990322 0x146401d87810686 0x156c78288bd09d2 0x10fc27485030ac2)) (q (w 0x23c21f8563059a 0x365c51e8f908687 0xa1c3c687cb1356 0x1c243828f6f0ea6) (w 0xf9411a82c7058a 0xba42b0856307da 0x64c28187c305ce 0x13a445e85190076))) (q (q (w 0xd0e1a1843f059a 0x23a21fc32d05f1 0x25ac589408f8686 0x1b1c43586250687) (w 0x229a3c0c6ad18da 0x1e043ccc6e50dc6 0x222c2528f2291c7 0x335c49c858d0ffe)) (q (w 0x10543a347ff8dd2 0x219c5cf88ac8e8f 0x3c145be87809e0b 0x3d4e02381e69e0b) (w 0x1a6c3248641063a 0x20c27b7c6dd0dbe 0x3af456c4f7d9e0a 0x3e0630b894106b6)))))) (q (q (q (q (q (w 0xf7e1ef84151ef5 0x2b2c4c7834d1289 0x1ab45408f43047e 0xeac7b781629f37) (w 0x1abc2354f6f821a 0x15c43d48f5c9f5b 0x2fdc3098ba30f92 0x64c3e1854d1ec2)) (q (w 0x2e8e5ce88648c27 0x7da7b6c0371ed9 0x184c0474faf8066 0x147401c8fae8c27) (w 0x184c7be4f6d9eda 0x22d43c088ac8c27 0x21b40bc8f6e8f03 0x1e04782887d1032))) (q (q (w 0x1bc443a47819802 0x1bfc3e24f7d8dde 0x2fdc1f682c71f22 0x3db40c9850305ce) (w 0x13a430987810326 0x15e43b04613859a 0x3d842398b350cd2 0xa447a085030a9a)) (q (w 0x1d8423b8f0c8f03 0x3e4626a881e9e1b 0x16ec120c0250481 0x3d042a68f0c9f5f) (w 0x23c27487809e1b 0xe6c5b646138c26 0x3ec643388770f03 0x3ece37386e510e9)))) (q (q (q (w 0x1ab43738a1110b9 0x3ede5a98be69f6b 0x3edc7dcc6e71041 0x1c22309c6131062) (w 0xb9c1f68d69058e 0x3eee0c985030f86 0xfb4163848f1d19 0x13a428182e71f76)) (q (w 0x3eee0c98f6d0326 0x23c16684e90c26 0x147407d86f88c27 0x11cc2b584410f42) (w 0x3ef607d80c88883 0x1d1c7dfc0fb0a39 0x15c472b8acd0dfe 0x140c2a684730882))) (q (q (w 0x13a41618d951f52 0x184c6a58613011e 0x118c7a086108883 0x1be4384827b0f82) (w 0xba40c88f610fb2 0x305a309c2e5058e 0x1e3c4a1805b165a 0x9ec3814747959a)) (q (w 0xe430881f90f82 0x124c28e8d250066 0x184c3a3848f0916 0x64434682c50d82) (w 0xd947b082e905ca 0x325c7bd8e8c8c27 0x11223a3c4e9058e 0x1e541f985cd03de))))) (q (q (q (q (w 0x7bc1304c178f0a 0x7042e641ef83e6 0x11241f9877b0b2e 0x1ddc3aa838b03de) (w 0x122c24a8493182e 0x1af45ba86951bf6 0xb9c172818d06c2 0x159c30985630e8e)) (q (w 0x7be27485030a9a 0x7e413f827d097d 0x16c3ce81bf0892 0x2b343af8943082a) (w 0x1f246bc8db4837f 0x7e41f987830efe 0x147401980390892 0xb840df848f0916))) (q (q (w 0x3db40c6868d058a 0xfcc3c1879684fb 0xcc01c84490b9a 0x1a5428e848b0926) (w 0xd8435e8b75037e 0x3db40c6827d05ca 0x15342b3856303de 0x1c5a0dfc4e90a06)) (q (w 0xb141b4824f0e3a 0xba40fb81fb0d22 0x40c8801505ce 0x140c2a68567037e) (w 0x154c34a41bf89d2 0x16643208e6883df 0x5cc1c883ba84fb 0x1d4c10e87310ee6)))) (q (q (q (w 0x18443c887c4897f 0x6fa2a9c6950d82 0x3eec220808f059a 0x6fe04782cd09d2) (w 0x122c2498709182d 0x1a5428e8dfb01f6 0x158c2b386bd16ea 0x140c48f854d05ca)) (q (w 0x13a41618d951f52 0x1c5e0e285cc8c27 0x6fc2208613011d 0x205a0dfc1bf1a96) (w 0x2e8a220c8111bbe 0x184e2b888a91f66 0x238a38ec4731bf5 0x124c6f98fa11a4a))) (q (q (w 0x6fc166871d0916 0x13a4281808f0a9a 0x1d1e3c1873a8e3b 0xe42248e0d07e6) (w 0x123c245851d0066 0xe428e47918002 0x1cec20a805b1c1a 0x43c8878f159a)) (q (w 0xb3438e8f668f23 0xa446d3471d837e 0x1e747da8fb68f3b 0x3c143568d010c62) (w 0x15c42bc857b0ac2 0xb3438e8df30ade 0x204238ec1bf011e 0x1ab4522479d9766)))))))))) (q (q (q (q (w 0x16d25d9c8491096 0x1b9c5d94c178d2e 0x129469b4bb39096 0x1b94148858d0d8e) (w 0x5ec4298f930d5a 0x1bcc5a84d3790a6 0x214c4028d371096 0x26643278dd69a6f)) (q (w 0x3eac63688b11b4f 0x1ab436586c7048e 0x228c63688a69b6b 0x1e6635687991b6a) (w 0x3d026dac5e30b69 0x124c38b87990522 0x2ce23cccdfb091e 0x369c43c4b3981f6))) (q (q (w 0x21d26d3c8fd1252 0x124c38b8da711fa 0x7da6d3cdfb091e 0x381c3848019002a) (w 0x34dc3cc8da69bbf 0x13a428184730a9a 0xf5413389e88f33 0x380c196839f12b2)) (q (w 0x22d4692887d0dda 0x124c28e87ff01de 0x5ec6fd848f0916 0x1e6442d88191152) (w 0x13a4281854d08e6 0x61c52183d48f33 0x9f445a47ff865a 0x147401b8e0c9487)))) (q (q (q (w 0x1cdc37e80fd0386 0x369e14886689a6f 0x1b7a701c1c50839 0x172c318869117da) (w 0x1c72706c1c50e2e 0xb3404781bf0f32 0x36d62cc8db4859b 0x39a60f586b90599)) (q (w 0x212a1a4c2c90691 0x38247b18e8d96a6 0x37443ea8ddf038a 0x15e42b0878f0f22) (w 0x1c740df84e90a06 0x39a42b785710d72 0x1a52782c1eb011e 0x2cb435583bd05fa))) (q (q (w 0x1e5c71e8ddf19be 0x15846e8878f0f22 0x6fc27485030af6 0x15bc2b886b90e3a) (w 0x39a478281eb011e 0x15846ef846285fb 0xbf40e28a710a06 0x1c7473485710ade)) (w 0x7ac04784e90d72 0x5fb 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(14,6789194545579405975685),(66,8412530502476195242009),(71,756656420283916329),(76,140754468872399),(77,756652571858640921),(98,16617317551516386011967767815525687302),(106,100067639189659),(108,959366236768223379),(173,824246703075016846),(176,65893467769502801541128334),(223,756652571858739241),(230,17531416839961858464342022),(246,869295345343078550),(247,441404996392206386),(256,959372835650085017),(258,833265998501306502),(259,8523413684433733386406),(269,37936372719621),(270,220455974060076),(288,98967322140813),(297,968389381893333000),(300,55529699713069),(302,30239925592079),(312,7600779218981177393286),(314,131957436235919),(318,132506655170726),(323,11964228463152678199797037170249744388),(325,292766964148076561),(333,117110136283270),(337,106115355779217),(358,50779459666757450440810537),(359,855784546662293654),(365,1139534964633067667),(382,1139465687145291817),(383,8560329705973257527431),(417,140754468397228),(419,155037179830299),(420,441397847418920998),(426,138004615659709),(427,124258908332187),(437,563009333827764284),(453,174826644299830),(455,4501460462632102674469),(464,828762948898046100),(467,1040432681274720431),(480,1139516820946346144),(495,27204041057644087159070738),(527,436892599463755784),(543,7121289988698641997972),(544,633889985467604230172828237848),(551,7859258841836291530886),(559,1153060609002537133),(561,224306412503116),(577,138554573168781),(587,108312969494662),(607,1947272272291694819886332536619024),(612,123709689569425),(618,16980385975),(623,9445818456958974501009),(625,1080987069898621072),(626,1031423831812808851),(681,20771662165440356115957213199719612460),(692,432395047888601164),(698,192420910907470),(715,213861857525859),(777,67704421118839312410476598),(789,9445872513900076630220),(791,9298244508218461790415),(818,4169450593401734242312),(830,77380144857964065217847501),(859,1017933926738911410),(872,1157556511042060466),(892,213856219611140),(893,15973703870),(894,216055242866692),(895,218254266122244),(896,9445818460804647608401),(897,213858904293420),(898,222652312633348),(899,3318039),(900,224851335888900),(901,59380406575172),(902,21761550277852453192908804),(904,3252489),(905,3318025),(906,3350793),(907,495452588557656105),(908,12953493628),(910,50779459666752502504013865),(911,1992356458997280194564),(912,833250047998459944),(913,12147957814),(914,12953026612),(916,3350811),(920,3318049),(921,3350817),(923,3219749),(924,3252517),(926,3350821),(927,3186983),(929,3252519),(930,106115691372716),(931,2662693),(932,3350823),(933,216057927548972),(934,982961267046021349965711179794),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(942,3350833),(943,216060075294796),(944,558499136392511564),(945,65289115526649130328965268),(946,1139534410983850008),(948,12147720256),(949,8892344071106134802584),(950,3350845),(951,3187007),(955,3350847),(956,106115154387079),(958,3219781),(959,3252549),(960,16980123831),(961,3318085),(963,92369177993301),(964,3252551),(965,3318087),(967,222657145061452),(968,16617276999079299553541270505456476167),(969,217709342736460),(970,224307217989731),(971,222108194734179),(972,20605062413339763938176569416853299224),(974,1008905828776198168),(975,2029367050631890780169),(977,3219805),(980,3318109),(982,99512312569920),(986,3318111),(987,8523251547150365327510),(988,224308694573117),(989,3219821),(990,3285359),(991,6644211748),(993,59380406329385),(995,3285357),(1000,138542827675701),(1001,2213848004917117108228),(1004,2213848004917117394950),(1005,4624924240484863793642370216673428),(1006,8892362091551219982469),(1007,8560329705973257527465),(1008,1153060609606918317),(1009,77380587588826833606058132),(1012,756683907134595081),(1023,77379554359467530802897044),(1115,463922444504809545),(1116,463924093772251215),(1117,855785096552554646),(1118,51682885672982),(1119,12953575596),(1120,1013428677374386336),(1121,4026982453),(1122,463909248217432086),(1123,463922444504735766),(1124,1071984270166614182),(1125,47832447057945),(1126,17181819091),(1127,51682885394454),(1128,9445872506201884500116),(1129,34088551882774),(1130,17181941996),(1131,118761685926041),(1132,84122774159492),(1133,10268893316),(1134,1013428127551529110),(1135,7969952822025367494789),(1136,119859049816219),(1137,1139536607323095094),(1138,1134995625105686592),(1139,8302007711854148894856),(1140,8855126288044705611828),(1141,7969862735735947444360),(1142,60480052568134),(1143,534845713204365852970920181800),(1144,16980123836),(1145,972894631594729625),(1146,140754468872421),(1147,864759305693069376),(1148,427891448395448396),(1149,17181941948),(1150,16980123829),(1151,123709555220640),(1152,15101264065),(1153,139103321890989),(1154,12819316908),(1155,977365238222061640),(1156,977365238222078024),(1157,101167352037526),(1158,101167352135830),(1159,8597047484457519939624),(1160,8006751703236677795904),(1161,8707894651363880632489),(1162,833250047998476328),(1163,833201119059836952),(1164,8560329705974398525606),(1165,58035228545009892223819799),(1166,1040449724912705683),(1167,3691421732),(1168,972894631594926281),(1169,7305658334849832984711),(1170,140754468831420),(1171,118210990121095),(1172,16980385980),(1173,7969822186296669438016),(1174,837769048171552933),(1175,84122639433780),(1176,106115355779241),(1177,106115288473640),(1178,30240126607365),(1179,972894631259349140),(1180,9445818456958035034265),(1181,105007722922016),(1182,119307280056392),(1183,139104999669869),(1184,1153060609002873020),(1185,3320765255823988736044),(1186,132507191689388),(1187,1139543209829449917),(1188,959370087072440467),(1189,968384434159108228),(1190,1139548159779283125),(1191,1153027619828400281),(1192,118211795656857),(1193,7010591510957722353799),(1194,69823878703367138647023751),(1195,5839167556),(1196,123708011364494),(1197,55529901023268),(1198,833250047327371304),(1199,101716168220726),(1200,101715093667880),(1201,8560262140434176327816),(1202,105015844151461),(1203,1153060609002676412),(1204,100617327526020),(1205,12819292332),(1206,869295895434641558),(1207,6641553030194527731764),(1208,56631627382820),(1209,140754467790909),(1210,950360688727212182),(1211,139102919516314),(1212,1080973868241920017),(1213,5704810547),(1214,1153045214162190489),(1215,1130509071935774868),(1216,571989054014914226403918659716),(1217,100615582834820),(1218,7969898747490334834833),(1219,88515048603696),(1220,508942496047562769),(1221,8560320698775009566884),(1222,201766424133708),(1223,17181941998),(1224,900803498021822473),(1225,3320765255821304053764),(1226,2140029502323630850052),(1227,76171182117838041390874820),(1228,139100905971886),(1229,7859195782094451409044),(1230,869295344739205270),(1231,1153060609002479789),(1232,4612194984565687156772),(1233,9335097462319832735940),(1234,9335097462319832735908),(1235,34088551882790),(1236,1126024165750956215),(1237,454892702644117542),(1238,7010591510957923836054),(1239,391859902127611912),(1240,1139534965237235890),(1241,454910296507981865),(1242,8412616123095850721344),(1243,633898146676441616215547707565),(1244,9445818464106941382829),(1245,16845750444),(1246,562985691106377760),(1247,563017031214440493),(1248,97311141625888),(1249,508942494772543496),(1250,8855464086055177527368),(1251,184665178586136593),(1252,328801260268757017),(1253,8412616116498780954676),(1254,201764276387884),(1255,10133700633),(1256,8412616117598292582454),(1257,97311141642272),(1258,109953914445833),(1259,508963389318750249),(1260,828762948696899734),(1261,846777897297813668),(1262,1040433780048076967),(1263,508960089106333704),(1264,4169401049959085973529),(1265,508960089106333764),(1266,495452588020785190),(1267,9298285040065083605182),(1268,106115557138606),(1269,454910296977907782),(1270,574473396168393918636818047112),(1271,8560320698774472466596),(1272,1139534414205222966),(1273,46733808017444),(1274,828761849185280148),(1275,900799097895395409),(1276,9335097462319832473764),(1277,105559626096665),(1278,247715573369208839),(1279,140754468847806),(1280,105007051751446),(1281,30240126844950),(1282,75318694191126),(1283,45633423851542),(1284,391851654179504150),(1285,8560320698775009263749),(1286,47833453846550),(1287,106115154485398),(1288,16779165879),(1289,3726571094801937383449),(1290,118761685925911),(1291,855785096552300595),(1292,1126024165952250003),(1293,1949883),(1294,8523260544995784310824),(1295,972895731307700377),(1296,563017031214342189),(1297,113260906021007),(1298,68009493773195773224362132),(1299,292766963879641105),(1300,140752589553697),(1301,959350843269857414),(1302,9445818464106941358256),(1303,328789163828887577),(1304,60480052420678),(1305,495452589698629654),(1306,9445602261634590703761),(1307,9445602263833815285905),(1308,508946894765105169),(1309,7674638264415596716168),(1310,62127776063527),(1311,5192891141994123632034088530215056),(1312,120411020517574),(1313,9298199470568759066736),(1314,140754267152567),(1315,968379483134885942),(1316,60480052568102),(1317,8412562077158187901096),(1318,896317493198864519),(1319,56630419439654),(1320,8781695141208258961583),(1321,1085473625417883808),(1322,9445746394416463552672),(1323,9445818439364976771232),(1324,8412616116498915303476),(1325,563017031214735420),(1326,1071983720075149383),(1327,1040455769877504071),(1328,7969822190145161576581),(1329,508946894630887441),(1330,77378373727311667765043360),(1331,1153027619828441233),(1332,77380144655277889710121120),(1333,8523251547150365376687),(1334,463926292795432998),(1335,131398552535110),(1337,7933045790087140098086),(1338,869295895434641574),(1339,123709488275606),(1340,846777897163235461),(1341,137454054547639),(1342,463922444504735782),(1343,105014636109975),(1344,9445872513900143747260),(1345,463918595878494230),(1346,1044962122310688903),(1347,7969952822025031950489),(1348,636364051456599911014700556424),(1349,1022420481855627428),(1350,1022418282630906004),(1351,968391031027835033),(1352,130303671771268),(1353,360328106927792145),(1354,1085473625753428145),(1355,508966136420106257),(1356,8523224525002509566087),(1357,9445818439364641202336),(1358,495452589698654246),(1359,8449437547608159715461),(1360,1076461478293684399),(1361,9445872480361213518005),(1362,828762948898250902),(1363,16778772591),(1364,815242802085937176),(1365,1017928977191755954),(1366,828762948898226326),(1367,56631627399206),(1368,12282405017),(1369,1071970524258156689),(1370,557137400394735482188583993492),(1371,6494006103054195196039),(1372,9445746381770670342316),(1373,116558434312327),(1374,8855337958878606925848),(1375,1153059506068365489),(1376,139101174472878),(1377,117108257235078),(1378,132506655170758),(1379,7969952822021810364549),(1380,869295895434543254),(1381,140753663148204),(1382,30226466255621554296102916),(1383,118761685852295),(1384,140753663115436),(1385,140753663484076),(1386,77380144655275690485457056),(1387,1130533264211607716),(1388,9445872506202756776100),(1389,17181294764),(1390,9298185943824139460677),(1391,132504104681649),(1392,4612194980715517452305),(1393,132506655137975),(1394,8486403092793753395252),(1395,9445818463007362384041),(1396,14647138180724011745284),(1397,7859137233649826865285),(1398,98964435640381),(1399,824251651749724292),(1400,63777626210742464689619076),(1401,1153054010859258063),(1402,117112149426308),(1403,7969952806079227281540),(1404,1085494519158726825),(1405,15101075640),(1406,4612194980714980483113),(1407,77378373727311667630825632),(1408,64380760554111020678324294),(1409,6493974569610130817105),(1410,7047444454062500708488),(1411,846777897163571333),(1412,14315051745353585434628),(1413,3136320334185749331972),(1414,508960089106317320),(1415,46733808074805),(1416,31131979875570177766735876),(1417,17181941950),(1418,139104060186812),(1419,77380587534761645697310888),(1420,4575067281746565644332),(1421,1787959290313760772),(1422,1837530776884428881),(1423,283757015711555592),(1424,508967237811044429),(1425,16980517052),(1426,495452590638030889),(1427,3173083187703512612868),(1428,9335178504565552709680),(1429,283758665985802284),(1430,1819489987478298665),(1431,16624611794786442849337348),(1432,508942496047636512),(1433,1819515279198765102),(1434,37480722248671019093557292),(1435,30238717452307),(1436,47832917008403),(1437,34088551653395),(1438,118210453495989),(1439,4501496501875354673202),(1440,119685796211885209341468708),(1441,869298094457921700),(1442,45633893752854),(1443,75319768064036),(1444,140754468438203),(1445,139104395632813),(1446,118207634522244),(1447,14429642884),(1448,17181941953),(1449,2072769),(1450,972895731106070660),(1451,549493036112371767),(1452,558495837454975052),(1453,1026932878649893029),(1454,968391031967522999),(1455,463924642386993193),(1456,17181819073),(1457,972895731106570441),(1458,30224768984008543076139012),(1459,118210855485512),(1460,3726625152843020312601),(1461,247725470047715335),(1462,16980123838),(1463,130299712094288),(1464,118211795386437),(1465,132504104657077),(1466,16617297281488903205189176455174963204),(1467,508966137896763471),(1468,2072640),(1469,139100905971776),(1470,17249050736),(1471,40134926139417),(1472,968391031362158617),(1473,127008023158985),(1474,563012082607079492),(1475,1135007168165748790),(1476,16912228437),(1477,16913170529),(1478,58035376132517817715196052),(1479,360328107062009881),(1480,175375997321260),(1481,288265014660677676),(1482,288265014862004268),(1483,77378373745326066475860143),(1484,15973769406),(1485,33853465129440271045066768),(1486,17181941943),(1487,16980517047),(1488,16980516918),(1489,1153060607860932662),(1490,37480242610805455710265348),(1491,436889300592959505),(1492,118478493701241618152095750),(1493,90712461066248),(1494,1085473625686278304),(1495,167679415926828),(1496,140754267070636),(1497,1139509666066645044),(1498,981902929958609095),(1499,869298094457921684),(1500,22542136057873),(1501,118211795820694),(1502,68726255132717),(1503,16980517102),(1504,16980517095),(1505,139104395649205),(1506,8781695141208057897161),(1507,22542136057861),(1508,16980517054),(1509,1139542110049312935),(1510,118211795796118),(1511,118209782145156),(1512,30239858483222),(1513,247725470584791078),(1514,132504104698001),(1515,16174817452),(1516,56631425687559),(1517,436901396496424985),(1518,59380540940324),(1519,76472970819338938235658408),(1520,463924644199129120),(1521,454903699236519941),(1522,106115557138556),(1523,1153060605713186870),(1524,1153027066045136950),(1525,463901000940683272),(1526,105007051849766),(1527,9445818460808339390640),(1528,59380540940356),(1529,1139516820879220900),(1530,9445602263833815474352),(1531,6778626084),(1532,968378385771675814),(1533,463926292258414633),(1534,118761551470739),(1535,9445872508951535780027),(1536,141295566585920),(1537,103908211408928),(1538,55531914502212),(1539,140753663484094),(1540,9445868005349290639462),(1541,17181941932),(1542,9445588706300118097961),(1543,118211795779732),(1544,16980517045),(1545,77380587633869974691815598),(1546,108306794856456),(1547,1130533264413204676),(1548,1153052362061701318),(1549,140753663025324),(1550,118209849516210),(1551,563012082606932016),(1552,137452846637246),(1553,436900845800652817),(1554,1130504673687797908),(1555,118211593429015),(1556,8560329699925943435414),(1557,77379074744119415330734096),(1558,968391031363379333),(1559,562985690770808864),(1560,1040450275608436886),(1561,70126220951332925597876358),(1562,8560262142083443769477),(1563,7969952822025031950483),(1564,1153058959668330702),(1565,1153060608935772366),(1566,1040450275608019076),(1567,118209849516213),(1568,140754468872397),(1569,140754267545775),(1570,436892599463739424),(1571,3800484178484821090336),(1572,563005485335814217),(1573,132503634845865),(1574,1067478469435760772),(1575,8560081976655523119113),(1576,463906499438460975),(1577,463901001544548359),(1578,2089231806845254059076751080964100),(1579,56631426162767),(1580,98414478770258),(1581,1765472634030112814),(1582,7674638256168252850309),(1583,7010591510958326538409),(1584,563017030878896181),(1585,1076486768202145926),(1586,1076488417469587590),(1587,33853944789819433645621292),(1588,905307647540011140),(1589,65289410679069454651039877),(1590,1153060609606951141),(1591,563012082606833724),(1592,4612194980716322824252),(1593,454910296508121096),(1594,123709488251033),(1595,972895731106373785),(1596,83019436843090),(1597,139104194404542),(1598,508960090515644448),(1599,65288783476248604302254213),(1600,4612194980717127925777),(1601,7969822190145161461895),(1602,972878684850626695),(1603,508963389319012425),(1604,84122774061188),(1605,8855513613009849483408),(1606,9445602263833815384224),(1607,4132570621552836050990),(1608,463918595744276548),(1609,887265757279944777),(1610,7969822190145161560199),(1611,30225949719762040749342724),(1612,68916630855267512113897604),(1613,68915560935102388437680260),(1614,1139548160047677613),(1615,120410819035284),(1616,62266690256615718287179910),(1617,1532015),(1618,8892375604550803300525),(1619,1062977070912282788),(1620,100615448576132),(1621,972895731307823254),(1622,69520245219352135872135336),(1623,131403518713964),(1624,37480832969667857997201445),(1625,1842020078028251140),(1626,232759931426677612220204130308),(1627,7121298999747664085137),(1628,8043636202331213807758),(1629,1031448024021876937),(1630,77380144848956865694474416),(1631,9445818456958974894240),(1632,391858252256043033),(1633,1126026915805282482),(1634,118761551708293),(1635,7268863942938726662278),(1636,53330676228118),(1637,64383048373767858728108166),(1638,549493036112338997),(1639,140753663148207),(1640,1153025969956847766),(1641,1013427028241064089),(1642,1153054010859249865),(1643,132506251952273),(1644,8781695141208057831625),(1645,1044962122311262409),(1646,140754267545831),(1648,14430150809),(1649,1085491219885859020),(1650,140753663287486),(1651,70126147096801536703266948),(1652,7969862735735947444372),(1653,17181917377),(1654,8449581680390569533588),(1655,139103590424749),(1656,6789163011584847675537),(1657,1040450275608510671),(1658,436884902143926289),(1659,1153045214162190481),(1660,118761685926023),(1661,68723839262773),(1662,127008023134343),(1663,328780366661992465),(1664,307043285955912527111399260236),(1665,118211795853513),(1666,968389382498336903),(1667,292766964148019217),(1668,138003206561927),(1669,1153045214162067609),(1670,1139534415279956121),(1671,1031441426146566297),(1672,123709488177287),(1673,1031441426146336915),(1674,1044962122512498852),(1675,7969714099905612644361),(1676,14698561690),(1677,140751515803838),(1678,9445872495206566863053),(1679,508967235931873297),(1680,1135039063399170237),(1681,120411020517511),(1682,508967236401635369),(1683,562985691106394148),(1684,9445818460806728720560),(1685,77380144848956864486310063),(1686,1049465172316979241),(1687,69521204589670402503540870),(1688,120411020517526),(1689,65289410679057909309161607),(1690,65289410679070554162667655),(1691,7971234588540125643039092055883780),(1692,100617260679318),(1693,1139543212245655740),(1694,16980517093),(1695,1648379043718479911),(1696,16980476129),(1697,8523224525002509721750),(1698,7859141737249454194841),(1699,12012978229),(1700,828762948898160788),(1701,55529028624425),(1702,65289410679062857581273238),(1703,68009493773195773224362134),(1704,140754468454511),(1705,62129655373895),(1706,30829748465705265861550086),(1707,1031424932129874068),(1708,140752589553857),(1709,1071961177201098902),(1710,7010586989211723513926),(1711,4612122903329531928601),(1712,423386197419933721),(1713,99516071190662),(1714,8449455565305607004329),(1715,47834460635158),(1716,224307687710798),(1717,1085495069048881318),(1718,71335183677961894102401192),(1719,88859848212345678522023942),(1720,1040457421293019305),(1721,4575224925327924543566),(1722,34155954870293305093595161),(1723,1085491218207965360),(1724,1783487578738401321),(1725,119859586490514),(1726,123709689569481),(1727,1153060608801169580),(1728,423386197889835033),(1729,1153060609606541486),(1730,855784545857093785),(1731,8043640691637190017166),(1732,64382716314351885700243604),(1733,2545920927288229289990),(1734,8560068465856640852101),(1735,1013428126947401881),(1736,8449626711987856973988),(1737,16617114660564635238629881849370001412),(1738,391858251249369095),(1739,12027736547755672788998),(1740,37480316339230006986620978),(1741,950360688592978068),(1742,9335097462319832539309),(1743,1031442526463664276),(1744,17181941823),(1745,139104396042430),(1746,9335178461131621924896),(1747,508966136890007593),(1748,9335178463332792803345),(1749,17181425775),(1750,1067469673342738564),(1751,138003139313814),(1752,1071974922103275670),(1753,9445602261634590834848),(1754,1085497268072390852),(1755,1126004368031449168),(1756,1031441426750709908),(1757,8560320698774741164228),(1758,855786745887121574),(1759,4543789653634645920312620712378516),(1760,34155954870289455863111705),(1761,138003005079700),(1762,140752589619353),(1763,7674633757517434462344),(1764,1567320846086340689),(1765,9445818456958840676512),(1766,436884902009765913),(1767,1837521980321603662),(1768,224306882322510),(1769,68726792036388),(1770,55528894382085),(1771,16980492513),(1772,463901001544704022),(1773,47833453633555),(1774,463918595274121235),(1775,123615875099843272185790470),(1776,33539064520742),(1777,463901001477644326),(1778,761192459464155268),(1779,495452590436966473),(1780,495452590638293065),(1781,47832447000584),(1782,139103389237426),(1783,1153054010859233481),(1784,10846928735012546469897),(1785,1134975279442591768),(1786,423386199231766547),(1787,70124486763719268796407943),(1788,17115717215089039464917264092310323204),(1789,432397797070323788),(1790,508962289807368260),(1791,508962288800735305),(1792,120410953269398),(1793,807160482324201356930176049158),(1794,37782068160772245918105604),(1795,47832447107091),(1796,1648378493358686247),(1797,4543789653634535239848178455068820),(1798,1152978134153748521),(1799,65289927187903518518485139),(1800,68009936535594184767340680),(1801,77378373754334915199312032),(1802,137454457176239),(1803,6789122479188067025031),(1804,118761685573767),(1805,118761685328007),(1806,279804977871408416812245041188),(1807,1040451924943102153),(1808,72542190500184229759320105),(1809,4027015221),(1810,124808865546388),(1811,53332622811168),(1812,30829305680793252013326340),(1813,9297992271997732044824),(1814,4575197900431356969036),(1815,463924642588205063),(1816,1071983720276615337),(1817,9298059812248247607377),(1818,1126020317459947667),(1819,8892402627796626940069),(1820,21762140573662811898560516),(1821,508967237542551600),(1822,14905261978522136944672),(1823,436896997912944708),(1824,60480052158502),(1825,495452587550908438),(1826,118761685704851),(1827,55528894382121),(1828,14161494171),(1829,7933050317332106633369),(1830,65289927286993155009855620),(1831,65289410719601851297374341),(1832,55531042127945),(1833,454899300049502253),(1834,846777347407683748),(1835,1783478785128718412),(1836,8449433044008532385925),(1837,137454926880940),(1838,222854899623056136557652131844),(1839,959377234703098004),(1840,117111478493317),(1841,959382182505652357),(1842,1071983720074371111),(1843,391847256133115929),(1845,391853303446970393),(1846,30830929165428868883472390),(1847,3800484190580187258921),(1848,7932928714643804045465),(1849,463904850171043881),(1850,463901001410486280),(1851,216195324652494865),(1852,68009936535594184767242373),(1853,68723436609589),(1854,3210048751038498021398),(1855,391851654179504153),(1856,549493036447842323),(1857,14647264289761727758386),(1858,423386199232012307),(1859,65289927318509556509859976),(1860,65289927187904618030112904),(1861,108312298430598),(1862,139100301033524),(1863,391851654649405465),(1864,118761685950597),(1865,1328595429071634469),(1866,855785096552554662),(1867,31133566525269388095316006),(1868,2515266408180325450594127198986246),(1869,7932928701997742456968),(1870,968378385838825638),(1871,1842007985816510510),(1872,31131795439656287464644612),(1873,118761685827767),(1874,238717171281231877),(1875,436884902143983641),(1876,161082346160172),(1877,7932955736791659626649),(1878,118761685827737),(1879,463904850170945558),(1880,328789163828871193),(1881,1035941177416278183),(1882,279808000370424894123485380652),(1883,486445391383273513),(1884,4612194981816908029993),(1885,255045269358156281734655688708),(1886,11073454133),(1887,34156176249234388490338350),(1888,8523409190731656921241),(1889,1035941177416278159),(1890,14647043587536429703177),(1891,810742502202318997),(1892,68723436593188),(1893,454910296508039221),(1894,25993897608793307228454916),(1895,454899299512557576),(1896,7084364944014125432896),(1897,454917444138770437),(1898,463926292795170823),(1899,53331481927688),(1900,55531914502217),(1901,1787959290783539204),(1902,18610672678221916912980718385530798089),(1903,1013428127618637984),(1904,454911396824932377),(1905,8389091381),(1906,40134926082070),(1907,360328106927792153),(1908,1013428676904353937),(1909,143617668984422448746939432964),(1910,508942496182009897),(1911,423386199433338905),(1912,1837537375027994705),(1913,15053106176229332729888),(1914,68726724976693),(1915,855784546662424726),(1916,27203708975711765798461486),(1917,563012080190865453),(1918,508967236401504301),(1919,62129789599789),(1920,145689183371308),(1921,454907547997511750),(1923,391843405828792327),(1924,869295344537772182),(1925,30829748429675369062522886),(1926,558508482644140080),(1927,52232104517700),(1928,108308271325257),(1929,563012083211083856),(1930,123709488275639),(1931,7600914334117495226512),(1932,508946893221715985),(1933,12684025909),(1934,91816603738182),(1935,82467667492916),(1936,4575080794195117850668),(1937,360328107062009873),(1938,508950742586228783),(1939,14647106637931078631428),(1940,56630687752199),(1941,56631426015279),(1942,65289853400911829846261893),(1943,108311089848390),(1944,6789194545579405934629),(1945,508950742452011053),(1946,1639378441399468076),(1947,217711691604046),(1948,47831507476487),(1949,98531217785703672605704233),(1950,14610258207224705490976),(1951,15089828495700107870212),(1952,62128782958640),(1953,9335137994714801275044),(1954,52782934114380),(1955,16980385982),(1956,123616465476733266517180420),(1957,563012081197621296),(1958,132506252288153),(1959,55531914567757),(1960,97867676172342),(1961,1035923583082487951),(1962,2089311044680208033113542966165508),(1963,29017724957496905730457622),(1964,973058653942692927491902128172),(1965,1393932703807433051257143569812315673599197189),(1966,191323345518671),(1967,2069053397503233977329353310126084),(1968,35737685041193),(1970,1139516265283977270),(1972,1031423831544316038),(1973,88859811120683203371794438),(1974,391858250309730311),(1975,9445818433866076258457),(1976,68726725025851),(1977,9297974255951700525110),(1978,1044962122512515238),(1979,68726724984891),(1980,123616428434603792144596998),(1981,1825632291587963895034968969199622),(1982,1157564208629153856),(1983,1432205708694642746),(1984,9445872508951535845429),(1985,1040432681274671254),(1986,37935298846725),(1987,450407797197316118),(1988,4169450606048332800039),(1989,810716109090504756),(1990,16980041824),(1991,6752323580377926148246),(1992,16980385846),(1994,1825632288867770111421064421892102),(1995,7305658333200229924999),(1996,119989650975759904620478470),(1997,9445872508951535886532),(1998,30226281806193013062418436),(1999,16980123822),(2001,1085491219885859022),(2002,132506252427473),(2003,869290395795685400),(2006,139105066926284),(2007,71335072983970160288530573),(2008,1139536056761712694),(2009,141304223498304),(2012,17249050688),(2014,3210102794234831781907),(2015,391858252256043027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a220ec41d0a39 0x1aae330863f04fe 0x2d5a538cc890285 0x6044084b578d52) (w 0x29946564cdf82f2 0x24e2532c2d10736 0x61c41449398dd2 0x3c1637a8a9a9cd3)) (q (w 0x24f23cec79d10a5 0x4fc0a180530892 0xafa7b1ce69065a 0x299c1ea80ab06ee) (w 0xe7c4ac8a53129e 0x36c414800f0dda 0x14740778f6301c2 0x15346fd848f0916))) (q (q (w 0x158c7348567011e 0x208419681eb09d2 0x20740f5809b1002 0x300215fc1eb037e) (w 0x1f540e28e091a02 0x1e443c78ddf07aa 0x15e42b08dd117ca 0x15bc0bc839f0a06)) (q (w 0x20643cc832d0ae2 0x13a415f871d10b6 0x7ac04d81bf011e 0x1c6a3ccc82105fa) (w 0x7d207fc0ff1eb2 0x3a0c3a74be58606 0x2cb2734c35f0d7a 0xeec35481730e62)))) (q (q (q (w 0xc041818e690aa6 0x3a0e0b983bc8603 0xfcc0fa806b04ae 0x1cf43998783033e) (w 0x39a43ca879704f6 0x1af434a83671ebe 0x1ac0f88e828e7b 0x1dcc1f983910892)) (q (w 0x1d4c10e87850e62 0x1cf42e681c10eaa 0x124c28e871f018e 0x1e446fd848f0916) (w 0x12fa0e0c36706be 0xfca10ec27b051e 0x1cc43c1817300d6 0x7d40fc819f0e76))) (q (q (w 0x67c12b8d54833f 0x1aa410e83b9077e 0x5cc1df419f8aa6 0xfcc224806b03e2) (w 0x1f2c3e487330f06 0x173434486c10c22 0x5ca0cfc19f0b8e 0x1df439883f31e46)) (q (w 0xefc1c887710eea 0x86410b82850772 0x349438f80c7033e 0x123c24584930a3a) (w 0x6fc0e087911bf6 0x23c2a685030136 0x1e6427485670ac6 0xa4407f419f83d6))))) (q (q (q (q (w 0x7ec28e827b050a 0xc00c80151eb6 0x159c28187910ac6 0x23c0df87990a9a) (w 0x67c27481eb0136 0x67e1c3875281ff 0x2cb471e83bd06ce 0x1e5c0358b5702e6)) (q (w 0x34dc38289af0e5a 0x1c5c0df87911f3a 0x123c28e80fb0926 0x158c2a685031bf6) (w 0x1e64047809b0ace 0x70607f84e903d6 0x9ec142828f0601 0x6400a81fb03ee))) (q (q (w 0x147438b8d250382 0x37ec247848b0926 0x159c2b1854d0a06 0x23c3cc80ff09d2) (w 0x290a07fc1eb0136 0x71470488b31a02 0x1e3c3ea88af0376 0x140c3c88dde8383)) (q (w 0x15e42b08dd10382 0x1c7416685710ade 0x23c27482fd01fe 0x2cfa07fc1eb037e) (w 0x3bc78f41c18d76 0x23c7a2848f0a3a 0x6fc2b184e90ace 0x17a446442cd83d6)))) (q (q (q (w 0x215c42c8d390c82 0x6ec55488491396 0xc0659682fd83ea 0xa3c3a780711f31) (w 0xc0438982fd04f6 0x1a24360835f06ce 0xf941f6859d0b52 0x217c49c886a85fb)) (q (w 0x1ba42204301900e 0x1ba47b74441902e 0xc0422082cf10b2 0xee41df838302ce) (w 0x1a5435486bd043a 0x23b417e818f0b46 0x1e7407780c70382 0x122c249851d1e26))) (q (q (w 0x14040028f45091e 0x6fc04d84e90a26 0x158c0f58567011e 0x31e07f83e5059a) (w 0x1d3a0e0cf770439 0x7041af86bd0e9a 0x7e42d185a504f6 0xe40198f6d1d9e)) (q (w 0x37ec247851d0e3e 0x6fc27483ed018e 0x158c07f85670136 0x7ac04782cd0a9a) (w 0x3d5a063c4e90a06 0x31c2b384e901f6 0x7ac047854d0ac6 0x87634686c08383)))))) (q (q (q (q (q (w 0x2d02166c0fd1ead 0x183c5ab8287850e 0xa1a167c6ff0b3e 0x3db416742878dfe) (w 0xd9c14342cf8b4a 0x16a434486c106be 0xe1c13042879eda 0x2cb424a8493037a)) (q (w 0x1bfc3828f370e9e 0x63c2d18b57059a 0xfb41f282cf050e 0x31c2b3809b09d2) (w 0x15342b182bf01fe 0x140c0e081eb011e 0x3d5420e40c789d2 0x1d4a0e0c00501f6))) (q (q (w 0xc2c0c78f3b04a2 0x3db476a851d0592 0x1bfc07e8d950386 0x395c3c787890382) (w 0x216a0e0c5710ade 0x3dfc74b41c39d1a 0x165459281c50692 0x37cc3b48bb2850f)) (q (w 0x31c0f581bf0136 0x18ec13f8b28857f 0x3b445bd86ad0c7e 0xa1c0e1871910fa) (w 0x37443c787770faa 0x13a42b885790ac2 0x23c2a680c7037e 0x70e07f82bf03d6)))) (q (q (q (w 0x3b547a78ed31ea9 0xa1e07f859517f6 0x20a215fc0c71061 0x130423542cd8386) (w 0x1b3c357847b0a8e 0x2534196858d0b16 0xde41668bdf0de6 0x16742898501057e)) (q (w 0x26c0e18cdf01fe 0x150452c42cd83d6 0x214c402885b1a1a 0x167404d81bf059a) (w 0x7ac0e180ff018e 0x15f46d241c39042 0xa443188d250cc6 0x1ab41d588170dc2))) (q (q (w 0xb3639188071786 0x1b8437186311c41 0x212435683ab173a 0x26c6f98579059a) (w 0x23c0e180c7037e 0xf940e042cd83d6 0x7ac04784e907da 0x140c2b082cd01fe)) (q (w 0x240c5d841c189d2 0x201c37282cd8d5a 0x1c8c40288111032 0x26c0df80c70382) (w 0x31c0df8f8b03d6 0x302a063c1eb0382 0xb3e40286e51206 0x19b436f83ad1331))))) (q (q (q (q (w 0x5ec2c6847b0c56 0x1ab437286c71252 0x6fc0e08829059e 0x3fc2ce82bf0136) (w 0x190471040ff83d6 0x16346eb84a50c62 0x3fc42b86e502f6 0x15341438829059e)) (q (w 0x23c0df809b057e 0x31c0e081eb0386 0x20840be87e6811f 0xf5414e89e88137) (w 0x31e1cf86ed07b2 0x365207fc08f1035 0x122c5bb41bf8586 0x706301854d1bf6))) (q (q (w 0x1bd415b8ad51571 0xaa44f48c8c8387 0x20a2143cdb3053a 0xaa445f42bf8302) (w 0x1122167c3d507b6 0xa0c0b8405580aa 0x69430d85bc8507 0xeac4d642fd8be2)) (q (w 0x1b721a4c10d0603 0xeac486841d8d36 0xa0c3a74441821a 0x25ac56542838e5e) (w 0xb3c1b98930897f 0x1b9c2a9c179129e 0x22fc709463b8662 0x1b9c167837b06e6)))) (q (q (q (w 0xf541c98930859f 0x24c457f439387b6 0xe4e1c983731582 0x333a35dcc4315b5) (w 0x361c0b14719875a 0x1b82056c10b015a 0x1c7634d82d3128a 0x89416b815706b1)) (q (w 0x2f646b7471f935a 0x1cf634682e28e63 0x1d3619183210f0d 0x73a3b4c5e71a29) (w 0xc1c18483870b86 0xd8c3a947738a2e 0x45c007479186ba 0x2c4c3278d828f2b))) (q (q (w 0x1e5e37286ad1bae 0x11aa3ccc1690fcd 0x105428e479d8c46 0x208c0bd8a248f93) (w 0x26641d68b129273 0x26b613a8162929b 0x3e6a4e5c3ad19a1 0xeb470a4a258dc6)) (q (w 0x26bc14a806e9487 0x18fa52cc08f1e82 0x2aa633486610502 0x1f224e5c9cb15b5) (w 0x5ec41447c981fa 0x2cb60bb87e695ff 0x20ba59fc8fd1041 0x1ab45968da91822))))))) (q (q (q (q (q (q (w 0x2f6c4004b41967e 0x1dcc1c28d9896af 0xd6c16083bb1b2a 0x3c0d382f905ea) (w 0x3bc082810b0a3a 0x1d242b08b411c16 0x2cfc40d832f103e 0x15dc2b184e91062)) (q (w 0x15c46e885010a26 0x1dce5ab808f0af6 0x6841248ab70415 0x266411282790d9a) (w 0xe0c1d683a5077a 0x2cb43f380a502c6 0x1ec608882f1b52 0x36c070800f0216))) (q (q (w 0x2cfc40d832f0ee6 0x23c5ab88310d5a 0x2d5a3b9c57b0ac6 0x1c8e3b982fb0e46) (w 0x20023b9c4e91981 0x37ec247881f1982 0x2ade2b3854d09d2 0x198a59fcee11f0d)) (q (w 0x2adc4184b418d7e 0x2d5e2398502956f 0x20043b9848f1ae5 0x207c35c854d09d2) (w 0x37ea55bc723156e 0x15342748b5796ae 0x31c4104b778e46 0x23c390881b1052)))) (q (q (q (w 0x14c4d740c795fe 0x16f249cc939027e 0x17c42c682150cee 0x6a452c882f0dd2) (w 0xf9437e882b0e1e 0x1ec473893d07ce 0x3844ab800f07ba 0x20a4197893901b6)) (q (w 0x3bc07e80fb1036 0x49404780c71ace 0x1c8c5bb848f15fe 0xeea063c81f156e) (w 0x1c8c414467786be 0x123c0778d669273 0xb442a68dfb121a 0x317a4abc5670e9a))) (q (q (w 0x1c8c4ab49af92d6 0x76c7c74723818e 0x1b94551892892af 0x51252cc74d1062) (w 0x296255bc0930a82 0x31e06389390e46 0x15342b185671bf5 0x2cfa391c773091e)) (q (w 0x31c40e477381f2 0x24e60ee8274818f 0x20a24a9c11112a5 0x2f6c4034a598ac6) (w 0x2ce41a38fbc967f 0xb9c28180190dfe 0x1ca427481bf0586 0xb9c1628e1c868f))))) (q (q (q (q (w 0x199c2d2859f0502 0x202440b8d010cc2 0x1b8437386e30c62 0x20643568b9d0756) (w 0x15c4274850317b6 0x395c6e88347167e 0x15342b885790ac2 0xedc786459f818e)) (q (w 0x228c09782e911c6 0xfb400a80190c26 0x22a42a68ba50ec2 0x1dcc274850308e6) (w 0x2964063859f1022 0xb941ae8d988b3f 0xfb42ca86ff058e 0xd1c40f46138a06))) (q (q (w 0x15c46e885610f26 0x20823b9c54d018e 0x292468048e38c76 0x6ec0ee8631105a) (w 0x1b8c48586e1105e 0x1ab45ce810d0756 0x1dcc40d883112c2 0x15846e88793068e)) (q (w 0x153404785710af2 0x1dce2cf8a59018e 0x9d432a84691971 0x8840ee82d9167f) (w 0x242c48686e1043e 0x4341d583490dc6 0x219419486ad1746 0x22a4047883f0b3e)))) (q (q (q (w 0x2d5a2cfca590ee6 0xd1c3d24b578a9a 0x15345ab8f5d0f56 0x1dcc2cf834789d2) (w 0x29122cfc0c714b2 0xc94376890d0d36 0x1474077881f1042 0x37ec247878709d2)) (q (w 0x167c2bb854d0ace 0x2dde39a819c8ee7 0x1b0437c85a50462 0xb94174868d0032) (w 0x23c07b80f3161e 0x1dcc1b28d671002 0x31c2a68dfb091e 0x1dce2b3859f0aee))) (q (q (w 0xb1405b822b06d9 0xba43b6873302ea 0x5c3d5812f05ce 0x12547ae80150032) (w 0x2e945ab85030916 0x167c2bb80c709d2 0x2de3b28818802f 0x1cfc38181d104c1)) (q (w 0x171c1db83b306c6 0x125424987a1058a 0xb9c3df82e9091e 0x43b0856b025e) (w 0x2e9423980150032 0x1dcc05b8503002e 0x31c2a6808f09d2 0x3d9200bc59f0aee)))))) (q (q (q (q (q (w 0x2de2bb88e50302 0x7464368b5310b9 0x26744ac89390dbd 0x125643e83ab0dda) (w 0x74424a87811ec9 0x2de2bb80b70ed6 0x201c40c87811011 0x2084376844083a3)) (q (w 0x208224ac915103e 0x23c24a4733830e 0x1d962cf8017092b 0x24323b5cf0f16ad) (w 0x207c1b2810d1a8e 0x20c23b9c08f12c2 0x207c3b988e589aa 0x5c2cf80c70eca))) (q (q (w 0x211c26a8834802f 0x2174167886c8ecb 0x24e604787648ee7 0x21ec00c81c1192d) (w 0xcc4374891f0a06 0x24c2a081470b16 0x2dda0e0c577087a 0x362c48f86f906d2)) (q (w 0x208c3b583e507ce 0x147407780fb0382 0x15340478dfb091e 0x159c27481bf0aee) (w 0x5c39188010e66 0x33ec07f859f018e 0x15dc1a380c7002e 0x5e06380170b3e)))) (q (q (q (w 0x246a063c1a91ca9 0x1eb440e41c1941e 0x32cc7c28502868f 0x12246e8459f89d2) (w 0x20040b6859f0b02 0xd1c2cfc8bd0a32 0x1c7a1a3c01709d2 0xe6c1e9829d0552)) (q (w 0x1e346cb85808e3f 0x4bc00a8cb31bf2 0x146407b8f7b02ce 0x20c2391c0f309d2) (w 0x646fc42cf859e 0xb040ee82e710f2 0x1dcc167891b1216 0x3bc07b85030e46))) (q (q (w 0x1e1c2748801117a 0xd1c2b085630ab6 0xc9440f42cf802e 0xfb46fc8878868f) (w 0x21bc274890f0bda 0x4bc0b587ee8e47 0x1c8c22b80530122 0xf7c206834710de)) (q (w 0x3cc281851907ba 0xb3c48b88bd01ee 0x23c274855b0ac2 0x144c2a28787002e) (w 0x3a62167c5770a02 0x167c167434787ca 0x2002167c01709d2 0x5c16785459dde))))) (q (q (q (q (w 0x167e25d87ee859f 0x1c242d187b90d29 0x140c00c8f9d0e47 0x140a399c91f1186) (w 0x18ec4184347868e 0x1dae16780ff0ac6 0xd1e2b184e9068d 0x2082399c2c30e65)) (q (w 0x3754391476b8ed6 0x1c8e28182e705ca 0x2ab41be81a11ca9 0x206c40f881d0f1b) (w 0x1eb6077895d1062 0x2ae0eb80ab00a1 0xfb441585f313d9 0x20b445c8dd10e12))) (q (q (w 0x2944cc805103be 0x140c00785430156 0x23406d80e1028e 0x36a459687e71c16) (w 0x20741978c11105e 0x3ec41886ad1036 0x23c28985010f5a 0xec20680ef0aee)) (q (w 0x158c45e84e90a32 0x14600b82cf0ed6 0x39b43c986130189 0x362c1db86670922) (w 0x158c2ad803b0afe 0x1b3a062c5030ac2 0xab430f8215047e 0x20aa3d6c6e30bea)))) (q (q (q (w 0x115473685f30c26 0x160479e84a50912 0xf743d6882f018a 0x207c4b085030602) (w 0x156c20680ef011e 0x24c5c485610ac6 0x22f401d83471046 0x1dac02884e90a32)) (q (w 0x3fc1678125002e 0x31407d8732818b 0xec2b18051068e 0x5c27488bd0a32) (w 0x3164dc896a80a3 0x202407782d10381 0x24320e0c0ef141e 0x3e4441842cf85a2))) (q (q (w 0x3bc167881e868f 0x3812167c017117a 0x215c00884190ace 0x242c0ed81dd001e) (w 0x3e2c486851905b2 0x22f407780f701e6 0x13a416788051092 0xb3e3c38051002e)) (q (w 0xb3c40e874d103d 0x20b2167c0170a8a 0x350c41186138826 0x206c55b881f05a2) (w 0xb444ab4733811e 0x36c070881f001e 0x23c4ae881b0e66 0x1394007473381de)))))))) (q (q (q (q (q (q (q (w 0x1ec04680870ff2 0x140c7bd88228e9b 0xec07784e9156e 0x1ccc07d855f0ace) (w 0x1ec49e88e68ed7 0x384281800f1ef6 0x13a407f876b01b6 0x157c2b3803b01de)) (q (w 0x24ea07fc73301f6 0xcbc40d473384f2 0x1464047882901fe 0x3fe40e88bd09d2) (w 0x1dae37286e91169 0x5ec47d837d1395 0x1ec05547ad8dca 0x3bc3d688308157))) (q (q (w 0xb3c07f8829117a 0x3fe40e801700a2 0x157c34a85a316e9 0x140c28c80190d7a) (w 0x3e72167c91f05ca 0x641ef86c10b4a 0xba4281868d058e 0xd942af84e905ca)) (q (w 0x14441443df8076 0xb9c35e838e8f5b 0x25b448d438f85ca 0x645ba48e781de) (w 0xe3e17282e7071e 0x2082473c8e7103d 0xb04473881f064a 0x1442af8801071e)))) (q (q (q (w 0x13a400b88bd0a06 0x2da1c7c0ff0f0e 0x14041c780ef0a26 0x1eb43c38017117a) (w 0x151400b84e90a32 0x35c445940b7802e 0xf7c472438f95ba 0x207c45e84e90a32)) (q (w 0x5c07f87ad016e 0x1eb205bc0170a8a 0xb3a24ac0b7092a 0x5c27484950586) (w 0x2d92167c0ff00a2 0x140c00c822f0e46 0x22f407d891f05ca 0xb3c1a382c3037e))) (q (q (w 0x3fc00b808f09d2 0x6143f342cf8f5a 0x38241c389a6892b 0xf7c49c45458c7e) (w 0x5c45e84e90a32 0x1e1e07f87ad059e 0x4947158d4f1115 0x1b942a0858a91cf)) (q (w 0x239e07788e71046 0x24a21c7c38f10d9 0x104c1c78d8b06b6 0x103409288e7087a) (w 0x1e1c27485030076 0x22f428c83df15fe 0x1443d680b7002e 0x14607f82cf09d2))))) (q (q (q (q (w 0x1c8c00c836316c9 0xb0c07d891f05ca 0xec1ef850300a2 0x3fc16788bd0a32) (w 0x5e00b808f09d2 0x350a028c6350ccd 0xa041de408f85a2 0x1a7c3ef40b7870e)) (q (w 0x73a07fc5ed1a86 0x381c59c82cf84ae 0xf7e065800e871f 0xe4a274c3590449) (w 0x385a391c6f30302 0x1ec105478780f6 0xf9c72e47ad83ae 0x239e11483be917b))) (q (q (w 0x105428e8033088d 0x246e4b58d84921f 0x163245ec8bd0a05 0x305a49cc6ef098e) (w 0x24f663685f10c2e 0x67207fc98101fd 0x11c42224957845e 0x4a40778d3892bb)) (q (w 0x4340bd814292db 0x26760d289f89303 0x1a0a322c6450bb5 0x1bbc636464b8c96) (w 0x27b64fc82249397 0x27b24fcc6e513fd 0x98c4cc8d651516 0xbe24f6c211042a)))) (q (q (q (w 0x6a44f6494d929a 0x16dc0158dac93db 0xb4c49649ff8b72 0x1722496c2f305f2) (w 0x38a2545c6350392 0x12343314aad947a 0x194c370448d8cd2 0x2d5e0b48cfe956f)) (q (w 0x375a5b2cc1b15b5 0xfe42de4b758c9a 0xe946254b778c32 0x2e9602c812a9747) (w 0x115c22d84990875 0x2f0e31885de9763 0x1b825edc64d0869 0xc6a5efc16304ea))) (q (q (w 0x302e0ee8e310daa 0x3a60bc019161d 0x98c0f44a4d949a 0x306e0dd830883d3) (w 0x310e2b3855f1285 0x2e522d1c5a30a05 0x32361848c5f84ae 0x5a44c44c979cce)) (q (w 0x334626985909313 0x115268ac4cf0d0d 0xc6269bc053081a 0x72c4ca4d43820e) (w 0x2f0e2068bc29a8f 0x246c0d282ab0415 0x12ec333491b811a 0xb9c1b1819c9a9f)))))) (q (q (q (q (q (w 0x3aa40ce4d5585ca 0x359e39b870e9acb 0x67a6b9c4a50889 0x1894492419f870a) (w 0x362e02e8cb29b0f 0x1c7a6ccc22f1e41 0xe4e19283930d5a 0x1d8238fc4b70891)) (q (w 0x3a4c0e74da58962 0x36ce25b8a929b5b 0x271a6f9ccef117d 0x5ac5dc49c782d6) (w 0x37e61178d649773 0xc6a702c35b05d1 0x3eb43154e0b84de 0xba44b987c29c27))) (q (q (w 0x26646c38ada92e7 0x6d26c3cb13075a 0x6cc2dc4e15847e 0xcc42a94e1787fe) (w 0x31ee3278c7a8aa7 0x31ea70ec64f0bb5 0x31ee560837b117e 0x230a391c3250e45)) (q (w 0x2b7a4abc91f12ae 0x277470e4bff97fe 0xfe44d149dd844a 0x387630f82249347) (w 0x19fe30f82390cfd 0x336251dc2a71475 0x5bc0384cd98c86 0x38ae11f85b69c43)))) (q (q (q (w 0x24125e1c1bb1785 0x178c6534905874a 0x13062608586994f 0x30c05d82670579) (w 0xaf6256858084cf 0x4b271ec10d028d 0xb144a1405780ae 0x397623d862a9cab)) (q (w 0x1b1a734c34d06fd 0x132462e4e5d9cba 0x3a3602d89de9d07 0x2942749c2810f21) (w 0x18cc75a4e978c9e 0x4344d68a109d33 0x63417149ad8756 0x35c2aa84fe9d53))) (q (q (w 0xb5c4d4835901af 0x387e29a8e1e8aab 0x287a575c2d115d5 0xb4472c4a1f8a66) (w 0x3a462978e909cb3 0x254a35ec6bd0f71 0xc8404747b98652 0x254e2f78b76811f)) (q (w 0x2625bbc3291bed 0x1ba426f40998dca 0x33ae3768cea89bf 0x335a6fbc5331d0d) (w 0x17a466c4cd782fe 0xd26194834899b3 0x1ffa143c32b050d 0x3405647ff8dda))))) (q (q (q (q (w 0x299618f8a64815b 0x246a0e1c32b0385 0x7246f1491b8652 0xe3e002838e9bc7) (w 0x3e521c9c6e70725 0xc9c1e04e87882a 0x3b0629b8ec09d6b 0x70a056c4690159)) (q (w 0xe9460941c38302 0x1ac470e4ecf875a 0x4ba367c6cb0d9e 0xc7270ec16900d2) (w 0x2e8c36f4ed18d36 0x2aca5d1c6471a52 0x54c1ac4ab38c9a 0x27364e6863e86b3))) (q (q (w 0x2002769c19105cd 0x12d44174ee182da 0x3c361ba8a4a9ddf 0x50255bc3ad156d) (w 0xa043aa4f138102 0x26644964f21851a 0x336666c846a925b 0x113622684790811)) (q (w 0x35b2791c69f062d 0x35b62cc8ca7047e 0x2b9a180c3290601 0x329c371827d03fa) (w 0xca479141fd8c2e 0x2642354ae7821a 0x26645a482248133 0x329e4b5831c9693)))) (q (q (q (w 0x222279bc35d05c9 0x25ca79dc8170126 0xb1c17349738326 0xba40cc87d29e7b) (w 0x153c28c425984b2 0x153e3c5878f1b2e 0x23c23c5c1670b15 0xa42884d9798f6)) (q (w 0x3d562038a0b1e9f 0x23527abcb9d103d 0x20aa3f0c6ad0fc2 0x1804312881d0f86) (w 0x212c59888589eb3 0x1b341ad86e305ca 0xc5c160869b1eb2 0x3bc7ab8f830756))) (q (q (w 0x285a7acc33b0252 0x206a50bc2e50706 0x207c7ab86e71eb2 0x3d6e72b88ce9eb3) (w 0x3d647ab86e713f5 0x3d760f082249eb3 0xef27accf591001 0x3daa749c3bb1d26)) (q (w 0x3d647c64f5f8322 0x3d8e00b88249eb3 0x58a7accf59103d 0x17944c54f678152) (w 0x10042dd4f6d8b32 0x8a43344f6f8c46 0x9941124f778462 0x4bc13c8c4e84cb))))))) (q (q (q (q (q (q (w 0x5b44144c4f877e 0x313e75e8c4e9ef7 0x62c107823d0d99 0x1a7c16b82e713ba) (w 0x34e435681dd0582 0xd6c6274ebd83ba 0x4bc07780531d7a 0x20a40ee816d0252)) (q (w 0x10ac2a4850a989f 0x1fac6c6800f01d2 0xb643ef89dd1b52 0x144c34f86a105ae) (w 0x5c42786ad03ba 0x273c69c885310b2 0x1b8c627885302da 0x1f7e7ac8b9d03ba))) (q (q (w 0x9e4155859f1651 0xb9c4ee818b041e 0x34e4160869f05ae 0x4a409780ef00a6) (w 0x77435686b91802 0x27ec4b6459f93f6 0x167c1ad82e50582 0x2e743ef884b10ea)) (q (w 0x167e26a8f5903ba 0x1bfc22283e11cad 0x3cc07b851700c6 0x12d463e8129025e) (w 0x225443f87df82da 0x1b324b6c88f1122 0xd6c2848cc5189a 0x34e416086a105ca)))) (q (q (q (w 0x3dec0944c4f8d5a 0x313e0ee8c4f01de 0x216442687df10a9 0x15244b68c4f10a6) (w 0x9623efc0170a26 0x13543ef42598f22 0x3d642f385ed0bd6 0xfa44ad459f8b3e)) (q (w 0x1e4a3efc1991baa 0x146c57484ef1bfe 0x167e2cf882092b7 0x3d642cf8c7b0725) (w 0xc721c9c801103e 0x2ca22cfc96b05ae 0x36b24b6c35b076e 0x230c19f825700b2))) (q (q (w 0x247c18383091bd6 0x214a574c0f90586 0x313e07c8cc90f2e 0x16fc5748d8d9096) (w 0x17b44374ae983d6 0x6ec02983b30422 0xc246f581291186 0xb0c48f818b1cce)) (q (w 0xcd45748d8d01f2 0x3c2a574c39305f6 0x95c783822f067e 0x399c1848deb1186) (w 0x363607c82c3123e 0x3632574cb5315d1 0x3e4161891f0f3e 0x1b9c63d8a368f3f))))) (q (q (q (q (w 0x19c3f58c4f1096 0x4a40b3879f1066 0x16fc57483371bd6 0xe4e1c980f905f6) (w 0x1e7e1b188e705d1 0x147a1c9c3931001 0x1fae07e8309007a 0x239e2bb8cdf0b15)) (q (w 0x11aa51bc49908d5 0x5b41dd4ae98802 0x31ee203800e989f 0x4b25d4c6fd1751) (w 0x1dec1fa4cdf82ce 0x3af623784469b5b 0x364a02bc0f700ad 0x207a6c9c193031a))) (q (q (w 0xb0c6c94f079f1a 0x3d663268ae89b27 0xdfa7bdc6311421 0x12e402a437f869e) (w 0x3dfe277851a80ab 0x270a742c4f11d09 0x105402d851f0072 0x18042528da69387)) (q (w 0x2ea2c8c6c70b22 0x126c2354f83814a 0x3f45b54f8588f2 0x1e1e198878696d7) (w 0x3e1e377853d0b15 0x64c1744f8d82f6 0x3e460ee8d849f1f 0x5227c9c40b0a11)))) (q (q (q (w 0x241e029806b120e 0x242a7cac4f50a11 0x3740074f99821a 0x3e766d58a329f37) (w 0x3e7a6ecc2c31bb1 0x3e7e1cf86df0c92 0x89430f8f1b1249 0xe9638c8b13074a)) (q (w 0xe945f3cf9f17cd 0x185c2f18d6c9f43 0x3ea60e28a7c9adb 0x377e31e8ddf0fad) (w 0x271a7d5c0f91bb1 0x22fc4a349c781f2 0x13d4351494786f6 0x3ed634988b69f5b))) (q (q (w 0x3ede35683ad1b05 0x31b449e86af15d1 0x306e60d85dc927b 0x3e1a38fc0690e3d) (w 0x25cc4154fbb830e 0x37a43808b8e9f7b 0x20cc2fd885715ca 0x1422380c84d10aa)) (q (w 0x3b1c2874fc18d32 0x60449c4fc38b76 0x2b0456f864a9273 0x24e4574464b86e6) (w 0xdfc68c49399f86 0x26430f8fc589ea 0x6da04cc8d50c3a 0xb445f9831f160e)))))) (q (q (q (q (q (w 0x59c094461f86f2 0xbd27e3cdcb17e7 0x1a8430e8ab516b6 0x187628588d10a22) (w 0x22da367cac10d9d 0xe7c6724ab589de 0x312c695822496b7 0x185c34b86b1133a)) (q (w 0x34ac5604c4b8be2 0xe7436f4d2b856e 0x20546f4880a9f93 0x34641a78ad09f97) (w 0x24a43f0846b09ea 0x3f14235434f9882 0x2b4662089290fc2 0x21e27e2ce290611))) (q (q (w 0x39a436f4fcd9bd2 0x304449486470fc2 0x3e4e6628f929f9f 0x2cba625cc4b1279) (w 0xc247038f291516 0x7142ca8bdd032a 0x14f40c388c0832b 0x200c75b88129183)) (q (w 0x3f467d5881a965f 0x3f443b28eb71055 0x20b2597c6b9165e 0x18045978eb79b2e) (w 0x3e40ca4b2f9a82 0x2f740c78f8b032b 0x21644008d9710ae 0x1ae4597883310aa)))) (q (q (q (w 0x230447e8d410c02 0x1f8a460c6ad1cba 0x3d92597c53d01ca 0x6565ee818f032a) (w 0x742686c53d1a19 0x7461d786b91186 0x74440f8fd11d6d 0x7463c0892906b6)) (q (w 0x215c57281c51cfd 0x20044198bb31b2e 0x13d465d83af03a2 0x23f46a08d0d0f3a) (w 0x3464669837e83a3 0x39fa1bfc92909ea 0x342a5d9c1c50826 0x194c7e44d0b8a7a))) (q (q (w 0x34664948ac10ca7 0x346c4668cd31cd1 0x3ade29e85870936 0x377464384ef1325) (w 0x2fcc52a4fc99506 0x647e4884d0a76 0x16545ee8f290b4e 0x230c42a8d9710ae)) (q (w 0xd6c30080f9105e 0x18ac23688fd1252 0x207a52acd410d5a 0x1c8e4008a550e46) (w 0x9d451980ef12b1 0x256620986df0c62 0x1e5c405839d102a 0x3e7252ac6b91f4e))))) (q (q (q (q (w 0x365c45f885715ca 0x23f43f080f91186 0x32ec52a8781103e 0x3434391879d09ea) (w 0x1e766a0892906b6 0x36aa52ac53d12f9 0x3a3c5198ae58706 0x14ec2604bf381f2)) (q (w 0xdfc75b846a9f3b 0x3ade06580e886ff 0x161a7d3c5e713b9 0x3e4a7e4c53b099a) (w 0x347672e8d1d0d32 0x24a43f08e691625 0x251c1928bf49f27 0x267c5a44bf5856e))) (q (q (w 0x180470289249fa3 0x37a27e9c19317ba 0x20d46a8c3ab1aa2 0x219a7e9cfd31072) (w 0xe961d28fd3173a 0x1ab47e9ccdd1059 0x3b3c36f43a5874a 0x2c9442686311d9f)) (q (w 0x3f56356881b1cde 0x2f047ebcc1110ad 0x21527eacfd51fb3 0x3f567ea8fdb9822) (w 0x35464268d511091 0xd62767c6ad1d9d 0x11ac42f82d70746 0x191c6f48c131332)))) (q (q (q (w 0x1ab476786310c92 0xe947ea8c411aa2 0xd0a1acc3a51fb2 0xd6443388551696) (w 0x206a1a1c3a51faa 0x2dfc40043599a96 0x50427b8c688747 0x2d4442543a58a16)) (q (w 0xe925a5cc111f42 0x236c1d2c53f1cc2 0x398464c4b519cc2 0x326627a846a9827) (w 0x20ca1acc3591ead 0x303442b4d519822 0x169a5e0cbc11f6e 0x7145928bfb1bbe))) (q (q (w 0x368c7eb85951daa 0x2fee32b8383070e 0x59c40080e516a1 0xd6c5fd83bb189e) (w 0x2f0446a8b230c02 0xd0c1ac8f571aa2 0x398a1a1c82b1696 0xd0c414435987fa)) (q (w 0x192c2098d728687 0xf741fd8ae91072 0xde46b68fc31086 0x1a5c34c86af06f6) (w 0x192e30b8c6d1282 0xbbe56c82ef0a1d 0x8921a1c8f50685 0x5ac3f342a7854e))))))))) (q (q (q (q (q (q (q (q (w 0x22b44b9885891eb 0x2b66592882c9283 0x20bc1488da10771 0xd6c1a18b791036) (w 0x250c12f8662964b 0x2c9447d4b4b966a 0x2c965bd881c91f7 0xf625bdcdf31625)) (q (w 0x2b221ecc183064e 0x139c63c4ac9821a 0xfec29f85089783 0x30360f1831497f7) (w 0x2caa636c5e51045 0x3942874c7984be 0xeec146819e9aa3 0x2fdc5ac4d6d877e))) (q (q (w 0x142c5e083a497ef 0xfa458643a58a7e 0x3ee447d4bc180ca 0x1846594d738aee) (w 0x377e7428f3e9b47 0x1c246ef88cf0fd5 0x10644764ddf9d0a 0x1b8c47d4df38c66)) (q (w 0x7d276ac5771d9f 0xd140e986950b42 0x1f5c3a587491bbe 0x2f04209863f0f9a) (w 0x97c28c851b0076 0xe9441143458c0e 0x3e3c303c92f0b43 0x34946d383b9068a)))) (q (q (q (w 0x1544417829112da 0x5c35c8b5909de 0xd162c081670d5a 0xd1423b8da7105d) (w 0x2f742a78b32868b 0x97c3e18b19031e 0x1b3401d86010cc6 0xd6c19f85190a36)) (q (w 0x38b459883bd09de 0xa4400b86b90afe 0x18043e1454f896a 0x181c7c7835b0d9a) (w 0x2cb4303c6ad002e 0xd1441784b50976 0xd1640d8d731daa 0x1c22599c4b3105d))) (q (q (w 0x270c5e0851909e2 0x20bc69286070922 0x16040b3856d0f56 0x118422e80170d72) (w 0x181c255882e8c0f 0x35cc40d8ed5068a 0x5c35c8b58868b 0xd161a2856f0ae2)) (q (w 0x20bc303c6051b4d 0x35cc40d86e3068a 0x198a3d5c57711f6 0x2ccc1a249c3954e) (w 0x15dc47d86e30f56 0x1eae278851c868b 0x1602599ced5105d 0xd145998ee10a9e))))) (q (q (q (q (w 0x153e6b986ad1036 0x20bc2558ee10b01 0x181e25986069783 0x153c713816d102e) (w 0xd1440d8d731782 0x15c45ac43459daa 0x1ae400b83450ade 0xd14303882e868b)) (q (w 0x20ac6b9881b1daa 0x153e0b68b7e868b 0x277c222806507e9 0x85c59a4607896a) (w 0x181c20986ab0c7e 0x1d443af877b0f9a 0x1602303c4b51a02 0x2d1c22a4bc19dde))) (q (q (w 0xfec7b685e50316 0x16f42cc85fc968f 0xf74300818b0b76 0x1ac549866903f6) (w 0x8926efc43d0526 0x180431286611946 0x147a651c6ad1486 0x22dc209868f0e62)) (q (w 0x2ccc63e88229dab 0x11dc6d3881a9e7f 0x5c35c84b516b2 0x3cfc2b8856f1046) (w 0x321279fcd731666 0x1f9c00789ad0666 0x2fec6878ce70bca 0x344c29f83fb1cc2)))) (q (q (q (w 0x20bc6d48fb9965a 0x23ec79f86ad0dc6 0x35cc1d783450aee 0x8bc78080709e7f) (w 0x17140fc81f50026 0x10344058b47102a 0x8bc030801a80e3 0x1d2c37e83ef0466)) (q (w 0x3e41c887710efa 0x198c12f807101e6 0x146c28c86010076 0xd6c19f84ef0d9a) (w 0xa4459883bd1c5a 0x12ec25586ad1036 0x389c2528b3318fa 0x167400b86b90b02))) (q (q (w 0x6e79f8d73068a 0x7d433181c51c11 0x8d43bb87d50722 0x2c743c78217045e) (w 0x2ca4259833f1696 0x2cc41de835b0d5a 0x15bc40d8b7d0522 0x23ec35c801b0ae2)) (q (w 0x35cc1a2859d0aee 0x13c402d86f88037 0x1e8428c8449002a 0x2d642b6840f1c7e) (w 0x16e040800e8077 0x8641188be50721 0x1f5c3dd87771e6a 0x146c45b863f0f9a)))))) (q (q (q (q (q (w 0xee423084ef04be 0x369c23b896d0076 0x5c35c84b51c76 0x3ee4411403b8522) (w 0x397a10bc6ad00e3 0x5bc10b423387f6 0xebc32b86ad0076 0x35cc00d881b1666)) (q (w 0x5b440083450b3a 0x280201dcd730036 0x16642f086e10376 0x103428b8413105a) (w 0x11d45088445103e 0x34946d386070c62 0x15c42ce881b105e 0x1ab400b86b90ade))) (q (q (w 0x6c01d857d0dc6 0x15dc47d8d73068a 0x1ab41d780708077 0x15dc47d86e30076) (w 0x6c6b9816f068a 0x35cc00d816d1002 0xee19183a08037 0x1a3c2778c8f1bcd)) (q (w 0x1c653e88b70392 0x85e37385530035 0xd163568f1b0d95 0x3f621c8c1771b8d) (w 0x195c2538071068a 0x21321f7c5811c4e 0x169c42a44619822 0x1464273868f11e6)))) (q (q (q (w 0x116c22c83dd081a 0x118429f80930bea 0xfbc1a288d50c02 0xfbe2c084a50036) (w 0xfba303c32f1259 0x1b8c1a243ef8dc6 0x12bc25380708ee3 0x24bc7ec84131602)) (q (w 0x1c63b88657002e 0x12be40e832f1b11 0x6c00b892f08c2 0x1c4371834502ce) (w 0x1e8c6e4407187de 0x22dc76a84ef0e82 0x1c60388ba0868b 0x434411853f1a99))) (q (q (w 0x181a1f7c81f0652 0x2f02230c85911d2 0x85c410477d80e2 0x1eee0cf89d28f47) (w 0x66405287050182 0x247c007882b0fce 0x24c73085a101ba 0x20bc25d8b2d1046)) (q (w 0xb0c3f588c306c6 0x160425280710036 0x16863d1877d1d0a 0x21340468dc70c0d) (w 0x5121d2c3a50fe2 0x39841978af70216 0x222442c88e90a7e 0xe92085c1251e76))))) (q (q (q (q (w 0x24bc41784bb165a 0x6c00b877d0b42 0xe962c084a500e2 0xf741558f310b55) (w 0x76c3dc850912d6 0x21e40078af10b2a 0x1fbc0a280ff01ba 0x24c73084bb1306)) (q (w 0x21bc488885d10f6 0x3fe0f5891510ee 0x14fc04989610289 0x13bc28d80ef1046) (w 0x20b22d0c1eb16b2 0x20ac16f895517e2 0xef41ee865f125e 0x14fc57883830a12))) (q (q (w 0x208c4b087b90222 0x38c06e800f103e 0x7ac41784ab0b42 0x33c22d0ce270b02) (w 0x168407f4607821a 0x1ae42c083a50efa 0x1c410b801b002e 0xe96207895a81ff)) (q (w 0x168646186ad12d9 0x30423e801d0145 0xa7c0ec808d0172 0x1f9c416821f014e) (w 0x168440e832f125a 0x12d40b38b010826 0x5bc00d8071105e 0x24ba00ec0ff0f46)))) (q (q (q (w 0x12d43d1801d0b42 0x3fc0388017105e 0x1df64af801a803b 0x181e40f86070fcd) (w 0x1df600d877d02de 0x25840ed81111215 0x38c06e800f103e 0x7ac00e88210efa)) (q (w 0x7607f82170036 0x139c28683fd11b5 0x24c0a080ef0a36 0x1df600d88230a7e) (w 0x269c12c857f1479 0xc46ea83b30e0a 0x3c41582c31186 0x1df407180dd125e))) (q (q (w 0x5c742882f1042 0x3fc0b38071042e 0x59c00e83ef003a 0x34f400ec01b01fe) (w 0x3fe63e882f00e3 0x1c441784b50b41 0x27b210bc0ff0f46 0x20b4046832f0bce)) (q (w 0x104c2d0c7e7103a 0x20bc25a8b010efb 0x1e8c0b78217125e 0x6c00b80ff00e2) (w 0x3ad441040ff803a 0x1c45e08167103e 0x374577421781fe 0x1f9c303891b01c6))))))) (q (q (q (q (q (q (w 0x181e0f5881f12c2 0x1c45e0821702de 0x1c600e801b01fe 0x14fc04985f308b5) (w 0x129441180ff87f6 0x23aa10bc01b0b02 0x344c0498e6111b2 0x1fae19888230a7e)) (q (w 0x3e54262c4c508d5 0xfec29f80ff09a2 0x5bc46cc8230fce 0x6c10b87eb1042) (w 0x21ea00ec071003a 0x3edc589407198fa 0x3c9a3f5c6e3042f 0xd437f48f381f6))) (q (q (w 0x1ae4600855291f7 0xd6c6d083ba8aa7 0x1e8c48dc6e31646 0xe1c1c28f0a92ab) (w 0x243c28b88d30612 0xf843478595088a 0x15c47298b591db2 0x1ae441582c30ade)) (q (w 0x7400d81eb002e 0x243e4aa8eef0f46 0x18c47eb8de91fb5 0xd6c1dd83830dbe) (w 0x1b8c3568cdd1646 0x1d7c12d8c5a92b7 0x1e8a4afcde914da 0x67a487c90f12b6)))) (q (q (q (w 0xa3403783070e26 0x111433487c90a2e 0x11dc6ff80130d22 0x2d6476b8ed907c2) (w 0x15c400b86b917ee 0x20bc6d484b50ade 0x1e8c487812503d6 0x20ac356801b003a)) (q (w 0x1ae46008fa0921f 0x9e4343495b8cae 0x274e69e890e92c3 0xfd22a9c55310f5) (w 0x27b62248445002a 0x145c2098e090611 0x1dfc3e68d0113da 0x15bc2b88e570ebe))) (q (q (w 0x179c2ee4a01896a 0x21e453ec1bb0b32 0x103428b84130612 0x2804239863b088a) (w 0x5c35c8553096a 0x29f44584aef8b3a 0x103428b84130612 0x15c45ac8473088a)) (q (w 0x1d2a53ec2c30ade 0x18fc46987cd070a 0xa0414685170826 0x11cc3308669088a) (w 0xb0c2b88a0108ee 0x1ae4777859d14fa 0xb0c4e98aef002e 0x274e00d801d121e))))) (q (q (q (q (w 0x3c21988db0155 0x266c5218ab7080e 0x39427286ad125a 0x7ac390884b0352) (w 0x22c4649899a8157 0x11840d4832f1486 0x1ab400b885911d2 0x11cc3be84448867)) (q (w 0x36a400b86b916b2 0x18ec0558d3d0866 0x144c21e890f13a6 0x6c00e85710ade) (w 0x1d341c844338d5a 0x12dc42c84610ffa 0x34f421984a5096a 0x5c487859d13a6))) (q (q (w 0x1b8c5f343918036 0x18c450e8fcc8867 0x21741d58a111b0a 0x7ac3568fb10c76) (w 0x37a445844618036 0x28446c2863103ba 0x1d3643588ad0756 0x19843becf7b103d)) (q (w 0x2d6425a86ad0c0a 0x15bc2b880170d72 0x26b2487c391003a 0xeac0bb8d8503ba) (w 0x36a448788670ff2 0x118400d8ba10e9a 0x395a3a6c6ad0722 0x31ea3fcc9ed0efe)))) (q (q (q (w 0x1ee457385bb1432 0xd241d581a50c4a 0x181a1a4c6ad10d6 0xd2435688e31b52) (w 0x6c1c8874d1a7a 0x104c781895e8693 0x3374416882b0723 0x15bc2b886570dc6)) (q (w 0x1ab400e83490afa 0x1bfc47987aa8e9b 0x11141f483e11cae 0x21e23d5c4131e52) (w 0x2c843af48e38c76 0x73c37087410c62 0xc2418382570706 0xc22487c517082a))) (q (q (w 0x1d0c479838f11f6 0x11241f483e11cae 0x154c3d5890f088a 0x1ab42b7857103d6) (w 0x23cc0cf88d291f7 0xfa41f08e570f1e 0x20bc3d5890f088a 0x6c0f588fb1ca6)) (q (w 0xd242be856f0ae2 0x1d3416186ad003a 0x290c471474d9056 0x212c07287ab125a) (w 0x15f40f5872110ee 0xd243a6863b0d5a 0x3f5a390c01b003a 0x195c3718cdd0722)))))) (q (q (q (q (q (w 0x4c2d543918d5a 0x1bfc34883e90896 0x1d0c1c78415121e 0x1f2401a8a068b57) (w 0x11241f4806f11e6 0x16ae38885ab088a 0x1f3c72b86051551 0xe4441787ab0b56)) (q (w 0x15bc2b8812503d6 0x6c00e86ad0afa 0x1c843a6834902de 0x13c47df43919056) (w 0x16ae037870f0dfa 0x280423a8669016a 0x112400a895b0aa6 0x1ae42098f29088a))) (q (q (w 0x49400d81eb002e 0x167400e83490afa 0x306a302c2c30722 0x16d2388c40d0a2e) (w 0x1c4422283dd1946 0x16642f381fd0aa6 0x15f400d860511c6 0xb0c1c8801d0692)) (q (w 0x1bc6b38d5483fb 0x3ca42228449002a 0x3f4a2a9c2c30826 0x20ba302c6ad0dc6) (w 0x11141ee85b51946 0x20b42cc85e70e22 0x7f40b785530c0a 0x49400d81eb0586)))) (q (q (q (w 0x167400e83490afa 0x542d541fd8722 0x104c79484450892 0x2ac0b785a10aa7) (w 0x144c1c881fd0c76 0x10f4092801b03d6 0x2ae00e83490afa 0x302a0fec6970bc1)) (q (w 0x1dcc4d68b9d021a 0x1ae448a84610866 0xd240b3801b03d6 0x37c21c8c6ad0156) (w 0x29b472b86350e86 0x112443383e11bd2 0x16fc20989ad088a 0x207c1d58f908867))) (q (q (w 0x2e844178433105a 0x1ab42be816703d6 0x6c1c8816f0c0e 0x2ae0558349003a) (w 0x1f5c37e8749071d 0x16540df85450f9a 0x2fdc2d381990d1e 0x20ac5ac847308ee)) (q (w 0x20bc5ac84770cc2 0x7ac00b86b91236 0x742b785710036 0x36a446c41bf8f46) (w 0x6c0df8d3d105e 0x6fe3d186ad0156 0xd263c787911ad9 0x255441784b3016e))))) (q (q (q (q (w 0x742b78571037e 0x3afc33441bf8f46 0xe3e1da8387070a 0x3f412c8dd50e09) (w 0x269c1838b39147a 0x20bc161882b071e 0x15f40b7877111b2 0x15bc2b8801b037e)) (q (w 0x763d180ab003a 0x12ba07ec32f1039 0x42c6d4892f165a 0x6c00b891b1046) (w 0x743d186ad0156 0x24bc25788228217 0x5c00e810b02ce 0x51200ec0ab0036))) (q (q (w 0x1ee45738a191456 0x217404983ab021a 0x245431d886f1222 0x208a085c6ad03d6) (w 0x1f8411241bf8156 0x11ac27a855902a6 0x31042fa87191746 0xfba12cc6ad0dc6)) (q (w 0x9644178da9165a 0x7408586ad037e 0x7600b801b0156 0x399a055c41317e5) (w 0x20bc7cf88091b42 0x2b02085c6b91802 0x23c40be80911b8e 0x744658800837f)))) (q (q (q (w 0x20b43008f8884b3 0x2d621c7c6e711aa 0x10641c8c66108ee 0x1ae41c788790b8a) (w 0xcfc46143ef802e 0xfbc58e8777071a 0xe4c28f851b09de 0xc2412b810b05be)) (q (w 0x200473382c301f2 0xe3c5f943ef803a 0x15f441086e7105a 0x200407c830907de) (w 0xb0c1c9810b04b2 0x1f9a085c01d05be 0xe7c37383d7056a 0x59c0b58b251042))) (q (q (w 0x6c08588011196 0x74400410b803a 0xe3e07c8cc884b3 0xc72085c10b04b2) (w 0xfbe0dd85c318b2 0x10ce2f983fb08a9 0x19641df82e117b9 0x26bc4cc42e18cba)) (q (w 0x1186168832106fa 0x1fb2257c7eb105d 0x6fe42f885d037e 0xf0641083250781) (w 0x31f425d81bf0136 0x6c2c084a5095e 0x368462741bf8216 0x9643718b2306b6)))))))) (q (q (q (q (q (q (w 0x38b2257c1bf105e 0x207a2a2c51909de 0xb8434a45a18216 0x1f9a170c5951492) (w 0xb8441584330122 0x38b42a883ef1046 0x1ae420685150756 0x36a4252801b002e)) (q (w 0x151407784ab0d5a 0x4a42d084ab1c4e 0x42c12c8581068a 0x1ae400b801b03d6) (w 0x20b440e81bf095e 0x1cc20dfc01d0726 0x145c65980130f7e 0xe42170c129025e))) (q (q (w 0xb821a2c56f0ae2 0x2c741a242e18e92 0x2e82170c2e10ade 0x207a1a2c82f0216) (w 0xb8431886ad1422 0x42c12c81bf068a 0x1ae400b801b03d6 0x741c9882d103a)) (q (w 0x1684190878c803b 0x6c00e812901de 0x17cc4c5401d84b2 0x4c00a85ac8217) (w 0x59c1e0801a837f 0x168412c801d02da 0x3c8c0ff831c8037 0x3814366401d8d3e)))) (q (q (q (w 0x21da0ffc18b0d2e 0x3eec4b7883712e6 0x201212ccf7d1f0e 0x200c170c81312e6) (w 0x212a12ccf7d04b2 0x214a1a2c87712e6 0x20fc43288a31a96 0x2154737884c8723)) (q (w 0xf06419884910ae 0x1bbc40189731025 0x12be4b9888487df 0x20d228ac6ef1072) (w 0x219a2a2c8430156 0x15144b988ab1f56 0xf0428a8f8d07de 0xf0600d83910dde))) (q (q (w 0x201c40a8e6f1025 0xf0228ac80b1006 0x37bc1a143c19822 0xd0e1e0801b1efa) (w 0x20d443389731091 0x5ec6e545a18dde 0x3e47e345a78dde 0xfbc40245ab8dde)) (q (w 0xe442d085a70b56 0x192434243918036 0xd6c4e084d90dde 0x59c2d38339162e) (w 0x3b3c3778dcb1fa2 0xf041a183af0722 0x17ec60883908687 0x20da1a1cd3d0686))))) (q (q (q (q (w 0xf744e443918c96 0xfbe20989c88783 0x24e22d0c01b1051 0xdec34b86990d5e) (w 0xdee30b8d3b1396 0x96600d82591012 0x169e7de8adf0e01 0xd121b9c6ef06e6)) (q (w 0x1ac42d345ab8dde 0x1bbc2d583730d96 0x16847c682591036 0x1b460a8f8086e7) (w 0xdec437884b0826 0x3e3412c881b06e6 0x234212cc5a10dde 0x3514288861d0b66))) (q (q (w 0x1bbc19180e50a7a 0x187c41045a785a2 0xd0c12c86ef133e 0x104c1e045ab8b42) (w 0x1a64437880905de 0x34ec4e5839106f2 0x9642d385ab0c2e 0x9662d086ef0686)) (q (w 0x96443c837b06e5 0xde45cb42ef8b42 0x21e436782a505de 0x1684377834304b2) (w 0xebc377809884b3 0x168449485a104b2 0x16843778def1822 0x1ae45f987648133)))) (q (q (q (w 0x343440186f304b3 0x210c41c88370826 0x23041a242ef8b42 0xbbc2d080990036) (w 0x74668c81d08687 0x24a43f0862306fd 0x2ecc7b243459a82 0x74443783451012)) (q (w 0x16841a1882d0036 0x74600d8fb305de 0x240c6bf42ef91fa 0x37a442e83438c62) (w 0x5fc2c643739cde 0x2ecc166885c86f7 0xdcc43b83451012 0xbbc41b887910de))) (q (q (w 0x6c7d981d10b42 0x151452a880283a3 0x1ab43f08e5d1afe 0x20e44208de90c62) (w 0x161a166c5a10132 0xb86170853d1a3a 0x3e2a177c4af1099 0x1c243c283f50326)) (q (w 0x7e40fd81c70032 0x2e3c23789410522 0x2ecc0368ddd07de 0x6c00b86b90826) (w 0x26416682e105de 0x20d20e3c1d10b42 0x2cbc6bf880317e6 0x104c6f486311206)))))) (q (q (q (q (q (w 0x3f2a166c8391082 0xb8640985150686 0x208c177cbb31e0d 0x71c1668b2f05c2) (w 0x71e2d080990036 0xb361d783451005 0x24a42c8835b130d 0x962170c2910d5a)) (q (w 0xd1440b42598826 0x2b941dc4343875e 0x24a4300835b0cc6 0xb341a182911a82) (w 0xb341778258859b 0x2640e388230036 0x339a0e3c1d10b42 0x1b940e341d181c6))) (q (q (w 0x3e4a0e3c82d0b42 0x3caa12cc6e5165e 0x342c40942cd8d22 0x2cbc42542ef90ee) (w 0xbbc4b988e71012 0xbbe00d8fb30a76 0x22b440b897311d1 0x14ec3f182e1002e)) (q (w 0x71c40d85a105de 0x1b942d042ef8132 0x18040ca42ef85de 0x20bc00d8d411182) (w 0x2642d082ef1036 0x6544608876832b 0x3ecc04c85a10036 0x10c22841958036)))) (q (q (q (w 0xfdc00782ef88b6 0x384c06f80e7099a 0x22b44b984c110b2 0x14ec170853b0fc6) (w 0x71c2fc81950dca 0x2662d0881b0132 0x11aa0cac3451011 0x14ec1fd8f951f3a)) (q (w 0x32ec34c86c70c46 0x2660e385a10132 0x2620e3c11d0639 0x26641685a10dca) (w 0x202c6f4863116c1 0x204c404801b1efa 0x6046e542e19f1a 0x3e3440482e10687))) (q (q (w 0xb862d0801b1efa 0xd162d08d0d1041 0x20241b9c6f30e45 0x2642d082e1068a) (w 0xd1678d88f085c3 0xd161a28bf5103d 0x2641a281c31039 0x208400d8f7d0b42)) (q (w 0x4941b985a08387 0x70e0e182e10132 0x24a41ad88c31ec9 0x2082170c01b10ea) (w 0x2d1454141c38386 0xebc7c68258868b 0x2b4212cc5a10386 0xebc16f86ef1f9e))))) (q (q (q (q (w 0xdcc608880486e7 0x3f243188fca86e7 0x1ab4372862b131e 0x168412c83731026) (w 0x3e6c0a142598386 0x133c235437394c2 0x3f3c1a743918986 0x70c2d086ef075e)) (q (w 0xd3e0318be28387 0x147a1e0ce1d0fcd 0x37d2257c0f70836 0x377475d44c189e2) (w 0x7bc6fd44cd8826 0x1be42788e850596 0x11b400c83f10ef6 0x18ac5ee8bf10826))) (q (q (w 0x3504372860117e6 0x3ca42ca801b002e 0x1684356882f1be6 0x3c1a0e1c1c304b2) (w 0x70e41581c30036 0x34ec49e8d2b11ed 0x185c2f8859d0d72 0x34ac58a41ef8cae)) (q (w 0x17c40f78875127a 0x24f20f7c6e30c2e 0x272a12cc6e319ca 0x19fc73443f19896) (w 0x24f412c89250c8e 0x185c37181ef075e 0x1e720f7c2df0be2 0x6560ca82599a32)))) (q (w 0x6c7d981ef0b42 0x145678d892883df 0x188c49486e506fd 0x201a1bfcd410c4a) (w 0x189428a8f4712d6 0x16841d78d4106fe 0x7be04c81c303de 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,220453289377796),(11,712789),(13,139102515896407),(14,8375677594009993519254),(29,824258247879999636),(40,508963388110798895),(42,508946894765039623),(43,391835709717291015),(45,689131017068421254),(56,72542633163502900751106080),(66,8412530502476195242009),(71,1040432131384615062),(76,1139537163857494103),(77,10805051408),(85,9445196884334564794393),(86,113810192146567),(91,508942495712141344),(98,77380144857964063808282807),(99,1031427681043259561),(106,100067639189659),(107,117661972979867),(108,959366236768223379),(126,101716168220724),(127,8449568166842304110745),(133,8449626716386238996644),(173,824246703075016846),(176,65893467769502801541128334),(202,42540427909027469967688746859877629976),(207,1819489987813892140),(223,59380405968901),(224,55617340025839021009141783),(225,9335088454569948930135),(227,855784546461073543),(230,17531416839961858464342022),(232,4706086068968265545804269367795861),(244,1035927981732978822),(246,869295345343078550),(247,76473044552222553011560472),(254,1130534363857469606),(255,1139540463331876917),(256,959372835650085017),(258,833265998501306502),(259,8523413684433733386406),(267,2097405),(269,37936372719621),(270,68726724984883),(281,1031441426146336916),(288,98967322140813),(297,968389381893333000),(300,633901773527655908451336659031),(302,30239925592079),(306,105015844151468),(307,4868293345967529398097962876371080),(312,7600779218981177393286),(314,131957436235919),(318,132506655170726),(321,980482665629869768148489871384),(323,1153027619627016352),(325,292766964148076561),(333,117110136283270),(337,106115355779217),(339,1085469776657350801),(350,436900846203306001),(351,12953329760),(358,56629077106735),(359,10847144917140509089798),(365,1139534964633067667),(368,9335011873576618295349),(375,8560262142083443753095),(382,1085493417432424617),(383,8560329705973257527431),(384,824253301151441046),(417,9445818456958840676545),(418,3800421132488084480022),(419,15100510262),(420,2292135137996567806704209902288928),(423,454903699236659205),(426,138004615659709),(427,124258908332187),(428,959382182841196677),(437,563009333827764284),(441,65289853400915678338400390),(445,140752589553809),(447,9335083949321054847129),(453,174826644299830),(455,436896996973273113),(456,132505782591689),(457,1139537711398584407),(464,828762948898046100),(465,83567782993952),(466,279804977723820950675779665924),(467,1040432681274720431),(480,79169736679449),(492,77378373754333265394868369),(495,83023128215684),(503,3800421132488487018521),(504,77380587593330983593222313),(526,17181425843),(527,436892599463755784),(537,69218862422772157221511304),(543,7121289988698641997972),(544,140749837885593),(550,954878033323925636),(551,7859258841836291530886),(559,1153060609002537133),(560,1139514621855965353),(561,224306412503116),(577,138554573168781),(582,62129655373872),(586,123705863905296),(587,108312969494662),(599,463922444504342535),(607,140753663090860),(608,51682885181459),(610,981899631423725713),(612,123709689569425),(614,2089330851720652032669765043535876),(618,16980385975),(623,1085491219684073617),(625,1080987069898621072),(626,1031423831812808851),(628,75564874335436931207626906),(679,436889300391763993),(681,255041945181172799619350069264),(682,619038331847659695132846284983),(692,432395047888601164),(698,192420910907470),(715,213861857525859),(719,842273747176308886),(720,139103255044183),(721,454917993894920229),(777,126449676263495),(791,9298244508218461790415),(802,8892375605650314879142),(809,140751381471407),(818,4169450593401734242312),(827,562985691710447648),(830,77380144857964065217847501),(853,110620881945344068062658601),(859,1017933926738911410),(861,140754267545772),(862,27381424189),(872,1157556511042060466),(892,213856219611140),(893,15973703870),(894,216055242866692),(895,218254266122244),(897,213858904293420),(898,222652312633348),(899,3318039),(900,224851335888900),(901,59380406575172),(902,21761550277852453192908804),(905,3318025),(906,3350793),(907,495452588557656105),(910,1085471975949099180),(911,436889300727177233),(914,12953026612),(916,3350811),(920,88859848212345678522023959),(921,105015239254048),(923,3219749),(924,3252517),(926,67623992074276),(927,3186983),(929,3252519),(930,106115691372716),(931,2662693),(932,3350823),(933,216057927548972),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(942,3350833),(943,216060075294796),(944,558499136392511564),(945,65289115526649130328965268),(948,1040457421158686884),(949,141302344679536),(950,3350845),(951,3187007),(956,106115154387079),(958,16778125366),(959,3252549),(960,16980123831),(961,3318085),(963,7121204408760111628423),(964,3252551),(965,140752589619233),(967,222657145061452),(968,1819489987679658030),(969,217709342736460),(970,100615448477828),(971,16980435169),(972,79169199546393),(975,35737685041184),(980,3318109),(982,55617081744409742328144007),(986,3318111),(987,8523251547150365327510),(989,14905766384429181534240),(990,3285359),(993,59380406329385),(995,3285357),(1000,138542827675701),(1001,2213848004917117108228),(1004,2213848004917117394950),(1005,4624924240484863793642370216673428),(1006,8892362091551219982469),(1007,55530236583941),(1012,756683907134595081),(1013,2072817),(1020,2028481149447986733830678185058374),(1023,8301904131263621701780),(1115,463922444504809545),(1116,463924093772251215),(1117,855785096552554646),(1118,27203967257159742351622150),(1119,12953575596),(1121,4026982453),(1122,463909248217432086),(1123,463922444504735766),(1124,1071984270166614182),(1125,47832447057945),(1126,17181819091),(1127,51682885394454),(1129,34088551882774),(1131,118761685926041),(1133,10268893316),(1134,1013428127551529110),(1135,7969952822025367494789),(1136,119859049816219),(1138,15100993660),(1141,7969862735735947444360),(1142,60480052568134),(1143,534845713204365852970920181800),(1145,1787976884513071108),(1146,79171347030041),(1148,427891448395448396),(1150,16980123829),(1151,123709555220640),(1152,15101264065),(1153,139103321890989),(1154,1564844),(1155,3732359554131351948591392383705097),(1156,977365238222078024),(1157,101167352037526),(1158,101167352135830),(1161,8707894651363880632489),(1163,833201119059836952),(1164,8560329705974398525606),(1166,1040449724912705683),(1167,3691421732),(1168,972894631594926281),(1169,7305658334849832984711),(1170,140754468831420),(1171,118210990121095),(1173,7969822186296669438016),(1174,9334881263145949929620),(1175,84122639433780),(1176,106115355779241),(1177,106115288473640),(1178,30240126607365),(1179,972894631259349140),(1181,105007722922016),(1183,139104999669869),(1185,3320765255823988736044),(1186,132507191689388),(1187,139104395731133),(1188,959370087072440467),(1189,968384434159108228),(1190,9445872477612232966292),(1191,1153027619828400281),(1192,118211795656857),(1193,1085493418036633764),(1195,10773348929249242054660),(1196,5192891139275221143035983352750153),(1198,42336097189956),(1199,277329702366427932968436203593),(1200,9445818463007429754929),(1201,8560262140434176327816),(1202,105015844151461),(1203,1153060609002676412),(1204,100617327526020),(1205,12819292332),(1206,76473781971612892796526625),(1208,56631627382820),(1210,950360688727212182),(1211,139102919516314),(1212,1080973868241920017),(1213,5704810547),(1214,1153045214162190489),(1215,1130509071935774868),(1216,8302007711856162185364),(1217,100615582834820),(1218,7969898747490334834833),(1220,508942496047505425),(1221,8560320698775009566884),(1222,201766424133708),(1223,17181941998),(1224,900803498021822473),(1225,3320765255821304053764),(1226,2140029502323630850052),(1227,76171182117838041390874820),(1228,139100905971886),(1230,9335097462319832473769),(1232,4612194984565687156772),(1233,9335097462319832735945),(1234,9335097462319832735908),(1235,34088551882790),(1236,1126024165750956215),(1237,454892702644117542),(1238,9224453027221464154265),(1240,1139534965237235890),(1241,454910296507981865),(1242,8412616123095850721344),(1243,633898146676441616215547707565),(1244,9445818464106941382829),(1245,16845750444),(1246,562985691106377760),(1247,563017031214440493),(1249,1126004368031449136),(1250,8855464086055177527368),(1251,3579060193706555678737),(1252,328801260268757017),(1254,4095636594410358423596),(1255,10133700633),(1256,8412616117598292582454),(1258,109953914445833),(1259,508963389318750249),(1260,828762948696899734),(1261,846777897297813668),(1262,8560329705972452130985),(1263,508960089106333704),(1264,4169401049959085973529),(1265,508960089106333764),(1266,495452588020785190),(1267,9298285040065083605182),(1268,106115557138606),(1269,454910296977907782),(1270,97926681115946059326627910),(1271,8560320698774472466596),(1272,1139534414205222966),(1273,46733808017444),(1274,828761849185280148),(1275,900799097895395409),(1276,139104194666686),(1277,105559626096665),(1278,247715573369208839),(1279,70126147164364328548991125),(1281,30240126844950),(1282,75318694191126),(1284,391851654179504150),(1285,8560320698775009263749),(1286,47833453846550),(1287,106115154485398),(1288,16779165879),(1289,3726571094801937383449),(1290,118761685925911),(1291,6789226060324524228661),(1292,1126024165952250003),(1293,1949883),(1295,118211795673241),(1296,563017031214342189),(1297,113260906021007),(1298,1139543212245459140),(1299,292766963879641105),(1300,140752589553697),(1302,9445818464106941358256),(1303,328789163828887577),(1304,60480052420678),(1305,495452589698629654),(1306,9445602261634590703761),(1307,119860794851527),(1308,508946894765105169),(1309,8892267488468502978696),(1310,62127776063527),(1311,5192891141994123632034088530215056),(1312,120411020517574),(1313,16779108527),(1314,140754267152567),(1315,968379483134885942),(1316,60480052568102),(1317,8412562077158187901096),(1318,7342632904285098229892),(1319,56630419439654),(1320,8781695141208258961583),(1321,1085473625417883808),(1323,9445818439364976771232),(1324,15033409621),(1325,563017031214735420),(1326,1071983720075149383),(1327,1040455769877504071),(1328,7969822190145161576581),(1329,508946894630887441),(1330,77379738826905519119466656),(1331,1153027619828441233),(1332,77380144655277889710121120),(1333,8523251547150365376687),(1334,463926292795432998),(1335,131398552535110),(1336,65288783381669163501142148),(1337,7933045790087140098086),(1338,869295895434641574),(1339,123709488275606),(1340,846777897163235461),(1341,137454054547639),(1343,105014636109975),(1344,9445872513900143747260),(1345,463918595878494230),(1346,1044962122310688903),(1347,7969952822025031950489),(1348,636364051456599911014700556424),(1349,508963389318815791),(1350,1022418282630906004),(1351,968391031027835033),(1352,130303671771268),(1353,360328106927792145),(1354,1085473625753428145),(1355,508966136420106257),(1356,8523224525002509566087),(1357,9445818439364641202336),(1358,495452589698654246),(1359,8449437547608159715461),(1360,1076461478293684399),(1361,9445872480361213518005),(1362,828762948898250902),(1363,16778772591),(1365,1017928977191755954),(1366,279805279438555332391464910852),(1367,56631627399206),(1368,12282405017),(1369,1040445326866563217),(1370,463922444773285961),(1371,16778911919),(1372,9445746381770670342316),(1373,116558434312327),(1374,8855337958878606925848),(1375,1153059506068365489),(1376,139101174472878),(1377,117108257235078),(1378,132506655170758),(1379,7969952822021810364549),(1380,869295895434543257),(1381,140753663148204),(1382,30226466255621554296102916),(1383,118761685852295),(1385,140753663484076),(1386,77380144655275690485457056),(1387,1130533264211607716),(1388,1035888394213187625),(1389,17181294764),(1390,9298185943824139460677),(1391,132504104681649),(1392,4612194980715517452305),(1393,132506655137975),(1394,17180778559),(1396,1031444175731146949),(1397,959367338091946117),(1398,98964435640381),(1401,1153054010859258063),(1402,117112149426308),(1404,1085494519158726825),(1405,15101075640),(1406,4612194980714980483113),(1407,10805780576),(1408,64380760554111020678324294),(1409,6493974569610130817105),(1410,7047444454062500708488),(1411,846777897163571333),(1412,14315051745353585434628),(1413,3136320334185749331972),(1414,508960089106317320),(1415,46733808074805),(1416,31131979875570177766735876),(1420,4575067281746565644332),(1421,1787959290313760772),(1422,1837530776884428881),(1423,283757015711555592),(1424,508967237811044429),(1427,3173083187703512612868),(1428,9335178504565552709680),(1429,283758665985802284),(1430,10805780496),(1432,508942496047636512),(1434,37480722248671019093557292),(1435,30238717452307),(1437,34088551653395),(1438,118210453495989),(1439,594283460661062566146622013586),(1440,563012083210756144),(1441,869298094457921700),(1444,1153060604975890604),(1446,118207634522244),(1447,14429642884),(1448,959377232287178900),(1449,2072769),(1450,972895731106070660),(1451,328798508603850769),(1452,558495837454975052),(1453,140753663287489),(1454,968391031967522999),(1455,463924642386993193),(1456,17181819073),(1457,972895731106570441),(1458,17181843628),(1459,118210855485512),(1460,3726625152843020312601),(1461,391843407506776071),(1462,16980123838),(1463,130299712094288),(1464,118211795386437),(1465,132504104657077),(1466,139103724904655),(1467,8560113501852780404871),(1468,2072640),(1469,140754468774081),(1471,40134926139417),(1472,968391031362158617),(1473,127008023158985),(1474,563012082607079492),(1475,1135007168165748790),(1476,16912228437),(1477,16913170529),(1478,58035376132517817715196052),(1479,360328107062009881),(1480,175375997321260),(1481,288265014660677676),(1482,288265014862004268),(1484,15973769406),(1485,33853465129440271045066768),(1487,16980517047),(1488,16980516918),(1490,40133852315655),(1491,436889300592959505),(1492,252556090025577527100190015492),(1493,90712461066248),(1494,1085473625686278304),(1495,167679415926828),(1496,574473699433001609407595872390),(1497,3800421132487614603289),(1498,981902929958609095),(1499,869298094457921684),(1500,53329065615377),(1501,118211795820694),(1502,68726255132717),(1503,16980517102),(1505,1044962114592628775),(1506,8781695141208057897161),(1507,22542136057861),(1508,16980517054),(1509,1139542110049312935),(1510,118211795796118),(1511,118209782145156),(1512,30239858483222),(1513,247725470584791078),(1514,132504104698001),(1515,16174817452),(1516,56631425687559),(1517,8818584116408255832198),(1518,59380540940324),(1519,9224453027221933916310),(1520,463924644199129120),(1524,1153027066045136950),(1525,463901000940683272),(1526,105007051849766),(1527,9445818460808339390640),(1528,59380540940356),(1529,9445196884334363467801),(1532,968378385771675814),(1533,1031441426750709913),(1534,118761551470739),(1535,77380587593330981445533873),(1536,141295566585920),(1537,103908211408928),(1538,55531914502212),(1539,140753663484094),(1540,9445868005349290639462),(1542,8523251547150365376647),(1543,118211795779732),(1544,16980517045),(1545,68916630936333405790732441),(1547,382838957232398341),(1548,1153052362061701318),(1550,118209849516210),(1551,563012082606932016),(1552,137452846637246),(1553,436900845800652817),(1554,1130504673687797908),(1555,118211593429015),(1556,8560329699925943435414),(1557,77379074744119415330734096),(1558,968391031363379333),(1559,562985690770808864),(1560,1040450275608436886),(1561,70126220951332925597876358),(1562,8560262142083443769477),(1563,7969952822025031950483),(1564,1153058959668330702),(1565,1153060608935772366),(1566,1040450275608019076),(1567,118209849516213),(1568,140754468872397),(1569,4612068867280560570412),(1570,436892599463739424),(1571,3800484178484821090336),(1572,563005485335814217),(1574,1067478469435760772),(1575,436884902144081945),(1576,463906499438460975),(1577,463901001544548359),(1578,2089231806845254059076751080964100),(1579,56631426162767),(1582,7674638256168252850309),(1583,288265014861987879),(1584,563017030878896181),(1585,1076486768202145926),(1586,1076488417469587590),(1587,33853944789819433645621292),(1588,905307647540011140),(1589,65289410679069454651039877),(1590,128108608659528),(1591,563012082606833724),(1592,4612194980716322824252),(1593,454910296508121096),(1594,123709488251033),(1595,972895731106373785),(1596,499934197147156524),(1598,508960090515644448),(1599,65288783476248604302254213),(1600,4612194980717127925777),(1601,7969822190145161461895),(1602,972878684850626695),(1603,508963389319012425),(1604,84122774061188),(1605,8855513613009849483408),(1606,19345137678337171393970198),(1608,463918595744276548),(1610,7969822190145161560199),(1611,1764728110280871985248071909056534),(1612,117112150016204),(1613,68915560935102388437680260),(1614,1139548160047677613),(1615,120410819035284),(1616,62266690256615718287179910),(1618,8892375604550803300525),(1619,824256599887757462),(1620,100615448576132),(1621,972895731307823254),(1622,69520245219352135872135336),(1623,131403518713964),(1624,37480832969667857997201445),(1625,1842020078028251140),(1626,232759931426677612220204130308),(1627,7121298999747664085137),(1628,8043636202331213807758),(1629,1031448024021876937),(1630,77380144848956865694474416),(1631,9445818456958974894240),(1632,391858252256043033),(1633,1126026915805282482),(1634,118761551708293),(1635,7268863942938726662278),(1636,53330676228118),(1637,64383048373767858728108166),(1638,549493036112338997),(1639,140753663148207),(1640,9445818456959042035872),(1641,1013427028241064089),(1642,1153054010859249865),(1643,16175079569),(1644,8892371099301371805897),(1645,1044962122311262409),(1646,140754267545831),(1647,88512363937800),(1648,14430150809),(1649,1085491219885859020),(1650,140753663287486),(1651,70126147096801536703266948),(1652,7969862735735947444372),(1653,16779059393),(1654,8449581680390569533588),(1655,139103590424749),(1657,1040450275608510671),(1658,436884902143926289),(1659,1153045214162190481),(1660,118761685926023),(1661,68723839262773),(1662,127008023134343),(1663,328780366661992465),(1665,118211795853513),(1666,968389382498336903),(1667,292766964148019217),(1668,138003206561927),(1671,1031441426146566297),(1672,123709488177287),(1673,1031441426146336915),(1674,77380144848956864352297136),(1675,7969714099905612644361),(1677,140751515803838),(1679,508967235931873297),(1680,1135039063399170237),(1681,120411020517511),(1682,508967236401635369),(1683,562985691106394148),(1684,9445818460806728720560),(1686,1049465172316979241),(1687,69521204589670402503540870),(1688,120411020517526),(1689,65289410679057909309161607),(1690,65289410679070554162667655),(1691,8560226109437797523465),(1692,100617260679318),(1694,16980517093),(1695,1648379043718479911),(1696,16980476129),(1697,6789226075724599992467),(1698,7859141737249454194841),(1699,255033179546521786635035754500),(1700,828762948898160788),(1701,55529028624425),(1703,508967237542346769),(1704,959382182505652377),(1705,62129655373895),(1706,88255274473445787856863236),(1707,1031424932129874068),(1708,140752589553857),(1709,1071961177201098902),(1710,7010586989211723513926),(1711,4612122903329531928601),(1712,423386197419933721),(1713,99516071190662),(1714,30225285519868054475153412),(1716,224307687710798),(1717,1085495069048881318),(1718,14905478154053365456928),(1719,88859848212345678522023942),(1720,1040457421293019305),(1722,34155954870293305093595161),(1723,1085491218207965360),(1724,1783487578738401321),(1725,119859586490514),(1726,123709689569481),(1728,423386197889835033),(1729,1153060609606541486),(1731,140754468774069),(1733,15089828479207433445385),(1734,3763527634444456624153),(1735,1013428126947401881),(1736,8449626711987856973988),(1737,1764713253186938012756388855562244),(1738,391858251249369095),(1739,16980435137),(1740,4575080794195117850661),(1741,950360688592978068),(1742,9335097462319832539309),(1743,1031442526463664276),(1744,17181941823),(1745,15089828488003660734473),(1746,37480869804609210461831241),(1747,508966136890007593),(1748,9335178463332792803345),(1749,17181425775),(1750,14315123807345938309124),(1751,138003139313814),(1752,1071974922103275670),(1753,436889300593090577),(1754,1085497268072390852),(1755,1126004368031449168),(1756,1031441426750709908),(1757,8560320698774741164228),(1758,855786745887121574),(1759,4543789653634645920312620712378516),(1760,34155954870289455863111705),(1761,138003005079700),(1762,140752589619353),(1766,436884902009765913),(1767,1837521980321603662),(1768,224306882322510),(1769,68726792036388),(1770,55528894382085),(1771,16980492513),(1772,463901001746030614),(1773,47833453633555),(1774,463918595274121235),(1775,594280436058770428981498159121),(1776,33539064520742),(1777,56628540219439),(1778,761192459464155268),(1779,495452590436966473),(1780,495452590638293065),(1781,47832447000584),(1782,139103389237426),(1783,1153054010859233481),(1785,508963389520404559),(1787,7933059319581075726472),(1788,30225396254376791772536836),(1789,432397797070323788),(1790,508962289807368260),(1791,508962288800735305),(1792,120410953269398),(1793,807160482324201356930176049158),(1795,47832447107091),(1796,1648378493358686247),(1797,8818399452329718177942),(1798,1152978134153748521),(1799,65289927187903518518485139),(1800,68009936535594184767340680),(1802,851279296895164548),(1803,8560320698774204096645),(1804,118761685573767),(1805,118761685328007),(1806,40136536694801),(1807,1040455223679312073),(1808,5354796317494725334120294602817540),(1809,4027015221),(1810,124808865546388),(1812,30829305680793252013326340),(1813,8707908163813707849901),(1815,463924642588205063),(1816,1071983720276615337),(1817,9298059812248247607377),(1818,1126020317459947667),(1819,8892402627796626940069),(1820,21762140573662811898560516),(1821,508967237542551600),(1822,7969822202790015082632),(1823,436896997912944708),(1824,60480052158502),(1825,495452587550908438),(1826,118761685704851),(1827,55528894382121),(1828,14161494171),(1829,7933050317332106633369),(1830,65289927286993155009855620),(1831,65289410719601851297374341),(1832,55531042127945),(1834,27203708975707367282163756),(1835,1783478785128718412),(1836,1031424932129742981),(1837,137454926880940),(1840,117111478493317),(1841,959382182505652357),(1842,1071983720074371111),(1843,391847256133115929),(1845,391853303446970393),(1846,30830929165428868883472390),(1847,3800484190580187258921),(1848,7932928714643804045465),(1849,463904850171043881),(1850,463901001410486280),(1851,216195324652494865),(1852,68009936535594184767242373),(1853,68723436609589),(1854,3210048751038498021398),(1855,391851654179504153),(1856,549493036447842323),(1857,68010120926460533521105029),(1858,51682885427219),(1859,222855504012178968679329153063),(1860,65289927187904618030112904),(1861,108312298430598),(1862,4169401049959085973511),(1863,391851654649405465),(1864,123709488275589),(1865,14905478154053499658272),(1866,855785096552554662),(1867,1044962122512392367),(1868,34156250045217882449068076),(1869,7932928701997742456968),(1870,968378385838825638),(1871,1842007985816510510),(1872,31131795439656287464644612),(1873,118761685827767),(1874,238717171281231877),(1875,436884902143983641),(1876,270245118056177705),(1877,7932955736791659626649),(1878,118761685827737),(1879,463904850170945558),(1880,328789163828871193),(1881,1035941177416278183),(1883,810731505945059460),(1884,4612194981816908029993),(1886,364833905914200072),(1888,1040455223410622617),(1889,1035941177416278159),(1890,14647043587536429703177),(1891,810742502202318997),(1892,68723436593188),(1893,454910296508039221),(1894,25993897608793307228454916),(1896,1130507972356915350),(1897,29140413915141),(1899,53331481927688),(1900,55531914502217),(1901,1787959290783539204),(1902,18610672678221916912980718385530798089),(1903,1013428127618637984),(1904,83569393803297),(1905,8389091381),(1906,40134926082070),(1907,360328106927792153),(1908,1013428676904353937),(1909,143617668984422448746939432964),(1910,508942496182009897),(1912,1837537375027994705),(1913,15053106176229332729888),(1914,68726724976693),(1915,855784546662424726),(1916,27203708975711765798461486),(1917,563012080190865453),(1918,508967236401504301),(1919,62129789599789),(1922,8892344059559316725920),(1923,16979329078),(1924,869295344537772182),(1925,30829748429675369062522886),(1926,9335079424828760301736),(1927,52232104517700),(1928,108308271325257),(1929,65287897906426778783719557),(1930,123709488275639),(1931,7600914334117495226512),(1932,508946893221715985),(1933,12684025909),(1934,91816603738182),(1935,82467667492916),(1936,1842034374364053553),(1937,1022421581367271574),(1938,508950742586228783),(1940,56630687752199),(1941,56631426015279),(1942,65289853400911829846261893),(1943,108311089848390),(1945,508950742452011053),(1946,1639378441399468076),(1947,35738087759922),(1948,47831507476487),(1950,3557064723),(1952,62128782958640),(1953,9335137994714801275044),(1954,52782934114380),(1955,16980385982),(1956,123616465476733266517180420),(1957,563012081197621296),(1958,132506252288153),(1959,972894630655074437),(1960,97867676172342),(1961,1035923583082487951),(1962,8560320698775210991749),(1963,17181941814),(1964,8818584124655801114821),(1965,14610258203375676317718),(1966,1040433780786299047),(1967,727939572700690847966047551493),(1968,35737685041193),(1969,1736791),(1971,932349587208978577),(1972,1031423831544316038),(1973,88859811120683203371794438),(1974,1040457422299799716),(1975,9335083949870810767524),(1976,68726725025851),(1977,9297974255951700525110),(1978,1044962122512515238),(1979,62127776047141),(1980,123616428434603792144596998),(1981,16778715247),(1983,51683154124822),(1985,7674566190327542120583),(1986,131406270963909),(1989,810716109090504756),(1991,55529364168745),(1994,120411020501188),(1995,7305658333200229924999),(1996,101167352037529),(2001,1085491219885859022),(2002,132506252427473),(2003,8523427210625778286761),(2004,3800452665382795665449),(2006,1126024166355148978),(2007,71335072983970160288530573),(2009,141304223498304),(2010,463922444504735795),(2016,138003206545604),(2018,2068941968090061800866585428148228),(2020,1153045213960839369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x145651983030b99 0x1eb21f8c6ef07e1 0x101c370800f04d2 0x1a6c35083ad0a1e) (w 0x39419782f5125a 0x204442984e50352 0x6c04c81c303de 0x6c7d9819484d3)) (q (w 0x2640e1826907e2 0x6541d7837e832b 0x2af20cac1c304d2 0x18c433084a506f6) (w 0x205c21e83ad0dbe 0x32ec34e810a865f 0x18041978b488217 0x20146a086e51206))) (q (q (w 0x20140d4810b1016 0x7bc13483f1032a 0x232a0cac1c30132 0x7be73388c30766) (w 0xb82134c461018d 0x6c7d983f104b2 0xfc412c42e18b42 0x2174055886e84b3)) (q (w 0x212c0d482690216 0x168400d8fb304b2 0x2640e1819505c2 0x42e0d4810a84b3) (w 0x3c1a134c2c51e6d 0x9640ca801b03de 0xf8c031844683df 0x15cc6fd87af0dfa)))) (q (q (q (w 0x28cc28f84ef0926 0x104c07c8f291982 0x6c78382599bba 0x232c372878a85c3) (w 0x168417088230a76 0x3e2c08589f0865f 0x6c35c82e1065e 0x2640e181ef0b42)) (q (w 0x266416801b832a 0x262085c3a50a3d 0x71a04cc5a10f2e 0xc8474a419583c6) (w 0x101c2dd41c383ba 0x5bc61141c78366 0xb860b787e683df 0x175c197c49d0ca9))) (q (q (w 0x1a64768852d04de 0x14921bdc6dd0dbe 0xe9634c837f8a6a 0x2a7a1f1c0891e59) (w 0x1b946c143f181ce 0x13cc297852488c3 0x15160b78a2689cb 0x7d22c8c4e70a59)) (q (w 0x6f477545a18026 0x16ae3008c608b4f 0x74628881d10a11 0x14622fdc1150639) (w 0x181662b848b0d1e 0x2ae2303c6030cc5 0x187656a8a57152a 0x209230fc6e51875))))) (q (q (q (q (w 0x209a315c0170132 0x162c31581571a62 0x55c4bb882682af 0x26443941578c56) (w 0x309c224463b90e2 0xb0c766464b825a 0x4bc172803300c6 0x5c41346598252)) (q (w 0x5c09088268cbb 0x1a56027831c8cff 0x1ac6427801710a1 0x1a0a363c3e517e1) (w 0x3d742f046cf893a 0x264441c46f38b32 0x1a742f047018fd2 0x10e238cc5250e23))) (q (q (w 0x10b42ec45218a42 0x106c73f47218c9a 0x1c443a441b8396 0x1ab4366407190de) (w 0x1d360448c888e47 0x1d343f8810500b5 0x16e0a48143192a 0x1d36562804f04f9)) (q (w 0x142a3b2c3691d51 0x53c1c047718d42 0x1dde2ae84628ee7 0x1e2e431801710c1) (w 0x18ec3c6c01710e5 0x1e7625c8dde8c77 0x1e8e3aa87cb0c29 0xbca3d5c4b31641)))) (q (q (q (w 0x1eb616f835b125e 0x289a3d7ce990cc1 0x16ac2de47b982d2 0xba4172818b0d1a) (w 0x26444745ab86ca 0x8b40fa47bf802e 0xee23e4c18f17ba 0x153428c47e186ca)) (q (w 0x11cc4ae47e389de 0x180c32f89ec8fd3 0x201614886068fdb 0x111241ac3dd0a21) (w 0x16ea41ccc570822 0x1b8c540483f8c46 0x12846d848418d5a 0x1732250c163093e))) (q (q (w 0x572421c1cb082e 0x9c62958271093e 0x10da424c4370a59 0x3b14097484d8932) (w 0x103c28f484f8252 0x73e01a81ce90a7 0x163a42ac6f70db5 0x48469c48578302)) (q (w 0x23463768d589183 0x3ab246ac4db1dbd 0x1ef43d948d98a6e 0x1ef630187c28f67) (w 0x28841b481970e79 0x238e14d850e8f87 0x23fa473c17b0159 0x1a2c28e48e9830e)))))) (q (q (q (q (q (w 0x1a8c2ab846a91e3 0x348247bc599085a 0xc7c5c685b90bc6 0x2a7c20381b3038e) (w 0x23ee2cc8d5705a2 0xd5617683550b75 0xd5e06c84f706ad 0xe0247fc6b31f59)) (q (w 0xe761a6821f073a 0x265a0abc6e502ad 0x12c53a49039b76 0x243e168831f141e) (w 0x311a488c0e505e5 0x133248ac5951e56 0x38ea266c06300b2 0xb47a7491b8522))) (q (q (w 0x2a426580ba9253 0x24e614881f4925b 0x156249ec2910fc1 0x1a3452d494182a2) (w 0x256e1618d2692ab 0x2faa4aec49d0a55 0x1b4325496f80da 0x8d411683be92e7)) (q (w 0x266e02c89fc930f 0x11524cfc4f7186d 0x39b203cc42b00f2 0xe145d749af891e) (w 0x95c59549c18532 0x274e64683069397 0x36924f8c46f07e9 0x8a417449fd8952)))) (q (q (q (w 0x1ba45f74a018456 0x28763108d14940f 0x1b6a513c4010a21 0x5642c74a2b947e) (w 0x28fe5a78c3c9467 0x3a252ace291bc1 0x14bc2c54a578012 0x1aae4c686aa94fb)) (q (w 0x163a4c6c2c90b4d 0xa4c73b4a819a36 0x2a7e1448668952b 0x17642ed804f0409) (w 0xa945608bfe840b 0x2aa630c8db4854b 0x2ae65208d23086d 0x1bfa560c1210a59))) (q (q (w 0x1ac2568c06300b2 0x10d2358c5370a7a 0x337256acac50e9a 0x23342924ae78dd6) (w 0x36d2577c49b0932 0x1dfc4f64af18c36 0x2c4e2ca8b8495ef 0xa9258acbd918a5)) (q (w 0x3bc50242a58de2 0x2c5e3738b7a940b 0xc4635083110a59 0x31a2590c2911d4d) (w 0x191c5df4b238112 0x2cbe03a8f82964b 0x1a1a33cc6790185 0x10c42944b338dd6))))) (q (q (q (q (w 0xb6408d83189673 0x1fc2128432968b 0x2b1e0718ac68867 0x295a5a3c22f0b59) (w 0x3a2c2ac4a57801a 0x8ac1de4b498a12 0x2dee0b58cfe9697 0x36da5bec6b31871)) (q (w 0x101c6074b8d873e 0x2e763758c06972f 0x34124a2c9451cb5 0x2b443c94ba3823e) (w 0xcc40bc8dbe975f 0x16642f3899c8663 0x9c2408408933b 0x180c3858e50804f))) (q (q (w 0x43c475470b87ca 0x1816244860491d7 0x9961a6823904c9 0x2f064df868d0ec9) (w 0x12125f1c935025d 0x1c040954be59f5e 0x200c3ce88168e03 0x7e413c868497cf)) (q (w 0x1ba421a81bb0932 0x2b143a6827d0c82 0x204c5f389910bc6 0x202c29788030fca) (w 0x2fe25f3c53d0a76 0x14ac350840d1e3a 0x1cc25f5c1210a4e 0x1cc628f85190d1e)))) (q (q (q (w 0xbfa5facc210869 0x25ac2aa4bf78856 0x301e139831c97ff 0x2ffa605c1e114a2) (w 0xb442cc831d069a 0x13ec27b86990442 0xc341794bff81a6 0x18b2186c2d1069a)) (q (w 0x16dc23f840919b2 0x22ec1ba82ed0b72 0x88400585990aaa 0x34c27d84f70d32) (w 0xc345ff40d389fa 0x1a8a069c0cf01a6 0x166416880d31376 0x11aa069c2210446))) (q (q (w 0x27fc3518cdb0d66 0x91c17b80df019e 0x6bc2dc85b708fe 0xb442cc81e1044a) (w 0x1b5c351430d81a6 0x32c067834d863a 0x166418685db05a2 0x16dc12382f6819f)) (q (w 0x45c605430d835e 0x34c067830d044a 0x2aaa067c2d10b32 0x11a417b822509fe) (w 0x16dc21a89ff0c36 0x34e00481b31c2e 0x89227ec017111d 0xc3417b862d06ea))))))) (q (q (q (q (q (q (w 0x16e42db89ff080a 0x3c0d98e1701a6 0x176c2ec8a5103c6 0x34e06782d10b32) (w 0x25ac06b899909d1 0x36746f686ad0c9e 0x35e06982d10b32 0x6cc24b8bf70811)) (q (w 0x119c31689970b6e 0x16644dd86a309fe 0x190406b80cf05a2 0x2fdc00740d781a6) (w 0xc342dc802b13fe 0x33c1688599035e 0x10d206bc0d708cf 0x1774026800f1c2e))) (q (q (w 0x35c0f086511816 0x34c06782d10b32 0x35e0f18f6881a7 0x35c274ca0b001d) (w 0x6cc27440d783c6 0x35c2ed44e9801e 0x35e06980cf0b32 0x6bc18685070b71)) (q (w 0xc7436b896b0d46 0x13a40f185dd009a 0x34c06782d10b32 0x33c27440d381ae) (w 0x10c417f40d78b32 0xdd4321862c85ff 0x101417b85b708d6 0x1664007802b092e)))) (q (q (q (w 0xac7b485b88057 0x78423382250d6e 0x33c16885dd0bb2 0x166406982ff01ae) (w 0x1914361862c8057 0x13e411286a303c2 0x101417b846b0d6e 0x6cc2dc85b713fe)) (q (w 0x33c1688467001e 0x109c2cc82ff01ae 0xae069802b085a 0x33e01585e3105d) (w 0x26c2069c62712d5 0x101441f40d789f2 0x1f92186c1b308d6 0x37b2233c8030f3a))) (q (q (w 0xc34007849789f6 0x10c4168859901ae 0x4a44004507885a 0x202a321c1670aab) (w 0x99c380846788ce 0x11ec17b801f0c86 0x16ec1aa84830c4e 0x3c35181b3080a)) (q (w 0xc7c077811b0a46 0xb442cc8315063a 0x17542f185e70bca 0x33c28384310056) (w 0x16ea133c0d3003f 0x34e2283c1b3080a 0x3c5a282d1061e 0x17542cc82670a0e))))) (q (q (q (q (w 0x7e00f84310056 0x99e4378a630fdd 0x11ac27c86b30d45 0x7c21682d10b32) (w 0x141e5a2800e803f 0x10c400f8e590646 0x29d200fc02b0baa 0x1472321c2d1063e)) (q (w 0x1e143a88cb309de 0x27c425884a90ef6 0x27247588b8f0032 0x190c43846b78522) (w 0x2234206880d0d6e 0xc8c4c183188d87 0x20ec43f86c31cb2 0x179c2f282d10b3a))) (q (q (w 0x1b0e00f802b0baa 0x39641918d431499 0x7c32e46d785a2 0x272444046c38d86) (w 0x227a380c83d101e 0x7c3618895002e 0x1e5200fc02b0bc6 0x6bc4b5831d009a)) (q (w 0x2002361c2d10366 0x167440d88230d6e 0x1b5c20685e70bca 0x7c280802b0baa) (w 0xe409546b7819e 0x1cfc331825b03a6 0x27c42dd877b0c02 0x3ac45c7818b0032)))) (q (q (q (w 0xa4403683dd145e 0x20f440788810e02 0x16fc2ce82fb0d6e 0x10342f385e50b32) (w 0x175436b801f0a02 0x3daa0e9c0cf0056 0x1dec1fa80010032 0x1ade3af87510e82)) (q (w 0x1ada361c6c30b75 0x2e3c25884a90fc6 0x21bc439806d1392 0x33c0e98809106e) (w 0x16fc2ce82fb0c86 0x1b5c20685e70bca 0x7c280802b0baa 0x100406986c283a7))) (q (q (w 0x46c06c831d11ee 0x13cc14d8b97001e 0x175400f81d30862 0x7e01582d10b32) (w 0x13cc00f811b0a59 0x74e091852c81a7 0x3a321c0e7172d 0x13cc0e9864301a6)) (q (w 0xdf417b40d3803e 0x78460341d3835e 0x7c16882250de6 0x119c4c487e68c87) (w 0x21ec3dc87fc88cf 0x119c13346b7908a 0x16140618be70d6e 0x1b7c37b8bfd0b06)))))) (q (q (q (q (q (w 0xf7457483ab0c9a 0x8e412280970b76 0xc7c191835b048e 0x6bc4fa81d305ee) (w 0x3641ab85570c86 0x178c2f282d10b3a 0x34005802b0bce 0x2e2cc8a1901be)) (q (w 0x27a404bcaa10de5 0xc7c5db89f506e2 0x892122c01f05a2 0x2a133c351012e) (w 0x1ad4103400b822e 0x17843598f5886af 0xd540e3800f03c6 0x16640d782f7048e))) (q (q (w 0xd56005801f05a2 0xd5a233c1b31951 0x166416886a3003e 0xd447b482f686af) (w 0xd5c2e981e30de6 0x2c00f802b06aa 0xd562cc82d10d46 0xd544fa826705e5)) (q (w 0x7c16885990d46 0xe047b7846a84cf 0xbda176c4f505da 0x2a8432882ed08ce) (w 0x16643798643044a 0x99c005801f05a2 0x15a42548da684cf 0x154440d8823105e)))) (q (q (q (w 0x15242bb88310d82 0x16ec1ad86010a22 0x11b4280859905ee 0x2082176c0990802) (w 0x6bc6c84355848a 0xb444b5819486af 0x1664200835708cf 0xd5417688268aa3)) (q (w 0x15440078e590366 0x178c2f385e505a2 0x34e00580d30056 0x34c0738467001d) (w 0x166420083570016 0x27a40d78b4281a7 0x23fc23542ed8e8a 0x7c0f185e10c9a))) (q (q (w 0xd562cc82d101a6 0x99a200c1111531 0x91417b862506ea 0x39640d981c711f6) (w 0x34c1aa800f01ce 0x2e00582d10b32 0xc7c6068aa105d9 0x16640f185e105a2)) (q (w 0x2a9417640d3803e 0x25a0e3c31f1176 0x2c1c1b889e906ee 0x34c0e380cb001e) (w 0x7c168831f048a 0x34e27d852c812f 0x7c08b8017104e 0xc8c200800e838f))))) (q (q (q (q (w 0x2002122c2d11cb2 0xe0c18e81bb145e 0xb4417b835b0772 0x6ec65342678522) (w 0xb440c581af03ea 0x71c122867f04ce 0xaa0e3c0cf0522 0x206a0e3c1c718da)) (q (w 0x71c01582678bce 0x3dca0e3c00b104a 0xe0c33183b90d7e 0x6ec2f0831d0c62) (w 0xa4416882fb145e 0x912176c8231002 0xbb440d424581b6 0x33c00f85e50b32))) (q (q (w 0x71c122802b0bce 0x5c090883c819f 0x48444042ed9076 0x2004077812b00da) (w 0x3b944064355802e 0x3bc176835510fe 0x17940e38245019e 0x33e005802b0bce)) (q (w 0x25e06780971041 0x33e19182450741 0x71e4068017101d 0x484122c65d1049) (w 0x33e06782ed8016 0x2c17680d30489 0x3ac0e94355803e 0x3d1c5ba896b061a)))) (q (q (q (w 0x35c1aa852b0a96 0x25c17680cf048a 0xac2f2801f0016 0x85a005c59905a2) (w 0x3854366401f8daa 0x178421884ff1ede 0xc744b5899d003e 0x78c00585991bda)) (q (w 0x150a015c6230d5a 0x1b3470a8f6f08c2 0x16641d4896b133a 0x25e31186ad0016) (w 0x3dbc2e889f90a85 0x33e31185990b6e 0x1c8c70a823f1f4d 0x10c42158097019e))) (q (q (w 0x25e311800b0b32 0xcec09d815502bd 0x81c00f8cef0636 0xb5c04b8d710bc2) (w 0x78c00585990056 0x35042a4401f88d6 0x44409185dd0bca 0x1664311801f009a)) (q (w 0x107200fc46b03c6 0x12142c18d390756 0xac5e685488057 0x9040f185dd0bca) (w 0x35c400585990b76 0xb8c3e888208057 0x20cc5768b30812f 0x25c42d884b10b2)))))))) (q (q (q (q (q (q (q (w 0xc6c160839b019f 0x78c0b3813b1532 0x121449184e281d7 0x16ec120802b0a7a) (w 0x35c4235800b15d2 0x78c2cc85dd0bca 0x151a015c00f023a 0xc6c35083270a5a)) (q (w 0x14b20e9c39b063a 0x8fe2a3833b12ea 0x20f4450893d10e5 0x14b442882ed913e) (w 0x74c18d89750706 0x3e5c3fa430d83c6 0x242444f88731a3e 0xd5600b85771b1e))) (q (q (w 0x347c2b18f970fed 0x5c2b189088803 0x10042b188a6883b 0x246c4544401883a) (w 0x100445a88471116 0xc3409e83551042 0x8fc2f08631002e 0x16642ee85e503a6)) (q (w 0x2c00781e31ae2 0x347c49187f2861b 0xc3443f889510e2 0x47401581d3047e) (w 0x17946b8801f0016 0x16642f086310bba 0x652015c00f03c6 0x189c112896b05ae)))) (q (q (q (w 0x16642f0864f0056 0xae007846b03c6 0x189c0e9cae90b69 0x193c1128547047f) (w 0xc7436d82d70ba2 0x16641cd86ed1da2 0xd562cf8224861b 0x179c3b48e97034a)) (q (w 0x100419d890a8803 0xc34005854715d2 0x11ac218842b009a 0x1524007802b03c6) (w 0x3c015842b0862 0x554075815a861b 0x2c0c581b50442 0xac024804d003e))) (q (q (w 0x215220ec30d001e 0x25ac3db8ed1064e 0x16ec2dc86270ba2 0x1664574853d083a) (w 0x13400f846b03c6 0x1076186800f0056 0x11340c580eb0b19 0x1b5431385b50b6e)) (q (w 0x134005831b12d6 0x176c218842b0a86 0x1ac2075c59903c6 0x189c2db818b012e) (w 0x166416082d7044a 0x3ac193834d0016 0x78c2cc8e970bb6 0x13fc026801f08d6))))) (q (q (q (q (w 0xc34218841d0a86 0x25e007802b0856 0x2254438893d112d 0x5c17640eb9076) (w 0x2c2a186b101d6 0x17446ad83830736 0x7c0f1841d012e 0xc34026842b0862)) (q (w 0x2dda00fc00f0056 0x25e2f38301034a 0xac026830d003e 0xeac65c401f801e) (w 0x56c0b380ce8057 0x12469c82c111c2 0x25c005818b03c6 0x3854391800f009a))) (q (q (w 0x13478480970016 0x3c235862703c6 0x166423586270b6e 0x1340f18e9706aa) (w 0x25ac6ad4097801e 0x174400781e3009a 0x9042424097812e 0x134024802a819f)) (q (w 0xae00780970442 0x12600784310489 0xcea04bca570ee1 0x25c18e8a4d0736) (w 0x7c0f1800b0092 0x7e015800f009a 0x2772015cae90801 0x11fc16b85b7034a)))) (q (q (q (w 0x179c2cc8401069a 0x7c01584ff1c62 0x11ac0f18431009a 0xb5c4b2401f801e) (w 0x12629f83e28057 0x282204bc3fb15e1 0xf42075c037006a 0x23b20adc179065a)) (q (w 0xc220f1caaf1a7e 0x14a2120c307059e 0x29bc37042cf886e 0x2972176c6a50d12) (w 0x1e8c33043018b26 0xd363758b5a861b 0x6a1aac6ed0ca5 0x134290401b8b7e))) (q (q (w 0x10060bf8f6687c7 0x248220ec1790f0d 0x1acc522442b8a76 0x11860bf88d4889b) (w 0x1872233cd0f1825 0x1b426644858dea 0x13fe0f5879c899b 0x33e30c80cf12a5)) (q (w 0x1622290c3f91551 0x14a62bb854115fe 0x150e37486b319b9 0x341a2a8c96b1b79) (w 0x98c2ed455786ce 0x2242131c6971376 0x2cdc384459f802e 0x1746097806300b2)))))) (q (q (q (q (q (w 0x21222f3c2290b51 0xc5208dc00d0236 0x21c230ec31f0e8a 0x2f4c0fa46438f1a) (w 0x17941ff85b88ca3 0x19fe089800e8ca7 0xd061a0833f060d 0x1ac62cc85e51231)) (q (w 0x146a35bc0e1087d 0x1b0e07c8cc1135e 0x29840a380431c99 0x43c46c853702f6) (w 0x5c04c88928daf 0x6c41846f3913a 0x5b4710401b904a 0x95c12f85cc8e03))) (q (q (w 0x11244f884468ed3 0x1e1e32789ba8f0b 0x23123c6c69b1219 0x13d465d479d838a) (w 0x1ee629c8c308f6f 0x1acc36e47f3821e 0x3ae01980ea9067 0x3b1a41bc6eb17dd)) (q (w 0x30d241dcdb9089e 0x13d4669483d9afa 0x2b1c0108d9a907f 0x36c526484581ca) (w 0x51a423c2d101c2 0x34ca424c5371c36 0xc62425c1130a72 0x383c007485185a2)))) (q (q (q (w 0x13ec293484b9096 0x2c2a42ac5370212 0x2e6a42cce5108ee 0x4ba42dc55f0ace) (w 0x30ba448c1291b46 0x159423148bb850a 0x231677985710ade 0x1bd426c853510ad)) (q (w 0x23561cf8b9c90af 0x1d7c5688ebd0891 0x1f3e31e87cd0f9e 0x2c22470c6e91bdd) (w 0x354c28c48f78ea2 0x23fe3f1899291f7 0x24661f084710895 0xc1a20fc40f083d))) (q (q (w 0x100c2884921941a 0xa9e15982a69247 0x1b824bac4a70b01 0xd0a32ac6551376) (w 0x1a6437043438dea 0x1136376844c9327 0x267611289bb1351 0x8fe359823f08d5)) (q (w 0x1b824d4c12106f5 0x1bda4d7c52d0bae 0x4845dd49b18d5a 0x11245688e5693bb) (w 0x17324f8c4b50aca 0x1da41de824f04aa 0x27e627b8db88b9b 0x16d42dd81ab0bf9))))) (q (q (q (q (w 0x28361c387029413 0x2b52526c60b153d 0x20cc2354a51869a 0x2d605a829694bb) (w 0x27ac728840d0b21 0x29861248a908b23 0x3f12537c0f51749 0x2f4434980eb00c6)) (q (w 0x14746ed8b8f0892 0x2a4607c840f1e82 0x90254cc46916f9 0x127c7614a9f8596) (w 0x2a2654489e89543 0x2e423e80ad09c1 0x2b605280750182 0xde41528a4b15bd))) (q (q (w 0x11ec51b42a5856e 0x11ee2f9891308ae 0x294a328c1bd0ca1 0x2072489c81d065a) (w 0xde440e49e993d2 0x292e04c8830946f 0x3292529c0f118a9 0xf5a552c5990bc6)) (q (w 0x167a157c377055e 0xd44112459f8132 0x111452f866686a3 0x2aa60898b3894bf) (w 0x26324bfc97f1039 0xc8c6a242cb8596 0x3314007498d85a2 0x2abe03e8c829557)))) (q (q (q (w 0xa941ed4ac79912 0x62c48f42a586f2 0x2bb65f18b1a86f3 0x2bc604c80171129) (w 0x1e3c3ba8e7b0719 0x147c27784190aca 0xc240e48e670a36 0x36621c6c2c301f2)) (q (w 0xc24183834104ae 0x7f60fe86e08683 0x234c18482571a8d 0x31ac425451f8586) (w 0x212e21284508eeb 0x69c198841d1911 0x5e43ba4331887e 0x207220ec32d0a72))) (q (q (w 0xb1c740431f863e 0x13c02084529613 0x2d0e2f78cbc9673 0xc6a54dca9b1039) (w 0x9125adc041007e 0x20bc42b882f0686 0x215e29d89368687 0x208a49bcb731039)) (q (w 0x91c71543438686 0x2cf659e881c96eb 0x1f9a5bbc23105d1 0x6b435b4b7d9772) (w 0x2e962b188249737 0x20ba27ec4fd1131 0x14b25b9c81d16e6 0x1efc44c4bb7976a))))))) (q (q (q (q (q (q (w 0x167e2cf889a97a7 0x2252315c62b104d 0x13825f3c8b50ac6 0x8fc4dd44e18936) (w 0x2fbe202846a847f 0x13825fbc68d18c1 0xd9c3aa447d88fa 0x2fde5fb82e489c3)) (q (w 0x23121cbc39714d5 0x26cc4154a6b9122 0x216042881c9367 0x9024d0c6031341) (w 0x159c4a14bff81de 0xb5406f82f6980f 0x30362b78f7e9817 0x19da4e0c3871381))) (q (q (w 0x3e1422c4677870a 0x273222cc4570bbe 0xb2c1854c13870e 0x193436f42cb860e) (w 0x19fe33f8c3c982b 0x19fe33f81091879 0x2aca388c0410e21 0x20d41b544238846)) (q (w 0x5dc59748358c06 0x321463f8a709567 0x12c22c4a7182ee 0x8ec0514459807e) (w 0x1f9a051c0c10176 0x2ee417882b1902 0x3b6a11dc9790ff9 0x1a404d47fd978e)))) (q (q (q (w 0x25e61d78167025e 0x36b2597c1bb1ad5 0x28cc4ae4c1b8ea2 0x257630f8dd715de) (w 0x30e436c849b0b0d 0x19a42388e989467 0xf742d54c218cc6 0x25564aa82e49847)) (q (w 0x30be0b38ee90f31 0x283249cc1c51271 0xff45d84a0d870a 0x1abc5a4850a9763) (w 0x2d261538c5c8d5f 0x30c6301860913d9 0x207261bc10f19d1 0x2f4479248e391c6))) (q (q (w 0x2c1e583881c97a3 0x4aa286c6990a19 0x14e47564c3d80c6 0x168c17344218842) (w 0x15ca2d1c6910d1e 0xfec0e845738a9a 0x1aa458441d18a7e 0x2ebe6ee8bae9613)) (q (w 0x3c4a4bac57112e9 0x11a455c4c4782ee 0xb5616a881c88d3 0x9443cf8e5505c9) (w 0x248a55cc3bb077e 0x20ca491c53d01c6 0xcb440e4c4b8756 0x314e009812e865b))))) (q (q (q (q (w 0xefc63082290e79 0x4a239ec363130e 0x6b440e4c5793f6 0x6860d0881c835b) (w 0x207216ec2df05b9 0xbd440e42f185e2 0xbce179881c85eb 0x20721b8c3711039)) (q (w 0x39440e437786ee 0xbde17b881c81cb 0x3a217cc2f91039 0xb7c07640e985be) (w 0x36e06d881c81db 0x207206fc0df1039 0x39c40e40e181c2 0xcae195881c81cf))) (q (q (w 0x20720d3c1a71039 0xc8c40e43218642 0xb46168881c8647 0x2072175c2eb1039) (w 0xdd440e42d385a6 0x6a60d4881c86eb 0x20720d7c1af1039 0xb7c19d41b38366)) (q (w 0xcde16f83368677 0xcca19ac2df0669 0xb7c0da433385be 0x6e616f81b8836b) (w 0x20721bec37d1039 0xe8440e49db93b6 0x35616f80d48743 0x2072507ca0f1039)))) (q (q (q (w 0x2ac440e4a7994f2 0x2a1e543881c9563 0x2072547ca8f1039 0x266440e49f593ea) (w 0x2a8e551881c9333 0x2072546ca8d1039 0x2ff440e4c119822 0x237e46f881c97fb)) (q (w 0x207247ec8fd1039 0xa6c40e4bcb9796 0x30ae615881c8537 0x2072533ca671039) (w 0x343c40e4c3f987e 0x316e665881c98b3 0x2072634ccc71039 0x351440e4c6b9ac6))) (q (q (w 0x1f6e3ed881c98db 0x339a06cc0d91039 0x30b440e4c7b85be 0x31fe6a4881c985b) (w 0x20724a8c9511039 0x80440e444f889e 0x3206707881c8403 0x2072641ce4f1039)) (q (w 0x398c40e4aeb95d6 0x322672c881c990b 0x2072647cef71039 0x1ffc40e4c939ee6) (w 0x1c7638e881c8fff 0x2072532ca651039 0x23c40e41c18382 0x31e063881c811f)))))) (q (q (q (q (q (w 0x2072143c2871039 0x253440e4ca39e0a 0x32e66c3881c929b 0x207265dcf0d1039) (w 0x119c40e4cbd9c2e 0x70e0e1881c88cf 0x20723d6c7ad1039 0xb7c1c94485890a)) (q (w 0x331e16f8eb68727 0x207221fc43f1039 0x354440e49119222 0x326e64d881c9997) (w 0x20724cfc99f1039 0x243c40e49499292 0x56e0ad881c921f 0x2072067c2df019d))) (q (q (w 0xd5c40e44e989d2 0x3296652881c86af 0x295a5f2c2df17c9 0xfc440e4a5785be) (w 0x2e005881c87e3 0x207241fc83f1039 0x214440e461d8c3a 0x3096612881c90a3)) (q (w 0x2072669cd9b1039 0x211c40e46b78d6e 0x2116422881c908f 0x20724c6c98d1039) (w 0xa9440e43318662 0x1dd63ba881c854b 0x207220ec41d1039 0xabc40e4a899512)))) (q (q (q (w 0xee01d881c855f 0x2072605cc0b1039 0xd6440e4b9b9736 0x2a96552881c86b3) (w 0x207251aca351039 0xb7c0e8481d94e2 0xfb44bd8dd483a3 0x5400989f285bf)) (q (w 0x27ce29b846892f7 0x29c62c3813b0b19 0x194a66cc29303f5 0x305c17446538b32) (w 0x13fe32b84fe982f 0x2a02673c18d05d1 0x1b7a540c39b0dda 0x23724d8c6e11362))) (q (q (w 0xc3e7a3861f061e 0x3d1c372853512b9 0x1ad416986a292bb 0x33be1ad89a099d3) (w 0x32fc6be8e1f1531 0x1a746764cbf8b1e 0x116c021829b09d2 0x2d52228c99f08a2)) (q (w 0x13cc748850b0196 0x13825aac52f14ee 0x29fc37044e186be 0x336c32685ed0e32) (w 0x149434e86990a56 0x174c61a4719884e 0x386453f800f0dc2 0x149427d86990a56))))) (q (q (q (q (w 0x61c6414a7f884e 0x13cc2988b62986b 0x10ae279842a96c7 0x11aa641ccc5198d) (w 0x14d406588dd1a62 0x14d4555442b8856 0x142c2158d1109e6 0x2d7a215c4f30a6a)) (q (w 0x179a46ec3050d22 0x5e4152422d845a 0x1b641e386e08bcf 0x2aae35986d8878f) (w 0x22a44508f1510d9 0x2c0424cc7912e 0x21dc4da8b8499db 0x33c608a803a936b))) (q (q (w 0x14b246ec1c511b9 0x17bc2da4cff821e 0x1f2a1fcc3f90c32 0x11dc308476d8eda) (w 0x17cc0d485bc8f97 0x283e4c18a0e9a03 0x269a682c4f70a15 0x199c683c25b04be)) (q (w 0x30945154d0b84fe 0x343616a82f29457 0x3b2477a81930f95 0x2c2c72842198432) (w 0x12160c084848f97 0x6c42dd8249005d 0x343e04c88268493 0x114c2128ac30465)))) (q (q (q (w 0xfec6898b230a7e 0xb9410e886c8467 0x1da46c944259186 0x20b40e288dd1c0e) (w 0x644418882706c2 0x13cc40f881b123e 0x188c3508ca7084a 0x31645f286010c4e)) (q (w 0x11ac21d8b39009a 0x114c2f2840d0466 0x14fc1fd80ff08b6 0x2c8c27984f50d3a) (w 0x275c3e940ff9a26 0xb940c681910d22 0x9fc028423385d2 0x1f9c23684c480a3))) (q (q (w 0x19a42ae82931286 0x209c45c80510d7e 0x139c119836106d2 0x20b440d882f094a) (w 0x179401888311052 0x39840e8800f0bde 0x13d407f8d7d09e6 0xfec23d40319a26)) (q (w 0x2c8c27a869d0a7e 0x343a07fc0ff1a26 0x316407f803109e6 0x247c436403197f6) (w 0x13dc7aa80e881ff 0xfec28485110d3a 0x10ca074c5ef0062 0x11ac63d800f0986))))))))) (q (q (q (q (q (q (q (q (w 0x7462f783fb09ee 0x8ce23584c31095 0xfec074899f001d 0x8cc26782ee884b) (w 0x32f434e88de8467 0xfec119842485df 0x3e542f780e905de 0xc440040e987f6)) (q (w 0x1f9a119c4dd11ea 0x200440d812f00ce 0x8ce01884dd0466 0x16ac41082fd17ad) (w 0x8cc0d483fb0bde 0x1096465881e85df 0x1a5c33686750db1 0x17bc177898b0b7a))) (q (q (w 0x7fc2da42ef87f6 0xfec30b8f431a02 0xbbc11988310bde 0x7fe074853b1052) (w 0x8ce074853b1051 0x20cc177c66b0dc1 0x10401f831c8867 0x2bc112445388aa)) (q (w 0x2be32384a31436 0x1a8a23dc04d0d29 0x6bc2de44c385aa 0x14c441344c58c36) (w 0x34dc2e544cf81d2 0xfec41681c503ee 0x185e40d81ff0bde 0x170c36185651165)))) (q (q (q (w 0x3e46608309181a 0x3be22e1c68f0d22 0x7d42b2855d1bc2 0x71445c86510d82) (w 0x170c40188151032 0x164c6ca85b50c02 0x185c34886890d1e 0x8cc2f783fb087a)) (q (w 0x1aea119c0990062 0x186c177c90505de 0x62c4c585bd0d2e 0x8ce2f783fb0466) (w 0x1d345628c991075 0x3db4290809719b6 0x8ce2f782330b32 0x133a290c3fb1449))) (q (q (w 0x191c5cc42338466 0x8cc17e8904899f 0x11aa2e1c4cf07f6 0x254c2de85c30866) (w 0xbf448286970bde 0x6a2219c3fb0466 0x10cc2e1c18b123e 0x13d40e844338466)) (q (w 0x17bc2e1898a83a3 0x32b2119c4330466 0x10ce37586d50676 0x2082119c233103d) (w 0x3340b244f58ef2 0x10ec007849f022e 0x10ee1d58af909ea 0x16f4177c69705dd))))) (q (q (q (q (w 0x16ac21d81b51316 0x3a429885ef07f6 0x1484418443b8466 0x54c4a2443b8876) (w 0x11aa0a9c6b30ab2 0x54c0ff843b015e 0x2be11980e90a0a 0x33c00e80cb1951)) (q (w 0xfec05783f912a6 0x7611983ab03fe 0x254c4c584cf08d5 0x17bc0a9801d0052) (w 0x8cc1d580e90a0a 0x38dc2198686803b 0x16d42de869f046e 0x87c17e80970c36))) (q (q (w 0x7fc2f7803107f6 0x114a00ec01d0466 0x3c4b5802988f6 0x115424e8e5a812f) (w 0x32640e8861b0042 0x262c2da83f90d32 0xfec00e8e251b72 0x7611981ff0bde)) (q (w 0x36e465e84f7012d 0x17bc26281ff1c4a 0x8cc00e82d107f6 0x25ac014829a812f) (w 0xfec2f784c503fe 0x8cc00e809705a2 0xa653080bc803b 0x1bfc2c085651cad)))) (q (q (q (w 0x30b406f800e812f 0x28c428c40af9b3e 0x2f62b886330832 0x20d2065c6e919c9) (w 0x138414540cf86b6 0x54e6be858681d3 0xa3417182310cc5 0x12d451e41d186c6)) (q (w 0x8ce01e81cc83ff 0xa3448286a51385 0xa2e11389bf0c16 0xb8e1b28c23161d) (w 0x29fa17ecad1025d 0x10ce70f85351afa 0x31da21dc4a90cc1 0x2d2c1dd44538a6e))) (q (q (w 0x122c77e8f4088ab 0x269c01c88d28917 0x133e25a89fc893f 0x124462283b70ccd) (w 0x12d42228859161e 0xde25a8445006e 0x31ca27ac235168d 0x54a282c44b0912)) (q (w 0x146629a86e502ae 0x168c0cc8c050f95 0x18c4251452187ca 0x247c41c85208b57) (w 0xb0c2ca8b1507ca 0x24a44c1803a8a43 0x2b201dc98d01ca 0x5b44de45c382ee)))))) (q (q (q (q (q (w 0x21ec40b88a7116a 0x185e0f58dde8bdf 0x206a335c36512a9 0xd7c71140c7818e) (w 0x148e291831c8cdb 0x19d607880f50df1 0x280c09580350481 0x255c39a873f0cea)) (q (w 0x9065c38860806b 0x1a562ed8bdb0bb9 0xd21bfc42706fd 0x10c65540358586) (w 0x3941968113028a 0x85440d46bb8a66 0x20a429b8c36842b 0x1b0e413832d01c2))) (q (q (w 0x61c36acc81001d 0xbca36cc537065a 0x1b64414473f946e 0x206a361c8270d86) (w 0x61c42441a98352 0xcb436181131052 0x42406946c3904e 0x34e4ef800f081a)) (q (w 0x34c084c913105d 0x34e02980750102 0x34c08482930fcd 0x34e40d81791046) (w 0x14e403e81790da9 0x209c19680d30112 0xb5417a40d38d86 0x62c19686d581b6)))) (q (q (q (w 0x244c5218bde8db3 0x30941bb89e9117e 0x5e419680e114f2 0x334c2964779821e) (w 0x3ab23e5c10f065a 0x25402187cb026e 0x1b6400741378ef2 0x10743bc813700ea)) (q (w 0x209c06981fb0316 0x3a069c81b00a6 0xddc5cd4137923a 0x1de629c88ea8db3) (w 0x1f2e36180e51749 0x29405683c502c5 0x8ee4fb823a878b 0x1f2c401c1791d35))) (q (q (w 0x34e413832d01a6 0x20ac1f28db30fcd 0x1f2e361881b1046 0x208c3f38617105d) (w 0x1b0c11d87cb1036 0x20bc0358cd88f97 0x1bc42f3483b8fce 0x34c418832d0f96)) (q (w 0xa9637882a48bcf 0xf12378c32d14cd 0xb5439f43c58306 0x1ada39fc32d01b6) (w 0x43c1e247cb8366 0x28dc3e5800f0aee 0x60c19682a50e7e 0x34c41885e70de2))))) (q (q (q (q (w 0x2b21e2c8270d86 0x2c1411246f18306 0x29e436c86b7004a 0xa8c1e886f1001e) (w 0x1b0c2bb83c51976 0x60c152873f146e 0xcb406988310bce 0xa9653c88028307)) (q (w 0x209c0c186bb1049 0x31ac152800e8307 0x28dc413832d0306 0x107406988310e7e) (w 0x23f45c540d3904e 0x34e06986c30402 0xb3a06dc0db1a19 0x514010808919a6))) (q (q (w 0xcc20c1c0e10012 0xa9606985130402 0xbca167cf6301a5 0x2e2c44743318d36) (w 0x10760bc8912878b 0xbca1e2c0170789 0xcc437045e7865a 0x322a35bc39f065a)) (q (w 0xe7c0ad8cb7046e 0x10fc3ff832d054a 0x1adc20e85e705a6 0x30d4563814282b7) (w 0x8de2a0832d030e 0x30aa152c32d1039 0xa9429e80b3002e 0x252059c0d3065a)))) (q (q (q (w 0x384429e8845192a 0x2561228187065a 0x34c28982370166 0x34c28980948167) (w 0x4c45444095846e 0x2074053858302c6 0x27a41e18187065a 0x256059809502b6)) (q (w 0x14f45fe88451bc9 0x144c122832d1c22 0x34a04ac09501a6 0xcb44a740b3802e) (w 0x56c1b88adf0263 0x1fdc4838cd8846f 0x208c01880ba854b 0xcb441782a51076))) (q (q (w 0x56c04a8a371062 0x28ac0c5881b04f2 0x24c415182370792 0x22fc098832d06e2) (w 0x20940ad83770166 0x28dc1e240bb8166 0x254069820102b6 0x20b40568c328263)) (q (w 0x111464887e7081a 0x334c66583dd1526 0x58a11bc8231036 0x29c05684e9020a) (w 0x62c4d0883b1056 0x2d44411881b046e 0x6cc57a88e2846f 0x309437041b38b62))))))) (q (q (q (q (q (q (w 0x193c3f380ad0366 0x8dc2ff85fd0c2e 0x206c5a88823096a 0x16bc64d40ad86b6) (w 0x1a7c7128a8d005a 0xcb408486eb015a 0xf2c04a8a371062 0x4c405d83cd0786)) (q (w 0x56c16789e901a6 0x1e4a016c0951052 0x2f425a841315ee 0x20b441788231342) (w 0xd6c2b2855d08ce 0x34c4c6818b0a02 0xe5c1008a371062 0xcb40ad82cf13d2))) (q (q (w 0x283a04ac02d05a2 0xd6c4d088a31912 0xb4167898d0316 0x28dc4188095114e) (w 0x256016893702b6 0xe5c376828714c9 0xb4404a818713d2 0xb6196815b005a)) (q (w 0x206a04ac179155d 0x2cc497407b80f6 0x84440d402d805a 0x2ce22181f8815b) (w 0x2ee390869715cd 0x176c20681bb1cf9 0x2cba069c0f90bb2 0xe0c747830b081a)))) (q (q (q (w 0x190407c80d31732 0x1b6c3998a2c8213 0x56e1938eaa8263 0x13cc68186af1769) (w 0x3d471c41b38852 0x806094812f01e2 0x2002108c2b10495 0x29c7a942379562)) (q (w 0x3d441d58163191e 0x59c16882fb0f32 0x14ec617424b846e 0xa1c7728822850f) (w 0x3c1228aeb1036 0x20a4090811d022e 0x8dc0b6824b01de 0x28bc1ac8822823b))) (q (q (w 0x2734508825b0d32 0x3dc4402848d0c62 0x20bc30182910516 0x16fc4158831048a) (w 0xb440ca800f0016 0x70c40d84d515c6 0x20120e1c11d0756 0x70c400423798f2)) (q (w 0x43409081170387 0x92e7708828822f 0x7e208bc1171562 0x11ac42b828b93aa) (w 0x70c1228151019a 0x57c1688d390376 0x2b8c417829102ce 0x100408e808f1036))))) (q (q (q (q (w 0xeac12588010f32 0x10cc14540cd822e 0x20044178291019a 0x34e40dd824b15c6) (w 0x45c047881b05a2 0x1fda047cab1023a 0x2042066c7e502da 0x2fc208bc16902de)) (q (w 0x331a0a8c60d08e6 0x90c4ed415f95ba 0x3d1c4b58aa3124a 0x1bbc4b341c38dca) (w 0x218c04c878a8517 0xb3e5688448854b 0x124c14083e50619 0x23e41ae8f41188a))) (q (q (w 0x5b42c0879f0cb2 0x250a186c017096a 0x15842228d5304d2 0xa3433082550ab6) (w 0x216a196c4b50cd2 0x1ba42c343599c3a 0xe5e42c86c686e3 0x20021e1c5f51035)) (q (w 0xa6c41243c5805a 0x33608b80cc8793 0x32fa00dc0170035 0x14dc47441178a6a) (w 0x1076168861c8797 0x211a08dc4fb0235 0x14e43ba44298646 0x10fe37484be8867)))) (q (q (q (w 0x1eb2233c6e51971 0xd945fb454186ca 0xf361e68a888b5f 0x1fb22d8c1911b25) (w 0xd4419845e78c12 0x206a198c69b13ea 0xaac40d42a98552 0xab6156881a8557)) (q (w 0x206a0d1c1a31035 0xa7440d41a18342 0xad615a881a853b 0x206a15bc2b71035) (w 0x17cc40d43518be2 0x17ae2f5881a8be3 0x206a2f6c5ed1035 0xcac40d4325864a))) (q (q (w 0xae615c881a8657 0x206a150c2a11035 0x23440d429f853e 0x246048881a811b) (w 0x206a049c0931035 0x20c40d4087810e 0x1de03b881a8107 0x206a03fc07f1035)) (q (w 0xca440d41a7834e 0xc86190881a8653 0x206a0eac1d51035 0x76440d41d783ae) (w 0x77e0ef881a83b3 0x206a0eec1dd1035 0x6ac40d41a5834a 0x22e045881a8357)))))) (q (q (q (q (q (w 0x206a104c2091035 0x76c40d42038406 0x3f607e881a83b7 0x206a106c20d1035) (w 0x84c40d420b8416 0x83e107881a8427 0x79a0f2c1eb03c9 0x7ac0db41e783d6)) (q (w 0x6d60f581b4836f 0x17fa19cc1eb0671 0x7ac2fe45f383d6 0x17e60f585f88beb) (w 0xcda19dc1eb0675 0x7ac199433783d6 0xcce0d485b883d7 0x16e42da82430369))) (q (q (w 0x16d60ee85dc836b 0x115a1bcc3790b71 0x3a22bc5390126 0x17fe42e85fd83b6) (w 0x4ce09981350429 0x244209ac26b03c9 0x3b2a306c2d10646 0x2c3a30bc6c70d7e)) (q (w 0x18766e985a50d7e 0xe640ee83250635 0x1a4435f85a88733 0x1f6232cc2e705d2) (w 0x1f5a02bc36500ae 0x257c0f184ef1e92 0x2a6a0f1cddd0826 0x1abe375812f02ce)))) (q (q (q (w 0x141a35bca49115d 0x4ba283c329010e 0x68c3a240cd819a 0x1aee19280ad062a) (w 0x3552361c3291ce1 0x1b6639b86fd058e 0x2fe2377c6750681 0xcec168808f1276)) (q (w 0x1bc643e886d024a 0x34e41d584a11e2d 0x20c06147338242 0x26ba39bc09d0556) (w 0x392c78481ed0d36 0x58c39b80b08e7f 0xcec2c18431001e 0x149c5608585093a))) (q (q (w 0x1b74370899d08a6 0x1a8416c8a4313ce 0xc746498ed10d3e 0x2c61d582fb1216) (w 0xcec676800b02bd 0x1a6c44583171392 0x2b044d7840d084e 0x7741d5851305f6)) (q (w 0x222a0afc8190162 0xa442958535145e 0x1b74370876b0bae 0x20640af869913ce) (w 0x2c40ee81bb0756 0x175c6c7415f90fa 0x1a022c1c9e70dc2 0x1ccc159862109ae))))) (q (q (q (q (w 0x10b409d89b108d6 0x2b0418b85d70baa 0x1acc4dd84530a4e 0x57c2c186990d36) (w 0x2c61d580b103c2 0x17642f081e50bd5 0x4ee66e86410d2e 0x57e1d6864f1361)) (q (w 0xf4a0f0c3510d01 0xa8411245d58656 0xc0ce45d7855a 0x1c1c38181010e6a) (w 0xb9c3c8835d06c6 0xc1418381cb05ca 0x7ac04940038586 0x2ec2080c1430282))) (q (q (w 0x29d20e5c0090a7e 0x1a1a383c1dd064a 0x186415b86f506a2 0x2940f3461989a6) (w 0x10ee319843a8deb 0x1cce36f87870db9 0x39e206ec0dd0ec5 0x41c06e4745810e)) (q (w 0x38f45ad800e81bb 0x1dae5278a828ec7 0xe4e28983930de5 0x1d2a3bac09910fd) (w 0x68c10547879dc6 0x76c091831a8f17 0x3a8401c8ba88f23 0x391c3ef812b058e)))) (q (q (q (w 0x1eb6509806d0326 0x1f2e4518c6f114d 0x79a3ebc3651f1d 0xb645a283170752) (w 0x24c03e800f123a 0x1f608a81450112 0x7e23efc0ef1405 0x62c67747ed9a2e)) (q (w 0x200e1c189e68fff 0x18c43488bed0dc1 0x1c5e0e2871716be 0x279a40dc279041d) (w 0x21c796481d82b2 0x4440ed8f089077 0x1bac15b894e8223 0x6ac50548459266))) (q (q (w 0x21261338599108f 0x212e03d893311dd 0x6e411282d70d75 0x84c05682a9053a) (w 0x2a3a0dcc5ed03ba 0x69c17c46bb880e 0x13ec4a5485781c2 0x141e0ee850690b3)) (q (w 0x2b0a3dfc7bf1151 0x50c0a3885b80f6 0x8540f480ac828f 0xc64015821283d3) (w 0x754112402b8636 0x27644b582d70636 0x22fe1568214911f 0x31fa46fc4711bf5)))))))) (q (q (q (q (q (q (q (w 0xa7411248e98352 0x181c12d89aa91d7 0xb640f648ef84fe 0xaa4043878a83db) (w 0x1a8416c899d001e 0x1c1c08881dd0d3e 0x6448f478b9266 0x1f0c77a8b9291eb)) (q (w 0xd842d847c38c06 0x146a2d8c91f1186 0x198247ec51d091e 0x2fd2483ca4d139a) (w 0x1a7c10385db0bda 0x87c111864f0d36 0x1e2c383811103ba 0x41c0f6478b8736))) (q (q (w 0x82436a800e83db 0x1b6a104c07b010e 0x169a338c6710cf6 0x16e233dc35f06ce) (w 0x16642f181bb1756 0x1cb40b946db84fa 0x150459841738e96 0x1506047832305a2)) (q (w 0x2b20b9c35f02e5 0x994106472d8056 0x143e94913862a 0x24760308ea4800b) (w 0x65e30781970b51 0x229c43a88d51149 0x1b3e24c86ce8c1f 0xadc492c39f0ba9)))) (q (q (q (w 0x27a40ea841c9263 0x152c295441d86ee 0x32c249bc437179a 0x165436389711072) (w 0x254e17d8be89277 0x10411281a10429 0x3914007404183ae 0x4e603d80870272)) (q (w 0x75e49980930ef1 0x3c0dd87df1075 0x1de62998df70416 0x19162f581d90c89) (w 0x33c23efc1c513c9 0x2d4c43844298852 0x186c15686869077 0x6a42de487186a2))) (q (q (w 0x33e4697495586a2 0x1f74493800e92cf 0x17fe16c85fe8fbb 0xd3c224860503c5) (w 0x165420984cd1892 0xd3e2f1867c83c7 0x190450389b904c5 0x193c1548224899b)) (q (w 0x1b7436f83d70d6a 0x249e0c48a348cfb 0x193c11281a513dd 0x20cc36f86b508d6) (w 0xaba4c5c5990dba 0x101456b42af8312 0xf1a0d8c6270362 0xa6c2c583550662))))) (q (q (q (q (w 0x13944b38cf9093a 0x259a198c4f30a5e 0x14bc27286df093a 0x248c235435589e6) (w 0x61c0f68a810ec6 0x11341cd853d064e 0x101614d850a878f 0x33aa313cc1514b9)) (q (w 0x219a3b1c7070d36 0x248e43088690c2e 0x209441686171055 0x2c3c1ad82108c2f) (w 0x186c2de83dd004e 0x21844918351034a 0x21860658a5c8b7b 0x18c407788cd0a59))) (q (q (w 0x38343ef830b081a 0x1041064923838a 0x20dc5168ce28083 0x19042a185eb056e) (w 0x267e025852c906f 0x1904466813b0bc2 0x1a0a09dccdd0d2e 0x11ac466c4d30c42)) (q (w 0x14b24d5c13b085a 0x6c4007812308f6 0x10fc3108b331a5a 0x29ec08d86990d36) (w 0xe6c065846b09a6 0x29c37a411b889a 0x13bc7698cb4889b 0x162a37ac8b70d26)))) (q (q (q (w 0x11f405c49b98a76 0x9d433382790182 0x6ec53940b98c62 0x1a7c34e85930d86) (w 0x6942db447d822a 0x125a312c6250d87 0x21c007449785b2 0x90c10a49c380f6)) (q (w 0x1ab44d649c9847a 0xc424eac81f0dee 0x3074508879118ca 0x1bdc35683ab1216) (w 0x17f23c8c329022a 0x1b32015c02b0346 0x125c01582150472 0x11f444789c90d5a))) (q (q (w 0x1e4419481150dee 0x207c4ea882d0272 0x6844ed4139848a 0x76c03b820a88fb) (w 0x17f61d58bde892f 0xc323c8c7051d25 0x11ec49b430d8a9a 0x284429586a1093a)) (q (w 0x152c35683ab0a4e 0x4e440f86f70242 0x31f42b0830c9393 0x5b444f8881111a) (w 0x27563f48b58861b 0x21fc63e84130ade 0xc3400b8af1017a 0x71c379816d0d72)))))) (q (q (q (q (q (w 0x27245e9863b038f 0x214209cc1390dee 0x48e19081db0246 0xc36190837d08f9) (w 0x76c58383df05e5 0x25ac18a81d51332 0xc84168830d111e 0x4e637b881f0272)) (q (w 0xca422042f39eae 0xbcc09c824107bf 0x1ce43488d548483 0xbce4a1874f190e) (w 0x4e412083df10c9 0xf7e55186ca8483 0x26a223ecab1103d 0x207c09c863b8756))) (q (q (w 0x1ce62b1888c8d97 0x104c6ba8ddd13e1 0x5c43f880d1126 0x71c5f388310e72) (w 0x90436584fd0c86 0xc8435683de838f 0xf7e79084628483 0x1daa39cc321187d)) (q (w 0xc5407784130376 0x243443f8893111a 0x20c427e85630756 0xc8416882410d96) (w 0x4e609c881f038e 0x16543d1835d1185 0x2f84319843b0916 0x158463e854d0692)))) (q (q (q (w 0x71e41782c318a2 0x208a120c5f7041d 0xe5a0e3c82d038e 0x16541f282df1072) (w 0xd261618c510006 0xd2445881ff1e15 0xaac2ce824083ff 0x1fc46288003011a)) (q (w 0xd740c581ff110e 0x89c0dd88c3123e 0xe0c48289a7093e 0x71c0b3816f17be) (w 0x144c1618125021e 0x23641286ad0d72 0x20820e3c22b1e65 0x225a046c139011a))) (q (q (w 0x2344108b8919f6 0x133c225408d8272 0x247c281801309d6 0x23441441ff91ea) (w 0x6a42fb408d848a 0x300a115c20b0426 0x18043d18723070a 0x124c24583e50cc2)) (q (w 0x2dc2a688f9188a 0x12d400b856118fa 0x3c2e187e68483 0x24141be885701b6) (w 0x1ab407e810f17be 0x241415582e08693 0x59c087834917be 0x20c43568da90482))))) (q (q (q (q (w 0x5c4138563105e 0x4e404688251046 0x294a046c8291042 0x9a45f1812906c6) (w 0x202c62888c302da 0x2e2170c2c3110e 0x2e63708bdf140a 0x1cd21a4cb3b0f21)) (q (w 0x20c21cbc9570dde 0x23412581390482 0x122e4118563105e 0x1e8c4a1848f11d9) (w 0x18c43308eff08ee 0xe0c1c283870dc2 0x1fa447c44fd8a9a 0x14ac300840d0876))) (q (q (w 0x4a41ad80ef0d9a 0x12d428984fd189e 0x1ab40b68c7d0a9a 0x104c05e89d48b87) (w 0x153444b85c3111a 0x35b22e1c16d18fa 0x10ec2f386bf0f06 0x2ac47c8f41091e)) (q (w 0x170c35c85650dee 0x22540b68c7d0a9a 0x122c43f880d1126 0x2084046854b0272) (w 0x34246318524811b 0x4e636e86df0d32 0x24ea046c08d1051 0x2e845c4448b8ab6)))) (q (q (q (w 0x122a2f3c08d0b87 0x3684001448b87ca 0xe16188ab18a2 0x20b2365cf1b1081) (w 0x1ae432b85611276 0x1b8c001855b07ca 0x49404680170d96 0x2344118c110bce)) (q (w 0x310423540039712 0x11a63718b2508d2 0x34f42b0848b0b3d 0x1ae4234889d1102) (w 0x5c2a5808d0cae 0x1e7c52940038006 0x5b40478806811b 0x255426282ee88d3))) (q (q (w 0x2e22177c3510666 0x67a001c8250006 0x13841df83bb045a 0x1d62245c4630f1e) (w 0x1cf412882990f0e 0x13160b68d5f137a 0xe41480031041 0x1b9430f8aef12f9)) (q (w 0x3a222cfc8310a6e 0x4343c645e78652 0xd1c00146cb935a 0x14840ff8df88d9b) (w 0x20bc48f88c304d2 0x1b3441682c318a2 0x1b3631588308a43 0x182c3488f2b05e5))))))) (q (q (q (q (q (q (w 0x157c77185af05ca 0x18dc33346ef86ca 0x1d4438184a90502 0xba4118819d0e6a) (w 0x31c42b382690b5e 0x18de1b2855f1162 0x1bbc17982810fc1 0x1c2c17485670462)) (q (w 0x157c4178ee30b5e 0x18dc1b28c1706ca 0xbce2908365182e 0x20821c4cb910711) (w 0x2982179c82305e6 0x9e436480bf18ba 0xee44cc81670f32 0x9d4139849b0776))) (q (q (w 0x187c7a38dd70706 0x200441886e50d5a 0x1b1c233882a817f 0x1b9435686c90c02) (w 0x167c05f835b1062 0xbcc00186cd105a 0x239c4268588817f 0x15dc57f88d90dae)) (q (w 0xc17980fd0a6e 0x1a64550852c84e7 0x1a233cbdf02c6 0x49c393844b07ce) (w 0xd2c32f83070296 0x157c3548f710592 0x104416740079676 0x199a0a5cde30e9e)))) (q (q (q (w 0x157c74c8c430952 0x171418442cf8ace 0x182c34682ed0cc6 0xe141c182cf137e) (w 0x12a40a542ed870e 0x1a2c21d88bc8297 0x26fc30580f501e2 0xe142af82cf05da)) (q (w 0x196c42142cf870e 0x310a003cf71000e 0xeec77d80070296 0x1e1dc82811676) (w 0xb3c23383b5139d 0x1ce440f80070706 0x20bc4c487e702fe 0x207a003c801105a))) (q (q (w 0x213c3a7414b8e72 0x1d3a167c3870766 0x3082176c0b705fa 0xedc17ec6bf0abe) (w 0xd7c1678b3b05da 0x20bc0a5882d06ce 0xc1398801000e 0x208412280bf05e6)) (q (w 0x1b2a003c8251046 0x1ba422f40bf82f6 0x8941a9897684e7 0xa2c139864908d6) (w 0x9ce7a38dd7164a 0x20c2145c6e910c1 0x134c1b842ed9822 0x14dc4f98af308d6))))) (q (q (q (q (w 0x200400180070dd2 0x1c66b83c085e7 0x91441182f30006 0x1e37482168007) (w 0x2082179c25b0399 0x2d4c41840038006 0xd2e52c8003060f 0x21b21a9c39f0271)) (q (w 0x1bb41cf8f470c76 0x1bb431d881e86e3 0x230c16183968783 0x23aa1cbc1ff123e) (w 0x1b741eb86b50552 0xf5e1ad8979073e 0xf9e37688011186 0xf041f3832b15f5))) (q (q (w 0x208c001834b0796 0xf9e4a382728783 0xe6c43086190c2d 0x2f5c37688310b7a) (w 0xc1a583c107ce 0x230c1ad8d7687cf 0xd2c1e082b707ce 0xddc49243e78006)) (q (w 0x126e00182b70dda 0x2f5c24d83e70685 0xc1a583c10cae 0x38ec4dd8aa68007) (w 0xf4413c82a9053a 0x23d449a8b0c8697 0x159435f87ae8783 0x1a6429243e78aba)))) (q (q (q (w 0xe00188248937 0x1972290c6ed0c75 0x2eba001c8250006 0x2f4648844908e6) (w 0x2cb22cfc413096a 0x158c41886ad1b52 0x14e404985e70b7b 0x20844148003105e)) (q (w 0xac16c8c1c8c2f 0x185c1e182ad0266 0x4542f3807d111e 0x14e4049881f0652) (w 0x134439b402b8006 0x35ec48280ed04e2 0x34c45ef8bb509f6 0x43c75688d70202))) (q (q (w 0x158c41886ad159e 0x1f617d80030a72 0x208403e85bd105d 0x2872015c8290056) (w 0x2d946988bb5055a 0xf0c29c810f1d5a 0xc2b188310dc6 0x2b32015c8290056)) (q (w 0x24542e686670912 0x353a03ecb2b0762 0x18ec5c340ed852a 0x1f474941018dee) (w 0xb94281855b0e26 0x3b416384ed00e6 0x25ec0198631164e 0x1e7c1348a110ac2)))))) (q (q (q (q (q (w 0x20bc125882d025e 0x1ab4400881f18ae 0x2084289843d0202 0x1f6414802b0006) (w 0x254a099cb9f1061 0x20a2244c6571802 0x374203ec07d0b86 0xb0c6aa859517c2)) (q (w 0x134405b88b089a3 0x1cd4384879f0e9e 0x19d401980f11636 0x2f8c134812f0252) (w 0x1eea268c80102da 0xcc07882150e0a 0x4a43cf818b00a6 0x5b45f1891f025e))) (q (q (w 0xcd426883c31002 0x1346001882105f6 0x20a22decaed0251 0xae015807d09a2) (w 0x67203ec7d11185 0x8c42d283f30e8e 0x305c1748b0f0ace 0x20c4118c3650b5e)) (q (w 0x33521f9c519087a 0xfcc01544d18dd2 0x18ea015c8210006 0xac41243f38dee) (w 0x3b8c63385ae8057 0xeec12885650a33 0xd940b6873d1b9a 0x2094015865c8b87)))) (q (q (q (w 0xb941668b2a8057 0x1d5c14c42cd9dc6 0x2c1c0ea89988b9b 0x27644b58bcf062a) (w 0xc361688321061a 0x68445f45e7903e 0x52e015814a8c2f 0x3ab446b818310b1)) (q (w 0x3f429c8421021e 0x108601580030307 0x18664b883ed0401 0x187e09780130401) (w 0x14b45db89411295 0x140c39184e70c46 0x8040778011002a 0x188e21e812f0252))) (q (q (w 0xa7c3708bcb041d 0x2443118999075a 0x20ac3f385f10352 0x1ab46d4824b1002) (w 0x200430f86188c47 0xc21e86230496 0xac3568da90842 0x20b441488310296)) (q (w 0x3044417414b94b2 0x60c40b44219062 0x10862b184208307 0x4a414c805d1635) (w 0x1d3c3818757025e 0xeec1df8385045a 0x54009897080bb 0x1d3c09781291636))))) (q (q (w 0x245402e836706be 0x1084414405d8b2a 0x1c8a0a5c02b0296 0x156c47c849316de) (w 0xa661f58dfc845b 0x52e32e814b1041 0x363a1f5c95d0005 0x5ec21944218852)) (w 0x52c001880101fa 0x4298056 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,126458065911848),(2,2213848004917117214724),(3,16980517089),(5,127008962437172),(11,712789),(13,8322342999),(14,132506520821961),(15,4868350302393597628638938247872644),(19,116561655931021),(20,71636529450414700315607172),(21,1035944475413094440),(22,12953264180),(24,125908377215129),(26,30831297996714905113403396),(27,153825742628470310993020911248502264242180),(29,972894629782560820),(32,574460400068223070638363279400),(36,7859218300090709098629),(40,508963388110790697),(42,508946894765039623),(43,2535516621670294589960551026393113),(45,65288783381669163500634128),(46,2535578530158825118318789426151449),(56,72543814219048257260617760),(59,79723788034088),(60,70126220870269782511984775),(61,84121834545192),(62,138542827626549),(63,110510113611816),(65,79723788017704),(66,8412152194057900466201),(67,84121834528808),(69,110510113595432),(70,140207136325408345824607949597817002188804),(71,100609676443681),(72,110510650499112),(73,110511187370024),(74,7969898769482849132679),(75,309514329482564497871313354756),(76,16980287575),(77,10805051408),(81,62871669612198455084646532),(85,9445196884334564794393),(86,8560118003803140194344),(87,8449577176790337634356),(88,76170849999863177102409852),(89,2988701341749629755430),(90,752686888506613150203798364169),(91,508942495712141344),(92,2787919859108420627417884538058589359327936537),(93,8892375605649576943809),(94,508963389251969103),(95,8855473107002287644825),(98,77380144857964063808282807),(99,1031427681042202664),(101,132506252337342),(102,8264825971334438920200),(103,65289853423427077526134885),(105,71939646596776401702412313),(106,100067571884085),(107,1139534965237276850),(108,959351393092788276),(109,846777895284269108),(110,65289853441460719838240915),(111,117107988783156),(112,84122639835188),(114,117108257234996),(115,117107988668468),(116,123617277034373528068292625),(117,47832446869511),(118,508967237542486033),(126,101715093651496),(127,1135007169977425956),(128,623994323614118260801031282742),(132,8892375605640985763865),(133,34155881069802362142638084),(136,869295343665209384),(139,1153045214095024288),(141,4888630234908134201198367970033705),(142,1035928523971657761),(145,968374534258720808),(152,633900866870243242868195467296),(153,16174735484),(154,860287595594170409),(155,8523364146484884848772),(156,9445768912415271485630),(157,77380144826429519896690862),(163,65289853400915678338400296),(165,8486511196784042876968),(168,68726389776461),(169,1153045214296473801),(171,139103322202328),(173,7932969250889076621465),(175,1080990919195885743),(176,65893467769502801541128334),(185,2535538904591296874710678026518544),(193,594280740024615609925475041304),(202,1040435979809603719),(203,563005485335617581),(207,1819489987813892140),(208,95118829191208),(209,95118829854760),(210,125905692565544),(211,90718635196456),(212,125905154768936),(213,125905155432488),(214,95118829854772),(215,125905692565556),(216,1130529414310109317),(217,9335025397028340965575),(218,70126147164355527891656745),(219,1026915284114505769),(220,4685801179857093708947682840977448),(223,59380405968901),(224,55617339895198896143892503),(225,1139534413132390452),(227,62127776178221),(229,574473699359210129510244614277),(230,17531416839961858464342022),(231,10847144907794660253705),(232,4169459592355054501933),(233,71335183677961896652873934),(234,100617059360808),(235,968384433756512296),(236,127005338427432),(237,100616522227752),(238,127005875298344),(239,127004801294376),(240,72846562344935913623519272),(241,309518863544778468921860079641),(242,819750800901324841),(243,1035923583015108649),(244,574473698252265853157117050920),(245,864792845494951977),(246,106115154256019),(247,436900845800923153),(254,1071983718196297894),(255,37480869755060266966884357),(256,21762694075073012154105860),(257,128104313167912),(258,71939646596776408280121521),(259,8523413684433733386406),(260,8597011484801921089576),(261,6789194543930004275240),(262,8560118009300832780328),(263,8560081975006121230376),(264,72846488364282292471103628),(265,8560118009300832550952),(266,8560118009300698333224),(267,2097405),(268,13429792697190585901097),(269,37936372719621),(270,68726724984883),(277,4868347817747552351949180765634600),(278,5131915129334377420594839789633612),(280,4612068863982495506472),(281,21460573363691889757585447),(283,2535581005433112604693168501653545),(285,1080973871396167761),(287,75868655501516755722420398),(288,5131756673009348846876508260065312),(290,1753300),(292,69219341984059481622904965),(293,123155503390753),(297,968389381893333000),(300,3800461672582050406425),(302,30239925592079),(305,9261337509272361509036),(306,12819341489),(307,128108608659496),(308,4362559541),(312,65289927079802283383455878),(313,1139543211977138364),(314,131957436235919),(318,132506655170726),(321,980482665629869768148489871384),(323,8301994210395209080857),(325,132506252312766),(332,508962289807433805),(333,117107988676660),(334,106114751782952),(335,97318524297256),(336,132503030849576),(337,106115355779217),(338,139102583701558),(339,132503634845841),(340,106114751766568),(341,97318390079528),(342,132503030833192),(343,77379554359468629777588276),(346,106114751537192),(347,132504104607784),(348,132503030603816),(350,436900846203306001),(351,12953329760),(357,2287643987311497232388),(358,37782732175996111374688300),(359,180758893104798762613562769433),(360,12282388532),(361,12550823988),(362,12013690932),(365,1139534964633067667),(366,837769598262722613),(367,55531041890309),(368,569512869970502745070672207925),(369,8560320643241081315381),(373,103916265431092),(374,16174252084),(375,1085493417431433256),(376,846777896962129972),(377,33549831559837081724575750),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(382,309519165776161300690457985068),(383,8560329705974398378119),(384,1071983716048068679),(387,1581180),(390,1139528915506069544),(391,626470203914094998882981716151),(392,968382783818195111),(399,106115288719412),(400,101717106917416),(401,101717107744820),(402,106115288719400),(404,101717107744808),(405,106115287646248),(406,279807093454676733519636996149),(407,1080995317645107374),(408,5192866378962909316108220856991796),(409,8560320698773867495464),(410,864792845495762997),(411,833265996822650921),(412,864792845495762985),(413,864792843481686057),(416,37479061866044756433608726),(417,123708011053128),(418,3800421132488084480022),(419,15100510262),(420,2292073236158125441925010654543876),(421,3914975527546003480671046787997736),(422,16174932161),(423,77380144857963515462033613),(424,132506789388328),(425,9445768912415271485633),(426,77379738971038301529112766),(427,8449626711987856973876),(428,2535578528042614710253070301274137),(437,563009333827764284),(440,8855450583507196149814),(441,65289853400915678338400390),(442,139100906020916),(443,106115557072948),(444,8560320698773867520053),(445,9445813947860111515798),(446,139100905906228),(447,1040455223410835657),(452,2361467000100808409132),(453,174826644299830),(454,2535556245424471096719006157414425),(455,436896996973273113),(456,132505782591689),(457,1139494275454263349),(459,20605326094565108893022676701401120793),(460,1040437629076815912),(462,138551284441263),(464,828762946817654836),(465,83567782993952),(466,1130527215958171846),(467,1040432681274720431),(480,4169401049958079438853),(481,132506789158952),(482,12952436760),(483,1013427027100229785),(484,81922609545268),(485,123709488111769),(486,77681158625073229311574068),(491,9445602200603641315353),(492,77378373754333265394868369),(495,34155475169369098644045873),(497,1035947224730230935),(499,309519165776215354331548303404),(501,76473413563732299668422696),(503,3800421132488487018521),(504,8449568153646620778548),(505,9298240000219915223223),(508,1085493419445952713),(512,1013423728363749521),(514,972894631594344500),(525,463918594066161671),(526,869298644212678696),(527,436896997912944648),(528,1013428125940523060),(529,127007486189713),(530,100061396860953),(532,69521167682661552476192792),(533,123709488275657),(541,508966138433626185),(543,132506252140716),(544,140749837885593),(550,1035919733248090153),(551,7859258841836291145780),(552,574473397201542205999301558324),(553,1013428127752708249),(554,35738289020960),(555,70125630542932577147363368),(556,574474001738252496559116836999),(559,1153060609002537133),(560,123709488177297),(561,224306412503116),(563,72544035647535540675543190),(564,5608247083309310836769),(573,896320791733747847),(574,10268098612),(577,138554573168781),(578,1085491218207932468),(580,1085473075594494016),(581,20771236200172730741745051834108985376),(582,62129655373872),(586,123705863905296),(587,55617340003327623834951720),(589,138003206561990),(591,34088551882759),(592,968387732090126486),(599,463922444504342535),(607,140753663090860),(608,51682885181459),(609,1126024165750628404),(610,309518863323255391756847620112),(612,123709689569425),(614,77380513806356338425209040),(615,558508482241372233),(616,132506252402889),(618,16980385975),(623,1085491219684073617),(624,1842040971433844782),(625,1080987069898621072),(626,123709488275654),(628,70126147164364874680680500),(634,55529901105197),(638,5070909444198615241573395585294391),(639,1031386441974095889),(642,3726625152293264719880),(643,69823399006939383589814312),(646,1130522268021588116),(650,4058747614811174461495),(652,309518863433985402392948359212),(655,255033179546553311831286497284),(656,1080987620057030839),(657,64987548226606215304986790),(660,123709018415257),(672,453132300403244411548143616041),(673,132506655138011),(674,436884902009708561),(679,436889300391763993),(680,842274297670369446),(681,255041945181172799619350069264),(682,10200809494),(683,562985690569318417),(692,432395047888601164),(697,192420978090062),(698,192420910907470),(705,5111786259963262684464281174728857),(712,7932775547170254880841),(715,213861857525859),(719,34155954870291106070339609),(720,216195324652363781),(721,55531981676597),(723,17531453724441157293981700),(725,936862535235256431),(727,68726725025845),(728,37782141844153106822406162),(730,8560329705973257527336),(734,1787959292192882713),(737,37783064384042966062637081),(742,117269936793993214347771920),(744,1842012383460196377),(746,77378373754336014173110312),(747,132503634845736),(755,1139528906849026088),(757,132506789404712),(758,128108608430120),(759,623994323614014656020375576624),(760,128108474212392),(761,1080992018976014377),(762,1080992019110232105),(764,1080992019110461481),(765,7932955736241568268441),(766,9224453027221464154262),(767,475424290046519946943859703848),(770,56630687965263),(771,563012083211083824),(774,959370087005102132),(775,1008867896028037184),(777,126449676263495),(779,72846340749789057327202344),(782,563009883583717429),(786,9335097462319832473640),(787,140752992174270),(789,2072790),(791,9298244508218461790415),(797,140753596244151),(801,117661972824128),(802,1085494518957334568),(805,64987510797125380663877640),(808,247725470450524196),(809,1040457421494190213),(810,8855473096557329760428),(812,68726255165476),(814,1753173),(818,4169450593401734242312),(821,563012082606809141),(822,68723839295541),(824,1126032413631692977),(826,1751930493294796804),(827,562985691509088288),(828,636374026570292702559656312968),(829,309504657116664303963546468356),(830,77379775720397515298963496),(831,1040450275608043652),(842,70126220951341722898841734),(853,279807093639166696103831240745),(855,8892199938864890191880),(856,1040457422434017446),(859,9298185902041758228518),(861,8449577176787116400692),(862,27381424189),(865,8707908163813707718696),(870,1753212),(871,9445818463005751959728),(872,1157556511042060466),(874,828752501658509364),(876,118780651418715173846827012),(877,8892371100949161517064),(888,41875043060714529135231781733851799577),(889,139103657705574),(890,2089320948200522316165638569402393),(892,213856219611140),(893,15973703870),(894,216055242866692),(895,218254266122244),(896,653661659850430338636724617220),(897,213858904293420),(898,222652312633348),(899,1040437629077045288),(900,224851335888900),(901,563012082606973001),(902,21761550277852453192908804),(904,8781690626611434561671),(905,3318025),(906,3350793),(907,1125956536389525545),(908,1040450275608486089),(910,1085471975814823988),(911,436889300727177233),(912,1044962122311327951),(913,16980476092),(914,12953026612),(916,3350811),(918,70124486763717618589302824),(920,88859848194340626935234600),(921,140752992059564),(923,7674624745369370665000),(924,118209781334056),(926,562985691106353184),(927,69823399051995723915796630),(929,3252519),(930,68009936535594184767217704),(932,3350823),(933,216057927548972),(934,132506655170695),(935,217707194990636),(936,213861052039244),(937,222105241501740),(938,224854020571180),(942,3350833),(943,216060075294796),(944,558499136392511564),(945,1040455221934219304),(946,562979093835259945),(948,56629546967087),(950,2990397),(951,3187007),(952,118761551454356),(953,9298023808193461969043),(954,1139520662726672456),(955,1837537373954097228),(956,292678229979794023500957958566930932998184),(958,16778125366),(959,3252549),(960,16980123831),(961,3318085),(962,97926681115942210632744964),(964,3252551),(965,8523359638489224388648),(967,222657145061452),(969,217709342736460),(970,100615448477828),(971,16980435169),(974,463909248217456662),(977,37480722248663321169739820),(980,3318109),(981,508967237811183693),(982,30528070413127668145135641),(985,3006815),(986,3318111),(987,1031448024424554697),(988,1040449724912705686),(990,563012082606710825),(991,123153624596567),(993,37783101282016571033034798),(995,3285357),(996,463926289976598566),(997,72543961901050404488642620),(999,2271904725501417404109033662783506),(1001,2213848004917117108228),(1003,563005483121025065),(1004,2213848004917117394950),(1005,4624924240484863780117827237871668),(1006,72846230253995293899169938),(1007,495452588020785193),(1008,562985691710398512),(1009,6107619398),(1012,5167980614),(1013,2072817),(1014,534838459649448171789720297510),(1017,127008023060633),(1020,2028481149447986733830678185058374),(1022,1787959291387576345),(1023,851271047671849061),(1025,9298285040065083605055),(1026,4612194985665198825513),(1037,8560036937908456136744),(1038,76171551048213164893413527),(1049,17181663422),(1050,65289853238766847614820412),(1051,9445818460258180800552),(1053,139102448681024),(1054,70125999554385140944257157),(1055,1013430326977044532),(1056,139104396026044),(1058,132504104411176),(1059,8560320698775009009704),(1060,1040457422299242536),(1061,534848433287459985336807456808),(1065,423386199030833174),(1066,123709487784083),(1067,6936804518167793008680),(1069,959350843269783592),(1080,9445818459157528158248),(1095,828762948294066216),(1096,1842020079102066713),(1115,463922444504809545),(1116,463924093772251215),(1117,562985690569449504),(1120,118209782366374),(1121,4026982453),(1122,15053106176229332672544),(1123,463922444504735766),(1124,1071984270166614182),(1125,47832447057945),(1126,77380144857960215316136109),(1127,51682885394454),(1128,15101198529),(1129,34088551882774),(1130,16175128769),(1131,118761685926041),(1132,123709488152729),(1133,10268893316),(1134,463909248687333417),(1135,432397797070348366),(1136,132506252386505),(1137,959382182505267252),(1138,15100993660),(1139,123708950913159),(1140,8449437548705657290792),(1143,4612194980714175127593),(1144,67625804152854),(1145,1787976884513071108),(1146,37936842579973),(1147,27203930345656096844718084),(1148,427891448395448396),(1149,4169450601101000327247),(1150,47834259382294),(1151,26297014611005739035049988),(1152,15101264065),(1153,76171182117838041390915780),(1154,1564844),(1155,2535581007550097924652413114236969),(1156,977365238222078024),(1157,101167352037526),(1158,101167352135830),(1159,106115154108468),(1160,7859159753297231028276),(1161,574461306762619314506298589224),(1162,463926291318824992),(1163,833201119059836952),(1164,55530505183240),(1165,4169459609948582846505),(1166,238717171281371141),(1167,3691421732),(1168,391851654649405462),(1169,9445701296288185114665),(1171,9445746381770670088244),(1172,118761551339653),(1173,7969822186296669438016),(1174,8892262976621531725960),(1175,84122639433780),(1176,9445818439364975689768),(1177,106115288473640),(1179,569520125850201148867090759814),(1180,4169428067157797052452),(1182,4612194960923569856553),(1183,139104999669869),(1185,3320765255823988736044),(1186,1126032410477519020),(1188,959370087072161844),(1189,968384434159108228),(1190,9445872477611091984436),(1191,1153027619828400281),(1192,118211795427380),(1196,5192891139275221143035983352750153),(1197,562985691240636452),(1198,9335133491666540486857),(1199,277329702366427932968436203593),(1200,9445818463007429754929),(1201,8560262140434176327816),(1202,105015844151461),(1203,8486475169637500305608),(1204,100617327526020),(1205,12819292332),(1206,76473781971612892796526625),(1207,3800358072196287201305),(1209,64987510797125381267914777),(1210,436896997912944672),(1213,46732801024005),(1215,1130509071935504436),(1216,8302007711856162185364),(1217,100615582834820),(1218,7969898747490334834833),(1219,59927746158624),(1220,508942496047505425),(1221,77379812785043890243092520),(1222,959367336950964276),(1223,17181941998),(1224,900803498021822473),(1225,15973638334),(1226,2140029502323630850052),(1227,76171182117838041390874820),(1228,139100905914420),(1229,328793011515498503),(1230,1017928976788996268),(1231,968389381894496391),(1232,563012082606768164),(1233,9335097462319832735945),(1234,9335097462319832735908),(1235,34088551882790),(1237,348489191548199489154535333897286492471469),(1238,9224453027221464154265),(1239,75566387090065758589608086),(1240,1080994767486582974),(1241,1026867449184034857),(1242,564561111289226873199609421888),(1243,633898146676441616215547707565),(1244,1153045213960806560),(1245,16845750444),(1246,562985691106377760),(1247,563017031214440493),(1248,277318216169031397509389680656),(1249,84122438541352),(1250,8855464086055177527368),(1251,3579060193706555678737),(1253,283758665985785895),(1254,4095636594410358423596),(1255,10133700633),(1256,8412616117598292582454),(1257,2361457991252017774614),(1259,508963389318750249),(1260,828762948696899734),(1261,846777897297674292),(1262,118211795820727),(1264,4169401049959085973529),(1265,508960089106333764),(1267,9298285040065083605182),(1268,106115557081140),(1269,454910296977907782),(1270,97926681115946059326627910),(1274,828760199582089268),(1276,1031441426146295955),(1277,105559626096665),(1279,70126147164364328548991125),(1280,3557171245),(1281,30240126844950),(1284,594282553966873517552186196101),(1286,1751935993403334700),(1288,16779165879),(1289,3726571094801937383449),(1290,118761685925911),(1291,6789226060324524228661),(1292,1126024165952250003),(1293,1949883),(1294,77380144830927622167199917),(1295,118211795673241),(1296,563017031214342189),(1297,113260906021007),(1299,1031443076219510932),(1300,140752589553697),(1302,9445818464106941358256),(1303,328789163828887577),(1305,9445858997602965266648),(1307,139101174472756),(1308,508946894765105169),(1309,8892267488468502978696),(1310,62127776063527),(1311,127008090284164),(1312,120411020517574),(1313,16779108527),(1314,140754267152567),(1315,968379483134885942),(1317,14295203927),(1318,563012081197359145),(1320,8892371100950370779329),(1322,2068956826090948387987620001529860),(1323,83572884037685),(1324,15033409621),(1325,563017031214735420),(1326,140751314452670),(1327,571996608583481896766594908208),(1329,508946894630887441),(1331,1153027619828146228),(1332,77380144655277889710121120),(1333,37783101264014815430705177),(1334,463926292795432998),(1335,40135865606151),(1336,1153045213625131161),(1339,123709488275606),(1341,137454054547639),(1342,1153045214095122592),(1345,463918595878494230),(1346,1044962122310688903),(1347,7969952822025031721012),(1349,508963389318815791),(1350,1022418281489924148),(1352,2292164853695851285129792976248857),(1354,508929300431577105),(1355,508966136420106257),(1356,140753596367067),(1358,495452589698654246),(1359,88859811125186252303917062),(1360,126457260597391),(1362,1085494519158644788),(1363,16778772591),(1364,8523368657784918974599),(1365,17181819099),(1366,279805279438555332391464910852),(1368,12282175540),(1369,936832844864520327),(1370,463922444773285961),(1371,16778911919),(1372,27203708975713964955967520),(1373,116558434312327),(1374,8855337958878606925848),(1375,1153059506068365489),(1376,118211594469559),(1377,117108257235078),(1378,132506655170758),(1380,869295895434543257),(1381,140753663148204),(1383,118761685852295),(1384,1787969185918369801),(1385,140753663484076),(1386,8892371100950370828488),(1387,1130533264211607716),(1388,1035888394213187625),(1389,17181294764),(1390,9298185943824139460677),(1392,4612194980715517452305),(1393,132506655137975),(1394,17180778559),(1396,1031444175731146949),(1402,117112149426308),(1405,15101075640),(1406,4612194980714980483113),(1407,10805780576),(1408,64380760554111020678324294),(1409,6493974569610130817105),(1411,846777896961876020),(1412,4612127419023585878035),(1413,3136320334185749331972),(1414,508960089106317320),(1416,31131979875570177766735876),(1417,563012082741321796),(1419,16980418753),(1420,4575067281746565644332),(1421,1787959290313760772),(1422,1837530776884428881),(1423,283757015711555592),(1424,4169401045560502591513),(1425,110511187443849),(1427,3173083187703512612868),(1428,9335178504565552709680),(1429,283758665985802284),(1430,10805780496),(1432,508942496047636512),(1434,37480722248671019093557292),(1435,30238717452307),(1437,34088551653395),(1438,118210453495860),(1439,594283460661062566146622013586),(1440,563012083210756144),(1441,77380144848955216427032752),(1444,72845455315073572302602373),(1446,118207634522244),(1447,14429642884),(1448,959377232287178900),(1449,2072769),(1450,15101255893),(1451,328798508603850769),(1452,558495837454975052),(1453,855785096552194183),(1454,968391031967522999),(1455,463924642386993193),(1456,17181819073),(1457,118211795869897),(1458,17181843628),(1459,118210855485512),(1460,3726625152843020312601),(1461,391843407506776071),(1462,16980123838),(1464,118211795386437),(1465,106115153920052),(1466,1044961022799487149),(1467,59927410679853),(1468,2072640),(1469,436889297707253777),(1470,79171347095577),(1471,40134926139417),(1472,968391031362158617),(1473,127008023158985),(1474,563012082607079492),(1476,16912228437),(1477,16913170529),(1478,1126006017298890832),(1479,360328107062009881),(1481,288265014660677676),(1482,288265014862004268),(1483,1031442526463230085),(1484,15973769406),(1486,132506654875838),(1489,118211594543239),(1491,436889300592959505),(1492,252556090025577527100190015492),(1494,1085473625686278304),(1497,3800421132487614603289),(1498,981902929958609095),(1500,53329065615377),(1501,118211795820694),(1502,68726255132717),(1503,16980517102),(1504,4612194960922965811241),(1505,1044962114592628775),(1506,8781695141208057897161),(1507,22542136057861),(1508,16980517054),(1509,1139542110049198132),(1510,118211795796118),(1511,118209782145156),(1512,4169324483266855952406),(1514,132504104698001),(1515,16174817452),(1516,56631425687559),(1518,59380540940324),(1519,9224453027221933916310),(1520,463924644199129120),(1521,247727118711201797),(1525,7969961818228297416807),(1527,1031444175261311109),(1528,59380540940356),(1529,9445196884334363467801),(1530,9224335917139552092294),(1532,968378385771675814),(1534,118761551192116),(1535,88861619117782906542817286),(1536,141295566585920),(1539,37782252659739282601525292),(1540,9445868005349290639462),(1541,959370085729984564),(1542,53332421566486),(1543,118211795779732),(1544,16980516916),(1545,274853519207739438184538759212),(1546,140752992198846),(1547,46733271146501),(1548,1153052362061701318),(1549,30226466282644251840389124),(1550,118209849516210),(1551,563012082606932016),(1552,34156139364753438983716908),(1554,1130504672546816052),(1555,118211593429015),(1556,8560329699925943435414),(1558,968391031362986036),(1560,802222928558244474498941788230),(1564,1153058959668330702),(1565,1153060608935772366),(1566,40133852315653),(1569,4612068867280560570412),(1570,436892599463739424),(1571,7969682573058819367045),(1572,563005485335814217),(1573,17181663415),(1574,1067478469435760772),(1575,436884902144081945),(1576,463906499438460975),(1577,20343112802309),(1578,2089231806845254059076751080964100),(1581,64383048373767856513400884),(1583,288265014861987879),(1584,563017030878896181),(1587,33853944789819433645621292),(1588,7268863942936511954996),(1590,7859141735599247138868),(1594,123709488251033),(1596,499934197147156524),(1598,508960090515644448),(1601,65289853518004870469296181),(1602,959382182505259060),(1603,508963389319012425),(1604,1031424930250530868),(1606,19345137678337171393970198),(1608,463918595744276548),(1611,1764728110280871985248071909056534),(1614,1139548160047677613),(1615,120410819035284),(1616,62266690256615718287179910),(1617,8892344059559316553780),(1618,8892375604550803234868),(1623,131403518713964),(1625,1842020078028251140),(1626,232759931426677612220204130308),(1627,7121298999747664085137),(1633,1126026915805282482),(1634,118761551708293),(1636,53330676228118),(1638,549493036112338997),(1639,140753663148207),(1640,9445818456959042035872),(1641,950360687451996212),(1642,1153054010859249865),(1643,16175079569),(1645,1044962122311262409),(1646,140754267545831),(1647,88512363937800),(1648,14430150809),(1651,32988905971753),(1652,124258908332084),(1653,16779059393),(1657,1040450275608510671),(1658,436884902143926289),(1659,1153045214162190481),(1660,118761685926023),(1661,68723839262773),(1662,127008023134343),(1663,118211594469529),(1665,118211795853513),(1666,118761551200403),(1667,61026586763311),(1669,4169324478868675223593),(1671,16980295893),(1680,1135039063399170237),(1682,508967236401635369),(1684,9445818460806728720560),(1686,1049465172316979241),(1688,120411020517526),(1690,65289410679070554162667655),(1692,100617260679318),(1701,55529028624425),(1705,62129655373895),(1710,7010586989211723513926),(1711,4612122903329531928601),(1712,423386197419933721),(1714,30225285519868054475153412),(1716,224307687710798),(1717,1085495069048881318),(1718,14905478154053365456928),(1719,88859848212345678522023942),(1722,34155954870293305093595161),(1724,1783487578738401321),(1725,119859586490514),(1726,123709689569481),(1728,423386197889835033),(1733,15089828479207433445385),(1734,3763527634444456624153),(1739,16980435137),(1747,508966136890007593),(1748,9335178463332792803345),(1749,17181425775),(1751,138003139313814),(1752,1071974922103275670),(1753,436889300593090577),(1760,34155954870289455863111705),(1761,138003005079700),(1762,140752589619353),(1766,436884902009765913),(1767,1837521980321603662),(1768,224306882322510),(1770,55528894382085),(1771,16980492513),(1772,463901001746030614),(1773,47833453633555),(1774,463918595274121235),(1776,33539064520742),(1777,56628540219439),(1779,495452590436966473),(1780,495452590638293065),(1781,47832447000584),(1785,508963389520404559),(1789,432397797070323788),(1791,508962288800735305),(1792,120410953269398),(1793,807160482324201356930176049158),(1795,47832447107091),(1796,1648378493358686247),(1797,8818399452329718177942),(1798,1152978134153748521),(1807,1040455223679312073),(1809,4027015221),(1810,124808865546388),(1815,463924642588205063),(1817,9298059812248247607377),(1818,1126020317459947667),(1821,508967237542551600),(1822,7969822202790015082632),(1823,436896997912944708),(1824,60480052158502),(1825,495452587550908438),(1828,14161494171),(1832,55531042127945),(1835,1783478785128718412),(1837,137454926880940),(1840,117111478493317),(1842,1071983720074371111),(1845,391853303446970393),(1847,3800484190580187258921),(1849,463904850171043881),(1850,463901001410486280),(1857,68010120926460533521105029),(1858,51682885427219),(1859,222855504012178968679329153063),(1862,4169401049959085973511),(1865,14905478154053499658272),(1867,1044962122512392367),(1870,968378385838825638),(1871,1842007985816510510),(1873,118761685827767),(1875,436884902143983641),(1879,463904850170945558),(1880,328789163828871193),(1881,1035941177416278183),(1884,4612194981816908029993),(1888,1040455223410622617),(1892,68723436593188),(1896,1130507972356915350),(1897,29140413915141),(1899,53331481927688),(1900,55531914502217),(1902,18610672678221916912980718385530798089),(1904,83569393803297),(1905,8389091381),(1906,40134926082070),(1907,360328106927792153),(1910,508942496182009897),(1912,1837537375027994705),(1914,68726724976693),(1917,563012080190865453),(1919,62129789599789),(1927,52232104517700),(1928,108308271325257),(1930,123709488275639),(1932,508946893221715985),(1935,82467667492916),(1937,1022421581367271574),(1940,56630687752199),(1941,56631426015279),(1943,108311089848390),(1946,1639378441399468076),(1948,47831507476487),(1950,3557064723),(1952,62128782958640),(1954,52782934114380),(1955,16980385982),(1957,563012081197621296),(1958,132506252288153),(1965,14610258203375676317718),(1967,727939572700690847966047551493),(1968,35737685041193),(1971,932349587208978577),(1974,1040457422299799716),(1976,68726725025851),(1978,1044962122512515238),(1979,62127776047141),(1980,123616428434603792144596998),(1981,16778715247),(1991,55529364168745),(1996,101167352037529),(2001,1085491219885859022),(2002,132506252427473),(2004,3800452665382795665449),(2010,463922444504735795),(2016,138003206545604),(2020,1153045213960839369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ce2af848d180d 0xa542ab835f05f9 0x20b423087e71312 0xfac00184291062) (w 0xa56410814b0cae 0xbf60158c1107d5 0xc01584d10305 0x2d94438882a8307)) (q (w 0x20c4410882d00ba 0x45c0b38739103e 0x60c41784d90dd2 0xac001829505fa) (w 0xae41282450296 0x17618982650415 0x209c00181d70055 0x2d4c5c5414b802e))) (q (q (w 0x22620c1c8290056 0x3bc2aa41d7802e 0x59c51986990a4e 0x1bb41228535022e) (w 0xac001814b0306 0xad404882148297 0x52e0a588248307 0xa560948d8b025d)) (q (w 0x247c77183691ac9 0x287423542fd9186 0x34a41cf8b651066 0xadc00183c30dd6) (w 0x24c2001c02b0296 0xe74667402b8dd6 0x52e51b86eb13d2 0xdc196402b8056)))) (q (q (q (w 0x274416f8b0d006f 0x2174435886510ce 0x8b42c0431390be 0x43c2c8422d8ac2) (w 0x20bc196c82b096a 0x33fa1cec8291046 0x99c1ce43eb8d3a 0x10a625a8590873b)) (q (w 0x12d41f280370895 0x205c40888130782 0xe7401bc80b1012 0x394427584ce873b) (w 0xe74189444b8b22 0xa043d1431384ce 0x74471d86610ac2 0x8944d8833d0c62))) (q (q (w 0x16741618625120a 0x12d42b1815f0b32 0x207c4108b891046 0xc4e41780030626) (w 0x20bc411832d006d 0xde414881f0626 0x1af429384e71999 0x2cdc07780f50e12)) (q (w 0x28fa07ac16d1992 0x3d446143138022 0x152c18980350b46 0x3d600185bf024a) (w 0xb3c2738a1511a5 0x9a407a88831ca2 0xd448f88c3045e 0x16fc092854b0626))))) (q (q (q (q (w 0x3bc2c840f58006 0x21d44da84b50682 0x168c07a886f10f6 0x230c18980350b3a) (w 0x152c40f891f0586 0xc2df8037024a 0x141c39640378cba 0xbfc0ee81150652)) (q (w 0x3d640082670b32 0xbfe08a83291215 0x12d44f5840d1d45 0x202c2a588171026) (w 0xc0ee80f505fe 0x3d417f881081eb 0x3d601b800303ba 0x3cf471d818b1035))) (q (q (w 0x14c076810300e6 0x1c6c417897b0066 0xcc4bd86d90e1e 0x144c17d812f0252) (w 0x99c2ed86310b3a 0x5b4001859903ba 0x2674350852280e7 0x3a5c2cc862512d6)) (q (w 0x3b60ee82671eea 0x3b403982e31151 0x149a039c00304ce 0x40e1d58bf90d42) (w 0x4942a5800303ba 0xbfe0b6812901de 0x1d843d28ad10a09 0xa6427684eb0ad6)))) (q (q (q (w 0x168c33583e51ca2 0xbfc44188a71146 0x291c081407380e6 0x3d4092854b00e6) (w 0xc01b81dd05f6 0x2fbc2dc40378cba 0x19fc0d5810f1a62 0x1c8401b88010a6e)) (q (w 0x1ce001859904ce 0x1e5c415866b1061 0x40e67d88b481eb 0x1cc07a886b0f2e) (w 0x112a039c0370006 0x7fc469803501de 0x8bc67d8269059e 0x207c411891f1186))) (q (q (w 0xc039882f0b7e 0x2c2039c2451042 0xb0446040f58242 0x135407a836505ca) (w 0xdc039800303ba 0xb8c41841ff9042 0x1cb4194854702ae 0x24542804d003e)) (q (w 0x176c34a864d001a 0x7742cc82671eea 0x19ac366401f8006 0x190c44f801f1136) (w 0xdc00b807303fe 0x3bc1848806803f 0x35c70085390582 0xde4d1846b1482)))))) (q (q (q (q (q (w 0x17b422b83ff026d 0x1ce35881df084e 0x20442b180371031 0x3c0d58652806f) (w 0x11ac11284f905b6 0x16642f689a30c4a 0x35e35881d903be 0x3fc01a816d18a5)) (q (w 0x35c118886d1152 0x336c0dd8073006e 0x16fc2ce85990d62 0xd621385ed087a) (w 0x290438c896308d5 0x109c2f680930a72 0x32ba039c801006f 0x140c5e282150b4a))) (q (q (w 0x3cf4276869d0316 0xcc0778b270a5a 0xb7c097812900a6 0x21ac432886702da) (w 0xce21385130bda 0x24602980910199 0xe1c1d985bd0e9d 0x24405681bb134e)) (q (w 0x230c48f822f0316 0x1cc2f682690066 0xce01b8035066a 0x7742da869f1181) (w 0x109c2f68033006b 0x336c06b887c8067 0x1ce2f685990ac6 0x2b4614808b169d)))) (q (q (q (w 0xdb2048c4270bda 0x9443b386630c3a 0x37845ca8b1b1a0e 0x2440dd89a71406) (w 0x62c03988771baa 0xb0c461891f045e 0x202443d833510ba 0xcc43a8035006e)) (q (w 0xc00f85ed084e 0x116400740338cba 0xdfc295883d09f6 0xd629a8e1f084e) (w 0x7c2f68033048a 0x2efc418401f8006 0x1ce00180338c82 0x2460ee88c91181))) (q (q (w 0x7c414856300e5 0x13343908fa280e7 0x150c3748cdd0d2e 0x17ac039865d019b) (w 0x3a7200fc003003e 0x1ce1cd832503ba 0x3fe1e084b51559 0x20a42b18307003d)) (q (w 0x52408289c2826f 0x2ec23541058286 0x2ee32086eb1556 0x7c09b8763103d) (w 0x2ffc2c841438006 0x2c2c37e84a90e82 0x140c6ea84ed1bfe 0x222c1618add115e))))) (q (q (q (q (w 0x55c2ce839682af 0x55e45a888b14de 0x20620d5c5ed0069 0x1c2c409415782ae) (w 0x208a0ffc8171016 0x7fc118c8c307ae 0x50c5a9815704ce 0x16fc1d786ed106e)) (q (w 0x4dc12283cb0356 0x262a14cc003003e 0x7fc2cc8721073e 0x20dc1e58b5302ae) (w 0x8c42df83af0dda 0x9140d586ed0286 0xa64001801f026e 0x27fc36282f8803f))) (q (q (w 0x4de2cc81a90b6e 0x50e00f85e71061 0x17b42cc8cdb01ad 0x50e52c814281af) (w 0x6a409b89ff1299 0x1c8a09bc59904ce 0x1034300820706ea 0x133c1f289eb0b5a)) (q (w 0x684101855b1046 0x20c409b882b0316 0xc01b801f01fa 0x12d41f28a5e82af) (w 0x89416982f083ff 0x1fc4155829f1332 0x7fe105827903fe 0x764007899910ad)))) (q (q (q (w 0x55c36a81ff03be 0x20ac10486ad1b52 0x7c07e8831026e 0x33fa0abc003006e) (w 0x20bc0ab869d0b9e 0x55e41488210006 0x2f2c42b80db001d 0x3f42ec85dd03be)) (q (w 0x12d44f5840d07d6 0x20bc4118003003e 0x3f401b81371056 0x55c4148003003e) (w 0x5b412040379062 0x36e44288ad1026 0x4de4118ee10481 0x156c62285d11b9d))) (q (q (w 0x222440b83e502da 0x99c06dc0db026e 0x4de41888291042 0x13e4674815f0449) (w 0x189439089a508d6 0x20820abc5990352 0x4dc0ab882901b6 0xc00f8143006e)) (q (w 0x22c00740db9062 0x73c6f0407f80fe 0xfb41008800826f 0x4dc4a14157887a) (w 0x1d240978d6d09ea 0x8b42558b1d0f1e 0x156c400815f1332 0x3b8405b856102ae))))))) (q (q (q (q (q (q (w 0x36a441585130b7e 0x36c00180d70d5a 0x20bc00f8143006e 0x158c41888291042) (w 0x1a5c52140379052 0x158c01940d78c8a 0x84a01bc003006e 0x36e2f582a103b2)) (q (w 0xde32e80371051 0x166400580d310c9 0x7c3928036826f 0x28b405d40378ac6) (w 0xadc37586410bd6 0xde01b88288177 0x20c20a1c6e5042d 0x55e00180370f2e))) (q (q (w 0xc00f800b103d 0x20ac385882e839f 0x73c0ffc1ab1046 0x73e0ab8003006e) (w 0xc241c180ef135d 0x1a6c35081bb060a 0x8c17b820f0582 0x18b411e82470812)) (q (w 0x16dc2dc89ff08fe 0xc2cc82670352 0x1e5c0ab81cf03fe 0xdc00f80030356) (w 0x334122401f848a 0xdc001801f0bd6 0x3b6431883008007 0x3cf200fc7ab0fd2)))) (q (q (q (w 0xc41240378b4a 0xa0477187548007 0x5b46e688c50e7a 0x56c3c5415786ca) (w 0x1520adc39b03ba 0x395c63e4055882a 0xa0c60f41ab8aca 0x3b8c39d822f033a)) (q (w 0x3a14382891f1186 0x7fe3e182fc839f 0x23cc100c8d317a2 0x17ac32080908407) (w 0x10c026872c8123 0x16641338f750d2a 0x2afc33e420783ba 0x1bb41cf8ceb129e))) (q (q (w 0x175c4db42099266 0x190450d8ad31832 0x84e37485430bd6 0x124c31f87b30ae9) (w 0x198413c8b02842f 0xa7c13b422d8cc6 0x193c0ec83ad014e 0x8c623f8d20814f)) (q (w 0x5a607c81690251 0x87c1d48e0b1cb5 0x1b841978310848f 0x374213bc31b062e) (w 0x12d402886331d3e 0x21a2028c2911c76 0xe0c77680511422 0x38ec31886ad0dc2))))) (q (q (q (q (w 0x20a441788230522 0x18c45f540518006 0x14e435683ab0dc2 0x1464168051103e) (w 0x48413bc24704ed 0x14419d881f0756 0x209c35683af0006 0xa0e5c48051802e)) (q (w 0xa0c432863b03ad 0x1461d780510dee 0x75e3d1845d1399 0x1f042ad8f351841) (w 0x24e41c2818d141a 0xa4435c8d4b1ce6 0x3d8405b874e8507 0x5b40948bc71636))) (q (q (w 0xa0c416429984d2 0x20a4417800300a2 0x10346d786dc8507 0x3764706838301de) (w 0xa0c5c4429f9ce6 0xaae67d88a88543 0x14602882830542 0x2de2141c4171d19)) (q (w 0x1a6c13b405180a2 0x3b442268a2284ef 0x4842fe84a102c6 0x1460288b888543) (w 0x14ac34c840d0e2d 0x2d4c43a42cf8a4e 0x146028882885b7 0x17f2150c3ab0541)))) (q (q (q (w 0x207c22981150d32 0xb7e028857715fe 0x24f2171c34700a1 0x20841b28bc1059a) (w 0x142171c00305c6 0x13fc3f242fd86e2 0x264409588131016 0x6241518e8285ff)) (q (w 0xbfc29a81528547 0x3bc5e782750546 0xe6c35a837b0dbe 0x1443768a9914f6) (w 0xb7c17182fd1d72 0xcdc57d41538006 0xc16f82e302a6 0x1614233415380a2))) (q (q (w 0xe0c07782cf0a6a 0x54c7398dd9053e 0xb3a028c00300a2 0x9d66ec815381de) (w 0x1464168051105d 0x912136c26d03cd 0x38ec414405180a2 0x3bb41c189b10c62)) (q (w 0x3dec71d42a38522 0x20a400182910d5a 0x1e044108823103e 0x207c08a87b9103e) (w 0xebc05842df80a2 0xb8e1cd873e8163 0xb7c08a80b110fa 0xb8a058c81f00a2)))))) (q (q (q (q (q (w 0x2c435c83f3022a 0x369a058c051103e 0xd8c1ae8d0b03ae 0x10a415184b51c76) (w 0xebc05880510b7e 0x1ee441180030522 0x2964414810f00a2 0x208458b89b28163)) (q (w 0x1fcc41141158006 0x2c60588051022a 0x20c208ac1c71729 0x2c641485630162) (w 0xc148877d1c75 0x30743508ac083af 0x75c2df881f16ce 0xebc19d80510d5a))) (q (q (w 0xebc08080030162 0x242c35089ae8203 0x291c1d58c1d03af 0x1ab45a9885d0676) (w 0xc02881011062 0x40641485630162 0x2c400182991001 0x158c4188b790202)) (q (w 0x3b9407885a68163 0x2c44144101945e 0x160c2fd40b1905e 0xd62f280348533) (w 0x3b02151c86710be 0xeac14c41eb83d6 0x7ac22986990d42 0x2c402887970796)))) (q (q (q (w 0x1e5c02841eb8006 0xdc407a42998162 0x2c4028829910da 0x388c4e58a2e81eb) (w 0x75a151c8070546 0x75e60e81210d36 0x2f0449e83830546 0xa4457e83650676)) (q (w 0x2172151c003075e 0x208216fc33715f6 0x3d415182df0a42 0x7ac00180b100a2) (w 0x40401a888a81eb 0x22bc43e829104d2 0x3b4c6a58afb031a 0x14414c8819123e))) (q (q (w 0xbec19b82c30162 0x33ec00180f503d6 0x2bec410403581ea 0x3d417d8337006a) (w 0x20bc058800303d6 0x11f401ac017104e 0x378431a8b1880a3 0x59c1c18bde8163)) (q (w 0x1fc207acb311dda 0xecc5ef824102ee 0x25b2080c6ad0706 0x1f7a0bbc6ad096a) (w 0x5dc44381c50162 0x59c5ef8905044e 0x43c07a8101077a 0xc6d4829100a2))))) (q (q (q (q (w 0x2c601a88310d5a 0x3c3fd80e1188d 0x235c56782cf09f6 0x36a40588539021e) (w 0xd402888310d5a 0x180439140b18006 0xd6c48484431b4e 0x43c38b80f5059e)) (q (w 0x14405888a51cea 0xa4441886ad0a26 0x24fc6d340b18006 0x57c4cc86ad096a) (w 0x20c400180b1005a 0x43c3dc8823006a 0x2a9a058c8290162 0x7141858e430706))) (q (q (w 0xb4058882081eb 0x33a411240b1806a 0x18543b6836e8203 0x1b843188663046a) (w 0x15841de8383067e 0x20020bbc2911662 0x92c0bb859d010a 0xd400180b10a26)) (q (w 0x2cd20bbc8290d5a 0x198c25582350ab6 0x15841c18dab0cce 0x2146e68ea70b3a) (w 0x5dc45488190dee 0x144c01a83af0522 0x20820bbc0b10006 0x20042898085162e)))) (q (q (q (w 0x5dc01a80030162 0x158c418817705b6 0x5de047881e8163 0xd9c1af86bf0865) (w 0x63614880b71662 0xe92058c0b11051 0x3bc3ce80f5081a 0xb3c41641eb859e)) (q (w 0x328211ac537021e 0x1a6427c8d7b1486 0x43c6238271085a 0x2407088d918ea) (w 0x215400182350cfe 0xd4058853700a2 0x1cca028c0b102f6 0xa8400140e1873e))) (q (q (w 0x6ec460410f903e 0xb441488823145e 0x8d459e8820846b 0x1440018801103e) (w 0x23c5984235806a 0x387c6be85888483 0x43c11a82718a6a 0x1b473a410f8162)) (q (w 0x2084148882d1046 0x3bc72142359002 0xe0c36f863108ce 0x8d4376882d1246) (w 0xc058810f00a2 0x14d40f5882c846b 0x2c408782350533 0xe7c15742358006)))))))) (q (q (q (q (q (q (q (w 0x199c2f98bc28543 0x12e427f8a2f171e 0x19ec77642938526 0x3c07883030022) (w 0xbc455d82d50256 0x2c7c77642a385f2 0x3ac40c582a306b6 0x20c44108291145e)) (q (w 0x8d4400879700da 0x14419c80350162 0x208c001810f05f6 0x1bb415087e6821f) (w 0x1bb407088230526 0xc0288801021e 0x9c401a80b1046a 0x208a070c0b1046a))) (q (q (w 0x384400816716fe 0x70a087c00300a2 0x14440041c3861e 0xe0c7a3883080a3) (w 0x217211ac291077a 0x59c11a887d0386 0xd405880e1021e 0x18d45f540358006)) (q (w 0xd9c41683831656 0x2cc41de881f06be 0x59c01a88210522 0x2c4087853501c2) (w 0x273c29540358006 0x59c01a81c3884e 0x144087853501c2 0x63445940358162)))) (q (q (q (w 0x3840b3895d10f2 0x2c4087853503d6 0x1440e180350006 0x43c29a80e102ce) (w 0x2c407081810162 0x54c07a4035905e 0x144206849a80a3 0x14141ac40519c1a)) (q (w 0x2c603683e516d2 0xc1424882c91885 0x2dfc1da87df11ba 0x714517827b050a) (w 0x3d629a81ea81c3 0x349201ac0350cb9 0x1b425484490922 0xd601a8824821f))) (q (q (w 0x3a1a0a9c6b907e5 0x63625a8a3d0aba 0x1c0c2cb8b090df1 0x9fc0c883f50ef6) (w 0x6345098a2f03ee 0x104c25a8a4d00da 0x1994483418d882a 0x104c0c686091dea)) (q (w 0x1b44f08ee7083e 0x11d472b418d896a 0x12d47d48c911b4e 0x381c009870d0dfe) (w 0x71479489391cea 0x12ec04b41c38522 0x70c703801302de 0x71479489391cea))))) (q (q (q (q (w 0x5b453540978522 0x35842bd81288387 0x2e4a0f5c0f9038a 0x7de18583090592) (w 0x26b4768804704d9 0xf62023c10d02c6 0x237c28d42358736 0x1a2c3538da7091a)) (q (w 0x9b614889bf0c16 0xc0c47985a103f1 0xa4e7a0857284e3 0x3a12150c0611bd5) (w 0xe1414885a70526 0x3e4136819f0f6a 0x7e407587048527 0x9b40cf82931c0e))) (q (q (w 0xb2c14882a101f2 0x9b607c826d0542 0x9065e083670481 0xa4e49e808f0779) (w 0xd4151cbc91061 0x2172164c383055f 0x158c16442cf8912 0x159c63342c99052)) (q (w 0x6ec18e42db8d82 0x6c44458bcf145e 0x6c634d869707f2 0x1adc0dd86f10629) (w 0x11ac45988190362 0x1acc318864108a6 0x12fc36f86990d36 0x1ba47a386dd10da)))) (q (q (q (w 0xe0c01a80cb0006 0x218a0d8c3af0592 0xb2400b81b111ca 0xb7e51483be8363) (w 0x33545388cd71321 0x7d40fc818b05e2 0xd941af8b2b04ae 0x6c400182df06b6)) (q (w 0x1acc23584d30d36 0xe0c06586e90dba 0x6c632e80350592 0xac408dc43d0235) (w 0xc436887d0686 0xe2a171c0350cae 0x1b0430887c10ede 0x84217ec46d0cae))) (q (q (w 0xfe456b8027804e 0x188434b886710ba 0x21dc1fc886e8423 0x114c400806d0686) (w 0x7d40fc818b0422 0xd6c19f838904ae 0x1a9434c869705fa 0x32c36e86b308d6)) (q (w 0x2b2c36f864105c6 0x209c1c18f470dd2 0x6c400b80350cae 0x2082108c0030592) (w 0x335469686870562 0xb8e2ce862109a6 0x1acc23580030422 0x1b7c32080cb0dba)))))) (q (q (q (q (q (w 0x209c1c186e91596 0xb240d88017006a 0xbc40d7882a8363 0x134c2c385370672) (w 0xb7c1ad836515b2 0x20c426983af05f6 0x190434d86b308d6 0x2b2c36f86dd0c62)) (q (w 0xd406586e91e8e 0x8461c188270006 0x14dc0b387fd1001 0x18442c3858d0f8a) (w 0x134c23686570d82 0x21dc3ee813885bf 0x19041e588550a6e 0xbc217ec6e90dbe))) (q (q (w 0x21dc19c829f035e 0x9a17fc2fb10f2 0x18846968357035e 0x3d41fc88aa804f) (w 0x1a1c1e98337004e 0xd6c17e82ff0562 0x1a5c00182fb05be 0x1b7c32086a50d36)) (q (w 0x1acc235862109a6 0x209c56580cb0dba 0x9e01a86e9002e 0x190456582e30005) (w 0x1b74359846b0dbe 0x32c3748017104e 0x20c4013c027006a 0x5c0d882111e8e)))) (q (q (q (w 0x2b2a0d8c3830592 0x6c411382118dd2 0x6c601a83830592 0xaba0bbc36502ed) (w 0x3bc6d842c98ac6 0x23741858631081a 0x20a216fc1c50fbe 0xb7c60442c98592)) (q (w 0x1b8c22f42df9792 0x6c41dc835b006a 0xbf61d5886c85c7 0xb8e164890505c6) (w 0xb8c1cf82cf0069 0x5dc1dc42cf8592 0xeac42e4177877a 0x5dc17fc39f05c7))) (q (q (w 0xb2616481b1059e 0x337431887df1059 0x1b8c3568003177e 0x1d3409a42cf806a) (w 0xb3c5c4413584fa 0xb2641482c90362 0x1d92167c39f10f1 0x9cc17e43018586)) (q (w 0xd415783b906b6 0x5c41382c90362 0x20c20bbc1b102ee 0x6c41dc835b04e6) (w 0x20b2139c2c9006a 0xabe37486df0c82 0x90c09d86cf08d5 0x25940db821f119a))))) (q (q (q (q (w 0x14dc19c8b0705e2 0x337434d86b50b16 0x1ba43208543026a 0x9cc3f082af105a) (w 0xebc01a86e91246 0xd6c1de816705f6 0xc16481770772 0xd0a09dc65d0362)) (q (w 0x2084158881f0236 0x190410880030cae 0x46e01a86e90dbe 0x209a0bbc13b1041) (w 0xb2400b813b0236 0xe7c09d82e30487 0x89c01342438486 0x5c413821105be))) (q (q (w 0x84601a86e90006 0x90c108839f02ed 0x4ee0d882c90276 0x4ce01a8133103d) (w 0xb6c3e986891c5d 0x305c142827b0cda 0x2964099417786ca 0x39cc1c182a28267)) (q (w 0x6c64168003006a 0x21045df86491331 0x6c601a81b11062 0xc14f8d4b1155) (w 0x1b8c6a588ae8423 0xbb400180350422 0x4cc32e80350362 0xcc01a413394b2)))) (q (q (q (w 0xce41485630266 0x20c401980070069 0x19042a189aa800f 0x20b2099c21f0dd2) (w 0xd432b882302ee 0x5de00380030276 0x5dc415861b1685 0x4ec13c881f087e)) (q (w 0x5de01980350dd2 0x207c08e84210745 0x208c001803302ee 0x10fc374861b1686) (w 0x4ec13c8033103e 0x200208ec82b006a 0x15dc01a86570162 0x2c60018033000e))) (q (q (w 0x136429a8cf70fcd 0x207c21080b11046 0x1c01a86e90fae 0xcc09d8003051e) (w 0x2b8c40f40b1823a 0x2c605880350066 0x137c29b80510ff5 0x47600180350dd2)) (q (w 0x38341c284111885 0xa1413d88151246 0x5dc070882c82ef 0x47400380350dd2) (w 0x4ec001828f0162 0x2c414c88230066 0x6da070c0030066 0xd6c19c82f1160e))))))) (q (q (q (q (q (q (w 0x3184360858d092a 0x11ac26986830c02 0x26ec13585e1085a 0x178c34b869b0d4a) (w 0x150c66e81330dbe 0x9e40708641019a 0xebc00380350dd2 0xcc09d8003051e)) (q (w 0x2c632e80b105f6 0x5c41382ff0235 0x4e2070c0330162 0xc3748051059e) (w 0x5c01a80b1104e 0x14dc40040518066 0x209c070843d00a2 0x9a028c033002e))) (q (q (w 0x248c4b783830452 0x209c00386e90276 0xcc00b80350162 0xb3c013411b8006) (w 0x46c43c8bd7044e 0xd4058800700a2 0x9a028c0e10066 0x2f5c49182270706)) (q (w 0x1c374886f110e 0x5c01a80b1104e 0x14407080030066 0x45c0c08878800f) (w 0x1ba4070800701ea 0xd405888270006 0x2f5a001c033002e 0x190436f839b0266)))) (q (q (q (w 0x4ec13c88210dd2 0x5c01a80b1104e 0xe41280030066 0x1e45d827b00ad) (w 0xaf2013c16d1b9a 0x9c4606878f0ae2 0xd7c1c3819f0e9e 0xa3c2a28cf50aca)) (q (w 0x11aa019c16f1176 0x19043748543069e 0x15e670800280a3 0x1fa420689cf1799) (w 0x1f1c79a40b18006 0x10ec3d38595130e 0x2c45ac856d190e 0x201c0b68c7d0a9a))) (q (q (w 0x2194434885d10be 0x1ae4001850110d6 0x1bc76b856c81c3 0x127c74987130f52) (w 0x1ae4280881509fa 0xc3568da90782 0x1be25a8c7d0a9a 0x3d043d0828d1419)) (q (w 0x2c41a48b590ada 0x31f42a6806f1336 0xf0435c80030a02 0x3322037c82f0496) (w 0x5b41618c51011a 0x1be0378828811b 0x5b41ae8be30119 0xb84441408d9186))))) (q (q (q (q (w 0x26c05c406f80de 0x15b2058c4b50706 0x14b43d2840d0fd2 0x2c446980ef1636) (w 0x192c2a680690fde 0xc279850100e2 0x21bc1e084b50d72 0x27ec356887b10ea)) (q (w 0x38403788751012 0xbac351406f80ae 0x2f2c643822b0b26 0x180423b872311f2) (w 0x18c471d866104f2 0x23e2038c54d096a 0x18042ca843b1db2 0xdf464e872310ce))) (q (q (w 0x14c03886e1120a 0x11a463e854d0c96 0x217442f8807096a 0x144c435886510d2) (w 0xc356805709e6 0x17146f040b180de 0x19845ac8b190fd2 0xa0439186010876)) (q (w 0xeec22a83bd06b6 0x140463e854d09fa 0x12d400186ad0d72 0x205c40a824b0173) (w 0x1d0c58d8a9e81eb 0x3bfc0cf874f0e0a 0xe141c386e10c62 0x29543a941178706)))) (q (q (q (w 0x3a9c22a87050502 0x18c08b8b3b189e 0x12d405c864b00b2 0x5b4356800309e6) (w 0x46e0348edc8173 0x1bc07a80b9105d 0x208c02b86f70162 0x378c14b40f59052)) (q (w 0x89c5688b290eb6 0xeb44828b3b1332 0x1a403886e10706 0x144c63e864b00a6) (w 0x1bc00186ad09e6 0x12d443c86f70162 0x202443a887b10de 0x20244fd805701ea))) (q (q (w 0x1be02b80f510ea 0x1c603b8083001d 0x1c1203bc0571001 0x7441d8819f000a) (w 0xe0c36f86311c76 0x5b41618349016e 0x10442ca89ec8107 0x67c47c8783190e)) (q (w 0x18c43308eff08ee 0x2c62a683830dbe 0x15d41af845d0ad9 0xa043d287b10e9e) (w 0x313c753845515a2 0x153400185011676 0x27b207ac16d18fa 0x67c301848f0f06)))))) (q (q (q (q (q (w 0x15944df866111f2 0x1b7c45986a50c62 0x3d41c180b10dba 0x18c40f80830172) (w 0x31f42a6864b00b2 0x13cc2898501096a 0x1dc0b6806f0006 0x20844148823105e)) (q (w 0x13cc0d9852480df 0x33ec14d40b18a62 0x13cc67c8c390a1a 0x2e600188071032) (w 0x11aa07acb810005 0x5b407a411d9a06 0xfdc29880b91052 0x2c437b8a9908d6))) (q (q (w 0x1bc410800316c6 0x287c001406f80ae 0xf744f188228173 0x127449b8a57181e) (w 0x4845608a11081a 0xc3400186ad09e6 0xfcc03780b9105e 0x1bc4ee882900de)) (q (w 0x33ec40c406f8006 0x1bc3f58057100e 0x2e44a888008173 0x338440440b98006) (w 0x46a05cc0b90006 0x31143258015000a 0x2344364005894e 0x2e9c26240159166)))) (q (q (q (w 0x170c7648ef50b4a 0x94439e885f1656 0x33ec0b689bd1abe 0x1fac4148657002a) (w 0xbba00ac0b900de 0x1fac41840f5880e 0x267a099c06f0237 0xd44107413b9d66)) (q (w 0x157424541778352 0x159448a859517c2 0x2d345e641b182da 0x3d40bb8eb30276) (w 0x13cc3f3882b0572 0x2a401481e081eb 0x1f9c4158b970996 0x2e8c50d829b0bae))) (q (q (w 0x1a40d880f50c8e 0xc279812f00a6 0x20b4411816d103e 0x5405c806f0266) (w 0x287c40040159052 0x2e63738c3a8053 0x3d64618ee307cd 0xaa414e839f0ca9)) (q (w 0x3acc021822a8267 0xfc1154177886e 0x4ee0bb852d0276 0xad471d84e30b55) (w 0x11401f822b04f2 0x13cc217852d0096 0xcc2022c32b0006 0xd9462f41b18dda))))) (q (q (q (q (w 0x1b843528a211186 0x207c4698a030706 0x375c4188a7701de 0x13cc4b384e5093a) (w 0x20bc001806f0a5e 0x6ce03780031e2a 0xa6c279852f0a15 0x1bc2978cf90366)) (q (w 0x1f9a0d9c00309e6 0x58c0be88290e3e 0x2a8421b804d073e 0x454461404d881a) (w 0x280c41481c9096a 0x3bc40f882d11a6 0xc279804d0a5a 0x208c0d98077075e))) (q (q (w 0x34416e404d905e 0xe5424e86a30a5a 0x1b9c5b6898f0b36 0x34627986ad162e) (w 0xc0d9804d1062 0x19a450080f4809b 0x14b43bd840d1862 0x13cc28080ef0cea)) (q (w 0x3d61e084b50006 0x7461e084b50401 0xebc0e880f51059 0x207c41481b300ee) (w 0x136411882f009a 0x13429786ed06a5 0xc5a026c1b30006 0xe6c192812104ee)))) (q (q (q (w 0x228a026c04d0366 0xd6c0c581a91342 0x37c16a894905ea 0x78618381b283a3) (w 0x18040118a090bed 0x9bc330820b041a 0x2a344f486e10c62 0x39c0d382f9184a)) (q (w 0x4ec2968119001e 0xc279813302ee 0x278a011c39f0656 0x5de206829b16e2) (w 0x316c6128ab713d1 0x46400780e7034e 0x8c02281770a5a 0xcac0d884f3096a))) (q (q (w 0x1160d9804d0006 0xbe453380710799 0x12e407381a70fee 0x4ec011800f094a) (w 0xcac0d884f30266 0xd6c3e540238006 0x39c1ee8c69080e 0x8c5d1800f190a)) (q (w 0x13cc0f0804503a2 0x6cc026832b0362 0x8e411882f0006 0x234c5b3876903fd) (w 0xebc0588831103e 0xc215806f105e 0x3c008840d087a 0x14c42928cf90232))))))))) (q (q (q (q (q (q (q (q (w 0xc5dd80ef09e6 0xc01189dd0046 0x1acc2cd84c2808b 0x30b408e80af1296) (w 0x2d8c67c8525008a 0xc27980230a62 0x14cc662867e8047 0x45c1a4404589e6)) (q (w 0xf0425a816d1336 0x207c411882f1042 0x11440086ad0b7e 0x20a401180031706) (w 0x201c67d8808808b 0x2caa037c819009b 0x373439e828104d2 0x21746af836502da))) (q (q (w 0x15c037886b10da 0x266c04140af808a 0x3fa041c3c102da 0x2c659d89a7093e) (w 0x180c43b8267047d 0x1a5c318864d0cc2 0x2c41c189e71362 0x12d4041887d02be)) (q (w 0x3fe2df86f70006 0x15941c280051285 0xd9412882290aba 0x17bc0b6895b1abe) (w 0x13cc07f887b116a 0x21ba08bc0230006 0x45c445811d99f6 0xc5c1806f015e)))) (q (q (q (w 0x1be02280570046 0x1bc43a82ab10c9 0xf3c52e4045808a 0x234c3bc84030706) (w 0x2aa440f89290a22 0x13cc29380ef19e6 0x38c49980870292 0xc29980230cfe)) (q (w 0x3542ac406f808a 0x99c2cc8cc303a6 0x2e3430086031026 0x2e0c40584b509e6) (w 0x2ba41bc40af8006 0x2d422440d584ce 0x124c6a9875918fa 0x198468389cd0e96))) (q (q (w 0x12d43018c1f1dea 0x2d406a8812816b 0x1a5c35286b31442 0x20641d785bf015e) (w 0x8c5c1880b1b2e 0x7f2057c8170006 0x234c50183830376 0x1934216852d01de)) (q (w 0x20c2071c00309e6 0xb9208bc0231b2e 0x18c43338251022a 0x12d416183af0dc2) (w 0x20aa058c0b10706 0x1acc51080b501aa 0xebc05886970d4a 0x8c2df80e30006))))) (q (q (q (q (w 0xc5c18823022e 0x38c057882f0046 0x1bc0118045103e 0x1f441040459052) (w 0x207c022814300df 0x142423c8586815f 0xe0c05786ed0c4e 0x13cc297881f11a6)) (q (w 0x11453b80ef0046 0x10c44b440458006 0x7745e7852d063a 0xc0148044815f) (w 0x303c71a846a816b 0xd6c3918c4d0c52 0x25ac2188c4f001e 0x2f3c057852d0706))) (q (q (w 0x3b43568b8309e6 0x1be2057c0030046 0x1e847878661006e 0x28442b688f90c62) (w 0x192c00f854d00b2 0x20ac41184b518fa 0x14040b680af0022 0x144c0ee8b8309e6)) (q (w 0x11407686ad016a 0x20a441080030046 0x7e417804507e6 0x2b0201bc1530089) (w 0x13cc01b801f085a 0x1cc02280030046 0x11478a80450046 0xa0410b401f8006)))) (q (q (q (w 0x31f425a86690cc2 0x3214007403782da 0x14b4787811907ba 0x153423b817711f2) (w 0x16fc2898c7d006e 0x8c2798cfd003e 0x2e0c411816d0006 0x1dc41480030046)) (q (w 0x23e201bc821105e 0x15942a688e31e22 0x29c4f4404598fa 0x59c0b5834b0fce) (w 0xcac2898831008a 0x33f41cf8d97003e 0x11600184f30046 0x5f405389e907a1))) (q (q (w 0x1ce1cf832b056a 0xc5c180451045 0xdc03b88290046 0x33e42024023905e) (w 0x7c01184f30a5e 0x54410401f8006 0x241433986e0802b 0xe440d186b316ca)) (q (w 0xff4045845b03d2 0x338408c83351296 0x14c45dd8cf90a4a 0x7c27980150786) (w 0x340aa40238006 0x2a841f1843702ca 0x26c26b8736801b 0x4645bd800f0fce)))))) (q (q (q (q (q (w 0x3429680ef023e 0x20cc23588231002 0x33841cf834d06a6 0x1bac1d7800309e6) (w 0xde00f8bd70442 0x1b741c188d3103d 0x14940778bb50d66 0xf0c2988bbb143a)) (q (w 0x1bac5eb8829006e 0x7c2798023056e 0x7bc2e640238006 0x94400288f90ea2) (w 0x357c6e6855d0aca 0x2174403836502da 0x195c279851310be 0x2082002c003003e))) (q (q (w 0x46c002803799f6 0xc6708b830176 0x190450d8225044e 0x16011801f01ae) (w 0x21944548cfb0c1d 0x195c01185bf000a 0x1492002c01f0fd6 0x13cc2988cf9089e)) (q (w 0x1400180150047 0x56002801f0056 0xb0434d88030609 0x313c4e08dcc8057) (w 0x6ec01582f706b6 0x4bc0298069041e 0x195c0b6829b1046 0x89c2eb84f319fa)))) (q (q (q (w 0x8940d08b8300ee 0x2ec06b86411436 0xc00f87eb0bd6 0x5405d881f1042) (w 0x16414801f000a 0x166455281d90201 0x211c5e7401584fa 0x7544a28b991da2)) (q (w 0xae1a882230c92 0x18c436885930b8d 0x26ec11286e105ae 0x13cc4b584bf0056) (w 0x1b0a015c003003e 0x22bc1a8802b0c36 0x22cc6ae85930b2a 0x10341d5801f0fd6))) (q (q (w 0xc27981211582 0x1167718b2a8057 0xefc1dd82510e7a 0x22e0b382fb06ca) (w 0x200404d871f1045 0x58c2068a1f0116 0xc2798ac11542 0x20a401581210756)) (q (w 0x1400189dd000a 0xae002801f0122 0xe8417a81a7179d 0x48c19082d10536) (w 0x1600180050056 0x332015c15906a9 0x29dc53e802b0bd6 0x7c00286e90856))))) (q (q (q (q (w 0x309c38b40058006 0x246c43c401f9bb2 0x18c400f88b1110e 0x13cc35680e10dc2) (w 0xae02b80050006 0x222c43e86f70105 0x22e40c886d116a 0x22c443c8b211029)) (q (w 0x384015801f0706 0xc279808b0d5a 0x7a015c00500ae 0x22a443288a50d5a) (w 0x22e06880b8803f 0x222c6ec8c2713c1 0x206443688b3116a 0x13cc00f802b0116))) (q (q (w 0x7e00280570006 0xae1b2816d1661 0x21e2045c86b10ba 0xa7c45888870106) (w 0x136002804d0116 0x134432829f1149 0x1ae400280570dee 0x1034129404d803e)) (q (w 0x22e4f0806d0107 0x13cc435885f100e 0x342c08a87d88123 0x202c7398283096a) (w 0x26e1808817102a 0x146ec80f51045 0x29c0458886814f 0x29e002800309e6)))) (q (q (q (w 0x378c62a87c50431 0x1b40fc80f11636 0x22c444481c51bb2 0xc0404d8ed3014e) (w 0x1400180910586 0x7c0268829075e 0x9d4416401f80ae 0x7c298804d903e)) (q (w 0x1da00fc0050006 0x1400184f30116 0x7c0018b831046 0x278200fc829105e) (w 0x103456040578106 0xa4001408393c2 0x208c27980828053 0x14001801f0052))) (q (q (w 0x7c00189dd105e 0xa608d801f9052 0x2084041c54f0009 0x22c08e885e8117) (w 0x207c14f882c8123 0x24446a86eb000a 0xa600f802900ee 0x14c45c1804d0009)) (q (w 0x79a014c0030052 0x242c34d804f048e 0x20c5238ac1183a 0xcec17d84f31002) (w 0xc0148a1f000a 0x1341d581d6809b 0xc0148a1f0676 0x2b02026c823000a))))))) (q (q (q (q (q (q (w 0x1acc5eb8221001a 0x191c5ce8139148a 0x134375839b0dbe 0xa4001801f09e6) (w 0xc279802916ba 0x2dfc002400d9052 0x12d44fd8972803f 0x2dfa014c08310f6)) (q (w 0x13cc014404d811e 0x1dc41180050006 0x15a014c00d078a 0x14036800309e6) (w 0x164118029105e 0xddc00f81671759 0x1dc0458bd70562 0x8c4118005001a))) (q (q (w 0x164148003001a 0x160028b550005 0x24f2006c3651041 0x242a00fcd2518f2) (w 0x99c2db402383ba 0x13e641850a8053 0x1d3a02bc36919cd 0x2cea03bc36106d2)) (q (w 0x149a041c0f1191a 0x1f62045c00f0226 0x6447b40919e72 0x29e2bd88ca8137) (w 0x2be07c82c3192d 0x1fc0dc40b586d2 0x1fe38382d9064a 0x57c4a1822715b5)))) (q (q (q (w 0xa205cc5770ae2 0x1a5c5fa40298b32 0x35ac2ed88c908f6 0x28a05dc1dd0756) (w 0x28406140a38152 0xab433782148143 0x223c2208a11167e 0xc5c16c82d70d36)) (q (w 0x242c0ea81dd0756 0xb2a066c10d0652 0x2b0c0a440d191e6 0x35e425837281ab) (w 0x38f2070c6ed1371 0xca40bd898110b6 0x41c4e140e38a7a 0x43401180be81db))) (q (q (w 0x191c06240238652 0x15e43fc40bf8196 0x3c6682800e818b 0x3d62b7857112bd) (w 0x2b44184803d0f09 0x1d3c3bf86ff1636 0xd40028d0e807b 0xf747e041019062)) (q (w 0x23e407f8f0f0162 0x1401a889d10c6 0x157463e85650d72 0x207c0538c7c8163) (w 0x40421e85490162 0x1441340b1800a 0x207c05a88c281ff 0x2c40b6810101fe))))) (q (q (q (q (w 0x1c1c350804e8163 0x55c41688210732 0x142a4803501fe 0x20bc08080b1087a) (w 0x2c637988b2809f 0xf205acd0f1061 0xf0416188c30106 0xf625a8a4d1a16)) (q (w 0xf601e818d10c5 0xf417d818d104d 0x1ef45bf816d1dc6 0x1401a85010202) (w 0x6447bc4035809e 0x112465a8463082a 0x15ec2bf85650aba 0xf65bf806d083e))) (q (q (w 0x167a01ac035105d 0x1f3a027cd750ade 0x13c41740838ae2 0xd601a8005104e) (w 0x20a2027c0050169 0x12a45c74035806a 0xd44004107881e 0x1542bd81ce806b)) (q (w 0xf04101872f02e2 0x103c4f64055896a 0x4565a988728227 0x172208bc83b112d) (w 0x228208cc5c70466 0x196c08c4115822a 0x1a4416687e10502 0x20c208cc2e50c16)))) (q (q (q (w 0x3d7c37f411b8726 0x3c64517411d8e86 0x1cbc3a78d7902ea 0x28bc12b87e0823f) (w 0x4743a78d79023e 0x39ac79c812b01e6 0x22da02bcb7f00ae 0x1a443498c871bf6)) (q (w 0x16bc17286090fc6 0x112208fc41306ca 0x24642b4840f0952 0x15340854121802e) (w 0x4e63768b608267 0x363440f87631059 0x219a09dc03501fe 0x20aa0a1c8690052))) (q (q (w 0x1b04300882d0052 0xba4346818b14b6 0x50a006c00d05ca 0xba430086030316) (w 0x50e42e83650b5e 0x320a9c21d05c9 0x15a09dc1010276 0x15dc09d806d1dc6)) (q (w 0x15e08080ff006a 0x15c2df839f12b1 0x4ee01a86ed01fe 0x15dc09d811f1041) (w 0x15c08080ff006a 0x4743e24035905e 0x1eb423b861101e6 0x3ce47b085af0256)))))) (q (q (q (q (q (w 0x200202bce6b00da 0x285c7764035806a 0x47631588a08203 0x47208fc00510c5) (w 0x21ca08dc11b000a 0x1444c411d800a 0x363405d881e8277 0x10f441685eb0c82)) (q (w 0x2ee07f8513006a 0x3fc735803d1051 0x217201ec11b0176 0x20b43208ae30272) (w 0x2ec01a8e6b007a 0x3fc05d805701fe 0xf601a86570236 0x1e1202bc2a510d9))) (q (q (w 0x1cec37c878300b2 0xe417940598e6a 0x1a4c6f385cb1506 0x104c0ce82e70d22) (w 0x30f4117851e8073 0x377407c891f1186 0xbcc2e540bb9dc6 0xb9c1b486911bce)) (q (w 0x18c223801905d2 0x677184130002 0x18e1b48b7702a5 0x78c00080590072) (w 0x5c2098ee30176 0x3fc32b801b1bba 0x37ea000c03d006a 0x1bd45bf857d0fc6)))) (q (q (q (w 0x2e3c30283ef08de 0xf400080ff0826 0x8bc48f40019002 0x18c454e401b9186) (w 0xb940628fb4806b 0x4d201cc0170826 0x178c2638c15017e 0xee201ec6e915aa)) (q (w 0x45202cc27b0ed2 0x1444d40bb800a 0x154474b8224817f 0x7742f6832500fe) (w 0x46e00286cc818b 0x45400b8099022d 0x45e3ba8880822b 0x3db20aac5010005))) (q (q (w 0x2084062807f034a 0x20b46c68823103e 0x1fe001800101fe 0x357c022c2510089) (w 0x37346c6816d0e7a 0x46c07f807f06ca 0x1cf4046804480ff 0xd940b68d5f1b9a)) (q (w 0x236053838c808b 0x18d42e4824f1681 0xb9c1b486910eaa 0x4bc659801305d2) (w 0x29e77188c50252 0x1d54062c5650eed 0x28f472082e482af 0x18d4771857f07ce))))) (q (q (q (q (w 0x3b8c05e815702b3 0x46c03f80ff014e 0xda43058152814f 0x1602053c11b014e) (w 0x35ba0afc5710c0a 0x160417385170d22 0x32cc3cd84bd0026 0x3143a88749052a)) (q (w 0x3dc09785650aba 0x20aa009c15f0252 0x3de4178823003a 0x1962009c08d0025) (w 0x31438480f70332 0x171c31c874a81ef 0x22e4398868f0e82 0x12bc26080f70832))) (q (q (w 0x3b8c04680030af6 0x46c05380630026 0x11403f80ff0002 0x26e2009c11b00fe) (w 0x1fe37680458302 0x2082046c2bf01c1 0x23441040a78686 0x400188291046)) (q (w 0xebc006408d8026 0x16bc1348118801b 0x3667d800d06ca 0x3de4168213105d) (w 0x46641188e1105d 0x400688290006 0x3608d808d0026 0x1462009c42b104d)))) (q (q (q (w 0x32c235406380c6 0x1ba462583ab1f92 0x1d943468a20811b 0x29e3eb80a68197) (w 0x29c415801d105d 0x46c00688230006 0xa1c59840a78002 0x46c053800d06ca)) (q (w 0x1fc41040a78006 0x16ea03fc0a70006 0x382053c18b0c02 0x38641087e70312) (w 0x1c2446788fd1ad1 0x247434982c701de 0x3ce40a982e50202 0x208a080c29106ca))) (q (q (w 0x228a03fc00100fe 0x1a013c365004e 0x7445385ef02da 0x1ae41d787d7004e) (w 0x1fc07f800d0236 0x20a45ea8b7c800f 0x347c7835b1042 0x20ac003882f00fe)) (q (w 0x4411882f003a 0x40443240078006 0xebc67d802b0676 0x3400380ff00fe) (w 0x56404840278236 0x3db44168a6b0196 0x20a441582e90316 0x1fc00380030f7a)))))))) (q (q (q (q (q (w 0xae08d800d01fe 0xb9c37f81271eb5 0x11b40088f3d1752 0x3db44cb81b50316) (w 0xfec41685e50b32 0x275c0ab40119e72 0x24605e80cb0d22 0x1bfc5888d7903f1)) (q (w 0x3ce79c812b01e6 0x4062318b1d1e95 0x1c240a684f10191 0x49c60681010e52) (w 0x3b4c17380f303e6 0x3ce400880bd0122 0x29ac06586570d72 0xac05783611056))) (q (q (w 0xc3de80cb1052 0x3400380ff00fe 0x441180270236 0x133466e40019002) (w 0x360bc8000800f 0x81a003c4c7000d 0x26403e40118652 0xae0718000804f)) (q (w 0x61c3a288db01ad 0x245c29e802b10ba 0x4c2015c001024a 0x134c66884cd02ce) (w 0x1ba4320862f08d6 0xc29e85eb0a86 0x8c435407f8002 0x20a2011c00100fe)))) (q (q (q (w 0x26401181030426 0x8e07f88290006 0x144c02b866b10cd 0x4071800280ff) (w 0x24403e807e8123 0x20a400180990046 0xc015802381fe 0xdc43e402b9052)) (q (w 0x1fc0c3820880ff 0xc04c80230056 0x8e07f80011052 0x99c374800700a1) (w 0x15c0a1886a800f 0x20a40038011075e 0x3fc28980230062 0x3fc04c807d0002))) (q (q (w 0x460a38000800f 0x42015c17b0001 0x2084499805191b6 0x212429e80070056) (w 0xc01180011052 0x1d140284007905a 0x41948f988047 0x14640f81dd0057)) (q (w 0x9e028802701fd 0x12d402a82030355 0xf040038001024a 0x9c4104007800e) (w 0xadc37583da80a3 0x20bc003882280ab 0x230c1ad817900aa 0x13c2df802701fe))))) (q (q (q (q (w 0x1e00080511266 0x44e980ef1255 0xda441089330586 0x4049853f1186) (w 0x3fc04c80071062 0x1e2c40f4007804e 0x144c000800700a2 0x47c0ad811c80a3)) (q (w 0x9c000800700a2 0x5e404a80d4800f 0x14604980278a7e 0x982003c0070005) (w 0x9746f18d070ed2 0x1ba02ac2c30392 0x14f46e2406f8132 0x1c416407d8dd2))) (q (q (w 0x23d411d844480ff 0xf4447986eb056a 0xd6c03b89d307aa 0x449983af0586) (w 0x6c461839f001a 0x208c03f841300aa 0xf0419e89948037 0xa741548c01044a)) (q (w 0x274c1e883d501f6 0x24cc1d782c306b6 0x15479488c30002 0x104c1cf800102f2) (w 0x300471981c680ab 0xd6c1e883d5056a 0xe7c02a88c3075e 0x1fc00d888b02f2)))) (q (q (w 0x403789330132 0x61c29e80228037 0x1bc499801b1052 0x9a00dc0ff0002) (w 0x6c049806f1266 0x4200dc8270002 0x460008e3d01da 0x231c4788a5b01e9)) (w 0xb140e640238826 0x96c0118bd905ca 0x65c6f48a6d1892 0x8e1b288230b2a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1245237),(1,212),(2,215),(3,15502581800),(5,127008962437172),(6,12953329717),(8,65289853400928323191087144),(9,123709353959510),(10,8892371100950101131304),(11,712789),(13,963887421937066024),(14,132506520821961),(15,2535580999086252029196168107229225),(17,33233235450869530330191975134286749736),(20,1062976521021718568),(21,100616454447144),(22,12953264180),(24,125908377215129),(25,37782510923156366763040785),(26,1076416941629448230),(27,105561505325109),(28,255045874817338907612162785333),(29,972894629782560820),(30,72846304058991485677797417),(32,574460400068223070638363279400),(34,1153045213960806593),(35,72544035534936202129121321),(36,7859218300090709098629),(38,6751837129488111837209),(39,1745020),(40,7859218305040591822888),(43,117659959001142),(44,3800344566896238387241),(45,65288783381669163500634128),(46,472950223541218124266982146088),(49,37783064384031421190545454),(56,80274080735272),(57,1040437626525876264),(60,70126220870269782511984775),(61,84121834545192),(62,132506252386457),(63,6845538344),(65,152464945386650914705045621426748441960466),(66,8412152194057900466201),(67,84121834528808),(69,7969961829221400723588),(70,1085491219550249143),(71,100609676443681),(73,110511187370024),(75,2535581006038756214211439914983448),(76,16980287575),(77,27203930345656096844718117),(80,62871706577759590912499848),(81,62871780490829527484792964),(83,1031448572636012581),(85,9445196884334564794393),(86,8560118003803140194344),(88,126458199507046),(89,2988701341749629755430),(90,14363041916),(91,508942495712141344),(92,348489025252626550801260578579877990973486),(93,8322203712),(94,508963389251969103),(95,15301640278),(98,224308761469006),(99,1031427681042202664),(101,563012079385419817),(102,824248902031048744),(103,65289853423427077526134885),(104,119989097609474187471429636),(105,71939646596776401702412313),(108,959351393092788276),(109,8892371076208741384232),(110,65289853441460719838240915),(111,117107988783156),(112,1013427027636125712),(113,1013427026428895272),(114,117108257234996),(115,117107988668468),(116,123617277034373528068292625),(117,47832446869511),(120,972894627433595012),(122,277329702366459462564478287945),(123,123702575153192),(126,101715093651496),(127,86),(130,7969822190145161560104),(131,4169356017261548478489),(132,8892375605640985763865),(133,34155881069802362142638084),(135,4169319985165457760281),(136,869295343665209384),(137,802215371812528599043928588361),(138,139102583226432),(139,1139528366891368520),(140,123709353230408),(141,124),(142,12885606464),(143,12214517814),(144,34155881078811211604762632),(145,968374534258720808),(153,34155881056291563260526596),(154,8892371100948827127849),(155,4827787959671241677736691741655065),(156,15973753025),(157,15033172054),(165,132504104706100),(168,68726389776461),(170,85),(175,463924093772226592),(176,65893467769502801541128334),(180,391848905400328209),(185,2535538904591296874710678026518544),(193,70125113998062017532010536),(202,1040435979809603719),(207,1819489987813892140),(208,95118829191208),(209,95118829854760),(210,125905692565544),(211,90718635196456),(212,125905154768936),(214,95118829854772),(215,125905692565556),(219,1026915284114505769),(223,59380405968901),(224,55617339895198896143892503),(225,37783101264014817041391641),(229,574473699359210129510244614277),(237,100616522227752),(238,127005875298344),(239,127004801294376),(241,309518863544778468921860079641),(242,819750800901324841),(245,3800466176180469702681),(246,106115154256019),(251,2361430964706048524310),(258,71939646596776408280121521),(261,6789194543930004275240),(262,8560118009300832780328),(263,8560081975006121230376),(266,8560118009300698333224),(269,37936372719621),(278,48362382970945264964976748),(280,1135039063399112893),(282,9445602261084499288209),(283,2535581005433112604693168501653545),(288,6752071343057886617641),(290,1753300),(292,69219341984059481622904965),(293,123155503390753),(300,3800461672582050406425),(305,9261337509272361509036),(306,12819341489),(307,128108608659496),(308,4362559541),(310,309519165517915893056600875033),(318,132506655170726),(325,132506252312766),(329,55312968442330208312623145),(333,117107988676660),(336,391843406902665221),(339,132503634845841),(340,106114751766568),(347,132504104607784),(360,12282388532),(361,12550823988),(362,12013690932),(376,846777896962129972),(378,828760198978109492),(379,846774597487591476),(380,846777896022474804),(384,562980193548214313),(399,106115288719412),(400,101717106917416),(401,101717107744820),(404,101717107744808),(405,106115287646248),(409,8560320698773867495464),(418,3800421132488084480022),(424,132506789388328),(437,563009333827764284),(455,436896996973273113),(464,828762946817654836),(467,1040432681274720431),(482,12952436760),(483,1013427027100229785),(484,81922609545268),(495,34155475169369098644045873),(504,8449568153646620778548),(512,1013423728363749521),(525,463918594066161671),(526,869298644212678696),(529,127007486189713),(530,100061396860953),(533,123709488275657),(552,574473397201542205999301558324),(577,138554573168781),(578,1085491218207932468),(582,62129655373872),(587,55617340003327623834951720),(607,140753663090860),(612,123709689569425),(624,1842040971433844782),(628,70126147164364874680680500),(634,55529901105197),(639,1031386441974095889),(650,4058747614811174461495),(660,123709018415257),(672,453132300403244411548143616041),(674,436884902009708561),(681,255041945181172799619350069264),(692,432395047888601164),(719,34155954870291106070339609),(728,37782141844153106822406162),(746,77378373754336014173110312),(757,132506789404712),(760,128108474212392),(762,1080992019110232105),(764,1080992019110461481),(767,475424290046519946943859703848),(771,563012083211083824),(774,959370087005102132),(777,126449676263495),(779,72846340749789057327202344),(789,2072790),(808,247725470450524196),(824,1126032413631692977),(827,562985691509088288),(828,636374026570292702559656312968),(853,279807093639166696103831240745),(855,8892199938864890191880),(861,8449577176787116400692),(874,828752501658509364),(877,8892371100949161517064),(892,213856219611140),(893,15973703870),(895,218254266122244),(896,653661659850430338636724617220),(897,213858904293420),(900,224851335888900),(904,8781690626611434561671),(906,3350793),(910,1085471975814823988),(934,132506655170695),(942,3350833),(943,216060075294796),(948,56629546967087),(952,118761551454356),(953,9298023808193461969043),(961,3318085),(964,3252551),(967,222657145061452),(969,217709342736460),(970,100615448477828),(974,463909248217456662),(987,1031448024424554697),(991,123153624596567),(996,463926289976598566),(1003,563005483121025065),(1005,4624924240484863780117827237871668),(1012,5167980614),(1013,2072817),(1014,534838459649448171789720297510),(1020,2028481149447986733830678185058374),(1023,851271047671849061),(1026,4612194985665198825513),(1038,76171551048213164893413527),(1050,65289853238766847614820412),(1055,1013430326977044532),(1058,132504104411176),(1060,1040457422299242536),(1065,423386199030833174),(1095,828762948294066216),(1096,1842020079102066713),(1117,562985690569449504),(1121,4026982453),(1123,463922444504735766),(1125,47832447057945),(1128,15101198529),(1133,10268893316),(1134,463909248687333417),(1136,132506252386505),(1137,959382182505267252),(1139,123708950913159),(1140,8449437548705657290792),(1143,4612194980714175127593),(1147,27203930345656096844718084),(1149,4169450601101000327247),(1150,47834259382294),(1151,26297014611005739035049988),(1152,15101264065),(1153,76171182117838041390915780),(1154,1564844),(1155,2535581007550097924652413114236969),(1158,101167352135830),(1159,106115154108468),(1160,7859159753297231028276),(1161,574461306762619314506298589224),(1162,463926291318824992),(1163,833201119059836952),(1164,55530505183240),(1168,391851654649405462),(1171,9445746381770670088244),(1174,8892262976621531725960),(1175,84122639433780),(1177,106115288473640),(1185,3320765255823988736044),(1188,959370087072161844),(1199,277329702366427932968436203593),(1200,9445818463007429754929),(1205,12819292332),(1210,436896997912944672),(1215,1130509071935504436),(1217,100615582834820),(1218,7969898747490334834833),(1222,959367336950964276),(1225,15973638334),(1227,76171182117838041390874820),(1228,139100905914420),(1230,1017928976788996268),(1235,34088551882790),(1244,1153045213960806560),(1245,16845750444),(1247,563017031214440493),(1249,84122438541352),(1250,8855464086055177527368),(1251,3579060193706555678737),(1254,4095636594410358423596),(1255,10133700633),(1257,2361457991252017774614),(1259,508963389318750249),(1260,828762948696899734),(1261,846777897297674292),(1264,4169401049959085973529),(1274,828760199582089268),(1276,1031441426146295955),(1292,1126024165952250003),(1293,1949883),(1299,1031443076219510932),(1308,508946894765105169),(1309,8892267488468502978696),(1313,16779108527),(1317,14295203927),(1318,563012081197359145),(1320,8892371100950370779329),(1325,563017031214735420),(1329,508946894630887441),(1331,1153027619828146228),(1332,77380144655277889710121120),(1334,463926292795432998),(1345,463918595878494230),(1347,7969952822025031721012),(1349,508963389318815791),(1350,1022418281489924148),(1352,2292164853695851285129792976248857),(1354,508929300431577105),(1355,508966136420106257),(1358,495452589698654246),(1362,1085494519158644788),(1368,12282175540),(1369,936832844864520327),(1370,463922444773285961),(1372,27203708975713964955967520),(1374,8855337958878606925848),(1377,117108257235078),(1378,132506655170758),(1380,869295895434543257),(1386,8892371100950370828488),(1392,4612194980715517452305),(1393,132506655137975),(1394,17180778559),(1402,117112149426308),(1407,10805780576),(1408,64380760554111020678324294),(1411,846777896961876020),(1414,508960089106317320),(1417,563012082741321796),(1425,110511187443849),(1429,283758665985802284),(1430,10805780496),(1432,508942496047636512),(1444,72845455315073572302602373),(1448,959377232287178900),(1450,15101255893),(1451,328798508603850769),(1453,855785096552194183),(1455,463924642386993193),(1461,391843407506776071),(1465,106115153920052),(1466,1044961022799487149),(1469,436889297707253777),(1471,40134926139417),(1474,563012082607079492),(1497,3800421132487614603289),(1500,53329065615377),(1502,68726255132717),(1518,59380540940324),(1520,463924644199129120),(1528,59380540940356),(1529,9445196884334363467801),(1530,9224335917139552092294),(1534,118761551192116),(1541,959370085729984564),(1542,53332421566486),(1545,274853519207739438184538759212),(1549,30226466282644251840389124),(1551,563012082606932016),(1571,7969682573058819367045),(1572,563005485335814217),(1573,17181663415),(1590,7859141735599247138868),(1604,1031424930250530868),(1608,463918595744276548),(1615,120410819035284),(1617,8892344059559316553780),(1618,8892375604550803234868),(1627,7121298999747664085137),(1633,1126026915805282482),(1641,950360687451996212),(1646,140754267545831),(1647,88512363937800),(1671,16980295893),(1682,508967236401635369),(1686,1049465172316979241),(1690,65289410679070554162667655),(1692,100617260679318),(1701,55529028624425),(1726,123709689569481),(1728,423386197889835033),(1747,508966136890007593),(1753,436889300593090577),(1760,34155954870289455863111705),(1761,138003005079700),(1773,47833453633555),(1774,463918595274121235),(1781,47832447000584),(1785,508963389520404559),(1789,432397797070323788),(1793,807160482324201356930176049158),(1795,47832447107091),(1796,1648378493358686247),(1810,124808865546388),(1822,7969822202790015082632),(1823,436896997912944708),(1825,495452587550908438),(1828,14161494171),(1840,117111478493317),(1842,1071983720074371111),(1845,391853303446970393),(1847,3800484190580187258921),(1879,463904850170945558),(1884,4612194981816908029993),(1892,68723436593188),(1905,8389091381),(1910,508942496182009897),(1912,1837537375027994705),(1917,563012080190865453),(1935,82467667492916),(1937,1022421581367271574),(1940,56630687752199),(1941,56631426015279),(1943,108311089848390),(1954,52782934114380),(1958,132506252288153),(1971,932349587208978577),(1976,68726725025851),(1979,62127776047141),(1991,55529364168745),(1996,101167352037529),(2002,132506252427473),(2004,3800452665382795665449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x8c41185650071 0x6c410807f06ca 0x4071881e8047 0x8e00d80231052) (w 0x9e53681bb0055 0xb640d289c30199 0xca4086890d111e 0x26401388af0002)) (q (w 0xae0718828804f 0x2c402b80271115 0x26400d80070046 0x243402485fe8047) (w 0x49448b810d1f32 0x4011801b10ba 0x6e00d881e804f 0xe61b285651571))) (q (q (w 0x15c42c084ad1659 0x440b3855d0072 0xac00083290a7e 0x400d8023004e) (w 0x211400040119496 0x43400040238022 0x17dc2038248804f 0x3c8c15481a3042a)) (q (w 0x270c0078027111e 0x4440f6839b1586 0x8c0008933000e 0x24cc02880110036) (w 0x91407f80010022 0xdc0274007800a 0x6e7c780068023 0x208a008c011103d)))) (q (q (q (w 0x20ac00080238062 0x16c2013c0071a96 0xc0416189d301f6 0x312015c8c3000e) (w 0x7e4035817112ea 0x1c2437c82510e56 0x194470389a70322 0x4092802b037a)) (q (w 0x9c00382c316d6 0x2402013c3af01fe 0x9c41480010a7a 0xc40f804f0022) (w 0xd942a287e68023 0x9e0038829009e 0x104c02c856500c5 0xae00380ff06ca))) (q (q (w 0x4341d58f6715a9 0x208c0158b2d105a 0xd942a2859d0062 0x20a4027882f004e) (w 0x1c0088001000a 0xae3eb8006804f 0x13c01580271055 0x12d4134801e804f)) (q (w 0x4417d80311046 0x441480270196 0xac415804f000e 0x20bc03e8027809e) (w 0x12942c4402b8002 0x2cc40b38ee3003e 0x9c29e802b0196 0xbec000804f06ca))))) (q (q (q (q (w 0x184a00fc0070022 0x1ac1ee84490db6 0x3fc0038db3096e 0x1a3c2b888fa804f) (w 0x3ae476485a9120e 0x1c0c9860311de 0x3a015c4b501fe 0x37471e8d350112)) (q (w 0x208c0bc853f064e 0x7c41080010022 0x13fc013882e806f 0x1bac11a4027800e) (w 0x44000882f0576 0x174c5ba40399042 0x1b84521899d196e 0x1a6c35082d7008e))) (q (q (w 0x434564890d1e46 0x1f9c01c86570736 0x340088327004e 0x44148007006e) (w 0x29a2003c01f1042 0xac1ad882f0dd6 0x34003882b0036 0x2d44108327006e)) (q (w 0x4400280011052 0xf1c4104007803e 0x44000801f000e 0x607f8017104a) (w 0x22a003cb2d00b5 0x1aec279853317fa 0x2bd400a400d8002 0x46000874d1092)))) (q (q (q (w 0x14ec2f2890308a1 0x56000859907f6 0xc84091829b11d1 0x17c4489401b8002) (w 0x31c19082d10352 0x74411401f8002 0x7d40538662804f 0x275c12b86350b26)) (q (w 0x32941c0402b9656 0x51201bc00106a2 0x3c03d820b0096 0xb4c1c084070472) (w 0x334c17a86d5150e 0x39407e853d05f2 0x40d4804f0d72 0x11e00084848073))) (q (q (w 0x1edc29d8d7d08a1 0x12600083fb0be2 0x16e2025c0010789 0x1ae413380290462) (w 0x14600081a9009e 0x31b41698037105d 0x6a454682f90d72 0x13c01680fd01ca)) (q (w 0x17c60d40558002 0x32442a985650892 0x20b425a8413017a 0x167401180550aba) (w 0xe441488270a02 0xb4c01b8051001a 0x13c35c802d18da 0x3940d48a8d05f2)))))) (q (q (q (q (q (w 0x1d7a006c00101fa 0xde31e87cd0aca 0x15c42b788dd070e 0x7147d48413153a) (w 0x1b0427080c48073 0x98c12686810c02 0x12645fa81e50d4a 0x1d3409a8641090e)) (q (w 0x2a9456a8ac504fa 0xe441680010bc6 0x3fc289803105f6 0xda02ac657009e) (w 0x15c42b788dd0ed2 0x7147d48413153a 0x238c2d982f6806f 0x1a0430086c106b6))) (q (q (w 0x264c38e86a504c6 0x4d4320849917ea 0x178c56a8ac50e9a 0x15401b8879154a) (w 0xb407282fb0cae 0x13c07f85130062 0x67c06840378002 0x2c343c9878f00ca)) (q (w 0x103c58040559c7e 0x15410d8c1b0ae2 0x15745268da70c12 0x16744178291096a) (w 0x8c01b80e50a02 0x4027800d01fe 0x40168820806f 0x100201bc03700ab)))) (q (q (q (w 0x3cbc0a0405982c2 0x1e742c980ef132e 0x104c2fa817b16be 0x6f43f6405b8b7e) (w 0xef4490817301de 0x5ec1488efb1dda 0xe0c02c405f9052 0x2a4251840d00be)) (q (w 0x1f9c414817b0992 0x193441784ff1436 0xc435c805b105a 0x39429e8a2708d6) (w 0x8c03e804f107e 0x3407f80371052 0x399418540598002 0xd4251405b9242))) (q (q (w 0x144c43c8439038a 0x392416a8cc2806b 0x3d9c0ae800f0da6 0x286c05480e5188e) (w 0x2a1a031c0010c9a 0x236c28e840709ce 0x128c206806301de 0x2a447380350c9a)) (q (w 0x1fbc0c284c90b1e 0x1f402c887b09fe 0x20fc513846b0046 0x3fc01b88290a7a) (w 0x34018802d01ca 0x1fe2006c8010002 0x104c7d48c9108e6 0x1e0c0894023896a))))) (q (q (q (q (w 0x369c0cf8c130c12 0xc61c28a4d1a4a 0xd616a80df05e9 0x20a01bc027105d) (w 0xd1446385150ed2 0x4443c84131bba 0xe3c07c8c0d10f6 0x8540298dea80b3)) (q (w 0xcac0d48351056e 0xdc02c882f0002 0x2292029c00d01fe 0x74441801104b2) (w 0x3fc0068053114e 0x14e1c788208023 0x60c3f3816b1195 0x6a419588230be2))) (q (q (w 0x20b2029c0530002 0x20843f380730b3e 0x30341c7805316f6 0x4400680ff01f2) (w 0x2222008c8290002 0x3da029c0270092 0x3fc2bb805304b2 0x8b2029c011001a)) (q (w 0x120c3188c0b00e2 0xa406980510c02 0x20b40bf859904ce 0x3e45ab86b90fce) (w 0x1240d4882304b2 0x15dc07f804f0cae 0x18cc6fd40598002 0x2a0c28a87e909de)))) (q (q (q (w 0x18e20988c7068a 0x104038832b0fdd 0x88411e81df041e 0xf7431684e914c6) (w 0x144199847f1816 0x1ae42cc82670052 0x432b81a9009e 0xa4031882c8053)) (q (w 0x3fc07c80591046 0x442bb80530092 0x401a4011801a 0x376c47e8e028053) (w 0x1e2437f84f11c0e 0x9b4417403581f2 0x232c0b6804f004e 0x1065d9882c804f))) (q (q (w 0x42f18641026d 0x5b42898041007a 0x20bc013843d1196 0x3fc465816d04da) (w 0x9e008800d009e 0x390a00ac0151045 0x1bac4438eaf15ca 0x20bc00e886f14a2)) (q (w 0x208200ec0f90a26 0x20b4417851314a2 0x9c00e8bb3087a 0x7600680ff0022) (w 0x1e41e489f909d1 0x1f9c1fd85e51206 0x7ac41685991046 0x4435c8501138e))))))) (q (q (q (q (q (q (w 0x195c027800d01fe 0x1cba01ec001003a 0x4ac0308175006a 0x7147948a951196) (w 0x54414403581f2 0x13c35c8035105a 0x3fc013803d0cae 0x39ac008801d001a)) (q (w 0x36006801101fe 0x4600086ed124d 0x276200ac00d103d 0x32244c18323035e) (w 0x200400082d1131a 0x9945ad401d802a 0x76c190820d015a 0x6c41340278002))) (q (q (w 0x125c13283148037 0x20b42098a390fce 0x40ed832105a2 0x7c411801b105e) (w 0x9c1a8800b03b6 0xc841f88029001e 0x40d480c705a2 0x7e000804c8037)) (q (w 0x20b41af83fb0055 0xa4459882931046 0x2c04788bb006e 0x9e000804f0036) (w 0x3c7c1f8890f0f29 0x41688821063e 0x5400e800d004e 0x20bc3578820801b)))) (q (q (q (w 0x1b44168dc10002 0x6c07f800d003e 0x400e80150016 0x2dfc0b38ca28017) (w 0x44148821105e 0x1f9c18f8010804f 0x427f88291042 0x3400f800b004e)) (q (w 0x2e00e80150036 0x3600080fd1001 0xbc200ac0010359 0x417a401b8002) (w 0x7e000831e803b 0x39a013c00105f1 0x416a402b8002 0xde000819a806b))) (q (q (w 0x24ba01ec00105a1 0x44ed40418002 0x13600083a08093 0x27d2028c0011561) (w 0x44cc40538002 0x186000897e80b3 0x2c1a031c0010109 0x43ed40658002)) (q (w 0x1be00080d880d7 0x328a038c0010381 0x448840778002 0x1fe00088e280f3) (w 0x243a041c0011291 0x414d40858002 0x22e0008b728113 0xc8a048c001107d))))) (q (q (q (q (w 0x453340958002 0x2b600080e4814f 0x3f2016c0010059 0x419540af8002) (w 0x31e00081a6817b 0xea047c001011d 0x4190403b8002 0x32e00081a08193)) (q (w 0x1752066c0010c19 0x42a040d18002 0x35600086ae81a7 0x185a06bc0010295) (w 0x420e40d98002 0x6000807281bb 0x3a023c0bd008d 0x2c0014073806a))) (q (q (w 0x20c032800e8017 0xac063801c80cb 0x38e005882a81bf 0x3c01580c7004d) (w 0x26443e40278106 0x20e02981b68057 0x21dc40980d310cd 0x2b408240c78016)) (q (w 0x20c2069c17b0a7a 0x1dcc03740e5822a 0x9c044800f00a6 0x154400405381be) (w 0x2c041801c80ab 0x39e05780d28107 0xde3818735006d 0x203a013c0dd004d)))) (q (q (q (w 0x1dc403c40dd800a 0x11bc47b4079815e 0x314074894281db 0x24545f085650aba) (w 0x3a60b785950cee 0x12d44af80f51569 0x31240748553094e 0x3a400340f38b2a)) (q (w 0x208c05780410a7e 0x1e00b80f31002 0x1c41480e71001 0x38c07f80030236) (w 0x1060698828800f 0x15a2003c007103d 0x26fc7bb86a708e2 0x643018f71006e))) (q (q (w 0x2e145ee8df31516 0x46400b85950c06 0x207c1c782591052 0x38c08d8003000e) (w 0x18450c400781fe 0x13200bc089001e 0x32440080ad021a 0xc6201bc0070006)) (q (w 0x37c00b81db139e 0xf42df859b075e 0xdc003808f0192 0x122003c0030016) (w 0xfc4b580cb00ba 0x5c0ed8319062a 0x5e064803d01be 0x2641d785771039)))))) (q (q (q (q (q (w 0x5240a28aff0006 0x2b4049853f00c2 0xebc006882d1002 0x3607f8003000e) (w 0x36c06c8a1b0449 0xde32085eb015e 0x236c007803500a5 0xd6057808700f6)) (q (w 0xf7c07780b910a5 0x307c2b2813f0502 0x12d42ae8f71165a 0x20bc37b860315c2) (w 0x208c4158035006e 0x1c1d78577105a 0x3407f80991062 0x2c00180ad015e))) (q (q (w 0x200400180af0082 0x136c0bf8588801b 0x20a429d81690fce 0x3fc40f8003071e) (w 0x17ac0844035801a 0x36042588f44806f 0xedc1d98669091a 0x1a9c47e85688083)) (q (w 0xdac52d83e10d16 0x3dc30188cb0082 0x20a405a88231056 0x142808007071e) (w 0x3fc07c80350006 0x1e40f800b001a 0x2c2cd80170005 0x17401f8088801b)))) (q (q (q (w 0x25ac065801b003a 0x77418c83150006 0x32401e83af001a 0xfc02e4007800e) (w 0xf4014801b001e 0x26c5ee400d8192 0x6e3018b131be6 0x34201ac0071041)) (q (w 0xadc37580d7073e 0x1064178035007f 0x6e2ae81510035 0x43f3816b0251) (w 0x207c07c801b105a 0x264418804b01c6 0x104001803501fe 0x2ac05387fa8003))) (q (q (w 0x20bc05e86eb006e 0x15440f80f916f6 0x1c0028827006a 0xfa40df8b0c8037) (w 0xa5c3ae80c48083 0x9545de810b0926 0x2dec60f80410cc2 0x207c07c882b0c06)) (q (w 0x3fc04c804b1062 0x6c25a8007006a 0x600580010006 0x1c43a88e110dd) (w 0xc000882f007e 0x2ac01b88788037 0x39c003885d1012 0x209c43a887b0dd2))))) (q (q (q (q (w 0x20a201bc007000a 0x6c01b882f008e 0x20a200dc0010006 0x11441140378002) (w 0xc01a80370dda 0x31241f488fe806b 0x37745f8841b0826 0xde30185951be6)) (q (w 0x2e1427a869113a5 0x2a4201fc60306d6 0xf847a240418952 0xfc1f4810b0082) (w 0x1e201bc0f9006e 0x106056853d019e 0x1a41f481330241 0xdc404404594c6))) (q (q (w 0x217443b802b0082 0xc003887510e6 0x6c01a80050002 0x18c409c40378016) (w 0x1fd425c80418cc2 0x2fc44c86030022 0x102023c00b000a 0x195c4088011157a)) (q (w 0x38c301802d087a 0x1143f3402d817a 0x2f407c88290022 0x11c071802d103e) (w 0xd401b80bd01ca 0x6c0008007000a 0x25ac065800c8003 0x37c0ee83150632)))) (q (q (q (w 0x9a003c0c9007a 0x1c2cd8017010a 0x2c00180010192 0x1fac44f400182aa) (w 0x1e41880050132 0x7141858f2b03ed 0x398446d400d8002 0x2b401987e7130a)) (q (w 0x208c41080010a7e 0x200407f80031052 0x207c0258003000e 0x20ba003c80100a2) (w 0x2222008c0071e9a 0x2004003801100fa 0xe3c03140078006 0x32008c00b0002))) (q (q (w 0x390c2e0882b0f92 0x17a441681c517e6 0x2c000806301f2 0x5e5dc8000801b) (w 0x1a1441686311c85 0x3426e82bb0212 0x1bac4e380f90fce 0x2c00080631042)) (q (w 0x20a440f80070022 0x2244062400d905e 0x4031816d02be 0x292c03140118016) (w 0x6e0058001000e 0x11ac1fb899300fd 0x19040ca84230df6 0xeac01e8011105a)))))))) (q (q (q (q (q (q (w 0x6c00380170fce 0x340458821001a 0x364118829105e 0x26e40b384250025) (w 0x20bc00680070dd2 0x208c417800d011a 0xa400740078006 0x3609e808100ea)) (q (w 0x20403a80730105 0x1c42008c001027a 0x4e078850b0086 0x370c71286710409) (w 0x2acc05284810182 0x5e26b8641015a 0x143c15384810185 0x3c27b806f029e))) (q (q (w 0x2b446d813f002e 0x190437d846b09ae 0xacc26b80a0801f 0x102c64f846a802f) (w 0x2b40078905002e 0x132c051400f8016 0x4a007c00f08ca 0x1904056800f001a)) (q (w 0x100c04f802e801b 0x27433c85de802f 0x337448282a703ca 0x1acc37d8a1b1486) (w 0x24320843508d6 0x286c5a4401b8002 0x5c00d84cb0152 0x1904056800d0102)))) (q (q (q (w 0x3c0088012801b 0x177a007c641015a 0x30c0f289bb0ce2 0x10d400d84d71476) (w 0x448280090c82 0x840128015125a 0x1f9c596800d001e 0xe4400882d0066)) (q (w 0x264418843d000a 0x4003882901fe 0x1444004009903e 0x92c09740098012) (w 0x1c000806d024a 0x3602a80098012 0x4007ce6b103d 0x1c0068005104e))) (q (q (w 0x1b406a88208023 0x24008800d0002 0x264178003000e 0x24001807d1001) (w 0x1a5c1c1805a801b 0x20b43208cdd0dbe 0x437480f91766 0x3400380ff103e)) (q (w 0x25840fc40118012 0xa2c7d281bb0c42 0xeac6258d39097e 0x10f401e86e91a5a) (w 0x1b4047812d01de 0x34571800b0002 0x4e0048011000e 0x21dc01581e310f1))))) (q (q (q (q (w 0x1c466f40158016 0x5e092801f00ee 0x209c00b8ae30029 0x417d806d000a) (w 0x3400980110006 0xea003c009000e 0x1c41740098a7a 0x2b45968b50800f)) (q (w 0x26441880331002 0x1c02006c0011052 0x2dc0fc80eb037e 0x1c543ea863f1c12) (w 0x12342598ef10f1e 0x271460f88050aba 0x195c04b800d110a 0x3fc04c88310522))) (q (q (w 0x207c00580011052 0x70c418400d800e 0x2c00280631a1e 0x9b43df40118002) (w 0x4600080110276 0x219402b81c3023d 0x4600080050022 0x14fc03581cb1305)) (q (w 0x37459180ad012a 0x1ab404c81171432 0x17e42cd8005007a 0x400580070cae) (w 0x157400c80ec8027 0x180c5898bdd183e 0x33440980dd1be6 0x4c41883bf06b6)))) (q (q (q (w 0x23c00382910b7e 0x162009c0010016 0x37404a80cd074e 0xf441880b10132) (w 0x97c4e64005800a 0x180c1af8663091a 0x31c59888bb077a 0xebc4148013000a)) (q (w 0x23c17d80070522 0x160018001001a 0x20040488d7d0a51 0x160018823000a) (w 0x400580630275 0x90411b88a2801b 0xef419f82fb0386 0x340478b310522))) (q (q (w 0x44027800b0002 0x4e0028011800e 0x18aa00ac42b0169 0x54445801796aa) (w 0x9b440f40158026 0x1c2bb80ff0033 0x4c00a80050002 0x97c303882a800b)) (q (w 0xef41df833f1656 0x400582911176 0x23c17d8007002a 0x2fa002c003000a) (w 0xa4460f80138016 0x560008829096a 0x8c01886bf1dd9 0xa4460f866910ce)))))) (q (q (q (q (w 0x40028007096a 0x20a402780150016 0x31a00ac005000e 0x12d414883af183e) (w 0xbec0008005000e 0x440278829002a 0x5c41840118006 0x17c0de80b2802b)) (q (w 0x20d41b38c13139a 0x2a5c2bb80ad0a7a 0x123433488051ee2 0x473782910c06) (w 0x38c40f80151002 0x44002800701fe 0x273440240158006 0x7140de8f71021e))) (q (q (w 0x47c0fd81f9031e 0x4301806d0522 0x6200bc11b0026 0x46c00b80010aee) (w 0x440028007002a 0x440048800802b 0x2004c0150006 0x54004808f16fe)) (q (w 0x2602a8005800a 0x240068a4b0005 0x5600288208023 0x123415084b311ed) (w 0x40038603183e 0x7dc0f88dea802f 0xfc00b828904fe 0x1c07c8c0d000a)))) (q (q (q (w 0x37aa00bc0090002 0x20a200cc00100ce 0x38c004800d002e 0x7200bc81f0022) (w 0x21404480650ffe 0x38c00a803d003e 0xc00dc007002b 0x219a00bc0170022)) (q (w 0x2c00080091cd6 0x180c48c86aa8017 0x12d44f084130016 0x24083806d0aba) (w 0x2192005c001000e 0x1b4008800b1bd6 0x40048017001a 0x2c00a80028017))) (q (q (w 0x2ea005c0070022 0x3600180051496 0x18c433084a511a1 0x47400986030272) (w 0x340058005000e 0x208c00c80e0800f 0x2c0018005103e 0x2400780070012)) (q (w 0x392000c001000e 0x1400085130036 0xc2808003000e 0x0) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2816 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2825 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3924 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4050 := (m.pairC 26 0 31 0 (by decide))
  have Z4053 := (m.pairC 26 0 35 0 (by decide))
  have Z4054 := (m.pairC 26 0 41 0 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4056 := (m.pairC 26 0 47 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  intro h10 h14 h15 h28 h44 h46 h52 h58 h59 h60 h63 h64 h78 h79 h111 h122 h123 h188
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z3941 u14 14) u78 78)
  have u81 := (R (R Z3942 u14 14) u78 78)
  have u33 := (R (R Z3947 u14 14) u78 78)
  have u97 := (R (R Z3948 u14 14) u78 78)
  have u53 := (R (R Z3955 u14 14) u78 78)
  have u117 := (R (R Z3956 u14 14) u78 78)
  have u127 := (R (R (R Z3960 u14 14) u63 63) u78 78)
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3918 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,Z1018,Z1755,Z2753⟩,⟨⟨Z178,Z4104,Z178,Z178⟩,Z1191,(R u101 Z1938 101),Z2908⟩,⟨(R Z534 u15 15),Z1355,Z2117,Z3322⟩,⟨(R u79 Z813 79),(R Z1550 u78 78),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3637⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3946 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u85 Z1062 85),Z1796,Z2795⟩,⟨⟨Z289,Z4131,Z289,Z289⟩,Z1215,(R u101 Z2000 101),(R u121 Z2944 121)⟩,⟨(R u79 Z557 79),Z1422,Z2205,Z3428⟩,⟨Z920,(R u79 Z1591 79),Z2548,Z3742⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4026,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1108 85),Z1822,(R u127 Z2837 127)⟩,⟨Z404,Z1235,Z2042,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z613,(R u21 Z1452 21),Z2267,Z3500⟩,⟨Z943,Z1634,Z2606,Z3810⟩⟩,⟨⟨⟨Z155,Z4054,Z155,Z155⟩,(R Z1154 u151 151),(R u37 Z1879 37),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z499,Z1293,Z2058,(R u127 (R (R Z3263 u111 111) u123 123) 127)⟩,⟨(R (R u79 Z774 79) u111 111),Z1507,(R u46 Z2340 46),Z3560⟩,⟨Z980,Z1724,(R Z2646 u123 123),Z3871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3925,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1031,(R Z1760 u97 97),Z2767⟩,⟨⟨Z182,Z4110,Z182,Z182⟩,Z1195,(R u37 Z1959 37),(R u57 Z2923 57)⟩,⟨Z542,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R Z2164 u110 110) u122 122),Z3327⟩,⟨Z823,(R Z1575 u63 63),(R (R Z2483 u110 110) u111 111),Z3645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3952 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1077 21),Z1800,Z2799⟩,⟨⟨(R u79 Z335 79),Z4139,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1219,Z2017,(R u57 Z3112 57)⟩,⟨(R (R (R (R Z588 u10 10) u28 28) u44 44) u140 140),Z1428,(R Z2220 u123 123),Z3449⟩,⟨Z924,(R u127 Z1597 127),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3747⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4034,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u85 Z1112 85),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u127 Z2841 127)⟩,⟨(R (R Z429 u10 10) u137 137),(R u57 Z1248 57),Z2046,(R Z3206 u122 122)⟩,⟨Z617,(R u21 Z1462 21),(R Z2274 u124 124),Z3506⟩,⟨Z954,Z1646,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3816⟩⟩,⟨⟨⟨Z159,Z4058,Z159,Z159⟩,(R u85 Z1159 85),(R u101 Z1895 101),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R Z506 u78 78),(R (R (R (R Z1314 u10 10) u28 28) u58 58) u154 154),(R u57 Z2067 57),(R u127 Z3298 127)⟩,⟨Z794,Z1518,(R u46 (R Z2351 u14 14) 46),Z3602⟩,⟨(R Z988 u81 81),Z1728,Z2679,Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3931,Z35,Z35⟩,Z1039,Z1771,(R Z2776 u53 53)⟩,⟨⟨Z186,Z4116,Z186,Z186⟩,Z1200,(R u37 Z1970 37),(R u57 Z2927 57)⟩,⟨Z546,Z1381,(R (R Z2169 u110 110) u122 122),Z3353⟩,⟨Z897,(R (R Z1579 u15 15) u63 63),(R Z2487 u110 110),Z3663⟩⟩,⟨⟨⟨Z88,(R (R Z3959 u14 14) u78 78),Z88,Z88⟩,(R u21 Z1083 21),Z1811,Z2806⟩,⟨⟨(R Z349 u69 69),Z4150,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1223,Z2023,(R u121 Z3138 121)⟩,⟨Z600,Z1437,Z2251,Z3473⟩,⟨Z928,Z1608,Z2583,Z3753⟩⟩,⟨⟨⟨Z139,Z4040,Z139,Z139⟩,(R u21 Z1131 21),Z1865,Z2851⟩,⟨(R u65 Z446 65),(R u121 Z1265 121),Z2050,(R u127 Z3239 127)⟩,⟨(R u79 Z657 79),(R u85 Z1482 85),(R u46 (R u37 Z2284 37) 46),Z3522⟩,⟨(R Z960 u17 17),Z1653,Z2626,Z3822⟩⟩,⟨⟨⟨Z163,Z4068,Z163,Z163⟩,(R u85 Z1169 85),(R u46 (R u37 Z1907 37) 46),Z2892⟩,⟨Z515,(R Z1336 u122 122),(R u57 Z2080 57),Z3305⟩,⟨(R (R Z798 u14 14) u15 15),Z1527,Z2387,Z3608⟩,⟨Z995,(R Z1734 u33 33),Z2686,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3938,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u21 Z1046 21),Z1782,Z2791⟩,⟨⟨(R (R Z271 u5 5) u14 14),Z4124,(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,Z1205,(R u101 Z1985 101),(R u121 Z2940 121)⟩,⟨(R u79 Z551 79),(R Z1391 u123 123),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3373⟩,⟨Z903,(R u79 Z1585 79),(R u121 Z2516 121),Z3670⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4022,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1104 85),(R Z1815 u97 97),Z2825⟩,⟨Z400,Z1227,Z2030,Z3158⟩,⟨Z609,(R Z1445 u124 124),Z2258,Z3491⟩,⟨(R Z934 u81 81),(R (R (R Z1628 u28 28) u64 64) u160 160),(R Z2591 u122 122),Z3765⟩⟩,⟨⟨⟨Z150,Z4046,Z150,Z150⟩,(R u21 Z1141 21),Z1869,Z2862⟩,⟨Z455,(R u121 Z1277 121),Z2054,(R u127 (R (R Z3258 u111 111) u123 123) 127)⟩,⟨(R u79 Z756 79),Z1496,(R (R Z2325 u110 110) u111 111),Z3546⟩,⟨Z969,Z1657,(R Z2641 u123 123),Z3854⟩⟩,⟨⟨⟨Z174,Z4072,Z174,Z174⟩,Z1182,(R u101 Z1932 101),Z2902⟩,⟨Z522,(R Z1340 u122 122),(R u121 Z2102 121),Z3317⟩,⟨(R u79 Z809 79),Z1539,(R u46 Z2437 46),Z3613⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),Z1750,(R Z2695 u124 124),Z3910⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3922,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1019,Z1756,Z2764⟩,⟨⟨Z179,Z4105,Z179,Z179⟩,Z1192,(R u101 Z1941 101),Z2909⟩,⟨(R Z538 u15 15),Z1358,(R (R (R (R Z2141 u10 10) u44 44) u58 58) u170 170),Z3323⟩,⟨Z820,Z1553,Z2478,Z3639⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3949 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u85 Z1066 85),Z1797,Z2796⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z4133,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1216,(R Z2009 u111 111),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z558,Z1423,Z2211,Z3430⟩,⟨Z921,(R u127 Z1592 127),Z2551,Z3743⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4027,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1109 85),Z1825,Z2838⟩,⟨Z405,(R u57 Z1239 57),Z2043,Z3193⟩,⟨Z614,(R u21 Z1456 21),(R Z2270 u124 124),Z3501⟩,⟨Z944,Z1636,Z2610,Z3811⟩⟩,⟨⟨⟨Z156,Z4055,Z156,Z156⟩,(R u85 Z1156 85),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨Z500,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2062,(R u127 Z3292 127)⟩,⟨(R (R u79 Z775 79) u111 111),Z1511,(R u46 Z2341 46),Z3598⟩,⟨Z982,Z1725,Z2674,Z3872⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3928,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1036,(R Z1761 u97 97),Z2768⟩,⟨⟨Z183,Z4112,Z183,Z183⟩,Z1196,(R u37 Z1960 37),(R u57 Z2924 57)⟩,⟨(R u79 Z543 79),(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2166 u110 110) u122 122),Z3328⟩,⟨Z883,(R (R Z1576 u15 15) u63 63),(R (R Z2484 u110 110) u111 111),Z3649⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3953 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1078 21),Z1801,(R Z2802 u117 117)⟩,⟨⟨(R u79 Z343 79),Z4141,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1220,Z2019,(R (R Z3129 u53 53) u63 63)⟩,⟨(R (R (R (R Z589 u10 10) u28 28) u44 44) u140 140),Z1431,(R (R Z2221 u111 111) u123 123),Z3469⟩,⟨Z925,(R u127 (R u79 Z1598 79) 127),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4035,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1128,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2842⟩,⟨(R u65 Z434 65),(R u57 Z1251 57),Z2047,(R (R Z3207 u110 110) u122 122)⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R Z1470 u157 157),(R Z2275 u124 124),Z3517⟩,⟨Z956,Z1647,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3817⟩⟩,⟨⟨⟨Z160,Z4061,Z160,Z160⟩,(R u85 Z1166 85),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z2887⟩,⟨(R Z507 u78 78),Z1315,(R u57 Z2070 57),(R u127 Z3299 127)⟩,⟨Z795,(R Z1521 u14 14),(R u46 (R Z2353 u14 14) 46),Z3603⟩,⟨Z989,Z1729,Z2680,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3932,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1040,Z1773,(R Z2777 u53 53)⟩,⟨⟨Z187,Z4117,Z187,Z187⟩,Z1201,(R u37 Z1972 37),(R u57 Z2928 57)⟩,⟨Z547,Z1384,Z2170,Z3357⟩,⟨Z898,Z1580,Z2488,Z3665⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4017,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1084 21),(R Z1812 u97 97),Z2812⟩,⟨⟨Z353,Z4152,Z353,Z353⟩,Z1224,Z2025,(R u127 (R u121 Z3143 121) 127)⟩,⟨Z602,(R Z1442 u124 124),Z2253,Z3475⟩,⟨Z929,Z1609,Z2586,Z3754⟩⟩,⟨⟨⟨Z141,Z4041,Z141,Z141⟩,(R u21 Z1132 21),Z1866,(R u127 Z2852 127)⟩,⟨(R u65 Z447 65),(R u121 Z1268 121),Z2051,(R u127 Z3241 127)⟩,⟨(R u79 Z660 79),(R u85 Z1487 85),(R u37 Z2290 37),Z3524⟩,⟨(R Z962 u17 17),Z1654,Z2627,Z3823⟩⟩,⟨⟨⟨Z164,Z4069,Z164,Z164⟩,(R u85 Z1170 85),(R u46 (R u37 Z1910 37) 46),Z2893⟩,⟨Z516,(R Z1337 u122 122),(R u121 Z2093 121),Z3306⟩,⟨(R (R Z799 u14 14) u15 15),Z1530,(R (R Z2406 u15 15) u63 63),Z3610⟩,⟨Z1001,(R Z1735 u33 33),Z2689,Z3907⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u130 130),(R (R Z3943 u14 14) u78 78),(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,(R u21 Z1050 21),Z1785,Z2792⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4125,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,Z1206,(R u101 Z1987 101),(R u121 Z2941 121)⟩,⟨Z554,(R Z1392 u123 123),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3424⟩,⟨(R Z904 u17 17),(R u127 Z1586 127),(R (R (R Z2537 u81 81) u97 97) u117 117),Z3689⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4023,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1105 85),(R Z1817 u97 97),(R (R Z2827 u53 53) u63 63)⟩,⟨Z401,Z1228,Z2031,(R u46 Z3166 46)⟩,⟨Z610,(R Z1446 u124 124),Z2260,Z3495⟩,⟨Z936,(R (R (R Z1629 u28 28) u64 64) u160 160),(R Z2592 u122 122),Z3769⟩⟩,⟨⟨⟨Z151,Z4048,Z151,Z151⟩,(R u21 Z1142 21),Z1870,Z2863⟩,⟨Z488,(R u121 Z1280 121),Z2055,(R u127 (R Z3259 u123 123) 127)⟩,⟨(R u79 Z771 79),Z1500,(R u46 Z2330 46),Z3547⟩,⟨Z970,Z1658,(R Z2642 u123 123),Z3866⟩⟩,⟨⟨⟨Z175,Z4075,Z175,Z175⟩,Z1187,(R u101 Z1934 101),Z2903⟩,⟨Z528,Z1341,(R u121 Z2106 121),Z3318⟩,⟨(R u79 Z810 79),Z1541,(R u46 Z2439 46),Z3632⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),Z1752,(R Z2697 u124 124),Z3911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3923,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1020,Z1757,Z2765⟩,⟨⟨Z180,Z4106,Z180,Z180⟩,Z1193,(R Z1957 u110 110),Z2910⟩,⟨(R u79 Z539 79),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2147,Z3325⟩,⟨Z821,Z1554,Z2480,Z3641⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3950 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z1798,Z2797⟩,⟨⟨(R u79 Z331 79),Z4134,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1217,Z2011,Z3105⟩,⟨Z565,Z1425,(R (R Z2217 u111 111) u123 123),Z3445⟩,⟨Z922,(R u127 (R u79 Z1595 79) 127),Z2560,Z3745⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4030,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u85 Z1110 85),(R (R (R Z1839 u44 44) u52 52) u164 164),Z2839⟩,⟨(R u1 Z417 1),(R u57 Z1242 57),Z2044,Z3199⟩,⟨Z615,(R u21 Z1458 21),(R Z2272 u124 124),Z3503⟩,⟨Z945,Z1641,Z2613,Z3813⟩⟩,⟨⟨⟨Z157,Z4056,Z157,Z157⟩,(R u85 Z1157 85),(R u101 Z1889 101),(R (R Z2882 u52 52) u184 184)⟩,⟨Z501,(R (R (R (R Z1311 u10 10) u28 28) u58 58) u154 154),Z2063,(R u127 Z3293 127)⟩,⟨(R (R u79 Z776 79) u111 111),Z1513,(R u46 Z2343 46),Z3599⟩,⟨(R Z983 u81 81),Z1726,Z2676,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3929,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1037,Z1765,Z2770⟩,⟨⟨Z184,Z4114,Z184,Z184⟩,Z1197,(R u37 Z1961 37),(R u57 Z2925 57)⟩,⟨(R u79 Z544 79),Z1372,(R Z2167 u122 122),Z3351⟩,⟨Z894,(R (R Z1577 u15 15) u63 63),(R (R Z2485 u110 110) u111 111),Z3651⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3954 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1080 21),Z1808,(R Z2803 u117 117)⟩,⟨⟨(R u79 Z344 79),Z4144,(R u79 Z344 79),(R u79 Z344 79)⟩,Z1221,Z2020,(R u127 (R u121 Z3132 121) 127)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),Z1432,(R (R Z2222 u111 111) u123 123),Z3470⟩,⟨Z926,(R u127 (R u79 Z1599 79) 127),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3750⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4038,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1129,Z1845,(R u127 Z2849 127)⟩,⟨(R u65 Z437 65),(R u57 Z1254 57),Z2048,(R (R Z3209 u110 110) u122 122)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u85 Z1475 85),(R u46 (R u37 Z2278 37) 46),Z3519⟩,⟨(R Z957 u17 17),Z1648,(R (R (R Z2619 u52 52) u59 59) u179 179),Z3820⟩⟩,⟨⟨⟨Z161,Z4063,Z161,Z161⟩,(R u85 Z1167 85),Z1905,Z2888⟩,⟨(R Z510 u78 78),Z1325,(R u57 Z2074 57),(R u127 Z3300 127)⟩,⟨Z796,(R Z1524 u14 14),(R u46 (R Z2354 u14 14) 46),Z3604⟩,⟨Z990,Z1732,Z2683,Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3933,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1041,Z1774,(R Z2778 u53 53)⟩,⟨⟨Z190,Z4120,Z190,Z190⟩,Z1202,(R u37 Z1973 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z548,(R Z1389 u123 123),Z2185,Z3359⟩,⟨Z899,(R u127 Z1583 127),(R u57 Z2490 57),Z3666⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4018,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1085 21),(R Z1813 u97 97),Z2813⟩,⟨⟨Z370,Z4163,Z370,Z370⟩,Z1225,Z2028,(R u127 (R u121 Z3144 121) 127)⟩,⟨Z603,(R Z1443 u124 124),Z2254,Z3488⟩,⟨(R Z930 u81 81),Z1614,(R Z2588 u122 122),Z3755⟩⟩,⟨⟨⟨Z148,Z4042,Z148,Z148⟩,(R u21 Z1133 21),Z1867,(R Z2855 u117 117)⟩,⟨(R u65 Z449 65),(R u121 Z1271 121),Z2052,(R u127 Z3246 127)⟩,⟨(R (R Z669 u69 69) u78 78),(R u85 Z1490 85),(R u101 Z2320 101),Z3525⟩,⟨Z967,Z1655,Z2630,Z3824⟩⟩,⟨⟨⟨Z172,Z4070,Z172,Z172⟩,(R u85 Z1171 85),(R u37 Z1911 37),Z2899⟩,⟨Z520,(R Z1338 u122 122),(R u121 Z2096 121),Z3310⟩,⟨(R (R Z801 u14 14) u15 15),Z1533,(R (R Z2408 u15 15) u63 63),Z3611⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R Z1737 u33 33),Z2692,Z3908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R (R Z3944 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R Z1788 u33 33),Z2793⟩,⟨⟨Z285,Z4126,Z285,Z285⟩,Z1213,(R u101 Z1996 101),(R u121 Z2942 121)⟩,⟨(R u79 Z555 79),(R Z1393 u123 123),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3425⟩,⟨(R Z906 u17 17),(R u127 Z1588 127),Z2541,Z3690⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4024,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1106 85),Z1818,(R (R Z2830 u53 53) u63 63)⟩,⟨Z402,Z1230,Z2034,(R u46 Z3168 46)⟩,⟨Z611,Z1447,Z2262,Z3496⟩,⟨Z941,(R (R (R Z1631 u28 28) u64 64) u160 160),(R Z2593 u122 122),Z3773⟩⟩,⟨⟨⟨Z152,Z4050,Z152,Z152⟩,(R u21 Z1143 21),(R u37 Z1873 37),Z2869⟩,⟨Z489,(R Z1282 u81 81),Z2056,(R u127 (R (R Z3260 u111 111) u123 123) 127)⟩,⟨(R (R u79 Z772 79) u111 111),Z1501,(R u46 Z2332 46),Z3551⟩,⟨Z971,Z1712,(R Z2644 u123 123),Z3868⟩⟩,⟨⟨⟨Z176,Z4077,Z176,Z176⟩,Z1188,(R u101 Z1935 101),Z2906⟩,⟨Z532,Z1352,(R u121 Z2109 121),Z3319⟩,⟨(R u79 Z811 79),Z1544,Z2444,Z3633⟩,⟨Z1016,Z1753,(R Z2698 u124 124),Z3914⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z3924,(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,Z1027,Z1758,Z2766⟩,⟨⟨Z181,Z4107,Z181,Z181⟩,Z1194,Z1958,Z2911⟩,⟨Z541,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2152,Z3326⟩,⟨Z822,Z1558,(R (R Z2482 u110 110) u111 111),Z3644⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3951 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1076,Z1799,Z2798⟩,⟨⟨(R u79 Z334 79),Z4137,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1218,Z2016,(R u57 Z3111 57)⟩,⟨Z570,Z1426,(R (R Z2219 u111 111) u123 123),Z3446⟩,⟨Z923,(R u79 Z1596 79),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4032,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1111 85),(R (R (R Z1842 u44 44) u52 52) u164 164),(R u127 Z2840 127)⟩,⟨(R u1 Z420 1),(R u57 Z1245 57),Z2045,(R (R Z3205 u110 110) u122 122)⟩,⟨Z616,(R u21 Z1461 21),(R Z2273 u124 124),Z3505⟩,⟨Z946,Z1642,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3814⟩⟩,⟨⟨⟨Z158,Z4057,Z158,Z158⟩,(R u85 Z1158 85),(R u101 Z1891 101),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨Z505,(R (R (R (R Z1312 u10 10) u28 28) u58 58) u154 154),Z2064,(R u127 Z3294 127)⟩,⟨Z777,Z1515,(R u46 Z2346 46),Z3601⟩,⟨(R Z985 u81 81),Z1727,Z2677,(R (R Z3896 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z3930,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,Z1038,Z1770,Z2771⟩,⟨⟨Z185,Z4115,Z185,Z185⟩,Z1199,(R u37 Z1969 37),(R u57 Z2926 57)⟩,⟨(R u79 Z545 79),Z1373,(R (R Z2168 u110 110) u122 122),Z3352⟩,⟨Z896,(R (R Z1578 u15 15) u63 63),(R Z2486 u111 111),Z3661⟩⟩,⟨⟨⟨Z87,(R (R Z3957 u14 14) u78 78),Z87,Z87⟩,(R u21 Z1081 21),Z1809,(R Z2804 u117 117)⟩,⟨⟨(R u79 Z346 79),Z4146,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1222,Z2022,(R u121 Z3137 121)⟩,⟨(R (R (R (R Z591 u10 10) u28 28) u44 44) u140 140),Z1434,Z2250,Z3471⟩,⟨Z927,Z1606,Z2577,Z3752⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4039,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u21 Z1130 21),Z1846,(R u127 Z2850 127)⟩,⟨(R u65 Z441 65),(R Z1256 u17 17),Z2049,(R (R Z3210 u110 110) u122 122)⟩,⟨(R u79 Z656 79),(R u85 Z1481 85),(R u46 (R u37 Z2281 37) 46),Z3521⟩,⟨(R Z959 u17 17),Z1652,Z2623,Z3821⟩⟩,⟨⟨⟨Z162,Z4067,Z162,Z162⟩,(R u85 Z1168 85),(R u37 Z1906 37),Z2890⟩,⟨Z512,Z1331,(R u57 Z2076 57),Z3304⟩,⟨Z797,(R Z1525 u14 14),Z2383,Z3606⟩,⟨Z992,(R Z1733 u33 33),Z2685,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3936,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u21 Z1044 21),Z1775,Z2790⟩,⟨⟨Z191,Z4122,Z191,Z191⟩,Z1203,(R Z1983 u167 167),(R u121 Z2939 121)⟩,⟨(R u79 Z550 79),(R Z1390 u123 123),Z2188,Z3372⟩,⟨Z901,Z1584,(R (R (R Z2511 u17 17) u33 33) u53 53),Z3668⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4019,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1103 85),(R Z1814 u97 97),Z2816⟩,⟨(R Z376 u136 136),Z1226,Z2029,(R u121 Z3150 121)⟩,⟨Z606,(R Z1444 u124 124),Z2256,Z3489⟩,⟨(R Z932 u81 81),Z1620,(R Z2589 u122 122),Z3756⟩⟩,⟨⟨⟨Z149,Z4043,Z149,Z149⟩,(R u21 Z1140 21),Z1868,Z2859⟩,⟨(R u65 Z450 65),(R u121 Z1274 121),Z2053,(R u127 Z3252 127)⟩,⟨(R u79 Z751 79),(R u85 Z1493 85),(R u101 Z2322 101),Z3545⟩,⟨Z968,Z1656,Z2639,Z3825⟩⟩,⟨⟨⟨Z173,Z4071,Z173,Z173⟩,Z1180,(R u46 (R u37 Z1913 37) 46),Z2901⟩,⟨Z521,(R Z1339 u122 122),(R u121 Z2100 121),(R Z3316 u124 124)⟩,⟨(R u79 Z808 79),Z1537,Z2435,Z3612⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),Z1749,(R Z2694 u124 124),Z3909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R (R Z3945 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u85 Z1060 85),(R Z1789 u33 33),Z2794⟩,⟨⟨Z286,Z4129,Z286,Z286⟩,Z1214,(R u101 Z1997 101),(R u121 Z2943 121)⟩,⟨(R u79 Z556 79),Z1421,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3427⟩,⟨(R Z908 u17 17),(R u127 (R u79 Z1589 79) 127),Z2547,Z3692⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4025,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1107 85),Z1819,(R (R Z2832 u53 53) u63 63)⟩,⟨Z403,Z1231,Z2035,(R u46 Z3178 46)⟩,⟨Z612,(R u21 Z1449 21),Z2264,Z3498⟩,⟨Z942,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2594,Z3774⟩⟩,⟨⟨⟨Z154,Z4053,Z154,Z154⟩,(R u21 Z1144 21),(R u37 Z1875 37),Z2875⟩,⟨Z495,Z1288,Z2057,(R u127 (R (R Z3262 u111 111) u123 123) 127)⟩,⟨(R (R u79 Z773 79) u111 111),Z1504,(R u46 Z2335 46),Z3557⟩,⟨Z972,Z1723,(R Z2645 u123 123),Z3870⟩⟩,⟨⟨⟨Z177,Z4103,Z177,Z177⟩,Z1189,(R u101 Z1937 101),Z2907⟩,⟨(R Z533 u15 15),Z1353,(R Z2112 u97 97),Z3321⟩,⟨(R u79 Z812 79),(R Z1547 u78 78),(R u46 Z2450 46),Z3635⟩,⟨Z1017,Z1754,(R Z2699 u124 124),Z3916⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
