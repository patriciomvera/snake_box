import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 9002839869819446395028) (lf 6913040483) (lf 3162463)) (node (lf 46732801122309) (lf 1459212463857246212) (lf 8389500973) (lf 15302156388)) (node (lf 95119098552453) (lf 5302181903) (lf 16443547829) (lf 15772450916)) (node (lf 11611185293) (lf 9224371956933029675162) (lf 3227913) (lf 11611185293))) (node (node (lf 13221568645) (lf 12819341499) (lf 8707908163813707907236) (lf 3342703)) (node (lf 1794203) (lf 1468229558850871302) (lf 69826438291535) (lf 125355600674856)) (node (lf 10847144907794593103878) (lf 6510223377) (lf 17114816699) (lf 10847144907794593103878)) (node (lf 11745419407) (lf 139103053766869) (lf 3309861) (lf 11745419407))) (node (node (lf 9740061023700435124228) (lf 139100905971885) (lf 9076870068535266164902) (lf 126453501706256)) (node (lf 1318945) (lf 745551) (lf 60480388137040) (lf 14228676692)) (node (lf 97318121824393) (lf 119860996235458) (lf 9335178535360133824700) (lf 97318121824393)) (node (lf 3288670225) (lf 53332690001999) (lf 3178813) (lf 3288670225))) (node (node (lf 44532435656713) (lf 4228358177) (lf 15638241449) (lf 1925144)) (node (lf 1368227) (lf 6241755205) (lf 2007219) (lf 139652204838996)) (node (lf 1925295) (lf 9003002018649834291348) (lf 9408965512754617893054) (lf 1925295)) (node (lf 12550840499) (lf 53332690051105) (lf 3342663) (lf 12550840499)))) (node (node (node (lf 1335429) (lf 1515687) (lf 59930162520133) (lf 3293535)) (node (lf 12147925125) (lf 13758931077) (lf 110016824868412175078228012) (lf 1925155)) (node (lf 125905424130181) (lf 14966989007) (lf 2023655) (lf 15772467302)) (node (lf 8707709976289488437388) (lf 68725718605909) (lf 3178773) (lf 8707709976289488437388))) (node (node (lf 13221666949) (lf 4094124085) (lf 1892455) (lf 3277179)) (node (lf 12684894357) (lf 14564335815) (lf 140203773452463) (lf 138549740404776)) (node (lf 15503581351) (lf 123709085573265) (lf 68726792364093) (lf 15503581351)) (node (lf 8781505959783715618958) (lf 139103322218709) (lf 3309863) (lf 8781505959783715618958))) (node (node (lf 11342585993) (lf 1564735) (lf 7047274597) (lf 139647641436176)) (node (lf 6509830161) (lf 1679555) (lf 59380607877168) (lf 15436636262)) (node (lf 8560118005452542083208) (lf 50583239802900) (lf 69826438225983) (lf 8560118005452542083208)) (node (lf 97318524493969) (lf 69825364418639) (lf 3326271) (lf 97318524493969))) (node (node (lf 7674638256168252850316) (lf 4161241120) (lf 909419) (lf 11275624488)) (node (lf 29140078370853) (lf 14832771277) (lf 2023603) (lf 876630)) (node (lf 1417261) (lf 5839142982) (lf 17249042656) (lf 1417261)) (node (lf 29140480991253) (lf 53332622934048) (lf 3260747) (lf 29140480991253)))) (node (node (node (lf 2483101701) (lf 12416614568) (lf 59930162274341) (lf 3342691)) (node (lf 116560313360516) (lf 125908377247941) (lf 1067481769849749676) (lf 16912769148)) (node (lf 125906229436549) (lf 16040714383) (lf 8389615675) (lf 16913358972)) (node (lf 7449485359) (lf 68725718556749) (lf 3162395) (lf 7449485359))) (node (node (lf 4764803079) (lf 8389107765) (lf 495453140528414790) (lf 10939924496)) (node (lf 990895282853200012) (lf 972891882010476680) (lf 1144045712696983726) (lf 12080300084)) (node (lf 22542605918217) (lf 15101206673) (lf 563017030879117372) (lf 22542605918217)) (node (lf 3288719401) (lf 16980386013) (lf 3244331) (lf 3288719401))) (node (node (lf 11610988677) (lf 1564859) (lf 7047274537) (lf 12080021528)) (node (lf 15100813457) (lf 1925327) (lf 811091) (lf 17047249022)) (node (lf 876589) (lf 121510599237781) (lf 69826371108926) (lf 876589)) (node (lf 97318457376912) (lf 15101321435) (lf 3227973) (lf 97318457376912))) (node (node (lf 369322658980069395) (lf 1614019) (lf 1958123) (lf 1597603)) (node (lf 55528088969221) (lf 15906611405) (lf 1859795) (lf 125359358771296)) (node (lf 4094009381) (lf 1794139) (lf 3227907) (lf 4094009381)) (node (lf 29140413874196) (lf 141302345441489) (lf 3211601) (lf 29140413874196)))) (node (node (node (lf 4630683653) (lf 4094124059) (lf 486445941139210276) (lf 3342701)) (node (lf 2147688456) (lf 1630279) (lf 7449927759) (lf 13087604776)) (node (lf 1368103) (lf 53331750412305) (lf 17114833147) (lf 1368103)) (node (lf 11879702695) (lf 12839492372788973043788) (lf 3178789) (lf 11879702695))) (node (node (lf 22541666164743) (lf 12685107381) (lf 131407277777063) (lf 116557896908816)) (node (lf 1564827) (lf 1044953874766004360) (lf 7449976913) (lf 12080472116)) (node (lf 468400752277372936) (lf 5704933395) (lf 9445872513900345131228) (lf 468400752277372936)) (node (lf 26941055115281) (lf 16980353229) (lf 3227955) (lf 26941055115281))) (node (node (lf 11745239183) (lf 17114325167) (lf 860201) (lf 15033171992)) (node (lf 319523) (lf 1679437) (lf 2023669) (lf 126458065109076)) (node (lf 1433773) (lf 8117540287063797563540) (lf 9445881521099734106302) (lf 1433773)) (node (lf 3557187603) (lf 17114587355) (lf 3211591) (lf 3557187603))) (node (node (lf 46732801122323) (lf 1613893) (lf 8389501029) (lf 1335382)) (node (lf 88253503491431971867082756) (lf 6376005711) (lf 16980549861) (lf 138553498501216)) (node (lf 12685025453) (lf 6376087635) (lf 3326211) (lf 12685025453)) (node (lf 103915996881045) (lf 9445746397716005126304) (lf 3178845) (lf 103915996881045))))) (node (node (node (node (lf 155653) (lf 9002857884217955877012) (lf 13060772241828668530722) (lf 3211615)) (node (lf 10182836929063844724740) (lf 1459221259950268420) (lf 7315497005) (lf 15435874339)) (node (lf 125905692598437) (lf 7449862223) (lf 16443416757) (lf 138553766936676)) (node (lf 15906218149) (lf 1810525) (lf 3293449) (lf 15906218149))) (node (node (lf 11074117765) (lf 12685107355) (lf 9003056068993060733092) (lf 3252619)) (node (lf 12684845197) (lf 15503843527) (lf 69826438291503) (lf 126455112319016)) (node (lf 11745435815) (lf 12396644407632502292496) (lf 2072701) (lf 11745435815)) (node (lf 16040452263) (lf 14832853205) (lf 3326245) (lf 16040452263))) (node (node (lf 92918464454789) (lf 16980091061) (lf 9076870067985174806694) (lf 9664552976)) (node (lf 2214797329) (lf 876635) (lf 60480388137008) (lf 1597526)) (node (lf 128104984289447) (lf 1744981) (lf 9445872510601273245884) (lf 128104984289447)) (node (lf 401449) (lf 69825498701911) (lf 3277117) (lf 401449))) (node (node (lf 1771031555610981269512) (lf 4228259873) (lf 128108541542568) (lf 16912449560)) (node (lf 1466531) (lf 7315497029) (lf 2056439) (lf 15033172054)) (node (lf 1532067) (lf 52232641470535) (lf 141304359002337) (lf 1532067)) (node (lf 1532083) (lf 53332689952801) (lf 3162443) (lf 1532083)))) (node (node (node (lf 1597573) (lf 2023609) (lf 59930162520101) (lf 3318163)) (node (lf 14295408773) (lf 15369674949) (lf 139104127590605) (lf 1335403)) (node (lf 99517413499013) (lf 16040730831) (lf 2056315) (lf 138553901154406)) (node (lf 1433647) (lf 53332555767885) (lf 3227925) (lf 1433647))) (node (node (lf 13221798021) (lf 8389107771) (lf 61029808365639) (lf 3309947)) (node (lf 846764701211852940) (lf 15638143185) (lf 131407143362735) (lf 139649252048936)) (node (lf 1035923583082487970) (lf 15101206733) (lf 68727664902236) (lf 1035923583082487970)) (node (lf 1450033) (lf 15101305045) (lf 3326247) (lf 1450033))) (node (node (lf 9731940485) (lf 8523341883) (lf 57731273498665) (lf 286744)) (node (lf 1297089471455625232) (lf 1794253) (lf 1007715) (lf 1597547)) (node (lf 8560118009301034107016) (lf 46734747664404) (lf 69827176546398) (lf 8560118009301034107016)) (node (lf 97318390276241) (lf 12913153249393756520526) (lf 3350935) (lf 97318390276241))) (node (node (lf 7674638256168252850312) (lf 34088887386144) (lf 876643) (lf 12080021539)) (node (lf 55528357437477) (lf 15906513101) (lf 2056419) (lf 1925206)) (node (lf 3288703013) (lf 6308945990) (lf 3162371) (lf 3288703013)) (node (lf 33538661720085) (lf 53332622835744) (lf 3293515) (lf 33538661720085)))) (node (node (node (lf 4630585349) (lf 1531963) (lf 486445941139456068) (lf 3178861)) (node (lf 18143619751945) (lf 117111747289221) (lf 1135037413930401964) (lf 17046683683)) (node (lf 6641602578041397330052) (lf 8781650092566125265038) (lf 8523833435) (lf 17046683755)) (node (lf 4228243495) (lf 12839366271999406669900) (lf 3195163) (lf 4228243495))) (node (node (lf 4765048839) (lf 8389107757) (lf 495453140528414758) (lf 92368640737296)) (node (lf 990895282853150860) (lf 1044949476048404616) (lf 1076488969238724782) (lf 123157382692916)) (node (lf 26940786647049) (lf 1728595) (lf 68726725247036) (lf 26940786647049)) (node (lf 401455) (lf 139103053717709) (lf 3260715) (lf 401455))) (node (node (lf 13758472325) (lf 17114325179) (lf 860261) (lf 1597464)) (node (lf 15100813457) (lf 1794243) (lf 811059) (lf 14227783764)) (node (lf 483375) (lf 134704738771093) (lf 141304358985967) (lf 483375)) (node (lf 97318323159184) (lf 140202833862863) (lf 3293509) (lf 97318323159184))) (node (node (lf 1220629) (lf 1630403) (lf 1925347) (lf 14227767331)) (node (lf 29140078338053) (lf 15906480269) (lf 1859763) (lf 126458870415456)) (node (lf 7315234853) (lf 6376104027) (lf 3252619) (lf 7315234853)) (node (lf 32988905898004) (lf 9445746397716005191888) (lf 3244369) (lf 32988905898004)))) (node (node (node (lf 4630814725) (lf 8254890043) (lf 130307497435301) (lf 3211631)) (node (lf 17593863929864) (lf 56630687948871) (lf 7449927727) (lf 116559507521576)) (node (lf 56628003282983) (lf 6510223437) (lf 16980599003) (lf 56628003282983)) (node (lf 12819243183) (lf 123709890978005) (lf 3195173) (lf 12819243183))) (node (node (lf 22541666164741) (lf 139100906021045) (lf 9076870068535266394310) (lf 9664380944)) (node (lf 1826971) (lf 647245) (lf 7449976881) (lf 15772057652)) (node (lf 468400752277356552) (lf 6107619411) (lf 9445872513900345131196) (lf 468400752277356552)) (node (lf 3288702993) (lf 1826911) (lf 3277107) (lf 3288702993))) (node (node (lf 13892722831) (lf 2089151) (lf 15638257893) (lf 15301640216)) (node (lf 417827) (lf 5436448837) (lf 2056437) (lf 14227955796)) (node (lf 1417379) (lf 9003002018649834406036) (lf 9445881521099733975230) (lf 1417379)) (node (lf 3959840787) (lf 17114587343) (lf 3227975) (lf 3959840787))) (node (node (lf 29138736029701) (lf 55531042086981) (lf 7315693645) (lf 15033172003)) (node (lf 88255274378863047984037892) (lf 7449747535) (lf 16980549845) (lf 139653010145376)) (node (lf 11879686285) (lf 8255168603) (lf 3350935) (lf 11879686285)) (node (lf 6936804533563976614036) (lf 9445746397715736690848) (lf 3277149) (lf 6936804533563976614036))))) (node (node (node (node (lf 155655) (lf 9002857885867424645268) (lf 15504023779) (lf 3244383)) (node (lf 10182981044251920580612) (lf 14295867589) (lf 68726792429645) (lf 15436374118)) (node (lf 99517145063557) (lf 7449731087) (lf 17114783975) (lf 139653278580836)) (node (lf 15906349229) (lf 53332555817045) (lf 3326217) (lf 15906349229))) (node (node (lf 13221601413) (lf 9224227824150620029082) (lf 9003074083391570215076) (lf 3187075)) (node (lf 14832328845) (lf 126457663250626) (lf 110621361574202983892762670) (lf 11275165736)) (node (lf 127005338443943) (lf 15101206735) (lf 68727732019293) (lf 127005338443943)) (node (lf 16040583343) (lf 16980353243) (lf 3211559) (lf 16040583343))) (node (node (lf 9731907717) (lf 16980091053) (lf 1908841) (lf 15771762704)) (node (lf 53328528744465) (lf 1486246157188972620) (lf 60480387940400) (lf 15033983072)) (node (lf 8560118009301034123428) (lf 51132995510293) (lf 2089087) (lf 8560118009301034123428)) (node (lf 3288670225) (lf 69825498701903) (lf 3211583) (lf 3288670225))) (node (node (lf 6493974569610265067656) (lf 4094042145) (lf 1925227) (lf 17046683672)) (node (lf 1859747) (lf 7315628109) (lf 2023651) (lf 15301640278)) (node (lf 1925307) (lf 51682885648454) (lf 17249059068) (lf 1925307)) (node (lf 1482805) (lf 53332555735073) (lf 3195211) (lf 1482805)))) (node (node (node (lf 13020446852) (lf 1107989974287270054) (lf 55531981545509) (lf 3342687)) (node (lf 14295670933) (lf 14295801989) (lf 139104127590573) (lf 1925283)) (node (lf 125906229502117) (lf 16040714439) (lf 8523849851) (lf 139653412798566)) (node (lf 3288719399) (lf 68725987057749) (lf 3293461) (lf 3288719399))) (node (node (lf 7231862348606289805445) (lf 68723570860085) (lf 56631493189671) (lf 9663873040)) (node (lf 990879889287708812) (lf 15638143113) (lf 140203773255855) (lf 13087703092)) (node (lf 1384489) (lf 14027432081) (lf 68727664902204) (lf 1384489)) (node (lf 3288719401) (lf 139103322218701) (lf 3162411) (lf 3288719401))) (node (node (lf 11611021453) (lf 8523341871) (lf 860263) (lf 1335320)) (node (lf 1319057) (lf 1925325) (lf 1007699) (lf 1925315)) (node (lf 385069) (lf 50583239688212) (lf 69827176546366) (lf 385069)) (node (lf 97318457409704) (lf 12913288357932669026382) (lf 3178821) (lf 97318457409704))) (node (node (lf 7674638256168252833928) (lf 4161142816) (lf 1007723) (lf 12080930868)) (node (lf 29139809902597) (lf 14832738501) (lf 2056403) (lf 16912449622)) (node (lf 4094042157) (lf 15101272277) (lf 3187075) (lf 4094042157)) (node (lf 32988906012708) (lf 53332488618016) (lf 3342667) (lf 32988906012708)))) (node (node (node (lf 4630618117) (lf 4228358203) (lf 486445941139456036) (lf 3260781)) (node (lf 2147688468) (lf 125908377182341) (lf 1957999) (lf 17046986878)) (node (lf 8412490009117514285188) (lf 1712209) (lf 8523833403) (lf 17047576702)) (node (lf 7449468967) (lf 12839492374438441861204) (lf 3277089) (lf 7449468967))) (node (node (lf 1122313) (lf 68723570810925) (lf 468430992672604198) (lf 98965710602256)) (node (lf 1826977) (lf 1044953874094915720) (lf 1144045712696787118) (lf 125356405981236)) (node (lf 468400752277372964) (lf 5839167571) (lf 141304224768237) (lf 468400752277372964)) (node (lf 3288719377) (lf 14832804045) (lf 3309867) (lf 3288719377))) (node (node (lf 13758734477) (lf 17114325179) (lf 7047258153) (lf 14227767320)) (node (lf 1335331) (lf 1925339) (lf 679987) (lf 123159530176596)) (node (lf 876603) (lf 134705007206549) (lf 141304358887647) (lf 876603)) (node (lf 1466419) (lf 15101321423) (lf 3342661) (lf 1466419))) (node (node (lf 29138736029715) (lf 1728707) (lf 2056427) (lf 14228414548)) (node (lf 55528894341157) (lf 8707854109071898083468) (lf 1728691) (lf 15033262176)) (node (lf 7315365933) (lf 6241869907) (lf 3260675) (lf 7315365933)) (node (lf 99517816152213) (lf 8302034753247350751392) (lf 3293521) (lf 99517816152213)))) (node (node (node (lf 10000343173) (lf 4228341811) (lf 9003074085041039229124) (lf 3285391)) (node (lf 155037179789339) (lf 56630687883271) (lf 8523735119) (lf 11274993704)) (node (lf 56627600613383) (lf 53331750395921) (lf 16980598971) (lf 56627600613383)) (node (lf 11879702671) (lf 139103322218715) (lf 3227941) (lf 11879702671))) (node (node (lf 22541666230281) (lf 16980091067) (lf 9076870068535266394278) (lf 123154966773776)) (node (lf 14966546575) (lf 745549) (lf 7449747505) (lf 138550545711156)) (node (lf 97318121824421) (lf 5839151123) (lf 9445872513900345000124) (lf 97318121824421)) (node (lf 401453) (lf 53332690034775) (lf 3309875) (lf 401453))) (node (node (lf 13892968591) (lf 17114325167) (lf 128108608659625) (lf 15435874328)) (node (lf 811043) (lf 6241787981) (lf 2007267) (lf 15772319828)) (node (lf 1925293) (lf 9002984002601856041108) (lf 9445881521099197104318) (lf 1925293)) (node (lf 11289668610479358230546) (lf 1843297) (lf 3260743) (lf 11289668610479358230546))) (node (node (lf 46730922074117) (lf 55530505150469) (lf 7315693613) (lf 15033720928)) (node (lf 88255274414894044026257412) (lf 6375989319) (lf 16980549813) (lf 126459138850916)) (node (lf 15906250925) (lf 6376087579) (lf 3178761) (lf 15906250925)) (node (lf 9002857885867424759972) (lf 9445746396616225063072) (lf 3293533) (lf 9002857885867424759972))))) (node (node (node (node (lf 1161947396767268868) (lf 1564857) (lf 1876069) (lf 3277151)) (node (lf 10182981059645083369476) (lf 15369609413) (lf 68726792429613) (lf 876579)) (node (lf 125906229469349) (lf 4058707078566841466894) (lf 2089207) (lf 15435915366)) (node (lf 15906218125) (lf 68725987057755) (lf 3293455) (lf 15906218125))) (node (node (lf 11074183301) (lf 1548349) (lf 9003074085041038983332) (lf 3219847)) (node (lf 14832607387) (lf 14564253893) (lf 140203773452495) (lf 15771959336)) (node (lf 15503532199) (lf 14027448465) (lf 68727732019261) (lf 15503532199)) (node (lf 16040452239) (lf 123709890928845) (lf 3227943) (lf 16040452239))) (node (node (lf 11342520453) (lf 1135011022429913260) (lf 7047274597) (lf 138548129792016)) (node (lf 6509830169) (lf 1695949) (lf 60480119504944) (lf 15302418532)) (node (lf 8560081976655523119240) (lf 50583239802948) (lf 69827243532351) (lf 8560081976655523119240)) (node (lf 401425) (lf 69825364451415) (lf 3277119) (lf 401425))) (node (node (lf 7674566190327676371080) (lf 4161241136) (lf 893035) (lf 11274616867)) (node (lf 1351717) (lf 14027432133) (lf 2023635) (lf 15435874390)) (node (lf 1053944579064430754) (lf 6308946002) (lf 17249059040) (lf 1053944579064430754)) (node (lf 33538661834773) (lf 53332622934096) (lf 3244363) (lf 33538661834773)))) (node (node (node (lf 1409359877) (lf 12416622761) (lf 57731139018789) (lf 3162467)) (node (lf 117110136283269) (lf 15369543813) (lf 139104127393965) (lf 16912449571)) (node (lf 125905692565637) (lf 16040845519) (lf 8389615707) (lf 16912449643)) (node (lf 4228259887) (lf 68725987057741) (lf 3326229) (lf 4228259887))) (node (node (lf 2617319431) (lf 4094074925) (lf 61029808136231) (lf 9663963152)) (node (lf 990895282853200020) (lf 1044953874766020804) (lf 1144045712696983758) (lf 116560312827956)) (node (lf 26940786663461) (lf 123709085556881) (lf 68727664771132) (lf 26940786663461)) (node (lf 26941189333009) (lf 15101305037) (lf 3195179) (lf 26941189333009))) (node (node (lf 13758505101) (lf 1432213954964701230) (lf 7047274537) (lf 11274616856)) (node (lf 1843361) (lf 1695939) (lf 1007667) (lf 16913031292)) (node (lf 483373) (lf 134705007239381) (lf 69827176415294) (lf 483373)) (node (lf 97318457409680) (lf 140202833862875) (lf 3195205) (lf 97318457409680))) (node (node (lf 3422724115) (lf 4026925088) (lf 1941739) (lf 1597475)) (node (lf 55528894308389) (lf 15906480325) (lf 2056371) (lf 17046683734)) (node (lf 7315267629) (lf 15034163412) (lf 3195139) (lf 7315267629)) (node (lf 32988906012692) (lf 141302345474265) (lf 3178833) (lf 32988906012692)))) (node (node (node (lf 2483200005) (lf 4094124083) (lf 468429893160960036) (lf 3309933)) (node (lf 1677885448) (lf 8412670172895966150788) (lf 8523735143) (lf 98967321215016)) (node (lf 8412526040113556504708) (lf 6510223439) (lf 114248139091603012690067514) (lf 139654889193596)) (node (lf 7449600047) (lf 12839492374438441861196) (lf 3326241) (lf 7449600047))) (node (node (lf 13745036271623) (lf 11658900734477227950124) (lf 495453140528185382) (lf 13087408144)) (node (lf 1269903) (lf 1044953874766020744) (lf 7449976937) (lf 126455917625396)) (node (lf 468396903785332744) (lf 6107603027) (lf 141304224653533) (lf 468396903785332744)) (node (lf 3288703017) (lf 16980353237) (lf 3326251) (lf 3288703017))) (node (node (lf 1216014783430647814) (lf 1564847) (lf 7047258153) (lf 704536)) (node (lf 303139) (lf 1053962173398220994) (lf 67076786634802) (lf 125358553464916)) (node (lf 10994736881380318609442) (lf 9003002018649834406084) (lf 9445881521099734106334) (lf 10994736881380318609442)) (node (lf 3959857203) (lf 17114603743) (lf 3162439) (lf 3959857203))) (node (node (lf 46730922074131) (lf 1859779) (lf 1941613) (lf 704547)) (node (lf 55528894275589) (lf 5436465223) (lf 9224480056518695862450) (lf 15772418144)) (node (lf 11879686309) (lf 8255152219) (lf 3293443) (lf 11879686309)) (node (lf 103916265447589) (lf 9445746397716005191840) (lf 3342673) (lf 103916265447589)))) (node (node (node (lf 11074084997) (lf 8254906427) (lf 9003074085041039229092) (lf 3309935)) (node (lf 1532059) (lf 1468220762757849094) (lf 8523735087) (lf 123156577386536)) (node (lf 10846892702916925472774) (lf 5436448785) (lf 17114816731) (lf 10846892702916925472774)) (node (lf 16040468655) (lf 15101305051) (lf 3260709) (lf 16040468655))) (node (node (lf 9739988966106397196292) (lf 12685058221) (lf 9076843046387410583718) (lf 125353990062096)) (node (lf 999903581619568782) (lf 876621) (lf 7315529777) (lf 139650057355316)) (node (lf 101716705222823) (lf 14698586323) (lf 9445872513899808129212) (lf 101716705222823)) (node (lf 3288702993) (lf 69825498701915) (lf 3326259) (lf 3288702993))) (node (node (lf 1187857) (lf 4228358193) (lf 15638257833) (lf 876568)) (node (lf 1351843) (lf 7315529805) (lf 2007251) (lf 138552693194836)) (node (lf 1433763) (lf 9003002017000365523092) (lf 9445881518900173848766) (lf 1433763)) (node (lf 1482931) (lf 53332690051153) (lf 3293511) (lf 1482931))) (node (node (lf 46732801155093) (lf 55531042021381) (lf 8389501005) (lf 15301640227)) (node (lf 99517413531813) (lf 7449731143) (lf 16443547861) (lf 15301697636)) (node (lf 12684992677) (lf 14698569883) (lf 3211529) (lf 12684992677)) (node (lf 9002857885867424759956) (lf 1859683) (lf 3342685) (lf 9002857885867424759956))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd9228bc46d0a2d 0x25238cc29b0782 0x1384102471b80fe 0x42c11f81fb83f6) (w 0x4140fd42058112 0x14342a7471d8112 0x1c8619a83668e3f 0x1c8e29584cd068d)) (q (w 0xaca392c4cd0a9d 0x140c14b472788be 0x136c29f47298a02 0x1fc0f7453f8a86) (w 0x108426e84268a87 0x109e24b854c8843 0x1cae1ea83d105ad 0xd62396c4d506cd))) (q (q (w 0xd6a1acc36109be 0x13ec29c836189da 0x13ec28c85388e5f 0x1cce19a83488e63) (w 0x7fa39ac50d0a5d 0x10c239bc4d90416 0x189c2f247398802 0x185630e86148e77)) (q (w 0x131a39ec5190a79 0x14342a5473f889a 0x1d0e266854a8e83 0xa141ab474586ca) (w 0x1d26286854c8e8f 0x59a29dc5190a75 0x37c07f81070e02 0x1cf62b1873c8e97)))) (q (q (q (w 0x7fa2c9c6270b25 0xa141ac474d89d2 0xe0c23b85408e9f 0x1d4e0c181668ea3) (w 0x1d5627e84fb0d5d 0x17aa3abc4530991 0x55c16285b50c16 0xc0418287448eb3)) (q (w 0x55c2bd85b68603 0x16de19a834a860b 0x14f23a2c4d3082d 0x59a3adc24309fa) (w 0x114c32d475d8a3a 0x1d8628c86648ebf 0x49c220c5090881 0x1d9612181fe8ec7))) (q (q (w 0x1d9e27d808d03be 0xd7a129c25302cd 0x105a3b4c20309ea 0x3840a4476b8802) (w 0x11dc29f476d81be 0x1dc626a834a8edf 0x15422dac5b502ad 0xec43ad4773892e)) (q (w 0x100424b84308eeb 0x1de626d855a8eef 0x1d923bdc72506cd 0x7ca3b2c1df09fa) (w 0xed43a7477d81de 0x1e06060826e8eff 0x108a3c1c1c704dd 0x13540f747858516))))) (q (q (q (q (w 0x1e2628c85568f0f 0x16c43c5c6230ae1 0x60c249478d800e 0x59a3c7c41d0846) (w 0x179a11dc23b0482 0x1e2e16280070f16 0x10523c8c6230bcd 0xf0c1b247938996)) (q (w 0x1e5e245841c8f2b 0x8f611e824502cd 0x105a3ccc02905e9 0x15ec2bc479b81de) (w 0xd1c26884128af3 0x1e760f184f68af7 0x4d23cfc2790839 0x1e8e22a87a181de))) (q (q (w 0x14aa3d2c0890ec9 0x14840b347a78a1a 0x1eae118826e8f53 0xfaa3d6c4810a59) (w 0x15c400347af8642 0xf404c45718ae6 0x1ec6118852e8ae7 0x7f23d9c2e30a55)) (q (w 0x4940b347b583be 0x1e363c681568f6f 0x1fc3dcc4cf03dd 0x1ee23ddc7b10462) (w 0x55a3dec7b10462 0x133429545b18b62 0x132c20947bf8692 0x179e2f382c48f83)))) (q (q (q (w 0x8e611f823902cd 0xd1c3e1c4cd0a5d 0x1f1e1dd85608f8b 0xf643e4c0a10701) (w 0x70c3d147cb8a3e 0x1f3e066806c8f9b 0x7c23e8c17f03fd 0x123420f47d380fe)) (q (w 0x1f5e1c583468fab 0x15ae2b6856b000d 0x1f1a2b6c4750f51 0x36c3e947a98a16) (w 0xf642b047c781ae 0x1f6e03980948fb3 0x108a3eec5190ab1 0x11e429547df852a))) (q (q (w 0x1f8e12d85608fc3 0x14ba3f2c07b0135 0x18942c847e7899e 0x1fa614a83588b23) (w 0x1fae34e83c30d55 0x14b23f6c2550ac1 0x180a3f7c481046a 0x91a39dc2c50e76)) (q (w 0x14843f642238446 0x1fc624f854a8fdb 0x1fce21182ef083d 0x130a3fac27906b1) (w 0x7c15c47f788ee 0x1fee26984148ff3 0x134421847fd83e2 0x2fa400c3690fff)))))) (q (q (q (q (q (w 0x9c39b480380ba 0x1cde26c81df0f6a 0x152a402c05900d5 0x1340594807892e) (w 0x202e1eb855a9013 0x173a406c4010865 0x39c0fd45cf8c4e 0x204618684b4901f)) (q (w 0x204e25084a30eb1 0x10ca40ac4050879 0x132c2184817892e 0x206e19583fc9033) (w 0x1aec395481d875a 0x7e4212472b8d5a 0x207e23c852c83f3 0x208624a82990885))) (q (q (w 0xd62411c4790831 0x1640d448258706 0x20a6094820c904f 0x152a415c33306d1) (w 0xe0c39a482d892a 0x20c604f8224905f 0x7ea419c279082d 0x2ba00ec01d003e)) (q (w 0x125c36c4835813e 0x20e624b8740906f 0x20ee26e84f303f9 0x20f626e84f30401) (w 0x94a2bcc579000d 0x444100425384b2 0x68c106483f8a02 0x210e14c83649083)))) (q (q (q (w 0x130a3e8c7d10401 0x89c4074845892e 0x211e24a8560901f 0x10d2424c0230165) (w 0x16c189484b8802 0x213e0e28646909b 0x1742428c3a906b5 0xa0c3c8c2c50f22)) (q (w 0x215623c847f10a7 0x157a42bc4eb0849 0x4522aec55d09c6 0x157e06f80230302) (w 0xa92257c471095d 0x11c425942a584e6 0x12c623884b08967 0xa5a1a0c2750681))) (q (q (w 0x9c4394429784e2 0x4ae070812a8e53 0x124225ac4710969 0x11bc249449188de) (w 0x45606f81148927 0x45a089c0df0225 0x11c4408411781be 0x122623384889023)) (q (w 0x48208fc0d9023d 0x36c0ee412181b2 0x3e606b80f883bb 0x100a252c4690949) (w 0x35c07d440388d6 0x3f606b80fc81f7 0x1f523c2c4ff0f09 0x82c39b47d589f2))))) (q (q (q (q (w 0x1cde27f87de8417 0x2152180c3c90601 0x11a440947df88ce 0x15de2bb80069027) (w 0x1a2b7c56f000d 0x16b40ab40078aea 0x16b62d781568aeb 0x7720abc5b302ad)) (q (w 0x16ec0ee45af8b72 0x16e62de81dc8b67 0xb120eec5bf03b9 0x179416245bb8bc6) (w 0x16fe2f482c48b7b 0xb122f1c5eb0589 0x184420142c58bda 0x100e30784028bcb))) (q (q (w 0x145a2f4c6290a2d 0x18942eb45178c56 0x17ae31286008baf 0x16ea2bac6250ae9) (w 0x189420145bb8c4a 0x166e313859a8807 0x16b22b7c6270add 0x189c2de45ad8c4e)) (q (w 0x160631185808b7b 0x16722c5c6230b15 0x188c2d3459d8c46 0x174631185d08b4f) (w 0x16ba2edc6230bb5 0x18742cf45af8c46 0x177630e85dc8b3f 0x55a003c61d000d)))) (q (q (q (w 0x18742df41578c3a 0x160e30585828b7f 0x16322c3c60b0b0d 0x182c2e9458d8c16) (w 0x177e30585de8ba7 0x17f22f6c60b0be9 0x182c30445f58c16 0x15de30585768bfb)) (q (w 0x17222f1c60b0bc5 0x172c2d145c98b96 0x16ae2e585aa8b47 0x163a2c2c5cb0b09) (w 0x172c2cb458f8b96 0x7762e581dc8b2f 0x322e5c6cd0019 0x9d400642cf859e))) (q (q (w 0x9c6138800c84eb 0x32300c66f0019 0x9cc00646098d96 0x9de13b800c84e7) (w 0x32164c2c90019 0x1a6400642d385a6 0x183e363800c8c17 0x32308c6c10019)) (q (w 0x1b44006461d8d9e 0x1896361800c8c47 0x32313c6c90019 0x1b1400646298ca6) (w 0x194e356800c8c57 0xb5a006c6370019 0x2c16b46378ce2 0xb5e34686368017))))))) (q (q (q (q (q (q (w 0x18022e5c68d0b95 0x1a2c304460181aa 0x9de07282768c13 0x100a2f2c0dd0bc9) (w 0x19a4305440381ba 0x183e340860e8c17 0x1872308c6750c21 0x1a54311461d8d22)) (q (w 0x189633c86248c47 0x18a2313c6850c4d 0x19f431546298c9a 0x18de33686528c57) (w 0x1ff2006c6310019 0x11dc212463181de 0x3bc20c46538a66 0x3bc3a281ec8cdf))) (q (q (w 0xd6414682748ce3 0x1a6627d83a906b6 0x1ab60ec81d70f19 0x1b060f981ef01da) (w 0x8043e8801f0229 0x1b16284843e8d87 0x61429e46c7824e 0x13b4365c4910d93)) (q (w 0x13ec1ad835905de 0x1b3e1d486cd8e5e 0x119c0b782e30eb1 0x1ada368c415082e) (w 0x71c136472f892e 0x1ff608282008e8b 0x1ad242ac4fd03be 0x114c382485988a6)))) (q (q (q (w 0x2176229870290b7 0x10f2365c6cb0a71 0xf409d485f824e 0x3bc0f641c5838a) (w 0x218e13c835e90c3 0x219640f84cf10c1 0x2ca433c5cd0501 0x132c29548698abe)) (q (w 0xcdc3c5486b882a 0xc6c1f6478b8672 0x1dc63b881ee90db 0x14fc29e817d0eb9) (w 0x21be3dc852e8ebb 0x1e3608d811d0f19 0x130a438c5190ab5 0x4d2439c477092a))) (q (q (w 0x8da43ac0e70232 0xb1243bc5750b82 0x152a43cc3170636 0x150243dc8790a26) (w 0x13c101849109de 0x21f6059855f009a 0x11ec260487f89fa 0xfb43a884c89103)) (q (w 0x220e0f088308ea3 0x130a442c1c304dd 0x4d2443c46708d2 0x1222444c0d901ae) (w 0x135a445c5e30c2e 0xe141a3488d8812 0xe141df83e8911f 0x224e03b80949123))))) (q (q (q (q (w 0x26401d80390ae2 0x224418d83170bce 0x13241c1876e912b 0x1254263489787da) (w 0x48414f84309133 0x4d42d485d90326 0x104420485770ade 0xe0c1a4834700ee)) (q (w 0x226e26184770a82 0xeec2de838507d1 0x65c12785610b8a 0x96c44d8215092a) (w 0x1b94136826f0a0e 0x26401d80390f16 0x31c3a883170636 0x222427e85450a32))) (q (q (w 0x226e22c86d3110e 0x31c3778895112d 0x2224443889b0ace 0x2256369845907ba) (w 0x21fa44dc38b10d9 0x21fe31d83b7011a 0x227609680c1018a 0x104c20a80f10501)) (q (w 0x16ec2fc8398913f 0x228e1db85409143 0xc8443f80cd0c75 0xf742b3889710ff) (w 0x116444a889d025a 0x146443f8750912f 0x1164096889d112e 0x1d1a43fc89509fa)))) (q (q (q (w 0x104426447478766 0x21fe121887e912b 0x225e38a800b0c45 0x2276025804500d9) (w 0x1b2452c4770981 0x12c022800b064e 0x119c23484c0914f 0x37420a867e9153)) (q (w 0xc0c26048ab81ae 0x21fe0e1887e915b 0x104a457c38d0f4d 0xe341f648b188f2) (w 0x11b4296870e9167 0x143440f48b588ce 0x22be23c88ae916f 0x143c10d830510f1))) (q (q (w 0x22e6299852b07da 0x22ee23c838d10d5 0xb14263830307d5 0x227a45ec88710f2) (w 0x1e46265850f0f22 0x130c13681971171 0x221c45d847901d6 0x11b429548b9871a)) (q (w 0x106401d82809177 0x85438f48bf8276 0x9b2460c4a5060a 0x22fc07588c1032e) (w 0x173430d889f0802 0xf7c45e85bb0b7a 0x207c295838707ca 0x130c18b831b0f22)))))) (q (q (q (q (q (w 0x221c44484790992 0x1e46288852e8c37 0x70c30d80c71171 0x116433b86e50dda) (w 0x46c219461b90fe 0x6442a6487f8936 0x77c101489f831e 0x22f600c84189173)) (q (w 0x17522f7c5bb0bdd 0x22fe00c82810af2 0x23062b58589010d 0x21c2413c257104d) (w 0x11ac20a48c384b6 0x8742d785b0918b 0x232610b84d6918f 0x14ca45dc4671175))) (q (q (w 0x9ec2bd48cb82da 0x8ac3c848cd890a 0xb6c3e0852a919f 0x63440648d1890a) (w 0x1f404d48d38322 0x100420a48d58076 0x2366181843091af 0x175414048db85fa)) (q (w 0x237e16d828091bb 0x22f2470c4010825 0xb9420c48bd81e2 0x1dc1cc48e385c2) (w 0x179c2df85710bf6 0x239e12188b891cb 0x23a610184ef0a79 0x23ae23684690a95)))) (q (q (q (w 0x23b612585150a9d 0x23a2477c2e50825 0x140c36f48e989fa 0x23ce23b853891e3) (w 0xf141f582fb0a95 0x231623388c491eb 0x23de243816d0a59 0x135a47cc24b04d1)) (q (w 0x14b2205c5250816 0xac13847c18f82 0x121c3c988f691f7 0x23f600b813691ef) (w 0x232a47fc00b0c1d 0x15a42ad48cb82de 0x3c401d813a9203 0x23c627e88f09207))) (q (q (w 0x22e2482c08d06bd 0x37c47d486990d2 0xb6c16f857a91f7 0x15e02b80628af7) (w 0xfa2031c5150a99 0x143c2974907871a 0x23e611588f89213 0x242e0d681b70b69)) (q (w 0x9b2486c08d11cd 0xedc376490f849a 0x1bac00586249223 0x93a48ac3db1227) (w 0x13ac2b049178b8e 0x246e19b83469233 0x106248ec51d0a81 0xefc2f1491f81d6))))) (q (q (q (q (w 0xcdc4474921878a 0x248e23c84c8911f 0x7f218ec31d07d9 0x802492c0e301be) (w 0x157c055492789de 0xb6c20949298406 0x24b6287852a9257 0xaba497c23304dd)) (q (w 0xaba498c2b70042 0x22642ae4933852e 0x20a612b88289133 0x24d6046823903fd) (w 0x1a8249bc30b0969 0x234c1364939841e 0x236e46d83ea9277 0x185a49ec033053d))) (q (q (w 0x1c8a30bc2830ba6 0x10c2242c48504f6 0x236c391c2fb05ee 0x6ee0dd826e91b7) (w 0xd3249fc1230419 0x14b24a0c27f00fa 0xa2c08a49438462 0x251e28387dc928b)) (q (w 0x1f024a4c3a906b1 0x2536118894b88f2 0x13224a7c4530d41 0xc841f649518642) (w 0x2516146894492a7 0xa0a4aac3150565 0x21124abc56b0b9a 0x256e23b8959889a)))) (q (q (q (w 0xd62420c1a51081 0x1fc1a44945928a 0x257e24e854a92bb 0x15b2180c301060d) (w 0x94c2ae855b1082 0xdb41458356860f 0x25161b6894492c3 0x22441f49638402)) (q (w 0x259e0e384c692cb 0x25a620084470829 0x2d605a80bb0159 0x232e11988cb04dd) (w 0xde61b983790691 0x135a4b5c23110c9 0xa341ac496d8a1a 0xa8c21d496f8116))) (q (q (w 0xd724b8c505094e 0xd7a4b9c4ff0516 0xf5c2ae441b8836 0x228e27d88a292eb) (w 0x1dd2498c9311265 0x10143c249338a32 0x25e6145842092ef 0x51a4bdc0c707d1)) (q (w 0x9b24bec0e70356 0xbbc248497f8382 0x260e29384129303 0xfca4c2c0cf07ed) (w 0x10724c3c3150776 0x13ec3a349898516 0x262e06287ae8e8f 0x1d224c6c4771145)))))))) (q (q (q (q (q (q (q (w 0x1cc2db498f892e 0x264e01e809a9323 0x124a4cac28b06b1 0x10142114997830e) (w 0x266e1ea83f49333 0x2676184830b0ab9 0xbac1ab84ed0a71 0x2c2173c4fb05ce)) (q (w 0x8cc3d6499f809e 0x26860e184c68f5b 0x10824d1c23103d9 0xe341a349a581ce) (w 0x26a60648744934f 0x13224d5c1c304cd 0x1f8a4d6c54108ee 0x125428c89af8a0e))) (q (q (w 0x13ec1ab49b18776 0x6ac13349b38752 0x140410049b58492 0x99a4dcc1df136f) (w 0x169c09049bb843e 0x26fe10781fe937b 0x270610781071371 0x9a24e1c45f0d8d)) (q (w 0x2c30849c58462 0x95444149c78dba 0x220e0cf84b484ab 0x78608381e103f9) (w 0xda24e4c5090419 0xdcc16249cb866a 0x14243ce49cd85ca 0x273e01581128f3b)))) (q (q (q (w 0x10c421a8195023d 0x274e20286c693a3 0x2472426c3271099 0x15e248ec167047a) (w 0x1f124eac0790102 0x2c31449d7871a 0x158c40549d98cc2 0x15024edc4ed09ce)) (q (w 0x13c426f84ed03f2 0x2776129894683f3 0x14e40c2822102cd 0x1ab40f749df8a7a) (w 0x4040e581468d5b 0x11744e949e18086 0x278e0b9853293a7 0x69e0d383110965))) (q (q (w 0xc4611a89e303d9 0x268a4f1c2f70541 0x279633580d701b6 0xd7a4f3c0890c01) (w 0x23c3fe49e9905e 0x70c44447fd8a06 0x1d9e10787669113 0x7ea414c5091051)) (q (w 0x11e443549eb8472 0x1a3c19a896c93db 0x36c28184fd0ce6 0x414300496d81ba) (w 0x83c0ef896d0402 0x4144f5496d93ce 0x96c10681230c02 0x3544b686930a0e))))) (q (q (q (q (w 0x279c10781df0d12 0xeec1b3496d8cee 0x4a440a49e78ac2 0x37406c8816902b) (w 0x222622c8888902f 0xd9a4b6c96d0cce 0x2c30047438e86 0x27be08687d493d7)) (q (w 0x11dc4f8c2270a81 0x1324137838313e7 0xc8406489f587da 0xeec2ae49f7838e) (w 0xf0c2a549f9892a 0xe3439949fb8a1a 0x27fe24a84c093fb 0xd7a4f2c96d13c9))) (q (q (w 0x1302500c4ff0516 0x280e14c82b3062a 0x1f1e4b687c70cd5 0x12423b7c2270edd) (w 0x13e4502c2f3030e 0x281e29e853f0166 0x19ac06b80db03e1 0x1f1c3254a0992da)) (q (w 0x282e1db853c8f8f 0x1fd2506c4ed06bd 0x89c0f647f580e6 0x282e28c8a0a941f) (w 0xff2508c1c91009 0x144c26b43098612 0x284e06e80db0676 0x25ea1ccc2dd0731)))) (q (q (q (w 0xdb4428497b8786 0x19cc27d88518666 0x28564f2868f0f8e 0x274c341844d102d) (w 0x61c24888890cce 0x142c14c88a305e6 0x37450a84d706ca 0x19cc1db80cf0166)) (q (w 0x1cc4f2868f0f8e 0x36c06b81ed044e 0x205e4b6866b1412 0x1806317804b0c01) (w 0x2cc2a3826d038e 0x282403983b7019e 0x25b433581ed044e 0x135a50ac0db01ae))) (q (q (w 0x13ec06e8a1510a2 0x279434787c70ce6 0x205c50480db00e6 0x2144061860090a3) (w 0x25ec33d80cf0166 0x1cc1db81ed044e 0x1a3c06b80db1412 0x19ac3e3867313ca)) (q (w 0xff2300c64b12da 0x13343ca4a1586da 0x16ec3cac8f505ee 0xfac1cc82dd0bf2) (w 0x1a1c1e18a13018e 0x180432587c713ca 0x205628488149427 0x27c33f868302ce)))))) (q (q (q (q (q (w 0x11142268495009a 0x131405980af0eae 0x99417282dd0992 0x17e40f685bb044e) (w 0x30c03983950c5e 0x28241e483c70182 0x284c33d881710a2 0x35406d86010706)) (q (w 0x279434380d70d12 0x192c4b6866b0f8e 0xea4507873c872b 0x19cc27d80d701b6) (w 0x19ac4f2868f0f8e 0x18061ca869312da 0x19fe33f84531155 0x274c19f82a313d5))) (q (q (w 0x1a2422686831402 0x1d5e0f188308d0f 0x117421e84a902ce 0x94c2838405024e) (w 0xfaa40bc68901aa 0x158415983bb062a 0xa6414584610092 0x1a0c2198435092a)) (q (w 0x1a1c4fb862f102e 0x19fc245848d04a6 0x31c44486670a0e 0x89c45183b708ee) (w 0x19ec0f881ed00e6 0xe5434985190c02 0x35406d80d90c96 0x13ec06e80d70d12)))) (q (q (q (w 0x279434787c70ce6 0x1d0a06ac96d0cd6 0x834279836b1042 0x9ba06bc3c30a12) (w 0x112442540d9818e 0x35606a867681b7 0x265a06ec50b0ab5 0x83c42a439585e6)) (q (w 0x18be224880c8c03 0xb9a325c4ff12c1 0x119c4e642e785d2 0x78628081e085d3) (w 0x1dda333c36d0d31 0xe44242466b888e 0x19ce233888a890b 0x22c233bc5031269))) (q (q (w 0x5ac47b467b88a6 0xc1e28383068cff 0x258a341c5051201 0x5640e946878fa2) (w 0xe4446641d183a2 0x15ee16e857a83a7 0x1a1a344c2dd11a1 0xe2c16246878a06)) (q (w 0x10043cd468f870a 0x23a4276841a8d27 0x90c1db853d0a7e 0x26041af441b811a) (w 0x23a429f84ed0306 0xedc04682430eb6 0x1124349469989f6 0x1dde50280b28d27))))) (q (q (q (q (w 0x234c09a479b8a7e 0x205e07b81f08f8f 0x208608e8039026d 0x1e22425c0d512ad) (w 0xcc41fe47898ac6 0x215619e836890a3 0x23fa444c5071185 0x141c27b488b8e02)) (q (w 0xd9a458c5191157 0x23461de88c38676 0x23a614085cd0b76 0xf3247bc4570d55) (w 0x1c4c47fc5bd0c06 0x255e23d8412926b 0x25861628389068d 0x258e06a85791096))) (q (q (w 0x25b61c887b3068d 0x20a4c0c1950949 0x265e06a856b0b12 0x15824e6c16b01f9) (w 0x1e4c40f49e58952 0xc241fb479388f2 0x27ae1d885408613 0x28160c68195098d)) (q (w 0xfe24afc4cd12bd 0x18c2504c32507a6 0xd143374a0f80fe 0x115c23c886b0c62) (w 0x5bc3394a1381de 0x26fa50bc4c1098e 0x8cc29749bf83be 0x6ee06181ba9433)))) (q (q (q (w 0x1d62401c25d1005 0x105c20a82e308fa 0xf1c2a54a1b81aa 0x17841504a1d8a26) (w 0xf1c1e48758943f 0x75c2a14a2181aa 0xcbc194800a8a87 0x28962b188889447)) (q (w 0x289e26e84f106bd 0x28a61f582dd07d1 0x1b02409c0d51025 0x3543c646c181aa) (w 0x1b4606a86d08f1b 0x1a2b5c0d50ad5 0x3542b7400781aa 0x1e2e06a878a8adf))) (q (q (w 0x15c22bcc0d50af1 0x3542bb457181aa 0x16d606a85b48aef 0x16c2182c0d50609) (w 0x3542ba45b181aa 0x16b606a85ac8aeb 0x1d620abc0d502ad 0x354463475981aa)) (q (w 0x242e06a890a918f 0x239243bc0d510ed 0x35446048e581aa 0x22fe06a88be9183) (w 0x2752356c0d50d59 0x16fc2fd40d581aa 0x25dc37343998732 0x16a408f49778dca))))))) (q (q (q (q (q (q (w 0x117421e49d58aee 0x15f2515c405024e 0x28be0208a2d8ad6 0x28c607d85770b41) (w 0x28ce2d885a7023d 0x28d637b800b0c55 0x28de1dc83a513b1 0x7c251cc4d30865)) (q (w 0x6140594a3b81de 0x3843db4a3d830e 0x16ec2fc83928f6f 0x7bc00b8a30947f) (w 0xbe42604a3183da 0x1062520c49d0a96 0x55c48b4a4383d6 0x291607a81ec922f))) (q (q (w 0x179a523c20f0f69 0x1582524c3c1077a 0x83c3fe4a4b84a6 0x140c047835e8ffb) (w 0x293e1d8853e949b 0x28aa528c1270885 0xe341a44a538a12 0xe3429f871094ab)) (q (w 0x262252bc46f0706 0x11cc23784ff08b6 0xa8252cc7011313 0x222a52dc5e70bb6) (w 0x3144a94a5d81de 0xa2c27f841c92a7 0x25a52fc47308de 0x4641064a6180fe)))) (q (q (q (w 0x17be2f7832294c7 0x28741e183c905be 0x125c4228743098e 0x141c2ac4a6588ca) (w 0x29a6238897494cf 0xd1c535c01910a5 0x119419a8733143a 0xfe41c18913092e)) (q (w 0x11fc18a83bb05f2 0x143442284c70a96 0xb345348715092e 0x1a9c22782d505a2) (w 0xdb41fd42d18dba 0x29a61dd831505ab 0x22fa536c4810eb1 0x4ac1064a6f80ea))) (q (q (w 0x1bac03f85b694e3 0x297a539c2790dba 0x1cc5004a5f88c2 0x141c2b04a75812a) (w 0x29e619e88c094ef 0x287a53dc36d0db9 0xa641b54a1f8af2 0x29fe284844314fb)) (q (w 0x217a540c8a30e21 0x142442fc47108e6 0x2a164c486dc9507 0x273e20f89cf0839) (w 0x5840ae845f0399 0xadc19881ce950f 0x5840ae81cc856f 0x11d41dd87e29513))))) (q (q (q (q (w 0x13ec29c47e388e2 0x107a545c46f08ea 0x5940b087010e96 0x2a0a546c47308de) (w 0x2942543ca89150e 0x294623984710a12 0x1982522c22f1489 0x11345324a8f8186)) (q (w 0x299654387090356 0x29940d58a8f04d9 0x30c5324a8f8dd6 0x6ac13786611523) (w 0x1bdc1c1897a9527 0x8c438889eb0a82 0x2a56113846f08ea 0x1aec10787db03fd))) (q (q (w 0x2a4c1138261152a 0x13643758a8f0cc2 0x20cc1af4a8f89d2 0x89c1188a809067) (w 0x1c52540c46f08ea 0x832547ca8f0a0e 0x1fc3304a9383aa 0x31c3304a958b6e)) (q (w 0x98438d86dc952f 0x2a441374a999502 0x2a460d586611532 0x1c5454cc3d70ac1) (w 0x11c423a82491522 0x73c02f8a649537 0xec429f85630e2a 0x99c11382310e22)))) (q (q (q (w 0x11bc0b0815d1536 0x2a5c1364a658356 0x2a6e53286f70356 0xeec54087210db9) (w 0x92454887150ac2 0x1bac23884751536 0x2a5c1374a91951e 0x299437b8a911537)) (q (w 0x299654781ab0dd6 0x83c548c1df0419 0x299435d8a8f136a 0x1c042808a8c936b) (w 0x83c38e85ca951b 0x29944da82270d76 0x5c40ba8414936b 0x2a3e1138a4694cb))) (q (q (w 0xc1254ec1970eb1 0x1aea54fc229045e 0x16dc20f807f0e52 0x11bc16686dd052e) (w 0x1d62394c27908e6 0x3b409d4aa18466 0x28b6516803e9547 0x732552c17104dd)) (q (w 0x26d60b0815d136a 0x1562553c0c704d9 0x11c423a850704b6 0x2aae1de86ea9553) (w 0x3e4556c59d0b61 0x143c1c4852a955f 0x16f4559c8df1563 0x1c8c19185f10b9e)))))) (q (q (q (q (q (w 0x104c264801b05b6 0x10040d58465082a 0x173e23c8a870e12 0x1c8e238824912e9) (w 0x107a095c1410255 0x11cc2378143027a 0x141c2ab4141936a 0x50627f81408aaf)) (q (w 0xdb406d8299056d 0x584095811902ba 0x2a1c38489b50286 0x50654481410e02) (w 0x291a15bc3050c41 0x89c54086bb0a06 0x6ac33080c704de 0x1bdc4da8a89027a))) (q (q (w 0x4f421041418282 0x2a5437546218286 0x1ca2540c6dd04f2 0x11bc09e8621051e) (w 0x5740e68141136a 0x1886375866102c2 0x5840ae81430399 0x18863108729936a)) (q (w 0x2a0401486010d75 0x173c1598711052e 0x73c0e6805f0662 0x112406d82990e52) (w 0xb340ae86210e02 0x5844da812b0232 0x1bdc0a08a870e12 0xa5e2db86ea839f)))) (q (q (q (w 0x50436e841703d6 0x188438084490802 0x1322166ca870e12 0x188438084490356) (w 0x173e18a8a870e12 0x1194394c49b0eb1 0xe1455583e69503 0x9ec15983151502)) (q (w 0x299411482cd04f2 0x100436e81610256 0x36c14c880d05fe 0x1c2438081cf0892) (w 0x18844da8119150e 0x73c0d58a9b0282 0x6ac3d086a70286 0x1c0422489b50232))) (q (q (w 0xb3654387090c42 0x2a02544ca97039d 0xfb45328215070a 0xc54544826f04da) (w 0x105c17182790566 0x58409581ab12d2 0xbfc20081410dba 0x112406d8299101a)) (q (w 0x1c243108701039e 0x26d40a18119150e 0x10442e782b2839f 0xa640b0812b04f2) (w 0x1c24310870101b6 0x26d40a18119150e 0x73c0a086dd052e 0xb3435d81fb00e6))))) (q (q (q (q (w 0x4ae4da813f027a 0x4ac1138a8904dd 0x5840ae81cd0356 0x4f60f5826e8257) (w 0x25a209fc38d0f75 0x50e23c814181de 0x1d620aec50d0a59 0x6c47441cf8326)) (q (w 0xb3607381f2852f 0x1d622e7c07f0ee1 0x44a310c47d08f6 0x75c0f648e9804e) (w 0x2a061c4891a936b 0x105a543c077012d 0x36a544c0f104fe 0x18a08ec11d053a))) (q (q (w 0x22742e54a958496 0xcc4060812b0b97 0x2a5e06186450dee 0x257e17b895f06c9) (w 0x27aa54bca970cc1 0x11bc23a84fd0486 0x138453187a29537 0x2a6c4f588770422)) (q (w 0x70c237846508ea 0x138611385230d4e 0x2a6c270822f0d75 0x11bc23a89ea89c3) (w 0x13e4270870093d7 0x92412689eb09b2 0x9bc1368227042a 0x1a9c0e186f7152e)))) (q (q (q (w 0x1d641b9871e89c3 0x8ac130849f0d12 0x130c2648a410a56 0x1eb42328479103e) (w 0xe2454249eb8a1a 0x14bc29682e5058a 0x934130849d060a 0x1194476871f0a96)) (q (w 0x27ac380850d0f5a 0x1baa531c4590386 0x1524133822b1442 0x1324263847f093e) (w 0x14343d681c308ca 0x12e43a44a8588b2 0x1cd42958261152f 0x2a1418a83f90706))) (q (q (w 0x3042868a630776 0x92416a82d094c7 0x1cfc4c783bb062a 0x298c3848497100e) (w 0x70c22c80c113d6 0xff216ac50d0d4e 0x1d641c1838914f6 0x290429583150d12)) (q (w 0x116423284790992 0x2524f5c50d0d4e 0x11944638a6380de 0x135c19984f6918f) (w 0x11d438485e50a12 0x29a416845e588e6 0x179424b88070e7e 0x27ac3808501118e))))))))) (q (q (q (q (q (q (q (q (w 0x1aec18280cf03be 0x23e41188249049a 0x1eb416a826f04da 0x138438885650a1a) (w 0x1bdc2a284650386 0x1d22168c6a70cc2 0xc8a16ac759042a 0x11e452c44e1807a)) (q (w 0xcc41fa45e58e12 0x1aea4f5c36d118f 0xc1443c4a599536 0x295c125824d07da) (w 0x9b4448822702ea 0x1194063826f0ace 0x224633083dd0a8a 0xd1c1a4807d10a5))) (q (q (w 0x12e42a584cd0a26 0x11941f3831b062e 0xb941f644b98cc2 0xb440e1889094af) (w 0x159c5454a698d4e 0xf742a283e90706 0x29ee3308711018e 0x29ec542c3c30dd5)) (q (w 0x29a61688a690dba 0xc5409580cd0b95 0x116426483210c8a 0x1a9c1688a690386) (w 0x6c425d82d48257 0x12e41df83c51122 0x11e4232838d0e6a 0x179216ac47f0902)))) (q (q (q (w 0x1b74542850d100e 0x85455042d585aa 0x11941dfc71f0fe2 0x14b41c783871482) (w 0x143422c82d50a56 0x1a9c168812b150a 0x11d412d8a988257 0x1c54168c50708e2)) (q (w 0x2a621e2c12b05ab 0x141c124847108ea 0xf1437b44b98e2a 0x11d41248a76878b) (w 0xeec095871508e2 0x143c1b9852a8b97 0x1e8c1c281ce8bcb 0x1c0435d86dd045e))) (q (q (w 0x150427c84fd09f6 0xe0c18b8227042a 0xfa41f5826f1452 0x11bc2328475018e) (w 0x73e1e286a70cc2 0x11c423a856914cd 0xf141ee812b0e2a 0x21e2095c1cf0492)) (q (w 0x73e1f483eb070e 0xf14330812b154d 0xf143308aa70b96 0x1444116852c8257) (w 0x1a9c0e1812a878b 0x1c2422f8a828257 0x1c2414c8a508b97 0x2a0c38446a786ca))))) (q (q (q (q (w 0x1c8a3d1c445089a 0x125c35347238ac6 0xb5409585510e4a 0x1fc616f84888d4f) (w 0x1d0a3d1c7a30255 0x4ac2e58891892e 0x1a9c391871514cf 0x5b43ac46a78e22)) (q (w 0x1bdc35386ea8e47 0x1bdc53384b88d4f 0x12e438f82d48973 0x12e637586a70dee) (w 0x1092353c45f10bd 0x1d2e380874b0a02 0x16da42fca670dd5 0x1c843754a6784f2))) (q (q (w 0x100414b841294d3 0x297c380846512d2 0x1504113826f097e 0x1bac53486dd09f6) (w 0xe0c514846f08ea 0xfac095831707d2 0x1c2425c8661018e 0x217c38a85070d4e)) (q (w 0xa5e38887a30256 0x9243d1c5690ab1 0x11c423a87150a0e 0xa5c29184b907ba) (w 0x2aa438a485f90be 0x1c7c29183dd0ad2 0xa5e14b84b910be 0x296225cc0c71389)))) (q (q (q (w 0x17ec1cb485f80fe 0x27161e485fb8b7e 0x155a52cc29708ca 0x155e23884750ac6) (w 0x16dc39982e114b1 0x1c541e3866110be 0xeec38886f70aae 0xb74263485f852e)) (q (w 0x29662328263147e 0x288416e82e50981 0x92c52c826f037a 0xf242328549049a) (w 0xfd252cc297078e 0x131c18a8a5f86da 0xa5c1dd80c104c6 0x1cc3334a698752))) (q (q (w 0x29a4346809514f7 0x155c38a86610a92 0x199a534c2970776 0x172a346c0730d1a) (w 0x1a340f784cf084e 0x89c5348a9b0d76 0x1b741d484fb0a82 0x11d42ab871510be)) (q (w 0xa5c1dd812b08de 0x17ea2abc6f70e22 0x155c37545cb85c2 0x1c5428387e28aaf) (w 0xa5c375868d8786 0x1a3414b45578aae 0x107453986ba8d1b 0x1c0454684f91312)))))) (q (q (q (q (q (w 0x111422684530e12 0x11cc23787110aae 0x1c222abc12b0cc2 0x15e414c829d14a2) (w 0x198403b807d1396 0xcc41fc47118256 0x1c4439983830fc7 0xf241e3896d058a)) (q (w 0xb4438a85650a1a 0xeec23280c30c8a 0x155c3308523052e 0x191606086eb066a) (w 0x246c23c82790e95 0x5940b083730bca 0xa5c095847308de 0x191437b41618aae))) (q (q (w 0x168c07c841882cb 0x1eb429582c5068a 0x4b4232850d0792 0x198403e82970256) (w 0x58416a855708f2 0x1cc4e0870103a6 0x2542ab86bb0256 0x198437586f702ca)) (q (w 0x1c04073879282c3 0x26fc4e08201044e 0x155c095820f03be 0xb5616e84c882cb) (w 0x1b74281808d02c9 0x28fa0b0c1610d76 0xf1c39a852d08fe 0xb4438a850d0792)))) (q (q (q (w 0x1bdc14b84650c8a 0x5842ab82310dd6 0x14ac16e84c082cb 0x296439a42d188fe) (w 0x29dc38a44658aae 0x254124807f08ca 0x11c423a823104d2 0x198437582970776)) (q (w 0x5860b281610aae 0x5820b2c4790981 0x16d20b0c6eb0d1a 0x248414bc24d0496) (w 0x16dc26c879e88cb 0x1bac36e807f0d4e 0x1c0454686bb1312 0x111422684530e12))) (q (q (w 0x1984239846f02c2 0x2064213412b8256 0xcd44b64161892e 0x11c604587e888df) (w 0xd62239c5ab023d 0x132c21944758756 0x191624b88070aaf 0x10ca18ec38f0639)) (q (w 0x1322330c193032e 0x3244bf468d82ea 0x178c07585b48d4f 0x1b7601c80968d77) (w 0xc4375c0330271 0x1c061b486f78542 0x131a384c5bd0bb2 0x1c24388c30305f2))))) (q (q (q (q (w 0x30c3a2470986f2 0x176c37b89ca8e2b 0x1c24390474b8bce 0xcd41a4834b05c2) (w 0xf5c5124709910e 0x1fa652d83688f3f 0xda240cc01b0275 0x2a9407e485f85fa)) (q (w 0x25b609c81350126 0x25fe2bc829d06d1 0xb1414183731235 0xa744e5491b8baa) (w 0x87410b82669313 0xba42094a518b72 0xdec2f3827b068e 0xcd4390836905fa))) (q (q (w 0x15c452884d708da 0x1f419a897f0aee 0x2966200898900ee 0x1bcc38589330e19) (w 0x9ec477834694d3 0x5542d984d691df 0xa0c4b04a7388da 0xddc26b49618baa)) (q (w 0x15dc2ff8a51072e 0x4c4406437792fe 0x16ec53bc469118a 0xde417e83970bf2) (w 0xddc543872106d2 0x9fc1a482e103ca 0x47420083350696 0x1c8414d88d886ef)))) (q (q (q (w 0x294426b846d058a 0x236619a897f0aee 0x4c43ac848712d1 0x3ac4094a838236) (w 0x2a0a542c80d026a 0x76c5428131118a 0x2a0e200850d09ae 0xf343018a770b79)) (q (w 0x1c841b482fd1506 0xcd41c488d9150e 0xddc46cc11d0802 0x9fc1a482e103ca) (w 0x1d021bbc3350696 0x30c0204a7785fe 0x70c1bb87089507 0x2a1e0c9813486ef))) (q (q (w 0xff2545c21d09ad 0x31c04a4a8d81a2 0x23140988a849533 0x16ec15083cd02aa) (w 0x4c617e85d70bd6 0x17e41cb88d90e11 0x9fc1a482e10262 0xe41bc83350696)) (q (w 0xda404b81c31532 0x55654c83768263 0xa6c50e84790bf5 0xdde3358497108a) (w 0xa6401a89550991 0x1aa41b4809708f2 0xddc35583d7144a 0x9e4203842908c6))))))) (q (q (q (q (q (q (w 0xd2c352834905c2 0xdde0aa869f066a 0xda404b80310541 0xde438885e70bb6) (w 0xd2417083770e42 0x55435283350696 0x17ae44e860a86ef 0x71c319833101a2)) (q (w 0x55434f83770356 0x70c52c41559532 0x1baa1bbc15503ca 0x1bae2bc83690072) (w 0x1c841b482fd0ded 0xcd437585e1066a 0x29ca384c07700fa 0xe2446748d988d6))) (q (q (w 0x24224aac5e70b62 0x70c38449098712 0xdde0aa83770e13 0x53c0a989550d51) (w 0x135c35585b9144a 0x15c42bb837b078e 0xeec14d829d058a 0x25fc477872106d2)) (q (w 0x54e35283350802 0x13f412183b110d1 0x17942f74955819e 0x14b22f7c4790992) (w 0x1a942f74a25890e 0x17bc0d585ea8bdf 0x30406186330662 0x74c50f80310132)))) (q (q (q (w 0xda417e89550d52 0xcd434f81530e42 0x1f4039840703ca 0x54e1bb815500ee) (w 0x1a3c162827b068d 0xc41e083bd0af2 0x31c04c872106d2 0x1dc1bb86a502a6)) (q (w 0x54e19a815500fa 0x16e20aac2fd143d 0x6340904377843a 0x16ea2f7c1370276) (w 0xe5c4e585f905fa 0xd241a582e106f2 0xf8404a4a59866a 0x2a1619a834914e7))) (q (q (w 0xda454dc033026d 0x53c2dc4aa18072 0x142c2a54aa581fa 0x6c0e1813a9553) (w 0x14b255ac0131557 0xc8c2604ab78a22 0x119c23485d10be6 0xf41f088530506)) (q (w 0x25c04a82fd0076 0xd2c1bc82e106d2 0x1c840a983350692 0xd1c16d83ec9573) (w 0x27345504abb8d1e 0x2af62d186eb0af2 0x167c00380fd1541 0x15320a8c15111b2))))) (q (q (q (q (w 0x4dc46cc515085e 0x16844e6890b04c6 0x5c42a38266957f 0x294421680fd09ae) (w 0x168455f81390276 0x2afe17e8577143e 0x2afc14e81c30ded 0x17841b482fd0132)) (q (w 0x232255fc151157a 0x145403182690856 0x14560db890b052e 0x29442a3842d09ad) (w 0x168428a826d12da 0xe40498577143e 0x18341e68515957e 0x1f403b8abd02a2))) (q (q (w 0xda417e81e502a6 0x2ae43908373066a 0xda417e81510d1e 0x1f403b8abd0e42) (w 0xcd40f281531572 0xf3415e891a9193 0xda417e851492db 0xcd403e807702a2)) (q (w 0xda417e815112da 0x1f403b8abd0c1a 0x2ae43908151866a 0xa0a28ac1e502a6) (w 0x145406383ed05b6 0x1f403b8abd0baa 0xd1c0f281531572 0x1d6228ac3351192)))) (q (q (q (w 0x4c42548c98f5a 0xbf4009885292db 0xde4528c369012e 0x1a940a98ab98e42) (w 0xcd41a4834b05c2 0xb8455c4abf8a2a 0x2ae619a83490696 0x108c10981290ea5)) (q (w 0x116c0ee843f083a 0x1a8c26b8509080a 0x173414e837b0806 0xa0c425891b10a6) (w 0x1a8433486a5066a 0x4ac13c82fd0532 0x84e350850103ca 0x1e9c08888e70d51))) (q (q (w 0xaf428083cd0c16 0x444305475385c6 0x101422d842311cf 0x1d4c306897f0d46) (w 0x9e41b482fd0a02 0xda439086a10426 0x1cc0a98345066a 0x145455f807700fa)) (q (w 0xcc42b283f88427 0x30c2a286330ea7 0x148c04c83cd0182 0x181c2bc83970062) (w 0x16ec2df82c50bf2 0xda417e83bb0d4a 0x17e61b983830d3e 0x1aa412188e71171)))))) (q (q (q (q (q (w 0x84c1a385f90722 0x1cc0a986a10a02 0x1c8455f807700fa 0xb120a9c515066a) (w 0xc42bc82139576 0x54c06383bd0132 0x2afc03b807d0d4a 0x1c8419a836905fa)) (q (w 0x14a40f941538a2a 0x1afa28aca0f01de 0x17e635e86b30f3e 0xe5a473c3890589) (w 0x1ae452c42c38586 0x283c2338a589577 0x1ae45284a0f9576 0x11ac0ec84d69577))) (q (q (w 0x25c55c896d08da 0x1b745078abb9576 0xd241a582e106f2 0x14540984a0f866a) (w 0x1c8450783350692 0x1b7455d413182a6 0xd241a582e106f2 0x1c840a98131066a)) (q (w 0x14561e385f88263 0x1bae16281c30dd5 0x1c2228ac5150d72 0xbf428a88ef0802) (w 0x1fc03b833506d2 0x2a842bb85b88a2b 0x233c204841109ae 0xdcc1bd85e5068e)))) (q (q (q (w 0xda417e86eb066a 0x1dc19a851503a6 0xb1228ac07f0d72 0xf1c1e4850d08de) (w 0x145403f81508dd7 0x4c609881530e42 0xcd403e8aab0695 0x1f5a098c1310076)) (q (w 0x31c04c415184f6 0x1f452485710072 0x1c8435c8a8500ee 0xfb20a8c33502a2) (w 0xd1c16d8515818e 0x54455e82c50d1e 0x1ae4542807d00ee 0x1c841de83c1066a))) (q (q (w 0x2a120a8c13102a6 0x4c4390815100fe 0x8bc07a81f28263 0x2540188a8282a3) (w 0x16162c28369012e 0x1614384c85f0589 0xd2c17086a504fe 0x1c841bc83350692)) (q (w 0x4c40a9869700fe 0x1a5c03f86a51572 0x28920a9c1530262 0x158c49947d78466) (w 0x194432c86650cc6 0x12a412e87dc9267 0x172c1a44a0f8a0a 0x3f409a4a258696))))) (q (q (q (q (w 0x2a861158ab69507 0x1684555c5d30505 0x2af60e188869577 0x2afe14d811b0eb1) (w 0x26ea4dec9bd0b61 0x206228bc5170436 0x3c47e48198026 0x3c00b813a91fb)) (q (w 0x135a560c1c31377 0x1302561c46d08d6 0x16c217bc2f705fe 0x8bc0f941af835e) (w 0x5bc09d4ac581d2 0x2b2624f8550958f 0x2b2e378879f0e09 0x179a15fc2bf0585))) (q (q (w 0x6ba161c3910712 0x28b409b41af8372 0x15c42d881af031a 0x6e611689b4835f) (w 0x6be3c681af0269 0x14aa3c6c2e30a65 0x89c16649b5899e 0x2b3628d8896859b)) (q (w 0x2a6e1b480311535 0x99c13481c10195 0x70607481eb052e 0x17ea567c3bb1111) (w 0xb8433984c907be 0xd241a58379158a 0x2b460e18711157a 0xb6c569c2e30991)))) (q (q (q (w 0xb9416a4ad590a6 0x1e7c33242d58bf6 0x2b5c44486fa95af 0x19642b186649113) (w 0xb52444c3bb1112 0x198a16ac71106e6 0x2b4c16248899112 0xb8c3394ad390f2)) (q (w 0x7ac13783e30992 0x2b4c06a8a9b01d2 0x2b440e18711157a 0x2a6a569c3bd066a) (w 0xf8406a826f03d6 0x2af456983470d1e 0xcd456881c30e22 0x19cc117826695a7))) (q (q (w 0x2684264854905c6 0x2a6a56cc1c30e22 0x178c2cb80d50382 0xf1c56c82db058a) (w 0x2b4c16a8889068e 0x70c55e871115a2 0x7063908153066a 0x165e07180e10419)) (q (w 0x9fc17481d90af1 0xd241a5863103e2 0x222619a885f01de 0x11f40d7c1d7035d) (w 0x10044b4837b09ae 0xda417e8a1f058a 0x1e404088c504f6 0x3bc54d888901aa)))))))) (q (q (q (q (q (q (q (w 0x29241cb4ad1866a 0x2b441a388e306e6 0x1e406a85710bfe 0x231454d88890102) (w 0x54c19a81c101de 0x1c4416241c18e42 0xbe418189a095a3 0x22d4076885315a7)) (q (w 0xe44291823103e6 0xcd41a4834b06f2 0x14c4171884a95b3 0x2a6c0f384cf068a) (w 0x1e4040833503d2 0x15c442f82c28a63 0x1e404083351536 0x14c41a388b50587))) (q (q (w 0xcd429181e903ce 0xb8c56841e795b2 0x233c48589090a66 0x7a619a8ac30462) (w 0x7a2298c1eb0a65 0x1e404080d50aee 0x7a656c834503ce 0x2b0c425c85f11fd)) (q (w 0x1cd4484878d066a 0xd140f48a9b03d6 0x70456c833503ce 0xb8c429478d8e42) (w 0x1e341e083bd0a66 0xd140f48a9b03d6 0x79c5618ad90102 0x7a619a87210382)))) (q (q (q (w 0x1c2619a80d50e11 0x70c13382970799 0xe342f185bd0c06 0x2b0c569839106e6) (w 0xb0c07481eb066a 0x79c56181e9068e 0xcd40e0872115b2 0x135c24381ae83cf)) (q (w 0xda450f840112d2 0x1e438482c106f6 0x231454d88890102 0xcd40f380ef03a6) (w 0x1e60e0872102a6 0x180c1e688d906d1 0x178c2d485ef0b7a 0x10bc50b41af826e))) (q (q (w 0x17bc0d783df06d2 0x4c2dc8377026e 0x173414180030036 0xde42f185bb0b52) (w 0xcd41a4834b05c2 0x2a9209bc33510be 0x454d8aab0b42 0xd2c1708137000a)) (q (w 0x1e439083350692 0x4dc0a9865e826f 0x2b4c17088fe826f 0xde409b8ac3138a) (w 0xd241a582e10e42 0x96c4234137866a 0x6be28c8507142e 0x19920e0c1c313e9))))) (q (q (q (q (w 0xd241ef838b035e 0xef41e083bb066a 0x54c09b83c30cc6 0x26ec56a41378e42) (w 0x6bc16a8346835f 0xf1c19a8abd0386 0x1c840a989330792 0xd1a0f3c13700f2)) (q (w 0x26840e183df035e 0x141c12d8561092a 0xcd435f86b90a32 0xef41e183c10776) (w 0x197c0e181ae83d3 0x7020d7c3bd0782 0xf7c1f086650a32 0xf0c19a81af068e))) (q (q (w 0x79c33181e909fa 0x1e43908153026e 0x14142548788826f 0x7062468112835f) (w 0x59a0f3c1c30991 0x4ac11e41678256 0x8e6095823883d3 0x94a11ec12b0f1d)) (q (w 0x4ac11d42538256 0x2e095800a8477 0x229a161c12b0eb9 0x4ac33b43e18256) (w 0xc1e0958306885f 0x277233bc12b13bd 0x4ac48e475d8256 0x1e3e0958a228f1b)))) (q (q (q (w 0x1eda444c12b1495 0x644cb412b8256 0x4b429181368f6f 0x236645d870e914f) (w 0x16ca48ec17301f9 0x167c20184d7042e 0x1794484891d0b32 0x4dc45d8a6b06f6)) (q (w 0x2a6c0028019068a 0x4b4390807910be 0x100c26b4217866a 0x258c141806f0b9a) (w 0x1c8419a8a6b06f6 0x85c00c812d026e 0x4c432f872110be 0x1c0210bc335025a))) (q (q (w 0xda2201ca9b139a 0x166c2ee84030542 0x1e9c1e686030c0e 0x85c15d82bd05c6) (w 0x4dc03c8721066a 0x85e00c8345025a 0x100e2c4885f0b75 0x1400080830cbe)) (q (w 0xda417e8a5a8b3f 0x26244cb459f8b3e 0x16ce096813100f2 0x1bda2eec00b0c6d) (w 0x16b42eb86078236 0xfc1b4857f0afa 0x1c0654d81350276 0xfc1b486070271)))))) (q (q (q (q (q (w 0x160c2c68083000a 0x16642d085d70aea 0x8cc132870101fa 0xb8c1f685330192) (w 0x1e40988a6b05b6 0x236439083bd0782 0x4b41c688cf114e 0x163619a89a70032)) (q (w 0x16b407e811b0269 0x166c48585330466 0x23fc30185fd05c6 0x1e43908217079a) (w 0xd1c00c88cf0b1a 0x4d22cdc335025a 0x168c182891d035a 0xda426b891b085a))) (q (q (w 0xdec2f2806f1432 0x85c2cd85b3057a 0x233c2c680790e42 0xcd409683470032) (w 0x85e390833510be 0x212a216c2fd11fd 0xdcc2c6859b866a 0x197c10b83910e42)) (q (w 0xa5a10bc12d0262 0x135c21587490f5a 0x178c2d9806f06d2 0x1434237859f0792) (w 0x85c19a8079078e 0x2b0409687210262 0x85e09681310cbe 0x1c841bc8ad311fd)))) (q (q (q (w 0x85c1a4839113fa 0x2ad41a5442b866a 0x214a2c6c335042e 0xd2c2c6842b0792) (w 0xd241c8872106f2 0x4c432f8335042e 0x4de0968137025a 0x11e4435880f0a65)) (q (w 0x1e9c0ee888c842f 0x2afc3e3875883bb 0x163655f87c68857 0xda417e842b14b5) (w 0x144420884871536 0x1c84484852f0a66 0x4dc19a834703a6 0x135c03789968857))) (q (q (w 0x179420884091536 0x1bc26b459f86f6 0x180e1b988fe8b67 0x5c54484010bdd) (w 0x17be0418001001e 0x135c0ed858d0b69 0x100420a8525090e 0x65c353803e890f)) (q (w 0x1408d880d0272 0x8cc041874b060a 0x10ac2c0858b1216 0xb142f188cf04fe) (w 0xe344d389fd1492 0x1c8419a83c1077a 0x4dc0e9813100f2 0x100c041442b825a))))) (q (q (q (q (w 0x143444687a68807 0x167c201806f1096 0xcd4399834704fe 0x74c03c87210262) (w 0x100e215812d026e 0x59617c830302c9 0x10ac0e987210c06 0x104a181c1370806)) (q (w 0x102e20084870816 0x10ae2c585a70bdd 0x142f1848714b5 0x204c3f4448786d2) (w 0xa5c26b854d03b6 0xcd424380eb081a 0x74c1e485e30a1a 0x143908373026e))) (q (q (w 0xda42058a5a83b7 0x140ed834b00de 0x74c1e485e3066a 0xc0c2018373026e) (w 0x8ac2d741db8e42 0x103420884d70a5a 0xd2c13f85711536 0x14342f381db0856)) (q (w 0x100c1b983030792 0x4c403c8721066a 0x197c096813703a6 0x9ba0e9c12d0262) (w 0x130c1f1847713e2 0x15840e184951342 0x199428c850704b6 0x12420edc4fd0776)))) (q (q (q (w 0x2cc2a082f3147a 0x100428b84d685e7 0xda403781c314b6 0x20a181c5e30f6e) (w 0x29242c58303000a 0xd241a3827f04f6 0x4dc0988079066a 0xef41e183c103a6)) (q (w 0x2682041c12d0e42 0x146412d8561092a 0xf7c0ed86bf0a0e 0x4c433180830706) (w 0xf0c0e983bb00f2 0x198a041c12d0e42 0x76e09681d30262 0x20c0988ad70cb1))) (q (q (w 0x19620edc1db025a 0x198c203865112aa 0x4dc19a834900e6 0x4c403c81d30106) (w 0xb940f34079825a 0x76c1e485fb0af6 0x4dc390807906e6 0xbca03cc08303a6)) (q (w 0x20e121851909fa 0x193a03ccabd00f1 0xb12098c07902a6 0xd1c03b827b12fe) (w 0x4de19a89410692 0xda20a9c25b1391 0x257433241d38532 0xbe445641db8d7e))))))) (q (q (q (q (q (q (w 0xbce23c85e511fe 0x38c06f89b70d01 0x100e13c86528607 0x7ec41e82270ca5) (w 0xf32205c1070a02 0x182a1e6c2bb057a 0xb8c260442b8016 0x145e0398764890f)) (q (w 0x1d32292c519140d 0x262432e457b89b2 0x194409b86b68b03 0x1adc03b897e8b17) (w 0xb22c6c3350ca2 0x104407d459f8096 0x29240f683110b3a 0x14cc29782e3099e))) (q (q (w 0x167635486970462 0x15a22f7c2310a65 0xc41b4460787ba 0x31c03b80990af2) (w 0x102c32d4653866a 0x9ec16d85150cc6 0x1de43e8440b84f2 0x141c326830704b6)) (q (w 0x102c162865303be 0x1cc1de83c10776 0x1ccc19a83470032 0x7b2205c1310c0e) (w 0x1ec433146a7899e 0x198a380c6530b1a 0xb1416d846f0a2a 0x142c10681270e02)))) (q (q (q (w 0x6412d855b09de 0x141c3998335068e 0xeec03c840b0b3a 0xd1c00c83bd0782) (w 0x102e3038733066a 0x19422cec20f0261 0xb12380c6630f62 0x6428a865305b6)) (q (w 0x14563998335068e 0x14542ce840b0cc9 0x372205c3c1077a 0x1c0412d86070a0e) (w 0xef428a83bb0cca 0xaca06ec40b0782 0x11744cc440b8092 0x8a411785b48c0f))) (q (q (w 0xcd406e884a8e97 0x3fc4ff88888e9b 0x142c283822703f6 0x11bc18187050a66) (w 0x1d3413d82db05c6 0x1cc1dd81311382 0x167419a83470e66 0x1ccc03982168607)) (q (w 0x7ec09881050c1e 0x14bc11381ff0a02 0x77c39980730b3a 0x1aca10bc30306f6) (w 0x23fa181c65900fe 0xd1c06e827b02ca 0x18341e64165866a 0xda414c89d30b1a))))) (q (q (q (q (w 0x1d3417185ef0d6a 0xd1c00c80dd02ca 0x4c410b8733066a 0xaf406e82f282cb) (w 0x16344b040dd82ca 0x1ad419a829913a6 0x1c0403f80dd06d2 0x59416082bd06f6)) (q (w 0xcd41a380190262 0x14ba06ec2170e66 0x2aec07d41658d4e 0x187411c871c842f) (w 0x96c2cb820d0246 0x1aa4160c1df0a0e 0x167406e871700f2 0xd2403f866285e7))) (q (q (w 0xcd406e82f30d7a 0xf041de851481bb 0x167428b834885e7 0x8021e6c0dd066a) (w 0x157228ac0e301be 0x33c1fc470184ba 0x1ad403f865a8e9b 0x13402784908ef3)) (q (w 0x27923d8c0b30a82 0x18b23dbc50504ba 0x30406683ed0642 0x59c02a89d88f8f) (w 0x2cc057809f0142 0x1edc25381e9146e 0x121a02ac64d0a32 0x11c1588709062a)))) (q (q (q (w 0xda43148299053a 0x12543e380550cba 0xdbc328825b0ac2 0x14641dd83430262) (w 0x1cc1de83dd0a0e 0xcd41a382790e66 0x34c31a42f385e6 0x19440f487150a4a)) (q (w 0xdbe2b183b10cda 0x30406987450c59 0x1fc32681e90a4a 0x21c4124825906de) (w 0x1cc18183b10ac6 0xeec17985070e66 0xf340ed83cd01ba 0x1f432940dd866a))) (q (q (w 0x41c164849083b7 0x291c2a0892501fe 0x13f428c82430f4a 0xe0c09882c18582) (w 0xbce2ce80dd071a 0xdbe28081070c0d 0xe441e6c3730b35 0xb02179c2f301ba)) (q (w 0xe0c17981310b3a 0xe4447f42c181ba 0x192179c373071a 0x2cc05b81e90392) (w 0x192243c04b015a 0x76c542452580b2 0xf04347865103b7 0x2622cdc2c101ba)))))) (q (q (q (q (q (w 0x180c06e4653806e 0xe442cd833510be 0xb042cd85f901ba 0xcd442f82f28583) (w 0x12544b342f381ba 0x146431685610b37 0x180e331825b019a 0x180a3e3c50700fe)) (q (w 0xf7c1dd87c7150a 0x180e16080dd0a0e 0x14642b080550b01 0x1fc06a866304b6) (w 0x1a3c28383bb00e6 0x180c16080dd0782 0x7c40eb8a1a80ab 0x131c20884090366))) (q (q (w 0x158424a8a170982 0x2a14331851904b6 0xf041dd83350696 0xf7c1c580550a0e) (w 0x15616080dd06e6 0x79402a830314b1 0x59a02ac2f30582 0x2bc02680d5813e)) (q (w 0x1edc181c1e90166 0x1541ee83cc8717 0x198a1e6c0dd0722 0x1fc52c43df95ae) (w 0xf7416083cd07be 0x1e7c354405580aa 0x14040838a468583 0x95c1288166879b)))) (q (q (q (w 0xf040ed868e84a3 0x17ec170834a83b7 0xcd43b2885f00e6 0xbcc38b80dd06e6) (w 0x19940ed859d00aa 0x29621efc0dd00aa 0x1fc06e81db05e6 0x15433283df0d7e)) (q (w 0x3243d740558e42 0x2cc0e481e881bb 0x76e196804f00da 0x18a2179c8d304d5) (w 0xcc420543df8112 0x16061ec8a348817 0x131a301c05900cd 0x20d40b3468f8936))) (q (q (w 0x270c31347c783d2 0x1fa611281668fa3 0x24fa407c4770f19 0x80411c825109b2) (w 0x77c082871d040a 0xd1413f85849027 0x15e241ac079066a 0x294241ec07700fa)) (q (w 0xf1c3998835906a 0x143423783350dd6 0x233c0ee484b80aa 0x1dc03e834510a6) (w 0x1bac1e483c71096 0x154286846f066a 0x135c03785b883bb 0x214c46787a70812))))) (q (q (q (w 0x178c2868019068a 0x193440986288813 0x1f4613b87d08b73 0x1f4442fc0091025) (w 0x16e403b807d12fe 0x16e2446c299066a 0x4c4446834b03ba 0x15419a83690dd6)) (q (w 0x180431441dd8b3a 0x25fc3e845b98cc6 0x180642f8077066a 0x1f42446c7650e05) (w 0x180416288ef0802 0x16e442f888d00fa 0x1541e483c7066a 0x18064e0859d0532))) (w 0x1ccc17088350589 0x1541e483c70696 0x835866a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,220453289377796),(5,119860593524869),(6,9664757776),(14,846777897163235461),(42,567511834144989269),(43,5476443726140886613743508215889926),(49,69826370846779),(60,57180443811881),(65,77078356079875580388180116),(90,122610311659660),(106,95669055668379),(107,69822476674246443893792855),(108,53330340872217),(109,56631627399206),(110,6510329873),(124,10773132750418941878276),(125,10773348923201055662084),(126,10773348927599370608644),(137,810742502202318980),(138,1026915284316102788),(139,1026919682631049348),(142,463926292795170823),(143,1324083581899038726),(144,1324114368627269638),(149,1040433780048076967),(152,92365956767829),(155,2150190464163941404825787998781465),(158,238717171012993045),(159,563003285439946777),(160,486445391383273513),(161,563006585048571945),(168,55528894341140),(169,1148544910921973926),(170,3763563672035219521540),(171,1806001728584532012),(174,69827377856572),(176,572014334193483838),(178,563000534983155748),(179,102266259734690),(211,16040902799),(215,9408979015306290380975),(220,68723436593188),(221,32988368936977),(224,76473302878739515617616004),(226,468396903651024913),(231,15053106172381042032672),(232,11879645328),(233,13355376722),(237,5131994385304842168997379719700616),(238,3671482606295423860423204646068276),(240,8449455565305607004329),(243,59380607877161),(244,139100905914530),(252,626468994951359375908892221589),(253,846777897163456660),(258,101167217877125),(261,135802303979653),(265,1010191112170163812991679184928),(267,30225949706237499448532996),(273,1135011022027194523),(284,103915996954786),(285,1139514621721690274),(286,76171329691790631067287748),(296,12819202210),(297,140200551743650),(298,1148555356550946997),(312,13221773444),(313,13355991172),(314,14161297540),(315,1859716),(331,1819524075560099884),(338,15436726471),(347,1652879341253935148),(351,1567320847227289693),(352,1148541611312906280),(353,633901773675207329297907171490),(354,1837526928123871308),(356,13758644356),(358,103914922221588),(359,13892862084),(360,563017031013433421),(361,14698168452),(362,37480611586224275021602864),(363,119860593524899),(371,9445872495206566863053),(372,1837528577726980174),(377,31435871794157193961791520),(379,59380607868999),(384,38387453479846891496267846),(385,76472675441733133845823633),(386,1842030525603495980),(387,77380661294714143345311906),(388,9445746396616225054880),(392,563000534513369133),(398,563003284902903825),(416,14631469267),(428,990910679573102740),(432,9261364524272049627284),(439,1040457421158785193),(443,1819488887564034066),(444,52232909922324),(453,42374274434313760621544240701655646353),(458,16913375373),(460,307041169708493863709477290060),(479,2576175541549732120287690179051581),(482,68726724976693),(486,125906699329705),(495,12147925016),(496,8043699247229109936261),(513,604183958513105492052281958460),(516,172884213733429151636756140110060947144725),(517,8560302668982196183185),(525,9445872510600803426485),(528,1062977070777794724),(531,69827176489022),(533,981897982156013608),(534,38085074460002242498494535),(535,7859141737249454276770),(544,1071984270166769830),(562,38387305919409498479910956),(567,563017029469773901),(568,1031445275444158597),(569,1841997539046645766),(570,1013428677709955220),(578,68726255427661),(579,5131994374424251529034888687714437),(580,13429788191944442740780),(584,130307430383788),(585,138554371571884),(594,13503584176538181550126),(599,139654017630414),(600,139654017630382),(601,131407076245678),(602,139654017433774),(604,563003283896442905),(624,831924723608170158328480210953),(650,1098979476296196244),(651,139100570427413),(658,6494042131851214160008),(664,4612172457768235868181),(669,9445881522748867313852),(671,1153060608667254972),(673,382838957635182617),(683,554003234286264358),(686,1153061708313116862),(687,125355601207437),(693,213856219611140),(694,1148555905367113890),(695,216055242866692),(696,218254266122244),(697,22542136057873),(698,1751958533056086060),(699,222652312633348),(700,224851335888900),(701,1112492474403037332),(704,9408848406517774909536),(705,3318025),(706,123615875158381819930509316),(707,3318031),(709,38218955975018805746712932517048598580),(710,1012704472011288632480783048708),(711,3350805),(712,3186971),(713,3219739),(715,135252682408099),(717,131398619496465),(718,833265443845890133),(719,7231862348606625349765),(721,3350821),(723,3252519),(725,3350823),(726,1769972931565568044),(727,1787960941393371154),(728,1783483730447679532),(729,549493036112060435),(730,1819512527466643500),(731,47834460618772),(732,815244451219734552),(733,1751958535203831884),(734,1769972933713313868),(735,1806001730732277836),(740,3350847),(741,37480611550193828399530053),(743,382843355748802585),(744,3252549),(745,3318085),(747,3187015),(749,3252551),(750,981897982156111924),(751,3318087),(753,1824016129241759820),(754,68726725271643),(755,1783483732595425356),(756,14757962780698666025018),(757,7674638260567306018856),(758,3318097),(759,68726725247029),(762,3318109),(764,810717210481524788),(765,37480611550193828399530060),(766,3318111),(768,246392516594274066405859876201920557801493),(769,7674633752568625463432),(771,9003051565391419875492),(772,1081451),(773,11275370536),(775,15301902436),(776,14228160596),(778,3285357),(779,1643868844672458756),(781,8412530502476195242009),(782,16912515196),(784,32947139749155317058322478),(785,17046732926),(786,1081430),(787,15436120166),(788,1081368),(789,15033466976),(791,60480052568102),(792,3984965149811403989012),(795,12080676916),(802,572014334193680422),(805,1031448024491663570),(809,17593863905287),(816,468430992672546863),(819,1139534415078375572),(821,69825901404230),(823,3984965149812410720297),(824,3837377668281373466665),(825,37480722248671019093557292),(827,633901773896676362166604251298),(829,68726255534148),(831,563007134804353069),(833,77078319285472674971369662),(835,557139516457641665558668968084),(836,563007134804615245),(838,468418345805676589),(839,468430991464464431),(841,463926291520200745),(844,1153060608130326709),(851,67623992074276),(854,262461424171356899302904479748),(861,2150185509078721687464053985058853),(864,262461424171356899304313880582),(865,604183654732200676539210301577),(866,1044962122311188646),(867,1044962122311188649),(868,77380587633871627382128813),(869,77380587633871626778149068),(870,77380587534779240031101076),(871,77380587534781988810170516),(872,2109620692289712716710386317246500),(878,22541666254855),(885,123315119636695131959779413),(891,98531291680769657035685929),(896,1153061708313116847),(900,2150170653798582344836374688079878),(904,57180980633648),(906,4160954385),(908,463924093772251215),(909,46732801212441),(910,846777897163497605),(911,69827377741886),(912,6308946005),(913,262470492037476330044412796974),(914,69825297276990),(915,8523332619641111781512),(916,274854729056008854737420501036),(917,1013432525396541492),(918,6308945971),(919,1035926878865449012),(920,9445881522748330311893),(921,50583374045204),(922,69827377725500),(923,8560320698775009263749),(924,495453140528439366),(925,1580821749363753036),(926,9408979022453115945148),(927,60480052396080),(928,69827377872990),(929,69826371108951),(930,4161011729),(931,1139529467276443853),(932,69827377872958),(933,1819512527668027438),(934,1153045214564942032),(935,990910679573176468),(936,5132068673494926748087891515539488),(937,76776087717974078922162321),(938,139104663273524),(939,137451705696443),(940,32039854985043497118449708),(941,1153060609606779061),(942,9445881522748464136354),(943,15301681176),(944,139105066270744),(945,1071984270166769833),(946,139100570427540),(947,139102516584617),(948,604181237950540163048856125588),(949,468430992873914404),(950,1044936279962443912),(951,1153060607592603709),(952,382843355748802580),(953,69825901346878),(954,1153060609606820021),(955,8744783632612264771732),(956,1026919677798555669),(957,69825297309758),(958,454896551270359060),(959,118761551667348),(960,10805018672),(961,4026794001),(962,1044961022799683748),(963,45633759518740),(964,9408979023553500029150),(965,32039670540121858879045636),(966,76473561164703735578198178),(967,1013429776952729733),(968,68725651243067),(969,563007134804443172),(970,4685909891720273322016),(971,76473561146694288360972484),(972,71334740861516985945653381),(973,77380587534779238151618708),(974,9224471042172615540923),(975,17114833121),(976,3837377660034230853670),(977,77078319285480922248118462),(978,139100570427525),(979,69827377856604),(980,9408947493954839863391),(981,68723033899040),(982,8389607469),(983,53332622442513),(984,5132068673496403010081378203238545),(985,563017029805252677),(986,1098981675520925860),(987,1148555359436914863),(988,67623992074260),(989,563000536660877337),(990,68725651185684),(991,563009333223923732),(992,4612172464368527114300),(993,68725651431484),(994,563000536661000252),(995,76472675441738631538278548),(996,1126021967399051474),(997,140202498285778),(998,55528894308390),(999,936845489248239752),(1000,108862993629286),(1001,382835108740366361),(1002,9335097462319832473764),(1003,68727664844845),(1004,9408965512754617868478),(1005,9999482905),(1006,9445881522749001547966),(1007,4612176960270029594628),(1008,68727664844892),(1009,9445746397716004733073),(1010,238708374114467845),(1011,68725651243059),(1012,619027450555899340452879679642),(1013,1144006670839177256),(1014,1148553160883421371),(1015,68727664451629),(1016,13429788191944442781740),(1017,9003056068993060806820),(1018,990910679572062229),(1019,130299510718512),(1020,8560262142083107954821),(1021,486445941139071012),(1022,959366238378991749),(1023,495453140528291910),(1024,495453140528324678),(1025,9408839390520346411162),(1026,7674638264415596716168),(1027,69827176489054),(1028,8117414164280642797713),(1029,9445881521099733999806),(1030,495453140528439334),(1031,76473561092620852638531693),(1032,139654017376430),(1033,6789217063577274450053),(1034,1071984270167023791),(1035,454892702778163205),(1036,468412297619251205),(1037,9445746396616225038496),(1038,9445872500154570481824),(1039,68727664844860),(1040,3837386660635610390535),(1041,563007134804508708),(1042,972894630654935133),(1043,1071953480082833553),(1044,127005942497455),(1045,14160683078),(1046,131400163344478),(1047,121504558719036),(1048,1126004373065261234),(1049,4949452701291341344343972727504932),(1050,32040371570444803776913428),(1051,1035944471051493460),(1052,69827377815646),(1053,1022420481855627428),(1054,1842018978516606982),(1055,8449437547608159715461),(1056,1108016912322150575),(1057,109407715909714),(1058,572016533284118576),(1059,9408965512753543889007),(1060,8117414159882596286597),(1061,2535563675180363886825949838385172),(1062,1071978770998018193),(1063,1134986279256465449),(1064,9445746396616224669841),(1065,32040223973969267557703684),(1066,5839044627),(1067,9261364533069014925476),(1068,125356406022196),(1069,139653278580841),(1070,138553766936681),(1072,454896551270432809),(1073,9003002017000365129797),(1074,563005482785480745),(1075,1747442840008957956),(1076,604183656060397776692957151380),(1077,4612172464368527310884),(1078,53332488593440),(1079,563000534983155732),(1080,9445881522749001416894),(1081,131407545172016),(1082,752191854459879465),(1083,37480611392548597437677612),(1084,1837526928593731665),(1085,123315119569141137683497041),(1086,42041784839208411259169566986350002321),(1087,468430992672415785),(1088,495453140394049613),(1089,139654017433777),(1090,4026867744),(1091,7181500464),(1092,77078245480485829779751074),(1093,1026940575633997924),(1095,53332421550148),(1096,69825901346903),(1097,46731391868947),(1098,3837377674879047172133),(1099,1144034165945630846),(1100,77380661294717436913385520),(1101,53332018831392),(1102,936845490254913669),(1103,69827176046639),(1104,37480611536681379847323724),(1105,1139548160517644476),(1106,130299510718544),(1108,7181500496),(1109,9408965511654300860594),(1111,572025878931578965),(1112,9408979022453182972082),(1113,563003285440167968),(1114,16912310332),(1115,69827377799228),(1116,1098981675319459988),(1117,8389484636),(1118,3984965149810598518789),(1119,3099395315889445421062),(1120,3099287203109908037636),(1121,6308978775),(1122,58830852235300),(1123,8302034753247350358161),(1124,309521885969958425393552113710),(1125,68725651120160),(1126,4612154448320146350157),(1127,8389361723),(1128,6510305367),(1129,468430992873758767),(1130,382828510462550021),(1131,486445941273698340),(1133,3837386691975785865248),(1134,1837514832556367876),(1135,1459212464192790532),(1136,486445941273698372),(1137,468429892825489444),(1138,20605184100368234123130370946324545540),(1139,123315045764143296704790604),(1140,810742502202318997),(1141,8523702366),(1142,8523595835),(1143,3837377684775725842509),(1144,134702322122836),(1145,9445872513900345000045),(1146,572024229395554336),(1147,1144006672785416293),(1148,69827377455136),(1149,1613989),(1150,468396903785209861),(1151,38085074460002242498510924),(1152,77078319285480921308577982),(1153,3837377657284981891077),(1154,9003002017000365523125),(1155,563003286044188704),(1156,68725584339004),(1157,1819512527466668073),(1158,1139544860438995108),(1159,69822209974304),(1160,121510330073174),(1161,119860593524822),(1162,1148540515157377110),(1163,4649056922773817245740),(1164,9408947493957323702462),(1167,3984965149812410654761),(1168,14942434715138039472204),(1169,563007134804607024),(1171,9261364504478491115668),(1172,4949472500775113761823840770670740),(1173,3984965149814424215629),(1174,68726725247067),(1175,68722698330144),(1176,70126110225840185393381574),(1178,76771438557433324471173196),(1179,139654017458350),(1180,1026922432013565992),(1181,3837386693622704234528),(1182,1468220762757849127),(1185,68727664902197),(1186,68010194880076613185478804),(1187,1153061709319880894),(1188,9335065929974743072916),(1189,563007134804508732),(1190,563007134804508725),(1191,125355600715816),(1192,486445940870610961),(1193,53332488167441),(1194,9335079445719279796372),(1195,468429893161033796),(1196,69826236964912),(1197,130300651561008),(1198,414377900465627161),(1199,572008835561693263),(1202,1031425481885761669),(1204,59380540940324),(1205,68726255165481),(1206,3689691126247949672454),(1207,120960776315013),(1208,1148545463832297679),(1209,1031443076219551892),(1210,1153061708313141438),(1211,8560248607088661266518),(1212,1062977070777933988),(1213,572010485164728345),(1214,8560050449806849876005),(1215,15089900570890291265540),(1216,13503584176538181550119),(1217,37783470230429187420225597),(1218,1153045214564942040),(1219,9445746396616224137297),(1220,56630687997959),(1221,53332622385169),(1222,1139548158973935725),(1223,69827377815614),(1224,81919455436868),(1225,184665178586120209),(1226,1031445275444158612),(1229,8302025743848535875744),(1230,1153061706366836926),(1231,8117490733720645353617),(1232,60480119504937),(1233,68723033915428),(1234,1062977070777794597),(1236,6510067729),(1237,4161241129),(1238,626473226745130336671731679280),(1239,140204511707358),(1240,140204711993439),(1241,9335065929974743187652),(1242,68726725247027),(1244,1031425481885646996),(1245,468400752277233669),(1246,32040297616812779986280454),(1247,1098981675319500948),(1248,125906229469332),(1251,981901280825409620),(1252,1040435979876712614),(1253,5839167558),(1255,604186074354943536044875022504),(1256,88859885128367218314510342),(1257,127008962560169),(1258,1697280620208058318852),(1259,563003285440069692),(1260,119860593524760),(1261,1148557008301613246),(1264,8560068465856640852101),(1265,1468229559052197894),(1267,77078245480485827631571026),(1268,604179122219675351011686326332),(1269,8302034753247149031569),(1270,563007134804705316),(1271,9335097462319832539309),(1273,9335178535359059173437),(1275,9335178535351274446865),(1276,1153061705090981983),(1277,572025879535558743),(1278,563003285574426644),(1280,1031445275242807444),(1281,70124929273875415987716167),(1282,57179973738535),(1284,9445881507354093674656),(1285,9445881522748867125436),(1286,9261364524271848161428),(1287,1153061709319823535),(1288,7674633757517434462344),(1289,563005484463202345),(1290,9445746396616023736480),(1293,2150192940044241336510272697122852),(1294,69826371084375),(1295,3763487110841554223108),(1296,314468810017979606455237853228),(1298,307041169819174328701557522452),(1299,1022438075987951764),(1300,53332622811168),(1301,1108016365720871081),(1302,885524789128048197636),(1303,1475820599486753849348),(1304,247606143699950350403966746630),(1305,32038674249289998237229062),(1306,1008926177124515936),(1308,495453140528029734),(1309,454892702778335252),(1310,1067474069577007252),(1311,32040076413534074370113612),(1312,572024230133956687),(1313,32644834507263269157642261),(1314,55528894382125),(1315,1098981675319500964),(1316,14610298741271156154444),(1318,8117526774614708363397),(1319,1153060608667295932),(1321,130857387729065),(1322,563003285440184340),(1323,490945691066671136),(1325,32040297760945562395926534),(1326,68916815426303677304217637),(1327,8302034753247149424800),(1328,46732801155080),(1329,28039694196755),(1330,468429893160902701),(1331,108307734503444),(1332,77379738772830983683883104),(1334,309517956961044677848734318638),(1335,25390246427783929545269254),(1336,74357424264358696855126184),(1337,436901396898586644),(1338,8449599694789077631001),(1339,572025878461669447),(1340,26297236003449925537939460),(1341,1139534415078375445),(1342,13355434071),(1343,8781690634855623934039),(1344,68725584339012),(1345,5922721126019523290836145675747332),(1347,3837206520499544596516),(1348,3837377684775725506565),(1349,549493036112404539),(1350,9445746396616225063057),(1351,1098977826223456317),(1352,1107989974287294630),(1353,1107989974287171635),(1354,8523726907),(1355,572025879468318782),(1356,6509764628),(1357,3837314625581896466439),(1358,274854728576339464525059670060),(1359,1842030525804879918),(1360,8389492795),(1361,3837161484502867968005),(1363,53330475089945),(1364,137997233012830),(1366,1319612968828518444),(1367,262460819671553603842240454660),(1368,68726725238869),(1369,97927603561242183510564868),(1371,68726724984891),(1372,3911160151423622258708),(1374,7181500457),(1375,17614360255194815450199064448174727207),(1377,7181320242),(1378,29140078370836),(1379,4021858607171692167176),(1380,69825297104943),(1381,1139536058506838112),(1382,9372085538152712339582),(1383,140754603188319)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4c242fc16b04dd 0x7742dc88350c02 0x776098833506d2 0xf7c19a884b0695) (w 0xb841e185fb00e6 0xd2c1e483c70e66 0x77402a833500e6 0x16e624f854c83bb)) (q (w 0x143423783350811 0x180607f82508813 0x1c8241ac23b148e 0xddc3a441dd83ba) (w 0x11041ff849509ae 0x49c22f82990d8e 0x1bac2f1858d06d2 0xf1c19a850d08de))) (q (q (w 0x194403e80770792 0x1b40c0811686ef 0x28ac237c147113a 0x49c22f80490662) (w 0x125439786350a12 0xb5426081ab038e 0xddc2fd82e505ba 0xcd41a58347019e)) (q (w 0xf241e380790d2e 0x77402a83c30d66 0x30c3a9863486ef 0xe0c00980cf0136) (w 0x1bac20487330b0a 0xeec2a283350a46 0xddc32883c30d66 0x15403c83c70792)))) (q (q (q (w 0x102c31a440983ba 0x117c01880990186 0x9ec09b858b14b6 0x4de14c865104f2) (w 0xb6c171872f0981 0x4dc35a885313a6 0xf241e186b30532 0x77403c8697078e)) (q (w 0x641a2836900aa 0x1cca09bc377066a 0xddc20481370b96 0x1541e183c70792) (w 0x5cc0f641378e42 0x153425d826683bb 0x14b43f7829706ef 0x178c204c50d0462))) (q (q (w 0x15409b83c70792 0xcc4237440b8722 0xffc477446f8092 0x117c529843d0ef2) (w 0x125c32e8509024e 0xb9416e84c1092a 0xcd41a5807f0bf6 0xf1c1e1813703ca)) (q (w 0xd1c20580550792 0x99a16ec131066a 0xf1c2e5458b913e 0x163602a83c30792) (w 0x227c2e5c49f0985 0x1e9c04087de8bf7 0xf241e3840b0e66 0x102e09b805505ba))))) (q (q (q (q (w 0x1636205858d05b9 0x125424b8a530cb9 0xb6c17187790982 0xc542cd46eb84f6) (w 0x121c15984410c5a 0xda43148299008e 0x197422f81270c9a 0x9e41e387091312)) (q (w 0xec4067807305ba 0x1ccc32c840b0cc6 0xf0c2c6833512ba 0x1ccc375813700aa) (w 0x79419a858d12ba 0x4c416e8055026e 0x169c2f340558e42 0x2244094131823e))) (q (q (w 0x1e4352868b0c12 0x4de02a86b90b3a 0xb7623684671285 0x4c2c285ff057d) (w 0x1fc1a5895d012e 0x1e419a89430cbe 0x154233846d026e 0x197c03f895d14e6)) (q (w 0x1c8402a8137066a 0x1e6408843c80ab 0x108409bc3950059 0x102e0d380be857f) (w 0x9522c2c1030fa9 0xfe212ac1670ada 0xf5c365853905d6 0x59a175c5190ac6)))) (q (q (q (w 0x1f540b3458d891a 0x66411d81e11076 0x41c3b681490296 0x52e04e80708293) (w 0xdaa0f0c16b0985 0x2fa2cdc3c10536 0x11fc53640a38146 0x132417d84c28b3b)) (q (w 0x1c2625685608dd7 0x162a399c3b11309 0x6cc2e5458b849a 0x42414784208ea7) (w 0xa3c09b876d88c2 0x6c3b841378212 0x136427284228ef3 0xe441c487589027))) (q (q (w 0x1036206834a9077 0x1b1a425c0c30f05 0xc8426348119022 0x2742c88598911b) (w 0x7c411780fa813b 0x7240b3459183de 0x22b655680fa914f 0x15fc2c9814b0add)) (q (w 0x71c4a8414b8082 0x76e1dc81da8aff 0x164e1d881e90e79 0x28ca46cc29d1001) (w 0x7a429e48ef837a 0x24760c584b29237 0x14642ac830f10e1 0x15ce06285728ab3)))))) (q (q (q (q (q (w 0x18c2492c0c51325 0x59a3b7c1f30ede 0x70421148319062 0x108a0e0c4f9083a) (w 0x193a499c28f0222 0x115c378493f88b2 0x11644a749418d3e 0x257622c86a2929f)) (q (w 0x1aaa47bc8f70e09 0x1164334496188b2 0x259e22986f092c7 0x196a4c4c4a90879) (w 0x116434b499788ae 0x269e22680549333 0x110203cc079087d 0x75441449b78546))) (q (q (w 0x271622c80549387 0x1bf24e6c45300a9 0x4ac4c449dd889a 0x1e5a095c50502ce) (w 0x1d5c0b34797850e 0x112e22588d68eaf 0x1d7246bcaa90a79 0x17b419149898952)) (q (w 0xc5c1f545a98b52 0x27961e8842a93bf 0x676033819d0399 0xf8404849f180da) (w 0x5f40c380b10142 0x26a0c3c0cd091e 0x1d2a247c03d0186 0x14742c649f58aee)))) (q (q (q (w 0x123412887568b1b 0x65c26247578a82 0x122c1dc8538898b 0x281e16f867293ff) (w 0x1e6a50bc0390131 0x283c0f44a19844e 0x12ac40a4a0f8f36 0x122c246889702ce)) (q (w 0x14f429f851b0a3a 0x163429f4a238d2a 0x131a2c6c1e90a7a 0x6cc3a54a2b8a92) (w 0x292e1d8858c946f 0x1ca240ac4a91029 0x13c17a47298932 0x122c14383b9065a))) (q (q (w 0x294607481ec85eb 0x43c0c080910165 0xd02087c2450faa 0x1e74112837f86fe) (w 0x77c3fe41e383c6 0x1e761ed8802844b 0x2af220dc5010835 0x140449947fd88b2)) (q (w 0x24ce27c89fe9007 0x952444c5071111 0x11c09b42558472 0x163627c858c826f) (w 0x16724ffc4f91495 0x119c310459d88ce 0x1ca623487288c43 0x257a0edc04903b5))))) (q (q (q (q (w 0x34c237495f85f2 0x1d5e27c875688df 0x121a16ac88705a9 0x231450d44878012) (w 0x106e20d8698910f 0x1d5a34cc03112d9 0x334243475783d2 0x21c40d78676890f)) (q (w 0x25b650384c6835f 0x13ac28e858502cd 0x14740f145858eae 0x281e11d825102ce) (w 0x213250dc1750985 0x1292525c3db094e 0x90c43e42b7856e 0x59c22d881490fb))) (q (q (w 0x78e129840503c6 0x1c261ed825d0e11 0x1bca529c32907f1 0x197252cc69f08a2) (w 0x193a535c64f08a2 0xf0c3904997932e 0x29ce22c869e94db 0xd9a542c2610f71)) (q (w 0x23ec20e4aa58786 0x7a40f1848d0faa 0x205428c840509f2 0x253c22289630686) (w 0x78e02a844d12ba 0x266a3eac843087d 0xa644e54843864a 0x1424094843f1553)))) (q (q (q (w 0x2aae2028055088a 0x29b4539896313fe 0x11344ae81e312c2 0x1d5a4ffc055129e) (w 0xec44b185351556 0x25844ff8a6d14e6 0x11344ae894f03c6 0x43c4e7453580aa)) (q (w 0x11141a180cf0a6a 0x25845368a730762 0x11344ae840503c6 0x43e02a894f09f2) (w 0x258c1a18aab140d 0x101408789ef09f2 0x11144a7844d12ba 0x1124386410f80aa))) (q (q (w 0x112432e41e38e0a 0x30c04a45358cb6 0x21641078516939f 0x43c54c851780fe) (w 0x27724ffc0550ebe 0x1e7c42d49dd88a6 0x281e02a89ff12ce 0x29b627584dd0a79)) (q (w 0x287a555c6ff1571 0xd9c4e580310792 0x9fc3e981d9012e 0x10a45038aab081e) (w 0x1543af834b13ba 0xd43934a07866a 0x110404b81a5126e 0x27243cf89cb0532))))))) (q (q (q (q (q (q (w 0x281c42c820f03be 0xcd4093834b04f2 0x259c3af810f088a 0x24de02a89dd13fe) (w 0x43c49b85170ebd 0x114c340451780aa 0x27fe55489d2926f 0x1972503c517021e)) (q (w 0x281c22687071572 0x2aa628b840700aa 0x197240ac8150b09 0x113450386b700fe) (w 0x1ada503c0551552 0x8a45184aab889a 0x113432e414f829e 0x2ad603989c0955b))) (q (q (w 0x43c28b8a071552 0x145e077876e821f 0x1ab23b7c1d903e1 0x1ab60a881f301ee) (w 0xc5c2f1837506cd 0x486017812086eb 0x8bc0c985ad0b4a 0x70c3be826d0452)) (q (w 0x70401389488efb 0x116c145878506da 0x13d44144949880a 0x2aa619483f4940f) (w 0xece1d083b30855 0x1e140e080271091 0x10141db845b0516 0x146436487309573)))) (q (q (q (w 0x281c1af46c989f6 0x22c059828d03d2 0xbfc54e4a078096 0xdac3a1833b0e4a) (w 0xf0c4768a2906ce 0x279c19d875885ff 0x11dc2618495032e 0x1d44451831b062e)) (q (w 0x9b411382290492 0x146449f81c304de 0x197c32782ff0cca 0x43c32a84fb0a12) (w 0x7a44e181ee953b 0x12c04580b3044e 0x3243168629076e 0x8445628a9d0182))) (q (q (w 0x193c32886550c9a 0x243a4e1ca99021e 0xcc4546490f835a 0x1bec32483a906da) (w 0x9a451b826c951b 0x115c3184a37852e 0x21461b68850953b 0x18f431583b7140d)) (q (w 0x271a503c4fb0cfa 0x61c02d80910f32 0x2c405980670142 0x2272048c245009a) (w 0x244308804b033a 0x1b5431c83310762 0x29720c3c0c1021e 0x1cb405881f1009e))))) (q (q (q (q (w 0xfd41dd83d10176 0x199a0cec8430662 0x67400680090116 0x6761d4836d1292) (w 0x1e66025808b0165 0xda20cec03d0339 0x13540ec872d02aa 0x7bc113819c82ab)) (q (w 0x270c0c38a0702aa 0x1b7404a80c10422 0x25c01d803d006a 0xccc3a341558852) (w 0xfd41dd872b06ce 0x18d41d4836d0662 0xf40aa86af0d66 0x30408789c3012e))) (q (q (w 0x1e3c0334155812a 0x2b40c3c0a1016e 0x12c0458035033b 0xea4319860b012e) (w 0x55434d869f0186 0x254060810f1386 0xe741d689c682ab 0x101422d8784875b)) (q (w 0x39c07786f10e57 0x3bc4a4865a8e8f 0x1964087865503e6 0x55432786511386) (w 0x12ac09481a8913b 0x1444ec81d102ce 0x2e405b804b00a6 0x2bc05980a1013e)))) (q (q (q (w 0xea432686290116 0x227411380cf0cb2 0x270c32c810f0caa 0x66c0b340b982aa) (w 0x12ae0668a1082ab 0x19244ec97d03e5 0x28324bec04b0086 0x1ddc0598541004a)) (q (w 0x1dde1d480cf0116 0x1b1a4e1c08b090d 0x6f414b4a5d83a6 0x22c02184869577) (w 0x254061863d0c56 0x43c54c86d5076e 0x101408487368087 0x10e02180b8957b))) (q (q (w 0x152c24a8a7d0881 0x29f61e18aa5099a 0x2a9625481c9104d 0x204421e4ac183d2) (w 0x51c04f88a69023 0x121c02580270162 0x18e433a861113c2 0x9dc13986c6804f)) (q (w 0x2c455e87768163 0x3940af8810890f 0x9a408c1270a12 0x9e1d88127090e) (w 0xa64220819f03d1 0x13540738369028e 0x9c11381ef03e6 0x49c0878097006a)))))) (q (q (q (q (q (w 0x25406080c31022 0x270c31a40278f3e 0x25c0618637006a 0x9c35783a9012a) (w 0xc450f4027821e 0x164c36489888883 0x2e2243c3a90ac6 0x18e2013c043004e)) (q (w 0x1e7c44189cf08de 0x13e421e86c7061a 0x10c01384dd09f6 0x2e40938509021e) (w 0x12c0678186804f 0x61e3a586ac8087 0x252237c2610d59 0x9ba26ec1ef04c2))) (q (q (w 0x9a2c9c2691576 0x27d2013c0b908be 0x98426781d90b72 0x105a441c1f303e2) (w 0xf5c0d748a78026 0x6be28c85050ac6 0x28dc2c9814d0e95 0x32a4e1c5771313)) (q (w 0x2c2065c5bf0b2a 0x117c32686670116 0x2e4013810f0caa 0x49c22f8a7c8b2b) (w 0x89c13289ac8b7f 0x273e0eb81ee935b 0x28de1db87990c51 0x304064862d1582)))) (q (q (q (w 0x2aee33281270c9a 0x28de11380cd146d 0x12451b889d04dd 0x49c3af89f70c5a) (w 0x227622f851909f6 0x227422f8abd0c51 0x19542df86651576 0x2e42ca8659021e)) (q (w 0x2722013c0270ca2 0x1254124844309e6 0xdac3a187250532 0x124205cc50906ce) (w 0x59c3c6809f133e 0x271a221c1cb0392 0x217c0f944918652 0x35405f44f3845e))) (q (q (w 0x1656395865a81ab 0x16fe27d83b71235 0x26523c6c36d0d9d 0xea43c6885f86da) (w 0x246e0138073113b 0xd7a366c3b70d99 0x13ac27686c7054e 0xccc52e42a788be)) (q (w 0xa14363c35f144e 0x1b3422f82a70d96 0x18aa153c3b709f6 0x246c153845d157a) (w 0x29fa366c02700e6 0x20b6275850b105a 0x1f523c6c0730f19 0xd7c513845f0666))))) (q (q (q (q (w 0xedc29c86cb05de 0xb5c13842ef89f6 0x1e32148c2950522 0x270a14ac0271292) (w 0x1d403d80930072 0x1e343a3813a8f1b 0x1bd434f8a730386 0xa5601386cd052a)) (q (w 0x71c4e98a1904dd 0xfe431c82a90186 0xaa606787e30e66 0x89c0ed884b0c71) (w 0x20b44e389330f36 0xaa41dd83d507a2 0x49c08780cf0cea 0x18e41dd87e28553))) (q (q (w 0x46413780c30172 0x1e3409d813903d6 0x33c36d81c308b2 0xec415482110d36) (w 0x1cc08782950daa 0xdd44c44295804e 0x29f422e82ee8553 0xf0c2848127105a)) (q (w 0xdd6013807305df 0x31c51488eb0551 0x95c2df42a98786 0x35e1e1882d01ae) (w 0x31c1f582a912f5 0xa3413842a98786 0x4a42df84ed06be 0x35e1db84fb01ae)))) (q (q (q (w 0xa522dfc0c704d1 0x204433342958552 0x159c2a2807308be 0x1b3601382950a8a) (w 0x92409d81eb04cd 0x19a42cb81c30f1a 0x253c03986670d16 0x15142b385091292)) (q (w 0x1b3414a8211004e 0x24450887c68d9b 0xdc31c80918662 0xd404989890aee) (w 0xec403a807b00e6 0x1cce06786750db6 0x30c31c80490121 0xec403987330132))) (q (q (w 0x9c08780cf0cea 0x268416f84c28123 0x93412585491442 0x3a408c82670172) (w 0x1e3409d813903d6 0x84434d81c308b2 0x159c36686db0122 0xa542a28027021e)) (q (w 0xa5614686c68123 0x1b1e31e80cd140d 0x1b36059804b0c21 0x43c357866d0ccd) (w 0x1cce048802700e6 0x24408783750d5d 0x35e10880d686eb 0x1abc013807306ea)))))))) (q (q (q (q (q (q (q (w 0x1ccc359866d021e 0x199c2b343758122 0x1abc2a2802700e6 0xdd4048866d021e) (w 0x146c19f87c88123 0x4f409d4375876e 0x9a4125890a827b 0x1e7c34a473384de)) (q (w 0x1cc34a86668e8f 0x22723cdc091004e 0x9c039879b0ac6 0x1f1e0938aa48f37) (w 0x18f436383030422 0x19f41db80c10186 0x228c0cb87f68f93 0x1c5413782270e96))) (q (q (w 0x1f562bb8a2f038e 0x18f41dd80cd0715 0x19f4018803706d6 0x20544b3438b8a32) (w 0xedc096845f0faa 0x1f5628c867d0dea 0x84434f803d0d8d 0x1d403d838b0faa)) (q (w 0x1bec3e48099076e 0x9c03980910f36 0x1b1e3a5826e8717 0x6bc06784f9141d) (w 0x1b8436a85630762 0x1cc087838b0cea 0xa9a0d7c0270122 0x71c13782271446)))) (q (q (q (w 0xf742b383b709f6 0xdd444b42a7818e 0x28441b583270776 0x26401a8a2f0062) (w 0x76c32480cd025a 0xa9c32480cd0606 0x31c1db869508be 0x13bc08c89c8854f)) (q (w 0x7ac124853d026a 0x70c1378aa7044e 0x159c10886ab12c2 0x1cc15380c707ba) (w 0xedc27d807500f6 0xa9e0d78091004e 0x4d401c819313e9 0xe2e13781eb0276))) (q (q (w 0x1e6e06687c70605 0x13ec22f82950161 0xa6441540b1876e 0x3943e888b10f8f) (w 0x13ec05880e30012 0x1d2a3e4c0730852 0x9bc2bb81eb150e 0x1ff40e18039154e)) (q (w 0xd7c4a7828d0c16 0x1d403d80731402 0x1f5606383b709f6 0xd9c1b483c10881) (w 0x2643ea83330883 0x1ec3e480750852 0xa9c01381af018e 0x4f60e1813c854f))))) (q (q (q (q (w 0x1d2c1e082e90989 0x9bc1f585770af2 0xc844a989a9006e 0xc4a262c0c7038e) (w 0x129c02d82a3064e 0xe941b589c70776 0x3343cd803103b6 0x2642628639145e)) (q (w 0x4b408786750db6 0x1d403d8073018e 0x70c1c5826c83b7 0x116403a807b018e) (w 0x1b8436d81db0d36 0x9c04882a7021e 0xa5431b41af835e 0x12544d741db88be))) (q (q (w 0x18d40668798852b 0x9bc11385730c6e 0x1cc0ed86970386 0x1acc06383b7004e) (w 0x1d5404886bf090e 0x6bc08786af0cda 0x9401080668123 0x6be1e388c2804b)) (q (w 0x9a0edc0cf1085 0x195432c864d14f6 0x212153c10f0122 0x35a042c56b0b12) (w 0x1934013807305de 0x159c048810f0caa 0x24433282a707ba 0x39c077859481af)))) (q (q (q (w 0xbbe0668302854f 0x214181c33d06cd 0x13ec3268486810b 0x35c08780910caa) (w 0x193403980b08627 0xa82058c10f0caa 0x175c1b383690782 0xfc516857d067a)) (q (w 0x26ec09a813b005e 0x24fc15389f70386 0x9c21480b10c9e 0x1964328851909f6) (w 0x43c32a80d70626 0xc540f340278122 0xfe29c83fd08ee 0x2460e181c70c65))) (q (q (w 0x3bc058c7fb10c1 0xe2e03988628627 0x131627d85170ce2 0x3bc33887f503e5) (w 0x7cc0ec88be8ad7 0xe8419f83568afb 0x55c2f443a189f6 0xe2e1c5866e82af)) (q (w 0x13da2c4c41b0d7d 0x38c07282d7067e 0x146412e86768b2b 0x1bc40a086f28baf) (w 0x19ba2f4c6b30d3e 0x13b41ab466f84f2 0x1094474835e8cef 0x193c0a0865a8eab)))))) (q (q (q (q (q (w 0xdb419583f28283 0x1f2616b82748f37 0x26cc23884ed1266 0x1cf23eac3a90522) (w 0x20461d484fb0152 0x2c240ac2e30501 0x14f4398822708ee 0x2c628c80ef09f6)) (q (w 0x4be225812f0c5d 0x1942317c9bb0109 0x31c32d482b8836 0x218e1468a4c905b) (w 0x4d244ec28b0ea9 0x1afa485c13b0242 0x246e38286ab098a 0x4be4ac8497025d))) (q (q (w 0x145a499c72d10c1 0xe2e2c484fb0716 0x10043568a6f0825 0x9c3518739053a) (w 0x1a5c25f84bd0c9e 0x63c08786a10d4a 0xfac514826904de 0x141c2ad4517929e)) (q (w 0x1aac28b85190776 0x9a4124826f0386 0x246a28bc2270836 0x13ec398853909da) (w 0x19440a0865c8b13 0x253c2c48477004e 0x145c063841b044e 0x28742f14141876e)))) (q (q (q (w 0x145e1378593097a 0x23ac1f58a290f2a 0x31c32745898786 0x20b248dc5890b27) (w 0x31c1e1882b1266 0x89c48d85891057 0x13ec50541418282 0x59c0b482fe8b13)) (q (w 0x12543518a7f0252 0x142c28e854b100e 0xfa41c1853d14da 0x1fac2c986a50cd2) (w 0xbfe27d85890d56 0x13b428c838b0e09 0x13ec29f853d08ee 0x1d640cb84c28717))) (q (q (w 0xedc1c5451d8ce6 0xe621c5c2ff129e 0x28a43ca85899186 0x43c29183e907d6) (w 0xe2c2c9c3c311d6 0x153c130882a9187 0xf0c27d853d0a16 0xbfc1c588c3076e)) (q (w 0x5e40e641418282 0xbfe28588f2839b 0xe2e27d86770a79 0xe6233bc4ad0e01) (w 0x141c2ac842b06e2 0xe0c18b87310916 0xfa41f58a290492 0x89c087852304d2))))) (q (q (q (q (w 0x5043558acf0d4a 0x193c15486968733 0x22141cc841b110a 0x12544a342a9844e) (w 0xedc39884770986 0x99c12480c70cca 0xe6611381c308b2 0x125c4ac87f1098d)) (q (w 0x35c448865c8ab3 0xe642a283c30836 0x35e15480c70c9e 0x1aaa154c41b1571) (w 0xfa21ccc4fb1416 0x11dc1c184c313f2 0x14ee28c853b0a7a 0x245a380c197122d))) (q (q (w 0x163435f818b045e 0x14ec34a83b70836 0x221413682150492 0x14ee3fe81c309f6) (w 0x31c1db87610a79 0x50427d83990a76 0x25c41d9439981ae 0x14644ae853d080a)) (q (w 0x111422c8961089a 0x35c0a084fb0732 0xece18b85888733 0x148c1f48a2907d6) (w 0xaa432e453b821e 0x3041e188d7092e 0xedc27d8593018e 0x35e0a080d70732)))) (q (q (q (w 0x11dc26184950eb9 0x29cc33e87310d92 0x35c34f86fb0386 0xbfc4ac4141876e) (w 0x13b444e42a9900e 0x256423b853909d6 0x13b447942ff89f6 0xc4e27d84c50626)) (q (w 0x1bc401382ff0de5 0x106c12286b30626 0x70c0a0822714e6 0x1bca122c0d70d3e) (w 0xedc12242ff804e 0x11dc4ac82fe848b 0x14fc34f81c30282 0x91406b83b70836))) (q (q (w 0x50606685ea81af 0x91606386a50a75 0x20e1db808d0105 0x182c0a0832d07c1) (w 0x193c063826f0356 0x14644fb8633019a 0x13ec1ee80d70ace 0x1e6430542ff86ea)) (q (w 0xeec06682ff044e 0x27dc319864f048a 0xedc2b3894f0a32 0xbfe1ee80d709f6) (w 0x3bc430857d0ce1 0xe660eb88608627 0x1ce21f0c03b0fc9 0x21f2262c4990536))))))) (q (q (q (q (q (q (w 0x1e541f5453d811a 0xedc27d853c8afb 0x163604180268a7b 0x1c4a189c2270625) (w 0x148c2c4459391d6 0x1d2c1cc45eb821e 0x79c3e68a050c42 0x19c623d81e68733)) (q (w 0x1b263e681930e95 0x21a2398c8470985 0xedc27d808d0486 0xfa42f583ea8ebb) (w 0x96c5498a3a8bd7 0x47408c862f0a0e 0x1944108865d0f9a 0x3040638083004e))) (q (q (w 0x115c08781c30bd6 0x35c2b382ff0ffa 0x163432e411987ba 0x13141f580c1018e) (w 0xf7406b8567062e 0x17ae18d86708b1b 0xbfc22b858d0232 0x14f436486508233)) (q (w 0x14f631685e3019a 0x8dc2c6c47d123d 0x17442e086c911be 0xf0452485bb0bc6) (w 0x14f44818215077a 0x70c442826d07da 0x146427d89f71142 0x115c1ee80d70ace)))) (q (q (q (w 0xef417f87fd0782 0x14f6291810f0232 0xf8c1cc80830ca1 0x178c29e80c1018e) (w 0x159c17f87fd08ae 0xef41e083dd01ae 0xbfc22b85eb0232 0xe661e1857c8233)) (q (w 0x171435a822f0b59 0x1bfc066824f0106 0x130c0cb82150a8a 0x9b411388a308ee) (w 0x27dc31f81c3110a 0xbfc416851909f6 0x253c1ee80d70ace 0xccc53a40838232))) (q (q (w 0x1ac0cf884c8233 0x1cc01a829905de 0x16c04a809906d2 0xc9c21542ff864e) (w 0x914327453d865a 0x9143fe8588848b 0xfa41f58a29062e 0x10aa122c10f0a46)) (q (w 0x19a408c82f505fe 0x3341dd8375076e 0x1fac28c89f70c66 0x91404184fb0c9e) (w 0x5342e4824e8233 0xc6c10a851d10f2 0x9b411385190ea2 0x70c3fe88850ace))))) (q (q (q (q (w 0xf0c1e083bd0232 0x35c27d8523048a 0x466041840707ba 0x139c19f870913b1) (w 0xedc3268a0105de 0x18a2122c2f50a32 0x18b42b382450116 0x31c04183dd01ae)) (q (w 0x280208cc1190192 0x14dc13a84f703ea 0x1cac013841d1006 0xa2c28c84050a0a) (w 0x13ec226856712ba 0x111404183dd01ae 0x2872041c11912c6 0xb944504119892e))) (q (q (w 0x1d42bc41f58982 0x7d41f6424580f6 0x118414582b283eb 0x43c29183b28567) (w 0xfa41f58a290cbe 0x52623081488767 0x10c228ec2250c51 0xba22bec4d106c6)) (q (w 0xfb42608a0508e6 0x6cc0c9826c88e7 0x11cc43c85ab023e 0xc54452841c88e7) (w 0xffc15984610516 0x11cc40684330cb6 0x197c0968299053a 0x15f41b483bd0782)))) (q (q (q (w 0x19744fb862d0092 0x125404184fb004e 0x19941dd8519135e 0x20c28e83b30786) (w 0x7b400b80848767 0x1ca4261447383de 0x26b4451831b08ee 0x89c1328229045e)) (q (w 0xd9c396833b08e6 0x9c32e84fb021e 0xecc1db85190ca2 0x9c32e836b053a) (w 0x1dcc13182a888e7 0x197423986650ace 0xedc1ee84fb004e 0x6ac4be44738766))) (q (q (w 0x12540d3873f0c52 0xf8c3328519135e 0x11cc32e83bb0786 0x3243168767004e) (w 0xece04183b30182 0xcf4239c07b145d 0xa741b380950132 0x1ec472458986d6)) (q (w 0xfa41b380950676 0xdac18c80311452 0xc661f585890132 0x4b427d89f70b11) (w 0x162628c83b30106 0xdac007803114f1 0x162404c809506ce 0x229a2c4c3b3021e)))))) (q (q (q (q (q (w 0xc622d5c7e501ee 0x164c041812d0a46 0x97c15443198766 0xe6428b87730ace) (w 0x16242c983190d7e 0x28a41f583dd09f6 0x14ea18cc3e90706 0xc6601383190e0e)) (q (w 0x145e1de83c11141 0x14ee1de83c103e9 0x25403d807512fd 0xef443c853a8b13) (w 0x26c42c4c57d0b12 0x148c08783b30632 0x12f42f186c68b27 0x11cc04a44bd8636))) (q (q (w 0x2b0c14e81d90132 0x11a4235857d0862 0x13ec28c89f70b26 0xecc18c8083025a) (w 0x11ce091882688d7 0x71c23085850c92 0x238426487050356 0xe0c28b82e105ca)) (q (w 0x162424a869507da 0xf0c08787130a46 0x1c4c2c4849b097a 0x20c087852308d6) (w 0xc641de83c10786 0x1d5c221446b8766 0x334508806b03d2 0x110e18a8049076e)))) (q (q (q (w 0x69c4fb86350a76 0x96c28c8561092a 0x1afc35c866d0a0e 0x13ec087852308d6) (w 0xf0c1dd80270106 0x110c0fa446b8632 0x12540d389f70c82 0x141c12d85190ac2)) (q (w 0x11ac38386850e1a 0xeec1e183c1077a 0x43c29180270632 0x20c3b3808309f6) (w 0x39c13c876883eb 0x150423b89690826 0x1e1218cc40109f6 0x4c20c441388c2))) (q (q (w 0x31c0fa44438022 0x28a445041f58766 0x2c13a43b387d2 0x37c072841288d7) (w 0xedc0458a26897b 0x277414581090826 0x280228bc08303ea 0x12f404a807304ea)) (q (w 0x277406383b70a2e 0x12f60fa8083155a 0x291c0a2819b0475 0x77c4e48601041e) (w 0x13ec49b8027041e 0x12f409381f5088a 0x41c013419b8106 0x12f40cd81f58e56))))) (q (q (q (q (w 0x13b441940838106 0x13ec45c831901ce 0xb020cdc08d0802 0x89c3c042c18a46) (w 0x70c28c873d007e 0xfc1738acc897b 0xea427d830907fa 0x1a8433586aa85cf)) (q (w 0xff654a8abe8613 0xc8c13780610275 0x19cc2f8817502e6 0x268416f895f0b7a) (w 0x125c0e18a1d12b2 0x2c453486b680c3 0xea4291870d0ac6 0x145e441877c8163))) (q (q (w 0x14ee35b808d12a9 0xc8a2c4c4fb1219 0x16f414b85f10e2a 0x131c23e847b0bc6) (w 0xa144f245938986 0x34415783f51086 0x28742c980910662 0x1aac18484970532)) (q (w 0x118c35084c50582 0x1a7c1b683a90d4a 0xb06226864f0106 0xc262b185d713b5) (w 0x10942a082cd0d2d 0x1cc27884ed03f2 0x2440688842859b 0x11dc24589590856)))) (q (q (q (w 0xe8418486ab059a 0xb04145864b10be 0x1a7c33483a906da 0x1982048c08309f6) (w 0x20c32c42c189a6 0x11ec1898540859b 0x1bc435985e908ee 0x66e121819a8627)) (q (w 0x47427d810f0626 0x24437885670a32 0xedc06b8083089a 0x17c4270813a823b) (w 0x257c33985bd02e6 0x28744ac84c705be 0xcfc3e54313892e 0x1c2417a8a350857))) (q (q (w 0x7a413780c30c7a 0x138628c867d044e 0x19f43ab87090b01 0x22242c0c5070a32) (w 0x122c24684c3092a 0x141c270854108ee 0x70c041867d09f6 0x113406b85670a32)) (q (w 0x244166811d076e 0xaa44c389a0823b 0x13ec25e8665092e 0x11341d4836d0386) (w 0xa92270c091023a 0xd415c82b5064a 0x3bc349813b04f2 0x11ec1fe42a586da))))))))) (q (q (q (q (q (q (q (q (w 0x19ac4068a1d08fa 0x1afc39782b592b2 0xad21fec7fd0386 0x11343fe8665092e) (w 0x2440e1811d0ac6 0x131a15ac4e10cb6 0xaa624b82a9130e 0xb9c54680c11325)) (q (w 0x1cc0e184bd0552 0xea404184fb0d9e 0x66c1fe42a986da 0xaa42b183a9054a) (w 0x4742268463056a 0x1c120cdc0910386 0xaa42b1819b00c2 0x20c29182b50ffa))) (q (q (w 0x18608e8091089a 0x89c0e18781007d 0xa2c22684fb0716 0xea432584ed06da) (w 0xfe048811d00c2 0x10942a0817f11d1 0x794332895908ee 0x66e0e1828b09f6)) (q (w 0x1994328895b03f1 0xa2c42f81c30336 0xea432584f109da 0x7e623886228337) (w 0x66c3fe81c30626 0x184203803f0ac6 0x24408e83a906da 0xfe0418523089a)))) (q (q (q (w 0x4ec01c878d0a2d 0x70c48180ef0f9a 0x1bf4058865d0a76 0x1bcc38386a312ba) (w 0x9d2030c083007e 0x192c1b6868508e2 0x20c37980610752 0x7642b7403f807e)) (q (w 0x151c08f84d70b4a 0x11ec09840618cc2 0xbaa048c4c1140a 0x2c61d484fb019e) (w 0x158c1eb879b0d95 0x18a208ec6650a32 0x13ec08e4131811e 0x194208ec2cd0752))) (q (q (w 0x1474519888701ea 0x197c096824b049a 0x9ac4f989588337 0x304068862d038e) (w 0x1dcc28583bb07ea 0x24418a819b084e 0x13144068a1d053a 0xea409684fb0cd6)) (q (w 0x24624b84010cbe 0x18840cdc1bd12b1 0x203450e829d1466 0x92c24b866b098a) (w 0xdb4048426b849a 0xb3401f811d0cb6 0x894315409193ba 0x1d403d8576823b))))) (q (q (q (q (w 0xaa619e89e6854b 0x203439c829d13a9 0xcec10f8a8a856b 0x15c42e385e7049e) (w 0xa741b54007800e 0x28d416c800685cf 0x15541ed83d90552 0x1bec28382490dea)) (q (w 0xbae14a82b48553 0x100433086fb0552 0x16ac03d846e8553 0xb9c18182a90627) (w 0x1bd42008661098a 0x76403a84dc8553 0xe2c18982b48717 0x10043308739053a))) (q (q (w 0x15841dd82a887fb 0x141c1fe84950fba 0x92437d85190dea 0x90c04683188553) (w 0xaa43598319876e 0x20c37d8519025a 0x1ec423981e88553 0x9a403981ab0182)) (q (w 0x12543a5818704ce 0x4b418182b50aee 0x1c5431e867d0dea 0x8641be815687fb) (w 0x1c452284d703de 0xbac19e81d900ea 0x4b429183fd0776 0x1bec28c86f50802)))) (q (q (q (w 0x17b419189ac82af 0x105c0c386ad04fa 0x55c07b85ab00f6 0x146426286f50802) (w 0xa520abc7150df6 0x417382b50776 0x14640968157000a 0x263426140058df6)) (q (w 0x62c0d9849b03d2 0x19f427d83b7000a 0x1604186fb0a32 0xaa4002811d0d65) (w 0x1fd447040058106 0x1c2bb847b030e 0x19841b6838b0802 0x1e38984c50802))) (q (q (w 0x36c0178a7b012d 0xc4c003411d853a 0xea40588713023a 0x143a384010cc2) (w 0x1e048803f13ba 0x146429183190bf1 0x89431141578106 0xfc00381570d7e)) (q (w 0x125415a400793ba 0x72403a807b104e 0x89c0f486ad0246 0x1ddc3114157825a) (w 0x62c0ab418789f6 0x1c4c08e818703d2 0x2c438a86490d2a 0x2444ee803f000a)))))) (q (q (q (q (q (w 0x1d9c35f4007800e 0xfc00280070162 0x2b2a002c9dd0122 0x182002c0050106) (w 0x23ac14e80f706c6 0x9ac335880d118a 0x28ca003c401092e 0x11b4522859311a6)) (q (w 0x2034031829d099e 0xf1c24b866b084e 0x20c003877b0792 0x8943044007825a) (w 0x186096826b0d72 0x11b42c988d311dd 0x28744068063053a 0x125c262866b084e))) (q (q (w 0x4b4041800700c2 0xeec17f84ae800f 0x10cc322882709a2 0x6f40e38a330c7e) (w 0x1a042a2826f0356 0x92c24b89dd0dfe 0xc3c0514061849a 0x16418a84af00d2)) (q (w 0x18fc26381c9104e 0x48c03080c304c6 0x1514096822703d2 0x92424b89dd0d02) (w 0x1843bb860e80c3 0x1bc406783a909f6 0x2444ee8005000e 0x18fa030c083007e)))) (q (q (q (w 0x1dcc38a83bb13d6 0x1bc41d480cf00c2 0x1c24b88d90106 0x2444ee8005007e) (w 0x16f42418958800b 0x47c51985a5037a 0x1e5c0ed89d8800f 0x118432583a109e2)) (q (w 0xea427d836d0516 0x186002803f059a 0x41c32584f10825 0x1a63b6862a80c7) (w 0x122c2c083751469 0x141c3ab80690e12 0x20c1db867d0a32 0x18f402484aa8123))) (q (q (w 0x256426081c7062a 0x16140348477092e 0xedc04886fb08c2 0x1a622680830cfa) (w 0x2822048c1d7029d 0x217c1d087d51022 0xea42b1836d0516 0x28e002803f00d2)) (q (w 0xea4051836d03f1 0x28e01f800500d2 0x28c4309825f0ab1 0x2562058c0910aea) (w 0x4760de822f03ba 0x134c26584270162 0x125c04880070866 0x164410c809c8123))))) (q (q (q (q (w 0x76403a807103de 0x25b43a940718006 0xaba04ec14d0366 0xc541b6828b08c2) (w 0x1c404e80911152 0x1d0c14c829b06c6 0x236409684071002 0x148c0518497143a)) (q (w 0x18401f800500d2 0x148c03185f880e3 0x18e03483a90106 0x23431a83310565) (w 0x25414c80350186 0x217c0398801012e 0xea40388063092e 0x18401f800500d2))) (q (q (w 0x22c3134005889a 0x20c37986850cce 0x71431e4005800a 0x1d742c480cd01ce) (w 0x1434f8659004e 0x9c002403f8106 0x259c01f876700c3 0x37c2c4403f8106)) (q (w 0xfc030808d0cce 0x83c2848a90807f 0x2345004063824e 0x37c06b853704ea) (w 0x13ec145841d03ea 0x184088840508b6 0x1a601f80050e56 0x1a41d482750c95)))) (q (q (q (w 0x1cac06f80610222 0x20fa002c005007e 0x1e1c1a4403f811e 0x1a623b894280c3) (w 0x130a038c3d51551 0x2612041c47908aa 0x20dc2604091873a 0xc2429c86e108ee)) (q (w 0xe0418a802709be 0x33c05083f90da6 0x146c1ce875b0cea 0x1b6401386d2813b) (w 0xe743ad809d089a 0x1f8a04ec3750a36 0x43c35840a381a2 0x43c30840b18d5e))) (q (q (w 0xf4404e40d7800a 0x47e1d1842a813b 0x3e04c800f0129 0x536119822b1441) (w 0x53e46588cf0b61 0x14fc2a085190acd 0x61e11a8a5082af 0x25ec51483870589)) (q (w 0x93c28688f50786 0x31c18285ad0b8a 0xbc018843483b7 0x20a441a41dd8132) (w 0x18c10781df09fa 0xc1430c848883eb 0x86618d888083f3 0x39c26780690841))))))) (q (q (q (q (q (q (w 0x1a611881f303de 0x93e08780050da9 0x2c635880050161 0x80a135c23104cd) (w 0x1cec1e5427d8a06 0xace0e180828553 0x10441ac83830a65 0x8c44d542b584f2)) (q (w 0xb9e19c8348859b 0x9f2175c3a71035 0x12e4113866d011a 0x35c30886910b7e) (w 0x37c00480e300aa 0x37c3f9427d8492 0xbfe20f849301ca 0x37c071808d0401))) (q (q (w 0x37c0ad82fe8613 0x35c31242ff81ca 0x24f4218430f8012 0xc1446e43138866) (w 0x14cc55b838d071e 0x1f040c781bd0032 0x1a2c06385bf04de 0x1a4423c84530c9a)) (q (w 0x83c3344319861e 0x140c33a80550c36 0xc6411381fb0406 0x1cc06f80e30cda) (w 0xc6622984070c9a 0x174433c8a4906cd 0xe3c26883398502 0x1a2c4358419082a)))) (q (q (q (w 0x13341c7833886c7 0x7ac3e0881f0a66 0xc6403f807b06c6 0x1a44345845308f2) (w 0x24b218cc64d061e 0x25fc1628339870e 0xbc450083330e32 0x109423b849305b2)) (q (w 0x13fc14586790c4e 0x1ec03a86110e56 0x37c004815b00fe 0x1cc348868b01ca) (w 0x139c13e87a285b3 0x14342598a010d2a 0x14b416382f10a16 0x19e421284770926))) (q (q (w 0x57c072815b0516 0x116c222869107ba 0x1404101822705fe 0x1f120afc0df01c6) (w 0x57c33a838d0806 0x19b42808203044e 0x193418c868105b2 0x39406f80e300e6)) (q (w 0x1efa072c30f0d22 0x2a64326415f871a 0x13b42ca40e581ca 0x111417f893684fb) (w 0xb661cd83f6858f 0xb1e49b8501058d 0xd6c421828504f9 0x34c1d5836d06b2))))) (q (q (q (q (w 0x80c113884b001a 0x1543088503011a 0x35c06f80e3058e 0x19f4004864d0cf2) (w 0xdb41ad40df81ca 0x2341d580df09ce 0xb1c02a86110a06 0x39433e867901ae)) (q (w 0xca452f40df8012 0x2bc05d811f05ae 0xeac06980b3009e 0x91c118884b001a) (w 0x39433e816302b6 0x1a4406f86370c9a 0x10b205dc00901ae 0x14b41b4837308fe))) (q (q (w 0x133c26a872d0a5e 0x1a4411885450d16 0x2406f863701ae 0x2ec30840e381ca) (w 0x38c0f7807300fe 0x35c348864d0462 0x2ee00480df0c6e 0x17d403f81af0725)) (q (w 0xe0c2b2885081c7 0x212c006867d01a2 0x39405d86950e6a 0x35c348864d0462) (w 0x56e00480df0c6e 0x1541dd84b70e81 0xe0c0ad86750146 0x159428687350a5a)))) (q (q (q (w 0x212c00680bb0d2a 0x39433e864d0462 0x35c34880df0c6e 0xbc04b40bb8012) (w 0x2405d862481bf 0x1dc03e85768177 0x10ec0d184b481cb 0x14343f0415b887e)) (q (w 0x114c11e888a82c7 0x140444541a3888a 0x20920d1c4530346 0xeac325424780e6) (w 0x9d422c80550c22 0xb4c16482cf1226 0xdb423a427d8176 0x284c54e861100e6))) (q (q (w 0x9f4307847904e2 0x35c30e427d8176 0xb3c489827d058f 0x9f605d82d30592) (w 0x183c16bc4791539 0xd5c1ac84ff00e6 0x35c30e827504e2 0x244c22c80550c22)) (q (w 0x2ec16982c9059e 0x35c2f7861c85e3 0xb4c16482cf1226 0x8c40f942ff8176) (w 0xbfc23b842501ce 0x1cc1aa82d71116 0x154308861d04ee 0xbc41c1827101ae)))))) (q (q (q (q (q (w 0xb24167891308b2 0x21aa17fc0bb05a6 0x25cc307847901de 0x9d4178838305fe) (w 0x15430880d70c3a 0xb4c16482cf1226 0x189a178c4590176 0x15c422d85b110fe)) (q (w 0x1ec03a8a9b047a 0x7c426584cd1116 0x26d4295886b0622 0x182413b8383069e) (w 0x18a402a861104e2 0x187422c83c505e2 0xb24167891301ae 0x22fa17fc0bb05a6))) (q (q (w 0xb8403a84d11536 0x208c16b886b082a 0x9d417f8a010c1e 0x15430880d70c3a) (w 0xb4c31484591226 0xbfe05d82c9059e 0x5f44a987cf0019 0xaac1568493072a)) (q (w 0x28043c284250706 0x39c077888b09fe 0x35c13a827104ee 0x154308827d146a) (w 0xb4c16482cf1226 0xbc431484590176 0xaac15687ce861f 0x8f4089818102ee)))) (q (q (q (w 0x11e444584ff084a 0x71417f800d08ee 0x7941388277061e 0x184406b861d025a) (w 0x18a422c891300aa 0xb2416782d305e2 0x5dc3e742ff8176 0xc3e3aa8425009a)) (q (w 0x124c1ca817d0f9d 0x8f415582ad061e 0x249416b800d1116 0xbfc039835306a2) (w 0x1874308862905e2 0x28d406b845900aa 0x9c413b812d04fa 0xb3c169891304ea))) (q (q (w 0x9f60f280bb0592 0xaae23080d70479 0x28d2156c27709fe 0xb4c16482cf1532) (w 0xf043ac42f18176 0xe1c0da81bf05ff 0x254c18e84c907d6 0xbfa0dac0c50642)) (q (w 0xfac0c8838f070e 0x6fe26084c907da 0x26451780750129 0x189c20081dd0b56) (w 0x9cc13883150e4e 0xf140da800d0092 0x114c06b861d08f2 0xb3c16986091226))))) (q (q (q (q (w 0x9f430580bb0592 0x132433f81be801b 0x114c1e28609001a 0x244c06b861d08f2) (w 0x2ec16982c9059e 0xdb451a8629018e 0x2ec16482cf05a6 0x8c43dc881e801b)) (q (w 0xd6427d861d00e6 0xab4307800d06ae 0xb4c489827504e2 0x182c05d82c9059e) (w 0x11e42f741b584fa 0x13fc27d860f0c3a 0x18a20dfc1b50706 0xd741d5807305e2))) (q (q (w 0x6fc0da827504e2 0xaac44541b58176 0x9dc0df81b5001a 0xb3c169891304e2) (w 0x9f430580bb0592 0x15422687d0801b 0x184413e860b04e6 0xb24169800d1226)) (q (w 0x2412006c0bb059e 0x2a3a0dac5030706 0x11e4435853301ce 0x140c11e81bf8c1e) (w 0x1543088275036a 0x9c400686370346 0x244c06b861d04ee 0x2ec16482cf05a6)))) (q (q (q (w 0x9f423081be84fb 0x140c30e8275036a 0x35c0d180550c22 0xb3c489827704e2) (w 0x18dc05d82d30592 0x2341ae40d7801a 0x154308827504e2 0x76c48e855c8347)) (q (w 0x2a9c31183bb0492 0x25ec46783e91196 0x18a42b481c3018e 0x244c304836d146a) (w 0x2ec16482cf05a6 0x68c29180d70c16 0x154308800d0c6e 0xb4c16482cf1226))) (q (q (w 0x9c411e845b0176 0x2ec16482770a46 0x188c0ef88aa8347 0x11e43f087a70a16) (w 0x9d413b81a30c1e 0x68e00686370176 0x68c02a81b50c21 0xb4c489827504e2)) (q (w 0x18dc05d82c9059e 0xb4c48982c7001a 0x68e05d82c9059e 0x68c28180550c21) (w 0xb4c16482cf1226 0x116400686370176 0xd92006c0d70c16 0x24206bc33b0bca)))))))) (q (q (q (q (q (q (w 0x12743a040918ac6 0x198417941a38e22 0x5ac55741b58802 0x9a410f86d10266) (w 0x100400181b504de 0x1a240f380f88267 0x15d43ac85270b32 0x6d610d800310ee)) (q (w 0x6fe20086611275 0x21dc0da85270829 0x4cc10d8a65037e 0x1bc26b8ac306f6) (w 0x100404c809500ea 0x4ce3f3886080df 0x225a0dac4cb0a5d 0xfb210dc329065e))) (q (q (w 0x86c4cd421f871e 0x2bc2af80a10522 0xeac04683590166 0x2be06080c30c92) (w 0x2a10dc5d10501 0x9ba13ac3b50746 0x1b1213bc17502de 0xba4296427d880a)) (q (w 0xda44bf82fd02ca 0x13540ec872d00f6 0xa460f681f3099e 0xdb44a2817f015d) (w 0x11e4382417f8756 0xbf41b989348557 0xab6063872d06d2 0x1c5a057c36d015d)))) (q (q (q (w 0x1bbc370800508f2 0x1bec05786be858f 0x2a9c13682270462 0x64c48b40af84ce) (w 0x4d4057821d05a7 0x87609680e70e26 0x1bbc00287170386 0x1c5c3d686e108b2)) (q (w 0x133c37786e1000a 0xab626a82ac85e3 0x9bc134818f122d 0x59417282ad04ee) (w 0x41c35f823103ae 0xb1c38282f10d56 0x1438b80e70e26 0x16ba156c6ef0dc2))) (q (q (w 0x6b413285b114c6 0xb1c4b0821c858f 0x140c04689bf0d56 0x89c119822b0d7e) (w 0x133c156852d1286 0x1b8400287170e26 0x23dc20a421d8dde 0xeac42f42ad8e0a)) (q (w 0x4d416980ae858f 0x258435580e70e26 0x8cc115808d137e 0x268c35f8503044e) (w 0x1438b80e7043a 0xab2178c6e10dde 0x188a156c0e710be 0x23415682f3820a))))) (q (q (q (q (w 0x132c1c180c70df6 0xbc4296853304de 0x39c10e89a30d7e 0x1bbc37080050e2e) (w 0x31c0bf86fa855b 0xaae08682aa82ff 0x76a178c3ab1289 0x9dc13786fb0456)) (q (w 0x64c389817f05e2 0x1aac0578961026a 0x1438b82f301ce 0x1bbc00287170556) (w 0x268c35f82ad011a 0x1438b80e7043a 0x1aaa057c6ef0dc2 0x1afc17980af0386))) (q (q (w 0x1c5c073821d1346 0x2be37786e1000a 0x5fe05682230165 0x6d2057c0af0cc9) (w 0x132c4c141b58706 0x88e1d58a5e843b 0x28fa155c0490c69 0x127441d42ad85c2)) (q (w 0xbce41783f885e3 0xa2c27f83ff0839 0x25640b5896885ff 0x27c055430f88fa) (w 0x1ac402a86ae8623 0xc7620585608633 0x19ea199c0cd017d 0x1e2c1a3434f8802)))) (q (q (q (w 0x22c31b435180fa 0xd5628683be86a7 0x5521abc0b10d79 0x61a0aac22102f2) (w 0xa020bcc7ad099e 0x61410140138026 0x616280810d083e 0x56e13982cf02b5)) (q (w 0x61e20285091006 0x384110c80304e5 0x1014284843d0876 0xdfc11d87e881c3) (w 0x22c428c84a904a6 0x77c20289ef030e 0x107a070c0e10a02 0xb2c249823d11f6))) (q (q (w 0x14242b684f70682 0x38428081df080a 0x108c014827081c3 0x77c202810d030a) (w 0xeec05141858a02 0x14240ad40a38706 0x200c0c280e1080a 0x88436240e1880a)) (q (w 0x2ec20280e10252 0x108c39b827081c3 0x4a4088800c8253 0x38405d84050a02) (w 0x4a6044802c81c3 0x32070c45b01c1 0x43c32b415b8112 0x268434f41858caa)))))) (q (q (q (q (w 0x14341bb8942830f 0xb7c3ac42218462 0x9bc1348533031e 0x4aa11ec8cb119e) (w 0xd32095c4eb0a42 0x65c3a0427186a2 0x27c05f42738e3e 0xb2e226895c813f)) (q (w 0x2af21a0c3a90759 0x140c184435188ba 0x2461e780908613 0x1e5a046c08d06a5) (w 0x13ec243435389f2 0x7e623381f886b7 0x1b321aec0750edd 0x22ec0a74363819a))) (q (q (w 0x77622481dc829f 0x8f21aac8eb06a9 0x1164354423d9176 0xdde226870a86eb) (w 0xb8404b86991395 0xdee2db83350692 0x1c8400182fd10a5 0x1a2001c9cb06f6)) (q (w 0x111403f837b94ce 0x3844cc437d80aa 0xb2c087837506fa 0xdea165c055129e) (w 0x26921bac055088a 0xd142f7816508ee 0x24fa1a2c23104f2 0x274a165c0550596)))) (q (q (w 0x15442e837703a6 0x18a20e9c10f066a 0xdd4039807f026e 0xdd608782cb03a6) (w 0x16dc170840f0005 0x1eec48488b503e6 0xdd43af823100fe 0xb2c0e9810f00aa)) (q (w 0x296c198864286eb 0xd401880c30e4e 0xb841c48097012a 0xcd42db834904f2) (w 0xa644ee842903a6 0x1d7c4e5872105fa 0x1bdc0550596 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2150183033198975198639124753096724),(2,16980287575),(3,21103644623546378361095850844766920710),(5,119860593524869),(6,132),(7,2147688453),(9,1459212463857246217),(14,846777897163235461),(18,7674732831760427630725),(19,139103724535895),(31,8449568153646822473861),(33,1013395138041413765),(42,6980034645),(43,5476443726140886613743508215889926),(48,414377898989232148),(49,127006345175209),(52,8560320682276428357652),(55,2109625644956748708408587375026195),(56,8302025743848468381841),(60,76775866388575340004229286),(65,563010433339228201),(66,28412966872728175315566596),(70,14295408692),(72,1148557008301678808),(78,1153060607929049172),(79,999903583431557262),(81,1153045209396535389),(87,139649050722388),(88,16980017204),(90,122610311659660),(92,8523224515653237719127),(93,163),(101,262472305868936625201118117904),(106,67102393535080832861208718),(107,563009333156831302),(108,53330340872217),(109,56631627399206),(110,6510329873),(111,21442154627079),(112,15504023733),(113,8214690355266556165292223898001429),(114,1824004580007124998),(124,10773132750418941878276),(125,10773348923201055662084),(126,10773348927599370608644),(135,16979255381),(137,810742502202318980),(138,1026915284316102788),(139,1026919682631049348),(140,69825901322327),(142,572013781082062893),(143,17114554581),(144,1324114368627269641),(148,7231938918596048126085),(149,77078282310919730769502370),(151,572016533216993321),(152,117110136283160),(153,4612140932571314167849),(155,1135033011521355909),(158,3837161480653973397512),(159,563003285439946777),(160,936845490791784488),(161,563006585048571945),(164,9335083926778918805640),(165,14955478253783960612821494541750157316),(166,314474552821487180410968842286),(167,1783494178089844768),(168,55528894341140),(169,1148544910921973926),(170,105016045478050),(171,9335151509363517784252),(173,1482901),(174,69827377856572),(175,563009333559468052),(176,572014334193483838),(177,69827377799260),(178,563000534983155748),(179,102266259734690),(188,68723033874473),(191,76170444013856571874508940),(194,16980279320),(195,8264898010239397003344),(205,69826236964909),(206,557139514502124644365111459973),(209,572025879132758064),(211,16040902799),(215,8523571287),(218,121504424288316),(220,68723436593188),(221,32988368936977),(223,468430992873742368),(224,626467786025566774630070681732),(226,468396903651024913),(230,103915728519336),(231,15053106172381042032672),(232,11879645328),(233,92917054758997),(237,2535563673064448446493933422608409),(238,3800484196624749502471),(240,495455339618344997),(241,1144040764491153513),(243,59380607877161),(244,139100905914530),(250,1139537711465832610),(252,37480722248663321169739820),(253,846777897163456660),(258,101167217877125),(261,135802303979653),(265,1010191112170163812991679184928),(267,30225949706237499448532996),(268,495453140394188877),(269,1787975236655292420),(270,4612240018362937671741),(271,563003285104599072),(272,69827377479733),(273,1013431976244936864),(274,117110136447109),(284,103915996954786),(285,1139514621721690274),(286,37782326469235226186317856),(290,1842001386330562566),(291,972894630654484501),(295,139103254085719),(296,12819202210),(297,140200551743650),(298,1148517422460141730),(309,68723637919792),(312,262471096758649569837196713990),(313,69827377741871),(314,121510330744965),(315,7315234848),(318,1044962122512515238),(328,37782732284082502364332057),(330,140204511576175),(331,1819524075560099884),(338,1823986987821080582),(339,8523355057914252664856),(340,32040076422541273759072332),(341,810740850853576720),(342,32040076413534074370113605),(345,68726859538473),(346,534854477731978009061391564837),(347,311994441502579288907440308268),(351,623991905946860888497117528197),(352,468430990323638319),(353,633901773675207329297907171490),(354,1837526928123871308),(355,125909182619796),(356,13758644356),(357,11275001941),(358,68723637919785),(359,13892862084),(360,563017031013433421),(361,4649056922773817229351),(362,4575260957424149569584),(363,563005482315620372),(364,77379554490088964776173728),(366,8389484597),(371,50583239294995),(372,1837528577726980174),(373,9445746394417000456352),(375,9335043388883439091857),(376,2576175538225186111841110199746604),(377,633893310382759229058416877628),(378,139103590523025),(379,59380607868999),(383,1062977070777933923),(384,38387453479846891496267846),(385,6308945939),(386,1842030525603495980),(387,77380661294714143345311906),(388,117110337872035),(391,69825901404205),(392,846779545021481100),(393,98531513050719486512644174),(396,116560312991796),(398,631424986976103888759909777562),(409,999903581216841870),(412,68726725288027),(416,1139534415615606868),(418,70126146709430938404036629),(423,68726389776452),(424,1040457422299537541),(425,1139538264443338957),(426,38388006882170751916015677),(427,12080611380),(428,990910679573102740),(429,9408979015306290307234),(430,29139474259987),(432,9261364524272049627284),(433,8117522258917231566932),(439,1040457421158785193),(442,5839167541),(443,138553901154409),(444,52232909922324),(445,1026944415937765396),(460,572010484829118496),(473,307041169856085833996399394848),(482,68726724976693),(486,125906699329705),(495,12147925016),(496,238713322386694149),(516,1819524076835520565),(518,3726688205987186515988),(525,140754468642997),(531,69827176489022),(535,7859141737249454276770),(544,30831187460381592374026244),(545,486445941138726917),(549,486445391383175204),(562,38387305919409498479910956),(565,981900731069595810),(578,68726255427661),(580,13429788191944442740780),(583,22541666254865),(584,68010121088617062100770900),(585,138554371571884),(594,13503584176538181550126),(600,139654017630382),(604,563003283896442905),(610,468430992874070095),(622,283755916938125332),(633,29140078297108),(650,1098979476296196244),(658,6494042131851214160008),(664,4612172457768235868181),(666,126459138875416),(670,981899629007347752),(673,382838957635182617),(683,554003234286264358),(686,1153061708313116862),(687,125355601207437),(693,544758907138607916221928480809),(694,1148555905367113890),(695,216055242866692),(696,218254266122244),(697,53329065615377),(698,1751958533056086060),(699,222652312633348),(700,224851335888900),(701,1112492474403037332),(702,4058752127208572772435),(703,59380608016401),(705,3318025),(707,3318031),(709,69827176136751),(710,468429891147505705),(711,3350805),(712,88255274419400942389723140),(715,135252682408099),(717,56631359103055),(718,4612176960270029504558),(719,7231862348606625349765),(721,3350821),(723,3252519),(724,10884011393588319059984),(725,31435797993665150559920133),(726,1769972931565568044),(727,1787960941393371154),(728,1783483730447679532),(729,549493036112060435),(730,1819512527466643500),(731,47834460618772),(732,69827176153135),(733,1751958535203831884),(735,53330475188249),(741,572016533283668015),(743,382843355748802585),(745,3318085),(749,3252551),(750,981897982156111924),(751,3318087),(753,1824016129241759820),(754,68726725271643),(755,1783483732595425356),(758,3318097),(759,68726725247029),(762,3318109),(765,572024230133956655),(766,3318111),(769,7674633752568625463432),(771,9003051565391419875492),(773,11275370536),(775,15301902436),(776,14228160596),(778,3285357),(779,1643868844672458756),(781,8412530502476195242009),(782,16912515196),(784,4021845121114304888878),(786,1081430),(788,1081368),(789,15033466976),(792,3984965149811403989012),(795,12080676916),(805,1031448024491663570),(809,17593863905287),(816,468430992672546863),(823,7268503610982702424105),(825,37480722248671019093557292),(827,1153061707239252143),(833,77078319285472674971369662),(835,557139516457641665558668968084),(836,563007134804615245),(838,468418345805676589),(839,468430991464464431),(841,463926291520200745),(851,67623992074276),(854,32040260732335680246677510),(861,2150185509078721687464053985058853),(864,262461424171356899304313880582),(865,604183654732200676539210301577),(872,2109620692289712716710386317246500),(878,22541666254855),(885,59380607868976),(891,98531291680769657035685929),(896,4649079464411789738028),(900,1148555360443424943),(904,57180980633648),(906,4160954385),(909,46732801212441),(910,846777897163497605),(911,69827377741886),(912,6308946005),(913,262470492037476330044412796974),(914,69825297276990),(915,8523332619641111781512),(917,127008962683044),(918,6308945971),(920,631424986976067842365201383472),(921,14905541226988136898592),(922,69827377725500),(926,9408979022453115945148),(927,60480052396080),(928,69827377872990),(930,4161011729),(932,69827377872958),(933,1819512527668027438),(934,1153045214564942032),(935,990910679573176468),(936,5132068673494926748087891515539488),(937,69826236973103),(939,9335178527112722497698),(940,32039854985043497118449708),(943,15301681176),(945,1071984270166769833),(946,139100570427540),(949,468430992873914404),(950,129757741392005),(952,382843355748802580),(953,69825901346878),(954,1153060609606820021),(956,3136216737647807332357),(959,118761551667348),(961,4026794001),(962,1044961022799683748),(964,9408979023553500029150),(967,1013429776952729733),(968,68725651243067),(969,563007134804443172),(972,8117526762517664243845),(974,1148531716178313370),(975,17114833121),(976,3837377660034230853670),(978,139100570427525),(979,69827377856604),(980,9408947493954839863391),(981,68723033899040),(982,8389607469),(983,53332622442513),(985,563017029805252677),(986,1098981675520925860),(987,1148555359436914863),(989,563000536660877337),(990,68725651185684),(992,4612172464368527114300),(993,68725651431484),(995,14161600599),(996,981900731069595780),(997,140202498285778),(998,55528894308390),(999,936845489248239752),(1001,382835108740366361),(1003,68727664844845),(1004,9408965512754617868478),(1005,9999482905),(1007,4612176960270029594628),(1008,68727664844892),(1009,9445746397716004733073),(1014,1148553160883421371),(1015,68727664451629),(1019,130299510718512),(1020,8560262142083107954821),(1021,486445941139071012),(1022,876585),(1023,495453140528291910),(1026,7674638264415596716168),(1028,8117414164280642797713),(1029,9445881521099733999806),(1030,495453140528439334),(1031,76473561092620852638531693),(1033,1112516666678870180),(1034,1459226208289464324),(1035,454892702778163205),(1036,468412297619251205),(1038,9445872500154570481824),(1039,68727664844860),(1040,3837386660635610390535),(1041,563007134804508708),(1043,1071953480082833553),(1044,127005942497455),(1047,121504558719036),(1048,75564874335436931207626914),(1051,1035944471051493460),(1052,69827377815646),(1053,309517049787042102961060036652),(1054,1842018978516606982),(1055,8449437547608159715461),(1056,1108016912322150575),(1057,1013430876934627488),(1058,572016533284118576),(1060,8117414159882596286597),(1061,4026736657),(1062,1071978770998018193),(1063,1134986279256465449),(1066,5839044627),(1067,9261364533069014925476),(1068,125356406022196),(1069,139653278580841),(1070,138553766936681),(1071,1031448024491663508),(1073,990909030104211589),(1074,563005482785480745),(1075,1747442840008957956),(1077,4612172464368527310884),(1078,53332488593440),(1079,563000534983155732),(1080,9445881522749001416894),(1081,131407545172016),(1082,752191854459879465),(1083,37480611392548597437677612),(1084,1837526928593731665),(1085,123315119569141137683497041),(1087,468430992672415785),(1090,4026867744),(1092,9408965508355497230498),(1094,495453140125351953),(1095,53332421550148),(1096,69825901346903),(1097,46731391868947),(1098,3837377674879047172133),(1100,77380661294717436913385520),(1101,53332018831392),(1103,69827176046639),(1110,262473513614020486333089488900),(1111,572025878931578965),(1113,563003285440167968),(1114,16912310332),(1115,69827377799228),(1116,1098981675319459988),(1118,3984965149810598518789),(1120,3099287203109908037636),(1122,58830852235300),(1123,8302034753247350358161),(1124,309521885969958425393552113710),(1126,4612154448320146350157),(1128,6510305367),(1130,382828510462550021),(1132,495453140528324615),(1133,3837386691975785865248),(1134,1837514832556367876),(1135,1459212464192790532),(1136,486445941273698372),(1137,468429892825489444),(1139,123315045764143296704790604),(1141,8523702366),(1142,8523595835),(1144,134702322122836),(1146,572024229395554336),(1148,69827377455136),(1149,1613989),(1150,468396903785209861),(1151,38085074460002242498510924),(1152,77078319285480921308577982),(1153,3837377657284981891077),(1155,563003286044188704),(1157,88859885123836129285840932),(1159,69822142816288),(1160,121510330073174),(1161,119860593524822),(1162,1148540515157377110),(1163,4649056922773817245740),(1164,9408947493957323702462),(1168,14942434715138039472204),(1169,563007134804607024),(1170,436871705521192977),(1171,9261364504478491115668),(1172,4949472500775113761823840770670740),(1173,3984965149814424215629),(1175,68722698330144),(1176,70126110225840185393381574),(1180,1026922432013565992),(1184,1026943871617933408),(1185,68727664902197),(1189,563007134804508732),(1190,563007134804508725),(1191,15302197353),(1192,486445940870610961),(1193,53332488167441),(1195,468429893161033796),(1196,69826236964912),(1199,69824827498575),(1202,1031425481885761669),(1203,125359358812256),(1204,59380540940324),(1205,68726255165481),(1207,120960776315013),(1208,1148545463832297679),(1209,1031443076219551892),(1210,1153061708313141438),(1211,8560248607088661266518),(1212,1062977070777933988),(1213,572010485164728345),(1215,15089900570890291265540),(1216,13503584176538181550119),(1220,1819524075560017952),(1221,53332622385169),(1223,69827377815614),(1224,81919455436868),(1227,125355600715800),(1228,98967321649204),(1230,1153061706366836926),(1232,60480119504937),(1234,1062977070777794597),(1235,6912925781),(1237,4161241129),(1239,140204511707358),(1241,9335065929974743187652),(1243,1071984270166843558),(1244,1031425481885646996),(1245,468400752277233669),(1246,32040297616812779986280454),(1247,1098981675319500948),(1248,125906229469332),(1250,5839167529),(1251,981901280825409620),(1252,1040435979876712614),(1253,5839167558),(1254,6778708053),(1255,32989308690452),(1256,88859885128367218314510342),(1257,127008962560169),(1259,563003285440069692),(1260,119860593524760),(1262,15436906601),(1263,53332622827552),(1264,8560068465856640852101),(1265,1468229559052197894),(1268,604179122219675351011686326332),(1270,563007134804705316),(1272,62870489056614781230874760),(1275,9335178535351274446865),(1277,572025879535558743),(1278,563003285574426644),(1279,1040457419346075733),(1281,70124929273875415987716167),(1286,9261364524271848161428),(1288,7674633757517434462344),(1290,9445746396616023736480),(1291,22542136057863),(1293,495453137709432877),(1294,69826371084375),(1295,3763487110841554223108),(1296,314468810017979606455237853228),(1298,307041169819174328701557522452),(1299,1022438075987951764),(1300,53332622811168),(1301,4685941421315644186672),(1303,1475820599486753849348),(1304,247606143699950350403966746630),(1305,32038674249289998237229062),(1308,495453140528029734),(1310,1067474069577007252),(1311,32040076413534074370113612),(1312,572024230133956687),(1313,32644834507263269157642261),(1314,55528894382125),(1315,1098981675319500964),(1317,1148544912465641617),(1318,8117526774614708363397),(1319,1153060608667295932),(1321,77379554490089513927573649),(1322,563003285440184340),(1323,490945691066671136),(1324,1035951070872674400),(1328,46732801155080),(1330,468429893160902701),(1333,126455112343576),(1336,74357424264358696855126184),(1337,123156577460320),(1339,572025878461669447),(1342,8560329672983143260247),(1344,68725584339012),(1345,5922721126019523290836145675747332),(1346,553977392339886100),(1347,3837206520499544596516),(1348,3837377684775725506565),(1354,8523726907),(1355,572025879468318782),(1356,6509764628),(1358,486444288650321940),(1359,1842030525804879918),(1360,8389492795),(1361,3837161484502867968005),(1363,53330475089945),(1365,126455917649972),(1366,15435898904),(1368,68726725238869),(1369,97927603561242183510564868),(1370,125906229469205),(1371,68726724984891),(1375,17614360255194815450199064448174727207),(1377,7181320242),(1378,29140078370836),(1379,4021858607171692167176),(1380,69825297104943)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15921bec4530dfd 0xe243f188ff0a8a 0x9e41a383830722 0x18fc02483310e4e) (w 0x304061837d08a6 0x1dc50f80310132 0xeec17e837b00fa 0x10a44e587210532)) (q (w 0x1541ee875f13ba 0xb2c0e9810f066a 0x74c4ff82ca83a7 0xde4170800286f7) (w 0x2aac55a85b70692 0xcd402a872106f6 0x74c20383750596 0x1cc1c18a3c8007))) (q (q (w 0x16dc1a38493019e 0xdbc20f8279050e 0x19442028501020e 0x1542228335155a) (w 0x74c1ba82cb021e 0x80c13c8990850f 0x89c0ea87070c0e 0x2b0c2268501020e)) (q (w 0xa1c00186b9116a 0x154165837503a6 0x1d32001c335021e 0x94a0e9c39f07a2) (w 0x2c00642878176 0x14ba1a3c0a10597 0x1b5a1a4c50f06e6 0x90c059436f821e)))) (q (q (q (w 0xa3c21143738762 0x1436c437588b6 0x7e4260437b821e 0xdfe1bc82a886fb) (w 0x29da1bdc37b0dcd 0xbe43a0438985fa 0x1434d438b85f6 0x65c21b43958d52)) (q (w 0x1e7c370439d8326 0xf4416c43a1800a 0xabc176893085b3 0xbb62278844855f) (w 0xe021d6c3ab12dd 0x192a1c0c0a1073e 0x191a1dfc33f0736 0x110404c40c5818a))) (q (q (w 0xef4109833512fe 0x1f403b87210782 0x1be419a870f012a 0xc37c80c70006) (w 0x28418e40778cc6 0xf642ad40a18a3e 0x136c49342138a3e 0xcd622488e0863b)) (q (w 0x87a0dbc1b7125d 0xf041de82c510f2 0xf0c13941cf839e 0x1cac43a843c843f) (w 0x1eb2139c45b080a 0xf943f043bd8a1a 0x4c1368267043a 0x26042528139032e))))) (q (q (q (q (w 0x178c2dd861f0b9a 0x70c23c86b90672 0x11541ab868905f6 0xff62dd886687cb) (w 0x14cc078850f043a 0x11e422a886b0fc2 0x100e04686ae843b 0x143c0cb86bb0829)) (q (w 0x2adc40f82670996 0x1a240e1808305f6 0x102e22a847903ce 0x65c19180c10e89) (w 0xf4c2d685f30446 0x1bdc2ee85d90bb6 0xc5420180d70efe 0x1acc1b682330456))) (q (q (w 0x8742058a3f06e2 0x20c17d854507ca 0x1ac40f386890386 0x11541ab84790d5e) (w 0xd0c18c40d78d72 0x285206bc45501ae 0xe1c35786b3019e 0xc5434487591076)) (q (w 0x58c0f385cb0706 0x14341de8aa11482 0x1ae406b86bf0aca 0xd5c23c852308aa) (w 0x31c45940d78386 0xbde17b8364843b 0x16d43ac85d31565 0xce443c437185b6)))) (q (q (q (w 0xdc40f343bd88f2 0xcd4205822b0466 0x126c24c847908aa 0x19440e189030d72) (w 0x20c1ab845501ae 0x9c206bc1c306ae 0x210453842719076 0xd5413b815c866b)) (q (w 0xfa451481db070e 0x23e410f88f50e3e 0x76e1e1850d018e 0x1afc01386bd0d72) (w 0xeac4b7863686af 0xc1b8c6af06da 0x194435883570d66 0xbec13886ae86af))) (q (q (w 0xa3401b8197063e 0x2a8426184c904f2 0x1cc016826d0132 0x2c435e86b9012a) (w 0x1ad442c84790186 0x6ac0bd817d0eda 0x11c4f081470c6a 0x49c0b486370202)) (q (w 0x194405886bd08be 0xeec1b586b08203 0x4ac44487630532 0xd5c336810108be) (w 0x18d401187ce8257 0x6ac0e38315028e 0x1ad423c84c30982 0x4ac24a831906a2)))))) (q (q (q (q (q (w 0x49c22f80b10d7a 0x272c357417b808e 0x274c1a882990d62 0xaac0a3417d8c6e) (w 0x130c08b81ab038e 0x1ad442c847902f6 0x49c095849502fa 0x40405886bd08be)) (q (w 0x40406b86968203 0x45e080899881af 0xa2c13988730839 0xc6427f81c308b6) (w 0x40434b8509022e 0x35e06b86b5080a 0xc62080c5190ad1 0x45e06b83431556))) (q (q (w 0x88a095ca331019 0xdb41d64147819e 0x5f608b837082f7 0x4dc27782110669) (w 0xeec35a855b0aba 0x21c19e830300de 0x73c2cd85690b1e 0x141c08b86b9089a)) (q (w 0x31c04a8073001e 0x35c35b80b10d7a 0x8f41f6406f8d66 0x1afc12d806e810f) (w 0x1ae4328863703b6 0x1acc05886bd0d62 0xb7c295406f82fa 0x51a058c38f07ce)))) (q (q (q (w 0xb843d940d787ae 0xf3c1e98912822f 0x51e47e88c0826f 0xdba00cc01907f9) (w 0x12c307417d800a 0x1bb403b86de83b7 0x9c6045800c847b 0xe02139c07f13f9)) (q (w 0x8b43c842ab87a2 0xc661d583f685f7 0xd62099c3830265 0xc7e1c185290cde) (w 0x1b7a1a8c3a70e9d 0x195a1abc66314c2 0x1b821b7c6550006 0x26921b8c6ef0006))) (q (q (w 0xc33c438184f2 0xc4e343ad8cea 0xdb41a843cf9226 0x1b9c00186d886a3) (w 0xf960b981f287a7 0x1b92201c24f0dc5 0x8a42a1417d82fa 0x243c3a587328817)) (q (w 0x7bc03a8a30881f 0x105e26789428827 0x3220cc0cf02fd 0x24844c444218f32) (w 0x18c4039831e8857 0xc1218fc0ef10d6 0x105c0f7442d8466 0x4ce099856a882f))))) (q (q (q (q (w 0x1bb221bc61b00dd 0xe7c005443b92d6 0xee44e34441875e 0x2243084467874a) (w 0x11c61518a4a88df 0x11e43e082b50f25 0x11541de81e6856b 0x97405f43bd88f2)) (q (w 0x13412a447380b2 0x11aa23ac4730156 0x1f22235c32b064a 0x11f43fd44878016) (w 0xebc1cf82ca8927 0xebe28982a8873f 0xe961d283b90595 0xae21dcc32b0595))) (q (q (w 0xa2c1df864b08d6 0x7341cf80b2894b 0x94036805900b6 0x12c06680290042) (w 0x9626d8a0c8043 0xfd20e6ca3f02c5 0xefc1b6864b08d6 0x134420687d287eb)) (q (w 0x1052206c07f09a6 0x1a720f0c47d03c2 0x1ba235c69b00aa 0x1a9c4a140e181c2) (w 0x12be23b84ab8462 0x84a259c4db10ad 0x28ac136421384b6 0x1c3c00286da896b)))) (q (q (q (w 0x7d60fa8026896f 0x43c33a889106f6 0x11bc4e044bd800a 0x4ae187812a89a3) (w 0x4b412684d10dae 0x203c4b444d1889a 0x213407380ff0682 0x8ec25886d7148e)) (q (w 0x1240688a110292 0x19d438a86390662 0x148c47880050db2 0x58414c820f021e) (w 0x151429184b709a2 0x20dc46c8a950776 0x100c08786d9089a 0x25a0a4c0050786))) (q (q (w 0x1cc36b88170296 0x34450882ef0eae 0x18e41d883310092 0x109c38a84cf0a16) (w 0x14096810f0cea 0x15f446c8a95078e 0xf0c201844d092e 0x113424b812a8297)) (q (w 0xd0616f89588257 0x288412f8261096a 0x10cc269811d0826 0x52c126812b000e) (w 0xf1c0a48a9500de 0x113425e88d90792 0x4b429184b7092e 0x43c33a81f50db2))))))) (q (q (q (q (q (q (w 0x3bc5194007800a 0x1124406896911b2 0x28cc51c8412823b 0x4ac15286c08257) (w 0x97c4ac412b91b2 0x47414b844d0256 0x47636d824d0496 0xb7c095825f0e7d)) (q (w 0x28741e48a210c42 0x934125844d052e 0x47636d811d1122 0x15c450e84830bcd) (w 0xd5c17e829d0742 0x24c1b383690522 0x1b5426a81d900f6 0x5cc06381ed03e6))) (q (q (w 0x66c11786db04ee 0x250c0b586a68257 0x526117827704de 0x4ac241895f0195) (w 0x20dc0cd873f143a 0x1b6c013826f0db2 0x1b4c0de822f03ca 0x2afa02fc05f07ba)) (q (w 0x1a6c0e189a10682 0x132c1b78433000e 0x11340b08427152a 0x17c01386d9106e) (w 0x1b8436986db03ca 0x32e1978490800f 0x1bc121815b06c5 0x274065412b8762)))) (q (q (q (w 0x474003414b87e2 0x9c36c8837143a 0x1b8402f836f0da6 0xec406883f90ac6) (w 0x1e0a5812b03ca 0x1b4c01388910db1 0x1c1dd83d70dc2 0x1dca003c12b03ca)) (q (w 0x9c36c8837023a 0x17e02f81e50caa 0x17c037815b06e5 0x1c4165804f0776) (w 0x1b8436980d10762 0x231c00383d107ae 0x1e06883b1000e 0x1ba02fc23f00dd))) (q (q (w 0x3fc03740718216 0x42e0fe806e81ff 0x1ba08ec20100dd 0x7fc037412b840a) (w 0x586101806e8297 0x1ba0b5c1fb00dd 0x224037419b8e3a 0x23e047806e8113)) (q (w 0x1ba0f6c4fd00dd 0x140403741f58a06 0x416082806e83f7 0x1ba0fec20f00dd) (w 0x41c03741df83be 0x436086806e820f 0x842088c11100dd 0x79408941ff83ca))))) (q (q (q (q (w 0x7de0fb806e8227 0x1ba100c24300dd 0x1d9403742038482 0x83e3da806e840b) (w 0x1ba108c7a500dd 0x82c03742398472 0x7600e806e8417 0x1ba11dc23b00dd)) (q (w 0x1b0c037423f907e 0x90e478806e8483 0x1ba13bc8b900dd 0x1dd40374291885e) (w 0xd06494806e854b 0x1ba1abc93900dd 0x259403743a18d0e 0xfc64dc806e878f))) (q (q (w 0x1ba213c9bf00dd 0x894037441b8836 0x10be526806e844b 0x1ba1efc3df00dd) (w 0xf34037425584aa 0x11262bd806e879b 0x702241c51500dd 0x18c03741c183ca)) (q (w 0xc26184806e80c7 0x5fa013c1e5004d 0x4a4037417f83ca 0x4c6098806e8253) (w 0x1ba0adc15b00dd 0xdcc037403f807e 0xc7618e806e86e7 0x1ba248c86300dd)))) (q (q (q (w 0x79420c446f88de 0x1be23a806e83cb 0x116c0e0840506e9 0xc4a0e0c607080a) (w 0x1f7a1bac401092e 0x1de40f944199032 0xed416540818102 0x17940e643a38746)) (q (w 0x73628684791482 0x179410a889f0e45 0x1d240ae8a410986 0xed628682d10e82) (w 0x14142b081010ab9 0x196c3af894a8203 0xc9619283b888eb 0x2ac441d88cd0eb1))) (q (q (w 0x202412a43b988f2 0x11403344b18472 0x10b6115842c897b 0x1be03784730471) (w 0x10da03bc10f00ed 0x13a408e447381c2 0x3a456344cf89b2 0x137e118891089a3)) (q (w 0x1bb2270c8f50eb1 0x13a61138231149e 0x1ef4118834513ad 0x6c43474345871a) (w 0xea61d4840289ef 0x121a062c0c50cc5 0x139448c433f867e 0x2c41aa448787b6)))))) (q (q (q (q (q (w 0x13961e1883886ab 0x91604a8a170489 0x126414d87ff06c9 0xc9c16543658782) (w 0x13f61e18890864f 0x1aa43d581ab0281 0x182c1b6896e8357 0x1c413b45018756)) (q (w 0x15a42ae45038472 0xe5603b83948a2b 0x25ec47683871191 0x2c410f86a50712) (w 0x1434280869f0786 0x1a7c1e1836b072a 0xf044ef40b18a02 0x87e280869f018e))) (q (q (w 0x3c04c80310af1 0x28a41c382c506d6 0xe54352830307d2 0x87c280869f018e) (w 0x4a40bb89f0858b 0x182c0a0828d0096 0x18cc29e80cd0356 0x1a7c08f80c7006e)) (q (w 0x2c435580050a02 0x10b43c94037806a 0xe54352894f039e 0x39c08886a1018e) (w 0x1aac33482550316 0x4a6280869f0162 0x142c29783830921 0x584113890109da)))) (q (q (q (w 0xeec00283950252 0x1404162825b0a0e 0x77c0fa80b10d56 0x50603881608253) (w 0x77c0fa812900be 0x43608681608253 0x25403981290c15 0x4a6280869f018e)) (q (w 0x245c0a782e9156d 0x1d40c785710af2 0x12e411881490f56 0x87c1ca86a50252) (w 0xdc0078095058a 0x1a7c05880c70132 0x1382007c64f0a02 0xe3c1c3816f11f2))) (q (q (w 0x250c063858b04de 0xde28682310e6a 0x28ca007c00f0d39 0x142c39840338066) (w 0x1eb424081bd04a6 0x93456440b182d2 0x5be039814a8253 0x5de44f818d0aad)) (q (w 0x636007844d08d5 0xd140c680e10d45 0x11ac00184450d3e 0x3c34d869d00ee) (w 0x6ae23182ae831b 0x2a843a98a410771 0x87e23c850d0f5a 0x3c0c6894f08d5))))) (q (q (q (q (w 0x6360028184801f 0x18e2146c3d514a5 0x15e446e42af800e 0xf842bb840e858b) (w 0x198c1188884870f 0x2ab4070875e8713 0x2a541268a20872b 0x125c4c7883905a2)) (q (w 0x1962168c50d0f5a 0x3c05983bd019e 0x2340b084270abe 0x1d4c113842d0706) (w 0x196c23c88b702c6 0x7d4168865d01c2 0x197c1ca80550caa 0xc020b1c1df0cca))) (q (q (w 0xc061c584a10792 0x58e0c681630cc5 0x1514110818d8cae 0x143c156438b8492) (w 0xef61e6800e855b 0xe2e1c5825b0cc9 0xf26370810f0ddd 0xf363ec89150ac1)) (q (w 0x109e25885690ced 0x3a231c4530dc9 0x13bc0a54107820e 0x11e436b446b89b6) (w 0x138612685b88923 0xebe55382df075d 0x4ea277c2df03f1 0x48607787a10242)))) (q (q (q (w 0x165c10681230471 0x90209dc1fd03be 0x154032865503ea 0x14d402c81230332) (w 0x4ac1e3804b04aa 0x83432b83df0c52 0x140612d850703be 0x7d432a80550cad)) (q (w 0x12c02280648a1f 0x9d405a451780b2 0x7dc2cf40b587b6 0x27640598293008a) (w 0x19a13ac04b04ea 0x29c4ce8161003e 0x2dc13a84270ad2 0x1408f80b500de))) (q (q (w 0x18a402a804b0caa 0x29ac287865707be 0x18b412d850103fa 0x3040ef83dd0192) (w 0x11402140b78c9a 0x18a2037c06f04eb 0xc32a429382f6 0x2dc32c86570526)) (q (w 0x145c0cf8514816f 0x8e40a0419f84b6 0x2d40cf814184aa 0x296402a86d503ea) (w 0x22433e81df0806 0x67e371862b0096 0x67c0fe813b0335 0x141c31e862b04b6)))))))) (q (q (q (q (q (q (q (w 0x4ec0cd800c833f 0x66e12d850703fa 0x2c220832b07f1 0xcac25681408657) (w 0xf5c405897509b6 0x7420a0c0890012 0xd0402e81a90086 0x1c400f811104aa)) (q (w 0xcae044800902c2 0x6a43ce827503a1 0x154c195823900ba 0x6aa02ec00909b6) (w 0x9dc1d583ef03f6 0xc3402880710166 0x158412a82390616 0x224004805d0e12))) (q (q (w 0x3041eb80a10282 0x18ec4d386388013 0xb402280518c82 0x7dc19282230512) (w 0x2c22080530166 0x66c0ef82090012 0x141c00680a10112 0x30c063819f07ae)) (q (w 0x2612d80c1016e 0x29c021842f00a1 0x11ac05f824111f6 0x68426d84ed063a) (w 0xcd453883c7135e 0x340448009041a 0x77c1eb825b0336 0x30c063819f0a0e)))) (q (q (q (w 0xaca004c0c1016e 0x5ec32a400b8e02 0x140a016c6570006 0x26bc0c5816709b6) (w 0x1bac24a82b70fda 0x151423c82b31542 0x141c058800f0386 0x1440bd86d680a3)) (q (w 0x38421480030ffa 0x56c031800f0176 0x12c2029c25b07ae 0x1e3c01080250f6e) (w 0x8f432383ab023e 0x14a010c0bb07ae 0x56c010800f08b2 0x863cf825b00c6))) (q (q (w 0x30c010806f0c75 0x2ec006815b005a 0x8600480c107ae 0x15436a80b500a1) (w 0x100c4a080890df2 0x1bc4371862b0096 0x31c31e867d0dea 0x18c07084290186)) (q (w 0xb6004802104b6 0x1405a80510cc5 0x15431686550096 0xf7c32c89970192) (w 0x196c32f86570c52 0x96c031802d0c9a 0x8400480e10852 0x18ec00186388013))))) (q (q (q (q (w 0xd7c47d84ce8043 0x139c26c83ab011a 0x12c00f8602805b 0x30c30886390196) (w 0x2406081630006 0x8c0ce802080a3 0x195c31280c3003e 0x8e441780c100a2)) (q (w 0x133c241823d044e 0xaac26c82050892 0xb41b884e709c6 0xc237401f8012) (w 0xb400f80890c4a 0x7402180aa803f 0x89c40f401d8096 0x8fc36b801d803a))) (q (q (w 0x8f4286846f0c22 0x72003c1df000e 0x844372823d0a1a 0x18940ef8089047e) (w 0xdc401080070006 0x240c680c30182 0x95c09d83a0800f 0x23418482910296)) (q (w 0x77c00383ab03ea 0x31c31e4007803e 0x32432c401d8c5a 0x259c02a401f8186) (w 0x6641208064805b 0x7d4148822500b2 0x944106802d0daa 0x22411f812b0096)))) (q (q (q (w 0x10e33e81df0c56 0x89c01589e90da9 0x8fc10584cf005a 0x13640ef862b0112) (w 0x100c37c804309ce 0x63406386fb0dc6 0x304003801f003a 0x240c640078012)) (q (w 0x9dc011800c803b 0x8040f6815b06e6 0x81c05f401f8182 0x19c02282ce8047) (w 0x16c1468023014a 0xb22011c33107aa 0x56c05680bd097a 0xe7c16583f9009e))) (q (q (w 0x30419881d30046 0x7c00385650176 0x2341a840238012 0xae1e880210596) (w 0xac1fb836d0041 0x38431f4021873e 0x304010402b8c82 0x8c004801f0aca)) (q (w 0x1e9a010c01d0186 0xbcc1c18261152e 0xb6060831507f2 0x79c24b84790055) (w 0x841ea802d1342 0x8c324864708b2 0x3c004801f0aca 0x74061800703fa)))))) (q (q (q (q (q (w 0x8620186f8803f 0x1bcc07086f108f2 0x28841544023892e 0x68c12682610692) (w 0x1be424087490e82 0x2a540c382df0806 0x29cc0e186f50046 0x31c00f80090df6)) (q (w 0x1c0fe800f003a 0x9840e6871e8047 0x8445b821f0d12 0x256437980e10de2) (w 0x29cc0e180230992 0x1bec37a81fd001e 0x31c003801f0012 0xedc2334007803a))) (q (q (w 0x7603b84b68013 0x84a00fc08d08dd 0x111c26240218a0e 0xae13980768047) (w 0x21fa016c36d05d5 0x2ec1fa4043889e 0x14e23482b680a3 0x13da02ec4f90381)) (q (w 0x3342104063889e 0x19e05d84a480cb 0x105a037c19102ed 0xf6405040718462) (w 0x296286858a8143 0x27b2053c29b0601 0x111c1ba40ab88a6 0x2c620081dc815b)))) (q (q (q (w 0x3a05ac31f0265 0x3fc00740b78396 0x2fe22e800e817b 0x3a065c461001d) (w 0x72400740ff88be 0x126024800e8267 0x3a082c105001d 0x48c007413b83fa)) (q (w 0x496092800e8247 0x3a093c127001d 0x42400741038206 0x11e023800e8213) (w 0x452007c145001d 0x4b40894115825a 0x4b609681fe8227 0x50611a84d102b9))) (q (q (w 0x108c20e81830225 0x1424093843e8227 0x56e27f8424828b 0x21a0b1ca17070d) (w 0x21e1f682f90692 0x2c40df8571029d 0x25c00881f0829f 0x424006401180f6)) (q (w 0x116411e81778e56 0x29820c1c85d06ee 0x7d40b0402f805e 0x9742548100830f) (w 0x39417385768203 0x63602c833281cb 0x426084828f057d 0x19520adca2702b5))))) (q (q (q (q (w 0xdea0c8c663000a 0x49c05c4199804e 0x5e00b80fa8173 0x3ee1cd83a713b1) (w 0xb1205ac4790169 0x25a0cdc4571206 0x259c4a540318062 0x115c05a419d8de2)) (q (w 0x67e12786f8816b 0x1e820d0c10707e1 0x20e0d88083032a 0x273a0cac3a300c9) (w 0xbf41b341ab845a 0x245c13541b186d2 0x70625584810372 0x3e1068155001d))) (q (q (w 0xb2a0aac03b1545 0xc620e4c2d907aa 0x2dc0c441cb86da 0x107a0c4c103009a) (w 0x40e27c848d0206 0x4ec10180bd041d 0x5b434641cd83da 0x74e1418a8083a3)) (q (w 0xef400781230471 0x7761bd870a801f 0x7de2b185190549 0x71c44641fd847a) (w 0x5cc208821683ff 0x2040f987710722 0x1fc11887bb00e2 0x806063871a82e7)))) (q (q (q (w 0x80e02a86e30cae 0x1bcc1bd83450e15 0x80c22289dd089a 0x1be40b986588407) (w 0x1e7c11e42058806 0x5ce001865702e6 0x12340c442038406 0x81e147859e8313)) (q (w 0x15fc1f582e907d9 0xa52064c0c90642 0x104c16588d907b6 0x245c06681d70142) (w 0x36412481bd031e 0x1b6436d85450b7e 0x3520dec6390a0e 0x6241ed805b0e12))) (q (q (w 0x6f405082270596 0x27dc31c82f5019a 0x146405d86d709f2 0x26206ac25b0a0e) (w 0x1ab403a8189945e 0x16ac05881bf1096 0x26a0dec0c70802 0x15dc064804100ea)) (q (w 0x6f43a58a9f0b06 0x236c2d580b1037e 0x1b6406a80c70802 0x2362020c6d30db6) (w 0x75c11884130976 0x63c0a489171542 0x11e425c80c70f56 0x63c0a489171542))))))) (q (q (q (q (q (q (w 0x1b7c25c80c70f56 0x151436a86550082 0x80c36986d90db6 0x33c19283f88083) (w 0x158c1d883d7013a 0x7bc1608916813b 0x16c1e740c98356 0x344036806b009e)) (q (w 0x26bc0d3809e80b7 0x2dc099856d02ce 0x12406880a100b6 0x2ec42586390662) (w 0x96c1eb85070462 0x80c32a809d0dbe 0x32c08440418082 0x1b64226804080b7))) (q (q (w 0x239c0a740418406 0x121404a807d107a 0x19ca035c0070162 0x212c24c8175070a) (w 0x1f60ff857f12a6 0x5ba04ec27b12ad 0x83409180950476 0x141c0f681cd050e)) (q (w 0x5aa04fc13b03be 0xc1c1138073017a 0x241c1dd8087012a 0x27c11e8569071a) (w 0x77c09d80070cae 0x15437186790082 0x32c083800e810f 0x16d2007c13b03be)))) (q (q (q (w 0x1ac2bb849903c2 0x1c0df80b10802 0xd3c13f84791542 0x1c00786e51126) (w 0x8f402a86e90a0e 0x15432b83ad03ee 0x10402a80870dce 0xe343e18a5480d7)) (q (w 0x2ec283800e810f 0x3e035804113ba 0x48c006812b04a9 0x77c09d825b041a) (w 0x3c33a80410a0e 0x1061968326801f 0x1ae37989a70dc5 0x20c204fc38f10d9))) (q (q (w 0x40412984f503d2 0xe9416587cb07b2 0x8f428c810306a6 0x2ec202834512e2) (w 0x346102800f01fe 0x35632b80550ebe 0x1fc02a8a990dc5 0x4fc03b84628203)) (q (w 0x354068810112ce 0x1fc0af40d182e6 0x406023800c81ab 0x33402680b700d9) (w 0x4ec0938152809b 0x344036c00f03be 0x40e4b882ca816f 0x2dc3698027001d))))) (q (q (q (q (w 0x6ac23c80168213 0x168c1828aa10372 0x3640e781490366 0x195400bc231018e) (w 0x1b6c3698109047a 0x1242095c0b70daa 0x1cc014807100d2 0xe7c006804b02fe)) (q (w 0xcc40248471009a 0x212c31c80d301fe 0x1b7c007812b0462 0x1b405b86550212) (w 0x16409981a8801f 0xa6254812504ba 0x43c37182010309 0x1b9c330891680b3))) (q (q (w 0x144422c89c5059a 0x14bc074846d0996 0x8f41c6823102ca 0x1ac02c800f0a8a) (w 0x7c41c0834c80b3 0x26ac23b84e880db 0x21c424a82490986 0x2de2b181c30f12)) (q (w 0x8f411880c90599 0x195c03f8ac50f3e 0xf4c22886e90a8a 0x16600780590006) (w 0xd4a069c2f50595 0x1b92074c40508b6 0x11c43e683a50eae 0x2a9c48b818b0326)))) (q (q (q (w 0x14640e1840b158a 0x1ba402c80bb0a8a 0x1fc37189250c76 0x42600789c50cae) (w 0x1b9426a845b00d9 0x35416b8a5508ee 0x1fc084823d071a 0x271402c86e30cae)) (q (w 0x10e44d7406d801e 0x39c03484b31392 0x11dc124827903aa 0x1b943b881ef03e6) (w 0x10ec118807104d6 0x1fc1eb80b7047a 0x1b40e18657025a 0x14140078459138a))) (q (q (w 0x1854244405980b2 0x2de375832280db 0x19cc2448617111d 0x1cfc261831702ea) (w 0xd3425f841881ab 0xcdc22c838d02be 0x582084c31714aa 0x432044c0891092)) (q (w 0x221202fc1fb00be 0x114103410d800e 0x125417a83cc808b 0x1f406a85190c76) (w 0x1b9c20381c3047a 0x3c22c89c50dc6 0x62c02f825480fb 0x8cc084891700e6)))))) (q (q (q (q (q (w 0x2ec2a2807d043a 0x85444d81df0a0e 0x235421b8249110a 0x1b8c0e1826d0cae) (w 0x3c4e286e9000e 0x1f4239865680fb 0x3c4e286e300b2 0x3f407285a080fb)) (q (w 0x4e409a85290072 0x65c0c982b30986 0x8540e18233122e 0x9b432b88d503fa) (w 0x1ba422c8545110a 0x3c4e280070386 0xfea02cc07d00b2 0x24440e8325026e))) (q (q (w 0xc6c244407d8ac6 0x65c0df80630986 0x1b7c30c89170332 0x1eac122822f0452) (w 0x70c55380c701b2 0x151432a84590db6 0x164369800f0daa 0x170c03684c280c7)) (q (w 0x21dc11b8197037e 0x34c36b406d842a 0x5c412a89690e12 0x284036816902ea) (w 0x92405d8429019a 0x1b6c4fb8639154e 0x36411387510636 0x1b7c28c80630486)))) (q (q (q (w 0x70c32a80c708b2 0x1b602c86d5001e 0x11c400f800906c5 0x89c31c806d0db2) (w 0x1b540e180d913ee 0x90c00784590caa 0x16436f851900c6 0xacc54140098a0e)) (q (w 0x10b44dd81970326 0x73c04a82330b46 0x70c55380c701b2 0x1954004806d88b2) (w 0x1b6c36986d500c6 0x1b7c3cf8059001e 0x16432a400980b2 0x17644f1836880c7))) (q (q (w 0x7640cb856f1342 0x3240f7891709aa 0x11642a281ab0dba 0x28616681790462) (w 0x28403980450019 0x702022c0e701da 0x1b5c31c8045150e 0x1eac4b582cd0186)) (q (w 0x2422c86db0a8a 0x164031800f0da6 0x17a022c00f0386 0x95415986d7003e) (w 0x8ac48b818b032e 0x1c442826d0466 0x1b6c05d85450386 0x1640ef800f0012))))) (q (q (q (q (w 0x8cc0864009808a 0x1c136400f82f2 0x2340c3401f859a 0x1660398070808b) (w 0x11e423a827906b2 0x2212031c65b0462 0x1542050c231018e 0x107a069c54b150a)) (q (w 0xcbc16540d5817e 0x4cc29240e58652 0x3f624f82f081db 0x42611682350b61) (w 0x59a023c04700b5 0x2ec0f4405b8176 0x43e05d82c2821b 0x942092c0bb0521))) (q (q (w 0x2ec12a412b8176 0x53e05d835a825b 0x16a05dc0bb05dd 0x16e076810d0622) (w 0x652076c4db06c1 0x13fc06a415388e2 0xc9406b40d5880a 0x49c05f843c81af)) (q (w 0x5ec00640bf880a 0x9a40dd829682bf 0x5961db80ba82c3 0x43a0b3c4a7136d) (w 0x1bea086c133021a 0x21aa015c6e10056 0xf8c44c410f8a62 0x294360416f8776)))) (q (q (q (w 0x5b60b68a1a82e3 0xbea0b9c509017d 0x1c920bac1ab048e 0xd34130826505aa) (w 0x5ee03f85cf0696 0x7ca0c2c9170599 0x10ca0cac543115a 0x832019c4310066)) (q (w 0x12ec01941a78246 0x134c064826b0366 0x1c5a0d4c1ef0902 0x9c40f241bd800a) (w 0x76c02480e5009a 0x241d58005023e 0xa5c17280e281cb 0x88439a814102ba))) (q (q (w 0x35432d40e38462 0x7cc23b847901ce 0x29f206ac23100e2 0x7060ee8141824e) (w 0x73623489fb0de9 0x1bb20e7c229139d 0xf9420b41d5855e 0xe7413341d7846a)) (q (w 0x2dc26441db835a 0x24ac26040b783f2 0xc8425a41e188f6 0x1b920e3c1c70f5e) (w 0x12540ee817382e6 0x7a6289887883cb 0x7e4215887b0981 0x13020f8ca95060a))))))))) (q (q (q (q (q (q (q (q (w 0x7940f8831b14ae 0x594086882683cb 0x1bb431d84fb076e 0x12540ee81270da6) (w 0x152c0f483ea821b 0x2a5410c83050856 0x1cc03f81e5021a 0x31c2b381c7012a)) (q (w 0x1b8a086c54507ba 0x7a636981e582be 0x984131889503e5 0xc8c1bf85130a9e) (w 0x5ec206809d0bc6 0x254061817303d2 0x5ce0ee8495093a 0x1420bdc1d50da9))) (q (q (w 0x5ec37286e30752 0xbe41be41d58dda 0x7541bc83cb0576 0x7940bd41d58776) (w 0x1c44132806082f7 0x2741bc85e3072e 0x34c0ea817b081a 0x5cc04a80c10186)) (q (w 0x16d42fb85ff0c1a 0x18608681cf060a 0x18403f810d03d1 0x18ec01480ba80c3) (w 0x1b8a014c9f7076e 0x3441e4409d829e 0x1bb454c81e90686 0x1b8a068c0610177)))) (q (q (q (w 0x146427d814f0052 0xa603986ef0012 0x18437386ed01a2 0x1c441d785b880c3) (w 0x127c094824d098e 0x2ea068c1b30ea6 0x34437386ed0052 0x118a014c6e900c2)) (q (w 0xa410086d302ee 0x19c23140618dce 0xec4222836d0202 0xeec1a3818c80cf) (w 0x69406180d30c76 0x1e415184950e36 0x1014074827d017e 0x1424093807f0a8a))) (q (q (w 0x111403386d308c6 0xa403086e30dce 0x3a408140618dda 0x47c22986e5080a) (w 0x1843778009088a 0xa601486e70dda 0x704030c15f033d 0x19e0ee80ff047a)) (q (w 0x1e64b884a7090d 0x156c14c83bb06d5 0xa145138025028a 0x47c03c83a30596) (w 0x141407f823d04b6 0xf742b48a9900e6 0x2ee08f80d6804b 0x1c5c01280bf833e))))) (q (q (q (q (w 0x6640ee823d00ce 0x30c15740258052 0x12c045805a8053 0x172025c0cd001a) (w 0x7cc13c86e501ce 0x1b4c03f877102a2 0x6ec31d80490096 0x94013822f02d2)) (q (w 0x124c522405b83ba 0x60c0bb870301ea 0x940ee805b047a 0xe422c813c804b) (w 0x31c54c8075070e 0x135426e87248073 0xaec15e83cb144a 0x17f42d38121016e))) (q (q (w 0x3442da85b10bda 0x123c37484590386 0xe202dcac5039e 0x1fc02d40398dd2) (w 0xe4371815f0da6 0xe60ee8027004a 0x137c01e80650c75 0x24442809b044e)) (q (w 0x18ea01ec0c70dde 0x137c0f58065038a 0x31c442803d044e 0x27422c86ef0012) (w 0xe401386ef0012 0x58a013c1dd004a 0xe61e180c70606 0x8f4387802500c2)))) (q (q (q (w 0xba201ec0270dda 0x254c4a882450782 0x191c062884f1316 0x9422c80270dda) (w 0x2214113815280b7 0x31c01e871700b6 0x940ee8027047a 0x8f401e8717017e)) (q (w 0x1ba2012c0270dda 0x1d2c0b04027803a 0x5940ac804a807b 0x1cc00281c70c76) (w 0x113408080c71532 0x16e10086d28097 0xf0c1cc81190765 0x12c063805b00ee))) (q (q (w 0x2012025c027004a 0x3340b280410266 0x2a640398049023e 0x146427d89f70c76) (w 0x16e22680050dde 0x16c02ec0090791 0x7c2025c0250096 0x8bc18d8317015a)) (q (w 0x70c24b88850e7e 0xe420785df08a2 0x9401380c7121e 0x1fdc0ab405b8096) (w 0x8bc1148917032e 0x70c442826d044e 0x9c02e84fb076e 0x16c22880c707ba)))))) (q (q (q (q (q (w 0x36a025c0250096 0xbe03f8031005e 0x114408d855709c1 0x128414f405b892e) (w 0x134c030c03313a2 0x16d42ef80010022 0x1ba40e785ad0b4a 0xc406f84348023)) (q (w 0x134c0ec85770063 0x15d42cc80110b22 0x460e786e90b6a 0x3cc0188a2f012d) (w 0x7bc0f984d303b2 0x44279822f0186 0x16d42ef80608023 0x1052018c5ad0b4a))) (q (q (w 0x7ac2e9876b102a 0x1812030c4010e96 0xbf418983cb0bb6 0x154426585130862) (w 0x196251824d0a9a 0x100401781510061 0x1b4a008c40b0022 0x15da018c40302be)) (q (w 0x25403d80750ca6 0x141578029007a 0xc620180270062 0x19413680050051) (w 0x100c018806f049a 0x1fc03280108063 0x9c20180310006 0x9422680250096)))) (q (q (q (w 0x1cfc16f80b68023 0x11440e1849705da 0xbc1ae85768063 0xbe07784011512) (w 0x16d42f6848f0061 0x16c0138ac5039e 0x217c0148162807b 0x5f401e807300ea)) (q (w 0xa620180270762 0x112c17181c30335 0x3bc349882106ba 0xc2014c4510052) (w 0x123c2da85ed005e 0xa403f840b158a 0x44228805b004e 0xd42008c0250096))) (q (q (w 0xc941f981370152 0x1cf4048856300fa 0x13ec1d4836d0dde 0x4402e8403000a) (w 0x13f437640118096 0x722013c0250022 0xa61b681cb005a 0x1514016c0cf0aca)) (q (w 0x4401386df0df2 0x9c1a1823c804f 0x32c17f40278022 0x2a9c38184770cc2) (w 0x126c0d981bf0986 0xc6023800c805f 0x212c0c4403d8e06 0x1dc01e80b100c2))))) (q (q (q (q (w 0x1ec039870f018e 0x10a41bb802f00ea 0x1c5c0048a99018e 0x9400880270dda) (w 0xf605d86f8805f 0x9c38b8009005e 0x1d2c442402f8022 0x7ac09a40478e1e)) (q (w 0x11c08d81ad01b2 0xf8404a80750aee 0x10a41bb80c7142e 0xf40088025005e) (w 0x4401387170012 0x9616e80368023 0x5a013c0090dc1 0x47c165401785ba))) (q (q (w 0x32c4bc402f80f2 0xdc23c86e4806f 0x6e41e280e708ee 0x63c0128917004e) (w 0x12e416e80d90292 0x4411880c7027e 0xb2a00bc011002e 0x210c076833f0556)) (q (w 0x33c1d5836d06a2 0xad413c8a42807b 0x1c1423c807306b2 0x1cc1b683ab10be) (w 0x1fc0408194808f 0x11fc2fa81af0726 0x22dc0ae84090fde 0x8c428680a50e6a)))) (q (q (q (w 0x394382404b85ba 0x11e407380370c7e 0x1cc03881f308ee 0x9c118884b007a) (w 0x13c0bf405b8006 0x1341d18271019a 0x1242388041005e 0x3fc004825b0042)) (q (w 0x1bcc37d85690c7a 0x212c291804b00b6 0xb7416840218462 0x2ec023402f889a) (w 0x1c40e781a88083 0x11e22682dd0462 0x11e440f82ad0bdd 0xc4378819d0046))) (q (q (w 0x9c02380730082 0x8422689a7005e 0x8611882dd0a46 0x9c017c0730079) (w 0x4400b80208083 0x1fc01786d28043 0x8400b86e30042 0x10440528194808f)) (q (w 0x1ba4038877103e6 0x12e118808103ae 0x1514291802d0da5 0x4402380210096) (w 0xb601080170dc6 0x1bba023c0bb0ddd 0x1b8c023804b8012 0x5e00b8021005a))))))) (q (q (q (q (q (q (w 0x70c13780c10051 0x151429182310aca 0x68a010c011002e 0x29441d84590386) (w 0x1ef40eb86e9039e 0x84369823100fe 0x1b8a010c011002e 0x11dc0ad4025804a)) (q (w 0x6e41e2838301ce 0x94008402985f6 0x8c40b840218042 0x9628687ef0dba) (w 0x1fe4089402d805e 0xbe395840508b6 0x38a016c2dd0059 0x116411888850126))) (q (q (w 0x1b6c1ee8025008f 0x5c010802d0006 0x734023402d8022 0x73401c81cd004a) (w 0x5c0088021005a 0x8403f80408043 0x1bbc3958008804b 0x134c07384330dce)) (q (w 0x7cc0c281970326 0x1ba411889ab03de 0x6ac16b86e503ae 0x84008802508b2) (w 0xb8410d4025802e 0x424087807b005b 0x20c23c82d71046 0xe622c886501de)))) (q (q (q (w 0x4401280a10dc5 0x57c0134025802e 0x10601080250006 0x15e439681b105d1) (w 0x7bc0aa84d503b2 0x116436e841710de 0xaa023c1c30462 0x64c0c2402b8012)) (q (w 0x1cc04980290272 0x284378828b008e 0x8c40e188851356 0xd0c01c817908b2) (w 0x9401080410056 0x4416e8011002e 0x57200bc6570023 0x5dc32d84790462))) (q (q (w 0x5c001819106de 0x5dc1b740218022 0x59c07d80630022 0x3fc09380210cca) (w 0xc0c8836f06da 0xad2010c0170022 0x96118847900b2 0xefc19281010571)) (q (w 0xdb4012865b0516 0x44001819106de 0x440108aad002e 0x32c012865a8057) (w 0xdb40108aad0056 0x44001819106de 0x860088659002e 0x1a0c00c83bb05ed))))) (q (q (q (q (w 0x253428584cd071e 0x199406a89430bde 0xf7432f838b0282 0x1d7c1a180ff0a46) (w 0x196c00b84790672 0x66010801102ee 0x6400481410cc9 0x5c010801101fe)) (q (w 0xf9c24a87a88033 0xe3c18d81e1022e 0x105419c80f707fa 0x197c2008479069e) (w 0x9628380110716 0x148c03480730061 0x9432d828b0196 0x2ab41b284e50cca))) (q (q (w 0x19744d386550042 0x6600880170032 0x64010c0770321 0xba00cc011002e) (w 0xefc19284ff0516 0x641b680b50cb6 0x19641b786570042 0x197c16840258022)) (q (w 0x6432b802108b2 0xae00880250cba 0xf5c02181b500a1 0x5d40bc865f122e) (w 0xdb405a865b0516 0xac33280250cba 0xe240608231059a 0xdbc00280190042)))) (q (q (q (w 0x9600886570cb2 0x42454e88bd0059 0x11e441180830156 0x44010865f10ca) (w 0x6422c8017138a 0x13fc257841c8057 0x196c22d84050516 0x271432a82a70056)) (q (w 0x4400b80210032 0x245c14e81da8057 0x1cc4dd8029010a 0x15a41c480c902de) (w 0x197c0e182cd0462 0xe2c0bc852307ba 0xa2c01284e50cca 0xac32e81430cb6))) (q (q (w 0x271432a802108b2 0x460088019002e 0xf742a285670835 0xfc30e40178022) (w 0x187200cc01103be 0x89c02280110222 0x77c00c813b110a 0x660088663018e)) (q (w 0xd44b987c70561 0xc9404a809900e6 0x1c14583bf06da 0x198c00c86f90dda) (w 0xdb44d940198022 0x12545018430804b 0x18ec1438049079a 0x113400b86ef0afe)))))) (q (q (q (q (q (w 0xffc01286e3000a 0x123424584eb09e2 0x204c4bb878508ee 0x101c14580cb006e) (w 0x4400c8005020e 0x61c088800c802f 0x89c00881df011a 0x195c00b80c7110a)) (q (w 0x217a00bc019000a 0x1b8c1d48011011a 0x5e00c8005002e 0x44379808d0079) (w 0x9600881468033 0x4409d81310341 0x4404682c68053 0xb60c5812c8057))) (q (q (w 0x221404f822b0eb2 0x23402f8007001e 0x197c00b81df0052 0xd9433288d10022) (w 0x38432e839509ca 0x195c32c8011002e 0x2340d040298056 0x1192017c0110276)) (q (w 0x263c41c800f013e 0xac37186e7000e 0x4437480e1002e 0x8ac01689168057) (w 0x3c3778885003e 0x5c01580070386 0x77c02f86e9005e 0x1b2015c011011a)))) (q (q (q (w 0xbc01580170ffa 0x62014c0110052 0xb4c09a401985a2 0x89c115818701ce) (w 0x640e18885003e 0x1c0db80290ffa 0xac01781df01c2 0x1164008808d002e)) (q (w 0xec04d4017805e 0x7e008810a8033 0x52a014c0110239 0x440b5402b8022) (w 0xbe008808e805b 0x7b2018c01101f1 0x440fa40358022 0xe600881de806f))) (q (q (w 0x84201dc011041d 0x442d7403d8022 0x1060088242807f 0x10da021c01110ed) (w 0x4409240458022 0x1260088356808f 0x412026c01101c1 0x44003404f8022)) (q (w 0x146008813a800f 0xef202cc0110179 0x440d0405b8022 0x186008818680bf) (w 0x1b2031c0110111 0x241b840118022 0x1cc04a865480cb 0x5c003805100be))))) (q (q (q (q (w 0x1dc04a865680cf 0x1c028805f00e6 0x21c035406980ce 0x1cc02d8227009a) (w 0x19c034805100be 0x18ec051874080bf 0x15943c184970e6a 0x2400183d300ca)) (q (w 0x16c113804d002e 0x1a42918067000e 0x5b4277405b80be 0x243c54a873f05da) (w 0x70c0038407110a 0x17e24b805b089e 0x11fc2ce88d503a5 0xa5c1da81a30ba6))) (q (q (w 0x17c007822b049a 0x113c137826d092e 0x1b4c37486e70096 0x13400b84070cae) (w 0x19602d81c3000e 0x16c22782d100bd 0x5c36d86d9004e 0x1944e28065009a)) (q (w 0x13c014401780b6 0x1894017c037005e 0x1b8c32b804500a2 0x13600b80390da6) (w 0xf6028803d0019 0x11401e88af0479 0xd0c37286e30cae 0x77201ec017009a)))) (q (q (q (w 0x14331404d8172 0x31c03b83b2809f 0x5c0be870280b7 0x144448804c80bf) (w 0xe640d7805a809b 0x1c02783c311d6 0x18c006404f807a 0x1344428227019a)) (q (w 0x3741f486390706 0x10401c804f000e 0x13601e83c300ee 0x290445b833906a9) (w 0x11e428683c308a6 0x11c41486fc809f 0xf0c02480391122 0x13401e804f002e))) (q (q (w 0x19600b865a80b7 0x1bfc0084067809e 0x16c033804f002e 0x241a02dc04d007a) (w 0x5c1e186d7000e 0xf4026805b009e 0x1340cf803c809b 0x144017862a809f)) (q (w 0x1b4202dc04d0072 0x3c448184d70676 0x25201fc577007e 0x29c01f833d0b66) (w 0x196450b84590802 0x1f5c48785b10b6a 0x23e437a86f10a1a 0x5c01e804d000e)))))))) (q (q (q (q (q (q (w 0x21540d882a0807f 0x62033ca17067a 0x285c4de4019804a 0x2a8400380e7026a) (w 0x1840e1803f001e 0x9c4113803900b6 0x196422988b70bf6 0x13c23c850d0dea)) (q (w 0x9600b804d0de2 0x1bc401289cd0da9 0x9600b803d009a 0x3601c802f0019) (w 0x15c2017c0170092 0x26f42f080670032 0x6650b83050b62 0x18c03081810229))) (q (q (w 0x5c13880370166 0x36028800c807b 0xca01fc2710055 0x10040df830f152a) (w 0x1f6c0154033892e 0x27241248269044e 0x114c01986e7024e 0x1b9432b86ed006a)) (q (w 0x14400380390dd2 0xdc01f402b802e 0x8ac11983b90da6 0x574520849f044e) (w 0xe43748453076a 0xac23c850d00a2 0x10a015c0170dca 0x243c13786e9061e)))) (q (q (q (w 0x70c372826d0496 0xd600b80070056 0x92c48786e90085 0x70c003826f04da) (w 0xb6c2d4403f8056 0x7440e2890b0dd6 0xfc075847d0b1a 0xf74137890f006a)) (q (w 0x70c0038657004a 0x5c372802b08aa 0x33c01e86d2806b 0x1e9c113838301fa) (w 0x1ba401283b504de 0x1c3eb84550072 0x1b9423c8aa10a1a 0x5c01a802b0386))) (q (q (w 0x15d42cc80308057 0x2a54310812e8063 0x6fc01980230232 0x125c02f8453003a) (w 0x4aa019c02b000e 0x9a4113801f00b2 0x49c4e480070492 0x94001804100a2)) (q (w 0xac01981dd0072 0x175446f858c803f 0xc0c2b885790b62 0xc0f384c30a92) (w 0x854487801d004a 0x8450b8903110a 0x114c00381c304da 0xce00f802b00be))))) (q (q (q (q (w 0xa5c51083030aed 0x285c019847d08f6 0x9b410a80211206 0x1c48781c3110a) (w 0xac02f8453003a 0xbc36b401d803e 0x5c01580250006 0xec01b8654803f)) (q (w 0x400a80568043 0x132419182810026 0x17dc2c3871f04be 0x10b42da814d0baa) (w 0xf7441188c511c6 0x8cc11580250006 0x7423c850d0bf6 0xc2000c4530056))) (q (q (w 0x1cc36d809b0886 0xec0168021006e 0x8cc2fd800101ce 0x57452082270456) (w 0x7c23c84530f4e 0xac012800300a2 0x6003801d0a1a 0x39c32a827100c1)) (q (w 0x16c400c85a71216 0x8ac48787fd05a2 0x70c007826f044e 0xe4003800108b2) (w 0x7401580250006 0xe16d83fc8003 0x198c32b800500b9 0x48c02340138002)))) (q (q (q (w 0xe2c3328507041a 0x56000803900a2 0x14401c8259034d 0x15437740198a0e) (w 0x34013800903c6 0x3600b80010852 0x640288039008d 0x1c3400a80088033)) (q (w 0xe2c4e440158002 0xe40098015024e 0x64004401380a2 0x1bba00ac0010e1a) (w 0x89c03040198002 0x9a401380af00e6 0x216c00c8055012a 0x49c4e48249000e))) (q (q (w 0x4c00a80510072 0x4e00b8001001a 0xdc02c82710051 0x27240098009050e) (w 0xe40068015024e 0x4013400d80a2 0x5622c800c8027 0xa00cc0050cad)) (q (w 0x25a449183390036 0x195c0118479069e 0x6433187fd0cb6 0x3400b81c3002a) (w 0x6600c86628007 0x130c375819700a5 0x6dc13684790456 0xc00c8065110a)))))) (q (q (q (w 0x1c0e180150cb2 0x4013800d0002 0x6f2001c0130526 0x402287130022) (w 0xc37d8017001a 0x11437140138002 0x245a00cc00d002e 0x85420081bf14ca)) (q (w 0x54c323401b8002 0x67c00d81dd0ae6 0x1ff40e1826d00be 0x4c0038885044e) (w 0xc00a8019000a 0x2c3784005801a 0x8543fe8011001e 0x1c44281c304da))) (q (w 0x5c000800d0032 0x9c0af8003000a 0x161a180038002 0x1c1422b80550095) (w 0x5c00680030002 0x28009000a 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [28, 52] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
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
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3912 := (m.pairC 7 0 52 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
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
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h15 h28 h32 h33 h44 h56 h58 h59 h60 h64 h75 h78 h79 h91 h96 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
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
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1338,(R u57 Z2490 57),Z3750⟩,⟨Z479,(R (R Z1734 u33 33) u36 36),(R u56 Z2768 56),Z4002⟩,⟨Z921,(R u37 Z1971 37),(R u121 Z2981 121),Z4143⟩,⟨(R u85 Z1108 85),Z2325,Z3353,(R u85 Z1108 85)⟩⟩,⟨⟨(R u65 Z65 65),(R u85 Z1475 85),Z2590,Z3825⟩,⟨(R u79 (R u78 Z648 78) 79),(R (R Z1788 u33 33) u36 36),Z2823,Z4026⟩,⟨(R Z962 u27 27),(R u56 Z2031 56),(R u121 Z3144 121),(R Z962 u27 27)⟩,⟨(R u85 Z1167 85),Z2361,Z3495,(R u85 Z1167 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1544,Z2645,Z3911⟩,⟨Z777,(R u37 Z1879 37),(R (R (R u56 Z2880 56) u64 64) u184 184),Z4082⟩,⟨Z1021,(R (R Z2112 u73 73) u107 107),Z3209,Z1021⟩,⟨(R u32 Z1199 32),Z2387,Z3598,(R u32 Z1199 32)⟩⟩,⟨⟨Z371,(R u32 Z1609 32),(R u100 Z2689 100),(R Z3935 u76 76)⟩,⟨(R u85 (R u65 Z868 65) 85),(R u37 Z1910 37),(R u121 Z2934 121),Z4123⟩,⟨(R u85 Z1068 85),Z2169,Z3263,(R u85 Z1068 85)⟩,⟨(R u121 Z1268 121),Z2439,Z3651,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 (R u75 Z1375 75) 91),Z2547,Z3755⟩,⟨(R u78 Z502 78),(R u100 Z1751 100),Z2778,Z4006⟩,⟨Z925,(R u101 Z1986 101),(R u121 (R u91 Z3040 91) 121),Z4149⟩,⟨Z1128,Z2335,Z3412,Z1128⟩⟩,⟨⟨(R u65 Z70 65),(R u32 Z1501 32),Z2594,Z3870⟩,⟨(R u78 Z709 78),(R u100 Z1849 100),Z2850,Z4032⟩,⟨(R u91 Z980 91),Z2046,Z3178,(R u91 Z980 91)⟩,⟨Z1180,Z2367,Z3505,Z1180⟩⟩,⟨⟨(R u100 Z186 100),Z1553,(R u60 Z2649 60),Z3917⟩,⟨(R u32 Z797 32),(R u101 Z1890 101),(R (R (R u56 Z2885 56) u64 64) u184 184),Z4090⟩,⟨Z1039,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3231,Z1039⟩,⟨Z1214,Z2399,Z3612,Z1214⟩⟩,⟨⟨Z403,(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2716 21) 37),Z3982⟩,⟨Z894,(R u101 Z1933 101),(R u121 Z2938 121),(R Z4127 u107 107)⟩,⟨Z1076,(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3316 u96 96) u120 120) u124 124),Z1076⟩,⟨Z1296,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666,Z1296⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1446 u76 76) u96 96) u124 124),Z2560,Z3774⟩,⟨(R (R Z509 u73 73) u76 76),Z1755,(R Z2802 u120 120),Z4014⟩,⟨Z929,(R u101 Z2000 101),(R u57 Z3112 57),Z4159⟩,⟨(R u21 Z1133 21),Z2346,Z3441,(R u21 Z1133 21)⟩⟩,⟨⟨(R u1 Z92 1),(R u32 Z1513 32),(R (R Z2615 u59 59) u179 179),Z3899⟩,⟨(R u78 Z721 78),(R u100 Z1866 100),(R Z2854 u120 120),(R Z4040 u107 107)⟩,⟨Z992,(R u100 Z2055 100),(R (R Z3183 u58 58) u190 190),Z992⟩,⟨(R u56 Z1189 56),(R u78 Z2371 78),Z3521,(R u56 Z1189 56)⟩⟩,⟨⟨(R u78 Z290 78),(R u91 (R u79 Z1591 79) 91),(R u60 Z2656 60),(R Z3923 u76 76)⟩,⟨(R u79 Z812 79),(R u101 Z1896 101),(R u57 Z2926 57),Z4102⟩,⟨(R u21 Z1048 21),Z2156,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1048 21)⟩,⟨(R (R Z1233 u96 96) u120 120),(R u79 Z2412 79),Z3635,(R (R Z1233 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z429 u11 11) u137 137),(R u101 (R u65 Z1692 65) 101),(R u101 (R u85 Z2742 85) 101),Z3992⟩,⟨Z899,(R u101 Z1939 101),(R u121 Z2942 121),Z4133⟩,⟨(R u21 Z1081 21),Z2276,Z3321,(R u21 Z1081 21)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z2478,Z3690,(R (R (R Z1312 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u21 Z1455 21),(R (R Z2567 u58 58) u178 178),Z3817⟩,⟨(R (R (R (R Z590 u11 11) u28 28) u44 44) u140 140),Z1765,(R u56 Z2812 56),Z4021⟩,⟨Z936,Z2020,(R u121 Z3132 121),Z936⟩,⟨(R u85 Z1156 85),(R Z2354 u14 14),Z3488,(R u85 Z1156 85)⟩⟩,⟨⟨Z149,(R u78 Z1532 78),Z2627,Z3907⟩,⟨(R u79 (R u75 Z762 75) 79),(R u100 Z1870 100),(R u56 Z2862 56),Z4044⟩,⟨(R (R Z1014 u28 28) u148 148),(R u57 Z2074 57),Z3205,(R (R Z1014 u28 28) u148 148)⟩,⟨Z1194,(R u78 Z2375 78),Z3557,Z1194⟩⟩,⟨⟨(R u79 Z334 79),(R u91 Z1597 91),(R u60 (R u56 Z2665 56) 60),(R Z3931 u76 76)⟩,⟨(R u21 (R u1 Z842 1) 21),Z1905,(R u121 Z2930 121),Z4117⟩,⟨(R u85 Z1060 85),Z2165,Z3259,(R u85 Z1060 85)⟩,⟨(R u57 Z1245 57),(R u79 Z2424 79),Z3644,(R u57 Z1245 57)⟩⟩,⟨⟨Z469,Z1712,(R u56 Z2764 56),(R Z3998 u107 107)⟩,⟨Z904,(R u37 Z1960 37),(R u121 Z2977 121),Z4139⟩,⟨(R u85 Z1104 85),(R u37 Z2287 37),Z3327,(R u85 Z1104 85)⟩,⟨Z1331,Z2485,Z3742,Z1331⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1339,(R Z2511 u33 33),Z3752⟩,⟨(R Z480 u14 14),(R (R Z1735 u33 33) u36 36),(R u56 Z2769 56),Z4003⟩,⟨Z922,(R u37 Z1972 37),(R u121 Z2982 121),Z4146⟩,⟨(R u85 Z1109 85),Z2329,Z3357,(R u85 Z1109 85)⟩⟩,⟨⟨(R u65 Z67 65),(R u85 Z1481 85),Z2591,Z3854⟩,⟨(R u78 Z705 78),(R u100 Z1797 100),Z2824,Z4027⟩,⟨(R u91 Z967 91),(R Z2033 u36 36),Z3158,(R u91 Z967 91)⟩,⟨(R u85 Z1168 85),(R u78 Z2362 78),Z3496,(R u85 Z1168 85)⟩⟩,⟨⟨Z179,(R u78 Z1545 78),Z2646,Z3912⟩,⟨(R u32 Z794 32),(R u37 Z1885 37),(R (R (R u56 Z2881 56) u64 64) u184 184),(R Z4084 u107 107)⟩,⟨Z1022,Z2117,Z3210,Z1022⟩,⟨(R u56 (R u32 Z1200 32) 56),Z2388,Z3602,(R u56 (R u32 Z1200 32) 56)⟩⟩,⟨⟨(R Z374 u136 136),(R u32 Z1614 32),(R (R Z2695 u120 120) u124 124),(R Z3938 u76 76)⟩,⟨(R u85 (R u65 Z873 65) 85),(R u37 Z1911 37),(R u121 Z2935 121),(R Z4124 u107 107)⟩,⟨(R u85 Z1069 85),Z2181,Z3293,(R u85 Z1069 85)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z2444,Z3661,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u91 (R u75 Z1377 75) 91),Z2548,Z3756⟩,⟨(R u78 Z503 78),(R u100 Z1752 100),Z2796,Z4007⟩,⟨Z926,(R u101 Z1987 101),Z3105,Z4152⟩,⟨Z1129,Z2340,Z3415,Z1129⟩⟩,⟨⟨(R u65 Z71 65),(R u32 Z1504 32),Z2606,Z3871⟩,⟨(R u78 Z718 78),(R u100 Z1861 100),Z2851,Z4033⟩,⟨(R Z985 u67 67),(R u100 Z2048 100),(R (R (R Z3179 u58 58) u64 64) u190 190),(R Z985 u67 67)⟩,⟨Z1182,(R u78 Z2368 78),Z3506,Z1182⟩⟩,⟨⟨(R u78 Z284 78),(R u32 Z1557 32),Z2651,(R Z3920 u76 76)⟩,⟨(R (R Z799 u14 14) u15 15),(R u101 Z1891 101),(R u57 Z2923 57),Z4093⟩,⟨Z1041,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R Z3232 u59 59) u64 64) u191 191),Z1041⟩,⟨Z1220,(R Z2404 u15 15),Z3613,Z1220⟩⟩,⟨⟨Z404,(R (R (R u32 Z1630 32) u64 64) u160 160),(R u37 (R u21 Z2719 21) 37),Z3983⟩,⟨Z896,(R u101 Z1934 101),(R u121 Z2939 121),(R Z4128 u107 107)⟩,⟨(R u21 Z1077 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),Z3317,(R u21 Z1077 21)⟩,⟨Z1305,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668,Z1305⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1447,(R (R Z2562 u58 58) u178 178),Z3810⟩,⟨Z576,Z1756,(R Z2803 u120 120),Z4015⟩,⟨Z930,Z2009,(R u57 Z3117 57),Z4160⟩,⟨(R u21 Z1140 21),(R Z2351 u14 14),Z3443,(R u21 Z1140 21)⟩⟩,⟨⟨(R u1 Z104 1),(R u32 Z1515 32),(R (R Z2616 u59 59) u179 179),Z3900⟩,⟨(R u78 Z723 78),(R u100 Z1867 100),(R Z2855 u120 120),Z4041⟩,⟨Z1001,Z2064,(R (R (R Z3184 u58 58) u64 64) u190 190),Z1001⟩,⟨(R u56 (R u32 Z1191 32) 56),Z2372,Z3522,(R u56 (R u32 Z1191 32) 56)⟩⟩,⟨⟨(R u78 Z291 78),(R u91 Z1592 91),(R u60 (R u56 Z2658 56) 60),(R Z3927 u76 76)⟩,⟨(R u78 Z818 78),(R u101 Z1898 101),(R u57 Z2927 57),(R Z4114 u107 107)⟩,⟨(R u21 Z1050 21),Z2159,Z3239,(R u21 Z1050 21)⟩,⟨(R (R Z1234 u96 96) u120 120),Z2416,Z3639,(R (R Z1234 u96 96) u120 120)⟩⟩,⟨⟨Z459,(R u101 (R u65 Z1698 65) 101),(R u101 (R u85 Z2745 85) 101),Z3995⟩,⟨Z900,(R u101 Z1941 101),(R u121 Z2943 121),Z4134⟩,⟨(R u21 Z1083 21),(R u37 Z2278 37),Z3322,(R u21 Z1083 21)⟩,⟨(R (R (R Z1314 u28 28) u58 58) u154 154),Z2482,Z3691,(R (R (R Z1314 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u21 Z1456 21),Z2586,Z3820⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1782,(R u56 Z2813 56),Z4023⟩,⟨Z943,(R u56 Z2025 56),(R u121 Z3137 121),Z943⟩,⟨(R u85 Z1157 85),Z2356,Z3489,(R u85 Z1157 85)⟩⟩,⟨⟨Z155,Z1533,Z2641,(R Z3908 u107 107)⟩,⟨(R u79 (R u75 Z763 75) 79),(R u37 Z1873 37),(R u56 Z2863 56),Z4045⟩,⟨(R (R Z1015 u28 28) u148 148),(R u57 Z2076 57),Z3206,(R (R Z1015 u28 28) u148 148)⟩,⟨(R u32 Z1196 32),Z2382,Z3559,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u91 (R u79 Z1598 79) 91),(R u100 Z2676 100),(R Z3932 u76 76)⟩,⟨(R u21 (R u1 Z847 1) 21),(R u37 Z1906 37),(R u121 Z2931 121),Z4118⟩,⟨(R u85 Z1061 85),Z2166,Z3260,(R u85 Z1061 85)⟩,⟨(R u57 Z1254 57),(R u79 Z2428 79),Z3645,(R u57 Z1254 57)⟩⟩,⟨⟨Z473,Z1729,(R u56 Z2765 56),Z3999⟩,⟨Z906,(R u37 Z1961 37),(R u121 Z2978 121),Z4140⟩,⟨(R u85 Z1105 85),(R u37 Z2290 37),Z3328,(R u85 Z1105 85)⟩,⟨Z1335,Z2486,Z3746,Z1335⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1340,(R u121 Z2516 121),Z3753⟩,⟨(R Z481 u14 14),(R u100 Z1749 100),Z2770,Z4004⟩,⟨Z923,(R u37 Z1974 37),(R u121 Z3036 121),Z4147⟩,⟨(R u85 Z1111 85),Z2330,Z3359,(R u85 Z1111 85)⟩⟩,⟨⟨(R u65 Z68 65),Z1496,Z2592,Z3866⟩,⟨(R u78 Z706 78),(R (R Z1817 u67 67) u107 107),Z2832,Z4028⟩,⟨Z969,(R u100 Z2042 100),Z3166,Z969⟩,⟨(R u85 Z1170 85),(R u78 Z2365 78),Z3500,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z180 100),(R u78 Z1546 78),Z2647,Z3913⟩,⟨Z795,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R u56 Z2883 56) u64 64) u184 184),Z4086⟩,⟨Z1037,Z2135,Z3211,Z1037⟩,⟨(R u56 Z1201 56),Z2390,Z3608,(R u56 Z1201 56)⟩⟩,⟨⟨Z400,(R u32 Z1620 32),Z2700,(R Z3939 u76 76)⟩,⟨(R u85 (R u65 Z875 65) 85),(R u37 Z1913 37),(R u121 Z2936 121),(R Z4125 u107 107)⟩,⟨(R u85 Z1073 85),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3312 u96 96) u120 120) u124 124),(R u85 Z1073 85)⟩,⟨Z1288,Z2450,Z3663,Z1288⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u91 Z1389 91),Z2551,Z3757⟩,⟨(R u78 Z504 78),(R u100 Z1753 100),Z2797,Z4008⟩,⟨Z927,(R u101 Z1996 101),(R u57 Z3106 57),Z4153⟩,⟨(R u21 Z1130 21),Z2341,Z3418,(R u21 Z1130 21)⟩⟩,⟨⟨Z87,Z1507,Z2610,(R Z3895 u76 76)⟩,⟨(R u78 Z719 78),(R u100 Z1864 100),Z2852,Z4037⟩,⟨Z989,(R u100 Z2050 100),(R (R (R Z3180 u58 58) u64 64) u190 190),Z989⟩,⟨(R u32 Z1187 32),Z2369,Z3517,(R u32 Z1187 32)⟩⟩,⟨⟨(R u78 Z287 78),(R u32 Z1562 32),(R u60 (R u56 Z2652 56) 60),(R Z3921 u76 76)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u101 Z1892 101),(R u57 Z2924 57),Z4094⟩,⟨(R u21 Z1044 21),(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1044 21)⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z2406 u15 15),Z3632,(R (R Z1230 u96 96) u120 120)⟩⟩,⟨⟨Z405,(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2720 21) 37),Z3984⟩,⟨Z897,(R u101 Z1936 101),(R u121 Z2940 121),(R Z4131 u107 107)⟩,⟨(R u21 Z1078 21),(R u100 Z2260 100),Z3318,(R u21 Z1078 21)⟩,⟨(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670,(R (R (R Z1310 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u21 Z1449 21),(R (R Z2563 u58 58) u178 178),Z3814⟩,⟨(R (R (R (R Z588 u11 11) u28 28) u44 44) u140 140),Z1758,Z2806,Z4016⟩,⟨Z932,Z2011,(R u57 Z3118 57),Z4161⟩,⟨(R u21 Z1142 21),(R Z2352 u14 14),Z3472,(R u21 Z1142 21)⟩⟩,⟨⟨Z141,Z1518,(R (R Z2618 u59 59) u179 179),Z3901⟩,⟨(R u79 (R u75 Z757 75) 79),(R u100 Z1868 100),(R Z2856 u120 120),Z4042⟩,⟨(R (R Z1011 u28 28) u148 148),(R u57 Z2067 57),Z3186,(R (R Z1011 u28 28) u148 148)⟩,⟨(R u56 Z1192 56),(R u78 Z2373 78),Z3524,(R u56 Z1192 56)⟩⟩,⟨⟨(R u78 Z293 78),(R u79 Z1595 79),(R u56 Z2660 56),(R Z3929 u76 76)⟩,⟨Z830,(R u101 Z1901 101),(R u57 Z2928 57),Z4115⟩,⟨(R u21 Z1057 21),Z2162,Z3245,(R u21 Z1057 21)⟩,⟨Z1235,(R u79 Z2417 79),Z3641,Z1235⟩⟩,⟨⟨Z462,(R u101 (R u65 Z1703 65) 101),(R u101 (R u85 Z2746 85) 101),Z3996⟩,⟨Z901,Z1957,(R u121 Z2944 121),Z4135⟩,⟨(R u21 Z1085 21),(R u37 Z2281 37),Z3323,(R u21 Z1085 21)⟩,⟨Z1322,Z2483,Z3694,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u21 Z1458 21),Z2588,Z3823⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),Z1785,(R u56 Z2814 56),(R Z4024 u107 107)⟩,⟨Z946,Z2026,(R u121 Z3138 121),Z946⟩,⟨(R u85 Z1158 85),Z2358,Z3491,(R u85 Z1158 85)⟩⟩,⟨⟨Z158,(R u78 Z1536 78),Z2642,Z3909⟩,⟨(R u79 Z765 79),(R u37 Z1875 37),(R u56 Z2869 56),Z4048⟩,⟨Z1016,(R u57 Z2080 57),Z3207,Z1016⟩,⟨(R u56 (R u32 Z1197 32) 56),Z2383,Z3560,(R u56 (R u32 Z1197 32) 56)⟩⟩,⟨⟨(R u79 Z346 79),(R u79 Z1599 79),Z2677,(R Z3933 u76 76)⟩,⟨(R u21 (R u1 Z849 1) 21),(R u37 Z1907 37),(R u121 Z2932 121),Z4119⟩,⟨(R u85 Z1064 85),Z2167,Z3261,(R u85 Z1064 85)⟩,⟨(R Z1256 u27 27),Z2435,Z3647,(R Z1256 u27 27)⟩⟩,⟨⟨Z474,Z1731,(R u56 Z2766 56),Z4000⟩,⟨Z908,(R u37 Z1969 37),(R u121 Z2979 121),Z4141⟩,⟨(R u85 Z1106 85),(R u37 Z2291 37),Z3351,(R u85 Z1106 85)⟩,⟨Z1336,Z2487,Z3747,Z1336⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u91 (R u75 Z1373 75) 91),Z2541,Z3754⟩,⟨(R Z484 u14 14),(R u100 Z1750 100),Z2771,Z4005⟩,⟨Z924,(R Z1983 u167 167),(R u121 (R u91 Z3038 91) 121),Z4148⟩,⟨(R u85 Z1112 85),Z2332,Z3388,(R u85 Z1112 85)⟩⟩,⟨⟨(R u65 Z69 65),Z1500,Z2593,Z3868⟩,⟨(R u78 Z707 78),(R u100 Z1846 100),Z2849,Z4029⟩,⟨(R u91 Z971 91),(R u100 Z2044 100),Z3167,(R u91 Z971 91)⟩,⟨(R u85 Z1171 85),Z2366,Z3501,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z183 100),(R Z1548 u96 96),(R u56 Z2648 56),Z3916⟩,⟨(R u32 Z796 32),(R u101 Z1889 101),(R (R (R u56 Z2884 56) u64 64) u184 184),Z4088⟩,⟨Z1038,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3227,Z1038⟩,⟨(R u56 (R u32 Z1202 32) 56),Z2394,Z3610,(R u56 (R u32 Z1202 32) 56)⟩⟩,⟨⟨Z401,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R u37 (R u21 Z2710 21) 37),Z3981⟩,⟨Z883,(R u101 Z1932 101),(R u121 Z2937 121),(R Z4126 u107 107)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3315 u96 96) u120 120) u124 124),(R u85 (R Z1075 u69 69) 85)⟩,⟨Z1294,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665,Z1294⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u91 Z1422 91),Z2557,Z3765⟩,⟨Z505,(R u100 Z1754 100),Z2799,Z4013⟩,⟨Z928,(R u101 Z1998 101),(R u57 Z3111 57),Z4158⟩,⟨(R u21 Z1131 21),Z2343,Z3420,(R u21 Z1131 21)⟩⟩,⟨⟨(R u1 Z91 1),(R u32 Z1511 32),Z2613,Z3898⟩,⟨(R u78 Z720 78),(R u100 Z1865 100),(R Z2853 u120 120),Z4039⟩,⟨Z990,Z2052,(R (R (R Z3181 u58 58) u64 64) u190 190),Z990⟩,⟨Z1188,(R u78 Z2370 78),Z3519,Z1188⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z1579 u15 15) u27 27),(R u56 Z2654 56),(R Z3922 u76 76)⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1894 101),(R u57 Z2925 57),Z4100⟩,⟨(R u21 Z1046 21),Z2155,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1046 21)⟩,⟨(R (R Z1232 u96 96) u120 120),Z2411,Z3633,(R (R Z1232 u96 96) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),(R u101 (R u85 Z2736 85) 101),Z3990⟩,⟨Z898,(R u101 Z1937 101),(R u121 Z2941 121),(R Z4132 u107 107)⟩,⟨(R u21 Z1080 21),(R (R (R Z2272 u76 76) u107 107) u124 124),Z3319,(R u21 Z1080 21)⟩,⟨(R (R (R Z1311 u28 28) u58 58) u154 154),Z2473,Z3689,(R (R (R Z1311 u28 28) u58 58) u154 154)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u21 Z1452 21),(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨(R (R (R (R Z589 u11 11) u28 28) u44 44) u140 140),Z1763,(R u56 Z2811 56),Z4017⟩,⟨Z934,(R u56 Z2019 56),Z3129,Z4167⟩,⟨(R u21 Z1144 21),(R Z2353 u14 14),Z3475,(R u21 Z1144 21)⟩⟩,⟨⟨Z146,(R Z1525 u14 14),(R (R Z2619 u59 59) u179 179),Z3905⟩,⟨(R u79 (R u75 Z761 75) 79),(R u100 Z1869 100),(R u56 Z2860 56),Z4043⟩,⟨(R (R Z1013 u28 28) u148 148),(R u57 Z2070 57),Z3198,(R (R Z1013 u28 28) u148 148)⟩,⟨(R u32 Z1193 32),(R u78 Z2374 78),Z3525,(R u32 Z1193 32)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u91 (R u79 Z1596 79) 91),(R u60 Z2662 60),(R (R Z3930 u76 76) u107 107)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 (R Z1904 u69 69) 101),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4116⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2164,Z3258,(R u21 (R Z1059 u5 5) 21)⟩,⟨(R u57 Z1242 57),(R u79 Z2418 79),Z3642,(R u57 Z1242 57)⟩⟩,⟨⟨Z463,(R u101 (R u65 Z1704 65) 101),Z2753,(R Z3997 u107 107)⟩,⟨Z903,(R u37 Z1959 37),(R u121 Z2945 121),Z4136⟩,⟨(R u85 Z1103 85),(R u37 Z2284 37),Z3325,(R u85 Z1103 85)⟩,⟨Z1325,Z2484,Z3696,Z1325⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u21 Z1462 21),Z2589,Z3824⟩,⟨(R u79 (R u78 Z647 78) 79),(R (R Z1787 u33 33) u36 36),(R u56 Z2815 56),Z4025⟩,⟨(R Z957 u27 27),(R u56 Z2027 56),(R u121 Z3143 121),(R Z957 u27 27)⟩,⟨(R u85 Z1159 85),(R u78 Z2359 78),Z3493,(R u85 Z1159 85)⟩⟩,⟨⟨(R Z163 u36 36),(R u78 Z1543 78),Z2644,Z3910⟩,⟨(R u79 Z774 79),(R u37 Z1876 37),(R u56 Z2875 56),Z4049⟩,⟨Z1020,(R u121 Z2096 121),Z3208,Z1020⟩,⟨(R u56 Z1198 56),Z2385,Z3561,(R u56 Z1198 56)⟩⟩,⟨⟨Z353,(R u32 Z1608 32),(R u100 Z2683 100),(R Z3934 u76 76)⟩,⟨(R u85 (R u65 Z862 65) 85),(R u37 Z1908 37),(R u121 Z2933 121),Z4122⟩,⟨(R u85 Z1065 85),Z2168,Z3262,(R u85 Z1065 85)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z2437,Z3649,(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z475,Z1732,(R u56 Z2767 56),Z4001⟩,⟨Z920,(R u37 Z1970 37),(R u121 Z2980 121),Z4142⟩,⟨(R u85 Z1107 85),(R u101 Z2320 101),Z3352,(R u85 Z1107 85)⟩,⟨Z1337,Z2488,Z3749,Z1337⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
