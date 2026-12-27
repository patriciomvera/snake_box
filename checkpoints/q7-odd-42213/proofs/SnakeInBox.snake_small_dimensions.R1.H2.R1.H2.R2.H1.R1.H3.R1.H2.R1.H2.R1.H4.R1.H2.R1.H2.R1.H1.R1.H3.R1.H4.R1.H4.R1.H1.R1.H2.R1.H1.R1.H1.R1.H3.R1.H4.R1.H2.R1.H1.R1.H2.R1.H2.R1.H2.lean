import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (lf 57349) (lf 16040468655) (lf 9076798002144061472918) (lf 9445872513900345131196)) (node (lf 11745239183) (lf 4094074925) (lf 15101321423) (lf 3350935)) (node (lf 270353) (lf 15503777927) (lf 9076870067985174806694) (lf 126453501706256)) (node (lf 468396903785332744) (lf 16040714439) (lf 1153052362330144976) (lf 14362173526))) (node (node (lf 4630585349) (lf 11879702673) (lf 14832853147) (lf 9445881518900173848766)) (node (lf 5570207763) (lf 516143) (lf 53332622835744) (lf 3293515)) (node (lf 1351717) (lf 1044949476048404616) (lf 1908905) (lf 15436374118)) (node (lf 8560081976655523119240) (lf 1712333) (lf 2007251) (lf 15772467302))) (node (node (lf 4764803079) (lf 33538661720085) (lf 139103053766869) (lf 3178761)) (node (lf 117110136283283) (lf 4026925088) (lf 55531981545509) (lf 3293535)) (node (lf 99517413499013) (lf 1053962173398220994) (lf 15906676941) (lf 138549740404776)) (node (lf 1925295) (lf 14698586323) (lf 16443547861) (lf 1925295))) (node (node (lf 2751602697) (lf 1515700) (lf 53332690001999) (lf 3211559)) (node (lf 1794203) (lf 125908377247941) (lf 1892455) (lf 3309935)) (node (lf 127005338443943) (lf 15906480269) (lf 16040911055) (lf 15436636262)) (node (lf 15906218149) (lf 9003002018649834406036) (lf 17114816731) (lf 15906218149)))) (node (node (node (lf 286727) (lf 12819226767) (lf 15101272279) (lf 9445872510601273245884)) (node (lf 927837190414786694) (lf 11658900734477227950124) (lf 17114587355) (lf 3260741)) (node (lf 1319057) (lf 8486466157489704943750) (lf 7047274537) (lf 139647641436176)) (node (lf 101716168335525) (lf 8781650092566125265038) (lf 1153052362061512880) (lf 125359358771296))) (node (node (lf 4630814725) (lf 797232803100295312) (lf 68725987057755) (lf 17249067233)) (node (lf 7748434236364146507923) (lf 8523341871) (lf 9445746397716005191888) (lf 3244369)) (node (lf 55528894308389) (lf 647245) (lf 876643) (lf 16912769148)) (node (lf 385069) (lf 14027432081) (lf 2023635) (lf 16913358972))) (node (node (lf 11208302727) (lf 32988905898004) (lf 139103322218709) (lf 3326217)) (node (lf 117110136283269) (lf 1859779) (lf 486445941139456068) (lf 3342691)) (node (lf 8412526040113757855906) (lf 7315529805) (lf 15906480301) (lf 117659824472116)) (node (lf 1417261) (lf 14698569875) (lf 17114783959) (lf 1417261))) (node (node (lf 11342520455) (lf 4094124083) (lf 69825364418639) (lf 3162411)) (node (lf 12684894357) (lf 1630279) (lf 61029808136231) (lf 3219847)) (node (lf 1035923583015338118) (lf 6376005711) (lf 16040714415) (lf 17047249022)) (node (lf 1433647) (lf 1761367) (lf 68727732019293) (lf 1433647)))) (node (node (node (lf 1335431) (lf 3288719401) (lf 6376104027) (lf 69827176546398)) (node (lf 6493974569610265067656) (lf 12685058221) (lf 17114587343) (lf 3211591)) (node (lf 303139) (lf 14564253833) (lf 15638257893) (lf 14227767331)) (node (lf 101716705222821) (lf 1513254010252525584) (lf 1007667) (lf 138553498501216))) (node (node (lf 11074117765) (lf 3557187603) (lf 68725987057741) (lf 3187075)) (node (lf 46732801122323) (lf 4228358193) (lf 9445746397715736690848) (lf 3178845)) (node (lf 88253503491431971867082756) (lf 876635) (lf 1925347) (lf 13087604776)) (node (lf 876591) (lf 15101206673) (lf 2056371) (lf 876591))) (node (node (lf 13355901063) (lf 9002857885867424759956) (lf 16980386013) (lf 3195157)) (node (lf 262164) (lf 1459212463857246212) (lf 486445941139210276) (lf 3178861)) (node (lf 1368103) (lf 6241755149) (lf 9298226494919463764140) (lf 12080472116)) (node (lf 4094009381) (lf 46734814781461) (lf 8389615707) (lf 4094009381))) (node (node (lf 756683911430455428) (lf 12819341499) (lf 12913288357382577635406) (lf 3309867)) (node (lf 990895282853150860) (lf 56630687883271) (lf 468430992672604198) (lf 10939924496)) (node (lf 57727112241189) (lf 5302181903) (lf 9372022478413690945710) (lf 126458065109076)) (node (lf 4228243495) (lf 5839142982) (lf 68727664902236) (lf 4228243495)))) (node (node (node (lf 873787397950718084) (lf 3288670225) (lf 8255168603) (lf 9445881521099734106334)) (node (lf 7674638256168252833928) (lf 1135011022429913260) (lf 53332690051105) (lf 3162443)) (node (lf 1351843) (lf 14564237449) (lf 15638257833) (lf 15033720928)) (node (lf 128105521160357) (lf 15101206735) (lf 67076786634802) (lf 15772450916))) (node (node (lf 13221798021) (lf 12148170899) (lf 12839492372788973043788) (lf 3260675)) (node (lf 46732801122309) (lf 4161241136) (lf 13060772241828668530722) (lf 3342685)) (node (lf 125905692598437) (lf 1695939) (lf 68726792429613) (lf 125355600674856)) (node (lf 1417379) (lf 5704933395) (lf 9224480056518695862450) (lf 1417379))) (node (node (lf 1140924423) (lf 4161159206) (lf 16980353229) (lf 3178789)) (node (lf 155035032051730) (lf 13758931077) (lf 8707908163813707907236) (lf 3162479)) (node (lf 56627600613383) (lf 14832738501) (lf 69826438094895) (lf 14228676692)) (node (lf 12685025453) (lf 46734747664404) (lf 114248139091603012690067514) (lf 12685025453))) (node (node (lf 13758472325) (lf 1548349) (lf 123710025162959) (lf 3178813)) (node (lf 999903581619568790) (lf 15503843527) (lf 9076870068535266394278) (lf 116557896908816)) (node (lf 57727649128485) (lf 14027448519) (lf 17248919761) (lf 139652204838996)) (node (lf 7449600047) (lf 9076798002144061571270) (lf 141304224768189) (lf 7449600047))))) (node (node (node (node (lf 155653) (lf 12819226791) (lf 9076798001593970114710) (lf 9445872513900345000124)) (node (lf 13892722831) (lf 8389107765) (lf 17114603743) (lf 3178821)) (node (lf 6509830161) (lf 127008023109831) (lf 1908841) (lf 9664552976)) (node (lf 468400752277372936) (lf 13893165199) (lf 1153052362330144944) (lf 15772336214))) (node (node (lf 1409392645) (lf 11879686313) (lf 9224371956933029675162) (lf 9408965512754617893054)) (node (lf 369322658980069395) (lf 1040447) (lf 53332488618016) (lf 3342667)) (node (lf 29140078370853) (lf 1044953874094915720) (lf 1925227) (lf 1335403)) (node (lf 8560118005452542083208) (lf 14027432081) (lf 2007219) (lf 138553901154406))) (node (node (lf 2617368583) (lf 32988906012708) (lf 14832853205) (lf 3227913)) (node (lf 12147925125) (lf 1614019) (lf 59930430971973) (lf 3318163)) (node (lf 125906229502117) (lf 1679437) (lf 15906676909) (lf 139649252048936)) (node (lf 1532067) (lf 14295916691) (lf 16443547829) (lf 1532067))) (node (node (lf 9740061023700435124228) (lf 1515688) (lf 69825498701911) (lf 3227943)) (node (lf 14698111123) (lf 117111747289221) (lf 61029942616135) (lf 3342703)) (node (lf 127004935774343) (lf 8707854109071898083468) (lf 16040911023) (lf 1597547)) (node (lf 15906349229) (lf 9002984002601856041108) (lf 17114816699) (lf 15906349229)))) (node (node (node (lf 1161947396767268868) (lf 16040583343) (lf 15101272277) (lf 2089087)) (node (lf 2951623176328392572936) (lf 12685107381) (lf 140202699579599) (lf 3293509)) (node (lf 1843361) (lf 14027382981) (lf 7047258153) (lf 11275624488)) (node (lf 92919941079177) (lf 1712209) (lf 1153051262549885104) (lf 126458870415456))) (node (node (lf 10000343173) (lf 1466419) (lf 68725718605909) (lf 17249050849)) (node (lf 1220629) (lf 17114325179) (lf 8302034753247350751392) (lf 3260753)) (node (lf 55528088969221) (lf 745549) (lf 1007723) (lf 17046683683)) (node (lf 483373) (lf 1843409) (lf 2023603) (lf 17046683755))) (node (node (lf 13355786375) (lf 99517816152213) (lf 15101305045) (lf 3211535)) (node (lf 954862087049461892) (lf 1613893) (lf 486445941139456036) (lf 3211625)) (node (lf 8412490009117514285188) (lf 6241755205) (lf 139104127590605) (lf 123157382692916)) (node (lf 3288703013) (lf 1744981) (lf 16577781975) (lf 3288703013))) (node (node (lf 9731907717) (lf 8254890043) (lf 12913153249393756520526) (lf 3195179)) (node (lf 846764701211852940) (lf 56630687948871) (lf 495453140528414790) (lf 3277179)) (node (lf 1384489) (lf 7449747535) (lf 140203773452495) (lf 117661971955796)) (node (lf 3288719399) (lf 52232641470535) (lf 68727732019261) (lf 3288719399)))) (node (node (node (lf 1597575) (lf 3288719377) (lf 6241869907) (lf 69827176546366)) (node (lf 7674566190327676371080) (lf 139100905971885) (lf 9371954918371161194702) (lf 3227975)) (node (lf 319523) (lf 15637995657) (lf 128108608659625) (lf 14228414548)) (node (lf 97318121808009) (lf 15101206735) (lf 811091) (lf 139653010145376))) (node (node (lf 13221601413) (lf 483379) (lf 68725718556749) (lf 3195139)) (node (lf 3556941829) (lf 4228358177) (lf 9445746396616225063072) (lf 3244381)) (node (lf 88255274378863047984037892) (lf 1486246157188972620) (lf 2056427) (lf 116559507521576)) (node (lf 876603) (lf 1728595) (lf 1859795) (lf 876603))) (node (node (lf 13356032135) (lf 9002839869819446395028) (lf 139103053717709) (lf 3293461)) (node (lf 163848) (lf 1459221259950268420) (lf 130307497435301) (lf 3195245)) (node (lf 3154452519) (lf 14027432133) (lf 1957999) (lf 15772057652)) (node (lf 7315234853) (lf 51132995510293) (lf 8389615675) (lf 7315234853))) (node (node (lf 9731940485) (lf 12685107355) (lf 123710025195735) (lf 3326251)) (node (lf 14966546575) (lf 1468220762757849094) (lf 495453140528185382) (lf 92368640737296)) (node (lf 26940786663433) (lf 7449862223) (lf 17248936173) (lf 14227955796)) (node (lf 3154436111) (lf 6308945990) (lf 68727664902204) (lf 3154436111)))) (node (node (node (lf 1089541) (lf 11215841098488869093392) (lf 4501428942933745877018) (lf 9445881521099734106302)) (node (lf 1204243) (lf 1564735) (lf 53332689952801) (lf 3195211)) (node (lf 1368227) (lf 14564335753) (lf 1908965) (lf 15301640227)) (node (lf 101716705222793) (lf 123709085573265) (lf 2023669) (lf 138553766936676))) (node (node (lf 7231862348606289805445) (lf 12550824083) (lf 123709890978005) (lf 3293443)) (node (lf 10182981059645083369476) (lf 4161241120) (lf 15504023779) (lf 3162463)) (node (lf 99517145063557) (lf 1925327) (lf 13429720636300764741676) (lf 126455112319016)) (node (lf 1532077) (lf 6107619411) (lf 16980549861) (lf 1532077))) (node (node (lf 2751537159) (lf 507954) (lf 1826911) (lf 3227941)) (node (lf 155037179789339) (lf 15369674949) (lf 9003056068993060733092) (lf 3211631)) (node (lf 6912598055) (lf 15906480325) (lf 13503516619794991923246) (lf 14362894422)) (node (lf 15906250925) (lf 50583239688212) (lf 17114833147) (lf 15906250925))) (node (node (lf 918828891648401540) (lf 4094124085) (lf 140202833862871) (lf 3195197)) (node (lf 999903581619568782) (lf 13893165191) (lf 8781695141208057757862) (lf 117657408552976)) (node (lf 57727649128457) (lf 14966989007) (lf 15906513073) (lf 123159664394326)) (node (lf 4058562945784431820814) (lf 8191327264458147414166) (lf 141304224719069) (lf 4058562945784431820814))))) (node (node (node (node (lf 286725) (lf 11745419407) (lf 123709622509781) (lf 9445872513899808129212)) (node (lf 13892706439) (lf 8389107757) (lf 140202699612375) (lf 3195205)) (node (lf 794657) (lf 118211393151111) (lf 7047274597) (lf 15771762704)) (node (lf 468400752277356552) (lf 16040845519) (lf 1071986469257216176) (lf 138552827412566))) (node (node (lf 2483200005) (lf 11879686289) (lf 1810525) (lf 17249067261)) (node (lf 10134659219) (lf 8523341871) (lf 123710025212065) (lf 3178833)) (node (lf 55528357437477) (lf 1044953874766020744) (lf 893035) (lf 1925283)) (node (lf 8560118009301034123400) (lf 15101206733) (lf 2056439) (lf 139653412798566))) (node (node (lf 4765048839) (lf 32988906012692) (lf 16980353243) (lf 3260681)) (node (lf 14295408773) (lf 1630403) (lf 57731139018789) (lf 3342687)) (node (lf 125906229436549) (lf 5436448837) (lf 16980484301) (lf 13087703092)) (node (lf 1925307) (lf 14698602707) (lf 16443416757) (lf 1925307))) (node (node (lf 92918464454791) (lf 1531963) (lf 69825498701903) (lf 3309863)) (node (lf 14698373275) (lf 125908377182341) (lf 57731273252903) (lf 3252619)) (node (lf 127005338427527) (lf 1695823) (lf 17114718415) (lf 1925315)) (node (lf 15906218125) (lf 9003002017000365523092) (lf 16846119099) (lf 15906218125)))) (node (node (node (lf 1335429) (lf 8781505959783715618958) (lf 123159866687700) (lf 69827243532351)) (node (lf 2951695242168969052168) (lf 139100906021045) (lf 14967038159) (lf 3342661)) (node (lf 15100813457) (lf 14564253893) (lf 1621353597059760168) (lf 12080930868)) (node (lf 101716705222823) (lf 53331750412305) (lf 1007715) (lf 15033262176))) (node (node (lf 11074084997) (lf 434227) (lf 53332555767885) (lf 141304291885280)) (node (lf 3556941843) (lf 17114325167) (lf 9445746397716005191840) (lf 3293521)) (node (lf 55528894341157) (lf 876621) (lf 1941739) (lf 17046986878)) (node (lf 876589) (lf 15101206673) (lf 2056419) (lf 17047576702))) (node (node (lf 11208351879) (lf 6936804533563976614036) (lf 139103322218701) (lf 3326223)) (node (lf 14429642899) (lf 55531042086981) (lf 468429893160960036) (lf 3228009)) (node (lf 8412526037914533249156) (lf 7315497029) (lf 139104127590573) (lf 125356405981236)) (node (lf 4094042157) (lf 51132995625029) (lf 2056315) (lf 4094042157))) (node (node (lf 11342520453) (lf 4228341787) (lf 12913288357932669026382) (lf 3244331)) (node (lf 990895282853200020) (lf 47834057990151) (lf 495453140528414758) (lf 3309947)) (node (lf 26940786663461) (lf 6375989319) (lf 140203773452463) (lf 123159530176596)) (node (lf 4228259887) (lf 51682885648454) (lf 68727731888189) (lf 4228259887)))) (node (node (node (lf 1335443) (lf 3288703017) (lf 8255152219) (lf 69827176415294)) (node (lf 7674638256168252850316) (lf 16980091061) (lf 1843297) (lf 3293511)) (node (lf 417827) (lf 14564335813) (lf 1908967) (lf 14362001443)) (node (lf 128104984289445) (lf 1712335) (lf 811059) (lf 126459138850916))) (node (node (lf 11074183301) (lf 417811) (lf 12839366271999406669900) (lf 3227907)) (node (lf 5704425477) (lf 4228259873) (lf 1859683) (lf 3277149)) (node (lf 88255274414894044026257412) (lf 1695949) (lf 1941613) (lf 117659019165736)) (node (lf 10994736881380318609442) (lf 5839167571) (lf 1859763) (lf 10994736881380318609442))) (node (node (lf 7305658333200028598407) (lf 9002857884217955877012) (lf 14832804045) (lf 3293467)) (node (lf 262152) (lf 14295867589) (lf 9003074085041039229124) (lf 3309933)) (node (lf 2751782919) (lf 14832771277) (lf 69826438291535) (lf 138550545711156)) (node (lf 7315365933) (lf 50583239802948) (lf 8523833435) (lf 7315365933))) (node (node (lf 11611021453) (lf 12819325083) (lf 140202833862875) (lf 3178801)) (node (lf 14966513807) (lf 1468229558850871302) (lf 135805189808295) (lf 98965710602256)) (node (lf 57727649128487) (lf 7449731087) (lf 16040960209) (lf 15772319828)) (node (lf 7449468967) (lf 122610110882003) (lf 68727664771132) (lf 7449468967)))) (node (node (node (lf 1409359877) (lf 97318524493969) (lf 14967087323) (lf 9445881521099733975230)) (node (lf 1812111379) (lf 516155) (lf 53332622934096) (lf 3244363)) (node (lf 1466531) (lf 1044953874766020804) (lf 15638241449) (lf 15302156388)) (node (lf 128105521225897) (lf 14027448465) (lf 2056437) (lf 139653278580836))) (node (node (lf 1105927) (lf 1482805) (lf 139103322218715) (lf 3326211)) (node (lf 12147925139) (lf 34088887386144) (lf 1876069) (lf 3211615)) (node (lf 125906229469349) (lf 1794243) (lf 13429788191944845393964) (lf 11275165736)) (node (lf 1925293) (lf 5839151123) (lf 16980549845) (lf 1925293))) (node (node (lf 1140924421) (lf 409638) (lf 53332690034775) (lf 3309861)) (node (lf 1269907) (lf 14295801989) (lf 9003074083391570215076) (lf 3244399)) (node (lf 6912532487) (lf 13758931085) (lf 13503584176538449985582) (lf 15033983072)) (node (lf 12684992677) (lf 9003002018649834406084) (lf 16980599003) (lf 12684992677))) (node (node (lf 1216014783430647814) (lf 8389107771) (lf 15101321431) (lf 3277117)) (node (lf 999903581619536014) (lf 15503909063) (lf 9076843046387410583718) (lf 123154966773776)) (node (lf 216195324652584968) (lf 16040730831) (lf 17248886961) (lf 125358687682646)) (node (lf 11879702695) (lf 9076798002144061571222) (lf 139104127525053) (lf 11879702695))))) (node (node (node (node (lf 155655) (lf 16040452263) (lf 14564384981) (lf 9335178535360133824700)) (node (lf 13892968591) (lf 68723570810925) (lf 14967070935) (lf 3227973)) (node (lf 6509830161) (lf 127008023044231) (lf 57731273498665) (lf 138548129792016)) (node (lf 97318121824421) (lf 16040714383) (lf 1153052362329948336) (lf 139652339056726))) (node (node (lf 4630683653) (lf 11879653521) (lf 53332555817045) (lf 141304359002337)) (node (lf 10403111059) (lf 8523341883) (lf 123710025113761) (lf 3211601)) (node (lf 29139809902597) (lf 1044953874766004360) (lf 909419) (lf 16912449571)) (node (lf 8560118009301034107016) (lf 123709085556881) (lf 2023651) (lf 16912449643))) (node (node (lf 10134560903) (lf 29140413874196) (lf 123709890928845) (lf 3293449)) (node (lf 14295670933) (lf 1728707) (lf 59930162274341) (lf 3309923)) (node (lf 6641602578041397330052) (lf 6241787981) (lf 16980484269) (lf 116560312827956)) (node (lf 1053944579064430754) (lf 14430134419) (lf 17114783975) (lf 1053944579064430754))) (node (node (lf 9731907719) (lf 4228358203) (lf 69825364451415) (lf 3326247)) (node (lf 14698373275) (lf 8412670172895966150788) (lf 56631493189671) (lf 3187075)) (node (lf 783718705347707014) (lf 5436465223) (lf 17114718383) (lf 16913031292)) (node (lf 8707709976289488437388) (lf 9003002018649834291348) (lf 2072701) (lf 8707709976289488437388)))) (node (node (node (lf 1597573) (lf 1450033) (lf 1794139) (lf 69826438225983)) (node (lf 2951695242168969035784) (lf 16980091067) (lf 17114587351) (lf 3162439)) (node (lf 15100813457) (lf 15637995717) (lf 15638257893) (lf 1597603)) (node (lf 128104984289447) (lf 53331750395921) (lf 1007699) (lf 15772418144))) (node (node (lf 13221568645) (lf 3959857203) (lf 68725987057749) (lf 3162371)) (node (lf 5704425491) (lf 139650796044462) (lf 9445746397716005126304) (lf 3342673)) (node (lf 55528894275589) (lf 745551) (lf 1958123) (lf 98967321215016)) (node (lf 483375) (lf 1712273) (lf 2056403) (lf 139654889193596))) (node (node (lf 11208417415) (lf 9002857885867424759972) (lf 15101305037) (lf 3178773)) (node (lf 14429642887) (lf 55531042021381) (lf 486444291670442020) (lf 3342697)) (node (lf 8412526040113556504708) (lf 7315628109) (lf 139104127393965) (lf 126455917625396)) (node (lf 7315267629) (lf 51132995624981) (lf 8523849851) (lf 7315267629))) (node (node (lf 11342585993) (lf 8254906427) (lf 12913288357932668993614) (lf 3260715)) (node (lf 990895282853200012) (lf 56630151012359) (lf 4058752127208773959718) (lf 3342715)) (node (lf 22542605918217) (lf 7449731143) (lf 140203773255855) (lf 125358553464916)) (node (lf 7449485359) (lf 6308946002) (lf 68726792364093) (lf 7449485359)))) (node (node (node (lf 1597587) (lf 3288702993) (lf 6376087635) (lf 69826371108926)) (node (lf 7674638256168252850312) (lf 16980091053) (lf 53332690051153) (lf 3342663)) (node (lf 811043) (lf 15638143173) (lf 15638257833) (lf 14362632278)) (node (lf 101716168319113) (lf 14027448465) (lf 679987) (lf 15301697636))) (node (node (lf 13221666949) (lf 12550840499) (lf 12839492374438441861196) (lf 3252619)) (node (lf 5704687637) (lf 4094042145) (lf 6913040483) (lf 3293533)) (node (lf 99517413531813) (lf 1679555) (lf 68726792429645) (lf 123156577386536)) (node (lf 1433773) (lf 6107603027) (lf 1728691) (lf 1433773))) (node (node (lf 1122313) (lf 9002857885867424645268) (lf 16980353237) (lf 3326235)) (node (lf 2147647496) (lf 15369609413) (lf 9003074085041039229092) (lf 3342701)) (node (lf 6912548903) (lf 15906513101) (lf 69826438291503) (lf 139650057355316)) (node (lf 11879686309) (lf 50583239802900) (lf 8523833403) (lf 11879686309))) (node (node (lf 13758505101) (lf 9224227824150620029082) (lf 15101321435) (lf 3211569)) (node (lf 999887088542466190) (lf 14430101703) (lf 9076870068535266394310) (lf 13087408144)) (node (lf 26940786647049) (lf 4058707078566841466894) (lf 17248936113) (lf 138552693194836)) (node (lf 4228243471) (lf 122610110881991) (lf 68726725247036) (lf 4228243471)))) (node (node (node (lf 2483101701) (lf 11879702697) (lf 16846135515) (lf 9445881521099197104318)) (node (lf 3422724115) (lf 8523341883) (lf 53332622934048) (lf 3260747)) (node (lf 1859747) (lf 972891882010476680) (lf 15638241449) (lf 15435874339)) (node (lf 8560118009301034123428) (lf 15101206733) (lf 2007267) (lf 15435915366))) (node (node (lf 2617319431) (lf 33538661834789) (lf 15101305051) (lf 3350935)) (node (lf 14295408787) (lf 4161142816) (lf 59930162520133) (lf 3277151)) (node (lf 125905424130181) (lf 1925339) (lf 16980484325) (lf 15771959336)) (node (lf 1532079) (lf 14430150867) (lf 16980549813) (lf 1532079))) (node (node (lf 2751537157) (lf 507942) (lf 69825498701915) (lf 3326245)) (node (lf 1532059) (lf 15369543813) (lf 9003074085041038983332) (lf 3285391)) (node (lf 88859811084653856798556166) (lf 15906611405) (lf 17114718439) (lf 15302418532)) (node (lf 11611185293) (lf 8117540287063797563540) (lf 16980598971) (lf 11611185293))) (node (node (lf 9731956871) (lf 68723570860085) (lf 140202833862863) (lf 3309885)) (node (lf 1318945) (lf 14430036103) (lf 9076870068535266164902) (lf 125353990062096)) (node (lf 468400752277372964) (lf 14966972615) (lf 17248690353) (lf 126458199326806)) (node (lf 12819243183) (lf 9076770979996205891734) (lf 9445872513900345131228) (lf 12819243183))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xfb22ecc52b0bb1 0x3423d8c2eb08c2 0x168c12b47b3816e 0x173c30a424d849a) (w 0x1ed61da83ee84af 0x1ede2f8858f07a9 0x1ea3dcc58f0c29 0x1714173407b86ba)) (q (w 0x167430247bb8b86 0x2dc12246058c12 0xfe23dec22d0c13 0x9723dfc5c90916) (w 0x1f0e27887c18b2a 0x136626c859f09bd 0x137e2d585b509f1 0x1f162d485af0c31))) (q (q (w 0xfba3e3c59104b5 0x16841ef47c98b2e 0x16bc1f043df87ce 0x1f2e116825a87cf) (w 0x1f362de85db0bfd 0xff23e7c3b507ad 0x173c2fa47d18b92 0x9540cb82508fa7)) (q (w 0xfec2d48400832f 0x1f5623c82f707f7 0x3243ebc2dd07c5 0x1d5429f874c8fb3) (w 0x1ddc29f876e8fb7 0x1f7e25b84ea8fbb 0x1a6a106c5670419 0x176c30147e18dd2)))) (q (q (q (w 0x1f9615681c68fc7 0xb6c3f3c53f09a9 0x1fae17e83fe8fd3 0x91a3f6c5cf0c21) (w 0x163c30847ef845a 0x12823f9c3ed0fe3 0xb541ee47f588c6 0x1fe62e786128fef)) (q (w 0x10023fdc5db0c01 0x10062e4848f05fe 0x4dc09e8799038d 0xbfc1fd47fd8232) (w 0x200615186148fff 0x1e223f1c6270fc5 0x16ac12848038a0a 0x7dc0f98258900b))) (q (q (w 0x7de16a83de83e7 0x1812403c29b057d 0x16f43a348098a7e 0x1b0c350480b8b7e) (w 0x20360da83330ce2 0x942407c567038d 0x1fca408c0c10472 0x621b8c37106ea)) (q (w 0x18fc339437585fe 0x1ee41f64673836a 0x1fce1da83d88f73 0x180a409c5950999) (w 0x181240ac2950b7e 0x206622c88178a8a 0xb5422a80bf07bd 0x207615182be9037))))) (q (q (q (q (w 0xb6c12a85b707c9 0xdd240fc5c5027a 0x12dc2664375858a 0x208e29a86049043) (w 0x1602412c5d50c29 0x113425448278a7e 0x20ae2cb83d89053 0x12c2338c6710369)) (q (w 0x114440a482d8906 0xf240718422905f 0x151c111858a81c7 0x20ce151825e9063) (w 0xc9a41ac45503ed 0x96241bc38b00ae 0xb6c26d48398546 0x20f62f285b89077))) (q (q (w 0x20fe19987e10db5 0x4840bf48418ab6 0x21162ed86189087 0x19b4423c6e50c69) (w 0xa4c0e348498016 0x211c34e484b851a 0x90a423c3330016 0x1b9434e484d845a)) (q (w 0x21462c684ca909f 0x128a429c46307d9 0x11142114855820e 0x152c26a485781c2) (w 0x216e116825890b3 0xa5e1478297038d 0x3f407b8275055d 0x18f631f863c90bb)))) (q (q (q (w 0x18fe1ea85930991 0x217e1ea82cb09a9 0x2761eb809d01b1 0x216a430c5cf0be1) (w 0x17742dc48638546 0xde42a4834090cb 0xde616285890b06 0x76e2c481db0b01)) (q (w 0x71a433c5810aa2 0xa0c16048698bc6 0x21b61c584a290d7 0x2a437c58f07ad) (w 0xf5a31ac6370c6a 0x35231bc2470b2e 0xf1441e487180c2 0x21d614185f490e7))) (q (q (w 0x17c243bc6730dc5 0x2ac1ed4879869a 0x21f60b081c690f7 0x6d243fc0b70fdd) (w 0x164412248499092 0x21d414180b71103 0x2202442c72f1107 0x6d243ac8750506)) (q (w 0x165412c466d8cda 0x222614d8622910f 0x222e1eb858f0be1 0x35a446c58d0991) (w 0x1a74199488f81fe 0xa4414581c68d3b 0xf542c785f48523 0x224e07084229123)))))) (q (q (q (q (q (w 0x26244ac5e10912 0x77412848978212 0x226e05b82469133 0xf6244ec54d09ad) (w 0x164430a489f8596 0xf52451c8391143 0x18bc00548a5885a 0x14cc434462f8c62)) (q (w 0x21a624486228c63 0x116c24f48a78bc2 0x22ae05580d09153 0x97a456c5db0c35) (w 0xa7c43b48af8536 0x184430a81f90ab6 0x22c6116825c90ef 0xfc4459c59704b9))) (q (q (w 0x22de05980d6916b 0xf7a45cc5910be9 0x118c3a148bb85ca 0xaac31148bd8e6a) (w 0x23061158252917f 0x1f8619987e10d79 0x178c45f48c388e2 0x231610c82c0917f)) (q (w 0xf7a463c47d0955 0x165426548c98596 0x160a466c2471197 0x1d22467c58906ae) (w 0x164c27548d187f2 0x20404b48d387e2 0x10241d5831e91ab 0x23662b681c691af)))) (q (q (q (w 0xfe246dc47907f1 0x13b246ec3c508e6 0x1ba434248df896e 0x93a470c6a70d0b) (w 0x6ee0dd82370296 0x238e2aa85571019 0x12ca472c59309e1 0x12c2473c44d073e)) (q (w 0x11e425848e988fa 0x113c25948eb8732 0x239647283f091db 0x932477c0df04ed) (w 0x59a478c02b005a 0x1802479c203009e 0x12c27e48f58a7e 0x167c2da825291ef))) (q (q (w 0x146c1d5858891f3 0x18f631e800a91f7 0xfea47ec5c709f1 0x172c27e48ff88f6) (w 0x25a480c4bb0a1e 0x514129490380fe 0x226412949058b86 0x241e25b84f09133)) (q (w 0xc92484c0830711 0xf82485c3ab0a2a 0x12ec27b490d8892 0x242e180890a921f) (w 0x188430e85670c61 0xccc42786869223 0x2442489c2d3109f 0x171c2af88bf0fca))))) (q (q (q (q (w 0x17fc2d684dc8fcb 0x71c155861c922b 0x169431049178c62 0x77c0a5461f8c3e) (w 0xcc03d46218062 0x23ce08d88f280f7 0x15c2310c1190c41 0xb1418445718a5e)) (q (w 0xb9e16182e68613 0x1f523ddc2c30f75 0x46c0b347d58812 0x5a608d816882cf) (w 0x52a2a8c52d0aa1 0x4640a3414b8232 0x53608c814c828f 0x5220a7c119029d))) (q (q (w 0x149429e41498232 0x14ee292853a8a7b 0x4c20afc11302bd 0x149c2ae41318222) (w 0x156e293855a8abb 0x4ca25cc5290971 0x44409a41338222 0x10060678400826b)) (q (w 0x227241dc5c11075 0x16ec48a489d8b76 0xde60de8378922b 0xdc20ddc1c30375) (w 0x149c47141c388d2 0x18ee31d800a86e3 0x2a319c6330015 0x19a40da400b8c72)))) (q (q (q (w 0x19a633581b48c73 0xcca0dac66f0369 0x1a6c199466b8d32 0x1a6634f83328cdf) (w 0xcca34dc6a10665 0x1b2425c43338d46 0x12e636384b88d3f 0x1762350c6eb0bb1)) (q (w 0x1bb42ec46a38dde 0x1a3e373868e8bb3 0x1b6235dc6e70d75 0x1b9c31c46c78dce) (w 0x19ae373866a8c73 0x19ea328c6e90ca1 0x1ba4369467b8dd2 0x18ce37486328d93))) (q (q (w 0x19ba334c6e90cd1 0x1b94321466f8dd2 0x196e372865a8c87 0x1a1a331c6e50cc5) (w 0x1b9434946878dca 0x1b3637286cc8d27 0x1a22322c6df0c89 0x1b7c35546898dbe)) (q (w 0x2e36f800a8d57 0x1a620dac6df0369 0x1b0c32346998dbe 0x194e36186528c8f) (w 0x1a2a32ac6c30ca9 0x1b0c34a468b8d86 0x1ab636186ac8d2b 0x1b0235bc6c30d6d))))))) (q (q (q (q (q (q (w 0x1b0c31d46c18d86 0x1a6e361869a8c77 0x197a326c6810c99 0x1a0432b465f8d02) (w 0x199e34086668caf 0x62324c6810c91 0xce400c46818eca 0xb1e16380188673)) (q (w 0x62161c2c30031 0xb1400c46c38ec6 0xb261648018858b 0x6219bc3370031) (w 0x1cc400c433d867a 0x1b663af80188da7 0x6236fc7590031 0x1da400c46e58ece))) (q (q (w 0x1ba63ad80188dcf 0x62375c7610031 0x1d1400c46ed8eba 0x6637b80188ddf) (w 0xd0200bc0170681 0x3c1a046f78e1e 0x4e0098340801f 0x1a021a0c7250ded)) (q (w 0x1c8c36146818e4a 0xb2608f82c88d87 0x12e234fc1170d3d 0x1c2c36944b9822e) (w 0x1b6638e86d88da7 0x1b9236fc7130dbd 0x1cb437346e58e52 0x1ba638b86e88dcf)))) (q (q (q (w 0x1bb2375c7210dd5 0x1c3437746ed8e32 0x6637880188ddf 0x1342378c1291199) (w 0x204c12146f78252 0x8bc424470f8252 0x91409387258462 0xb6c19347318492)) (q (w 0x4a3a2c3ab0a36 0x9123acc47508fe 0x1484192475b845a 0xd34406475d8756) (w 0x132c2668525039e 0x1d862af85828ebf 0xe6425447638a2e 0x13223b3c47f0ecb))) (q (q (w 0x1840c247698596 0x233609482429027 0x96a471c2cb07c9 0x101c1f149198456) (w 0x247601a824e9237 0xb420ddc1bb046e 0x1884078491f8d06 0x132c2c685f09243)) (q (w 0xee41db88469247 0x249609084cc908f 0x17d2415c82b0489 0x176c30e48819102) (w 0x18e433c8288924f 0x8dc0dd82509253 0x24ae0ab84ec8377 0x1b7a412c45f1049))))) (q (q (q (q (w 0x55c46f492d817a 0x23be11b88ee925f 0x106a498c2331091 0x4440bf409d813a) (w 0xf1442b49338226 0x2a242bc5dd090e 0x37411c83c7019a 0x1cc36c8935817a)) (q (w 0x24e605780d0926f 0x35402f805b0c79 0x8d412d493b9272 0x24fe21383d4927b) (w 0x2506213845f093d 0x249a4a1c48f124d 0x165c12d49458b92 0x25262478622928f))) (q (q (w 0xf824a5c5df0c05 0x253e063894d880e 0x25461df85bf08ae 0x1324265812b05a1) (w 0x19ac358843892a7 0x255e0ea892892ab 0x13c24acc4570c0d 0x31c1f0495b82ae)) (q (w 0x257e1af860292bb 0x1fda4b0c2f70f7d 0x164412c496388a6 0x44c08a825c92cb) (w 0x25a60aa825c92cf 0x1eb400780130dcd 0x1cc035809892d7 0x240e033890280e7)))) (q (q (q (w 0x16624b6c4cb0f39 0x132c38d43cd879a 0xff24b7c111022e 0x1ffa4b8c3bf080e) (w 0x10bc25147ff819e 0x14ac2f987a692e7 0xd7c0f349758a4a 0x3c06180f10282)) (q (w 0x37c36c8937038e 0x1fc041808101c2 0x1e6438e80fd01f2 0x17144a74141926a) (w 0x14ac2f841e7877e 0x17d42e888c2926f 0x17c168494f8fa6 0x16624bbc18509a2))) (q (q (w 0x174c2fa49798466 0x25f62e4862292f7 0x184a3ecc5c50fb1 0x185a4bfc1ed03de) (w 0xe424c0c1ed03de 0x14f436a86ad10e2 0x128c24f834906d2 0x161a4c1c1cf020a)) (q (w 0x1aba4c2c6130aa6 0x26261c889879276 0x262e1b482cd10e2 0xe424c6c0ab01ad) (w 0x9324c3c9870432 0x16c06a498f84c6 0x18fc4b7898a9323 0x414251849f1306)))))) (q (q (q (q (q (w 0x19ac368853c9307 0x14940e783491317 0x265602f81809327 0x73c4c5c5251315) (w 0x7ac4b2897e932f 0x156c308496583da 0x13424ccc58d096e 0x19ac352499b804e)) (q (w 0xbf41fc499d8722 0x73c29e499f8b96 0xb4431e868c9343 0x193c05d49a3804e) (w 0x14a44a9464f8c5e 0x1a1436489a1133a 0x21124d2c3910d4e 0x5cc12e49a78c4a))) (q (q (w 0x26ae2ca89a981aa 0x1a1436489a112a6 0x13224d6c3910d4e 0x26b41a283491356) (w 0x128c4c1887106d2 0x132a4c1c105093e 0x18944a249ab8a52 0x26be2ad8612935b)) (q (w 0x97a4d8c59509e1 0x24da4d9c1ed03d6 0x18b44c249378a4a 0x182c2f3820f0562) (w 0x1f4c2f885350b9e 0x128c1c584950b9e 0x26d60e685f6930b 0xb3431f49b78a72)))) (q (q (q (w 0x1ab41c849b98a6e 0x253c13e89bb8ce2 0x25ea4dec369126e 0x26f4251497b84fa) (w 0x157c28a8584937b 0xbcc2ae84ef0e3e 0xe44352868f0d8e 0x45c395896f0a6a)) (q (w 0x8444de81130012 0xda41c589b7041e 0x2643889b90946 0x14dc1a2888d0be1) (w 0xda449b89ba89df 0x1a3e4bd84a309de 0xb44363c8e10721 0x140888117099a))) (q (q (w 0xda44db82110d1e 0x21c408284a309de 0x260c08289850012 0x1c7e090898e800b) (w 0x14438c105093d 0x7bc0f588de800b 0x17c05a80d691c3 0x26de25b84ca9307)) (q (w 0xf5c1ed82cd108d 0xdb41b984ea9377 0x26fe0bb80d4937b 0x1eba4e0c34505a1) (w 0x157c2c449c3891e 0x271e25b84c8938b 0x26524cdc12b1335 0x2656368862f137e))))) (q (q (q (q (w 0x2726197832b0721 0x132c0d5834f1315 0xd3c26849cb8ebe 0x2bc21c49cd8696) (w 0x1a6431a86b5139f 0xefc4a649d18d3a 0x275614a898e93a7 0x10e435a868905a1)) (q (w 0x254c1e984c88d13 0x9542d8860292a7 0x27661a7899693af 0x19bc14f86db135d) (w 0x26dc2c68529101a 0x23024d7c9cd0996 0x35c41c80ab04c6 0x26bc090817702da))) (q (q (w 0x104423289d912de 0x844082800502d6 0x1b5a460c5bf042a 0x276e29289a10ce6) (w 0x277629585270c21 0x26fa4efc4270175 0xa7c41249e1820a 0x21da412c9db13b2)) (q (w 0x209426589b70b1a 0x276c265482593ba 0x185c308829f0b1a 0x20961a3882506d6) (w 0x209408981151071 0x1446084a113c2 0x44e10a8211020a 0x184c2ad84b712a5)))) (q (q (q (w 0x1b6c343829f0bae 0x456337869d101a 0x10b43bb85c513a5 0x5dc06b80ab022a) (w 0x104423289d9135e 0x8541088105084a 0x1852460c7270f4e 0x20924e9c29f0bae)) (q (w 0x2304412c4a113c2 0x41400281130e4e 0x230a089c2150422 0xf4c4d148c18822) (w 0x278e1a784c893b7 0x1a224ebc5bf13ad 0x276c266468987a6 0x26a40688595046a))) (q (q (w 0x9524edc9cd1322 0xbf427b49e5852a 0x27a62af851513cf 0x254a4f5c29513ad) (w 0x277c4d0866f0a52 0x1a9c32886850d92 0x14a44e546518722 0x23064e684111182)) (q (w 0x1b2416889a109a1 0xe4405786a70d0a 0x273446084a10ca2 0x194606a805f01a2) (w 0x1b544ca86b7139d 0xcbc34484d11342 0x34402f81730ca2 0x19464e6899101aa)))))))) (q (q (q (q (q (q (q (w 0xaea364c3af0641 0x18944a148c184f2 0x26fc32849438b92 0x4140898005047a) (w 0x17fa328c2110432 0x16fc31285db0a6a 0x1944393872b12de 0x44e00284250226)) (q (w 0x1194250836b0c21 0x1c9e29289aa8ca3 0x238a395c29f0575 0x13342e283bf018e) (w 0x44608881170e22 0x35208bc88d0be5 0xe41614711820a 0x44408289da911b))) (q (q (w 0x44c4f08425085e 0x79c3b74005800a 0x4462128005085e 0xefc06880ab1299) (w 0x12e41e785988227 0x9ac0b9815701ae 0xa7411982bb04b2 0x18ec10a82110ce2)) (q (w 0x1dbc4c189391322 0x1e6c38d879712a2 0x4460028111020a 0x18ea1e7c0250301) (w 0x26a406a823500be 0x264438d87970ce2 0x9f44a8879a8973 0x1dbc25c829d0576)))) (q (q (q (w 0x12e610a8211020a 0x254633889910c75 0x166430983b708e1 0x9ac0ab869f0ab6) (w 0xa7411982bb04b2 0x24ec4a886c50dc6 0xda425c89831272 0x84410a849f0946)) (q (w 0x12e638d8797020a 0x3c00b80130db1 0x24ee0e789b48e37 0x1600281110971) (w 0x263a088c55f0c45 0x17c0c244b9818e 0x272425049518256 0x11c425049538822))) (q (q (w 0x254c21c8329068e 0x19fc35d86ab0d6e 0x19fe14486790cfa 0x1ade1df84070fd5) (w 0x8d44b7c16f04b9 0x19c4341863b12ee 0x26564a889330c72 0x1dcc39381210971)) (q (w 0x10c42f78285132a 0x1a2225cc27902d6 0x1a1406886a712a6 0x75426889cd12ee) (w 0x12e433f8951024a 0x35415082a300c2 0xafc133823d1322 0x189430144b98582))))) (q (q (q (q (w 0x1a162df867f8bb6 0x75426883d301a1 0x2c33e8289024a 0x12e421789391322) (w 0xafc499826712a2 0x2e002823d0582 0x12e62e4855f09fd 0x35c0c280ab0e3d)) (q (w 0x1a2606383e4830b 0x414005471f877e 0x2486490898e8017 0x612446c1191119) (w 0x484268418582d6 0x2bc31a86a89273 0x16c03089bb0722 0x61413c894e92a7))) (q (q (w 0x26e449b8953129f 0x18fa4bbc3691306 0xa224cac3450692 0x6b435382c10cf6) (w 0x1844a983910366 0x61413c82c0835b 0x26544c1823d035a 0x128c24f836912ee)) (q (w 0x1844c441ad9266 0x128c24f899506d2 0x2c002893301aa 0x254e133825a8cf7) (w 0x19a24bbc4650c29 0xafc4bd82850542 0x1449b89330582 0xda427783910d4e)))) (q (q (q (w 0x18400584a3093e 0xda449b894e8d4f 0x253e25184ef093e 0x1a9e00580050d4e) (w 0x1b1e4e083450d8d 0x1c9c26881f112ad 0x255e133893302fe 0x11c419682a51251)) (q (w 0x1aec35589c90722 0x49414486790cfa 0x99c1b4893312ae 0x9e40c280610d8e) (w 0x254411e82c1057e 0x616251849f06d2 0x2e353800b000a 0x1322196c26704bd))) (q (q (w 0x184a33ec5250a52 0x159442245d78bae 0x1aae2a387fa8d4f 0x2a35dc5bf0526) (w 0xe22005c1050cf6 0x20c1ce85610606 0x1714089467b891a 0x1cc06786d88227)) (q (w 0x50608489350282 0x18c448885770c45 0x1bfc0a082250442 0xe2c22d80d500c2) (w 0x1c7421784a3093e 0xb0415f829b04f2 0x1dbc0a0c5c9020a 0x9e4342879b0226)))))) (q (q (q (q (q (w 0xb122bbc1050582 0xfe400986c7802e 0x110c22a87d912c2 0x5043b783bf080e) (w 0x116c2e487990e3a 0x4142bb8425093e 0x5044d6879a8283 0x15dc212849f08b6)) (q (w 0x1408282bf0536 0xa8c3ce41418016 0x1408282bf0282 0xd243db40058016) (w 0x1b8c2ad400b868a 0x15de349869c8283 0xebc03989030db1 0x188c47984029207))) (q (q (w 0x16b42d9848f1267 0x5ac25c855f09ee 0x14d42c549578b96 0x173c217862d0be2) (w 0x24824c4c4950bce 0x26243cd82950212 0x255c3ce80d70156 0x5ec10c86ff075e)) (q (w 0x44c3b7816b041e 0x140c284879505fa 0xa14424417b8a16 0x255e217849e9093) (w 0x1a1445682031095 0x116c4ab879b0c4a 0x13dc2d685b31266 0x1c740b584b90abe)))) (q (q (q (w 0x1e724c4c5cb0f32 0x5ec4c489a1903a 0xbf428181130ede 0x1428585090f2a) (w 0x24d408489028227 0x142c10782190dfe 0x16cc454893282f7 0x12e42af84f70b5a)) (q (w 0x5ec4d085cb02d6 0xbf42818113084a 0x1428585090f2a 0x17442fa4005820a) (w 0x12d43b483e48227 0x9f431c417b8b66 0xb442c686830be6 0x17c0bb84d10996))) (q (q (w 0x14d406a82150422 0x1c5428a855f0b0a 0xebc10783cb0f02 0x213a3b4c2190df6) (w 0x241c46f82d106de 0x17c0bb8173099a 0x1da43bf84b701aa 0x1da61e5850b0f02)) (q (w 0x54428a855f09f1 0x4844db817f0efe 0x9e42f7898f02f6 0x10a406387690582) (w 0x1714285816b0862 0xaec14d88ac82f7 0x189442582790ace 0x1e0c0bd87850d0a))))) (q (q (q (q (w 0x7e415f417b8e2e 0x1a4c36e855d0422 0x24bc483836f05e6 0x171c3bf899102ae) (w 0x212a3b4c60b0a16 0x1a1431288450ace 0x84410a868e909f 0x22a6285849f0432)) (q (w 0x31c0f88843131d 0x9e414280610d1e 0x22a416082bf129e 0x116c42787850d1f) (w 0x5ac3b4817b093e 0x142c38a87170f06 0x1cae13e872a82f7 0x210e10882150ce1))) (q (q (w 0xa14454c2a51019 0x210c1608903857e 0x10a4328869b0e56 0x2092499c5cf0862) (w 0x209610a82110a16 0x26bc0bb811501ad 0x854108850b132e 0x253e06389d4822b)) (q (w 0x4524c4c9cd0242 0x24cc412841108ca 0x1e144c48115903a 0x1e0438a816b1266) (w 0xa9415f48258a16 0x13bc4c289029267 0x1e0438a87d312f6 0x127c22f84a306d2)))) (q (q (q (w 0x240e002877d0a16 0x13240b685951071 0x264c4d2834509a2 0x117c48181850432) (w 0x209424f84a306d2 0x142c1e5817b0f0e 0x1a120bdc0050efa 0x10bc3c28185852a)) (q (w 0x244278784904b 0x20940d6849f08b6 0x1c5c3c1860b0ed2 0x5ec3b5877d0a16) (w 0x10b408a4825800a 0x267208ac7810e2a 0x128c4ca821906d2 0x250408a81ad093e))) (q (q (w 0x5ec3b588250f0e 0x143be850b0f02 0x1c540b5868e822b 0x1dfa0bdc50b093e) (w 0x21142a9855f125e 0x1e143b486250a16 0x127c22d817b0d1f 0x143be8115084a)) (q (w 0x1da631286ba82f7 0x1dac0d680090d1d 0x127c22d860b02f6 0x1df42858115084a) (w 0x115c3c24009800a 0x6b44ca898682f7 0x1e1c481817b0ed6 0x127c25183690012))))))) (q (q (q (q (q (q (w 0x142c38a8115084a 0x1ba2002c0050efa 0x1e0c00b800f0026 0x1608280048013) (w 0x157c20185b309ed 0x11c208ac51505fa 0x16b431141ad8d8a 0x45427b88f308e3)) (q (w 0xbf42e5855f0972 0x12e64e9880c822b 0x181a347c3b707a9 0x164440047158bbe) (w 0x145408a482584b6 0x24bc1b784f0822b 0x213e0ab84b70a0e 0x23ce20383bf133d))) (q (q (w 0xc92481c69705e5 0x261e28a898585fa 0x2514422820b122d 0x158c27f46bb8d76) (w 0x212c2a386009313 0x4c4464993838e 0x18642d684f6933f 0x269615689109343)) (q (w 0x26a6232845f0d35 0x26ae232845f0d39 0x25aa49fc3b7127d 0x1de24b5c7ad002e) (w 0xe3c25149af891e 0x47408c824e936b 0x100c2d984fc937f 0xbdc17f86c69383)))) (q (q (q (w 0x272606082c48d8f 0x17c23ecc3bf0fb1 0xa1416049cb8ba2 0xbdc24683f8939f) (w 0x2096151882493ab 0x13f427b820702cd 0xc94017831c93b7 0x277e173831c805f)) (q (w 0x9424f0c0c107c5 0xf1c163491d923a 0x71c155861a93db 0x27be11282210c62) (w 0x1f32433c56510cd 0x2524f8c54508a6 0x186a4f9c2210102 0x9424fac567055a))) (q (q (w 0x16224fbc0c70522 0x26cc15f49ef93de 0x27ee063825493f3 0x27f615088e1057d) (w 0x27fe012865b0261 0x22fc111821f038d 0x26f42504a018b0a 0x28062af8a00937b)) (q (w 0x14ec169868b0da9 0xf5c0ea80271407 0x14dc16687b6940b 0xa840ad82588f6f) (w 0x28260ae825c940f 0xbca505c6710c76 0x13aa506c4eb02ba 0x26f4507c36b06ce))))) (q (q (q (q (w 0x280628b8a00937b 0x1612508c6db0ab9 0x285628b8a138abe 0x13c250bc2170581) (w 0xfe2177c2ef02ba 0x74c0984a19890a 0x157c28a84f69437 0x27a62e489e8943b)) (q (w 0x287e16780b507b5 0x1634311855309d9 0x17ca510c5f50b9a 0xb6c0a54a238506) (w 0x289e15182ba944b 0x28a624083930961 0x3e407b82090111 0x3de31585fe8113))) (q (q (w 0x200207cc53f0bfd 0x12447b420988b6 0x28ae2a0858a91ef 0x5c009800f0da5) (w 0x289616e8a24945b 0x28be317868305a5 0xf92518c0750131 0x50c26b4a338782)) (q (w 0x12ec26b4a358a86 0x28e61d983ee946f 0xf7a51dc0bd0da5 0x2dc1eb4a3d944a) (w 0x70e0e18376947f 0xf721bbc3bf07b9 0x28f2520c40b05b6 0x11243024a3d8816)))) (q (q (q (w 0x241606189049487 0x127a51dc0c31475 0xb02522c42908ba 0x24c2523c2851276) (w 0x97c12d893d02b6 0x10241d584b09263 0x104420b83d69493 0x292e05b83d8882f)) (q (w 0xf82526c4bb0b71 0x34201bc3dd006e 0x8b42cc4a4f820a 0x294e2b3861e94a3) (w 0x29561d584090951 0x295e06282dd07bd 0x12ba52cc13d04a9 0x29763158a5b8762))) (q (q (w 0x13da088c5c70221 0x171c2b58a5f85f2 0x171c2af861894c3 0x2996135897894c7) (w 0x2802533c5cb13cd 0x11fc30f4a018b8e 0x172c1ff4a698aca 0x170416d83e294d7)) (q (w 0x29be0f0814694db 0xf923f5c5cb0fd5 0x14444ed44d389a6 0x29ce241861e94e3) (w 0x29d62b284910c3d 0x277a4acc5bd12b1 0xeac25549df805e 0x176c4174a778216)))))) (q (q (q (q (q (w 0x29ee25d883a94f3 0x17fa53ec5bd1219 0x27d253fc4250a8a 0xd641f14a818bb6) (w 0x86415f4a8387c2 0x2a1e2e78800950b 0xff2544c10d0961 0xfea028c3f900a2)) (q (w 0xa0c3de4305860a 0x2a3629f84d69517 0x1622547c10b0959 0x118c5434a91844e) (w 0x2a561df891a9527 0x101c4b1c5bd12c5 0x54412f4a97877e 0x2a6e1ca83269533))) (q (q (w 0x100a54ec48d0ffd 0x16ec07c4a9f85fe 0x11f420487fe81f3 0x2a8e1cf84aa9543) (w 0x12ba552c47b1491 0x8042c04aa78756 0x2aae03080d69553 0xf82556c47b0951)) (q (w 0x7fc2c34aaf8786 0x2ace1e18a6c9563 0x12aa55ac4bb09b5 0x16ec47a4ab78902) (w 0x2ae615182b891eb 0x13fa55dc2f90639 0x12aa55ec5cb05fa 0x2b062278abf8216)))) (q (q (q (w 0x8b4561c2a304b5 0x2a262418a88958b 0x262563c2830485 0x2022564c3a900ee) (w 0xa5447a4acb852a 0xe542c44acd8bb6 0x2a063128a80959f 0x189435d4ad18b92)) (q (w 0x35c41b84a28d77 0x2b4e22b83dc906f 0xe5428d82db0639 0x48426c4ad585ee) (w 0x2b662b4858295af 0xf5256dc16709f1 0xc0427b4add885e 0xdde16d837695bf))) (q (q (w 0x16cc26d8a6f09a9 0xeac1934a6f8b42 0x2b8e403862295c3 0x2022572c29b0571) (w 0x18942ff4ae78c56 0x2ba62dd85db0a7e 0x12aa575c1f50ab9 0x10943034aed88b6)) (q (w 0x2bc623d861895df 0x51a353c47f0d4d 0xa0c15d41df83be 0xcd41cc886695e7) (w 0x1f2412e48678c52 0x3c00b86de95eb 0x23ba57bc7750026 0x18c414888ef8556))))) (q (q (q (q (w 0x2be61128221038e 0xfec1fe830713d9 0x87c2c149ed8b96 0x2bee30282970ac6) (w 0xc2257ec3b507e1 0xc7419383810096 0x2bfe2e384f68703 0x2c061a784110665)) (q (w 0x13fa35bc5cb0d6d 0x22a2581c55f0b8e 0xe40a348a9854e 0xe5e1cb8908960b) (w 0x1c560e382970e29 0x242605880b90c79 0x4a583c42f1121 0x96a584c393073e))) (q (q (w 0x9c40e34b0b8f92 0x78e30185ff03c6 0xdda392c7250489 0xf1450c43778b82) (w 0x111c3fb4a198b92 0x2c3620c86a28fef 0xa1c12181d30bed 0x97402283f0961f)) (q (w 0x1f6620387d89623 0xfba589c1030941 0x2c5e3118b1588b6 0x240258cc5350995) (w 0x2bbc1ea490185fa 0xfba58ec3b51637 0x12ec4f447f18fe2 0xefc2038a6c963f)))) (q (q (q (w 0x157c2e388ac9643 0x2c9613c86069647 0x187a4f3c4bb13cd 0x1f3a593c55308b6) (w 0x5844c44b29885e 0x170416d83e49313 0x2b3e2b28ace9657 0x180a411c2791045)) (q (w 0x2322596c27908ae 0x87446a48c98156 0x10e61a38438965f 0x12ca598c46310e1) (w 0x214a599c3ab0816 0x2cd632883670b1e 0xb0259bc38b0941 0x14144834b39820a))) (q (q (w 0x15141d2858a9677 0xefc2de894c967b 0x243259fc457129b 0x24361df85bd080a) (w 0x1ca5a0c0ab0fdd 0x2c8a5a1c10f075a 0x101c1bb4b238c4a 0x1d16205874486ef)) (q (w 0x1c7a3b3c6290ecd 0x1704520471f8b8a 0x2b363128acc9483 0x2c0256ac40715a9) (w 0x145c4c44b018a4a 0x2d1628289b69313 0x219a3dbc4330f6d 0xa8c45148678676))))))))) (q (q (q (q (q (q (q (q (w 0x27de2e289f6968f 0x20824c9c5bf1325 0x145c57d4b498a0e 0x13ec2d384fe95f7) (w 0x13fe283892e89f7 0x2652497c4331371 0xd1c2774995868e 0x2e219800a89df)) (q (w 0x1e5235dc5c90d75 0x1c024dcc5090a16 0x1fba5a5c6ff0a0a 0x10b41994b4d8252) (w 0x4a42664b4f884e 0x11445654b51896e 0x275c2d784d296a7 0xa5422b86030c0a))) (q (q (w 0x5c4cf44d3818e 0xc542c48569133f 0xd6c0a581990322 0xf9412881c70072) (w 0x177408c81e107c2 0x14cc2d785b10bbe 0xa5440a89d70c0a 0x6662de8457018e)) (q (w 0x22c25a8c50516a1 0x1b742ae4b5582ae 0x28be4b38a2e96af 0x296a5acc6271089) (w 0x55c12e4a5b8c52 0x1774222881496b7 0x2d7e35686d496bb 0xfc25b0c35b0c09)))) (q (q (q (w 0x221c2764b63877a 0x2d960f781ed110f 0x181238dc7990e35 0x12a2149c5470526) (w 0x1d0a5b3c3ab0816 0x1af42364b698a16 0x2db63d58b6b8cde 0x27225b7c4250945)) (q (w 0xc341f040c98192 0x100a4e4c0c907ca 0x9725b8c5c9078a 0x21e41ea4b73846a) (w 0x9c4244b758866 0x259c1eb83d50bea 0x2dde0e581349093 0x236209ac6590269))) (q (q (w 0x23662e385010a5e 0x133426481d30a79 0x5c00c4b798b26 0x2dee3828013001e) (w 0x100a5bec4510c0d 0x12ba5bfc5c908f6 0x17d25c0c3a5089e 0x40450b4b83850a)) (q (w 0x11c02583fa970b 0x172c17e88dc8097 0x2e1e3e3861291bb 0x20325c4c69705e9) (w 0x2e2e4b3846708d2 0x2e362cf85b307c9 0xd1e2508347093d 0x21da31fc5050c7d))))) (q (q (q (q (w 0x259c1b8487792ce 0x1cc64b3873086e3 0x18ba3afc9670ebd 0x259c319462f92ce) (w 0x211e4b388468c67 0x18d231ec9670c79 0x259c31d463592ce 0x19c64b386708c77)) (q (w 0x19b2339c9670ce5 0x259c31c466d92ce 0x19a64b386688c73 0x26ea0dac9670369) (w 0x259c25c49bb92ce 0x20364b3880c8973 0x24a2421c9671085 0x259c4e8492992ce))) (q (q (w 0x193e4b3864e93a3 0x282a4d1c9671345 0x259c4984a0b92ce 0x22a64b388a89263) (w 0x2422392c9670e49 0x2fc369490992ce 0x18ec332815e92cf 0x10e434c86b4971f)) (q (w 0x1df453d877e8d6b 0x279e28889e694f7 0x1b725c8c63b0ce1 0x85c4064b938c6a) (w 0x15c42c24b95933a 0x7840eb8584972f 0x18c31786409733 0x4cc31d865c8c83)))) (q (q (q (w 0x3c00986ec9737 0x16025cec78f002e 0xcca5cfc5450742 0xa744214ba18c7a) (w 0x13b25d1c2bb0582 0x55c5d2c25d0b2a 0x2d861ac8b60974f 0x174c2e885371019)) (q (w 0x21f25d4c5f50bee 0x2eae27d887d8236 0x2eb633586b10869 0x90c12280251735) (w 0x2ebe09682429737 0x2ec6230845d0d39 0x18120f7c1ef0ab5 0x10bc1eb455b88a2))) (q (q (w 0x2ed623182569767 0x13e25dbc29b0f95 0x24641274bb98a1e 0x14c42978ade9777) (w 0x1a7434982f495bf 0x14cc2df8600977b 0x55c12c4bbf8a5a 0x2f0e0ab81829783)) (q (w 0x13525e0c22d1781 0x14c429682db0b82 0x2f1e28d84d4978b 0x97a5e4c15715e9) (w 0x171c30d4bcb8c1e 0x2f3e17484fa979b 0x1d4a5e8c3bd0c9d 0x18f45c44bd3800a)))))) (q (q (q (q (q (w 0x2f564ac87a89713 0x22d256fcadf02cd 0x13e427b815105d2 0x14c4533878317af) (w 0x2c1426a4bd98a5e 0x2b7c27c4b0589ae 0x16e42e2877495bf 0x14c429983b3076a)) (q (w 0x2f7617e878297b7 0x704297853115bd 0x2f8657e877497bf 0x116c07f84ab0896) (w 0x1e0c1518a87057e 0x83c1748bdf0b96 0x18a43d6862b0f52 0x14bc29683b10b02))) (q (q (w 0x2f7e0e081bd0452 0xafc22d80ff10b9 0xa8c543804f009a 0x1ea410784fb02ce) (w 0x160431487ad0c56 0x8a4297852d0762 0x2f8242ec1c1037a 0x2f7c5ee82e90816)) (q (w 0x42407e485d90ba 0x59c249804f009a 0x13ec57f85cb055e 0xcec0e2852f09ee) (w 0x8a442e8531067e 0x209207ec1c1037a 0x21743c782af88c6 0xc1c56d433b8f5a)))) (q (q (q (w 0x14bc19d87830b96 0x3f607e85310382 0x14bc07e85c715bd 0x3f628a81c10a62) (w 0x207219dc5c715c5 0xcec3d6433f841e 0x14bc1078533067e 0x135a19dc78f020a)) (q (w 0x7140e087990ffa 0xafa19fc5310a5a 0x2f43404493820a 0xae413c824d0186) (w 0x14cc2e386230536 0x6340b1820f0a5e 0x1eb20c3c0fd030e 0x61e0a881871066))) (q (q (w 0xa8c0c6c94707e1 0x172c17487ad0f06 0x61c27c84fb0b8e 0x2df20c3c5310a5e) (w 0x5443d484f90b36 0xae442d82790506 0x14c4296852f0a66 0x171c31147fd841e)) (q (w 0x14cc14d82a30f5a 0x1ff43a9485d8a5e 0x145442e833b030e 0x1eb415187b8830f) (w 0x145c07e433b8b8e 0x1ff65a387ac8f73 0x1ee629787b909f5 0x5440c78aff0ff9))))) (q (q (q (q (w 0x3f4298852f0f72 0x2f6207ec18708b6 0x63e07e851509ea 0x1e0c0c7833b09f1) (w 0x3f4174851505fa 0x14c4297818708b6 0x61e1408bae81fb 0x63e08382270e09)) (q (w 0xcee11381010e09 0x83c15184f5857e 0x9440c882548f73 0x9e415980d10156) (w 0x1ff419d82c08ffb 0x13d42cd85ab041e 0xa0c5ea433b841e 0x2176296853304f2))) (q (q (w 0x1a8423684991751 0xfbc2cc82eb0832 0x57431a83bd07e2 0x6d433684b704ba) (w 0x4bc29186690d7a 0xb04121829d025a 0x8b4503820f0572 0x18d24a3c0fd0f42)) (q (w 0x1f3c1ea80270162 0x181c1da84251622 0x217433687a90eea 0x9e4140828304f6) (w 0x14b42918533128e 0x3f43d0822d140e 0x1ea458e877495b7 0x90c13c828310ba)))) (q (q (q (w 0x135c26a81210596 0x1d4c1168adb0f32 0x1eb42e487830676 0x14b4299859b0f72) (w 0x484426433b8a62 0x3c4113807a8f73 0x224441584250156 0xb2c3ba87a90532)) (q (w 0x135c26c85c10b76 0x6f416080ff0f72 0x83c298852d038a 0x2dc1ed407b847a) (w 0x181c1658425038b 0x1ea43ba85bb09aa 0x1ec13c828310ba 0x1ee298852d0a66))) (q (q (w 0x293c42e80b70ee9 0xa0c3d48b7d0f1e 0xa6629982790a5a 0x1ee62048a4f0f1d) (w 0x3f43d081051379 0x2b8e1db898a95b7 0x2b8c56d862b0f1d 0xf6c212834f0c0a)) (q (w 0x1334264824107b2 0x1e8425b85050a5a 0x1ea4140827901fa 0x90642e87750506) (w 0x2b6e228862b0c09 0xdc42754ae38a5a 0xc74083894105d2 0x18942bf87050f5a))))))) (q (q (q (q (q (q (w 0x14142968605044e 0xb2c07e87a1096e 0xe2c42a457f859a 0x14bc11385810e0a) (w 0x15fc21285fb0a5a 0x15fc05b87b88aff 0xa641208ae30f1e 0x9ec42e87a90eea)) (q (w 0x1e6413c82810506 0x25243d6424180f6 0xa6c29785330546 0x15fe55c87ac8533) (w 0x83c12082990571 0x120c31142418676 0x14cc14d82a30f5a 0x2b6c3d445fb8a5e))) (q (q (w 0x17ec15c82790506 0x2c5a2fdc20f0a5a 0x1ee61da852f0a66 0x1e3c107818f057d) (w 0x1ee43ba418f8bf6 0xa6c15187ad10ba 0x90419d8783031e 0x1e0c0c782a3128e)) (q (w 0xcec03d87990482 0x120c59c878e80f7 0x14bc2998623041e 0x15fc1078ae50676) (w 0x170c19f418f841e 0x155c5c542418f32 0x173c15188010ff2 0xcfe07e87a10a46)))) (q (q (q (w 0xbac217842b08d9 0x166411a83f11092 0x1e840ae815b0a46 0xb3c098457f81fa) (w 0x17ac2f6863f0996 0x19a432d86bd0afe 0x148c12f815b0cda 0x3f43d08505096e)) (q (w 0x5ac585827d050a 0x120c4ab878e8aff 0xa6c159862308b6 0x1eb429785330afe) (w 0xa1413e892f067e 0x17145ed87a90eea 0x14143a985a30b7e 0x13d219fc0fd0f42))) (q (q (w 0x4c22bfc20f0ffa 0x27fc068463f804a 0x96c14e82b30cda 0x1ee60b5852303a2) (w 0x116c24184a10f1d 0xa8c15987ad0c46 0x1ff629785330536 0x63c19f89190afd)) (q (w 0x1ec3a987830482 0xeec1f648558676 0xc8434d845b05d2 0x1eb41c58a0f0c46) (w 0xa7415187fd0ce2 0xd340ea88550536 0x1ee426684cb0596 0x12dc291852f0a66))))) (q (q (q (q (w 0xcfc2bf822b140e 0x1e841208505031e 0xcec03d875301fa 0x1a434047b98f06) (w 0x8e43dc819b11e2 0x63c19f82790afe 0x1d4c19d87830482 0x754265407b80f6)) (q (w 0xa6427a418f83a2 0x1ee03d833b041e 0xa6415185c90f59 0x14145e287988337) (w 0x14cc2e48af08533 0x26c441c433b8a5e 0x55c419457f82ae 0x1ec3fec73f0f73))) (q (q (w 0x160242ac0fd0f42 0x14b429783b10c52 0x83c0cd849291e3 0x239617888e48337) (w 0x19b408281d10581 0xa7415088e50c6a 0x66c3c18b730926 0x3f43d0820f0a46)) (q (w 0x5fc0c1819b803e 0x1e8439f8509041e 0x1eb4478878f01fa 0x6f403d822910aa) (w 0x3f43d081570382 0x5fa03dc07b0e7e 0x83c0ab8bc30336 0x1ec28180fd0f42)))) (q (q (q (w 0x1cfc290807a8337 0x196c336419b8336 0x17c2114c131037b 0x1ea32dc5d10856) (w 0xa6c53948558afa 0x1ea48cc52f11e3 0x55c12f49478a36 0x246407e87a11293)) (q (w 0x166c19f49b18e7e 0x9e414187531776 0x65448c820f0572 0x1e0c03d89b1033a) (w 0x66c3c788550676 0x1d4a03dc9470f32 0x18045df859b0bf6 0x14b429982b904f2))) (q (q (w 0x1e3c42a8919041e 0x1ee03d87a90336 0x83c4a484f50e7d 0x1eb415180fd0f42) (w 0x19cc371407b80f6 0x1d720cac55d01fb 0x484121419b8816 0xcee2178882833b)) (q (w 0x92219fc5cf0be5 0x118c24e44f58242 0x180605b882a8bf7 0x3523aec5210b05) (w 0x246603088558206 0x2b450549478e0a 0x251c39f49b18166 0x161c2c18521075e)))))) (q (q (q (q (q (w 0x1e3c03d852d0a5e 0x14bc2c383ab128f 0xfca4ffc07b0a5a 0x286c2644a0f88c6) (w 0x1fc3404adb899a 0x8bc12146818136 0x2b96119825895c7 0x2bc623285550c21)) (q (w 0x112c23e84050955 0x2c7632e8130962f 0x1b425bec42b0d1d 0xa6c5794ba98c72) (w 0x17240f386230ea6 0x286a299c52f0a66 0x18f426684c9015a 0x34400e805905a2))) (q (q (w 0x1a7432e868701aa 0x12dc4de869b0666 0x1dd414c8bc50f32 0x128c214842f0862) (w 0x2f6250dc1050a46 0x1c1450d87a10b8e 0xeac1d7878f0c5a 0x5ac29085850716)) (q (w 0x179c03d852d0a5e 0x8640308bc29437 0x1a0431e4baf8a12 0x15c02f805b012e) (w 0x1cc06a868180f6 0x2ebc38283af0212 0x14cc3c184610666 0x10bc218845b0eea)))) (q (q (q (w 0x128c25084250852 0x14ce082807b0a46 0x17d422e828317a5 0x26742e88429093e) (w 0x13bc4de871100c2 0x161428d8799096e 0x14bc28485330716 0x41403d852d0a46)) (q (w 0x171c28a8ade8a67 0x125431685330f42 0x179c29881c10a5e 0x13320e0ca1b0e7e) (w 0x2cea095c12b059e 0x1e820acc15905e2 0x16143d685150ffa 0x7043c783ab0c52))) (q (q (w 0x1ec296852f1436 0x1cc34041c193fe 0x1c141c886af0212 0x12841a380d500c2) (w 0x1e6425b89bd08c6 0x161428a87a10a36 0x414296852f00f6 0x1dd442e8a268a67)) (q (w 0x14cc00287530f66 0x14b429785850a36 0x18943d6873f00f6 0x1ea4315878f020a) (w 0xd444e845338382 0x60c06b80430046 0x864030808d011e 0x1284382841108ca))))) (q (q (q (q (w 0x14cc1c583af0946 0x18943d6873f0a46 0x1ea4315878f020a 0x1fd43c140438382) (w 0x16143d0838b14ce 0x14bc02185030a12 0x1cfc03d85310a5a 0x1e3c08286250f5a)) (q (w 0x10e0e087a90c56 0x14bc02183ab0b0d 0x10c4a3807b0a5a 0x148c4e880d08087) (w 0x1e62046c4650822 0xd3c3ba8bc5138e 0x164046842d0696 0x299c3d080d500ba))) (q (q (w 0x128438284630f06 0x16141c583af0946 0x14c4296852f0a42 0x41431287ad00f6) (w 0x2363d4862b0f1e 0x211c484891307b1 0x1dd43a9842d169e 0x1e8428282990482)) (q (w 0x299c382805d00b2 0x14c429183af01aa 0x14bc03d85030b0a 0x119423187830a5a) (w 0xe2c25184a10822 0x41404685030b0a 0x189431587ad0f1e 0x1ea403d852d0a5e)))) (q (q (q (w 0x14bc0e080430eba 0x231a021c07b0a5a 0x172c4f3407b8812 0x23e1d684aa811b) (w 0x55431a41c18816 0xd3c25142418cda 0x174420885f08533 0x174c13f85f286a3)) (q (w 0x14b60828af28a47 0x22d2297c40b0955 0x18a298c041007e 0x36a299cbb10c86) (w 0x8d4051c0a304da 0xccc32b863d127a 0x57c334866081b7 0xa9414f867084db))) (q (q (w 0x1abe1da8b748d03 0x90a382c0c51175 0x1d4e5cd873f8396 0x26d23aec45d1019) (w 0x5b442d47758862 0x57447247838572 0x7c40fc84ec8f1f 0x216c0b6824283f3)) (q (w 0x6820b6c22d0572 0x41c54247998a42 0x1ea62dd84d68f43 0x1eb614d815110b5) (w 0x34a0a7c14f0341 0x1140c147f580b6 0x189c49347fd8082 0x18f417883f090bb)))))))) (q (q (q (q (q (q (q (w 0xb4c208868e9177 0xf52463c68d0666 0x27aa472c2cd13c6 0x13b24a3c62b08a2) (w 0x97415185950aba 0x22ec0ab86e304be 0x278e20a8598936b 0xfb44f3c36f0fd9)) (q (w 0x120451649eb88d2 0xa545ae8aa71032 0x27fe021810b0c56 0x25c1c1807f0611) (w 0xeac20643098642 0x10da1c1c3230642 0x434259432f865e 0xccc3248062886f))) (q (q (w 0x286e2418a5a8967 0x1ff631e87fd07e1 0x128a089c42b0225 0x11444904a2d932a) (w 0x18a44f74a85852a 0x10c1d585150abe 0x2a160858a8493df 0x2e8256fc5390be5)) (q (w 0x55c27f8b730a4e 0x5bc393866e95e7 0x2e2417a8b730d22 0xd2c167853115e6) (w 0xf5c1ec80d3082e 0x1ed41da83f106da 0xa841518b5695e7 0x5644a484ff0c6a)))) (q (q (q (w 0x2d5e1b68b8882b3 0x60a5d7c0af016a 0x55402d825f056a 0x2bc0ac8baf1322) (w 0xfc41b68af3016a 0x12ca0acc7b5076a 0xd2c16781010a62 0xf6406880d3082e)) (q (w 0xed41f8836d07ae 0xa8449844b38f6a 0x1d044248b83175f 0x1cdc2cc8a850466) (w 0xccc5d884110832 0xbc445d88e50c6a 0xfc41b684bd096e 0x2d405587b5076a))) (q (q (w 0x56439e84b3015e 0xed45ab83f0950b 0x12cc05780b50f6a 0x12ce54281590e7a) (w 0x1bcc3a185c713dd 0x41408082a30e6e 0x14c402280d504be 0x1c2c542873b0966)) (q (w 0x12ce1da83f102b2 0xed41eb849901a1 0xfc4022818093df 0x14c406d4a8580b6) (w 0x34c20b834b059e 0xfc41b683d707b2 0x184206dc7b5076a 0x2d4a5abc6070b9a))))) (q (q (q (q (w 0x2d4e3ce87930c56 0xc825ddc5d30be5 0x1e3438183ad0a36 0x18424c89130f2e) (w 0xba41b6805700be 0xd2c1f880d301a2 0xf5c1ec84170596 0x1c0e3da84b3076a)) (q (w 0x2d3c1ea83450945 0x18f45bb8a84977f 0x166232fc65f0ffa 0x5545c447fd89ce) (w 0x2dde15187b904be 0xfc41b6841108da 0x2bc32f86c50f6a 0x8f42598703016a))) (q (q (w 0xa8c3094bc5876a 0x2f56295852717a7 0x26440d889b51711 0x197c5e28499169e) (w 0x12cc38180b5015e 0xed41f8836d047a 0xcac46349b58f6a 0x2dda5e2c46d118f)) (q (w 0x2dde1da83f106da 0x2ddc2368331118d 0x1b143da83f106da 0x1c0c05a80af0cbe) (w 0x231e1da823d0966 0x414251834505a5 0x2bc32f868d118e 0x8f42598703016a)))) (q (q (q (w 0x1a361da89b507aa 0x244a381c021145d 0xfc4069836d0042 0x26d601080d6918f) (w 0x2dde3da8417118d 0xf641a5873d0966 0x2f6634683b507ae 0xf5c1ec834b16ed)) (q (w 0x27fc3a04b77876a 0x171c53849ff8866 0x119c39d87430976 0x28bc489803d05e2) (w 0xdb417487390e7a 0x2f6e274825e94e3 0x11b41518bdd970e 0xdb43198b890d7a))) (q (q (w 0xa8c2e3874297bf 0x97c25d851113b6 0xf417880450e76 0x1ce4538832b17be) (w 0xed41f882e90f6a 0x2f6405780b50966 0x20cc23644b38d1a 0xccc35f863d008a)) (q (w 0xfc41b6873d0d32 0xf5421289ff0822 0x2bc05a87370966 0x1a341da87b517b2) (w 0x1a665df83328967 0x117406a80410c7a 0x2d439e84b3020a 0xfc41b68bd9015e)))))) (q (q (q (q (q (w 0x12ce34687b5076a 0x231a346c5ef0491 0x8c42cc46bf8ea2 0x2ddc381852b0a52) (w 0x105c3fa86bf01a6 0xed41eb83d90696 0x1afe3da84b315e6 0x1ee412f815505e9)) (q (w 0xfc41b686970546 0x1d445e24697876a 0xfc41b686970d8a 0x2bc05b81590cbe) (w 0x1afc25987b5076a 0x1a5e1b683f082b3 0x56405a805f01a5 0x1afe16688a482b3))) (q (q (w 0x2ec431a805b0e21 0x1d444f780af016a 0x1afe1da86bf0f6a 0xd143fac1050945) (w 0x197c1998b4f07aa 0x27bc05a80af0d7e 0x117423083b50ea2 0x197e0ac84b30f6a)) (q (w 0x2dc1eb84990f65 0xed40ac87b50cbe 0xa04096824882b3 0x2dc39e80da8cbf) (w 0x2ddc0ac84b30e5e 0x56439780b70e7a 0xa1456f44b38966 0x20ce3138a788d7f)))) (q (q (q (w 0x171c2b682ad1159 0x22b63148aa6914b 0x1454463c3ab0639 0x157c241884493ff) (w 0x146c2c54a718b8e 0x9f45dd4adf8a7e 0x197434582d295e7 0x2056312881485a7)) (q (w 0x18144eb85351271 0xf3e00e83ce9273 0x24e24ebc627105d 0x1e4c5a982950c56) (w 0x286e0878a1a9273 0x2d4e29585290b31 0x1525ddc5151605 0x12ec57f4bbf80fe))) (q (q (w 0x1a725e2c50f0abe 0x1e225ecc4330856 0x146c26c4be188a2 0x9fc5714be38a7e) (w 0xcbe194832e95c7 0x2f9620a826b0d45 0x13762dd85fd09b9 0x9645f3c26f0b31)) (q (w 0x2fae2c885f097d3 0x1d5c3a68ae90ea9 0x2fbe5dd87a297db 0x202413c84f51229) (w 0x9c440744f58a7e 0x7742d38911108a 0x146c5f184d50232 0x176c47a853f0b76))))) (q (q (q (q (w 0x2a9a407c6250086 0xc40ef49118216 0x77e2af8bcc8063 0x24562fb834d0a75) (w 0x171c25d855f1771 0x13ce0ab84f2954f 0x2ee6312862b0f25 0x175a5e6c62b0e95)) (q (w 0x9c4894bf18d02 0x2fd62d684d497e7 0x2fde2e3856d16b1 0x13ea5fcc50f09a9) (w 0x55c17a4bfb8a1e 0x2fe625d8bf897fb 0x1d343a787db0b76 0x71e02181c697ff))) (q (q (w 0xa4214bc043052d 0x10c3f242918086 0x212e021884a8fcb 0x3a48bc043122d) (w 0x10c009400f8086 0x5e02180168027 0x1aea3acc0430eb1 0x10c4c946bb8086)) (q (w 0x27de02189f69327 0x1b1a500c0431401 0x10c0f146c78086 0x2bee0218afa83c7) (w 0x2c2257cc04315f1 0x10c38a4b098086 0x267e021899e8e2b 0x21f25d5c0431755)))) (q (q (q (w 0x1a5417a40438086 0x2fa61198be890fb 0x2ef2600c9370f4d 0x2a9c3c54bbd86da) (w 0x174e2e989789807 0x19c24bcc00f0ddd 0x2a9c3d14c058542 0xb02603c15102ae)) (q (w 0x5c3724b25964a 0xe4c584800f1813 0xe4c4b54b09873e 0x4c3754c0b873e) (w 0x612606c00f002e 0x5ac0ac4c0f884a 0x28fe51f875682b3 0x2424608c22d1621))) (q (q (w 0x5c00989789827 0x4e42a184d8982b 0x5c3694c178a3a 0x27d448b4c19801e) (w 0x294e1568a529837 0xab40e34c1d9096 0x20162cd8804983f 0x18d2609c3b51825)) (q (w 0x308605780d50a62 0x19c2611c2a113f1 0x2ec2612c97b148e 0x9c1a2849b1842) (w 0x1f3c3fa83b507aa 0x30966118c249843 0x1f1a613c2830bed 0xd3435785f70566))))))) (q (q (q (q (q (q (w 0x90a614c3b507aa 0x2ebc5c44c2b8b22 0x2e0c4bd85311092 0xc82424c3b507e2) (w 0x15c5848baf8a42 0xfc417482cb01aa 0x2c240378bae985b 0x1c1c1f882e90596)) (q (w 0xf543c88c2d0202 0x19cc34f4b09876a 0x166415084bf09ce 0x12fe04f893d16e6) (w 0x11b461486c11849 0x2e225d7c32b0652 0xacc12f80451262 0x1a5a424c84901aa))) (q (q (w 0x12fc4244931876a 0xd440898b8307e2 0x30844988b6b0832 0x1f3c1da83d5004e) (w 0x16d426d44bf92f6 0x2ebc25f484984aa 0x144c55a44bf9842 0x2dac2078b088a27)) (q (w 0x1d041f8836d1842 0x24c61da84bf02b2 0x1e8c55ac2f117bd 0x170c28f84db0976) (w 0xcac166879b027a 0x1d0405783f11262 0xf541658027097e 0x30840ac83b50f9e)))) (q (q (q (w 0x3c0098c089263 0x2e6c0e582b89613 0xa043384baf8486 0x2dc3aa4c0984f6) (w 0x24c41eb84bf184b 0x2dc3a544bf876a 0x30a661585f49263 0xb4c0994c2d898e)) (q (w 0xc8c115819685a7 0x1e2c5c485191622 0x65c1c14c2f85d2 0x12dc2cc822b0a42) (w 0xf2c2068295185e 0x12cc2df83b507d2 0x2dac20c89d705d2 0x12fc2ed83f106da))) (q (q (w 0xf5c05780ab143e 0xed41ea82cd0596 0x18ac25743839842 0x2dac2078c0b0216) (w 0x1e4c1f8845106da 0xb3425f845b0706 0xe0e61083b507aa 0x103628e853f09b1)) (q (w 0x4f414a851f1091 0x275c2df87891093 0xf5416583d70156 0x308425f85db076a) (w 0x16fc424879c93af 0xf5405582cb13ae 0x12fc1da838307ae 0x42c25743838966))))) (q (q (q (q (w 0x189c22d89108967 0x1d32424c93108a2 0x30844244931816e 0xed41c183d7147e) (w 0x16d427e4383897e 0x35429889d0897f 0x10bc2088849816a 0xe0c230842d0932)) (q (w 0x189460e868493af 0x275e4eb89ee8d0b 0x2daa51fc10b1159 0x10441da86978d2e) (w 0x28fa605c3830866 0x302c3c8842508b6 0x109440a4a3f8706 0x275c51f85db0706))) (q (q (w 0x275e13e82ba902b 0x144e2e1813d0a25 0x1044217843316d5 0x28fe57e836d0706) (w 0x1264216884913dd 0x212657e836d0822 0x28fc424810b0e95 0x21243a588ad0706)) (q (w 0xe0c212845b147e 0x16406a4815902a 0x87c11181c680b3 0x27be29081a1115b) (w 0xa431a80a31279 0x8b4609824707b2 0x28e32b83b51822 0x71a06dc0db16ed)))) (q (q (q (w 0x3c4076807501be 0x28c34e40df852e 0x20542308b4f085a 0xf6232bc3830822) (w 0x11b41a586c51212 0x1aca34ec41116d6 0x1a7419786b90146 0x195c1da8c110822)) (q (w 0x28e40a8383147e 0xf4c05b89390ead 0x109442480db0156 0x28c51f87af0706) (w 0xcbe29083228147 0x1bd2051c0a30f69 0x87414b4383875e 0xe8c03b809901e2))) (q (q (w 0x2eec3d68b22843b 0x1cc17383088caf 0xaf647082bc8613 0x1bba34ec20f100d) (w 0x14842c446b381ba 0x120c34247ad8756 0x20560098c18900f 0x24f4424c1f102bd)) (q (w 0x48458c490996e6 0x28fe23187b49273 0x1d343ed851d0b05 0x57c33381408fb7) (w 0x97c27481f5008a 0x11a41da83f1170e 0x28e0ac80a30546 0x18f2333c87d0cc9)))))) (q (q (q (q (q (w 0xb0243ec0af016a 0x12dc4724b198396 0x28e05187b491cb 0xae2605c1d30485) (w 0x12ba60cc61303de 0xae260ec62b0732 0x26240f14c2192fe 0x14fc2dd8bf4985f)) (q (w 0x28a618c0f90a3a 0x1c8c3424c3397aa 0x1f3c212845b0f56 0x30d61e980d28f9f) (w 0x19f43cb85c314b1 0x2f7a33ec0ab07a6 0xf6406985310042 0x17c413c842f0cfa))) (q (q (w 0x2bf419885250be6 0x8ac0ac873d0ea2 0xed42958599046a 0x1e5a198c0a30a52) (w 0x19f6090813d0e4e 0x1f3c2df80ab13c9 0x8ac61983310f4e 0x14a41da852b0b32)) (q (w 0x56439e87510cfa 0x29420acc7b50146 0x28c294852b076a 0x4e444e40a382b2) (w 0xcc62b184f882b3 0x19f60e3863111dd 0x3072393c36d08d9 0x15a42c347cf8902)))) (q (q (q (w 0x17f642585fd043e 0x3e244ec4890c3d 0x147426b48ef8c56 0x15340e34a598a7e) (w 0x184c2a984f88a9b 0x30ce0228b88983b 0x5a61bc2e907e1 0x188a61cc43f089e)) (q (w 0x1144547456f8ade 0x26964d289169877 0x2d6261ec3990bf9 0x23ea2b5c56b0b8e) (w 0x136247dc567043e 0x1f6a5acc54105ae 0xa3c14b88ad0ace 0x3052147c5e70e1a))) (q (q (w 0x30823edc43d089a 0x154c27d4c21854a 0x4fc16f84d8987f 0xa44154c418a3e) (w 0x166c2d384da8053 0x9741b68c329887 0x31161da83f10f6a 0x2032623c15104b9)) (q (w 0xf62624c4330856 0x2ea429d44c18982 0x15c17483209753 0x31363318bb09897) (w 0x313e17882eb1741 0x30fa628c15d1721 0x20c04b4c3f85d2 0x4ce0de813298a7))))) (q (q (q (q (w 0x6f614e82a11721 0x301210ec4590439 0x16b452c4c05853a 0x17fa62ac5bb11de) (w 0x16ec2a582d717ea 0x316606e80ee98af 0x180a054c5ab0151 0x2dc5274c5b852e)) (q (w 0x317e08c8a5898bb 0x922555c1031555 0x208c3784c6184f2 0x158427d48238492) (w 0x2cbe0378b2e98c7 0x319616f814509b5 0x1cda633c04f09f9 0x31a65f0850b08a2))) (q (q (w 0x31ae39b850b0f11 0x1c74546c5bb1519 0x46408f870b0a16 0x2da43ce4c6d8a06) (w 0x15b62b684f896d3 0x31be3a6850b0e5d 0x217a44fc0ab113d 0x202447a84250b5a)) (q (w 0x2b7a42fc5bb0a7e 0x13143f94adf8756 0x1d42262c0a30fde 0x36c295852914a2) (w 0x158c3d64c71876a 0x31d605b84c498e7 0x15b2631c2f918c5 0x15b62e381c70086)))) (q (q (q (w 0x25aa42cc2d710b1 0x71a63bc55f0ac2 0xaac0e34c798a8e 0x88611088d498f7) (w 0x16842ce80e50845 0x23562b08a5e81cb 0x305252fc1fd0b05 0x141c4db4c7d872a)) (q (w 0x297e1038a5e936f 0x176c3fd89f5052d 0x135a63fc53f0b76 0x181a640cb0503ae) (w 0x30fa641c5dd088a 0xa7c1b84c3f82a2 0x307a14fc6150c22 0x54427d4c1f8556))) (q (q (w 0x321e5aa87a4990b 0x128251bc50f146d 0x40406b4c89871a 0x18ec6044c8b80c2) (w 0x15362ef854c991b 0x323e2a584590bfd 0x2032648c4891029 0x15343024c93845e)) (q (w 0x18122a6c2970c06 0x153e14b81c70a9e 0xd8a64ac4510a99 0xb5c22c83a300ee) (w 0x48c121454b8a96 0x237620488dc8247 0x2f925b8c48516e1 0x146c5ac45ed8bda)))))))))) (q (q (q (q (q (w 0x2f9628a8c6296b3 0x134a353c6270d4d 0x18ac59e44d38b86 0x2c5e0858b16967b) (w 0x317a52cc5bb14b1 0x170c6324c5f823e 0x2b7e3158ade98c7 0x323a46ac51511a9)) (q (w 0x123c35d4c658b76 0x2f0e2848bc28d77 0x2ffa4e0c5cb1381 0xa4433e4bff8bce) (w 0x23ee31488fa8cfb 0x32522a6c5bb0a99 0x17144e44c8f8b76 0x31fe3128c7e9393))) (q (q (w 0x24225b2c15b16c9 0x1bc10e4909800e 0xa3e312828e843b 0x21da61ec62b1879) (w 0x134c0cc487793ba 0x134e2dd8c5e8333 0xa3a381c0410e05 0x2fdc0f1428f852a)) (q (w 0xaac4c94bf7924e 0x176c38e82ad18bf 0x18142ef8c78992b 0x162264bc2970c06) (w 0xc8264cc3950ad2 0x4f452c4c9b85f6 0xb2c5fa8606993b 0x146c3f34bf5884a)))) (q (q (q (w 0xe7c1c9800e8fcf 0x229462f8b22873f 0x1fea64fc6250bb6 0x49c123495f92be) (w 0xce01982e69943 0x328e030810101a9 0x354652c0570641 0x16fc14681ba994f)) (q (w 0x1244156856e8377 0xfc4619825e851b 0x15be49e83b5016a 0xc22597c3af165d) (w 0xebc084806f043a 0x1d6400b8978843b 0x2e3c431430988ea 0x1ce4282873a8eb3))) (q (q (w 0x2fd41eb49799372 0x28c28183b50fe6 0x1cdc284878a97eb 0x31a624a8c689867) (w 0x32a63a185090f49 0x214c4518c3f0c2d 0x320c4b54cab88c6 0x2c140ee88d510b2)) (q (w 0x28dc25d80a30a06 0x21da656c5bb0a7e 0x118c4298b5706de 0x32be30385cd076a) (w 0x16ec46a88591739 0x23544b54cb18976 0x2c6a659c5a50bba 0x2ada58dc53f0b76))))) (q (q (q (w 0x116c3da43938726 0x176c3128cb594c6 0x32aa65bc0a312f2 0xed46358cab8546) (w 0x32e605189790a06 0x28c65b8ac516d1 0xba42b18c849977 0xa4c0c681c704be)) (q (w 0x25e4636850318d2 0x2da41518cb90c56 0x32ec63781bb196e 0x32b20ddc2630146) (w 0x28c2818c810ec2 0x6ec25d853f0b76 0x2c6a3b0ccad0c4a 0x2c143b081dd0b4a))) (q (w 0x13541658a37076a 0x6ec29f85bb0976 0xcc23b0c0a30a06 0x109452f80f90b4a) (w 0xb2c42f83d51096 0x14fc2dd84bb09aa 0x14bf 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,1026920227353051177),(4,981902380337037398),(5,68725181653069),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(20,3136216737647807332357),(23,1044953874766020741),(24,98967322140813),(25,1026937276964839565),(27,9003002018649834406021),(33,1040433780048076967),(37,999917878961578119),(40,9076798002144061571207),(44,2147622919),(57,936845490254913669),(61,1013430876867526816),(68,67102983767830900373586054),(70,130857387729111),(71,8302034753247350358161),(78,698235057862854988289532379194),(81,6980034645),(84,9113637413006729183379),(100,7859209291242790887558),(109,58279955439636),(111,76472675441733133845823633),(113,1126021967399051411),(114,1103503969262198971),(123,9335178535360133865692),(124,1153060609606852828),(126,1652879341253935148),(136,1148555359436914878),(137,68725584339004),(138,1148544913472413864),(139,4612172464368527114300),(145,270245118056177705),(149,3837377684775725506565),(152,10773132750418941878276),(153,262473513614020486333089488900),(154,14315123789751604518916),(160,1837529677708247086),(163,810742502202318980),(164,1026919682631073957),(165,1026915284316102788),(166,1026919682362613892),(167,4706083583113257583045430704406660),(172,9335097462319832473769),(175,10847144907794660253702),(179,95668787273862),(180,126455515504774),(182,34088887427113),(189,995413179688255574),(194,140204712886453),(195,55528894382125),(198,5839044670),(199,468429893160902701),(202,38085258972469627871150124),(203,73751411787513494880026761),(204,140754468642997),(205,1013427027435659400),(206,90713736257586),(214,15053110669932885622862),(218,1806001728584532012),(221,1139536061325303893),(222,3910993494593413103620),(224,8302034753247149031569),(225,38387453479846891496267846),(226,50583239688245),(227,102266259734690),(237,1153052362061512877),(239,1153061709118496958),(241,633901773896676362166604251298),(243,120960709206197),(247,1648378493358686257),(249,3355828239),(251,990910679573176468),(252,468430992672546863),(260,14966317178),(262,9408695258289840373902),(270,344404307601386261768401205635287075684497),(272,936844940499099784),(276,262460819671553603842240454660),(288,262460819450183666109136388100),(294,846777897163456660),(299,69827377741886),(310,262474118076930293647676858374),(326,1148555360443424943),(327,9408978992212787101748),(328,103915996954786),(329,1153060607593193645),(331,139100905914530),(332,490945691066671136),(335,38387896242240906133602348),(343,8523620439),(350,31435871794157193961791520),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(361,30225949706237499448532996),(371,1026937276964839556),(375,468430992672677895),(386,8191327264457945694343),(388,77077323039681759478710324),(406,4094124070),(407,972886384317898888),(408,9076843046387410395302),(409,1837526928123871308),(411,923326993851793540),(412,932334193106534532),(413,68725986992181),(414,986377388634980484),(415,69827377856572),(416,119860593524899),(419,53332622811168),(424,68726725271643),(440,38387490413869084560539692),(442,968383332164452484),(443,125908847091925),(444,77380034150470326601253037),(448,72241878047170970334658756),(449,114911045124112),(457,1013430876934627488),(459,1071978770998018193),(463,123709689569413),(486,4501446957881608413234),(487,468396903785209861),(495,990910679573102740),(499,9261364524272049627284),(509,999917878962077846),(512,140202229817479),(518,1139536612960837796),(523,52232909922324),(539,9445746396616225063057),(540,12839492372788973043793),(568,9408947493957323702462),(585,6510067760),(601,1153045214564942032),(604,314468809981099630207420448812),(607,9076843046385531379878),(608,3726688205987186515988),(610,454911396824915988),(617,139103590228131),(620,1062977070777794724),(622,76473007717346079250292900),(623,1071984270166614182),(631,563007134804615245),(633,495453140528185385),(634,77380587539282838314983444),(637,1071984270166769830),(639,60480052568105),(649,1040457421158785193),(657,68726724976693),(662,68725986803765),(663,8302034753247149424800),(664,5838544903),(665,17614238573116593932890688833116487684),(669,1639370194458083372),(670,1639378441399271468),(677,139103590523025),(678,9445872502353861918882),(679,77380587498742194661343394),(680,1135037413527748780),(685,1153060608667295932),(686,1648386740299874350),(693,9408979015306290381007),(694,631419546256495266526410383522),(695,3763527650938808942613),(696,1144045712428351662),(699,1472735358306861132),(703,572014334193483817),(745,68726054076475),(747,69826370846779),(748,14905536733288342437946),(758,1837537925454864445),(765,572010485164728400),(766,5192923322995532342541559224672418),(768,46733808074805),(770,1153060608667254972),(772,46733271146546),(783,1153061708313116862),(784,125355601207437),(791,213856219611140),(792,1148555905367113890),(793,216055242866692),(794,218254266122244),(795,414377898519330836),(796,1751958533056086060),(797,222652312633348),(798,224851335888900),(799,10773132750418941878293),(800,1475820599486753849348),(801,3252489),(802,3285257),(803,3318025),(804,3350793),(806,3350799),(807,3099287203109908037636),(808,572024229395554336),(809,3318037),(810,3318043),(811,1148557008704159797),(813,68726725238869),(815,55528894341140),(817,3252519),(819,1328617970402385926),(820,1769972931565568044),(821,1751958535203831884),(822,1783483730447679532),(823,1769972933713313868),(824,1819512527466643500),(825,1842030525603495980),(829,127008023109777),(830,1148517422460141730),(831,1148557009576755388),(832,1819524075560099884),(834,9408979010358152175778),(835,3252549),(836,9003002017000365523125),(837,3318085),(838,4612176961917619044372),(839,50583642480708),(841,3252551),(842,3318087),(843,311992929976338370548405518412),(844,1010191112170163812991679184928),(845,1824016129241759820),(846,12819243040),(847,224307217989731),(848,14757962780698666025018),(849,15053110685878018850874),(851,1148557009711014095),(853,9445881522748866920621),(854,3318097),(855,563017029469773901),(857,810733154071511092),(858,307041169708493863709477290060),(859,127008023158934),(861,1148557007630278818),(863,68727664844845),(864,3318111),(865,80273342496875),(867,8043748802220791185540),(868,1044943978355630216),(870,3252585),(873,756685010740740136),(876,1026900988382969956),(879,954843394345042004),(882,1134987379439861884),(883,1143994578694602878),(884,963850593599782998),(885,1035908187637710950),(886,1008886589873487968),(887,810728206269186100),(888,3984965149811403989012),(891,3984965149812410720297),(897,3689691127350883926025),(898,1031445275444158597),(903,3837377668281373466665),(904,794632),(906,76473561164703735578198178),(909,1026940575633997924),(911,990910129817288885),(914,262461424171356899302904479748),(915,12913288357932669026375),(917,69827377455136),(920,262461424171356899304313880582),(927,270245118056210477),(930,125909182619784),(937,247606143699950353152745816070),(940,314467599542448822255844638724),(941,4026966036),(942,2150175607069896729350563697115180),(943,2109620692289712716710386317246500),(944,76473081297127649472864341),(945,9445881513402145570985),(946,9445746397716005191887),(947,1148541614803321039),(948,140204712566957),(954,563003284902903825),(961,279256165802909733),(967,57181517570055),(972,792726454291169416),(976,53330475032593),(980,9335115478367811158180),(982,1153052361591488681),(984,463924093772251215),(985,5704687648),(986,6308946005),(987,68726255427661),(988,8523669545),(989,1103494072113733764),(990,5704745013),(991,9408812373322977894598),(992,811046),(993,57181517430822),(994,1153061708313116883),(995,1007678),(996,6308945971),(997,507957),(998,9445881522748330311893),(999,1139534415548506272),(1000,9408839395470833500310),(1001,69827377725500),(1002,123709488226454),(1003,9002984002601855647877),(1004,118211795656837),(1005,9335065932723052249140),(1006,1067469668241670228),(1007,495453140528439366),(1008,1580821749363753036),(1009,9408979022453115945148),(1010,9445881510652762488994),(1011,1139544861513105604),(1012,9335151507164830122197),(1013,1040450275608510614),(1014,69827377872990),(1015,3557064724),(1016,69826371108951),(1017,47834460618772),(1018,6510313552),(1019,9003024536647971258573),(1020,69827377872958),(1021,9445881522748867313852),(1022,4501469469831491633191),(1023,122060287959175),(1024,8523825246),(1025,1026943867390058592),(1026,1112492474403037332),(1027,9408979012007419617442),(1028,1153060608197492924),(1029,139104663273524),(1030,32039854985043497118449708),(1031,1148557008570138820),(1032,9002970478057333629075),(1033,468400752277356561),(1034,981897982156013608),(1035,1153060607593390268),(1036,140754468577468),(1037,118761551667347),(1038,8523218976),(1039,69219120699700039325655188),(1040,468430992873914404),(1041,5192923322689463487414233655967764),(1042,1040478),(1043,9445872507302470000848),(1044,77380587521269540660576461),(1045,382843355748802580),(1046,9445881507353825247392),(1047,1153060609606820021),(1048,9445872504002324045993),(1049,140204712927413),(1050,118761551667348),(1051,70125667413847194112098324),(1052,8523235366),(1053,1044961022799683748),(1054,74357940935341590908985522),(1055,1652879343401680972),(1056,33551602663466231273193518),(1057,1819512527466668073),(1058,9445881522749001547998),(1059,32039670540121858879045636),(1060,10847144917140509089798),(1061,1139514621721690274),(1062,4026966052),(1063,56631627472937),(1064,554002134774620196),(1065,572010484829143110),(1066,6509699080),(1067,16980336855),(1068,9335151507164830122189),(1069,4161183782),(1070,9408979023552627589310),(1071,77380587552798584462811218),(1072,69827377856604),(1073,8523259942),(1074,76473634987712128990462130),(1075,9408974512256620175567),(1076,9408965512754617868478),(1077,68723033899040),(1078,114905475416096),(1079,67626139820052),(1080,6510329948),(1081,74357940935341591244529842),(1082,68725651185684),(1083,4686022489958167199788),(1084,563017029805252677),(1085,81919790981188),(1086,224855832305670),(1087,5704687652),(1088,563000534983155732),(1089,68725651447861),(1090,6641584539998488272936),(1091,495453140528119846),(1092,9408965512754617892927),(1093,563009333223923732),(1094,108312969494662),(1095,10804690952),(1096,563000536661000252),(1097,1126021967399051474),(1098,140202498285778),(1099,936845489248239752),(1100,9002839869819446468756),(1101,46732801359908),(1102,1153061708313092286),(1103,108311895253074),(1104,69825297104947),(1105,69825297104934),(1106,1153061709319823535),(1107,1148553160883396798),(1108,38387305887874955239481388),(1109,1220640),(1110,102266461036706),(1111,1564710),(1112,434214),(1113,679974),(1114,5839044646),(1115,29139205685253),(1116,68725651243059),(1117,15089900570890291265540),(1118,9371909852130196578344),(1119,1148553160883421371),(1120,12684083232),(1121,38085074455495893823635532),(1122,32988100558865),(1123,1044958823105216708),(1124,990910679572062229),(1125,486445941139071012),(1126,454896551270432809),(1127,1153052362061488304),(1128,609133602681335011797570863156),(1129,495453140528324678),(1130,135255434215631),(1131,1013428126947508360),(1132,631419243840446821342454792354),(1133,74357239914028594649227462),(1134,127008694296791),(1135,495453140528439334),(1136,468430992873758767),(1137,9003002017000365129797),(1138,3837386693624248025165),(1139,9445872500154570481824),(1140,9445746394417134698656),(1141,9445746394417134690464),(1142,9445746394416664912032),(1143,1139548160047980764),(1144,1153061708313141311),(1145,127008492937429),(1146,1153060609606852796),(1147,9076843046387410083975),(1148,1022418282630906004),(1149,1148543814161785001),(1150,9408911461862038323366),(1151,9408852906269715513494),(1152,127008962699430),(1153,1837515932202229766),(1154,1031425481885761669),(1155,468430992873930790),(1156,161635054714899),(1157,1040455223477338247),(1158,1139534415213011092),(1159,9076870068535266418886),(1160,140752589668572),(1161,32040223973969267557703684),(1162,110016861721360227189096492),(1163,77380661402821424854696098),(1164,6509895697),(1165,9002979499002228670612),(1166,9002857885867424759941),(1167,1747442840008957956),(1168,68916889132202542184530068),(1169,4612172464368527310884),(1170,743151119899574340),(1171,9445881522749001416894),(1172,37480611392548597437677612),(1173,495453140528414761),(1174,7822234720708013883476),(1175,563007134804648013),(1176,1026919677798555669),(1177,69822209974304),(1178,14429888659),(1179,8389484636),(1180,1067443828376248418),(1181,68725651152941),(1182,507923),(1183,53332421550148),(1184,572010485097603104),(1185,140204712845502),(1186,9445881522747390746814),(1187,1139534412930908308),(1188,6912720937),(1189,9445872510600199241915),(1190,1139531666433941652),(1191,1139527815861174436),(1192,468429889805295621),(1193,4094124082),(1194,37480611536681379847323724),(1195,563003286044188704),(1196,1139548160517644476),(1197,468430992672604201),(1198,9003002018649834406069),(1199,77380661434362020106969276),(1200,1148536666665402575),(1201,1139529467276443853),(1202,8523227183),(1203,7859069662060277170216),(1204,3355779079),(1205,1144034165945630846),(1206,76775201828339497806086180),(1207,27490542460937),(1208,1108007568553975958),(1209,563003285440167968),(1210,16912310332),(1211,572024229395554366),(1212,126459139391593),(1213,8389361723),(1214,9408965508355497582782),(1215,69827176046639),(1216,69825296998447),(1217,46731995906053),(1218,8560329700476840444040),(1219,1040450275608494216),(1220,1108012515215138985),(1221,4575283472122610548780),(1222,9999482888),(1223,846776247023599764),(1224,2751725575),(1225,77380587633839737786450082),(1226,468429892288651341),(1227,4575283472122610548785),(1228,110621398422651286210592814),(1229,3984965149810598518789),(1230,3911115112128344326160),(1231,981897982156251301),(1232,633902378211985201893505482950),(1233,3099395315889445421062),(1234,9445881518899099697314),(1235,1148557009711120606),(1236,14942434715138039472204),(1237,14610393321811267543116),(1238,1148557008100319422),(1239,1004420928631717972),(1240,262474420308416725801299705877),(1241,401455),(1242,37935298805765),(1243,486445391383175204),(1244,126459138875433),(1245,262473817100029646078455365636),(1246,3837386691975785865248),(1247,1098981675520925859),(1248,70126220933327874010955926),(1249,1135029716073300092),(1250,9445881511203122577584),(1251,486445941273698372),(1252,66498779337645340180627590),(1253,68726725247067),(1254,468429892825489444),(1255,68722698330144),(1256,2515281262251981704483687591100420),(1257,8523595835),(1258,1108004270019068111),(1259,68723637968928),(1260,4575283473772683313201),(1261,74357498236005667501834374),(1262,8523702366),(1263,70126110225840185393381574),(1264,73752444949314404689027219),(1265,441403896880578610),(1266,9335151479123860553876),(1267,572025878461669447),(1268,140203236540631),(1269,572025877991931983),(1270,69823657410009289765077124),(1271,6862949995027451101320),(1272,1153061709319676109),(1273,936844940499099788),(1274,1153061709118619823),(1275,7859141737249454276770),(1276,4161134624),(1277,9002970478057132277924),(1278,468430992873742368),(1279,1040455223477846212),(1280,77077728904088974469177506),(1281,4021840609817492029444),(1282,269901155104287026273338302525),(1283,6912622639),(1284,6912622599),(1285,262474420308403212803259908100),(1286,807170154911494033511581073447),(1287,69825498636358),(1288,1765480330611507246),(1289,9408902454662783434928),(1290,9408902454111483855017),(1291,32988368994321),(1292,1148538315999994054),(1293,140202833838225),(1294,1148553160413692102),(1295,55531511914501),(1296,42374132388109497791028127430919815206),(1297,68727664902197),(1298,959375034069352613),(1299,8523317280),(1300,1153045214162182304),(1301,9445777926760882086064),(1302,31435797989182994966487072),(1303,3689691126247949647876),(1304,7674638263316085088392),(1305,9003002020299101733012),(1306,9003056068993060610221),(1307,1099008066954502308),(1308,14160740439),(1309,815243901531111464),(1310,68010194880076613185478804),(1311,69825498636373),(1312,1031448024491663570),(1313,9445872506202488479932),(1314,563003285842878496),(1315,68725651120160),(1316,1153045214564901024),(1317,46734747664437),(1318,75566940623003906559590578),(1319,794644),(1320,67076786634805),(1321,140754602934447),(1322,1153045214564942039),(1323,120960776315013),(1324,1139536614974103716),(1325,9408852909568585629841),(1326,9335065933273747423377),(1327,5192923326320926995783972574371922),(1328,1148545463832297679),(1329,1153061709118496990),(1330,53881573187643),(1331,1071984270166999255),(1332,1153061707440578750),(1333,8523368657784919343254),(1334,1031443076219551892),(1335,70126147096801536703266948),(1336,1153061709319823585),(1337,1153061708313141438),(1338,140754602811582),(1339,123709958095064),(1340,1153061709319774389),(1341,70125593703468927250366550),(1342,9335065929974743187604),(1343,9445872513900344877149),(1344,140204713099439),(1345,9002984002601856114836),(1346,3837314625581896466439),(1347,8523849822),(1348,9445881507353825247377),(1349,8389304373),(1350,1139538264443338916),(1351,1153045214564942040),(1352,9445804950007913455761),(1353,69827377766487),(1354,1098996520874180756),(1355,139102651064525),(1356,1368126),(1357,1044953874698895496),(1358,118761685901447),(1359,9076798001593969721479),(1360,15101255815),(1361,8302034753247350726816),(1362,1153061707440644256),(1363,140203236565158),(1364,9445795942808658780335),(1365,53329065574417),(1366,77380661308244735987212496),(1367,9003002018649833898131),(1368,9445804952206936891567),(1369,1031443076219043987),(1370,255044665817745833534211375108),(1371,8302025743848535875744),(1372,8523317296),(1373,8560329700476370673860),(1374,1071984270166909094),(1375,1013431976714764496),(1376,1013431976446263501),(1377,1040434),(1378,1040437),(1379,68723033915428),(1380,923334691372802184),(1381,1153060608197492917),(1382,140204712960181),(1383,1153061707910340784),(1384,140204712845487),(1385,9335151498367663227076),(1386,125908511531215),(1387,1062977070777794597),(1388,9445795942808591663279),(1389,722988418740655753939327975428),(1390,563003285440184388),(1391,139103590686896),(1392,1044958823105200264),(1393,68723436593188),(1394,4161232934),(1395,1139536614907412668),(1396,140204712960220),(1397,1648386740299874343),(1398,8302025743848535490655),(1399,9335178535360133562461),(1400,572024229798355023),(1401,8389492795),(1402,6308945958),(1403,981901280825409620),(1404,1148517422661386385),(1405,77380587570814084632092834),(1406,5839167558),(1407,9408911461862038323398),(1408,1837528577726980174),(1409,1148545463832068262),(1410,604186074354943536044875022504),(1411,563003285440069692),(1412,1135026966690889852),(1413,6308945982),(1414,15053110685878018891834),(1415,563000534513369133),(1416,47834259144711),(1417,53332622835729),(1418,14965989458),(1419,123709488275664),(1420,32988369035296),(1421,76473782494089824541753412),(1422,14905203422929881440260),(1423,140203236565207),(1424,125908511531156),(1425,140204712976574),(1426,76473782561670216290795552),(1427,1153061705090981983),(1428,563003285574426644),(1429,1031445275242807444),(1430,9445872513900344942653),(1431,96218610139281),(1432,69825498677335),(1433,1153045214430666912),(1434,4685909891720273322016),(1435,114905475432480),(1436,6510051376),(1437,56631627399206),(1438,1139538264174731440),(1439,139102651064468),(1440,9999654948),(1441,123706870472837),(1442,59380540940324),(1443,8523595814),(1444,463926291520102436),(1445,1035953268285317136),(1446,55528894308372),(1447,15053020599040051159118),(1448,463926291520200745),(1449,7181320242),(1450,6912647209),(1451,626471413061253009550160543838),(1452,15369609380),(1453,6912622633),(1454,140754468692149),(1455,2990417),(1456,1153060606586691772),(1457,5839044627),(1458,57181517258799),(1459,1153045214564942037),(1460,1144039660952993897),(1461,38085074460002242498510924),(1462,76771438557433324471173196),(1463,121502545084448),(1464,1148538315932745878),(1465,311315),(1466,563017029335531597),(1467,477436541921828884),(1468,110016824845891427021455428),(1469,981897982155816976),(1470,68725584339012),(1471,9408852905719624155286),(1472,1153045214564819104),(1473,68727664771117),(1474,4026900497),(1475,8523726910),(1476,3763487110841554223108),(1477,314468810017979606455237853228),(1478,1022438075987951764),(1479,30829305680793252013326340),(1480,32038674249289996760563716),(1481,201761591705604),(1482,262470492148165809932262055982),(1483,628944875140655635248625090734),(1484,1071984268623061157),(1485,247606143699950350403966746630),(1486,1008926177124515936),(1487,1153060608801571021),(1488,32039854985043494433767428),(1489,1819512527600820256),(1490,60480119693350),(1491,60480119693353),(1492,32947139744644019507281964),(1493,71939646596761015184359593),(1494,32040076413534074370113612),(1495,247606748421128088847904817158),(1496,14610298741271156154444),(1497,563003285440184340),(1498,572025878663061566),(1499,1564725),(1500,141304223744096),(1501,140203236311206),(1502,32040297783470157602545670),(1503,7305658333200229924999),(1504,56629010014249),(1505,56628070391816),(1506,140203236565190),(1507,1099008066820260036),(1508,56631157776425),(1509,69826438225958),(1510,1157564204535513140),(1511,1071984270166507591),(1512,26297236003449925537939460),(1513,8523825262),(1514,1040491),(1515,9076870068535266394199),(1516,14610384314611744284750),(1517,61029808136254),(1518,69825901158462),(1519,29017724957488105341894660),(1520,1139536064882180192),(1521,139103590449316),(1522,15503843494),(1523,441397847687389234),(1524,53881573171238),(1525,68726725247027),(1526,8117378109642684268596),(1527,9408974493560760926310),(1528,14905541229190247309356),(1529,32040223973969267557703701),(1530,626471413061293541944122318868),(1531,348491518001475304881400672119169608286370),(1532,1099008066954502340),(1533,1071983720276738214),(1534,12027628455864977121286),(1535,9334935305786890158132),(1536,16912310364),(1537,9408870925062982385760),(1538,222108462866476),(1539,9408974510600371904551),(1540,1819512527668027438),(1541,490925348289396781),(1542,1035947774888738918),(1543,140204712566877),(1544,47834259169287),(1545,1842020082055028757),(1546,981897982156111924),(1547,125907236135081),(1548,110621398517228526578942012),(1549,77380661420849020724936866),(1550,609136625549358410580089585726),(1551,140200551743650),(1552,69827176136751),(1553,385056),(1554,1135006070466060309),(1555,68726725247029),(1556,563000534983155748),(1557,67623992074276),(1558,37782953708079374922121269),(1559,348491185633619225716220577145691166810274),(1560,9445872502353862099113),(1561,1035951070872674400),(1562,51132995510280),(1563,13355376722),(1564,123709890871443),(1565,1153060607929073880),(1566,626465670110148971608518500514),(1567,1044962114592628775),(1568,129757741392005),(1569,1112516666678870180),(1570,3763527650936929533956),(1571,1368114),(1572,309517049787042102961060036652),(1573,1044949475913162761),(1574,10884056438381826728012),(1575,262474421489161483201370275844),(1576,262474420308385197304903254020),(1577,7674777876553801015432),(1578,9335083949321524420772),(1579,9445872504003733717197),(1580,990895282853142668),(1581,77380587633871626240901282),(1582,6510256181),(1583,633902378470293639577623445666),(1584,103907405889556),(1585,1044961022799421573),(1586,1153060609606852813),(1587,74357498236005667501695111),(1589,1026943871617933408),(1590,139099496538217),(1591,1026919682362122292),(1592,98961885667348),(1593,9445773420960083730601),(1594,55531176370229),(1595,1076487319165960318),(1596,1139541010336301218),(1597,1148522920018280610),(1598,981899631423553588),(1599,1148557009711046818),(1600,604186074354943536044875063464),(1601,1139544861982810300),(1603,1144040757645451305),(1604,436900846203306001),(1605,2751627281),(1606,32038784961280735921094660),(1607,9445872502354197463202),(1608,9408843893572164190248),(1609,262470492037476325645896499244),(1610,77380661434349921922097252),(1611,9445872510600199127202),(1612,1153049061848645807),(1613,8560226112736332939399),(1614,1139536614974202025),(1615,1148557008704020642),(1616,238718270792957957),(1617,335889),(1618,1044949476048404489),(1619,1044949476048404512),(1620,1144040760464621673),(1621,8560329651540653170770),(1623,344406301565054581862337910511582480867372),(1624,626472017376638426417471373408),(1625,76776124728560764858237054),(1626,9445881521098726236245)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa5458d88591965 0xb2c3b08a5f0c4a 0x140c1da84bb09aa 0x14fc2dd80a318da) (w 0x2c5440747618376 0x2ba421283d50596 0x28c1da87611952 0x177465847618376)) (q (w 0x77458d8caf0b4a 0x109451b84e10392 0x12ec26a82cb07aa 0x140c0dd853f0b76) (w 0x297e3b083b50146 0xa5464188051961 0x1fcc0558263147e 0x2c143b084d50596))) (q (q (w 0x14fc2dd84bb14be 0x297e05185030376 0x28c52f8a3f1865 0xa5458d4a5f8ec2) (w 0x7745824b1b8596 0x3ea582c4bb146e 0xe1414d80ff04e6 0xe1c15c82c1038e)) (q (w 0x83c0ec82010ae2 0x2c141d58adf0b02 0x14fc2dd8c6d0a06 0x9ce13c860b0c56) (w 0x212c1d58aa915bd 0x18ac3b0885f04e6 0xed40dd853f14be 0x6ee0518c6d0a06)))) (q (q (q (w 0x28c28183b51955 0xe1e234856e84e7 0x1d5a2b7c7b516ee 0xde42b6476198ba) (w 0x2bfc244856d915a 0x2c8c2af8a630556 0x1e4a42fc5db0c4a 0x46c27c47618ec2)) (q (w 0x1d842af85c710be 0x297e0dd80a30a06 0x22b40e385470ec5 0x18945918a810556) (w 0x47c2d381bb0ec2 0x2dc3ab476194be 0x29c43ce8757098a 0x1e923b0c7610c56))) (q (q (w 0x1d3a3b1c79d0a0a 0x87252fc74d0a0a 0xafc0838b4b044e 0x301442d8b8f03d6) (w 0x2c405c81870c76 0x1314608822d0156 0x1414390879f0f16 0x140c1da83cb07d2)) (q (w 0x28c52f81bb02d6 0x87462e8788843b 0x876051876114be 0x12ca262c8030f15) (w 0x120c63a83ab17c2 0x87424a87630c4a 0x876051876114be 0x31c23b0ccab0e95))))) (q (q (q (q (w 0x8741518b0b070e 0x31d452f421d89c2 0x2dda10ec0a3043a 0x87610e87971262) (w 0x90c34f85ed14a1 0x1fcc1168c1307aa 0x1d622f6c4e1076a 0x109438a8c1103d2)) (q (w 0x1fcc05880b907aa 0x12f40b583b50bda 0x28dc090815909c2 0x16ec29f84d50596) (w 0x140c0dd84bb09a6 0x1d843ab41e98146 0x134c1da885f03d2 0x140c10e81bb0976))) (q (q (w 0x114457d41e98146 0x7a431584d30a7e 0x2d3a0f4c21d0376 0x1eac3d287b11826) (w 0x1fcc1ea842515d2 0x17b60f4821d076a 0x90c05880b91919 0x8b43f78c11140e)) (q (w 0x1a7e1da87ab0f4a 0x1fec3acc2791099 0x1034090869f0c4a 0x16ec0dd85ed0596) (w 0x17b60f4821d0a7e 0x31fa0cec19d14b1 0x8b413c819d0b4e 0x17b43c986250ff6)))) (q (q (q (w 0x874269853f0b76 0x21b42c5419d8376 0x1fea2f6c2c1041e 0x6743ab8625051e) (w 0x87429f85bb097a 0x484206419d8376 0xf6413c82cb0492 0x16ec0dd83b517ea)) (q (w 0x32345d7428f8a7e 0x218c1168c1102b6 0xabc3c5878d0546 0xed414780b10172) (w 0x87425e81bb02d6 0x214a058c19d03d2 0x118c15188a309ca 0x674058874f0e96))) (q (q (w 0x2c60f480a3076a 0x134c56f821f191d 0x6ec10e80b10c56 0x6763d580da8163) (w 0xfb421282e9185d 0x16fc0dd83b507ae 0x116c2e38b230162 0x7a62ed862514c6)) (q (w 0x87608d811f09f1 0x6742af85c703d2 0x2e220cec0a30a06 0x3540f4c4610a62) (w 0x2d408287b507e2 0x1e4c147c3b5015e 0x2c20cec19d09c2 0x157c2e3821d193e)))))) (q (q (q (q (q (w 0x6760518503033a 0xa3c1a28505145d 0xfc406a84a30082 0x9c05180af020a) (w 0x8761da83d707aa 0x6743b184c5181e 0x36a0cec0b10146 0x9ce0ce82730f1a)) (q (w 0xa8c147c3870f69 0x9ce0ce84e104e6 0x6741398a3f0989 0x16b458d419d8146) (w 0x67409e8a59081a 0x67605881bb076a 0x16fc425894b038d 0x1c74282872084e7))) (q (q (w 0x9cc10f8c72870f 0x1cb42af88fc881b 0x2eaa34fc11b023e 0x140c0df8563186e) (w 0x9cc39180da8ec3 0xa4c0dd80a30ec2 0x2c41da83d7084a 0x251a139c19d0c56)) (q (w 0x1032149c0ab0232 0xa4c1d5883108a2 0x6ec051850304e6 0x9ce0ce862b0162) (w 0x18ac0588a790ec5 0xa4e0518273033a 0xa8c06d8527170d 0x20cc3b142938526)))) (q (q (q (w 0xa3c2338ab4881b 0x103415187b515fa 0x9cc14980af016a 0x67424a80b10146) (w 0x5c00782c884e7 0x23d461e828f8026 0x296421e844d0b5a 0x9cc09e84d318aa)) (q (w 0x6ec058819d0c56 0x16b42cf86028163 0x6ac13d8b9a833b 0x9ce09488228377) (w 0x197c124812f0e49 0x110422988148527 0x197e01a83de881b 0x702392c2111265))) (q (q (w 0x142c37841c18216 0x10f42268af68ec3 0x12ec288883a8f63 0x200e0ff81c68ff7) (w 0x3da411c0210999 0x3de2a289630b5e 0x171c313848317ed 0x2f3c0c648318bb6)) (q (w 0x20ce54c8b870aa6 0x114441848538a2e 0x202c3868a4f0e96 0x217e3ab88318162) (w 0x68a429c2a310a5 0x34c0a880570a32 0x8b43f7812104ba 0x217e130885310be))))) (q (q (q (q (w 0x19a2431c3bd171d 0x2e3c33083bd16a6 0x14c40e8826702be 0x34c3ad81f1003e) (w 0x8b43f787cb04ba 0x2bd461f87f09147 0x2fc37748fd941e 0x1fbc4b788a29263)) (q (w 0x2bb44124947845a 0x11443ab840b075a 0x3fc52788310e96 0x1bd4058874701a2) (w 0x34c4a3872f00c2 0x218a412c4e110be 0x2c2c57a83ef0552 0xa0458c82489063))) (q (q (w 0x218e23188fc90bf 0xfca47ec06f18a5 0x252e12e8947808a 0x25be2de845718b5) (w 0x16942d685cd1839 0x11240858b3294a3 0x29c60868a5c94b3 0xd0400980170585)) (q (w 0xaea170c2e505c2 0xf0444942e5820a 0x20ca53cc4570bba 0x20c2554c2a30a2a) (w 0x25ba418caf5128e 0x5a4a3c5db114a 0x30245d14ab581c6 0x1c644a3879295db)))) (q (q (q (w 0x2bee5548bb914b2 0x298c14d845b1615 0x1de4582c5db1646 0x2aa40588bb915f6) (w 0xa842988b8e95f7 0xfc258cc0d504ba 0x2e3a0f4c3ef03d2 0x8b46234b1b83e2)) (q (w 0x2e6e1b389d096ef 0x2bb25d5c5310e21 0x2eac31d8b8f020a 0x8b43e5825d03e2) (w 0x2cc55484e10f56 0x209657d8825015a 0x20964128bb71645 0x1244576c4531829))) (q (q (w 0x298c4fa81e30912 0x176c38686251646 0x202c3a389f58b8e 0x209455487570162) (w 0x2bb62208aec9017 0x119c57dc3bb07dd 0x2ebe08583929757 0x37a5dbc3bd07dd)) (q (w 0x1fc04940df8212 0xd4c1be80128127 0x4a446588cc86fb 0x3e42ff87890a6a) (w 0x1c3c05588e29197 0x922471c5bd04e6 0x2326094870f1192 0x28da0a0c6730281))))))) (q (q (q (q (q (q (w 0x8b44664bcf8b76 0x92411889a297eb 0x31b426983868463 0x303e282879697ef) (w 0x25ba106c0810419 0x145434f4c1194a6 0x148418a85889827 0x78a60ec3e507c2)) (q (w 0xb82617c5db055a 0x30c607c8c310bba 0x232a61bc5dd01f1 0x232e2de88e30b5e) (w 0xf9437bc2cb0ded 0x180c30285af0a6a 0x2ac465827911c7 0xf72139c5bd04e6))) (q (q (w 0x2ac27a48cb8b5e 0x298a27ac5bd07ca 0x12445294c3d88ea 0x29f407f88aa987f) (w 0x22ae224840b1666 0xc5c10382dd029d 0xf841f28c1d0632 0x87c54085a9036e)) (q (w 0x1c6412280ab192e 0x16f42ed860304f2 0x53e0cc874b045a 0x5644568ad9038d) (w 0x147429f85ad0bbe 0x2cc298863a82b3 0xa8414e8671015a 0x1f2c0c380d101aa)))) (q (q (q (w 0x5646184317845a 0x2b660ab88b494fb 0x16a41d98b15124d 0x1d6c14d80ab07ca) (w 0xb1a1f2c5bd0f96 0x11fc2b549278682 0x2c5622d83f28ad7 0x1d2a60ec0850711)) (q (w 0x30fc63d4c538332 0xa6c5934c5594ea 0x1244244871a964f 0x1cec59688cc98b7) (w 0x304c4a34b2d8b7a 0x2cb62ed860b165a 0x2cb43ca8c5b14c5 0x2cb64f885db045a))) (q (q (w 0x110462dc4890d09 0x1c6e64a8a750e36 0x115c4714c698e9a 0x2d3446680ab04f2) (w 0x8b42de874316d2 0x31b60fa880c91c7 0x9e426482cb07c9 0x115c3e686030a6a)) (q (w 0x176c5968505096e 0x317a1f2c5bd11c6 0x1f362ed8a75187e 0x1f3440a840d18b5) (w 0x1c2c3a1872f13e2 0x13fc427855c881b 0x154c44e47cd8db6 0x1d3c53a84ff182a))))) (q (q (q (q (w 0x1c344f889f5185e 0x10340cc85bd0eae 0x12dc4de440d88ae 0xabc1f2840c913b) (w 0x8b45ad8b2c87cb 0x27c463483e50e72 0x1e72206c3e50e3a 0xf9420688e3855e)) (q (w 0x1cdc1398c5287cb 0x115c1f2878918d6 0x16bc16d84f484e7 0x83c2c343e581f2) (w 0x103625082c10716 0x13d65748acb0ead 0x18442a981050819 0x9e407c85cd0a7e))) (q (q (w 0xf9427a84631012 0x9ca206c27308ae 0x115c2068c5307ca 0x5c16484dc84e7) (w 0x1104009800f05c2 0x232c30143e588a6 0x26fc386440d8b7a 0x114e5e58af48883)) (q (w 0x128459a8afb0d69 0x22f40828b31068e 0xfa42f386250e86 0x1cf424a82730162) (w 0x61622b818489bb 0x1c3a27ac9cd12a9 0x8c609488cd0462 0x34406a805b13a1)))) (q (q (q (w 0x16be02f88b680b7 0x127c24e81071339 0x127605885e712aa 0x1eaa35ac5d51001) (w 0x24641c8470f93ba 0x19ac02d86a50946 0x1894387849c80b7 0x204a24ec49504e6)) (q (w 0x2bec24e46a58432 0xd9e1b383f2893b 0x127624e88138942 0x115c06382951241) (w 0x1276082849c9197 0x127624e8105068d 0x254406b89971335 0x16e285805b00be))) (q (q (w 0x484094894f0ead 0xd241a284d09243 0x16c49084f50946 0x118422e87ab020a) (w 0x179c312849d08c6 0x142c24a82730162 0x1894471405b89ba 0x16e02d849504e6)) (q (w 0x329a24ec5530b09 0xd9c4aa44dd85d2 0xd1c25080b10bce 0x15c4c643678e1e) (w 0x146c26a8321171a 0xeec1f682e905b6 0x16f4312853f06ce 0x12841c5849f084a)))))) (q (q (q (q (q (w 0xd9e02d849504e6 0x31c13c824917d9 0x16b45c689590156 0x146c5f184d50242) (w 0x179c29f845705b6 0xd9c23184bd0b7a 0x2caa02dc10500b6 0x2ba2125c5b90496)) (q (w 0x9e42f6436788ae 0x18941f6c8f5084a 0x13d629f85db15d2 0x2b431e45ed8eae) (w 0xeec21c48e38166 0x10e6250849f07de 0x157446983eb0ff9 0x10e4230845d0bb2))) (q (q (w 0x18bc31d86db0d62 0xa742988b8f0c66 0x97405980ad0542 0x179c52787cb01aa) (w 0x182c02d816b0162 0x193a1f5c105045a 0x176600e8439976e 0x294c0cc870d12dd)) (q (w 0x176422d85db0c4a 0xfac52780d50a62 0xa5440f43eb8162 0xfaa2ecc457018e) (w 0xeec5cd43eb820a 0xfbc250849f068e 0x1992358c70f07e6 0x1cfc16046658d2a)))) (q (q (q (w 0x18ec5c78a0b1812 0x2b412e81bb0542 0x41411683170f96 0xc5e0c78b848377) (w 0x1a8432281b500c6 0x139c40f879d0b32 0x6d61de87ab02d6 0x13ec337834318ed)) (q (w 0x1e9448485170cc2 0x7c414e82e9036a 0x8d449e83f102a2 0x193c14a83bd16e6) (w 0x117453c81bb0eae 0x1ac422b845b08c2 0x2ac3d58531003a 0x41452782af01aa))) (q (q (w 0x5ac05885e707d6 0xb6c19041b580b6 0x1045e841bb8a3e 0x3441f783f3003a) (w 0x4bc41143eb81aa 0x147c41d412f916e 0x252c3a982c08c8b 0x19fc13c822d176e)) (q (w 0x1a86282849f084a 0x176c29f83ed15d1 0xd5c1a984d487db 0x1384157876286af) (w 0x116c38e8c108d63 0x5ac2de86a109ea 0x6d4282850300b6 0x2fb2350c6250bb6))))) (q (q (q (q (w 0x179c30586a108ae 0x1352350c1b50a0a 0x115c16d80ab171a 0x6d428185bd149e) (w 0x1a840da86b10a7e 0x2cc0568b188d43 0x1d3c11688a30f96 0x16c0b5880b0d42)) (q (w 0x27c438e871a8d43 0xdec422470f8c4a 0xf942d385fd0aca 0x32742698ae911ea) (w 0x1c3c31285db027a 0xf960da850500b6 0x6d402d85d90d61 0xfc20dac6a107ca))) (q (q (w 0x193c1de89090cce 0xfac00e853108c2 0x5ac05880d101aa 0x1a840da823d00b6) (w 0x2bd427283f280b7 0x16e082805a836b 0xf9624f834712a9 0x2e3430380ab18c1)) (q (w 0xfae09085ad0b7a 0x1e2c39b8b550e95 0x17f631581988bb3 0x2d9c22d8a391155) (w 0x1764333c62b0892 0x1ee45dc45d980b6 0x16c3c582730e6e 0x18ac0cc85d884e7)))) (q (q (q (w 0x155c309419984e6 0x16f407b4273854a 0x23c207bc40b0892 0xf0444a45d98aa6) (w 0x1e4c22b814e8d43 0x6320a7c05b1772 0x3a358c2a317ba 0x53a387c3950742)) (q (w 0x53e0cc86670d62 0x23a333c2f107e5 0x29f4477408f821e 0x1c6e31584d30892) (w 0x115c3588ae90f25 0x183c1f946b180b6 0x1ac239fc18d11a6 0x53e0cc814f0e36))) (q (q (w 0x29620ccc20f1571 0x53c02d878b0c56 0x1ac60c78928829f 0x42409086a50df9) (w 0x1cdc40588cb129e 0x53a352c05b029e 0x6143c9471b9016 0x53c429805b0e36)) (q (w 0x2ee458241858d4a 0xa8c41946a58f26 0x61428186a50ea7 0x12aa02dc14f00b6) (w 0x17f402d418581fe 0x8040d0405b8e36 0x10c0e388f709be 0x16ac11c82370586)))))))) (q (q (q (q (q (q (q (w 0x14442de87e88087 0x16e02d814f0976 0x86c0a7c6390ce9 0x137e15187428403) (w 0x17f623d840907f1 0x13f2352c27912e9 0x17d228cc2fd0a32 0x10141fc471b885e)) (q (w 0x288c3a847e9877e 0x214e08388c49047 0xfe2455c561121d 0x54c12048cb8b42) (w 0x23de29a8a228483 0x243e23b843b0955 0x1e443bb87450f35 0x2cc120825c8e8b))) (q (q (w 0x59a490c22d015a 0x253e27c84f700a6 0xff24aac43d151d 0x10f448849598b36) (w 0x47408f85b892df 0x2636239896e92eb 0x265e3a380b10e91 0x266e02d80b10dbd)) (q (w 0x5400680110e2e 0x25be23b896e937f 0x1d924fac2f707f1 0x10244fa476588f2) (w 0x102447549f588f2 0xb0c36389fe91d7 0x4c00b800f181a 0x2c457b4a398812)))) (q (q (q (w 0x16cc1fc4a598012 0x2556239895494eb 0x17f2465c59b1195 0x110c35045fd8b92) (w 0x35400e80d08d43 0x57417888b494f3 0x291c4bd866c916b 0xebc112809894fb)) (q (w 0x172423d885c844b 0x2f140298aa690bb 0x172c17c88aa80a7 0x48e14381229157) (w 0x5fa547c5350bed 0x10a41994ab983a2 0xfc02084f09597 0x84c4ce4b0581aa))) (q (q (w 0x8cc01f8b909633 0x96c12f8a7901aa 0xfe2596c93d13f2 0xfe22d5c5ab0b6e) (w 0x1b9a598c2c5058e 0x217614d82a310ba 0x1094217871f0dbd 0x2854316858a8e3f)) (q (w 0x4044624a158a2e 0x164447b84d8918b 0xa0c12482450242 0xcd41a98b9691ef) (w 0x2c402d876c86a7 0x46c08f84fc966b 0x2d6e38b85cb05fa 0x2e5e24584851829))))) (q (q (q (q (w 0x265e3a4805b132d 0x19a25cdc43f0681 0xbcc423869117d2 0x26dc0e7817e908f) (w 0x8cc3344125824a 0x26de2ae86db04ba 0x2f460ab81f904bd 0x2f7623d87c50bf9)) (q (w 0x25d25e7c53f179d 0x2e6a5f6c3bf0b7a 0x176c5f64b9b889e 0x1f863f0846a97db) (w 0x2d6a5c3c2a3170d 0x10942fb4c098a2a 0x2fb62e48bec9823 0x30be242848b0681))) (q (q (w 0x23d62ed862511e9 0xd02551c44f1545 0xee41eb4c3f90ae 0x46428d883a8773) (w 0x31c1294c53823e 0x1c3262dc119023a 0xa9c2eb49fb93f6 0x2dc4f2870c854f)) (q (w 0x279608c811d0156 0x15de391857705e5 0x1c32276ca0d09d9 0x279605b89e50b7e) (w 0x222a4e5c4291395 0xa0c4fd488b885e 0x27ee08c811d04f2 0x2836223843b0681)))) (q (q (q (w 0x1ea62fc0b71145 0x2d431d43ad875a 0x17041f14c61815e 0x17141ee4c69880a) (w 0x104421987e098d7 0x31ce03a80ea98e3 0x1a262e284250d11 0x17842f1856d15fd)) (q (w 0x298c2af85170b5a 0x163c1f8456d8c52 0x28ce2e28a3295ff 0xafa1d1c3a30641) (w 0x2b43194c75980a 0x12dc0fc82bc98f7 0x24f43e5864e83f3 0x5dc0e58228857b))) (q (q (w 0xb0415d826f0ebe 0x7e625b800303f2 0x4c40b7855d11bd 0x18e42e786e30cb2) (w 0x9ac00189290ce6 0xc2f584ca8007 0x9ac0c789fd1252 0x16645a9841903f2)) (q (w 0x35406880ad013e 0x19c0494003896e 0x27e45c88cc8127 0x5be1cd83a712d5) (w 0x7e64848c4d176d 0x942114c42f0f5d 0xe6e2df85b10bf2 0x267c63b83951731)))))) (q (q (q (q (q (w 0xb840b78ab6874f 0x3c4076862101c2 0x1c2422580c707be 0x197a076c0ff0202) (w 0x33c373416f8072 0x8b45634419819a 0x2d0406387568bd7 0x1de459085f98242)) (q (w 0x1b8e63389da8cbf 0x1d7e22a8443001d 0x127c38480ff0121 0x116c07a84251232) (w 0xb41df83f902de 0x5240eb82fd080e 0x1d0c1f48005029a 0x236a048c5cb0c42))) (q (q (w 0x3a07ac5cb0606 0x5260b784470876 0x1e4c20280f50832 0x5ba048c3bf0122) (w 0x22e620284190896 0x2443a18c870ead 0x2441f480048123 0x24645c87930e86)) (q (w 0x1d0c1f480050299 0x11544b548b98cbe 0xffc1fe841d06fe 0xefc0b783e30b36) (w 0x22e420380350072 0x5be3bc865f0122 0x5241f1847912b1 0x52620283bf006a)))) (q (q (q (w 0x25ac37384790609 0xf8c223843b0182 0x5240a685c518d6 0x1e920a4c405077e) (w 0x11f439689ed1692 0x10143a1879d0242 0x1e4c0a480390596 0x1de432f809102de)) (q (w 0x1e943b188208123 0xefc09087eb0293 0xe420c82cb0f3a 0x5243ce4039880e) (w 0x1de432f80388293 0x10740528b8c8073 0x62c4b586e70a32 0xe541d0802d008e))) (q (q (w 0xbf4479831d0646 0x1d8c20385cb0d6e 0x17144f040a58a06 0x5be2de8ad2829b) (w 0x652182c5f90ef1 0x12dc27887df03ea 0xba418187a5032b 0x232a1bfc3650f56)) (q (w 0x110c4b5837f091a 0x14e4614827f08aa 0x10942e289230eae 0x48418283df07c6) (w 0x24401c80a5077e 0x2463bc865f0f3a 0xefc048816f0f5d 0x1de420387790072))))) (q (q (q (q (w 0x7540e782c08073 0x2961e1814c8123 0x2b4059827f0481 0x9743f7884d0246) (w 0x1eac3ab814d845a 0x1d0c02d87af0242 0xc04033832082df 0x17c5c9855c860b)) (q (w 0x5fc0c08ba51366 0x2b640ab82eb16e6 0xc161d7830486ff 0x24643c9840b13fd) (w 0xc0428a83050e12 0xfbc5de83f08a33 0x14dc20789690bf3 0x13441d385950b26))) (q (q (w 0xb2c51282d5099a 0xe9e28a84e10242 0x29b416584cd0f39 0x13461d9859307c6) (w 0x27dc1748805097d 0x8841f881510522 0x193c08483bd16e6 0x16c3d7814d0e5a)) (q (w 0x1e1c0b787ab0242 0x5ac13187790072 0xebc3d285150156 0x264453c805706fe) (w 0x2464082870901aa 0x12fe09080390f0e 0x27fc16d83a70f39 0x4843d5837f0f4a)))) (q (q (q (w 0x102c0b5805b0f5e 0x13441f88a8505d2 0x2ac25f87930816 0x5ac0b785c50242) (w 0xdfe3bc80390f0e 0x102c51e81dd01d9 0x3443c980c70896 0x5ac0b7837f149e)) (q (w 0x3b63bc80390f0e 0x204459582791821 0x14d437383c30182 0x51416d8bf90a32) (w 0x1ebc0768ca916d2 0x5bc2e2826300b6 0x1de401c878702d6 0x86c14e814e81db))) (q (q (w 0x163409e896c829f 0x48442685f30eae 0xfbc5888bbc82df 0xd2c2c7841515fe) (w 0x77626185f70be6 0xdfe2f9858d099d 0x14c406989090175 0x194c33088490002)) (q (w 0xa7412e8c050cd2 0xdfa000c25b0542 0x4142853903ba 0x27e205dc5050bd6) (w 0x203460281dd820a 0xd2c142869b175a 0x2fac2f984cf06a2 0x1d5c09e879d0f56))))))) (q (q (q (q (q (q (w 0x3b43a181210bd6 0xdb411985950b22 0x1ebc3e4859707e2 0xe43c3877900b6) (w 0x2854082886c86a3 0x9440c8819b0f26 0x9e42f780c7032e 0x14d43ab85c50f5e)) (q (w 0x2dac15081dc8323 0x17d458084110ce6 0xd4429c85370322 0x1f241f882e906da) (w 0x8ac2c885970466 0x1e743d587630176 0x1ebc2f58757027a 0xe43c3877900b6))) (q (q (w 0x2ee07687430242 0xd4426685371345 0x4f43ce8595046a 0x3542988a4f0eae) (w 0x17ac0768743020a 0x16c3d780bb0242 0x64601c87870ef2 0x2d144e681f9171d)) (q (w 0x227440641979246 0x65c29c85370002 0x96c12e829d0542 0x35453c85310322) (w 0x1e743d58105148a 0x1ebc2f58757027a 0xe43c3877900b6 0x2ec07687430242)))) (q (q (q (w 0xe040c985848323 0x13840a482cb15c2 0x14e400085210756 0x4f43ce87ab0a6a) (w 0x16c3d785eb0eae 0x1d0c09080390f0e 0x6443c9840b01da 0xa1400041498ef2)) (q (w 0x1eac0a4816f168a 0x17ac3ab813d0f3a 0x1e1c3bc805b0f5e 0x3b43a181210072) (w 0x148446340018176 0x13341f882cb05d2 0x102c00085950b2e 0x1e7405d81910f26))) (q (q (w 0x1d0c2f58757027a 0x16c3d7812101da 0x601c87870ef2 0x18ec33b80590435) (w 0xaec0f686710cd2 0xda41c840398582 0x27fa05dc4a3093e 0x110c1f040ed85fa)) (q (w 0x5be225852e8293 0x128a0c8c6291389 0x3a0c9c42f0016 0x30520cbc6c705ee) (w 0x66e20e837b06aa 0x9720eec43b1829 0xea44f941f997d6 0x4242b48c1500ee))))) (q (q (q (q (w 0x33c0668b3086a3 0xe9460a437f93da 0x73415d43998732 0x10561198240874f) (w 0xf5420d82cd1151 0x97432a859701b2 0x36615482410ce2 0x106e22d846311a1)) (q (w 0x305225fc3a11455 0x3d407688dd05aa 0x1fdc0ee40f5877e 0x297c2e0837715aa) (w 0x3d620283bf01ea 0xc720eec54117f1 0x66e47982fd0336 0x2b541d084431829))) (q (q (w 0x40c06b44cd86ee 0x15c03786f509a3 0x2c8405584cd064e 0x1d3c284872f05b6) (w 0x140c16d83770336 0x1bc42a86f48337 0x3052266c98700ae 0x13341d0837b090e)) (q (w 0x66c52f8c6f11e6 0x3d43a5419b880e 0x11541ee40f58336 0x1d2405187468337) (w 0x4fe09f864486f7 0x21b2266c4510e95 0xe0a28cc74b084a 0xe0e3a585190206)))) (q (q (q (w 0xe0e1c1843f0731 0x35a28cc7c50f7d 0x8e02e808b0046 0x315a02ec54317f1) (w 0x297c17b8c150fb6 0x18ac076831d12aa 0x265c28183ab0812 0x14be42b89968117)) (q (w 0x157c5cf8b9714c5 0x265c28185db0c4a 0x262438682968ad3 0x265c17e8c6f0b96) (w 0x7bc249464594be 0x180a329cb870546 0x194a32fc6070ae6 0x10b423289a90dc2))) (q (q (w 0x14143a884a30942 0x265c07a87470e9a 0x297c2b48757020a 0xa8c01f825e8cc3) (w 0x2bc06a86dd0c6a 0x287c23280d10ca6 0x2d1a01fc105093e 0x1b7627e86c782a2)) (q (w 0x1b1c2d6865f09f5 0x109424b86dd0b3e 0x14142818661007e 0x191417e85cb0e9a) (w 0x1d5c4cb80f50e8e 0x277a01fca5f0ad2 0xeac204808b16c2 0x191401f874b179a)))))) (q (q (q (q (q (w 0x297c17e80f50a06 0x215c60a403f932e 0xe5461b8c148117 0x140c25f858b0706) (w 0x30522b4c03f0a7e 0xe841ca852f8a5e 0x25940e689288b3f 0xa8c15384930576)) (q (w 0x154c3a881050bce 0x140c29f859f0b0a 0x1d2c2b486250eae 0x30522b4c03f15be) (w 0x2ffa2cfc487091a 0x310416f872f0a12 0x191601f853f097a 0x320428484bb0e9d))) (q (q (w 0xafa330c5030e5e 0x2f344c646c7820e 0x17b236ec9970e96 0x41c36385ed8546) (w 0x1efe06686ee8ec7 0xc941c287d50096 0xeac3868197182a 0x12e2c0844d0812)) (q (w 0x2f3436e83ab11de 0x177c32285030e96 0x16ec29f8661115a 0x15a44cb870d007e) (w 0x198411386f50ec6 0x16ec29f8569041e 0x2bb201fc503007e 0xdde4cb837715aa)))) (q (q (q (w 0x4141c2c5ed0925 0x1d2c4fa87da8ad3 0x169c10789970ad2 0x146c2dd8c810b66) (w 0x9e459c45698a7e 0x15a447786070e96 0x14fc2dd8c810b5a 0x2c922b4c20f0a36)) (q (w 0x1d8a2f6c53f0b76 0x191611386f5041e 0x1d2c5e686dd0095 0x17b43228383132e) (w 0x22b437a85df0202 0x83c2b48c41044e 0x12e28d853f0e1a 0x2b7c3a5851b0709))) (q (q (w 0x4143a543838096 0x15a60258adf070b 0xe3437a854b0115 0x12844c08b9506ca) (w 0x265c3a889d3068e 0x13d43ab89410706 0x2b7c3a585690a36 0x22e1bb87470096)) (q (w 0x2fca2a5c58f17a5 0xd161ea83d7068a 0x125c2c285530a96 0x177e23287510716) (w 0x17b61e989b51225 0x215c386835101bd 0x2fc440640df932e 0x16121a8c2170426))))) (q (q (q (q (w 0xd4437a83af01be 0x1d442a583d90156 0x16141d08c7c81bf 0x215c2f680df0aa6) (w 0x2dbc251842d1352 0x25044cb87510bbe 0x13d43ab808b08ca 0x2b7c3a585690706)) (q (w 0x146c1bb87470096 0x225a025c4bd0a7e 0xd8a045c06f00ee 0xb0206fc2d900f2) (w 0x274c25c8b95031e 0x127c2508757084e 0x7d4044845b091e 0x41c3ef89bd09e2))) (q (q (w 0xfc3a8807b0e96 0x1d3c25b82f705d2 0x1bd4025874d05fa 0x33454b87470686) (w 0x116406f86ef01ba 0x215c0cb83a10a8a 0x2264cb82ff0e1a 0x109c33784b91421)) (q (w 0x17244d342d9893e 0x18d416789c686a3 0x1d5c4a089ab1316 0xc5c16c845b06a2) (w 0x1f7c4de89fd0aa6 0x3fc085874b160a 0x37c377809b0112 0x151454b84590e8e)))) (q (q (q (w 0x215c0cb83430742 0xba401f870d0ea2 0xbf43a784b705fe 0x12c3a685e7132e) (w 0x1f6c25440898dea 0x1d2c5e683ab0812 0x148454842cf932e 0x15fc39742d9875e)) (q (w 0x1f7c2a983510eae 0xfc174804b0e9a 0xdde4cb82fd0e9e 0x1bc2c289390341) (w 0x5441bb8521044e 0xfc3ef84f10aa6 0xbf43a784b705d2 0xebc025874d132e))) (q (q (w 0x24940d043778112 0xe0e03782270a42 0x12dc1c18151120d 0x148403783270596) (w 0xba4025874d007e 0x2241d782fd0e9e 0x2264cb837707ee 0x12dc174803f12b5)) (q (w 0x1d344cb82fd0e9e 0x226044872f0096 0x1d2c19a847d059d 0x13343b242cf932e) (w 0x2f3436e82cf182a 0xb3e4cb874b0812 0x325c30280e518f1 0xa5c40c8c15088a))))))))) (q (q (q (q (q (q (q (q (w 0x26b41a8820b0e1a 0x123c3ab8625132e 0x1e82072c9970eae 0x1acc07743778546) (w 0x1bd403b81090126 0x31621bbc27906ee 0x24c4f986ef052e 0x214c37a80770212)) (q (w 0x1c3422c80df06ee 0x1cbc16785450742 0x1ffc3df409381ca 0x2de41ec437787f6) (w 0x1a443e83210596 0xa8c4604383807a 0x166c2d2860707b3 0x1bbc1e380cd0806))) (q (q (w 0x1b5419981050706 0x116c4d4845f08ca 0x2243a689970ea2 0x179c025803f059e) (w 0x26640c743838a42 0x2e520d4c2890352 0x1b6c0d482c10426 0x19ac337899d0cf2)) (q (w 0x22a0d4c4a113a6 0x6a41c686f5044e 0x1d4408289410942 0x37c1c183a10686) (w 0x2a5c3a3809308b2 0x265c1a183a10a8a 0x179c025874d007e 0xdda045c0e5059e)))) (q (q (q (w 0x22c297409388b6 0x13fc0ab8bca8117 0x172c290874f0e5e 0x24e049841b005e) (w 0x26ac4ce80590c69 0x3444ca80af01bf 0x39650f845f0946 0x13b2144c105059d)) (q (w 0x19ec2a9874f096e 0xe0e1b283e9072e 0x24f403e80230c69 0x13b4582860f0aae) (w 0x194c011c693096e 0x1b8434983830dea 0x10b432689a91356 0xa240728497169e))) (q (q (w 0x1d4404984070e8e 0x2243a6899707d2 0xfc045839506ca 0xd4203ec04b059e) (w 0x1f43ab40938aca 0x1f64cb808b0126 0x1d343a886b50351 0xfc1a3808b06ca)) (q (w 0x40c16785e70096 0x1d5c04483970dea 0xb3c4cb808b0126 0x154c15186168353) (w 0x22c04987570352 0x123403e81a9932e 0x185203ec08b132e 0x109c4d4800701b2))))) (q (q (q (q (w 0x19c44db88470baa 0x2fa459d8bd1101a 0x55c09584ff024a 0x12dc1f487510e5e) (w 0x1d3c01f83b311ca 0x1d1c2d485b311aa 0xd944cb807d077e 0x12c3a682cf0116)) (q (w 0x192c01186f4800f 0x1a4c33784970706 0xa244d5845f01ca 0xfd404987570352) (w 0x2394003852113be 0x1d3401f83e90ea2 0xd9419a80890096 0xefc3a383b3072a))) (q (q (w 0x23543a782cf132e 0x1f42d4808b0b66 0x15942458350800f 0xfe28788aa8047) (w 0x289a025c30714d5 0xbec0dd407d820a 0xb540cd408980d2 0xffc1fd859b0b3e)) (q (w 0x33c1df840705fe 0x24e06289308117 0x305206cc4550b3d 0x33c3df40e5888e) (w 0x3640fb859e8257 0xff421080a881b3 0x1bbc1bb812b032e 0xefc386808b05ba)))) (q (q (q (w 0xb7409540a981b2 0x2a41f0859b07fa 0x31b2054c0d9077e 0x1fe412d825f0466) (w 0x66e543845f1152 0x75429b8a8708ca 0x1d543a687d310c2 0xf7c2de85c1084a)) (q (w 0x1d443a580a907c6 0xcf2054c44b077e 0x65c16e8423014e 0xff402880a7877e) (w 0xf7c2cd859d1196 0xefc38680a907c2 0xb8c09540a981b2 0x3642cd83fd07be))) (q (q (w 0x11541df80a91506 0x22c04940a98152 0x110c44940a98152 0x4ae0e682be81b3) (w 0x4141518b2d00fa 0x1fe03f809480fb 0x29a054c4070151 0xf841ef859d05aa)) (q (w 0x25c404583f90126 0x17241df870d080e 0x1d5c24780a90eae 0x2cb2045c4250152) (w 0xb942498093839a 0x6a631289f0814f 0x18740f1820b1089 0x1c3aa41e38bb6)))))) (q (q (q (q (q (w 0x39621d80e48417 0x12dc4708b051721 0xb3e0598c7a8513 0xbfe13881d91005) (w 0x22dc059801f0fdd 0x8601082d086ef 0x14442e184bb1469 0xf261e4883c8707)) (q (w 0x21921f0c5c31469 0x30c01d43e3878a 0xfde2f188d887eb 0xffe39980b10e69) (w 0xb862e082e109a9 0x2052018c03106c5 0x1721b1c43b088e 0x203202ec5c105b6))) (q (q (w 0xaec2fb81ed0692 0x106e523897b0582 0xbd617a86651091 0x42c3e7881915ed) (w 0x16c4b78451052a 0x1086405862b0162 0x17cc60c834f107d 0x17d420885cf0fa6)) (q (w 0x1fe412b83730b9e 0x18a450684a8888b 0xefc4b0847b0756 0x171438644cd880e) (w 0xb9429689fb09eb 0x1ca426687190a5f 0x3fc41644cd97da 0x152e314829b0576)))) (q (q (q (w 0x13d64fd828309e9 0x1c641d5840b0a96 0x1c5c4cd87290a5e 0x3400a829b099a) (w 0xbdc28c44cd8022 0x10242548b9b0aca 0x14be31483ab08f6 0x170c12a889f09b5)) (q (w 0x28c1da8503070e 0x152e08f8119023a 0x170c38e83870511 0x2ac05780b504aa) (w 0x1c64249810501a2 0x1c342a586e90a5e 0x9e413e8283050a 0x44006811d002a))) (q (q (w 0x304c39087230232 0x140c567454b8c16 0x286c38b8b9b0146 0x1c6400c86290a5e) (w 0xaec10781050202 0x5414d854b0572 0x13343898011001a 0x14fc28d87a88a97)) (q (w 0xf5a2b4c11f0232 0xf8c1d9834114fe 0x1ba408f811d12ea 0x5400680110162) (w 0x9e440c8c3e823f 0x47c2df870d0eb6 0x189437485c90046 0x1ca405885db13ca))))) (q (q (q (q (w 0x5426687130a96 0x1f7a08fc011001a 0x296a1f1cb3b15d6 0x11415e44cd821e) (w 0x634068825f14f2 0x298c0ff8630857b 0x139412f454b8322 0x1704526459f831a)) (q (w 0xae40e785f28bab 0x8140b345df850a 0x13627d8389009a 0x316a102c4490f61) (w 0x16ec42c45e38b8a 0x18562288a708bdb 0xeb2322c6250d55 0x146c25f43ad821a))) (q (q (w 0xc1628a8304897f 0x31a2076c40901d9 0xf0406c464b877e 0x153e22c854e81b3) (w 0xdfa0acc4d302b1 0x122c28c437f8b96 0xfde2d683f68917 0x50217ac04505e9)) (q (w 0x142427941418a4e 0x13ce1a08a3889a7 0x4921a9c35b06a5 0x6c458c41258a0e) (w 0x92e2e1824a8363 0x2e52021c11d0085 0x24dc53e41b18362 0x14662828b048a0f)))) (q (q (q (w 0xa2220dc9370835 0x14143cd42898a0a 0xeac0c8464d8f46 0x34c3818afc8ca7) (w 0x1fcc1da83d70696 0x1fbc0b888a28cc3 0x28c05b822d04ba 0x30a429a8ad682e3)) (q (w 0xa0c16583d3184e 0x2ac352825487a7 0x1eba332c0b10fe6 0x2f141ea8bd90ea6) (w 0x2c457e82e905da 0xbb60518503076a 0x19e63d788fb0521 0x1b3436782ed10f9))) (q (q (w 0x138425e816b0a1a 0x318c1f080430cca 0xb2c05185030976 0x1fcc2e1813d0a26) (w 0x19ba021c5130596 0x5c43ab42ed88d2 0x1abc23382ec82e3 0x1d543a885cf0f6a)) (q (w 0xba458a42ed8162 0x304c0b88bc50ada 0xbb20b8c04309c2 0x1b2c021817118be) (w 0x28c25e816b0a1a 0xc45ac404389c2 0x24dc5f940318a82 0x208a0b8c3d507ae))))))) (q (q (q (q (q (q (w 0x140c3a942ed8a4a 0xbe402644678146 0x12061d585610902 0x12ca0eec2d703b9) (w 0xeac259c43f08ee 0x196c502868e8a27 0xed4195842b0226 0x3c1628bc48227)) (q (w 0x12044b580170026 0x304c02180a30a06 0x7f44a7448188ce 0xc2332c58509f2) (w 0xb5c0ee85c3089e 0xc602183ab0902 0x10e31485e11879 0xf5c2c88b1110f9))) (q (q (w 0x11b42198b750d8a 0x1ed457e836d16da 0x2c43d783b5092a 0xc420780430903) (w 0x103c240403188ce 0x1e8c151859e8cf7 0x1a9601880b10146 0x2f4c2cf85270add)) (q (w 0x173c2b7c0a30546 0x167e25e867b0d4a 0x198233dc59116e9 0xbc45b98bdf016a) (w 0x2bf43da80a309ca 0x167c31485128cc3 0x8dc1f081c68a27 0x170c09e82550b6a)))) (q (q (q (w 0x1ca40558c250cf2 0x1a943d788fb01b6 0x1e9c3d185090e82 0xc405185030162) (w 0x19e61748afc8b3f 0x12f431481130901 0x19843d246a58b3e 0x12f40898031092a)) (q (w 0x198460646ab8b3e 0xc424a86ab159e 0x28c28184bf0a26 0x1a9425e859f0226) (w 0x308c5ec8506897f 0x1c0428681010d9a 0xfc4330836d0f3e 0x44c1da80a30f6a))) (q (q (w 0x12f42cf8031092a 0x313a25fc4bf044e 0x2d4057825d0cf6 0x44c57e80db09ca) (w 0x1cec39e83b50146 0x167c01884bd097e 0x143611388fc897f 0x15ba330c2851709)) (q (w 0x15be2cf85cf097a 0x54c62444bf897e 0x177c12f82650be2 0x7fc29a81c70f8e) (w 0x187c2c081db0536 0x2e0407f84dc82a7 0x7fe22d83ab05ae 0x3034567856502a5))))) (q (q (q (q (w 0x15bc3528ca903fe 0x1ed457e845b06da 0x5ac28983ab0a06 0x14243cf859f0e42) (w 0xc601880a3097e 0x1fcc06982cb1949 0x2bf417480a30a06 0x4040378b4a82a7)) (q (w 0x25e428184dd0642 0x61406a41ff85d2 0xca0c2c0570632 0x89c597809906a6) (w 0x4042578b4b0c52 0x25e41d5850301fe 0x2e2460783328067 0xcc06a804110fa))) (q (q (w 0x10942158433030a 0x2bc0ff82cb07aa 0xdb422d8153016a 0xed41e58afd0f6a) (w 0x2c4018864d0756 0x130c34740338146 0x28c215865b0226 0x54e241856c8227)) (q (w 0x6163cd850b0e81 0x13e20ffc4670065 0x171c2d6863103fa 0x6440ed8cb504cb) (w 0x140c3ce855f0c52 0x304c01883ab0146 0x298a018c03303fe 0x64413283198906)))) (q (q (q (w 0x28c281855f0c52 0xcc0ff8c130756 0x119e08082be86a7 0xd4c3d781130901) (w 0x1ed21a9c0b103fe 0x1eac1da84950d2e 0x7fc3d787b70226 0x76a018c0310162)) (q (w 0xd4c018855f0c52 0x28c28183ab0066 0xcfc0e9884c8063 0xb5c2794033850e) (w 0x1384076803f11ba 0x1dc4284873283ff 0x174420885f486a7 0x1206058876e8823))) (q (q (w 0x72c26544af8efa 0x144416f84da897f 0x9a6134895289e7 0x2aba27cc62b1485) (w 0xc2c3324513817e 0x12ec2e584f7027a 0x170c2878bf9146e 0x15be2728c448adb)) (q (w 0x167e058805b0ee1 0x1dfa20bc4170fc1 0x30ec23e859f8b3e 0x10242cf46658c56) (w 0xdb44f346658cca 0xdac1b487ec8cf7 0x1d0402d873286d7 0xc741ac89de8d2f)))))) (q (q (q (q (q (w 0x14240ab87c28d4b 0x2845f3893c8d57 0x196431c862f0466 0x271c01281d315b6) (w 0x65a050c4b71042 0x10fc211462f9546 0x10ec52040e181c2 0x15cc31144238782)) (q (w 0x1ad608187068d67 0x118c365c4e90fe1 0x41405346cd8e7e 0x1d0409e89ee814f) (w 0x1ca45a281570f36 0x442367cb7302a2 0xba436787a307ee 0x6fc1f8815108b6))) (q (q (w 0x19f41de8b73176e 0x7440ea87550c9e 0x28c39481c90502 0x18ec0568928837f) (w 0xa6c3d381bf0ce2 0x1ff20dfc29d0542 0x5cc22e815f0d46 0x2dcc5db823507e2)) (q (w 0x19cc31d8663077a 0xa7415086710cda 0x15c29881bf0582 0x1f43d78a7901aa) (w 0x4143d380a701a2 0x19f40848b2e82bf 0x5ce39480ad0eaa 0x1c1c0b9884d0c9d)))) (q (q (q (w 0x8540e58b850e82 0x6fc160815f0392 0x35453c80570a62 0x1f405380d10f5e) (w 0x29e05187a7020a 0x2cb20afc26f1619 0x5ce0d981ab053a 0x35203ac0750449)) (q (w 0x1a641da88bb03d2 0x2bc3da846108ba 0xed43d380d1016a 0x1e4408280310f22) (w 0x5445b941b38062 0x2bf427282f4837f 0x8960518b73127a 0x187217ac2d70745))) (q (q (w 0x1eba1d1c5e10912 0x1e143c88bc510c6 0x2acc590840b0622 0x1ac37281470182) (w 0xc1402e87fb0a06 0x14243d1818505b6 0x283c3d743118e82 0x107c11c85d50b8e)) (q (w 0x318c0648a330dca 0xba416d84bb0e52 0x110c59540c98782 0x3240a3803507ef) (w 0x1e1458483c10193 0x1d14190840705f2 0x7741828311064e 0x17043fd82db00ba))))) (q (q (q (q (w 0x142c0c285030796 0x1d041d785090f46 0x121c3718402860b 0x2c24188c3c50b96) (w 0x12ec01f82fd05ea 0xbd403389da85eb 0x6cc3c282fd0b96 0x12ec28183050eee)) (q (w 0x6143a085090f46 0xeac48c879085eb 0xc163a082f50e0e 0x1d0417a89190e0d) (w 0x102c55d8b0885eb 0xc1417a87910846 0x1ddc2e082db03ba 0x1e8c0c285030366))) (q (q (w 0xc8217ac7410a12 0xc4458482d70742 0xbf4182c9db0092 0x12ec2e5803f1202) (w 0x61417a87850a06 0x6163a085090f46 0xc1217ac4bb0621 0x12ec480803f0b96)) (q (w 0xc4622d8af4860b 0xe542b0804d02a2 0x218c3c8404d97ca 0x7740268b090846) (w 0x1e140d987770b82 0x1365e287af060a 0x108c1e080c90f21 0x1fec02e81dd1612)))) (q (q (q (w 0x1e140d987770b82 0x13417e82f90602 0x17621885f0809b 0x273a064c505138d) (w 0x27f407e4305842a 0x2ac590874d07c6 0xfe43a782e901a2 0x127c22d836911e6)) (q (w 0x3d43fa8a4712f6 0x2a420387570b92 0x4143a8808b077e 0x42428640f58e8e) (w 0xd0c3ba8c150dea 0x1a6c602849281fb 0xe2c35080fd0362 0x127c251836908ba))) (q (q (w 0x4143a88a4712f6 0x3d43a4872f0e8e 0x143403b8c1481fb 0x1bc1d781090132) (w 0xb0410782170dea 0x1d4415e8c05050a 0x1a6c35080070eaa 0x1cbc3a8849908c2)) (q (w 0x1c3aa84310852 0x85e3a3808b0e92 0x7960f283610aa1 0x63e29c818f067d) (w 0x187c1cc81db0a95 0x18a4386855f0086 0xe663148b6686c3 0x186220fc66b123d)))))))) (q (q (q (q (q (q (w 0x4144b94423891e 0xb8e17183de89cb 0x1862286c10b11d9 0x3184338454b8b3a) (w 0x175608289568ac3 0x16cc537802d1075 0x1a665b1864e8c3f 0x1b5c199853b0cb5)) (q (w 0x1b3e048833e8d47 0x1b5624f842f0415 0x5ba2d1c5a30c0d 0x95c22d86dd8216) (w 0x1bbe05489970eaa 0x313a20dc41b0945 0x1bc0dd470394f2 0x19cc35141bb875e))) (q (q (w 0x11943a8819a8e3b 0x66e3a3842f10e2 0x173c5ba85971585 0x17d42f881d50336) (w 0x66e3a3842f0b9e 0x1d3c3ab86791789 0x6cc2848c6f1526 0x1d1c3a4899706f6)) (q (w 0x2c7c3a7437b8e5e 0x19e6397850918de 0xdbc2c88b83136d 0x97c355825d0542) (w 0x1d1c2178751174a 0x123c08a874f02ae 0xdec3ab86790e5e 0x19e6150863886f7)))) (q (q (q (w 0x1d2c105819b06f5 0xdee5dd874e8337 0x2d8c0a8815705d2 0x34453c864f16e6) (w 0x41407a89910e92 0x1d2c0cd83cb0eae 0x2a4c3a440f58e5e 0x66c3a580f50152)) (q (w 0x1d2207ac0070eaa 0x14843a580a910c6 0x1b3457a419b81ea 0x118c0cd874f036a) (w 0x66e3a580a90e92 0xb6410786c70de9 0x14d4290862d0b06 0xa8c3fc855310c2))) (q (q (w 0x1d540cd8747085e 0x1d2c30580f5000e 0x6d62a085848337 0x54417482eb06f5) (w 0x1d5c2308af507e6 0x18a1bdc74b0336 0x35453c86490a62 0xccc00580fc8b07)) (q (w 0x3d40b587510b06 0x29141bd819b0eae 0xfa44cb87550e96 0xccc43e80fc8b07) (w 0x3442988583071e 0x5ac3a88a4501aa 0xdec0cd875701ea 0xfa44cb87550e96))))) (q (q (q (q (w 0x1d2c3fa874b020a 0x193c10b8bb686f7 0x3540688a790a62 0x5ac1bd842f070a) (w 0x1d540cd875701ea 0x85e3a583e9132e 0x127a1bdc1050da9 0x4141bd87470116)) (q (w 0xdee10b87490e96 0x22c00380fd0ea9 0x1d5c07a816b0e8e 0x1d2c10b87490336) (w 0x1a8c2ca85188117 0x141c3398a0b0c6a 0x2bc05a8a4712f6 0x28043a78c2301a2))) (q (q (w 0xda4461865b0a6a 0x10bc0c984e50716 0x1d5c07a87510e1a 0xdec22d82170336) (w 0x82c3a5808b020a 0x3d60a889008117 0xa8c04583ab0ddd 0x145453a8a6681fb)) (q (w 0x1ee43a785cb05fa 0x1d543fc847d0aa6 0xc43a480070812 0x22c15180fd0e8e) (w 0x2c2c3a440fd8e5e 0x66e045845b08f6 0x22c0cd851506c1 0x22a0cdc0fd0eae)))) (q (q (q (w 0x157c0cd821791e2 0x22c07e87570c52 0x55c10b825e8337 0xd842a98ba486c3) (w 0x66c3a7850902ae 0x1cbc07e87570c52 0x1c3448b40fd8116 0x1724045847b0c52)) (q (w 0x69c02481688337 0x88c28e8139033e 0x1fa435284a88093 0xba41d585210812) (w 0x1243a68a5f0fbe 0x18a407e82610336 0x22c23d85670aa6 0xc22024c74f0b92))) (q (q (w 0x102c1c08b6705aa 0x1d1c07283ab0a42 0x159402487490062 0x126045862901fa) (w 0xb6410784670de9 0x18a410b80fd0f5a 0x3122024c0490116 0x155c2aa886115e6)) (q (w 0x173c3fc85350bbe 0x207408086f481cb 0x4e607e820f044e 0x14843aa80e50b09) (w 0x1d1c09c80070756 0x3f404587510152 0x1243ab82a30e9e 0x4e65ed818c81cb)))))) (q (q (q (q (q (w 0x1d244cb87550ff2 0x154c3fc820a82d3 0x1d5c151816901ca 0x2102024c74f0092) (w 0x6bc4bd84330856 0x5a60fa825e81cb 0x95c1b980e50282 0x2a43a387f90bbe)) (q (w 0x1d542e788330e92 0x13843a882a3000e 0x1e07e80490a2e 0x12400381530ead) (w 0x1e045870d01fa 0x18ba024c4830db9 0x109455f408b8812 0x39631588268153))) (q (q (w 0x151430282ff0b0d 0x54e591877e81fb 0x3f20cdc36d09d5 0x298c00484a7094a) (w 0x2c8c021855f0ad6 0x21e207ec5db0e2e 0x11fc00441af8696 0x9c20f420b88ea)) (q (w 0x154c5fd87a2842f 0x1fc4174815102ae 0x57a17fca0f15ea 0x57e137860d0ce6) (w 0x1202137c62b1051 0x8d420a430980b6 0xd8634a82f28697 0xdee3c281b30eed)))) (q (q (q (w 0xe062178a1f1375 0x2ca21c2c0c50fad 0x11dc0704415816e 0x56c4b281fa81c3) (w 0x7ce15481f30aae 0x178424280e306e9 0x536094814c81c7 0x27a0fdc44b0959)) (q (w 0xd345014467884a 0x30a42fb84c708ff 0x163c05c83d5161e 0x8b4217871b1102) (w 0x17bc37b83de8903 0xf451744a5884a 0x9740f88c50894f 0x2032256c22d0f96))) (q (q (w 0x7da0f9c1f315e2 0xbec18e41f7888e 0xccc5d88c8889d7 0xd7e1af85508ad7) (w 0x160e28a82fd005d 0x1de2302c0b70c6d 0x1c5a306c7870062 0x2bda31bc7130062)) (q (w 0x7da34ac0090062 0xc43b841f78816 0x264c00346a58efe 0x11942ac87ec8d8f) (w 0x1b360e982488ab3 0xd241c88b5f0a75 0x1b562128b2a8723 0x161a36ecb350ef5))))) (q (q (q (q (w 0xc243be46ef966e 0x20841a680208deb 0xf2400b4021968a 0x1bde2c88a228793) (w 0x1292386c0b10ef5 0x4a449186f10156 0x12e067804a894b 0x912378c2850ce5)) (q (w 0x119c46446f78dee 0x1c5e148825088cf 0x1c5a002c005000d 0x10fc00747178156) (w 0xcec002471b889e 0x1c8e061892c8677 0x1cbe0588b290365 0x2bea21bc451086d))) (q (q (w 0x1d7c171474588ba 0xa744eb42e3801e 0x13ec1be83248e8f 0x1c343b6437d8646) (w 0x96c1a5825e8e1b 0x1d26141816c8697 0x6f20a4c3c10291 0x6f6116816d12d2)) (q (w 0x3ea3a5c8511445 0x31ca040c081055a 0x374040867d0522 0x30e41624081817a) (w 0xe7c01740bd8e36 0x3ee007892681bb 0x11e023804f06f9 0x24f44c889831721)))) (q (q (w 0xab6151872b0e4a 0xf2207dc01301f5 0x22a43e5423b8476 0xe7e141875a86fb) (w 0x17ca1e4c1511605 0x1d6a392c2871816 0x1d3611681231242 0xf323a7c47d0ef9)) (q (w 0xed456e423f847e 0x19e614e8678879b 0x5c2344c689000d 0xed435785f10986) (w 0xd5f 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,139649050722388),(1,257522661737884363819407638547),(2,1026874047126208553),(3,1474612),(4,981902380337037398),(5,68725181653069),(7,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(16,97926828775478587331739657),(17,140204712845519),(20,3136216737647807332357),(23,1044953874766020741),(24,15100207189),(25,69827377405997),(27,9003002018649834406021),(28,262461424355815330642527404036),(31,127008962699471),(33,140203236532443),(35,70126220915314025257164935),(36,140202833780944),(37,1040450275608510599),(38,9298203975272126283900),(40,9076798002144061571207),(41,140203236565127),(44,2147622919),(45,16980287575),(46,563017030879158349),(57,936845490254913669),(58,95118494408840),(61,1013430876867526816),(62,8523694177),(63,7674638256168252833927),(64,77077212170041940662968465),(68,8449568166842706763911),(69,68010268689594547740885152),(70,130857387729111),(71,1013431976714764433),(72,7315234848),(73,477415649455775776),(78,698235057862854988289532379194),(79,4612140932571314167849),(80,17614380569795091068424546575303483398),(81,6980034645),(82,972894630655205523),(83,1134975282798403671),(84,1013431976446263389),(88,16979255381),(93,12396648917279309037584),(94,8302030241950000758918),(100,59380540940356),(108,137453853434069),(109,58279955439636),(110,8560302679978654875781),(111,172881056634409856940206194585653076967428),(112,137454054760658),(113,77077138554231571340345476),(114,9335124485567065891024),(118,127008694264004),(122,127008962699303),(123,139103322153165),(124,1153060609606852828),(125,981900731069595794),(126,633902378470208089878615564374),(136,1148555359436914878),(137,68725584355413),(138,1148544913472413864),(139,4612172464368527114300),(143,17114325155),(145,562979093835259945),(146,463926289976598566),(149,34088954470432),(151,3837377684773577949189),(152,10773132750418941878276),(153,262473513614020486333089488900),(154,14315123789751604518916),(156,61029808267326),(159,1031448573777354885),(160,4095636594410358423596),(163,810742502202318980),(164,1098998720098902164),(165,1026915284316102788),(166,563008234316013609),(167,32038858730242633994928144),(169,9408979005958091751510),(172,9445872514449094074537),(175,37481238784529428497416236),(179,95668787273862),(180,7449591855),(182,34088887427113),(183,1013431976244936864),(184,309515236361441714717917298764),(185,483360),(189,995413179688255574),(194,138549740404841),(195,55528894382125),(198,5839044670),(199,4686036001857030864941),(200,9408884439714115485872),(201,563003285440143392),(202,2555846084784310768201623002365996),(203,981902929958592674),(204,11879309372),(205,4058752127208774164559),(206,1153060608063275196),(212,140204712829133),(214,15053110669932885622862),(215,68727664648261),(216,32039854998555396720246833),(217,138546787311701),(218,8781695140107338227888),(221,1031441425945141393),(222,32038748067791490533965828),(223,1368083),(224,1013431976714739857),(225,38387453479846891496267846),(226,50583239688245),(227,102266259734690),(237,1153052362061512877),(238,134155922612429),(239,1153061709118496958),(241,633902378470275654318923940002),(242,138554371768461),(243,120960709206197),(244,30831187460381592374026244),(247,1648378493358686257),(249,21103969149531606733569069677921321004),(251,123709353992340),(252,68726725247014),(253,9445746397715736731808),(255,127008962781399),(256,32038674262801896899411984),(258,1139534415615606868),(260,14966317178),(261,9408852910117939150934),(262,9408695258289840373905),(267,32039855012066195602448405),(270,53332488675413),(272,936844940499099784),(274,391859902060232723),(276,9372080965826292457557),(280,257522056647699677509469937670),(285,74357940935334443680751763),(287,302086991699690587105714937893),(288,32038674240281149647765508),(293,5071211536631588105249930264092837),(294,846777897163456660),(299,69827377741886),(306,631425288912419899384035377314),(308,499771),(310,262474118076930293647676858374),(311,9335065933273479381197),(313,69827176489007),(324,2150190464162686841557547969822724),(326,1148555360443424943),(327,124809201172684),(328,103915996954786),(329,32040260732335680246677510),(331,139100905914530),(332,490945691066671136),(335,38387896242240906133602348),(339,8523726907),(342,38388006936211196383404064),(343,8523620439),(350,47834393460768),(353,887298196832829572),(354,896305396087570564),(355,950348591616016516),(356,124804368744580),(359,216057591799814),(361,30225949706237499448532996),(364,140753461649553),(368,71335183677961896652873934),(369,8043753310768690528389),(370,6510067772),(371,1026937276964839556),(374,98964436107371),(375,468430992672677895),(378,70126220964855271566917800),(383,623990995489036090478053482537),(386,68722496970784),(388,139103522553943),(392,14965989414),(395,468429893160771601),(396,1153061709118496993),(406,4094124070),(407,972886384317898888),(408,9076843046387410395302),(409,1837526928123871308),(411,923326993851793540),(412,932334193106534532),(413,8412278300897062854697),(414,986377388634980484),(415,69827377856572),(416,119860593524899),(418,262473514868597264271750602830),(419,53332622811168),(421,477415648314859524),(424,1148557009174118615),(425,1035944473802907732),(427,9003056068993060839629),(431,1135037413527888044),(432,1824005133320118278),(433,8302030245798761267240),(435,140204712960213),(437,69827377635407),(440,38387490413869084560539692),(442,968383332164452484),(443,3557031941),(444,77380034150470326601253037),(445,138552828133500),(446,38387305887874955239399468),(447,8523395679932774629508),(448,309517050082244055185573969926),(449,127008962420909),(450,1098997070630109317),(451,126459139350633),(456,4021840612566875078672),(457,1013430876934627488),(459,1071978770998018193),(460,1148541614937571541),(461,9482766002593493065876),(463,8389042196),(465,1153061708849963198),(467,34088149164064),(470,123709823836305),(476,50583239294995),(484,1148545463832068135),(486,563003285574426692),(487,468396903785209861),(489,70126146709430938404036629),(492,12684615712),(495,990910679573102740),(496,1044961022799421613),(497,110621361542676137166618694),(498,307041169856085833996399394848),(499,9261364524272049627284),(501,626468994877572400713565511733),(502,77380661434352123494801440),(506,7231938918596048126085),(507,1031444725486993556),(509,999917878962077846),(511,1139528367697362984),(512,140202229817479),(518,77380587498748243787415740),(520,68725852823612),(522,563003285574426677),(523,262472306053440099686055247892),(524,1144032512986611838),(525,37782510945688110338900000),(527,32039855012066195602448388),(528,139103724904535),(529,9445881521099734106327),(539,9445872500154570506385),(540,28412966872743568478355460),(544,1098981675520778292),(546,4686036002956609306684),(553,69826438160422),(563,534854476883333206077973372969),(568,9408947493957323702462),(575,490947339595644932),(576,563003285440004149),(581,77380661366789332052598982),(585,6510067760),(590,1062977069368344687),(594,4381527874628413211676686955225129),(595,4981071301650388500484),(598,32040334510304775695908868),(599,1139536064413335652),(601,140752589643984),(604,314468809981099630207420448812),(607,3984965149814423953453),(608,3726688205987186515988),(610,1035953273654026336),(614,1148541614937571473),(616,53327656263688),(617,60480052314153),(620,1062977070777794724),(622,1044949475913162784),(623,139649251532840),(626,68725986992208),(629,8560262142083846406279),(630,98531513050719486512644174),(631,563007134804615245),(633,9003051565393433100421),(634,117108928127037),(636,1139540463198052540),(637,1071984270166769830),(639,60480052568105),(643,1783494178089844768),(646,1153045214162190541),(649,1098999269854716051),(652,463926293533294599),(657,68726724976693),(662,68725986803765),(663,140202833797283),(664,5838544903),(665,17614238573116593932890688833116487684),(669,1639370194458083372),(670,1639378441399271468),(677,9445881518900643741918),(678,9445872502353861918882),(679,9445872489157440684194),(680,1135037413527748780),(684,572025878662996015),(685,1153060608667295932),(686,1648386740299874350),(688,32039670427514273861378054),(692,16980418723),(693,8276203598841108847657971733495825),(694,8781713155606768705717),(695,259993705522772751507941113860),(696,1144045712428351662),(699,49267047950581860596768774),(703,572014334193483817),(705,1040450275608494213),(719,139103657705574),(721,9335178530961013309619),(725,999917878962077875),(727,29139809861637),(745,68726054076475),(746,68725987065941),(747,69826370846779),(748,1153061707439792191),(751,68727664525357),(753,117110337872035),(757,8389042212),(758,1139538264443338957),(764,32040297760950510600945670),(765,572010485164728400),(766,1148541614467727558),(768,46733808074805),(770,50583239565348),(772,46733271146546),(774,1144038014773264510),(778,139103322226833),(783,574473397090852727759310225545),(784,125355601207437),(791,557140121105163047491534602400),(792,1148555905367113890),(793,216055242866692),(794,218254266122244),(795,123709421158563),(796,1751958533056086060),(797,222652312633348),(798,224851335888900),(799,10773132750418941878293),(800,1475820599486753849348),(801,3252489),(802,1148557009576493229),(803,3318025),(804,3350793),(805,8449622213886928781460),(806,1135033565236396137),(807,3099287203109908037636),(808,572024229395554336),(809,1148545463832289456),(810,3318043),(811,1148557008704159797),(813,68726725238869),(815,9335178535360335151292),(816,8388976657),(817,3252519),(818,139103657795686),(819,56631157776391),(820,1769972931565568044),(821,1751958535203831884),(822,1783483730447679532),(823,1769972933713313868),(824,1819512527466643500),(825,1842030525603495980),(828,213862125658156),(829,69827377619015),(830,1148517422460141730),(831,1148557009576755388),(832,1819524075560099884),(834,9408979010358152175778),(835,3252549),(836,959382182504931380),(837,3318085),(838,4612176961917619044372),(839,50583642480708),(841,3252551),(842,8302016735550037934284),(843,756672912958324776),(844,26297235944903130382123012),(845,1824016129241759820),(846,12819243040),(847,127558852305022),(848,17114554581),(849,1010196854899893411803036221484),(850,1035951623716372582),(851,1148557009711014095),(853,6912786473),(854,3318097),(855,2535603289563741806945861114642501),(856,2515281265576933626857288125284398),(857,77682892875752679025655998),(858,1134986279256858657),(859,127008023158934),(861,1148557007630278818),(863,68727664844845),(864,3318111),(865,80273342496875),(867,77380587633839737316589620),(868,1044943978355630216),(869,4685936917166730829863),(870,490925348289355796),(871,572025876179689504),(873,756685010740740136),(874,1031441426750275677),(876,1026900988382969956),(878,139103255052384),(879,954843394345042004),(881,74357498236005667501834391),(882,1134987379439861884),(883,1143994578694602878),(884,963850593599782998),(885,1035908187637710950),(886,1008886589873487968),(887,77380034168461628520775712),(888,15089999660526044921902),(890,139103523487844),(891,563009331076177940),(897,262474421489161483201370390546),(898,1031445275444158597),(902,1139533865390080096),(903,14631444613),(904,794632),(906,76473561164703735578198178),(907,73751264213560905539272725),(909,123709890871429),(910,2535563673971069091792501285961772),(911,4361203391989789400602839052197981),(913,954862636805177428),(914,563017027187785773),(915,12913288357932669026375),(917,69827377455136),(919,53332153114644),(920,262461424171356899304313880582),(927,572014334193623110),(930,6510305367),(931,8389091360),(932,68723637919785),(933,4612172464368526991396),(934,4612163432977130758185),(935,1026944425064693846),(937,127558852010071),(940,12684009508),(941,4026966036),(942,2150175607069896729350563697115180),(943,121510330744965),(944,486444288650321940),(947,1148541614803321039),(948,140204712566957),(954,563003284902903825),(961,279256165802909733),(967,57181517570055),(972,792726454291169416),(976,53330475032593),(985,5704687648),(986,6308946005),(987,68726255427661),(988,8523669545),(989,1103494072113733764),(990,5704745013),(992,811046),(994,1153061708313116883),(997,507957),(998,14462814863972964352041),(999,1139534415548506272),(1000,9408839395470833500310),(1001,69827377725500),(1002,123709488226454),(1004,118211795656837),(1006,1067469668241670228),(1007,495453140528439366),(1008,32040076422541273759072332),(1009,9408979022453115945148),(1010,9445881510652762488994),(1011,1139544861513105604),(1014,69827377872990),(1015,3557064724),(1016,69826371108951),(1018,6510313552),(1020,69827377872958),(1021,127008962683044),(1023,122060287959175),(1024,8523825246),(1026,1112492474403037332),(1027,9408979012007419617442),(1028,1153060608197492924),(1030,32039854985043497118449708),(1031,1148557008570138820),(1033,436900846740561952),(1034,981897982156013608),(1035,1153060607593390268),(1036,140754468577468),(1037,118761551667347),(1038,8523218976),(1039,69219120699700039325655188),(1040,468430992873914404),(1042,1139537711398051893),(1045,382843355748802580),(1047,1153060609606820021),(1048,4685932413567103205380),(1050,118761551667348),(1051,70125667413847194112098324),(1052,8523235366),(1053,1044961022799683748),(1055,1652879343401680972),(1056,33551602663466231273193518),(1057,1819512527466668073),(1058,9445881522749001547998),(1061,1139514621721690274),(1062,4026966052),(1063,56631627472937),(1065,53330340814865),(1067,16980336855),(1069,4161183782),(1070,76472860093812657825546303),(1071,29140078297108),(1072,69827377856604),(1073,1044962115666583639),(1075,9408974512256620175567),(1076,9408965512754617868478),(1077,68723033899040),(1079,67626139820052),(1081,74357940935341591244529842),(1082,68725651185684),(1083,4686022489958167199788),(1085,81919790981188),(1086,224855832305670),(1087,5704687652),(1089,68725651447861),(1090,6641584539998488272936),(1091,495453140528119846),(1092,9408965512754617892927),(1093,563009333559468052),(1094,108312969494662),(1095,10804690952),(1096,563000536661000252),(1098,140202498285778),(1100,9002839869819446468756),(1101,46732801359908),(1104,69825297104947),(1105,459414994304696340),(1106,1153061709319823535),(1107,1148553160883396798),(1108,38387305887874955239481388),(1110,102266461036706),(1111,1564710),(1112,434214),(1113,679974),(1114,6912925703),(1118,9371909852130196578344),(1119,1148553160883421371),(1121,38085074455495893823635532),(1122,4026867729),(1123,1044958823105216708),(1125,1103503968993730758),(1127,1153052362061488304),(1129,495453140528324678),(1130,135255434215631),(1131,1013428126947508360),(1134,127008694296791),(1137,224853684822022),(1139,9445872500154570481824),(1140,9445746394417134698656),(1141,1153045214095073440),(1145,127008492937429),(1146,140204712960188),(1147,8560320682276428357652),(1148,1022418282630906004),(1151,9408852906269715513494),(1152,127008962699430),(1153,1837515932202229766),(1154,1031425481885761669),(1156,161635054714899),(1157,1040455223477338247),(1158,1139534415213011092),(1159,8302021240249244057760),(1160,140752589668572),(1162,110016861721360227189096492),(1165,9002979499002228670612),(1166,9002857885867424759941),(1172,37480611392548597437677612),(1173,495453140528414761),(1175,563007134804648013),(1177,69822209974304),(1178,14429888659),(1179,8389484636),(1181,68725651152941),(1182,507923),(1183,53332421550148),(1184,572010485097603104),(1185,140204712845502),(1186,9445881522747390746814),(1187,9445881522747994710178),(1188,6912720937),(1189,51682885386247),(1190,1139531666433941652),(1192,468429889805295621),(1194,9445872500154771898583),(1195,563003286044188704),(1197,468430992672604201),(1198,9003002018649834406069),(1199,77380661434362020106969276),(1200,1148536666665402575),(1201,1139529467276443853),(1202,8523227183),(1203,7859069662060277170216),(1205,1144034165945630846),(1209,563003285440167968),(1211,572024229395554366),(1212,126459139391593),(1213,8389361723),(1214,9408965508355497582782),(1215,69827176046639),(1218,8560329700476840444040),(1221,4575283472122610548780),(1223,846776247023599764),(1224,2751725575),(1232,633902378211985201893505482950),(1234,9445881518899099697314),(1236,14942434715138039472204),(1237,14610393321811267543116),(1238,1148557008100319422),(1239,1004420928631717972),(1240,262474420308416725801299705877),(1243,38085258972469627065827366),(1244,126459138875433),(1246,3837386691975785865248),(1247,16980295843),(1248,70126220933327874010955926),(1249,1135029716073300092),(1251,486445941273698372),(1252,66498779337645340180627590),(1253,68726725288027),(1256,2515281262251981704483687591100420),(1257,8523595835),(1258,1108004270019068111),(1260,4575283473772683313201),(1261,74357498236005667501834374),(1262,8523702366),(1263,70126110225840185393381574),(1265,441403896880578610),(1266,139099160354837),(1268,140203236540631),(1269,572025877991931983),(1273,936844940499099788),(1275,7859141737249454276770),(1278,468430992873742368),(1281,4021840609817492029444),(1283,6912622639),(1284,6912622599),(1285,262474420308403212803259908100),(1286,1013431426489106595),(1287,69825498636358),(1289,9408902454662783434928),(1291,32988368994321),(1292,1148538315999994054),(1294,1148553160413692102),(1295,55531511914501),(1296,42374132388109497791028127430919815206),(1297,68727664902197),(1300,1153045214162182304),(1302,31435797989182994966487072),(1304,7674638263316085088392),(1305,8117553797861740028052),(1309,815243901531111464),(1311,69825498636373),(1314,563003285842878496),(1315,68725651120160),(1316,1153045214564901024),(1317,46734747664437),(1319,794644),(1320,9261310487120478986302),(1321,140754602934447),(1322,1153045214564942039),(1323,120960776315013),(1324,9335034403677772824780),(1326,9335065933273747423377),(1328,1148545463832297679),(1329,1153061709118496990),(1330,53881573187643),(1332,1153061707440578750),(1334,1031443076219551892),(1335,70126147096801536703266948),(1337,1153061708313141438),(1339,123709958095064),(1340,262149),(1341,70125593703468927250366550),(1344,140204713099439),(1346,3837314625581896466439),(1347,8523849822),(1348,9445881507353825247377),(1349,8389304373),(1350,1139538264443338916),(1351,130300517253180),(1354,1098996520874180756),(1355,139102651064525),(1356,1368126),(1357,1044953874698895496),(1358,118761685901447),(1359,9076798001593969721479),(1360,15101255815),(1362,1153061707440644256),(1363,140203236565158),(1364,15503188055),(1365,53329065574417),(1366,77380661308244735987212496),(1368,9445804952206936891567),(1370,9224371956932157210771),(1372,3837197513300155637798),(1374,1071984270166909094),(1376,1013431976446263501),(1377,1040434),(1378,1040437),(1380,923334691372802184),(1381,123315045764145496264917068),(1382,140204712960181),(1384,140204712845487),(1385,9335151498367663227076),(1389,722988418740655753939327975428),(1392,1044958823105200264),(1393,68723436593188),(1394,4161232934),(1395,1139536614907412668),(1396,140204712960220),(1399,9335178535360133562461),(1402,6308945958),(1404,1148517422661386385),(1406,5839167558),(1407,8255103046),(1411,563003285440069692),(1412,1135026966690889852),(1416,47834259144711),(1417,53332622835729),(1419,123709488275664),(1421,30829932870091758138081284),(1422,14905203422929881440260),(1423,140203236565207),(1425,140204712976574),(1427,1153061699789250623),(1429,1031445275242807444),(1433,1153045214430666912),(1434,139103254085719),(1436,6510051376),(1437,56631627399206),(1438,1139538264174731440),(1439,139102651064468),(1441,123706870472837),(1446,55528894308372),(1448,463926291520200745),(1449,7181320242),(1450,6912647209),(1451,626471413061253009550160543838),(1452,15369609380),(1453,127558852304982),(1454,140754468692149),(1457,5839044627),(1458,57181517258799),(1464,1148538315932745878),(1465,311315),(1466,563017029335531597),(1467,1368117),(1469,981897982155816976),(1470,68725584339012),(1471,9408852905719624155286),(1472,1153045214564819104),(1474,4026900497),(1475,1040494),(1477,314468810017979606455237853228),(1478,1022438075987951764),(1479,30829305680793252013326340),(1485,123709890871459),(1486,1008926177124515936),(1487,1153060608801571021),(1488,32039854985043494433767428),(1489,1819512527600820256),(1490,60480119693350),(1491,60480119693353),(1492,32947139744644019507281964),(1493,8523571287),(1495,123709823844559),(1496,14610298741271156154444),(1497,563003285440184340),(1498,572025878663061566),(1499,6308945939),(1500,141304223744096),(1501,140203236311206),(1503,7305658333200229924999),(1504,56629010014249),(1505,56628070391816),(1506,140203236565190),(1507,1099008066820260036),(1508,56631157776425),(1511,139103724937380),(1512,468430992672415785),(1513,8523825262),(1514,1040491),(1515,9076870068535266394199),(1517,61029808136254),(1518,9445881514501254865094),(1519,29017724957488105341894660),(1520,1139536064882180192),(1521,139103590449316),(1522,15503843494),(1525,68726725247027),(1526,1148557007630540963),(1527,9408974493560760926310),(1530,55529364168745),(1531,139103657287785),(1532,1099008066954502340),(1534,12027628455864977121286),(1536,16912310364),(1537,9408870925062982385760),(1538,222108462866476),(1539,9408974510600371904551),(1540,15503482966),(1545,15503483006),(1547,125907236135081),(1549,77380661420849020724936866),(1550,8781650092566125265031),(1551,140200551743650),(1552,69827176136751),(1553,385056),(1555,68726725247029),(1556,563000534983155748),(1557,67623992074276),(1558,37782953708079374922121269),(1559,1148540514956050595),(1560,77380587539282839457087657),(1561,1035951070872674400),(1562,51132995510280),(1564,123709890871443),(1569,1112516666678870180),(1571,1368114),(1572,309517049787042102961060036652),(1573,1044949475913162761),(1577,15369674915),(1578,1153061706232332450),(1582,6510256181),(1584,222656809050118),(1585,1044961022799421573),(1586,1153060609606852813),(1592,309517049897767611647807627342),(1594,1819512526795538464),(1601,1139544861982810300),(1604,436900846203306001),(1605,2751627281),(1608,9408843893572164190248),(1609,262470492037476325645896499244),(1612,1153049061848645807),(1613,8560226112736332939399),(1615,1148557008704020642),(1616,238718270792957957),(1617,335889),(1619,1044949476048404512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1abc2c8856f04b9 0x1cbc1128afd004e 0x89621780a3079a 0x1a2b7c4911921) (w 0x5742b046af923a 0xc4399415d82b6 0xfec06686d28ac3 0x1cbe20387d90ffe)) (q (w 0x2af23a8c7ff0da5 0x22a412b47558a2a 0x164c260889a8eaf 0x1a02260c0b70b2a) (w 0x3144b346cf8d9e 0xa0c6158a228ec7 0xc2c24e87de8ecb 0x194a185c2e9061e))) (q (q (w 0x31c003430f8a2a 0x12760188734818f 0x194e2b38ab10c35 0x20523d4c48f1349) (w 0x8e400347ad891a 0x217c64982448473 0x1ec615d82c103da 0x32a3dfc429093d)) (q (w 0x1f0e225871b1872 0x1f1e3d3805b0ee5 0x114a3e4c51510c5 0x1cfc5c387d789d2) (w 0x2e1a39fc0b10ee2 0x18ac1d585810aa6 0x1f741f482af0dba 0x1dc439f85030a0a)))) (q (q (q (w 0x1b7239fc0b10bce 0xfa439f87c90842 0x288c0e58c2a8843 0x24614080910582) (w 0x1a09bc137000d 0x94c003424f849e 0x946128800684a7 0x1a12ac255000d)) (q (w 0x8f4065424d849a 0x1cfe3dd80068197 0x1a061c0c3000d 0x16fc00340c18182) (w 0x17162e280068b7f 0x1a2e1c5c3000d 0x8dc003413b8276 0xa2e1458006846f))) (q (q (w 0x1a09ec13d000d 0x51400341438286 0x98611e8260828b 0x1a0a3c23d028d) (w 0x207c0034295852a 0x1f6e11e88848f77 0x1a148c291000d 0x212c00347dd9132)) (q (w 0x1fae47c80068fd3 0x1a3f9c935000d 0x1aec00347698ed2 0x1fde4c780068d77) (w 0x1a3fec9f7000d 0x79c0034803905e 0x202e51d800683cf 0x1a408c905000d))))) (q (q (q (q (w 0x8f4537481f959a 0x1f663ec80069047 0x1a413caf9000d 0x2d7400348299392) (w 0x1a163428006905b 0x1a33ec67d000d 0x201c0034805900a 0x20be64f8006900f)) (q (w 0x2092419cc63000d 0x92c0034825847a 0x1c7e38f80068497 0x1a2f1c5e3000d) (w 0x294003439b8736 0x20f65198006814b 0x1a176c23d05d9 0xf8400343f587ea))) (q (q (w 0x15b62b6800687c3 0x1a30fc23d0c3d 0x1c5c00347238e46 0xe0e1c180068e2f) (w 0x1a040c081000d 0x1cbc003484792ba 0x8f611e87c2800f 0x1f82279c4bb09e5)) (q (w 0x173c309825706e6 0x1f0e05a834a8e5f 0xa605c80290491 0x203205cc0b31941) (w 0x10244c244ef89de 0x8dc14582549093 0x1fae3f584da9097 0x4ca378c27d0de1)))) (q (q (q (w 0x974123815b003e 0xbdc4654133845a 0x101c52b83850ebe 0x10fc2664851877e) (w 0x101c4b044cd88ea 0xeac58b4855877e 0x10fc317802e90b3 0x2a843f9807b0dbe)) (q (w 0x217e08587130812 0x217c3b587d70319 0xeac290825708b6 0x1cca3ebc2a30ff2) (w 0xbc3b885210f72 0xfec06686df0b06 0x18a421f87790c5e 0x1c4c08588e90956))) (q (q (w 0x2a8420483ab08fa 0x18be3148a888b07 0x2e0242fc2191039 0x13a43b848658216) (w 0x2bd443183f30fe2 0x1dac23187330a42 0x55c3e4877090db 0x21b43b5846315ea)) (q (w 0x55c2298ba48f93 0x5ac3b8835308a7 0x1daa1a9c76b1552 0x1f5a436c5210ea6) (w 0x1db44368771158a 0x1dac21087770f92 0x256a1a9c3530e66 0x1f5e12c87c98b2a)))))) (q (q (q (q (q (w 0x186225fc1cf097d 0x21b62e485e1090a 0x1dcc2c1807d0ed9 0x10941d6458386a6) (w 0x96417987c890e3 0x6ca3e4c1571322 0x55c3eb41b38162 0xb5c2a08bc68faf)) (q (w 0x7860f0814690f3 0x14ea0bdc28302f5 0x17d4511853b869e 0x194440648818506) (w 0xa7e3f0829e910b 0x147e28f813d09b1 0x224e1958a030cb5 0x225e28d870f064d))) (q (q (w 0x9e4141855b0f09 0xa0c1e98b068ab7 0x14ea1e9c42f10ea 0x6ac57185230252) (w 0x1bec1c58b128357 0xb6629082d90b12 0x29b229dc4490db9 0xb6c036802b0c3e)) (q (w 0x1a454d80128057 0xf0441182c710f2 0xf7438285130b66 0x146c16d85c118a6) (w 0xb1c1ca80888a27 0x314c1e180fb1046 0x13aa044c51b05b6 0x20da275c013072a)))) (q (q (q (w 0xc741d780190206 0x2ac05f82c50dda 0x1094629808914da 0x115422184eb0896) (w 0x162616d851b0a26 0x110c2c4802b112d 0xae28d82db0a26 0x3ec27588330671)) (q (w 0x20d453681490b66 0x146c2e08c53018e 0xae16d802b014a 0x2dec35085fb0e11) (w 0xfda052c1030df6 0x2942514149818e 0x31c41e40a5880e 0xb6c0818b7b09d7))) (q (q (w 0x1bec23187088a27 0x128435088bd1556 0x10941e08b2b0156 0xe541d780a5020a) (w 0xac203838b0742 0x20ec0f084d48b13 0x17042c4870f051e 0xe541d0851b05b6)) (q (w 0x5c163868883c3 0xe541d0870f0026 0x29421281e109d6 0xe2c01582db18a6) (w 0x2961ca83a1075e 0x2cac01a8147018d 0x1b5201ac4a3084a 0xa0c47b8c290156))))) (q (q (q (q (w 0x4840a3c2db0a36 0x13ae052813d03c3 0x107413085130941 0x2caa20ec61908b6) (w 0x40c3844513818e 0xb622c4c8610946 0x36216cc49915ea 0xb6425040d988b6)) (q (w 0x54420e858901b2 0x15d42bc81a1034e 0x16b414785350af6 0x13ac621883b09b2) (w 0xe841d7838b0a36 0xb6c052831b072a 0x1bea06cc02b080e 0xb6635a805b0206))) (q (q (w 0x2f8c28f83eb09a9 0x146c16d85c10a7e 0x118c35087ae87d7 0x10941f587851612) (w 0xe841c584a30942 0x36416c80a5072a 0x2960158407075e 0x3661e183c101f5)) (q (w 0x4ca16cc0ab07ed 0x1fbc06981d104fe 0x12f416c88a30eb6 0x1e440b58b9d0f1a) (w 0x364052877b0dba 0x102c20383a1072a 0x2f7c34c41d18056 0x34406a8a790a62)))) (q (q (q (w 0x6840a88b7315ea 0x4f428f857b0202 0x146c16d83cb03a2 0x1dec1d786fd0636) (w 0x2942038b9d081e 0x102c1d0839501b2 0xb6406941d18056 0x1bf45ce873700c2)) (q (w 0xe5406c80a5075e 0x744015840b0742 0x146c16c88f6814b 0xb6c20386dd0f22) (w 0x5260a4802b0816 0x71c64c828d0c59 0x314c063884b115a 0x102c20386dd0b82))) (q (q (w 0xb6c6218c170056 0x146c09e883b0b5a 0x9fe0348c9a83a3 0x4f45ac81d11739) (w 0x7460a4802b0816 0x314c06280bf0671 0xb6c28d80a504fe 0x2cac2128c2684ff)) (q (w 0x13645ce853504fe 0x1e4428d82db16b2 0x7440a484070dba 0x1e420a4c02b0816) (w 0x74420386dd028e 0x524090802b0816 0x4fc044813c828f 0x16cc1e0883b10f2))))))) (q (q (q (q (q (q (w 0x51e28d85c1028e 0x23540a4cb550f15 0xf0c1e0887901f6 0x1cdc2e085a90b66) (w 0x3ee015840b028e 0x101c36e81e10f21 0x3ee07d802b0816 0x7461d1857310d1)) (q (w 0x1cdc07d87fb0291 0x3ee015840b028e 0xe2445f8087038d 0x2e72043c5650922) (w 0x5262d685e110f2 0xba417c86ab0f15 0x1cdc0528c53010e 0x786015840b028e))) (q (q (w 0x154c22d888904bd 0x30cc0ab8ba515ea 0x16e213fc7370f16 0x20cc06c82c50472) (w 0x12ec0ee8053178a 0x314c0f0814904fe 0x101c3bd851b0b82 0x3ec0a3802b0816)) (q (w 0x150c0a184d88293 0x1aac625818083c3 0x4843c58c3302ae 0x2940a48c430b8e) (w 0xac20581470e6e 0xb6c28d80fb03c2 0x218421285128293 0x169c2d484d50a6a)))) (q (q (q (w 0x3ec28d82db0b82 0x1b743c881490f26 0x9fe015840b080e 0x1cdc3c58c3308a5) (w 0x1bb40b28330851b 0x2cac2f280c1038e 0x36443084250496 0x23544198535173a)) (q (w 0x12ec3fd81dd17f2 0x5243c9827f051a 0x1e440a380fb03c2 0x1704629877b0dba) (w 0x102c203851b05b6 0x13a442040fb8056 0x283c4ee87f10cf6 0xaa4218842915ea))) (q (q (w 0x51e2318bb510c2 0x14d40a382ff0e81 0x2ae20a4c4630a7e 0x5960ab8371039a) (w 0x31a0a4c14901f5 0x36459580ab0fde 0x29ec420812106ca 0x101c3c0851b097a)) (q (w 0x14240b2424b8056 0x1fb412b82a90496 0x183c3e4416593a6 0x9fe4c882f309a6) (w 0xd42d488d501b1 0x12f43bf8a7b0976 0x150c2a080fb0a36 0x9fa01ac02b080e))))) (q (q (q (q (w 0x126434980350a12 0x59424b84651356 0x10942188429067e 0x1e043c2873510c2) (w 0x3ec01584070292 0xd629f85410a6a 0x8b4019852303e5 0x218421484310b9e)) (q (w 0x59606387ba8293 0x92a0f9c46506f9 0x7cc3ab87ed0ab2 0x9e40b280330292) (w 0x10942188429067e 0x101c3c0878510c2 0x150429a80fb0056 0x51a019c0350a7e))) (q (q (w 0xd607d80330a6a 0x283c3f884e90f45 0x118c01a886315ea 0x3ec28d853f0066) (w 0x283c36588308067 0x5ec059846315ea 0x2ac595824302d6 0x101c28f822d0fde)) (q (w 0x13542d980fb0056 0xcc26c81210b82 0x13c201ac51b05b6 0x51e0ab81811896) (w 0x52639a877f0a12 0x5220b2c50908a5 0x12d40908035055e 0xcc26a8bf909b2)))) (q (q (q (w 0x101c28d82db0b82 0xce07d80a50056 0x97402f859703d1 0x90201ac18116e6) (w 0x17d42f8826903aa 0x2bfc31a8bb10862 0xc8417483f316c6 0x1c440aa805700be)) (q (w 0x1e7c3d1803502ab 0x29428d82db028e 0x2d8a01ac05b01f6 0x17ac0a3c64f09ba) (w 0x1d040688a79116a 0xf2c01a81050e76 0x146c052805b01f6 0x14c40a3403585b6))) (q (q (w 0x34453c80d50bd6 0x16c0c283cb020a 0x29428d82db006a 0x1743d1403581f6) (w 0x9743a284e70bf2 0x164c2c6859507e2 0x2c4426a85350a52 0xd42ca8593096a)) (q (w 0x3ec28d82db0b82 0x126426e403580b6 0x9742cb8beb07e2 0x1acc60d405d95ea) (w 0x5543a1856f183e 0x1cf20a3c53500ba 0x1740a3879f02ae 0x61405341478a6a)))))) (q (q (q (q (q (w 0x13642d68543028e 0x4846218b591076 0x146c16d8c53006a 0x16c01980fb014a) (w 0x2a9c0a8805c806b 0x2fe402680010a6a 0x17041e580350ff6 0x3ec052851b05b6)) (q (w 0x52201ac05b0066 0x2fe426c84b50242 0x146c16d85c109aa 0xac2038035014a) (w 0x1762d38470809b 0x20ec09087c10291 0x242b2849100ba 0xb6c3bf81570d42))) (q (q (w 0x307c2a087350a36 0x1e1c052804d0a86 0xd401584070066 0x229c00440a798a6) (w 0x12ec53085c70abe 0x15042a18c1f014e 0x314c01a8787009a 0xcc01584070a36)) (q (w 0x4842f5813c806b 0x1594248805c809b 0x16b40e88009014f 0x310c5ac883b09b2) (w 0xd9c3c28c1f009a 0x101c28d8c530f0e 0xd460b80330056 0x314c60f402b85b6)))) (q (q (q (w 0x29c16d8035182e 0x29c0e8828e814f 0x169c28d8b5909b2 0xd460b8c1f0b5a) (w 0x12b2053cc5305b6 0x99c02687a30502 0x2cc3e582431802 0x48425d87ef015a)) (q (w 0x2e34212813d045a 0x48409e87ef0156 0x16c01a82db014e 0x6ec2c440a78056) (w 0xfbc17484dd0936 0x2942f8858f15fe 0x426c853501f6 0x1ebc28d82db0796))) (q (q (w 0xd4015805b0066 0x148c1438132814b 0x2ac06380d30eb6 0x14d40528425171a) (w 0x1ebc3d587a509b2 0x12f425d80a70002 0xcc28d82db0796 0xac02d803502d6)) (q (w 0x2261e08088814b 0x1343d182811415 0x2a9c59584251802 0x90c0f8826702a2) (w 0x2b405987cb1162 0x48402d87ef0156 0x8b41e580330002 0x146c41d813d0112))))) (q (q (q (q (w 0x29443c8035027e 0x1362015c02b0b82 0x294c33e4033951e 0x1362688018806b) (w 0x226068899111c5 0x2f4a052c1b30d2d 0x2942e782a30272 0x3ee1d5816e814f)) (q (w 0x29a2099c6cf0575 0x112c5d741398c52 0xe941048ac0827f 0x2942e7813f102a) (w 0x3ea0a3c8590e6a 0x3ee085814708ee 0x3ec3a184830731 0x3ee205813f06c6))) (q (q (w 0x1cdc08284611025 0x10431e413f81f6 0xccc1f98a7901aa 0x2edc24f83470852) (w 0x1cdc08280a50e7a 0x9b2020c13f01f6 0x22c404880ad1416 0x51e6118173045a)) (q (w 0x2034323877500c5 0x14ca0a4c105180a 0x5243308a470862 0x14c40b98c23057a) (w 0xf2c39e8a7901aa 0x117409f8105014a 0x10607d87370082 0x1ce2052c6f1142d)))) (q (q (q (w 0x29e4536809b0512 0x14439d87630da6 0xefc39e88f310a2 0x26e0208735080e) (w 0xd1c0d8838d0435 0x26c22d87bf0942 0x24414e86390cea 0x41429682c103da)) (q (w 0x1cf43a185c90506 0x10439a80fb0e6e 0x73c39588848137 0x308416084310852) (w 0xa0c3e98a23020a 0x117c3df413f8b9e 0x1cdc09f809a8293 0x1eb204dc73d01f6))) (q (q (w 0x11540f340fb890e 0x1a0aac0410e6a 0x1c2c0aa80fb032e 0x1e04d80410e6a) (w 0x1cd4003844303cd 0x1d02003c09b0082 0x259a04dc00708ae 0x253401b80fb0ffe)) (q (w 0x16f420389630136 0x1cd41df80070e82 0x137c12b40078082 0x29c39a40378c16) (w 0x26e23e8a548083 0xa5201bc0370e81 0x2d5c2c882790c12 0xe9c24940a78c22)))))))) (q (q (q (q (q (q (q (w 0xd1c05383710546 0x14fc2dd81051282 0x1c399803713a6 0x26e315809a814f) (w 0x10401b80a70e6e 0x2ba42ea8740806f 0x1c39980370e86 0xa5405b87b08083)) (q (w 0x11ec0f140a784f2 0xffc2dd86270b92 0x295207dc0070e16 0xdc3a1862908f6) (w 0x1cdc24e80410e6e 0xde00387330082 0x10600385d50e65 0x1cd40d980310e6e))) (q (q (w 0x20520aac0070e66 0xa5c01f85731906 0x234103870b0a9a 0x17b42dd81551202) (w 0xdc39d84bb0a22 0x7fc39b80410e82 0xde01b873b02aa 0x10617e851105e9)) (q (w 0x12ec2f6803f1029 0x2eca020c0410a22 0x100c2db83b30e2e 0x1f6c2e186e304c6) (w 0x1cdc0208741085e 0x240417e81ff040e 0x116c3858511011a 0x1ccc2e584bb006e)))) (q (q (q (w 0xda43514041800e 0x2dc346860482ab 0x4ae09582ba82df 0x10bc39b845b14ed) (w 0x1cdc20480070e66 0x1c3998037085e 0x1af4272846a82e7 0x19a4194832b0692)) (q (w 0x25ec1f4873d1752 0x75413980070e66 0x173c0b985f510c2 0x10439d8037097a) (w 0x2b9c03e87368083 0x5ce02087410e7a 0x19a42c6869109d9 0x5ca0c0c5d70c26))) (q (q (w 0x18ac52a417384f2 0x41426f82ba830b 0x116c0b981850e6e 0x1043a0860b006e) (w 0x5ce44684d68083 0xc8c1938357032d 0x16cc2d084db005a 0x1c2c28d82df078a)) (q (w 0xb43ff82c6805b 0xdc22d870b078e 0xec18987ea805b 0xb7c2e181451016) (w 0xec03c81968077 0xfe4028870b112a 0x172401b845b005a 0x2a2c01dc0410e86))))) (q (q (q (q (w 0x98c00387330e82 0x172402880cd0da6 0x116c3a1802d0fa2 0xea0c2c041006e) (w 0x3ec39b81050f66 0x1c3998263030a 0x1443e880cd0da6 0x172401b845b005a)) (q (w 0x1d02016c0410e86 0x146272803b95d2 0x10400387330e86 0x3ee01684090e6e) (w 0x291c461889316f9 0x1cf440787410326 0x1ccc3a1845b097a 0xda424b8185800e))) (q (q (w 0xfa400d82df01f6 0x102439b8041020a 0x1b4a00dc037005a 0x1a3c05780b5094e) (w 0x1ecc46180d10fe6 0xfa400387330e7a 0x3ec005803a81f7 0x1ccc3a184bd092e)) (q (w 0x1cdc0208105000e 0xee01b802d0812 0x128c213842d1185 0xfa401b873d0076) (w 0x1042048737020a 0x6c01680070e66 0x1d0c1b480508037 0x1cdc02080070e66)))) (q (q (q (w 0x6c01b802d0812 0x5c400584e48037 0x1cdc21783b5097a 0x1c39981b30062) (w 0x1cdc230845d0e6a 0x6c39a80370062 0x158200dc0070e66 0x21402a402d800e)) (q (w 0x165c26f825a806f 0x250424f8465068a 0x109425e873d0946 0x1ccc082860b0036) (w 0xb7c0c2403b800e 0x10600d8425093e 0xf4195887d0359 0x1fcc02086d301f6))) (q (q (w 0x6c212849f097a 0x1c39980b50e6a 0x87424f836901a2 0xec00d8425020a) (w 0x10943fa80070e66 0x3174399403b8036 0x95201dc03b000e 0xb439b403d90f6)) (q (w 0x10fc40a402d8076 0xec39b801b089e 0x102406687508083 0xec39b802d0e6a) (w 0x1f5423c85ab1022 0x113c21f8041032e 0x102400d870b04c6 0xec39b802d0e6a)))))) (q (q (q (q (q (w 0x11443ed8740805b 0x6c21280070e66 0x6e016803b0e6e 0xa0c6138c2d160d) (w 0x194c14b402d885e 0xee1d085451032 0x1a4436d855d09d9 0x1aec28387408083)) (q (w 0x146405b80af0c6a 0x12dc4fe8a1f01a2 0x123c08a873b12f2 0x41400d87390e16) (w 0x124a028c0070e66 0x25ec4d486810362 0x250425187b7148e 0x156082849f08ca))) (q (q (w 0x4144a0873d01bd 0x21623280070e66 0xd241ea8593099d 0x1fdc0908085059a) (w 0x2bc02a8741052a 0x127c25180ab016e 0x1443a18a1f01a2 0x6c39c873d084a)) (q (w 0x37e0038733020a 0x424379838f0109 0xa543fb862101e2 0x1d0405580b7015e) (w 0x287c068849f0946 0x6c39c873d00aa 0x1c39980df020a 0xe3402c89d080ab)))) (q (q (q (w 0x188407881090de6 0x1cf405580b50fee 0xa5421681050036 0x1c399842f0e82) (w 0x1ccc082894101a2 0x1ccc08287b3000e 0x1643794085800e 0x1fdc31080f10212)) (q (w 0x293c05580b513a2 0x128423280a718ba 0x10bc2168741010a 0x6c39e894100aa) (w 0x37c0038733020a 0xa5c40c88148037 0x215c56880230c4a 0x1d0c028842f0e82))) (q (q (w 0x1c399870b0036 0x146228809a8037 0x94202ac01b0e6e 0x1f4c405827904c6) (w 0x22c46585ab1106 0x42c03d8425087e 0x1c2c3a1847d1542 0xeac20480070e66)) (q (w 0x1543a0801b0e6e 0x65c2b2848a80ab 0x12a4227843f102a 0xeac02a847b0c52) (w 0x1c2c00d87370812 0x1ea414b86448037 0x2c7202ac5c915a2 0xf6a02cc0b518c2))))) (q (q (q (q (w 0x6c24e40858bde 0x892045c0070e66 0x29e0d987b508c2 0x6cc04587370226) (w 0x1c399801b0e6a 0x6e23e826e800f 0x25aa045c44d102d 0x10244aa88eb11ce)) (q (w 0x3ee14e84ac81bf 0x20943e580ad0b3e 0x45605885e70f8e 0xdac2aa84690385) (w 0x61635c843482e3 0x6b63bc80b10f0d 0x30c20d8c2fd0bf9 0x1bea0acc0f902b2))) (q (q (w 0x202413c810d118a 0xe620ddc62b0892 0x70e22481a90416 0x2406488d50b3d) (w 0x14d42d285dd0596 0x13e40ce8603081a 0x102c07b80ff07b2 0x16f4224877d1666)) (q (w 0x3de0e187870c56 0x1bec400845b14b9 0x9e40dd82bb0202 0x3e440480070b9a) (w 0x1e1c15180f702b2 0x3de31584490386 0x17743e788790011 0x16ec22880f90b5a)))) (q (q (q (w 0x24ca004c10b0c56 0xccc09986f112fe 0x41c3ba81490d36 0x69c00340f98b9e) (w 0x5665ba871c8267 0x6ca09ec13d000d 0x28c433e419d879a 0x28a0d3c221104e)) (q (w 0x6ee36c86df0a16 0x1a0e1cbf50f11 0xb1419741a38346 0x1744f441d18586) (w 0x97c17483c883ab 0x2f5c02e829b031a 0x233a0f1c5c70abe 0x1d2a0f3c61b0d3a))) (q (q (w 0x172421141e98252 0xdcc0a041f18bb6 0x16444508bd303e7 0x162c10f857083ff) (w 0x10cc39742098b02 0xc437c42258856 0x41437e424b8df6 0x14dc0d780c884cf)) (q (w 0x22e315808a835f 0x1f9a134c5db12bd 0x2d54002426d8b76 0xfa420486ed04e7) (w 0x279444788e684ff 0x18ac54b83370dbe 0x235c21b8070851b 0x1bb413f862b0756))))))) (q (q (q (q (q (q (w 0x1c37583e904e6 0x1c417487d680e3 0x1bac13986ed10ba 0x1c36c850b07d2) (w 0x172c17e89da80e3 0x6c173428f8a2a 0x9cc37688590756 0xfa4003807104fe)) (q (w 0x6e164828f0dd6 0x14fc28d817304d9 0x6e164801b0b76 0x1c623984790681) (w 0x5ce430852f0e59 0x295431487b90dcd 0xb0c0388173084a 0x22cc525417385ae))) (q (q (w 0xb2c28d84d70b86 0x19cc1198a0884db 0x2cec1998bd10aee 0x24bc25b8125109e) (w 0x14245be826d0db2 0x223416582c90d86 0xfa460486eb02ae 0x1c42c86df0586)) (q (w 0xd6c0b9855084db 0x6c372826d0a6a 0xfa460486eb0372 0x8220b9c0070586) (w 0xcd4315826f08f6 0xdc433d87de8413 0x1b9c2e7872b053e 0x2954255862901fe)))) (q (q (q (w 0x8243728b7d08fa 0x148441084c903a6 0x102424a82cb0d86 0xd0c36c84b70756) (w 0x1bac173835b06b2 0x30241c388590dbe 0x5ce0b982c307d2 0x220c29a873f09ad)) (q (w 0x14bc37380a910c2 0xb5c28d86e500e2 0xeac36f81730ad2 0x223416488590812) (w 0x47c09c40718586 0x47e3148aac8153 0x102c48783930681 0xeac3e984250216))) (q (q (w 0x5ce16a82c309ea 0x2a616180a91419 0xe643b384750681 0x102c16a82c30152) (w 0x5cc02d87288153 0x1c437480a90dce 0xc436f40a98586 0x1c603886e90152)) (q (w 0xe02054cb510009 0x26f428c898b00b2 0x1660e984b7020a 0x10bc07f89bd1315) (w 0x2dc13c83db01e2 0x2a402c86010196 0x24fc41089c703a6 0x30243758387096e))))) (q (q (q (q (w 0x1b6416182cb0d86 0xb9c1ae83590686 0x16636f80710dda 0x1c437682cb0339) (w 0x18e202cc0590dbe 0x262c368845f13a6 0xd2414c40cb8a7a 0x4144fe89bd0196)) (q (w 0x20840e984b70d86 0x1b6416586eb0192 0x2fb403886ed0dce 0xb0c39486e900b2) (w 0x2fda065c2c31812 0x1ca4065850316b6 0x2d6c1c340cb8586 0x302416140f18a06))) (q (q (w 0x67620887be82e7 0xb0410d86770cde 0x82608289fd09ea 0x1cb42e48c2f07f1) (w 0x82410780f90616 0x41427a89bd0582 0x14d429b82d5080e 0x208405489c703a6)) (q (w 0x3c40b986eb096e 0xb0c16586c30196 0xefc36c80710dda 0x12e2054c0590dd2) (w 0x173c23186510292 0x12442b283968197 0x1a8437583410616 0x64065872d1826)))) (q (q (q (w 0x83c0e781ed0a6e 0x2ce408b88530576 0x16c372855109ea 0x1b640dc82cb0d86) (w 0x41402c82d50152 0x32e16180710dda 0x83c06a80570f31 0x1b9408284f51672)) (q (w 0xb0c08d888d00b6 0x2a403886ed00b2 0xe1a02cc0cb000e 0xe1a065c5030d3e) (w 0x16428180cb10c6 0x1c437682c30152 0x2c1c13c803c80b3 0x10bc0e280a9885e))) (q (q (w 0x15a439440cb823a 0x170a08bc2c300b2 0x45c21780cb038a 0x1bb444682cb0dbe) (w 0x314c161805900e2 0x26fa02cc2c300b2 0x2a52038c6e50036 0x2ac4f287130b7a)) (q (w 0xbdc14683408197 0x2b844aa831d00ae 0x1bb431584090756 0x16429080cb149e) (w 0x1b944df86e500e2 0x32e02d86e480e3 0x2b4a08bc6bb0dcd 0x16f406586e9080e)))))) (q (q (q (q (q (w 0x1c416386e500b2 0x32c62e86de8197 0x1bb208ec4090dda 0x15c03783ab009a) (w 0x16416281d1063a 0x6c29086df016e 0xcdc19e80cb14b2 0x47437280710672)) (q (w 0xcdc19e80cb14b2 0x6e37280710672 0x1f1a026c521000d 0x54038411d8366) (w 0x526063872280e3 0x99a0b9c47b0415 0x14ac17641b98202 0x73e20a81b2838b))) (q (q (w 0xb8a0afc52b02bd 0x171442341d1818a 0x2f65cd80bc8413 0x1ea20e0c44b0381) (w 0x14945d4420b8b92 0x9b602c871e84cf 0x2102089c1130365 0x189c07e426f8a4e)) (q (w 0x20600a808081fb 0xf8a13fc2830ded 0x173c610428d8a0a 0x5c61758170851f) (w 0x119a14cc4b70a31 0x88c003429f894a 0x4de09b80068447 0x1a154c51d000d)))) (q (q (q (w 0x89c00342c38a2e 0x87e10f8006844f 0x1a037c06f000d 0x1a4003406580ca) (w 0x4ee09d800680d3 0x1a0b0c161000d 0x1b4003416382c6 0x6260c4800680db)) (q (w 0x1a0c5c18b000d 0x694003419f833e 0x1e0d08006834b 0x52a0b3c16b02cd) (w 0x5ac131414b82d6 0x3244ec83da82d7 0x1f2064c5050142 0x296400d81170d86))) (q (q (w 0xcdc0658339067a 0xaea08bc6e500e2 0x62049c2bf0126 0x11f404981010c2a) (w 0x1bb435d86e70546 0x296400d86c3022e 0x1c419b8339067a 0x1b9a00dc0cb0dca)) (q (w 0x8f41ee40cb90c2 0x45e2e0864b080a 0x13f427b820702cd 0x146c16282c90b96) (w 0x81e20488c68343 0x97426a853517d5 0x10bc5aa81570b86 0xac36f8207173a))))) (q (q (q (q (w 0x16416481a10dd6 0xce419e8337058a 0x136a0d0c01b0a36 0xf4c11ec5c3027a) (w 0x98e00d82c900b2 0x136c29a81210ec9 0x98c36f85c105c2 0x8f400d8339067a)) (q (w 0x98e16480590a36 0x1bb408b8a8b0dbd 0xb240d0823d04c6 0xce4163801b00b2) (w 0xac36f41178a36 0x98e02b80d48343 0x2e74251838b194d 0xcdc19c833d040e))) (q (q (w 0xb5602c82c5009a 0xb5e026806f0d91 0x1b7c20382630645 0x6408182d5085e) (w 0x1341038b9d05ae 0xcdc162801b00b2 0x136a103c339067a 0x287216ac2a90b82)) (q (w 0x27f427742d98b8e 0x1b6416c86eb0a0a 0x128c230845d0056 0x4144bd8a47093e) (w 0x1a2416282c90d86 0x1bb402c801b058e 0xb6e084822085b3 0xb8600d81210bd5)))) (q (q (q (w 0xb8e285802b0db1 0x8f2101c20302cd 0x2f1406542e78552 0x4a40b787608197) (w 0xbce05b801b05db 0xbcc36c8c09022d 0xbce1f48b550dd6 0x16400d80b711ed)) (q (w 0x81a17ac2f30552 0x13da078c3e901e2 0xb242af869f058a 0x21430042ff8dce) (w 0x21605b816f098e 0x173c430823f067d 0x1bb4103852f0dce 0x21426584c91116))) (q (q (w 0x2dc00d80f10982 0x21617a86d905e6 0x1a1c03086a90175 0x1bac5a882d101aa) (w 0x17bc24f845b11e6 0x1b64233829f0a6e 0xb8c2d7802b080e 0x5be00d80850dbe)) (q (w 0x2e8211fc2c305fd 0xa4c20d80ad0862 0x12dc14c89bd025e 0x7b40ce823f0dd6) (w 0x1b6407882c105ca 0x1b9c2e482e105aa 0x414141816f027e 0x6c16480590d86))))))))) (q (q (q (q (q (q (q (q (w 0x1bb2097c0850dbe 0x21436f812f10b2 0xa4c3338876810b 0xa3c4f58b8b04ce) (w 0x42c59986290dce 0x17a41a78597045e 0x9fc122824903a6 0x112c1ef80ab10ea)) (q (w 0x6c02c86c30506 0x4be20580850dd2 0x90c11885971509 0x210c0d5850682df) (w 0x1cc4056863b0c6a 0x2244c885af0dae 0x10c42b540898506 0x18f433b85070436))) (q (q (w 0x2cc05682cf0c6a 0x414141819d0526 0x8fa0d5c52d03da 0xa64375821b8b8e) (w 0x22416a86d90356 0xb84296809103da 0x41409f886b0dce 0xb2402c801b0d86)) (q (w 0x214374812f0dda 0xc40e786ec825f 0x4bc36f80850dd2 0x4be4bf8200810b) (w 0x6423e8b9b011d 0xb1417b804d00c2 0xeac204831f064e 0x18606a805700b2)))) (q (q (q (w 0x1ee4026806f064d 0x292437586290dce 0x3fc02c80ed0812 0x11f408080190762) (w 0x7d40ff406180c2 0x23e12d825f0466 0x171402c81491235 0x3b604286df077e)) (q (w 0x128c1b484110835 0x272c43088c28357 0x27f431a850683db 0x172c11f41f58532) (w 0x2bc0fa86eb00fa 0x3c450f810501a2 0x1b0c0b582e70db2 0x21413682c900b2))) (q (q (w 0x6c03086ed01da 0x7fe05781f480fb 0x1bc00c810301a2 0x46408d81a30dd6) (w 0x287c103804d1812 0xfa436c800501e2 0x1bb4076808504da 0x3b603e801b00c2)) (q (w 0x9e408281ab093d 0x3b42e181170882 0x184376826d00fa 0x32a03ec01b010a) (w 0x46429a86eb058a 0xb9c26d84d50a12 0x21416480590b86 0x1bb421780a30a06))))) (q (q (q (q (w 0x6c03e86e90062 0x3b610d86e68197 0x6ec28286eb147e 0xc437680cb0db2) (w 0x1f437483cb0146 0x1f43a986e88197 0x141437580ed01e3 0x32c36f850305c6)) (q (w 0x3b416180f0822f 0x46620f8ada81e3 0x21431f801f01a5 0x8410b80d28237) (w 0x1a0c08c811b1042 0x1b0c34d866b0cba 0x12dc0c780cb010a 0x1bac0b885cf035e))) (q (q (w 0x1ba400d811701e2 0x1f43748bab00fa 0x46e20588c68233 0xfc43a282e90dda) (w 0x1f437480590776 0x5c602680cb0dbe 0x1bb408181af0e05 0xba416b80190236)) (q (w 0x16442cb823507e2 0x32c36f80590d86 0x3c43758171009a 0x63e03e86e90036) (w 0x3443ba82170141 0x46c00c86ed0206 0x1b0c17482eb05ae 0x32c36f808500b2)))) (q (q (q (w 0x56c3c78171009a 0x3c4375818f04ba 0x1f4374801b022e 0x6bc41f828c8033) (w 0x234c57f83f306e6 0x4640b886c30032 0x6c08b80f10dd6 0x97a00cc07d0dd2)) (q (w 0x55c27f8bc9164e 0x171c28a8bd68143 0xb2405086eb0abe 0x28603e86e90032) (w 0x18a40b585e305b1 0x1f437480850142 0x28600c80cb0dbe 0xa8c5e986bf011d))) (q (q (w 0x1b9c0b2808f8b9e 0x1ba400d80190142 0x68200cc6d900fa 0x91a00cc0190196) (w 0x6e05980d3003e 0x95203ec3ab1091 0x59c16140a18b8a 0x157c2d684f70a02)) (q (w 0xee431d40d394c6 0xc341fe40f198c2 0x87c0e341038806 0x10bc61341178446) (w 0xfa4412859e8233 0x56e3af8a568237 0x56c50c844301c5 0xa0c23340e390aa)))))) (q (q (q (q (q (w 0xa6c08841658a16 0x142c5e2878882e3 0xc040b184fa831f 0xfec06686ec8343) (w 0x2cd43c841a38ffe 0x6be11181328357 0x2d6453088a71739 0x1e243c584bb0abe)) (q (w 0x140c28585090242 0xfba0bec18302fa 0x2b920c1c3f106da 0x6ee10a8843180a) (w 0x8060a881571805 0x1fe210bc58d0be5 0x132a10dc2a50aae 0x1312096c539025a))) (q (q (w 0x1c6435d42318056 0x194a11fc7910dba 0x9a42ff87e906aa 0x90e2df85db0a8a) (w 0x298c14d8bc10f15 0x176c36e8485128a 0x319413c81c2848f 0x8fc1238b9d1032)) (q (w 0x1e4436e80230bb6 0x215c01d8b9c8387 0x172401185db0e32 0x1c211fc7910dba) (w 0x682038c00d0022 0xcc2123c04d0abe 0x221a12dc2c302c2 0x5c030425d82ae)))) (q (q (q (w 0x113421e800f0026 0x150c111858a80c3 0x4f426c426d8552 0x15945ee428d8552) (w 0x113c21f8b09032e 0xa3e038847b14aa 0x992149c59b0a95 0x157c0c8826583b6)) (q (w 0x5c00980848323 0x4e430e85e1001e 0x6214fc5c908f6 0x3e00b8013001e) (w 0x34c280804f16fd 0x16b42af87c50b8e 0x161a009c47b14c6 0xc0c00783a50a92))) (q (q (w 0x4404240138026 0x7ea00bc015001a 0xfb2027c4830816 0x3a042c6250552) (w 0x7d423f40d38486 0x2df432d80af016a 0x307c2b9897c816b 0xa340f085ad0416)) (q (w 0x786154848f047a 0x7ac12c839117d5 0x19cc15082bf0426 0x291c25183690d46) (w 0x24dc4bd849f0326 0x104c4f141eb885e 0x1e44312823e83f7 0x24407d82ba8417))))) (q (q (q (q (w 0x19943d140fb8506 0x8fe2ed88028427 0x3a0aec15d04bd 0xec007428d8106) (w 0x176c312802310ae 0x2a2c3c8803b8b92 0xb4a152c01718ba 0x20ac21981d3098e)) (q (w 0x220c13f80290492 0x1ea014c0b70506 0x8c030407b8756 0x18a408584b080c3) (w 0x926204847b0756 0x18a452a8061051d 0x924152427f88f6 0xa0c01d8776851f))) (q (q (w 0x2b407d42a5802e 0xec122877701f7 0x4141168377054a 0x1dc43b68773002e) (w 0x113c14f403b851e 0xa0c31482bb0536 0x2a9407f80610eee 0x10241d58629023e)) (q (w 0x1dea01dc28f0076 0x1df2030c0a318ba 0xa0c0d9837b11ea 0x1e4208fc7bd04f2) (w 0x47a122c6dd0052 0xf4c3ca411f8a0a 0x47c2cf87a3005a 0xec0268061048a)))) (q (q (q (w 0x12cc62a869480c3 0x9e42ad88190a8e 0x18a4014837b0f7a 0x18401880170756) (w 0x2e1432040298076 0x35408a80ad0502 0x1dc43c780d106ee 0x51a030c1050ed6)) (q (w 0x1ddc1cf878f06ee 0x1dcc3b6810500c2 0xec014876b0ee2 0x1144241891080c3) (w 0x20c34a41158c4e 0x43404c809700ee 0xfbc0c1846c8107 0x1af4392858f0ba2))) (q (q (w 0xa7405682cf1416 0xe7c503878f0036 0x4543bb822d0f96 0x1dac3b887730c16) (w 0x18424a803b0052 0x169c54082968077 0x9e44268121151a 0x3ea030c01711ea)) (q (w 0x17ac1cf8025020a 0x1dcc3b680610eee 0x159410240258ede 0x3a030cae901ca) (w 0x4845ac8c550966 0x18a41d580170bd6 0x18a413680610eee 0x14143b780250756))))))) (q (q (q (q (q (q (w 0xa43b8803b0a06 0x34405a88c2802f 0x255c1b4800b148e 0x9609b81ae8017) (w 0x20cc06580cf0205 0x16d42db8239047a 0xf8404340298552 0xc542d9800f0077)) (q (w 0x33c200840316e2 0xb7c1ba820700c3 0x2d644e181e10fe6 0x1aec3cd804d027a) (w 0x21e03885c90c16 0xa7460283610329 0x34204cc2e5170a 0x124c1db80c907a2))) (q (q (w 0x2d6358829d14ca 0x2d2038c0710d75 0x4144de829913fa 0x12fc0a740b5896e) (w 0x26616082e50132 0x27f414c89bd016a 0x1e8c3d384b7020a 0x28c305808700e2)) (q (w 0xebc03781a680e3 0x224a043c0ff0372 0x230c0688b7d004e 0x255c0c98a4706d2) (w 0x182c082802789ca 0x179c2178c010146 0x4ec03c83f48193 0x1e61908375032e)))) (q (q (q (w 0x1e4034806d0195 0xb2c390804d0fe6 0x2bc2078b7d03ea 0x3441c583691186) (w 0x4142728957143e 0x10bc60080c90f6e 0x28c30580710bce 0x16cc01d8b9c80e3)) (q (w 0x33c18a840316e2 0x1fcc1ba82070346 0x2d6424781e105be 0x13438c85c9027a) (w 0x19c463080d08077 0xb0414e84bf00f3 0x9f403c40c98576 0x27f414c80c9050a))) (q (q (w 0xec3c48087096e 0x1c643c586bb0f22 0x1c600b80710f1a 0x78401482cb0151) (w 0xa62e4813d0b86 0x12dc14c89fd0191 0xdec042877d016a 0x1e608280a30f02)) (q (w 0x1e4217800b09c9 0x1dfc3c0877b020a 0x28c00b860b00e2 0xb2c2da803c8017) (w 0xf62e184d909ae 0x92400540718a6a 0x3c2b281da80f3 0x294c43284b30cfa))))) (q (q (q (q (w 0xeac02686370906 0x5c00580790c52 0x32c1ba80608017 0x270c3f981e105be) (w 0x182c326813d16b2 0xea030c5c90a06 0x9a014c48f0052 0x13143cb8105085e)) (q (w 0xa61f4860b0052 0x230c0f684c316f9 0x10bc24f84e506d2 0x1edc262879f020a) (w 0x18401484bd0a0a 0x2c35d83e90c16 0x440654029802e 0xa401dc015001a))) (q (q (w 0x10bc10e40298492 0xca030c78b0efe 0x1df2019c8910596 0x167c40f80798a0a) (w 0x44c05340858162 0x21c03c877e810f 0x4140f54079898a 0x21f4362846c814f)) (q (w 0x36c08982f105d6 0x1e343bd87b515fa 0x1e425e8061014e 0x5c042837b0c16) (w 0xd2030c0290016 0x4f41368b5902e6 0x14143be83ab0c52 0xa403080310d4a)))) (q (q (q (w 0x2e00b800b0076 0xc5400785651839 0xdd420080cf16e2 0x7845ac82df00b2) (w 0x27f404c4029827a 0x41425b89bd0532 0x1bc4481819480b3 0x26f402c828504fa)) (q (w 0x1dbc25b89fd0532 0x182c4d787f30052 0x4141f487730e26 0x1c4c35d87770ee2) (w 0xa202cc00b002e 0x1c4c30589af0fe6 0x164282876f002e 0x2c3b6800b0ee2))) (q (q (w 0xc5db40298492 0x34453c864f077a 0x54400340038532 0x193c08b805996e6) (w 0x15c298801d1096 0x170c06880d50156 0x4140268713027a 0x12dc4de8002803b)) (q (w 0x41400e876f0a0a 0x9b424180348007 0x1db431483ab0e26 0x21944338694803b) (w 0x120c31484b3047e 0xc3b683ab003a 0x1dc4014876b009a 0x3a001c0170016)))))) (q (q (q (q (q (w 0x9e4038400b890a 0x76244800e802f 0x3a014c03b0e25 0x11c16340358a9e) (w 0x6c447f80dd078e 0xee20488dd05fa 0x1d52023c62503e1 0x186001855f16ee)) (q (w 0x2e7c32b82f90039 0x171c1bd8625108a 0x7600182c30abe 0x7414184810489) (w 0x307c30d401d80c2 0x171c1d5819103b6 0xb0c00e86290abe 0x3a00ec0290006))) (q (q (w 0x8c312824310da 0x1c611b824e80c3 0x1e6034806d01d9 0x5c2042c5c71341) (w 0x88c10f84930c62 0x196c29a8585041e 0xe2c22d83691186 0x414272849f0326)) (q (w 0x3004161855f0c16 0x22bc02e4099885e 0x1d544f48151091e 0x87c0b081a480bb) (w 0x157c02e40a78586 0x20bc1bd405d8006 0xc02e801d0052 0x71c11d80ec8153)))) (q (q (q (w 0x774279825b14c2 0x12ec1c1813d0b86 0x91c16185c70c16 0xa40438098816b) (w 0x26605485e70006 0x1dec3da845b03c5 0xc02e82c30132 0x1940678bbe8133)) (q (w 0x34a032c30702c6 0x2d2054c6290d4e 0x3fc07740b58052 0x9d4138862903ce) (w 0x45c1af81df03ca 0x233c0ed81910b02 0x2d4433800f074a 0xb0c02186290152))) (q (q (w 0xc2e380290abe 0x18d204cc099003a 0x67a054c6631212 0x98459c820f16ee) (w 0x1ddc14185eb0242 0x157c04c876d008e 0x2c6a023c0030586 0x2cc05688b11296)) (q (w 0x78c45187cb08b6 0x1384023876b045a 0x11e00182c30132 0x1f94042811706f1) (w 0x157c2e38483117e 0x21631480430586 0x11e0148003008e 0x78c298845b0871))))) (q (q (q (q (w 0x41406880d514f2 0x1743b582c30eda 0x21404c8003008e 0x21ca001c0290006) (w 0x5cc2584047846e 0x17631388e70756 0x1e6a042c15306f5 0xc28589b91646)) (q (w 0x1e2c58f87888133 0x6d205ac5090a16 0x21e400740c986ae 0x34e4a187a2819f) (w 0x34a06dc9430f4d 0xc2848099163e 0x8c121800a81a7 0x2e2e48625135a))) (q (q (w 0x2ce46038ab91251 0x34c62e800b000a 0xc14d802901b6 0x2e1f482a1053a) (w 0x2c1c091834d04cd 0xa0c116802d0232 0x34e33c8134805b 0x36e2178915160d)) (q (w 0x64c24f81550945 0x19cc36880db0566 0x3004150829d0cf2 0x26da072c5e7085e) (w 0x55c27f884f024a 0x12f414280e481db 0xb41f480051672 0xc14e82a10016)))) (q (q (q (w 0x3941428b388017 0x1f3406940ef8a16 0x3ee150829d0cd2 0x3ec092881f0ef9) (w 0x55c0bf801f16aa 0xdec3c085091786 0xa6c30581b3010a 0x12081c00b0006)) (q (w 0xa8401680e5097a 0x832072c0a3053a 0x209c0bf867d02a2 0x214c2fb86fb03a6) (w 0x28c07281c9050a 0x10bc005829b0052 0xa741508103005a 0xc08180ef0006))) (q (q (w 0x154c495878a8017 0x17342c686230222 0x17cc2198266805b 0x7c06940e58bea) (w 0x2204100817d02fe 0x1b44001829b0f12 0x75200fc78d0cf2 0x213c069c78b0abe)) (q (w 0x1724247802d003e 0xc005829b0416 0x20341db809c81df 0x182c077846f1892) (w 0x1b0432a82a1053a 0x7c497878d180a 0x1dec2e4848f005a 0xc14d800b0416)))))))) (q (q (q (q (q (q (w 0x2c001877b016a 0x2bf40898726803f 0x3014360801f0f6a 0x7e005878d0c16) (w 0x1e240e9820102fd 0x123c01686bf0be6 0xc051877b0b92 0x1dea04ec20b050a)) (q (w 0x63c58f82e915fa 0x1424285878b0f12 0x27400f40b58006 0x2e14d800b016a) (w 0x18742f08865001d 0x4e431485c908f6 0xc3c28a8264803f 0xeac314855f03be))) (q (q (w 0x157c5d386a4813b 0xa6c00f8a730aa6 0x7e00580030c52 0x16742d685e1019d) (w 0x11ec01d861d1372 0x18a400180290b92 0x1a92067c5030272 0xa428480cf013a)) (q (w 0x2c00f809d8006 0x7e249800b8536 0xc00f894901a5 0x80a067c48f0016) (w 0x1e42069caa700a6 0xd2a077c1c30c4a 0x1e2c069878912a2 0xc3c680cf1292)))) (q (q (q (w 0x1dea067c01f0016 0x28c00580cf0926 0xa1424980ee819f 0x33c00580030572) (w 0x40e1168122819f 0x44e15f80ff1549 0x456067800b0c52 0x298c34a85ad11a9)) (q (w 0x252435285c70086 0xafc07f86291702 0x2c0678003022a 0x262067c0cf0906) (w 0x2dd41334099963e 0x7c05a411597d6 0x2c7c002401f819e 0x47e00183e90233))) (q (q (w 0x142400581130d49 0x7c06780030c52 0x44e069877c8017 0xc404e800b0076) (w 0x33c281850b003e 0x2ea005c0030052 0x1b4406d82b70326 0x25ec33886390d5a)) (q (w 0xad43d9401f885e 0xee001800b1782 0x1e8c31285bb00a9 0x1fa201dc0290076) (w 0x172447a80610ace 0x2766308a4e80ab 0x27460387a70375 0xec02a81051322))))) (q (q (q (q (w 0xee001800b0052 0x1e5405dc0b71699 0xec002800316aa 0x1ef201dc0a30006) (w 0x9cc47a881f04f2 0x3bc01d877f06f6 0xcea01dc0a30006 0x864108801f097a)) (q (w 0x24ec2f38c010146 0xc00580cf885e 0x165c119811481b7 0x123c01641158b22) (w 0xa6c14e82b101ca 0x452016c2150b92 0x9641b782331892 0x1e34016825d0fae))) (q (q (w 0x3b410a8b6502ae 0x1e343c5877b16ca 0x182c051803b01b6 0x15201dc0030016) (w 0x1e8c3bf88f50eb2 0x84400f40558366 0x7e217893b0432 0x26e405a879f00aa)) (q (w 0xec284850b02f2 0xee00580030052 0x444007859d0191 0xfc59189c3114e) (w 0x182c28784bb01a6 0x171c005820f0006 0x1bba02ac03b0abe 0x3c0b68545056e)))) (q (q (q (w 0xd44436829b08b6 0x18940118b2300c2 0x8e2af85c7041e 0x8c3cd80bb0009) (w 0xec005802900aa 0x20ba011c0030146 0xdec06984af0176 0x13840148023010a)) (q (w 0x3bc00180a30076 0x2c06780238006 0xb43c140558006 0x8c2f582830176) (w 0x28c3bd800b0422 0x442016c0550006 0x150400785e1090a 0x157c01f80d30ada))) (q (q (w 0x13240bb8c3480c3 0x12d42c285350996 0x83c28a89e9075e 0x2c10c86fd0abe) (w 0x1dec01680610f12 0x154001803b0146 0x161429a81f8805b 0x14543aa83af02a2)) (q (w 0x1dec10c86fd005a 0xc051802300aa 0xec2af800b041e 0x138408980848047) (w 0xa6c42d811e805b 0xec0d9802d0132 0x2c01181750a16 0x300400f402d8006)))))) (q (q (q (w 0x142c01685e7085e 0x2d4001800b0046 0x8e13f801f8046 0x1a92016c249003d) (w 0x24257830f01da 0x844011878106f6 0xc4005820f0c16 0x4a011c003003e)) (q (w 0x6dc314855f0086 0x20c03380ca8027 0x13345a184830102 0x8c1078a8b021e) (w 0x864016824b0762 0x2e001801f0016 0x203413382171379 0x154c14d825c803f))) (q (q (w 0x1d32011c351135a 0x3ea016c29d0506 0x55c5e1817f00be 0x7c2188a208077) (w 0x12f401d82b1033a 0xa74150802d000a 0x2c3b9860b0536 0xc082830502ae)) (w 0x2c01187771292 0x26bc00185c907d2 0x1dc43b6800b0c16 0x1f8016))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139649050722388),(1,17114497064),(2,1026874047126208553),(3,8560081975006121230376),(4,1139536614907363414),(5,17114497109),(7,14631420108),(9,9408879932815281881261),(11,574473395282612384192801513524),(12,9798992004),(13,3557179397),(14,1148534458916708392),(15,9408875428665898991720),(16,97926828775478587331739657),(18,8560118007649551155240),(19,2555893127110155823988240645005344),(20,1736867),(21,1876181),(23,1044953874766020741),(24,15100207189),(25,70126146885093315647807548),(26,77380587489735545162416290),(27,7637843850511506276487),(28,262461424355815330642527404036),(30,584377824689692690899568074804),(31,127008962699471),(32,970583075800442688314964295726),(35,74357940935341591244529716),(36,140202833780944),(37,1040450275608510599),(38,1908776),(39,1153061707440627872),(40,16980386007),(41,140203236565127),(44,8560081973904729767955),(45,16980287575),(46,9408979012007151009878),(50,1040449721154461736),(52,9195020328),(54,9195003944),(55,9731907624),(56,9002857887516893413428),(57,936845490254913669),(58,95118494408840),(60,1040411787466358824),(61,123709823836320),(62,1044962122244219016),(63,7674638256168252833927),(67,53332153114664),(68,309517048311140429884584960032),(69,139103322087612),(70,130857387729111),(71,69827377807461),(72,68723033874464),(73,7114047520),(77,139103322210519),(78,222657614880774),(79,4612140932571314167849),(80,7859159749997756579892),(81,6980034645),(82,123617277219021112790482961),(83,1040432680737505320),(84,1787985129843507204),(88,16979255381),(92,29140413915141),(94,1013431426019287174),(96,117107988783156),(97,10000310324),(99,14295408692),(105,1148544913941979177),(108,117112150016204),(110,8560302679978654875781),(111,77380624540860126845993086),(112,137454054760658),(113,9408825884671951413410),(120,1824008432324231172),(122,127008962699303),(123,1139534415145902166),(124,4686036002956273893393),(126,77078356093389130263961686),(129,68723033874473),(139,102266460979240),(140,77077544364521915670757417),(141,139095066730549),(142,8322375767),(146,463926289976598566),(149,4161118240),(150,4612154448320548741165),(151,314473646126955815360006520848),(152,10773132750418941878276),(153,8560118009300698333224),(157,90718635196456),(158,125905154768936),(159,572025879267123253),(160,4095636594410358423596),(161,125905692565556),(162,125905155432500),(164,81922609545268),(165,1026915284114505769),(166,563008234316013609),(172,20771662150584470628220521474433597484),(173,118761551675525),(174,32040334631906914376974357),(175,4575346525265165926444),(176,127005338427432),(177,127004801294376),(178,7969952775289411379241),(179,95668719894569),(180,7449591855),(181,1515561),(183,2109620688964945342835172097466404),(185,1148541615004549206),(189,8154424768003639320629),(192,21103725760616665366321801553984733228),(193,5839142991),(194,15052975560844552863820),(195,55528894382125),(196,101716034101288),(197,91820295004200),(198,5839044670),(203,981902929958592674),(204,11879309372),(205,4058752127208774164559),(208,1071984270166253608),(211,77076695575638383357132852),(212,140204712829133),(213,123153624596567),(214,1144053407936053374),(217,8322211925),(218,8781695140107338227888),(220,15033565217),(221,1819512526862622758),(222,32038748067791490533965828),(223,1368083),(224,123709958037649),(226,8389484597),(227,102266259734690),(231,53332153114677),(232,981903480318443653),(238,134155922612429),(241,1148545463832264791),(242,138554371768461),(244,4612172464368526991401),(247,1648378493358686257),(249,4095636603756207259692),(250,309516445693139242409537978372),(251,123709353992340),(253,53882311630898),(255,2535558723118196673848073116622852),(258,1139534415615606868),(260,990910679573217332),(261,140202765942880),(265,126458937704550),(269,69827377815599),(270,53332488675413),(272,936844940499099784),(274,314474552821491687309802381374),(275,11879456808),(276,9372080965826292457557),(280,1035951073892573280),(283,12550823988),(284,12013690932),(288,32038674240281149647765508),(291,140203235794984),(294,846777896022474804),(295,9002857885867223318580),(296,9002857885867223187508),(297,9002839868169239298100),(298,9002857882567748780084),(299,69827377741886),(304,1515573),(305,1122336),(308,9445881522748867059900),(311,4095636601008770613294),(324,2150190464162686841557547969822724),(325,12685107252),(326,119860458823823),(328,103915527094324),(329,1153061708783010014),(330,16980090932),(332,56631627087879),(339,8523726907),(340,15638241320),(342,38388006936211196383404064),(343,8523620439),(350,47834393460768),(353,15638257704),(365,114360954527880),(370,6510067772),(374,4612140928722553610260),(375,468430992672677895),(386,68722496970784),(388,139103522553943),(392,14965989414),(395,468429893160771601),(396,1153061709118496993),(406,4094124070),(412,932334193106534532),(425,117661972291668),(442,968383332164452484),(443,3557031941),(445,138552828133500),(447,8523395679932774629508),(449,127008962355252),(450,1098997070630109317),(457,1013430876934627488),(460,1148541614937571541),(461,9482766002593492795444),(463,8389042196),(470,123709823836305),(487,468396903785209861),(498,307041169856085833996399394848),(499,9261364524272049627284),(506,7231862344207974834228),(509,999917878962077846),(523,262472306053440099686055247892),(524,1144032512986611838),(528,139102449033303),(546,4686036002956609306684),(575,490947339595644932),(585,6510067760),(601,140752589643984),(610,1035953273654026336),(637,1071984270166769830),(643,1783494178089844768),(646,1153045214162190541),(657,68726724976693),(662,68725986803765),(664,5838544903),(669,1139532216122646624),(680,1135037413527748780),(703,572014334193483817),(705,14228119636),(719,139103657705574),(721,9335178530961013309619),(727,29139809861637),(735,16980549684),(737,16443547700),(738,16443416628),(745,68726054076475),(748,1153061707439792191),(751,68727664525357),(757,8389042212),(774,1144038014773264510),(791,1148541614534819985),(793,216055242866692),(794,218254266122244),(796,1751958533056086060),(797,222652312633348),(801,3252489),(804,3350793),(807,3099287203109908037636),(808,572024229395554336),(815,9335178535360335151292),(816,8388976657),(820,1769972931565568044),(822,1783483730447679532),(823,1769972933713313868),(824,1819512527466643500),(829,69827377619015),(831,1148557009576755388),(834,9408979010358152020020),(837,3318085),(841,3252551),(845,1824016129241759820),(848,17114554581),(850,1035951623716372582),(855,9002857885867223064628),(859,127008023158934),(863,68727664844845),(867,77380587633839737316589620),(870,490925348289355796),(878,139103255052384),(890,139103523487844),(891,563009331076177940),(902,1139533865390080096),(903,14631444613),(906,76473561164703735578198178),(909,123709890871429),(917,69827377455136),(930,6510305367),(931,8389091360),(932,68723637919785),(935,1026944425064693846),(937,127558852010071),(938,130857387614374),(941,4026966036),(942,2150175607069896729350563697115180),(948,140204712501300),(954,563003284902903825),(967,57181517570055),(976,53330475032593),(985,5704687648),(987,68726255427661),(988,8523669545),(993,3911092583682565021717),(997,507957),(999,1139534415548506272),(1004,118211795263540),(1006,9002839868169843277876),(1008,32040076422541273759072332),(1009,9408979022453115945148),(1010,9445881510652762488994),(1012,1139514621251829812),(1014,69827377872990),(1017,14429610036),(1020,69827377872958),(1021,127008962683044),(1022,7859141735599918301236),(1023,122060287959175),(1026,1112492474402766900),(1027,9408979012007419461684),(1028,1153060608197492924),(1030,32039854985043497118449708),(1037,118761551667347),(1038,8523218976),(1040,468430992873914404),(1042,139103723774005),(1043,1148515222631358516),(1044,66498779337645338905329716),(1046,140754468692020),(1047,1148557008703864884),(1052,8523235366),(1057,1819512527466668073),(1058,9445881522749001547998),(1061,1098981124422664244),(1062,4026966052),(1066,140202162692303),(1067,16980336855),(1068,15101255893),(1071,69821740089361),(1072,69827377856604),(1075,9408974512256620175567),(1079,67626139820052),(1080,123709487718493),(1082,68725651185684),(1087,5704687652),(1095,10804690952),(1105,459414994304696340),(1106,1153061709319823535),(1107,1148553160883396798),(1112,434214),(1114,6912925703),(1121,38085074455495893823635532),(1134,127008694296791),(1137,224853684822022),(1145,127008492937429),(1157,1040455223477338247),(1158,1139534415213011092),(1172,37480611392548597437677612),(1182,507923),(1187,9445881522747994710178),(1188,6912720937),(1190,1139531666433941652),(1195,563003286044188704),(1202,8523227183),(1209,563003285440167968),(1211,572024229395554366),(1213,8389361723),(1224,2751725575),(1240,262474420308416725801299705877),(1246,3837386691975785865248),(1248,70126220933327874010955926),(1257,8523595835),(1258,1108004270019068111),(1263,70126110225840185393381574),(1273,936844940499099788),(1278,468430992873742368),(1283,6912622639),(1289,9408902454662783434928),(1295,55531511914501),(1300,1153045214162182304),(1302,31435797989182994966487072),(1311,69825498636373),(1314,563003285842878496),(1315,68725651120160),(1319,794644),(1320,9261310487120478986302),(1321,140754602934447),(1329,1153061709118496990),(1330,53881573187643),(1337,1153061708313141438),(1340,262149),(1347,8523849822),(1350,1139538264443338916),(1355,139102651064525),(1356,1368126),(1358,118761685901447),(1359,9076798001593969721479),(1360,15101255815),(1363,140203236565158),(1370,9224371956932157210771),(1376,1013431976446263501),(1377,1040434),(1378,1040437),(1380,923334691372802184),(1381,123315045764145496264917068),(1399,9335178535360133562461),(1402,6308945958),(1406,5839167558),(1425,140204712976574),(1436,6510051376),(1438,1139538264174731440),(1439,139102651064468),(1441,123706870472837),(1446,55528894308372),(1449,7181320242),(1450,6912647209),(1457,5839044627),(1465,311315),(1470,68725584339012),(1475,1040494),(1479,30829305680793252013326340),(1489,1819512527600820256),(1491,60480119693353),(1500,141304223744096),(1501,140203236311206),(1506,140203236565190),(1511,139103724937380),(1513,8523825262),(1514,1040491),(1517,61029808136254),(1520,1139536064882180192),(1522,15503843494),(1527,9408974493560760926310),(1530,55529364168745),(1534,12027628455864977121286),(1538,222108462866476),(1551,140200551743650),(1553,385056),(1571,1368114),(1572,309517049787042102961060036652),(1578,1153061706232332450),(1592,309517049897767611647807627342),(1594,1819512526795538464),(1604,436900846203306001),(1605,2751627281),(1617,335889)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x2ce418282110111 0x2d540014023820a 0x9a4073800e805b 0x307c62a823704ee) (w 0x1da42df86c70fd2 0x176c3128a53005a 0xee00587710052 0x10e0ab83cf01a1)) (q (w 0x18ea02ac1bb18e9 0x1dcc18280550086 0xc3c7815716e6 0xec3bb81050016) (w 0x7c3b5876d0ee2 0x1dac0ab83110016 0x2c0018771003e 0xee094816e803f))) (q (q (w 0xaac24484910069 0x18945918845114a 0xd62af85c70052 0x1dbc0de81bf154d) (w 0xa0c0818129024e 0x1dcc01a87770bd6 0xd6001801f0016 0xd400f81190ed5)) (q (w 0x10e00580030eda 0x1d1434d84611911 0xc143d08775180a 0x14540f14055820e) (w 0x52407980ea80bf 0x27cc03f80950522 0x124400783a900ee 0x424413805f0912)))) (q (q (q (w 0x20bc3bb80550df2 0x1dcc01480350086 0x7c005876d0006 0x201c62a8204803f) (w 0x18a4014802d0ed2 0x1dc2016c00b0eee 0x1ddc2ed802d0632 0xb600f86290016)) (q (w 0x55c5d385d904bd 0xd6001801f0c52 0x5ac0ec81d7049d 0x16c42af82930026) (w 0x4e314848314c6 0x1d24009805f0ed5 0x120c53987e50536 0xb401a87710abe))) (q (q (w 0x18a4001800b0052 0xe840da4013803e 0x59c0fe88a7001e 0x157c2e3850301a6) (w 0x2f1417c8053154e 0x14243b8850b0ede 0xe00580030026 0x2e09e82a9000d)) (q (w 0x62009c0cd0031 0x3600a800d0022 0x38c1ba881b032d 0x3442a840702b6) (w 0xefc2e4840707f2 0x284a008c48f0006 0x3e409740158586 0xa3404b401f8e56))))) (q (q (q (q (w 0x3a014c1091592 0x89c5648029073a 0x16c42d1402d8212 0x10e2a98754806b) (w 0x1de2029c487001d 0x110c00740558452 0x2e423f405f88aa 0xf5c1ed85f10b2e)) (q (w 0x18605b886f016e 0xa4203bc00d038d 0x3419c407f801a 0x20e00687fc8103) (w 0x209a042c00d032d 0x3438a4089801a 0x25e0068828812b 0x251a04cc00d0d09))) (q (q (w 0x341bf40b5801a 0x2ee00681a68173 0x45a064c00d18a9 0x2a74040400d801a) (w 0x32e223800e8103 0x122067c59d07cd 0xbec01b40498756 0x1b40348018806f)) (q (w 0x1de40e7879280d3 0x36e0e8801881a7 0x1de2071c59f0f45 0x39605580b7121a) (w 0x39e3d280110efd 0x3ae3d780110f09 0x1e4a076c2130f15 0x1a92077c77b0022)))) (q (q (q (w 0x26c2079c7a50092 0x1f3c00740f9845a 0x40e105879281f7 0x43e3c080110f55) (w 0x1bda072c01101c9 0x40a088c2870d9a 0x1de2072c0eb01ca 0x1a2089c787167e)) (q (w 0x11f41fc8325078e 0xb0c2e584090756 0xacc3e5411585fa 0x1df208bc75b01a2) (w 0xb208cc79d0022 0x10944a6406f80de 0x116c068849f0156 0x2dc08b411f91e6))) (q (q (w 0x44082811f0ef2 0x5ec33f411f81ce 0x16f414d82e504f2 0x47c3c380031646) (w 0x15c447411f81ce 0x44072807d01be 0x1f60758bb90206 0x1e1c00180fd009d)) (q (w 0x47c0818bb900fa 0x2b1407380eb0586 0x6e442b806e809f 0xc31280b480fb) (w 0x6aa06fc787016b 0x41422d87070382 0x11406a83f30202 0x22c41508b8f0a62)))))) (q (q (q (q (q (w 0x228c3e580b3015a 0x6aa022c3e906f6 0x46c02240e58092 0x2b140734045809e) (w 0xe1420c404f87d2 0xefc35b84070b7a 0x4845e7811881fb 0x1de405b887f169a)) (q (w 0x1140278ac501fa 0x44a027c01107d2 0x36a07ec0ab016e 0x12c4ea80cd090e) (w 0xefc35b88f3080e 0x3d43cd404b8b96 0x1ddc05b8b4d1162 0x11402787a30096))) (q (q (w 0x2b1441280de8097 0x1e6a027c04b01c6 0x21345fa81210ff6 0x2b41408240819b) (w 0x293c06688b1053a 0x4142d787a70f96 0x13c1bd80e3008a 0x2b143d780e50096)) (q (w 0x12c027878506f6 0xa642b8028808b 0xfa456280fd149d 0x9ec07c404b8022) (w 0x13e1168a070502 0x21340e5829d01f1 0x293c02782c10576 0x13e1168a07020a)))) (q (q (q (w 0x336027811d0f01 0x33206dc0030359 0x66a025c0450096 0x2f4c0c086170b1a) (w 0x1de2066c2a317aa 0x37e008879310b2 0x12a40b980e903ed 0x1f8c313805d0756)) (q (w 0x16f429d840b0f0e 0x37c06d86dd00b6 0x114407f807a80bb 0x740d687930f66) (w 0x1c2200ec05d0796 0x322c3c98451075a 0x2dc00e8003035a 0x12c562805d0796))) (q (q (w 0x12e0398018803b 0x11400e87a7009d 0x1760248790808b 0x2b143d78003008a) (w 0x1234029401d803a 0x740e2813e808b 0x83c131813280a7 0x17ac1308b390242)) (q (w 0xb0c082801d0506 0x1de2029c05301ce 0x2b401c40e58006 0xa0c4518377053a) (w 0x41404881c50a5a 0x13a029c01d00a6 0x10c4565404f838a 0x7402780528123))))) (q (q (q (q (w 0x14e06e80b8809f 0x33c06c80e1001d 0x112c20581f70726 0x33e05580b98216) (w 0x1a400c890b01e5 0x102c05c80c5017e 0x2fe1f4803101ca 0x2b401c806f0371)) (q (w 0xa74350801b030e 0x1e2411687cb073e 0x2fc3c980030056 0x13c0e28283158a) (w 0x33c072401b803a 0x3161cf8031017f 0x238c0fd834f0309 0x7d414c822f0a46))) (q (q (w 0x1a8403781b90072 0x71414180b3015a 0x1e2425b812d0796 0x1e4c00182310056) (w 0x6c56280c509c2 0x741cf801d009e 0x2dc06785828037 0x7dc0b983988073)) (q (w 0x37c072844b0f0e 0x2ac00d804f0072 0x2b140774039816e 0x6e00d804f0072) (w 0x45a01cc43b0195 0x219c01c401b8036 0xe6026802b0732 0x13e42c80490f0d)))) (q (q (q (w 0x182056c0b705d9 0x18605b842f0222 0x102c3c3862f0df5 0x21d2059c3ab10b2) (w 0xc306870910e2 0x2fa059cc8b0166 0x740598ac5016e 0x462059cac50036)) (q (w 0x2de087802b029a 0xc3bc80ad00c1 0x7405980ef016e 0x592030cac50036) (w 0x2b601880e50816 0x2b401580490f39 0xea024c03101ca 0xee0f4809f069e))) (q (q (w 0x6c562804900c1 0x142c01d4049803a 0x8c3c4403b8506 0x7401d802b0506) (w 0xf2c02480610036 0x34a00dc01d038a 0x184024801b0006 0xbc009401b958a)) (q (w 0x1ec21f808507f6 0x11f4550810b1582 0x134009c3ab0812 0x237417e8052803b) (w 0x4e28d80128047 0x662017c0bd1569 0xee0458b3d04f2 0x11e03b801b008d))))))) (q (q (q (q (q (q (w 0x94a024c05d0f5d 0x124a029c2390182 0x4142ef8977003e 0x14a00fc5cf0546) (w 0x31c05c40538036 0x2d8c0c18bfc80bb 0x1a4c31a83bd16e6 0x6c02e878a80c3)) (q (w 0x1fcc040805e80bb 0x20600d83bf0412 0xf2042c6611019 0xa5400d85c315de) (w 0xf629f8a8d0b5a 0x6c019801710c1 0xce0b18018802f 0xac00185830ef1))) (q (q (w 0x544131800a8117 0x73400f8929065a 0x2f5415d820f12ca 0x6c08282a3103a) (w 0xaa409e803c8017 0x154013401f8036 0x2c3d5801f0f5e 0xac00184bd0116)) (q (w 0xabc3bc400b820a 0x28fc02a40278006 0xc01380b1043a 0x158c023800e804f) (w 0x7ba01ec08d03ba 0x9ac15381570ca2 0x207415d88430376 0x1b8408282a317aa)))) (q (q (q (w 0x15c1d782da808f 0x322c06b80950e12 0xe6c12780ab0286 0x202429f8607006a) (w 0xc2e1842500aa 0xd600d81050056 0x16dc20c8a9f0031 0x9344028251028a)) (q (w 0x127c22d80d10156 0x2e8c13c87f3006a 0x27402387870f56 0xc2e1808b1322) (w 0x9c005816b020a 0x24a005c01b0056 0x414013c2a317aa 0x6c08480ba806b))) (q (q (w 0x6c1458070808f 0x1c61658b7c80ab 0x19e033806b0031 0x952035c01b04a5) (w 0x6c063408b8036 0x25600d80c0811b 0x4c204ec01b0471 0x6c2df409f8036)) (q (w 0x2b600d85c48157 0x8da058c01b0b85 0x6c0a240b38036 0x2ee00d8294816f) (w 0x1f7203fc01b00fd 0x6c3f940bd8036 0x30600d8768817f 0x193a062c01b1251))))) (q (q (q (q (w 0x6c00240c78036 0x20e00d8082800b 0x1f62065c01b0d5d 0x6c04440cf8036) (w 0x25e00d80968113 0x262069c01b1059 0x6c1fa40998036 0x36600d838281af)) (q (w 0x212a061c01b0185 0x6c09e40dd8036 0x38600d813a81bf 0x282012c01b0049) (w 0x8cc0ac401b8036 0x86c33d85df0b2e 0x55c2bf82a31072 0x7ca050c5090b9e))) (q (q (w 0x95c3fc827d050a 0x7c3b640e9888a 0x1e4c15189490056 0x7e015800b0006) (w 0xaa41b98c71002d 0x2845438bd301be 0x173c3b6878d097a 0x1e4c1f4801f0f22)) (q (w 0x7e005802b0006 0x2bf42e784e317a5 0x1c343bd837b0146 0x1db40018793003e) (w 0xf200fc02b0016 0xfc06c84bb0162 0x2c00f878b0b96 0xf43a9877a807b)))) (q (q (q (w 0x1e4c00f878b0a1e 0x7e005802b0006 0x1fe42938225002d 0xa8c005802b0b06) (w 0x4e009801e8017 0xc30684210011 0xbc00c40098056 0x13ec5288be50602)) (q (w 0x1ee435281dd1532 0x146c00580b701be 0x154c1a980310162 0xdec3fc8a8708b6) (w 0xc30682a30012 0x26009801f0056 0x1fb2005ca29001d 0x10cc21587e104de))) (q (q (w 0x42c259800a8027 0x20341198ac28017 0x7e0598076802f 0x1e1a015c05101d5) (w 0xc43c9402f8006 0x1434005403d8006 0x2fc03380288017 0x36c1bd4029875e)) (q (w 0x101c3ff8018807f 0x101c04040a1819e 0x1140504081819e 0x11659f8a97012a) (w 0x1dcc04ac2a30125 0x252050c1050102 0x25608280a10f02 0x2543bd80810ed9)))))) (q (q (q (q (q (w 0x286065814a812b 0x2082058c42d1459 0x1c3f08121059a 0x274c5328151076e) (w 0x287a003c4b7065a 0x1c06282891892 0x2f5449e80cd0aaa 0x83c151812b0576)) (q (w 0x10a003c81d12ca 0x31419682a702a2 0x1a4003878b01d2 0xaec0958965017e) (w 0xa8c3c48bd5103a 0x162a003c009009a 0x2b2431680750aa2 0x2fc1138067075e))) (q (q (w 0x1c07f81b900fa 0x25401a860b009a 0xa43c840078012 0x83c10c82ad0dfa) (w 0xa6151881d0256 0x2405980a100a9 0xdcc3e184168087 0x2a1c35f87f90f6e)) (q (w 0x10c05587910b9e 0x1d4110807700fe 0x6e405f8067075e 0x1c0b5802901fe) (w 0x2f5401a82a30f12 0x12a003c009012a 0x2fc11383af00ca 0x142c01380ff0372)))) (q (q (q (w 0xd43c48007098a 0xd43bd40078012 0x7c0414007800e 0x7e16180a7004a) (w 0x52a012c2af000d 0x1bd43cd4027817a 0x6ac00340298012 0x2f6c0474035804a)) (q (w 0x1e241518b87031a 0xd40048007004a 0x264453c8060800f 0x12545f0809a804b) (w 0x243be80070012 0xa201ac0090f36 0x1a01ac03507d2 0xbdc38d404390b2))) (q (q (w 0x2b0403d801913be 0xeac204810b017e 0x1d3c025c0091542 0x10c00387b9009a) (w 0x5a2021c0090efa 0x1562e78bd30546 0x154009897b0281 0x177c3cb8043092a)) (q (w 0x2f4c54383730546 0x2401a85cf000e 0x4c42c876e8027 0x4e00480070efa) (w 0x2e201ac5150095 0xc43b78043811a 0x4e0048013000e 0x1a030c04d0095))))) (q (q (q (q (w 0x1454011401d803a 0x8e20487a308fa 0x145417e803b13bd 0x1c1d5840910b2) (w 0x1ee401180ed0012 0x760038495003a 0x572011c10110bd 0x105c1db84b70ba6)) (q (w 0x1543db801701d2 0x95c1b98007092a 0x173c2ef87f90a4e 0x160a009c2a30026) (w 0x74003801310b2 0x34c08580fa802f 0x18ac026803b08a2 0x7600b8785000e))) (q (q (w 0x18ac22880d301f5 0x1a9408685150076 0x7401187b90df6 0x5c003878501ee) (w 0x4c021876a803b 0x4e00b801d000e 0xc41a98043000d 0x1e00983e9000e)) (q (w 0x4e004802700d5 0x5e31c8659013d 0x1bfc0c187750109 0x31c350802d077a) (w 0x1d1c53c80570a62 0x29145278c2301aa 0x1e7400183cb020a 0x1c00481190f2e)))) (q (q (q (w 0x1e242418038803b 0xc243ce8003003a 0xa400380090232 0x1c004879d0022) (w 0x3c2448098803b 0x189406080c908ae 0x1c02287870352 0x57a011c00701d6)) (q (w 0xef43838599062e 0xf94063806f046a 0x4143d783cb0d42 0x41453c8a4f000e) (w 0x1d144fe89bd0126 0x47402d84b7020a 0x16c0248505116a 0x8e00e8023000e))) (q (q (w 0x18ca013c0070081 0x109c0688a1f015e 0xa644de80270cde 0x3bc08280b113fa) (w 0x1eac00e8505096e 0x6cc01f802b000e 0x1c011800301ca 0x19a433086fa8047)) (q (w 0x1a84087802700de 0x27f400380810f0e 0x141425b8105137a 0x34450f81fe8053) (w 0xae0828505085e 0x1d1c015802901c9 0x1c00e8023020a 0xae003804e8053)))))))) (q (q (q (q (q (w 0xac017847d00c1 0xa6003802901de 0x19a407882ef004d 0x12dc50f897b0ce2) (w 0x244052880c804f 0x291c3ae402b8852 0x26f43ba802b093e 0x141425b874713fa)) (q (w 0x244283402b820e 0xac03186490c86 0x31c11a83bd16a6 0x293c4fe80d514f2) (w 0x28c25b8105137a 0x82015c505116a 0x29e460280170d16 0x1d1c15e89fd01aa))) (q (q (w 0x1bc37e81b90cc2 0x2e43c9878d0d42 0x141401580a3011a 0x141405180e5000e) (w 0x1c014801d0046 0x3c22c865e802f 0x68427e80370b5a 0x2fc00c806902c6)) (q (w 0xb0c17e80bb10ae 0x1e1c20c80ab0b96 0x1c00b87a5000e 0x16d462384fc801f) (w 0x2ec061808b0456 0x2ac2e582c305fa 0x5c3d2800f01c2 0x1ada007c0070f0e)))) (q (q (q (w 0x5c3d280cf0832 0x270200ec0070f0e 0x255c22d80bf0066 0x45417e80ef020a) (w 0x1e9420c80070586 0x740728787002e 0x1c44614021800e 0x25cc1c583690642)) (q (w 0xbf4077810512ae 0x1eac03682c3022a 0x1c3c380170f4a 0x392010c7b70042) (w 0x1eba00ec007003a 0x743ce800f0042 0xf2007c009000e 0x7600383cb010e))) (q (q (w 0x14c40068059018d 0x293c06a8a7900ae 0x10c06e8793020a 0x2b400e8001011a) (w 0x19843364001800e 0x39416180008043 0x5c3d2800f003a 0x17c04b4001800e)) (q (w 0x6a007cbbb17ca 0x3c0c4816100fe 0x91c046809d0786 0x340f280148037) (w 0xb7438780dd01ae 0x6c034801901c2 0x2404680ad048e 0x14c0c5800e801b))))) (q (q (q (q (w 0x7c12380790786 0x2d40068007015a 0x5c07380030d42 0x1c02006c001000e) (w 0x1bc29880a90042 0x3543a38c2314f2 0x1e7c02e86a1020a 0x3e001801101c6)) (q (w 0xfcc0a882e91775 0xb0c0f1845b15ea 0x40068017001e 0x19c04e80128003) (w 0xebc084804700e6 0xc14336400d8112 0x4143a38c23004a 0x3e0048001000a))) (q (q (w 0x143d5805b0f5e 0x460048001000e 0x1c00880430f25 0x55c0078bee8023) (w 0x2dcc5a982e902a2 0x31c11a83bd16c6 0x414527899114f2 0x16c0048001000a)) (q (w 0x440048001000a 0x4e6518000801f 0x5ac009800d0df9 0x3c056808d0002) (w 0x1c07280430022 0x2400280ee801b 0x32002c0070002 0x28c002400f8796)))) (q (q (w 0x1c006879d0a16 0x308a002c0090002 0x49401387090202 0x1e942128b4302ae) (w 0x15f403d87af0032 0x14405f80350016 0x1e743d5804b0216 0xeac550840908fa)) (q (w 0x3c000800d000e 0x28c01780050012 0x34003879d0a16 0xc00780090002) (w 0x1e 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1046 := (m.upC 20 0 [21, 28] (by decide))
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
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
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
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
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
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
  intro h11 h12 h14 h15 h27 h28 h32 h33 h44 h58 h59 h60 h64 h76 h78 h79 h91 h100 h120 h188
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u96 := (R u32 Z1606 32)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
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
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1159 85),Z2221,Z3206⟩,⟨(R u79 Z334 79),(R u32 Z1511 32),(R u79 Z2417 79),Z3613⟩,⟨(R u32 (R u12 Z794 12) 32),(R u100 Z1801 100),Z2646,Z3911⟩,⟨(R (R Z1013 u28 28) u148 148),(R u101 Z1996 101),(R u120 Z2906 120),Z4127⟩⟩,⟨⟨(R u1 Z39 1),(R u120 Z1218 120),(R u101 Z2311 101),Z3262⟩,⟨(R u1 Z415 1),(R u32 (R u27 Z1558 27) 32),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3668⟩,⟨Z883,(R u100 Z1867 100),(R u120 (R u100 Z2692 100) 120),Z4004⟩,⟨Z1038,(R u120 (R u100 Z2049 100) 120),(R u121 Z2933 121),Z4149⟩⟩,⟨⟨(R u1 Z92 1),Z1305,Z2361,Z3351⟩,⟨Z495,(R (R (R u32 (R Z1632 u28 28) 32) u64 64) u160 160),Z2551,Z3755⟩,⟨Z926,(R u101 (R Z1904 u69 69) 101),(R u120 Z2791 120),Z4032⟩,⟨(R u85 Z1068 85),(R u121 Z2096 121),(R u121 Z2980 121),(R u85 Z1068 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R (R Z1443 u76 76) u91 91) u96 96) u124 124),Z2387,Z3500⟩,⟨(R u79 (R u78 Z648 78) 79),Z1755,Z2594,Z3824⟩,⟨Z969,(R u101 Z1941 101),(R u120 Z2838 120),Z4090⟩,⟨(R u85 Z1109 85),Z2166,(R u121 Z3143 121),(R u85 Z1109 85)⟩⟩⟩,⟨⟨⟨(R u1 Z10 1),(R u85 Z1169 85),(R u100 Z2254 100),Z3210⟩,⟨(R Z349 u69 69),(R Z1525 u14 14),(R u79 Z2424 79),Z3637⟩,⟨(R u79 (R u78 Z805 78) 79),Z1817,(R u60 Z2656 60),Z3917⟩,⟨Z1017,Z2009,(R u120 Z2910 120),Z4133⟩⟩,⟨⟨(R u1 Z45 1),(R Z1229 u96 96),Z2332,(R u120 Z3298 120)⟩,⟨Z455,(R u27 Z1571 27),Z2482,Z3691⟩,⟨Z898,(R u37 Z1873 37),(R u37 (R u21 Z2719 21) 37),Z4014⟩,⟨(R u21 Z1044 21),(R u120 Z2053 120),(R u121 Z2937 121),Z4159⟩⟩,⟨⟨(R u65 Z117 65),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2367,Z3359⟩,⟨Z505,(R u101 (R u65 Z1704 65) 101),(R (R Z2562 u58 58) u178 178),Z3774⟩,⟨Z931,(R u37 Z1908 37),(R u120 Z2795 120),Z4040⟩,⟨Z1076,(R u121 Z2109 121),(R u121 Z3037 121),Z1076⟩⟩,⟨⟨(R u100 Z177 100),(R u21 Z1452 21),Z2399,Z3517⟩,⟨(R u78 Z709 78),Z1765,Z2613,Z3868⟩,⟨(R Z988 u91 91),(R u37 Z1960 37),(R u120 Z2842 120),Z4102⟩,⟨Z1129,Z2170,Z3166,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u32 Z1187 32),(R u37 Z2278 37),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z400,(R u78 Z1543 78),(R u79 Z2428 79),Z3644⟩,⟨(R u21 (R u1 Z836 1) 21),(R u100 Z1853 100),(R u100 Z2676 100),Z3995⟩,⟨Z1026,(R (R Z2034 u36 36) u56 56),(R u57 Z2925 57),Z4139⟩⟩,⟨⟨(R u65 Z67 65),(R u57 Z1245 57),Z2343,Z3318⟩,⟨Z469,(R u32 Z1608 32),Z2486,Z3742⟩,⟨Z904,(R u37 Z1885 37),(R u101 (R u85 Z2745 85) 101),Z4021⟩,⟨(R u21 Z1052 21),(R u120 Z2057 120),(R u121 Z2941 121),(R u21 Z1052 21)⟩⟩,⟨⟨(R u65 Z129 65),Z1337,(R u78 Z2371 78),Z3413⟩,⟨(R (R (R (R u12 (R Z588 u11 11) 12) u28 28) u44 44) u140 140),(R (R Z1734 u33 33) u36 36),(R (R Z2567 u58 58) u178 178),Z3810⟩,⟨Z936,(R u37 Z1914 37),Z2804,Z4044⟩,⟨(R u21 Z1081 21),Z2126,(R u57 Z3111 57),(R u21 Z1081 21)⟩⟩,⟨⟨(R Z188 u76 76),(R u85 Z1475 85),(R Z2408 u15 15),Z3524⟩,⟨(R u78 Z723 78),Z1785,(R (R Z2618 u59 59) u179 179),Z3899⟩,⟨Z993,(R u37 Z1971 37),Z2858,Z4117⟩,⟨(R u21 Z1140 21),(R (R (R (R Z2194 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1140 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u32 Z1199 32),(R u37 Z2290 37),Z3258⟩,⟨Z405,(R Z1548 u96 96),Z2439,Z3661⟩,⟨(R u85 (R u65 Z862 65) 85),(R u100 Z1859 100),(R u100 Z2683 100),Z4000⟩,⟨Z1030,(R u120 Z2045 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4143⟩⟩,⟨⟨(R u65 Z71 65),(R u121 Z1271 121),(R Z2354 u14 14),Z3323⟩,⟨Z479,(R (R (R u32 (R Z1628 u28 28) 32) u64 64) u160 160),(R Z2511 u33 33),Z3749⟩,⟨Z922,(R u101 Z1894 101),Z2771,Z4026⟩,⟨(R u85 Z1061 85),(R u57 Z2074 57),(R u121 Z2945 121),(R u85 Z1061 85)⟩⟩,⟨⟨(R u12 Z146 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u78 Z2375 78),Z3488⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u100 Z1751 100),Z2590,Z3818⟩,⟨Z946,(R u101 Z1936 101),Z2826,Z4082⟩,⟨(R u85 Z1104 85),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3129,(R u85 Z1104 85)⟩⟩,⟨⟨(R u78 Z291 78),Z1500,Z2413,Z3598⟩,⟨(R u79 Z773 79),(R u100 Z1797 100),Z2642,Z3907⟩,⟨Z1002,(R u101 Z1985 101),(R u120 Z2899 120),Z4123⟩,⟨(R u21 Z1144 21),Z2217,Z3188,(R u21 Z1144 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u85 Z1166 85),Z2222,Z3207⟩,⟨(R u79 Z335 79),(R u32 Z1513 32),(R u79 Z2418 79),Z3632⟩,⟨(R u12 Z795 12),Z1808,Z2647,Z3912⟩,⟨(R (R Z1014 u28 28) u148 148),(R u101 Z1997 101),(R u120 Z2907 120),Z4128⟩⟩,⟨⟨(R u1 Z40 1),(R u120 Z1221 120),Z2325,Z3263⟩,⟨(R (R Z429 u11 11) u137 137),(R u32 (R u27 Z1560 27) 32),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3670⟩,⟨Z894,(R u100 Z1868 100),Z2700,Z4007⟩,⟨Z1039,(R u100 Z2050 100),(R u121 Z2934 121),Z4152⟩⟩,⟨⟨(R u1 Z100 1),(R (R (R Z1310 u28 28) u58 58) u154 154),(R u78 Z2362 78),Z3353⟩,⟨(R u78 Z502 78),(R u101 (R u65 Z1692 65) 101),Z2553,Z3756⟩,⟨Z927,Z1905,(R u120 Z2792 120),Z4033⟩,⟨(R u85 Z1069 85),(R u121 Z2100 121),(R u121 Z2981 121),(R u85 Z1069 85)⟩⟩,⟨⟨(R Z164 u36 36),(R (R (R (R Z1445 u76 76) u91 91) u96 96) u124 124),Z2388,Z3501⟩,⟨(R u78 Z651 78),Z1756,Z2600,Z3825⟩,⟨Z972,Z1957,(R u120 Z2839 120),Z4093⟩,⟨(R u85 Z1111 85),Z2167,(R u121 Z3144 121),(R u85 Z1111 85)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),(R u85 Z1170 85),(R u100 Z2260 100),Z3211⟩,⟨(R Z375 u136 136),(R u78 Z1532 78),Z2425,Z3639⟩,⟨(R u79 (R u78 Z807 78) 79),(R u100 Z1845 100),(R u60 Z2662 60),Z3982⟩,⟨Z1018,Z2011,(R u120 Z2911 120),Z4134⟩⟩,⟨⟨(R u65 Z63 65),Z1235,Z2335,(R u120 Z3304 120)⟩,⟨Z459,(R u79 Z1595 79),Z2483,Z3692⟩,⟨Z899,(R u37 Z1875 37),(R u37 (R u21 Z2720 21) 37),Z4015⟩,⟨(R u21 Z1046 21),(R u120 (R u100 Z2054 100) 120),(R u121 Z2938 121),Z4160⟩⟩,⟨⟨(R u65 Z118 65),Z1322,(R u78 Z2368 78),Z3384⟩,⟨(R Z509 u76 76),Z1712,(R (R Z2563 u58 58) u178 178),Z3794⟩,⟨Z932,(R u37 Z1910 37),Z2796,Z4041⟩,⟨(R u21 Z1077 21),Z2117,(R u121 Z3039 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u100 Z180 100),(R u21 Z1456 21),(R Z2404 u15 15),Z3519⟩,⟨(R u78 Z718 78),Z1782,(R (R Z2615 u59 59) u179 179),Z3870⟩,⟨Z989,(R u37 Z1961 37),Z2849,Z4114⟩,⟨(R u21 Z1130 21),Z2181,Z3167,(R u21 Z1130 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u32 Z1190 32),(R u37 Z2281 37),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z401,Z1544,Z2429,Z3645⟩,⟨(R u21 (R u1 Z842 1) 21),(R u100 Z1854 100),Z2677,Z3996⟩,⟨Z1027,(R u100 Z2042 100),(R u57 Z2926 57),Z4140⟩⟩,⟨⟨(R u65 Z68 65),(R u57 (R u27 Z1248 27) 57),Z2346,Z3319⟩,⟨(R u12 Z473 12),(R u32 Z1609 32),Z2487,Z3745⟩,⟨Z906,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u101 (R u85 Z2746 85) 101),Z4023⟩,⟨(R u21 Z1057 21),Z2064,(R u121 Z2942 121),(R u21 Z1057 21)⟩⟩,⟨⟨(R u65 Z130 65),Z1338,Z2372,Z3418⟩,⟨(R (R (R (R u12 (R Z589 u11 11) 12) u28 28) u44 44) u140 140),(R (R Z1735 u33 33) u36 36),Z2586,Z3811⟩,⟨(R u27 Z941 27),(R u101 Z1932 101),Z2806,Z4045⟩,⟨(R u21 Z1083 21),Z2135,(R u57 Z3112 57),(R u21 Z1083 21)⟩⟩,⟨⟨(R u78 Z284 78),(R u85 Z1481 85),Z2409,Z3525⟩,⟨(R u79 Z765 79),(R (R Z1787 u33 33) u36 36),(R (R Z2619 u59 59) u179 179),Z3900⟩,⟨Z995,(R u37 Z1972 37),(R u120 Z2887 120),Z4118⟩,⟨(R u21 Z1141 21),(R (R (R (R Z2195 u11 11) u44 44) u59 59) u171 171),(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1141 21)⟩⟩⟩,⟨⟨⟨Z35,(R Z1205 u56 56),(R Z2299 u173 173),Z3259⟩,⟨Z406,Z1553,Z2444,Z3663⟩,⟨(R u85 (R u65 Z868 65) 85),(R u100 Z1862 100),(R u120 (R u100 Z2685 100) 120),Z4001⟩,⟨Z1032,Z2046,(R u121 Z2930 121),Z4146⟩⟩,⟨⟨Z87,(R u121 Z1280 121),Z2356,Z3325⟩,⟨(R Z484 u14 14),(R (R (R u32 (R Z1629 u28 28) 32) u64 64) u160 160),(R u121 Z2516 121),Z3750⟩,⟨Z923,(R u101 Z1896 101),(R Z2776 u56 56),Z4027⟩,⟨(R u85 Z1062 85),(R u57 Z2076 57),(R u121 Z2977 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R (R u27 (R Z1364 u11 11) 27) u28 28) u59 59) u155 155),Z2382,Z3491⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u100 Z1752 100),Z2591,Z3820⟩,⟨(R u27 Z954 27),(R u101 Z1937 101),(R Z2829 u56 56),Z4084⟩,⟨(R u85 Z1106 85),(R (R (R Z2143 u44 44) u58 58) u170 170),(R u121 Z3132 121),(R u85 Z1106 85)⟩⟩,⟨⟨(R Z296 u69 69),(R u32 Z1501 32),Z2414,Z3599⟩,⟨(R u79 Z774 79),(R u100 Z1798 100),Z2643,Z3908⟩,⟨Z1008,(R u101 Z1986 101),(R u120 Z2901 120),Z4124⟩,⟨(R Z1154 u151 151),Z2218,Z3196,(R Z1154 u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u85 Z1167 85),Z2250,Z3208⟩,⟨(R u79 Z344 79),(R u32 Z1515 32),Z2420,Z3633⟩,⟨(R u32 (R u12 Z796 12) 32),Z1809,(R u60 Z2649 60),Z3913⟩,⟨(R (R Z1015 u28 28) u148 148),(R u101 Z1998 101),(R u120 Z2908 120),Z4131⟩⟩,⟨⟨(R u1 Z43 1),(R u120 Z1224 120),Z2329,(R u120 Z3292 120)⟩,⟨(R u65 Z434 65),(R u32 Z1562 32),Z2465,Z3689⟩,⟨Z896,(R u100 Z1869 100),(R u37 (R u21 Z2710 21) 37),Z4008⟩,⟨Z1040,(R u120 Z2051 120),(R u121 Z2935 121),Z4153⟩⟩,⟨⟨(R u1 Z104 1),(R (R (R Z1311 u28 28) u58 58) u154 154),(R u78 Z2365 78),Z3355⟩,⟨(R u78 Z503 78),(R u101 (R u65 Z1698 65) 101),Z2557,Z3757⟩,⟨Z929,(R u37 Z1906 37),(R u120 Z2793 120),Z4037⟩,⟨(R u85 Z1073 85),(R u121 Z2102 121),(R u121 Z2982 121),(R u85 Z1073 85)⟩⟩,⟨⟨Z173,Z1447,Z2390,Z3505⟩,⟨(R u78 Z654 78),Z1758,Z2604,Z3854⟩,⟨Z981,Z1958,(R u120 Z2840 120),Z4094⟩,⟨(R u85 Z1112 85),Z2168,(R u121 Z3150 121),(R u85 Z1112 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1180,(R (R Z2272 u76 76) u124 124),Z3227⟩,⟨(R Z378 u136 136),Z1533,(R u79 Z2426 79),Z3641⟩,⟨(R u79 Z812 79),(R u100 Z1846 100),(R (R Z2670 u36 36) u56 56),Z3984⟩,⟨Z1020,Z2020,(R u57 Z2923 57),Z4135⟩⟩,⟨⟨(R u65 Z64 65),(R u57 (R u27 Z1239 27) 57),Z2340,(R (R Z3313 u96 96) u124 124)⟩,⟨(R u12 Z462 12),(R u79 Z1599 79),Z2484,Z3694⟩,⟨Z901,(R u37 Z1876 37),(R u101 (R u85 Z2736 85) 101),Z4016⟩,⟨(R u21 Z1048 21),(R u100 Z2055 100),(R u121 Z2939 121),Z4161⟩⟩,⟨⟨(R u65 Z126 65),Z1335,Z2369,Z3390⟩,⟨(R u79 Z551 79),Z1729,(R (R Z2565 u58 58) u178 178),Z3795⟩,⟨Z933,(R u37 Z1911 37),Z2797,Z4042⟩,⟨(R u21 Z1078 21),Z2122,Z3105,(R u21 Z1078 21)⟩⟩,⟨⟨(R u100 Z183 100),(R u21 Z1461 21),(R Z2406 u15 15),Z3521⟩,⟨(R u78 Z720 78),Z1783,(R (R Z2616 u59 59) u179 179),Z3871⟩,⟨Z990,(R u37 Z1969 37),Z2850,Z4115⟩,⟨(R u21 Z1131 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3168,(R u21 Z1131 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1193 32),(R u37 Z2284 37),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z403,(R u78 Z1545 78),Z2435,Z3649⟩,⟨(R u21 (R u1 Z847 1) 21),(R u100 Z1855 100),(R u120 (R u100 Z2679 100) 120),Z3997⟩,⟨Z1028,(R u120 (R u100 Z2043 100) 120),(R u57 Z2927 57),Z4141⟩⟩,⟨⟨(R u65 Z69 65),(R u57 (R u27 Z1251 27) 57),(R Z2351 u14 14),Z3321⟩,⟨(R u12 Z474 12),(R u32 Z1614 32),Z2488,Z3746⟩,⟨Z908,(R u101 Z1889 101),Z2753,Z4024⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u57 Z2067 57),(R u121 Z2943 121),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z139,Z1339,(R u78 Z2373 78),Z3447⟩,⟨(R (R (R (R u12 (R Z590 u11 11) 12) u28 28) u44 44) u140 140),(R u100 Z1749 100),Z2588,Z3816⟩,⟨(R u27 Z944 27),(R u101 Z1933 101),Z2823,Z4048⟩,⟨(R u21 Z1085 21),(R (R (R Z2138 u44 44) u58 58) u170 170),(R u57 Z3117 57),(R u21 Z1085 21)⟩⟩,⟨⟨(R u78 Z287 78),(R u85 Z1487 85),Z2411,Z3545⟩,⟨(R u79 Z768 79),(R (R Z1788 u33 33) u36 36),Z2640,Z3901⟩,⟨Z996,(R u37 Z1974 37),(R u120 Z2888 120),Z4119⟩,⟨(R u21 Z1142 21),Z2197,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1214,(R u101 Z2304 101),Z3260⟩,⟨(R u1 Z411 1),(R u32 (R u27 Z1554 27) 32),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3665⟩,⟨(R u85 (R u65 Z873 65) 85),(R u100 Z1865 100),(R u120 Z2686 120),Z4002⟩,⟨Z1033,(R u120 Z2047 120),(R u121 Z2931 121),Z4147⟩⟩,⟨⟨Z88,Z1288,Z2358,Z3327⟩,⟨(R u78 Z491 78),(R (R (R u32 Z1630 32) u64 64) u160 160),Z2541,Z3752⟩,⟨Z924,(R u101 Z1898 101),(R Z2777 u56 56),Z4028⟩,⟨(R u85 Z1064 85),(R u57 Z2080 57),(R u121 Z2978 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R u12 Z152 12),(R (R (R (R u27 (R Z1365 u11 11) 27) u28 28) u59 59) u155 155),Z2383,Z3495⟩,⟨(R u79 (R u78 Z645 78) 79),(R u100 Z1753 100),Z2592,Z3821⟩,⟨(R u27 Z956 27),(R u101 Z1938 101),(R Z2830 u56 56),Z4086⟩,⟨(R u85 Z1107 85),Z2164,(R u121 Z3137 121),(R u85 Z1107 85)⟩⟩,⟨⟨(R (R Z326 u5 5) u15 15),(R u32 Z1504 32),(R u79 Z2415 79),Z3602⟩,⟨(R u79 Z775 79),(R u100 Z1799 100),Z2644,Z3909⟩,⟨(R (R Z1010 u28 28) u148 148),(R u101 Z1987 101),(R u120 Z2903 120),Z4125⟩,⟨(R u85 Z1156 85),Z2219,Z3204,(R u85 Z1156 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u85 Z1168 85),(R u100 Z2251 100),Z3209⟩,⟨(R u79 Z346 79),Z1518,(R u79 Z2421 79),Z3635⟩,⟨(R u32 Z797 32),Z1811,Z2651,Z3916⟩,⟨Z1016,(R u101 Z2000 101),(R u120 Z2909 120),Z4132⟩⟩,⟨⟨(R u1 Z44 1),(R u120 Z1227 120),Z2330,Z3293⟩,⟨(R u65 Z443 65),(R u27 Z1566 27),Z2470,Z3690⟩,⟨Z897,(R u100 Z1870 100),(R u37 (R u21 Z2716 21) 37),Z4013⟩,⟨Z1041,Z2052,(R u121 Z2936 121),Z4158⟩⟩,⟨⟨(R u65 Z116 65),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2366,Z3357⟩,⟨(R u78 Z504 78),(R u101 (R u65 Z1703 65) 101),Z2560,Z3773⟩,⟨Z930,(R u37 Z1907 37),(R u120 Z2794 120),Z4039⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2106 121),(R u121 Z3036 121),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u100 Z174 100),(R u21 Z1449 21),Z2394,Z3506⟩,⟨(R u79 Z660 79),Z1763,Z2610,Z3866⟩,⟨(R Z983 u91 91),(R u37 Z1959 37),(R u120 Z2841 120),Z4100⟩,⟨Z1128,Z2169,Z3158,Z1128⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1182,Z2276,Z3231⟩,⟨(R Z379 u136 136),(R u78 Z1536 78),(R u79 Z2427 79),Z3642⟩,⟨(R u78 Z818 78),(R u100 Z1847 100),(R u120 Z2674 120),Z3992⟩,⟨Z1022,Z2026,(R u57 Z2924 57),Z4136⟩⟩,⟨⟨(R u65 Z65 65),(R u57 Z1242 57),Z2341,Z3317⟩,⟨(R u12 Z463 12),(R (R Z1601 u91 91) u96 96),Z2485,Z3696⟩,⟨Z903,(R u37 Z1879 37),(R u101 (R u85 Z2742 85) 101),Z4017⟩,⟨(R u21 Z1050 21),(R u120 (R u100 Z2056 100) 120),(R u121 Z2940 121),Z4167⟩⟩,⟨⟨(R u65 Z128 65),Z1336,(R u78 Z2370 78),Z3412⟩,⟨(R u79 Z556 79),Z1732,(R (R Z2566 u58 58) u178 178),Z3800⟩,⟨Z934,(R u37 Z1913 37),Z2799,Z4043⟩,⟨(R u21 Z1080 21),Z2124,(R u57 Z3106 57),(R u21 Z1080 21)⟩⟩,⟨⟨(R u100 Z186 100),(R u21 Z1462 21),(R Z2407 u15 15),Z3522⟩,⟨(R u78 Z721 78),Z1784,(R Z2617 u179 179),Z3872⟩,⟨Z992,(R u37 Z1970 37),Z2852,Z4116⟩,⟨(R u21 Z1133 21),(R (R (R (R Z2193 u11 11) u44 44) u59 59) u171 171),Z3178,(R u21 Z1133 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1196 32),(R u37 Z2287 37),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z404,(R u78 Z1546 78),Z2437,Z3651⟩,⟨(R u21 (R u1 Z849 1) 21),(R u100 Z1858 100),(R u120 Z2680 120),Z3998⟩,⟨Z1029,(R u100 Z2044 100),(R u57 Z2928 57),Z4142⟩⟩,⟨⟨(R u65 Z70 65),(R u121 Z1268 121),(R Z2353 u14 14),Z3322⟩,⟨(R u12 Z475 12),(R u32 Z1620 32),(R u57 Z2490 57),Z3747⟩,⟨Z920,(R u101 Z1890 101),Z2770,Z4025⟩,⟨(R u85 Z1060 85),(R u57 Z2070 57),(R u121 Z2944 121),(R u85 Z1060 85)⟩⟩,⟨⟨Z141,Z1340,(R u78 Z2374 78),Z3449⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R u100 Z1750 100),Z2589,Z3817⟩,⟨(R u27 Z945 27),(R u101 Z1934 101),Z2824,Z4049⟩,⟨(R u85 Z1103 85),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u57 Z3118 57),(R u85 Z1103 85)⟩⟩,⟨⟨(R u78 Z288 78),Z1496,(R u79 Z2412 79),Z3546⟩,⟨(R u79 Z772 79),(R u100 Z1796 100),Z2641,Z3905⟩,⟨Z1001,(R Z1983 u167 167),(R u120 Z2894 120),Z4122⟩,⟨(R u21 Z1143 21),Z2201,(R (R (R Z3184 u58 58) u64 64) u190 190),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u120 Z1215 120),(R u101 Z2310 101),Z3261⟩,⟨(R u1 Z414 1),(R u32 Z1557 32),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3666⟩,⟨(R u85 (R u65 Z875 65) 85),(R u100 Z1866 100),(R u100 Z2689 100),Z4003⟩,⟨Z1037,(R u100 Z2048 100),(R u121 Z2932 121),Z4148⟩⟩,⟨⟨(R u1 Z91 1),Z1293,(R u78 Z2359 78),Z3328⟩,⟨(R u78 Z492 78),(R (R (R u32 (R Z1631 u28 28) 32) u64 64) u160 160),Z2547,Z3754⟩,⟨Z925,(R u101 Z1901 101),(R u120 Z2790 120),Z4029⟩,⟨(R u85 Z1066 85),(R u121 Z2093 121),(R u121 Z2979 121),(R u85 Z1066 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R (R u27 (R Z1366 u11 11) 27) u28 28) u59 59) u155 155),Z2385,Z3496⟩,⟨(R u79 (R u78 Z647 78) 79),(R u100 Z1754 100),Z2593,Z3823⟩,⟨Z959,(R u101 Z1939 101),(R u120 Z2837 120),Z4088⟩,⟨(R u85 Z1108 85),Z2165,(R u121 Z3138 121),(R u85 Z1108 85)⟩⟩,⟨⟨(R u79 Z331 79),Z1507,Z2416,Z3603⟩,⟨Z777,(R u100 Z1800 100),Z2645,Z3910⟩,⟨(R (R Z1011 u28 28) u148 148),(R u101 Z1995 101),(R u120 Z2905 120),Z4126⟩,⟨(R u85 Z1157 85),Z2220,Z3205,(R u85 Z1157 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
