import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2749055 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 98966247473176) (lf 57349) (lf 57349)) (lf 11745419399) (lf 8412670172895966150788) (lf 7047274537)) (node (node (lf 10268844169) (lf 15302418532) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 6375989319) (lf 1153052362329948336)) (node (lf 99516071190661) (lf 9002857885867424759956) (lf 6308945942) (lf 17249067233)) (node (lf 1318945) (lf 11732696719620923932718) (lf 17114587355) (lf 3277119))) (node (node (node (lf 4630585349) (lf 1597475) (lf 4630585349) (lf 4630585349)) (lf 97318121824393) (lf 8486466157489704943750) (lf 876643)) (node (node (lf 13892722831) (lf 123159664394326) (lf 13892722831) (lf 13892722831)) (lf 35737416622121) (lf 8781650092566125265038) (lf 2056419)) (node (lf 17593863946260) (lf 12953526441) (lf 123709622509721) (lf 3227913)) (node (lf 10805780625) (lf 17114325167) (lf 8302034753247350751392) (lf 3195211))) (node (node (node (lf 2617319431) (lf 126455112319016) (lf 2617319431) (lf 2617319431)) (lf 483375) (lf 647245) (lf 69826438291535)) (node (node (lf 7674638256168252850312) (lf 15772467302) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751766673) (lf 123709085556881) (lf 2056315)) (node (lf 1794203) (lf 12819341499) (lf 14698569883) (lf 3293473)) (node (lf 55528894308389) (lf 141300197728433) (lf 486445941139456068) (lf 3162467))) (node (node (node (lf 22541666164741) (lf 13087801408) (lf 22541666164741) (lf 22541666164741)) (lf 7315234853) (lf 7315529805) (lf 16040960209)) (node (lf 29138736029701) (lf 1532083) (lf 5704810516) (lf 2089087)) (node (lf 990879889287708812) (lf 4094074925) (lf 69825364451415) (lf 3326251)) (node (lf 125906229436549) (lf 1859779) (lf 495453140528414790) (lf 83572547584016)))) (node (node (node (node (lf 286727) (lf 116558433779736) (lf 286727) (lf 286727)) (lf 1384489) (lf 56630687883271) (lf 15638257893)) (node (node (lf 1207006484530044932) (lf 1925187) (lf 1207006484530044932) (lf 1207006484530044932)) (lf 4058562945784431820814) (lf 6375989263) (lf 1007667)) (node (lf 14295408773) (lf 12819308711) (lf 122610110881991) (lf 141304291655872)) (node (lf 53330676293649) (lf 12953575611) (lf 9371954918371161194702) (lf 3178821))) (node (node (node (lf 4630814725) (lf 15301640227) (lf 4630814725) (lf 4630814725)) (lf 97318121808009) (lf 15638077639) (lf 1925347)) (node (node (lf 1187857) (lf 15772336214) (lf 1187857) (lf 1187857)) (lf 26941055115281) (lf 1513262256791076940) (lf 1859763)) (node (lf 101715094446217) (lf 106115288703129) (lf 14564368537) (lf 3244301)) (node (lf 15100813457) (lf 35738356260913) (lf 9445746396616225063072) (lf 3342667))) (node (node (node (lf 4764917767) (lf 105565196386356) (lf 4764917767) (lf 4764917767)) (lf 1433773) (lf 12175328519692063703106) (lf 13503584176538449985582)) (node (lf 1812111379) (lf 12953460905) (lf 1712273) (lf 8523833435)) (node (lf 14698373275) (lf 12819325083) (lf 14832853205) (lf 3260709)) (node (lf 88253503491431971867082756) (lf 9445602264933595545776) (lf 130307497435301) (lf 3178861))) (node (node (node (lf 84122371432583) (lf 125357211287616) (lf 84122371432583) (lf 84122371432583)) (lf 15906250925) (lf 15906513101) (lf 17248936113)) (node (lf 10182836929063844724740) (lf 33538661834773) (lf 121510330785989) (lf 69826438225983)) (node (lf 990895282853150860) (lf 12685107381) (lf 12913288357382577635406) (lf 3162419)) (node (lf 1026919682631049348) (lf 11953868503918561476612) (lf 495453140528185382) (lf 105562780467216)))) (node (node (node (node (lf 1106053) (lf 126454038577176) (lf 1106053) (lf 1106053)) (lf 468396903785332744) (lf 15503843527) (lf 15638257833)) (node (node (lf 13758505101) (lf 17047249022) (lf 13758505101) (lf 13758505101)) (lf 12819226791) (lf 16040730831) (lf 2056437)) (node (lf 47830433718279) (lf 1107989974287270054) (lf 1108007568621101266) (lf 3227907)) (node (lf 1581217) (lf 17114341567) (lf 53332622835744) (lf 3342661))) (node (node (node (lf 13221568645) (lf 98967321215016) (lf 13221568645) (lf 13221568645)) (lf 8560081976655523119240) (lf 15638143185) (lf 7315693613)) (node (node (lf 97316511015053) (lf 15033262176) (lf 97316511015053) (lf 97316511015053)) (lf 106114751783081) (lf 14027448465) (lf 16443547829)) (node (lf 972878685320454292) (lf 1531963) (lf 8255168603) (lf 3277077)) (node (lf 303139) (lf 292768064666468384) (lf 15504023779) (lf 3260753))) (node (node (node (lf 11208351879) (lf 117659824472116) (lf 11208351879) (lf 11208351879)) (lf 1925295) (lf 1695939) (lf 17114718415)) (node (lf 10403094675) (lf 1466419) (lf 14295916691) (lf 17114816699)) (node (lf 12684845197) (lf 9224227824150620029082) (lf 14832804045) (lf 3227943)) (node (lf 95119098552453) (lf 9445602263833815416992) (lf 9003056068993060733092) (lf 3211631))) (node (node (node (lf 10268778631) (lf 139650862661696) (lf 10268778631) (lf 10268778631)) (lf 12684992653) (lf 15906611405) (lf 17248919761)) (node (lf 99516071190675) (lf 32988906012692) (lf 8117540287063797563540) (lf 69826371108926)) (node (lf 14966546575) (lf 12685058221) (lf 123710025162959) (lf 3309875)) (node (lf 56627600613383) (lf 13758931077) (lf 9076870068535266394310) (lf 117657408552976)))) (node (node (node (node (lf 106662426886276) (lf 11274616867) (lf 106662426886276) (lf 106662426886276)) (lf 101716168335525) (lf 15503777927) (lf 1908905)) (node (node (lf 918828891648401540) (lf 126458065109076) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040583343) (lf 13893165199) (lf 2056439)) (node (lf 18143619768341) (lf 135252682358950) (lf 123709622509781) (lf 3326211)) (node (lf 15100813465) (lf 1564859) (lf 141302345490649) (lf 3260743))) (node (node (node (lf 13221798021) (lf 116559507521576) (lf 13221798021) (lf 13221798021)) (lf 385069) (lf 1044949476048404616) (lf 15906480301)) (node (node (lf 6493974569610265067656) (lf 15301697636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11879702673) (lf 15101206733) (lf 2089207)) (node (lf 155035032051730) (lf 8254890043) (lf 16846135515) (lf 3227927)) (node (lf 1351717) (lf 35738289045536) (lf 55531981545509) (lf 3277151))) (node (node (node (lf 13745036271623) (lf 12080472116) (lf 13745036271623) (lf 13745036271623)) (lf 3288703013) (lf 1925339) (lf 140203773452463)) (node (lf 1220629) (lf 11289668610479358230546) (lf 8043744303020015894674) (lf 8188166204)) (node (lf 12684796045) (lf 4094124085) (lf 69825498701915) (lf 3195179)) (node (lf 125905424130181) (lf 811075) (lf 61029942616135) (lf 3342703))) (node (node (node (lf 92919001325701) (lf 14362894422) (lf 92919001325701) (lf 92919001325701)) (lf 1433647) (lf 1695823) (lf 17248690353)) (node (lf 117110136283283) (lf 101716973625493) (lf 9003002018649834291348) (lf 9445881521099733975230)) (node (lf 122058542678170) (lf 69823350956079) (lf 15101321423) (lf 3309885)) (node (lf 127005338443943) (lf 125908377247941) (lf 9076870067985174806694) (lf 15771762704))))) (node (node (node (node (node (lf 155653) (lf 105563317338136) (lf 155653) (lf 155653)) (lf 15503581351) (lf 1630279) (lf 7047258153)) (node (node (lf 11342585993) (lf 15435874371) (lf 11342585993) (lf 11342585993)) (lf 7449468967) (lf 7449731143) (lf 1153052362061512880)) (node (lf 117108257235077) (lf 9002839869819446395028) (lf 5839044630) (lf 17249067201)) (node (lf 35736342700049) (lf 1432213955031851054) (lf 14967038159) (lf 3309887))) (node (node (node (lf 1409392645) (lf 14227767331) (lf 1409392645) (lf 1409392645)) (lf 128104984289447) (lf 14564253893) (lf 1007723)) (node (node (lf 11745222791) (lf 125358687682646) (lf 11745222791) (lf 11745222791)) (lf 26941189333009) (lf 1712209) (lf 2056403)) (node (lf 13745371906056) (lf 12953526425) (lf 14564384921) (lf 3293449)) (node (lf 12953329817) (lf 2089151) (lf 9445746397716005191840) (lf 3244363))) (node (node (node (lf 4764803079) (lf 11275165736) (lf 4764803079) (lf 4764803079)) (lf 876591) (lf 745549) (lf 69826438291503)) (node (node (lf 7674638256168252833928) (lf 139653412798566) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953460909) (lf 14027432081) (lf 1040507)) (node (lf 14698111123) (lf 12685107379) (lf 9224371956933029675162) (lf 3178789)) (node (lf 55528088969221) (lf 141300197695665) (lf 486445941139456036) (lf 3195235))) (node (node (node (lf 22541666230281) (lf 116561118134336) (lf 22541666230281) (lf 22541666230281)) (lf 7315365933) (lf 7315497029) (lf 16040960177)) (node (lf 46730922074117) (lf 1466515) (lf 5704810516) (lf 69827243663455)) (node (lf 990895282853200020) (lf 11658630518499585720364) (lf 69825364418639) (lf 3178801)) (node (lf 810742502202318980) (lf 1613893) (lf 495453140528414758) (lf 9663963152)))) (node (node (node (node (lf 548871) (lf 117657945423896) (lf 548871) (lf 548871)) (lf 26940786663461) (lf 12027664488512300269574) (lf 128108608659625)) (node (node (lf 9731940485) (lf 1597547) (lf 9731940485) (lf 9731940485)) (lf 11879702695) (lf 4058707078566841466894) (lf 811059)) (node (lf 14295670933) (lf 16577454265) (lf 135804250415303) (lf 3162371)) (node (lf 1297071879269580816) (lf 140200686117051) (lf 1843297) (lf 3195205))) (node (node (node (lf 2508919334607006007301) (lf 15435874339) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 128105521225897) (lf 14564253833) (lf 2056427)) (node (node (lf 44533509398541) (lf 139652339056726) (lf 44533509398541) (lf 44533509398541)) (lf 35737416605713) (lf 1513254010252525584) (lf 1728691)) (node (lf 119309428007049) (lf 101716973658265) (lf 15101272217) (lf 3293455)) (node (lf 15101075617) (lf 35738356260897) (lf 1859683) (lf 3178833))) (node (node (node (lf 4765048839) (lf 12080144436) (lf 4765048839) (lf 4765048839)) (lf 1532077) (lf 1695949) (lf 17114718439)) (node (lf 3422724115) (lf 11879653521) (lf 15101206673) (lf 8523833403)) (node (lf 10805797013) (lf 16845889723) (lf 123709890928845) (lf 3309861)) (node (lf 88255274378863047984037892) (lf 9445602264933595545760) (lf 9003074085041039229124) (lf 3309933))) (node (node (node (lf 92918464454791) (lf 126456722931776) (lf 92918464454791) (lf 92918464454791)) (lf 12684992677) (lf 14832738501) (lf 17248919785)) (node (lf 10182981044251920580612) (lf 29140480991253) (lf 121510599237781) (lf 69827176546398)) (node (lf 14966595739) (lf 106115557138605) (lf 123710025195735) (lf 3195187)) (node (lf 1368103) (lf 11953940561512599404548) (lf 495452590436827174) (lf 9664225296)))) (node (node (node (node (lf 1597573) (lf 10201423896) (lf 1597573) (lf 1597573)) (lf 468400752277372936) (lf 13893165191) (lf 1908965)) (node (node (lf 11610988677) (lf 117661971955796) (lf 11610988677) (lf 11610988677)) (lf 11745419407) (lf 14027448463) (lf 2007267)) (node (lf 1252013892092182534) (lf 135252682408114) (lf 1108004270019068102) (lf 3252619)) (node (lf 1843361) (lf 12953575599) (lf 6510329888) (lf 3162439))) (node (node (node (lf 11074117765) (lf 105564391079976) (lf 11074117765) (lf 11074117765)) (lf 8560118005452542083208) (lf 14564335753) (lf 13429720636300764741676)) (node (node (lf 97316511015049) (lf 15772418144) (lf 97316511015049) (lf 97316511015049)) (lf 11879702697) (lf 15101206735) (lf 16443416757)) (node (lf 972878684850651272) (lf 4228358203) (lf 67076518273050) (lf 3293461)) (node (lf 319523) (lf 35738289143856) (lf 1876069) (lf 3293521))) (node (node (node (lf 13356032135) (lf 123157382692916) (lf 13356032135) (lf 13356032135)) (lf 1925307) (lf 1794255) (lf 17114718383)) (node (lf 14161191059) (lf 3959857203) (lf 14698602707) (lf 16846119099)) (node (lf 14832328845) (lf 1548349) (lf 1008927827197329612) (lf 3260711)) (node (lf 125905692598437) (lf 1597507) (lf 9003074083391570215076) (lf 3244399))) (node (node (node (lf 11342520455) (lf 14227767363) (lf 11342520455) (lf 11342520455)) (lf 15906349229) (lf 14832738445) (lf 15906513073)) (node (lf 117108257235091) (lf 29140413874196) (lf 9003002018649834406036) (lf 141304358887615)) (node (lf 14966841487) (lf 864795044787683500) (lf 140202833862871) (lf 3326259)) (node (lf 10846892702916925472774) (lf 15369674949) (lf 9076870068535266394278) (lf 123154966773776)))) (node (node (node (node (lf 1089541) (lf 12080021539) (lf 1089541) (lf 1089541)) (lf 92919941079177) (lf 127008023109831) (lf 1925227)) (node (node (lf 1216014783430647814) (lf 14227955796) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 16040452239) (lf 16040845519) (lf 2023651)) (node (lf 13745439023113) (lf 12953526453) (lf 14564384981) (lf 3350935)) (node (lf 12953329809) (lf 17114325179) (lf 141302345490593) (lf 3293511))) (node (node (node (lf 7231862348606289805445) (lf 117659019165736) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 483373) (lf 1044953874094915720) (lf 130307497500845)) (node (node (lf 7674566190327676371080) (lf 15772450916) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751766697) (lf 1712333) (lf 16577781975)) (node (lf 155037179789339) (lf 4228341811) (lf 14832853147) (lf 3277079)) (node (lf 29140078370853) (lf 35738154827808) (lf 59930430971973) (lf 3293535))) (node (node (node (lf 22541129293831) (lf 15772057652) (lf 22541129293831) (lf 22541129293831)) (lf 4094042157) (lf 1053962173398220994) (lf 140203773255855)) (node (lf 29138736029715) (lf 1482931) (lf 1744981) (lf 999484)) (node (lf 14832607381) (lf 35738221977645) (lf 53332690001999) (lf 3244331)) (node (lf 99517413499013) (lf 1614019) (lf 61029808365639) (lf 3252619))) (node (node (node (lf 10268778629) (lf 15033172035) (lf 10268778629) (lf 10268778629)) (lf 3288719399) (lf 5436465223) (lf 1153052362330144976)) (node (lf 10268876933) (lf 103915996881045) (lf 1761367) (lf 9445881521099197104318)) (node (lf 999903581619568782) (lf 1432179870104240174) (lf 17114603743) (lf 3326269)) (node (lf 11342766215) (lf 117111747289221) (lf 1908841) (lf 139647641436176))))) (node (node (node (node (node (lf 286725) (lf 10201096216) (lf 286725) (lf 286725)) (lf 15503515783) (lf 56630687948871) (lf 1621353597059760168)) (node (node (lf 11342651529) (lf 15436636262) (lf 11342651529) (lf 11342651529)) (lf 4228243471) (lf 5302181903) (lf 1153051262549885104)) (node (lf 117110136316053) (lf 9002857884217955877012) (lf 51682885550102) (lf 141304358772929)) (node (lf 53328528744465) (lf 1432213954964701230) (lf 17114587351) (lf 3326271))) (node (node (node (lf 2483200005) (lf 14362001443) (lf 2483200005) (lf 2483200005)) (lf 128105521160359) (lf 15637995717) (lf 1941739)) (node (node (lf 13892968591) (lf 126458199326806) (lf 13892968591) (lf 13892968591)) (lf 35737416622097) (lf 53331750412305) (lf 2056371)) (node (lf 17593863946248) (lf 12416524441) (lf 15101272277) (lf 3326217)) (node (lf 15100813465) (lf 17114325167) (lf 9445746397716005126304) (lf 3260747))) (node (node (node (lf 4764852231) (lf 15771959336) (lf 4764852231) (lf 4764852231)) (lf 876603) (lf 745551) (lf 13503584176538450182222)) (node (node (lf 1204243) (lf 17046683755) (lf 1204243) (lf 1204243)) (lf 11879686289) (lf 1843409) (lf 1007707)) (node (lf 14698373275) (lf 12685107355) (lf 123709890978005) (lf 3195173)) (node (lf 55528894341157) (lf 141300197695649) (lf 468429893160960036) (lf 3309923))) (node (node (node (lf 9739988966106397196292) (lf 117660629778496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 11879686309) (lf 14027432133) (lf 17248936169)) (node (lf 46732801155093) (lf 12550824083) (lf 121510599237843) (lf 69827243663423)) (node (lf 990895282853200012) (lf 106115557187765) (lf 12913153249393756520526) (lf 3309873)) (node (lf 1026915284316102788) (lf 55531042086981) (lf 4058752127208773959718) (lf 92368640737296)))) (node (node (node (node (lf 548883) (lf 123155503644696) (lf 548883) (lf 548883)) (lf 216195324652584968) (lf 12027736546106338197510) (lf 1908967)) (node (node (lf 112709673787525) (lf 1925315) (lf 112709673787525) (lf 112709673787525)) (lf 12819243183) (lf 14027448519) (lf 8188084274)) (node (lf 117110136283269) (lf 16577454247) (lf 9076798002144061571270) (lf 3187075)) (node (lf 1319065) (lf 12953575599) (lf 53332689952801) (lf 3227973))) (node (node (node (lf 10000343173) (lf 1925155) (lf 10000343173) (lf 10000343173)) (lf 6789194545579406164104) (lf 14564335813) (lf 1941613)) (node (node (lf 1771031555610981269512) (lf 125359358771296) (lf 1771031555610981269512) (lf 1771031555610981269512)) (lf 35737416572945) (lf 15101206735) (lf 9224480056518695862450)) (node (lf 828750302635262088) (lf 106115288604825) (lf 1008925627905638552) (lf 3178773)) (node (lf 106113677861009) (lf 35738356162593) (lf 6913040483) (lf 3211601))) (node (node (node (lf 11208302727) (lf 13087703092) (lf 11208302727) (lf 11208302727)) (lf 1925293) (lf 1679555) (lf 16040911055)) (node (lf 3422740499) (lf 12953460881) (lf 14430150867) (lf 8255135803)) (node (lf 10403094669) (lf 12550824091) (lf 15101305045) (lf 3326245)) (node (lf 88255274414894044026257412) (lf 9445602264933595480224) (lf 9003074085041039229092) (lf 3342701))) (node (node (node (lf 9731907719) (lf 12885778496) (lf 9731907719) (lf 9731907719)) (lf 11611185293) (lf 15906480325) (lf 15906709713)) (node (lf 10182981059645083369476) (lf 33538661720085) (lf 121510330671253) (lf 69827176546366)) (node (lf 14966841505) (lf 12953559221) (lf 140202833862875) (lf 3227955)) (node (lf 25841275035655) (lf 14295867589) (lf 131407277777063) (lf 13087408144)))) (node (node (node (node (lf 1597575) (lf 15771828248) (lf 1597575) (lf 1597575)) (lf 468400752277356552) (lf 15503909063) (lf 15638241449)) (node (node (lf 13758472325) (lf 123159530176596) (lf 13758472325) (lf 13758472325)) (lf 16040452263) (lf 14966972615) (lf 2007251)) (node (lf 1252047976952643590) (lf 135252279705766) (lf 1108007568621101254) (lf 3260675)) (node (lf 10805780625) (lf 140200686117039) (lf 53332622835744) (lf 3211591))) (node (node (node (lf 11074183301) (lf 11274838056) (lf 11074183301) (lf 11074183301)) (lf 8560118009301034123400) (lf 1044953874766020804) (lf 15906676941)) (node (node (lf 97316510998665) (lf 139653010145376) (lf 97316510998665) (lf 97316510998665)) (lf 106114751783057) (lf 123709085573265) (lf 17114783975)) (node (lf 972878685320454280) (lf 4094124083) (lf 14967087323) (lf 3326229)) (node (lf 417827) (lf 35738289143840) (lf 59930162520133) (lf 3342673))) (node (node (node (lf 891803995215036551) (lf 125356405981236) (lf 891803995215036551) (lf 891803995215036551)) (lf 128655344124076) (lf 1925327) (lf 16040714415)) (node (lf 14161240211) (lf 3557187603) (lf 14430134419) (lf 8255283261)) (node (lf 14832607387) (lf 35738222026805) (lf 1826911) (lf 3309863)) (node (lf 99517145063557) (lf 565315) (lf 9003074085041038983332) (lf 3285391))) (node (node (node (lf 84122371432581) (lf 14228676692) (lf 84122371432581) (lf 84122371432581)) (lf 15906218125) (lf 15906480269) (lf 17248886961)) (node (lf 12147925139) (lf 32988905898004) (lf 9002984002601856041108) (lf 9445881521099734106334)) (node (lf 104464343318670) (lf 1564735) (lf 15101321431) (lf 3178813)) (node (lf 10847144907794593103878) (lf 14295801989) (lf 9076843046387410583718) (lf 125353990062096)))) (node (node (node (node (lf 1409359877) (lf 12885426211) (lf 1409359877) (lf 1409359877)) (lf 128104447402149) (lf 118211393151111) (lf 893035)) (node (node (lf 9731956871) (lf 15772319828) (lf 9731956871) (lf 9731956871)) (lf 8781505959783715618958) (lf 14966972559) (lf 2023635)) (node (lf 18143619768329) (lf 12416622761) (lf 119311441764505) (lf 3178761)) (node (lf 15100813457) (lf 17114325179) (lf 141302345474265) (lf 3342663))) (node (node (node (lf 1105927) (lf 123156577386536) (lf 1105927) (lf 1105927)) (lf 876589) (lf 1044953874766020744) (lf 1067481769849749676)) (node (node (lf 7674638247921714299016) (lf 139653278580836) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318390276241) (lf 14027432081) (lf 2023655)) (node (lf 1269907) (lf 8254906427) (lf 14967070931) (lf 3195163)) (node (lf 55528357437477) (lf 106115691421857) (lf 57731139018789) (lf 3318163))) (node (node (node (lf 22541666164743) (lf 139650057355316) (lf 22541666164743) (lf 22541666164743)) (lf 7315267629) (lf 1679437) (lf 9372022478413690945710)) (node (lf 46730922074131) (lf 12550840499) (lf 696388) (lf 8188166204)) (node (lf 14832607373) (lf 4362575925) (lf 69825498701911) (lf 3260715)) (node (lf 125906229502117) (lf 1630403) (lf 56631493189671) (lf 3187075))) (node (node (node (lf 11342520453) (lf 15033983072) (lf 11342520453) (lf 11342520453)) (lf 4228259887) (lf 6376005711) (lf 1153052362330144944)) (node (lf 12147957909) (lf 6936804533563976614036) (lf 52232641372183) (lf 9445881518900173848766)) (node (lf 122058542678158) (lf 11732696719620923932718) (lf 140202699612375) (lf 3211583)) (node (lf 15503532199) (lf 125907840311429) (lf 7047274597) (lf 10200834072))))) (node (node (node (node (node (lf 155655) (lf 13087473688) (lf 155655) (lf 155655)) (lf 1035923583082487942) (lf 56630151012359) (lf 15638257893)) (node (node (lf 6198790635083801870468) (lf 876611) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 7449600047) (lf 7449862223) (lf 1007715)) (node (lf 12147925125) (lf 9002857885867424645268) (lf 119311441748167) (lf 17248821441)) (node (lf 53330676293657) (lf 12953575611) (lf 17114587343) (lf 3350935))) (node (node (node (lf 4630683653) (lf 15033172003) (lf 4630683653) (lf 4630683653)) (lf 101716705222821) (lf 13356277897) (lf 1958123)) (node (node (lf 927837190414786694) (lf 14362173526) (lf 927837190414786694) (lf 927837190414786694)) (lf 35737416605737) (lf 53331750395921) (lf 1859795)) (node (lf 17593863929864) (lf 106115288703145) (lf 123709622493337) (lf 3178765)) (node (lf 12953329809) (lf 1581121) (lf 9445746397715736690848) (lf 3293515))) (node (node (node (lf 2617434119) (lf 139649252048936) (lf 2617434119) (lf 2617434119)) (lf 10994736881380318609442) (lf 745539) (lf 13503516619794991923246)) (node (node (lf 1543675923) (lf 17047576702) (lf 1543675923) (lf 1543675923)) (lf 106114751733905) (lf 15101206673) (lf 1007675)) (node (lf 12550627475) (lf 16845873339) (lf 15101305051) (lf 3227941)) (node (lf 55528894275589) (lf 7121298999747529801888) (lf 130307497681061) (lf 3211625))) (node (node (node (lf 9740061023700435124228) (lf 123158187999296) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 12685025453) (lf 14832771277) (lf 16040927409)) (node (lf 46732801122309) (lf 1482805) (lf 119311307530389) (lf 69827243532351)) (node (lf 990895282450497676) (lf 12953559227) (lf 12913288357932669026382) (lf 3326257)) (node (lf 1026919682362613892) (lf 55531042021381) (lf 468430992672604198) (lf 98965710602256)))) (node (node (node (node (lf 9518817198302440767492) (lf 125354526933016) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 468400752277372964) (lf 14430101703) (lf 15638257833)) (node (node (lf 11611021453) (lf 17046683715) (lf 11611021453) (lf 11611021453)) (lf 16040468655) (lf 14966989007) (lf 2023669)) (node (lf 47830433718291) (lf 104465954128038) (lf 999917878962176198) (lf 3195139)) (node (lf 1319057) (lf 1581247) (lf 6510329936) (lf 3293509))) (node (node (node (lf 11074084997) (lf 17046683683) (lf 11074084997) (lf 11074084997)) (lf 8560118009301034123428) (lf 14027366537) (lf 7315693645)) (node (node (lf 2951623176328392572936) (lf 126458870415456) (lf 2951623176328392572936) (lf 2951623176328392572936)) (lf 11215908654132681342992) (lf 1712335) (lf 16443547861)) (node (lf 972865490711117960) (lf 864792845361676440) (lf 1794139) (lf 3227925)) (node (lf 123708011454617) (lf 35738221944865) (lf 106993846205060452603936802) (lf 3244369))) (node (node (node (lf 13355786375) (lf 116560312827956) (lf 13355786375) (lf 13355786375)) (lf 1532079) (lf 1925325) (lf 16040911023)) (node (lf 225194276496244755) (lf 7084346957107568115856) (lf 14698586323) (lf 17114816731)) (node (lf 14832328853) (lf 16845856923) (lf 15101305037) (lf 3211559)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 8707908163813707907236) (lf 3162479))) (node (node (node (lf 92919001325703) (lf 15772155968) (lf 92919001325703) (lf 92919001325703)) (lf 15906218149) (lf 13758931085) (lf 15906709681)) (node (lf 10268876947) (lf 32988906012708) (lf 9003002018649834406084) (lf 69827176415294)) (node (lf 12819062927) (lf 12953559213) (lf 15101321435) (lf 3277107)) (node (lf 56628003282983) (lf 15369609413) (lf 131407143297191) (lf 116557896908816)))) (node (node (node (node (lf 1597587) (lf 139648178307096) (lf 1597587) (lf 1597587)) (lf 97318121824421) (lf 14430036103) (lf 15638241449)) (node (node (lf 13758734477) (lf 125358553464916) (lf 13758734477) (lf 13758734477)) (lf 12819226767) (lf 16040714439) (lf 2007219)) (node (lf 1253401) (lf 135252682408102) (lf 1108007568553951430) (lf 3293443)) (node (lf 12953329817) (lf 17114341567) (lf 6510215200) (lf 3227975))) (node (node (node (lf 13221666949) (lf 13087604776) (lf 13221666949) (lf 13221666949)) (lf 8560118009301034107016) (lf 972891882010476680) (lf 15906676909)) (node (node (lf 114908697043081) (lf 126459138850916) (lf 114908697043081) (lf 114908697043081)) (lf 12953460911) (lf 14027448465) (lf 17114783959)) (node (lf 7969822190145161560200) (lf 4094124059) (lf 14832853203) (lf 3211543)) (node (lf 811043) (lf 292768064666468384) (lf 59930162520101) (lf 3211615))) (node (node (node (lf 1122313) (lf 126455917625396) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 1794243) (lf 140203773452495)) (node (lf 945853788618653843) (lf 3959840787) (lf 14698569875) (lf 999532)) (node (lf 14832377997) (lf 4362575931) (lf 53332690034775) (lf 3162411)) (node (lf 125906229469349) (lf 581699) (lf 1892455) (lf 3309935))) (node (node (node (lf 9731907717) (lf 14362001475) (lf 9731907717) (lf 9731907717)) (lf 8707709976289488437388) (lf 8707854109071898083468) (lf 15638077617)) (node (lf 14295408787) (lf 103916265447589) (lf 9003002017000365523092) (lf 9445881521099734106302)) (node (lf 122056529363086) (lf 69823350956091) (lf 140202833862863) (lf 3277117)) (node (lf 11745435815) (lf 15369543813) (lf 9076870068535266164902) (lf 126453501706256)))) (node (node (node (node (lf 2483101701) (lf 548899) (lf 2483101701) (lf 2483101701)) (lf 101716705222823) (lf 127008023044231) (lf 909419)) (node (node (lf 11745239183) (lf 139652204838996) (lf 11745239183) (lf 11745239183)) (lf 1450033) (lf 16040714383) (lf 2023603)) (node (lf 18143619751945) (lf 12416622745) (lf 15101272279) (lf 3211529)) (node (lf 15101075617) (lf 1564847) (lf 9445746397716005191888) (lf 3162443))) (node (node (node (lf 1543577607) (lf 125355600674856) (lf 1543577607) (lf 1543577607)) (lf 385059) (lf 1044953874766004360) (lf 1957999)) (node (node (lf 7674638256168252850316) (lf 15435915366) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 11879686313) (lf 15101206733) (lf 2023639)) (node (lf 1532059) (lf 3959840795) (lf 14967070875) (lf 3293467)) (node (lf 29139809902597) (lf 106115557171377) (lf 59930162274341) (lf 3342687))) (node (node (node (lf 13745036271621) (lf 12885450816) (lf 13745036271621) (lf 13745036271621)) (lf 4094009381) (lf 5436448837) (lf 17248936173)) (node (lf 46732801122323) (lf 12148170899) (lf 696340) (lf 884796)) (node (lf 846764701211852940) (lf 4362575917) (lf 69825498701903) (lf 3309867)) (node (lf 125905692565637) (lf 1728707) (lf 61029808136231) (lf 3219847))) (node (node (node (lf 92919001391241) (lf 15301640259) (lf 92919001391241) (lf 92919001391241)) (lf 7449485359) (lf 7449747535) (lf 1071986469257216176)) (node (lf 14295441557) (lf 9002857885867424759972) (lf 6308945990) (lf 9408965512754617893054)) (node (lf 122058542629006) (lf 1432213955031851066) (lf 14967070935) (lf 3244351)) (node (lf 127004935774343) (lf 125908377182341) (lf 57731273498665) (lf 92369177608216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2326202855b09fd 0xc3e187869f062d 0xbf617e8697060d 0xc1e08381db06e2) (w 0xbf218bc2db0625 0x1bba465c10703aa 0x9b40af48cd8d86 0xe5412a48cf84d6)) (q (w 0x1acc200438b8716 0xca418048d18d62 0x1a4c2ea48d386da 0xa6c05345cf8b9e) (w 0x1a7c35485f28537 0x15e42b7845a8bab 0x13e434a84f091ab 0x13e635184f289e3))) (q (q (w 0x1b6a46bc6b70a21 0x3d40af48d98d86 0x1a7428a48db827a 0x1456207850f8a1e) (w 0xfd427a48dd8ae2 0x1f543a948df821a 0x23860cc81348ea7 0x238e19583291065)) (q (w 0xe261c4839304a9 0x17821c9c1970269 0x14a442748e58b5a 0x23a608284f291cf) (w 0x4ba475c7df0f41 0xe9412a48ed8332 0x14ac294889491df 0x14ac29188a091e3)))) (q (q (q (w 0x23d620b805491e7 0x7f447bc3a3061d 0x1ae41d1831291f3 0x20cc30b886891f7) (w 0x23fe294886291fb 0x240619183251065 0x24043ff83211005 0x240e47d88709203)) (q (w 0x1baa482c4150a25 0x15d428849078d86 0x242e1f684ee9213 0x22d2486c52b10cd) (w 0x1b0c376490f8a56 0x23a635988e89223 0x73c0eb88bb04a9 0x245620b850e9227))) (q (q (w 0x1cf248bc5fd1159 0x1cdc089473d8fbe 0x24660c681748e6f 0xc0248dc1cf04a9) (w 0x3f4096491d8d3e 0x24860c6812c923f 0x13c2491c2bb04a9 0xb241e8492587da)) (q (w 0x24a60d1812c924f 0x16a2495c18d02ed 0x9bc12a492d898a 0x21241968830925f) (w 0x1ef43d348e391c6 0x24c612384490ebe 0x24ce313865304a9 0xc0249ac1fb0629))))) (q (q (q (q (w 0x13fa49bc0f905be 0x105c00c4939890a 0x24f60e782fc9277 0x24fe0cb8397079d) (w 0x1d86123871b0ec1 0xc3a4a0c6b90625 0x25161c7894383f6 0xc4a4a3c39702f9)) (q (w 0x1a2c2e2494985c6 0x25362c288d69297 0x1ce24a7c18d025d 0x3fc42747398fb6) (w 0xb6c180495181fa 0xc9441849538d66 0x119421e4955863e 0x99412a49578876))) (q (q (w 0x256e20b851292b3 0xb8c4aec13d01ad 0x624b0c0f712bf 0x1af42fb496385c6) (w 0xc3a4b3c1fd12cb 0xe6c12a496983ee 0x25ae1c783128737 0x25b642981af1091)) (q (w 0x171249dc3dd1275 0x15d4287496f8b5a 0x25ce36486ee92e3 0x25d634e86ab0629) (w 0x91a4bbc0d102e9 0x15ec2d3475f8ebe 0x125c32e49798332 0x10644b1831492f7)))) (q (q (q (w 0x116a4b1c1fd0d7a 0x16a424a853508d6 0x50c2a1497d8b4e 0xb241e7497f89ae) (w 0x67c2bd89469303 0x68c07e8136928f 0x261635f83149307 0x261e30c82c90469)) (q (w 0x4ba4c4c5511249 0x15c21f498b8102 0x20409a498d8946 0x264607d8136931f) (w 0x12544c9c53f0b11 0x17424cac17d02ea 0x23ac3e8499787e6 0x83a4ccc6470892))) (q (q (w 0x1f6c388499b8372 0x267e007875b133b 0x1124007899d0f45 0x268631686d8933b) (w 0xc0a4d1c6a50dfd 0x1f6c3d1491b9236 0x269e34385c2934b 0x13fa4d4c3530db1)) (q (w 0x6242cb49ab8aba 0x26be1a98300935b 0x35a38cc71b0e31 0x9ac12a471b85be) (w 0xc5c18183010732 0xb8435649b185b6 0x26d603b843e9367 0x9524dbc1c1041d)))))) (q (q (q (q (q (w 0x32409c49b985c2 0x26ee36186d68193 0xf2a4dec1b905e5 0x18e422d49bf870e) (w 0xf74341867d091a 0x1a0c134867a9383 0x270e33d863d04d3 0xeea4e2c6d104a9)) (q (w 0x63c3f549c786ba 0xf3c1b783889393 0x27360c889cb87a2 0x1b5a4e7c4a30b2d) (w 0x1c4400749d18c5a 0x11a431e47118e26 0x5e2389c67d0d06 0xd4c36d49d3827e))) (q (q (w 0x275e031812493ab 0x1f624ecc35d0db5 0x18b433f49db8ec2 0x277e23186d693bb) (w 0x278610189b90625 0xbfa4f1c0d909c5 0xb6c42d49e585b6 0x7e60fc825493cf)) (q (w 0x27924cfc99f048d 0x1a2417849e983ba 0x27641ae80e513d7 0x27be419883113db) (w 0x27c64ec835d13d5 0x17023adc75b048d 0x1e8c22449f38d0e 0xd961b282548f47)))) (q (q (q (w 0x27d61b8836904a9 0xd1c48d49f790de 0x150a1a3c62b0d4a 0x1b3c2c0891b8282) (w 0x27ee135830093f3 0x9da4fec0e505e5 0xf8c27049ff811e 0x280e34486ee9403)) (q (w 0x1c2e386870b001d 0xf1a386c13d02f1 0xe4437b4a05871e 0x271631589c4940f) (w 0x28260d881b513f9 0x164a505c5810dfd 0xf8c26e4a0d8aaa 0x28460a0845a941f))) (q (q (w 0x276a509c2e106a1 0x1bbc143864706ee 0x1f743a149db8dd6 0x285e1b68300942b) (w 0x1bfa50cc19102d1 0x3840934a1b8746 0x287e09e8162943b 0x1b6a510c08f017d)) (q (w 0xa7c4ee4a238d12 0x289616280be93bb 0x211a513c3ff09e1 0x1ab2514c83b0aba) (w 0x2582515c4d105c6 0xe7437f496189a2 0x28be0fe8832945b 0x58a518c07f0181))))) (q (q (q (q (w 0x6340984a338282 0x28de0688176946b 0x1ab251cc4cd0a21 0x1eda1a6c34f069a) (w 0xd3e2b4844911d6 0x28b21a2c34506e5 0xa4c05348eb8da2 0x28ee15683ba945b)) (q (w 0x28f61d189a311f5 0xc041b2c36b06c9 0x28c61658a30947f 0x5f40bc84991421) (w 0x1682508c3dd11aa 0x51c0bf4a418aea 0x1a2c2e14a438732 0x11a433e4a4585e6))) (q (q (w 0x27c0604a478d06 0x292e04781689493 0x1d5a526c65904a9 0x285612381cd142a) (w 0x293e269856b0a19 0x1afc528c4d50a25 0x1a042f6868494a7 0xd9c1b782548bdb)) (q (w 0x29562bd86f886cf 0x1e2a52bc5ad0bc5 0x29663d6878b8fbe 0x24c252dc0530629) (w 0x17ca52ec6410c86 0xa441034a5f8b62 0x1aac4ba831314c3 0xc4c52d8a6094c7)))) (q (q (q (w 0x26fa530c513062a 0xb0c15b825506ce 0x12e42d449bf9396 0x213442d88d49397) (w 0xf44161838891ab 0x15d42d34a658796 0x12cc2b885a694cf 0x264603d899094d3)) (q (w 0x17e631f84030bf1 0xf3a535c0fd05f9 0x27c14e4a6d8516 0x29be1018310853b) (w 0xd42538c63f0bc1 0xe441884a73827e 0x146451c4a758d72 0x29e631f85f094ef))) (q (q (w 0x17d24acc28d12b1 0x28c0be4a7b809e 0x29f608284f48147 0x29fe34986a90605) (w 0x2a0635984cd14f9 0xe2c1e7828f0ded 0x1c6638c800e9507 0x17d2542c5730a1d)) (q (w 0x2a1e2d886070d76 0xc42544c2b706c9 0xc52536c38d14da 0x81418a4a8b809a) (w 0xf3c1c68364951b 0x27c0be4a8f87a2 0x2a4e04e80c09523 0x17b21cdc3a10735))))))) (q (q (q (q (q (q (w 0x78418145ed898a 0x18fc37b4a958d62 0x2a6614a8310952f 0xb6c18b82910629) (w 0x2a7631686809537 0x10f254fc6bd062d 0x27ec1814aa18832 0x2a8e2b988d693f7)) (q (w 0x5f2552c375061d 0x2a9e1cf830f0526 0xc5a554c28b061d 0xcc0b44aab8736) (w 0x2abe2d685e6955b 0x2aaa4d8ca9b1361 0x1c1c5324aab8d72 0xe4435c83169563))) (q (q (w 0x2ad605084a09567 0x10f255bc9c50ded 0x2e255cc4c50c1a 0xf3a55dc04d00a2) (w 0x172a55ec19f0712 0x29e255fc63507de 0x1a9437b4a798806 0x2b0e2d885f09583)) (q (w 0x2aa61c68aa9079d 0x2ae2562c38f061d 0x194c4e24ab98832 0x1e32563c6fd0df2) (w 0x26961f58449134a 0x2b1a564c2db11f5 0x1ad432588eb11de 0x2a3c5448a6491df)))) (q (q (q (w 0xdac16183d094cb 0x2a3e35085d29513 0x1bee37d86990df9 0x1bf6019826d03c9) (w 0x28b214dc49f0535 0x189c32e4a2d80a2 0x10861ee84208cbb 0x100226cc3df09b1)) (q (w 0xf6c468440187b6 0x237628f88dc91a3 0x25ea31ec6250c79 0xc6c559497b8c4e) (w 0x2b2e18f8ac89567 0x234a540c51d1501 0x187431948d381fa 0x7ce0d981f28c67))) (q (q (w 0xb620fac1b303e9 0xf541f542d9836a 0x102e1eb840a87d7 0x722206c3d70819) (w 0x187c32441c98362 0xfa61ea83e88c93 0x191a322c61f0c89 0x18842d746478c3e)) (q (w 0x72e0d881ca8b5f 0x260a0e6c1b10399 0x1abc4cb49838652 0x29f63598a7c932f) (w 0x27824bec3db12f9 0x9344e049e18d7a 0xd1e34883469383 0x298a508c1931421))))) (q (q (q (q (w 0xf744b14a638d3a 0x24e62b1893892c7 0x3a52ec61f14b9 0x1c3c00747178e2e) (w 0x3e38a800e8e1f 0x91a38ac757048d 0x1d7412347578eb2 0x1d663b682d8848f)) (q (w 0xb623aec76f05b1 0x1dc416c476b8ed6 0x1da63b482d88edb 0x112216cc77305b1) (w 0x1e84224476f8f3e 0x1dce3d284488ee3 0x11223cfc7a70891 0x1f0c2d744498f52))) (q (q (w 0x1e963e285ae8f43 0x1e4a2d7c7c10b5d 0x1f743e747938fba 0x1c563ee87148f4f) (w 0x1dba3b4c7dd0ed1 0x1f742d7476f8fba 0x1d163ef87448b5f 0x1d5a387c7df0e1d)) (q (w 0x1f7c3b547578fbe 0x1dc63ef87708ed7 0x1c823d0c7df0f41 0x1f6c39747218fb6) (w 0x1d1e3ed87468e5f 0x1e323a8c7db0ea1 0x1f6c3cb478d8fb6 0x1d663ed87588f2f)))) (q (q (q (w 0x1e623a4c7d50e91 0x1f543d847998faa 0x3e3ea800e8f53 0x1dca123c7d5048d) (w 0x1ef439147738faa 0x1cae3de872a8e47 0x1cfa399c7bd0e65 0x1ef43a0473f8f7a)) (q (w 0x1e3e3de878e8e83 0x1eca3cdc7bd0f35 0x1ef43dd47b18f7a 0x1c5e3de87168f67) (w 0x1e123cfc7bd0f3d 0x1e1c3a647858f0e 0x1c963c387248e9b 0x1dea39ac7870e69))) (q (q (w 0x1e1c3b3477b8f0e 0xb663c382d88ecf 0x623c3c88d0031 0xf7c00c445188a2) (w 0xf6e1ed801887bf 0x623ddc8210031 0xf4c00c47bd9116 0xf761ee801887a7)) (q (w 0x621f0c3e10031 0x115c00c444d889a 0x1f0641b801888af 0x623e1c8810031) (w 0x218400c47c590ea 0x1f5644880188f9f 0x623edc8790031 0x201c00c47dd910a)))))) (q (q (q (q (q (w 0x201e43e80188fbf 0x62410c84d0031 0x5c22d40198fda 0x4e009845a802f) (w 0x251200ac01508b5 0x6dc3d2445b8642 0x16be0db85ae8f4b 0xc3a3d0c1b70f41)) (q (w 0x1afc53047ed93c2 0x21360e08a44906f 0x21860e0894b05dd 0x267a43ac0711571) (w 0x6fc43cc2d505a6 0x10fa43ec2f505e2 0x2206262861307e6 0xc0c4fd802f03c9))) (q (q (w 0x13141fb843e910b 0x1af42fa488b8c26 0x19ea448c1fd111b 0x25024a2c635097e) (w 0x40c3e0494b8736 0x186421e49e181e6 0x7541814a45898a 0x15dc259859e94c3)) (q (w 0x192c30785d4959b 0x2b460fe85f2959f 0x18542d88ad38c96 0x18c10a4ad58d72) (w 0x2b660e082ee95af 0x2aee35f8abb0629 0xfa256dc03505fd 0x1bf40b44add8f12)))) (q (q (q (w 0x170c34386d695bf 0x27ae4f586da95c3 0x2b8e0f781f1133d 0x6e4572c1eb041d) (w 0xb0415a825495cf 0x85402b80c2856b 0xb0610481b90dfa 0x2ba635184150a2d)) (q (w 0x14ca4b9c55912e5 0x3d43e24aeb8d92 0x3c39d811495db 0x2bc616e8a7295df) (w 0x2bce0d981b1041d 0xb7c57ac4d501ad 0x2be607a813d15ef 0x48257dc08b0f86))) (q (q (w 0xc6c4b54afd81ba 0x1a324b5c6bf05b6 0x6045024aff8b6a 0x2c0e2ac85929603) (w 0xdfe1bf82410705 0x1fea1c1c5b90d19 0xc6c4f24b05834e 0x2c262c286fe960f)) (q (w 0xb6c06c81b90609 0x42c28d84f29617 0x2c3e34f8510961b 0xc14160826503c9) (w 0xfd42c98555161e 0x146c266820909ea 0x2c460c787e8961f 0x2c4e07c810d07a5))))) (q (q (q (q (w 0x4c00a80170f9d 0x4c00a87d4962b 0x1dc0614b17918e 0x1b45494b198116) (w 0x1b404e88f49527 0x2c6e1cb83cc91eb 0x2e258ec31b078d 0xc4a05cc09d011e)) (q (w 0x25ac4344b1f8636 0x2c0618d8b009643 0xaa591c38f1639 0x70c03080e307ce) (w 0x6dc2e188288057 0x6445884b258362 0xc6c0dc89e4964f 0xf541ec887f0b8a))) (q (q (w 0x133428d85109653 0x187431186d89657 0x2cbe1c783ce965b 0x1c54598c77506c5) (w 0x11c413b43398672 0x4c083816903b6 0x4fc3e18afb04aa 0x274050809f0282)) (q (w 0x2be445d817d02f2 0xe04123878095f7 0x188c19c43818666 0x2c3219cc6df0dae) (w 0x1b5a599c4cd0d66 0x1b141a74b358c46 0x1bb259bc8d90db6 0x1e7c1a7875f0666)))) (q (q (q (w 0x2cee03083e89673 0x1b6a59ec5830a1d 0x1acc46f4b3f8d8e 0x9f413f86ec91bf) (w 0x2d0e1ea84dc9683 0x2d1613e827f0de1 0x2d1e376863f0d01 0xc125a4c1911645)) (q (w 0x11c1084b4b85b6 0x2c6a5a6c05d024a 0x2d463818b4f8322 0x2c6a5a9c1b90421) (w 0x1c543b14b1b8e06 0x1dbc3d54763855e 0x1c643c84b558956 0x2d5e1ea802707d2))) (q (q (w 0x2d6616d831b0601 0x2d6e385872d01d9 0xa725aec0d916b1 0x1afc595429d873e) (w 0x2d8635b8b2a96bf 0x1d6a5b1c6210b85 0x2d9e19d8b658eb2 0x2b1a5b4c55516bd)) (q (w 0xc6c1c883c906d6 0x1d9c2244b6b8e06 0x96c30e862f055e 0x15642af86d71682) (w 0x2c723b3c6c311b2 0x1f3a58ec38f06da 0x5f42648b19013a 0x1fa443883a315f2)))))))) (q (q (q (q (q (q (q (w 0x6140c38181163a 0x2dbe19a868c96db 0x207c44383d90ec6 0x23643b38b4104b6) (w 0x187459a47678d86 0x6143b38b6c966b 0x2dc62aa829f030e 0x165c23e8b3516a9)) (q (w 0x1b0c36b862f0ab2 0x16dc2f3864696e7 0x2d3402380491672 0x49406e81150012) (w 0x2d045b98063024e 0x1dcc39d88d904b6 0x15645a1879f0fae 0x11f436186d70c5e))) (q (q (w 0x1a322dbcb350b2e 0x341ec875b0eb2 0x1d9c5b98357103e 0x96c3618b41166a) (w 0x4076476791b2 0x1dcc396873b022a 0x2ca23ebc0c70ede 0x1f5c439885f0d66)) (q (w 0x18c1568127024a 0x11f459a82e70ece 0x23641a985590b2e 0x16dc36186d70c5e) (w 0x1d9e2d6868c8b6f 0x1f5e0d981b10421 0x1ec436b862f0955 0xabc3b187650d8e)))) (q (q (q (w 0x2ce623e8b29966a 0x18c45b9c25b0dbd 0x1ddc3d484aa96eb 0x2cd43d4cb3706c6) (w 0x2dde5a1859708fa 0x2dda5bcc3e509b9 0x165c5ba8b390482 0x1ec42554b3996f2)) (q (w 0x8fc157876516ef 0x165c23e8b751672 0x2ddc3af4b3996f2 0x2cd459b835716ef) (w 0x2cfa5bdcb4308fa 0x2dec2cb4b7d86ae 0x192c306867e96f7 0x102c32485e51056))) (q (q (w 0x12ac3d587930f4e 0x6dc4178b250c5a 0xa845bd81b30012 0x128c5ba829f1672) (w 0x17965bc859708fa 0x13742df8b4d15dd 0x1f5c01580dd0672 0x2ac1518127024a)) (q (w 0x2d0c2f28063055a 0x2ca2015c59716ea 0x2ae2cb847d16ea 0x11f459a82e70f51) (w 0x1ea60cd8b1a8bcb 0x217c3f5888f06ca 0x17962cb85e51112 0x18bc22f89f30dad))))) (q (q (q (q (w 0x9e412085e48f57 0x1eac5ba829f0156 0x1d92055cb710b2e 0x171415783e90f1e) (w 0x140d881b7047e 0x165c3d58b750156 0x2cd45bb40ab96e2 0x2df42cb87ab08fa)) (q (w 0xfa452c84aa855f 0x140d881b70b8a 0x2dd405582a1055e 0x2dc42cb87ab08fa) (w 0x17965a8889e8157 0x230c3b2c6bb1655 0x21c22f2c5e516c2 0x27ce156886316c2))) (q (q (w 0xd4c19a87670bc9 0x17962aa86c70db6 0x15a42238363166d 0x1d7c38a87b30eea) (w 0x27cc59a82e70bca 0x18c15682a30fae 0x16dc01587ab0156 0x15545b8859708fa)) (q (w 0x2ae5ba829f05ce 0xccc3b1896b1039 0x15a646c88cd168a 0x2c742f2c58510e1) (w 0x15a40c3818116da 0x2ac2c98187030a 0x2ae14f8b3516ea 0x295a2b4c0490bcd)))) (q (q (q (w 0x49a4f9c27f04f6 0x170a52cc06101c6 0x121c2f04b298b5a 0xfa25a2c4811673) (w 0x11c2b44b6d8f22 0x70c01385c48ad3 0x2dd6325868296e3 0x12aa5bbc5ad0b81)) (q (w 0xc625bdc4450886 0x2e0616d8b7f8d7e 0x2e0e311861f0dd5 0x2e161bb86cb0ddd) (w 0xbf25c3cb3310c5 0x2e2e18d8b8986da 0x19fa5c6c64b0df5 0x2e3e325860d0992))) (q (q (w 0x18345c8c4150be1 0x16b42b44b938c96 0x2e5626484388ad3 0x157c2ca847f0dd5) (w 0x2d8e30e8b62972f 0x2e66318825b0db1 0x2c325cdc3770769 0x2ccc4394b0d899a)) (q (w 0x2c7e16d8b1e973b 0x22625cfc0c716b5 0x14c102850f0a36 0x2e8e01c83da9743) (w 0x269e31889a71731 0x8425afcb5f112d 0x37426f4b99804a 0x1d1c0e68b4c974b)))))) (q (q (q (q (q (w 0x2df43af875b0e2e 0x20a445c82e7174a 0x2d360c38a5910fe 0x2d325d3c45f09b9) (w 0x15545af82a70542 0x1f0a5a6c1870b26 0x2d7e0098017002a 0x2c825b9c25d16e5)) (q (w 0x2ba2055c0ab169a 0x192c37f4ae98d6e 0x2e841038ae9169b 0x1adc2c282db0632) (w 0x1acc0858b4a95d3 0x852574cae9113e 0x24125d0c1c300c2 0x2e7a5d4c4cd0a36))) (q (q (w 0x84c0928127008e 0x2ccc44f4bab95e6 0x2ebe5d08baa975b 0x84a5d8c6bf163d) (w 0x1f125d9c31903d6 0xf325dacaf9013a 0x2c645da4bb78e06 0x2ee626482cd0182)) (q (w 0x2c2e0938b0b0429 0x2e1a5ddc2b704a9 0x2ee43f74bbd830e 0x2ee25dfcb0d1773) (w 0x2ee602b8bbf0d66 0x2d2a5dec96b1779 0x2c343f74adf95be 0x2eac031818f177f)))) (q (q (q (w 0x2f061738ba1173a 0x42c0838bb502f9 0x15541ba8adf177e 0xd4c5d580631782) (w 0xee45d08b9d0b26 0x8241738b870776 0x21cc5d74adf8156 0x2c564378b14970f)) (q (w 0x295c5d68b4d1131 0x1d5c14383790502 0x155423e84ab0f5a 0x165c2c983750f56) (w 0xd5c5c380630772 0x226c43183bb06be 0x1a3c34886b31046 0x2b7e05582e715be))) (q (q (w 0x18c3f781a71771 0x21cc1738ba11756 0x2b7c0558b0d170f 0x2c343598b86961b) (w 0x1eba56fc0ab15be 0x137c25580dd0e22 0x2c365a1805d00c6 0x2e1e5858353166d)) (q (w 0x137429885bf0dad 0x2e9402387110f46 0x2c3409282150426 0x11f45a18a59166a) (w 0x165c2c98ba7161b 0x2e960558b9d95e6 0x2eb65de8adf95be 0x41c47ac8f50f9d))))) (q (q (q (q (w 0xb143404baf95f2 0x2ee608f84de976b 0x2be40b4808b11e9 0x13742df86de91eb) (w 0x7ac5d788f506a6 0x6045dc82150426 0x23d60c281870fd2 0x23d25d7c2cd0ff5)) (q (w 0x2ac56f8bad12d6 0x83c0dc8ae891eb 0xa1c1bc828114ae 0xd7c1ba875704f2) (w 0xeec1dc8b7d06a6 0x2b7e59a8af30412 0x63c0858353161d 0x217c3f486b3166e))) (q (q (w 0x128c0558adf10c6 0x1eac25587ad166a 0x18c2cb859308fa 0x1d6c39c811495bf) (w 0x2bcc1dc8b7d0502 0x31c1098047166a 0x2e1a08ac125024e 0x454431885f0d66)) (q (w 0x11f410a81bd166a 0x1ce62cb87ab0b26 0x1bb256fc0ab15be 0x25ac56f4ae98d96) (w 0x11ac01d4adf974a 0x1f3c58a80570372 0x53c0a98213041e 0x7ac02880a10a76)))) (q (q (q (w 0xe8c5c0817d02f2 0x6042f2887115f2 0x53e0c281870fd2 0x2d2c1cc89590581) (w 0x28425b835302fa 0x154458a88d90b06 0x21bc359810b0a92 0x95431f8bb48583)) (q (w 0xdd41cc839f0dda 0x84c31681eb1702 0x1b0c5dc87090dae 0x218c26486e110de) (w 0x1fa40c0858b0582 0x2ac0a78185030e 0x2fa0a7cadf11ea 0x53a160c0a1096e))) (q (q (w 0x63c57d414f92d6 0x2b1c33486fe91eb 0x23d416282b9138a 0x155408a80630fea) (w 0xdd41a9835f0b26 0x1adc0c383bb0772 0x19a60f58318822b 0xdd458582130d2e)) (q (w 0x2b7e00b83dc91eb 0x53c43480ab0229 0x83c12f8a14822b 0x23d418c806103d6) (w 0x22f41bc86bf05b6 0xee41ba8333022a 0x21a40c383bb06a6 0x20a445c80ab05ce))))))) (q (q (q (q (q (q (w 0xb0c1e640ab829e 0x1c0c1cb8191158e 0x1e7c3e58632822b 0x1564131846111eb) (w 0x165c2c988d90dae 0x21fc45c86c3172e 0x191a50acab3117a 0x2a4c3e14afb8fb2)) (q (w 0xb34585c4c91632 0x614587c7f515f2 0x53c0558a150302 0x53e2c285168157) (w 0x1aec32585f10d4e 0x1b5c3168684942b 0x22f42c586c30e12 0xab43fa84c9142a))) (q (q (w 0x22dc20a8869053e 0x285630185fb0c02 0x145a4cfc35f133d 0x192c2f886a7141a) (w 0x11844984b378d76 0xd7c5cb86d70b2e 0xde41dd8b030d86 0x2cdc45e83b906ee)) (q (w 0x20a445c85fb142a 0x180445b841510fe 0x2856055860310d2 0x1bda585c18f1615) (w 0xe9c5904b378716 0x28560558603142a 0x61c0c28b0f10d1 0x2ac3018a150302)))) (q (q (q (w 0x285636286da8157 0x2c3e306864b0be5 0xab415082a7055d 0x2d2a590c6030b26) (w 0xabc08582811336 0x1ce41a9835f00c6 0x164c59083bb0772 0x136c3018865104a)) (q (w 0xd5c5cd42af8d66 0xa84153875e8e73 0x2e061bc83b89643 0x2e1e32782030be5) (w 0xabe05582af1145 0x1b845ce802b0b25 0x224c451860305ce 0x2d52015c0ab055e))) (q (q (w 0x165c5d382ad08fa 0x22ac5818b9d0b26 0x21dc15788930056 0x228c3018865114e) (w 0xa7c5a8402b8156 0x2e6e1b68b50855f 0xb343f84b9d853e 0xb9c5d58b9b00c6)) (q (w 0x21dc30184db1742 0x2dac1618ac69737 0x2dae38186b90722 0x2e6c586cb0d1125) (w 0x164c2cb87ab173a 0x2e6e4518603104a 0x5c00980150fb5 0x42c5ac4b9d9152))))) (q (q (q (q (w 0x1eac58686b306a6 0x164c2cb88d90b6e 0xac5cd88ab104a 0xae05588a30c06) (w 0x1fc4166836d1601 0xac0c38865030a 0x1e041c2402b8156 0x145c35385f08157)) (q (w 0x16de30684150c96 0x16da580c6a10dfd 0x1afc4ad45b78d76 0x2c365c2893092b7) (w 0x2e6e381838b158d 0xb0c15b838b156d 0x66c1e64ab78e06 0x192c5234ba5859a))) (q (q (w 0x1c0c3258ab70c1a 0x183420a843c9757 0x2ed604580be975b 0x2ef626e85bb0dad) (w 0x2efe37a86a10be1 0x2f062af85590f3d 0x2f0e2af85590f45 0x2c5e4638017162d)) (q (w 0x227a105c20b0b89 0x129c2cb4bc58b0a 0x2eee1618bba894f 0x2f1e28b86a70be9) (w 0x2b7e207841715bd 0x237a5e4c2b9017d 0xfc421f48df899a 0x2f3636086d69797)))) (q (q (q (w 0x143a5e7c35f0775 0x160c2864bd1882a 0x1dc21e4bd3881e 0xa7c58c4bd58992) (w 0x1b4264843c97af 0x10f4018843497b3 0x2f6e20084348063 0x1b7a5eec0f909e9)) (q (w 0x2b6c1804bdf86a6 0x10945ee83dc95b7 0x2f8646f84cd082e 0x10da5f1c4d507bd) (w 0xe7437b4be58802 0xb1415c89c504aa 0x2fa632889c297cf 0x2fa5f5c6530ded))) (q (q (w 0x29ba5f6c2b9013e 0x27d41804a6f873e 0x2f9c3414bef8216 0x2fc64f983b897cf) (w 0x9525f9cb4310e5 0x19fc47582bf0566 0x2d165a2859497eb 0x102a5fac64b17e9)) (q (w 0x1e3c3e54bf78096 0x9c5fcc63307d6 0x17825fdc4df04c6 0x2d145fec47f08f6) (w 0x2fd63078bf4968b 0xc425ffc2ab0775 0x9840e44c0183ee 0x192c30685f09807)))))) (q (q (q (q (q (w 0x2e4e35b8b92980b 0x138a569c60f15a5 0x178a603c3e701c6 0x1b0434386ff0c7e) (w 0xd7436c4c098db6 0x30361f981e49817 0x169a607c0fd0601 0x29a608c579095a)) (q (w 0x304e0bc8177052e 0x1f0260ac4950841 0x40409b4c1780e2 0x155427f4c1980f6) (w 0x307609e87c09837 0x2ada546c6bd1519 0x242260fc6b50c96 0x13453d49098a42))) (q (q (w 0x308631a868494f7 0x81a611c201061d 0x309602982950bde 0xd9a613c9750a25) (w 0xf7a541c36f1506 0x1d43e04c2980e2 0x30b60c08a0c9857 0x2ef2606c3f51819)) (q (w 0x29fc2e84bbd8d86 0x1c2c3c483ea94ff 0x30c614d86fe985f 0x30a619c9fb03c9) (w 0x6042c94c35811e 0x30e626784f6986f 0xc02618c6a51861 0x7742e64c3b8d66)))) (q (q (q (w 0x79417e4c3d8c6e 0x31062d885cc987f 0x310e07d80750259 0x144a54cc2991531) (w 0x30342784c45899a 0x31260f5830e988f 0x122a625c0e509bd 0x1334277448b9272)) (q (w 0x1bec14783669273 0x27340c883970796 0x1be454c89c4989b 0x13ba627c39b0df6) (w 0x311a628c52507e6 0x314e1818c478a4a 0x1a1262ac28b040d 0xdc44f44c57898a))) (q (q (w 0x31660838a9493d3 0xeea62dc5570b25 0x169a62ec35f16e6 0x138262fc51f098a) (w 0x318e1ea8c6181ca 0x1c1c0d5857518bd 0x319e361868c98cb 0x23a2634c6530df5)) (q (w 0x147c2cf48e98a4e 0xfd42784c6b898a 0xfcc43f4c6d8212 0x31c626585a498df) (w 0x17c25a6c6b51699 0x1ad432b8c738822 0x31de052817c98eb 0x1bd263cc6030b89))))) (q (q (q (q (w 0x26aa63dc6b50c96 0x14a40974c7d87ae 0x32060eb822e98ff 0x2536266851d1299) (w 0x140a641c6bb1721 0x1ad45fa4c8587ae 0x19442bb86fa97eb 0x5c00983d2990f)) (q (w 0x25e638089789913 0x4c2249c49302f9 0x70463c4c8b8a52 0x13d263cc3d907aa) (w 0x78a646c6af07e6 0xb2449f4c8f84de 0x4ca649c7031923 0x1aec4824c95810a))) (q (q (w 0x31de2bc8c76920b 0x1bea64bcaaf1105 0x13844394c998af6 0x19442c386fa9937) (w 0x2f6e0188bda993b 0x164a64fc4c50b41 0x6544c54ca1830e 0x65403f812c9947)) (q (w 0x13cc23584f4994b 0x32a615683b8994f 0x169a655c54b09e1 0x10742874cad833a) (w 0x32c61f985ca995f 0x4ca659c2cb0d05 0xf1a1e2c12f078a 0x12bc21f4cb58712)))) (q (q (q (w 0x220c2fe887e996f 0x32ee251858e9973 0x323265ec5831229 0x147c48a4cbf81b2) (w 0x3fc4394cc18aea 0x1682661c0d909c2 0x15cc62f4cc58972 0x331e2a68bf298bf)) (q (w 0x49a664c4c50b49 0x3c457b4ccb80c6 0x33362b9859e95ef 0x3222667c4d109e5) (w 0x222a644c889002a 0x13446464cd180f6 0x33562bc85a099a7 0x335e24784910df5))) (q (q (w 0x336635d84150bed 0x153c66dc1930b41 0x32b62bd8cac99bb 0xf4a66fc4d30a21) (w 0xd741774ce181e6 0x339626a890499c7 0x2212670c10319c1 0x2440614ce7810a)) (q (w 0x26342cb4ce98986 0xfcc21a498d824e 0x33ae20784af0c26 0x1142676c1b90b9d) (w 0x155465d4cef80e2 0x17c265dc765175a 0xfcc49c4cf18832 0x294c677843a9273))))))))) (q (q (q (q (q (q (q (q (w 0x33be4448adf1912 0xf4c17180ef01ad 0x134c288895b0a7e 0x10fa677c6bf19de) (w 0x2eca677ccef0976 0xab40c483b906ea 0x2ecc484887a9767 0x20dc300832310be)) (q (w 0xb8c26a89051106 0x1c441a87eb07a6 0x33bc02b80850102 0x15fc28848378d7e) (w 0x33be35f8bb389a6 0x123467784bb1911 0x20dc03d843f0876 0x326e0828c9a906f))) (q (q (w 0x33be35780ff09e9 0x1342e8802f07a5 0xc3c34b86a905c6 0xb8c18a4cf38626) (w 0x174464785ca99eb 0x2574647c6950d4e 0x1ec03883d305c6 0x4a618f83250252)) (q (w 0x253a4aec4c5087d 0x33de1ea84e101b2 0x4a467b8cef10e5 0x323c081894e99df) (w 0x4a467b887319de 0x26f2094c31f064a 0x1aa409985d101b2 0x23ec67982d10d2e)))) (q (q (q (w 0x26ac44786b90746 0x20dc43b812907ae 0x1574565888e99df 0xf5c677884b09fe) (w 0x20de43d883710ee 0xf540cc8cc30261 0x326a094c129106e 0x334a41bc3d501b2)) (q (w 0x1c409a4c9b81e6 0x334e0d281309987 0xc62094c6130251 0xe6c3f64cef8746) (w 0x14a45f94cf39112 0x14ac43d41298252 0x21dc1688b7e99ef 0x1ba437284ff0d1a))) (q (q (w 0x33e61ec83d706ea 0x325a67dc6b91435 0x28f264bc1eb03fa 0x15542ae888f0c96) (w 0xf5c44184ff0d7a 0x223c0f588f6947b 0x17f41eb89ab155e 0x21fc51eca3d19fb)) (q (w 0x31e441a4cff8252 0xc7c192884b1a03 0x4a443f8cff1a07 0x14d42a88c8899ff) (w 0x1444289849509e2 0x21dc28e86bf099a 0x30dc09a4c8999fe 0x15546448ce1009e))))) (q (q (q (q (w 0x147426685110a26 0x33fc43b8d030d7e 0xc3a61bc12910fe 0x2146804c898722) (w 0x220c0fe883499ff 0x2fca682c5fd0c06 0x21421f4c37986e 0x21fc3018835098a)) (q (w 0x341e61b887b0252 0x33fe0948cff10fd 0x238267bcc3719ed 0x33dc61b887b19fe) (w 0x33dc1928d0099ef 0x341a67bc12910fe 0x7f418a4cff8bf6 0x41435983029a03))) (q (q (w 0x21ec2958cfe9a0f 0x2a6c4fa4c37986e 0x6e417e83030d1e 0xf5444488370b8a) (w 0xb6c094887f07b2 0x30dc67b884b063e 0x2aac46c888e8253 0x1acc4fd830106a6)) (q (w 0x20de16d8889020a 0x1afc026804f184d 0x325e1eb8c96986f 0x8bc1ba829f0765) (w 0x17140dc8c97061e 0xc5264bc3d907aa 0x258c35e88910d52 0x34142fe888307ea)))) (q (q (q (w 0x31e441a8619192e 0x212a64bcd030252 0x340c42f8c97106e 0x4d40378ce0906f) (w 0x325e29381af0262 0x147464a845b19c1 0x325c43d8a3d10ee 0x1afc51c4c979a06)) (q (w 0x20de0d188369473 0x4c409a807119c1 0x21da41bcd03106e 0x149c28e887b147a) (w 0x20de681883719c3 0x212a67bc4270265 0x20d467b810518f2 0x1afc2898129192e))) (q (q (w 0x325e6818ce1099a 0xd74425895112a5 0x2ac24a9c35309b6 0x21da558c889035e) (w 0x2ac443d8a3d192e 0x20dc1a9895310be 0x4a60948c6f1a06 0x20de16d86b10605)) (q (w 0x14ac4a9c0850269 0x2ac66738132947b 0x2fca637c52b19a5 0x1d440fa41298252) (w 0x338613681e2992f 0x50e26b814301ad 0xc6420c82e307a5 0xcbc10c889103b2)))))) (q (q (q (q (q (w 0x17442e5826f19e6 0x1ae409485b10c12 0x33ce1688ce299cf 0x250418c8219065d) (w 0x4a42e881b919e6 0x223c35c82e7074e 0x18fc0f585ea99e7 0x1a8435486ff0632)) (q (w 0x17ae35c83d907ae 0x185c2f3832f1891 0x220c2f58cf30bf6 0x223c1f983a319ce) (w 0xb9c1d383d91356 0x4a41eb84ff0aaa 0x21ea673c6af10ee 0x21cc6738cf38a4a))) (q (q (w 0x339e094880518c6 0xe8c567cacf0631 0x149443d89ab111e 0x318c43986bd03fa) (w 0x20d4094880507ae 0xcf41da4cf798f2 0xb4c178868d0232 0x7cc3a7875706aa)) (q (w 0x17842e28283038a 0x33dc44185fd155e 0x140c673887f18f2 0x2c443881f07ae) (w 0x4a440283d907aa 0x33ec447433d90ee 0x18fc2aa86c10dc6 0xed419a8b6486ab)))) (q (q (q (w 0x34443881f16ce 0xee467c8384903f 0x1d4c3be81f3054e 0x207c11d875d0ed6) (w 0xa0c0f5800d0016 0x138429288728017 0x2c0c3811910f6 0x17842f383550d1a)) (q (w 0x20141ec83d507ae 0x33cc439400b8252 0x36444784e10aba 0xc740eb883711f6) (w 0x18042fe883510fe 0xf5c28184ff0016 0x212c16d887707aa 0x1ae4677400b867a))) (q (q (w 0x5a404787ea801b 0xee46638371055a 0x13840c980d90232 0x95443d852510e6) (w 0xe7c1cc883518fa 0xc5418c831d06ea 0x4a440283d51112 0xcf442582db10ee)) (q (w 0xd5600588830d7a 0x4fc1e9809304a9 0x27d40b18169027a 0x13840c980d9198e) (w 0xf5444488730a5a 0x26ac43d476b8252 0x80c102876b0a4a 0x212c43b83d706aa))))) (q (q (q (q (w 0xd560058883067a 0x27141e9814706a1 0x7740f082f704aa 0x22242d88609132e) (w 0x1faa40fc3a305b6 0xeec14f82ad171e 0x6e43168b4b06a6 0x21fc30185c50b82)) (q (w 0x2c4c43d8187103e 0x20d43b586b30a4a 0x3418e8203040a 0xd5444783a31282) (w 0x4a440283d907aa 0x220c19e884b05b6 0x21dc1eb85030016 0xcf618e83008017))) (q (q (w 0x20da005c51b0015 0x2fca1aac31d03ae 0x17ac441400b8016 0x9bc5cd45eb8b62) (w 0x1abc44489970b96 0x323b5c6b907e6 0x17840f5863f1346 0x17ec30488830bce)) (q (w 0xe3c35c85eb0ed6 0x13fc4d58555111e 0x146c292887710f6 0x2c42f83d907ae) (w 0xb6c06c8a168bd7 0x1ac4270876b8636 0x17ac4398c631096 0x217c094880507aa)))) (q (q (q (w 0xf542e245eb8016 0xe3451f481f87b2 0x1af403983111626 0x34144418835130e) (w 0xb6c44485fd0c06 0x308a4d1c31b0d66 0xc0c1b28b13071a 0x268c40f81b913ca)) (q (w 0x222416d86b30636 0x207e5a1887310fe 0x26ac44188f9111d 0x149443b887b19fa) (w 0x31e441a83210a36 0x2d0c439881f1096 0x2c42f85eb10fe 0xd741da400b87ae))) (q (q (w 0x207e03b84368bd7 0x10d4018846d0801 0x112c2598be89107 0x5c3e248f98e02) (w 0x268e44e80150026 0x27d451fc39d15e1 0xb1415c8255138a 0x144420f8be295e3)) (q (w 0x1f12589c6bb0a1e 0x5825b2c0ef01f6 0x248a5c7c54f0122 0x1af418849238562) (w 0x125c027842097c7 0x10025f4c435087e 0x17c2276c03709da 0x1aec5d44bf38d6a))))))) (q (q (q (q (q (q (w 0x26ce35e89b29753 0x17de32586b50bed 0x7ca673c03903c5 0x33be2f085e70506) (w 0x2ad2679c5b11121 0x39c38c44b18962 0x5c3ef4ab581be 0x33de40a8013002a)) (q (w 0x33e626880f90e35 0x33f625684b90029 0xc3a67fc34104a9 0xbc2681ca2d0646) (w 0x1abc49c487990f2 0x34161b086da9273 0x4de0428529026d 0x2d52684c0810259))) (q (q (w 0x163c362846108f6 0x342e36d86df09fe 0x33ca686c5210a1d 0x152c4854cf38c16) (w 0xbbc13086de9217 0x1a945364d0f86c2 0x1c141e583671506 0x2a0e35c83230722)) (q (w 0x34460d881b519c5 0x4c44c880ef0f75 0x3446688881a9a27 0x17f440c83551051) (w 0x119433f4d158c02 0x34661c68c009a2f 0x319e0da81b718cd 0x346e0db81b50d19)))) (q (q (q (w 0x192268ec9fb1555 0xfa420287890f4e 0x17143178aaf14ae 0x18344148b251056) (w 0x6c400281b30c26 0x347e2fd823f036e 0x1acc28d8be114a5 0x2f844ad87ba97c3)) (q (w 0x347c41284cd0a36 0x237a5f0c82318ce 0x347c41248df8a36 0x319c4118be111be) (w 0x14b427d802a91bf 0x10dc3408701104e 0x179c1f1863f0806 0x20ac2e2862d0bc6))) (q (q (w 0x18342648829164a 0xab402b87e30c26 0x45c5798211053e 0x17ec0db81b10366) (w 0x1e9c38e4be189b6 0xab424180650c92 0x2bcc10885e30bce 0x140d9860d1056)) (q (w 0x8fc0db81b10012 0x319c4178be10bf6 0x186440c47a791be 0xdb440e47a78f4e) (w 0x1e9c559881c91bf 0x29ba3d3cc67105e 0x1a5406b4a6f8d7a 0x3c408087ba97c3))))) (q (q (q (q (w 0x34861c7881c9a3f 0x7dc691c39f061d 0x319c47d882e9a4b 0x285a693c31d05b6) (w 0x1f8a50bc2db0d1e 0xa7c156863f053a 0x285c40e8af30bc6 0x349c40c81b70366)) (q (w 0x285e35e882b1a2a 0x19fc21c85c90df9 0x100c3f184c9017a 0x8442f382ad00ae) (w 0x6dc0d881b315e6 0x349c3d388df1032 0xa54149828b1a2a 0xb6c34783030602))) (q (q (w 0x2a6c50b86bd1056 0xa561018a5e817b 0x1f8a46fc2db14dd 0x285e1f18403172a) (w 0x13842f3805700c6 0x6dc0d881b30422 0x3e43dd4a5f8c02 0x1ff452f8823021a)) (q (w 0x20ac69182011a3e 0x1e9c05e80d911be 0x285a05ecd271032 0x13842f382ad00ae) (w 0x42c4118af30422 0x6dc0d881b30c02 0x207469388190f4e 0x237e05e80d90636)))) (q (q (q (w 0x19fc414862d0b85 0x1f8c32784c9052a 0x6c4579829f055a 0xa5250bc6bd036e) (w 0x285c30188290c9e 0x237c52fc82b0d7a 0x207469388190f4e 0x2a1a46fc0bd0636)) (q (w 0x180c4148a6f882a 0x20643d38203142e 0x2f418d881d1a4e 0x1e5c3e94a17904a) (w 0x178c24186490816 0x240d986e10bce 0x2064300823f036e 0x285c11fc82b1a4e))) (q (q (w 0x347e28f8708950f 0x1f8c2648683087a 0xab402b84030c7e 0x8442f385e3053e) (w 0x6dc0d881b315e6 0x237c68a8a87103a 0xc6c4128a171056 0x1e9c6938819017a)) (q (w 0x1a34361882e942f 0xfcc2968701150f 0x10f43168b291052 0x1324341867f0872) (w 0x15c201863f0fc6 0x179c2f1829f055a 0x6d40d98af30422 0x34a627d81b70362)))))) (q (q (q (q (q (w 0x349c40c87a71a2a 0x207418f8a1711be 0x207452f80bd0636 0x20643d380bd0636) (w 0x2e4c54340bd9a4e 0x20a42d881b7036a 0x237e300882b0c06 0x2a1a50bc9d10b95)) (q (w 0x6dc0da8a5f8c96 0x6d4360868c950f 0x286c4174d15836e 0x1a3427f86c30aaa) (w 0x2a1c2f884031a2a 0x16c435e81b7036a 0x237c41286011056 0x349c40c86031052))) (q (q (w 0xab469048df8f4e 0x3f409681a10fc6 0x84402b8af3062e 0x206446f81b10366) (w 0x234a68ac31f1a4e 0x348668a868f05b6 0x1a0c21e852b0e11 0x207415687e30992)) (q (w 0x178c201863f1a42 0x1ae435e882b0bce 0xa7c3d381b71a2a 0x6cc108805715e6) (w 0x349c40c88df0362 0x132452f867e9a2b 0x6d440e8d291056 0x2bcc14f87a7036e)))) (q (q (q (w 0x34543fe80630fc6 0x237c0d881b30422 0x20ba52fcd271032 0x297c690cab318ce) (w 0x1554475882e94bf 0x100c34684ff0d86 0x16c412a8a870be2 0x20ac35e8b250c6e)) (q (w 0x18b4690881d1a52 0x6dc41681b514be 0x237c68a80bd0f4e 0x2e4a52fcd271032) (w 0x20bc11f8a878b62 0x2c9452f88250d86 0x2c7a11fc8df0c5a 0x1b5a592c255070e))) (q (q (w 0x347a11fc62d047e 0x2eb62d88bad1726 0x18fc5d685e31055 0x6cc26486850cfe) (w 0x2c925d6c29f036e 0x2eb41b28b0703ba 0x2f43d3882d0d62 0x10fa05ec6bf11be)) (q (w 0x209c1f184c70a3e 0x2f4414802b0b8a 0x1f8c52f8825047e 0x15c68a87fd00c6) (w 0x6c40d98af30422 0x349c40c87a7036e 0x179c41540bd91be 0x323211fc403082a))))) (q (q (q (q (w 0x2e423d3c4cd0a36 0x2bcc40c48df8b62 0x1bfc351851694bf 0x1b0c2ae86ea960f) (w 0x2e4631986d8964b 0x14425d6c6010bc5 0x147c2874d158a3e 0x348624d80149a3f)) (q (w 0xfa265ac1971969 0x142e285c30c5e 0x2602002c1b70362 0x1bc0964d278722) (w 0x344605e8d109a53 0x1412695c1850b25 0xfcc27b4d2d8232 0xd4c5a84d2f8d5e))) (q (q (w 0x6c40da82c905de 0x1b0c41780bd1036 0x2cda698cd11103a 0x16c42e586370e06) (w 0x1ad432586af07e6 0x1804301882b1052 0x34c440c8d11103a 0x1b0c41786c1105a)) (q (w 0x69c5db4b378bf6 0xa7c03187e3176f 0xc8440c8af30422 0x2bce0d881b30722) (w 0xd4c57983230ff9 0x206c0d881b505de 0x2cdc361882f017a 0x208c68d8d11103a)))) (q (q (q (w 0xa7c09b8a5e95e7 0x1ff40d18391078e 0x344440e86c3105e 0xbbc1a982f301b2) (w 0x2f440d81b50362 0x4de4118d1b166e 0x14042aa87030df1 0xf1a52fc3910d72)) (q (w 0xb840c888191246 0x297c08d89410fae 0xbbc1a981370722 0x6c441681b505e6) (w 0x20bc36080bd1036 0x344440e8b370d86 0x8da09bc8231a36 0x2bcc09b4a5f83a2))) (q (q (w 0x2bce1708310826f 0xe3c41787030795 0xc8c0d18d1b0d86 0x3444177881d06a6) (w 0x2f440d81b1036a 0x2cdc50487fc966f 0x4de05e881b026e 0x2cde05e8a091035)) (q (w 0x24b60d2852b1259 0xbca68dc0850259 0x2f440d81b1036a 0xf341a982ee9a63) (w 0x34d6042812e9a67 0x328269bc55d0b25 0x14942d44d398aba 0xc8440c4d3b898a)))))))) (q (q (q (q (q (q (q (w 0x34fe23d89aa9a7b 0x29ca14ac6bd0529 0x61c1dd4d4185c2 0x3516482882a9a87) (w 0x10ea6a3c5fd155d 0x34826a4c3f700f6 0x2414287895709a6 0x352467287bb14f6)) (q (w 0x1aec2d884150be2 0x20a409b8825105a 0x282441147bb8c06 0x2826291890492af) (w 0xf42690c6c10df1 0x34ca6a4c2c90642 0x20b40da86d11776 0xe4405e881b0362))) (q (q (w 0x319c4178d11103a 0x26fc3008d3c9a67 0x18fc325882b0bc6 0x6cc1c88d330dee) (w 0x344440e81b7105a 0x2094633882f0d6e 0x344440e8191026e 0x146c4ab87fc905b)) (q (w 0x206c09b88250a46 0x30dc689482f817a 0x20944178197026a 0x1e224abc321026e) (w 0x14241840b0f26 0x6cc2fe8a57155e 0x20aa002c1370012 0x323441480051752)))) (q (q (q (w 0x209441184cd105e 0x34c406c80e5026e 0x2f440d89570ffa 0x24688881c8013) (w 0x20943008d448013 0x2440c882f026e 0x6cc11f851292af 0x20bc09b8825036e)) (q (w 0x4dc41286bf12ae 0x18043dd882a836f 0x2440c882f0bf6 0x15c06c88ec847f) (w 0x1ff411f87d705e6 0x6dc2668823166e 0x4dc41281b1036a 0x206c0048819105e))) (q (q (w 0x6843f141b7817a 0xf14097881d055a 0x15c0d9820f105e 0x20b417980d90fae) (w 0x206c0da80091032 0x20aa0d9c1b1017a 0x323441480051976 0x1ff459b8823099a)) (q (w 0xbcc02b80d90366 0x20940d881b50fae 0x2440c882f026e 0x6dc41380bd1036) (w 0x34c42668cbe800b 0x20a43fe8b371046 0x20640028603047e 0x4dc412882f0012))))) (q (q (q (q (w 0x260948804800b 0x16ba05ec3d90f49 0xf643d0412987b2 0x6c623584ec826f) (w 0x24e20d9cc630011 0x14a464d41b58a36 0x8fe2918ce4836f 0x21d21e2c5251101)) (q (w 0x1c0456644ed8a56 0x1e862fe8a568b5f 0x1ea22b4c5fd0ad1 0x1ad456947a5859a) (w 0x1eee35889e88f53 0x31123ebc6af18a1 0x14ac66847e38d7e 0x201635f89348ffb))) (q (q (w 0x33aa40cc1a9171d 0xc94694481b8a36 0x208e2fe8b28903b 0x23e2412c6bf184d) (w 0xc6c532482788aa 0x20ae35a8baa9053 0x2a0a416c6b317dd 0x17fc4b7482f8346)) (q (w 0x220612c89a690eb 0x314a47cc6b9189d 0x146c65d493993f6 0x20ae227882a92af) (w 0x22da49cc6b31271 0x1fda4d3c6010c06 0x17124f4c7f50bfa 0x17f4532c5ad0382)))) (q (q (q (w 0x2abe4f9820e9507 0x2b360f8805d0421 0x31c2569c005185d 0x1ec43e54b378e02) (w 0x2eae0878502971f 0x1ab25afc8bb16bd 0x14942cf4bef8d72 0xcac6074c27898a)) (q (w 0x4940638b56985f 0x140261bc005024e 0x6ac2d44c45821e 0x1c1c26285250a9a) (w 0x1bc0fd8232989f 0x314e301884698a3 0x13fc08784051339 0x159a4cec0050a02))) (q (q (w 0x13ca631c7710f6e 0x2b4c26e44238846 0x31c64ef84dc98cf 0x137436d8027133d) (w 0x3a24cfc00509be 0x326e002870b0e5a 0x73265dc32b1a35 0x30cc6834cbf84b2)) (q (w 0x2932619c1050d66 0x5c00c4a4d8c4e 0x33463fc80150026 0x339625f854f0b49) (w 0x33ae1c78321061d 0x344619081fd14e9 0x1b6a19ec2db0679 0x60c5ff4d1386be)))))) (q (q (q (q (q (w 0xa5c1388cfe97ff 0x5e4495816102c6 0x1aec20a8a4e84e3 0x207e1fa881e852f) (w 0x24ae008806d17c9 0x293e36485610dd5 0x10325f2c19d02ed 0x158c4984cff8f3a)) (q (w 0x13da694c0050ac2 0x276a698c6930d4e 0x1452e49db800a 0x21f6002887c94bb) (w 0x1c2a571c00515c5 0x14007470b800a 0x1c3e002870e801f 0x1c4238cc0050e31))) (q (q (w 0x1438b4711800a 0x1d7e002875e8e2f 0x1d6a3b0c0050ec1 0x1438a475b800a) (w 0x1d5e00287568e2b 0xce2123c005048d 0x145774339800a 0x2c360028b0c95df)) (q (w 0x2d9a498c0051261 0x145904b67800a 0x1d8e00287629643 0x2e7a5adc00516b5) (w 0x145ab4b9f800a 0xe06002838096af 0x2ad243cc00510f1 0x7ec11a4005800a)))) (q (q (q (w 0x182446f4ab580de 0x34ce38b875e91bf 0xaae5aa82ab1261 0x16c40fe860b0be5) (w 0x9bc132867e9a7b 0x352e385871c9a8b 0x1d440f94d4d80ce 0x544034d4f8eb6)) (q (w 0x354645980170026 0x14426a9c7190891 0x355e26a8d558d7e 0x59e0b3816b02d1) (w 0x2a6a0b5c1c105e5 0xc8c1894d59863e 0x3576355869d1ab7 0x1cda6afc1df0b9d))) (q (q (w 0x91c05547378e1e 0x358618e89e48157 0x326a6b1c5231315 0x155c3d14d65818e) (w 0x9fc3234d678ab6 0x252c0fb89b89ad3 0xe6c37f49b9861e 0x340635e8d009ad7)) (q (w 0xfd4081852909e1 0x13c401684369adb 0xb244224d6f87ea 0x20526b9c6031ae3) (w 0x35d606c80e50262 0x189431384c50cf5 0x34f635e8d3c9aef 0x189435786091961))))) (q (q (q (q (w 0x15744664cb18c52 0x35ee16687f89af3 0x1e226bec0ff0261 0x181c2f94d7f8e2a) (w 0x18a43138cf09b03 0x1ab4069878699e3 0x18a43158adb0602 0x361607e88149b07)) (q (w 0x361e3d187970819 0x3626347869f15b5 0x35c26c5c0ef0261 0x18c6bd4d718c02) (w 0xfcc35785ca9af7 0x165a6c6c6290c4a 0x260c67b8d8f830a 0x35dc216842f1aa2))) (q (q (w 0x173433d8ce70946 0x1894313824d0b96 0x11541668cd10c52 0x10b6309844f08b2) (w 0xfcc44e8b5d09c5 0x172c2e683e319ce 0x93421686750782 0x172a1e0c6290c4a)) (q (w 0x148c288442d8c26 0x6145ce8815085f 0x163c2cb85550aba 0x19ec6bb84a31aa2) (w 0x115422786270c26 0xc424c1c62508b2 0x260c4634b5d83d6 0x260e313862b0dee)))) (q (q (q (w 0x6e41768a010b9d 0x231c46c8b5d041e 0x260c38186750786 0x1ac4357885b113a) (w 0xf0434786950d2e 0xa7c1668cd11ae2 0x189422c8455089e 0xf0645d8845071e)) (q (w 0x169a4c1c6271931 0x35ec4224c998a4a 0x36461b682fe9ae3 0x36226c9cd8903c9) (w 0x7946c84d9586da 0xb6c58f868f1b2a 0xf042d9838f049a 0xa7c624820e9b23))) (q (q (w 0xf040e085ff071e 0x31266c8885b108a 0x8541918d7119ed 0x1154227829f0382) (w 0x312442285ff08b2 0xc6c42d43c18782 0x1ab21e0cc490782 0x18a431584cd0d7e)) (q (w 0xf02624c6b305b6 0x279c5f143c18592 0x84c10a81eb0382 0x35c635a86f693cf) (w 0x36462f884031355 0xe3c6b888c70d7a 0x18a464188a90c56 0x35441e088c10c4e))))))) (q (q (q (q (q (q (w 0x113c22a84591aee 0xf0430688c09b2b 0x33fa6cacd951b2f 0x1af418c4d998e32) (w 0x367635e85f29b37 0x367e1e086bd1181 0x1a5c4fe81b90b99 0x2c7c189885b05a2)) (q (w 0x18a43128cb1113a 0x35cc6bd89e69963 0x21146cf8cb116be 0xe3c6ca83c3053e) (w 0x33dc1e088c11b2e 0x279e227845508b2 0x1af4313862915a1 0x23046cb89e715a3))) (q (q (w 0x339c2e549e78782 0x18941268cb18b9a 0x18a46ce4ce78c52 0x35ee1e088c10c4e) (w 0x356e34786971ab5 0x6e40e088bb0b9a 0xa7c6bd81eb041e 0xb24422838f0c4a)) (q (w 0x339a6bdc62913ce 0x35ec6b988bb1ab6 0x279c173838f0592 0x3ec09649e79b2e) (w 0x25264a487869ab7 0xe3c6b9c6bd163d 0x279c42d83c11182 0x3c408087868783)))) (q (q (q (w 0xf74078813093cf 0x13fc4544c199832 0x2574507889c9af7 0x5f42d080b30a9a) (w 0x100c0d484ff0aaa 0x9341e082cf0996 0x10544544d9584a2 0x17cc1848d951b2f)) (q (w 0x22726cac6270c52 0x360c08c86b309be 0x23641ba83530772 0x140c60c8815062e) (w 0x21bc201829f05b6 0x276442d4c198782 0x1054454819d1832 0x21bc3618cf11b2a))) (q (q (w 0x132c33d8701118e 0xf0416786270c4a 0x306635e8251049a 0x18a4678c6bd0be1) (w 0xa41064d838c4e 0x1c64071806109c2 0x4442b185610892 0x140c63884ff021e)) (q (w 0x14ac2928815113a 0x100c36188890c36 0x1af42f981eb1b2e 0x1c044638d831832) (w 0x189431384cb0cf6 0xb3c422829f0c52 0x30661e08251049a 0x365620189ab1151))))) (q (q (q (q (w 0x306445988c7082a 0x18ac2aa8a1a9b2f 0x320c6bd4a1b8c4e 0x365c50d86270c52) (w 0x36544634d7b8806 0x22cc6bd86b50d76 0x63c0be4c199832 0x3ec07783dc9af7)) (q (w 0x360a6cac1a1025e 0xc7c6194c199832 0x183460c4c3385b6 0x22ec48985cc9833) (w 0x18a4312825304a2 0x244e1ae885a84a7 0x2b426c1c9750a21 0x238260ccc190c1a))) (q (q (w 0x15544664d978a56 0x367e16587f89b3b 0x30bc4894da18312 0x1a7c3478183102a) (w 0x21bc14f83b906a6 0xa7c6cf83b30782 0xc3a617c3c110de 0x60c6cf4da3864a)) (q (w 0x21bc6d188151b4b 0xa7c1dd83750782 0xc3a6d3c3c110de 0x369c1ae885b063a) (w 0xf044378c2f06ea 0xf046d2886e985f 0x369e042891e9b4b 0x4ca6d2cda50775)))) (q (q (q (w 0xbb42704da98a46 0x128c4d64dab8b8a 0x189c165867b0ff2 0x36b61e0886f0c4a) (w 0x36926d7c3750631 0xa7c6d1881506ba 0x368e1ba83c110de 0xa7c6d1835d0765)) (q (w 0xc426d1c3c110de 0x1ac41294da585b6 0xcac6d342539176 0xc7416d83149b4f) (w 0x36ce01281c89b63 0x368c42d8c2f1b61 0x97c13185c2985f 0x3f418f81309b47))) (q (q (w 0x65446c835d10b6 0xf04167881510de 0xf6a6d8c251049a 0x10d45ea8a5317b2) (w 0x36d62ba8d5697ab 0x14441a986951695 0x299442d857511b2 0x2e8c44580371176)) (q (w 0x147c30083e3084e 0x306446088450d7e 0x1e1c4da84170f0e 0x147c5ea84171b6a) (w 0x94412682cf0996 0xde1e08c2f1166 0xf8c1fa84dd1139 0x4403b84210872)))))) (q (q (q (q (q (w 0x582213cc1908aa 0x36409e8be50162 0x1664292889d09c2 0x216a058c19d0b3a) (w 0x13842e680e511a2 0x1894227889d0802 0x33e24dac3e30c52 0x22ec532885b027a)) (q (w 0x20540dc89b51b1a 0x10f402b8081042a 0x180414f83e30162 0x5da058cc191182) (w 0x10d40598599027a 0x10843c380b10872 0x109c60c819d08aa 0xd5c1af89308163))) (q (q (w 0xecc2b185610c86 0xdd463888cd0dda 0x1664292817d113a 0x230414f88890c36) (w 0xf0443786c31832 0x43c0718c668b33 0x140c27085b31b62 0x113c44e840118e2)) (q (w 0x10061f186c31112 0x2d2c5eac15102e9 0x1bbc468810b06ea 0x1684532855510b6) (w 0x3634606854d1176 0x16644ae83e30802 0x27402a80bb0806 0x109c058803d00da)))) (q (q (q (w 0x1b0c01b88a9033a 0x189c45984cb0cf6 0x9341678625089e 0x30bc422860104a2) (w 0xde1e08c191182 0x1d6a058c09d00a9 0x1c2433d44018c86 0x94412682cf0992)) (q (w 0x1b842c586270c4a 0xde1e08037185e 0x22ea213c3751af5 0x1a5c42d8ce70382) (w 0x21141878319063e 0x132c380867a8b33 0x192468c6250c4e 0x97c1dd4a659a96))) (q (q (w 0xf04650886e97cb 0xb44671885a99cf 0x16641878319063e 0x1bfc2aa8ce7102a) (w 0x189c31586b90746 0x231c46888b310de 0xf0461782cf006e 0xee201bc251049a)) (q (w 0xe8c37b4599830e 0x2346313862b0d72 0x3292617c0ef0f0d 0x19d44684cf981de) (w 0x1b1436b4d4b806e 0x1ae41d18a549af7 0x260e1d189829b1b 0x36c6347869f05fd))))) (q (q (q (q (w 0x148c45981871029 0x21bc14f83b90a3e 0xc7c4894db58782 0x20546ce86bf1b06) (w 0x36d453388b3030e 0x60401b86770cea 0x21bc14f83b30772 0x299e6a588c70782)) (q (w 0x360e17880d91ac5 0xb6c42d832f06ba 0x2a940c7831905a2 0x9341678a6706ea) (w 0x1afc1e0886f04a2 0x21bc16d891294cf 0x2a941d983150782 0xdc14f8a670456))) (q (q (w 0x244e35f83c110de 0xa7c1d98353181d 0x792533c3c110de 0x367c4f28adb0c26) (w 0xee41d9818306a6 0xdd43478a67102a 0xa7c126830f062a 0x27961e0886f006e)) (q (w 0x297464c8c711139 0xd5c48885550ac2 0x22cc36188cd06be 0xee41d98181030e) (w 0xa7c444831906ea 0x19dc33a8c191182 0x22a44f2831f102a 0xf0443780371226)))) (q (q (q (w 0x83a533cd4b118e 0x2df40dc8d1315c6 0x3740aa8b4b0d86 0x137c45d83e701b2) (w 0x5e42d2861309ba 0x230414f88890c36 0x19dc33a88451832 0x20540ce80370bf6)) (q (w 0xb3c4378d4b118e 0x2274128824d0782 0x85408e83ba8cef 0x1c443ad81bd1b46) (w 0x184c45d85ad1742 0x13fc1bc810f0092 0x15546ce8501170a 0xa7c444861b0cee))) (q (q (w 0x20544228c191182 0xdc2fd89131152 0x352c46383c110de 0x2b6e2a68d3a8cef) (w 0x67401b86750cee 0x94412683c1059e 0x19dc69c88b28cef 0x2054533868f0616)) (q (w 0xdc4f2822b063e 0x352c46383c110de 0x231a115c9131152 0x1cda33bcd4b11b2) (w 0xd7433b491381be 0xf04437822b10b6 0x70430988ba8457 0xb6c42d835d05de)))))))))) (w 0xf044378037108a 0xdc30c822b05a2 0x6f 0x0))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(5,1777731),(6,17114218662),(7,1805979735667294212),(9,1053962173398220933),(10,1053962173398220935),(11,1053962173398220947),(12,657604719426961424),(21,8412530502476195242009),(24,1044953874766020741),(27,15772033190),(81,999903582626250887),(85,4649056922773817245740),(88,891803995416363143),(92,6494033124651959386247),(94,222108194734179),(100,155035032051733),(138,1148553159809441980),(148,213861857525859),(155,216060880781411),(161,120408469831827),(167,1148553159339819206),(179,1004423675800354956),(181,454892702778335252),(216,125359158239381),(217,5704802357),(218,125908847091925),(219,125908376821907),(228,10773132750418941878276),(229,10773348923201055662084),(230,10773348927599370608644),(249,1324083581899038726),(250,1324114368627269638),(252,8634116660276118233255),(261,31435797993673398038110247),(287,127008022667411),(291,1806001728584532012),(297,1058473467928977508),(308,1153052362061512877),(312,70730351792704423048978580),(330,1071984270167023791),(331,1040455223679320279),(333,131401304367238),(334,1071953480082833553),(341,17614096561584327188230061121174118446),(343,140200686092337),(346,1053948428160475281),(352,932341890627543180),(364,1842004136921817106),(382,846777897163456660),(387,101167217877125),(391,12752191654),(395,135252682408117),(412,486423947618140204),(414,1098981675319500948),(418,864795044384964763),(419,75867068878839691840135316),(422,9076897086833086128283),(423,311992929939422362203222278210),(426,125906229469332),(434,1053948428361834670),(435,128655814009006),(447,174830805057599),(448,38085074315869460290191404),(449,549494684507324453),(452,128655814025388),(453,1148546560793501868),(457,972883634733392008),(461,140203437580460),(480,15772164273),(482,125909182619784),(489,80273342496835),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(500,1459212463857246212),(501,1459221259950268420),(512,119688342114800850189107244),(517,1468220762757849094),(518,1468229558850871302),(528,1035945575865442438),(529,73752592523266994566897812),(531,122055522631743),(534,1099008066820260036),(535,1108007568553951385),(548,15053020595190753755202),(550,112709740839044),(552,113809252466820),(555,120406322233476),(557,12953395335),(581,38387453479846891496267846),(585,999914030134444192),(595,53331481591825),(600,1071978770998018193),(620,981902380739747986),(630,127008693756039),(632,990910679573102740),(636,9261364524272049627284),(647,122060287959238),(650,122060287959247),(692,56631627014151),(716,436884902143983641),(727,1148541614803321039),(731,140203236507863),(743,1062977070777794724),(746,1071984270166614182),(754,1004420927289540672),(757,35738289086496),(758,9445795942260043808935),(763,1148545463832068262),(764,9076838540034976899143),(793,1639370194458083372),(798,130307430383788),(802,1648386740300070990),(803,1648378493358686254),(804,1648386740299874350),(814,1144045712428351662),(820,135252682358823),(893,1153061708313116862),(894,125355601207437),(901,1751936540138848260),(902,122058542678163),(903,1769950938648330244),(904,1787965337157812228),(905,77380034159485224383545516),(906,1751958533056086060),(907,1823994134176776196),(908,1842008532686258180),(909,945855437886095507),(912,3252489),(913,3318025),(914,3350793),(917,3318031),(919,3252501),(921,3318037),(922,3350805),(923,2435078316766309433348),(924,69823350923296),(926,3219739),(927,3318043),(928,3318049),(930,3219749),(931,3252517),(932,3285285),(934,3350821),(936,3252519),(937,3285287),(939,1769972931565568044),(940,1787960941393371154),(941,1783483730447679532),(942,1801471740275482642),(943,1819512527466643500),(944,1842030525603495980),(945,32038895664264827462058000),(946,127008492937429),(947,67077122334770),(948,1751932144374407186),(949,134153372082197),(950,1819486138784964626),(951,14352044320389790793794),(952,14499618272979467206722),(953,14794766178158820032578),(957,3350845),(962,3350847),(963,129202415255684),(965,3219781),(966,3252549),(967,3318085),(969,3187015),(971,3252551),(972,3285319),(973,3318087),(975,14942340130748496445506),(976,60480052568102),(977,14610298737421724516418),(978,140200686092433),(979,125908511531156),(980,140203236540585),(981,57181383303245),(984,3318097),(985,3318111),(989,125906430894253),(990,80273342496875),(992,756685010740740136),(993,1026900988382969956),(994,954843394345042004),(999,864771401797632064),(1002,1143994578694602878),(1003,1031448024491663570),(1005,963850593599782998),(1006,1035908187637710950),(1007,684627416702812184),(1009,118761685950662),(1014,1053969319149895852),(1022,125909182128261),(1026,968375086901174407),(1027,1008886589873487968),(1036,1013422626436186257),(1037,125908511531215),(1038,761196308224704647),(1039,7969952820925654245509),(1040,810728206269186100),(1041,59380540940324),(1042,972895730301075622),(1043,1148545463630962895),(1044,1153050160420790432),(1045,140203236368577),(1046,8634035594383917990062),(1047,1148546562941001881),(1051,1031425481885646996),(1062,3984965149811403989012),(1072,3837377668281373466665),(1082,463926291520102436),(1084,2150098844208105591415719610859524),(1086,2150098844208105591415721020260358),(1088,57181383041069),(1089,71637415128356456358346950),(1090,604183654732200676539210301577),(1093,1031448024222597253),(1094,1044962122311188646),(1096,1044962122311188649),(1124,56631359103055),(1125,846777897163497605),(1126,8523595838),(1127,779213455983067284),(1128,17181958379),(1129,1098984424098644121),(1130,1013432525396541492),(1131,1148539965267435730),(1132,1040444),(1133,846776246486589580),(1134,15101255887),(1135,1108016365720871127),(1136,1013428675763445896),(1137,833250047998459944),(1138,495453140528439366),(1139,977380085454241844),(1140,8302025742199402438809),(1141,1148553160883421371),(1142,1013428673683030152),(1143,9445881512302634320044),(1144,119307280056404),(1145,119307280056406),(1146,269902968788186869195566759980),(1147,17114267814),(1148,77380661348778229997387948),(1149,17114267826),(1150,1049444273005002792),(1151,977386682524008512),(1152,101709120864280),(1153,864792295471300672),(1154,127008090284242),(1155,8523726942),(1156,1108009217821393049),(1157,9003024536647971258573),(1158,977386682524106816),(1159,1144033612632408160),(1160,8523726910),(1161,210469755910001258964296187908),(1162,122060287959175),(1163,1026943867390058592),(1164,104463940657294),(1165,1126021967399051474),(1166,9113790554088039424148),(1167,828761847977156744),(1168,101165338624136),(1169,1053948428160475305),(1170,990910679573176468),(1171,9445602263833815359648),(1172,869295893421129864),(1173,564565947730748943468252504199),(1174,140752589652121),(1175,1067481767030931621),(1176,262470492037476332793191841836),(1177,140203773083820),(1178,1107986675349659783),(1179,9002970478057333629075),(1180,557139516457641665558668968084),(1181,118210855846020),(1182,6936804533563641110676),(1183,9445881489759491457177),(1184,140200484733106),(1185,104465954054279),(1186,9445804950009323200717),(1187,140202833617038),(1188,9076856534643485229188),(1189,1148546560189415596),(1190,140202162692249),(1191,118757524668552),(1192,84122639433780),(1193,972878685924491417),(1194,101715093651496),(1195,1040449725717872737),(1196,1053947328648847525),(1197,118761685926023),(1198,1044958823105200264),(1199,14094074003),(1200,1745043),(1201,1040440927678963844),(1202,1071984270166769830),(1203,1071984270166769833),(1204,104465954103465),(1205,14429986997),(1206,6641553030194527731764),(1207,468430992873914404),(1208,123709555400902),(1209,69825498669118),(1210,14161477798),(1211,855771900131041422),(1212,1148541614534819993),(1213,1144045712428294318),(1214,633896030576569881606447734944),(1215,1126021967399051411),(1216,9445602264933326987424),(1217,140754603040993),(1218,118209849475238),(1219,869295894495019144),(1220,118761551667348),(1221,972865490711117969),(1222,70125667413847190085509140),(1223,972878685320454289),(1224,972878685320454277),(1225,9371954918370892693659),(1226,76775054650753708889211022),(1227,1044961022799683748),(1228,274854729019115366590001463342),(1229,743151116342337574),(1230,17614360265099242864697709635766894596),(1231,2474716440625941222134307597991942),(1232,15905800252),(1233,981901280825409620),(1234,262473514794756239832709087236),(1235,126459138875433),(1236,12684574828),(1237,69825498636358),(1238,53331683188753),(1239,9002839869819446263869),(1240,9076897091229387759764),(1241,9224471042172615540923),(1242,71032952146481099150753817),(1243,3837377660034230853670),(1244,9408893424370630099113),(1245,1040492),(1246,90713266470932),(1247,1153050160420815008),(1248,77380034150470326601253037),(1249,77380034159485224383807692),(1250,140204578291884),(1251,35737685065760),(1252,10805075984),(1253,9445746396616225038496),(1254,1153050160420815024),(1255,14026547232),(1256,1941626),(1257,122058542899360),(1258,1548410),(1259,184665178586136593),(1260,8187813941),(1261,314473646127153998484904353836),(1262,1071984268622536753),(1263,8187912261),(1264,7859069664260307075112),(1265,9999917124),(1267,1058445428503257222),(1268,1035953268285317136),(1269,4026966036),(1270,46733606690841),(1271,7084360464602075824153),(1272,4362510356),(1273,468430992873758767),(1274,128655545508014),(1275,864795044452089920),(1276,140202498285778),(1277,9002839869819446468756),(1278,382835108740366361),(1279,8707709976289488437393),(1280,13221142548),(1281,69825297104947),(1282,869298094524989600),(1283,9445881521099734106305),(1284,127008023134361),(1285,9408965512754617868478),(1286,14966071328),(1287,1613909),(1288,1053966021554659518),(1289,1126004373065261210),(1290,745532),(1291,9003056068993060733050),(1292,990898033511268492),(1293,140204243247199),(1294,238708374114467845),(1295,990895282853150867),(1296,7674638263316085088398),(1297,491571),(1298,7674624745369370738828),(1299,8449599696438547349637),(1300,9371909852130196578344),(1301,9224480056518695886995),(1302,113260906021007),(1303,1040437078246555688),(1304,7674606730971398152334),(1305,990912327162527892),(1306,118759605084308),(1307,999887088206897294),(1308,122060287959253),(1309,292766963879641105),(1310,1013411082570825881),(1311,1148555356550946997),(1312,8302025743849005645984),(1313,122058341245070),(1314,1013428676703101064),(1315,1153052362061488304),(1316,7674638264415596716168),(1317,8117414164280642797713),(1318,1148549312122667180),(1319,69826371084375),(1320,1108004270018969747),(1321,118761685827731),(1322,9445881521099733999806),(1323,495453140528439334),(1324,382828510462550021),(1325,1107994922089595015),(1326,314470321470415540720478142508),(1327,70124486732196270763475077),(1328,73751264213560905203613829),(1329,1035943925121351814),(1330,19948161548430509430849540),(1332,9445746394417134690464),(1333,846777897163456665),(1334,77380329122716427379663008),(1335,127008962699430),(1336,1076417492459208774),(1337,1126004373065261234),(1338,1148524020201046182),(1339,1108009218291196117),(1340,9076843046387409870919),(1341,9076843046387410083975),(1342,7969952822025031950489),(1343,604184865318294815096062640276),(1344,968391031027835033),(1345,463926291520200745),(1346,1148541614534877382),(1347,140203236565207),(1348,9445602261634590810272),(1349,1107986675349397639),(1350,127005942497415),(1351,9261364533069014925476),(1352,999903582626250897),(1353,936845490254913671),(1354,8449437547608159715461),(1355,9445881521099733713007),(1356,1108016912322150575),(1357,135252279730351),(1358,1153052360450637933),(1359,127006345199797),(1360,8560329700476370092167),(1361,1148541614534877394),(1362,12349390911),(1363,122058140147872),(1364,1153027619828392096),(1365,1148546560189440172),(1366,8117414159882596286597),(1367,31435871794148946349441060),(1368,604183655912805809705442287764),(1369,17114341557),(1370,8560118009301034016903),(1371,9408947493957793226929),(1372,1040455223477338247),(1373,532369834048249402894339637383),(1374,77379886544978794631266476),(1375,1099005867797004493),(1376,9445881518900173586611),(1377,9076870068535266418886),(1378,12953518246),(1379,9445881518899099844780),(1380,17114267829),(1381,17114243225),(1382,3837386660635610390535),(1383,9408947490106549543078),(1384,129208187412649),(1385,30225949706249592599789572),(1386,140203236565161),(1387,3837138962656105013265),(1388,454896551270432809),(1389,140752589594784),(1390,1747442840008957956),(1391,8634058129426028748932),(1392,59380608049188),(1393,2150190453584585897409895756611588),(1394,752158315597078564),(1395,752191854459879465),(1396,69826370846779),(1397,69825297342490),(1398,7822234720708013883476),(1399,3173137230899041058820),(1400,1148546559988080785),(1401,1107989974488645798),(1402,968371786755506323),(1403,968373436022988947),(1404,14429888659),(1405,1837529677708247086),(1406,382823562190438419),(1407,549499084701474866),(1408,9408947493957323702462),(1409,69825498669088),(1410,1144020419029745680),(1411,77078097870495646521802942),(1412,9408965512754617835710),(1413,1026917481862799460),(1414,21103644601263457654040081686669410348),(1415,1148553160413692070),(1416,105563921317904),(1417,1040453574210543748),(1418,981897982156210240),(1419,1144034165945630846),(1420,936845490254913669),(1421,1148524020469465248),(1422,106115020226720),(1423,135252883783861),(1424,14905446628855839596585),(1425,869298094323663008),(1426,69826371133527),(1427,10805051408),(1428,486445941273698340),(1429,135254830145749),(1430,876604),(1431,1153027619828400288),(1432,14314961665113761153068),(1433,120960709206197),(1434,107),(1435,9408852909568585629841),(1436,3837386691975651647558),(1437,97926090784100853938855945),(1438,118761685901510),(1439,491579),(1440,69827176046639),(1441,696387),(1442,3837386691975785865248),(1443,77379960255384546129690686),(1444,106115490029744),(1445,1098981675319459988),(1446,1148555359436914878),(1447,1153061705292939440),(1448,140200686092464),(1449,743151115872550920),(1450,32039854998555396720312336),(1451,3099395315889445421062),(1452,1098984424568430740),(1453,25389877416323669033009156),(1454,1107989974287269927),(1455,1026940575633997924),(1456,140202632470741),(1457,58830852235300),(1458,954847243642388564),(1459,32038858743756181790359570),(1460,14430150751),(1461,140202632290485),(1462,1837514832556367876),(1463,67076786462779),(1464,3837377684772772552709),(1465,401453),(1466,9445881511203122577584),(1467,486445941273698372),(1468,6778691661),(1469,184724061036560),(1470,532539),(1471,118210252128422),(1472,571992890025566240),(1473,8523702366),(1474,69825297129531),(1475,1108013067185963183),(1476,869295895300309140),(1477,106115020128404),(1478,1153061707843354814),(1479,2990417),(1480,13429779179795774930988),(1481,140203236540631),(1482,1044943978355630216),(1483,572024229395554336),(1484,3837107435808439205893),(1485,9408947491757964665004),(1486,981902380337037398),(1487,25389877416324768745963524),(1488,3837377657284981891077),(1489,108312969494662),(1490,1153027620231151761),(1491,5704917069),(1492,15503909077),(1493,47833453633555),(1494,495452590436589606),(1495,1144020420103487504),(1496,118210453553333),(1497,135254628827351),(1498,7674638256168252850309),(1499,9408708776786176376977),(1500,46731458977801),(1501,128655813984433),(1502,69826035621973),(1503,633902378211985201893505482950),(1504,122408425186410819356295234),(1505,119688342092277903713206338),(1506,1004420928631717972),(1507,74357498236003469619675302),(1508,7674633752568625479820),(1509,8560262142083711697029),(1510,2056300),(1511,35737349496864),(1512,127008492945623),(1513,1108004270019068111),(1514,855787843787800717),(1515,936836693155160113),(1516,1044953874094497927),(1517,70126110225840185393381574),(1518,73752444949314404689027219),(1519,1548396),(1520,1103479775576621203),(1521,1040435979876712614),(1522,292760367078350880),(1523,633902378211985202993084104849),(1524,72241878047170970334658756),(1525,9445881521099733713071),(1526,936844940499099788),(1527,9408965511654300860594),(1528,31435871794158843363450912),(1529,9408911461862038323398),(1530,77077728917604722093457577),(1531,1468220762757849127),(1532,4021840609817492029444),(1533,4021840614765764321341),(1534,468430992672694351),(1535,292766964148019217),(1536,9076653869361316356265),(1537,10773389459995748507652),(1538,1148553160413692102),(1539,55531041660933),(1540,631423777164660349730556444710),(1541,67077457584181),(1542,959375034069352613),(1544,1153045214162182304),(1545,8191282198221545406598),(1546,1035950524204638342),(1547,6198795139782940852264),(1548,15772475569),(1549,14965989446),(1550,756689958543065128),(1551,1148546563343655089),(1552,9445777926760882086064),(1553,104465954103431),(1554,131404995559591),(1555,1153045214564942037),(1556,950343643813716100),(1557,50780529785106249844572200),(1558,14966595681),(1559,1058430035071910020),(1560,631423777164660390964994629766),(1561,8412674663849263308932),(1562,7674638263316085088392),(1563,25390246427772384673071110),(1564,9003002020299101733012),(1565,7859159753297432559764),(1566,9003056068993060610221),(1567,564557484216872358152156381316),(1568,9003074085041173471396),(1569,828750302635237509),(1570,51682885181459),(1571,68010194880076613185478804),(1572,129207046414517),(1573,5704687641),(1574,9445881512302030102712),(1575,15101239489),(1576,8560118005452407775367),(1577,1144006672785416293),(1578,1035925232349929606),(1579,1153051262550024368),(1580,1031425481885761669),(1581,53332421566496),(1582,4362444832),(1583,1153061707440644256),(1584,46733808017433),(1585,311992929976338370547801489474),(1586,15101255873),(1587,30226281779168116763312132),(1588,1153061707239112879),(1589,1153045214564942039),(1590,120960776315013),(1591,123707407409300),(1592,8187977805),(1593,9076870068535266394319),(1594,1148545463832297679),(1595,1013423728363954336),(1596,55529833930793),(1597,1153061709118496990),(1598,69825498636355),(1599,959354691829006472),(1600,70126146975196100158628006),(1601,1071984270166999255),(1602,5839020054),(1603,1153061707440578750),(1604,140200686059686),(1605,959367886438342804),(1606,1031443076219551892),(1607,70126147096801536703266948),(1608,9445881489759491399833),(1609,1148524020200972441),(1610,972878685924434068),(1611,1787985130246430726),(1612,9445746397715535364256),(1613,19949194593122984313012228),(1614,140754602811582),(1615,1013431976714764448),(1616,53332622712857),(1617,118757524668561),(1618,828755250437587089),(1619,9002984002601856114836),(1620,292768063391268881),(1621,8302007727800557535380),(1622,9445881507353825247377),(1623,999917878962151559),(1624,604186074354943536044875022504),(1625,9445804950007913455761),(1626,70729281737446155435212953),(1627,1044953874698895496),(1628,126459138875459),(1629,815244452025278612),(1630,118761685901447),(1631,10773348927599706152964),(1632,15101255815),(1633,972878685320454279),(1634,8302034753247350726816),(1635,15101304899),(1636,1153045214564941984),(1637,184665178586120209),(1638,77380661308244735987212496),(1639,9003002018649833898131),(1640,981897982155816976),(1641,1013428675763445908),(1642,8302025743848535875744),(1643,1153061706366836926),(1644,1071984270166909094),(1645,1013431976714764496),(1646,1013431976446263501),(1647,1108007568822436055),(1648,810740302977540228),(1649,35737685082148),(1650,1153045214564819104),(1651,1058443225721454617),(1652,923334691372802184),(1653,12953395366),(1654,1062977070777794597),(1655,88859885128367218314510342),(1656,1071984270166999238),(1657,127008962560169),(1658,135252279607443),(1659,981897982155882520),(1660,828755250437578897),(1661,140204511707358),(1662,1053966022494265479),(1663,1837524728295251974),(1664,127005942497449),(1665,7600927857560291246223),(1666,8187715629),(1667,7859141737249454194841),(1668,828750302635262097),(1669,32040113311524170941038608),(1670,1013431976379072665),(1671,3557179437),(1672,1148544911525953705),(1673,8187813933),(1674,1108009218291196114),(1675,8781713156154913759408),(1676,9076667380160198467753),(1677,828755250907390100),(1678,77078024065484060171321492),(1679,123709958054086),(1680,9445881518899099844731),(1681,12349464742),(1682,12349464745),(1683,9445881489759491399840),(1684,2576128491667288936085707345477676),(1685,53332622385169),(1686,3468379737510098706453),(1687,1031445275242807444),(1688,1022438075987951764),(1689,262463237744553761983627837444),(1690,972870438983245972),(1691,69825498636320),(1692,572010484829003801),(1693,1153045214430666912),(1694,130857387729065),(1695,572010484829134927),(1696,137451705696443),(1697,436884902009765913),(1698,1071984268623061157),(1699,56631627399206),(1700,1153027620096778400),(1702,19948751844240868136501252),(1703,32038674249289998237229062),(1704,1008926177124515936),(1705,262470492037476332790507159556),(1706,122060287959250),(1707,122060287959187),(1708,135252078354585),(1709,828750302635163781),(1710,116011430297753),(1711,8707908163811694452869),(1712,1098981675319500964),(1713,968361891083747473),(1714,19949194593124084025966596),(1715,119687567288493311217205314),(1716,1648378493358686257),(1717,77078245480485830585467052),(1718,120960574496901),(1719,8117540287063663362181),(1720,9445881521099197178046),(1721,127006546575541),(1722,71032361724549604611366933),(1723,140753260839137),(1724,69825498636350),(1725,884827),(1726,972894629849727129),(1727,1463728156904374316),(1728,9076870067985376362662),(1729,64985666451520366804639794),(1730,129204764188696),(1731,262474119257666047147430658054),(1732,1112492474403037317),(1733,972878685320454291),(1734,140754603163873),(1735,53331682861073),(1736,609138438975003871654756229207),(1737,611611295115500423226699612325),(1738,7969889740290744451206),(1739,123707407409288),(1740,30830486412040401280090116),(1741,127006345150630),(1744,8670766944692776476705),(1745,468429893160902701),(1746,1107989974287294630),(1747,99517145022617),(1748,968375085223280776),(1749,31435797993682745162178613),(1750,9445791439206950969441),(1751,135251876954175),(1752,1112492474403037348),(1753,10773132750418941878293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2749055,get4 s2749055 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2749055 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8860268221040d 0x8ae10380530fc5 0x189411182170b99 0x19de35780370c52) (w 0x21ba3f1c51b0455 0x2b6a4f2c3c11a72 0x20544f288b3033a 0x22ec541885b1866)) (q (w 0x10f41f183f30cea 0xb3c2648221086e 0x81c0298011049a 0xdc12887e31152) (w 0x306446088450782 0x61c21383b893cb 0x14a44598589102a 0x115437089e50a4a))) (q (q (w 0x934167829f08b2 0x81c02883c110de 0x306412880370fc6 0x1ae450d8ce6884f) (w 0x1f8e380898288b3 0x205433a852917b1 0x22cc1d184590dee 0x109c46386b90fc6)) (q (w 0xf0416786270c56 0xdc1038053049a 0x1f62213c2511832 0x358222cc6490ec2) (w 0xd4c1ae885b0d66 0x14a440a81870776 0xf044378217053e 0x10f233ac037084e)))) (q (q (q (w 0x88433a8189139e 0x1fe46a3840304a2 0x88c1e0886f0596 0x19dc45d803703d6) (w 0x19d62138c191182 0x19d445985251489 0x19dc45d8d470806 0xdc11081eb084e)) (q (w 0x109e60c88c104a2 0x2914167892b040d 0x9342d98d470806 0x7ac46083c1089e) (w 0x94460c80370442 0x35d2167c4c5084e 0x355c270885b0b36 0x10843c3821f04a6))) (q (q (w 0x10f41f18053040e 0x184c4458d7712ba 0x115426282cf1176 0x306412880370442) (w 0x173a167c427113a 0x2052227c223042e 0x113c29583f7136a 0x17f442288bb042e)) (q (w 0x230431285fb0c02 0xb3c21380371832 0x21bc14f89c68b37 0x36c418b46758782) (w 0x19d41a9837510b6 0x87c14f83bb0772 0x14ac40a8183042e 0xdc16587f9059e))))) (q (q (q (q (w 0x1c5a33ac3c110de 0x186c3af8d29188a 0xddc1d946779112 0x190c5bc867706ae) (w 0x22744608a57037a 0x83c00f803d084e 0x2114109851f1152 0xb3c2cd829f03d6)) (q (w 0x19d410383c110de 0x19de60c803704a2 0x22ec30989b50b9d 0x4421386250cee) (w 0x6e460c8251040e 0xdc0f58845041e 0x166e2cd8675053e 0xb3c2cd852b1029))) (q (q (w 0x166e3f188c6859f 0x2692167c8b3059e 0x1b1456985e7080e 0x9c06f84630d0e) (w 0x27ac26e86db0dbe 0x7ac444861b06ba 0x16cc60c88c1006e 0x109c44e83c110de)) (q (w 0x21144cd85cc880f 0x18a431282530d62 0x16cc01b81eb053e 0x94c203885a84a7) (w 0x283c22742538c26 0x18941298601108a 0x227460c88c1006e 0x36ac44e4253884e)))) (q (q (q (w 0x22ec2fe85ad084e 0x101e60c88c104a6 0x10e416786791b59 0x884203867587c6) (w 0x22ec6a3840304a2 0xdc0f58c191182 0x36841dd440784a6 0x21bc167829f080e)) (q (w 0x310c4a444078782 0x211411184068cef 0xdc0f5829f136e 0x230412988bb0bfa) (w 0x369c40a44079832 0x21bc1678181030e 0x88433a46798782 0x22ec6a3840304a2))) (q (q (w 0x7ac60c88c104a6 0x227427080370446 0x216c17e80d9084e 0xdc10f8217080e) (w 0xd4c33c83ba8447 0xf04437829f0446 0x247a111c40710b6 0x6040c38815063e)) (q (w 0xdc11083c110de 0x164a213c2511832 0x1d843ec86490dd2 0xeec1dc82870666) (w 0x211410781bd084e 0x186c203885b0446 0x351c52b8483053e 0xf0443782cf0bfa)))))) (q (q (q (q (q (w 0x306446082531176 0x361201bc03703d6 0x1b0c36c4223830e 0xb3e2ae858e84a7) (w 0x189c31586b9140d 0x183433e43c18e06 0x157428788a8880f 0x1fe40c285950aaa)) (q (w 0x19f421484310992 0x189431386810946 0xf0446388b3006e 0x189c34084c510de) (w 0x109e40a80370c4a 0x222430d8bc30b1d 0x13246c787f88863 0x189c01b867f0946))) (q (q (w 0x21bc38388b30c4a 0x171460185c08ceb 0x1f8e16982ee8cf3 0x222e2af86410dd5) (w 0x27f417980e107d1 0x6145a08762923f 0x1c440308a1d1742 0x1e3448f82d305aa)) (q (w 0xf0446388890c36 0x12aa48fc1c110de 0x1ebc2188bc31a56 0x2b343178631123e) (w 0x186c0e08a831046 0x231c361888b1112 0x36c2218c86f0782 0xdd418d8b1f1b26)))) (q (q (q (w 0xdb4015855d119a 0x2114460843110b6 0x184c30c860d1176 0x1c1c45986750bf6) (w 0x21bc1e088c7084e 0x2e7a126c815049a 0xb4c05543c1804e 0x15d428c85a0884f)) (q (w 0x1c543e444318a9a 0x6f415382148ceb 0x15a427e8cee923f 0x61c2cb492b8b5a) (w 0x128c26288b31307 0x189c30c867f136b 0x164a4f2c0370c4a 0x1c240c386b91436))) (q (q (w 0x84a4fec3a70b16 0x186c38b8ae31642 0x15a40638b711112 0x16b40928127123e) (w 0xd7455283b4940f 0x8ac624885b065e 0xbd2115c3a704a2 0x29161ae81c101ca)) (q (w 0xdd466082070631 0x1e1a533c6bf04a2 0x355c48a81a91632 0xb6c53388cd0aaa) (w 0x8ac44e8a4510b6 0x18c3fc80370a3e 0x23044228739140e 0x25843c3422b902a))))) (q (q (q (q (w 0x137a40fc525103e 0x2bf2533c5010236 0x158c3cf876d021e 0x29143468a670ac2) (w 0x108440f889d16f2 0x22a40ce80c1013a 0x15c03187f90456 0x186c22a8739140e)) (q (w 0x1b0c42280371112 0x8ae40a88c10b5a 0x1e1c5228af910b5 0x2c642188cc1113a) (w 0x60c3fc8181006e 0x4742ef82128863 0x1bac1d6850109fe 0x15342d08555119a))) (q (q (w 0x604361889d0a4a 0x47645984311152 0x14041bc810f16cd 0x48a40fc61b119a) (w 0x171244ec10f01ba 0x351a503c1c307ce 0x2a960f88a678812 0x1c442b085630f45)) (q (w 0x186c48f889d103e 0x2ee45228b791112 0x4743468a07154a 0x211411584311152) (w 0x23042d686c31166 0x184c30688bb102a 0x1c0433f88c70bf6 0x27944fe88b3098a)))) (q (q (q (w 0x205401b86250c4e 0x26d4340411d849a 0x47401b86250c4e 0x1a0208ec815049a) (w 0x147c520422b898a 0x10c635d88de849b 0x186e280811909bd 0x205608781110e31)) (q (w 0x207e36383590db1 0xc5a44ec5bf05dd 0x320c46048df863a 0x26d630d8592923f) (w 0x17aa468c8d1118d 0x14942d045eb830e 0x27f61908b2e93cb 0x157446386b91435))) (q (q (w 0x29061ba83b49437 0x1d7a522c6bf14ed 0x4c253bc37906ee 0xc7c2958cc313ce) (w 0x279e08e8199023a 0xf1a56dc5690a05 0x14ac0984afd86da 0x189c383822a96e3)) (q (w 0x2362115c0370c4a 0x279c42d8bb986ba 0x289a4f3c8b310de 0x8ac4f34a278212) (w 0x1534278422b9166 0x22cc115859a93cf 0x16540c487f88457 0x166e11584a30992))))))) (q (q (q (q (q (q (w 0x166c33f48b38d02 0x303e0d18da697b3 0x189431387091165 0x231c2ae858b006e) (w 0x472459c3a70456 0x1a1c2f14c19831a 0x189c30c8bd89867 0x19da5ecc0370c4a)) (q (w 0x340c02882070d7a 0xc8c1c7817d061e 0x4740cb845504a2 0x310e1a988d88cef) (w 0xc8c01b8c49878e 0x4740cb838f023a 0x22ce459886f118e 0xb5428080270e6d))) (q (q (w 0x70454182ef05ea 0x184c46088bb154a 0x189c2cd867f0c1a 0x45c01b88890c4a) (w 0xd741158a1b023a 0x474565885b108a 0x286c5ec886f1166 0x2344381886f0456)) (q (w 0x1122444c8b30dc2 0xa1c2f148b38aae 0x2be43c348d18502 0x4b43fc804d00ea) (w 0x4740c081890446 0xdd41da82238456 0xb6c18f8317062a 0x222445486bf023a)))) (q (q (q (w 0x83c168866897b3 0x1e46d4466985de 0x7ec178878701b2 0xc4c18782d105c6) (w 0x40c0994ce7864a 0x189c384867c9a97 0x8ac2c580370c4a 0x216c0e088bb0c26)) (q (w 0x35d6437884517b2 0x35d433483ad0b25 0xdd444488a90d7e 0x21bc5ec885b0456) (w 0x189c3158b09108a 0xdd444488a90d7e 0x22a435f811d19ce 0xdd45ec885b1112))) (q (q (w 0x16145a6466990de 0x189c3158b0899cf 0x231c5018d828c57 0x1afc08e862b1407) (w 0x1fe40c088891152 0x19a411583b50312 0x18ae4378bd910b6 0x1fe431583a31405)) (q (w 0x8ac1da81810312 0x216c44488a9023a 0x18ae334886f17b2 0x173429184250a25) (w 0x6e40e088bb0ba6 0x474314862505de 0xb4434b88891152 0xc8c5d8831310b6))))) (q (q (q (q (w 0x22a408e86bf1aba 0x19a6422862b1112 0xca401b818115f9 0x280e1158593023a) (w 0x280a57ec3750cd1 0x24a2501c62b06ea 0x252403c82f101b2 0xc3c18981fb05a2)) (q (w 0x222445483750d7e 0x18ac08e8afd065a 0x3252501ca0310b6 0x23344634afd8a46) (w 0x280c31586690722 0x7ec07d89488cd3 0x1afc08e832d061e 0x1e44944a03871e))) (q (q (w 0x1afc18781fb1292 0x280c1c7811d065a 0x18ac33488891152 0xc5411185928c57) (w 0x47435f82db063e 0x358c3fc42238456 0x8ac08e81810312 0x22a4111885a8cd3)) (q (w 0xd7431542239112 0x26f2111c86f0446 0x7ec402822d05a2 0x4740378037064a) (w 0x24a626a895e845b 0xc8c4a4c1911409 0x18ac1a9811d006e 0x148c4a942238446)))) (q (q (q (w 0x328a4dec1910c57 0x24543c380a701f6 0x47422a82510a46 0x88c2aa88891152) (w 0x30640bc817d027a 0x946111855506ea 0x36543348ca90ff1 0x143c3c3807b01f6)) (q (w 0x4742918d57122a 0x88c2aa88891152 0x47407d8c2e88ab 0x280e0c48ca88cd3) (w 0x21bc422825108a9 0x9442aa867684a3 0x3f457e42238446 0x2224454811d0656))) (q (q (w 0x8b433442518446 0x4741928afd01b2 0x216c11188891152 0x286c2cd422384a2) (w 0x230433f8c831152 0x189431388450c02 0x88c2fd80370c52 0x2bf4454422d8456)) (q (w 0x16543c38a1b01de 0x8dc3fc81d90312 0x19fc04284a30992 0x2ad446085fd1176) (w 0x1894313832515a2 0x88c2fd811d006e 0x1c42116c22d0456 0xb3c463425181ce)))))) (q (q (q (q (q (w 0x19fc33e84a30e06 0x17ec01b86250c4e 0x21bc454822b0446 0x180448f4037845a) (w 0x88c2fd86290c4e 0x211419689bc8447 0x21bc01b811d0446 0x4440914037845a)) (q (w 0x12c109411d80ba 0x8ae20680430447 0x140a116c0491ac9 0x1e5c074822b018e) (w 0x2422487a30e6a 0x1b4c1cc83508657 0x27d412a8017027a 0x27404f80a10f82))) (q (q (w 0x85222ac03705b6 0x1204281459b8052 0x1d7a313c5010c4b 0x1c5c140833304be) (w 0xee41dd8213042a 0x18a608c811b0222 0x83c08f8be50399 0x102428146698426)) (q (w 0x137233bc8150e32 0x140a3c3c79107d6 0x10243fcc213007e 0xa4c103484583e2) (w 0xe8c42dc17d00a2 0xeca437c193001a 0x22263b6833b066a 0x12042988b790f45)))) (q (q (q (w 0x38c31485010a06 0x2224346862301ba 0x37407187170e22 0x22a65a185ad108a) (w 0x72434686d51045 0x1c5c6d1874b1112 0x16b408c85690776 0xcfe19f85328393)) (q (w 0x91445dc75d0d19 0x2df43af48c18c46 0x1c5c15082a7118f 0x3c46080dd01c6) (w 0x247e2d680dd01c6 0xf5c1ea820b1a8d 0xb9c2d68aa5123e 0x38c38b88c68417))) (q (q (w 0x101459c48c781ba 0x15ec437499d933a 0x26f6241890690df 0x2b6a502c56309fe) (w 0x26743d14a1b8812 0x267600787111182 0x30424c809d0841 0x22a426f4ab58872)) (q (w 0x82e26f820b05ce 0x1c64281805d0445 0x12041154223902a 0x2b6e2808ad18a06) (w 0x1d3c0fa82430c51 0x46c08882130e1e 0x38c111879d15b6 0x1bea56dcb4301ba))))) (q (q (q (q (w 0x15ec57ec3a30e02 0x35a45744b098c96 0x2ec653b85631673 0x1d6a460c6211181) (w 0x112259cc7d31672 0x2de43b84bd996f2 0x1d8457486470fa2 0x23044634be597b2)) (q (w 0x3740718111001e 0x1d6a60cc2a1054e 0x2f946314c2f96fa 0xeb41d78a15165a) (w 0x12046cc805d024a 0x2de460c85010a06 0xa9c06e80e305ce 0x2b6e5a18adb0542))) (q (q (w 0x306400788c10c51 0x2f9606e80e30222 0x82e26f820b15b5 0x2d0c552891f1151) (w 0x247e5d385969153 0x230456dc5931ace 0x61c0888711001e 0x156c02e8d989833)) (q (w 0x30642808503024a 0x82c4548b43030e 0x137c06e80e305ce 0x1b243b6868c8417) (w 0x21bc4958847170a 0x1c3c38b899d0e9e 0x2de42eb88350222 0x90461748a98b5a)))) (q (q (q (w 0x14c4346876d0476 0x102422487110e2e 0x22a42808503080a 0x20d42d6867716f2) (w 0x153c0b448a99086 0x5043e0808b0026 0x5f40bc80a1027a 0x211c056857b0fca)) (q (w 0x22453b8205050a 0xccc1af83190ebe 0xee41dd837506a6 0xdc0c986bd1086) (w 0x192c3808be6815b 0x24ae01b84c50c1a 0x8142638b191839 0x2f9e1d1800d02f2))) (q (q (w 0x2bc42387e50af6 0x11ec2418485120e 0x64c42084ff19fe 0x3438085ec9953) (w 0x15846bd88470c5a 0xa7c42188350892 0x211c5f387e48bdb 0x11f42448563015e)) (q (w 0x22465485550bda 0x2de4056829f1102 0x1c4438b87290326 0x46408d8111102a) (w 0x22a4420883501b2 0x137c07180dd05b6 0x1b62056c20b05ce 0xeac53b84898c62)))))))) (q (q (q (q (q (q (q (w 0x16ac2f8863f1222 0x1b0c3cf88890d1a 0x24ac30688470ac2 0x1af441e8843106a) (w 0x135c00b45ed8fca 0x20640bb80d70142 0xa7c58c87c1027a 0x60c3f284c70bda)) (q (w 0xf402181250302 0x100c2408b791b32 0x2b428085030aaa 0xb9c41e88a91082) (w 0x20d406e80e301b2 0xdc10582db09be 0x155c38c8bd8815b 0x140428180430ab6))) (q (q (w 0x2b40c38c19024a 0x37410588351086 0x2b617384df01c6 0x37407184811b31) (w 0x1a2419f876c8417 0x2674362868d067f 0x16b45038b790e2e 0x1404088810f05ce)) (q (w 0x1ca66b988c28bdb 0x1ca240cc33b0ed9 0x33f414d47299566 0x169437d8141098e) (w 0x15ec382894702f2 0x1ca2454c037033e 0x9ec0fa4729871e 0x2c52495c211042a)))) (q (q (q (w 0x2f660b489f90122 0x219c2a3854f1629 0x2d2c34a8bd90b22 0x2c44006820313ea) (w 0x21ac3f4887105b6 0x2bc4838729006e 0x11e423d8483090a 0x6f45bc8d990112)) (q (w 0x1d3c393892b0372 0x46408d870f0e16 0x17b426f80d901c6 0x140427f810f0222) (w 0xc6c1874089815a 0x1db419a8a148907 0x267438b85310d1a 0x281c5bc84df01ba))) (q (q (w 0x22417385ad154a 0x17b60258210890b 0x1c9e088805d0a06 0x140c3a7811b1255) (w 0x38c393820b0e1e 0x1da4598420b81ba 0x16e436e868d066a 0x1ca629884dd0b7e)) (q (w 0x16fc3b4c9bb0acd 0x21b43b987b909ba 0x82c0de872916f2 0x1ca617384df01ba) (w 0x84c2638bd70f9d 0x7ac1028a2d027a 0xe8c18c817d02f2 0x140c438811b0326))))) (q (q (q (q (w 0x1ca423c84810ac6 0xb6c26f855510ce 0x2d32394c86b0d7a 0x13741d185bf179a) (w 0x21ac394855d10e2 0x2b426f820b0aaa 0x26ea394c089090a 0x267610584dd0b7e)) (q (w 0x1b7c36b86c706c5 0x6e45c58728940f 0x121426f80d90416 0x6e45c440898112) (w 0xc6c27085c501b2 0x82e1ea83d910be 0x2d62044c0ad0112 0x1dac26f43d986da))) (q (q (w 0x20cc1c78b1f0d1e 0x32044c089015a 0x21bc43840ad85b6 0x118c2c889bb10ce) (w 0x175c63384dd08be 0x7d2242c4ff07ae 0x32fc0e682130472 0xb6c24245919256)) (q (w 0x1d3c38b874b0b22 0xb9c27f83d70e1e 0x2e145908628890b 0x18a608781110e2e) (w 0x8e412f83850761 0x8e665f81cd0476 0x8540f782a7118d 0x121431482390422)))) (q (q (q (w 0x1df43a588c10b22 0x1c3c38b800f0e9e 0x137c07181190236 0x444087808905ce) (w 0x8e627f83d70a02 0xec60dc831b05f9 0xec410a829f1691 0x137c06c811b06da)) (q (w 0x2b4a08dc5010472 0xec6087823987aa 0xec2056c0ad10e1 0x1edc3b444858222) (w 0x118c2cb81110e1e 0x1214220844308be 0x38c08d808909ba 0x121626f811901ba))) (q (q (w 0x16460c9800b193d 0x1c9a242cb430909 0x1d341118719197e 0x3c0e687268e53) (w 0x8f611e88c10e92 0x84436585df0dd9 0x1d2c65f8b21075a 0x97c37383b28bbf)) (q (w 0x22242ee81cd0d1a 0x1d2c2ef8213042a 0x177e24087171b32 0x32fc1d687471671) (w 0x1c9c11582590542 0x120409285df0812 0x8f4394879d0a06 0xed42ed8b6e8bbf)))))) (q (q (q (q (q (w 0x2c8453b86cb15d2 0x177434645db854e 0xee433488890dce 0x1c5c6cc874b0bb6) (w 0x176e2ef805d023e 0x158422484631375 0x110c3c345df90da 0x177c373c5670cd3)) (q (w 0x1efc08d85030902 0x3742428c850e52 0x137417384df01c6 0x12042ed45df8112) (w 0x374642823d0a06 0x140c24086e701c6 0x37464287290f7e 0x121408d85df01c6))) (q (q (w 0x8f6173808909be 0xd8c12f825b0429 0x31c436f825b8d8e 0x176e26e846305ce) (w 0x8aa2efc11f0b2d 0x1d242048727197e 0x1e743ba87770e16 0x177c2ed86e78e52)) (q (w 0x1204436844908be 0x121464287290a06 0x22426f80e301ba 0x46c2ab84dd05ce) (w 0x117c1f545db847a 0x8f42ed81870b2e 0x121464287290f22 0x22426f80e301ba)))) (q (q (q (w 0x2d6211ec4dd05ce 0x1da22edc36d0d62 0xfac2efc44308c6 0x1efc3c885030902) (w 0x13741738c850e52 0x84a3b4c0e301ba 0x96a3b5c211197e 0x165c36b86df023e)) (q (w 0xfac373845f08c6 0x321439487910a06 0x1da426e83a705ce 0x12142818481047a) (w 0x46c26f80e301ba 0x84569411b8112 0x21bc4dd8846847b 0x11042318d990bae))) (q (q (w 0x1e4416d883507d6 0x96e41e84dd09fe 0x2b4c242c4410bbd 0x96c26e88350f7e) (w 0x46440a871115b6 0x22442188350222 0x46c26f80dd01c6 0xcc4101892e84b7)) (q (w 0xb642fa85cb0ba2 0x1a3435e85b10c12 0x102429881291082 0x2b4c3c389a50f12) (w 0x20fc421883507d6 0xdc1f184810806 0xcc641f86b105ce 0x95422a8a430f81))))) (q (q (q (q (w 0x1f94101826f03c2 0x60c2fa85cb0ba2 0x49435e85b10c12 0x19dc01e80431082) (w 0x12143db87bf0e1e 0x100c2aa86b1106a 0x11741f188330a06 0x140441f8331006e)) (q (w 0x37407180890a06 0x137408d825b09be 0x1c6448f84488663 0x61c2ab81250086) (w 0x210c41a88330662 0x120426f80dd01c6 0x46c12d85010a06 0x1ac426f80d907b2))) (q (q (w 0x226044811b107e 0x295208dc8fb10b9 0x1a7c35283a30e02 0x214c314811b10ba) (w 0x39407188591092 0xf5c280832f09be 0x96e08b808909fe 0x2334199828706f5)) (q (w 0x2082198c8d9120e 0x4f41ecc0150026 0x1bec24f854f0a8e 0x15ec4a388a902f2) (w 0xe9c198885d0e0a 0x214c0c88037071e 0x1c3c3be84df01ca 0xf5c2808111021e)))) (q (q (q (w 0x38c26f445589fe 0x22412d8455090b 0x115616a868c84b7 0x1db22efc0e517c9) (w 0x1a3439386298e2e 0x13745be85b50b7e 0x159a373c5311af6 0x1f441538b211762)) (q (w 0x1e7c33b82230f72 0x1b9c22487730ee2 0x2de42ef85030902 0x39442c884b01ba) (w 0xc6415a8a2c8bbf 0x554352849f079a 0x1ae44548a550df6 0x5f42b0885d0e0a))) (q (q (w 0x6ac1c78179027e 0xf620aac0370aaa 0x158c42e88a90a9e 0x4f40aa844908f2) (w 0x20541c781790282 0x6ac42c884b0aaa 0xdbc56342b5806e 0x26742b34115822a)) (q (w 0x11243b986770f72 0xad4281848102aa 0x3742ef884916f2 0x39442988591096) (w 0x1b0c638844882ab 0x137215ac5610ac6 0x120428181110762 0xec642c884b0892))))))) (q (q (q (q (q (q (w 0x19a41d884410acd 0x55439482b50f7e 0x39406e884b10b2 0x121412d808909be) (w 0x96e08c859282ab 0x61c26e85bf140d 0x1743938259024a 0x1c443ba88150446)) (q (w 0x156c6b3876f0892 0x137c06e80e30aae 0x2de442589b510b2 0x6143d287e68447) (w 0x212436f859706a6 0x137422f84631306 0x37411187290892 0x216442e84df01c6))) (q (q (w 0x155c2ae855b1096 0x312c0aa8089136a 0xd6c0e282f482ab 0xec63c2837a8447) (w 0x2240aa8c4b1061 0xf661028d9a8113 0x10d2242c35f0911 0x177e3068489898a)) (q (w 0x3472334c56d19ed 0x1ac407e831f05b6 0xdc424886910e2 0x1c9e0e6820e8dcf) (w 0x32221c9c3230725 0x1e3c1f547298646 0xc7c18047698e96 0x7bc498477586a6)))) (q (q (q (w 0x325c3ad4785880a 0x166e010859a8f4b 0x222619183910625 0xc4a454c2050be9) (w 0x2e62463c0370712 0x9410a492b803a 0x1884346492f803a 0x18342fb49478c46)) (q (w 0x281e151875a933b 0x137427f80270459 0x224116c0090a02 0xd6c17a4a4389be) (w 0x39c4894adb8376 0x1122574c0091227 0x2439b46c98d92 0x131430984349623))) (q (q (w 0x244c26f4b398a56 0x140427f80490012 0x2d2611684de9227 0x1b2e36583330ddd) (w 0x244e04489131485 0x181c32585b117e5 0x222635c88889487 0x2cb205ec79f0179)) (q (w 0xc625c4c86d06ba 0xc8c0984b8b8d72 0xe6e01b839a9733 0x21a2154c2a9140d) (w 0xdc456880f105e 0x9ec5328210905f 0x24388875b0552 0x1f8e1ac87e2940f))))) (q (q (q (q (w 0x245718a07041d 0x2c42532c361140f 0x1b343464b11818e 0x11244f9833f0eb6) (w 0x1c5c38887191b32 0x26a19fc00f1182 0x118c36f409b850a 0x1b3663384dd050b)) (q (w 0x21aa460c6890dad 0xbf25d8c871133a 0x1441034bd78652 0x1a94329864b1716) (w 0x5f435c86f90df6 0x10c2f64bd98746 0x11c01f82108bdb 0x33822f6c5ed0a06))) (q (q (w 0x20bc45e4be58066 0x2f9e1698a06905f 0x2b4a60cc64b1ae1 0xba434486dd08c6) (w 0x37c07382eb0bda 0xbae26f84dd0012 0x321636f84630c65 0x1ad42d8864b1b01)) (q (w 0x1ae41c886f89913 0xd645328d98992f 0x1cdc366850305da 0x143c883eb0882) (w 0x251c06f80e70012 0x1b7a175c4df05d6 0xfac3c787cb0c66 0x17b417681bb01ce)))) (q (q (q (w 0xbac2f682ed050a 0x140a142c08909be 0x112439d84810226 0x39c0048005001e) (w 0xa1426e400f81be 0x1a343188be68227 0x140c6cc85ad1046 0x3c39b84450a62)) (q (w 0x17b426f80e701be 0x44c0e08b7916c6 0x44e48980890012 0xfc02387690ed5) (w 0xa1600084810a06 0x2692175cacb1019 0x17b2366c0270012 0x32c31488370372))) (q (q (w 0x204c4a388b9063e 0x1cee06c8009048a 0x29964018acb10e1 0x2f9e2d886070b95) (w 0x9521c5c0370715 0xdc4be4255806e 0xe2601b838892fb 0x26c23f6c0370fd9)) (q (w 0xdc4e649b1806e 0x1c4e01b8712939b 0xd924fac03713e9 0xdc1b34365806e) (w 0x284601b8a1086cf 0x23ba4e1c0371385 0xdc41448ef806e 0x256601b89589053)))))) (q (q (q (q (q (w 0x2aaa55ec0371579 0xdc4a54aab806e 0x4e01b80129297 0x5a00ac0370029) (w 0xdc55b4017806e 0x2e6e01b8b9a956f 0x2fd2416c0371059 0xdc5dd4bf5806e)) (q (w 0x307e01b8c1e9777 0x2b7a4dfc037137d 0xdc47c4adf806e 0x313601b8c4c91f3) (w 0x2bc2491c0371245 0xdc67e4af1806e 0x9c601b8270993f 0x35aa654c0371969))) (q (q (w 0xdc0fc4cb5806e 0xde01b89b883f3 0x7324dcc12d102d 0xcd43ae4ce184c2) (w 0x1d0c3a481290d1a 0x14c46bd8a1519c2 0x9c0aa8b350d9a 0x44c14285ed000e)) (q (w 0x1a323aec2091226 0xfac06587890252 0x244c366853118ce 0x9c10481550012) (w 0x1cec42c41298eba 0x4a458886248e77 0x9c39d89130eba 0x4a610481550226)))) (q (q (q (w 0x140c023803f0ed5 0xfe2f68cbf0456 0xfc588840d0a05 0x1edc3dc87450f32) (w 0x110c23189bb0ace 0x244c0aa81290882 0xfe01382090226 0x26ba023c6e71005)) (q (w 0x1b7419482d10d62 0x21644a388b910da 0x4a630e86231026 0x21b416886b111a5) (w 0x204c42c89471172 0x21743818bd88c4b 0x1d2465f46dd9092 0x326c39885ed108a))) (q (q (w 0x554004811301d2 0xa7c10746e78412 0x1cc617e83c70372 0xc6c39881eb0905) (w 0x82436e8047071e 0x165c36f818106a6 0x4a4366845f08c6 0x1554089815509ba)) (q (w 0x155c2ae855b01b2 0x2032094c2091226 0x140a36ec197033e 0x110424082851622) (w 0x21743828bd8850b 0x214c400884912da 0x20bc2ed80468e63 0x1c1c41440478e62))))) (q (q (q (q (w 0x1cc636684dc8bb7 0x15842b186c318e2 0x15540898155008e 0x4a406c82091226) (w 0x82408981550c4a 0x214c17588b4808f 0x11e02384de8253 0x8aa175c0131041)) (q (w 0x1d5c3c9822b83de 0x194281871f0e3a 0x17b410782151622 0x140c11582128c4b) (w 0x3a400380c700ca 0x1e4c38a87230e66 0x18940e687430e96 0x1b7c0c4835f075e))) (q (q (w 0x1b3422f84630b2e 0x155c2ad811302aa 0x8245be8b351226 0x8ae26e8027008e) (w 0x1d5c0e681ef041d 0x1d1459086df06be 0x318c3db87b308c6 0x44c489803f0ace)) (q (w 0x2df411581550012 0x82402384dd004e 0x3384150820e8c4b 0x1e1c2ee874d0ec2) (w 0x32c68985030d1a 0x110c2988d7b018e 0x244c01f86250dce 0x9c5be822b0226)))) (q (q (q (w 0xa14104804709ba 0x244c0aa84dd004e 0x318a01fc2090226 0x1dd2115c5030902) (w 0x22e459686b105a2 0xfc4098859128e 0x364104811302aa 0x15840aa8730807f)) (q (w 0x1b0c63889130ac6 0x24ba142c209007e 0x1cec59689110752 0x44c0aa82850c3e) (w 0x137c01f80470412 0x11e314868c807f 0xa164dd82d915fd 0x214c4338b6b1169))) (q (q (w 0x17766d1836285b3 0x18963c28aaf1261 0x177436f85bf0c62 0x361c2d6868d0d8e) (w 0x1c06380cb0a06 0x1124397877b01d2 0x13741f383e51ace 0x24089855b0aae)) (q (w 0xfc104891302aa 0x12043128d868d9b 0x18c42f68d650a06 0x1b6c36f86c70b7e) (w 0x240898913142a 0xf9c5bc820902aa 0x1772312c03f09ba 0x2463145dd8d8e))))))))) (q (q (q (q (q (q (q (q (w 0x1a340658c9a8dcf 0x35ec2df85b50bda 0x1b5a38ec0090a62 0x16e42df87790bba) (w 0x2c4407485ed0e66 0x1b9c2408503018e 0x44c0aa86250e3a 0x2de436682091226)) (q (w 0x16e601f84dd07ce 0x3a42eec0cb0d19 0xad44dd87350b6a 0x13741f385b90d86) (w 0x55400481131226 0x16e626f803f0412 0x8ae00480c70455 0x1b3614182811221))) (q (q (w 0xf2a373c7151661 0x6e45b1472386da 0xc8c07e836d05fa 0x16e4409885910da) (w 0xfc104811302aa 0xa1c50180648b73 0x1c0f78a570426 0xd7c074832b0ec2)) (q (w 0x1894390872f1642 0x11243cf8b7d07ce 0x155c26e84df1ace 0x2408989130ab6) (w 0x82401f8b7902aa 0x12040f687f880cb 0x1ccc3b787151642 0x240748c9b0e5a)))) (q (q (q (w 0x1b0c57f89ba81d3 0x1c7407480cb0456 0x2df431283e706be 0x244c0aa84df09ba) (w 0x82401f8b790226 0x2a6465a406580ca 0xbf4348837113ea 0xb6c18f80fd0606)) (q (w 0x203442988b50d72 0x19603285b881d3 0xc7c0dc835314d5 0x204c42c8b63165a) (w 0x824089815500ca 0x1a2436c403f807e 0x44e1cd86f880cb 0x4c00b80150fb9))) (q (q (w 0xfc04487fe82ab 0x8ae559880283db 0x3741f286770891 0x301c26f84dd1686) (w 0x16e65b5886a8657 0x2ec2312c2db1a21 0x100c2dc8625145e 0xf9422488150a06)) (q (w 0x82c60384dd0656 0x155c2ad8555007e 0x230a105c1ed0456 0xe3c24181fd0656) (w 0x7b4105881710e2 0xf2a105c5570ab6 0xb6c35c8a6d06ca 0x1b74115c705072e))))) (q (q (q (q (w 0x240440188170252 0x121c472448385ce 0x2d0c1f28c630902 0x28bc056462589ba) (w 0xe3c0c887228e3b 0x16e438e83270e0a 0xfc16cc2e705b2 0x1c761d18be28b73)) (q (w 0x16e62aa86250b71 0x18a43aa824103e5 0x23942f184090e2e 0x299c31441f38b5a) (w 0x7cc32482410506 0x137c06586770fb2 0x16b401f868d180e 0x90616489fc83e7))) (q (q (w 0x14c416c82e703e5 0xfc2dc8445088e 0x67c2ed42d98aaa 0xb6445a8871088f) (w 0x82c0f6803f0906 0xb6638189808417 0xb62241c7031899 0x7b41c781910642)) (q (w 0x16e6625880285b3 0x82c16c85db9092 0x2174625881685b3 0x82e10582d90e43) (w 0xfc48085550905 0x4b216cc20b022e 0x364042818d1202 0x20cc105811709be)))) (q (q (q (w 0x26e216cc2d9007e 0x45c26f80d9010a 0x65c01f8847065a 0xb245448abc8907) (w 0x120c43847238e0e 0x82e10582d90907 0xf3c1e8836b0715 0xd941c583ca85b3)) (q (w 0xb6616c82b10576 0x25721b5c7031a4d 0x32521e5c0850c32 0x1ac453f43d18a56) (w 0xb62396c1d70c2a 0x7b419387030322 0xf8c06c872c85b3 0xb6445e84dd09be))) (q (q (w 0xb660f683270416 0x1bec5a8865306cd 0x7b41cb87030592 0xb6616c87210aaa) (w 0x5c175c01505d5 0x1cce31b85cc8e63 0x172a39dc61503a6 0xd9c58d86630cce)) (q (w 0x1bec347869b0ca6 0x15543818397022a 0x20fc26e81a307c6 0xb64105803f108e) (w 0x198c1968c928cc7 0x18dc2e7466785b2 0x24c23a4c61503a6 0x1a2436384631a1e)))))) (q (q (q (q (q (w 0xd9c36d86df04f2 0x21743a48ca906a6 0x155c26e83e30e5a 0xcb408b80090ab6) (w 0x1d5645e82c901b2 0x1d5445a87071399 0xb64331832d0592 0xb6626f86670416)) (q (w 0x1aa43168bdf0609 0xf8c47e85d10b9e 0x20cc0eb80d909ba 0x21a42ed86b1007e) (w 0x176e26f820b05b2 0x20cc01bc3a3006d 0x1be2331c1171202 0x1ae41d188fb0d4a))) (q (q (w 0xf8c3a486628ccf 0x21a401f883309ba 0x1ae41cd8ac68cc7 0x3294618817c8eab) (w 0x1ae440e83a311f6 0xb6433188708ebb 0x159a105c5db0416 0xf1a16cc4410886)) (q (w 0x1f022b3c3891246 0x1d722edc013002e 0x1a3c48e4663831a 0x203c50d88108ebb) (w 0x1de607280050eeb 0x1dee37f866517d1 0x13ec29683e3169a 0x37433b478589b6)))) (q (q (q (w 0x1d7a3ccc80110ae 0x186421f47b398ba 0x6243f080830992 0x13741f189830b2e) (w 0x86c10e843e8f73 0x128c16d839b0622 0xbf43ae81cf0f72 0x137c26e83e301b2)) (q (w 0x136c27d852d03da 0x30044e2421d8b16 0x128c35c87850d4a 0x1ea43bc87988ff3) (w 0x1fe43a487850d42 0xf8c251845f0892 0xe8c3dc86b9004e 0x2d0c2ab855b0aaa))) (q (q (w 0x14b40f684df09ba 0x1de62c584db09f6 0x7dc0fe83470ef5 0x128c1f184fb0622) (w 0x163452086b905b6 0x1de410e87b906a6 0x137c26e80d90aaa 0x136c27d852d03da)) (q (w 0x2df43d9421d8b16 0x163618e81ec868f 0x1e640728775001d 0x15543c286a10f52) (w 0x2692007c6b9004e 0x117c224800f0b66 0x2d0c2ab855b0946 0xe8c0f684dd004e))))) (q (q (q (q (w 0x8742c5858d09be 0x136c0f6852d0f72 0x2b2c007c58b09f6 0x1dd6045803a843b) (w 0x72a10ec21d0415 0xbbc68787470b7e 0x1b6c23186891ace 0x1de6418835d0dbe)) (q (w 0xd1c1dd827d0769 0x1554331434786ba 0x137c013877901b2 0x1dee01f84dd1686) (w 0x1dea3c2c35d0dbd 0x876105800f043a 0x87418f83250ef1 0x9c5a1803f001e))) (q (q (w 0x3e10584df09ba 0x49438c80430a05 0x8760c380dd102a 0x199a3bdc68905dd) (w 0x1632333c00f0aaa 0x2764400458d863e 0x87422f84488f67 0x13740138b431306)) (q (w 0x63465d421d89be 0x199c42388170f73 0x137c06c803f0b1a 0x82c2ad8557043a) (w 0x32940c487fa8ff3 0x199c40b885d068e 0x156c2ab821d01b2 0x137c01387f90ef2)))) (q (q (q (w 0xfc10584dd1686 0x3c35c8d20868f 0x155440b87b30746 0x82c2ad8557043a) (w 0x118c3c2400f8ff2 0x199c1a3885d0f3e 0x1fe43bc800f064a 0x137c26e8b43004e)) (q (w 0x82c01f855b0aae 0x8762958d34801f 0xafc17e827318ad 0x186438088f9039e) (w 0xd1e16d880d102e 0xfac31288fb1185 0x140c40a8d010f22 0x2d0c0078c630902))) (q (q (w 0xb6c26f84dd004e 0x1c0447c46258b1a 0x1b7c1a982fd039e 0xf9423188bd115a) (w 0x7b41aa83470c4a 0x137c06c800f0aaa 0x18962c682db09ba 0x199e01f8acb108d)) (q (w 0xb9c07481cf1295 0xf4408b858d05b6 0x1894333800f0aaa 0x3a626f80d90b1a) (w 0x3c07483d11169 0x199c2c684df01b2 0xebc14440e98c4a 0x10c02281250756))))))) (q (q (q (q (q (q (w 0x1d6c28186450096 0x18a43ac81110fa6 0x2d0c0f985b50d1a 0xb9c26e802716fa) (w 0x137c06e8d130db6 0x11447d88bc808b 0xc0435881ed068e 0x3642c686db06a6)) (q (w 0x4a2022c2db09be 0x11408b866707a2 0x3a422285311af6 0x3c2aa82e70b1a) (w 0x11610584df01b2 0x3a640680e510a5 0x1a243c2835d1139 0x2b3a144c7b31002))) (q (q (w 0x239442b83a303fa 0x3946318481090e 0x2d0c00783e50512 0x7b410584df09ba) (w 0xa2602287210d72 0x17842e7860b1021 0xbbc24084870372 0x1e141ae8c630c5a)) (q (w 0x200440786890d0e 0xf8c5a1800f0f66 0x7b4022820b09ba 0x44456943478512) (w 0x37463184810a06 0x9c5a1800f068e 0xd1e14484df09ba 0x1e6416cc7bf05b1)))) (q (q (q (w 0xb62305c40319e6 0x21543058503102a 0xd1c23187851002 0x9c5a1800f0512) (w 0x11410584df09ba 0x2fd442b428983da 0x2d0c2aa81f3098a 0x3c074872103da)) (q (w 0x3946bd862d088a 0x137c14485310f66 0x1e1a074c0450416 0x21542018cf30f32) (w 0x140c40a878683e7 0x1ecc07280e903e6 0x7b414484430a62 0x137c26e80271686))) (q (q (w 0x1b6a074c0450416 0xa262df81f38ef6 0x20c416cc78506ba 0xb641e88852868f) (w 0x210216cc347064a 0x6e42f085cf0c12 0x318c1778481090e 0x1b6c50a86890d0e)) (q (w 0x1e141ae862d08c6 0xf8c5a18831107e 0x137402280e905b2 0x82c00784df01b2) (w 0x198c42e4347807e 0x137c06c80450aaa 0xd1e0748347064a 0x343c17787690395))))) (q (q (q (q (w 0xd7423186db0d12 0x3a416c83470f0a 0x36426e8027008a 0x3c105803f09be) (w 0x243c04288e0801f 0x14ac1e54045916a 0x82e0c985a481d3 0x215416cc0e5101d)) (q (w 0xf2e30c8c56868f 0x28e12a83a50145 0x327c298c07b0f81 0x182e29585a1025e) (w 0x492312c7051a4d 0xc84312405980b2 0xdae190836a8c8b 0x198e15982bf04a9))) (q (q (w 0x72a118c6190462 0x1c2c2df82610e86 0xbd434480290db2 0x4440878c6105e2) (w 0x19120e5c03f01ca 0x24344a946458356 0x1ac40eb8d608ccf 0xe7c1cc82548e43)) (q (w 0x1da655989028e87 0x9c024861b0e6d 0x13745a184ff0b26 0x186e28084df018e) (w 0x1cde2c683211091 0x2d2230dc00f0c35 0x6346d34779822e 0x1ece32986808f0f)))) (q (q (q (w 0x117c23d87b50955 0x13745a48189000a 0x242c984df0b1e 0x1ed628084ff0092) (w 0x22b23dfc4c90fcd 0x21223fcc85306aa 0xb6c3b446458c8a 0x1da432288528ed3)) (q (w 0x19160f687370c36 0x20cc41881af0455 0x8ae01f88e3107a 0x9c2333c1990ccd) (w 0x199c4334271827a 0x8ac01f88e3181e 0x214a333c61b0c8a 0x199c4b688490c4a))) (q (q (w 0xfc32288e30456 0x27cc1db422b8c36 0x3d408387de876f 0x319c3438c708c4b) (w 0x18fc00d87a10bc6 0x7f437f882110ae 0x23dc1d181eb03f6 0x46c35282e30af6)) (q (w 0x1ae42808111021e 0x2b24425880110a6 0x19160f6861b001e 0x215a333c6c50a65) (w 0x192c42a868d0b5a 0x295437d87490d82 0xf8c3148701158e 0x137c26e8b7d01c6)))))) (q (q (q (q (q (w 0x43c27f804907ae 0x1ae41d185010af6 0x19142c6880110a6 0x7b4115861b001e) (w 0x16042c38d508457 0x3c3bc822a8c8b 0x131430c86828457 0x72e1ae81ca8ed3)) (q (w 0x1de602480e515d1 0x8ac007850109fe 0xb8c680422b89be 0x176e00a85da903b) (w 0x3c40b89b51169 0x85c591482f8456 0x7dc347836505fe 0xe3c675819f11be))) (q (q (w 0x211c190885d05b6 0x205c4178c4b007e 0xbfe11588710456 0xbfe17f822b0905) (w 0xf942d68c5d067d 0xd5445e84dd0392 0x223c06c811901c6 0x217416d8d011186)) (q (w 0x43c08884df108e 0xb6c68088c3080a 0xfc423885d0b1a 0x3c17f850109fe) (w 0x205c28081cb0456 0xbfc115888f001e 0x72616d8d00801f 0x184468086a91121)))) (q (q (q (w 0xc9430d80448397 0x8ac007803f108e 0x1162ae822c801f 0x6bc5b8422b8112) (w 0x7b406c822b107a 0x20cc47184df007e 0x8ae007803f03da 0x114116c55d04b5)) (q (w 0x137c007855d0a02 0x203436e8722808b 0x1d740e788c684b7 0x36416d836d05fa) (w 0x205415a42ff8456 0x19dc0e4886a867f 0x200c15a80dd01c6 0x3c11582ff10be))) (q (q (w 0xf9609f856685ff 0x58a17fc2ff09bd 0x1c1c55e448387ca 0x159e1b3836f0562) (w 0xf1c15d83e502f1 0x21240cf838f0ace 0x11411582ff10a6 0xbfe11587370aaa)) (q (w 0xf1c23982c70131 0xf941c4848302be 0x18645f48768858f 0x1dfc19843e58592) (w 0x96c07183318e22 0x1241eb80c7064e 0x11400784ff0a02 0x11626f822b05fe))))) (q (q (q (q (w 0x237c0fb89f70eb9 0x3644668375061e 0x3c022873709be 0xcc2022c2ff0456) (w 0x38c42585010222 0x11426f880101ba 0x8aa022c00f05fe 0x212212dc0450f0e)) (q (w 0x238c68d42ff8346 0x8ac02282ff007e 0x36426f404584b6 0x7b2022c0450457) (w 0x3c2ae883d18de 0x25540f680fd007e 0x1ed212dc1ed007e 0x31ba044c0450112))) (q (q (w 0x22441e80fd12aa 0x22601f81ed04b6 0x27d43a1868f1801 0x75446583070606) (w 0xcac45741ed85b6 0x16342b185610392 0x3c2ae80890ff2 0x96e007855d101a)) (q (w 0xbfe06e80e30e31 0x38c4d28b7d0509 0x158c2b084df01ba 0x31c428183d7056a) (w 0xa1600786c3008a 0x16d434680cb0ed9 0x9c4d28b7d1376 0x1f7a195c79f0d86)))) (q (q (q (w 0x9460141ed83da 0x20442d685c50b82 0xcac26e4331901e 0x1b0c63885630ac2) (w 0x11ce007804507ae 0x27d40f6875d1269 0x102438c8aa7018a 0x203c40883e70326)) (q (w 0x7241aa82db07ae 0x22423984e1050a 0xf5c15a825b0aaa 0x3162c6800f0a06) (w 0xad4195874d0661 0x158c2b0803f0012 0x3c361804518e2 0xcfc663859083db))) (q (q (w 0x3c2aa81ed01c6 0x3140e4835504b6 0x8ac26f80890b1a 0x1b0c638832a818b) (w 0x3143dc808883db 0x267a044c0c501fa 0x23341bc84df018e 0x1241eb8b850d86)) (q (w 0x3c022850109fe 0xf42044c089018b 0x2064488425b92aa 0x25942d5863f0d1a) (w 0x7f430884031122 0xcfc3cf87990a06 0x212c3618c71056a 0x38c06e85630ac2)))))))) (q (q (q (q (q (q (w 0x138406c825b1002 0x1574429803f1062 0x137a01fc089001e 0x158c01f884b03da) (w 0x22400780450ac2 0x1c1c4df403f818a 0x1d0c4e98254808b 0x3161928a3c8113)) (q (w 0x2d041d941ed8332 0x1160c9804484b7 0x39c34685b51349 0x23644dd84df05d2) (w 0x158401f86c318e2 0x3c26e83d50ac6 0x37c0738d32850b 0x236426f8d050d96))) (q (q (w 0x13fc4838049050e 0x1b0c46681b30a02 0x3e142803f001e 0xfe3ab877d06f5) (w 0x3a0e5c9630395 0xac41b3400f966a 0x1402142c927165e 0xfc421b422d845a)) (q (w 0x98c37342b58972 0x25a2198c2870657 0x24f4163433f8712 0x17ca163c36d1196) (w 0x271451f43d18c9e 0x2f8418043e784aa 0x11ce16f80f5027a 0xbf2035c06b0171)))) (q (q (q (w 0x359a05cc0fd13ea 0xaf403544838e22 0xaf609e817a80d7 0x5a2b3c1850ff5) (w 0x1bfa2c6c5470a9e 0x6ac14245918cb6 0x18d41f785ce850b 0x151c2c682ea8b83)) (q (w 0x96e1bc825a85d7 0x138230dc63f12c9 0x1a6c2e840298052 0x296c1ee465b8d1e) (w 0xe0614083808cef 0x274a33ac6750c65 0xe7c18c439d873a 0x1b9e25d86848dbb))) (q (q (w 0x1a12142c3210509 0x10146a947238c6e 0x100c30d47378812 0xb8452685d48c37) (w 0x284060476d97c6 0xb841e882548f0f 0x1af43a183190d52 0x1ed60418ab48f33)) (q (w 0x8523dcc69f01ad 0x6144eb47f9853e 0x20be0c28cca9033 0x2592422c3890799) (w 0x1ec6ad489d8c9a 0x238e038812c9197 0x23e61fb81e10ba1 0x17ca47ecc531179))))) (q (q (q (q (w 0xcb464849038cb2 0x243e301880e921b 0x244e42a86031061 0x2aa248ec3890fd9) (w 0x104444e4923832e 0x9540fc8902913b 0xc740e441f98d6a 0x192c3268b168393)) (q (w 0x249e15c8a489207 0x31ca49ac56f0025 0x12bc398493d8c9a 0x17fe2ff8b2892a7) (w 0x1fb24b1c6071881 0x60c09347ed8e86 0x16042ed496d80c6 0x267e02e81249303))) (q (q (w 0xa5236ec2030db9 0x6ec17746598cb2 0x26d61d58592935f 0x136236ec6bd0db9) (w 0x26cc1a880d50a82 0xa2c11040d585c2 0xd4607f8b648443 0x28e214bc51f052d)) (q (w 0x184c2e044d98a3a 0x1706306889c8a83 0x23e244ec32518a1 0x1af45c348f98d62) (w 0x24f6306893c9373 0x2f1a4dfc6b91969 0xf5c11e49cd8d76 0xf9e4fa83e6847b)))) (q (q (q (w 0x361a4d2c3d51349 0xc9c16349d387ae 0xf5e1eb8736858f 0x276a08ac3970229) (w 0x87430547379706 0x8f6021823c8c17 0x2472035c18f00d5 0x3bc13849d78646)) (q (w 0xb1e0c882c684e3 0x1a0a08ac7030229 0x10e24edc4af0caa 0x1a9418c49f78826) (w 0x2640b249fd8d32 0x286e038843c8133 0x28e63a18a910111 0xbca51ec14102f1))) (q (q (w 0x13421c4a3f837e 0x18c0c181249493 0x49402b8438949b 0x161c1d2859094cf) (w 0x29ae03a812e8b23 0x269c41f85fd1081 0x20f430088ae94db 0x1ffc300881094ff)) (q (w 0x243e48787fe9513 0x230a116c55d0459 0x3352548c8470c02 0x1aa41894a99895a) (w 0x7f43cc4aa98d36 0x198c4e081f88f33 0x3c2fd8798955f 0x22f42fe88c28f33)))))) (q (q (q (q (q (w 0x21542fe8856957b 0x245e48b88ae958f 0x18fc18c83750de1 0x100c2fa89650d52) (w 0x2b3e2ae86bd1356 0x2042569c5d909fd 0xf82574c80f0bfa 0x2bfe00a80170026)) (q (w 0x7e635482e103f1 0xbca10ec18d0439 0x71c43c4b1185aa 0x1402111c22305ea) (w 0x1040fa48798222 0x69e0d38b2e83eb 0xc62594c03509e1 0xa845c04b2f85a2))) (q (q (w 0x2d8e301884c9663 0x15e45b2c0a102f9 0x16c4304899696e3 0x5f424780c0970f) (w 0xa3412a4bb18142 0xf841ee8890978f 0x2bae2b08aea9123 0xbc209dc73d0275)) (q (w 0x3dc41042d385a6 0x287e07b8a1e97b3 0x34c25f0c0830f0d 0xf6a211c6a70846) (w 0xffc1fc8015002e 0x2fd60fe8ace87ff 0x267a600c1870769 0x1584280499f8222)))) (q (q (q (w 0x303e0c98a989807 0x20722fcc5f909fd 0x17e4378481d864a 0x3cc08188068bf3) (w 0x30c604e80ba8de3 0x124623284910029 0x2bea237c46f09ed 0x81c1874afb8ec2)) (q (w 0xbd416a8b569883 0x5d44c9817c96af 0x1d8a4c9c09f1762 0x15b463d4bb184f6) (w 0x31461cb8c9c989b 0x1412629c01507bd 0x14a450d4c638aaa 0x319e15c82549437))) (q (q (w 0x31ce10a81f5041d 0x3232491c3231245 0x91c3c04c918a52 0x325618f89b09927) (w 0x2a4c3e04c9b820a 0x218264ec18f1632 0x21860e08ad916ae 0x28725abc0690259)) (q (w 0x34fc2ca4ca580c2 0x32d65c188c49953 0x191a654c55d1951 0x274a323c6eb050e) (w 0x12627f85010092 0x32ee29480ff09e1 0x15265fc70b0f11 0x13f45334cc7840a))))) (q (q (q (w 0xae44c94a678806 0x38406d87189997 0x185c1f9843899c3 0x314e0098c5299fb) (w 0x265a67fc09d0fa9 0x1d0c4a14d118c2e 0x11a423285ca9a37 0x21ac2fe886888cb)) (q (w 0x347600983de88d3 0x1a6c55482190631 0x190c3764d218d52 0x67c4194d2786f2) (w 0x34fe34588d09a6b 0x203a6a9c4cf13f1 0x13c21a4d5b81fe 0x67c69d4d61887e))) (w 0x12bc25d80129a77 0x44420485049ac7 0x1acb 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,15089819494550180372486),(4,548888),(5,1777731),(6,17114218662),(7,6980034645),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(20,46731727372293),(21,8412530502476195242009),(24,1044953874766020741),(27,140200081981609),(31,3910998008641085620268),(34,15101075640),(35,302086990703444800586725244932),(36,32040297778966558713430092),(44,144128933447737351),(50,7248248883),(53,95119098388615),(68,122057469034656),(76,544755279439118145865489973380),(77,1216014784571498502),(81,9408839378975272992903),(85,4649056922773817245740),(86,864790645398552640),(88,891803995416363143),(92,828761848916770969),(94,262474119626695511910847709250),(98,123706400833689),(100,155035032051733),(106,5071206585475893846513996392792251),(116,123708212846745),(137,9445881521099733975212),(138,140204243140801),(141,828761299429081140),(142,391835709247488007),(148,1008875592206417944),(155,216060880781411),(157,216060075130907),(161,120408469831827),(167,1148553159339819206),(170,1035947774888738918),(179,1004423675800354956),(181,454892702778335252),(211,1153027619828400273),(216,125359158239381),(217,5704802357),(218,125908847091925),(219,125908376821907),(228,15503630505),(229,127005942423684),(230,10773348927599370608644),(246,15100879001),(249,4026966052),(250,1324114368627269641),(252,9408884439711028183209),(261,1153045214564942032),(270,123706400776340),(272,126455716831369),(273,2150185501824687082370019671310342),(277,1220693),(278,572010484828676117),(280,837762450564874376),(284,3689691126247949647876),(286,3689691127350883926025),(287,127008022667411),(288,140750441750688),(291,1806001728584532012),(294,1013430876867526816),(296,119989023840511190087385094),(297,8523710524),(298,12483674284),(301,572024227247915055),(308,1153052362061512877),(312,999920074293977235),(322,140752589430953),(324,490947889351589941),(330,1071984270167023791),(331,127008694296791),(333,131401304367238),(334,1071953480082833553),(340,14610298719827592028177),(341,17614096561584327188230061121174118446),(343,140200686092337),(346,8302007723402040770693),(350,999903581619511438),(352,932341890627543180),(355,106115020169364),(359,69825498636368),(361,32989308690452),(364,8412399899736201928725),(373,8302030241950336450612),(382,846777897163456660),(383,15089819494548301324294),(387,101167217877125),(391,12752191654),(395,135252682408117),(405,32947139582506186584784942),(408,274855635860936928313903366196),(412,486423947618140204),(414,1098981675319500948),(415,869295894897721513),(418,864795044384964763),(419,8412526029114077519893),(422,9076897086833086128283),(423,311992929939422362203222278210),(424,84122639843412),(426,125906229469332),(434,106115557138606),(435,12953559214),(437,140200685936800),(447,174830805057599),(448,38085074315869460290175015),(449,549494684507324453),(452,12953575596),(453,140200686117036),(457,118760209064072),(461,17114325164),(462,140202632241312),(472,1842007436194955310),(475,257522661737749244834262409248),(480,25389988159855548839403526),(482,125909182619784),(485,1153051262079860905),(488,9076843046387410395302),(489,80273342496835),(491,262474421489161483201370275844),(492,127006345150599),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(498,5192866378962946214104366151377065),(499,140199880671404),(500,1459212463857246212),(501,1459221259950268420),(511,1031444175731146949),(512,119688342114800850189107244),(515,1153052362330136752),(517,1468220762757849094),(518,1468229558850871302),(528,1035945575865442438),(529,9003033546046249164948),(531,38085074311360362433593388),(534,1099008066820260036),(535,1108007568553951385),(536,130857387729111),(547,15101075637),(548,15053020595190753755202),(550,112709740839044),(551,8707894634869595381927),(552,113809252466820),(554,67076786397203),(555,120406322233476),(556,38085258972469627871150124),(557,12953395335),(562,9003056068993060839629),(564,1035953271506542656),(567,73752592523266994969149581),(569,103366442524819),(577,2150175607069896720337864199553028),(578,67076987822125),(580,1044958823105216708),(581,38387453479846891496267846),(584,1076480171736342663),(585,999914030134444192),(595,53331481591825),(600,1071978770998018193),(620,122060220833945),(630,127008693756039),(632,990910679573102740),(636,9261364524272049627284),(647,122060287959238),(650,122060287959247),(664,6198795139782940868648),(672,15369609380),(691,9371594577066535952409),(692,56631627014151),(710,123709890871443),(712,1148555360443424943),(716,436884902143983641),(717,468412297619251205),(727,1148541614803321039),(731,140203236507863),(732,864774697043623989),(736,15503843494),(743,1062977070777794724),(746,1071984270166614182),(749,981897982156013608),(750,67076786135059),(751,1040455223477846212),(754,1004420927289540672),(757,436884902144024601),(758,468422192754098183),(763,1148545463832068262),(764,609136323133165828765366542398),(767,486445391383175204),(773,4564091872698032134110991675965480),(781,1044962118283944007),(786,815235105438089240),(787,5839118358),(788,19949416080169151068422148),(789,968375086297120921),(793,1639370194458083372),(798,130307430383788),(802,1148541065248735328),(803,110621398517228527652814911),(804,1648386740299874350),(812,1148545463832322223),(813,1112516666678870180),(814,1144045712428351662),(817,12483698857),(819,6308978714),(820,77077323039681759478480920),(826,32947139744644019507281964),(827,9076694401757962453124),(828,722988418740655753939327975428),(868,123315119627687931564097602),(869,69825297096763),(870,8523210791),(878,15503605935),(883,1153051262549860528),(888,8265100695865148883040),(893,1153061708313116862),(894,125355601207437),(901,1751936540138848260),(902,122058542678163),(903,1769950938648330244),(904,1787965337157812228),(905,9445804950009255690412),(906,1751958533056086060),(907,1823994134176776196),(908,1842008532686258180),(909,945855437886095507),(910,1148544910921973926),(912,125906699329705),(913,9445777926760881848493),(914,3350793),(915,5922721126019523290836145675747332),(916,140200685912217),(917,3318031),(918,8449491592453157101716),(919,3252501),(920,981897982156111924),(921,9003056068993060544676),(922,3350805),(923,38387896237737305700835372),(924,69823350923296),(925,1099004218327802025),(926,3219739),(927,3318043),(928,3318049),(929,1564844),(930,3219749),(931,3252517),(932,125907236135081),(934,3350821),(936,3252519),(937,3285287),(938,140754602934444),(939,1769972931565568044),(940,1787960941393371154),(941,1783483730447679532),(942,1112492474403037332),(943,1819512527466643500),(944,1842030525603495980),(945,32038895664264827462058000),(946,127008492937429),(947,67077122334770),(948,1153052361591488681),(949,722988418703555085364703068164),(950,77077581330118790996132006),(951,14352044320389790793794),(952,14499618272979467206722),(953,14794766178158820032578),(954,7231862348606625349765),(956,382845004546236437),(957,67623992074276),(962,7248289845),(963,7674777876553801015432),(965,3219781),(966,3252549),(967,3318085),(969,3187015),(971,3252551),(972,1040426083264684117),(973,3318087),(975,14942340130748496445506),(976,60480052568102),(977,14610298737421724516418),(978,32040297616812779986280454),(979,125908511531156),(980,140203236540585),(981,57181383303245),(984,3318097),(985,9445881513400602067119),(986,4706088545150464891001835246321809),(988,1112504567017406611),(989,125906430894253),(990,80273342496875),(991,114911045124112),(992,756685010740740136),(993,1026900988382969956),(994,954843394345042004),(999,864771401797632064),(1002,1143994578694602878),(1003,1031448024491663570),(1005,963850593599782998),(1006,1035908187637710950),(1007,684627416702812184),(1009,3959857188),(1014,15503655084),(1020,797194311400980488),(1022,125909182128261),(1026,968375086901174407),(1027,1008886589873487968),(1034,15089828501747556081668),(1036,436871705521209361),(1037,125908511531215),(1038,127004935659667),(1039,7248240693),(1040,810728206269186100),(1041,59380540940324),(1042,972895730301075622),(1043,1148545463630962895),(1044,140750441848992),(1045,140203236368577),(1046,959367887847833774),(1047,436871705521192977),(1051,1031425481885646996),(1058,9445602263833278513312),(1062,3984965149811403989012),(1069,8486502177488550289568),(1072,257522056647699677509469937670),(1079,1148544363917623464),(1082,463926291520102436),(1084,51682885181447),(1086,2150098844208105591415721020260358),(1088,57181383041069),(1089,71637415128356456358346950),(1090,604183654732200676539210301577),(1092,140200686010521),(1093,572024229798355023),(1094,1044962122311188646),(1096,8560329674633686073476),(1102,1044928033289609351),(1108,9076843046387410583687),(1113,1010191112170186332089059213378),(1117,14757944752002142994450),(1120,884787),(1123,1107991623554711724),(1124,56631359103055),(1125,101165808427141),(1126,8523595838),(1127,779213455983067284),(1128,468430992672546863),(1129,1098984424098644121),(1130,1013432525396541492),(1131,1148539965267435730),(1132,1040444),(1133,846776246486589580),(1134,15101255887),(1135,135252682383529),(1136,1013428675763445896),(1137,828750302635262087),(1138,495453140528439366),(1139,977380085454241844),(1140,8302025742199402438809),(1141,1148553160883421371),(1142,1013428673683030152),(1143,1153061707843354796),(1144,119307280056404),(1145,119307280056406),(1146,269902968788186869195566759980),(1147,17114267814),(1148,1044961022799421573),(1149,17114267826),(1150,1144039660952993897),(1151,977386682524008512),(1152,101709120864280),(1153,1076487319165960318),(1154,127008090284242),(1155,8523726942),(1156,1108009217821393049),(1157,9003024536647971258573),(1158,1153061705292783769),(1159,1026913084218613784),(1160,8523726910),(1161,1026919682362122292),(1162,122060287959175),(1163,1035953273654026336),(1164,104463940657294),(1165,1126021967399051474),(1166,127006546526380),(1167,53332018831392),(1168,101165338624136),(1169,140750441799833),(1170,990910679573176468),(1171,936844940499099784),(1172,14429618323),(1173,468396903785209861),(1174,140752589652121),(1175,468400752277233669),(1176,262470492037476332793191841836),(1177,140203773083820),(1178,1013432525530955909),(1179,9002970478057333629075),(1180,557139516457641665558668968084),(1181,118210855846020),(1182,135255434215631),(1183,9445881489759491457177),(1184,140200484733106),(1185,104465954054279),(1186,9445804950009323200717),(1187,876594),(1188,106115490054320),(1189,140200082030764),(1190,140202162692249),(1191,118757524668552),(1192,84122639433780),(1193,981899631423553588),(1194,101715093651496),(1195,1040449725717872737),(1196,105015844151461),(1197,118761685926023),(1198,1044958823105200264),(1199,14094074003),(1200,1745043),(1201,1099008066954502308),(1202,1071984270166769830),(1203,1071984270166769833),(1204,104465954103465),(1205,14429986997),(1206,292756517445337105),(1207,468430992873914404),(1208,123709555400902),(1209,69825498669118),(1210,14161477798),(1211,855771900131041422),(1212,1148541614534819993),(1213,1144045712428294318),(1214,77379554463061318557016224),(1215,1126021967399051411),(1216,9408843893572164190248),(1217,53331683188761),(1218,118209849475238),(1219,869295894495019144),(1220,118761551667348),(1221,972865490711117969),(1222,70125667413847190085509140),(1223,972878685320454289),(1224,972878685320454277),(1225,5152286701149666042906179533938824),(1226,76775054650753708889211022),(1227,1044961022799683748),(1228,274854729019115366590001463342),(1229,743151116342337574),(1230,140203236311206),(1231,391835709717291015),(1232,15905800252),(1233,981901280825409620),(1234,32040223973969267557703684),(1235,126459138875433),(1236,12684574828),(1237,69825498636358),(1238,53331683188753),(1239,270245118056177705),(1240,1108019661101244564),(1241,9224471042172615540923),(1242,436900845264035901),(1243,3837377660034230853670),(1244,127558852821167),(1245,1040492),(1246,69825297244231),(1247,1148555359906676908),(1248,77380034150470326601253037),(1249,9445804950009255952588),(1250,140204578291884),(1251,35737685065760),(1252,10805075984),(1253,9445746396616225038496),(1254,8560329703775375245478),(1255,14026547232),(1256,1941626),(1257,32040297760945562395926534),(1258,1548410),(1259,127006546428057),(1260,8187813941),(1261,1153049061848645807),(1262,1071984268622536753),(1263,8187912261),(1264,7859069664260307075112),(1265,9999917124),(1266,8302034753247149424800),(1267,1013428677709955220),(1268,1035953268285317136),(1269,4026966036),(1270,46733606690841),(1271,7084360464602075824153),(1272,4362510356),(1273,468430992873758767),(1274,12685058222),(1275,8560226112736332939399),(1276,140202498285778),(1277,9002839869819446468756),(1278,16845881510),(1279,8707709976289488437393),(1280,13221142548),(1281,436884902143926289),(1282,8523538511),(1283,144297005627654915935194551739055584886788),(1284,127008023134361),(1285,9408965512754617868478),(1286,14966071328),(1287,1613909),(1288,123708749963454),(1289,1126004373065261210),(1290,745532),(1291,9003056068993060733050),(1292,990898033511268492),(1293,8560248631284359962759),(1294,238708374114467845),(1295,990909028627644563),(1296,7674638263316085088398),(1297,491571),(1298,7674624745369370738828),(1299,1031445275444158597),(1300,9371909852130196578344),(1301,9224480056518695886995),(1302,113260906021007),(1303,1040437078246555688),(1304,7674606730971398152334),(1305,990912327162527892),(1306,118759605084308),(1307,999887088206897294),(1308,122057334718609),(1309,292766963879641105),(1310,122060489080992),(1311,238718270792957957),(1312,105007723020320),(1313,140203236565190),(1314,123709958054101),(1315,1153052362061488304),(1316,8560226107788530868359),(1317,8117414164280642797713),(1318,292756517445353489),(1319,69826371084375),(1320,1108004270018969747),(1321,118761685827731),(1322,9445881521099733999806),(1323,495453140528439334),(1324,382828510462550021),(1325,1107994922089595015),(1326,314470321470415540720478142508),(1327,70124486732196270763475077),(1328,73751264213560905203613829),(1329,1035943925121351814),(1330,864790642713690136),(1331,574467049602587974962543591449),(1332,9445746394417134690464),(1333,7969714099905478402181),(1334,126459139391593),(1335,127008962699430),(1336,1076417492459208774),(1337,1126004373065261234),(1338,1148524020201046182),(1339,14905541226988472623148),(1340,9076843046387409870919),(1341,9076843046387410083975),(1342,7969952822025031950489),(1343,1035951070872674400),(1344,968391031027835033),(1345,463926291520200745),(1346,1148541614534877382),(1347,140203236565207),(1348,1035920283473354776),(1349,1107986675349397639),(1350,127005942497415),(1351,9261364533069014925476),(1352,1144040760464621673),(1353,936845490254913671),(1354,8449437547608159715461),(1355,9445881521099733713007),(1356,1013430876934627488),(1357,135252279730351),(1358,1153052360450637933),(1359,127006345199797),(1360,8560329700476370092167),(1361,1148541614534877394),(1362,463926292795170823),(1363,122058140147872),(1364,15235268792),(1365,140200082055340),(1366,8117414159882596286597),(1367,42540468468895824029672287251887243433),(1368,604183655912805809705442287764),(1369,17114341557),(1370,4706088545150464891001834642219144),(1371,1148553160883183793),(1372,1040455223477338247),(1373,532369834048249402894339637383),(1374,1144040764491153513),(1375,1099005867797004493),(1376,9445881518900173586611),(1377,9076870068535266418886),(1378,12953518246),(1379,1035953270701236276),(1380,17114267829),(1381,17114243225),(1382,3837386660635610390535),(1383,8560329672983143260247),(1384,807168341448941600426097451030),(1385,499957289911566423),(1386,140203236565161),(1387,3837138962656105013265),(1388,454896551270432809),(1389,292763115857453076),(1390,1747442840008957956),(1391,981902929958592644),(1392,59380608049188),(1393,2150190453584585897409895756611588),(1394,752158315597078564),(1395,752191854459879465),(1396,1035953268822188056),(1397,69825095983130),(1398,7822234720708013883476),(1399,3173137230899041058820),(1400,140199880695953),(1401,1107989974488645798),(1402,968371786755506323),(1403,968373436022988947),(1404,14429888659),(1405,33551602663459632861003820),(1406,140203706294494),(1407,124809201172684),(1408,9408947493957323702462),(1409,69825498669088),(1410,1144020419029745680),(1411,77078097870495646521802942),(1412,17114652897),(1413,1026917481862799460),(1414,21103644601263457654040081686669410348),(1415,1148553160413692070),(1416,29139474219027),(1417,1040453574210543748),(1418,981897982156210240),(1419,1144034165945630846),(1420,936845490254913669),(1421,1148524020469465248),(1422,106115020226720),(1423,135252883783861),(1424,14905446628855839596585),(1425,869298094323663008),(1426,69826371133527),(1427,10805051408),(1428,8117540287062857785477),(1429,135254830145749),(1430,876604),(1431,135252682260531),(1432,571992889958408224),(1433,120960709206197),(1434,107),(1435,9408852909568585629841),(1436,1031448023015129241),(1437,97926090784100853938855945),(1438,118761685901510),(1439,491579),(1440,69827176046639),(1441,696387),(1442,3837386691975785865248),(1443,77379960255384546129690686),(1444,423386199433314328),(1445,1098981675319459988),(1446,1148555359436914878),(1447,1153061705292939440),(1448,140200686092464),(1449,743151115872550920),(1450,32039854998555396720312336),(1451,6789122479188067098759),(1452,1098984424568430740),(1453,25389877416323669033009156),(1454,1107989974287269927),(1455,1026940575633997924),(1456,140202632470741),(1457,486444288650321940),(1458,999912929481719953),(1459,32038858743756181790359570),(1460,14430150751),(1461,140202632290485),(1462,1837514832556367876),(1463,67076786462779),(1464,1013423728363831441),(1465,401453),(1466,9445881511203122577584),(1467,486445941273698372),(1468,6778691661),(1469,184724061036560),(1470,532539),(1471,118210252128422),(1472,571992890025566240),(1473,8523702366),(1474,69825297129531),(1475,127008962683044),(1476,12885778485),(1477,140200484683942),(1478,1153061707843354814),(1479,2990417),(1480,13429779179795774930988),(1481,140203236540631),(1482,1044943978355630216),(1483,572024229395554336),(1484,972883633122779284),(1485,1148553159809441964),(1486,981902380337037398),(1487,25389877416324768745963524),(1488,3837377657284981891077),(1489,108312969494662),(1490,1153027620231151761),(1491,5704917069),(1492,15503909077),(1493,47833453633555),(1494,495452590436589606),(1495,1144020420103487504),(1496,32038895664264827327799312),(1497,135254628827351),(1498,7674638256168252850309),(1499,9408708776786176376977),(1500,8523358261),(1501,12953534641),(1502,69826035621973),(1503,633902378211985201893505482950),(1504,122408425186410819356295234),(1505,119688342092277903713206338),(1506,1004420928631717972),(1507,105015844151468),(1508,7674633752568625479820),(1509,8560262142083711697029),(1510,2056300),(1511,35737349496864),(1512,127008492945623),(1513,1108004270019068111),(1514,855787843787800717),(1515,7121289988698641997972),(1516,7859123705255805616180),(1517,70126110225840185393381574),(1518,73752444949314404689027219),(1519,1548396),(1520,7674777876554405118097),(1521,1040435979876712614),(1522,98967322140813),(1523,1099008066954502340),(1524,72241878047170970334658756),(1525,9445881521099733713071),(1526,936844940499099788),(1527,9408965511654300860594),(1528,31435871794158843363450912),(1529,9408911461862038323398),(1530,8560329674632410701911),(1531,1468220762757849127),(1532,4021840609817492029444),(1533,4021840614765764321341),(1534,468430992672694351),(1535,292766964148019217),(1536,436884902144081945),(1537,69825095983126),(1538,1148553160413692102),(1539,55531041660933),(1540,631423777164660349730556444710),(1541,67077457584181),(1542,959375034069352613),(1543,123709823844559),(1544,1153045214162182304),(1545,8191282198221545406598),(1546,1035950524204638342),(1547,6198795139782940852264),(1548,1153061709118496958),(1549,14965989446),(1550,756689958543065128),(1551,140203236270257),(1552,9445777926760882086064),(1553,104465954103431),(1554,131404995559591),(1555,1153045214564942037),(1556,950343643813716100),(1557,50780529785106249844572200),(1558,14966595681),(1559,1783483730917441580),(1560,7674566190327542120583),(1561,554003234286264358),(1562,7674638263316085088392),(1563,25390246427772384673071110),(1564,9003002020299101733012),(1565,7859159753297432559764),(1566,9003056068993060610221),(1567,564557484216872358152156381316),(1568,8486358059002342211718),(1569,1548415),(1570,51682885181459),(1571,68010194880076613185478804),(1572,7121298997547969544319),(1573,5704687641),(1574,9445881521098727366875),(1575,15101239489),(1576,140754602811585),(1577,981900731069595794),(1578,1035925232349929606),(1579,1153051262550024368),(1580,1031425481885761669),(1581,53332421566496),(1582,4362444832),(1583,1153061707440644256),(1584,46733808017433),(1585,122601385541654),(1586,15101255873),(1587,102266461061265),(1588,1153061707239112879),(1589,1153045214564942039),(1590,120960776315013),(1591,123707407409300),(1592,8187977805),(1593,88859885123836129285840932),(1594,1148545463832297679),(1595,1013423728363954336),(1596,55529833930793),(1597,1153061709118496990),(1598,69825498636355),(1599,959354691829006472),(1600,70126146975196100158628006),(1601,1071984270166999255),(1602,1639365244575252524),(1603,1153061707440578750),(1604,140203236565158),(1605,959367886438342804),(1606,1031443076219551892),(1607,70126147096801536703266948),(1608,1031441426750316692),(1609,1436706559140151340),(1610,1108019660899688596),(1611,1153061709118423233),(1612,9445746397715535364256),(1613,1108019663047401625),(1614,7674638260566366494760),(1615,123709689569415),(1616,53332622712857),(1617,118757524668561),(1618,238713322386694149),(1619,9002984002601856114836),(1620,572010484829118496),(1621,8302007727800557535380),(1622,9445881507353825247377),(1623,999917878962151559),(1624,604186074354943536044875022504),(1625,9445804950007913455761),(1626,17046528094),(1627,1044953874698895496),(1628,126459138875459),(1629,120960574849177),(1630,118761685901447),(1631,1463706163987136516),(1632,15101255815),(1633,972878685320454279),(1634,8302034753247350726816),(1635,1040440375104307335),(1636,1153045214564941984),(1637,628941247698933842577433174152),(1638,77380661308244735987212496),(1639,9003002018649833898131),(1640,981897982155816976),(1641,1013428675763445908),(1642,8302025743848535875744),(1643,1153061706366836926),(1644,1071984270166909094),(1645,1013431976714764496),(1646,1013431976446263501),(1647,1108007568822436055),(1648,15089733919008555704326),(1649,35737685082148),(1650,1153045214564819104),(1651,1148555359436857534),(1652,923334691372802184),(1653,12953395366),(1654,1062977070777794597),(1655,88859885128367218314510342),(1656,1071984270166999238),(1657,127008962560169),(1658,135252279607443),(1659,981897982155882520),(1660,828755250437578897),(1661,140204511707358),(1662,8449568166842102784136),(1663,9371603594714238976126),(1664,127005942497449),(1665,7600927857560291246223),(1666,8187715629),(1667,7859141737249454194841),(1668,828750302635262097),(1669,32040113311524170941038608),(1670,1013431976379072665),(1671,3557179437),(1672,1031448573777354916),(1673,8187813933),(1674,1108009218291196114),(1675,8781713156154913759408),(1676,9076667380160198467753),(1677,101166613864583),(1678,8043730788922128744582),(1679,123709958054086),(1680,124807321821349),(1681,12349464742),(1682,12349464745),(1683,572024229798092847),(1684,2576128491667288936085707345477676),(1685,53332622385169),(1686,3468379737510098706453),(1687,1031445275242807444),(1688,1022438075987951764),(1689,262463237744553761983627837444),(1690,1013402285940146216),(1691,69825498636320),(1692,572010484829003801),(1693,1153045214430666945),(1694,130857387729065),(1695,468430990323638319),(1696,137451705696443),(1697,436884902009765913),(1698,1071984268623061157),(1699,56631627399206),(1700,1153027620096778400),(1701,7969952807728494739589),(1702,19948751844240868136501252),(1703,32038674249289998237229062),(1704,1008926177124515936),(1705,140202498285781),(1706,122060287959250),(1707,122060287959187),(1708,135252078354585),(1709,1026937823028871192),(1710,116011430297753),(1711,8707908163811694452869),(1712,1044953874766004359),(1713,14631444613),(1714,463922444504342535),(1715,119687567288493311217205314),(1718,120960574496901),(1719,8117540287063663362181),(1720,9445881521099197178046),(1724,69825498636350),(1725,884827),(1726,972894629849727129),(1727,1463728156904374316),(1732,1112492474403037317),(1733,972878685320454291),(1734,140754603163873),(1736,609138438975003871654756229207),(1738,7969889740290744451206),(1739,123707407409288),(1745,468429893160902701),(1746,1107989974287294630),(1751,135251876954175),(1753,10773132750418941878293)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2749055 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ea68dcd1b0fa9 0x284a6b4c4950932 0x1af46d24387870e 0x1bfa509c1fd063a) (w 0x270412a4d6b8b0e 0x1b3c36889b90be2 0x192c60f8d710d42 0x8ba6b9c3910e06)) (q (w 0x1ec6a54d75863a 0x35de0c48a3a9a97 0x1886310861f1759 0x1432561c64d1585) (w 0x18b46054bad8d2a 0x15bc2a285a09b03 0x15e424985a09b07 0x361623e84fe8927))) (q (q (w 0x9026c3c2c504a9 0x1a7c53942418e0e 0x1a3c2884d8f8d32 0x366619089689b27) (w 0x325a6cdc0530631 0x103c2864d9d8ada 0xf7a6cfc5710a3e 0x367c48a8d570062)) (q (w 0x1afc28f84ad081e 0x2b7c2ef4d9f8ae2 0x5c009815507b6 0x144a6d0c51f002a) (w 0x1a9c2864da58d7e 0x2eb63478bac8a1b 0x13fa6a9c5491aa5 0x48230dc9070c36)))) (q (q (q (w 0x30ba00ec125003a 0x184c5334c2f98ba 0xb140614da787e6 0x2043f34da98992) (w 0x290c0298c889b57 0x1aec2088ac280a7 0xffc2a584ee9587 0x36c619180449b5b)) (q (w 0x1b7a4d7c361135d 0x36de1a98db58c5a 0x1d5c3be8d390709 0x10402185e6870b) (w 0x2d52020c569024a 0xb8c06b4043854a 0x28ec00c456989aa 0x36e600788649477))) (q (q (w 0xb9c1a989510601 0x36f61708bba9b77 0x173a120c19f0481 0xbc40dc86891b02) (w 0x22426dfc35d05ea 0x7f4119889d00f2 0x341a40ec81d064a 0x153c6624891863e)) (q (w 0x33162408930913b 0x1adc24c849f160d 0x37c128449f82fa 0x304c24c817684a3) (w 0x152c4e54b078a1e 0x304e5e08a769397 0x1782683c5511975 0x168a5fbc5e317ee))))) (q (q (q (q (w 0x147c5514dc18a8a 0x370e1c783189547 0x14844b84dc58d7e 0x37261a987209b8f) (w 0x372e06e80e30e2d 0x13ba6e6c555120d 0x23c0af4dcf8d66 0x2fbe16d8bee9ba3)) (q (w 0x2fca4f3c52713cd 0x1a8436786d1155e 0x1c0463d864b0c1e 0x4941e08126955f) (w 0x30e63598c388783 0x374e07881010fb5 0x1c3a61dc1051875 0x23441db470f81b6))) (q (q (w 0x23445f843b78b5a 0x1b46184bf18b5a 0x288e5118ad89bab 0x12d625a84c1162d) (w 0x335256ccbf11261 0x1bf40a083ff096a 0x42c278816902c6 0x6040c187fb0a9a)) (q (w 0xfcc64787d68dfb 0x33560cf8c108faf 0x2c5a594c0391651 0x25843ea4dd78a92) (w 0x231c17082549bb3 0x256c07b87d4918f 0x21726edc51b099a 0xd46ed4ddd8216)))) (q (q (q (w 0x4a3d3c89f0f4e 0x4a6edc5510a92 0x377e594854b0a8a 0xf8c482896f1185) (w 0xac40b851d1502 0x133427d81b903ce 0x1e9c47e8847117a 0x154458b4a81913e)) (q (w 0x144c2888535092a 0x133459484f50d1e 0x2a0428d80350072 0x15c46c94a81913e) (w 0x133401a8ddf09ea 0x15c46574b298a32 0x151407c8b170faa 0x1acc6e784f50a96))) (q (q (w 0x14642668b2903ce 0x2c4c43a88c29653 0x211c45e81b90aea 0x2ca401c83e30a32) (w 0x227c3d38a81116a 0x230c55e896e8073 0x22f426681b9120a 0x227c3d3851b07c6)) (q (w 0x21d65d48abc8a33 0x1f52482c6b317b9 0x21c407b8321100a 0xbd4179835d05a2) (w 0x6e401a8ddd01b2 0x116201cc89f0072 0x16b42f388e50506 0x100c20d88c308b3)))))) (q (q (q (q (q (w 0x2eb2402c479118a 0x152458b88050b06 0x18c40f983590aa2 0x13d43598ae110ba) (w 0x13340dc803909e2 0x1e9c45e851910ea 0xe644f851b113e 0x1466131825d0775)) (q (w 0x1e9e49b81fb0fa9 0x2522402c5b11119 0xd9a43ac3210592 0xc8443a826b067e) (w 0x21741a981f2867f 0x2ec2b348758372 0x5f42aa848f0b26 0x2c5c09f8255014a))) (q (q (w 0x14ec2a68551116a 0xbc01a815f02d2 0x2ee5f2838903c6 0x20542b3c8b30b25) (w 0x20640c284a7143a 0x11e416087fb00c6 0x15342a888b5162e 0x231446781690a76)) (q (w 0x22ce1328191111e 0x22d41c787070799 0x162249bc847105e 0x2fc29f848f096a) (w 0xe3c04e817d02ea 0x3dc3ea89370ff6 0x99445980d9006a 0x2f9443a81910176)))) (q (q (q (w 0x22ac42e833f108e 0x18c4c987fa8177 0xd9460684f50a4a 0x15c591826b05f6) (w 0x7ac1078211053e 0x2c7c1878a910d3a 0x1acc0dc838f153e 0xbee42380bb0636)) (q (w 0x2a4447e81dd1239 0x18c582433f8636 0x16260c08127096b 0xc3c0f584b50421) (w 0x162406c8b59077a 0x6e442382fb067e 0xbee05d831b0d66 0x25a418783650f4d))) (q (q (w 0xbec0e781d50712 0x227c05d86b30636 0x134448240bb8072 0x311c13586fc85f7) (w 0x346a19fc54d0a4a 0xcf21b2c31d01f2 0x2174359836513aa 0x21740e781d50d12)) (q (w 0x12d61ae81f2877b 0x21c40dc8847077a 0x180c1ae8860877b 0xa0419d8d7e8b13) (w 0x83c1d98ba107d2 0x1c5416b870a8f4f 0x1bf216bc3e90f12 0x300445a86fd8a4a))))) (q (q (q (q (w 0x7945b3812704d6 0x6c0018061004e 0x82444788c505ae 0xe4455889f0bda) (w 0x217405d88710372 0x16cc46287a70542 0x17b42c4868b0b8a 0x22ac05d88710c06)) (q (w 0x2cea001c1b90072 0xebc59083c10f1e 0x31143c98ad083cb 0x18a43c481ef021e) (w 0x83c5d083e905ae 0x1624001835703ca 0xef430185c50bda 0x223c46286310c5e))) (q (q (w 0xe4455889f0372 0xe34580bb10e2 0xd7445a86fd10b9 0xecc2cc83b906a6) (w 0x9ae14080aa83cb 0x231410781e50676 0x2f9a16bc2090372 0x8243578a9107e6)) (q (w 0x311453385028677 0xfcc2648613021e 0x1d6c1ae83af0eb2 0xa843fd8b7d0db6) (w 0x22ac46282d7055a 0x1a2405d88710072 0x18b400188bd0676 0xf1445a42d7913e)))) (q (q (q (w 0x146410a818700ae 0x6e419d82d7054e 0x18b405d8871113e 0x217216bc003117a) (w 0xb5c42381d7096a 0x21c40dc8003117a 0x30e458b40038176 0x230216bc93d0c6a)) (q (w 0x172416b40038006 0x2a4419d86bd0b62 0x23f42e142d7908e 0x9ac0f243bd917a) (w 0x211c0dc88c5041e 0x24f431a8dd684d7 0xcec16b86bd0b62 0x1a1c1de826b1522))) (q (q (w 0x42c19e88470dae 0x1acc1a9835f06ae 0x6e40018ce310ba 0x9ae44f80bb10e2) (w 0xb5e18e8d251059 0x3762135c26b0dbd 0xd4c1d983751286 0x73c0ea8365067a)) (q (w 0x22d21b2c6b3063a 0x36a219fc187067e 0x15c03187fb031e 0x77413688fd042a) (w 0x311a136c1b9108e 0xcec47e43bd8a9a 0xd5c1c2433b908e 0xef428c83bb116a))))))) (q (q (q (q (q (q (w 0x83c14088c5067e 0x211c0f2862d0676 0xd9413683650372 0x2174135810b1156) (w 0x227c0dc800319c6 0xe601c80bb10e2 0x165c2c9847d0955 0x2c6467f80c083cb)) (q (w 0xb5a135c18f12c2 0x1b4135426d85b6 0x25842648b190faa 0x1fec0c7889f053e) (w 0x21c401c8847055a 0x338c42e826d0176 0x21c444f81b90006 0x1c43ea40038176))) (q (q (w 0x85447e81b70073 0x21402b8847055a 0x6e401780810ff6 0x9ae0c682708177) (w 0x2ec07f8529129d 0x2ee44f8003102e 0x9b60b0834502d1 0x68c096821b19d5)) (q (w 0x205c44f832d01fe 0x86e05d88710006 0x78c467813d0071 0xca4645403985ce) (w 0x21c463f803910ba 0x86c05d8003102e 0xc8c0964039913e 0xc40b8039005e)))) (q (q (q (w 0x227a01cc0bb10e2 0xc10dc81701fe 0xc40b81970072 0x337a001c0bb10e2) (w 0x16f445e40398ad6 0x17ec1f182f51b7e 0xd74072800f09c2 0x9c620a85de8177)) (q (w 0x279a16bc54909e5 0xa2c058432981fe 0x2c604e89951326 0x2dd219dc54d13c9) (w 0x61c506433f8e02 0xd9631c86e6868b 0x4a1c2c0711041 0x1cc21decadf081e))) (q (q (w 0xf0629a848f08ce 0x4ba1e2c3f91955 0x12fc39843f981f6 0x153c39845898966) (w 0x339417585a28b7b 0x15ac2c445c594d2 0x16f22e4c5a30b52 0x29a42e285c90ad6)) (q (w 0x155464c456b8356 0x18fc007884f120e 0x16f641886010cf6 0x16f42e2c62d1375) (w 0x16f642b819f098a 0x24441ba89a90799 0x1a0c316863f0d86 0x13142de82c90d0a))))) (q (q (q (q (w 0x15aa2dec707033e 0x16f438388510a3e 0x17262c281148ad7 0x1c4a345cdbd0791) (w 0xdbe1b3836f0c9e 0x1b9e4838a7909fd 0x6446648ce505d5 0x1b9c2aa855d10a6)) (q (w 0x1af46b9893d10ba 0x180442b85b10bf6 0xbae104800f1226 0x21742e4c6b70b91) (w 0x308237ec2eb10a2 0x12942c7470b8976 0x1f243e5876f1782 0xb9406b47938c66))) (q (q (w 0x1abc6d687308f4f 0x21d631a8be68f97 0x13ba459c185024d 0x1afc28b49058aa2) (w 0x2144007884e923b 0x250e2908527126f 0x5e24cac1d91a21 0x273c42949a98322)) (q (w 0x20040c287be939f 0x35523dfc853139e 0x132458349cf8a46 0x21440c68523122a) (w 0x214c1e084a3059e 0x119c2a987bf0a76 0xf0435b842e93cb 0x119c2a985370f7e)))) (q (q (q (w 0x20c21e0c9e510ba 0x212438182eb121a 0x128c26487e7135a 0x279442e83c110a2) (w 0xbae42788530f7e 0xbae17585470b11 0xf063d48bf510b9 0xbaa217c6b91735)) (q (w 0xbae23389530a92 0x49a29bc70318f5 0x8e02f80af0046 0xc62057c63717cd) (w 0x160c39845538532 0x9c4d247a98afe 0x1efe26e84df004f 0x145a486c1911091))) (q (q (w 0x131c65649538d56 0x279603d8c28935b 0x279e1f8809508ed 0x9541cc82e10631) (w 0x29a635f82b9058a 0x29e626486191965 0x29a615c820714d1 0x2b0a540c4d51239)) (q (w 0x191c3774ac38c0e 0x2b460348c308c8f 0x241a51cc18f1471 0x236419986d70662) (w 0x168a198c6c3119a 0x1972175c5a705d6 0x168e33f86850e06 0x33d256fc1870661)))))) (q (q (q (q (q (w 0x104c67e4b058d7e 0x155c3df4b0780e6 0x8ec3658b908f7f 0x14fc1de423b8d86) (w 0xfb42898b2b01ae 0x13cc34b868f09e2 0x241229fc4cd0a36 0x143c34787a907da)) (q (w 0x133428d84170a26 0x14d42a883bc920b 0x3cc29f84d914a6 0x1474482807b1042) (w 0x14fe07f88ec89b3 0x136c476c951129d 0x2f6226cc51d09b2 0x15443d4494f8212))) (q (q (w 0x2c8e2a5873092a3 0x1ea20a3c14715e9 0x1ee24a8c951124a 0x143c1de85110a76) (w 0x133448283f51042 0x364c27947b992a2 0x1ee64a884cd0f72 0x13343dc8d9309e9)) (q (w 0x234437647b992a2 0x329c4a88d9295eb 0x164a3dcc4cd0f72 0xd7c1bd495195be) (w 0x241c14386cb1262 0x1e7c3c186c30dde 0x272e38389ca95bf 0x1ee63dc8905129d)))) (q (q (q (w 0x361a482c5491235 0x246e0458bb517da 0xd9a594c367078d 0x2440b38b2b97da) (w 0x2fa59dc19b129e 0x146c3dc4b59813a 0x2e363818b8c8f73 0x2ddc5f885191261)) (q (w 0x2b664408ad89723 0xe6c4a0821916fd 0x24ce49989be8433 0x1bfa591c5451645) (w 0x331a284c5090a16 0x34ca285c0710832 0x27ce2d689f30082 0x3612387c0e10e1d))) (q (q (w 0x99c5e3447b88f6 0x1a3c5874bad8682 0x12f46ea4b0f8d26 0xc645168174897b) (w 0xfa25dac2e1027e 0x23423b4bc78042 0x1064454408d87f6 0x154c14a43fb8d7a)) (q (w 0x5a14ac6bd0406 0x16c44468497157e 0xc022a9c4d70d62 0xc2616d83410612) (w 0x1734236893d002d 0x2a7c17b83418ba2 0x1ac42d886bd01aa 0x135c26a84d10d46))))) (q (q (q (q (w 0xc242a985f281ab 0x16c435e80d301aa 0xbe41a040d38d62 0x1b4c1a5871b153e) (w 0x1af406986ad069a 0x34e35882db0b62 0x173413980f50609 0x16c4101825503ba)) (q (w 0x35606986b105b6 0xc5412a82f90e65 0x34c35882db052a 0x35635e85b101aa) (w 0x7742e682730609 0xa5412a42f78d62 0x16c406980d505ee 0x16c41fd40d385b6))) (q (q (w 0x81447c83dc81ab 0x16c435e85f30be2 0x172a14ac64b01a6 0xf6c3ea82f78b8a) (w 0x34c35885b101aa 0x34e2d888f9052a 0x22a206ac6b11879 0xea14ac6bd083e)) (q (w 0x18240694309820e 0xd0615080aa81a7 0xd2e35783ff0b95 0xcba1a6cbe508ed) (w 0xffe18c830f05b6 0x176440881fd0c35 0x3c2fd84ff120e 0x15142a585da883f)))) (q (q (q (w 0x4bc4b0853088db 0x135e4f08529031a 0x267441e8acf108d 0x20ec20c860d09da) (w 0x1ffc41c84d71752 0x14c6170895889db 0x214680830f046a 0x154e308881d064a)) (q (w 0x35f230dc6b31935 0x14a46a546ad8a52 0xc6435483fa8e37 0x1af41da83750c1a) (w 0x5cc2a14733840a 0x12440d883d902de 0x10ec35086a90d4e 0xfec50d8965100a))) (q (q (w 0x1c410284190a52 0x604097850b0c1a 0x5be399852900e2 0x5bc0d8c35d11d9) (w 0x2ba0b7c52900e2 0x62057c6af07e6 0x25840978ca300f6 0x2082285c52901fe)) (q (w 0xd740d8896100f6 0xf6c2ef41b18a52 0x62403d83dd100e 0x3fc4b0850b025e) (w 0x5fa399c1810a52 0x1a4c4dc80a71482 0x133c29a853b09ea 0xfd4306843f1ac6)))))))) (q (q (q (q (q (q (q (w 0x35b429481031946 0x29c208843a814f 0x183451d83f500f6 0x6c439989610a52) (w 0x1af426d861b02de 0x2a40ca850a814f 0x29e26d816f014e 0x135a0b7c1fd0aa5)) (q (w 0x29c0b784ed040a 0x24c2053c11709b6 0xed436f827d08c2 0x135e62e8b7d0776) (w 0x1c42195c3330655 0x6a459b44ed933e 0x31ec14689c48a17 0xc8468c453b867e))) (q (q (w 0x1a1c53886fe8aa7 0x97436c47338d82 0x241a12ec35f0766 0x5ea36cc8cd050e) (w 0x1c0c6284805827e 0x19162bd8644911b 0x253a454c5751489 0xb940a3494f8216)) (q (w 0xe361c68d98828f 0x242a0cec19d16e1 0x1b3c6ce490b8a4a 0x1c2e309870a92b3) (w 0x14fa138c51f04e1 0x133c482453f8a4e 0x278635c8d72920b 0x26a224fc587093d)))) (q (q (q (w 0x187419549a9871e 0x286e30f8afa8657 0x10a51dc0db1621 0x30ba021c2ab0486) (w 0x17f40204243966a 0xaae5c18ade8083 0x27ca26bcb3509ad 0x131419f49f38bfa)) (q (w 0x28065008dbe9483 0x291600785fb01ca 0x280600785fb1401 0x1e140f9862d19d9) (w 0x872538c35d07c6 0x3a41f184e101b2 0x2a7e2b18770843b 0x33dc20f8c710a5e))) (q (q (w 0x33cc40984110d86 0x82430287c7103a 0x17ec00485d70b66 0x19a255fc541001e) (w 0x207440b8aaf18ea 0x17ec2d88541157e 0x31c454f4669801e 0x205c40986c3083e)) (q (w 0x158420f481d8012 0x107e10e8817103a 0x107c19f82171911 0x1f1c26285fb0cd2) (w 0x16cc00782090c0a 0x74c3cc42178bae 0xb24190822e883f 0x7f442e80bb10e2))))) (q (q (q (q (w 0x34c00785fb15aa 0x1a3210bc41f042e 0x1b0c4888375165e 0x7f435e8d3d0c7e) (w 0x18143e38137042e 0x175c2d9800f0412 0x18d41a68540826f 0xd361618722842f)) (q (w 0x1b4c1b38145070d 0x137c59a8026828b 0x15842b1802789ba 0x1af43618c710dce) (w 0x16c42d9800f0bf6 0x107e2b08026870f 0x1816326841119e1 0x82a334c3ef10e9))) (q (q (w 0x122105c5470ade 0x2fec26e4799996a 0x1f1e2218a151af6 0x5400983dd1485) (w 0x17ec3028b17002e 0x18161c385b1001e 0x19a4358854f042d 0x4dc262860507de)) (q (w 0x1c043678c4c826f 0x50e17181428c0b 0x205c06c87fd0faa 0x1c1c43880bb1402) (w 0x16c400785fb07f6 0xe1c09b860510ba 0x2eec391481d81a6 0x2ec438814504aa)))) (q (q (q (w 0x151c40e892d102e 0x17ec2d889b9098a 0x4dc302885d001e 0x9a09bc0d3070e) (w 0x173a0a2cc71140a 0x18dc62b8265141e 0x1b3c2b686f90736 0x17ec1c3c7010d72)) (q (w 0xf40a184568e47 0x28144008449000a 0x138463880d906aa 0x14bc40b88130d86) (w 0xf8c1fb80c50012 0x1600787230326 0x3162b78d250111 0xc744808bb91001))) (q (q (w 0x205c0078601018a 0x64c00280e90e92 0x512002c00f0e46 0x1454880c58d86) (w 0x4dc391852f0b66 0x3144614005801e 0x16cc0078723000a 0x1f92002c52f026e)) (q (w 0x18b412943559472 0x14bc062472386a6 0x2b4c48340c58b66 0x217418e87ba903b) (w 0x21c40bc80bb0e86 0x9042b781930282 0x4dc0078a91000a 0x3c2fd8387018a)))))) (q (q (q (q (q (w 0x3161cd8af2800b 0x21aa1c3c2cb17c1 0x5521a6c755069a 0x9a40ee86510a82) (w 0xd3452288570eaa 0x204446187010af6 0x4dc262800f0bf6 0x15042ed4155800a)) (q (w 0x315c32882bf04ca 0x1d54262863704d2 0x21721a6c6010bf6 0x60c05d83bb1b92) (w 0xa7c16487fb10e2 0x1c823ddc76914f2 0x24b605d885d13ea 0x2806496828510e1))) (q (q (w 0xacc32a870b162d 0x18dc15f8c56948b 0x280452287ba94f3 0x18040028847102e) (w 0xd323ddc00f02aa 0x55400287bb0af6 0xc746404005801e 0x24b442e82b303ee)) (q (w 0x211c40b88710176 0x180400287010e0e 0x1600785fb02aa 0x1b0c2d987c70289) (w 0x2ffc1aa4005800a 0x2a420a2c25706be 0x9c63886c312f2 0x2574038842108f2)))) (q (q (q (w 0x13741f180e91672 0x13142fd84fb0f8e 0x1429581370b66 0x31c40134005801e) (w 0x3c1208a6c81d3 0x20c4f44137800a 0x17ec53384390306 0x1404507840314da)) (q (w 0x4dc23484c50a06 0x11220aac00f000a 0x43c40a8629128e 0x188c1228c0b0222) (w 0x91640a84490c3a 0x60c4f482cb0f69 0xf8c01081270326 0x17ec27d80e309c2))) (q (q (w 0x4dc2348a6d098a 0x13721a6c00f000a 0x3c6bd87c70b76 0xc7447d8abc86ab) (w 0x137c1a386c305b6 0x140e5368b7918e2 0x1b045638d810d09 0x1d546c688df057e)) (q (w 0x1c041d186b90af6 0x140c1228a05157a 0x17ec08b8155069a 0xd5465c8a6d098a) (w 0x3c002813708d2 0x4dc10e8ae8826f 0x4de007800514da 0x205a0aac57b155d))))) (q (q (q (q (w 0x8744078155177a 0x55609b8005001e 0x31c410ecbbd004d 0x3c1aa86c3140a) (w 0x100c60d859e848b 0x270c33d888308e2 0x91447e864b0e02 0x136c0aa890f0a56)) (q (w 0x14262800f0bf6 0x307c19f4155826e 0x140e1058902869b 0xdbc0b283490799) (w 0x11d423882550356 0x1da432785030c72 0x3c2fd82c90d0a 0x140e09b8005098a))) (q (q (w 0x18e40d5836f1089 0x9cc6a446238d0a 0x18a4311863c8c53 0x3c2fd8685000a) (w 0xb240c88137098a 0x2ef420f46238e0e 0x1b0c5028c710f32 0x4dc2eb800f06aa)) (q (w 0xa2c2f9441f8dc2 0x18a635a86a1138a 0xcfc314857b18f5 0x3c2fd864b0e02) (w 0x140a19fc137098a 0x217405d88710e0e 0xcfc47e87431426 0x55409b8005001e)))) (q (q (q (w 0x73c6ba433f848a 0x188c43880bb10ba 0x17ec47e82bf03fa 0x55409b8005001e) (w 0x9a2002c33f048a 0xcfc002864b0e02 0x3c2fd84c5026e 0x2ee25984a0800b)) (q (w 0x2f64a380bd0d19 0x1f6422485610c8d 0xfbc6d041378d92 0x175c1388ac3052e) (w 0xf741ef8da4848b 0x25c31c8476852f 0x11de18f8d08867f 0x140e431800510c9))) (q (q (w 0x188e30483f70ba1 0x333a25ec0910979 0xff45f3463981ee 0x1ed62658bc88d93) (w 0x241a240c4811379 0x95223fc47f08fa 0x1cee35482e10e76 0x1eee14082870bd1)) (q (w 0x143c67d8c250019 0x273c29186a30d56 0x63451e48458b0a 0x15bc6e048838b02) (w 0xfe603d83f891fb 0x240e21a846b17b5 0x2572496ca5b14c5 0x1534636497d92fa))))))) (q (q (q (q (q (q (w 0xb6c18e8a60937b 0x280644e83bc93d3 0x283e0a085470a85 0x2f42509c65f0dfd) (w 0x328a522c5850a46 0x1f452f4a5b8a46 0x29860ec823694bf 0x2a4636785810df1)) (q (w 0x29266128a49040d 0x2dd254fc60d0841 0x15246974aaf8e06 0x134c2bf891c957f) (w 0x133c2a288e8959f 0x2b4e2c380b091d3 0x261256fc19516ad 0x17f45bb498585b6))) (q (q (w 0x1426612850895e7 0x2f3a57dc7b9109d 0xf8c5c84b11854e 0x299c2538855158e) (w 0x1c5d580671b4e 0x484092801d01da 0x20c430c884f10b2 0x11f42ab84a316fa)) (q (w 0x61c2cb884b0b26 0x1e39a87250bae 0x18fc42a8ac711c9 0x27f434b86ff0e76) (w 0xe8c41081fb001a 0x13f400d86b912c2 0x1d8413c8007102a 0x3174418884f10b2)))) (q (q (q (w 0x212c2c9855516fa 0xe1a003c5d7030e 0x129c39887e7031e 0x1a841e040ed88ba) (w 0x166442b8375169a 0x3b42248043000e 0x11f42ab84a31aa6 0x2df42c985970aaa)) (q (w 0x213c0c3884b10b2 0x2bec42888310c32 0x20c404288ec800f 0x36ac0d88d7681db) (w 0x213c47388ed00e2 0xc8c0cb86ac824b 0xe1e26289788363 0x6c4424812501d9))) (q (q (w 0x239c1c38853109e 0x100c6a3885481db 0x49621f84370c26 0xe1e13a84750c79) (w 0x149417589cb11a9 0x1c1c6328937033e 0x368c12942eb8bf6 0x157419843c18c62)) (q (w 0x11d62ae86d88663 0x1ab62d68a5d15e9 0x14ea392c3971719 0x181437d858904d2) (w 0x309a29dc7010c96 0x31b43eb46fb8e02 0x263a39ac5250a9a 0x1dbc56e41ad835a))))) (q (q (q (q (w 0x2ed410082548faf 0x319a100c7430632 0x1f421f48e7858a 0x1f45e5497987ee) (w 0x105c0408d94931f 0x2f2a533c50f13fb 0x105c1de88210976 0x143c66f84d513ca)) (q (w 0x355c41044178a22 0x323c017899695bb 0x18cc6bd4b2f8d4e 0x94a3e6c7cd0892) (w 0xcac36d4b378a32 0x233459cc6c31376 0x21742ae8d3908ea 0x2dc63838d3a96af))) (q (q (w 0x1e7c22e89050e61 0x1554120884914ee 0x241c52786ed04ae 0xf4431f864d04aa) (w 0x1a9435482e10baa 0x1b0c35e884b10b2 0x213c0fe860f140a 0x36bc37643d1800a)) (q (w 0x183c35e85f30c7e 0x162419d45d583fa 0x1a843538193141e 0x1cdc2aa83d10baa) (w 0x213c5028855090a 0x1b0c2eb8849000a 0x24142d885d4920b 0xf4612083d10d86)))) (q (q (q (w 0x214c0028b71109d 0x24160478a248bab 0x21542aa84850e6d 0x1b0c0c987350b42) (w 0x212430684c50a4a 0x213c2eb83d10baa 0x15344298a05000a 0x2d5c4298005109e)) (q (w 0x10544b343d190ba 0x37344e645d58c1e 0x7f42ea863f082a 0x1a5c39d45d58c1e) (w 0xf442ea88508e6b 0x29bc42a45d590ba 0x32c40ef89628e6f 0x1a5426a86351042))) (q (q (w 0x2b0c567891d0e62 0x15542d88607052a 0x215439b85ef120e 0x21741e888510c7e) (w 0xcd43ac45d58baa 0x21542ea8430866b 0xcd22eac3d110a2 0x16d426f868d01ba)) (q (w 0x1b6c4a889bb1786 0x21641f1827110a6 0x213c5bc86c31096 0x137442742718f72) (w 0x175442882710f72 0x3432138c85d07a2 0x1b2219ac41b0ae2 0x18d46aa8b130d2a)))))) (q (q (q (q (q (w 0xe419a87310aea 0x1af413888010a42 0x29ec410433590a6 0x23b42a6826b144e) (w 0x181c42785270b62 0xf4613888010d7a 0x3cc35583d91041 0xf143e583750206)) (q (w 0x23542bc856f119a 0x149c42e83d10aaa 0x9c44008005109e 0x3cc10288208207) (w 0xe3c6698991061e 0x21421e8c3230a4e 0x40e42983350206 0xf4419ac0a71091))) (q (q (w 0x214c13888010332 0x24dc2ba8bd087a3 0x40c489894307a2 0x824138880110a6) (w 0x1a9c14a88208207 0x2824306823f07f2 0x24dc1388801031a 0x21442ae86e6852b)) (q (w 0xfec410823f07a3 0x17ec48985b107f2 0x200435e818d052a 0x40c42e820904e2) (w 0x182429183d0852b 0x9c440086bd0b62 0xf4614a810310ba 0xf444898523126d)))) (q (q (q (w 0x8241388801052a 0x81438d8820852b 0xdd4189830f05c6 0x21442ae86bd119a) (w 0x217414a84d90206 0xcd413888010646 0x40e1388801052a 0x20c4138816f1001)) (q (w 0xb8c00641038206 0x320b7c1fd0206 0x7f430883fb0d52 0x1f411842718206) (w 0x5bc138882103a2 0x2e2a0b7c1fd0496 0xe6c0fe861103f2 0x46a0b7c10302de))) (q (q (w 0x192c3708bf30d52 0x40c30683a7065e 0x14ec42941f982de 0x267c28281870aaa) (w 0x36a413642318222 0x1cc404580770aa2 0x25846a9818f1042 0x2d6c4a7896d0fce)) (q (w 0xe9c00789371096 0x5bc41888510c06 0xb8c5ae426d8206 0x1840e188210422) (w 0x2eac118826d0036 0x7e420184110832 0x1af4400832f0c1a 0x20c430183a70206))))) (q (q (q (q (w 0x24da0e1c16f10a2 0x5bc4188603014e 0x306c37f416f8386 0x18344f041c38d46) (w 0x5be081816f1092 0x181438089450e61 0x27144d941f98c96 0x2bc357823184aa)) (q (w 0x9b630486590b62 0x1bfc3df86c118e1 0x213c27f85550ab6 0x100c42981c304da) (w 0x31d43258a4303f2 0x40c35e88590c12 0x5bc42a85b110a2 0x28241a2880082df))) (q (q (w 0x278435388531092 0x16dc3068b930ae6 0x17bc37f41c38206 0x1c0c37e41f98a2e) (w 0x70c0b7426d8dc2 0x299a081c1030746 0x186420b416f8a46 0x21742c28523108a)) (q (w 0x177457141c38d7e 0x344c5be84df0b5a 0x6c42a8831024a 0x184c30c84250d86) (w 0x105c4f288210852 0x215c4258859122a 0x143c0e186bf0206 0x136c49b8d551aae)))) (q (q (q (w 0x49626d89370a46 0x29420e1c0fb14d5 0x6340e1882113fa 0x9c60c485928387) (w 0xa5608182cb14d1 0x5cc095807f1881 0x70c14a80bf0186 0x130c0488bed15a2)) (q (w 0x214c0c682710fce 0x4942aa85750f52 0x136c08189370d7e 0x2ad467c8ba280ff) (w 0xb2c315809d046e 0x2140ca84c91462 0xc4c0b68416824b 0x214435f85230c56))) (q (q (w 0x62439a811b1a6e 0x349442981250fce 0x2b1c418895503da 0x215c03f85fb0c02) (w 0x34e4429407f8206 0x23d44dd4125800a 0x2c0c445891f18ba 0x2b72095c6c3030e)) (q (w 0x131428f8cc112f2 0x214409588530aea 0x20044258859024a 0x17f456385fb00fe) (w 0x40c42b86011062 0x15ec53c8754824b 0x2fe426e416d8e02 0x38c0e1c34f1af6))))))))) (q (q (q (q (q (q (q (q (w 0x317423e84df0f7e 0x61c2c98983123e 0x49442e816d10a6 0x180456385fd1062) (w 0x215c42588590bf6 0x49603f88010206 0x348410c86970b95 0x5b630a85cf0e92)) (q (w 0x212c2d68041008d 0x2b32023c10310ae 0x1d3417f8831039a 0x11c42a87cd02da) (w 0x35ec26e862d07c6 0xd3c07180dd0d8a 0x317423e8b7d09be 0x61c2c98983123e))) (q (q (w 0x40c42b884b10b2 0xe8c007807f1002 0x136c092893710ba 0x29543518aa2808f) (w 0xe8c02388530e02 0x49449b86bf10ba 0x345449b404789b6 0x24b20b6c85309b6)) (q (w 0x7b635586bf065e 0xef430c898f1041 0x40c28381ed1982 0x24dc269858909aa) (w 0x15d40b68d1f09b6 0x1afc03f83a710a6 0x5b626d8125126e 0x2de439c888b15b1)))) (q (q (q (w 0x61c58186c30256 0x212c42c85990257 0x40c42b816d024a 0x7b6023807f1002) (w 0x215c42588590255 0x20040b681250206 0x304a092c04700fe 0x4941dd859306be)) (q (w 0x61c023884b10b2 0x7b403f880102da 0x20040b68187123e 0x64c19d404780fe) (w 0x496466855500ff 0x12f434b833f0401 0x208446a890b07da 0x64c636833b0926))) (q (q (w 0x4941ba854d12c2 0x11c4278525098a 0x23b41fc83848257 0x25840c6884f0a52) (w 0x214469c880102db 0x7b6023884f0f72 0x131448588d50675 0x214c095868f0326)) (q (w 0x4ae023884f03da 0x213a100c5251379 0x2004023816d82da 0x1e841a588548433) (w 0x18fc32f86510cca 0x7ac3528cfb0df2 0xcbc1ff811b1552 0x1ae46a980070412))))) (q (q (q (q (w 0xe9c0818857022e 0x11c427885d0746 0x2834095821910a6 0x1e4298219030e) (w 0x17a210cc4d70b2d 0xee4138c27b04fe 0x153437d42958f76 0x4ac42e8047109e)) (q (w 0x4ac42e857b000e 0x279429f4007800e 0x11c427800709a2 0x1f41978a628257) (w 0xcbc4ba42ff8022 0xbfc4108073009a 0x1c26883a70206 0xbfe0958047109e))) (q (q (w 0xfb442e85af0e61 0xdd421b812509d2 0xe9c19783130cee 0x149409586ab0d3a) (w 0x13444108c9f05fe 0x11c4278007099e 0x4941d1885c8257 0x4ac0fd831906ea)) (q (w 0x1aac34e8821193e 0x213c00384cf09a2 0x213c29289bd008e 0x12ec3984125808e) (w 0x33ec11285870872 0x133c35586a311f6 0x7ec410807d07ea 0x11c427800709a2)))) (q (q (q (w 0x49442981ed10ba 0x351c52b84030c7e 0x20844ca8855158e 0x40c42b81eb03f6) (w 0x213c00384d10d4e 0x3442e412b808e 0x214c00386ab03da 0x46a095c12b024a)) (q (w 0xe9c0b681ed065e 0x4ac02380070d56 0x1b5a003c12510a6 0x33f2023c58f08c2) (w 0x142208dc4c90106 0x1c48641258d4a 0xb342648a928257 0x7b625e8b3a82db))) (q (q (w 0x2c6a112c6b90229 0x325c16186c113aa 0x217435c87031736 0x1c42485550aba) (w 0x89442442ff8256 0x21641984225800e 0x15440f64335800e 0x3b440081850fce)) (q (w 0x1cc4300826d126e 0xdac1128a911062 0x217435c8703111a 0x164c2c784a3066a) (w 0x40c42b84fb05fe 0x4ac0038849071e 0x7b62c2822481db 0x26ec36d86430655)))))) (q (q (q (q (q (w 0x21743618907119a 0x2144081885703da 0x273a0f6c00701da 0x2c6441042259aba) (w 0x4f416684c9013a 0x297217fc1850fce 0x17f42d68bf716de 0x2d545e187930f2e)) (q (w 0x1b0c4dd86db04c6 0x165c5d385590abe 0xdac13688308657 0x200417f832b10ba) (w 0x15540bc817d044a 0x21443dc884f03da 0x215c425885901da 0x1c424838f0206))) (q (q (w 0x1cd418940ed8256 0x1f4530412b871a 0x1c120884883db 0x40c42b86011062) (w 0xf3c110830e844b 0xe3c191852711c2 0x223459185a48443 0x13ec49b87070af6)) (q (w 0x2124112819f098a 0x8960768853000e 0x89442e82eb0b79 0x214c00388490206) (w 0x40c2b5422581da 0x1c42480ed10a6 0x214c003884905d6 0xa14418410381da)))) (q (q (q (w 0x1c42487070dfa 0x894428810315f6 0x19fa003c0ed10a6 0x156c2c740ed8c6a) (w 0x8962868c828207 0x2802120c57b00fd 0x36f4189426d8a3e 0xd32142c323079e)) (q (w 0xf92175c4c50c1a 0x11ec5aa42ff898a 0xcd64958b5a8657 0x2bf21a5c7051359) (w 0x147c112434d8c96 0x3252112c6bb082a 0x1f0a1c2c6950d3a 0x4f412a8b5f15a6))) (q (q (w 0x24640be813f0282 0xf46048808f031e 0x1f0c267834301ad 0x27c04e8b5f04aa) (w 0x2d7a06bc1750142 0x35a1a1cd530b0e 0x63c047808b02b2 0x2d7a06bc09102a2)) (q (w 0x2d7a0a8c56f0af2 0x35a0acc5830afe 0x128206bc08f0e86 0xa6402a80b7816e) (w 0x540be841d0522 0x287c0b187c30282 0x27c06b808b031e 0x5da1f2c09102b2))))) (q (q (q (q (w 0x5641f2841782a6 0xf9604f8091031e 0x302027c04f016d 0xa340278055091a) (w 0x540be82910532 0x287c0b187c30282 0x22c048818f082e 0x2c2027c09f01ae)) (q (w 0x28ca02ac18f051a 0x13414e40b18a92 0x15406040b5816a 0xd0c1f2809f016a) (w 0x2d7c247849b02a2 0x2440c780d70162 0x25843e1404f809e 0x5d2027c08b009e))) (q (q (w 0x13c12a813f0e86 0x2c45af80a1011e 0x13e048818f01ae 0x2740a6818f02e9) (w 0x22c02780f70f86 0x30fa027c08f0e86 0xd1c18d836d058e 0x137c44b405581b2)) (q (w 0x45c02a804f016b 0x23c045804f112e 0x13c6508868809f 0x2440a888ad0aaa) (w 0x63c07e8476809f 0x1c1ae8d0a80ab 0x2a443f88b900aa 0x1f0a02ac8a3115a)))) (q (q (q (w 0x5d41e8813d00d2 0x2440ac8151031e 0x1a6045804f101e 0x1f0c29e80ef0f4d) (w 0x2740b88b5f04aa 0x24404780a1013e 0x13e045804f101e 0x23c027874300d1)) (q (w 0xb940ae8a72809f 0x9543e186d312fe 0x28404f809d16be 0x13c0458091011e) (w 0x1d0c027818f02fa 0xe3c434404f811e 0x1c077880f13da 0x1a607b889701ea))) (q (q (w 0xd4c46c83a31179 0x13c0c7806902be 0x15a402a4069827a 0x154444b89ed101e) (w 0x56c29a858d16be 0x1c05081790aaa 0x4f40ba809f13ea 0x27b44074055831e)) (q (w 0x58407b80ef112e 0x27c4fa800700aa 0x4f4027818f02ea 0x27c0ba405580d2) (w 0x63c02a886906ce 0x2d202ac069027a 0x1540af80d901ee 0x13e027818f027a))))))) (q (q (q (q (q (q (w 0x15600380d310d1 0x122034c2db1121 0x27aa054c55d140a 0xefc1b740b581ca) (w 0x35e2b78a0e816f 0x2fe20a8c359167d 0x56e2df815988c6 0x24920aec03d0471)) (q (w 0x14ac082815f8a96 0xa462098434851b 0x5d214cc0770ee9 0x120a14ec179093a) (w 0x20bc4cf8593018e 0xb1e0c28819094e 0xd92172c68b0625 0x183405b431b8586))) (q (q (w 0x208c06c889902d2 0x20e444b81c116c6 0x20ec5b188a2816f 0x1c1c05b800501ca) (w 0x85c31680b78356 0xc842a7809513ce 0xb9c63283f1098a 0x5544054095808a)) (q (w 0x2a7c15a41559012 0x44295807b12ba 0x1a15ac3f10896 0xad40aa8095088e) (w 0x152c5b8409598ca 0x4a04ac095056b 0x1c1c1c88959190e 0xb4306895c8687)))) (q (q (q (w 0x15146b784f10842 0x149400884c50026 0x1c1c2928cd507ea 0x169c6088934868f) (w 0x312c449436f833e 0x1314383836e87a3 0x22ac002889e86df 0x297c0f6863c87cb)) (q (w 0xc8416486190796 0xa6c40243cb8e0e 0x315c33d8ba51776 0x26ec36d862d06a6) (w 0x1c1c10580130af2 0x67c3618011098a 0xfa422a8cbe87e3 0x2a0c2d68aa513be))) (q (q (w 0x184c30688971132 0xf44002883907e2 0xe3c0cf8829000e 0xf94361800b0796) (w 0xd1c1b7852b02aa 0x6c63280950686 0xb0c04440958e0e 0x1b6c1a983cd056e)) (q (w 0x67c1c789a30af2 0xf421a1c7070416 0x20a40038343000a 0x1c1c1f2819f0d86) (w 0x36c40aa4343898a 0x144d143438686 0x25646438347973a 0xd0e38383430722))))) (q (q (q (q (w 0xd2e08b834b010d 0xd2c67b81af0509 0xf6c1ee82ff086e 0x321c00a801705d6) (w 0x1c1c35c839112b2 0x6bc11042eb898a 0x27545d241af8e0e 0xbfc0d78087071e)) (q (w 0xf6c1ee85df086e 0x5458b80170d86 0x149417584c50e0e 0x8864148006835f) (w 0xbae29287071821 0xbaa17fc04d061d 0x6be1a181af033e 0xd0c0d7854516e1))) (q (q (w 0xf6c21a41af812a 0xe41de8015002e 0xbae35f851f1b3e 0x57a0d7cc65035d) (w 0x1444c415f8a4a 0x2dac0034343914a 0xdbe19089868697 0x1da418d80370cb9)) (q (w 0xb2430c81cb071a 0xde22587070642 0x1a043168387016d 0x1141e683670ca6) (w 0x2acc00381ab0a9e 0x1c1c38584c50722 0xb0c4eb8206816f 0x330c49183cf061e)))) (q (q (q (w 0xdc383852b0646 0xf920d5c19f071e 0x1c1c05b83cd1886 0xd9c6c78bb4816f) (w 0x2dc15b82cd1776 0xe3c0cf81ab02aa 0x319415a844b006e 0x1a01bc095035e)) (q (w 0xb0c1e3409592d6 0x2de191838f0fda 0xbd20d5c61b000d 0xd8412981af84c2) (w 0x8b611684de8397 0x11842558b8f0c65 0x2eec6c78b1e84c3 0xad40c88b1c856b))) (q (q (w 0xad6003838f06da 0x208c4b78463178d 0x11d401f88cc8637 0x37411c438d8aba) (w 0xf2e2c08a3c8473 0x88a1e8c1c115c1 0xd7c3b043f1807a 0xae015800687eb)) (q (w 0x105e2a785470025 0x5a220ec4c512f9 0x27b4015442593ea 0x111e08589b08853) (w 0x1f5223bc10715d9 0x1402241c07700da 0x133c16b448d8aae 0x123e0ca8ad085af)))))) (q (q (q (q (q (w 0x5ea24dca7b1541 0x37420bdc09f074a 0x4f40bd83e713ea 0x327c68e417b81ea) (w 0x10ea1d2c4b9095a 0x228a24ec41914f6 0xdb400344ad8aea 0x272c60885da86db)) (q (w 0x12e61d38d3511fa 0x274226cc585108d 0x13a637a86810d82 0x176c3e0813d0539) (w 0x4bc4c483f900e2 0x9a282c0ff0a52 0x141e63886d70b76 0x305a284c5871301))) (q (q (w 0x222409688cb05c6 0x1ffc480850d8346 0x137c06c82b51896 0x3fc286453b874e) (w 0x20e41d387ff1202 0x2eec5a8450d8a76 0x14fe2c38b648a7b 0x1f945d280911655)) (q (w 0x164c2c781850946 0x45444685550bb6 0x14346a981910e06 0x1ae41c8853b1072) (w 0x15dc236450d908e 0x20e229dc5a70b52 0x149429d4569800a 0x1462f883a8a77)))) (q (q (q (w 0x14ee262853b1072 0x14ea2b5c6370b45 0x143441e87051a6a 0x12e2286c3a7108e) (w 0x20ec20f88390a4a 0x107e63287070a1a 0x20e426f80e50569 0x9522c4c7ff0a77)) (q (w 0x29b20a3ca37028e 0x16262c4881b0eca 0x32745108655028d 0x1f9416680a10962) (w 0x12bc20f883d030a 0xaf464e4147881e 0x6143f282cd0142 0x23341ba85930302))) (q (q (w 0x1b843ff85891452 0x12bc286841f107a 0xdd40cb8504857b 0xaf42298839119a) (w 0x20f428686e11452 0xd5410e44b1883e 0x12c410ec6c318e2 0x12c623c850d1076)) (q (w 0xaf425885230a29 0x3272258c583057b 0x1f9414e82cd027a 0x164c1ba8181030a) (w 0xaf42aa84af119a 0x145620f883d0a1a 0x2334282c3750a09 0x65c28688390b13))))) (q (q (q (q (w 0x20ec28a87ff043a 0x143415e85550962 0x2cf215ec47908a6 0x20ec258c40f0a46) (w 0x2cf228ac2bd001e 0x28a42c4440f881e 0x20e42948197081e 0x107c41e86e10a2a)) (q (w 0x1f8a207c4530a1a 0x1c6415a823b038e 0x1df43e48d6506f6 0x1dc43b784491332) (w 0x31141d38843106a 0x15743618047119a 0x8ee2868475164a 0x341446c83370719))) (q (q (w 0x1b0c11d833115d6 0x8ee28683a71086 0x1ab442087650a75 0x11842ac88f51262) (w 0x6440a385970b26 0x160c421883506b2 0x1b0c23c823b1076 0xaf446c89bb04c6)) (q (w 0x20f420787ff0a1a 0x146c2874147883e 0x51e0a382b48477 0x143215ec60d19b1) (w 0x32426f4331919a 0x1d7c498873f0cce 0x1b6c02386cb04c6 0x20d419886e51376)))) (q (q (q (w 0x190420f883d1086 0xad2064c50d0c86 0x156441a8a5d06b2 0x26ec37186db04c6) (w 0x5044d443318a1a 0x1554198845d0bb6 0x107c41e80c9028e 0x282462587fe8193)) (q (w 0x18fc2f886a7056a 0x210435d84150c1a 0x312c1b140c98192 0x98c4ef87730eee) (w 0x30740bc433198c2 0x1ffc29183f9122a 0xccc1ba82b50662 0x24442aa855f0ab2))) (q (q (w 0x1b0c4dd89070db6 0x210c41a80c90322 0x143420f883d074e 0x26ac240821c8193) (w 0x20f4064883b001e 0x24c2064c50d083e 0x28a423a80470d96 0x1b8442188351076)) (q (w 0x1b0c36b86db04c6 0x329c2ed421d8a1a 0x253c0c880b10d66 0x2fdc52e8359000e) (w 0x24544208a6d0b5a 0x1e5415585550eca 0x20d447a87710b66 0xd4c0a3850d1086)))))))) (q (q (q (q (q (q (q (w 0x146c26684fb04c6 0x6d2058c0c91072 0x18bc2ed883f0a92 0x51c10e80b108ba) (w 0x1b5c36d80c91072 0x1434361841f107a 0x61468387fe8163 0xfb43ab87ad16f6)) (q (w 0x164c2c786cb050e 0x15644b985db120e 0x20e40a388430a5e 0x1b5c36d82630192) (w 0x1434361841f107a 0x11fc2af858e828f 0x107c41e81470162 0x3c41d40b18a1a))) (q (q (w 0x2cdc53b41479072 0x87650a84d6836b 0x6245d388c916a9 0x20d405883551066) (w 0x183452042ab9086 0xcde08580068663 0x20ea1b1c83306ba 0x3f4003438d800a)) (q (w 0x5fc0a5817c81fb 0x103e2c185da8297 0x109216fc2df000d 0x2743e0410b8216) (w 0x99c1398a21011a 0x4f409f836706e6 0x236048816102d2 0x4fc0b28bad02e9)))) (q (q (q (w 0x1f0404e80bf11ce 0x2fb4046810901ee 0x1a44547408d8122 0xdce1d18a9084cf) (w 0x1dea09dc13b0e3d 0x14641dd8c0b04b2 0x274510425986b6 0xdc61b8800686b7)) (q (w 0x1a0edc1db000d 0x234c00341cf839e 0xc0e1818006883f 0x1a183c307000d) (w 0xc040034317862e 0x41608280068603 0x1a182c305000d 0x236c00342fd85fa))) (q (q (w 0x41e0838006884b 0x1a07ac0f5000d 0x3e400340f181e2 0x406080800681f3) (w 0x1a086c10d000d 0x1acc00342f985f2 0x11e6358800688a7 0x1a193c327000d)) (q (w 0xc7400341d583aa 0xc7e18f8006863b 0x1a16dc2db000d 0xda400342dd85ba) (w 0x75e0eb800686d3 0x1a0eec1dd000d 0xb9c19741e183c2 0x78e17381e2865f))))) (q (q (q (q (w 0x7a20f3c2e703cd 0xb9c4f741e985ce 0x14564d8800689af 0x1a28cc9f5000d) (w 0x2b2c003452f9566 0x162653e80068a77 0x1a2d2c9fb000d 0x2a6c00345a99556)) (q (w 0x16d654a80068b5f 0x1a2decaf9000d 0x2d2c00345bf910a 0x17a641680068bab) (w 0x1a2f7cac9000d 0x24e400346119666 0x18ae57b80068c37 0x1a319cc59000d))) (q (q (w 0xb9c647463d9562 0x199641b80068cbb 0x1a333caf1000d 0x3624003433d867a) (w 0x1ab66ac80068d17 0x1a358c8df000d 0x299400340ad815a 0x189631280068d67)) (q (w 0x1a0e4c1c9000d 0xf9c00346c98e5a 0x11ce239800687cf 0x1a365c721000d) (w 0x2e400346d38eba 0x1b8e47c80068173 0x1a372cdbb000d 0x30ec00346e797ae)))) (q (q (q (w 0x1bf65f780068deb 0x85a17dc2fb000d 0xc24003421785ce 0x35606a80068613) (w 0x1a069c0d3000d 0x2614003470591d2 0x1c7e1738b2e8e37 0x1a390c9e9000d)) (q (w 0x374c003406980d2 0x111e22380068e5b 0x1a1c2c385000d 0xa34003447788ee) (w 0x5ee0bd8006851b 0x232003c10b000d 0x16c4311408d85ce 0x39c01482f48217))) (q (q (w 0xd9c1df87b28053 0xefc54e825285cf 0x38451f43bf86a6 0x1cc601b88a08c47) (w 0xf9a39ac7ab1261 0xc1239bc5191496 0xfd216ec2dd06d2 0x151c285436986ae)) (q (w 0xc7c18b43f58ada 0x1cee0c98ce48a17 0x1b0c466825d1a51 0x227c5e2811484bb) (w 0x1d76069802a8e7f 0x1da62a585451629 0xc0a3b8c4d301ad 0x10b23b9c68f0d3e)))))) (q (q (q (q (q (w 0x4ba216c3ef0c6a 0x11323bac0710a46 0x25223bbc0fb01de 0x75c2e7477b86a6) (w 0xadc1e446178c2e 0x358c21f47938e06 0x29c426e47958c26 0x1f6c03889208f4f)) (q (w 0xbf418081e105be 0x1ea61a9847901fa 0x1ece0eb80fd0cc9 0x304096809d0e59) (w 0x1fc40ca84c90102 0x1ea41dd829f055a 0x2b7a3dcc7b31076 0x60468447bf81fa))) (q (q (w 0x1f2c3df872c8f97 0x23cc098472d8f72 0x1cb43f88d7701fa 0x20ec3d487b90302) (w 0x238c3ed472d8f66 0xdb416f86e703c2 0x219423c80fd083e 0x1cb443281970e5a)) (q (w 0xe5c35c828483c3 0xb92142c703032e 0xa1443242df8646 0x6441b383cc85cb) (w 0x2e721b6c703072e 0x107e2618cd70b02 0xb84368836714e5 0xdb61c8836d1776)))) (q (q (q (w 0x1b9e4058d2b0fe1 0x69c1a989a105cd 0xe443818ba5083e 0x155415b88a10dce) (w 0x194c37b86c118d2 0xe44381803706da 0x69e43282e50d72 0xea15bc0ff1921)) (q (w 0x9d60ef85d304ea 0x27942948613087d 0x314a172c3f3036e 0x6dc2678467095e) (w 0x6de1f98cbb05ca 0x10fc21a807107b9 0x6de0db82b685cb 0x1f4016871f1919))) (q (q (w 0x19a421042b787e6 0x32dc00a42e78896 0x19741ef842d00e6 0x289c31c86a7099e) (w 0x184c1f986af09de 0xf7c2578b0686db 0xfcc2688c530cba 0x12bc148441f8c26)) (q (w 0x6144c64291802a 0x201c21a84c90032 0x36407b83dd0fbe 0x15340db841f191a) (w 0xdb42a885490522 0x1e52225c3f30c26 0xdb42a4844b056e 0x114215bc61307e6))))) (q (q (q (q (w 0x1a9c62982910dc6 0xcdc4c48c8d05ae 0xadc17d86130d5e 0xb3c3fd429187e6) (w 0x6143f88cd11aa6 0x354c1678816856f 0xade15b880b19ee 0x165a17dc337157d)) (q (w 0xa4428d81b7056e 0x12bc25d84c90946 0xdb64fc8b14856f 0x112e26884cf18a5) (w 0x261c0f681fb100d 0x184c6df88670592 0x119e06c8abe83db 0x36fc0f6832110cd))) (q (q (w 0x10cc30983f308ce 0x12bc22582b71aa2 0x13be14885250976 0x185c339831d046d) (w 0x184c1f984ef03ae 0x3542219c2910866 0x12bc22582b705f6 0x13be14885250976)) (q (w 0x1b6443e8359007d 0x22d42aa88cd0396 0xe3c6a9814102f2 0x4746df818110ce) (w 0x18c2778467024e 0x21ec30983f3107a 0x35440db880d1162 0x146c45084c90fe6)))) (q (q (q (w 0x12ec257844b056e 0x34ba277c2910a4a 0x10cc30bc54901ee 0x112c15b8d5109de) (w 0xa4429284bb095e 0x1cc19081ec856f 0x185c6978109100e 0x119c6df88670a92)) (q (w 0xa4429283f30c26 0x164438441ed85f6 0xc9c331825513b6 0x1abc19b86c905ba) (w 0x196c3a482910a4a 0x75c4cb86a107e6 0x1cc4fb42dd8c26 0x3542193c45105f7))) (q (q (w 0x14940eb854105ba 0x1a0a16ec1ed0522 0x10ce43382c90e06 0x26ec45a86510f0a) (w 0x15042e78d510c5a 0x7b415b861307e6 0x12be148852505ba 0x184c32884b50865)) (q (w 0xa4429282dd056e 0x29ca219c4af0372 0x2444277c25506ea 0x1a84354863f0caa) (w 0x26ec31685cb0cfe 0x12d41a988670592 0x1d2435788b503e6 0x6e4148852505ba))))))) (q (q (w 0x12bc1f98613056e 0x154c2d144338866 0x1aa425a88670592 0x10b433486350d36) (w 0x12bc0dc84331aa2 0x184c35781ed05ba 0x7b61488525056e 0x10b44ca841f03ad)) (w 0x7b435384cf132e 0xf6c6130d5e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,139649050722388),(2,15100207189),(3,8117526754821082808372),(4,548888),(5,1777731),(6,17114218662),(7,6980034645),(9,119860593524869),(10,119860593524871),(11,119860593524883),(12,657604719426961424),(14,17593863946245),(17,2951623180726640427013),(19,450409446465192012),(20,46733271146501),(21,8412152194057900466201),(24,1044953874766020741),(27,1843393),(28,1108009218089877719),(31,3910998008641085620268),(32,3800484196624749502471),(33,2150158271677774314969489882955825),(34,15101075640),(35,67076719624269),(36,32040297778966558713430092),(39,125354191757412),(41,140203236565127),(42,1040437073750261812),(44,144128933447737351),(50,7248248883),(52,117108995465268),(53,95119098388615),(63,123709958037712),(68,122057469034656),(70,4462657538131809606989148370411560),(74,14429986868),(76,544755279439118145865489973380),(77,1216014784571498502),(81,9408839378975272992903),(83,127007888449601),(84,38387305941928597068111948),(85,4649056922773817245740),(86,864782396376481844),(87,127008962683053),(88,12953387048),(90,46733271146521),(91,1040437629412442265),(92,828757999954894900),(93,8781663611061588770958),(94,302088200883787141713769283634),(98,9408947465916891103398),(100,106114147065896),(105,15504023604),(106,1044961022799355956),(107,137454054760658),(116,549494136161083470),(118,8781695140107338227888),(120,84122639949876),(122,10000425012),(124,117107988783156),(126,10268876852),(128,84122639835188),(129,53332153073743),(130,117108257234996),(131,10000310324),(133,1099005318040682629),(134,117107988668468),(137,9445881521099733975212),(138,140204243140801),(141,1031441425945141393),(142,391835709247488007),(146,631415012194254306317853589671),(148,1008875592206417944),(149,9076829514695391510697),(155,1010197459362812227416389943362),(157,145691330953243),(161,14698053779),(162,8191111009201587290137),(163,963886879764971560),(165,122058542588046),(167,1148553159339819206),(168,483381),(170,1013427578130858008),(172,490947339595644932),(173,490930295487635460),(174,4981071301650388500484),(175,123709353992340),(179,1004423675800354956),(181,454892702778335252),(182,106113610686599),(183,122060220342417),(189,9408839364679943987252),(206,123708951216273),(211,140202094542912),(213,135254225657908),(214,972883634733392017),(215,490925348289355796),(216,14295769241),(217,5704802357),(218,122106193731489567728959520),(219,15369674905),(225,171519927227573330688529461765730541600772),(228,15503532084),(229,69822545502228),(230,10773348927599370608644),(231,95119098552372),(234,92919806599220),(235,125905424130100),(237,95118829854772),(238,125905692565556),(240,8449572657244570042420),(241,774711505958502453),(242,1513262806210969616),(243,1026913085091250229),(244,1026915284114505781),(246,125908376952928),(249,4026966052),(250,1324114368627269641),(252,5172633493308279950223075567976615),(256,15101239429),(261,140752589643984),(267,69219120677191388044263477),(268,29319771890905084387098656),(269,1143996227424780312),(270,2988723857000128544800),(272,140750441676852),(273,2150185501824687082370019671310342),(274,8781695141207990845655),(277,1220693),(278,572010484829167641),(280,77078024051996352979517612),(284,247613700334958727173232443396),(285,122060220833990),(286,3689691127350883926025),(287,127008022667411),(288,140202833780944),(289,217707664752672),(290,127008962781399),(291,1806001728584532012),(294,1013430876867526816),(296,14647097636781151133702),(297,8523710524),(298,12483674284),(300,35737685041184),(301,572024227247915055),(302,2576128489249031423450281624944686),(304,4021840612566875078672),(307,1130533264211607716),(308,1153052362061512877),(309,122060555886739),(310,8302034752147771941024),(312,468430990793383983),(314,604183958513249633632395526277),(322,17114341529),(324,490947889351589941),(326,1013427027905290292),(328,15369699541),(330,3837386676580475330592),(331,972895726811005060),(332,882795696851394693),(333,131401304367238),(334,113812205469850),(340,14610298719827592028177),(341,415978986618803059269268996129),(343,140200686092337),(346,1581108),(347,15369674961),(350,130857387614374),(352,932341890627543180),(355,262472607989657001978635624452),(359,69825498636368),(361,32989308690452),(363,1098998720098902164),(364,8412399899736201928725),(365,1466420),(367,9445840957363247874201),(370,70125667467944819560693892),(371,9003042549946432151686),(373,8560302678328850612356),(379,9003056068993060733055),(380,101715899752500),(381,8560226112736333209735),(382,846777896022474804),(383,104465953792135),(384,9002857885867223187508),(385,9002839868169239298100),(386,9002857882567748780084),(387,101166680678452),(388,7231862344207974834228),(391,12752191654),(395,135252682407988),(397,97926828775478587331739657),(398,12416524340),(399,12416393268),(403,70125372315536041654239364),(404,123709353918617),(405,32039855025578643751976976),(407,864792844556238901),(408,140203236532400),(410,2109578592655568337670221215186950),(411,14295408692),(412,486423947618140204),(413,1013431976244936864),(414,1098981674514022452),(415,990906280989720749),(416,311992928832496105195600969769),(417,1035951623716372582),(418,122602056589337),(419,8302016735550037934284),(421,140202632290356),(422,140203236532446),(423,311992929939422362203222278210),(424,84122639843412),(426,6107619413),(429,7674638263316085088391),(433,7859177758897700577320),(434,1153049061714428077),(435,12953559214),(436,1842030526073380910),(437,140200685936800),(438,77077138513694227227476032),(439,106114214838408),(440,12684992564),(441,140754603131099),(447,174830805057599),(448,38085074315869460290175015),(449,549494684507324453),(450,116008745599028),(451,15906668685),(452,12953575596),(453,140200686117036),(454,1013427575177519144),(457,118760209064072),(461,17114325164),(462,140202632241312),(466,1013429777087471762),(472,1842007436194955310),(475,31435871794158843229233184),(478,119861197504711),(479,77380034042370190977998975),(480,572014334059495469),(482,8449622214436684669076),(485,140202430939296),(488,486445941139087401),(489,80273342496835),(491,262474421489161483201370275844),(492,127006345150599),(493,108311694327940),(494,109411205955716),(495,116008275722372),(496,124804368744580),(498,1144038014773264510),(499,140199410892852),(500,1459212463857246212),(501,1459221259950268420),(504,2738387770309116216105238545154068),(506,140202833830033),(508,118757994471557),(509,127558852821127),(511,9076662879858434818200),(512,119688342114800850189107244),(515,1153052362330136752),(517,1468220762757849094),(518,1468229558850871302),(519,8228229759804418359336),(523,123709890871429),(526,77379812758015145183281288),(527,69219046912736390414368821),(528,1035945575865442438),(529,9003033546046249164948),(530,846764700742025268),(531,38085074311360362433593388),(532,68912350773740464171720729),(534,134155788370125),(535,140202632290476),(536,130857387729111),(547,1108019663047426100),(548,15053020595190753755202),(549,117112150016204),(550,112709740839044),(551,8707894634869595381927),(552,113809252466820),(553,16443416628),(554,67076786397203),(555,120406322233476),(556,2555846084784310768201623002365996),(557,12953395335),(562,9003056068993060839629),(563,1031444725486993429),(564,1035953271506542656),(566,8302030245798761267240),(567,73752592523266994969149581),(569,103366442246196),(570,69825498636335),(571,954845043612090420),(572,16443547700),(573,5839134799),(575,8523489359),(576,8523472967),(577,1143994579432841342),(578,67076987822125),(580,1044958823105216708),(581,38387453479846891496267846),(582,53332421566486),(583,936832844864520327),(584,1076480171736342663),(585,8302025743848468627616),(589,74357498236005668710121607),(590,74357498236005668710023303),(591,1148536116372553888),(595,53331481591825),(598,1026944425064693846),(600,14430101657),(602,4362510372),(604,77379554463064066933194792),(606,112710680453255),(619,7084306375774667341849),(620,1004420925678927912),(628,77380661402830224169238704),(630,982950687764323439362701410308),(631,9224218811452934684735),(632,990910679573102740),(636,9261364524272049627284),(641,1013427578131185728),(642,65894316238665398887112744),(643,4501478481429732638789),(644,1148540514217558056),(645,135252682154036),(646,106114147401768),(647,122060287959238),(650,1108019661100974132),(652,12685000756),(663,17114341428),(664,105015374389413),(667,1148555359436914881),(669,17114013748),(670,140200686092474),(671,1148531717184946321),(672,15369609380),(691,1010191112170150298344103624736),(692,1013426475665907752),(693,4706088549683936759602037243887789),(708,7969952822025031721012),(710,123709890871443),(712,1148555360443424943),(716,436884902143983641),(717,468412297619251205),(722,9002839868169843277876),(724,140200081981492),(727,135252279681076),(730,8449437545956878884916),(731,140203236507863),(732,864774697043623989),(734,14429610036),(735,604183654732187160241427783732),(736,15503843494),(738,1941631),(740,17114521793),(743,1062977070777794724),(746,1098981674178478132),(749,981897982156013608),(750,67076786135059),(751,1040455223477846212),(754,1004420927289540672),(756,959367887646474292),(757,436884902144024601),(758,468422192754098183),(759,17114267700),(763,1148545463832068262),(764,609136323133165828765366542398),(767,486445391383175204),(770,140203236532443),(773,4564091872698032134110991675965480),(776,120960709206068),(779,1031444725486993555),(781,557139516457641663908730273844),(784,58830784634918),(785,238718270792998917),(786,684629065969598488),(787,5839118358),(788,77078282337941882249027756),(789,968358592548855860),(793,1031425481684066356),(798,604183655912805808054497083444),(802,140202699489376),(803,13503588686185123004494),(804,1648386740299874350),(812,1148545463832322223),(813,1112516666678870180),(814,70126147096801535897665589),(818,1031425480744665140),(819,140199611998260),(826,32947139744644019507281964),(827,9076694401757962453124),(828,722988418740655753939327975428),(837,1112492474402644020),(854,135251675521076),(856,135252682285108),(857,864760401983078424),(869,125906699231284),(870,8523210791),(873,1112492474402766900),(876,8523595823),(878,15503605935),(881,1044961022799028276),(882,73751264200036356721188916),(888,8265100695865148883040),(890,7859159753297231028276),(893,1148541614937571541),(894,9408965511654300860468),(898,1013430326977044532),(901,140752857964720),(902,122058542678163),(903,14499438108649850052614),(904,1787965337157812228),(905,9445804950009255690412),(906,1751958533056086060),(907,1823994134176776196),(908,1842008532686258180),(909,118209849376820),(910,1148544910921973926),(911,574473397090852727758504665141),(912,1098971227744149556),(913,15906349183),(914,140203236507841),(915,5922721126019523290836145675747332),(916,140200685912217),(917,3318031),(919,3252501),(920,117660696969302),(921,631423777164660360175984369734),(922,17614380564840006845011535748560961580),(923,77077138351539348116217908),(924,69823350923296),(925,140752589668557),(926,3219739),(927,9076766474746169638996),(928,3318049),(929,1564844),(930,3219749),(931,3252517),(932,125907236135081),(934,3350821),(936,3252519),(937,3285287),(938,140754602934444),(939,1769972931565568044),(940,1787960941393371154),(941,1783483730447679532),(942,8522832658500157775897),(943,1819512527466643500),(944,1842030525603495980),(945,32038895664264827462058000),(946,127008492937429),(947,67077122334770),(948,8302030245798761463872),(949,722988418703555085364703068164),(950,77077581330118790996132006),(951,14352044320389790793794),(952,137454054760663),(953,1112490274037334068),(954,968361891083747463),(955,112710210723974),(956,382845004546236437),(957,106115221553213),(962,7248289845),(963,7674777876553801015432),(965,3219781),(966,3252549),(967,3318085),(969,9408708776786176442543),(971,3252551),(972,76770553104707838177558604),(973,3318087),(975,14942340130748496445506),(976,60480052568102),(977,14610298737421724516418),(978,32040297616812779986280454),(979,1044961013336121397),(981,57181383303245),(984,3318097),(986,8301823051074750234764),(989,468430990793498671),(990,80273342496875),(992,756685010740740136),(993,1026900988382969956),(994,954843394345042004),(995,6711631957),(998,123314344760838651036319788),(999,864771401797632064),(1002,1143994578694602878),(1003,262470492258846274375257702404),(1005,963850593599782998),(1006,1035908187637710950),(1007,684627416702812184),(1009,3959857188),(1014,15503655084),(1020,797194311400980488),(1022,125909182128261),(1027,1008886589873487968),(1034,15089828501747556081668),(1036,436871705521209361),(1038,572014883949494359),(1039,7248240693),(1042,972895730301075622),(1043,1148545463630962895),(1045,140203236368577),(1047,436871705521192977),(1062,3984965149811403989012),(1069,8486502177488550289568),(1072,257522056647699677509469937670),(1079,1148544363917623464),(1082,1099005318041018564),(1084,51682885181447),(1086,2150098844208105591415721020260358),(1088,57181383041069),(1089,140202430939289),(1092,140200686010521),(1093,572024229798355023),(1094,17114456257),(1102,1013431976446238880),(1108,15101255893),(1113,436862909092601864),(1117,14757944752002142994450),(1120,884787),(1123,1107991623554678956),(1124,56631359103055),(1125,101165808427141),(1126,8523595838),(1127,779213455983067284),(1128,468430992672546863),(1131,1148539965267435730),(1132,1040444),(1134,15101255887),(1137,828750302635262087),(1138,495453140528439366),(1139,12483698833),(1141,1148553160883421371),(1143,1153061707843354796),(1144,119307280056404),(1145,119307280056406),(1146,269902968788186869195566759980),(1147,17114267814),(1149,17114267826),(1150,9445746396066469290144),(1151,977386682524008512),(1153,70126110248360382821957830),(1154,936843840987472014),(1155,8523726942),(1156,1108009217821393049),(1159,1026913084218613784),(1160,8523726910),(1162,122060287959175),(1163,1035953273654026336),(1164,104463940657294),(1165,7674683292164526555269),(1166,122060220809414),(1167,53332018831392),(1168,101165338624136),(1171,936844940499099784),(1172,14429618323),(1175,468400752277233669),(1176,262470492037476332793191841836),(1177,1148555358832640172),(1181,118210855846020),(1182,135255434215631),(1183,9445881489759491457177),(1184,140200484733106),(1186,9445804950009323200717),(1187,876594),(1189,140200082030764),(1190,140202162692249),(1192,4685950429615349989401),(1193,1108007568553853107),(1194,101715093651496),(1195,1040449725717872737),(1197,118761685926023),(1199,14094074003),(1200,1745043),(1202,1071984270166769830),(1204,104465954103465),(1206,292756517445337105),(1207,468430992873914404),(1208,123709555400902),(1209,69825498669118),(1211,855771900131041422),(1213,1144045712428294318),(1217,53331683188761),(1220,118761551667348),(1221,972865490711117969),(1224,972878685320454277),(1225,5152286701149666042906179533938824),(1227,1044961022799683748),(1228,274854729019115366590001463342),(1229,743151116342337574),(1230,140203236311206),(1231,391835709717291015),(1233,981901280825409620),(1234,32040223973969267557703684),(1235,126459138875433),(1236,14899749018),(1237,69825498636358),(1238,1153061707440652433),(1239,29140413947945),(1242,436900845264035901),(1243,3837377660034230853670),(1244,127558852821167),(1245,1040492),(1246,123709555384453),(1247,1148555359906676908),(1248,77380034150470326601253037),(1249,9445804950009255952588),(1250,140204578291884),(1251,35737685065760),(1252,10805075984),(1253,8302007727800557510816),(1255,122060220809369),(1257,32040297760945562395926534),(1258,1548410),(1260,8187813941),(1262,1071984268622536753),(1263,8187912261),(1264,140203303690433),(1265,9999917124),(1267,1062970472298815621),(1269,4026966036),(1270,46733606690841),(1272,4362510356),(1273,144296839433610434885571216589253932892164),(1279,8707709976289488437393),(1281,436884902143926289),(1282,8523538511),(1283,144297005627654915935194551739055584886788),(1285,9408965512754617868478),(1286,14966071328),(1288,123708749963454),(1289,77682892875752679025655998),(1290,745532),(1291,9003056068993060733050),(1292,990898033511268492),(1293,4095636594410358423596),(1294,238708374114467845),(1296,7674638263316085088398),(1297,55529364168745),(1300,9371909852130196578344),(1301,9224480056518695886995),(1302,113260906021007),(1303,1040437078246555688),(1306,118759605084308),(1307,999887088206897294),(1308,14899576977),(1309,29139474259987),(1313,140203236565190),(1314,140203236450457),(1315,1153052362061488304),(1316,591805464962388550286618984615),(1318,292756517445353489),(1319,69826371084375),(1321,118761685827731),(1324,382828510462550021),(1325,118207768854673),(1326,314470321470415540720478142508),(1329,1035943925121351814),(1334,126459139391593),(1338,1148524020201046182),(1339,14905541226988472623148),(1343,1035951070872674400),(1344,122060220711059),(1345,463926291520200745),(1346,1148541614534877382),(1347,140203236565207),(1348,1035920283473354776),(1349,1107986675349397639),(1350,127005942497415),(1352,1153061708849963198),(1355,9445881521099733713007),(1356,1013430876934627488),(1362,463926292795170823),(1363,122058140147872),(1364,15235268792),(1366,8117414159882596286597),(1367,9408884439712974512304),(1370,4706088545150464891001834642219144),(1371,1148553160883183793),(1372,1040455223477338247),(1373,532369834048249402894339637383),(1374,1144040764491153513),(1376,9445881518900173586611),(1377,127008962699471),(1378,12953518246),(1382,3837386660635610390535),(1383,14698602694),(1386,140203236565161),(1387,3837138962656105013265),(1389,292763115857453076),(1392,59380608049188),(1393,2150190453584585897409895756611588),(1394,752158315597078564),(1395,752191854459879465),(1396,1035953268822188056),(1399,3173137230899041058820),(1401,59380540940356),(1402,38387896273771601955930159),(1407,124809201172684),(1408,9408947493957323702462),(1409,69825498669088),(1410,118209849376915),(1412,17114652897),(1413,1026917481862799460),(1414,21103644601263457654040081686669410348),(1415,140204176105638),(1416,35737148137504),(1418,981897982156210240),(1420,936845490254913669),(1424,14905446628855839596585),(1426,69826371133527),(1427,10805051408),(1428,7121298997547969659040),(1430,876604),(1432,571992889958408224),(1434,107),(1436,571992341276426286),(1440,69827176046639),(1441,696387),(1442,3837386691975785865248),(1443,77379960255384546129690686),(1444,423386199433314328),(1446,1148555359436914878),(1447,1153061705292939440),(1449,743151115872550920),(1450,32039854998555396720312336),(1452,7674638256168252833927),(1453,25389877416323669033009156),(1456,140202632470741),(1459,32038858743756181790359570),(1460,14430150751),(1462,1837514832556367876),(1465,401453),(1467,486445941273698372),(1468,6778691661),(1470,532539),(1471,118210252128422),(1472,571992890025566240),(1474,69825297129531),(1475,127008962683044),(1476,12885778485),(1478,1148544913472233662),(1482,1044943978355630216),(1483,572024229395554336),(1484,972883633122779284),(1487,25389877416324768745963524),(1488,3837377657284981891077),(1489,108312969494662),(1490,1153027620231151761),(1491,5704917069),(1492,15503909077),(1493,47833453633555),(1494,12819341489),(1495,1144020420103487504),(1496,32038895664264827327799312),(1497,135254628827351),(1499,9408708776786176376977),(1500,8523358261),(1501,12953534641),(1503,633902378211985201893505482950),(1504,122408425186410819356295234),(1505,119688342092277903713206338),(1506,1004420928631717972),(1507,1459212463857246217),(1510,2056300),(1513,1108004270019068111),(1514,855787843787800717),(1519,1548396),(1521,1040435979876712614),(1523,1099008066954502340),(1524,72241878047170970334658756),(1525,9445881521099733713071),(1526,936844940499099788),(1528,3837386693622905561120),(1530,8560329674632410701911),(1534,468430992672694351),(1536,436884902144081945),(1537,69825095983126),(1538,1148553160413692102),(1539,55531041660933),(1540,631423777164660349730556444710),(1543,123709823844559),(1546,1035950524204638342),(1548,1153061709118496958),(1549,14965989446),(1551,140203236270257),(1553,104465954103431),(1557,50780529785106249844572200),(1558,14966595681),(1560,7674566190327542120583),(1561,554003234286264358),(1562,7674638263316085088392),(1563,25390246427772384673071110),(1570,51682885181459),(1572,7121298997547969544319),(1573,5704687641),(1575,15101239489),(1577,981900731069595794),(1578,1035925232349929606),(1581,53332421566496),(1582,4362444832),(1583,1153061707440644256),(1585,122601385541654),(1586,15101255873),(1589,1153045214564942039),(1590,120960776315013),(1591,123707407409300),(1592,8187977805),(1593,88859885123836129285840932),(1594,1148545463832297679),(1595,1013423728363954336),(1596,55529833930793),(1598,69825498636355),(1602,1639365244575252524),(1603,1153061707440578750),(1604,140203236565158),(1609,1436706559140151340),(1616,53332622712857),(1618,238713322386694149),(1620,572010484829118496),(1630,118761685901447),(1632,15101255815),(1633,972878685320454279),(1634,2150170653798176453410861072367660),(1636,1153045214564941984),(1637,628941247698933842577433174152),(1638,77380661308244735987212496),(1640,981897982155816976),(1641,1013428675763445908),(1643,1153061706366836926),(1645,1013431976714764496),(1646,1013431976446263501),(1648,15089733919008555704326),(1649,35737685082148),(1650,1153045214564819104),(1651,1148555359436857534),(1652,923334691372802184),(1655,88859885128367218314510342),(1658,135252279607443),(1659,981897982155882520),(1661,140204511707358),(1665,7600927857560291246223),(1666,8187715629),(1668,828750302635262097),(1671,3557179437),(1675,8781713156154913759408),(1678,8043730788922128744582),(1679,123709958054086),(1680,124807321821349),(1681,12349464742),(1682,12349464745),(1683,572024229798092847),(1684,2576128491667288936085707345477676),(1686,3468379737510098706453),(1687,1031445275242807444),(1688,1022438075987951764),(1691,69825498636320),(1692,572010484829003801),(1695,468430990323638319),(1696,137451705696443),(1697,436884902009765913),(1698,1071984268623061157),(1702,19948751844240868136501252),(1703,32038674249289998237229062),(1704,1008926177124515936),(1705,17114554581),(1707,122060287959187),(1709,1026937823028871192),(1711,8707908163811694452869),(1712,1044953874766004359),(1713,14631444613),(1714,463922444504342535),(1715,119687567288493311217205314),(1716,932354537024651418),(1717,9408965512754617770174),(1720,9445881521099197178046),(1723,436884902009708561),(1724,69825498636350),(1725,884827),(1729,8302021240249244057760),(1733,972878685320454291),(1735,135802438254779),(1736,609138438975003871654756229207),(1739,123707407409288),(1741,1107994922492248199),(1743,127558450077903),(1753,10773132750418941878293),(1754,1941564),(1755,1941693),(1756,963875880353570880),(1759,8560320682272401825812),(1761,135252883685542),(1762,118210453455014),(1763,123709488152729),(1765,14942245541958624911366),(1770,936836693155217543),(1773,121510330744965)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2749055 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x298c1a98a19065d 0x125c4df88b504a6 0x10e4316893d092a 0x314c00882750066) (w 0x1c7c4cb85cb085a 0x133c27384e50cba 0x1a7435186a709a2 0xadc30983f30d5e)) (q (w 0x6dc148852503da 0x26ec21788b48067 0x78c0178439092a 0x184c1f9862d0c6e) (w 0x6e425a8867056e 0x9d6148852503da 0x7ac16ec3c30621 0x125c2f3867f0cf6))) (q (q (w 0xbc1c484390806 0x16ac354869b1abe 0x1abc30983f30b96 0x7bc01f89108787) (w 0x18fc32885e3116a 0xf0c0f182571a8a 0x16ac4578a7f0fc6 0x1abc13a85cb17ce)) (q (w 0x22c415b861307e6 0x6e425a8867107a 0x9d6148852503da 0xadc1f98551042d) (w 0xb0c2b543c383da 0x34bc08481e30492 0x219c15b86130a92 0x354401981ed096a)))) (q (q (q (w 0xa4429281b90786 0x14dc45a443384ea 0x34bc29a85391376 0x2bc31681e3006a) (w 0xf0c6a8843317ce 0x6e425a886704ea 0x14940f683f30d5e 0x26213ac0330522)) (q (w 0x201c0c8814102da 0x152430b8d2f0212 0x12d417a886706a6 0xfcc2e786370a82) (w 0xcc23382750c26 0x282a04cc2910a4a 0xe6c17aca910cbe 0x1c4420085e28787))) (q (q (w 0x1b0c40f845515c6 0x6ec0df83c3116a 0x21ec233811d0132 0x29fc32d80331162) (w 0x18b44cb85ab0d42 0x184c1f985cf0c6e 0x9d45c388af1142 0x6dc40681ed107a)) (q (w 0xce14885250a36 0x26621c804d0631 0x184c1f985c50b9d 0xe6c6b541bf84ea) (w 0x35440df88b50ca2 0x173c35086370066 0x9d432d8541132e 0xa44292861307e6))))) (q (q (q (q (w 0x23ac05282548067 0x29632885870942 0x1a84367842d1aa1 0x6e43fc867e837f) (w 0x1bfc32285410c6a 0x194c1f342758c26 0x10ac05281bf04ea 0x149441e86af00ae)) (q (w 0x285a0dfc39b0522 0x194439986ff0d42 0x100c6cd8421182a 0x22bc53f81bf0872) (w 0x1abc06982db0736 0x146c15b861307e6 0xcc148852503da 0x18dc0ee85ce837f))) (q (q (w 0x9d435c81be84eb 0x6fe1f986130066 0xfcc357869b05ed 0x14940df88b50c26) (w 0x171445a42f78522 0xf0e1488525037e 0x1a141478a4907fd 0x1c243a183c30cf6)) (q (w 0x6dc15b80d3056a 0x184c019827503da 0xa4429281bf07e6 0x284c089403385ee) (w 0x44e42385090736 0x161c0dfc69b1601 0xbde267841e83db 0xd740dc8db50b9d)))) (q (q (q (w 0xf0e30983f3096a 0x1b0c36d83210ef5 0x196c09544018592 0x100400183890642) (w 0xfcc3a4861309b6 0x1b7c1a98b4e8257 0x1a1431687030592 0xadc309812b0e06)) (q (w 0x25ec21c412b8592 0x1a1433d82290566 0x89c18842298e12 0x154457f4227889e) (w 0x1524113867f0ca2 0x1a6c35482290736 0x1abc2e58be70b9e 0x1d2415b85250c26))) (q (q (w 0x89e148812b07e6 0xc9c2a484b51629 0x2f342e386af1456 0x18b431a81d90372) (w 0x184c15b812b044e 0x26ec001412b87e6 0x136c09586b903b3 0x35a2095c2270c5a)) (q (w 0xec21c815302ae 0xbec4b083e100fa 0xec2a48afe8077 0x4ac4cb84eb0e86) (w 0xfcc3a482270c6a 0xee15b82910c26 0x2bfc3288587137d 0x1e1a095c6a10a92)))))) (q (q (q (q (q (w 0x1fec5d789610906 0x15241638aff164e 0x211c45588710c46 0x26ec46087850256) (w 0x4ae28d800b166a 0x152437b865119ed 0x200c40b83970e06 0x18dc09583c31376)) (q (w 0x265c2e786a10c5a 0x184c1f9865b0a82 0x6dc01d8033056e 0xe2416e412b8522) (w 0x1a6c3548c550e12 0x17142e5867f0cf6 0x443578411092e 0xfcc0f1802f0872))) (q (q (w 0xc01d82b70c26 0xa4429284db0256 0xec09581e31bb6 0xcbc352831282a7) (w 0x125c24a842f0dfe 0xe6c35c85490026 0xbc21c82e702a6 0xfcc35781e30022)) (q (w 0x6dc15b851b0c26 0x54e01d812b0522 0x1c0c379832f0625 0x55c6e1870882af) (w 0x172c342869b0d52 0x18dc1328d451492 0x1abc0a98249015e 0xadc292861307e6)))) (q (q (q (w 0xec0958291036e 0x18fc27786ec8077 0x1a1433d86a1051e 0x1b6c31683530b96) (w 0x1752057c6c31376 0x2bc00185cf1b6e 0xad416d870904ea 0xadc29286af09b6)) (q (w 0x184c01d829109d6 0x2f3437e40af87e6 0xec14884e50d5e 0x1752095c62d015e) (w 0x13ac09585c717be 0x18b435782910076 0x15242c88afe8257 0x172c35083e70aa2))) (q (q (w 0x184c13a86af0256 0x2bc01d86b907e6 0x104c22d836c8077 0x1264068817e815f) (w 0x2bc21083dd182a 0x28da057c3a315aa 0xf7460a8499164e 0x44c6cd8aff105e)) (q (w 0x173c35086a905ea 0x2bc0f18b87132e 0x146c30983f31b7e 0x139c06c803b0066) (w 0xe8c35c86e10522 0x1f7c4468014815f 0x36fc4b08d531006 0x184c0db83f3015e))))) (q (q (q (q (w 0x354c67b40af81b2 0x78c57f899681a3 0xdb4217836b0b02 0xec0938dbf0302) (w 0xfcc21c805709ce 0x2bc05280d10c26 0xa4406c82b70d72 0x52449940a5836e)) (q (w 0x2be36785810a86 0x10b42a08d21042d 0xadc1f986af014a 0x6fa052c3a30076) (w 0x10e40098c150ca2 0xb45c38541132e 0x2bc0528011006a 0xadc28d861307e6))) (q (q (w 0xe8c14884e70076 0x35140ab8684805b 0x172c2e786a904ca 0xfcc35787490c6e) (w 0x1ae415b8613036e 0x366c04c402d805a 0x2963818bea8133 0x2be3ef88b30031)) (q (w 0xf7421c811b00ae 0x36415b81b701ee 0x172c31b81e30066 0x265c01a86af07e6) (w 0xdbc43240d18c26 0x10e420189ab096a 0x78c06881fb00e6 0x6e401a80030c6e)))) (q (q (q (w 0x1abc26d89970b96 0xcc15b861307e6 0x346148851b005a 0x1f6c432838f0131) (w 0xadc30980f7096a 0x146c01a86a90d36 0x3441f981b90522 0x351469081e28227)) (q (w 0x1bac377863f06ea 0xbcc34481130aba 0x34406c82b70c26 0xb400180350372) (w 0x262016c03309b6 0x3dc1f080338e86 0x18dc08486a90d36 0xfcc068802d0b9e))) (q (q (w 0x762016c2b70c26 0x10e460a8497137e 0x18dc49e8011005e 0x1a8c22582f70c5a) (w 0x265c2e5842d0d3a 0x136c0168d311a5e 0x146c30983f30d5e 0x4601d82b70522)) (q (w 0x1a74268803307bd 0xadc6988d2f0dc6 0xfcc30982750076 0x4419b801105b6) (w 0x16542538d66805b 0xd61c586f68067 0xa4c028834d040d 0x1ae41d183ff02fa))))))) (q (q (q (q (q (q (w 0x64c2bd86e10a1a 0x3fc3054099822e 0x354c0c980990ffe 0x2662bd854d12c2) (w 0xcbc28c81db0ba9 0x1a44352810911f6 0x8145a689c50f82 0xe8c1ff89610406)) (q (w 0x346370850d0d72 0x19243e88b7d0ead 0x18fc37f86c1090a 0x16b43d08bf1168a) (w 0x61c42180d11082 0x20cc04c883d0ffe 0x1ae41d183ff03d6 0x1ffa089c6e10a1a))) (q (q (w 0x26441e811b868a 0x266370850d1066 0x34442085fd0225 0x131403f814681a3) (w 0x15542ae85d9107a 0x1fe27d88cd1222 0x1f9425481830045 0x1f042ed84bd08ba)) (q (w 0x15344b08d830926 0x1314292801b0326 0x1c5c04d8d39107a 0x121453b872b0f62) (w 0x31140a3802d107e 0x20d442186e90bb2 0x102420286c309f6 0xcea011c07f06ea)))) (q (q (q (w 0x26e0c9807f898a 0x1441c89070aaa 0x13fa089cb25107a 0x8e08986e90046) (w 0x20f4002809b1071 0x8c46685550aba 0x26e0da83b48047 0x44e1e783bf0799)) (q (w 0x321a095c7070971 0x153460741498e02 0xd8c1f8833682a7 0x57c41f87c101b2) (w 0x1b644b0802d137a 0x176c25f8cdd0aaa 0x20cc0a988351086 0x15bc03f412b8256))) (q (q (w 0x167a095c1930256 0x15ec37d41578af6 0x54c236812b108e 0xec409b412b8a4a) (w 0x2c469c8832826f 0x20ca0a9c12b107a 0x264068417f8162 0x211c08b802d107e)) (q (w 0x76c182409982a6 0x77418240d186e2 0x252c46c884682a7 0x114c2d286f506a6) (w 0x1ffc4aa82db020a 0x14141da41b58132 0x634095883d0312 0xd746a980990ffe))))) (q (q (q (q (w 0x6d4370850d1066 0x1544261808c83b3 0xe6c4738a20811b 0x28425b853f073a) (w 0x1f9404685db0a12 0x1ffc0c681b503b2 0x5fa046cd530132 0x23442380999772)) (q (w 0x253441d408d836a 0x4941ff417f811a 0x161447d891d0a22 0xcbc2f583750d6e) (w 0x1434419817f0ffe 0x1334095883d108e 0x103a092c08d1076 0x264092412b8afe))) (q (q (w 0x1afc18f84468133 0x1544308412588a6 0x8ea0bfc08d1076 0x20ec0bf812b077a) (w 0x1842095c099011a 0x23441d812b0a92 0x12c6a7408d8132 0x16846ab83a48097)) (q (w 0xe40cc85751212 0x1441d85210d7e 0x1bba04cc08d1072 0x26441e86db136a) (w 0x20ea04cc7ff0d86 0x31c43e640238046 0x20e441a88430ec2 0x15d40a286c3011a)))) (q (q (q (w 0x20f2095c37706f2 0x241c320812b1942 0x26401185b3119a 0x26606488328047) (w 0x8e04688390046 0x3262478c2b0185 0x22c04780a30f81 0x9ac1ce88e70192)) (q (w 0xaac41d40a38b0a 0x6243ff87e50146 0x164c2518181030e 0x143441988470b1e) (w 0x28e04688390046 0x211c380857318d5 0xe34051883d0046 0x23441c80a3107a))) (q (q (w 0x28e36787708047 0x22e045810702d1 0x20f465087a71691 0x23441c883b000a) (w 0x358c01840c99066 0x1274248849a8063 0x16c452980310f82 0x105421886bb0c12)) (q (w 0x148c65087fe8063 0x91441e88330062 0x210430480b10192 0x32420a8acf0046) (w 0x8c42086090162 0x32620a8ace8047 0x1ffc05884d701a5 0x20e406480310a46)))))) (q (q (q (q (q (w 0x296c3f24031811a 0x138c0c487ff01b2 0x1edc2b2891f1306 0x1104221846308c2) (w 0x13ec42186750eae 0x20e4058883316fa 0x2c44198d27011a 0x1b0c36d89bb04c6)) (q (w 0xc442080230b66 0x2d0413d8c328063 0x1ffc0b787e48193 0xef2095c1870312) (w 0xbc21d843f08ca 0x134c35386950ba2 0xf7a0a2c61307ee 0x155426a8145122a))) (q (q (w 0x8c2aa88d70046 0x20ca0a2c031108e 0x1ffc018850d1306 0x514291851f107a) (w 0x247c62e81c282df 0x20cc2d988351086 0x11f404688390a1a 0x61c27d801b02de)) (q (w 0x1ffc018850d1066 0x514291851f107a 0x5743e0416f8046 0x16f426e80dd01c6) (w 0x23441c8c4b09be 0x23441c85b3174e 0x165c0a285230ffe 0x20cc28f883d030e)))) (q (q (q (w 0x148c3ff80310a1a 0x2ad2018c16f028a 0x1f9447380810992 0x6040c4824f0ffe) (w 0x2e9c48f83e71306 0x16cc2eb802704ea 0xf8c0a385fb0f4e 0x20e4002883d09ba)) (q (w 0x2102013c83b011a 0x20cc3d3802701a6 0x28a42ad85570a1a 0x142fd883d0aba) (w 0xc441d8023028e 0x15a2011c08d1072 0x1a246874031811a 0x117c07189a4828b))) (q (q (w 0x164c2af84dd09be 0x16cc42185971606 0x5760468839030e 0x11e407e831f0a29) (w 0x5be35f88d906ba 0xd7c4dd8ba70ce9 0x11d41678b8511b2 0x210c0b7883b1452)) (q (w 0x1b842d9808d1072 0x1f020aec15d0ffe 0xfe407e85bd0eea 0x13620b7c18d0a46) (w 0xd7410e417f82ba 0x165c2c9883508fa 0xc120dac17f0256 0x7741f181c393c6))))) (q (q (q (q (w 0x9e428c83e704ea 0x2df430987cd0ec2 0x11e416d891f18ba 0x164c2cb847d036a) (w 0x20d4421817f0256 0x20e40ae88470b66 0x1f1c013412b811a 0x1e9c06988411192)) (q (w 0x4ac41d81470bf6 0x211c2d9808d1072 0x23441c809902ba 0x9c018883c804f) (w 0x105c2a782ea8063 0x8c30984c51b3e 0xc441d8027107a 0x20cc5dc816e8047))) (q (q (w 0xa2426e40278162 0x5bc018c35d0f0a 0x20e4013850d1066 0x9e011883f011a) (w 0x37404cc7110485 0x2fc460384df0082 0x16dc4208a6d0b5a 0x8c41f88350b0a)) (q (w 0x20e40588833030e 0x10c2cc412b811a 0x31745be8bc114ee 0x157c581859716f2) (w 0x20d442181870b26 0x2c44198023107e 0x23441c80270ffe 0x10c09588468087)))) (q (q (q (w 0x143a013c0270ffe 0x64c126854704da 0x4ae28f85750087 0x9c41e815d898a) (w 0x23441c838d004f 0x33ec29d811a82df 0x211c36b864b0d82 0x137405480310b76)) (q (w 0x2c41aa8b791066 0x20f40a38a6d0bfa 0x210c013883b02de 0x23441c8023107e) (w 0x18f2013c32d0047 0x23608282db063e 0x852054c71916d9 0xea463940b1978e))) (q (q (w 0x1d444dd862f04ba 0xcf43ad81b90046 0xb6c1a98357060a 0x2364361848508a6) (w 0x175c4098009066e 0x34c407800f1012 0x60403f411b9006 0x2d0440685550772)) (q (w 0x46c1bc84750db2 0x1b0c401800f1012 0x46c0e4890e8237 0xea412e411b81a6) (w 0x1e420a3c3570542 0x83c5e381ef06d2 0x25bc4ef8147042a 0xc1419e81b90046)))))))) (q (q (q (q (q (q (q (w 0x204c0048353066e 0x114c26d86c305b6 0xb44078ae911b2 0x122a0a3c8111006) (w 0x5be23f86410ac6 0x1b2a0a3c11b028d 0x3c5448ae913aa 0x1b0c08d81471012)) (q (w 0xb4574411b902e 0x18fc3068224828f 0x2034002880b1222 0x239c4ff417f8aaa) (w 0x280c10787e10372 0x8c4878b410506 0xd5c31681c91436 0x26ec488835306ba))) (q (q (w 0x1b0c0bf86db0abe 0x233412b85d70b66 0x200c1ba87430732 0x32c26f417f871e) (w 0xd5c3ad868d0eb2 0x2364321863106ba 0x20442d689111376 0x200c1ba881302fe)) (q (w 0x34a0bfc6c3071e 0x278c2ea41b59772 0x11e433a81dd13be 0xd5c1af87430c86) (w 0x26ec488835306ba 0x203c0da88110db6 0x200c1ba881302fe 0x23320bfc6c3071e)))) (q (q (q (w 0xd7408d880b16d2 0xe3c40183750db6 0x5fc40486c30dc2 0x51e2eb814682ff) (w 0x205a0dac6cb0045 0x24620bfc17f0746 0x7660c6829d145a 0x2e020f0c31f03c1)) (q (w 0x112404d83691682 0x6242538b030f3e 0x69c455409b8d86 0x85e11b80228407) (w 0xf9a0ebc1d70045 0x8764938667186a 0x1f0c3e28603001d 0x89e300800e844b))) (q (q (w 0x8a037c06f0045 0x161439242298466 0x2abc66b8d508467 0x1bdc3678c1f148e) (w 0x1c0c32586b5072e 0xc7c2d442378c1a 0x160c2bf8d508477 0x9162438a1a8487)) (q (w 0xb6c18881f70a31 0x14ec408424d863a 0x92404e8206849f 0xe8c2c28a3902fa) (w 0xa2c26180be8493 0x1e2a88007013e 0x924405800f1012 0xf2c29f8cf70122))))) (q (q (q (q (w 0xe8c35c82db0632 0x1f842f7831d1512 0x2fe0c081890a76 0xe8c358885b0631) (w 0x1ae40c082db0af6 0x2fe29d80bf101a 0x23ea12ec2db10dd 0x97616d825d063a)) (q (w 0x24400780071129 0x9246a888a114fe 0x341e5853f0d62 0xb6c12e87f30746) (w 0x61c0c186b90302 0x9265848007817e 0xc14405869119cd 0x1f7c40481db001e))) (q (q (w 0x1cdc67b84250aa2 0x6243f0853f011e 0xf2c4068625121e 0x97628c83e70302) (w 0x22c0ed846b0531 0x35442128807020e 0x61c3f9853f011e 0xf9c28c825d0306)) (q (w 0xe8c1ec86dd0796 0x34c0c082db0492 0x72629d80070392 0x9263f880050fdd) (w 0x97618f80fd18dd 0x1d0c18a868f0b49 0x9ae16d82ff009a 0xbc3b986ad0171)))) (q (q (q (w 0xc7c0c08101025a 0x9ac4af8806805f 0xc7c07e812d070a 0x976017825d0302) (w 0x62136c31f1a11 0xe14136826b12be 0x9740c480fd025a 0xbe017831f0302)) (q (w 0x1dcc1cf8c231745 0xcdc2f4896109ee 0x1a7434782db0a9a 0x23341d6820e84bb) (w 0x8c2aa81eb0c02 0x6044b48aa7061e 0x169428c81b90e86 0x1a3c16d86d30ee6))) (q (q (w 0x9741f286bd0686 0x1f6a135c6bf0392 0x202a136c477000a 0x1304618411b8236) (w 0x6740ba8015029a 0x1a6406b830d009a 0x3752141c09d0d3a 0xc3c3a1808f098e)) (q (w 0x46c0c182490506 0x9ac08380f504da 0x6041d386bf04ba 0x30c212ec02f0392) (w 0x23c21287c51516 0x9ae16d830706e2 0x9ac141c743062d 0xa0e183828284d7)))))) (q (q (q (q (q (w 0x11cc3ed804d1861 0x16bc3a18519011e 0x141418317062a 0x92426382db04d6) (w 0x46c0c1825d0302 0x1361d381c9005e 0xc041cf824d0c35 0x153422983370bd2)) (q (w 0x13612e82db009a 0x1d0c18386771a3d 0x1342ba85bd062e 0x1fca026c2db04ba) (w 0x2032126c7e1030e 0x2aea12ec1830312 0xb6c3ef826b858a 0x61c13588068507))) (q (q (w 0x1d0c183808f0506 0xb6c35f85bd062e 0x13412e824d0302 0x2a3453f426b805e) (w 0x11cc403800f00d6 0x17a428c8307112a 0xb6c18b85af0e86 0xc3c145899280d7)) (q (w 0x1c843a185190b7e 0x41c2da83070d16 0x264a141c68f05b6 0xae41cf880705fe) (w 0x3c44a85e912c2 0x2284035828305b6 0x9ac1d3811b030e 0x134017825d049a)))) (q (q (q (w 0x1b2a141c1810392 0x245c53f8d250a32 0x228403586bd0506 0x934135811b030e) (w 0x7241d3804d04ba 0x277c579404d805e 0x284448e406b8c5e 0xc140b486950a9e)) (q (w 0x146404481db0126 0x14414986250fbe 0x2dfc2de857502fa 0x2cc184408985b6) (w 0x76c238846b04ee 0x18943ef8cf702d2 0x2840a08371011e 0x5f40bc8a3900a2))) (q (q (w 0x2ce16d8b7f0b7a 0x1b0c36d83ab1199 0x934059855504d7 0x6040bf808904ba) (w 0x724017811b102e 0x34742884089874e 0x237428f889d1766 0x1afc2de85751982)) (q (w 0x3d40b140b38302 0x2740ba411b827a 0x22c0b1833704da 0x5345ac42838236) (w 0x520a6c33704da 0x114c27b419d833a 0xf6c1ef80050f8a 0x5a4048819d0fb6))))) (q (q (q (q (w 0x50409f88e7029a 0x46c04584cb0506 0x5a40a6816484db 0x9b43a1808f058a) (w 0x22e265808b0236 0x1d0c04f8bd50f69 0xf720a6c3710a32 0x4f409f819d1236)) (q (w 0x2ec48281770e86 0x18fc2aa83470142 0x1b6c1d58911119a 0x153c2a683e50d86) (w 0x132c0a6808b0a8e 0x22e0e480b30302 0x11ba05dc57900fd 0x334418c81610d3a))) (q (q (w 0x1fc2b7817302e2 0x114c2a682db145a 0xe7c28c407f866e 0x33420a6c16302ea) (w 0x6040a6814102be 0x2240c183370a9a 0x22c12480bb00fe 0x2cc04481830302)) (q (w 0x72413588b480ff 0x22e044818700fe 0x233c26181411aa1 0x18b413b8b4705f2) (w 0x1b0c46c89bb0756 0xb1404782c106e2 0xe9c3848a390302 0x60c126808b0aaa)))) (q (q (q (w 0x1fc0e488b5005e 0xbe0448187009a 0x145a026c1eb16fd 0x1fe35f85710836) (w 0x2c32044c7011999 0x8a045cb971606 0x148c14b40b397ea 0x50630c80228177)) (q (w 0x11da0a6c6b7029d 0x1ae41b9414f866e 0x5962ba824282c3 0x254a0b8c25d0499) (w 0x66c0b641738d3e 0x5d60c784bc82db 0x2920bbc3950f25 0x65c05b40a5872a))) (q (q (w 0x60e30e8674816f 0x1b920cec04f1615 0x187c4cc41c986ba 0x93630e88f48487) (w 0x32212ec3d50fad 0x1ad40fc40c984fe 0x96e361825a83f3 0x1020b7c40502dd)) (q (w 0xaec01140418b5a 0x9b615f802284d7 0x8a0e8c1d10045 0xac401141cf839e) (w 0xa0e164802284ef 0x8a144c6150045 0xc84011428b8c1e 0xa461658022851f))))))) (q (q (q (q (q (q (w 0x8a14cc2b30045 0x20c011421f843e 0x21604280228107 0x8a03cc0790045) (w 0x754011407380e6 0xa76192802283ab 0x8a155c31d0045 0x7fc01141f783ee)) (q (w 0x7f60fe802283ff 0x8a0e9c1d30045 0x7ec011407d80fa 0x8be117802283f7) (w 0x81a011c2350045 0x8240f142078412 0x79e10481e683c7 0xcba043c209010d))) (q (q (w 0x26ec3ea42098412 0xac617684de846b 0x148c3ef8c4b12a1 0x2474289855502ca) (w 0xf7c1ee87bd0d7e 0x147c2444165889a 0xb40b287c48567 0x5940a687d482cb)) (q (w 0x17420b2c3df07ba 0x1f1215bc47903ae 0x9bc0f142bb805a 0x8a137c5d10b96) (w 0x1e9c3e742bf8506 0xb160fe85f48583 0xb1e29180850875 0x1afc1ee83df0a2d)))) (q (q (q (w 0xacc6a885930aaa 0x504226845108ae 0x2e52164c3db07ba 0xb22165c1410106) (w 0x1f7c1658019030a 0x5041598d51058e 0x115c22683dd07b6 0x190c57a42b388a2)) (q (w 0x21a40db8862858f 0x2140a0843a8593 0xa2435785d085bb 0x68c1c48b2885cf) (w 0x74c0fb82c105d7 0xadc04282170046 0xf6c2fd85fd0f86 0x301217ac7c507c2))) (q (q (w 0x2fc439a42f78d6a 0x1f0c17b87dd0bfa 0x155c0a784f70076 0x31742c985970ab6) (w 0x1ef41e9818716fa 0x114c26d83dd07c2 0xee40383db07be 0x350c60082a5084d)) (q (w 0x95c165801919c6 0x33dc01681e903ce 0xf740dc83db0f7a 0x201c2288457089a) (w 0xb72152c35d0dc2 0x6dc294858903ce 0xacc00787da85f3 0x79e3e181e70bfa))))) (q (q (q (q (w 0x1f3c013828305e9 0x1f6c00786010f4e 0x1f140f381650c26 0xf6c1ef83dd05f2) (w 0x75c11387da83cf 0x5343ed42f582ca 0x1f0c2fe814d801e 0xbe43e281e705ea)) (q (w 0xbdc3ee83df07b6 0x5320f3c3e107ba 0x1f0a0a6c3dd07be 0x17ec2fe8601056e) (w 0xbdc3ee83db029a 0xd20a6c3e107ba 0x1a4431b86710cc2 0x173c32d84390f9e))) (q (q (w 0x1f0c04287a70ba2 0xf6c2fd85fd0c02 0xf841ee82f70fba 0x1f6a01ac14d03ce) (w 0xd400780bb8176 0xe4438182de806b 0xd4c1ae87cf0d72 0x1f0c2c482dd1446)) (q (w 0xd43e281b70a52 0xd61ee83df07b6 0xc420a6c39105bd 0x2c20f3c6b91582) (w 0x1e3c1ba83c7053e 0xb1c498875f12e6 0x16b403581c11506 0x180444587bd07a6)))) (q (q (q (w 0xb43e140b18d86 0xc8c0d180b1058f 0xd4c1ae83590f9e 0x1b0c26d86db1a0a) (w 0xb72058c0350faa 0xb761ed83dd0a52 0xb7e3ed851d052d 0xca2163c603058d)) (q (w 0x2c440342f587b6 0xb3a058c2dd05ea 0xb94167c7d50946 0xf6c294860d006a) (w 0xbd440380b10fba 0x14a427a40b185be 0x2c4229810507be 0x62469b40b187b6))) (q (q (w 0xacc00c87d50fb6 0x1f3c1ed82cb006a 0xa2415b410587ba 0xad40828806856f) (w 0x4141598346820b 0x114422b844d0162 0x201c6e38346820b 0x16cc11280ba8597)) (q (w 0xb7608280b10177 0x18b411aca430469 0x17ec30085cb0fba 0x11e40b287db001e) (w 0xf7408282dd0f86 0x2c43e283e107b6 0x2c416087c4820b 0xd43ea4105820a)))))) (q (q (q (q (q (w 0x23641a980b68583 0x18043ee81050582 0x1f6a082c7c30bf6 0x1f14082800f02ca) (w 0x2c405d87c30162 0xd416784388177 0x17ec1ee83db010a 0x2ec15987db001e)) (q (w 0xb1205dc0b10f8a 0x2ec16541058d7a 0xf74226845708a2 0x5943e140b18162) (w 0x2c462587de8177 0x192c1ee85f08583 0x792162c7d507c2 0x30dc3c680630f5e))) (q (q (w 0x1f745418acd07d2 0x18bc2c985550eca 0xb43e183d10382 0xb043e282c7194a) (w 0xb2e15980b10fbe 0x85410888811761 0x37144938206859f 0x5ac16889570992)) (q (w 0x1f8c1678057023e 0x1f143de82c70382 0x61400c81810582 0x2ec05887df0596) (w 0x7dc1b340bb8f9e 0xe3c18783c7023f 0xb3405d816b851e 0xb2c0c081850032)))) (q (q (q (w 0x2ee05887df0f9e 0xb2a162c28b0589 0x2c43ef80bb030e 0x2ec45488068177) (w 0x27c205dc2c10f8a 0x1f3c2a684f101b2 0xf3a165c3db189e 0x174a16ec283051e)) (q (w 0xb0c13781e30cde 0x149416542df8506 0x6403180ae8597 0xd4c1e68ba50506) (w 0x1f7c1c7819113d6 0xb1c56b40af8162 0x2e9414f82830032 0x6441a982ed079a))) (q (q (w 0x2bc05887df071e 0x174a00cc2cb100e 0x288c16e40af8d5e 0x6e431680af0f86) (w 0xe3c00c81f30dbe 0x661f083db0322 0xb760c8870305b9 0x62172c5ed10c1)) (q (w 0x21e438740198e06 0x233423a837b0efa 0x72c01f42f58aba 0x11d43f182f505ef) (w 0x643ea855d119a 0x1f6c16588070f9e 0x1ef405887df0176 0xa3c62442f587a6))))) (q (q (q (q (w 0x64446683750506 0x1f6c00c87d50aba 0xbe616588070176 0xb7c336866b0225) (w 0x1f0c357826f015e 0xbd40dc82f90382 0x233431f83750322 0x643ea855d164a)) (q (w 0xb2c40383e107b6 0x663e780bb0fb6 0x21f4057c0db0131 0x44e1ae899f194a) (w 0xd7411180e1015d 0x2be2f5827d030e 0x1f74137c6b50589 0xb9c3e180af0082))) (q (q (w 0x17ac12c827d0226 0x2ee44e387d5054a 0x1ef41e98019030e 0xb2c40383e107b6) (w 0x2ec3ed80b10fbe 0x6416087c48033 0x147c1ee89708033 0x11f450a82188177)) (q (w 0x59401542198b2e 0x201c00c84fb0566 0x2ee05887df0176 0x2660208bf10131) (w 0x8d20b2c2190b25 0x180431687dd07ba 0xf6c23c82b70b96 0x3c2fd801907c2)))) (q (q (q (w 0x1f5210cc0bb0fb6 0x1f74116823584de 0x8643e182250bfa 0x136c0078005100e) (w 0x2ec3ed80b10fbe 0x4161ee81048433 0x17ec16385fd0fba 0x89610c87c507c2)) (q (w 0x41614583e10209 0x1f3a116c25d0cf1 0x49c12ec2b5005e 0x1f7c00c8db3003e) (w 0x97461b426f8162 0x4137896f0636 0x1dbc3a58789045a 0x643de83d30f3e))) (q (q (w 0x1ac2d683c10432 0x4143ee816f0d86 0x1f7c05d87db044a 0x31145b340018162) (w 0x15843468643119a 0x1b0c1e08001149e 0x1f742d680190f7a 0x2c43ef8225020a)) (q (w 0x1222000c0bb0fb6 0x1f3c1ee803b0a4a 0x50400087d5056a 0x6405887df07b6) (w 0x8643e280bb0fb6 0x1f1400c803a8003 0x1f6c05887df0432 0x21a01dc7cf0176))))))))) (q (q (q (q (q (q (q (q (w 0x1c041ee8437135a 0xad401d8525098a 0x1f1400c83db0faa 0x1f0c00080b10432) (w 0x34a462288ba8077 0x91c36185ad00d6 0x14941ee85de810f 0x41610c87c507b6)) (q (w 0x201c2ae8ca90c8d 0x1f6404387dd020a 0x2cc439c84850ec2 0xf4c15a87cf005e) (w 0x2c43ef80190f7a 0x1b0c00080bb0fb6 0xaea000c7c30076 0x1fd2000c0010432))) (q (q (w 0x1d0c5bf403b809e 0x21e14782be809f 0x8a2058c9610001 0xe2205dc29d010a) (w 0xa3c1148be303a2 0x74620a891c820b 0x7460e886a31699 0x1a94348810701a1)) (q (w 0x8966e584de81a3 0x8b6136829904a9 0x10f2123c1fb1049 0x29d212ec0850282) (w 0x224a137c1fd051e 0x94c45542a58aea 0x3ce0798b988567 0xade09a82ff0001)))) (q (q (q (w 0xc541ba86a90bf1 0xaee35e81fd061e 0xafe08480f70001 0xb162a2854b19ed) (w 0x2a63018ba10151 0x288a163cddb18d9 0xe8410342cb86ba 0x8fc1718b051282)) (q (w 0x1ec04280710002 0x174109407b8266 0x1a9454b87a0847f 0x1ae4394888903d6) (w 0x7fc4b242df8722 0xb8408241ff8832 0x9ac13b81e904aa 0xa2c0fe80230452))) (q (q (w 0x7ec3788132820b 0x7a649d82468267 0x40608081d505f9 0x4c409a806f0de1) (w 0xc5429880228263 0x7dc12a4247861e 0x252c1cd82e1061e 0xbd6136822e85cf)) (q (w 0x22b416584530119 0x3c44a88f1036e 0x23c40c68130811b 0x4c6007829d112a) (w 0x4cc011408d811a 0x23c404283928267 0x330c079800085f3 0x1f8c50381a30036))))) (q (q (q (q (w 0x2a940e083c108aa 0x23c40db88ad0b5a 0x225436181171162 0xc8c15a8131001e) (w 0x22b2046c08d10ce 0x5bc07440f3836e 0x22542fe86c306aa 0x2342eb8917036e)) (q (w 0x3a60eb8664811b 0xa7435e82db0629 0x4c604688af03fa 0x22bc0fe829d1589) (w 0x2340988bb910ce 0x1e467a80008263 0xe3c433416f80de 0xc5416d82fb9772))) (q (q (w 0xc0645786bd061e 0x180c00781ab1129 0x4c435e80d3115a 0x24820d5c08d115e) (w 0x81410886f100ae 0x234457830103d6 0x3c44a81ab0382 0x42a098c1310c06)) (q (w 0x1a5c171880703be 0x8143f68131115a 0x42e04688af0602 0x1af408582fb0625) (w 0x2360d5808d115e 0x219a075c45501d5 0x6ac04683231772 0x85c0e982e6811b)))) (q (q (q (w 0x4c630189b68217 0x3c44a87a101e5 0x23411b88b48357 0xb4e1ac82d2840b) (w 0x6ac31f87030ded 0x222439486a503d6 0x23445a86b90722 0x6ae10288af0c02)) (q (w 0x22d43818283127d 0x6ae0d58027011a 0x23c404281410265 0x4ce14e800f112a) (w 0x7f448b80850215 0x8a085c5fb053a 0x4cc2fd810b02de 0x23445a86b9053a))) (q (q (w 0x22d410f82e68217 0x1ae40624133811a 0x8b4099808d116a 0x31614e810b04da) (w 0x3cc0d582cb10cd 0x22b2079c895018a 0x3c2fd86030f4e 0x6ac43380c501e6)) (q (w 0x22b406988ae818b 0x4a2079c6030c02 0x236062808d022e 0x2442062c2470451) (w 0x3312085c3790c86 0x1bb4472890711a2 0x4ce36185ad14ba 0x5be31881c50b85)))))) (q (q (q (q (q (w 0x22ba0d5c55d1ac9 0x71645a88670466 0x1d8a102c02d122d 0xb0c463421f80b6) (w 0xa3c1c883c902ee 0x50432581fe82ef 0x194c0fb81e683ff 0x8ce303894483cf)) (q (w 0x99a123c2690c51 0x77e31d81df07fa 0x4c00b80150031 0x15cc0a486f90d9e) (w 0x4c00042678d6e 0x112009c017002a 0x15e40094015851e 0x15dc009401791fa))) (q (q (w 0x272c00b85a6808b 0x1bc03c8018802f 0x1c6a03cc2e300df 0x218a134c2ab03f6) (w 0x23445042c39b72 0xbee15585ee85cf 0x4a0b2c35d02c9 0x4d2180c49f0796)) (q (w 0x324c1be4135853a 0x52454880128613 0x284009430d8e02 0xc5e32884e88143) (w 0x1cec05180130966 0x28e35b85730e02 0x5de0bb81e706cd 0x3bc07d81e90069)))) (q (q (q (w 0xd6291829d00f6 0x148c042818d0269 0x79e136836480f7 0x27b401887a7101d) (w 0x7a603d85b90282 0x131438081930b4d 0x2aa136c51f0ae6 0x271c12c827d16fa)) (q (w 0x226c0c386e10bd6 0xd643180351012 0x9f405586c713b1 0x61c12c8d43076a) (w 0xd444a431b86ba 0x153c133403583d2 0xd7438083b506ea 0x1c040448c5f0302))) (q (q (w 0x218c01a851f098a 0x7ec10c403583d2 0x4b418788cb01de 0x634042829d0746) (w 0x7a64f6880a8113 0x228a133c00f0112 0x118c4d2431d8f4e 0x13743c28b891192)) (q (w 0xa40a0831d06aa 0x27b4406402986ba 0x17f4014431d85ce 0xc43d388b68053) (w 0x504133831d0052 0x21409a4029806a 0x107209ac52b034a 0x14ac042825d034a))))) (q (q (q (q (w 0x1c040f48141098a 0xa601a8029000a 0xa601480890b71 0x654441853f0025) (w 0xc3c0fd8350806b 0xa741d1818d025a 0x2022044c029010a 0x1b8444a80890636)) (q (w 0xa601488631136 0xb4c1788d3f0155 0xc340f387548113 0x15ec1d181410e02) (w 0xa617d80290d72 0x70a010c02112dd 0x173c2e683e30d52 0xa3c0bb41c388f2))) (q (q (w 0x5de38186b90722 0xb9c40640298052 0x9941cd876c83cf 0x21414e80bb0046) (w 0x2a1205dc1fd0516 0xaf20f4c51f082a 0x976014864b03fa 0xb62132c28b0f4d)) (q (w 0x9944f880bb0062 0x2ec2dc42658052 0x14da132c02904ca 0x1b5c2c786c10aaa) (w 0x2abc33e84a30c5a 0x1c0c325828b046e 0xdc13280290506 0x1f411a426584ca)))) (q (q (q (w 0x1ad45df423580e6 0xaac0fe871c84cf 0x99401482bd85b6 0x6fc0888c6284cb) (w 0xd741da8375015e 0x225c2018187138e 0x32242fb85f31012 0x27840fe80bb10c6)) (q (w 0x2254439889b0d6a 0x224c014828b0c96 0x2702057c26504ba 0x23ac4778267045a) (w 0xa2c32586b50af6 0x2bc05dc7010c0a 0x2be01482bd0052 0x7e206fc0df09bd))) (q (q (w 0x23ec35288f70d56 0x8b63ae880283f3 0x9760838aad0609 0x54e23c837102a5) (w 0x1382132c991056d 0x81a133c0e70b36 0x1bfc006865300a2 0x273c35b86a30d56)) (q (w 0xaf654388ac856f 0xc43c281bb02b1 0x27ac07384dd03e6 0xb0216cc0af06ba) (w 0x181c32c89c503be 0xada029cb4d00a6 0x142c40841df8b0a 0x291440742b78c02))))))) (q (q (q (q (q (q (w 0x180c35b82b701a6 0x1d3439342b7815e 0x11f405587cd0502 0x164c2d9835f123e) (w 0x350c0c38a590b2e 0x2df45a18b350852 0x35ec00f815a8583 0xd3c107821309ba)) (q (w 0x164c055847d0502 0xbc2cb8c5d123e 0x2bc3708b4316fa 0x56e16c84fb166a) (w 0xf9c028814b02a5 0x16140068279040e 0x10a41af83570156 0xbc15b83bb0eba))) (q (q (w 0x13ec59a815b05b6 0xb6405783750dc2 0x54e21680128297 0x3c160853b1015) (w 0x203a0adc0af0dc2 0x93e12780d30a76 0xf9c26e83e304e9 0x269c45f80ab04f2)) (q (w 0x2bc30085fb0dc2 0x137c48f823884eb 0x1d7452c899f09ba 0x1804301824f04ea) (w 0xeec1af835702b6 0xb64057814b005e 0x239c0c7835a8297 0x16dc3f982070992)))) (q (q (q (w 0x7ac2c2821300c6 0x3413c83e70496 0x3c45081290156 0xeec1af835701e6) (w 0x52c45882db005e 0x4a605786e105b2 0x1a1c0dd88d10611 0x83a0a5c6db03e6)) (q (w 0x52c1b08ae30562 0x52e06f826702a2 0x56e43582851021 0x8e64f08a8710d1) (w 0x1c0c1a58c2d0441 0xad411c886a8443 0x92e2fd86010c06 0xc040bc813d00a5))) (q (q (w 0x200c43485e5031a 0x16145c640538dc2 0xa040fa405380a6 0x7d60e089b7042a) (w 0x7d4625805302b5 0x2cd41ba81b30296 0x4a41bf87810ea6 0x21aa029c0af0dc2)) (q (w 0x180430182390b92 0x2bc029814b8bf6 0x1840e640538252 0x83c1098c0904be) (w 0x2b443585b303d6 0x1acc2f2875d0056 0x13ec05786e10442 0x14c12581f58d6e))))) (q (q (q (q (w 0x1b841bf877d0e8a 0x14e0948375015e 0x15615a805510d5 0x16c17683810419) (w 0x1a240c586df135e 0xfac638891f08c6 0x137459a80e704a2 0x180c0d98c4b09be)) (q (w 0x1e2c3a08055001e 0xdfc3be87830efe 0x69c00786010c06 0x4a405786e100a6) (w 0x3c2e488a080a7 0x219c11b88af0c02 0x14e057812900a6 0x137202ac4630305))) (q (q (w 0x1cec0094129990a 0x1adc2b986f90d9e 0xc320c1c1490e02 0xdd42bd818b8e76) (w 0x14e35c80530e02 0x3064198860d048d 0x83626287010c96 0x1a4435086cf02a5)) (q (w 0x15cc0f486f9134e 0x52438080af0d6e 0x54c106834282a7 0xba0a9c0af0c02) (w 0x7a61dc83b306ba 0xac4604420d80a6 0x99c0a88ae3041e 0x8fc112423781be)))) (q (q (q (w 0x7d4056874b03d6 0x2bc37082370d66 0x7d642f8b350d6e 0x219c0fa81d110d5) (w 0x7462c285c9041a 0x219a0fac07519d1 0xe8c0e842378b92 0x7440f481a683a3)) (q (w 0xeca0e8c00f00a6 0x14e0e8805306be 0x2bc0dd836103e5 0x3c11b81a68377) (w 0x83c12f8c0883d3 0x179443580ad03d6 0x1b8411d8221045a 0x7a40dd86b7015e))) (q (q (w 0x95c029800f034e 0x1b5a029c3a303a2 0x69a0ddc6db04c6 0x14c106800f0306) (w 0x52c05740538746 0xad4625815a8297 0x60e057860110d6 0x156c5a686c10a0d)) (q (w 0x290c20184ff0aaa 0x2784433886909ba 0x180c1aa83a30bf6 0x60c0a581a7015e) (w 0x746029820d0297 0x74402983a302a5 0x1e1402a84dc80a7 0x77c0be405582a2)))))) (q (q (q (q (q (w 0x1520a9c5850342 0x14c15382a10b66 0x27410c4055815e 0x63c51c89051632) (w 0x7920e8c4c90b7a 0x1f2409483af123e 0x2df43af87150f62 0x7462c281d083bf)) (q (w 0x77c0f4c7f3053e 0xab42d982a1054e 0x2cd402a8053015e 0x2b8c02d821080ab) (w 0x39c176825102b6 0x1f2426f812901ca 0x6cc3ad87150ec6 0x5440298b7301be))) (q (q (w 0x30cc0ad405b815e 0x84205ac0b50db6 0x31c426e82ed047a 0x37c619827109be) (w 0x21aa094c27f04f6 0xd4c09487f7176e 0x9ec13f82a3016a 0x2cd4029829f00b6)) (q (w 0x2d4a02dc3a3015e 0x18b43f481c300c6 0xa7c057833903a2 0x142c401805316e6) (w 0xa8c3f440b58d6e 0x30241a980b503a2 0x17945bf81eb0c26 0x1b8416d822110d6)))) (q (q (q (w 0x16c35b829f015e 0xe8c02980550b66 0x79202ac055046e 0x2de459087b1005e) (w 0x2cd40ef8b7d0062 0x2d615382a1055a 0x7a2094c2cb1159 0x14c05781c3855a)) (q (w 0x14c05780b50252 0x1d9c0ad412980aa 0x137c62586d505d2 0x16c0e08ae103e6) (w 0x884359405b815e 0x16c0adc02b0dc2 0x4a411b800f015e 0x1ec40f2405580aa))) (q (q (w 0x2de45908429017e 0x77c5be85b30062 0x228415682a1054e 0x3c59a8055034e) (w 0x77a018c053015e 0x15615682a1054e 0x180c0c188af117e 0x14c05780310c02)) (q (w 0x1b3c43a80128063 0x128c076405b8d22 0x15542be858f0026 0x4c31b8d16817f) (w 0x2d3436789c500b6 0x181c56180bf0cb2 0x14c14f80310c96 0x14c05a81a70746))))) (q (q (q (q (w 0x21a202dc00f015e 0x291440140bf8b92 0x3b4381840681db 0x7045708c4b0c5a) (w 0xc4325829f017e 0x2bc02980b5034e 0x16c0ad805b001e 0x3c02980af016a)) (q (w 0x2d62d982bc80b7 0x2d445682cb0385 0x1b840e280af00a6 0x16c45080310bae) (w 0x1e9c069405b801e 0x2d602d85fb0062 0x180c05a88b900a9 0x52c057805300b6))) (q (q (w 0x312c07940b580b6 0x180c05a82bd03ce 0xc6057803100b6 0xa7c051405b84da) (w 0xc5c00940a380a6 0x132c380829f19ca 0x16c12483f50352 0xc402980af055a)) (q (w 0x14e35c80310af6 0x14c00280a3034d 0x54c3f740318062 0x1adc285835d1aee) (w 0x22541d18031015e 0x2c6449d40538062 0x23ec0c782e302e6 0x35dc14f87ef0992)))) (q (q (q (w 0xe9c1ae8209138e 0xc44048187015e 0x31c0f88aee80b7 0x18c40c8213125e) (w 0x1502051c2ad12da 0x28e40c7830103ba 0xc443980a30fde 0x16c05784fb0056)) (q (w 0x14c1d180311012 0x2f140188899112a 0x62029c0310dc2 0x27409e80c300ea) (w 0x5e404b84c311ce 0xd41ce817d1472 0xa84089405b831e 0x1d60c38d431622))) (q (q (w 0x1fbc02d80979012 0x21cc44d835d1aee 0x2bc02988951126 0x184c06a409d8062) (w 0x2fc41f385ab112e 0x2051c27911a2 0x87458c80b580da 0xa7c0c784c902f6)) (q (w 0x35dc1dd87ef017f 0x2c4405180ab06ae 0x1b841ba809d000e 0x2bc44a88991136) (w 0xe8c04e40a38062 0x1c05f83b8813b 0x28c50187ef013a 0x27601880af112a)))))))) (q (q (q (q (q (w 0xd742ca8a150655 0x6447381f48147 0x81c00682e305c2 0x28c0c38809091e) (w 0x1174261809117da 0x161c3f78013031e 0x226c1ae8d770b02 0x224c04e855510e6)) (q (w 0x14c01880af112a 0x14e29d88088033 0x155400c80070b25 0x1e0188895013a) (w 0xdd40fc805b0411 0x35dc3f783a7076a 0x2bc44a800706ba 0xe8c02d40198062))) (q (q (w 0x64048c1871012 0x22541ae8d770fde 0x14a00cc031015e 0x1c44980190eba) (w 0x6601880af112a 0x2022029c1c105c9 0xa84089837500b6 0x226c12c89c7076a)) (q (w 0x35dc3f7801910e6 0xc4057889506ba 0xd746bb87ef0122 0x6601880af112a) (w 0x344118860d1371 0x1a8c0a7895f0002 0x33ec1ec81bf0d22 0x192c00c82db0746)))) (q (q (q (w 0x150200cc031000e 0x14c44b8c8915ce 0x33a2048c45d1126 0xd4048829f0102) (w 0x6040c388090746 0x35dc3f78585141a 0x2bc44a800706ba 0x164a003c0310032)) (q (w 0x642aa8007005e 0x62a003c031112a 0x1c35c87010746 0x16a003c0070af6) (w 0x290c20183a31836 0x34c1ae8d770fde 0x180c44b8a871126 0x2bc00386011132))) (q (q (w 0x34c1ae80970062 0x2a1c44988731136 0x180444c8603112e 0x6601880af000e) (w 0x1c0430282330025 0x6444a40358c96 0x225c5218411006a 0x1c30086031132)) (q (w 0x78a003c031015e 0x1b8439f401993ce 0x1ae4018800710c6 0x9cc30985cc806b) (w 0xbbc05282550372 0xb44352869705c2 0xb7c4448aa9112e 0xad419183910e06))))) (q (q (q (q (w 0x1ae4003886306a6 0x218c381814d0062 0xc435c8899000e 0x184c5f48ab680b7) (w 0x12ec381870b07de 0x2a41a982ae8103 0x20444b8a8300a6 0x4542aa8c451aca)) (q (w 0x218c44c860110e6 0xc444980af000e 0x584009852f08ba 0x16c404852d111a) (w 0x218c38186b9006a 0x4a01ac031000e 0x35c4367888d1056 0x1c4318703072e))) (q (q (w 0xd601880350c96 0xd4029c03710c5 0x2d84003c031000e 0x3ec3ea40318b0a) (w 0x284060403581de 0x4a02dc18f19d2 0xa44674805b096e 0x9ac13b88c68103)) (q (w 0x25e0e982168123 0xf1a04ec13f03b1 0xbda013c1a3004e 0x63c04040a185a6) (w 0x95417083128103 0xcfc00c40a38e86 0x200cc3ef0a82 0x5aa052c77507f2)))) (q (q (q (w 0xa3c35f80910322 0x15442a480128123 0xd641b0875a8153 0x2f4c1638000815f) (w 0x133435f896112b6 0x2ecc00940bf8a36 0x237401c801281a3 0xa2404b40398a3e)) (q (w 0x2dc4dc8366812f 0x4a05bc5b10c0e 0x118c49840ed8a96 0x45656687168227) (w 0x4a646686d9007d 0x1a4427c414b8ac2 0xa3c11a8104829b 0x416370826f05c6))) (q (w 0x2ca20a9c4c50481 0x149400b415b8322 0x16200bc707098a 0xe7c63b4059830a) (w 0x2c610080b082c3 0x267458784230be5 0x50435c864b03fa 0x2d7)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9798992004),(1,139649050722388),(2,15100207189),(3,2089172),(4,548888),(5,1777731),(6,17114218662),(7,6980034645),(8,15369674805),(9,14631420108),(10,15101075496),(11,123709353894048),(12,71335072956955161270853673),(14,17593863946245),(16,3837386693620959092741),(17,8560118009300832550952),(19,7121298999746992742440),(20,140203169316904),(21,8412152194057900466201),(22,1876181),(23,4362502177),(24,2089175),(25,980480551227301172845364903953),(26,1143998427991949438),(27,1843393),(28,135255031472332),(29,125354191388688),(31,3910998008641085620268),(32,463926289104052231),(33,1013431976446320848),(34,1148541615004664012),(35,67076719624269),(36,32040297778966558713430092),(37,32039153918680209994088487),(38,118210252128295),(39,118209446772902),(41,123709285892160),(42,32040224005498312501633065),(44,436862909226819591),(45,981899079788404872),(50,7248248883),(52,117108995465268),(53,67077122334797),(55,689131016530862120),(57,9195020328),(58,2150175604651270268314617962111001),(60,806228455133192232),(61,14429659176),(62,9195003944),(63,1040455223410835663),(64,119856499327016),(65,9731907624),(66,10268778536),(67,1044941227563221032),(68,2555846084784310597054940416671764),(69,172883715272948066173715475661048672256032),(70,123155570753623),(72,14429986856),(74,14429986868),(75,8449437544859045003304),(76,2109625644955678720665829318475780),(77,38387305919400151960002577),(78,855786744746025104),(80,38387305770773117046997012),(81,135252279673004),(82,7969961801733610045586),(83,127007888449601),(84,14832804046),(85,4649056922773817245740),(86,864782396376481844),(87,1783483730649063470),(88,15101239430),(89,8560329651540653170728),(90,80274080735364),(91,127008962519193),(92,828757999954894900),(93,140203236532264),(94,302088200883787141713769283634),(95,1761493),(98,9076843020544860291112),(100,572014334193311791),(104,1108004270019035340),(105,15504023604),(106,1044961022799355956),(107,137454054760658),(111,5704687635),(116,1031425479670136872),(117,683379777538968327888585269252),(118,1013431426824708302),(120,84122639949876),(121,1008864047334326313),(122,10000425012),(124,117107988783156),(126,10268876852),(128,6936804518167793008680),(129,53332153073743),(130,9408879934463071920168),(131,10000310324),(133,69825901109295),(134,117107988668468),(137,2211045117290069521017846190424108),(138,8214633412139372890757624307531780),(141,990895282853142580),(142,391835709247488007),(143,106115557023784),(146,118211795427380),(148,4685950427964069330988),(149,15101255888),(152,454892702644117542),(153,21103644626026188297274718012517597228),(154,15100747816),(155,172881056735802094290874000286575810265134),(157,145691330953243),(160,1908776),(161,14698053779),(162,8254824493),(163,959350290560901144),(164,140202833731774),(165,38387305892383501863829548),(166,1130524467246309524),(167,81922609545268),(168,483381),(169,17114603733),(170,1013427578130858008),(171,9445881507354093748432),(172,490947339595644932),(173,869299194036617390),(174,1843415),(175,123709353992340),(176,123708951093408),(178,436885452101165088),(179,1004423675800354956),(181,9408879930066368364584),(182,12953198727),(183,468429893160837165),(184,1008889889078911009),(186,13758505095),(187,17114341416),(191,12819038232),(206,125356137914468),(211,140202094542912),(213,4685936918815997894663),(214,972883634733392017),(215,490925348289355796),(216,14295769241),(217,5704802357),(218,125906698272808),(219,15369674905),(221,999469),(228,73751264200036356721221693),(229,69822545502228),(230,10773348927599370608644),(231,95118829191208),(234,90718635196456),(235,125905154768936),(236,855775748757332112),(237,95118829854772),(240,1031441972680376372),(243,123159664394264),(246,1148548762098589886),(251,11745419304),(253,11208286248),(254,15503515688),(255,140203235794984),(257,117656200593472),(258,1035951073892573280),(259,1035923583015108649),(260,864792843481686057),(261,140752589643984),(269,1143996227424780312),(270,9408776314285026508852),(271,2150093891843337966134717159907335),(273,2150185501824687082370019671310342),(274,1824004582758621190),(275,56630687997993),(276,8560118003803140194344),(277,1220693),(279,8560118009300832780328),(286,3689691127350883926025),(289,33551455035463848864268334),(290,4095636603756207259692),(294,32946918338680239438708780),(297,8523710524),(298,12483674284),(300,35737685041184),(301,69823350931503),(302,73752592410659409078820916),(304,4021840612566875078672),(306,7969849224937535119506),(308,118206560108584),(321,12953460776),(324,15638241320),(325,15638257704),(326,1013427027905290292),(327,12953526312),(330,3837386676580475330592),(331,972895726811005060),(332,11879702568),(333,131401304367238),(334,12416393256),(338,1013432525932642388),(340,14610298719827592028177),(341,12415565864),(345,1144031960344739900),(346,1581108),(349,8523224494210546327592),(351,14295408774),(353,963886881375584320),(354,8302030245798761136152),(356,864775247806234688),(357,55529699713065),(359,2150192940042986813777729930002440),(361,3959857172),(363,1098998720098902164),(365,1466420),(366,140200686108712),(371,123159664861280),(373,7121271971552024690841),(378,8560118007651565338664),(380,869278847165169704),(382,846777896022474804),(383,104465953792135),(385,9002839868169239298100),(386,9002857882567748780084),(387,101166680678452),(391,12752191654),(397,4649056941465984737305),(399,12416393268),(410,2109578592655568337670221215186950),(411,14295408692),(413,1013431976244936864),(415,990906280989720749),(416,311992928832496105195600969769),(417,1035951623716372582),(419,8302016735550037934284),(424,84122639843412),(426,6107619413),(436,1842030526073380910),(449,549494684507324453),(450,116008745599028),(451,15906668685),(475,31435871794158843229233184),(482,8449622214436684669076),(488,486445941139087401),(491,262474421489161483201370275844),(492,127006345150599),(498,1144038014773264510),(499,140199410892852),(508,118757994471557),(509,127558852821127),(517,1468220762757849094),(518,1468229558850871302),(523,123709890871429),(528,1035945575865442438),(534,134155788370125),(536,130857387729111),(548,15053020595190753755202),(549,117112150016204),(553,16443416628),(556,2555846084784310768201623002365996),(564,1035953271506542656),(570,69825498636335),(572,16443547700),(573,5839134799),(576,8523472967),(578,67076987822125),(582,53332421566486),(595,53331481591825),(598,1026944425064693846),(600,14430101657),(630,982950687764323439362701410308),(641,1013427578131185728),(645,135252682154036),(650,1108019661100974132),(652,12685000756),(669,17114013748),(670,140200686092474),(671,1148531717184946321),(691,1010191112170150298344103624736),(710,123709890871443),(716,436884902143983641),(722,9002839868169843277876),(727,135252279681076),(734,14429610036),(736,15503843494),(750,67076786135059),(756,959367887646474292),(757,436884902144024601),(767,486445391383175204),(784,58830784634918),(787,5839118358),(789,968358592548855860),(793,1031425481684066356),(803,13503588686185123004494),(819,140199611998260),(854,135251675521076),(870,8523210791),(876,8523595823),(878,15503605935),(893,1148541614937571541),(898,1013430326977044532),(902,122058542678163),(904,1787965337157812228),(905,9445804950009255690412),(907,1823994134176776196),(908,1842008532686258180),(913,15906349183),(919,3252501),(920,117660696969302),(924,69823350923296),(926,3219739),(929,1564844),(931,3252517),(934,3350821),(939,1769972931565568044),(940,1787960941393371154),(941,1783483730447679532),(943,1819512527466643500),(944,1842030525603495980),(948,8302030245798761463872),(949,722988418703555085364703068164),(954,968361891083747463),(955,112710210723974),(956,382845004546236437),(971,3252551),(972,76770553104707838177558604),(973,3318087),(977,14610298737421724516418),(978,32040297616812779986280454),(979,1044961013336121397),(981,57181383303245),(989,468430990793498671),(998,123314344760838651036319788),(1009,3959857188),(1022,125909182128261),(1034,15089828501747556081668),(1036,436871705521209361),(1038,572014883949494359),(1043,1148545463630962895),(1047,436871705521192977),(1062,3984965149811403989012),(1086,2150098844208105591415721020260358),(1093,572024229798355023),(1102,1013431976446238880),(1108,15101255893),(1120,884787),(1124,56631359103055),(1125,101165808427141),(1126,8523595838),(1132,1040444),(1137,828750302635262087),(1139,12483698833),(1144,119307280056404),(1145,119307280056406),(1151,977386682524008512),(1153,70126110248360382821957830),(1155,8523726942),(1160,8523726910),(1163,1035953273654026336),(1167,53332018831392),(1172,14429618323),(1175,468400752277233669),(1176,262470492037476332793191841836),(1182,135255434215631),(1187,876594),(1192,4685950429615349989401),(1199,14094074003),(1200,1745043),(1206,292756517445337105),(1209,69825498669118),(1211,855771900131041422),(1217,53331683188761),(1220,118761551667348),(1221,972865490711117969),(1224,972878685320454277),(1229,743151116342337574),(1231,391835709717291015),(1233,981901280825409620),(1234,32040223973969267557703684),(1235,126459138875433),(1236,14899749018),(1237,69825498636358),(1244,127558852821167),(1245,1040492),(1249,9445804950009255952588),(1252,10805075984),(1257,32040297760945562395926534),(1262,1071984268622536753),(1263,8187912261),(1270,46733606690841),(1272,4362510356),(1273,144296839433610434885571216589253932892164),(1281,436884902143926289),(1282,8523538511),(1283,144297005627654915935194551739055584886788),(1290,745532),(1294,238708374114467845),(1297,55529364168745),(1303,1040437078246555688),(1306,118759605084308),(1308,14899576977),(1309,29139474259987),(1318,292756517445353489),(1324,382828510462550021),(1344,122060220711059),(1345,463926291520200745),(1356,1013430876934627488),(1362,463926292795170823),(1372,1040455223477338247),(1374,1144040764491153513),(1378,12953518246),(1382,3837386660635610390535),(1389,292763115857453076),(1392,59380608049188),(1393,2150190453584585897409895756611588),(1394,752158315597078564),(1409,69825498669088),(1416,35737148137504),(1420,936845490254913669),(1426,69826371133527),(1430,876604),(1432,571992889958408224),(1434,107),(1436,571992341276426286),(1440,69827176046639),(1441,696387),(1450,32039854998555396720312336),(1453,25389877416323669033009156),(1467,486445941273698372),(1468,6778691661),(1470,532539),(1471,118210252128422),(1474,69825297129531),(1476,12885778485),(1483,572024229395554336),(1484,972883633122779284),(1487,25389877416324768745963524),(1488,3837377657284981891077),(1491,5704917069),(1492,15503909077),(1493,47833453633555),(1494,12819341489),(1497,135254628827351),(1500,8523358261),(1501,12953534641),(1504,122408425186410819356295234),(1505,119688342092277903713206338),(1521,1040435979876712614),(1528,3837386693622905561120),(1534,468430992672694351),(1537,69825095983126),(1570,51682885181459),(1573,5704687641),(1575,15101239489),(1581,53332421566496),(1586,15101255873),(1592,8187977805),(1594,1148545463832297679),(1596,55529833930793),(1598,69825498636355),(1620,572010484829118496),(1630,118761685901447),(1632,15101255815),(1633,972878685320454279),(1636,1153045214564941984),(1637,628941247698933842577433174152),(1641,1013428675763445908),(1645,1013431976714764496),(1648,15089733919008555704326),(1655,88859885128367218314510342),(1665,7600927857560291246223),(1666,8187715629),(1668,828750302635262097),(1681,12349464742),(1684,2576128491667288936085707345477676),(1686,3468379737510098706453),(1691,69825498636320),(1692,572010484829003801),(1696,137451705696443),(1697,436884902009765913),(1702,19948751844240868136501252),(1705,17114554581),(1709,1026937823028871192),(1712,1044953874766004359),(1723,436884902009708561),(1724,69825498636350),(1733,972878685320454291),(1735,135802438254779),(1736,609138438975003871654756229207),(1739,123707407409288),(1765,14942245541958624911366)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2749055 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x2eea037c06f0259 0xc3c1e382cd013a 0xaea04ec1a3071e 0x1e4062412d853a) (w 0x1af414581fd062a 0x25840374079853a 0x1be07f829d031a 0x992062c39f1995)) (q (w 0xe3c5cc8d0312ee 0x1cc00041738646 0x312c44f407380fa 0x2b8417686de80fb) (w 0x2c6405a80c082f7 0x96c43e40b5831e 0x60617088e68183 0x10820c1c02d101d))) (q (q (w 0x21ca0c5c4351ac2 0x12c2f141a98366 0x7dc188404b8bc2 0x19603282f08367) (w 0xfc46682451221 0x230c01888a48373 0xd843188252837f 0x1f4c5e186468387)) (q (w 0x2294048886a838b 0x72c16981b883a3 0x74e13c815a8397 0x22c20eec38f051e) (w 0x21ea0efc61f164a 0xc443241e398fa 0xc445a41e590e2 0x54c1a141e99142)))) (q (q (q (w 0xc444741f39186 0x6bc03241f590ee 0x1b34098406586c2 0x228a0d7c6c31682) (w 0x2020fcc8bd0062 0x1cc55c40818106 0x20e29289610162 0x7b663a865703d9)) (q (w 0x7fc05482bf02d5 0x228a0b5c1fd0b82 0x190420541ff805a 0x1d7c3cd804b19de) (w 0x8a025c7570e9e 0x25840ad807303ee 0x2011c28f071e 0x66c166816d1632))) (q (q (w 0x5b6141802282b7 0xa2c5d4819b90ca 0x24444941d183a2 0x744100cc4b10c6) (w 0x12046968ca883a3 0x54409b420d8aba 0x233402380a1041a 0x31f40ef855d08ea)) (q (w 0x2ee4361858b03a2 0x1c0168104826f 0x21ac0bb88c2820b 0xc147822883a3) (w 0x2584039816b10e2 0x7441458c4b03fa 0x1c44f41d1826e 0x4dc62581d1042f))))) (q (q (q (q (w 0xe9c5c4831a83a3 0x7b46a980128433 0x4dc10c81d08443 0x56e264815a826f) (w 0xee434803b0fea 0x66e0a080bf0335 0x8020e8c14102d9 0x544055419b8336)) (q (w 0x350c12c827d1772 0xd740c385eb1712 0x2362100c19b074e 0x2840708711015e) (w 0x15745dc8c45119a 0x6ac63e81df08ea 0x311409c40af8b16 0x4e62ab86c50a66))) (q (q (w 0x6ae2ad847b0b29 0x7c13088c105e5 0x129c224401f80be 0x7e00f88151a9a) (w 0x165c2ab84fd08b2 0xb4c05781ab0b26 0x4840878111024e 0x8b6016803a80bf)) (q (w 0x164c2cb8557003d 0x43c464805f0bfa 0x7e09381210222 0x33a010c1c70041) (w 0x353403382d50276 0x155c27e81230042 0x1cf43d640218812 0x1eac5aa84ab0272)))) (q (q (q (w 0x2bc22c80210b1e 0x40a010c06505a6 0x16b4010805f97fa 0x312c0578217045a) (w 0x86032801f030a 0x61401085fd0459 0x2bc10b8065003e 0x205402c401f9896)) (q (w 0x129c2b380e119c2 0x2d543d5822c8043 0x842c985970aae 0x312c05782170356) (w 0x841164059803e 0x7c62580af042e 0x8b2033c0590bfa 0x19c2ad8595094a))) (q (q (w 0x2bc10b80590bfa 0x18bc1eb40599896 0x384116845902f6 0x3412033c15101b6) (w 0x17c03340cf828a 0x33c11685fd0b5a 0x1640c28119091a 0x312c0578217003e)) (q (w 0x7c0e8885e803f 0x80462580af042e 0x2bc10c8b35026e 0x219200fc1370402) (w 0xdc4324059989e 0x112c06b801280bf 0x14940af8a99029a 0x22d2033c1930a9a)))))) (q (q (q (q (q (w 0x40e4578867020a 0x772082c15310e1 0x336a08cc8670506 0x140c2e085250ed2) (w 0x131401b886b145e 0x72c36c85550232 0x2ec438411989f6 0x464081803710d6)) (q (w 0x2254145816c8177 0x218a081c8af10ce 0x4660338015802a 0x2ec06c80e50206) (w 0x225205dc19b003e 0x8e14181410046 0x31c440e81d31a51 0xe3c1478023001e))) (q (q (w 0x1b0c43d88670506 0x21a2081c06505a6 0xdc234885f0266 0x2dda091c5d7005a) (w 0x11a443489df0c5e 0x14c01680370246 0xb4c0a58103000a 0x40e36185d700ca)) (q (w 0x39408c802310cd 0x22d2011c10301b2 0x412081c86702ee 0x4160028053006e) (w 0x66c05d80230206 0x31944534023803e 0x5c44d40bb90da 0x22c40cf80bb000a)))) (q (q (q (w 0x5e00f802310da 0x62c2b683ed0025 0x13fc088840c8047 0x2ee22285611806) (w 0x7ca081c0d900cd 0x3dc03980011572 0x85c29280670212 0x5c207bc4fb000a)) (q (w 0x5ac00341098102 0x3dc45788b50233 0x3de00f80171772 0x27c40028103042d) (w 0x2040b880988247 0x21ec07080db1aa6 0x1c102802d115a 0x2ee409185d7116a))) (q (q (w 0x26600b801f01ee 0x2241da8d530211 0x22b42d6816f0132 0x22d4003802d040a) (w 0x3dc2eb8bb90246 0xd741d3801f1712 0x227401c4099802e 0xa9428f86bf0326)) (q (w 0x39408180399126 0x2fc44a40f78132 0x39407b81039142 0x3b200fc099003e) (w 0xb437d88270a8a 0x7c4f840998282 0xb2c0ff4017802e 0x22a400b80591152))))) (q (q (q (q (w 0x1664f68038803f 0x7c02c815d00bd 0x25840ad87f0803f 0x2fc4508865105e) (w 0x4540dc40599772 0x6bc0e187e30ebe 0x21dc45181c10c06 0x2ee401680bf166a)) (q (w 0x16602c80db01c2 0x17e02c8c4b1129 0x2a0c2ff89730225 0x1f8c0dc803f1116) (w 0x1b0c0e081af0386 0x26a42aa812881db 0x20bc3f7815b027a 0x2ee4431806505a6))) (q (q (w 0x1bb40a8803e81ef 0x2b3201fcb350d86 0x1d7c38b88d905da 0x54430080db01c2) (w 0xfc31f84311132 0x2ee407688971126 0xa6a01fc1a9166a 0x15540be8a8102b6)) (q (w 0x10c41fd863f120e 0xe3c0c884150b62 0xbb436d41098c26 0x226430081ef041e) (w 0x33c01f8b410212 0x224c431889701ee 0x2ee436180ed1896 0x16402f8b350352)))) (q (q (q (w 0x4ca01fc01f002e 0x1f8c0dc814b0c5e 0xb2c0d781c307a2 0x30202cc1c10c06) (w 0xdc434405f86ba 0x16602c8bb9005a 0x16463c802d10fd 0x19402f4059966a)) (q (w 0x2ee402940c1823a 0x5c01f8059000a 0x18bc09981b880a7 0x19430181af109a) (w 0x1c34000405985a6 0xb442aa801b07b2 0x2f402489a5115e 0x31c40c88601140a))) (q (q (w 0xb444a800f09c2 0x1b0c433838f115a 0x30403282d30296 0x2bc0e5401b83be) (w 0x52c02c801b08ea 0x77c03282d30182 0x1d6c55287108037 0x6bc0e187e30372)) (q (w 0x225401688ad0382 0x38407281df1772 0x1e5c05d404981b6 0x83402381c50486) (w 0x11d4592855d015e 0x77c00d80490d86 0x5c01f805303c6 0x350c12c83408037))))))) (q (q (q (q (q (q (w 0x1f8c1ae81870bd6 0x2fc101403f8382 0x2cd401681f9007e 0x126003807c807f) (w 0x5c00f81e9007e 0xb2c082401f8036 0xb40a988bc807f 0x7c0028217007e)) (q (w 0x1d201fc0170036 0xb41ae88ad10fe 0xfc00f80170596 0xa8c4f987a480a7) (w 0x287410a8211133e 0x56c3fd8063030a 0x21c4511836112c2 0x28ec3018c79116a))) (q (q (w 0x16a02cc1c10fc6 0xb3c3f480570992 0xaa450e84ec80af 0xa7c02b8063030a) (w 0x1f8c51d860318f2 0x60402b405b8382 0x7ac03183110fd2 0xe8c02d8131042a)) (q (w 0x180c43382091aa6 0x1f8c00d80590d72 0x7c01f80530382 0x1b446a04057802e) (w 0x15c1c7805b8a7a 0x5c02c8a2306a6 0x14c01f801f0036 0x1c44252803280af)))) (q (q (q (w 0x287406d8021133e 0xec031882f030a 0xb402b88ad10fe 0xfc00f801700a6) (w 0xe5c1a9805a802f 0x5c5c48b2d118a 0x5e00d80490036 0x5c01888d9102d)) (q (w 0xd7404888028037 0x6e00b880b0036 0x6c27d808302a9 0x5040598017101a) (w 0x46440b401f8036 0x88a00fc017003e 0x2c4033803d01b2 0xdc401835d04b6))) (q (q (w 0x13ec0aa88130012 0x20340aa8183002e 0x8a010c01709f6 0x8440b8099104e) (w 0x5542628525005a 0x50400d84fb101a 0x200a010c017003e 0x5c0a08bb902da)) (q (w 0xce40e800e8047 0x157401980231011 0x8400b801f1022 0x9407540238036) (w 0x1e8c3f186c70e5e 0xedc25380890156 0x5c40d583b5142a 0x204c6a980810fc2))))) (q (q (q (q (w 0x60c2d6816f0b16 0xd7400f8811028e 0x1c26d80091006 0x8400b8023102e) (w 0x205c0bf82dd0036 0x203200dc0170046 0x200a00fc01702ba 0x6c0c182cb189e)) (q (w 0x5c406801f02aa 0x245dc80ec803f 0x205c010c01f1026 0x6c00b880f0062) (w 0x87a011c0171016 0x2b8c10782110192 0x137c17680e7140e 0x1e9c40980090c02))) (q (q (w 0x1b0c36d81510c26 0x205c00d80df019e 0xb4404880b0062 0x2042012c0170046) (w 0x1e9c40180250212 0x8c01688090c26 0x5c4058031102e 0x5c010801a8047)) (q (w 0x8402d88168043 0xb2c401835302fe 0x8600b801b1446 0x18045028c710f31) (w 0xd54007855d0d86 0x60c0038809102e 0x6c00b80230042 0x6e03c8017803e)))) (q (q (q (w 0x140200fc06f002d 0x26ac2ae84df0ef2 0x148c25880d08043 0x9c08f830e8047) (w 0x25c1754025853a 0x21c4043828303ee 0x2142fd8abd0f4e 0x7c014889f001e)) (q (w 0x9e00b829d0036 0xb0a019c0211131 0xcc5dc855d103a 0xce013801f0036) (w 0xcc17380851b2d 0x92019c017053a 0x5c1418d7906ea 0xca012c033004e))) (q (q (w 0x94173800505f2 0x2ee44554025802e 0x6c00f8029004f 0xd4c04e4033804a) (w 0xee00b88ab11b2 0x5c14e803310ca 0x6c012801f0052 0x6c03d80168037)) (q (w 0x1dd449482968037 0x5c00fc18d07f2 0x1ddc01e805e804b 0x8c59a81170012) (w 0x36456d80170d7e 0x92011c0250036 0x2fc01188630456 0x1fec0c481648047)))))) (q (q (q (q (q (w 0xd465e801302ea 0x2ecc01881170012 0x22d401286bf002e 0xc427d802303ca) (w 0x961ba804c8047 0x8e00b85230045 0x5c0118521003d 0x3ec6608000803f)) (q (w 0x5c011801f01de 0xc8c0d68172803f 0x5c29181970962 0x356c033401f803e) (w 0x6a011c117036e 0x262a014c35d1aee 0xc60d080ff0a52 0x7c00b80290fe2))) (q (q (w 0xa400380268053 0xc8c01d4027803e 0xb9c0138865034e 0x112a013c017003e) (w 0x1abc1e284f31532 0x149c2a680ff034a 0xb2c00d4029802e 0xcc01488a28067)) (q (w 0x9c2c5873110ca 0x2ee44324029803e 0x9c1f2858b0e62 0x9e00f8029000e) (w 0x5c0db82cb0fe9 0xb9c00d835d1aee 0x5a014c017003e 0x8a014c0290062)))) (q (q (q (w 0xa400d80170596 0x4bc03880008047 0x3fc47f896107f2 0x5c0d88029831a) (w 0x8e0118027001e 0x8c0038bb9113d 0x19fa018c027001e 0xb3426483c70e46)) (q (w 0x9c0078007113e 0x8c01882c30646 0x2019c017003e 0x364465813d11c6) (w 0xcc0508ac503b2 0x2c941ba863f0346 0x184c17384751af2 0x226c003889f006e))) (q (q (w 0x7c01882c30646 0x9c0078023002e 0xb9c07688968067 0x45c00480370066) (w 0x226c003889f0036 0xc41618027001e 0x8e00b801f0046 0x136c0d880a70591)) (q (w 0x444d380170c06 0x62008c0230036 0x219200cc6350976 0x229444987a7016e) (w 0x8c30085fb002e 0x9e00f80110036 0x16c435e863f1b21 0x17ec44f8899164a))))) (q (q (q (q (w 0x1c00d80230c02 0x21c2018c0270022 0x5644dd88c3016e 0x137c26e80cf01ce) (w 0x17ec00b80310f4e 0x6c01186010c06 0xd1a018c011000e 0xd442c681430032)) (q (w 0x1ff400086bd127a 0x16c41fd8027000a 0x5c01882e70686 0x6c300801f0022) (w 0xb9a00cc0230bf6 0x228c45e80050042 0x440038019112e 0x6c00f80230c06))) (q (q (w 0x11841264011802e 0x660088334802f 0x202a00dc64d0025 0x49200fc01103c2) (w 0x2eb417f40218022 0x7ec155822f0452 0x7ac00c40238022 0x6342de80a4804f)) (q (w 0xc6008852301fa 0x4429180fd1469 0x165c2ac80168067 0x49a00bcb970b26) (w 0x63c10e403580c2 0x1dc000403b8022 0x440ed403d80da 0x1260088302807f)))) (q (q (q (w 0xc12026c011060d 0x4417e40538022 0x166008833680af 0x3e202dc01101e1) (w 0x44086405f8022 0x196008845280c7 0xb6a036c01108f1 0x440e6406f8022)) (q (w 0x1d6008851480e3 0x14ea03bc0110a31 0x442d240798022 0x1f600885ae80f7) (w 0x1d62040c0110b79 0x445ad40838022 0x21e0088b9e810b 0x17a2015c0110055))) (q (q (w 0x4431540898022 0x25e00886328123 0x1ab204cc0110ccd 0x443b5409d8022) (w 0x29600880ac8143 0x2e2053c01107cd 0x4406a40ad8022 0x2c60088950815f)) (q (w 0x2ce2059c01101a5 0x4403440b78022 0x2e600882b480d3 0x53a05dc0110709) (w 0x4414640bd8022 0x32600887048183 0x252067c01101e9 0x4418f40958022)))))))) (q (q (q (q (q (q (q (w 0x34e00880fc81a3 0x75a06ac011020d 0x440ea40d98022 0x37e008811a81b7) (w 0xaaa017c011005d 0x440e740e18022 0x39e00881b481cb 0x402074c01101d1)) (q (w 0x4413440eb8022 0x3be00880f281db 0x142a078c01104b9 0x362c00040118022) (w 0x912079ccc31322 0x2334488835706be 0x35400040f591b2 0x1c640f880a081ab))) (q (q (w 0x28607180dd0e9a 0x7a2071c0071155 0x205a046c80d011a 0xf406140f7800e) (w 0x33c000408f811e 0x384074806f012e 0x36407382890046 0x5e00b89ba8047)) (q (w 0x21cc2d988951622 0x8c017802d0d86 0x85c27d8039012f 0x1b0c00b4039805a) (w 0x3440698074802f 0x16cc00b880d0187 0xbc58886bf00da 0x5a06cc0090046)))) (q (q (q (w 0x2b3411240179686 0x21ec45780ef01cf 0x164a074c0230166 0x3a45a1891f1782) (w 0x1d1c06c8a5900e2 0x1ce4598875b0ebe 0x2cd401785b31622 0x3660ae80230072)) (q (w 0x1afc061c06d0185 0x28411e87ba81d3 0x1f3406e84dd0156 0x2df423e84df0b32) (w 0x247c4c1859300aa 0x18040fa8b350b66 0x36458884fb037e 0xbc01180b30072))) (q (q (w 0xe40ae81e88073 0xb427d80e901ee 0x89c461403981b2 0xb410b80230166) (w 0x1c40734055800e 0x1ce43ad875f0e8e 0x18045988a591622 0x224c01785b301c6)) (q (w 0x229443b8b35005a 0x8c01c801f0166 0x3440e488d88143 0xb40368809042e) (w 0x89c40840d980de 0xb9a06ec0230166 0xe40178d37000a 0xb406c80dd00aa))))) (q (q (q (q (w 0x58412a40398142 0x35c21680af1346 0x1a6c34e830b1b1e 0x184c016806d0d32) (w 0x18dc51c406d8326 0x24442aa863f0cfe 0xab41d487ef119a 0x13143098023053e)) (q (w 0x18403840af805a 0x8c2d98213041e 0x35e037831880e3 0x7ac06b806d061d) (w 0x2bc1dc837500e2 0x23643ad83530e8e 0x2cc404b87391622 0x226c44c82170c02))) (q (q (w 0xe4059802f005a 0x5c07740398046 0xbc2d9800f1622 0x1405080390046) (w 0xb402a80a10072 0x180416140178142 0x13ec05c803990d6 0x5c01180b3005a)) (q (w 0x254061880280ab 0x5c02a801f0d7e 0x218c04a8892803f 0x93202ac017005a) (w 0x6ec445855918e2 0x16cc36180b11376 0x217c00f8055166a 0x5c43380b310d6)))) (q (q (q (w 0x2e400b886502ba 0x21c404a88aa803f 0x5c0168007003e 0x2cc0168038803f) (w 0x7c27d80170046 0x63407940178172 0x3ac000401f8a52 0x34407280ac8047)) (q (w 0x3ca016c6bf013a 0x280c3f781950a46 0x441ba8743005a 0x15a016c6bf01a2) (w 0xed40728353017a 0x1f418980a306ea 0x202401580e101da 0xbc03780bf005a))) (q (q (w 0x122016c0170d7e 0xe6032806301b6 0x31200fc0d1003d 0x2243f88073031e) (w 0x1b0c5cb809b12c2 0x7c405802b01c2 0x1b84016889310ee 0x5c0178b3500de)) (q (w 0x402f8074803f 0x1bc07080ed0072 0x40a016c6bf00ca 0xac401401f803e) (w 0x219c4328021005a 0x7e00b801f10c6 0x1afc037817f0625 0x1dc011402181c2)))))) (q (q (q (q (q (w 0x27406980bb12be 0x3b407086bf0042 0xd2407282548043 0x402d809100ae) (w 0xbc2c9402381d6 0x1b0c1b486da805b 0x157c2cb8ba70892 0x2c0c5988009005a)) (q (w 0x1d0a010c021005e 0x2041898001009a 0x3b407086bf00de 0x8401cc02b005b) (w 0x8600b801f166a 0x34407680770045 0x1afc406809d0022 0x34c0d08d088047))) (q (q (w 0xee415687f301a2 0x203400883750046 0x13a008c02f0d7e 0x95c15381bd15ca) (w 0xe0c270402380de 0x372c3888121019a 0x126109820f00ba 0x94c31684c90d01)) (q (w 0xa7c15683a90fe6 0x18fc5bf81eb0092 0x2334483870906ea 0x8c3af875b0d86) (w 0x21ec456806f170a 0xbc5988a5901de 0x13600b86e10022 0x13240c7808f1471)))) (q (q (q (w 0x20414f82ad0fe6 0xee40128048809f 0x1ce43af875b009e 0x1342aa80230d86) (w 0x21ec4568b3500de 0xb45988a5901de 0x7c0108011005e 0xcc4014011802e)) (q (w 0x219c01c880301a2 0x2d52008c0170022 0x2de42cb8b970136 0x22840178b030d86) (w 0x219443b88a3114e 0x2e400b801f0022 0x7e06780d48023 0xb0a010c02f1a6d))) (q (q (w 0x13ec2fe800f0052 0x21aa011c01710d2 0x844018023025a 0x348a010c0110aba) (w 0x1bc04480e103ee 0x34e4008402381c2 0x1ec14c8712804b 0x50431f80590112)) (q (w 0x384037855d120e 0xa6008801700ca 0x2f8c3a180e505e9 0xb0c2fd846903fa) (w 0x1bc07080250052 0x1c24008802109f6 0x22a010c0170dc2 0x1b0c02384751622))))) (q (q (q (q (w 0x77c01780258aba 0x2da004c0090022 0x157448388cd050e 0x2600880210012) (w 0x440f181df0049 0x21b40584025830e 0x842ae8009004a 0x180c16140098022)) (q (w 0x22010c01710d2 0x20c34640098172 0x43c2ee8120804b 0x13ec0f385ad004a) (w 0x1b0c2428b310eb6 0xbc39c88b1115a 0x5c008800910ce 0x2eac313840c8053))) (q (q (w 0xd2019c99f021e 0xcc38b80358032 0x1d7c3cd80290f4a 0x8c0778b31133e) (w 0x22b4242802f0e72 0x22c443d84fb03ce 0x2443386c309b6 0xa605c80170022)) (q (w 0xe60fe86bd0629 0x3bc48b804781c2 0x440148895001e 0x2600b800900de) (w 0x147c26284ad0085 0x4600b88a30012 0x225c014c05900cd 0x5c0088009000a)))) (q (q (q (w 0x66447980f28023 0x10e06880090b16 0x126021802d1015 0x5a434a807f082d) (w 0x401f809300a6 0x95403b8207003e 0x5f409f829300a2 0x64c040817916fe)) (q (w 0x124037817f0aea 0xfe00480431016 0x22021c0d319a5 0x12600484c50256) (w 0x12a026c0410449 0x1ce42d6810b0082 0x2292020c6c3090a 0x1bc45380410072))) (q (q (w 0x59a01cc0e1005e 0x18b41c382b306a6 0x1554483863f0cf6 0x240c986e11992) (w 0x6c4e14041802e 0x2410580410a9e 0x1a4c4dc401b802e 0x4fc078809304aa)) (q (w 0x37c0b181690002 0x2772000c01f00de 0x1dc12983bb0c9e 0x1044009404186a6) (w 0x16742a3854f1206 0x7c00d80410002 0x3d4306837507b2 0x64c449804d114a))))))) (q (q (q (q (q (w 0x131403788770052 0xe4598875f0012 0x229c3618485007e 0x12401780110e72) (w 0x60248865002e 0x229400dc06f008d 0x4400085fd0c06 0x600480370092)) (q (w 0x2400280291011 0x7c09a8008803f 0xa4004401f8002 0x9662280248073) (w 0x1ac0858d290eb6 0x6c39c83430b5a 0xe444d8873005e 0x1427d86c3090a))) (q (q (w 0xfe00880010012 0x1401f80390029 0x5600f80010012 0x142c588f10085) (w 0x202406880010012 0x400480050072 0x1ac6948024803f 0x436180110b5a)) (q (w 0xd438840258eb6 0x1d6c3d2879d0066 0x1ce4012899f0ec2 0x226c439802f1662) (w 0x1b0c242801f0072 0x543018009000a 0x82002c0010022 0x240028039006e)))) (q (q (q (w 0x600a800109f6 0x38403783a10365 0xb445540058d72 0x85c0038abd001e) (w 0x5c00085d70046 0x38403780888013 0x44618007000a 0x1a2002c0090036)) (q (w 0x440b889f0006 0x4600082168013 0x266a00ac0790011 0xd4c05580530502) (w 0xab45018d770666 0xea00dc001000a 0x1f8400fc4c9007a 0x2c4402c89610036))) (q (q (w 0x2e43018803005e 0x23400a880f1026 0x24037801100ca 0x260008017000a) (w 0x4004821b00cd 0x1314022833a802b 0x240d280c90182 0xb140ab4021802a)) (q (w 0x1314380817f0292 0x2400a80210a4a 0x132405a40098022 0x1dc3fd809f0572) (w 0x258402c80530036 0x2e443881871622 0x22f446280650c06 0x5c002800100de))))) (q (q (q (q (w 0xe00080030012 0x400180291169 0xab449780868007 0x46002882f1032) (w 0x1d7a00aca4d0009 0x2df438b84fd052a 0x6409380610b26 0x2c444cf86010c42)) (q (w 0x14015810f030e 0x12ec19f4019802e 0x88405380a907da 0x1bc30686dd03da) (w 0x7c3fb40218746 0x6401089a70022 0x1bc4b0800d03d6 0xc0158187133e))) (q (q (w 0x3600b80050012 0x24c4008c7ab0b2d 0x16b45f8868d0d8e 0x1430189471622) (w 0x6400889d28033 0x4600289470c06 0x443fa80990339 0x2140658bab0c4e)) (q (w 0x316c0908819003a 0x61c4cf8003001a 0x1400b80090056 0x272429f87ea801b) (w 0x2c4400d80130746 0x2c30182d71312 0x164006888710fe 0x61c037800300ca)))) (q (q (q (w 0x2e00b80050012 0x31c08880270149 0x7c3f4882f1032 0x4002885f12c2) (w 0xc00588690c06 0x14004802b0172 0x2e84043400b802e 0x1fcc4b682ad002a)) (q (w 0x21ec0018961003e 0xbc45680ef133e 0x2c0f480b910ce 0x5c00080050012) (w 0x410b800302a6 0x5c01581e88007 0xa004c001000a 0xc440b400b89b6))) (q (w 0x3c07180090002 0x2c00188bd0c06 0x57400b80050002 0x22f4301800f01c6) (w 0x40058003000a 0x58007002e 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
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
  have Z1048 := (m.upC 20 0 [21, 52] (by decide))
  have Z1049 := (m.upC 20 0 [22, 16] (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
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
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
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
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  intro h14 h15 h28 h41 h44 h46 h58 h59 h60 h62 h64 h75 h78 h79 h81 h91 h100 h120 h188
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u41 := negOk (f:=f) (i:=41) (fun eq => h41 ((cell (p:=z) (x:=40) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u21 := Z1042
  have u85 := Z1043
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u160 := (R Z3616 u210 210)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2749055 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3923,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u91 Z979 91),Z1763,(R u60 Z2656 60)⟩,⟨⟨(R u100 Z185 100),Z4088,(R u100 Z185 100),(R u100 Z185 100)⟩,(R u21 Z1140 21),(R u37 Z1969 37),(R u120 Z2909 120)⟩,⟨Z499,Z1337,(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),(R u120 Z3298 120)⟩,⟨Z777,(R Z1577 u15 15),(R u79 Z2424 79),Z3610⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3990,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1021,Z1817,(R u37 (R u21 Z2719 21) 37)⟩,⟨⟨(R u79 Z335 79),Z4124,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1187,Z2009,(R u121 Z2939 121)⟩,⟨(R (R (R Z588 u28 28) u44 44) u140 140),(R u91 Z1425 91),Z2256,Z3353⟩,⟨(R u78 Z814 78),(R u91 Z1597 91),Z2483,Z3663⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4027,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u21 Z1050 21),(R u37 Z1873 37),Z2823⟩,⟨⟨Z404,Z4149,Z404,Z404⟩,Z1222,Z2052,Z3105⟩,⟨(R u79 (R u78 Z648 78) 79),(R u85 Z1475 85),(R u101 Z2320 101),Z3473⟩,⟨Z898,Z1647,(R (R Z2562 u58 58) u178 178),Z3765⟩⟩,⟨⟨⟨Z155,Z4066,Z155,Z155⟩,(R u21 Z1083 21),(R u37 Z1908 37),(R u120 Z2888 120)⟩,⟨Z473,(R u121 (R u91 Z1274 91) 121),(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z3211⟩,⟨(R u78 Z719 78),(R u62 Z1518 62),Z2394,Z3525⟩,⟨Z929,(R u101 (R u65 Z1704 65) 101),(R (R Z2615 u59 59) u179 179),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3929,(R u1 Z10 1),(R u1 Z10 1)⟩,Z989,Z1785,(R u100 Z2676 100)⟩,⟨⟨(R (R Z272 u5 5) u14 14),Z4092,(R (R Z272 u5 5) u14 14),(R (R Z272 u5 5) u14 14)⟩,(R Z1154 u151 151),(R u37 Z1973 37),(R u57 Z2925 57)⟩,⟨(R u78 Z503 78),(R u91 Z1372 91),Z2201,(R (R Z3313 u124 124) u126 126)⟩,⟨Z797,(R u79 Z1582 79),Z2429,Z3632⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4001,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1027,(R u100 Z1850 100),(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z353,Z4128,Z353,Z353⟩,Z1194,(R (R Z2032 u36 36) u56 56),(R u121 Z2943 121)⟩,⟨Z605,Z1432,(R u100 Z2264 100),Z3375⟩,⟨(R u78 Z818 78),Z1608,Z2487,Z3670⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4035,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1060 85),(R u37 (R Z1888 u5 5) 37),(R Z2830 u56 56)⟩,⟨(R u1 Z411 1),(R u120 Z1226 120),(R u120 (R u100 Z2056 100) 120),(R u57 Z3117 57)⟩,⟨(R u79 Z660 79),(R u85 Z1487 85),(R u78 Z2362 78),Z3493⟩,⟨Z904,Z1654,Z2586,Z3810⟩⟩,⟨⟨⟨Z172,Z4071,Z172,Z172⟩,(R u85 Z1106 85),(R u101 Z1934 101),(R u120 Z2894 120)⟩,⟨(R Z480 u14 14),Z1294,Z2148,Z3231⟩,⟨(R u78 Z723 78),(R u78 Z1532 78),(R Z2408 u15 15),Z3553⟩,⟨(R Z934 u81 81),(R Z1734 u36 36),(R (R Z2619 u59 59) u179 179),Z3903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3933,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R Z1013 u28 28) u148 148),(R u100 Z1797 100),(R u100 Z2683 100)⟩,⟨⟨(R u78 Z288 78),Z4102,(R u78 Z288 78),(R u78 Z288 78)⟩,(R u85 Z1166 85),(R u101 Z1987 101),(R u121 Z2931 121)⟩,⟨Z521,(R u91 Z1389 91),(R Z2219 u75 75),Z3321⟩,⟨(R u79 (R u78 Z806 78) 79),(R u91 Z1586 91),(R (R (R Z2457 u44 44) u46 46) u176 176),Z3641⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4017,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1038,(R u100 Z1861 100),(R u62 Z2771 62)⟩,⟨⟨Z382,Z4135,Z382,Z382⟩,Z1213,(R u100 Z2044 100),(R u121 Z2981 121)⟩,⟨(R Z614 u75 75),Z1447,(R u37 Z2290 37),Z3417⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z1627 u28 28) u160 160),(R u121 Z2516 121),Z3692⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4040,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u85 Z1068 85),(R u101 Z1894 101),(R u120 Z2840 120)⟩,⟨(R u65 Z437 65),Z1235,(R u121 Z2100 121),(R u121 Z3144 121)⟩,⟨(R u78 Z705 78),Z1496,(R u78 Z2373 78),Z3501⟩,⟨Z921,Z1658,Z2591,Z3820⟩⟩,⟨⟨⟨(R u100 Z176 100),Z4078,(R u100 Z176 100),(R u100 Z176 100)⟩,(R u85 Z1110 85),(R u101 Z1939 101),(R u120 Z2899 120)⟩,⟨Z488,(R (R (R Z1311 u28 28) u58 58) u154 154),Z2165,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z765 79),(R u78 Z1543 78),Z2413,Z3560⟩,⟨Z946,(R u100 Z1751 100),Z2641,Z3908⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3981,(R (R (R u65 Z34 65) u69 69) u81 81),(R (R (R u65 Z34 65) u69 69) u81 81)⟩,Z1017,(R u100 Z1801 100),(R u120 (R u100 Z2692 100) 120)⟩,⟨⟨(R Z296 u69 69),Z4117,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u85 Z1170 85),(R u101 Z1997 101),(R u121 Z2935 121)⟩,⟨Z566,(R u91 (R Z1393 u75 75) 91),Z2250,Z3327⟩,⟨(R u79 Z810 79),(R u91 (R u79 Z1591 79) 91),Z2467,Z3647⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4023,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u21 Z1044 21),(R u100 Z1867 100),(R u120 Z2795 120)⟩,⟨⟨Z400,Z4142,Z400,Z400⟩,(R u120 Z1218 120),(R u100 Z2048 100),(R u121 (R u91 Z3038 91) 121)⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u21 Z1456 21),(R u101 Z2310 101),Z3425⟩,⟨Z883,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2551,Z3754⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,(R u21 Z1077 21),(R u101 Z1901 101),Z2850⟩,⟨Z459,(R Z1256 u27 27),Z2112,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z714 78),(R u62 Z1507 62),Z2385,Z3519⟩,⟨Z925,(R u37 (R u1 Z1678 1) 37),Z2600,Z3825⟩⟩,⟨⟨⟨Z181,Z4084,Z181,Z181⟩,Z1129,Z1958,(R u120 Z2905 120)⟩,⟨Z495,Z1328,Z2169,Z3260⟩,⟨(R u79 (R Z773 u75 75) 79),Z1562,(R u79 Z2417 79),Z3603⟩,⟨Z969,Z1755,Z2646,Z3913⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3925,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u91 Z980 91),Z1765,(R u60 Z2662 60)⟩,⟨⟨(R u100 Z186 100),Z4089,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u21 Z1142 21),(R u37 Z1970 37),(R u120 Z2910 120)⟩,⟨Z500,Z1338,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),(R u120 Z3299 120)⟩,⟨Z794,(R (R Z1578 u15 15) u27 27),(R u79 Z2426 79),Z3611⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3995,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1022,(R u100 Z1846 100),(R u37 (R u21 Z2720 21) 37)⟩,⟨⟨(R u79 Z343 79),Z4125,(R u79 Z343 79),(R u79 Z343 79)⟩,Z1188,Z2011,(R u121 Z2940 121)⟩,⟨(R (R (R Z589 u28 28) u44 44) u140 140),(R u91 Z1426 91),(R u100 Z2258 100),Z3357⟩,⟨(R u78 Z815 78),(R u91 (R u79 Z1598 79) 91),Z2484,Z3665⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4028,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u21 Z1052 21),(R u37 Z1875 37),Z2824⟩,⟨⟨Z405,Z4153,Z405,Z405⟩,(R u120 Z1223 120),(R u120 Z2053 120),(R u62 (R u57 Z3106 57) 62)⟩,⟨(R u78 Z651 78),(R u85 Z1478 85),Z2325,Z3488⟩,⟨Z899,Z1650,(R (R Z2563 u58 58) u178 178),Z3767⟩⟩,⟨⟨⟨Z158,Z4068,Z158,Z158⟩,(R u21 Z1085 21),(R u37 Z1911 37),(R u120 Z2889 120)⟩,⟨Z474,(R u121 (R u91 Z1277 91) 121),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),Z3225⟩,⟨(R u78 Z720 78),(R Z1521 u14 14),Z2399,Z3545⟩,⟨(R Z930 u81 81),Z1712,(R (R Z2616 u59 59) u179 179),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3930,(R u1 Z11 1),(R u1 Z11 1)⟩,Z990,(R Z1787 u36 36),Z2677⟩,⟨⟨(R u78 Z284 78),Z4093,(R u78 Z284 78),(R u78 Z284 78)⟩,(R u85 Z1156 85),(R Z1983 u167 167),(R u57 Z2927 57)⟩,⟨(R u78 Z504 78),(R u91 Z1374 91),Z2204,Z3317⟩,⟨(R (R Z798 u14 14) u15 15),Z1583,Z2435,Z3633⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4003,(R Z61 u130 130),(R Z61 u130 130)⟩,Z1033,(R u100 Z1853 100),(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z369,Z4132,Z369,Z369⟩,Z1196,(R (R Z2034 u36 36) u56 56),(R u121 Z2944 121)⟩,⟨Z611,Z1434,(R u100 Z2267 100),Z3388⟩,⟨(R u78 Z819 78),Z1609,Z2488,Z3689⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1062 85),(R u101 Z1889 101),(R u120 Z2837 120)⟩,⟨(R u1 Z414 1),(R u120 Z1227 120),(R u120 Z2057 120),(R u57 Z3118 57)⟩,⟨(R u78 Z698 78),(R u85 Z1488 85),Z2366,Z3495⟩,⟨Z906,Z1655,Z2588,Z3816⟩⟩,⟨⟨⟨Z173,Z4072,Z173,Z173⟩,(R u85 Z1107 85),(R u101 Z1936 101),(R u120 Z2896 120)⟩,⟨(R Z481 u14 14),Z1296,Z2156,(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z754 79),Z1537,Z2409,Z3555⟩,⟨Z936,(R Z1735 u36 36),(R (R Z2620 u59 59) u179 179),Z3904⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3934,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1014 u28 28) u148 148),(R u100 Z1798 100),(R u120 (R u100 Z2685 100) 120)⟩,⟨⟨(R u78 Z290 78),Z4114,(R u78 Z290 78),(R u78 Z290 78)⟩,(R u85 Z1167 85),(R u101 Z1988 101),(R u121 Z2932 121)⟩,⟨(R (R Z533 u15 15) u27 27),(R u91 (R Z1390 u75 75) 91),(R Z2220 u75 75),Z3322⟩,⟨(R u79 (R u78 Z807 78) 79),(R u79 Z1587 79),(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3642⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4019,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1039,(R u100 Z1862 100),(R Z2776 u56 56)⟩,⟨⟨Z385,Z4136,Z385,Z385⟩,(R u120 Z1215 120),(R u120 Z2045 120),(R u121 Z2982 121)⟩,⟨(R Z615 u75 75),(R u21 Z1449 21),(R (R (R Z2299 u41 41) u46 46) u173 173),Z3418⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R (R Z1628 u28 28) u64 64) u160 160),Z2541,Z3694⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u85 Z1073 85),(R u101 Z1895 101),(R u120 Z2841 120)⟩,⟨(R u65 Z441 65),(R u57 Z1242 57),(R u121 Z2102 121),(R u121 Z3150 121)⟩,⟨(R u78 Z706 78),Z1500,(R Z2376 u126 126),Z3503⟩,⟨Z922,Z1659,Z2592,Z3821⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4081,(R u100 Z177 100),(R u100 Z177 100)⟩,(R u85 Z1111 85),(R u101 Z1940 101),(R u120 Z2901 120)⟩,⟨Z489,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2166,Z3246⟩,⟨(R u79 Z770 79),(R Z1548 u126 126),Z2414,Z3561⟩,⟨(R Z957 u27 27),(R u100 Z1752 100),Z2642,Z3909⟩⟩⟩,⟨⟨⟨⟨Z35,Z3983,Z35,Z35⟩,Z1018,Z1808,Z2700⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4118,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R u85 Z1171 85),(R u101 Z1998 101),(R u121 Z2936 121)⟩,⟨Z567,(R u91 Z1421 91),(R u100 Z2251 100),Z3328⟩,⟨(R u79 Z811 79),(R u91 Z1592 91),Z2471,Z3649⟩⟩,⟨⟨⟨Z87,Z4024,Z87,Z87⟩,(R u21 Z1046 21),(R u100 Z1868 100),Z2798⟩,⟨⟨Z401,Z4143,Z401,Z401⟩,Z1219,(R u120 (R u100 Z2049 100) 120),(R u121 Z3039 121)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u21 Z1458 21),(R u101 Z2311 101),Z3427⟩,⟨Z894,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2553,Z3755⟩⟩,⟨⟨⟨Z147,Z4045,Z147,Z147⟩,(R u21 Z1078 21),(R u101 (R Z1904 u69 69) 101),Z2852⟩,⟨Z462,(R u121 (R u91 Z1265 91) 121),Z2117,(R (R (R u62 (R (R Z3181 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z716 78),Z1511,Z2387,Z3521⟩,⟨Z926,(R u101 (R u65 Z1692 65) 101),Z2606,Z3854⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4085,(R u100 Z182 100),(R u100 Z182 100)⟩,(R u21 Z1130 21),(R u37 Z1959 37),(R u120 Z2906 120)⟩,⟨(R u78 Z496 78),Z1331,Z2170,Z3261⟩,⟨(R u79 Z774 79),(R (R Z1574 u15 15) u27 27),(R u79 Z2418 79),Z3604⟩,⟨(R u91 Z970 91),Z1756,Z2647,Z3917⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3926,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u91 Z982 91),Z1782,(R (R Z2670 u36 36) u56 56)⟩,⟨⟨(R u100 Z187 100),Z4090,(R u100 Z187 100),(R u100 Z187 100)⟩,(R u21 Z1143 21),(R u37 Z1971 37),(R u120 Z2911 120)⟩,⟨Z501,Z1339,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3300⟩,⟨Z795,(R (R Z1579 u15 15) u27 27),(R u79 Z2427 79),Z3612⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3997,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1024,(R u100 Z1847 100),(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨(R u79 Z346 79),Z4126,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1190,Z2020,(R u121 Z2941 121)⟩,⟨(R (R (R Z590 u28 28) u44 44) u140 140),(R u91 Z1428 91),(R u100 Z2260 100),Z3359⟩,⟨(R u78 Z816 78),(R u79 Z1599 79),Z2485,Z3666⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4029,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u21 Z1057 21),(R u37 Z1879 37),(R Z2827 u56 56)⟩,⟨⟨Z406,Z4160,Z406,Z406⟩,(R u120 Z1224 120),(R u120 (R u100 Z2054 100) 120),(R u62 (R u57 Z3111 57) 62)⟩,⟨(R u78 Z654 78),(R u85 Z1481 85),Z2356,Z3489⟩,⟨Z901,Z1651,(R (R Z2565 u58 58) u178 178),Z3773⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4069,(R Z163 u36 36),(R Z163 u36 36)⟩,(R u85 Z1103 85),(R u101 Z1932 101),(R u120 Z2890 120)⟩,⟨Z475,(R u121 Z1280 121),Z2144,Z3226⟩,⟨(R u78 Z721 78),Z1527,(R Z2404 u15 15),Z3550⟩,⟨(R Z932 u81 81),Z1729,(R Z2617 u179 179),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3931,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1010 u28 28) u148 148),(R Z1788 u36 36),(R u120 (R u100 Z2679 100) 120)⟩,⟨⟨Z286,Z4094,Z286,Z286⟩,(R u85 Z1157 85),(R u101 Z1985 101),(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u185 185)⟩,⟨Z505,(R u91 Z1385 91),Z2217,Z3318⟩,⟨(R u79 (R u78 Z804 78) 79),(R u91 Z1584 91),Z2444,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1036,(R u100 Z1855 100),Z2753⟩,⟨⟨(R Z374 u136 136),Z4133,(R Z374 u136 136),(R Z374 u136 136)⟩,Z1199,(R u100 Z2042 100),(R u121 Z2945 121)⟩,⟨(R Z612 u75 75),Z1437,(R Z2272 u124 124),Z3412⟩,⟨Z820,Z1614,(R u57 Z2490 57),Z3690⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4037,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u85 Z1064 85),(R u101 Z1890 101),(R u120 Z2838 120)⟩,⟨(R u1 Z420 1),(R u120 Z1228 120),(R u121 Z2093 121),(R u57 Z3124 57)⟩,⟨(R u78 Z702 78),(R u85 Z1490 85),(R u78 Z2368 78),Z3496⟩,⟨Z908,Z1656,Z2589,Z3817⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4073,(R u100 Z174 100),(R u100 Z174 100)⟩,(R u85 Z1108 85),(R u101 Z1937 101),(R u120 Z2897 120)⟩,⟨(R Z484 u14 14),Z1305,Z2161,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z760 79),(R u78 Z1538 78),Z2411,Z3557⟩,⟨Z942,(R u100 Z1749 100),Z2627,Z3905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3935,(R u65 Z27 65),(R u65 Z27 65)⟩,(R (R Z1015 u28 28) u148 148),(R u100 Z1799 100),(R u120 Z2686 120)⟩,⟨⟨(R u78 Z291 78),Z4115,(R u78 Z291 78),(R u78 Z291 78)⟩,(R u85 Z1168 85),(R u101 Z1995 101),(R u121 Z2933 121)⟩,⟨(R (R Z538 u15 15) u27 27),(R u91 (R Z1391 u75 75) 91),(R Z2221 u75 75),Z3323⟩,⟨(R u79 Z808 79),Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3644⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4020,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1040,(R u100 Z1865 100),(R u120 Z2791 120)⟩,⟨⟨Z391,Z4140,Z391,Z391⟩,Z1216,Z2046,(R u121 Z3036 121)⟩,⟨(R Z616 u75 75),(R u21 Z1452 21),(R u101 Z2304 101),Z3420⟩,⟨(R u21 (R u1 Z847 1) 21),(R (R (R Z1629 u28 28) u64 64) u160 160),Z2547,Z3696⟩⟩,⟨⟨⟨(R Z139 u75 75),Z4042,(R Z139 u75 75),(R Z139 u75 75)⟩,(R u85 (R (R Z1075 u69 69) u81 81) 85),(R u101 Z1896 101),(R u120 Z2842 120)⟩,⟨(R u65 Z450 65),(R u57 Z1245 57),(R u121 Z2106 121),(R u62 Z3167 62)⟩,⟨(R u78 Z707 78),Z1501,Z2382,Z3505⟩,⟨Z923,(R u37 (R u1 Z1666 1) 37),Z2593,Z3823⟩⟩,⟨⟨⟨Z178,Z4082,Z178,Z178⟩,(R u85 Z1112 85),(R u101 Z1941 101),(R u120 Z2903 120)⟩,⟨(R u78 Z491 78),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2167,Z3258⟩,⟨(R u79 (R Z771 u75 75) 79),Z1553,(R u79 Z2415 79),Z3598⟩,⟨(R Z962 u27 27),(R u100 Z1753 100),Z2644,Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3987,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1019,Z1809,(R u37 (R u21 Z2710 21) 37)⟩,⟨⟨(R u79 Z331 79),Z4119,(R u79 Z331 79),(R u79 Z331 79)⟩,Z1180,(R u101 Z1999 101),(R u121 Z2937 121)⟩,⟨Z570,(R u91 Z1422 91),Z2253,Z3351⟩,⟨(R u79 Z812 79),(R u79 Z1595 79),Z2473,Z3651⟩⟩,⟨⟨⟨Z88,Z4025,Z88,Z88⟩,(R u21 Z1048 21),(R u100 Z1869 100),(R Z2804 u126 126)⟩,⟨⟨Z402,Z4147,Z402,Z402⟩,Z1220,(R u100 Z2050 100),(R u121 (R u91 Z3040 91) 121)⟩,⟨(R u79 (R u78 Z645 78) 79),(R u21 Z1462 21),(R u101 Z2313 101),Z3443⟩,⟨Z896,Z1635,Z2557,Z3756⟩⟩,⟨⟨⟨Z149,Z4049,Z149,Z149⟩,(R u21 Z1080 21),Z1905,Z2858⟩,⟨Z463,(R u121 Z1268 121),(R (R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58) u170 170),(R (R u62 (R (R Z3183 u46 46) u58 58) 62) u190 190)⟩,⟨(R u78 Z717 78),(R u62 Z1513 62),Z2388,Z3522⟩,⟨Z927,(R u101 (R u65 Z1698 65) 101),Z2610,Z3866⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4086,(R u100 Z183 100),(R u100 Z183 100)⟩,(R u21 Z1131 21),(R u37 Z1960 37),(R u120 Z2907 120)⟩,⟨(R u78 Z497 78),Z1335,Z2188,Z3262⟩,⟨(R u79 (R Z775 u75 75) 79),(R Z1575 u27 27),Z2420,Z3608⟩,⟨(R u91 Z971 91),Z1757,(R u60 Z2649 60),Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3927,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z985 u81 81),Z1784,(R u120 Z2674 120)⟩,⟨⟨Z188,Z4091,Z188,Z188⟩,(R u21 Z1144 21),(R u37 Z1972 37),(R u57 Z2923 57)⟩,⟨(R u78 Z502 78),Z1340,Z2198,(R u120 Z3310 120)⟩,⟨Z796,(R u91 Z1580 91),(R u79 Z2428 79),Z3613⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3999,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1026,(R u100 Z1848 100),(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R Z349 u69 69),Z4127,(R Z349 u69 69),(R Z349 u69 69)⟩,Z1193,Z2026,(R u121 Z2942 121)⟩,⟨(R (R (R Z591 u28 28) u44 44) u140 140),Z1431,Z2262,Z3372⟩,⟨(R u78 Z817 78),Z1606,Z2486,Z3668⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4033,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u21 (R Z1059 u5 5) 21),(R u37 Z1882 37),(R Z2829 u56 56)⟩,⟨⟨(R u1 Z408 1),Z4161,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1225,(R u100 Z2055 100),(R u62 (R u57 Z3112 57) 62)⟩,⟨(R u79 Z656 79),(R u85 Z1482 85),(R u78 Z2359 78),Z3491⟩,⟨Z903,Z1653,Z2574,Z3794⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4070,(R Z164 u36 36),(R Z164 u36 36)⟩,(R u85 Z1104 85),(R u101 Z1933 101),(R u120 Z2892 120)⟩,⟨Z479,Z1288,Z2147,Z3227⟩,⟨(R u78 Z722 78),(R u78 Z1529 78),(R Z2406 u15 15),Z3551⟩,⟨(R Z933 u81 81),Z1732,(R (R Z2618 u59 59) u179 179),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3932,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z1011 u28 28) u148 148),(R u100 Z1796 100),(R u120 Z2680 120)⟩,⟨⟨(R u78 Z287 78),Z4101,(R u78 Z287 78),(R u78 Z287 78)⟩,(R u85 Z1159 85),(R u101 Z1986 101),(R u121 Z2930 121)⟩,⟨Z516,(R u91 (R Z1388 u75 75) 91),(R Z2218 u75 75),Z3319⟩,⟨(R u79 (R u78 Z805 78) 79),(R u91 (R u79 Z1585 79) 91),(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3639⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4015,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1037,(R u100 Z1857 100),(R u62 Z2770 62)⟩,⟨⟨(R Z375 u136 136),Z4134,(R Z375 u136 136),(R Z375 u136 136)⟩,(R Z1206 u56 56),(R u120 (R u100 Z2043 100) 120),(R u121 Z2980 121)⟩,⟨(R Z613 u75 75),(R Z1446 u124 124),Z2276,Z3415⟩,⟨Z822,Z1620,Z2511,Z3691⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4039,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u85 Z1066 85),(R u101 Z1892 101),(R u120 Z2839 120)⟩,⟨(R (R Z429 u41 41) u137 137),Z1229,(R u121 Z2096 121),(R u121 Z3143 121)⟩,⟨(R u78 Z704 78),(R u85 Z1493 85),(R u78 Z2370 78),Z3500⟩,⟨Z920,Z1657,Z2590,Z3818⟩⟩,⟨⟨⟨Z175,Z4074,Z175,Z175⟩,(R u85 Z1109 85),(R u101 Z1938 101),(R u120 Z2898 120)⟩,⟨(R u78 Z486 78),(R (R (R Z1310 u28 28) u58 58) u154 154),Z2164,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u79 Z764 79),(R u78 Z1540 78),(R u79 Z2412 79),Z3559⟩,⟨Z943,(R u100 Z1750 100),Z2639,Z3907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3939,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1016,(R u100 Z1800 100),(R u100 Z2689 100)⟩,⟨⟨(R u78 Z293 78),Z4116,(R u78 Z293 78),(R u78 Z293 78)⟩,(R u85 Z1169 85),(R u101 Z1996 101),(R u121 Z2934 121)⟩,⟨Z565,(R u91 (R Z1392 u75 75) 91),(R Z2222 u75 75),Z3325⟩,⟨(R u79 Z809 79),(R u79 Z1589 79),(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3645⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4021,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1041,(R u100 Z1866 100),(R u120 Z2792 120)⟩,⟨⟨Z392,Z4141,Z392,Z392⟩,(R u120 Z1217 120),(R u120 Z2047 120),(R u121 Z3037 121)⟩,⟨Z617,(R u21 Z1455 21),(R u101 Z2307 101),Z3424⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R Z1630 u64 64) u160 160),Z2548,Z3752⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,Z1076,(R u101 Z1898 101),Z2849⟩,⟨(R Z455 u75 75),(R u57 Z1254 57),(R u121 Z2109 121),(R (R (R u62 (R (R Z3179 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z712 78),(R u62 Z1504 62),Z2383,Z3517⟩,⟨Z924,(R u37 (R u1 Z1672 1) 37),Z2594,Z3824⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4083,(R u100 Z180 100),(R u100 Z180 100)⟩,Z1128,Z1957,(R u120 Z2904 120)⟩,⟨(R u78 Z492 78),Z1325,Z2168,Z3259⟩,⟨(R u79 (R Z772 u75 75) 79),Z1557,Z2416,Z3602⟩,⟨(R u91 Z967 91),(R u100 Z1754 100),Z2645,Z3911⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3989,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1020,Z1811,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R u79 Z334 79),Z4123,(R u79 Z334 79),(R u79 Z334 79)⟩,Z1182,(R u101 Z2000 101),(R u121 Z2938 121)⟩,⟨Z576,(R u91 Z1423 91),(R u100 Z2254 100),Z3352⟩,⟨(R u79 Z813 79),(R u91 (R u79 Z1596 79) 91),Z2482,Z3661⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4026,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u21 Z1049 21),(R u100 Z1870 100),Z2806⟩,⟨⟨Z403,Z4148,Z403,Z403⟩,(R u120 Z1221 120),(R u120 Z2051 120),(R u121 (R u91 Z3041 91) 121)⟩,⟨(R u79 (R u78 Z647 78) 79),(R u21 Z1464 21),(R u101 Z2317 101),Z3447⟩,⟨Z897,Z1643,Z2560,Z3757⟩⟩,⟨⟨⟨Z152,Z4065,Z152,Z152⟩,(R u21 Z1081 21),(R u37 Z1906 37),(R u120 Z2887 120)⟩,⟨Z469,(R u121 Z1271 121),(R (R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58) u170 170),(R (R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64) u190 190)⟩,⟨(R u78 Z718 78),(R u62 Z1515 62),Z2390,Z3524⟩,⟨Z928,(R u101 (R u65 Z1703 65) 101),Z2613,Z3868⟩⟩,⟨⟨⟨Z184,Z4087,Z184,Z184⟩,(R u21 Z1133 21),(R u37 Z1961 37),(R u120 Z2908 120)⟩,⟨(R u78 Z498 78),Z1336,(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z3263⟩,⟨(R u79 (R Z776 u75 75) 79),(R (R Z1576 u15 15) u27 27),(R u79 Z2421 79),Z3609⟩,⟨Z972,Z1758,Z2651,Z3922⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
