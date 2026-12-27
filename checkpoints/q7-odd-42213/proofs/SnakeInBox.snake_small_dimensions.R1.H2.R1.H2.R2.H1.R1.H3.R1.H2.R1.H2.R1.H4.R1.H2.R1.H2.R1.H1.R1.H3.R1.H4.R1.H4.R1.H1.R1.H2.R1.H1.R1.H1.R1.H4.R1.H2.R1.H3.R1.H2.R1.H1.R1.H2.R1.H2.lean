import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2755137 : Store4 := (node (node (node (node (node (lf 155655) (lf 62125695688721) (lf 8255168603) (lf 17249050865)) (node (lf 11745222791) (lf 1548349) (lf 522476937181675588) (lf 10939924496)) (node (lf 4093861909) (lf 6912925767) (lf 9298240007368015970476) (lf 131955623329876)) (node (lf 97318121824421) (lf 16040714383) (lf 2056403) (lf 97318121824421))) (node (node (lf 4630585349) (lf 16174686377) (lf 14832853205) (lf 3309863)) (node (lf 3025491222364862709779) (lf 8523341883) (lf 56631493189671) (lf 1597475)) (node (lf 1351843) (lf 43985163288584) (lf 140203907735759) (lf 138553901154406)) (node (lf 1532077) (lf 5704933395) (lf 17114783975) (lf 1532077))) (node (node (lf 4764803079) (lf 522450545680990228) (lf 14967038159) (lf 3342663)) (node (lf 5704425477) (lf 12685090993) (lf 132506789388457) (lf 17046986878)) (node (lf 125905692598437) (lf 1679437) (lf 62129789829168) (lf 125905692598437)) (node (lf 12685025453) (lf 121510599237829) (lf 68727329366077) (lf 12685025453))) (node (node (lf 73735) (lf 4161159190) (lf 17248788697) (lf 3195235)) (node (lf 5838659591) (lf 5167947781) (lf 68726792429645) (lf 15772057652)) (node (lf 6912598055) (lf 5436465223) (lf 1007733) (lf 6912598055)) (node (lf 7449468967) (lf 119311441748119) (lf 69827176546366) (lf 7449468967)))) (node (node (node (lf 1204357) (lf 11216124826914795126800) (lf 14832853147) (lf 3187075)) (node (lf 1187857) (lf 4094074925) (lf 125909316706469) (lf 116557896908816)) (node (lf 12819062935) (lf 12027736550504854511622) (lf 62129856897103) (lf 126458199326806)) (node (lf 101716168319113) (lf 7583965261) (lf 1728691) (lf 101716168319113))) (node (node (lf 9463472261) (lf 434227) (lf 16980353237) (lf 3244331)) (node (lf 10403111059) (lf 17114325179) (lf 56631426072614) (lf 14362632278)) (node (lf 1351717) (lf 745549) (lf 140203773452463) (lf 17047576702)) (node (lf 1925295) (lf 12470404365078758055954) (lf 8523849851) (lf 1925295))) (node (node (lf 9597689991) (lf 101716973625493) (lf 1827023) (lf 3260747)) (node (lf 46732801122309) (lf 1153025970829459632) (lf 131957033566376) (lf 117659019165736)) (node (lf 125906229502117) (lf 6241755205) (lf 132507192107217) (lf 125906229502117)) (node (lf 11611185293) (lf 990910679573217428) (lf 563017031415988284) (lf 11611185293))) (node (node (lf 2751602697) (lf 12416614568) (lf 122060556402896) (lf 3244397)) (node (lf 2214780949) (lf 55531042086981) (lf 13429788191944442740780) (lf 14228676692)) (node (lf 127005338443943) (lf 7449731143) (lf 1007715) (lf 127005338443943)) (node (lf 11879702695) (lf 9076798002144061571270) (lf 9445881521099734106302) (lf 11879702695)))) (node (node (node (lf 1335431) (lf 11879702673) (lf 1810525) (lf 3293443)) (node (lf 936828446616682632) (lf 12685107381) (lf 1062977070778040516) (lf 15771762704)) (node (lf 122058542629006) (lf 127008023044231) (lf 69826438291535) (lf 139652339056726)) (node (lf 8560118009301034123428) (lf 14027448465) (lf 958549) (lf 8560118009301034123428))) (node (node (lf 10000375941) (lf 417811) (lf 1826911) (lf 3178801)) (node (lf 172051) (lf 17114325179) (lf 9076870068535266394278) (lf 15436374118)) (node (lf 55528894308389) (lf 1794253) (lf 9372026984762365821102) (lf 55528894308389)) (node (lf 1417261) (lf 14698602707) (lf 8523833403) (lf 1417261))) (node (node (lf 11208351879) (lf 828761849185206420) (lf 17114587355) (lf 3211601)) (node (lf 116558232961156) (lf 140750106329264) (lf 2056427) (lf 131952670539816)) (node (lf 8412526037914533249156) (lf 14832771277) (lf 141303419314353) (lf 8412526037914533249156)) (node (lf 15906218125) (lf 1761367) (lf 1153060609606910140) (lf 15906218125))) (node (node (lf 92918464454791) (lf 4228341811) (lf 140752254075088) (lf 3244399)) (node (lf 1476558856) (lf 117111747289221) (lf 139104396091597) (lf 1925315)) (node (lf 1035923583015338118) (lf 4058707078566841466894) (lf 811059) (lf 1035923583015338118)) (node (lf 12819226791) (lf 9076798002144061472918) (lf 9408965512754617893054) (lf 12819226791)))) (node (node (node (lf 873787397950718084) (lf 132503030833321) (lf 68725718556749) (lf 3227941)) (node (lf 936845489248239752) (lf 16980091061) (lf 1062977070777794724) (lf 11274616867)) (node (lf 303139) (lf 5436399685) (lf 13503584176538181550126) (lf 138553766936676)) (node (lf 385069) (lf 1080978823360118928) (lf 8389566517) (lf 385069))) (node (node (lf 13221666949) (lf 1482805) (lf 1576329145188302926) (lf 3350935)) (node (lf 172037) (lf 17248542909) (lf 9076870067985174806694) (lf 16107462768)) (node (lf 88253503491431971867082756) (lf 1925327) (lf 62129856946225) (lf 88253503491431971867082756)) (node (lf 4094009381) (lf 522468140014780484) (lf 17114816731) (lf 4094009381))) (node (node (lf 13356032135) (lf 4228276247) (lf 17114587343) (lf 3244383)) (node (lf 188423) (lf 1859779) (lf 62129722662957) (lf 116560312827956)) (node (lf 56628003282983) (lf 13758931085) (lf 8892402629997261095088) (lf 56628003282983)) (node (lf 4228259887) (lf 51682885648454) (lf 69827243663455) (lf 4228259887))) (node (node (lf 112161729912964) (lf 12685107355) (lf 15504023779) (lf 3342703)) (node (lf 14698111123) (lf 1026937276495052932) (lf 139104127590573) (lf 117661971955796)) (node (lf 26391030841380) (lf 14966972615) (lf 2023651) (lf 26391030841380)) (node (lf 16040452239) (lf 1794139) (lf 17249067249) (lf 16040452239))))) (node (node (node (node (lf 286739) (lf 62125695672361) (lf 4501428942933745877018) (lf 2105597)) (node (lf 113811198697607) (lf 4094124085) (lf 522476937181675556) (lf 92368640737296)) (node (lf 4093911061) (lf 5839052807) (lf 9298226494919463764140) (lf 138552693194836)) (node (lf 128104984289447) (lf 8781650092566125265038) (lf 2056371) (lf 128104984289447))) (node (node (lf 2483200005) (lf 132503030800529) (lf 16980353243) (lf 3326247)) (node (lf 10134659219) (lf 8523341871) (lf 61029808136231) (lf 1597603)) (node (lf 1368227) (lf 4698177544) (lf 140203907735727) (lf 139653412798566)) (node (lf 1925293) (lf 6107619411) (lf 17114783959) (lf 1925293))) (node (node (lf 2617434119) (lf 522446697188851732) (lf 17114587351) (lf 3162443)) (node (lf 5704687637) (lf 17248526513) (lf 131957033582820) (lf 98967321215016)) (node (lf 99517145063557) (lf 5436448837) (lf 62129789599792) (lf 99517145063557)) (node (lf 11879686285) (lf 119311307415701) (lf 68726792364093) (lf 11879686285))) (node (node (lf 2751537159) (lf 3355754518) (lf 17248788689) (lf 3228003)) (node (lf 14429642899) (lf 6778691653) (lf 68726792429613) (lf 131953475846196)) (node (lf 6912532487) (lf 6376005711) (lf 958563) (lf 6912532487)) (node (lf 4228243471) (lf 122610110881991) (lf 69827176415294) (lf 4228243471)))) (node (node (node (lf 1335429) (lf 11879702697) (lf 14698569883) (lf 3195139)) (node (lf 26940249612297) (lf 68723570810925) (lf 130307766132901) (lf 117657408552976)) (node (lf 104463940632718) (lf 127008023109831) (lf 62129856897071) (lf 15772336214)) (node (lf 128105521225897) (lf 7583965201) (lf 1126035161941164210) (lf 128105521225897))) (node (node (lf 10000343173) (lf 3959857203) (lf 16980353229) (lf 3260715)) (node (lf 14161240211) (lf 1564847) (lf 60480052314150) (lf 15301640227)) (node (lf 29140078370853) (lf 181425459019852) (lf 131407143362735) (lf 138554572243056)) (node (lf 1532067) (lf 14430150867) (lf 8389615707) (lf 1532067))) (node (node (lf 10134560903) (lf 103915996881045) (lf 2089183) (lf 3293515)) (node (lf 117110136283283) (lf 140750240579768) (lf 1941739) (lf 125355600674856)) (node (lf 125906229436549) (lf 7315497029) (lf 132507191877809) (lf 125906229436549)) (node (lf 15906218149) (lf 972894631594852500) (lf 563017030879117372) (lf 15906218149))) (node (node (lf 139273) (lf 1531963) (lf 140752388325592) (lf 3309933)) (node (lf 1543675913) (lf 46734412128261) (lf 139104396091621) (lf 14362894422)) (node (lf 127004935774343) (lf 5302181903) (lf 1007699) (lf 127004935774343)) (node (lf 12819243183) (lf 8191327264458147414166) (lf 9445881521099733975230) (lf 12819243183)))) (node (node (node (lf 1597575) (lf 16174686383) (lf 68725718605909) (lf 3326211)) (node (lf 7674638247921714299016) (lf 16980091067) (lf 1062977070778040484) (lf 131951059927056)) (node (lf 122058542596238) (lf 963883583311200390) (lf 69826438291503) (lf 126459138850916)) (node (lf 8560081976655523119240) (lf 16174948557) (lf 958517) (lf 8560081976655523119240))) (node (node (lf 11074117765) (lf 12550840499) (lf 69825364451415) (lf 3211569)) (node (lf 3556941843) (lf 17114325167) (lf 8781695141208057757862) (lf 1925155)) (node (lf 55528088969221) (lf 1925325) (lf 9372022478413690945710) (lf 55528088969221)) (node (lf 3288703013) (lf 14430134419) (lf 17114833147) (lf 3288703013))) (node (node (lf 13355835527) (lf 846776247694688404) (lf 140202699579599) (lf 3227987)) (node (lf 1237015) (lf 1614019) (lf 1941613) (lf 138549740404776)) (node (lf 8412526040113556504708) (lf 15906513101) (lf 132506789224625) (lf 8412526040113556504708)) (node (lf 8707709976289488437388) (lf 52232641470535) (lf 1153060609606779068) (lf 8707709976289488437388))) (node (node (lf 92918464454789) (lf 8254906427) (lf 1859683) (lf 3260783)) (node (lf 2147663880) (lf 125908377182341) (lf 139104396091565) (lf 16107724912)) (node (lf 1384489) (lf 14027448519) (lf 679987) (lf 1384489)) (node (lf 11745419407) (lf 9076798001593970114710) (lf 141304359002353) (lf 11745419407)))) (node (node (node (lf 1089541) (lf 11879686289) (lf 6241820749) (lf 3309861)) (node (lf 1543675923) (lf 16980091053) (lf 1892455) (lf 11275624488)) (node (lf 319523) (lf 4765294601) (lf 140203907735783) (lf 139653278580836)) (node (lf 1342104577880981538) (lf 1728595) (lf 7852564565) (lf 1342104577880981538))) (node (node (lf 13221798021) (lf 33538661720085) (lf 14967070935) (lf 3293509)) (node (lf 434197) (lf 12819308721) (lf 132506789404901) (lf 16912449571)) (node (lf 88255274378863047984037892) (lf 1794243) (lf 62129856716849) (lf 88255274378863047984037892)) (node (lf 7315234853) (lf 522468140014780436) (lf 17114816699) (lf 7315234853))) (node (node (lf 1122313) (lf 3422871575) (lf 14967087321) (lf 3293535)) (node (lf 5838659591) (lf 1613893) (lf 68727060930637) (lf 117659824472116)) (node (lf 2751782919) (lf 14832738445) (lf 9445818464107209818288) (lf 2751782919)) (node (lf 7449485359) (lf 51682885648406) (lf 69827243532351) (lf 7449485359))) (node (node (lf 9731956871) (lf 12819325083) (lf 1876069) (lf 3252619)) (node (lf 119859250946194) (lf 1630279) (lf 130307497500845) (lf 125358553464916)) (node (lf 22542538801160) (lf 16040714439) (lf 2023635) (lf 22542538801160)) (node (lf 8781505959783715618958) (lf 6376104027) (lf 17249067249) (lf 8781505959783715618958))))) (node (node (node (node (lf 1161947396767268868) (lf 62125695639569) (lf 14967087323) (lf 2105585)) (node (lf 13892968591) (lf 68723570860085) (lf 522473088689405988) (lf 98965710602256)) (node (lf 6241394709) (lf 6912794631) (lf 1957999) (lf 139652204838996)) (node (lf 128105521160359) (lf 1712209) (lf 1859795) (lf 128105521160359))) (node (node (lf 4630683653) (lf 16174686353) (lf 139103053766869) (lf 3162411)) (node (lf 10403094675) (lf 1432213954964701230) (lf 60480052543558) (lf 14228414548)) (node (lf 1466531) (lf 5369282568) (lf 132507191861423) (lf 16108052592)) (node (lf 1433763) (lf 5839151123) (lf 16577781975) (lf 1433763))) (node (node (lf 4764917767) (lf 522450545680875540) (lf 1827031) (lf 3195211)) (node (lf 5704425477) (lf 17248493745) (lf 128108541542568) (lf 13087604776)) (node (lf 125906229469349) (lf 6241787981) (lf 62129655382064) (lf 125906229469349)) (node (lf 15906250925) (lf 121510330671253) (lf 563017031416119388) (lf 15906250925))) (node (node (lf 2751537157) (lf 4161060886) (lf 17248755921) (lf 3309923)) (node (lf 14429642887) (lf 5704818693) (lf 13429734148748914294828) (lf 138550545711156)) (node (lf 88859811084653856798556166) (lf 7449747535) (lf 958547) (lf 88859811084653856798556166)) (node (lf 7449600047) (lf 119311441649815) (lf 69826371108926) (lf 7449600047)))) (node (node (node (lf 1597573) (lf 97318524493969) (lf 16846119067) (lf 3227907)) (node (lf 44533509529617) (lf 8389107765) (lf 128108474179749) (lf 125353990062096)) (node (lf 122056126677134) (lf 118211393151111) (lf 69826572574799) (lf 131955757547606)) (node (lf 128105521160329) (lf 12396716465226540220432) (lf 1024117) (lf 128105521160329))) (node (node (lf 11074084997) (lf 3557187603) (lf 139103053717709) (lf 3309867)) (node (lf 7748434236364146507923) (lf 17114325167) (lf 131407277777095) (lf 15302156388)) (node (lf 55528357437477) (lf 1695949) (lf 9372026984762366017710) (lf 139654083887216)) (node (lf 1925307) (lf 14698586323) (lf 8389615675) (lf 1925307))) (node (node (lf 11208302727) (lf 846777897163571364) (lf 140202699612375) (lf 3342667)) (node (lf 117110136283269) (lf 140750240579760) (lf 1958123) (lf 126455112319016)) (node (lf 6641602578041397330052) (lf 7315628109) (lf 132507057856721) (lf 6641602578041397330052)) (node (lf 12684992653) (lf 990909030104334484) (lf 563013732344234044) (lf 12684992653))) (node (node (lf 2751602697) (lf 4228358203) (lf 140752388325584) (lf 3342701)) (node (lf 2214764553) (lf 11953940565911115702276) (lf 132507057823949) (lf 15302418532)) (node (lf 127005338427527) (lf 7449862223) (lf 1007667) (lf 127005338427527)) (node (lf 11879702671) (lf 9076798002144061571222) (lf 9445881521099197104318) (lf 11879702671)))) (node (node (node (lf 1335443) (lf 132503030849681) (lf 6241869909) (lf 3350935)) (node (lf 936845489248256140) (lf 139100906021045) (lf 1044961022799544484) (lf 138548129792016)) (node (lf 270353) (lf 1035941177349128326) (lf 13503521126143398363182) (lf 15772450916)) (node (lf 8560118009301034123400) (lf 14027432081) (lf 8389566565) (lf 8560118009301034123400))) (node (node (lf 13221601413) (lf 12148170899) (lf 69825364418639) (lf 3211583)) (node (lf 5704425491) (lf 12819341497) (lf 9076843046387410583718) (lf 1925283)) (node (lf 55528894341157) (lf 1695939) (lf 1974385) (lf 55528894341157)) (node (lf 4094042157) (lf 1744981) (lf 16980599003) (lf 4094042157))) (node (node (lf 11208417415) (lf 846777897163456660) (lf 14967038159) (lf 3277139)) (node (lf 188435) (lf 1630403) (lf 68727060930661) (lf 139649252048936)) (node (lf 1368103) (lf 14832738501) (lf 9445818464107210014928) (lf 1368103)) (node (lf 1433647) (lf 52232641470487) (lf 1153060608667254972) (lf 1433647))) (node (node (lf 79174032212100) (lf 4501284810151336230938) (lf 6913040483) (lf 3285391)) (node (lf 2147647496) (lf 954875284410613892) (lf 132507057627309) (lf 16913031292)) (node (lf 26940786663461) (lf 14966989007) (lf 549502932790951986) (lf 26940786663461)) (node (lf 16040452263) (lf 14564384981) (lf 17249067261) (lf 16040452263)))) (node (node (node (lf 1409359877) (lf 16174686381) (lf 8389369941) (lf 3211559)) (node (lf 5570207763) (lf 139100905971885) (lf 61029808365639) (lf 12080021539)) (node (lf 417827) (lf 5436399625) (lf 132507192058063) (lf 15772467302)) (node (lf 1433773) (lf 5839167571) (lf 7852564533) (lf 1433773))) (node (node (lf 1105927) (lf 270245118056103956) (lf 17114587355) (lf 3211591)) (node (lf 696341) (lf 17248542905) (lf 128108608659625) (lf 16912769148)) (node (lf 88255274414894044026257412) (lf 1925339) (lf 62129722499121) (lf 88255274414894044026257412)) (node (lf 7315365933) (lf 522464291522641940) (lf 9372081034554964132026) (lf 7315365933))) (node (node (lf 1140924423) (lf 4228177943) (lf 14967054545) (lf 3318163)) (node (lf 712727) (lf 5704884293) (lf 68727060930605) (lf 125356405981236)) (node (lf 6912548903) (lf 15906480269) (lf 9445818464106941382832) (lf 6912548903)) (node (lf 4228243495) (lf 47834259308566) (lf 69826438225983) (lf 4228243495))) (node (node (lf 11745239183) (lf 12550824091) (lf 55531981545509) (lf 3187075)) (node (lf 2214813717) (lf 5839118407) (lf 139104127393965) (lf 126458065109076)) (node (lf 26391030841352) (lf 13893165199) (lf 2023603) (lf 26391030841352)) (node (lf 1450033) (lf 6241869907) (lf 2105599) (lf 1450033))))) (node (node (node (node (lf 1106053) (lf 11215841098488869093392) (lf 16846135515) (lf 3162371)) (node (lf 927837190414786694) (lf 8389107771) (lf 522476937181429796) (lf 13087408144)) (node (lf 6241624097) (lf 56630687883271) (lf 69826572574823) (lf 125358687682646)) (node (lf 128104984289445) (lf 7583965263) (lf 1859763) (lf 128104984289445))) (node (node (lf 4630814725) (lf 1466419) (lf 14832804045) (lf 3195179)) (node (lf 14161191059) (lf 1564859) (lf 60480052543526) (lf 14362001443)) (node (lf 1859747) (lf 5369266184) (lf 140203773452495) (lf 16913358972)) (node (lf 1532079) (lf 6107586579) (lf 2056315) (lf 1532079))) (node (node (lf 4765048839) (lf 99517816152213) (lf 17114587343) (lf 3244363)) (node (lf 5704687637) (lf 104466222612656) (lf 131957033582760) (lf 116559507521576)) (node (lf 125905424130181) (lf 7315529805) (lf 141303419363565) (lf 125905424130181)) (node (lf 12684992677) (lf 990910679573217476) (lf 563017031416119356) (lf 12684992677))) (node (node (lf 73733) (lf 12416622761) (lf 1153043565163249872) (lf 3178861)) (node (lf 117657878806662) (lf 6778560517) (lf 13429788193594314162220) (lf 139650057355316)) (node (lf 96218610196615) (lf 6375989319) (lf 958515) (lf 96218610196615)) (node (lf 4058562945784431820814) (lf 135804250415255) (lf 9445881521099734106334) (lf 4058562945784431820814)))) (node (node (node (lf 1204359) (lf 132503030849705) (lf 9224371956933029675162) (lf 3252619)) (node (lf 792713258540826760) (lf 8389107757) (lf 130307497435301) (lf 126453501706256)) (node (lf 122058542629014) (lf 127007486173319) (lf 69826572574767) (lf 138552827412566)) (node (lf 6789194545579406164104) (lf 16174948559) (lf 958565) (lf 6789194545579406164104))) (node (node (lf 13221568645) (lf 483379) (lf 1135028616763703500) (lf 3326251)) (node (lf 1220629) (lf 2089151) (lf 9076870068535266394310) (lf 15435874339)) (node (lf 29139809902597) (lf 1679555) (lf 8855513644349823500462) (lf 139654889193596)) (node (lf 1053944579064430754) (lf 14295916691) (lf 8523833435) (lf 1053944579064430754))) (node (node (lf 13355786375) (lf 846777897163571348) (lf 14967070935) (lf 3178833)) (node (lf 98966046916740) (lf 140750240546992) (lf 1925347) (lf 15771959336)) (node (lf 8412490009117514285188) (lf 14027432133) (lf 132507057660081) (lf 8412490009117514285188)) (node (lf 15906349229) (lf 990910679573102740) (lf 1153060609606910172) (lf 15906349229))) (node (node (lf 335881) (lf 4094124083) (lf 140752388292816) (lf 3211631)) (node (lf 2147663892) (lf 125908377247941) (lf 132507057823917) (lf 15436636262)) (node (lf 783718705347707014) (lf 7449731087) (lf 811091) (lf 783718705347707014)) (node (lf 16040468655) (lf 9076770979996205891734) (lf 9445881518900173848766) (lf 16040468655)))) (node (node (node (lf 1597587) (lf 11879686313) (lf 8389369947) (lf 3178789)) (node (lf 936845489248256136) (lf 12685058221) (lf 1062975421309026468) (lf 139647641436176)) (node (lf 1335331) (lf 1035945575395639430) (lf 13503584177088541343790) (lf 131956697071716)) (node (lf 8560118009301034107016) (lf 16174948497) (lf 8389566549) (lf 8560118009301034107016))) (node (node (lf 11074183301) (lf 837768498751226002) (lf 1576312102422495310) (lf 3277119)) (node (lf 46732801122323) (lf 12819341489) (lf 9076870068535266164902) (lf 16107044899)) (node (lf 55528894275589) (lf 1794255) (lf 62129856946257) (lf 55528894275589)) (node (lf 7315267629) (lf 51132995510293) (lf 16980598971) (lf 7315267629))) (node (node (lf 13355901063) (lf 4228276263) (lf 17114587351) (lf 3211615)) (node (lf 5838659603) (lf 1728707) (lf 62129722662989) (lf 13087703092)) (node (lf 3154452519) (lf 15906480325) (lf 9445818464107210014896) (lf 3154452519)) (node (lf 3288719399) (lf 52232641372183) (lf 2089087) (lf 3288719399))) (node (node (lf 92368171745412) (lf 12819341499) (lf 1594330349893869602) (lf 3309935)) (node (lf 6107389979) (lf 1026932878448541828) (lf 139104127590605) (lf 17047249022)) (node (lf 22542605918217) (lf 16040730831) (lf 2056439) (lf 22542605918217)) (node (lf 16040583343) (lf 14564376788) (lf 17249067261) (lf 16040583343)))) (node (node (node (lf 2483101701) (lf 11879653521) (lf 8389369933) (lf 3227943)) (node (lf 3422740499) (lf 1564735) (lf 61029808365607) (lf 12080930868)) (node (lf 811043) (lf 5369282628) (lf 132507192058031) (lf 131956831289446)) (node (lf 1417379) (lf 6107603027) (lf 7852433461) (lf 1417379))) (node (node (lf 2617319431) (lf 522450545680990244) (lf 1827035) (lf 3293511)) (node (lf 3556941829) (lf 17248542897) (lf 132506789404841) (lf 17046683683)) (node (lf 99517413531813) (lf 1053962173398220994) (lf 62129789829200) (lf 99517413531813)) (node (lf 11879686309) (lf 522468140014665748) (lf 2072701) (lf 11879686309))) (node (node (lf 2751537159) (lf 4161159206) (lf 14832836817) (lf 3342687)) (node (lf 5838659603) (lf 6778626117) (lf 62129722466349) (lf 126455917625396)) (node (lf 56627600613383) (lf 1695823) (lf 9445818463007429755056) (lf 56627600613383)) (node (lf 3154436111) (lf 51682885550102) (lf 69827176546398) (lf 3154436111))) (node (node (lf 13892722831) (lf 16845856923) (lf 59930162274341) (lf 3219847)) (node (lf 6241394715) (lf 6912860231) (lf 8855504637150434525356) (lf 15772319828)) (node (lf 26391030824968) (lf 16040845519) (lf 2056419) (lf 26391030824968)) (node (lf 62125695688745) (lf 6376087635) (lf 17249050865) (lf 62125695688745))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x178a398c30107b1 0xe741ed47338b52 0x17142b583b88e6b 0xaa415681ae8e6f) (w 0x1ce62b585e28553 0x167c39dc0c30481 0x114c1f4473d8452 0xc041ef473f8b46)) (q (w 0xa8c0ab825e8e83 0x185c314813b0336 0x181c30686090c1e 0x161c2584743800a) (w 0x37407747458afa 0x15ec2c085e68e8f 0x1d2e2b682608e93 0x1d36224843f067d))) (q (q (w 0xf223a7c57307b5 0x9823a8c5cf0b02 0x16cc2e747538452 0x1d5e1ce83ba8eab) (w 0xfc23acc5a90b91 0x9021f5c3eb0af6 0x13ac36e43f18176 0x6ba3adc6e30dca)) (q (w 0x1292153c2a70556 0x17dc2e9475d88ea 0x19fc322475f8b66 0x1d8e14c875e8ec3) (w 0x1d9622585fd08d5 0x177a3b3c56f0909 0x8a412147698b52 0x1db62b585de8ed7)))) (q (q (q (w 0x16441df476f87b2 0x1dc62d485e0877f 0x4fc0a28715035d 0x85c0d747738242) (w 0x1dde2c9876a8eeb 0x97a3bcc01f003a 0xb420efc1e303be 0x159c11e41e38442)) (q (w 0x13ac2ea423d848a 0x1dee0aa825e848b 0x192a3bec1450499 0x66c195862d0cba) (w 0x32c11a824e8eff 0xdac1b7876e8f03 0xdbe14c85d286d7 0x18be0cd86150c5d))) (q (q (w 0x44a3b7c39d0779 0x15c42424783855e 0x1e1e2db81ae8f0b 0x17523c4c1bf035d) (w 0x11d4242478b89e2 0x1e3e26985d48f1b 0x103a3b7c5910edd 0x29408547918b6a)) (q (w 0x1e4e2b983bc8217 0x1d7a316c62d0335 0x141c2f247958852 0x11d428384a48f2f) (w 0x1e0e22587828f33 0x1e6e19587610cdd 0x16cc2f3479d8a2a 0x1e8633d860c8f3f))))) (q (q (q (q (w 0x14023d1c0050c52 0x1e9624884950396 0x14040e281cb032d 0xa5414e81ae8f4f) (w 0x143d08646852b 0x8a411f47a18656 0x1eae2b484828f53 0x97a3d6c4f70925)) (q (w 0x185430947af8452 0x2b611a80ac8c27 0xee430ac56f0901 0x1ece05480e68f63) (w 0x17123dac39d07b1 0x16d42c547b78b52 0x1eee14082cc8f73 0x155c1b984f5067d))) (q (q (w 0x15523dec2d50aba 0x1554281855d038a 0x1f062dd81ae8f7f 0x123e1c4dd0b8d) (w 0x1722306c60f0c1a 0x15cc1dd460f8b2e 0x7a416647c58486 0xd4c28147c783e2)) (q (w 0x15723e4c5570aba 0x1bc19147cb870a 0x1f3e17186dc8f9b 0x6ba3e8c34b0b89) (w 0xa7c2f047d382d2 0x1f560fe8539058e 0x66a3b5c0c30ed5 0x18a40cd47a38f46)))) (q (q (q (w 0x1f5e2b8825e8c53 0x1f661dd856b0b89 0xcaa3edc5690901 0xa440d746478c8e) (w 0x1f7e2b585c88fbb 0xb8c18f47e18772 0x1f963c982428fc7 0x93a3f3c02d00ed)) (q (w 0x30c12147e9838e 0x1ac34147eb8b3e 0x13e424947ed80de 0x1fc62b685e28fdf) (w 0x181e30486070009 0x1a2a304c4d10f81 0x36407947c180d2 0x1fd62d985e88fe7))) (q (q (w 0x3d23fbc29f04c9 0x8a413147f980ce 0x2bc20883c88ff7 0xf742b982628ffb) (w 0x200617984948fff 0x200e2ca84d50b89 0x5ea402c0bf01e9 0x15b42e448078262)) (q (w 0x34c08948098482 0x4443d981129017 0x1664146873a8f67 0x203e052810c901b) (w 0x1712408c3ab07d9 0x9f42c548138822 0xa2c2e3427d84fe 0x1d8432b427f89ba)))))) (q (q (q (q (q (w 0x7cc04347618656 0x1f7614b87dc902b 0x205e24a83570925 0xf2a40cc4d30925) (w 0x1074307481b8756 0x15c4241460f851a 0xd4c2ab481d8486 0x1bc0be481f8aba)) (q (w 0xf742b784a49043 0xb2c10887dc9047 0x86c1544825859e 0x932413c2cb05a2) (w 0x7142e88583037e 0x20ae1c583249053 0x177a416c07d012d 0x10741dd482f8a0e))) (q (q (w 0x20ce29481ae9063 0xfa241ac44107d1 0x1f7241bc3b10876 0x17aa41cc2990e4e) (w 0xb6c24b483b8896 0x20fe23a84a6907b 0x16a4420c41d0b91 0x1dfa422c5971087)) (q (w 0x12a2423c5110a26 0x141c25348498ade 0x1b5c370874c9097 0xb4410e82a68e9b) (w 0x1114237484d8596 0xe3c220846e909f 0x214e26a85c690a3 0x121a42ac2fb0971)))) (q (q (q (w 0xe2c193485789aa 0xb3a42dc06d10b3 0x1f74153885d83d2 0x86c153485f852e) (w 0x7ea430c2cb05a2 0xa9c108886380fa 0x218414b87dd10be 0x11d418084a890bf)) (q (w 0x1d662c6875890cb 0x1d62424c84907b9 0xfd440848678822 0xac01682549023) (w 0xe742c683ba90d3 0x1644381486b883a 0x13ac2e8486d8b1a 0x1c0428386fc90df))) (q (q (w 0x21ce180870c90e3 0x1e2243ac30107b9 0x13c25a478983d6 0x954119878890ef) (w 0xc923c4c2d1049e 0x1644418487985f6 0x21ee21887329063 0x125243ec5070ed1)) (q (w 0xb0c416487f805e 0x220e2c3824c9103 0x11c2442c58704a1 0xd7403c488786a6) (w 0x184e30980049113 0x12d2445c5a10961 0x223623c84bb0b4a 0x1512447c06d064d))))) (q (q (q (q (w 0x1f408948918716 0x22560a582509127 0x94244bc5050bd1 0x141c2a047e98fd2) (w 0x226e23a84a89133 0x1c0244ec6090bd1 0xb3a44fc689040a 0x10a41e448a1854e)) (q (w 0x22960f786089147 0x229e14d8293035d 0x1822454c479095d 0x22ae2f785eb0a46) (w 0x169c130829f0bd5 0x87416848ad8ada 0x15fc24b48af852e 0x6bc15885ea9163))) (q (q (w 0x132c2e848b38c12 0xb2c12787890b06 0x15dc2f747898532 0xb8c38c45ed8bda) (w 0xcc0e4814e8bdf 0x205602888148067 0x8da019c1210065 0x13442de4237824a)) (q (w 0x14ce26685328b7b 0x14b2297c4cd0a5d 0xb5418a452d899a 0xc4e16a8312862b) (w 0xbda17ac2d305e9 0xb4c17c42f785a6 0x5be091816e85f3 0xc5a0b8c12302e1)))) (q (q (q (w 0x1334298431785aa 0x13fe26584fe8a63 0x140a280c4cb0a01 0x4840a745038996) (w 0x536090814c829f 0x54a0a8c12102a1 0x46c0b241538242 0x4e608c813882cb)) (q (w 0x4f209dc1190275 0x167c3b5413d8232 0x20a614e88288ed7 0x1e9a3dec1a30f79) (w 0x10d41b547a78996 0x1d0e08c874286d7 0x12308c6110009 0x18940cd40058c16))) (q (q (w 0x1896313819a8c17 0xcaa0cdc62b0335 0x191419546278c86 0x190e324832a8c57) (w 0xcaa322c64b0655 0x194c1d4432b8c9a 0xea632a83a88c93 0x11da325c66308ed)) (q (w 0x199423b464d8cc2 0x182e33e860a88ef 0x12313c67d0c4d 0x19fc31240058cfe) (w 0x18ae33f862a8c4b 0x1862326c67f0c99 0x19ec30f46198cf6 0x192633d86488c3f))))))) (q (q (q (q (q (q (w 0x19ca325c67b0c95 0x19d40cd46538cea 0x190e33a86428337 0x18fa31dc65d0c75) (w 0x197432d463f8cba 0x184632e86108cab 0x188a322c65d0c89 0x1bc400c46238c72)) (q (w 0xcd619a80188c73 0x6216bc2d70031 0x1a8400c42d385a6 0xb5616a80188cb7) (w 0x6216cc2d90031 0xcec00c432f865e 0x197636280188677 0x62330c6ed0031))) (q (q (w 0x1bd400c46638dd2 0x19ce37b80188ccb 0x6233ac6f30031 0x1bbc00c467b8dd6) (w 0x19fe36b80188cfb 0xcfa00cc6870031 0x1a8c19f4017802e 0x36006833e8d0f)) (q (w 0x1a1a009c013067d 0x1ad431c433f8d6a 0x196e08b865a8c73 0x11da16cc12705b1) (w 0x47c3264477823e 0x192e08f864a8c9b 0x198232ec69b0cb9 0x1a9433146618d5a)))) (q (q (q (w 0x199635e86648cc7 0x19d2339c6c10ce5 0x1aa433d46758d72 0x19f6358867c8cf7) (w 0x6233fc69f0cfd 0x4c440e40198d02 0x1a1e09884868d03 0x1a860988785047d)) (q (w 0x4bc116822b0f45 0x53a351c23d0482 0xb612887e9005a 0x214a350c59d0d41) (w 0xe4c2aa46c58b2a 0x73c2e946d789da 0xd5c2c086e989fe 0x10a43a883c9079e))) (q (q (w 0x1bae1148240879f 0x1bb60a2823504a1 0x1832377c3010dbd 0xf6c1ef83a50606) (w 0x1b8c28386de8de3 0x1bd6171871a8de7 0x173a37bc14304a1 0x163c38c46e98dd2)) (q (w 0x164c36e47518b1a 0x1a40bf47858b1e 0x214e0e088a4903b 0xb3c16585eb0bda) (w 0x22d62d18457055e 0x8fa40ec2051039 0xf3245bc1310b3a 0x14142f048b985b6))))) (q (q (q (q (w 0x22ee2bf85a70972 0x93245ec22704c1 0x15a42e248bf806e 0x1e82460c5950906) (w 0xefa3d0c3a1073e 0x2f407a48c3817a 0x9540948484918b 0xefc1dc80af0ade)) (q (w 0x1e4c12048c78b36 0x174c0e287868f27 0x57c3d147878baa 0x16cc2f547a382b2) (w 0x86c10881ae9193 0x233606a860c9197 0x3d2467c29f058d 0x57425348d180de))) (q (q (w 0x100a469c4750a0e 0x8c405048d58b5e 0x235e05c80f48143 0x5f246cc15d107d) (w 0xeea46dc0f304ba 0x22f412948dd817a 0xeea46fc0af01d2 0x8c413048e1873e)) (q (w 0xef2472c0d511c7 0x1bc46d48e7815e 0x23a62d188c891b7 0x174a475c57304c1) (w 0xabc47448ed8b6e 0x1e2477c5f708ae 0x2c407748f186b2 0x57425448f381aa)))) (q (q (q (w 0x17b247bc47511eb 0x1bc0bf48f9855e 0x184247ec12911f7 0x11fc2a248ff8162) (w 0x240e2b6825e9203 0x241603782e3064d 0x19ca483c15b04c5 0x2426394800d0026)) (q (w 0xb32485c4d30a7d 0x120c355490d855e 0x2332487c119023e 0x163c24348cd81b2) (w 0x244e26a84809223 0x1bec48ac5a90d89 0x66c31b49178e06 0xf2248cc26d054a))) (q (q (w 0xa7c166491b815e 0x247e1178574923b 0x248614385ad0b91 0x248e2858159094d) (w 0x24960ec81db0bc1 0x249e2f085050ab5 0x139a462c0691189 0xb32494c6270cce)) (q (w 0x240c492492b854e 0x2432481c1d903ae 0x182c318490d8bf6 0x189c32742098412) (w 0x8bc150825e8c4f 0x24b62f9879e8c9f 0x992474c5f311d1 0x5ea497c1d903ae)))))) (q (q (q (q (q (w 0x1ec2498c11b0232 0x24c2499c4e105d2 0x1f6c2e2493180de 0x12a249ac4e10686) (w 0x146c3904045808a 0x19406080f4926f 0x24ee23a84829273 0xba43d0493d8b1e)) (q (w 0x1292174c3bb077e 0x11249fc36706da 0x15c413040458086 0x1b04394892a9283) (w 0x250e28d855c9257 0x5ea4a2c4750901 0x2c4306494780de 0x9740bd49498c8e))) (q (q (w 0x94c2c185d29297 0x178a4a7c299129b 0xd3424049518b62 0x255628d85ec92a7) (w 0x235a4abc3ab0799 0x1bc19248d780ca 0x138c0da85c692b3 0x1f6e3ed85c692b7)) (q (w 0x256a4aec03b05a5 0x1fca4adc4e30f56 0x8c0bd495f80be 0x5c009866092c3) (w 0x1940bf4963801a 0x5dc13149658266 0x259e066866482ef 0x20e24b4c15502f9)))) (q (q (q (w 0x257241cc2990d7a 0x34c1f5495d8242 0x25b6094848692d7 0x25be1a183470f61) (w 0x1cb24b8c6710a29 0x17824b9c697044a 0x19ac27249758b62 0x19e428a466b8c8a)) (q (w 0x25e62d585c892ef 0x5c00680130cf5 0xe7c1dc497b8e16 0x17ec15488aa92fb) (w 0x84c154889c92ff 0xc8a44ec5fb043a 0x894166498185ce 0x34c17d83ea9307))) (q (q (w 0xf2c1aa82f6930b 0x2406589878792 0x262e2db85d09313 0xf2c1aa800d05ed) (w 0xacc455498d8792 0x1ca400b8908931f 0x264622b87049213 0x1f724c9c5190a81)) (q (w 0x218442f882503ee 0x87410981ae90bf 0x13442f38728932b 0x494090824c932f) (w 0x265e26689969333 0xc224cdc58304a1 0xbec1f9499d8c7a 0x12d24d0c0d3133f))))) (q (q (q (q (w 0x15d24d1c3f30b0a 0xa043f049a584b2 0x115c4bf47e1918e 0x5c0098674918f) (w 0x32c16a49a78e4a 0x4943dc833e9353 0x5ba4d5c2d905aa 0x26b625a84af03ea)) (q (w 0x14ba45fc8bf049d 0x34c13249af83ee 0x101c2de49b187d6 0x26ce1d982d6880f) (w 0x2523dfc5210f7d 0x94a10ac21500fa 0xddc29843c5878a 0x19063208308936b))) (q (q (w 0xe7c4dbc0bd1061 0x46c08e82629373 0xb7c27084809377 0x186409c49bd8b2a) (w 0x270617d83e8937f 0x98a499c5951265 0x184446689c382c6 0x12924e2c62d0c52)) (q (w 0xc7a4e3c36506c2 0x19bc28b49c985f6 0x1f862ca87e09397 0x273604b80290129) (w 0x4e24e7c44d07d1 0xdec18a49d18376 0x3416a44ad895a 0xf2c21384210146)))) (q (q (q (w 0x1e24e9c057078e 0xa604a80970052 0x70c018835b00f1 0x173a018c091012e) (w 0x13ac2e741c38bfe 0x1f8617187e093ab 0x13543edc5950fb5 0x146c44e49d785c6)) (q (w 0x9e407d489d8b42 0x2766171832284f3 0x1fd243bc04d10ed 0xbfc25249db8bee) (w 0x58441f49dd8a12 0xec246814e93bf 0x9443f4814e93c3 0xeb61d683cc93c7))) (q (q (w 0x279627781490925 0x19724f3c4790925 0x230a4f4c0cd0196 0x14342ef48c385c6) (w 0x24a60dd892893d7 0x1bc406b80db0c25 0xdc24f6c6470656 0xdae28682fd06d6)) (q (w 0x12121b8c5951225 0x232c163491385c6 0x2166035885893df 0x230a4f8c4290ba9) (w 0x18541de49f3883a 0xfec1ff83ba8c2b 0x46c08e825e93eb 0x27e606e83dc93ef)))))))) (q (q (q (q (q (q (q (w 0x27ee282829f0ee1 0x162a0f1c26703c5 0xe41e449fd88f2 0x8d44ae49ff878e) (w 0xf34500c255049e 0xc861c283209407 0x44a502c2290ae9 0xfc2503c5ed03f2)) (q (w 0xe5c2364a098502 0x44a506c5ff1417 0x146c2f34a0f810a 0x6042584a118b42) (w 0x285622385ec9427 0x16941f74a178a42 0x286624783cc87df 0x26b2507c449141d))) (q (q (w 0x112c2f64a1b8616 0x2ec1468240943b 0x28861c8846e943f 0x288e1e483550795) (w 0xfb2084c1090bd5 0xfaa512c3e900ae 0x3941f94a27861a 0x28ae27584929453)) (q (w 0x28b627584f105ed 0x26be2f389af0bd5 0x902517c0dd01e5 0x992518c2290b32) (w 0x10241e44a3382aa 0x89c2c544098816 0x15dc2c08a24946b 0x221e44385d4946f)))) (q (q (q (w 0xb3251cc5070ee1 0x112c236454b8a96 0x28f6275898a9477 0x1e4251fc4790929) (w 0x180c1b747918876 0x10f42dc840e9483 0xdd41bb85ec9487 0x291e2c085ce948b)) (q (w 0x150a524c44b08dd 0x73c2804a4b8716 0xfc62c983f0949b 0x14942ab4a4f8452) (w 0x294e0b984c494a3 0xfb252ac31507d1 0x17fc1224a578762 0x296e0f0851694b3))) (q (q (w 0x1d5252ec429078d 0x179a3aac4290bea 0xe3c3df4a5f8886 0x98a3dfc5f9065a) (w 0x5c3314a618e9e 0x298e37f8013001a 0xfac1f683111365 0x7bc29849b38b4a)) (q (w 0x514119824c83df 0x1dd6105877494cb 0x299e0b4820f0329 0x12ba534c39d07b9) (w 0x16941894a6b8b42 0x12da536c4b10966 0x1dfa537c51b0b42 0x532538c2a10546))))) (q (q (q (q (w 0x17f445a4a738076 0xebc06580ac94eb 0x203e051880e815b 0x1e4621183b10f21) (w 0x98253bc27b01f5 0x29ee06e8a798e9e 0x173c0e78277035d 0x344d34a7d8ba6)) (q (w 0xec44e749a78e4a 0x29dc08649cf8b46 0x13ee27d849694ff 0x186407089070275) (w 0x2a0631686290c22 0x14be0fc83810a5d 0x243a541c2350cb5 0x33437b4a8589aa))) (q (q (w 0x2a1e49886988def 0x244e08f81191225 0x1d5a544c4d51181 0x1db41ed47578b22) (w 0x10ac27f85d08edb 0x1a6413382ca9517 0x2a364fb8931053e 0x2a323bec2670ef9)) (q (w 0x1fba546c2990c06 0x3744dd4a8f8292 0x146c2d087f49377 0xd2e1a5831e8feb) (w 0x17b2321c6430751 0xbd2548c5050862 0x16041f94a9386ae 0x212a54bc5f1152b)))) (q (q (q (w 0x17aa425c11f0236 0x29940d74a998b42 0x13bc0c881690fba 0x99c35981170442) (w 0x12f423c81450926 0xbc4f780749537 0x1e9c0d0829710ee 0x12541ab8a9b0a02)) (q (w 0x11e425e81450926 0xa7c2d286b3022e 0x24c434c826713ee 0x21a454147a7951a) (w 0x5ac0b487dd049a 0x1acc08b8191032e 0x1f403a486984ce 0x299c25b81fb009e))) (q (q (w 0xb1c3ee81690a3e 0x88425f88690286 0x1aac48784d50d6e 0xa7c34c82670f4e) (w 0x1acc08b89f71262 0x169454686bb0b1a 0x21a606983f28f4f 0x1aec2c68a850d55)) (q (w 0x26ec353490f951a 0xdcc53647a78f4e 0xa4453249ef8966 0x45407a4a6584ce) (w 0x212c53a86be94cf 0x1abc08b89bb0d4e 0x196a425c2670f4e 0x196a085c02b0216)))))) (q (q (q (q (q (w 0x134376888510fe 0x1adc2608191032e 0x45c53287751096 0x1bb60a282670d66) (w 0xac32d80a30215 0x5c40f881f30dda 0x13040cb8191009a 0x29943ba884b0d6e)) (q (w 0x1acc08b8267028a 0x231a085ca870f4e 0x45e35981170b46 0x1d642ba83fd0c85) (w 0xa5c08b86bf0b52 0x99c11082c70502 0x12a414f869906d2 0x27dc4988913094e))) (q (q (w 0x47408d893d09c2 0x163408f81190006 0x26ec3538a8d0d76 0x1adc3d386af0d56) (w 0x15d2001c10b121e 0xa043c7410b873e 0x46408e8242822f 0xf3208cc0030d3a)) (q (w 0x148c453411b8b02 0x47e106882c823b 0x4620b8c37508e1 0xc34e85930176) (w 0x157c1bb85328007 0xec17a41198aae 0x13c41c9855e841b 0x1a6621588868cb7)))) (q (q (q (w 0x1fd234ec2810595 0x167434346a78be6 0x1aae20c89328d0f 0x1e4a357c3390f7d) (w 0x166c3d846b38b3e 0x1aee2cd896e8d6f 0x1a0235fc5650fbd 0x15dc45d46818b3a)) (q (w 0x1e4e2ca89348ddb 0xdaa3d3c1b312b5 0x15e425b436b886a 0xebc4c444b38966) (w 0x1bae2c986ea896f 0x1e4a35dc3450d75 0x16543d34793868a 0xdae1c3836a8f4f))) (q (q (w 0x23fa3d8c1310eed 0x28623dfc0030172 0x174c2ea894d0b02 0x1fd62c982408fbf) (w 0x1e7a416c1370485 0x574131484b8bea 0x221e1ab85d490ff 0x1f2a45dc3850649)) (q (w 0xd5410647cb8a0a 0xe9406b83dc918f 0x11aa487c30111ff 0x9bc12f491387ee) (w 0x1f5c253493184da 0x7660ed81d90faf 0x288c01d848d05ed 0x24d618084a49267))))) (q (q (q (q (w 0x374078495b88ea 0x16cc2fb8a9892df 0x258e38a89629313 0x26ee279829d0ba9) (w 0x27de2b785630775 0x10e250cc0d707b5 0x1202541c62b0cae 0x15bc2b282df09ae)) (q (w 0x26a606689a8950b 0x2a1e2d183b107e5 0x2a3606f823104c5 0x2a6620c87d10771) (w 0x4f228cc1e10a31 0x3745304a9b8366 0x2a7e26a8890953b 0x1eac3624aa18e4a))) (q (q (w 0x133441947ab89aa 0x139a419c5a10972 0x159424284810376 0x5c00c44e78ade) (w 0x15963488013001a 0x1e820b8c17108d5 0x136c1dd83bf05ca 0xfca551c0030b86)) (q (w 0x150a552c5a30886 0x27aa553c1d703c2 0xfd452e49eb8ad6 0x20ee157883a9553) (w 0x230434083b70d0d 0xea2460c13109aa 0x1641f543a987fe 0x13c1f54aab80aa)))) (q (q (q (w 0x38c4d94aad8096 0x2abe00a8009088a 0x2ac62d784330bbd 0xef2559c74b0bc1) (w 0x10d43bf42eb85d6 0x1cea55ac0030866 0xe440064ab78456 0xc4234ab9872a)) (q (w 0x1a8e00186a2908f 0x181a3d1c0030f45 0xc00246078006 0x1e8600187a0800b) (w 0x1832309c0030c25 0xc308460d8006 0x18b6001862c8c23 0x18a2317c0030c5d))) (q (q (w 0xc30546298006 0x189600186248c17 0x1bc20cdc0030335 0xc17446f18006) (w 0x1dfe001877e85d3 0x2522104c0030411 0xc48c49498006 0x233600188cc9233)) (q (w 0x27b24e2c0031389 0xc53849ed8006 0xe0018a8094e3 0x2a063bf82df0901) (w 0x2aee28685110e3d 0x2af6308862102c9 0x12a255fc6110c59 0x184c1954ac1860a))))))) (q (q (q (q (q (q (w 0x2b160ae88649587 0x2b1e1318571094d 0xd544434ac982ba 0x2b2e0988242910f) (w 0x1f4a08ec11d13b5 0x102c07d47d38246 0xc541f540ab8156 0x714166440b9366)) (q (w 0x7843d74acd839e 0x104c538877f0ee2 0x2b3e14582850832 0x14342ef83630a7d) (w 0x1074063880895a3 0x2b4e16e8ac29013 0x98242ac15510a9 0x2b5e1148ad581ba))) (q (q (w 0x2b6620880c7077d 0x2b6e17184cb0baa 0x1a4411288c10e49 0x4c40fe817f00da) (w 0xafc56d87271183 0x2b642384adb856e 0x1b3c10f82210732 0xce419982e315b6)) (q (w 0x5bc25c4ad9857e 0x2b76157872895b7 0x2b7e26584d10ba1 0x25ea3abc0c30ead) (w 0x1ccc39487570886 0x11c423784110862 0xce419983990eaf 0x8342494ae1867a)))) (q (q (q (w 0x2b8425d820d8922 0xa7c26784cb0666 0x1c5456f8727076a 0x2b6615f82b715b2) (w 0x133c26583330419 0x2b860aa84b8841b 0x13344ac88551041 0x1c2a571c6cf099e)) (q (w 0x2b8c2d28ae595ae 0x1d5c14f81fd070a 0x2b7c3938ad9043e 0xa7c19e83390666) (w 0x1c9a3abc2b7057e 0x8943924ad98ba2 0x13c1894ae38d22 0x2ba614f8ad695cf))) (q (q (w 0x8de0d68aaf046d 0x21ee394887b07d9 0x16941d582370b15 0xccc2688ae912f6) (w 0x8e4267833d0672 0x1eba11bc7570dfe 0xb6c4e4475782aa 0x97c0aa84910966)) (q (w 0x8a444884d50e2a 0xe2c26784cb099a 0x12f454f89629393 0x159414f81fd1392) (w 0xccc19e8339043e 0x134456c82210e4a 0x272615f82b70996 0x2a7e15b82bf15bd))))) (q (q (q (q (w 0x1c2a106c4bb0419 0x265c21883e30f6a 0x204c23643e385f6 0x1ccc3b884310a6e) (w 0xc941c283e30b52 0x133c26684b905f6 0x16941fb43e3853e 0x164c0be815507c6)) (q (w 0x834392806f076a 0x7f41da88c10e2a 0x272436782bf046e 0x12c2106ca9f0e4e) (w 0xfd457247b58976 0xa7c11b820d0dfe 0x9341138ad4841b 0x1bc0c386ce846f))) (q (q (w 0x2bc17d80f10966 0x15cc0aa824f13f2 0x3741308265044e 0x204e3858237099a) (w 0x1b8414f82bb07ea 0x284a460c2b7041a 0x61e26784cd030e 0x27262588059095d)) (q (w 0xf2c4ae818713c2 0x93c2be8589046a 0x133c26681a304aa 0x133c26689c89427) (w 0x1dee14f877a95b3 0x8de18882370e15 0x91c11b877b0971 0x133c266857d044e)))) (q (q (q (w 0x1bc4b74237853e 0x1b3c1d5870b048f 0x133c26881870b16 0x1dec2d288128ef7) (w 0x2bc14f8237049a 0x284c06580cd0c72 0x1b8415d82b71182 0xe744fc4237841a)) (q (w 0x1bfc17d83110e16 0x5e4094824c8ef7 0x12e40aa81830d9e 0x133c26681fd0ef6) (w 0x18e23bdc6e115b2 0x22fc127858b014e 0x5ba053c4cf09a2 0x2bc43548138306))) (q (q (w 0x884550856490d7 0xce419981fd043e 0x1dec05348bf867a 0x1b8415d82b7046e) (w 0x21ac39340a7841a 0x16942e8824f0e16 0xaec26584d1014e 0x83437082b7057e)) (q (w 0x53a053c2370dfe 0x9520c3c1a3030e 0x192c23d818710d6 0x10cc2ba8a990c8e) (w 0xdb4003849b073a 0x1ccc2d485910bc2 0xe761888a28830f 0x1ccc218818712f6)))))) (q (q (q (q (q (w 0xa7c19e83390666 0x8dc37f82bb15ba 0x8343708589044e 0x134415b85d10e4e) (w 0x29c2be84cb057e 0x145403783e2830f 0x1dc41b681e102ca 0x19c431087290e66)) (q (w 0x10c4668611055e 0x97c13088e502aa 0x1bfc2c8849b053e 0x174439382270afa) (w 0x132c15f84d1056e 0x8d40c386390036 0x83437080a7046e 0x34c157887a830f))) (q (q (w 0x15f40c3829f04c2 0x17443938589044e 0x132c15f84d1056e 0x2b543854187814e) (w 0xa7c0538227030e 0x61e0ae825e814f 0x61a106c15d02f9 0x4c44b141878452)) (q (w 0x141c0348ae2846f 0x1ca40ae877102fa 0x1c7414f81fd055e 0x1c9411086cf014e) (w 0xa7c15787291472 0x2a7c39380a70e3a 0x29e094883c80d3 0x133c265817f064e)))) (q (q (q (w 0x1b8414c85d0856f 0x13442c685930e4e 0x30c07842bf8996 0x1dee03786ce87c7) (w 0x124a435c0dd0e69 0x21ee26784cb098e 0x2a72460c4dd0efd 0x1dec1064a1382ba)) (q (w 0x9923bdc6cf03fa 0xa045274a298bba 0x1c2c06e8740953f 0x17a42f685a30862) (w 0x1a42fe84d1099a 0x15940fe8a4a9543 0xccc19e8339043e 0x1dec11087250a0e))) (q (q (w 0x17a23bdcaa10e52 0x21c3d945e98b42 0xce40d4816f043e 0x15408947b380d2) (w 0x10c43d9805180a2 0x2a8617d84b28f67 0x1b3c035821f0d21 0x1b3a56ac959064a)) (q (w 0x1e40484ad99042 0x29b4003804f00a6 0x87c367882102aa 0x1554392838b0d22) (w 0x68c0fe8ad5070a 0x133c26583390666 0xbec266877b0e3a 0x3743d98a608123))))) (q (q (q (q (w 0x12bc0aa85a50e16 0x1c7426780910966 0x24626680690ef6 0x29840b7843100a1) (w 0x1a40d481550306 0xb04128405181ba 0xa3d9c57d04a6 0x4ac001c0b30542)) (q (w 0x1b841148ad70262 0x4a405780230f66 0x55c037817f12de 0x1ca40fe821f0d9e) (w 0x1a43bd871d0bd2 0x3ca3d9c4d1099a 0x2b760358a6d822a 0x2a608880a901f5))) (q (q (w 0xce419e8add0ac9 0x1ecc56c4ae38666 0x14425c8ae3043e 0x1c7426781fd01ba) (w 0x14604884cd0ef6 0x12e40aa818315b1 0x7f4028897b0b4a 0x13343bd871d099e)) (q (w 0xccc19c833d0122 0x1c2c06e8a6c80a3 0x1f3417186ff07ea 0x1594367896300d6) (w 0xccc11282210976 0x1dec38e833d0672 0x1a7634e873c8307 0x1bc0bf80a70645)))) (q (q (q (w 0x87c36780a78992 0x1ece392838b0d22 0x14417d8ad50306 0x24426784cb03fa) (w 0x132c0fe87b280a3 0x60e0488ad5099e 0x104421487b70e4d 0x10c41ec870a8f67)) (q (w 0xf1c233839b0756 0xb8c23f86ff0f66 0x1ac3e6817f05b6 0x12ec2b286cf12c6) (w 0xe140c182250442 0x1ca415f81fd15aa 0x1a43bd871d0bd2 0xcf404884d1099a))) (q (q (w 0x60e02883330672 0x136c4bb4ad985f6 0x1db40de8a710c5e 0x10a420887270eb2) (w 0x1bfc1d184710f66 0x1cd41ed82a10546 0x1ca415f843114f6 0xada39ac46f01ba)) (q (w 0x1b3c26482b780de 0xe142a98399043e 0xccc0fe82fd0e6a 0x1dec38e85e90672) (w 0x1a626884cd00d2 0x111425c8aab1025 0x60c034897b0b4a 0x1c7426781a915b2))))))))) (q (q (q (q (q (q (q (q (w 0xcf404884cd0ef6 0x14602883330672 0x1b3c26784cb014d 0x24601c82f480d3) (w 0x8a4095812f0005 0x1c2c3708ad712de 0x15f42d28729049a 0x1a417d84b91066)) (q (w 0x5540ab817f0252 0x1324410806f08f6 0x13340d181fd0d9e 0xb0c26781ad0d6a) (w 0x1dec38e8551058a 0x180c393400380a2 0xc25e8963117e 0xccc19c833d00a2))) (q (q (w 0x1fea001c77b0e3a 0x93438586e101ba 0x5540c0857d0b4a 0x2b5417d84b3095e) (w 0x8842b287250716 0xb0c26784cd043e 0x1c740288003058a 0xccc19c833d0ef6)) (q (w 0x124c11b86e0814f 0x5540948745049a 0x1b3c037817d02fe 0x132c26681fd014e) (w 0x14416282c3099e 0x1c741998339067a 0x1ffa001c0030ef6 0x20e456f405181ba)))) (q (q (q (w 0x1242053c7270352 0x276a0c0c49314e6 0x1540b741838b42 0xa044218838846f) (w 0xb161dd86fe8587 0xcce01c80a505a9 0xce626584d10b9d 0x27e219ec7f104bd)) (q (w 0x154606e839991d6 0x27fa2a9c3ab1551 0xefa39ac4290756 0x110c2f8423b8476) (w 0x4e23a2c4cd09a2 0xe8c1ec477b8046 0x6e40de84828f67 0x13442d18a5e9027))) (q (q (w 0x1bc1064843899a 0xc1c0708848917f 0x186630c86289093 0x276e2d584130b89) (w 0x19e252fc57d0499 0x142c3bf4a738c5e 0x2b562d485c69553 0x1dfa56cc26d0efd)) (q (w 0xc5226bc4d909ae 0x2b960898ae380a6 0x2b7c575c28107e1 0x2bbe035832495db) (w 0x1114578c3f507d5 0x2bce06980dd0e16 0x1c5448286ff14da 0x1bc1c2895905f6))))) (q (q (q (q (w 0x156c1cb86910d9e 0x12fc00184cb099a 0x1c9426685570976 0x1bfa57ac0030996) (w 0x1c5453682e315e6 0xc9417d83270982 0xe5c348806b070a 0x133400185570ab6)) (q (w 0x4a424b4a6d8996 0x1b3c262815d02f6 0xb6c38e84cf14da 0x1a440358385064e) (w 0x13342ad8557072e 0x532348c0030996 0x2bd43484a6d806e 0x35407746918e4a))) (q (q (w 0x21e6037887895e7 0x274624289d10901 0x1e6a104c64f0411 0xe8c327c515137a) (w 0x1e6e1ed82fd0ade 0x1a4634886050e49 0x1ace06182e30d65 0x1c9622283f508d1)) (q (w 0xb8c57ac41312f9 0x189e313838c95ef 0x226a57cc0b501e1 0x3ba0afc15f060e) (w 0x10a41624307919a 0x15cc05d85cf0822 0xafc3708adf15d6 0x13442df8603014e)))) (q (q (q (w 0x41c36242c58996 0x16a426a85c515bf 0x1a4416287270b1a 0x2bf60dc88fa95f7) (w 0x2bfe2e281070b8d 0x16342ef82b70a6e 0x1a4416287270b52 0x2c0657d87150d9e)) (q (w 0x15d2581c06f01e1 0x184c23b8b058462 0xf4c01186450656 0x1694385896f0866) (w 0x1a417d80470972 0x5540bf81290926 0xd8c410806f0712 0x133438e8b01056e))) (q (q (w 0x163429a84cf0996 0x1a4416287270b52 0x1a657d87150d9e 0x1a424d88fd10f5) (w 0x1c5436786910a6a 0x106456c406995f6 0x14e42e285c70826 0x163439985df0a1a)) (q (w 0x2f44fa48fd8b52 0x2c06136877f15b3 0x1dc429c81070b89 0x16a42c688451602) (w 0x1c9c0ff820311fa 0x2562422c691058a 0x10642e24b0186ce 0x2c044228b0789b6)))))) (q (q (q (q (q (w 0x1c9c2d4858d11fa 0x1a4410181ff058a 0x10440818758908b 0x25bc47ec0af079a) (w 0x12e42bd85a50e16 0x125c094817b02aa 0x256419382fb05b6 0x1c7442286ff00de)) (q (w 0x1c9c26784cb099a 0x12aa422c715058a 0xc044ac4b0982ba 0x251e0ae89469617) (w 0x21ec3678b0d8252 0x1c5429a88450936 0x1a44367806915f6 0x211429e8afe908b))) (q (q (w 0x1c9c2d4858d00d2 0xeea034c691058a 0x10742e241018202 0xd8c2868542908b) (w 0x14dc15b871490f7 0x1dfa15bc69109aa 0x9b41a2828f082e 0xadc2e285c70a8a)) (q (w 0x1ccc2ef850f0a1a 0xb1439385a90b1a 0x1dc257dc6cf0d22 0xb1439382b711b6) (w 0x1dfa15bc6cf00d2 0x143c1a28287051e 0x171c2a0854507f6 0x2bec43d82b70b8a)))) (q (q (q (w 0xb1439385a90b1a 0xf4c4ac42b78d22 0x10dc58584770aea 0x18ac3bf865704e2) (w 0x16343ac83fb0c8a 0x136c29e820303fe 0x14e42ef877109aa 0xb1439385a9056e)) (q (w 0x1842138c6910d9e 0x1efc47980f500ca 0x9c4136862d12be 0x1dc410181ff00d2) (w 0xb1439382b70a72 0x177c58086cf0d22 0x1c9c2d485390a7a 0x1b3c15b8691058a))) (q (q (w 0x163420b85c480d3 0x9c616287270b52 0x191243dc06f064d 0x9b43168271083e) (w 0x2b4410181ff0e66 0x16a42c685c70b8a 0x1b3c34882c50e4e 0x236e143877e84e3)) (q (w 0x236c1a4834510f5 0x17142e3827107f6 0x7fc101806915a2 0x1c9c2c685a9056e) (w 0x1a634886cf058a 0x1832138c1dd02f9 0x25d215bc62902b6 0x21e41f942c58542))))) (q (q (q (q (w 0x23ce2fe884290f3 0x1c723a2c5a30e89 0x298414f815d0bd2 0x210c38580dd14f6) (w 0x1b3c26684d10bfa 0x1c724bac0690e52 0x17b257dc26502ba 0x133414f8b018bfa)) (q (w 0x25d421880690e52 0x16ac1fd85c49617 0x168406e8afa961f 0x17f442185e70e16) (w 0x1ca426684d11616 0x1b3c4ba843100d2 0x35c06d861280d3 0x16b414285c681af))) (q (q (w 0x21ae43586fe8d9f 0x21ac19cc4290671 0x1cf2435c7270c06 0xce437086ff0f76) (w 0xc14f8603014e 0x143c31449758e4e 0x104414085d495f7 0x1ce43f883bb0482)) (q (w 0x1ca437086ff0186 0x210c05382bf0672 0x21ac38589750c06 0x1dfa15fc7270996) (w 0x2a1438a4339836a 0x12cc30e84bd0c56 0x20bc4f5871d02ca 0x1a40b98691099a)))) (q (q (q (w 0x1c723f8c56b02aa 0x1fc439488330e82 0x77402382fb0746 0x29841ef83db02aa) (w 0x6b435a81a301ba 0x29c20d1ca7b099e 0x171c20c841309ba 0x1ad62d4858d0eb2)) (q (w 0x18bc1cf84db0655 0x2b3c14583bb0b8a 0xb1c13386e10186 0x1a400186b50502) (w 0x16a42c68691053e 0x27fa35ac2a10546 0x1b823f8c7590822 0xa041638267051a))) (q (q (w 0x2abc51286390fe2 0x1ad437f83ab07ea 0x111414f80690006 0x177c38e850d0b4a) (w 0x68c38585a9105e 0x1d1439482bf0d22 0x18e60d1870b053e 0x98235ac2e306e1)) (q (w 0xeac40880d3146a 0x1ad2268c4cf09a2 0x1dcc24b46b588ea 0x23cc39447458e2a) (w 0x1c2c15f87330fe3 0x14fa0d1c6390346 0x18e62a182bf836e 0x1f0a421c0c11291))))))) (q (q (q (q (q (q (w 0xc6c3b747c38502 0x37405e8a6912de 0x1b841148aec8edf 0x29e3938603014e) (w 0x1ffa393c8cd04c1 0x1ffe06e8041007e 0x25f426a82db0e89 0x6b40d483fb161e)) (q (w 0x68c03484cf0996 0x1d1634880a70b1a 0xb1a435c6250c39 0xc14f8a710f86) (w 0x29c2d486910b1a 0x143c02381648f87 0x154451c877104ca 0x5cc19586230f86))) (q (q (w 0x10d434880a700d2 0x22f23e1c1a30866 0x22f6163824f053e 0x16a43e184db15fd) (w 0x37434880a70b1a 0x23e2479c06904ce 0x133447987290bfa 0x171a479c1a30862)) (q (w 0x22f43e1828109b6 0x29c2c680030b52 0x37403482670d22 0xa0436287728f87) (w 0xa7c12782510e96 0x17f44cb85ed0afa 0x3bc05787c30e52 0x1b84479826701ba)))) (q (q (q (w 0x1a40d681a9099a 0x29c38581a30862 0xd1429f47c38d22 0x29c245ec4db0b8a) (w 0x10cc2ee88bd04fe 0x16340d185a9086a 0x23ce56b8691014e 0xa7c4798b010e51)) (q (w 0x68c21884cd15ae 0xb0a266c7c30e16 0xb0e053858d0352 0x10dc32b8b070c55) (w 0xb1c14f85e10a1a 0x68c00187450586 0x1a413386910b1a 0xc7a161c0a70b52))) (q (q (w 0x169438e470b86ce 0x1c2a268ca3909a2 0x1c7616d870b86c6 0x13741fd84970efe) (w 0x171c2e487150ee6 0x22f416382810d8a 0xa7c15182a10bba 0x133c26581ad0352)) (q (w 0x1a442c681a30006 0x1a413380a70b52 0x10c416186ff09a2 0xf4434880a70346) (w 0xe26687f1099a 0x902034c86b02c9 0x29c2c685c90ffa 0xc30786e08347))))) (q (q (q (q (w 0x68a0d4c0a70b52 0xfd41d58229051a 0x29c2d481a90dfe 0x1fc400186e1099a) (w 0x20540894003899a 0x8f409586a2814f 0x6a61cb855a8347 0x129a0d6c5931011)) (q (w 0x141c41782c38ad2 0x133608286ea8997 0x129a267c1631091 0x1d9a268c1dd03ca) (w 0x324306469185c6 0x17c06d80f08dc3 0xdb41b185428dff 0x1ca6013817e8e2b))) (q (q (w 0x1da23a2c5f51191 0x10d41ec876786d2 0x1f0e17183bc8ee7 0x1fc62c8841312f1) (w 0x3c23e1c5910f85 0xabc4c447fd80be 0x5ec54d817c9013 0x212618d80f0902b)) (q (w 0xb42435c22f0c59 0x1ca2464c2990c06 0x134c4b640218042 0x2582394c5d5129a) (w 0x8c0bf48f3803a 0xa844a8401d803a 0x8a409587429293 0x9b42f1494d8262)))) (q (q (q (w 0x11e453549518b62 0x21a4b0c4bb0a36 0xe3c1cb83930026 0x21e001846d0226) (w 0x15d24b6c64508ed 0x7fc314447788ee 0xd3427449758406 0x1064209864692f3)) (q (w 0x265e2d0883a9313 0x265a139c2730ae9 0x15b42e249978bfa 0x28ee2fe8a3a946b) (w 0x8f2534c60d0cd1 0x1ed254dc12b0512 0x1ed62d084790a36 0x11de2ec850708ed))) (q (q (w 0x12422ecc63b0c35 0x37c4714acf8976 0x53627c814c81bf 0xaa2471c479159d) (w 0xc0d742a98006 0xa9e00182a6835f 0x1e923e4c0030f91 0xc3ee47a58006)) (q (w 0x2136001884c8fbb 0x2282430c00310c1 0xc45348a18006 0xa560018294914f) (w 0x2092459c0031165 0xc00648258006 0x209e0018826801b 0x232a3c3c0030f0d)))))) (q (q (q (q (q (w 0xc00948cb8006 0x5e00180168027 0x25fa4c6c0031319 0xc42f497f8006) (w 0x2656001899490bf 0x22724e9c00313a5 0xc53e489d8006 0x1dd6001877494fb)) (q (w 0x1f4a55cc0031571 0xc08e47d38006 0x1b9c40486de8007 0x20261808b08823b) (w 0x4f212bc2570ae9 0x1ed4358413d8376 0x48c35686c10d72 0x38418183dc959f))) (q (q (w 0xb2c294883895db 0x2bfe2fe82af0bda 0xb1a48fc5ad123d 0x3433f4b0183fa) (w 0x2c2e5388a82960f 0x1dd2588c0170cc9 0x17f416782cb0522 0x12fc5374b13855e)) (q (w 0x88445788a094df 0xa5c1544b158c0a 0x2c6616782d1162f 0x85c3ee82a90595) (w 0x2c1a58ccb190416 0xc92583c0170026 0x484128405d80ba 0x5c32e4b1b824a)))) (q (q (q (w 0x16dc5454b1d801a 0x20a43ba878714ca 0xa6446481e30416 0x2a2e53f811283c7) (w 0x2c4251fc4bd147d 0x1b92588c00d0026 0x14bc08940c7818e 0x6bc2d082b10bda)) (q (w 0xacc50342b19166 0x281e28285ec8567 0x28fa158c2b30561 0xaa416742b3828a) (w 0x2c8603e808e963f 0x83e1078219035d 0x175203dc07b0d09 0x16ac2014219838e))) (q (q (w 0xe441ca8b108807 0x2c760098b1c9623 0x37c591c1dd02c9 0x134c2414b25951a) (w 0x78e30181e28907 0x2282593c217054d 0x2ca614d82930eea 0x2b4a595c99903c5)) (q (w 0x3043094ad385ca 0x2b4c1de4b2d816a 0x2cc628785e0965f 0x11b2599c5490965) (w 0x2cde2ff8b35871e 0x191a59cc50f0a81 0x6e409d4b3b8c3e 0xd161a2831e8277))))) (q (q (q (q (w 0x1fba59ec9950599 0x147c2584b3f8282 0x2d0e2248b369683 0x156a5a2c35308d9) (w 0x17fc4ea45258a4a 0x13ac2608492968f 0x1eb63d682f49693 0x2af259cc9251671)) (q (w 0x2d2e2f080670a1e 0x125424980391525 0x8cc09f81ae9527 0x129a5a6c24f04aa) (w 0x23025a7c50b02c2 0x1c0a948c189b6 0x5a429884ae82a7 0x2d4e2cb83b896a3))) (q (q (w 0x2d562a283650a81 0x6360c6818b012d 0x22ca5abc2f50f49 0x1684425498f931e) (w 0x1ac3424b598a4e 0x108c2158b0696b7 0xb2c27c82a696bb 0x1840784b5f8ba2)) (q (w 0x2d8e28284b296c3 0x17c25b2c3010f31 0x1dfa5b3c1130a5e 0xef25b4c4190826) (w 0xb8c5a9447d88fa 0x98c0ee891896a7 0x2db61c9847096d7 0x157a5b7c2810e79)))) (q (q (q (w 0xa2c48c4b7189de 0x2d8e17d8b6296e7 0x1ae25bac20b0f0d 0xb2a5a4c1211692) (w 0x16dc3ba4b77854e 0xb4459382ca96f3 0x4bc4a64b279652 0x2ca60f58786929b)) (q (w 0xa9a029c0530625 0x20a646482cb1052 0xb32464c8cb0599 0x45c3404b7b854e) (w 0x167c5024117847a 0x281627982a88d03 0xb245bec4f3054d 0x53424a4b7f8ba2))) (q (q (w 0x28142ab414d8922 0x155e44e851b0d4e 0x12c20c1c5290305 0x8a439d46a78a52) (w 0xa6c15481828e77 0xa9c59e4183914e 0x2dd65ba82cc940b 0x1cf25c0c41b0775)) (q (w 0x265209dc76b0276 0x1f4c3534a3d947a 0x2422353c5a1035e 0x6ba5c1c51b0a3a) (w 0x5545b14b8589e6 0x2e1e2da8b1c96c7 0x6024f3c4bb13cd 0x3ca5c4c5cf0afe)))))))) (q (q (q (q (q (q (q (w 0x1eb40a6405f80be 0x1fba0a6c00b0242 0x2aa210cc4f90432 0x4ac11f47ad8a12) (w 0x18e031817c847f 0x2a1a3f7c03511e1 0xfd439a444d889a 0x20ee2fe883a8e6b)) (q (w 0x1eda32dc5ff0cb5 0x49c5a447b78b1a 0x20b62ce882c91e3 0x268a543c59f156d) (w 0x166413f49a38b4a 0x2aa62cd8af684ff 0x2c4a42bc59510ad 0x99c58c4ab784ce))) (q (q (w 0x78e13381e295ef 0x155a589c2671655 0x26645a645578bf6 0x2a662cb8a989633) (w 0x2c522cfc59f0f89 0x16342e447c584ce 0x7660b081d8962b 0xba2000c0011649)) (q (w 0x170455142e98b36 0x2a8e14c8b128b83 0x2c9a0d6c28d0359 0x112c57f4b138c06) (w 0x122e24585d495ff 0x2e12592c373095d 0x2c9e2e985d50b6e 0x90a595c1bd0a81)))) (q (q (q (w 0xe442364243825e 0x2d361a782f49693 0x11e44f381c70301 0x83c3de86a6838f) (w 0x1ef621582f48d4f 0xa5614a88ed035d 0x49c360851b1115 0x15fc2e9488b8246)) (q (w 0x45e098811691db 0x1d7a5c2c5b50dd1 0x8443c341838306 0x1fc0894b8b859a) (w 0x10ac5314b8d8892 0x2ca41684b8f8846 0x7ac0d74b298596 0x26d41b984b883d7))) (q (q (w 0x10cc1d188d49723 0xa0c144862c91ab 0x2e4e54286468513 0x25ba5cac22b0481) (w 0xc0c13280df1696 0x2d2e06e874b0aa2 0x2acc2828aa10aa1 0x28ce06e8a3301ba)) (q (w 0x2a865a586e3097e 0x77403081b900d1 0x98c4b786eb04da 0x374114877704c2) (w 0x2400380e69697 0xe543a680790226 0x229c03e811f011e 0x87c34f8b8b0536))))) (q (q (q (q (w 0x2d2c5504b978c06 0x2e5a550c49b02e6 0xe9455e4b978852 0x2a8414f8b969733) (w 0x25bc02d806b0d0a 0x5cc5a586d907a2 0x60a550c76f0936 0x2a843738b978852)) (q (w 0x1dbc5a586d90d3e 0x1db2550c1730936 0x5dc5a54b9b96c6 0x5de06e82290eee) (w 0x25bc0bb82470d85 0x298a0bbc49b1542 0xa8c5cc4aa18722 0x37453d8a6107b6))) (q (q (w 0x2b2e2ce8aca9733 0x1a6c3638b970da9 0x2e7e02383de973b 0x12e210cc2191711) (w 0x2b9c2594b898a56 0x2cdc2a785490326 0xc4a573c4bf08da 0x2ccc59b8ae702a6)) (q (w 0xc4a0a9c4bf08da 0x12d4258837b0026 0x16d41e687d305de 0x11e42bb85810b6e) (w 0x1ac1934ae7897a 0x4c00b82d29667 0xbbe17982ef067e 0x25c25d0c0bb02ed)))) (q (q (q (w 0xf7c3b686f106d2 0x1bc61a1832286d3 0x1ce202fc0db00bd 0xda43b683db03ca) (w 0x28cc0c28b9086d3 0x2dd4236829f0556 0xf344438b070892 0x174c2bb85810b6a)) (q (w 0x180c34f85d711da 0x6163b786d90852 0xf4c1328aed1579 0x25c606e855114f6) (w 0x135c2e78ae70db9 0x11b41c2853f09a6 0xf4421884330bba 0x2b9e3b786d90852))) (q (q (w 0x3745308b9f1731 0x25c41508ae69723 0x61414d88a703aa 0x2e45c88b13086a) (w 0x2bc24d86030162 0x61637181730d3e 0x1f4c0e18b4702a5 0x2c1c14d82930b6a)) (q (w 0x10c414f8b4316ea 0x126c1e88b911466 0x10a430081730d3e 0x88432d876f0db2) (w 0x54e0c280b9097e 0x228446581150d09 0x1bc14d829301e6 0x1a7c30184291652)))))) (q (q (q (q (q (w 0x265445041858d86 0x6123e9c29b0526 0x2e8436c815304d2 0x54e0bb876f01ba) (w 0x1b9a0bbc0f90cfd 0x2e8434f81530306 0x2c1c22c811c830b 0x126c0c28425085a)) (q (w 0x1dbc36c81530dce 0xe2c02e411d9742 0x10cc1d183da80bb 0x150c26f8afa82a7) (w 0x191c4ba83890a8a 0xe961d28a18830b 0x2ca2216c6110511 0x38448344598c06))) (q (q (w 0x137e308847681c3 0x45c35080af1171 0x241e31789768d43 0x17542db84f31409) (w 0xbdc52e49718ba6 0x20f6269883c92ef 0xc4a43fc22910fd 0x48c09384b906f2)) (q (w 0x12ec0e34a058022 0x99c16441c789d6 0xa7c53c4a198442 0x99c09f824c95cf) (w 0xf161e2849695f7 0x2dfc153858315f5 0xa6411082671432 0xa6c15480029433)))) (q (q (q (w 0x2bee06783cc8007 0x5c006801305ae 0x2dfe27b82ef067e 0x1a1a0d1c6ff0345) (w 0x160426983cd05b6 0x15c424181c28d0f 0x10a435088b70b02 0x1a1c2e944838262)) (q (w 0x2bc241828113e2 0x2562241c429022e 0x1b7c377895b0f96 0x1a1e36e86c3098a) (w 0x1f4a350c581078d 0x10a434d8b290d36 0x120e24186ac8dff 0x16dc4ca8ae90591))) (q (q (w 0x1e1424187d30ba6 0xf32241c6ff0852 0x149237fc49714da 0x149614988a7132a) (w 0x2c723e5c43d1421 0x1f4e1b785b51686 0xf3245bc33f12e1 0xdbc2c0894f13c2)) (q (w 0xa6445c872892e3 0x91a394c36f0b02 0x278639488b9815e 0x13c43e98a6d8b1e) (w 0x1f4e214829913e2 0x121609982e70909 0x285a574c8a7164d 0x2bac2e94b27855e))))) (q (q (q (q (w 0x83c52881ae9723 0x13ac2bf85b7167e 0x196c3a6420f8982 0xe5c506807d031a) (w 0x3745898add0d0a 0x29462148ae90442 0x2b5c14f8aeb0599 0x99c1264b3f8452)) (q (w 0x2e6609081250532 0x25da5cfcabd04c5 0x2afa4bbc42913fe 0x2a342678b4f045e) (w 0x11d449e813304c6 0x2a7c3af4ba182ba 0x3745d04ba38852 0x60c36f893b025a))) (q (q (w 0x1a7c36186dd0dc6 0x1e143aa84d31746 0x1425d0c4290ec6 0x45a5d1c15d0602) (w 0x1b8a08bc7170176 0x1c5c2c7811713c2 0x68a08bc4290da2 0x1b8c0ea80bb0b26)) (q (w 0x174c5208281114e 0x1ae436884290b6a 0x15fc2c086fe8347 0x27c42e7829b0532) (w 0x68c4d382ef09ee 0x2a408941a38852 0x229c22482a7010a 0x1ae419b829b0526)))) (q (q (q (w 0x1ae41348b768153 0x1422e7c9f109f2 0x21ce1e8815d10e6 0x12e24d3c4290fbd) (w 0x5b6295816d061e 0xcd40b688730e3d 0x173c4d380cd0196 0x13e42bb85b7035e)) (q (w 0x2a44f885d311da 0x2a621486d10d72 0x2b0a187ca4f0dc5 0x21d448789dd0746) (w 0x24f42678481004e 0x1a7c0c186df08ea 0x3741878a4f0dba 0x1e143af828109a6))) (q (q (w 0x10a437483410ec6 0x1b9a0c1c7550b66 0x160c126430f9546 0xa64133836f028a) (w 0x208c14f8a068b9f 0x33a374c0dd0aa2 0x24c341475f8146 0x2dfc5238a5c8127)) (q (w 0x11ba3c2c42905de 0x24f61c788738892 0x156a4d3c44716b1 0x26ec14a49e189e6) (w 0x1ba421883de948f 0x84c45346e981ba 0x2a4614f8a9094bb 0x20fa5acc07f0051))))))) (q (q (q (q (q (q (w 0x2dfe2c7893b02ea 0xa604a81cd0051 0x15fc14d82990301 0x60627589d5048a) (w 0x2dfa4eac3010f99 0x13fa5d2c8990a0e 0x15ac3984acd959a 0x1a842e94ba7905e)) (q (w 0x2ea60fe891c8d43 0x1a7a5d5c15d0995 0x5b458e4bad9332 0xa542bb85b513d2) (w 0x11e434d85d30fbe 0x28a65148a9c82db 0x141c5644baf82aa 0x2ece03280d69763))) (q (q (w 0x2ed62ef81e50a29 0x125c24c8479098d 0x5fc16d84d30252 0x814036888f0a8a) (w 0x1fde0aa87f680db 0x223e00c821f031d 0x1572266c1070999 0x7844e54b839706)) (q (w 0x21964ad88650c56 0x28624e5c3010dd1 0xf4c2524a198c02 0x2ec5a543d38ade) (w 0x84c2418686976f 0x9a4300842915d2 0x15741c788b68907 0x16d432d82cd03ee)))) (q (q (q (w 0x10a414c836f0426 0x18042148483148e 0x1ab456286b08907 0x120e26284830d36) (w 0xa6c37f8b4305dd 0x16042da857f13e2 0x120c21484eb0386 0x17fc4f882990bfe)) (q (w 0x1b520e1c48309d6 0x1b443658ba116ca 0x196e30186e88907 0x11cc1c2890b0431) (w 0x141c218893508da 0x120c32d86d5174e 0x1b3436883010c06 0x86621481c3098e))) (q (q (w 0x91a054c0a90345 0x2e8c36f81a38176 0x2e8c24142198432 0xa7c08844838386) (w 0x2e9c04185e10862 0x2c744f482950a0e 0x20e214869b0daa 0x125409082491651)) (q (w 0xa6447689d505b6 0x2a406580fb0106 0x120c3ef84f709f2 0x16dc2d38763098e) (w 0x290414c89f10b6a 0x20e0e182190852 0x10a43668a6d0e25 0x2a445c87de8153))))) (q (q (q (q (w 0x10a414c80830d9a 0x141c40440838432 0x20e30180828153 0x1ba20e1c221167d) (w 0x1f1452842198dde 0x120c5cc869e8907 0x70e30080830386 0x10a459f8b791721)) (q (w 0x1d02241c2290c06 0x120a32dc95b0bba 0x37456b865b0d82 0x1ae45b286c08907) (w 0x78c5b286e28cb7 0x180c0c1865b061e 0xc3e30181830906 0x141c18080dd1045))) (q (q (w 0x60c18787170e36 0x176c12b41838c06 0x60c04142579566 0x23ac43a41838386) (w 0xc3e0d988988387 0x2602241c2190dcd 0x974255465b80ce 0x180c2e746879046)) (q (w 0x1b045758b748b9f 0x8a456b86e9053e 0x208a37fc4290c06 0x2b5c404c7410bba) (w 0xc0437f830101ba 0x180c2e784828dff 0x20c0c186ff0852 0x37440485508307)))) (q (q (q (w 0x60c37fc3010907 0xb8403383228307 0x10e45418657000a 0x208c1ef83a306da) (w 0xc0406e84cf13f2 0x5cc5db42e1921e 0x202455186de9013 0x442041c1830106)) (q (w 0xa7c25c838106fe 0x98c13080fb02aa 0x89c2c382350466 0x87c16341838afa) (w 0x202608e80828703 0x155c38d858f0e51 0x17fc40484290106 0xa6410982cc8aaf))) (q (q (w 0x2e412347298bfe 0x28cc14f8728916f 0x17fc52380830aae 0x26ec4b888090852) (w 0x155e40484290bfe 0x10a42ab8121129d 0x1b2a2abc5ff1012 0x20242ff87d3048e)) (q (w 0xf322abc557015e 0x72c2c084ff110e 0xa644a78a410baa 0x155c40484290c06) (w 0x1dbc1238b9c8397 0x5545304729815e 0x15040f785dd0962 0xb3456681fd065a)))))) (q (q (q (q (q (w 0x1ca406e8a33053e 0x1754476857709a6 0xa643b18a41022e 0x132421480830c06) (w 0x45e2ab81cb1012 0x72e3df87f90c21 0x155e0d581a7148d 0x45e08b8aa31011)) (q (w 0x1ca61e687ef0129 0x202421482990fbd 0x5b23b1c603022e 0x175427b84f9048e) (w 0x1d8c05786030532 0x20c08b88090852 0x202421485ce8107 0x18c2041c1170106))) (q (q (w 0x221c27f41178c16 0x13fe066889482db 0x173e1d583f507d1 0x22a23b1c0d301e1) (w 0xc541f947d38a3a 0x1fe61cd83f28fbf 0xada404c0bf0c19 0x108423442b782ae)) (q (w 0x13542a04895887e 0x12bc02c816e9173 0xa444ca48eb8962 0x242e457884d1142) (w 0x11aa0f8c1f110b9 0x2684192485d8846 0x1bc3b1497181e6 0x265614086ea9303)))) (q (q (q (w 0x1b6c05d89bb8ba6 0x244a528c4230b6a 0x29042118a510106 0x20ea528c4230b6a) (w 0x26ec36c4a6d8b46 0xdbc36c80bb06de 0x108c2da8a5107ea 0x185436e49bb90ba)) (q (w 0x49c2c54a518f9e 0x1fb407a4ac5824a 0x2cfe14d85d495d7 0x1dbc36d4b4389e6) (w 0x1ac3444b758db2 0x2e463b7866296f3 0x10fc4dd4b998106 0x1cd406788a2973b))) (q (q (w 0x5fa5d0c3ab07ea 0x4c4037880703ae 0x2ee61718944974f 0x2baa5ddc44508d9) (w 0x2e343424aeb822a 0x25ec3b78a62977b 0xfa42c284b8977f 0x168c4254bc18b4a)) (q (w 0xdcc00983149097 0x2f1614187429787 0x5c19f82d30aa5 0xe5455c8a630026) (w 0x28862208a20978f 0x1b6242ec43b10b9 0x28d25e4c5910b26 0x15842e645678ace))))) (q (q (q (q (w 0xf9418b45cb8b96 0x149c1858a6a946b 0x293e1468a4e9797 0x1d162d184430e89) (w 0x1ed214dc29b054d 0xf1a02cc96100b2 0x2f3e1778bcd884e 0x288a11fc28b047d)) (q (w 0x22144004bd18b12 0x26941ed48858296 0x230431483fd0c96 0x20bc4a4850d03ca) (w 0x16a42c687690e66 0xf5413043fd89ba 0x192c316822f123e 0x191c3228b311472))) (q (q (w 0xff421a83fb14e2 0x13741a6858d0b52 0x247e0dc877e87fb 0x269616a82d707d1) (w 0x13a2036c38b00d9 0x23025e9c62f0cda 0x1cc25eac5ad0b56 0x2c62398c3a30866)) (q (w 0x2dd25ebc2670fba 0x5e25ecc6db0106 0x5e6096893b036e 0x279a5edc5070cf9) (w 0x3ec08849e789d6 0xd161a4834497bb 0x212a3b0c761086d 0x484249484b8886)))) (q (q (q (w 0xbfc18f4bdf824e 0xec419f49c7938e 0x16cc2f9886e97c3 0x48427584968be7) (w 0x5342638be3824e 0xd9c3bf414d824e 0x1b8605b86e097cb 0x2f9e0b183050955)) (q (w 0x19825f4c3a10775 0xc542e74beb85c6 0x160429087de97db 0x1f7e2d185eb0bda) (w 0xeea18ac3730629 0x48440b4bef8d7e 0x124c2808817824e 0xc2c5f089aa97e3))) (q (q (w 0x4400580150972 0x2fc24d5c1270246 0x2f860938121033e 0x1cda08bc117040d) (w 0x125a39bc2dd09b6 0x16343ec4bf189a6 0x2fc0598abe8fb3 0x2b2c11f815b050a)) (q (w 0x4c45d388070f52 0x4c6114806f0b3a 0x213a2cec4431021 0x11aa18ac3e9062a) (w 0x33c1e7480786a2 0x27c40b686a0879f 0x5c4177416d8852 0x10a42a9816d10ba)))))))))) (q (q (q (q (q (w 0x20e412980d107ea 0x484092819f0a6a 0x2e6433d85bf034a 0x180c00880150016) (w 0x163405e8bee82db 0x1a94350c41d0502 0x1c9255fc16d0d7a 0x12f432e887b070a)) (q (w 0xb6c36286ad17c2 0x1af458a8411078e 0x2c0b683f50502 0x169c29a8011002a) (w 0x2afc1d585a5158a 0x2fbe210846a974f 0x2fb619b843b17d9 0x16f42fe84430629))) (q (q (w 0xfd40d5857717da 0xf1a0d5c0110756 0x104420b88c10e3a 0x2c542e382a30542) (w 0x1b042d48a3910fa 0xeac1fa82810b46 0x1af42c68ba70cfa 0x54005816d157e)) (q (w 0x6ac562471d8022 0x2afc1d58ba70e3a 0x55c5ea41ab82da 0xf6c4fc826306ce) (w 0x17242e686bf0ada 0x22b22e6c0dd0b1a 0x57421886b10b42 0x16a413183db0d82)))) (q (q (q (w 0x3ca38ec56d0ad6 0x17340378247020a 0xa04133865d01ba 0x5b435e81ab0d52) (w 0x173600880150016 0x10443b283fd0d81 0x173412883c3162a 0x1b143568497024a)) (q (w 0x171c26981270242 0x16340d586a90502 0x1a6a1e1c16d0d7a 0x1c7402d8115111e) (w 0x17f406e896f0e8e 0x2bc1e185a90d82 0x48409285cd04a2 0x2c0b686bd0246))) (q (q (w 0x6ac3548011002a 0x99c123865c8787 0xf0c5d68253015e 0x484092876f0cc6) (w 0x4400a800b0472 0x169c53686c08787 0x173626a88030f6e 0xabc1f484ad0bd9)) (q (w 0x111400885a30bfa 0x21ea256c3ab07ea 0x11a438ec2db070a 0x1edc26983c5092e) (w 0xfd45f084ad0d82 0x484092825301a2 0x5422286bd024e 0x6ac2e686ad0016))))) (q (q (q (w 0x5b435e83c30cf6 0x2c00a80110a6a 0x1c9438e83c6878b 0x107433183f50756) (w 0xf0c33d83c50822 0x54005816d0d7a 0x2664133865d0022 0x2c1e1867b0356)) (q (w 0x20c20b6c011002a 0xf0e20e81ab8d7e 0x445cc8a4f0d79 0x5b433f800b002a) (w 0xf1600880150016 0x12b62138421067d 0x19ec47781ad0d79 0x440b6867f078a))) (q (q (w 0x173635280150016 0x17f422185a30629 0xc2c2568764862b 0x173c1d583f5062a) (w 0x19ec2e685a30886 0x4400a800b078a 0x5b4527867e895b 0x173600880150016)) (q (w 0x12021e7c3f5079d 0xefc2b784110f1e 0x30c17187c30502 0x11ec1e786a50e7a) (w 0x54008800b0cfe 0x79f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1324114371378741267),(1,9408979023553701060770),(2,216055242866692),(6,119860593524869),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(14,26391030702085),(16,37936372719621),(20,7674764372902818226318),(22,68915560935102388437680265),(24,8154397711225463095432),(25,125355601207437),(34,56631425687559),(40,5839044646),(41,117661570228367),(44,1148550411634647175),(46,62127104729095),(47,47831507533831),(49,26391030841351),(52,30829748429675369062522886),(54,8855468572061812989969),(61,810726557068197904),(65,16980287575),(67,633898146086091762660709613718),(72,116561924366485),(73,515036255277526834930159779856),(80,369309464572100627),(83,8191282214715092287632),(84,572019281995948073),(85,14161494171),(86,959366236768223379),(99,1135006070466060309),(107,224855966539780),(111,5838979091),(112,47832111587335),(128,4280059003001081667611),(132,77380661420849020724797591),(133,4501528025424082935858),(139,2140043014223769698320),(140,633902075796053850299794063534),(141,1130524467044843668),(142,139103724535895),(143,936844941103079560),(152,68726255165481),(156,10773132750418941878276),(157,10773348945741916471300),(158,10773389486384832880644),(166,626467181562593916920700141731),(167,1026915284316102788),(168,1026919682362613892),(169,69825095983126),(175,463926292795170823),(178,10847144907794660253702),(182,12148039793),(183,95668787273862),(184,140752254075087),(187,8080484637438855118900),(188,4280108551390592573478),(192,77380587593332633129156776),(193,69823509795514958868799510),(194,119688342123799251673104425),(195,56629010014249),(198,8597119588787312271502),(205,220455974060076),(209,5838905385),(212,9445818464107209556113),(213,563000536660934676),(214,8389304373),(215,102266259734690),(225,56630687809558),(227,76473450461726243993059496),(229,222653252255750),(236,6912614447),(239,3355828239),(241,139100369002658),(245,860289795288826018),(247,1144046262788145329),(248,140749837820071),(260,38387527064138660698177552),(262,56628070391816),(263,633901773933556344464017268898),(266,1085481871150817420),(268,77380661330740736307159092),(283,95668787273879),(285,3394583752918373408805),(286,32988905898004),(287,4612208465124576829481),(289,4279883343371408932869),(290,9445872508951536042172),(291,5838807060),(299,314471832885980515282333261846),(312,283753167957860360),(313,4280086022948303364146),(316,119859452272786),(318,1108009767241474203),(319,563017031214342189),(324,222105442885678),(330,77380587498728999716487330),(333,139101040255138),(339,12819202210),(340,140200551743650),(344,77380661375799826956173462),(345,1040457421158785193),(347,2140020493476518051844),(351,508967236401504301),(353,67627347927078),(354,8523726907),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(368,8456560727),(372,30528771529027799841030148),(373,4280027476154086752261),(375,1031444175731146949),(378,116561924366468),(379,125358017388676),(380,125358554259588),(387,218255205761028),(391,4685981960860659458085),(393,117661570228358),(394,9408875424267852464262),(395,126458200121478),(400,114903663280136),(405,224306412503116),(407,923326993851793540),(409,7342691439533838475398),(410,932334193106534532),(412,27203708975711765798461486),(413,986377388634980484),(414,69825297104934),(415,119860593524899),(418,6241755206),(421,59928753053766),(436,38387527302855832113430532),(437,69826572378191),(439,1153060609606779061),(440,563012082607079492),(448,855787295642820753),(460,47833453936662),(462,9076838537839242788999),(466,6308945939),(468,14757823148216879308818),(470,990912328840544404),(479,50583239688212),(481,68725181480980),(482,10939670615),(487,633901773527610854311107395685),(489,495452590235639891),(497,46732801130504),(501,999917878962077846),(503,8523368657784919343254),(504,4026966066),(510,38388006967749591673053271),(513,4612109407376003186714),(515,1144052860663341242),(516,986407079945396372),(517,549710667369995814319500083332),(534,2250741493062791380996),(550,1148538315932745878),(556,1139531664621764770),(571,8194407951708271570803958917775410),(574,35062575457030233252995092),(577,69825901289542),(578,522473088689184773),(581,77380587557302186238509221),(598,17114095729),(601,1071984270166769830),(603,1026939476591943827),(613,572019281996005414),(614,6241558561),(615,6912925703),(616,56631426015279),(619,34156176249234388490338350),(623,172882718493962758847562259167171942858756),(627,110016824881920224040419396),(637,8449626711987856973988),(639,8449568153646822473861),(640,1135039063399170220),(641,1135037413527748780),(652,13503584176538181550119),(658,633901773564598933446817456290),(662,1144046262788341934),(663,131957436235919),(664,1144046262788145326),(665,1144045712428351662),(677,9445818464655153545404),(680,5839044670),(681,139102651064516),(683,9445872508950931792053),(690,981897982155816976),(691,68726725247027),(718,1148553159339843734),(719,414377898519330836),(734,1144052860663316666),(736,309519165997522238921022537734),(741,68726725247036),(742,10939768945),(743,1108007568553976006),(748,2662693),(756,9445881521099197178046),(758,1153061708313116862),(759,1135032458745126981),(761,1148557009375502524),(771,213856219611140),(772,1148555905367113890),(773,213858904293420),(774,218254266122244),(775,68727664713781),(776,222652312633348),(777,224851335888900),(778,4280131069391414001684),(780,161082346160172),(783,3252519),(785,3350823),(786,216057927548972),(787,4132476041012858945552),(788,217707194990636),(789,216060075294796),(790,222105241501740),(791,224854020571180),(796,62129789599789),(797,3318085),(799,3318087),(800,15053002578593220976646),(801,27204004159657838140555282),(802,222657145061452),(803,217709342736460),(804,14647120165776485146642),(805,218259904036963),(806,216060880781411),(807,2535578532576713813189424635822126),(809,3285359),(810,3318111),(813,6778568709),(814,756685010740740136),(816,1026900988382969956),(817,954843394345042004),(818,1134987379439861884),(821,33853944789827131569438764),(825,1143994578694602878),(826,1080944183911415920),(829,963850593599782998),(830,1035908187637710950),(831,810728206269186100),(832,549493036313886773),(835,495452589698629695),(840,522473087817113636),(844,1153060607324954812),(846,1153025970560213045),(848,12684599381),(849,287220224957064504802296365062),(851,2854842513474000280329566383196065650500247714),(853,68726255427661),(855,9408974517204690960591),(857,55531041947701),(858,563012082741321813),(859,486444291267928132),(861,55531042119757),(863,68725651431484),(866,563017031214735420),(871,563013732343963701),(875,9445818464106941554893),(880,1787975784867209222),(884,1153061699252314182),(885,4026966036),(886,9261305965378909757502),(887,1035926876180766772),(888,44535388880904),(889,8855473082259450224692),(890,1144039658134085701),(891,7859141737249454235781),(895,8523669591),(901,6375989316),(906,62128782958640),(914,120960709206224),(915,218257219272708),(916,4462657538736383233296299505885326),(920,69825901322327),(921,69827377741886),(922,139102651064453),(923,4612208498112744562765),(924,69825297276990),(925,63777379156021),(926,5704745013),(927,9408812373322977894598),(928,56631157776406),(929,2576113625202888476894500503994372),(930,140204712845502),(931,5838733332),(932,1153061708313116883),(933,8254898198),(934,122609238179892),(935,51682885394454),(936,16913301621),(937,4161183766),(938,140204713017557),(939,11207688245),(940,69827377725500),(941,8744567407048492089396),(942,60480052568134),(943,98966181159044),(944,427891448395448396),(945,10133602312),(946,17114562776),(947,572025878461669447),(948,69827377872990),(949,5704687652),(950,572017632124526614),(951,712789),(952,69827377872958),(953,572025877991931983),(954,102266461036706),(955,3557064724),(956,3556843525),(957,10773132750418941878293),(958,1031427680909017257),(959,3320765255823988736044),(960,959370087072440467),(961,17113989262),(962,633901773121796015282944852148),(963,77380587498732848208527522),(964,9445872477612232949908),(965,9445872508950931939516),(966,522474188402360356),(968,139102919516314),(969,68726255394893),(970,140204712829116),(971,572019281996005438),(972,572019281996062790),(973,20771459338868439557629750568408170518),(974,33854018585810625662386222),(975,9445881522749001547998),(976,3136320334185749331972),(977,31131979875570177766735876),(978,76171182117838041390874820),(979,68726255132717),(980,63775701377060),(981,4612208498113348337700),(982,34156250045217882449068076),(983,4161183782),(984,55528894308372),(985,51683154124870),(986,1148550411634647206),(987,69827377856604),(988,9335160511064878760114),(989,140750240481341),(990,1139532215988297860),(991,27179261958),(992,963849490866184201),(993,55531042127892),(994,132503299236002),(995,140750106255527),(996,633901471333153050184327233708),(997,9445881521099398504667),(998,4698177577),(999,1026919676791791668),(1000,4612235521359776161861),(1001,74357830281905344760897734),(1002,56826302495730926795726897),(1003,60480052248614),(1004,563009333223923732),(1005,563009333827764284),(1006,103915996954786),(1007,5192928280801130306443336580513926),(1008,6789217039383924539477),(1009,55531042111558),(1010,4280027468455894876180),(1011,92370050818182),(1012,828761849185280148),(1013,46732801359908),(1014,11275468809),(1015,13221855373),(1016,68725584339004),(1017,2147549191),(1018,32988906012692),(1019,12819161110),(1020,9076798001593164415059),(1021,3557081110),(1022,22541464928263),(1023,5838544903),(1024,8560320698775009263749),(1025,563017031214735452),(1026,29139205685253),(1027,1153043564894757069),(1028,1787958190533656582),(1029,122058542530583),(1030,68725181423666),(1031,122055791108238),(1032,1108007568553975958),(1033,522473088689348653),(1034,88255274414892394825711620),(1035,127558718431395),(1036,1044961022799282285),(1037,972895731307806868),(1038,62125158727697),(1039,9445818464106941358256),(1040,3221561382),(1041,495452589698629654),(1042,9445588750835708608657),(1043,9445881487010712273041),(1044,9445872479811457687714),(1045,62127104729096),(1046,454892702778163205),(1047,572024230469492830),(1048,68725181661204),(1049,631419243840446821342454792354),(1050,9076770979996205965510),(1051,1108005919353659590),(1052,103915996954748),(1053,17114808566),(1054,1031448570488528965),(1055,60480052568102),(1056,563017031415930940),(1057,3320796782122099712006),(1058,563017031416119381),(1059,38387490413869084560539692),(1060,39037293477908),(1061,140204713033943),(1062,1153054008375967906),(1063,140751985631440),(1064,1153054010255270095),(1065,9408970012502665863330),(1066,9076870067985173766183),(1067,563012082606833700),(1068,7583858705),(1069,62126970707985),(1070,1153060607526371543),(1071,1153022671824634001),(1072,1153024871049216145),(1073,8781505959783715618961),(1074,311994743623349231121865490508),(1075,121504558719036),(1076,9076798001593970114583),(1077,222104771739692),(1078,16913170549),(1079,9445872513900143747260),(1080,8855473099851636269140),(1081,140751985574095),(1082,56630687973398),(1083,9076843046387410083975),(1084,74357129229057799957905449),(1085,5369266217),(1086,572025879736934494),(1087,56628405936150),(1088,9482563306524796657800),(1089,1022420481855627428),(1090,70126147105802138955186309),(1091,1153060606586691772),(1092,130303671771268),(1093,1085495069048594558),(1094,8892371100950437871782),(1096,62129655119889),(1097,999903582626168977),(1098,120411020501200),(1099,9445881521099733713007),(1100,572019282331623472),(1101,56631627399206),(1102,1148550411634221218),(1103,8855391997672062066729),(1104,1153022671489171618),(1105,1139529467276443796),(1106,9408970012501860516002),(1107,139100905914530),(1108,9076870068535266418886),(1109,633902378211998707192077582498),(1110,9445881518899099295766),(1111,1153054008107507885),(1112,1130533264211607716),(1113,77380661402821424854696098),(1114,1153061706769301666),(1115,5838807045),(1116,563012083211083824),(1117,14026326024),(1118,4612235521361185718349),(1119,6912606249),(1120,37783101318059662709833774),(1121,6778749013),(1122,46731995906065),(1123,121510263562405),(1124,9445588753035067408529),(1125,102266460979345),(1126,26642407428),(1127,103366442483775),(1128,2751725588),(1129,572019281996062761),(1130,572007736318550042),(1131,2751725573),(1132,60480052568105),(1133,37782252628212985899630636),(1134,63777849122898),(1135,6936791013411459964949),(1136,522468140417458196),(1137,1085497268072390852),(1138,507923),(1139,671100121857540164),(1140,9408979020803647135934),(1141,74357719601440902301991080),(1142,1153060608063275196),(1143,17114833111),(1144,1139536611148849264),(1145,22542538678277),(1146,56631426072617),(1147,56631627399209),(1148,140754603065566),(1149,3221561380),(1150,64383048409765315906641941),(1151,5839044627),(1152,4169419068205819101221),(1153,8523227183),(1154,55531042111529),(1155,33854018585804027250196524),(1156,1144034165945630846),(1157,1153054008107507874),(1158,140203907317936),(1159,6912925715),(1160,59380406452260),(1161,1153043565163233492),(1162,572025879736918076),(1163,76170739305852197136924732),(1164,567488191758975020),(1165,990910679573217301),(1166,140750106263615),(1167,27203708975711765798436901),(1168,68727262117947),(1169,508963389318750249),(1170,69827176046639),(1171,633898146602546530435076145214),(1172,37480832969667857997201445),(1173,9445876983410548113534),(1174,9408979023553701462238),(1175,3288719382),(1176,4094124070),(1177,70427898945374174525563028),(1178,60480052543575),(1179,9408974517205159870566),(1180,46731995906053),(1181,522476937315917860),(1182,140753663361231),(1183,56631426277455),(1184,6644285462),(1185,77380661380308928101482672),(1186,522476937315917892),(1187,6912548900),(1188,8523595835),(1189,283749318928818184),(1190,38385534833790349327089670),(1191,9445872497403442266260),(1192,69825297096763),(1193,4280099542545291911236),(1194,9445881516150925017278),(1195,990910129817288852),(1196,5369282601),(1197,60480052568151),(1198,108312969494662),(1199,2751725575),(1200,1148550411634647238),(1201,1026940575633997924),(1202,55528558764037),(1203,76170185763930494244798588),(1204,91812442480648),(1205,999917878962077719),(1206,3763586205431351590988),(1207,5838635016),(1208,74357129229057795259891720),(1209,1144011620587798544),(1210,1783487578738401321),(1211,9335079440773625299148),(1212,13429788191944442880044),(1213,981902380337037398),(1214,522468140417458244),(1215,9408947495606255190178),(1216,10133774356),(1217,1153054008510218385),(1218,999917878961037335),(1219,8412688192243149996164),(1220,1783494178157273166),(1221,1153060608666992827),(1222,68916815471344631917691028),(1223,77380661402831873436385442),(1224,1004420928631717972),(1225,906210194089666827543604756526),(1226,12684009492),(1227,17114808551),(1229,1130504673687797908),(1230,14462706768234515324934),(1231,9076798001593969721415),(1232,9076798001593969074199),(1233,70126220933327874010955926),(1234,609133602681357510002217107588),(1235,140204712976591),(1236,7859209291242790887558),(1237,76473634960693279736823971),(1238,74357498236005667501834374),(1239,633902378359595187678180262094),(1240,8191327264457340993574),(1241,69823657410009289765077124),(1242,1144046262788169902),(1243,8389304402),(1244,8389353557),(1245,1153060607727722580),(1246,68726255534157),(1247,14646949005897947717636),(1248,9076798002144061571143),(1249,56628204453895),(1250,31131979902594524645572612),(1251,56631426146372),(1252,9076870068535266394247),(1253,140754601959511),(1254,936845489248256133),(1255,1148538315999994054),(1256,722992045518114597826852093956),(1257,534854480019739119655786397847),(1258,56630687858729),(1259,563012082606972988),(1260,55531042029576),(1261,563013732344225877),(1262,62129319985231),(1263,60480052568111),(1264,77380587593335930254393517),(1265,68915560935102388437680260),(1266,8892375604550803300525),(1267,1139543212379906212),(1268,7859128219301800099880),(1269,572019281391935567),(1270,3468393257657849970692),(1271,71939646596776409890603142),(1272,1153060608667197628),(1273,8389435477),(1274,522469789684899860),(1275,54432000286740),(1276,5839142982),(1277,131404458352765),(1278,9224480049372071608498),(1279,990910679573217413),(1280,7268863942938726662278),(1281,544758000333941088814342766726),(1282,9076870067984973611171),(1283,1153061707239112815),(1284,103911633887282),(1285,1153054010657964177),(1286,1139543211775852689),(1287,113812205592726),(1288,9445881521099398504670),(1289,56631157776425),(1290,1153061708312993982),(1291,1153061708514320574),(1292,1139543209023971490),(1293,609136625549358437523493552262),(1294,140754603065534),(1295,68727261798450),(1296,1153040266292748433),(1297,972894631594926228),(1298,9076798002144061571207),(1299,8191327264457945694343),(1300,572018181410177046),(1301,9335137996365948010660),(1302,1139543212782297220),(1303,5838733320),(1304,68723503702036),(1305,1044962115666501694),(1306,1035947224662728838),(1307,1130525566757953671),(1308,572025879736934462),(1309,17114562768),(1310,77380587593330981109899426),(1311,1040457421158686884),(1312,139104999932085),(1313,1148538865957093530),(1314,1153061706366836926),(1315,77380587593326032837787810),(1316,140754602885328),(1317,62129789337617),(1318,1135039063399170237),(1319,1024053),(1320,68915413068377334504390676),(1321,128108541542441),(1322,609136020754362200886062203014),(1323,9076798003793396162710),(1324,1139543212245614780),(1325,13503584177088541343783),(1326,1139543209560907938),(1327,1112492474403037348),(1328,51682885287958),(1329,981901280825409620),(1330,125906632220841),(1331,1342316552),(1332,200662080077828),(1333,9408911461862038323398),(1334,17114808535),(1335,9408924972108949561510),(1336,4685878361574743728172),(1337,201764276387884),(1338,140202162454690),(1339,119859586490514),(1340,51682885484566),(1341,6308945982),(1342,77380587633858430155210914),(1343,8191336258459235664014),(1344,2353026939601072323791944402976812),(1345,567505785891438668),(1346,62129185644621),(1347,46733271195701),(1348,563012082607030308),(1349,999918974111203470),(1350,5838782483),(1351,9335097462319832539309),(1352,1153061699789250623),(1353,8560320698774942154901),(1354,9261373532570748764310),(1355,631423777755100336306609701014),(1356,563017029335531597),(1357,29140078370836),(1358,6308945958),(1359,1548341),(1360,8043735294171023548500),(1361,16980025513),(1362,1148536116573946006),(1363,62127776063527),(1364,68726255476821),(1365,999917878961823879),(1366,999917878961578119),(1367,127008090284179),(1368,69826371084375),(1369,69826370846742),(1370,38386900045993434027507756),(1371,140199880630434),(1372,119860794368133),(1373,1080990362929848399),(1374,30829305680793252013326340),(1376,56631425810439),(1377,3320765255821304053764),(1379,60480052051990),(1380,60480052076566),(1381,454892702778335252),(1382,9445813959957289730238),(1383,734156016010969188),(1384,572024230469533775),(1385,3320796782121629925382),(1386,572025879938302012),(1387,5838979125),(1388,63778050498645),(1389,609138438938087850119192182918),(1390,180241),(1391,4612235519711112831009),(1392,9076870067985174806567),(1393,126457663250575),(1394,8486502186286723874966),(1395,105009669398550),(1396,9445872508950931685538),(1397,92368640573457),(1398,5839142919),(1399,5369282577),(1400,999917329072046230),(1401,2147647507),(1402,563013731203326020),(1403,1153061704487477410),(1404,46730720731144),(1405,66498779337643690845945988),(1406,33538326241321),(1407,1148544910921998460),(1408,104466222612529),(1409,2751643668),(1410,549502932790951955),(1411,981897982156111924),(1412,60480052314153),(1413,3505286740857332424748),(1414,11073806377),(1415,563013732344258651),(1416,1135026966891733116),(1417,139100570329250),(1418,68727664771132),(1419,1148522921024987298),(1420,6936804533563708219540),(1421,101167217795220),(1422,981897982156013608),(1423,9445881484811152228514),(1424,792729751416569992),(1425,10847144917140509089798),(1426,74357719601440902302277839),(1427,140754603090127),(1428,9445872497403912192162),(1429,508967235126427693),(1430,224855832305670),(1431,287229293081465383515391672326),(1432,572024230469156911),(1433,5369266193),(1434,1153054010657964239),(1435,1139543211775852751),(1436,572024230469533743),(1437,162184005533772),(1438,9445818437715709345954),(1439,1153060608667254957),(1440,74357830281905344559308966),(1441,1153060609002799277),(1442,1153051811634708685),(1443,1139548160853319900),(1444,1153043565163176081),(1445,459414994304696340),(1446,116562259910788),(1447,62129319985199),(1448,42207978933214922353554034464015065255),(1449,563005484933226578),(1450,62129655373872),(1451,623994323909329235074583462020),(1452,7674777891948037767313),(1453,98965710602249),(1454,1139532215585505332),(1455,77380587633863377756291234),(1456,1476558855),(1457,1044962114592628775),(1458,572019281996062807),(1459,631424986976148929156377723030),(1460,37782363340203724858834988),(1461,4648863266889791799318),(1462,1153054010523713741),(1463,12684271669),(1464,77380144830940816776495277),(1465,4649142491166938669102),(1466,117661972725812),(1467,1153024871049298082),(1468,116557896908809),(1469,1153024870512427170),(1470,1139543212782248098),(1471,4058770141607484596265),(1472,522464291522715668),(1473,5192893615759984097132625320607870),(1474,77380587588826833874542796),(1475,9335183018066892357672),(1476,74357461319989076585472166),(1477,77380587498733948458254481),(1478,113812205387921),(1479,1139532215988371540),(1480,954843394345042007),(1481,14610330268667235426382),(1482,522450546083667988),(1483,1148557008704282786),(1484,1139490979067232343),(1485,574473998380395573308752715798),(1486,140754468692052),(1487,252554881284243369806314651652),(1488,1139528917520384146),(1489,6912925737),(1490,4685981960860659916841),(1492,140750105337905),(1493,572019281996005417),(1495,752170964209033238),(1496,572019281995571222),(1497,1842020079101992969),(1498,906210496653181138927253831743),(1499,56080931921960),(1500,522476937315917909),(1501,140752254066896),(1502,7637807829411068018704),(1503,981902380739707084),(1504,71939609662750368669941926),(1505,1035947775090065607),(1506,21103522825090609554189205278069669892),(1507,76472601839430265340043348),(1508,14228553845),(1509,9408884439714182652111),(1510,972894631594926276),(1511,69219046926248289211367629),(1512,972894631259168916),(1513,37480722248663321169739820),(1515,815247201408401556),(1516,139102583685172),(1517,69518621680665627093508207),(1518,8191336257911895769230),(1519,129757943210147),(1521,1139543212245418147),(1522,28715308972093318854197292),(1523,7382818823),(1524,522468140014272531),(1525,8412372896833289756741),(1527,1153043565096141013),(1528,1031448572636463213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2755137,get4 s2755137 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2755137 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c762ea87bd092d 0x29c43c7c0d90ea5 0x9c1af82830e86 0xcfc1cf83a105ba) (w 0x104421183bb077e 0x1dac0dc80c30452 0xa0e2c986c10e7a 0x15dc29f89ab17b5)) (q (w 0x11b42e98385136a 0x1c7426984f70506 0x484352873d0502 0x1ab422281a5024e) (w 0x19ec25686c1079e 0x2c33f8593078a 0x14d40b68011002a 0x173435e86031742))) (q (q (w 0x2c1e2867b02da 0x19f2093c011002a 0x141428381550972 0xfcc0698ab304ca) (w 0x49c16b82d505b2 0x28e42d2867c82db 0x106439b428382da 0xf3e0358206878b)) (q (w 0xd9c3198959064a 0xd340db8b0b0c4a 0xa8c150853f0a86 0x1d82256c3fb0a0e) (w 0x12b42e6c389070e 0x2f5c32e44ad87f6 0x30c18c867f1612 0x1d844fa897d015e)))) (q (q (q (w 0xe2c1c3801900fa 0x164409383d10712 0x2d406086108e3b 0x27dc4ee8436816b) (w 0x18b432a80b513ea 0x1c7429f8543036e 0x44c5f38591095a 0xf441f383f50cc6)) (q (w 0x141c15182a1053e 0x1c7621885a50cfa 0x27dc078831b0949 0x258a18dc0bd077e) (w 0x13543af82810efa 0x19942c687590b8a 0xc6c33185530796 0xb4c5d884ad0cba))) (q (q (w 0xcec19a83d105ae 0x19f4283857d065e 0xfac06985db0b4a 0x10c409382d50e3a) (w 0x1cf408380ee8e3b 0x198c33f831b0186 0x199416985531546 0x21f412e865d0efb)) (q (w 0x141c38e84cb1756 0x132e09385a50cfa 0xc6c256887d0ef9 0x198c0698bb10cba) (w 0x141c22285cf07e6 0x49c1e882d705aa 0x7bc25c431b8996 0x98c1408155059a))))) (q (q (q (q (w 0x2a8c33f82290e7a 0x12d20f7c2d90c06 0x247c24344ad96a2 0x2aa417186ab15a2) (w 0x12f433084d513ae 0x7bc33284ad0b52 0xcd416a82d90a6a 0x7be2c885d7024e)) (q (w 0x12b603780bd01e1 0x198c06981ef0cba 0xb5422285cf07e6 0x132c14f812705ae) (w 0xf2a0f7c2a30542 0x2f433144cb87ea 0x12bc0fa85308e3b 0x16a4401477d896a))) (q (q (w 0x7bc18d867c8f7b 0x198c1fa83c683df 0x19943ac8411083a 0xb5c16982810532) (w 0x10c4141431b824e 0xa0e0f786650e66 0x169c2f1843102d9 0x1d82447c1ef0aee)) (q (w 0xe7c39c82dd15a2 0x2f41dd83bf0ad6 0x29042e8841109a6 0x154c3318591111e) (w 0x49c1e882d30c06 0xa0e141831b03de 0x15b413080d315e1 0x1e5c21882d50bc2)))) (q (q (q (w 0x169433e81270a0e 0x30c597431b83de 0xd9c18d866311ca 0x16bc3d784a502c6) (w 0x19fc2b085690ad6 0x141c14187970bc2 0xc6e0f785a50cfa 0x19f428287570971)) (q (w 0xa0c3cb85e50cfe 0xc6c16a82d90862 0xc6c0b6812703de 0x115c339416d83de) (w 0x2dbc33f41ef82da 0x17f40c58ab7059a 0x643ee88c88317 0x9a4263806d0a52))) (q (q (w 0x198c29a818b0cba 0x17b441d85bb07ea 0xfa42fe88b5055e 0x49c16b82d503de) (w 0x62e0b686730b46 0x14d40c588ef0f49 0x49c19782d305b2 0x19720c5c16d0ce6)) (q (w 0x30c43d867f15ee 0x15bc23687c3070a 0x17f435b84810822 0x23bc332428385c6) (w 0xfd4331828309aa 0xb5c16a81ef07d2 0x5b433985a3024e 0x5b60c586610b1e)))))) (q (q (q (q (q (w 0x2c520c5c2af0701 0xa3405d87f50ada 0x8e457d841103df 0x1dbc33182d705a6) (w 0x5b44bd8b990cca 0x49c19d832f066a 0x5b437f897a8507 0x49c19d832f066a)) (q (w 0xa3c59c877e8637 0x1b1420f8417050e 0x198440184d50ac3 0xdac18d867d0566) (w 0x2e6433282d30b52 0xcbc19a816d12f6 0x1d1a18dc1270676 0x10441e680af020e))) (q (q (w 0x198c16b88030d8a 0x25ec5cc86650ede 0xcec197833502da 0x49c16982b30cc2) (w 0xbf459d81648e8f 0x2bb44fc826303ba 0x16ac4de80dd0e96 0x1d1c2b685690ad6)) (q (w 0xb4c33e82b30cc2 0x5b44bd8b990cca 0x49c19d832f066a 0x19fc18d82e10cba) (w 0x5b44bd865d0506 0x49c19d832f066a 0xace56e80188507 0x22b4170c1031629)))) (q (q (q (w 0xf34208845b08c2 0x19f405785a10796 0x3745d1824701e6 0x1dbc3318b990cca) (w 0x25ec16b82d300de 0xcec197833502da 0x3ca18dc283024e 0x19cc06e824711fa)) (q (w 0xb4c141806f0636 0x19943b7866305ae 0xcd40b6897b1732 0x5b6093833b065e) (w 0xa0e1d18b0f07b1 0x289218dc4411449 0x1a9c535432f8876 0x12fc2bf85b90b76))) (q (q (w 0xcee2fc8a110a36 0x1da21ecc56b07b9 0x171a353c7150a1a 0x18be31788c1051e) (w 0x1d1e302839708e1 0x16a43db8ad10ac1 0x2cc002456189aa 0xe441ca89088eaf)) (q (w 0x166c34883b8911f 0x105c20f877e8d23 0x1f4a464c287051e 0x24cc1e547d38616) (w 0x247e0598abc91fb 0x24ce07180e50ce5 0x1cbc39687ab0e35 0xbbc5e689088f57))))) (q (q (q (q (w 0x26661d584410876 0x1b040bf82a71601 0x92c36a806f0252 0x26ae0a281490492) (w 0x4a44d587770dcd 0x109c5e149ab815e 0x26d6235846f0842 0x29ae0a2806f0da9)) (q (w 0xeac1e5803b1265 0xfaa55fc7051356 0x1b9a1bdc37b06fe 0xbec527832314d6) (w 0x266445183eb0e5e 0xeac1e582db157e 0x20221bfc9ab0e0a 0x1bc4b848098166))) (q (q (w 0x1c141fa837e9333 0x1694185883486ff 0xde01b83ca906b 0xeac1fa89330076) (w 0x29ae3c687229357 0xde1fa83ab006d 0x24243398441144d 0xf2c21384210196)) (q (w 0xeac01b8151078e 0x26cc535403787ea 0x163c09484450d82 0xec16d83f50e36) (w 0xdfc4d5803702a3 0x10841e440378e0a 0xdfc0a849ab8756 0x54601d89330e0a)))) (q (q (q (w 0x1cb42a98a890e5d 0xeac09483c70822 0x29ae146823c944f 0xa9c1634a89815e) (w 0x92412582210d82 0x4a454486e7027e 0x1c1401b8151144e 0xeac1e5837f0e36)) (q (w 0x2db2124c70502a2 0x2864373424b884e 0x2bc09487770d82 0x92439783cb006e) (w 0x1c6c0a88a270756 0x1fca01bc70506fe 0xfd401b415180c2 0x2ec53540378e0a))) (q (q (w 0x4541c086968493 0xb1a1bfc26701de 0xdfc0578b190416 0x99c01b871101ba) (w 0xdfe09f86c1054e 0xb3a3f9c6c1054d 0x1cbc2c687ab0c0a 0x82c3f9828104ce)) (q (w 0x4fc1bf86c10fba 0x1c443828083028a 0x2dca1bfc129006e 0x2b5c13187a903ba) (w 0x4a41bf86e70452 0x1c14041872f0b1a 0xdfe01b871101ba 0x2fc3f9c285056d))))))) (q (q (q (q (q (q (w 0x1ddc3d4823f0166 0x1b9c114858d04c6 0x374041872f0252 0x10841d6423f8daa) (w 0x40c08285ca875b 0x289e1cb80989433 0x1f9c02483970129 0x2b7434b8a270066)) (q (w 0x18142af47e78066 0xb6c247887b070a 0xe5c5c1448f8976 0x12ec34b8605075a) (w 0x123c56e88e309da 0x1c8c0fe80af0fce 0x4a45d188fb048e 0x123e38886d501ba))) (q (q (w 0xeb44478b591211 0x7dc0fc8bdc8fcf 0xbec25c8531034e 0xebc1ed83dd0862) (w 0x109c1e6857b0736 0x3741d687e7065a 0x28620d3c4790292 0x69c16d887b0a7a)) (q (w 0x2e8c391881d0d2e 0x7f4041872f01e6 0x123c39688fb01ba 0x5ec0aa8247015e) (w 0x4a436a823f00de 0x1c1401b871106fe 0x69c08187aa834f 0x4a4037824701e6)))) (q (q (q (w 0x1b5406e872f0b1a 0x1c44041837f091e 0x172a01bc705006e 0x1fba0d3c28f09ba) (w 0x2dac130423f8392 0xeb621d8a5686ff 0x642227c44f05dd 0x103a247c2670442)) (q (w 0xeb421d80a50aee 0x29322bdc3ab1356 0x111420547ab8532 0x1f9e2fc89428817) (w 0x27fc3af857b019d 0xec421083f50792 0xc0c06d83de8af7 0xdd41a88b0681b7))) (q (q (w 0x10845834375880a 0xe541c88b06880b 0x223e0fb81ae8ebf 0x26cc07280e31349) (w 0xe3c1c98b069213 0x11ac238843b1287 0x26ce1cb884e9357 0x157c2ae81cf111d)) (q (w 0x219c23641cf84ee 0x223e1be8ae290cf 0x26ac428824b0809 0x6cc49d440587ea) (w 0x26ae2c784d91132 0x2362513c22f056d 0x27b244bc2af112e 0x38c19a49ed8b56))))) (q (q (q (q (w 0x162c20685bc866b 0x115c36d440d84fa 0xb3a2c5c6e70ede 0x5cc3738269055e) (w 0x8742c5897e8b7b 0x1b9c2d1869f0b7a 0x28f22c5c76f0db6 0x2c1a2dec213114e)) (q (w 0x16943e94a3d979e 0xbbc27688e28fa7 0x19c030860c94af 0x34c08a80ee94d7) (w 0xfac36c80bd0d0a 0xdd422f84290722 0x2a265ae8bd906e6 0x1664b080590625))) (q (q (w 0x98c130861d1645 0x1842b983a1000a 0x2f407883bb12b2 0xbec06984210db2) (w 0x20d41f483ed160e 0x242400d849b0822 0x7c200dc69f0b4a 0x1b7425e823704d2)) (q (w 0x2d4c5e084af07d6 0x2c1c36c837706e6 0xe6c2c283b10756 0x1694231845f0036) (w 0xd441ba8411070a 0x6e54486e50b1a 0x1a140f8c0dd15b9 0x1dbc36c84210ebe)))) (q (q (q (w 0x2b4a00dc01b0db6 0xc941d0830505fe 0x2f403583bb077e 0x101434283f90db2) (w 0xe1423183971286 0x2a24372858d0822 0x27da11bc01b0dbe 0x101617d84a5017a)) (q (w 0x1d6451c82811239 0x7f420289cf0dce 0x24840d387ad0a86 0xfe421086d90e6e) (w 0x1b8c2c68411070a 0x1b9400d86df046e 0x1cfa202c4631512 0x2ea42a147378e92))) (q (q (w 0x1d643798a390502 0x2f0c1bb87370dce 0xe142318405160e 0x1b8c1a883750822) (w 0x1b9400d86df046e 0x291211bc45f1512 0x118c2108b07055e 0x1b6c3b786d906a2)) (q (w 0x10844a14351846e 0x150c1008ab486eb 0x2484342882f09b6 0xdd43af86e30de6) (w 0x1d643db81bd0842 0x1b641a886e70b52 0x1b7c11b86db0ede 0x2a24372858d0036)))))) (q (q (q (q (q (w 0xdc200dc411070a 0x1144e1420188ea 0xd46071867e846f 0xa21bac6010b79) (w 0x229c014c21100fa 0x9d61178274880b 0x148422985a31259 0x16f625d87d288bf)) (q (w 0xc2233fcbb50bc5 0x1cde18f83270082 0x11aa0e6c1cd00f1 0xee239fc46f0036) (w 0x190a3e9c0c10f42 0x14ca321c3ff013a 0x24762ac855f0bf6 0xfba496c5a312fd))) (q (q (w 0x18140d443ef8622 0x17f439f41a9844a 0x13042ac49c38886 0x2a262138b06939f) (w 0x121a1a8c0e506a1 0xd445de44878372 0x132c16d82f310b2 0x200c51c86dd053e)) (q (w 0x16a442786050dc6 0x228c37288350dbe 0x6c2108b070756 0x288c1d583c90822) (w 0x3c2054abf8756 0xcb434f8039019e 0xeac2138abf078e 0x92e302824a8073)))) (q (q (q (w 0x158437183930e49 0x2e8437286dd084e 0xcc41d5832d147a 0xe655f80390146) (w 0x28e1e38333081d 0xcce21d8441160d 0x1d7c03f80310e49 0x3c408a805b0d0a)) (q (w 0x2a2a205c0af01de 0x34c1f5837d101e 0xccc55f8b070816 0x181423340398072) (w 0xe62bd80388667 0xc7c17d80e507d5 0xe61fa80388817 0x270a2bdc58d15a9))) (q (q (w 0xe44e1c6e707ea 0x26be2dc89ae947b 0x1e7a4aac5fb12a9 0x16cc2f58a7d03ee) (w 0x2a262108a8894fb 0xd601a835905e9 0x2a2e36e84d514a1 0x185617184d50c29)) (q (w 0x7aa3abc0bf0ead 0x20120e0c2770382 0x11e426441eb8ef2 0x5f40aa84b30972) (w 0x21ec191853b05f6 0x3c213bc06f02e6 0x2ec36d453b8fda 0x15ec14188da8ef3))))) (q (q (q (q (w 0x1dbc33d48058b1a 0x49c4f386b891b7 0x1dbc3824abf8242 0x15242334ac58e22) (w 0x200416945478a8e 0x5b433a4549892a 0x15262a4814b0ceb 0x1eda35cc1270d71)) (q (w 0xec43dc4ad5883a 0x211642286d28f73 0x94a571c76f0e19 0x20ca14ec149053a) (w 0x52427d48338b76 0xf0e05e83c289f7 0x1b1c57bc76f0d91 0x1b6c406870e95f7))) (q (q (w 0xb8c35b480d8df2 0xe7c20984028d6f 0x10842138b1c8807 0x2cbe2ff89129633) (w 0x84c2188ae70599 0x17fc1e88a47165e 0x1dbc352829901ba 0xfdc4394b2f8106)) (q (w 0x17fc5978b8f071e 0x20c3b7811d07a2 0xa64301882890e7 0x2cbe05d8a669053) (w 0x183227ec4fd167d 0x279a02fc8d700be 0x231e27588e3118e 0x52c127823502d9)))) (q (q (q (w 0x15cc57649e784aa 0x226c52d875c95db 0x16762d1859c9137 0x296e1308b2304c5) (w 0x181c05a83a10f85 0x18403386170c36 0x1f4e3e983be8c37 0xd143db83470695)) (q (w 0x1ccc0f28768868f 0x2b3e0938ace8697 0x1ae2093c12711e1 0x2f8c35c488b9116) (w 0x2c8e2fd8b2691e3 0x28d2593c429171d 0x334442405780ae 0x1b3e2cc86ce910b))) (q (q (w 0x132a197c3b1065d 0x165c4ed44cb8756 0x49e093820e93b7 0x2ee2107c60115d1) (w 0xe445e34a358b36 0x24262d2890895d3 0x20ca0e0c1c1039d 0x1ae415841cf8afe)) (q (w 0x149630085248563 0x242a0c0c6010301 0xb8c34848338c0a 0x53655f814c8d23) (w 0x60a18ac315062d 0x5cc0364183866e 0xc5e20888dc80db 0x156425881e911d5)))))))) (q (q (q (q (q (q (q (w 0x17e42dc87ca8ab3 0xa04269857a8f97 0x242e44e87e691d7 0x16842f687f70961) (w 0x2afe00686748fef 0x1ea24b6c96d0ae9 0x1634145857b0376 0x16a42c6862e9677)) (q (w 0xa3c2bd462f8656 0x16ac1fd85c8967f 0x2d4e3b786fa96a3 0x3d407980d91659) (w 0x184c5968af296b3 0x2d665ac806700c2 0x3e004800f00ed 0x9822ccc599143d))) (q (q (w 0x21ba50fc26f04da 0x2dae30084eb1162 0x2db62d184431449 0x3c25b9c5ff13e1) (w 0x213a5c1c0650182 0x1bf2403c445100e 0x14fa5c7c76f0106 0x27d43b04b9997a6)) (q (w 0xe0c0fb852c9743 0x2e9e072830d0226 0x2eb61c8844108d1 0x29525c7cb8f0e11) (w 0x16042bb832d146e 0x1d9e1b38766946f 0x295608181050eb1 0x2ed61b283630ed1)))) (q (q (q (w 0x1b1a1c0c2670701 0x12aa5dcc6d30106 0x2fba5dec1dd03ca 0x30c3e14bc1887e) (w 0x18262948608978f 0x8bc04e827311c9 0x274430b860b0c0e 0x1e344a280230376)) (q (w 0x1dd40c8409d88ea 0x9ce133814514ca 0x26b4196800716ad 0x17aa4d6c4790efa) (w 0x252228c5b908a2 0x232c59049d186b6 0xe7c1d08ad29643 0x224a5abc3bf0776))) (q (q (w 0x2bca449c8390572 0x163c4a24af38f7e 0x1f0c1a687a0928b 0x210a5e6c2e3077e) (w 0x210e23a8305137a 0x3d2320cb2d0c81 0x140a5d9c0ef1766 0x15ea1aec1d106ba)) (q (w 0x19aa271c4e31026 0x140e32286771136 0x18ac53586f10649 0x145e28b866f0ce2) (w 0x16ac26d87ad1269 0x19c62e485cb0ad2 0x163c23d80bd14a1 0x2f40ad8bcc8de3))))) (q (q (q (q (w 0x1bc429e89651042 0x225a378c905070e 0x1b9c2d985a30bee 0x2f6437886d90072) (w 0x1a7c5cb48978dca 0x225c36f80390dce 0x1b945ec86f10db2 0xc744b484b2912f)) (q (w 0x2f43ec489b85f6 0x28ba4b4c4d5083a 0x16743734a2f80de 0x34c51786db0072) (w 0x1bc436c806f01e6 0x27b64f68802945f 0x2b7c2b580dd07b5 0x15143c9836513da))) (q (q (w 0x225c26a89651172 0x1b645178a3d0db6 0x9a441343658de2 0x1b142d3883a93db) (w 0x16842fe89ed0502 0x158437349ed8d3e 0x27b6102868513da 0x225c36f817306ca)) (q (w 0x1b7c0b989ec86cb 0x226c40249ed912e 0x132409681e10a32 0x5cc23d88fb1042) (w 0x1e4c45c85050a6a 0x191433b84d50a8a 0x27b42a287150f26 0x28f436d8365161e)))) (q (q (q (w 0x13542ca86f10db2 0x22e21b2c8970dbe 0x2b0a378c4d516fe 0x57c180890f0506) (w 0x28f436d42838b2a 0x1ad416f86d90506 0x135449d8133128a 0x225c37885090b2a)) (q (w 0x1044170428386ca 0x3c4079846d05c3 0xd962f385a701ba 0x3c42caca5501e5) (w 0xb7c3c983268d6b 0x1bc605a862c85bf 0x19b419584e513b5 0x19b62b086dc89cb))) (q (q (w 0x2b444c481b9137d 0x1ef436288570182 0xb8c2d4861509aa 0x1e4e4ed87608d8b) (w 0x273a402c39708d1 0x173c36d489789de 0x2cf2377c2fb0dde 0x28f436c489b8c02)) (q (w 0x98c4d084a89277 0x26262b9839b0ade 0x9d62d882a104e9 0x2c8c02c4185830a) (w 0x26863b3879c80b3 0x29c43ce815d02f1 0x1f0c17d87f8937f 0x74444447e38fc6)))))) (q (q (q (q (q (w 0x88425f87e683a3 0xe5c5ad83268ff3 0x28d4269855b070a 0x1b7a444c6dd0f9e) (w 0x19c19342198432 0x24744218385179a 0x1414269850317ce 0x222451a8aa9138e)) (q (w 0x1abc30285350f9e 0x11d44de86e70b7e 0x67449d86df0dba 0x1a7c496821d0362) (w 0x29b2281c6e70886 0x140a357c9430b72 0x24b410e860516e2 0x140e37384430d3e))) (q (q (w 0x1b643e7841d0fa5 0x26f43ae86ef05fe 0x1b7c5f386dd08ea 0x1b943ad87548ddf) (w 0x1d562c6858f1792 0x11b23adcb231511 0x1f4e302838f088e 0x1fe427a8269163d)) (q (w 0x146c4a18b070ab6 0x1a7c10c889d0f96 0x1b6c3ad87d30c0a 0x1bba3adc6e71386) (w 0x2d7437285030982 0x6c2d185050a42 0x1a7c19d85350eaa 0x1b9c3b786db0886)))) (q (q (q (w 0x181436c858b0d86 0x225c44445038eb6 0x1b7c110892d0a06 0x1dbc36d84430676) (w 0x162c36186e70d3e 0x6c302875b0db2 0xcec357846c8677 0x1b643b786db0886)) (q (w 0xcee30286e70eb6 0x1114281c60508d9 0xd041d189a08a43 0xf7c3b487410696) (w 0x11b4218874d07b6 0x1b6c5ec80dd0dca 0xcec30285350a42 0x16d45a387ce8697))) (q (q (w 0x2b722c5c6051376 0xb741728647119a 0xe40f886da8d5f 0x1b943b386af0db2) (w 0x1d3419383250b16 0x250c34283f900d6 0xd2c1c283970726 0x2f4533434b8676)) (q (w 0x1abe06c8b608b17 0x1d3605e86ef96ae 0xd2c2088b5d06be 0xb323aacbc90db2) (w 0x134c110855b13f6 0xa0442687b704d2 0x1d5437285a9162a 0x104419d86050d3e))))) (q (q (q (q (w 0x157a3aac34b0036 0x9a4111807f031a 0x1edc426868509a6 0x16a458a828115ba) (w 0x2a2436d86e501ba 0x6c3aa80390852 0x1a7c19d834b0822 0x6c3b2433b8c0a)) (q (w 0x2a24223846e8697 0x1b641a585fd0eca 0x1fda1a5c6db0ede 0x15fc36e86c3097a) (w 0xd942f3880300de 0x8642d08527115a 0x10442308a8908b6 0x1b6c3b786d901ba))) (q (q (w 0x1b9419d86e30696 0xd963738a3b17b2 0xcac102862314b5 0x1d7c45e85430d0a) (w 0x17ac2f685b90a0a 0xa7c18182fd0746 0x29ec1ef874f07b6 0x1b8c45683850b1a)) (q (w 0x2c2a223c0dd0676 0x14a40d788bd0362 0x17ac2f685bb0a0a 0x1b8c2c6869f053e) (w 0x29ca22dc5a10676 0x14fc2a28519036a 0x2a9c11788c10b8e 0x163422d826504c2)))) (q (q (q (w 0x111c06e88ad070a 0x1b8c10c849b0b42 0xcec1b2846508ba 0x1b6c5ec86e50696) (w 0x19c5cf445b8dce 0xc9449785730ffe 0x1c541ee88ff12b2 0x9a228cc0dd05fa)) (q (w 0xb3416585bb0eea 0x1b0a2e3c2af1076 0xb6c248806d097a 0x1a1436e885908f2) (w 0x2c3c3af880309a6 0x146422d83f907f6 0x126c2d088ad088e 0xe14232845d0432))) (q (q (w 0x16341a580dd06ca 0x1b8c36d8bd90dca 0x22ca10cc6e70676 0x110c34f84990282) (w 0xd2e37382190b46 0xec452181090899 0xc7c58382fb0b72 0x134c1a582db069e)) (q (w 0x2f2c28285290a7e 0x6c23c84bd0fee 0xfd436c84ad0d86 0x1b9c2d184430e7e) (w 0xe1410c833b0dc6 0x6d430d81388213 0x215c06083270a8a 0x2a2c3e784d513ae))))))) (q (q (q (q (q (q (w 0x1b6425681090dba 0x110c1c2873f07ea 0x1b8c2c682190dce 0x42637385fd0676) (w 0x6e00d87650dcd 0x2c5409cc2810b8d 0x1ac42c80f1076e 0x22b41fa86d90d3e)) (q (w 0x168c221801b08ca 0xcec37186e70432 0x1d7c1c889ae8697 0x6c232834b0d0a) (w 0x168c221833b0212 0x1b9c52486e70432 0x107409c81aa8037 0x8642d1869f017a))) (q (q (w 0x6c1fa86d90dce 0x6e37385fd0432 0x1b9437388ef0431 0x17f42e3401b8036) (w 0x1a7c20e81ab0502 0x167436c80bd0b46 0x6c10c86e701a6 0x6c47786e48037)) (q (w 0x13a200dc6e70432 0x143429f8543036e 0x23345698669070e 0xeec1a482e5082a) (w 0x35406c87c3077a 0x178412e84a68213 0xfcc2d286df0de6 0x4242b5839b0ade)))) (q (q (q (w 0x2f2437180bd088a 0x6c5ec80390db2 0x426069833b0dca 0x1884309823114b5) (w 0x105420d86450656 0x4e6283850d16ae 0x150c10cc1b7022d 0x47c1c2834b8a7e)) (q (w 0xa7c15182cd114e 0x87c09c8ab3058a 0x18403786030d86 0x3c4342805b00ce) (w 0x1a7c08480bd15ba 0xe436c8bc90dc6 0xcec372801b17b2 0x12f436286dc80c3))) (q (q (w 0x6c19d86e302e6 0x14e44ed41098b1a 0x1b0c13b882115a6 0x12bc25c81550212) (w 0x36406a83f30b0a 0x1694286850501a6 0x1b64030833b0dc6 0x1b6208fc01b0072)) (q (w 0x4e600d8039095a 0x1b1408488a90db9 0x1b8c08f81390d86 0x1414030858d0676) (w 0x6c01c86d90b4a 0x15843714109888a 0x91a08fc01b0676 0x9de03781398b2a))))) (q (q (q (q (w 0x141425984bd0d86 0x1b6c06e80610036 0x1b6c06e8baf0212 0x28a2084c01b0212) (w 0x424336436581ba 0xcec371801b00c2 0x1b8c14186c48213 0xa0e2c6801b0676)) (q (w 0x1df4269835f0f25 0xec625e81470926 0xec4361806f0d69 0x24241f480d30b0a) (w 0x22f42eb869f07d6 0x1b742d2876f0b52 0x16343b484310506 0xed45ba833b0dc6))) (q (q (w 0xec6030801b0212 0x1fc03e853115b5 0xf8403681130d0a 0xcec371801b0bae) (w 0xede0b984790b4a 0xfcc223c0d30959 0x169414f8007076e 0x2dd41d882830dba)) (q (w 0x1dc43b48431076a 0x1e00d80610212 0x44c1db806d00f5 0xa7c003835107e6) (w 0x10c414186dd0b4a 0x2dd419d86e30ed2 0x6c0848771076a 0x1d82003c3b100c2)))) (q (q (q (w 0x12f43be835f15b2 0x1b7423c80070d86 0x1dbc5ba85a50506 0x16a445e85d7076a) (w 0xcec371858d0ed2 0x1e08480610036 0x1b6c55a84dd167d 0x1c03dc6d90072)) (q (w 0x22f415082a30ed2 0xcec37181090ee2 0x6c03085a90b1a 0x16a445e807a800f) (w 0x1da43b882a30542 0xcec37986e30b1a 0x163456c41098036 0x3c404580ee8507))) (q (q (w 0x18b431980b5040e 0x137412e81630c4a 0x2b4438a8b090956 0x1dbc14187610ece) (w 0xa8415187690212 0x1b7c3798771117a 0x163419d86e3000e 0x1e00d80610b52)) (q (w 0xf54117811f12d9 0x10cc1a383990c5e 0x126c00382fb0db6 0x1b8c286850f0b52) (w 0x6c399858d0676 0x3ac50f862880c3 0x14dc19288e514d6 0x276c4fa8b5109ba)))))) (q (q (q (q (q (w 0x1b8c286850f0ec2 0xf44399858d0676 0x6c01c86d9068e 0x186030800705f6) (w 0xe7c20181010eb1 0x143c26e88c116d2 0xcec371801b0a1a 0x40600d8ad50b1a)) (q (w 0x18bc01c87b30db5 0xbec1a381010db2 0x6c286850f000e 0x1774150833b0dc6) (w 0x1da2030c01b00c2 0x6c19d86e300f6 0x1ec141876880f7 0x22f43b882a10546))) (q (q (w 0x1b8c00d858d0b52 0xf3a080c0610676 0x1374312863300de 0x2ed45688715064a) (w 0x1ec3b781010ec2 0x22f415082a30ed2 0x16342d480610ee2 0xbec19d86e30036)) (q (w 0x5dc3c84061800e 0x1a1451f875f028e 0x1ac16d87cf0d86 0xe14192831f12b2) (w 0xc4417d844508da 0x1b64003830b16ba 0x180c00d8bd90072 0x862030c0610dca)))) (q (q (q (w 0xb142a1853f154e 0x1b8c0448b090956 0x6c37986df05f6 0x1c1c2833b00c2) (w 0x1a141c28aee80f7 0x1ee00382fb00f6 0x1edc4fb81bd0de1 0x5840b182c50eb2)) (q (w 0x1b6c01c86d90956 0x12942b485e10d0e 0x1b7c379800705f6 0x22600d833b00c2) (w 0x1d8402b835f15c9 0x224208841308d2 0x10c414f807b068e 0x1b6c01c86d9105e))) (q (q (w 0x12942b485e10d0e 0x1b7c379800705f6 0x6c19d86e300c2 0x180c18b846c80af) (w 0xe436c80570dca 0x20bc34384310db6 0x158c2b4856f0bc2 0x1b7c379807b094a)) (q (w 0x6c00382fb00c2 0x1f72003c33b0dc6 0x14942e8401b9102 0x15e4cb87088073) (w 0x7f411287c10419 0x1ee3ee800680c3 0x1bac044c2390ef1 0x61c38441018502))))) (q (q (q (q (w 0x2dcc16688c7053e 0x1aa4275837514b2 0x22456541098202 0x8a436481090e0e) (w 0x1aa45be85d48113 0x2240808221059a 0x1d4c06c82e88213 0xd7c061859f026e)) (q (w 0x1c1c093886e823f 0x108c2158bbf023e 0xa7c37c81090822 0x2240808221059a) (w 0x10a4155820e8213 0x22411082cd0212 0x1312044c6a90202 0x2cdc2ae83790972))) (q (q (w 0x226c4bd81f7071e 0x15dc2da82130f8e 0x23b4523855709e2 0x10a44f88a41048a) (w 0x42655182990d52 0x47e211842b12f5 0x4040bbc299000d 0x7de1a487d08203)) (q (w 0x1f7400387791461 0x17c2107c2810d52 0x266c282872f0afa 0x10c41e9848304a2) (w 0x1d0418080af053e 0x1c844b781c310ea 0x9cc0c784bd00b6 0x1dd40a2826701ba)))) (q (q (q (w 0x1992109c6bd14ca 0x1bdc41c80cb02ce 0x98c113824d04a2 0x20c06e821302aa) (w 0x259a109c14504ce 0x1af43ee8bd70f02 0x1184394421984ce 0x1a5403e88a108ca)) (q (w 0x84c06e84b715ba 0x1af45eb820b033a 0x9ce13383af0106 0xe8c3068b930a2d) (w 0x243c1b6865b0bba 0x154441183df07ba 0x374267805102c2 0x1c8418082130e32))) (q (q (w 0x1ac4b740518106 0x2f5c141c695015e 0xba635e820b043e 0x102218bc267058d) (w 0x12c13c801b08ca 0x1f4449811101ce 0x10c435e80af04e6 0x2b7434a82cf1072)) (q (w 0xba406e83d1062e 0x12e133829f0106 0x118c3f780ab078d 0x6c047811108ca) (w 0x12c4b7805b00fa 0x1af456e8695059e 0xa4414b843104ce 0xba414f83171072))))))))) (q (q (q (q (q (q (q (q (w 0x1202025c08301ba 0x2cc426b8abd05ce 0x1d2c1818571045e 0x37c2a8826504c2) (w 0x1c643a8804b16ca 0x5cc04180dd0426 0x1f1439584350866 0x12e04186bd0e5e)) (q (w 0x1f745eb818b0505 0x23e04186bd04ce 0x37e0b581690431 0x23c1c0804b15cd) (w 0x2bc07781150d2a 0x1af406e87dd17ae 0x19c4b7408f8106 0xe940238abd0172))) (q (q (w 0x126c0b983df153a 0xdf4029416b81ba 0x14a42f881fb039e 0x10c402585a1055a) (w 0x6740ea820b02d6 0x1af41e880df011e 0x5ea025c0510106 0x32c4b3405181d6)) (q (w 0xfd4123870e80a7 0x2c34126408f815e 0x1c8435e82ab0fba 0x91c38783ab07de) (w 0x23e0578053011e 0x37e35e87e9054d 0x37c0578981011d 0x1114512408f8da6)))) (q (q (q (w 0x1c3c222881081bf 0xa7c13080d301ba 0x23e047857d044e 0x3419184411381) (w 0xf241e5842105b6 0x15f403783f517a2 0xbec5c4416b8b12 0xb6c50087cd1072)) (q (w 0x1a520c5c0530796 0x62c230882515ba 0x62e35e8421001a 0x2b741c280290d29) (w 0x280c16d883910f6 0x62e029818b079a 0x62c21382f10799 0x5540ae872100a6))) (q (q (w 0x5ac38780dd04c6 0x162411a8665044e 0x5ae029857d0b0e 0x23ec0fe8461059d) (w 0xf6c218810e8317 0x2ac38780e701ba 0xf2a055c39b0756 0x2401d80ab0316)) (q (w 0x944094824f0522 0x23f2004c05302d6 0x11e40aa84b107ea 0x101c294817b0b4a) (w 0x20e414885a513fa 0x1bc1288129049e 0x2094231801a8157 0x3cc35e81150d2a))))) (q (q (q (q (w 0x1c84055870f01ba 0xebc007806f128e 0x4a4004866513c6 0x23c0b5824f04a2) (w 0x1a52004c0530da6 0x6e35e81151642 0x3e42d28a1b05dd 0x34c06e80ad0e1e)) (q (w 0x251c390801b01e6 0x3c2468489047e 0x13fc33283af079a 0x20e412881290522) (w 0x1b4c047816b049e 0x1c3a007c00900a6 0x6c4ab80f301ba 0xb44f180330076))) (q (q (w 0x20e41488251001e 0x1b4c047816b049e 0x1b4c037800900a6 0xcbc18d80128013) (w 0x2042228112801f 0x20e40578b0301a6 0x251c094824d04a2 0x1b4c2be85a50e42)) (q (w 0xfd406f8009011e 0x61200dc3ab0012 0x18341b5802d91aa 0x414081872f0e56) (w 0x20cc05880b901fa 0x1af4079824715fe 0x2e8c390806f01ba 0x1c3c004803d0da6)))) (q (q (q (w 0x12ec4f240098036 0x86c166401b88f2 0x16e42f54033852e 0x2bb407040818b42) (w 0x2ae0418b52811f 0xdb43bf8b310cd5 0x29c2056c7330bc2 0x289a06fc73913d6)) (q (w 0x1dbc38140e18462 0x13bc08c40f98e1e 0x46615d82a70556 0x3644a680510eed) (w 0x1ebc43f82a101aa 0x7640f3405182ba 0xa8c0ef851302c2 0x61648181e682d7))) (q (q (w 0x1cac041876f0e01 0x73e5b483ba8317 0x1a2a0eac605109d 0x79e37c86c9118a) (w 0x7ee384876f0df9 0x84e4c188eb0351 0x8f210cc6cf0efd 0x86e145857b0376)) (q (w 0x1c3c07c804b0011 0x12e59786888013 0x202055c0ab0e0d 0x34c52d4081887a) (w 0x8d40658252847f 0x9ce0ba8262849f 0x151210cc27f0431 0x38413242799752)))))) (q (q (q (q (q (w 0x149c50a40e184c2 0xa464098a808507 0x2092156c28b0fe5 0xab2173c827162e) (w 0x1b1a05bc0b70192 0x4c55f40c985c6 0x16bc3b042ad802e 0xbc62da8bbe85d3)) (q (w 0x147428f8b27148d 0x149c229879e862f 0xcbe28688c08637 0x257c49c8b2d060d) (w 0x2ba45938470860f 0x2de4079433b9442 0x103c05282d28693 0x1c1a052c3c713fe))) (q (q (w 0x28c1e44351888a 0x1832051c5b5084a 0x2c721bcc575074e 0x92e5e0824b127a) (w 0x2e121bec2ef078d 0xa5c12643818662 0x27745ab43a58292 0x6b436343a78ade)) (q (w 0x13ec45282cc8763 0x1c0d586cb0502 0x183c05e835513e6 0x169c2dc86c7085e) (w 0x1b4c1fa84110afe 0x11bc23685ed0bd6 0x1a6c22185a30e8a 0x1e920d5c6d50bfa)))) (q (q (q (w 0x135449a86cb08e6 0xa0c2a086cd098e 0x11b42138b190782 0x16fc363853508de) (w 0x1b521dbc76f1772 0x1eec33843c18896 0xa0c1db86cd03fa 0x2c6428281a71242)) (q (w 0xf0423685ed0822 0x163436386d50bfa 0x6ac364876f1772 0x25c20d5c6d5055e) (w 0xe5434187ed022a 0x29142288581163a 0x110c2d182af14da 0x1b542fe876f0d92))) (q (q (w 0x1b321dbc1ab070a 0x1f7429483c19396 0x9a436a85fd0d36 0x150c0fe82cd059e) (w 0x1b542fe85ed0a0a 0x1b240d5845d070a 0xabc1db86c707ea 0x2c643b243cb8daa)) (q (w 0x6ac2fe82af148a 0x1b541db86c70796 0x11b418088ba8357 0x2c8c4aa8b190d9a) (w 0x1b542fe844b055e 0xfd436481ab0da2 0x2c6408d43b78fda 0xbc1578a170bd2))))) (q (q (q (q (w 0x25402480770056 0x6a425d835d0132 0x20c2fe851b1216 0x1b441db8225072e) (w 0x1b2434d86d50356 0xfd436483c107ea 0x17f412586d50bfa 0xbe0d586d10daa)) (q (w 0x22d4486829704d1 0x1a6c496821d0bfa 0x1b1c3b786c90886 0x6ac36886d5005e) (w 0xb3c52e82ca805f 0xbc51c86cc8093 0x128412b41a98da2 0x20bc24183d3158e))) (q (q (w 0x18ba0d5c0dd0a0e 0xb1445e84350546 0x163455887690ee2 0x11f43f5424b8b52) (w 0x95e06185710ade 0xede04b89cd00ed 0x1a1e0c76f1771 0x175414082990dd6)) (q (w 0xf2e21584f1017a 0x1abc5ab8411166d 0x1644220835f017a 0xf4e22b898e879f) (w 0x150a11ac235000d 0x265a1eac50f124a 0xdcc0c143ef8b66 0x4a4224825308de)))) (q (q (q (w 0x7f40bf80af055a 0x37412388730d32 0xa641fb82cd00de 0xf4408e8603173a) (w 0xa720bfc76f0106 0x98405784c9044e 0x37412388731466 0x5fc14f82a7023a)) (q (w 0x1a940b983ef0e0a 0x4720bfc76f0106 0xf0404186a503c6 0x4763b785bf02fe) (w 0x2a820bfc6011685 0x143c3174183872a 0xe8c46087b7083e 0x78e4a8850f06d6))) (q (q (w 0xa660fb8389064d 0x1a09fc13f000d 0x944003424d849a 0xa5e14b800684a3) (w 0x1a129c253000d 0x8e4067425584aa 0x32e0658006819f 0x1a066c0cd000d)) (q (w 0x50c003426784ce 0x8ce11980068287 0x1a0a2c145000d 0x52c00341498292) (w 0x9a611c82688297 0x1a14ec8af000d 0x1e24003436b9106 0x100e46f800687df))))))) (q (q (q (q (q (q (w 0x1a203c4b7000d 0x27a40034409929e 0x109642f8006881f 0x1a1b7c36f000d) (w 0x1f84003442f9482 0x11364d48006887b 0x1a228ca5f000d 0x2a8c0034453956e)) (q (w 0x11763e2800688b7 0x1a230cb1b000d 0x8e40e34463951e 0xa5614a8006838f) (w 0x532232c2390f09 0x2214003414d8472 0x11f6419800688e3 0x1a241c7ab000d))) (q (q (w 0x123c003448993c6 0x123e3c08006891b 0x31a256c829000d 0x152400340c78472) (w 0x13ee27d8006896f 0x1a11cc2391019 0x2400344ff93ce 0xce01980068013)) (q (w 0x1a127c24f000d 0x424003405380a6 0x6e00d80068213 0x1a173c2e7000d) (w 0xe940034317862e 0xe960b98268800f 0x6741d2807b1219 0x168c352897f043a)))) (q (q (q (w 0xbc42e945198886 0x16443a642f182e2 0xd7c20886f90a3b 0x3643fe411f823e) (w 0x72411a82528a4b 0xaec1538a77012a 0x4365c6807f021a 0x726345811503cd)) (q (w 0x5dc1fb869905e1 0x10fc4bd41e78c06 0x47c301817108d6 0x12042b78bc685e3) (w 0x1be42c880ab05c6 0x180c2ea84d303ce 0xfdc1784527823e 0xbc427b852685e3))) (q (q (w 0xbc608f86030baa 0x79c17882810e75 0x47e37c8591023e 0x79e08f82290471) (w 0xac6069844b0561 0xb6c0a2836b092d 0xefc140870709a6 0x10741e185610f6e)) (q (w 0x149e1b6876085e3 0x14a62d485e10e66 0x11f405e82f10e19 0x79c2298267158a) (w 0x1be408f80f90d52 0x47c20e80f883cf 0x30439342f18df2 0x10dc1df85730cb2))))) (q (q (q (q (w 0x30619481f71532 0xbc406089b90a51 0x16442f0873306da 0x47c07c85a90df2) (w 0xb3411281c88183 0x1c3430280c1053e 0xbc42e4828103ce 0x164408f80f90b52)) (q (w 0x9c4a540c18df2 0xe843088b8300ca 0x2f44db83bf0a4a 0x18b40f386c90393) (w 0x17243db81bd0542 0x47c07c85a905e2 0xca615186f90b22 0x114e5da87670649))) (q (q (w 0x6f42d489b90159 0x26c3d084de8a93 0x56c2e0850d003a 0x152450f826f1262) (w 0x178439985390a1a 0x3043de84db0652 0x16a417885c90f6e 0x1be42c8811f01f2)) (q (w 0xac2060c1e70d92 0x1ed423c84970292 0xb8c383426f8bfa 0x2b1437c82db04de) (w 0x3e2137c4d30182 0x1be42c8811f1242 0xe8406282b68653 0x164413783b9077e)))) (q (q (q (w 0x5540de83290df2 0x79c364815d0e12 0x1ddc09788cc84df 0x47c07c826f016e) (w 0x1b240ab86290df2 0x2de19481bd03ce 0x3842b980c51061 0x47c07c80b704c2)) (q (w 0x6f40f386c90df2 0x97c2b988dc816f 0x2de37c8591016e 0x169c12f815d00ad) (w 0x3e405b85c50ace 0x1b2437c8591023e 0x10740608ac503ce 0x15e37c811f01f2))) (q (q (w 0x47c07c83c30df1 0x1374316405780ae 0x17a428d870d016a 0x56c0ae81dd0e12) (w 0x15ac2d682630776 0x17242e5856d0b4e 0x164408f80f905e2 0x17f40f386c90df2)) (q (w 0x15c14f80c1158a 0x2bf40e4862c816f 0x47c07c81dd05e2 0x9b40f386c90df2) (w 0x2dc14082cd03fa 0x2b142fe8057053e 0x15cc4db40b78182 0x3e405b8263018b)))))) (q (q (q (q (q (w 0x1f0205bc6f9023e 0x14d4158817d0066 0x2dc12e81e70d92 0x15c14f82cd03fa) (w 0x7260608ac50bfa 0x18644e80610e11 0x1aa416681c90e1a 0x2b142fe81e70d92)) (q (w 0x1a8402b829f0182 0x30637c811f01f2 0x72638688910d15 0x2dc12c82390181) (w 0x1b202bc11f00ae 0x215419240b78a6a 0x2b4410c40c182fa 0x8f208fc5a913b6))) (q (q (w 0x1ac597412b8256 0x1c3c155820e83bb 0x181416782d10202 0x1c3a080c70d0442) (w 0x181404481e78b32 0x99c044c2290e1a 0x83e36481018202 0x90a10cc1b101c1)) (q (w 0x249419c40bf817e 0x2b442a08b0f04da 0x22f43b487710af6 0xab211cc5a90b1a) (w 0x90e301869902e2 0x9661fa83ab06f9 0x1842014c02900f5 0x4f2031c2b700c6)))) (q (q (q (w 0x4f626a84dd0c32 0x1172136c6051441 0x2e6c1ef426f8d4a 0xd9456342ab94c2) (w 0x4e438142b182ba 0x2e8c03786fd10e6 0x1eda09cc6f901ba 0x177415542f1883e)) (q (w 0xa42194c0dd1466 0x287c21985dd1282 0xa440f183da8523 0x12f437d891709aa) (w 0x16fc287850d0652 0x9da0f1c0dd0b1a 0x78c363827781ba 0x16a40d586fd0496))) (q (q (w 0xc820d5c6f90b1a 0x11bc53581f70606 0x98c3148b0b00d2 0x2d2c59d80b30c0a) (w 0x10c421a84330452 0xaac13782a30542 0x1bfc37e84bf1466 0x1c0409c86c707ee)) (q (w 0x163437c80dd0356 0x15c447a41398b52 0x47437e41ab84be 0x1bf408e86f883c7) (w 0x1a944c8892c84df 0x94a148c7050e02 0x2dac1aa85830122 0x5dc300824510de))))) (q (q (q (q (w 0x192432c84368123 0x9162ba85e307fe 0x2dcc39a8a2d0aa5 0x9c00f83228643) (w 0x1bac3bb81b9138a 0x2ec2d885130452 0x10dc32a8288803f 0x9142f1873d073e)) (q (w 0x128c24f801f0aea 0x164c11487af15ae 0x26c200fc5130a22 0x942144c2fb0946) (w 0x5740d543398afa 0xa7c5038b088357 0xa6c426437d8356 0x942024c6010092))) (q (q (w 0xebc4c3429b844e 0x7840f287ae875f 0x66c31b82a48773 0xfde3d08bc68337) (w 0x79a22ec2291411 0x164c386845d0be6 0x17ec50e41e78452 0x1aa4030445d855e)) (q (w 0x1ec16640618d92 0xabc46c870703ce 0x141428d85230e12 0x404364806108ba) (w 0x18638685fb0d52 0x90435185711245 0x37415841019536 0xac62c685c483cf)))) (q (q (q (w 0xa4108807d13a1 0x2c45d9402980f6 0x2d44585405f80be 0x12ec1558a33086a) (w 0x1bfc1fe86cd0da2 0x16a42e4834d01ba 0x2ee42c6802f0af6 0x1a0a03ec6cb076a)) (q (w 0xa7c109834d83e2 0x18143b487330a0a 0x14ea109c3c1005e 0xfd419943fd900a) (w 0x9b434143338726 0x9b606983f515ba 0x9b458c83331639 0x246c1fe426d888a))) (q (q (w 0x34c13684210876 0x11a2136c3f50756 0xf1c16d831f070a 0x181447e85548667) (w 0x134c140840f04a6 0x1b4c3db8759149e 0x10a41c7837b061a 0x15f419984111632)) (q (w 0xeac1f583ed05f6 0x9b42ce86d507ea 0xb6c205426d888a 0xeac2bb83c7014a) (w 0x8a42cc86d2814b 0x173c512844d0146 0xe141ca82ad014a 0xeac34d853b0e4a)))))))) (q (q (q (q (q (q (w 0x11140578b1907ea 0xfac17d83328147 0xeac22280a301a6 0xf241368b1907ea) (w 0x28e1fa83ab1632 0x2e3403f8ba70669 0xbc0d485d7053e 0x2961c884410d36)) (q (w 0xb6c17988590d06 0xbc3de86cb0996 0x228c36983c90822 0x28c41a826d0da2) (w 0x1a0a0d4c3ab07ea 0xac018430d95d6 0x2eb41c880a500fe 0x20d413680af061a))) (q (q (w 0x6a405183ab07ea 0x21645d686828057 0x1b4c2a9842905b6 0x9b436880a30056) (w 0x17e450b402b87ea 0xd9414780688063 0x287c37f824b0a1e 0x78448340a381ba)) (q (w 0x260c14f877104ca 0x84c1a6828f086a 0xa0405186d10c0a 0x1bfc1e080dd143e) (w 0x28e017802b0d92 0x10d453881bd167d 0x36c1a385510866 0x1b241e080a30606)))) (q (q (q (w 0x3c2051c02f0056 0xe5c1a640a58176 0x1814208843108da 0x16a405185c90426) (w 0x1b241e0858d005e 0x137403e40db8056 0xbc051857b122a 0xae01586c90782)) (q (w 0xae01580db0da1 0x180c2178b6f0ba5 0x169c03ec02b0d8e 0x21f4369882f0147) (w 0xf2c1e78b8681b7 0x181401586c7168e 0x2bec2208b348353 0x14ea109c6050056))) (q (q (w 0x2b4c2ba8b2d013e 0xc1424e87a10656 0xc9c19282e505ba 0xe5c58e87ed07f2) (w 0xac36383850726 0x1da428882130a42 0x16440d486d30b52 0x1b1c06d86d115f6)) (q (w 0x2c7204fc02f0056 0x16ac58a40db89ee 0xec20d4c77f16d2 0x175c017426d8056) (w 0xc3654381a88607 0x25442e188e1065d 0x143c286811f061a 0x16443b483c50436))))) (q (q (q (q (w 0x1164369411f8186 0x9a439e811f0502 0x47e01586c70d36 0x178c269838504f1) (w 0x180c2d385d508da 0x170c28e421b80fa 0x1b4c3b4850d15aa 0x2bec36384450436)) (q (w 0x1b4a13cc2810056 0x28e39985e30146 0x169c2d4807d0da5 0x86e0bb821a861b) (w 0x6a62bd84dd0351 0x143410d86d3078a 0x28c151830d0bbe 0x2524222811f04f2))) (q (q (w 0x2bec2c883030daa 0x28e01586c70da2 0x1b3405184bb0301 0x1114364411f813e) (w 0x60601586c70ede 0x12bc25883e5014d 0x1ccc3b4829f0a0a 0x1814235846d072e)) (q (w 0x6042d28479005e 0x1b4c3b786c90b7a 0x1b1c05184bb023e 0x27e04f86cd0056) (w 0x1f2c2fc86d71639 0x1b242de84bb0a36 0x28e01586c70ede 0x13dc58e85b500f9)))) (q (q (q (w 0x8e44ed8526814f 0x27c05386d3068e 0x1b1c36884d307a2 0x14fa053c02f0056) (w 0xbec053411f870e 0x169423c84af0616 0x1b4c56a86d4814f 0x134c05384eb0146)) (q (w 0x24a051c02b0d8e 0xc7c191838b00b6 0x15640f481f30da2 0xbec25889c902de) (w 0xd401d8b4d095e 0x28c248849305b6 0xee2d284790056 0x1f92049c1c714b1))) (q (q (w 0x124424982db0252 0x173429f40a38186 0x30c4fa80a309a6 0x1b4401586c70b22) (w 0x27c13686d30126 0xec282847907a2 0x16d429580da8127 0x180c03e82950baa)) (q (w 0x11e434d846302ee 0x26b2051c0930076 0x29e2d285bd0616 0x124424980e312b9) (w 0xc440fc84d30226 0x1b444d685310472 0x1dc414f85a508f2 0x175c05386d30a0a)))))) (q (q (q (q (w 0x152c23640a78056 0x29c28f860500f6 0x10c434d8771053e 0x24c01d8505013e) (w 0xee01780a30da6 0xf8c057814b0811 0x16d455c87ed0a76 0x10c4301807d08da)) (q (w 0x24e01586c7013e 0x211420e883d077d 0x1b1c2c8814b017a 0x1a2051c6d30056) (w 0x2cec15182a10d5e 0x28c3a987fb0186 0x197404986d30b52 0x11e424d80e301ca))) (q (q (w 0x34c017802b0d8e 0xac06286c68127 0x1934085862a814f 0x98402181650c3a) (w 0xdb405380c584be 0xf142d487711662 0x164424d809f08f6 0x1b1c01d84bb0da2)) (q (w 0x122a053c02f0056 0x2bc06dc2530c06 0x27c01586c713ea 0x5dc06d410b82ee) (w 0xef43578ad281b7 0xdb408580db015e 0x15b42b982310bc2 0xec2c8809f044e)))) (w 0x1b4c017802b0d8e 0xdb814e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1324114371378741267),(1,9408979023553701060770),(2,216055242866692),(3,1031425481684394036),(4,1135024766190583860),(6,119860593524869),(7,9076770979996205940871),(9,119860593524871),(11,119860593524883),(12,657604719426961424),(13,1085494519158644788),(14,26391030702085),(15,4685972950909874249746),(16,37936372719621),(20,8154397733216836526132),(21,14295564328),(22,8032148673971588971351825191346202),(23,11275321384),(24,140203907473598),(25,1153025969822507060),(26,14228693133),(27,139649050722388),(28,633901773896662860164956283042),(29,70126220964855821322485800),(34,56631425687559),(36,139104395657378),(37,954842291477323784),(40,69825901010985),(41,9298118361792853803060),(43,14363033686),(44,1148550411634647254),(46,62127104729095),(47,1842190506491453472),(48,140202094755926),(49,122405879274490728368193540),(52,30829748429675369062522886),(54,1080989812233936913),(61,103915527094324),(62,1139548159443533864),(64,1153061707843330238),(65,16980287575),(67,633898146086091762660709613718),(68,117655261069365),(71,5838807047),(72,9335137994715539210292),(73,69823915682440720610943016),(78,2353014560199572494190393604349958),(79,1031445272221958184),(80,369309464572100627),(81,623990999141689595249237065768),(82,3556950024),(83,571997517270554383243100536872),(84,572019281995948073),(85,139103523487844),(86,21104030036376312445122396702735024172),(90,222656809050118),(91,125901665017873),(95,522446697188892677),(96,609138438938087785239549386760),(98,166077070932410244723163074120704957202472),(99,1134975281522974741),(100,954855486757838888),(101,117107988783156),(102,117107988668468),(103,81923415244853),(107,224855966539780),(109,4685803661480381507492844310781992),(111,38387564160312983222321196),(112,279247368904425476),(124,138552828133500),(128,287236245068911861352401895430),(132,77380587593322736449667124),(134,302206967507932256075164422617096000774196),(139,2140043014223769698320),(140,5192925804921125558695575288225954),(141,1130524467044843668),(142,16980435031),(143,62129789829199),(147,77380587638373577205080233),(149,270245117720600596),(152,68726255165481),(156,963886877013680212),(157,10773348945741916471300),(158,309519165997400627436425879556),(159,95119098552372),(161,92919806599220),(162,125905424130100),(164,125905692565556),(165,125905155432500),(166,76473007654281938692497461),(167,1026915284316102788),(168,262151),(169,69825095983126),(175,463926292795170823),(181,69825900986415),(182,80273342496881),(183,95668787273862),(184,140752254075087),(187,16980090932),(188,4280108551390592573478),(191,139104395952301),(193,981901281026252884),(194,4685968424769251753998),(195,56629010014249),(197,131949717749847),(198,8597119588787312271502),(205,567488191557648428),(209,5838905385),(211,68727060791341),(212,2576175538828874190838386907365422),(213,56629546958889),(214,8389304373),(215,102266259734690),(224,77380144830929270763659426),(225,56630687809558),(228,8855401004872927723568),(229,222653252255750),(230,112162870763652),(231,2535588428238272295368801196015636),(232,15905955972),(234,132505648423120),(236,6912614447),(238,434193),(239,3355828239),(241,1139527260803096660),(243,69825901289513),(245,3557031941),(247,8389361717),(248,712721),(251,563017031415865413),(253,126458200227942),(256,563012082741321796),(260,38387527064138660698177552),(262,56628070391816),(263,117655261069352),(265,1085488470368256040),(266,1085481871150817420),(268,779156823147200516),(281,12550823988),(282,12013690932),(283,56631425908743),(284,572025879736991852),(285,3394583752918373408805),(286,32988905898004),(287,10847365614963398082566),(289,9335133486168512594108),(290,21103969174288895956146766769841127442),(291,5838807060),(292,8389042212),(293,572025879736991831),(294,846777896962129972),(295,959370085729984564),(296,828760198978109492),(297,846774597487591476),(298,846777896022474804),(299,522473088756654133),(300,8449599697538193727694),(307,12416524340),(308,12416516149),(311,1139528367696822356),(312,283753167957860360),(313,225206922155171862),(314,69823015378970),(315,69827377684521),(318,1108009767241474203),(319,563017031214342189),(321,1153061707843231934),(324,67103352950386711415283774),(328,7933054809382566363220),(330,77380587498725151291490356),(331,12684992564),(332,4612235521361185447944),(333,828752501322186803),(334,1153054008107442228),(339,12819202210),(340,140200551743650),(341,8560329651540451844118),(342,131956026753228),(344,68727664902236),(345,657604719426961430),(347,2140020493476518051844),(351,508967236401504301),(353,67627347927078),(354,8523726907),(361,887298196832829572),(362,896305396087570564),(363,950348591616016516),(364,124804368744580),(367,68726255362056),(368,995364245313167381),(371,9445881484810212483124),(372,4686026989708967002188),(373,4280027476154086752261),(375,1031444175731146949),(376,69827377856589),(378,116561924366468),(379,125358017388676),(380,125358554259588),(387,1842190506357235744),(390,990884285522075688),(391,4685981960860659458085),(393,117661570228358),(394,9408875424267516829830),(395,633901773564612456887062528052),(397,77380661434359820211380431),(400,1139543211306033340),(404,1044962115666698327),(405,224306412503116),(412,1112490274037334068),(413,77380587489741044666474580),(414,69825297104934),(415,119860593524899),(418,6241755206),(420,954842291477151766),(421,34156213048129349400985616),(424,125359291662422),(430,138554371768461),(434,69826438160422),(436,38387527302855832113430532),(437,1022420481855488052),(439,1153060609606778932),(440,563012082607079492),(442,1139543212245262498),(444,982961267710176212354966011908),(446,9445881505696973373481),(447,567487091509133334),(448,9445872508401713119451),(460,47833453936662),(462,9076838537839242788999),(466,12415574057),(467,287236245069055994135482368006),(468,14757823148216879308818),(470,1108005919353659542),(471,8412688192238989238404),(475,7674638260566299361414),(476,7449518127),(479,50583239688212),(481,8389304380),(482,563013732679721037),(485,1153060609002676309),(487,1139543211305984085),(489,77380661402831872966623394),(490,572024230469304367),(492,67625804152854),(501,999917878962077846),(503,9445872477610957766708),(504,4026966066),(507,30528513243084473218678788),(513,6936714396142030561301),(514,9334989362182397116561),(515,1026939476591665204),(516,9445872497402301284404),(518,76776087812551869449257115),(530,1153022670549426228),(534,2250741493062791380996),(535,139104999931956),(542,6788964824610048221236),(547,10134134825),(550,7859209280796557885492),(551,8449613206687674122437),(552,1112492474402897972),(553,69827377618952),(556,1139531664621764770),(557,16979927092),(558,17114734830),(559,1148557009375387855),(560,101166009712692),(562,633901773121796015282944852021),(568,8560320691626237272116),(571,8194407951708271570803958917775410),(574,132503500505140),(577,1080994216388567092),(578,522473088689184773),(579,4280131069390273093677),(580,68915560921586090655121460),(582,8892375571561427796020),(583,959370087072161844),(598,139100570271796),(601,1071984270166769830),(603,4868352778273971378809521342300212),(613,118211795779732),(614,6241558561),(615,6912925703),(616,56631426015279),(619,34156176249234388490338350),(625,4686036008454100631597),(626,1010196855121254340687550840876),(627,110016824881920224040419396),(637,8449626711987856973876),(638,1153060607593390253),(639,69217939977452939333476404),(640,1135039063399170220),(641,132506051117264),(651,311994743918447590107106361362),(652,77077913299466618424426537),(654,6174711886),(658,2751627271),(660,4686035994159442657342),(662,1144046262788341934),(663,131957436235919),(665,1144045712428351662),(669,92368640589844),(675,8892407134145973289176),(680,5839044670),(681,139102651064516),(688,69827377897573),(690,981897982155816976),(701,69827377856572),(709,5704392712),(714,572025873629356040),(718,140202162692246),(736,309519165997522238921022537734),(741,68726725247036),(743,1108007568553976006),(748,2662693),(758,1153061708313116862),(759,1135032458745126981),(771,213856219611140),(772,9408970012505484394658),(773,213858904293420),(774,218254266122244),(777,224851335888900),(778,4612208498113348542484),(783,3252519),(786,216057927548972),(787,4132476041012858945552),(788,217707194990636),(789,216060075294796),(790,222105241501740),(791,314474553079719074496963362862),(796,62129789599789),(797,3318085),(799,3318087),(800,30830781623002576042762246),(801,28715161434176124608938005),(802,222657145061452),(803,217709342736460),(805,218259904036963),(806,216060880781411),(807,2535578532576713813189424635822126),(809,3285359),(810,3318111),(813,6778568709),(816,1026900988382969956),(817,954843394345042004),(818,1134987379439861884),(821,33853944789827131569438764),(825,1143994578694602878),(826,131951194325124),(829,963850593599782998),(830,1035908187637710950),(831,110621398517234025747955790),(832,549493036313886773),(835,495452589698629695),(840,55531511914532),(846,1153025970560213045),(851,572025879736737840),(853,68726255427661),(855,163847),(857,55531041947701),(859,59380406648917),(860,1966243),(861,55531042119757),(863,68725651431484),(880,1787975784867209222),(884,1153061699252314182),(885,4026966036),(886,9261305965378909757502),(887,522468140014747668),(890,1144039658134085701),(895,8523669591),(901,6375989316),(906,62128782958640),(910,954843394345041941),(914,120960709206224),(920,69825901322327),(921,69827377741886),(923,12027736550504988786756),(926,5704745013),(928,56631157776406),(929,2576113625202888476894500503994372),(930,140204712845502),(931,132505916866705),(932,1153061708313116883),(937,4161183766),(939,216057591799814),(942,60480052568134),(944,427891448395448396),(945,10133602312),(947,69827377619015),(948,69827377872990),(949,5704687652),(950,572017632124526614),(951,712789),(952,69827377872958),(953,572025877991931983),(954,102266461036706),(955,3557064724),(957,10773132750418941878293),(959,3320765255823988736044),(961,17113989262),(963,77380587498732848208527522),(965,9445872508950931939516),(966,522474188402360356),(967,4161183751),(968,139102919516314),(970,140204712829116),(971,572019281996005438),(972,572019281996062790),(973,20771459338868439557629750568408170518),(974,33854018585810625662386222),(976,3136320334185749331972),(977,31131979875570177766735876),(979,68726255132717),(980,63775701377060),(982,34156250045217882449068076),(983,4161183782),(984,55528894308372),(986,1148550411634647206),(987,69827377856604),(988,9335160511064878801074),(991,27179261958),(993,55531042127892),(996,633901471333153050184327233708),(997,140203907670235),(998,4698177577),(1002,56826302495730926795726897),(1003,60480052248614),(1004,563009333223923732),(1005,563009333827764284),(1007,5192928280801130306443336580513926),(1009,609133602644171254339820191764),(1011,9408924972660920287408),(1014,11275468809),(1016,68725584339004),(1018,32988906012692),(1021,3557081110),(1023,5838544903),(1024,8560320698775009263749),(1027,140751985631437),(1028,218256615055366),(1029,122058542530583),(1031,122055791108238),(1032,1108007568553975958),(1034,88255274414892394825711620),(1035,127558718431395),(1036,1044961022799282285),(1037,972895731307806868),(1038,62125158727697),(1039,9445818464106941358256),(1040,3221561382),(1041,495452589698629654),(1045,62127104729096),(1046,454892702778163205),(1047,572024230469492830),(1048,68725181661204),(1050,1040450275608510671),(1051,1108005919353659590),(1053,17114808566),(1054,1031448570488528965),(1055,60480052568102),(1056,563017031415930940),(1059,38387490413869084560539692),(1060,39037293477908),(1061,140204713033943),(1062,1153054008375967906),(1063,140751985631440),(1064,1153054010255270095),(1065,9408970012502665863330),(1066,9076870067985173766183),(1068,7583858705),(1069,62126970707985),(1070,1153060607526371543),(1072,1153024871049216145),(1073,8781505959783715618961),(1074,311994743623349231121865490508),(1075,9445732879214299815996),(1076,9076798001593970114583),(1077,222104771739692),(1078,16913170549),(1080,8855473099851636269140),(1082,56630687973398),(1083,9076843046387410083975),(1084,74357129229057799957905449),(1085,5369266217),(1086,572025879736934494),(1087,56628405936150),(1091,1153060606586691772),(1093,127558852305022),(1094,8892371100950437871782),(1095,15436669071),(1098,120411020501200),(1100,572019282331623472),(1101,9335137973273452036258),(1103,8855391997672062066729),(1105,1139529467276443796),(1107,139100905914530),(1109,633902378211998707192077582498),(1110,9445881518899099295766),(1112,1130533264211607716),(1114,1153061706769301666),(1115,5838807045),(1116,563012083211083824),(1118,4612235521361185718349),(1119,6912606249),(1120,37783101318059662709833774),(1121,6778749013),(1124,563001085946994734),(1125,102266460979345),(1126,26642407428),(1127,103366442483775),(1128,2751725588),(1129,572019281996062761),(1131,2751725573),(1132,60480052568105),(1133,963850593599782997),(1137,1085497268072390852),(1138,507923),(1139,671100121857540164),(1140,9408979020803647135934),(1142,1153060608063275196),(1143,17114833111),(1144,139103590449315),(1145,22542538678277),(1146,56631426072617),(1147,56631627399209),(1148,140754603065566),(1149,3221561380),(1152,4169419068205819101221),(1153,8523227183),(1154,55531042111529),(1155,33854018585804027250196524),(1156,8523395679932774629508),(1159,6912925715),(1160,59380406452260),(1161,1153043565163233492),(1162,572025879736918076),(1164,567488191758975020),(1167,252555787978608090124245843972),(1168,68727262117947),(1170,69827176046639),(1171,633898146602546530435076145214),(1172,37480832969667857997201445),(1173,9445876983410548113534),(1174,9408924967162288111778),(1177,1144032512986611838),(1178,60480052543575),(1179,9408974517205159870566),(1183,56631426277455),(1186,59380540940356),(1187,6912548900),(1188,8523595835),(1193,4280099542545291911236),(1194,1148550411634589886),(1195,990910129817288852),(1196,5369282601),(1197,60480052568151),(1198,108312969494662),(1200,1148550411634647238),(1201,1026940575633997924),(1202,55528558764037),(1204,68727060865109),(1205,999917878962077719),(1207,5838635016),(1209,1144011620587798544),(1210,1783487578738401321),(1211,9335079440773625299148),(1212,13429788191944442880044),(1213,981902380337037398),(1214,522468140417458244),(1217,1153054008510218385),(1218,999917878961037335),(1220,9076798001586788524070),(1221,1153060608666992827),(1222,68916815471344631917691028),(1224,1004420928631717972),(1225,906210194089666827543604756526),(1226,12684009492),(1228,74357129229057795259965472),(1230,14462706768234515324934),(1231,9076798001593969721415),(1233,70126220933327874010955926),(1234,609133602681357510002217107588),(1235,140204712976591),(1237,572019281996062765),(1241,1153054010255270033),(1242,9445768915713873584327),(1243,8389304402),(1246,68726255534157),(1247,172882718473680349545957558206043051638825),(1250,31131979902594524645572612),(1251,56631426146372),(1253,140754601959511),(1254,936845489248256133),(1257,534854480019739119655786397847),(1258,56630687858729),(1260,55531042029576),(1261,68726725238869),(1262,62129319985231),(1263,60480052568111),(1264,77380587593335930254393517),(1269,572019281391935567),(1271,71939646596776409890603142),(1272,1153060608667197628),(1273,8389435477),(1274,522469789684899860),(1275,54432000286740),(1276,5839142982),(1279,990910679573217413),(1282,9076870067984973611171),(1284,103911633887282),(1285,1153054010657964177),(1286,1139543211775852689),(1287,113812205592726),(1288,9445881521099398504670),(1289,56631157776425),(1292,68726724763669),(1294,140754603065534),(1297,972894631594926228),(1298,9076798002144061571207),(1301,9335137996365948010660),(1304,68723503702036),(1305,1044962115666501694),(1307,9261301474976778084557),(1308,572025879736934462),(1309,17114562768),(1317,62129789337617),(1318,1135039063399170237),(1319,1024053),(1321,128108541542441),(1322,69827377242133),(1323,72846304058987637320040653),(1324,1139543212245614780),(1329,981901280825409620),(1332,200662080077828),(1333,26642366473),(1334,17114808535),(1335,9408924972108949561510),(1336,4685878361574743728172),(1338,140202162454690),(1340,51682885484566),(1341,6308945982),(1342,77380661434359819607441570),(1343,8191336258459235664014),(1345,567505785891438668),(1346,62129185644621),(1350,5838782483),(1352,1153061699789250623),(1353,8560320698774942154901),(1354,9261373532570748764310),(1355,631423777755100336306609701014),(1356,563017029335531597),(1357,29140078370836),(1358,6308945958),(1359,1548341),(1362,1148536116573946006),(1363,62127776063527),(1364,68726255476821),(1365,999917878961823879),(1366,999917878961578119),(1367,127008090284179),(1369,69826370846742),(1370,38386900045993434027507756),(1373,1080990362929848399),(1374,30829305680793252013326340),(1376,56631425810439),(1377,3320765255821304053764),(1378,139652339761278),(1379,60480052051990),(1380,60480052076566),(1381,454892702778335252),(1382,9445813959957289730238),(1383,89618654216292),(1384,572024230469533775),(1385,3320796782121629925382),(1387,5838979125),(1388,63778050498645),(1390,180241),(1392,9076870067985174806567),(1393,131955757547605),(1400,999917329072046230),(1401,222653252263942),(1402,563013731203326020),(1403,117659019157544),(1404,46730720731144),(1405,117661972627496),(1408,104466222612529),(1410,549502932790951955),(1412,60480052314153),(1413,3505286740857332424748),(1415,563013732344258651),(1416,1135026966891733116),(1417,139100570329250),(1418,68727664771132),(1422,981897982156013608),(1426,74357719601440902302277839),(1428,9445872497403912192162),(1429,508967235126427693),(1430,224855832305670),(1432,572024230469156911),(1433,5369266193),(1435,1139543211775852751),(1436,572024230469533743),(1437,69827377405997),(1440,74357830281905344559308966),(1442,1153051811634708685),(1444,1153043565163176081),(1445,459414994304696340),(1447,62129319985199),(1448,563013731471810620),(1450,62129655373872),(1451,4280059003000812896262),(1452,27448221728),(1455,77380587633863377756291234),(1457,1044962114592628775),(1459,631424986976148929156377723030),(1461,9335137994714465665188),(1462,1148536666665402503),(1467,1153024871049298082),(1468,116557896908809),(1469,1153024870512427170),(1472,522464291522715668),(1477,77380587498733948458254481),(1478,113812205387921),(1479,139103657705574),(1480,954843394345042007),(1482,522450546083667988),(1483,1148557008704282786),(1484,2515298598550835377058386100469804),(1486,140754468692052),(1488,35062354037554553314443284),(1489,6912925737),(1490,4685981960860659916841),(1493,572019281996005417),(1496,572019281995571222),(1498,69827377635407),(1499,56080931921960),(1501,140752254066896),(1502,56629546967087),(1504,140752186966229),(1505,1035947775090065607),(1506,21103522825090609554189205278069669892),(1513,37480722248663321169739820),(1519,129757943210147),(1522,28715308972093318854197292),(1523,7382818823),(1524,522468140014272531),(1525,8412372896833289756741),(1528,1031448572636463213)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2755137 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bb427b830b1639 0x1ee4301807d0baa 0x1b4c0bb85a508f2 0x36c12f8155014e) (w 0x160c21740db805e 0x36e05386d301b6 0xdb458e83410189 0x1bb42f08b310616)) (q (w 0x55403e830d0b6a 0x1b4c06d82290f5e 0x126c04f847b014e 0xec25d86d10b22) (w 0x1f6017802b0d8e 0x1b1c30182690d39 0xb9438540a78056 0x1bac3bb85c10e86))) (q (q (w 0x31659d82290dc2 0xe8406280c30d5d 0x2cec314864b0d02 0x1b1c05386d30472) (w 0x17410340a78056 0xfcc46082fb0d4e 0x17626e839b073e 0x10341d980a305ad)) (q (w 0xf402e8575044e 0x1b1c2c884790d36 0x10c408785d70056 0xa7c2ed80a70126) (w 0x192c31286330b4a 0x177411c84dd0c52 0x12ec36886d3013e 0x1f415082a30076)))) (q (q (q (w 0xf624d847b005e 0x1763858af514e1 0xb9430683a11609 0x18a4325803d00ba) (w 0x1b4c1e2823909ba 0x1b442c8849b08f6 0xac363803b0976 0xa8c04f85db0bba)) (q (w 0xf6017807d0542 0x5dc16681ed0f0d 0x44c053803d0c06 0x126c218847b0d36) (w 0x24c01d84bb0da2 0x27c2ed85dd053e 0xbc03e82a10546 0x14fc0db86248077))) (q (q (w 0x10dc1c486570a86 0xf628383d10ec2 0x1b1c04f859115b1 0x27c01e805d8056) (w 0x124201ec03b0d9a 0xb6c239853f09a6 0xf4385893f070e 0x141c29a809f098e)) (q (w 0xb1201ec03b0d9a 0xb0a03ec6cd0a0e 0x24e28383d5154e 0xd8c1c4805d0ec1) (w 0xf436683d10126 0xee04f803b00fa 0xfa42338a371785 0xb743b0403d8b02))))) (q (q (q (q (w 0xfe4192832706ce 0xe4c1cb8b1d0fda 0x10c41098503070a 0xec36883d1013e) (w 0xb0a01dc02b0d8e 0x1c5202ec92503ae 0xba03ec363057e 0xac3638af70076)) (q (w 0x18a453583248077 0x29c41518767176a 0xe841cf82dd015a 0xa3c1438831077e) (w 0x1f6401785a9162a 0x1b1c01d841108f6 0xac36380bd0056 0x28e4478112813f))) (q (q (w 0x29e015851d0d8d 0x10ac2118b1d06be 0xec208809f0da6 0x27e17d89d88077) (w 0x1a42056c1bd090d 0xd844ec40c58476 0xac57d40db864e 0x20b4534410b87a2)) (q (w 0x15cc1d084e7085e 0x1f0c21185b50836 0xf3c58e88c30d5e 0x42c36483cb017a) (w 0x27cc36980c90a6a 0xac363803b0d96 0x10445dd410f8c0a 0xe141c380a70c06)))) (q (q (q (w 0x1584369810b0d92 0x1b44017803b0d96 0x1c2c4f540a7821e 0x19c3e1841b0f42) (w 0xac36380bd1186 0xc7c19380410da2 0xec365802f014e 0xec36580c9021e)) (q (w 0xd7c156402b8056 0x1044215842316ae 0x6fc4588b5e805f 0x2ddc168868d09f2) (w 0x9a44ca860310c2 0xa54021802e8077 0x44c0fe81ed02fa 0x180c01582a7059a))) (q (q (w 0x1060bb86b901a6 0x13e40a488b10ba1 0xe041c889628087 0x1494017846d09fa) (w 0x5dc02080430d1a 0x180c16d84450076 0x1bc07882e30b22 0xa9a020c6b90056)) (q (w 0x10e0bb88f10086 0x10c4b1835f0ddd 0x260c208842b0846 0xb8c30182db1416) (w 0x10c16640a782ee 0x1a34478804386ea 0x180c16d8177014e 0x53435640a785c6)))))) (q (q (q (q (q (w 0x10422280a70076 0x1bc17180f5022a 0x16441da82db0056 0x1060bb80428077) (w 0x15a021c42b0f15 0x3261da80a78ede 0x42e301842902e1 0x77434584491691)) (q (w 0xfd421486030106 0x2614255410b8216 0x6240e88498821f 0x25c0c689cd006a) (w 0xe4403f821f012a 0xe60938038812b 0x283c08880e301f5 0xb3414988a7010a))) (q (q (w 0x21622083370c06 0x2ec1f8882d0859 0x5ac23a823701aa 0x8a408588ef0e0a) (w 0x21c45258688812f 0x7f4110821f0e02 0x25c3a9829f010a 0x42c35288ef0e0a)) (q (w 0x1ba456240978936 0x25c02b86ff0602 0x1a2204bc10b0c06 0x87c3808b791056) (w 0x100421b40fb8442 0x19641dc85e10bca 0x23943c788cd157a 0x21414f87af0ea6)))) (q (q (q (w 0x1a941af865b01f6 0xc6c38281e302e6 0x9bc37e85a50c06 0x1207dc10b012e) (w 0xc2431e8757105a 0x49e11488e50f1e 0x1dd41608acd1315 0xcb430180850442)) (q (w 0x49c07d414d9626 0x9bc0f1814d053e 0x11ec352835f012e 0x2ec56540978216) (w 0x25e11480970056 0x180c430809504d1 0x2545bc804a812b 0x2ec35287f50502))) (q (q (w 0x42c11480970df6 0xbe061802e8097 0x16dc15387750109 0x17542e9826909f2) (w 0xa04357802f08b2 0x8a430185350fea 0x12c06180c90b26 0x2160ee8692805f)) (q (w 0x124275803904d1 0x25201cc603071e 0xe40428391080a 0xbe085832d005e) (w 0xbc00582f511e1 0xfda017c32d0216 0x95c09b80c512a6 0xb9455e403985c6))))) (q (q (q (q (w 0x2164287801f02ea 0x14fc2a287af11ca 0xe44269829f0d1a 0x175438b8acd070a) (w 0x1bbc2088b3708da 0xa0435780390e36 0x8a430187f50eee 0x11040618593065a)) (q (w 0x3241af802f11de 0x180c403401f8096 0x13c454f85d4805f 0x298a024c6030856) (w 0x2dac330404b973a 0x5c00982db05c6 0x104421183bf001a 0x48c03a8192810b))) (q (q (w 0x9a4153800b0022 0x15342a782d1059a 0x5fc2ea846d141a 0xa040948445010a) (w 0x180c39e80c30ed6 0x12402580c9003e 0x25da024c01f0c06 0xfd442e8465005e)) (q (w 0x12404180890756 0xbe00f86030a6a 0x2bc1568995110d 0xeac1fa88a310ba) (w 0xbc00f86030aa6 0x1dd427e8b7a8093 0x2e742db826912f6 0x12450485d31652)))) (q (q (q (w 0x8a430185930106 0xed401786b9003e 0x16d42e940498852 0x7c30182ad0846) (w 0x1d639e8281005e 0x13dc1a9835108d9 0x180c03a842b0baa 0x1d639e828107a2)) (q (w 0x2162158b450ba9 0x21415684230701 0x1d423d8603088a 0xbc00f873d0502) (w 0x111454f808480eb 0x7c30180750096 0x12e064801f8092 0xc0437486ff0e09))) (q (q (w 0x7c02586f904de 0xaa00fc6030092 0x1be41378ba308b6 0x11e45664049803e) (w 0x16dc13e852d0ba2 0x89446582110222 0xf9c1db83830576 0x43407283e507c2)) (q (w 0x1a2419d818300fe 0x2e740428a6315ba 0x2bc1f788ef088a 0x180c015806f01e2) (w 0x12422d81770d4a 0x52c17a404b803e 0xa9a020c0910082 0x1bf4166831713c2))))))) (q (q (q (q (q (q (w 0x1a9447d894703fa 0x298c1c7845b0056 0x2e740bb8445010a 0x1d600f80490c06) (w 0x157c2ad83170989 0x180c15382bb09e6 0x5f2044c45b095a 0x226c0fe826b056e)) (q (w 0x4cc0968089059a 0xe3c02086fb00ea 0x2e7453180d50d4a 0x21422d802b00de) (w 0x1240258177088a 0x1bea020c603003e 0x216c1c5881d1202 0x1c04344889f00da))) (q (q (w 0x4344078a7e80db 0x1b40c1807f171a 0x2140158a630082 0x12b42228b9d08b6) (w 0x1a94024804b01a6 0x10600f81770c06 0x11b45c783771649 0x1c343888449174a)) (q (w 0x20c38384c912f6 0x23b43ca84f909fa 0xac2bb89f109a6 0x5dc12183f508b6) (w 0x7c214836f0b6a 0x20c0e440498c06 0xa9c1668b8b03fa 0x1ae412183f50092)))) (q (q (q (w 0x16d40bb89f109a6 0x7c301842906de 0xc8404181088093 0x7c0bb86030092) (w 0x20d401e40418082 0xf62c085770882 0x12600f81770485 0x5c19f84451349)) (q (w 0x124278800f001a 0x17542bb8581007a 0x217400f817706de 0x1bc2c5400f8c06) (w 0xe5c0158565007b 0x7c427845b10a2 0x10ac301885d0082 0x111c1f54049801e))) (q (q (w 0x213c22d83730056 0xab42208041003e 0x3c215885d0092 0x7c22d400f8c06) (w 0x12e031862c8093 0xefa031c0bd0081 0x104402480bd0076 0x15bc473403b8082)) (q (w 0xb8c0a784810812 0x5fc2788963001a 0x134c1b785b514b2 0x1d60bb86030baa) (w 0x1d415684450109 0xdbc2da81770b22 0x104301801f0076 0x21a429d40758092))))) (q (q (q (q (w 0x15dc236839106e6 0x7c01d836f0b02 0x1d422080490c06 0xee02080c900c6) (w 0x1acc3b589c70071 0x8a423a823705c6 0xfc02389d88073 0x4043d18ac0807f)) (q (w 0x15c4115822d025e 0x181a020c241047a 0xaa024c0d501b2 0x5140154063832e) (w 0x1fe11a825080eb 0x2cc2042c21d03a5 0x7dc4a240898546 0x1c8a048c58d09c2))) (q (q (w 0x1cbc396871b0402 0x10e2ff8042812b 0x2d5c535804501e1 0x27741d082dd0c8e) (w 0x27dc1dd83bf13ea 0xbec0d540458b22 0x10ec220833e812f 0xbdc21387248187)) (q (w 0xb6c43d838505f2 0x3261fa81d4818b 0xcac313808d16b1 0x198c17a8af50682) (w 0x223433e820d0192 0xe141b082fb018a 0x1bc2c6887b0646 0xb6c015816d0cea)))) (q (q (q (w 0x2b3a062c2d30246 0xaca064c47b14aa 0x122412982c10132 0x198417b813106b2) (w 0x21ec05783850192 0x2e8c03780f3048e 0x257416d802b00ee 0x19ec06e82d3024a)) (q (w 0x641c28b328193 0x1044302874708ce 0xfd45ef84d30b8a 0xb4c16d80c305ea) (w 0x3ee33a85a90b1a 0xd3c29986050aa9 0x19cc07d832d09da 0x3ee33a82d3034a))) (q (q (w 0x173a080c81705a5 0xbd41d583f5062a 0x4062d184430202 0x169425884110a8d) (w 0x48c33980fb0f6e 0x134c33a8a2b0cca 0x30c4ae82d90926 0xb4c40b82f507ea)) (q (w 0x19d43da81008187 0x30e06182d30246 0x130401d80c50cc9 0x201a061c6750186) (w 0xbdc1fa86750c0a 0x21a061c0c305f2 0xaac14f84310c0a 0x39c35884bf1466)))))) (q (q (q (q (q (w 0x69433a80dd0dfe 0xd5419880c90cf6 0x30c33d80830cca 0x272c33e408785a6) (w 0xc4c09180c914de 0x19ec0418665065a 0x21c36085f90186 0x19f2043c67505a6)) (q (w 0x130425d802b13aa 0x1992062c2db0cea 0x326061803b0192 0x25740648a4f0919) (w 0x31433a82d30246 0x30c33d803b0cca 0x19ec5c8808705ee 0xcb452b40878186))) (q (q (w 0x3162cb8af48187 0x277a064c5a307a5 0x1ae425b40e78a26 0x4062c784e281f7) (w 0xf1202ec1db00b9 0x166c30a41098b2e 0x43610b802a8217 0xaa088c13f0055)) (q (w 0x87c01541238416 0x49e110802a824b 0xaa098c4c10055 0x12fc0154133897a) (w 0x4fe133802a826f 0xaa0a2c2230055 0x1c4015407380e6 0x50e0a1802a80e3)))) (q (q (q (w 0xaa0a5c1670055 0x504015414d82d2 0x51e0a3802a8283 0xaa0a7c1910055) (w 0x6540154165831e 0xae0c9802a82cf 0x13220b4c17302dd 0x5cc263416f82e6)) (q (w 0x1de0b9807682e3 0x19ca0b9c03b0cc9 0x3240bac4110f6e 0x134c2a684ef08da) (w 0x11143028129092e 0x4c404382d9128e 0x19d40b984bb0cfa 0x33e06784ca8193))) (q (q (w 0xb644a381290929 0x5a20bbc0c9010e 0x169425a84af03ea 0x5fe06482d505b2) (w 0x5de0bf81770cf9 0x198a0bfc0750929 0x5dc0bf80cf035a 0x3240b9808705b2)) (q (w 0x33e098817e8193 0x146c44582d5095d 0x4dc33982d90cea 0x293c0b941778cea) (w 0x5de2d081768303 0x223c1f583f50e39 0xa7c22281130936 0x1694408871c8313))))) (q (q (q (q (w 0x34c07a81890cfa 0x1f7a0c4c0f3088a 0x1fc20c6c2af12aa 0x18b429489db037a) (w 0xfd433180b51532 0xf4425485130512 0x8bc2b98571088a 0x5cc12f856d0bc2)) (q (w 0x14540cc84e4831f 0x2a64320867913b2 0x16944088663165a 0xcf41b6818f0cfa) (w 0x15cc0c686730bc2 0x181407a825f0ada 0x3cc06980d9088a 0xf440b9867502da))) (q (q (w 0x2764330418d8312 0x204417d84bb0cc6 0x19d42d284b90962 0x2fac122418f85b2) (w 0x128c24f80cf0646 0xdb40c7867d02ba 0x35412d85e3088a 0x1dc4079850501a6)) (q (w 0xb6404386750b52 0xf440b9858d0302 0x6260c681550312 0x167404e82e30cc5) (w 0x3d4079866101a6 0x5740b08163019e 0x60416c80870cea 0x19cc0c681730b1a)))) (q (q (q (w 0x146c47c409d8312 0x17e4221809d0cfa 0x27633a81890ce6 0xb4404c835b0399) (w 0x604302813f08da 0x640a2839700b6 0x19d404e806f00d6 0x344230409d888a)) (q (w 0x60433a83b508fa 0xd6c0cf807881a3 0x89404c8a0b0192 0x643308445072e) (w 0x5cc20e81151186 0x1dc33a8605013a 0x1de0688181027e 0x45400c86051365))) (q (q (w 0x27403b866307ea 0x5dc33940198cea 0x1e600c88da80ef 0x1814093813f059d) (w 0x4dc03b8a33053e 0x6433d81810cea 0xe8c49f886480ef 0xe644fc83df0bba)) (q (w 0x11d449a830101ba 0x19f423a816d137a 0x6433d817300ee 0x1cc42428ac280ef) (w 0x2761ae855a8133 0x284c064ca9104c9 0x34606e815d11b2 0x284445682e10235)))))))) (q (q (q (q (q (q (q (w 0x198c043867502e6 0x6433d80dd00f2 0x2b8207ac0af0b42 0x10c45028a9d05aa) (w 0x1bc12380f301ea 0x34433e851b0b42 0x37403b82d90cea 0x19d42fd80190cf6)) (q (w 0x7842b8864e81a3 0x99413084350866 0x5cc0b68a791566 0x34433981e701ba) (w 0x3d603b80190cf6 0x5b42ee879b07bd 0x6433d80dd02e6 0x1384178411b8546))) (q (q (w 0x1e9c09688fa828b 0x46c3b48145156a 0x79c07a82a30542 0x5cc03b80d10ce6) (w 0x1de33080190cf6 0xb541e6896102e9 0x134c24a812105ae 0x19f405788e30976)) (q (w 0x1dc0678ba3048e 0x6433d80790cc6 0x19d404382d90302 0x4e4381407782e6) (w 0xf4408e8b8e810f 0x2c4306802c819f 0xb605c810301fa 0x2fa2068c13f0011)))) (q (q (q (w 0x3bc08380f58b22 0x3f635780490c0e 0x12bc25c8169026d 0x46e508851b0afe) (w 0x47a08ec4450df1 0x232c467411f8a12 0x486113823304c2 0x4b62f686090bd5)) (q (w 0x1fea016c1050059 0x15bc06e89f90942 0x21e3b780868273 0x20020b0c4210559) (w 0x51e0998479028e 0xfaa0b1c2f31035 0x48c0d740a38146 0x9c012877682d3))) (q (q (w 0x5b61428b94804b 0x5ce1ee836707b5 0x5d626d83450561 0x13445f241779616) (w 0x211c2f0875d0ed2 0xa0c0c5a908ea 0x2b2437e40038b46 0x6bc08880628313)) (q (w 0x284a088c14b009a 0x52e180837d0862 0x63609b814d1681 0x620c7c15d0fad) (w 0x108c0068013002e 0x26d42e741918856 0x64e22185a307ea 0x5820cacba30e41))))) (q (q (q (q (w 0x58622683c91446 0x20614180810559 0x141406987491549 0xdf40c7826505f6) (w 0x53a0cbc44302ba 0x3403b41118222 0xe3c006c0170026 0x4dc09387e7103e)) (q (w 0x2a92009c51b0f96 0x168408d84b900aa 0x28442bf851b0e92 0x13d42ad40178886) (w 0x5c185800d0726 0x2f04428800c802f 0x1f2202ac3f5100e 0x1ec28f818d08f2))) (q (q (w 0x49c09b829d05a2 0x13c0b3411b827e 0x147c0a689ef0966 0x46c03d81c10af2) (w 0x49c09b82cf05a2 0xa7c201404f827e 0x3f430b411b859a 0x170c4fb40fd8276)) (q (w 0x28208fc9dd023e 0x223c55240a1919a 0x110c5b381130b02 0x47c5ab41138b46) (w 0x164420e80bd0d5e 0x13cc0c885d4823f 0x1e4209dc5f908be 0x148c00681af04f6)))) (q (q (q (w 0x212c22f80430276 0x4400c40438e8a 0x29f200cc0150016 0x47c1e1413b8322) (w 0x3f607e873c823f 0x940c6c4cd077d 0x31c01c80fd03d6 0x4fc45a40258b22)) (q (w 0x17f400c8721004a 0x4340b440258076 0x5a62f582cd0b76 0x4fc0c8c01914e9) (w 0x9601281ad033f 0xe00c80030085 0x6601d8a4f0e05 0x1ba2012c19f004a))) (q (q (w 0x15c021c3010bfa 0x3e2012c02503f6 0x5cc21c40f9835a 0x1e20b9c5ab07b6) (w 0x1e600a800b0022 0x172a0d2c4731031 0x1e435241b78372 0x187411f87e280f3)) (q (w 0x2a143d08005070e 0x1c641de882d0742 0x7aa0dcc2290bde 0x11ec07e8027031a) (w 0x1cac2c886af0372 0x6b4063c0c70eee 0x17f400984430076 0x94053849b0b42)))))) (q (q (q (q (q (w 0xd5c24182548027 0x1d424984951526 0x9609f84790266 0x16842fa89a70275) (w 0x64405340fd8886 0x1832009c013027e 0x62000c61f0002 0xd5c52640198026)) (q (w 0x63600c819e8277 0x63437c80dd0691 0x17f41738689022a 0x640098079027e) (w 0xbec54a85ea8027 0x21fc1be829f01a6 0x2e6200cc5a3030e 0xe1c569418d8f5a))) (q (q (w 0x6420cfc9590f9a 0x3e20c8c013074a 0x276a07cc1910076 0x26da062c0c5107a) (w 0x6da0d6c15d1312 0x12e47d804b027a 0x1c82096c2af0259 0x1d8c089413d917e)) (q (w 0x4c05e806f055e 0x6de15780328227 0x25642a1816f16c5 0x8141c580b71042) (w 0x17f40db86948373 0x34c4cf819e836f 0x3d40cfc39b073e 0x10744db852501e2)))) (q (q (q (w 0x1bc0dc81b7017a 0x17f409684430b46 0x3f400984430b46 0x3d603c80f90226) (w 0x1a4a07ec5a30359 0x4b415780330b16 0x1bc39580fd0e3e 0x3d422185fd0076)) (q (w 0x3e400980790b46 0x185c40a40a7814e 0x126479804901d6 0x232c23680290599) (w 0x16e42dd806d0306 0x1e42fe8a6d055e 0x29c00981910886 0x17dc0a580ce80db))) (q (q (w 0x29c37c80130e06 0x8bc0cd40cf80da 0x5ca075c26504c6 0x293c06740f58cae) (w 0x19400e896e81f3 0x4b41aa84fa803b 0x168404084791476 0x150c0c486fb070a)) (q (w 0x112c50e85051172 0x17f406e80f900f2 0x1c0403686f9019e 0x19614f80a70026) (w 0x13740ae866f1325 0xd9c02380050332 0x29ec47280e104ca 0x175c00e80650aa2))))) (q (q (q (q (w 0x3740098701019e 0x11e053806d0df2 0x112c48984111241 0x7fc2fe858d0336) (w 0x1b406780470406 0x29c2eb80130e02 0x19445b80e080cb 0x1be406e80470406)) (q (w 0x4c053870100da 0x19601a8084808f 0x192036c13d0025 0x13d452984fb0292) (w 0x8742af82c9074a 0x164400988410502 0x17b428d85a70afe 0x16e400684f50726))) (q (q (w 0x168c45580310bd6 0x14d4030844300f2 0xc602385f90ede 0x110c2f6851b00da) (w 0x1dbc29a80610e8a 0x19614f80470bf2 0x141417d80d3152d 0x5740c781ab04ca)) (q (w 0x24dc2f6406d8b46 0x1712036c8e900da 0x1b2053cb15037a 0x14d403084430062) (w 0x11c2fc80130ede 0xb32032c065055e 0x65c00c829f052e 0x24b42fc806503fa)))) (q (q (q (w 0x11c29a80610886 0x1b600980790ede 0x17e428d87cb002d 0x1b43904017833a) (w 0x110c001892d002e 0x11c29a807900c2 0xe3b7806503fa 0xe00182af0061)) (q (w 0x5e2eb89910031 0xa5c14f821d058d 0x5c0cb82910a32 0x11c2fd85350bae) (w 0x5e00980030dfa 0x37454e80c90311 0x17ec0ae80170df2 0xc00986fd008e))) (q (q (w 0x4e1578a1c8007 0x11c001851b08b9 0x1c403986748007 0x2c0088076802f) (w 0x17f40c9400b802a 0xd3c23340118006 0x17f4040842713a6 0x168c2e78753053e)) (q (w 0x441d583f5106a 0x2c001859d01a6 0x173c41a8160802b 0xeac2d183f516da) (w 0xc00880150016 0x5657981ca8023 0x17e402a401982a2 0x4600180110063))))))) (q (q (q (q (q (q (w 0x42032c06f0149 0xd424c401188ae 0xd62778141010a 0x124a036c92502f9) (w 0x115422740798266 0x1c603880768103 0xd2a042c28b0255 0xbb2052c32500d6)) (q (w 0x51c03b40c9804e 0x33e1d585a5073a 0x962070c5a50739 0x15207cc43b0882) (w 0x2a9c0c240fd8c0a 0x19aa089c2a303be 0xefc2e2839f05ba 0x2c0d7412b8776))) (q (q (w 0x50600582a6827b 0x213203dc00b00f5 0x2c22641498016 0x5860058b968297) (w 0xaa20b9c00b1211 0x2c42941838016 0x4660058118830b 0xb9a0c4c00b0849)) (q (w 0x2c23e418f8016 0xa600580288323 0x13a0b4c00b02d1 0x2c090404f8016) (w 0x44600581108243 0x5f2005c00b0259 0x3202ec15900ba 0x110407c812d884e)))) (q (q (q (w 0x35c097824881f3 0x105c20f832b00ca 0x1e623c807880cb 0x22c08b40d789a6) (w 0x11fc29f85450a1e 0x434280408b826a 0x202a08bc0630926 0x2e8c391412f8a5e)) (q (w 0x1c60398070826b 0x44a039c3af00ed 0xc3a089c2290772 0x8c05989c50376) (w 0x8a42c987a90482 0x11d42d783788047 0x15045e9877f105a 0xd2c10383870712))) (q (q (w 0x18a45f3859303ba 0x8a40b5860b0c62 0x20245278507058a 0x2f9c114816b0c52) (w 0x2caa059c507058a 0xb1401180b3036a 0x36405f8bc48047 0x1ec4375877701aa)) (q (w 0x2ec54d85930452 0x2ce03780bb01e2 0x2fe0ff82711661 0x25620accb8f0e41) (w 0x7ba0b5c2fd070e 0x9fc0bb406580ca 0x1d041ec89dd0746 0x37456b813913f2))))) (q (q (q (q (w 0x247c3fd41778602 0x111440880d301de 0x1cbc39081130b4a 0xfd40a881eb001e) (w 0x1c9444a812c81df 0x3c39088350227 0x4b61c283ab07ea 0x11140b940ef81de)) (q (w 0x3b404587768327 0xc7c13083250542 0x173c38c80d305f6 0x2abc22280cf1022) (w 0x3c39787210b4a 0x3bc09683f50452 0x169422280c6801f 0x3c01d87210e06))) (q (q (w 0x22e01d870e801f 0xbec41b400f801e 0x31e1c28b1112b2 0xec00780b30e5d) (w 0x141c011400f949e 0xe2417487968047 0x24c1518089070e 0x8e00780230113)) (q (w 0x1cba049c03b0e05 0x293c01180b38076 0x3c02880b28047 0x1c3a007ca4f0046) (w 0x11c527801102c2 0x3c0088709001e 0x1c3c4ca87948047 0xa0451840b38022)))) (q (q (q (w 0x1ac3458125059a 0x14bc3c180d301e2 0x442fe82af143a 0x1ae02380b30936) (w 0x1ac042828d0081 0x3c02385930166 0x2d2c007c0bb0046 0x1cba011c00f048e)) (q (w 0x1cba020c03b0dfe 0x11e1e88ac50106 0x10600780410045 0x5dc5a5816b00c9) (w 0x10605d800f0082 0x1414009c5fd0025 0x104021802280cb 0x1da007c0bb001e))) (q (q (w 0x293c395402381c2 0x1c82007c00f0076 0x1541074041805e 0x3c021c5350c0a) (w 0x268c02d809e80d7 0x34c0aa87190056 0x50413087af006a 0xa0409482cd053e)) (q (w 0x24c39e876b088a 0x8a43028127005e 0x22c0358041026e 0x44384402b801e) (w 0x18438840358e46 0x36061800c8083 0x18639780110e1d 0x1c0a015cbb70055)))))) (q (q (q (q (q (w 0x52402a82810e7a 0x7c38783a50c0a 0xaa00fc02b001e 0x7e527801f0346) (w 0x4c4166811905a1 0xe439e87190502 0x164c01780430e06 0x49c30285d70936)) (q (w 0x182015c01f001e 0x293c015802f8076 0xe8c49f85168057 0x27e43a08823177a) (w 0xc0406e8ad70272 0xac29a86ff121e 0x10da007c01f001e 0x7640cd402b8b5e))) (q (q (w 0x1840b68187041a 0x2a6c03785930076 0xe6007801f00a2 0xe2021c3a90ae9) (w 0x7c0078ba30176 0x1c6c0088706801f 0x1c34008872c803f 0x1dbc04180928073)) (q (w 0xc38240518116 0x10d44f5877280d7 0x1d9c5da831e810b 0x14c03f8076813f) (w 0x11c40a78063009a 0x4fc03a8131024e 0x14c27f404d801e 0x1c9434a80e50052)))) (q (q (q (w 0x5041c2838b0146 0x11141fa81b10c72 0xe242744053801e 0x454103834b1132) (w 0x182c00a86330cce 0x224029862d0c4a 0x126c2838be7058a 0x1c3c09f806108f6)) (q (w 0x14e007804d0e56 0x45c247887700ed 0x51c0bf8357149a 0x169423c813300f2) (w 0x1fe007813f00ea 0x13403f80530e41 0x3f4387404d8e1e 0x10c417d8af080a7))) (q (q (w 0x2ec45d58b0901a6 0x44a03fc72b0a0e 0x1a541fa8835018e 0x1fc39085a5016e) (w 0xeac03080530e56 0x260a026c04d0e1e 0x1a541cb8a0b0052 0x504218860515ba)) (q (w 0x6c02c872f0556 0x37406881950976 0x14e007804d07a2 0x80c31a801d0009) (w 0x142c11780eb054a 0x2b24546826304ca 0x34406e84cf02ba 0xb200ec00f07a2))))) (q (q (q (q (w 0x3cc123816b011e 0xf4406e80d100de 0xcc005402d801e 0x16842fe844b055e) (w 0x1a54016872f00b3 0x14c3958195016e 0x3c02683d101a2 0xbcc0408022805b)) (q (w 0x38c4cf40238756 0xb6c04080230f9a 0xb2011c5a50756 0x3340b1402d8076) (w 0x14e0078190809b 0x32030c29f012d 0x92a006c449087e 0x4ec24a407f8a0e))) (q (q (w 0xb42df813300f2 0x1ea040c00f00ea 0x11440b280898246 0x3c5128aad1556) (w 0xe6442a8264812f 0x9840ab886a8167 0x32c12840bb84ca 0x2bc14d40c3846a)) (q (w 0x16c0aa896f04c6 0x4c40938063029e 0x3c09f80dd00ea 0xfac0a5833880b7) (w 0x2be00783f51022 0x1dc026c00f0099 0x111404b80af01c6 0x83c063c3ab07ea)))) (q (q (q (w 0x33e0078075027e 0x38e00781210499 0x1bfc2bd80d70e3d 0x35e0078075005a) (w 0x1cb4076c5fd031d 0x1a4c071828101ae 0x37402d813f15ba 0x16e0078075019e)) (q (w 0x48c08682330279 0x2d4414082c7049a 0x45410386a71616 0x18b431280150c66) (w 0xa8414f823909ba 0x16342d488bd0546 0x2f9c067c00f027e 0x28e4283887d01af))) (q (q (w 0x3be007802d00ea 0x4fc03a80c70e11 0x2b4446440c7801e 0x134c3db857b1672) (w 0x16a407780c700f2 0x31e0078075005a 0x13404b8933015d 0xeac00883f5088a)) (q (w 0x2be007813f00ea 0x17f416780890595 0x4fc0578711055e 0xca2044c00f018e) (w 0x218c03d40af8266 0x4940c480e30572 0x2bc007868f027e 0x1d4282836502aa))))))))) (q (q (q (q (q (q (q (q (w 0x2b74125800f01ba 0xb404480dd0dfe 0x71409f8110815f 0x93c28080fb0342) (w 0x1e4040817f06ae 0xb42df84790266 0x1e6007853500ea 0x5d41d185091505)) (q (w 0x70c43a868707b2 0x20606e83010e82 0x1a3c2fe813f031d 0x1e456e80810e46) (w 0x16c04480dd015e 0x30a02dc00f005a 0x19340214079801e 0x1ccc28a866f0ca6))) (q (q (w 0x10e2d484530ee2 0x96c0ae8157006a 0x3cc04d804904ba 0x3c037858d11a2) (w 0x1740d982088113 0x1bc0ae8947041a 0x20542ec82ec80bb 0x23443d802703ee)) (q (w 0x5744a3820d00ba 0x3c2d4806f0b1a 0x2be07e8708804f 0x2bc02e80fd0081) (w 0xed423d8089022a 0x163402140af805a 0xdc01184948087 0x1ed402180410187)))) (q (q (q (w 0x5540ab825d04b6 0x2344079809b0092 0x1bc01683b508f6 0x2bc25d84790936) (w 0xa0443340c7801e 0x50400680ef9306 0x3f43458605072e 0x3c00d802d022a)) (q (w 0x10400880c2801b 0x11e425d80c7001a 0x222006c3b5015e 0xe438f8027804e) (w 0x97412d80428113 0x3cc04d804902ae 0x10e007806f11a2 0x2241fa804d0325))) (q (q (w 0xed423d800d0e1a 0x5423b400d805a 0x1dc439986430113 0x3cc024825d04b6) (w 0x114c1da815111a2 0x163403785a90532 0x694253409b801e 0x251c28381290472)) (q (w 0xaf400340af82ba 0x28c2be89b50282 0x1114069881107d6 0x26c1fa8a5501e2) (w 0xb4006806f08f6 0x5c40578709001e 0x16c006802d0a6a 0x266429b8b0e800f))))) (q (q (q (q (w 0x1dc439984310ec2 0x2344079804904ba 0x1bc2d4829908a6 0x3e204dc00f0b1a) (w 0x30e1fa8811075a 0x248429e80210095 0x25644ab84110f6e 0x38417d814b0f9a)) (q (w 0x16a405f858d07e6 0x3c2d283ab00de 0x105c29c87b6818f 0x252412e862f1042) (w 0x31c21887330ed2 0x3c406980d50046 0xeac2d2809b14aa 0xa6405f845308f6))) (q (q (w 0x1634006806f0b52 0xffc0444023805a 0x96c3b887330a52 0x2344079804904ba) (w 0x1bc2d4829902a2 0x21ea044c00f0b1a 0x14dc29c804b0042 0x2d4458783fb050e)) (q (w 0x2fc3b887330a52 0x163403785a90532 0x2fc43db4021801e 0xfe420b812905de) (w 0x9745c6862f02f6 0x354010829f0542 0x22452a80f101a6 0x1c23c80230d16)))) (q (q (q (w 0x16a422980bf0532 0x2dc037858d08f6 0x1e02d800d005a 0x1114051806107d5) (w 0xd41fa804d1266 0x8e003805b0022 0xfd4061804d1265 0x1c00880230b4a)) (q (w 0x4c225812e8047 0x6cc0ff80eb055e 0xd40ae8947041a 0x1c388806f0a6a) (w 0x16402d800d0046 0x1c01187110d16 0x3c02d800d016e 0x3742ca896e800f))) (q (q (w 0x8e26d82f0801b 0xb4003827700b5 0x2c5435f80f4806b 0x2e40828103000a) (w 0x23c12380f30162 0x1c06e805b00de 0x2ea003c035005a 0x2ea016c6451616)) (q (w 0x3c07640358362 0x1365968b568097 0x95202cc52516ad 0x3c065405b801e) (w 0x26e00780cc80c3 0xdaa03dc00f00f5 0x3c20340b7801e 0x30e007843c8177)))))) (q (q (q (q (q (w 0x22063c00f091d 0x3c0194009801e 0x6e007801a8067 0x1d2014c00f0051) (w 0x3c09f4075801e 0x33600781428197 0x46a068c00f01a1 0x3c02740ed801e)) (q (w 0x3d6007877a809f 0x122012c00f0049 0x8bc0e7800f801e 0x12612f82650ae6) (w 0x17207cc0cb00a5 0x1c049803d807a 0x260c0148a0a81f7 0x162c34a8103872e))) (q (q (w 0x1c8400d806f0282 0x181407d84450076 0x3e41e88093005e 0x11ec01340fb800e) (w 0x3e41e8803d0936 0xe5c077402781f6 0x4740a081150d12 0x1bf402186050036)) (q (w 0x1c07c83d108f6 0x2e82013c02701f6 0x19e40268b2d0832 0x10e0ad81570a2a) (w 0x5ec48181b30091 0x1dc4399804302fa 0x10e03784530b1a 0x114c05e841d00b1)))) (q (q (q (w 0x3ec013858d00de 0xbfc024402781f2 0x7640ae858d0356 0x251c037820d0366) (w 0x12448c83c28093 0x251c10681d90366 0x25cc495404980de 0x6c1e1858b0502)) (q (w 0x181403780490e46 0xc07d802700d6 0x6e07c800708f6 0x15a013c6050205) (w 0xc562803b010e 0x129200dc01b000e 0x2d5c4fb87671576 0x1c7c05e841d0d5e))) (q (q (w 0xec436872b004a 0x1da2024c0070e02 0x106420987610f3a 0x29c05e812a809b) (w 0x114c02182a3009a 0x124037803d0087 0xec395886d0b52 0x1c00d870108f6)) (q (w 0x6c1e8803907a2 0x1c00d870115c6 0x15bc5c087608037 0x2c2425389f506ce) (w 0x3c2c885071756 0x25e2007c15d1762 0xe1c2868b550c72 0x9d4569866712ea))))) (q (q (q (q (w 0x3fc20a86070c1a 0xef41dd82e5020e 0x1f6429285c08093 0x1660d480bd083a) (w 0xb944e240ef8542 0xefc0d385730742 0x63207dc41d136e 0x2cb4175407d80fa)) (q (w 0x10dc32b865f000a 0x16bc25283670ec2 0x1e5c06c85690ad6 0x141c55985e111ca) (w 0x21241de40d98b22 0xb0c252825d017a 0x40e28385690ad6 0x106c5d0838700f9))) (q (q (w 0x20bc05e89f5008a 0x164428382c50206 0x11ec04980d90546 0x1161e8801b000e) (w 0x141c3b4807501ad 0x3ea03ec01b1472 0x2d63168be7016a 0x11206bc7d50d4d)) (q (w 0xa0405b404580fa 0x6a203ec7f1018a 0xa842868a71051e 0x2ed405240b78546) (w 0x2dc3b487610ece 0x1f429482a10546 0xec06587210212 0x6c00380450dfa)))) (q (q (q (w 0x20c2022c07507a2 0x1d620e8597074e 0x14d400380250089 0xec39040458036) (w 0x1c23d8093001e 0x1f602283d10036 0x29610181ff0c59 0x12205bc0d515f1)) (q (w 0x234429280f1033e 0x1bc22280b7017a 0x1694022847b0b22 0x6c03e80070126) (w 0x1f60878ac68093 0x5c400380af0df9 0x2dc01040af8a6a 0x114c077802180de))) (q (q (w 0x2bc084806f017e 0x12400d85a907a2 0x14e406040af808a 0x14a42828b0f0a6e) (w 0x16a414c87710e66 0x32439b40c18b1a 0x5ec31d863f0a7a 0x69c12e862d1042)) (q (w 0x295420b80f10562 0x114c06082a10c5e 0x1bc04480bf0532 0x16342d483d108f6) (w 0x11e424d80450092 0x22600d80af0b4a 0x16a405f810900b1 0xa8402cc06f08a6))))))) (q (q (q (q (q (q (w 0x1694044806f0182 0x1141e880af08f2 0x15c022c01b0092 0xec0434049800e) (w 0x11602280070092 0xbc012811f0e45 0x1ac00d85350006 0x1ac3b78045000e)) (q (w 0x2b12012c007008a 0x169443c40498006 0x2d5c1cd8723070e 0x1074418807501a6) (w 0xbc05e86af01e2 0x1ac0018591088a 0x6c00383d1008a 0x1c024802500de))) (q (q (w 0x26c03b4007808a 0x1aac294401b80c2 0x33402d40259552 0x11606380770136) (w 0x1ccc3b482a3120d 0xa1c07b82748093 0x54466862d0c8e 0x26f4242811515ba)) (q (w 0x5e423a805d0a26 0x15842c7815d11b2 0x23d4182806f08a6 0x1e84050401588ea) (w 0x29407f89650c26 0x191c3228949060e 0x10542928ba10656 0x7944df40578836)))) (q (q (q (w 0x1c055871880b7 0x11d4487809880bb 0xec38c406182be 0x3f438b4075800e) (w 0xf407c4077800e 0x1c1c38b80770df6 0x1bc021403d800e 0x181407e86fb009e)) (q (w 0x1c5c2c6803d0e26 0x1c1c03a85a90b7e 0x9dc065403d800e 0x1c5c03a803d00a6) (w 0x154049403d800e 0x25f449440438c0a 0x2eec20886b70d22 0x241406d83850d76))) (q (q (w 0x10c17180f900de 0x10e01e858f0c0a 0x24429482a10301 0x13e23a81010b52) (w 0x1de31684171241 0x16e02d87610ed1 0x163c20f84170a52 0xadc0364087807a)) (q (w 0x234400c80b10c5a 0x249a036c06f11ae 0xe5c1128027053e 0x1b408a86890113) (w 0x1edc053892109a6 0x11143028055010e 0x3e403784530b52 0x246021803d0b1e))))) (q (q (q (q (w 0x10c04889f30079 0x454044868a8087 0x134c024806d0862 0x21c3db80a71242) (w 0x83c0378453002a 0x163c302808b0b52 0x1da021c043007a 0x11d4073804f0202)) (q (w 0x10844c640498b1e 0x5cc41a801b13fe 0xfd41d5844501c2 0x2aac0b3406d800e) (w 0x1a4c0228125002e 0x642e481150502 0x130c0278049082e 0xfd405d806d0e3e))) (q (q (w 0x11142d4803d0b1e 0x32c386803b0e56 0x13200bc0070086 0x30c151804f013e) (w 0x1c040128aa905c6 0x1cac01e80cb002e 0x1c7a00bc0430076 0x1cac01e806d002a)) (q (w 0x1aac02d40158076 0x5438080251552 0x1c3400b806f08a6 0xec395803d0b1e) (w 0x5744ce40158086 0x164b2817d000a 0x98c080868700d1 0xa842b9856f0bba)))) (q (q (q (w 0x15444fc83df0546 0x5e00a80dd007a 0x502004c0510011 0x10c4013829f0432) (w 0x2b7405c869506d2 0x14406e81e7048e 0x9600a80f907a2 0x182021c2770029)) (q (w 0x11600a803d0b1e 0xe3407883d712b1 0x194433f811514aa 0x191c315867700be) (w 0x1142d4832b0c8a 0xf403782df08a6 0x10c0124045802a 0x27410a402581f2))) (q (q (w 0x8944c1807b0a3e 0x10e0038605072e 0x5c00087670c8d 0x51400687ff00ce) (w 0x3740a986ff0316 0x11400a8025007a 0x540c580dd02a6 0xd9c0154015804a)) (q (w 0x5428387970bc2 0x81c08a8018802f 0x6631286330c5a 0xc743c680f501e1) (w 0x141c00c85430632 0x182c30b87990b1e 0x544d58475169e 0x195400b825d00ea)))))) (q (q (q (q (q (w 0x11d45a782c50c5a 0x1d441f87991356 0x2e8200bc0150a0e 0x120426c80df0e16) (w 0x105420d87c30ade 0x24c2f788c3017a 0x22c01d872100da 0x1d42c78015002e)) (q (w 0x544698017800e 0x15c461401980ea 0x1d42c78017017a 0x9603780db002a) (w 0xae045806d0125 0x1c8401585ef0049 0x6403a80170076 0x3340394017800e))) (q (q (w 0x2f9c07280cf0036 0xa7c24d83f50146 0x141c3b484311472 0x1bea00cc007002a) (w 0xa8c26e8019016a 0x141c51c8239058a 0x660038017002a 0x245444c82811601)) (q (w 0xa7c065801909aa 0x6600b80151472 0x96003806d0e25 0x1abc14080d70b81) (w 0x107405e83c30f6e 0x9437d80cb002a 0x6400380170b52 0x642b080148033)))) (q (q (q (w 0xfd403e4019802e 0x3c0ae84310df6 0x1c00a85071756 0x1c03686fa801f) (w 0x1641508020804b 0x540078713004a 0x3e0038019002e 0x3c00a8561002d)) (q (w 0x3c2b08706801f 0x3e0038017002a 0x5402880a901a1 0x28ca00bc00f07a2) (w 0x5c0ac853502de 0xf44028801501a2 0x9ca00cc007001e 0xd0c24089110ae2))) (q (q (w 0x14fc1018435005a 0x54c00a85410eda 0x5bc1554021801e 0x5c0ac85350bba) (w 0x5402880dd01a2 0x1c00c800f07a2 0x8421a84d6802f 0xa8c15080170eda)) (q (w 0x34406e81530032 0xf4402e858f00a2 0x200bc015001e 0x3432387ff00ce) (w 0x3740a9807f0046 0x5c0078015010a 0x413b80168003 0x6c40d4001801e))))) (q (q (q (q (w 0x111404a809705b6 0x32c1d583f500da 0x3600080070076 0x18c03d814d0985) (w 0x49403880e302ca 0x1c4406e8add0d2e 0xdc03c80f9001a 0x400380cb00d6)) (q (w 0x3e44b4872c801b 0x1c6c01d872f001a 0x1c4a006c0070002 0x1a4a007c0071396) (w 0x3e406e804b15ba 0x3400880410196 0x15c41bf40158002 0x163c3ed8371015a))) (q (q (w 0x14fa00bc00109aa 0x12c345838b00ca 0x4008801f09aa 0x6140b44019800e) (w 0xabc009883b059e 0x272c34785a10896 0x37456e85fd0096 0x32c00480190196)) (q (w 0x2600a800d0022 0x2414f80350305 0x15fc14f80b2801b 0x146c2d08a110bda) (w 0x3b415a8042802b 0x2b7434b897300a6 0x37409a80f101e6 0x181403780550e22)))) (q (q (q (w 0xdc00480010076 0x1a3a00cc0010e0a 0x1414013895b03e2 0x3c2258013055e) (w 0x37400a400f8bf2 0x1042fc800f0896 0x6403580010062 0x7c4349400f8002)) (q (w 0x1c7c2d0800b0066 0x4c157850512b6 0x1c5c01c85fd0896 0x4003800f0e5a) (w 0x4003801e801f 0x112c019800a802b 0x23c12387bf001a 0x5642d08add0d2a))) (q (q (w 0x11c00e85fd01ba 0x3c01783d10106 0x36000800900d6 0x5e417d896b01d5) (w 0x57446c88f70a16 0xfd4222806d0e46 0x54035800f0e22 0x28ea00cc0090002)) (q (w 0xe14166868b0052 0x22e429f81fd040a 0x17f400982af0a0a 0x5426a80190022) (w 0x24006858d001e 0x2c019868c8023 0x112c1578add0b42 0x2042fe80dd0e26)))))))) (q (q (q (w 0x44006800f0e36 0x3ca005c001000e 0x1bc06e82471432 0x4400584d50012) (w 0xed4005c00f001a 0x34001871a801b 0x12007c001000e 0x1dbc3e6817d007e)) (q (w 0x3c37a80db016e 0x4004800b00de 0x3a400b4005800e 0x1404686270216) (w 0x21ec06d832b16b2 0x1cbc03786ab1552 0x2c007803b0dea 0xc00380010012))) (w 0x1a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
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
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3996 := (m.pairC 16 1 41 0 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
  have Z4001 := (m.pairC 16 0 49 0 (by decide))
  have Z4002 := (m.pairC 16 1 49 0 (by decide))
  have Z4003 := (m.pairC 16 0 50 0 (by decide))
  have Z4004 := (m.pairC 16 1 50 0 (by decide))
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4027 := (m.pairC 19 0 50 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h14 h15 h27 h28 h33 h36 h44 h52 h53 h60 h64 h79 h91 h96 h100 h112 h122 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u78 := (R u14 Z671 14)
  have u80 := (R u112 (R u96 (R u79 Z813 79) 96) 112)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2755137 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1192,(R u37 Z2290 37),(R u96 Z3305 96)⟩,⟨(R u79 Z343 79),Z1500,(R (R Z2562 u52 52) u178 178),Z3899⟩,⟨(R u14 Z677 14),(R u36 Z1773 36),Z2803,Z4120⟩,⟨Z1016,(R u101 Z2000 101),(R u121 Z2940 121),Z1016⟩⟩,⟨⟨(R u1 Z39 1),(R u96 Z1226 96),(R u112 Z2356 112),Z3505⟩,⟨(R Z429 u137 137),(R u27 Z1566 27),Z2610,Z3990⟩,⟨(R u85 (R u65 Z862 65) 85),(R (R (R u36 Z1840 36) u44 44) u164 164),Z2840,Z4152⟩,⟨(R u85 Z1062 85),(R u57 Z2074 57),(R u121 Z3036 121),(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1311 u28 28) u154 154),(R u112 Z2413 112),Z3651⟩,⟨(R u12 Z474 12),(R u96 Z1643 96),Z2686,Z4016⟩,⟨Z922,Z1905,(R (R (R Z2881 u52 52) u64 64) u184 184),Z922⟩,⟨(R u85 Z1104 85),Z2154,Z3176,(R u85 Z1104 85)⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R u112 Z2473 112),Z3767⟩,⟨(R u27 Z532 27),(R u36 Z1725 36),Z2770,Z4045⟩,⟨(R u27 Z954 27),(R u37 Z1959 37),(R u57 Z2915 57),(R u27 Z954 27)⟩,⟨(R u21 Z1142 21),Z2200,(R (R (R Z3233 u59 59) u64 64) u191 191),(R u21 Z1142 21)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R Z1206 u32 32),(R u101 Z2311 101),Z3318⟩,⟨Z353,(R u14 Z1517 14),Z2577,Z3907⟩,⟨(R u79 Z762 79),(R Z1791 u33 33),Z2812,Z4126⟩,⟨Z1029,(R u36 Z2023 36),(R u121 Z2944 121),Z1029⟩⟩,⟨⟨(R u65 Z62 65),(R u57 (R u27 Z1239 27) 57),(R u112 Z2367 112),Z3521⟩,⟨(R u65 Z443 65),(R u96 Z1583 96),(R (R (R Z2618 u52 52) u59 59) u179 179),Z3998⟩,⟨Z883,(R u37 Z1875 37),Z2850,Z4161⟩,⟨(R u85 Z1068 85),(R Z2086 u33 33),(R u57 Z3106 57),(R u85 Z1068 85)⟩⟩,⟨⟨(R u65 Z115 65),Z1328,(R u112 (R u79 Z2417 79) 112),Z3666⟩,⟨Z479,(R u96 Z1654 96),(R (R Z2699 u100 100) u124 124),Z4024⟩,⟨Z927,(R u37 Z1910 37),Z2888,Z927⟩,⟨(R u85 Z1108 85),(R Z2166 u122 122),(R (R Z3181 u64 64) u190 190),(R u85 Z1108 85)⟩⟩,⟨⟨(R u12 Z158 12),(R (R (R Z1444 u76 76) u91 91) u124 124),(R u112 (R Z2483 u80 80) 112),Z3813⟩,⟨(R u12 Z566 12),Z1729,(R Z2778 u53 53),Z4082⟩,⟨Z969,(R u37 Z1970 37),(R u57 Z2923 57),Z969⟩,⟨(R u85 Z1156 85),Z2217,Z3259,(R u85 Z1156 85)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u96 Z1216 96),Z2329,Z3325⟩,⟨(R Z401 u80 80),(R u96 Z1527 96),(R Z2588 u122 122),Z3913⟩,⟨(R (R u79 Z774 79) u80 80),Z1811,Z2823,Z4132⟩,⟨Z1037,(R u112 Z2046 112),(R u60 (R u57 Z2949 57) 60),Z1037⟩⟩,⟨⟨(R u65 Z66 65),(R u57 (R u27 Z1251 27) 57),Z2382,Z3545⟩,⟨(R u14 (R u12 Z460 12) 14),(R u79 Z1595 79),Z2642,Z4004⟩,⟨Z898,(R u101 Z1891 101),Z2856,Z898⟩,⟨Z1076,(R u121 Z2102 121),(R u57 Z3118 57),Z1076⟩⟩,⟨⟨(R u65 Z126 65),(R Z1338 u122 122),(R u79 Z2424 79),Z3690⟩,⟨(R (R Z507 u76 76) u78 78),(R u96 (R Z1658 u80 80) 96),(R u101 (R u85 Z2746 85) 101),Z4030⟩,⟨Z933,(R u101 Z1933 101),Z2903,Z933⟩,⟨(R u85 Z1112 85),Z2170,(R Z3206 u122 122),(R u85 Z1112 85)⟩⟩,⟨⟨Z173,(R u21 Z1458 21),(R u112 (R Z2487 u80 80) 112),Z3821⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),Z1756,Z2793,Z4094⟩,⟨(R Z988 u91 91),(R Z1983 u167 167),(R u57 Z2927 57),(R Z988 u91 91)⟩,⟨(R u85 Z1166 85),Z2221,Z3263,(R u85 Z1166 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1221,Z2346,Z3491⟩,⟨(R Z405 u80 80),(R u96 Z1539 96),(R Z2593 u122 122),Z3981⟩,⟨(R u21 (R u1 Z836 1) 21),(R u36 Z1819 36),(R Z2832 u53 53),Z4146⟩,⟨(R u21 Z1044 21),(R Z2060 u100 100),(R u57 Z2953 57),(R u21 Z1044 21)⟩⟩,⟨⟨(R u65 Z70 65),Z1288,(R (R Z2406 u15 15) u48 48),Z3613⟩,⟨(R u14 (R u12 Z470 12) 14),(R u96 Z1636 96),Z2646,Z4010⟩,⟨Z904,(R u101 Z1896 101),Z2863,Z904⟩,⟨(R u21 Z1081 21),(R (R Z2138 u44 44) u170 170),(R u121 Z3143 121),(R u21 Z1081 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u27 Z1353 27),(R u79 Z2428 79),Z3753⟩,⟨(R u27 (R u12 Z520 12) 27),(R u101 (R u65 Z1704 65) 101),Z2766,Z4039⟩,⟨Z943,(R u101 Z1938 101),Z2908,Z943⟩,⟨(R u21 Z1131 21),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3225,(R u21 Z1131 21)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),(R u85 Z1481 85),(R u121 Z2516 121),Z3825⟩,⟨(R u79 Z657 79),(R Z1762 u100 100),Z2797,Z4114⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1995 101),(R u121 Z2936 121),(R (R (R Z1011 u28 28) u52 52) u148 148)⟩,⟨(R u85 Z1171 85),Z2276,(R u112 Z3298 112),(R u85 Z1171 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1195,(R Z2299 u173 173),(R u112 (R u96 Z3306 96) 112)⟩,⟨Z345,(R u14 Z1506 14),(R (R Z2563 u52 52) u178 178),Z3900⟩,⟨(R u14 Z683 14),(R u36 Z1774 36),Z2804,Z4122⟩,⟨Z1022,Z2009,(R u121 Z2941 121),Z1022⟩⟩,⟨⟨(R u1 Z43 1),Z1227,(R u112 Z2358 112),Z3506⟩,⟨(R u65 Z434 65),(R u27 Z1571 27),Z2613,Z3992⟩,⟨(R u85 (R u65 Z868 65) 85),(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2841,Z4153⟩,⟨(R u85 Z1064 85),(R u57 Z2076 57),(R u121 Z3037 121),(R u85 Z1064 85)⟩⟩,⟨⟨(R u1 Z102 1),(R (R Z1312 u28 28) u154 154),(R u112 Z2414 112),Z3661⟩,⟨(R u12 Z475 12),(R u96 Z1647 96),(R (R Z2694 u100 100) u124 124),Z4017⟩,⟨Z923,(R u37 Z1906 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z923⟩,⟨(R u85 Z1105 85),Z2158,Z3178,(R u85 Z1105 85)⟩⟩,⟨⟨(R u36 Z151 36),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u112 Z2475 112),Z3769⟩,⟨(R u79 Z551 79),(R u36 Z1726 36),Z2771,Z4046⟩,⟨(R u27 Z956 27),(R u37 Z1960 37),(R u57 Z2916 57),(R u27 Z956 27)⟩,⟨(R u21 Z1143 21),Z2201,(R (R (R Z3234 u59 59) u64 64) u191 191),(R u21 Z1143 21)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u96 Z1213 96),(R u101 Z2320 101),Z3319⟩,⟨Z370,Z1518,Z2580,Z3908⟩,⟨(R (R u79 Z771 79) u80 80),Z1808,Z2813,Z4128⟩,⟨Z1033,(R u36 Z2030 36),(R (R u121 Z2945 121) u122 122),Z1033⟩⟩,⟨⟨(R u65 Z63 65),(R u57 Z1242 57),(R u112 Z2369 112),Z3522⟩,⟨(R u65 Z450 65),(R u96 (R u79 Z1587 79) 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z4001⟩,⟨Z894,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z2851,Z4163⟩,⟨(R u85 Z1069 85),(R u121 Z2093 121),(R u57 Z3111 57),(R u85 Z1069 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1331,(R u112 (R u79 Z2418 79) 112),Z3668⟩,⟨Z495,(R u96 (R Z1655 u80 80) 96),(R u101 (R u85 Z2736 85) 101),Z4026⟩,⟨Z929,(R u37 Z1911 37),Z2895,Z929⟩,⟨(R u85 Z1109 85),(R Z2167 u122 122),(R (R Z3182 u64 64) u190 190),(R u85 Z1109 85)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1447,(R u112 (R Z2484 u80 80) 112),Z3816⟩,⟨(R u12 Z567 12),Z1730,Z2790,Z4084⟩,⟨Z972,(R u37 Z1971 37),(R u57 Z2924 57),Z972⟩,⟨(R u85 Z1157 85),Z2218,Z3260,(R u85 Z1157 85)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 Z1217 96),Z2335,Z3327⟩,⟨Z402,(R u96 Z1530 96),(R Z2589 u122 122),Z3914⟩,⟨(R (R u79 Z775 79) u80 80),(R Z1813 u100 100),Z2824,Z4141⟩,⟨Z1038,(R u112 Z2051 112),(R u60 (R u57 Z2950 57) 60),Z1038⟩⟩,⟨⟨(R u65 Z67 65),(R u121 Z1268 121),Z2394,Z3546⟩,⟨(R u12 Z462 12),(R u79 Z1599 79),Z2643,Z4006⟩,⟨Z899,(R u101 Z1892 101),Z2858,Z899⟩,⟨(R u21 Z1077 21),(R u121 Z2106 121),(R u121 Z3132 121),(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z127 65),(R Z1339 u122 122),Z2425,Z3701⟩,⟨Z512,(R u101 (R u65 Z1692 65) 101),Z2753,Z4032⟩,⟨Z934,(R u101 Z1934 101),Z2904,Z934⟩,⟨Z1128,Z2181,(R Z3207 u122 122),Z1128⟩⟩,⟨⟨Z179,(R u21 Z1462 21),Z2488,Z3822⟩,⟨(R (R (R (R u12 Z590 12) u28 28) u44 44) u140 140),Z1758,Z2794,Z4096⟩,⟨Z989,(R u101 Z1985 101),(R u57 Z2928 57),Z989⟩,⟨(R u85 Z1167 85),Z2222,Z3292,(R u85 Z1167 85)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1222 96),(R u14 Z2347 14),Z3495⟩,⟨(R u1 Z408 1),(R u96 Z1541 96),Z2594,Z3982⟩,⟨(R u21 (R u1 Z842 1) 21),(R u36 Z1822 36),Z2837,Z4147⟩,⟨(R (R u21 (R Z1059 u5 5) 21) u53 53),Z2064,(R u57 Z2954 57),(R (R u21 (R Z1059 u5 5) 21) u53 53)⟩⟩,⟨⟨(R u65 Z71 65),Z1305,(R u112 Z2409 112),Z3639⟩,⟨(R u14 (R u12 Z471 12) 14),(R u96 Z1637 96),Z2674,Z4013⟩,⟨Z906,(R u101 Z1898 101),Z2869,Z906⟩,⟨(R u21 Z1083 21),(R (R Z2140 u44 44) u170 170),(R u121 Z3144 121),(R u21 Z1083 21)⟩⟩,⟨⟨Z141,(R u27 Z1355 27),(R u112 Z2462 112),Z3755⟩,⟨(R u12 Z521 12),Z1712,Z2767,Z4040⟩,⟨(R u27 Z944 27),(R u101 Z1940 101),Z2909,(R u27 Z944 27)⟩,⟨(R u21 Z1133 21),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3227,(R u21 Z1133 21)⟩⟩,⟨⟨(R u79 Z331 79),(R u85 Z1487 85),Z2541,Z3854⟩,⟨(R (R Z669 u69 69) u78 78),Z1765,Z2798,Z4116⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1996 101),(R u121 Z2937 121),(R (R (R Z1013 u28 28) u52 52) u148 148)⟩,⟨Z1180,(R u37 Z2278 37),(R u96 Z3299 96),Z1180⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z1201,(R u101 Z2304 101),(R u112 (R u96 Z3310 96) 112)⟩,⟨(R u79 Z346 79),Z1507,(R (R Z2565 u52 52) u178 178),Z3901⟩,⟨(R u14 Z684 14),(R u36 Z1775 36),Z2806,Z4123⟩,⟨Z1024,Z2011,(R u121 Z2942 121),Z1024⟩⟩,⟨⟨(R u1 Z44 1),(R u96 Z1228 96),Z2361,Z3517⟩,⟨(R u65 Z437 65),(R (R Z1577 u15 15) u32 32),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3996⟩,⟨(R u85 (R u65 Z873 65) 85),(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2842,Z4155⟩,⟨(R u85 Z1065 85),(R u57 Z2080 57),(R u121 Z3039 121),(R u85 Z1065 85)⟩⟩,⟨⟨(R u1 Z103 1),(R (R Z1314 u28 28) u154 154),(R u112 (R u79 Z2415 79) 112),Z3663⟩,⟨(R u14 Z477 14),(R u96 Z1650 96),(R (R Z2697 u100 100) u124 124),Z4021⟩,⟨Z924,(R u37 Z1907 37),(R (R (R Z2885 u52 52) u64 64) u184 184),Z924⟩,⟨(R u85 Z1106 85),Z2161,(R (R Z3179 u64 64) u190 190),(R u85 Z1106 85)⟩⟩,⟨⟨(R u12 Z155 12),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R u112 Z2478 112),Z3773⟩,⟨(R u79 Z556 79),(R u36 Z1727 36),(R Z2776 u53 53),Z4048⟩,⟨Z959,(R u37 Z1961 37),(R u57 Z2917 57),Z959⟩,⟨(R u21 Z1144 21),Z2205,(R (R (R Z3236 u59 59) u64 64) u191 191),(R u21 Z1144 21)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1214,(R u101 Z2322 101),Z3321⟩,⟨Z373,(R u14 Z1519 14),Z2583,Z3910⟩,⟨(R (R u79 Z772 79) u80 80),Z1809,Z2814,Z4129⟩,⟨Z1035,(R Z2035 u48 48),(R u60 (R u57 Z2947 57) 60),Z1035⟩⟩,⟨⟨(R u65 Z64 65),(R u57 Z1245 57),Z2372,Z3524⟩,⟨Z455,(R u96 Z1588 96),Z2626,Z4002⟩,⟨Z896,(R u101 Z1889 101),Z2854,Z4164⟩,⟨(R u85 Z1073 85),(R u121 Z2096 121),(R u57 Z3112 57),(R u85 Z1073 85)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1336 u122 122),Z2420,Z3670⟩,⟨Z505,(R u96 (R Z1656 u80 80) 96),(R u101 (R u85 Z2742 85) 101),Z4027⟩,⟨Z930,(R u37 Z1913 37),Z2897,Z930⟩,⟨(R u85 Z1110 85),(R Z2168 u122 122),(R (R Z3184 u64 64) u190 190),(R u85 Z1110 85)⟩⟩,⟨⟨(R u36 Z160 36),(R u21 Z1449 21),(R u112 (R Z2485 u80 80) 112),Z3817⟩,⟨(R u12 Z576 12),(R Z1737 u33 33),Z2791,Z4088⟩,⟨Z981,(R u37 Z1972 37),(R u57 Z2925 57),Z981⟩,⟨(R u85 Z1158 85),Z2219,Z3261,(R u85 Z1158 85)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1218,(R u14 Z2336 14),Z3328⟩,⟨(R Z403 u80 80),Z1533,(R Z2591 u122 122),Z3916⟩,⟨(R u14 (R u12 Z788 12) 14),(R Z1814 u100 100),(R Z2829 u53 53),Z4143⟩,⟨Z1040,(R u112 Z2052 112),(R u57 Z2951 57),Z1040⟩⟩,⟨⟨(R u65 Z68 65),(R u121 Z1271 121),Z2399,Z3608⟩,⟨(R u12 Z463 12),(R u96 Z1633 96),Z2644,Z4008⟩,⟨Z901,(R u101 Z1894 101),Z2859,Z901⟩,⟨(R u21 Z1078 21),Z2117,(R u121 Z3137 121),(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R Z1340 u122 122),(R u79 Z2426 79),Z3703⟩,⟨(R u27 (R u12 Z515 12) 27),(R u101 (R u65 Z1698 65) 101),Z2764,Z4033⟩,⟨Z936,(R u101 Z1936 101),Z2906,Z936⟩,⟨Z1129,Z2183,(R Z3210 u122 122),Z1129⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R Z1470 u157 157),(R u57 Z2490 57),Z3823⟩,⟨(R (R (R (R u12 Z591 12) u28 28) u44 44) u140 140),(R Z1760 u100 100),Z2795,Z4100⟩,⟨Z990,(R u101 Z1986 101),(R (R (R u57 Z2929 57) u59 59) u185 185),Z990⟩,⟨(R u85 Z1168 85),(R u112 Z2250 112),(R u112 Z3293 112),(R u85 Z1168 85)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u96 Z1223 96),(R u14 Z2348 14),Z3500⟩,⟨(R u1 Z415 1),Z1544,Z2606,Z3983⟩,⟨(R u21 (R u1 Z847 1) 21),(R u36 Z1825 36),Z2838,Z4149⟩,⟨(R u85 Z1060 85),(R u57 Z2067 57),(R u57 Z2955 57),(R u85 Z1060 85)⟩⟩,⟨⟨Z88,(R (R Z1309 u28 28) u154 154),(R u112 Z2411 112),Z3644⟩,⟨(R u14 (R u12 Z472 12) 14),(R u96 Z1639 96),Z2677,Z4014⟩,⟨Z908,(R u101 Z1901 101),Z2875,Z908⟩,⟨(R u21 Z1085 21),(R (R Z2141 u44 44) u170 170),Z3155,(R u21 Z1085 21)⟩⟩,⟨⟨(R u36 Z148 36),(R u27 Z1358 27),(R u112 Z2466 112),Z3756⟩,⟨(R u27 (R u12 Z522 12) 27),(R u36 Z1723 36),Z2768,Z4042⟩,⟨(R u27 Z945 27),(R u101 Z1941 101),Z2910,(R u27 Z945 27)⟩,⟨(R u21 Z1140 21),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3231,(R u21 Z1140 21)⟩⟩,⟨⟨(R u79 Z334 79),(R u85 Z1490 85),Z2551,Z3866⟩,⟨(R u14 Z672 14),(R u36 Z1770 36),Z2799,Z4117⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1997 101),(R u121 Z2938 121),(R (R (R Z1014 u28 28) u52 52) u148 148)⟩,⟨Z1182,(R u37 Z2281 37),(R u112 (R u96 Z3300 96) 112),Z1182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1203 u32 32),(R u101 Z2310 101),Z3317⟩,⟨(R Z349 u69 69),(R u14 Z1510 14),(R (R Z2567 u52 52) u178 178),Z3905⟩,⟨(R u14 Z687 14),Z1785,Z2811,Z4125⟩,⟨Z1028,(R u36 Z2017 36),(R u121 Z2943 121),Z1028⟩⟩,⟨⟨(R u1 Z45 1),Z1235,(R u112 Z2366 112),Z3519⟩,⟨(R u65 Z441 65),(R u96 (R u79 Z1582 79) 96),(R (R (R Z2616 u52 52) u59 59) u179 179),Z3997⟩,⟨(R u85 (R u65 Z875 65) 85),(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2849,Z4159⟩,⟨(R u85 Z1066 85),(R u57 Z2083 57),Z3105,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z104 1),Z1322,(R u112 Z2416 112),Z3665⟩,⟨(R u14 Z478 14),(R u96 (R Z1653 u80 80) 96),(R (R Z2698 u100 100) u124 124),Z4023⟩,⟨Z925,(R u37 Z1908 37),Z2887,Z925⟩,⟨(R u85 Z1107 85),(R Z2164 u122 122),(R (R Z3180 u64 64) u190 190),(R u85 Z1107 85)⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u96 Z1431 96),(R u112 Z2482 112),Z3810⟩,⟨(R (R Z562 u76 76) u91 91),(R u36 Z1728 36),(R Z2777 u53 53),Z4049⟩,⟨Z968,(R u37 Z1969 37),(R u57 Z2918 57),Z968⟩,⟨(R Z1154 u151 151),Z2206,Z3258,(R Z1154 u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1215,Z2325,Z3322⟩,⟨(R Z400 u80 80),(R u14 Z1520 14),Z2586,Z3911⟩,⟨(R (R u79 Z773 79) u80 80),Z1810,Z2815,Z4131⟩,⟨Z1036,(R u112 Z2045 112),(R u60 (R u57 Z2948 57) 60),Z1036⟩⟩,⟨⟨(R u65 Z65 65),(R u57 (R u27 Z1248 27) 57),(R Z2380 u78 78),Z3525⟩,⟨Z459,(R u96 (R u79 Z1589 79) 96),Z2641,Z4003⟩,⟨Z897,(R u101 Z1890 101),Z2855,Z4167⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u121 Z2100 121),(R u57 Z3117 57),(R u85 (R Z1075 u69 69) 85)⟩⟩,⟨⟨(R u65 Z118 65),(R Z1337 u122 122),(R u79 Z2421 79),Z3689⟩,⟨(R (R Z506 u76 76) u78 78),(R u96 (R Z1657 u80 80) 96),(R u101 (R u85 Z2745 85) 101),Z4029⟩,⟨Z932,(R u101 Z1932 101),Z2901,Z932⟩,⟨(R u85 Z1111 85),(R Z2169 u122 122),(R Z3205 u122 122),(R u85 Z1111 85)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),(R u21 Z1452 21),(R u112 (R Z2486 u80 80) 112),Z3820⟩,⟨(R (R (R (R u12 Z588 12) u28 28) u44 44) u140 140),Z1755,Z2792,Z4090⟩,⟨(R Z983 u91 91),(R u37 Z1974 37),(R u57 Z2926 57),(R Z983 u91 91)⟩,⟨(R u85 Z1159 85),Z2220,Z3262,(R u85 Z1159 85)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 Z1219 96),(R u14 Z2339 14),Z3488⟩,⟨(R Z404 u80 80),(R u96 Z1537 96),(R Z2592 u122 122),Z3917⟩,⟨Z830,(R Z1815 u100 100),(R Z2830 u53 53),Z4144⟩,⟨Z1041,(R u112 Z2057 112),(R u57 Z2952 57),Z1041⟩⟩,⟨⟨(R u65 Z69 65),(R Z1282 u91 91),(R (R Z2404 u15 15) u48 48),Z3610⟩,⟨Z469,(R u96 Z1634 96),Z2645,Z4009⟩,⟨Z903,(R u101 Z1895 101),Z2862,Z903⟩,⟨(R u21 Z1080 21),Z2135,(R u121 Z3138 121),(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R u27 Z1352 27),(R u79 Z2427 79),Z3752⟩,⟨(R u12 Z516 12),(R u101 (R u65 Z1703 65) 101),Z2765,Z4037⟩,⟨(R u27 Z941 27),(R u101 Z1937 101),Z2907,(R u27 Z941 27)⟩,⟨(R u21 Z1130 21),Z2188,Z3211,(R u21 Z1130 21)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R u85 Z1475 85),(R (R Z2511 u33 33) u53 53),Z3824⟩,⟨(R u14 Z628 14),(R Z1761 u100 100),Z2796,Z4102⟩,⟨Z992,(R u101 Z1987 101),(R u121 Z2935 121),Z992⟩,⟨(R u85 Z1170 85),(R (R (R Z2273 u76 76) u100 100) u124 124),(R u96 Z3294 96),(R u85 Z1170 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1225 96),(R u14 Z2349 14),Z3501⟩,⟨(R u1 Z420 1),Z1553,Z2607,Z3984⟩,⟨(R u21 (R u1 Z849 1) 21),(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2839,Z4150⟩,⟨(R u85 Z1061 85),(R u57 Z2070 57),(R u57 Z2956 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1310 u28 28) u154 154),(R u112 (R u79 Z2412 79) 112),Z3649⟩,⟨(R u12 Z473 12),(R u96 Z1641 96),Z2680,Z4015⟩,⟨Z920,(R u101 (R Z1904 u69 69) 101),(R (R (R Z2880 u52 52) u64 64) u184 184),Z920⟩,⟨(R u85 Z1103 85),(R (R Z2143 u44 44) u170 170),Z3158,(R u85 Z1103 85)⟩⟩,⟨⟨(R u12 Z149 12),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R u112 Z2472 112),Z3757⟩,⟨(R u27 Z528 27),(R u36 Z1724 36),Z2769,Z4043⟩,⟨Z946,Z1958,Z2911,Z946⟩,⟨(R u21 Z1141 21),(R (R (R Z2195 u44 44) u59 59) u171 171),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u21 Z1141 21)⟩⟩,⟨⟨(R u79 Z335 79),(R u85 Z1493 85),Z2560,Z3868⟩,⟨(R u14 Z675 14),(R u36 Z1771 36),Z2802,Z4119⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1998 101),(R u121 Z2939 121),(R (R (R Z1015 u28 28) u52 52) u148 148)⟩,⟨Z1189,(R u37 Z2287 37),(R u112 Z3304 112),Z1189⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
