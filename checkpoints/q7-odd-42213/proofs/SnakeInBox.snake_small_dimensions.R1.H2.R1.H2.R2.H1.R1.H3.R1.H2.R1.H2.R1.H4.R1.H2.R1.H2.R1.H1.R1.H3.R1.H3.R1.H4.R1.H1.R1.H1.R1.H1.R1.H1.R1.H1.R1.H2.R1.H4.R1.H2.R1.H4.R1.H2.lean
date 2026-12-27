import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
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
private def s2731695 : Store4 := (node (node (node (node (node (lf 57349) (lf 15906250925) (lf 131955422773392) (lf 1139548160517701820)) (node (lf 95118293082253) (lf 101716973625493) (lf 1135028616763637916) (lf 3195211)) (node (lf 100065692762246) (lf 4228341815) (lf 9076870068535266164902) (lf 1597603)) (node (lf 56627600613383) (lf 647235) (lf 62129722499121) (lf 16644595832))) (node (node (lf 1409359877) (lf 11745419407) (lf 14832672917) (lf 2089201)) (node (lf 7674638256168252850316) (lf 105015642742935) (lf 140202699579599) (lf 3342701)) (node (lf 6936696433977169445004) (lf 1564849) (lf 893035) (lf 17046683683)) (node (lf 8486285992611741450374) (lf 6241755205) (lf 679987) (lf 136354743648356))) (node (node (lf 1543577607) (lf 132503030849681) (lf 122609976533143) (lf 3277077)) (node (lf 7748434236364146507923) (lf 16711622825) (lf 59380406698052) (lf 13087408144)) (node (lf 1368227) (lf 1613893) (lf 110016382146554406048989228) (lf 117659824472116)) (node (lf 8560081976655523119240) (lf 6375989319) (lf 16712130743) (lf 17047576702))) (node (node (lf 13356032135) (lf 92484965266054652776169490) (lf 16846151899) (lf 3260721)) (node (lf 1237015) (lf 68723570745373) (lf 61029808365639) (lf 126454307012636)) (node (lf 99517145063557) (lf 98531217821735768159698950) (lf 69826438291535) (lf 131953610063926)) (node (lf 1433763) (lf 8781650092566125265038) (lf 8523833435) (lf 1433763)))) (node (node (node (lf 9518817198302440767492) (lf 15906349229) (lf 5839151123) (lf 69827176546366)) (node (lf 112711552835717) (lf 828761849185206420) (lf 778331) (lf 3342667)) (node (lf 180244) (lf 69823216672815) (lf 128108608659625) (lf 15302156388)) (node (lf 88859811084653856798556166) (lf 1794253) (lf 16175194349) (lf 17047249022))) (node (node (lf 2483200005) (lf 8781505959783715618958) (lf 120960373522580) (lf 139654890193136)) (node (lf 1543675923) (lf 9076626847213796245654) (lf 6308986960) (lf 3285391)) (node (lf 8117414155484147122316) (lf 1515697) (lf 1941739) (lf 11274838056)) (node (lf 26940786647049) (lf 14832771277) (lf 2023635) (lf 15772467302))) (node (node (lf 2617434119) (lf 11879686289) (lf 9076770979996205891734) (lf 3211559)) (node (lf 1946329093) (lf 8254906427) (lf 128108474425541) (lf 136349106503696)) (node (lf 29140078370853) (lf 15369609413) (lf 132507057823949) (lf 15772057652)) (node (lf 385069) (lf 7449731087) (lf 16577781975) (lf 138555109113976))) (node (node (lf 2751537157) (lf 12550856883) (lf 1810525) (lf 3178813)) (node (lf 188423) (lf 12685107357) (lf 60480052543558) (lf 136349911810076)) (node (lf 125905692565637) (lf 127008023044231) (lf 140203907735783) (lf 14362001475)) (node (lf 1925307) (lf 7583965263) (lf 16980598971) (lf 1925307)))) (node (node (node (lf 1597573) (lf 4228259887) (lf 1728659) (lf 17114783983)) (node (lf 5301739535) (lf 34638307581975) (lf 8523604047) (lf 3277149)) (node (lf 102814874558611) (lf 17114325179) (lf 136905372803301) (lf 1925155)) (node (lf 127005338443943) (lf 1925327) (lf 16175145169) (lf 15772336214))) (node (node (lf 11074084997) (lf 62125695672361) (lf 52232641470487) (lf 3227907)) (node (lf 5570224147) (lf 101717107974313) (lf 753744) (lf 3187075)) (node (lf 51678791516174) (lf 565315) (lf 1941613) (lf 11275165736)) (node (lf 26391030824968) (lf 15906480325) (lf 2056371) (lf 139653412798566))) (node (node (lf 10134560903) (lf 132503030800529) (lf 16644776150) (lf 3162411)) (node (lf 10182836931262867980292) (lf 16845889723) (lf 128108474179749) (lf 10940022812)) (node (lf 55528088969221) (lf 1630279) (lf 9298240007368016167084) (lf 139650057355316)) (node (lf 385059) (lf 16040730831) (lf 16712016089) (lf 385059))) (node (node (lf 2751602697) (lf 1482805) (lf 6241755165) (lf 3178821)) (node (lf 5838659591) (lf 12685058205) (lf 128108608413863) (lf 11275624488)) (node (lf 8412490009117514285188) (lf 5436399685) (lf 140203773452463) (lf 15435874371)) (node (lf 4094042157) (lf 925777) (lf 2072701) (lf 4094042157)))) (node (node (node (lf 1335443) (lf 7449600047) (lf 14832787653) (lf 9408965512754617893054)) (node (lf 360297316978098184) (lf 34088551759894) (lf 6376087639) (lf 3178861)) (node (lf 119859250946194) (lf 140200551866551) (lf 1117020816129425576) (lf 16107462768)) (node (lf 100617059360903) (lf 1679437) (lf 1007699) (lf 139652339056726))) (node (node (lf 11074183301) (lf 11879702697) (lf 51682885550102) (lf 3326211)) (node (lf 14161191059) (lf 136901614297257) (lf 8634112179769926238370) (lf 92368640737296)) (node (lf 319523) (lf 1614019) (lf 68727060930637) (lf 139649252048936)) (node (lf 128104984289445) (lf 1695823) (lf 1126035161941164210) (lf 16644923512))) (node (node (lf 11208351879) (lf 3959857203) (lf 6376087635) (lf 3326251)) (node (lf 99516339626117) (lf 68723570860085) (lf 1044961022799544484) (lf 10469531676)) (node (lf 88255274378863047984037892) (lf 5839052807) (lf 62129856897103) (lf 125356540198966)) (node (lf 1433773) (lf 13893165199) (lf 2056315) (lf 1433773))) (node (node (lf 79174032212100) (lf 29140413874196) (lf 14832853149) (lf 3162439)) (node (lf 5838921751) (lf 103915996946589) (lf 9076870068535266394310) (lf 12215148598)) (node (lf 30239724216359) (lf 5369282628) (lf 9372022478413690945710) (lf 1925315)) (node (lf 7315234853) (lf 132505178595473) (lf 68727664902204) (lf 7315234853))))) (node (node (node (node (lf 286727) (lf 12684992677) (lf 131955422757008) (lf 2089087)) (node (lf 112710479126669) (lf 103915996881045) (lf 1826911) (lf 3244363)) (node (lf 117657878806662) (lf 69823216705591) (lf 9076870067985174806694) (lf 14362001443)) (node (lf 56628540203047) (lf 12175328519692063703106) (lf 62129789829200) (lf 16912449603))) (node (node (lf 2483101701) (lf 16040452263) (lf 120960776290500) (lf 2072825)) (node (lf 7674638256168252850312) (lf 7010591510958326464662) (lf 122610177982670) (lf 3162479)) (node (lf 8117288054694580748428) (lf 1564833) (lf 909419) (lf 17046986878)) (node (lf 1384489) (lf 7315497029) (lf 67076786634802) (lf 138553766936676))) (node (node (lf 2617319431) (lf 11879686313) (lf 9076798002144061571270) (lf 3178789)) (node (lf 1220629) (lf 4228358203) (lf 59380406698020) (lf 117657408552976)) (node (lf 1466531) (lf 6778626117) (lf 110016824881924623630434348) (lf 125356405981236)) (node (lf 8560118005452542083208) (lf 7449731143) (lf 17114783975) (lf 136355548954736))) (node (node (lf 1122313) (lf 12282405043) (lf 14967070875) (lf 3326257)) (node (lf 188435) (lf 11658617006051033448476) (lf 61029808365607) (lf 10469859356)) (node (lf 125906229469349) (lf 127008023109831) (lf 69826438291503) (lf 136351656640566)) (node (lf 1532079) (lf 1712209) (lf 8523833403) (lf 1532079)))) (node (node (node (lf 1106053) (lf 8707709976289488437388) (lf 12470404365078690807826) (lf 69827176415294)) (node (lf 918828891648401540) (lf 846776247694688404) (lf 6376054863) (lf 3162451)) (node (lf 1476558856) (lf 8523341879) (lf 136905372803303) (lf 15435874339)) (node (lf 88859811120685952352403462) (lf 1925325) (lf 132507192107185) (lf 125358687682646))) (node (node (lf 4630683653) (lf 1450033) (lf 120960776175764) (lf 3162371)) (node (lf 1812111379) (lf 9076653869361651826838) (lf 6308986960) (lf 3309935)) (node (lf 8117414157133615890572) (lf 1515681) (lf 1958123) (lf 13087604776)) (node (lf 26391030841380) (lf 15906513101) (lf 2023603) (lf 131956831289446))) (node (node (lf 4764917767) (lf 16174686381) (lf 9076798002144061472918) (lf 3227943)) (node (lf 3557007381) (lf 12819341499) (lf 128108474425509) (lf 138548129792016)) (node (lf 55528357437477) (lf 13758931077) (lf 132507057823917) (lf 131953475846196)) (node (lf 368675) (lf 4058707078566841466894) (lf 16577781943) (lf 139654620758136))) (node (node (lf 73733) (lf 12282388627) (lf 8389369947) (lf 3309885)) (node (lf 450583) (lf 103916399665309) (lf 60480052543526) (lf 138548935098396)) (node (lf 125906229436549) (lf 963883583311200390) (lf 132507192058063) (lf 14362894422)) (node (lf 1053944579064430754) (lf 5436465169) (lf 17114816731) (lf 1053944579064430754)))) (node (node (node (lf 1204359) (lf 7449485359) (lf 14698602707) (lf 17114718431)) (node (lf 113811198713999) (lf 34088551858214) (lf 778319) (lf 3293533)) (node (lf 120407060603027) (lf 12819292335) (lf 132506789388457) (lf 1335403)) (node (lf 100616656707719) (lf 1794243) (lf 16175145137) (lf 131955757547606))) (node (node (lf 13221568645) (lf 62125695639569) (lf 51682885648454) (lf 3252619)) (node (lf 10134659219) (lf 136901614297269) (lf 1859683) (lf 3219847)) (node (lf 10805813393) (lf 581699) (lf 68727060930661) (lf 15771959336)) (node (lf 97318121824421) (lf 13758931085) (lf 1859795) (lf 16107044971))) (node (node (lf 11208302727) (lf 16174686353) (lf 1794139) (lf 3195179)) (node (lf 99516339626131) (lf 12550824091) (lf 130307497435301) (lf 92369446043676)) (node (lf 55528894341157) (lf 5839118407) (lf 9298240007368015970476) (lf 12214362166)) (node (lf 876591) (lf 14027448463) (lf 16712016057) (lf 876591))) (node (node (lf 335881) (lf 33538661720085) (lf 8389369885) (lf 3227973)) (node (lf 5838921751) (lf 16980091061) (lf 127008828350631) (lf 12080021539)) (node (lf 8412526037914533249156) (lf 4765294601) (lf 131407143362735) (lf 15436636262)) (node (lf 3288702989) (lf 663569) (lf 68727732019293) (lf 3288702989)))) (node (node (node (lf 1597587) (lf 12819243183) (lf 14161584277) (lf 2089213)) (node (lf 6493974569610265067656) (lf 101717107957927) (lf 69825364418639) (lf 3195245)) (node (lf 1286173) (lf 140200551833775) (lf 1117024664621465768) (lf 16644333688)) (node (lf 127005875364007) (lf 5436448837) (lf 1007667) (lf 15301697636))) (node (node (lf 13221666949) (lf 97318524493969) (lf 135804653084887) (lf 3350935)) (node (lf 10403111059) (lf 12416622761) (lf 1876069) (lf 98965710602256)) (node (lf 417827) (lf 1630403) (lf 68727060930605) (lf 100067638165556)) (node (lf 101716168319113) (lf 5436465223) (lf 17114800375) (lf 16912449643))) (node (node (lf 13355835527) (lf 3557187603) (lf 14967087323) (lf 3178801)) (node (lf 10537312389) (lf 68723570860061) (lf 1062975421309026468) (lf 13087506460)) (node (lf 99517413531813) (lf 6912794631) (lf 62129856897071) (lf 126456051843126)) (node (lf 1417379) (lf 16040845519) (lf 8523849851) (lf 1417379))) (node (node (lf 92368171745412) (lf 32988905898004) (lf 139103053766813) (lf 3211591)) (node (lf 47832446984199) (lf 139100905971869) (lf 9076870068535266394278) (lf 548899)) (node (lf 56628003282983) (lf 4698177544) (lf 1974385) (lf 16107044931)) (node (lf 7315365933) (lf 132505178579089) (lf 68727664771132) (lf 7315365933))))) (node (node (node (node (lf 548871) (lf 11611185293) (lf 1728595) (lf 69826438225983)) (node (lf 95118293049477) (lf 846777897163571364) (lf 6376087639) (lf 3260747)) (node (lf 1543675913) (lf 8523341883) (lf 132506789404901) (lf 14362632278)) (node (lf 56628540137479) (lf 1695949) (lf 62129789599792) (lf 16913031292))) (node (node (lf 4630585349) (lf 16040583343) (lf 120960776290452) (lf 2072817)) (node (lf 7674638256168252833928) (lf 9076653869361651925158) (lf 139652943790286) (lf 3211631)) (node (lf 8117414157133615939732) (lf 1548473) (lf 876643) (lf 98967321215016)) (node (lf 22542605918217) (lf 7315628109) (lf 2056439) (lf 139653278580836))) (node (node (lf 4764803079) (lf 97318390276241) (lf 8191327264458147414166) (lf 3227941)) (node (lf 1946329107) (lf 8254890043) (lf 55531914428452) (lf 15771762704)) (node (lf 1859747) (lf 6778560517) (lf 110016824868412175078228012) (lf 126455917625396)) (node (lf 8560118009301034123400) (lf 5302181903) (lf 17114783959) (lf 138554572243056))) (node (node (lf 2751537159) (lf 12550840499) (lf 16846119067) (lf 3227955)) (node (lf 3691175955) (lf 11658900734477227884572) (lf 56631493189671) (lf 15771861020)) (node (lf 125905424130181) (lf 118211393151111) (lf 110620845065368920025317422) (lf 138550679928886)) (node (lf 1925295) (lf 663631) (lf 17114833147) (lf 1925295)))) (node (node (node (lf 1204357) (lf 1433647) (lf 1761491) (lf 69826371108926)) (node (lf 918828892453707908) (lf 846777897163456660) (lf 8523604055) (lf 3227987)) (node (lf 180232) (lf 8523341871) (lf 132506789404841) (lf 15436374118)) (node (lf 100617059377319) (lf 1695939) (lf 16175194321) (lf 126458199326806))) (node (node (lf 4630814725) (lf 26941189333009) (lf 1761367) (lf 3187075)) (node (lf 3422724115) (lf 9076653868811560468630) (lf 770140) (lf 3342703)) (node (lf 6375858203) (lf 855787295642878112) (lf 1925347) (lf 117659019165736)) (node (lf 22542538801160) (lf 14027432077) (lf 2056419) (lf 136354877866086))) (node (node (lf 4765048839) (lf 11879653521) (lf 9076798001593970114710) (lf 3309863)) (node (lf 3556941829) (lf 12685107355) (lf 130307497681093) (lf 139647641436176)) (node (lf 29139809902597) (lf 15369543813) (lf 139104127590605) (lf 136351522422836)) (node (lf 483373) (lf 14027448519) (lf 16577650871) (lf 139654889193596))) (node (node (lf 2751602697) (lf 12550824083) (lf 6241869853) (lf 3326269)) (node (lf 712727) (lf 139100906021021) (lf 56631426072614) (lf 139648446742556)) (node (lf 6641602578041397330052) (lf 1035941177349128326) (lf 132507192058031) (lf 15301640259)) (node (lf 1417261) (lf 663629) (lf 17114816699) (lf 1417261)))) (node (node (node (lf 1335431) (lf 4228243495) (lf 14430134419) (lf 17114718399)) (node (lf 113261375774854) (lf 34088551858198) (lf 1040479) (lf 3342685)) (node (lf 120409073885339) (lf 17114325175) (lf 136904835899561) (lf 1925283)) (node (lf 127005875314855) (lf 1925339) (lf 8892402629997261095088) (lf 136353804124246))) (node (node (lf 11074117765) (lf 11215841098488869093392) (lf 51682885648406) (lf 3260675)) (node (lf 10403094675) (lf 12416639145) (lf 6913040483) (lf 9663963152)) (node (lf 1335331) (lf 680003) (lf 62129722662989) (lf 131952670539816)) (node (lf 128104447402149) (lf 15906611405) (lf 1859763) (lf 16108052592))) (node (node (lf 13355786375) (lf 1466419) (lf 6376104027) (lf 3244331)) (node (lf 10537312403) (lf 16845856923) (lf 1062977070778040516) (lf 98966515908636)) (node (lf 55528894275589) (lf 6912860231) (lf 1957999) (lf 13087719478)) (node (lf 483363) (lf 14966972615) (lf 16711884985) (lf 483363))) (node (node (lf 92918464454791) (lf 32988906012708) (lf 68725718491165) (lf 3293509)) (node (lf 47832446984211) (lf 12684992669) (lf 131407143297191) (lf 12080930868)) (node (lf 8412526040113556504708) (lf 5436399625) (lf 8855513644349823500462) (lf 1925187)) (node (lf 7315267629) (lf 7583965201) (lf 68726792364093) (lf 7315267629)))) (node (node (node (lf 873787397950718084) (lf 16040468655) (lf 14832836805) (lf 17114800369)) (node (lf 7674566190327676371080) (lf 101717107859607) (lf 8523604055) (lf 3244397)) (node (lf 51131384569877) (lf 1564861) (lf 1117024664621449384) (lf 16912449571)) (node (lf 127005875298439) (lf 6241787981) (lf 811091) (lf 15772450916))) (node (node (lf 13221798021) (lf 11879702673) (lf 119311441649815) (lf 3260685)) (node (lf 12013723795) (lf 16711622837) (lf 59930162520101) (lf 100065222246416)) (node (lf 811043) (lf 1728707) (lf 68726792429645) (lf 12080144436)) (node (lf 6789194545579406164104) (lf 6376005711) (lf 16712130791) (lf 16913358972))) (node (node (lf 11208417415) (lf 3959873587) (lf 16846135515) (lf 3211569)) (node (lf 12147990677) (lf 68723570810925) (lf 1062977070777794724) (lf 117658213859356)) (node (lf 95119098552453) (lf 56630687948871) (lf 69826572574799) (lf 12214689846)) (node (lf 1532077) (lf 14966972559) (lf 8389615707) (lf 1532077))) (node (node (lf 9887797121271134789636) (lf 103915996995749) (lf 14832738461) (lf 3227975)) (node (lf 118209782145171) (lf 139100905906333) (lf 8781695141208057757862) (lf 1597475)) (node (lf 30239321546759) (lf 5369282568) (lf 62129856946225) (lf 16107724912)) (node (lf 11879686309) (lf 131955422773452) (lf 68726725247036) (lf 11879686309))))) (node (node (node (node (lf 286739) (lf 15906218149) (lf 6107619411) (lf 69827176546398)) (node (lf 112710479093893) (lf 846777897163571348) (lf 8523604059) (lf 3293515)) (node (lf 1476558856) (lf 4228309039) (lf 136904835916005) (lf 15301640227)) (node (lf 88858040197222780681601030) (lf 1679555) (lf 62129655382064) (lf 17046683715))) (node (node (lf 1409392645) (lf 16040452239) (lf 118761350267028) (lf 2040049)) (node (lf 1204243) (lf 9076653869361651925142) (lf 6376104017) (lf 3244399)) (node (lf 8117414157133615939724) (lf 1548465) (lf 1007723) (lf 100066832859176)) (node (lf 26940786663433) (lf 14027432133) (lf 2023651) (lf 15435915366))) (node (node (lf 1543626759) (lf 132503030833321) (lf 9076798002144061571222) (lf 3309861)) (node (lf 3556941843) (lf 4228341811) (lf 59380406452260) (lf 131951059927056)) (node (lf 1351717) (lf 11953940561512599404548) (lf 139104396091621) (lf 12080472116)) (node (lf 8560118009301034107016) (lf 7449862223) (lf 17114783927) (lf 139654083887216))) (node (node (lf 73735) (lf 12148170899) (lf 9224371956933029675162) (lf 3277107)) (node (lf 5838659603) (lf 12685107381) (lf 61029808136231) (lf 131951865233436)) (node (lf 125906229502117) (lf 127007486173319) (lf 110621361578709332567638062) (lf 139650191573046)) (node (lf 1532067) (lf 7583965263) (lf 16980599003) (lf 1532067)))) (node (node (node (lf 1335429) (lf 3288719399) (lf 1794259) (lf 17114816751)) (node (lf 1171471) (lf 1499191) (lf 778327) (lf 3277139)) (node (lf 163848) (lf 12819325111) (lf 136904835915945) (lf 876579)) (node (lf 96218610196615) (lf 1794255) (lf 16175194289) (lf 14362173526))) (node (node (lf 10000343173) (lf 62125695688745) (lf 52232641470535) (lf 3195139)) (node (lf 5570207763) (lf 12416639157) (lf 770128) (lf 3252619)) (node (lf 6375858199) (lf 1597507) (lf 2056427) (lf 125355600674856)) (node (lf 26391030841352) (lf 14832738501) (lf 2056403) (lf 138553901154406))) (node (node (lf 9597689991) (lf 16174686377) (lf 16711885015) (lf 3326247)) (node (lf 29139004465157) (lf 16845873339) (lf 125909316706469) (lf 10469269532)) (node (lf 55528894308389) (lf 1026932878448541828) (lf 130307497500845) (lf 138550545711156)) (node (lf 876589) (lf 14966989007) (lf 2039929) (lf 876589))) (node (node (lf 139273) (lf 6863008549520194945170) (lf 8389369933) (lf 3350935)) (node (lf 3691175943) (lf 12685058221) (lf 60480052314150) (lf 11274616867)) (node (lf 8412526040113757855906) (lf 1035945575395639430) (lf 140203773452495) (lf 15302418532)) (node (lf 3288703013) (lf 7583965261) (lf 9372081034554964132026) (lf 3288703013)))) (node (node (node (lf 1597575) (lf 7449468967) (lf 14698569875) (lf 140204578824383)) (node (lf 1187857) (lf 30239925518358) (lf 69825364451415) (lf 3318163)) (node (lf 119859250954395) (lf 17114325167) (lf 1117024664621465828) (lf 16107044899)) (node (lf 127004935774343) (lf 1053962173398220994) (lf 1007715) (lf 138552827412566))) (node (node (lf 13221601413) (lf 11216124826914795126800) (lf 47834259308566) (lf 3293443)) (node (lf 12013707411) (lf 16711622839) (lf 15504023779) (lf 10939924496)) (node (lf 303139) (lf 811075) (lf 62129722662957) (lf 138549740404776)) (node (lf 128104984289447) (lf 8707854109071898083468) (lf 1728691) (lf 16643981419))) (node (node (lf 10134610055) (lf 3691421747) (lf 6241869907) (lf 3309867)) (node (lf 12147925139) (lf 1548349) (lf 1062977070778040484) (lf 100066027552796)) (node (lf 88253503491431971867082756) (lf 6912925767) (lf 69826572574823) (lf 117659958689846)) (node (lf 10994736881380318609442) (lf 16040714439) (lf 1121531562716496056) (lf 10994736881380318609442))) (node (node (lf 92918464454789) (lf 32988906012692) (lf 12839492372788972978204) (lf 3342661)) (node (lf 3691175943) (lf 16980091037) (lf 135805189808295) (lf 12214255651)) (node (lf 1368103) (lf 5436383241) (lf 9372026984762365821102) (lf 1597547)) (node (lf 4094009381) (lf 7583965201) (lf 68727664902236) (lf 4094009381)))) (node (node (node (lf 1089541) (lf 12819226791) (lf 14564237461) (lf 2089209)) (node (lf 7674638247921714299016) (lf 100617327796375) (lf 140202699612375) (lf 3309933)) (node (lf 414364153013288972) (lf 1564857) (lf 1925227) (lf 16912769148)) (node (lf 6715398561535624495238) (lf 7315529805) (lf 811059) (lf 131956697071716))) (node (node (lf 1105927) (lf 16174686383) (lf 135804250415255) (lf 3178773)) (node (lf 12013756563) (lf 136901614280873) (lf 59930162274341) (lf 9664225296)) (node (lf 1351843) (lf 1859779) (lf 68726792429613) (lf 13087703092)) (node (lf 8560118009301034123428) (lf 7449747535) (lf 16712130775) (lf 17046683755))) (node (node (lf 13355901063) (lf 3691405331) (lf 14832853147) (lf 3244337)) (node (lf 12147925125) (lf 68723570810909) (lf 1892455) (lf 125354795368476)) (node (lf 125905692598437) (lf 56630687883271) (lf 69826572574767) (lf 15772074038)) (node (lf 1925293) (lf 16040714383) (lf 8389615675) (lf 1925293))) (node (node (lf 86321394720901) (lf 99517816152213) (lf 16980353181) (lf 3162443)) (node (lf 118209782145159) (lf 1564735) (lf 9076843046387410583718) (lf 1335363)) (node (lf 56628540153895) (lf 5369266184) (lf 62129856716849) (lf 16643981379)) (node (lf 12685025453) (lf 114912791199888) (lf 16980484317) (lf 12685025453))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xaaa3e7c3570865 0xa9a151c2a30b56 0x58414642ab84c6 0x176c30540d981b2) (w 0x7aa3e9c30b0fa3 0x182a188c311062e 0xecc04547d58b32 0x1f5e24784388117)) (q (w 0x1f66276859f052d 0x1f4a3edc3570871 0x5e414947dd892a 0x19540ac81d70612) (w 0x18c431686330c86 0x13ea3efc0090c56 0x18223f0c5ab0b6a 0xb3408c47e38aae))) (q (q (w 0x432166c1230256 0x166c14a47e580de 0x10d23f4c60b0fcf 0x35400e47eb8b42) (w 0x1fb621184250076 0x3e43f7c2570529 0x111c2e4836c8fe3 0x176c2fd47f3888a)) (q (w 0x11142d4844a8feb 0x112e07687d6888b 0x1d2c3a785470e85 0x1fde25a84e88b53) (w 0x1fe630f86230f99 0x1f2a3fdc6b30d01 0x1ff63fc87c90c36 0x10cc3ffc5990c0d)))) (q (q (q (w 0x58c3ce81ea9003 0x7aa401c13f02b6 0x90c0f5480582b6 0x202612b8278900f) (w 0x202e23485310c01 0xe0c32b86970d0d 0x64c154480d83ae 0x20461338286901f)) (q (w 0x35c00e481381ae 0xf141e48800902b 0xf2617f82a6878b 0x19660eb863b0cb1) (w 0xa9a400c5c7054d 0x167c262481784d6 0x206e23f84249033 0x207623c847d072d))) (q (q (w 0x7240fc1fd03d5 0x14023c0c71b0f02 0xa8a410c1950b96 0xc640f54823831a) (w 0x209e2f0860a904b 0x183232bc65703ad 0xf5c2bc48298aae 0x116c1d783969057)) (q (w 0x105c0898466905b 0x90c0ad81c6905f 0x20ce3ea84349063 0x1be441ac5cd0551) (w 0x9ba41bc1410286 0xb0415e819f03c6 0xb7c2fd48398282 0x20743f6483b88e6))))) (q (q (q (q (w 0x207612b82768fdb 0x109240ac0df1029 0x17ea416c427105a 0x20b43f9483d8bb2) (w 0x21060a78274907f 0x175a421c59b0bf5 0x12342194845857a 0x21261f884ae908f)) (q (w 0x2cc00e484b891a 0x108c21284470076 0x2136206845d08c2 0x20e405e80b7107d) (w 0x17ba14dc40d0536 0x5040cf861f03c6 0xe0c3fd86a49073 0x1fb241fc5650ff7))) (q (q (w 0x50419d836b081a 0xd041bc484f80c2 0x214e12b829290a3 0x2432a86af0c61) (w 0x1364103855290ab 0x11a4214485789aa 0x2016402828890b3 0x161a42dc34d10ad)) (q (w 0xfc41bc485d8a66 0x218612b827490bf 0xa22431c5970985 0x9940f5486584c6) (w 0x21a6041809c90cf 0xbb617682fd03d5 0x18e217ec14f0989 0x99c06046398c76)))) (q (q (q (w 0x21ae13485b88c77 0x7aa069c0d31021 0x179c2dc481184d2 0x21be1f884b090db) (w 0xdf2438c5ed03d5 0xdf2439c07307e2 0xd44439487580e6 0x21e6079843890ef)) (q (w 0x3cc43dc257052d 0x21fe246887890fb 0x3b408648818ec2 0x1cd4442c0731107) (w 0x2226070810c910f 0x18c631986310011 0x17da319c07306f5 0xf8c2ca488b8746))) (q (q (w 0x66c40882a6911b 0x98c14248118282 0x2246133801c911f 0x7aa06cc28701b2) (w 0x21540eb48938322 0x2256159886490ab 0x136244bc3f30961 0x16e244cc1470682)) (q (w 0x75a44dc5ed04da 0x167c14946558caa 0x227e2cb84c0913b 0x7aa341c6830705) (w 0xbac0f548a185ce 0x36615f80d905f2 0xa3414381611121 0x16c4167880485d7)))))) (q (q (q (q (q (w 0xe414348058a5e 0x228e10182869123 0x223a05fc0bf04dd 0x1bc35c48a58566) (w 0xacc15546b980e6 0x22a60758298914f 0x22455c59b0c15 0x22a2315c62d0c56)) (q (w 0xb5c196462d8616 0x22be0798436915b 0x21c2458c0e10871 0x120c25648718a5e) (w 0x50406c819e9167 0x187c3ee879881b3 0x22de077810c916b 0xdaa45cc0c30211))) (q (q (w 0x33408748bb8676 0x22fe4248760917b 0x99c21480330039 0x7fc14481c70b6e) (w 0x230640a82eb02b6 0x16e40b084110039 0x230443388150512 0xe3c1c880d90902)) (q (w 0x2014227836b070a 0x64415f82eb0bae 0x13cc27885bd032a 0xcec0a08061102a) (w 0xbae1a8844a81b3 0x16f42eb844f0e5a 0x219e31180d909e2 0x230621b85a1052d)))) (q (q (q (w 0xaf443348c381e6 0x23161a684d890cf 0x402463c8770f89 0xe5c22e85b904ce) (w 0x10942138447075e 0xd8c227840d105a 0x18440a84f30b7a 0x7940cd833b0282)) (q (w 0xbac45a8756905b 0x66c4168627118e 0x432416c8670c46 0xe44450486780e6) (w 0xa1c101844f06d6 0xacc13188950bae 0x205406c882d033e 0x1840a085bd0676))) (q (q (w 0x6b206cc62309e2 0x21cc3734203829e 0x67c0f287ed0da6 0xd4419d82c10c4e) (w 0x1f123f6c0610282 0xb04313873710e6 0x1fb61a887ed1076 0xa6c2dc884d1071)) (q (w 0x113c3f6482d8582 0x1ef414d47ed881a 0x1fb42ec85db0b72 0xd8c227840d0bae) (w 0x13c403085bd0676 0x1d9214dc62309e6 0x22ea3f6c79710fe 0x1f743f6483980c2))))) (q (q (q (q (w 0x1fb61a886230536 0xa6c3f682eb0ead 0x88611080948537 0xbae41c844f109d) (w 0xa6c3f6c61f0ecd 0x213646187989073 0x213e06582df04ed 0xd8c426489584ae)) (q (w 0xd4444a86ed05d6 0x187c3fc87c102ee 0x1cb214dc29b1072 0x4223fcc8730fae) (w 0xd443fc4839818e 0x3b4439872c8ff3 0x1e4a3fcc3510ff2 0x20ea3fcc7f9110e))) (q (q (w 0x113c3fc484d8bb6 0x16f431382b70bae 0x1fe614d819509e2 0x1f4245ac073021d) (w 0x30c21448c7892a 0x1cc10148c984ee 0x1cb424687389197 0x104413585b8919b)) (q (w 0x189c439874a919f 0x3641a887f90e4a 0x1cec07987d691a3 0x23440ca829b0e82) (w 0xa6e1b180d906a2 0x103414e88b30fe5 0x18419d836b089e 0xbac36a8473105a)))) (q (q (q (w 0x175c3fc874f0e92 0x5041b5840d089e 0x36431184f30676 0x16f403084f10536) (w 0x26c1d683fc81b3 0x14cc2fb429b8146 0xb5416985b885d7 0xdae17788a085ab)) (q (w 0x11cc25444f3850e 0x1fce2af86068faf 0x130a3fcc073035d 0x228613c882d8b3e) (w 0x40a468c44f0bad 0x10e2469c019002a 0x13a246ac357093a 0x236621b88d78b3a))) (q (q (w 0x13fa46dc5570c0d 0x23762de8507096e 0x4a246fc57103d5 0x774044811905ea) (w 0x98c44888a48113 0x3f420a84489123 0x103422448a58b9a 0x238e07e878091c3)) (q (w 0xdaa083c0e1020d 0xa1a472c2f30f7a 0xbd40f548e78186 0xd0426d48e985d2) (w 0x23b625a84ea91d7 0x23be02f80610551 0x2032478c3d70aed 0x13b2479c5610ac6))))))) (q (q (q (q (q (q (w 0xcec40a48f58b3a 0x23de25b84fa902b 0x13aa47cc55711d9 0x12743e948fb8aae) (w 0x23f62ed86068fa7 0x140a47fc5330bf1 0xbfc3e8490186a2 0x241624e87cc9207)) (q (w 0x13c415449078f2e 0x38415449098892 0x141c2eb490b82ee 0xfd41bf490d8b7a) (w 0x244647a8436921f 0x244e2e383150549 0x1f4248ac3410989 0xd5c3c94917893a))) (q (q (w 0x207e10d881e9233 0xa1248dc05509fd 0x16d4144491d8b6a 0x18e631c8008923f) (w 0x17da490c5c309f5 0x172427f49238bb6 0xaa2492c4b70a0a 0xd5c21b4927833a)) (q (w 0x209618d88249253 0xa92495c16b0511 0x87c154492d8446 0x7ac10fc2630556) (w 0xa22497c5a50bd2 0xbfc15148a39146 0xbfc152493182ee 0x24d625a84ec9267)))) (q (q (q (w 0x1764300493786ae 0xc542e382aa9273 0x24f602e82a49277 0x182249fc4b709f1) (w 0x8140b849418bb6 0xdc0454035806a 0x16602c82208117 0x9ba01ac13f0069)) (q (w 0x14bc2f742218286 0x15e6295857884df 0xdb22bac52b0ae9 0xcfc25c436d8676) (w 0xd3e19c834e8973 0x6820cfc141033d 0xcec1b741a18282 0x15de295857686df))) (q (q (w 0x15422a9c5290aa5 0x4fc0b845518a52 0x5b609f816c82e3 0x5d20b9c13f02e5) (w 0x4fc0b74175827e 0x17be295882a82df 0x2fa415c5c1114d 0x16fc46840bf85a6)) (q (w 0x229e157893a85a7 0x23c240fc13f103d 0x14842a248d18a56 0x150e29085428a8b) (w 0x61a2a0c5210a81 0x4e40c541878272 0x62609c81888317 0x102a130c13b04c1))))) (q (q (q (q (w 0xcc41a3440b866a 0xd861998360868f 0x159a0abc13702ad 0x148c2b245678a46) (w 0x56609b81588acb 0x2242418c2bb1061 0x172c40848918566 0xf1624d83c49023)) (q (w 0x222478c4730959 0x148c47940898712 0x1f7e09b87de91e7 0x2231bc6370011) (w 0x18d4004462f8c5e 0x18d632881d68013 0x9820ebc65303ad 0x199c13046518cca))) (q (q (w 0x194e33f838284c3 0xe0a332c6810705 0x1a1c1c146678d0a 0xe0e34483828cff) (w 0x102a340c68d0815 0x1a2c20546858d1e 0x19e635886788817 0x18d2343c6b10d45)) (q (w 0x1ac432946358d62 0x102e358840a8ca7 0x18ba344c6b30d35 0x1acc0eb462f8d66) (w 0x1996359866483af 0x192a322c6af0c89 0x1abc339464b8d5e 0x19f6357867c8ce7)))) (q (q (q (w 0x1a02328c6af0ca1 0x1aa431e46818d5e 0x198635486608c7b 0x199a004c6a90011) (w 0x1a5c33a46678d52 0x1a2e34b86928ceb 0x19fa31bc6970c6d 0x19bc327467f8d2e)) (q (w 0x19b6337866c8c9f 0x72331c66f0cc5 0xe3400e466f8ef2 0xcf619e801c871b) (w 0x7219cc3390039 0x1ddc00e468d8dfa 0xcbe197801c8d1f 0x7219dc33b0039))) (q (q (w 0xe1c00e433f867e 0xe4e1c9801c870f 0x72349c72b0039 0x1e1400e46978ede) (w 0x1a8e3c4801c8d37 0x72354c77d0039 0x1d5400e46af8ed6 0x1ace3b9801c8d63)) (q (w 0x7237ec73f0039 0x1b6c00e46c18d82 0x6e00d8396803b 0xe5a36dc701072d) (w 0x5c1cb40118022 0xe5e38a86da802f 0x12e2337c7150cdd 0x50c05f44b9828a)))))) (q (q (q (q (q (w 0x1a3609a868c817f 0xcba347c7130d1d 0x51419f432f8dfe 0x1a4e3788692867f) (w 0x1a6a34bc7090d2d 0x1c8c351469b8e3e 0x1aa638c86a88d47 0x1ac2357c7050d5d)) (q (w 0x1c3435946b18df2 0x1b6e37a86fc8d67 0x7235bc6b70d81 0x2044151401d8da2) (w 0x22600680888d83 0x131a368c14f1141 0x206413a46fd829e 0x6c3c04701829e))) (q (q (w 0x1c263dc8011002e 0x654395c5cb09fd 0x1d561a084268e7f 0x14840fa83a31019) (w 0x18c21d1c4c3098a 0x10d421c840906b2 0x1dbe0b082888ed7 0x70c1528319103d)) (q (w 0x15a428687e1038a 0x13ea18cc1950b8e 0xd042144773832a 0x23fc2cd88408eef) (w 0x1df601c82848ef3 0x1e1626185970bed 0x12c23c4c3f106fd 0x51c26247b987de)))) (q (q (q (w 0x2106241844c9023 0x21560bd818110a9 0x8f6124823d03d5 0x18c2124c0630149) (w 0x121c41348a181ca 0xfa41f78382904f 0x250e2f086069277 0x250a4a2c5350b05)) (q (w 0x250e2bf893b090e 0x24ec30485e30cb1 0x43a4a3c8270afe 0x5fc47649498192) (w 0x12c440585869297 0x253624484ac9017 0x253e0868291035d 0x6aa124c2490219))) (q (q (w 0x15124a8c139026e 0xa522a2c67f0d3e 0x12b24a9c0e504be 0x242c0844955890e) (w 0xabc447490b8356 0x25662d0829492af 0x3bc4adc0090c81 0x6c44a9802901a2)) (q (w 0x1cc4a7810f021a 0x25562368954929f 0x1cc4aec0eb0219 0x25861a084c692bf) (w 0xa1c0a380c31215 0x1d9c485c2af111e 0x12bc2d285b1092a 0x98c485480b9016))))) (q (q (q (q (w 0xfc4405490b8b9a 0xd3a405c61b12be 0x3140844963807a 0x37c197496581ca) (w 0x1cc0d8496781ae 0x25ae06e842492d3 0x13a24b6c0df0849 0x161a4b7c4b50aae)) (q (w 0xfc41bf81b1097e 0xbcc405497180e6 0x25ce03f80a49017 0xa5a4bac59b0525) (w 0x5c351497782fa 0x160a4bcc7c10022 0xc14305497b8a62 0x25fe074810c92fb))) (q (q (w 0x4dc09e84c30e0d 0x228607788a09303 0x251c30382c90cb1 0xb26257857f1286) (w 0xd042bfc0c310b1 0xfc41bf810f0962 0x99c2dc494380e6 0xb2624a82c8928f)) (q (w 0x250a4c1c0ff0d45 0x3ac14a4943881a 0x261e30d8798930b 0x1c0c3b4878f0592) (w 0x202c118822f1286 0x202e29984c08593 0xcc419b876d0f06 0x262e2ed88fe9313)))) (q (q (q (w 0x18d4171c66905c5 0x196449d498d858a 0x17dc25885dd058a 0xc5431442c58bfa) (w 0xc5430c498f865a 0x17dc293898c9323 0xdc1a7498d8bfa 0x37409584290766)) (q (w 0x265629385f69327 0x160425842c5858a 0x177c2fd42c5858a 0x186216dc2db132f) (w 0x16dc4c949998b8a 0xd609580350516 0x1b7406e82f10266 0x1b0c162846908e6))) (q (q (w 0x68c119822f0462 0x1e2c3cb89710e06 0x8be16489891286 0x1e22118c0ff11c5) (w 0x84c304423380e6 0x84c30642c58422 0x74c11b42c98422 0x30c08741cf839e)) (q (w 0x43402481ac83a7 0x1a2432e46c380ca 0x7d41cf82370a86 0x194c34c85428d13) (w 0x25d416248e38a42 0x181a4a1c211041e 0x18d432d49718aca 0xac2634975846e)))))))) (q (q (q (q (q (q (q (w 0x97418182929327 0x98c15782869337 0x4340d38296933b 0x2686015810e933f) (w 0x22d24d1c6250ec1 0x268c4ce89a58186 0xcc431949a785e6 0x257c4d349a98666)) (q (w 0x26ae29284c2934f 0x194616386510ca9 0x18224d3c22f134d 0x3f434d49ad8aca) (w 0x18843e649af81fe 0x269c3e284951363 0xe0a4d3c22f095a 0x83c14c49b38cc6))) (q (q (w 0x14844ca49b58422 0x159425a85a2932b 0x4e409b81ac936f 0x14fc0f885fc9373) (w 0x26a424486649377 0x19742ef85f70a7a 0x26ec4ca823712ea 0x18c24ddc4b1077a)) (q (w 0x6b407180e902a2 0x26f63418073021a 0x26fe3bd86210f0d 0xef44ca84891379) (w 0x17da4dec4b1137e 0x26fe29e839b113e 0x26fc4dd820f1379 0x1cc4dc49bb8962)))) (q (q (q (w 0x168a4ddc9bb137b 0x256c06844bd897a 0x12541f989ba92b7 0x12b44d3822f0962) (w 0x26ee02584ec934f 0xa324e0c4b50985 0x20de157883711ca 0x270e1e083c709d1)) (q (w 0x1baa4d0c0691341 0x26724e2c2f305e2 0x1244dd49c785e6 0x167c34484c29377) (w 0x4344cf89b50352 0x74434489809393 0x272e25a84c083a3 0x62c4e6c0730359))) (q (q (w 0x264e0a88992939f 0x223a4e8c3e50d05 0x1eec4e9c2af05e6 0x384061883693ab) (w 0x1f3241bc10d021e 0x1d924ebc9d3114e 0xe9447149d99346 0xe8e1d184c3039a)) (q (w 0x18c434880c508ed 0x1dea471c6830cce 0x102a4edc7830c4a 0xaaa205c457015e) (w 0xabc15242ab855e 0x19441df89b693bb 0x1a1c205860b0c0e 0x43c32d85e30152))))) (q (q (q (q (w 0x275411b8975021a 0x9c40a381ef0352 0x193c4e7440b8592 0x181c1df85650d5a) (w 0x1b0c4e084c30b2e 0xb2434481d10816 0xabc10f440b895e 0x43407085cd106e)) (q (w 0x165c1d1465180da 0xab417f88270c16 0x19440a381ad02ee 0xfac08689b901c2) (w 0xb24257840b00da 0x27642e68263092a 0xe8e11789db134e 0x197407780e50c5d))) (q (q (w 0x6a40a88237021a 0x1592205c13703de 0x18c430386a7077e 0x1b0c07285971342) (w 0x27244e084c3098e 0x250c34481d10816 0xe8c24a84af07e6 0x181a0e8c22f13b6)) (q (w 0x1efa1d1c5270a46 0x19463dd840b8c36 0x197630d86250f8d 0x197632e89b10f89) (w 0x1972344c3a50981 0x1c820e8c22f03a2 0x12d44dd48378c36 0x26de20684289363)))) (q (q (q (w 0x26425383eb12e1 0x18f4330807d046e 0x26c431f86410d0e 0x2a44ad80d1008e) (w 0x6a40a8810d021e 0xb14239846f03de 0xc143e846878bb6 0x192433281d70922)) (q (w 0x14840fa84b50316 0x256c4d08993098a 0x6b4086810f0152 0x25c636185db058a) (w 0x124425783bf0c0d 0x26ae29089aa9327 0x26e629f81f10bf1 0x25c40bf82911359))) (q (q (w 0x8dc03681ad021a 0x194c332865b0d4a 0x9c434389ab1326 0xb14239846b08de) (w 0x1dda148c5db1372 0x1b3c262840d01ba 0x1d72343c137027a 0xfac32987bf114e)) (q (w 0x17cc25e49718132 0x194c1f2837c897b 0x198403e8971039e 0x3bc02580470c7a) (w 0x3444ad863f0c82 0x43408780e10152 0xa44235846f04e2 0x11a423989a90d0e)))))) (q (q (q (q (q (w 0x11e0a881a903de 0xce203ec0a912b5 0x1f445a40d1807a 0x197a0d4c68704e2) (w 0x7d40c582370c96 0x1314263820f096a 0x6a403489a1035a 0xfac04880988353)) (q (w 0x12d40c586490cca 0x256c01389a1098a 0x8b40d6810f0152 0x1a1c13881a900da) (w 0x9e36188671356 0x26e2048c3f306fd 0x9a04cc53f10c6 0x11cc4d4804712be))) (q (q (w 0x11a40e8846f08d6 0x1292013c22f134e 0x98c156844d0c2a 0x14643ac85950b9a) (w 0xe241d8817702fe 0xd3c0d684df070a 0x19f400f802906c2 0x1a0c070804b00fa)) (q (w 0xf941a8810d021e 0x1cc1bf837b07c6 0x103406e89b70682 0x11bc23584730dbe) (w 0x1e6c11581a304e2 0x9c3cf876d0e0e 0x22da023c469045e 0x18943d141a980ca)))) (q (q (q (w 0x8bc013879f008e 0x73e0708866808f 0x1e92014c0290359 0x73c25688a7092a) (w 0x4b408f41d18eb2 0x25d414c81f303e2 0x1a403681a712b6 0x434084825d04be)) (q (w 0x12b407589b5133e 0x1c1c3cd82710352 0x1a5a08fc1d10eda 0x4b6008801b002e) (w 0x9c1178047023d 0x11e2a085f6804f 0x47e0a880690361 0x434087804900f9))) (q (q (w 0x26a40398951035e 0x9c423981a7823e 0x7ce2e682aa83a3 0x6ba116c0df0d35) (w 0x222413182ad02ee 0x74c4ce42378b9a 0xbcc38f88e48523 0x8dc189829107d7)) (q (w 0x7444ec81d100e6 0x69a11bc027045e 0xf941b041a784e2 0x26dc1a0837f06f6) (w 0x43c0d780c302fe 0x276c317867b00e6 0x47c0e881a712ca 0x8bc11b81a912a2))))) (q (q (q (q (w 0x10a20d3c469004e 0x182a0e8c40d01ba 0x4fc068423785fe 0xa46030844c81a3) (w 0x17ce1a884830889 0x1f1a31ec6a70ac9 0x182231fc6cd04a6 0x3ac14b46418bc6)) (q (w 0x265424483828cbf 0x275c3ae83828cc3 0x198424a848901d6 0x12405481470c72) (w 0x43c0d881af01c2 0x1cc4d483ed021a 0x47c25884ad077a 0x47e0d3802712a2))) (q (q (w 0x69e21383af0901 0x257c3ac81cf114d 0x242c4a787588cc3 0x1c1c13886df05e2) (w 0x125425646878eda 0x1a1c3cdc4730d87 0x19fc34f85408d0f 0x198434387a490c7)) (q (w 0x1e8c312879e8cc3 0x8bc013811f0cc2 0x15b40cd84fa804f 0x4400b86ae823f) (w 0x1e4a2b6c7910036 0x1f743ab46618c42 0x1b7417880dd133a 0x1b0c330879908e6)))) (q (q (q (w 0x1a1e11786610f32 0x18943cb48e5804e 0x8bc3c988e51217 0xf942574027804e) (w 0x2396039837e845f 0xdea4a7c40d0899 0x17a430049658682 0x267e075810892e3)) (q (w 0x13124d0c34506f5 0x3744ce49a7896a 0x5fc0d649ab85e2 0xa64302894a935b) (w 0x26e603f80a09297 0x109421383af069d 0x273e00b80d09393 0x275624884870cfd))) (q (q (w 0x275e24884870d05 0x25e63e0801b12f1 0x277e206844f0849 0x10342278889088d) (w 0x4bc08649e18b7e 0x279624184ae93c7 0x8fe125823f03d5 0xa12125c3f3095d)) (q (w 0xa224f3c143027e 0x189c01349e98b62 0x278603989e093d7 0x3844f6c3510899) (w 0x27864f0802693df 0x1b9a4f8c8490f8d 0x11a423989df01ba 0x12bc1f887c5095a))))))) (q (q (q (q (q (q (w 0x27ac4f086230906 0x37c00e49e1804e 0xbc414649eb81ba 0x27d62ee85f693e7) (w 0xe5a4f5c0d713d5 0xcfc19d814310da 0x13e4111819e90db 0x14b425c49f789fe)) (q (w 0x18b60bf862c8973 0xa1a4fcc0d7084d 0x5fc0d5477d8efa 0x27f622e826e93f7) (w 0x231a4ffc4150679 0x27843434a0185fe 0x280e1e885768d0f 0x1a1c502c6230f2d))) (q (q (w 0x242343c02713c2 0xf04257409180de 0x281e1f2837913c3 0xa5a504c0670219) (w 0x1302505c1390276 0xd3a506c3430a7a 0x61414b4a0f8762 0x195c32a86371142)) (q (w 0xefc1dd84e89423 0x285635285669427 0xa9250bc493095d 0x36427d4a19831a) (w 0x16ec50ec4f91437 0xf5422088ba943f 0x2ec08c444180be 0x288e24784ac9443)))) (q (q (q (w 0x246a493c5cb124d 0xd54274491b80a6 0xf42688170944b 0x28a61a884f8944f) (w 0x28ae14488a302e1 0xa8c0bb88f50f9d 0x23d63ed82ff01c2 0x135a516c3570fa2)) (q (w 0x28a517c54b02ce 0x14cc4914a3187c6 0x28d624784ae9467 0x135251bc4b709ad) (w 0x24b251cc507096e 0x67446e492d844a 0x170449e882a9477 0x1740d04a3d84c6))) (q (q (w 0x28fe1f885868343 0x16f428384b71439 0x39c07886389483 0x290e34183830ed6) (w 0xd4c1e2c3c50795 0x12d440543cb8aba 0x26ce4d982349017 0x243a522c4950e71)) (q (w 0xc3c40f490f80de 0x3fc470481f911e 0x4e409d8292948f 0xcd419988ae9493) (w 0x293625b85b89497 0x1092527c44f088d 0x1afa01dc4230076 0x18c03781c5049a))))) (q (q (q (q (w 0xa1c13380d08d7f 0x32c0844a51851a 0x2956528842894a7 0x290252bc0dd05e2) (w 0xccc42f4a418aaa 0x176c2d14a598662 0xcd4199884694b7 0xcd4199843694bb)) (q (w 0x29860a789a694bf 0x298e198833306f5 0xbf2532c5c90891 0x131217ec3370662) (w 0x1802198c3370662 0x4cc0514a6788fe 0x29ae52c877a94d3 0x29b622383d50891))) (q (q (w 0xa1a527c5bf149d 0x95c4c24a6f857a 0x10941d7842694e3 0x69e0d3842494e7) (w 0x110a53ac30b14e1 0x17c2234a77881a 0x118c08c4a798886 0x10342278a7894f7)) (q (w 0x9440e04a7d8b7e 0x151c26b4a7f80c6 0x2a0e02e84489503 0x10ca2a7c54f02d9) (w 0x1dc2542c3350666 0x1f743c34a8789da 0x12dc26c4a898c42 0xcdc19a8a5a9517)))) (q (q (q (w 0x2a361fa858494b7 0x175a547c2090aa5 0xccc2744a918a1e 0x292549c557066e) (w 0x15ec4ed4a958106 0x1d4e53587531512 0x13ea4edc36d0885 0x6540e14a6b833e)) (q (w 0x2a5e0bb84ec9513 0x159a54cc5cd0559 0xc541514a9b842e 0x2a7e0ca82a8953b) (w 0x1da2550c3890949 0x192c0c54aa3886e 0x105c08980c0954b 0x5dc0ca8a868227))) (q (q (w 0x105e3a983370666 0x2a1e158816310c9 0x298a553c41f09b1 0x29643bd85130d7e) (w 0x26a439482b5082e 0x3fc55146bf8ea6 0xc4c0cc82a301c2 0x223c144836b12ce)) (q (w 0x98c1578331028e 0xcd43ba86ff0666 0x298a0ccc76d0ea6 0xad412781bd00c6) (w 0x105c19881470ea6 0xbf43948a590ef6 0x1afc3b681990e7a 0xbf63f582968333)))))) (q (q (q (q (q (w 0x1114223836913fd 0x8742bb43318b92 0x58c1328284843b 0x1afe11c8806882f) (w 0x13e23b6c5cb0549 0x172445d48078b86 0xdea4b3c4fb09fa 0x69649b8357034a)) (q (w 0x5b2435c5cb10d5 0x85c0c349ff807a 0x1cfa551c4e909da 0xbb44b84aa9896e) (w 0x35c31d42ed83d6 0x1fac14a49718822 0x1b9a556c0f31557 0x6f2557c0cb08fe))) (q (q (w 0x17ea558c039005e 0x14245544ab385ba 0x3ec4bb81589553 0x195c32a86370c8a) (w 0x89c1ef85748c8b 0x2ad6079829692ef 0xa9255bc35709d9 0x1c2a55cc70b032a)) (q (w 0x14542878707126e 0x14407f81c50e06 0x17415981b90272 0x6e440f81c48373) (w 0x1a3451e805100ba 0x224414382850166 0x6e615982630e22 0x6e41b583131431)))) (q (q (q (w 0x1c4409a89bd0dde 0x6e615985c104c6 0x1c82159c5331301 0x188c38e88a71402) (w 0x2ada0dcc1b91056 0x1c1a415c13d0272 0x4e447d42b38566 0x23ec3854a19827a)) (q (w 0xace159871691f7 0x142428988fb0e2d 0x4f409c89bd0dde 0x1dbe06f876e91f7) (w 0x35c10f8805050d 0x1734158826301fa 0x203e07f880e900b 0x16e43b788050d1a))) (q (q (w 0x12e441587030b9a 0x1c5c158850d0e16 0x260420285330dde 0x23ec2d18707137a) (w 0x4f409a813b0bb6 0x2094152480584c6 0x4d414488a3036a 0xac42e382630e22)) (q (w 0x1a340c98912947b 0x98c1588a3d01ae 0x229a55bc8050e42 0x98c55dc91300ba) (w 0x11a441e85b8957b 0x289c0b884290996 0xa1c14488a305ae 0x2af434680d70822))))) (q (q (q (q (w 0x201439085c704c6 0x1bba265c2af156e 0x37c51e883d937a 0x132e40287210996) (w 0x1c84402c4951091 0x1c744e981b51226 0x6d613182b10996 0x1c740da86250e2d)) (q (w 0x186c38e41b58996 0x189438e4a278996 0x181c2348938947b 0x1c5c2c0857d0952) (w 0x123429882f3147a 0x1c1c01389510986 0x1bbc513872111f6 0x6e409e8137036a))) (q (q (w 0x1c82013c4cb0e3a 0x1a320dac4eb0aae 0x64c06b81b98ede 0x132e15882630552) (w 0x15f60b0802f0385 0x70c0e28283103d 0xa842be868d00a2 0x2cc15880270e22)) (q (w 0xa8629987848507 0xa0c152805d0371 0xac413184cb0166 0x173441587028373) (w 0x6e60dc85cb0e16 0x6fa141c9150851 0x3f410d868d02c2 0x9c0c6821f054a)))) (q (q (q (w 0x98c2e682b1101e 0xac4131876e804f 0x1c4409a84f2843f 0x6e60dc82b104c6) (w 0x1c0c265c82b0e15 0xc4c0c680270eda 0x9e13182b10372 0xa920dcc19b11ed)) (q (w 0x13ce2e5819b0626 0x10d22bec5310985 0x9c41e45818ffe 0x1ffe2db8288804f) (w 0x4400b801b0d19 0x1bdc0758a0a903f 0x4e455a4027804e 0xc2c52448f78276))) (q (q (w 0x199c34248fb8dee 0x176c24688da922b 0x236c520870a9273 0x123430349518c0e) (w 0x11cc2584a0b8bb6 0x23de47b86f6944f 0x105e15d82e7082d 0x12a23ebc3f10fad)) (q (w 0xf5c45d4a3d86e2 0x15542c14a4189f6 0x17d44a889809493 0x1c841f8848d0952) (w 0x9d4313861f0e2e 0x4ec01386f3026e 0x11f423c881e92a3 0xc84151481f8e22))))))))) (q (q (q (q (q (q (q (q (w 0x22ec031805f038a 0xd441a083d706f6 0x12dc554842909f6 0xa0c3834ab7832a) (w 0xa0e09e8137156e 0xace28685090565 0x4dc38387550989 0xf5c27d4755827a)) (q (w 0x11443aa84b71552 0x6541598283103e 0x26f441586ef0e16 0x4f42d18405085a) (w 0x9e406586cf0186 0x1bcc09b813b12a2 0x172c2654283804e 0xad441e42838506))) (q (q (w 0x10d2141c8f70506 0xa0c2cc80ed091e 0x132e07982fc8507 0xa92415c569143d) (w 0xae42eb48f784d2 0x4ec13c49518b82 0x2ade01386f3026e 0x123443cc35710f1)) (q (w 0x2afe24684ac957b 0x4ec20385e10b45 0xe7423b4ac1827a 0x19ac34584af1587) (w 0xa0c0ea81cb05ca 0x9c37980cb091a 0xeec2cc88468cd7 0x19ac13a468b9326)))) (q (q (q (w 0x4dc09d8ab71582 0x19ae55f80270de6 0x20da0dcc5cb0371 0xa0e141871d0cd6) (w 0xb4a335c50b1055 0x1bbc14187030582 0x187c0da482b937a 0x1bbc415850f0e16)) (q (w 0x1c5c09e8139137a 0x32c55b41b58c4e 0x20de32f86f69057 0x6fc13580310d19) (w 0xda421e82a9038a 0x172415a8aa9032a 0x4e441b82830e06 0x1a044eb48378276))) (q (q (w 0x1c3c37d8007090e 0x15544464ac18506 0x17d456086070952 0x1c1c4c08a0d0a62) (w 0x4dc13a82b3106e 0x1c742ed85a3049e 0x26f4377813d0276 0xace39080270de6)) (q (w 0x131456085f51479 0x4f409b8a0d1382 0x16541f184b0906f 0x22362ed85f70a62) (w 0x2234237846b1229 0x155441b87070a26 0x1c2c27684eb0786 0x176c12785a30566))))) (q (q (q (q (w 0x4f400381390e3a 0x4ec13a870f0df6 0x1bcc4de86ef026e 0x18943908283004e) (w 0xad44c740078c42 0x41409982970dee 0x4e4048837f0d6a 0x32c367827505ae)) (q (w 0x4ec4de86ef04f2 0xfc401386f3026e 0x21ba159c1b50e2e 0xacc1a089b708d2) (w 0x9e406182830e06 0x1bcc38b81370276 0x17d443742b3804e 0xacc1f8822b0b0e))) (q (q (w 0x4dc09d82750e3a 0x186c38b80270de6 0x19e450383608567 0xb941a0866906f2) (w 0x28642f8847f136e 0xfc415987210c52 0x32c36780070e2e 0x4ec13a82790186)) (q (w 0x7540e581370006 0x1bcc0da82830e06 0x12ec3aa4003804e 0xa0c381840d0006) (w 0x10941b1881e800f 0xc00387071552 0x1e1418703081a 0x223434684690075)))) (q (q (q (w 0xd442aa88a5148e 0x1c38584ed09d6 0x2adc36780c3081a 0xc09e81391076) (w 0x1bcc14187030b9a 0x1c7431485db004e 0x1b3c40d81b50c06 0x103455b80c30196)) (q (w 0xa0c38180270de6 0x20ac37940078006 0x109423f86cf004e 0xa0c381840d0006) (w 0xc0618ab68007 0x9d441b84ec8007 0x144c38587070b46 0x4ec09c86290a1a))) (q (q (w 0x9c379813d026e 0x1c742ed81b50c06 0x286455c40038006 0xc8435f871704d2) (w 0xad40018007049e 0x1c0c38881350b9a 0xaca001c8fb0506 0x20f400187210c42)) (q (w 0x1e2068a4e8007 0x2932013c5bd1439 0x173452341358b7a 0x4e62e6880e826f) (w 0x242209dc5210a89 0x7bc04c413d8b96 0x6d624d83ca8133 0x72e20183850801)))))) (q (q (q (q (q (w 0x75627e85a70a01 0x6d2141c39d137d 0x56c4e941b587ce 0xb6416e89748567) (w 0x6c4e743cb8006 0x10060aa827887cf 0x100e0c080650359 0xd5c20480e7086d)) (q (w 0x60c1618a1089fb 0x14060018297052a 0x84c108889d09d5 0xf4268834e8423) (w 0x19a61ab84e88a8b 0x10143bb4679896a 0x42a346c43306f2 0x1e7409646b581e6))) (q (q (w 0x1b3e0738434825b 0x16741a185350981 0x1bce23988968ddf 0x1bde24a848f0f31) (w 0x16e237dc59d0869 0x20ca307c6110c1e 0x184607c849d0616 0x170c281852b11bd)) (q (w 0x4400d86b68e07 0x12a2383c6c5002e 0x161222bc45708b2 0x244a385c20f042e) (w 0x4ea387c2b5032a 0x4ee2c1858503ea 0x111222cc4590d09 0x1602388c05100aa)))) (q (q (q (w 0x10d238bc0ed093a 0x182224cc0ed0932 0x126c406471d8fce 0x12b2390c003092e) (w 0x23ca3aac4af073a 0xc42a47778006 0x18ae001862a8fcf 0x18ba004c0030011)) (q (w 0xc31c462f8006 0x18c600186308c73 0x195a31bc0030c6d 0xc32c46578006) (w 0x195600186548cb3 0x75a31ac0030c69 0xc3b541d78006 0x203e001898c8ed7))) (q (q (w 0x25d2406c0031019 0xc471481f8006 0x20ce001895a9057 0x228203ec00300f9) (w 0xc50848378006 0x20f60018a429077 0x2542001c0030c89 0x16f43ad46458a2a)) (q (w 0x62242ac9510bae 0x1a42446c6370c9a 0x227656186918cce 0xaa2450c6370cad) (w 0x142427d48a58fc2 0x1b2a46fc4b7032a 0x46409448e387e6 0x81c0fe859491e7))))) (q (q (q (q (w 0x1954325818683fb 0x24261f8858491f7 0x16ee2dd85bd0f61 0xde24adc6390705) (w 0x13aa4bac3e506a6 0x214a4c0c2970b3e 0x9e24c6c1830612 0xc40df498f829e)) (q (w 0x50444949bd838a 0xcc41b684449127 0x5a60b484dc937f 0x157430383bd0b05) (w 0x54e0a982748abb 0x13fa447c2b1111d 0x273e2e4819706d2 0x284624584850d05))) (q (q (w 0x2a7a50cc8250c31 0x176c3f14a1d8b96 0x28f607684348fc7 0x53c0d84a43893a) (w 0x237e2e588de948f 0x293636282530f69 0x1dca527c0551175 0x141427d47738b96)) (q (w 0x13ec03084f8953f 0x1ad255bc52d0a56 0x16ac3be4ab980e6 0x95c0bf82929583) (w 0x2b0e0a7812c8527 0x2932562c17f1151 0x5fc0d74ac780da 0x23ae0a388ea9593)))) (q (q (q (w 0x14b429481b106fe 0x1ccc115807107e6 0xe541c882530e0e 0xa943af40718716) (w 0x1cca565c17702fe 0x125447e4acd80e6 0x1f04568c557159f 0x146c311861f0f7a)) (q (w 0x51c26b87b509be 0x14a41158acd0362 0x1ccc3ce80710a5a 0x29f420689da80e3) (w 0x27ec3af451b8b7e 0x14ee29d880c93b7 0x1d224fdc17f0995 0x6ac0a3814f050a))) (q (q (w 0x16ac2e3875f02fe 0x186421684a295a7 0x8ac1ca839115a6 0x14ac1908733064e) (w 0x1a1c19480710a5e 0x12ec4e0814f0e92 0x1ed430d87bd0a66 0x128e39980710c42)) (q (w 0x2b2e2e682631595 0x1d245658ac90ebd 0x2b340d881af029e 0x15b439983210456) (w 0x1c41c58391072a 0x53c15787489597 0x2b3456481b10ebe 0x2b3603887330456))))))) (q (q (q (q (q (q (w 0x2b2a569c14f12d1 0x6841534acb959a 0x8ac5694acd854a 0x6ba569c73300e2) (w 0x2b1a036c17f00da 0x8ac4e081b10a66 0x692563c73300e2 0xa1416b85f9097e)) (q (w 0xa920d2c1470bb6 0x68613182ab0342 0x51c0d289d30f79 0x2b040b841a584c6) (w 0x2b1c3de83eb13a6 0x7940ef81a1034a 0x2b2c25d84df0642 0x1ccc03884a30f82))) (q (q (w 0x696302829882e3 0x5fc4fd80f31295 0x1f0439981710ebe 0x5c60388acb0946) (w 0x5dc15180e111a9 0x1f04190822b0356 0x1c40a78acb0946 0x6ae0b887490e66)) (q (w 0x235631389390f69 0x1d240a781ab13b5 0x1ccc038822b02e2 0x5fc47c8a4c82e3) (w 0x1d24157875f00da 0x128c3e0817115a6 0x1b6115873300e2 0x1f92038c2d91039)))) (q (q (q (w 0x171c3c8875f01e6 0x12bc24186190b8a 0xe44126870707ee 0x93c3da838b072a) (w 0x14bc295832100da 0x10342e685b882e3 0x98c0d5c52d0a5e 0x1c1c1158a8c87ef)) (q (w 0xe2c1ca8391049a 0x1b412787b50aae 0x28fa036c1710f82 0x8ac31187bd0a66) (w 0x141c096850b0f6a 0x1ea41c8838b072a 0x32c13d417180da 0x23e616b88fe8947))) (q (q (w 0x14b42958171004d 0x132a0b8c06d0f52 0x5dc2e48791091a 0x14b429581d509f2) (w 0x1bc12686c49297 0x276e43a837d0e66 0xa4fdc7f90e65 0x27ea001c0c70606)) (q (w 0xdea4fdc177036e 0x147403981b111d6 0xab41a888b091d7 0x1c1c1fa89da9163) (w 0xe541c8838b049a 0x14b429488ea949b 0xd4452688eb8e66 0x14b4295822b0a06))))) (q (q (q (q (w 0x172c0b885930f6a 0x8ac4fd806d0f52 0x5240a6800293f7 0x1d243f886b504ae) (w 0x17243e082850f22 0xd4428187030b56 0x5e40d8814711d6 0x1fe403984bb02ee)) (q (w 0x77c11587330a3a 0x147c0f487150a56 0xca419387750a5a 0x1d7c03687a90b26) (w 0x92a001c17113f6 0x17243e08791091a 0x1c1c1a885030e06 0xc12681b7149a))) (q (q (w 0x14ac0ef85930f6a 0xe5429681e90e2a 0x1b43d4838b0722 0x1e4443e87488007) (w 0x16ac2e4875f050a 0x13e439f81770366 0xfd44ed835103aa 0x93412787070f6a)) (q (w 0xca4193852d0a56 0xe5403687a90006 0x1d220b8c38b0722 0x1f8414284d71586) (w 0x6bc0d88177028e 0x8ac0b8873300e6 0xc9c29685290a56 0xe2c1c883950652)))) (q (q (q (w 0xe001806d0f52 0x1352036c14f0e91 0x13520b8c52d0a52 0x77c0d9c4d713fe) (w 0x168a0dbc52d0a52 0xd3426d40af815e 0x3d607a843487eb 0x14b429784050b71)) (q (w 0x1c1e1b48a6a8b27 0x135a38ac1b70f39 0x7a40f2879d1006 0x1dca3fcc52d0a52) (w 0x22ba3b9c52d0a56 0x21f6079880392b2 0x23ae0fb81fb0985 0x1f3a42cc85910dd))) (q (q (w 0x3ec48849db8faa 0x16ac142491186be 0x27603f809c93f7 0x2ad24ffc0611505) (w 0x1841b64a4d84aa 0x2a0e0a3827494d7 0x67a546c2d30f21 0x67e2de84fb156e)) (q (w 0x67a55bc14f1381 0x67e29681e50a56 0x6dc3ce8533156d 0x1d24399819f0f52) (w 0x17e20cfc2bd0582 0x24e43de41b78bb6 0x1ea430f87c10c46 0x1ed4296852b004e)))))) (q (q (q (q (q (w 0x67a49cca8d0c4e 0x1ef431387b5056e 0x71a0cfc9390c46 0xd5c43a4939828e) (w 0x18dc3264a8d87e2 0x11ac3bb4ab79546 0x25be1ab896e9583 0x37453785b70849)) (q (w 0xb640da880c9587 0xb5c561874905ba 0x11cc23786e511fe 0x1fcc254846908d6) (w 0xfc43ba851f091a 0xd3c21147f38bb6 0x103415084690076 0x1e443438749029e))) (q (q (w 0x174430f87c10fe6 0x143c28587330f6a 0x188c3de819f0716 0x23543e042a18976) (w 0x120c28d47f38c3e 0x176c3d4839111b6 0x1f043da87f30f22 0x1ea42e8861f0c4e)) (q (w 0x188c3de819f0542 0x1f3c2ce86688543 0xe44252851a8fe7 0x282c3c885d1072a) (w 0x1f0428887b50aae 0x1e7428387a90c3e 0x67c31187bd0542 0x5441a284c4833f)))) (q (q (q (w 0x20320a8c6830c62 0xdb2150c5370a6a 0x1ac41b451180b6 0xa5427389d706fa) (w 0x147c42989410faa 0x20ea29ac2570eea 0x9540d54537818e 0x23fe1fb879091ab)) (q (w 0x22ec337840d128d 0x71c27b806102c2 0xaec1be8063038a 0xc29683910a5e) (w 0x195227bc35107c6 0x20dc404827703ee 0x1dd428f806b020a 0xc0c1be866f84ae))) (q (q (w 0x5dc42982970612 0x1d2412b89cf12ce 0x14b41c8852b09ee 0x1724383835107c6) (w 0x252c1a8887f0f22 0xc2ca852d03ca 0x1f0414785290a56 0x11ac25444f78c42)) (q (w 0x1dd428f89d70d06 0x42c12f80ae8e0f 0xdfc1a288370c62 0xdcc40881c6815f) (w 0xd5438380af00c6 0x176c001877506b6 0x712057c4b5141a 0x24d41be817700c6))))) (q (q (q (q (w 0xf8c15d87f9015e 0x14a429580030b2a 0x13dc3d486210f82 0x54e16e8152815f) (w 0x54c40687771449 0x283422b85350606 0x1dd428f84b50b46 0x54e2ed898d04ae)) (q (w 0x1c608280710cdd 0x115e06382dd0a01 0x7040a3880904ea 0x1ac038829702ee) (w 0x5c41a0837f00c6 0x95c4c681530f3a 0x1dd428f80af0e92 0x14ac001859507c6))) (q (q (w 0x1ea431087c10a52 0x1a1c036407189ee 0xd040a384dd0f3a 0x2af4039837f035a) (w 0x1ea4038873302fe 0xf8c31087c109ee 0x14a429580030b2a 0x1cc1a8837c80db)) (q (w 0x1dcc2e5873309f2 0x28b2038c52d0a56 0x31c13d40af891a 0x54e1a284bf0c62) (w 0xdfc26280631271 0x1ddc0bb88ec82e3 0x9d412a8259054a 0x12d429f8171097e)))) (q (q (q (w 0x2a0a0b8c0030eea 0x1e740d584d704aa 0x17e4235846f02e2 0x4cc19682d70fea) (w 0xfdc3a4884d0dca 0xad405787910b9a 0x176c001852d0a52 0x5c603887a91402)) (q (w 0x5ec38383cb02a5 0x80c1a189c10362 0xdfc3ba851f029e 0x21d41aa835b00e6) (w 0x1c543da86210f82 0x5c439980970e92 0x1ea41c5839107fe 0xc2ca83e300e2))) (q (q (w 0x18843e085290a56 0x18943de806d0ebe 0xabc0d040978f6a 0xd5c3c885cd012e) (w 0x28040b8873310ea 0x1d7c1ff80710f52 0x14ac2ca83e300da 0x14a41c8838b03ca)) (q (w 0x1ef431087c10006 0x168a036c7b50c4a 0x31c12d810b0162 0x1c61bf83450c62) (w 0x96c09988ad04ed 0x1bc31886c5018e 0xd54383807100d6 0x176c001877506b6)))))))) (q (q (q (q (q (q (q (w 0x1b943d484b5141a 0x1c1a038c7c1109a 0x19c2b08aa30c96 0x2834038837d09d2) (w 0x1f0450087a9096a 0x168c063868080e3 0x1a0c3bb82c704ee 0x11ac29f87d10c0e)) (q (w 0xb5c3fa85f9094e 0xfcc3628133065a 0xad4057807107ca 0x1dd428f875f1402) (w 0x28340d185db0006 0x213437287a9096a 0x1c63e087dd0f82 0x1d7a04bc0af11fd))) (q (q (w 0x1d2415d80970fba 0x144c3d4879d00e2 0x1f0431287bd0a1a 0xb743f340718c42) (w 0x9d400f80c705b2 0x51c0b681ad04f2 0x1ccc3ba851f03be 0x31c4ad40978e92)) (q (w 0x9dc235814d0163 0xcb416b87f504ea 0xfb41f2835b0266 0x2441bf837b0d8a) (w 0x95404b84db0682 0x2bc3c885cd159a 0x14b4294851f03ca 0x1ccc03980030eea)))) (q (q (q (w 0xe50084df0e92 0x1e4446a809709b5 0x21d41bf83570682 0x1ccc039852d0a52) (w 0x11ac3bb8606812f 0x181a0a9c5db094e 0x1a7c31a89d50ac6 0x54c2fb85410d32)) (q (w 0x1dd428f82d905ba 0x233c08c41538bb6 0x30c3c881250b9a 0x11ac45e810f107a) (w 0x54c3fa8469094e 0xc9404b83ed07ca 0x7a429780030656 0x1dd4296851f072a))) (q (q (w 0x2134372873300e6 0x1f0431287bd0e92 0xe25d87b50c42 0x53407780e50fbd) (w 0xc0c0d682970292 0x1d7c12b829302fe 0x137c28c84bb0006 0x18843e087750a3e)) (q (w 0x1c43998073033e 0x9d2001c7490f6a 0xf2c40f809784b2 0x12c33e836081df) (w 0x4341a1848d13ae 0x24412588751326 0xb1404c80ef07e6 0x14143ce814f0362))))) (q (q (q (q (w 0x147c3a480030f52 0x18943de85db0eea 0x1ccc03986210f82 0xe3da806d00e2) (w 0x68405785cd0f21 0x137c0f28a01055e 0x2444cd881e81df 0x51c0f784db0682)) (q (w 0x5fc5648211035a 0x137c28c80ef0ebe 0x1f0429685290a3e 0x1cc0cf87b50c42) (w 0x38421a40ef8e66 0x98c2e582a70b26 0x28343fd4153855e 0xd4c2ce84070aca))) (q (q (w 0x1d7c079887f086a 0x1f4417f821902a6 0x1e74343848d1416 0xc07787a90a0a) (w 0x1dd428f80710e66 0x1f0431287bd00da 0x181a001c7b50c42 0x1f2036c4910ac2)) (q (w 0x19dc1a340718056 0x26445040ef8c72 0x101c24b843282a7 0x24d20cfc35702e3) (w 0x12c20c0c18106be 0x6861f6837f0742 0xfb41a186890961 0x19540be86308357)))) (q (q (q (w 0x77e2f8862882fb 0x7962ee84550bed 0x18e20f4ca710ebd 0x17e2149c0e701e2) (w 0x160a163c5df05b2 0xa195c58503ea 0x10c46040039092 0xe46079838b808a)) (q (w 0x19221cac48f0005 0x3b408443cb83ae 0x6221ffc0c307ef 0x125400143cb8796) (w 0x42412a88e6897f 0xc543af80eb130a 0x186418e82ff063e 0x1f041ca87910b8a))) (q (q (w 0x120c295852f097e 0x123c3c8431f8006 0x12fc3e086190b8a 0x120c295852f05fe) (w 0x171c4c843958006 0x1f040f4852b0a5e 0xc7c3a48395097e 0x13aa001c0030906)) (q (w 0x155c46d81e98b2e 0xe5610c8584863f 0x13aa25fc1851221 0x161a27bc2150432) (w 0xd7c21b450183f6 0x23f228cc2930c72 0x1154415451f8786 0x6c4107818a8a53)))))) (q (q (q (q (q (w 0x138c2d1418b835a 0x14ae2c187b289c7 0x168a296c1f10b0d 0x2a9432a44e189c2) (w 0xc7c49888288a5f 0x14d6001892e863f 0xa9a2c9c19d09fd 0x8de2d285d9046e)) (q (w 0xc3c189814103d5 0x165e00182a70552 0x168a014c0210051 0x62a293c5270a4a) (w 0x178c4be418b8c92 0x18a60fa81b08b47 0x178e2f182c30c15 0x14142b484b7100d))) (q (q (w 0x1a062e382ac8cdf 0x17da04bc2d9012d 0x50415246898b36 0x15a454f46998286) (w 0x1352362c5c3096e 0x1b143a546e58a0a 0x1b163a187510e8a 0x1d2c372c4b70dc9)) (q (w 0x1c1e3a187450b52 0x7aa188c0030621 0xc42d41eb8006 0x1b0600186c08e2b) (w 0xdaa399c00310ad 0xc474436b8006 0x1d7e00188248e93 0x4218cc0030631)))) (q (q (q (w 0xc11e40118006 0x5e0018016847b 0x8fa00dc0030035 0xc35f423f8006) (w 0xbb600182ec8d7f 0x28621f3c00307cd 0xc44947738006 0x1dd64ca87ba8007)) (q (w 0xb8a3c8c0110db5 0x6c35842e38c6a 0x5c3c8479d8022 0x152c26b47918036) (w 0x1ed628987a982be 0x1ef6008801b0d25 0x9d23e0c9bb1545 0x142454547df8b36))) (q (q (w 0x1f7e3ef85fa8ff3 0x1fee0a1813f0511 0x20460a088d30551 0x223a412c0bb0249) (w 0x12d4551482982c6 0x215e55487b0909b 0x1ef2426c6491099 0x5c3ce47bd802e)) (q (w 0x216e18781ea8f3b 0x223e50e85b50e7d 0x1db2449c2150311 0x274c38f48ad832a) (w 0xc4c42d48c1827e 0x714289817490b7 0x287438648d3837a 0x143444748d58286))))) (q (q (q (q (w 0x239e3258682911f 0x13fa474c39d06f1 0x23fe28788ed9482 0xb8a488c8d109f5) (w 0x293c0e2492f83f6 0x23441eb81eb048e 0x143c3f0873f044a 0xaa413485b50546)) (q (w 0x3cc08442478b82 0x24e6099832c9263 0x154a175c89f05d5 0xdea44fc4d70762) (w 0x2a424a3c5551452 0x56c0f5494b8b7a 0x259e143828d04ca 0x13aa4bec61f0f61))) (q (q (w 0x14ea275c55b0306 0x1c2c44645398a72 0x156e021888c8a77 0x752385c06f0d75) (w 0x15bc45d498d8aaa 0x26564bb86189323 0x23fa4cdc35912b5 0x169c26c49bb832a)) (q (w 0xa8c30a87e09403 0x143c50cc195143a 0x28a60bb8296944b 0x175a516c5091511) (w 0xf643844a418a2a 0x293e15a8a9c8e13 0xc8635f832111ed 0x6fa47bc5c11375)))) (q (q (q (w 0x23fa4ddc13f0282 0xd744ad48ff8b7a 0x6144504a8386be 0x26361a8898c9143) (w 0xa8a544c05b1175 0xfa44154a8b8446 0x95449988aa9523 0x24ce02e84fe9157)) (q (w 0x13fa54ec57109f5 0x216c3b649119222 0xaec13181950566 0x2a96159885a953f) (w 0x170c0f580031539 0x15a42b58978953b 0x22962e588a49587 0x11ee2f3847b0c01))) (q (q (w 0x28da4c6c1771319 0x172c08f4a378a0a 0x12662038498823f 0x146a3b9c5c70ee5) (w 0x17c4383451b889e 0x20460a188108e0f 0x259a512c2b91449 0xca4190496793ce)) (q (w 0xca629085388643 0x2a0a150c5210541 0x60c10845398666 0x8de2d882368423) (w 0x134c52a800b141d 0x16c430085b70852 0x374146847f050e 0x1bc08742fb85f6))))))) (q (q (q (q (q (q (w 0x5360a6827893cf 0x12dc283856f143d 0xab417f860c941f 0x13fc0ea85b50aaa) (w 0x211c21a835101c2 0x248250fc48d0b96 0x5040a287230ad2 0x16d41348a9c9243)) (q (w 0x29560ca875f0eda 0x2a0e08780730e49 0x28d212dc25b04f1 0xe42154ac787e2) (w 0xdd40b8883c9593 0x12ba0b8c06b07ca 0x66c0f54acb8d16 0x1fc06d812a959b))) (q (q (w 0x2b561e780a295a7 0x15362a6834909b5 0x2b5e0fc81ef0b0d 0xae451288d5048d) (w 0x1cfa123c19509be 0x235628788f700be 0x231210dc21b03d5 0x22c247bc4b702ca)) (q (w 0xbfc2aa81d50fc2 0x287c2cc87d50c0e 0x1cfa0eac5cb091a 0x2062458c33f0676) (w 0x20660aa8401068a 0x101c377c6ef0d05 0xd3a50fc4350ed6 0x21243a54ad9874e)))) (q (q (q (w 0x96413b4adb891e 0x140c2da876c95bb 0x1f541a8855505fe 0x172c21a84390b02) (w 0x10ca570c49d15bf 0x18343ea85551202 0x2b96204888c95c7 0x1924204852703ad)) (q (w 0x7dc1618189111a 0x207410a80230722 0x20243f882970d6a 0x3cc147875304ae) (w 0xbf44c685808a4f 0x35436d498d90fe 0x2ba630d875095cf 0xbf421a830915c9))) (q (q (w 0x3cc1478753155a 0x1234079898c955b 0x2b960268438931b 0xce2575c0fb052e) (w 0xd241cb80170036 0xd0c4cd4aed869a 0x297a4cdc37f06fa 0x18f2531ca63020a)) (q (w 0x10e42c0876b0786 0x18f602f82a28787 0x62a3b5c0ed15c1 0x11a4511418b8c5e) (w 0x32c42586e695c3 0x206c2028a3c95df 0x30c246842d08a2 0xd1a40dc62515de))))) (q (q (q (q (w 0x206c1fb46718ce2 0x2bbe1cd837a9037 0x2b6a504c0f11411 0x8643ea481b9036) (w 0xf0e1e18581086a 0x2ab23eac6251035 0x206e07982fd15ca 0x1a8a3eac6230fa9)) (q (w 0x95c5144aad84d6 0x1d540228a909453 0x1264511810d095e 0x2a46076848f0896) (w 0x11456dc3bb1055 0x288c08684af0eaa 0x1bdc076844b0932 0x17c421687bf0f0e))) (q (q (w 0x186c1fb80cd0faa 0x2b943ea8ae895cb 0x2b9643387248fab 0x3d2578c4070869) (w 0x25544e840f58812 0x1b024e8c755095e 0xd5c2254af390b6 0x2bde2ce843295eb)) (q (w 0x2be615d815b0509 0x263a57dc08d013d 0x934366498f8196 0x1bf61a086fc95fb) (w 0x50c17982bb0509 0xd5c4614aff827e 0x2c0e079810c9603 0xfb4238c4710961)))) (q (q (q (w 0x2c1e12081ea960b 0x2a461fb80c91521 0x236e46d85990f9d 0x20f238bc5570e2d) (w 0x11c20b8c1711292 0x1a4423b447187de 0x12bc34581708d23 0x5c624689550eaa)) (q (w 0x1a2e216861b0ded 0x5c63d981710cb9 0x42408680651055 0x1a44a44b098526) (w 0x22f2584cb091293 0x19431c406980d2 0xa4c084810d018a 0x1efc23883831292))) (q (q (w 0x17c432e861b0f0e 0x1234245848500cb 0x2c361d187be9617 0x2a42587c0c30da1) (w 0x1cd439887290be2 0x26ac3ea4a918c4a 0x101c21a80f30e4e 0x2b2c25684af113a)) (q (w 0x1ce439887290be2 0x1b4c216861b119a 0x186c46687551522 0x8642b24a91885a) (w 0x11b403245658c0e 0x2c241c14065895a 0x11b41f480650746 0x2a1425684af02e2)))))) (q (q (q (q (q (w 0x28f2032cb0b0be2 0xfa40b8c89d080e 0x2a142f8865d0816 0xe8c56581708817) (w 0x2a1425684af0816 0x2a4431280650be2 0x1a2c3aa40658d16 0x189439a406580ca)) (q (w 0x16743e0843882e3 0x14d2205c7cf06ae 0x14d613185a5127a 0x24ea345c24d0379) (w 0x11b625784ad08da 0x1832067c0cf1031 0xd4c50f460d861a 0x215e42b87669277))) (q (q (w 0x1e9e29186790f4d 0x14ae29085230a55 0x24dc33282171429 0xd1a33cc7a70cf2) (w 0x1e9e1be8379004a 0x33449bc0c70c71 0x12bc1ba8438927b 0x18c45828a11142b)) (q (w 0x2b6a50fc021018a 0x12bc2568755080e 0x1bdc5868439086a 0x42408683910042) (w 0x1d4c21685f101e6 0x13a251ec61b051e 0x20ca217c59d085e 0x840228a1f0812)))) (q (q (q (w 0x43408484350872 0x268a50fc0ed150a 0x15f430049a3947a 0x1e7c35484b50a6a) (w 0x274c41480d7028e 0xbcc4e382b3154a 0xac425684690c4a 0x268c4608065043e)) (q (w 0x123c42487d50be2 0x8c01284c68567 0x9c43ae8a1e8a6b 0x15f62478a3d0faa) (w 0xacc54f86250f55 0x1f542f888c100ca 0x196247857d1092 0x28a159c3570c65))) (q (q (w 0x2bfc37a457d87b2 0x25664ac89289183 0xdea4d0c06b1341 0xd7c21c49a38056) (w 0x1024367435f81e2 0xd5c27e8ab68d9f 0x28f6549877a943f 0x21f446c86050871)) (q (w 0x24ec21c4a9181e6 0xfd60b583f49277 0x1ff231ac6350cb5 0x29cc4b1465b8be2) (w 0x2336466884892c7 0x14aa549c3d70ae9 0x6fa54fc7b307e2 0x188454f4aa58562))))) (q (q (q (q (w 0x37c4954ab78f7e 0x149429184e89597 0x24fe2b5893e8a4b 0x2c3256dc12f0211) (w 0x2ade55b8603092a 0x5f257fc0cd0c61 0xef457b417d82f2 0x23bc45d4af79426)) (q (w 0x13fc154856b087a 0x27bc1be4b0989f6 0x3a431c49ef821a 0x208a585c38301c6) (w 0x5142dc4b0d856a 0x83c0d84b118286 0x2c4e0a780730406 0x71258ac3d70451))) (q (q (w 0x2b3258bc9bd00f2 0x2b3625b85030282 0xff258cc00b0201 0x163630c83d10b1a) (w 0x201a1b7c43d06dd 0xce2403c56f06c6 0x42258dc0ff01fa 0x13e258ec10d0042)) (q (w 0x2c7e2de84b70a0e 0x247e0b5891f1189 0x13b2590c46b0705 0x26c40868043008a) (w 0x9ac07e80c09363 0x74400e4b23882a 0x2512592c46908e6 0x141c26c43ef87de)))) (q (q (q (w 0x1b0411288a4928b 0x259a593c1d90336 0x1cb2594c2bb06d6 0x51427f4b2b8d0e) (w 0x127c3c84b2d8282 0x1943a04b2f8942 0x2cce43386929663 0x17962f2840d1621)) (q (w 0x5140a0801511d9 0x23a61d088e891db 0x2cd60a2813f09ad 0x2c422f2c5c50bc9) (w 0xe5a59bc5d90b8a 0xfc451343978826 0x2cee19485829673 0xa2a59ec3cd06d9))) (q (q (w 0x21b259fc6f513d6 0x642818363072e 0x5140a08015001e 0x38415a8b32872f) (w 0x642e68a990d32 0x50400a800f0286 0x21b64bd84da8d33 0x23b4281851d0aaa)) (q (w 0xd5c1a0870d0b96 0x1a4c43988e506a2 0x50409f857b056a 0x3c38283f1028a) (w 0x1c8a4bdc0150032 0x1db448986b30e2e 0x5400781430032 0x2d0634c87050282)))))))))) (q (q (q (q (w 0x1a645a082b712f5 0xc5440287228d33 0x5400786b10d32 0x292428146998032) (w 0xd4442884da92f7 0x18d631a82349683 0x8d2382c48f0e09 0xe0c039806f0cc6)) (q (w 0x1c4c37f846f13de 0x17142588b438906 0x6456386af081a 0x2640f28015001e) (w 0x160c1098849078e 0x2d1629983f10b0e 0x1c3420685c91685 0x123449185570d5e))) (q (q (w 0x3c00c8b450e46 0xf1c04c81e5002a 0x161c2c182131092 0x6434b853307e2) (w 0x79638f8015001e 0x11bc40682c7167d 0x17e42fb82d708e6 0x1bfc09f80150286)) (q (w 0x4042264b3f8e26 0x136c1a0837906a2 0x120c0a2813f0a62 0x6400786af081a) (w 0x14b459f4b43802a 0xa3c1f88b430bf2 0x103458885d91092 0x5400c800f0d5e)))) (w 0x14b638f869903ca 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1040433780048076967),(3,136904097587350),(4,1805979735667294212),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,702641815212294172),(19,1121527164670107874),(20,22542538678277),(26,564567155771003225575670390932),(29,120960776290437),(35,901258132033129809413424119852),(44,13825794191),(50,2072663),(52,3557105669),(54,69827176489039),(56,20856405592772658254225414),(62,19949194611138482535448580),(68,8117490725474106769541),(69,108313439240333),(72,557073),(75,68723436593188),(76,68726255132717),(78,62870046285209169761992837),(87,6789226047684301611095),(88,2150158270771006118239077111218180),(95,100067639189659),(103,55528894210053),(104,108312969494662),(105,846777897163399315),(108,136904701436071),(119,30225949706249592599789572),(122,51682885427219),(131,10133602312),(137,8080475631340185878675),(143,8892375605650314944687),(150,1026940575633997924),(154,9224493560170953719986),(155,972895730301067399),(156,7932928714643804070023),(157,2515298598550835422096582739853378),(158,4726373431238916359465472586301590),(166,238718270792957957),(168,17614319710183555543598510614759227398),(169,20771337619641134942900394858547036164),(171,10773132750418941878276),(172,10773348923201055662084),(180,8707908163811694452869),(182,810742502202318980),(183,1026919682631073957),(184,139099496120360),(185,1026919682362613892),(186,1026919682631049348),(190,2150098843603716459575852614696964),(192,463926292795170823),(195,10846928735012546469894),(196,10847144907794660253702),(197,2068969203979667413389927084244996),(204,67),(207,69825901322327),(208,630792),(210,4685972946511357853718),(211,9298140916629730721940),(212,3691323399),(213,6778798157),(217,71335183677961894102401192),(218,69826572378191),(219,69827377856572),(220,8781695141208258961583),(229,16107839632),(231,1237033),(232,990910128676315293),(233,1220616),(234,8560329682331609587799),(235,1769972931565568044),(239,139654621692029),(242,138553767256177),(244,67627347927078),(245,102266259734690),(249,968378385771700374),(254,8892402627796626940069),(257,454892702174330888),(264,56628540219439),(269,860289795288826018),(270,1144046262788145329),(271,100617462030469),(272,837769598330101906),(278,9297974246605583335548),(279,770127),(280,9150553435095270719608),(281,7583858729),(283,9261094287949012394078),(286,102266460979345),(287,132503634845858),(291,9187518997881305768086),(292,7674638256168252833814),(293,770065),(301,29139474219027),(304,14757656497436332810258),(311,1144052860663316666),(321,68726255394893),(328,74357129229057801099329671),(329,1842020080779714564),(333,72543150028157623897014408),(336,279807395833728110513388732462),(337,855785096552431766),(341,1107989974220185750),(345,56630687858729),(354,69827176046639),(355,68726724976693),(356,69825296998447),(358,66498963579883003948712076),(361,136904768676024),(362,1108009767241474203),(365,68725651234845),(369,32038784983802034472189980),(373,4612194984565687418948),(374,76473265944715673285705885),(381,139100570427549),(382,423386197419933718),(392,140200551743650),(396,77077913371508819166044296),(399,55617339886213690410459230),(400,9076622340315030012066),(404,309519165997544756919495245870),(405,62129789599789),(407,80273342496835),(408,69823657410009289765077124),(412,887298196832829572),(413,896305396087570564),(414,950348591616016516),(415,124804368744580),(419,1459221259950268420),(423,125358017388676),(431,56631157776391),(432,12027736550504854511622),(437,103915996954786),(438,126457663250566),(439,1035947224662728838),(449,15053020595190753755202),(451,923326993851793540),(453,391843405627465735),(454,932334193106534532),(456,47832446869511),(457,986377388634980484),(458,508950742586228783),(459,76473634960693279736823971),(465,8523702366),(481,314470623664994976676175855620),(482,38387453479846891496267846),(484,9076626847213796114495),(485,262474118076930293647676858374),(499,981897982156251301),(501,103915996954748),(503,62129789771853),(506,1062975421308903557),(507,712724),(511,1220695),(512,454892702778163205),(513,56627600588807),(517,10847149437785720930344),(523,125906632220841),(535,495452590235639891),(544,14966907031),(546,999917878962077846),(549,712774),(555,170158797820664997566459132711758869995524),(556,1801492083522560018),(566,15053052129185312030749),(568,7583932445),(573,1139540462795194525),(588,745559),(593,32988905898013),(604,15436906723),(606,37782953708079925550268453),(607,56630687752199),(613,51682885427238),(624,4501505510174121058354),(625,4501505510174120886311),(629,508963389318815791),(633,1040432681274720431),(635,56631426015279),(638,6912925715),(640,508950742452011053),(648,126457663250575),(652,123616465476733269268643844),(653,1121522765952377038),(655,572025878461669447),(658,7181492294),(659,3763527634444456624148),(660,20605184105320900974636625557790441476),(661,16107003984),(662,623996134751885482514404982830),(663,262474118076966323544475885574),(666,59380405968901),(667,144296838723706290810587421937615167987716),(668,262474421489161483201370275844),(669,2292164849161604518157858751168516),(672,13429734148748914294828),(673,13429788193594314162220),(674,128106796458149),(678,1139536614974398628),(679,71637304344289428509073540),(680,1135039063399366828),(681,1135039063399170220),(685,252559716987521837668862337028),(686,572024230469533775),(690,906210496653181138927253831743),(691,13503584177088541343790),(694,981902380337037398),(698,1080995317645164718),(699,1144046262788145326),(700,1144045712428351662),(702,62871780468320326447669384),(703,115461875015701),(704,572017632124526614),(710,77078245480477032814575806),(713,74357498236005667501957255),(715,9076626847213796294806),(721,8523595835),(724,8744567407048492089396),(733,136905774579814),(753,69825297096763),(754,140204712845475),(759,1144045712428294318),(761,972895727079120967),(774,69826371108911),(775,1148549311787319474),(776,8523538487),(788,490917101146767368),(789,1751936540138848260),(790,69825901027369),(791,1769950938648330244),(792,1787965337157812228),(793,4698177577),(794,32038674262801896899411984),(795,1823994134176776196),(796,1842008532686258180),(797,7748447747163028619411),(798,7342659926432953974919),(799,1144011620587798544),(800,69826370846779),(802,1121522215793647785),(805,3252519),(807,3350823),(808,8456732779),(809,14352044320389790793794),(810,1783483730447679532),(811,1819512527466643500),(812,1842030525603495980),(813,16979574904),(814,8456732784),(815,3691397158),(816,140202094755926),(817,3350833),(818,14499618272979467206722),(819,14794766178158820032578),(820,60480052543575),(821,1148554810352263394),(822,3350845),(823,1148550411634647238),(824,1747451636101980164),(825,3252549),(826,3318085),(828,38217860739756093822885803305158148162),(830,3252551),(831,14942340130748496445506),(832,9408695262138332397718),(833,14610298737421724516418),(834,1801489334743490578),(835,125356472975401),(836,68726725247027),(837,6789163018732612755592),(838,8117233976859939176518),(839,80273342496875),(840,307041169708493860410606764060),(841,756685010740740136),(843,1026900988382969956),(844,10939670582),(845,1134987379439861884),(849,1143994578694602878),(852,1080944183911415920),(855,963850593599782998),(856,819735405523927094),(857,1035908187637710950),(858,47832446959624),(859,657604719426961424),(860,11275468809),(863,102266461036706),(864,8523251547150365327510),(865,1040476),(866,54407786769205916978675764),(871,6308945939),(872,486444288650321940),(877,810728206269186100),(882,1085497268072390852),(887,980482667179589947666675122242),(889,8388845585),(891,17047404639),(893,54432134520854),(894,887268506998317097),(896,454900949786730537),(897,631419243840446821342454792354),(898,14362632287),(899,76471790025011701868167220),(900,9150566957442246238328),(901,98965710602249),(903,1148544910854865065),(904,999917878961578119),(906,76171182117838041390874757),(907,69826572509271),(910,572017629976780822),(912,2576128491667288936085707345477676),(917,8560329705973257527462),(921,76171182117838041390874820),(927,8560329705973257527465),(932,103915527094429),(937,1491011),(938,770125),(943,1148522920622260386),(949,8523224525001704071255),(950,8523251547150365376678),(951,828761849185247365),(953,77078245444448234050519202),(954,16912310364),(955,314470321470415540720478142508),(956,4612194980714644938793),(958,846777897163571333),(960,1116972980930379896),(962,563009333827960868),(964,7583858696),(968,981897982156111924),(973,8523849757),(974,981897982156128310),(979,1459221260218761286),(980,8892375604550803234985),(986,1085493419445690537),(988,7584055373),(990,981897982156013608),(992,88859848212345678522023959),(999,56631157776466),(1000,69827377741886),(1001,69827377684535),(1002,16980017239),(1003,68727060807709),(1004,463909248217432086),(1005,56631157776406),(1006,8523849783),(1007,563000534983155748),(1008,1071984270166614182),(1009,572025879736934462),(1010,180241),(1011,2150190453584585897409895756611588),(1012,572008833883758614),(1013,51682885394454),(1014,136901412503606),(1015,34088551882774),(1016,47832917008437),(1017,60480052510807),(1018,69827377725500),(1019,60480052568134),(1020,1040457421158686884),(1021,101167217795220),(1022,8456732792),(1023,950360688592978068),(1024,9408695262688423854230),(1025,391851654649405462),(1026,1040497),(1027,9408884439714182652111),(1028,30240126828564),(1029,563012082741321796),(1030,262470492037476332793191841836),(1031,37782916774036839080493084),(1032,1108003168426844323),(1033,103366442524819),(1034,896315842521899142),(1035,9076653869361651695763),(1036,55528894136325),(1037,38387158331941710465400836),(1038,32989040254996),(1039,33853833920188962826453008),(1040,8781695141206178586793),(1041,7010591510958125162646),(1042,66497856775238581576958099),(1043,8523571262),(1044,1031427681043259561),(1045,20605184100368234123130393486312914948),(1046,59380406312996),(1047,9224371956933029240979),(1048,1044934630963486856),(1049,19949194611137382822494212),(1050,7932928714643804045462),(1051,1787965339640979460),(1052,3556950035),(1053,17614360195764928077450771906454241284),(1054,262471701406067351385574752260),(1055,2271904730338006202848682145497134),(1056,9076766473646993752159),(1057,68725651243059),(1058,1121531562716496053),(1059,69824827506758),(1060,925790),(1061,8523751511),(1062,118478530806414892184436742),(1063,68723033915421),(1064,13221101638),(1065,34088551882790),(1066,75264192533139553281425462),(1067,76775239046120354976940086),(1068,115461875466353),(1069,105015642783906),(1070,563012082606932016),(1071,7583875140),(1072,32989040255012),(1073,2271899778577775274351287710793772),(1074,828762948898160788),(1075,335894),(1076,62871706505693199774892168),(1077,9224412492627606724791),(1078,69219341984054531471556688),(1079,925788),(1080,1148555905367113890),(1081,7583875113),(1082,5369282601),(1083,13355589673),(1084,56631157776439),(1085,30240126844950),(1086,47833453936695),(1087,69824827408439),(1088,8855256880339271475270),(1089,712712),(1090,712745),(1091,131952670539863),(1092,1237000),(1093,563017029805252677),(1094,252559716987521837668862312452),(1095,72846303919357355160314006),(1096,1121499673590669445),(1097,10847144917140509089798),(1098,68723168157725),(1099,753681),(1100,1044961022798503973),(1101,9408947487359112798355),(1102,2515281262251981717995589676318748),(1103,623994323909329235073576566948),(1104,17614360195764928077432756408097587204),(1105,828761849185280148),(1106,71939646596753318401589398),(1107,140200014946454),(1108,4161200166),(1109,74355727132368819156926515),(1110,8523251547150365376681),(1111,47834259308599),(1112,574474000446768720772995268740),(1113,1826908),(1114,335892),(1115,3691053063),(1116,1220630),(1117,117661570228358),(1118,3556835333),(1119,131953609916470),(1120,139099563647028),(1121,47833453879334),(1122,1044961022799282309),(1123,8523849790),(1124,8117513256110117003314),(1125,55528894308390),(1126,1144031964371492904),(1127,1126035161940942995),(1128,1144046262788087982),(1129,4888516330822665503396764843049092),(1130,75264155684703895750516887),(1131,60480052420678),(1132,495452589698629654),(1133,572019281996005463),(1134,1121523316177813670),(1135,1071983720276615337),(1136,1108004270018969750),(1137,138548129792081),(1138,5369266217),(1139,10884056434532395089986),(1140,6241755206),(1141,55531914371117),(1142,1108013067185864867),(1143,9076694401758298259591),(1144,8389378077),(1145,544759510679549845812714553484),(1146,55617339674526364237086783),(1147,1044962122512277637),(1148,851249057237966949),(1149,262460819745340580137078677510),(1150,69827377872990),(1151,75264155684703894810968198),(1152,9076870067985174544455),(1153,105011884302430),(1154,1144052852139483223),(1155,1144052858179518559),(1156,7584202800),(1157,132505513459798),(1158,1121523316177961144),(1159,7583858705),(1160,628947897750361596845895303334),(1161,1148519072331612326),(1162,262470492332655769768214151186),(1163,69827377684542),(1164,1080981565830127687),(1165,9076843046387410083975),(1166,1022420481855627428),(1167,8560320675683117465733),(1168,1085495069048594558),(1169,69827377856604),(1170,8892371100950437871782),(1171,8523224525002509566087),(1172,56630687973398),(1173,8449437547608159715461),(1174,9076874545743393079471),(1175,32947139568993738032529436),(1176,5838921748),(1177,74357498236005667501695111),(1178,56631627399206),(1179,15089733919008287145988),(1180,7010609525906457469073),(1181,279806489139381418887819214852),(1182,1842008535035191302),(1183,74357830281905344760897734),(1184,69827377872958),(1185,69822679752751),(1186,9187519006130528878756),(1187,74357498236005661662543880),(1188,2751700997),(1189,1121523315305283753),(1190,753755),(1191,1108007568553853078),(1192,1121523865061089449),(1193,4161200147),(1194,8523571229),(1195,103366375415972),(1196,463918594536169494),(1197,262470492037476332790507159556),(1198,450568),(1199,450601),(1200,108309143920676),(1201,8412688190593010278548),(1202,13221019656),(1203,6936804533563708219540),(1204,3221561380),(1205,990910679371653277),(1206,990910679371653253),(1207,572019281996062807),(1208,99516138307731),(1209,62870636594536924620849285),(1210,5839118404),(1211,131957436235919),(1212,1144034165945630846),(1213,609136323133309965395194380368),(1214,136904633729126),(1215,65543),(1216,495452587550883862),(1217,76774722469722402436710526),(1218,4161200178),(1219,139102583242838),(1220,138553766846531),(1221,572025879736918076),(1222,1044962115666501687),(1223,454892702778335261),(1224,9408915964910768808070),(1225,8523825231),(1226,631424986976148929156377723023),(1227,68725651243067),(1228,9408965508355497582782),(1229,17614319690375608294463698737041571844),(1230,103366375415956),(1231,450580),(1232,6778568709),(1233,38484316323845),(1234,1220649),(1235,56631627382820),(1236,548905),(1237,12282405021),(1238,463901000940683272),(1239,9298127387684947132540),(1240,56631627628551),(1241,17614096554156082120596519043035627536),(1242,30239858483222),(1243,120960709066900),(1244,62870636594536924620898437),(1245,1044936280432255139),(1246,8560118009301034123397),(1247,549710667369995814319500083332),(1248,59380540940324),(1249,56631426277455),(1250,103915996545052),(1251,139100503318676),(1252,1026939476390346884),(1253,59380540940356),(1254,2751774756),(1255,8560329705974398263431),(1256,14610393321811065978909),(1257,139100503318692),(1258,14942434715137905098818),(1259,14610393321811133169730),(1260,100063880544310),(1261,572013783833829438),(1262,9076653868811761893542),(1263,136903963369620),(1264,5369356359),(1265,6375858184),(1266,1826896),(1267,163857),(1268,1130504673687797908),(1269,99515802632220),(1270,9076798001593969721415),(1271,9076798001593969147912),(1272,139654083887198),(1273,828761848245624980),(1274,68726725247067),(1275,609136625549358428175966994566),(1276,972892981387763859),(1277,1112492474403037348),(1278,1144052860663341242),(1279,9076770979996205637767),(1280,1112516666678870180),(1281,1144046262788169902),(1282,136903559970902),(1283,647236),(1284,712711),(1285,69827377872983),(1286,68726255534157),(1287,1148554809681158351),(1288,14610298740171107565634),(1289,56631426162767),(1290,51682885156873),(1291,655439),(1292,77077581330115492394115222),(1293,75264709141079201391853767),(1294,8523224525002509721750),(1295,255045269985399631134366679044),(1296,119859250946199),(1297,753751),(1298,9408961000904961892502),(1299,8389263389),(1300,91812912341014),(1301,68915560935102388437680260),(1302,69823915520293541906776200),(1303,8892375604550803300525),(1304,6493974569610265034833),(1305,572025879736918108),(1306,712784),(1307,1085497268072390820),(1308,1121526065091354820),(1309,9187519006128649724039),(1310,131949919002691),(1311,7584186416),(1312,9187586560124268249257),(1313,8523538514),(1314,139649251794984),(1315,454892702644117512),(1316,131399223705680),(1317,5839020087),(1318,98412129607718),(1319,1148518521636176022),(1320,7268863942938726662278),(1321,3557007382),(1322,631419546256306113692793381026),(1323,8117513249521168261254),(1324,925763),(1325,69827377520690),(1326,8523538499),(1327,5839020054),(1328,463926291520200745),(1329,5839020053),(1330,8523368657784919343254),(1331,1139548160517439645),(1332,7674638254518985408648),(1333,126457663250599),(1334,9076770979996205965462),(1335,1121499673456427156),(1336,4161200181),(1337,118761350340756),(1338,8523276341),(1339,1108007568621101254),(1340,9076798002144061571207),(1341,122608030015634),(1342,136904097587335),(1343,72846340682231216505757705),(1344,9335137996365948010660),(1345,98967321214996),(1346,6308945987),(1347,1031424932129874068),(1348,117661570228367),(1349,8818399452329718177942),(1350,62129319895081),(1351,1135039063399170237),(1352,572013783363928119),(1353,1080995317645107374),(1354,62871706577752443885592712),(1355,91816133935174),(1356,7932955736241568268438),(1357,13503584177088541343783),(1358,631419546256495266526410383522),(1359,1966187),(1360,139652943691981),(1361,88859848212345678522023942),(1362,70124449861227770748911780),(1363,8560320698775277699221),(1364,1040457421293019305),(1365,423386197889835030),(1366,9371770246591545376894),(1367,9335133486711153532949),(1368,6789194545579406041221),(1369,563017029805056045),(1370,47832447205414),(1371,107),(1372,47832447131668),(1373,9408668240540769599623),(1374,69825901289527),(1375,8523579479),(1376,2576175538225075431371720677081132),(1377,8892407130847169839230),(1378,56629010030633),(1379,925783),(1380,990910678431998085),(1381,1031425481885761669),(1382,609138438938101360918879723692),(1383,8523849838),(1384,69827377897575),(1385,8117414157133615865989),(1386,67405252188283597323616392),(1387,62127776047141),(1388,125358352932996),(1389,6375858196),(1390,32989308690452),(1391,571983915489803958286568579094),(1392,1810519),(1393,609136323133165828765366542398),(1394,98967321214998),(1395,6641535013599545688116),(1396,139100301541428),(1397,423386197420032007),(1398,125908712800453),(1399,44535388880904),(1400,51683154124822),(1401,8523224525002107011222),(1402,843863),(1403,463918595811434566),(1404,846776247694762153),(1405,4219246330294658328979492876386436),(1406,1144011623473594384),(1407,14647012061239258005510),(1408,56630687752230),(1409,5838921736),(1410,630813),(1411,8892168410377017901201),(1412,40878649505574645177769134382422311078),(1413,32039854985043497655132164),(1414,855784546259771542),(1415,671095724884533289),(1416,137455463973027),(1417,55528894357545),(1418,62569253824979094161637518),(1419,70124486732194071538958470),(1420,100065692762245),(1421,7932987261437885997188),(1422,180229),(1423,1121527164602982598),(1424,123315045764143296235012162),(1425,968374535534575763),(1426,532373460936253588940776251485),(1427,8560329682882506645654),(1428,815247201408401556),(1429,1026938374932725846),(1430,1108013067185733795),(1431,9408843898519966613556),(1432,139102583685172),(1433,756685010740740118),(1434,129757943210147),(1435,1148536116573659259),(1436,8389533725),(1437,2535581008154118112601959209320494),(1438,126457864577158),(1440,8707894651363746152528),(1441,609135717046929022269918986320)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2731695,get4 s2731695 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2731695 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee41e38aed10d9 0x14b2436c145027e 0x2c442f5886d0912 0x3c35785c5081a) (w 0x21240f280150032 0x84c2c1452d87e2 0xfc42968b430b0e 0x17144248699051e)) (q (w 0x5400c800f0d5e 0x14b6424848f03ca 0x250418183091675 0x3c00c86b30aae) (w 0x1c8c38f86ff002a 0x154c5a0850290db 0x9bc1c783890aee 0x103443685c91622))) (q (q (w 0x121c24684910d5e 0x15ec0f2852d0e46 0x54007801903b6 0x7840a28141027e) (w 0x212434c83f103ce 0x14240708b3283b7 0xe5c4688b2d089a 0x120c0f0857b0b92)) (q (w 0x76c0a2813f0a9a 0x1c8c24686af081a 0x5400c800f1092 0x160c1d2886e83cb) (w 0x17c41f886ff0276 0x124424384bb03b6 0x79435985571092 0x1c8c00a800f0032)))) (q (q (q (w 0x796311871a8277 0x19020f3c5e50e09 0x160c150852d8606 0x1acc25a855709d6) (w 0x121c34c83f10dfe 0x4ec34b87230922 0x6442481db03ce 0xa82275c015001e)) (q (w 0x18242c183030612 0x214c02181888543 0xdf40d188c10c9a 0xe641a8851d13aa) (w 0x18141cb850309f6 0x173c15085550abe 0x1c4c37f81450282 0x1244243869907e2))) (q (q (w 0x176426f813b0d2e 0x103427585c91622 0x79c391848d0d5e 0x6400788490af6) (w 0x76c0f281db002a 0x4ee23589f48087 0x3340aa882d0801 0x50409f868a828b)) (q (w 0x796241884883b7 0x15da0f3c50f1161 0x88e27f84f90446 0x432150c44f084d) (w 0xce442c439780c6 0x4240618043067a 0xcec0f2844d01c2 0x1a8c2e28043067a))))) (q (q (q (q (w 0x27ac2144401900a 0x183a248c46908e6 0x88c3588177149a 0x23fc2de850f09f2) (w 0xcec19f857b03ce 0xe34200856d067a 0x13ae0218393070e 0x21ba2a6c5150e65)) (q (w 0xcf4032869b0922 0xe34200856d0672 0x17960218393070e 0x13ac35980ed1251) (w 0xe4c1c684010ada 0x266a275c043070e 0x122c508863100ce 0xd141a184070812))) (q (q (w 0x14cc3ed859d0982 0x10c4257440987e2 0x15b4197868f0812 0x153434b83f10802) (w 0x13ac34d857b067e 0xe4c1c3838d0672 0x5dc55a44098086 0x1acc0f388ff0d62)) (q (w 0x10042b6833f0812 0x10c1c98387071a 0x17943ea84eb0b42 0xe1c1c684010ada) (w 0x1b6a0f3c0430726 0x79c34985e5161e 0x10a423487848813 0x10c19e83390812)))) (q (q (q (w 0x1a4c2f286db029e 0x1aca204c53303ce 0x4b43998507151a 0xcfc2bd85f10812) (w 0x1a4c200856d0672 0xe4c1c6838703ce 0x19434d412d8086 0xe34200856d025a)) (q (w 0x4b60218393070e 0xce42288ae10845 0xe34200856d067a 0x4b40218393070e) (w 0xd4c4738188825b 0x13e40ca851c8313 0x119400d41e78a06 0xe1e25b83630b72))) (q (q (w 0x10060868071021d 0x102613182af1255 0x10c64b8841105a9 0x130615881930379) (w 0x13ae13182af1575 0x26c428ec0c70c5d 0x1514213454d896a 0x19c50f454594e6)) (q (w 0x2c0c3cc456d80d6 0xfb423784b08bcb 0x18be1b1893e8c1f 0x43a320c4731445) (w 0x11fc376864d8196 0xf4564468b8f9a 0x2941e9809a8d33 0x193237fc13307a7)))))) (q (q (q (q (q (w 0x152426a464d80e6 0x1c162a282d28a93 0xa82389c48b0871 0xe4150471b881a) (w 0x1f1a150c40d007a 0x32c404482d90de 0x7ac1688a9890db 0x47c13588cf032a)) (q (w 0x1ce2460c5c901fa 0x30c0b188ff916a 0x23fe06188fe9257 0x1d9c47f82b50271) (w 0x1d4406181471012 0x9e412a80390d46 0x23fe0a380c30ea2 0x1ce40af82b50b2d))) (q (q (w 0x95447f80b3116a 0x20243b385cd04f2 0x30c0a3892b0ea2 0x116c1ea8aec91ff) (w 0x172420683310892 0x13e41ed84428663 0x31c3a843d58b92 0x1ce434181630c62)) (q (w 0x1cc03383ed0912 0x43458e84b1095a 0x11a43c387bf0212 0x23fc20680e1084a) (w 0x110c1f284b08887 0x23fc206842508d2 0x15ec31f85948887 0xf5c1ed84448c7f)))) (q (q (q (w 0x1b341fc863e888b 0xde42f984a887f3 0x234388809e8be7 0x7641208227137e) (w 0xf9c2bc847908b6 0xfc43e3863f088a 0x24436685f307c6 0x11a4269834114e6)) (q (w 0xf422183310a8a 0x23fc2068427084a 0x18c57d408d8e46 0xdec0ec8241044e) (w 0x26b2120c3510bde 0x58c39c844380e6 0x17343b388950ea2 0x51c3d88241089a))) (q (q (w 0x29c31842418dda 0xdec351806700d6 0x114c1a883690d06 0x9042e48ac3089a) (w 0x2c141f187c70c7e 0x11cc258886f140e 0x1b343c387bf0dda 0x256a120c7cd0122)) (q (w 0xf941f68453014e 0xf9c351806700d6 0xd8c1b4837b06f2 0x1efc2e4844d06a2) (w 0x111601e83410f0e 0x18fc2f7822714d1 0xfc439c87c704a2 0xde4031807307c6))))) (q (q (q (q (w 0x244366835106f6 0x218408284568a8b 0x58c3a882571012 0x1efc039806b0e72) (w 0x115e3d881470f0e 0x1a7434185410275 0x31c06682dd0c62 0x1ce22a0c80910c2)) (q (w 0x15043a88163135a 0xdec1f283ed06b6 0x1d9c22b878906fe 0x9042a2844d0b9a) (w 0x51c3c387bf0f9a 0x134c01e83410976 0x10341a484450f62 0xd043c4865c8483))) (q (q (w 0x113222bc2410be2 0x2bb4049823b162a 0x5dc23d82ed0b4a 0xa5c3768a6705fe) (w 0x41406582d70fde 0x1c8c12b880910c2 0x114c4734093881a 0x13bc1f3820d030e)) (q (w 0x16542aa83d70bde 0xfc41f687c704a2 0xd441bc83e307ca 0x1efc3b385cd089a) (w 0x1ce43d883410f0e 0x58c0af87510126 0x115c03980670e72 0x107426981470482)))) (q (q (q (w 0x11141a080910d9a 0x24e206808d0692 0xbdc3a884a30dd9 0x1d420c3c2d705e6) (w 0x16e412a827d04ea 0x61e0a381868477 0x27c42ca81fd160d 0x179c57683db079e)) (q (w 0x1c8c0c386010bd2 0x234241841d09a6 0x7f61ed83f8830f 0x11cc37681330249) (w 0x7f41f38463095a 0x27c43e684830d9a 0x120c1a0809109a6 0xf9c230823a824b))) (q (q (w 0x49416b89f103fa 0x24c241843b030e 0x10340a380910d9a 0xd24267834111fe) (w 0x24e046841d09a6 0x1ce43b381791399 0xef40b1899d101a 0xb8425684b10ea2)) (q (w 0x1e1c3df82df160a 0x2032092c2d7028e 0x25a410781f10342 0x25fa0bcc073035a) (w 0x1a0c0c3c63100ce 0x1efc25883ed03fb 0x31c06683b90f0e 0x1ce40b1875104f2))))))) (q (q (q (q (q (q (w 0x11e44bc83b902f2 0x17742ef81250dda 0x1f342fb86890bfa 0x1e1c3df85310a8e) (w 0x23fc4db8469028e 0x12408641258126 0x31c57f417980ce 0x193c0bc8aa31012)) (q (w 0x85c2b386ad0d4e 0x11341a884ed09d2 0x1d4425684831386 0x51c3c381a302c6) (w 0x8ee2bd8469081a 0x11342ca82250bdd 0x12b4258848307c6 0x5fc11587671532))) (q (q (w 0x51c0d6896902ee 0x1cc2da8469081a 0x1b943d8823b0e72 0x49426a85a70966) (w 0x49647f8093136e 0x155424189ed09d1 0x12c41f9863f095a 0x1b942d384b30f62)) (q (w 0x4941da83a909aa 0x23fc4db8469081a 0x26dc234882d0126 0x20b2049c8ff0126) (w 0x1d9c22187390a26 0x51c2e485cd0f62 0x24c26889b708d2 0x2a4077412591fe)))) (q (q (q (w 0x100c1bd810d0056 0x1ce41a88073116a 0x1f1c2418513089a 0x12c443784ad07da) (w 0x12ec20681470f0e 0x24c26889b708d2 0x27ba11dc12511fe 0xfc4241824180e6)) (q (w 0x14243e389f10e72 0x8ec3d8427d8a0a 0x1034049812504fa 0x260a092c1cf0127) (w 0x28fc32e423b81fa 0x20ec16e81fb03e2 0x95c43082c3060e 0x31c11d876714e2))) (q (q (w 0x1d44086810900d6 0x49439c816302ca 0x3840a387870f7e 0x28a427f41258126) (w 0x58c28488570ea2 0x24c21e843f01c2 0x4943d884b7011a 0x49649989f6811b)) (q (w 0x38404688670e71 0x10b4343408d8126 0x5ce34381728127 0x5ca13ec9a70f61) (w 0x5ce0468739085a 0x14cc16c8897103d 0x1e143ef89691626 0x26dc34584690f7e))))) (q (q (q (q (w 0x1d440b781ed00e6 0x5cc01e80390126 0x23439c87a5028e 0x5be20689628127) (w 0x143404f82270aed 0x5dc28184ff049a 0x12cc25a865f0f62 0x1bc26286cd0b3e)) (q (w 0x10f43b3810d00c6 0x1c8c0708b1b087e 0x29c351409f8682 0x5e410a8369111a) (w 0x197c4c2844d163a 0x17243c384a501d6 0x13142cf84b50f62 0xd040d1840d028e))) (q (q (w 0xad450e4173807a 0xda4351826b05c3 0x173413e84a5089a 0xe9c04f81730ece) (w 0xd3c1c283890766 0x1e94206814702de 0x1d9a04fc03d0682 0x1d44376886d05c2)) (q (w 0x1a8c40a80d5016e 0x1c8c2e4844906d2 0x107c01e840d028e 0x1e940a3827d013e) (w 0xf604680930682 0x27a0b7c27d0f49 0x23401e80e11172 0x11a4416403d8126)))) (q (q (q (w 0x1a8a04fc40d0846 0x1bb406a82b50272 0x9e416f876704aa 0x5ce061827b1012) (w 0x9f60c184f71151 0x65c22480510389 0xb862e4850d06d2 0x9f432a88370211)) (q (w 0x1e1c3df84c5068a 0x93c17087b1096a 0x4e416d853f0ece 0x11a435186ed0f0a) (w 0x35c140827f01ba 0xe40b987510846 0x27c20681470186 0x2343d28093007a))) (q (q (w 0x5ce01e840d084e 0x27c0b986250f99 0xda4556409f807a 0x21020b9c88f143a) (w 0x5cc35189f106d2 0x7ac2b9897882e7 0x26dc23e84790a06 0x1db437685b504d2)) (q (w 0x5743a8885b14a6 0x10f411d81610072 0xad42e6872301c2 0x5740b9427d832a) (w 0x9f450e8af304d6 0xad42e6840d0e46 0x2a8c1b884b082e7 0x15344db864908d2)))))) (q (q (q (q (q (w 0x98c3a882790186 0xd14147878704aa 0x150a13ec4b51362 0x120c255884908d6) (w 0x18c422686830d3e 0xd441b883550c6e 0x1a8c0f684ed014e 0xaa409c859702ee)) (q (w 0x1e1c3df89b104fa 0xad42e681a3081a 0xd141a189c1096a 0x7aa09cc7a5028e) (w 0x165c42d82691046 0x1734391813902ba 0xdcc54b4139856a 0x216c13e810d054a))) (q (q (w 0x4e4070823b02ba 0x5cc3d8816f096a 0x68c0a38723056a 0x27ba09cc5cd0f4a) (w 0x5be1b9837113ca 0x24c01e8139013d 0x19c45b409f811a 0x12c423489b68273)) (q (w 0x75a0b9c4c506ee 0x85444986490602 0x5cc2cf84b5052e 0x1efc084810d0186) (w 0x1e9407581390346 0xf404f8767028e 0x1d9a0ebc08d0126 0x5ca11dc09f01d6)))) (q (q (q (w 0x424086859f0186 0x51c0eb823b052a 0x1d9c046803d0f4a 0xbc449c41d7813e) (w 0x3143a886ed0576 0xa5c17f888d018e 0x167c25a824d052a 0x30c03781730d9a)) (q (w 0x1e1c58e8109021a 0x72407581390346 0xf43d2814703ae 0x27c3b3808d0126) (w 0x23625b872a807b 0x24e05980bb0241 0x27e095845f0231 0x3b42478a150219))) (q (q (w 0xf601e87990177 0xd1a08cc41113f1 0x12dc4a241738736 0x104406b84248393) (w 0x16ec50d8b1e83af 0x18c0e9423b896e 0xe141c7848084fb 0x89e113809484ff)) (q (w 0x229216dc5330b05 0xb8621e8b2711a2 0x1d32176c35b06f5 0x20143a843478c3e) (w 0x1d2a1a3c34706e7 0xd1e3a683470c4e 0xb542dc846504dd 0x250409788fc874f))))) (q (q (q (q (w 0x30613680c0825f 0x2dc22384610b71 0x2f42dc40b78166 0x1094213845d0662) (w 0x12dc2e4840d016e 0x2f62e4862e816f 0x2da136c89b1539 0x78c1104331801a)) (q (w 0x140c09b85b90aee 0x29e41b48461165e 0xe242e4840d13fe 0xe43fc8a82826f) (w 0x1b6c1a684270186 0x103437a8331026e 0x14245414137896e 0x108c06183b509aa))) (q (q (w 0x4dc3c88aed14e6 0x2b9209bc4b7081a 0xd8c07083d50a12 0x1724206813714da) (w 0x5bc3c44137896e 0x1034392807310e6 0x1d2a0b7c74b0b92 0x2fc23341e583ca)) (q (w 0x2bb42f585b9119e 0x9b40af84d9083a 0x1d2a05fc509096e 0x201c05f433186e6) (w 0x142425b85c9081a 0x1b6c37a81e50662 0x12dc09b89cf11ee 0x1fa205fc16f0a12)))) (q (q (q (w 0x4de075830b092a 0x1724136816f8ea2 0x1b6c460873b081a 0x14143d489cf11ee) (w 0x79637a84b7017e 0x1cc24a894711f9 0x5b42d484d90682 0x12dc2e484bb0366)) (q (w 0x1c9405f85050af6 0x2032136c00d03ca 0x6840d885a30592 0x114c0398495140e) (w 0x28dc1a08aed028e 0x9b40f6854b09aa 0x2f425b87470e7a 0x79439280bf0a0a))) (q (q (w 0x6b444c837a84db 0x19bc0bb835100e6 0x137c25d87510d8a 0xb26282857b096e) (w 0x5b423480390851 0x1d3c298854b1246 0x12ec38386e509b2 0x14142bd84b709be)) (q (w 0x7bc4a186548073 0x6b439d852d0cfa 0x6742aa8361035e 0x249427c83bb02ee) (w 0xda4039837b11ca 0xd041a686db007e 0x103421687470072 0x141425b85c909be)))))))) (q (q (q (q (q (q (q (w 0x79439282c904da 0xf7c1134039817e 0x7960338630817f 0x9b64f7822780d6) (w 0xa5c14a86491125 0xcc618589408593 0xdce2df844f14ed 0x11321d4c495095d)) (q (w 0x2a8214fc5b7053e 0x4dc39d43e7870a 0x2f628280bc87f3 0x25ca20fc5650c15) (w 0xc2c39d443b80ee 0xd1c2e78450887f 0x5be310816e868f 0x5bc39d80ff149d))) (q (q (w 0x11161a384950ea2 0x293c15189030ea1 0x1cea224c2b501fe 0xd1c222844902de) (w 0x1cf4200809082df 0xd1e379806f007e 0x5bc222c6250e9d 0x2ba4402874a82df)) (q (w 0x163411488708893 0x2041fe831107a2 0x4cc051809b075a 0x16c02b844c88af) (w 0x1aec126807508ae 0x120c23983470daa 0x1d3c1f888490962 0x171437a8449081a)))) (q (q (q (w 0x29920b7c16f0e96 0x18943a5444986d2 0x1d2c3e8844488af 0x23f4270836088bf) (w 0xac44e837b0bb6 0x1a1413086390192 0xe0c087810d0152 0x986341867d0cce)) (q (w 0x1c940c982b511a5 0x7b4130806300e6 0xc34185880d0e76 0x1d2c3a3873d08be) (w 0x7b62d1803f0016 0x12540f6846b0889 0xfc43a583e504a6 0x92c35d8755095a))) (q (q (w 0x7b621683a9092a 0x173413580fd0551 0x6f406889b688c3 0x118436d80771562) (w 0x11cc222446388d2 0x111e4f28446888b 0x108c23dc3e7069d 0x36c57344a38076)) (q (w 0x1c059833a8957 0x22ca003c37314fa 0x7dc26344c588d2 0x134623486c2899f) (w 0x15f2269c4f70c11 0x1b540ca8a6b0266 0xad44e8844d08c6 0x93439d86310b9a))))) (q (q (q (q (w 0x104071806300d6 0x43c39280e101d6 0x7b436188b50212 0xf8c1f986bb092a) (w 0x10343a3873d0752 0x1b54099843a8083 0x94407e86db088a 0x1d2c35d872507f2)) (q (w 0x2124125886707c6 0x12540f683a90d86 0x79434143f981c2 0xf8c047809c83cb) (w 0x7b41d481310db6 0x29c36a8063092a 0x19c39e88330156 0x1f9435d8b1d021a))) (q (q (w 0x1aec36a81330082 0x275c4e8408f8fca 0x3145828631013b 0x2c740868067011e) (w 0x23e02087470e7a 0x12c055c965136d 0x12b44e884690c62 0x32424a87470e7a)) (q (w 0x23c08280a90186 0x3ac39d41318082 0xdec1a8844d0b9a 0x41409880e90802) (w 0x1cf402083f9011e 0x1d241964041881a 0x4c6424845e811f 0xd041bb81d3136d)))) (q (q (q (w 0x434074826083a7 0xcb6424845684c3 0x294053807f0db5 0x9840998063044e) (w 0x23c423586d50d06 0x168c147832d0e9e 0xf9412983e30d86 0x1cf43a387550752)) (q (w 0x21243a5824b0d76 0x10b40f68131087e 0x1d3a020c0410906 0x1043a884730c36) (w 0xc5408041318daa 0x986524861883db 0xc74191882503d9 0x1d2c1f8853304c2))) (q (q (w 0x9b434141ed8c42 0x29c41787910772 0x171420687470e7a 0x26da136c0410ea2) (w 0x7b43a1431d869a 0xfc413686db063a 0x1d3c2e286210e96 0x12ac02087510c36)) (q (w 0x288447c812883db 0x12ac36d831d0e86 0x9b6310874a8253 0x1d3c36d80370252) (w 0x17ac2f685d90c36 0x7b44db80410ea2 0x89c08640378956 0xee43418037014e)))))) (q (q (q (q (q (w 0x3840f685eb0f22 0x1043a887470e7a 0x1a0c11380aa806f 0xd443a3873d0772) (w 0x1e442f5882e8157 0x113425580a70156 0x1043a885c5006e 0x4cc38540ab881a)) (q (w 0xbd4042812b06fa 0xfc429982610622 0x1bd42f586210e96 0x1d4430d874f0b8a) (w 0xc743a183510082 0x7bc0ab40858956 0x14cc43984c30b0e 0x24d410b856707e2))) (q (q (w 0x190c35584b50fee 0xd8c329867f0e8a 0x1d0c04287910772 0x2ac36d801f063a) (w 0x12ac01b844d06a2 0x171420687470e7a 0x1043a8861b0e9e 0x1740b78ae4806f)) (q (w 0x216020875101c2 0xf8c099823d0145 0xd1c08a89ef0d76 0x1c942f5846700e6) (w 0xd9402a816f0f22 0x214226806100b6 0x103437a803714f2 0x1d4430d874f0b8a)))) (q (q (q (w 0x4cc43440378082 0xd1c4f786bb07c6 0x1540b7872500e6 0x214226806100b6) (w 0x1d3c2e2840d14f2 0x18602087510c36 0x21643a81d30c65 0x84c04c83c71365)) (q (w 0xdf42c3858300de 0x1d2c1f885331092 0x1d1c39e80850c42 0xe43a180410ea2) (w 0xe61c2835106da 0x154409981cb076d 0x20cc0538100810b 0x1cec09c8109163a))) (q (q (w 0x2ae070811b0e7a 0x22416686210109 0x1b6c043834b063a 0xe422680ab01fa) (w 0xdc1c480610956 0x186c3a785c5081a 0x9b201bc0410ea2 0x1043a884831092)) (q (w 0x1d3c237846b006e 0x1043a881310c36 0x1c4ef403788d2 0xe6206844f0076) (w 0x1a0c030c3e5142d 0x21e1138682810b 0x8942bb4089818a 0x4a6066851c8157))))) (q (q (q (q (w 0x171c30c85b10549 0x55e1dd8af68263 0x5be16581ff0435 0x8e06680231011) (w 0x18c20e9c4df0cf1 0x1e0a074c0e301d2 0xa7431d41ed80ca 0xab20ffc263050e)) (q (w 0x172c0cd81b9044a 0x86e07e88ba8373 0x1cac27d82ad07ae 0x10442dc82d10026) (w 0x9862e584b704c6 0xb3c13080d703fd 0x172c20885b905aa 0xa2a0ffc263096e))) (q (q (w 0x135c104826181ae 0x12dc0cd81eb02ce 0xa760ff801904c6 0x185c26b854b0155) (w 0xaa42dc81eb0502 0x2cc05c81b9055a 0xf5c0ff801904c6 0x12dc14e84fb0e56)) (q (w 0x82414540b98b96 0x6e2104c16709ae 0x2e410481eb0436 0xa7439584fb07ae) (w 0x172c009801903fe 0x5a05cc263096e 0x16e42078aed0a92 0x22ec02f82ad05a2)))) (q (q (q (w 0x28bc0f5826309ea 0x172c47684b7023e 0x273434941ff8ad6 0x6740bb814702d6) (w 0x136446283388437 0xa74554821a853b 0x2e40ff84ff033a 0x7fe2e588ed096e)) (q (w 0x67419d816b0539 0x2e425b84fb09f2 0x1aa210dc5cb11da 0xa740b582cf825a) (w 0x82420d84d885a3 0x185c3af85b902ce 0x17c0dc82ad11a2 0x12dc168819d0e56))) (q (q (w 0x172c47680b904c6 0x6e610d81ff0436 0xcec49281771399 0x51c0b1816b0d26) (w 0x6e405c829d05a2 0x2a94349416b896e 0x162c1a883410c66 0x2cd459684d909f6)) (q (w 0x4fc0a080430e32 0x12dc05c816b001e 0xda42c940b98b96 0x6e405c816b8b96) (w 0x10c38c40b9896e 0x23bc08182a88373 0x7fe13185cb055e 0x204c3b6831306d5))))))) (q (q (q (q (q (q (w 0x13c413182af03fe 0x7fe05c85050372 0xfd422e83b50021 0x11f408b4209863a) (w 0xe1c23283490852 0xcec07e89710862 0x103440a85b90412 0x172c0ff836906c6)) (q (w 0x14140dc8263096e 0x24b456641178172 0x267445182e706d6 0x6e413185cb055e) (w 0x35c08b80b90a0a 0x8262f6870283ff 0x86e137838f0aed 0x216c1b5816712ad))) (q (q (w 0x14140dc8225053b 0x12dc2e5819d0a06 0x98c4ee80b9022e 0x102208bc5cb033a) (w 0x141408b82cf01be 0x249a05cc1ff0172 0x2bb426a411781fe 0x7fc2a781c883ff)) (q (w 0xab628384b715da 0x8ea161c2c3125d 0xdc44bd423b8a0e 0x1674259843706a2) (w 0x1fea168c4c70986 0x1bd437882bb1172 0xb5607587ef158a 0x248428688670de1)))) (q (q (q (w 0x1c6430182d50e1a 0x1be417f80eb0086 0x1fda021c3150622 0xa5a16ac9351536) (w 0x2402188c2951126 0x86447e432d8966 0x24840dc43478fa2 0xdbe02f836e8697)) (q (w 0x2c3211dc4df0475 0xbbc57c43718626 0xe1e06f891e86ef 0xf5214ec3130539) (w 0x16b410443b586c6 0xb0e29082c28413 0x96a1dbc3530e25 0xe7444e425b818e))) (q (q (w 0x79e2e581e6873b 0x2c2201ac0dd0069 0x1cc2b643d58b96 0xfe6542893a87eb) (w 0x100642d82b51159 0xb3a089c26b0225 0x11542fd44098022 0x216c15244118bba)) (q (w 0x204093441b855e 0x10c615f894a8853 0x147a21dc0650f19 0xef447e443f8782) (w 0x1ed40f543bf877e 0x20ca222c5b504d2 0xe2c58e810901ea 0xe2e239848f021a))))) (q (q (q (q (w 0x115e10a821909dd 0x5ce1be817306f5 0x6fa111c8bb0445 0xaec0b184170d7e) (w 0x117e273858088bb 0xaec0e288310005 0xf560ca83d48007 0x11b2231c3eb12ad)) (q (w 0x18c431c84659422 0x23d44ed446d9066 0x20d2255c357091a 0x14426044b384c6) (w 0x7421b8c3710d36 0x23ac0db44c188fe 0x11ac25644e18a7e 0xd1e246834689d3))) (q (q (w 0x1043a8886f04d9 0x2bbc1be4037806e 0x1a943538665044e 0xdc3a0426d8ace) (w 0x1d02277c885006f 0xa0c1bf40418082 0x3b421c42838686 0x103400389c88687)) (q (w 0x289421e8aa8800f 0x15d4438861889e3 0x1aac1f8841e89eb 0x12344c983a90cfe) (w 0x1d1c39e85db09be 0x1f543a7846f08d6 0x17ea27bc48d095a 0xb0e2ed89230586)))) (q (q (q (w 0x1c9227bc4f70ea1 0x127437d44ef89de 0x13dc020451d81da 0x65452780418ea2) (w 0x1e4019816889ef 0x6fc51682450402 0x142402f8a5502be 0x1d2a0b4c1951552)) (q (w 0x10438785b710b2 0xbc12181bf0a1a 0x6f2017c1950066 0x244a019c1950486) (w 0xbc100c6db04d6 0x13dc0ca803300a2 0x144100402f8082 0xb44299874e8067))) (q (q (w 0x1b6c07f87411662 0xc643a5870f04d6 0xbc0a3815d0066 0x1d0c07081950b96) (w 0x1bd402084f702d2 0x15c42208618805f 0x16d413481eb0e06 0xbc3af88ad0b62)) (q (w 0x65402085cb0dea 0xbe27782b509ee 0xce0f5887110d5 0x17da020cb1d0a71) (w 0x5a623784a9073e 0x112c07686cf0081 0x288c237846b091e 0x1d3c01787450e8e)))))) (q (q (q (q (q (w 0xbe01b842d1662 0x1cf4079838b1445 0x2cc43a7802f0e76 0xc42017c037085a) (w 0x7d431a403784be 0x132a020c5830b0a 0x14420d2c0f3034a 0xc0429b41f587b2)) (q (w 0x9161b5802e8403 0x222a134c2f3005d 0x35c1b842d18742 0x1afc543821f08c6) (w 0x186210fc71f082e 0x27a42aa87cd0b56 0x120c2178a910512 0x1f6c1ab80c305fe))) (q (q (w 0x1ebc35a89591252 0x11740de850900c6 0x1afc0b182bb01e6 0x1a6a179c71f082e) (w 0x1dbc1f580d7031e 0xa5c12a82850512 0x19407982f302ee 0x8b2179c1630576)) (q (w 0x1c7c1b58b291026 0x87c3b243198576 0x87e032816305e6 0xa8c07089070fb5) (w 0x98c489837710b6 0x1ebc15d871f085a 0x1bbc13642f380ca 0x268430284070c62)))) (q (q (q (w 0x10e421b84fd078e 0x230c0c1887d11b2 0xbcc3b280f3097e 0x1ebc1ab821f0f46) (w 0x60e03287830f76 0xc6210fc0651209 0x2ca2179c1970322 0xdc6032871f07fe)) (q (w 0xdde13183770801 0x3d40268b1d1119 0x68c3c184390996 0x2a2207ac0f309be) (w 0x1864114820907b2 0x87c2e183170ae2 0x83411c80f50906 0xddc3b2837103b2))) (q (q (w 0x19438f842d05e6 0x5dc58087ae81eb 0x82607a818300ca 0x1d940c681930631) (w 0x19407a81830412 0xdac1ff899c81eb 0xa8a0c1c7650e3e 0x8263b282af039e)) (q (w 0x30c14481471399 0xabc131820902ee 0x60c39b87650626 0x82606b822c8307) (w 0x1a1a0c1c18307ed 0x1e5c13189af1596 0x7cc14e8686841b 0xabc0c18797041a))))) (q (q (q (q (w 0x257439b871f0eca 0x2720c1c73700e6 0x178420f420d8342 0x32441b8866843f) (w 0x836039820d116a 0x8a648e8aa70519 0xb3a116c3070ab5 0x35416742f38892)) (q (w 0xb644cb431781b6 0x17d437e842a8633 0x854450437188d2 0x85612b87ef052e) (w 0x213c16f84731085 0xdde03287c485bf 0xb3a157c2af005d 0xa8a1c5c0ff01fa))) (q (q (w 0x4821f5c05300a2 0x26ac017409f813e 0x7e60fc827a8243 0x60a1ffc2dd036e) (w 0x6b207ac79701ea 0x11bc56044178292 0x189c30f8576885f 0x12dc44f81c8886f)) (q (w 0xb0448644418a0e 0x118e0b6844088bb 0x187c25fca0b0ecd 0x12dc01385550eca) (w 0x1122277c7570a0e 0xab2092c369024a 0x2dc3ce8aed0232 0x4941da86f90d62)))) (q (q (q (w 0x12dc283845d081a 0xa8446240b78b7a 0x13bc28384b7016e 0x33405840b78c46) (w 0x46656387608163 0x1d9408c866b097d 0x188c05b844f0eae 0x141c25b80270aaa)) (q (w 0x4662278756816f 0x163c4dd844507a9 0x12dc283811f0572 0x67431e8a3a823f) (w 0x91e46a8246824b 0x17ac50782ad0035 0x12dc2de88cf0436 0x2e423181dd03b2))) (q (q (w 0x6ce2a981b28437 0xb82150c3d107f9 0x1914554824709e2 0x141c25b82b9032a) (w 0x47e08f8644855b 0x28ec38a821b0719 0x12dc21b88d1070a 0x187c31181b90a0e)) (q (w 0x237409288ba8437 0x86c0cd8573044a 0x49615b890d089e 0x5b41c2800b0445) (w 0x28e40e48733040e 0x66e28384b70b7a 0xe3c0ee826f119d 0x67445d81b3059e))))))))) (q (q (q (q (q (q (q (q (w 0x13ec27c8349069a 0x12dc2de81250336 0x188c31380b90a0e 0xadc28382d30c3e) (w 0x47c1564125816e 0x2de05b812511be 0x16d439f843d048d 0x286430a82a5023f)) (q (w 0x25440ca82b90b7a 0x47c15141258a1e 0x65415c85bd054a 0xc8208fc50f12a2) (w 0x66e0ca81b90b7a 0x67610283230141 0x7ac0ba82cb12cd 0x1e445880b3033a))) (q (q (w 0x26f40df81c500a2 0x280c0ca81b90336 0x16d450e80ab07be 0x47c11288d10e7e) (w 0xae428780b7024a 0x2c5c0ce840080f3 0xae40dc819b037e 0xf641e6811f032a)) (q (w 0x143c4a8843d1176 0x208445287e100be 0x143c15c819500f2 0x1d9c425876080f3) (w 0x187c03c811900f2 0x137c160885480f3 0xe203cc0790a1e 0x30c1b840ab8946)))) (q (q (q (w 0x2ce0a787850da2 0x1de208cc3ad0541 0x188c3b240b38166 0x4960328756823f) (w 0x11bc47283451079 0x12340da84a908d6 0x1943b2861f0ece 0xfc43ac875d0ea6)) (q (w 0x11a405541758e4e 0x6e430f87671466 0x5d43ab840d0eb2 0x47c05b80790ec2) (w 0x113c51a87568157 0x2ae3b083f10156 0xbca08fc079110d 0x9ac09e41758716))) (q (q (w 0xea09ec38b02ea 0x10343e3813d09a2 0x2ac227861f05a6 0x2ac15b811f0f26) (w 0x9dc2cd85f8823f 0x66e0e7844682eb 0xadc055419d87e2 0x11a424a84a88367)) (q (w 0x1ce409e83f10076 0x187c227840d05a6 0x6cc08f80ab00f2 0x6d6343802e827b) (w 0x66e227840d0335 0x98c44884f306d5 0x66e1f8819a8437 0x6c4107804d0a5d))))) (q (q (q (q (w 0xfc4039837d1196 0x66c09e41b1829e 0x1e2a09ec5bd023e 0x66e05b813d110a) (w 0x1de416c82dd0361 0x47c1f884df0a56 0x88e4428a048363 0x66e09e819b0362)) (q (w 0x47c09e861f1199 0x1cb20cdc0790336 0x41c49341b1958e 0x30c06b8073025a) (w 0x98c0dc821b1456 0x4f40cd802f0362 0x2ac03c80b70366 0x5e40c54079823e))) (q (q (w 0x1e631380788157 0x2bc205bc26704c1 0xaf44f9411f890a 0x1f1c1a08232827b) (w 0x1bc57e81c68337 0xb0408681b180c6 0x6fa0d9c50f007a 0x6ca0c8c1910472)) (q (w 0x1e40cd873901e6 0xb044a5419b8c4e 0xed40ec84368367 0x12dc283823b0882) (w 0x113c313840d007a 0xe401d847b0c46 0x66c3cc840d089e 0x14cc175419b8e46)))) (q (q (q (w 0x4c15e82208437 0x1e414785bd13ee 0x23444fe81350366 0x17fc2a981d903ba) (w 0x141c11d890d09ae 0x86c3fe4013896e 0x11a41a085cf0f4a 0x4c31387c70336)) (q (w 0xebc20c841d007a 0x108a009c6270336 0x4f209ac40d089e 0x66e017813d81ba) (w 0x1c00984c50269 0x4c01e81c90e46 0x6cc39c4007889e 0x7243d28257131e))) (q (q (w 0x36c3768079007a 0x113c00380df005e 0xba003c0130e36 0x2ce4376813d0166) (w 0x6cc3e387390a66 0x1e942e787fd0c4e 0x2ce01e80130392 0xb64063817d0405)) (q (w 0x5143bc8ab905ba 0x2ce4376813d005e 0x1d4c31387c70a66 0x1f3403987bf051e) (w 0x1e9403c873900ca 0x1e6401e80130392 0x1c2f24013800e 0x17542e881b100f2)))))) (q (q (q (q (q (w 0x1e01e80b30026 0x1a009c35906f9 0xd6421c40b38c3e 0x115434840fb81f6) (w 0x2cd4343413d895e 0x23b427d842d0b12 0xb3c19d80d90a16 0x10c42de8693067e)) (q (w 0xf5c2e9802681b3 0x16cc20687ff1176 0x3644b680df0d32 0xaf43ff402783ae) (w 0x3664b680df0d32 0xcfc167850b13ed 0xa3c2de802701b2 0x9e0eb843100f2))) (q (q (w 0x140c1a7861307cd 0x10341b989ff026a 0x1b4a06cc00b0b7a 0x123443387350fae) (w 0x60c0038b2b01e6 0x10c403c86230c3e 0x28aa0a2c5070a16 0x5120bec9c90b6e)) (q (w 0x174c06c817d01ba 0x141c013800b0862 0xdcc30f83e681b3 0xd3c4e480dd028a) (w 0x2c06c85b30846 0x211206cc507004e 0xa040e4417d8b7a 0x36442241b18856)))) (q (q (q (w 0x2bb40d840d98b7a 0x22bc59541b1921a 0xda41b3840f0362 0x101406c8351004e) (w 0x5f20d8c0790862 0x9c06c8369028a 0x9e0d8842501ba 0xba06cc2bd005d)) (q (w 0x5c2044027804e 0x60c3e98078828b 0x187c00386230862 0x1cbc519873482fb) (w 0x2434003817d0d0e 0x189c311861f0306 0x9c2348431057a 0x6c0a24027805e))) (q (q (w 0x35c0cb82ce828b 0x6e4594891101be 0x6e40c8836b123a 0x52e0a5896882fb) (w 0x188c00387dd0305 0xbc03c81a30c3e 0x9c227872c8307 0x246c00141838306)) (q (w 0xb3c0f182390b6a 0x3740698b2914de 0x5f40b081b905e2 0xaf4313850f0c3e) (w 0x2ce436e40038b7a 0x113c3c987970006 0x189c01381830c46 0x11cc55f4003805e))))) (q (q (q (q (w 0x1b7a0bec6e701a7 0x263400340d381a6 0x174403c80030c3e 0xfcc3634003804e) (w 0x9e06e802e800f 0x1e40018a750165 0x1e609482c88007 0xba059c6530ce1)) (q (w 0xbc401740dd857e 0x6460068b188307 0x59e0b382ef0509 0x122408480890219) (w 0x23c425883bd01d6 0x2c14398872908e6 0x6c630d87368113 0x1cd2044c7390112))) (q (q (w 0x94c54a41b38c42 0x11ac4ad41b98266 0x21bc09c8061163a 0x124401741c981d6) (w 0x20c178812a83af 0x30c35c802f0266 0x42408680c708d2 0x1ca407581c910de)) (q (w 0x186c1cc87370e62 0x1ce404481b30da6 0x160c27387a683c7 0xbc401a83290976) (w 0x197c0178301060e 0x2b406389530622 0x1a0c0e4864f0ce6 0x11ac23781330706)))) (q (q (q (w 0x21bc09c86b908d2 0x3ac086810907e2 0x1cc439487bd0772 0x1b4c30d87370366) (w 0x137c4ca80a2806b 0x254c188823d05fe 0x7243278115015a 0x11bc099838308ce)) (q (w 0x1ae403083fd08d2 0x1cc4394886f0272 0x114c1c7857b0de2 0x43403181090bd6) (w 0x1714075861b0e6e 0x127c20986d30366 0x1ce404481e3006a 0x22605f809a806b))) (q (q (w 0x1cc439488790311 0xa542cc830702d2 0x10d408f843905fa 0x123c07c87eb15d6) (w 0xe52056c61b0e6e 0x2b439640bf936a 0x20e201ac739006a 0xe0c341863901d2)) (q (w 0x27bc03580670926 0xbc247872d081a 0x11cc23786d31356 0x129c22a861b0e6e) (w 0x171c39887290906 0x21240d940ad8e4e 0x21bc0d940ad815a 0x1df401740ad815a))))))) (q (q (q (q (q (q (w 0x4562d7842681f3 0xd639c80350159 0x2b603580cd0215 0x1c9a085c0eb0fc9) (w 0x30c4db411f826e 0x6ce11388bc8313 0xba0e4c48b045d 0xb142c241e384ce)) (q (w 0x1943dd42038abe 0x88617c802e8437 0xba0adc15b005d 0xa240174225850a) (w 0x8ce143802e845f 0xba11dc2e7005d 0xa2c017423d85de 0x986146802e848f))) (q (q (w 0xba06bc0d7005d 0xaec01740df81be 0x5860b0802e84cf 0xba137c2b1005d) (w 0x994017426384c6 0x58e0b1802e84cb 0xba0b6c27102d9 0xaac0174271914e)) (q (w 0x7ce0f9802e8503 0xba142c9c7005d 0x744017428793a6 0xa264ab802e83a3) (w 0xba145c9c5005d 0x295c017428d94a2 0xa96432802e8543 0xba155c9fb005d)))) (q (q (q (w 0xbec01742ad9052 0xade1c3802e8563 0xba15ccb25005d 0x13ac01742bb9026) (w 0x2e605c802e857b 0xba14ec29d005d 0x2b2c01742bf945e 0xb2e20d802e8593)) (q (w 0xba169c4b3005d 0x130401742e193d2 0x3d607a802e85cf 0xba114c229005d) (w 0x82401740b7816e 0xbae4b5802e8413 0xdf2017c167005d 0x5120b3c3bf087e))) (q (q (w 0x532177c47908fa 0x17144a7414d819a 0x5fc0d2898085e3 0x18c43aa8682834b) (w 0x52431442f3819a 0xb9433686a085f3 0x86442942e58a86 0x99438142fb842e)) (q (w 0x3b4075875685fb 0x10fc273883e8603 0x132c43f83a30b02 0x248c184846f08d6) (w 0x12341478753122e 0x117c40d431181e6 0x123407984cb10fe 0x3cc0d24321819a))))) (q (q (q (q (w 0xc8e3308798834b 0x7ca194c48f0f29 0x235c21943598716 0xd9e245855906ba) (w 0x18e21b5c48f0ea9 0xc344634045808a 0x11bc1b8c3830cb2 0x11ac39485db1326)) (q (w 0x31c0c343738e62 0x1a0c1b983ff019a 0x1ca42fd846f08d6 0xd42ed89930e62) (w 0x1ca43988370830f 0xdc616e85db1326 0xdc21b9c48709d1 0xd40c383730c1e))) (q (q (w 0xdc624a85a2830f 0x23c20c3c187006a 0xdce01a8603148a 0xdcc3698121023d) (w 0x6c401ac187006a 0xbdc0998ad2823f 0x120c4f7418788fe 0x201439c41b18496)) (q (w 0xd439b8171023e 0x33e06780e8806b 0x7a208fc0ed0fb5 0x11320b8c2c5041e) (w 0x7a62e6841501fa 0x83e42980490fdd 0x1f2a162c1fb099d 0x15541f0437394ea)))) (q (q (q (w 0x158424d83c4870f 0xab401a4395877e 0xde40108044855b 0x264427f404586fe) (w 0x20dc04e437989f6 0x43c0848b0500d6 0x71e0e38034813b 0x8ca1bfc18304c1)) (q (w 0x58c01a43a38b6a 0xeb63ee86a282c7 0x1a1d7c1e3045d 0x216c0f9400787e2) (w 0xed62d8823283e7 0x1a321deca410069 0xd21e2c49b077e 0x24c04f41c38386))) (q (q (w 0x24e0ee82210102 0x1ec204fc3530789 0x1f343e387a51016 0x127c250814483bb) (w 0x88653081b4828b 0xce438f8625059d 0xd453f837a878b 0x2441a886b70c66)) (q (w 0xd0419f82cf09fe 0xf3619c814101a2 0x25c58981fb103d 0x53c3808969098e) (w 0x143401a81b50122 0x4b416785c9079a 0x1a5c35783410d1e 0x9f417043d1878a)))))) (q (q (q (q (q (w 0x76e1338b1103b6 0x7409980950141 0x78406881db05be 0xe141d9840d0672) (w 0x13a204ac2cf04a2 0xeb435841db8822 0x2b6404a85cd0b8a 0xd0404886b7069e)) (q (w 0xf443598221006a 0x1abc34b8341078a 0x126458e883c812b 0x1a3c0f0c0ed091e) (w 0xd041cc8975065e 0xb3a04ac095069e 0xc4435742218c4e 0x14c42e585c90d62))) (q (q (w 0x141451b834b079a 0xce4068812d059e 0xbb431c427d812a 0x91c06380cd044e) (w 0x11ac16b83830d06 0x1b449181b708de 0xb3a170c0c30bb6 0xb8439182ed8c42)) (q (w 0x50c13e86b30a62 0x1a3c197834101a2 0x60c00e42e18672 0x2cdc391401d88e6) (w 0xb5c00e87f50bf6 0xce40a180d1048e 0x2acc023401d881a 0x1a841c1846b0bba)))) (q (q (q (w 0x7406380cd0c72 0x1abc1aa835b07da 0xd4159863311ca 0x1acc1708b350a26) (w 0x4b416780c304fa 0x12ec1a0832f0d1e 0x43a00ec339012a 0x144c12881c100c6)) (q (w 0x34416788b5006a 0xce404886b70282 0xd2023c341012a 0x74023409584ce) (w 0x74312871e803b 0x1a6a00ec339059e 0x25f2023c2cf0c4a 0xc28d40d18006))) (q (q (w 0x50e2d5829e8283 0xb2a0dcc3fb0371 0x7415c41c184c6 0x79e00181e684cf) (w 0x218a13ec523107d 0x84c0b8429f8a42 0xae60fd82e482e3 0xe52165c5c306f1)) (q (w 0x12d44d842d786ba 0x90e121803485c3 0xd20aec15d0069 0x8e401a415b82b6) (w 0x93612680348473 0xd2127c24f0069 0x144c01a42e58a2a 0xce628480348623))))) (q (q (q (q (w 0xd21aec50d0069 0xad401a42c18582 0x9461288034856b 0xd203bc0770069) (w 0x58401a407580ea 0x9be137803482c3 0xd20c6c18d0069 0x65c01a418f831e)) (q (w 0x6560ca8034832f 0xd20afc15f0069 0x6ec01a416582ca 0x64e0c980348377) (w 0xd206ec0dd0069 0x6f401a41bf837e 0xd60e28034837b 0x1ea0b6c1a302d9))) (q (q (w 0x148c136407b8346 0x71614e82808347 0xc4403985cd1112 0x11ac4a6426d859e) (w 0x18407486830503 0xde6034810d0342 0xcbc347807304da 0x9b616780470622)) (q (w 0x42c32f825d103d 0x6bc108844303de 0x9b4358817f00e6 0x1a3c18885050d66) (w 0x13620bfc2cf025a 0x17340e041ef82c6 0x249435984430d62 0xafc19d81ad02ee)))) (q (q (q (w 0xcfc26c8147059e 0x976039817f003a 0x135426c820702d9 0x7419f825d02db) (w 0xcc4358420782fe 0x13e435181950aaa 0x1acc33785c909fe 0xcec02382cf067e)) (q (w 0x2b3c023425d82fe 0x248c16e842e84db 0xc140ff8531036e 0x7bc1c68393065e) (w 0x11c19f801d02fe 0x231c136820704ba 0x93c01a417f808e 0x5fc31086a283ff))) (q (q (w 0x65427f417f859e 0x9762b184d2840f 0x23a136c31109b1 0x1b0c351408f90b6) (w 0xb3c0eb82bf8c42 0x11c09f833d003a 0x1f7c2bf827a860b 0x11a42cd88c88663)) (q (w 0x136c29885fd0bf2 0x7ba198c331028e 0x172c103433d8622 0xd2c19d84f8840f) (w 0x1a8c19f82cf0ad2 0x25c02481528697 0x53c4658b13148e 0x1f9c359415380e6)))))))) (q (q (q (q (q (q (w 0xb641398505035a 0x1a5c198816d05ba 0x22d443380c702a6 0xb3c347832f00e6) (w 0x1a4206833f003a 0xad41514153808e 0xcbc5854331832a 0x27841be438d8d1e)) (q (w 0x9cc0ed838d07ca 0x11c087810d0342 0x76c042439382aa 0xcbc0638273044e) (w 0xe32042c0470d1e 0x11ac1c641db8912 0x11c08481db095a 0x554042806103b7))) (q (q (w 0x17d426140858726 0x55613c827b0b3e 0x7425884690312 0x626023860f010a) (w 0x31c113838d0219 0x5541c6c683019a 0x214347832f08d6 0x6241f280470c1e)) (q (w 0x1a3c197838c810b 0x55440c81da82ab 0xf9404284ad0912 0x216023860f0312) (w 0x1a5c136813f02fd 0x741678153010a 0xd741a54085867e 0x288c357413f859e)))) (q (q (q (w 0x1840f04153810a 0xcbc0a9846f02ab 0x21435780470d1e 0x4fe2e1813e810b) (w 0xb3a0a9c2210f01 0x11c0428267057e 0x4fe09f86a282ff 0x172c10388ed0675)) (q (w 0xb3c1ae817f067e 0x62430886b08313 0x4fe0bf86af027e 0x181420389c303a5) (w 0x3cc40188af0872 0x76e25a866906ae 0xb5420385190d59 0x74e27e835703a6))) (q (q (w 0x9bc1be8a130956 0x26840ed86b107ea 0x4b41978357141a 0x4fc35984b5010a) (w 0x4fe0bf86af008e 0x5fc042810304e1 0x892081c6b10d46 0x13cc4088245060a)) (q (w 0x98c0bf85cb055e 0x5420edc0850d62 0x60427e82d7033e 0xa0c0ed86b3096a) (w 0x1a3c197810300e6 0x4fc0bf86af008e 0x283413e41038d2e 0x125c10b859f02a3))))) (q (q (q (q (w 0x1c7414c82950936 0x11c096832f1556 0xbb435181a501e6 0x60609f817f0d5e) (w 0xd4c2ce840702a1 0xcbc3028439086a 0x1abc0798047025a 0xb8a096c30902fe)) (q (w 0x248c0db8475058a 0x5462ed853d05a2 0x54439080990295 0xc24181812d11fa) (w 0xbb435181a50302 0x1a3c197813f0206 0x5fc3578047010a 0x221419e40478d2e))) (q (q (w 0x7419f8085008e 0x760bf86af059e 0x1341ab80ad1119 0x6ec230817e808f) (w 0xad40ff40318062 0x40e08f8794809b 0x47e0ca82b51225 0xad445d805f0d81)) (q (w 0x5ca096c20710b6 0x13c050413f8cee 0x9c1bf404f814a 0x22bc272887a8297) (w 0x23a0a8c59d01e6 0x6f4052818d0102 0x20442d408f849a 0x6060ca876a82ff)))) (q (q (q (w 0xaa417f85b515c5 0x65456f80e10546 0x5940df41a58b96 0x64c07f82a28377) (w 0x30608880c083b7 0xce425b81651189 0x59618a83588223 0x20220f0c1630549)) (q (w 0x2b720ffc02d0056 0xce4046422185b2 0x12341af408d832a 0x99e57689b6844b) (w 0x8f4122818d0381 0x8f61b682f08383 0x9b618a82b503b5 0x14c0f5815b038d))) (q (q (w 0x1dc044418f831e 0x58c26e40898016 0x55c0e941eb8622 0xfd450689a106fa) (w 0x1d920e9c4b506ae 0x63c0df427194e2 0x5c008801c831f 0x53441e40118036)) (q (w 0x5e3e785a1080e 0x26a00dc3eb0379 0x161411580a30232 0x8ba08cc55512ee) (w 0xd44474428382c2 0x64c07f82d2852b 0x7c4280429984de 0xd40b18516854b)))))) (q (q (q (q (q (w 0x85c47d4035837a 0x3dc0c287d88553 0x8c3c440f786b6 0x1554195402383fe) (w 0xafe1f48a1683ff 0x24e2162c1770379 0x8044cf42d5849a 0xff2100c257130a)) (q (w 0x2941e9820b0756 0xfc429d420b8102 0xb5e14787530046 0xb8e08f85b5040d) (w 0xa8c171805f0595 0x16d415a8195062a 0x155419642cb823e 0x6ae1f788e90356))) (q (q (w 0x2c7408680c70459 0x267c53880eb0cbe 0x2a2c3b9422d84ae 0x50a171c1d90636) (w 0xa8c40089991526 0x1c0a0a1c5b105c6 0x197c22681770126 0x9542da85b704ca)) (q (w 0x11bc3dc40938b8a 0xbb61b5815485c7 0x2a612f80a9052d 0x7ee2fd81fb0bed) (w 0x219c030860f1615 0x1cc1bc425f8502 0x8040ff8618860b 0x3ac53880bf05fe)))) (q (q (q (w 0x113414a868283ff 0xbc214ac0e101d2 0xc261a883751112 0x1d603a8077059d) (w 0xc6e535805d0899 0x27bc03e83091345 0x10342e2810d021e 0x3c00a801c80fb)) (q (w 0x9bc141400f8032 0x4c200ac38b04c6 0x36c2404019831a 0xdbc1c58423022a) (w 0x26641a085b1054e 0x17141a883d710be 0x4561c78385081a 0x90c11c804309e9))) (q (q (w 0x15401a4283801e 0xd2196c36d14d6 0xcb4226831b00a2 0x24240e583868637) (w 0x14401a822b049a 0xd94226805d00ae 0x25420685c50b9e 0x70407c816480a3)) (q (w 0x23a4415405784c6 0x9c422a849315b6 0xdb401f884910de 0x8c3dd875306a2) (w 0x1164271405d8eca 0x31c19585d90012 0x267c10081ff1092 0x8c12b83f10f76))))) (q (q (q (w 0x21ec05f8009830a 0x17422680e10fde 0x10b43b287af07e2 0x171430d8753081a) (w 0xe0c49b810880bb 0x21bc1718281052a 0x217c15f837d004a 0x10342e28ab707e2)) (q (w 0x4cc14d40258ea6 0xfc1a88024830b 0x31c0f241cb86da 0xa0415f810d05c6) (w 0x2adc0f2c0ad0212 0x8ae070875303ff 0x11340708a9f03c9 0x1d4c206805d0396))) (w 0x5d8b8a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2040039),(3,16107307089),(4,23295492573731017759772136420050429514880064536615),(7,163),(8,14631420108),(9,47834124582919),(10,72543482101071200458801192),(11,2150190462048136699010205729857577),(12,631421359313021164458041794600),(13,470472832268447833186288853032),(14,9798992004),(17,62126098391045),(18,5172564159295096649089833232670726),(19,10537312308),(20,22542538678277),(23,1031425481684394036),(24,64986515060305552884154408),(25,631419243840500862888850063522),(26,5030631862444495070055975568703528),(27,88859811125186252303917062),(28,1121518367771648162),(29,120960776290437),(30,17047003262),(32,279807698249605407915045617680),(33,17114325164),(34,15089796977652427563026),(35,1764745442952505436583216841670674),(38,8892375579258008961064),(39,7674638256168252833927),(40,347127895764734699413556484527446620012584),(43,5172623587973986470794192658792488),(44,13825794191),(46,5172608729671458891235587041140789),(48,79),(50,2072663),(52,3557105669),(54,69827176489039),(56,20856405592772658254225414),(58,1080944184649654312),(59,79723788017704),(60,2068969204282341653213843757899782),(61,75325540171817),(62,631416523350929769977444630534),(66,80273342496821),(67,32039854985043497655091209),(68,72239811696543703319486504),(69,108313439240333),(70,1040457421293019176),(71,34563660306910510917376112414436687912),(72,557073),(73,23295258383238164390384482590931462448228933754932),(74,12415565864),(75,68723436593188),(76,68726255132717),(78,4685950412570302324756),(79,8117233995004431229007),(84,30239120072723),(85,2068969203979667426910622242111492),(86,3556950021),(87,6789226047684301611095),(88,262470492037476332792856092678),(89,262473514794756239832709087236),(91,103365100068916),(92,127008962437172),(93,87),(94,1085494519158989007),(95,4169324483266855952406),(96,7748474770410060284051),(103,14647169694375189127191),(104,16711139430),(105,8412417928980803125335),(107,10000425012),(108,16711622708),(110,136901613223976),(111,10000310324),(116,218257487486980),(119,30225949706249592599789572),(122,138552827412532),(123,6912663559),(124,846777896961876020),(125,51682885427207),(129,1117010363385962590),(131,10133602312),(133,450577),(136,127008962027560),(137,8080498149338322731155),(138,2843688057320016133983656076040172671482650737),(139,8523364137141049639047),(140,594283460660927435615262089296),(143,1148544910854864936),(144,12282208308),(146,139102583701558),(148,1769950940997263366),(150,4706091024657542326575001849053224),(151,69827377872919),(152,77077802650515278864507046),(154,136903963369668),(155,1040439),(156,450567),(157,8389492827),(158,307041169708448824414333059100),(159,1837523628246237188),(160,136904097587406),(161,347127895764734699412929515939411526959254),(162,1148549861341847756),(165,101166076895284),(166,29140413915141),(168,463925193283657781),(169,80273342496888),(170,58279955365954),(171,56630687965263),(172,10773348923201055662084),(173,95118829191208),(174,95118829854760),(175,125905692565544),(176,90718635196456),(177,125905154768936),(178,9408920459712222232628),(179,69827377618952),(180,68727664787533),(181,8560329705974398378119),(182,70126147164355527891656745),(183,105016045478050),(184,69825900978223),(185,1459221259547115524),(186,563009331076177940),(188,319495),(190,8855139786749832462423),(191,7047480483959836647565),(192,8523224524999086497832),(193,12684861492),(194,72543150028155974629572744),(195,139098758193285),(196,8523220001058964144168),(197,2068969203979667413389927084244996),(198,100617059360808),(199,4705979597358883394684320961953832),(200,12215050373),(201,100616522227752),(202,127005875298344),(203,127004801294376),(204,67),(205,136900204798004),(206,9076770979996205195305),(207,69825901322327),(208,630792),(209,2555860942179922658157416654684178),(210,69822255308792517060386856),(211,9298140916629730721940),(212,3691323399),(213,74357461049721415386505293),(216,9076766473639073816584),(217,1787965339506720773),(218,125350097354793),(219,69827377856572),(220,1085480220675416200),(221,70126146975193350708174888),(222,6789194543930004275240),(223,8560118009300832780328),(224,9076649365210858422312),(225,8560118003803140194344),(226,9076829509195954044980),(227,8560118009300698333224),(228,712783),(231,1237033),(232,990910128676118580),(233,311998672964313385240023810102),(234,8560329682331609587799),(235,7748515290160644726836),(237,7932955736791659372584),(238,76776087785532471915823172),(239,139654621692029),(240,8449437548705657290792),(241,12013690932),(242,4612194983463826661398),(243,72544330867513709645316279),(244,999917328065290387),(245,8892393618947298459688),(246,8322211907),(247,8560320698773867495464),(249,7932924204995788849204),(250,15436669071),(252,490925348289355796),(253,68727664771117),(254,32039854985043497655091204),(255,563012080257900566),(256,262474420603573639829174714372),(257,572024230469304367),(259,8560329705973257527336),(260,1134989028707237940),(261,4868243823530291579902199927545992),(262,4685950412570302423069),(263,34088551882759),(264,56628540219439),(266,17614360195764928077464281604348329988),(269,8322375767),(270,1144046262788145329),(271,110621398472192531379216462),(272,68723436593172),(273,136903559970857),(274,69825901289479),(275,218257487446025),(276,70126147123818736689381428),(277,819738153698861109),(278,459403449566928936),(279,828760198978109492),(280,9150553435095270719608),(281,846777896961998900),(283,9261094287949012394078),(284,11879702568),(285,12685107252),(286,77077507502623844883153030),(287,132503634845858),(288,9076798001593969147945),(289,11879686184),(290,103915527094324),(291,846774597487591476),(292,7674638256168252833814),(293,770065),(294,11879456808),(295,16174686248),(296,132503030603816),(301,3557064723),(302,572024229798363183),(303,563008231967105028),(304,846777896022474804),(305,12282388532),(306,12550823988),(307,8449599697538193670292),(308,16980090932),(310,1148536114761490472),(311,101717106917416),(312,1135007169977499701),(318,277332120254960645426268094510),(319,138553297854620),(320,1024091),(321,631423777828923345247294332968),(322,139100503048244),(323,139100503179316),(324,103366375276596),(325,103912170749980),(326,7268863942936511954996),(328,74357129229057801099329671),(329,1842020080779714564),(330,334874739488324511105008414775134310817796),(332,968374534258720808),(334,1031429330310545460),(335,277331515718263861816842534956),(336,8117513249519557460020),(337,855785096552431766),(338,62127776178221),(340,274854727395639739822861770758),(341,1112492474402897972),(342,1031427681042202664),(343,12416639028),(344,139100570230836),(345,56630687858729),(346,12416639016),(347,1044961019980455988),(348,37480832969660160274808860),(349,103366442246196),(350,140200014569524),(351,925775),(352,16711622696),(353,38388006873148707509223452),(354,6789194542828612812839),(355,68726724976693),(356,1031425481684066356),(357,9408884439713377083432),(358,66498963579883003948712076),(359,131951194325124),(360,68727664648261),(361,7932928714642998607924),(362,7010609525905182302248),(363,279805278516276676052308344838),(365,563012083211083856),(367,8389042205),(368,6913040391),(369,8389533773),(370,136904835899432),(371,1139528916379344948),(373,990910679371456564),(374,7114252354),(375,131956228079773),(376,1148539965200187542),(377,2150168177918171647101458666635270),(380,490921499461754888),(381,61026586763311),(382,5172586445540940328912192267370548),(384,14362787863),(386,563008231967203369),(388,1148539965199228999),(392,132506789388328),(395,131951932645510),(396,68725651234869),(397,22656018696997706551010574760405494860606668701736),(398,1031445275376517253),(399,55617339886213690410459230),(400,4685864838129934204949),(401,117656200806486),(404,136353804124255),(406,5030631862445306830387908507500584),(408,1040435979809374248),(412,128108608659496),(417,6308945990),(419,69827377684527),(423,125358017388676),(430,132506789404712),(432,12027736550504854511622),(435,62129319895119),(440,1040443),(441,1144050652847464501),(443,131949717749847),(449,15053020595190753755202),(453,1080982120351064196),(456,47832446869511),(459,1122326),(462,307041169708493862060008423452),(465,1022420481855356980),(467,76776087812551869449257115),(468,1040464),(471,828752501322965044),(474,1130506872912248884),(475,5839118358),(478,9187586560124268249128),(479,69827377635407),(481,314470623664994976676175855620),(484,9076626847213796114495),(485,262474118076930293647676858374),(501,855785096552194183),(506,3800470679780835377161),(507,712724),(508,34156065568772145859969028),(511,572025875709927444),(513,56627600588807),(517,10847149437785720930344),(523,238715522014035976),(527,110621398517234025747955790),(532,66497856833787026402918545),(541,139103657705574),(549,712774),(555,56629546967087),(560,968375087236694163),(562,1010278759882453742658697838621),(566,18777495591304462643264475378227396612),(568,7583932445),(573,1144039664644563076),(597,828762945273782359),(604,15436906723),(606,37782953708079925550268453),(624,572025878931587117),(638,6912925715),(654,8523636823),(658,7181492294),(659,3763527634444456624148),(660,20605184105320900974636625557790441476),(666,59380405968901),(681,1135039063399170220),(686,572024230469533775),(691,13503584177088541343790),(715,9076626847213796294806),(753,69825297096763),(774,69826371108911),(775,1024077),(789,1751936540138848260),(790,69825901027369),(792,1787965337157812228),(793,4698177577),(795,1823994134176776196),(796,1842008532686258180),(800,8389320733),(805,3252519),(806,3557105693),(807,3350823),(808,8456732779),(810,1783483730447679532),(811,1819512527466643500),(813,16979574904),(814,8456732784),(815,3691397158),(817,3350833),(820,60480052543575),(826,3318085),(830,3252551),(831,14942340130748496445506),(832,9408695262138332397718),(833,14610298737421724516418),(840,307041169708493860410606764060),(865,1040476),(891,17047404639),(895,7637744766371566289032),(898,75263602232839889606713492),(900,9150566957442246238328),(907,69826572509271),(932,103915527094429),(937,1491011),(938,770125),(954,16912310364),(955,314470321470415540720478142508),(960,1116972980930379896),(964,7583858696),(973,8523849757),(992,88859848212345678522023959),(999,56631157776466),(1000,69827377741886),(1005,56631157776406),(1006,8523849783),(1009,572025879736934462),(1010,180241),(1014,136901412503606),(1016,47832917008437),(1017,60480052510807),(1022,8456732792),(1026,1040497),(1028,30240126828564),(1029,563012082741321796),(1030,262470492037476332793191841836),(1031,37782916774036839080493084),(1035,9076653869361651695763),(1038,32989040254996),(1043,8523571262),(1045,20605184100368234123130393486312914948),(1049,19949194611137382822494212),(1051,1787965339640979460),(1059,69824827506758),(1060,925790),(1062,118478530806414892184436742),(1063,68723033915421),(1064,13221101638),(1065,34088551882790),(1069,105015642783906),(1070,563012082606932016),(1072,32989040255012),(1075,335894),(1079,925788),(1081,7583875113),(1082,5369282601),(1083,13355589673),(1088,8855256880339271475270),(1089,712712),(1090,712745),(1109,74355727132368819156926515),(1111,47834259308599),(1114,335892),(1119,131953609916470),(1121,47833453879334),(1123,8523849790),(1125,55528894308390),(1127,1126035161940942995),(1132,495452589698629654),(1133,572019281996005463),(1136,1108004270018969750),(1137,138548129792081),(1138,5369266217),(1140,6241755206),(1144,8389378077),(1145,544759510679549845812714553484),(1149,262460819745340580137078677510),(1150,69827377872990),(1153,105011884302430),(1155,1144052858179518559),(1156,7584202800),(1157,132505513459798),(1159,7583858705),(1160,628947897750361596845895303334),(1162,262470492332655769768214151186),(1164,1080981565830127687),(1165,9076843046387410083975),(1169,69827377856604),(1172,56630687973398),(1176,5838921748),(1182,1842008535035191302),(1188,2751700997),(1193,4161200147),(1194,8523571229),(1197,262470492037476332790507159556),(1198,450568),(1199,450601),(1200,108309143920676),(1204,3221561380),(1207,572019281996062807),(1219,139102583242838),(1220,138553766846531),(1221,572025879736918076),(1225,8523825231),(1228,9408965508355497582782),(1231,450580),(1234,1220649),(1236,548905),(1239,9298127387684947132540),(1243,120960709066900),(1244,62870636594536924620898437),(1248,59380540940324),(1249,56631426277455),(1252,1026939476390346884),(1253,59380540940356),(1256,14610393321811065978909),(1259,14610393321811133169730),(1260,100063880544310),(1263,136903963369620),(1265,6375858184),(1266,1826896),(1267,163857),(1271,9076798001593969147912),(1272,139654083887198),(1280,1112516666678870180),(1282,136903559970902),(1283,647236),(1284,712711),(1285,69827377872983),(1288,14610298740171107565634),(1299,8389263389),(1304,6493974569610265034833),(1310,131949919002691),(1313,8523538514),(1317,5839020087),(1321,3557007382),(1324,925763),(1325,69827377520690),(1326,8523538499),(1327,5839020054),(1329,5839020053),(1338,8523276341),(1341,122608030015634),(1344,9335137996365948010660),(1351,1135039063399170237),(1359,1966187),(1367,9335133486711153532949),(1369,563017029805056045),(1371,107),(1374,69825901289527),(1384,69827377897575),(1385,8117414157133615865989),(1386,67405252188283597323616392),(1387,62127776047141),(1398,125908712800453),(1401,8523224525002107011222),(1402,843863),(1410,630813),(1422,180229),(1424,123315045764143296235012162),(1425,968374535534575763),(1436,8389533725),(1438,126457864577158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2731695 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0xa04030860f12b5 0x3dc4cf80ad018e 0x1f143b081cb81d6 0x17414dc7b30f56) (w 0x1d9202ec7530c36 0xc1c004432b8c36 0x1ebc3a982710cbe 0x1714216832b04ae)) (q (w 0x1ac14a40098c36 0x794140886f13de 0x9c61f8840d0b8a 0x1741dc8753156e) (w 0x186c3a9829b0012 0x46402c81308013 0x1bac0318133030a 0x1f94529810d0d96))) (q (q (w 0x7fc30d831507e2 0xa0c11e80e10332 0x2413682b50b8a 0x93403f86fe80bb) (w 0x43436586eb00c6 0xb3c07087e514a6 0x171408a81e9089a 0x9b415a8315081a)) (q (w 0x45602e80090c36 0xee455b8a5904e1 0xa9a02ec11500ba 0x45600785c50286) (w 0x184086860f010d 0x1f1408480c70502 0x2adc30d805d0ef6 0xc5415a811501c2)))) (q (q (q (w 0x11c441540098012 0x115424980211066 0x42405389ef01ee 0x3ac08088490962) (w 0x1d943d787bb089a 0x186c141832d0636 0x25420685c50b9e 0x1761f887530012)) (q (w 0x20ac1468b050515 0x19c32889b700a2 0x115423480c30042 0x2124258810913de) (w 0x1741dc832b01d6 0x25420685c50c06 0x861f887530012 0xd040538045133d))) (q (q (w 0xa840eb81010dae 0xa0c196831b089a 0x25420685c50b9e 0x11cc23487530012) (w 0xd34167405d8962 0x202c02286df014e 0x1b5c3708341133e 0x17402882a103ae)) (q (w 0xafc1c1846908e6 0x103414082e30962 0xfc43a98009012a 0x2662010c021153e) (w 0x171402b40458086 0x2a2028c00f012a 0x934113803502ee 0x434363868300c6))))) (q (q (q (q (w 0x267c03082810c1e 0x2542e780eb0216 0x1f143b080358f66 0x1443a9861b0042) (w 0x294c37540098012 0x214c10782d68043 0x19c012405792a6 0x8ac226835106fa)) (q (w 0x17143b0876507e2 0x137c116861b081a 0x622012c0090ea6 0x1134340836904d6) (w 0x1760ca85c50716 0x29e43782bf0529 0x6f2054c22706f5 0x4f425840f780c6))) (q (q (w 0x5741cb81bc8203 0x15c407080330486 0x17409882a30b6a 0x103418a82b5023e) (w 0x3c0128009032a 0x192c01b8226804b 0xb8c4f781390d06 0x171415f828101d6)) (q (w 0x2142019c3f1081a 0x1b5c33e81d106c2 0xb8c23484730d06 0x1d4c14082bf10de) (w 0xfc1f8842d156e 0xa8436b403789be 0xdc258846908e6 0x254206876507e2)))) (q (q (q (w 0x8cc0998092806f 0x2c141a8828b0dd6 0x30c41586cb11d2 0x1f9458e845500ce) (w 0x212425889ef0212 0x17140758033057e 0x9404a84df081a 0xfc40048a9f0c36)) (q (w 0xda417e4033801e 0x56c11983a3032e 0x60c01382ef0542 0x3c04a840d0296) (w 0xed42b7804480bb 0x60c013805d02b6 0x9404a80090296 0x1d4c0198036808b))) (q (q (w 0xce004861b004a 0xf941f68489010d 0x43425884ad018a 0x1b9c0758473133e) (w 0xcc3d987c50ec2 0xce022861b0ea6 0xb4c0c480df0029 0x654137829908c2)) (q (w 0x2600480250066 0x5611685250395 0xc72004c6210011 0x180c32e402581b6) (w 0xa7c16340338af6 0xfc41204037839a 0x2420685c5008b 0x42e30d87c48127)))))) (q (q (q (q (q (w 0x26a418240938126 0x18840498ab70012 0x171402287608127 0x3ba022c009081a) (w 0x39403e86331292 0x219c0d081a90612 0x1cc20685c50482 0x2421681b50976)) (q (w 0x18840498753008a 0x18841648164808b 0x2421681b5055e 0x26049804504c6) (w 0x120c30188490cb9 0x120c45f40458012 0x4cc124407d8012 0xf8c075824d0106))) (q (q (w 0x92c42484af0d8e 0x1f4250849f0022 0x8b2049c0090906 0x1d4c04986e30396) (w 0x11403e8257109e 0x12bc1ba80148127 0x24a00ac0eb021a 0x16423040938c42)) (q (w 0x20c09980a1059a 0x12bc36383e3049a 0x1b9c17783170496 0x127c00884831092) (w 0x9b415a80090942 0x166049804505be 0x20e1c588170109 0x1f202cc62100b1)))) (q (q (q (w 0x1b9a03ec05900a2 0x2124239803500ba 0x242508483095a 0x1640288753008a) (w 0x42a01ac62100fa 0x26a454f83051092 0x11601a80090906 0x12b4061846904cd)) (q (w 0x127c2508483116a 0x11421681b50012 0x15ec32e4045806a 0xcc55b830480a3) (w 0xce01a89a9008a 0x30c23482670369 0x10b445a84ad0066 0x2424f84a10906))) (q (q (w 0x9ac1e44009806a 0x1ddc306880c8067 0x16612586c8808b 0x1761b081290cf5) (w 0x135a03ec8050f85 0x18740a240858672 0x11a44d289de8127 0xb041de847a8143)) (q (w 0x4d4227803b0142 0x16fc234840d0072 0x4aa01dc00f0c06 0x20403a8127016a) (w 0xb5442d815f0416 0x2060078133049a 0x120c1a4809313e1 0xe600781350072))))) (q (q (q (q (w 0x24e1aa835b0161 0xd0431383bd03b9 0xc09a844f0c3e 0x11a405082c10b7e) (w 0x1f401dc03b0cb6 0x17c43fe86250143 0x2d62aa81e68163 0x2cf402c81331371)) (q (w 0x132005c00b03ea 0x1d24052818d0b22 0x4cc569807f00ee 0x16403bc00f049e) (w 0x164099809a814b 0x1540de885b040a 0x11340c981db00b6 0x10340528231003a))) (q (q (w 0x29d43b182b50b9a 0x10a204dc00f049e 0x29ec02c82f50266 0x740ed885b061e) (w 0x29d43b182b5014a 0xa9a04dc00f0136 0x26c07e826b1206 0x29d43b185cd056a)) (q (w 0x1ba423484950f92 0x28c204dc7c908e6 0x164257813304a6 0x2bca02ac05b00aa) (w 0x1734226800b064a 0x2b4c0e7800f05ea 0x92c364813304a6 0x11cc374840d08d2)))) (q (q (q (w 0x1c24051400b8f92 0xf8c06a81130372 0x54c03d813304a6 0x113402a8059095e) (w 0x11cc374800b0462 0x28404d8495081a 0x1f2453a87630b9a 0x43a005c03b0162)) (q (w 0x176c0368383127a 0x12dc0b5405580e6 0xfc02a87ad0a0a 0x29d43b1877f0f6e) (w 0xf6c1e7859480b7 0x8fc13384c9099a 0x30408989b7074e 0x54c06a826b1646))) (q (q (w 0x1034012823100b6 0x29d43b185cd0c06 0x48a02dc00f0f92 0x2b4c03f82e914f6) (w 0x16406d800d0266 0x334063818a801b 0x1edc01f8055021e 0x1cc0a78a750efe)) (q (w 0x12941ee8ad4807f 0x54c03d80d50226 0x1b240998253007e 0x1d8c11886030496) (w 0x16c3d0800d14ea 0x11ac23784690016 0x26c24a84730dd2 0xec05887c90142))))))) (q (q (q (q (q (q (w 0x3649e81088017 0xd441be803f80ce 0x1563bf819105e2 0x1fc3a480890031) (w 0x1b24099824d15a6 0x15415a83150fca 0xe0c34180e9001e 0x1dfc3db84830926)) (q (w 0x12bc3e183f1003e 0x2c3e5846b08de 0x11cc37487c307e2 0x11a401d80b10f92) (w 0x3ac01f810c8033 0xc54041401f8efe 0xfe2e282b504da 0x1edc249801f0705))) (q (q (w 0x1f0c1f884af0efe 0xfc3b1846b08de 0x1f2400587cb0032 0x1f2c310803b0162) (w 0xe0a00cc03b0016 0xbc2006c0eb001a 0x21cc1a889e5039e 0x6431087c307e2)) (q (w 0x2e01d800b0f96 0xad40ed817f009d 0x6ea00cc00f049a 0x13ec1b1801d043a) (w 0x654103816b08c2 0x7e19c85cd096e 0xee3e1800b10dd 0x4201fc6210f95)))) (q (q (q (w 0x1b0a008c47d08f2 0xec31087cb0016 0x13e00782448077 0x5ba02ac00f0539) (w 0x3c0f94059801e 0x1ee00781c480b7 0x23a03fc00f0259 0x3c0c74083801e)) (q (w 0x3e00781c08113 0x23e0bd8171035d 0x2c43786c30f8d 0x2c30f803a8017) (w 0x16fc43b88e08017 0xef204dc073020e 0x189c00540a18582 0xad40d2400b8076))) (q (q (w 0x7642b9807e8077 0x172c0ca891109f6 0x1eb203fc4b70672 0x2c3ca807f0e2e) (w 0x1e52051c7c30f96 0xad43e5800b0302 0x28c3d0896f0f5a 0x1f2c3e183730ec6)) (q (w 0x1e52051c00b0f2a 0x28e051800b110a 0x296051861b0f91 0x31c49e82270025) (w 0xedc50889310706 0x1edc3bf80f307e2 0x1d8c00587950f86 0xedc1c1401388de))))) (q (q (q (q (w 0x3cc40e80fb127a 0x1e543b187b70efe 0x294009846f0016 0x282444283ca8027) (w 0x95c14b87f1060e 0x4c16e82d901e6 0x2c3ca87b70ec6 0x2c1944013814a)) (q (w 0xb6c02f80b48163 0xa8c21287a1062e 0xad42da85b70672 0x1f0c0ca811f0596) (w 0x11443748885062a 0x2c3ca83f108e6 0x29405184690f86 0x29423587ad0026))) (q (q (w 0xfc405884a88027 0x1e52009c0130f86 0x4e009800b15ea 0x1eb202fc4b70109) (w 0x2c3ca848f0206 0x282403c83f6810b 0x3b43bf876304ae 0x214005879509be)) (q (w 0xb2c0ea87ca80f3 0x4c1ae8079032a 0x219c0058795010a 0x4e005879501da) (w 0x1e6087822713a1 0x154a042c3411401 0x28e0e384d70486 0x39c149863108c9)))) (q (q (q (w 0x1ec2052c47101e2 0x1ebc1f8861b0752 0x4c5028af50006 0x12341a140b18016) (w 0x1f141ab861b0f8e 0x281400180b10f56 0x1e34568800b0026 0x2c600580130006)) (q (w 0x2c058861f0f31 0xfc4257848f0026 0x1eac48c844a8163 0x2c3c980130006) (w 0x2e00986270162 0x13b2009c293027d 0x4dc37640b1842e 0xa3c3a9822c816b))) (q (q (w 0x35619085268183 0x27614787530139 0x8c14787530401 0xbec108890881b7) (w 0x218456b80da81cb 0x80206dc0e507e2 0x8c07280db054a 0x1d4c09b87c707e2)) (q (w 0x8e0608a9f051e 0x12343b2803b0f5d 0x1254455403b80ca 0x4cc03a80828183) (w 0x92c1d486c707c6 0x51c06586e7092a 0x1184060827504ee 0x6542e5803b0f26)))))) (q (q (q (q (q (w 0x20e3b082b50f56 0x36e00585cf03bd 0x9e40a380f7021d 0xae44b089b681cb) (w 0x39408e80c304e6 0x1d540038469049a 0x12541d486c306e2 0x7c060879f0106)) (q (w 0xad406d803b0f26 0x1eac3b085cb032a 0x7a01dc023100a 0x294a00fc07f056a) (w 0x12240808683019e 0x184424886f0356 0x172c1f887870f7e 0x7c3d281df032a))) (q (q (w 0x8c3b387b10b9e 0x7e005803b0f8e 0xd6c01dc06706f9 0x20e071808680ff) (w 0x32c5298955021e 0x125411b88ce810f 0x6400e838b0972 0xbdc09981870102)) (q (w 0x33e2e682b508fe 0x1c06780870dcd 0xea41f183ed07ca 0x36c25587c50f26) (w 0x137c4028761056a 0x29a003ca3d153e 0x21bc035848308aa 0x32c529810f1092)))) (q (q (q (w 0x173420687870f8e 0x1e9404086cc810f 0xe941d089cb121e 0x11fc030886f0202) (w 0x2a7c04386ed05ee 0xad43e383f10f0e 0x1943cc40818f9a 0x173c0ef87cd0102)) (q (w 0x7c00387670016 0xf0434840078046 0x21bc0d080cb08aa 0x1cc4d488b51092) (w 0x26a4182801f90e6 0x87a011c007153e 0x12b4257847707ca 0x20dc34a86ad13ae))) (q (q (w 0x219c09c81a1127a 0x26a41068073116a 0x172040c257029a 0xd043198a070096) (w 0x219c0618aaf136e 0x1943c989a9116a 0x26a401183050f8a 0x7a02ec007153e)) (q (w 0x105c32a401f953e 0xdc4303830d09ce 0x18c424485e1104e 0xd04319835b0126) (w 0x68406180c7136e 0x26a40398069116a 0x2a7c032879308fe 0x1f12043c64d0dce))))) (q (q (q (q (w 0x1f1c04380a7860a 0x26a454f805d0046 0x11c01d4007800e 0x31c14b80bf05ae) (w 0x95c02b852701e6 0x2430d87650f2e 0x8e00583f114b2 0x294c087806b0149)) (q (w 0x1e8a01dca590196 0x23a40d58351011a 0x21bc0e4803b0202 0x1e5c0ca83f114b2) (w 0x8c2e3861b0f5e 0x2c54f80070012 0x296418081e48047 0x1c0048023153e))) (q (q (w 0xc5419840478016 0x243c681e501c2 0xbb40058a9f14b2 0x8c54f8a59000e) (w 0x183c0aa4023808e 0x243c987b30ef6 0x19400587c5000e 0x1c00480230f26)) (q (w 0x10ec3d740238016 0xc1400f8022808f 0x7e0118a9f1352 0x7c3c98065014d) (w 0x2401189a9153e 0x1e5a00fc00b000e 0x8e00580090c36 0xd9c01d88e90201)))) (q (q (q (w 0x21bc1f88a5906ae 0x7c54f80070046 0x8c1bb87928047 0x8e00580070012) (w 0xe0c34181b30c71 0x183c0f282bf01c6 0x1fc54f886f08d6 0x2bd43c9876907e2)) (q (w 0x7c00380090046 0x41400940078016 0x7e1f981b08027 0x1c53a86250ec9) (w 0x1d5c01a87668047 0xd63a9800b045a 0xee3ab80090ecd 0x1eba011c0230069))) (q (q (w 0x16d408b40358c4a 0x1340df803102d6 0x6541ae824f056a 0x8c00380350063) (w 0x8c48580068047 0x1ec4004878c8047 0x1360188798806b 0x15e3e680090f2d)) (q (w 0x3543b2819503a9 0xd74032842d008e 0x8c003842d008e 0x1a011c00700a2) (w 0x1a4055405d8c4a 0x96c46580731352 0x1a443614069829e 0x239422983bb07da)))))))) (q (q (q (q (q (q (q (w 0x5b41a08aed0c66 0x12dc2828011004a 0x1eec4d48007017a 0x1e5c32686eb0f5e) (w 0x1d92008c02300ba 0x1eec003857b0102 0xa3c03440258046 0x8c00887a3004a)) (q (w 0x17402b401180ba 0xf0a008c00b0022 0x3b44838025815a 0x10b430189a90af6) (w 0x440118065000e 0x4402880068023 0xefc10c827c8023 0x5a447e87d108d6))) (q (q (w 0x176c24a86c30752 0x1a648a84bc8047 0x20616e853f036d 0x1c2bd87530045) (w 0x15ec01140878022 0x1dc401887688047 0x4400380870046 0x4401180068063)) (q (w 0x92011c0311352 0x282a012c0ed093a 0xcd401240318a46 0x1c2bd80231486) (w 0x96310804c8047 0x3200fc06f003d 0x1224249860f02f2 0x243df865f002a)))) (q (q (q (w 0x95c3a9857b0646 0x3600580250076 0x243c387bf0609 0x2c006857b0646) (w 0x8c01a8011000e 0x1e2006c0bb0016 0x8437580e30196 0x72008c783092a)) (q (w 0x26bc00c88270066 0x46c03b8133073a 0x238c2e682b50022 0x1743c187970eca) (w 0x1b0c2348061000e 0x29d455b83a907c6 0x46003857b0cba 0x1254140860f0089))) (q (q (w 0x2adc00ac5db00da 0x4400683ff0442 0x13b412e88fa8033 0x641998005066e) (w 0x2adc2ed822107fe 0x66006801114ea 0xc642358069006d 0x8612c8097058e)) (q (w 0x24c34180b30151 0x1b40408ab308d6 0x176c30780c7019a 0x1b455b8021002a) (w 0x562ed860f018e 0x173415a81770181 0xcdc3b48a5b09da 0x6400a83330ea6))))) (q (q (q (q (w 0x1c2bd800d0022 0x43c0308082802b 0x1e1c140860f0212 0xc8c00580090f7e) (w 0x1840fe40198af6 0x33406382810c1e 0x243c387bf0032 0x15ec00880150646)) (q (w 0x5ca008c00b000e 0x18dc113835b05c2 0x5632b86550cea 0x663c780090f7d) (w 0x211c2ce83f5021d 0xbca010c357157a 0x123411287f30ac2 0x67c1ab852509fa))) (q (q (w 0x4943b240218042 0x19d403381728047 0x9632186470c56 0x13b449480490551) (w 0x9e42cf85a10cd2 0xce1ab852502b2 0x207405681f70429 0x149427e80f31012)) (q (w 0x13b201ac22106ae 0xb742cf86690552 0xdec016827b04f2 0xd5c292800100d6) (w 0x7e40ba40018442 0x4012803305ba 0xd5c110803503a6 0x842bd805109fa)))) (q (q (q (w 0x101c4e181a28003 0x22bc3ed88d908ae 0xd5c07987f102a2 0x2c40d1402589fa) (w 0x23642ce8407078e 0x13f41ab87db1252 0x4c094884c805b 0x334012802d01e2)) (q (w 0xd5c2bd80210002 0x1ab41ff85668003 0x88410b864f11f6 0x298c33484ed0f82) (w 0xcdc52581ed14be 0x14940008381000a 0x1c2bd801106ae 0x1645a8001801a))) (q (q (w 0x1cc04783710029 0x31c06689a9156e 0x18244f186068023 0x19dc2cd817309ce) (w 0x27040f8893d04ea 0xbe44b48403035a 0x26a406680110292 0xc14028401180e6)) (q (w 0x2c00880191352 0x40068007000a 0xe6c2468016800b 0x21d40ab89a90566) (w 0xb2005c3570a4a 0x15ec4d4800b01da 0x1c0068001000a 0x3f413585968003)))))) (q (q (q (q (q (w 0x243e340058b9a 0x86c3c740078f26 0x1bb400486dc8017 0x462378b20801b) (w 0x14c10483af0039 0x93c15b81bf038e 0x404a81630622 0xaec48d801c8027)) (q (w 0x7bc1d88a8f0146 0x12dc19c805f0222 0x404a81630b92 0x173400782ac802b) (w 0x6609b8056802f 0x1ec15782c9135d 0x643b285cd04c6 0x3d200cc0010f2e))) (q (q (w 0x660008019085a 0x43008421048d 0x7ac2d685b504d2 0x58c2a383111502) (w 0x27405a40218002 0x25415882610186 0x240b18a9f04d2 0x9600c80210002)) (q (w 0x120c07082910379 0x2124084824d00ea 0x30c06f86cd003a 0x2dc1558261003e) (w 0x940038269012a 0x58c00c80650042 0x960008009081a 0xea00bc001002d)))) (q (q (q (w 0x8400b8761100a 0x8600c8065004a 0x1b74061809d130d 0x9a404a82b104c2) (w 0x2c0b1801900ca 0x8a005c0010042 0x58c010800b050e 0x62005c0010032)) (q (w 0x173403d40218c4a 0xa144028760804b 0x409b88b50186 0x12c1e08528805b) (w 0x22d4433884910de 0xb9c0068949160a 0x1c43987890682 0x1940108a9f005a))) (q (q (w 0x2c4d480730032 0x1bdc18f400b8002 0xabc061810901c2 0x1e4c05c8047050a) (w 0x64032800b0042 0x8a010c0010c06 0x261c0058021026e 0x2e005801900ca)) (q (w 0x1034313819d0f89 0x1f2422785bf0142 0x189403e40198016 0x2c3fe800b0032) (w 0x24c200cc0190c46 0xab413087630186 0x41348163012a 0x2c3e48795110a))))) (q (q (q (q (w 0x18c0e1400b8032 0x86461837d02ee 0x187c3e287170f99 0x1ebc00c8a050026) (w 0x88a009c00b0006 0x4e009800b0032 0x123446d83571101 0x6442487aa8033)) (q (w 0x188c0054019891a 0xfc4010400b8026 0x7c04280908027 0x78c06b822e803f) (w 0x8e04a814a8043 0x2540e3806312b9 0x2400f86cd04a2 0x4dc0038311081a))) (q (q (w 0x279a003c00102c6 0x404887e500e2 0x4dc0038322803f 0xc0c00f8040800f) (w 0x1d4c3f1855700fe 0x289c2bd8a9f051e 0x7e2ed83f10406 0x5400080230dc1)) (q (w 0x17c41f88a27003e 0x42bd800b02c6 0x289c01186dc802b 0x2c0b1801507e2) (w 0x8a00ac001000e 0x289c006801f8002 0x58c003801507e2 0x11b2003c0010016)))) (q (q (q (w 0x4343ba80c50722 0x11cc23889310192 0x3cc14787530be2 0x2ec00340158002) (w 0x8e4162865e800f 0x984117804f04aa 0x25744cf80630186 0x2a011c001012a)) (q (w 0x1c3e1803f0fba 0x7c51386e8805b 0x58c005802d07e2 0x1f8a003c001000e) (w 0x4010402d8616 0x7ec1cf829e8043 0x11cc51389551246 0x1a019c5db1326))) (q (q (w 0xb44472400792be 0x248c0fd829f073e 0x102c13e40358bb6 0xc4008846b0c9e) (w 0x5a425681c9068e 0xc62ed848d1416 0x7a01bc0010241 0xca01fc00102c6)) (q (w 0xfc36b847310de 0x1d4c00584bb0076 0x18ca019c0bb000e 0x97c014802b09ce) (w 0xa643388b5025e 0x59c25684870069 0x1aac20f402b80e6 0x183c33f84950052))))))) (q (q (q (q (q (q (w 0x11ac03981670bb6 0x1d4c3ae803b0056 0xec402800b0976 0xa605d80070066) (w 0x6fc15b80530039 0x1641f54033838e 0x64c13781bf0386 0x2ce43c940358002)) (q (w 0xab401a83110dba 0xb240b18021003a 0x5c0f0802704c6 0xfdc000800b04de) (w 0x413781e10186 0xd601b8028802f 0x1416480ff0039 0x1b74157802f00b6))) (q (q (w 0xc8a002c00104c6 0x219c01580e1004a 0x44d484bb08e6 0x2c01a80051672) (w 0x1605d8029002e 0x84188824f0065 0x6f2012c00102c6 0x15402783eb0472)) (q (w 0x40c982ad02c6 0x9bc01082c90f02 0x1c3b1826302c6 0x8c2014c001000a) (w 0xabc01785970592 0x1d8c13187950b9a 0x220c0008007000a 0x189c002c02900e6)))) (q (q (q (w 0xc9c11d8088800f 0x3742eb82ab0053 0xa4114402b8002 0x8415b801d0056) (w 0x140b180dd05ca 0x1c140cd40298002 0x113c206802701b2 0x6743d5402b8002)) (q (w 0xc2df840d0c5a 0x1f1a017c005089e 0x69c061861f0136 0xac13f814108b6) (w 0x113c20685f10072 0x1c017800b000a 0x6743b0402b8052 0x103422785bf0056))) (q (q (w 0xa60148007000a 0x2c30f802d0f31 0x14001878d0f26 0x2e00380290eae) (w 0x64009861f0f8d 0x1c005800306ae 0x140b182e501ba 0x6406840138002)) (q (w 0x2c00280030026 0x1e0058885000e 0x1406c88850049 0x1fb2009c0010016) (w 0x2c00987610e2e 0x1400380030eb6 0x17040e7807a8007 0x40028003002e))))) (q (q (q (q (w 0x160b3827c8007 0x8ca003c001045d 0x4157400b8002 0x5e00082608027) (w 0x37a00cc001004d 0x40f140258002 0xa60008262804f 0x13a015c00104c9)) (q (w 0x40e8402d8002 0xce0008288805f 0x3e201ac0010369 0x440740398002) (w 0xfe00082ba8077 0xb0a020c0010579 0x407a40458002 0x12600082ea808f))) (q (q (w 0x252025c0010305 0x40b0404d8002 0x146000815a809f 0x3a029c0010531) (w 0x12c00540018002 0xfc01c801c8017 0x940278006801f 0x5e0278016800f)) (q (w 0x17340298001001d 0x2762007c04d0052 0xe60078137100a 0x5e00e8025002d) (w 0xbfc16a824b0d79 0x1b5c24a804b118e 0x1e6c007804d026e 0x64005400f8072)))) (q (q (q (w 0x5e01f80168017 0x3e0018035001d 0x9630186f711e1 0x1e5c31288050f25) (w 0x1d5c01b86dd004a 0x11a007c00f026e 0x3c21683770c4a 0x13c2db89c8804b)) (q (w 0x13400f80190016 0x190436b40398006 0x23c436c8030807f 0x114401c800f091a) (w 0x94007842d026e 0x27c3e7827c8063 0x12600c8049080a 0x4c05780730009))) (q (q (w 0x11ac22880490dae 0x23c40b4804508d2 0x297450583470fa2 0xc42ed848d085a) (w 0x160078025026e 0xc3ac803701a5 0x1d8401b817c8027 0x1409b80250c4e)) (q (w 0x14742704005801e 0x4ec2f18169101a 0x23f410c85231316 0x12344c4855d0fa2) (w 0xc29985db0be2 0x10b40328046804b 0x940094031801e 0xc4002800f026e)))))) (q (q (q (q (w 0x60008016800b 0x143b3803d0045 0x8e4189801a801f 0x8400e802d0326) (w 0x13401e80070066 0x1e002800f0052 0x1c00480bb0645 0x18843e1400f800a)) (q (w 0x1e22007c007001e 0x11a009c3450a6a 0x3425884730c36 0x42006c0050012) (w 0xf1c11a803b0cc6 0x160c109809907f2 0x14cc3f2885d0026 0x3cc00a86df0dc6))) (q (q (w 0x340328047007e 0x1c00484510072 0xc00783f10ea6 0x22c1c488f28013) (w 0x11a416a802f069e 0x144027886f0086 0x7c00c80270056 0x134003800b0096)) (q (w 0x143fe400b8006 0x2c002c6e91672 0x114401c80048017 0x1600780090016) (w 0xad42e380410001 0x1a000c007000a 0xd2000c0010c3e 0x18001110a)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1052 := (m.upC 20 0 [22, 52] (by decide))
  have Z1053 := (m.upC 20 0 [16, 28] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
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
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3902 := (m.pairC 7 0 26 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 19 0 (by decide))
  have Z3944 := (m.pairC 13 0 25 0 (by decide))
  have Z3945 := (m.pairC 13 0 26 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3951 := (m.pairC 13 0 42 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 50 0 (by decide))
  have Z3955 := (m.pairC 13 0 52 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 1 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 59 0 (by decide))
  have Z3959 := (m.pairC 13 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3985 := (m.pairC 16 0 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 26 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3997 := (m.pairC 16 0 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 42 0 (by decide))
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
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4018 := (m.pairC 19 0 26 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4021 := (m.pairC 19 0 32 1 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4026 := (m.pairC 19 0 49 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4034 := (m.pairC 25 0 26 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4042 := (m.pairC 25 0 49 0 (by decide))
  have Z4043 := (m.pairC 25 0 50 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4045 := (m.pairC 25 0 52 1 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4051 := (m.pairC 26 0 32 0 (by decide))
  have Z4052 := (m.pairC 26 0 32 1 (by decide))
  have Z4055 := (m.pairC 26 0 42 0 (by decide))
  have Z4057 := (m.pairC 26 0 49 0 (by decide))
  have Z4058 := (m.pairC 26 0 50 0 (by decide))
  have Z4059 := (m.pairC 26 0 52 0 (by decide))
  have Z4060 := (m.pairC 26 0 52 1 (by decide))
  have Z4061 := (m.pairC 26 0 55 0 (by decide))
  have Z4062 := (m.pairC 26 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 61 0 (by decide))
  have Z4064 := (m.pairC 26 0 62 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 1 49 0 (by decide))
  have Z4089 := (m.pairC 32 0 50 0 (by decide))
  have Z4090 := (m.pairC 32 1 50 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4093 := (m.pairC 32 1 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4142 := (m.pairC 49 0 52 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 1 (by decide))
  have Z4144 := (m.pairC 49 0 55 0 (by decide))
  have Z4145 := (m.pairC 49 0 59 0 (by decide))
  have Z4146 := (m.pairC 49 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 62 0 (by decide))
  have Z4148 := (m.pairC 50 0 52 0 (by decide))
  have Z4149 := (m.pairC 50 0 52 1 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4151 := (m.pairC 50 0 59 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4154 := (m.pairC 52 0 55 0 (by decide))
  have Z4155 := (m.pairC 52 1 55 0 (by decide))
  have Z4156 := (m.pairC 52 0 59 0 (by decide))
  have Z4157 := (m.pairC 52 1 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 1 61 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h12 h15 h28 h36 h44 h48 h52 h58 h59 h64 h79 h96 h100 h106 h122 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u16 := (R u48 (R u15 (R u12 Z784 12) 15) 48)
  have u21 := Z1042
  have u85 := Z1043
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u164 := (R Z3656 u211 211)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2731695 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u85 Z1106 85),(R (R Z2062 u100 100) u112 112),(R Z3209 u122 122)⟩,⟨Z287,Z1328,(R Z2379 u112 112),Z3663⟩,⟨(R (R Z559 u76 76) u79 79),(R u15 Z1565 15),Z2645,Z3992⟩,⟨Z946,(R u37 Z1878 37),Z2875,Z4098⟩⟩,⟨⟨(R u1 Z37 1),(R u85 Z1167 85),(R u106 Z2161 106),(R u128 (R u96 Z3299 96) 128)⟩,⟨Z403,Z1384,Z2425,Z3817⟩,⟨Z718,(R u128 (R u96 Z1641 96) 128),(R u37 (R u21 Z2710 21) 37),Z4015⟩,⟨Z985,(R u37 Z1910 37),(R u57 Z2928 57),Z4145⟩⟩,⟨⟨(R u1 Z90 1),Z1218,Z2214,Z3417⟩,⟨Z455,(R u96 Z1438 96),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3905⟩,⟨(R u85 (R u65 Z868 65) 85),Z1712,Z2776,Z4040⟩,⟨Z1038,(R u37 Z1969 37),(R u121 Z3029 121),Z4161⟩⟩,⟨⟨(R u65 Z130 65),Z1256,(R u101 Z2316 101),Z3548⟩,⟨Z512,Z1520,Z2606,Z3954⟩,⟨Z923,Z1791,Z2823,Z4061⟩,⟨(R u85 Z1065 85),Z2009,(R u57 Z3117 57),(R u85 Z1065 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u85 Z1111 85),(R u57 Z2080 57),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z292,(R Z1338 u122 122),(R u48 (R u15 Z2386 15) 48),Z3670⟩,⟨(R (R (R (R (R u12 Z588 12) u16 16) u28 28) u44 44) u140 140),Z1571,Z2677,Z4002⟩,⟨Z959,(R u101 Z1891 101),(R u128 Z2887 128),Z4102⟩⟩,⟨⟨(R u1 Z43 1),Z1180,(R (R u106 Z2168 106) u122 122),(R u128 (R Z3311 u112 112) 128)⟩,⟨(R u1 Z408 1),Z1391,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3823⟩,⟨Z722,(R u128 (R u96 Z1650 96) 128),(R u101 (R u85 Z2736 85) 101),Z4020⟩,⟨Z1001,(R u101 Z1933 101),(R u121 Z2937 121),Z4149⟩⟩,⟨⟨(R u1 Z102 1),(R u96 Z1222 96),Z2220,Z3500⟩,⟨(R u12 Z470 12),(R u21 Z1462 21),Z2570,Z3915⟩,⟨Z894,(R u106 Z1755 106),Z2791,Z4045⟩,⟨(R u21 Z1044 21),(R u37 Z1974 37),(R u121 Z3039 121),Z4165⟩⟩,⟨⟨(R u12 Z155 12),(R u121 Z1274 121),Z2329,Z3598⟩,⟨(R u15 (R u12 Z517 12) 15),(R u96 Z1529 96),(R (R (R Z2615 u52 52) u59 59) u179 179),Z3958⟩,⟨Z928,Z1811,Z2837,Z4083⟩,⟨(R u85 Z1073 85),(R u48 Z2019 48),(R u121 Z3138 121),(R u85 Z1073 85)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u21 Z1131 21),(R u121 (R u106 Z2100 106) 121),(R u128 Z3242 128)⟩,⟨(R u15 Z309 15),Z1358,(R u48 Z2390 48),Z3746⟩,⟨Z650,(R u96 Z1583 96),Z2684,Z4006⟩,⟨Z969,(R u101 Z1896 101),(R u128 Z2902 128),Z4128⟩⟩,⟨⟨(R u65 Z64 65),Z1195,Z2183,Z3321⟩,⟨(R u1 Z421 1),Z1422,(R (R (R u48 (R (R Z2461 u16 16) u44 44) 48) u64 64) u176 176),Z3866⟩,⟨(R (R (R u15 Z746 15) u16 16) u143 143),(R u37 (R u1 Z1666 1) 37),Z2753,Z4028⟩,⟨(R (R (R Z1015 u28 28) u52 52) u148 148),(R u101 Z1937 101),(R u121 Z2941 121),Z4153⟩⟩,⟨⟨(R u65 Z116 65),Z1227,(R (R (R Z2274 u76 76) u100 100) u112 112),Z3517⟩,⟨(R Z484 u42 42),(R u85 Z1488 85),Z2583,Z3942⟩,⟨Z899,Z1765,Z2801,Z4049⟩,⟨(R u21 Z1049 21),(R u101 Z1987 101),(R u128 Z3095 128),(R u21 Z1049 21)⟩⟩,⟨⟨(R u36 Z160 36),Z1288,(R u48 Z2344 48),Z3632⟩,⟨(R u12 Z521 12),(R u96 Z1538 96),Z2630,Z3982⟩,⟨Z932,(R u36 Z1819 36),Z2850,Z4089⟩,⟨(R u21 Z1078 21),(R u48 (R u36 Z2028 36) 48),Z3158,(R u21 Z1078 21)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u21 Z1144 21),(R u106 Z2148 106),Z3263⟩,⟨(R (R Z375 u16 16) u136 136),(R (R (R Z1366 u28 28) u59 59) u155 155),(R u15 Z2395 15),Z3810⟩,⟨(R (R Z670 u69 69) u79 79),Z1592,(R Z2697 u100 100),Z4010⟩,⟨Z979,Z1905,(R u57 Z2924 57),Z4132⟩⟩,⟨⟨(R u65 Z69 65),(R u96 Z1213 96),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3327⟩,⟨(R u65 Z441 65),Z1429,Z2537,Z3900⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 (R u65 Z1692 65) 101),Z2767,Z4033⟩,⟨Z1028,Z1958,(R (R u121 Z2945 121) u122 122),Z4157⟩⟩,⟨⟨(R u65 Z126 65),(R u57 Z1242 57),(R u37 Z2287 37),Z3525⟩,⟨Z502,Z1507,(R Z2591 u122 122),Z3947⟩,⟨Z906,(R u36 Z1774 36),Z2812,Z4057⟩,⟨(R u85 Z1060 85),(R u101 Z1997 101),Z3105,(R u85 Z1060 85)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z1312 u28 28) u58 58) u154 154),(R u106 Z2362 106),Z3642⟩,⟨(R u15 Z531 15),Z1543,Z2641,Z3986⟩,⟨Z941,(R (R (R (R u36 Z1839 36) u44 44) u52 52) u164 164),Z2858,Z4094⟩,⟨(R u21 Z1083 21),Z2047,(R (R (R Z3180 u58 58) u64 64) u190 190),(R u21 Z1083 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u85 Z1107 85),(R (R Z2063 u100 100) u112 112),Z3211⟩,⟨Z288,Z1331,Z2382,Z3665⟩,⟨(R (R Z560 u76 76) u79 79),Z1566,Z2646,Z3997⟩,⟨Z954,(R u37 (R Z1888 u5 5) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4099⟩⟩,⟨⟨(R u1 Z38 1),(R u85 Z1168 85),(R (R u106 Z2164 106) u122 122),(R u128 (R u96 Z3303 96) 128)⟩,⟨Z404,Z1388,(R (R Z2430 u79 79) u112 112),Z3818⟩,⟨Z719,(R u128 (R u96 Z1642 96) 128),(R u37 (R u21 Z2716 21) 37),Z4016⟩,⟨Z989,(R u37 Z1911 37),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185),Z4146⟩⟩,⟨⟨(R u1 Z91 1),(R u96 Z1219 96),Z2217,Z3488⟩,⟨Z459,(R u21 Z1449 21),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3908⟩,⟨(R u85 (R u65 Z873 65) 85),(R u36 Z1724 36),Z2777,Z4042⟩,⟨Z1039,(R u37 Z1970 37),(R u121 Z3036 121),Z4162⟩⟩,⟨⟨Z141,(R u121 Z1265 121),(R u101 Z2317 101),Z3551⟩,⟨(R u15 (R u12 Z513 12) 15),(R Z1521 u32 32),Z2607,Z3955⟩,⟨Z924,Z1808,Z2824,Z4062⟩,⟨(R u85 Z1066 85),Z2011,(R u57 Z3118 57),(R u85 Z1066 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1128,(R Z2086 u42 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R Z296 u69 69),(R Z1339 u122 122),(R u48 Z2387 48),Z3697⟩,⟨(R (R (R (R u12 Z589 12) u28 28) u44 44) u140 140),(R u15 Z1572 15),Z2678,Z4003⟩,⟨Z962,(R u101 Z1892 101),Z2889,Z4125⟩⟩,⟨⟨(R u1 Z44 1),Z1182,(R (R u106 Z2169 106) u122 122),Z3317⟩,⟨(R u1 Z411 1),Z1392,(R (R u48 (R (R Z2457 u16 16) u44 44) 48) u176 176),Z3824⟩,⟨Z723,(R u128 (R u96 Z1651 96) 128),(R u101 (R u85 Z2742 85) 101),Z4021⟩,⟨(R (R (R Z1011 u28 28) u52 52) u148 148),(R u101 Z1934 101),(R u121 Z2938 121),Z4150⟩⟩,⟨⟨(R u1 Z103 1),(R u96 Z1223 96),Z2221,Z3501⟩,⟨(R u12 Z471 12),(R u85 Z1475 85),Z2571,Z3916⟩,⟨Z896,(R u106 Z1756 106),Z2792,Z4046⟩,⟨(R u21 Z1045 21),(R Z1983 u167 167),(R u121 Z3040 121),Z4166⟩⟩,⟨⟨(R u36 (R u12 Z156 12) 36),(R u121 Z1277 121),(R u48 Z2332 48),Z3603⟩,⟨(R u15 (R u12 Z518 12) 15),Z1532,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3959⟩,⟨Z929,(R Z1813 u100 100),Z2838,Z4084⟩,⟨(R u85 (R Z1075 u69 69) 85),(R u48 Z2020 48),(R u121 Z3143 121),(R u85 (R Z1075 u69 69) 85)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u21 Z1133 21),(R u121 Z2102 121),(R u128 Z3245 128)⟩,⟨Z336,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u48 (R u15 Z2391 15) 48),Z3747⟩,⟨Z651,(R u96 Z1584 96),Z2686,Z4007⟩,⟨Z970,(R u101 Z1898 101),(R u128 Z2903 128),Z4129⟩⟩,⟨⟨(R u65 Z65 65),Z1201,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3322⟩,⟨(R u65 Z434 65),Z1424,Z2488,Z3868⟩,⟨(R u96 Z817 96),(R u37 (R u1 Z1672 1) 37),Z2764,Z4029⟩,⟨Z1016,(R u101 Z1938 101),(R u121 Z2942 121),Z4154⟩⟩,⟨⟨(R u65 Z117 65),(R u96 Z1228 96),Z2276,Z3519⟩,⟨Z491,(R u85 Z1490 85),Z2586,Z3943⟩,⟨Z901,(R u36 Z1770 36),Z2803,Z4051⟩,⟨(R u21 Z1052 21),(R u101 Z1988 101),(R u128 Z3096 128),(R u21 Z1052 21)⟩⟩,⟨⟨(R u36 (R u12 Z161 12) 36),Z1305,(R u48 Z2345 48),Z3635⟩,⟨(R u12 Z522 12),(R u96 Z1539 96),Z2636,Z3983⟩,⟨Z933,(R u36 Z1822 36),Z2851,Z4090⟩,⟨(R u21 Z1079 21),(R u48 (R u36 Z2029 36) 48),Z3166,(R u21 Z1079 21)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u85 Z1157 85),(R u106 Z2152 106),(R u128 (R u96 Z3294 96) 128)⟩,⟨Z400,Z1369,Z2399,Z3811⟩,⟨Z671,Z1597,(R Z2698 u100 100),Z4012⟩,⟨Z980,(R u37 Z1906 37),(R u57 Z2925 57),Z4142⟩⟩,⟨⟨(R u65 Z70 65),Z1214,Z2202,Z3328⟩,⟨(R u65 Z443 65),(R u96 Z1431 96),Z2541,Z3901⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 (R u65 Z1698 65) 101),Z2768,Z4034⟩,⟨Z1029,(R u37 Z1959 37),(R u121 Z3026 121),Z4158⟩⟩,⟨⟨(R u65 Z127 65),(R u57 Z1245 57),(R u101 Z2304 101),Z3545⟩,⟨(R u106 Z503 106),Z1510,(R Z2592 u122 122),Z3948⟩,⟨Z920,(R u36 Z1775 36),Z2813,Z4058⟩,⟨(R u85 Z1061 85),(R u101 Z1998 101),(R u57 Z3106 57),(R u85 Z1061 85)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z1314 u28 28) u58 58) u154 154),Z2365,Z3644⟩,⟨Z532,Z1545,Z2642,Z3989⟩,⟨Z943,(R (R (R (R u36 Z1842 36) u44 44) u52 52) u164 164),Z2859,Z4095⟩,⟨(R u21 Z1085 21),Z2053,(R (R (R Z3181 u58 58) u64 64) u190 190),(R u21 Z1085 21)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u85 Z1108 85),Z2064,Z3231⟩,⟨Z290,(R Z1336 u122 122),(R u48 Z2383 48),Z3666⟩,⟨(R u12 Z567 12),(R u15 Z1569 15),Z2674,Z3998⟩,⟨Z956,(R u101 Z1889 101),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4100⟩⟩,⟨⟨(R u1 Z39 1),(R u85 Z1170 85),(R (R u106 Z2166 106) u122 122),(R u128 (R u96 Z3305 96) 128)⟩,⟨Z405,Z1389,(R (R Z2432 u79 79) u112 112),Z3820⟩,⟨Z720,(R u128 (R u96 Z1645 96) 128),(R u37 (R u21 Z2719 21) 37),Z4017⟩,⟨Z992,(R u37 Z1913 37),(R u121 Z2935 121),Z4147⟩⟩,⟨⟨(R u1 Z92 1),Z1220,Z2218,Z3491⟩,⟨(R u12 Z460 12),(R u21 Z1456 21),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3913⟩,⟨(R u85 (R u65 Z875 65) 85),(R u36 Z1728 36),Z2778,Z4043⟩,⟨Z1040,(R u37 Z1971 37),(R u121 Z3037 121),Z4163⟩⟩,⟨⟨(R u12 Z149 12),(R u121 Z1268 121),(R u101 Z2322 101),Z3557⟩,⟨(R u12 Z515 12),(R Z1524 u32 32),Z2610,Z3956⟩,⟨Z925,Z1809,Z2829,Z4063⟩,⟨(R u85 Z1068 85),(R u48 (R u36 Z2016 36) 48),(R u121 Z3132 121),(R u85 Z1068 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1129,(R u121 (R u106 Z2093 106) 121),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z298 u69 69),(R Z1340 u122 122),(R u48 Z2388 48),Z3701⟩,⟨(R (R (R (R (R u12 Z590 12) u16 16) u28 28) u44 44) u140 140),(R u15 Z1573 15),Z2680,Z4004⟩,⟨Z967,(R u101 Z1894 101),(R u128 Z2893 128),Z4126⟩⟩,⟨⟨(R u1 Z45 1),Z1188,Z2170,Z3318⟩,⟨(R u1 Z414 1),Z1393,(R (R (R u48 (R (R Z2458 u16 16) u44 44) 48) u64 64) u176 176),Z3825⟩,⟨(R u15 Z740 15),(R u96 Z1653 96),(R u101 (R u85 Z2745 85) 101),Z4024⟩,⟨(R (R (R Z1013 u28 28) u52 52) u148 148),(R u101 Z1935 101),(R u121 Z2939 121),Z4151⟩⟩,⟨⟨(R u1 Z104 1),(R u96 Z1225 96),Z2222,Z3505⟩,⟨(R u12 Z473 12),(R u85 Z1481 85),Z2573,Z3917⟩,⟨Z897,(R u106 Z1758 106),Z2796,Z4047⟩,⟨(R u21 Z1046 21),(R u101 Z1985 101),(R u121 Z3041 121),Z4167⟩⟩,⟨⟨(R u12 Z158 12),(R u121 Z1280 121),(R u48 Z2333 48),Z3604⟩,⟨(R u15 (R u12 Z519 12) 15),Z1536,(R (R (R Z2618 u52 52) u59 59) u179 179),Z3960⟩,⟨Z930,(R Z1814 u100 100),Z2839,Z4087⟩,⟨Z1076,(R u48 (R u36 Z2022 36) 48),(R u121 Z3144 121),Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u21 Z1140 21),(R u121 Z2106 121),(R u128 Z3246 128)⟩,⟨(R (R Z352 u69 69) u79 79),(R (R (R Z1364 u28 28) u59 59) u155 155),(R u48 (R u15 Z2392 15) 48),Z3749⟩,⟨Z654,(R u96 Z1586 96),Z2688,Z4008⟩,⟨Z971,(R u101 Z1901 101),Z2908,Z4130⟩⟩,⟨⟨(R u65 Z67 65),(R Z1203 u32 32),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3323⟩,⟨(R u65 Z437 65),(R u96 Z1425 96),(R u57 Z2490 57),Z3898⟩,⟨Z830,(R u37 (R u1 Z1677 1) 37),Z2765,Z4030⟩,⟨Z1019,(R u101 Z1939 101),(R u121 Z2943 121),Z4155⟩⟩,⟨⟨(R u65 Z118 65),Z1235,(R u37 Z2278 37),Z3521⟩,⟨(R u106 Z492 106),(R u85 Z1493 85),(R Z2588 u122 122),Z3944⟩,⟨Z903,(R u36 Z1771 36),Z2806,Z4052⟩,⟨(R u21 Z1053 21),(R u101 Z1995 101),(R u128 Z3097 128),(R u21 Z1053 21)⟩⟩,⟨⟨Z173,(R (R (R Z1310 u28 28) u58 58) u154 154),Z2349,Z3639⟩,⟨Z528,(R u96 Z1540 96),Z2639,Z3984⟩,⟨Z934,(R u36 Z1825 36),Z2855,Z4092⟩,⟨(R u21 Z1080 21),(R u36 Z2030 36),Z3178,(R u21 Z1080 21)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u85 Z1159 85),(R u106 Z2154 106),(R u128 Z3295 128)⟩,⟨Z401,Z1375,(R u15 Z2401 15),Z3813⟩,⟨Z690,(R u128 (R u96 Z1636 96) 128),(R Z2699 u100 100),Z4013⟩,⟨Z982,(R u37 Z1907 37),(R u57 Z2926 57),Z4143⟩⟩,⟨⟨(R u65 Z71 65),(R u96 Z1216 96),Z2205,Z3376⟩,⟨(R u65 Z446 65),(R u96 Z1433 96),Z2548,Z3902⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 (R u65 Z1703 65) 101),Z2770,Z4036⟩,⟨Z1036,(R u37 Z1960 37),(R u121 Z3027 121),Z4159⟩⟩,⟨⟨(R u65 Z128 65),(R u57 Z1248 57),(R u101 Z2310 101),Z3546⟩,⟨(R u106 Z504 106),Z1518,(R Z2593 u122 122),Z3951⟩,⟨Z921,Z1782,Z2814,Z4059⟩,⟨(R u85 Z1062 85),(R u101 Z1999 101),(R u57 Z3111 57),(R u85 Z1062 85)⟩⟩,⟨⟨(R Z272 u5 5),Z1319,(R u106 Z2373 106),Z3645⟩,⟨Z554,Z1546,Z2643,Z3990⟩,⟨Z944,(R (R (R (R u36 Z1843 36) u44 44) u52 52) u164 164),Z2863,Z4096⟩,⟨(R u85 Z1103 85),(R (R Z2058 u100 100) u112 112),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u85 Z1103 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u85 Z1109 85),(R u57 Z2076 57),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z291,(R Z1337 u122 122),(R u48 Z2385 48),Z3668⟩,⟨(R (R (R (R u12 Z587 12) u16 16) u44 44) u140 140),(R u15 Z1570 15),Z2675,Z4001⟩,⟨Z957,(R u101 Z1890 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4101⟩⟩,⟨⟨(R u1 Z40 1),(R u85 Z1171 85),(R (R u106 Z2167 106) u122 122),(R u128 (R u96 Z3308 96) 128)⟩,⟨Z406,Z1390,(R u48 Z2437 48),Z3821⟩,⟨Z721,(R u128 (R u96 Z1647 96) 128),(R u37 (R u21 Z2720 21) 37),Z4018⟩,⟨Z995,(R u101 Z1932 101),(R u121 Z2936 121),Z4148⟩⟩,⟨⟨(R u1 Z99 1),Z1221,Z2219,Z3495⟩,⟨(R u12 Z462 12),(R u21 Z1458 21),(R (R (R Z2567 u52 52) u58 58) u178 178),Z3914⟩,⟨Z883,(R Z1737 u42 42),Z2790,Z4044⟩,⟨Z1041,(R u37 Z1972 37),(R u121 Z3038 121),Z4164⟩⟩,⟨⟨(R u36 (R u12 Z150 12) 36),(R u121 Z1271 121),Z2325,Z3559⟩,⟨(R u12 Z516 12),(R u96 Z1527 96),Z2613,Z3957⟩,⟨Z927,Z1810,Z2830,Z4064⟩,⟨(R u85 Z1069 85),(R u36 Z2017 36),(R u121 Z3137 121),(R u85 Z1069 85)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u21 Z1130 21),(R u121 (R u106 Z2096 106) 121),(R u128 Z3239 128)⟩,⟨Z300,Z1341,(R u48 (R u15 Z2389 15) 48),Z3703⟩,⟨(R (R (R (R (R u12 Z591 12) u16 16) u28 28) u44 44) u140 140),(R u96 Z1580 96),Z2682,Z4005⟩,⟨Z968,(R u101 Z1895 101),(R u128 Z2894 128),Z4127⟩⟩,⟨⟨(R u65 Z63 65),Z1189,Z2181,Z3319⟩,⟨(R u1 Z415 1),(R u96 Z1421 96),(R (R (R u48 (R (R Z2460 u16 16) u44 44) 48) u64 64) u176 176),Z3854⟩,⟨(R u15 Z743 15),Z1659,(R u101 (R u85 Z2746 85) 101),Z4026⟩,⟨(R (R (R Z1014 u28 28) u52 52) u148 148),(R u101 Z1936 101),(R u121 Z2940 121),Z4152⟩⟩,⟨⟨(R u65 Z115 65),(R u96 Z1226 96),(R u106 Z2252 106),Z3506⟩,⟨Z476,(R u85 Z1482 85),Z2577,Z3941⟩,⟨Z898,(R Z1761 u100 100),Z2798,Z4048⟩,⟨(R u21 Z1048 21),(R u101 Z1986 101),Z3052,(R u21 Z1048 21)⟩⟩,⟨⟨(R u36 (R u12 Z159 12) 36),Z1282,(R u48 Z2343 48),Z3613⟩,⟨(R u12 Z520 12),(R u96 Z1537 96),(R (R (R Z2619 u52 52) u59 59) u179 179),Z3981⟩,⟨Z931,(R Z1815 u100 100),Z2849,Z4088⟩,⟨(R u21 Z1077 21),(R u48 Z2025 48),Z3155,(R u21 Z1077 21)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u21 Z1142 21),(R u121 Z2109 121),Z3252⟩,⟨Z353,(R (R (R Z1365 u28 28) u59 59) u155 155),Z2394,Z3756⟩,⟨(R (R Z668 u69 69) u79 79),(R u96 Z1588 96),(R Z2694 u100 100),Z4009⟩,⟨Z972,(R u101 (R Z1904 u69 69) 101),(R u57 Z2923 57),Z4131⟩⟩,⟨⟨(R u65 Z68 65),(R Z1206 u32 32),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3325⟩,⟨(R u65 Z440 65),(R u96 Z1427 96),(R u121 Z2516 121),Z3899⟩,⟨(R u21 (R u1 Z836 1) 21),(R u37 (R u1 Z1678 1) 37),Z2766,Z4032⟩,⟨Z1022,Z1957,(R u121 Z2944 121),Z4156⟩⟩,⟨⟨(R u65 Z125 65),(R u57 Z1239 57),(R u37 Z2281 37),Z3524⟩,⟨(R u106 Z495 106),Z1500,(R Z2589 u122 122),Z3945⟩,⟨Z904,(R u36 Z1773 36),Z2811,Z4055⟩,⟨(R u21 (R Z1059 u5 5) 21),(R u101 Z1996 101),(R Z3102 u122 122),(R u21 (R Z1059 u5 5) 21)⟩⟩,⟨⟨Z179,(R (R (R Z1311 u28 28) u58 58) u154 154),(R Z2354 u42 42),Z3641⟩,⟨(R u15 Z529 15),(R u96 Z1542 96),Z2640,Z3985⟩,⟨Z936,(R u36 Z1831 36),Z2856,Z4093⟩,⟨(R u21 Z1081 21),(R u48 Z2031 48),(R (R (R Z3179 u58 58) u64 64) u190 190),(R u21 Z1081 21)⟩⟩⟩,⟨⟨⟨Z35,(R u85 Z1166 85),(R u106 Z2158 106),(R u128 (R u96 Z3297 96) 128)⟩,⟨Z402,Z1381,Z2420,Z3816⟩,⟨(R (R Z695 u16 16) u142 142),(R u128 (R u96 Z1639 96) 128),Z2700,Z4014⟩,⟨Z983,(R u37 Z1908 37),(R u57 Z2927 57),Z4144⟩⟩,⟨⟨Z88,(R u96 Z1217 96),Z2206,Z3412⟩,⟨(R u65 Z449 65),Z1435,Z2560,Z3904⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 (R u65 Z1704 65) 101),Z2771,Z4037⟩,⟨Z1037,(R u37 Z1961 37),(R u121 Z3028 121),Z4160⟩⟩,⟨⟨(R u65 Z129 65),(R u57 Z1251 57),(R u101 Z2311 101),Z3547⟩,⟨(R u106 Z505 106),Z1519,Z2594,Z3953⟩,⟨Z922,Z1785,Z2815,Z4060⟩,⟨(R u85 Z1064 85),(R u101 Z2000 101),(R u57 Z3112 57),(R u85 Z1064 85)⟩⟩,⟨⟨Z284,Z1322,(R u106 Z2374 106),Z3661⟩,⟨Z558,Z1553,Z2644,Z3991⟩,⟨Z945,(R (R (R (R u36 Z1844 36) u44 44) u52 52) u164 164),Z2869,Z4097⟩,⟨(R u85 Z1104 85),(R (R Z2059 u100 100) u112 112),(R u128 Z3198 128),(R u85 Z1104 85)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
