import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s2596218 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15033720928) (lf 57349) (lf 57349)) (lf 1417379) (lf 132506252353681) (lf 137455463973042)) (node (node (lf 756688309476966532) (lf 14227767368) (lf 756688309476966532) (lf 756688309476966532)) (lf 3959857203) (lf 136903762026649) (lf 3383707)) (node (lf 1677910023) (lf 12953559221) (lf 123710025162959) (lf 3375433)) (node (lf 1319057) (lf 12175328519692063703106) (lf 1007723) (lf 3252619))) (node (node (node (lf 1409359877) (lf 123156577386536) (lf 1409359877) (lf 1409359877)) (lf 15906250925) (lf 14430134419) (lf 16980599003)) (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (lf 12685058227) (lf 14832853147) (lf 3178785)) (node (lf 18143619751945) (lf 12953575599) (lf 53332689952801) (lf 3424597)) (node (lf 123708011454617) (lf 100344827939109294114897932) (lf 16980484269) (lf 3506559))) (node (node (node (lf 7231862348606289805445) (lf 16644472884) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 11879702671) (lf 972894631594852500) (lf 1139548160517701820)) (node (node (lf 10403094675) (lf 2031851) (lf 10403094675) (lf 10403094675)) (lf 16711590041) (lf 12839492372788973043788) (lf 3506473)) (node (lf 1269907) (lf 1614019) (lf 1594332548849745954) (lf 3318163)) (node (lf 12148088997) (lf 5302181903) (lf 17114718383) (lf 10939990040))) (node (node (node (lf 7305658333200028598407) (lf 1597512) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524493969) (lf 118211661586583) (lf 1148553160883421374)) (node (lf 10268876947) (lf 12685107355) (lf 16980353229) (lf 3408183)) (node (lf 12819062935) (lf 47833655336967) (lf 135255501095078) (lf 3244399)) (node (lf 26940786663461) (lf 53331750412361) (lf 132507057856721) (lf 11274616867)))) (node (node (node (node (lf 9518817198302440767492) (lf 16107462768) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1532079) (lf 1080987069898670224) (lf 2089207)) (node (node (lf 9731940485) (lf 16107044936) (lf 9731940485) (lf 9731940485)) (lf 12148170899) (lf 1117012018962530456) (lf 3490067)) (node (lf 5838659591) (lf 16980123837) (lf 15101321423) (lf 3490121)) (node (lf 12953329817) (lf 1695939) (lf 1941613) (lf 3375485))) (node (node (node (lf 4630683653) (lf 16644374568) (lf 4630683653) (lf 4630683653)) (lf 12684992653) (lf 46734814781461) (lf 16846119099)) (node (node (lf 1187857) (lf 16644751446) (lf 1187857) (lf 1187857)) (lf 846776247694688404) (lf 14698569883) (lf 3293473)) (node (lf 1261025489527668744) (lf 17114325167) (lf 1585320401323032608) (lf 3359063)) (node (lf 319523) (lf 14027432077) (lf 1957999) (lf 92368640737296))) (node (node (node (lf 2617434119) (lf 1597632) (lf 2617434119) (lf 2617434119)) (lf 16040452263) (lf 47834326425623) (lf 69827243532351)) (node (node (lf 12013756563) (lf 17047576702) (lf 12013756563) (lf 12013756563)) (lf 16711491737) (lf 139103053766869) (lf 3244331)) (node (lf 14832328853) (lf 46734412161093) (lf 15906414757) (lf 3473761)) (node (lf 11611185285) (lf 14027448519) (lf 1974385) (lf 10201096216))) (node (node (node (lf 40134925950983) (lf 14362894422) (lf 40134925950983) (lf 40134925950983)) (lf 132503030849681) (lf 9076798002144061571222) (lf 3195139)) (node (lf 117110136283283) (lf 16845856923) (lf 69825498701915) (lf 3522871)) (node (lf 12819030159) (lf 118211393151111) (lf 1974505) (lf 3375473)) (node (lf 10920688686960707141640) (lf 62127843418185) (lf 1085498367650955440) (lf 1572899)))) (node (node (node (node (lf 1597573) (lf 16912769148) (lf 1597573) (lf 1597573)) (lf 3288703013) (lf 6107603027) (lf 136905708339416)) (node (node (lf 13758472325) (lf 117661971955796) (lf 13758472325) (lf 13758472325)) (lf 33538661834773) (lf 6376104027) (lf 3375385)) (node (lf 14429659287) (lf 16980091053) (lf 17114587355) (lf 3244363)) (node (lf 15101075617) (lf 1053962173398220994) (lf 13429734148749316948012) (lf 3473789))) (node (node (node (lf 11074084997) (lf 12080144436) (lf 11074084997) (lf 11074084997)) (lf 1433647) (lf 1531270608053633044) (lf 1711436586065690716)) (node (node (lf 7674566190327676371080) (lf 15772418144) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 170428463464486) (lf 53332555817045) (lf 3309861)) (node (lf 14563877013) (lf 12953575585) (lf 123709890961617) (lf 3490135)) (node (lf 1368227) (lf 15906611405) (lf 13503584176538449985582) (lf 9664266256))) (node (node (node (lf 11208302727) (lf 15033958496) (lf 11208302727) (lf 11208302727)) (lf 8781505959783715618958) (lf 1540278906820018198) (lf 1720444884831944766)) (node (node (lf 29138736029715) (lf 16913465468) (lf 29138736029715) (lf 29138736029715)) (lf 136351522816152) (lf 139103322218709) (lf 3178801)) (node (lf 990879889287708812) (lf 11953868503918561476612) (lf 15839297700) (lf 3195235)) (node (lf 3154452519) (lf 14966972615) (lf 62129722499121) (lf 117657945423896))) (node (node (node (lf 22541666230281) (lf 16107044931) (lf 22541666230281) (lf 22541666230281)) (lf 132504104607917) (lf 123709622509781) (lf 3293443)) (node (lf 12147925125) (lf 68723570810925) (lf 69825364451415) (lf 3350935)) (node (lf 999903581619568782) (lf 40136939708425) (lf 16175145129) (lf 3482023)) (node (lf 11342766245) (lf 62127843385361) (lf 679987) (lf 1597603)))) (node (node (node (node (lf 1335443) (lf 11274838056) (lf 1335443) (lf 1335443)) (lf 3020201997) (lf 14430150867) (lf 8389615675)) (node (node (lf 9731956871) (lf 131955623329876) (lf 9731956871) (lf 9731956871)) (lf 1387141674136125460) (lf 104576584825608357357961242) (lf 3490073)) (node (lf 963853893275631750) (lf 8523341871) (lf 17114587343) (lf 3457357)) (node (lf 12953329809) (lf 7315529805) (lf 16175177901) (lf 3383707))) (node (node (node (lf 13221601413) (lf 117659824472116) (lf 13221601413) (lf 13221601413)) (lf 4228243495) (lf 121510599237829) (lf 139105067180253)) (node (node (lf 7674638256168252833928) (lf 139653010145376) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 12953493673) (lf 68725987057749) (lf 3375401)) (node (lf 1269787) (lf 565315) (lf 1013431976714764448) (lf 3244381)) (node (lf 29139809902597) (lf 5436465223) (lf 140203907735759) (lf 16644177936))) (node (node (node (lf 13355835527) (lf 2031808) (lf 13355835527) (lf 13355835527)) (lf 62125695672361) (lf 119311441748167) (lf 1148555360443678942)) (node (lf 46730922074117) (lf 8254890043) (lf 16980386013) (lf 3473717)) (node (lf 990895282853150860) (lf 14295801989) (lf 16040648871) (lf 3178861)) (node (lf 11342766215) (lf 14966972559) (lf 13577312605488242360368) (lf 131951596797976))) (node (node (node (lf 84122371432583) (lf 16912449603) (lf 84122371432583) (lf 84122371432583)) (lf 132504104607889) (lf 123709622509721) (lf 3449251)) (node (lf 7822230218758660702340) (lf 139101174472891) (lf 12913288357382577635406) (lf 3162439)) (node (lf 53328528744465) (lf 99135754491495030974873608) (lf 16712016041) (lf 3391859)) (node (lf 8560081976655523119240) (lf 132505178595473) (lf 2023603) (lf 14228414548))))) (node (node (node (node (node (lf 155653) (lf 1925155) (lf 155653) (lf 155653)) (lf 1532077) (lf 1080987069898670284) (lf 17114800375)) (node (node (lf 756688309946753158) (lf 14362001480) (lf 756688309946753158) (lf 756688309946753158)) (lf 483379) (lf 136904298930329) (lf 3211535)) (node (lf 47830433718279) (lf 139101174472885) (lf 140202833862871) (lf 3408201)) (node (lf 1581217) (lf 1695949) (lf 1941739) (lf 3449251))) (node (node (node (lf 2483101701) (lf 11275165736) (lf 2483101701) (lf 2483101701)) (lf 12684992677) (lf 8043744303020015894674) (lf 16980598971)) (node (node (lf 13892706439) (lf 14362173526) (lf 13892706439) (lf 13892706439)) (lf 12148170917) (lf 14967070931) (lf 3211553)) (node (lf 1261025489527685140) (lf 140200686117039) (lf 1585320401457348688) (lf 3473749)) (node (lf 123708011454609) (lf 14027432133) (lf 15906480301) (lf 3539327))) (node (node (node (lf 1105927) (lf 138550545711156) (lf 1105927) (lf 1105927)) (lf 16040468655) (lf 990909030104334484) (lf 139104060407996)) (node (node (lf 12013707411) (lf 16912449643) (lf 12013707411) (lf 12013707411)) (lf 12953395353) (lf 123709890978005) (lf 3522857)) (node (lf 1532059) (lf 1630403) (lf 15906709701) (lf 3375457)) (node (lf 11342749829) (lf 7449862223) (lf 16040714415) (lf 92369177608216))) (node (node (node (lf 1122313) (lf 14227767363) (lf 1122313) (lf 1122313)) (lf 132503030849705) (lf 122609976533143) (lf 9408965512754617893054)) (node (lf 117108257235091) (lf 12819325107) (lf 9298167940976811344076) (lf 3424567)) (node (lf 14966546583) (lf 12027628456416746422278) (lf 135255903748262) (lf 3285391)) (node (lf 22542605918217) (lf 62127843434569) (lf 1085498367919587504) (lf 11275624488)))) (node (node (node (node (lf 1106053) (lf 2031651) (lf 1106053) (lf 1106053)) (lf 1925295) (lf 1080987069898653840) (lf 17114783959)) (node (node (lf 11611021453) (lf 2031688) (lf 11611021453) (lf 11611021453)) (lf 12550824083) (lf 1117015867454570648) (lf 3178773)) (node (lf 10256777027746147745798) (lf 12685058221) (lf 17114603743) (lf 3539273)) (node (lf 15100813465) (lf 1794255) (lf 68727060930637) (lf 3391869))) (node (node (node (lf 4630814725) (lf 138549740404776) (lf 4630814725) (lf 4630814725)) (lf 15906349229) (lf 51132995510293) (lf 9372081034554964132026)) (node (node (lf 82209907429028706310520840) (lf 138552827412566) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (lf 4228276263) (lf 16846119067) (lf 3326241)) (node (lf 10268893333) (lf 1144019871287689390) (lf 123710025212121) (lf 3408215)) (node (lf 417827) (lf 14832738501) (lf 69826572574799) (lf 98965710602256))) (node (node (node (lf 4764917767) (lf 1572936) (lf 4764917767) (lf 4764917767)) (lf 12819226767) (lf 52232641372183) (lf 69826438225983)) (node (node (lf 14161240211) (lf 16644964464) (lf 14161240211) (lf 14161240211)) (lf 105565197238424) (lf 14832853205) (lf 3260715)) (node (lf 12684845197) (lf 42336097181701) (lf 15839592644) (lf 3490145)) (node (lf 12148056197) (lf 14966989007) (lf 62129856946257) (lf 13087473688))) (node (node (node (lf 22541666164741) (lf 15033172035) (lf 22541666164741) (lf 22541666164741)) (lf 106114751766697) (lf 9076770979996205891734) (lf 3227907)) (node (lf 10268876933) (lf 9224227824150620029082) (lf 53332690001999) (lf 3391803)) (node (lf 855771900466610318) (lf 13893165191) (lf 2040041) (lf 3408241)) (node (lf 10920940888539839889416) (lf 62128917192781) (lf 1085497268139327664) (lf 1573027)))) (node (node (node (node (lf 1204359) (lf 17046986878) (lf 1204359) (lf 1204359)) (lf 4094042157) (lf 5704933395) (lf 2056315)) (node (node (lf 13758734477) (lf 123159530176596) (lf 13758734477) (lf 13758734477)) (lf 29140480991253) (lf 6241869907) (lf 3408153)) (node (lf 118207768879239) (lf 9298023808194401697964) (lf 140202699579599) (lf 3260747)) (node (lf 10805780625) (lf 1679437) (lf 13429788191944845393964) (lf 3506557))) (node (node (node (lf 13221568645) (lf 13087703092) (lf 13221568645) (lf 13221568645)) (lf 3288719399) (lf 1531274456545656852) (lf 1711436586065690684)) (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 170428463464470) (lf 68725987057755) (lf 3211559)) (node (lf 14563942553) (lf 12953559201) (lf 123709890961569) (lf 3539287)) (node (lf 1466531) (lf 15906480269) (lf 17114734831) (lf 116557896908816))) (node (node (node (lf 13355786375) (lf 1572971) (lf 13355786375) (lf 13355786375)) (lf 1450033) (lf 1540282755446259734) (lf 1720444884026638398)) (node (node (lf 46730922074131) (lf 17047683198) (lf 46730922074131) (lf 46730922074131)) (lf 136352328122520) (lf 15101305045) (lf 3375413)) (node (lf 990895282853200020) (lf 14295867589) (lf 129757942939812) (lf 3228003)) (node (lf 2751782919) (lf 16040714439) (lf 13577312605488510992464) (lf 123155503644696))) (node (node (node (lf 40133852274697) (lf 16107724912) (lf 40133852274697) (lf 40133852274697)) (lf 106114751733905) (lf 136903762043093) (lf 3326211)) (node (lf 14295408773) (lf 1423171021246464044) (lf 69825364418639) (lf 3178821)) (node (lf 999903581619536014) (lf 57729259986953) (lf 16712016041) (lf 3506545)) (node (lf 11879653543) (lf 62128917192721) (lf 1666398938913718322) (lf 589859)))) (node (node (node (node (lf 1597587) (lf 11274879016) (lf 1597587) (lf 1597587)) (lf 7315234853) (lf 14698586323) (lf 8523833435)) (node (node (lf 113809185431687) (lf 16644735060) (lf 113809185431687) (lf 113809185431687)) (lf 1387137825643986964) (lf 14967087323) (lf 3522841)) (node (lf 1253401) (lf 1432213954964701230) (lf 9371954918371161194702) (lf 3359055)) (node (lf 15100813457) (lf 6241755205) (lf 139104396091597) (lf 3408255))) (node (node (node (lf 11074183301) (lf 123157382692916) (lf 11074183301) (lf 11074183301)) (lf 7449468967) (lf 119311307415701) (lf 139105000063196)) (node (node (lf 1812127763) (lf 16107044971) (lf 1812127763) (lf 1812127763)) (lf 12953493657) (lf 68725987057741) (lf 3408169)) (node (lf 155035032051730) (lf 581699) (lf 1013431976714698912) (lf 3277149)) (node (lf 10773096719422698307588) (lf 6376005711) (lf 140203907735727) (lf 138548129792016))) (node (node (node (lf 11208417415) (lf 16913006716) (lf 11208417415) (lf 11208417415)) (lf 62125695639569) (lf 122610110881991) (lf 1148555360443678910)) (node (lf 46732801155093) (lf 94905178124558541550665754) (lf 139103053717709) (lf 3506485)) (node (lf 12819112091) (lf 954875284410613892) (lf 135255904026822) (lf 3309933)) (node (lf 11745419399) (lf 16040714383) (lf 13577312604388730732592) (lf 16644243480))) (node (node (node (lf 92918464454791) (lf 16913031292) (lf 92918464454791) (lf 92918464454791)) (lf 8855301943827497320616) (lf 136903762043033) (lf 3482023)) (node (lf 1237015) (lf 12685107381) (lf 123710025195735) (lf 3211591)) (node (lf 158331889188880) (lf 12101532526851584983048) (lf 893035) (lf 3424627)) (node (lf 483375) (lf 132506252353741) (lf 2056403) (lf 14362001443))))) (node (node (node (node (node (lf 548869) (lf 1925283) (lf 548869) (lf 548869)) (lf 1925293) (lf 1008921229322190992) (lf 2040055)) (node (node (lf 756688309946753156) (lf 15033172040) (lf 756688309946753156) (lf 756688309946753156)) (lf 417811) (lf 1117015867454570708) (lf 3490065)) (node (lf 5838675991) (lf 12953559213) (lf 15101321431) (lf 3424585)) (node (lf 1843361) (lf 1679555) (lf 1958123) (lf 3187075))) (node (node (node (lf 4630585349) (lf 15771959336) (lf 4630585349) (lf 4630585349)) (lf 11611185293) (lf 1744981) (lf 17114816731)) (node (node (lf 13892968591) (lf 15772336214) (lf 13892968591) (lf 13892968591)) (lf 12685058213) (lf 16846151899) (lf 3244321)) (node (lf 1261021641035644936) (lf 17114341567) (lf 1585320401457348640) (lf 3490133)) (node (lf 1335331) (lf 14832771277) (lf 139104127393965) (lf 83572547584016))) (node (node (node (lf 2617319431) (lf 139650057355316) (lf 2617319431) (lf 2617319431)) (lf 12819226791) (lf 990910679573102740) (lf 2089087)) (node (node (lf 10403111059) (lf 16913358972) (lf 10403111059) (lf 10403111059)) (lf 16711688361) (lf 139103322218715) (lf 3162411)) (node (lf 1794203) (lf 1728707) (lf 15906709669) (lf 3408225)) (node (lf 99517413499013) (lf 7449731087) (lf 140203773255855) (lf 98966247473176))) (node (node (node (lf 22541666164743) (lf 14228676692) (lf 22541666164743) (lf 22541666164743)) (lf 106114751783057) (lf 9076798002144061571270) (lf 3162371)) (node (lf 12147925139) (lf 12819325083) (lf 1826911) (lf 3473719)) (node (lf 12819062927) (lf 12027664488512300269574) (lf 1908841) (lf 3309935)) (node (lf 57727112241189) (lf 62128917192783) (lf 8892402629997261095088) (lf 12080021539)))) (node (node (node (node (lf 1204357) (lf 2031779) (lf 1204357) (lf 1204357)) (lf 1053944579064430754) (lf 1728595) (lf 2023639)) (node (node (lf 13758505101) (lf 16912449608) (lf 13758505101) (lf 13758505101)) (lf 837768498751226002) (lf 1117015867454554264) (lf 3227925)) (node (lf 10268893331) (lf 139100905971885) (lf 140202699612375) (lf 3162443)) (node (lf 12953329809) (lf 1925327) (lf 68727060930605) (lf 3416479))) (node (node (node (lf 9463472261) (lf 139649252048936) (lf 9463472261) (lf 9463472261)) (lf 15906218125) (lf 1531274456545771588) (lf 2072701)) (node (node (lf 97316511015053) (lf 139652339056726) (lf 97316511015053) (lf 97316511015053)) (lf 4228276247) (lf 9224371956933029675162) (lf 3178789)) (node (lf 14563877015) (lf 12953575613) (lf 123710025179345) (lf 3424599)) (node (lf 811043) (lf 15906480325) (lf 69826572574767) (lf 12886081552))) (node (node (node (lf 4765048839) (lf 14228652116) (lf 4765048839) (lf 4765048839)) (lf 16040583343) (lf 1540282755446358086) (lf 1720444884832075870)) (node (node (lf 7748434236364146507923) (lf 138554572243056) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 136352328220840) (lf 16980353243) (lf 3309867)) (node (lf 14832328845) (lf 46734143692805) (lf 15839592612) (lf 3514795)) (node (lf 6641602578041397330052) (lf 16040730831) (lf 62129856946225) (lf 10201137176))) (node (node (node (lf 40133852209157) (lf 15033983072) (lf 40133852209157) (lf 40133852209157)) (lf 97318390276241) (lf 9076798002144061472918) (lf 3252619)) (node (lf 14295441557) (lf 1548349) (lf 69825498701911) (lf 3178813)) (node (lf 999887088542466190) (lf 14430036103) (lf 1908905) (lf 3441009)) (node (lf 10920940892388331929608) (lf 62128917192777) (lf 1007699) (lf 1597475)))) (node (node (node (node (lf 1335431) (lf 98967321215016) (lf 1335431) (lf 1335431)) (lf 7315267629) (lf 6107619411) (lf 8523849851)) (node (node (lf 918828891648401540) (lf 14227955796) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661720085) (lf 6376087635) (lf 3424537)) (node (lf 14429642899) (lf 1564735) (lf 14967038159) (lf 3293515)) (node (lf 12953329817) (lf 5436448837) (lf 16980517101) (lf 3539325))) (node (node (node (lf 10000375941) (lf 12080185396) (lf 10000375941) (lf 10000375941)) (lf 4228259887) (lf 119311307530437) (lf 1711436586065559612)) (node (node (lf 7674638256168252850316) (lf 16644833376) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 170427658059798) (lf 68725718605909) (lf 3227943)) (node (lf 14563877001) (lf 869299194305052832) (lf 123709622460577) (lf 3440987)) (node (lf 1351717) (lf 8707854109071898083468) (lf 16175194319) (lf 117657408552976))) (node (node (node (lf 10134610055) (lf 1925312) (lf 10134610055) (lf 10134610055)) (lf 26941189333009) (lf 12617996332616565440534) (lf 140204578824415)) (node (node (lf 46732801122323) (lf 139654889193596) (lf 46732801122323) (lf 46732801122323)) (lf 1531963) (lf 139103322218701) (lf 3391797)) (node (lf 990895282853200012) (lf 117111747289221) (lf 16040927431) (lf 3309923)) (node (lf 10846892702916925472774) (lf 13893165199) (lf 13577312605488510992432) (lf 10201423896))) (node (node (node (lf 40134926016521) (lf 2031683) (lf 40134926016521) (lf 40134926016521)) (lf 132504104607913) (lf 119311441764505) (lf 3350935)) (node (lf 14295670933) (lf 1423205656064114732) (lf 12913153249393756520526) (lf 3227973)) (node (lf 999903581216882830) (lf 12101532530700077023300) (lf 16712081641) (lf 3539313)) (node (lf 11342766217) (lf 132506252353743) (lf 2056439) (lf 1335368)))) (node (node (node (node (lf 873787397950718084) (lf 116559507521576) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315365933) (lf 14295916691) (lf 8523833403)) (node (node (lf 11745239183) (lf 138552693194836) (lf 11745239183) (lf 11745239183)) (lf 11363464594523139899412) (lf 14832853203) (lf 3293467)) (node (lf 18143619768341) (lf 12953575611) (lf 1843297) (lf 3375445)) (node (lf 15101075617) (lf 7315497029) (lf 139104396091565) (lf 3441023))) (node (node (node (lf 13221666949) (lf 12080472116) (lf 13221666949) (lf 13221666949)) (lf 7449600047) (lf 990910679573217476) (lf 139105000063164)) (node (node (lf 82814444134824463330082835) (lf 16108052592) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 16711688373) (lf 68725718556749) (lf 3424553)) (node (lf 155037179535378) (lf 680003) (lf 1013431976446263456) (lf 3342685)) (node (lf 10773132750418740527108) (lf 6375989319) (lf 132507191861423) (lf 139647641436176))) (node (node (node (lf 13355901063) (lf 17047224446) (lf 13355901063) (lf 13355901063)) (lf 11215841098488869093392) (lf 122610110881943) (lf 1148555360443547838)) (node (lf 46732801122309) (lf 12819341499) (lf 14832804045) (lf 3522869)) (node (lf 14966595739) (lf 1630279) (lf 135255904026790) (lf 3342701)) (node (lf 783718705347707014) (lf 8781650092566125265038) (lf 132507192107217) (lf 138548666662936))) (node (node (node (lf 84122371432581) (lf 17046683715) (lf 84122371432581) (lf 84122371432581)) (lf 1466419) (lf 136904298930389) (lf 3514795)) (node (lf 1677910035) (lf 139100906021045) (lf 140202833862875) (lf 3227975)) (node (lf 158336117121040) (lf 12101532530700077023240) (lf 909419) (lf 3506547)) (node (lf 10994736881380318609442) (lf 123709085556881) (lf 2056371) (lf 14362632278))))) (node (node (node (node (node (lf 155655) (lf 16107044899) (lf 155655) (lf 155655)) (lf 1433763) (lf 1080978823360118928) (lf 16712130775)) (node (node (lf 1155085) (lf 876616) (lf 1155085) (lf 1155085)) (lf 12550840499) (lf 1008925627905638552) (lf 3358995)) (node (lf 5838659603) (lf 139101174472877) (lf 140202833862863) (lf 3457353)) (node (lf 10805780625) (lf 1794253) (lf 2056427) (lf 3219847))) (node (node (node (lf 2483200005) (lf 131952670539816) (lf 2483200005) (lf 2483200005)) (lf 15906218149) (lf 51132995624981) (lf 17114816699)) (node (node (lf 927837190414786694) (lf 131955757547606) (lf 927837190414786694) (lf 927837190414786694)) (lf 12148056213) (lf 14967070875) (lf 3277089)) (node (lf 1261025489527685128) (lf 17114325179) (lf 1585320401457250336) (lf 3539285)) (node (lf 303139) (lf 15906513101) (lf 9298240007368015970476) (lf 9663963152))) (node (node (node (lf 4764803079) (lf 1572931) (lf 4764803079) (lf 4764803079)) (lf 11745419407) (lf 1761367) (lf 69827243663423)) (node (node (lf 12013723795) (lf 17046683755) (lf 12013723795) (lf 12013723795)) (lf 16711688345) (lf 15101305051) (lf 3195179)) (node (lf 14698111123) (lf 1613893) (lf 15637979301) (lf 3440993)) (node (lf 12148121765) (lf 100949364644900102929432590) (lf 9372026984762365821102) (lf 12886147096))) (node (node (node (lf 40133852209159) (lf 14362001475) (lf 40133852209159) (lf 40133852209159)) (lf 132504104607919) (lf 8191327264458147414166) (lf 3187075)) (node (lf 14295408787) (lf 12550824091) (lf 53332690034775) (lf 3506487)) (node (lf 14966546575) (lf 14430101703) (lf 62129453998121) (lf 3342703)) (node (lf 26940786647049) (lf 53331750395977) (lf 1085498367919390896) (lf 12080930868)))) (node (node (node (node (lf 1335429) (lf 16912449571) (lf 1335429) (lf 1335429)) (lf 1417261) (lf 5839167571) (lf 16712016089)) (node (node (lf 11610988677) (lf 17046683720) (lf 11610988677) (lf 11610988677)) (lf 1482805) (lf 1794139) (lf 3277079)) (node (lf 10268893319) (lf 16980091061) (lf 14967070935) (lf 3195211)) (node (lf 15100813457) (lf 1794243) (lf 62129722466349) (lf 3441021))) (node (node (node (lf 10000343173) (lf 12886376500) (lf 10000343173) (lf 10000343173)) (lf 8707709976289488437388) (lf 1531274456545771540) (lf 68726792364093)) (node (node (lf 6493974569610265067656) (lf 15033262176) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4228177943) (lf 1810525) (lf 3227941)) (node (lf 10268876937) (lf 12953575601) (lf 123710025179297) (lf 3473751)) (node (lf 1351843) (lf 13758931085) (lf 13503521126143666798638) (lf 9664225296))) (node (node (node (lf 10134560903) (lf 14362869846) (lf 10134560903) (lf 10134560903)) (lf 16040452239) (lf 1540282755446358038) (lf 1720444884832075838)) (node (node (lf 1220629) (lf 139654083887216) (lf 1220629) (lf 1220629)) (lf 136352328220824) (lf 123709890928845) (lf 3326251)) (node (lf 846764701211852940) (lf 11953832472922519257092) (lf 15570862244) (lf 3539297)) (node (lf 1368103) (lf 14027448463) (lf 62129856716849) (lf 116558433779736))) (node (node (node (lf 40134925950981) (lf 1925187) (lf 40134925950981) (lf 40134925950981)) (lf 106114751766673) (lf 9076798001593970114710) (lf 3260675)) (node (lf 117108257235077) (lf 68723570860085) (lf 69825498701903) (lf 3277119)) (node (lf 999903581619568790) (lf 963883583311200390) (lf 16712081641) (lf 3457393)) (node (lf 10920940892388331913224) (lf 53331750363153) (lf 1007667) (lf 1335363)))) (node (node (node (node (lf 1597575) (lf 12886278184) (lf 1597575) (lf 1597575)) (lf 4094009381) (lf 5839151123) (lf 8389615707)) (node (node (lf 1216014783430647814) (lf 15772319828) (lf 1216014783430647814) (lf 1216014783430647814)) (lf 1387141674136125476) (lf 6376087579) (lf 3473689)) (node (lf 14429642887) (lf 8523341883) (lf 17114587351) (lf 3342667)) (node (lf 15100813465) (lf 6241787981) (lf 16175177933) (lf 3359103))) (node (node (node (lf 11074117765) (lf 116560312827956) (lf 11074117765) (lf 11074117765)) (lf 7449485359) (lf 119311307530389) (lf 1711436585126035516)) (node (node (lf 7674638256168252850312) (lf 138553498501216) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 170428463366166) (lf 53332555767885) (lf 3309863)) (node (lf 7969714099905612644488) (lf 1597507) (lf 8302034753247350751392) (lf 3178845)) (node (lf 29140078370853) (lf 1695823) (lf 16175194287) (lf 131951059927056))) (node (node (node (lf 11208351879) (lf 16107700336) (lf 11208351879) (lf 11208351879)) (lf 62125695688745) (lf 122610110882003) (lf 140203773386943)) (node (lf 29138736029701) (lf 4228358203) (lf 15101305037) (lf 3424565)) (node (lf 990895282450497676) (lf 13758931077) (lf 15637995687) (lf 3342691)) (node (lf 11745435815) (lf 16040845519) (lf 111225344864161882050265136) (lf 15771828248))) (node (node (node (lf 40134926082057) (lf 2031811) (lf 40134926082057) (lf 40134926082057)) (lf 132503030800529) (lf 136904298930391) (lf 3416479)) (node (lf 117110136283269) (lf 12953559227) (lf 12913288357932669026382) (lf 3342661)) (node (lf 1318945) (lf 12101424440460528091144) (lf 16175145129) (lf 3359091)) (node (lf 11342749833) (lf 123709085573265) (lf 2023635) (lf 14227767331)))) (node (node (node (node (lf 1089541) (lf 117659019165736) (lf 1089541) (lf 1089541)) (lf 11879686309) (lf 14698602707) (lf 17114833147)) (node (node (lf 13892722831) (lf 139652204838996) (lf 13892722831) (lf 13892722831)) (lf 1387141674136010772) (lf 16846135515) (lf 3326235)) (node (lf 13745439023113) (lf 140200686117051) (lf 53332690051105) (lf 3391829)) (node (lf 123705863905425) (lf 7315628109) (lf 16980484301) (lf 3473791))) (node (node (node (lf 13221798021) (lf 131953475846196) (lf 13221798021) (lf 13221798021)) (lf 11879702695) (lf 990910679573217428) (lf 139104999932092)) (node (node (lf 10134659219) (lf 2031723) (lf 10134659219) (lf 10134659219)) (lf 16711590057) (lf 12839366271999406669900) (lf 3457321)) (node (lf 155037179789339) (lf 811075) (lf 1013430876934635680) (lf 3211615)) (node (lf 11611218085) (lf 7449731143) (lf 17114718415) (lf 10200834072))) (node (node (node (lf 13356032135) (lf 589891) (lf 13356032135) (lf 13356032135)) (lf 106114751783081) (lf 119311441649815) (lf 1148555359906676926)) (node (lf 10182836929063844724740) (lf 12685107379) (lf 16980353237) (lf 3359031)) (node (lf 10403111055) (lf 47834058006599) (lf 130857454583974) (lf 3211631)) (node (lf 1384489) (lf 1712209) (lf 132507192107185) (lf 139648178307096))) (node (node (node (lf 92918464454789) (lf 17047249022) (lf 92918464454789) (lf 92918464454789)) (lf 434227) (lf 123709622493337) (lf 3547567)) (node (lf 47830433718291) (lf 16980091067) (lf 15101321435) (lf 3342663)) (node (lf 1319065) (lf 12101532530700077006856) (lf 876643) (lf 3539315)) (node (lf 1433773) (lf 132505178579089) (lf 1728691) (lf 15033172003))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d1a46bc4df0c81 0x1a5634a88d98f06 0x113a46dc6150ca1 0x8940a748dd881e) (w 0x17b421648df8446 0xc8c10648e18c62 0x17b4328431f863e 0x238e1d780948647)) (q (w 0x9fc472c0db0531 0x23a63cc872891cf 0x23b622988eb8e02 0x1a44477c7990dbd) (w 0x9fc09182b311e3 0x1e2a47ac0db11e7 0x23e63a288f78f1a 0x23f629288fb8c62))) (q (q (w 0x23fe1d783ab02ad 0x7f418c81d10561 0x19b435686c90376 0x24332866b0cce) (w 0x240e12780a69203 0x18ea482c1050245 0x242631089078b2a 0xaca485c8e90d21)) (q (w 0x1b9c486c6510bde 0x1cc433c867d0f3a 0x13fc1c8490f8e5a 0x17c422749118a12) (w 0xf4073801c9227 0x10fa48ac43d087e 0x9fc15949178bf6 0x246e30f863a9233)))) (q (q (q (w 0x11a248ec40f085d 0x1e5a48fc1110c16 0x17dc23649218f32 0x23dc3b5446788ce) (w 0x248e2e9863108db 0x249642c82c9102d 0x249e421891b1089 0x24a644c85951139)) (q (w 0x24ae18e83210419 0x1f3444584831109 0x24be30f863e925b 0x24c639487990e39) (w 0x24ce45a819110b1 0x1c3a49ac2c71249 0xe0434189378f0e 0x160028001012e))) (q (q (w 0x249449a82c31051 0x1a0e3cc8742812f 0x24e629389258f2e 0x17ca49dc9310861) (w 0x175a3bbc6810eee 0x1e0c36b493d8b12 0x250647786d2927f 0x1d144a1c78d0e3d)) (q (w 0x1a0e3418728928b 0x1d343a54947889a 0x19dc36a829a8e97 0x1f1c16287da9293) (w 0x1c824a5c0970f86 0x17b4326494d8f06 0x18f24a8c44d129f 0x5fc0b549538c3e))))) (q (q (q (q (w 0x255e0bf816c92ab 0x1da24acc27f0535 0x1654321495b8f32 0x257e3a1852692bb) (w 0xe0436687410e29 0x3a400e496183fa 0xf041e2895092c7 0x7f433a86ce8783)) (q (w 0x1b3e1928172878b 0x8324a8c30f0c7d 0x145c48f49658c46 0x259e26f843e923f) (w 0x25a626584dd0721 0x724b5c78d0da9 0x190a43bc80d10ee 0x1b6a4b6c4e10b36))) (q (q (w 0xa6c4b7c7250e9a 0x251429449718862 0x1d3439249738866 0x25de282846692eb) (w 0x12b24bcc61b0ca1 0x16542f1497b8c42 0x25fe266839092fb 0x1e5a366c6cd03f9)) (q (w 0x13644a8479792b6 0x126c1d5839092b7 0x64428586ce9303 0x260e191844e8d9f) (w 0xaf40ee82090519 0x1e3a4c2c1b1058a 0x25a448a493f927e 0x25a649f8634922b)))) (q (q (q (w 0x15324b1c0f712c5 0xd6422049878b12 0x11044c0843e9313 0x7407b89889303) (w 0x262620c8343022a 0xe8c4c5c3a70a95 0x1aea4c7c403131b 0x146a4c8c6d50f1a)) (q (w 0x5ac1e88993894e 0x18a4300499582e6 0x266633f8794932f 0x252a4cdc17702e5) (w 0x24dc3af499d83be 0x24524cfc5af0702 0x181430849158832 0x1e924d1c5571343))) (q (q (w 0x15324d2c177016e 0x1e0c39649a7836a 0x1c124d4c79d0e5b 0x26b63a389ab8f06) (w 0x18ca4d7c52706fa 0x26664c386e91332 0x1b8a4d8c61f0cb1 0xac4371c79d0f06)) (q (w 0x26924dac6511367 0xdf4293806300ea 0xdf24d2c7010e86 0x1d1c03a86790e0a) (w 0x5dc0c685270f4a 0x1b7c15a80fb02e6 0xfb42b389a50d02 0x17a43ef87d909da)))))) (q (q (q (q (q (w 0x91411f827f0cc2 0x77c15e81dd0f8a 0x6c4302894b0f8e 0x1e0433549a5839e) (w 0x16241a3854a936f 0x199c37983509373 0x169a4ddc3810e1a 0x26f62a5854f044e)) (q (w 0x1af2186c30d0419 0x27063b689bf8f06 0x1c4217ec2fd0619 0xc361c08009136e) (w 0x5d247dc8fb0a45 0x23e431a49b78282 0xa5a4e1c52911f3 0xf444d249c584fe))) (q (q (w 0x1f441b783d50792 0xd0c3e689a308e6 0x15642ab805f06ba 0x2696276844c9347) (w 0x271e38f878d0e05 0x12b24e4c2210a99 0x133425649cb828a 0x167c2a649cd828a)) (q (w 0x274613f82b0939f 0x274e17f83110419 0xcaa4bfc4e112fd 0x27560b9816d05ca) (w 0x18c2339c6750ce5 0x6c40ee4675930e 0x18aa4ebc05f130f 0x11844c286010956)))) (q (q (q (w 0x17c0b88173018a 0x2766474878888c3 0x1b9c398c74d0e61 0x199c379834e93b7) (w 0x27761c0870d069f 0x5624efc2a30595 0x504046801d01e2 0x2786287816b0722)) (q (w 0x8324f1c6210c01 0x188431183910b4a 0x25fc4e986430c7e 0x279e243861093cb) (w 0x27a62ab851d0c0a 0x153a4d1c9a3088e 0x185431a49eb868e 0x27be0c1846093db))) (q (q (w 0x1b542a781b50535 0x60c0b949f18cee 0x774123824513e7 0x6c43e382c513eb) (w 0x184422d845f00be 0x155c30289a30fa2 0x251e4a385249347 0xf444fbc34306dd)) (q (w 0x27ee22d861093f3 0x155c02f860513f2 0x19e43c7863093f3 0xcd24fec42f0e42) (w 0x2dc3d649ff85da 0x103c2264a0182f2 0x1a0436f89d09407 0xfb42944a058f12))))) (q (q (q (q (w 0x19d4502882e940f 0xafc16281f10972 0x184c18a824503ba 0x18144fc86590cc2) (w 0x155c02f81cf0362 0x36c48e46758ab2 0x281622d865893f3 0x18424fdc9fb0cc1)) (q (w 0xb144268a0988e6 0x6c44fd824503ba 0xc944274a0b80be 0x282c1b783d10cc2) (w 0x2ca505c05f0686 0x49c03987ad0116 0xadc36f86810d22 0x2802506c84b020a))) (q (q (w 0x7cc0fa8a0d02ee 0x914192820d03ba 0x19643308627062a 0xe341ea83c907a2) (w 0x73c0d8834306de 0x1564505844700be 0xdba1c6c6050aae 0x7cc0ee4a0187a2)) (q (w 0x280433041f3847e 0x268c33a838c9417 0x19d6313820c871b 0x774506c2c5109d) (w 0x269c0f54a0f8362 0xdf4384867d0d82 0x169c03b856707da 0x75c2f4881f114e)))) (q (q (q (w 0xf2450781ff047e 0x22941b788830706 0x17c0e7835d0686 0x283e2ab862d0ab2) (w 0x149c07d81771329 0x19e4394874708a6 0xdf438087050d02 0xd741f680770ace)) (q (w 0x276c15a4a118a3a 0x41413f84531427 0xd7450bc4ed142b 0xdf433f870a9433) (w 0xfb403b85670dd2 0x41413f888f056a 0x28661ae8a19105a 0x205442284ed1421))) (q (q (w 0x20fa50cca19106a 0xf242f488cf142e 0x91411f8a1906de 0xd0c15e81dd048e) (w 0x17c0e781b106ba 0xf242f488569437 0x205a50ec34306de 0x8fc50e884b1422)) (q (w 0x6c40ee8247048a 0x286c508c4ed00be 0x28762ab8559141e 0x1c2250fc8f70d25) (w 0x288e3608a218e9a 0x156450d8a1d10b9 0x20ba50dca0f0aae 0x287642e84ed142a))))))) (q (q (q (q (q (q (w 0x283c50d82bf058a 0x2132507c1cf06ba 0x19fc34d4a1b858a 0x91c12289ee8d37) (w 0x21344f7c1dd0412 0x282422d88971436 0x6c43028611141e 0x268c316855700be)) (q (w 0xfcc2934a0f871a 0x289e162882e944b 0x10cc514c94d0f1d 0x153c2c483470c62) (w 0x12e430a8a2b8a9a 0x10ba516c55701b6 0x1e3c39286350bda 0x1b5c36d86790cfa))) (q (q (w 0x289c516885c945f 0x28b60f882c5057e 0x19ae336866b0011 0x10ba336c1b51455) (w 0x1e3c2f886790e42 0x1c8651786350532 0x1c9431889b90865 0x1b6c33c867d0f1e)) (q (w 0x9fc336829b0dae 0x261430046d781b6 0x121c00684591463 0x153c30883ad06b6) (w 0x1b6c14d81b50a9a 0x184c21787250cfa 0x17c1a185ed0bde 0x271c1bb4725884a)))) (q (q (q (w 0x1c9436b4a338866 0x155c28e860510ba 0x268c06d838d0972 0x24c44d246d7941e) (w 0x27a2392c40f085e 0x27ba4f4ca0f084a 0x215c45e861108b6 0x28d6316805f0362)) (q (w 0x101451bc1990669 0x17a42f182cb074e 0x17c4c38245047e 0x28e61b385590aae) (w 0x28ee19a824503b9 0xbb4147851d1471 0x1b5c25c86150e42 0x268c1c68a2d01b6))) (q (q (w 0x10ba51cc9e9141e 0x1b5438f829b0be2 0x159c51d884a947b 0x7a40f5817704a6) (w 0x28ee0e781b10252 0x28fe122823f0669 0x212c3d8819903ba 0x1aec51d807100ee)) (q (w 0x28d451e86770d26 0x17c0d886051472 0x185439082ed0aae 0x28b406d86d70972) (w 0x27a450789a3071a 0x36c25c85570cda 0x1b5c30a8a0f1346 0x116c4f788168cdb))))) (q (q (q (q (w 0x19b4412881f0c22 0xd7406d86d70e4a 0x155c02f81b10c0a 0x283c51684b90c5a) (w 0x332336c9a3071a 0x180400e862b0956 0x82415182a70396 0x12ac0ba46d78416)) (q (w 0x344c286010c56 0x91436b82cb039a 0x7fc104820b048e 0x1c9631681b103ba) (w 0x2114412c2bd10b9 0x1624392854c93d3 0x23824f7c6150c62 0x15342a78589068e))) (q (q (w 0x27bc42281dd0dae 0x18b40d8871f0f16 0xf7c2f446d78972 0xd1c1d683770b4e) (w 0x82c11f854d0a9e 0xd0c0ee872503fe 0x18b402f81b106ba 0x27be0a1816e8e4b)) (q (w 0x19dc38180770e49 0x116422d845f0dae 0x14742128611090e 0x283c4d18a2d0cda) (w 0x17c2ab8559071a 0x205a36bc3430c0a 0x19b436b8815057a 0x268c1c68a0f145a)))) (q (q (q (w 0x1b5e0388126871b 0x1c9641a82bd1095 0x265a1c6c66d071a 0xe74318466d883e) (w 0x1af646c86bc932f 0x7b4361c67f0d85 0x1ba633f86e891b3 0x193a507c1d70419)) (q (w 0x159c1be4a2d862a 0x28e603b8a3587da 0x256251dc14302a9 0x19fc36e495981b6) (w 0x17bc51782988cff 0x28be1f683748dbb 0x18c2364c6c903f9 0x1c743c4842f0bda))) (q (q (w 0x1c463888380947b 0x290618582fb0419 0x17b431a4a4390aa 0x19dc38f878b085a) (w 0x1dbe3b8876e948b 0x29262ed8a478e92 0x281630f8a050c21 0x28fa525c88f111a)) (q (w 0x5dc42e89e50612 0xaa2526c8c90362 0x272a527c9510bfa 0x15324e5c6250a22) (w 0xe441068a518b46 0x774312862703e2 0x27ec22d82450cb2 0x17c0d883430c22)))))) (q (q (q (q (q (w 0x181446288d514a7 0x29561b385590aae 0x23240d881d713c9 0x34518885c94af) (w 0x167c1c8835b0c42 0x17c1a1854d0a9e 0x1e343494a319192 0x25640948a598daa)) (q (w 0x217415e884501b6 0x20b403b8a31036a 0x281422c8a4d14ae 0xd0c52a8a4b0c22) (w 0x10942ac85570c0a 0x88c0e64a0586ce 0xd6c1d58643054a 0x277a518c54b007e))) (q (q (w 0x6c451849df83e2 0x2612518c1f1084a 0xa8c4ef81cd001a 0x167c1c886210c02) (w 0xd0c5188583044e 0x11640f8805f0362 0xd9c2ab86050c22 0x1c2c36181ea930b)) (q (w 0x215c03b8567146a 0xa6a4efc84b102e 0x12bc31f4a3181b6 0xdda525c5fd0a52) (w 0x212c4f5c3ed13d6 0x29563b88706949b 0x4a45268a578d2e 0x19ec38389ea949b)))) (q (q (q (w 0x32414649eb8d2e 0x296e045822e8193 0x75c162885513c9 0x29761b381b10686) (w 0xaa252fc08902b1 0x292e52680cf1496 0xad4078827d0551 0x5cc06280fb003a)) (q (w 0xc3c525817702e2 0x2402525c35d0686 0xac407e8101062e 0x36c13f81b9024a) (w 0x7b412c8a4b105e 0x1b7c3a386970d82 0x1a0433c867b0cfa 0x1c0438287070e12))) (q (q (w 0x277c2b38077146a 0x1fa44238853102e 0x9141f685c906ba 0x17c0d881dd048e) (w 0xc3c4f0467b839e 0x149c3d681770596 0x25fc272846304b6 0x91c122867b03da)) (q (w 0x73c0d8834303ba 0x159c42a83ed00be 0x1b0438286790e8e 0x1dc51a87090cfa) (w 0xd9c2ab835d102e 0x26144d1838d140a 0x6640b9467994ba 0x1b040f6825b0f56))))) (q (q (q (q (w 0x1dc51a87090cfa 0x19ee0e788150ace 0x1ea2383c9eb0251 0x1c1c4bfc07700e6) (w 0x266c06d8173031a 0x77412382450cf6 0x184422d845f057a 0x6c4302835d0cf2)) (q (w 0x26144d1855700be 0x1a54294467994ba 0x117c4fa467b8252 0x17c0d8861108b6) (w 0x26162d0854c8e0f 0x155c52e87071095 0x240233cc6790c0a 0x27cc42b47078372))) (q (q (w 0x156422d845f12fa 0x77411f8245048e 0x297433c805f0362 0x23c409346798aae) (w 0x19e430848f1856e 0x1a4a33cc5570c0a 0x12dc216497d9286 0x199c33280089337)) (q (w 0x10140c684608ccf 0x8fc2f185e90b2e 0x7741048247048a 0x1814308845b058a) (w 0x155c02f81b10a3a 0x281432283670ab2 0x1016466885b118a 0x1c1a230c14102dd)))) (q (q (q (w 0xc5c07e8101042e 0xac415a88e712b2 0x1a0433b86df0daa 0x28d413f87010e06) (w 0xaf4415884300ee 0x22340e7835d058a 0x101443c880f1186 0xe3433c885b140a)) (q (w 0x1c7c21744059346 0xaf442d46798cee 0x203e47486d28e3f 0x199235fc7710d7d) (w 0x11421a7c009069e 0x103c08289051216 0x231650984508ccb 0x103c482c10504fe))) (q (q (w 0x19d62c3867493c3 0x27ae217897d0245 0x28c24fac2bd1089 0x49a502c1a70356) (w 0x5141c84a318202 0x293630f865a9497 0x26920f9c1b103e5 0x10144f34a5d881e)) (q (w 0x155c28e8605084a 0x11cc508884e880b 0x2934508c84d10ba 0x268c2ac824503ae) (w 0x155c3028611080a 0x298e52c829a94c3 0x17c0d88a6103b9 0x17a41e4836e94cb)))))))) (q (q (q (q (q (q (q (w 0x13b44674a678686 0xdbc1e88a151362 0x299c1ae8343107e 0x26c450e4a69888e) (w 0xd741a1836f07a2 0x73c53282bf088e 0x18144d1855900be 0x121c1b389e4943b)) (q (w 0x6c428e8343112e 0x1814202861114c2 0x11cc42749e58aae 0x18143088a1d13ca) (w 0x299c45349e58aae 0x9643834a1d94d2 0x7ac07e8101062e 0x1b0415a82b103da))) (q (q (w 0x1c24340867d0dbe 0x1dc2b38a350e02 0x220c456867d84fe 0x1fec451881f1072) (w 0x11cc50e8a1910ce 0x1a06526861106ba 0x19f444c89290bc5 0x207441b889f1102)) (q (w 0x1a043fb8863112a 0x7741238245149a 0x279416282bd03e6 0x73c0d8860506ba) (w 0x268c2ac855700be 0x10fa33ec62d080a 0x18aa340c0cf095e 0x19f42ac86050cc2)))) (q (q (q (w 0xd0c1b783d10716 0xd642a7470780be 0x1074451c01d0e13 0xa8415287070c02) (w 0x8240d885570c0a 0x17c1058343048a 0x1c1e14488a28543 0x2452451c5f108a1)) (q (w 0xd0c150836708e6 0xa86105805f0362 0x10644c0898908d1 0x258c302836708e6) (w 0x82c1a181b100be 0x18143308a108417 0xf4420285590aae 0x268c02f834306de))) (q (q (w 0x1c1e1518706922b 0x11042a485e513bd 0x6d40e5801d083a 0xd7448a87070552) (w 0x268c2ac8557039e 0x91415f81b112c6 0xdbc1e482a1047e 0xaf402f83430416)) (q (w 0x17c0d882bf03ba 0x82c15e884c8417 0x60c0ac420b880a 0x1c1e06b81288543) (w 0x19f4202838d1139 0x24562728468880b 0x27da494ca171155 0x5040a9496380be))))) (q (q (q (q (w 0x262604580b49303 0x1e2c14c85ef0c69 0x149a33bc6770daa 0x49a36ac4530d06) (w 0x1a0c4d2478b94ae 0x27961ac844493bf 0x2354330832510b5 0xe3442181cf1252)) (q (w 0xd7430283d106ce 0x82c33e89a30ab2 0xd0c504836e8417 0x17c2ab84050416) (w 0x234201420b8c0a 0x20ba1c6c0af016e 0x19f61608405858e 0x1b7c494c7990d71))) (q (q (w 0x181423d86108dbf 0x5ca4d1c20b0aae 0x1844508c133025a 0x6c40ef81dd048a) (w 0xd0c1b783d507a2 0x155c302893500be 0x2172105c9a30416 0x5140a9436f858e)) (q (w 0x268e163885a926b 0x77250bc17f02e5 0xb9c3004a198592 0x118c50042e985d2) (w 0xbc431944638686 0x24dc39f4a018b1a 0x13e627c89378702 0x2862170c2e10625)))) (q (q (q (w 0x91c0534313848a 0x1e643948a029433 0x19343cb85d4943b 0x282a52bc5ad04ae) (w 0x282e1a189fb93f6 0x298645c84830c21 0x6c453083131415 0x9144fd431380be)) (q (w 0x17c1a181b103ba 0x21344f0882e83bb 0x214423e87c7109e 0x27ee0e7861106ba) (w 0x27ea505c9410531 0x82c0ee82bf058a 0x7762ac86050aae 0x145c32c858714a5))) (q (q (w 0x155c30281dd06ce 0x278444f41dd8ab2 0x268423b847d115a 0x1f7c45c89e906ba) (w 0x82c18981dd039e 0x77630285570ab2 0x5cc0b783d51495 0xb2a189c3431222)) (q (w 0xeb42a64557851e 0x178a488c54f0ab3 0x121a4f0c5e9074e 0x1dc0f649fb86ce) (w 0xfc41be4a4b8ace 0x2986052817094a7 0x299632687970bb1 0x299e302856b0ac1)))))) (q (q (q (q (q (w 0xdfa534c08b02b1 0x24a43944a6b938e 0x2374498842e8e53 0x1dc03887b09253) (w 0xbdc182820c9263 0x29be285865c94db 0x562538c3d30b8d 0x1e0c3b64a73844a)) (q (w 0x29de3b485d894eb 0x14f2532c61514c9 0x140429e4a798a0a 0xd742b14a7b87ea) (w 0x1c1253fc5a914fb 0xdfc2ed870594ea 0x158253ac07507e2 0x18fa540c1cf06ba))) (q (q (w 0x50c1754a8389b2 0x2a1e0a18152950b 0x1582544c5950c79 0x13940b94a8b80a6) (w 0x2a3e23685da951b 0xd1c1bf4a918c62 0x2a561f8837e9527 0x2254bc3a70a7d)) (q (w 0x185454846738ce6 0x2a6630685609523 0x1d41bf4a9b8ad2 0x233c12d87bc953b) (w 0x2a8604c80b6953f 0x1f62551c03702b1 0xf723d2c7a504b6 0x19d432d4aa5813e)))) (q (q (q (w 0x1ecc12d8898954f 0x2aae1b884309553 0x2ab618382f90419 0xdf2494c40f1251) (w 0x18543274aaf91d6 0x19742dd86749563 0xc9c32e4ab38cc2 0x198255ac675041a)) (q (w 0x240a32fc65f0bea 0xe4471466187b6 0x240e02b8a1891c7 0x18aa146c1b30519) (w 0xd1421145878b0e 0xd6e1a0835a8847 0x169a2e3c5850b8d 0x6bc0e645a78b06))) (q (q (w 0x18ae3038a08839b 0x29c2064c2e70191 0x15ec2c942e78b0a 0x16462bd85908b0b) (w 0xd420eac1a903a9 0xcec1b243518672 0xd8e19d836286cb 0x16ba2c9c57d0b61)) (q (w 0x15fc2a045af8afa 0x6ee0d381ba8a83 0x290a0dec1a70379 0x61418945b18fd6) (w 0xf0627983c08627 0x2402504c25b14e9 0x19c40044901834e 0x19a633480088ce3))))) (q (q (q (q (w 0x2f2004c66f0011 0x1a2405e466f8d0e 0x1a1e36281fc817b 0x7f2344c6c703f9) (w 0x1bac16d41fd8d96 0x1b16386838085b7 0xe02363c70f0701 0x1c541c046cb8e26)) (q (w 0xe0638b83808dd7 0xf1a1d0c7190741 0x1cd424c43c78e36 0x1c363a985408933) (w 0x1502387c7570a81 0x1d542a047138ea2 0x1c563bc85f28a83 0x17ca38bc77b0be5))) (q (q (w 0x1df42f947198efe 0x19be3cc866e8be7 0xb6a1e3c799078d 0x1e3438a42db8f1a) (w 0xe863b883a08e2b 0x1a1238bc7830e2d 0x1d3434c46858e9a 0x2f63a680bc8d33)) (q (w 0x1a1a37cc7850df1 0x1e1436246878f0a 0x19a63c386688d8b 0x1b1a344c7870d11) (w 0x1e1c38946c78f0e 0x1a363c0868c8e27 0x1ad2357c7810d5d 0x1e0437a46b58f02)))) (q (q (q (w 0x1bf63c086fc8deb 0x22386c7810e19 0x1d8c0fe40098ec6 0x1b2e3b186ca83fb) (w 0x1aa234ec7410d39 0x1d0433846a98e82 0x1bae3a086ea8ce3 0x1aaa34fc6f10d3d)) (q (w 0xe2400e46ab8de2 0xd161a2801c8713 0x721a0c3410039 0xcdc00e46f18fda) (w 0xd0e1a1801c866f 0x721c2c3850039 0x218400e438f871e 0x1cd6432801c8e37))) (q (q (w 0x723a0c8490039 0x21fc00e474d90f6 0x1d4e439801c8ea3 0x723aac8690039) (w 0x21b400e47578f96 0x76419801c8ec7 0xe4200dc01b0721 0x441c847718fe2)) (q (w 0x5e00b83908023 0x3221c8c8050ee1 0x69437840c98366 0xcde3f783368de3) (w 0x1502387c1ad0e1d 0x6b43894541835a 0x6b60d6870c8e27 0x1cd2386c7f50e35))))))) (q (q (q (q (q (q (w 0x1fac3a0471b8ff2 0x1d06408874c8e6b 0x1d4a3a6c8130ea1 0x1ff43aa47519012) (w 0x1d563e087568ea7 0x723abc8010ec5 0x159c504401d8fce 0x5c00d88768ec7)) (q (w 0xaca3b8c8c10022 0x1dee3d187798dd2 0x114c20b83610cd5 0x243c46e477d889e) (w 0x7bc4e085da8eff 0x1e0612d807107e6 0x184c2b185a90c9d 0x104c208830c8f07))) (q (q (w 0x1e161f6837e861b 0x1e1e094897d0865 0x190c31f822112c9 0x1b7636e87208f1b) (w 0x832390c61f0cb9 0x19aa3ccc26f04ca 0x13a44bc47cb81fa 0xf941f583808fdb)) (q (w 0x2ee05d813c8fe3 0x2a1209ec5fb08d5 0x1e643118805850e 0x107c4e64833866a) (w 0x332424c6210a1e 0x5041448421022a 0x1e643dc486181ca 0x1612432c80d1182)))) (q (q (q (w 0x1492434c6eb0eb6 0x12c427487ed124a 0x21ce14282b290db 0x13a4292487b81fa) (w 0x182c390487f8962 0x25e6311863e92cb 0x259628b832512c9 0xcda4e0c1810f59)) (q (w 0x18fa074c0e901ee 0x13243b840f78762 0x187c4a9863f0762 0x14542878770939b) (w 0x5c00d87349413 0x74c15a4a198022 0x4400b874c9487 0x16242e9474d9192))) (q (q (w 0x29d6192833494e3 0x26455bc08b015d 0xfae1f585289573 0x49a3e5c1010f95) (w 0x24843484abb80ee 0x1ba4490890c957b 0x14a2486c74f0e86 0x1bb41794abf8972)) (q (w 0xc6c0fe86ee85e7 0x16043184ac185ae 0x2b1630c86349587 0x21da563c4dd0ee1) (w 0x193a564c115022e 0x10b2565c235046e 0x29d2566c33d0672 0x8cc15b4acf8306))))) (q (q (q (q (w 0x15ec5614235846a 0x2b460c68a749587 0x4a2569c51710b9 0x197256ac06b01b2) (w 0x16cc2f44ad78a2e 0x2b6e03b81ea95b3 0x19ac39d80d30981 0x193256ec7110d96)) (q (w 0x194256fc5810afa 0x16cc32f4ae18c3a 0x2b9620c844295c7 0xdf2573c07706f9) (w 0x1945184ae987c2 0x2bae0f182b49463 0x110a576c6bf03d9 0x2862577c41901ea))) (q (q (w 0x1d842d74a1990aa 0x2bc627786508ec3 0x2d2579c61d0c9d 0xf7257ac09f07f2) (w 0x27c1fc85b506ce 0x9c419a4af78a2a 0x2be619281831566 0x8ba57dc7670b5d)) (q (w 0x1d4a57ec08b0b3a 0x229400d8011002e 0x22964d6837e8ea7 0x10b24d6c41908dd) (w 0x13343b84aff8822 0xc7c5534b0189c2 0x28da553c27104ce 0xc643664a3784f2)))) (q (q (q (w 0x2c162d4864c9607 0x18f2583c3a50169 0xd1c1bd4b098c46 0x15bc2d9855c9617) (w 0x16cc105855a961b 0x1baa586c56f161a 0x1c42587c4ef09d2 0x1d32588c4ef09d2)) (q (w 0x8323a6c8c90036 0x149a464c27104ce 0x2c560948b138d2a 0x1d42452c8a50a45) (w 0x2c5e45e801b002e 0x261a58cc145029d 0x2c6e2b0855b0492 0x7b258ec9450865))) (q (q (w 0x3dc4a94b1f8d7a 0x2c86210834481ef 0x2c8e29289250c99 0x562592c6150c99) (w 0x27405a4b27811a 0x2ba134c2691653 0x287c3184b2b8132 0x2cb63018610943f)) (q (w 0x171a597c92511b5 0x2b344314b31879a 0x2cd61ae84649667 0x2e404c80890e69) (w 0xdd442f4b37816e 0x1dc259cc33b0672 0x7742ae4b3b8746 0x180c32281dd8ab6)))))) (q (q (q (q (q (w 0x118e02e8462967b 0x149a59fc3ed0a45 0x29a5a0c17907de 0x2d0e0b7816d0496) (w 0x18ca5a2c4230c01 0x16cc5534a8f951e 0x1445454b478c12 0x2d262f6844e9517)) (q (w 0x1a0e2928683089d 0x1c425a5c09d02d5 0x291c2944b4d86be 0x29c0b94a478bb2) (w 0x16640e3854c814f 0x15262a48442969f 0x2d462ad820b0ab9 0x16245a9c56b0a95))) (q (q (w 0x291431b8b55868e 0xd745334b5791ee 0x16241ef85e696b3 0xc2426f892e96b7) (w 0x18142b58b5096bb 0x3fc081867296bf 0x2d8638883810efa 0x16ac1af83c1078d)) (q (w 0x174a1e0c92111d2 0x180c39043c78f2e 0x2d8e0398a948f2f 0x190a5b2c70106f9) (w 0x10543414b6789a2 0x10ba5b4c4b309ce 0xac25b5c491092a 0x11425b6c1a90356)))) (q (q (q (w 0x9fc14c4b6f820a 0x10f401e843e96e3 0x2b3625c8acc96e7 0x20625bac3090c7d) (w 0x2dde15f812700ee 0x3a623e80e9087d 0x1dc29d83df06ed 0xafc5bb881902ee)) (q (w 0x21c25bcc3390676 0x15941ba83ed0ade 0x2dee52a83390676 0x2dba5bec5a916bd) (w 0xa625bfc33d0676 0x93c0b9496f92de 0x2dbc4334b818cbe 0x30407983369707))) (q (q (w 0x2e160e582a88183 0x19625c3c0a502e5 0x247a32cc6090b66 0x197a5c4c41908ea) (w 0x4419b4b8b8a0e 0x2e3e1fa8b8d8036 0x11aa5c8c3b10aa5 0x89c0e64b938c1a)) (q (w 0x2e5e1848642972b 0x2e1a5c7c3fb171d 0x142c32f4b878a12 0x16e428c865e9733) (w 0x187c183863c8b73 0x1abc0dd4b9b8b42 0x1de63bc8732973b 0x2e125cfc59f0c81))))) (q (q (q (q (w 0x184c3bb4b8581e2 0x4da5d0c33f067a 0xb60758159005a 0x10c25d1c2c91031) (w 0xcf406d8ba10e3a 0x110a5d0c27f0672 0x2e9606081590072 0x60c5d28ba110c5)) (q (w 0xc2419b863f0bf6 0x217a5d2c2c70f92 0x29542ca88711472 0x10c45d087230c7a) (w 0x137c435886301b6 0x1f2440c8ba509b2 0xaf441882c7058a 0xce419e833b0612))) (q (q (w 0x11aa5d0c875108e 0xa625d2c46907a2 0x2ea63bb8ba78da6 0x20c25d5c6bb03dd) (w 0x1ccc33f88e7061e 0x2e825d6c2ed16fe 0xb1c4234ba18282 0x196a5d8c875175f)) (q (w 0x21f418a865d07ae 0x1c5437486150566 0x2dbc13f87330e56 0xaf400881051062) (w 0x17ec20c84dd10ce 0xcec22084450bee 0x2ece19f833d10de 0x2eca5dac2c51031)))) (q (q (q (w 0x30443c884706b2 0x2e845d887c9066e 0x299a060c14510ea 0x197432d83d713ee) (w 0x184c30a887d0c06 0xacc38a81cf062a 0x41419f827f120a 0x2dbc39986e90e56)) (q (w 0x219c3e4833b067a 0x2ecc15e88309767 0x2ec40608473108e 0x50443a8ba110f2) (w 0x14541b3846e8183 0x11925dbc6071767 0xaf4423416382c6 0x9fc5ddc8311773))) (q (q (w 0xcfc19e86150eee 0x2efe2df865e977b 0x11740b08bbd10fa 0x21d45db8acd0e3a) (w 0x218c5d0887910d6 0x58432f445d8182 0x2f045de887c9783 0x11740b1846307a6)) (q (w 0x21ac5db8acd0e3a 0x2e8443c80c110c6 0x211a0b1c8750c0e 0x181c289865d064a) (w 0xbb45c2445d8bf6 0x1e4c13f86351062 0x2b3438e89750eee 0xd1422e887d0c2a))))))))) (q (q (q (q (q (q (q (q (w 0x1fbc0b185ff0842 0x12e443a833f067a 0x21e4060886310d6 0x217a0b1c8671742) (w 0x181c308445d87da 0x2e165da884688c7 0x1f2442f8bb59472 0x295419d846308f6)) (q (w 0x159459c4bb78e46 0x1c8c52a845d176e 0x152a22ec879159a 0xd5c5dbc5970aea) (w 0x218c435845d10e2 0x21bc0a083370022 0x21d40a2816310ce 0x2e8a0b1cba10182))) (q (q (w 0x180c58688710ace 0x217c19d8a5d10fa 0x23a45bf87c910ea 0x21e44358acd0e3a) (w 0x58c06088631742 0xfb45868870866f 0x180c42f83371672 0x23a452a8a5d10fa)) (q (w 0x58c566871d0e46 0xcec43580c110c6 0x3065d0887910ea 0x21f20b1c86f171d) (w 0x9fc38a4337965a 0x2976162884688bb 0x2dda5c7c7310be5 0x9fc1bd88310242)))) (q (q (q (w 0x250c38a8a550862 0x1ccc395872f0d36 0x218c42f844d020a 0xcec23b847d10ce) (w 0x185419f8339067a 0x2ef62b786109747 0x2de44184bc18c0a 0x2954599827f095e)) (q (w 0x1cbc34d89430e2a 0x4145b787330e56 0x11dc23e886710be 0x185419f833d0676) (w 0x15ac4d04b7990f2 0x2f162b586109787 0x2ec43e48b791785 0x2de643a8ba10182))) (q (q (w 0x2f0a22ac10508a9 0x2e8e27288791746 0x2de25c1c4771705 0x1f2406088751746) (w 0x217a5bccba11762 0x2e0a5d1c8190ace 0x11525c1c33d0676 0x219a22ac33d0676)) (q (w 0x67429d4bc78a0a 0xcf413f85f29793 0x2eec5e5c615067e 0x2e0c4d04bcd8e62) (w 0x21d45bc8565179a 0x1f240608ba110f2 0xcde43a83371762 0x218c5bf80db1275))))) (q (q (q (q (w 0xcf423b847d10ce 0x19fc14d493b8672 0x24ec2b5833696f3 0x3045d887c91062) (w 0x30643a8bb910ea 0xcde232805d08d1 0xda608b836908cd 0x171a5c1cbaf0f91)) (q (w 0x15842ad81db07ae 0x2e8e0ec8ba29743 0x159c40c81d90ac1 0xd6a5d8c36d0c0e) (w 0x76c2a589d312da 0x2ec44388a9b0b2a 0xdb4005886f0fde 0x299a3f7c85f0c56))) (q (q (w 0x2e8e4388ba306da 0x20c429082ad16ed 0x2f2c326864f06ee 0x1a6c490877714aa) (w 0x1c9c38e872312ea 0x1f2430a8acd00ee 0x11dc23d887d10d6 0x18442d485b310c6)) (q (w 0x206442f855b0c56 0xce419e833b03b2 0x21e41b68607067e 0x11ba3f7cba30fde) (w 0x11dc3084b77822e 0x1fbc5334ba38c0e 0x16542a647ef86da 0x7ac56681b510f2)))) (q (q (q (w 0x1c2c38186c31286 0x218c3e4807706f6 0xcec231847308f6 0x181c2b081cf0672) (w 0x273c1ad854e9763 0x7ac56681b510f2 0x1c0c03b86c31286 0x2ce443187c90e16)) (q (w 0x184442f847308f6 0x21ac5d8887107da 0x76440c885f1746 0xdb43f78561039e) (w 0x181c060800b0ad6 0x1fbe2d181cc8183 0x2dba566cbcb1061 0x14e25d8c37b11d6))) (q (q (w 0x2ebc2434bcd830a 0x24ec5dd4bcf8a3a 0x21ac49dc4830f92 0x25744384bcf979e) (w 0x206451c84df0612 0x2f2c43c8847058a 0x1cc452a8bb91062 0x21ac3e489a50e5e)) (q (w 0x217c5e7847d0902 0x2f3e433833d0676 0xce419e80db0861 0x16cc5da887097a3) (w 0xcf45b7872f14aa 0x21ac5bd8b3d0676 0x2f44431847d10be 0x2dbc395872f1286)))))) (q (q (q (q (q (w 0x2ee44188baf0f92 0xcf419d8bcf10fa 0x3060608bc310ce 0x49a5dac2a50a99) (w 0x5e45124bb980e6 0x2a5e54b8642944b 0x54a060c0c110e9 0x14ea5e9c19d0602)) (q (w 0x2f4c4184bd58a16 0x10c45e884af019e 0x218c19c833d1666 0x2f66369829697af) (w 0x14fa0b1c01702c5 0x107421f418b8316 0x2e3600b8b8c97b7 0x58a584c5951611))) (q (q (w 0x2e320b1c3f510de 0x8b42d3486f90de 0x2f76269843e971b 0xcf44b7c96f0861) (w 0x18942564bdf8672 0xf3432f4be189fa 0x13fc4374be38796 0x18ea5f3c50917cb)) (q (w 0xe8c1d3843d0bf6 0x21bc20d897a97d3 0x135c0c54beb97d2 0x2fb62bc86108317) (w 0x2cce25784cf1665 0x250c59981850a7d 0x62c3e484550e56 0x14da0c5c4e5178e)))) (q (q (q (w 0x62c22ac4d7030a 0x2cce0c882ca8317 0x62c5f381850a79 0x2f1e26384ac8317) (w 0x3042128bd7108d 0xf7c1bb87031286 0x1dc19d83390316 0x3a4566887c97af)) (q (w 0x2f5c431841b17c2 0xce419d83771442 0x1dc26388750182 0xcda074c18b07be) (w 0x23ac1bb4acd883e 0x3a4566886716de 0xce419e833b00ee 0x14e2074c18b07be))) (q (q (w 0x3a43e484c7032e 0x73c2b140e990be 0xde438586c303da 0x1ebc2b3825b00ea) (w 0xf341e4887110be 0x3a4437816307ee 0x62c1ef83390676 0x2b360e78a6681d3)) (q (w 0xde438586c303da 0x159c1bcc25b00ea 0xf24438885f0f5e 0xcec437816307ee) (w 0x2f1a5ebc3df0672 0x3a406085f50bee 0x3a60c5887517ae 0x21c442f83790f5d))))) (q (q (q (q (w 0x21bc0b183f70792 0xce419d84c502c7 0xde6308856507be 0xf7c19c833b02c5) (w 0x1f240cf840682c7 0x218c2f08867175a 0x2fac31f863b083e 0x58c1c58621095a)) (q (w 0x18442b283790a72 0x3a443c818b0182 0x30643a860510ea 0x2f92074c6050c01) (w 0x3060c580c10796 0x30440c8bed10e9 0x21d2060c8750c0a 0x3041d383a316a6))) (q (q (w 0x2f445dd40c18316 0x24ec06041639286 0x2dfc5c140c190ea 0x159c59c870111d2) (w 0x297440c885f07da 0x1c0a0c5c0c110d6 0x1f2419d8a3902c6 0x304435885f08f6)) (q (w 0x18ac3088863170a 0x15ac0c588670c0e 0x62e49c865282c7 0xffc0cfc08d0171) (w 0x16cc5e7887c86f3 0x2dec3028b5f0c22 0x21c42238b7f0e5e 0x217c5d787c902c6)))) (q (q (q (w 0x4922f0c0c110d6 0x2a2443c47af92fa 0xbb43bb8bcb0c26 0x2f445ef871d12ea) (w 0xcfc19e827f01b6 0x21be187895c9033 0x58c43888191775 0x1784433862b10c6)) (q (w 0x2d7a3e4cbaf0f92 0x2c3443e48198b66 0x21ac0b188710f92 0x178443386070182) (w 0x3060b188710ade 0x21d20b1c18302a5 0x143c23440c18182 0x107c23445e1883e))) (q (q (w 0x153c5ca854a8f93 0x219e2c485da90c7 0x732435c4d10879 0x4144a54871844a) (w 0x24e648982b490fb 0x5c008801b0e35 0xc9c402471b912e 0x11a41b68b20912f)) (q (w 0x54249dc60d08ce 0x171a52ec4d7011a 0x98c2f14b0d8486 0x98e32189d30b6e) (w 0x27da590c6090ab5 0x2ce62ae855f0c1a 0x2dee1cf84910701 0x2dfe18b831912c1))))))) (q (q (q (q (q (q (w 0x20ba5c1c47d0c21 0x23f25c2c0db12a2 0x73247ec4b90c2a 0x152c1118b95807e) (w 0x16544ae854d175b 0x12e430a8b22975f 0x35406e86729777 0x291625c8a449797)) (q (w 0x4400b801b0ea9 0x244c15947558fae 0x1f5e47488ef020a 0x8ac16ec2dd0419) (w 0x22625e7c63f0c76 0x2c5a5e8c0db09be 0x2dea45ec8bd0022 0xa6431980270ce6))) (q (q (w 0x22f2013c2970c6a 0x18d245ec4dd0996 0x168c2a84b1785e2 0x42452181ba96f7) (w 0x1b3436486710d5e 0xa5c10d863697af 0x2f7e47b896b05e2 0xdfa5f0c4ed1305)) (q (w 0xb1c3f44a239446 0x69c0d48ada97cb 0x113a5f3c7f315b7 0x1c4094494f929e) (w 0x5c00d86f097d7 0x41415a46f18022 0x284e509844e97db 0x29325f7c1c71309)))) (q (q (q (w 0xc545b64bf18c12 0x2fce2b387f296db 0x1fa25fac6e30c9d 0xeb41ad4bf7857a) (w 0x198c2fd846e97f3 0x6ac0d48bec97f7 0x1854276864c97db 0x2ffe25c891c97fb)) (q (w 0x202a600c6090cb9 0x165c1ad4bf797ee 0x157c1e48b389807 0x301e1e989f6980b) (w 0xb1c4054c098aba 0x132c3784c0b8fd2 0x1f82378c80309ba 0x202c3f98adb058a))) (q (q (w 0x41415a86e50d7e 0x202a606c1ab0352 0x1bc45344c0f858a 0x2d7c3d385b51256) (w 0xcd45c187ff02f2 0x201c12981770c0a 0x159c0f481271016 0x6a460787e100ee)) (q (w 0x15940d38803034a 0x1afc34c8c0d0fe6 0x33c17686e50dce 0x41414d8297056a) (w 0x6a460587bf0fd2 0x2fdc3f281a70356 0x2b6a378c96b0fee 0x2fb23d3c7f30d7e))))) (q (q (q (q (w 0x1efa378c6f10dc2 0x2cf2378c6f11816 0x25045f64c0d8b66 0x2fdc3f281a712b2) (w 0x1bc660587bf0de2 0x1efa1f5c4b707d5 0x1f94502894197ca 0x10e45a94a0597ee)) (q (w 0x2fb62fd844297cb 0x3032605c3cb0a7d 0x15d43154c0d8ade 0x304616287e8981f) (w 0x16dc5368b6d0669 0x7a40bb825316be 0x1ffc3f980770252 0x200c0d281a908ee))) (q (q (w 0x30443f086f10ff6 0x1afc36988ef01b6 0x256436d86990db2 0x1fa416387bf034e) (w 0x181c3088bf70fca 0x6962ba86f10ff6 0x1fec0d28c0f0fed 0x288c56d41a58de2)) (q (w 0x1ffc3f983ed00ee 0x110421f834709a6 0x10640d28807019e 0x159437887fb08e6) (w 0x69c0d5862b0536 0x2fdc3f286f10ff6 0x69c3d386d8834f 0x69e0d2880717e6)))) (q (q (q (w 0x25040d38c110fc1 0x6a625c86dc834f 0x1efc3f9856715b5 0x201c37887fb08f6) (w 0x1f8436c86bf034a 0x118c3fd41a59822 0x1efa0d2c1a50de2 0x1b6435f82c717ce)) (q (w 0x159460887e10fd2 0x28143fb41a5834a 0x18ea0d2c1a5034e 0xfc1ad41a789c2) (w 0x15342a584e10357 0x135454b44638c86 0x1e9e184896c8de3 0x1efe0a285870c01))) (q (q (w 0x202a3f0c2e90192 0xcfc2a041a5834a 0x6b619f81ac8a83 0x1c4a387c33f0e1d) (w 0xecc5c64713867e 0x1fa613c8ad08fcb 0x2fa23f9c60516a1 0x180c32e47f7874a)) (q (w 0x1ffe0cd8a5c8ff7 0x3da401c4c91211 0x15ec43440f78c3e 0x1e0e2fa8782900f) (w 0xf02405c181166d 0x15c413143c189e6 0x20ce0c1883284c7 0x20e041800b0109)))))) (q (q (q (q (q (w 0x21620583830811 0xf02204c575175d 0xc2441943c187c6 0xeac1d781548817) (w 0x12c425b83809067 0x21a626c886e896f 0x190c52785fb0a91 0x3d418784df0c7e)) (q (w 0x25060d686c88a93 0x193410e823d05ae 0x1e84561863111b6 0x1cac39888f70e2a) (w 0x103c142810711ba 0xb5c364496d834a 0x236c326821d047a 0x23dc3d08ac30c62))) (q (q (w 0x424228872b0e62 0x1a2c346866706c2 0x2c0a345c1a50182 0x18c446d821d05ae) (w 0x1cc447b87a11586 0x1b22346c1a50e56 0x1e2456f8631043a 0xc6438a87770f36)) (q (w 0x28160d282ad05ae 0x1e6c38a829101bd 0x19cc3878a050ca2 0x30408481050cd6) (w 0x126206fc1a50d16 0x16442d586eb0276 0xb5c18c86870eb2 0x18c446d864d043a)))) (q (q (q (w 0x23dc3d0869d1586 0x1cac398872d0d1a 0x3044b680df11ba 0x6941a4834d081e) (w 0x4ee387877681bf 0xd8408382ad0ce6 0x2484226844f11b6 0xa460d280c111d2)) (q (w 0x1c7431a80df085d 0x103c1a682910f12 0x8744a085f281bf 0x18d415682d70632) (w 0x113c46d8adf0c62 0x25d447489210f26 0x103c06f842d0e3a 0x29ac21640df834a))) (q (q (w 0xd3e0d2834e8523 0x126631084cd12a1 0xc3c231c59508c5 0x1a2e2ba886f09be) (w 0x24e2346c3ad0c85 0x6aa437c8ef11d2 0x25062a689398756 0x23724b6c4890a71)) (q (w 0x492485c1231216 0x187c6004a05820a 0x297607f844e9447 0x13de363873f09ed) (w 0x1cfe08382850569 0x198a108c2110379 0x302c29c4a978b82 0xfec26b853a9587))))) (q (q (q (q (w 0x8cc11d85d895a3 0x29be1928a6e8467 0x174c2ec8215100d 0x29861948a60900f) (w 0x54c125822905b9 0x8a60b7895702a2 0xacc15880490215 0x13c02984668217)) (q (w 0x186c278864c8497 0x255e0c7816c85bb 0x258256dc6ff06c5 0x2c0e0d284f109e6) (w 0x42472c28111c9 0x18ea59bc3fd07ee 0xe5c292463b8b42 0x6943334b518a4e))) (q (q (w 0x260d280088ccf 0xc32334c1a50cd1 0x694339430d834a 0x19ae0d2866a8ce7) (w 0x1b32338c1a50ce1 0x6941e246cd834a 0x1b260d286c8878b 0x1a22343c1a50d0d)) (q (w 0x6940fe4689834a 0x1df60d2877c83fb 0x2b724b0c1a512c1 0x6945604add834a) (w 0x1f2e0d287ca9583 0x2dfa5b0c1a516c1 0x6940134b6d834a 0x2dfe0d28bca804f)))) (q (q (q (w 0x17aa0d2c1a517ad 0x11d44544b8d87be 0x12043e84baf8fb6 0x21da5d7cbaf08e6) (w 0x7525e5c0e101d6 0x1cea35bc6710d6e 0x180c4d8473b8d96 0x2f9e1f685d897af)) (q (w 0x1d5a485c1051215 0x22c400d8011002e 0x2fa633983809163 0x2fce27084cd0ea9) (w 0x5625facbf513a1 0x1a320aec15702ba 0x8ac0ac468d8756 0x6c45074bf7845a))) (q (q (w 0x1b1439b84be941f 0x8ac11083349803 0xd845bf870e9817 0x7641b68560981f) (w 0x139c3884c118c1a 0xd245f44c1389d6 0x29f60e78a7c982b 0x305e13f81050565)) (q (w 0x152c60cc1ab0a99 0x30760e7855c9837 0x1572029c05313ed 0x17c2ad4c1f8ad2) (w 0x1bf41b14c218aba 0x6b438843638e22 0x2dde1b68b768dfb 0x37a611c9f70ac5)))))))) (q (q (q (q (q (q (q (w 0x492612c61509da 0x1a6c0924c2781b6 0x30ae2c689609853 0x196a616c6030cb5) (w 0x4144374c2f8c12 0x30ce08284529863 0x2b6a549c0771525 0x17c45b74adb8ce6)) (q (w 0x2e542a54c35856a 0x160c1028c378a9a 0x160e0d68714840b 0x113a61cc35d1469) (w 0x11dc4fb4c3b820e 0x55401a8152987b 0x30fe33986fe806b 0x18c2620c6af0d91))) (q (q (w 0x7ba621c617096a 0x12bc0ac4c4580ee 0xb141024c4782ee 0x148a102c855057a) (w 0x31261f6885589da 0x1dea625c1b503dd 0x196a3bdc90f1226 0x36c36e4c4d864a)) (q (w 0x8162b58204989f 0xcd4628c2ed0531 0x30ce2768c3298a7 0xa5a62ac0fd0245) (w 0xd7457342818502 0x2bfe25a8afe98af 0x4923acc6870eb1 0x1aa40be4c5981a6)))) (q (q (q (w 0xe04355817c98b7 0x317e03b837e98bb 0x318636481d30cd5 0x1fc2631c61d12c1) (w 0x319629285270966 0x3fe07f81030ce5 0x18ca633c48b087d 0x1b22634c61905de)) (q (w 0xe7c2e94c6b8b5a 0x31be34486b298db 0x31c61dd83bd06e9 0x752637cc6f03a9) (w 0x13645cb4c738d66 0x279607989e498eb 0xbd263bc03902b1 0x176263cc6870dda))) (q (q (w 0x4243354c7b847a 0x2e765ce86c898fb 0x2608580090d1d 0x19aa085c21d0bb5) (w 0x814460468f81ba 0x1940818124840b 0xf0c1dd85d89183 0x33607280cc8787)) (q (w 0x288a038c07103dd 0x174c45d4a23864a 0x7ac10881ec98ff 0x941b889dc8423) (w 0x27762288125077a 0x2772640c14302d5 0x10c41cd88dd16d6 0x2aca4eec40f085e))))) (q (q (q (q (w 0x25b2559caf9060a 0x293257cc19d09b2 0x293630485c10652 0x2fa61a6835f17d1) (w 0x2dd216cc2d90eed 0x1e40304b758c3e 0x15fc3bb4c838132 0x186c1c04c858b02)) (q (w 0x194c32883bf190f 0x303c30d87768ca7 0x354207834917d2 0x2b8618b8ae0981f) (w 0x240613f81b71201 0x182644c6730e1d 0x16cc5904c8b8132 0xd7c37e4c8d8ad2))) (q (q (w 0x96412b86c8991f 0x12f425a87109923 0x325626c88509927 0x2fa2140c2ef0501) (w 0x21c25f4c34906c2 0x41c05e4871806e 0xacc324813a817b 0x18242d98c1e8277)) (q (w 0x19263248776983f 0x21ca64bc5690a95 0xa143248873820e 0x32662d081cc8c93) (w 0x83218fc205063d 0x814495420d840a 0x274e10289d29257 0x26f2520c2051481)))) (q (q (q (w 0x81453649bd840a 0xc4e102831294db 0xbf2556c2051559 0x81455a42fd840a) (w 0x461028010956b 0x1e32205c2050815 0x8143cc478d840a 0x5e10280168f33)) (q (w 0x2a9a00dc2050035 0x8144644aa7840a 0x2d1e1028b469193 0x98a5e7c205179d) (w 0x81459b4263840a 0x8a61028228966f 0x3242102c205141d 0xa0c3bb4a0f8d5e))) (q (q (w 0x20bc51188449937 0xb6614182d8993b 0x16420dec21b0379 0x186464d4c9f843a) (w 0x6240c887d29937 0x76008801c9943 0xbca651c1ad0eed 0x2db427b42f38d0e)) (q (w 0x329600d874089ef 0x11424e0c1831381 0x5c00e4ca786ba 0x256c428401d8036) (w 0x32ae194820c9953 0x153a656c3c50e1d 0x5c6524caf8ada 0x36c41d4ca58022)))))) (q (q (q (q (q (w 0xd842284cb18fa6 0x32d63048ab49967 0x2a5a5c0c3291701 0x32d254bc6090652) (w 0x4246594cb59702 0x32de0e08cae9967 0x83265cc09d015d 0x5640a9808b0286)) (q (w 0x109457c4cbb93a6 0x32f61f9852295f3 0x190a65fc4cd1431 0x5041144cc18446) (w 0x98e2ca82629987 0x21cc0eac23903a9 0xee41c048738e7e 0x149c43f8b5101fe))) (q (q (w 0xcec276811d01b2 0x2d460868cc28773 0x19ca60ac34d1829 0x193a661c0d301b2) (w 0x645a84cc58b5a 0x86e10d829696a3 0x6ea663c5ad0ba9 0x232419a4cc9842e)) (q (w 0x302660485609997 0xb9c2ae4ccd8ae6 0x33460148784999f 0x1d2c46e83b90899) (w 0xbca1dcc40f0e62 0x2df43264cd3843a 0x335e0df898499ab 0x436086810f10ed)))) (q (q (q (w 0x1dc2087c5b70ab9 0x2b441fa8cd9898e 0x329a66dc53d0a72 0xff43b84ca791d2) (w 0x19d444b4cdd87ee 0x9cc3dc4897841a 0x3386284877099bf 0x1ee2671c5110ee1)) (q (w 0x1cc44ee4ce582f2 0x1b9c4a1869919cf 0x1c4c6394ce98dc2 0x2ae603d8ab88e27) (w 0x2d961e0835f16c9 0x3092639c5a10419 0x170459e4c258972 0x16a42ae4ceb8ae6))) (q (q (w 0x277e4ef8c4899db 0x1cca565cacb198d 0xf45fc4c299852 0x2ae201ec54f0a9a) (w 0x12e44f54ab984da 0x2fe62c58c2a93d7 0x6a615ca8b1999 0x1fea663c4c709ae)) (q (w 0xc2441747fb864a 0x10c401187ae99df 0x33c611d864e8f5f 0x102679c7930c61) (w 0xafc42c4cf5811e 0xd6c4de4cf78572 0x33ee52a837c99f3 0x2f3267ec067155d))))) (q (q (q (q (w 0x289c4204bcd89b2 0x336267bccf719ff 0x141c3b84cd989ae 0x14646714d0189fa) (w 0x834102810e99c7 0x19c0924d038c46 0x341e2d4855e9a0b 0x34260828ce9182d)) (q (w 0x7e2685c5bf13ed 0x21da4e4c1bf1392 0x25d44ee4d0d8282 0x1b4c36d88e90d32) (w 0x36c687c8e713bb 0x344e5fb85a69a23 0x343e06d81051a1d 0x13b44f689d911b9))) (q (q (w 0x27b621180e893b3 0x258268ac1cf0569 0x1eba68bc4bd096a 0x1a1c35681bb0056) (w 0x305c4ac83190377 0xbbc1788ce913ba 0x1ebe46981051a22 0x2b02688c2c510a1)) (q (w 0x305c15a8d198472 0x16463ac85909a37 0x18545fe85cb13f9 0x1b323acc4b9081e) (w 0x1d642914d1d8d52 0x1c744a189210e8a 0x1d6625c840f085e 0x1d625aacb550ba5)))) (q (q (q (w 0xfcc294475989da 0xc9c4f74d1f82f2 0x10bc4a285229a43 0x33641fd853e928b) (w 0x336c27f85090ee2 0x111c66dc4890322 0x2d6a691c4250236 0x2ff431885230b52)) (q (w 0x239a5adc61509da 0x9d453a8d2585da 0x234c393867f0306 0x1d144ba879316b6) (w 0x10bc38e89211286 0x22d425c840f01b6 0x234467b82751a46 0x1eba5adc99d10b2))) (q (q (w 0x36c43a81df081e 0x182453747af99ee 0xe945f187710c4a 0x142c0c885390a7a) (w 0x1ebc2448d23864a 0x21644688447084a 0xcd23d7c99d0236 0xc94139818d1a4a)) (q (w 0x19fc3a28d1f0f72 0x10bc46987271286 0x1ebc45a84b90eb2 0x267406d8b5b1196) (w 0x234467b840f10b2 0x1ebe0a281508eb3 0x305c15a82390375 0x33a417782f112b2))))))) (q (q (q (q (q (q (w 0x9fc0828d0f13ba 0x36c0ef840f0182 0x6ee42d8cf7133a 0x2e325adc2f11a31) (w 0x18146664b8d8b12 0x1d6416281ba999b 0x1d661ae8d068377 0x231452a804506f9)) (q (w 0x341e65983610e5e 0x832693c4b117d1 0x1de446e4d29813a 0x34ae3cd86508ef3) (w 0x1dc2696c3ed1115 0x16fc4d84d2f879a 0x18ee30f863a9a63 0x1e32699c2ed02b1))) (q (q (w 0x10944b64d3584be 0x644272811b088e 0xc544ff496d916a 0x22d426c896c93ff) (w 0x34de10b8c7892db 0x256411c8d3985ae 0x1ba433f82b511ce 0x25b446e87790e66)) (q (w 0x6ec316827f020a 0x25b642c8cf7133a 0x13942768a2311a5 0xc5466f83349447) (w 0x242c3bc817702f2 0x9fc08283091446 0x267406d885912da 0x1b820ddc1bb19ee)))) (q (q (q (w 0xb9c5af46798cf2 0xa44607874292db 0x2d9425b8c4913be 0x1da42e949df80c6) (w 0x2ea41a68c889447 0x274c31f4ba992de 0x3240a08b44981f 0x32fe2708cbe968b)) (q (w 0x1ccc31f867f1a49 0x103c494844f095e 0x147c33c4cdf81b6 0x197418a88f5182e) (w 0x187c3018cdf09ca 0x1fca33cc0db081e 0x2c1ad48f5960a 0x73c65789cf199a))) (q (q (w 0x33a44ac82b5036a 0x10942b98b0593ba 0x211c4ce80db088e 0xb1413f81df10fa) (w 0x6e44804caf99ee 0x33de1848a829203 0x186c4748be91349 0xa644b78ba90da6)) (q (w 0x349c218461b881e 0x23a44ba89a5085e 0x25be20786d30db6 0x1c7437482d91201) (w 0x1cc422642d98e4e 0x12c430e8be90be6 0xb64217843105ea 0x19cc333870f0dda))))) (q (q (q (q (w 0x25bc14d82170372 0x13b408381090c36 0xa6a17ac40f04fe 0x1ccc33f82991a6e) (w 0x1de446e83170632 0xbd6276827f05ea 0xa6c0dc8c8905b1 0x9fc393867f0532)) (q (w 0x12c6495816e85b3 0x2f1230dc2c70f99 0x109428e86ed890e 0x15724b7c605088e) (w 0x28fc56185c30c1e 0x188c1d9820d0eaa 0x2a0c5fb81590c42 0x32c40ce8c7509b2))) (q (q (w 0xa3c067830912de 0x25be16386050f82 0x2ea62e18a3f0ab9 0x18843118755041a) (w 0x31d454185a10b3e 0x15ac30287c1033a 0x74c1b088c49963 0x73c1ae88c49a4b)) (q (w 0x299a462c55d0ab6 0xa6412486d3194e 0x231465882ed155a 0x9fc2b586050f82) (w 0xf2429d48c5881e 0x2c6c61e8ca787a2 0x153c2d081cd0016 0x10c425783470a96)))) (q (q (q (w 0x42416c8ca1085e 0x15ac30888c5020e 0x186c4b782f50fa6 0x32bc316840f0c0a) (w 0xb1c4a5828f0182 0x231602c89f68c37 0x170c1eb83db13a9 0x93c4ca8a6692df)) (q (w 0x10242e38249049a 0x4b4099896f197e 0x14742b58b5f0c22 0x32bc322828f088e) (w 0x120c5e249d58c0a 0x1f1c30289d510a2 0x1d454a461b8c36 0x2a5630f8c4c93ab))) (q (q (w 0x19745e2cb9b063d 0x2fcc54a83d7189b 0x187c3e08309125e 0x2a5630d87df0c06) (w 0x2a52650c0751469 0x14644d84a95858e 0x32fc658c6030b7e 0x196c1eb87209a4f)) (q (w 0x349c31f465b8c3e 0x29344e94d278c3e 0x349e3f58d271a6f 0x127432e82e30c01) (w 0x168450c820d0936 0x1fac4a980f70c7e 0x12764e986030c3e 0x186c54a8d2710b9)))))) (q (q (q (q (q (w 0x2a5615e88348c37 0x186c16382bd0f89 0x1f1c160882e9a4f 0x2c6a30dc61b1a4e) (w 0x5e436b4c07980e 0x111c21286ec8daf 0x1bb628e861b0236 0xcd25f5c17917d5)) (q (w 0x10944f34d279256 0x13540d549e7888e 0x16542048b530a9a 0x111c21284870357) (w 0x34ee2b7828f0236 0x184269ec0db1a11 0x49269dc56f1a76 0x1ccc4ac869b03c6))) (q (q (w 0x9fc46e89dd1426 0x34fe06d840f020a 0x2b32614cc2911b9 0x30469f4acd86ba) (w 0x49409d86909a7f 0x25640db81e3078a 0x277418b8319056a 0x41413f8d3d19d2)) (q (w 0x2cc209dc0db081e 0x14ec533855b0492 0x247422884af06ba 0x1a4c348894311d2) (w 0x36c322840f024a 0x4ee09d8d3e9a83 0x1c4c2f94d3f8182 0x184c39880450632)))) (q (q (q (w 0x23746148a130ef2 0x41406d840f19be 0x85c5ce471384fe 0x256403683170632) (w 0x27742b58d41182e 0x64440d8d0f19d2 0x2084082871309ca 0x34ec06080db1a7e)) (q (w 0x1de619c8c148e27 0xcd25cec2bd1075 0x28fc2ae8243049a 0x31d431185a1041a) (w 0x1f9c1848a83033a 0x1c4c5ce856b057a 0x1bb630d8caf0dda 0x6dc56047138c0a))) (q (q (w 0xacc687895903a2 0x30467489dd056a 0x2a0e06d810504fe 0x19e2560c61b0e26) (w 0x32bc560882d020a 0x27d233cc7130c36 0x196c00e4b9d8c3e 0x21143f3831f099a)) (q (w 0x18f41d885a1057a 0x1c4c1848b9d0c7e 0x27d233cc679173b 0x19e4301882d1506) (w 0x19e6389861b195e 0x27d630f8a6f1075 0xad2560cac11739 0x2e76082827f19d2))))) (q (q (q (q (w 0x17d43018cf71171 0x2b0633c87131582 0x208430f860314dd 0x19e45608c15905a) (w 0x2a0a33cccaf0e26 0x19e442388170276 0x1272389ccaf0c36 0x1fac5af85bf0b82)) (q (w 0x30a403b884a893b 0x32fc1e985609507 0x184c5098b85039e 0x2d7c2d4864d0bde) (w 0x1e84276840f0ad6 0x19e430d84ed0772 0x7ac3948b6e8bdf 0x15742ad81cf06ba))) (q (q (w 0x212c50c80770b86 0x89c10685450b3e 0x293c3218623036a 0x103c4288c9512b6) (w 0x33c3f58caf102e 0x20bc30d8499061e 0x17be2f786790e26 0xd245f48c8f0c91)) (q (w 0x250c474843108a2 0x1dc09286930d22 0x2a0c2788ce91096 0x186c2f78847081e) (w 0x41433c8caf102e 0x127442e45ef8c36 0x20bc65486790bde 0x17bc42e861f0e26)))) (q (q (q (w 0xf9456e449d8cf2 0x149c1f5887f00ca 0x36420781270d06 0x23a43a187330d36) (w 0x2e721f2c4ed11ba 0x181424e43eb81b6 0xb1c08287d4893b 0x49457589588bdf)) (q (w 0x1c5434886d30dc2 0xb14411827f190a 0x103c06d857f0b02 0xaf441e82c70faa) (w 0x12742f7c8530bde 0x186e0c88538893b 0x279a324c9010535 0x159416386798a3a))) (q (q (w 0x16d465f4713893a 0x159c42b8b5f0812 0x1274164894b1096 0x20bc14787130f8e) (w 0xb2638987c70582 0x19e2389c6210c7d 0xb2408d849d0aca 0x159c0d587d88593)) (q (w 0x159449687d31296 0x27740f289588cf3 0x30406d810507d6 0xb1c33c86ed182a) (w 0x159430882bd058a 0x796212849d0592 0xaf40f289f51089 0x6aa0f2c6ed0592)))))))))) (q (q (q (w 0x77c2b388570d16 0x2c120d5c84b0aca 0x9fc06d8447084a 0x205c15f882f10fa) (w 0x1f1c42384250356 0x159430888510906 0x18140f2849d0592 0x79611181cc8357)) (q (w 0x32f20d5c5ef0355 0x1a8c474817b0e86 0x2b6c3348a03128e 0xb2627680c1081e) (w 0x284c49480d503a6 0xb221f5c27f081e 0xb261f58109020e 0x3745bf80c1096e))) (w 0x3eb8182 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,32039854985043496312889349),(4,6287759922768338561930628631150596),(8,119860593524869),(11,119860593524871),(13,119860593524883),(14,981897982156111924),(19,34714098371530974360876913147404806476809793323014),(22,66498889919009148279898245),(26,990895282853200005),(30,127557577244821),(41,117661570228361),(56,89464347790445215033270289),(65,92369178460297),(66,131956429430928),(75,1253416),(83,549707644132965457773498335366),(93,155037179535383),(94,129660504256460463429287955),(96,67),(100,12081062043),(102,7748447760357436604563),(111,314474553411778489919564587081),(116,137455665299634),(123,140204712763580),(127,15089828501747556081668),(133,111225344837124888237309997),(134,136349710737540),(135,1108018015054979238),(157,314468809722822688578736562201),(158,9261373529272213880982),(174,1004423675800354956),(177,990898033511317652),(197,38387453493361538668937248),(207,7674768869354546274440),(210,421967749017640905964050751747907429482500),(211,139105000063181),(212,4612122914324513988628),(213,139104931733589),(214,3252323),(221,1116985623434682453),(222,1315111018065862660),(230,810742502202318980),(234,1324092927747874822),(238,1121531563119280254),(242,851279296895164548),(249,11879637126),(254,1806001728584532012),(258,102266125492391),(261,136902553690209),(262,102266259734690),(264,732948758678933967724783665156),(269,11363685274753373192237),(276,549711874340253387154758221972),(281,13577312602188096593959),(282,170427591024662),(293,999917878961578119),(305,1139543211641217186),(308,8892267488468502978700),(320,1387177408666705956),(326,102266662445202),(328,257519336601526065335468851208),(336,990898033511268492),(356,11601929370462937553920952508404886863089611505668),(364,56660919448819776587680266473300967430),(365,126035017979635242799349786),(366,1720444884026613847),(368,9298023808193998979227),(371,1144046262788087982),(372,135254024609947),(377,3910984495093021786156),(378,172884047579947010287395590206287075680276),(382,1139514621721690274),(390,262468981064678267941168398340),(393,1013422079700615318),(399,1148524020670759074),(401,1720444882952806462),(411,9076798002144061571207),(416,887298196832829572),(417,896305396087570564),(418,950348591616016516),(423,22972247214609227875139588),(424,1459212463857246212),(429,116561924366468),(433,262470492037476336092599304198),(434,1468220762757849094),(436,999917878962151559),(439,139654688088190),(444,8892253978219376681096),(448,15053020595190753755202),(450,923326993851793540),(452,932334193106534532),(454,594278926303732231058777817224),(455,986377388634980484),(456,119860593524899),(464,128452353245149422426816524),(476,8701468188776658409987367395074069),(480,15237582624165011775561),(481,13577312602189103489072),(482,1842030525603495980),(483,14130714927699797540944),(498,11602052046341594898694018008136207654134313304085),(501,95043005503189821555818297293554094130588670520107014),(514,136901278507060),(516,9335174030110164943016),(517,9334921800490868293777),(529,981902380739747986),(554,1013431976446263501),(558,1878068121400131637),(560,999903581619536019),(561,1139543212446875836),(563,999917878962077846),(566,3121521),(588,16980336821),(600,67102504206532578171371670),(635,2150173131189928839054456693186604),(636,311992929939422362203222278210),(672,3309667),(676,16980287669),(683,105564391800885),(684,127557107753124),(705,1878219305859563570),(706,1639378441399271468),(707,1144052860663316666),(712,33853944816841031409844268),(713,1648386740299874350),(723,1135039063399170220),(727,1648379043718479918),(728,105565801324718),(732,140203907473598),(739,1144046262788145326),(752,1108005919353659542),(761,1927607717301207090),(781,1013431976714764481),(789,136904768676053),(797,140204712886445),(804,3457034754751937715054166334824410208079593478),(809,8276168942867201469388755357417534),(812,140204511731934),(813,1148557009710866622),(815,140203706269886),(816,131401304367238),(818,3210116313278843133972),(819,1751936540138848260),(820,1769950938648330244),(821,1787965337157812228),(822,1108005919286321330),(823,124824616366432827151122451),(824,1823994134176776196),(825,1842008532686258180),(826,1148555905367113890),(827,15385147558008749203476),(829,29319845686869884097691656),(830,16711360564),(831,3547445),(832,972894631594008597),(833,29319919527919614859411478),(834,3514641),(835,1751958533056086060),(836,1769972931565568044),(837,139104932995253),(838,139101979844796),(839,119989023840511190087385094),(842,2892057),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(852,3318049),(853,3350817),(855,3252517),(858,3252519),(859,19948973304261589440970756),(862,2892073),(863,3481897),(865,3547433),(866,14352044320389790793794),(867,14499618272979467206722),(868,1783483730447679532),(869,14794766178158820032578),(870,1819512527466643500),(871,1148541612990840974),(874,29319919505397767626555414),(875,10330613552982870114321),(878,4612100396326377136148),(879,2548009),(881,3137847),(884,3547447),(885,14942340130748496445506),(888,9335065929974206136480),(890,3252549),(892,3187015),(894,3911155649472792985666),(898,3023177),(899,10330415389651463372805),(900,127557644353669),(902,80273342496840),(903,3342435),(904,14610298737421724516418),(905,139102986657980),(906,1878068121400131634),(907,1896082519909613618),(908,1945622115810689074),(909,981901280825409620),(911,138555176689788),(912,1148557009710989502),(914,16710697012),(918,3449175),(920,3514711),(922,105562915258500),(925,12876304794493026664514),(927,170430141087763),(928,1134987379439861884),(933,3514721),(934,1144034165945630846),(936,1080944183911415920),(937,981902380337037398),(938,981897982155882520),(939,1008886589873487968),(940,127554489802823),(944,1783487032539594798),(945,4169450589554852831249),(951,3481969),(952,136354073264332),(955,1860053722890649650),(956,262470492295739760873408970758),(957,14130777969297078075414),(958,983027757818548728225922727940),(959,4685896380921659506710),(960,279807093712985176152765308945),(961,14094442984683359690814),(962,99136086640987943144554504),(963,27808430103891370167140360),(965,1481701871268839432),(966,9335043396581027332258),(971,1148557009912316094),(972,869296994543485073),(978,8855121781692070961176),(979,139104395829441),(983,990912325283381388),(991,76776087812543071745622171),(996,9076798003793396162710),(997,1787965337627713540),(1003,1860038328989499417),(1008,9372081031804574138523),(1010,138554573168781),(1012,1148550409084174481),(1014,1720444883154198590),(1015,8744680027829260558468),(1016,123314603042287727034376258),(1017,136905171468385),(1019,1139529467276435661),(1021,1148555360644874433),(1023,1013422626436186257),(1025,139104395944149),(1026,1126004373065261237),(1027,61147003104704681136571173945312116802),(1029,7674710322558450933896),(1031,2810165),(1036,140204444622945),(1042,139654688317566),(1049,923346238124064922),(1060,16980336855),(1066,12987079838376689066064),(1072,14429888659),(1073,1044942877770449028),(1074,1116998822943662096),(1075,13577871053491303743536),(1076,139104395993269),(1077,9335065929974743187652),(1078,4685909893919564873760),(1079,1860038328989302806),(1080,98967322140813),(1081,11438305431821809246214),(1083,136349240836228),(1085,170428463259667),(1087,12987079838376621940768),(1099,9408686253839297642658),(1105,1540278906014556182),(1106,257520848090887012944982867976),(1112,1008926177124515936),(1118,1080985420899663984),(1120,10330568516986596392967),(1122,117661570228367),(1124,1085473625552068770),(1131,1139548160517644476),(1132,15975348768584749072392),(1133,1720444885033271358),(1134,1540282755446382614),(1135,779213455983067284),(1136,114860497212369227316109380),(1137,108313439240333),(1138,11363577188362718978073),(1139,1387155418501259289),(1140,3383639),(1141,2810185),(1142,1481735960290443286),(1143,3383607),(1144,2287567419519688425480),(1145,2287634973514098982932),(1146,115461603296650734267539550),(1147,3416445),(1148,1589839396126556220),(1149,37783433354953239219109968),(1150,38388006945224996063715360),(1151,923346238124015764),(1152,51510160965148391581751650419803832326),(1153,113260906021007),(1154,3210102802481370415129),(1155,139105000104156),(1156,139104395952347),(1157,3468379745756368805908),(1158,1589840493758890006),(1159,1544804497485185046),(1160,15570935972),(1161,1540282755446104086),(1162,9076770979996205498463),(1163,1130524467246309524),(1164,170428463489046),(1165,140204713017564),(1166,1531274456680013844),(1167,1148536666665402521),(1168,3383679),(1169,309521886228302930912586989648),(1170,3137889),(1171,8707854093673433104436),(1172,3468402264857574031380),(1173,106115691282594),(1175,140204712886460),(1176,79167588868105),(1177,16644317280),(1178,990912327162527892),(1179,12950091770787864870978),(1180,121510263562405),(1181,8191327264454925795460),(1182,111229919670204060412805168),(1183,3121461),(1184,1062977070241054917),(1185,3416405),(1186,29319919527918515348176916),(1188,1878030185027371028),(1189,327704),(1190,3449173),(1191,115465033918161135642271766),(1192,139104999932085),(1193,140204713017532),(1194,855768601864618126),(1195,8302034716959037333646),(1196,1387155418031357977),(1198,139104395952316),(1199,1855536379099480096),(1200,262470492037476332793191841836),(1201,117661570228391),(1202,140204712845505),(1203,1139529467276443796),(1204,1391681012522254396),(1205,3416373),(1206,9372067517706418896993),(1207,9372022463567733457046),(1208,25692699239112873404039188),(1209,29319845709414273399390228),(1210,3514709),(1211,1013428677844189334),(1212,139102986404027),(1213,9335052421375286984858),(1214,2793753),(1215,756683907134595081),(1216,990895282853150867),(1217,115465033918152339079282710),(1218,139103791587492),(1219,95668787273862),(1220,7674638263316085088398),(1221,127557376254148),(1222,15570968781),(1223,1080991468951838926),(1224,2531625),(1225,9371954918370892693659),(1226,628941247698974383220416757902),(1227,14020088513049064480837),(1228,11474919739129234145340),(1229,12544222866021097775172),(1230,1384472),(1231,277332120402534598015944507438),(1232,16712007896),(1233,138555176460412),(1234,12618144956902162448454),(1235,15839592485),(1236,3137879),(1237,3449161),(1238,9076798001594171441302),(1239,257520848090832965900962103304),(1240,1148557009711120606),(1241,210560637878310),(1242,4686022485557972975654),(1243,999903580948422798),(1244,15570149445),(1245,262470492258846274375257702404),(1246,1135039063063625924),(1247,3449129),(1248,1318928),(1249,37783433305410893599178784),(1250,169328817643556),(1251,2793801),(1252,1044930232648515720),(1253,140202498285778),(1254,9408979024651333779644),(1255,139103791849636),(1256,170428463489062),(1257,139100905914530),(1258,99136086640974748669255697),(1259,109413085282471),(1260,314474552489432276285918773270),(1261,2810167),(1263,167848345328857301184133095522904338781589121072328866332063997958),(1264,1085498367650930864),(1265,1139545960353513650),(1266,120960776315013),(1268,139654687866932),(1269,309514329408786528776199782420),(1270,75567051186365411515318418),(1271,999903583431557270),(1272,15385629500343012704276),(1273,999905232900243598),(1275,117661570228358),(1276,12544200349122673680409),(1277,8265118742703144231064),(1278,37783433354950489835978772),(1279,869291495843684413),(1280,14020088513050473570349),(1281,1540282755446382662),(1282,1261055726097432584),(1283,12987016787981905764384),(1284,136354408882380),(1285,1400652473018236948),(1286,136903560339542),(1287,10810300992229699100713),(1288,999918427039801486),(1289,3468379744108309430294),(1290,3468379737511440990233),(1291,999903581149773966),(1292,119860593524928),(1293,136903426121812),(1294,1860038328989687878),(1295,1265580222956011612),(1296,3514697),(1297,15200626083974951534672),(1298,12987016787982039588881),(1299,136901278638132),(1300,3121493),(1301,70123748632721698671206420),(1302,1720480069539807342),(1303,99136086640987943144570948),(1304,1261030437799796743),(1305,227806659853984634505198206984),(1306,99136086609449551411879944),(1307,1085473625820594321),(1308,99136086609449551411879961),(1309,990895284665188492),(1310,15200680126069894455316),(1311,869298093920936096),(1312,103915996954786),(1313,1396143375027191815),(1314,15385147560759206117436),(1315,279807698175895011507852148768),(1316,13023910282177444184112),(1317,89464679944432381115809817),(1318,17114833071),(1320,127557107556516),(1321,99136086640974748803276808),(1322,3481929),(1323,314473646385435442613234032681),(1324,2531609),(1325,8707709976289488437393),(1326,12617996332616565071891),(1327,8117414157133011886213),(1328,9408839390520346411162),(1329,1265540635704983572),(1330,314474553079809160784370073648),(1331,16711729318),(1332,8117414164280642797713),(1333,12581147876616525348872),(1334,106115557081250),(1335,1148555360443572417),(1336,13577871053491706593360),(1337,8117414164280978440340),(1338,1148524020469465248),(1339,15200626083974682902576),(1340,1013428677844271264),(1341,8892344072205848141984),(1342,135255902707751),(1343,135251071197255),(1344,135255500054567),(1346,1126004373065261234),(1347,990895284665188500),(1348,139105000104124),(1349,135255500595335),(1350,855771900198109279),(1351,309521886228293921512698118192),(1352,314474553079800153584981114928),(1353,99139185693982980500168729),(1354,136902150258740),(1355,140204511576239),(1356,127557778849958),(1357,132505581174950),(1358,99135754491495030840434705),(1359,9372026932528314458153),(1360,7674638256168252801159),(1361,8117414159882596286597),(1362,8781650092566125265041),(1363,77078097884015240020369570),(1364,8855391997672062066729),(1365,102761830983071316857487369),(1366,1139516821281816738),(1367,12654934852911363571720),(1368,1720444885033402430),(1369,77078097884006443927453858),(1370,9408947485157673500834),(1371,6494033124651959435400),(1372,779215655006249095),(1373,10330505466592283009046),(1374,3137817),(1375,12987070831176964505632),(1377,1013430876934627488),(1378,1711436584052031547),(1379,1117014218254229710),(1380,136353871487108),(1381,945897415875457571913424764975),(1382,16710688807),(1383,140200686092464),(1384,1085491220154261664),(1385,122609976475774),(1386,10330559509787811454981),(1387,1148555360443490494),(1388,1148550411701584048),(1389,23576710133423741717233668),(1391,210015244607582),(1392,210015244501051),(1393,140203907596478),(1394,990910129817288852),(1395,99135754491495030974652441),(1396,99135754568059523376398344),(1398,15680200863405396246536),(1399,990910129817288885),(1400,14093884496543492988990),(1401,1720444884026376251),(1402,8892262985418631422092),(1403,132505581248657),(1404,626472621581253276055060545621),(1405,1837530228068040750),(1406,76473450268042321884119185),(1407,1531292598890307652),(1408,139104865722574),(1409,2576128491667288936085707345477676),(1411,66800715491499987898056844),(1412,139104395690171),(1413,12101951378659562012680),(1414,1144046262788145329),(1415,122408425186410819356295234),(1416,119688342092277903713206338),(1417,1265564827913945120),(1418,29319919473846178935898120),(1419,14020088513049064284205),(1420,986391683225780364),(1421,1108013064970895494),(1422,1589821251701473300),(1423,13023869716791220813832),(1424,140203706351814),(1425,38387896273767753061204000),(1426,1720444885033402462),(1427,8117490733720645304465),(1428,7674638264415596716172),(1429,6493974569610130817159),(1430,140204444549336),(1431,1589840495839526974),(1432,1144046262788169902),(1433,1013408883480469656),(1434,9076798002144061571143),(1435,1013429776952729733),(1436,1071984268488786054),(1437,1117012568382750917),(1438,140204444598504),(1439,12987016787982040137801),(1440,12986944728737324933137),(1441,67102983767830900373586054),(1442,75566940505900969258025115),(1443,1148550409084084386),(1444,1540298698834763798),(1445,7010550965915685666961),(1446,980480550969046753614878007362),(1447,132506721886381),(1448,8191345248616261517459),(1449,16712040644),(1450,111230362392061829442043973),(1451,15385706022506632749116),(1452,16711467079),(1453,38085775481295445602770983),(1454,140204712829121),(1455,16712056929),(1456,465523892125557326400555437718122614956036),(1457,99136086640974748669124625),(1458,314470925970205327583498280968),(1459,1139540463198052540),(1460,4612122917624860639254),(1461,1531276106215890964),(1462,314468809833471633322033012780),(1463,1540278906820018201),(1464,169328817643540),(1465,990910679573217413),(1466,140204712886465),(1467,1108007568553951367),(1468,1950087779065298964),(1469,112713096601764),(1470,16711016545),(1471,15089819494550180372486),(1472,1148539962515521686),(1473,1121531562716569813),(1475,8301967182757513920662),(1476,140202162692249),(1477,1148548761964372158),(1478,1085495065357164625),(1479,1544801748974714930),(1480,1044956623343747236),(1481,972895731106496662),(1482,887308094182588581),(1483,139104060408001),(1484,140203706294462),(1485,140204712665261),(1487,1139548159443837116),(1488,76775866424604686577877127),(1489,136904768757975),(1490,9076770979996205965462),(1491,1855516035382657044),(1492,74357498127901133832052896),(1493,15348159470078624301064),(1494,8707908141820388114597),(1495,119311306506264),(1496,257517825333530544712202788872),(1497,1108003719927685270),(1498,129757942882485),(1499,136905372573892),(1500,10330505461644010897425),(1501,38388006954232195318456352),(1502,136905708413144),(1503,140202632405182),(1504,16712081624),(1505,2040024),(1506,1148557006153965730),(1507,9224385468831423414426),(1508,1013431976714698945),(1509,136349710721158),(1510,139103322226904),(1511,9335178522162974015650),(1512,76473413523137769741950997),(1513,8302025731202339782804),(1514,1148541614803255456),(1515,1148557009912447198),(1516,1855516035382657060),(1517,990910679572709523),(1518,1013428677710069908),(1519,15385147558008279416877),(1520,115465033918153988346724374),(1521,140201759989950),(1522,1121526064420167893),(1523,111225344864159682557190192),(1524,2150158273491421285300415744196626),(1525,10330613552982870097937),(1526,1130524467044843668),(1527,139103791653037),(1528,140204713033918),(1529,1139532215585275928),(1530,4686022494354066022438),(1531,1067474069577007252),(1532,2535581007852476998544656895000622),(1533,631423777755100336306609701014),(1534,14093884498193632993367),(1535,12544348973408069525524),(1536,262472305979671137239970709570),(1537,1085497816552874116),(1538,1071984268690112646),(1539,9076874572133752438918),(1540,1108013066044620934),(1541,1067459227310989472),(1542,17114800369),(1543,1139548159443583138),(1544,127557778612359),(1545,119687567288493311217205314),(1547,1396163717401845785),(1548,1062977069637009605),(1549,129757943070924),(1550,135255904026663),(1551,17114734758),(1552,135255904026759),(1553,9076870058637983531142),(1554,4686035998007800537161),(1555,10330559516384411435016),(1556,28412966877232324765974536),(1557,75264709114047703861739657),(1558,1148555360645005502),(1559,140204511707326),(1560,1860038328989302809),(1561,12618144956902162350105),(1562,103374594950228147397926934),(1563,1062977067489263784),(1564,99139259521501017833545736),(1565,1540282755446358035),(1566,9187491977934352736390),(1567,1472713363241877508),(1568,1319612968828518444),(1569,1711436585126027349),(1570,89464347903039054343864345),(1571,846758103202111521),(1572,106390158108042179981795401),(1573,10921215642752396894216),(1574,77078356178969068593225890),(1575,4612100396326377136153),(1576,1387212592636117012),(1577,762629401881146124704074317844),(1578,1261025489527668755),(1579,99139259480959275338375193),(1580,10330559500991047294984),(1581,222657547345936),(1582,262472305868936625203332784144),(1583,99135754491495030840434713),(1584,2150098843603384418182525842767876),(1585,2576170584953281332432423753203756),(1586,8276094665860639745236720700375072),(1587,614085967448978315448291623060),(1588,1711436585125765173),(1589,119688342123810798424244268),(1590,111225344864159682288812109),(1591,32038674249289998237229062),(1592,12101532538946816909380),(1593,1139541010336301218),(1594,139104060448961),(1595,8117454704923626340485),(1596,4575269945379467411500),(1597,111225344837124888371527727),(1598,14647106643978392584196),(1599,111230030337156604477898832),(1600,855786744276238478),(1601,7305658334849832984711),(1602,227056332455986),(1603,123315119627687931564097602),(1604,445892648201404420),(1605,7305658333200229924999),(1606,17114734790),(1607,262473212563341868572330221634),(1608,14610330271413866733609),(1609,119688268305299409180672066),(1611,16175169732),(1612,9335119953376042066052),(1613,1860055372158091323),(1614,1139532763596046388),(1615,1639371844329504829),(1616,99136086609449551411879953),(1617,1860204907350081586),(1618,1135026966690889852),(1619,1013430876330582176),(1621,1148522920823586978),(1622,477435990219538476),(1624,140204713124047),(1625,1540278906820042759),(1626,9408839371278020509846),(1627,13154820265),(1628,6494042131851214160008),(1629,76472675441733133845823633),(1631,139103053660352),(1632,1139540462862180517),(1633,15089819494548301324294),(1634,14093884496544566591535),(1635,123709890871443),(1636,1315084628981489668),(1637,72844901930781155439952032),(1638,1121513966302183558),(1639,76775866424604684967067814),(1640,812122821762973230237036380165),(1641,4021867623168180912174),(1642,14094433938448489128030),(1643,139103791587497),(1644,136354543149262),(1645,74962293160178114966855832),(1646,1117016417277452433),(1648,1117016417613070540),(1649,140204377366732),(1650,1116971878934913049),(1651,71286747986509816996559848368960094228),(1652,770030744179842629739735072788),(1653,140204444082345),(1654,135255500832879),(1655,139100905963572),(1656,14093884496541143916583),(1657,1927609368179474524),(1658,7231902889799566033029),(1659,139104999973057),(1660,9298240004617760505988),(1661,15680200880999730036744),(1662,103669226315049890379669511),(1663,12080980020),(1664,1148554259522642124),(1665,626473529050466816409858285730),(1666,10330505457795518857223),(1667,257517825333562071557653839879),(1668,262469585601321000657611857940),(1669,1148549310981922950),(1670,136349844816004),(1672,136904231428192),(1673,76171182140351090248646804),(1674,170435509895190),(1675,2535563671855448907461402672087084),(1676,4649056922774018555943),(1677,51510140682745134901314672666249207830),(1678,1301598570319036460),(1679,12987016787981905371153),(1680,1148539963320828054),(1681,1148554259522584769),(1682,26297162171436536256708615),(1683,7121289985950399873184),(1684,837764099563724943),(1685,1873567272162541630),(1686,136347025940561),(1687,1117024113858846924),(1688,1148557009710989519),(1689,990879888884990013),(1690,76472675527315821558046882),(1691,140204712632482),(1692,4575269946479180365861),(1694,32039744336098754963087385)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2596218,get4 s2596218 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2596218 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba24ec0a10419 0x1dc41db83eb05b2 0x103c25784cd09c2 0x13b40dd88290182) (w 0x6ac44542d98356 0xec424d877087d7 0x17045568953125e 0xc7c3908bf10cb6)) (q (w 0x306a25bc80d1736 0x17be2ca85690f4e 0x1dbc22e864717cd 0x1cac397870f1922) (w 0x113c5bf866b062e 0x9fc2078d070efe 0xfb406a80dd09da 0x4dc5bf89de8c8f))) (q (q (w 0xfb432380fb0212 0x33c0ca85ef1196 0x234c1f582f5090a 0x18b42078425096e) (w 0x111c0dd88290182 0x1f6c15d884104fe 0x1a3217ac51d0356 0xfc5ca835b060e)) (q (w 0x16542b4854b0a9a 0x2b0c2848a108c8f 0x8343b883350482 0x168431086231256) (w 0x136463a863f0b3e 0x22d40d0880d0612 0x6ac3ed82f50cf3 0xc00082d885eb)))) (q (q (q (w 0x6ec41484ed0592 0x3122000c4af0356 0x94c00083ed1492 0x24ac3b88335076e) (w 0x167c2d084af099a 0x18f431f88cb0b12 0x17d440683091512 0xbd430488d30312)) (q (w 0x6ac3ed82bb1082 0x60d587db0cf2 0x24aa001c609096d 0x32642a742c9901a) (w 0x191c46542d98a96 0x1f6c161894b0ace 0xfac14781ab084a 0x16c2b040018002))) (q (q (w 0xbd615c88288587 0x1f6c00082bb1081 0x16a42f140018356 0x18f65568334896f) (w 0x2fc2323cb091191 0x19e65e28aad0b82 0x148a376c5c10ab9 0x22fc00047218e8a)) (q (w 0x333c2b040018356 0x6741f288b48e53 0x211e43a88bf02ee 0x1ee23bfc4ed0efd) (w 0x18b41f281790816 0x4144068875117e 0x201618e880487cb 0x6ee0d588bf0375))))) (q (q (q (q (w 0x1c3243ec92b1995 0x24b600d8011002e 0x239a4a3cd350669 0x1ab44a5c9591992) (w 0x21d445f813a8d5b 0x4ee00081ab1082 0x6ac09d81bb1051 0xf9418a877e8277)) (q (w 0x2b0c3b841bb820a 0x6ec45a86f109b2 0x12642f788cb108e 0x1094244862d1852) (w 0x1dc181811b088e 0x2be445a41bb820a 0x111c0dd84e509da 0xfac0d5813b0236))) (q (q (w 0x6ac09d82f50002 0x6ac00188d28003 0x3ec0ba40018002 0x83410286ec8007) (w 0x442c413b8c12 0x133431f40018356 0x16d41c8820c8357 0x188431187f30b6e)) (q (w 0x1d320ddc59b0b3a 0x83217ac5b30b6a 0x15bc44543e58b3a 0x514049877087d7) (w 0x2d4a2cdc15302b2 0x7322f7c5751282 0x87c2a646ed8016 0x73c3ac421f986e)))) (q (q (q (w 0xc9e1938caa8de3 0x1532231c57508c5 0x8b40a7477f8ad2 0x23d630988f4908f) (w 0x2e4058824104f5 0x25063118c7284f7 0x49a0d3c59f034d 0x2c603406580ca)) (q (w 0x277669b863e92b7 0x190a4efc4831785 0x25064e9863f1282 0xb624f3c4871785) (w 0x284600589f586b6 0x29262d08cc11309 0x29da09fc497027d 0x125e1f183c10b56))) (q (q (w 0x2502527c34705b1 0x6dc14b4a7789b2 0x297e0758a5e9507 0x32e06584a90845) (w 0x3492254c07910ed 0x93c6114ac18212 0x2982050c0a50142 0xcf418640a58a32)) (q (w 0xce619c834e861b 0x2f21a7c33b15b5 0x290444b40bd850a 0x27562b389d4912f) (w 0xd8a0ddc56f0375 0xcec5f443638676 0xcfe19f8c8e94c3 0x2fe24b7c5bf12dd)))))) (q (q (q (q (q (w 0x91c0504adb8af6 0x37e30a80de8143 0x2aca114c17f0451 0x1c4394ab3864a) (w 0x2b761f18b6490e7 0x2f2329c33b0ca5 0x60455c40bd882e 0xcfe2bf833e9573)) (q (w 0x194a070c0e116a1 0x1dc502465395be 0x2bae1e4855a940b 0x18fc321862307c9) (w 0x2be60a28b4487cb 0x1752582c4ff19c1 0x74c1a74b09843a 0x2d163048d30869f))) (q (q (w 0x4da5a8c14502dd 0x16fc59e4b6580fa 0x7725cec56b170b 0x2c125f4c74d0b86) (w 0x2fc629f853907f6 0x2fe60c28b050a75 0x1b9260ac3f70ee1 0xe8c1ad4c1b8ede)) (q (w 0x2eb65d6877e9847 0xbf617e89790419 0x222c4408b831109 0x22645c188b292f3) (w 0x2e0c4104c299196 0x121a639c829103a 0x2f042ca840917ca 0x2f945c185ee97cb)))) (q (q (q (w 0x15ac30285950812 0x2c2e1ae8b0a8bdf 0x2f9627284ed1939 0x2e5a647c6950245) (w 0x19e44974b9789be 0x1c2401d8444925f 0x9943c64c9586b2 0xe6c1a8478d866a)) (q (w 0x22407981589933 0x57c59b80b0993b 0x27c0b940b1828a 0x131426a871a966f) (w 0x5cc1e580b69953 0x2f844694cab813e 0x132426d877097c3 0x6ee0dd863e995f))) (q (q (w 0x157a131c4df04c5 0x33ec34b4cbd93ee 0x18142b98b829983 0x332e2cf891a9993) (w 0x2c266fc1c30e11 0x1ada058c089030a 0x1bc44a74ce1882e 0x33ee619886f0de3)) (q (w 0x2602683c3250cb5 0x3324426498181ce 0x343e0008cc990b2 0x7e41308ccf14cd) (w 0x7e413b85730c0a 0x32744c0873503b2 0xa6414d82ed036a 0x3382667c4df0ae6))))) (q (q (q (q (w 0x1f5c437844f0632 0x338608280c111d2 0x349602e80591329 0x13b467086d3199d) (w 0x77c42c88510f5a 0x494031864504fe 0x2134082812302ee 0x494033806d00e6)) (q (w 0x253a667c1050002 0x15cc2768c330eb2 0xad40e7885910a2 0x1a4447788e91242) (w 0x9fc0828d0f199e 0x277626f89dc8eb3 0x2174667c61f0fd6 0x1d660008759109a))) (q (q (w 0x414474892119f5 0x1d644254cfb89da 0x169460a80b88eb3 0x18fc4958621045a) (w 0x1344406878d16ce 0x6d42b681f88b4b 0xc1c17c829f040a 0x1e8c3284c1585da)) (q (w 0x169444d4d0f8dd2 0x4e405e45a58002 0x24ac04e86b702e2 0x23bc67082b509ca) (w 0x305411886d30db6 0x9cc2d28307155a 0x77c060880d0f72 0x5dc092806304fe)))) (q (q (q (w 0x1b403981050246 0xb14082812500ce 0x24cc6288946817b 0x25ac4778c17062a) (w 0x9fc05e86930d22 0x226c268880d0a3a 0xb144458001058a 0x2ae44958946817b)) (q (w 0x137c64e898110ee 0x5dc0bc87b90612 0x226c40681050246 0x169605e88b50002) (w 0x1694348856d19f5 0x234a05ec0bd116a 0x226c05e85a596ba 0x33fc0008759058a))) (q (q (w 0x19223acc2cb017b 0x13b418b844f082e 0x9fc15a81d30182 0x251e05e82d08c93) (w 0x4502856b18e5 0x2f0a55cc51d0c0a 0x2c346294c1588fa 0x17bc533855d07a6)) (q (w 0x111c32281910ad6 0x25ac4a387590c0a 0x73c60b83150d26 0x2f434888ef056a) (w 0x32a2628c27f020a 0x1fe444f892f0cb6 0x305c18a8c51182a 0x1814000869111de))))))) (q (q (q (q (q (q (w 0x25e2628c759128e 0x46288ab90ad6 0x251c28e8605017a 0xc546878c1692f3) (w 0x137c31f878d0c26 0x1cc0bb87a90612 0x1f8c08281250246 0x2ae62768001103a)) (q (w 0x1a44628c56b19f5 0x2d744164ab99572 0x440e88211572 0xdec0058a4e9573) (w 0xd741e989f70ace 0x17bc5338c290aba 0x1922527c6050ad6 0x233a56fc4ed15be))) (q (q (w 0x30a62f78a671872 0x1e5c2728b5908a5 0x73c5278adf1852 0x295460b82b5062a) (w 0x25ac47788e91242 0x1dc34986910d2e 0x4142238ab9140a 0x1d6413f80bd0002)) (q (w 0x2ba527c979128e 0x1c344958099045a 0x26043c68c9d065e 0x24c418484df172e) (w 0x2204116c0630fea 0x4092812302ee 0x2b7c3eb470d820a 0x25ac47788e91242)))) (q (q (q (w 0x13b438686930d22 0x196c38d470d820a 0x24bc19284e1099a 0x5dc11687f9113e) (w 0x8b630281250246 0x196c26484db1259 0x18143fa888f125e 0x23bc60b83151102)) (q (w 0x2214386822d0d22 0x40828a4f1036 0x25e43ac8947017a 0x1c3660a8836845b) (w 0x2b3422947598002 0x1d6441d8be510de 0x20d4502869111d2 0x2f41168841102a))) (q (q (w 0x8b63ed80bd820a 0x1d660008c150f9d 0x153a498c0bd0f8d 0xbb40da863f0872) (w 0x2f0c47a82990536 0x9e42f449478ad6 0x3124636880692f3 0xb741f685670782)) (q (w 0x2d7c2f785a90fb2 0x1f34060862d088e 0x1d2c36c876f0da6 0xb143e189470db6) (w 0x1d643e984ed1262 0x43e7827f045a 0x30da16ec0bd0f8a 0x12bc2c488079492))))) (q (q (q (q (w 0xfb42b38c490ba6 0x2d7c2f785a90fb2 0x1e843b7874b0ad6 0x1f0c3e682dd0f3e) (w 0x1f4c2238931058a 0x8b605e822d0eb2 0x277216ec4df181d 0x187c00087cf0f82)) (q (w 0x2f605e822d0fbe 0x15741e9801713ed 0x110c10283530ac2 0x17d42fd86230c42) (w 0xd02116c4d10ada 0xd4c1c880170036 0xcf4226475986b2 0xefc3b0433b8676))) (q (q (w 0xcf6229894f0efa 0x31d431f85a10459 0x110c1f48a92845b 0x1df420684150e22) (w 0x1bcc1a8444d889e 0x19608180648ec3 0x253c227823d0645 0x6dc0d24103867a)) (q (w 0x137c184822c867b 0x33840268c32845b 0x13b408288e910de 0x1ba43d18be09263) (w 0x4143228c17121e 0x3274672494789da 0x10c0228877024e 0x103463340458d6e)))) (q (q (q (w 0x60c4c080451426 0x24c434889470632 0x9fc0608105088e 0x77c11688b509da) (w 0x226c26f8309088e 0xb3c06782d10002 0x210405e80d101ae 0x8b65be894e808b)) (q (w 0xb3e49088e909da 0x2fdc495878d11c5 0xc24400818302b2 0x2e5c31f85fb0886) (w 0x137c06788510612 0x251e0228c15017a 0x33324eecb591865 0x1ba415a86b70086))) (q (q (w 0x8c40eb89dd0e66 0x5dc3f587ad1976 0xfb46248527095e 0x30408280cf088e) (w 0x24c43a18b41058a 0x35c42b84ed03be 0x212c162827f01a2 0x32440f74931858a)) (q (w 0x243c37483171202 0xd84226866b0e66 0x1dc2b38a3915ba 0x205c26f86b90e02) (w 0x33c4298857059e 0x13b406080d101ae 0x2502167c931020a 0x1d642b385c30fc6)))))) (q (q (q (q (q (w 0x149c090878516be 0xd1c62887010e86 0x18fc2fd86210886 0x33c1f684df0612) (w 0x1136167893109da 0x40e47489210205 0x1f8e3c68bf71255 0x1b5c09387b702ee)) (q (w 0x2e5c03b81030d22 0x20245e888270612 0x35c06782cf089a 0x24c427680c1020a) (w 0x21bc1a78c32859f 0xd3e276810511d2 0x1b5c3d881990fc5 0x24b41db834f0d22))) (q (q (w 0x17ec31084430d1a 0x137c1848b970c7e 0xb3c425881b0fea 0x11406789471262) (w 0x41405e80d101ae 0xd3e13185ee859f 0x113616287eb04c5 0x137c18481bb172d)) (q (w 0xb3c22685ee8377 0x3322167c045088e 0x1c6a226c001058a 0x15ac53b859f1752) (w 0x33dc63a819d0c42 0x224c22682cb0612 0x43fc80450c0a 0x111c4f3444d859e)))) (q (q (q (w 0x262449545ef8a3a 0x11323dbc199065e 0xb3e16780450bde 0x8b2226c1ab0e35) (w 0x149c3a1892111d2 0x317a116c4ed07da 0xc843c645ef8ace 0x20bc3d583091976)) (q (w 0x20d4116817702f2 0x305441d87e709be 0x4140678001106e 0x1f9c223834e845b) (w 0x11405e822d107e 0x11600082cf106e 0x8b6060827f0679 0x2162167c04511a5))) (q (q (w 0x444d82cf16ba 0xcf6162885c859f 0xecc2b58be91281 0x2e5c31f81590c42) (w 0x181442e83090306 0x33c16784df1026 0xb2a05ec045017a 0x49a131c1bb04c6)) (q (w 0x2d74667434f9626 0x81400a8ccc8fc7 0x2d7c2e082cb05ba 0x18fc17f863b16ba) (w 0x2f216ec61f09be 0x3dc22640bd8fc6 0x1fe45268cb113a6 0x405e889f0c3e))))) (q (q (q (q (w 0x1f6c022c2cf008a 0xb3e20a844e817b 0x163c63542ff89e2 0x32441f485db0bb2) (w 0x105c61d444d8e22 0x18ee0c08cba8b1f 0x23d23f1c2c50f8d 0x137c184863f0ad6)) (q (w 0x1f4c3e384ed1242 0x23d600087cf182a 0x2e5c2c48b7d0ba5 0x159c3e388f50ed2) (w 0xfb43ef87e30f86 0x43e78c150fa6 0x1f3405e80450fb2 0x7444e847e3808a))) (q (q (w 0x98c3f148f58632 0x2f460a87d30f82 0x98e02280010f9e 0x30543e9844705b9) (w 0x43e780bd04c6 0x192c2c740bd808a 0xe8c1e6801684c7 0x1f8e0848a4285bb)) (q (w 0x21f2498c3c515f5 0x18fc32186230b3a 0x251e1b787de90fb 0x14646718caf1995) (w 0xf2e1e585e693bb 0x28e60918a5916e1 0x2eb2521caaf08a5 0x60c43e4a4d8ad2)))) (q (q (q (w 0x5ca43ec30909be 0x274655816b1326 0x293e08286d69327 0x222a53bc69b0dad) (w 0x1802549c7b900e6 0x17c44d24aaf8836 0x23a432487d6934b 0x1a4c348896b11de)) (q (w 0x2ae666081288c93 0x1d623c5c78b06f9 0x2d4c2da84391212 0x24265e0859516be) (w 0x281256fcd150ac1 0x192608284ed0c92 0x196257dc5c116bd 0x2ab41f2465989fa))) (q (q (w 0x16e619285b887cb 0x2c4e23f81a11585 0x170c0ed836b0ac5 0x2e5e2fb844296b3) (w 0x153a505ca0b182d 0x298c5024ba99896 0x25745da840894c7 0x21aa5d6c5750b2a)) (q (w 0x17d45c1486b8bf6 0x18fc2a1886a976b 0x18fc5da84d116ce 0x4922a1c47d09a2) (w 0xe0c1ad486b819e 0x92400585c705b2 0x1814533855b1636 0x1640b94b678ad6)))))))) (q (q (q (q (q (q (q (w 0x2f460f88a66976b 0x25741838303186d 0xc3c67743078b2a 0x130639d84c0861f) (w 0x16ba07fc06b01fd 0x15422d7c64d047a 0x7bc1a38589036a 0x96c03a8a9d0bb6)) (q (w 0x2a7604f8a168e77 0x31fa5f0c10718f9 0x2b7a5f2c57b0afa 0x19ca56fc35d0896) (w 0x14ea5f4c0d701a2 0x106c4e5418f831e 0x297620b8a5c9397 0x1572038c25b00e1))) (q (q (w 0x15424b1c55b12c6 0x7e2607c1cb06b2 0x1a1c3684c298486 0x128625084e28d0f) (w 0x5640a783a50a62 0xfb45f246d18172 0x165463a4be59176 0x30ee2da855a9873)) (q (w 0x1112625c56b0ab5 0x1d6421e4c5398ee 0x31ae206846e98cf 0x48a636c2c510a5) (w 0x7446304c7381b6 0x13fc261853698c3 0x31fe2b38be698fb 0x35c63087cb0569)))) (q (q (q (w 0x156a654c27f01a2 0x2a124ebc55d13ae 0x339a655c5f50bf2 0x25c2658c69912ea) (w 0x29ba4b8c1b9069a 0x9341954a6f8c16 0x6ce0d986008657 0x32ee41b80011071)) (q (w 0x33063d980731101 0x179a664c59f18e9 0x89461b45e787a6 0x167c3a94ccb8a9a) (w 0x1d4c000871a999f 0x338628285388e37 0x339623c81a109b2 0x4f25e6c5051799))) (q (q (w 0x94219413d8bea 0x1d3c34d80d90252 0x272a012c7451286 0xd9c59049cb8996) (w 0x840914b218b7e 0xcc0fc4021824e 0x312a673c1c30a9e 0x19f44204c4b8c0a)) (q (w 0x323402f8c1e99df 0x1d64267843c983f 0x2a0a67fc92d19ef 0x15c46814a8385e2) (w 0x17e42ff84648ae3 0xd0c1a284649a07 0x1cee1f8873a9a2b 0x16161e2875d0b09))))) (q (q (q (q (w 0x5623aec56b0a9d 0x9fc5054d3194da 0x34d640c88d49417 0x34de289850d0039) (w 0xe4269dc57510c5 0x25b45334391898e 0x1cd2103c2070362 0x25b600a800f0032)) (q (w 0x6ca69fc5950efd 0xff422a41b38832 0xe4626b839088ab 0x30260d880151811) (w 0x13d20d9c61f0365 0x182c0d944f5926e 0x35406e80088367 0xf6c5fd400984fe))) (q (q (w 0x24de0b9860b07aa 0x10ba347c0d50d1d 0x139459a4bfb8826 0x24460d78910966b) (w 0x21da6a0c54d0b4e 0x350e00a8019001e 0x27da6a2c35f08a5 0x541038a67173a)) (q (w 0x8046a04d478362 0x351c4064201835e 0x976343825c9a83 0x148a343c56b0401) (w 0xc243464b1d963a 0x8042b5880c8d1b 0x81c43b42018b92 0x5400c800f0b92)))) (q (q (q (w 0x6ce0d98d40840f 0x81a579c31715e5 0x6ce2e482010366 0x2b6a100c17912e5) (w 0x162c47042078632 0x1a341ad48e18692 0x1d7400787eb0366 0x350c3438d43035e)) (q (w 0x203c5b741b38b92 0x1a3626984448d0f 0x2f0c60483671879 0x54302856b14ce) (w 0x6c60d988010362 0x299c2ae8b2d05cd 0x14e20d9c6050ad6 0x134c29c43a5874a))) (q (q (w 0x130e2618538901f 0x6400781b110ed 0x329c4fb41b1802a 0x2f560c88bd4994f) (w 0x16243f28d330c65 0x11e408889769a67 0x350625a863492ef 0x19c2470c4bd11c1)) (q (w 0x8426a1c0d301b2 0x9242e34d4783a6 0x28626a4c5610ab6 0xe3c1c28389057a) (w 0xb1450c4d4b8362 0x309e03b8c269a9b 0x148a6a7c4710879 0x145c3fd4d518972)))))) (q (q (q (q (q (w 0x354e2bc89bc8ff7 0x2fdc2a8822314e5 0x35562b589bc94e7 0xe3c1c283891a99) (w 0x18b46aa43898362 0x6c41c283410b92 0x1d042b582d8870b 0xd046a58389070a)) (q (w 0x11fc34642d98362 0xe260e38896870b 0x114216cc2d910ed 0x1894557438f8bda) (w 0x1d064c589bc8d1b 0x19a24c5c4151935 0x1a1c4734aaf81a2 0x12e446a4687881e))) (q (q (w 0x12ec2944d4b8002 0xd3a6aac3e71a9b 0xd9c61d434f80ee 0x35664f488d29aaf) (w 0x298a6adcbc311a5 0x89c5a94a6384fe 0xa3c01d843b039a 0x2e41e780ae9abb)) (q (w 0x49a6afc199079f 0x296608289c514b2 0x2d7c2b582f51379 0x137c26584dd1ac3) (w 0x358e60a88b90872 0x3586221841b1ac1 0x2e5411182250541 0x29b25cac8b91ac2)))) (q (q (q (w 0x66464e80b904ca 0xdc2c487810f7a 0x218c2a5898f0062 0x159c45c81b51026) (w 0x183c447882d119e 0x2e541c18353176e 0x357460a828f0fbe 0x22b405e8d6310ba)) (q (w 0xa3c4698d5b08e6 0x1b521b7c8d306de 0xdba3c0c4eb07c2 0x227c6ac88d3067a) (w 0x126c1e8875886df 0x183420c893b08d6 0x156c1eb8464972b 0x1240934d598c1a))) (q (q (w 0xb0c58d4d5b80ce 0x137426580108587 0x301660285e89abb 0xd8a6b0c2ef18c1) (w 0x5fc0704363877a 0x544170815881c3 0xe561ca835085c3 0x10fa6b1c50f0eb1)) (q (w 0x3b41c24d658996 0x264c11f8c8a870b 0x7726b3c099132a 0x2a0422941dd8c0a) (w 0x2a0608288e91862 0x1c043b48b5518bd 0x181451388151502 0x2d7c2d483ed0ad6))))) (q (q (q (q (w 0x35ae2d58d169ad3 0x35b605e84811785 0x1d6400e84db0879 0x180c3cb865b0a1a) (w 0x196e20c84731086 0x196c5e28b890595 0x210c31587e70af2 0x15e46b688388af3)) (q (w 0x11ec16545799086 0x17145eb465b8c22 0x274c266801d0a26 0x1f9c4938953034e) (w 0x15e465d861f0c8a 0x93455a41a79086 0x168469b879717ae 0x32ec30187e70b3e))) (q (q (w 0x69e0d388430af2 0x144e421867d0179 0x17a44f083f90039 0x2341ff82688af3) (w 0x15e40c085bd003a 0x45c08a8d148af3 0x103448a45bd9276 0xc3c0dd84628b8b)) (q (w 0x29c20ddc843105e 0x7fc5108c370ee6 0x2d9c1ae82e7146a 0x2d7c2d4856b0c56) (w 0x6ec41f856707da 0x20bc16387c500ee 0x20e45138815034e 0x69e42188350a26)))) (q (q (q (w 0x2f0a0ddc9790f55 0x2f441c851388ee 0x210c0d3883b080a 0x1d0c4908cd4834f) (w 0x185425c8523122b 0x3122493c3ed034e 0x24560d38615122a 0x24a24a9cbe11825)) (q (w 0x23e4291492989da 0x35a2513c4b912f3 0x205442088350ace 0x210416387c5058a) (w 0x1eac53b877494e3 0xcd4129826f17ce 0x159c2e08a6d156a 0x60c32f85a9106a))) (q (q (w 0x1f9c53884e5064a 0x41416288150c06 0x210441c82c70f8a 0x29de536833494e3) (w 0x7401e84c702b1 0x2d9e3f285a3044e 0xd6c26b83a30a75 0x2d9c2a68b530392)) (q (w 0x69c316831f0cae 0x11f42b58b9d033a 0x1f9c2e08a6d1786 0x2d9e06582e88caf) (w 0x8342d384d702aa 0xcd410f87e50442 0x7742e08a6d0cae 0x1f9c5e1856b08fa))))))) (q (q (q (q (q (q (w 0x180c32281a70c5a 0x20ec0ce8841058a 0x318232bc5c914e2 0x303441f4a718506) (w 0x2aca32bc8410cae 0x195c3f38b898a2e 0x197a5e2c8410c06 0x291a5ebc6570a2e)) (q (w 0x20d441b85670972 0x1192523c1a708e6 0x19742fd86110aaa 0xfcc52385170c06) (w 0xfce2d4883f02f2 0x1eac3cc862715ad 0xb1440a8bd707e6 0x20ec5e286030fce))) (q (q (w 0x1f1442086570a26 0xfce192825319de 0x197c19a85c114d9 0x1f9c19285170306) (w 0x21021f9c3f30cae 0xc6417945559786 0x14546b142f3862e 0x7fc2c48c368caf)) (q (w 0xb144204a479246 0x1dee3bd88da95af 0x29b45e2c5b716bd 0x1dec18a833517af) (w 0x1b5c0bb87ab04f2 0x41467d86911576 0x20e43e284ed0c1e 0x21143f384730902)))) (q (q (q (w 0x21042aa81a707e6 0x1eaa65dcad7102a 0x18d45a082ed146e 0x1e6c3d088f70e96) (w 0x12e41f988450c2a 0x21040d38cbb106e 0x23f410e82f299ab 0xbb451b87ab02f2)) (q (w 0x194465d8837107a 0x185416387c519aa 0xfcc4228841034e 0xf7c1f781ba91fb) (w 0x2c942d488fd144e 0x20dc0d3861519aa 0x1f142aa860f1976 0xfcc4228841058e))) (q (q (w 0x2aec56a87ca8377 0x23f61f385211622 0x274513c14502e1 0x63451b8a6d0af2) (w 0x1eaa2bcc7e704f2 0xdda56ac57902f2 0x330c3bc86ff06ca 0x2aec0948a3101fa)) (q (w 0x1d3c3a3869b1356 0x1bfe03b83ef0a52 0x2b5437f85790f55 0x6ec27284e909de) (w 0x183c25c883d1062 0xfcc4228c250aaa 0x1f140d38cbb106e 0x2b5c40a8841058e))))) (q (q (q (q (w 0x193c2c484b68377 0x1a4447b89210c62 0x7225bc6150d26 0x5940a287b707fe) (w 0x1f9c495808b15ea 0x2a6200ec331065e 0x264519898706ba 0x3f4080816d0ef2)) (q (w 0x53c067812501f6 0x1474243808b003a 0x1394198832d00ee 0x24ac19084ef09d2) (w 0xcbc25b88fd0fce 0x12e430781bb062a 0x210416387c5034e 0x2b5c40a8cbb106e))) (q (q (w 0x20f41f988450aaa 0x5e437f401d9062 0x13a4277801d0f56 0x2b5c40a883d1062) (w 0x309416387c50972 0x32ec41b83f3108a 0x148a00ec841034e 0x23dc3a58631171a)) (q (w 0x7446d879b0f42 0x183c0dd8315065e 0x15541f988450c2a 0x69c65d88370972) (w 0x193a00ec8351082 0x6ee0d3861516fa 0x317c1a68d470ef1 0x1ba436189ab10f6)))) (q (q (q (w 0x1abc0dd87a30f3a 0x162c2c68b1116da 0x185441e88310c62 0x12e403b856707da) (w 0x249c27784e9034e 0x192c56d89228663 0x24840dd83170632 0x13a427783310f12)) (q (w 0x185441884b9124e 0x20542b383ed034e 0xcc612c85da8377 0xc645b6876915b6) (w 0x12cc3bd8cfb062e 0x24540828add0976 0x20dc239883909da 0xfb42b380770376))) (q (q (w 0x183c40a87c5106a 0x20f441882c5058e 0x21040d383f3108a 0x7600e883f0aaa) (w 0x30ca0ddc5670661 0x4143bd433186be 0x37c41a44b789da 0x21041f98845034e)) (q (w 0x157402f8ca68aab 0x15e6302856b1896 0x156c2ae805f03e5 0x2c942d4857880bf) (w 0x41446e87310f42 0x69c2aa84af033a 0x7441d84050f8a 0xfcc42284471082)))))) (q (q (q (q (q (w 0x210400e883b0e1a 0xadc1078a708aab 0x1bfe18a892b0566 0x210400e85131075) (w 0x1ede06587e08f57 0xb0c05082e713ad 0x5b241fc16f02e2 0x171c17383db0586)) (q (w 0x20fe41f832113ae 0x20fa3dfc2e90f7d 0x18b4212856b0f6e 0x20e42aa819109ca) (w 0x181416281a70f56 0x21041f9801d1076 0x210400e883b0e1a 0x28144be891c8e1b))) (q (q (w 0x5bc1ae82c2907f 0x1ba447486ff16de 0x1bfe08287270e3a 0x2c6c49581190625) (w 0x34ec02188df001a 0x10b41a387790eba 0x33c06980d90dfe 0xb14207856f107e)) (q (w 0xc4e0c88ad10c0a 0x17745368ccb02a9 0x12bc2bc853b0b6e 0xb1440a87b70626) (w 0x15bc5c18835106e 0x13c427981910e1a 0x1eac41c855509ca 0x20ec20287c50c0a)))) (q (q (q (w 0x18b41f98845003a 0x20f44188841034e 0x2ab4323401d8fce 0x1294300431384ce) (w 0x2fe05f80c308d2 0x127c5ca80c70c01 0x106405f843f0882 0x18346ab40bf8c1a)) (q (w 0x31e2cb8c968187 0x323c29443f38eb2 0x1b4033866a880b 0x323460f89f6893f) (w 0x11ec08887c8894b 0x106423245558c0e 0x5c22eec60708e6 0x182c62646478302))) (q (q (w 0x1c361a4899a8dff 0x1942061c5690185 0x11c1b245af8b5e 0x148a328c37506fe) (w 0x30423d5c4ef07c2 0xdb45c947c58ada 0xd7427289ae8fcf 0x1eba234c46b08d2)) (q (w 0x5e45dc446b8996 0xdf41ca837a8f5f 0x205604c80b4872b 0x9943cc8a6d1475) (w 0x20d61ac8ae49063 0x19745e7824d1361 0x2ebc21f48378c3e 0x20ee12685c69073))))) (q (q (q (q (w 0xd6a41ec56d19ad 0x2aba420c039075e 0xc74640484581ae 0x33b218ec1810f32) (w 0xe6c19c48fd839e 0xf219cc431085e 0x34fc4044915854e 0xd02493c1af0362)) (q (w 0x1d424bec54f0e12 0x25f40e5875185b2 0x6c60d8880892fb 0x1542404c41f13c5) (w 0x31124cdc1cb06ae 0x71c5bd49af8d86 0x16fc34680169363 0x39407887508d1b))) (q (q (w 0x1f3c00087d09463 0x2074000881e9467 0x2a663ac854a9477 0x7940ac4aad8b46) (w 0x226c00088a883cb 0x2a643f7875c955f 0x2d4a3f7c56b0eb2 0x161a1d9c3b3075e)) (q (w 0x334a56ac2e70412 0x24e469f42d785ae 0x77249cc595192e 0x17c465941dd8ad6) (w 0x63e200818e95af 0x75615981d50569 0x8f646d823d1649 0x2e25bdc14302e1)))) (q (q (q (w 0x30340d84b7d9062 0x2e4e2b68cde971b 0x297a2aac50f0aa9 0x15a461d4a5f8326) (w 0x24de28c8936972b 0x15c22c2c57b0b09 0xd9c6ac45718bea 0x16f630685bc9773)) (q (w 0x24c216bc57b05ad 0x6c465a49318afa 0x1e061af8780979f 0x1df2418c1991061) (w 0x3744b8433b8676 0x11362b3844c8efb 0x210a004c0c10011 0x5624b8c7dd01b6))) (q (q (w 0x88e43882e10446 0xb863f28bf705c1 0x17942ae823f13ad 0x17963128658847f) (w 0x50432cc0110ea1 0x1bf438a4bf7828a 0x13c406f46fd990a 0x13c42d74c11896a)) (q (w 0x307e64387670702 0x30ce30b84910c69 0x4a409381011985 0x2c441c0849f1877) (w 0x330c62a4c4d89de 0x30ec03680670ce6 0x5c1b58b949877 0x55262ac605176e))))))))) (q (q (q (q (q (q (q (q (w 0x24ac5368c818116 0x39c5ed4c878642 0x704611823e97b7 0x325c3bf860d0396) (w 0x15d45d1423f8ad2 0x113c1de84f69747 0x23bc4748b6f182e 0x12d41b144f7820a)) (q (w 0x1f8c5b7844f097a 0x250c47788e9085e 0x41420786930d22 0x2dba1b1c0db04fe) (w 0x23bc47482b5159a 0x2b36082827f081e 0xce40f18ce90e7d 0x2b34369871d12b2))) (q (q (w 0xd8c460812500d6 0x103c42f888701b6 0xce6000888d020a 0x206c1b1c2c51095) (w 0x1ac06c81248e7f 0x206c19c8a9480d7 0x29e2460c88b1096 0x13d21d2c505074a)) (q (w 0x5fc5a844f596d6 0x130a54ac51114f3 0x2b7c5b744c389fe 0x2562566c8e91502) (w 0xb1442d4b51836a 0x19d2611c82b16df 0xb0c4b74c8d8b82 0x292c36f82b6994f)))) (q (q (q (w 0x1a442b58acc8dbf 0x9fc06d8c2719d2 0x41430288791186 0xaf40d34acd881e) (w 0x11f4455889d159a 0x216c4468bc308ee 0x69e4d187dd1846 0x2f1a65ac9f71a91)) (q (w 0x69c4684bc7828a 0x27dc02e89949977 0xb9c1e980a1049a 0xe0c0058cf89997) (w 0x332a669cd491636 0x15ac5af8cd302fe 0x23443028425088e 0x172465d88b70c8a))) (q (q (w 0x4940f1895899ab 0x284c399869b0cfe 0x25c40828cd791ba 0x103c2768cd50fba) (w 0x9fc4158cbb116e 0x36c66b49719086 0x335613f840f020a 0x20ac66a89a30fb9)) (q (w 0x21040a74cd791a2 0x5fc65289bd028a 0x33c5bf83810726 0x230c14b829b05da) (w 0x114266fc42510f2 0x25d456f870d12a6 0x1b4c36d88ef11d2 0x27dc58d4953881e))))) (q (q (q (q (w 0xeb41ad800b19db 0x337c0da875d0a9a 0x2b043be87dd12a6 0x2e742b5888d159a) (w 0x109422388791186 0x181413f882b081e 0x22dc27384eb11a2 0x25c446a8cd71976)) (q (w 0x34d243cc5c91086 0x234465d88b709da 0x1f744d188d092a7 0x21e4466895319aa) (w 0x234438f882b1086 0x210e2d987f28e3f 0x21e631285110cb9 0x33a43328adf1215))) (q (q (w 0x1c7c5b788d08ccb 0x157c02c82509217 0x2e824a9c56903b6 0xa3423786010caa) (w 0x1956306801300b6 0x10bc20884130ef1 0x3fc09449718866 0x1fc46a640ff8246)) (q (w 0x319427584e70702 0x268e276823c8fe3 0x2ba2566cb031649 0x228c1594ae986be) (w 0x20ba451c8ef11d2 0xd54222401d803a 0x299c585875c86ab 0x7b462281cf036a)))) (q (q (q (w 0x20be03b89ab137e 0x154a4dfc4c7002d 0x1af40384b0b874e 0x2dbe1d884e28d7b) (w 0x14e0298a8b1635 0x319625c840f0859 0x1db265dcb9d0949 0x316c358482f905e)) (q (w 0x33562d48c7e98b7 0x18c266bc0eb16c9 0xe6625d85230732 0x6ea626c87b1899) (w 0x16e425241bb8b1a 0x16e61ae8c6a894b 0x24de0888325126d 0x3412635c06d06fd))) (q (q (w 0x84c2ea4cdf8202 0x85412e45d58c66 0xbaa10ac5d30bb2 0x13543a9425d8c52) (w 0xc0c00e42eb898a 0x265e1cd89968607 0x141e27e85070ea5 0x1132677c4bb1521)) (q (w 0x15a45a74d058cd6 0x1824312865c969f 0xa0c18b82da9a2b 0x2b5c3f142db8c3a) (w 0x29b44188cb88c3b 0x24d6265893495af 0x6040a58b4b14d9 0x8ec4cb89608297)))))) (q (q (q (q (q (w 0x1e543278af10866 0x1b6c33f892112ea 0x29b211dc6150da6 0x172c3904af18642) (w 0x12e421789fd1286 0x9bc4958b7a8b97 0xfcc50c47218f32 0xd5626783549697)) (q (w 0x29c2089c1130fcd 0x242c44e4a71850a 0xaf400e489d9156 0x32e625c842e96f7) (w 0x34d607980e70ea1 0x34620d4c0db0351 0xbc449482b5190a 0x9fc5b88105182e))) (q (q (w 0x19fc374840f0972 0x36c5ff871d0e4e 0x21bc3488a4e9a6f 0x2faa69fc4ed020a) (w 0x220406d84b9143e 0x162469f88830c56 0xcd451b87b1043e 0x15d430a881b051e)) (q (w 0x287c18a8bf4943f 0x2d7c2d485b714da 0x1fb250fc6150fea 0xbbc369823b1242) (w 0x6a425c895905e2 0x12dc441423b81b6 0x217c11d88810c56 0x177c10f423b910e)))) (q (q (q (w 0x21ec634890097eb 0x1dfc37488f70b12 0x193c0da87a30f36 0x2fd419a83150476) (w 0x2d7c2d485b714da 0x18541f58a1f03a6 0x221c42f87f5051e 0x8ee40d8b7b1112)) (q (w 0x24b21f5c5b303b9 0xc7c6168be30c4a 0x178c2f489e10b32 0x15d430187f5154e) (w 0x180e3fa8a6c863f 0xc941478bf50669 0x15d418f85bb0c06 0x2dec444823b111e))) (q (q (w 0xf34496423b858a 0x132426d85e30bd6 0x15d418383130b2a 0x206c3fa83391102) (w 0x18ac1848462860f 0xb142ba83071106 0x22245bd823b111a 0x2a0c49f8b168477)) (q (w 0xb1c11d87cc860f 0x220c16288c08477 0xc7e23e84771102 0x186c56184ff19fd) (w 0x22045c185f709a6 0xc7c16285751182 0xb1c11d87cd110a 0x2e8c441431f9112))))) (q (q (q (q (w 0x8ec4428889063e 0x17c44a4423b8306 0x36c63989eb0d26 0x15d627f8bc6863f) (w 0x203a2ddc2ef16e1 0xf640b54603833a 0xc2451b43d982de 0x23245368a86901f)) (q (w 0x30f2133c18304ce 0x301c4eb481b8026 0x73407c81ff0026 0x217e2b586050076) (w 0x1d742a683530b4d 0x23060e688878ad6 0x2cc42e383db1311 0x8ac423494983fe))) (q (q (w 0x1f9a115c8df0a9a 0x2f9a423c36d0586 0xa3440448df905e 0x15c449c890693d7) (w 0x24e45d64571907a 0x2a1e02f85e8943f 0x72c61b45358a6a 0x26f42d3835b0a9a)) (q (w 0x7fc0ed89f70706 0x2a9e4eb855d0ab6 0xbdc25585c10b0d 0x5440ac8af914da) (w 0x12ae02e817285ef 0x19fc39689a5052d 0x161e5fe87a30f3a 0x171a4d2c9c70865)))) (q (q (q (w 0xd6c1c183a30bd6 0x87c61b803f03fe 0x2d543c243a38a96 0x1fcc2d483ed0ace) (w 0x169c61b49c78ad6 0x2cc61e68402962f 0x28625aac0db17fd 0x189633a8625155a)) (q (w 0x26ac4e3c76f138d 0x271a3cfc79d0f3e 0x24845fe49c794aa 0x1ecc3b18880955b) (w 0x32d25e3c81d1132 0x89c0e683830016 0x18145a9875d137a 0xd5c0084be38ad6))) (q (q (w 0x69e0d388b686af 0x33e227ec4fd1a29 0x260416c48b78022 0x295c4b042d9993a) (w 0x2f9e08b87e694af 0x1c425ffc3c717f9 0x34408f849f0f02 0xd3c59a878a823f)) (q (w 0x11a603b846901f6 0x36c38e85cb1559 0x1854276840f16aa 0x135c26380108b97) (w 0x2cd65208158955b 0x22345aac0bd1105 0x31ce6ae8b72985b 0x1f7c0008d371215))))))) (q (q (q (q (q (q (w 0x31c17a81dc996b 0x12d427b4cff868e 0x20fc34881b7097a 0x103c0608c2714c6) (w 0x36c08280011216 0x1f7c65a888f09ef 0x209400e88ad118e 0x53a65ac33d105a)) (q (w 0x6540ac84a18942 0xf442e8841075a 0x6d4176875d0a9a 0x1c9c33f829b0532) (w 0x15ac4ef88b91972 0x4485840f084a 0x209400e827f115a 0x34ec67c4d3f996a))) (q (q (w 0x185c5a64d4786b6 0x30447487771406 0x2d36000890b081e 0x10b41a38cff17c5) (w 0xe1c6098b4d0e3a 0x1a3c5bf870f0726 0x30469f827f1582 0x209400e8d4b111e)) (q (w 0x4207833d105a 0x351a463c8c7115a 0x15ac6038b4d8016 0x109430281dd118e) (w 0x22b4412833d0002 0x231e1d9814e904b 0x32d441289df1171 0x4a46238432904b)))) (q (q (q (w 0x1c2c381869b1286 0x2c58d835d06f6 0xd1c42083ad1a8e 0x6d43ae854d007a) (w 0x1dc473895905da 0x223c212860501b6 0x15ac31681df051e 0x1e1c0bb814e97c7)) (q (w 0x107c10684b905d2 0x16dc17a85991172 0xd1c42083ad1746 0x1d742a6803d119e) (w 0x2f8c17681b50ace 0x36c03b88e712b2 0x10944098605128e 0x7742b5888f104a))) (q (q (w 0x10cc06d89468f0f 0x53a5f1c75d068e 0x34ec0a28a6d0076 0x21740bb834719fe) (w 0x36c03b81290866 0x12e45f18871128e 0x204c5d185b71172 0x77c147888f104a)) (q (w 0x1b6c4ba869903ba 0xfc42eb4be38f0e 0xc40598a9f0f7a 0xeb41d3875d039a) (w 0x2c5c61b83b30b12 0x159c0ff8243049e 0x2f8c4678cd305ce 0x16a43c386d90ede))))) (q (q (q (q (w 0x1814316856b03ba 0x77c147888f084a 0x175e00689ea875b 0x30dc2cf89f50e9a) (w 0x1d360ff82090b86 0x171c58d83831421 0x1d3450f878785ce 0x1094302856b03ba)) (q (w 0x77c1d688d5104a 0x2d443ae43ad851e 0x25cc3a783470cfe 0xcf619e882c8e9b) (w 0x721d6c9e9075a 0x139c16747bd857e 0xeb460a889e859f 0x174c38285ee904b))) (q (q (w 0x15342d489470b12 0xeb41b7856b03ba 0x22e444783ed0ace 0xcf41a388cf104a) (w 0x5dc3488aba867b 0xb7c27283351502 0xba430084ad05c6 0x18145e2820d0c52)) (q (w 0xbd45fa81050ade 0x7742a683530b32 0x1f7c45c8435105a 0xb1c5c189a1058a) (w 0x181419e856f057a 0xeb444f836f1026 0x2f0a17ac85d111e 0xeb444f833d88e6)))) (q (q (q (w 0x2f0a17ac2f5115a 0xeb444f82f50872 0x1064239843c85eb 0xdbc17a875c887b) (w 0xb7c0aa42f5875a 0x83421b81430c02 0xecc26e822705c2 0x286454c875d196e)) (q (w 0x2e7467586250eb2 0x15cc5c6860507d6 0x288a1b7c2f51396 0x18143f98a810b52) (w 0xfae6a28b60875b 0x5dc15f80bd06dd 0x147408d8447090e 0x1144e0836e886f))) (q (q (w 0x46c2238487051e 0x18921b7c7bd0a3a 0xc545ce865d19d6 0x181415f801d182e) (w 0x149c2728573171a 0x1a4434d88ef0e9e 0x10dc1b787af07de 0x111c28e884b090e)) (q (w 0xdbe17a81050236 0xbd41b785731659 0xad45ad829886df 0x41437386db182e) (w 0x56c0ab443784fe 0x24e26e809302b2 0xdba0adc699086d 0xd84229436f858a)))))) (q (q (q (q (q (w 0x185c4bc46258212 0x145c2de46298966 0x131c26b88b68e0b 0xac402480088fbf) (w 0x1e5a004c27f0566 0x1e5e286880905c6 0xa2e311828b01d1 0x8141068c290ab9)) (q (w 0x11ec23b87d29013 0xb1c3e948139786 0x6743ef82f6904b 0x3e467c83830766) (w 0xaf460380130016 0x1814241856b154e 0x6c44ce84250c5a 0x2dfc649897085ef))) (q (q (w 0x250c22e870f035a 0x2fd402f445d8182 0x2a1c29885788907 0x1f7e5e1856b0c0a) (w 0x29b407c88c71a8d 0x301c2db80130016 0x18b40ce87b70fbe 0x3024163899d084a)) (q (w 0xaf465d86050ad6 0x204c4128bc305ee 0xb1c5c187ce85ef 0xbdc3dbc56b104a) (w 0x144c51942f78c0a 0xb1c3e987b7084a 0xbde30282f7034e 0x29c415b47b78f8e)))) (q (q (q (w 0x21423e9c0c10566 0x171c4eb481393be 0x20b652a89d4904b 0x1eda42ec5bf1715) (w 0x158a17bc2f71026 0x204e2df87b78792 0x223e06082f11ac1 0x87a2aac5551431)) (q (w 0x9ee13d80b90b46 0x1dd41a386c31751 0x96c03a85d90522 0xb04099827b0f5a) (w 0x215c40b884b0ace 0x213423d884f081e 0x2c67c83b30902 0x33b44c785a900a6))) (q (q (w 0xbd42b58b5f173a 0x438f8c250972 0x213c425884d07da 0x215c5e1847b0902) (w 0xbdc28e899d0c0a 0x2e4097822280a7 0xb045fa84090326 0x31c1d9854d0756)) (q (w 0xbdc4ce8b5f0b2e 0x4ce02983ff0ade 0x9ee1c383831695 0x88c27280cf1639) (w 0x213c0bf847b0b7a 0x118c42d84b9184a 0xd1c1d582f507de 0x3034425854d149a))))) (q (q (q (q (w 0xa3c2cb80c706ae 0x1eb41c383830ade 0x14c13d884d0266 0x19f417b896d133a) (w 0x309440c82f48267 0x2f02111c00110b6 0x212c111884d0902 0x88e02982f7109e)) (q (w 0x88c3f985b50aa9 0xbdc029856f0266 0x2cc45504053858e 0x1e945a983530306) (w 0x2ffc532858904a6 0x16a43e3851d09da 0x111c5af8c071516 0xfb42e486050ad6))) (q (q (w 0x267402987c30ace 0xe1c3f7413385ee 0x80c14682238d1a 0x2e7415e88c104f7) (w 0x1f1c316813305ea 0x301c005801300a6 0x111c4ce82f716be 0x4ce2e486050ad6)) (q (w 0x58a160c2bd0179 0x10ec21a87e114da 0x32ec69d85b70872 0x1f7409987d9057a) (w 0x2d7c603800b0582 0x1f044ce86050ad6 0xbdc22380530f8e 0x4ce02987cf1786)))) (q (q (q (w 0x111c099842513cd 0x4ce02982f70a3a 0x58e1b385150bb9 0x18145ce85c30f0d) (w 0x24f42a642c18ad6 0xa6c3c281b503ce 0x1c8c33f8a550ede 0x159c1f684330e4e)) (q (w 0xaf41608bf28813 0x1f443e3899d0c56 0x14c5af856b0266 0x93c4f9446385ee) (w 0x117c22d82e71076 0x26743028cd313f6 0xbdc5af856b0a3a 0x2f0c23987c708c6))) (q (q (w 0x11ee02981330fa2 0x2ad419a826f0cc1 0x29b4192818302e6 0x170422f836d0903) (w 0xeac43145558f82 0x155458d800b19f2 0x80c1d88c368aab 0x299c58d86550eaa)) (q (w 0x155422d84570a1a 0x2f0c239847b0b7e 0x4cc3e887c70c0a 0x14c5af856b133a) (w 0x1f1c15e846305ee 0x291c17343b180a6 0x1f7466986150972 0x118e3e787d90b52)))))))) (q (q (q (q (q (q (w 0x167c310801113e9 0xc2440382c10c7e 0x1f1c4ce860508c6 0xbdc5af856b00a6) (w 0x211c1a0401185ea 0x106421e8c9517b6 0x15ac4ce8605175e 0x117c22d8480887b)) (q (w 0x17043e084639636 0x4c07c82a088f7 0x181467c83b308f6 0x1704536856b1786) (w 0xaf4008892f16be 0xfb44ce87c30ace 0xec421e87c70fb2 0x14c3e081330fa2))) (q (q (w 0x2c231447b85ee 0x442e08bc308f6 0x1f0430282bd087a 0xfb409987d10f8e) (w 0x26743e187d90ace 0xbdc0298b5f0ad6 0x21c401e40118762 0x11721d8c15302aa)) (q (w 0x27443d5840d0092 0x1ba43a587e10566 0x1e8c3cd87a10762 0x60c19a83150c9e) (w 0xbd430a84b914da 0x30342d485b70fba 0x1f545af8bf5175a 0x7413f899d0f82)))) (q (q (q (w 0x18ac3e78605057a 0x1f44008856f0f8e 0x12617b80530266 0xec606a80dd111d) (w 0x1eac21ec1d312e1 0x2d5c3a589d10762 0x1e6c3d086e91286 0xcd418a864f0f46)) (q (w 0x16a42db818314da 0xbd430a8b5f17ea 0x1f0c3ea87dd1032 0x1f3c17b899d0f82) (w 0x7409987d10c56 0x1f1c008856f057a 0x24e402484af00a6 0x442b7862b0092))) (q (q (w 0x1f3402981330fa2 0x106c6b2401180a6 0x14e110821e8093 0x2cf2099c5590eb9) (w 0x5c210fc605180e 0x225a17bc09d0652 0x118e17b814f0116 0x11ee5568cc70685)) (q (w 0x2c342e3824f0169 0x16d43ac8c548903 0x15663498a048aab 0x1f4a2eec0170cb1) (w 0x131c2ee462b8f96 0x1772263c4d7198e 0x256c67c46558036 0xd5c3ae4659954e))))) (q (q (q (q (w 0x16ac0c546618396 0x17741d984808317 0x135c4df45dd931e 0x8345b3818502a6) (w 0x30242da85b7180e 0x245415f8b4f0c0a 0x2f0c008811b090e 0x1f7a38fc01d0ad6)) (q (w 0x14d62b586050a6a 0xa942a68c030eb9 0x14d4603871f0016 0x15ac00e8605057e) (w 0x2f0c008811b090e 0x4ce2b581328a6b 0x3a46468ad519a5 0x108c09981c70546))) (q (q (w 0x4c6048659070e 0x18142b582bf180e 0x135415286428e3f 0x1c6a3aac9cf0b3e) (w 0xbf431f85c30c42 0x131431c89ec85fb 0x2d4c15182a505fa 0x2fbc3aa835b0eba)) (q (w 0x301c009800b0e3e 0xafc2b586051812 0x3a406581708547 0x2d4c2bc85330c72) (w 0x1d441ad8289030a 0x157412382450eaa 0x308461e83d113ae 0x121c1518aa71896)))) (q (q (q (w 0xafc5e180110236 0x32e302801d0ad6 0x229c44187630f69 0xcc0598bc70002) (w 0x1d742c483471082 0xf2406581cb0a9a 0x17c51d8c3d048e 0x312c61089d70aba)) (q (w 0x181415f82a3154e 0x46c243856b003a 0x17e29a8bc30022 0x2f0c02f847710a1) (w 0x17c23e885080bf 0x332c2ae405f9786 0xaf402f40cb8ac2 0x197417a405f803a))) (q (q (w 0x103422784e509da 0x41402f86050bf6 0x2aec40b42458022 0x440828b7b0d22) (w 0xa8e03b8816848f 0x13942218d150eb1 0x1d3c5038527095e 0xfb415181270d36)) (q (w 0xa8e00e80f5020a 0x22f422188790eb1 0xbd43f985bf0546 0x9143028b7b19f6) (w 0x3d4307824711d2 0x4408d8447090e 0x7402f851d1786 0x210c67d82f4848b)))))) (q (q (q (q (q (w 0x443078247048a 0x16c2122c05f1786 0x1374046815915f6 0x17c5c289cb1432) (w 0x2db2123c01d01ea 0x31240dd84bb0966 0x2b743bd87430ed2 0x91c17a84ed19f6)) (q (w 0x111c24381050182 0x5dc28e8bc30236 0x1dc0bc87ad10a6 0x91440b856707da) (w 0x91e5bd801100be 0x13ac1af88ed15d1 0x215c2b582468547 0x290449a424796f6))) (q (q (w 0x2d7c60385b70aaa 0x3d430282470ade 0x152442d87eb02ee 0x147408d8447090e) (w 0x17c122801d1786 0x9163de8b7b0022 0x106c14382e904b9 0x16dc2aa8a41041a)) (q (w 0x1ff45a78b5f180e 0x2f0c00e860508e6 0x1932123c56f00be 0x6044bf8129157a) (w 0x23fc2728177019e 0xba423786131066 0x315452085a90c02 0xa1c33680c3002e)))) (q (q (q (w 0x16dc00e8b4f041a 0x121c1b682c316be 0x14745e180110236 0x5e2b7860500be) (w 0x290400b85fb1509 0x8341228247050e 0x2d7c2db801d169e 0xba4066401780be)) (q (w 0x2c6c22c845f0686 0xa1c3368661002e 0x2d3c2b78605041a 0x91c24380c3003a) (w 0x2f0c008811b048a 0x17c5af85b70a3a 0x24441ad875c802f 0x15bc00b800f035e))) (q (q (w 0x4200bc245048e 0x2d7c2d4856711be 0x27ec65340cd80be 0x96c4e087ad0bba) (w 0x2d7c4308849019a 0x121c40b88570ad6 0x7408d86050a92 0x1914008851d1786)) (q (w 0x2c3a0d7c05f16f6 0x12e449186cd0b16 0x95c12c8b2515e6 0x3343cf884d0b52) (w 0x11cc1f6856716be 0x213c42b80770c2a 0x304429881710b6 0x17c5bd80111786))))) (q (q (q (q (w 0x91400b81af835e 0x91e2868d14802f 0x91c45b83890265 0x213c2398b9d0ad6) (w 0x9145af85c11786 0x2e3400e805f16f6 0x2502122c01705ea 0x2e742e08245197e)) (q (w 0x2e345bd805f16be 0xbd440c801705ea 0x5e3de805f002e 0x1952122cb5f00bd) (w 0x6c419389cb0126 0x741268a4101ea 0x91400b85bf0362 0x26240b2822a848f))) (q (q (w 0x96c3d683271382 0x205c42b80cd04a6 0x16fc4c78247122a 0x1ef402f851d003a) (w 0x91400b81b116f6 0x23c408281ae819b 0x5b40bb818112fe 0xf6c1eb82c3039e)) (q (w 0x20ec173872905ca 0x93406682f50656 0x5c18a8605048a 0x15ac5bd80110f7a) (w 0x2eda0d7cc0d019b 0xb943368a191066 0x16dc1958a41050e 0x12dc4278b5f0186)))) (q (q (q (w 0x5dc3f5868b10b6 0xc5402f801d0c0a 0x3132115c2f50022 0x2864374869b0726) (w 0x193c143866d0f46 0x16a4195886d1776 0x30c5af8615109a 0x1a2c427885b08e6)) (q (w 0x74060860510a6 0x4418a805f1786 0x3340d7822b05ea 0x20aa122cb7b002e) (w 0x1f5c2a486911576 0x41427684b7090e 0xbd41158245088e 0xc543de80cd035e))) (q (q (w 0x74008811b002e 0x2dec02f851d1786 0x17e11d884a802f 0x2b6a00bc0170e49) (w 0x11cc44140cd8b56 0x18c4103864e835f 0x185406087930f42 0x1c74490897515e6)) (w 0x8342e082f4840f 0x8ae2d482d515e6 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16979255381),(1,999903581216817175),(2,32039854985043496312889349),(4,93694924242954495826526229),(8,2039832),(11,2039860),(13,119860593524883),(14,1474612),(16,1261025489527685125),(18,13023815693936053395461),(19,34714098371530974360876913147404806476809793323014),(22,66498889919009148279898245),(26,990895282853200005),(30,127557577244821),(34,1139509671972495385),(36,120411020501140),(41,1044934081476141224),(47,16711024712),(50,10330568516987066195975),(53,10330559509787341668357),(56,89464680084040120937947153),(65,92369178460297),(66,131956429430928),(73,7859236318339858276500),(75,1253416),(80,135254292947087),(82,1148531716178313370),(83,549707644132965457773498335366),(88,8301732974134400450693),(93,155037179535383),(94,139100301754455),(95,66196658585731818587316356),(96,67),(97,16174997711),(99,16174915780),(100,12081062043),(101,628947897750361592996799234208),(102,2576175538829833561149505236582446),(111,38388006882171852031696969),(112,122060555886739),(116,137455665299634),(123,140204712763580),(127,1012719580152844817852717539348),(129,8376949636931509700628817631166468),(133,111225344837124888237309997),(134,136349710737540),(135,1108018015054979238),(137,972895731106128007),(143,1182071540036068061029989426087454395779424265),(153,16711786660),(157,9408884414971546771618),(158,1130522268155822230),(159,155037515333659),(165,58337681410423267391578253),(173,695760387853865023132513017876),(174,1004423675800354956),(177,136903627808975),(197,314470925711982435748956061728),(199,1085491220154384529),(207,7674768869354546274440),(210,421967749017640905964050751747907429482500),(211,138555176222816),(212,4612122914324513988633),(213,139104999923900),(214,3252323),(215,1121515618521759816),(216,1966243),(217,1121528263107526822),(221,111225787599515054718165033),(222,1315111018065862660),(230,810742502202318980),(234,11438305411480844156934),(238,16712056958),(242,544748025146299169944265392260),(249,11879637126),(254,1806001728584532012),(256,240188176051521727687334985745),(258,102266125492391),(259,844313494799597097622094692430),(261,136902553690209),(262,102266259734690),(264,732948758678933967724783665156),(266,61146779990770191806619566153929130000),(269,11363685274753373192237),(271,9408961001456798072966),(273,347129391470790600459176330420753024475268),(276,67103500285672163697148052),(277,14094434000024496259131),(278,51509734987502575367690101888523583492),(281,13577312602188096593959),(282,170427591024662),(285,136902150586440),(286,1720444885033271343),(287,8892402629996120277173),(293,999917878961578119),(305,12618144964598743687187),(307,8892321541560777064596),(308,8892267488468502978700),(317,2843683974928716598961572498784290779102765188),(320,1387177408666705956),(325,1139547609016787091),(326,102266662445202),(328,257519336601526065335468851208),(336,990898033511268492),(337,31435650370187261385031688),(352,626472924366187062018734194856),(353,1108013064970895511),(356,136352395419820),(359,1540284404982276118),(363,490926998093725742),(364,66498779238544705485586545),(365,1878070867628875802),(366,1076480171736342663),(368,623994324093756124721187127444),(372,135254024609947),(373,9335065932723589333078),(377,4685950410921437724716),(378,17047691390),(379,9408839372927153684625),(383,1540300897656692758),(385,139101174472756),(387,37783433282871452972195881),(390,32039670540121858879045636),(391,16980090932),(393,1139543209829343394),(398,7121240438656440869006),(399,309514329408655926586499080214),(401,1720444882952806462),(408,103367843486942514576433177),(411,9076798002144061571207),(412,75258842387325045889638425),(413,119998505593084561550655492),(414,16711868629),(415,3652860698394811244615),(416,887298196832829572),(418,950348591616016516),(423,240188780329932554224498057238),(424,1459212463857246212),(426,8302007727800557142149),(427,119860593467525),(429,116561924366468),(433,16711491656),(434,1468220762757849094),(436,999917878962151559),(439,9187239726320125141017),(444,8892253978219376681096),(448,15053020595190753755202),(450,123709353918617),(454,594278926303732231058777817224),(455,1540298698364862486),(456,123709890871459),(458,812186592599899355134134648836),(460,114860939934234693262360653),(464,128452353245149422426816524),(465,628945781982603308206715633829),(466,1013428677844246688),(470,41376927167640647444654555806770528281),(472,309517049491786097645614063637),(473,16711786637),(476,8701468188776658409987367395074069),(480,15237582624165011775561),(481,13577312602189103489072),(482,1842030525603495980),(483,14130714927699797540944),(485,8892402629996657107120),(487,7637744768020833730696),(492,932349587209011350),(498,9335137989766461898914),(501,465523892125557326400481637227177852452868),(505,1085487371259592909),(514,29319845686869884097708052),(516,2587040268938253112184435825115929184225796116),(517,9334921800490868293777),(529,981902380739747986),(539,1059714759403766823952855539732),(542,6896281736338326593710251554693140),(550,539068416266718458408634578121970246172713),(554,1013431976446238865),(558,69288544883578605590082341757960757254),(560,999903581619536019),(561,5172564151134810639861969258184849),(563,999917878962077846),(564,334873742567327671813788356026367459196953),(565,986405427121127564),(566,3121521),(573,8302030241950000758918),(576,628946084324630586615332479116),(577,9076883579330725552296),(587,38387564205347329960124464),(588,16980336821),(590,837764099563708551),(591,14647043593583743614985),(592,5111721884058794669231065699352716),(594,140203907530945),(596,9150274191577006022788),(597,8191250689517230866567),(600,67102504206532578171371670),(603,4686035998007800348697),(608,307041169708493863709275947074),(609,1013430327178862752),(611,131956496638158),(634,56494339993990114379708428226505752596),(635,262472305758287684308327276569),(636,311992929939422362203222278210),(638,140202833830078),(643,9408852910117939150934),(649,16711950551),(672,3309667),(673,1139547610023633084),(676,16980287669),(682,9187564047623823990919),(683,105564391800885),(684,15348082922628854259732),(696,1139543211104346274),(698,137454054760658),(700,9187550529128494710944),(705,1878219305859563570),(706,4575283464424686731308),(707,2576175537922622588514282166984740),(711,188022797295635),(712,33853944816841031409844268),(713,1648386740299874350),(717,74961518311344329976971412),(722,1139547059462348926),(723,1135039063399170220),(727,115465919361883271978532942),(732,9076798001589942640711),(733,1387177408666705940),(734,999917878961782916),(738,9076770979992178516051),(739,1144046262788145326),(741,314474553079750604642761220121),(746,7708226811039982178460666365280301),(747,76473634875116088777408645),(752,1108005919353659542),(754,140203907621083),(755,8892393607403165769904),(759,99136086532888357612363801),(761,1927607717301207090),(769,1013431976446304449),(781,1013431976714764481),(782,12618969110135473250311),(786,1540282755446284295),(788,4612122919274396909628),(789,8052884167513039563330267912544260),(797,9335043388883439091857),(798,76471679389618445088997536),(803,999903581216841870),(804,2576128492271751832375075084115988),(808,812187197062818173496804843588),(809,123324527485173324740878398),(810,131956026753228),(811,122609976647877),(812,623996137593220066399510692008),(813,75264709114048255161172136),(815,140203706269886),(818,334876398812232055854296407450023989788692),(819,1751936540138848260),(820,1769950938648330244),(821,1787965337157812228),(822,1108005919286321330),(823,124824616366432827151122451),(824,1823994134176776196),(825,1842008532686258180),(826,1148555905367113890),(827,15385147558008749203476),(828,1148557006153949346),(829,29319845686869884097691656),(830,16711360564),(831,3547445),(832,972894631594008597),(833,29319919527919614859411478),(834,3514641),(835,3210116313280722411545),(836,1769972931565568044),(838,77078097874994297608487047),(839,14647097636781151133702),(842,2892057),(844,3514649),(845,3547417),(846,3318043),(847,3350811),(852,3318049),(853,3350817),(854,117277168079803543099482116),(855,3252517),(858,3252519),(859,19948973304261589440970756),(862,106691873013548586677510161),(863,3481897),(865,3547433),(866,14352044320389790793794),(867,14499618272979467206722),(868,1783483730447679532),(869,14794766178158820032578),(870,1819512527466643500),(871,1148541612990840974),(872,41875083675052245073449614340533616776),(874,29319919505397767626555414),(875,10330613552982870114321),(878,4612100396326377136148),(879,279796514062316369574277357590),(881,3137847),(884,3547447),(885,14942340130748496445506),(886,810742502202318983),(888,7748727289704192736085293844979734),(890,3252549),(892,3187015),(894,8458787380070754572410583509385266),(895,77078356178955873983930530),(898,1148536666665009284),(899,10330415389651463372805),(900,127557644353669),(902,12544222866021097775177),(903,3342435),(904,14610298737421724516418),(905,139102986657980),(906,1878068121400131634),(907,1896082519909613618),(908,1945622115810689074),(909,9335034403677772824780),(912,67102504229050576308150414),(916,9372054006909751378086),(918,3449175),(920,3514711),(922,105562915258500),(925,911223011752229737491532685329),(927,16710697000),(928,1135039063063666884),(933,3514721),(934,58657235874188898209337768841908002836),(936,131951194325124),(937,981902380337037398),(939,1008886589873487968),(940,119861063303365),(942,16711712932),(944,1747442840008957956),(945,4169450589554852831249),(951,3481969),(952,136354073264332),(955,1860053722890649650),(956,262470492295739760873408970758),(957,4686035996358532907030),(958,25692699261630871540932613),(959,16175169700),(960,3579060206902842753046),(961,14094442984683359690814),(962,99136086640987943144554504),(963,42208120924939846533485724726356983976),(965,257515709381291294091886379016),(966,626464157919780223449618972817),(971,77078356174465468764709051),(972,869296994543485073),(975,115763834215609539940917256),(979,139104395829441),(981,12987079838376689000521),(983,10330613570575056158737),(987,1108016364244295846),(990,16711491636),(991,9372081031804574122139),(994,14429790343),(996,9076798003793396162710),(997,1787965337627713540),(1001,93695662009124756369096708),(1003,1860038328989499417),(1007,9187564047074537947296),(1008,9372081031804574138523),(1009,1396163716596441095),(1010,138554573168781),(1011,972895731106103431),(1012,1148550409084174481),(1014,1720444883154198590),(1015,616560033880529203825315479684),(1016,8276094665860639745236720230613024),(1019,1139529467276435661),(1021,1148555360644817089),(1023,1013422626436186257),(1025,139104395944149),(1026,1126006022332702901),(1028,609136623888908251218102730888),(1029,7674710322558450933896),(1031,1139543209829449873),(1033,1148553158937141414),(1034,7674638256168252833927),(1036,140204444622945),(1037,9187491977934352736403),(1042,76775866424604685436829864),(1046,15680241409547749892113),(1047,111532593806412745365856281),(1048,8117436684477937098892),(1049,923346238124064922),(1050,990910129816895621),(1051,9408979023552426246306),(1052,8117526774611486359576),(1053,1144046262788145343),(1054,16979959977),(1055,27808503967451399732797460),(1056,14228693133),(1057,1148554810352271457),(1058,14499438108649850052614),(1059,74357498168445626582630535),(1060,16980336855),(1066,12987079838376689066064),(1070,140202833731774),(1071,616558824917698987116438159509),(1072,14429888659),(1074,1116998822943662096),(1075,13577871053491303743536),(1076,139104395993269),(1077,1261089810957910024),(1079,1860038328989302806),(1081,1396277518532935699),(1083,136349240836228),(1084,140204243116222),(1085,170428463259667),(1086,1139543211171651746),(1087,12987079838376621940768),(1091,9298280541412520198308),(1095,309517048606306346713332465668),(1099,1148517422460141730),(1102,138552828133500),(1105,1860034479557951510),(1106,257520848090887012944982867976),(1112,1008926177124515936),(1120,623997044287499190284089360516),(1122,117661570228367),(1124,1085473625552068770),(1131,1139548160517644476),(1132,15975348768584749072392),(1133,1720444885033271358),(1134,1540282755446382614),(1136,114860497212371975625351241),(1137,108313439240333),(1138,11363577188362718978073),(1139,1387155418501259289),(1140,3383639),(1141,2810185),(1143,3383607),(1145,2287634973514098982932),(1146,1396185707030372393),(1147,3416445),(1148,1589839396126556220),(1149,37783433354953239219109968),(1150,135255500382247),(1152,51510160965148391581751650419803832326),(1153,113260906021007),(1154,3210102802481370415129),(1155,139105000104156),(1156,1139547611097374817),(1157,138546787311701),(1158,1589840493758890006),(1159,1544804497485185046),(1160,15570935971),(1161,1540282755446104086),(1163,1130524467246309524),(1164,170428463489046),(1165,140204713017564),(1166,1531274456680013844),(1167,1148536666665402521),(1168,3383679),(1169,309521886228302930912586989648),(1170,3137889),(1171,2072739),(1172,38386973855493776128262164),(1173,106115691282594),(1174,119860593524808),(1175,1148557007965921442),(1176,4132570614954423861292),(1177,16644317280),(1178,986405429000274068),(1179,9408807865324162777241),(1180,139104395960532),(1181,8191327264454925795460),(1183,3121461),(1184,139102986289314),(1185,3416405),(1186,29319919527918515348176916),(1188,76775645059141412754555025),(1189,93098061391700600899706884),(1190,3449173),(1191,115465033918161135642271766),(1192,139104999932085),(1193,8892402604704735289479),(1194,855768601864618126),(1195,8302034716959037333646),(1196,1387155418031357977),(1198,139104395952316),(1199,1855536379099480096),(1200,262470492037476332793191841836),(1201,1108016365787857102),(1202,140204712845505),(1203,1139529467276443796),(1204,1391681012522254396),(1205,3416373),(1207,1076474123281236118),(1208,841831266642862133021270769670),(1210,3514709),(1211,123709488152729),(1213,9335052421375286984858),(1214,72544109425494189019381894),(1216,990909028627644563),(1217,115465033918152339079282710),(1218,139103791587492),(1219,95668787273862),(1220,7674638263316085088398),(1221,15237573608719688327227),(1222,15570968781),(1223,1080991468951838926),(1224,2531625),(1225,42207532655818064223487422742362464392),(1226,628941247698974383220416757902),(1227,1711436586065436741),(1228,11474919739129234145340),(1229,129756130877573),(1231,277332120402534598015944507438),(1233,14093884498192760496175),(1234,1481734860644581396),(1235,15839592485),(1236,3137879),(1237,3449161),(1238,9076798001594171441302),(1239,130870057224840103577550873),(1240,112713096667309),(1241,210560637878310),(1242,4686022485557972975654),(1243,999903580948422798),(1244,15570149445),(1245,262470492258846274375257702404),(1246,1135039063063625924),(1248,1318928),(1249,37783433305410893599178784),(1250,169328817643556),(1251,128457555321563146275332104),(1252,1044930232648515720),(1253,17114554581),(1254,9408979024651333779644),(1256,170428463489062),(1257,139100905914530),(1258,12101573059248096878609),(1259,1108016365787529384),(1260,314474552489432276285918773270),(1261,2810167),(1262,1148557009845215445),(1264,1085498367650930864),(1265,1139545960353513650),(1266,120960776315013),(1271,999903583431557270),(1272,15385629500343012704276),(1274,76473118334750779801665668),(1275,117661570228358),(1276,12544200349122673680409),(1277,8265118742703144231064),(1278,37783433354950489835978772),(1279,869291495843684413),(1280,14020088513050473570349),(1281,1540282755446382662),(1282,10330568534579856220180),(1283,12987016787981905764384),(1284,136354408882380),(1285,3210012724991264759828),(1286,136903560339542),(1287,10810300992229699100713),(1289,3468379744108309430294),(1290,3468379737511440990233),(1291,999903581149773966),(1292,119860593524928),(1293,136903426121812),(1294,1860038328989687878),(1295,1139547611097366696),(1296,3514697),(1298,12987016787982039588881),(1299,999919526551486606),(1300,3121493),(1301,70123748632721698671206420),(1302,1720480069539807342),(1303,99136086640987943144570948),(1304,131953543258246),(1306,99136086609449551411879944),(1307,1085473625820594321),(1308,2213847997219260776468),(1310,15200680126069894455316),(1311,869298093920936096),(1312,103915996954786),(1313,257519941138213837897147269128),(1314,15385147560759206117436),(1316,139103791972525),(1317,89464679944432381115809817),(1319,10330613578272711319569),(1320,127557107556516),(1321,99136086640974748803276808),(1322,3481929),(1323,95043827675928402801898306081223493289915441576509481),(1324,26296350424617603303677960),(1325,8707709976289488437393),(1326,1540282755445891091),(1327,990895282383364229),(1328,262470492369558262365773406226),(1329,26296830039966268799524884),(1330,314474553079809160784370073648),(1331,16711729318),(1332,8117414164280642797713),(1333,12581147876616525348872),(1334,106115557081250),(1335,1148555359034204353),(1337,990899681772175508),(1338,1148524020469465248),(1339,7121298993149788831904),(1340,999919526551429270),(1341,8892344072205848141984),(1342,135255902707751),(1343,135251071197255),(1344,15238118617942080544793),(1345,11363757328498919055401),(1348,139105000104124),(1349,135255500595335),(1350,855771900198109279),(1351,309521886228293921512698118192),(1352,314474553079800153584981114928),(1353,136349105725449),(1354,1148538314254655638),(1355,140204511576239),(1356,1062977070039736526),(1357,132505581174950),(1358,8191286718313780134033),(1361,8117414159882596286597),(1362,8781650092566125265041),(1363,623996137593247097893013848232),(1364,8855391997672062066729),(1365,102761830983071316857487369),(1367,139104865665236),(1368,1720444885033402430),(1369,9408947495606255362210),(1370,9408947485157673500834),(1371,6494033124651959435400),(1372,257515709381291294091886362632),(1373,10330505466592283009046),(1375,12987070831176964505632),(1376,3210102804130436554759),(1377,1013430876934627488),(1378,1711436584052031547),(1379,1117014218254229710),(1380,136353871487108),(1381,945897415875457571913424764975),(1382,519972560685200637016364630313066043916332),(1383,140200686092464),(1384,1085491220154261664),(1385,122609976475774),(1387,544751954929962657785800917128),(1388,1148550411701584048),(1389,309519165997544756919495245870),(1390,38387564205347329960124424),(1391,93700827863105372330450994),(1392,210015244501051),(1393,140203907596478),(1394,990910129817288852),(1395,99135754491495030974652441),(1396,99135754568063921825587208),(1397,1108016365787816143),(1398,15680200863405396246536),(1399,990910129817288885),(1400,106115691421858),(1401,210015244632123),(1402,8892262985418631422092),(1403,132505581248657),(1404,9224480040025081675931),(1406,76473450268042321884119185),(1407,1531292598890307652),(1408,139104865722574),(1409,2576128491667288936085707345477676),(1410,136354543165644),(1411,66800715491499987898056844),(1412,111225344864159680141066285),(1413,1044950026273980580),(1414,1144046262788145329),(1415,122408425186410819356295234),(1416,119688342092277903713206338),(1417,8302025742199201210521),(1418,29319919473846178935898120),(1420,986391683225780364),(1421,1108013064970895494),(1423,13023869716791220813832),(1424,140203303559375),(1425,38387896273767753061204000),(1426,1720444885033402462),(1427,8117490733720645304465),(1428,7674638264415596716172),(1429,6493974569610130817159),(1431,1589840495839526974),(1433,1013408883480469656),(1434,66497598583874693809471628),(1435,8191286718314249896081),(1436,1071984268488786054),(1437,1117012568382750917),(1438,140204444598504),(1439,12987016787982040137801),(1440,12986944728737324933137),(1441,67102983767830900373586054),(1442,140204712902863),(1443,1148550409084084386),(1444,1540298698834763798),(1446,623997043992346794699785568391),(1447,16174719149),(1449,16712040644),(1450,1139528365549748296),(1452,135253823185031),(1454,140204712829121),(1455,16712056929),(1456,465523892125557326400555437718122614956036),(1457,99136086640974748669124625),(1458,65287897906426778783719557),(1460,4612122917624860639254),(1461,1531276106215890964),(1462,314468809833471633322033012780),(1463,9298226489421435977940),(1464,169328817643540),(1465,990910679573217413),(1466,140204712886465),(1467,1108007568553951367),(1468,1950087779065298964),(1469,16711688244),(1470,544756488549360165234882478216),(1472,1148539962515521686),(1473,1121531562716569813),(1475,8301967182757513920662),(1476,9408947495605785600162),(1478,17114800291),(1479,1544801748974714930),(1480,1044956623343747236),(1481,14295572613),(1482,135256105148614),(1483,1112510068535361684),(1484,140203706294462),(1485,140204712665261),(1486,17114800335),(1487,1139548159443837116),(1488,76775866424604686577877127),(1489,136905372737751),(1490,9076770979996205965462),(1491,1855516035382657044),(1493,15348159470078624301064),(1495,119311306506264),(1496,257517825333530544712202788872),(1497,1108003719927685270),(1498,8191250689517230932103),(1500,1044953875235881167),(1502,136905708413144),(1503,140202632405182),(1504,16712081624),(1505,2040024),(1506,136905372328033),(1508,1013431976714698945),(1509,136349710721158),(1510,139103322177751),(1511,9408920463559774961814),(1512,136902486597797),(1513,8302025731202339782804),(1514,1148541614803255489),(1515,9187564022333109977185),(1516,1855516035382657060),(1517,120960776315027),(1518,1013428677710069908),(1519,15385147558008279416877),(1520,1787976885251268612),(1522,13577884560991651110985),(1523,118761685926023),(1524,15089733919008555704326),(1525,10330613552982870097937),(1526,1130524467044843668),(1528,9150670551779957735584),(1530,8892407131394375295144),(1531,1080977173958058118),(1532,1117016417411662028),(1533,1531274456545263635),(1534,14093884498193632993367),(1535,2576175538829796663165456852115536),(1536,262472305979671137239970709570),(1538,8892402627794479399046),(1539,9076874572133752438918),(1540,135255501226147),(1541,1067459227310989472),(1542,17114800369),(1543,129756667748485),(1544,4686035994709265653833),(1545,119687567288493311217205314),(1546,16711950549),(1547,1396163717401845785),(1548,1062977069637009605),(1549,3023159),(1550,135255904026663),(1551,8276168942867422884366883184279618),(1552,135255904026759),(1553,138555176222760),(1554,4686035998007800537161),(1555,84627943648308485461057558),(1557,75264709114047703861739657),(1558,963869286505349192),(1559,140204511707326),(1560,1860038328989302809),(1561,1711436584253612092),(1562,103374594950228147397926934),(1563,1062977067489263784),(1564,139104395993281),(1565,123622995615123215392964633),(1566,9187491977934352736390),(1567,1472713363241877508),(1568,1319612968828518444),(1569,1711436585126027349),(1570,89464347903039054343864345),(1572,106390158108042179981795401),(1573,16712057030),(1575,4612100396326377136153),(1576,15238132071016803524633),(1577,66498890031614532596695173),(1579,99139259480959275338375193),(1580,10330559500991047294984),(1581,161084896190480),(1582,262472305868936625203332784144),(1583,99135754491495030840434713),(1584,262463237744544753136515039236),(1585,2576170584953281332432423753203756),(1586,12544348973408069525572),(1587,8117549295912521187534),(1588,1711436585125765173),(1589,99135754491495030840303621),(1590,16711491691),(1591,32038674249289998237229062),(1592,12101532538946816909380),(1593,972894631594934405),(1594,139104060448961),(1595,8117454704923626340485),(1596,4575269945379467411500),(1597,111225344837124888371527727),(1598,8302021240249244057760),(1599,111225344864155832655675433),(1600,8117414164280642846865),(1601,7305658334849832984711),(1602,227056332455986),(1603,66498041382293656504058001),(1604,445892648201404420),(1605,7305658333200229924999),(1606,1148555909729190050),(1607,1589788262325731348),(1608,14610330271413866733609),(1609,119688268305299409180672066),(1611,16175169732),(1612,1459217412196442116),(1613,1860055372158091323),(1614,8117526762517664243845),(1615,1639371844329504829),(1616,99136086609449551411879953),(1617,1860204907350081586),(1618,1135026966690889852),(1620,65969227100266819955268136196873854997),(1621,135802438254779),(1622,477435990219538476),(1623,1139547059999383758),(1624,1062184593451192374615928389652),(1625,1540278906820042759),(1628,12544348973407935283220),(1629,140204444623062),(1630,8781695131860866482310),(1632,954842291477094409),(1633,15089819494548301324294),(1634,14093884496544566591535),(1636,139103322087617),(1637,628947897750393118194191098016),(1638,1121513966302183558),(1639,9335119974269850337366),(1640,812122821762973230237036380165),(1641,628949711360487977020007432360),(1642,111229993457173206344794153),(1643,7969714099905612619909),(1644,136354543149262),(1645,74962293160178114966855832),(1646,1117016417277452433),(1647,1261048029516038151),(1648,1013430876934693024),(1649,140204377366732),(1650,1139534415212847257),(1651,1044931881915957381),(1652,770030744179842629739735072788),(1654,9076843037040219324550),(1655,2576175538829722858170914072797232),(1656,14093884496541143916583),(1657,1927609368179474524),(1658,7231902889799566033029),(1659,68010121106633660036661453),(1660,9298240004617760505988),(1661,15238055509823138226201),(1662,103669226315049890379669511),(1664,1148554259522642124),(1665,999917878962077875),(1666,33615953909756117758072579331456417519918586576900),(1667,1148557009710866625),(1668,262469585601321000657611857940),(1669,1148549310981922950),(1670,136349844816004),(1671,1400689311288639550),(1672,136904231428192),(1673,76171182140351090248646804),(1674,140202632503486),(1675,2535563671855448907461402672087084),(1676,4649056922774018555943),(1677,51510140682745134901314672666249207830),(1678,1301598570319036460),(1679,12987016787981905371153),(1680,1148539963320828054),(1681,1148554259522584769),(1682,76775054650753708889211015),(1683,7121289985950399873184),(1684,837764099563724943),(1685,1873567272162541630),(1686,136347025940561),(1687,1117024113858846924),(1688,66498041305732462838710412),(1689,7707939643711728517207082341998714),(1690,131955690741894),(1691,4612122915425703338009),(1692,4575269946479180365861),(1693,9187564023981773488260),(1694,32039744336098754963087385),(1696,14020088513048997437500),(1697,14942245541958624911366),(1699,623997043992346794699785568388),(1700,9372054006909751640262),(1703,8302025743299115630788),(1704,12987070831177568526416),(1705,9298280541411916415145),(1706,12987070831176427577376),(1709,10330505465492771381255),(1711,7637821338010592051336),(1715,42207532655818064186526375102639046791),(1717,172884213875458018691234231915361341915180)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2596218 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bfc24d80f70ca9 0x15ac32d892f0cf2 0x172430f8b8d0c0a 0x16fc6168017051e) (w 0x46c147862d16be 0x91617a80170022 0x3dc31f849b0ca9 0xd8c12242478c3e)) (q (w 0x91440c8888848b 0xa3c5aa424585ea 0x976008811b002e 0x91412e84771109) (w 0x9762e4805e848b 0x24b4152c5d713e9 0x7fc1048c370b3e 0x15ac5af87870582))) (q (q (w 0xb1400b828f0c0a 0xa3c02281af1096 0x191400b80110236 0x11dc442824504ba) (w 0xad418a8002835f 0x30b2001c27f13a2 0x4408d862d035e 0x141a0d7c017051e)) (q (w 0x1ff448d88370b3e 0xb7c40d828c848b 0x241c31f80e91a92 0xf5c38d86210946) (w 0x9142b5852f0af2 0x5c1478045090e 0x97630280110236 0x308402c883b02e9)))) (q (q (q (w 0x2be46a48c3d00ba 0x15ac38d8621120e 0xa3c0228487048a 0x1814008811b002e) (w 0x3074001417584ba 0xa122c3d507a6 0x299c2ad81cf07b6 0x239c36988ef048a)) (q (w 0x181457c863f05da 0xa3c02288910ad6 0xaf6008811b002e 0x15742bc81d71665) (w 0xaf4311820d0b86 0x29243fe825d02ea 0xa3c02284870ad6 0x1814008811b002e))) (q (q (w 0x167c5068c3682eb 0x1142b58a4902ea 0x4408d8017051e 0x15ac60c8b5282eb) (w 0x156c0f882c084bb 0x1b4c477824514ce 0x15ac30281b512b2 0x5c14780451122)) (q (w 0xf62122c0110236 0x464074828d05c6 0xd6c006800b0846 0x18e457c82450eba) (w 0x24e4175852b04ba 0x5d426284d50a66 0xa3c0228605090e 0x466008811b002e))))) (q (q (q (q (w 0x299c0f886ed130d 0x16840bac3d30b86 0x136c5a9875d0ea6 0x22845af84390992) (w 0xa3c022811908fa 0x916008811b002e 0x5d600b828f02e9 0xaf60058b9319d9)) (q (w 0x91c2cf82df0d19 0x8342e3891b106e 0xafe2b58a490c0a 0x2a6216ac41b13c5) (w 0x82414682d5199e 0x7c46668013057e 0x29240ba82bd039a 0xa3c02287fd0c0a))) (q (q (w 0x15ac008811b002e 0x11f4450890916be 0x5c14780450232 0xafe12280110236) (w 0x76452a85ef103d 0xa2c00183410dca 0x299c10681cf05d2 0xf5c1e983db0b86)) (q (w 0xfb45af87fd0c0a 0x22840d78909114e 0x5c147804508fa 0x261438480110236) (w 0x1d7421a83470ad6 0x18fa001c119057e 0x4c427828d05f2 0xa3c022860519da)))) (q (q (q (w 0x15ac008811b002e 0xb7c12385c685cb 0x30ac40442478412 0x25ec1728247040a) (w 0x1d4c31082d50192 0x1d744c284350006 0x242412282bf0266 0x46423e88a116be)) (q (w 0x11430287fd0ad6 0x4408d8017051e 0x116c4db87508007 0x138432a40c988be) (w 0x15c450f4119899a 0x916493800308e6 0x35241278ce70191 0x83459c8b0d1076))) (q (q (w 0x20f43e2813b040a 0x914493856b0c0a 0xa9432a40c98006 0x7fc48d8824840b) (w 0x167c5a98c370756 0xa3c30280c9040a 0x15ac0018473002e 0x1e5c32a40c9848a)) (q (w 0x30dc4eb859f0b8e 0x15ac00b828f0c0a 0x12b2102c2090406 0xba46a4845b0232) (w 0x15ac302841f0f2e 0xc12280c90c46 0xd04210828a8413 0x167c0998b530386)))))) (q (q (q (q (q (w 0x8143e282090caa 0x91449380030192 0x274c0a181568193 0x16844938249041a) (w 0x210401e838304ba 0x10843a881c30eba 0x156c1608a670f8a 0x4408d847713f6)) (q (w 0xc239856b0c0a 0x9140648017051e 0x36c1f6820082af 0x80642688570f5a) (w 0x55c25781f30166 0xd1c420803310a2 0x10843a881c30eba 0xb141ed83cd14ce))) (q (q (w 0x27ec2ad82c10f8a 0x1814008811b08ee 0x11cc12281af0ad6 0xc0648017051e) (w 0x36c0c08cc08167 0x5dc34c8123024e 0x3ec15a81710dce 0xba4074846f05c6)) (q (w 0xf6c10686230166 0x16840e7824907ae 0x27ec12e8a670ab6 0x15ac49380c90706) (w 0x5c13f811b0c0a 0xc23984770022 0x1b9c34c81248007 0xe0018bc28167)))) (q (q (q (w 0x73c63782310e51 0x23bc56f8a808193 0x9fc34388e70da6 0x55e18e80b681d3) (w 0x31ca0d7c5ab16d9 0x58e20c847302c6 0x116c41d87e102dd 0x334c4fd845908be)) (q (w 0x8260298334840b 0x145c1928ab514da 0x60c16282050b82 0xa3c008811b0c0a) (w 0x15ac0018811002e 0xcf45e1851d0b92 0xe8c3bf424596be 0x60c19a892b0b32))) (q (q (w 0x16dc1628a6d17ea 0xa3c12288cd181a 0xc19e8811002e 0xc42d8b5f0ad6) (w 0x8844058200848b 0x169c1a3800d0066 0x446a98cf904ba 0x15ac4258003002e)) (q (w 0x5dc08a8d20801b 0x6fc18f8751041a 0x3409981b50386 0x1fac25c84250f8a) (w 0x2e744c78b5f0b82 0x44569851d0ad6 0x1a4a019c645002e 0x1024613834713e2))))) (q (q (q (q (w 0x323c55f420181b6 0x91e4c784808443 0x6fc67c81750766 0xbd430a8a2b0386) (w 0x5dc0bc80330f5a 0x9fc10088170442 0x36c212851d0006 0x2d7c2d4856b0972)) (q (w 0x4442583ed0b92 0x145c6904033802e 0xecc0df84810276 0x1eb43f5800d0266) (w 0x25bc4c7801102f2 0x14742b58b5f02ee 0x109414786050cb6 0x362e4856b002e))) (q (q (w 0x3ec006874d157d 0x12e406d83ed0066 0x3600b80111096 0x1eac24a834916d9) (w 0x2c943278cb90866 0x1b6c49089750e96 0x28ac0da829b0da6 0x215c60682f50c2a)) (q (w 0x16a40d482f1001a 0x9fc060856b16be 0x214c42584b901b6 0x3612280170022) (w 0x2fc5ed84dd1431 0x2ee416587c50e6a 0x11cc20c81630ad6 0x4408d884d0fd6)))) (q (q (q (w 0x360068017051e 0x2fc5ed84dd0035 0xce34a8d1e8037 0x1cc4e040bf97d6) (w 0x19d209dc1770252 0x1fec1928a6d0412 0x15ac00b828f0b82 0xe8c2a641758306)) (q (w 0x8062b58017051e 0x1664536892b146d 0xd9c12342098b6e 0x18141048cd30fca) (w 0x8040c1856b0006 0x20bc2e9420982ea 0x4444c8aa90ace 0x16645368d26848f))) (q (q (w 0x91c24182498b6e 0x162410487b307de 0x18140c181750402 0x15ac28e8017051e) (w 0x1fe40ef8b5f0b52 0x2de43ca4247867a 0x16245158631036a 0x9fc17a82010c2a)) (q (w 0x4406d8b5f0ad6 0x5d212ec4b9002e 0x77c123825d171a 0x91e5af833d048a) (w 0x2d7c145c2c502e9 0xb1412e42a58362 0xcf412282a5057f 0xb06162881c854b))))))) (q (q (q (q (q (q (w 0xa96123833d054a 0x3034162825d1039 0xcf41228247054a 0xa2c15f8880848f) (w 0xcf45af82470fea 0x2212006c245001a 0x8244eb42458a26 0x18140b78b430642)) (q (w 0x5d459e42098ad6 0x322438c41758ad6 0x177c12442478efa 0x46c3028201040a) (w 0xc00b828f0022 0x8160ba8bc30ad6 0x30841b3845b0411 0x10343f082051896))) (q (q (w 0x5d417a8615048e 0x4ec07d80fd0202 0x1b6c33f8699184e 0x9fc14780c10c0a) (w 0x15ac2128003034e 0xb145e188211002 0x5c00880db048a 0x5d60c18b188277)) (q (w 0x2c58d83671162 0x1d7409988411a8e 0x239c0da82ed007a 0xa3c302813b12b2) (w 0x5c00884250006 0xf628982c50ad6 0x211c5dc801b0ead 0x11cc20c8163058a)))) (q (q (q (w 0x15ac28988011126 0x144c428803d0c0a 0x2c0f2400d801a 0x4cc1d98c0710be) (w 0x46c32c8aa709ae 0xc00b828f0022 0x15ac60a800d033a 0x2d3200dc605058a)) (q (w 0x1f7c1008c070b2e 0xb1400d8cbb007b 0x18140ce8c150ad6 0x340018017051e) (w 0x1d4a00dc00d109e 0x21e4243800b0fde 0xb141928bc3180e 0x4408d8605173a))) (q (q (w 0x2d7c2b58017051e 0x34427801b1142 0x73c6928a668277 0x23bc48c82b5062a) (w 0x207c6038abb0d22 0x4400b827f0c0a 0x22845af856b1106 0x3442781830036)) (q (w 0x3450641638276 0x5cc3cf8a2c83cb 0x16a45ca83d7114e 0xbd430a884f0306) (w 0x1dc00188ab0276 0x3ec0088883103e 0x301c02b820b02c6 0x22845af856b03ca))))) (q (q (q (q (w 0x58e302800d0036 0x80621d89350aa9 0x171c5de8d3b090e 0x46c0ed8a6d02c6) (w 0x1ff400b828f0022 0x2c09d884f0306 0x2d7c2b581e5180e 0x1814006801b1142)) (q (w 0x121c536820082c7 0x8065de85b71a76 0x301c00581630196 0x18140c1813b03ca) (w 0x5c14780110236 0x22845af856b0ffa 0x32e006884f0036 0x5c147811b0401))) (q (q (w 0x2c0bb884f0ffa 0x15ac00881e5180e 0x3400d88a116be 0x1c844a441638c0a) (w 0x332c6698ba11182 0x301c005809902c6 0x5e43da813b03ca 0xa3c008860502ee)) (q (w 0x15ac3fe8003002e 0x213c00d88a116be 0x2dc2006c0cb001a 0x331200dc633127e) (w 0x32e18c85ad078e 0x208a09dc49f024d 0x8e4637416398da 0x48c34888ef056a)))) (q (q (q (w 0x9fc00380d111e6 0x1ca41e98222800f 0x80c14681ff14ce 0xa3c001800b1182) (w 0x15ac6038013002e 0x796302800d088e 0x1b5c3d88199156d 0x15c15a86e70d32)) (q (w 0x14c42581e5039e 0x301c0058a8b1182 0x220460a888516be 0xa3c30281df0672) (w 0x111c001801704fe 0x1724008800d020a 0x257a029c73f0ad6 0x15cc1b78cfb09da))) (q (q (w 0x47a100c00d0022 0x49c0918a070976 0xad437386990e96 0x20745af81e5039e) (w 0x2da469b82011046 0x5c13f80c107da 0x3402985c9020a 0x36c332411f8022)) (q (w 0x15ac60a881d0403 0x30430288231042 0x34082801704fe 0x30410042058022) (w 0x1a22100c10504fe 0x24845b8822b05e2 0x48c349869112d6 0x7544e486b3108a)))))) (q (q (q (q (q (w 0x33342ae80431516 0x305c15a81cf0472 0x5c13f80c10c0a 0x440068105088e) (w 0x11f40d942098ae6 0x8c41628851109a 0x8ac1c78a010d92 0x299c2ae89c906ba)) (q (w 0x23dc30285730402 0x1ba43d187310dc2 0x48c068866b00c6 0x84060812700ce) (w 0x81410486e70d32 0x5c2e481b1023e 0x440068053020a 0x6ce23e8bdc8043))) (q (q (w 0x2e4c0d9841d0ea1 0x840ec8d111436 0x1b9c34c8123019e 0x41430282010412) (w 0x4400685c90362 0x5c08f82050ae6 0x4fc337402182c6 0x6e4116833b082e)) (q (w 0x1b34654869d14c6 0x74447480c10d92 0x9fc08288ef056a 0x103c60a8894823f) (w 0x9fc5f28c85115e 0x12fa09fc00d002e 0x1ce42a087f11316 0x34433586710ce6)))) (q (q (q (w 0x28e40dc86350b16 0xa0430c88e518d2 0x1f8c09f811f05de 0x23bc3b7874f1506) (w 0x1a5c34d896b11ee 0x159c09386930d22 0x304029802100ee 0x44006810504fe)) (q (w 0x3002010c0170b92 0xe5420a878506be 0x15043798c9b06a2 0x162c06886710cce) (w 0x31a45b881b90c6a 0xbbc140861911ca 0x295454187e3023e 0x1a5c4b588f711de))) (q (q (w 0x9fc06086930d22 0xd42029c56700ee 0x1dbc4ea85db073a 0x96c1f8856714aa) (w 0x18d42c584be827f 0x5f409f879118d2 0x248a09fc61905de 0x164c38884bb0b16)) (q (w 0x105409f83ed0546 0x1ce42a086f31936 0x19c433386a30ebe 0x1f8c18b88450cd6) (w 0x9fc06088ef182e 0x414613856700ee 0x14c50280d701a2 0x1e1209fc61903f6))))) (q (q (q (q (w 0x6ce15184b31376 0x19c42278541171d 0x12fc1b084151866 0x18d43798737072a) (w 0x2b9c2e881ec83f7 0x7ec333836103a6 0x31a431a858b0366 0x4fc3c486b90e02)) (q (w 0x9fc06082ef0c32 0x414613856700ee 0x14c50280d701a2 0x19ac1b08394827f) (w 0x1c040f68c910dea 0x30408f8c610d72 0x31120d9c56700ee 0x9640db8a831322))) (q (q (w 0x3440d941fb8ace 0x4fc50280d7184e 0x9fc08281fb00a6 0xeb428f892280a7) (w 0x84006801107da 0x36c0da8a62827f 0x305432c88950266 0x15f42b5813f115e)) (q (w 0x159c029857b0b02 0xc008860503be 0x5c2e4800d088e 0x1cb419840538042) (w 0x1e7450084b312c2 0x1d0c2918399062e 0x12dc18c8bfd0f12 0x30430a8cfb09da)))) (q (q (q (w 0x16c0ab413387da 0x7945458099131e 0x2e7440e88170f52 0x4cc17a836f043e) (w 0x18142b58b5f0b52 0x58c0bb81b1088e 0x34dc28e85c900a6 0x840bc800d002e)) (q (w 0x32c421b41338022 0x2e0c426813f81b6 0x3408280c10c0a 0x32b20abc0170022) (w 0x17cc17882ef0632 0x103c65880e91a12 0x41413f80c101b6 0x2a3450a40e98c2a))) (q (q (w 0xd7402e8059049a 0x30840648a670e52 0x2f6c39a804303b2 0x181417882ef09a6) (w 0x15ac00680170022 0x32623e88171726 0x73c0f889990569 0x6d45408bd88367)) (q (w 0x9340b9888709ca 0x333402e805903fe 0x6cc53387290aba 0x1854074884d0192) (w 0x214440b81570c8a 0x111c001827f0c0a 0x440068017020a 0x305441040598ad6)))))))) (q (q (q (q (q (q (q (w 0x181407482c5103a 0x15ac008800d002e 0x135c1d98d3080bb 0x2c23e8cf901f2) (w 0x17045e188210026 0xbd40ee82c5043e 0x5c147811b00ba 0x340d884470006)) (q (w 0x4cc02c856b0022 0x5dc2e4805302c6 0xc7455b40538042 0x2a2c04c805b1182) (w 0x1ec460381e50016 0x22140bc8b5f1096 0xce4440856b182a 0x5c147860503be))) (q (q (w 0x3422380030022 0x840bb85c90362 0x86029873f00a6 0x33b4460801304f5) (w 0x1b92009cb9d057a 0x7940e782b5138e 0x5c13f81df00ee 0x223400885c9020a)) (q (w 0x2d7c0068447113a 0x308c0018021034e 0x69a010c0030042 0x84466856f1086) (w 0x13b454040538006 0x22c57a8ca480b3 0x28dc49a892b0126 0x1eec13c8bc514da)))) (q (q (q (w 0x60c02c86910dae 0xb144158649019e 0x15bc02982f510b6 0x2234461889d119a) (w 0x5c30281a71022 0x3408284470006 0xcd2029c0210022 0x2f5c0ef828f0906)) (q (w 0x111c3028c09002e 0x276c19d4059801a 0x41406086c91952 0x15bc02c405b81ae) (w 0x8ec502805b1176 0x4400680170042 0x214c02d8a0480b3 0x2a0c4e080591096))) (q (q (w 0x9fc34886d30dae 0x440068105002e 0xc542768c5100a6 0x3425b8319062e) (w 0x209a02cc01100a6 0x16e010856f0ae6 0x17642b82c5104d 0x19c19d89db03a9)) (q (w 0x32f2064c10500da 0x73c074c5a9076e 0x1e8450a8bfd183e 0x19ac398804306c2) (w 0x3041e286c90676 0xc6418b8105088e 0x18543c48399096e 0x34467d874309da))))) (q (q (q (q (w 0x86c31940f981ae 0x324092413385e2 0x1a44276810501f2 0x4cc34486b30d92) (w 0x185467d87890da6 0x12dc18b831904fe 0x3e6429884b0193 0x8ec16288230191)) (q (w 0x5c02c805b01f2 0x14c010800d0022 0x494555845080b3 0x17cc34d872b12ea) (w 0x36c20787190e2a 0x22bc2b78b83112a 0x9fc302857f1176 0x3400b8021020a))) (q (q (w 0x2f443ae40c98022 0x16d4420809913ee 0x10042f480b9016e 0x4440e8cc104ee) (w 0x18145c1800d088e 0xbc463740f980c6 0xad447383170632 0x32c437386db182e)) (q (w 0x48c033817701f2 0x9fc0608a05024a 0x440068017020a 0x14c30a80590192) (w 0x5c147803c80cf 0x2e0c00684470006 0x61442682c50c0a 0x4400b806701b6)))) (q (q (q (w 0xf63028b8305ea 0x19e13f8a83023d 0x117207cc2c11099 0x103c46e8cb309e6) (w 0x305c18b806701f2 0x1a444b588ef11d2 0x5c5c1803d0d26 0x1640648011020a)) (q (w 0x181402982f50c2a 0x3444410403d801a 0x5c008800d09ee 0x3e602986150192) (w 0xcd40b880a114d9 0x166421a892b0fc2 0x6d43ae84830efe 0xc13f828f052e))) (q (q (w 0x18145e08c09002e 0x47e162800d088e 0xc8445885b513ad 0x94c19a892b0126) (w 0xa54447893503d2 0x33c410807705da 0x5aa049c0d701a2 0x299c1618b1b00ae)) (q (w 0x16641ae87e11256 0x1d743bf8453086a 0xa5c08f81b509ca 0x1a6439881250126) (w 0x1b94373896b0d7e 0x3024001828f0dc2 0x224c5e084470c0a 0x208403b818301f2)))))) (q (q (q (q (q (w 0x214413f8105058a 0x14c30a80c9007a 0x1640088017001a 0x43c53b405785ea) (w 0xad418a81cf0906 0xb140c18057182e 0x9fc147803d10a2 0x1640088105002e)) (q (w 0x111c3028c0905ea 0x2e0c44c403d801a 0x4400b860509ee 0x14c30a80c9001a) (w 0xf402e80211166 0x15ac17a80590042 0x2d7a01ec02100be 0xa3c30288990026))) (q (q (w 0x15ac01084470006 0xdbc02980171a6e 0x3401e86450022 0x3401e84471976) (w 0xf42238cba8007 0x13dc02e4013801a 0x22ec4598b831132 0x18142b580030026)) (q (w 0x5c0108011001a 0x14f2001c02100be 0x134c5ed400d832e 0x4e180801c8023) (w 0x5e33886b11295 0x67a010c3011009 0x118201ec19904f2 0x60c1928517022a)))) (q (q (q (w 0x15e079883480a7 0x2b3a02cc23518f5 0x146459b405d9192 0x24e2fd844080bf) (w 0x32603680d70249 0x24d423583050129 0x7207cc3870306 0xd4c222411f81ea)) (q (w 0x61c5b2415789ba 0x616144801c82c7 0xd5207ac0f51669 0x72077c47f01de) (w 0x594643419f8576 0x596495826f1312 0x6ce4cb83e906fd 0x720eec30b0039))) (q (q (w 0xaa400e41c5838a 0x3c6078801c83cb 0x72072c0e50039 0xae400e41f1854e) (w 0x806143801c83f7 0x72102c2fb0039 0x71c00e41c18382 0x72e0e5801c838f)) (q (w 0xb32104c28f05a1 0xa3c0e6420b851e 0x86e4a8801c839b 0x7210fca410039) (w 0x102c00e422390c2 0x8d6577801c8457 0x7211dcbd30039 0x126400e424590d2))))) (q (q (q (q (w 0x9262a4801c848f 0x112126c8970039 0x303c00e4045851e 0x2f614780bc84bb) (w 0x72137c99b0039 0x26c400e427b92fa 0xa26518801c850f 0x72145c28f05c1)) (q (w 0x2d3c00e423f847e 0xa3e231801c851b 0x72010c0210039 0xc44d401d81ea) (w 0x7b453e837c81eb 0x132c26e8654852b 0xa9e18b8900854b 0x932059c0b30569))) (q (q (w 0x792154c21f14d2 0x319a102c201040a 0x26b215cc4710832 0xbdc10f42bb8c16) (w 0x31040de428f851e 0x1bc422941bd8b1a 0xafe49088e910de 0x2162000c0011215)) (q (w 0x1a940be42c18006 0x219455b42c38cd6 0xc6a101c2030f72 0x28e20fec1fd0dde) (w 0x76c08742c5820a 0xb2e0e7855e821f 0xb364748921129d 0x19607f806517d1)))) (q (q (q (w 0x101207fc18d16f9 0x13b44a742d187be 0x79216ac92111d2 0x7920e2c1dd038a) (w 0x137459342df838e 0xb8e001882885c3 0xb9604480f102b1 0x22173c3ed1aa1)) (q (w 0xf9c1ba400981b6 0x9f40f242eb8692 0xbde021897085eb 0xbe642083ab0941) (w 0x104c02380dd187d 0xbac21987850ca2 0xbae1f683490e1a 0x8217dc68f12e1))) (q (q (w 0x2d7455742fd8c46 0x13440c88ac28603 0x2c4c02288a88617 0xc2c23e847109a2) (w 0x2b0c19985428617 0xc2c3ed84d108fa 0x1f6a185c4d11626 0xb1c557431b8006)) (q (w 0xb1e185831b19ca 0xb1e163811b0411 0x24ac2e181f30c79 0x15b441e855b0ac2) (w 0xd9c49982c70f8a 0xc557880d0c1a 0x1dc20f9c30b0a3a 0x131438942c78006))))))) (q (q (q (q (q (q (w 0x7cc1848cc90caa 0x7ec17141f39872 0x7cc5bd889a83f7 0xc7e1e68aea8617) (w 0xc2e18581f30491 0x140429d83cd0f6d 0x167c2fa8a3f0caa 0x86c1238941048a)) (q (w 0x203418184d918ea 0x147449981f316f6 0x2aba10dc1f316f6 0xc2c21281f316f6) (w 0x33c44e841f38436 0x86e18c88ef1242 0x101a122cc250001 0x18d2123c38b070e))) (q (q (w 0x185c6a0430b8d02 0x3f40808666864f 0x234425c80f48657 0x342c2b043318006) (w 0x19fc35643338aba 0x8843a7832b8656 0x88606d80c10a52 0xb8a19cc2f902b1)) (q (w 0x319400041c18382 0x7bc2b2854a867b 0xd0e46c87268683 0xa7631a86810539) (w 0x25ac47b830b16e1 0xd5667b82c68617 0x15741ae81cf1869 0x34321adc1050ab6)))) (q (q (q (w 0x9c411743638132 0xdbe687891884e3 0x3960a080e502a5 0x1121c4c00310ed) (w 0x14541b440458236 0xe2e0c4893686d3 0xfca1cec19319ad 0xe4423d43a38706)) (q (w 0xf61ff803c8723 0x254a1d5c31115f9 0x172c00043ad8b6e 0xf1e2bd85908767) (w 0x9ea06fc0df0001 0x15f44cf427b8362 0xb660c082d887a3 0x52a1e9c1830e41))) (q (q (w 0x16b4066414b95e2 0x6f62bd81bc819b 0xee2199c6090665 0x63456b43b989da) (w 0xa3e0c0828e87b3 0x8b2154c1810551 0x18b4699422d8372 0x9ae13582e287e7)) (q (w 0xb8a136c26d05c5 0x9cc171425f84be 0x9d613a82e284e7 0xb8a204c57705c5) (w 0x9dc171440b8ada 0x98613082e284ef 0xb8a03fc07f05c5 0x75c171407b80f6))))) (q (q (q (q (w 0x7660ec82e283af 0xb8a0dfc1bf05c5 0x7d417141c38386 0x7de0fb82e283eb) (w 0xb8a210c7bd05c5 0x77c4c341f983f2 0x7360ef81cc85c7 0xb4a041c1df0105)) (q (w 0x77c04042d383be 0x8260ef82088103 0x82a211c1df0aad 0x3f400341df83be) (w 0x82e0e0854e800f 0x152c2a782270399 0x13406486b6844f 0x494011829a886f))) (q (q (w 0x1234233402381ae 0x17f407881c48877 0x350c5fd8670838b 0x188418481aa88a3) (w 0x116604e86468357 0x241222dc4191a9d 0x8c46a486b706ba 0xe2453685c10086)) (q (w 0x10740ce815912c6 0x34422185f7081a 0x24441c180cf01ae 0x21d4267845b1152) (w 0x167c3f2847f0fb6 0x153c0e081c30a96 0x232c2b3856506a6 0x11f444583870746)))) (q (q (q (w 0x2a4c13980b888c3 0x48c092817700c6 0x41414d86db0d32 0x22a4230846384fe) (w 0x11fc3ed84cf08b6 0x7040da87e5131a 0xe8c46585670a9e 0x152c2cf888b070e)) (q (w 0xb0423e83530aca 0x1ee45498a528383 0x20c440a44619116 0x11ce1328b2888d7) (w 0x11cc0d1880d0039 0x68c0f985510fca 0x1cec3dc83fd10b2 0xe1c1d188cb0ede))) (q (q (w 0x1a5c52a81c10d7e 0x116c4548105024e 0x222c03b84cf06a6 0x7623e847f0fb6) (w 0x103422784e50a75 0xff400e81f10886 0x70439d87b90346 0x21641c383a31196)) (q (w 0x295435f869111d2 0x41409386970ede 0x133c1a9845b1152 0x11fc3ed888b00ee) (w 0x323432e401d88fa 0x82400e41f18cbe 0x296200ec47d08fe 0x56423582ed1526)))))) (q (q (q (q (q (w 0x110c20e8345033a 0x6d40e18463019e 0x82c2a7859f0fca 0x742058a99131a) (w 0x22a4406838310b2 0x1f6c267835308b6 0xe1c1d1847d08fe 0xd741a88bb0803b)) (q (w 0x76433985610dee 0x103420e83450086 0x35c06884430bee 0x11ce21280cf0242) (w 0x2034239846310b1 0x70c44588751152 0x153c2cf87e5036a 0x102c54c898d0416))) (q (q (w 0xe8c1a983930706 0x3cc020420b870e 0xa0403340838106 0xd0435d86b912d6) (w 0x1ee42a8825b036a 0x22fc1c38cdd074e 0xdc0e6428180ee 0x15441da82250683)) (q (w 0xaf401d8b96844b 0x2ca20e6c545039a 0x32741458a6d1062 0x11fc267808301e6) (w 0x1f940bb847d101a 0xfc430a8a8e8107 0x2f543dc88d304b6 0x10741a282ed08d6)))) (q (q (q (w 0x2034145844302b2 0x1f942c488d11196 0x25ac2dd806681e7 0x33c50286930d22) (w 0x168c0e6808301e6 0x1144688281044a 0x232c45488bf0706 0x82c0bb83870746)) (q (w 0xd4c22d81c1003a 0x11fc3ed888b099e 0x4c42c404588fa 0x1f94041c11f02b2) (w 0x5dc1c383a30b3e 0x133c23e8045003a 0x1b14002876081e7 0x2ac5b1823115ba))) (q (q (w 0x288410688d305fe 0x845ea88e90d0a 0x1c442c86b90d82 0x2fb43dc825b07e2) (w 0x10941c9811f011a 0x232c43a880d117e 0x82c03b83870746 0xa1c44581c1003a)) (q (w 0x11fc3ed8045020a 0x6d423e845b1152 0x3cc1da80870aa2 0x20a002c353099e) (w 0x5dc02280050752 0x1623e84cf003a 0x12c200ec02f0101 0x269c14e402f8a0a))))) (q (q (q (q (w 0x185431985890816 0x1b242068ca2808b 0x492038c2ef087e 0x22d2023c0470096) (w 0x70c384404b8006 0x145454e40838816 0x2ae1eb83ca810f 0x5040a1849d0711)) (q (w 0xb62079c16f02e6 0x1ec59541c1854a 0x82e1e485e6839b 0x2b8a118c60b1711) (w 0xfd40064281864a 0x1704135820c801b 0x197432f83350c4e 0x8340df8a5084d7))) (q (q (w 0x197c31386550b82 0x6c60d8865d1a2a 0xa2e52e843708a5 0xa7642e84fd0ca9) (w 0x29da1c3c19d15a1 0xfd416343b5833a 0x102413a8ad913c2 0xb1a1e5c5b30bca)) (q (w 0x11c41d284c314f6 0x75c1d68c04874b 0x9d41da84090b6e 0x42e109810a875b) (w 0x10cc17680cf0671 0x250c1a38841148a 0x26c32a43398972 0x26e40a80b7011a)))) (q (q (q (w 0x26c1fe83f70ca9 0xed604f82c68137 0x6400780150711 0x56192826a801f) (w 0x61c54a805f058d 0x1c442c586368033 0x7e20c3cc93064e 0xe9c20141f984e6)) (q (w 0x22c05c83cf045e 0x2c8419281b0845f 0x1ec08b8c8a8363 0x942193c36d03b2) (w 0x75c194809d04c2 0x64c59342618b82 0x3c455181e48653 0x29e54b80a6874f))) (q (q (w 0x7c20eec1dd05bd 0x80433641f1864a 0x71c2d08a5a8403 0xf8c0dd42df861e) (w 0x72403e822e861f 0x29b43cc820d0712 0x26404e8d2100a6 0x624088832502e6)) (q (w 0x14440a2828e87af 0x100e04f84c6851f 0x2a0a034c0690ef1 0xbbc562445b84fe) (w 0x11ce1e3863088c7 0x53a23dc08b0da1 0x1fc3a8447d82ce 0x6341c6407b80f6))))))))) (q (q (q (q (q (q (q (q (w 0x154027838c831b 0x15602b8750809f 0x8c2240c32705b1 0x3b41944483801e) (w 0x12563ac8ae4890f 0x64c1bc4499819e 0x126e69a84948327 0x6041bc83b5016d)) (q (w 0x2dc1fc82c6816f 0x24aa13bc27706f2 0x203c13b81f70756 0x9de00782731092) (w 0x6fc13888410aa5 0x1a840bd43798b32 0x148c17584e90d8a 0xbae1f687ab0a52))) (q (q (w 0x210453983410aa1 0x1a41be434182b2 0x318c37e406986ea 0x7b40db829304aa) (w 0x1a84026817b03d6 0x10bc362877906e2 0x11bc206870d085a 0x250c294806906ba)) (q (w 0xfbc27484e50f56 0x195428a8a16809b 0x18ec04e81110652 0x462034c00f1092) (w 0x1a60888069010e 0x2a0c1e340878612 0x16b412b8c7e84ab 0xa6469c829a8527)))) (q (q (q (w 0x62e277818a8533 0x1dc211bc2371261 0x44c1c443298746 0x10fa071c41901c6) (w 0x111c3ed8baf01da 0x30c19441138832 0xdd60a083888653 0x8ba02dc05b0c21)) (q (w 0x50403d83890076 0x60431d8155039a 0x22c136831103fe 0x11dc5e6403b801e) (w 0xfdc1fe82c6839b 0x26c044838884db 0xc4603d819b079e 0xc4405c808d058d))) (q (q (w 0x66e03d819b19ba 0x14540b9845f07b9 0xb1c1208243010a 0xc842cf83350f1a) (w 0x6ac4a081830c86 0x6ae257800f0612 0x11ba120c0730429 0xc10442438416)) (q (w 0x60c19083348623 0xc244a0825f0757 0x97e257800f10b2 0xfb458a83271525) (w 0x31dc57243b59116 0xd421e7cd350712 0xc4412f402b8056 0x2bc40b7425f8006))))) (q (q (q (q (w 0x2b24188c1411302 0x2ddc0c1808300aa 0x15600784190c1a 0x12e444d8859095e) (w 0x6bc46d43fd89ca 0x23dc4908a01164a 0x6be30a87450e86 0xc9c28a850f0935)) (q (w 0x226c42c84af00aa 0x6bc51287b90972 0x22fc43a84bb0966 0x15646883fd1196) (w 0x3c0c181150621 0x97c1048054822b 0x15600188b50fb6 0x18345bb80830711))) (q (q (w 0xbc45b643118832 0x49a1feca3911e6 0x1fc1ec445f8f96 0x3c0c18c9d0112) (w 0x26040a581508937 0x3c0c180e70282 0xc140cc8c808297 0x6663068b7682a3)) (q (w 0xca620c83290a1e 0x60c1ff808d08d5 0x195c572446b801e 0xca41c480e7022a) (w 0x12e444d805500ae 0x22d442c825f11a2 0x226a02ac003095e 0x97c46884b900ae)))) (q (q (q (w 0x15e2578003116a 0x2b241c48bb50575 0x145c19280530306 0xac06b829a81cf) (w 0x15c073402b86a2 0x12e444d805511a6 0x216445a825f11a2 0xf454940558006)) (q (w 0x140415c405780c6 0x183419b40e789f6 0x11c420c843f1a6a 0x12bc07384af022b) (w 0x1b6452a846084bf 0x29b457888e708b2 0xae6007803505da 0x19fc15dc6af1295))) (q (q (w 0xbbc17887750d92 0x36c30a801b0ba6 0x5f403980b28653 0x1f2c35581cf07fa) (w 0xd9c64983810ac2 0x12f425a80db076e 0xca2039c60d04fe 0x32c17782f11ad6)) (q (w 0xd5c2a985890036 0x35241ae82b9028a 0x70c306840b00e6 0x22fc28e84af003e) (w 0x2344465861510ea 0x36c42c819d03e6 0x6e469825f1136 0x2d0a065c38319f1)))))) (q (q (q (q (q (w 0xe240a0802f02a2 0xbe0658d4906da 0x6c564860d0816 0x21640ce81f3095e) (w 0xdd200dc00f04be 0x3ec3e5816f003e 0x1aac0be83fd064e 0x1ee4649838102ca)) (q (w 0x6c1ef83f107c6 0x21d445f851d095e 0x12d406d819d1196 0x234c12f889b097a) (w 0x3c42c81f311a2 0xd5c585401b9116 0x552065c247080e 0x22403f814507b2))) (q (q (w 0x70c0ce80cb19ba 0x14740398bc9001e 0x226c4688875117e 0x222c2b288d304be) (w 0x6c257885903e6 0x2b240174073803e 0x7cc257860d00e6 0x159412f8859033a)) (q (w 0x3c02a87db0036 0x31aa00dc0550a0a 0x102c0d8402f869a 0x216400d860b0a06) (w 0xa5200dc20900aa 0x35aa039c6bf14aa 0xde449540cb8b5a 0x6741d283ad15e2)))) (q (q (q (w 0x216402a800f0812 0x16a00dc2090036 0x15400d84770c0e 0x12bc23b861a80b7) (w 0x15428280550036 0x25c00dc05b0846 0x20e45b980e280ab 0x16e44d8419175e)) (q (w 0x6c08d84af088e 0x5460d5885881c7 0x2f2c0b2c5fb17cd 0x28242cf83410c82) (w 0x4440a8802d0b7a 0x6541848425095e 0x6c42c805501c6 0x257202ac00f11a2))) (q (q (w 0x15442c84af0612 0x12e402d405591a2 0x12bc22388b500aa 0x338202ac01b0236) (w 0x12bc02dc1a108f2 0xc42c801b00aa 0x1564b288d28037 0x139428a84990769)) (q (w 0x21244c083cf16ee 0x106418488cb0306 0x1ee2071c60d09be 0x232c07181790902) (w 0x38e45a84df0612 0x546044807f1abd 0x60c04f81731592 0x9419541ab84e6))))) (q (q (q (q (w 0x36c29484050e9e 0x6340a18d288363 0x16f40d5803500fe 0x3c49582730306) (w 0x248414c83228387 0x1d3c3a1821b0cfe 0x9fc4a285230bda 0x1ee401d81c284bf)) (q (w 0x21d424681b102f2 0x34b412f84e50612 0x38c44d80db1196 0x22fc45a862d0fb6) (w 0x9cc0a8403b8036 0x16f458081790f72 0x1394246803b0362 0x22fc00d8d2d04be))) (q (q (w 0x22d431688cb10ea 0x1f6c071889b01b6 0x88201dc055001e 0x1c1c22f4025804a) (w 0x86c00386c9093e 0x1d0c17782f10d36 0xfb450389c30e9e 0x52c1c440558c2a)) (q (w 0x80a071c49b1592 0x11bc4958ac900fe 0x28241b3809f0356 0xc9c07184dd054a) (w 0x106430681830f72 0x5e402a4151801e 0x22fc00d888b02a2 0x5463ed88cb10ea)))) (q (q (q (w 0x21d445f80551115 0x1ca40fa822e80ab 0x24ac322840b037e 0x1ee413983350756) (w 0x6a4176805502f2 0x60c30681511136 0x232c01d88d10036 0x15600787db116a)) (q (w 0x222c1f68025140d 0x14c18840259136 0x232c00d80250a2e 0x9aa012c8d30fb6) (w 0x145c192826114da 0x940bb81790f72 0x1f6c02a88d30c16 0x3c45a803b11a2))) (q (q (w 0x3ec105843a804b 0x24ac0bc88f30b3a 0x1dc406d87b9062a 0x282444d8277066a) (w 0x1f6c43e81831092 0x1e9c1848275116a 0x2dc201dc00f004a 0x132c163405392d2)) (q (w 0xfbc33d405589ba 0x54644587b91526 0x289c265809901c5 0x60c50481ab058e) (w 0x137423580e28353 0xb1c26580e28357 0x6a60d581a881c7 0x1fc07d82d10171))))))) (q (q (q (q (q (q (w 0xb1c2de87c90112 0x2e6007860d1412 0x1a4447b821b08e5 0xe4c02b81290d26) (w 0x9d42e4848d0172 0x14c17882ef0306 0x234c0a88af70c2a 0x22d401d88d10462)) (q (w 0x3c012801b0fb6 0x38e0d580e28173 0x54457b83270172 0x22d401287db0036) (w 0x2bc0b483348173 0x16f43e4808900fe 0x60c13a8a09058e 0x2be0078af70c1a))) (q (q (w 0x20cc0aa81f71721 0x2d403f85bd02ce 0x2bc1ff803d011a 0x2bdc19380e3091a) (w 0x9d405c81790f72 0x185402982ed0306 0x234445a823111a6 0x102400d87db0076)) (q (w 0x1b2203fc00f004a 0x1f2c057c2ef05e2 0x1d0c34d821b0f5e 0xfbc4e185290e9e) (w 0xc9c07140b98c2a 0x6c05c87b915ee 0x8c44698875117e 0x1dc205cc00f1116)))) (q (q (q (w 0x24ac49a808b15ea 0x1ee40d581a915e2 0x35c44d80b902f2 0x1f6c03f80cf01b6) (w 0x23440128275116a 0x216400781830076 0xa9441840258412 0x3c18e80ad013e)) (q (w 0x50c138820c8077 0x74040814f0062 0x2342cb881504d2 0x3c13c803d07fe) (w 0x82c0558464803b 0x2a2458085f50bf6 0xc242ca831312ba 0x39c08a4031801e))) (q (q (w 0xaea01ec02509a6 0x86c21980af069a 0x1a4c348896b1286 0x1fe30a80db00a6) (w 0x2ae1a689a5005d 0xfc409280fd002e 0x337c43a87b91526 0x2b6445889b01b6)) (q (w 0x1b34219834d08a1 0x1b4c36d821b12ea 0x316c4a540b981b6 0x9fc06d80230246) (w 0x5f410d8d1c81c7 0x1b421981290e3a 0x38c07e8017069a 0x5e06d8cdf0172))))) (q (q (q (q (w 0x2a405685651455 0x25640da851d002e 0xbc403f8cdf0172 0x185406d805305de) (w 0x21640f988d11116 0x6c45f8875004a 0x232c469889b0fb6 0xbb400a4017807a)) (q (w 0x5c30585030dba 0x6c01e889b01b6 0x6740f988d10fb6 0x824007802510b2) (w 0x5e007820c802b 0x19d201ec00f1255 0x3c10f406d801e 0x2b60078a6c80ff))) (q (q (w 0xd1205cc00f0455 0x3c46440e3801e 0x4560078b4681cf 0x8a2091c00f1275) (w 0x3c5594129801e 0x556007824c82a3 0x18ea0b3c00f07c9 0x3c2de4169801e)) (q (w 0x3fe00780fe8353 0xc4a0d5c00f0639 0x3c38241b1801e 0x70e0078266837f) (w 0xf4a0fac00f07b1 0x3c57841f7801e 0x176007805c8417 0x3ca106c00f0551)))) (q (q (q (w 0x3c13540f3801e 0x7c600781f0843f 0xa3a110c00f07ad 0xde4164400f801e) (w 0x36c36e82ed0812 0x1b7417683351136 0x6741d2889b01b6 0x940f988d10036)) (q (w 0x1f6c42c801504ea 0x306c14940158412 0x25c00a402591ea 0xc2409880688453) (w 0x33c17b8bca8457 0x17ec1214231917e 0x2a2450487710bea 0x1e9c42481b10b2a))) (q (q (w 0x29e43b842438612 0x23407f424d9412 0x10bc20687e681ff 0x2742133c0cf1796) (w 0x1ba44a18009087a 0x62c294874f0e8a 0x13bc12f418b87da 0x8c645f80cf0462)) (q (w 0x1b1c37c83490ca1 0x1fb40bd86a30d42 0x1dac3cd873b0f56 0xfb435d87030e8a) (w 0xd9c3b8426b8ace 0x10342a8846f0b3e 0x10bc27281b5068e 0x6c12f829b0866)))))) (q (q (q (q (q (w 0x11d444d860d117e 0x9c6316827f002a 0x1dbc3a5873b05d5 0x1b9437386bf14aa) (w 0x250c13882778012 0x46c43a826b12d6 0x226c0c5856707da 0x6c45f801508ea)) (q (w 0x26ac0264271888e 0x1dd43b4876d0d86 0xfb4291864b18fe 0x1cea026c25b0ace) (w 0x1d2436189ab0ede 0x1ee4026874f0e8e 0x8c406a8069009b 0x6c4b589430532))) (q (q (w 0x183408d88bf10ea 0x11d444d856707da 0x18b4012827f002a 0x9c418a88590612) (w 0x1a646588d31092 0x1dac39d822b0f71 0x159c03486bb0e06 0x9c418a8859002a)) (q (w 0x1a646588d31092 0x2582115cb2f05cd 0x250c47b846311c2 0x8ac27784e904d6) (w 0xc1c01284470316 0xb9a115c27f0c2a 0x23842088b0f035e 0x9fc4a188f70e2a)))) (q (q (q (w 0xd2458742318c2a 0x1d143d582e70ca2 0x1bec38782310e06 0xc5c34486cd078a) (w 0x234430a83070456 0x111c13f802500d2 0x46c45f88750036 0x226c465856707da)) (q (w 0x22d4469801508ea 0xac2034c0150222 0x13e463083c31836 0x10bc5b581b90826) (w 0x2bb2115c27f0536 0x37406a86e518c2 0x318458f40dd8012 0x8ac0dc841305ce))) (q (q (w 0x159c06e829b085e 0x9fc5ef894312d6 0x31fa06ec8f708c6 0x28843ba8ca114fe) (w 0x8ae12d86c10d86 0x1c0c3b58cd50529 0x7f2138c56707da 0x9c447b80dd08c6)) (q (w 0x7b40f781d1036e 0x240c03a825b0456 0x1dc41c982210f72 0xc944688a7902e6) (w 0x4444b285170716 0x22fc43a801b088e 0x232c2b388b50c1a 0x11d444d8859032a))))) (q (q (q (q (w 0x8a40348645002a 0x2e9415240699116 0x183408d81110226 0x37600a80690832) (w 0x9dc12f85c5085d 0x21d400d84471286 0xfb4306811b117e 0x234c31681110ace)) (q (w 0x9ac42c801512ca 0x21d400d84470316 0x2594469811b117e 0x1320c5c859002a) (w 0xa6413380d5010e 0x21d400d896b1286 0x159c306811b117e 0x94316811104fe))) (q (q (w 0x216400a896511a6 0x136465818b062a 0x119c01683670231 0x1d1429184e50352) (w 0xfb400d8309009a 0x44442c81951196 0x1c3c118402d802a 0x13601286cd078a)) (q (w 0x17ec0058163014d 0x6fc28b838b064a 0x118c02688d3123e 0x250c47b8bdf04ce) (w 0x65445f88750036 0x13600a811104fe 0x58c1ae8ca10f71 0x13940d4846701d6)))) (q (q (q (w 0x134381874505ce 0x2164465802d11a2 0x37444d80150222 0x8a403488b51116) (w 0x540888242805b 0x7a411b8ab0809b 0x1ba427786bf0f46 0xec400489b50dca)) (q (w 0x16242a981b50536 0xce431a84630c62 0x9fc183896b11ee 0x23f455840098c2a) (w 0x24370879b13a2 0x932004c5c90ad2 0x2c3c47d40698222 0x1b340348393078e))) (q (q (w 0x2418a8319062e 0x111c03a83ef0186 0x222c30688bf10ea 0x5fc01685c9116a) (w 0x9fc183889b002a 0x6c46886150452 0x22c5e581748013 0x107c105803d0332)) (q (w 0x6e504877100d2 0x9e400d81350325 0x243dc406995ee 0x11d402680690013) (w 0xb424188d3002a 0x44c5d28ac680d3 0x21e30685e10832 0x2d45e580ad08f9)))))))) (q (q (q (q (q (w 0xffc046807904d2 0xe7400d81230326 0x4440bf8af704f2 0x1a402680870012) (w 0xb408d848311a6 0x8a40ef80150222 0x16c1b38cd88013 0x54004885912ee)) (q (w 0x5653584328013 0xaca004c0030011 0x8e40fe401b9a32 0x1ec20e8044805b) (w 0xb340c687890da6 0x27412885a90b86 0xcd417680ad03ae 0x28940c187b904e6))) (q (q (w 0x4143bd81af062a 0x147445f887504fe 0x22a41d9889b09da 0x12cc25d88cb0012) (w 0x147424580bd11a2 0x1f6c00488a911a6 0x93c25589f6808b 0x258c6a4883b0b8e)) (q (w 0x2b44c0404d863e 0x157c0ec81d710ee 0x102c04183cd0792 0x17d42ba875880b7) (w 0x2429d804d00b6 0x26f458284350816 0x16e0f9840b000a 0x11445a84af0912)))) (q (q (q (w 0xf242af40698012 0x2634123840705ba 0x1a4443540878e82 0x139458282bf02ae) (w 0x41454980870a6e 0x21e4f280110ea2 0x106c2ba85f50099 0x9cc0cd84ff18fa)) (q (w 0x102c3a881d9010e 0x7cc25789e50022 0x2445488d3116a 0x4cc0658acc8023) (w 0x32c43c987a10db6 0x36c25e8319062e 0x21d4008889b1a7a 0x234430a88cb117e))) (q (q (w 0x9fc46988b503e6 0x1a400488a9020a 0x216402287db1266 0x2405e88a88023) (w 0x23dc6348066808b 0x1c2c38187010cfe 0xe7c1cd83970bde 0x1a60d680ae809b)) (q (w 0x295a008c2090021 0x185427684b30976 0x29e3718ab0810f 0x143b840b5982e) (w 0x159c57340cb86aa 0x11602288d081bb 0x234c088c64b182d 0x26e2089c0091152))))) (q (q (q (q (w 0x1cec5b185d30816 0x26ac3ca86c307e2 0x4663c8876f0f1e 0xe52091c17d00c9) (w 0x21cc011849f086e 0x9fc0828319056a 0x44c55881190246 0x232c46988a910ea)) (q (w 0x1a6c37480091116 0x1e2449087950cfe 0x1bd435a878f1356 0x2d8406b8b708227) (w 0x5f41f883768233 0xac21b849f1ab6 0xc6415a887303aa 0x159c13f8105182e))) (q (q (w 0x1a6c37481190226 0x26ac47487950cfe 0x1bd435a83810f1e 0x21d436586a70e22) (w 0x222c3c483c1117e 0x2445488cb11a6 0x1d2c62487db084a 0x11430a86350f26)) (q (w 0x222c465801111a6 0x174a015c0091152 0x232c1f4858b0222 0x2445488d31116) (w 0x34410c81a48223 0xc644e2831701ae 0xe8413f8053182e 0x21d42b289bd068e)))) (q (w 0x18b400488a9117e 0x1e5433f86e90f22 0xe4c46986150c6a 0x222c46583e90b16) (w 0x227 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8322211925),(1,249),(2,123709622493389),(3,262460819708438082590844592147),(4,1761333),(6,8892344075504450134169),(7,1148538311436017716),(8,9372063014103636746293),(9,12953559092),(10,257519336601517054287587475464),(11,12483674284),(12,9408758316379728429201),(13,767560909431238121950898610198),(14,596749063505098519399546101801),(16,137451907014708),(17,93097618525725993520513029),(18,38387564173814434242093097),(19,34714098371530974360876913147404806476809793323014),(21,5152346130130418010748729027952693),(22,4649056922773817229351),(23,99135754514016877603397637),(24,9335169526510269423809),(25,10367579129515149041681),(26,990895282853200005),(29,8855396528215966269585),(30,12953575596),(34,136349643407413),(35,1261046930004410375),(36,120411020501140),(37,1835104),(38,20771479608895922216766835895702986777),(39,594278926303732231059180494983),(41,4612235508163488948244),(42,14832804046),(43,9150670540783027953673),(44,911217564834492595091093708822),(45,345768095727878255663854867146018902155304),(46,1148550409084174522),(47,9408771827179080302737),(50,1012719580152844824450391343129),(51,68627642574071256218776735125933989913),(52,4612163454417808826414),(53,10330559509787341668357),(54,140204578291884),(56,37727464389615128661862932717387822000114023907372),(57,8620633219986211887438705233043464),(61,1080944184649654312),(63,12685000756),(64,684622468900487209),(65,14295277608),(66,131956429430928),(67,95044101707485402346195476700676889720374774366306345),(73,1130522268021588116),(75,1253416),(77,594279228977908992485100683399),(80,135254292947087),(82,1148531716178313370),(83,1400689311490097214),(85,257519336601517054284701794309),(86,12953559214),(87,14610384314609596538926),(88,8301732974134400450693),(89,1844845557902167146504),(90,38388006954226695612571673),(91,8892312542607792283784),(92,1139516821348687924),(93,155037179535383),(94,139098422173749),(95,34155733486817281222803473),(96,67),(97,16174997711),(99,16174915780),(100,10330505473188882989061),(101,9150598490337159299278),(102,314474553079813667132507963450),(110,99136086532888357746581529),(111,4685896383670572982345),(112,122060555886739),(113,116008275722372),(114,990895282853142580),(115,132504104681649),(116,8560253111789947838543),(119,1013427027905290373),(120,10000310324),(121,8191210147224979947652),(122,1736788),(123,140204712763580),(124,8080633277118218895492),(127,8117504253867590819976),(129,8376949636931509700628817631166468),(133,13577312602188096708653),(134,136349710737540),(135,1108018015054979207),(136,500947156844804213835333612284871549820953),(137,42208019498001786242037131175457628185),(138,140203907358897),(143,14295408692),(145,67962623311745115112803673349583740944),(148,8191345245317726650516),(153,114859316620756203868667949),(157,983009018693486852242999001106),(158,1130522268155822230),(159,2555893127109676154584832801972246),(165,8117526765265772241041),(168,1148553161084747969),(170,140199410892852),(171,118761551667348),(173,695760387853865023132513017876),(174,1004423675800354956),(178,138003206561927),(179,1139543211641413806),(180,1139531663681945745),(186,986394433883897996),(194,12013690932),(195,8032775075259019681438149892390972),(199,1085491220154384529),(204,122060220809351),(207,12953264180),(211,138555176222816),(212,122060287959172),(213,869292044929081486),(214,3252323),(215,58654761489548242540906641309271867445),(216,139104395731121),(217,7708127775836839348035373819830280),(221,111225787599515054718165033),(222,309519165997400627436425879556),(223,140202229817476),(224,72543408417698037814575217),(225,1085488469428805780),(226,138000320208948),(227,11611185204),(229,11074052148),(230,139104932864215),(234,11438305411480844156934),(236,11208286248),(238,97868145918004),(239,136352327180329),(242,846774597487591476),(248,1148553159809441964),(249,16980385985),(250,8117436691073865973896),(251,999905232027787406),(252,70124818728548651848761384),(253,12952436776),(256,1108005919286321204),(257,74960522038530166714597392),(258,102815344263220),(259,844313494799597097622094692430),(260,136349642825769),(261,12953575613),(262,9408830365177337749556),(264,732948758678933967724783665156),(266,61146779990770191806619566153929130000),(269,1860056473280094255),(271,631423777164673907814143623208),(273,14429610036),(274,71334740861516989099057193),(275,1044942874548281385),(278,6287809446716622969688733140688914),(279,4868332958840008307124918316834952),(281,13577312602188096593959),(282,990910129817288756),(285,8302025731200527794228),(286,1720444885033271343),(287,8892402629996120277044),(288,4103490942438518057204347318219401757769015305),(290,572010484829167689),(292,16980287540),(293,999917878961578119),(298,51177813416251232398275582572271878185),(302,129756667355188),(304,140199477780520),(305,12618144964598743687187),(310,123709689569425),(311,129756130484276),(313,106114751537192),(314,132504104607784),(317,8855482107601922080820),(320,140203907596481),(323,112713096601652),(324,131951395651636),(325,3813808560819881709149160973381030672651722774),(326,16174653492),(328,257519336601526065335468851208),(334,1148549861475975358),(336,990898033511268492),(337,31435650370187261385031688),(338,131956228137166),(339,51510160965148391766219091156899348486),(350,9076843037040689397893),(351,15238055509822936899606),(352,192),(353,29016654789597514235428868),(354,3210003713942310035476),(355,14631420108),(357,130857454583847),(359,1540284404982276118),(361,136352327991337),(362,15237582622516415488022),(363,490926998093725742),(364,8117526762516657520753),(365,1878070867628875802),(367,1139507474359001140),(368,7859236316688711581841),(369,95668719894569),(370,8117414157132810461236),(371,106390084321065885277790281),(372,135254024609947),(377,4685950410921437724716),(378,846766899831668787),(380,623989487800145829798079627412),(381,65969835572562788519445135619644628998),(382,139101174456372),(383,1540300897656692758),(384,1148557009845141697),(385,139101174472756),(387,37783433282871452972195881),(389,1032507282617525139290985037877),(390,32039670540121858879045636),(391,111225787599514504962351145),(397,1245208),(408,138552692973661),(409,1148545462690955398),(413,119998505593084561550655492),(414,1531277205459083332),(415,3652860698394811244615),(417,12581147859022191575048),(423,240188780329932554224498057238),(427,119860593467525),(429,103374595666392860146196505),(433,1116977929470992516),(434,1468220762757849094),(436,118761685901447),(439,4686022485557973000214),(448,15053020595190753755202),(450,123709353918617),(451,1085491220154261697),(452,9798992004),(454,594278926303732231058777817224),(455,1540298698364862486),(456,1013431426019287174),(460,114860939934234693262360653),(462,972861642219069573),(465,132505782624461),(467,8117414167029421744180),(476,1062190941012775680964485652501),(480,15237582624165011775561),(482,1842030525603495980),(483,4132561606655657492524),(485,1148550411231698984),(488,33854018531760832929873966),(501,465523892125557326400481637227177852452868),(505,940906974150813457501029113978),(513,1080987620459290767),(516,16175145000),(517,1908776),(528,16710533160),(550,539068416266718458408634578121970246172713),(554,1013431976446238865),(556,999903582626201745),(557,1387177408263987241),(558,69288544883578605590082341757960757254),(561,1711436584052023349),(563,999917878962077846),(564,334873742567327671813788356026367459196953),(566,3121521),(573,41875083675052245073508167732960567432),(577,140203907539137),(579,8117526771865392193681),(586,8117549295362765340820),(587,38387564205347329960124464),(591,14647043593583743614985),(594,140203907530945),(596,9150274191577006022788),(603,4686035998007800348697),(608,307041169708493863709275947074),(609,1013430327178862752),(611,131956496638158),(634,56494339993990114379708428226505752596),(635,262472305758287684308327276569),(638,140202833830078),(672,3309667),(684,15348082922628854259732),(698,137454054760658),(705,1878219305859563570),(706,4575283464424686731308),(707,2576175537922622588514282166984740),(711,188022797295635),(717,74961518311344329976971412),(722,1139547059462348926),(723,1135039063399170220),(727,115465919361883271978532942),(732,9076798001589942640711),(733,1387177408666705940),(746,7708226811039982178460666365280301),(769,1013431976446304449),(782,12618969110135473250311),(786,1540282755446284295),(788,4612122919274396909628),(789,8052884167513039563330267912544260),(804,2576128492271751832375075084115988),(809,123324527485173324740878398),(810,131956026753228),(811,122609976647877),(815,140203706269886),(819,1751936540138848260),(820,1769950938648330244),(821,1787965337157812228),(824,1823994134176776196),(827,15385147558008749203476),(830,16711360564),(831,3547445),(833,29319919527919614859411478),(839,14647097636781151133702),(842,2892057),(844,3514649),(845,3547417),(847,3350811),(852,3318049),(855,3252517),(858,3252519),(862,106691873013548586677510161),(863,3481897),(865,3547433),(868,1783483730447679532),(869,14794766178158820032578),(870,1819512527466643500),(871,1148541612990840974),(874,29319919505397767626555414),(878,4612100396326377136148),(879,279796514062316369574277357590),(881,3137847),(884,3547447),(885,14942340130748496445506),(900,127557644353669),(904,14610298737421724516418),(906,1878068121400131634),(907,1896082519909613618),(920,3514711),(925,911223011752229737491532685329),(933,3514721),(936,131951194325124),(940,119861063303365),(945,4169450589554852831249),(951,3481969),(952,136354073264332),(955,1860053722890649650),(956,262470492295739760873408970758),(957,4686035996358532907030),(958,25692699261630871540932613),(959,16175169700),(960,3579060206902842753046),(961,14094442984683359690814),(962,99136086640987943144554504),(965,257515709381291294091886379016),(981,12987079838376689000521),(983,10330613570575056158737),(991,9372081031804574122139),(1001,93695662009124756369096708),(1003,1860038328989499417),(1009,1396163716596441095),(1010,138554573168781),(1012,1148550409084174481),(1019,1139529467276435661),(1023,1013422626436186257),(1025,139104395944149),(1033,1148553158937141414),(1046,15680241409547749892113),(1049,923346238124064922),(1055,27808503967451399732797460),(1060,16980336855),(1066,12987079838376689066064),(1070,140202833731774),(1074,1116998822943662096),(1075,13577871053491303743536),(1077,1261089810957910024),(1079,1860038328989302806),(1083,136349240836228),(1085,170428463259667),(1087,12987079838376621940768),(1095,309517048606306346713332465668),(1102,138552828133500),(1105,1860034479557951510),(1106,257520848090887012944982867976),(1122,117661570228367),(1131,1139548160517644476),(1132,15975348768584749072392),(1133,1720444885033271358),(1136,114860497212371975625351241),(1137,108313439240333),(1139,1387155418501259289),(1140,3383639),(1141,2810185),(1143,3383607),(1146,1396185707030372393),(1147,3416445),(1148,1589839396126556220),(1149,37783433354953239219109968),(1152,51510160965148391581751650419803832326),(1158,1589840493758890006),(1159,1544804497485185046),(1161,1540282755446104086),(1163,1130524467246309524),(1166,1531274456680013844),(1168,3383679),(1169,309521886228302930912586989648),(1170,3137889),(1172,38386973855493776128262164),(1176,4132570614954423861292),(1177,16644317280),(1178,986405429000274068),(1185,3416405),(1190,3449173),(1194,855768601864618126),(1195,8302034716959037333646),(1198,139104395952316),(1200,262470492037476332793191841836),(1203,1139529467276443796),(1205,3416373),(1208,841831266642862133021270769670),(1216,990909028627644563),(1217,115465033918152339079282710),(1225,42207532655818064223487422742362464392),(1226,628941247698974383220416757902),(1233,14093884498192760496175),(1236,3137879),(1237,3449161),(1239,130870057224840103577550873),(1241,210560637878310),(1242,4686022485557972975654),(1249,37783433305410893599178784),(1250,169328817643556),(1253,17114554581),(1254,9408979024651333779644),(1260,314474552489432276285918773270),(1262,1148557009845215445),(1266,120960776315013),(1271,999903583431557270),(1276,12544200349122673680409),(1278,37783433354950489835978772),(1279,869291495843684413),(1280,14020088513050473570349),(1281,1540282755446382662),(1282,10330568534579856220180),(1284,136354408882380),(1285,3210012724991264759828),(1287,10810300992229699100713),(1289,3468379744108309430294),(1290,3468379737511440990233),(1294,1860038328989687878),(1296,3514697),(1300,3121493),(1303,99136086640987943144570948),(1306,99136086609449551411879944),(1308,2213847997219260776468),(1310,15200680126069894455316),(1311,869298093920936096),(1313,257519941138213837897147269128),(1317,89464679944432381115809817),(1319,10330613578272711319569),(1322,3481929),(1326,1540282755445891091),(1327,990895282383364229),(1328,262470492369558262365773406226),(1330,314474553079809160784370073648),(1332,8117414164280642797713),(1335,1148555359034204353),(1337,990899681772175508),(1338,1148524020469465248),(1340,999919526551429270),(1342,135255902707751),(1344,15238118617942080544793),(1349,135255500595335),(1352,314474553079800153584981114928),(1353,136349105725449),(1355,140204511576239),(1357,132505581174950),(1358,8191286718313780134033),(1362,8781650092566125265041),(1367,139104865665236),(1368,1720444885033402430),(1372,257515709381291294091886362632),(1376,3210102804130436554759),(1377,1013430876934627488),(1380,136353871487108),(1381,945897415875457571913424764975),(1383,140200686092464),(1389,309519165997544756919495245870),(1390,38387564205347329960124424),(1392,210015244501051),(1395,99135754491495030974652441),(1396,99135754568063921825587208),(1401,210015244632123),(1402,8892262985418631422092),(1407,1531292598890307652),(1408,139104865722574),(1409,2576128491667288936085707345477676),(1410,136354543165644),(1411,66800715491499987898056844),(1412,111225344864159680141066285),(1415,122408425186410819356295234),(1416,119688342092277903713206338),(1418,29319919473846178935898120),(1425,38387896273767753061204000),(1426,1720444885033402462),(1435,8191286718314249896081),(1437,1117012568382750917),(1439,12987016787982040137801),(1440,12986944728737324933137),(1442,140204712902863),(1444,1540298698834763798),(1452,135253823185031),(1462,314468809833471633322033012780),(1463,9298226489421435977940),(1464,169328817643540),(1466,140204712886465),(1467,1108007568553951367),(1469,16711688244),(1472,1148539962515521686),(1475,8301967182757513920662),(1483,1112510068535361684),(1484,140203706294462),(1485,140204712665261),(1487,1139548159443837116),(1489,136905372737751),(1491,1855516035382657044),(1493,15348159470078624301064),(1497,1108003719927685270),(1503,140202632405182),(1508,1013431976714698945),(1509,136349710721158),(1511,9408920463559774961814),(1517,120960776315027),(1519,15385147558008279416877),(1520,1787976885251268612),(1523,118761685926023),(1524,15089733919008555704326),(1526,1130524467044843668),(1528,9150670551779957735584),(1531,1080977173958058118),(1532,1117016417411662028),(1535,2576175538829796663165456852115536),(1536,262472305979671137239970709570),(1541,1067459227310989472),(1544,4686035994709265653833),(1545,119687567288493311217205314),(1547,1396163717401845785),(1552,135255904026759),(1559,140204511707326),(1560,1860038328989302809),(1565,123622995615123215392964633),(1569,1711436585126027349),(1570,89464347903039054343864345),(1572,106390158108042179981795401),(1575,4612100396326377136153),(1577,66498890031614532596695173),(1579,99139259480959275338375193),(1580,10330559500991047294984),(1582,262472305868936625203332784144),(1583,99135754491495030840434713),(1584,262463237744544753136515039236),(1591,32038674249289998237229062),(1592,12101532538946816909380),(1596,4575269945379467411500),(1601,7305658334849832984711),(1608,14610330271413866733609),(1609,119688268305299409180672066),(1611,16175169732),(1612,1459217412196442116),(1615,1639371844329504829),(1616,99136086609449551411879953),(1621,135802438254779),(1623,1139547059999383758),(1624,1062184593451192374615928389652),(1633,15089819494548301324294),(1634,14093884496544566591535),(1640,812122821762973230237036380165),(1644,136354543149262),(1645,74962293160178114966855832),(1647,1261048029516038151),(1649,140204377366732),(1652,770030744179842629739735072788),(1655,2576175538829722858170914072797232),(1657,1927609368179474524),(1658,7231902889799566033029),(1662,103669226315049890379669511),(1664,1148554259522642124),(1665,999917878962077875),(1666,33615953909756117758072579331456417519918586576900),(1667,1148557009710866625),(1673,76171182140351090248646804),(1675,2535563671855448907461402672087084),(1677,51510140682745134901314672666249207830),(1680,1148539963320828054),(1681,1148554259522584769),(1685,1873567272162541630),(1687,1117024113858846924),(1690,131955690741894),(1691,4612122915425703338009),(1697,14942245541958624911366),(1706,12987070831176427577376),(1711,7637821338010592051336),(1715,42207532655818064186526375102639046791)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2596218 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a42058105057d 0x2b84366411991a6 0x317c1b0834b0ce2 0x297408c8ae70376) (w 0x21d40898acb0222 0x23a43ca86e9117e 0x1e3c4d587891242 0x185431a87910ede)) (q (w 0x162c00488a911a6 0xac44588cb07d2 0xae00880450fb6 0x253401589f91135) (w 0x2445486350f1e 0x11430a80110fb6 0x29c0ea402b91a6 0x10c13f81050632))) (q (q (w 0x2445480830ea2 0x29e46588d30b5a 0x41418c81d10dbd 0x2604053811184ae) (w 0x22d449986b509a6 0x13cc2768b030e22 0x234c45488bf10ea 0x29e004888b1196)) (q (w 0x3341f1824115b9 0xdbc3188b6d0632 0x4643c48769020a 0x232c45488bf10ea) (w 0x2444588d30c2a 0xfc41f681228227 0x1a9c3d18a650d36 0xe042d6823d04ae)))) (q (q (q (w 0x1dc56e89610d96 0x22fc43a80a70226 0x222c46588d31152 0x16b405a40a78012) (w 0xbbc2798b0316da 0x26a459240b585e2 0x3242d580af0676 0xdbc3488b6d0632)) (q (w 0x159c08280b50232 0x22a445f8875014e 0x222c46986151196 0xbc417782ed0012) (w 0xac02280110fb6 0x31bc0218d34814f 0x86c15a805b00e2 0x22a445f827f020a))) (q (q (w 0xbbc46986150012 0x19c269819d05e2 0x1ba43c482ef117e 0x312445a87950cfe) (w 0x162c31887930e96 0x222c46588d30c2a 0x443ed80091152 0xac42c80a7008a)) (q (w 0x3341e0820680b7 0x103c48e89fd0e3a 0xbbc02d889b01b6 0x1f6c43a888b0056) (w 0x232c00880091152 0xae46980450c2a 0x1e24474810505fd 0x2ba02dc0091152))))) (q (q (q (q (w 0xbfc18c872b0b06 0x185413f810506de 0x16c31a841509e2 0x185400887db117e) (w 0x22a401588d3008a 0xc0446840118012 0xae00488590022 0x2fa424f83610f15)) (q (w 0x304c162838101a2 0x4141f6851f0f02 0x197c2e080ac808b 0x16e304819d043e) (w 0x15945f480430665 0x1e0402282c50702 0x232c45f88750a3e 0x2445481051116))) (q (q (w 0x19742fd80ca808b 0x11445a885d09fa 0xad460b81cf062a 0x22a4082827f0c12) (w 0x16a022c4e50012 0x1c645a805b864a 0x4ec60940a789ca 0xeec06e40af8a3e)) (q (w 0x2bc60080a7077a 0x295434c8b7101a2 0x1b8437286e712d6 0x232c45f8875008a) (w 0x22a408284251116 0x13403840458012 0x22fc27280450976 0x24454888b1196)))) (q (q (q (w 0x1a6402c828a808b 0x23bc4748c310ede 0x282c36986d90db6 0x28ba026c10516e2) (w 0x1661b0862511d6 0xe043c081210545 0x11141a3805917d2 0xfb4082804d019e)) (q (w 0x1ee40da81f880b3 0x1ebc4e281d91516 0x2f6c34886d30ea2 0x1642b280831502) (w 0x22fc43a851d0916 0x44304888b1196 0x22a43ed8105095e 0x33f45f440598012))) (q (q (w 0xf8c39e8453009a 0x21d460084bf06be 0x244548105117e 0x6741a98d12809b) (w 0x33c0da854f0a9a 0x2a043698b71138a 0x16445a804d0aca 0x2444588cb1152)) (q (w 0x12bc00886090c5a 0x2812026c7db084a 0x1d440218be902b6 0x122c1c08bdb13ca) (w 0x1dc082851d0546 0xf8c52140598ace 0x159c02c8c0106be 0x22fc43a804d00ee)))))) (q (q (q (q (q (w 0x216400886451196 0x1094257802b1116 0x2445487db020a 0x18cc3988b48809b) (w 0x1f5c60b87890dce 0x12ec45a829d062a 0x1140268393073e 0x41401588590022)) (q (w 0x11600488a90fb6 0x136082827f1a35 0x1a640578065000d 0x13ac1c0804d0dce) (w 0xbbc08284bb0a3e 0x29c42c400785e2 0x22fc43a80070412 0x222c00886451152))) (q (q (w 0xac02280090fb6 0x1cc401183ea800f 0x1b84373896b0d32 0x12ec02cc04d0047) (w 0x196178810504fe 0x166082827f00b1 0xe4c038c3250539 0x1c03288b500b2)) (q (w 0x22fc43a804505e2 0x216400886451152 0xac3ed80091116 0x1160028156800f) (w 0x1a45b88059819e 0x305c18a8239053a 0x1cac374867f0e2a 0x414509844f0e66)))) (q (q (q (w 0x2445488bf04fe 0x185c2488493116a 0xac3ed80070966 0x348c45a40078022) (w 0x216400384890662 0x44015862d0012 0xc94002829c800f 0x16a410a40058c06)) (q (w 0x49433183730466 0x184c30c838f056a 0x1b84349872b0ed6 0x28e433b805302f2) (w 0x1961f6810504fe 0x16fc0ac83af0ee1 0x245c54b8663015a 0x272c1928609088a))) (q (q (w 0x15941bf40698306 0x1c0c395812106b6 0xc2c4e183470dc2 0x198c2fd86130126) (w 0x33c03482a50b7e 0x139446583ed0c12 0x29e00488a9064a 0x29c33b855900c9)) (q (w 0x22a445f84e5064a 0x2430488591196 0x30c4231802c80cb 0x1d0c47b8bdf0fae) (w 0xfb403285230e8a 0x232c45f88b50916 0xac44580110c8a 0x22a43ed827f000e))))) (q (q (q (q (w 0x1cac5a4402d8012 0x164082867700a6 0xb400284e51a02 0x1c01588590022) (w 0x1600488a90fb6 0xac0028c4f1135 0x702002c7db000e 0x198c69085bf009e)) (q (w 0x18c117806d002e 0x4940da827304c2 0x9fc304829b140a 0xb60c18325020a) (w 0x534104807b1abd 0x27c0b881f7018a 0x33c03482a500be 0x1a643d787b9005a))) (q (q (w 0x60c37086e712d6 0x22d4245804d064a 0x216432288cb117e 0x1f6c08280111116) (w 0xbc417680091152 0x19a016c4e50056 0x2814349869112d6 0x2445488bf00b6)) (q (w 0x5641d48070809f 0x13e5e4804f019e 0x139401684d3033a 0x1f6c44588590022) (w 0xb601582ef05da 0xbc43a786e90099 0x13c2858010809b 0x2cfc45a84d3033a)))) (q (q (q (w 0x232c45f802d009a 0x222c42c80110c8a 0x2445487db000e 0xac00282ef05da) (w 0x1409f889a800b 0x22a445f8875020a 0x1f6c00480110c8a 0x27fc5b840058056)) (q (w 0x1a4c348896b1146 0xfd45fc4007824a 0x2c140c740118706 0x2d02015ca9300ae) (w 0x8a016c7af0d2a 0x31bc15a8a13082a 0x1d0c1cc8cdf0266 0xafc3c486910da6))) (q (q (w 0x185413f86490812 0x12dc18b831909da 0x73c20480e88047 0x28543f185af164a) (w 0x10c1b086e90f42 0x19ac3b387330e62 0x4cc36483c50676 0x34408187890da6)) (q (w 0xc6418b802301ae 0x172430a84ed096e 0x1294469402384fe 0x22fc43a8023009b) (w 0x23443ed888b000a 0x216400488a9017a 0x16ec0998c6e8047 0x1a444b588f70436))))))) (q (q (q (q (q (q (w 0x2cc09283610d26 0x22fc269802b000e 0x9fc004888b1152 0x1413a86150fb6) (w 0x2445480bd11a2 0x63c07c8770800f 0xae2698011070e 0xac58284ff0745)) (q (w 0xae00280cf0106 0xac1e5800711a5 0x22d449980050412 0x27fa003c8590046) (w 0x13dc60b88e704ea 0x34dc37386db1266 0x1445f88751962 0x43ed80db10b2))) (q (q (w 0x1c44d80091152 0x2445481051116 0x1fdc69740058fb6 0x1e40185e30bd6) (w 0x12011c8e905fd 0x105c153402b812e 0x244c2278983052e 0x1ba433f88e91242)) (q (w 0x149c1b0874f0e86 0x21d446984ed0daa 0xfb400488a9117e 0x341c657404f9116) (w 0xac0278b750c12 0x244688aaf10b2 0xf54462404f9196 0x2b846304053932a)))) (q (q (q (w 0x23a4490886f0b1e 0x9fc0db81b9174e 0xe6c5b6405789da 0x1bc0f7878504b2) (w 0x2b84624844d0676 0x1dbc3a582b305fe 0x23a449086bf14aa 0x1b4c36c86db11de)) (q (w 0x159c1af8057053e 0xa7a02cc4ed04fe 0x114c399867f00ae 0x320a02bc4ed00b2) (w 0xb640b4810d03b6 0x1ee4257830914be 0x1d0c3b4873b1892 0x33c2b386b90e02))) (q (q (w 0xcec0378cd080b3 0x1b6452a876f089a 0x163c57082a7138a 0x23a449082b305fe) (w 0xd7c1b0805911de 0x9fc2b38aaf06ba 0x2344002805709da 0x21d445f80091152)) (q (w 0x12bc096844480b7 0x28bc6248053068e 0x29543a18059062a 0x114c39788e9121e) (w 0x159c0bb8aaf00b6 0x15c06784ed0c8a 0x2344445851d000a 0x21d445f80091152))))) (q (q (q (q (w 0x2abc42c85a51196 0xac027800911a2 0x16dc21c8166809f 0x325c2b485e3000e) (w 0x2abc003c1b10b2a 0x2344027800900af 0x1824050404f90b2 0x23a45a4863480b3)) (q (w 0x2cfc3a2874311ee 0x280423681ba80b7 0x125c0f3858680cb 0x2db42d5835f15ba) (w 0x16c31484bb00ca 0xfb427686150ef6 0x28c3a840678ace 0x5c0ac859b011e))) (q (q (w 0x34840b98059015a 0x6240708069025a 0x154202cc0ed064a 0x27140da81e110ce) (w 0x1ccc397867f0ede 0x110c2068a13089e 0x1642728ce306a6 0xfb4257833101da)) (q (w 0x1413f88cb0ace 0x1a600488a91116 0x27140f081e300e5 0x1e44374867f056a) (w 0x198c30986350f2a 0x162036c60904fe 0x28a419e407b854a 0x3543478779030e)))) (q (q (q (w 0x226c20786dd1582 0x13ac03685bf00f6 0x1a402d84e509ce 0x9fc2b383ed0c5a) (w 0x1403388d3064a 0x2445488cb1116 0x29a202dc875117e 0x16c0154067865a)) (q (w 0x234a02dc859009e 0x234a034c4b913b2 0x1b627284ed0502 0x1d0c319839904a9) (w 0xc1a041c7890da6 0xefc1e889310976 0x23a416a82cf08a6 0x1dec18c83170106))) (q (q (w 0x21d4026827f0c2a 0x24454806d0b92 0x2164027802b00b6 0x162464c8762809b) (w 0xd6433385510de6 0x25201bc01f006e 0x1612027c59f0b42 0x83c381839f05b6)) (q (w 0xd1c47187850ec6 0xdc02788d717da 0x41c43a87b900ea 0x942b380010212) (w 0x4e40ac888b0056 0x1340c480ed02a6 0x216418480051152 0x23440048aaf09be)))))) (q (q (q (q (q (w 0x1b64c9816880b7 0x1b0c16d890103dd 0x31243a787450dd2 0x1ee402d807504b6) (w 0x42408388bf10ea 0x4e4015888b0ace 0x1340c480ed02a6 0x216418480051152)) (q (w 0x23440048aaf09be 0x5a4190899280b7 0x137c076805b0076 0x1340c480fb0a3a) (w 0x2344557800510b2 0x20e46988cb0012 0x110425783471149 0x1f407140a1887e))) (q (q (w 0x28420e805b00f2 0x20c0318135025e 0x2abc00288d309da 0xfb400488a911a2) (w 0xac44588cb0ace 0x2e6c4ee8bce80b7 0x1340c480fb00b6 0x2344557800510b2)) (q (w 0x15c468405b8012 0x15e42c805b0012 0x236c05d82db0f35 0xe045b689610d3e) (w 0x16c2c58cee80b7 0x159c03a825b15ba 0x20e1f684ed0c52 0x16c334806f15b9)))) (q (q (q (w 0x21540bd84bb0d46 0xfb408481070a4e 0x18d202dc4ed0ace 0x1d140d788f70976) (w 0x18a4032808300b6 0xfb42768615004a 0x74430c822c80b7 0x23dc0f681ef004e)) (q (w 0x1c0c37486c30cfe 0x13ac2258ca10e16 0x159c084810704fe 0x30ba013c25b00ea) (w 0x1f940ae80ad0b82 0x338c1a9822517da 0x3b4192800900b2 0x1cc3a44083800a))) (q (q (w 0x12bc1528b3f0b7e 0x21401386090106 0x21d4054807504b6 0xfb428e862d117e) (w 0x22a4465888b0ace 0x4d40fa40278012 0xa941708157011a 0x1ee402f80ed0032)) (q (w 0xc940c480fb004e 0x298450e4027800a 0x304c17386290e86 0x4dc03182910692) (w 0x12e436e80cf0d1e 0x9c44d8485081e 0xfb42b3805b11a6 0x46c45f88751196))))) (q (q (q (q (w 0x424083802b01f6 0x1442c804d0312 0x24454888b00ae 0x1e6c2d740278a3a) (w 0xcfc37587150eca 0xf1a02dc35f0892 0x86c22d863315c2 0x1c0433f88f71242)) (q (w 0x16c1be870b0e06 0x18a403a861504fe 0x161a039c4ed07de 0x26d40dc831907a2) (w 0x16d438882cb17c2 0x9fc45f8875076e 0x2445484ed0b92 0x2e5c15e408d8c2a))) (q (q (w 0x3e43ac40a786b2 0x17a2057c0a7044e 0x2bc2da808d0792 0x70c039856500b6) (w 0x22fc43a84af0976 0x2a430a85c904fe 0x226c07683ef0c52 0x222c46984ed048a)) (q (w 0x1ce00488a9000a 0xfbc03988f910a9 0x185400488a91116 0x9fc02d407391a6) (w 0x2640a2895480b7 0x29c11383890eb2 0x147407d8053011a 0x185402d800501da)))) (q (q (q (w 0x21d445f85c909da 0x222c46982451136 0x14e2b480091152 0x14c02dc0670079) (w 0x12cc25d80ed0296 0x226c0c480fb095e 0x234c03987b9048a 0x2445480051116)) (q (w 0x2714570890080a7 0x1e24374867f1242 0x185402986350f2a 0x22fc43a88d309da) (w 0x244548109020e 0x14c00484a480a7 0x2164026802b004e 0x42c63c402780ae))) (q (q (w 0x243c026c76f062e 0x76c0b440538e5e 0x1d8c05180610f72 0xebc1cf87510ee2) (w 0x130409a83470072 0xd741af89670886 0xb3c2278453081a 0x24d44c0815900a6)) (q (w 0x22fc43a84af01da 0x226c276802705da 0x942b383ed0312 0x91446888cb012e) (w 0x22a4445800510b2 0x243201cc8d30012 0x1362768749009a 0x4b40958c530219)))))))) (q (q (q (q (q (q (q (w 0x13462484af0072 0x226c01382ed117e 0x244548189048a 0x232c012856707da) (w 0x1442c809711a6 0x18bc04340399116 0x1d0c01180cc809b 0x29940268c4911f6)) (q (w 0xc5419a8253092e 0x185417782f10ef6 0xbb445f88750072 0x234c0c484ed004e) (w 0xfb442c80091152 0x25c44588cb0ace 0xdc3dc4023800a 0x12bc44d887514be))) (q (q (w 0x226c07681591116 0x12bc01382ed000a 0x5640278642806f 0x424468803701da) (w 0x6244658023020e 0x9c1768097095e 0x1442c82451136 0x234c00488a91116)) (q (w 0x16c03c806c8073 0xdc3a880390076 0xbb425780ed1302 0x624122889b004e) (w 0x25c46988cb0a3a 0x42408380fb1116 0x22a400288590046 0x194a01bc8d10012)))) (q (q (q (w 0x7ac51a834b055e 0x8b4338806f114a 0x2b8408583c50d9a 0x1b0c49089ab0ede) (w 0x1d0c3a387490dd2 0xfb42768c490e9e 0x42408380250ace 0x1342d58bfe804b)) (q (w 0xdc17782f10c5e 0xfb42b38023004a 0x9c45f88751196 0x2445488d31116) (w 0x226a011c005012e 0x234c4458245000e 0x8c42c80091152 0x24408680f2800f))) (q (q (w 0xedc28d859b0ee2 0x22fc43a831516da 0xdda012c15911a6 0xa6c1af83e10052) (w 0x26ac4b0806f0372 0x1e740e8888f0cfe 0x236c4da81070f46 0x12cc25d80250ef6)) (q (w 0x13b445f8875095e 0xbc4177861504fe 0xbb400280ed126a 0x147444582451136) (w 0x9600488a911a6 0x26ac2d7856515d1 0x1d0c3a38921057e 0x13b403a83ef10aa))))) (q (q (q (q (w 0x1e044988b228053 0x1d9c354802902f6 0x1dec18c83c50d9a 0x1854276888b117e) (w 0x24942d7402991a6 0xde27683ef10aa 0x22c03c8d67002d 0xe2401b87b900b6)) (q (w 0x1b343b38671003e 0x147445f8875078a 0x91444d80ed0312 0xe646988a91116) (w 0xee4d186e311e9 0x166c026c03d01e5 0x50c01c83b70a36 0x14744c0815902a6))) (q (q (w 0x226c0c480ed126a 0x234c454888b048a 0x22fc3668671003e 0xf40b5403990ea) (w 0x2bd4045809f029a 0xedc01b87b904f2 0xf143b3803900aa 0x3ec08381090076)) (q (w 0xbbc17880250052 0x172400388d10c2a 0x91444d81890046 0x1408d88bf012e) (w 0x222c01382ed10b2 0x1e00488a911a6 0x273407b8ce31689 0x24557802705da)))) (q (q (q (w 0xcc2011c00711a2 0x1ea012c4af00b2 0xd0a014c325177e 0x304c4b082fb03a2) (w 0x1d412d82910692 0x13ac273856707da 0xde13f840f1582 0x5cc0b7839d06c5)) (q (w 0x2b3c0af81f68073 0x4ac0868089029e 0x121401b87b90072 0x21d401280291136) (w 0x18b428e82ed117e 0x8c0ca82f105de 0xac44588cb004e 0x21640038325000a))) (q (q (w 0xa600488a909ca 0x338c24380850105 0x2425780250662 0x18b400382ed0a3a) (w 0x216401580270046 0x6c4374025800a 0x2cfc3a787430dd2 0x191444588bf004a)) (q (w 0x9c01182f1000e 0x9fc00488a91196 0x744116401b8052 0x1d412d81ef03da) (w 0xa9424340378ace 0xdc464881ec8073 0x280c2168be118c2 0xe444d840f0efa)))))) (q (q (q (q (q (w 0xdc3dc805f0032 0x1ba4361894311d2 0x2cfc3a787450e86 0x6c07d8107004a) (w 0x22fc43a83250052 0xbc4177800705da 0x22a40138023032a 0x222c01585670012)) (q (w 0x1442c827f1196 0x17465581508033 0x29d200dc4e5064a 0x1c0ca8019022a) (w 0x9c1768859000a 0x6603e84a8800f 0x130c29f8ac31675 0x960a281288047))) (q (q (w 0x11fc26980230709 0x117469540238342 0xfc456e806516da 0x103c30a856700ea) (w 0x6aa013c0df096a 0x1ee404d80298132 0x2c1427f8393004e 0x68445f887509ca)) (q (w 0x232c0f988d1000a 0x22d413f840f1582 0xac00488a9000e 0x524051816c8073) (w 0x4c401c8539098e 0x140d0812f1796 0x2eaa01cc007116a 0x10456e81b508ba)))) (q (q (q (w 0x1ee4048807504b6 0x2e1c04e835717ee 0x5bc0b98143002e 0x6842b3804d14f2) (w 0x103c5608615000a 0x22fc00488a904fe 0x1c45a81f311a2 0x1ee201dc02b1196)) (q (w 0x14ac1c9802701fe 0x21d42728b050a5a 0x2b040f988d1117e 0x1c45a827f081e) (w 0x9e01580091152 0x10b43dc882d0e45 0xd1c1ab84af153a 0x7240478cf50542))) (q (q (w 0xec0a0830510ee 0x22a42078a7902de 0x4dc013802b0012 0x1c45a80050342) (w 0x112c46d403b9196 0x1c0c3cd87d306fa 0xfc456e845d0dc2 0x2b0430a856700ea)) (q (w 0x10613f840f0efa 0x83c020847b0f71 0xc54196803d065e 0x68445f81370076) (w 0x22d40f988d1000a 0x22a4465802b000e 0xee44d80390012 0xc5c2ec8263006d))))) (q (q (q (q (w 0x1b8435d872b0ed6 0xfc4032845d0082 0x103c560861504b6 0xde2b38add04fe) (w 0x2c144ab840301c1 0x1ee400c81410ffe 0x1445f8063006e 0x232c0158007116a)) (q (w 0x166a00cc0091152 0x1d401b4041898e 0x1040518203006f 0x9c005804d060a) (w 0xe400c81370076 0x222c45f80231136 0x7cc46880050342 0x232c0158007116a))) (q (q (w 0x234c0ef80091152 0x4c4691400b8056 0x2b41ed80408033 0x1b3c5c08bcf1732) (w 0x77c00c850b064a 0x22d401581970016 0x180a005c005000e 0x1423f80ef160a)) (q (w 0x2b200cc007116a 0x53c582820b08b2 0x1f404480b10ffe 0x226c01b87b901d6) (w 0x22a445f810d0032 0x140d080090056 0x1c45a81f311a2 0x234c0968d228013)))) (q (q (q (w 0x2c44588cb0012 0x77c0028007116a 0x943b840098056 0x15a42f5400b960a) (w 0x1c45a83fb0b2e 0x216400881c30016 0x2e00388b5000a 0x46073832f13dd)) (q (w 0x442da85690bd1 0x65c66c852b0a62 0x2c00388b5000a 0x2e00288590262) (w 0x135c66c8b050019 0x2a006c19717e2 0x24002800d025a 0x160018007116a))) (q (q (w 0x2c22003c105069d 0x6641c440098426 0x3628a8b368017 0x4649a82e1058d) (w 0x140cf867d10b1 0x8e00282008033 0x1c2012c00503f5 0x195c005402785c2)) (q (w 0x1082015c41906b2 0x2dec4684037800a 0x92201cc85b000a 0x2eca01cc039000a) (w 0x13b4003403b8c1a 0x4c008400787da 0x67c3ed4011800a 0xada020c00510b2))))))) (q (q (q (q (q (q (w 0x1c22027c8a314fa 0x9a029c0050396 0x140d1811f0026 0x960128858804f) (w 0x51c00b810f0711 0x15424a81530046 0x14c146811f0026 0x1430680c30ad2)) (q (w 0xf742e1801680af 0x27c0a1836b0116 0xb640ac850907ee 0x4c26980110476) (w 0x4600281a3023e 0x15a026cac90099 0x302a02bc8590306 0x1f942d3814f02c2))) (q (q (w 0x137401d8ac904ba 0x88c015823500aa 0x47c20c862d0306 0x216400980570072) (w 0x157a015c8a9000a 0xee040805106d6 0x1ee413c83f9016d 0x4142768859005a)) (q (w 0x234c25282d280a3 0x16d4029803b00a2 0xb1c44580250ad2 0x147424581570092) (w 0x10408d802b088e 0x219201dc005023e 0x4c2fd83350042 0xb4050831502ee)))) (q (q (q (w 0x13b425b800710b2 0x122c08f810500ee 0x159c08d84470a3a 0xec465888b07da) (w 0x9401580410072 0x50413d4007800a 0x5542a38b59014a 0x17f404981dd03ca)) (q (w 0x4c0c183250cc6 0x18242df8ce310b2 0xb1c01d800711a6 0x147424581570092) (w 0x10401584470236 0xb1a003c005023e 0x63c2f484a70b6a 0x56404a82790802))) (q (q (w 0x2164009819d0476 0x134c146856900a6 0x47c00388b5008a 0xbfc5b64021800a) (w 0x162c37488e90566 0x317c3b1870b0e02 0x774539827d068e 0x1ee404a83f1041e)) (q (w 0x22fc0608add0022 0x232c2b3810500ee 0x4c0ac87e504ba 0x11442c819d09a6) (w 0x8400388b5023e 0x10401580390c5a 0x46002888b004a 0xc5412d81cf0dbd))))) (q (q (q (q (w 0xa743dc84071026 0x182468080271792 0x232c42c801111a6 0x22d426980450042) (w 0xac082811f000e 0x1444580250082 0x460028b7a800f 0xa1a003c003000d)) (q (w 0x55410684e305f2 0x14007800700fe 0x4f45cf82c68043 0xb7c01e848d001a) (w 0x212408b836d0356 0xb941c48099000e 0x14181818301ca 0x9e00282fc801b))) (q (q (w 0xae43f8c3b0701 0x12bc25c895d11a1 0x18d2016c0071136 0x23dc01cc631193e) (w 0xee4679403b8d26 0x1a4494831905ae 0x191445f8105096e 0xea022c0050c2a)) (q (w 0x3554587802b0eb6 0xae3d586150a4a 0xe43c489210b5d 0x1854375875b0eca) (w 0x92c17280808077 0xec24780b709c6 0x1c29183df07ce 0x143d5811b0a3a)))) (q (q (q (w 0x1dfc01f81a88077 0x18543188589192e 0xad40e78a9a807f 0xddc2f8811d06ba) (w 0x25344d5842d0866 0xfc3ca878f0dd2 0x1dc003889b0692 0x1266618970807f)) (q (w 0x21ac15a81cb05e9 0x10c08081d30712 0x1ba434d894d0092 0x1d6c01c87950f1e) (w 0x148401f8b0f0702 0x74504803b09d2 0xac0bc87b904f2 0x222c24680770f56))) (q (q (w 0x60c02288a90446 0x22fc08d851d0c2a 0x2164009802d004a 0x1c44d88d11196) (w 0x6c292401d800a 0x5e43f487b88057 0x74469802b0073 0x232c42c8013005a)) (q (w 0x16a411f401d800a 0x162410e82f31562 0x11431886351152 0x4c01688bf0c2a) (w 0x226c46888cb10b2 0x24843a288f7000e 0x304020801d0e86 0x6c341401d800a)))))) (q (q (q (q (q (w 0xe44548105081e 0x234c24180050026 0x104003889b003a 0x232c42c8013005a) (w 0x1234018401b800a 0x216400d8007155e 0x232c020811b0a3a 0x2b2401483348037)) (q (w 0x71c0e5803d0712 0x140c082230026 0x60c28b804c803b 0xae0198a4e8053) (w 0x10408d82d30049 0x119c1d38ac8805b 0x2ae4272835d1a06 0x1ee2018c005162a))) (q (q (w 0x12bc0188179001a 0x60c2b380770236 0x141f6851d0606 0xb7c01e80b8801b) (w 0x2fc018c7b910ca 0x360028027001a 0x17fc23481790061 0x1c24681e50bf2)) (q (w 0xc0c445851d0236 0x1902013c005004e 0x2c04163859f02ca 0x9c0e5838906d2) (w 0x88c424800d019e 0xc0c2b3811b091a 0x4454851d11a2 0x222c1f680071136)))) (q (q (q (w 0x104012802d000a 0x18ac58840018036 0x23ec47782590c96 0x162451e8a911246) (w 0x216430a801d0aa2 0x2fc3dc80ab117e 0x12e400a8349068e 0x226c1f680770ace)) (q (w 0x3c5b7400d800e 0x15440df80f105ca 0x3e0028007091a 0x3c0e381cb0051) (w 0x1ee41a3800d11a6 0x46c28e80bf002a 0x159c03b862d07da 0x12e401281830026))) (q (q (w 0x1c44d888b10b2 0xa1c01e400d800a 0xcd40ba84e305f2 0x1ee4432808905ca) (w 0x11a45f381790712 0x222c10281e50bfe 0x147408d8007091a 0x183411181830026)) (q (w 0x1af45a0400f800a 0x740d487b909ca 0x123400781b50396 0x18b41f6851d0236) (w 0x222c003856710b2 0x9400680cf000a 0x169c5838158801b 0x2941c6400f8fca))))) (q (q (q (q (w 0x72c1c480810282 0x9440ed800f0aa2 0x7fc132809d0b82 0x1ee419283470042) (w 0xac4698291019e 0x22a4122840f107e 0x14740098183001a 0x18b41f685c90236)) (q (w 0x942b3807710b2 0x222c003889b0972 0x10400d8001000a 0x88a000c0030182) (w 0x140f2400d800a 0x560028184801f 0x4a00dc0050395 0x141084013800a))) (q (q (w 0x8600282f2803b 0xa32013c00504dd 0x141444029800a 0xb600281bc8057) (w 0x712018c005033d 0x6418d4005800a 0x308451f82e28033 0x402540338aba)) (q (w 0xe45d180248073 0x20cc22b82e88077 0xfec06383870a7e 0x16dc00b8023058e) (w 0x4c0ce8cd90066 0x183406185690052 0x2e8c42c803b1746 0x46c66d40178072)))) (q (q (q (w 0x5c1608011000e 0x232a00bc0190072 0x5e00b88570022 0x175200cc27d001d) (w 0x92011cd1715b6 0x69c4684025806e 0x7cc0e688588053 0xa601c80010052)) (q (w 0x2fda019c0fd18b1 0xe2401a83f3004e 0xdb41b383910056 0x9e0c88013001a) (w 0x4644580111095 0x5c015c5c9004d 0x18340e785a90ac6 0x6d40098018806b))) (q (q (w 0x31142a080cf0e2e 0x173c33884f5061a 0xdec1be834d0692 0x1e3c361894d1356) (w 0x159c00080c10f2a 0x1f6c03b88bf002e 0xd7401380198062 0x236c2d485ab0ac6)) (q (w 0x111c2e4887b1562 0xe407a80170c2a 0x18340088029000e 0xc42c80310fb6) (w 0x74c0e7892111de 0x18540154027804a 0xe442c8029002e 0x73c2d485630006))))))))) (q (q (q (q (q (q (w 0x150438b402b8c1a 0x4941bd8d430852 0x1e543c7869b1356 0x16a42b1835d0056) (w 0x159c01486150182 0x1c07a860d002e 0x216401887db00ee 0x74c0e780110006)) (q (w 0x9c15582af004a 0xf8c1de8ae68057 0x250c52a88e109ea 0x159c09286930d2e) (w 0x109c318403780ee 0x31842a0858d0eee 0xdc06c80d31a86 0x1cec161403b83a6))) (q (q (w 0x1dbc019806b024e 0x1e4434d86c31356 0x193401d87950f1e 0xc5c15782ab0056) (w 0x406081d3004e 0x159c0148615088e 0x1c07a88bf002e 0x216401887db00ee)) (q (w 0x248400880250006 0x292c2e7802e804f 0x1c9c39186c314aa 0xae2b3834d0862) (w 0x1b34649858d0c61 0xaa01dc6710cd6 0xd9400c402b81b2 0xac334803b0df6)))) (q (q (q (w 0x16ac08085f10506 0x236c66282b70562 0x111c060887b1562 0xa400b8615004a) (w 0x216401887db117e 0x1c07a80110006 0x66013892111de 0x2ddc3df80150711)) (q (w 0x2b24206816f002b 0x1834001801f0056 0x3f4080803a8057 0x292c12c8d16807b) (w 0x1a5c4a186bf085e 0xfe03b81250d26 0x34007801b0711 0x10c01f80cf0026))) (q (q (w 0x9f42f882850076 0x5c060803d056a 0x3e01887db117e 0x292c009ca0f0039) (w 0xac00787950d86 0x185431686450b56 0x22fc00b85670052 0x1f6c03b800701ea)) (q (w 0x4401288590062 0xc28280011266 0xc5401388ef0072 0x6e00c8319062e) (w 0x6b43938c9111b1 0x52015c7770862 0x5bc156802b081a 0xd3406c8ac9006e))))) (q (q (q (q (w 0x111c32280c1003e 0x22fc30685670c5a 0x1f6c03b800701ea 0x4401288590062) (w 0xc28280011266 0xc5c18a80270072 0x248400d864d0032 0x5600b80290c2a)) (q (w 0x1dcc0f5802d0ba5 0xdf43858a210d86 0x5400783e3077a 0x1dc00380f50ace) (w 0x9442c80310fb6 0x9c47780030022 0x193400c8319062e 0xa430a89210036))) (q (q (w 0xfa427a400f802e 0xd3406c802f18e2 0x292c64886af003a 0x1e3c361894d1356) (w 0x6c326800f0f2a 0x24840138019062e 0x185422380010182 0x22fc00b85670052)) (q (w 0x1f6c03b800701ea 0x9400188590062 0xf8c011400f8022 0x364017843315fe) (w 0xc3c01d4015869a 0x74c2b3801518c2 0x16e4218401983a2 0x6e1a680d906f6)))) (q (q (q (w 0xc3423783e318ad 0x19c42a08715081a 0x1ba415980fb0036 0x185455887a30f36) (w 0xa0c18b80770ace 0x3040e980350032 0x1c7428288bf0c1a 0x6cc34880330ed2)) (q (w 0x185400787890e02 0xa4003803901ea 0x216401887db00ee 0x5c00885670006) (w 0x10ac0234019804a 0x18c462f8ae70ef2 0x16ac2e685cf1886 0x4a00dc5670c2a))) (q (q (w 0x95c03b8567002a 0x26cc57940139496 0x6c0098283062e 0x1da401980191496) (w 0x1a4435c87010e3a 0x1f6c03b800f0f12 0xc45f88590062 0xa430a80f50022)) (q (w 0x5c0608007004a 0x34c674887a801f 0x3c4544013820a 0x49c39d8c5c802b) (w 0x1c0438e876911c2 0x3043c486910d72 0x1dc00b85670002 0x19541368aa48033)))))) (q (q (q (q (w 0x1ee42fb84550aea 0x3343c18763009e 0x29840e782830b52 0xadc1598ab106ba) (w 0x6447789211146 0x4c3bd84e509e2 0x46c24485c90182 0x22fc03b8add020a)) (q (w 0x54557889b113a 0x5c01285670082 0x3c00380390022 0x85c4d787748027) (w 0x159c01082590012 0xcc0358d048013 0x1e543c8869b0ede 0x192c56d80090c66))) (q (q (w 0x23a430e844f05fe 0x1854082811111de 0x103c2b3807715ba 0x304400c4009862e) (w 0x226c45f80130012 0x414557889d15ba 0x1c0208077002a 0x942b3800f0182)) (q (w 0x260018011002e 0x3e2448d2310b1 0x7c42fd80050015 0x9400682d314de) (w 0x140c30580410236 0x400488b511a6 0x1400788d2800b 0x1c020811b116a)))) (w 0x180090002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z847 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z873 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1050 := (m.upC 20 0 [22, 28] (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1061 := (m.upC 20 1 [21, 16] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1064 := (m.upC 20 1 [21, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 16] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1068 := (m.upC 20 1 [22, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1144 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 19 0 (by decide))
  have Z3901 := (m.pairC 7 0 25 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 35 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3908 := (m.pairC 7 0 42 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 59 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3923 := (m.pairC 11 0 25 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 35 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3930 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 52 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 1 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 59 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z3981 := (m.pairC 16 0 19 0 (by decide))
  have Z3982 := (m.pairC 16 1 19 0 (by decide))
  have Z3983 := (m.pairC 16 0 25 0 (by decide))
  have Z3984 := (m.pairC 16 1 25 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4006 := (m.pairC 16 0 52 1 (by decide))
  have Z4008 := (m.pairC 16 1 52 1 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 59 0 (by decide))
  have Z4012 := (m.pairC 16 1 59 0 (by decide))
  have Z4013 := (m.pairC 16 0 61 0 (by decide))
  have Z4014 := (m.pairC 16 1 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4017 := (m.pairC 19 0 25 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4020 := (m.pairC 19 0 32 0 (by decide))
  have Z4022 := (m.pairC 19 0 35 0 (by decide))
  have Z4023 := (m.pairC 19 0 41 0 (by decide))
  have Z4024 := (m.pairC 19 0 42 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4028 := (m.pairC 19 0 52 0 (by decide))
  have Z4029 := (m.pairC 19 0 52 1 (by decide))
  have Z4030 := (m.pairC 19 0 55 0 (by decide))
  have Z4031 := (m.pairC 19 0 59 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4035 := (m.pairC 25 0 31 0 (by decide))
  have Z4036 := (m.pairC 25 0 32 0 (by decide))
  have Z4037 := (m.pairC 25 0 32 1 (by decide))
  have Z4038 := (m.pairC 25 0 35 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4040 := (m.pairC 25 0 42 0 (by decide))
  have Z4041 := (m.pairC 25 0 47 0 (by decide))
  have Z4044 := (m.pairC 25 0 52 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4047 := (m.pairC 25 0 59 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 52 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 1 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 41 0 (by decide))
  have Z4082 := (m.pairC 32 1 41 0 (by decide))
  have Z4083 := (m.pairC 32 0 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 0 52 1 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 52 1 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 52 1 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4135 := (m.pairC 47 0 52 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 1 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 59 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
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
  intro h15 h27 h28 h32 h44 h58 h59 h64 h78 h79 h92 h100 h114 h115 h122 h128 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u113 := (R u121 (R u115 (R u114 Z2516 114) 115) 121)
  have good : Claims4 f s2596218 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4000,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u85 Z1061 85),Z2057,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨(R Z191 u100 100),(R Z4103 u100 100),(R Z191 u100 100),(R Z191 u100 100)⟩,(R u57 Z1242 57),Z2265,Z3341⟩,⟨(R u27 Z520 27),(R u78 Z1538 78),Z2413,Z3652⟩,⟨(R u79 (R u78 Z805 78) 79),(R u37 (R Z1888 u5 5) 37),(R u37 (R u21 Z2720 21) 37),Z3854⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4025,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u85 Z1106 85),(R u121 Z2106 121),(R u121 Z3137 121)⟩,⟨⟨(R u79 Z343 79),Z4124,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u92 Z1315 92),(R u101 Z2311 101),Z3469⟩,⟨Z576,(R u79 Z1587 79),Z2444,Z3710⟩,⟨Z822,Z1931,(R u114 Z2797 114),Z3885⟩⟩,⟨⟨⟨Z87,(R Z4047 u60 60),Z87,Z87⟩,(R u85 Z1158 85),(R Z2167 u122 122),(R Z3209 u122 122)⟩,⟨⟨(R u65 Z437 65),(R Z4157 u60 60),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u92 Z1436 92),(R Z2354 u14 14),Z3514⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 (R u65 Z1692 65) 101),(R (R Z2511 u50 50) u51 51),Z3756⟩,⟨(R u114 Z924 114),(R u37 Z1971 37),(R u115 Z2850 115),Z3921⟩⟩,⟨⟨⟨Z139,(R Z4080 u100 100),Z139,Z139⟩,Z1214,Z2211,(R Z3262 u128 128)⟩,⟨(R u78 Z486 78),(R u85 Z1481 85),(R u78 Z2375 78),Z3574⟩,⟨(R u79 Z762 79),Z1774,(R u115 (R Z2644 u113 113) 115),Z3821⟩,⟨Z990,Z2016,Z2897,Z3981⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4010,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u85 Z1066 85),(R Z2062 u100 100),(R u121 (R u115 Z3036 115) 121)⟩,⟨⟨(R u78 Z284 78),(R Z4110 u100 100),(R u78 Z284 78),(R u78 Z284 78)⟩,(R u121 Z1271 121),(R Z2273 u100 100),Z3408⟩,⟨(R u27 Z532 27),(R u78 Z1542 78),(R u79 Z2417 79),Z3658⟩,⟨(R u79 Z809 79),(R u101 Z1894 101),Z2753,Z3873⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4031 u60 60),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u85 Z1110 85),Z2126,(R u121 Z3150 121)⟩,⟨⟨Z353,(R Z4130 u60 60),Z353,Z353⟩,(R Z1339 u122 122),(R u101 Z2320 101),Z3473⟩,⟨(R (R Z591 u28 28) u44 44),(R u79 Z1599 79),(R (R Z2461 u44 44) u64 64),Z3716⟩,⟨(R u21 (R u1 Z842 1) 21),(R u101 Z1935 101),Z2806,Z3900⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4066 u32 32),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u85 Z1168 85),Z2185,Z3227⟩,⟨⟨(R u65 Z449 65),Z4161,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u92 Z1440 92),Z2361,Z3521⟩,⟨(R u78 Z704 78),Z1723,(R u114 Z2586 114),Z3761⟩,⟨(R u114 Z928 114),(R u101 Z1985 101),Z2859,Z3926⟩⟩,⟨⟨⟨Z151,Z4084,Z151,Z151⟩,Z1218,Z2219,Z3319⟩,⟨Z495,(R u85 Z1493 85),Z2385,Z3579⟩,⟨(R u79 Z767 79),Z1809,(R u115 (R u114 Z2674 114) 115),Z3826⟩,⟨(R Z1010 u28 28),Z2023,(R Z2910 u128 128),(R Z3987 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4014,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u21 Z1077 21),(R u57 Z2070 57),(R (R Z3099 u122 122) u128 128)⟩,⟨⟨(R u78 Z291 78),Z4114,(R u78 Z291 78),(R u78 Z291 78)⟩,Z1294,(R u37 Z2278 37),Z3432⟩,⟨(R u79 Z545 79),(R u78 Z1546 78),(R u79 Z2424 79),Z3665⟩,⟨(R u79 Z813 79),(R u101 (R Z1904 u69 69) 101),(R Z2776 u50 50),Z3877⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4036,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1129,(R (R Z2141 u44 44) u58 58),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,(R (R (R u27 Z1363 27) u28 28) u59 59),Z2330,Z3495⟩,⟨(R u92 Z607 92),(R u92 Z1638 92),Z2472,Z3722⟩,⟨(R u85 (R u65 Z868 65) 85),(R u101 Z1939 101),(R Z2832 u51 51),(R Z3906 u100 100)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4070 u32 32),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1180,(R (R Z2194 u44 44) u59 59),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z462,(R Z4165 u60 60),Z462,Z462⟩,(R u92 (R Z1444 u91 91) 92),Z2367,Z3545⟩,⟨(R u78 Z719 78),(R Z1737 u50 50),(R (R u114 (R Z2592 u113 113) 114) u122 122),Z3767⟩,⟨(R u27 Z941 27),(R u101 Z1995 101),Z2875,Z3930⟩⟩,⟨⟨⟨Z158,Z4095,Z158,Z158⟩,Z1223,Z2250,Z3325⟩,⟨(R u78 Z502 78),Z1518,Z2394,Z3613⟩,⟨(R u79 Z774 79),Z1822,(R u115 Z2680 115),Z3830⟩,⟨(R u92 Z1017 92),Z2030,(R u57 Z2928 57),Z3992⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4020,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u21 Z1082 21),(R u121 Z2093 121),(R u57 Z3112 57)⟩,⟨⟨(R u79 Z331 79),Z4120,(R u79 Z331 79),(R u79 Z331 79)⟩,(R (R Z1311 u28 28) u58 58),Z2299,Z3437⟩,⟨(R Z562 u91 91),(R u27 Z1571 27),(R u79 Z2428 79),Z3675⟩,⟨(R u78 Z817 78),(R u37 Z1908 37),(R u114 Z2792 114),Z3881⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4040,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u21 Z1140 21),Z2154,Z3192⟩,⟨⟨Z405,Z4140,Z405,Z405⟩,(R u92 Z1431 92),Z2341,Z3508⟩,⟨Z618,(R u37 (R u1 Z1666 1) 37),(R Z2484 u128 128),Z3745⟩,⟨Z897,(R u37 Z1959 37),Z2840,(R Z3915 u60 60)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4076 u32 32) u60 60),(R u65 Z127 65),(R u65 Z127 65)⟩,Z1195,Z2198,(R Z3258 u128 128)⟩,⟨Z474,(R u21 Z1456 21),(R u78 Z2371 78),Z3568⟩,⟨(R u78 Z723 78),(R u114 Z1758 114),(R u115 Z2639 115),Z3810⟩,⟨(R u115 Z972 115),(R u101 Z1999 101),(R Z2884 u64 64),Z3936⟩⟩,⟨⟨⟨Z172,Z4099,Z172,Z172⟩,Z1228,Z2256,Z3333⟩,⟨Z509,Z1530,(R Z2408 u15 15),Z3642⟩,⟨Z795,Z1841,(R u114 Z2688 114),Z3835⟩,⟨Z1038,Z2047,(R u121 Z2938 121),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4006,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u85 Z1062 85),(R Z2058 u100 100),(R u121 Z3026 121)⟩,⟨⟨(R Z192 u100 100),(R Z4104 u100 100),(R Z192 u100 100),(R Z192 u100 100)⟩,(R u57 (R u27 Z1248 27) 57),Z2268,Z3384⟩,⟨Z521,Z1539,Z2414,Z3653⟩,⟨(R u79 (R u78 Z806 78) 79),(R u101 Z1889 101),(R u101 (R u85 Z2736 85) 101),Z3861⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4028,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u85 Z1107 85),Z2112,(R u121 Z3138 121)⟩,⟨⟨(R u79 Z344 79),Z4127,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u92 Z1316 92),(R u101 Z2313 101),Z3470⟩,⟨(R (R Z588 u28 28) u44 44),Z1588,(R (R Z2456 u44 44) u64 64),Z3712⟩,⟨Z823,(R u101 Z1932 101),(R u114 Z2798 114),Z3886⟩⟩,⟨⟨⟨Z88,Z4048,Z88,Z88⟩,(R u85 Z1159 85),(R Z2168 u122 122),(R (R Z3210 u122 122) u128 128)⟩,⟨⟨(R u65 Z440 65),Z4158,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u92 Z1437 92),Z2356,Z3515⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 (R u65 Z1698 65) 101),(R u114 Z2579 114),Z3758⟩,⟨(R u114 Z925 114),(R u37 Z1972 37),(R u115 Z2851 115),Z3922⟩⟩,⟨⟨⟨Z141,Z4081,Z141,Z141⟩,Z1215,Z2214,Z3263⟩,⟨Z489,(R u85 Z1484 85),Z2376,Z3575⟩,⟨(R u79 Z763 79),(R Z1788 u51 51),(R u115 (R Z2646 u113 113) 115),Z3823⟩,⟨Z992,Z2017,(R Z2907 u128 128),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4011 u60 60),(R u65 Z19 65),(R u65 Z19 65)⟩,(R u85 Z1068 85),(R Z2063 u100 100),(R u121 Z3037 121)⟩,⟨⟨(R u78 Z287 78),(R (R Z4111 u60 60) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,(R u121 Z1280 121),(R Z2274 u100 100),Z3412⟩,⟨(R Z534 u15 15),(R u78 Z1543 78),(R u79 Z2418 79),Z3660⟩,⟨(R u79 Z810 79),(R u101 Z1895 101),Z2767,Z3874⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4032,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u85 Z1111 85),Z2135,Z3155⟩,⟨⟨Z376,Z4131,Z376,Z376⟩,(R u27 Z1352 27),(R u101 Z2322 101),Z3475⟩,⟨(R u92 Z594 92),(R Z1601 u91 91),Z2462,Z3718⟩,⟨(R u21 (R u1 Z847 1) 21),(R u101 Z1936 101),Z2814,Z3901⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4067 u32 32) u100 100),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u85 Z1169 85),Z2188,Z3231⟩,⟨⟨(R u65 Z450 65),(R Z4162 u60 60),(R u65 Z450 65),(R u65 Z450 65)⟩,(R u92 (R Z1441 u91 91) 92),(R u78 Z2362 78),Z3522⟩,⟨(R u78 Z705 78),Z1725,(R (R u114 (R Z2588 u113 113) 114) u122 122),Z3762⟩,⟨(R u114 Z929 114),(R u101 Z1986 101),Z2862,Z3927⟩⟩,⟨⟨⟨Z155,Z4085,Z155,Z155⟩,Z1219,Z2220,Z3321⟩,⟨(R u78 Z496 78),Z1496,Z2387,Z3591⟩,⟨(R u79 Z771 79),(R u115 Z1810 115),(R u115 (R u114 Z2675 114) 115),Z3827⟩,⟨(R Z1013 u28 28),Z2025,(R Z2911 u128 128),(R Z3988 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4016,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u21 Z1078 21),(R u57 Z2074 57),Z3105⟩,⟨⟨(R u78 Z293 78),Z4115,(R u78 Z293 78),(R u78 Z293 78)⟩,Z1296,(R u37 Z2281 37),Z3433⟩,⟨Z547,Z1548,Z2425,Z3666⟩,⟨(R u78 Z814 78),Z1905,(R Z2778 u50 50),Z3878⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4037,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u21 Z1130 21),(R (R Z2143 u44 44) u58 58),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z402,Z4137,Z402,Z402⟩,(R (R (R u27 Z1364 27) u28 28) u59 59),Z2332,Z3500⟩,⟨(R u92 Z610 92),(R u92 Z1644 92),Z2474,Z3724⟩,⟨(R u85 (R u65 Z873 65) 85),(R u101 Z1941 101),(R u115 Z2837 115),Z3907⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4073 u32 32),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1182,(R (R Z2195 u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z463,(R Z4166 u60 60),Z463,Z463⟩,(R u92 (R Z1445 u91 91) 92),(R u78 Z2368 78),Z3563⟩,⟨(R u78 Z720 78),(R u114 Z1755 114),(R (R u114 Z2593 114) u122 122),Z3769⟩,⟨(R u27 Z944 27),(R u101 Z1996 101),(R Z2880 u64 64),Z3931⟩⟩,⟨⟨⟨Z159,Z4096,Z159,Z159⟩,Z1225,Z2252,Z3327⟩,⟨(R u78 Z503 78),(R (R Z1521 u14 14) u32 32),Z2399,Z3632⟩,⟨(R u79 Z775 79),Z1828,(R u115 Z2682 115),Z3831⟩,⟨(R u92 Z1020 92),Z2031,(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z3993 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4022 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u21 Z1083 21),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨⟨Z333,(R Z4121 u60 60),Z333,Z333⟩,(R (R Z1312 u28 28) u58 58),(R u101 Z2304 101),Z3439⟩,⟨Z565,(R (R Z1577 u15 15) u32 32),Z2429,Z3680⟩,⟨(R u78 Z818 78),(R u37 Z1910 37),Z2793,Z3882⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4041,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u21 Z1142 21),Z2158,(R (R Z3205 u122 122) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4154,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u92 Z1432 92),Z2343,Z3509⟩,⟨(R (R (R Z639 u5 5) u14 14) u15 15),(R u37 (R u1 Z1672 1) 37),(R Z2485 u128 128),Z3746⟩,⟨(R Z906 u50 50),(R u37 Z1960 37),Z2841,Z3916⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4077 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1201,Z2201,(R Z3259 u128 128)⟩,⟨Z475,Z1470,Z2372,Z3569⟩,⟨(R u79 Z753 79),(R Z1760 u100 100),(R u115 (R Z2641 u113 113) 115),Z3816⟩,⟨(R u115 Z981 115),(R u101 Z2000 101),(R Z2885 u64 64),(R Z3937 u60 60)⟩⟩,⟨⟨⟨Z173,Z4100,Z173,Z173⟩,Z1230,Z2259,Z3335⟩,⟨Z512,(R u78 Z1532 78),Z2409,Z3644⟩,⟨(R (R (R Z798 u14 14) u15 15) u32 32),(R Z1842 u44 44),(R u37 (R u21 Z2710 21) 37),Z3837⟩,⟨(R u21 Z1050 21),Z2051,(R u121 Z2940 121),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4008,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u85 Z1064 85),(R Z2059 u100 100),(R u121 (R u115 Z3027 115) 121)⟩,⟨⟨(R Z193 u100 100),(R Z4105 u100 100),(R Z193 u100 100),(R Z193 u100 100)⟩,(R u57 (R u27 Z1251 27) 57),(R Z2270 u100 100),Z3397⟩,⟨(R u27 Z522 27),(R u78 Z1540 78),(R u79 Z2415 79),Z3654⟩,⟨(R u79 (R u78 Z807 78) 79),(R u101 Z1890 101),(R u101 (R u85 Z2742 85) 101),Z3866⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4029,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u85 Z1108 85),Z2117,(R u121 Z3143 121)⟩,⟨⟨(R u79 Z346 79),Z4128,(R u79 Z346 79),(R u79 Z346 79)⟩,(R u92 Z1325 92),(R u101 Z2316 101),Z3471⟩,⟨(R (R Z589 u28 28) u44 44),(R u79 Z1589 79),(R (R Z2458 u44 44) u64 64),Z3713⟩,⟨Z830,(R u101 Z1933 101),Z2799,Z3895⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4049,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u85 Z1166 85),(R Z2169 u122 122),Z3211⟩,⟨⟨(R u65 Z443 65),Z4159,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u92 Z1438 92),Z2358,Z3517⟩,⟨(R u79 (R u78 Z648 78) 79),(R u101 (R u65 Z1703 65) 101),(R u114 Z2580 114),Z3759⟩,⟨Z926,(R u37 Z1974 37),Z2852,Z3923⟩⟩,⟨⟨⟨Z149,Z4082,Z149,Z149⟩,Z1216,Z2217,Z3317⟩,⟨(R u78 Z491 78),(R u85 Z1487 85),Z2382,Z3577⟩,⟨(R u79 Z764 79),(R Z1791 u51 51),Z2647,Z3824⟩,⟨Z993,Z2019,Z2908,Z3983⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4012 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u85 (R Z1075 u69 69) 85),Z2064,(R u121 (R u115 Z3039 115) 121)⟩,⟨⟨(R u78 Z288 78),(R Z4112 u100 100),(R u78 Z288 78),(R u78 Z288 78)⟩,(R Z1282 u91 91),(R Z2275 u100 100),Z3415⟩,⟨(R u79 Z539 79),Z1544,Z2420,Z3661⟩,⟨(R u79 Z811 79),(R u101 Z1896 101),Z2768,Z3875⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4033,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u85 Z1112 85),(R (R Z2138 u44 44) u58 58),Z3158⟩,⟨⟨Z382,Z4132,Z382,Z382⟩,(R u27 Z1353 27),Z2325,Z3488⟩,⟨(R u92 Z601 92),(R u92 Z1633 92),Z2466,Z3719⟩,⟨(R u21 (R u1 Z849 1) 21),(R u101 Z1937 101),Z2815,(R Z3903 u32 32)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4068 u32 32),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u85 Z1170 85),(R (R Z2191 u44 44) u59 59),(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z455,Z4163,Z455,Z455⟩,(R u92 (R Z1442 u91 91) 92),(R u78 Z2365 78),Z3524⟩,⟨(R u78 Z706 78),Z1727,(R (R u114 (R Z2589 u113 113) 114) u122 122),Z3763⟩,⟨Z930,(R u101 Z1987 101),Z2863,(R Z3928 u100 100)⟩⟩,⟨⟨⟨Z156,Z4086,Z156,Z156⟩,Z1220,Z2221,Z3322⟩,⟨(R u78 Z498 78),Z1500,Z2388,Z3598⟩,⟨(R u79 Z772 79),(R u115 Z1811 115),(R u115 (R u114 Z2677 114) 115),Z3828⟩,⟨(R Z1014 u28 28),Z2028,(R u57 Z2924 57),Z3990⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4017,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u21 Z1080 21),(R u57 Z2076 57),(R u57 Z3106 57)⟩,⟨⟨(R Z296 u69 69),Z4118,(R Z296 u69 69),(R Z296 u69 69)⟩,Z1305,(R u37 Z2287 37),Z3434⟩,⟨(R u79 Z551 79),Z1553,(R u79 Z2426 79),Z3668⟩,⟨(R u78 Z815 78),(R u37 Z1906 37),(R u114 Z2790 114),Z3879⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4038 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u21 Z1131 21),Z2145,(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z403,(R Z4138 u60 60),Z403,Z403⟩,(R (R (R u27 Z1365 27) u28 28) u59 59),Z2335,Z3501⟩,⟨(R u92 Z611 92),(R Z1656 u128 128),Z2479,Z3737⟩,⟨Z883,Z1957,(R u115 Z2838 115),Z3908⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4074 u32 32),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1188,(R Z2196 u59 59),Z3251⟩,⟨⟨Z469,Z4167,Z469,Z469⟩,Z1447,Z2369,Z3564⟩,⟨(R u78 Z721 78),Z1756,(R u115 Z2626 115),Z3773⟩,⟨(R Z959 u51 51),(R u101 Z1997 101),(R Z2881 u64 64),Z3934⟩⟩,⟨⟨⟨Z160,(R Z4097 u60 60),Z160,Z160⟩,Z1226,Z2253,Z3328⟩,⟨(R u78 Z504 78),(R (R Z1524 u14 14) u32 32),(R Z2404 u15 15),Z3635⟩,⟨(R u79 Z776 79),(R Z1839 u44 44),(R u114 Z2684 114),Z3832⟩,⟨(R u92 Z1023 92),Z2045,(R u121 Z2935 121),(R Z3994 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4023,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u21 Z1085 21),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨⟨(R u79 Z334 79),Z4122,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1313 u58 58),(R u101 Z2307 101),Z3447⟩,⟨Z566,(R u79 Z1582 79),Z2435,Z3707⟩,⟨(R u78 Z819 78),(R u37 Z1911 37),Z2794,Z3883⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u21 Z1144 21),(R Z2164 u122 122),(R (R Z3206 u122 122) u128 128)⟩,⟨⟨Z429,Z4155,Z429,Z429⟩,(R u92 Z1433 92),Z2346,Z3510⟩,⟨(R (R (R Z640 u5 5) u14 14) u15 15),(R u37 (R u1 Z1677 1) 37),(R Z2486 u128 128),Z3749⟩,⟨(R Z908 u50 50),(R u37 Z1969 37),Z2842,Z3917⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4078 u32 32),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1203 u32 32),Z2203,(R Z3260 u128 128)⟩,⟨Z479,(R u85 Z1475 85),(R u78 Z2373 78),Z3570⟩,⟨(R u79 Z754 79),Z1765,(R u115 (R Z2642 u113 113) 115),Z3817⟩,⟨(R Z983 u91 91),Z2009,Z2888,Z3938⟩⟩,⟨⟨⟨Z178,Z4101,Z178,Z178⟩,Z1235,Z2261,Z3337⟩,⟨(R u27 Z515 27),Z1533,Z2411,Z3645⟩,⟨(R (R (R Z801 u14 14) u15 15) u32 32),(R Z1843 u44 44),(R u37 (R u21 Z2716 21) 37),Z3840⟩,⟨(R u21 (R Z1059 u5 5) 21),Z2052,(R u121 Z2941 121),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4009,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u85 Z1065 85),(R Z2060 u100 100),(R u121 Z3028 121)⟩,⟨⟨Z247,(R Z4108 u100 100),Z247,Z247⟩,(R u121 Z1268 121),(R Z2271 u100 100),Z3401⟩,⟨(R u27 Z528 27),Z1541,Z2416,Z3656⟩,⟨(R u79 Z808 79),(R u101 Z1891 101),(R u101 (R u85 Z2746 85) 101),Z3868⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4030,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u85 Z1109 85),Z2124,(R u121 Z3144 121)⟩,⟨⟨(R Z349 u69 69),Z4129,(R Z349 u69 69),(R Z349 u69 69)⟩,(R u92 Z1328 92),(R u101 Z2317 101),Z3472⟩,⟨(R (R Z590 u28 28) u44 44),(R u79 Z1595 79),(R (R Z2460 u44 44) u64 64),Z3715⟩,⟨(R u21 (R u1 Z836 1) 21),(R u101 Z1934 101),Z2803,Z3898⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4065 u32 32),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u85 Z1167 85),Z2170,Z3226⟩,⟨⟨(R u65 Z446 65),Z4160,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u92 Z1439 92),(R u78 Z2359 78),Z3519⟩,⟨(R u78 Z651 78),Z1712,(R u114 Z2583 114),Z3760⟩,⟨(R u114 Z927 114),Z1983,Z2856,(R Z3925 u32 32)⟩⟩,⟨⟨⟨Z150,Z4083,Z150,Z150⟩,Z1217,Z2218,Z3318⟩,⟨(R u78 Z492 78),(R u85 Z1490 85),Z2383,Z3578⟩,⟨(R u79 Z765 79),(R u115 Z1808 115),Z2666,Z3825⟩,⟨Z1001,Z2022,(R Z2909 u128 128),Z3984⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4013,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1076,(R u57 Z2067 57),(R u92 Z3098 92)⟩,⟨⟨(R u78 Z290 78),(R Z4113 u100 100),(R u78 Z290 78),(R u78 Z290 78)⟩,Z1288,Z2276,Z3427⟩,⟨(R u79 Z543 79),(R u78 Z1545 78),(R u79 Z2421 79),Z3663⟩,⟨(R u79 Z812 79),(R u101 Z1898 101),Z2769,Z3876⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4035 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1128,(R (R Z2140 u44 44) u58 58),Z3178⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,(R u27 Z1358 27),Z2329,Z3491⟩,⟨(R u92 Z605 92),(R u92 Z1637 92),Z2468,Z3721⟩,⟨(R u85 (R u65 Z862 65) 85),(R u101 Z1938 101),(R Z2829 u51 51),Z3904⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4069 u32 32),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u85 Z1171 85),(R (R Z2193 u44 44) u59 59),(R (R Z3233 u59 59) u64 64)⟩,⟨⟨Z459,Z4164,Z459,Z459⟩,(R u92 (R Z1443 u91 91) 92),Z2366,Z3525⟩,⟨(R u78 Z718 78),(R Z1735 u50 50),(R (R u114 (R Z2591 u113 113) 114) u122 122),Z3764⟩,⟨Z936,(R u101 Z1988 101),Z2869,Z3929⟩⟩,⟨⟨⟨Z157,Z4092,Z157,Z157⟩,Z1222,Z2222,Z3323⟩,⟨Z500,Z1507,Z2390,Z3610⟩,⟨(R u79 Z773 79),(R Z1813 u100 100),(R u115 Z2678 115),Z3829⟩,⟨(R Z1015 u28 28),Z2029,(R u57 Z2925 57),Z3991⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4019 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u21 Z1081 21),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨⟨(R (R Z326 u5 5) u15 15),Z4119,(R (R Z326 u5 5) u15 15),(R (R Z326 u5 5) u15 15)⟩,(R (R Z1310 u28 28) u58 58),(R u37 Z2291 37),Z3436⟩,⟨(R u79 Z556 79),(R u27 Z1566 27),(R u79 Z2427 79),Z3670⟩,⟨(R u78 Z816 78),(R u37 Z1907 37),(R u114 Z2791 114),Z3880⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4039,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u21 Z1133 21),Z2147,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,(R (R (R u27 Z1366 27) u28 28) u59 59),Z2340,Z3505⟩,⟨Z613,Z1659,Z2483,Z3742⟩,⟨Z894,Z1958,(R u115 Z2839 115),Z3914⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4075 u32 32),(R u65 Z126 65),(R u65 Z126 65)⟩,Z1189,Z2197,Z3257⟩,⟨Z473,(R u21 Z1449 21),(R u78 Z2370 78),Z3566⟩,⟨(R u78 Z722 78),(R u114 Z1757 114),(R u115 Z2630 115),Z3774⟩,⟨(R u115 Z969 115),(R u101 Z1998 101),Z2882,Z3935⟩⟩,⟨⟨⟨Z161,(R Z4098 u60 60),Z161,Z161⟩,Z1227,Z2255,Z3331⟩,⟨Z505,(R u78 Z1529 78),(R Z2406 u15 15),Z3641⟩,⟨Z777,(R Z1840 u44 44),(R u114 Z2686 114),Z3833⟩,⟨(R u92 Z1029 92),Z2046,(R u121 Z2937 121),Z3995⟩⟩⟩,⟨⟨⟨⟨Z35,Z4024,Z35,Z35⟩,(R u85 Z1103 85),(R u121 Z2102 121),(R u121 Z3132 121)⟩,⟨⟨(R u79 Z335 79),Z4123,(R u79 Z335 79),(R u79 Z335 79)⟩,(R (R Z1314 u28 28) u58 58),(R u101 Z2310 101),Z3449⟩,⟨Z567,Z1583,Z2439,Z3708⟩,⟨Z821,(R u37 Z1913 37),(R u114 Z2796 114),Z3884⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4046,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u85 Z1156 85),(R Z2166 u122 122),(R (R Z3207 u122 122) u128 128)⟩,⟨⟨(R u65 Z434 65),(R Z4156 u60 60),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u92 Z1435 92),(R Z2351 u14 14),Z3512⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u37 (R u1 Z1678 1) 37),(R Z2487 u128 128),Z3752⟩,⟨(R u114 Z922 114),(R u37 Z1970 37),(R u115 Z2849 115),Z3920⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4079 u100 100),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1213,Z2205,(R Z3261 u128 128)⟩,⟨(R Z480 u14 14),(R u85 Z1478 85),(R u78 Z2374 78),Z3572⟩,⟨(R u79 Z761 79),Z1770,(R u115 (R Z2643 u113 113) 115),Z3820⟩,⟨Z989,Z2011,Z2889,Z3939⟩⟩,⟨⟨⟨Z179,Z4102,Z179,Z179⟩,(R u57 (R u27 Z1239 27) 57),Z2262,Z3339⟩,⟨Z516,(R u78 Z1536 78),(R u79 Z2412 79),Z3651⟩,⟨(R u79 (R u78 Z804 78) 79),(R Z1844 u44 44),(R u37 (R u21 Z2719 21) 37),Z3841⟩,⟨(R u85 Z1060 85),Z2053,(R u121 Z2944 121),Z3999⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
