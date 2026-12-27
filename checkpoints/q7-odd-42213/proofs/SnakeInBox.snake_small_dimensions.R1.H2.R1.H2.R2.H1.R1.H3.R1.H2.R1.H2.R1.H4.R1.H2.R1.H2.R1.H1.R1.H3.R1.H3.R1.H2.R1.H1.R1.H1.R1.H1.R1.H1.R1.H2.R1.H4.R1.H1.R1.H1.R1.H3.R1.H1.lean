import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s2596469 : Store4 := (node (node (node (node (node (lf 57349) (lf 1387137825643986964) (lf 1108016365720846502) (lf 57349)) (node (lf 14161240211) (lf 1441187619047702576) (lf 8389615707) (lf 14161240211)) (node (lf 855771900466610318) (lf 16040730831) (lf 3506473) (lf 855771900466610318)) (node (lf 163831125229612) (lf 14967070931) (lf 3441009) (lf 163831125229612))) (node (node (lf 13221798021) (lf 106115288703145) (lf 62129856897103) (lf 13221798021)) (node (lf 14295408787) (lf 1613957) (lf 1153060609606910140) (lf 14295408787)) (node (lf 15100813465) (lf 14027432081) (lf 3506487) (lf 15100813465)) (node (lf 12684992653) (lf 14832853205) (lf 116557896908816) (lf 12684992653))) (node (node (lf 9740061023700435124228) (lf 35738222026805) (lf 141303419363505) (lf 9740061023700435124228)) (node (lf 47830433718279) (lf 13356277897) (lf 3227907) (lf 47830433718279)) (node (lf 12148088997) (lf 14430134419) (lf 3244363) (lf 12148088997)) (node (lf 62125695688745) (lf 15101321423) (lf 116560312827956) (lf 62125695688745))) (node (node (lf 918828891648401540) (lf 139101174472877) (lf 2023635) (lf 918828891648401540)) (node (lf 101715094462601) (lf 6241755205) (lf 3375385) (lf 101715094462601)) (node (lf 1384489) (lf 1761367) (lf 3318163) (lf 1384489)) (node (lf 132503030833321) (lf 1153045214430625952) (lf 1736788) (lf 132503030833321)))) (node (node (node (lf 9798992004) (lf 101716973625493) (lf 62129454243881) (lf 9798992004)) (node (lf 46730922074131) (lf 141300197744817) (lf 16846119099) (lf 46730922074131)) (node (lf 999903581619536014) (lf 8781650092566125265038) (lf 3260715) (lf 999903581619536014)) (node (lf 12483674284) (lf 9224371956933029675162) (lf 3252619) (lf 12483674284))) (node (node (lf 10134560903) (lf 12416622745) (lf 131957436235982) (lf 10134560903)) (node (lf 14295441557) (lf 56630687948871) (lf 17249050865) (lf 14295441557)) (node (lf 12953329809) (lf 16174948497) (lf 3408193) (lf 12953329809)) (node (lf 4228259887) (lf 16980386013) (lf 92369177608216) (lf 4228259887))) (node (node (lf 10268778631) (lf 68723839311925) (lf 1153054011731837104) (lf 10268778631)) (node (lf 10268893331) (lf 13289160840) (lf 3326211) (lf 10268893331)) (node (lf 810742502202318980) (lf 51132995510293) (lf 3375445) (lf 810742502202318980)) (node (lf 35737416605713) (lf 1843297) (lf 116561118134336) (lf 35737416605713))) (node (node (lf 13892706439) (lf 16980091061) (lf 1859795) (lf 13892706439)) (node (lf 828750302635278472) (lf 15906513101) (lf 3490073) (lf 828750302635278472)) (node (lf 10920688686960707141640) (lf 1540282755446358038) (lf 3440993) (lf 10920688686960707141640)) (node (lf 1466419) (lf 15839543492) (lf 138552827412566) (lf 1466419)))) (node (node (node (lf 2483200005) (lf 828761849185206420) (lf 1639371844329504812) (lf 2483200005)) (node (lf 46732801155093) (lf 9445602264933327044768) (lf 1711436586065690716) (lf 46732801155093)) (node (lf 53330676293657) (lf 62128917192721) (lf 3391797) (lf 53330676293657)) (node (lf 7315267629) (lf 68725718605909) (lf 3375485) (lf 7315267629))) (node (node (lf 13355901063) (lf 864792845361676440) (lf 62129856946257) (lf 13355901063)) (node (lf 12147925125) (lf 14430101703) (lf 141304224686273) (lf 12147925125)) (node (lf 29140078370853) (lf 6107603027) (lf 3547567) (lf 29140078370853)) (node (lf 12819226791) (lf 16980353229) (lf 126454038577176) (lf 12819226791))) (node (node (lf 10268778629) (lf 12953559227) (lf 1007715) (lf 10268778629)) (node (lf 14429642887) (lf 745549) (lf 3514795) (lf 14429642887)) (node (lf 6912548903) (lf 12544200348022960848916) (lf 3539285) (lf 6912548903)) (node (lf 62125695639569) (lf 1585320401457348640) (lf 131954281152576) (lf 62125695639569))) (node (node (lf 7674566190327676371080) (lf 4362592315) (lf 2023655) (lf 7674566190327676371080)) (node (lf 1532059) (lf 15906480269) (lf 3178789) (lf 1532059)) (node (lf 10920940892388331913224) (lf 999917328870719638) (lf 3539297) (lf 10920940892388331913224)) (node (lf 483379) (lf 1892455) (lf 138553498501216) (lf 483379)))) (node (node (node (lf 13221568645) (lf 170428463464486) (lf 16980484301) (lf 13221568645)) (node (lf 10268876947) (lf 178125984538628) (lf 141304224653533) (lf 10268876947)) (node (lf 1581217) (lf 14027448465) (lf 3522869) (lf 1581217)) (node (lf 15906250925) (lf 68725718556749) (lf 3506557) (lf 15906250925))) (node (node (lf 22541666164743) (lf 12550824091) (lf 13577312605488242360368) (lf 22541666164743)) (node (lf 1237015) (lf 14430036103) (lf 1157563658807279808) (lf 1237015)) (node (lf 99517413531813) (lf 14430150867) (lf 3227975) (lf 99517413531813)) (node (lf 16040583343) (lf 1576312652513886286) (lf 105564391079976) (lf 16040583343))) (node (node (lf 11342585993) (lf 106115557138605) (lf 811059) (lf 11342585993)) (node (lf 1261021641035644936) (lf 14631420108) (lf 3391763) (lf 1261021641035644936)) (node (lf 96218610196615) (lf 120960574963860) (lf 3490135) (lf 96218610196615)) (node (lf 106114751783057) (lf 1153045214564942032) (lf 123159530176596) (lf 106114751783057))) (node (node (lf 10134659219) (lf 12953575599) (lf 17181884600) (lf 10134659219)) (node (lf 990879889287708812) (lf 6375989319) (lf 3375401) (lf 990879889287708812)) (node (lf 828759099802173604) (lf 6376104027) (lf 3539303) (lf 828759099802173604)) (node (lf 102266662445202) (lf 13208364209916567142438) (lf 1884262) (lf 102266662445202))))) (node (node (node (node (lf 155653) (lf 1387141674136010772) (lf 1071983720075411622) (lf 155653)) (node (lf 7748434236364146507923) (lf 1441187619047702560) (lf 8389615675) (lf 7748434236364146507923)) (node (lf 999887088542466190) (lf 14966972615) (lf 3522857) (lf 999887088542466190)) (node (lf 1433773) (lf 16846151899) (lf 3457393) (lf 1433773))) (node (node (lf 1105927) (lf 106115288703129) (lf 62129856897071) (lf 1105927)) (node (lf 117110136283283) (lf 14295867589) (lf 1153060609606779068) (lf 117110136283283)) (node (lf 12953329809) (lf 123709085556881) (lf 3522871) (lf 12953329809)) (node (lf 15906349229) (lf 16980353243) (lf 123154966773776) (lf 15906349229))) (node (node (lf 92918464454791) (lf 68723839311931) (lf 141303419347153) (lf 92918464454791)) (node (lf 5838675991) (lf 13960265924) (lf 3252619) (lf 5838675991)) (node (lf 11342749829) (lf 14698569875) (lf 3293515) (lf 11342749829)) (node (lf 35737416622097) (lf 14967070935) (lf 131953475846196) (lf 35737416622097))) (node (node (lf 9731956871) (lf 16980123837) (lf 2023603) (lf 9731956871)) (node (lf 720660063086346376) (lf 7315497029) (lf 3408153) (lf 720660063086346376)) (node (lf 26940786663461) (lf 52232641470535) (lf 3342687) (lf 26940786663461)) (node (lf 106114751766673) (lf 1892579) (lf 123159664394326) (lf 106114751766673)))) (node (node (node (lf 1409359877) (lf 103915996881045) (lf 1941613) (lf 1409359877)) (node (lf 46732801122323) (lf 141300197728433) (lf 138555311210682) (lf 46732801122323)) (node (lf 1318945) (lf 1712209) (lf 3309867) (lf 1318945)) (node (lf 1417261) (lf 1810525) (lf 3449251) (lf 1417261))) (node (node (lf 11208302727) (lf 12953526441) (lf 131957436039342) (lf 11208302727)) (node (lf 99516071190661) (lf 56630151012359) (lf 17249050849) (lf 99516071190661)) (node (lf 15100813457) (lf 8855446076609906966672) (lf 3440961) (lf 15100813457)) (node (lf 4228243495) (lf 139103053717709) (lf 105563317338136) (lf 4228243495))) (node (node (lf 11342520455) (lf 68723839311917) (lf 1085498367919390896) (lf 11342520455)) (node (lf 10268893319) (lf 13960265864) (lf 3350935) (lf 10268893319)) (node (lf 1368103) (lf 1531274456545771588) (lf 3391829) (lf 1368103)) (node (lf 62126769446957) (lf 53332690051105) (lf 117660629778496) (lf 62126769446957))) (node (node (lf 13892968591) (lf 16980091053) (lf 1859763) (lf 13892968591)) (node (lf 828750302635262088) (lf 15906480325) (lf 3522841) (lf 828750302635262088)) (node (lf 10920940892388331929636) (lf 1540278906820018198) (lf 3473761) (lf 10920940892388331929636)) (node (lf 434227) (lf 15839543460) (lf 1753174) (lf 434227)))) (node (node (node (lf 4630814725) (lf 846776247694688404) (lf 16980517101) (lf 4630814725)) (node (lf 46732801122309) (lf 9445602263833815416992) (lf 1711436586065690684) (lf 46732801122309)) (node (lf 53330676293649) (lf 12396716465226540220432) (lf 3424565) (lf 53330676293649)) (node (lf 7315234853) (lf 53332555767885) (lf 3391869) (lf 7315234853))) (node (node (lf 13356032135) (lf 4228358203) (lf 13577312605488510992464) (lf 13356032135)) (node (lf 14295408773) (lf 15503843527) (lf 17248952545) (lf 14295408773)) (node (lf 29139809902597) (lf 5704933395) (lf 3178821) (lf 29139809902597)) (node (lf 11745419407) (lf 1826911) (lf 131951596797976) (lf 11745419407))) (node (node (lf 11342520453) (lf 12685107381) (lf 1007699) (lf 11342520453)) (node (lf 963853893275631750) (lf 181425459019852) (lf 3547567) (lf 963853893275631750)) (node (lf 6912598055) (lf 1531274456545656852) (lf 3359063) (lf 6912598055)) (node (lf 62126769446929) (lf 1585320401457250336) (lf 138551351017536) (lf 62126769446929))) (node (node (lf 7674638256168252850312) (lf 4362592303) (lf 2023639) (lf 7674638256168252850312)) (node (lf 1794203) (lf 8707854109071898083468) (lf 3227941) (lf 1794203)) (node (lf 101716705222823) (lf 1108007568553951382) (lf 3359079) (lf 101716705222823)) (node (lf 417811) (lf 13208364209916567371846) (lf 1835104) (lf 417811)))) (node (node (node (lf 11074117765) (lf 170428463464470) (lf 15906480301) (lf 11074117765)) (node (lf 99516071190675) (lf 14295867589) (lf 141304224653501) (lf 99516071190675)) (node (lf 1843361) (lf 123709085573265) (lf 3359031) (lf 1843361)) (node (lf 12684992677) (lf 12839492374438441861196) (lf 3539325) (lf 12684992677))) (node (node (lf 22541666164741) (lf 16845856923) (lf 13577312604388730732592) (lf 22541666164741)) (node (lf 1677910035) (lf 15503777927) (lf 3162371) (lf 1677910035)) (node (lf 95119098552453) (lf 14698586323) (lf 3342663) (lf 95119098552453)) (node (lf 16040452239) (lf 1576312102422495310) (lf 123156577386536) (lf 16040452239))) (node (node (lf 11342651529) (lf 12953559221) (lf 679987) (lf 11342651529)) (node (lf 1261025489527685128) (lf 1679437) (lf 3490067) (lf 1261025489527685128)) (node (lf 127005338443943) (lf 117112082825364) (lf 3539287) (lf 127005338443943)) (node (lf 132504104607919) (lf 1013431976714698912) (lf 126458065109076) (lf 132504104607919))) (node (node (lf 10403111059) (lf 105565935583406) (lf 17181884600) (lf 10403111059)) (node (lf 990895282853200020) (lf 7449862223) (lf 3408169) (lf 990895282853200020)) (node (lf 828755251310133384) (lf 6376087635) (lf 3309933) (lf 828755251310133384)) (node (lf 1482805) (lf 127008828350631) (lf 138554572243056) (lf 1482805))))) (node (node (node (node (lf 141838207991812) (lf 101716973740197) (lf 1108012517094375590) (lf 141838207991812)) (node (lf 1220629) (lf 1441187619047604256) (lf 16980599003) (lf 1220629)) (node (lf 999903581619568790) (lf 16040714439) (lf 3162411) (lf 999903581619568790)) (node (lf 1532077) (lf 14967070875) (lf 3482023) (lf 1532077))) (node (node (lf 2617319431) (lf 12953526453) (lf 132507192058063) (lf 2617319431)) (node (lf 10268876933) (lf 14295801989) (lf 1139548160517701820) (lf 10268876933)) (node (lf 15101075617) (lf 16175079633) (lf 3277119) (lf 15101075617)) (node (lf 15906218125) (lf 15101305045) (lf 138548129792016) (lf 15906218125))) (node (node (lf 9731907719) (lf 68723570860085) (lf 141303419347121) (lf 9731907719)) (node (lf 5838659603) (lf 114362498449544) (lf 3260675) (lf 5838659603)) (node (lf 12148121765) (lf 981902380739747986) (lf 3342667) (lf 12148121765)) (node (lf 62126769446959) (lf 14967038159) (lf 138550545711156) (lf 62126769446959))) (node (node (lf 11745239183) (lf 12685058221) (lf 2056419) (lf 11745239183)) (node (lf 828750302635278484) (lf 14027432133) (lf 3424537) (lf 828750302635278484)) (node (lf 22542605918217) (lf 52232641372183) (lf 3375457) (lf 22542605918217)) (node (lf 132504104607917) (lf 15235326117) (lf 126458199326806) (lf 132504104607917)))) (node (node (node (lf 2483101701) (lf 846777897163571364) (lf 68727060930637) (lf 2483101701)) (node (lf 29138736029701) (lf 7121298999747529801888) (lf 2072701) (lf 29138736029701)) (node (lf 35736342700049) (lf 62128917192783) (lf 3326251) (lf 35736342700049)) (node (lf 3288703013) (lf 53332555817045) (lf 3187075) (lf 3288703013))) (node (node (lf 13355786375) (lf 12953526425) (lf 131407076245678) (lf 13355786375)) (node (lf 117108257235077) (lf 56630687883271) (lf 17249050817) (lf 117108257235077)) (node (lf 15101075617) (lf 1728595) (lf 3506497) (lf 15101075617)) (node (lf 11879702695) (lf 14832804045) (lf 116558433779736) (lf 11879702695))) (node (node (lf 9731907717) (lf 68723570810925) (lf 1153054011731607728) (lf 9731907717)) (node (lf 14429659287) (lf 13960249480) (lf 3416479) (lf 14429659287)) (node (lf 3154452519) (lf 1531274456545771540) (lf 3424597) (lf 3154452519)) (node (lf 35737416572945) (lf 53332689952801) (lf 123158187999296) (lf 35737416572945))) (node (node (lf 927837190414786694) (lf 9298023808194401697964) (lf 1728691) (lf 927837190414786694)) (node (lf 155037179789339) (lf 13758931085) (lf 3162395) (lf 155037179789339)) (node (lf 10920940888539839889416) (lf 1540282755446259734) (lf 3490145) (lf 10920940888539839889416)) (node (lf 3959857203) (lf 15168209060) (lf 126458870415456) (lf 3959857203)))) (node (node (node (lf 10000343173) (lf 846777897163456660) (lf 16175177933) (lf 10000343173)) (node (lf 10182981044251920580612) (lf 1613893) (lf 1711436586065559612) (lf 10182981044251920580612)) (node (lf 1319065) (lf 15101206735) (lf 3473717) (lf 1319065)) (node (lf 11879686309) (lf 68725987057749) (lf 3416479) (lf 11879686309))) (node (node (lf 7305658333200028598407) (lf 12819341499) (lf 13577312605488510992432) (lf 7305658333200028598407)) (node (lf 14295670933) (lf 13893165191) (lf 17248952513) (lf 14295670933)) (node (lf 1315075283132653572) (lf 6107619411) (lf 3293509) (lf 1315075283132653572)) (node (lf 16040452263) (lf 53332690034775) (lf 138548666662936) (lf 16040452263))) (node (node (lf 92919001391241) (lf 139100906021045) (lf 1007667) (lf 92919001391241)) (node (lf 1253401) (lf 1695949) (lf 3383707) (lf 1253401)) (node (lf 6912532487) (lf 117112149942421) (lf 3408215) (lf 6912532487)) (node (lf 106114751783081) (lf 1585320401323032608) (lf 1572928) (lf 106114751783081))) (node (node (lf 1543675923) (lf 1432179870104240174) (lf 16577781975) (lf 1543675923)) (node (lf 14698111123) (lf 1695823) (lf 3309861) (lf 14698111123)) (node (lf 101716168335497) (lf 1108003719927611542) (lf 3424615) (lf 101716168335497)) (node (lf 12550840499) (lf 13208364209916567371814) (lf 131956831289446) (lf 12550840499)))) (node (node (node (lf 11074183301) (lf 170427658059798) (lf 1135039063399170220) (lf 11074183301)) (node (lf 117108257235091) (lf 1679557) (lf 141304224522429) (lf 117108257235091)) (node (lf 10805780625) (lf 15101206733) (lf 3408183) (lf 10805780625)) (node (lf 11611185293) (lf 15101305051) (lf 3383707) (lf 11611185293))) (node (node (lf 22541666230281) (lf 9224227824150620029082) (lf 141303419363565) (lf 22541666230281)) (node (lf 47830433718291) (lf 1035945575865442438) (lf 3187075) (lf 47830433718291)) (node (lf 11611218085) (lf 14295916691) (lf 3162443) (lf 11611218085)) (node (lf 8781505959783715618958) (lf 15101321435) (lf 138549740404776) (lf 8781505959783715618958))) (node (node (lf 11611021453) (lf 139101174472885) (lf 2056439) (lf 11611021453)) (node (lf 1261025489527668744) (lf 5436448837) (lf 3178773) (lf 1261025489527668744)) (node (lf 95668787273862) (lf 990909030104334484) (lf 3342685) (lf 95668787273862)) (node (lf 106114751766697) (lf 1153045214564941984) (lf 131955623329876) (lf 106114751766697))) (node (node (lf 12013723795) (lf 1581121) (lf 2015416) (lf 12013723795)) (node (lf 990895282450497676) (lf 14027448519) (lf 3424553) (lf 990895282450497676)) (node (lf 828759099802173576) (lf 14967087323) (lf 3285391) (lf 828759099802173576)) (node (lf 1387141674136125476) (lf 135805726941383) (lf 1966192) (lf 1387141674136125476))))) (node (node (node (node (lf 1106053) (lf 103916265447589) (lf 1108016365720617126) (lf 1106053)) (node (lf 29138736029715) (lf 1441187618913386528) (lf 16980598971) (lf 29138736029715)) (node (lf 999903581619568782) (lf 16040845519) (lf 3244331) (lf 999903581619568782)) (node (lf 1532079) (lf 14698569883) (lf 3539313) (lf 1532079))) (node (node (lf 4764803079) (lf 12416622761) (lf 132507191861423) (lf 4764803079)) (node (lf 12147957909) (lf 1630279) (lf 1153060608667254972) (lf 12147957909)) (node (lf 15100813465) (lf 15101206673) (lf 3375425) (lf 15100813465)) (node (lf 1433647) (lf 15101305037) (lf 1179664) (lf 1433647))) (node (node (lf 92919001325703) (lf 35738221977645) (lf 1153054011731837136) (lf 92919001325703)) (node (lf 5838659591) (lf 114362498449544) (lf 3293443) (lf 5838659591)) (node (lf 12148056197) (lf 1744981) (lf 3178833) (lf 12148056197)) (node (lf 35737416605737) (lf 1008928926708973774) (lf 1474612) (lf 35737416605737))) (node (node (lf 13892722831) (lf 139100905971885) (lf 2056403) (lf 13892722831)) (node (lf 828746454143238280) (lf 14832771277) (lf 3473689) (lf 828746454143238280)) (node (lf 57727112241189) (lf 1540282755446358086) (lf 3408225) (lf 57727112241189)) (node (lf 106114751733905) (lf 15906414757) (lf 131955757547606) (lf 106114751733905)))) (node (node (node (lf 4630585349) (lf 846777897163571348) (lf 68727060930605) (lf 4630585349)) (node (lf 46730922074117) (lf 9445602264933595545760) (lf 68727732019261) (lf 46730922074117)) (node (lf 53328528744465) (lf 62128917192781) (lf 3375413) (lf 53328528744465)) (node (lf 4094042157) (lf 68725987057755) (lf 3219847) (lf 4094042157))) (node (node (lf 11208417415) (lf 12416524441) (lf 1974385) (lf 11208417415)) (node (lf 117110136316053) (lf 1468229558850871302) (lf 141304224686305) (lf 117110136316053)) (node (lf 1351717) (lf 5839167571) (lf 3522881) (lf 1351717)) (node (lf 16040468655) (lf 16980353237) (lf 123155503644696) (lf 16040468655))) (node (node (lf 92919001325701) (lf 106115557187765) (lf 1153054011597390000) (lf 92919001325701)) (node (lf 14429642899) (lf 647245) (lf 3449251) (lf 14429642899)) (node (lf 2751782919) (lf 1531270608053633044) (lf 3490133) (lf 2751782919)) (node (lf 62126769446953) (lf 1585320401457348688) (lf 126456722931776) (lf 62126769446953))) (node (node (lf 6493974569610265067656) (lf 1564735) (lf 1126035161941164210) (lf 6493974569610265067656)) (node (lf 1269907) (lf 15906611405) (lf 3293467) (lf 1269907)) (node (lf 10920940892388331929608) (lf 1108007568553951430) (lf 3514795) (lf 10920940892388331929608)) (node (lf 3557187603) (lf 15839297700) (lf 131956428636256) (lf 3557187603)))) (node (node (node (lf 11074084997) (lf 4228177943) (lf 139104396091565) (lf 11074084997)) (node (lf 10182981059645083369476) (lf 46734412128261) (lf 1711436585126035516) (lf 10182981059645083369476)) (node (lf 1319057) (lf 16174948559) (lf 3506485) (lf 1319057)) (node (lf 12685025453) (lf 68725987057741) (lf 3441021) (lf 12685025453))) (node (node (lf 1122313) (lf 12685107355) (lf 13577312605488510795824) (lf 1122313)) (node (lf 117110136283269) (lf 15503909063) (lf 17248821441) (lf 117110136283269)) (node (lf 1315079681447600132) (lf 5839151123) (lf 3342661) (lf 1315079681447600132)) (node (lf 12819226767) (lf 53332690001999) (lf 1245208) (lf 12819226767))) (node (node (lf 10268844169) (lf 16980091067) (lf 811091) (lf 10268844169)) (node (lf 1261025489527685140) (lf 1794253) (lf 3211529) (lf 1261025489527685140)) (node (lf 10847144907794660253702) (lf 120960574963908) (lf 3473751) (lf 10847144907794660253702)) (node (lf 132503030849705) (lf 141302345490653) (lf 117661971955796) (lf 132503030849705))) (node (node (lf 82814444134824463330082835) (lf 12953575611) (lf 2097398) (lf 82814444134824463330082835)) (node (lf 846764701211852940) (lf 6376005711) (lf 3309863) (lf 846764701211852940)) (node (lf 101716168319113) (lf 1108007568553853078) (lf 3457383) (lf 101716168319113)) (node (lf 12148170899) (lf 13208337187768711561254) (lf 138553901154406) (lf 12148170899)))) (node (node (node (lf 13221666949) (lf 170428463366166) (lf 1957999) (lf 13221666949)) (node (lf 12147925139) (lf 1745093) (lf 1153060609606910172) (lf 12147925139)) (node (lf 12953329817) (lf 16174948557) (lf 3473719) (lf 12953329817)) (node (lf 15906218149) (lf 139103053766869) (lf 83572547584016) (lf 15906218149))) (node (node (lf 9739988966106397196292) (lf 1548349) (lf 141303419363537) (lf 9739988966106397196292)) (node (lf 1677910023) (lf 14027382981) (lf 3195139) (lf 1677910023)) (node (lf 99517145063557) (lf 14698602707) (lf 3195211) (lf 99517145063557)) (node (lf 35737416622121) (lf 15101321431) (lf 1376296) (lf 35737416622121))) (node (node (lf 13758505101) (lf 12953559213) (lf 2023651) (lf 13758505101)) (node (lf 101715094462613) (lf 7315529805) (lf 3277077) (lf 101715094462613)) (node (lf 126455515504774) (lf 120960574849172) (lf 3211615) (lf 126455515504774)) (node (lf 97318390276241) (lf 1153045214564843680) (lf 138552693194836) (lf 97318390276241))) (node (node (lf 12013756563) (lf 35738356260897) (lf 2097336) (lf 12013756563)) (node (lf 990895282853150860) (lf 14966989007) (lf 3457321) (lf 990895282853150860)) (node (lf 828759099802157192) (lf 16846135515) (lf 3408241) (lf 828759099802157192)) (node (lf 1387141674136125460) (lf 1108016365720846534) (lf 2064508) (lf 1387141674136125460))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x180615483b706cd 0x15a2301c3af0949 0x181627285698b16 0x4fe058813f0429) (w 0x3da303c32f06d1 0x22304c19b033a 0x7fa305c04900a2 0x154a306c1eb0122)) (q (w 0x167428d460f8b3a 0x35c10d84e10c23 0x164a309c09103d6 0x185e2b386158b2a) (w 0x186601c803b0009 0x127a30dc0c301ad 0x183c270449f8826 0x187e22d83688c3b))) (q (q (w 0x7c310c0a10011 0xd62311c35706b2 0xcbc1a6462588ce 0x18a606580088c4f) (w 0x11841bb462b8192 0x18542bf437186e2 0x16e21bbc4330922 0x104c2e24433845e)) (q (w 0x89c23e45b98b86 0x18be09080e88c5b 0x9de13b82790311 0x11fa318c11f01d1) (w 0x16742a44633845e 0x165429446358aa6 0x10ce11684328c6f 0x17fc31cc4ad0ba9)))) (q (q (q (w 0x18f6115847e8c77 0x159231fc58f0a7d 0x162c28946418b3a 0x15dc2c285568c87) (w 0x1916308850e8aaf 0x159c323c5950a95 0x190632085528c93 0x15b2325c2b70809)) (q (w 0x14b6296856d8ade 0x18dc288464d87a6 0x16a411585aa8c6f 0x162c2a644338866) (w 0x16ae15c83708b53 0x83a327c6110a4d 0x7740c4465188c6 0x195614d835e8ca7))) (q (q (w 0xf8232bc1150205 0x7ac1004659864a 0x197623985ea8cb7 0x178232fc413094d) (w 0x150a057c5c7015e 0x604169850b0ac2 0x198e0fb820e8cc3 0x14360c084cb0a19)) (q (w 0xd62332c47308f9 0x9a425146678672 0x19ae1d783588cd3 0x19b61d083ad05b1) (w 0x19be16482e50595 0x145a338c5950a21 0x804339c54f0ade 0xae615c83748ceb))))) (q (q (q (q (w 0x153a33bc637050d 0xefc1b846798ade 0x15ce2ce85728cf7 0x60233ec22f0b7d) (w 0xea4334450b8a16 0x193e32782828cff 0x188a321c6430b2d 0x190c24a46238cda)) (q (w 0xa6c059835e8c87 0xcf416c8009075a 0x1952311c6230676 0xb9c1af4655875a) (w 0xb64305829b059a 0xd6a14dc33b067a 0xa6e14d8681853e 0xa6c056809d0011))) (q (q (w 0x1a0e31b81fe8537 0x122a342c05701c5 0xfa2343c1870706 0x1a2e172868985d2) (w 0x17062d682290b81 0x1a360d881ad0519 0x1a3e288859509f5 0x1072348c0a501d5)) (q (w 0xe141e3469385d6 0xe1608481010606 0xa6e01982b30535 0xfb234ac683050d) (w 0x12242374697853e 0xcc15986228913 0x1a6e097816a8d33 0x141c34ec5890981)))) (q (q (q (w 0x67c20e469f800a 0x5fa350c3e907da 0x1a8e20e8199033e 0x95612a82670311) (w 0xb4c002869d0a81 0x135428d821c84cf 0x1a960f581fc8d3b 0xe22353c40b07d1)) (q (w 0xfa2354c0f30746 0x7ac10c46ab8832 0x95c13581888d5b 0x132626584c88d5f) (w 0xfb40cc84450d25 0x89c0a083eb02fe 0x132e2b78558888b 0x14cc14c46938a42))) (q (q (w 0xb4c29e86b1897a 0x41c03d80d28d67 0x27c331407b870a 0x11ba069c13f0012) (w 0x4fe1e38381090a 0x11da1c0c6a70921 0xa541f643c788e2 0x185e30b83d48cc7)) (q (w 0x153426785970921 0xcbc1b346a7869a 0x18de31b828286cf 0x5cc0ae46b583fe) (w 0x1a4c10e4173835a 0x30c0f5836d0d6f 0x13ae26984ea8d73 0xa4c148825f04ed)))))) (q (q (q (q (q (w 0x16a42cb46bb8232 0x102c14a849106a6 0xd3235ec3eb07da 0x165c2a7849508a6) (w 0x144c28b84cf09a2 0x130c26080048a27 0x153e09786bc8987 0x116c267854d0699)) (q (w 0x144c24a81ff0b2e 0x102c09783ee899f 0x80422d834c8a9b 0x36a35ec5110a96) (w 0x840a446bf807a 0x24412484ce8d83 0x13f62b484fc8d87 0x148a281c4d30a05))) (q (q (w 0x7dc004452389a6 0x196e048865a8ad3 0x602269c4d30a31 0x24435e45198d3e) (w 0xd4c09786628d3f 0x198e048854b0d3e 0x144e22a851303fd 0x1a7e36182490122)) (q (w 0x124235ec5070301 0x15242c8834d08a6 0x15062a082d28d87 0x622362c25b01a5) (w 0x94c0c446c7849e 0x114c24a426584ca 0x13342a585930696 0x160e2c285828a97)))) (q (q (q (w 0x15ae1ea843b0ad6 0x1b262ff84a90bf9 0x1b2e288859509c5 0x11e2366c0910401) (w 0x1fc0fc46cf8456 0x1b46295828480ff 0x138a331c5950cc5 0x12ec00246d38c8e)) (q (w 0x89c06944bd897a 0x1b5611285d281a7 0x96c362868d02b9 0x1a3608581110ba6) (w 0xa1c2de81cf0d91 0x96c13285d302b6 0x35c042820f047e 0x1b1623884790d1a))) (q (q (w 0xca415f83210d41 0x6b42d2811700e6 0x16f40ae803d0366 0x8740f486c5044e) (w 0x134427085270a42 0xdac2a9855909aa 0xcc0a582a70186 0xafe01b832f07f6)) (q (w 0x36c08886d50d19 0xdac2a984d509c2 0xcc15382bf0186 0xadc2f4832f0b6e) (w 0xca6307850e857f 0x139c27fc58509fd 0x1435884ba8b4b 0x186c30e836a8977))))) (q (q (q (q (w 0x4442dec32f0186 0x1552346c091054e 0x16f41b583cb0cc6 0x52c15380c30d72) (w 0xadc2f4832f07f6 0x16dc15f85c50122 0x171635b836a857f 0x17a61a686d301ad)) (q (w 0x87414a84550701 0x15242c885210696 0x154c2ac84d509a2 0x52c19780c306d6) (w 0xe06153839507f6 0x17aa331c34308dd 0xafc2db82b70702 0xe0605f80da857f))) (q (q (w 0xafa358c1230519 0x162c27246b98c72 0x35c362c52b09cb 0x1a3634685ea8dab) (w 0x169c09f811700f5 0x36c10e803d03d2 0x135426884e10a42 0xacc1b585530ab2)) (q (w 0xf2415385bf0186 0x5740d981b10222 0xcc0a5826901a6 0x1ae434685c707f6) (w 0x11c42db82b7057e 0x11dc15b85eb065e 0x7ac10e407b88e2 0x4fe14e83e881a7)))) (q (q (q (w 0xafe042838b06b1 0x13461b5845b0439 0x134226ac2a507d9 0x1782268c51b0aa6) (w 0x11c423e407b80f6 0x9bc05c83848aa7 0x12521c2c219043a 0x164c346c1ff08aa)) (q (w 0x13b2266c4cd0a22 0x1a6403d44ed8b1a 0xdb432083d280f7 0xa96152835e8a23) (w 0x4222c9c29f06ad 0x3bc04141098172 0x166428b868c8d73 0x14b629683d48d1b))) (q (q (w 0x1ec36bc2290b8d 0x13e236cc47108fa 0xe1236dc51b0b3a 0xecc084438583d6) (w 0x15bc2ac836706d6 0xf2415383850a42 0x178408a85eb065e 0x5740d981b10536)) (q (w 0x52c15b847d045e 0x1b6403d803308e2 0x42608a80e480f7 0x11f20d8c63703f9) (w 0x8e4237429b845e 0x934249423b8476 0x18fc2af4385881e 0x9b21ddc3bb05a6))))))) (q (q (q (q (q (q (w 0x7341434237846e 0x1566349836a839b 0x1b1a31bc22908f9 0xefc1ed463f84b2) (w 0x5c20d81488d27 0xa7416683e907da 0x8c423e441b863a 0x183431185e08d8f)) (q (w 0x87428d859d0a1e 0xadc15985eb0186 0x175412480330296 0x17cc25585ff096e) (w 0x146e0f583c700f6 0x11f411781fb0835 0x1a8436083ea8837 0x60c20d86d9883a))) (q (q (w 0xcc23e822f02ba 0x16dc0fd84b30956 0x17cc1fd84710a36 0x1ca20dc3c700f6) (w 0x169c1f483270582 0x124c085810d0816 0x16742938591050e 0xcbc2e284d108aa)) (q (w 0xa9c15b85eb0186 0x1ce2fe81cf0bfe 0x5a406c808f026d 0x167430c84e109f2) (w 0xcbc2e284d103e6 0x130415b85eb0186 0x141c2c6858909e2 0x90c12581810a0a)))) (q (q (q (w 0x73c34c85e100e6 0x5742df81a70366 0x52c23e8173044e 0x17541fd8033054e) (w 0x17f425585ff096e 0x18dc2db83c70966 0x1ec2f9841b0b8e 0x76431f407388e2)) (q (w 0x10120b9c291051e 0xd320d3c47107c6 0x6220d9c6070c6a 0x10aa12fc25104be) (w 0x115c1fb43fb860a 0x10d42c585808837 0x15da21ac3f50aea 0xe9c1f044938b0a))) (q (q (w 0x134602886908983 0xa42283c0a70429 0x96431f8277035a 0xa4c0f182768a37) (w 0x1940de4575851e 0x18fc28d827703b2 0x101228dc57504b2 0xdaa2bbc14b054e)) (q (w 0xea4251441b8836 0x8f6078823c8b03 0x17922c2c4130941 0x8322c5c5db065e) (w 0x1324002459d88d6 0x17f40e885a68993 0x14be298852e8c33 0xb2a298c0670611))))) (q (q (q (q (w 0x105409f4635864a 0x6ce19781b2827f 0x1aca31ac2bb0c69 0x7941494691881a) (w 0x11cc23b425984b2 0x1fe11c807e8527 0x146a11cc1230ae9 0x131c002451b8246)) (q (w 0x12fe25f8004898f 0x1da002c4c50009 0x136c03b44c589b2 0x1366282818080ef) (w 0xb4a0c0c5090301 0x14fc16944db8a7a 0x14262a182d28a0b 0x1312169c54505a5))) (q (q (w 0x15bc27444c58b2a 0x1de2b7807689d3 0x136a26cc58d09b1 0x163c25f44db8b1a) (w 0x14162c78504897f 0x14e2279c58909e5 0x15f400245398b12 0x6062be8180800b)) (q (w 0x14d2277c56109dd 0x158426345358ac2 0x14262b08508898f 0x146229ec0490c69) (w 0x7fc09981ef03da 0x133429441ef8406 0x14fe291821a899b 0x7f22a1c3af094d)))) (q (q (q (w 0xcc413345458cee 0x144c26745618666 0x78c0ec8188899f 0x144e05d84c283b3) (w 0xb4a2b7c26f0519 0x5ba2bac30d061e 0xa1a10bc0db042e 0xcfc354457d839e)) (q (w 0x20a2c4c4850786 0x3bc0fb8341019e 0x13ac10b4083813e 0x1426f42178a06) (w 0xb1615a82c4800b 0x1ba26fc14f0439 0xf5202ec06300ba 0x2fc289458d861e))) (q (q (w 0x163e06885aa8a27 0x14922cac39507a9 0x8cc0c0c2750302 0x9d606882b88467) (w 0x125215cc3c506e1 0x136c2a344838906 0x63c24b43138626 0x136e1218482831f)) (q (w 0xe02002c005012d 0x6440c740978072 0x6fc0e3850a831f 0x6fe24384a08323) (w 0x36a1c0c5230af1 0x151e0b785258b4a 0x15c429782170509 0x18fa10bc1cf07a6)))))) (q (q (q (q (q (w 0x8e428d81730372 0xe541e841738246 0x7940ed81888a37 0x79615882d883b7) (w 0x16ae29386110435 0xdba31ac0a30011 0xb2a33bc2b1078a 0x6d40ae46998632)) (q (w 0x1b42354c40507fe 0x6416146d189ca 0x28c1ad40198596 0xf44324834c8147) (w 0x10ae180842a8c93 0x104414c85350af5 0x9cc0a982188823 0x14d60aa821c82a7))) (q (q (w 0x10022bdc1c9050d 0x11fa039c3ff00e6 0xc541ef46dd896a 0x6dc03646df8782) (w 0xaf2036c1050206 0x2ac07541038606 0x19041b4430380a2 0x12b423d46e187a2)) (q (w 0x1b8e06580e888f7 0x11fa372c0c90011 0xa407546e7895a 0x185c24b402981ca) (w 0x1ba622f83ec8c2f 0x1002375c1450429 0xfa203dc3ff00f6 0x27c00446ed87c6)))) (q (q (q (w 0x1bc614f835e8ddf 0x1bce12881d90d75 0x1ee23883e300f5 0xd5a2abc55707ed) (w 0x1bcc11c46f58672 0x48c0ec828c8473 0x1bbe05886ee8de7 0xe3c1da83350dc1)) (q (w 0x92c0c782868def 0x1be619283de831f 0xdee1bc837b0699 0x11ba37dc0c306d5) (w 0x7ac0ff46fd87c6 0xd5c00f83588dff 0x1c0608880d6803f 0xa92339c67303fd))) (q (q (w 0xa7c1ae42a58166 0x1c0e0cf814886bb 0x156a382c11f01d5 0x12ac33f453f8a7e) (w 0x1c1e23983728cff 0x83a342c11d0d09 0x12ac2c047098452 0x1c2e112820e8b03)) (q (w 0x11fa386c5ab0505 0xdca387c22d096e 0x11cc19c836f0062 0xdbe124860c8063) (w 0xdc417f833f05b1 0x11cc165866f06ea 0x11da017c02b005e 0x19fa1bac4730966))))) (q (q (q (q (w 0xb32337c47708ba 0xf142c7467f862e 0x1c4e1df858e8e23 0xf6a38ac3a50de1) (w 0x104c0df4717863a 0x1c660d2841c837f 0xfb238dc33d0d01 0xf041ed471d87c6)) (q (w 0x19ce339834e8e3f 0xe22390c1a30839 0x12ac23b4723873a 0x1bf623886fc8e4b) (w 0x1aa2393c22d08fd 0xadc23981a7005e 0x1184340402f87c6 0x1cae36980d88e53))) (q (q (w 0x197a396c22508f1 0xc04224465f84d2 0xa7c37a472f889e 0xcfc1e183728deb) (w 0x1cce19f83728e63 0x1c0e1f6870307d1 0x27438d473588d2 0x1ce602d80e88e6f)) (q (w 0x186a39dc2490505 0x187c10e473d8122 0x9c403a85188c3f 0x1cfe10c8153043a) (w 0x1b02329c1d50ca5 0x1d061f583e90336 0x1322298c3190a61 0x152a3a1c08b0126)))) (q (q (q (w 0xc7416c4745872a 0x6223a4c3150e8f 0x137c09a4235846a 0x1af426384f3018e) (w 0x64c24b44f38a16 0x1854338824d03fa 0x60c0c3826c8e97 0xd6153803484db)) (q (w 0xda23a6c03d01b9 0x1ca423b46b78d6e 0x1d4619c86808e9f 0x189a3a9c4690d2d) (w 0xbac3514627872a 0x1a02175c3eb07da 0xe4c2c646a38152 0xbfe17f83e08b1b))) (q (q (w 0x133a3aac2a70591 0x1d661248757872a 0x112422783010859 0x5b601b816c8603) (w 0x1fc079848b08dd 0xbc438c407f8476 0x1c1e19c87068477 0x100e201845f080d)) (q (w 0xb4a10bc111042d 0x19a2203c38d0726 0x11da334c4850746 0x9a4254858508ba) (w 0x1844307861e8e33 0x35c30e86068c3f 0x14142af83b88c3b 0x2de05b86348a0b)))))))) (q (q (q (q (q (q (q (w 0x12ec16983910695 0x7cc10e455f8992 0xbfc1ee4635818a 0x15ee086857a85ff) (w 0x8d22d5c5ab0501 0x3e407d81b70342 0xaba07dc1050cae 0x12a423b41a18a76)) (q (w 0x12a42ee41b788e6 0x13dc0ab42358bbe 0x7243304157898e 0x24435a41c98626) (w 0x14ee230859289ef 0x112e0cf81950895 0x1d6e09a84c709e9 0x1d761da838d0c91))) (q (q (w 0x18723afc4710bf1 0x9c40c847618186 0x3fa3b1c283050e 0x1d6a3b2c1a50346) (w 0x1d6e0fe81ff0022 0x1d9e0f580c30435 0xabe2a08539055d 0x14e6074807901d5)) (q (w 0x19823b4c1510d59 0x30c30f440f881e 0x1dae01e816e8c3f 0x1bea0d0c4c90341) (w 0xfa23b6c21d08b6 0x14323b7c3eb0d82 0x1a7a3b8c241048e 0x31c20d4773872a)))) (q (q (q (w 0x444142441b855a 0x1dde231820c8eeb 0x1d9a3bcc4230cc1 0x7c410c464f8c9e) (w 0x1df619383da8ef7 0xa023bfc38b0de9 0xe3c2ba4781839e 0x13221c7c3d107a6)) (q (w 0xf4a05ec0bd0182 0x943b643d38aea 0x102012c0c3004e 0x31c26140278af6) (w 0x106e0aa841a8083 0xa04356816303f9 0x58e297852309a6 0x130a2bdc05b0c61))) (q (q (w 0x30406c44c38126 0xbdc21c46318072 0xe9c16c42fb85f6 0x12ea3b6c39d0d5b) (w 0x3c359478385c2 0xdec1b580d905f2 0xd341a782e10c0e 0x48432c4785865e)) (q (w 0x1e26209844e8f0f 0x1e2e005801102e1 0x1e0e1a68783069d 0x1e361cc83910a81) (w 0xe6a3c7c2230429 0x73c21d439b86f2 0x5ac0c981368877 0x64e139850a826f))))) (q (q (q (q (w 0xb4616782d10771 0x7f21dcc249092d 0x91c285445588aa 0x158c16847918482) (w 0x115622a849485a3 0x14122b1c2470cc1 0x1e4e1bc83950732 0x9523c1c0130f05)) (q (w 0x3bc07d41af835e 0xd3c3c1820081f7 0x1e0e13584a484ab 0x10e212ac64704a9) (w 0x32407d44398846 0x7760ee827681f7 0x1e56044808f0991 0x1002317c05b0c5d))) (q (q (w 0x1b4c30d479787f6 0x5fa369c32f069e 0x155c37d479983ae 0x107620e83ee8aaf) (w 0x191c27484cb0f09 0x1723cdc51d0a42 0x7a4106405d8086 0x141e13485068f3b)) (q (w 0x106c264479f8282 0x111220dc60105a6 0xa6c02d847f08be 0x77c02e429b8f3e) (w 0x183c2b9841a80bb 0x106e01280da83bf 0xedc18682a90a21 0x14461ca85e8888b)))) (q (q (q (w 0x41a300c2a70df5 0xa74390479f81de 0x103420747a187d6 0x844231847c881f) (w 0x9943ce47a38282 0x5ec0a58159043a 0x27c05880090096 0x16dc04280c30f36)) (q (w 0x27e14d87a30282 0x171a132c4ab08fd 0x34395409f813e 0x89c04f429b869e) (w 0x18063078600813f 0xfba04fc09f0b8d 0xaf2395c415053a 0xaf616482cd05fa))) (q (q (w 0x183c27486790f09 0x18343c2c50f0a2e 0x1a823d1c0910f3b 0x8bc2a947a588d2) (w 0x14e629c86288f4f 0x8bc02d812709a2 0x18a43d185b68c53 0x18a604f82490172)) (q (w 0x1e72317c22f0c5d 0x16dc3cec0910186 0x27c12486290c5e 0x21426746298bfe) (w 0x8bc124805b01ce 0x1e8e36580d68c5f 0x17ca3c9c2f90f25 0x1ec0af47a98c52)))))) (q (q (q (q (q (w 0x5fc0bd87990882 0x324004804f0286 0x8bc13e84b90196 0x5ec0d6815e8883) (w 0x18a4220415f82fe 0x1ea43b985b70f52 0xe54317417b813e 0x3bc1a286fc8883)) (q (w 0x52c10e462981e6 0x16dc220809e8c5f 0x27c3d4877302f6 0x4c359417b8bfe) (w 0x17a41db865b0726 0x1874369875d0f0a 0x110604881110186 0x1752175c3e305d5))) (q (q (w 0x18762f9817b096e 0x13c409a80130535 0x8fc2b7401389b2 0xa6e0d58232826b) (w 0x57a26cc17b0ba9 0x24027814305d6 0x16dc11580cb0192 0x15ea0afc4d9096a)) (q (w 0x57c2db84d90456 0x43c18883d482bf 0x1d9c09a860c85d7 0xbac2d381e70246) (w 0x148c26985670bfa 0xe541a685510c8e 0x18ec048822b065e 0x27c26c84b502be)))) (q (q (q (w 0x1ab2091c61d02f6 0x4d61ef83e1077a 0xd320afc3250dbe 0x19e437d86070f26) (w 0x5ee28785170c1e 0x13662db81230c65 0x16d2278c43308fd 0xcbc0bd457b8c66)) (q (w 0x6ac009417b8186 0x93432d8767043a 0x1e743c2879b048a 0x58419781eb0186) (w 0x4e04f84d90122 0x1d842ae82e10735 0x9fc28685e90da6 0x9043cd876704e6))) (q (q (w 0x174c061879d048e 0xf2426c80910026 0x16da009c09f065e 0x5ec30641ab8c66) (w 0x27c12484d90122 0x48c0b084f082f7 0x93414d42e182f6 0x1a3414dc767043a)) (q (w 0xd342a886790a46 0xe5417080910186 0xcbc0bd85cd03d6 0x15ea0bdc013013e) (w 0x174c220817b0246 0xcbc009817b0be2 0x48c23f4013813e 0x99a009c0130456))))) (q (q (q (q (w 0x952091c2ad0552 0x74c142417b8ce2 0xe4c35942558226 0xd3c1a6800304cf) (w 0xd9a170c64702f6 0x4133439b854e 0x110629f860684cf 0xc44089864d04a9)) (q (w 0xd9c0a5803489b3 0xf4a01ac0630432 0x91c13f850d0eba 0xab42e24367865e) (w 0x9cc28c44f182aa 0x9c40c9451984e2 0x156c269860c8327 0x1d84303844104fe))) (q (q (w 0x14fe06181eb0122 0x19c428682470c19 0x138c203827104e6 0xedc2aec6130bd2) (w 0x17ca2bdc1110e02 0x1ce22dac0130956 0x8bc02d84d10a72 0x1c0229cc5b7022a)) (q (w 0x24406181110aba 0xcbc1db863b0a72 0x16d4009848d013e 0x157429f85388abb) (w 0x4c246863b013e 0x16d608d86588abb 0x1b4a0d5c55d0355 0x9fc23283ed052a)))) (q (q (q (w 0x196c3b384a3025e 0x1e743c2879b047e 0x174e06180910752 0x14fc048832f0af5) (w 0x174c2f9453f8186 0x27c0d5857b8a7e 0xa3a009c55d0026 0x98c08c86bb03ba)) (q (w 0x8ac2ea41ab8baa 0x13c20d5c55d0356 0x98c2c041dd818e 0x157633a834c89e3) (w 0x16062ea87270b6d 0x154a2e9c22908fd 0x18ec2c045f18452 0x43c35f4581891a))) (q (q (w 0x1876087874c8c27 0xfa41f582610d81 0x18ce20982618b0a 0x196c0a681310465) (w 0x1e1410e821b0f3a 0x24406181eb0f36 0x16fc10dc581029b 0x12b439642338356)) (q (w 0x8ce11986598b8e 0x186430e85a502d5 0x4bc04281730b4e 0x9743bb870b0b0a) (w 0x5440a685c7044a 0x1174231875f0b7e 0x12b42c081ab0466 0x5ce10d8658829b))))))) (q (q (q (q (q (q (w 0x30c0f5879b0439 0x117427885f28437 0x6ac2df814d02e6 0x5ce0778608829b) (w 0x6ae29984ed01d9 0x1752119c63908ed 0x24410d414d829a 0x97609283dc8437)) (q (w 0x196a201c4250805 0x30c10d878502ce 0x1c9c2d841678122 0x16ca276c4ad08e2) (w 0x8b421984090c66 0x117c22e82250456 0x534276847f095a 0x982219c4ad0466))) (q (q (w 0x10240b385c30b72 0x12b422f845d091a 0x16fc11582250ebe 0x8cc21986e70456) (w 0x1d042c2414d829a 0x5360a685d482cf 0x3fa119c4250899 0xfb41f4801b0932)) (q (w 0x31c0a786b684c3 0xa840528260829f 0xa840a383ec84c3 0xa7439782d8884b) (w 0x10ce1f4848503b6 0x10ca0bec65302f9 0x104c2c281bf08ca 0x10ce1508754837f)))) (q (q (q (w 0x86a226c7970809 0xc943c4421b82a2 0x100e1598402890b 0x8ca276c29d0d55) (w 0x105c0c44233862e 0x13c60ca844e882f 0x104c22e845f02cd 0x9c427941678952)) (q (w 0x148c3b481530c6a 0x15742a881310266 0x5440f5832f069a 0x12a40b384768a67) (w 0x1dbc27883ea82cf 0x6960d280f689e3 0xa022c0c0b90d09 0x1a6c37442818a52))) (q (q (w 0x19cc28a829509fe 0xe2c251823f03fe 0x1024299815103d6 0xcbc23b845d0ebe) (w 0x59c2fe814d039e 0x14fe29f85f282cf 0xd9a2c2c14d0956 0x14a42b3828504e6)) (q (w 0x6ac14c43678482 0xd3c00180c5098a 0x9041b3864702f6 0x19241c9875d03d6) (w 0xe0f58695065e 0x14742aa80350011 0x1a140bd80a50132 0xcbc22080b9018a))))) (q (q (q (q (w 0xb2201ac05703d6 0x143c14a860f0736 0xd413f81ff0ce6 0xc08985a700ae) (w 0x7ac19781cf029e 0xd34133834e8007 0x158a01ac64705c2 0xa1c2c6827304e2)) (q (w 0x102c21b417b850a 0xf8c03d83eb083e 0x14cc2ae85f9025e 0x15fc0bd83cb079a) (w 0xed401a85290ace 0x16dc0f58003076e 0x1b242f981cf0b0a 0x123419781670956))) (q (q (w 0x1ae40044003829a 0x45407180510092 0x17142198008806b 0x32407080cb00f7) (w 0x118423180350172 0x17e423b815103d6 0xcbc2db83c708fe 0x59e0018091010a)) (q (w 0x136422085810b4d 0x44c34285a682f7 0x14a430382870172 0x7f428786710c1e) (w 0x9c43c8850b0262 0x53c263817b04e6 0x5ee0f581cf065e 0x1ac030818504f5)))) (q (q (q (w 0x1b407b81050762 0x2407780fb0cae 0x1a1407180510092 0xf8c15e4061822a) (w 0x38400482610542 0x45403080c90196 0x3840a8807a80c3 0xd42fc80b90196)) (q (w 0x1dbc0fc846907c6 0x126c135825701f6 0x4541b08061093a 0xa437280e4806b) (w 0x5ec1d9803509a2 0x17cc2db81eb022a 0x22c0b384ab0d92 0xc04280910126))) (q (q (w 0x53413e848d065e 0x4443b040038b7e 0xe00185c6806b 0x1e42030c03901b5) (w 0x10843bc406b838a 0xc8402f82f280db 0x1ee20c829d0762 0x32e089864d050d)) (q (w 0xd12070c13103f9 0x1be2040c081070e 0x12bc24240fb8966 0x59e2b0855e820b) (w 0xf1a02ec11700b9 0xa5c369417b8956 0x8c31a82af0342 0x18440d386a90296)))))) (q (q (q (q (q (w 0xedc1da84e1054e 0x44401a861b0b7a 0x5ec2f885f30b6e 0xf8c23883f1029a) (w 0xecc3b0417b8006 0x1d241f083d90216 0x197a0c2c3a90cd2 0x6ae08885e90716)) (q (w 0x117422381af0941 0x17cc23b8105064a 0x17f436484130356 0xec0ef4105891a) (w 0x15c431a816f0b1a 0x139c275861109fe 0x44438083b509c2 0x54419785f3006a))) (q (q (w 0xd60e784090186 0x41401a84ab0309 0xd60a6832f0186 0x18dc13480a70ca1) (w 0x16fc01a85b70452 0xd6001817b0bf2 0x174a082c4ab0cdd 0x15ec2e3416f8952)) (q (w 0x14fc2e3417b829a 0x8bc2db8185829a 0x12ac0bd41ab806a 0xd411781ab0b6e) (w 0x9940c2853882f7 0x105a0bdc03502f6 0x1abc25184a7090e 0x5ec0fd809e830b)))) (q (q (q (w 0x19143b44035806a 0x5ee23284a4813f 0xfda0d5c0490595 0x10240b541af8702) (w 0x7e6099820083bf 0x100c11981ad02b9 0x155c22c85c4835b 0x140c09b42338186)) (q (w 0xe4c27a85710ad6 0x48c263858d061e 0x5aa09bc233055a 0xf4a12bc21d0db6) (w 0x1b84307838d0aca 0x25a130c32f06d2 0x9842ad879509d6 0x986061832f06d2))) (q (q (w 0xb4c37d86410b19 0x23c19787950342 0x180427042658112 0x99401180970d52) (w 0xcbc2fc875f07c6 0x16fc13083b5076e 0x54420481368047 0x73c13083b50046)) (q (w 0x22438c85bf0bfa 0x534197808f0222 0xc2f985b703f6 0x2e40844023806a) (w 0x4bc0f482568213 0x8a413485070e12 0x73c0a884090212 0x2142df85fd0bf2))))) (q (q (q (q (w 0x17c40b78229029a 0x8e01180350006 0x44c188852d04a9 0xc0828022806b) (w 0x183c272841a8007 0x8e293852b0c22 0xe00180130299 0x4e0e581c50a19)) (q (w 0x1c7a082c11501fd 0x1e8c1004109862a 0x53600e86f0826f 0x5be1cf83ab05b1) (w 0xa120f4c60501ad 0x1a5a035c28300d6 0xc9c166425587c6 0xa1a130c29f04af))) (q (q (w 0x6361238203031a 0x182101c2a305b1 0x4c427940618182 0x4c609881688183) (w 0x252060c1eb0181 0x1d404ac4bd09ba 0x1c6031807080eb 0x1752063c0c709bd)) (q (w 0x1bfa0b4c5b7045a 0x6ba132c0d70d96 0x6be2e2821d08ae 0x6ba133c62f0809) (w 0x8ce061823308b6 0x72c0c9426b82a2 0x2f20e5c2870506 0xc6416c40bd8076)))) (q (q (q (w 0x314020427f8642 0xa9c1b282668083 0x23404384c8818b 0xa5e14f82c684cf) (w 0x14d2151c0630011 0x64c35e84c70082 0xc7c16c42c784e2 0x4ac3be42e1862e)) (q (w 0xbce3a985928257 0x84a18ac1e70d61 0x80c1ab434587ce 0xc7c216844a86cb) (w 0x7f216ac18305aa 0x7ac29184d30182 0xffc019815c86cf 0x118c11e40338802))) (q (q (w 0x93c0ed423d88ba 0x6e60dc827a83b7 0xd4a127c0cd01d1 0x13ac04780dd001e) (w 0x9ee2b386470ae2 0x2e06d800b01ad 0x5560aa82ad0465 0x382119c1930b55)) (q (w 0x71418940e1849a 0x12cc1e341c38386 0xc4e08681cc838b 0x1c5a1a9c4710899) (w 0x22c2614381874e 0xcce199834c870f 0x1bea1cdc4b70c79 0x43414343298652))))))))) (q (q (q (q (q (q (q (q (w 0xe9437a439f83a6 0xeae066867a8753 0x64a1e9c3910929 0x23c263424b8496) (w 0x11c435443d98112 0xffe34486a087ef 0x2ac00444018586 0x11403844038136)) (q (w 0xcbc194860c80e3 0x73608981cc8653 0x105e338861508a9 0xc6e18d832305b1) (w 0x11f2191c65108f9 0x8a420dc68108c2 0x2be2e385e1015e 0x106a0a0c1410b8d))) (q (q (w 0x5c2105c2070416 0xe5c1ea41718a4a 0xf1401880088837 0x11bc1bf82030106) (w 0xce40a3835b07ca 0xdfe2f5865d0cce 0xb6403482b50611 0xecc221843d082a)) (q (w 0xcec37083e90012 0xd6c1968469067a 0x1bc4061838b053e 0xf2425c837f028e) (w 0x11dc1028209044a 0x6540cf830080d3 0x1ca403443018306 0x12641f440698412)))) (q (q (q (w 0xf1c14f83e30de2 0x18d400280d68613 0x13e4280861109d2 0x5540b8816b0076) (w 0x5440618409039e 0x14364874e800b 0x1a424683090bf2 0x81410485d506fe)) (q (w 0x16fc2db812f044a 0x162f085c7015e 0x171c034c0b50645 0x50410580050bc2) (w 0x1a2002c5e10b8e 0x1408885d5044a 0x171c057820b0b6e 0x82438a40058bc2))) (q (q (w 0x82c00285f300d2 0x164a002c5e10b8e 0x1bc400e829f0e6a 0x2be0fd83a500d3) (w 0x87406182930bd5 0xf1c2fc81eb02a2 0x5b4164416b8b7e 0x2428a82b509fe)) (q (w 0x2840a884090402 0x1a042fc8085003a 0xa7c350846907c6 0x12342df812f03d6) (w 0x5b625a85fd05b2 0x19c410080850e9d 0x5b40b5851d03d6 0x16dc09783a1075a))))) (q (q (q (q (w 0x5ac1d785fe82d7 0x544069416b8baa 0x1d7c0b6c0c301a7 0x105c28e86c70cba) (w 0x9f41d785ff0492 0x16fc0fd812f02d6 0x11da0b5c38b0b6e 0x5ac0344171896a)) (q (w 0x1b2c06d406983f6 0xa20b5c0c30d4a 0xcf4014c009023e 0x1c12100c22d0d02) (w 0x8b40548201002e 0x9242a185fe8403 0x82c09786a48417 0x7ec0a4819f0336))) (q (q (w 0x77a105c2010baa 0xc042fe81df839e 0x544105851509fe 0x16fc09783c70bf2) (w 0x7ec0a482010baa 0xebc05481048417 0x27415141058972 0x15c08e80e300de)) (q (w 0x8740e680b90b4e 0x143c33886110a52 0x10bc36482490d4a 0x17542df8151020a) (w 0x6c202bc1eb0792 0xa7c376409d8492 0x67410580570bf2 0x5240ca819f0336)))) (q (q (q (w 0x15e10081fb025e 0xb8413f82e70655 0xb2415e82cd0566 0xce419d80070792) (w 0x840a680ad06b6 0x17ca003c057002e 0x1e0348007015e 0x39c1ad80210c55)) (q (w 0x8bc23e84610152 0xb1a010c00700b6 0x63c06b800b010e 0x14a428e84e30b36) (w 0x1a9420b827309a6 0x19ac2ff8249013a 0xe2c06181eb025e 0x4da02bc46106b2))) (q (q (w 0x175402b8069810a 0x7ac061847f0456 0x16dc097865d0ebe 0x8ac11c405788ee) (w 0x44408785d50b4e 0x118436785d4813b 0xb942d38357021a 0xbfc1de82d90636)) (q (w 0x17cc08583dd07c2 0x2742f983a5013a 0x11f202bc5b700ae 0xa2c3298289047a) (w 0x27602b85d50456 0x8ac146813d04ed 0x52c0be40a98232 0x30c0b5821d006e)))))) (q (q (q (q (q (w 0x143c308847d0cba 0x94411581eb0d4a 0x4bc04e80a9047e 0xc5201bc5d50b6e) (w 0x1bc13b806504be 0x79c00b801b0276 0x2405081728037 0x1bf4214405d80ba)) (q (w 0x41c03e83070d0e 0x2419e80ef0202 0x52c0be81bd0086 0x143c0618611043a) (w 0x199435280650bd6 0xc5411f825104be 0x7ac00d805d04ee 0x42c08785a703ce))) (q (q (w 0x12d425685f3006e 0x4bc2ea822b096e 0x1c01080570b6e 0xde29d847c8037) (w 0xdc0bb82610be5 0x4342f985a7074a 0x33c39840378222 0x33c06880088087)) (q (w 0xb1c26b802680af 0x21c0128157097e 0x87406b80db0016 0x183c27485290017) (w 0x143c28b86710c22 0x17ac32782730d4a 0x7ac2db80b900ae 0x7ac061800a804f)))) (q (q (q (w 0x13a4287860f0c22 0xa0c14381a90a2e 0x16dc35286710a52 0x80c1d683568017) (w 0x1c1c1e283c305b2 0x9c00585eb0672 0x16dc01b8161025e 0x1c0a180210036)) (q (w 0x80a005c5e1000a 0x1c1c2c48357078a 0x9e1d7833900ae 0xd7a02bc06906b1) (w 0x119c30183e700d2 0xebc0f5812f00ae 0x50c01385eb0186 0x2c11f82490bfe))) (q (q (w 0x16dc003801b006e 0x162f080050042 0x1e182830706e1 0xaba005c33d0145) (w 0x8dc07f401b85f2 0xe841ac402181f2 0xf8c3af8072804f 0x187c2bb836c806f)) (q (w 0x38a02bc0c30c1e 0xc341dd405d814a 0x1a60e8876a80cb 0xf52037c08100fd) (w 0x334399407383d2 0xa7c3d2407d88e6 0x1c298407f8d02 0xcf4050835c800f))))) (q (q (q (q (w 0x12c15a82968103 0x1c1c03c8008813b 0xce400f86670062 0x1014160871c803f) (w 0x11c41f1817502ee 0x1c619080708063 0x84a03cc3430911 0x28e0a283eb0346)) (q (w 0x22052c4d50011 0x1bb2052c0a5028e 0x122a054c2f105da 0xb32056c3fb030e) (w 0xb7c33040af863e 0xa1c14184970352 0x83a068c18f09b6 0x38e10a81470ad2))) (q (q (w 0xcbc0618559043d 0x3c6078810681df 0xda07cc4730c6d 0xf0c03e403787e2) (w 0x3fe25881be80fb 0x722082c3e306a5 0x153420b410f8386 0x185414a83490772)) (q (w 0x1d94010411d8492 0xff433140218476 0x125209bc2bb0012 0x1e5209dc48106f2) (w 0x36e06e80db017e 0x4f608880c30dc1 0x192a0a2c2a107d9 0x1c20a5c47507c6)))) (q (q (q (w 0x54400d405f80be 0x1bec1b483990722 0x183c1a680c7043a 0x138c27086470c22) (w 0x2440f580c3065e 0x1bec00d836880e3 0x92c142401b8186 0x186c1ec81910ec6)) (q (w 0x536275852f00c2 0xee01d808f01b1 0xf7c1de83c10d59 0x176028805c82af) (w 0x5ae01e810d0a8d 0x1c8a0b9c38103c9 0x59432d417581e6 0x156c27584d301b2))) (q (q (w 0x30c04886070d6e 0x18aa0b2c1eb065e 0x2f406e417789a2 0x15d420d40bd81ae) (w 0xe3c1db83b505a6 0x376088859481af 0x5f612181f10e19 0x1302011c0c30045)) (q (w 0x12e423b41878236 0x1cd400b8696832b 0xcbc1a5401788d2 0xb7c248419b872a) (w 0xa420cec397079e 0x6a625a828f03b6 0x9e413b863f0dd5 0x78c13b80f08363))))))) (q (q (q (q (q (q (w 0x12437140f183b2 0x26406486b8837b 0x118c26881bd0012 0x8b408f847d08c2) (w 0x96413b81a8823f 0x171c2fe8225096a 0xe041ce82d88353 0xecc0dec6df07ba)) (q (w 0x2cc31041bf82ca 0x70e25a863c8167 0xa6a0e4c0910ead 0x148c0f586ff0186) (w 0x244313855109a6 0x7662f5827d03a3 0x7642ff826301fd 0x7438140ff8bc2))) (q (q (w 0x7614f86810d2e 0x3fc23b845f08c2 0x17f40e184b503f6 0x11cc0b840ff8352) (w 0x3fe2fe80ff03b3 0x3fc13e81690db9 0x1b7c16c40ff8bfa 0x117c278841503b7)) (q (w 0xf841be81fb08ee 0xe6c25a80fb064a 0xdf40ed41e38b5e 0x3ec25a832507c2) (w 0x12d419283e1074e 0x7410d85d881f7 0x7ec0b8845f08c2 0xf1c2f6401d8b76)))) (q (q (q (w 0x12d40ec85e3003a 0x3fc0f181c301f6 0x46408f81a90bfa 0x3ee038873c803b) (w 0x5d207fc7130011 0xb8c2084171877a 0x6a615a82c282eb 0x18241f581a30349)) (q (w 0x10ac0d5815c8347 0x11c4019810507f6 0xce1e384b307c6 0x152a03cc07905b1) (w 0x1dcc2ee4105823a 0x1dd208ec5b30bf6 0x1dcc0e8415d8daa 0x16dc0d2c0030bfe))) (q (q (w 0x3620e1c7a70357 0x183c274801b004a 0x145c1cc83910c22 0x244306869f0a1e) (w 0x17fc124832f0186 0x1e9c2db401b8006 0xe6c2ea83f10036 0x940e185f2804b)) (q (w 0x11c431685eb0b8e 0x2b431480fc804b 0x100411d82d705de 0x81410382090d42) (w 0xd1c376871d087a 0x154c1e385eb0006 0x682056c03707c6 0x1bec17c80c503e6))))) (q (q (q (q (w 0x183c02b86310076 0xd3c2a8854909d6 0x30c19783f10f36 0xb2c21f842a8077) (w 0xfdc0da802b00af 0x41a062c3e3034e 0xe540dd85f30236 0x6e41a581890706)) (q (w 0x3d432380a3026e 0xb642aa81f700f2 0xaec159836b0012 0xec04280c5054e) (w 0x10940568295053a 0xcbc23883e3006e 0x942df80030bfe 0x8941e385eb0186))) (q (q (w 0xee2a982290b6e 0xf7c25b801b0ba9 0x42c01e85a7064e 0xecc03880fb01b2) (w 0x2440d581650be6 0x17fc1f885b70186 0xec2e385eb0006 0x154a00dc0250b7e)) (q (w 0x7ac0ff824902d2 0xc31385fe80e3 0xc940d6813480f3 0x28e090853d0966) (w 0x4041d380df0041 0x6ec03786d90ede 0xdc23e80330306 0x17f43c0826f07c6)))) (q (q (q (w 0x175412481210146 0x14a403c85f30e1e 0x1c428b86710cf2 0xc2ff834708e2) (w 0x16fc01d85c70bd6 0x8600d80d5004a 0x45403781a30edd 0x11f411684b9087a)) (q (w 0x11c41f1803708ee 0x6c01080850792 0x941a385eb0006 0x2a407b40718076) (w 0xcc0d1826d0db2 0x49c23881c500de 0x1c42f983e30e1e 0xec00d8021010a))) (q (q (w 0xd1c2f58003004a 0xc40ad80568037 0x11dc23e802f0296 0x11c400d82b7006e) (w 0x13402280088037 0x178400282548043 0x64c386401b8036 0xbe0c88774804b)) (q (w 0x5f2018c2490dfd 0x74c065403384e2 0x92408284ce806f 0x7ac0b1403b872a) (w 0x1be06682b880af 0x1462013c33b004d 0x7ac2918057018e 0x663a4801880e3)))))) (q (q (q (q (q (w 0x1e623683550689 0x28e2e480030b95 0x2a61d183b105b1 0x2b629084e901b1) (w 0x175a062c2410d69 0x1d1c1f040cb8ee6 0x171a06ac76d02e2 0x1417940d9844e)) (q (w 0xd040678372800b 0x7941e28006819f 0x37e0a881de800f 0x7207ac25b0b8d) (w 0x8942e340f7885e 0x12dc09281bc81f7 0xb6418e818681fb 0x49436f80fd077a))) (q (q (w 0xedc1e740fd896e 0xac40374101861a 0x34609d80d080df 0x171a05ac0b50b8d) (w 0x92426740a7814e 0xc3c2068616820b 0x4860fb85c6820f 0x1de04380ed00ed)) (q (w 0x171a043c2230b8d 0x8342e340ed8272 0x4d610885c6824b 0x171a09bc20f0b8d) (w 0x2c42e341398426 0x26e04d85c68163 0x171a055c0ab0b8d 0x7d42e3413b8442)))) (q (q (q (w 0x56e12985c68297 0x8c20a3c1470b8d 0x7ec0a4416383f6 0x59613485c68293) (w 0x171a0b4c59d0b8d 0xc0c2e340838106 0x60e38585c682fb 0x171a0c3c1fb0e69)) (q (w 0x1ddc2e340b7816e 0x68e21285c68343 0x171a0d3c78f0b8d 0x2c2e340f981f2) (w 0x29605285c68017 0x171a0d5c6ef0b8d 0x7ec00b40e381c6 0x6b620185c6802f))) (q (q (w 0x171a0d8c1b10b8d 0x116c366407980f2 0x36007800d069e 0x6b2007c01b0bb5) (w 0x12607280e90092 0x6b61a6845707e9 0x153a056c0ad0439 0x6d6048865b072a)) (q (w 0x1792046c08d03f1 0x15f2007c00f0006 0x46c3cf41b9899a 0x3fe04180fe8377) (w 0x2dc05284690d01 0x2c16182cd005a 0x2961cb8106805b 0x17fa05bc01d0ba1))))) (q (q (q (q (w 0x118c09a41078006 0x70e17082cc837b 0x18aa0dec0850379 0x1b5c08a804902fa) (w 0x1cdc30582cc8093 0x70421c417d853e 0xba417e82d8838b 0x11a414f83e90592)) (q (w 0x5f439b860b0676 0x74618c82c482fb 0x1a020bec17d0d45 0xa7c0298015002e) (w 0x12c33f82d8802b 0xcec0c38009027e 0xd5c152808108d2 0xc5c04e4017853e))) (q (q (w 0xcf416c81870012 0xc5c0d44081853e 0x1884340409d85b2 0xeb41d0809d0102) (w 0x70a040c29f002e 0x5c1d08081002a 0x68c0044015853e 0x1a040138469013a)) (q (w 0x5400580b50caa 0x30c132400b853e 0x5e050871a802b 0x6e2013c04503a1) (w 0x18413340458492 0xd92030c0d7017a 0xce41e183c502de 0x2041d7801e8103)))) (q (q (q (w 0xb7404786b2803f 0x342040c34b069a 0x1c9204ec2f70492 0xc2f540a188e6) (w 0x34615f8494817b 0x178206bc48107a5 0x5042df40bd817a 0x5be0bf85be8283)) (q (w 0x2ae0558147034d 0x26e04d8121026d 0xa209bc19b020d 0x2ac043809b010e) (w 0x11c2df402981ea 0xa60538028808f 0x1bfa043c4b70be5 0x26e338861501a2))) (q (q (w 0x168a008c01100e9 0x16ba03ac59f0222 0x17e2053c10d0226 0x29c03a40ab8036) (w 0x17e08b805e80eb 0x71203fc00b00fd 0x46407840a78812 0xde188803681a3)) (q (w 0x572060c1330181 0x23c00640f18222 0x4360f58232801b 0x16fa08bc67d08fd) (w 0x3b42df411983c2 0x5760ea85be81db 0x16fa0bfc22b0b7d 0x75c2df413b8276)))))))) (q (q (q (q (q (q (q (w 0x15602a85be830f 0x16fa02cc0590b7d 0x13c2df405b80b6 0x12e02585be809f) (w 0x16fa0acc1590b7d 0x14c2df41438286 0x36606c85be80a7 0x5220bcc1790b7d)) (q (w 0x5840b1414982c2 0xfb40cf814882c3 0x19f423e416387d2 0xb74091419b88e6) (w 0x15c409b86fb0b2a 0x22404785510ab6 0xcbc0198511029a 0x69e08880c30dee))) (q (q (w 0x6a61ec8333098d 0x36e13986d101b5 0x46608c81870311 0x72a0dcc3950771) (w 0x58433241c38d06 0x14c0258008838b 0x1424020810c83a3 0x120420680418a82)) (q (w 0x4361248495092e 0x54c06f82710181 0x184427f82190c6a 0x5440f5850f0a2a) (w 0x54e0bf847c8183 0x2ba0eac2d50291 0x11a40b140af853a 0x6440c9877a82c7)))) (q (q (q (w 0x58c1ab4191838e 0x3b40b74163853e 0x5e40ac802b0312 0x11c02780088057) (w 0x6640cf816e808f 0x4e00982d2809f 0x1a4a076c2ab07e5 0x103424b41598e92)) (q (w 0x5e63c680d70a82 0x114425d842101d9 0x125c24a840d0d22 0x18541ca874501ae) (w 0x3ac064804681db 0x52c09240c981ca 0x3d40d580e28333 0x43c581ee81c7))) (q (q (w 0x1d2c0ba81b88003 0x67e0f580e082eb 0x6e601d82490501 0x1c020e3c2450905) (w 0x2ee26383d90176 0x5ba02bc24900ad 0x312029c0530286 0x6340c940c583da)) (q (w 0x14bc27584d30176 0x15433e824e831b 0x1562d385b7022a 0x144c33886470019) (w 0x1ac07880db0a52 0x14242a080130cc2 0x3141c9838d080e 0x44427b82470122))))) (q (q (q (q (w 0x1dc40e1400d83d6 0xe4c1c684070a12 0x4bc2a2401383d6 0x1a2c16c406b847e) (w 0x113c2248465084e 0x61c209849f0b12 0x13b2062c4a9030a 0xb6406dc41902f6)) (q (w 0x3435a82f5047e 0x3604881eb0716 0xfbc0e9806b0949 0x13b414e85a708ca) (w 0xbd416c807b0832 0x162400682730026 0xe2c2db81eb0122 0x11cc23e867d0bfa))) (q (q (w 0x152006c38b018a 0x3600681130222 0x4e0f2869905b1 0x36006877f0bc1) (w 0x1563bf83950bc1 0x36006806b8bfe 0x10bc23986c908ed 0x3c61e182d8818b)) (q (w 0xb62089c27d0389 0x1e2c4807b000e 0xfbc23287830291 0xb6414e841909da) (w 0x454066806f00ba 0xe2c2ff81130b12 0x1762006c055001a 0x342f9405586ea)))) (q (q (q (w 0xeac03e8172801b 0x44c02ec127077e 0x50c0a240cd801a 0xcfc0b8814388ca) (w 0x33c38987490012 0x46c1df83db08e6 0x361c5800d019a 0x1772066c17f08fd)) (q (w 0x176a0a2c5fb072a 0xa4a0a4c5f7072a 0x3424681718c76 0x21c149406b80d6) (w 0x1ae006806b0b9a 0x2419f81430711 0x1c4c0ac80cf01e6 0xe2c043c4730236))) (q (q (w 0x972079c06b077e 0xefc035838b096e 0x1ae07981c500d6 0x1ac079c11f0ba9) (w 0x1a74361400d801a 0x50e32186fe80d7 0x566122824d0d79 0x15c413d80bf0319)) (q (w 0xd418882eb00e6 0x19201ac0910222 0x16341e883d50662 0x13ac3238571069a) (w 0x1440ea406589c6 0x11a028c0af0e56 0x11e07480e50132 0x11cc2ea817f08f5)))))) (q (q (q (q (q (w 0xa4c0a984b880e7 0x62039c07308e6 0x33c1ce800903ca 0xefc3898381010e) (w 0x6603984730236 0x1c042d380b9000d 0x17840488065006a 0x16dc0888361003e)) (q (w 0x6542f9800d0032 0x1e00c827d08e6 0x169c14a805904ad 0x14a4229839f06a2) (w 0x145c33881430cf2 0x16dc2f0860d0122 0xea439285ff0492 0x11cc0068019000e))) (q (q (w 0x12b40b040078bfa 0x17fc239847d08ee 0x9d43114019800e 0x7e23983390cee) (w 0x1a9c186830f0ac1 0x10c16c403586ee 0xfbc150829d0012 0x19dc13a80350816)) (q (w 0x2340da812f08d2 0xd60f584730cb6 0x191c2b6837b079d 0x14742908431081e) (w 0x5440f580d300d6 0x232021c4230842 0x10c2898181013e 0x9140f5842302b2)))) (q (q (q (w 0x6a2021c1c9049a 0x2b428e80390c8e 0x564285851301a6 0x934122815103d6) (w 0x123c01c803480b3 0x5440f5806b015a 0x10d201cc1c90812 0x2fc01a8451091e)) (q (w 0x23402c81c10072 0x724204815103d6 0x15cc33c81ac806b 0x10c01a850f0a2e) (w 0x2ac0a884090bc2 0x178200fc0b7003e 0x7c04280910ea2 0x16dc00c8007001a))) (q (q (w 0x11dc25b81608033 0x642f984730cca 0x1e0038113000e 0x4bc06f868f0d49) (w 0xb6414e841907de 0x36a00cc06f00fa 0x1bc03e82d90152 0xf2425c8019047e)) (q (w 0x6608f847308ee 0x642ff80a10be5 0x17425c40198bfa 0x11dc00c848d023e) (w 0x3cc0cd80ab08e6 0x1dcc2fb4007800e 0x742ea40198bb6 0x178200fc007085e))))) (q (q (q (q (w 0x15201ac0c50ee6 0x2c01a40398d3e 0x17fc0058038806b 0x6dc006801f006a) (w 0xb62006c5b7000e 0x66c037807d00a2 0x1e003800d0036 0x181a006c24500d9)) (q (w 0x143c154860f0a0a 0x41c124836f0652 0xc4c3628612803f 0x7ac0a881ae806b) (w 0x166408081788073 0x4dc3a286790ace 0x40864043872a 0x15c30a874b04e6))) (q (q (w 0x161c2bf850309a6 0x60f58249039e 0xc435280110049 0x184433880c7033e) (w 0x7ac3b185270a52 0x16a409b40258492 0x274087859705ba 0x1cec14383d504e2)) (q (w 0x9241ca85290ace 0x1461db83b5020e 0x92430a81750a95 0x1561ca81050126) (w 0x16da02bc59b02f1 0x16ca02cc5d5023e 0x47c2e4405d82fa 0x15b403040658b5a)))) (q (q (q (w 0x1ae25b80cc80c3 0x177a036c0070bd5 0x41c002406f817a 0x1600385eb075e) (w 0xb341ab846907fd 0x142ff4073853e 0x1f608a80c8800b 0x1ba043c2a502c5)) (q (w 0x1400385eb020e 0xaf415a866c800b 0x5c0e880730592 0x99a00bc01b053e) (w 0x92400a81cb0046 0x5a00ac50905a6 0x5e002848d000e 0x5b2011c4e900c1))) (q (q (w 0x8e05580230a42 0x142c2778077098d 0x160c04681c7014e 0x148433886150e96) (w 0x5b41b1851d0a3e 0x7ac061826b02aa 0xed41e683cb0812 0x1403680230156)) (q (w 0xe140ce800c8047 0x1594249809b07ea 0xcb422b83350b22 0x187c28e851f08a6) (w 0x30c0a8816d0d6e 0x2ac011840903d6 0x17cc002801700da 0x1424012400d8bfa))))))) (q (q (q (q (q (q (w 0x1ada011c249014a 0x162008c14f0022 0x9c03a4025801a 0x1fc04280b3008a) (w 0x21c1c5866d075a 0x940be848d053e 0x3402e8005002e 0xe940438016801b)) (q (w 0x6942f9400d801a 0x32c2f140178bc2 0x6600c85ec804b 0x1cfc2bc80ed0a39) (w 0x3040ee819f00e2 0xcbc12481eb02a2 0xe5408280930116 0x1b40068016804f))) (q (q (w 0x1bdc00a401780b2 0x44405280c3088a 0x6c24680190492 0x5c0068007004a) (w 0x30c00f4015800a 0x7e34f83910732 0x9400c80150bb2 0x34246801b000e)) (q (w 0x11a00ac005002e 0x454012c67d02ee 0x1034000843a808b 0x8c02083cb079a) (w 0x73c12483b5076e 0x2e415680388003 0x168419b8685012a 0x16b400080370022)))) (q (q (q (w 0x67c0a8840903d6 0x1a940998031010a 0x16b402282490182 0x14006801b0bb6) (w 0x45a000c0070bd6 0x4613e848d0972 0x4041b3838700ad 0x159c1388273018e)) (q (w 0xec0dc81eb0a3a 0x73c082808b0126 0x92400d85b10022 0x1d640004011872a) (w 0x1400a85f3002e 0x4bc0c5841c8047 0x166c26986a50eb6 0xa6416782db02f2))) (q (q (w 0x7ac049808b091a 0xa543a18537070e 0x7ac0ee83870086 0x8c19780050492) (w 0x17ac00080050022 0x5c00a80070be6 0xde042807c8047 0x440118409004d)) (q (w 0x542f985eb0002 0x60028007002e 0x51433e80370209 0x17bc00b811d0bba) (w 0x40068005091a 0x64401f81308023 0x13ec26b81cd0e7e 0x131c25f85290a3a))))) (q (q (q (q (w 0x7ac0ee815100aa 0x22c3b98249065e 0x4408280158126 0x17bc2ee8145002e) (w 0x1c00085f50bce 0x34002848d0036 0x4600685e08003 0x5e000806b0ba9)) (q (w 0x173c09684b7037d 0x5c008821b0036 0x352008c06d0002 0x11dc36f845d08c2) (w 0x460088058802f 0x17841e4801f0155 0x16dc09380248047 0x4006806d0046))) (q (q (w 0xb0a000c0050022 0xb6414e805f0206 0x169c193812b077a 0x8e00d811b0212) (w 0x48c020842107f1 0xb3c1cc810c804b 0x15e42cd80d7004a 0xc4099808b00e2)) (q (w 0x54406080e103fa 0x17842fc840903d6 0x92400081cf0bd6 0x1400d80070022) (w 0x2c000c5fd001a 0x7400585c8800b 0x2006c001085e 0x6942e6401181ee)))) (q (q (q (w 0x34008806d004b 0x9e08d815e8023 0x92008c0110002 0x3400884b3096a) (w 0x1782006c06d0002 0x7c00c4005800a 0x41c3b98003068e 0xe00d806d001a)) (q (w 0x434f838b0b69 0xc006806d020e 0x2c2f0400d800a 0x400684b30006) (w 0x162006c5b70007 0xec02840038006 0x39c08580b90dc2 0xcbc217805b01d6))) (q (q (w 0x214006867d0002 0x17ac0838395020a 0x2aa008c005000e 0x414000842f002a) (w 0x17ac08383950022 0x17cc0018005000e 0x49c0ab87868007 0x400184b3064a)) (q (w 0x5943014001801a 0x5740c440038002 0x406c847c800b 0xc03c835e800f) (w 0xebc05a81650cd6 0xebc05a86250002 0x2d41ad40038002 0xa7c01683ff08d2)))))) (q (q (q (q (q (w 0xe001800b0002 0x2e00080d908f1 0x16da006c16907d5 0x1bca008c00101f2) (w 0x3200ac1830296 0x5040b78197009e 0x52c0b780050002 0x3d407181250096)) (q (w 0x16000813b0282 0x136c0c78193005d 0x13ac30a80970176 0x15c42b3827b0a5e) (w 0xc2f0400d8222 0x7e00080488033 0x242c7871101e1 0x96000813f0346))) (q (q (w 0x2f200fc01f0b6d 0xc11a85df0526 0x41c06285ea805b 0x56c0cc402d805a) (w 0x484004402f8002 0x46409a80530056 0xcbc2f4802f010a 0x36433285eb0186)) (q (w 0x44400c83950282 0xd42d3402b8002 0xb3405c823f009a 0x2c415083730272) (w 0x242358469028e 0x42c78083004a 0x19742f5830b0766 0x340d380dd0a36)))) (q (q (q (w 0x4441ca801b0bf2 0x742ea80190056 0x262fe802d003e 0x400180f90179) (w 0x7600185ad0bfe 0xf24012c4b908fd 0x1704032827d085e 0x2400e848d0006)) (q (w 0x442f5401d8002 0x16da008c01d020e 0xf2401280010dae 0x44246827d085e) (w 0x28c01240118012 0x1b5c014800301f2 0x2421783c90002 0xbea008c5b70022))) (q (q (w 0x85c28183bb0b0e 0x760e7803d00d2 0x4e03d80210025 0x4c2d383110039) (w 0x5442ff85890106 0x36400083610812 0x641c9838d0cca 0x13f4034401d8002)) (q (w 0x20c009402585d6 0x17fc2d380010b12 0x10240a8801d004a 0x4e000866501b2) (w 0xf24009848d0971 0x17e4149827d085e 0x6f428840138036 0x12e4061832f0016))))) (q (q (w 0xc05e85eb0bfe 0x504088827d0792 0x10bc00c800101b2 0x2e00480110026) (w 0x2f42f581a70bfd 0xa608385ea803b 0xc005801d0031 0x2e00480110026)) (q (w 0x53406e85510101 0x1d7c1db8007001a 0x30c37b813d0066 0x17942c580290292) (w 0x4c00585db001e 0x24088801b0006 0xb8022 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,53),(1,213),(2,1581096),(3,2015272),(4,917601),(5,794689),(8,794648),(10,58337681405931762257895476),(11,17181712544),(12,84),(13,231),(15,24),(16,9799082121),(17,123709823827984),(18,279805884528888626493654245393),(19,17181843681),(20,14362312789),(80,16980386007),(85,102),(94,16980295892),(104,999905232027787406),(108,12415565864),(113,106115221209140),(119,3210116313280856506393),(122,12953559092),(125,12953526324),(126,1843393),(127,123709487611956),(156,846774597487591476),(160,11073388584),(163,11074052148),(179,841837008782219359177322577924),(181,257511174986999934456344789009),(184,14429421632),(208,1112492474402897972),(209,15167692852),(213,10000318516),(216,869299743792201780),(217,3468402264857574031380),(221,1013431974700933262),(309,3837386685926659661849),(360,224306815295565),(448,123709957972128),(613,3514711),(695,7121289990348714803263),(771,1540282755446382614),(803,3416405),(818,1761464),(884,16577495204),(905,15101255815),(912,1135039063399170237),(950,15101305038),(970,1842018978516606982),(973,11474266673745844420628),(976,9298240001318218866852)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2596469,get4 s2596469 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2596469 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (w 0x1600580050ba9 0x15ba006c1710051 0x1e6c1d9821f01a2 0x30c09480f50366) (w 0x6c400a400f8002 0x17ac031800f010a 0x3d407186650b4e 0x102401285d501f6)) (q (w 0x64006839502a2 0x2400280ab0002 0x4e2002c00b0022 0x40a340098002) (w 0x3600081a08017 0x6aa007c0010345 0x407f40118002 0x5600080d88027))) (q (q (w 0x17ca000c0010281 0x12cc0134019800a 0x343d086e8803b 0xb440b3400d88be) (w 0x23c04487950c0e 0xaa415686470996 0x3bc28e85210f36 0x960a880c3043e)) (q (w 0x2200ec01d0031 0x3c1f7846b0e42 0xe04008800b0542 0xefc389811b0026) (w 0x2600e80190142 0x17f2005c473000d 0x34003400f803a 0x2c05e8001002a)))) (q (q (w 0x6007842f0006 0x1db401080670375 0x5c01182cb07ae 0x169c08d826f064e) (w 0x17540e7816b004a 0x102413582a701fa 0x17e406185ff02a2 0xc2f580bd0bc2)) (q (w 0x2400d800f000a 0xc8001003e 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit003456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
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
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.pinC 20 0 (by decide))
  have Z1043 := (m.pinC 20 1 (by decide))
  have Z1059 := (m.lowC 20 0 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 20 1 [21, 22] (by decide))
  have Z1062 := (m.upC 20 1 [21, 28] (by decide))
  have Z1066 := (m.upC 20 1 [22, 28] (by decide))
  have Z1075 := (m.lowC 20 1 [21, 22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1170 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2426 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3907 := (m.pairC 7 0 41 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3916 := (m.pairC 7 0 61 0 (by decide))
  have Z3917 := (m.pairC 7 0 62 0 (by decide))
  have Z3922 := (m.pairC 11 0 19 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 41 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 62 0 (by decide))
  have Z4015 := (m.pairC 16 0 62 0 (by decide))
  have Z4016 := (m.pairC 16 1 62 0 (by decide))
  have Z4019 := (m.pairC 19 0 31 0 (by decide))
  have Z4025 := (m.pairC 19 0 47 0 (by decide))
  have Z4032 := (m.pairC 19 0 61 0 (by decide))
  have Z4033 := (m.pairC 19 0 62 0 (by decide))
  have Z4039 := (m.pairC 25 0 41 0 (by decide))
  have Z4046 := (m.pairC 25 0 55 0 (by decide))
  have Z4048 := (m.pairC 25 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 62 0 (by decide))
  have Z4068 := (m.pairC 31 0 41 0 (by decide))
  have Z4069 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4120 := (m.pairC 41 0 55 0 (by decide))
  have Z4122 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4129 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 42 0 62 0 (by decide))
  have Z4134 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 62 0 (by decide))
  have Z4150 := (m.pairC 50 0 55 0 (by decide))
  have Z4152 := (m.pairC 50 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 62 0 (by decide))
  have Z4161 := (m.pairC 52 1 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h15 h27 h28 h44 h58 h59 h63 h64 h78 h79 h100 h108 h114 h116 h122 h127 h188
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u21 := Z1042
  have u85 := Z1043
  have u91 := (R u27 Z1341 27)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u50 := (R u114 Z2541 114)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u17 := (R (R Z4015 u63 63) u127 127)
  have u81 := (R (R Z4016 u63 63) u127 127)
  have u33 := (R (R Z4101 u63 63) u127 127)
  have u97 := (R (R Z4102 u63 63) u127 127)
  have u53 := (R (R Z4160 u63 63) u127 127)
  have u117 := (R (R Z4161 u63 63) u127 127)
  have u124 := (R (R (R Z4166 u60 60) u63 63) u127 127)
  have good : Claims4 f s2596469 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z1312 u28 28) u58 58),(R Z2642 u116 116),(R u1 Z3 1)⟩,⟨(R u65 Z450 65),(R (R Z1628 u28 28) u64 64),(R u57 Z3111 57),(R u65 Z450 65)⟩,⟨(R u79 Z771 79),(R u101 Z1987 101),Z3514,(R u79 Z771 79)⟩,⟨(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53),(R u101 Z2313 101),Z3828,(R (R u21 (R (R Z1059 u5 5) u17 17) 21) u53 53)⟩⟩,⟨⟨(R u65 Z71 65),Z1431,Z2812,(R u65 Z71 65)⟩,⟨(R u78 Z492 78),(R u114 (R u100 Z1754 100) 114),(R Z3206 u122 122),(R u78 Z492 78)⟩,⟨(R u79 Z810 79),(R u100 Z2050 100),Z3578,(R u79 Z810 79)⟩,⟨(R u85 Z1110 85),(R u78 Z2362 78),Z3907,(R u85 Z1110 85)⟩⟩,⟨⟨(R Z164 u36 36),Z1501,Z2894,(R Z164 u36 36)⟩,⟨Z521,(R u100 Z1848 100),Z3321,Z521⟩,⟨(R u114 Z924 114),(R u121 Z2106 121),Z3665,(R u114 Z924 114)⟩,⟨Z1189,(R u79 Z2417 79),Z4039,Z1189⟩⟩,⟨⟨(R Z296 u69 69),Z1541,(R u121 Z2937 121),(R Z296 u69 69)⟩,⟨Z599,(R u37 Z1910 37),Z3432,Z599⟩,⟨Z989,Z2170,Z3756,Z989⟩,⟨Z1221,(R Z2487 u108 108),(R (R Z4123 u63 63) u127 127),Z1221⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),Z1328,Z2654,(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,⟨Z463,Z1641,(R u121 Z3150 121),Z463⟩,⟨(R u79 Z775 79),Z2009,Z3522,(R u79 Z775 79)⟩,⟨(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117),Z2325,Z3854,(R (R u85 (R (R Z1075 u69 69) u81 81) 85) u117 117)⟩⟩,⟨⟨(R u65 Z116 65),(R u124 Z1436 124),(R (R Z2853 u117 117) u127 127),(R u65 Z116 65)⟩,⟨(R u78 Z498 78),Z1782,(R u124 Z3301 124),(R u78 Z498 78)⟩,⟨(R u78 Z817 78),(R u100 Z2056 100),Z3615,(R u78 Z817 78)⟩,⟨(R u21 Z1131 21),(R u78 Z2371 78),Z3922,(R u21 Z1131 21)⟩⟩,⟨⟨(R u100 Z176 100),Z1513,(R Z2907 u116 116),(R u100 Z176 100)⟩,⟨(R u79 Z539 79),(R (R (R u100 Z1868 100) u108 108) u116 116),Z3327,(R u79 Z539 79)⟩,⟨(R Z930 u81 81),Z2135,Z3707,(R Z930 u81 81)⟩,⟨Z1196,Z2435,Z4068,Z1196⟩⟩,⟨⟨(R u79 Z344 79),(R u78 Z1545 78),(R u121 Z2942 121),(R u79 Z344 79)⟩,⟨(R Z616 u108 108),(R u101 Z1934 101),Z3437,(R Z616 u108 108)⟩,⟨(R Z1010 u28 28),(R (R Z2193 u44 44) u59 59),Z3760,(R Z1010 u28 28)⟩,⟨Z1235,(R (R (R u114 Z2588 114) u116 116) u122 122),Z4131,Z1235⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z1338 u122 122),(R (R Z2776 u50 50) u53 53),(R u1 Z43 1)⟩,⟨Z475,Z1657,(R (R Z3179 u58 58) u64 64),Z475⟩,⟨Z796,Z2031,Z3564,Z796⟩,⟨(R u21 Z1080 21),Z2335,Z3873,(R u21 Z1080 21)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1441 u91 91),Z2862,(R u65 Z129 65)⟩,⟨(R u78 Z502 78),(R u100 Z1796 100),Z3305,(R u78 Z502 78)⟩,⟨Z894,(R u57 Z2070 57),Z3620,Z894⟩,⟨(R u85 Z1166 85),(R u78 Z2375 78),Z3933,(R u85 Z1166 85)⟩⟩,⟨⟨(R u100 Z182 100),(R u78 Z1529 78),(R u57 Z2923 57),(R u100 Z182 100)⟩,⟨(R u79 Z556 79),(R u37 Z1875 37),Z3337,(R u79 Z556 79)⟩,⟨(R u27 Z945 27),(R Z2142 u58 58),Z3715,(R u27 Z945 27)⟩,⟨Z1201,(R (R Z2458 u44 44) u64 64),Z4075,Z1201⟩⟩,⟨⟨Z401,(R u27 Z1554 27),(R u124 (R u121 Z3027 121) 124),Z401⟩,⟨(R u79 (R u78 Z647 78) 79),(R u101 Z1941 101),Z3488,(R u79 (R u78 Z647 78) 79)⟩,⟨(R Z1015 u28 28),(R Z2218 u108 108),Z3764,(R Z1015 u28 28)⟩,⟨(R u57 (R u27 Z1248 27) 57),Z2594,Z4139,(R u57 (R u27 Z1248 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R u27 Z1363 27) u28 28) u59 59),(R u114 Z2796 114),(R u65 Z65 65)⟩,⟨(R u78 Z486 78),(R (R (R Z1735 u33 33) u36 36) u50 50),Z3198,(R u78 Z486 78)⟩,⟨(R u79 (R u78 Z806 78) 79),(R u100 Z2044 100),Z3570,(R u79 (R u78 Z806 78) 79)⟩,⟨(R u85 Z1106 85),Z2346,Z3878,(R u85 Z1106 85)⟩⟩,⟨⟨Z149,(R u85 Z1490 85),(R Z2884 u64 64),Z149⟩,⟨Z512,(R u100 Z1800 100),(R Z3314 u127 127),Z512⟩,⟨Z920,(R u121 Z2093 121),Z3645,Z920⟩,⟨(R u85 Z1170 85),(R (R Z2406 u15 15) u63 63),Z4019,(R u85 Z1170 85)⟩⟩,⟨⟨(R u100 Z186 100),Z1537,(R u57 Z2927 57),(R u100 Z186 100)⟩,⟨(R (R Z589 u28 28) u44 44),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u117 117),Z3403,(R (R Z589 u28 28) u44 44)⟩,⟨Z968,(R (R Z2166 u108 108) u122 122),Z3722,Z968⟩,⟨Z1216,(R Z2482 u108 108),Z4115,Z1216⟩⟩,⟨⟨(R u65 Z434 65),(R u79 Z1587 79),(R u124 (R (R Z3100 u116 116) u122 122) 124),(R u65 Z434 65)⟩,⟨(R u78 Z719 78),(R u37 Z1969 37),Z3508,(R u78 Z719 78)⟩,⟨(R Z1037 u116 116),(R u37 Z2278 37),Z3792,(R Z1037 u116 116)⟩,⟨(R (R Z1282 u81 81) u91 91),(R Z2619 u59 59),(R (R Z4153 u63 63) u127 127),(R (R Z1282 u81 81) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1314 u28 28) u58 58),(R Z2643 u116 116),(R u1 Z5 1)⟩,⟨Z455,(R (R Z1629 u28 28) u64 64),(R u57 Z3112 57),Z455⟩,⟨(R u79 Z772 79),(R u101 Z1995 101),Z3515,(R u79 Z772 79)⟩,⟨(R u85 Z1060 85),(R u101 Z2316 101),Z3829,(R u85 Z1060 85)⟩⟩,⟨⟨Z88,Z1432,Z2813,Z88⟩,⟨Z495,(R u114 Z1755 114),(R Z3207 u122 122),Z495⟩,⟨(R u79 Z811 79),Z2052,Z3579,(R u79 Z811 79)⟩,⟨(R u85 Z1111 85),(R u78 Z2365 78),Z3909,(R u85 Z1111 85)⟩⟩,⟨⟨Z173,Z1504,Z2899,Z173⟩,⟨(R u27 Z522 27),(R (R (R u100 Z1865 100) u108 108) u116 116),Z3322,(R u27 Z522 27)⟩,⟨(R u114 Z925 114),(R u121 Z2109 121),Z3668,(R u114 Z925 114)⟩,⟨Z1190,(R u79 Z2421 79),Z4046,Z1190⟩⟩,⟨⟨(R u79 Z331 79),(R u78 Z1542 78),(R u121 Z2938 121),(R u79 Z331 79)⟩,⟨(R Z613 u108 108),(R u37 Z1911 37),Z3433,(R Z613 u108 108)⟩,⟨Z990,Z2181,Z3757,Z990⟩,⟨Z1222,(R u121 (R u114 Z2516 114) 121),Z4124,Z1222⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1331,Z2753,(R u1 Z37 1)⟩,⟨Z469,Z1647,(R (R Z3155 u117 117) u127 127),Z469⟩,⟨Z777,Z2011,Z3524,Z777⟩,⟨Z1076,Z2329,Z3861,Z1076⟩⟩,⟨⟨(R u65 Z117 65),(R u124 Z1438 124),(R (R Z2856 u117 117) u127 127),(R u65 Z117 65)⟩,⟨Z499,Z1784,(R u124 Z3302 124),Z499⟩,⟨(R u78 Z818 78),Z2061,Z3616,(R u78 Z818 78)⟩,⟨(R u21 Z1140 21),Z2372,Z3925,(R u21 Z1140 21)⟩⟩,⟨⟨(R u100 Z177 100),Z1515,(R Z2908 u116 116),(R u100 Z177 100)⟩,⟨(R u79 Z543 79),(R (R (R u100 Z1869 100) u108 108) u116 116),Z3328,(R u79 Z543 79)⟩,⟨Z936,(R (R Z2138 u44 44) u58 58),Z3708,Z936⟩,⟨Z1197,Z2439,Z4069,Z1197⟩⟩,⟨⟨(R u79 Z346 79),(R u78 Z1546 78),(R u121 Z2943 121),(R u79 Z346 79)⟩,⟨(R Z617 u108 108),(R u101 Z1937 101),Z3439,(R Z617 u108 108)⟩,⟨(R Z1011 u28 28),(R (R Z2194 u44 44) u59 59),Z3761,(R Z1011 u28 28)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R (R u114 Z2589 114) u116 116) u122 122),(R (R Z4132 u63 63) u127 127),(R u57 (R u27 Z1239 27) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1339 u122 122),(R u114 Z2790 114),(R u1 Z45 1)⟩,⟨Z479,Z1658,(R (R Z3180 u58 58) u64 64),Z479⟩,⟨Z797,(R Z2034 u36 36),Z3566,Z797⟩,⟨(R u21 Z1083 21),Z2340,Z3874,(R u21 Z1083 21)⟩⟩,⟨⟨(R u65 Z130 65),(R u21 Z1449 21),(R Z2880 u64 64),(R u65 Z130 65)⟩,⟨(R u78 Z503 78),(R u100 Z1797 100),(R u124 Z3307 124),(R u78 Z503 78)⟩,⟨Z897,(R u57 Z2074 57),Z3632,Z897⟩,⟨(R u85 Z1167 85),Z2382,Z3936,(R u85 Z1167 85)⟩⟩,⟨⟨(R u100 Z183 100),(R u78 Z1532 78),(R u57 Z2924 57),(R u100 Z183 100)⟩,⟨(R Z562 u91 91),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u53 53),Z3339,(R Z562 u91 91)⟩,⟨(R u27 Z954 27),(R (R Z2143 u44 44) u58 58),Z3716,(R u27 Z954 27)⟩,⟨Z1202,(R (R Z2460 u44 44) u64 64),Z4077,Z1202⟩⟩,⟨⟨Z404,(R u27 Z1558 27),(R u124 (R u121 Z3028 121) 124),Z404⟩,⟨(R u79 (R u78 Z648 78) 79),Z1957,Z3491,(R u79 (R u78 Z648 78) 79)⟩,⟨Z1020,(R Z2219 u108 108),Z3784,Z1020⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z2615 u59 59),(R (R Z4140 u63 63) u127 127),(R u57 (R u27 Z1251 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R u27 Z1364 27) u28 28) u59 59),(R u114 Z2798 114),(R u65 Z67 65)⟩,⟨Z488,(R u100 Z1749 100),Z3199,Z488⟩,⟨(R u79 (R u78 Z807 78) 79),Z2046,Z3572,(R u79 (R u78 Z807 78) 79)⟩,⟨(R u85 Z1107 85),(R Z2353 u14 14),Z3879,(R u85 Z1107 85)⟩⟩,⟨⟨Z155,(R u85 Z1493 85),(R Z2885 u64 64),Z155⟩,⟨(R u27 Z515 27),(R u100 Z1801 100),Z3317,(R u27 Z515 27)⟩,⟨Z921,(R u121 Z2096 121),Z3651,Z921⟩,⟨(R u85 Z1171 85),(R (R Z2408 u15 15) u63 63),Z4025,(R u85 Z1171 85)⟩⟩,⟨⟨(R u100 Z187 100),(R u78 Z1538 78),(R u57 Z2928 57),(R u100 Z187 100)⟩,⟨(R (R Z590 u28 28) u44 44),Z1905,Z3408,(R (R Z590 u28 28) u44 44)⟩,⟨Z969,(R (R Z2167 u108 108) u122 122),Z3724,Z969⟩,⟨Z1217,(R Z2483 u108 108),Z4117,Z1217⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1601 u91 91) u127 127),(R u124 (R (R Z3101 u108 108) u122 122) 124),(R u65 Z443 65)⟩,⟨(R u78 Z720 78),(R u37 Z1972 37),Z3509,(R u78 Z720 78)⟩,⟨(R Z1039 u116 116),(R u37 Z2287 37),Z3816,(R Z1039 u116 116)⟩,⟨Z1288,Z2636,Z4163,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33),Z1316,(R Z2644 u116 116),(R (R (R (R u1 Z18 1) u5 5) u17 17) u33 33)⟩,⟨Z459,(R (R Z1631 u28 28) u64 64),(R u121 Z3137 121),Z459⟩,⟨(R u79 Z773 79),(R u101 Z1996 101),Z3517,(R u79 Z773 79)⟩,⟨(R u85 Z1062 85),(R u101 Z2317 101),Z3830,(R u85 Z1062 85)⟩⟩,⟨⟨(R u1 Z91 1),(R u124 Z1433 124),Z2838,(R u1 Z91 1)⟩,⟨(R u78 Z496 78),(R u114 Z1758 114),(R Z3209 u122 122),(R u78 Z496 78)⟩,⟨(R u79 Z813 79),(R u100 Z2054 100),Z3610,(R u79 Z813 79)⟩,⟨(R u85 Z1112 85),(R u78 Z2368 78),Z3916,(R u85 Z1112 85)⟩⟩,⟨⟨(R u100 Z174 100),Z1507,Z2900,(R u100 Z174 100)⟩,⟨(R u27 Z528 27),(R (R u100 Z1866 100) u108 108),Z3323,(R u27 Z528 27)⟩,⟨(R u114 Z927 114),(R Z2112 u97 97),Z3670,(R u114 Z927 114)⟩,⟨Z1191,(R u79 Z2426 79),Z4048,Z1191⟩⟩,⟨⟨(R u79 Z334 79),(R u78 Z1543 78),(R u121 Z2939 121),(R u79 Z334 79)⟩,⟨(R Z614 u108 108),(R u101 Z1932 101),Z3434,(R Z614 u108 108)⟩,⟨Z992,Z2188,Z3758,Z992⟩,⟨Z1223,(R u114 Z2577 114),Z4126,Z1223⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1336 u122 122),Z2767,(R u1 Z38 1)⟩,⟨Z473,Z1653,Z3158,Z473⟩,⟨Z794,Z2019,Z3525,Z794⟩,⟨(R u21 Z1077 21),Z2330,Z3866,(R u21 Z1077 21)⟩⟩,⟨⟨(R u65 Z118 65),(R u124 Z1439 124),(R (R Z2858 u117 117) u127 127),(R u65 Z118 65)⟩,⟨Z500,Z1785,(R u124 Z3303 124),Z500⟩,⟨(R u78 Z819 78),Z2064,Z3618,(R u78 Z819 78)⟩,⟨(R u85 Z1156 85),(R u78 Z2373 78),Z3929,(R u85 Z1156 85)⟩⟩,⟨⟨(R u100 Z180 100),Z1518,(R Z2910 u116 116),(R u100 Z180 100)⟩,⟨(R u79 Z545 79),(R (R (R u100 Z1870 100) u108 108) u116 116),Z3331,(R u79 Z545 79)⟩,⟨(R u27 Z941 27),(R (R Z2140 u44 44) u58 58),Z3710,(R u27 Z941 27)⟩,⟨Z1199,Z2444,Z4070,Z1199⟩⟩,⟨⟨(R Z349 u69 69),Z1548,(R u121 Z2944 121),(R Z349 u69 69)⟩,⟨(R (R (R Z642 u5 5) u14 14) u15 15),(R u101 Z1938 101),Z3441,(R (R (R Z642 u5 5) u14 14) u15 15)⟩,⟨(R Z1013 u28 28),(R (R Z2195 u44 44) u59 59),Z3762,(R Z1013 u28 28)⟩,⟨(R u57 Z1242 57),(R (R (R u114 Z2591 114) u116 116) u122 122),Z4134,(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z1340 u122 122),(R u114 Z2791 114),(R u65 Z63 65)⟩,⟨(R Z481 u14 14),Z1712,(R (R Z3181 u58 58) u64 64),(R Z481 u14 14)⟩,⟨(R u79 (R u78 Z804 78) 79),(R u100 Z2042 100),Z3568,(R u79 (R u78 Z804 78) 79)⟩,⟨(R u85 Z1103 85),Z2341,Z3875,(R u85 Z1103 85)⟩⟩,⟨⟨Z139,(R u85 Z1475 85),(R Z2881 u64 64),Z139⟩,⟨(R u78 Z504 78),(R u100 Z1798 100),(R u124 Z3308 124),(R u78 Z504 78)⟩,⟨(R (R Z906 u17 17) u50 50),(R u57 Z2076 57),Z3639,(R (R Z906 u17 17) u50 50)⟩,⟨(R u85 Z1168 85),Z2383,Z3938,(R u85 Z1168 85)⟩⟩,⟨⟨Z184,Z1533,(R u57 Z2925 57),Z184⟩,⟨Z565,(R u101 Z1889 101),Z3341,Z565⟩,⟨(R u27 Z956 27),Z2152,Z3718,(R u27 Z956 27)⟩,⟨Z1213,(R (R Z2461 u44 44) u64 64),(R (R Z4078 u63 63) u127 127),Z1213⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1577 u15 15) u63 63),(R u121 Z3039 121),(R u1 Z408 1)⟩,⟨(R u78 Z651 78),Z1958,Z3495,(R u78 Z651 78)⟩,⟨Z1023,(R Z2220 u108 108),Z3787,Z1023⟩,⟨(R u121 Z1268 121),(R Z2616 u59 59),Z4150,(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z2803 u117 117),(R u65 Z69 65)⟩,⟨Z489,(R u114 (R u100 Z1750 100) 114),Z3200,Z489⟩,⟨(R u79 Z808 79),(R u100 Z2048 100),Z3574,(R u79 Z808 79)⟩,⟨(R u85 Z1108 85),(R u78 Z2359 78),Z3881,(R u85 Z1108 85)⟩⟩,⟨⟨Z158,Z1496,Z2887,Z158⟩,⟨Z516,(R Z1817 u97 97),Z3318,Z516⟩,⟨(R u114 Z922 114),(R u121 Z2100 121),Z3661,(R u114 Z922 114)⟩,⟨Z1180,(R u79 Z2412 79),Z4032,Z1180⟩⟩,⟨⟨(R u78 Z287 78),Z1539,(R u121 Z2935 121),(R u78 Z287 78)⟩,⟨(R (R Z591 u28 28) u44 44),(R u37 Z1906 37),Z3412,(R (R Z591 u28 28) u44 44)⟩,⟨(R (R Z983 u81 81) u91 91),(R Z2168 u122 122),Z3749,(R (R Z983 u81 81) u91 91)⟩,⟨Z1219,(R Z2484 u108 108),Z4120,Z1219⟩⟩,⟨⟨(R u65 Z446 65),Z1606,(R u124 (R (R (R Z3102 u108 108) u116 116) u122 122) 124),(R u65 Z446 65)⟩,⟨(R u78 Z722 78),(R u101 Z1985 101),Z3510,(R u78 Z722 78)⟩,⟨(R Z1040 u116 116),(R u101 Z2304 101),Z3823,(R Z1040 u116 116)⟩,⟨(R (R Z1310 u28 28) u58 58),Z2637,(R (R Z4164 u63 63) u127 127),(R (R Z1310 u28 28) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1325,(R Z2645 u116 116),(R u65 Z19 65)⟩,⟨Z462,(R (R Z1632 u28 28) u64 64),(R u121 Z3138 121),Z462⟩,⟨(R u79 Z774 79),(R u101 Z1998 101),Z3521,(R u79 Z774 79)⟩,⟨(R u85 Z1066 85),(R u101 Z2320 101),Z3832,(R u85 Z1066 85)⟩⟩,⟨⟨(R u1 Z92 1),(R u124 Z1435 124),Z2842,(R u1 Z92 1)⟩,⟨(R u78 Z497 78),Z1765,(R Z3210 u122 122),(R u78 Z497 78)⟩,⟨(R u78 Z816 78),(R u100 Z2055 100),Z3614,(R u78 Z816 78)⟩,⟨Z1129,(R u78 Z2370 78),(R (R Z3917 u63 63) u127 127),Z1129⟩⟩,⟨⟨Z175,Z1511,(R Z2906 u116 116),Z175⟩,⟨(R u27 Z532 27),(R (R u100 Z1867 100) u116 116),Z3325,(R u27 Z532 27)⟩,⟨(R u114 Z929 114),Z2117,Z3689,(R u114 Z929 114)⟩,⟨Z1193,(R Z2429 u127 127),(R (R Z4049 u63 63) u127 127),Z1193⟩⟩,⟨⟨(R u79 Z335 79),Z1544,(R u121 Z2940 121),(R u79 Z335 79)⟩,⟨(R Z615 u108 108),(R u101 Z1933 101),Z3436,(R Z615 u108 108)⟩,⟨Z993,(R (R Z2191 u44 44) u59 59),Z3759,Z993⟩,⟨Z1225,(R u114 Z2586 114),Z4129,Z1225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1337 u122 122),Z2768,(R u1 Z39 1)⟩,⟨Z474,Z1655,Z3167,Z474⟩,⟨Z795,Z2025,Z3563,Z795⟩,⟨(R u21 Z1078 21),Z2332,Z3868,(R u21 Z1078 21)⟩⟩,⟨⟨(R u65 Z128 65),(R u124 Z1440 124),Z2859,(R u65 Z128 65)⟩,⟨Z501,(R (R Z1788 u33 33) u36 36),Z3304,Z501⟩,⟨Z883,(R u57 Z2067 57),Z3619,Z883⟩,⟨(R u85 Z1159 85),(R u78 Z2374 78),Z3931,(R u85 Z1159 85)⟩⟩,⟨⟨Z181,Z1527,(R Z2911 u116 116),Z181⟩,⟨(R u79 Z551 79),(R u37 Z1873 37),Z3333,(R u79 Z551 79)⟩,⟨(R u27 Z944 27),(R (R Z2141 u44 44) u58 58),Z3713,(R u27 Z944 27)⟩,⟨Z1200,(R (R Z2456 u44 44) u64 64),Z4072,Z1200⟩⟩,⟨⟨Z400,Z1553,(R (R u121 Z2945 121) u122 122),Z400⟩,⟨(R u79 (R u78 Z645 78) 79),(R u101 Z1939 101),Z3447,(R u79 (R u78 Z645 78) 79)⟩,⟨(R Z1014 u28 28),(R Z2217 u108 108),Z3763,(R Z1014 u28 28)⟩,⟨(R u57 Z1245 57),(R (R (R u114 Z2593 114) u116 116) u122 122),Z4137,(R u57 Z1245 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u27 Z1358 27),Z2794,(R u65 Z64 65)⟩,⟨(R Z484 u14 14),Z1730,(R (R Z3184 u58 58) u64 64),(R Z484 u14 14)⟩,⟨(R u79 (R u78 Z805 78) 79),(R u100 Z2043 100),Z3569,(R u79 (R u78 Z805 78) 79)⟩,⟨(R u85 Z1104 85),Z2343,Z3876,(R u85 Z1104 85)⟩⟩,⟨⟨Z141,(R u85 Z1481 85),(R Z2883 u64 64),Z141⟩,⟨Z505,(R u100 Z1799 100),(R u124 Z3309 124),Z505⟩,⟨(R (R Z908 u17 17) u50 50),(R u57 Z2080 57),Z3641,(R (R Z908 u17 17) u50 50)⟩,⟨(R u85 Z1169 85),Z2387,(R (R Z3939 u63 63) u127 127),(R u85 Z1169 85)⟩⟩,⟨⟨(R u100 Z185 100),(R u78 Z1536 78),(R u57 Z2926 57),(R u100 Z185 100)⟩,⟨(R (R Z588 u28 28) u44 44),(R u101 Z1891 101),Z3352,(R (R Z588 u28 28) u44 44)⟩,⟨(R Z959 u17 17),(R (R Z2164 u108 108) u122 122),Z3721,(R Z959 u17 17)⟩,⟨Z1215,Z2464,Z4114,Z1215⟩⟩,⟨⟨Z429,(R u79 Z1582 79),(R u124 (R (R (R Z3099 u108 108) u116 116) u122 122) 124),Z429⟩,⟨(R u78 Z718 78),(R u37 Z1960 37),Z3505,(R u78 Z718 78)⟩,⟨Z1029,(R Z2221 u108 108),Z3789,Z1029⟩,⟨(R u121 Z1271 121),(R Z2618 u59 59),Z4152,(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R u27 Z1366 27) u28 28) u59 59),Z2806,(R u65 Z70 65)⟩,⟨(R u78 Z491 78),(R u114 (R u100 Z1752 100) 114),(R Z3205 u122 122),(R u78 Z491 78)⟩,⟨(R u79 Z809 79),(R u100 Z2049 100),Z3577,(R u79 Z809 79)⟩,⟨(R u85 Z1109 85),Z2361,Z3895,(R u85 Z1109 85)⟩⟩,⟨⟨(R Z163 u36 36),Z1500,Z2893,(R Z163 u36 36)⟩,⟨(R u27 Z520 27),(R u100 Z1845 100),Z3319,(R u27 Z520 27)⟩,⟨Z923,(R u121 Z2102 121),Z3663,Z923⟩,⟨Z1187,(R u79 Z2415 79),(R (R Z4033 u63 63) u127 127),Z1187⟩⟩,⟨⟨(R u78 Z288 78),(R u78 Z1540 78),(R u121 Z2936 121),(R u78 Z288 78)⟩,⟨Z594,(R u37 Z1908 37),Z3417,Z594⟩,⟨(R (R Z988 u81 81) u91 91),(R (R Z2169 u108 108) u122 122),Z3752,(R (R Z988 u81 81) u91 91)⟩,⟨Z1220,(R Z2486 u108 108),Z4122,Z1220⟩⟩,⟨⟨(R u65 Z449 65),Z1609,(R u124 (R (R (R Z3104 u108 108) u116 116) u122 122) 124),(R u65 Z449 65)⟩,⟨(R u78 Z723 78),(R u101 Z1986 101),Z3512,(R u78 Z723 78)⟩,⟨(R Z1041 u116 116),(R u101 Z2310 101),Z3827,(R Z1041 u116 116)⟩,⟨(R (R Z1311 u28 28) u58 58),(R Z2641 u116 116),(R (R Z4167 u63 63) u127 127),(R (R Z1311 u28 28) u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
